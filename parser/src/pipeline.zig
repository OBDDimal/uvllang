//! Shared source -> CNF pipeline: assigns ids, emits the root/hierarchy/
//! optional --conversion clauses, and walks every top-level constraint
//! into clauses or a counted+warned skip. Both `uvl2cnf` (uvl2cnf.zig)
//! and `uvl_source_to_cnf` (capi.zig, the Python API's zig backend) call
//! this one copy, so the CLI and the library always agree on what a
//! given model warns about and produces.

const std = @import("std");
const diag = @import("diag");
const Allocator = std.mem.Allocator;
const parser = @import("parser");
const cnf = @import("cnf");
const constraint = @import("constraint");
const conversion = @import("conversion");
const builder_mod = @import("builder");

/// Informational output on stderr, see `diag.print`.
pub const dbgPrint = diag.print;

pub const ConstraintCounts = struct {
    attribute_ref_constraints: usize = 0,
    comparison_constraints: usize = 0,
};

/// Counts of constructs above the Boolean language level, tier 1 first (see
/// README.md#non-boolean-constructs). An `extern struct` so that the C ABI
/// layout is stable. `uvl2cnf --loud` and `UVL(drop_non_boolean=False)` share
/// `isThreatening`.
pub const NonBooleanCounts = extern struct {
    cardinality_groups: usize = 0,
    constraint_attributes: usize = 0,
    cardinality_features: usize = 0,
    attribute_ref_constraints: usize = 0,
    comparison_constraints: usize = 0,
    typed_features: usize = 0,
    attributed_features: usize = 0,

    /// Whether a caller that fails instead of continuing
    /// (`uvl2cnf --loud`, `UVL(drop_non_boolean=False)`) should refuse. True
    /// if any tier 1 or 2 count is nonzero, except group cardinalities and
    /// constraint attributes that `do_conversion` converts. Tier 3 never
    /// blocks.
    pub fn isThreatening(self: NonBooleanCounts, do_conversion: bool) bool {
        if (self.cardinality_features > 0) return true;
        if (self.attribute_ref_constraints > 0) return true;
        if (self.comparison_constraints > 0) return true;
        if (!do_conversion) {
            if (self.cardinality_groups > 0) return true;
            if (self.constraint_attributes > 0) return true;
        }
        return false;
    }
};

/// Merges a `Builder`'s own Tier 1/3 counts with `buildClauses`'
/// Tier 2 counts into one `NonBooleanCounts`.
pub fn mergeNonBooleanCounts(b: *const builder_mod.Builder, counts: ConstraintCounts) NonBooleanCounts {
    return .{
        .cardinality_groups = b.cardinality_group_count,
        .constraint_attributes = b.constraint_attribute_count,
        .cardinality_features = b.cardinality_feature_count,
        .attribute_ref_constraints = counts.attribute_ref_constraints,
        .comparison_constraints = counts.comparison_constraints,
        .typed_features = b.typed_feature_count,
        .attributed_features = b.attributed_feature_count,
    };
}

pub const BuildResult = struct {
    ids: std.StringHashMap(i32),
    clauses: std.ArrayList([]i32),
    counts: ConstraintCounts,
};

/// Prints one "Info: Skipping line N: '<constraint text>' (LL: <level>)"
/// line for a constraint above the plain Boolean language level, with the
/// constraint's own source text (trimmed) shown for identification rather
/// than just its line number. `level` names which language level the
/// constraint requires (see README.md#non-boolean-constructs).
fn printSkippedConstraint(line: u32, text: []const u8, level: []const u8) void {
    const trimmed = std.mem.trim(u8, text, " \t\r\n");
    diag.warn(.dropped_constraint, .{ .line = line }, "Info: ", "Skipping line {d}: '{s}' (" ++ diag.names.level ++ ": {s})", .{ line, trimmed, level });
}

/// Assigns ids, then emits the root unit clause, the hierarchy's clauses,
/// the conversion clauses if `do_conversion` (see conversion.zig) and the
/// clauses of every Boolean constraint. A constraint that is not Boolean is
/// warned about and tallied in `counts`. Does not simplify.
pub fn buildClauses(alloc: Allocator, result: *const parser.ParseResult, do_conversion: bool, risky: bool) !BuildResult {
    var ids = try cnf.assignIds(alloc, &result.builder.features);

    var clauses = std.ArrayList([]i32).empty;
    if (result.builder.root) |root| {
        const clause = try alloc.alloc(i32, 1);
        clause[0] = ids.get(root).?;
        try clauses.append(alloc, clause);
    }
    try cnf.hierarchyToCnf(alloc, &result.builder.hierarchy, &ids, &clauses);

    if (do_conversion) {
        const b = &result.builder;
        if (!risky) {
            if (b.cardinality_groups.items.len > 0) return conversion.refuse(error.NeedsRisky, "the group cardinality below '{s}'", .{b.cardinality_groups.items[0].parent});
            if (b.cardinality_feature_count > 0) return conversion.refuse(error.NeedsRisky, "{d} feature cardinality annotation(s) above 1", .{b.cardinality_feature_count});
        }
        for (b.cardinality_groups.items) |cg| {
            try conversion.emitCardinalityGroupClauses(alloc, cg, &ids, &clauses);
        }
    }

    var counts = ConstraintCounts{};
    var all: std.ArrayList(parser.ConstraintInfo) = .empty;
    try all.appendSlice(alloc, result.constraints);
    if (do_conversion) {
        for (result.builder.feature_local_constraints.items) |flc| {
            try all.append(alloc, .{
                .node = flc.node,
                .full = flc.full,
                .text_line = flc.text_line,
                .text = flc.text,
                .saw_dot = flc.saw_dot,
                .saw_comparison = flc.saw_comparison,
                .saw_bool_op = flc.saw_bool_op,
            });
        }
    }
    for (all.items) |info| {
        var node = info.node;
        var reason: []const u8 = "";
        if (node == null and do_conversion) {
            if (conversion.lower(alloc, &result.builder, info.full, risky)) |lowered| {
                switch (lowered) {
                    .node => |n| node = n,
                    .constant => |holds| {
                        if (!holds) {
                            // Contradicts the root clause: no configuration.
                            const clause = try alloc.alloc(i32, 1);
                            clause[0] = -ids.get(result.builder.root.?).?;
                            try clauses.append(alloc, clause);
                        }
                        continue;
                    },
                }
            } else |err| switch (err) {
                error.UsesTypedValue => reason = "typed value",
                error.NotEvaluable => reason = "cannot be evaluated",
                error.NeedsRisky => return conversion.refuse(error.NeedsRisky, "the sum/avg in line {d}", .{info.text_line}),
                error.EnumerationTooLarge => return conversion.refuse(error.EnumerationTooLarge, "the constraint in line {d} needs too large an enumeration", .{info.text_line}),
                error.OutOfMemory => return error.OutOfMemory,
            }
        }
        if (node) |n| {
            const node_clauses = constraint.generateClauses(alloc, &ids, n) catch |err| switch (err) {
                error.UnknownFeature => {
                    diag.warn(.dropped_constraint, .{ .line = info.text_line }, "Warning: ", "could not convert constraint at line {d}: unknown feature reference", .{info.text_line});
                    continue;
                },
                else => return err,
            };
            for (node_clauses) |c| try clauses.append(alloc, c);
        } else if (info.saw_dot and !info.saw_comparison) {
            printSkippedConstraint(info.text_line, info.text, if (reason.len > 0) reason else "attribute-reference");
            counts.attribute_ref_constraints += 1;
        } else if (info.saw_comparison) {
            const level: []const u8 = if (info.saw_dot) "attribute-reference" else if (info.saw_bool_op) "arithmetic" else "comparison";
            printSkippedConstraint(info.text_line, info.text, if (reason.len > 0) reason else level);
            if (info.saw_dot) counts.attribute_ref_constraints += 1 else counts.comparison_constraints += 1;
        }
    }

    return .{ .ids = ids, .clauses = clauses, .counts = counts };
}

/// Prints the warnings for constructs above the Boolean level, tier 1 to 3.
pub fn printNonBooleanWarnings(b: *const builder_mod.Builder, counts: ConstraintCounts, do_conversion: bool) void {
    if (b.cardinality_group_count > 0) {
        if (do_conversion) {
            dbgPrint("Info: {d} group(s) use a cardinality range ([i..j]); converted to enumerated Boolean clauses\n", .{b.cardinality_group_count});
        } else {
            diag.warn(.dropped_cardinality, .{}, "Warning: ", "{d} group(s) use a cardinality range ([i..j]); the bound is not enforced in the CNF (pass " ++ diag.names.conversion_risky ++ " to encode it)", .{b.cardinality_group_count});
        }
    }
    if (b.constraint_attribute_count > 0) {
        if (do_conversion) {
            dbgPrint("Info: {d} feature-local `constraint`/`constraints` attribute(s) converted into ordinary constraints\n", .{b.constraint_attribute_count});
        } else {
            diag.warn(.dropped_constraint, .{}, "Warning: ", "{d} feature-local `constraint`/`constraints` attribute(s) were dropped, not converted (pass " ++ diag.names.conversion ++ " to extract them)", .{b.constraint_attribute_count});
        }
    }
    if (b.cardinality_feature_count > 0) {
        diag.warn(.dropped_cardinality, .{}, "Warning: ", "{d} feature(s) use a clone cardinality range ([i..j]); clone instances are not encoded (pass " ++ diag.names.conversion_risky ++ ")" ++ diag.names.cardinality_docs, .{b.cardinality_feature_count});
    }
    const skipped_constraints = counts.attribute_ref_constraints + counts.comparison_constraints;
    if (skipped_constraints > 0) {
        dbgPrint("Info: Skipped {d} constraint(s) total above the Boolean language level (see above)\n", .{skipped_constraints});
    }
    if (counts.attribute_ref_constraints > 0) {
        dbgPrint("Info: Ignored {d} constraint(s) referencing a feature attribute\n", .{counts.attribute_ref_constraints});
    }
    if (counts.comparison_constraints > 0) {
        dbgPrint("Info: Ignored {d} constraint(s) containing a numeric comparison\n", .{counts.comparison_constraints});
    }
    if (b.typed_feature_count > 0) {
        dbgPrint("Info: {d} feature(s) declare a non-Boolean type; ignored for CNF purposes\n", .{b.typed_feature_count});
    }
    if (b.attributed_feature_count > 0) {
        dbgPrint("Info: {d} feature(s) carry value attributes; ignored for CNF purposes\n", .{b.attributed_feature_count});
    }
}

const lexer = @import("lexer");

fn buildResult(alloc: Allocator, src: []const u8) !parser.ParseResult {
    const tokens = try lexer.tokenize(alloc, src);
    return parser.parseModel(alloc, tokens);
}

test "NonBooleanCounts.isThreatening: cardinality_groups/constraint_attributes are exempt only under conversion" {
    const counts = NonBooleanCounts{ .cardinality_groups = 1 };
    try std.testing.expect(counts.isThreatening(false));
    try std.testing.expect(!counts.isThreatening(true));

    const attrs = NonBooleanCounts{ .constraint_attributes = 1 };
    try std.testing.expect(attrs.isThreatening(false));
    try std.testing.expect(!attrs.isThreatening(true));
}

test "NonBooleanCounts.isThreatening: cardinality_features/attribute_ref/comparison always block" {
    try std.testing.expect((NonBooleanCounts{ .cardinality_features = 1 }).isThreatening(true));
    try std.testing.expect((NonBooleanCounts{ .attribute_ref_constraints = 1 }).isThreatening(true));
    try std.testing.expect((NonBooleanCounts{ .comparison_constraints = 1 }).isThreatening(true));
}

test "NonBooleanCounts.isThreatening: Tier 3 (typed/attributed features) never blocks" {
    const counts = NonBooleanCounts{ .typed_features = 1, .attributed_features = 1 };
    try std.testing.expect(!counts.isThreatening(false));
    try std.testing.expect(!counts.isThreatening(true));
}

test "NonBooleanCounts.isThreatening: all-zero counts never block" {
    try std.testing.expect(!(NonBooleanCounts{}).isThreatening(false));
    try std.testing.expect(!(NonBooleanCounts{}).isThreatening(true));
}

test "buildClauses: root, hierarchy, and a boolean constraint" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const src =
        \\features
        \\    Root
        \\        mandatory
        \\            A
        \\
        \\constraints
        \\    A => Root
        \\
    ;
    const result = try buildResult(alloc, src);
    const built = try buildClauses(alloc, &result, false, false);

    try std.testing.expectEqual(@as(usize, 0), built.counts.attribute_ref_constraints);
    try std.testing.expectEqual(@as(usize, 0), built.counts.comparison_constraints);
    // root unit clause + 2 hierarchy clauses (mandatory both ways) + 1
    // constraint clause (subsumed-in-content but not deduped here, this
    // pass doesn't simplify).
    try std.testing.expectEqual(@as(usize, 4), built.clauses.items.len);
}

test "buildClauses: dotted/comparison constraints are counted, not included" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const src =
        \\features
        \\    Root {weight 3}
        \\        optional
        \\            A {enabled true}
        \\
        \\constraints
        \\    A.enabled => Root
        \\    1 > 0
        \\
    ;
    const result = try buildResult(alloc, src);
    const built = try buildClauses(alloc, &result, false, false);

    // A bare dotted reference used as a plain boolean operand (no
    // comparison at all) is the attribute_ref case; a numeric comparison
    // -- whether or not it also involves a dotted reference, e.g.
    // `Root.weight > 1` -- is the comparison case instead (saw_comparison
    // is set unconditionally by parseAtom's comparison branch, which
    // never separately checks operand dottedness).
    try std.testing.expectEqual(@as(usize, 1), built.counts.attribute_ref_constraints);
    try std.testing.expectEqual(@as(usize, 1), built.counts.comparison_constraints);
    // root unit clause + 1 hierarchy clause (A optional child of Root);
    // neither dropped constraint contributes a clause.
    try std.testing.expectEqual(@as(usize, 2), built.clauses.items.len);
}

test "buildClauses: --conversion encodes a group-cardinality bound" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const src =
        \\features
        \\    Root
        \\        [1..1]
        \\            A
        \\            B
        \\
    ;
    const result = try buildResult(alloc, src);

    const without = try buildClauses(alloc, &result, false, false);
    const with = try buildClauses(alloc, &result, true, true);
    try std.testing.expect(with.clauses.items.len > without.clauses.items.len);
}
