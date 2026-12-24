//! Native SMT-LIB 2 writer (`uvl2smt`), used by `UVL.to_smt()` on every
//! backend. Walks the constraint.zig `Node`/`ArithNode` tree directly
//! rather than string-splicing constraint text. Produces: feature
//! declarations, string-feature value declarations, attribute
//! declarations/values, root assertion, hierarchy asserts, then
//! boolean/arithmetic constraint asserts, `check-sat`/`get-model`.
//!
//! Notable behavior:
//!   - group cardinality is asserted as enumerated Boolean clauses, or as
//!     a sum of `ite`s once that would exceed `max_enumerated` clauses;
//!   - feature cardinality is rewritten beforehand (parse/expand.zig);
//!   - the 2-arg scoped aggregate form (`sum(Attr, Feature)`) restricts
//!     the aggregation to `Feature` and its descendants;
//!   - `floor`/`ceil` are implemented via `to_int`;
//!   - typed non-Boolean features (`Integer`/`Real`, not just `String`)
//!     get a `_val` companion const, so a comparison against a typed
//!     feature (e.g. the paper's own `sum(Power) < Watt` example, `Watt`
//!     an `Integer` feature) type-checks against that value rather than
//!     the feature's own `Bool` selection variable;
//!   - a UVL-quoted feature/attribute name (`"My Feature"`) is rewritten
//!     into a valid SMT-LIB symbol (bare if safe, `|...|`-quoted
//!     otherwise), since SMT-LIB's `<symbol>` grammar rejects literal
//!     quote characters;
//!   - an attribute's declared SMT sort is inferred from its value's
//!     shape (a quoted value -> `String`, a value containing `.` ->
//!     `Real`, otherwise `Int`).

const std = @import("std");
const Allocator = std.mem.Allocator;
const builder_mod = @import("builder");
const constraint = @import("constraint");
const parser = @import("parser");
const Builder = builder_mod.Builder;

/// Returns the SMT-LIB sort a feature's declared UVL type needs a value
/// companion const for -- "Boolean" (or untyped) needs none, since the
/// feature's own selection variable already *is* its value.
fn valueSort(feature_type: ?[]const u8) ?[]const u8 {
    const t = feature_type orelse return null;
    if (std.mem.eql(u8, t, "String")) return "String";
    if (std.mem.eql(u8, t, "Integer")) return "Int";
    if (std.mem.eql(u8, t, "Real")) return "Real";
    return null;
}

fn isBoolLiteral(value: []const u8) bool {
    return std.mem.eql(u8, value, "true") or std.mem.eql(u8, value, "false");
}

/// Nested attribute values have no SMT-LIB counterpart (and
/// cannot be used in a constraint), so they are not written.
fn isScalarValue(value: []const u8) bool {
    return value.len > 0 and value[0] != '[' and value[0] != '{';
}

/// Infers the SMT-LIB sort of a value-attribute's raw text: a quoted
/// literal is a String, an unquoted one containing `.` is a Real,
/// anything else is an Int. If one attribute key holds values of different
/// shapes, the first one decides the sort and z3 reports the mismatch.
fn inferValueSort(value: []const u8) []const u8 {
    if (isBoolLiteral(value)) return "Bool";
    if (value.len > 0 and (value[0] == '\'' or value[0] == '"')) return "String";
    if (std.mem.indexOfScalar(u8, value, '.') != null) return "Real";
    return "Int";
}

fn getAttribute(b: *const Builder, feature: []const u8, key: []const u8) ?[]const u8 {
    const info = b.hierarchy.get(feature) orelse return null;
    for (info.attributes.items) |a| {
        if (std.mem.eql(u8, a.key, key)) return a.value;
    }
    return null;
}

/// Converts a UVL numeric-literal token's raw text into an SMT-LIB
/// numeral/decimal: SMT-LIB has no negative-literal syntax (`-3` isn't a
/// valid <numeral>), so a leading `-` is rewritten to the `(- N)` prefix
/// form.
fn writeNumeral(w: *std.Io.Writer, text: []const u8) !void {
    if (text.len > 0 and text[0] == '-') {
        try w.print("(- {s})", .{text[1..]});
    } else {
        try w.writeAll(text);
    }
}

/// Converts a UVL string's raw text (single- or double-quoted, quotes
/// included) into an SMT-LIB string literal, where `""` stands for `"`.
fn writeStringLiteral(w: *std.Io.Writer, text: []const u8) !void {
    try w.writeByte('"');
    for (if (text.len < 2) text else text[1 .. text.len - 1]) |c| {
        if (c == '"') try w.writeByte('"');
        try w.writeByte(c);
    }
    try w.writeByte('"');
}

/// Drops the `"` quoting of UVL names, also inside a dotted
/// `"My Feature".attr`. A name that contains a `.` keeps its quotes, or
/// `"A.B"` could not be told from the attribute `B` of `A`.
fn cleanName(alloc: Allocator, name: []const u8) ![]const u8 {
    if (std.mem.indexOfScalar(u8, name, '"') == null) return name;
    var out = std.ArrayList(u8).empty;
    // Every other piece of the split was inside quotes.
    var pieces = std.mem.splitScalar(u8, name, '"');
    var quoted = false;
    while (pieces.next()) |piece| : (quoted = !quoted) {
        const keep = quoted and std.mem.indexOfScalar(u8, piece, '.') != null;
        if (keep) try out.append(alloc, '"');
        try out.appendSlice(alloc, piece);
        if (keep) try out.append(alloc, '"');
    }
    return out.items;
}

fn isSymbolSafeChar(c: u8) bool {
    if (std.ascii.isAlphanumeric(c)) return true;
    return switch (c) {
        '~', '!', '@', '$', '%', '^', '&', '*', '_', '-', '+', '=', '<', '>', '.', '?', '/' => true,
        else => false,
    };
}

fn identSafe(name: []const u8) bool {
    if (name.len == 0) return false;
    if (std.ascii.isDigit(name[0])) return false;
    for (name) |c| {
        if (!isSymbolSafeChar(c)) return false;
    }
    return true;
}

/// Emits `text` as a valid SMT-LIB `<symbol>`: bare if it already is one,
/// `|...|`-quoted (SMT-LIB's own escape mechanism, which allows almost
/// any character except `|` and `\`) otherwise.
fn emitIdent(w: *std.Io.Writer, text: []const u8) !void {
    if (identSafe(text)) {
        try w.writeAll(text);
    } else {
        try w.writeByte('|');
        try w.writeAll(text);
        try w.writeByte('|');
    }
}

fn writeFeatureIdent(alloc: Allocator, w: *std.Io.Writer, name: []const u8) !void {
    try emitIdent(w, try cleanName(alloc, name));
}

/// Writes the identifier that carries a value in the SMT-LIB output: the
/// `_val` constant of a typed feature, else the name itself.
/// How many of `features` are selected.
fn writeCount(alloc: Allocator, w: *std.Io.Writer, features: []const []const u8) !void {
    try w.writeAll("(+ 0 0");
    for (features) |f| {
        try w.writeAll(" (ite ");
        try writeFeatureIdent(alloc, w, f);
        try w.writeAll(" 1 0)");
    }
    try w.writeByte(')');
}

fn writeRef(alloc: Allocator, w: *std.Io.Writer, b: *const Builder, name: []const u8) !void {
    if (constraint.lastDot(name) == null) {
        if (b.hierarchy.get(name)) |info| {
            if (valueSort(info.feature_type) != null) {
                const val_name = try std.fmt.allocPrint(alloc, "{s}_val", .{try cleanName(alloc, name)});
                try emitIdent(w, val_name);
                return;
            }
        }
        try writeFeatureIdent(alloc, w, name);
        return;
    }
    // A dotted "Feature.attr" reference: emitted as one identifier (dots
    // are symbol-safe), quoted as a whole if either side needed quoting.
    try writeFeatureIdent(alloc, w, name);
}

/// Writes the sum, or sum/count (avg), over the selected features that
/// declare the attribute. Everything but the root is guarded by its own
/// selection variable. A comparison on the avg of nothing is false, which
/// parse/expand.zig asserts; the divisor is only kept away from 0.
fn writeAggregateSumOrAvg(alloc: Allocator, w: *std.Io.Writer, b: *const Builder, agg: constraint.Aggregate) !void {
    const carriers = try builder_mod.aggregateCarriers(alloc, b, agg);

    if (agg.func == .avg) try w.writeAll("(/ ");
    try w.writeAll(if (carriers.len == 0) "0" else "(+ 0");
    for (carriers) |f| {
        const attr_ident = try std.fmt.allocPrint(alloc, "{s}.{s}", .{ f, agg.arg });
        try w.writeByte(' ');
        if (b.root != null and std.mem.eql(u8, b.root.?, f)) {
            try writeFeatureIdent(alloc, w, attr_ident);
        } else {
            try w.writeAll("(ite ");
            try writeFeatureIdent(alloc, w, f);
            try w.writeByte(' ');
            try writeFeatureIdent(alloc, w, attr_ident);
            try w.writeAll(" 0)");
        }
    }
    if (carriers.len > 0) try w.writeByte(')');

    if (agg.func == .avg) {
        var count = std.Io.Writer.Allocating.init(alloc);
        try writeCount(alloc, &count.writer, carriers);
        try w.print(" (ite (= {s} 0) 1 {s}))", .{ count.written(), count.written() });
    }
}

// anyerror, not the default inferred `!void`: writeArith/writeArithBin
// mutually recurse, and two inferred-error-set functions calling each
// other is an unresolvable dependency loop in Zig -- one side needs a
// concrete error set to break the cycle.
fn writeArithBin(alloc: Allocator, w: *std.Io.Writer, b: *const Builder, op: []const u8, ab: [2]*constraint.ArithNode) anyerror!void {
    try w.print("({s} ", .{op});
    try writeArith(alloc, w, b, ab[0]);
    try w.writeAll(" ");
    try writeArith(alloc, w, b, ab[1]);
    try w.writeAll(")");
}

fn writeArith(alloc: Allocator, w: *std.Io.Writer, b: *const Builder, n: *const constraint.ArithNode) !void {
    switch (n.*) {
        .num => |t| try writeNumeral(w, t),
        .str => |t| try writeStringLiteral(w, t),
        .ref => |name| try writeRef(alloc, w, b, name),
        .add => |ab| try writeArithBin(alloc, w, b, "+", ab),
        .sub => |ab| try writeArithBin(alloc, w, b, "-", ab),
        .mul => |ab| try writeArithBin(alloc, w, b, "*", ab),
        .div => |ab| try writeArithBin(alloc, w, b, "/", ab),
        .aggregate => |agg| switch (agg.func) {
            .sum, .avg => try writeAggregateSumOrAvg(alloc, w, b, agg),
            .len => {
                try w.writeAll("(str.len ");
                try writeRef(alloc, w, b, agg.arg);
                try w.writeAll(")");
            },
            .floor => {
                try w.writeAll("(to_int ");
                try writeRef(alloc, w, b, agg.arg);
                try w.writeAll(")");
            },
            .ceil => {
                // No native ceil in SMT-LIB's Reals_Ints theory: ceil(x)
                // = -floor(-x) = -(to_int (- x)).
                try w.writeAll("(- 0 (to_int (- 0 ");
                try writeRef(alloc, w, b, agg.arg);
                try w.writeAll(")))");
            },
        },
    }
}

fn cmpOpText(op: constraint.CmpOp) []const u8 {
    return switch (op) {
        .eq => "=",
        .lt => "<",
        .le => "<=",
        .gt => ">",
        .ge => ">=",
        .ne => "distinct",
    };
}

// anyerror for the same reason as writeArithBin above (mutual recursion
// with writeNode).
fn writeNodeBin(alloc: Allocator, w: *std.Io.Writer, b: *const Builder, op: []const u8, ab: [2]*constraint.Node) anyerror!void {
    try w.print("({s} ", .{op});
    try writeNode(alloc, w, b, ab[0]);
    try w.writeAll(" ");
    try writeNode(alloc, w, b, ab[1]);
    try w.writeAll(")");
}

fn writeNode(alloc: Allocator, w: *std.Io.Writer, b: *const Builder, n: *const constraint.Node) !void {
    switch (n.*) {
        .lit => |name| {
            // Only a Boolean attribute can stand on its own.
            if (!b.features.contains(name)) {
                if (constraint.lastDot(name)) |dot| {
                    if (getAttribute(b, name[0..dot], name[dot + 1 ..])) |value| {
                        if (!isBoolLiteral(value)) return error.UnsupportedConstraint;
                    }
                }
            }
            try writeFeatureIdent(alloc, w, name);
        },
        .not => |inner| {
            try w.writeAll("(not ");
            try writeNode(alloc, w, b, inner);
            try w.writeAll(")");
        },
        .and_ => |ab| try writeNodeBin(alloc, w, b, "and", ab),
        .or_ => |ab| try writeNodeBin(alloc, w, b, "or", ab),
        .implies => |ab| try writeNodeBin(alloc, w, b, "=>", ab),
        .equiv => |ab| try writeNodeBin(alloc, w, b, "=", ab),
        .cmp => |cmp| {
            try w.print("({s} ", .{cmpOpText(cmp.op)});
            try writeArith(alloc, w, b, cmp.lhs);
            try w.writeAll(" ");
            try writeArith(alloc, w, b, cmp.rhs);
            try w.writeAll(")");
        },
        // A bare arithmetic term used as a Boolean.
        .invalid => return error.UnsupportedConstraint,
    }
}

/// Every reference must name a feature or a declared scalar attribute:
/// anything else would be an undeclared or unconstrained symbol.
fn checkReference(b: *const Builder, name: []const u8) !void {
    if (b.features.contains(name)) return;
    const dot = constraint.lastDot(name) orelse return error.UnknownReference;
    const value = getAttribute(b, name[0..dot], name[dot + 1 ..]) orelse return error.UnknownReference;
    if (!isScalarValue(value)) return error.UnknownReference;
}

fn checkArithReferences(b: *const Builder, n: *const constraint.ArithNode) !void {
    switch (n.*) {
        .ref => |name| try checkReference(b, name),
        .add, .sub, .mul, .div => |ab| {
            try checkArithReferences(b, ab[0]);
            try checkArithReferences(b, ab[1]);
        },
        .aggregate => |agg| switch (agg.func) {
            .sum, .avg => if (agg.scope) |s| {
                if (!b.features.contains(s)) return error.UnknownReference;
            },
            .len, .floor, .ceil => try checkReference(b, agg.arg),
        },
        .num, .str => {},
    }
}

fn checkReferences(b: *const Builder, n: *const constraint.Node) !void {
    switch (n.*) {
        .lit => |name| try checkReference(b, name),
        .not => |inner| try checkReferences(b, inner),
        .and_, .or_, .implies, .equiv => |ab| {
            try checkReferences(b, ab[0]);
            try checkReferences(b, ab[1]);
        },
        .cmp => |cmp| {
            try checkArithReferences(b, cmp.lhs);
            try checkArithReferences(b, cmp.rhs);
        },
        .invalid => {},
    }
}

fn lessThanStr(_: void, x: []const u8, y: []const u8) bool {
    return std.mem.lessThan(u8, x, y);
}

/// `(assert (=> lhs rhs))\n`.
fn writeAssertImplies(alloc: Allocator, w: *std.Io.Writer, lhs: []const u8, rhs: []const u8) !void {
    try w.writeAll("(assert (=> ");
    try writeFeatureIdent(alloc, w, lhs);
    try w.writeAll(" ");
    try writeFeatureIdent(alloc, w, rhs);
    try w.writeAll("))\n");
}

/// `(assert (not (and a b)))\n`.
fn writeAssertExclusion(alloc: Allocator, w: *std.Io.Writer, a: []const u8, b: []const u8) !void {
    try w.writeAll("(assert (not (and ");
    try writeFeatureIdent(alloc, w, a);
    try w.writeAll(" ");
    try writeFeatureIdent(alloc, w, b);
    try w.writeAll(")))\n");
}

/// `(assert (=> parent (or m1 m2 ...)))\n`.
fn writeAssertGroupOr(alloc: Allocator, w: *std.Io.Writer, parent: []const u8, members: []const []const u8) !void {
    try w.writeAll("(assert (=> ");
    try writeFeatureIdent(alloc, w, parent);
    try w.writeAll(" (or");
    for (members) |m| {
        try w.writeByte(' ');
        try writeFeatureIdent(alloc, w, m);
    }
    try w.writeAll(")))\n");
}

/// Largest group-cardinality enumeration before switching to a sum.
const max_enumerated = 1000;

/// C(n, r), saturating just above `max_enumerated`.
fn binomial(n: usize, r: usize) usize {
    var result: usize = 1;
    for (0..@min(r, n - r)) |i| {
        result = result * (n - i) / (i + 1);
        if (result > max_enumerated) return max_enumerated + 1;
    }
    return result;
}

/// For every `subset.len`-sized subset of `items`: with a `parent`, it
/// implies one of them; without one, they are not all selected.
fn writeSubsets(
    alloc: Allocator,
    w: *std.Io.Writer,
    parent: ?[]const u8,
    items: []const []const u8,
    subset: [][]const u8,
    depth: usize,
    start: usize,
) !void {
    if (depth < subset.len) {
        for (start..items.len) |i| {
            subset[depth] = items[i];
            try writeSubsets(alloc, w, parent, items, subset, depth + 1, i + 1);
        }
        return;
    }
    if (parent) |p| {
        try w.writeAll("(assert (=> ");
        try writeFeatureIdent(alloc, w, p);
        try w.writeByte(' ');
    } else {
        try w.writeAll("(assert (not ");
    }
    if (subset.len > 1) try w.writeAll(if (parent != null) "(or " else "(and ");
    for (subset, 0..) |m, i| {
        if (i > 0) try w.writeByte(' ');
        try writeFeatureIdent(alloc, w, m);
    }
    if (subset.len > 1) try w.writeByte(')');
    try w.writeAll("))\n");
}

/// `[min..max]` group: the parent implies at least `min` members, and at
/// most `max` are ever selected.
fn writeCardinalityGroup(alloc: Allocator, w: *std.Io.Writer, cg: builder_mod.CardinalityGroup) !void {
    const members = cg.members.items;
    const k = members.len;
    if (cg.range.min > k) {
        try w.writeAll("(assert (not ");
        try writeFeatureIdent(alloc, w, cg.parent);
        try w.writeAll("))\n");
    } else if (cg.range.min > 0) {
        const r = k - cg.range.min + 1;
        if (binomial(k, r) <= max_enumerated) {
            try writeSubsets(alloc, w, cg.parent, members, try alloc.alloc([]const u8, r), 0, 0);
        } else {
            try w.writeAll("(assert (=> ");
            try writeFeatureIdent(alloc, w, cg.parent);
            try w.writeAll(" (>= ");
            try writeCount(alloc, w, members);
            try w.print(" {d})))\n", .{cg.range.min});
        }
    }
    const max = cg.range.max orelse return;
    if (max >= k) return;
    if (binomial(k, max + 1) <= max_enumerated) {
        try writeSubsets(alloc, w, null, members, try alloc.alloc([]const u8, max + 1), 0, 0);
    } else {
        try w.writeAll("(assert (<= ");
        try writeCount(alloc, w, members);
        try w.print(" {d}))\n", .{max});
    }
}

/// Writes a full SMT-LIB 2 document for the given parse result.
pub fn writeSmt(alloc: Allocator, w: *std.Io.Writer, result: *const parser.ParseResult) !void {
    const b = &result.builder;

    try w.writeAll("; Feature declarations\n");
    for (b.ordered_features.items) |name| {
        try w.writeAll("(declare-const ");
        try writeFeatureIdent(alloc, w, name);
        try w.writeAll(" Bool)\n");
    }

    var val_features = std.ArrayList([]const u8).empty;
    for (b.ordered_features.items) |name| {
        const info = b.hierarchy.get(name).?;
        if (valueSort(info.feature_type)) |_| try val_features.append(alloc, name);
    }
    std.mem.sort([]const u8, val_features.items, {}, lessThanStr);
    if (val_features.items.len > 0) {
        try w.writeAll("\n; Typed-feature value declarations\n");
        for (val_features.items) |name| {
            const info = b.hierarchy.get(name).?;
            const val_name = try std.fmt.allocPrint(alloc, "{s}_val", .{try cleanName(alloc, name)});
            try w.writeAll("(declare-const ");
            try emitIdent(w, val_name);
            try w.print(" {s})\n", .{valueSort(info.feature_type).?});
        }
    }

    for (result.constraints) |c| try checkReferences(b, c.full);
    for (b.feature_local_constraints.items) |flc| try checkReferences(b, flc.full);

    // Attribute vars: every feature-declared value attribute. Sort is inferred per attribute from the first declared value
    // found for it; a constraint-only reference with no matching declared
    // value falls back to Int.
    var attr_sorts = std.StringHashMap([]const u8).init(alloc);
    for (b.ordered_features.items) |name| {
        const info = b.hierarchy.get(name).?;
        for (info.attributes.items) |a| {
            if (!isScalarValue(a.value)) continue;
            const key = try cleanName(alloc, try std.fmt.allocPrint(alloc, "{s}.{s}", .{ name, a.key }));
            if (!attr_sorts.contains(key)) try attr_sorts.put(key, inferValueSort(a.value));
        }
    }
    var attr_names = std.ArrayList([]const u8).empty;
    var attr_it = attr_sorts.keyIterator();
    while (attr_it.next()) |k| try attr_names.append(alloc, k.*);
    std.mem.sort([]const u8, attr_names.items, {}, lessThanStr);
    if (attr_names.items.len > 0) {
        try w.writeAll("\n; Attribute declarations\n");
        for (attr_names.items) |name| {
            try w.writeAll("(declare-const ");
            try emitIdent(w, name);
            try w.print(" {s})\n", .{attr_sorts.get(name).?});
        }
    }

    var wrote_attr_asserts = false;
    for (b.ordered_features.items) |name| {
        const info = b.hierarchy.get(name).?;
        for (info.attributes.items) |a| {
            if (!isScalarValue(a.value)) continue;
            if (!wrote_attr_asserts) {
                try w.writeAll("\n; Attribute value constraints\n");
                wrote_attr_asserts = true;
            }
            const key = try std.fmt.allocPrint(alloc, "{s}.{s}", .{ name, a.key });
            try w.writeAll("(assert (= ");
            try writeFeatureIdent(alloc, w, key);
            try w.writeAll(" ");
            if (a.value.len > 0 and (a.value[0] == '\'' or a.value[0] == '"')) {
                try writeStringLiteral(w, a.value);
            } else if (isBoolLiteral(a.value)) {
                try w.writeAll(a.value);
            } else {
                try writeNumeral(w, a.value);
            }
            try w.writeAll("))\n");
        }
    }

    if (b.root) |root| {
        try w.writeAll("\n; Root feature must be selected\n(assert ");
        try writeFeatureIdent(alloc, w, root);
        try w.writeAll(")\n");
    }

    try w.writeAll("\n; Hierarchy constraints\n");
    for (b.ordered_features.items) |name| {
        const info = b.hierarchy.get(name).?;
        for (info.children.items) |edge| {
            try writeAssertImplies(alloc, w, edge.name, name);
            if (edge.kind == .mandatory) {
                try writeAssertImplies(alloc, w, name, edge.name);
            }
        }
        for (info.groups.items) |g| {
            if (g.kind != .or_group and g.kind != .xor_group) continue;
            try writeAssertGroupOr(alloc, w, name, g.members.items);
            if (g.kind == .xor_group) {
                for (g.members.items, 0..) |m1, i| {
                    for (g.members.items[i + 1 ..]) |m2| {
                        try writeAssertExclusion(alloc, w, m1, m2);
                    }
                }
            }
        }
    }

    if (b.cardinality_groups.items.len > 0) {
        try w.writeAll("\n; Group cardinalities\n");
        for (b.cardinality_groups.items) |cg| try writeCardinalityGroup(alloc, w, cg);
    }

    if (result.constraints.len > 0) {
        try w.writeAll("\n; Constraints\n");
        for (result.constraints) |c| {
            try w.writeAll("(assert ");
            try writeNode(alloc, w, b, c.full);
            try w.writeAll(")\n");
        }
    }

    // Feature-local `constraint`/`constraints` attributes: unrestricted
    // SMT-LIB has no Boolean-only ceiling to fall back on for these (unlike
    // uvl2cnf, which needs --conversion to extract them at all), so they're
    // always written -- same unconditional-assert treatment as top-level
    // constraints, matching uvl2cnf --conversion's semantics of folding
    // them in as ordinary constraints rather than scoping them to the
    // owning feature's selection.
    if (b.feature_local_constraints.items.len > 0) {
        try w.writeAll("\n; Feature-local constraint attributes\n");
        for (b.feature_local_constraints.items) |flc| {
            try w.writeAll("(assert ");
            try writeNode(alloc, w, b, flc.full);
            try w.writeAll(")\n");
        }
    }

    try w.writeAll("\n(check-sat)\n(get-model)\n");
}

const lexer = @import("lexer");

fn buildResult(alloc: Allocator, src: []const u8) !parser.ParseResult {
    const tokens = try lexer.tokenize(alloc, src);
    return parser.parseModel(alloc, tokens);
}

test "simple hierarchy + boolean constraint" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const src =
        \\features
        \\    Root
        \\        mandatory
        \\            A
        \\        optional
        \\            B
        \\
        \\constraints
        \\    A => B
        \\
    ;
    const result = try buildResult(alloc, src);
    var aw = std.Io.Writer.Allocating.init(alloc);
    try writeSmt(alloc, &aw.writer, &result);
    const text = aw.written();

    try std.testing.expect(std.mem.indexOf(u8, text, "(declare-const Root Bool)") != null);
    try std.testing.expect(std.mem.indexOf(u8, text, "(assert Root)") != null);
    try std.testing.expect(std.mem.indexOf(u8, text, "(assert (=> A Root))") != null);
    try std.testing.expect(std.mem.indexOf(u8, text, "(assert (=> Root A))") != null);
    try std.testing.expect(std.mem.indexOf(u8, text, "(assert (=> B Root))") != null);
    try std.testing.expect(std.mem.indexOf(u8, text, "(assert (=> A B))") != null);
    try std.testing.expect(std.mem.indexOf(u8, text, "(check-sat)") != null);
}

test "feature-local constraint attribute is always written, unlike uvl2cnf's default" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const src =
        \\features
        \\    Root
        \\        optional
        \\            A {constraint B}
        \\            B
        \\
    ;
    const result = try buildResult(alloc, src);
    try std.testing.expectEqual(@as(usize, 1), result.builder.feature_local_constraints.items.len);

    var aw = std.Io.Writer.Allocating.init(alloc);
    try writeSmt(alloc, &aw.writer, &result);
    const text = aw.written();

    try std.testing.expect(std.mem.indexOf(u8, text, "; Feature-local constraint attributes") != null);
    try std.testing.expect(std.mem.indexOf(u8, text, "(assert B)") != null);
}

test "typed feature comparison uses the _val companion const" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const src =
        \\features
        \\    Root
        \\        optional
        \\            Integer Watt
        \\
        \\constraints
        \\    Watt > 3
        \\
    ;
    const result = try buildResult(alloc, src);
    var aw = std.Io.Writer.Allocating.init(alloc);
    try writeSmt(alloc, &aw.writer, &result);
    const text = aw.written();

    try std.testing.expect(std.mem.indexOf(u8, text, "(declare-const Watt_val Int)") != null);
    try std.testing.expect(std.mem.indexOf(u8, text, "(> Watt_val 3)") != null);
}

test "or/xor groups render as an or-assert plus pairwise exclusions" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const src =
        \\features
        \\    Root
        \\        alternative
        \\            A
        \\            B
        \\
    ;
    const result = try buildResult(alloc, src);
    var aw = std.Io.Writer.Allocating.init(alloc);
    try writeSmt(alloc, &aw.writer, &result);
    const text = aw.written();

    try std.testing.expect(std.mem.indexOf(u8, text, "(assert (=> Root (or A B)))") != null);
    try std.testing.expect(std.mem.indexOf(u8, text, "(assert (not (and A B)))") != null);
}

test "attribute value assertion and sum aggregate expansion" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const src =
        \\features
        \\    Root {Power 10}
        \\        optional
        \\            A {Power 5}
        \\
        \\constraints
        \\    sum(Power) > 12
        \\
    ;
    const result = try buildResult(alloc, src);
    var aw = std.Io.Writer.Allocating.init(alloc);
    try writeSmt(alloc, &aw.writer, &result);
    const text = aw.written();

    try std.testing.expect(std.mem.indexOf(u8, text, "(assert (= Root.Power 10))") != null);
    try std.testing.expect(std.mem.indexOf(u8, text, "(assert (= A.Power 5))") != null);
    // Root is mandatory/root -> contributes directly; A is optional -> ite.
    try std.testing.expect(std.mem.indexOf(u8, text, "Root.Power") != null);
    try std.testing.expect(std.mem.indexOf(u8, text, "(ite A A.Power 0)") != null);
}

test "negative numeral is wrapped in (- n) form" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const src =
        \\features
        \\    Root
        \\        optional
        \\            Integer X
        \\
        \\constraints
        \\    X > -3
        \\
    ;
    const result = try buildResult(alloc, src);
    var aw = std.Io.Writer.Allocating.init(alloc);
    try writeSmt(alloc, &aw.writer, &result);
    const text = aw.written();
    try std.testing.expect(std.mem.indexOf(u8, text, "(> X_val (- 3))") != null);
}

test "quoted feature name becomes a valid SMT-LIB symbol" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const src =
        \\features
        \\    "My Root"
        \\        optional
        \\            A
        \\
    ;
    const result = try buildResult(alloc, src);
    var aw = std.Io.Writer.Allocating.init(alloc);
    try writeSmt(alloc, &aw.writer, &result);
    const text = aw.written();
    try std.testing.expect(std.mem.indexOf(u8, text, "(declare-const |My Root| Bool)") != null);
    try std.testing.expect(std.mem.indexOf(u8, text, "(assert |My Root|)") != null);
    try std.testing.expect(std.mem.indexOf(u8, text, "\"My Root\"") == null);
}

test "string-valued attribute is declared as String, not Int" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const src =
        \\features
        \\    Root {tag 'v1'}
        \\        optional
        \\            A
        \\
    ;
    const result = try buildResult(alloc, src);
    var aw = std.Io.Writer.Allocating.init(alloc);
    try writeSmt(alloc, &aw.writer, &result);
    const text = aw.written();
    try std.testing.expect(std.mem.indexOf(u8, text, "(declare-const Root.tag String)") != null);
    try std.testing.expect(std.mem.indexOf(u8, text, "(assert (= Root.tag \"v1\"))") != null);
}
