//! UVL -> the "old" feature-model formats: FeatureIDE XML and SXFM
//! (S.P.L.O.T.). The inverse of featuremodel.zig, backing `uvl2old`.
//!
//! Only the Boolean language level survives (features, mandatory/optional
//! children, or/alternative groups, Boolean cross-tree constraints,
//! `{abstract}`), plus plain `key value` attributes for FeatureIDE. Typed
//! features and arithmetic/attribute constraints are dropped with a warning.
//!
//! Feature cardinality is rewritten first, as for `uvl2cnf`: `[0..1]` and
//! `[1..1]` become optional and mandatory, and larger ones are written as
//! clones (`F@1`, ...) when `conversion` and `risky` are set, else dropped
//! with a warning.
//!
//! Group cardinalities `[a..b]` follow the same rule as `uvl2cnf`: nothing
//! is encoded implicitly. SXFM has them natively (`:g [a,b]`) and keeps
//! them; FeatureIDE XML (and FeatJAR, its successor, whose XML format has
//! no such construct either) cannot express them, so the bound is dropped
//! with a warning unless `conversion` is set, which encodes it (and
//! feature-local `constraint` attributes) as ordinary constraints -- the
//! CLI's `--conversion`.
//!
//! A group must be the only thing under its feature: a feature that
//! combines a group with mandatory/optional children, or has several
//! groups, is rejected for both targets.
//!
//! Feature attributes are written the way FeatJAR does: `<property
//! namespace data-type key value/>` children of the feature.

const std = @import("std");
const diag = @import("diag");
const Allocator = std.mem.Allocator;
const lexer = @import("lexer");
const parser = @import("parser");
const builder_mod = @import("builder");
const constraint = @import("constraint");
const cnf = @import("cnf");
const conversion = @import("conversion");
pub const setLimits = builder_mod.setLimits;
const featuremodel = @import("featuremodel");

pub const lastDiagnostic = featuremodel.lastDiagnostic;

pub const Format = enum { featureide, sxfm };

pub const Error = anyerror;

pub const WriteError = error{UnsupportedStructure};

const Builder = builder_mod.Builder;
const HInfo = builder_mod.HInfo;

/// UVL source -> FeatureIDE XML / SXFM text, allocated with `out_alloc`.
pub fn convert(scratch: Allocator, out_alloc: Allocator, source: []const u8, format: Format, do_conversion: bool, risky: bool) Error![]const u8 {
    featuremodel.clearDiagnostic();
    const tokens = try lexer.tokenize(scratch, source);
    const parsed = try parser.parseModel(scratch, tokens);
    if (parsed.builder.root == null) return error.NoFeatures;
    const result = try parser.expand.run(scratch, &parsed, do_conversion and risky);

    var ctx = try Ctx.init(scratch, &result, do_conversion, format);
    ctx.risky = risky;
    var aw = std.Io.Writer.Allocating.init(out_alloc);
    defer aw.deinit();
    const w = &aw.writer;
    switch (format) {
        .featureide => try ctx.writeFeatureIde(w),
        .sxfm => try ctx.writeSxfm(w),
    }
    return aw.toOwnedSlice() catch error.OutOfMemory;
}

/// Display form of a parsed feature name: the lexer keeps the surrounding
/// quotes of `"quoted names"`, the legacy formats want the bare text.
fn bare(name: []const u8) []const u8 {
    if (name.len >= 2 and (name[0] == '"' or name[0] == '\'') and name[name.len - 1] == name[0])
        return name[1 .. name.len - 1];
    return name;
}

const Ctx = struct {
    alloc: Allocator,
    result: *const parser.ParseResult,
    b: *const Builder,
    /// Variable id of each feature (as in `uvl2cnf`), for constraint output
    /// and for SXFM feature IDs.
    ids: std.StringHashMap(i32),
    /// Cardinality groups by parent name.
    card_by_parent: std.StringHashMap(std.ArrayList(*const builder_mod.CardinalityGroup)),
    /// Clauses from converting what the target format can't express itself
    /// (only with `conversion`).
    extra_clauses: std.ArrayList([]i32) = .empty,
    conversion: bool,
    risky: bool = false,
    format: Format = .featureide,

    fn init(alloc: Allocator, result: *const parser.ParseResult, do_conversion: bool, format: Format) Error!Ctx {
        var ctx: Ctx = .{
            .conversion = do_conversion,
            .format = format,
            .alloc = alloc,
            .result = result,
            .b = &result.builder,
            .ids = try cnf.assignIds(alloc, &result.builder.features),
            .card_by_parent = std.StringHashMap(std.ArrayList(*const builder_mod.CardinalityGroup)).init(alloc),
        };
        for (result.builder.cardinality_groups.items) |*cg| {
            const gop = try ctx.card_by_parent.getOrPut(cg.parent);
            if (!gop.found_existing) gop.value_ptr.* = .empty;
            try gop.value_ptr.append(alloc, cg);
        }
        return ctx;
    }

    fn warnDropped(self: *const Ctx) void {
        const b = self.b;
        if (b.typed_feature_count > 0) diag.warn(.unsupported_construct, .{}, "Info: uvl2old: ", "{d} typed feature(s) written as plain features", .{b.typed_feature_count});
        if (self.format == .sxfm and b.attributed_feature_count > 0) diag.warn(.dropped_attribute, .{}, "Info: uvl2old: ", "attributes of {d} feature(s) dropped (SXFM has none)", .{b.attributed_feature_count});
        if (b.cardinality_feature_count > 0) diag.warn(.dropped_cardinality, .{}, "Warning: uvl2old: ", "{d} feature cardinality annotation(s) above 1 dropped (pass " ++ diag.names.conversion_risky ++ " to write the clones)", .{b.cardinality_feature_count});
    }

    /// The Boolean constraints as ASTs; non-Boolean ones are reported and
    /// dropped. With `conversion`, feature-local constraints -- and, for
    /// targets without native group cardinality (FeatureIDE), the cardinality
    /// bounds -- are appended to `extra_clauses`.
    fn collectConstraints(self: *Ctx, nodes: *std.ArrayList(*constraint.Node), encode_cardinality: bool) Error!void {
        for (self.result.constraints) |info| {
            if (info.node) |n| {
                try nodes.append(self.alloc, n);
            } else {
                diag.warn(.dropped_constraint, .{ .line = info.text_line }, "Warning: uvl2old: ", "dropping non-Boolean constraint at line {d}: {s}", .{ info.text_line, info.text });
            }
        }
        if (encode_cardinality) {
            const n = self.b.cardinality_groups.items.len;
            if (self.conversion) {
                if (n > 0 and !self.risky) return error.NeedsRisky;
                for (self.b.cardinality_groups.items) |cg| {
                    try conversion.emitCardinalityGroupClauses(self.alloc, cg, &self.ids, &self.extra_clauses);
                }
                if (n > 0) diag.print("Info: uvl2old: {d} group cardinality range(s) converted to constraints\n", .{n});
            } else if (n > 0) {
                diag.warn(.dropped_cardinality, .{}, "Warning: uvl2old: ", "{d} group(s) use a cardinality range ([i..j]) that FeatureIDE XML cannot express; the bound is not written (pass " ++ diag.names.conversion ++ " to encode it as constraints)", .{n});
            }
        }
        if (self.conversion) {
            try conversion.emitFeatureLocalConstraintClauses(self.alloc, self.b.feature_local_constraints.items, &self.ids, &self.extra_clauses);
        } else if (self.b.constraint_attribute_count > 0) {
            diag.warn(.dropped_constraint, .{}, "Warning: uvl2old: ", "{d} feature-local `constraint` attribute(s) dropped (pass " ++ diag.names.conversion ++ " to convert them)", .{self.b.constraint_attribute_count});
        }
    }

    fn idToName(self: *const Ctx) !std.AutoHashMap(i32, []const u8) {
        var m = std.AutoHashMap(i32, []const u8).init(self.alloc);
        var it = self.ids.iterator();
        while (it.next()) |e| try m.put(e.value_ptr.*, e.key_ptr.*);
        return m;
    }

    // ------------------------------------------------------------------
    // Feature tree walking shared by both writers
    // ------------------------------------------------------------------

    const Group = struct { kind: builder_mod.GroupKind, members: []const []const u8 };

    /// How a feature's children are arranged: plain mandatory/optional
    /// children, or/alternative groups, cardinality groups. `layout` rejects
    /// anything but plain children only, or a single group only.
    const Layout = struct {
        info: *const HInfo,
        plain: std.ArrayList(builder_mod.ChildEdge) = .empty,
        groups: std.ArrayList(Group) = .empty,
        card: std.ArrayList(*const builder_mod.CardinalityGroup) = .empty,
    };

    fn layout(self: *Ctx, name: []const u8) Error!Layout {
        const info = self.b.hierarchy.getPtr(name).?;
        var l: Layout = .{ .info = info };
        var in_group = std.StringHashMap(void).init(self.alloc);
        for (info.groups.items) |g| {
            if (g.kind != .or_group and g.kind != .xor_group) continue;
            try l.groups.append(self.alloc, .{ .kind = g.kind, .members = g.members.items });
            for (g.members.items) |m| try in_group.put(m, {});
        }
        // Members of a cardinality group are plain optional children in the
        // hierarchy.
        if (self.card_by_parent.get(name)) |list| {
            for (list.items) |cg| {
                if (cg.members.items.len == 0) continue;
                try l.card.append(self.alloc, cg);
                for (cg.members.items) |m| try in_group.put(m, {});
            }
        }
        for (info.children.items) |c| {
            if (!in_group.contains(c.name)) try l.plain.append(self.alloc, c);
        }
        const n_groups = l.groups.items.len + l.card.items.len;
        if (n_groups > 1 or (n_groups == 1 and l.plain.items.len > 0)) {
            return featuremodel.fail(error.UnsupportedStructure,
                \\Feature '{s}' has {s}. FeatureIDE XML and SXFM allow a feature either plain mandatory/optional children or exactly one group; restructure the UVL model, e.g. put the group under a new child feature.
            , .{ bare(name), if (n_groups > 1) "several groups" else "a group next to mandatory/optional children" });
        }
        return l;
    }

    // ------------------------------------------------------------------
    // FeatureIDE XML
    // ------------------------------------------------------------------

    fn writeFeatureIde(self: *Ctx, w: *std.Io.Writer) Error!void {
        self.warnDropped();
        var nodes = std.ArrayList(*constraint.Node).empty;
        try self.collectConstraints(&nodes, true);

        const e = error.OutOfMemory;
        w.writeAll("<?xml version=\"1.0\" encoding=\"UTF-8\" standalone=\"no\"?>\n<featureModel>\n\t<properties/>\n\t<struct>\n") catch return e;
        try self.fideFeature(w, self.b.root.?, 2, .root);
        w.writeAll("\t</struct>\n\t<constraints>\n") catch return e;
        for (nodes.items) |n| {
            w.writeAll("\t\t<rule>\n") catch return e;
            try fideNode(w, n, 3);
            w.writeAll("\t\t</rule>\n") catch return e;
        }
        var names = try self.idToName();
        for (self.extra_clauses.items) |c| {
            w.writeAll("\t\t<rule>\n") catch return e;
            if (c.len == 1) {
                try fideLit(w, c[0], &names, 3);
            } else {
                indent(w, 3) catch return e;
                w.writeAll("<disj>\n") catch return e;
                for (c) |l| try fideLit(w, l, &names, 4);
                indent(w, 3) catch return e;
                w.writeAll("</disj>\n") catch return e;
            }
            w.writeAll("\t\t</rule>\n") catch return e;
        }
        w.writeAll("\t</constraints>\n</featureModel>\n") catch return e;
    }

    const Slot = enum { root, mandatory, optional, member };

    fn fideAttrs(w: *std.Io.Writer, name: []const u8, slot: Slot, is_abstract: bool) !void {
        if (is_abstract) try w.writeAll(" abstract=\"true\"");
        if (slot == .root or slot == .mandatory) try w.writeAll(" mandatory=\"true\"");
        try w.writeAll(" name=\"");
        try writeXmlAttr(w, bare(name));
        try w.writeByte('"');
    }

    /// The `key value` attributes FeatureIDE can carry (everything but
    /// `abstract`, which is a flag), as (key, type, value-without-quotes).
    const FideAttr = struct { key: []const u8, type_name: []const u8, value: []const u8 };

    fn fideAttrs2(self: *Ctx, info: *const HInfo, quiet: bool) !std.ArrayList(FideAttr) {
        var out = std.ArrayList(FideAttr).empty;
        for (info.attributes.items) |a| {
            const key = std.mem.trim(u8, a.key, "\""); // a quoted name
            if (std.mem.eql(u8, key, "abstract")) continue;
            const v = a.value;
            if (v.len >= 2 and (v[0] == '\'' or v[0] == '"') and v[v.len - 1] == v[0]) {
                try out.append(self.alloc, .{ .key = key, .type_name = "string", .value = v[1 .. v.len - 1] });
            } else if (std.mem.eql(u8, v, "true") or std.mem.eql(u8, v, "false")) {
                try out.append(self.alloc, .{ .key = key, .type_name = "boolean", .value = v });
            } else if (std.fmt.parseInt(i64, v, 10)) |_| {
                try out.append(self.alloc, .{ .key = key, .type_name = "long", .value = v });
            } else |_| if (std.fmt.parseFloat(f64, v)) |_| {
                try out.append(self.alloc, .{ .key = key, .type_name = "double", .value = v });
            } else |_| {
                if (!quiet) diag.warn(.dropped_attribute, .{}, "Warning: uvl2old: ", "dropping attribute '{s}' with a non-scalar value", .{a.key});
            }
        }
        return out;
    }

    fn fideFeature(self: *Ctx, w: *std.Io.Writer, name: []const u8, depth: usize, slot: Slot) Error!void {
        const e = error.OutOfMemory;
        const l = try self.layout(name);
        const info = l.info;

        // A cardinality group has no FeatureIDE element: its members are
        // plain optional children (the bound is dropped or encoded, see
        // `collectConstraints`).
        const card: ?*const builder_mod.CardinalityGroup = if (l.card.items.len == 1) l.card.items[0] else null;

        const tag: []const u8 = if (l.plain.items.len == 0 and l.groups.items.len == 0 and card == null)
            "feature"
        else if (l.groups.items.len == 1)
            (if (l.groups.items[0].kind == .or_group) "or" else "alt")
        else
            "and";

        const attrs = try self.fideAttrs2(info, false);
        indent(w, depth) catch return e;
        w.print("<{s}", .{tag}) catch return e;
        fideAttrs(w, name, slot, info.is_abstract) catch return e;
        if (attrs.items.len == 0 and card == null and std.mem.eql(u8, tag, "feature")) {
            w.writeAll("/>\n") catch return e;
            return;
        }
        w.writeAll(">\n") catch return e;

        for (attrs.items) |a| {
            indent(w, depth + 1) catch return e;
            w.print("<property namespace=\"{s}\" data-type=\"{s}\" key=\"", .{ featuremodel.attr_namespace, a.type_name }) catch return e;
            writeXmlAttr(w, a.key) catch return e;
            w.writeAll("\" value=\"") catch return e;
            writeXmlAttr(w, a.value) catch return e;
            w.writeAll("\"/>\n") catch return e;
        }
        if (card) |cg| {
            for (cg.members.items) |m| try self.fideFeature(w, m, depth + 1, .optional);
        } else if (l.groups.items.len == 1) {
            for (l.groups.items[0].members) |m| try self.fideFeature(w, m, depth + 1, .member);
        } else {
            for (l.plain.items) |c| {
                try self.fideFeature(w, c.name, depth + 1, if (c.kind == .mandatory) .mandatory else .optional);
            }
        }
        indent(w, depth) catch return e;
        w.print("</{s}>\n", .{tag}) catch return e;
    }

    fn fideLit(w: *std.Io.Writer, lit: i32, names: *const std.AutoHashMap(i32, []const u8), depth: usize) Error!void {
        const e = error.OutOfMemory;
        const name = names.get(@intCast(@abs(lit))).?;
        if (lit < 0) {
            indent(w, depth) catch return e;
            w.writeAll("<not>\n") catch return e;
            try fideVar(w, name, depth + 1);
            indent(w, depth) catch return e;
            w.writeAll("</not>\n") catch return e;
        } else try fideVar(w, name, depth);
    }

    fn fideVar(w: *std.Io.Writer, name: []const u8, depth: usize) Error!void {
        const e = error.OutOfMemory;
        indent(w, depth) catch return e;
        w.writeAll("<var>") catch return e;
        writeXmlText(w, bare(name)) catch return e;
        w.writeAll("</var>\n") catch return e;
    }

    fn fideNode(w: *std.Io.Writer, n: *const constraint.Node, depth: usize) Error!void {
        const e = error.OutOfMemory;
        switch (n.*) {
            .lit => |name| try fideVar(w, name, depth),
            .not => |inner| {
                indent(w, depth) catch return e;
                w.writeAll("<not>\n") catch return e;
                try fideNode(w, inner, depth + 1);
                indent(w, depth) catch return e;
                w.writeAll("</not>\n") catch return e;
            },
            .and_, .or_, .implies, .equiv => {
                const tag: []const u8, const kids: [2]*constraint.Node = switch (n.*) {
                    .and_ => |k| .{ "conj", k },
                    .or_ => |k| .{ "disj", k },
                    .implies => |k| .{ "imp", k },
                    .equiv => |k| .{ "eq", k },
                    else => unreachable,
                };
                indent(w, depth) catch return e;
                w.print("<{s}>\n", .{tag}) catch return e;
                try fideNode(w, kids[0], depth + 1);
                try fideNode(w, kids[1], depth + 1);
                indent(w, depth) catch return e;
                w.print("</{s}>\n", .{tag}) catch return e;
            },
            .cmp, .invalid => unreachable, // filtered: such constraints have node == null
        }
    }

    // ------------------------------------------------------------------
    // SXFM
    // ------------------------------------------------------------------

    fn writeSxfm(self: *Ctx, w: *std.Io.Writer) Error!void {
        self.warnDropped();
        var nodes = std.ArrayList(*constraint.Node).empty;
        try self.collectConstraints(&nodes, false);

        const e = error.OutOfMemory;
        const root = self.b.root.?;
        w.writeAll("<feature_model name=\"") catch return e;
        writeXmlAttr(w, bare(root)) catch return e;
        w.writeAll("\">\n<feature_tree>\n") catch return e;
        try self.sxfmFeature(w, root, 0, 'r');
        w.writeAll("</feature_tree>\n<constraints>\n") catch return e;

        var n: usize = 0;
        for (nodes.items) |node| {
            const cls = constraint.generateClauses(self.alloc, &self.ids, node) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => {
                    diag.warn(.dropped_constraint, .{}, "Warning: uvl2old: ", "dropping a constraint over an unknown feature", .{});
                    continue;
                },
            };
            for (cls) |c| {
                n += 1;
                try self.sxfmClause(w, n, c);
            }
        }
        for (self.extra_clauses.items) |c| {
            n += 1;
            try self.sxfmClause(w, n, c);
        }
        w.writeAll("</constraints>\n</feature_model>\n") catch return e;
    }

    fn sxfmId(self: *const Ctx, name: []const u8) i32 {
        return self.ids.get(name).?;
    }

    fn sxfmClause(self: *Ctx, w: *std.Io.Writer, n: usize, clause: []const i32) Error!void {
        _ = self;
        const e = error.OutOfMemory;
        w.print("constraint_{d}:", .{n}) catch return e;
        for (clause, 0..) |l, i| {
            if (i > 0) w.writeAll(" or ") catch return e;
            if (l < 0) w.writeByte('~') catch return e;
            w.print("_id{d}", .{@abs(l)}) catch return e;
        }
        w.writeByte('\n') catch return e;
    }

    /// `kind`: 'r' root, 'm' mandatory, 'o' optional, ' ' group member.
    fn sxfmFeature(self: *Ctx, w: *std.Io.Writer, name: []const u8, depth: usize, kind: u8) Error!void {
        const e = error.OutOfMemory;
        const l = try self.layout(name);

        indent(w, depth) catch return e;
        if (kind == ' ') {
            w.writeAll(": ") catch return e;
        } else {
            w.print(":{c} ", .{kind}) catch return e;
        }
        w.print("{s}(_id{d})\n", .{ sxfmName(bare(name)), self.sxfmId(name) }) catch return e;

        for (l.plain.items) |c| {
            try self.sxfmFeature(w, c.name, depth + 1, if (c.kind == .mandatory) 'm' else 'o');
        }
        for (l.groups.items) |g| {
            indent(w, depth + 1) catch return e;
            w.writeAll(if (g.kind == .or_group) ":g [1,*]\n" else ":g [1,1]\n") catch return e;
            for (g.members) |m| try self.sxfmFeature(w, m, depth + 2, ' ');
        }
        for (l.card.items) |cg| {
            indent(w, depth + 1) catch return e;
            if (cg.range.max) |mx| {
                w.print(":g [{d},{d}]\n", .{ cg.range.min, mx }) catch return e;
            } else {
                w.print(":g [{d},*]\n", .{cg.range.min}) catch return e;
            }
            for (cg.members.items) |m| try self.sxfmFeature(w, m, depth + 2, ' ');
        }
    }
};

fn sxfmName(name: []const u8) []const u8 {
    return name; // SXFM reads `Name(ID)` at the last `(`; any text before is fine
}

fn indent(w: *std.Io.Writer, depth: usize) std.Io.Writer.Error!void {
    var i: usize = 0;
    while (i < depth) : (i += 1) try w.writeByte('\t');
}

fn writeXmlText(w: *std.Io.Writer, s: []const u8) std.Io.Writer.Error!void {
    for (s) |c| switch (c) {
        '&' => try w.writeAll("&amp;"),
        '<' => try w.writeAll("&lt;"),
        '>' => try w.writeAll("&gt;"),
        else => try w.writeByte(c),
    };
}

fn writeXmlAttr(w: *std.Io.Writer, s: []const u8) std.Io.Writer.Error!void {
    for (s) |c| switch (c) {
        '&' => try w.writeAll("&amp;"),
        '<' => try w.writeAll("&lt;"),
        '>' => try w.writeAll("&gt;"),
        '"' => try w.writeAll("&quot;"),
        else => try w.writeByte(c),
    };
}

test "FeatureIDE writer: groups, attributes and constraints" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src =
        "features\n    Root {abstract}\n        mandatory\n            M {Price 3.5, Name 'x', On true}\n        optional\n            O\n" ++
        "constraints\n    O => M\n    !(O & M)\n";
    const out = try convert(a, a, src, .featureide, false, false);
    try std.testing.expect(std.mem.indexOf(u8, out, "<property namespace=\"de.featjar.feature.model.FeatureModelAttributes.attributes\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "<and abstract=\"true\" mandatory=\"true\" name=\"Root\">") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "key=\"Price\" value=\"3.5\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "data-type=\"string\" key=\"Name\" value=\"x\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "data-type=\"boolean\" key=\"On\" value=\"true\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "<imp>") != null);
}

test "a group mixed with other children, or several groups, is rejected for both formats" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const mixed = "features\n    Root\n        mandatory\n            M\n        or\n            X\n            Y\n";
    const two = "features\n    Root\n        or\n            X\n            Y\n        alternative\n            P\n            Q\n";
    for ([_][]const u8{ mixed, two }) |src| {
        try std.testing.expectError(error.UnsupportedStructure, convert(a, a, src, .featureide, false, false));
        try std.testing.expectError(error.UnsupportedStructure, convert(a, a, src, .sxfm, false, false));
    }
}

test "group cardinality: native in SXFM, only encoded for FeatureIDE with conversion" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = "features\n    Root\n        [2..3]\n            A\n            B\n            C\n            D\n";
    const sx = try convert(a, a, src, .sxfm, false, false);
    try std.testing.expect(std.mem.indexOf(u8, sx, ":g [2,3]") != null);
    const plain = try convert(a, a, src, .featureide, false, false);
    try std.testing.expect(std.mem.indexOf(u8, plain, "<rule>") == null);
    try std.testing.expect(std.mem.indexOf(u8, plain, "<feature name=\"A\"/>") != null);
    const conv = try convert(a, a, src, .featureide, true, true);
    try std.testing.expect(std.mem.indexOf(u8, conv, "<rule>") != null);
}

test "SXFM writer: native groups and CNF constraints" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src =
        "features\n    Root\n        optional\n            O\n            G\n                alternative\n                    X\n                    Y\n" ++
        "            H\n                [2..3]\n                    P\n                    Q\n                    R\n" ++
        "constraints\n    X => O\n";
    const out = try convert(a, a, src, .sxfm, false, false);
    try std.testing.expect(std.mem.indexOf(u8, out, ":g [1,1]") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, ":g [2,3]") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, " or ") != null);
}
