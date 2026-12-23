//! Feature cardinality (`F cardinality [m..n]`), rewritten into a model
//! without it, so that SMT and CNF generation need no knowledge of it.
//! Semantics follow Benavides et al., "UVL: Feature modelling with the
//! universal variability language", JSS 2025, Section 5.2.
//!
//! The cardinality replaces mandatory/optional: `[0..1]` is optional,
//! `[1..1]` mandatory. A member of an or/alternative/cardinality group
//! stays one. For n > 1, `F` stays as "at least one instance" and gets the
//! clones `F@1`..`F@n`, each with its own copy of the subtree (`A@1`).
//! The clones fill up in order (`F@j+1 => F@j`).
//!
//! A constraint mentioning cloned features is copied for every combination
//! of the instances involved, guarded by their selection. If it also
//! mentions features outside them, one more copy is added in which each
//! such inner feature means "some instance": a helper feature `A` (or
//! `A@i` inside instance `i`) equal to the disjunction of the copies.

const std = @import("std");
const Allocator = std.mem.Allocator;
const builder_mod = @import("builder");
const constraint = @import("constraint");
const parser = @import("parser.zig");
const Builder = builder_mod.Builder;
const Node = constraint.Node;
const ArithNode = constraint.ArithNode;

pub const setLimits = builder_mod.setLimits;

pub const Error = error{
    UnboundedFeatureCardinality,
    TooManyFeatureInstances,
    InstanceNameCollision,
    ValueOfClonedFeature,
    AggregateScopeInsideClone,
} || Allocator.Error;

pub fn describe(err: anyerror) ?[]const u8 {
    return switch (err) {
        error.UnboundedFeatureCardinality => "unbounded feature cardinality ([m..*]) cannot be encoded",
        error.TooManyFeatureInstances => "feature cardinality expands to more than the allowed number of features or constraint copies (raise it with --max-instances, which needs --risky)",
        error.InstanceNameCollision => "a feature name collides with a generated instance name (name@index)",
        error.ValueOfClonedFeature => "a constraint uses the value of a cloned typed feature from outside its instance",
        error.AggregateScopeInsideClone => "an aggregate is scoped to a feature inside a cloned subtree",
        else => null,
    };
}

const Set = std.StringHashMap(void);

const Expansion = struct {
    alloc: Allocator,
    src: *const Builder,
    out: Builder,
    constraints: std.ArrayList(parser.ConstraintInfo) = .empty,
    helpers: Set,
    copies: usize = 0,

    /// The number of clones, or null if `name` is not cloned.
    fn clones(x: *const Expansion, name: []const u8) ?u32 {
        const info = x.src.hierarchy.get(name) orelse return null;
        const range = info.cardinality orelse return null;
        const max = range.max orelse return null;
        return if (max > 1) max else null;
    }

    /// Appends `suffix` to a name, inside its quotes if it has any.
    fn suffixed(x: *const Expansion, name: []const u8, suffix: []const u8) ![]const u8 {
        if (suffix.len == 0) return name;
        if (name.len > 1 and name[name.len - 1] == '"') {
            return std.mem.concat(x.alloc, u8, &.{ name[0 .. name.len - 1], suffix, "\"" });
        }
        return std.mem.concat(x.alloc, u8, &.{ name, suffix });
    }

    fn addFeature(x: *Expansion, name: []const u8, info: builder_mod.HInfo) !*builder_mod.HInfo {
        if (x.out.features.count() >= builder_mod.limits.max_instances) return error.TooManyFeatureInstances;
        const gop = try x.out.hierarchy.getOrPut(name);
        if (gop.found_existing) return error.InstanceNameCollision;
        gop.value_ptr.* = info;
        try x.out.features.put(name, {});
        try x.out.ordered_features.append(x.alloc, name);
        return gop.value_ptr;
    }

    fn isGrouped(x: *const Expansion, parent: []const u8, name: []const u8) bool {
        for (x.src.hierarchy.get(parent).?.groups.items) |g| {
            if (g.kind != .or_group and g.kind != .xor_group) continue;
            for (g.members.items) |m| {
                if (std.mem.eql(u8, m, name)) return true;
            }
        }
        for (x.src.cardinality_groups.items) |cg| {
            if (!std.mem.eql(u8, cg.parent, parent)) continue;
            for (cg.members.items) |m| {
                if (std.mem.eql(u8, m, name)) return true;
            }
        }
        return false;
    }

    fn expand(x: *Expansion, orig: []const u8, suffix: []const u8, parent: ?[]const u8) Error!void {
        const info = x.src.hierarchy.get(orig).?;
        const name = try x.suffixed(orig, suffix);
        const n = x.clones(orig) orelse {
            _ = try x.addFeature(name, .{
                .parent = parent,
                .feature_type = info.feature_type,
                .attributes = info.attributes,
                .is_abstract = info.is_abstract,
            });
            if (info.cardinality) |range| {
                if (range.max != null and range.max.? == 0) try x.forbid(name);
            }
            return x.expandBody(name, orig, suffix);
        };

        if (n > builder_mod.limits.max_instances) return error.TooManyFeatureInstances;
        _ = try x.addFeature(name, .{ .parent = parent });
        const required = @max(info.cardinality.?.min, 1);
        var previous: []const u8 = name;
        for (1..n + 1) |i| {
            const inner = try std.fmt.allocPrint(x.alloc, "{s}@{d}", .{ suffix, i });
            const clone = try x.suffixed(orig, inner);
            const kind: builder_mod.ChildType = if (i <= required) .mandatory else .optional;
            try x.out.hierarchy.getPtr(name).?.children.append(x.alloc, .{ .name = clone, .kind = kind });
            if (i > required + 1) try x.require(try x.binary(.implies, try x.lit(clone), try x.lit(previous)));
            previous = clone;
            _ = try x.addFeature(clone, .{
                .parent = name,
                .feature_type = info.feature_type,
                .attributes = info.attributes,
                .is_abstract = info.is_abstract,
            });
            try x.expandBody(clone, orig, inner);
        }
        // More required than there can be: never selectable.
        if (required > n) try x.forbid(name);
    }

    /// Copies `orig`'s children and groups below the new feature `name`.
    fn expandBody(x: *Expansion, name: []const u8, orig: []const u8, suffix: []const u8) Error!void {
        const info = x.src.hierarchy.get(orig).?;
        for (info.children.items) |edge| {
            var kind = edge.kind;
            if (x.src.hierarchy.get(edge.name).?.cardinality) |range| {
                if (!x.isGrouped(orig, edge.name)) kind = if (range.min == 0) .optional else .mandatory;
            }
            const child = try x.suffixed(edge.name, suffix);
            try x.out.hierarchy.getPtr(name).?.children.append(x.alloc, .{ .name = child, .kind = kind });
        }
        for (info.groups.items) |g| {
            const copy = try x.alloc.create(builder_mod.GroupEntry);
            copy.* = .{ .kind = g.kind };
            for (g.members.items) |m| try copy.members.append(x.alloc, try x.suffixed(m, suffix));
            try x.out.hierarchy.getPtr(name).?.groups.append(x.alloc, copy);
        }
        for (x.src.cardinality_groups.items) |cg| {
            if (!std.mem.eql(u8, cg.parent, orig)) continue;
            var copy = builder_mod.CardinalityGroup{ .parent = name, .range = cg.range };
            for (cg.members.items) |m| try copy.members.append(x.alloc, try x.suffixed(m, suffix));
            try x.out.cardinality_groups.append(x.alloc, copy);
        }
        for (info.children.items) |edge| try x.expand(edge.name, suffix, name);
    }

    fn lit(x: *const Expansion, name: []const u8) !*Node {
        const n = try x.alloc.create(Node);
        n.* = .{ .lit = name };
        return n;
    }

    fn binary(x: *const Expansion, comptime tag: std.meta.Tag(Node), a: *Node, b: *Node) !*Node {
        const n = try x.alloc.create(Node);
        n.* = @unionInit(Node, @tagName(tag), .{ a, b });
        return n;
    }

    /// Balanced, to keep the recursion over it shallow.
    fn join(x: *const Expansion, comptime tag: std.meta.Tag(Node), names: []const []const u8) !*Node {
        if (names.len == 1) return x.lit(names[0]);
        const half = names.len / 2;
        return x.binary(tag, try x.join(tag, names[0..half]), try x.join(tag, names[half..]));
    }

    fn require(x: *Expansion, node: *Node) !void {
        try x.constraints.append(x.alloc, .{
            .node = node,
            .full = node,
            .text_line = 0,
            .text = "feature cardinality",
            .saw_dot = false,
            .saw_comparison = false,
            .saw_bool_op = true,
        });
    }

    fn forbid(x: *Expansion, name: []const u8) !void {
        const n = try x.alloc.create(Node);
        n.* = .{ .not = try x.lit(name) };
        try x.require(n);
    }

    // ---- constraints ----

    const Ref = struct {
        /// The feature referred to, or owning the attribute.
        feature: []const u8,
        /// `.name` including the dot, or empty.
        attribute: []const u8,
    };

    fn split(x: *const Expansion, name: []const u8) ?Ref {
        if (x.src.hierarchy.contains(name)) return .{ .feature = name, .attribute = "" };
        const dot = std.mem.lastIndexOfScalar(u8, name, '.') orelse return null;
        if (!x.src.hierarchy.contains(name[0..dot])) return null;
        return .{ .feature = name[0..dot], .attribute = name[dot..] };
    }

    /// The cloned features above `name`, outermost first; `name` itself
    /// too if `self` and it is cloned.
    fn chain(x: *const Expansion, name: []const u8, self: bool) ![]const []const u8 {
        var list = std.ArrayList([]const u8).empty;
        var cur: ?[]const u8 = name;
        var include = self;
        while (cur) |c| {
            if (include and x.clones(c) != null) try list.append(x.alloc, c);
            include = true;
            cur = x.src.hierarchy.get(c).?.parent;
        }
        std.mem.reverse([]const u8, list.items);
        return list.items;
    }

    fn isTyped(x: *const Expansion, name: []const u8) bool {
        const t = x.src.hierarchy.get(name).?.feature_type orelse return false;
        return !std.mem.eql(u8, t, "Boolean");
    }

    /// The features a constraint refers to, by their selection (false) or
    /// by their value (true). Attributes and aggregates are not included:
    /// an attribute is the same in every instance, and an aggregate ranges
    /// over all of them.
    const Refs = std.StringHashMap(bool);

    fn addRef(x: *const Expansion, refs: *Refs, name: []const u8, value: bool) !void {
        const r = x.split(name) orelse return;
        if (r.attribute.len > 0) return;
        const gop = try refs.getOrPut(r.feature);
        const is_value = value and x.isTyped(r.feature);
        gop.value_ptr.* = is_value or (gop.found_existing and gop.value_ptr.*);
    }

    fn collect(x: *const Expansion, refs: *Refs, n: *const Node) !void {
        switch (n.*) {
            .lit => |name| try x.addRef(refs, name, false),
            .not => |a| try x.collect(refs, a),
            .and_, .or_, .implies, .equiv => |ab| {
                try x.collect(refs, ab[0]);
                try x.collect(refs, ab[1]);
            },
            .cmp => |c| {
                try x.collectArith(refs, c.lhs);
                try x.collectArith(refs, c.rhs);
            },
            .invalid => {},
        }
    }

    fn collectArith(x: *const Expansion, refs: *Refs, n: *const ArithNode) !void {
        switch (n.*) {
            .ref => |name| try x.addRef(refs, name, true),
            .add, .sub, .mul, .div => |ab| {
                try x.collectArith(refs, ab[0]);
                try x.collectArith(refs, ab[1]);
            },
            .aggregate => |agg| switch (agg.func) {
                .sum, .avg => {},
                .len, .floor, .ceil => try x.addRef(refs, agg.arg, true),
            },
            .num, .str => {},
        }
    }

    /// One copy of a constraint: the instance index of each cloned feature
    /// it is taken within.
    const Env = std.StringHashMap(u32);

    fn suffixFor(x: *const Expansion, env: *const Env, axes: []const []const u8) ![]const u8 {
        var out: []const u8 = "";
        for (axes) |axis| {
            const i = env.get(axis) orelse continue;
            out = try std.fmt.allocPrint(x.alloc, "{s}@{d}", .{ out, i });
        }
        return out;
    }

    /// The name standing for the feature `f` in the copy `env`.
    fn resolve(x: *Expansion, env: *const Env, f: []const u8, value: bool) Error![]const u8 {
        var missing: usize = 0;
        for (try x.chain(f, false)) |axis| {
            if (!env.contains(axis)) missing += 1;
        }
        const suffix = try x.suffixFor(env, try x.chain(f, true));
        if (missing == 0) return x.suffixed(f, suffix);
        if (value) return error.ValueOfClonedFeature;

        const helper = try x.suffixed(f, suffix);
        if (!x.helpers.contains(helper)) {
            try x.helpers.put(helper, {});
            _ = try x.addFeature(helper, .{});
            var names = std.ArrayList([]const u8).empty;
            var inner = try env.cloneWithAllocator(x.alloc);
            try x.allCopies(&inner, f, try x.chain(f, false), &names);
            try x.require(try x.binary(.equiv, try x.lit(helper), try x.join(.or_, names.items)));
        }
        return helper;
    }

    /// Every copy of `f` agreeing with `env`.
    fn allCopies(
        x: *Expansion,
        env: *Env,
        f: []const u8,
        axes: []const []const u8,
        out: *std.ArrayList([]const u8),
    ) Error!void {
        for (axes) |axis| {
            if (env.contains(axis)) continue;
            for (1..x.clones(axis).? + 1) |i| {
                try env.put(axis, @intCast(i));
                try x.allCopies(env, f, axes, out);
            }
            _ = env.remove(axis);
            return;
        }
        if (out.items.len >= builder_mod.limits.max_instances) return error.TooManyFeatureInstances;
        try out.append(x.alloc, try x.suffixed(f, try x.suffixFor(env, try x.chain(f, true))));
    }

    fn attributeName(x: *Expansion, env: *const Env, r: Ref) ![]const u8 {
        // Declared on every clone with the same value: take the one of the
        // current instance, else the first.
        var all = try env.cloneWithAllocator(x.alloc);
        const axes = try x.chain(r.feature, true);
        for (axes) |axis| {
            if (!all.contains(axis)) try all.put(axis, 1);
        }
        const name = try x.suffixed(r.feature, try x.suffixFor(&all, axes));
        return std.mem.concat(x.alloc, u8, &.{ name, r.attribute });
    }

    fn rewriteName(x: *Expansion, env: *const Env, name: []const u8, value: bool) Error![]const u8 {
        const r = x.split(name) orelse return name;
        if (r.attribute.len > 0) return x.attributeName(env, r);
        return x.resolve(env, r.feature, value and x.isTyped(r.feature));
    }

    fn rewrite(x: *Expansion, env: *const Env, n: *const Node) Error!*Node {
        const out = try x.alloc.create(Node);
        out.* = switch (n.*) {
            .lit => |name| .{ .lit = try x.rewriteName(env, name, false) },
            .not => |a| .{ .not = try x.rewrite(env, a) },
            .and_ => |ab| .{ .and_ = .{ try x.rewrite(env, ab[0]), try x.rewrite(env, ab[1]) } },
            .or_ => |ab| .{ .or_ = .{ try x.rewrite(env, ab[0]), try x.rewrite(env, ab[1]) } },
            .implies => |ab| .{ .implies = .{ try x.rewrite(env, ab[0]), try x.rewrite(env, ab[1]) } },
            .equiv => |ab| .{ .equiv = .{ try x.rewrite(env, ab[0]), try x.rewrite(env, ab[1]) } },
            .cmp => |c| blk: {
                const cmp = try x.alloc.create(constraint.Cmp);
                cmp.* = .{ .op = c.op, .lhs = try x.rewriteArith(env, c.lhs), .rhs = try x.rewriteArith(env, c.rhs) };
                break :blk .{ .cmp = cmp };
            },
            .invalid => .invalid,
        };
        return out;
    }

    fn rewriteArith(x: *Expansion, env: *const Env, n: *const ArithNode) Error!*ArithNode {
        const out = try x.alloc.create(ArithNode);
        out.* = switch (n.*) {
            .num => |t| .{ .num = t },
            .str => |t| .{ .str = t },
            .ref => |name| .{ .ref = try x.rewriteName(env, name, true) },
            .add => |ab| .{ .add = .{ try x.rewriteArith(env, ab[0]), try x.rewriteArith(env, ab[1]) } },
            .sub => |ab| .{ .sub = .{ try x.rewriteArith(env, ab[0]), try x.rewriteArith(env, ab[1]) } },
            .mul => |ab| .{ .mul = .{ try x.rewriteArith(env, ab[0]), try x.rewriteArith(env, ab[1]) } },
            .div => |ab| .{ .div = .{ try x.rewriteArith(env, ab[0]), try x.rewriteArith(env, ab[1]) } },
            .aggregate => |agg| blk: {
                var copy = agg;
                if (agg.scope) |s| {
                    if (x.src.hierarchy.contains(s)) {
                        for (try x.chain(s, false)) |axis| {
                            if (!env.contains(axis)) return error.AggregateScopeInsideClone;
                        }
                        copy.scope = try x.suffixed(s, try x.suffixFor(env, try x.chain(s, true)));
                    }
                }
                switch (agg.func) {
                    .sum, .avg => {},
                    .len, .floor, .ceil => copy.arg = try x.rewriteName(env, agg.arg, true),
                }
                break :blk .{ .aggregate = copy };
            },
        };
        return out;
    }

    /// The copies of `info` for every index combination of `axes`.
    fn instantiate(
        x: *Expansion,
        info: parser.ConstraintInfo,
        axes: []const []const u8,
        depth: usize,
        env: *Env,
        out: *std.ArrayList(parser.ConstraintInfo),
    ) Error!void {
        if (depth < axes.len) {
            for (1..x.clones(axes[depth]).? + 1) |i| {
                try env.put(axes[depth], @intCast(i));
                try x.instantiate(info, axes, depth + 1, env, out);
            }
            _ = env.remove(axes[depth]);
            return;
        }
        x.copies += 1;
        if (x.copies > builder_mod.limits.copies()) return error.TooManyFeatureInstances;

        var copy = info;
        copy.full = try x.rewrite(env, info.full);
        if (axes.len > 0) {
            const guard = try x.alloc.alloc([]const u8, axes.len);
            for (axes, guard) |axis, *g| g.* = try x.suffixed(axis, try x.suffixFor(env, try x.chain(axis, true)));
            copy.full = try x.binary(.implies, try x.join(.and_, guard), copy.full);
        }
        copy.node = if (info.node != null) copy.full else null;
        try out.append(x.alloc, copy);
    }

    fn translate(x: *Expansion, info: parser.ConstraintInfo, out: *std.ArrayList(parser.ConstraintInfo)) Error!void {
        var refs = Refs.init(x.alloc);
        try x.collect(&refs, info.full);

        // The cloned features to repeat the constraint over.
        var inside = Set.init(x.alloc);
        var it = refs.iterator();
        while (it.next()) |e| {
            for (try x.chain(e.key_ptr.*, e.value_ptr.*)) |axis| try inside.put(axis, {});
        }
        var axes = std.ArrayList([]const u8).empty;
        var shared = std.ArrayList([]const u8).empty;
        // Document order puts an outer cloned feature before the inner ones.
        for (x.src.ordered_features.items) |name| {
            if (!inside.contains(name)) continue;
            try axes.append(x.alloc, name);
            var all = true;
            var refs_it = refs.keyIterator();
            while (refs_it.next()) |f| {
                var found = false;
                for (try x.chain(f.*, true)) |axis| found = found or std.mem.eql(u8, axis, name);
                all = all and found;
            }
            if (all) try shared.append(x.alloc, name);
        }

        var env = Env.init(x.alloc);
        try x.instantiate(info, axes.items, 0, &env, out);
        // Something is referred to from outside: "some instance" as well.
        if (shared.items.len < axes.items.len) try x.instantiate(info, shared.items, 0, &env, out);
    }
};

// ---- unselected features ----
//
// A comparison holds only if every feature it refers to is selected: it is
// rewritten to `F1 & ... & Fn & comparison`. Direct references (`A.x`, the
// value of a typed feature, a Boolean attribute) are guarded before the
// clones are made, so that such a name gets the usual meaning of `A` there.
// `avg` needs one selected feature to average over, guarded afterwards, as
// it ranges over all instances.

const Guard = struct {
    alloc: Allocator,
    b: *const Builder,
    avg: bool,

    fn binary(g: Guard, comptime tag: std.meta.Tag(Node), a: *Node, b: *Node) !*Node {
        const n = try g.alloc.create(Node);
        n.* = @unionInit(Node, @tagName(tag), .{ a, b });
        return n;
    }

    fn lit(g: Guard, name: []const u8) !*Node {
        const n = try g.alloc.create(Node);
        n.* = .{ .lit = name };
        return n;
    }

    /// The feature `name` refers to the value of, if the guard is needed.
    fn owner(g: Guard, name: []const u8, value: bool) ?[]const u8 {
        const f = if (g.b.features.contains(name)) blk: {
            const t = g.b.hierarchy.get(name).?.feature_type orelse return null;
            if (!value or std.mem.eql(u8, t, "Boolean")) return null;
            break :blk name;
        } else blk: {
            const dot = std.mem.lastIndexOfScalar(u8, name, '.') orelse return null;
            if (!g.b.features.contains(name[0..dot])) return null;
            break :blk name[0..dot];
        };
        if (g.b.root) |root| {
            if (std.mem.eql(u8, root, f)) return null;
        }
        return f;
    }

    fn references(g: Guard, n: *const ArithNode, out: *std.StringArrayHashMapUnmanaged(void)) !void {
        switch (n.*) {
            .ref => |name| if (g.owner(name, true)) |f| try out.put(g.alloc, f, {}),
            .add, .sub, .mul, .div => |ab| {
                try g.references(ab[0], out);
                try g.references(ab[1], out);
            },
            .aggregate => |agg| switch (agg.func) {
                .sum, .avg => {},
                .len, .floor, .ceil => if (g.owner(agg.arg, true)) |f| try out.put(g.alloc, f, {}),
            },
            .num, .str => {},
        }
    }

    /// Requires, for every `avg` in `n`, one selected feature to average.
    fn averages(g: Guard, n: *const ArithNode, node: *Node) !*Node {
        switch (n.*) {
            .add, .sub, .mul, .div => |ab| return g.averages(ab[1], try g.averages(ab[0], node)),
            .aggregate => |agg| {
                if (agg.func != .avg) return node;
                const carriers = try builder_mod.aggregateCarriers(g.alloc, g.b, agg);
                const root = g.b.root.?;
                if (carriers.len == 0) {
                    const not_root = try g.alloc.create(Node);
                    not_root.* = .{ .not = try g.lit(root) };
                    return g.binary(.and_, try g.binary(.and_, try g.lit(root), not_root), node);
                }
                for (carriers) |c| {
                    if (std.mem.eql(u8, c, root)) return node;
                }
                return g.binary(.and_, try g.any(carriers), node);
            },
            else => return node,
        }
    }

    fn any(g: Guard, names: []const []const u8) !*Node {
        if (names.len == 1) return g.lit(names[0]);
        const half = names.len / 2;
        return g.binary(.or_, try g.any(names[0..half]), try g.any(names[half..]));
    }

    fn apply(g: Guard, n: *Node) Allocator.Error!*Node {
        switch (n.*) {
            .lit => |name| {
                if (g.avg or g.b.features.contains(name)) return n;
                const f = g.owner(name, false) orelse return n;
                return g.binary(.and_, try g.lit(f), n);
            },
            .not => |a| {
                const inner = try g.apply(a);
                if (inner == a) return n;
                const out = try g.alloc.create(Node);
                out.* = .{ .not = inner };
                return out;
            },
            inline .and_, .or_, .implies, .equiv => |ab, tag| {
                const lhs = try g.apply(ab[0]);
                const rhs = try g.apply(ab[1]);
                if (lhs == ab[0] and rhs == ab[1]) return n;
                return g.binary(tag, lhs, rhs);
            },
            .cmp => |c| {
                if (g.avg) return g.averages(c.rhs, try g.averages(c.lhs, n));
                var features: std.StringArrayHashMapUnmanaged(void) = .empty;
                try g.references(c.lhs, &features);
                try g.references(c.rhs, &features);
                var out = n;
                var i = features.count();
                while (i > 0) {
                    i -= 1;
                    out = try g.binary(.and_, try g.lit(features.keys()[i]), out);
                }
                return out;
            },
            .invalid => return n,
        }
    }
};

fn guardAll(alloc: Allocator, result: *const parser.ParseResult, avg: bool) !parser.ParseResult {
    var out = result.*;
    if (out.builder.root == null) return out;
    const g = Guard{ .alloc = alloc, .b = &result.builder, .avg = avg };
    const constraints = try alloc.dupe(parser.ConstraintInfo, result.constraints);
    for (constraints) |*c| {
        // A purely Boolean constraint (`node`) has nothing to guard.
        if (c.node == null) c.full = try g.apply(c.full);
    }
    out.constraints = constraints;
    var local: std.ArrayList(builder_mod.FeatureLocalConstraint) = .empty;
    try local.appendSlice(alloc, result.builder.feature_local_constraints.items);
    for (local.items) |*c| {
        if (c.node == null) c.full = try g.apply(c.full);
    }
    out.builder.feature_local_constraints = local;
    return out;
}

/// Returns `result` as the generators need it: comparisons require their
/// features, and feature cardinality is rewritten. Without `with_clones`
/// only the n <= 1 cases are applied; features needing clones stay counted
/// in `builder.cardinality_feature_count`.
pub fn run(alloc: Allocator, result: *const parser.ParseResult, with_clones: bool) !parser.ParseResult {
    const direct = try guardAll(alloc, result, false);
    const expanded = try cardinality(alloc, &direct, with_clones);
    return guardAll(alloc, &expanded, true);
}

fn cardinality(alloc: Allocator, result: *const parser.ParseResult, with_clones: bool) !parser.ParseResult {
    const src = &result.builder;
    if (src.cardinality_feature_count == 0 or src.root == null) return result.*;

    var remaining: usize = 0;
    var it = src.hierarchy.iterator();
    var copy_src = src.*;
    copy_src.hierarchy = try src.hierarchy.cloneWithAllocator(alloc);
    while (it.next()) |e| {
        const range = e.value_ptr.cardinality orelse continue;
        if (range.max != null and range.max.? <= 1) continue;
        if (!with_clones) {
            remaining += 1;
            // Leave it as written.
            copy_src.hierarchy.getPtr(e.key_ptr.*).?.cardinality = null;
        } else if (range.max == null) {
            return error.UnboundedFeatureCardinality;
        }
    }

    var x = Expansion{
        .alloc = alloc,
        .src = &copy_src,
        .out = Builder.init(alloc),
        .helpers = Set.init(alloc),
    };
    x.out.root = src.root;
    try x.expand(src.root.?, "", null);

    for (result.constraints) |info| try x.translate(info, &x.constraints);

    var local = std.ArrayList(parser.ConstraintInfo).empty;
    for (src.feature_local_constraints.items) |flc| {
        local.clearRetainingCapacity();
        try x.translate(.{
            .node = flc.node,
            .full = flc.full,
            .text_line = flc.text_line,
            .text = flc.text,
            .saw_dot = flc.saw_dot,
            .saw_comparison = flc.saw_comparison,
            .saw_bool_op = flc.saw_bool_op,
        }, &local);
        for (local.items) |c| {
            var copy = flc;
            copy.node = c.node;
            copy.full = c.full;
            try x.out.feature_local_constraints.append(alloc, copy);
        }
    }

    x.out.cardinality_group_count = src.cardinality_group_count;
    x.out.constraint_attribute_count = src.constraint_attribute_count;
    x.out.cardinality_feature_count = remaining;
    x.out.typed_feature_count = src.typed_feature_count;
    x.out.attributed_feature_count = src.attributed_feature_count;

    return .{ .builder = x.out, .constraints = x.constraints.items };
}
