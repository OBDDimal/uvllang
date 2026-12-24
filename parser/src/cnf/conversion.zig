//! `uvl2cnf --conversion` / `UVL(conversion=True)`: the conversion strategies
//! of Sundermann et al., SPLC'23 (Table 1) for group cardinality and
//! feature-local constraints, plus comparisons over attributes. See
//! README.md#non-boolean-constructs.
//!
//! Feature cardinality is rewritten before this, see parse/expand.zig.

const std = @import("std");
const diag = @import("diag");
const Allocator = std.mem.Allocator;
const builder_mod = @import("builder");
const constraint = @import("constraint");

const Node = constraint.Node;
const ArithNode = constraint.ArithNode;
const Builder = builder_mod.Builder;

var diagnostic_buf: [512]u8 = undefined;
var diagnostic_len: usize = 0;

/// Which construct the last refused conversion was about.
pub fn diagnostic() []const u8 {
    return diagnostic_buf[0..diagnostic_len];
}

pub fn refuse(err: anytype, comptime fmt: []const u8, args: anytype) @TypeOf(err) {
    const msg = std.fmt.bufPrint(&diagnostic_buf, fmt, args) catch diagnostic_buf[0..];
    diagnostic_len = msg.len;
    return err;
}

/// A constraint after evaluating its comparisons over constant attributes.
pub const Lowered = union(enum) { constant: bool, node: *Node };

pub const LowerError = error{
    /// Depends on the value of a typed feature, which is free.
    UsesTypedValue,
    /// Cannot be evaluated: division by zero, mismatched types, overflow.
    NotEvaluable,
    NeedsRisky,
    EnumerationTooLarge,
} || Allocator.Error;

/// Exact arithmetic, as in the SMT-LIB output.
const Rat = struct {
    n: i128,
    d: i128 = 1,

    fn make(n: i128, d: i128) LowerError!Rat {
        if (d == 0) return error.NotEvaluable;
        if (n == std.math.minInt(i128) or d == std.math.minInt(i128)) return error.NotEvaluable;
        var a: u128 = @abs(n);
        var b: u128 = @abs(d);
        while (b != 0) {
            const t = a % b;
            a = b;
            b = t;
        }
        const g: i128 = @intCast(a);
        const sign: i128 = if (d < 0) -1 else 1;
        return .{ .n = @divExact(n, g) * sign, .d = @divExact(d, g) * sign };
    }

    fn mul(a: i128, b: i128) LowerError!i128 {
        return std.math.mul(i128, a, b) catch error.NotEvaluable;
    }

    fn add(a: Rat, b: Rat) LowerError!Rat {
        const n = std.math.add(i128, try mul(a.n, b.d), try mul(b.n, a.d)) catch return error.NotEvaluable;
        return make(n, try mul(a.d, b.d));
    }

    fn parse(text: []const u8) LowerError!Rat {
        var n: i128 = 0;
        var d: i128 = 1;
        var fraction = false;
        var digits = false;
        for (text, 0..) |c, i| {
            if (c == '-' and i == 0) continue;
            if (c == '.' and !fraction) {
                fraction = true;
                continue;
            }
            if (!std.ascii.isDigit(c)) return error.NotEvaluable;
            digits = true;
            n = std.math.add(i128, try mul(n, 10), c - '0') catch return error.NotEvaluable;
            if (fraction) d = try mul(d, 10);
        }
        if (!digits) return error.NotEvaluable;
        return make(if (text[0] == '-') -n else n, d);
    }
};

const Value = union(enum) { num: Rat, str: []const u8, boolean: bool };

fn unquote(text: []const u8) []const u8 {
    if (text.len < 2) return text;
    return text[1 .. text.len - 1];
}

fn isTypedFeature(b: *const Builder, name: []const u8) bool {
    const info = b.hierarchy.get(name) orelse return false;
    const t = info.feature_type orelse return false;
    return !std.mem.eql(u8, t, "Boolean");
}

/// The declared value of the attribute reference `name`.
fn constantOf(b: *const Builder, name: []const u8) LowerError!Value {
    if (b.features.contains(name)) return if (isTypedFeature(b, name)) error.UsesTypedValue else error.NotEvaluable;
    const dot = constraint.lastDot(name) orelse return error.NotEvaluable;
    const info = b.hierarchy.get(name[0..dot]) orelse return error.NotEvaluable;
    for (info.attributes.items) |a| {
        if (!std.mem.eql(u8, a.key, name[dot + 1 ..])) continue;
        const v = a.value;
        if (std.mem.eql(u8, v, "true")) return .{ .boolean = true };
        if (std.mem.eql(u8, v, "false")) return .{ .boolean = false };
        if (v.len > 0 and (v[0] == '\'' or v[0] == '"')) return .{ .str = unquote(v) };
        return .{ .num = try Rat.parse(v) };
    }
    return error.NotEvaluable;
}

/// Running total of one `sum`/`avg` over a partial selection.
const Total = struct { sum: Rat = .{ .n = 0 }, count: u32 = 0 };

const Comparison = struct {
    alloc: Allocator,
    b: *const Builder,
    cmp: *const constraint.Cmp,
    aggregates: std.ArrayList(*const ArithNode) = .empty,
    /// What each carrier variable adds to each aggregate.
    weights: std.ArrayList([]?Rat) = .empty,
    vars: std.ArrayList([]const u8) = .empty,
    /// The totals of the root, which is always selected.
    base: []Total = &.{},

    fn findAggregates(c: *Comparison, n: *const ArithNode) !void {
        switch (n.*) {
            .add, .sub, .mul, .div => |ab| {
                try c.findAggregates(ab[0]);
                try c.findAggregates(ab[1]);
            },
            .aggregate => |agg| if (agg.func == .sum or agg.func == .avg) try c.aggregates.append(c.alloc, n),
            else => {},
        }
    }

    fn prepare(c: *Comparison) LowerError!void {
        try c.findAggregates(c.cmp.lhs);
        try c.findAggregates(c.cmp.rhs);
        const count = c.aggregates.items.len;
        c.base = try c.alloc.alloc(Total, count);
        @memset(c.base, .{});
        var index = std.StringHashMap(usize).init(c.alloc);
        for (c.aggregates.items, 0..) |n, i| {
            const agg = n.aggregate;
            for (try builder_mod.aggregateCarriers(c.alloc, c.b, agg)) |f| {
                const name = try std.fmt.allocPrint(c.alloc, "{s}.{s}", .{ f, agg.arg });
                const value = switch (try constantOf(c.b, name)) {
                    .num => |r| r,
                    else => return error.NotEvaluable,
                };
                if (c.b.root != null and std.mem.eql(u8, c.b.root.?, f)) {
                    c.base[i] = .{ .sum = try c.base[i].sum.add(value), .count = c.base[i].count + 1 };
                    continue;
                }
                const gop = try index.getOrPut(f);
                if (!gop.found_existing) {
                    gop.value_ptr.* = c.vars.items.len;
                    try c.vars.append(c.alloc, f);
                    const row = try c.alloc.alloc(?Rat, count);
                    @memset(row, null);
                    try c.weights.append(c.alloc, row);
                }
                c.weights.items[gop.value_ptr.*][i] = value;
            }
        }
    }

    fn eval(c: *const Comparison, n: *const ArithNode, totals: []const Total) LowerError!?Value {
        switch (n.*) {
            .num => |t| return .{ .num = try Rat.parse(t) },
            .str => |t| return .{ .str = unquote(t) },
            .ref => |name| return try constantOf(c.b, name),
            inline .add, .sub, .mul, .div => |ab, tag| {
                const lhs = try c.eval(ab[0], totals) orelse return null;
                const rhs = try c.eval(ab[1], totals) orelse return null;
                if (lhs != .num or rhs != .num) return error.NotEvaluable;
                const x = lhs.num;
                const y = rhs.num;
                return .{ .num = switch (tag) {
                    .add => try x.add(y),
                    .sub => try x.add(.{ .n = -y.n, .d = y.d }),
                    .mul => try Rat.make(try Rat.mul(x.n, y.n), try Rat.mul(x.d, y.d)),
                    .div => try Rat.make(try Rat.mul(x.n, y.d), try Rat.mul(x.d, y.n)),
                    else => unreachable,
                } };
            },
            .aggregate => |agg| switch (agg.func) {
                .sum, .avg => {
                    for (c.aggregates.items, totals) |other, total| {
                        if (other != n) continue;
                        if (agg.func == .sum) return .{ .num = total.sum };
                        if (total.count == 0) return null;
                        return .{ .num = try Rat.make(total.sum.n, try Rat.mul(total.sum.d, total.count)) };
                    }
                    unreachable;
                },
                .len => switch (try constantOf(c.b, agg.arg)) {
                    .str => |s| return .{ .num = .{ .n = std.unicode.utf8CountCodepoints(s) catch return error.NotEvaluable } },
                    else => return error.NotEvaluable,
                },
                .floor, .ceil => switch (try constantOf(c.b, agg.arg)) {
                    .num => |r| {
                        const floor = @divFloor(r.n, r.d);
                        const up: i128 = if (agg.func == .ceil and @mod(r.n, r.d) != 0) 1 else 0;
                        return .{ .num = .{ .n = floor + up } };
                    },
                    else => return error.NotEvaluable,
                },
            },
        }
    }

    /// The comparison under fixed totals; false for the average of nothing.
    fn holds(c: *const Comparison, totals: []const Total) LowerError!bool {
        const lhs = try c.eval(c.cmp.lhs, totals) orelse return false;
        const rhs = try c.eval(c.cmp.rhs, totals) orelse return false;
        const op = c.cmp.op;
        if (std.meta.activeTag(lhs) != std.meta.activeTag(rhs)) return error.NotEvaluable;
        if (lhs == .num) {
            const x = try Rat.mul(lhs.num.n, rhs.num.d);
            const y = try Rat.mul(rhs.num.n, lhs.num.d);
            return switch (op) {
                .eq => x == y,
                .ne => x != y,
                .lt => x < y,
                .le => x <= y,
                .gt => x > y,
                .ge => x >= y,
            };
        }
        const equal = if (lhs == .str) std.mem.eql(u8, lhs.str, rhs.str) else lhs.boolean == rhs.boolean;
        return switch (op) {
            .eq => equal,
            .ne => !equal,
            else => error.NotEvaluable,
        };
    }
};

// The truth of a comparison as a reduced ordered BDD over its carriers,
// from which the minimal forbidding selections are read.

const BddNode = struct { v: u32, lo: u32, hi: u32 };
const Literal = struct { v: u32, on: bool };
const Cube = []const Literal;

const Bdd = struct {
    alloc: Allocator,
    c: *const Comparison,
    /// 0 is false, 1 is true.
    nodes: std.ArrayList(BddNode) = .empty,
    unique: std.AutoHashMap(BddNode, u32),
    states: std.StringHashMap(u32),
    implications: std.AutoHashMap([2]u32, bool),
    cubes: std.AutoHashMap(u32, []const Cube),
    literals: usize = 0,

    fn build(x: *Bdd, i: u32, totals: []const Total) LowerError!u32 {
        if (i == x.c.vars.items.len) return @intFromBool(try x.c.holds(totals));
        var key = std.ArrayList(u8).empty;
        try key.appendSlice(x.alloc, std.mem.asBytes(&i));
        for (totals) |t| {
            try key.appendSlice(x.alloc, std.mem.asBytes(&t.sum.n));
            try key.appendSlice(x.alloc, std.mem.asBytes(&t.sum.d));
            try key.appendSlice(x.alloc, std.mem.asBytes(&t.count));
        }
        if (x.states.get(key.items)) |node| return node;
        if (x.states.count() >= builder_mod.limits.states()) return refuse(error.EnumerationTooLarge, "a sum/avg comparison needs more than {d} partial selections (raise the limit with " ++ diag.names.max_clauses ++ ")", .{builder_mod.limits.states()});

        const taken = try x.alloc.dupe(Total, totals);
        for (x.c.weights.items[i], taken) |weight, *t| {
            const w = weight orelse continue;
            t.* = .{ .sum = try t.sum.add(w), .count = t.count + 1 };
        }
        const lo = try x.build(i + 1, totals);
        const hi = try x.build(i + 1, taken);
        var node = lo;
        if (lo != hi) {
            const entry = BddNode{ .v = i, .lo = lo, .hi = hi };
            const gop = try x.unique.getOrPut(entry);
            if (!gop.found_existing) {
                gop.value_ptr.* = @intCast(x.nodes.items.len);
                try x.nodes.append(x.alloc, entry);
            }
            node = gop.value_ptr.*;
        }
        try x.states.put(key.items, node);
        return node;
    }

    fn implies(x: *Bdd, a: u32, b: u32) LowerError!bool {
        if (a == 0 or b == 1 or a == b) return true;
        if (a == 1 or b == 0) return false;
        if (x.implications.get(.{ a, b })) |r| return r;
        const na = x.nodes.items[a];
        const nb = x.nodes.items[b];
        const v = @min(na.v, nb.v);
        const r = try x.implies(if (na.v == v) na.lo else a, if (nb.v == v) nb.lo else b) and
            try x.implies(if (na.v == v) na.hi else a, if (nb.v == v) nb.hi else b);
        try x.implications.put(.{ a, b }, r);
        return r;
    }

    /// Whether `node` is false wherever `cube` holds.
    fn falseUnder(x: *Bdd, node: u32, cube: Cube) bool {
        if (node < 2) return node == 0;
        const n = x.nodes.items[node];
        for (cube) |l| {
            if (l.v == n.v) return x.falseUnder(if (l.on) n.hi else n.lo, cube);
        }
        return x.falseUnder(n.lo, cube) and x.falseUnder(n.hi, cube);
    }

    /// Selections that make `node` false; minimal if it is monotone.
    fn forbidding(x: *Bdd, node: u32) LowerError![]const Cube {
        if (node == 1) return &.{};
        if (node == 0) return &.{&.{}};
        if (x.cubes.get(node)) |r| return r;
        const n = x.nodes.items[node];
        var out = std.ArrayList(Cube).empty;
        const falls = try x.implies(n.hi, n.lo);
        const rises = !falls and try x.implies(n.lo, n.hi);
        for ([_]bool{ false, true }) |on| {
            const child = if (on) n.hi else n.lo;
            const other = if (on) n.lo else n.hi;
            // Forbidding selections of the more permissive branch also
            // forbid the other one, whatever `n.v` is.
            const free = (falls and !on) or (rises and on);
            for (try x.forbidding(child)) |cube| {
                if (free) {
                    try out.append(x.alloc, cube);
                } else {
                    if ((falls or rises) and x.falseUnder(other, cube)) continue;
                    const longer = try x.alloc.alloc(Literal, cube.len + 1);
                    longer[0] = .{ .v = n.v, .on = on };
                    @memcpy(longer[1..], cube);
                    x.literals += longer.len;
                    try out.append(x.alloc, longer);
                }
                if (out.items.len > builder_mod.limits.max_clauses or x.literals > builder_mod.limits.literals()) return refuse(error.EnumerationTooLarge, "a sum/avg comparison needs more than {d} clauses (raise it with " ++ diag.names.max_clauses ++ ")", .{builder_mod.limits.max_clauses});
            }
        }
        try x.cubes.put(node, out.items);
        return out.items;
    }
};

const Lowering = struct {
    alloc: Allocator,
    b: *const Builder,
    risky: bool,

    fn make(l: Lowering, value: Node) !Lowered {
        const n = try l.alloc.create(Node);
        n.* = value;
        return .{ .node = n };
    }

    fn not(l: Lowering, a: Lowered) !Lowered {
        return switch (a) {
            .constant => |v| .{ .constant = !v },
            .node => |n| l.make(.{ .not = n }),
        };
    }

    fn andOr(l: Lowering, is_and: bool, a: Lowered, b: Lowered) !Lowered {
        if (a == .constant) return if (a.constant == is_and) b else a;
        if (b == .constant) return if (b.constant == is_and) a else b;
        return l.make(if (is_and) .{ .and_ = .{ a.node, b.node } } else .{ .or_ = .{ a.node, b.node } });
    }

    fn join(l: Lowering, is_and: bool, items: []const Lowered) !Lowered {
        if (items.len == 0) return .{ .constant = is_and };
        if (items.len == 1) return items[0];
        const half = items.len / 2;
        return l.andOr(is_and, try l.join(is_and, items[0..half]), try l.join(is_and, items[half..]));
    }

    fn comparison(l: Lowering, cmp: *const constraint.Cmp) LowerError!Lowered {
        var c = Comparison{ .alloc = l.alloc, .b = l.b, .cmp = cmp };
        try c.prepare();
        if (c.aggregates.items.len == 0) return .{ .constant = try c.holds(&.{}) };
        if (!l.risky) return error.NeedsRisky;

        var x = Bdd{
            .alloc = l.alloc,
            .c = &c,
            .unique = .init(l.alloc),
            .states = .init(l.alloc),
            .implications = .init(l.alloc),
            .cubes = .init(l.alloc),
        };
        try x.nodes.appendNTimes(l.alloc, .{ .v = std.math.maxInt(u32), .lo = 0, .hi = 0 }, 2);
        const cubes = try x.forbidding(try x.build(0, c.base));

        const clauses = try l.alloc.alloc(Lowered, cubes.len);
        for (cubes, clauses) |cube, *clause| {
            const literals = try l.alloc.alloc(Lowered, cube.len);
            for (cube, literals) |lit, *out| {
                out.* = try l.make(.{ .lit = c.vars.items[lit.v] });
                if (lit.on) out.* = try l.not(out.*);
            }
            clause.* = try l.join(false, literals);
        }
        return l.join(true, clauses);
    }

    fn lower(l: Lowering, n: *const Node) LowerError!Lowered {
        switch (n.*) {
            .lit => |name| {
                if (l.b.features.contains(name)) return l.make(n.*);
                return switch (try constantOf(l.b, name)) {
                    .boolean => |v| .{ .constant = v },
                    else => error.NotEvaluable,
                };
            },
            .not => |a| return l.not(try l.lower(a)),
            .and_ => |ab| return l.andOr(true, try l.lower(ab[0]), try l.lower(ab[1])),
            .or_ => |ab| return l.andOr(false, try l.lower(ab[0]), try l.lower(ab[1])),
            .implies => |ab| return l.andOr(false, try l.not(try l.lower(ab[0])), try l.lower(ab[1])),
            .equiv => |ab| {
                const x = try l.lower(ab[0]);
                const y = try l.lower(ab[1]);
                if (x == .constant) return if (x.constant) y else l.not(y);
                if (y == .constant) return if (y.constant) x else l.not(x);
                return l.make(.{ .equiv = .{ x.node, y.node } });
            },
            .cmp => |cmp| return l.comparison(cmp),
            .invalid => return error.NotEvaluable,
        }
    }
};

/// Evaluates the comparisons of a constraint over constant attribute values,
/// leaving a Boolean constraint over features. `sum`/`avg` are enumerated,
/// which needs `risky`.
pub fn lower(alloc: Allocator, b: *const Builder, full: *const Node, risky: bool) LowerError!Lowered {
    return (Lowering{ .alloc = alloc, .b = b, .risky = risky }).lower(full);
}

fn combinations(n: usize, r: usize) usize {
    var result: usize = 1;
    for (0..@min(r, n - r)) |i| {
        result = result * (n - i) / (i + 1);
        if (result > builder_mod.limits.max_clauses) return builder_mod.limits.max_clauses + 1;
    }
    return result;
}

/// Calls `emit(ctx, subset)` once per `r`-sized subset of `items`. `scratch`
/// holds the subset and is reused, so `emit` must copy what it keeps. For
/// `r == 0` there is one call with an empty subset.
fn forEachCombination(
    items: []const i32,
    r: usize,
    scratch: []i32,
    ctx: anytype,
    comptime emit: fn (@TypeOf(ctx), []const i32) anyerror!void,
) !void {
    try combinationsRec(items, r, 0, scratch, 0, ctx, emit);
}

fn combinationsRec(
    items: []const i32,
    r: usize,
    start: usize,
    scratch: []i32,
    depth: usize,
    ctx: anytype,
    comptime emit: fn (@TypeOf(ctx), []const i32) anyerror!void,
) !void {
    if (depth == r) {
        try emit(ctx, scratch[0..r]);
        return;
    }
    var i = start;
    while (i < items.len) : (i += 1) {
        scratch[depth] = items[i];
        try combinationsRec(items, r, i + 1, scratch, depth + 1, ctx, emit);
    }
}

const AtLeastCtx = struct {
    alloc: Allocator,
    parent_id: i32,
    clauses: *std.ArrayList([]i32),
};

/// The clause `-parent | subset...`. Over all (k-min+1)-sized subsets of the
/// k members it says that the parent needs at least min of them. For min = 1
/// it is the clause of an or group.
fn emitAtLeast(ctx: AtLeastCtx, subset: []const i32) !void {
    const clause = try ctx.alloc.alloc(i32, subset.len + 1);
    clause[0] = -ctx.parent_id;
    @memcpy(clause[1..], subset);
    try ctx.clauses.append(ctx.alloc, clause);
}

const AtMostCtx = struct {
    alloc: Allocator,
    clauses: *std.ArrayList([]i32),
};

/// The clause `-m1 | ... | -m(max+1)`. Over all (max+1)-sized subsets it says
/// that at most max members are selected. It needs no parent, as the members
/// imply it. For max = 1 these are the pairwise exclusions of an xor group.
fn emitAtMost(ctx: AtMostCtx, subset: []const i32) !void {
    const clause = try ctx.alloc.alloc(i32, subset.len);
    for (subset, 0..) |m, i| clause[i] = -m;
    try ctx.clauses.append(ctx.alloc, clause);
}

/// Emits the enumerating encoding of one cardinality group (paper Table 1).
pub fn emitCardinalityGroupClauses(
    alloc: Allocator,
    cg: builder_mod.CardinalityGroup,
    ids: *const std.StringHashMap(i32),
    clauses: *std.ArrayList([]i32),
) !void {
    const parent_id = ids.get(cg.parent) orelse return;
    const member_ids = try alloc.alloc(i32, cg.members.items.len);
    for (cg.members.items, 0..) |m, i| member_ids[i] = ids.get(m) orelse return;
    const k = member_ids.len;
    if (k == 0) return;

    const at_least: usize = if (cg.range.min > 0 and cg.range.min <= k) combinations(k, k - cg.range.min + 1) else 0;
    const max_or_k = cg.range.max orelse k;
    const at_most: usize = if (max_or_k < k) combinations(k, max_or_k + 1) else 0;
    if (at_least + at_most > builder_mod.limits.max_clauses) {
        return refuse(error.EnumerationTooLarge, "the group cardinality below '{s}' needs more than {d} clauses (raise it with " ++ diag.names.max_clauses ++ ")", .{ cg.parent, builder_mod.limits.max_clauses });
    }

    if (cg.range.min > k) {
        // Unsatisfiable bound: the parent can never be selected.
        const clause = try alloc.alloc(i32, 1);
        clause[0] = -parent_id;
        try clauses.append(alloc, clause);
    } else if (cg.range.min > 0) {
        const min: usize = cg.range.min;
        const r = k - min + 1;
        const scratch = try alloc.alloc(i32, r);
        try forEachCombination(member_ids, r, scratch, AtLeastCtx{
            .alloc = alloc,
            .parent_id = parent_id,
            .clauses = clauses,
        }, emitAtLeast);
    }
    if (cg.range.max) |max| {
        if (max < k) {
            const r = max + 1;
            const scratch = try alloc.alloc(i32, r);
            try forEachCombination(member_ids, r, scratch, AtMostCtx{
                .alloc = alloc,
                .clauses = clauses,
            }, emitAtMost);
        }
    }
}

/// Converts the feature-local constraints that are Boolean (`.node != null`)
/// into clauses. The others are left to the caller's warning.
pub fn emitFeatureLocalConstraintClauses(
    alloc: Allocator,
    flcs: []const builder_mod.FeatureLocalConstraint,
    ids: *const std.StringHashMap(i32),
    clauses: *std.ArrayList([]i32),
) !void {
    for (flcs) |flc| {
        const node = flc.node orelse continue;
        const node_clauses = constraint.generateClauses(alloc, ids, node) catch |err| switch (err) {
            error.UnknownFeature => continue,
            else => return err,
        };
        for (node_clauses) |c| try clauses.append(alloc, c);
    }
}

test "cardinality [1..k] matches a plain or-group clause" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var ids = std.StringHashMap(i32).init(alloc);
    try ids.put("P", 1);
    try ids.put("A", 2);
    try ids.put("B", 3);
    try ids.put("C", 4);

    var cg = builder_mod.CardinalityGroup{ .parent = "P", .range = .{ .min = 1, .max = 3 } };
    try cg.members.append(alloc, "A");
    try cg.members.append(alloc, "B");
    try cg.members.append(alloc, "C");

    var clauses = std.ArrayList([]i32).empty;
    try emitCardinalityGroupClauses(alloc, cg, &ids, &clauses);

    // max == k, so there are no "at most" clauses and min == 1 gives the
    // or-group clause (-1 2 3 4).
    try std.testing.expectEqual(@as(usize, 1), clauses.items.len);
    const c = clauses.items[0];
    try std.testing.expectEqual(@as(usize, 4), c.len);
    try std.testing.expectEqual(@as(i32, -1), c[0]);
}

test "cardinality [1..1] matches or-clause plus xor's pairwise exclusions" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var ids = std.StringHashMap(i32).init(alloc);
    try ids.put("P", 1);
    try ids.put("A", 2);
    try ids.put("B", 3);
    try ids.put("C", 4);

    var cg = builder_mod.CardinalityGroup{ .parent = "P", .range = .{ .min = 1, .max = 1 } };
    try cg.members.append(alloc, "A");
    try cg.members.append(alloc, "B");
    try cg.members.append(alloc, "C");

    var clauses = std.ArrayList([]i32).empty;
    try emitCardinalityGroupClauses(alloc, cg, &ids, &clauses);

    // The or-group clause plus the three pairwise exclusions of an xor group.
    try std.testing.expectEqual(@as(usize, 4), clauses.items.len);
    var pairwise_count: usize = 0;
    for (clauses.items) |c| {
        if (c.len == 2) pairwise_count += 1;
    }
    try std.testing.expectEqual(@as(usize, 3), pairwise_count);
}

test "cardinality [2..*] emits only the at-least side" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var ids = std.StringHashMap(i32).init(alloc);
    try ids.put("P", 1);
    try ids.put("A", 2);
    try ids.put("B", 3);
    try ids.put("C", 4);

    var cg = builder_mod.CardinalityGroup{ .parent = "P", .range = .{ .min = 2, .max = null } };
    try cg.members.append(alloc, "A");
    try cg.members.append(alloc, "B");
    try cg.members.append(alloc, "C");

    var clauses = std.ArrayList([]i32).empty;
    try emitCardinalityGroupClauses(alloc, cg, &ids, &clauses);

    // k - min + 1 = 2, so C(3,2) = 3 clauses of the parent and two members.
    try std.testing.expectEqual(@as(usize, 3), clauses.items.len);
    for (clauses.items) |c| try std.testing.expectEqual(@as(usize, 3), c.len);
}
