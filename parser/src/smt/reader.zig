//! A minimal SMT-LIB 2 reader scoped to exactly the dialect smt/writer.zig
//! emits (`declare-const` of Bool/Int/Real/String,
//! `assert`/`and`/`or`/`not`/`=>`/`=`/`distinct`/`<`/`<=`/`>`/`>=`/
//! `+`/`-`/`*`/`/`, `check-sat`/`get-model`) -- not general SMT-LIB 2. It
//! backs `any2uvl`'s `.smt2` input support: a generic S-expression parser
//! (`SExpr`), then a semantic pass that either flattens a purely-Boolean
//! `assert` into the same `[]const i32` clause shape `recovery.zig`'s
//! `parseDimacs` produces (reusing `constraint.generateClauses`, the same
//! code UVL source constraints go through), or -- for anything involving
//! a non-Bool sort (`ite`, arithmetic, a typed feature's `_val` companion,
//! an attribute var) -- renders it back into UVL constraint syntax as a
//! residual, verbatim constraint text line, via `recovery.recoverFromParsed`'s
//! `extra_constraints` parameter.
//!
//! An assert that isn't representable in either form at all (e.g. it
//! contains `ite`/`to_int`/`str.len`, which have no UVL constraint-syntax
//! equivalent) is dropped with a warning rather than emitted as
//! syntactically invalid UVL -- this is the same "sum(...)/avg(...)
//! shorthand isn't reconstructed from its expanded ite form" fidelity gap
//! documented for the writer, just observed from the reader's side: never
//! producing broken output takes priority over full round-trip fidelity
//! for the small slice of content this can't represent.

const std = @import("std");
const diag = @import("diag");
const lexer = @import("lexer");
const builder_mod = @import("builder");
const Allocator = std.mem.Allocator;
const recovery = @import("recovery");
const constraint = @import("constraint");
const ParsedDimacs = recovery.ParsedDimacs;

pub const SExpr = union(enum) {
    atom: []const u8,
    list: []SExpr,
};

pub const ParseError = error{ UnexpectedEnd, UnexpectedChar } || Allocator.Error;

const SParser = struct {
    src: []const u8,
    pos: usize = 0,

    fn skipWs(p: *SParser) void {
        while (p.pos < p.src.len) {
            const c = p.src[p.pos];
            if (c == ' ' or c == '\t' or c == '\n' or c == '\r') {
                p.pos += 1;
                continue;
            }
            if (c == ';') {
                while (p.pos < p.src.len and p.src[p.pos] != '\n') p.pos += 1;
                continue;
            }
            break;
        }
    }

    fn parseExpr(p: *SParser, alloc: Allocator) ParseError!SExpr {
        p.skipWs();
        if (p.pos >= p.src.len) return ParseError.UnexpectedEnd;
        const c = p.src[p.pos];
        if (c == '(') {
            p.pos += 1;
            var items = std.ArrayList(SExpr).empty;
            while (true) {
                p.skipWs();
                if (p.pos >= p.src.len) return ParseError.UnexpectedEnd;
                if (p.src[p.pos] == ')') {
                    p.pos += 1;
                    break;
                }
                try items.append(alloc, try p.parseExpr(alloc));
            }
            return .{ .list = try items.toOwnedSlice(alloc) };
        }
        if (c == '"') {
            const start = p.pos;
            p.pos += 1;
            while (p.pos < p.src.len) {
                if (p.src[p.pos] == '"') {
                    if (p.pos + 1 < p.src.len and p.src[p.pos + 1] == '"') {
                        p.pos += 2;
                        continue;
                    }
                    p.pos += 1;
                    break;
                }
                p.pos += 1;
            }
            return .{ .atom = p.src[start..p.pos] };
        }
        if (c == '|') {
            const start = p.pos;
            p.pos += 1;
            while (p.pos < p.src.len and p.src[p.pos] != '|') p.pos += 1;
            if (p.pos < p.src.len) p.pos += 1;
            return .{ .atom = p.src[start..p.pos] };
        }
        const start = p.pos;
        while (p.pos < p.src.len) {
            const ch = p.src[p.pos];
            if (ch == ' ' or ch == '\t' or ch == '\n' or ch == '\r' or ch == '(' or ch == ')') break;
            p.pos += 1;
        }
        if (p.pos == start) return ParseError.UnexpectedChar;
        return .{ .atom = p.src[start..p.pos] };
    }
};

/// Parses every top-level form in `src` (typically `declare-const`,
/// `assert`, `check-sat`, `get-model`).
pub fn parseTop(alloc: Allocator, src: []const u8) ParseError![]SExpr {
    var p = SParser{ .src = src };
    var items = std.ArrayList(SExpr).empty;
    while (true) {
        p.skipWs();
        if (p.pos >= p.src.len) break;
        try items.append(alloc, try p.parseExpr(alloc));
    }
    return items.toOwnedSlice(alloc);
}

fn stripPipe(s: []const u8) []const u8 {
    if (s.len >= 2 and s[0] == '|' and s[s.len - 1] == '|') return s[1 .. s.len - 1];
    return s;
}

/// Converts an SMT-LIB identifier (possibly `|...|`-quoted) back into a
/// UVL-safe feature/attribute name (possibly `"..."`-quoted). Not
/// guaranteed byte-identical to whatever the original UVL source used
/// (e.g. a single-quoted original becomes double-quoted here) -- the
/// semantic name is preserved, not necessarily the original quote style.
fn toUvlName(alloc: Allocator, smt_ident: []const u8) ![]const u8 {
    const raw = stripPipe(smt_ident);
    // The writer keeps the quotes of a name that contains a dot.
    if (raw.len >= 2 and raw[0] == '"' and raw[raw.len - 1] == '"') return raw;
    if (lexer.isPlainName(raw)) return raw;
    return std.fmt.allocPrint(alloc, "\"{s}\"", .{raw});
}

/// `toUvlName` for a reference: a feature, or `feature.attribute` with the
/// quoting of each side.
fn toUvlRef(alloc: Allocator, name: []const u8) UvlError![]const u8 {
    const dot = constraint.lastDot(name) orelse return try toUvlName(alloc, name);
    return std.fmt.allocPrint(alloc, "{s}.{s}", .{ try toUvlName(alloc, name[0..dot]), try toUvlName(alloc, name[dot + 1 ..]) });
}

/// The name without the `_val` suffix smt/writer.zig appends to a typed
/// feature's companion const.
fn stripValSuffix(name: []const u8) []const u8 {
    const suffix = "_val";
    if (std.mem.endsWith(u8, name, suffix)) return name[0 .. name.len - suffix.len];
    return name;
}

/// An SMT-LIB string literal as a UVL string, or null if UVL cannot hold it
/// between `quotes`. SMT-LIB writes a `"` inside as `""`.
fn toUvlString(alloc: Allocator, literal: []const u8, quotes: []const u8) !?[]const u8 {
    const text = try std.mem.replaceOwned(u8, alloc, literal[1 .. literal.len - 1], "\"\"", "\"");
    if (std.mem.indexOfAny(u8, text, "\r\n") != null) return null;
    for (quotes) |q| {
        if (std.mem.indexOfScalar(u8, text, q) == null) return try std.fmt.allocPrint(alloc, "{c}{s}{c}", .{ q, text, q });
    }
    return null;
}

fn isPureBoolean(e: SExpr, bool_names: *const std.StringHashMap(void)) bool {
    switch (e) {
        .atom => |a| {
            if (std.mem.eql(u8, a, "true") or std.mem.eql(u8, a, "false")) return true;
            return bool_names.contains(a);
        },
        .list => |items| {
            if (items.len == 0) return false;
            if (items[0] != .atom) return false;
            const head = items[0].atom;
            if (std.mem.eql(u8, head, "not") and items.len == 2) {
                return isPureBoolean(items[1], bool_names);
            }
            if ((std.mem.eql(u8, head, "and") or std.mem.eql(u8, head, "or")) and items.len >= 3) {
                for (items[1..]) |item| {
                    if (!isPureBoolean(item, bool_names)) return false;
                }
                return true;
            }
            if ((std.mem.eql(u8, head, "=>") or std.mem.eql(u8, head, "=")) and items.len == 3) {
                return isPureBoolean(items[1], bool_names) and isPureBoolean(items[2], bool_names);
            }
            return false;
        },
    }
}

fn sexprToNode(alloc: Allocator, e: SExpr) !*constraint.Node {
    switch (e) {
        .atom => |a| {
            const n = try alloc.create(constraint.Node);
            n.* = .{ .lit = try toUvlName(alloc, a) };
            return n;
        },
        .list => |items| {
            const head = items[0].atom;
            if (std.mem.eql(u8, head, "not")) {
                const inner = try sexprToNode(alloc, items[1]);
                const n = try alloc.create(constraint.Node);
                n.* = .{ .not = inner };
                return n;
            }
            const a = try sexprToNode(alloc, items[1]);
            var b = try sexprToNode(alloc, items[2]);
            // `and`/`or` take any number of arguments.
            for (items[3..]) |item| {
                const joined = try alloc.create(constraint.Node);
                const next = try sexprToNode(alloc, item);
                joined.* = if (std.mem.eql(u8, head, "and")) .{ .and_ = .{ b, next } } else .{ .or_ = .{ b, next } };
                b = joined;
            }
            const n = try alloc.create(constraint.Node);
            if (std.mem.eql(u8, head, "and")) {
                n.* = .{ .and_ = .{ a, b } };
            } else if (std.mem.eql(u8, head, "or")) {
                n.* = .{ .or_ = .{ a, b } };
            } else if (std.mem.eql(u8, head, "=>")) {
                n.* = .{ .implies = .{ a, b } };
            } else {
                n.* = .{ .equiv = .{ a, b } };
            }
            return n;
        },
    }
}

const UvlError = error{Unsupported} || Allocator.Error;

/// Converts a non-Boolean SMT-LIB expression back to UVL constraint syntax
/// for the operators the writer produces outside aggregate expansions. Gives
/// `error.Unsupported` for anything else (`ite`, `to_int`, `str.len`, ...), and
/// the caller then drops the whole assert.
const InfixOp = struct { smt: []const u8, uvl: []const u8 };

/// SMT-LIB operator -> UVL infix text, for every n-ary operator the
/// writer (smt/writer.zig) ever produces outside an aggregate expansion. `not`
/// and unary `-` are handled separately below (prefix, not infix).
const infix_ops = [_]InfixOp{
    .{ .smt = "and", .uvl = " & " },
    .{ .smt = "or", .uvl = " | " },
    .{ .smt = "=>", .uvl = " => " },
    .{ .smt = "=", .uvl = " == " },
    .{ .smt = "distinct", .uvl = " != " },
    .{ .smt = "<", .uvl = " < " },
    .{ .smt = "<=", .uvl = " <= " },
    .{ .smt = ">", .uvl = " > " },
    .{ .smt = ">=", .uvl = " >= " },
    .{ .smt = "+", .uvl = " + " },
    .{ .smt = "-", .uvl = " - " },
    .{ .smt = "*", .uvl = " * " },
    .{ .smt = "/", .uvl = " / " },
};

fn infixOpText(head: []const u8) ?[]const u8 {
    for (infix_ops) |op| {
        if (std.mem.eql(u8, op.smt, head)) return op.uvl;
    }
    return null;
}

/// `companions`: the declared `_val` consts of typed features. Any other name
/// that ends in `_val` is kept as it is.
fn sexprToUvl(alloc: Allocator, e: SExpr, companions: *const std.StringHashMap(void)) UvlError![]const u8 {
    switch (e) {
        .atom => |a| {
            // A string literal; in a constraint, UVL reads `"..."` as a name.
            if (a.len >= 2 and a[0] == '"') return try toUvlString(alloc, a, "'") orelse UvlError.Unsupported;
            const name = stripPipe(a);
            const ref = if (companions.contains(name)) stripValSuffix(name) else name;
            if (a.len >= 2 and a[0] == '|') return try toUvlRef(alloc, ref);
            return ref;
        },
        .list => |items| {
            if (items.len == 0 or items[0] != .atom) return UvlError.Unsupported;
            const head = items[0].atom;
            if (std.mem.eql(u8, head, "not") and items.len == 2) {
                const inner = try sexprToUvl(alloc, items[1], companions);
                return std.fmt.allocPrint(alloc, "!{s}", .{inner});
            }
            if (std.mem.eql(u8, head, "-") and items.len == 2) {
                const inner = try sexprToUvl(alloc, items[1], companions);
                return std.fmt.allocPrint(alloc, "-{s}", .{inner});
            }
            const op = infixOpText(head) orelse return UvlError.Unsupported;
            if (items.len < 3) return UvlError.Unsupported;
            var out = std.ArrayList(u8).empty;
            try out.append(alloc, '(');
            try out.appendSlice(alloc, try sexprToUvl(alloc, items[1], companions));
            for (items[2..]) |it| {
                try out.appendSlice(alloc, op);
                try out.appendSlice(alloc, try sexprToUvl(alloc, it, companions));
            }
            try out.append(alloc, ')');
            return out.toOwnedSlice(alloc);
        },
    }
}

const Const = struct { name: []const u8, sort: []const u8 };

fn declaredConst(form: SExpr) ?Const {
    if (form != .list or form.list.len != 3) return null;
    if (form.list[0] != .atom or !std.mem.eql(u8, form.list[0].atom, "declare-const")) return null;
    if (form.list[1] != .atom or form.list[2] != .atom) return null;
    return .{ .name = form.list[1].atom, .sort = form.list[2].atom };
}

fn isHead(e: SExpr, head: []const u8, len: usize) bool {
    return e == .list and e.list.len == len and e.list[0] == .atom and std.mem.eql(u8, e.list[0].atom, head);
}

/// `(= Feature.attr literal)`: an attribute of a feature.
fn attributeValue(alloc: Allocator, body: SExpr, features: *const std.StringHashMap(i32)) !?recovery.Declaration {
    if (!isHead(body, "=", 3) or body.list[1] != .atom) return null;
    const name = stripPipe(body.list[1].atom);
    const dot = constraint.lastDot(name) orelse return null;
    const feature = try toUvlName(alloc, name[0..dot]);
    if (!features.contains(feature)) return null;
    const rhs = body.list[2];
    const value = switch (rhs) {
        .atom => |a| blk: {
            // An attribute value may be in either kind of quote.
            if (a.len >= 2 and a[0] == '"') break :blk try toUvlString(alloc, a, "'\"") orelse return null;
            const literal = std.mem.eql(u8, a, "true") or std.mem.eql(u8, a, "false") or
                (a.len > 0 and std.ascii.isDigit(a[0]));
            if (!literal) return null;
            break :blk a;
        },
        .list => blk: {
            if (!isHead(rhs, "-", 2) or rhs.list[1] != .atom) return null;
            break :blk try std.fmt.allocPrint(alloc, "-{s}", .{rhs.list[1].atom});
        },
    };
    return .{ .feature = feature, .attribute = .{ .key = try toUvlName(alloc, name[dot + 1 ..]), .value = value } };
}

/// One side of a group cardinality too large to enumerate.
const SumBound = struct { parent: ?i32, members: []const i32, min: ?u32 = null, max: ?u32 = null };

/// `(+ 0 0 (ite m 1 0) ...)`
fn countedMembers(alloc: Allocator, e: SExpr, features: *const std.StringHashMap(i32)) !?[]const i32 {
    if (e != .list or e.list.len < 4 or e.list[0] != .atom or !std.mem.eql(u8, e.list[0].atom, "+")) return null;
    var out = std.ArrayList(i32).empty;
    for (e.list[3..]) |term| {
        if (!isHead(term, "ite", 4) or term.list[1] != .atom) return null;
        try out.append(alloc, features.get(try toUvlName(alloc, term.list[1].atom)) orelse return null);
    }
    return out.items;
}

/// `(=> parent (>= count k))` or `(<= count k)`.
fn sumBound(alloc: Allocator, body: SExpr, features: *const std.StringHashMap(i32)) !?SumBound {
    if (isHead(body, "<=", 3) and body.list[2] == .atom) {
        const members = try countedMembers(alloc, body.list[1], features) orelse return null;
        const max = std.fmt.parseInt(u32, body.list[2].atom, 10) catch return null;
        return .{ .parent = null, .members = members, .max = max };
    }
    if (!isHead(body, "=>", 3) or body.list[1] != .atom or !isHead(body.list[2], ">=", 3)) return null;
    const count = body.list[2];
    if (count.list[2] != .atom) return null;
    const members = try countedMembers(alloc, count.list[1], features) orelse return null;
    const min = std.fmt.parseInt(u32, count.list[2].atom, 10) catch return null;
    const parent = features.get(try toUvlName(alloc, body.list[1].atom)) orelse return null;
    return .{ .parent = parent, .members = members, .min = min };
}

fn choose(n: usize, r: usize) usize {
    var result: usize = 1;
    for (0..@min(r, n - r)) |i| result = result * (n - i) / (i + 1);
    return result;
}

/// The bound that was small enough to be enumerated: the clauses over
/// exactly `members` (plus `-parent` for a lower bound), all of one size.
/// Removes them and returns their size.
fn takeEnumerated(
    members: *const std.AutoHashMap(i32, void),
    clauses: *std.ArrayList([]i32),
    positive: bool,
    parent: *?i32,
) !?usize {
    var size: usize = 0;
    var found: usize = 0;
    var owner: ?i32 = parent.*;
    var matches: [2]usize = .{ 0, 0 };
    for (0..2) |pass| {
        var kept: usize = 0;
        for (clauses.items) |clause| {
            var others: usize = 0;
            var inside: usize = 0;
            var other: i32 = 0;
            for (clause) |lit| {
                const member = if (positive) lit > 0 else lit < 0;
                if (member and members.contains(@intCast(@abs(lit)))) {
                    inside += 1;
                } else {
                    others += 1;
                    other = lit;
                }
            }
            const is_match = if (positive)
                inside > 0 and others == 1 and other < 0 and (owner == null or owner.? == -other)
            else
                inside > 1 and others == 0;
            if (pass == 0) {
                if (is_match and (size == 0 or size == inside)) {
                    size = inside;
                    if (positive) owner = -other;
                    found += 1;
                }
            } else if (is_match and inside == size) {
                matches[1] += 1;
                continue;
            }
            clauses.items[kept] = clause;
            kept += 1;
        }
        if (pass == 0) {
            if (size == 0 or found != choose(members.count(), size)) return null;
        } else {
            clauses.shrinkRetainingCapacity(kept);
        }
    }
    parent.* = owner;
    return size;
}

fn hasClause(clauses: []const []i32, a: i32, b: i32) bool {
    for (clauses) |c| {
        if (c.len == 2 and ((c[0] == a and c[1] == b) or (c[0] == b and c[1] == a))) return true;
    }
    return false;
}

fn groupsFromSums(alloc: Allocator, sums: []const SumBound, clauses: *std.ArrayList([]i32)) ![]const recovery.GroupBounds {
    var merged = std.ArrayList(SumBound).empty;
    outer: for (sums) |s| {
        for (merged.items) |*m| {
            if (!std.mem.eql(i32, m.members, s.members)) continue;
            if (s.parent) |p| m.parent = p;
            if (s.min) |v| m.min = v;
            if (s.max) |v| m.max = v;
            continue :outer;
        }
        try merged.append(alloc, s);
    }

    var out = std.ArrayList(recovery.GroupBounds).empty;
    for (merged.items) |g| {
        var members = std.AutoHashMap(i32, void).init(alloc);
        for (g.members) |m| try members.put(m, {});
        var parent = g.parent;
        var min = g.min;
        var max = g.max;
        const n: u32 = @intCast(g.members.len);
        if (min == null) {
            if (try takeEnumerated(&members, clauses, true, &parent)) |size| min = n - @as(u32, @intCast(size)) + 1;
        }
        if (max == null) {
            if (try takeEnumerated(&members, clauses, false, &parent)) |size| max = @as(u32, @intCast(size)) - 1;
        }
        // Without a lower bound, the parent is what every member implies.
        if (parent == null) {
            for (clauses.items) |c| {
                if (c.len != 2) continue;
                const first = -g.members[0];
                const candidate = if (c[0] == first) c[1] else if (c[1] == first) c[0] else continue;
                if (candidate <= 0) continue;
                for (g.members) |m| {
                    if (!hasClause(clauses.items, -m, candidate)) break;
                } else {
                    parent = candidate;
                    break;
                }
            }
        }
        const p = parent orelse {
            diag.warn(.dropped_cardinality, .{}, "Warning: any2uvl: ", "dropping a group cardinality without a common parent", .{});
            continue;
        };
        try out.append(alloc, .{ .parent = p, .members = g.members, .range = .{ .min = min orelse 0, .max = max orelse n } });
    }
    return out.items;
}

pub const ParsedSmt = struct {
    parsed: ParsedDimacs,
    extra_constraints: [][]const u8,
};

/// Reads every `declare-const`/`assert` top-level form and builds the
/// same shape `parseDimacs` does (plus any residual, non-flattenable
/// constraints) so the result can feed `recovery.recoverFromParsed`
/// directly.
pub fn parseSmt(alloc: Allocator, text: []const u8) !ParsedSmt {
    const top = try parseTop(alloc, text);

    var id_to_name = std.AutoHashMap(i32, []const u8).init(alloc);
    var name_to_id = std.StringHashMap(i32).init(alloc);
    var bool_names = std.StringHashMap(void).init(alloc);
    var next_id: i32 = 1;

    for (top) |form| {
        if (form != .list or form.list.len != 3) continue;
        if (form.list[0] != .atom or !std.mem.eql(u8, form.list[0].atom, "declare-const")) continue;
        if (form.list[1] != .atom or form.list[2] != .atom) continue;
        if (!std.mem.eql(u8, form.list[2].atom, "Bool")) continue;
        const raw_name = form.list[1].atom;
        // A dotted Bool const is a boolean attribute, not a feature.
        if (constraint.lastDot(stripPipe(raw_name)) != null) continue;
        const uvl_name = try toUvlName(alloc, raw_name);
        try id_to_name.put(next_id, uvl_name);
        try name_to_id.put(uvl_name, next_id);
        try bool_names.put(raw_name, {});
        next_id += 1;
    }

    // A model declares at least one Bool constant. This rejects input that is
    // not SMT-LIB (UVL or DIMACS text) instead of returning an empty model.
    if (next_id == 1) return error.NoFeatures;

    var clauses = std.ArrayList([]i32).empty;
    var extra = std.ArrayList([]const u8).empty;
    var declarations = std.ArrayList(recovery.Declaration).empty;
    var sums = std.ArrayList(SumBound).empty;

    // Typed features declare their value as `name_val`.
    var companions = std.StringHashMap(void).init(alloc);
    for (top) |form| {
        const d = declaredConst(form) orelse continue;
        if (!std.mem.endsWith(u8, stripPipe(d.name), "_val")) continue;
        if (std.mem.eql(u8, d.sort, "Bool")) continue; // a feature of that name
        const owner = stripValSuffix(stripPipe(d.name));
        const uvl_owner = try toUvlName(alloc, owner);
        if (!name_to_id.contains(uvl_owner)) continue;
        const t: []const u8 = if (std.mem.eql(u8, d.sort, "Int")) "Integer" else d.sort;
        try declarations.append(alloc, .{ .feature = uvl_owner, .feature_type = t });
        try companions.put(stripPipe(d.name), {});
    }

    for (top) |form| {
        if (form != .list or form.list.len != 2) continue;
        if (form.list[0] != .atom or !std.mem.eql(u8, form.list[0].atom, "assert")) continue;
        const body = form.list[1];
        if (try attributeValue(alloc, body, &name_to_id)) |declaration| {
            try declarations.append(alloc, declaration);
            continue;
        }
        if (try sumBound(alloc, body, &name_to_id)) |bound| {
            try sums.append(alloc, bound);
            continue;
        }
        if (isPureBoolean(body, &bool_names)) {
            const node = try sexprToNode(alloc, body);
            const node_clauses = constraint.generateClauses(alloc, &name_to_id, node) catch |err| switch (err) {
                error.UnknownFeature => {
                    diag.warn(.dropped_constraint, .{}, "Warning: any2uvl: ", "skipping an assert referencing an unrecognized feature", .{});
                    continue;
                },
                else => return err,
            };
            for (node_clauses) |c| try clauses.append(alloc, c);
        } else {
            const text_out = sexprToUvl(alloc, body, &companions) catch |err| switch (err) {
                error.Unsupported => {
                    diag.warn(.dropped_constraint, .{}, "Warning: any2uvl: ", "dropping an SMT-LIB assert with no UVL constraint-syntax equivalent", .{});
                    continue;
                },
                else => return err,
            };
            try extra.append(alloc, text_out);
        }
    }

    const groups = try groupsFromSums(alloc, sums.items, &clauses);

    return .{
        .parsed = .{ .id_to_name = id_to_name, .name_to_id = name_to_id, .clauses = clauses, .declarations = declarations.items, .groups = groups },
        .extra_constraints = try extra.toOwnedSlice(alloc),
    };
}

/// Full pipeline: SMT-LIB 2 text -> recovered UVL, reusing the entire
/// DIMACS hierarchy-recovery algorithm via `recovery.recoverFromParsed`.
pub fn recoverFromSmt(
    scratch_alloc: Allocator,
    out_alloc: Allocator,
    smt_text: []const u8,
    optimize: bool,
    by_name: bool,
) ![]const u8 {
    const parsed_smt = try parseSmt(scratch_alloc, smt_text);
    return recovery.recoverFromParsed(
        scratch_alloc,
        out_alloc,
        parsed_smt.parsed,
        optimize,
        by_name,
        parsed_smt.extra_constraints,
    );
}

test "s-expression parser: nested lists and quoted symbols" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const top = try parseTop(alloc, "(declare-const |My Root| Bool)\n(assert (=> A Root))\n");
    try std.testing.expectEqual(@as(usize, 2), top.len);
    try std.testing.expect(top[0] == .list);
    try std.testing.expectEqual(@as(usize, 3), top[0].list.len);
    try std.testing.expectEqualStrings("|My Root|", top[0].list[1].atom);
    try std.testing.expectEqualStrings("=>", top[1].list[1].list[0].atom);
}

test "hierarchy recovered from SMT-LIB round-trips through recoverFromParsed" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const smt =
        \\(declare-const Root Bool)
        \\(declare-const A Bool)
        \\(declare-const B Bool)
        \\(assert Root)
        \\(assert (=> A Root))
        \\(assert (=> Root A))
        \\(assert (=> B Root))
        \\(check-sat)
        \\(get-model)
        \\
    ;
    const out = try recoverFromSmt(alloc, alloc, smt, false, false);
    try std.testing.expect(std.mem.indexOf(u8, out, "Root") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "mandatory") != null);
    try std.testing.expect(std.mem.indexOf(u8, out, "A") != null);
}

test "an attribute value assert becomes the attribute again" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const smt =
        \\(declare-const Root Bool)
        \\(declare-const Root.Power Int)
        \\(assert Root)
        \\(assert (= Root.Power 10))
        \\(check-sat)
        \\
    ;
    const out = try recoverFromSmt(alloc, alloc, smt, false, false);
    try std.testing.expect(std.mem.indexOf(u8, out, "Root {Power 10}") != null);
}

test "an unsupported ite-involving assert is dropped, not emitted as invalid UVL" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const smt =
        \\(declare-const Root Bool)
        \\(declare-const A Bool)
        \\(declare-const A.Power Int)
        \\(assert Root)
        \\(assert (> (ite A A.Power 0) 3))
        \\(check-sat)
        \\
    ;
    const out = try recoverFromSmt(alloc, alloc, smt, false, false);
    try std.testing.expect(std.mem.indexOf(u8, out, "ite") == null);
}

test "parseSmt rejects input with no Bool declare-const (e.g. non-SMT-LIB or non-UVL-shaped input)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    try std.testing.expectError(error.NoFeatures, parseSmt(alloc, "(declare-const x Int)\n(assert (= x 1))\n"));
}
