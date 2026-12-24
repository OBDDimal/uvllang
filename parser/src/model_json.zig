//! The parsed model as JSON, and JSON back to UVL text, for callers that edit
//! a model (the JS build). Both directions cover everything the parser reads;
//! comments and layout are not kept. README.md#model-as-json has the shape.
//!
//! Names are unquoted in the JSON and quoted again as needed. Attribute
//! values, `namespace`, `includes` and `imports` are UVL source text.

const std = @import("std");
const Allocator = std.mem.Allocator;
const parser = @import("parser");
const builder_mod = @import("builder");
const constraint = @import("constraint");
const lexer = @import("lexer");

const Stringify = std.json.Stringify;
const Value = std.json.Value;
const Writer = std.Io.Writer;

var diagnostic_buf: [512]u8 = undefined;
var diagnostic_len: usize = 0;

/// Why the last `toUvl` rejected its JSON.
pub fn lastDiagnostic() []const u8 {
    return diagnostic_buf[0..diagnostic_len];
}

fn fail(comptime fmt: []const u8, args: anytype) error{InvalidInput} {
    const msg = std.fmt.bufPrint(&diagnostic_buf, fmt, args) catch diagnostic_buf[0..];
    diagnostic_len = msg.len;
    return error.InvalidInput;
}

// ---------------------------------------------------------------------------
// Model -> JSON
// ---------------------------------------------------------------------------

const Out = struct {
    alloc: Allocator,
    s: *Stringify,
    b: *const builder_mod.Builder,
    /// The unquoted names of the declared features, without those that name
    /// a feature of an imported model (`import.Feature`).
    features: std.StringHashMap(void),

    fn unquoted(o: *Out, name: []const u8) ![]const u8 {
        if (std.mem.indexOfScalar(u8, name, '"') == null) return name;
        return std.mem.replaceOwned(u8, o.alloc, name, "\"", "");
    }

    fn field(o: *Out, key: []const u8, value: anytype) !void {
        try o.s.objectField(key);
        try o.s.write(value);
    }

    fn range(o: *Out, r: builder_mod.CardinalityRange) !void {
        try o.field("min", r.min);
        try o.field("max", r.max);
    }

    /// A name used in a constraint: a declared feature, an attribute of one,
    /// or what only an imported model declares.
    fn reference(o: *Out, written: []const u8) !void {
        const dot = constraint.lastDot(written);
        try o.s.beginObject();
        if (dot == null and o.features.contains(try o.unquoted(written))) {
            try o.field("feature", try o.unquoted(written));
        } else if (dot != null and constraint.lastDot(written[0..dot.?]) == null and
            o.features.contains(try o.unquoted(written[0..dot.?])))
        {
            try o.field("feature", try o.unquoted(written[0..dot.?]));
            try o.field("attribute", try o.unquoted(written[dot.? + 1 ..]));
        } else {
            try o.parts(written);
        }
        try o.s.endObject();
    }

    /// The `reference` field: the names between the dots.
    fn parts(o: *Out, written: []const u8) !void {
        try o.s.objectField("reference");
        try o.s.beginArray();
        var list: std.ArrayList([]const u8) = .empty;
        var rest = written;
        while (constraint.lastDot(rest)) |dot| : (rest = rest[0..dot]) try list.append(o.alloc, rest[dot + 1 ..]);
        try o.s.write(try o.unquoted(rest));
        while (list.pop()) |part| try o.s.write(try o.unquoted(part));
        try o.s.endArray();
    }

    fn beginOp(o: *Out, op: []const u8) !void {
        try o.s.beginObject();
        try o.field("op", op);
    }

    fn endArgs(o: *Out) !void {
        try o.s.endArray();
        try o.s.endObject();
    }

    fn beginArgs(o: *Out, op: []const u8) !void {
        try o.beginOp(op);
        try o.s.objectField("args");
        try o.s.beginArray();
    }

    fn node(o: *Out, n: *const constraint.Node) (Writer.Error || Allocator.Error || error{InvalidInput})!void {
        switch (n.*) {
            .lit => |name| try o.reference(name),
            .not => |a| {
                try o.beginArgs("!");
                try o.node(a);
                try o.endArgs();
            },
            .and_, .or_ => {
                // `a & b & c` is one node with three arguments.
                const tag = std.meta.activeTag(n.*);
                var operands: std.ArrayList(*const constraint.Node) = .empty;
                var stack: std.ArrayList(*const constraint.Node) = .empty;
                try stack.append(o.alloc, n);
                while (stack.pop()) |x| {
                    if (std.meta.activeTag(x.*) == tag) {
                        const ab = if (tag == .and_) x.and_ else x.or_;
                        try stack.append(o.alloc, ab[1]);
                        try stack.append(o.alloc, ab[0]);
                    } else try operands.append(o.alloc, x);
                }
                try o.beginArgs(if (tag == .and_) "&" else "|");
                for (operands.items) |x| try o.node(x);
                try o.endArgs();
            },
            .implies, .equiv => |ab| {
                try o.beginArgs(if (n.* == .implies) "=>" else "<=>");
                try o.node(ab[0]);
                try o.node(ab[1]);
                try o.endArgs();
            },
            .cmp => |c| {
                try o.beginArgs(switch (c.op) {
                    .eq => "==",
                    .lt => "<",
                    .le => "<=",
                    .gt => ">",
                    .ge => ">=",
                    .ne => "!=",
                });
                try o.arith(c.lhs);
                try o.arith(c.rhs);
                try o.endArgs();
            },
            .invalid => return fail("a constraint is not Boolean", .{}),
        }
    }

    fn arith(o: *Out, n: *const constraint.ArithNode) (Writer.Error || Allocator.Error)!void {
        switch (n.*) {
            .num => |text| {
                try o.s.beginObject();
                try o.field("number", text);
                try o.s.endObject();
            },
            .str => |text| {
                try o.s.beginObject();
                try o.field("string", text[1 .. text.len - 1]); // without its quotes
                try o.s.endObject();
            },
            .ref => |name| try o.reference(name),
            .add, .sub, .mul, .div => |ab| {
                try o.beginArgs(switch (n.*) {
                    .add => "+",
                    .sub => "-",
                    .mul => "*",
                    else => "/",
                });
                try o.arith(ab[0]);
                try o.arith(ab[1]);
                try o.endArgs();
            },
            .aggregate => |agg| switch (agg.func) {
                .sum, .avg => {
                    try o.beginOp(@tagName(agg.func));
                    try o.field("attribute", try o.unquoted(agg.arg));
                    if (agg.scope) |scope| {
                        try o.s.objectField("scope");
                        try o.reference(scope);
                    }
                    try o.s.endObject();
                },
                .len, .floor, .ceil => {
                    try o.beginArgs(@tagName(agg.func));
                    try o.reference(agg.arg);
                    try o.endArgs();
                },
            },
        }
    }

    fn constraintObject(o: *Out, text: []const u8, full: *const constraint.Node) !void {
        try o.s.beginObject();
        try o.field("text", std.mem.trim(u8, text, " \t\r\n"));
        try o.s.objectField("ast");
        try o.node(full);
        try o.s.endObject();
    }

    fn attributes(o: *Out, info: *const builder_mod.HInfo) !void {
        try o.s.objectField("attributes");
        try o.s.beginArray();
        for (info.written.items) |a| {
            switch (a) {
                .value => |v| {
                    const key = try o.unquoted(v.key);
                    // `{abstract}` is the feature's `abstract` flag.
                    if (std.mem.eql(u8, key, "abstract") and (v.value == null or std.mem.eql(u8, v.value.?, "true"))) continue;
                    try o.s.beginObject();
                    try o.field("key", key);
                    if (v.value) |value| try o.field("value", value);
                    try o.s.endObject();
                },
                .constraints => |c| {
                    const items = o.b.feature_local_constraints.items[c.first..][0..c.count];
                    try o.s.beginObject();
                    try o.s.objectField(if (c.is_list) "constraints" else "constraint");
                    if (c.is_list) try o.s.beginArray();
                    for (items) |item| try o.constraintObject(item.text, item.full);
                    if (c.is_list) try o.s.endArray();
                    try o.s.endObject();
                },
            }
        }
        try o.s.endArray();
    }

    fn cardinalityGroupOf(o: *Out, parent: []const u8, child: []const u8) ?usize {
        for (o.b.cardinality_groups.items, 0..) |cg, i| {
            if (!std.mem.eql(u8, cg.parent, parent)) continue;
            for (cg.members.items) |m| if (std.mem.eql(u8, m, child)) return i;
        }
        return null;
    }

    fn feature(o: *Out, name: []const u8) !void {
        const info = o.b.hierarchy.getPtr(name).?;
        try o.s.beginObject();
        if (constraint.lastDot(name) == null) {
            try o.field("name", try o.unquoted(name));
        } else try o.parts(name);
        if (info.feature_type) |t| try o.field("type", t);
        if (info.cardinality) |r| {
            try o.s.objectField("cardinality");
            try o.s.beginObject();
            try o.range(r);
            try o.s.endObject();
        }
        try o.field("abstract", info.is_abstract);
        try o.attributes(info);

        // Every child is in one group of the source. The children are in
        // document order, so a group is a run of them with the same owner.
        var owner = std.StringHashMap(usize).init(o.alloc);
        for (info.groups.items, 0..) |g, i| {
            for (g.members.items) |m| try owner.put(m, i);
        }
        try o.s.objectField("groups");
        try o.s.beginArray();
        const children = info.children.items;
        var i: usize = 0;
        while (i < children.len) {
            const plain = owner.get(children[i].name);
            const card = if (plain == null) o.cardinalityGroupOf(name, children[i].name) else null;
            var end = i + 1;
            while (end < children.len) : (end += 1) {
                const p = owner.get(children[end].name);
                const c = if (p == null) o.cardinalityGroupOf(name, children[end].name) else null;
                if (p != plain or c != card) break;
            }
            try o.s.beginObject();
            if (plain) |g| {
                try o.field("kind", switch (info.groups.items[g].kind) {
                    .or_group => "or",
                    .xor_group => "alternative",
                    .mandatory_children => "mandatory",
                    .optional_children => "optional",
                });
            } else {
                try o.field("kind", "cardinality");
                try o.range(o.b.cardinality_groups.items[card.?].range);
            }
            try o.s.objectField("features");
            try o.s.beginArray();
            for (children[i..end]) |edge| try o.feature(edge.name);
            try o.s.endArray();
            try o.s.endObject();
            i = end;
        }
        try o.s.endArray();
        try o.s.endObject();
    }
};

pub fn write(alloc: Allocator, result: *const parser.ParseResult, w: *Writer) !void {
    var s: Stringify = .{ .writer = w };
    var o = Out{ .alloc = alloc, .s = &s, .b = &result.builder, .features = std.StringHashMap(void).init(alloc) };
    for (result.builder.ordered_features.items) |name| {
        if (constraint.lastDot(name) == null) try o.features.put(try o.unquoted(name), {});
    }

    try s.beginObject();
    try o.field("namespace", result.namespace);
    try o.field("includes", result.includes);
    try s.objectField("imports");
    try s.beginArray();
    for (result.imports) |import| {
        try s.beginObject();
        try o.field("name", import.name);
        if (import.alias) |alias| try o.field("alias", alias);
        try s.endObject();
    }
    try s.endArray();
    try s.objectField("root");
    if (result.builder.root) |root| try o.feature(root) else try s.write(null);
    try s.objectField("constraints");
    try s.beginArray();
    for (result.constraints) |c| try o.constraintObject(c.text, c.full);
    try s.endArray();
    try s.endObject();
}

// ---------------------------------------------------------------------------
// JSON -> UVL
// ---------------------------------------------------------------------------

const Error = Writer.Error || Allocator.Error || error{InvalidInput};

fn get(v: Value, key: []const u8) ?Value {
    if (v != .object) return null;
    const x = v.object.get(key) orelse return null;
    return if (x == .null) null else x;
}

fn string(v: ?Value, what: []const u8) Error![]const u8 {
    const x = v orelse return fail("{s} is missing", .{what});
    if (x != .string) return fail("{s} must be a string", .{what});
    return x.string;
}

fn array(v: ?Value, what: []const u8) Error![]const Value {
    const x = v orelse return &.{};
    if (x != .array) return fail("{s} must be an array", .{what});
    return x.array.items;
}

/// Source text that goes into the output as it is; it must stay on its line.
fn line(v: ?Value, what: []const u8) Error![]const u8 {
    const text = try string(v, what);
    if (std.mem.indexOfAny(u8, text, "\r\n") != null) return fail("{s} contains a line break", .{what});
    return text;
}

/// Bare if the lexer reads it back as one identifier, else quoted.
fn writeName(w: *Writer, name: []const u8) Error!void {
    if (name.len == 0) return fail("a name is empty", .{});
    if (std.mem.indexOfAny(u8, name, "\"\r\n") != null) return fail("'{s}' is not a UVL name", .{name});
    if (lexer.isPlainName(name)) return w.writeAll(name);
    try w.print("\"{s}\"", .{name});
}

fn writeReference(w: *Writer, v: Value) Error!void {
    if (get(v, "feature")) |f| {
        try writeName(w, try string(f, "feature"));
        if (get(v, "attribute")) |a| {
            try w.writeByte('.');
            try writeName(w, try string(a, "attribute"));
        }
        return;
    }
    const parts = try array(get(v, "reference"), "reference");
    if (parts.len == 0) return fail("a constraint node has neither op, feature, reference, number nor string", .{});
    for (parts, 0..) |part, i| {
        if (i > 0) try w.writeByte('.');
        try writeName(w, try string(part, "reference"));
    }
}

const Op = struct {
    name: []const u8,
    /// Binding strength, weakest first.
    level: u8,
};

const ops = [_]Op{
    .{ .name = "<=>", .level = 1 },
    .{ .name = "=>", .level = 2 },
    .{ .name = "|", .level = 3 },
    .{ .name = "&", .level = 4 },
    .{ .name = "!", .level = 5 },
    .{ .name = "==", .level = 6 },
    .{ .name = "!=", .level = 6 },
    .{ .name = "<", .level = 6 },
    .{ .name = "<=", .level = 6 },
    .{ .name = ">", .level = 6 },
    .{ .name = ">=", .level = 6 },
    .{ .name = "+", .level = 7 },
    .{ .name = "-", .level = 7 },
    .{ .name = "*", .level = 8 },
    .{ .name = "/", .level = 8 },
};

/// Writes `v` below an operator of strength `outer`; `right` for an operand
/// after the first.
fn writeExpr(alloc: Allocator, w: *Writer, v: Value, outer: u8, right: bool) Error!void {
    const op_value = get(v, "op") orelse {
        if (get(v, "number")) |n| return w.writeAll(try line(n, "number"));
        if (get(v, "string")) |s| {
            const text = try line(s, "string");
            if (std.mem.indexOfScalar(u8, text, '\'') != null) return fail("a string literal contains a quote", .{});
            return w.print("'{s}'", .{text});
        }
        return writeReference(w, v);
    };
    const name = try string(op_value, "op");

    if (std.mem.eql(u8, name, "sum") or std.mem.eql(u8, name, "avg")) {
        try w.print("{s}(", .{name});
        try writeName(w, try string(get(v, "attribute"), "attribute"));
        if (get(v, "scope")) |scope| {
            try w.writeAll(", ");
            try writeReference(w, scope);
        }
        return w.writeByte(')');
    }
    const args = try array(get(v, "args"), "args");
    if (std.mem.eql(u8, name, "len") or std.mem.eql(u8, name, "floor") or std.mem.eql(u8, name, "ceil")) {
        if (args.len != 1) return fail("'{s}' takes one argument", .{name});
        try w.print("{s}(", .{name});
        try writeReference(w, args[0]);
        return w.writeByte(')');
    }

    const op = for (ops) |o| {
        if (std.mem.eql(u8, o.name, name)) break o;
    } else return fail("unknown operator '{s}'", .{name});

    if (std.mem.eql(u8, name, "!")) {
        if (args.len != 1) return fail("'!' takes one argument", .{});
        try w.writeByte('!');
        return writeExpr(alloc, w, args[0], op.level, false);
    }
    const nary = std.mem.eql(u8, name, "&") or std.mem.eql(u8, name, "|");
    if (nary and args.len == 1) return writeExpr(alloc, w, args[0], outer, right);
    if (args.len < 2 or (!nary and args.len != 2)) return fail("wrong number of arguments for '{s}'", .{name});

    // Operators of one strength group from the left, so only a later operand
    // needs parentheses: `a - (b + c)`.
    const parens = op.level < outer or (op.level == outer and right) or
        // `!(a == 1)` reads better than `!a == 1`, which means the same.
        (outer == 5 and op.level == 6);
    if (parens) try w.writeByte('(');
    for (args, 0..) |arg, i| {
        if (i > 0) try w.print(" {s} ", .{name});
        try writeExpr(alloc, w, arg, op.level, i > 0);
    }
    if (parens) try w.writeByte(')');
}

fn writeConstraint(alloc: Allocator, w: *Writer, v: Value) Error!void {
    try writeExpr(alloc, w, get(v, "ast") orelse return fail("a constraint has no ast", .{}), 0, false);
}

fn writeRange(w: *Writer, v: Value) Error!void {
    const min = get(v, "min") orelse return fail("min is missing", .{});
    if (min != .integer or min.integer < 0) return fail("min must be a number", .{});
    if (get(v, "max")) |max| {
        if (max != .integer or max.integer < 0) return fail("max must be a number or null", .{});
        try w.print("[{d}..{d}]", .{ min.integer, max.integer });
    } else try w.print("[{d}..*]", .{min.integer});
}

fn indent(w: *Writer, depth: usize) Error!void {
    try w.splatByteAll(' ', 4 * depth);
}

fn writeAttribute(alloc: Allocator, w: *Writer, a: Value) Error!void {
    if (get(a, "constraint")) |c| {
        try w.writeAll("constraint ");
        return writeConstraint(alloc, w, c);
    }
    if (get(a, "constraints")) |list| {
        try w.writeAll("constraints [");
        for (try array(list, "constraints"), 0..) |c, i| {
            if (i > 0) try w.writeAll(", ");
            try writeConstraint(alloc, w, c);
        }
        return w.writeByte(']');
    }
    try writeName(w, try string(get(a, "key"), "attribute key"));
    if (get(a, "value")) |value| try w.print(" {s}", .{try string(value, "attribute value")});
}

fn writeFeature(alloc: Allocator, w: *Writer, f: Value, depth: usize) Error!void {
    try indent(w, depth);
    if (get(f, "type")) |t| {
        const type_name = try string(t, "type");
        for ([_][]const u8{ "Boolean", "Integer", "Real", "String" }) |known| {
            if (std.mem.eql(u8, known, type_name)) break;
        } else return fail("unknown feature type '{s}'", .{type_name});
        try w.print("{s} ", .{type_name});
    }
    // `name`, or `reference` for a feature of an imported model.
    if (get(f, "reference") != null) {
        try writeReference(w, f);
    } else try writeName(w, try string(get(f, "name"), "feature name"));
    if (get(f, "cardinality")) |r| {
        try w.writeAll(" cardinality ");
        try writeRange(w, r);
    }
    const attributes = try array(get(f, "attributes"), "attributes");
    const is_abstract = if (get(f, "abstract")) |a| a == .bool and a.bool else false;
    if (is_abstract or attributes.len > 0) {
        try w.writeAll(" {");
        if (is_abstract) try w.writeAll("abstract");
        for (attributes, 0..) |a, i| {
            if (i > 0 or is_abstract) try w.writeAll(", ");
            try writeAttribute(alloc, w, a);
        }
        try w.writeByte('}');
    }
    try w.writeByte('\n');

    for (try array(get(f, "groups"), "groups")) |g| {
        const members = try array(get(g, "features"), "features");
        if (members.len == 0) continue;
        const kind = try string(get(g, "kind"), "group kind");
        try indent(w, depth + 1);
        if (std.mem.eql(u8, kind, "cardinality")) {
            try writeRange(w, g);
        } else {
            for ([_][]const u8{ "mandatory", "optional", "or", "alternative" }) |known| {
                if (std.mem.eql(u8, known, kind)) break;
            } else return fail("unknown group kind '{s}'", .{kind});
            try w.writeAll(kind);
        }
        try w.writeByte('\n');
        for (members) |m| try writeFeature(alloc, w, m, depth + 2);
    }
}

/// JSON as `write` produces it -> UVL text. `text` of a constraint is
/// ignored, its `ast` is written. `alloc` is an arena.
pub fn toUvl(alloc: Allocator, json: []const u8, w: *Writer) !void {
    diagnostic_len = 0;
    const model = std.json.parseFromSliceLeaky(Value, alloc, json, .{}) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return fail("not JSON: {t}", .{err}),
    };
    if (get(model, "namespace")) |n| try w.print("namespace {s}\n\n", .{try line(n, "namespace")});
    const includes = try array(get(model, "includes"), "includes");
    if (includes.len > 0) {
        try w.writeAll("include\n");
        for (includes) |i| try w.print("    {s}\n", .{try line(i, "include")});
        try w.writeByte('\n');
    }
    const imports = try array(get(model, "imports"), "imports");
    if (imports.len > 0) {
        try w.writeAll("imports\n");
        for (imports) |i| {
            try w.print("    {s}", .{try line(get(i, "name"), "import name")});
            if (get(i, "alias")) |a| try w.print(" as {s}", .{try line(a, "import alias")});
            try w.writeByte('\n');
        }
        try w.writeByte('\n');
    }
    try w.writeAll("features\n");
    try writeFeature(alloc, w, get(model, "root") orelse return fail("root is missing", .{}), 1);
    const constraints = try array(get(model, "constraints"), "constraints");
    if (constraints.len > 0) {
        try w.writeAll("\nconstraints\n");
        for (constraints) |c| {
            try w.writeAll("    ");
            try writeConstraint(alloc, w, c);
            try w.writeByte('\n');
        }
    }
}
