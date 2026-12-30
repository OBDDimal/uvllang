//! Readers for two explicit-hierarchy feature-model formats, backing
//! `any2uvl`'s FeatureIDE XML and SXFM (S.P.L.O.T.) input support:
//!
//!   - FeatureIDE XML (`<featureModel>` / `<extendedFeatureModel>`): a
//!     `<struct>` tree of `and`/`or`/`alt`/`feature` elements plus a
//!     `<constraints>` list of `<rule>` formulas (`var`/`not`/`conj`/
//!     `disj`/`imp`/`eq`/`atmost1`). Mirrors FeatJAR's
//!     `AXMLFeatureModelParser`.
//!   - SXFM: an indented `<feature_tree>` (`:r`/`:m`/`:o`/`:g [a,b]`/`: `
//!     lines, each feature as `Name(ID)`) plus `<constraints>` of CNF
//!     clauses over feature IDs (`id:~_a or _b`). FeatJAR has no SXFM
//!     reader; this follows the S.P.L.O.T. format.
//!
//! Both formats carry the hierarchy explicitly, so nothing is recovered
//! (no `recovery.zig`): both readers build one small tree
//! (`Feature`/`Group`) that `writeUvl` serializes.
//!
//! Content UVL can't express (FeatureIDE `hidden`, descriptions,
//! properties, tags; SXFM metadata) is dropped; `abstract` survives as
//! the `{abstract}` attribute. A constraint referencing an undeclared
//! feature, or with the wrong operand count, is dropped with a warning
//! instead of emitting invalid UVL.

const std = @import("std");
const diag = @import("diag");
const lexer = @import("lexer");
const Allocator = std.mem.Allocator;

pub const Error = error{
    OutOfMemory,
    InvalidInput,
    NoRoot,
    DuplicateFeature,
    UnsupportedStructure,
};

/// Why the last conversion failed, in a form meant for the user. The CLIs
/// print it and the C ABI appends it to `uvl_last_error`; `fail` fills it
/// and every entry point clears it first. (Single-threaded, like the C ABI's
/// own error buffer.)
var diagnostic_buf: [512]u8 = undefined;
var diagnostic_len: usize = 0;

pub fn lastDiagnostic() []const u8 {
    return diagnostic_buf[0..diagnostic_len];
}

pub fn clearDiagnostic() void {
    diagnostic_len = 0;
}

/// Records the message and returns `err`, so call sites read `return fail(error.X, ...)`.
pub fn fail(comptime err: anytype, comptime fmt: []const u8, args: anytype) @TypeOf(err) {
    const msg = std.fmt.bufPrint(&diagnostic_buf, fmt, args) catch diagnostic_buf[0..];
    diagnostic_len = msg.len;
    return err;
}

/// `fail` for input that cannot be read, also printed by the CLI.
fn invalid(comptime fmt: []const u8, args: anytype) Error {
    diag.print("Error: any2uvl: " ++ fmt ++ "\n", args);
    return fail(error.InvalidInput, fmt, args);
}

/// FeatJAR's `FeatureModelAttributes.ATTRIBUTE_NAMESPACE`: the namespace of
/// the `<property>` elements that carry feature attributes.
pub const attr_namespace = "de.featjar.feature.model.FeatureModelAttributes.attributes";

// ---------------------------------------------------------------------------
// Shared feature-tree model + UVL writer
// ---------------------------------------------------------------------------

const GroupKind = enum { mandatory, optional, or_group, alternative, cardinality };

const Group = struct {
    kind: GroupKind,
    /// Only meaningful for `.cardinality` (SXFM `[min,max]`, `max == null`
    /// is `*`); classified into or/alternative/cardinality at write time,
    /// once the member count is known.
    min: u32 = 0,
    max: ?u32 = null,
    members: std.ArrayList(*Feature) = .empty,
};

/// A UVL `key value` attribute; `value` is already UVL literal text.
const UvlAttr = struct { key: []const u8, value: []const u8 };

const Feature = struct {
    name: []const u8,
    abstract: bool = false,
    attrs: std.ArrayList(UvlAttr) = .empty,
    groups: std.ArrayList(*Group) = .empty,
};

const Model = struct {
    alloc: Allocator,
    root: ?*Feature = null,
    /// Constraint lines, already rendered as UVL constraint syntax.
    constraints: std.ArrayList([]const u8) = .empty,
    names: std.StringHashMap(*Feature),
    /// Why the rule being written cannot be.
    reason: []const u8 = "",
    /// The unknown feature that `reason` is about, if it is about one.
    reason_feature: ?[]const u8 = null,
    /// How many features are `hidden` and how many descriptions there are,
    /// neither of which UVL can express.
    hidden: usize = 0,
    descriptions: usize = 0,

    fn init(alloc: Allocator) Model {
        return .{ .alloc = alloc, .names = std.StringHashMap(*Feature).init(alloc) };
    }

    fn newFeature(self: *Model, raw_name: []const u8, is_abstract: bool) Error!*Feature {
        const name = try checkName(raw_name);
        if (name.len == 0) return invalid("a feature has no name", .{});
        const gop = try self.names.getOrPut(name);
        if (gop.found_existing) {
            diag.locate(.{ .feature = name });
            diag.print("Error: any2uvl: duplicate feature name '{s}'\n", .{name});
            return fail(error.DuplicateFeature, "duplicate feature name '{s}'", .{name});
        }
        const f = try self.alloc.create(Feature);
        f.* = .{ .name = name, .abstract = is_abstract };
        gop.value_ptr.* = f;
        return f;
    }

    /// The mandatory/optional group the next child of `parent` goes into: the
    /// last group if it has that kind, else a new one. Children keep their
    /// order that way.
    fn plainGroup(self: *Model, parent: *Feature, kind: GroupKind) Error!*Group {
        const last = parent.groups.getLastOrNull();
        if (last) |g| if (g.kind == kind) return g;
        return self.newGroup(parent, kind);
    }

    fn newGroup(self: *Model, parent: *Feature, kind: GroupKind) Error!*Group {
        const g = try self.alloc.create(Group);
        g.* = .{ .kind = kind };
        try parent.groups.append(self.alloc, g);
        return g;
    }
};

/// A quoted UVL name takes anything but `"` and line breaks. Such a name is
/// an error, not renamed.
fn checkName(name: []const u8) Error![]const u8 {
    if (std.mem.indexOfAny(u8, name, "\"\r\n") != null) {
        diag.locate(.{ .feature = name });
        diag.print("Error: any2uvl: '{s}' is not a UVL name\n", .{name});
        return fail(error.InvalidInput, "'{s}' is not a UVL name: it contains a quote or a line break", .{name});
    }
    return name;
}

/// Writes `name`, which `checkName` accepted, as a UVL name.
fn writeName(w: *std.Io.Writer, name: []const u8) std.Io.Writer.Error!void {
    if (lexer.isPlainName(name)) return w.writeAll(name);
    try w.print("\"{s}\"", .{name});
}

fn writeIndent(w: *std.Io.Writer, depth: usize) std.Io.Writer.Error!void {
    var i: usize = 0;
    while (i < depth) : (i += 1) try w.writeAll("    ");
}

fn writeFeature(w: *std.Io.Writer, f: *const Feature, depth: usize) std.Io.Writer.Error!void {
    try writeIndent(w, depth);
    try writeName(w, f.name);
    if (f.abstract or f.attrs.items.len > 0) {
        try w.writeAll(" {");
        var first = true;
        if (f.abstract) {
            try w.writeAll("abstract");
            first = false;
        }
        for (f.attrs.items) |a| {
            if (!first) try w.writeAll(", ");
            first = false;
            try writeName(w, a.key);
            try w.print(" {s}", .{a.value});
        }
        try w.writeByte('}');
    }
    try w.writeByte('\n');

    for (f.groups.items) |g| {
        if (g.members.items.len == 0) continue;
        try writeIndent(w, depth + 1);
        switch (effectiveKind(g)) {
            .mandatory => try w.writeAll("mandatory\n"),
            .optional => try w.writeAll("optional\n"),
            .or_group => try w.writeAll("or\n"),
            .alternative => try w.writeAll("alternative\n"),
            .cardinality => {
                try w.print("[{d}..", .{g.min});
                if (g.max) |m| try w.print("{d}", .{m}) else try w.writeByte('*');
                try w.writeAll("]\n");
            },
        }
        for (g.members.items) |m| try writeFeature(w, m, depth + 2);
    }
}

/// An SXFM `[min,max]` group is an `or`/`alternative` exactly when it
/// means one; anything else keeps its explicit cardinality.
fn effectiveKind(g: *const Group) GroupKind {
    if (g.kind != .cardinality) return g.kind;
    const count: u32 = @intCast(g.members.items.len);
    if (g.min == 1) {
        if (g.max) |m| {
            if (m == 1) return .alternative;
            if (m >= count) return .or_group;
        } else return .or_group;
    }
    return .cardinality;
}

fn writeUvl(alloc: Allocator, out_alloc: Allocator, model: *const Model) Error![]const u8 {
    var aw = std.Io.Writer.Allocating.init(out_alloc);
    defer aw.deinit();
    const w = &aw.writer;
    _ = alloc;

    const root = model.root orelse return error.NoRoot;
    w.writeAll("features\n") catch return error.OutOfMemory;
    writeFeature(w, root, 1) catch return error.OutOfMemory;
    if (model.constraints.items.len > 0) {
        w.writeAll("\nconstraints\n") catch return error.OutOfMemory;
        for (model.constraints.items) |c| {
            w.writeAll("    ") catch return error.OutOfMemory;
            w.writeAll(c) catch return error.OutOfMemory;
            w.writeByte('\n') catch return error.OutOfMemory;
        }
    }
    return aw.toOwnedSlice() catch return error.OutOfMemory;
}

// ---------------------------------------------------------------------------
// Minimal XML reader
// ---------------------------------------------------------------------------

const Attr = struct { name: []const u8, value: []const u8 };

const XNode = struct {
    name: []const u8,
    attrs: []const Attr = &.{},
    children: std.ArrayList(*XNode) = .empty,
    text: std.ArrayList(u8) = .empty,
    /// Where the element starts.
    line: u32 = 0,

    fn attr(self: *const XNode, key: []const u8) ?[]const u8 {
        for (self.attrs) |a| if (std.mem.eql(u8, a.name, key)) return a.value;
        return null;
    }

    fn attrIsTrue(self: *const XNode, key: []const u8) bool {
        const v = self.attr(key) orelse return false;
        return std.mem.eql(u8, v, "true");
    }

    fn child(self: *const XNode, name: []const u8) ?*XNode {
        for (self.children.items) |c| if (std.mem.eql(u8, c.name, name)) return c;
        return null;
    }
};

fn appendDecoded(alloc: Allocator, out: *std.ArrayList(u8), raw: []const u8) Allocator.Error!void {
    var i: usize = 0;
    while (i < raw.len) {
        if (raw[i] == '&') {
            if (std.mem.indexOfScalarPos(u8, raw, i, ';')) |semi| {
                const ent = raw[i + 1 .. semi];
                var handled = true;
                if (std.mem.eql(u8, ent, "lt")) {
                    try out.append(alloc, '<');
                } else if (std.mem.eql(u8, ent, "gt")) {
                    try out.append(alloc, '>');
                } else if (std.mem.eql(u8, ent, "amp")) {
                    try out.append(alloc, '&');
                } else if (std.mem.eql(u8, ent, "quot")) {
                    try out.append(alloc, '"');
                } else if (std.mem.eql(u8, ent, "apos")) {
                    try out.append(alloc, '\'');
                } else if (ent.len > 1 and ent[0] == '#') {
                    const cp: ?u21 = blk: {
                        const n = if (ent[1] == 'x' or ent[1] == 'X')
                            std.fmt.parseInt(u21, ent[2..], 16)
                        else
                            std.fmt.parseInt(u21, ent[1..], 10);
                        break :blk n catch null;
                    };
                    if (cp) |c| {
                        var buf: [4]u8 = undefined;
                        const n = std.unicode.utf8Encode(c, &buf) catch 0;
                        if (n > 0) try out.appendSlice(alloc, buf[0..n]) else handled = false;
                    } else handled = false;
                } else handled = false;
                if (handled) {
                    i = semi + 1;
                    continue;
                }
            }
        }
        try out.append(alloc, raw[i]);
        i += 1;
    }
}

fn decode(alloc: Allocator, raw: []const u8) Allocator.Error![]const u8 {
    if (std.mem.indexOfScalar(u8, raw, '&') == null) return raw;
    var out = std.ArrayList(u8).empty;
    try appendDecoded(alloc, &out, raw);
    return out.items;
}

fn isNameChar(c: u8) bool {
    return std.ascii.isAlphanumeric(c) or c == '_' or c == '-' or c == '.' or c == ':' or c >= 0x80;
}

/// Parses `src` into a DOM and returns its document element. Handles
/// declarations, comments, DOCTYPE, CDATA, character/entity references and
/// self-closing tags; does no schema or namespace processing.
fn parseXml(alloc: Allocator, src: []const u8) Error!*XNode {
    var i: usize = 0;
    return parseElements(alloc, src, &i) catch |err| switch (err) {
        error.InvalidInput => fail(error.InvalidInput, "malformed XML near line {d}", .{
            std.mem.countScalar(u8, src[0..@min(i, src.len)], '\n') + 1,
        }),
        else => err,
    };
}

/// `pos` is left at what is being read, for the error message of `parseXml`.
fn parseElements(alloc: Allocator, src: []const u8, pos: *usize) Error!*XNode {
    var stack = std.ArrayList(*XNode).empty;
    var root: ?*XNode = null;

    var i: usize = 0;
    var line: u32 = 1;
    var counted: usize = 0;
    while (i < src.len) {
        pos.* = i;
        if (src[i] != '<') {
            const end = std.mem.indexOfScalarPos(u8, src, i, '<') orelse src.len;
            if (stack.items.len > 0) try appendDecoded(alloc, &stack.items[stack.items.len - 1].text, src[i..end]);
            i = end;
            continue;
        }
        const rest = src[i..];
        if (std.mem.startsWith(u8, rest, "<!--")) {
            const e = std.mem.indexOfPos(u8, src, i + 4, "-->") orelse return error.InvalidInput;
            i = e + 3;
        } else if (std.mem.startsWith(u8, rest, "<![CDATA[")) {
            const e = std.mem.indexOfPos(u8, src, i + 9, "]]>") orelse return error.InvalidInput;
            if (stack.items.len > 0) try stack.items[stack.items.len - 1].text.appendSlice(alloc, src[i + 9 .. e]);
            i = e + 3;
        } else if (std.mem.startsWith(u8, rest, "<?")) {
            const e = std.mem.indexOfPos(u8, src, i + 2, "?>") orelse return error.InvalidInput;
            i = e + 2;
        } else if (std.mem.startsWith(u8, rest, "<!")) {
            // DOCTYPE, possibly with an [internal subset].
            var depth: usize = 0;
            var j = i + 2;
            while (j < src.len) : (j += 1) {
                if (src[j] == '[') depth += 1;
                if (src[j] == ']' and depth > 0) depth -= 1;
                if (src[j] == '>' and depth == 0) break;
            }
            if (j >= src.len) return error.InvalidInput;
            i = j + 1;
        } else if (std.mem.startsWith(u8, rest, "</")) {
            const e = std.mem.indexOfScalarPos(u8, src, i, '>') orelse return error.InvalidInput;
            const name = std.mem.trim(u8, src[i + 2 .. e], " \t\r\n");
            if (stack.items.len == 0 or !std.mem.eql(u8, stack.items[stack.items.len - 1].name, name))
                return error.InvalidInput;
            _ = stack.pop();
            i = e + 1;
        } else {
            var j = i + 1;
            const name_start = j;
            while (j < src.len and isNameChar(src[j])) j += 1;
            if (j == name_start) return error.InvalidInput;
            const node = try alloc.create(XNode);
            line += @intCast(std.mem.countScalar(u8, src[counted..i], '\n'));
            counted = i;
            node.* = .{ .name = src[name_start..j], .line = line };

            var attrs = std.ArrayList(Attr).empty;
            var self_closing = false;
            while (true) {
                while (j < src.len and std.ascii.isWhitespace(src[j])) j += 1;
                if (j >= src.len) return error.InvalidInput;
                if (src[j] == '>') {
                    j += 1;
                    break;
                }
                if (src[j] == '/') {
                    if (j + 1 >= src.len or src[j + 1] != '>') return error.InvalidInput;
                    self_closing = true;
                    j += 2;
                    break;
                }
                const an_start = j;
                while (j < src.len and isNameChar(src[j])) j += 1;
                if (j == an_start) return error.InvalidInput;
                const an = src[an_start..j];
                while (j < src.len and std.ascii.isWhitespace(src[j])) j += 1;
                if (j >= src.len or src[j] != '=') return error.InvalidInput;
                j += 1;
                while (j < src.len and std.ascii.isWhitespace(src[j])) j += 1;
                if (j >= src.len or (src[j] != '"' and src[j] != '\'')) return error.InvalidInput;
                const q = src[j];
                const v_end = std.mem.indexOfScalarPos(u8, src, j + 1, q) orelse return error.InvalidInput;
                try attrs.append(alloc, .{ .name = an, .value = try decode(alloc, src[j + 1 .. v_end]) });
                j = v_end + 1;
            }
            node.attrs = attrs.items;

            if (stack.items.len > 0) {
                try stack.items[stack.items.len - 1].children.append(alloc, node);
            } else if (root == null) {
                root = node;
            } else {
                return error.InvalidInput;
            }
            if (!self_closing) try stack.append(alloc, node);
            i = j;
        }
    }
    pos.* = src.len;
    if (stack.items.len != 0) return error.InvalidInput;
    return root orelse error.InvalidInput;
}

// ---------------------------------------------------------------------------
// FeatureIDE XML
// ---------------------------------------------------------------------------

fn isStructNode(name: []const u8) bool {
    return std.mem.eql(u8, name, "and") or std.mem.eql(u8, name, "or") or
        std.mem.eql(u8, name, "alt") or std.mem.eql(u8, name, "feature");
}

/// Adds the `<and>/<or>/<alt>/<feature>` element `x` as a child of
/// `parent` (null for the root), recursing into its own struct children.
/// Members of an `<or>`/`<alt>` go into `parent_group`; otherwise `mandatory`
/// (the element's `mandatory="true"`, only meaningful under an `<and>` or a
/// plain feature) picks the mandatory or optional group.
fn addStructNode(model: *Model, x: *const XNode, parent: ?*Feature, parent_group: ?*Group, mandatory: bool) Error!void {
    const name = std.mem.trim(u8, x.attr("name") orelse {
        diag.locate(.{ .line = x.line });
        return invalid("line {d}: <{s}> has no `name` attribute", .{ x.line, x.name });
    }, " \t\r\n");
    errdefer diag.locate(.{ .feature = name, .line = x.line });
    const f = try model.newFeature(name, x.attrIsTrue("abstract"));
    if (parent) |p| {
        const g = parent_group orelse try model.plainGroup(p, if (mandatory) .mandatory else .optional);
        try g.members.append(model.alloc, f);
    } else {
        model.root = f;
    }

    if (x.attrIsTrue("hidden")) model.hidden += 1;

    var group: ?*Group = null;
    if (std.mem.eql(u8, x.name, "or")) {
        group = try model.newGroup(f, .or_group);
    } else if (std.mem.eql(u8, x.name, "alt")) {
        group = try model.newGroup(f, .alternative);
    }
    const is_and = !(std.mem.eql(u8, x.name, "or") or std.mem.eql(u8, x.name, "alt"));
    var n_struct: usize = 0;
    for (x.children.items) |c| {
        // FeatureIDE's extended models use `<attribute name type value>`;
        // FeatJAR (its successor) `<property namespace data-type key value>`.
        if (std.mem.eql(u8, c.name, "attribute")) {
            errdefer diag.locate(.{ .line = c.line });
            try addAttribute(model, f, c);
            continue;
        }
        if (std.mem.eql(u8, c.name, "property")) {
            errdefer diag.locate(.{ .line = c.line });
            if (std.mem.eql(u8, c.attr("namespace") orelse "", attr_namespace)) try addAttribute(model, f, c);
            continue;
        }
        if (std.mem.eql(u8, c.name, "description")) model.descriptions += 1;
        if (!isStructNode(c.name)) continue; // description, property, ...
        n_struct += 1;
        try addStructNode(model, c, f, group, is_and and c.attrIsTrue("mandatory"));
    }
    // A group element without members is a leaf in UVL.
    if (n_struct == 0 and !std.mem.eql(u8, x.name, "feature")) {
        diag.warn(.empty_group, .{ .feature = name, .line = x.line }, "Warning: any2uvl: ", "<{s}> '{s}' has no children, treated as a leaf feature", .{ x.name, name });
    }
}

fn badValue(key: []const u8, value: []const u8, why: []const u8) Error {
    diag.print("Error: any2uvl: attribute '{s}' has the value '{s}': {s}\n", .{ key, value, why });
    return fail(error.InvalidInput, "attribute '{s}' has the value '{s}': {s}", .{ key, value, why });
}

/// FeatureIDE's extended feature models carry `<attribute name type unit
/// value configurable recursive/>`, FeatJAR `<property namespace data-type
/// key value/>`. `name`/`value`/`type` map onto a UVL
/// `{key value}` attribute; `unit`, `configurable` and `recursive` have no
/// UVL counterpart and are dropped, as are declarations without a value.
fn addAttribute(model: *Model, f: *Feature, x: *const XNode) Error!void {
    const raw_key = x.attr("name") orelse x.attr("key") orelse return;
    const raw_value = x.attr("value") orelse return;
    const type_name = x.attr("type") orelse x.attr("data-type") orelse "string";

    const value: []const u8 = if (std.ascii.eqlIgnoreCase(type_name, "boolean")) blk: {
        if (std.ascii.eqlIgnoreCase(raw_value, "true")) break :blk "true";
        if (std.ascii.eqlIgnoreCase(raw_value, "false")) break :blk "false";
        return badValue(raw_key, raw_value, "it is not a Boolean");
    } else if (std.ascii.eqlIgnoreCase(type_name, "string")) blk: {
        // UVL has no escapes: a string is written between the quotes it lacks.
        if (std.mem.indexOfAny(u8, raw_value, "\r\n") != null) return badValue(raw_key, raw_value, "it contains a line break");
        const quote: u8 = if (std.mem.indexOfScalar(u8, raw_value, '\'') == null) '\'' else '"';
        if (quote == '"' and std.mem.indexOfScalar(u8, raw_value, '"') != null) return badValue(raw_key, raw_value, "it contains both kinds of quote");
        break :blk try std.fmt.allocPrint(model.alloc, "{c}{s}{c}", .{ quote, raw_value, quote });
    } else blk: { // long / integer / double / float
        const t = std.mem.trim(u8, raw_value, " \t");
        _ = std.fmt.parseFloat(f64, t) catch return badValue(raw_key, raw_value, "it is not a number");
        break :blk t;
    };

    if (raw_key.len == 0) return;
    if (std.mem.eql(u8, raw_key, "abstract")) return; // would shadow the flag
    try f.attrs.append(model.alloc, .{ .key = try checkName(raw_key), .value = value });
}

const FormulaError = error{ OutOfMemory, UnknownFeature, BadArity, Unsupported };

fn writeFormulaList(
    model: *Model,
    w: *std.Io.Writer,
    items: []const *XNode,
    sep: []const u8,
) FormulaError!void {
    var first = true;
    for (items) |it| {
        if (!first) w.writeAll(sep) catch return error.OutOfMemory;
        first = false;
        try writeFormula(model, w, it, true);
    }
}

/// Renders a FeatureIDE formula element as UVL constraint syntax. Every
/// compound operand is parenthesized, so no precedence reasoning is needed.
fn writeFormula(model: *Model, w: *std.Io.Writer, x: *const XNode, nested: bool) FormulaError!void {
    const wr = struct {
        fn s(ww: *std.Io.Writer, text: []const u8) FormulaError!void {
            ww.writeAll(text) catch return error.OutOfMemory;
        }
    }.s;

    if (std.mem.eql(u8, x.name, "var")) {
        const name = std.mem.trim(u8, x.text.items, " \t\r\n");
        if (!model.names.contains(name)) {
            diag.print("Warning: any2uvl: constraint references unknown feature '{s}'\n", .{name});
            model.reason_feature = name;
            model.reason = std.fmt.allocPrint(model.alloc, "unknown feature '{s}'", .{name}) catch return error.OutOfMemory;
            return error.UnknownFeature;
        }
        writeName(w, name) catch return error.OutOfMemory;
        return;
    }

    // The operand elements, ignoring metadata children.
    var ops = std.ArrayList(*XNode).empty;
    defer ops.deinit(model.alloc);
    for (x.children.items) |c| {
        if (std.mem.eql(u8, c.name, "description") or std.mem.eql(u8, c.name, "property") or
            std.mem.eql(u8, c.name, "tags")) continue;
        try ops.append(model.alloc, c);
    }

    const open: []const u8 = if (nested) "(" else "";
    const close: []const u8 = if (nested) ")" else "";

    if (std.mem.eql(u8, x.name, "not")) {
        if (ops.items.len != 1) return error.BadArity;
        try wr(w, "!");
        try writeFormula(model, w, ops.items[0], true);
        // `!x` needs no parens around a bare variable, and nested `!` keeps its own.
    } else if (std.mem.eql(u8, x.name, "conj") or std.mem.eql(u8, x.name, "disj")) {
        if (ops.items.len == 0) return error.BadArity;
        if (ops.items.len == 1) return writeFormula(model, w, ops.items[0], nested);
        try wr(w, open);
        try writeFormulaList(model, w, ops.items, if (x.name[0] == 'c') " & " else " | ");
        try wr(w, close);
    } else if (std.mem.eql(u8, x.name, "imp") or std.mem.eql(u8, x.name, "eq")) {
        if (ops.items.len != 2) return error.BadArity;
        try wr(w, open);
        try writeFormula(model, w, ops.items[0], true);
        try wr(w, if (x.name[0] == 'i') " => " else " <=> ");
        try writeFormula(model, w, ops.items[1], true);
        try wr(w, close);
    } else if (std.mem.eql(u8, x.name, "atmost1")) {
        // Pairwise exclusion: no two operands may both hold.
        if (ops.items.len < 2) return error.BadArity;
        try wr(w, open);
        var first = true;
        for (ops.items, 0..) |a, ai| {
            for (ops.items[ai + 1 ..]) |b| {
                if (!first) try wr(w, " & ");
                first = false;
                try wr(w, "!(");
                try writeFormula(model, w, a, true);
                try wr(w, " & ");
                try writeFormula(model, w, b, true);
                try wr(w, ")");
            }
        }
        try wr(w, close);
    } else {
        diag.print("Warning: any2uvl: unknown constraint element <{s}>\n", .{x.name});
        model.reason_feature = null;
        model.reason = std.fmt.allocPrint(model.alloc, "unknown element <{s}>", .{x.name}) catch return error.OutOfMemory;
        return error.Unsupported;
    }
}

fn addRule(model: *Model, rule: *const XNode) Error!void {
    var formulas = std.ArrayList(*XNode).empty;
    defer formulas.deinit(model.alloc);
    for (rule.children.items) |c| {
        if (std.mem.eql(u8, c.name, "description")) model.descriptions += 1;
        if (std.mem.eql(u8, c.name, "description") or std.mem.eql(u8, c.name, "property") or
            std.mem.eql(u8, c.name, "tags")) continue;
        try formulas.append(model.alloc, c);
    }
    if (formulas.items.len != 1) {
        diag.warn(.dropped_constraint, .{ .line = rule.line }, "Warning: any2uvl: ", "dropping a <rule> with {d} formula elements (expected 1)", .{formulas.items.len});
        return;
    }

    var aw = std.Io.Writer.Allocating.init(model.alloc);
    writeFormula(model, &aw.writer, formulas.items[0], false) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.UnknownFeature, error.Unsupported => {
            diag.print("Warning: any2uvl: dropping a constraint that has no UVL equivalent\n", .{});
            diag.record(.dropped_constraint, .{ .feature = model.reason_feature, .line = rule.line }, "dropping a constraint: {s}", .{model.reason});
            return;
        },
        error.BadArity => {
            diag.warn(.dropped_constraint, .{ .line = rule.line }, "Warning: any2uvl: ", "dropping a constraint with a wrong operand count", .{});
            return;
        },
    };
    try model.constraints.append(model.alloc, try aw.toOwnedSlice());
}

fn warnMetadata(model: *const Model, comments: ?*const XNode) void {
    if (model.hidden > 0) diag.warn(.dropped_metadata, .{}, "Warning: any2uvl: ", "'hidden' of {d} feature(s) is dropped", .{model.hidden});
    if (model.descriptions > 0) diag.warn(.dropped_metadata, .{}, "Warning: any2uvl: ", "{d} description(s) are dropped", .{model.descriptions});
    const n_comments = if (comments) |c| c.children.items.len else 0;
    if (n_comments > 0) diag.warn(.dropped_metadata, .{}, "Warning: any2uvl: ", "{d} comment line(s) are dropped", .{n_comments});
}

/// FeatureIDE XML -> UVL text (allocated with `out_alloc`).
pub fn featureideToUvl(scratch: Allocator, out_alloc: Allocator, text: []const u8) Error![]const u8 {
    clearDiagnostic();
    const doc = try parseXml(scratch, text);
    if (!std.mem.eql(u8, doc.name, "featureModel") and !std.mem.eql(u8, doc.name, "extendedFeatureModel"))
        return invalid("the document element is <{s}>, not <featureModel>", .{doc.name});

    var model = Model.init(scratch);
    const struct_node = doc.child("struct") orelse return invalid("there is no <struct> element", .{});
    var roots: usize = 0;
    for (struct_node.children.items) |c| {
        if (!isStructNode(c.name)) continue;
        roots += 1;
        if (roots > 1) {
            diag.print("Error: any2uvl: FeatureIDE model has multiple root features\n", .{});
            return fail(error.InvalidInput, "the model has multiple root features", .{});
        }
        try addStructNode(&model, c, null, null, false);
    }
    if (roots == 0) {
        diag.print("Error: any2uvl: <struct> has no feature\n", .{});
        return fail(error.NoRoot, "<struct> has no feature", .{});
    }

    if (doc.child("constraints")) |cs| {
        for (cs.children.items) |r| {
            if (std.mem.eql(u8, r.name, "rule")) try addRule(&model, r);
        }
    }
    warnMetadata(&model, doc.child("comments"));
    return writeUvl(scratch, out_alloc, &model);
}

// ---------------------------------------------------------------------------
// SXFM
// ---------------------------------------------------------------------------

/// Text between `<tag>` and `</tag>`, or null if absent.
fn sectionBody(text: []const u8, tag: []const u8, buf: []u8) ?[]const u8 {
    const open = std.fmt.bufPrint(buf, "<{s}>", .{tag}) catch return null;
    const start_at = std.mem.indexOf(u8, text, open) orelse return null;
    const body_start = start_at + open.len;
    var close_buf: [64]u8 = undefined;
    const close = std.fmt.bufPrint(&close_buf, "</{s}>", .{tag}) catch return null;
    const end_at = std.mem.indexOfPos(u8, text, body_start, close) orelse return null;
    return text[body_start..end_at];
}

const NameId = struct { name: []const u8, id: []const u8 };

/// Splits `Name(ID)` at its last `(`. A line without a trailing `(ID)` uses
/// the whole text as both name and ID.
fn splitNameId(s: []const u8) NameId {
    const t = std.mem.trim(u8, s, " \t\r");
    if (t.len > 0 and t[t.len - 1] == ')') {
        if (std.mem.lastIndexOfScalar(u8, t, '(')) |p| {
            const name = std.mem.trim(u8, t[0..p], " \t");
            if (name.len > 0) return .{ .name = name, .id = t[p + 1 .. t.len - 1] };
        }
    }
    return .{ .name = t, .id = t };
}

const SxfmEntry = struct {
    indent: usize,
    feature: ?*Feature = null,
    group: ?*Group = null,
};

/// Parses a SXFM group header's `[min,max]` (an optional `(ID)` may precede it).
fn parseCardinality(s: []const u8, group: *Group) bool {
    const lb = std.mem.indexOfScalar(u8, s, '[') orelse return false;
    const rb = std.mem.indexOfScalarPos(u8, s, lb, ']') orelse return false;
    const inner = s[lb + 1 .. rb];
    const comma = std.mem.indexOfScalar(u8, inner, ',') orelse return false;
    const lo = std.mem.trim(u8, inner[0..comma], " \t");
    const hi = std.mem.trim(u8, inner[comma + 1 ..], " \t");
    group.min = std.fmt.parseInt(u32, lo, 10) catch return false;
    group.max = if (std.mem.eql(u8, hi, "*")) null else (std.fmt.parseInt(u32, hi, 10) catch return false);
    return true;
}

/// SXFM lets a feature have mandatory/optional children next to a group, or
/// several groups. UVL keeps a group apart from other children, and other
/// tools can't draw such a model either, so it is rejected.
fn rejectMixedGroups(model: *const Model) Error!void {
    var stack = std.ArrayList(*Feature).empty;
    try stack.append(model.alloc, model.root.?);
    while (stack.pop()) |f| {
        var plain_members: usize = 0;
        var real_groups: usize = 0;
        for (f.groups.items) |g| {
            if (g.members.items.len == 0) continue;
            if (g.kind == .mandatory or g.kind == .optional) plain_members += g.members.items.len else real_groups += 1;
            for (g.members.items) |m| try stack.append(model.alloc, m);
        }
        if (real_groups > 1 or (real_groups == 1 and plain_members > 0)) {
            diag.locate(.{ .feature = f.name });
            return fail(error.UnsupportedStructure,
                \\SXFM feature '{s}' has {s}. UVL allows a feature either plain mandatory/optional children or exactly one group, so this model cannot be converted. Move the group(s) under new child features in the SXFM file.
            , .{ f.name, if (real_groups > 1) "several groups" else "a group next to mandatory/optional children" });
        }
    }
}

/// The line of `text` that `part`, a slice of it, starts on.
fn lineOf(text: []const u8, part: []const u8) u64 {
    return std.mem.countScalar(u8, text[0 .. @intFromPtr(part.ptr) - @intFromPtr(text.ptr)], '\n') + 1;
}

/// SXFM -> UVL text (allocated with `out_alloc`).
pub fn sxfmToUvl(scratch: Allocator, out_alloc: Allocator, text: []const u8) Error![]const u8 {
    clearDiagnostic();
    var tagbuf: [64]u8 = undefined;
    const tree = sectionBody(text, "feature_tree", &tagbuf) orelse return invalid("there is no <feature_tree>...</feature_tree> section", .{});

    var model = Model.init(scratch);
    var ids = std.StringHashMap([]const u8).init(scratch); // ID -> feature name
    var stack = std.ArrayList(SxfmEntry).empty;

    var lines = std.mem.splitScalar(u8, tree, '\n');
    var number = lineOf(text, tree) - 1;
    while (lines.next()) |raw_line| {
        number += 1;
        errdefer diag.locate(.{ .line = number });
        const line = std.mem.trimEnd(u8, raw_line, " \t\r");
        const content = std.mem.trimStart(u8, line, " \t");
        if (content.len == 0) continue;
        if (content[0] != ':') {
            diag.warn(.ignored_input, .{ .line = number }, "Warning: any2uvl: ", "ignoring unrecognized SXFM tree line '{s}'", .{content});
            continue;
        }
        const indent = line.len - content.len;
        if (content.len < 2) return invalid("line {d}: ':' is not followed by a feature or a group", .{number});
        const kind = content[1];
        const rest = std.mem.trim(u8, content[2..], " \t");

        while (stack.items.len > 0 and stack.items[stack.items.len - 1].indent >= indent) _ = stack.pop();
        const top: ?SxfmEntry = if (stack.items.len > 0) stack.items[stack.items.len - 1] else null;

        switch (kind) {
            'r', 'm', 'o', ' ', '\t' => {
                const ni = splitNameId(if (kind == ' ' or kind == '\t') std.mem.trim(u8, content[1..], " \t") else rest);
                const name = try checkName(ni.name);
                const f = try model.newFeature(name, false);
                try ids.put(ni.id, name);
                if (kind == 'r') {
                    if (model.root != null) return invalid("line {d}: a second ':r' root", .{number});
                    model.root = f;
                } else if (kind == ' ' or kind == '\t') {
                    const g = (if (top) |t| t.group else null) orelse
                        return invalid("line {d}: the group member ': {s}' is not directly under a ':g' group", .{ number, name });
                    try g.members.append(scratch, f);
                } else {
                    const parent = (if (top) |t| t.feature else null) orelse {
                        if (top == null) return invalid("line {d}: ':{c} {s}' has no parent feature", .{ number, kind, name });
                        return invalid("line {d}: ':{c} {s}' is placed directly inside a ':g' group, which only takes members (': name')", .{ number, kind, name });
                    };
                    const g = try model.plainGroup(parent, if (kind == 'm') .mandatory else .optional);
                    try g.members.append(scratch, f);
                }
                try stack.append(scratch, .{ .indent = indent, .feature = f });
            },
            'g' => {
                const parent = (if (top) |t| t.feature else null) orelse
                    return invalid("line {d}: a ':g' group is not directly under a feature", .{number});
                const g = try model.newGroup(parent, .cardinality);
                if (!parseCardinality(rest, g))
                    return invalid("line {d}: ':g {s}' has no group cardinality such as [1,*]", .{ number, rest });
                try stack.append(scratch, .{ .indent = indent, .group = g });
            },
            else => return invalid("line {d}: '{s}' is not an SXFM line (':r', ':m', ':o', ':g' or ':')", .{ number, content }),
        }
    }
    if (model.root == null) {
        diag.print("Error: any2uvl: the feature tree has no ':r' root\n", .{});
        return fail(error.NoRoot, "the feature tree has no ':r' root", .{});
    }
    try rejectMixedGroups(&model);

    if (sectionBody(text, "constraints", &tagbuf)) |cs| {
        var clines = std.mem.splitScalar(u8, cs, '\n');
        number = lineOf(text, cs) - 1;
        outer: while (clines.next()) |raw| {
            number += 1;
            const line = std.mem.trim(u8, raw, " \t\r");
            if (line.len == 0) continue;
            // `label:literal or literal ...`
            const colon = std.mem.indexOfScalar(u8, line, ':') orelse continue;
            const body = std.mem.trim(u8, line[colon + 1 ..], " \t");

            var aw = std.Io.Writer.Allocating.init(scratch);
            var first = true;
            // Literals are separated by the word `or`; an ID may contain
            // spaces (models without explicit IDs use the feature name).
            var toks = std.mem.splitSequence(u8, body, " or ");
            while (toks.next()) |raw_tok| {
                const tok = std.mem.trim(u8, raw_tok, " \t");
                if (tok.len == 0) continue;
                var id = tok;
                var neg = false;
                while (id.len > 0 and (id[0] == '~' or id[0] == '!')) {
                    neg = !neg;
                    id = std.mem.trimStart(u8, id[1..], " \t");
                }
                const name = ids.get(id) orelse {
                    diag.warn(.dropped_constraint, .{ .line = number }, "Warning: any2uvl: ", "dropping SXFM constraint referencing unknown ID '{s}'", .{id});
                    continue :outer;
                };
                if (!first) aw.writer.writeAll(" | ") catch return error.OutOfMemory;
                first = false;
                if (neg) aw.writer.writeByte('!') catch return error.OutOfMemory;
                writeName(&aw.writer, name) catch return error.OutOfMemory;
            }
            if (first) continue;
            try model.constraints.append(scratch, try aw.toOwnedSlice());
        }
    }
    return writeUvl(scratch, out_alloc, &model);
}

// ---------------------------------------------------------------------------
// Format sniffing
// ---------------------------------------------------------------------------

pub const XmlKind = enum { featureide, sxfm };

/// Which XML feature-model dialect `source` is, by its document element
/// (after any `<?xml?>` declaration, comments and DOCTYPE), or null if it
/// isn't one of them.
pub fn sniffXml(source: []const u8) ?XmlKind {
    var i: usize = 0;
    while (i < source.len) {
        if (std.ascii.isWhitespace(source[i])) {
            i += 1;
        } else if (std.mem.startsWith(u8, source[i..], "<?")) {
            i = (std.mem.indexOfPos(u8, source, i, "?>") orelse return null) + 2;
        } else if (std.mem.startsWith(u8, source[i..], "<!--")) {
            i = (std.mem.indexOfPos(u8, source, i, "-->") orelse return null) + 3;
        } else if (std.mem.startsWith(u8, source[i..], "<!")) {
            i = (std.mem.indexOfScalarPos(u8, source, i, '>') orelse return null) + 1;
        } else if (source[i] == '<') {
            var j = i + 1;
            while (j < source.len and isNameChar(source[j])) j += 1;
            const tag = source[i + 1 .. j];
            if (std.mem.eql(u8, tag, "featureModel") or std.mem.eql(u8, tag, "extendedFeatureModel")) return .featureide;
            if (std.mem.eql(u8, tag, "feature_model")) return .sxfm;
            return null;
        } else return null;
    }
    return null;
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

fn expectContains(hay: []const u8, needle: []const u8) !void {
    if (std.mem.indexOf(u8, hay, needle) == null) {
        std.debug.print("expected to find:\n{s}\nin:\n{s}\n", .{ needle, hay });
        return error.TestExpectedEqual;
    }
}

test "FeatureIDE: tree, groups, abstract and constraints" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const xml =
        \\<?xml version="1.0" encoding="UTF-8" standalone="no"?>
        \\<featureModel>
        \\  <properties/>
        \\  <struct>
        \\    <and abstract="true" mandatory="true" name="Car">
        \\      <feature mandatory="true" name="Body"/>
        \\      <or name="Ports"><feature name="USB"/><feature name="CD"/></or>
        \\      <alt mandatory="true" name="Gearbox"><feature name="Manual"/><feature name="Auto"/></alt>
        \\      <feature name="Radio &amp; TV"/>
        \\    </and>
        \\  </struct>
        \\  <constraints>
        \\    <rule><imp><var>USB</var><var>Gearbox</var></imp></rule>
        \\    <rule><not><conj><var>CD</var><var>Manual</var></conj></not></rule>
        \\    <rule><imp><var>Nope</var><var>CD</var></imp></rule>
        \\  </constraints>
        \\</featureModel>
    ;
    const out = try featureideToUvl(a, a, xml);
    try expectContains(out, "Car {abstract}");
    // Children keep their order: a group per run of the same kind.
    try expectContains(out, "        mandatory\n            Body\n        optional\n            Ports\n                or\n                    USB\n                    CD\n        mandatory\n            Gearbox\n");
    try expectContains(out, "        optional\n            \"Radio & TV\"\n");
    try expectContains(out, "                alternative\n                    Manual\n                    Auto\n");
    try expectContains(out, "    USB => Gearbox\n");
    try expectContains(out, "    !(CD & Manual)\n");
    try std.testing.expect(std.mem.indexOf(u8, out, "Nope") == null);
}

test "FeatureIDE: rejects duplicate names and multiple roots" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try std.testing.expectError(error.DuplicateFeature, featureideToUvl(a, a,
        \\<featureModel><struct><and name="R"><feature name="X"/><feature name="X"/></and></struct></featureModel>
    ));
    try std.testing.expectError(error.InvalidInput, featureideToUvl(a, a,
        \\<featureModel><struct><feature name="A"/><feature name="B"/></struct></featureModel>
    ));
}

test "SXFM: tree, cardinality groups and CNF constraints" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const sxfm =
        "<feature_model name=\"Test\">\n" ++
        "<meta>\n" ++
        "<data name=\"description\">x</data>\n" ++
        "</meta>\n" ++
        "<feature_tree>\n" ++
        ":r Root(_r)\n" ++
        "\t:m Base(_b)\n" ++
        "\t:o Opt Feature(_o)\n" ++
        "\t:m Alts(_alts)\n" ++
        "\t\t:g (_r_1) [1,1]\n" ++
        "\t\t\t: Alt1(_a1)\n" ++
        "\t\t\t: Alt2(_a2)\n" ++
        "\t:m Ors(_ors)\n" ++
        "\t\t:g [1,*]\n" ++
        "\t\t\t: Or1(_o1)\n" ++
        "\t\t\t: Or2(_o2)\n" ++
        "\t:m Cards(_cards)\n" ++
        "\t\t:g [2,3]\n" ++
        "\t\t\t: C1(_c1)\n" ++
        "\t\t\t\t:o Deep(_d)\n" ++
        "\t\t\t: C2(_c2)\n" ++
        "\t\t\t: C3(_c3)\n" ++
        "</feature_tree>\n" ++
        "<constraints>\n" ++
        "constraint_1:~_a1 or _o1\n" ++
        "constraint_2:_b\n" ++
        "constraint_3:~_zzz or _b\n" ++
        "</constraints>\n" ++
        "</feature_model>\n";
    const out = try sxfmToUvl(a, a, sxfm);
    try expectContains(out, "    Root\n        mandatory\n            Base\n        optional\n            \"Opt Feature\"\n        mandatory\n            Alts\n                alternative\n                    Alt1\n                    Alt2\n");
    try expectContains(out, "            Ors\n                or\n                    Or1\n                    Or2\n");
    try expectContains(out, "            Cards\n                [2..3]\n                    C1\n                        optional\n                            Deep\n                    C2\n                    C3\n");
    try expectContains(out, "    !Alt1 | Or1\n    Base\n");
    try std.testing.expect(std.mem.indexOf(u8, out, "zzz") == null);
}

test "SXFM: a group next to other children, or several groups, is rejected" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const head = "<feature_model name=\"T\">\n<feature_tree>\n:r Root(_r)\n";
    const tail = "</feature_tree>\n</feature_model>\n";
    const mixed = head ++ "\t:m M(_m)\n\t:g [1,*]\n\t\t: X(_x)\n\t\t: Y(_y)\n" ++ tail;
    const two = head ++ "\t:g [1,*]\n\t\t: X(_x)\n\t:g [1,1]\n\t\t: P(_p)\n" ++ tail;
    try std.testing.expectError(error.UnsupportedStructure, sxfmToUvl(a, a, mixed));
    try std.testing.expectError(error.UnsupportedStructure, sxfmToUvl(a, a, two));
}

test "FeatJAR properties and FeatureIDE attributes both become UVL attributes" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const xml =
        "<featureModel><struct><and mandatory=\"true\" name=\"Root\">" ++
        "<feature name=\"A\"><property namespace=\"" ++ attr_namespace ++ "\" data-type=\"long\" key=\"Count\" value=\"4\"/>" ++
        "<property namespace=\"other\" data-type=\"long\" key=\"Skipped\" value=\"1\"/></feature>" ++
        "<feature name=\"B\"><attribute name=\"Price\" type=\"double\" value=\"1.5\"/></feature>" ++
        "</and></struct></featureModel>";
    const out = try featureideToUvl(a, a, xml);
    try expectContains(out, "A {Count 4}");
    try expectContains(out, "B {Price 1.5}");
    try std.testing.expect(std.mem.indexOf(u8, out, "Skipped") == null);
}

test "sniffXml distinguishes the two dialects" {
    try std.testing.expectEqual(XmlKind.featureide, sniffXml("<?xml version=\"1.0\"?>\n<!-- c -->\n<featureModel>").?);
    try std.testing.expectEqual(XmlKind.featureide, sniffXml("  <extendedFeatureModel>").?);
    try std.testing.expectEqual(XmlKind.sxfm, sniffXml("<feature_model name=\"x\">").?);
    try std.testing.expect(sniffXml("<html>") == null);
    try std.testing.expect(sniffXml("p cnf 1 1") == null);
}
