const std = @import("std");
const diag = @import("diag");
const builtin = @import("builtin");
const Allocator = std.mem.Allocator;
const tok = @import("token");
const Token = tok.Token;
const Kind = tok.Kind;
const builder_mod = @import("builder");
const Builder = builder_mod.Builder;
const constraint = @import("constraint");

pub const ParseError = error{ UnexpectedToken, UnexpectedEnd, NoFeatures, DuplicateFeature, UnknownReference, NotBoolean } || Allocator.Error || constraint.ParseError;

/// Feature cardinality rewriting, applied to a `ParseResult`.
pub const expand = @import("expand.zig");

const P = struct {
    alloc: Allocator,
    tokens: []const Token,
    pos: usize = 0,

    fn cur(p: *P) Token {
        return p.tokens[p.pos];
    }

    fn check(p: *P, k: Kind) bool {
        return p.cur().kind == k;
    }

    fn advance(p: *P) Token {
        const t = p.tokens[p.pos];
        if (p.pos + 1 < p.tokens.len) p.pos += 1;
        return t;
    }

    fn expect(p: *P, k: Kind) !void {
        if (!p.check(k)) return ParseError.UnexpectedToken;
        _ = p.advance();
    }

    fn skipNewlineIfPresent(p: *P) void {
        if (p.check(.newline)) _ = p.advance();
    }
};

fn isReferenceStart(k: Kind) bool {
    return k == .id_strict or k == .id_not_strict;
}

fn parseReferenceName(p: *P) ![]const u8 {
    if (!isReferenceStart(p.cur().kind)) return ParseError.UnexpectedToken;
    var name = std.ArrayList(u8).empty;
    try name.appendSlice(p.alloc, p.advance().text);
    while (p.check(.dot)) {
        _ = p.advance();
        try name.appendSlice(p.alloc, ".");
        if (!isReferenceStart(p.cur().kind)) return ParseError.UnexpectedToken;
        try name.appendSlice(p.alloc, p.advance().text);
    }
    return name.toOwnedSlice(p.alloc);
}

/// Parses the text of a `cardinality_lit` token (`[n]`, `[n..m]` or
/// `[n..*]`, brackets included). The lexer only emits well-formed text, so
/// malformed input falls back to `{0, 0}`.
fn parseCardinalityRange(text: []const u8) builder_mod.CardinalityRange {
    if (text.len < 2) return .{ .min = 0, .max = 0 };
    const inner = text[1 .. text.len - 1];
    if (std.mem.indexOf(u8, inner, "..")) |dot_idx| {
        const min = std.fmt.parseInt(u32, inner[0..dot_idx], 10) catch 0;
        const max_s = inner[dot_idx + 2 ..];
        if (std.mem.eql(u8, max_s, "*")) return .{ .min = min, .max = null };
        const max = std.fmt.parseInt(u32, max_s, 10) catch min;
        return .{ .min = min, .max = max };
    }
    const n = std.fmt.parseInt(u32, inner, 10) catch 0;
    return .{ .min = n, .max = n };
}

/// Splits a bracketed list such as `[a, b, c]` on its top-level commas, so
/// that `sum(A, B)` stays whole. Items are trimmed, `[]` has none.
fn splitTopLevelCommaList(alloc: Allocator, bracketed: []const u8) ![]const []const u8 {
    const inner = bracketed[1 .. bracketed.len - 1];
    var items = std.ArrayList([]const u8).empty;
    var depth: i32 = 0;
    var start: usize = 0;
    for (inner, 0..) |ch, i| {
        switch (ch) {
            '(', '[', '{' => depth += 1,
            ')', ']', '}' => depth -= 1,
            ',' => if (depth == 0) {
                try items.append(alloc, std.mem.trim(u8, inner[start..i], " \t\r\n"));
                start = i + 1;
            },
            else => {},
        }
    }
    const last = std.mem.trim(u8, inner[start..], " \t\r\n");
    if (last.len > 0) try items.append(alloc, last);
    return items.toOwnedSlice(alloc);
}

/// Parses one feature-local constraint from its source text and records it
/// in `b.feature_local_constraints`. Text that does not parse is skipped here
/// and reported by `checkConstraint`.
fn extractFeatureLocalConstraint(p: *P, b: *Builder, feature_name: []const u8, text: []const u8, line: u32) ParseError!void {
    const sub_tokens = lexer.tokenize(p.alloc, text) catch {
        reportConstraint(line, text, "cannot be parsed");
        return ParseError.UnexpectedToken;
    };
    const parsed = constraint.parseConstraint(p.alloc, sub_tokens, 0) catch |err| {
        reportConstraint(line, text, "cannot be parsed");
        return err;
    };
    try b.feature_local_constraints.append(p.alloc, .{
        .feature = feature_name,
        .node = parsed.node,
        .full = parsed.full,
        .text = text,
        .text_line = line,
        .saw_dot = parsed.saw_dot,
        .saw_comparison = parsed.saw_comparison,
        .saw_bool_op = parsed.saw_bool_op,
    });
}

fn isFeatureType(k: Kind) bool {
    return switch (k) {
        .string_key, .boolean_key, .integer_key, .real_key => true,
        else => false,
    };
}

/// The source text from `first` to `last` inclusive. Token texts are slices
/// of one buffer, so the span is the memory between them.
fn spanText(first: Token, last: Token) []const u8 {
    const start_addr = @intFromPtr(first.text.ptr);
    const end_addr = @intFromPtr(last.text.ptr) + last.text.len;
    return first.text.ptr[0 .. end_addr - start_addr];
}

fn isValueStart(k: Kind) bool {
    return switch (k) {
        .boolean_lit, .float, .integer, .string_lit, .id_not_strict, .lbrace, .lbrack => true,
        else => false,
    };
}

/// Consumes a balanced span that starts at the current bracket token and
/// returns its source text.
fn skipBalanced(p: *P) ParseError![]const u8 {
    const first = p.cur();
    var depth: i32 = 0;
    var last = first;
    while (true) {
        if (p.check(.eof)) return ParseError.UnexpectedEnd;
        const t = p.advance();
        last = t;
        switch (t.kind) {
            .lparen, .lbrack, .lbrace => depth += 1,
            .rparen, .rbrack, .rbrace => depth -= 1,
            else => {},
        }
        if (depth == 0) break;
    }
    return spanText(first, last);
}

/// Skips a `constraint <expr>` body up to the comma or closing brace that
/// ends it, outside parentheses.
fn skipUntilCommaOrRbrace(p: *P) ParseError![]const u8 {
    const first = p.cur();
    var depth: i32 = 0;
    var last = first;
    while (true) {
        if (p.check(.eof)) return ParseError.UnexpectedEnd;
        if (depth == 0 and (p.check(.comma) or p.check(.rbrace))) break;
        const t = p.advance();
        last = t;
        switch (t.kind) {
            .lparen => depth += 1,
            .rparen => depth -= 1,
            else => {},
        }
    }
    return spanText(first, last);
}

fn parseValue(p: *P) ParseError![]const u8 {
    return switch (p.cur().kind) {
        .boolean_lit, .float, .integer, .string_lit, .id_not_strict => p.advance().text,
        .lbrace, .lbrack => try skipBalanced(p),
        else => ParseError.UnexpectedToken,
    };
}

fn noteAttribute(p: *P, b: *Builder, feature_name: []const u8, a: builder_mod.SourceAttribute) !void {
    try b.hierarchy.getPtr(feature_name).?.written.append(p.alloc, a);
}

/// attribute: value_attribute | constraint_attribute
/// Only value attributes are recorded. Constraint attributes are kept in
/// `feature_local_constraints`.
fn parseAttribute(p: *P, b: *Builder, feature_name: []const u8) ParseError!void {
    switch (p.cur().kind) {
        .constraint_key => {
            _ = p.advance();
            const line = p.cur().line;
            const text = try skipUntilCommaOrRbrace(p);
            b.constraint_attribute_count += 1;
            const first = b.feature_local_constraints.items.len;
            try extractFeatureLocalConstraint(p, b, feature_name, text, line);
            try noteAttribute(p, b, feature_name, .{ .constraints = .{ .first = first, .count = 1, .is_list = false } });
        },
        .constraints_key => {
            _ = p.advance();
            const first = b.feature_local_constraints.items.len;
            if (p.check(.lbrack)) {
                const line = p.cur().line;
                const text = try skipBalanced(p);
                const items = try splitTopLevelCommaList(p.alloc, text);
                for (items) |item| {
                    try extractFeatureLocalConstraint(p, b, feature_name, item, line);
                }
            }
            b.constraint_attribute_count += 1;
            try noteAttribute(p, b, feature_name, .{ .constraints = .{ .first = first, .count = b.feature_local_constraints.items.len - first, .is_list = true } });
        },
        else => {
            // value_attribute: key value?. A bare key is not recorded.
            if (!isReferenceStart(p.cur().kind)) return ParseError.UnexpectedToken;
            const line = p.cur().line;
            const key = p.advance().text;
            const is_abstract_key = std.mem.eql(u8, key, "abstract");
            if (p.check(.lbrack)) {
                const vector = try skipBalanced(p);
                try noteAttribute(p, b, feature_name, .{ .value = .{ .key = key, .value = vector } });
                warnVector(feature_name, key, line);
            } else if (isValueStart(p.cur().kind)) {
                const value = try parseValue(p);
                try noteAttribute(p, b, feature_name, .{ .value = .{ .key = key, .value = value } });
                if (value[0] == '{') warnNested(feature_name, key, line);
                try b.addAttribute(feature_name, key, value);
                if (is_abstract_key and std.mem.eql(u8, value, "true")) b.markAbstract(feature_name);
            } else {
                try noteAttribute(p, b, feature_name, .{ .value = .{ .key = key, .value = null } });
                if (is_abstract_key) b.markAbstract(feature_name);
            }
        },
    }
}

/// attributes: OPEN_BRACE (attribute (COMMA attribute)*)? CLOSE_BRACE
fn parseAttributes(p: *P, b: *Builder, feature_name: []const u8) ParseError!void {
    try p.expect(.lbrace);
    if (!p.check(.rbrace)) {
        while (true) {
            try parseAttribute(p, b, feature_name);
            if (!p.check(.comma)) break;
            _ = p.advance();
        }
    }
    try p.expect(.rbrace);
    if (b.hierarchy.getPtr(feature_name).?.attributes.items.len > 0) {
        b.attributed_feature_count += 1;
    }
}

fn parseFeature(p: *P, b: *Builder) ParseError!void {
    var feature_type: ?[]const u8 = null;
    if (isFeatureType(p.cur().kind)) {
        feature_type = p.advance().text;
        b.typed_feature_count += 1;
    }

    const name = try parseReferenceName(p);
    if (b.features.contains(name)) return ParseError.DuplicateFeature;
    try b.startFeature(name);
    defer b.endFeature();
    if (feature_type) |t| b.setFeatureType(name, t);

    if (p.check(.cardinality_key)) {
        _ = p.advance();
        const range_text = p.cur().text;
        try p.expect(.cardinality_lit);
        b.hierarchy.getPtr(name).?.cardinality = parseCardinalityRange(range_text);
        b.cardinality_feature_count += 1;
    }
    if (p.check(.lbrace)) try parseAttributes(p, b, name);

    try p.expect(.newline);

    if (p.check(.indent)) {
        _ = p.advance();
        while (!p.check(.dedent)) {
            try parseGroup(p, b);
        }
        try p.expect(.dedent);
    }
}

fn parseGroupSpec(p: *P, b: *Builder) ParseError!void {
    try p.expect(.newline);
    try p.expect(.indent);
    while (!p.check(.dedent)) {
        try parseFeature(p, b);
    }
    try p.expect(.dedent);
}

fn parseGroup(p: *P, b: *Builder) ParseError!void {
    switch (p.cur().kind) {
        .or_group => {
            _ = p.advance();
            try b.startGroup(.or_group);
            defer b.endGroup();
            try parseGroupSpec(p, b);
        },
        .alternative => {
            _ = p.advance();
            try b.startGroup(.xor_group);
            defer b.endGroup();
            try parseGroupSpec(p, b);
        },
        .mandatory => {
            _ = p.advance();
            try b.startGroup(.mandatory_children);
            defer b.endGroup();
            try parseGroupSpec(p, b);
        },
        .optional => {
            _ = p.advance();
            try b.startGroup(.optional_children);
            defer b.endGroup();
            try parseGroupSpec(p, b);
        },
        .cardinality_lit => {
            // No group is opened: the members are plain optional children and
            // the bound is only encoded by `--conversion`, from
            // `Builder.cardinality_groups`.
            const range = parseCardinalityRange(p.cur().text);
            _ = p.advance();
            b.cardinality_group_count += 1;
            const parent = b.current_feature.?; // groups only ever occur inside a feature
            const before = if (b.hierarchy.getPtr(parent)) |info| info.children.items.len else 0;
            try parseGroupSpec(p, b);
            var cg = builder_mod.CardinalityGroup{ .parent = parent, .range = range };
            if (b.hierarchy.getPtr(parent)) |info| {
                for (info.children.items[before..]) |edge| {
                    try cg.members.append(b.alloc, edge.name);
                }
            }
            try b.cardinality_groups.append(b.alloc, cg);
        },
        else => return ParseError.UnexpectedToken,
    }
}

pub const ConstraintInfo = struct {
    node: ?*constraint.Node,
    /// The whole tree, also where `node` is null (see `constraint.ConstraintParse.full`).
    full: *constraint.Node,
    text_line: u32,
    /// The constraint as written.
    text: []const u8,
    saw_dot: bool,
    saw_comparison: bool,
    saw_bool_op: bool,
};

pub const Import = struct { name: []const u8, alias: ?[]const u8 };

pub const ParseResult = struct {
    builder: Builder,
    constraints: []ConstraintInfo,
    /// The header sections as written.
    namespace: ?[]const u8 = null,
    includes: []const []const u8 = &.{},
    imports: []const Import = &.{},
};

/// includes: INCLUDE_KEY NEWLINE INDENT include_line* DEDENT
/// include_line: language_level NEWLINE
/// Language-level semantics don't matter for CNF, the lines are only kept.
fn parseIncludes(p: *P, out: *std.ArrayList([]const u8)) ParseError!void {
    try p.expect(.include_key);
    try p.expect(.newline);
    try p.expect(.indent);
    while (!p.check(.dedent)) {
        // language_level: major_level (DOT (minor_level | MUL))?
        const first = p.advance(); // major_level keyword
        var last = first;
        if (p.check(.dot)) {
            _ = p.advance();
            last = p.advance(); // minor_level keyword or '*'
        }
        try out.append(p.alloc, spanText(first, last));
        try p.expect(.newline);
    }
    try p.expect(.dedent);
}

/// imports: IMPORTS_KEY NEWLINE INDENT import_line* DEDENT
/// import_line: reference (AS_KEY reference)? NEWLINE
fn parseImports(p: *P, out: *std.ArrayList(Import)) ParseError!void {
    try p.expect(.imports_key);
    try p.expect(.newline);
    try p.expect(.indent);
    while (!p.check(.dedent)) {
        const name = try parseReferenceName(p);
        var alias: ?[]const u8 = null;
        if (p.check(.as_key)) {
            _ = p.advance();
            alias = try parseReferenceName(p);
        }
        try out.append(p.alloc, .{ .name = name, .alias = alias });
        try p.expect(.newline);
    }
    try p.expect(.dedent);
}

/// Whether the warnings about the model itself are printed. The Python
/// wrapper switches them off after the first parse of a source.
pub threadlocal var parse_warnings: bool = true;
/// Set by a caller that keeps the whole model, so nothing gets dropped.
pub threadlocal var keeps_whole_model: bool = false;

/// Warns about the model, unless `parse_warnings` is off.
fn parseWarning(code: diag.Code, at: diag.At, comptime fmt: []const u8, args: anytype) void {
    if (!parse_warnings) return;
    if (keeps_whole_model and code != .unsatisfiable_group) return;
    diag.warn(code, at, "Warning: ", fmt, args);
}

fn warnGroupBound(parent: []const u8, min: u32, members: usize) void {
    parseWarning(.unsatisfiable_group, .{ .feature = parent }, "the group below '{s}' requires {d} of its {d} member(s): '{s}' can never be selected", .{ parent, min, members, parent });
}

fn checkConstraint(b: *const Builder, imports: bool, line: u32, text: []const u8, full: *const constraint.Node) ParseError!void {
    const not_boolean = "is a number, not a Boolean: a constraint must be true or false (compare it, e.g. with > 0)";
    if (imports) {
        checkBare(full) catch |err| {
            reportConstraint(line, text, not_boolean);
            return err;
        };
        return;
    }
    checkReferences(b, full) catch |err| {
        switch (err) {
            error.NotBoolean => reportConstraint(line, text, not_boolean),
            error.UnknownReference => reportConstraint(line, text, "refers to an unknown feature or to an attribute without a scalar value"),
        }
        return err;
    };
}

fn warnVector(feature: []const u8, key: []const u8, line: u32) void {
    parseWarning(.unsupported_construct, .{ .feature = feature, .line = line }, "vector attributes are not supported: '{s}' of feature '{s}' is dropped; a constraint naming it is an error", .{ key, feature });
}

fn warnNested(feature: []const u8, key: []const u8, line: u32) void {
    parseWarning(.unsupported_construct, .{ .feature = feature, .line = line }, "nested attributes are not supported: '{s}' of feature '{s}' is kept as written (" ++ diag.names.rewriter ++ "), but is left out of SMT-LIB and CNF and a constraint naming it ('{s}.{s}.<name>') is an error", .{ key, feature, feature, key });
}

/// The first problem `parseModel` found in the model, in words, or empty. It
/// is what the tools print on stderr, kept for callers that cannot (wasm).
pub const diagnostic = lexer.diagnostic;
const setDiagnostic = lexer.setDiagnostic;

fn reportConstraint(line: u32, text: []const u8, problem: []const u8) void {
    const trimmed = std.mem.trim(u8, text, " \t\r\n");
    diag.locate(.{ .line = line });
    setDiagnostic("line {d}: constraint '{s}' {s}", .{ line, trimmed, problem });
    diag.print("Error: line {d}: constraint '{s}' {s}\n", .{ line, trimmed, problem });
}

/// Every reference must name a feature or a declared scalar attribute.
fn checkReference(b: *const Builder, name: []const u8) error{UnknownReference}!void {
    if (b.features.contains(name)) return;
    const dot = constraint.lastDot(name) orelse return error.UnknownReference;
    const info = b.hierarchy.get(name[0..dot]) orelse return error.UnknownReference;
    for (info.attributes.items) |a| {
        if (!std.mem.eql(u8, a.key, name[dot + 1 ..])) continue;
        if (a.value.len == 0 or a.value[0] == '[' or a.value[0] == '{') break;
        return;
    }
    return error.UnknownReference;
}

fn checkArithReferences(b: *const Builder, n: *const constraint.ArithNode) error{UnknownReference}!void {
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

/// A number is not a Boolean: a bare arithmetic term, or a numeric attribute
/// on its own, is no constraint.
fn isBareValue(b: *const Builder, name: []const u8) bool {
    if (b.features.contains(name)) return false;
    const dot = constraint.lastDot(name) orelse return false;
    const info = b.hierarchy.get(name[0..dot]) orelse return false;
    for (info.attributes.items) |a| {
        if (!std.mem.eql(u8, a.key, name[dot + 1 ..])) continue;
        return !std.mem.eql(u8, a.value, "true") and !std.mem.eql(u8, a.value, "false");
    }
    return false;
}

fn checkReferences(b: *const Builder, n: *const constraint.Node) error{ UnknownReference, NotBoolean }!void {
    switch (n.*) {
        .lit => |name| {
            try checkReference(b, name);
            if (isBareValue(b, name)) return error.NotBoolean;
        },
        .not => |inner| try checkReferences(b, inner),
        .and_, .or_, .implies, .equiv => |ab| {
            try checkReferences(b, ab[0]);
            try checkReferences(b, ab[1]);
        },
        .cmp => |cmp| {
            try checkArithReferences(b, cmp.lhs);
            try checkArithReferences(b, cmp.rhs);
        },
        .invalid => return error.NotBoolean,
    }
}

/// The part of `checkReferences` that needs no other model: a bare
/// arithmetic term.
fn checkBare(n: *const constraint.Node) error{NotBoolean}!void {
    switch (n.*) {
        .not => |inner| try checkBare(inner),
        .and_, .or_, .implies, .equiv => |ab| {
            try checkBare(ab[0]);
            try checkBare(ab[1]);
        },
        .invalid => return error.NotBoolean,
        .lit, .cmp => {},
    }
}

fn allFeatures(b: *const Builder, n: *const constraint.Node) bool {
    return switch (n.*) {
        .lit => |name| b.features.contains(name),
        .not => |a| allFeatures(b, a),
        .and_, .or_, .implies, .equiv => |ab| allFeatures(b, ab[0]) and allFeatures(b, ab[1]),
        .cmp, .invalid => false,
    };
}

/// Printed here so that no tool can read a model without saying so. Silent
/// on wasm, where stderr is not available: the Python and JS wrappers warn.
fn warnImports() void {
    parseWarning(.unsupported_construct, .{}, "imports and namespaces are not supported: imported models are not loaded, so their features have no subtree and their constraints are missing", .{});
}

/// The name as it is written out: without quotes.
fn unquoted(alloc: Allocator, name: []const u8) ![]const u8 {
    if (std.mem.indexOfScalar(u8, name, '"') == null) return name;
    return std.mem.replaceOwned(u8, alloc, name, "\"", "");
}

/// Whether feature cardinality gives some feature the name `name`: a clone
/// is `F@i`, and a feature below clones repeats their indices (`A@i@j`).
/// `names` maps the unquoted name of every declared feature to the written one.
fn isInstanceName(b: *const Builder, names: *const std.StringHashMap([]const u8), name: []const u8) !bool {
    var indices = std.ArrayList(u32).empty;
    var base = name;
    while (std.mem.lastIndexOfScalar(u8, base, '@')) |at| {
        const digits = base[at + 1 ..];
        if (digits.len == 0 or digits[0] == '0') return false;
        for (digits) |c| if (!std.ascii.isDigit(c)) return false;
        try indices.append(names.allocator, std.fmt.parseInt(u32, digits, 10) catch return false);
        base = base[0..at];
        const declared = names.get(base) orelse continue;

        // `indices` is innermost first, as is the walk up from `declared`.
        var used: usize = 0;
        var cur: ?[]const u8 = declared;
        while (cur) |c| {
            const info = b.hierarchy.get(c).?;
            if (info.cardinality) |range| {
                const max = range.max orelse std.math.maxInt(u32);
                if (max > 1 and used < indices.items.len and indices.items[used] <= max) used += 1;
            }
            cur = info.parent;
        }
        if (used == indices.items.len) return true;
    }
    return false;
}

/// Feature names must stay distinct as written out, including the names of
/// the instances that feature cardinality stands for.
fn checkNames(alloc: Allocator, b: *const Builder) !void {
    var names = std.StringHashMap([]const u8).init(alloc);
    for (b.ordered_features.items) |name| {
        const gop = try names.getOrPut(try unquoted(alloc, name));
        if (gop.found_existing) return reportName(name, "is declared twice (quotes do not distinguish names)");
        gop.value_ptr.* = name;
    }
    for (b.ordered_features.items) |name| {
        if (try isInstanceName(b, &names, try unquoted(alloc, name))) {
            return reportName(name, "collides with a generated instance name (name@index) of a feature cardinality");
        }
    }
}

fn reportName(name: []const u8, problem: []const u8) error{DuplicateFeature} {
    diag.locate(.{ .feature = name });
    setDiagnostic("feature name '{s}' {s}", .{ name, problem });
    diag.print("Error: feature name '{s}' {s}\n", .{ name, problem });
    return error.DuplicateFeature;
}

/// The line of the next token that is not layout, as the layout tokens carry
/// the line before.
fn errorLine(p: *const P) u32 {
    var i = p.pos;
    while (i < p.tokens.len and (p.tokens[i].kind == .newline or p.tokens[i].kind == .indent or p.tokens[i].kind == .dedent)) i += 1;
    return p.tokens[@min(i, p.tokens.len - 1)].line;
}

pub fn parseModel(alloc: Allocator, tokens: []const Token) ParseError!ParseResult {
    var p = P{ .alloc = alloc, .tokens = tokens };
    errdefer lexer.error_line = errorLine(&p);
    var b = Builder.init(alloc);
    var namespace: ?[]const u8 = null;
    var includes: std.ArrayList([]const u8) = .empty;
    var import_list: std.ArrayList(Import) = .empty;

    if (p.check(.namespace_key)) {
        _ = p.advance();
        namespace = try parseReferenceName(&p);
        p.skipNewlineIfPresent();
    }
    if (p.check(.include_key)) {
        try parseIncludes(&p, &includes);
        p.skipNewlineIfPresent();
    }
    var imports = false;
    if (p.check(.imports_key)) {
        imports = true;
        warnImports();
        try parseImports(&p, &import_list);
        p.skipNewlineIfPresent();
    }
    if (p.check(.features_key)) {
        _ = p.advance();
        try p.expect(.newline);
        try p.expect(.indent);
        try parseFeature(&p, &b);
        try p.expect(.dedent);
        p.skipNewlineIfPresent();
    }

    var constraints = std.ArrayList(ConstraintInfo).empty;
    if (p.check(.constraints_key)) {
        _ = p.advance();
        try p.expect(.newline);
        try p.expect(.indent);
        while (!p.check(.dedent)) {
            const line = p.cur().line;
            const start_pos = p.pos;
            const parsed = try constraint.parseConstraint(alloc, p.tokens, p.pos);
            p.pos = parsed.end_pos;
            const text = spanText(p.tokens[start_pos], p.tokens[parsed.end_pos - 1]);
            try p.expect(.newline);
            try constraints.append(alloc, .{
                .node = parsed.node,
                .full = parsed.full,
                .text_line = line,
                .text = text,
                .saw_dot = parsed.saw_dot,
                .saw_comparison = parsed.saw_comparison,
                .saw_bool_op = parsed.saw_bool_op,
            });
        }
        try p.expect(.dedent);
    }

    // Rejects input that is not UVL (a DIMACS or SMT-LIB file) instead of
    // returning an empty model.
    if (b.ordered_features.items.len == 0) return ParseError.NoFeatures;

    // Anything left over (a misspelled section, a bad indent) is an error and
    // not silently dropped.
    while (p.check(.newline)) _ = p.advance();
    if (!p.check(.eof)) return ParseError.UnexpectedToken;
    try checkNames(alloc, &b);

    // A dotted name may be a feature (imported ones are written that way),
    // not an attribute: such constraints are Boolean after all.
    for (constraints.items) |*c| {
        if (c.saw_dot and !c.saw_comparison and allFeatures(&b, c.full)) {
            c.node = c.full;
            c.saw_dot = false;
        }
    }
    for (b.feature_local_constraints.items) |*c| {
        if (c.saw_dot and !c.saw_comparison and allFeatures(&b, c.full)) {
            c.node = c.full;
            c.saw_dot = false;
        }
    }

    for (b.cardinality_groups.items) |cg| {
        if (cg.range.min > cg.members.items.len) warnGroupBound(cg.parent, cg.range.min, cg.members.items.len);
    }

    // With imports the referenced names may live in another file.
    for (constraints.items) |c| try checkConstraint(&b, imports, c.text_line, c.text, c.full);
    for (b.feature_local_constraints.items) |c| try checkConstraint(&b, imports, c.text_line, c.text, c.full);

    return .{
        .builder = b,
        .constraints = try constraints.toOwnedSlice(alloc),
        .namespace = namespace,
        .includes = includes.items,
        .imports = import_list.items,
    };
}

const lexer = @import("lexer");

test "feature type and attributes are captured" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const src =
        \\features
        \\    Root {abstract, weight 3, "quoted key" 'val'}
        \\        optional
        \\            String Label {default "hello", tags [1, 2]}
        \\
        \\constraints
        \\    Root => Label
        \\
    ;
    const tokens = try lexer.tokenize(alloc, src);
    const result = try parseModel(alloc, tokens);

    try std.testing.expectEqualStrings("Root", result.builder.root.?);
    try std.testing.expectEqual(@as(usize, 2), result.builder.ordered_features.items.len);
    try std.testing.expectEqualStrings("Root", result.builder.ordered_features.items[0]);
    try std.testing.expectEqualStrings("Label", result.builder.ordered_features.items[1]);

    const root_info = result.builder.hierarchy.get("Root").?;
    try std.testing.expect(root_info.feature_type == null);
    // "abstract" is a bare key and is not recorded.
    try std.testing.expectEqual(@as(usize, 2), root_info.attributes.items.len);
    try std.testing.expectEqualStrings("weight", root_info.attributes.items[0].key);
    try std.testing.expectEqualStrings("3", root_info.attributes.items[0].value);
    try std.testing.expectEqualStrings("\"quoted key\"", root_info.attributes.items[1].key);
    try std.testing.expectEqualStrings("'val'", root_info.attributes.items[1].value);

    const label_info = result.builder.hierarchy.get("Label").?;
    try std.testing.expectEqualStrings("String", label_info.feature_type.?);
    try std.testing.expectEqualStrings("Root", label_info.parent.?);
    // The vector `tags` is dropped.
    try std.testing.expectEqual(@as(usize, 1), label_info.attributes.items.len);
    try std.testing.expectEqualStrings("default", label_info.attributes.items[0].key);
    try std.testing.expectEqualStrings("\"hello\"", label_info.attributes.items[0].value);

    try std.testing.expectEqual(@as(usize, 1), result.builder.typed_feature_count);
    try std.testing.expectEqual(@as(usize, 2), result.builder.attributed_feature_count);
    try std.testing.expectEqual(@as(usize, 0), result.builder.cardinality_group_count);
    try std.testing.expectEqual(@as(usize, 0), result.builder.cardinality_feature_count);
    try std.testing.expectEqual(@as(usize, 0), result.builder.constraint_attribute_count);

    try std.testing.expectEqual(@as(usize, 1), result.constraints.len);
    try std.testing.expectEqualStrings("Root => Label", result.constraints[0].text);
}

test "constraint attribute bodies are skipped, not extracted" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const src =
        \\features
        \\    Root {constraint A => B, constraints [A, B]}
        \\        optional
        \\            A
        \\            B
        \\
    ;
    const tokens = try lexer.tokenize(alloc, src);
    const result = try parseModel(alloc, tokens);

    const root_info = result.builder.hierarchy.get("Root").?;
    try std.testing.expectEqual(@as(usize, 0), root_info.attributes.items.len);
    try std.testing.expectEqual(@as(usize, 0), result.constraints.len);
    try std.testing.expectEqual(@as(usize, 2), result.builder.constraint_attribute_count);

    // `constraint A => B` is one feature-local constraint, `constraints [A, B]`
    // is two, each a plain `.lit` node.
    try std.testing.expectEqual(@as(usize, 3), result.builder.feature_local_constraints.items.len);
    const flc = result.builder.feature_local_constraints.items;
    try std.testing.expectEqualStrings("Root", flc[0].feature);
    try std.testing.expectEqualStrings("A => B", flc[0].text);
    try std.testing.expect(flc[0].node != null);
    try std.testing.expectEqualStrings("A", flc[1].text);
    try std.testing.expectEqualStrings("B", flc[2].text);
}

test "cardinality counters: group and feature cardinality" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const src =
        \\features
        \\    Root
        \\        [1..2]
        \\            A cardinality [1..3]
        \\            B
        \\
    ;
    const tokens = try lexer.tokenize(alloc, src);
    const result = try parseModel(alloc, tokens);

    try std.testing.expectEqual(@as(usize, 1), result.builder.cardinality_group_count);
    try std.testing.expectEqual(@as(usize, 1), result.builder.cardinality_feature_count);
    try std.testing.expectEqual(@as(usize, 0), result.builder.typed_feature_count);
    try std.testing.expectEqual(@as(usize, 0), result.builder.attributed_feature_count);

    try std.testing.expectEqual(@as(usize, 1), result.builder.cardinality_groups.items.len);
    const cg = result.builder.cardinality_groups.items[0];
    try std.testing.expectEqualStrings("Root", cg.parent);
    try std.testing.expectEqual(@as(u32, 1), cg.range.min);
    try std.testing.expectEqual(@as(?u32, 2), cg.range.max);
    try std.testing.expectEqual(@as(usize, 2), cg.members.items.len);
    try std.testing.expectEqualStrings("A", cg.members.items[0]);
    try std.testing.expectEqualStrings("B", cg.members.items[1]);
}

test "cardinality range parsing: bare, range, and unbounded forms" {
    try std.testing.expectEqual(builder_mod.CardinalityRange{ .min = 3, .max = 3 }, parseCardinalityRange("[3]"));
    try std.testing.expectEqual(builder_mod.CardinalityRange{ .min = 1, .max = 3 }, parseCardinalityRange("[1..3]"));
    try std.testing.expectEqual(builder_mod.CardinalityRange{ .min = 2, .max = null }, parseCardinalityRange("[2..*]"));
}

test "splitTopLevelCommaList: nested commas inside a function call are not split" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const items = try splitTopLevelCommaList(alloc, "[sum(A, B) > 3, C]");
    try std.testing.expectEqual(@as(usize, 2), items.len);
    try std.testing.expectEqualStrings("sum(A, B) > 3", items[0]);
    try std.testing.expectEqualStrings("C", items[1]);

    const empty = try splitTopLevelCommaList(alloc, "[]");
    try std.testing.expectEqual(@as(usize, 0), empty.len);
}

test "parseModel rejects a zero-feature model (e.g. non-UVL input)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const tokens = try lexer.tokenize(alloc, "p cnf 1 1\n1 0\n");
    try std.testing.expectError(ParseError.NoFeatures, parseModel(alloc, tokens));
}

test "parseModel accepts a single-feature model" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const tokens = try lexer.tokenize(alloc, "features\n    Root\n");
    const result = try parseModel(alloc, tokens);
    try std.testing.expectEqual(@as(usize, 1), result.builder.ordered_features.items.len);
}

test "parseModel: names that would clash as written out or once cloned" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const clashing = [_][]const u8{
        "features\n\tR\n\t\toptional\n\t\t\tF\n\t\t\t\"F\"\n",
        "features\n\tR\n\t\toptional\n\t\t\tF cardinality [1..2]\n\t\t\t\"F@2\"\n",
        "features\n\tR\n\t\toptional\n\t\t\tF cardinality [1..2]\n\t\t\t\toptional\n\t\t\t\t\tA\n\t\t\t\"A@1\"\n",
    };
    for (clashing) |text| {
        const tokens = try lexer.tokenize(a, text);
        try std.testing.expectError(error.DuplicateFeature, parseModel(a, tokens));
    }
    // No instance has this name.
    const tokens = try lexer.tokenize(a, "features\n\tR\n\t\toptional\n\t\t\tF cardinality [1..2]\n\t\t\t\"F@3\"\n");
    _ = try parseModel(a, tokens);
}

test "a type keyword where only a name can stand is a name" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const source =
        "features\n    Boolean\n        optional\n            Integer\n            Real {String 1, abstract}\n" ++
        "            String cardinality [1..1]\n            Integer Real\n" ++
        "constraints\n    Integer => String\n    sum(Boolean) > 0\n";
    const quoted = try lexer.quoteKeywordNames(alloc, source);
    try std.testing.expectEqualStrings(
        "features\n    \"Boolean\"\n        optional\n            \"Integer\"\n            \"Real\" {\"String\" 1, abstract}\n" ++
            "            \"String\" cardinality [1..1]\n            Integer \"Real\"\n" ++
            "constraints\n    \"Integer\" => \"String\"\n    sum(\"Boolean\") > 0\n",
        quoted,
    );
    // Quoting changes nothing the second time.
    try std.testing.expectEqualStrings(quoted, try lexer.quoteKeywordNames(alloc, quoted));
    // Other keywords are not touched.
    const other = "features\n    R\n        optional\n            mandatory\nconstraints\n    or => sum\n";
    try std.testing.expectEqualStrings(other, try lexer.quoteKeywordNames(alloc, other));
}
