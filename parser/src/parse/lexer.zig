const std = @import("std");
const Allocator = std.mem.Allocator;
const tok = @import("token");
const Token = tok.Token;
const Kind = tok.Kind;

pub const LexError = error{
    UnterminatedString,
    UnexpectedChar,
} || Allocator.Error;

threadlocal var diagnostic_buf: [512]u8 = undefined;
threadlocal var diagnostic_len: usize = 0;

/// The first problem found while reading the current source, in words, or
/// empty. `tokenize` clears it.
pub fn diagnostic() []const u8 {
    return diagnostic_buf[0..diagnostic_len];
}

pub fn setDiagnostic(comptime fmt: []const u8, args: anytype) void {
    if (diagnostic_len > 0) return;
    const text = std.fmt.bufPrint(&diagnostic_buf, fmt, args) catch diagnostic_buf[0..diagnostic_buf.len];
    diagnostic_len = text.len;
}

/// The line of the last syntax error on this thread: set by `tokenize` and
/// `parseModel` when they fail, 0 when no line is known.
pub threadlocal var error_line: u32 = 0;

/// The line of `err` if it is a syntax error with a known line.
pub fn errorLine(err: anyerror) ?u32 {
    const syntax = switch (err) {
        error.UnterminatedString, error.UnexpectedChar, error.UnexpectedToken, error.UnexpectedEnd => true,
        else => false,
    };
    return if (syntax and error_line > 0) error_line else null;
}

/// Formats as ` near line N` for a syntax error, else as nothing. Use as
/// `{f}` after the error name.
pub const Near = struct {
    err: anyerror,

    pub fn format(self: Near, w: *std.Io.Writer) std.Io.Writer.Error!void {
        if (errorLine(self.err)) |n| try w.print(" near line {d}", .{n});
    }
};

fn isDigit(c: u8) bool {
    return c >= '0' and c <= '9';
}

fn isAlphaAscii(c: u8) bool {
    return (c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z');
}

// Approximates the ID_STRICT continuation charset (ASCII letters/digits/_
// plus a handful of punctuation, plus the accented Latin-1 letters and
// section-sign the grammar allows). Any non-ASCII byte is accepted as a
// continuation byte too, a safe superset for real UVL model files (their
// identifiers are ASCII).
/// Whether `name` can be written without quotes in generated UVL: an ASCII
/// identifier that is not a keyword.
pub fn isPlainName(name: []const u8) bool {
    if (name.len == 0 or !std.ascii.isAlphabetic(name[0])) return false;
    for (name) |c| {
        if (!(std.ascii.isAlphanumeric(c) or c == '_')) return false;
    }
    for (tok.literal_table) |entry| {
        if (entry.alpha and std.mem.eql(u8, name, entry.text)) return false;
    }
    return true;
}

fn isIdContinue(c: u8) bool {
    return isAlphaAscii(c) or isDigit(c) or switch (c) {
        '_', '#', '%', '?', '\\', '\'', ';' => true,
        else => c >= 0x80,
    };
}

fn indentWidth(spaces: []const u8) u32 {
    var count: u32 = 0;
    for (spaces) |c| {
        if (c == '\t') {
            count += 8 - (count % 8);
        } else {
            count += 1;
        }
    }
    return count;
}

pub const Lexer = struct {
    src: []const u8,
    pos: usize = 0,
    line: u32 = 1,
    opened: i32 = 0,
    indents: std.ArrayList(u32) = .empty,
    tokens: std.ArrayList(Token) = .empty,
    alloc: Allocator,

    fn peek(l: *Lexer) ?u8 {
        if (l.pos >= l.src.len) return null;
        return l.src[l.pos];
    }

    fn peekAt(l: *Lexer, offset: usize) ?u8 {
        const p = l.pos + offset;
        if (p >= l.src.len) return null;
        return l.src[p];
    }

    fn emit(l: *Lexer, kind: Kind, text: []const u8) !void {
        try l.tokens.append(l.alloc, .{ .kind = kind, .text = text, .line = l.line });
    }

    fn isNumberStart(l: *Lexer) bool {
        const c0 = l.peek() orelse return false;
        if (isDigit(c0)) return true;
        if (c0 == '.') return isDigit(l.peekAt(1) orelse return false);
        if (c0 == '-') {
            const c1 = l.peekAt(1) orelse return false;
            if (isDigit(c1)) return true;
            if (c1 == '.') return isDigit(l.peekAt(2) orelse return false);
        }
        return false;
    }

    fn scanNumber(l: *Lexer) !void {
        const start = l.pos;
        if (l.peek() == @as(u8, '-')) l.pos += 1;
        var saw_digits = false;
        while (l.peek()) |c| {
            if (!isDigit(c)) break;
            l.pos += 1;
            saw_digits = true;
        }
        var is_float = false;
        if (l.peek() == @as(u8, '.')) {
            is_float = true;
            l.pos += 1;
            var frac_digits = false;
            while (l.peek()) |c| {
                if (!isDigit(c)) break;
                l.pos += 1;
                frac_digits = true;
            }
            if (!frac_digits) return LexError.UnexpectedChar;
        }
        if (!saw_digits and !is_float) return LexError.UnexpectedChar;
        try l.emit(if (is_float) .float else .integer, l.src[start..l.pos]);
    }

    fn scanQuoted(l: *Lexer) !void {
        const quote = l.peek().?;
        const start = l.pos;
        if (quote == '\'') {
            l.pos += 1;
            while (true) {
                const c = l.peek() orelse return LexError.UnterminatedString;
                if (c == '\r' or c == '\n') return LexError.UnterminatedString;
                l.pos += 1;
                if (c == '\'') break;
            }
            try l.emit(.string_lit, l.src[start..l.pos]);
            return;
        }
        // Double-quoted is a name (ID_NOT_STRICT), dots included; only the
        // empty `""` is a STRING.
        l.pos += 1;
        while (true) {
            const c = l.peek() orelse return LexError.UnterminatedString;
            if (c == '\r' or c == '\n') return LexError.UnterminatedString;
            l.pos += 1;
            if (c == '"') break;
        }
        try l.emit(if (l.pos - start > 2) .id_not_strict else .string_lit, l.src[start..l.pos]);
    }

    fn scanIdentifier(l: *Lexer) !void {
        const start = l.pos;
        l.pos += 1;
        while (l.peek()) |c| {
            if (!isIdContinue(c)) break;
            l.pos += 1;
        }
        try l.emit(.id_strict, l.src[start..l.pos]);
    }

    fn scanCardinality(l: *Lexer) !bool {
        // /\[[0-9]+(\.\.[0-9]+|\.\.\*)?\]/
        var p = l.pos + 1;
        const digit_start = p;
        while (p < l.src.len and isDigit(l.src[p])) p += 1;
        if (p == digit_start) return false;
        if (p + 1 < l.src.len and l.src[p] == '.' and l.src[p + 1] == '.') {
            var q = p + 2;
            if (q < l.src.len and l.src[q] == '*') {
                q += 1;
            } else {
                const d2 = q;
                while (q < l.src.len and isDigit(l.src[q])) q += 1;
                if (q == d2) return false;
            }
            p = q;
        }
        if (p >= l.src.len or l.src[p] != ']') return false;
        p += 1;
        try l.emit(.cardinality_lit, l.src[l.pos..p]);
        l.pos = p;
        return true;
    }

    fn tryLiteral(l: *Lexer) !bool {
        for (tok.literal_table) |entry| {
            if (l.pos + entry.text.len > l.src.len) continue;
            if (!std.mem.eql(u8, l.src[l.pos .. l.pos + entry.text.len], entry.text)) continue;
            if (entry.alpha) {
                const after = l.peekAt(entry.text.len);
                if (after) |a| {
                    if (isIdContinue(a)) continue; // longer identifier, not this keyword
                }
            }
            const start = l.pos;
            l.pos += entry.text.len;
            switch (entry.kind) {
                .lparen, .lbrack, .lbrace => l.opened += 1,
                .rparen, .rbrack, .rbrace => l.opened -= 1,
                else => {},
            }
            try l.emit(entry.kind, l.src[start..l.pos]);
            return true;
        }
        return false;
    }

    fn skipLineComment(l: *Lexer) void {
        while (l.peek()) |c| {
            if (c == '\r' or c == '\n') break;
            l.pos += 1;
        }
    }

    fn skipBlockComment(l: *Lexer) void {
        // Greedy: match through to the LAST "*/" in the remaining source,
        // matching uvl_lexer.g4's `OPEN_COMMENT .* CLOSE_COMMENT` (ANTLR4's
        // `.*` is greedy by default) and uvl_lark_lexer.py's matching
        // choice -- not the first "*/" encountered. Deliberately not
        // aware of quoted spans either: ANTLR's own generated lexer isn't,
        // since once it commits to the COMMENT rule it matches via that
        // rule's own `.*` against raw characters, never re-entering
        // STRING/ID_NOT_STRICT to recognize a quote boundary partway
        // through -- being smarter here would just be a different kind of
        // mismatch between backends.
        var last_close: ?usize = null;
        var i = l.pos + 2;
        while (i + 1 < l.src.len) : (i += 1) {
            if (l.src[i] == '*' and l.src[i + 1] == '/') last_close = i;
        }
        if (last_close) |lc| {
            for (l.src[l.pos..lc]) |c| {
                if (c == '\n') l.line += 1;
            }
            l.pos = lc + 2;
        } else {
            for (l.src[l.pos..]) |c| {
                if (c == '\n') l.line += 1;
            }
            l.pos = l.src.len; // unterminated: tolerate, consume to EOF
        }
    }

    fn handleNewline(l: *Lexer) !void {
        // Consume the newline sequence itself.
        const c = l.peek().?;
        l.pos += 1;
        if (c == '\r' and l.peek() == @as(u8, '\n')) l.pos += 1;
        l.line += 1;

        if (l.opened > 0) return; // inside brackets: insignificant

        var p = l.pos;
        while (p < l.src.len and (l.src[p] == ' ' or l.src[p] == '\t')) p += 1;
        const spaces = l.src[l.pos..p];

        const blank = p >= l.src.len or l.src[p] == '\r' or l.src[p] == '\n';
        const comment = p + 1 < l.src.len and l.src[p] == '/' and (l.src[p + 1] == '/' or l.src[p + 1] == '*');
        if (blank or comment) {
            l.pos = p; // consume leading whitespace, leave the rest for the next pass
            return;
        }

        l.pos = p; // consume the indentation whitespace
        // Leading blank lines before the very first real token don't
        // separate anything -- grammar's `NEWLINE?` markers are for
        // between sections, not for whatever blank padding precedes the
        // first one, so only emit a NEWLINE once real content exists.
        if (l.tokens.items.len > 0) try l.emit(.newline, "\n");

        const indent = indentWidth(spaces);
        const previous: u32 = if (l.indents.items.len == 0) 0 else l.indents.items[l.indents.items.len - 1];

        if (indent == previous) {
            // nothing to do
        } else if (indent > previous) {
            try l.indents.append(l.alloc, indent);
            try l.emit(.indent, spaces);
        } else {
            while (l.indents.items.len > 0 and l.indents.items[l.indents.items.len - 1] > indent) {
                try l.emit(.dedent, "");
                _ = l.indents.pop();
            }
        }
    }

    fn finish(l: *Lexer) !void {
        if (l.indents.items.len != 0) {
            try l.emit(.newline, "\n");
            while (l.indents.items.len > 0) {
                try l.emit(.dedent, "");
                _ = l.indents.pop();
            }
        }
        try l.emit(.eof, "");
    }
};

fn isType(k: Kind) bool {
    return switch (k) {
        .string_key, .boolean_key, .integer_key, .real_key => true,
        else => false,
    };
}

fn isNameLike(t: Token) bool {
    return t.kind == .id_strict or t.kind == .id_not_strict or isType(t.kind);
}

/// The indices of the type keywords that stand where only a name can, so that
/// they are names: `Integer` with no name after it, `A => String`. Every other
/// keyword has to be quoted to be a name. Features are on the odd indentation
/// levels of the `features` section, groups on the even ones.
fn keywordNames(alloc: Allocator, tokens: []const Token) error{OutOfMemory}![]const usize {
    const Section = enum { none, include, imports, features, constraints };
    var spots: std.ArrayList(usize) = .empty;
    var brackets: std.ArrayList(Kind) = .empty;
    var section: Section = .none;
    var depth: usize = 0;
    // The bracket depth of the `constraint`/`constraints` attribute being read.
    var attribute_constraint: ?usize = null;
    // A feature line whose name has not been read yet.
    var want_feature = false;

    for (tokens, 0..) |t, i| {
        const first = i == 0 or switch (tokens[i - 1].kind) {
            .newline, .indent, .dedent => true,
            else => false,
        };
        const next = if (i + 1 < tokens.len) tokens[i + 1] else t;
        switch (t.kind) {
            .indent => depth += 1,
            .dedent => depth -|= 1,
            .newline, .eof => {},
            else => {
                if (first and brackets.items.len == 0 and depth == 0) {
                    // A section header. No name can stand at the margin.
                    section = switch (t.kind) {
                        .include_key => .include,
                        .imports_key => .imports,
                        .features_key => .features,
                        .constraints_key => .constraints,
                        else => .none,
                    };
                    continue;
                }
                if (first and brackets.items.len == 0) want_feature = section == .features and depth % 2 == 1;

                if (attribute_constraint) |at| {
                    if (brackets.items.len == at and (t.kind == .comma or t.kind == .rbrace)) attribute_constraint = null;
                }
                switch (t.kind) {
                    .lbrace, .lbrack, .lparen => {
                        try brackets.append(alloc, t.kind);
                        continue;
                    },
                    .rbrace, .rbrack, .rparen => {
                        _ = brackets.pop();
                        continue;
                    },
                    else => {},
                }

                const word = isType(t.kind);
                const in_attributes = brackets.items.len > 0 and brackets.items[0] == .lbrace;
                if (attribute_constraint != null or section == .constraints) {
                    if (word) try spots.append(alloc, i);
                } else if (in_attributes) {
                    const before = tokens[i - 1].kind;
                    const is_key = brackets.items[brackets.items.len - 1] == .lbrace and (before == .lbrace or before == .comma);
                    if (is_key and (t.kind == .constraint_key or t.kind == .constraints_key)) {
                        attribute_constraint = brackets.items.len;
                    } else if (is_key and word) {
                        try spots.append(alloc, i);
                    }
                } else if (section == .features) {
                    if (!want_feature) continue;
                    // `Integer x` is a type and a name. `Integer` alone, or
                    // followed by attributes or a cardinality, is a name.
                    if (word and isNameLike(next)) continue;
                    if (word) try spots.append(alloc, i);
                    want_feature = next.kind == .dot or t.kind == .dot;
                } else if (section == .imports or section == .none) {
                    if (word) try spots.append(alloc, i);
                }
            },
        }
    }
    return spots.items;
}

/// The tokens of `src`. A type keyword standing where only a name can is read as if
/// it were quoted, see `quoteKeywordNames`.
pub fn tokenize(alloc: Allocator, src: []const u8) LexError![]Token {
    const tokens = try scan(alloc, src);
    const quoted = try quoteTokens(alloc, src, tokens) orelse return tokens;
    return scan(alloc, quoted);
}

/// `src` with every type keyword that can only be a name put in quotes. Line
/// numbers stay as they are.
pub fn quoteKeywordNames(alloc: Allocator, src: []const u8) LexError![]const u8 {
    return try quoteTokens(alloc, src, try scan(alloc, src)) orelse src;
}

fn quoteTokens(alloc: Allocator, src: []const u8, tokens: []const Token) error{OutOfMemory}!?[]const u8 {
    const spots = try keywordNames(alloc, tokens);
    if (spots.len == 0) return null;
    var out = try std.ArrayList(u8).initCapacity(alloc, src.len + 2 * spots.len);
    var done: usize = 0;
    for (spots) |i| {
        const word = tokens[i].text;
        const start = @intFromPtr(word.ptr) - @intFromPtr(src.ptr);
        out.appendSliceAssumeCapacity(src[done..start]);
        out.appendAssumeCapacity('"');
        out.appendSliceAssumeCapacity(word);
        out.appendAssumeCapacity('"');
        done = start + word.len;
    }
    out.appendSliceAssumeCapacity(src[done..]);
    return out.items;
}

fn scan(alloc: Allocator, src: []const u8) LexError![]Token {
    var l = Lexer{ .src = src, .alloc = alloc };
    error_line = 0;
    diagnostic_len = 0;
    errdefer error_line = l.line;

    while (l.pos < l.src.len) {
        const c = l.src[l.pos];

        if (c == '\r' or c == '\n') {
            try l.handleNewline();
            continue;
        }
        if (c == ' ' or c == '\t') {
            l.pos += 1;
            continue;
        }
        if (c == '/' and l.peekAt(1) == @as(u8, '/')) {
            l.skipLineComment();
            continue;
        }
        if (c == '/' and l.peekAt(1) == @as(u8, '*')) {
            l.skipBlockComment();
            continue;
        }
        if (l.isNumberStart()) {
            try l.scanNumber();
            continue;
        }
        if (c == '[') {
            if (try l.scanCardinality()) continue;
        }
        if (try l.tryLiteral()) continue;
        if (c == '"' or c == '\'') {
            try l.scanQuoted();
            continue;
        }
        if (isAlphaAscii(c) or c == '_' or c >= 0x80) {
            try l.scanIdentifier();
            continue;
        }
        return LexError.UnexpectedChar;
    }

    try l.finish();
    return l.tokens.toOwnedSlice(l.alloc);
}

test "basic tokenize" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const src = "namespace Test\n\nfeatures\n\tRoot\n\t\toptional\n\t\t\tA\n\nconstraints\n\tA => Root\n";
    const toks = try tokenize(alloc, src);
    var kinds = std.ArrayList(Kind).empty;
    for (toks) |t| try kinds.append(alloc, t.kind);
    // Just sanity check a few key structural markers appear correctly.
    try std.testing.expect(std.mem.indexOfScalar(Kind, kinds.items, .indent) != null);
    try std.testing.expect(std.mem.indexOfScalar(Kind, kinds.items, .dedent) != null);
    try std.testing.expectEqual(Kind.eof, kinds.items[kinds.items.len - 1]);
}

test "blank line preserves indent stack" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const src = "A\n\tB\n\t\tC\n\t\tD\n\n\t\tE\n";
    const toks = try tokenize(alloc, src);
    var d_idx: ?usize = null;
    var e_idx: ?usize = null;
    for (toks, 0..) |t, i| {
        if (std.mem.eql(u8, t.text, "D")) d_idx = i;
        if (std.mem.eql(u8, t.text, "E")) e_idx = i;
    }
    const between = toks[d_idx.? + 1 .. e_idx.?];
    for (between) |t| {
        try std.testing.expect(t.kind != .indent and t.kind != .dedent);
    }
}

test "cardinality literal" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const src = "[2..3]";
    const toks = try tokenize(alloc, src);
    try std.testing.expectEqual(Kind.cardinality_lit, toks[0].kind);
    try std.testing.expectEqualStrings("[2..3]", toks[0].text);
}
