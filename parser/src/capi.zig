//! C ABI of the shared library, used from Python through ctypes and from JS.
//! A thin layer that decodes the arguments, calls the modules the native
//! tools use and encodes the result. It holds no logic of its own.
//!
//! Each call runs in a scratch arena that is freed before returning. Only the
//! output buffer survives. It is allocated with `gpa` and released with
//! `uvl_free_buffer`.

const std = @import("std");
const diag = @import("diag");
const model_json = @import("model_json");
const builtin = @import("builtin");
const Allocator = std.mem.Allocator;
const lexer = @import("lexer");
const parser = @import("parser");
const builder_mod = @import("builder");
const cnf = @import("cnf");
const constraint = @import("constraint");
const subsumption = @import("subsumption");
const recovery = @import("recovery");
const smt_reader = @import("smt_reader");
const featuremodel = @import("featuremodel");
const legacy_writer = @import("legacy_writer");
const pipeline = @import("pipeline");
const smt = @import("smt_writer");
const conversion = @import("conversion");

// wasm32-emscripten (the Pyodide build) has no working `std.Io.Threaded` and
// no SmpAllocator, so both are replaced there.
pub const std_options_debug_io: std.Io = if (builtin.target.cpu.arch.isWasm())
    std.Io.failing
else
    std.Options.debug_threaded_io.?.io();

// On Pyodide the library is a side module and must allocate through the
// host's malloc and free. `page_allocator` grows the shared memory with a raw
// `memory.grow`, which detaches the typed-array views of Emscripten and
// crashes the runtime. The standalone JS build has no libc and uses Zig's
// `wasm_allocator`.
const gpa = if (builtin.target.os.tag == .freestanding and builtin.target.cpu.arch.isWasm())
    std.heap.wasm_allocator
else if (builtin.target.cpu.arch.isWasm())
    std.heap.c_allocator
else
    std.heap.smp_allocator;

var last_error_buf: [1024]u8 = undefined;
var last_error_len: usize = 0;

fn setError(comptime fmt: []const u8, args: anytype) void {
    const msg = std.fmt.bufPrint(&last_error_buf, fmt, args) catch blk: {
        const truncated = "error message too long";
        @memcpy(last_error_buf[0..truncated.len], truncated);
        break :blk last_error_buf[0..truncated.len];
    };
    last_error_len = msg.len;
}

export fn uvl_last_error() callconv(.c) [*:0]const u8 {
    last_error_buf[last_error_len] = 0;
    return last_error_buf[0..last_error_len :0];
}

/// Allocates `len` bytes for the caller (the JS wrapper stages its input in
/// wasm memory) to be released with `uvl_free_buffer`. Null if out of memory or
/// `len == 0`.
export fn uvl_alloc(len: usize) callconv(.c) ?[*]u8 {
    if (len == 0) return null;
    const slice = gpa.alloc(u8, len) catch return null;
    return slice.ptr;
}

export fn uvl_free_buffer(ptr: [*]const u8, len: usize) callconv(.c) void {
    if (len == 0) return;
    const slice: []u8 = @constCast(ptr[0..len]);
    gpa.free(slice);
}

const StatusCode = enum(i32) {
    ok = 0,
    lex_error = 1,
    parse_error = 2,
    unknown_feature = 3,
    out_of_memory = 5,
    invalid_input = 6,
    not_boolean = 7,
};

/// Sets the message for a failed CNF conversion, naming the construct.
/// The exported function a message comes from, for the native callers. JS
/// callers never see these names.
fn from(comptime name: []const u8) []const u8 {
    return if (diag.collects) "" else name ++ ": ";
}

/// What `err` means, in words: its name natively, a phrase in the JS build.
/// `what` names the format of the input.
const Problem = struct {
    err: anyerror,
    what: []const u8 = "UVL",

    pub fn format(self: Problem, w: *std.Io.Writer) std.Io.Writer.Error!void {
        if (!diag.collects) return w.print("{t}", .{self.err});
        switch (self.err) {
            error.InvalidInput => try w.print("the input is not valid {s}", .{self.what}),
            error.NoHeader => try w.writeAll("the input has no `p cnf` header"),
            error.NoFeatures => try w.writeAll("the input declares no features"),
            error.NoRoot => try w.writeAll("the input has no root feature"),
            // `UnexpectedToken` -> `unexpected token`
            else => for (@errorName(self.err), 0..) |c, i| {
                if (std.ascii.isUpper(c) and i > 0) try w.writeByte(' ');
                try w.writeByte(std.ascii.toLower(c));
            },
        }
    }
};

/// ` near line N` for a syntax error in the caller's own text.
fn nearLine(err: anyerror) lexer.Near {
    return .{ .err = if (diag.inputLines()) err else error.Unknown };
}

/// An error with the words for it: natively `name: Error: detail`, in the JS
/// build the detail alone.
fn setDetailedError(comptime name: []const u8, err: anyerror, what: []const u8, detail: []const u8) void {
    if (!diag.collects) return setError(name ++ ": {t}: {s}", .{ err, detail });
    if (detail.len > 0) return setError("{s}", .{detail});
    setError("{f}", .{Problem{ .err = err, .what = what }});
}

fn setConversionError(comptime name: []const u8, err: anyerror) void {
    switch (err) {
        error.NeedsRisky => setError("{s}converting {s} can blow up; set risky to do it anyway", .{ from(name), conversion.diagnostic() }),
        error.EnumerationTooLarge => setError("{s}{s}", .{ from(name), conversion.diagnostic() }),
        else => if (parser.expand.describe(err)) |text| setError("{s}{s}", .{ from(name), text }) else setSyntaxError(name, err),
    }
}

/// A parse error with the problem `parseModel` found, or the line of a syntax error.
fn setSyntaxError(comptime name: []const u8, err: anyerror) void {
    if (lexer.errorLine(err)) |n| diag.locate(.{ .line = n });
    const detail = parser.diagnostic();
    if (detail.len > 0) return setDetailedError(name, err, "UVL", detail);
    setError("{s}{f}{f}", .{ from(name), Problem{ .err = err }, nearLine(err) });
}

fn statusForError(err: anyerror) StatusCode {
    return switch (err) {
        error.UnterminatedString, error.UnexpectedChar => .lex_error,
        error.UnexpectedToken, error.UnexpectedEnd => .parse_error,
        error.UnknownFeature => .unknown_feature,
        error.NeedsRisky, error.EnumerationTooLarge, error.TooManyFeatureInstances, error.UnboundedFeatureCardinality, error.InstanceNameCollision, error.UnknownReference, error.NotBoolean, error.NoRoot, error.InvalidInput, error.DuplicateFeature, error.NoFeatures, error.UnsupportedStructure, error.NoHeader => .invalid_input,
        else => .out_of_memory,
    };
}

/// See `pipeline.NonBooleanCounts`.
pub const NonBooleanCounts = pipeline.NonBooleanCounts;

fn sourceToCnfImpl(
    alloc: Allocator,
    source: []const u8,
    do_simplify: bool,
    no_ssr: bool,
    flags: u8,
    out_ptr: *[*]const u8,
    out_len: *usize,
    out_non_boolean: *NonBooleanCounts,
) !void {
    const do_conversion = flags & 1 != 0;
    const risky = flags & 2 != 0;
    const tokens = try lexer.tokenize(alloc, source);
    const parsed = try parser.parseModel(alloc, tokens);
    const result = try parser.expand.run(alloc, &parsed, do_conversion and risky);

    const built = try pipeline.buildClauses(alloc, &result, do_conversion, risky);
    var ids = built.ids;
    const clauses = built.clauses;

    pipeline.printNonBooleanWarnings(&result.builder, built.counts, do_conversion);

    const cclauses: []const []const i32 = @ptrCast(clauses.items);
    var out_clauses: []const []const i32 = cclauses;
    if (do_simplify) {
        const simplified = try subsumption.simplify(alloc, cclauses, !no_ssr);
        if (simplified.removed_by_subsumption > 0) pipeline.dbgPrint("Info: Removed {d} clause(s) via subsumption\n", .{simplified.removed_by_subsumption});
        if (simplified.literals_removed_by_ssr > 0) pipeline.dbgPrint("Info: Removed {d} literal(s) via self-subsuming resolution\n", .{simplified.literals_removed_by_ssr});
        if (simplified.tautologies_removed > 0) pipeline.dbgPrint("Info: Removed {d} tautological clause(s)\n", .{simplified.tautologies_removed});
        if (simplified.unsat) diag.warn(.unsatisfiable, .{}, "Warning: ", "formula is UNSAT (constraints are contradictory)", .{});
        out_clauses = simplified.clauses;
    }

    out_non_boolean.* = pipeline.mergeNonBooleanCounts(&result.builder, built.counts);

    var aw = std.Io.Writer.Allocating.init(gpa);
    defer aw.deinit();
    try cnf.writeDimacs(alloc, &aw.writer, &ids, out_clauses);
    const owned = try aw.toOwnedSlice();
    out_ptr.* = owned.ptr;
    out_len.* = owned.len;
}

/// `do_simplify` is `uvl2cnf --simplify` (see
/// README.md#cnf-clause-set-simplification) and `no_ssr` is `--no-ssr`.
/// `do_conversion` is `--conversion` (see conversion.zig). Both are off by
/// default, as in the CLI.
export fn uvl_source_to_cnf(
    src_ptr: [*]const u8,
    src_len: usize,
    do_simplify: u8,
    no_ssr: u8,
    do_conversion: u8,
    out_ptr: *[*]const u8,
    out_len: *usize,
    out_non_boolean: *NonBooleanCounts,
) callconv(.c) i32 {
    var arena_state = std.heap.ArenaAllocator.init(gpa);
    defer arena_state.deinit();
    sourceToCnfImpl(arena_state.allocator(), src_ptr[0..src_len], do_simplify != 0, no_ssr != 0, do_conversion, out_ptr, out_len, out_non_boolean) catch |err| {
        setConversionError("uvl_source_to_cnf", err);
        return @backingInt(statusForError(err));
    };
    return @backingInt(StatusCode.ok);
}

/// Whether a strict caller should refuse the model (see
/// `NonBooleanCounts.isThreatening`). Lark and ANTLR callers merge their own
/// counts in Python first.
export fn uvl_is_non_boolean_threatening(counts: *const NonBooleanCounts, do_conversion: u8) callconv(.c) u8 {
    return @intFromBool(counts.isThreatening(do_conversion != 0));
}

/// Sets the limits (0: the default) for the conversions that follow on this
/// thread; they only matter for the risky ones.
export fn uvl_set_limits(max_clauses: u32, max_instances: u32) callconv(.c) void {
    builder_mod.setLimits(max_clauses, max_instances);
}

/// Forgets the warnings of earlier calls (standalone JS build, see diag.zig).
export fn uvl_clear_warnings() callconv(.c) void {
    diag.clear();
}

/// The warnings since `uvl_clear_warnings` as a JSON array of
/// `{code, message}`, to be released with `uvl_free_buffer`. Empty except in
/// the standalone JS build; the others print them on stderr.
export fn uvl_warnings(out_ptr: *[*]const u8, out_len: *usize) callconv(.c) i32 {
    var aw = std.Io.Writer.Allocating.init(gpa);
    defer aw.deinit();
    diag.writeJson(&aw.writer) catch return @backingInt(StatusCode.out_of_memory);
    const owned = aw.toOwnedSlice() catch return @backingInt(StatusCode.out_of_memory);
    out_ptr.* = owned.ptr;
    out_len.* = owned.len;
    return @backingInt(StatusCode.ok);
}

/// Where the last error is, as JSON, see diag.zig (standalone JS build).
export fn uvl_error_location(out_ptr: *[*]const u8, out_len: *usize) callconv(.c) i32 {
    var aw = std.Io.Writer.Allocating.init(gpa);
    defer aw.deinit();
    diag.writeErrorJson(&aw.writer) catch return @backingInt(StatusCode.out_of_memory);
    const owned = aw.toOwnedSlice() catch return @backingInt(StatusCode.out_of_memory);
    out_ptr.* = owned.ptr;
    out_len.* = owned.len;
    return @backingInt(StatusCode.ok);
}

/// Leaves line numbers out of the warnings and errors until the next
/// `uvl_clear_warnings`: for reading text the library generated itself.
export fn uvl_input_lines_off() callconv(.c) void {
    diag.inputLinesOff();
}

/// Switches the warnings about the model (vector attributes, imports, ...) on
/// or off on this thread. They are on by default.
export fn uvl_set_parse_warnings(on: u8) callconv(.c) void {
    parser.parse_warnings = on != 0;
}

fn sourceToSmtImpl(alloc: Allocator, source: []const u8, risky: bool, out_ptr: *[*]const u8, out_len: *usize) !void {
    const tokens = try lexer.tokenize(alloc, source);
    const parsed = try parser.parseModel(alloc, tokens);
    const result = try parser.expand.run(alloc, &parsed, risky);
    if (!risky and result.builder.cardinality_feature_count > 0) {
        return conversion.refuse(error.NeedsRisky, "{d} feature cardinality annotation(s) above 1", .{result.builder.cardinality_feature_count});
    }

    var aw = std.Io.Writer.Allocating.init(gpa);
    defer aw.deinit();
    try smt.writeSmt(alloc, &aw.writer, &result);
    const owned = try aw.toOwnedSlice();
    out_ptr.* = owned.ptr;
    out_len.* = owned.len;
}

/// UVL source to SMT-LIB 2 text (`uvl2smt`, `UVL.to_smt()`). Not limited to
/// the Boolean language level, see smt/writer.zig.
export fn uvl_source_to_smt(
    src_ptr: [*]const u8,
    src_len: usize,
    risky: u8,
    out_ptr: *[*]const u8,
    out_len: *usize,
) callconv(.c) i32 {
    var arena_state = std.heap.ArenaAllocator.init(gpa);
    defer arena_state.deinit();
    sourceToSmtImpl(arena_state.allocator(), src_ptr[0..src_len], risky != 0, out_ptr, out_len) catch |err| {
        setConversionError("uvl_source_to_smt", err);
        return @backingInt(statusForError(err));
    };
    return @backingInt(StatusCode.ok);
}

fn sourceToJsonImpl(alloc: Allocator, source: []const u8, out_ptr: *[*]const u8, out_len: *usize) !void {
    const tokens = try lexer.tokenize(alloc, source);
    const parsed = try parser.parseModel(alloc, tokens);
    var aw = std.Io.Writer.Allocating.init(gpa);
    defer aw.deinit();
    try model_json.write(alloc, &parsed, &aw.writer);
    const owned = try aw.toOwnedSlice();
    out_ptr.* = owned.ptr;
    out_len.* = owned.len;
}

/// UVL source to the whole model as JSON, see model_json.zig. Nothing is
/// dropped, so the warnings about what conversions drop are off.
export fn uvl_source_to_json(
    src_ptr: [*]const u8,
    src_len: usize,
    out_ptr: *[*]const u8,
    out_len: *usize,
) callconv(.c) i32 {
    var arena_state = std.heap.ArenaAllocator.init(gpa);
    defer arena_state.deinit();
    parser.keeps_whole_model = true;
    defer parser.keeps_whole_model = false;
    sourceToJsonImpl(arena_state.allocator(), src_ptr[0..src_len], out_ptr, out_len) catch |err| {
        setSyntaxError("uvl_source_to_json", err);
        return @backingInt(statusForError(err));
    };
    return @backingInt(StatusCode.ok);
}

/// The first construct above the Boolean level, written to the last error:
/// what `uvl2cnf --loud` refuses (`NonBooleanCounts.isThreatening`), features
/// of type `Integer`, `Real` or `String`, whose values are part of a
/// configuration, and imports, as the imported models are not loaded. Value
/// attributes do not count: they constrain nothing by themselves.
fn isBooleanImpl(alloc: Allocator, source: []const u8) !bool {
    const tokens = try lexer.tokenize(alloc, source);
    const parsed = try parser.parseModel(alloc, tokens);
    if (parsed.imports.len > 0) {
        setError("not at the Boolean level: the model imports '{s}', and imported models are not loaded", .{parsed.imports[0].name});
        return false;
    }
    for (parsed.builder.ordered_features.items) |name| {
        const type_name = parsed.builder.hierarchy.get(name).?.feature_type orelse continue;
        if (std.mem.eql(u8, type_name, "Boolean")) continue;
        diag.locate(.{ .feature = name });
        setError("not at the Boolean level: feature '{s}' has the type {s}", .{ std.mem.trim(u8, name, "\""), type_name });
        return false;
    }
    const result = try parser.expand.run(alloc, &parsed, false);
    const b = &result.builder;
    if (b.cardinality_groups.items.len > 0) {
        const parent = b.cardinality_groups.items[0].parent;
        diag.locate(.{ .feature = parent });
        setError("not at the Boolean level: the group below '{s}' has a cardinality", .{parent});
    } else if (b.cardinality_feature_count > 0) {
        for (parsed.builder.ordered_features.items) |name| {
            const range = parsed.builder.hierarchy.get(name).?.cardinality orelse continue;
            if ((range.max orelse 2) <= 1) continue;
            diag.locate(.{ .feature = name });
            break;
        }
        setError("not at the Boolean level: {d} feature(s) have a cardinality above 1", .{b.cardinality_feature_count});
    } else if (b.constraint_attribute_count > 0) {
        if (b.feature_local_constraints.items.len > 0) {
            const local = b.feature_local_constraints.items[0];
            diag.locate(.{ .feature = local.feature, .line = local.text_line });
        }
        setError("not at the Boolean level: {d} `constraint`/`constraints` attribute(s)", .{b.constraint_attribute_count});
    } else for (result.constraints) |c| {
        if (c.node != null or !(c.saw_dot or c.saw_comparison)) continue;
        diag.locate(.{ .line = c.text_line });
        setError("not at the Boolean level: line {d}: '{s}'", .{ c.text_line, std.mem.trim(u8, c.text, " \t\r\n") });
        break;
    } else return true;
    return false;
}

/// Succeeds, with an empty result, if the UVL source is at the Boolean level.
export fn uvl_check_boolean(
    src_ptr: [*]const u8,
    src_len: usize,
    out_ptr: *[*]const u8,
    out_len: *usize,
) callconv(.c) i32 {
    var arena_state = std.heap.ArenaAllocator.init(gpa);
    defer arena_state.deinit();
    parser.keeps_whole_model = true;
    defer parser.keeps_whole_model = false;
    const boolean = isBooleanImpl(arena_state.allocator(), src_ptr[0..src_len]) catch |err| {
        setSyntaxError("uvl_check_boolean", err);
        return @backingInt(statusForError(err));
    };
    if (!boolean) return @backingInt(StatusCode.not_boolean);
    out_ptr.* = "";
    out_len.* = 0;
    return @backingInt(StatusCode.ok);
}

fn jsonToUvlImpl(alloc: Allocator, json: []const u8, out_ptr: *[*]const u8, out_len: *usize) !void {
    var aw = std.Io.Writer.Allocating.init(gpa);
    defer aw.deinit();
    try model_json.toUvl(alloc, json, &aw.writer);
    // Never hand out text that is not UVL: this also checks the references.
    const tokens = try lexer.tokenize(alloc, aw.written());
    _ = try parser.parseModel(alloc, tokens);
    const owned = try aw.toOwnedSlice();
    out_ptr.* = owned.ptr;
    out_len.* = owned.len;
}

/// The source with every keyword that can only be a name in quotes (see
/// lexer.zig), for the Lark and ANTLR backends.
export fn uvl_quote_keywords(
    src_ptr: [*]const u8,
    src_len: usize,
    out_ptr: *[*]const u8,
    out_len: *usize,
) callconv(.c) i32 {
    var arena_state = std.heap.ArenaAllocator.init(gpa);
    defer arena_state.deinit();
    const quoted = lexer.quoteKeywordNames(arena_state.allocator(), src_ptr[0..src_len]) catch |err| {
        setSyntaxError("uvl_quote_keywords", err);
        return @backingInt(statusForError(err));
    };
    const owned = gpa.dupe(u8, quoted) catch return @backingInt(StatusCode.out_of_memory);
    out_ptr.* = owned.ptr;
    out_len.* = owned.len;
    return @backingInt(StatusCode.ok);
}

/// The JSON of `uvl_source_to_json`, edited or not, back to UVL source.
export fn uvl_json_to_uvl(
    src_ptr: [*]const u8,
    src_len: usize,
    out_ptr: *[*]const u8,
    out_len: *usize,
) callconv(.c) i32 {
    var arena_state = std.heap.ArenaAllocator.init(gpa);
    defer arena_state.deinit();
    parser.keeps_whole_model = true;
    defer parser.keeps_whole_model = false;
    jsonToUvlImpl(arena_state.allocator(), src_ptr[0..src_len], out_ptr, out_len) catch |err| {
        if (model_json.lastDiagnostic().len > 0) {
            setError("{s}{s}", .{ from("uvl_json_to_uvl"), model_json.lastDiagnostic() });
            return @backingInt(StatusCode.invalid_input);
        }
        setSyntaxError("uvl_json_to_uvl", err);
        return @backingInt(statusForError(err));
    };
    return @backingInt(StatusCode.ok);
}

const no_index: u32 = 0xFFFFFFFF;

fn writeU32(w: *std.Io.Writer, value: u32) !void {
    var buf: [4]u8 = undefined;
    std.mem.writeInt(u32, &buf, value, .little);
    try w.writeAll(&buf);
}

fn writeBytes(w: *std.Io.Writer, bytes: []const u8) !void {
    try writeU32(w, @intCast(bytes.len));
    try w.writeAll(bytes);
}

/// Parses UVL source and returns what the Python properties need: the
/// features in document order with their types, the hierarchy with all group
/// kinds, the attributes and the constraint texts. It does not produce CNF,
/// `uvl_source_to_cnf` does that.
fn parseSourceFullImpl(alloc: Allocator, source: []const u8, out_ptr: *[*]const u8, out_len: *usize) !void {
    const tokens = try lexer.tokenize(alloc, source);
    const result = try parser.parseModel(alloc, tokens);
    const b = &result.builder;

    var index = std.StringHashMap(u32).init(alloc);
    for (b.ordered_features.items, 0..) |name, i| try index.put(name, @intCast(i));

    var aw = std.Io.Writer.Allocating.init(gpa);
    defer aw.deinit();
    const w = &aw.writer;

    try writeU32(w, @intCast(b.ordered_features.items.len));
    for (b.ordered_features.items) |name| {
        try writeBytes(w, name);
        const info = b.hierarchy.get(name).?;
        try writeBytes(w, info.feature_type orelse "");
    }
    try writeU32(w, if (b.root) |r| index.get(r).? else no_index);

    var edges = std.ArrayList([3]u32).empty;
    var groups = std.ArrayList(struct { parent: u32, kind: u8, members: []const u32 }).empty;
    for (b.ordered_features.items) |name| {
        const info = b.hierarchy.get(name).?;
        const parent_idx = index.get(name).?;
        for (info.children.items) |edge| {
            try edges.append(alloc, .{ parent_idx, index.get(edge.name).?, if (edge.kind == .mandatory) 1 else 0 });
        }
        for (info.groups.items) |g| {
            const member_idx = try alloc.alloc(u32, g.members.items.len);
            for (g.members.items, 0..) |m, i| member_idx[i] = index.get(m).?;
            try groups.append(alloc, .{ .parent = parent_idx, .kind = @backingInt(g.kind), .members = member_idx });
        }
    }

    try writeU32(w, @intCast(edges.items.len));
    for (edges.items) |e| {
        try writeU32(w, e[0]);
        try writeU32(w, e[1]);
        try w.writeByte(@intCast(e[2]));
    }

    try writeU32(w, @intCast(groups.items.len));
    for (groups.items) |g| {
        try writeU32(w, g.parent);
        try w.writeByte(g.kind);
        try writeU32(w, @intCast(g.members.len));
        for (g.members) |m| try writeU32(w, m);
    }

    var n_attrs: u32 = 0;
    for (b.ordered_features.items) |name| n_attrs += @intCast(b.hierarchy.get(name).?.attributes.items.len);
    try writeU32(w, n_attrs);
    for (b.ordered_features.items) |name| {
        const feature_idx = index.get(name).?;
        for (b.hierarchy.get(name).?.attributes.items) |attr| {
            try writeU32(w, feature_idx);
            try writeBytes(w, attr.key);
            try writeBytes(w, attr.value);
        }
    }

    // is_boolean is 1 when the constraint is Boolean-encodable, so that
    // Python need not guess from the text.
    try writeU32(w, @intCast(result.constraints.len));
    for (result.constraints) |c| {
        try writeBytes(w, c.text);
        try w.writeByte(if (c.node != null) 1 else 0);
    }

    const owned = try aw.toOwnedSlice();
    out_ptr.* = owned.ptr;
    out_len.* = owned.len;
}

export fn uvl_parse_source_full(
    src_ptr: [*]const u8,
    src_len: usize,
    out_ptr: *[*]const u8,
    out_len: *usize,
) callconv(.c) i32 {
    var arena_state = std.heap.ArenaAllocator.init(gpa);
    defer arena_state.deinit();
    parseSourceFullImpl(arena_state.allocator(), src_ptr[0..src_len], out_ptr, out_len) catch |err| {
        setSyntaxError("uvl_parse_source_full", err);
        return @backingInt(statusForError(err));
    };
    return @backingInt(StatusCode.ok);
}

pub const CEdge = extern struct {
    parent_idx: usize,
    child_idx: usize,
    mandatory: u8, // 0 = optional, 1 = mandatory
};

pub const CGroup = extern struct {
    parent_idx: usize,
    kind: u8, // 0 = or, 1 = xor
    member_start: usize,
    member_count: usize,
};

pub const no_max: u32 = std.math.maxInt(u32); // sentinel for `[min..*]`

pub const CCardinalityGroup = extern struct {
    parent_idx: usize,
    min: u32,
    max: u32, // no_max means "no upper bound"
    member_start: usize,
    member_count: usize,
};

const no_root = std.math.maxInt(usize);

fn hierarchyToCnfImpl(
    alloc: Allocator,
    features_c: []const [*:0]const u8,
    root_index: usize,
    edges: []const CEdge,
    groups: []const CGroup,
    group_members: []const usize,
    cardinality_groups: []const CCardinalityGroup,
    cardinality_group_members: []const usize,
    constraints: []const [*:0]const u8,
    do_simplify: bool,
    no_ssr: bool,
    flags: u8,
    out_ptr: *[*]const u8,
    out_len: *usize,
    out_non_boolean: *NonBooleanCounts,
) !void {
    const do_conversion = flags & 1 != 0;
    if (do_conversion and flags & 2 == 0 and cardinality_groups.len > 0) {
        return conversion.refuse(error.NeedsRisky, "{d} group cardinalities", .{cardinality_groups.len});
    }
    const names = try alloc.alloc([]const u8, features_c.len);
    for (features_c, 0..) |c_str, i| names[i] = std.mem.span(c_str);

    var features = std.StringHashMap(void).init(alloc);
    var hierarchy = std.StringHashMap(builder_mod.HInfo).init(alloc);
    for (names) |name| {
        try features.put(name, {});
        try hierarchy.put(name, builder_mod.HInfo{});
    }

    for (edges) |edge| {
        if (edge.parent_idx >= names.len or edge.child_idx >= names.len) return error.InvalidInput;
        const info = hierarchy.getPtr(names[edge.parent_idx]).?;
        try info.children.append(alloc, .{
            .name = names[edge.child_idx],
            .kind = if (edge.mandatory != 0) .mandatory else .optional,
        });
    }

    for (groups) |group| {
        if (group.parent_idx >= names.len) return error.InvalidInput;
        if (group.member_start + group.member_count > group_members.len) return error.InvalidInput;
        const g = try alloc.create(builder_mod.GroupEntry);
        g.* = .{ .kind = if (group.kind == 0) .or_group else .xor_group };
        for (group_members[group.member_start .. group.member_start + group.member_count]) |mi| {
            if (mi >= names.len) return error.InvalidInput;
            try g.members.append(alloc, names[mi]);
        }
        const info = hierarchy.getPtr(names[group.parent_idx]).?;
        try info.groups.append(alloc, g);
    }

    var ids = try cnf.assignIds(alloc, &features);

    var clauses = std.ArrayList([]i32).empty;
    if (root_index != no_root) {
        if (root_index >= names.len) return error.InvalidInput;
        const clause = try alloc.alloc(i32, 1);
        clause[0] = ids.get(names[root_index]).?;
        try clauses.append(alloc, clause);
    }
    try cnf.hierarchyToCnf(alloc, &hierarchy, &ids, &clauses);

    if (do_conversion) {
        for (cardinality_groups) |cg| {
            if (cg.parent_idx >= names.len) return error.InvalidInput;
            if (cg.member_start + cg.member_count > cardinality_group_members.len) return error.InvalidInput;
            var group = builder_mod.CardinalityGroup{
                .parent = names[cg.parent_idx],
                .range = .{ .min = cg.min, .max = if (cg.max == no_max) null else cg.max },
            };
            for (cardinality_group_members[cg.member_start .. cg.member_start + cg.member_count]) |mi| {
                if (mi >= names.len) return error.InvalidInput;
                try group.members.append(alloc, names[mi]);
            }
            try conversion.emitCardinalityGroupClauses(alloc, group, &ids, &clauses);
        }
    }

    var attribute_ref_constraints: usize = 0;
    var comparison_constraints: usize = 0;
    for (constraints, 0..) |c_str, idx| {
        const text = std.mem.span(c_str);
        const tokens = try lexer.tokenize(alloc, text);
        const parsed = try constraint.parseConstraint(alloc, tokens, 0);
        if (parsed.node == null) {
            // An attribute reference or comparison is not CNF-encodable. The
            // text heuristic of the Lark and ANTLR extractors cannot tell
            // `A.enabled => B` from a comparison, so this check decides for
            // all backends.
            const trimmed = std.mem.trim(u8, text, " \t\r\n");
            if (parsed.saw_dot) {
                pipeline.dbgPrint("Info: Skipping constraint {d}: '{s}' (LL: attribute-reference)\n", .{ idx, trimmed });
                attribute_ref_constraints += 1;
            } else {
                pipeline.dbgPrint("Info: Skipping constraint {d}: '{s}' (LL: comparison)\n", .{ idx, trimmed });
                comparison_constraints += 1;
            }
            continue;
        }
        const node = parsed.node.?;
        const node_clauses = constraint.generateClauses(alloc, &ids, node) catch |err| switch (err) {
            error.UnknownFeature => {
                return error.UnknownFeature;
            },
            else => return err,
        };
        for (node_clauses) |c| try clauses.append(alloc, c);
    }
    const skipped_constraints = attribute_ref_constraints + comparison_constraints;
    if (skipped_constraints > 0) {
        pipeline.dbgPrint("Info: Skipped {d} constraint(s) total above the Boolean language level (see above)\n", .{skipped_constraints});
    }

    const cclauses: []const []const i32 = @ptrCast(clauses.items);
    var out_clauses: []const []const i32 = cclauses;
    if (do_simplify) {
        const simplified = try subsumption.simplify(alloc, cclauses, !no_ssr);
        out_clauses = simplified.clauses;
    }

    out_non_boolean.* = .{
        .attribute_ref_constraints = attribute_ref_constraints,
        .comparison_constraints = comparison_constraints,
    };

    var aw = std.Io.Writer.Allocating.init(gpa);
    defer aw.deinit();
    try cnf.writeDimacs(alloc, &aw.writer, &ids, out_clauses);
    const owned = try aw.toOwnedSlice();
    out_ptr.* = owned.ptr;
    out_len.* = owned.len;
}

/// CNF generation for a model the caller already parsed (Lark, ANTLR).
/// `features_ptr` is the feature-name table that every other array indexes
/// into. With `do_conversion` the caller adds feature-local constraint texts
/// to `constraints_ptr`. `out_non_boolean` only gets the comparison counts,
/// the caller counts the rest in its own tree walk.
export fn uvl_hierarchy_to_cnf(
    features_ptr: [*]const [*:0]const u8,
    n_features: usize,
    root_index: usize,
    edges_ptr: [*]const CEdge,
    n_edges: usize,
    groups_ptr: [*]const CGroup,
    n_groups: usize,
    group_members_ptr: [*]const usize,
    n_group_members: usize,
    cardinality_groups_ptr: [*]const CCardinalityGroup,
    n_cardinality_groups: usize,
    cardinality_group_members_ptr: [*]const usize,
    n_cardinality_group_members: usize,
    constraints_ptr: [*]const [*:0]const u8,
    n_constraints: usize,
    do_simplify: u8,
    no_ssr: u8,
    do_conversion: u8,
    out_ptr: *[*]const u8,
    out_len: *usize,
    out_non_boolean: *NonBooleanCounts,
) callconv(.c) i32 {
    var arena_state = std.heap.ArenaAllocator.init(gpa);
    defer arena_state.deinit();
    hierarchyToCnfImpl(
        arena_state.allocator(),
        features_ptr[0..n_features],
        root_index,
        edges_ptr[0..n_edges],
        groups_ptr[0..n_groups],
        group_members_ptr[0..n_group_members],
        cardinality_groups_ptr[0..n_cardinality_groups],
        cardinality_group_members_ptr[0..n_cardinality_group_members],
        constraints_ptr[0..n_constraints],
        do_simplify != 0,
        no_ssr != 0,
        do_conversion,
        out_ptr,
        out_len,
        out_non_boolean,
    ) catch |err| {
        setConversionError("uvl_hierarchy_to_cnf", err);
        return @backingInt(statusForError(err));
    };
    return @backingInt(StatusCode.ok);
}

/// CNF to UVL recovery (`any2uvl`). `optimize` enables the greedy reduction
/// of cross-tree constraints and `by_name` the name-similarity tie-break for
/// parents, see recovery.zig.
export fn uvl_dimacs_to_uvl(
    dimacs_ptr: [*]const u8,
    dimacs_len: usize,
    optimize: u8,
    by_name: u8,
    out_ptr: *[*]const u8,
    out_len: *usize,
) callconv(.c) i32 {
    var arena_state = std.heap.ArenaAllocator.init(gpa);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();

    const text = recovery.recover(alloc, gpa, dimacs_ptr[0..dimacs_len], optimize != 0, by_name != 0) catch |err| {
        setError("{s}{f}", .{ from("uvl_dimacs_to_uvl"), Problem{ .err = err, .what = "DIMACS" } });
        return @backingInt(statusForError(err));
    };

    out_ptr.* = text.ptr;
    out_len.* = text.len;
    return @backingInt(StatusCode.ok);
}

/// SMT-LIB 2 to UVL recovery (`any2uvl`) for the dialect `uvl2smt` writes.
/// Asserts that are not Boolean over declared features become UVL constraints
/// as they are. `optimize` and `by_name` as in `uvl_dimacs_to_uvl`.
export fn uvl_smt_to_uvl(
    smt_ptr: [*]const u8,
    smt_len: usize,
    optimize: u8,
    by_name: u8,
    out_ptr: *[*]const u8,
    out_len: *usize,
) callconv(.c) i32 {
    var arena_state = std.heap.ArenaAllocator.init(gpa);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();

    const text = smt_reader.recoverFromSmt(alloc, gpa, smt_ptr[0..smt_len], optimize != 0, by_name != 0) catch |err| {
        setError("{s}{f}", .{ from("uvl_smt_to_uvl"), Problem{ .err = err, .what = "SMT-LIB" } });
        return @backingInt(statusForError(err));
    };

    out_ptr.* = text.ptr;
    out_len.* = text.len;
    return @backingInt(StatusCode.ok);
}

/// FeatureIDE XML to UVL. The hierarchy is explicit, so this is a direct
/// conversion (featuremodel.zig) without `optimize` and `by_name`.
export fn uvl_featureide_to_uvl(
    src_ptr: [*]const u8,
    src_len: usize,
    out_ptr: *[*]const u8,
    out_len: *usize,
) callconv(.c) i32 {
    var arena_state = std.heap.ArenaAllocator.init(gpa);
    defer arena_state.deinit();
    const text = featuremodel.featureideToUvl(arena_state.allocator(), gpa, src_ptr[0..src_len]) catch |err| {
        setDetailedError("uvl_featureide_to_uvl", err, "FeatureIDE XML", featuremodel.lastDiagnostic());
        return @backingInt(statusForError(err));
    };
    out_ptr.* = text.ptr;
    out_len.* = text.len;
    return @backingInt(StatusCode.ok);
}

/// SXFM to UVL, a direct conversion like `uvl_featureide_to_uvl`.
export fn uvl_sxfm_to_uvl(
    src_ptr: [*]const u8,
    src_len: usize,
    out_ptr: *[*]const u8,
    out_len: *usize,
) callconv(.c) i32 {
    var arena_state = std.heap.ArenaAllocator.init(gpa);
    defer arena_state.deinit();
    const text = featuremodel.sxfmToUvl(arena_state.allocator(), gpa, src_ptr[0..src_len]) catch |err| {
        setDetailedError("uvl_sxfm_to_uvl", err, "SXFM", featuremodel.lastDiagnostic());
        return @backingInt(statusForError(err));
    };
    out_ptr.* = text.ptr;
    out_len.* = text.len;
    return @backingInt(StatusCode.ok);
}

fn uvlToLegacy(
    comptime name: []const u8,
    format: legacy_writer.Format,
    src_ptr: [*]const u8,
    src_len: usize,
    do_conversion: u8,
    out_ptr: *[*]const u8,
    out_len: *usize,
) i32 {
    var arena_state = std.heap.ArenaAllocator.init(gpa);
    defer arena_state.deinit();
    const text = legacy_writer.convert(arena_state.allocator(), gpa, src_ptr[0..src_len], format, do_conversion & 1 != 0, do_conversion & 2 != 0) catch |err| {
        if (err == error.NeedsRisky or err == error.EnumerationTooLarge or parser.expand.describe(err) != null) {
            setConversionError(name, err);
        } else if (parser.diagnostic().len > 0) {
            setSyntaxError(name, err);
        } else {
            const detail = legacy_writer.lastDiagnostic();
            if (diag.collects and detail.len > 0) {
                setError("{s}", .{detail});
            } else {
                setError("{s}{f}{f}: {s}", .{ from(name), Problem{ .err = err }, nearLine(err), detail });
            }
        }
        return @backingInt(statusForError(err));
    };
    out_ptr.* = text.ptr;
    out_len.* = text.len;
    return @backingInt(StatusCode.ok);
}

/// UVL -> FeatureIDE XML (`uvl2old --format featureide`). Boolean language
/// level only; `do_conversion` as `uvl2cnf --conversion`; see legacy_writer.zig.
export fn uvl_uvl_to_featureide(
    src_ptr: [*]const u8,
    src_len: usize,
    do_conversion: u8,
    out_ptr: *[*]const u8,
    out_len: *usize,
) callconv(.c) i32 {
    return uvlToLegacy("uvl_uvl_to_featureide", .featureide, src_ptr, src_len, do_conversion, out_ptr, out_len);
}

/// UVL -> SXFM (`uvl2old --format sxfm`).
export fn uvl_uvl_to_sxfm(
    src_ptr: [*]const u8,
    src_len: usize,
    do_conversion: u8,
    out_ptr: *[*]const u8,
    out_len: *usize,
) callconv(.c) i32 {
    return uvlToLegacy("uvl_uvl_to_sxfm", .sxfm, src_ptr, src_len, do_conversion, out_ptr, out_len);
}
