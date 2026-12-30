//! Warnings about a conversion that still succeeds. The CLIs and the native
//! library print them on stderr. wasm has no stderr (printing there hits
//! `unreachable`), so the standalone JS build collects them instead and hands
//! them out as JSON through the C ABI.
//!
//! Nothing else in the library may call `std.debug.print` on a path that wasm
//! reaches.

const std = @import("std");
const builtin = @import("builtin");

const is_wasm = builtin.target.cpu.arch.isWasm();
/// Only the standalone JS build reads the warnings. Elsewhere collecting them
/// would only grow the list.
pub const collects = is_wasm and builtin.target.os.tag == .freestanding;

pub const Code = enum {
    dropped_constraint,
    dropped_cardinality,
    dropped_attribute,
    dropped_metadata,
    unsupported_construct,
    unsatisfiable_group,
    empty_group,
    unsatisfiable,
    ignored_input,
};

/// How a message names what the caller can set or call. JS callers know
/// nothing of the command line tools.
pub const names = struct {
    pub const conversion = if (collects) "`conversion: true`" else "--conversion";
    pub const conversion_risky = if (collects) "`conversion: true, risky: true`" else "--conversion --risky";
    pub const max_clauses = if (collects) "`maxClauses`" else "--max-clauses";
    pub const max_instances = if (collects) "`maxInstances`, which needs `risky: true`" else "--max-instances, which needs --risky";
    pub const rewriter = if (collects) "toUvl" else "uvl2uvl";
    pub const level = if (collects) "language level" else "LL";
    pub const cardinality_docs = if (collects) "" else " -- see README.md#feature-cardinality";
};

/// Whether line numbers refer to what the caller passed in.
pub fn inputLines() bool {
    return input_lines;
}

/// Where a warning or an error is, as far as that is known.
pub const At = struct {
    feature: ?[]const u8 = null,
    /// 1-based, in the text the caller passed in.
    line: ?u64 = null,
};

const Warning = struct { code: []const u8, message: []const u8, feature: ?[]const u8, line: ?u64 };

/// Off while text the library generated itself is read: its line numbers
/// would point nowhere in the caller's input.
var input_lines = true;
var error_at: At = .{};
var error_feature_buf: [256]u8 = undefined;

/// A feature name as written out: without quotes.
fn bare(name: []const u8) []const u8 {
    if (name.len >= 2 and name[0] == '"' and name[name.len - 1] == '"') return name[1 .. name.len - 1];
    return name;
}

pub fn inputLinesOff() void {
    input_lines = false;
}

/// Notes where the error being returned is. What is already known is kept.
pub fn locate(at: At) void {
    if (comptime !collects) return;
    if (error_at.feature == null) if (at.feature) |f| {
        const name = bare(f);
        // A name cut short would name another feature.
        if (name.len <= error_feature_buf.len) {
            @memcpy(error_feature_buf[0..name.len], name);
            error_at.feature = error_feature_buf[0..name.len];
        }
    };
    if (error_at.line == null and input_lines) error_at.line = at.line;
}

/// Where the last error is, as a JSON object with `feature` and `line`, each
/// only if known.
pub fn writeErrorJson(w: *std.Io.Writer) std.Io.Writer.Error!void {
    try std.json.Stringify.value(error_at, .{ .emit_null_optional_fields = false }, w);
}

var list: std.ArrayList(Warning) = .empty;
/// Enough for any caller to see what is wrong without the list itself
/// becoming the problem on a large broken model.
const max_warnings = 1000;

/// stderr only, for the CLIs and the native library. A no-op on wasm and in
/// tests.
pub fn print(comptime fmt: []const u8, args: anytype) void {
    if (comptime is_wasm) return;
    if (builtin.is_test) return;
    std.debug.print(fmt, args);
}

fn release(w: Warning) void {
    std.heap.wasm_allocator.free(w.message);
    if (w.feature) |f| std.heap.wasm_allocator.free(f);
}

/// Collects a warning for the JS caller. A no-op elsewhere. A warning that
/// cannot be stored for lack of memory is lost, the conversion goes on.
pub fn record(code: Code, at: At, comptime fmt: []const u8, args: anytype) void {
    if (comptime !collects) return;
    if (list.items.len >= max_warnings) return;
    const gpa = std.heap.wasm_allocator;
    const message = std.fmt.allocPrint(gpa, fmt, args) catch return;
    for (list.items) |w| {
        if (std.mem.eql(u8, w.message, message)) return gpa.free(message);
    }
    const warning: Warning = .{
        .code = @tagName(code),
        .message = message,
        .feature = if (at.feature) |f| gpa.dupe(u8, bare(f)) catch null else null,
        .line = if (input_lines) at.line else null,
    };
    list.append(gpa, warning) catch release(warning);
}

/// `print` and `record` of the same message. `prefix` (tool name, severity)
/// is for stderr only.
pub fn warn(code: Code, at: At, comptime prefix: []const u8, comptime fmt: []const u8, args: anytype) void {
    print(prefix ++ fmt ++ "\n", args);
    record(code, at, fmt, args);
}

/// Forgets the warnings and the error location of earlier calls.
pub fn clear() void {
    if (comptime !collects) return;
    for (list.items) |w| release(w);
    list.clearRetainingCapacity();
    error_at = .{};
    input_lines = true;
}

/// The collected warnings as a JSON array of `{code, message, feature?, line?}`.
pub fn writeJson(w: *std.Io.Writer) std.Io.Writer.Error!void {
    try std.json.Stringify.value(list.items, .{ .emit_null_optional_fields = false }, w);
}
