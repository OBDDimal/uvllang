const std = @import("std");
const lexer = @import("lexer");
const parser = @import("parser");
const smt = @import("smt_writer");
const term = @import("term");

fn usage(t: term.Style) void {
    std.debug.print("{s}\n", .{t.bold("Usage: uvl2smt <input.uvl> [output.smt2] [options]")});
    std.debug.print(
        \\
        \\Converts a UVL feature model to SMT-LIB 2 format.
        \\Unlike uvl2cnf, this is not restricted to the Boolean language level.
        \\Defaults to ./<input_basename>.smt2 if output.smt2 is omitted.
        \\
        \\Options:
        \\
    , .{});
    t.option("-v, --verbose", 17, "prints feature/constraint counts");
    t.option("-h, --help", 17, "shows this help");
    t.option("--version", 17, "prints the version");
    t.option("--risky", 17, "expands feature cardinalities above 1, which can blow up");
    t.option("--max-instances <n>", 17, "with --risky, raises how many features feature cardinality may expand to (default 10000)");
}

fn basename(path: []const u8) []const u8 {
    if (std.mem.lastIndexOfAny(u8, path, "/\\")) |sep| return path[sep + 1 ..];
    return path;
}

fn stripExtension(name: []const u8) []const u8 {
    if (std.mem.lastIndexOfScalar(u8, name, '.')) |dot| return name[0..dot];
    return name;
}

pub fn main(init: std.process.Init) !u8 {
    const alloc = init.arena.allocator();
    const io = init.io;
    const t = term.Style.detect(io, init.environ_map);

    const args = try init.minimal.args.toSlice(alloc);

    var in_path: ?[]const u8 = null;
    var out_path: ?[]const u8 = null;
    var verbose = false;
    var risky = false;
    var max_instances: usize = 0;

    var ai: usize = 1;
    while (ai < args.len) : (ai += 1) {
        const arg = args[ai];
        if (std.mem.eql(u8, arg, "-h") or std.mem.eql(u8, arg, "--help")) {
            usage(t);
            return 0;
        } else if (std.mem.eql(u8, arg, "--version")) {
            term.printVersion("uvl2smt");
            return 0;
        } else if (std.mem.eql(u8, arg, "-v") or std.mem.eql(u8, arg, "--verbose")) {
            verbose = true;
        } else if (std.mem.eql(u8, arg, "--risky")) {
            risky = true;
        } else if (std.mem.eql(u8, arg, "--max-instances")) {
            ai += 1;
            max_instances = t.count(arg, if (ai < args.len) args[ai] else null) orelse return 1;
        } else if (in_path == null) {
            in_path = arg;
        } else if (out_path == null) {
            out_path = arg;
        } else {
            usage(t);
            return 1;
        }
    }

    const in_file = in_path orelse {
        usage(t);
        return 1;
    };
    const out_file_name = out_path orelse try std.fmt.allocPrint(
        alloc,
        "{s}.smt2",
        .{stripExtension(basename(in_file))},
    );

    if (max_instances > 0 and !risky) {
        t.err("--max-instances raises the limit of a risky conversion: it needs --risky", .{});
        return 1;
    }
    parser.expand.setLimits(0, max_instances);

    const source = std.Io.Dir.cwd().readFileAlloc(io, in_file, alloc, .unlimited) catch |err| {
        t.err("could not read '{s}': {t}", .{ in_file, err });
        return 1;
    };

    const tokens = lexer.tokenize(alloc, source) catch |err| {
        t.err("lex failure: {t}{f}", .{ err, lexer.Near{ .err = err } });
        return 1;
    };

    const parsed = parser.parseModel(alloc, tokens) catch |err| {
        t.err("parse failure: {t}{f}", .{ err, lexer.Near{ .err = err } });
        return 1;
    };

    const result = parser.expand.run(alloc, &parsed, risky) catch |err| {
        t.err("{s}", .{parser.expand.describe(err) orelse @errorName(err)});
        return 1;
    };

    if (!risky and result.builder.cardinality_feature_count > 0) {
        t.err("converting {d} feature cardinality annotation(s) above 1 can blow up; pass --risky to do it anyway", .{result.builder.cardinality_feature_count});
        return 1;
    }

    if (result.builder.root == null) {
        t.err("model has no root feature", .{});
        return 1;
    }

    if (verbose) {
        t.stat("Parsed {d} feature(s), {d} constraint(s) ({d} feature-local)", .{
            result.builder.features.count(),
            result.constraints.len + result.builder.feature_local_constraints.items.len,
            result.builder.feature_local_constraints.items.len,
        });
    }

    // Generate before creating the file: a rejected model leaves none behind.
    var text = std.Io.Writer.Allocating.init(alloc);
    smt.writeSmt(alloc, &text.writer, &result) catch |err| {
        switch (err) {
            error.UnknownReference => t.err("a constraint refers to an unknown feature or to an attribute without a scalar value", .{}),
            error.UnsupportedConstraint => t.err("model contains a constraint that cannot be translated", .{}),
            else => return err,
        }
        return 1;
    };

    var out_file = std.Io.Dir.cwd().createFile(io, out_file_name, .{}) catch |err| {
        t.err("could not create '{s}': {t}", .{ out_file_name, err });
        return 1;
    };
    defer out_file.close(io);
    var buf: [1 << 16]u8 = undefined;
    var writer = out_file.writer(io, &buf);
    try writer.interface.writeAll(text.written());
    try writer.interface.flush();

    if (verbose) {
        if (out_file.stat(io) catch null) |s| {
            t.stat("Wrote {d} byte(s) of SMT-LIB 2", .{s.size});
        }
    }
    t.success("Saved SMT-LIB 2 to {s}", .{out_file_name});
    return 0;
}
