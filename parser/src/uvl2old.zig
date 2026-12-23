const std = @import("std");
const lexer = @import("lexer");
const parser = @import("parser");
const conversion = @import("conversion");
const legacy_writer = @import("legacy_writer");
const term = @import("term");

fn usage(t: term.Style) void {
    std.debug.print("{s}\n", .{t.bold("Usage: uvl2old <input.uvl> [output] [options]")});
    std.debug.print(
        \\
        \\Converts a UVL feature model to an older feature-model format:
        \\FeatureIDE XML or SXFM (S.P.L.O.T.). The inverse of `any2uvl` for
        \\those two formats. Only the Boolean language level is converted
        \\(features, mandatory/optional, or/alternative groups, Boolean
        \\constraints, {{abstract}}, plain attributes for FeatureIDE); anything
        \\else is dropped with a warning. Group cardinalities [a..b] are native
        \\in SXFM; FeatureIDE XML has none, so the bound is dropped unless
        \\--conversion encodes it, exactly like `uvl2cnf --conversion`. Feature
        \\cardinality [0..1] and [1..1] become optional and mandatory, larger
        \\ones are written as clones (F@1, F@2, ...) with --conversion --risky.
        \\A group must be the only thing under its feature: mixing it with
        \\other children, or with another group, is an error.
        \\
        \\The format is taken from --format, else from the output file's
        \\extension (.sxfm -> SXFM, anything else -> FeatureIDE XML). The
        \\output defaults to ./<input_basename>.xml (or .sxfm).
        \\
        \\Options:
        \\
    , .{});
    t.option("-f, --format <fmt>", 22, "featureide (alias: xml) or sxfm");
    t.option("--risky", 22, "with --conversion, also encodes group cardinalities and writes feature cardinality as clones (can blow up)");
    t.option("--max-clauses <n>", 22, "with --risky, raises the clauses one group may need (default 100000)");
    t.option("--max-instances <n>", 22, "with --risky, raises how many features feature cardinality may expand to (default 10000)");
    t.option("--conversion", 22, "encode group cardinalities (FeatureIDE only) and feature-local constraints as constraints");
    t.option("-v, --verbose", 22, "prints what was written");
    t.option("-h, --help", 22, "shows this help");
    t.option("--version", 22, "prints the version");
}

fn basename(path: []const u8) []const u8 {
    if (std.mem.lastIndexOfAny(u8, path, "/\\")) |sep| return path[sep + 1 ..];
    return path;
}

fn stripExtension(name: []const u8) []const u8 {
    if (std.mem.lastIndexOfScalar(u8, name, '.')) |dot| return name[0..dot];
    return name;
}

fn parseFormat(s: []const u8) ?legacy_writer.Format {
    if (std.mem.eql(u8, s, "featureide") or std.mem.eql(u8, s, "xml")) return .featureide;
    if (std.mem.eql(u8, s, "sxfm")) return .sxfm;
    return null;
}

pub fn main(init: std.process.Init) !u8 {
    const alloc = init.arena.allocator();
    const io = init.io;
    const t = term.Style.detect(io, init.environ_map);
    const args = try init.minimal.args.toSlice(alloc);

    var in_path: ?[]const u8 = null;
    var out_path: ?[]const u8 = null;
    var format: ?legacy_writer.Format = null;
    var verbose = false;
    var do_conversion = false;
    var risky = false;
    var max_clauses: usize = 0;
    var max_instances: usize = 0;

    var i: usize = 1;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (std.mem.eql(u8, arg, "-h") or std.mem.eql(u8, arg, "--help")) {
            usage(t);
            return 0;
        } else if (std.mem.eql(u8, arg, "--version")) {
            term.printVersion("uvl2old");
            return 0;
        } else if (std.mem.eql(u8, arg, "-v") or std.mem.eql(u8, arg, "--verbose")) {
            verbose = true;
        } else if (std.mem.eql(u8, arg, "--risky")) {
            risky = true;
        } else if (std.mem.eql(u8, arg, "--max-clauses")) {
            i += 1;
            max_clauses = t.count(arg, if (i < args.len) args[i] else null) orelse return 1;
        } else if (std.mem.eql(u8, arg, "--max-instances")) {
            i += 1;
            max_instances = t.count(arg, if (i < args.len) args[i] else null) orelse return 1;
        } else if (std.mem.eql(u8, arg, "--conversion")) {
            do_conversion = true;
        } else if (std.mem.eql(u8, arg, "-f") or std.mem.eql(u8, arg, "--format")) {
            i += 1;
            if (i >= args.len) {
                usage(t);
                return 1;
            }
            format = parseFormat(args[i]) orelse {
                t.err("unknown format '{s}' (expected featureide or sxfm)", .{args[i]});
                return 1;
            };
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
    if (format == null) {
        format = if (out_path) |o| (if (std.mem.endsWith(u8, o, ".sxfm")) legacy_writer.Format.sxfm else .featureide) else .featureide;
    }
    const fmt = format.?;
    const out_file_name = out_path orelse try std.fmt.allocPrint(alloc, "{s}.{s}", .{
        stripExtension(basename(in_file)),
        if (fmt == .sxfm) "sxfm" else "xml",
    });

    if ((max_clauses > 0 or max_instances > 0) and !risky) {
        t.err("--max-clauses and --max-instances raise the limits of a risky conversion: they need --conversion --risky", .{});
        return 1;
    }
    legacy_writer.setLimits(max_clauses, max_instances);

    const source = std.Io.Dir.cwd().readFileAlloc(io, in_file, alloc, .unlimited) catch |err| {
        t.err("could not read '{s}': {t}", .{ in_file, err });
        return 1;
    };

    const out_text = legacy_writer.convert(alloc, alloc, source, fmt, do_conversion, risky) catch |err| {
        if (err == error.NeedsRisky) {
            t.err("converting {s} can blow up; pass --risky to do it anyway", .{conversion.diagnostic()});
        } else if (err == error.EnumerationTooLarge) {
            t.err("{s}", .{conversion.diagnostic()});
        } else if (parser.expand.describe(err)) |text| {
            t.err("{s}", .{text});
        } else if (lexer.diagnostic().len > 0) {
            t.err("conversion failed: {t}: {s}", .{ err, lexer.diagnostic() });
        } else {
            t.err("conversion failed: {t}{f} {s}", .{ err, lexer.Near{ .err = err }, legacy_writer.lastDiagnostic() });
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
    try writer.interface.writeAll(out_text);
    try writer.interface.flush();

    if (verbose) t.stat("Wrote {d} byte(s) of {s}", .{ out_text.len, if (fmt == .sxfm) "SXFM" else "FeatureIDE XML" });
    t.success("Saved {s} to {s}", .{ if (fmt == .sxfm) "SXFM" else "FeatureIDE XML", out_file_name });
    return 0;
}
