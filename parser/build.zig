const std = @import("std");

/// The full internal dependency graph, built once per optimize mode (exe/lib
/// artifacts want `optimize`; tests always want `.Debug`, see `build()`
/// below). Modules are wired together by name via `addImport`, not by
/// relative file path -- a file's directory has no bearing on what it can
/// import; only the edges declared here do. This is the one place the
/// architecture (who depends on whom) is written down.
const Modules = struct {
    term: *std.Build.Module,
    diag: *std.Build.Module,
    token: *std.Build.Module,
    lexer: *std.Build.Module,
    constraint: *std.Build.Module,
    builder: *std.Build.Module,
    parser: *std.Build.Module,
    cnf: *std.Build.Module,
    subsumption: *std.Build.Module,
    conversion: *std.Build.Module,
    smt_writer: *std.Build.Module,
    smt_reader: *std.Build.Module,
    featuremodel: *std.Build.Module,
    legacy_writer: *std.Build.Module,
    recovery: *std.Build.Module,
    pipeline: *std.Build.Module,
    model_json: *std.Build.Module,
};

const Import = struct { name: []const u8, module: *std.Build.Module };

fn addImports(mod: *std.Build.Module, imports: []const Import) void {
    for (imports) |i| mod.addImport(i.name, i.module);
}

fn newModule(
    b: *std.Build,
    path: []const u8,
    target: std.Build.ResolvedTarget,
    optimize: std.builtin.Optimize,
    pyodide: bool,
    imports: []const Import,
) *std.Build.Module {
    const mod = b.createModule(.{
        .root_source_file = b.path(path),
        .target = target,
        .optimize = optimize,
        .single_threaded = pyodide,
        // wasm32-emscripten's dynamic-library ABI (Pyodide's `-Dpyodide=true`
        // path) needs every object PIC to link as a side module; native
        // builds don't use this shared-module scheme and stay unaffected.
        .pic = if (pyodide) true else null,
        // `.fast` (the default, see below) doesn't strip debug info on
        // its own the way `.small` does -- without this, the 4 CLI
        // binaries + libuvlparser.so ship ~27MB of unstripped symbols in a
        // release build for no benefit. `-Doptimize=debug` (explicitly for
        // debugging) keeps full symbols as usual.
        .strip = optimize != .debug,
    });
    addImports(mod, imports);
    return mod;
}

fn buildModules(
    b: *std.Build,
    target: std.Build.ResolvedTarget,
    optimize: std.builtin.Optimize,
    pyodide: bool,
) Modules {
    // Leaves first: each module lists only the modules it directly
    // @imports by name in its own source.
    const term = newModule(b, "src/term.zig", target, optimize, pyodide, &.{});
    const diag = newModule(b, "src/diag.zig", target, optimize, pyodide, &.{});
    const token = newModule(b, "src/parse/token.zig", target, optimize, pyodide, &.{});
    const lexer = newModule(b, "src/parse/lexer.zig", target, optimize, pyodide, &.{
        .{ .name = "token", .module = token },
    });
    const constraint = newModule(b, "src/parse/constraint.zig", target, optimize, pyodide, &.{
        .{ .name = "token", .module = token },
        .{ .name = "lexer", .module = lexer },
    });
    const builder = newModule(b, "src/parse/builder.zig", target, optimize, pyodide, &.{
        .{ .name = "constraint", .module = constraint },
    });
    const parser = newModule(b, "src/parse/parser.zig", target, optimize, pyodide, &.{
        .{ .name = "diag", .module = diag },
        .{ .name = "token", .module = token },
        .{ .name = "builder", .module = builder },
        .{ .name = "constraint", .module = constraint },
        .{ .name = "lexer", .module = lexer },
    });
    const cnf = newModule(b, "src/cnf/cnf.zig", target, optimize, pyodide, &.{
        .{ .name = "builder", .module = builder },
    });
    const subsumption = newModule(b, "src/cnf/subsumption.zig", target, optimize, pyodide, &.{});
    const conversion = newModule(b, "src/cnf/conversion.zig", target, optimize, pyodide, &.{
        .{ .name = "diag", .module = diag },
        .{ .name = "builder", .module = builder },
        .{ .name = "constraint", .module = constraint },
    });
    const smt_writer = newModule(b, "src/smt/writer.zig", target, optimize, pyodide, &.{
        .{ .name = "builder", .module = builder },
        .{ .name = "constraint", .module = constraint },
        .{ .name = "parser", .module = parser },
        .{ .name = "lexer", .module = lexer },
    });
    const recovery = newModule(b, "src/recovery.zig", target, optimize, pyodide, &.{
        .{ .name = "diag", .module = diag },
        .{ .name = "builder", .module = builder },
        .{ .name = "cnf", .module = cnf },
        .{ .name = "subsumption", .module = subsumption },
        .{ .name = "lexer", .module = lexer },
        .{ .name = "parser", .module = parser },
        .{ .name = "constraint", .module = constraint },
    });
    const smt_reader = newModule(b, "src/smt/reader.zig", target, optimize, pyodide, &.{
        .{ .name = "diag", .module = diag },
        .{ .name = "recovery", .module = recovery },
        .{ .name = "constraint", .module = constraint },
        .{ .name = "builder", .module = builder },
        .{ .name = "lexer", .module = lexer },
    });
    const featuremodel = newModule(b, "src/featuremodel.zig", target, optimize, pyodide, &.{
        .{ .name = "diag", .module = diag },
        .{ .name = "lexer", .module = lexer },
    });
    const legacy_writer = newModule(b, "src/legacy_writer.zig", target, optimize, pyodide, &.{
        .{ .name = "diag", .module = diag },
        .{ .name = "featuremodel", .module = featuremodel },
        .{ .name = "lexer", .module = lexer },
        .{ .name = "parser", .module = parser },
        .{ .name = "builder", .module = builder },
        .{ .name = "constraint", .module = constraint },
        .{ .name = "cnf", .module = cnf },
        .{ .name = "conversion", .module = conversion },
    });
    const pipeline = newModule(b, "src/pipeline.zig", target, optimize, pyodide, &.{
        .{ .name = "diag", .module = diag },
        .{ .name = "parser", .module = parser },
        .{ .name = "cnf", .module = cnf },
        .{ .name = "constraint", .module = constraint },
        .{ .name = "conversion", .module = conversion },
        .{ .name = "builder", .module = builder },
        .{ .name = "lexer", .module = lexer },
    });

    const model_json = newModule(b, "src/model_json.zig", target, optimize, pyodide, &.{
        .{ .name = "parser", .module = parser },
        .{ .name = "builder", .module = builder },
        .{ .name = "constraint", .module = constraint },
        .{ .name = "lexer", .module = lexer },
    });

    return .{
        .term = term,
        .diag = diag,
        .token = token,
        .lexer = lexer,
        .constraint = constraint,
        .builder = builder,
        .parser = parser,
        .cnf = cnf,
        .subsumption = subsumption,
        .conversion = conversion,
        .smt_writer = smt_writer,
        .smt_reader = smt_reader,
        .featuremodel = featuremodel,
        .legacy_writer = legacy_writer,
        .recovery = recovery,
        .pipeline = pipeline,
        .model_json = model_json,
    };
}

/// The imports `src/capi.zig` needs -- shared by the native shared library
/// and the Pyodide (wasm32-emscripten) static archive below.
fn capiImports(mods: Modules) [15]Import {
    return .{
        .{ .name = "model_json", .module = mods.model_json },
        .{ .name = "diag", .module = mods.diag },
        .{ .name = "lexer", .module = mods.lexer },
        .{ .name = "parser", .module = mods.parser },
        .{ .name = "builder", .module = mods.builder },
        .{ .name = "cnf", .module = mods.cnf },
        .{ .name = "constraint", .module = mods.constraint },
        .{ .name = "subsumption", .module = mods.subsumption },
        .{ .name = "recovery", .module = mods.recovery },
        .{ .name = "smt_reader", .module = mods.smt_reader },
        .{ .name = "featuremodel", .module = mods.featuremodel },
        .{ .name = "legacy_writer", .module = mods.legacy_writer },
        .{ .name = "pipeline", .module = mods.pipeline },
        .{ .name = "smt_writer", .module = mods.smt_writer },
        .{ .name = "conversion", .module = mods.conversion },
    };
}

/// Builds libuvlparser.so for wasm32-emscripten (Pyodide) in two steps:
///
///   1. The module graph is compiled to a wasm32-emscripten *static
///      archive* (linked against Emscripten libc; the `--sysroot` given to
///      `zig build` is forwarded to the compile step by the build runner).
///   2. `emcc -sSIDE_MODULE=1` links that archive into the final .so.
///      This is what makes it a real Emscripten side module: memory
///      allocation resolves to `malloc`/`free` imported from the Pyodide
///      main module, instead of the archive carrying its own allocator
///      and growing the shared linear memory with a raw `memory.grow`
///      (which detaches every typed-array view the host holds and takes
///      the runtime down -- the 0.4.0 bug).
///
/// `-Demcc=` overrides the emcc binary (default: `emcc` on PATH, which
/// `pyodide build` provides). Also relies on a capi.zig wasm workaround:
/// Zig's default debug-I/O backend (`std.Io.Threaded`) depends on a
/// `getrandom` binding `std/posix.zig` doesn't define for `.emscripten`.
fn buildPyodideLib(
    b: *std.Build,
    optimize: std.builtin.Optimize,
    emcc: []const u8,
) void {
    const target = b.resolveTargetQuery(.{ .cpu_arch = .wasm32, .os_tag = .emscripten });
    const mods = buildModules(b, target, optimize, true);
    const capi_mod = newModule(b, "src/capi.zig", target, optimize, true, &capiImports(mods));
    capi_mod.link_libc = true;
    const archive = b.addLibrary(.{
        .name = "uvlparser",
        .linkage = .static,
        .root_module = capi_mod,
    });

    const link = std.Build.Step.Run.create(b, "emcc -sSIDE_MODULE (pyodide)");
    link.addArg(emcc);
    link.addArgs(&.{ "-O2", "-sSIDE_MODULE=1", "-Wl,--whole-archive" });
    link.addFileArg(archive.getEmittedBin());
    link.addArg("-Wl,--no-whole-archive");
    link.addArg("-o");
    const out = link.addOutputFileArg("libuvlparser.so");
    b.getInstallStep().dependOn(&b.addInstallLibFile(out, "libuvlparser.so").step);
}

/// Builds `uvlparser.wasm`, a standalone wasm32-freestanding module of the
/// C ABI (capi.zig) for browsers / Node / Deno / Bun -- no Emscripten, WASI
/// or Pyodide involved -- and installs it next to the hand-written JS
/// wrapper (`js/uvlparser.mjs`) into `<prefix>/js/`. Allocation uses Zig's
/// own `wasm_allocator`, which owns the module's linear memory.
fn buildJsLib(b: *std.Build, optimize: std.builtin.Optimize) void {
    const target = b.resolveTargetQuery(.{ .cpu_arch = .wasm32, .os_tag = .freestanding });
    const mods = buildModules(b, target, optimize, true);
    const capi_mod = newModule(b, "src/capi.zig", target, optimize, true, &capiImports(mods));
    capi_mod.pic = false;
    const exe = b.addExecutable(.{ .name = "uvlparser", .root_module = capi_mod });
    exe.entry = .disabled;
    exe.rdynamic = true;
    const install_dir: std.Build.InstallDir = .{ .custom = "js" };
    b.getInstallStep().dependOn(&b.addInstallFileWithDir(exe.getEmittedBin(), install_dir, "uvlparser.wasm").step);
    b.getInstallStep().dependOn(&b.addInstallFileWithDir(b.path("js/uvlparser.mjs"), install_dir, "uvlparser.mjs").step);
    b.getInstallStep().dependOn(&b.addInstallFileWithDir(b.path("js/uvlparser.d.mts"), install_dir, "uvlparser.d.mts").step);
}

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    // A plain debug build is 10-15x slower than `.fast` on this codebase and
    // easy to ship by accident, so `.fast` is the default and
    // `-Doptimize=debug` opts into safety-checked builds.
    const optimize = b.option(
        std.builtin.Optimize,
        "optimize",
        "Prioritize performance, safety, or binary size: fast (default), safe, small or debug",
    ) orelse .fast;

    // Pyodide/wasm32-emscripten only produces libuvlparser.so -- built for
    // Builds the side module that _zig.py loads with ctypes in Pyodide. The CLI
    // binaries are skipped, as they have no entry point on wasm32-emscripten.
    // The target is built single-threaded.
    const pyodide = b.option(
        bool,
        "pyodide",
        "Build only libuvlparser.so, for wasm32-emscripten (default: false)",
    ) orelse false;

    // Standalone wasm for JavaScript hosts (no Emscripten): only
    // `uvlparser.wasm` + its JS wrapper are produced.
    const js = b.option(
        bool,
        "js",
        "Build only the standalone wasm32-freestanding module + JS wrapper (default: false)",
    ) orelse false;

    if (js) {
        buildJsLib(b, if (b.option(bool, "js-fast", "Optimize the JS build for speed instead of size") orelse false) optimize else .small);
        return;
    }

    if (pyodide) {
        const emcc = b.option([]const u8, "emcc", "emcc binary for the Pyodide side-module link (default: emcc on PATH)") orelse "emcc";
        buildPyodideLib(b, optimize, emcc);
        return;
    }

    const mods = buildModules(b, target, optimize, false);

    const uvl2cnf_mod = newModule(b, "src/uvl2cnf.zig", target, optimize, false, &.{
        .{ .name = "term", .module = mods.term },
        .{ .name = "lexer", .module = mods.lexer },
        .{ .name = "parser", .module = mods.parser },
        .{ .name = "cnf", .module = mods.cnf },
        .{ .name = "subsumption", .module = mods.subsumption },
        .{ .name = "pipeline", .module = mods.pipeline },
        // test-only:
        .{ .name = "builder", .module = mods.builder },
        .{ .name = "constraint", .module = mods.constraint },
        .{ .name = "conversion", .module = mods.conversion },
    });
    const exe = b.addExecutable(.{ .name = "uvl2cnf", .root_module = uvl2cnf_mod });
    b.installArtifact(exe);

    const uvl2uvl_mod = newModule(b, "src/uvl2uvl.zig", target, optimize, false, &.{
        .{ .name = "term", .module = mods.term },
        .{ .name = "lexer", .module = mods.lexer },
        .{ .name = "parser", .module = mods.parser },
        .{ .name = "cnf", .module = mods.cnf },
        .{ .name = "constraint", .module = mods.constraint },
        .{ .name = "subsumption", .module = mods.subsumption },
        .{ .name = "recovery", .module = mods.recovery },
        // test-only:
        .{ .name = "builder", .module = mods.builder },
    });
    const uvl2uvl_exe = b.addExecutable(.{ .name = "uvl2uvl", .root_module = uvl2uvl_mod });
    b.installArtifact(uvl2uvl_exe);

    const uvl2smt_mod = newModule(b, "src/uvl2smt.zig", target, optimize, false, &.{
        .{ .name = "term", .module = mods.term },
        .{ .name = "lexer", .module = mods.lexer },
        .{ .name = "parser", .module = mods.parser },
        .{ .name = "smt_writer", .module = mods.smt_writer },
        // test-only:
        .{ .name = "builder", .module = mods.builder },
        .{ .name = "constraint", .module = mods.constraint },
    });
    const uvl2smt_exe = b.addExecutable(.{ .name = "uvl2smt", .root_module = uvl2smt_mod });
    b.installArtifact(uvl2smt_exe);

    const any2uvl_mod = newModule(b, "src/any2uvl.zig", target, optimize, false, &.{
        .{ .name = "term", .module = mods.term },
        .{ .name = "recovery", .module = mods.recovery },
        .{ .name = "smt_reader", .module = mods.smt_reader },
        .{ .name = "featuremodel", .module = mods.featuremodel },
        // test-only:
        .{ .name = "lexer", .module = mods.lexer },
    });
    const any2uvl_exe = b.addExecutable(.{ .name = "any2uvl", .root_module = any2uvl_mod });
    b.installArtifact(any2uvl_exe);

    const uvl2old_mod = newModule(b, "src/uvl2old.zig", target, optimize, false, &.{
        .{ .name = "term", .module = mods.term },
        .{ .name = "lexer", .module = mods.lexer },
        .{ .name = "parser", .module = mods.parser },
        .{ .name = "conversion", .module = mods.conversion },
        .{ .name = "legacy_writer", .module = mods.legacy_writer },
    });
    const uvl2old_exe = b.addExecutable(.{ .name = "uvl2old", .root_module = uvl2old_mod });
    b.installArtifact(uvl2old_exe);

    const capi_mod = newModule(b, "src/capi.zig", target, optimize, false, &capiImports(mods));
    const lib = b.addLibrary(.{
        .name = "uvlparser",
        .linkage = .dynamic,
        .root_module = capi_mod,
    });
    b.installArtifact(lib);

    const run_cmd = b.addRunArtifact(exe);
    run_cmd.step.dependOn(b.getInstallStep());
    run_cmd.addPassthruArgs();
    const run_step = b.step("run", "Run uvl2cnf");
    run_step.dependOn(&run_cmd.step);

    // Tests always run Debug (safety checks on), independent of the
    // exe/lib's own optimize mode -- a second copy of the module graph,
    // since a Module is tied to one optimize mode for its lifetime.
    const test_step = b.step("test", "Run unit tests");
    const test_mods = buildModules(b, target, .debug, false);
    const test_modules = [_]*std.Build.Module{
        test_mods.lexer,
        test_mods.builder,
        test_mods.parser,
        test_mods.constraint,
        test_mods.cnf,
        test_mods.subsumption,
        test_mods.conversion,
        test_mods.smt_writer,
        test_mods.smt_reader,
        test_mods.featuremodel,
        test_mods.legacy_writer,
        test_mods.recovery,
        test_mods.pipeline,
        test_mods.model_json,
    };
    for (test_modules) |m| {
        const t = b.addTest(.{ .root_module = m });
        const run_t = b.addRunArtifact(t);
        test_step.dependOn(&run_t.step);
    }

    // any2uvl.zig is the only CLI entry point with real tests of its own
    // (sniffFormat, verifyRecovery) -- uvl2cnf/uvl2uvl/uvl2smt have none,
    // their dependencies are already covered by test_modules above.
    const any2uvl_test_mod = newModule(b, "src/any2uvl.zig", target, .debug, false, &.{
        .{ .name = "term", .module = test_mods.term },
        .{ .name = "recovery", .module = test_mods.recovery },
        .{ .name = "smt_reader", .module = test_mods.smt_reader },
        .{ .name = "featuremodel", .module = test_mods.featuremodel },
    });
    const any2uvl_test = b.addTest(.{ .root_module = any2uvl_test_mod });
    test_step.dependOn(&b.addRunArtifact(any2uvl_test).step);
}
