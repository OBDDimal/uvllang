"""
Build + real-Pyodide test for the wasm32-emscripten build of
libuvlparser.so (see README.md#pyodide--webassembly).

Builds into an isolated `--prefix` directory rather than parser/zig-out
so it never clobbers the native artifacts the rest of the suite loads
via ctypes.

The end-to-end test (`pyodide_e2e.mjs`) loads the library inside a real
Pyodide runtime, through Pyodide's own dynamic linker and ctypes shim,
and runs the CNF pipeline on real models. uvllang 0.4.0 shipped a .so
that was not a valid Emscripten side module -- it carried its own
allocator and grew the shared linear memory with a raw `memory.grow`,
detaching Pyodide's heap views and crashing the runtime on the first
allocating call. `test_wasm_lib_is_emscripten_side_module` is the
regression guard; the e2e test is the thing that actually exercises the
failure path.
"""

import glob
import json
import os
import shutil
import subprocess

import pytest

from conftest import ROOT, require, unavailable

E2E_SCRIPT = os.path.join(ROOT, "tests", "pyodide_e2e.mjs")

_SIMPLE_UVL = "features\n\tRoot\n\t\tmandatory\n\t\t\tA\n"


def _pyodide_config(key):
    if shutil.which("pyodide") is None:
        return None
    value = subprocess.run(
        ["pyodide", "config", "get", key], capture_output=True, text=True
    ).stdout.strip()
    return value or None


def _emscripten_tools():
    """emscripten sysroot + emcc, from pyodide-build's own xbuildenv
    (installed via `pyodide xbuildenv install-emscripten`), independent of
    any system emscripten on PATH.
    """
    emscripten_dir = _pyodide_config("emscripten_dir")
    if not emscripten_dir:
        return None
    em_config = os.path.join(emscripten_dir, "em-config")
    emcc = os.path.join(emscripten_dir, "emcc")
    if not (os.path.exists(em_config) and os.path.exists(emcc)):
        return None
    cache = subprocess.run(
        [em_config, "CACHE"], check=True, capture_output=True, text=True
    ).stdout.strip()
    return os.path.join(cache, "sysroot"), emcc


@pytest.fixture(scope="session")
def pyodide_lib(isolated_build):
    """libuvlparser.so for wasm32-emscripten. Skips if node or the
    emscripten xbuildenv aren't available."""
    require("node")
    tools = _emscripten_tools()
    if tools is None:
        unavailable(
            "emscripten xbuildenv not available (pyodide xbuildenv install-emscripten)"
        )
    sysroot, emcc = tools
    prefix = isolated_build(
        "-Dpyodide=true", "--sysroot", sysroot, "-Demcc=" + emcc, "-Doptimize=small"
    )
    lib_path = prefix / "lib" / "libuvlparser.so"
    assert lib_path.exists(), f"`zig build -Dpyodide=true` did not produce {lib_path}"
    return str(lib_path)


def _wasm_imports(lib_path):
    script = f"""
import fs from "fs";
const mod = await WebAssembly.compile(fs.readFileSync({lib_path!r}));
console.log(JSON.stringify(WebAssembly.Module.imports(mod).map(i => i.name)));
"""
    result = subprocess.run(
        ["node", "--input-type=module"], input=script, capture_output=True, text=True
    )
    assert result.returncode == 0, result.stderr
    return set(json.loads(result.stdout.strip().splitlines()[-1]))


def _run_e2e(lib_path, model_paths):
    dist = _pyodide_config("dist_dir")
    if not dist or not os.path.exists(os.path.join(dist, "pyodide.mjs")):
        unavailable("pyodide dist not available")
    result = subprocess.run(
        ["node", E2E_SCRIPT, dist, lib_path, *model_paths],
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert result.returncode == 0, (
        f"pyodide_e2e.mjs crashed (fatal Pyodide error?):\n"
        f"stdout={result.stdout}\nstderr={result.stderr}"
    )
    return {
        r["name"]: r
        for r in json.loads(result.stdout.strip().splitlines()[-1])["results"]
    }


def test_wasm_lib_is_wasm_binary(pyodide_lib):
    with open(pyodide_lib, "rb") as f:
        assert f.read(4) == b"\x00asm"


def test_wasm_lib_is_emscripten_side_module(pyodide_lib):
    """The .so must resolve allocation to the host's malloc/free (imported
    from the Pyodide main module), not carry its own allocator. Regression
    guard for the 0.4.0 crash -- a self-contained build imports only the
    five relocatable-module primitives and grows memory itself.
    """
    imports = _wasm_imports(pyodide_lib)
    assert {"malloc", "free"} <= imports, (
        f"libuvlparser.so is not a proper Emscripten side module -- "
        f"imports are {sorted(imports)}; expected malloc/free among them"
    )


def test_pyodide_end_to_end_smoke(pyodide_lib, tmp_path):
    model = tmp_path / "simple.uvl"
    model.write_text(_SIMPLE_UVL)
    res = _run_e2e(pyodide_lib, [str(model)])["simple.uvl"]
    assert "error" not in res, res.get("error")
    assert res["cnf_lines"] > 0 and res["smt_lines"] > 0 and res["recovered_lines"] > 0


def test_pyodide_end_to_end_featureide_and_sxfm(pyodide_lib, tmp_path):
    """The XML/SXFM writers and readers run inside real Pyodide, and a
    refused model reports its reason through `uvl_last_error`."""
    ok = tmp_path / "ok.uvl"
    ok.write_text("features\n\tRoot\n\t\talternative\n\t\t\tA\n\t\t\tB\n")
    mixed = tmp_path / "mixed.uvl"
    mixed.write_text(
        "features\n\tRoot\n\t\tmandatory\n\t\t\tM\n\t\tor\n\t\t\tX\n\t\t\tY\n"
    )
    res = _run_e2e(pyodide_lib, [str(ok), str(mixed)])
    for fmt in ("featureide", "sxfm"):
        assert (
            res["ok.uvl"]["legacy"][fmt]["old_lines"] > 0
            and res["ok.uvl"]["legacy"][fmt]["back_lines"] > 0
        )
        error = res["mixed.uvl"]["legacy"][fmt]["error"]
        assert (
            "UnsupportedStructure" in error and "'Root'" in error and "group" in error
        )


def test_pyodide_end_to_end_forces_heap_growth(pyodide_lib):
    """A model large enough that the pipeline's allocations force the
    shared linear memory to grow -- the exact operation that crashed
    0.4.0. linux-2.6.33.3 is 6466 features / ~46k DIMACS lines. Exercises
    every allocating entry point (source->CNF, source->SMT, CNF->UVL).
    """
    model = os.path.join(ROOT, "examples", "hard", "linux-2.6.33.3.uvl")
    if not os.path.exists(model):
        unavailable("large example model not present")
    res = _run_e2e(pyodide_lib, [model])["linux-2.6.33.3.uvl"]
    assert "error" not in res, res.get("error")
    assert res["cnf_lines"] > 10000


def test_pyodide_end_to_end_examples_do_not_crash(pyodide_lib):
    """Every example model runs through the wasm build inside real Pyodide
    without trapping or crashing the runtime. Not a correctness check
    (covered natively in test_zig_parser.py) -- breadth-of-input
    robustness for this target and loader.
    """
    models = sorted(glob.glob(os.path.join(ROOT, "examples", "*.uvl")))
    results = _run_e2e(pyodide_lib, models)
    # No crash == _run_e2e returned (node exit 0, Pyodide still alive) and
    # every model produced a result (a graceful `error` is fine here).
    for m in models:
        assert os.path.basename(m) in results, f"{m} missing from e2e results"
