// Loads libuvlparser.so inside a real Pyodide runtime -- via Pyodide's
// own dynamic linker and ctypes shim, the exact path a browser/Node
// Pyodide app hits -- and runs the Zig CNF pipeline on real models.
//
// This is the test the 0.4.0 wheel needed and didn't have: its .so was a
// self-contained wasm library that grew the shared linear memory with a
// raw `memory.grow`, detaching Pyodide's heap views and killing the
// runtime on the first allocating call. A bare-`WebAssembly.instantiate`
// harness (the old pyodide_smoke.mjs) cannot see that -- it owns its own
// memory and never shares one with Emscripten.
//
// Usage: node pyodide_e2e.mjs <dist-dir> <libuvlparser.so> <model.uvl>...
// Prints one JSON line: {"results": [{"name","rc","lines"|"error"}...]}
// Exits non-zero (and Pyodide prints a fatal error) if the runtime crashes.

import fs from "fs";
import path from "path";

const [, , distDir, libPath, ...models] = process.argv;

const { loadPyodide } = await import(path.join(distDir, "pyodide.mjs"));
const py = await loadPyodide({ indexURL: distDir });

py.FS.writeFile("/libuvlparser.so", fs.readFileSync(libPath));
for (const m of models) {
  py.FS.writeFile("/" + path.basename(m), fs.readFileSync(m));
}

py.runPython(`
import ctypes, json

lib = ctypes.CDLL("/libuvlparser.so")
lib.uvl_last_error.restype = ctypes.c_char_p
lib.uvl_free_buffer.argtypes = [ctypes.POINTER(ctypes.c_char), ctypes.c_size_t]

_PP = ctypes.POINTER(ctypes.POINTER(ctypes.c_char))
_PL = ctypes.POINTER(ctypes.c_size_t)
lib.uvl_source_to_cnf.restype = ctypes.c_int32
lib.uvl_source_to_cnf.argtypes = [ctypes.c_char_p, ctypes.c_size_t,
    ctypes.c_uint8, ctypes.c_uint8, ctypes.c_uint8, _PP, _PL, ctypes.c_void_p]
lib.uvl_source_to_smt.restype = ctypes.c_int32
lib.uvl_source_to_smt.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_uint8, _PP, _PL]
lib.uvl_dimacs_to_uvl.restype = ctypes.c_int32
lib.uvl_dimacs_to_uvl.argtypes = [ctypes.c_char_p, ctypes.c_size_t,
    ctypes.c_uint8, ctypes.c_uint8, _PP, _PL]
for name in ("uvl_uvl_to_featureide", "uvl_uvl_to_sxfm"):
    fn = getattr(lib, name)
    fn.restype = ctypes.c_int32
    fn.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_uint8, _PP, _PL]
for name in ("uvl_featureide_to_uvl", "uvl_sxfm_to_uvl"):
    fn = getattr(lib, name)
    fn.restype = ctypes.c_int32
    fn.argtypes = [ctypes.c_char_p, ctypes.c_size_t, _PP, _PL]
lib.uvl_smt_to_uvl.restype = ctypes.c_int32
lib.uvl_smt_to_uvl.argtypes = [ctypes.c_char_p, ctypes.c_size_t,
    ctypes.c_uint8, ctypes.c_uint8, _PP, _PL]

def _take(op, ol):
    text = ctypes.string_at(op, ol.value).decode()
    lib.uvl_free_buffer(op, ol.value)
    return text

def _call(fn, *args):
    op, ol = ctypes.POINTER(ctypes.c_char)(), ctypes.c_size_t()
    rc = fn(*args, ctypes.byref(op), ctypes.byref(ol))
    if rc != 0:
        raise RuntimeError(lib.uvl_last_error().decode())
    return _take(op, ol)

def run(src: bytes):
    """Exercises every allocating C-ABI entry point on one model:
    source->CNF, source->SMT, CNF->UVL and SMT->UVL recovery, and the
    FeatureIDE XML / SXFM writers and readers.
    Returns a JSON string."""
    try:
        nb = (ctypes.c_size_t * 7)()
        op, ol = ctypes.POINTER(ctypes.c_char)(), ctypes.c_size_t()
        rc = lib.uvl_source_to_cnf(src, len(src), 0, 0, 0,
            ctypes.byref(op), ctypes.byref(ol), nb)
        if rc != 0:
            raise RuntimeError("source_to_cnf: " + lib.uvl_last_error().decode())
        dimacs = _take(op, ol)

        smt = _call(lib.uvl_source_to_smt, src, len(src), 0)
        recovered = _call(lib.uvl_dimacs_to_uvl, dimacs.encode(), len(dimacs.encode()), 0, 0)
        from_smt = _call(lib.uvl_smt_to_uvl, smt.encode(), len(smt.encode()), 0, 0)
    except RuntimeError as e:
        return json.dumps({"error": str(e)})

    # UVL -> FeatureIDE XML / SXFM -> UVL. A model that mixes a group with
    # other children is refused by design; the message must reach Python.
    legacy = {}
    for fmt, write, read in (("featureide", lib.uvl_uvl_to_featureide, lib.uvl_featureide_to_uvl),
                             ("sxfm", lib.uvl_uvl_to_sxfm, lib.uvl_sxfm_to_uvl)):
        try:
            old = _call(write, src, len(src), 0)
            back = _call(read, old.encode(), len(old.encode()))
            legacy[fmt] = {"old_lines": len(old.splitlines()), "back_lines": len(back.splitlines())}
        except RuntimeError as e:
            legacy[fmt] = {"error": str(e)}

    return json.dumps({"cnf_lines": len(dimacs.splitlines()),
                       "smt_lines": len(smt.splitlines()),
                       "recovered_lines": len(recovered.splitlines()),
                       "from_smt_lines": len(from_smt.splitlines()),
                       "legacy": legacy})
`);

const results = [];
for (const m of models) {
  const name = path.basename(m);
  const detail = JSON.parse(py.runPython(
    `run(open(${JSON.stringify("/" + name)}, "rb").read())`,
  ));
  results.push({ name, ...detail });
}

console.log(JSON.stringify({ results }));
