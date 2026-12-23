// Installs the built Pyodide wheel into a real Pyodide runtime and runs the
// bundled library through `uvllang._zig`.
// Usage: node pyodide_wheel.mjs <pyodide-dist-dir> <uvllang-wheel>
// Prints one JSON line with the results.
import fs from "fs";
import path from "path";

const [, , distDir, wheelPath] = process.argv;
const { loadPyodide } = await import(path.join(distDir, "pyodide.mjs"));
const py = await loadPyodide({ indexURL: distDir });

const wheel = path.basename(wheelPath);
py.FS.writeFile("/" + wheel, fs.readFileSync(wheelPath));
await py.loadPackage("micropip");
await py.runPythonAsync(`
import micropip
await micropip.install("emfs:/${wheel}", deps=False)
`);

const result = py.runPython(`
import json
from uvllang import _zig

model = "features\\n    Root\\n        optional\\n            P cardinality [0..2]\\n"
out = {}
try:
    _zig.source_to_smt(model)
except ValueError as e:
    out["risky_refused"] = "risky" in str(e)
out["clones"] = "P@2" in _zig.source_to_smt(model, None, True)
try:
    _zig.source_to_smt(model, None, True, (0, 2))
except ValueError as e:
    out["limit"] = "max-instances" in str(e)
non_boolean, dimacs = _zig.parse_source_to_cnf("features\\n    Root\\n        optional\\n            A\\n")
out["dimacs_lines"] = len(dimacs.decode().splitlines())
out["featureide"] = "<featureModel" in _zig.uvl_to_featureide(model, True, True)
json.dumps(out)
`);
console.log(result);
