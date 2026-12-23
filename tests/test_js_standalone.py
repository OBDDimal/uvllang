"""The standalone JS build (`zig build -Djs=true`): wasm32-freestanding
module + ES-module wrapper, exercised under plain Node (no Emscripten)."""

import functools
import http.server
import json
import os
import shutil
import subprocess
import threading

import pytest

from conftest import ROOT, require, unavailable

SCRIPT = os.path.join(ROOT, "tests", "js_standalone.mjs")

_XML = """<?xml version="1.0" encoding="UTF-8"?>
<featureModel><struct><and mandatory="true" name="Root">
<feature mandatory="true" name="A"/><alt name="G"><feature name="X"/><feature name="Y"/></alt>
</and></struct><constraints><rule><imp><var>X</var><var>A</var></imp></rule></constraints></featureModel>
"""


@pytest.fixture(scope="module")
def js_dir(isolated_build):
    require("node")
    out = isolated_build("-Djs=true") / "js"
    for f in ("uvlparser.wasm", "uvlparser.mjs", "uvlparser.d.ts"):
        assert (out / f).exists(), f"-Djs=true did not install {f}"
    return str(out)


def test_wasm_is_freestanding_with_no_imports(js_dir):
    """No Emscripten/WASI glue: the module must instantiate with an empty
    import object."""
    script = f"""
import fs from "fs";
const m = await WebAssembly.compile(fs.readFileSync({os.path.join(js_dir, 'uvlparser.wasm')!r}));
console.log(JSON.stringify([WebAssembly.Module.imports(m).length,
  WebAssembly.Module.exports(m).map(e => e.name).filter(n => n.startsWith("uvl_"))]));
"""
    r = subprocess.run(
        ["node", "--input-type=module"], input=script, capture_output=True, text=True
    )
    assert r.returncode == 0, r.stderr
    n_imports, exports = json.loads(r.stdout.strip().splitlines()[-1])
    assert n_imports == 0
    assert {
        "uvl_alloc",
        "uvl_free_buffer",
        "uvl_source_to_cnf",
        "uvl_featureide_to_uvl",
        "uvl_sxfm_to_uvl",
        "uvl_uvl_to_featureide",
        "uvl_uvl_to_sxfm",
    } <= set(exports)


def test_js_pipeline_end_to_end(js_dir, tmp_path):
    xml = tmp_path / "m.xml"
    xml.write_text(_XML)
    model = os.path.join(ROOT, "examples", "eshop.uvl")
    r = subprocess.run(
        ["node", SCRIPT, js_dir, model, str(xml)],
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert r.returncode == 0, r.stderr
    res = json.loads(r.stdout.strip().splitlines()[-1])
    assert res["cnfLines"] > 10 and res["smtLines"] > 10
    assert res["fromDimacs"].startswith("features") and res["fromSmt"].startswith(
        "features"
    )
    assert "alternative" in res["fromXml"] and "X => A" in res["fromXml"]
    assert res["toXml"].startswith("<?xml") and "<featureModel>" in res["toXml"]
    assert res["toSxfm"].startswith("<feature_model")
    assert res["viaXmlFeatures"] > 10 and res["viaSxfmFeatures"] > 10
    assert res["error"]
    assert res["formats"] == ["dimacs", "smt", "featureide", "uvl"]


_LIMITS = """
import { UvlParser } from %r;
import fs from "fs";
const uvl = await UvlParser.load(fs.readFileSync(%r));
const src = "features\\n    R\\n        optional\\n            F cardinality [1..5]\\n                optional\\n                    A {P 2}\\nconstraints\\n    sum(P) >= 2\\n";
const run = (f) => { try { return { ok: String(f()).length }; } catch (e) { return { error: String(e.message) }; } };
console.log(JSON.stringify({
  noRisky: run(() => uvl.sourceToSmt(src)),
  risky: run(() => uvl.sourceToSmt(src, { risky: true })),
  limit: run(() => uvl.sourceToSmt(src, { risky: true, maxInstances: 3 })),
  limitNoRisky: run(() => uvl.sourceToSmt(src, { maxInstances: 30 })),
  cnfLimit: run(() => uvl.sourceToCnf(src, { conversion: true, risky: true, maxInstances: 3 }).dimacs),
  afterLimit: run(() => uvl.sourceToCnf(src, { conversion: true, risky: true }).dimacs),
  bare: run(() => uvl.sourceToSmt("features\\n    R {n 1}\\nconstraints\\n    R.n + 1\\n")),
  duplicate: run(() => uvl.sourceToSmt('features\\n    R\\n        optional\\n            F\\n            "F"\\n')),
}));
"""


def test_js_risky_and_limits(js_dir):
    script = _LIMITS % (
        "file://" + os.path.join(js_dir, "uvlparser.mjs"),
        os.path.join(js_dir, "uvlparser.wasm"),
    )
    r = subprocess.run(
        ["node", "--input-type=module"],
        input=script,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert r.returncode == 0, r.stderr
    res = json.loads(r.stdout.strip().splitlines()[-1])
    assert "risky" in res["noRisky"]["error"]
    assert res["risky"]["ok"] > 100
    assert "feature cardinality expands" in res["limit"]["error"]
    assert "risky" in res["limitNoRisky"]["error"]
    assert "feature cardinality expands" in res["cnfLimit"]["error"]
    assert res["afterLimit"]["ok"] > 0  # the limit of one call does not stay
    assert "NotBoolean" in res["bare"]["error"]
    assert "is a number, not a Boolean" in res["bare"]["error"]
    assert "DuplicateFeature" in res["duplicate"]["error"]
    assert "is declared twice" in res["duplicate"]["error"]


def test_js_errors_name_the_problem(js_dir):
    script = f"""
import {{ UvlParser }} from {"file://" + os.path.join(js_dir, "uvlparser.mjs")!r};
const uvl = await UvlParser.load({os.path.join(js_dir, "uvlparser.wasm")!r});
const errors = [];
for (const src of [
  "features\\n    Root\\nconstraints\\n    Root => Missing\\n",
  "features\\n    Root\\n  bad\\n",
]) {{
  try {{ uvl.sourceToCnf(src); }} catch (e) {{ errors.push(e.message); }}
}}
console.log(JSON.stringify(errors));
"""
    r = subprocess.run(
        ["node", "--input-type=module"], input=script, capture_output=True, text=True
    )
    assert r.returncode == 0, r.stderr
    unknown, syntax = json.loads(r.stdout.strip().splitlines()[-1])
    assert (
        "line 4: constraint 'Root => Missing' refers to an unknown feature" in unknown
    )
    assert "UnexpectedToken near line 3" in syntax


_PAGE = """<!doctype html><meta charset=utf-8><body><script type="module">
import { UvlParser } from "./uvlparser.mjs";
const out = document.createElement("pre");
out.id = "result";
try {
  // fetch + WebAssembly.compileStreaming path (needs application/wasm).
  const uvl = await UvlParser.load(new URL("./uvlparser.wasm", import.meta.url));
  const src = "features\\n    Root\\n        mandatory\\n            A\\n        optional\\n            B\\n";
  const { dimacs } = uvl.sourceToCnf(src);
  out.textContent = JSON.stringify({ ok: true, dimacs, back: uvl.anyToUvl(dimacs) });
} catch (e) {
  out.textContent = JSON.stringify({ ok: false, error: String(e) });
}
document.body.append(out);
</script>
"""


class _Quiet(http.server.SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


def test_runs_in_a_real_browser(js_dir, tmp_path):
    """Loads the wrapper in headless Chromium/Chrome over HTTP -- the real
    fetch/compileStreaming path, not Node's fs shortcut."""
    browser = next(
        (
            b
            for b in ("chromium", "google-chrome", "google-chrome-stable", "chrome")
            if shutil.which(b)
        ),
        None,
    )
    if browser is None:
        unavailable("no Chromium/Chrome available")
    site = tmp_path / "site"
    shutil.copytree(js_dir, site)
    (site / "index.html").write_text(_PAGE)

    server = http.server.ThreadingHTTPServer(
        ("127.0.0.1", 0), functools.partial(_Quiet, directory=str(site))
    )
    threading.Thread(target=server.serve_forever, daemon=True).start()
    try:
        r = subprocess.run(
            [
                browser,
                "--headless=new",
                "--disable-gpu",
                "--no-sandbox",
                f"--user-data-dir={tmp_path / 'profile'}",
                "--virtual-time-budget=15000",
                "--dump-dom",
                f"http://127.0.0.1:{server.server_port}/index.html",
            ],
            capture_output=True,
            text=True,
            timeout=120,
        )
    finally:
        server.shutdown()
    assert r.returncode == 0, r.stderr
    import html
    import re

    m = re.search(r'<pre id="result">(.*?)</pre>', r.stdout, re.S)
    assert m, r.stdout[-500:]
    res = json.loads(html.unescape(m.group(1)))
    assert res["ok"], res
    assert "p cnf" in res["dimacs"] and res["back"].startswith("features")
