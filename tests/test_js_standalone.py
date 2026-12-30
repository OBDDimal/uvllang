"""The standalone JS build (`zig build -Djs=true`): wasm32-freestanding
module + ES-module wrapper, exercised under plain Node (no Emscripten)."""

import functools
import glob
import http.server
import json
import os
import shutil
import subprocess
import threading

import pytest

from conftest import ROOT, require, unavailable
from test_featuremodel_formats import FEATUREIDE, SXFM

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
    for f in ("uvlparser.wasm", "uvlparser.mjs", "uvlparser.d.mts"):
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
const uvl = (await UvlParser.load(fs.readFileSync(%r))).value;
const src = "features\\n    R\\n        optional\\n            F cardinality [1..5]\\n                optional\\n                    A {P 2}\\nconstraints\\n    sum(P) >= 2\\n";
const run = (f) => { const r = f(); return r.ok ? { ok: String(r.value.dimacs ?? r.value).length } : { error: r.error.message }; };
console.log(JSON.stringify({
  noRisky: run(() => uvl.sourceToSmt(src)),
  risky: run(() => uvl.sourceToSmt(src, { risky: true })),
  limit: run(() => uvl.sourceToSmt(src, { risky: true, maxInstances: 3 })),
  limitNoRisky: run(() => uvl.sourceToSmt(src, { maxInstances: 30 })),
  cnfLimit: run(() => uvl.sourceToCnf(src, { conversion: true, risky: true, maxInstances: 3 })),
  afterLimit: run(() => uvl.sourceToCnf(src, { conversion: true, risky: true })),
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
    assert "is a number, not a Boolean" in res["bare"]["error"]
    assert "is declared twice" in res["duplicate"]["error"]


def test_js_load_returns_a_result(js_dir):
    script = f"""
import {{ UvlParser }} from {"file://" + os.path.join(js_dir, "uvlparser.mjs")!r};
const bad = await UvlParser.load(new Uint8Array([1, 2, 3]));
const missing = await UvlParser.load("/nonexistent/uvlparser.wasm");
console.log(JSON.stringify([bad, missing]));
"""
    r = subprocess.run(
        ["node", "--input-type=module"], input=script, capture_output=True, text=True
    )
    assert r.returncode == 0, r.stderr
    for res in json.loads(r.stdout.strip().splitlines()[-1]):
        assert not res["ok"] and res["error"]["code"] == "load_failed"
        assert res["error"]["message"]


def test_js_errors_name_the_problem(js_dir):
    script = f"""
import {{ UvlParser }} from {"file://" + os.path.join(js_dir, "uvlparser.mjs")!r};
const uvl = (await UvlParser.load({os.path.join(js_dir, "uvlparser.wasm")!r})).value;
const errors = [];
for (const src of [
  "features\\n    Root\\nconstraints\\n    Root => Missing\\n",
  "features\\n    Root\\n  bad\\n",
]) {{
  errors.push(uvl.sourceToCnf(src).error.message);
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
    assert syntax == "unexpected token near line 3"


_PAGE = """<!doctype html><meta charset=utf-8><body><script type="module">
import { UvlParser } from "./uvlparser.mjs";
const out = document.createElement("pre");
out.id = "result";
try {
  // fetch + WebAssembly.compileStreaming path (needs application/wasm).
  const uvl = (await UvlParser.load(new URL("./uvlparser.wasm", import.meta.url))).value;
  const src = "features\\n    Root\\n        mandatory\\n            A\\n        optional\\n            B\\n";
  const { dimacs } = uvl.sourceToCnf(src).value;
  out.textContent = JSON.stringify({ ok: true, dimacs, back: uvl.anyToUvl(dimacs).value });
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


_RESULTS = """
import { UvlParser } from %r;
const uvl = (await UvlParser.load(%r)).value;
const xml = (struct, rest = "") => `<featureModel><struct>${struct}</struct>${rest}</featureModel>`;
const rule = (f) => `<constraints><rule>${f}</rule></constraints>`;
console.log(JSON.stringify({
  unknown: uvl.featureideToUvl(xml('<feature name="R"/>', rule("<var>Q</var>"))),
  duplicate: uvl.featureideToUvl(xml('<and name="R"><feature name="a.b"/><feature name="a.b"/></and>')),
  malformed: uvl.featureideToUvl("<featureModel>\\n<struct>"),
  metadata: uvl.featureideToUvl(xml('<feature name="R" hidden="true"><description>d</description></feature>', "<comments><c>x</c></comments>")),
  skipped: uvl.sourceToCnf("features\\n    R\\nconstraints\\n    R > 1 | R\\n"),
  vector: uvl.sourceToSmt("features\\n    R {v [1, 2]}\\n"),
  writer: uvl.uvlToSxfm("features\\n    R {p 1}\\n"),
  option: uvl.sourceToCnf("features\\n    R\\n", { maxClauses: 1 }),
  clean: uvl.sourceToCnf("features\\n    R\\n"),
}));
"""


def test_js_results_and_warnings(js_dir):
    """Nothing is printed in wasm (printing there traps): errors are results
    and warnings are data."""
    script = _RESULTS % (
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
    codes = lambda name: [w["code"] for w in res[name]["warnings"]]
    assert codes("unknown") == ["dropped_constraint"]
    assert "unknown feature 'Q'" in res["unknown"]["warnings"][0]["message"]
    assert "constraints" not in res["unknown"]["value"]
    assert res["duplicate"]["error"]["code"] == "invalid_input"
    assert "duplicate feature name 'a.b'" in res["duplicate"]["error"]["message"]
    assert "malformed XML near line 2" in res["malformed"]["error"]["message"]
    assert codes("metadata") == ["dropped_metadata"] * 3
    assert codes("skipped") == ["dropped_constraint"]
    assert codes("vector") == ["unsupported_construct"]
    assert codes("writer") == ["dropped_attribute"]
    assert res["option"]["error"]["code"] == "invalid_option"
    assert res["clean"]["warnings"] == []


_CONVERT = """
import { UvlParser } from %r;
import fs from "fs";
const uvl = (await UvlParser.load(%r)).value;
const jobs = JSON.parse(fs.readFileSync(0, "utf8"));
console.log(JSON.stringify(jobs.map(([method, path]) => {
  const r = uvl[method](fs.readFileSync(path, "utf8"));
  return r.ok ? r.value : null;
})));
"""


def _in_wasm(js_dir, jobs):
    """[(method, input path)] -> the outputs, None where the call fails."""
    script = _CONVERT % (
        "file://" + os.path.join(js_dir, "uvlparser.mjs"),
        os.path.join(js_dir, "uvlparser.wasm"),
    )
    r = subprocess.run(
        ["node", "--input-type=module", "-e", script],
        input=json.dumps(jobs),
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert r.returncode == 0, r.stderr
    return json.loads(r.stdout)


def _natively(binary, src, out, *args):
    r = subprocess.run([binary, str(src), str(out), *args], capture_output=True)
    return out.read_text(encoding="utf-8") if r.returncode == 0 else None


def _fide(struct, rest=""):
    return f"<featureModel><struct>{struct}</struct>{rest}</featureModel>"


_BROKEN = [
    "<featureModel>",
    "<featureModel/>",
    _fide(""),
    _fide('<feature name="A"/><feature name="B"/>'),
    _fide('<and name="R"><feature name="A"/><feature name="A"/></and>'),
    _fide('<and name="R"/>', "<constraints><rule><var>Q</var></rule></constraints>"),
    _fide('<feature name="R"/>', "<constraints><rule><x/></rule><rule/></constraints>"),
    _fide(
        '<feature name="R"/>',
        "<constraints><rule><imp><var>R</var></imp></rule></constraints>",
    ),
    "<feature_model/>",
]


def test_js_converts_like_the_native_tools(js_dir, any2uvl_bin, uvl2old_bin, tmp_path):
    """The FeatureIDE/SXFM readers and writers give the same output in wasm as
    in the CLIs, and fail on the same inputs, over real models."""
    xml = sorted(glob.glob(os.path.join(ROOT, "tests", "data", "*", "*.xml")))
    assert xml
    hand = list(FEATUREIDE.values()) + list(SXFM.values()) + _BROKEN
    for i, text in enumerate(hand):
        path = tmp_path / f"hand{i}.xml"
        path.write_text(text, encoding="utf-8")
        xml.append(str(path))
    read = _in_wasm(js_dir, [["anyToUvl", p] for p in xml])
    models = []
    for i, (path, got) in enumerate(zip(xml, read)):
        native = _natively(any2uvl_bin, path, tmp_path / f"{i}.uvl")
        assert got == native, path
        if native is not None:
            models.append(tmp_path / f"{i}.uvl")
    assert len(models) < len(xml), "no input failed"
    for i, path in enumerate(
        sorted(glob.glob(os.path.join(ROOT, "examples", "*.uvl")))
    ):
        models.append(tmp_path / f"example{i}.uvl")
        shutil.copy(path, models[-1])
    for method, fmt in (("uvlToFeatureide", "featureide"), ("uvlToSxfm", "sxfm")):
        written = _in_wasm(js_dir, [[method, str(m)] for m in models])
        for model, got in zip(models, written):
            out = model.with_suffix("." + fmt)
            assert got == _natively(uvl2old_bin, model, out, "-f", fmt), model


_ALL_CONSTRUCTS = """namespace ns.sub

include
    Arithmetic.*
    Boolean.group-cardinality

features
    "My Root" {abstract, hidden, v [1, 2], n {a 1}, price 1.50, s 'x y'}
        optional
            String Label
            "A B" cardinality [2..3] {constraint "A B" => Label, constraints [Label | !"A B", Label]}
            "Dot.Net" {"v.x" 1}
        [1..*]
            Integer C
            D {w 2, abstract false}
        or
            E
        [0..1]
            F
        or
            G

constraints
    (E | G) & !(F => D) <=> "A B"
    E => (G => F)
    (E => G) => F
    !(D.w == 1) | D.w - (1 - 2) > 3 * (D.w + 1) / 2
    D.w - (C - D.w) == 4 - D.w + 1
    "My Root".price < 2
    sum(w) > 1 & avg(w, "My Root") < 5 & len(Label) == 2 & floor(D.w) != ceil(C)
    Label == 'a'
"""


def test_js_model_as_json(js_dir, tmp_path):
    every = tmp_path / "all.uvl"
    every.write_text(_ALL_CONSTRUCTS)
    models = [str(every), *sorted(glob.glob(os.path.join(ROOT, "examples", "*.uvl")))]
    r = subprocess.run(
        ["node", os.path.join(ROOT, "tests", "js_model.mjs"), js_dir, *models],
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert r.returncode == 0, r.stderr
    res = json.loads(r.stdout.strip().splitlines()[-1])
    assert res["failures"] == []

    assert res["variables"] == ["My R", "B", "C"]
    assert res["clauses"] == 4  # the tautology (B | !B) is left out
    model = res["model"]
    assert model["root"]["name"] == "My R"
    assert [g["kind"] for g in model["root"]["groups"]] == ["optional"]
    assert model["constraints"][0]["ast"] == {
        "op": "|",
        "args": [
            {"feature": "B"},
            {
                "op": "&",
                "args": [{"feature": "C"}, {"op": "!", "args": [{"feature": "B"}]}],
            },
        ],
    }

    assert "            D\n" in res["renamed"] and "D | C & !D" in res["renamed"]
    for name, message in (
        ("dangling", "refers to an unknown feature"),
        ("badName", "'a\"b' is not a UVL name"),
        ("badOp", "unknown operator 'xor'"),
        ("badKind", "unknown group kind 'some'"),
        ("injected", "namespace contains a line break"),
        ("noRoot", "root is missing"),
    ):
        assert not res[name]["ok"] and message in res[name]["error"]["message"], name
    # A feature of an imported model is a reference, a quoted dot is not.
    imported = res["imported"]["parsed"]
    features = imported["root"]["groups"][0]["features"]
    assert features[0]["reference"] == ["m", "F"] and features[1]["name"] == "m.F2"
    assert imported["constraints"][0]["ast"]["args"] == [
        {"reference": ["m", "F", "x"]},
        {"feature": "m.F2"},
    ]
    assert imported["imports"] == [{"name": "sub.model", "alias": "m"}]
    assert '            m.F\n            "m.F2"\n' in res["imported"]["written"]
    assert 'm.F.x => "m.F2"' in res["imported"]["written"]
    assert res["featureide"]["value"]["root"]["name"] == "R"
    assert [w["code"] for w in res["featureide"]["warnings"]] == ["dropped_constraint"]


_BOOLEAN_ONLY = """
import {{ UvlParser }} from {module!r};
const uvl = (await UvlParser.load({wasm!r}, {{ booleanOnly: true }})).value;
const head = "features\\n    R\\n        optional\\n            A\\n            B\\n";
const boolean = head + "constraints\\n    A => B\\n";
const above = {{
  comparison: head + "constraints\\n    A > 1\\n",
  attribute: "features\\n    R {{x 1}}\\nconstraints\\n    R.x > 0\\n",
  groupCardinality: "features\\n    R\\n        [1..2]\\n            A\\n            B\\n",
  featureCardinality: "features\\n    R\\n        optional\\n            A cardinality [0..3]\\n",
  constraintAttribute: "features\\n    R {{constraint R}}\\n",
}};
const xml = '<featureModel><struct><and name="R"><feature name="A"/></and></struct></featureModel>';
const model = uvl.parse(boolean).value;
model.constraints[0].ast = {{ op: ">", args: [{{ feature: "A" }}, {{ number: "1" }}] }};
console.log(JSON.stringify({{
  accepted: [uvl.parse(boolean), uvl.sourceToCnf(boolean), uvl.sourceToSmt(boolean), uvl.anyToUvl(boolean),
    uvl.parseFeatureide(xml), uvl.parse("features\\n    R {{x 1}}\\n")].map((r) => r.ok),
  rejected: Object.values(above).flatMap((src) => [uvl.parse(src), uvl.sourceToCnf(src), uvl.sourceToSmt(src),
    uvl.uvlToFeatureide(src), uvl.uvlToSxfm(src), uvl.anyToUvl(src)]).map((r) => r.error?.code),
  edited: uvl.toUvl(model).error,
}}));
"""


def test_js_boolean_only_gate(js_dir):
    script = _BOOLEAN_ONLY.format(
        module="file://" + os.path.join(js_dir, "uvlparser.mjs"),
        wasm=os.path.join(js_dir, "uvlparser.wasm"),
    )
    r = subprocess.run(
        ["node", "--input-type=module"], input=script, capture_output=True, text=True
    )
    assert r.returncode == 0, r.stderr
    res = json.loads(r.stdout)
    assert res["accepted"] == [True] * 6
    assert res["rejected"] == ["not_boolean"] * 30
    assert res["edited"]["code"] == "not_boolean"
    assert "'A > 1'" in res["edited"]["message"]
