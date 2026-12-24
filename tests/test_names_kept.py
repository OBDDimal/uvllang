"""Names, keys and values survive the converters unchanged."""

import os
import subprocess

import pytest

from conftest import ROOT, unavailable

BIN = os.path.join(ROOT, "parser", "zig-out", "bin")


def run(tool, *args):
    path = os.path.join(BIN, tool)
    if not os.path.exists(path):
        unavailable(f"{tool} not built")
    r = subprocess.run([path, *map(str, args)], capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    return r


def through_smt(tmp_path, source):
    (tmp_path / "m.uvl").write_text(source)
    run("uvl2smt", tmp_path / "m.uvl", tmp_path / "m.smt2")
    run("any2uvl", tmp_path / "m.smt2", tmp_path / "back.uvl")
    run("uvl2smt", tmp_path / "back.uvl", tmp_path / "back.smt2")
    return (tmp_path / "back.uvl").read_text()


def test_smt_keeps_names_that_end_in_val(tmp_path):
    back = through_smt(
        tmp_path,
        'features\n    R {max_val 3}\n        optional\n            "my x_val"\n'
        "            Integer n\nconstraints\n"
        '    "my x_val" | n > 2\n    R.max_val > n\n',
    )
    assert '"my x_val" |' in back and "R.max_val" in back
    assert "Integer n" in back


@pytest.mark.parametrize("name", ["A-B", "1x", "sum", "constraint", "a b", "a.b"])
def test_dimacs_recovery_quotes_what_is_not_a_bare_name(tmp_path, name):
    (tmp_path / "m.dimacs").write_text(f"c 1 R\nc 2 {name}\np cnf 2 2\n1 0\n-2 1 0\n")
    run("any2uvl", tmp_path / "m.dimacs", tmp_path / "m.uvl")
    assert f'"{name}"' in (tmp_path / "m.uvl").read_text()
    run("uvl2cnf", tmp_path / "m.uvl", tmp_path / "back.dimacs")


def test_featureide_attribute_keys_are_kept(tmp_path):
    keys = ["sum", "constraint", "v.x", "v_x", "with space"]
    attributes = "".join(
        f'<attribute name="{k}" type="long" value="{i}"/>' for i, k in enumerate(keys)
    )
    (tmp_path / "m.xml").write_text(
        f'<featureModel><struct><and name="R">{attributes}'
        '<feature name="A"/></and></struct></featureModel>'
    )
    run("any2uvl", tmp_path / "m.xml", tmp_path / "m.uvl")
    uvl = (tmp_path / "m.uvl").read_text()
    assert '{"sum" 0, "constraint" 1, "v.x" 2, v_x 3, "with space" 4}' in uvl
    run("uvl2cnf", tmp_path / "m.uvl", tmp_path / "m.dimacs")
    run("uvl2old", tmp_path / "m.uvl", tmp_path / "back.xml")
    back = (tmp_path / "back.xml").read_text()
    assert all(f'key="{k}"' in back for k in keys)


_JS = """
import {{ UvlParser }} from {module!r};
const uvl = (await UvlParser.load({wasm!r})).value;
const trip = (src) => {{
  const model = uvl.parse(src);
  const text = uvl.toUvl(model.value);
  return {{ model: model.value, text, again: uvl.parse(text.value).value }};
}};
console.log(JSON.stringify({{
  strings: trip('features\\n    R {{s "x"}}\\nconstraints\\n    R.s == ""\\n'),
  scoped: trip('features\\n    R\\n        optional\\n            imp.F {{w 1}}\\nconstraints\\n    sum(w, imp.F) > 0\\n'),
  unsatisfiable: uvl.parse("features\\n    R\\n        [2..2]\\n            A\\n").warnings,
  unsat: uvl.sourceToCnf("features\\n    R\\nconstraints\\n    !R\\n", {{ simplify: true }}).warnings,
  nulls: [uvl.sourceToCnf("features\\n    R\\n", null).ok, uvl.anyToUvl(undefined).ok],
}}));
"""


def test_js_review_fixes(tmp_path):
    import json
    import shutil

    js = os.path.join(ROOT, "parser", "zig-out", "js")
    if not shutil.which("node") or not os.path.exists(
        os.path.join(js, "uvlparser.wasm")
    ):
        unavailable("no Node or JS build")
    script = _JS.format(
        module="file://" + os.path.join(js, "uvlparser.mjs"),
        wasm=os.path.join(js, "uvlparser.wasm"),
    )
    r = subprocess.run(
        ["node", "--input-type=module"], input=script, capture_output=True, text=True
    )
    assert r.returncode == 0, r.stderr
    res = json.loads(r.stdout)
    assert '"string": ""' in json.dumps(res["strings"]["model"])
    assert res["strings"]["text"]["value"].strip().endswith("R.s == ''")
    assert res["scoped"]["text"]["ok"]
    assert "sum(w, imp.F)" in res["scoped"]["text"]["value"]
    assert [w["code"] for w in res["unsatisfiable"]] == ["unsatisfiable_group"]
    assert "unsatisfiable" in [w["code"] for w in res["unsat"]]
    assert res["nulls"] == [True, False]


def featureide(tmp_path, type_name, value):
    (tmp_path / "v.xml").write_text(
        '<featureModel><struct><and name="R">'
        f'<attribute name="note" type="{type_name}" value="{value}"/>'
        '<feature name="A"/></and></struct></featureModel>'
    )
    return subprocess.run(
        [os.path.join(BIN, "any2uvl"), tmp_path / "v.xml", tmp_path / "v.uvl"],
        capture_output=True,
        text=True,
    )


@pytest.mark.parametrize(
    "value, written",
    [
        ("plain", "'plain'"),
        ("driver&apos;s side", '"driver\'s side"'),
        ("say &quot;hi&quot;", "'say \"hi\"'"),
    ],
)
def test_featureide_string_values_are_kept(tmp_path, value, written):
    assert featureide(tmp_path, "string", value).returncode == 0
    assert f"note {written}" in (tmp_path / "v.uvl").read_text()
    run("uvl2old", tmp_path / "v.uvl", tmp_path / "back.xml")
    run("any2uvl", tmp_path / "back.xml", tmp_path / "again.uvl")
    assert f"note {written}" in (tmp_path / "again.uvl").read_text()
    run("uvl2smt", tmp_path / "v.uvl", tmp_path / "v.smt2")
    run("any2uvl", tmp_path / "v.smt2", tmp_path / "smt.uvl")
    assert f"note {written}" in (tmp_path / "smt.uvl").read_text()


@pytest.mark.parametrize(
    "type_name, value",
    [
        ("long", "12 EUR"),
        ("boolean", "yes"),
        ("string", "a&#10;b"),
        ("string", "&apos;&quot;"),
    ],
)
def test_featureide_values_uvl_cannot_hold_are_errors(tmp_path, type_name, value):
    r = featureide(tmp_path, type_name, value)
    assert r.returncode != 0
    assert "attribute 'note' has the value" in r.stderr
