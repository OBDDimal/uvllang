"""What the JS API gives an editor: child order, locations, the Boolean gate."""

import json
import os
import re
import shutil
import subprocess

import pytest

from conftest import ROOT, unavailable

_ORDER = """<featureModel><struct><and mandatory="true" name="R">
<feature name="X"/><feature name="Y"/><feature mandatory="true" name="Z"/><feature name="W"/>
</and></struct></featureModel>"""

_SXFM_ORDER = """<feature_model name="m"><feature_tree>
:r R(r)
\t:o X(x)
\t:o Y(y)
\t:m Z(z)
\t:o W(w)
</feature_tree><constraints>
c1:x or nope
</constraints></feature_model>"""


def js(expression, options="{}"):
    """Runs `expression`, a JS object literal over the parser `uvl`, in Node."""
    build = os.path.join(ROOT, "parser", "zig-out", "js")
    if not shutil.which("node") or not os.path.exists(
        os.path.join(build, "uvlparser.wasm")
    ):
        unavailable("no Node or JS build")
    script = (
        f"import {{ UvlParser }} from 'file://{build}/uvlparser.mjs';\n"
        f"const uvl = (await UvlParser.load('{build}/uvlparser.wasm', {options})).value;\n"
        f"console.log(JSON.stringify({expression}));\n"
    )
    r = subprocess.run(
        ["node", "--input-type=module"], input=script, capture_output=True, text=True
    )
    assert r.returncode == 0, r.stderr
    return json.loads(r.stdout)


def children(model):
    return [
        (g["kind"], f["name"]) for g in model["root"]["groups"] for f in g["features"]
    ]


@pytest.mark.parametrize(
    "call, source", [("parseFeatureide", _ORDER), ("parseSxfm", _SXFM_ORDER)]
)
def test_xml_readers_keep_the_child_order(call, source):
    res = js(f"uvl.{call}({json.dumps(source)})")
    assert children(res["value"]) == [
        ("optional", "X"),
        ("optional", "Y"),
        ("mandatory", "Z"),
        ("optional", "W"),
    ]


def test_locations_are_in_the_callers_text():
    featureide = (
        "<featureModel><struct>\n"
        '<and name="R">\n'
        '<feature name="A">\n'
        '<attribute name="n" type="long" value="x"/>\n'
        "</feature>\n"
        "</and></struct></featureModel>"
    )
    rule = (
        '<featureModel><struct><feature name="R"/></struct>\n<constraints>\n'
        "<rule><var>Nope</var></rule>\n</constraints></featureModel>"
    )
    # Unsatisfiable group in UVL text, and in UVL generated from SXFM.
    sxfm = (
        '<feature_model name="m"><feature_tree>\n:r R(r)\n\t:g [2,2]\n\t\t: A(a)\n'
        "</feature_tree></feature_model>"
    )
    res = js(
        f"""{{
      attribute: uvl.parseFeatureide({json.dumps(featureide)}).error,
      rule: uvl.parseFeatureide({json.dumps(rule)}).warnings,
      sxfm: uvl.parseSxfm({json.dumps(_SXFM_ORDER)}).warnings,
      generated: uvl.parseSxfm({json.dumps(sxfm)}).warnings,
      syntax: uvl.parse("features\\n    R\\n    !!\\n").error,
      unknown: uvl.parse("features\\n    R\\nconstraints\\n    Nope\\n").error,
      dropped: uvl.sourceToCnf('features\\n    R {{a 1}}\\nconstraints\\n    R.a > 0\\n').warnings,
      model: uvl.toUvl({{ root: {{ name: "R" }}, constraints: [{{ ast: {{ feature: "Nope" }} }}] }}).error,
    }}"""
    )
    assert (res["attribute"]["feature"], res["attribute"]["line"]) == ("A", 4)
    assert [(w["feature"], w["line"]) for w in res["rule"]] == [("Nope", 3)]
    assert [w["line"] for w in res["sxfm"]] == [8]
    assert res["generated"][0]["feature"] == "R"
    assert "line" not in res["generated"][0]
    assert res["syntax"]["line"] == 3
    assert res["unknown"]["line"] == 4
    assert res["dropped"][0]["line"] == 4
    assert "line" not in res["model"]


@pytest.mark.parametrize(
    "source, location",
    [
        ("imports\n    sub.M as m\nfeatures\n    R\n", {}),
        ("features\n    R\n        [1..1]\n            A\n", {"feature": "R"}),
        (
            "features\n    R\n        optional\n            A cardinality [2]\n",
            {"feature": "A"},
        ),
        (
            'features\n    R\n        optional\n            String "A.B"\n',
            {"feature": "A.B"},
        ),
        ("features\n    R {x 1}\nconstraints\n    R.x > 0\n", {"line": 4}),
    ],
)
def test_boolean_only(source, location):
    error = js(f"uvl.parse({json.dumps(source)}).error", "{ booleanOnly: true }")
    assert error["code"] == "not_boolean", error
    assert {k: v for k, v in error.items() if k in ("feature", "line")} == location


def test_boolean_only_allows_attributes_and_boolean_features():
    source = "features\n    R {cost 5}\n        optional\n            Boolean A\n"
    assert js(f"uvl.parse({json.dumps(source)}).ok", "{ booleanOnly: true }")


_WRONG = [
    "uvl.parse('features\\n    R\\nconstraints\\n    R => Q\\n')",
    "uvl.parse('features\\n    R\\n    !!\\n')",
    "uvl.parse('')",
    "uvl.sourceToCnf('nonsense')",
    "uvl.dimacsToUvl('nonsense')",
    "uvl.smtToUvl('(')",
    "uvl.featureideToUvl('<featureModel>')",
    "uvl.sxfmToUvl('<feature_model>')",
    "uvl.toUvl({})",
    "uvl.uvlToSxfm('features\\n    R\\n        or\\n            A\\n        optional\\n            B\\n')",
    "uvl.sourceToSmt('features\\n    R\\n        optional\\n            A cardinality [1..*]\\n')",
    "uvl.sourceToCnf('features\\n    R\\n        [1..1]\\n            A\\n', { conversion: true })",
]

# Names of the library's internals and of the command line tools.
_INTERNAL = re.compile(
    r"uvl_|any2uvl|uvl2|--[a-z]|README|[A-Z][a-z]+[A-Z][a-z]+(?![A-Za-z]*')|unreachable"
)


def test_messages_name_no_internals():
    results = js("[" + ", ".join(_WRONG) + "]")
    for call, res in zip(_WRONG, results):
        assert not res["ok"], call
        message = res["error"]["message"]
        assert message and not _INTERNAL.search(message), (call, message)
    warned = js(
        "uvl.sourceToCnf('features\\n    R\\n        [1..1]\\n            "
        "A cardinality [3]\\n').warnings"
    )
    assert warned
    for w in warned:
        assert not _INTERNAL.search(w["message"]), w


_TYPES = """import { UvlParser, sniffFormat } from "./uvlparser.mjs";
import type { Model, Result, Warning } from "./uvlparser.mjs";

const loaded = await UvlParser.load("uvlparser.wasm", { booleanOnly: true });
if (loaded.ok) {
  const uvl = loaded.value;
  const models: Result<Model>[] = [uvl.parse(""), uvl.parseFeatureide(""), uvl.parseSxfm("")];
  const texts: Result<string>[] = [
    uvl.toUvl({ root: { name: "R" } }), uvl.sourceToSmt(""), uvl.dimacsToUvl(""),
    uvl.smtToUvl(""), uvl.featureideToUvl(""), uvl.sxfmToUvl(""),
    uvl.uvlToFeatureide(""), uvl.uvlToSxfm(""), uvl.anyToUvl(""),
  ];
  const cnf = uvl.sourceToCnf("", { simplify: true });
  if (cnf.ok) {
    const names: string[] = cnf.value.variables;
    const warnings: Warning[] = cnf.warnings;
  } else {
    const code: string = cnf.error.code;
    const at: [string?, number?] = [cnf.error.feature, cnf.error.line];
  }
}
const format: string = sniffFormat("");
"""


def test_typescript_declarations(tmp_path):
    tsc = shutil.which("tsc")
    if not tsc:
        pytest.skip("no tsc")
    for name in ("uvlparser.mjs", "uvlparser.d.mts"):
        shutil.copy(os.path.join(ROOT, "parser", "js", name), tmp_path)
    (tmp_path / "use.mts").write_text(_TYPES)
    r = subprocess.run(
        [tsc, "--strict", "--noEmit", "--target", "es2022", "--module", "nodenext",
         "--lib", "es2022,dom", "use.mts"],
        cwd=tmp_path, capture_output=True, text=True,
    )  # fmt: skip
    assert r.returncode == 0, r.stdout


def sxfm(tree):
    return f'<feature_model name="m"><feature_tree>\n{tree}\n</feature_tree></feature_model>'


@pytest.mark.parametrize(
    "call, source, said, line",
    [
        ("sxfmToUvl", sxfm(":r R\n\t:g [1,1]\n\t\t:o A"), "inside a ':g' group", 4),
        ("sxfmToUvl", sxfm(":r R\n\t: A"), "not directly under a ':g' group", 3),
        ("sxfmToUvl", sxfm(":r R\n\t:g oops"), "group cardinality", 3),
        ("sxfmToUvl", sxfm(":r R\n\t:x A"), "is not an SXFM line", 3),
        ("sxfmToUvl", "<feature_model/>", "no <feature_tree>", None),
        ("sxfmToUvl", sxfm(""), "no ':r' root", None),
        ("featureideToUvl", "<featureModel/>", "no <struct>", None),
        (
            "featureideToUvl",
            "<featureModel><struct/></featureModel>",
            "no feature",
            None,
        ),
        (
            "featureideToUvl",
            "<featureModel><struct>\n<and/></struct></featureModel>",
            "no `name`",
            2,
        ),
    ],
)
def test_unreadable_input_says_what_is_wrong(call, source, said, line):
    error = js(f"uvl.{call}({json.dumps(source)}).error")
    assert said in error["message"], error
    assert error.get("line") == line, error
