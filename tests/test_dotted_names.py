"""A quoted name may contain dots: `"A.B"` is one feature, `A.B` the attribute
`B` of `A` (or a name from an import). Upstream UVL rejects the former."""

import subprocess

import pytest

from uvllang import UVL

MODEL = """features
    Shop
        optional
            "Authorize.Net" {price 2, "v.x" 3}
            Authorize {Net 5}
            Integer "a.b c"
        alternative
            "Ver.1.0" {w 1}
            "Ver.2.0" {w 2}

constraints
    "Authorize.Net" => Authorize
    "Authorize.Net".price > Authorize.Net
    "a.b c" > 1 | "Ver.1.0"
    sum(w, "Ver.1.0") < 3
"""

NAMES = {'"Authorize.Net"', '"Ver.1.0"', '"Ver.2.0"', '"a.b c"', "Authorize", "Shop"}


def _run(binary, text, tmp_path, name, *args):
    src, out = tmp_path / name, tmp_path / (name + ".out")
    src.write_text(text)
    r = subprocess.run(
        [binary, str(src), str(out), *args], capture_output=True, text=True
    )
    assert r.returncode == 0, r.stderr
    return out.read_text()


@pytest.mark.parametrize("backend", ["zig", "lark", "antlr"])
def test_every_backend_reads_dotted_names(backend):
    model = UVL(from_str=MODEL, backend=backend, drop_non_boolean=True)
    assert set(model.features) == NAMES
    reference = UVL(from_str=MODEL, drop_non_boolean=True)
    assert model.to_cnf().clauses == reference.to_cnf().clauses


def test_smt_round_trip_keeps_dotted_names_apart(uvl2smt_bin, any2uvl_bin, tmp_path):
    """The attribute `Net` of `Authorize` and the feature `"Authorize.Net"` are
    different symbols."""
    smt = _run(uvl2smt_bin, MODEL, tmp_path, "m.uvl")
    assert '(declare-const |"Authorize.Net"| Bool)' in smt
    assert "(declare-const Authorize.Net Int)" in smt
    back = _run(any2uvl_bin, smt, tmp_path, "m.smt2")
    assert '"Authorize.Net" {price 2, "v.x" 3}' in back
    assert "Authorize {Net 5}" in back
    assert '"Authorize.Net".price > Authorize.Net' in back
    assert '"a.b c" > 1' in back


@pytest.mark.parametrize("fmt", ["featureide", "sxfm"])
def test_legacy_formats_keep_dotted_names(uvl2old_bin, any2uvl_bin, tmp_path, fmt):
    plain = 'features\n    R\n        optional\n            "A.B"\n            C\n\nconstraints\n    "A.B" => C\n'
    written = _run(uvl2old_bin, plain, tmp_path, "m.uvl", "-f", fmt)
    back = _run(any2uvl_bin, written, tmp_path, "m." + fmt)
    assert '"A.B"' in back and "A_B" not in back


def test_dimacs_names_with_dots_become_features(any2uvl_bin, tmp_path):
    dimacs = "c 1 Root\nc 2 Authorize.Net\np cnf 2 2\n1 0\n-2 1 0\n"
    assert '"Authorize.Net"' in _run(any2uvl_bin, dimacs, tmp_path, "m.dimacs")


@pytest.mark.parametrize("bad", ["a&quot;b", "a&#10;b"])
def test_names_uvl_cannot_hold_are_errors(any2uvl_bin, tmp_path, bad):
    xml = f'<featureModel><struct><and name="R"><feature name="{bad}"/></and></struct></featureModel>'
    src = tmp_path / "m.xml"
    src.write_text(xml)
    r = subprocess.run(
        [any2uvl_bin, str(src), str(tmp_path / "out.uvl")],
        capture_output=True,
        text=True,
    )
    assert r.returncode != 0 and "is not a UVL name" in r.stderr
