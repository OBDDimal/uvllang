"""FeatureIDE XML and SXFM <-> UVL (`any2uvl` reads them, `uvl2old` writes them).

Correctness is checked by round trips, compared by DIMACS equivalence (mutual
clause entailment, as in test_recovery_quality.py): model -> any2uvl ->
uvl2old -> any2uvl, for both target formats. That runs on small hand-written
models and on real ones (tests/data/, see its README): FeatureIDE's example
projects and the SoftVarE benchmark, whose "XML" files are mostly SXFM.
"""

import glob
import os
import pathlib
import re
import subprocess

import pytest
from pysat.solvers import Glucose3

from conftest import ROOT
from uvllang import UVL, _zig
from uvllang.uvl import _sniff_format

DATA = os.path.join(ROOT, "tests", "data")
FIDE_FILES = sorted(glob.glob(os.path.join(DATA, "featureide_examples", "*.xml")))
BENCH_FILES = sorted(glob.glob(os.path.join(DATA, "benchmark", "*.xml")))


def sniff_file(path):
    with open(path, encoding="utf-8") as f:
        return _sniff_format(f.read())


REAL_FIDE = FIDE_FILES + [p for p in BENCH_FILES if sniff_file(p) == "featureide"]
REAL_SXFM = [p for p in BENCH_FILES if sniff_file(p) == "sxfm"]

# --------------------------------------------------------------------------
# Hand-written models
# --------------------------------------------------------------------------

FEATUREIDE = {
    "car": """<?xml version="1.0" encoding="UTF-8" standalone="no"?>
<featureModel>
  <struct>
    <and abstract="true" mandatory="true" name="Car">
      <feature mandatory="true" name="Body"/>
      <or name="Ports"><feature name="USB"/><feature name="CD"/></or>
      <alt mandatory="true" name="Gearbox">
        <feature name="Manual"/><feature name="Automatic"/>
      </alt>
      <and name="Extras"><feature mandatory="true" name="Roof"/><feature name="Tow"/></and>
    </and>
  </struct>
  <constraints>
    <rule><imp><var>USB</var><var>Manual</var></imp></rule>
    <rule><not><conj><var>CD</var><var>Automatic</var></conj></not></rule>
    <rule><eq><var>Tow</var><disj><var>Roof</var><var>CD</var></disj></eq></rule>
    <rule><atmost1><var>Tow</var><var>USB</var><var>Manual</var></atmost1></rule>
  </constraints>
</featureModel>
""",
    "awkward-names": """<featureModel><struct><and name="Root" mandatory="true">
  <feature name="Radio &amp; TV"/><feature name="or"/><feature name="3D"/><feature name="Authorize.Net"/>
</and></struct><constraints>
  <rule><imp><var>Radio &amp; TV</var><var>or</var></imp></rule>
  <rule><imp><var>Authorize.Net</var><var>3D</var></imp></rule>
</constraints></featureModel>
""",
}

# `\t` indentation, as S.P.L.O.T. writes it.
SXFM = {
    "car": """<feature_model name="Car">
<feature_tree>
:r Car(_r)
\t:m Body(_b)
\t:o Ports(_p)
\t\t:g (_p_1) [1,*]
\t\t\t: USB(_u)
\t\t\t: CD(_c)
\t:m Gearbox(_g)
\t\t:g [1,1]
\t\t\t: Manual(_m)
\t\t\t: Automatic(_a)
\t:o Extras(_e)
\t\t:g [2,3]
\t\t\t: Roof(_ro)
\t\t\t\t:o Rails(_ra)
\t\t\t: Tow(_t)
\t\t\t: Hitch(_h)
</feature_tree>
<constraints>
constraint_1:~_u or _m
constraint_2:~_c or ~_a
constraint_3:_b
</constraints>
</feature_model>
""",
    # A one-member [1,1] group means that member is mandatory (a group's lower bound 1 forces it).
    "single-member-group": """<feature_model name="Single">
<feature_tree>
:r Root(_r)
\t:m Sides(_s)
\t\t:g [1,1]
\t\t\t: Duplex(_d)
</feature_tree>
<constraints>
</constraints>
</feature_model>
""",
    # Real SPLOT models sometimes omit IDs.
    "missing-ids": """<feature_model name="Ids">
<feature_tree>
:r Root (_r)
\t:m Left (_l)
\t\t:g [1,1]
\t\t\t: Same (_s1)
\t\t\t: Other (_o)
\t:m Right (_rt)
\t\t:g [1,*]
\t\t\t: Third (_s2)
\t\t\t: No ID
</feature_tree>
<constraints>
c1:~_s1 or _s2
c2:~_s2 or No ID
</constraints>
</feature_model>
""",
}


# What each hand-written model must convert to, checked by eye against its
# source above. The round trips would not notice a reader and a writer that
# make the same mistake; these do.
EXPECTED_UVL = {
    (
        "featureide",
        "car",
    ): """\
features
    Car {abstract}
        mandatory
            Body
        optional
            Ports
                or
                    USB
                    CD
        mandatory
            Gearbox
                alternative
                    Manual
                    Automatic
        optional
            Extras
                mandatory
                    Roof
                optional
                    Tow

constraints
    USB => Manual
    !(CD & Automatic)
    Tow <=> (Roof | CD)
    !(Tow & USB) & !(Tow & Manual) & !(USB & Manual)
""",
    (
        "featureide",
        "awkward-names",
    ): """\
features
    Root
        optional
            "Radio & TV"
            "or"
            "3D"
            "Authorize.Net"

constraints
    "Radio & TV" => "or"
    "Authorize.Net" => "3D"
""",
    (
        "sxfm",
        "car",
    ): """\
features
    Car
        mandatory
            Body
        optional
            Ports
                or
                    USB
                    CD
        mandatory
            Gearbox
                alternative
                    Manual
                    Automatic
        optional
            Extras
                [2..3]
                    Roof
                        optional
                            Rails
                    Tow
                    Hitch

constraints
    !USB | Manual
    !CD | !Automatic
    Body
""",
    (
        "sxfm",
        "single-member-group",
    ): """\
features
    Root
        mandatory
            Sides
                alternative
                    Duplex
""",
    (
        "sxfm",
        "missing-ids",
    ): """\
features
    Root
        mandatory
            Left
                alternative
                    Same
                    Other
            Right
                or
                    Third
                    "No ID"

constraints
    !Same | Third
    !Third | "No ID"
""",
}


# --------------------------------------------------------------------------
# Comparing two UVL models
# --------------------------------------------------------------------------


def uvl_cnf(path, tmp_path):
    """({var: name}, clauses) of `path`'s CNF, group cardinalities enforced."""
    dimacs = tmp_path / "cnf.dimacs"
    UVL(from_file=str(path), conversion=True, risky=True).to_dimacs(str(dimacs))
    names, clauses = {}, []
    for line in dimacs.read_text().splitlines():
        if line.startswith("c "):
            _, i, *n = line.split(" ")
            names[int(i)] = " ".join(n).strip().strip('"')
        elif line and line[0] not in "pc":
            clauses.append([int(x) for x in line.split()][:-1])
    return names, clauses


def _entails(solver, clause):
    return not solver.solve(assumptions=[-l for l in clause])


def attributes(path):
    """Feature attributes, ignoring the quote style of strings and the
    abstract flag (`{abstract true}` and `{abstract}` are the same)."""
    return {
        f: {
            k: v.strip("'\"") if isinstance(v, str) else v
            for k, v in a.items()
            if k != "abstract"
        }
        for f, a in UVL(from_file=str(path)).feature_attributes.items()
        if any(k != "abstract" for k in a)
    }


def assert_equivalent(path_a, path_b, tmp_path):
    """Two UVL files have equivalent CNFs over the same features."""
    (na, ca), (nb, cb) = uvl_cnf(path_a, tmp_path), uvl_cnf(path_b, tmp_path)
    ia, ib = {n: i for i, n in na.items()}, {n: i for i, n in nb.items()}
    assert set(ia) == set(ib), f"features differ: {sorted(set(ia) ^ set(ib))[:5]}"

    def mapped(clauses, names, target):
        return [
            [(1 if l > 0 else -1) * target[names[abs(l)]] for l in c]
            for c in clauses
            if all(names[abs(l)] in target for l in c)
        ]

    with Glucose3(bootstrap_with=cb) as sb:
        for c in mapped(ca, na, ib):
            assert _entails(sb, c)
    with Glucose3(bootstrap_with=ca) as sa:
        for c in mapped(cb, nb, ia):
            assert _entails(sa, c)


# --------------------------------------------------------------------------
# Fixtures
# --------------------------------------------------------------------------


@pytest.fixture
def any2uvl(any2uvl_bin, tmp_path):
    """any2uvl(text_or_path) -> path of the converted UVL file. Hand-written
    models get a misleading extension: the format is sniffed from content."""
    counter = iter(range(10_000))

    def run(src):
        n = next(counter)
        if not os.path.exists(str(src)) or "\n" in str(src):
            p = tmp_path / f"in{n}.weirdext"
            p.write_text(src, encoding="utf-8")
            src = p
        out = tmp_path / f"out{n}.uvl"
        r = subprocess.run(
            [any2uvl_bin, str(src), str(out)], capture_output=True, text=True
        )
        assert r.returncode == 0, r.stderr
        return out

    return run


@pytest.fixture
def uvl2old(uvl2old_bin, tmp_path):
    """uvl2old(uvl_path, fmt) -> path of the written FeatureIDE XML / SXFM file."""

    def run(uvl_path, fmt, *extra):
        out = tmp_path / (
            os.path.basename(str(uvl_path))
            + (".xml" if fmt == "featureide" else ".sxfm")
        )
        r = subprocess.run(
            [uvl2old_bin, str(uvl_path), str(out), "-f", fmt, *extra],
            capture_output=True,
            text=True,
        )
        assert r.returncode == 0, r.stderr
        return out

    return run


def _id(path):
    return os.path.basename(path)


# --------------------------------------------------------------------------
# any2uvl: reading
# --------------------------------------------------------------------------


def test_real_data_is_present():
    assert len(REAL_FIDE) == 6 and len(REAL_SXFM) == 3


# --------------------------------------------------------------------------
# uvl2old: writing, and round trips through it
# --------------------------------------------------------------------------

ROUNDTRIP_SOURCES = (
    [(n, FEATUREIDE[n]) for n in FEATUREIDE]
    + [(n, SXFM[n]) for n in SXFM]
    + [(_id(p), p) for p in REAL_FIDE]
    # A UVL model (1070 attributed features) as the starting point.
    + [("automotive01.uvl", os.path.join(ROOT, "examples", "automotive01.uvl"))]
)


@pytest.mark.parametrize("fmt", ["featureide", "sxfm"])
@pytest.mark.parametrize(
    "name, src", ROUNDTRIP_SOURCES, ids=[n for n, _ in ROUNDTRIP_SOURCES]
)
def test_roundtrip_is_equivalent(name, src, fmt, any2uvl, uvl2old, tmp_path):
    first = (
        pathlib.Path(src) if str(src).endswith(".uvl") else any2uvl(src)
    )  # old format -> UVL
    # FeatureIDE XML can't express group cardinalities (see test_group_cardinality):
    # they only survive when --conversion turns them into constraints.
    written = uvl2old(first, fmt, "--conversion", "--risky")  # UVL -> old format
    assert sniff_file(written) == fmt
    second = any2uvl(written)  # -> UVL again
    assert_equivalent(first, second, tmp_path)

    # The hierarchy is unchanged too, except where the format loses
    # information: SXFM has neither the abstract flag nor attributes, and a
    # converted cardinality group becomes plain optional children.
    keep = (
        (lambda t: t)
        if fmt == "featureide"
        else (lambda t: re.sub(r" \{[^}]*\}", "", t))
    )
    tree = lambda f: keep(f.read_text().split("\nconstraints")[0])
    if (
        fmt == "featureide"
    ):  # attributes survive FeatureIDE XML (BikeConfigurator, automotive01)
        assert attributes(second) == attributes(first)
    if not str(src).endswith(".uvl") and not (
        fmt == "featureide" and re.search(r"^\s*\[", tree(first), re.M)
    ):
        assert tree(second) == tree(first)  # (a UVL source is formatted differently)


MIXED_UVL = {
    "group-and-mandatory": "features\n    Root\n        mandatory\n            M\n        or\n            X\n            Y\n",
    "group-and-optional": "features\n    Root\n        optional\n            O\n        alternative\n            X\n            Y\n",
    "two-groups": "features\n    Root\n        or\n            X\n            Y\n        alternative\n            P\n            Q\n",
    "cardinality-and-or": "features\n    Root\n        [1..2]\n            X\n            Y\n        or\n            P\n            Q\n",
}


@pytest.mark.parametrize("fmt", ["featureide", "sxfm"])
@pytest.mark.parametrize("name", MIXED_UVL)
def test_mixing_a_group_with_other_children_is_rejected(
    name, fmt, uvl2old_bin, tmp_path
):
    """UVL keeps a group apart from other children and other groups, and
    neither target format can draw such a model either."""
    src = tmp_path / "mixed.uvl"
    src.write_text(MIXED_UVL[name])
    out = tmp_path / "o.out"
    r = subprocess.run(
        [uvl2old_bin, str(src), str(out), "-f", fmt], capture_output=True, text=True
    )
    assert r.returncode != 0 and "Root" in r.stderr and not out.exists()
    model = UVL(from_file=str(src))
    with pytest.raises(ValueError, match="Feature 'Root' has .*group"):
        (model.to_featureide if fmt == "featureide" else model.to_sxfm)()


def test_sxfm_duplicate_names_are_rejected(any2uvl_bin, tmp_path):
    src = tmp_path / "dup.sxfm"
    src.write_text(
        '<feature_model name="Dup">\n<feature_tree>\n:r Root (_r)\n'
        "\t:m Same (_a)\n\t:o Same (_b)\n</feature_tree>\n</feature_model>\n"
    )
    r = subprocess.run([any2uvl_bin, str(src)], capture_output=True, text=True)
    assert r.returncode != 0
    assert "duplicate feature name 'Same'" in r.stderr
    with pytest.raises(ValueError, match="duplicate feature name 'Same'"):
        UVL(from_file=str(src)).features


@pytest.mark.parametrize("path", REAL_SXFM, ids=_id)
def test_real_sxfm_files_with_repeated_names_are_rejected(any2uvl_bin, path):
    r = subprocess.run([any2uvl_bin, path], capture_output=True, text=True)
    assert r.returncode != 0
    assert "duplicate feature name" in r.stderr


def test_sxfm_mixing_a_group_with_other_children_is_rejected(any2uvl_bin, tmp_path):
    p = tmp_path / "m.xml"
    p.write_text(
        '<feature_model name="T">\n<feature_tree>\n:r Root(_r)\n\t:m M(_m)\n\t:g [1,*]\n\t\t: X(_x)\n'
        "</feature_tree>\n</feature_model>\n"
    )
    r = subprocess.run(
        [any2uvl_bin, str(p), str(tmp_path / "o.uvl")], capture_output=True, text=True
    )
    assert (
        r.returncode != 0
        and "SXFM feature 'Root' has a group next to mandatory/optional children"
        in r.stderr
    )
    with pytest.raises(ValueError, match="SXFM feature 'Root'"):
        UVL(from_file=str(p))


def test_empty_group_element_becomes_a_leaf_with_a_warning(any2uvl_bin, tmp_path):
    p = tmp_path / "empty.xml"
    p.write_text(
        '<featureModel><struct><and mandatory="true" name="R"><alt name="A"/></and></struct></featureModel>'
    )
    r = subprocess.run(
        [any2uvl_bin, str(p), str(tmp_path / "o.uvl")], capture_output=True, text=True
    )
    assert r.returncode == 0 and "<alt> 'A' has no children" in r.stderr
    assert (
        "A\n" in (tmp_path / "o.uvl").read_text()
        and "alternative" not in (tmp_path / "o.uvl").read_text()
    )


@pytest.mark.parametrize("key", EXPECTED_UVL, ids=["-".join(k) for k in EXPECTED_UVL])
def test_conversion_matches_expected_uvl(key, any2uvl):
    kind, name = key
    src = (FEATUREIDE if kind == "featureide" else SXFM)[name]
    assert any2uvl(src).read_text() == EXPECTED_UVL[key]


def test_single_member_group_makes_that_member_mandatory(any2uvl, tmp_path):
    names, clauses = uvl_cnf(any2uvl(SXFM["single-member-group"]), tmp_path)
    ids = {n: i for i, n in names.items()}
    assert [-ids["Sides"], ids["Duplex"]] in clauses


def test_abstract_flag_roundtrips(any2uvl, uvl2old, tmp_path):
    src = tmp_path / "abs.uvl"
    src.write_text(
        "features\n    Root {abstract}\n        optional\n            A {abstract true}\n            B\n"
    )
    back = any2uvl(str(uvl2old(src, "featureide"))).read_text()
    assert (
        "Root {abstract}" in back
        and "A {abstract}" in back
        and "B {abstract}" not in back
    )


@pytest.mark.parametrize("bounds", ["2..3", "0..2", "2..*"])
def test_group_cardinality(bounds, uvl2old_bin, any2uvl, uvl2old, tmp_path):
    """Same rule as `uvl2cnf`: SXFM has `:g [a,b]`; FeatureIDE XML cannot
    express it, so the bound is dropped with a warning unless --conversion."""
    src = tmp_path / "card.uvl"
    src.write_text(
        f"features\n    Root\n        [{bounds}]\n            A\n            B\n            C\n            D\n"
    )
    sx = uvl2old(src, "sxfm")
    assert ":g [" + bounds.replace("..", ",") + "]" in sx.read_text()
    assert_equivalent(src, any2uvl(sx), tmp_path)
    assert f"[{bounds}]" in any2uvl(sx).read_text()

    r = subprocess.run(
        [uvl2old_bin, str(src), str(tmp_path / "o.xml")], capture_output=True, text=True
    )
    assert r.returncode == 0 and "cardinality" in r.stderr and "--conversion", (
        "--risky" in r.stderr
    )
    assert "<rule>" not in (tmp_path / "o.xml").read_text()
    assert_equivalent(
        src, any2uvl(uvl2old(src, "featureide", "--conversion", "--risky")), tmp_path
    )


def test_attributes_roundtrip_through_featureide(any2uvl, uvl2old, tmp_path):
    src = tmp_path / "attrs.uvl"
    src.write_text(
        "features\n    Root\n        optional\n            A {Price 3.5, Count 4, Name 'x y', On true}\n"
        "            B {weight 2}\n"
    )
    xml = uvl2old(src, "featureide").read_text()
    # FeatJAR's syntax: <property namespace data-type key value/>
    assert (
        "<featureModel>" in xml
        and 'namespace="de.featjar.feature.model.FeatureModelAttributes.attributes"'
        in xml
    )
    assert (
        'data-type="double" key="Price" value="3.5"' in xml
        and 'data-type="long" key="Count" value="4"' in xml
    )
    assert (
        'data-type="string" key="Name" value="x y"' in xml
        and 'data-type="boolean" key="On" value="true"' in xml
    )
    back = UVL(from_file=str(uvl2old(src, "featureide")))
    assert back.feature_attributes == UVL(from_file=str(src)).feature_attributes
    # SXFM has no attributes: dropped, structure kept
    assert "Price" not in uvl2old(src, "sxfm").read_text()


def test_non_boolean_content_is_dropped_with_a_warning(uvl2old_bin, tmp_path):
    src = tmp_path / "nb.uvl"
    src.write_text(
        "features\n    Root\n        optional\n            A {weight 3}\n            B\n"
        "constraints\n    A => B\n    A.weight > 2\n"
    )
    r = subprocess.run(
        [uvl2old_bin, str(src), str(tmp_path / "o.xml")], capture_output=True, text=True
    )
    assert r.returncode == 0 and "non-Boolean constraint" in r.stderr
    xml = (tmp_path / "o.xml").read_text()
    assert 'key="weight"' in xml and "weight >" not in xml and "<imp>" in xml


def test_cli_format_selection_and_default_output(uvl2old_bin, tmp_path):
    src = tmp_path / "m.uvl"
    src.write_text("features\n    Root\n        optional\n            A\n")
    run = lambda *a: subprocess.run(
        [uvl2old_bin, *a], cwd=tmp_path, capture_output=True, text=True
    )
    assert (
        run("m.uvl").returncode == 0
        and "<featureModel>" in (tmp_path / "m.xml").read_text()
    )
    assert (
        run("m.uvl", "-f", "sxfm").returncode == 0
        and ":r Root" in (tmp_path / "m.sxfm").read_text()
    )
    assert (
        run("m.uvl", "by_ext.sxfm").returncode == 0
        and ":r Root" in (tmp_path / "by_ext.sxfm").read_text()
    )
    assert run("m.uvl", "-f", "bogus").returncode != 0
    assert run("missing.uvl").returncode != 0
    (tmp_path / "bad.uvl").write_text("features\n  Root\n   !!!")
    assert run("bad.uvl").returncode != 0


# --------------------------------------------------------------------------
# any2uvl: format detection and bad input
# --------------------------------------------------------------------------


def test_python_api_agrees_with_cli(any2uvl_bin, tmp_path):
    for text in (FEATUREIDE["car"], SXFM["car"]):  # reading
        p = tmp_path / "m.txt"
        p.write_text(text)
        out = tmp_path / "o.uvl"
        subprocess.run([any2uvl_bin, str(p), str(out)], check=True, capture_output=True)
        assert UVL(from_file=str(p)).to_uvl() == out.read_text()
    model = UVL(
        from_str="features\n    Root\n        alternative\n            A\n            B\n"
    )  # writing
    assert "<alt" in model.to_featureide() and ":g [1,1]" in model.to_sxfm()
    for fmt, write in (("featureide", model.to_featureide), ("sxfm", model.to_sxfm)):
        out = tmp_path / f"m.{fmt}"
        assert write(str(out)) is None
        assert set(UVL(from_file=str(out)).features) == set(model.features)


@pytest.mark.parametrize(
    "text, fmt",
    [
        ('<?xml version="1.0"?>\n<featureModel>\n', "featureide"),
        ("<!-- c -->\n<extendedFeatureModel>", "featureide"),
        ('<feature_model name="x">\n', "sxfm"),
        ("<!-- made with SPLOT -->\n<feature_model>", "sxfm"),
        ("<html>\n", "uvl"),
    ],
)
def test_sniffing(text, fmt):
    assert _sniff_format(text) == fmt


@pytest.mark.parametrize(
    "text",
    [
        "<featureModel><struct></featureModel>",  # mismatched tags
        "<featureModel></featureModel>",  # no <struct>
        "<featureModel><struct/></featureModel>",  # no root
        '<featureModel><struct><and name="R"><feature name="X"/><feature name="X"/></and></struct></featureModel>',
        '<featureModel><struct><feature name="A"/><feature name="B"/></struct></featureModel>',  # 2 roots
        "<feature_model>\n<feature_tree>\n\t:m Orphan(_o)\n</feature_tree>\n</feature_model>",
        "<feature_model>\n<feature_tree>\n:r R(_r)\n\t:g [x,y]\n</feature_tree>\n</feature_model>",
    ],
)
def test_malformed_input_is_rejected(text, any2uvl_bin, tmp_path):
    p = tmp_path / "bad.xml"
    p.write_text(text)
    r = subprocess.run(
        [any2uvl_bin, str(p), str(tmp_path / "o.uvl")], capture_output=True, text=True
    )
    assert r.returncode != 0
    with pytest.raises(Exception):
        UVL(from_file=str(p))


def test_constraint_on_unknown_feature_is_dropped_with_warning(any2uvl):
    xml = (
        '<featureModel><struct><and name="R"><feature name="A"/></and></struct><constraints>'
        "<rule><imp><var>A</var><var>Nope</var></imp></rule></constraints></featureModel>"
    )
    assert "constraints" not in any2uvl(xml).read_text()


def test_recovery_options_do_not_apply_to_xml(tmp_path):
    p = tmp_path / "car.xml"
    p.write_text(FEATUREIDE["car"])
    with pytest.raises(ValueError):
        UVL(from_file=str(p), optimize=True)


FEATURE_CARDINALITY = """features
    Root
        mandatory
            Many cardinality [0..2]
                optional
                    Sub
        optional
            Opt cardinality [0..1]
            Man cardinality [1..1]
"""


@pytest.mark.parametrize("fmt", ["featureide", "sxfm"])
def test_uvl2old_feature_cardinality(fmt, uvl2old, uvl2old_bin, tmp_path):
    src = tmp_path / "m.uvl"
    src.write_text(FEATURE_CARDINALITY)

    # Without the opt-in only [0..1] and [1..1] are applied.
    plain = uvl2old(src, fmt)
    run = subprocess.run(
        [uvl2old_bin, str(src), str(tmp_path / "w"), "-f", fmt],
        capture_output=True,
        text=True,
    )
    assert "above 1 dropped" in run.stderr
    text = (
        _zig.featureide_to_uvl(open(plain, "rb").read())
        if fmt == "featureide"
        else _zig.sxfm_to_uvl(open(plain, "rb").read())
    )
    assert "Man" in text and "Many@1" not in text

    clones = uvl2old(src, fmt, "--conversion", "--risky")
    text = (
        _zig.featureide_to_uvl(open(clones, "rb").read())
        if fmt == "featureide"
        else _zig.sxfm_to_uvl(open(clones, "rb").read())
    )
    assert "Many@1" in text and "Many@2" in text and "Sub@2" in text


def test_uvl2old_feature_cardinality_limits(tmp_path):
    model = UVL(from_str=FEATURE_CARDINALITY, risky=True, max_instances=6)
    with pytest.raises(ValueError, match="max-instances"):
        model.to_featureide(conversion=True, risky=True)
    text = UVL(from_str=FEATURE_CARDINALITY).to_featureide(conversion=True, risky=True)
    assert 'name="Many@2"' in text


def test_to_featureide_uses_the_conversion_of_the_constructor():
    source = "features\n    R\n        [1..2]\n            A\n            B\n"
    model = UVL(from_str=source, conversion=True, risky=True)
    assert model.to_featureide().count("<rule>") > UVL(
        from_str=source
    ).to_featureide().count("<rule>")
