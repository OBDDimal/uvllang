"""Feature cardinality, as defined in Benavides et al., "UVL: Feature
modelling with the universal variability language", JSS 2025, Sect. 5.2.
Both the SMT-LIB output and the converted CNF are enumerated and compared
with a predicate over the features of the expanded model.
"""

import itertools
import subprocess

import pytest
from pysat.solvers import Glucose3

from uvllang import UVL
from uvllang.uvl import NonBooleanConstructError

z3 = pytest.importorskip("z3")


def _uvl(tmp_path, features, constraints=""):
    text = "features\n    R\n" + features
    if constraints:
        text += "constraints\n" + "".join(f"    {c}\n" for c in constraints.split(";"))
    path = tmp_path / "model.uvl"
    path.write_text(text)
    return path


def _check(uvl2smt_bin, tmp_path, path, names, valid, backends=("zig",)):
    """The models' selections of `names` must be exactly the `valid` ones,
    each in exactly one way."""
    expected = set()
    for values in itertools.product([False, True], repeat=len(names)):
        selection = dict(zip(names, values))
        if selection["R"] and valid(selection):
            expected.add(values)

    out = tmp_path / "model.smt2"
    result = subprocess.run(
        [uvl2smt_bin, str(path), str(out), "--risky"], capture_output=True, text=True
    )
    assert result.returncode == 0, result.stderr
    solver = z3.Solver()
    solver.from_string(out.read_text())
    keys = [z3.Bool(n) for n in names]
    found = set()
    while solver.check() == z3.sat:
        model = solver.model()
        values = tuple(z3.is_true(model.eval(k, model_completion=True)) for k in keys)
        found.add(values)
        solver.add(z3.Or([k != z3.BoolVal(v) for k, v in zip(keys, values)]))
    assert found == expected

    for backend in backends:
        cnf = UVL(
            from_file=str(path), backend=backend, conversion=True, risky=True
        ).to_cnf()
        ids = {c.split(" ", 2)[2]: int(c.split(" ", 2)[1]) for c in cnf.comments}
        found = []
        with Glucose3(bootstrap_with=cnf.clauses) as sat:
            for model in sat.enum_models():
                true = set(model)
                found.append(tuple(ids[n] in true for n in names))
        assert set(found) == expected, backend
        # Helper features must not multiply the number of models.
        assert len(found) == len(expected), backend


@pytest.mark.parametrize("group", ["optional", "mandatory"])
@pytest.mark.parametrize("low", [0, 1])
def test_upper_bound_one_replaces_the_keyword(uvl2smt_bin, tmp_path, group, low):
    path = _uvl(tmp_path, f"        {group}\n            F cardinality [{low}..1]\n")
    _check(uvl2smt_bin, tmp_path, path, ["R", "F"], lambda s: s["F"] or low == 0)
    # Nothing is left to convert.
    UVL(from_file=str(path)).to_cnf()


def test_upper_bound_one_in_a_group_stays_a_member(uvl2smt_bin, tmp_path):
    path = _uvl(
        tmp_path,
        "        alternative\n            F cardinality [1..1]\n            G\n",
    )
    _check(uvl2smt_bin, tmp_path, path, ["R", "F", "G"], lambda s: s["F"] != s["G"])


ONE_CLONE_OF = (
    "        optional\n            X\n"
    "            F cardinality [{}..2]\n"
    "                optional\n                    A\n"
)
CLONES = ["R", "X", "F", "F@1", "F@2", "A@1", "A@2"]


def _tree(low):
    def valid(s):
        return (
            s["F"] == s["F@1"]
            and (s["F@1"] or low == 0)
            and (s["F@2"] or low < 2)
            and (not s["F@2"] or s["F@1"])
            and all(not s[f"A@{i}"] or s[f"F@{i}"] for i in (1, 2))
        )

    return valid


@pytest.mark.parametrize("low", [0, 1, 2])
def test_clones(uvl2smt_bin, tmp_path, low):
    path = _uvl(tmp_path, ONE_CLONE_OF.format(low))
    _check(uvl2smt_bin, tmp_path, path, CLONES, _tree(low), ("zig", "lark", "antlr"))


def test_reference_from_outside(uvl2smt_bin, tmp_path):
    """Some instance, and every selected instance."""
    path = _uvl(tmp_path, ONE_CLONE_OF.format(0), "X => A")

    def valid(s):
        rule = not s["X"] or (
            (s["A@1"] or s["A@2"])
            and all(s[f"A@{i}"] or not s[f"F@{i}"] for i in (1, 2))
        )
        return _tree(0)(s) and rule

    _check(uvl2smt_bin, tmp_path, path, CLONES, valid)


def test_negated_reference_from_outside(uvl2smt_bin, tmp_path):
    path = _uvl(tmp_path, ONE_CLONE_OF.format(0), "!A | X")

    def valid(s):
        return _tree(0)(s) and (s["X"] or not (s["A@1"] or s["A@2"]))

    _check(uvl2smt_bin, tmp_path, path, CLONES, valid)


def test_constraint_inside_the_subtree(uvl2smt_bin, tmp_path):
    features = (
        "        optional\n            F cardinality [0..2]\n"
        "                optional\n                    A\n                    B\n"
    )
    path = _uvl(tmp_path, features, "A => B;F => A")
    names = ["R", "F@1", "F@2", "A@1", "A@2", "B@1", "B@2"]

    def valid(s):
        return (not s["F@2"] or s["F@1"]) and all(
            s[f"A@{i}"] == s[f"F@{i}"] and (s[f"B@{i}"] == s[f"F@{i}"]) for i in (1, 2)
        )

    _check(uvl2smt_bin, tmp_path, path, names, valid)


def test_nested_cardinality(uvl2smt_bin, tmp_path):
    features = (
        "        optional\n            X\n"
        "            F cardinality [1..2]\n"
        "                optional\n                    G cardinality [0..2]\n"
    )
    path = _uvl(tmp_path, features, "X => G")
    names = ["R", "X", "F@1", "F@2", "G@1@1", "G@1@2", "G@2@1", "G@2@2"]

    def valid(s):
        gs = names[4:]
        tree = s["F@1"] and all(
            (not s[f"G@{i}@1"] or s[f"F@{i}"]) and (not s[f"G@{i}@2"] or s[f"G@{i}@1"])
            for i in (1, 2)
        )
        rule = not s["X"] or (
            any(s[g] for g in gs)
            and all(s[f"G@{i}@1"] or not s[f"F@{i}"] for i in (1, 2))
            and all(
                s[f"G@{i}@{j}"] or not s[f"G@{i}@{j}"] for i in (1, 2) for j in (1, 2)
            )
        )
        return tree and rule

    _check(uvl2smt_bin, tmp_path, path, names, valid)


def test_cloned_member_of_a_group(uvl2smt_bin, tmp_path):
    features = "        alternative\n            F cardinality [0..2]\n            G\n"
    path = _uvl(tmp_path, features)

    def valid(s):
        return s["F"] != s["G"] and s["F@1"] == s["F"] and (not s["F@2"] or s["F"])

    _check(uvl2smt_bin, tmp_path, path, ["R", "F", "G", "F@1", "F@2"], valid)


def test_sum_ranges_over_all_instances(uvl2smt_bin, tmp_path):
    features = "        optional\n            F cardinality [0..3] {Price 30}\n"
    path = _uvl(tmp_path, features, "sum(Price) > 40;sum(Price) < 70")
    out = tmp_path / "model.smt2"
    subprocess.run(
        [uvl2smt_bin, str(path), str(out), "--risky"], check=True, capture_output=True
    )
    solver = z3.Solver()
    solver.from_string(out.read_text())
    assert solver.check() == z3.sat
    model = solver.model()
    selected = [
        z3.is_true(model.eval(z3.Bool(f"F@{i}"), model_completion=True))
        for i in (1, 2, 3)
    ]
    assert selected == [True, True, False]


@pytest.mark.parametrize(
    "features,constraints,message",
    [
        ("        optional\n            F cardinality [1..*]\n", "", "unbounded"),
        (
            "        optional\n            F cardinality [1..100000]\n",
            "",
            "--max-instances",
        ),
        (
            "        optional\n            F cardinality [2..2]\n"
            "                optional\n                    Integer A\n",
            "A > 3 | R",
            None,
        ),
    ],
)
def test_rejected(uvl2smt_bin, tmp_path, features, constraints, message):
    path = _uvl(tmp_path, features, constraints)
    out = tmp_path / "model.smt2"
    result = subprocess.run(
        [uvl2smt_bin, str(path), str(out), "--risky"], capture_output=True, text=True
    )
    assert result.returncode == 1
    assert (message or "outside its instance") in result.stderr
    assert not out.exists()


def test_without_conversion_clones_are_still_reported(tmp_path):
    path = _uvl(tmp_path, "        optional\n            F cardinality [2..3]\n")
    model = UVL(from_file=str(path))
    with pytest.raises(NonBooleanConstructError):
        model.to_cnf()
