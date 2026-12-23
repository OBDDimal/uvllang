"""Checks that uvl2smt's output has exactly the models' configurations,
by comparing z3's solutions over the feature variables with a
hand-written predicate.
"""

import itertools
import subprocess

import pytest

from uvllang import UVL

z3 = pytest.importorskip("z3")


def _smt(uvl2smt_bin, tmp_path, model):
    uvl = tmp_path / "model.uvl"
    uvl.write_text(model)
    out = tmp_path / "model.smt2"
    result = subprocess.run(
        [uvl2smt_bin, str(uvl), str(out)], capture_output=True, text=True
    )
    assert result.returncode == 0, result.stderr
    return out.read_text(), result.stderr


def _assert_configurations(uvl2smt_bin, tmp_path, model, features, valid):
    solver = z3.Solver()
    solver.from_string(_smt(uvl2smt_bin, tmp_path, model)[0])
    for values in itertools.product([False, True], repeat=len(features)):
        selection = dict(zip(features, values))
        assumptions = [z3.Bool(f) == v for f, v in selection.items()]
        expected = bool(valid(selection))
        assert (solver.check(*assumptions) == z3.sat) == expected, selection


@pytest.mark.parametrize("low,high", [(0, 0), (0, 2), (1, 1), (2, 3), (3, 3), (4, 5)])
def test_group_cardinality(uvl2smt_bin, tmp_path, low, high):
    model = (
        "features\n    R\n        optional\n            P\n"
        f"                [{low}..{high}]\n"
        "                    A\n                    B\n                    C\n"
    )

    def valid(s):
        count = s["A"] + s["B"] + s["C"]
        if not s["R"]:
            return False
        return low <= count <= high if s["P"] else count == 0

    _assert_configurations(uvl2smt_bin, tmp_path, model, "R P A B C".split(), valid)


def test_large_group_cardinality_uses_a_count(uvl2smt_bin, tmp_path):
    members = "".join(f"            F{i}\n" for i in range(30))
    model = "features\n    R\n        [2..3]\n" + members
    text, _ = _smt(uvl2smt_bin, tmp_path, model)
    assert len(text) < 20_000
    for count in range(6):
        solver = z3.Solver()
        solver.from_string(text)
        for i in range(30):
            solver.add(z3.Bool(f"F{i}") == (i < count))
        assert (solver.check() == z3.sat) == (2 <= count <= 3), count


@pytest.mark.parametrize("outer", ["mandatory", "alternative", "or", "[1..1]"])
def test_cardinality_group_nested_in_a_group(uvl2smt_bin, tmp_path, outer):
    """The nested group's members must not join the outer group."""
    model = (
        f"features\n    R\n        {outer}\n            X\n"
        "                [0..1]\n                    A\n                    B\n"
    )

    def valid(s):
        return s["R"] and s["X"] and not (s["A"] and s["B"])

    _assert_configurations(uvl2smt_bin, tmp_path, model, "R X A B".split(), valid)


def test_aggregate_ignores_children_of_unselected_features(uvl2smt_bin, tmp_path):
    model = (
        "features\n    R\n        optional\n            M\n"
        "                mandatory\n                    C {Price 30}\n"
        "constraints\n    sum(Price) > 0\n"
    )
    _assert_configurations(
        uvl2smt_bin, tmp_path, model, "R M C".split(), lambda s: all(s.values())
    )


def test_comparison_on_avg_of_nothing_is_false(uvl2smt_bin, tmp_path):
    model = (
        "features\n    R\n        optional\n            A {P 4}\n"
        "constraints\n    avg(P) < 1\n"
    )
    _assert_configurations(uvl2smt_bin, tmp_path, model, "R A".split(), lambda s: False)


@pytest.mark.parametrize(
    "model",
    [
        "features\n    R {v [1, 2], n {a 1}, On true}\n",
        'features\n    "My R" {Price 3}\nconstraints\n    "My R".Price > 1\n    sum(Price) > 1\n',
        "features\n    R\nconstraints\n    sum(Price) < 1\n",
        "features\n    R\n        optional\n            String S\nconstraints\n    S => R\n",
    ],
    ids=["attribute-types", "quoted-names", "undeclared-sum", "typed-as-boolean"],
)
def test_output_is_well_formed_and_satisfiable(uvl2smt_bin, tmp_path, model):
    solver = z3.Solver()
    solver.from_string(_smt(uvl2smt_bin, tmp_path, model)[0])
    assert solver.check() == z3.sat


def test_boolean_attributes_are_not_recovered_as_features(
    uvl2smt_bin, any2uvl_bin, tmp_path
):
    _smt(uvl2smt_bin, tmp_path, "features\n    R {abstract true}\n")
    out = tmp_path / "recovered.uvl"
    result = subprocess.run(
        [any2uvl_bin, str(tmp_path / "model.smt2"), str(out)],
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, result.stderr
    assert "unrecognized" not in result.stderr
    features = out.read_text().split("constraints")[0]
    assert "R.abstract" not in features


@pytest.mark.parametrize("func", ["sum", "avg"])
def test_scoped_aggregate_takes_the_attribute_first(uvl2smt_bin, tmp_path, func):
    model = (
        "features\n    R {P 100}\n        optional\n            S\n"
        "                mandatory\n                    A {P 2}\n"
        f"constraints\n    {func}(P, S) == 2\n"
    )
    _assert_configurations(
        uvl2smt_bin, tmp_path, model, "R S A".split(), lambda v: all(v.values())
    )


def test_parenthesised_arithmetic(uvl2smt_bin, tmp_path):
    model = (
        "features\n    R\n        optional\n            A {P 1}\n"
        "constraints\n    (A.P + A.P) * 2 > 3 & ((A))\n"
    )
    _assert_configurations(
        uvl2smt_bin, tmp_path, model, "R A".split(), lambda v: all(v.values())
    )


def test_sum_skips_values_that_are_not_numbers(uvl2smt_bin, tmp_path):
    model = (
        "features\n    R {P 'x'}\n        optional\n            A {P 3}\n"
        "constraints\n    sum(P) > 2\n"
    )
    _assert_configurations(
        uvl2smt_bin, tmp_path, model, "R A".split(), lambda v: all(v.values())
    )


@pytest.mark.parametrize(
    "constraint",
    ["A => Zed", "A.nope > 1", "floor(P) == 1", "sum(P, Zed) > 1"],
)
def test_unknown_references_are_rejected(uvl2smt_bin, tmp_path, constraint):
    uvl = tmp_path / "model.uvl"
    uvl.write_text(
        "features\n    R\n        optional\n            A {P 1}\n"
        f"constraints\n    {constraint}\n"
    )
    out = tmp_path / "model.smt2"
    result = subprocess.run(
        [uvl2smt_bin, str(uvl), str(out)], capture_output=True, text=True
    )
    assert result.returncode == 1, result.stderr
    assert not out.exists()


def test_duplicate_features_are_rejected(uvl2smt_bin, tmp_path):
    uvl = tmp_path / "model.uvl"
    uvl.write_text("features\n    R\n        optional\n            A\n            A\n")
    result = subprocess.run(
        [uvl2smt_bin, str(uvl), str(tmp_path / "o.smt2")],
        capture_output=True,
        text=True,
    )
    assert result.returncode == 1
    assert "DuplicateFeature" in result.stderr


def test_constraints_on_dotted_feature_names_are_kept(uvl2smt_bin, tmp_path):
    uvl = tmp_path / "model.uvl"
    uvl.write_text(
        "imports\n    sub.Other as o\n\nfeatures\n    R\n        optional\n"
        "            o.X\n            B\nconstraints\n    o.X => B\n"
    )
    out = tmp_path / "model.smt2"
    result = subprocess.run(
        [uvl2smt_bin, str(uvl), str(out)], capture_output=True, text=True
    )
    assert "not supported" in result.stderr
    solver = z3.Solver()
    solver.from_string(out.read_text())
    assert solver.check(z3.Bool("o.X"), z3.Not(z3.Bool("B"))) == z3.unsat
    cnf = UVL(from_file=str(uvl)).to_cnf()
    assert len(cnf.clauses) == 4
