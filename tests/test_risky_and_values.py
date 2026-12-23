"""`--risky`, the meaning of comparisons on unselected features, and the CNF
conversion of comparisons over constant attributes."""

import itertools
import subprocess
import sys
import warnings

import pytest
from pysat.solvers import Glucose3

from uvllang import UVL

z3 = pytest.importorskip("z3")


def _model(features, constraints):
    return (
        "features\n    R\n"
        + features
        + "constraints\n"
        + "".join(f"    {c}\n" for c in constraints)
    )


def _smt_configurations(text, names):
    solver = z3.Solver()
    solver.from_string(UVL(from_str=text, risky=True).to_smt())
    keys = [z3.Bool(n) for n in names]
    found = set()
    while solver.check() == z3.sat:
        model = solver.model()
        values = tuple(z3.is_true(model.eval(k, model_completion=True)) for k in keys)
        found.add(values)
        solver.add(z3.Or([k != z3.BoolVal(v) for k, v in zip(keys, values)]))
    return found


def _cnf_configurations(text, names, backend="zig"):
    cnf = UVL(
        from_str=text,
        backend=backend,
        conversion=True,
        risky=True,
        drop_non_boolean=True,
    ).to_cnf()
    ids = {c.split(" ", 2)[2]: int(c.split(" ", 2)[1]) for c in cnf.comments}
    assert set(ids) == set(names), "no helper variables"
    with Glucose3(bootstrap_with=cnf.clauses) as sat:
        return {tuple(ids[n] in set(m) for n in names) for m in sat.enum_models()}


def _expected(names, valid):
    selections = (
        dict(zip(names, v)) for v in itertools.product([False, True], repeat=len(names))
    )
    return {tuple(s.values()) for s in selections if s["R"] and valid(s)}


PAIR = "        optional\n            A {P 10, ok false, name 'ab'}\n            B {P 1, ok true, name 'abc'}\n"
P = {"A": 10, "B": 1}


def _sum(s):
    return sum(v for f, v in P.items() if s[f])


@pytest.mark.parametrize(
    "constraint, valid",
    [
        ("A.P < 5", lambda s: False),
        ("A.P > 5", lambda s: s["A"]),
        ("A => A.P < 5", lambda s: not s["A"]),
        ("B | A.P < 5", lambda s: s["B"]),
        ("!(A.P < 5)", lambda s: True),
        ("!(A.P > 5)", lambda s: not s["A"]),
        ("A.P + B.P > 5", lambda s: s["A"] and s["B"]),
        ("B.ok", lambda s: s["B"]),
        ("!A.ok", lambda s: True),
        ("len(B.name) == 3", lambda s: s["B"]),
        ("A.name == 'ab'", lambda s: s["A"]),
        ("sum(P) < 11", lambda s: _sum(s) < 11),
        ("sum(P) >= 1", lambda s: _sum(s) >= 1),
        ("sum(P) == 10", lambda s: _sum(s) == 10),
        ("!(sum(P) == 10) | B", lambda s: _sum(s) != 10 or s["B"]),
        (
            "avg(P) < 6",
            lambda s: (s["A"] or s["B"]) and _sum(s) / (s["A"] + s["B"]) < 6,
        ),
        (
            "!(avg(P) < 6)",
            lambda s: not (s["A"] or s["B"]) or _sum(s) / (s["A"] + s["B"]) >= 6,
        ),
    ],
)
def test_cnf_and_smt_agree_on_attributes(constraint, valid):
    text = _model(PAIR, [constraint])
    names = ["R", "A", "B"]
    assert _smt_configurations(text, names) == _expected(names, valid)
    assert _cnf_configurations(text, names) == _expected(names, valid)


def test_sum_over_many_features_is_minimal():
    features = "        optional\n" + "".join(
        f"            F{i} {{P 1}}\n" for i in range(12)
    )
    text = _model(features, ["sum(P) <= 10"])
    cnf = UVL(from_str=text, conversion=True, risky=True).to_cnf()
    # 12 hierarchy clauses, the root, and C(12, 11) forbidding ones.
    assert len(cnf.clauses) == 1 + 12 + 12


def test_typed_value_constraints_are_dropped_from_cnf(capfd):
    text = _model("        optional\n            Integer I\n", ["I > 5"])
    assert _cnf_configurations(text, ["R", "I"]) == {(True, False), (True, True)}
    assert _smt_configurations(text, ["R", "I"]) == {(True, True)}
    assert "typed value" in capfd.readouterr().err


GROUP = "        optional\n            F\n                [1..2]\n                    A\n                    B\n                    C\n"
CLONE = "        optional\n            F cardinality [0..2]\n"
SUM = "        optional\n            A {P 1}\nconstraints\n    sum(P) < 1\n"


@pytest.mark.parametrize("features", [GROUP, CLONE, SUM])
def test_cnf_conversion_needs_risky(uvl2cnf_bin, tmp_path, features):
    path = tmp_path / "m.uvl"
    path.write_text("features\n    R\n" + features)
    out = tmp_path / "m.dimacs"
    args = [uvl2cnf_bin, str(path), str(out), "--conversion"]
    refused = subprocess.run(args, capture_output=True, text=True)
    assert refused.returncode == 1 and "--risky" in refused.stderr
    assert not out.exists()
    subprocess.run(args + ["--risky"], check=True, capture_output=True)
    with pytest.raises(ValueError, match="risky"):
        UVL(from_file=str(path), conversion=True).to_cnf()


def test_smt_and_featureide_need_risky(uvl2smt_bin, uvl2old_bin, tmp_path):
    path = tmp_path / "m.uvl"
    path.write_text("features\n    R\n" + CLONE)
    result = subprocess.run(
        [uvl2smt_bin, str(path), str(tmp_path / "m.smt2")],
        capture_output=True,
        text=True,
    )
    assert result.returncode == 1 and "--risky" in result.stderr
    with pytest.raises(ValueError, match="risky"):
        UVL(from_file=str(path)).to_smt()

    path.write_text("features\n    R\n" + GROUP)
    args = [uvl2old_bin, str(path), str(tmp_path / "m.xml"), "--conversion"]
    result = subprocess.run(args, capture_output=True, text=True)
    assert result.returncode == 1 and "--risky" in result.stderr


@pytest.mark.parametrize("backend", ["zig", "lark", "antlr"])
@pytest.mark.parametrize("constraint", ["R => Nope", "R.nope > 1", "sum(P, Nope) > 1"])
def test_unknown_reference_is_rejected(backend, constraint):
    text = _model("        optional\n            A {P 1}\n", [constraint])
    with pytest.raises(ValueError):
        UVL(from_str=text, backend=backend).to_cnf()


def test_uvl2uvl_keeps_what_constraints_need(tmp_path, native_bin):
    text = (
        "features\n    R {abstract}\n        optional\n"
        "            String S\n"
        "            F cardinality [2..3] {P 2, constraint F => S}\n"
        "        [1..2]\n            A\n            B\n"
        "constraints\n    len(S) < 3\n    sum(P) > 1\n"
    )
    source, out = tmp_path / "m.uvl", tmp_path / "o.uvl"
    source.write_text(text)
    subprocess.run(
        [native_bin("uvl2uvl"), str(source), str(out)], check=True, capture_output=True
    )
    assert (
        UVL(from_file=str(out), risky=True).to_smt()
        == UVL(from_str=text, risky=True).to_smt()
    )


def test_large_group_cardinality_survives_any2uvl(uvl2smt_bin, any2uvl_bin, tmp_path):
    """Above 1,000 clauses a bound is written as a sum."""
    for low, high in [(2, 3), (10, 20), (15, 30)]:
        features = (
            f"        mandatory\n            G\n                [{low}..{high}]\n"
            + "".join(f"                    F{i}\n" for i in range(30))
        )
        source, smt, back = (tmp_path / n for n in ("m.uvl", "m.smt2", "o.uvl"))
        source.write_text("features\n    R\n" + features)
        subprocess.run(
            [uvl2smt_bin, str(source), str(smt)], check=True, capture_output=True
        )
        subprocess.run(
            [any2uvl_bin, str(smt), str(back)], check=True, capture_output=True
        )
        assert f"[{low}..{high}]" in back.read_text(), back.read_text()


def test_mixed_groups_are_recovered_equivalently(uvl2cnf_bin, any2uvl_bin, tmp_path):
    """any2uvl keeps at most one group per feature; the rest become constraints."""
    text = (
        "features\n    R\n        or\n            A\n            B\n"
        "        alternative\n            C\n            D\n"
    )
    source, dimacs, back = (tmp_path / n for n in ("m.uvl", "m.dimacs", "o.uvl"))
    source.write_text(text)
    subprocess.run(
        [uvl2cnf_bin, str(source), str(dimacs)], check=True, capture_output=True
    )
    subprocess.run(
        [any2uvl_bin, str(dimacs), str(back)], check=True, capture_output=True
    )
    names = ["R", "A", "B", "C", "D"]
    expected = _expected(names, lambda s: (s["A"] or s["B"]) and s["C"] != s["D"])
    assert _smt_configurations(back.read_text(), names) == expected


def test_unreachable_group_bound_warns(uvl2cnf_bin, tmp_path):
    path = tmp_path / "m.uvl"
    path.write_text("features\n    R\n        [3..3]\n            A\n            B\n")
    result = subprocess.run(
        [uvl2cnf_bin, str(path), str(tmp_path / "m.dimacs")],
        capture_output=True,
        text=True,
    )
    assert "can never be selected" in result.stderr


def test_non_boolean_attribute_is_not_a_boolean():
    model = (
        "features\n\tR\n\t\toptional\n\t\t\tA {n 3}\n\t\t\tB\nconstraints\n\tB => A.n\n"
    )
    with pytest.raises(ValueError):
        UVL(from_str=model).to_smt()


def test_instance_names_may_not_clash():
    model = 'features\n\tR\n\t\toptional\n\t\t\tF cardinality [1..2]\n\t\t\t"F@1"\n'
    with pytest.raises(ValueError):
        UVL(from_str=model, risky=True).to_smt()


@pytest.mark.parametrize("backend", ["zig", "lark", "antlr"])
def test_vector_attributes_are_dropped(backend, capfd):
    model = "features\n\tR {v [1, 2], n 3}\n"
    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")
        uvl = UVL(from_str=model, backend=backend)
        assert dict(uvl.feature_attributes["R"]) == {
            "n": uvl.feature_attributes["R"]["n"]
        }
    said = capfd.readouterr().err + "".join(str(w.message) for w in caught)
    assert "vector attributes are not supported" in said


MEMBERS = "".join(f"            M{i}\n" for i in range(10))
SMALL_GROUP = "features\n    R\n        [2..3]\n" + MEMBERS  # 220 clauses
SMALL_CLONES = "features\n    R\n        optional\n            F cardinality [1..5]\n"


def test_limits_can_be_changed(uvl2cnf_bin, uvl2smt_bin, uvl2old_bin, tmp_path):
    group, clones = tmp_path / "g.uvl", tmp_path / "c.uvl"
    group.write_text(SMALL_GROUP)
    clones.write_text(SMALL_CLONES)

    def run(binary, path, *flags):
        return subprocess.run(
            [binary, str(path), str(tmp_path / "out"), *flags],
            capture_output=True,
            text=True,
        )

    base = ["--conversion", "--risky"]
    assert run(uvl2cnf_bin, group, *base).returncode == 0
    low = run(uvl2cnf_bin, group, *base, "--max-clauses", "100")
    assert low.returncode == 1 and "--max-clauses" in low.stderr
    assert run(uvl2cnf_bin, group, *base, "--max-clauses", "1000").returncode == 0
    assert run(uvl2old_bin, group, *base, "--max-clauses", "100").returncode == 1
    assert run(uvl2old_bin, group, *base, "--max-clauses", "1000").returncode == 0

    assert run(uvl2smt_bin, clones, "--risky").returncode == 0
    low = run(uvl2smt_bin, clones, "--risky", "--max-instances", "3")
    assert low.returncode == 1 and "--max-instances" in low.stderr
    assert run(uvl2smt_bin, clones, "--risky", "--max-instances", "20").returncode == 0
    assert run(uvl2cnf_bin, clones, *base, "--max-instances", "3").returncode == 1

    # Raising a limit is only for risky conversions; the value must be a number.
    assert "--risky" in run(uvl2smt_bin, clones, "--max-instances", "20").stderr
    assert run(uvl2cnf_bin, group, "--max-clauses", "5").returncode == 1
    assert (
        run(uvl2smt_bin, clones, "--risky", "--max-instances", "many").returncode == 1
    )


def test_limits_in_the_python_api(tmp_path):
    with pytest.raises(ValueError, match="risky"):
        UVL(from_str=SMALL_CLONES, max_instances=20)
    with pytest.raises(ValueError, match="max-instances"):
        UVL(from_str=SMALL_CLONES, risky=True, max_instances=3).to_smt()
    UVL(from_str=SMALL_CLONES, risky=True, max_instances=20).to_smt()
    with pytest.raises(ValueError, match="max-clauses"):
        UVL(from_str=SMALL_GROUP, risky=True, conversion=True, max_clauses=100).to_cnf()
    # The limit of one model does not leak into the next.
    UVL(from_str=SMALL_GROUP, risky=True, conversion=True).to_cnf()


@pytest.mark.parametrize("constraint", ["A.n + 1", "sum(n)", "B => A.n", "!A.n"])
@pytest.mark.parametrize("backend", ["zig", "lark", "antlr"])
def test_a_number_is_not_a_boolean(backend, constraint):
    model = f"features\n\tR\n\t\toptional\n\t\t\tA {{n 3}}\n\t\t\tB\nconstraints\n\t{constraint}\n"
    # ANTLR's own grammar already refuses some of these, with a bare Exception.
    with pytest.raises(Exception):
        UVL(from_str=model, backend=backend).to_cnf()
    with pytest.raises(Exception):
        UVL(from_str=model, backend=backend).to_smt()


def test_a_number_is_not_a_boolean_on_the_command_line(
    uvl2cnf_bin, uvl2smt_bin, tmp_path
):
    path = tmp_path / "m.uvl"
    path.write_text(
        "features\n\tR\n\t\toptional\n\t\t\tA {n 3}\nconstraints\n\tA.n + 1\n"
    )
    for binary in (uvl2cnf_bin, uvl2smt_bin):
        result = subprocess.run(
            [binary, str(path), str(tmp_path / "out")], capture_output=True, text=True
        )
        assert result.returncode == 1
        assert "not a Boolean" in result.stderr


def test_nested_attributes_are_warned_about(capfd):
    model = "features\n\tR {dim {width 4}, n 3}\n"
    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")
        UVL(from_str=model, backend="lark")
    said = capfd.readouterr().err + "".join(str(w.message) for w in caught)
    assert "nested attributes are not supported: 'dim'" in said


def test_model_warnings_are_printed_once(tmp_path):
    """Later calls on the same model do not repeat the parser's warnings."""
    code = (
        "from uvllang import UVL\n"
        "m = UVL(from_str='features\\n    Root {tags [1, 2]}\\n')\n"
        "m.to_smt(); m.to_featureide(); m.to_sxfm(); m.features\n"
    )
    result = subprocess.run(
        [sys.executable, "-c", code], capture_output=True, text=True
    )
    assert result.returncode == 0, result.stderr
    assert result.stderr.count("vector attributes are not supported") == 1
