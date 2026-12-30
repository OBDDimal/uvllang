"""A type keyword that can only be a name is a name, and is written back quoted."""

import pytest

from uvllang import UVL

_SOURCE = """features
    Boolean
        optional
            Integer
            Float
            Real {String 1}
            String cardinality [1..1]
constraints
    Integer => Float
    Boolean => Real | String
"""

_NAMES = {"Boolean", "Integer", "Float", "Real", "String"}


@pytest.mark.parametrize("backend", ["zig", "lark", "antlr"])
def test_types_are_names_where_nothing_else_can_stand(tmp_path, backend):
    path = tmp_path / "k.uvl"
    path.write_text(_SOURCE)
    u = UVL(from_file=str(path), backend=backend)
    assert {f.strip('"') for f in u.features} == _NAMES
    assert len(u.to_cnf().clauses) > 0


@pytest.mark.parametrize("backend", ["zig", "lark", "antlr"])
@pytest.mark.parametrize("name", ["or", "mandatory", "optional", "sum"])
def test_other_keywords_have_to_be_quoted(tmp_path, backend, name):
    path = tmp_path / "k.uvl"
    path.write_text(
        f"features\n    R\n        optional\n            A\n            {name}\n"
    )
    with pytest.raises(Exception):
        UVL(from_file=str(path), backend=backend)
