"""Everything that reads UVL warns about `imports`, which are not supported."""

import subprocess

import pytest

from uvllang import UVL

MODEL = "imports\n    sub.Other as o\n\nfeatures\n    R\n        optional\n            o.X\n"


@pytest.fixture
def model(tmp_path):
    path = tmp_path / "model.uvl"
    path.write_text(MODEL)
    return path


@pytest.mark.parametrize("tool", ["uvl2cnf", "uvl2smt", "uvl2uvl", "uvl2old"])
def test_cli_warns(native_bin, model, tmp_path, tool):
    out = tmp_path / ("out.xml" if tool == "uvl2old" else "out")
    result = subprocess.run(
        [native_bin(tool), str(model), str(out)], capture_output=True, text=True
    )
    assert result.returncode == 0, result.stderr
    assert result.stderr.count("imports and namespaces are not supported") == 1


def test_zig_backend_warns(model, capfd):
    UVL(from_file=str(model))
    assert "imports and namespaces" in capfd.readouterr().err


@pytest.mark.parametrize("method", ["to_smt", "to_featureide", "to_sxfm"])
def test_the_warning_is_not_repeated_for_the_same_model(model, capfd, method):
    uvl = UVL(from_file=str(model))
    assert "imports and namespaces" in capfd.readouterr().err
    getattr(uvl, method)()
    UVL(from_file=str(model))
    assert "imports and namespaces" not in capfd.readouterr().err


@pytest.mark.parametrize("backend", ["lark", "antlr"])
def test_other_backends_warn(model, backend):
    with pytest.warns(UserWarning, match="imports and namespaces"):
        UVL(from_file=str(model), backend=backend)
