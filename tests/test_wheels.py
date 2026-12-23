"""The built wheels, installed the way a user gets them.

Opt-in (`pytest -m wheels`): they need the wheels that `scripts/release.sh`
puts in dist/, which takes a full `pyodide build`. They check what the other
tests cannot: that the library bundled in a wheel loads, in a clean
environment for the native wheel and in a real Pyodide runtime for the wasm
one.
"""

import glob
import json
import os
import pathlib
import subprocess
import sysconfig
import venv

import pytest

from conftest import ROOT, require

pytestmark = pytest.mark.wheels

DIST = os.path.join(ROOT, "dist")

_NATIVE_SCRIPT = """
import json, os, subprocess, sys
import uvllang
from uvllang import UVL, _zig

model = "features\\n    Root\\n        optional\\n            P cardinality [0..2]\\n"
out = {"lib": _zig._get_lib()._name}
try:
    UVL(from_str=model).to_smt()
except ValueError as e:
    out["risky_refused"] = "risky" in str(e)
out["clones"] = "P@2" in UVL(from_str=model, risky=True).to_smt()
out["clauses"] = len(UVL(from_str="features\\n    Root\\n        optional\\n            A\\n").to_cnf().clauses)
print(json.dumps(out))
"""


def _wheel(pattern):
    found = glob.glob(os.path.join(DIST, pattern))
    assert found, f"no {pattern} in dist/: run scripts/release.sh first"
    return found[0]


def test_native_wheel_in_a_clean_environment(tmp_path):
    env_dir = tmp_path / "venv"
    venv.EnvBuilder(with_pip=True).create(env_dir)
    python = env_dir / "bin" / "python"
    # python-sat comes from the current environment, so no network is needed.
    # Its path comes after the venv's own, which holds the wheel.
    site = subprocess.run(
        [
            str(python),
            "-c",
            "import sysconfig; print(sysconfig.get_paths()['purelib'])",
        ],
        capture_output=True,
        text=True,
    ).stdout.strip()
    (pathlib.Path(site) / "outer.pth").write_text(
        "\n".join(sysconfig.get_paths()[k] for k in ("purelib", "platlib")) + "\n"
    )
    subprocess.run(
        [
            str(python),
            "-m",
            "pip",
            "install",
            "--no-deps",
            "--no-index",
            "-q",
            _wheel("uvllang-*-manylinux*_x86_64.whl"),
        ],
        check=True,
        capture_output=True,
    )
    result = subprocess.run(
        [str(python), "-c", _NATIVE_SCRIPT],
        cwd=tmp_path,  # not the checkout
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, result.stderr
    out = json.loads(result.stdout.strip().splitlines()[-1])
    assert str(env_dir) in out["lib"], "the library did not come from the wheel"
    assert out["risky_refused"] and out["clones"] and out["clauses"] > 0
    for tool in ("uvl2cnf", "uvl2smt", "uvl2uvl", "uvl2old", "any2uvl"):
        version = subprocess.run(
            [str(env_dir / "bin" / tool), "--version"], capture_output=True, text=True
        )
        assert version.stderr.startswith(tool), version


def test_pyodide_wheel_in_a_real_runtime():
    require("node")
    require("pyodide")
    dist = subprocess.run(
        ["pyodide", "config", "get", "dist_dir"], capture_output=True, text=True
    ).stdout.strip()
    result = subprocess.run(
        [
            "node",
            os.path.join(ROOT, "tests", "pyodide_wheel.mjs"),
            dist,
            _wheel("uvllang-*-pyemscripten_*_wasm32.whl"),
        ],
        capture_output=True,
        text=True,
        timeout=600,
    )
    assert result.returncode == 0, result.stderr + result.stdout
    out = json.loads(result.stdout.strip().splitlines()[-1])
    assert out == {
        "risky_refused": True,
        "clones": True,
        "limit": True,
        "dimacs_lines": out["dimacs_lines"],
        "featureide": True,
    }
    assert out["dimacs_lines"] > 3
