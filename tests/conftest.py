"""Shared fixtures: repo paths and the (session-cached) Zig builds.

`zig build` is run once per session for the native binaries, and once per
distinct option set for the isolated wasm builds (Pyodide, standalone JS),
instead of once per test module.
"""

import os
import shutil
import subprocess

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PARSER_DIR = os.path.join(ROOT, "parser")
EXAMPLES = os.path.join(ROOT, "examples")


def unavailable(what):
    """A test dependency (tool, browser, build environment) is missing. That
    is a failure, not a quiet skip: a green run must mean everything ran.
    Set UVL_ALLOW_SKIP=1 to skip such tests deliberately."""
    if os.environ.get("UVL_ALLOW_SKIP"):
        pytest.skip(what)
    pytest.fail(
        f"{what} (install it, or set UVL_ALLOW_SKIP=1 to skip these tests)",
        pytrace=False,
    )


def require(tool):
    if shutil.which(tool) is None:
        unavailable(f"{tool} not available")


@pytest.fixture(autouse=True)
def _report_warnings_again():
    """Each test sees the warnings of a model again."""
    from uvllang import uvl

    uvl._reported.clear()


@pytest.fixture(scope="session")
def native_bin():
    """`native_bin("any2uvl")` -> path of that `zig build` binary. The build
    runs once; it deliberately doesn't pass -Doptimize, since a dev
    checkout puts these very binaries on PATH (see README.md#installation)
    and the build's own default (`fast`) is what should ship."""
    require("zig")
    subprocess.run(
        ["zig", "build"], cwd=PARSER_DIR, check=True, capture_output=True, text=True
    )

    def get(name):
        path = os.path.join(PARSER_DIR, "zig-out", "bin", name)
        assert os.path.exists(path), f"{name} was not produced by `zig build`"
        return path

    return get


@pytest.fixture(scope="session")
def uvl2cnf_bin(native_bin):
    return native_bin("uvl2cnf")


@pytest.fixture(scope="session")
def uvl2smt_bin(native_bin):
    return native_bin("uvl2smt")


@pytest.fixture(scope="session")
def uvl2old_bin(native_bin):
    return native_bin("uvl2old")


@pytest.fixture(scope="session")
def any2uvl_bin(native_bin):
    return native_bin("any2uvl")


@pytest.fixture(scope="session")
def isolated_build(tmp_path_factory):
    """`isolated_build("-Djs=true", ...)` -> a fresh `--prefix` directory
    holding that build, so it never clobbers parser/zig-out (which the
    native tests load via ctypes). Cached per argument list."""
    require("zig")
    cache = {}

    def build(*args):
        if args not in cache:
            prefix = tmp_path_factory.mktemp("zig-prefix")
            subprocess.run(
                ["zig", "build", *args, "--prefix", str(prefix)],
                cwd=PARSER_DIR,
                check=True,
                capture_output=True,
                text=True,
            )
            cache[args] = prefix
        return cache[args]

    return build
