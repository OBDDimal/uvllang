#!/usr/bin/env bash
# Builds what `twine upload` needs: the sdist, the native wheel and a
# Pyodide wheel, left in dist/ and checked with `twine check`. It aborts
# before building if a tool for the Pyodide step is missing, so that dist/
# is never silently incomplete. Pass --skip-pyodide to leave that step out.
#
# The native wheel is tagged manylinux2014 directly by setup.py's
# bdist_wheel (the Zig artifacts are fully statically linked -- no
# PT_INTERP, no NEEDED entries, no libc dependency at all -- so they run
# on any Linux and no auditwheel repair is needed).
#
# Does not upload anything. Once dist/ looks right, run yourself:
#   twine upload dist/*
#
# Usage: scripts/release.sh [--skip-pyodide]

set -euo pipefail
cd "$(dirname "$0")/.."

skip_pyodide=0
for arg in "$@"; do
    case "$arg" in
        --skip-pyodide) skip_pyodide=1 ;;
        *) echo "unknown argument: $arg" >&2; exit 1 ;;
    esac
done

# pyodide-build ships its own correctly-pinned Emscripten in its
# xbuildenv but does NOT put it on PATH -- `pyodide build` just checks
# whatever `emcc` PATH resolves to and aborts on a version mismatch. The
# build step below prepends the xbuildenv's emscripten dir so a system
# emcc (very likely a different version) doesn't win.
if [ "$skip_pyodide" = 0 ] && ! command -v pyodide >/dev/null 2>&1; then
    cat <<'EOF' >&2
error: pyodide-build not found -- can't produce the Pyodide wheel.
  Install with: pip install pyodide-build
  Then install its own (correctly-versioned) Emscripten -- do not rely on
  a system/distro package, which is very likely a mismatched version:
    pyodide xbuildenv install-emscripten
  (see README.md#pyodide--webassembly).
  Pass --skip-pyodide to build only the native wheel(s) instead.
EOF
    exit 1
fi

# uvllang/_zig_libs/ is build output (setup.py's _bundle_lib() populates
# it as a side effect so package_data can ship it -- see uvllang/_zig.py's
# module docstring), not source -- clean up whatever's left over from a
# previous run before starting, and again on exit regardless of outcome,
# so it never lingers in the working tree between release builds (its
# presence doesn't break a dev checkout's own `zig build` -- _zig.py
# checks parser/zig-out/lib first specifically for this -- but a stale
# leftover here is still confusing to find later).
trap 'rm -rf uvllang/_zig_libs' EXIT
rm -rf dist build ./*.egg-info uvllang/_zig_libs
mkdir -p dist

echo "==> sdist + native wheel (python -m build)"
python3 -m build

if [ "$skip_pyodide" = 0 ]; then
    echo "==> Pyodide/wasm32 wheel (pyodide build)"
    emscripten_dir=$(pyodide config get emscripten_dir)
    if [ -z "$emscripten_dir" ] || [ ! -x "$emscripten_dir/emcc" ]; then
        echo "error: emscripten xbuildenv not installed -- run: pyodide xbuildenv install-emscripten" >&2
        exit 1
    fi
    PATH="$emscripten_dir:$PATH" pyodide build

    # `pyodide build` runs `zig build -Dpyodide=true` directly in parser/,
    # which overwrites parser/zig-out/lib/libuvlparser.so with the wasm
    # build. Rebuild the native one so a dev checkout's own `import
    # uvllang` (which looks in parser/zig-out/lib first -- see
    # uvllang/_zig.py) isn't left pointed at a wasm .so after this script
    # finishes.
    echo "==> restoring native libuvlparser.so (parser/zig-out/lib)"
    (cd parser && zig build)
fi

echo "==> twine check"
python3 -m twine check dist/*

echo
echo "dist/ is ready -- nothing was uploaded. Review it, then run:"
echo "    twine upload dist/*"
ls -la dist/
