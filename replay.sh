#!/bin/sh
# Replay either certificate from scratch, or both in succession.
set -eu
case "${1:-all}" in q41|q42|all) target=${1:-all};; *) echo "Usage: $0 [q41|q42|all]" >&2; exit 2;; esac
cd "$(dirname "$0")"
if [ -n "${LEAN_BIN_DIR:-}" ]; then PATH="$LEAN_BIN_DIR:$PATH"; export PATH; fi
: "${CXX:=c++}"
command -v lean >/dev/null && command -v leanchecker >/dev/null || {
    echo "Install Lean 4.32.2 or set LEAN_BIN_DIR to its bin directory." >&2; exit 1;
}
lean --version
build=$(mktemp -d "${TMPDIR:-/tmp}/halin-replay.XXXXXX")
trap 'rm -rf "$build"' EXIT
trap 'exit 1' HUP INT TERM
check_lean() {
    lean -o "$build/$2.olean" "$1/$2.lean"
    LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}" leanchecker --verbose "$2"
}
if [ "$target" = q41 ] || [ "$target" = all ]; then
    "$CXX" -std=c++17 -O3 q41/guard.cpp -o "$build/guard"
    "$build/guard" "$build/guard.txt"
    cmp q41/guard.txt "$build/guard.txt"
    python3 -B q41/verify.py
    python3 -B q41/geometry_check.py 16
    check_lean q41 HalinBridge
fi
if [ "$target" = q42 ] || [ "$target" = all ]; then
    "$CXX" -std=c++17 -O3 q42/endpoint.cpp -o "$build/endpoint"
    "$build/endpoint" generate "$build/endpoint.cert"
    cmp q42/endpoint.cert "$build/endpoint.cert"
    "$build/endpoint" verify q42/endpoint.cert
    python3 -B q42/check_history.py
    python3 -B q42/check_graphs.py
    check_lean q42 Boundary
fi
