#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rmdir "$out" 2>/dev/null || true' EXIT
trap 'exit 1' HUP INT TERM
c++ -O3 -std=c++17 strip_checker.cpp -o "$out/strip-check"
cc -O3 -std=gnu11 width_checker.c -o "$out/width-check"
"$out/strip-check"
"$out/width-check"
unlink "$out/strip-check"
unlink "$out/width-check"
