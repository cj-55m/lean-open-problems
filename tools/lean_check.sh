#!/usr/bin/env bash
# Fast iteration check for a work-in-progress Lean file (NOT the final gate — that is verify.sh).
#   lean_check.sh <file.lean>     → prints errors and sorry warnings; exit 0 iff it compiles
# The file may `import FormalConjectures.…` and Mathlib. `sorry` is allowed here so proofs can be
# built incrementally; the summary line reports how many remain.
set -uo pipefail
export PATH="$HOME/.elan/bin:$PATH"
REPO="${FRONTIER_REPO:-$(cd "$(dirname "$0")/../formal-conjectures" && pwd)}"
F="$(realpath "$1")"; D="$(dirname "$F")"
cd "$REPO"
OUT="$(timeout "${LEAN_TIMEOUT:-900}" lake env lean --root="$D" "$F" 2>&1)"; RC=$?
echo "$OUT" | grep -v "^$\|warning: This file has no module docstring\|Note: This linter can be disabled" | head -"${LEAN_LINES:-80}"
ERR=$(echo "$OUT" | grep -cE "^[^ ]+:[0-9]+:[0-9]+: error")
SORRY=$(echo "$OUT" | grep -c "declaration uses .sorry.")
[ $RC -eq 124 ] && echo "TIMEOUT after ${LEAN_TIMEOUT:-900}s"
echo "SUMMARY: file=$(basename "$F") secs=$SECONDS exit=$RC errors=$ERR sorry_decls=$SORRY"
exit $RC
