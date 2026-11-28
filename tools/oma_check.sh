#!/usr/bin/env bash
# Local gate for a lefttosolve.com submission, mirroring the site's tools/lint.py + tools/check.sh
# (without rebuilding libraries, so it is safe to run concurrently).
#   oma_check.sh <problem-id> <file.lean>      e.g. oma_check.sh oeis-a000033 work/oeis-a000033.lean
# The file must be in the site's format: first line `import <module lint reports>`, exactly one
# `theorem OMA.solution : type_of% @<decl> := ...`. Last stdout line is `VERDICT: PASS|FAIL — …`.
set -uo pipefail
export PATH="$HOME/.elan/bin:$PATH"
OMA="$(cd "$(dirname "$0")/../oma" && pwd)"; FC="$OMA/.oma/formal-conjectures"
ID="$1"; SRC="$(realpath "$2")"
W="$(mktemp -d "${TMPDIR:-/tmp}/oma-check.XXXXXX")"; trap 'rm -rf "$W"' EXIT
mkdir -p "$W/proofs"; cp "$SRC" "$W/proofs/$ID.lean"
# lint.py resolves paths relative to the repo root: run it from a shadow root that shares the repo's data
ln -s "$OMA/data" "$W/data"; ln -s "$OMA/statements" "$W/statements"; ln -s "$OMA/reductions" "$W/reductions"; ln -s "$OMA/tools" "$W/tools"
LINT="$(cd "$W" && python3 -I tools/lint.py "proofs/$ID.lean" data/catalog.json)"; RC=$?
if [ $RC -ne 0 ]; then echo "$LINT"; echo "VERDICT: FAIL — lint rejected (see errors above)"; exit 1; fi
THM="$(python3 -I -c 'import json,sys;print(json.loads(sys.argv[1])["theorem"])' "$LINT")"
cd "$FC"
{ cat "$SRC"; printf '\n#print axioms %s\n' "$THM"; } > "$W/Sub.lean"
LOG="$(timeout "${LEAN_TIMEOUT:-1800}" lake env lean --root="$W" "$W/Sub.lean" 2>&1)"; RC=$?
echo "$LOG" | grep -v "^$" | head -"${LEAN_LINES:-60}"
[ $RC -eq 124 ] && { echo "VERDICT: FAIL — timeout (site limit is 30 minutes)"; exit 1; }
[ $RC -ne 0 ] && { echo "VERDICT: FAIL — does not compile"; exit 1; }
echo "$LOG" | grep -qE "(^|:)[0-9]+:[0-9]+: error" && { echo "VERDICT: FAIL — compiler errors"; exit 1; }
AX="$(echo "$LOG" | tr '\n' ' ' | sed -nE "s/.*'$THM' depends on axioms: \[([^]]*)\].*/\1/p")"
if [ -z "$AX" ]; then echo "$LOG" | grep -q "'$THM' does not depend on any axioms" || { echo "VERDICT: FAIL — no axiom report"; exit 1; }; fi
BAD="$(echo "$AX" | tr ',' '\n' | tr -d ' ' | grep -vxE 'propext|Classical\.choice|Quot\.sound|' || true)"
[ -n "$BAD" ] && { echo "VERDICT: FAIL — forbidden axioms: $(echo $BAD)"; exit 1; }
echo "VERDICT: PASS — $ID: lint ok, compiles, axioms within propext/Classical.choice/Quot.sound"
