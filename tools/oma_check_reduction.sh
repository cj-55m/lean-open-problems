#!/usr/bin/env bash
# oma_check_reduction.sh <reduction id, e.g. oeis-a064097.R1> <file.lean> : site lint (type reduction) + compile + axiom audit of main
set -uo pipefail; export PATH="$HOME/.elan/bin:$PATH"
OMA="$(cd "$(dirname "$0")/../oma" && pwd)"; FC="$OMA/.oma/formal-conjectures"; ID="$1"; SRC="$(realpath "$2")"
W="$(mktemp -d "${TMPDIR:-/tmp}"/redchk.XXXXXX)"; mkdir -p "$W/reductions"; ln -s "$OMA/data" "$W/data"; ln -s "$OMA/tools" "$W/tools"; ln -s "$OMA/statements" "$W/statements"; ln -s "$OMA/proofs" "$W/proofs"
for f in "$OMA"/reductions/*.lean; do ln -s "$f" "$W/reductions/" 2>/dev/null; done
[ -e "$W/reductions/$ID.lean" ] && { echo "VERDICT: FAIL — reductions/$ID.lean already exists upstream (pick the next R number)"; exit 1; }
cp "$SRC" "$W/reductions/$ID.lean"
LINT="$(cd "$W" && python3 -I tools/lint.py "reductions/$ID.lean" data/catalog.json)"; echo "$LINT" | python3 -I -c 'import json,sys;d=json.load(sys.stdin);print("lint ok" if d["ok"] else d["errors"]);sys.exit(0 if d["ok"] and d.get("type")=="reduction" else 1)' || { echo "VERDICT: FAIL — lint"; exit 1; }
THM="$(echo "$LINT" | python3 -I -c 'import json,sys;print(json.load(sys.stdin)["theorem"])')"
{ cat "$SRC"; printf '\n#print axioms %s\n' "$THM"; } > "$W/Sub.lean"
LOG="$(cd "$FC" && timeout 1800 lake env lean --root="$W" "$W/Sub.lean" 2>&1)"; RC=$?
echo "$LOG" | grep -E "error|sorry|axioms" -A2 | head -20
[ $RC -ne 0 ] && { echo "VERDICT: FAIL — does not compile"; exit 1; }
echo "$LOG" | grep -q "declaration uses .sorry." && { echo "VERDICT: FAIL — sorry"; exit 1; }
AX="$(echo "$LOG" | tr '\n' ' ' | sed -nE "s/.*'$THM' depends on axioms: \[([^]]*)\].*/\1/p")"
BAD="$(echo "$AX" | tr ',' '\n' | tr -d ' ' | grep -vxE 'propext|Classical\.choice|Quot\.sound|' || true)"
[ -n "$BAD" ] && { echo "VERDICT: FAIL — axioms $BAD"; exit 1; }
echo "VERDICT: PASS — reduction $ID: lint ok, compiles, standard axioms"
