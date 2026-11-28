#!/usr/bin/env bash
# Assemble the R2 reduction: header + H defs, the lemma section of the merged R1 (verbatim), R2 lemmas + main.
D="$(cd "$(dirname "$0")" && pwd)"
R1="$D/../../../../oma/reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R1.lean"
OUT="$D/WrittenOnTheWallII.GraphConjecture40.conjecture40.R2.lean"
{ cat "$D/head.lean"; sed -n '43,2259p' "$R1"; cat "$D/tail.lean"; } > "$OUT"
echo "$OUT"
