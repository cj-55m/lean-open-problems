#!/usr/bin/env bash
# Verify a claimed proof of a formal-conjectures statement.
#
#   verify.sh <problem-module | challenge.lean> <target-decl> <solution.lean>
#   e.g. verify.sh 'FormalConjectures.ErdosProblems.«1»' Erdos1.erdos_1.variants.weaker attempts/x/Solution.lean
#
# The solution file must define `FrontierAttempt.solution` whose type is the target's type.
# PASS requires all of:
#   1. no banned tokens in the source (sorry, axiom, native_decide, metaprogramming, ...)
#   2. the file compiles with no errors
#   3. `FrontierAttempt.solution` has exactly the type of the untouched target statement
#   4. `#print axioms` shows only propext / Classical.choice / Quot.sound
#   5. leanchecker replays the compiled module through the kernel
# Exit code 0 = PASS, 1 = FAIL. Prints a one-line verdict last.
set -uo pipefail
export PATH="$HOME/.elan/bin:$PATH"
REPO="$(cd "$(dirname "$0")/../formal-conjectures" && pwd)"
MOD="$1"; [ -f "$MOD" ] && MOD="$(realpath "$MOD")"; DECL="$2"; SOL="$(realpath "$3")"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/frontier-verify.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT
fail() { echo "VERDICT: FAIL — $1"; exit 1; }

# 0. the statement repo must be pristine (agents must not edit problem statements)
if [ -n "$(git -C "$REPO" status --porcelain -- FormalConjectures FormalConjecturesUtil FormalConjecturesForMathlib lakefile.toml lean-toolchain)" ]; then
  fail "formal-conjectures repo has local modifications (statements must stay untouched)"
fi

# 1. banned tokens (defence in depth; comments are stripped first)
python3 - "$SOL" <<'PY' || fail "banned token in source"
import re, sys
src = open(sys.argv[1], encoding="utf-8").read()
src = re.sub(r"/-.*?-/", " ", src, flags=re.S)
src = re.sub(r"--[^\n]*", " ", src)
banned = [r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"native_decide", r"\bunsafe\b", r"implemented_by",
          r"\bextern\b", r"\bmacro\b", r"\bmacro_rules\b", r"\belab\b", r"\belab_rules\b", r"\bsyntax\b",
          r"\bnotation\b", r"run_cmd", r"run_meta", r"run_elab", r"skipKernelTC", r"set_option\s+debug",
          r"addDecl", r"ofReduceBool", r"trustCompiler", r"\bopaque\b", r"\binitialize\b", r"csimp",
          r"local\s+instance", r"\bLean\.Elab\b", r"\bLean\.Meta\b", r"^\s*module\b"]
hits = [b for b in banned if re.search(b, src, flags=re.M)]
if hits:
    print("banned tokens:", hits); sys.exit(1)
if not re.search(r"\btheorem\s+solution\b", src):
    print("no `theorem solution` found"); sys.exit(1)
PY

cd "$REPO"
cp "$SOL" "$WORK/Solution.lean"
LP="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$WORK:$LP"

# 1b. the challenge may be a standalone .lean file we control instead of a repo module
if [ -f "$MOD" ]; then
  cp "$MOD" "$WORK/Challenge.lean"
  lean --root="$WORK" -o "$WORK/Challenge.olean" "$WORK/Challenge.lean" >"$WORK/ch.log" 2>&1 \
    || { head -20 "$WORK/ch.log"; fail "challenge file does not compile"; }
  MOD=Challenge
fi

# 2. compile the solution
echo "[verify] compiling solution…" >&2
if ! lean --root="$WORK" -o "$WORK/Solution.olean" "$WORK/Solution.lean" >"$WORK/sol.log" 2>&1; then
  head -30 "$WORK/sol.log"
  fail "solution does not compile"
fi
grep -q "declaration uses 'sorry'\|declaration uses \`sorry\`" "$WORK/sol.log" && fail "solution uses sorry"

echo "[verify] statement + axiom check…" >&2
# 3+4. type identity against the untouched statement, and axiom audit, in a file we control
cat >"$WORK/Check.lean" <<EOF
import $MOD
import Solution
example : type_of% @$DECL := @FrontierAttempt.solution
#print axioms FrontierAttempt.solution
EOF
if ! lean --root="$WORK" "$WORK/Check.lean" >"$WORK/check.log" 2>&1; then
  head -20 "$WORK/check.log"
  fail "statement mismatch: FrontierAttempt.solution does not have the type of $DECL"
fi
AX="$(tr '\n' ' ' <"$WORK/check.log")"
echo "axioms: $AX"
case "$AX" in
  *"does not depend on any axioms"*) ;;
  *"depends on axioms: ["*)
    LIST="$(echo "$AX" | sed -E 's/.*depends on axioms: \[([^]]*)\].*/\1/' | tr ',' '\n' | tr -d ' ' | sort -u)"
    BAD="$(echo "$LIST" | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)"
    [ -n "$BAD" ] && fail "non-standard axioms: $(echo $BAD)" ;;
  *) fail "could not read axiom report" ;;
esac

echo "[verify] kernel replay…" >&2
# 5. independent kernel replay of the compiled module
if ! leanchecker Solution >"$WORK/replay.log" 2>&1; then
  head -10 "$WORK/replay.log"
  fail "leanchecker kernel replay rejected the module"
fi

echo "VERDICT: PASS — $DECL proved; standard axioms only; kernel replay ok"
