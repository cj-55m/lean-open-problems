# Frontier attempt protocol

Goal: a Lean 4 proof, accepted by `verify.sh`, of a statement marked `research open` in
`../formal-conjectures` — proved exactly as written, with the statement repo untouched.

## Layout (per problem `<slug>`)
    attempts/<slug>/TARGET.md        module, decl, statement, why it was picked, known literature
    attempts/<slug>/BOARD.md         shared blackboard: strategies tried, dead ends, insights (append-only)
    attempts/<slug>/Lib.lean         shared library of VERIFIED lemmas (sorry-free; orchestrator merges)
    attempts/<slug>/<agent>/         one private work dir per agent
    attempts/<slug>/<agent>/Solution.lean   candidate final proof

## Rules
1. Never edit anything under `../formal-conjectures`. `verify.sh` fails if that repo is dirty.
2. `Solution.lean` is a single self-contained file:
       import <problem module>
       namespace FrontierAttempt
       ... helper lemmas ...
       theorem solution : <the target statement> := ...
       end FrontierAttempt
   Copy needed lemmas from `Lib.lean` into it. No `sorry`, `axiom`, `native_decide`, macros or
   metaprogramming (see the banned list in `verify.sh`). `decide`/`norm_num`/`simp`/`omega` are fine.
3. Iterate with `./lean_check.sh <file>` (sorry allowed). The only thing that counts as success is
       ./verify.sh '<module>' <decl> attempts/<slug>/<agent>/Solution.lean   →  VERDICT: PASS
   Paste the verdict line verbatim in your report. Never report a proof you did not run through it.
4. A proved intermediate lemma is a result. Put sorry-free, compiling lemmas in
   `<agent>/Lemmas.lean` with a docstring saying what each is for; the orchestrator merges them
   into `Lib.lean` after re-checking.
5. Before stopping, append to `BOARD.md`: what you tried, exactly where it broke (the Lean goal or
   the mathematical obstruction), and what you would try next. Dead ends are as valuable as lemmas.
6. If the statement turns out to be provable only because of a formalization artefact (junk value,
   vacuous quantifier), say so explicitly — that is a bug report, not a solution of the conjecture.

## Tools
- Search Mathlib: `rg` in `../formal-conjectures/.lake/packages/mathlib`, plus `exact?`, `apply?`,
  `rw?`, `simp?` inside Lean. Loogle (https://loogle.lean-lang.org/json?q=…) and LeanSearch are
  usable over HTTP for lemma-name lookup.
- Reference playbooks (open source, read-only): `../lean4-skills/plugins/lean4/skills/`.
- Python/sympy/SAT for experiments and witness search; then certify the witness in Lean.

## Two challenge modes
- **Repo module** (open problems): `verify.sh 'FormalConjectures.X.«n»' Ns.decl Solution.lean`; the
  solution imports that module and uses its definitions directly.
- **Standalone challenge file** (calibration): `verify.sh path/to/Challenge.lean decl Solution.lean`;
  the solution does `import Mathlib` and restates the challenge's definitions with identical bodies
  inside `namespace FrontierAttempt`. The gate checks `solution` against the challenge theorem's
  type up to definitional unfolding, so a restated definition with a different body fails.
`verify.sh` prints stage progress on stderr; only the last stdout line (`VERDICT: …`) is the result.

## lefttosolve.com mode (problems stated in ../oma/statements/<id>.lean)
- Iterate with `./oma_lean_check.sh <file>`; final gate `./oma_check.sh <id> <file>` → `VERDICT: PASS`.
- File format (site rules, enforced by lint): first line `import OMAStatements.S_<id with non-alphanumerics → _>`,
  then `import Mathlib`; exactly one `theorem OMA.solution : type_of% @OMA.S_<…>.main := …`; helper
  lemmas/defs allowed (put them in `namespace OMA.<Something>`); NO double-quote characters, no `#…`
  commands, no `attribute`, `macro`, `notation`, `syntax`, `elab`, `partial`, `meta`, `sorry`,
  `native_decide`, `axiom`. Under 512 KiB; must compile in under 30 minutes.
- Never edit anything under ../oma (read-only reference: statements/, proofs/ for style, reductions/).
