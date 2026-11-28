# mo-364611: partial results

**Problem (lefttosolve.com id `mo-364611`).** Is there a Frechet-Urysohn Tychonoff quotient of a second countable locally compact Hausdorff space that is first countable nowhere?

**Status (2026-11-28): not solved.** Bug witness only: the published statement is vacuously true (empty space). See findings.md #1; no mathematical progress.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

**This directory holds a bug witness, not a partial result:** `mo-364611.vacuous.lean` proves the published statement
with `X = Y = Empty`, which shows that the statement is vacuous (findings.md #1). The repaired statement is in
`unsubmitted/fixes/mo-364611.lean`; we have no proof of it.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `mo-364611.vacuous.lean` | (no docstring; see the agent notes below) | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
