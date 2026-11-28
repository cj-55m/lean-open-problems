# oeis-a286885: partial results

**Problem (lefttosolve.com id `oeis-a286885`).** A286885: every 6n + 1 is x^2 + 3y^2 + 54z^2 with x, y, z natural numbers.

**Status (2026-11-28): not solved.** Proved: all n < 300 and a reduction lemma. Open: general n.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `v2_n_oeis-a286885_prove__a286885_partial.lean` | `reduction`: Reduction: it suffices to write `6n+1 = x^2 + 3t` with `t = y^2 + 2w^2`, `t % 3 = 1`. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `v2_n_oeis-a286885_audit`

OPEN

**Audit of `oeis-a286885`: no counterexample, no formalization bug, nothing submitted.**

- **Statement read literally:** `∀ n : ℕ, ∃ x y z : ℕ, x^2 + 3*y^2 + 54*z^2 = 6*n + 1`. It has no Nat subtraction, division, `sInf`, `tsum` or junk values, and the quantifier order is correct. It matches Sun's conjecture that a(n) > 0 for all n ≥ 0, and n = 0 is covered by (1,0,0). It is not vacuous, so this is not a BUG.
- **Refutation search:** an exhaustive C search found zero values 6n+1 ≤ 300,000,002 (all n ≤ 5·10^7) that are not represented. No disproof is available.
- **Why it is not proved:** a proof would have to show that a specific ternary quadratic form represents every integer in the progression 6n+1. That needs genus / spinor-genus or modular-forms theory for ternary forms, which I believe is absent from Mathlib (not checked), and there is no elementary descent visible. Results of this type exist in the literature (Wu–Sun on diagonal ternary forms, from memory), but I did not check whether this particular form is covered.

Files are in `<repo>/pipeline/attempts/swarm200/v2_n_oeis-a286885_audit/`:
- `chk_a286885.c` (the search, with its binary `chk_a286885`)
- `chk_a286885.py` (unused; numpy is not installed)

### Job `v2_n_oeis-a286885_prove`

PARTIAL — only the bounded case `n < 300` and a reduction lemma are proved in Lean; the full statement is not proved and nothing was submitted.

**Statement:** `∀ n, ∃ x y z : ℕ, x^2 + 3y^2 + 54z^2 = 6n + 1` (Zhi-Wei Sun's 2017 conjecture, OEIS A286885). The formalization is faithful, with no vacuity or bug.

**Numerics:** an exhaustive search finds a representation for every `m ≡ 1 (mod 6)` up to 3,000,000. There is no counterexample, so the statement is not FALSE.

**What blocked the full proof:**
- The problem is equivalent to writing `m = 6n+1` as `x^2 + 3(y^2 + 2w^2)` with `y^2 + 2w^2 ≡ 1 (mod 3)`, since that congruence forces `3 | w`.
- In other words, it needs a representation by the form `x^2 + 3y^2 + 6w^2` with the extra condition `x^2 ≡ m − 3 (mod 9)`.
- I found no elementary argument for that congruence-restricted representation; as far as I can tell it needs genus-level theory of ternary quadratic forms, and `(1,3,54)` is, from memory, not on Dickson's list of regular diagonal forms.
- Mathlib has none of this: a grep for three-squares results found nothing, only the four-squares theorem is there.
- I am not certain whether the conjecture has since been settled in the literature (possibly in Wu–Sun's work on arithmetic progressions and diagonal ternary forms); either way such a proof would rest on machinery far outside Mathlib.

**Lean partial** (compiles with `oma_lean_check.sh`: 0 errors, 0 sorries, 45 s):
- `OMA.A286885Partial.bounded`: the statement for all `n < 300`, by `decide +kernel` over a Bool search.
- `OMA.A286885Partial.reduction`: if `x^2 + 3(y^2 + 2w^2) = m` and `(y^2 + 2w^2) % 3 = 1`, then `∃ z, x^2 + 3y^2 + 54z^2 = m`.

Files are in `<repo>/pipeline/attempts/swarm200/v2_n_oeis-a286885_prove/`:
- `a286885_partial.lean`
- `num.py`
