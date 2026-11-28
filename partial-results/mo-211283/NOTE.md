# mo-211283: partial results

**Problem (lefttosolve.com id `mo-211283`).** For n > 0 not a power of 10, the digit sum of n^(k+1) is smaller than that of n^k for infinitely many k.

**Status (2026-11-28): not solved.** Proved: n = 2 only. Open: general n.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `v2_n_mo-211283_prove__partial_n2.lean` | `case_two`: The case `n = 2` of mo-211283. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `v2_n_mo-211283_audit`

OPEN

Audit of `mo-211283` (`<repo>/oma/statements/mo-211283.lean`, theorem `main`): no formalization bug, no counterexample, and no provable negation, so nothing was submitted.

- **Literal reading:** the statement is a faithful rendering of the MathOverflow question.
  - `0 < n` excludes `n = 0`.
  - `∀ j, n ≠ 10 ^ j` excludes exactly the powers of 10, including `10^0 = 1`.
  - The set is `{k | S(n^(k+1)) < S(n^k)}` with `Set.Infinite`.
  - There is no Nat subtraction, `sInf`, `tsum` or junk value involved; `Nat.digits 10` is the genuine decimal digit list, and the quantifier order is correct.
  - It is not vacuous, and no degenerate `n` slips through. Multiples of 10 such as `n = 20` reduce to `S(2^k)`, which is the same hard problem rather than a bug.
- **Counterexample search:** for every `n` in 2..399 that is not a power of 10, I counted decreases of `S(n^k)` over `k < 600`. The minimum was 234 decreases out of 600 (`n = 24` and `n = 240`), and the last decrease always fell at `k ≥ 596`. Decreases occur at roughly 40–50% density with no sign of thinning out, so there is no candidate for a disproof.
- **Why it is open:** a disproof would need some `n` with `S(n^k)` eventually non-decreasing, against all the numerical evidence. A proof would need fine control of the digits of `n^k`; even `S(2^(k+1)) < S(2^k)` infinitely often is, to my knowledge, not known and is far outside Mathlib.

The work directory `<repo>/pipeline/attempts/swarm200/v2_n_mo-211283_audit/` was created but is empty; no Lean file was written.

### Job `v2_n_mo-211283_prove`

PARTIAL n = 2 only (Lean-verified); the full statement `main` is not proved and nothing was submitted.

**Proof idea (n = 2):**
- Suppose the digit sum `f(k) = S(2^k)` is non-decreasing for all `k > K`.
- Since `f(k) ≡ 2^k (mod 9)` and the residues cycle through 1, 2, 4, 8, 7, 5, each step forces a strictly positive minimum increase, totalling at least 27 per 6 steps.
- So `f(30(K+2)) ≥ 108K + 243`.
- But `2^30 < 10^12` bounds the number of digits, giving `f(30m) ≤ 9 · 12m = 108m`, so `f(30(K+2)) ≤ 108K + 216`, a contradiction.

**What blocked the general case:**
- The mod-9 growth argument needs the forced average increase per step to exceed `9·log10(n)`. I checked each residue class mod 9 by hand and only n = 2 clears that bar (for example n = 5 forces 4.5 per step against 6.29 needed, n = 7 forces 6 against 7.6).
- For `n ≡ 1 (mod 9)` or `3 | n` the argument forces no increase at all, so it says nothing (already for n = 3).
- I know of no argument that handles those cases, and the scouts judged the problem hard/open; I agree for the general statement.
- I found no formalization bug: the statement matches the MathOverflow question.

**File:** `<repo>/pipeline/attempts/swarm200/v2_n_mo-211283_prove/partial_n2.lean`
