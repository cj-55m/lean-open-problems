# mo-499750: partial results

**Problem (lefttosolve.com id `mo-499750`).** Some odd prime p has the last two base-p digits of k summing to at least p (all k > 78).

**Status (2026-11-28): not solved.** Proved: 78 < k < 100079, a large-prime key lemma, residue classes for p = 3, 5, 7. Open: general k. A draft reduction (R1) is in unsubmitted/reductions/.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `h_mo-499750_split__split_partial.lean` | `main_of_residual`: Reduction: `main` follows from the residual statement for `k ≥ 100079` lying in none of the classes handled above. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `v2_h_mo-499750_C__v2C_partial_499750.lean` | `sq_dvd_not_witness`: No finite set of primes can suffice: `k` divisible by `p * p` is never witnessed by `p`. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `red_06__red06_R1b.lean` (moved to `unverified/partial-results/mo-499750/red_06__red06_R1b.lean`) | did not pass the re-check in this assembly (error or timeout) | FAIL (re-checked 2026-11-28): oma_lean_check.sh: errors=1 sorry_decls=0; oma_check_reduction.sh: VERDICT: FAIL |

Related draft reductions (packaging these partial results in the site's reduction format, not submitted): `unsubmitted/reductions/mo-499750.R1.lean`.

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `h_mo-499750_prove`

OPEN

- **Numerical check:** for every k up to 3,000,000 the only failures are k in {1, 2, 3, 4, 6, 10, 11, 12, 15, 28, 29, 30, 36, 58, 60, 78}. This matches the statement's claim that 78 is the last exception. The smallest witness prime never exceeds 89 in that range (reached at k = 1326341).
- **Why no finite set of primes can work:** whether p works depends only on k mod p², and k ≡ 0 mod p² always fails. By the Chinese remainder theorem, for any finite set of odd primes there are infinitely many k that fail all of them. A proof by finite case analysis or `decide` is therefore impossible.
- **What the large primes would need:** for p > sqrt(k), write a = k / p; the condition holds exactly when (a+1)·p lies in [k+1, k+a]. So one needs an integer in (k, k + sqrt(k)] of the form m·p with p prime, p ≥ m, and offset from k below m. That is an explicit, all-k result about large prime factors in intervals of length sqrt(k), which is not in Mathlib and not known in effective form.
- **What the small primes would need:** for p ≤ sqrt(k), one would need equidistribution of k mod p² jointly over many primes, which is sieve-strength and also unavailable.

Files are in <repo>/pipeline/attempts/swarm200/h_mo-499750_prove/:
- chk_h499750.py (the numeric check; no Lean file was produced)

### Job `h_mo-499750_refute`

OPEN

Refute/audit of mo-499750 found no counterexample and no formalization bug; nothing was submitted.

- **Formalization audit:** `main` reads `∀ k : ℕ, 78 < k → ∃ p, p.Prime ∧ p ≠ 2 ∧ p ≤ k % p + k / p % p`. This matches the intended conjecture literally: `k % p` and `(k / p) % p` are exactly the last two base-p digits, with a missing digit as 0. No Nat subtraction, sInf, tsum or junk values are involved, and the quantifier order is correct, so it is neither vacuous nor easier than intended.
- **Counterexample search:** an exhaustive search over every k in [79, 1.2·10^10] found none. The smallest odd witness prime grows very slowly, with record values:

  | k | smallest witness p |
  |---|---|
  | 1206153 | 79 |
  | 1326341 | 89 |
  | 4071782 | 103 |
  | 44161580 | 109 |
  | 171877995 | 131 |
  | 966437835 | 149 |

- **Why refutation is implausible:** each odd prime p succeeds for a fraction (p-1)/(2p) of residues mod p², so a counterexample would have to fail for all primes at once. The negation is not provable by any finite check, and a proof needs a covering-type argument over all k, so it stays open, as the scouts judged.

Files are in <repo>/pipeline/attempts/swarm200/h_mo-499750_refute/:
- srch.c
- srch

### Job `h_mo-499750_split`

PARTIAL bounded range 78 < k < 100079, a large-prime key lemma and the residue classes for p = 3, 5, 7 are proved in Lean; the general statement remains open.

**Formalization check:** not a BUG and not vacuous. `k % p` and `k / p % p` are the last two base-p digits and the hypotheses are consistent. A Python search over 1 ≤ k < 2,000,000 found the last failure at k = 78 (16 failures in total, all ≤ 78). The largest least-witness prime in that range is 89, at k = 1326341.

**Why no full proof:** for p > sqrt(k) the condition is equivalent to k + j = m·p with 1 ≤ j < m ≤ p. Small primes each cover only (p−1)/(2p) of the residues mod p², so by CRT no finite set of primes covers every k. A full proof would need a number near k with a prime factor at least its square root, which is a smooth-numbers-in-short-intervals statement outside Mathlib's reach.

**Proved** in `<repo>/pipeline/attempts/swarm200/h_mo-499750_split/split_partial.lean` (compiles with `oma_lean_check.sh`: errors=0, sorry_decls=0, 124 s; no `native_decide`), with `P k` denoting the conclusion of `main` for a single k:
- **`bounded`**: `78 < k → k < 100079 → P k`, by `decide +kernel` on a checker over the odd primes 3..89 with a soundness proof.
- **`large_prime`**: if `k + j = m * p` with p an odd prime and `1 ≤ j < m ≤ p`, then `P k`.
- **`two_p_sub_one`**: `P (2 * p - 1)` for every odd prime p.
- **`mod3`, `mod5`, `mod7`**: `P k` when the last two base-p digits of k sum to at least p for p = 3 (k % 9 ∈ {5, 7, 8}), p = 5 (condition on k % 25) or p = 7 (condition on k % 49).
- **`main_of_residual`**: `main` follows from the residual statement below.

**Residual (open):** `P k` for all k ≥ 100079 with k % 9 ∉ {5, 7, 8}, base-5 last-two-digit sum < 5 and base-7 last-two-digit sum < 7. That is 2520 of the 11025 classes mod 11025, about 22.9% of k. Adding more small primes shrinks the density by a factor (p+1)/(2p) each but never to zero.

### Job `v2_h_mo-499750_A`

OPEN

**What the first wave left.** `<repo>/pipeline/attempts/swarm200/h_mo-499750_split/split_partial.lean` has `bounded` (78 < k < 100079 by `decide +kernel`), `large_prime`, the mod 9/25/49 class lemmas and `main_of_residual`. I did not recompile it. The residual is every k ≥ 100079 outside the classes handled by p = 3, 5, 7, which is essentially the whole problem.

**Why the residual does not close.**
- **No finite prime set works.** For any finite set S of odd primes, every k divisible by the product of p² over S has both digits 0 for each p in S, so the witness prime must grow with k. A covering or residue-class proof is therefore impossible; the first wave's mod 3/5/7 split cannot be extended to finish.
- **Primes above sqrt(k) need a short-interval result that is not known.** Such a p is a witness exactly when some multiple m·p lies in (k, k+m-1] with m ≤ p (the `large_prime` lemma, which is an iff in this range). That requires an integer in (k, k+j] with j < sqrt(k) having a prime factor p ≥ sqrt(k) and cofactor larger than j. As far as I recall, the known results on large prime factors in short intervals need length about k^(1/2) and are far from this; this is from memory, not checked.
- **Primes below sqrt(k) need exponential-sum estimates.** One would need the last two base-p digits of k to be equidistributed over primes p near k^θ, a Vinogradov-type estimate over primes. That is asymptotic, has no explicit constants, and leaves an uncheckable gap between 100079 and the threshold; it is not formalizable here.

**Numerical evidence.** The first-wave tester `h_mo-499750_refute/srch`, cut off at 100 seconds on a run to 2·10^7, printed no counterexample and reached at least k = 4071782. The least witness grows very slowly; the records are:

| k | least witness p |
|---|---|
| 42603 | 67 |
| 64795 | 71 |
| 383526 | 73 |
| 1206153 | 79 |
| 1326341 | 89 |
| 4071782 | 103 |

So the conjecture looks true, but only heuristically.

I wrote no new files; the work dir `<repo>/pipeline/attempts/swarm200/v2_h_mo-499750_A/` is empty. The statement is not vacuous or buggy.

### Job `v2_h_mo-499750_C`

OPEN

**Why no strengthening closes it**
- **No finite prime set works.** If `p*p ∣ k` then `p` is never a witness, so by CRT any fixed list of primes misses infinitely many `k`. Any stronger inductive statement must therefore use primes that grow with `k`.
- **Large primes need a short-interval fact.** For `k < p*p`, `p` is a witness exactly when `k + j = m*p` for some `1 ≤ j < m ≤ p`. Guaranteeing such a prime for every `k` means some `k + j` with small `j` has a prime factor `p ≥ √(k+j)` whose cofactor exceeds `j`.
- **Conclusion.** I found no way to get that for adversarial `k` (for example `k` divisible by many small prime squares) from Mathlib; it looks like a primes-in-short-intervals or smooth-number result. I judge the problem genuinely open and found no formalization bug or vacuity.

**What is proved in Lean** (compiles with 0 errors, 0 sorry under `oma_lean_check.sh`; it is the first-wave split file plus two new lemmas):
- `bounded`: the conjecture holds for `78 < k < 100079`, by `decide +kernel` over the primes up to 89.
- `large_prime`: if `k + j = m*p` with `p` an odd prime and `1 ≤ j < m ≤ p`, then `p` is a witness for `k`.
- `large_prime_conv` (new): the converse for `k < p*p`, giving the exact characterisation above.
- `sq_dvd_not_witness` (new): `p*p ∣ k` implies `p` is not a witness.
- `mod3`, `mod5`, `mod7`, `two_p_sub_one`: residue-class and `k = 2p - 1` cases.
- `main_of_residual`: `main` follows from the residual claim for `k ≥ 100079` whose last two base-3, base-5 and base-7 digits each sum to less than the base.

The file contains no `OMA.solution`, because the residual claim is the open part.

Files are in <repo>/pipeline/attempts/swarm200/v2_h_mo-499750_C:
- v2C_partial_499750.lean

### Job `red_06`

READY mo-499750.R1

The reduction passes the gate: `oma_check_reduction.sh mo-499750.R1` printed VERDICT: PASS (lint ok, compiles, only the standard axioms). Nothing was submitted. `mo-499750.R1` is the first reduction for this id, because no reductions for mo-499750 exist yet in `oma/reductions/`.

- **Proved in `main`:**
  - The conjecture for 78 < k < 100079, by kernel computation with the odd primes 3 to 89.
  - The large-prime key lemma: if k + j = m·p with 1 ≤ j < m ≤ p, then p is a witness for k.
  - The converse of that lemma for k < p², so restricting to large primes loses nothing.
  - The step that combines these: the prime from H2 is odd and meets the key lemma's conditions.
- **H1:** the original statement on the finite range 100079 ≤ k < 10^6.
- **H2:** for every k ≥ 10^6 there is a prime p with k < p² ≤ 4k and some j ≥ 1 with p·j ≤ k and p dividing k + j. This drops the base-p digits and asks only about primes between √k and 2√k.
- **Evidence:** an exhaustive C search of the H2 condition (window √k < p ≤ 2√k) found 24 failures, all at k ≤ 1040, and none for 1041 ≤ k ≤ 10^8. An H2 witness is also a witness for the original statement, so this covers H1's range as well.
- **Worth judgment:** I think this moves real difficulty. H2 is a cleaner large-prime statement than the target, and `main` carries the bounded range and the key lemma.
- **Larger bounded range:** an earlier agent's version with the range up to 1000079 failed the gate with a kernel deterministic timeout, so I used the 100079 version.

The p = 3, 5, 7 residue results are not used in this reduction.

Files:
- <repo>/pipeline/reductions_out/mo-499750.R1.lean
- <repo>/pipeline/reductions_out/mo-499750.R1.body.md
- Work dir: <repo>/pipeline/attempts/swarm200/red_06/ (`red06_R1.lean`, `red06_win.c`, `red06_win_1e8.txt`, `red06_chk_R1.log`; the failed larger-range attempt is `red06_R1b.lean`)
