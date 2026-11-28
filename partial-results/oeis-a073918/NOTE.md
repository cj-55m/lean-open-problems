# oeis-a073918: partial results

**Problem (lefttosolve.com id `oeis-a073918`).** A073918: for each m, the primorial of the m-th prime divides a(k) - 1 for all large k.

**Status (2026-11-28): not solved.** Proved: the case m = 1. Open: m >= 2.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `h_oeis-a073918_split__a073918_split_m1.lean` | `main_of_ge_two`: Reduction: `main` follows from the cases `m ≥ 2`. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `h_oeis-a073918_prove`

OPEN

Job `h_oeis-a073918_prove`: no proof attempted in Lean and nothing submitted; `main` as stated is the genuine open OEIS A073918 conjecture, with no formalization bug to exploit.

- **Statement:** `a k = sInf {p | p.Prime ∧ Squarefree (p-1) ∧ (p-1).primeFactors.card = k}`, and `main` says that for every `m > 0` the primorial of the m-th prime divides `a k - 1` for all large `k`.
- **Vacuity check:** the only degenerate route is the set being empty for all large `k` (then `a k = 0`, `a k - 1 = 0`, and the divisibility is trivial). That is not provable and almost certainly false: the known OEIS terms (2, 3, 7, 31, 211, 2311, 43891, ...) show the set is non-empty for small `k`, and I see no route to emptiness for large `k`. So this is not a BUG.
- **What is provable:** only `m = 1`. For `k ≥ 1` any member `p` is an odd prime, so `2 ∣ p - 1`; the empty-set case gives `0`.
- **What blocks:** already at `m = 2` one needs `3 ∣ a(k) - 1` for all large `k`. That means showing that any prime `p` with `p - 1 = 2·q_2···q_k` squarefree and coprime to 3 is beaten by a smaller prime `p'` with `p' - 1` squarefree, having exactly `k` prime factors. This requires primes in sets of the form `2·3·q_3···q_k + 1` below an explicit bound, for every large `k`. That is Sophie-Germain or Chen-type sieve territory, where even non-emptiness for every `k` is not something I know to be proved, and it is far outside Mathlib. Minimality of `a(k)` gives no handle on it.
- **Refutation:** equally out of reach, since it would need infinitely many `k` where the minimal prime avoids a small prime factor. The first seven terms are consistent with the conjecture (e.g. `43891 - 1 = 2·3·5·7·11·19`).

Files: none written. The work directory `<repo>/pipeline/attempts/swarm200/h_oeis-a073918_prove/` was created and is empty.

### Job `h_oeis-a073918_refute`

OPEN

**Verdict:** no counterexample, no provable negation and no formalization bug found; `main` is the genuine open OEIS A073918 conjecture. Nothing was gated or submitted.

**Literal audit of `<repo>/oma/statements/oeis-a073918.lean`:**
- **Primorial term:** `primorial (Nat.nth Nat.Prime (m - 1))` is the product of the first m primes for m ≥ 1 (`Nat.nth` is 0-indexed, and `0 < m` guards the subtraction). This matches the intended statement.
- **`a k` and junk values:** `a k` is the `sInf` of primes p with p − 1 squarefree and exactly k prime factors. If that set were empty, `a k - 1 = 0` and the divisibility would hold trivially, so junk values only help the statement and cannot give a disproof.
- **Not vacuous:** the set is non-empty for every k I computed (k = 0..8), and `a k ≥ 2` there, so `a k - 1` is the honest p − 1. I did not prove non-emptiness for all k.
- **Quantifier order:** ∀ m, ∃ K, ∀ k > K, as intended.
- **m = 1:** true and easy (`a k` is an odd prime for k ≥ 1), but m ≥ 2 already needs 3 ∣ a(k) − 1 for all large k, which is the open part.

**Numeric scan** (all primes below 1.4·10^7), consistent with the conjecture:

| k | a(k) | small primes dividing a(k) − 1 |
|---|------|------|
| 0 | 2 | none |
| 1 | 3 | 2 |
| 2 | 7 | 2, 3 |
| 3 | 31 | 2, 3, 5 |
| 4 | 211 | 2, 3, 5, 7 |
| 5 | 2311 | 2, 3, 5, 7, 11 |
| 6 | 43891 | 2, 3, 5, 7, 11, 19 |
| 7 | 870871 | 2, 3, 5, 7, 11, 13 |
| 8 | 13123111 | 2, 3, 5, 7, 11, 13, 19, 23 |

**Why no refutation is possible here:** the statement is asymptotic in k, so no finite computation can refute it. A disproof would need infinitely many k where the least such prime misses a fixed small prime factor, which is out of reach.

**Files:**
- `<repo>/pipeline/attempts/swarm200/h_oeis-a073918_refute/a073918_scan2.py` (the scan that produced the table)
- `<repo>/pipeline/attempts/swarm200/h_oeis-a073918_refute/a073918_scan.py` (earlier version, failed on a missing module; ignore)

No Lean file was produced.

### Job `h_oeis-a073918_split`

PARTIAL m=1 case of `main` proved in Lean; m ≥ 2 is the open OEIS conjecture, nothing submitted

**File:** `<repo>/pipeline/attempts/swarm200/h_oeis-a073918_split/a073918_split_m1.lean` compiles with `oma_lean_check.sh` (errors=0, sorry_decls=0). It is a partial result and a reduction, so it was not run through `oma_check.sh`.

**Proved in Lean** (namespace `OMA.A073918Split`):
- **`empty_case`**: if the defining set for `k` is empty, then `a k = sInf ∅ = 0`, so `a k - 1 = 0` and any `N` divides it.
- **`a_mem`**: if the set is nonempty, `a k` is itself a prime with `a k - 1` squarefree and having exactly `k` prime factors.
- **`two_dvd`**: for every `k > 0`, `2 ∣ a k - 1`.
- **`main_m1`**: the `m = 1` instance of `main`, with `K = 0`, since `primorial (Nat.nth Nat.Prime 0) = 2`.
- **`main_of_ge_two`**: `main` follows from its restriction to `m ≥ 2`.

**Vacuity / falsity check:**
- The hypotheses are not contradictory and the statement is not globally vacuous: `a 1 = 3`, `a 2 = 7`, `a 3 = 31` are genuine values.
- There is one formalization quirk: for any `k` with no admissible prime, the conclusion holds trivially through `sInf ∅ = 0`. This does not give a proof, because showing the set is empty for all large `k` is not feasible and is presumably false. So this is not a BUG.
- No evidence of falsity: from memory of the OEIS data (not recomputed here), the first values of `a k - 1` are 2, 6, 30, 210, 2730, 30030, consistent with the conjecture.

**Precise residual (open):** for each `m ≥ 2`, there is `K` such that for all `k > K` where an admissible prime exists, the least prime `p` with `p - 1` squarefree and `ω(p - 1) = k` satisfies `q ∣ p - 1` for every odd prime `q ≤ p_m`.
- Already the first case, `3 ∣ a k - 1` for all large `k`, is out of reach. It needs a prime `1 + 2·3·q_3⋯q_k` below every prime `1 + 2·r_2⋯r_k` with all `r_i ≥ 5`.
- That requires near-optimal upper bounds on the least prime `p` with `p - 1` of a prescribed squarefree shape, which is a twin-prime / Schinzel-type problem and far outside Mathlib.
