# oeis-a064097: partial results

**Problem (lefttosolve.com id `oeis-a064097`).** A064097 (a quasi-logarithm): log2 n <= a(n) < (5/2) log n.

**Status (2026-11-28): not solved.** Proved: the lower bound; the upper bound for all n except safe primes (a strengthened inductive form). Open: the safe-prime case.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `h_oeis-a064097_prove__a064097_lower_partial.lean` | (no docstring; see the agent notes below) | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `h_oeis-a064097_split__split_a064097_partial.lean` | `main_of_residual`: `main` reduced to the upper bound at primes `p ≡ 3 (mod 4)`, `p > 3`. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `v2_h_oeis-a064097_A__v2A_a064097_safe_partial.lean` | `main_of_safe`: `main` reduced to the (slightly strengthened) upper bound at safe primes only. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `v2_h_oeis-a064097_C__v2C_a064097_safeprime.lean` | `main_of_safe_primes`: `main` reduced to the strengthened upper bound at safe primes only. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |

Related draft reductions (packaging these partial results in the site's reduction format, not submitted): `unsubmitted/reductions/oeis-a064097.R1.lean`.

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `h_oeis-a064097_prove`

PARTIAL lower bound `Nat.log 2 n ≤ a n` proved in Lean; the upper bound `a n < 5/2 * log n` is not proved and looks genuinely open, so nothing was submitted.

**What was proved**
- `n ≤ 2 ^ a n` for all `n ≥ 1`, by strong induction (prime step `2(p-1) ≥ p`, composite step via `minFac`), which gives `Nat.log 2 n ≤ a n`.
- It compiles with `oma_lean_check.sh` (0 errors, 0 sorry).
- This is a standalone helper file, not in the site submission format, and it was not run through `oma_check.sh`.

**Why the upper bound is blocked**
- Write the slack as `s(n) = 2.5 ln n - a(n)`. It is completely additive, and for a prime `p` it satisfies `s(p) = s(p-1) - 1 + 2.5 ln(p/(p-1))`.
- When `p = 2q + 1` with `q` prime, the slack drops by about 0.267 (`= 1 - 2.5 ln 2`). Every step of a first-kind Cunningham chain loses that amount, so the direct induction fails.
- No finite modular certificate can repair it: the class `p ≡ -1 (mod M)` maps to itself under `r -> 2r+1` for every modulus `M`, so the drain cannot be bounded by residues alone.
- A proof would have to show that the start of a long Cunningham chain has slack proportional to the chain length. That is a statement about prime constellations, outside Mathlib and, as far as I can tell, outside known mathematics.

**Numerical evidence (no counterexample)**
- Full sieve of all `n ≤ 4e9`: the minimum prime slack is 0.6254 at `p = 47`.
- The only primes with slack below 0.9 are 2, 3, 7, 23 and 47.
- The minimum slack per decade rises with size: 1.78, 1.79, 1.95, 2.35, 2.53 for the decades 1e4 to 1e8, and 2.93 for 1e9 to 4e9.
- Mean slack grows by about 1.11 per decade.
- The statement therefore looks true, with no sign of a vacuous-truth bug or a reachable disproof.

Files are in `<repo>/pipeline/attempts/swarm200/h_oeis-a064097_prove/`:
- `a064097_lower_partial.lean`
- `sieve_a064097.c`
- `hist_a064097.c`
- `hist.txt`
- `low_slack.txt`

### Job `h_oeis-a064097_split`

PARTIAL lower bound fully proved; upper bound reduced to primes p ≡ 3 (mod 4), p > 3 (residual is the open Wilson conjecture). Nothing submitted.

**Proved in Lean** (compiles with `oma_lean_check.sh`: errors=0, sorry_decls=0; not run through `oma_check.sh`, since it is a reduction and not a proof of `main`):
- `OMA.A064097Split.le_two_pow`: for every `a` satisfying the three rules, `n ≤ 2 ^ a n` for all `n ≥ 1`. Strong induction: a prime uses `p ≤ 2^a(p-1) + 1 ≤ 2·2^a(p-1)`, a composite splits as `minFac * k`.
- `OMA.A064097Split.lower`: `Nat.log 2 n ≤ a n` for all `n > 1`. This is the complete first conjunct of `main`.
- `OMA.A064097Split.upper_of_primes`: if `(a p : ℝ) < 5/2 * log p` holds for every prime `p` with `p % 4 = 3` and `3 < p`, then it holds for every `n > 1`.
  - Composites follow by additivity and `log_mul`.
  - `p = 2` and `p = 3` are direct.
  - For `p = 4k+1`, `a p = 3 + a k` and `5/2 * log 4 > 3`.
- `OMA.A064097Split.main_of_residual`: `main` with that one extra hypothesis added.

**Residual (precise):** for every prime `p ≡ 3 (mod 4)` with `p > 3`, show `a(p) = 2 + a((p-1)/2) < (5/2) log p`.
- The plain induction hypothesis cannot close this: each step `q → 2q+1` adds 2 to `a` but only `(5/2) log 2 ≈ 1.733` to the bound, losing about 0.267 of slack.
- The obstruction is Cunningham chains of the first kind: a minimal counterexample must be `p = 2q+1` with `q` prime and slack `(5/2) log q − a(q) ≤ 0.267`.
- Closing it needs a bound on chain length against starting slack, which is not available in Mathlib and is, as far as I know, open.

**Not vacuous, not refuted:**
- The hypotheses are consistent: A064097 itself satisfies them, and they determine `a` uniquely.
- An exhaustive C scan of all `n ≤ 2·10^8` found no failure of either bound.
- The minimum slack `(5/2) log n − a(n)` over that range is 0.6254 at `n = 47` (`a = 9`); `n = 2` has 0.7329.
- The only primes above 1000 with slack below 1.0 are 1319 (0.9616) and 2879 (0.9130), both on the chain 89 → 179 → 359 → 719 → 1439 → 2879.

Files are in `<repo>/pipeline/attempts/swarm200/h_oeis-a064097_split/`:
- `split_a064097_partial.lean`
- `split_scan.c`

### Job `v2_h_oeis-a064097_A`

PARTIAL — `main` is now reduced to a slightly strengthened upper bound at safe primes only; the full statement remains open and nothing was submitted.

**What is proved** (compiles with 0 errors, 0 sorry, 12 s under `oma_lean_check.sh`; `oma_check.sh` was not run since this is not a solution file):
- `two_pow_bounds`: for all n ≥ 1, `n ≤ 2 ^ a n ∧ 2 ^ a n ≤ n ^ 2`. The first half gives the lower-bound half of `main` in full (`lower`). The second half is a new unconditional weak upper bound, a(n) ≤ 2·log₂ n ≈ 2.885·ln n.
- `upper_of_safe` / `main_of_safe`: `main` follows from the single hypothesis
  `∀ p, p.Prime → ((p - 1) / 2).Prime → 3 < p → (a p : ℝ) ≤ 5 / 2 * log p - 27 / 100`.

This narrows the first wave's residual (all primes p ≡ 3 mod 4) to safe primes. The new idea is to carry the constant −27/100 through the induction: when (p−1)/2 is composite it splits into two factors, and the doubled constant covers the per-step loss of 2 − 2.5·ln 2 ≈ 0.2671.

**What blocks the rest:**
- The only step where the slack 2.5·ln n − a(n) decreases is a Sophie Germain step p = 2q+1 with q prime, which loses about 0.267.
- So the residual is equivalent to: no Cunningham chain of the first kind starting at a prime q is longer than about slack(q)/0.267.
- The elementary constraints I could derive (chain length k forces 3, 5, 11, 13, … to divide q+1; trivially k < q) only bound the size of q, not its slack, so no inductive potential I tried closes.
- An unconditional proof would need a chain-length bound of order log q with a small constant, which I do not believe is known.
- Heuristically the conjecture is true: first-wave scans to about 10^9 show minimum prime slack growing from 0.625 at p = 47 to 2.9.

**File:** `<repo>/pipeline/attempts/swarm200/v2_h_oeis-a064097_A/v2A_a064097_safe_partial.lean`

### Job `v2_h_oeis-a064097_C`

PARTIAL — `main` is reduced in Lean to a single residual case (safe primes); the full proof is not closed and nothing was submitted.

**What is proved** (compiles with `oma_lean_check.sh`: exit 0, 0 errors, 0 sorry):
- **Lower bound, in full:** `le_two_pow` gives `n ≤ 2 ^ a n` for all `n ≥ 1`, hence `Nat.log 2 n ≤ a n`.
- **Strengthened upper bound:** `strong_upper` proves `(a n : ℝ) + 2 ≤ 5/2 * log (2 * n)` for all `n > 1`, i.e. `a n ≤ 5/2 log n − c` with `c = 2 − 5/2 log 2 ≈ 0.267`, assuming only the safe-prime hypothesis below. Unlike the original strict bound, this form is closed under induction in three cases:
  - products `n = u * k`;
  - the base primes 2 and 3;
  - primes `p = 2m + 1` with `m` composite, where the slack closes exactly.
- **Reduction:** `main_of_safe_primes` derives `main` exactly as stated from the single hypothesis
  `∀ q, q.Prime → (2*q+1).Prime → (a (2*q+1) : ℝ) + 2 ≤ 5/2 * log (2 * ((2*q+1 : ℕ) : ℝ))`.

This sharpens the first-wave split, which left all primes `p ≡ 3 (mod 4)` as the residual; the residual is now only safe primes `p = 2q + 1` with `q` prime.

**What blocks:** the safe-prime case needs slack `5/2 log q − a q ≥ 2c − ε ≈ 0.534` at Sophie Germain primes `q`. Each step along a Cunningham chain of the first kind loses about 0.267 of slack, and chain length is not bounded unconditionally. No constant-shift strengthening `a n ≤ 5/2 log n − c'` closes the induction for that reason. A linear one `a n ≤ κ log n` with `κ < 5/2` only closes for `κ ≥ 2/log 2 ≈ 2.885`, which is weaker than the target. Closing it would need a quantitative bound tying chain length to the slack at the chain's start, which looks genuinely open (Wilson's conjecture) and outside Mathlib.

First-wave scans up to about 1.4e9 show the minimum slack is 0.625 at `p = 47`, above the 0.267 the hypothesis needs, so the residual is numerically consistent in that range. I did not rerun those scans.

**File:** `<repo>/pipeline/attempts/swarm200/v2_h_oeis-a064097_C/v2C_a064097_safeprime.lean`

### Job `red_00`

READY oeis-a064097.R1

The reduction passes the gate (`VERDICT: PASS — reduction oeis-a064097.R1: lint ok, compiles, standard axioms`) and is not submitted, as instructed. No reduction for this id existed upstream, so this is R1.

**What `main` proves** (`H1 → H2 → type_of% @OMA.S_oeis_a064097.main`):
- **Lower bound:** fully proved with no hypothesis, via `n ≤ 2 ^ a n` by strong induction.
- **Upper bound:** the strengthened invariant `a n ≤ (5/2) log n − 11/20` for all `n > 1` by strong induction. It is proved for products, for primes `p = 2m+1` with `m` composite, for primes `p = 4r+3` with `2r+1` prime and `r` composite, and for 2, 3, 5, 7.
- This goes one chain level deeper than the earlier safe-prime reduction: the residual is now only third-or-later members of Cunningham chains of the first kind.

**The two hypotheses** (each quantifies over every `a` obeying the three defining rules, and asserts `a p ≤ (5/2) log p − 11/20`):
- **H1:** at primes `p = 4r+3` with `r` and `2r+1` prime and `(r−1)/2` not prime (11, 167, 359, 2039, ...).
- **H2:** at primes `p = 8s+7` with `s`, `2s+1`, `4s+3` all prime (23, 47, 719, 1439, 2879, ...).

They are disjoint and each is strictly narrower than the target. Both remain genuinely open: they need control of `a` along Cunningham chains, so this moves the difficulty rather than removing it.

**Numeric evidence** (sieve over all `n ≤ 10^9`):

| Class | Instances | Minimum slack `(5/2) log p − a(p)` | Attained at |
|---|---|---|---|
| H1 | 100265 | 0.9947 | p = 11 |
| H2 | 5968 | 0.6254 | p = 47 |
| all `n` | — | 0.6254 | n = 47 |

Both minima clear the required 0.55, and there is no lower-bound failure in range. The constant 11/20 must lie in [0.5343, 0.6254]: below that the `p = 4r+3` induction step fails, above it the bound is false at 47.

Files are in `<repo>/pipeline`:
- `reductions_out/oeis-a064097.R1.lean`
- `reductions_out/oeis-a064097.R1.body.md`
- `attempts/swarm200/red_00/red00_a064097_R1.lean`
- `attempts/swarm200/red_00/scan.c`
- `attempts/swarm200/red_00/scan_1e9.txt`
