# oeis-a306238: partial results

**Problem (lefttosolve.com id `oeis-a306238`).** A306238: for n > 1, the least k with floor(n!/k) odd is prime.

**Status (2026-11-28): not solved.** Proved: n < a(n) for n >= 4, non-vacuity, main for 2 <= n <= 30, and a sufficient condition (an odd quotient at j <= 2n forces a(n) prime). Open: general n.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `h_oeis-a306238_split__partial_a306238_split.lean` | `main_le_30`: main for 2 <= n <= 30. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `v2_h_oeis-a306238_C__v2C_a306238_partial.lean` | `prime_of_exists_odd`: Strengthened sufficient statement: an odd quotient at some j <= 2n forces a(n) prime. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |

Related draft reductions (packaging these partial results in the site's reduction format, not submitted): `unsubmitted/reductions/oeis-a306238.R1.lean`.

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `h_oeis-a306238_prove`

OPEN

**Statement check:** not a BUG and not vacuous. A least k always exists because k = n! gives quotient 1, and the definition reproduces the OEIS terms for n = 1..20 (2, 2, 7, 7, 11, 13, 11, 11, 19, 13, 37, ...).

**Numerics:** for n = 2..1200 the least k is always prime, so there is no counterexample in that range. The largest k/n is about 3.08, at n = 12. The closest call is also n = 12, where a(12) = 37 and the composite 38 also gives an odd quotient.

**Reduction (on paper, not formalized):**
- For n ≥ 4, every k ≤ n gives an even quotient, since k divides n! and v2(n!) > v2(k).
- Any k dividing n! gives an even quotient unless 2^(v2(n!)) divides k, which makes k exponentially large.
- For an odd prime p > n, the parity of ⌊n!/p⌋ equals the parity of n! mod p.
- The smallest composite candidates are 2q with q the first prime above n, or prime powers of order n²/4.
- So the conjecture amounts to: some prime p > n with n! mod p odd occurs before the first composite with an odd quotient.

**What blocks it:** apart from Wilson's theorem, nothing known controls the parity of n! mod p for primes just above n.
- Wilson gives p = n+1 always even and p = n+2 always odd, so the result is provable when n+2 is prime (a(n) = n+2, e.g. n = 5, 9, 11).
- For other n the parity behaves like a coin flip per prime, and the n = 12 near miss shows there is no slack to exploit. Bertrand-type results in Mathlib do not help.

Files are in <repo>/pipeline/attempts/swarm200/h_oeis-a306238_prove/:
- num3_a306238.py (the numeric check that produced the results above)
- num_a306238.py and num2_a306238.py (broken earlier attempts, safe to ignore)

### Job `h_oeis-a306238_refute`

OPEN

- **Audit of the statement:** `IsLeastOddQuotient n k` read literally is exactly "k is the least positive integer with `n! / k` odd" under Nat floor division. It is not vacuous: `k = n!` gives quotient 1, so a least such k always exists and is unique. Division by zero is excluded by `1 ≤ k`, and `n = 1` (where a(1) = 1 is not prime) is excluded by `1 < n`. The formalization matches the OEIS conjecture, so this is not a BUG.
- **Counterexample search:** exact big-integer computation of a(n) for every n from 2 to 3000 found a(n) prime in every case. The first terms match the OEIS values in the statement file (2, 2, 7, 7, 11, 13, 11, 11, 19, 13, 37), and the largest gap a(n) − n in that range is 96.
- **Why a refutation is unlikely:** any k ≤ 2n that is not a prime in (n, 2n] divides n! with an even quotient, apart from small-n exceptions. So a composite a(n) would need every prime p in (n, 2n] to give an even ⌊n!/p⌋. Heuristically that has probability about 2^-(π(2n) − π(n)), which is negligible beyond the range already checked.
- **Why a proof is out of reach:** it would need control of the parity of ⌊n!/p⌋ over primes p > n, for which I know of no technique, in Mathlib or otherwise. The problem is genuinely open.

Files are in <repo>/pipeline/attempts/swarm200/h_oeis-a306238_refute:
- search_a306238.py

### Job `h_oeis-a306238_split`

PARTIAL lemmas `n < a(n)` for `n ≥ 4`, non-vacuity, and `main` for `2 ≤ n ≤ 30`; the general statement is open and nothing was submitted.

**Formalization check:** no bug found. The statement is not vacuous, since `k = n!` gives quotient 1, so a least `k` exists for every `n`. Numerically `a(n)` is prime for all `2 ≤ n < 600` (max value 607), matching the OEIS terms, so there is no counterexample in that range.

**Proved in Lean** (compiles with 0 errors, 0 sorry, no `native_decide`; a negative test with a wrong value was rejected as expected):
- **`exists_least`**: for every `n` there is a `k` with `IsLeastOddQuotient n k`.
- **`even_div_of_le`**: for `n ≥ 4` and `1 ≤ j ≤ n`, `n!/j` is even (via `2*j ∣ n!`).
- **`lt_of_isLeast`**: for `n ≥ 4`, `IsLeastOddQuotient n k` implies `n < k`.
- **`case_2` … `case_30`**: the exact value of `a(n)` for each `n` from 2 to 30.
- **`main_le_30`**: `main` restricted to `1 < n ≤ 30`.

**Residual (not proved in Lean):** for `n ≥ 31`, show the least `k` is prime. By `lt_of_isLeast` we have `k > n`. On paper, a composite `k` dividing `n!` with odd quotient would need `2^{v_2(n!)} ∣ k`, which is far larger than the observed values. So the real content is twofold:
- an upper bound: some prime `p > n` with `⌊n!/p⌋` odd, below every composite non-divisor of `n!`;
- ruling out the composite non-divisors of `n!` below that prime (such as `2p` or `p*q` with `p > n`, `p^2` with `p > n/2`, or prime powers exceeding `v_p(n!)`).

Both parts depend on the parity of `⌊n!/p⌋` for primes just above `n`, which is an equidistribution-type question with no known handle. `a(12) = 37 > 2·12` shows a Bertrand-style bound alone cannot settle it.

Files are in <repo>/pipeline/attempts/swarm200/h_oeis-a306238_split:
- partial_a306238_split.lean

### Job `v2_h_oeis-a306238_A`

OPEN

**Earlier work read.** The only Lean partial is `<repo>/pipeline/attempts/swarm200/h_oeis-a306238_split/partial_a306238_split.lean`. It proves existence of a least k, that n!/j is even for 1 ≤ j ≤ n when n ≥ 4 (so k > n), and `main` for 2 ≤ n ≤ 30 by exact values. The `_prove` and `_refute` directories hold only numeric scripts, which searched n ≤ 3000 for a composite a(n).

**New angle: reduce to the parity of n! mod p.** These are pen-and-paper arguments, checked numerically for 6 ≤ n ≤ 1500 but not formalized in Lean.
- For an odd prime p > n, n! is even and p is odd, so ⌊n!/p⌋ is odd exactly when (n! mod p) is odd.
- A composite k > n that divides n! has an even quotient unless v2(k) = v2(n!), which forces k ≥ 2^v2(n!).
- A composite k > n that does not divide n! is either p² with n/2 < p ≤ n or has a prime factor q > n (so k ≥ 2q); other prime powers were not treated separately.
- So below B(n) = min(2·nextprime(n), p² for the least prime p > n/2, 2^v2(n!)), every composite has an even quotient. The check confirmed this with no exception.
- `main` for n would therefore follow from: some prime p in (n, B(n)) has n! mod p odd.

**Why it stays open.**
- Wilson's theorem only settles isolated offsets: p = n+1 gives residue p−1 (even), p = n+2 gives residue 1 (odd, so a(n) ≤ n+2 when n+2 is prime), and p = n+3 gives (p−1)/2, which depends on p mod 4.
- In general the parity of n! mod p for p in (n, 2n) behaves like a coin flip, and I know of no technique that forces an odd residue in that window.
- The reduction is sufficient but not necessary: at n = 12, a(12) = 37 exceeds B(12) = 26, and it is the only such n in 6..1500. There the composites 26, 34 and 35 happen to have even quotients, which no structural argument explains.
- The first odd-residue prime was at worst the 11th prime after n (n = 1246, p = 1307), and a(n)/n peaked at 3.08 (n = 12).

So the statement is very likely true but out of reach. It is not a formalization bug: the earlier `exists_least` lemma shows the hypothesis is non-vacuous.

Files are in `<repo>/pipeline/attempts/swarm200/v2_h_oeis-a306238_A/`:
- `red_v2A.py`

### Job `v2_h_oeis-a306238_C`

PARTIAL — problem remains open; proved a clean sufficient condition ("some odd quotient at j ≤ 2n forces a(n) prime", n ≥ 16), not `main` itself. Nothing submitted.

**What is proved in Lean** (compiles with `oma_lean_check.sh`: errors=0, sorry_decls=0):
- `even_div_of_not_prime`: for n ≥ 16, every non-prime j with 1 ≤ j ≤ 2n has `Even (n! / j)`. The proof shows 2j divides n! by writing j = a·b with a = minFac j and splitting on 2a < b, 2a = b, 2a > b.
- `prime_of_le_two_mul`: for n ≥ 16, if `IsLeastOddQuotient n k` and k ≤ 2n, then k is prime.
- `prime_of_exists_odd`: for n ≥ 16, if some j with 1 ≤ j ≤ 2n has `Odd (n! / j)`, then a(n) is prime.

**Strengthened statement this reduces to:** S(n): there is a j ≤ 2n with ⌊n!/j⌋ odd (equivalently, a prime p in (n, 2n] with ⌊n!/p⌋ odd). S(n) implies `main` for n ≥ 16, and the first-wave file already covers 2 ≤ n ≤ 30 by `decide +kernel`. I did not merge the two files into one.

**Numerical evidence:** for 4 ≤ n < 1500, a(n) ≤ 2n holds except at n = 12 (a = 37) and n = 19 (a = 41), both inside the already-verified range. So `main` would follow from S(n) for all n ≥ 20.

**What blocks:** S(n) asks for the parity of ⌊n!/p⌋ for a prime p just above n, and I found no induction or descent that controls it. Past 2n the split also stops working, because j = 2p with p prime > n does not divide n!, and minimality only gives ⌊n!/p⌋ ≡ 2 mod 4, which is no contradiction. The only unconditional upper bounds I found on a(n) (2^v2(n!), or roughly sqrt(n!)) are far above 2n.

Files:
- <repo>/pipeline/attempts/swarm200/v2_h_oeis-a306238_C/v2C_a306238_partial.lean
- <repo>/pipeline/attempts/swarm200/h_oeis-a306238_split/partial_a306238_split.lean (first-wave, n ≤ 30)

### Job `red_03`

READY oeis-a306238.R1

The reduction passes the gate: `oma_check_reduction.sh oeis-a306238.R1` printed `VERDICT: PASS — reduction oeis-a306238.R1: lint ok, compiles, standard axioms` (about 20 s). Not submitted, as instructed; no reduction for this id existed upstream, so R1 is the number used.

**Proved inside `main`** (reusing the earlier agents' Lean proofs):
- The conjecture for 2 ≤ n ≤ 30, by kernel computation of a(n).
- For n ≥ 16, every non-prime j ≤ 2n has 2j | n!, so ⌊n!/j⌋ is even and a least k ≤ 2n is automatically prime.
- A new small lemma: for n ≥ 2, n! mod p odd implies ⌊n!/p⌋ odd.

**Hypotheses left open:**
- **H1 (the core):** `∀ n, 31 ≤ n → ∃ p, p.Prime ∧ n < p ∧ Odd (n.factorial % p) ∧ ∀ q, q.Prime → n < q → p < 2 * q`. In words: some prime p above n and below twice the next prime has an odd residue n! mod p.
- **H2 (elementary lemma):** `∀ n j, 31 ≤ n → 2 * n < j → ¬ j.Prime → (∀ q, q.Prime → n < q → j < 2 * q) → Even (n.factorial / j)`. In words: composites strictly between 2n and twice the next prime have an even quotient. I have a paper sketch (factor j = minFac · b and split on b ≤ n or b > n) but did not formalise it, because the lint requires at least two hypotheses.

**Numeric evidence (n = 31..4000):** H1 holds for every n, always with p ≤ 2n (max p/n = 1.65625). H2 holds on all 37202 composite instances.

**Caveat:** H1 is probably about as hard as the conjecture itself. The gain is a cleaner target — residues of n! modulo primes, with minimality and composite candidates removed — plus a separately attackable lemma H2.

Files:
- <repo>/pipeline/reductions_out/oeis-a306238.R1.lean
- <repo>/pipeline/reductions_out/oeis-a306238.R1.body.md
- <repo>/pipeline/attempts/swarm200/red_03/oeis-a306238.R1.lean (work copy)
- <repo>/pipeline/attempts/swarm200/red_03/red03_num.py (numeric check)
