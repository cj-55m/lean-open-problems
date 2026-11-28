# oeis-a024206: partial results

**Problem (lefttosolve.com id `oeis-a024206`).** A024206: if a(n) + 1 = p# (a primorial), then n + 1 is prime.

**Status (2026-11-28): not solved.** Proved: reduction to "4 p# + 1 = q^2 implies q prime", the even case, a prime-factor bound, and all primes p < 300. Open: general p.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `h_oeis-a024206_split__a024206_partial.lean` | `main_small`: Consequence: the statement holds for all primes p < 13 (since 4 p# + 1 < (p+1)^4 there). | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `v2_h_oeis-a024206_A__a024206_v2A_partial.lean` | `main_lt60`: The statement for all primes p < 60 (the only solutions are p = 2, 3, 5, 7, 17). | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `v2_h_oeis-a024206_A__a024206_v2A_partial300.lean` | `main_lt300`: The statement for all primes p < 300 (the only solutions are p = 2, 3, 5, 7, 17). | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `v2_h_oeis-a024206_C__a024206_C_partial.lean` | `main_lt_100`: The statement for all primes p < 100. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |

Related draft reductions (packaging these partial results in the site's reduction format, not submitted): `unsubmitted/reductions/oeis-a024206.R1.lean`.

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `h_oeis-a024206_prove`

OPEN

**Why it is open:**
- Write `q = n + 1 ≥ 2`. Since `n ≥ 1`, the truncated subtraction in `a` is harmless and the hypothesis is exactly `⌊q²/4⌋ = p#`.
- For even `q = 2m` the hypothesis gives `m² = p#`, which is impossible because `p#` is squarefree and at least 2. That case is vacuous and easy.
- For odd `q = 2m + 1` the hypothesis gives `m(m+1) = p#`, i.e. `q² = 4·p# + 1`. The claim becomes: whenever a primorial is a product of two consecutive integers, `2m + 1` is prime.
- Whether `m(m+1) = p#` has solutions beyond `p = 2, 3, 5, 7, 17` is the open question from Nelson–Penney–Pomerance, "714 and 715" (1974). No finiteness proof is known.
- The equation only forces every prime factor of `q` to exceed `p`, while `q ≈ 2·sqrt(p#)` is far larger than `p²`, so I see no elementary route to primality of `q`.

**Numeric check:** a scan of all primes `p ≤ 20000` finds exactly five solutions, all with `q` prime, so there is no counterexample in that range.

| p | q = n + 1 |
|---|---|
| 2 | 3 |
| 3 | 5 |
| 5 | 11 |
| 7 | 29 |
| 17 | 1429 |

**Formalization:** not a BUG. `primorial p` is Mathlib's product of primes `≤ p`, the hypotheses are satisfiable (the five cases above), and the statement is not vacuous.

**Blocked on:** a proof needs either a full classification of the solutions of `m(m+1) = p#` or a new idea forcing `2m + 1` prime; neither is in Mathlib or the literature.

**Scout note:** `<repo>/pipeline/r4plans/oeis-a024206.txt` does not exist.

Files are in `<repo>/pipeline/attempts/swarm200/h_oeis-a024206_prove/`:
- `scan_a024206.py`

### Job `h_oeis-a024206_refute`

OPEN

- **Literal reading, no bug:** for `n ≥ 1`, `(n+1)^2/4 ≥ 1`, so the Nat subtraction in `a` is harmless and the hypothesis is exactly `⌊q²/4⌋ = p#` with `q = n+1 ≥ 2`. Mathlib's `primorial p` is the product of primes `≤ p`, and `p.Prime` forces `p# ≥ 2`, so nothing is vacuous.
- **Reduction:** if `q = 2m` is even, then `m² = p#`, which is impossible because `p#` is squarefree and at least 2. If `q = 2m+1` is odd, then `m(m+1) = p#`, i.e. `4·p# + 1 = q²`. So `main` says: whenever `4·p# + 1` is a perfect square, its root is prime.
- **Search for a counterexample:** I tested every prime `p ≤ 99991` with exact integer arithmetic. `4·p# + 1` is a square only for `p = 2, 3, 5, 7, 17`, giving `q = 3, 5, 11, 29, 1429`, all prime. No counterexample, so no disproof.
- **Why it is not provable here:** a proof would need to control all solutions of `p# = m(m+1)` beyond `p = 17`. That is the open "714 and 715" problem (Nelson–Penney–Pomerance, cited from memory), far outside Mathlib.

Files are in `<repo>/pipeline/attempts/swarm200/h_oeis-a024206_refute/`:
- `search_a024206.py`

### Job `h_oeis-a024206_split`

PARTIAL reduction to "4·p# + 1 = q² implies q prime", with the even case, a prime-factor bound and all p < 13 proved in Lean; nothing submitted.

**Formalization check.** No bug found, and the statement is neither vacuous nor contradictory. With q = n+1 ≥ 2 the truncated `- 1` in `a` is harmless, so the hypothesis is exactly `(n+1)^2/4 = primorial p`. Genuine instances exist at (p, q) = (2,3), (3,5), (5,11), (7,29), (17,1429), and all those q are prime. A brute-force search over primes p < 6000 found no other p with 4·p#+1 a perfect square, so there is no counterexample in that range.

**Proved in Lean.** File `<repo>/pipeline/attempts/swarm200/h_oeis-a024206_split/a024206_partial.lean` compiles under `oma_lean_check.sh` with 0 errors and 0 sorries, using only `decide +kernel`.
- `sqfree_primorial`: `Squarefree (primorial n)` for all n.
- `hyp_iff`: for 1 ≤ n, `a n + 1 = primorial p ↔ (n+1)^2/4 = primorial p`.
- `even_case`: q = 2m is impossible, since m² = p# contradicts squarefreeness and p# ≥ 2.
- `sq_eq`: hence q is odd and `(n+1)^2 = 4 * primorial p + 1`, i.e. m(m+1) = p# with q = 2m+1.
- `factor_gt`: every prime factor r of q = n+1 satisfies r > p.
- `prime_of_small`: if `n + 1 < (p+1)^2` then `(n+1).Prime`, so any counterexample has q ≥ (p+1)².
- `main_small`: the full statement of `main` restricted to p < 13.

**Residual (open).** For primes p ≥ 13 with 4·p# + 1 = q², show q is prime. Equivalently, rule out q = 2m+1 composite with m(m+1) = p#, where all prime factors of q exceed p and q ≥ (p+1)². For p ≥ 13 the size bound gives nothing, because 4·p#+1 > (p+1)⁴. This is the question of consecutive integers whose product is a primorial, plus primality of 2m+1. I know of no finiteness or structural result that settles it, and nothing in Mathlib is relevant.

Extending `main_small` to any fixed bound on p is routine finite computation (p = 17 needs primality of 1429), but it does not close the problem.

### Job `v2_h_oeis-a024206_A`

PARTIAL main proved for all primes p < 300 (was p < 13); the general statement stays open, so nothing was submitted.

**What is proved** (compiles with 0 errors, 0 sorry; no `native_decide`):
- `main_lt300 : ∀ n p, p < 300 → 1 ≤ n → p.Prime → a n + 1 = primorial p → (n + 1).Prime` in `<repo>/pipeline/attempts/swarm200/v2_h_oeis-a024206_A/a024206_v2A_partial300.lean` (31 s compile).
- The same result for p < 60 in `<repo>/pipeline/attempts/swarm200/v2_h_oeis-a024206_A/a024206_v2A_partial.lean` (12 s compile).
- Both files copy the first-wave lemmas from `h_oeis-a024206_split`: primorial is squarefree, the even-q case is impossible, q² = 4·p# + 1, every prime factor of q exceeds p, and q is prime if q < (p+1)².

**New idea compared with wave 1:** instead of a size bound on q, I added a kernel-friendly bitwise integer square root `bs` with a correctness lemma `bs_spec` (if q² = N and q < 2^b then `bs N b 0 = q`). One `decide +kernel` then checks, for every k < 300, that 4·k# + 1 is a perfect square only when its root is in {3, 5, 11, 29, 1429}, all prime. Those roots correspond to p = 2, 3, 5, 7, 17. The bound can be raised further by changing three constants, since the cost grew only from 12 s to 31 s between 60 and 300.

**What blocks the full statement:** the hypothesis is equivalent to m(m+1) = p# with q = 2m+1. As far as I know, whether any primorial beyond p = 17 is a product of two consecutive integers is an open problem (I did not look this up). The first-wave scan scripts (`scan_a024206.py` to p ≤ 20000, `search_a024206.py` to p ≤ 100000) look for exactly such solutions; they left no output and I did not re-run them. Proving `main` needs either that there are no further solutions, or primality of q for a hypothetical one. The available tools only give that every prime factor of q exceeds p, which does not rule out q being a product of two or more such primes once p ≥ 13. A finite computation cannot close this.

**Other checks:**
- No formalization bug: the hypothesis is satisfiable (for example n = 2, p = 2), so the statement is not vacuous.
- No directory for this problem exists under `attempts/wowii_swarm/`; the three `swarm200` first-wave directories were all read.

### Job `v2_h_oeis-a024206_C`

PARTIAL `main` proved for all primes p < 100 (earlier wave had p < 13); the general statement is an open problem and nothing was submitted.

**Why it stays open:** with q = n + 1, the hypothesis forces q odd and q² = 4·p# + 1, i.e. m(m+1) = p# with q = 2m + 1. The known solutions are p = 2, 3, 5, 7, 17 (q = 3, 5, 11, 29, 1429, all prime). Whether any further p makes p# a product of two consecutive integers is, as far as I know, the open Nelson–Penney–Pomerance "714 and 715" question. The natural strengthening ("p ∈ {2,3,5,7,17}") is exactly that question, and I found no induction on p, since 4·p# + 1 being a square for one prime says nothing about the next.

**What is proved in Lean** (compiles with 0 errors, 0 sorry, via `oma_lean_check.sh`; lemmas 1–3 are reused from the first-wave split file):
- **Reduction:** `sq_eq` — the hypothesis implies (n+1)² = 4·p# + 1 (the even case is impossible because p# is squarefree).
- **Factor bound:** `factor_gt` — every prime factor of n + 1 exceeds p.
- **Conditional case:** `prime_of_small` — if n + 1 < (p+1)², then n + 1 is prime. This is a real case split, but the remaining case n + 1 ≥ (p+1)² is the open part.
- **New, finite range:** `main_lt_100` — the exact `main` statement restricted to p < 100. For each prime 13 ≤ p ≤ 97 other than 17, 4·p# + 1 lies strictly between consecutive squares, so the hypothesis is false; for p = 17 it forces n + 1 = 1429, which is prime.

The range can be pushed further mechanically with the same generator, but that never closes the problem.

Files are in <repo>/pipeline/attempts/swarm200/v2_h_oeis-a024206_C/:
- a024206_C_partial.lean

### Job `red_01`

READY oeis-a024206.R1

The reduction passes the gate: `oma_check_reduction.sh oeis-a024206.R1` printed `VERDICT: PASS` (lint ok, compiles in about 30 s, standard axioms only). Nothing was submitted. No earlier reduction existed for this id, so R1 is the number used.

**Proved inside `main`, using no hypothesis** (with q = n+1):
- **Even case:** q even is impossible because p# is squarefree and at least 2, so q² = 4·p# + 1.
- **Prime-factor bound:** every prime factor of q exceeds p, so a composite q is r·s with r, s > p.
- **Small range:** the full statement holds for every prime p < 300. 4·p# + 1 is a square only for p = 2, 3, 5, 7, 17 (q = 3, 5, 11, 29, 1429, all prime).

**Hypotheses:**
- `H1 : ∀ p, p.Prime → 300 ≤ p → p < 10000 → ¬ IsSquare (4 * primorial p + 1)` is a finite check over the primes in that range, attackable by a certified computation.
- `H2 : ∀ p r s, p.Prime → 10000 ≤ p → p < r → p < s → (r * s) ^ 2 ≠ 4 * primorial p + 1` is the residual open core, restated without floor division or primality.

**Evidence the hypotheses are true:** an exact integer scan over all primes p ≤ 199999 finds 4·p# + 1 square only at p = 2, 3, 5, 7, 17. So H1 holds numerically, and H2 has no counterexample below 200000.

**Caveat on quality:** H2 carries essentially all the open difficulty; I know of no method that rules out a primorial being a product of two consecutive integers for large p. The reduction's value is the proved structure, the cleared range p < 300, and isolating the finite step H1. The 300/10000 split is a range split, so the orchestrator should judge whether that meets the bar.

Files are in <repo>/pipeline:
- reductions_out/oeis-a024206.R1.lean
- reductions_out/oeis-a024206.R1.body.md
- attempts/swarm200/red_01/oeis-a024206.R1.lean
- attempts/swarm200/red_01/red01_scan.py
