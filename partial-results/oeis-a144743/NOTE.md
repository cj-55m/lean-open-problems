# oeis-a144743: partial results

**Problem (lefttosolve.com id `oeis-a144743`).** A144743 (a(n) = a(n-1)^2 - a(n-1) - 1, a(0) = 3): no k with 1 < k < a(n) - 1 makes (a(n)^2 - 1)(k^2 - 1) + 1 a square.

**Status (2026-11-28): not solved.** Proved: a Pell-type descent lemma and a Markov-surface reformulation. Open: the disjointness.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `h_oeis-a144743_split__split5_a144743.lean` | `main_of_residual`: Reduction of `main` to the residual: for `n ≥ 6`, no `k > 1` in the fundamental range `2 (a n - 1) k^2 ≤ a n ^ 2 - 2` makes the expression a square. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `h_oeis-a144743_split__split_a144743.lean` | `main_of_residual`: Reduction of `main` to the residual: for `n ≥ 5`, no `k > 1` in the fundamental range `2 (a n - 1) k^2 ≤ a n ^ 2 - 2` makes the expression a square. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `red_05__oeis-a144743.R1.lean` | Partial result for the conjecture that A144743 and A130282 are disjoint. Writing m = a n, a witness k with s^2 = (m^2 - 1) (k^2 - 1) + 1 is the same as a triple (k, e, m) with e = m k - s on the Markov-type surface x^2 + y^2 + m^2 = 2 x y m + 2. Proved here... | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0; oma_check_reduction.sh: VERDICT: PASS |

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `h_oeis-a144743_prove`

OPEN

**What the statement says.** For m = a(n), there is no k with 1 < k < m-1 such that (m^2-1)(k^2-1)+1 is a square. The formalization is faithful (integers, a(0)=3, strict bounds), so there is no vacuity bug. The boundary k = m-1 always gives the square (m^2-m-1)^2 = a(n+1)^2, which is why the bound is strict.

**Reduction found (on paper, not formalized).**
- The equation m^2 + k^2 + s^2 = m^2 k^2 + 2 is symmetric in m and k and admits a Vieta/Pell jump (m,k,s) -> (k, km-s).
- Every solution with m > k > 1 descends to a root (x, 1, 1).
- So m has a nontrivial k exactly when m = pq + s for some solution triple (p,q,s) with p > q >= 2.
- This description reproduced a brute-force list of A130282 exactly up to 3000.
- `main` is therefore equivalent to: no a(n) appears as a non-root node of this tree.

**Numerical evidence.**
- Brute force over k finds nothing for a(0) through a(3).
- A search over all tree shapes, solving for the root x by bisection, finds no hit for a(2) through a(9); a(9) has 163 digits and 18237 shapes were checked.

**Why I stopped.**
- One step of f(x) = x^2-x-1 does land in A130282: f(4)=11, f(7)=41, f(14)=181, f(21)=419, f(38)=1405, and 21 values of i give a hit with f(i) <= 10^11.
- Two steps, f(f(i)), give no hits for i up to 562, but that matches the random expectation: the tree has 230857 members up to 10^11, a density of about 1/sqrt(m).
- So the conjecture looks true for density reasons, since a(n) grows doubly exponentially, not because of an identity or congruence.
- A proof would need to control which factorizations of a(n)^2 - 2 give extra solution classes of s^2 - (m^2-1)k^2 = 2 - m^2, for all n. I see no route to that, in Mathlib or otherwise.

Files are in <repo>/pipeline/attempts/swarm200/h_oeis-a144743_prove:
- tree_search_a144743.py
- ff_test_a144743.py

### Job `h_oeis-a144743_refute`

OPEN

**Audit of the formalization.** The statement is faithful to the OEIS conjecture (A144743 disjoint from A130282).
- `a : ℕ → ℤ` is integer-valued, so there is no Nat-subtraction issue; a(0..6) = 3, 5, 19, 341, 115939, 13441735781, 180680260792773944179.
- The bounds `1 < k ∧ k < a n - 1` are strict, which correctly excludes the trivial solution k = a(n) − 1 (where s = a(n)² − a(n) − 1 = a(n+1)).
- `s : ℤ` is harmless.
- The statement is not vacuous: the same predicate is satisfiable for m = 11 (k = 2, 3), 23, 39, 41, 59 and 64, matching A130282.

**Reduction used for the search (pen and paper, not formalized).** Writing s = mk − t turns the equation into m² + k² + t² = 2mkt + 2.
- Vieta descent shows a(n) is a counterexample iff it is the largest entry of a solution triple whose other two entries are ≥ 2.
- In that case the smallest entry x satisfies x(2x − 1) < m, so it is enough to test x ≤ sqrt(m/2) + 1.

**Search results.**
- n = 0..5: exact brute force over all x in range found no solutions.
- n = 6 (m ≈ 1.8e20): a residue sieve over all x in [2, 9504742602] with 28 moduli left 5015 survivors; exact integer square-root checks on those found 0 hits.
- So `main` holds for n ≤ 6, given the reduction above.
- n ≥ 7 (m ≈ 3.3e40) is out of reach for this method, which needs about sqrt(m) candidates.

**Why no proof.** A proof for all n would have to show that a doubly-exponential sequence avoids the maxima of this Markov–Hurwitz-type solution tree. I found no congruence or descent obstruction.

Files are in <repo>/pipeline/attempts/swarm200/h_oeis-a144743_refute/:
- sieve_a144743.c
- chk.py
- surv_0.txt … surv_5.txt
- log_0.txt … log_5.txt

### Job `v2_h_oeis-a144743_A`

OPEN

**What the first wave left**
- `<repo>/pipeline/attempts/swarm200/h_oeis-a144743_split/split5_a144743.lean` contains a Pell descent to the range `2(m-1)k² ≤ m²-2`, the cases n ≤ 5 by `decide +kernel`, and `main_of_residual`, which reduces `main` to the fundamental-range statement for n ≥ 6. I did not recompile it.
- The refute agent's sieve for n = 6 left about 5,000 survivors over k ≤ 9.5e9, with no log showing they were checked.
- The prove agent's `tree_search_a144743.py` had no recorded output.

**What I added**
- **Symmetric form.** Putting e = m·k − s turns the equation into k² + e² + m² = 2·k·e·m + 2, symmetric in (k, e, m). Then m is in A130282 exactly when m is the largest entry of a triple with all entries > 1. I checked this against brute force for m < 400. Up to change of variables it is the same tree the prove agent's script enumerates, so it is a cleaner statement of the problem rather than a new attack.
- **Numerical check to a(11).** I re-ran the prove agent's tree search with TOP=11: 72,841 path shapes, no hits, so no a(n) for n ≤ 11 (up to 325 digits) is in A130282. This is computation, not a Lean proof.
- **No algebraic or congruence obstruction.**
  - One step of the recurrence does land in the set: i² − i − 1 is in A130282 for i = 4, 7, 14, 21, 38, 79, 120, 219, 458, 475, 697, 1274.
  - Two steps gave no hits for i ≤ 1000, but that is what a density count predicts anyway.
  - a(0) = 3 is the degenerate x = 1 case of the family 2x² + 2x − 1 (in the set for every x ≥ 2), so I expect any congruence argument to fail there.

**Why it stays open**
For a fixed m, membership depends on how m² − 2 factors (if it is prime, only the trivial solutions k = 1 and k = m − 1 exist). Proving this for every a(n) would need control of that for a doubly-exponential sequence, which I see no way to get. A Lean proof for n = 6 alone (or up to about 8) looks feasible by formalising the tree with a monotonicity bracket per path, at an estimated 200–300 lines. I did not build it because it cannot complete `main`.

Files are in `<repo>/pipeline/attempts/swarm200/v2_h_oeis-a144743_A/`:
- `v2A_markov_a144743.py`
