# mo-181683: partial results

**Problem (lefttosolve.com id `mo-181683`).** If r > s >= 1 are coprime and 4 r^2 s divides (r-s)^4 - 1, then r - s = 1 or 3s < 2r.

**Status (2026-11-28): not solved.** Proved: all cases with r - s <= 400. Open: general case.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `h_mo-181683_split__partial_split.lean` | `partial_main`: Partial result: the conjecture holds whenever r - s ≤ 400; i.e. any counterexample has r - s ≥ 401 (and automatically s ≥ 2 (r - s)). | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `h_mo-181683_prove`

OPEN

No proof found and nothing submitted. `main` looks like a genuinely open Diophantine statement, not something reachable with Mathlib.

- **Statement check:** the formalization is faithful (divisibility in ℤ, `s < r` so the Nat subtraction is harmless, `r - s = 1` is the trivial family since the right side is 0). No vacuity, so not a BUG.
- **Numerics:** with d = r − s, an exhaustive search over 2 ≤ d ≤ 3·10^7 (all r with r² | d⁴−1, via sieve factorization of d−1, d+1, d²+1) finds only two solutions with d ≥ 2: (r,s) = (10,3) and (255,4). Both satisfy 2r > 3s, so there is no counterexample in that range.
- **Why it is not a finite check:** a counterexample needs 3s ≥ 2r, i.e. r ≥ 3d, and size bounds only give d > 72 and 3d ≤ r < 0.73·d^(4/3). That window is unbounded.
- **Why no local obstruction was found:** in that window there are 79 pairs with r² | d⁴−1 for d ≤ 3·10^7 (e.g. d=99, r=364; d=239, r=1352; d=577, r=1768), mostly from Pell-type d. None of them also has s | d⁴−1, but that appears to be rarity rather than structure. The heuristic count of solutions is about Σ 1/d², which suggests finitely many but gives no proof.
- **Reformulations tried, none giving a descent or contradiction:**
  - the reciprocal pair s | r⁴−1 and r | s⁴−1;
  - the quadratic in r, r²t − 4s³r + (s⁴−1) = 0 — its other root is not an integer, so no Vieta jumping;
  - the split r = ab with a² | d²−1 and b² | d²+1.

A proof would need control of the squarefull part of d⁴−1 together with a divisibility condition on the cofactor, which I could not get by elementary means.

Files are in <repo>/pipeline/attempts/swarm200/h_mo-181683_prove/:
- srch.c — full solution search
- near.c — search for near-misses (r² | d⁴−1 and s | d⁴−1 without the full product condition)
- near2.c — count of r² | d⁴−1 with r ≥ 3d
- brute.py — independent brute-force cross-check for small d

### Job `h_mo-181683_refute`

OPEN

No counterexample exists with r ≤ 10^8, and the formalization is faithful (no BUG), so nothing was submitted.

**Audit of the statement** (`<repo>/oma/statements/mo-181683.lean`):
- `r - s` in the conclusion is Nat subtraction, but `s < r` is a hypothesis, so there is no truncation.
- The divisibility is in ℤ with proper casts, and `1 ≤ s` rules out the zero divisor.
- The hypotheses are satisfiable (e.g. s = 1, r = 2), so the statement is not vacuous.
- The quantifier order matches the source conjecture.

**Counterexample search:** a counterexample needs d = r − s ≥ 2 with 3s ≥ 2r (so d ≤ r/3), gcd(r, s) = 1 and 4r²s | d⁴ − 1. In particular d must be a fourth root of unity mod r².
- For every r in [3, 10^8] I enumerated all fourth roots of unity mod r², kept those with 1 < d ≤ r/3, and tested the full divisibility exactly in 128-bit arithmetic.
- Only 73 (r, d) pairs passed the r² | d⁴ − 1 filter in that range, and none satisfied 4r²s | d⁴ − 1 with gcd 1.
- The candidate count matched a brute-force Python check for r < 3000 (8 pairs in both).

**Why I stopped:** by a rough density heuristic the expected number of counterexamples beyond 10^8 is tiny, so the statement is most likely true. I found no proof route: the condition couples r⁴ ≡ 1 (mod s) with s⁴ ≡ 1 (mod r²), and I see no descent or size argument that closes it. No negation is provable, so no `OMA.disproof` was written.

Files are in `<repo>/pipeline/attempts/swarm200/h_mo-181683_refute/`:
- `srch_refute.cpp`
- `srch_refute`
- `out_0.txt` … `out_4.txt` (cover r from 3·10^6 to 10^8 only; the r < 3·10^6 run was printed to the terminal and not saved)

### Job `h_mo-181683_split`

PARTIAL the conjecture is proved in Lean for r - s ≤ 400; the general case remains open and nothing was submitted.

**What was proved** (compiles with 0 errors, 0 sorry, 137 s under `oma_lean_check.sh`):
- `OMA.Mo181683Split.partial_main`: under the hypotheses of `main` plus `r - s ≤ 400`, the conclusion `r - s = 1 ∨ 3 * s < 2 * r` holds. Coprimality is not needed.
- `OMA.Mo181683Split.core`: for naturals with `2 ≤ d`, `2 * d ≤ s` and `4 * (s + d) ^ 2 * s ∣ d ^ 4 - 1`, we get `401 ≤ d`.
- Method: write d = r - s. A counterexample has d ≥ 2 and s ≥ 2d, and divisibility gives 4r²s ≤ d⁴ - 1. If s ≥ 4d then 4r²s ≥ 400d³, forcing d > 400, so for d ≤ 400 only 2d ≤ s < 4d remains, which a `decide +kernel` search (`chk 399`) rules out.

**Precise residual:** show there are no d ≥ 401 and s ≥ 2d with 4(s+d)²s ∣ d⁴ - 1.
- By size, any such s must satisfy 2d ≤ s and 4(s+d)²s ≤ d⁴ - 1, so s is below roughly 0.48·d^(4/3).
- Size alone leaves this window nonempty for every d ≥ 73, and I found no structural obstruction.
- A heuristic count puts the expected number of counterexamples at about 1e-4, so the statement is very likely true but looks like a genuinely open Diophantine problem.

**False/vacuous check:**
- The hypotheses are not contradictory: (r,s) = (10,3) and (255,4) satisfy them, and both satisfy the conclusion.
- A C brute-force search (not Lean-verified) over 2 ≤ d < 61000 and every s ≥ 2d with 4r²s ≤ d⁴ - 1 found no counterexample.
- The formalization matches the source statement; no bug found.

Files are in `<repo>/pipeline/attempts/swarm200/h_mo-181683_split/`:
- `partial_split.lean`
- `srch_split.c`
- `o1.txt` … `o5.txt`
