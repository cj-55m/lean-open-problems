# mo-435208: partial results

**Problem (lefttosolve.com id `mo-435208`).** Non-Wieferich numbers if the set of non-Wieferich primes is finite.

**Status (2026-11-28): not solved.** Proved: main <-> infinitely many odd non-Wieferich primes; the conclusion set is unconditionally infinite. The formalization is degenerate (findings.md #8).

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `h_mo-435208_refute__audit_refute.lean` | `main_iff`: main is equivalent to the infinitude of (odd) non-Wieferich primes. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `h_mo-435208_split__split_mo435208.lean` | `main_iff`: `main` is equivalent to the infinitude of (odd) non-Wieferich primes. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `h_mo-435208_prove`

OPEN

**Why the conclusion is unconditionally false:**
- Take n = 3q with q prime and q ≡ 2 (mod 3), q ≠ 3. Then n is odd and squarefree, and φ(n) = 2(q−1) with 3 ∤ (q−1).
- The order of 2 mod 9 is 6, so 9 ∣ 2^φ(n) − 1 iff 3 ∣ φ(n), which fails here.
- Hence 9 ∤ 2^φ(n) − 1, so n² ∤ 2^φ(n) − 1 and n is non-Wieferich. Example: n = 15, φ = 8, 2^8 − 1 = 255, and 225 ∤ 255.
- There are infinitely many primes q ≡ 2 (mod 3) by an elementary argument, so `{n | Odd n ∧ Squarefree n ∧ ¬ IsWieferich n}` is infinite with no hypothesis needed.

**Consequence for `main`:**
- `main` has the form (finitely many odd non-Wieferich primes) → False, so it holds iff there are infinitely many non-Wieferich primes.
- A disproof would need finitely many non-Wieferich primes, which is also open and believed false.

**Formalization note (not a vacuity BUG):** the statement faithfully encodes the source's Q1 with the answer "yes". The honest mathematical answer to Q1 is "no, given the hypothesis", via the 3q family above, but in Lean that "no" is only provable if the hypothesis is consistent, which is itself the open problem. Neither direction is closable by a formalization loophole.

**Files:** none created. Statement read from `<repo>/oma/statements/mo-435208.lean`; no scout note existed at `<repo>/pipeline/r4plans/mo-435208.txt`.

### Job `h_mo-435208_refute`

OPEN

**What was proved** (compiles with 0 errors, 0 sorry under `oma_lean_check.sh`; not run through `oma_check.sh` since it is not a solution or disproof):

- `OMA.Audit435208.concl_infinite`: the conclusion set `{n | Odd n ∧ Squarefree n ∧ ¬ IsWieferich n}` is unconditionally infinite.
  - Witnesses are n = 3q with q prime, q ≡ 2 (mod 3), q ≠ 2.
  - Then φ(n) = 2(q−1) with q−1 ≡ 1 (mod 3), so 2^φ(n) ≡ 4 (mod 9), so 9 ∤ 2^φ(n) − 1 and hence n² ∤ 2^φ(n) − 1.
  - Infinitely many such q come from Dirichlet's theorem in Mathlib (`Nat.infinite_setOf_prime_and_eq_mod`).
- `OMA.Audit435208.main_iff`: `(type_of% @OMA.S_mo_435208.main) ↔ {p | p.Prime ∧ p ≠ 2 ∧ ¬ IsWieferich p}.Infinite`.

**Why this blocks both directions:**

- **Proving `main`** requires showing the hypothesis is false, i.e. infinitely many non-Wieferich primes. This is known only conditionally (e.g. under abc).
- **Disproving `main`** requires showing all but finitely many primes are Wieferich. This is believed false and is far out of reach.

**Audit verdict:** this is not a vacuity bug in the BUG sense. The definitions are faithful: `IsWieferich` is read literally, Nat subtraction is harmless because 2^φ(n) ≥ 1, and the hypothesis set is nonempty because 3 is non-Wieferich. The formalized "answer yes" is true only if its hypothesis is false, so the intended Q1 content is degenerate: under the hypothesis the answer to Q1 is provably "no".

Files are in <repo>/pipeline/attempts/swarm200/h_mo-435208_refute:
- audit_refute.lean

### Job `h_mo-435208_split`

OPEN

`main` as formalized is equivalent to an open problem (infinitely many non-Wieferich primes), so nothing was submitted. The equivalence is proved in Lean and compiles with 0 errors and 0 sorries under `oma_lean_check.sh`.

**What was proved** (`<repo>/pipeline/attempts/swarm200/h_mo-435208_split/split_mo435208.lean`):
- **`three_mul_mem`**: for every prime `q > 3` with `q % 3 = 2`, the number `3 * q` is odd, squarefree and not Wieferich. The reason is that `φ(3q) = 2(q-1)` with `q - 1 ≡ 1 (mod 3)`, so `2^φ(3q) = 4^(3k+1) ≡ 4 (mod 9)` and `9 ∤ 2^φ(3q) - 1`.
- **`concl_infinite`**: the conclusion set `{n | Odd n ∧ Squarefree n ∧ ¬ IsWieferich n}` is infinite unconditionally, using Dirichlet via `Nat.forall_exists_prime_gt_and_modEq`.
- **`main_iff`**: `main ↔ {p | p.Prime ∧ p ≠ 2 ∧ ¬ IsWieferich p}.Infinite`.

**Residual:** the infinitude of odd non-Wieferich primes, which is exactly what `main` now reduces to. It is known only conditionally (Silverman, under abc) and is not attackable with Mathlib.

**Vacuity check:**
- The hypotheses are not provably contradictory; that would be the same open problem.
- A disproof of `main` would need finitely many non-Wieferich primes, which is almost certainly false.
- This is not a BUG in the strict sense, but the formalization is degenerate: the source's Q1 has the answer "no" trivially via `n = 3q`, so `main` ("yes, as an implication") can only hold vacuously, by the hypothesis failing.

### Job `red_07`

NOT-WORTH mo-435208 — the only route to `main` is a vacuous truth, so a reduction would package a formalization defect rather than move difficulty (effectively BUG).

**What the earlier agents' result actually says** (I recompiled `split_mo435208.lean`: 0 errors, 0 sorry):
- `concl_infinite`: the conclusion set `{n | Odd n ∧ Squarefree n ∧ ¬ IsWieferich n}` is infinite unconditionally. For every prime `q > 3` with `q % 3 = 2`, `3*q` is odd, squarefree and non-Wieferich, because `2^(2(q-1)) % 9 = 4`.
- `main_iff`: `main ↔ {p | p.Prime ∧ p ≠ 2 ∧ ¬ IsWieferich p}.Infinite`.

**Why no reduction:**
- **Vacuous only:** `main` is an implication whose conclusion is provably false, so it can hold only when its hypothesis fails. The job rules say to report that as BUG, not package it.
- **Hypotheses not attackable:** any honest hypothesis set must contain "infinitely many non-Wieferich primes" (or something stronger, such as an abc-type bound on Mersenne numbers). That is a famous open problem, known only under abc (Silverman 1988).
- **Second hypothesis would be artificial:** the site lint needs at least two hypotheses, but every natural route needs only one. The second would be a withheld provable lemma or an arbitrary split.
- **Disproof is no better:** `¬ main` is equivalent to "finitely many non-Wieferich primes", so neither direction of `main` expresses the real answer to the MathOverflow question.

**What is publishable instead:** `concl_infinite` is a complete Lean-verified answer "no" to Q1 as formalized. The fitting channel is a statement-defect report or comment on mo-435208, with that theorem attached, proposing the statement be restated (for example as the negation of the conclusion's finiteness). That is the orchestrator's or owner's decision.

Files are in `<repo>/pipeline/attempts/swarm200/`:
- `red_07/red07_recheck.lean` (recompiled copy)
- `h_mo-435208_split/split_mo435208.lean` (source proof)
- `h_mo-435208_refute/audit_refute.lean` (independent second proof of the same facts, not recompiled here)
