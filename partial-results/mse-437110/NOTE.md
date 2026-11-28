# mse-437110: partial results

**Problem (lefttosolve.com id `mse-437110`).** Is there an odd x > 1 whose square has only decimal digits 0 and 1? (main asserts such x exists.)

**Status (2026-11-28): not solved.** Proved: necessary conditions on a witness (x^2 ends in 001; x mod 500 is 1, 249, 251 or 499). No witness below 10^23 (computer search). The statement is very likely false, but neither direction is in reach.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `h_mse-437110_split__partial_h437110.lean` | `x_mod_500`: Hence x is congruent to 1, 249, 251 or 499 modulo 500. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `h_mse-437110_prove`

OPEN

- **Statement:** `main` asks for an odd x > 1 whose square has only decimal digits 0 and 1. The formalization is faithful to the source question, so this is not a BUG or vacuous-truth case.
- **Why it is open:** a proof needs an explicit witness, and none is known. From memory (not checked against a source here), the conjecture is that the only squares with digits in {0,1} are powers of 100, which would make `main` false. So `main` is probably false, yet it cannot be disproved on the site as stated and has no witness to prove it.
- **Numerical evidence:** an exhaustive low-digit lifting search found no odd x with 1 < x < 10^21 whose square has only digits 0 and 1. The count of surviving residues mod 10^k is exactly 2^k (2,097,152 at k = 21), so the search is cheap but p-adic lifting gives no obstruction.
- **What blocked:** no modular obstruction exists, because solutions exist modulo every 10^k, so only a witness would prove `main`, and there is none below 10^21. No Lean file was written.

Files are in `<repo>/pipeline/attempts/swarm200/h_mse-437110_prove/`:
- `search_h437110.py` (run as `python3 -I search_h437110.py 21`, output ends `FOUND []`)

### Job `h_mse-437110_refute`

OPEN

- **Audit:** the formalization of `main` in `<repo>/oma/statements/mse-437110.lean` is faithful, so this is not a BUG. It says: there is an odd `x > 1` such that every digit of `Nat.digits 10 (x^2)` is 0 or 1. There is no Nat subtraction, `sInf`, `tsum` or junk value involved, and no vacuous reading, because `x^2 > 1` always has a non-empty digit list. It is exactly the "yes" reading of the open MSE question.
- **Refutation attempt:** disproving it means showing no odd square other than 1 has only digits 0 and 1, which is the open conjecture itself. No single modulus can settle it: an odd suffix of k digits always extends in exactly 2 ways, so there are 2^k valid suffixes at every length and no local obstruction.
- **Witness search:** an exhaustive suffix-lifting search found no odd `x` with `1 < x < 10^21` whose square has only digits 0 and 1 (4,194,302 nodes, about 13 s). So `main` has no small witness, and a proof would need a witness with at least 22 digits.
- **Files:** `<repo>/pipeline/attempts/swarm200/h_mse-437110_refute/search_refute.py` (run as `python3 search_refute.py 21`). No scout note existed at `<repo>/pipeline/r4plans/mse-437110.txt`.

### Job `h_mse-437110_split`

OPEN

**Search evidence.** An exhaustive suffix-lifting search found no witness with `1 < x < 10^23`.
- Any witness is coprime to 10, and each valid suffix mod `10^k` lifts to exactly 2 valid suffixes mod `10^(k+1)`, so there are `2^(k-1)` candidates at level k (4,194,304 at k = 23).
- Every candidate was tested on its full square; none passed.
- Heuristically the expected number of witnesses with k digits is about `(2/5)^k`, which sums to a finite total, so a witness beyond `10^23` is improbable.

**Proved in Lean** (compiles with 0 errors and 0 sorries under `oma_lean_check.sh`; these are necessary conditions on a witness, not a reduction of `main`):
- `OMA.H437110.step`: if all digits of `m` are in {0,1}, then `m % 10 ≤ 1` and the same holds for `m / 10`.
- `OMA.H437110.ends_001`: if `x` is odd and all digits of `x^2` are in {0,1}, then `x^2 % 1000 = 1`.
- `OMA.H437110.x_mod_500`: under the same hypotheses, `x % 500` is 1, 249, 251 or 499.

**Residual.** Either find an odd `x ≥ 10^23` with `x % 500 ∈ {1, 249, 251, 499}` and all digits of `x^2` in {0,1}, or prove none exists. The second would make `main` false, and there is no known technique for it: at every modulus `10^k` exactly `2^(k-1)` residues survive, so no congruence obstruction exists.

Files are in `<repo>/pipeline/attempts/swarm200/h_mse-437110_split/`:
- `partial_h437110.lean`
- `search_h437110.py`
