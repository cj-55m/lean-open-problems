# Files that failed re-checking

These files were produced by our agents but did **not** pass the re-check run while assembling this repository (2026-11-28).
They are kept for the record only. Nothing in them should be cited as a result. Most are drafts or fragments:
the result they were building towards is usually present elsewhere in a verified file, as noted below.

| File | Original location here | Re-check output |
|---|---|---|
| `unverified/partial-results/WrittenOnTheWallII.GraphConjecture189/w189_R1-H1-R1-H1-R1-H2_direct__d_small.lean` | `partial-results/WrittenOnTheWallII.GraphConjecture189/w189_R1-H1-R1-H1-R1-H2_direct__d_small.lean` | FAIL (re-checked 2026-11-28): oma_lean_check.sh: errors=5 sorry_decls=0. First errors: w189_R1-H1-R1-H1-R1-H2_direct__d_small.lean:47:49: error: don't know how to synthesize placeholder for argument `v`; w189_R1-H1-R1-H1-R1-H2_direct__d_small.lean:47:9: error: failed to infer `have` declaration type |
| `unverified/partial-results/WrittenOnTheWallII.GraphConjecture189/w189_R1-H2-R1-H2_direct__tB.lean` | `partial-results/WrittenOnTheWallII.GraphConjecture189/w189_R1-H2-R1-H2_direct__tB.lean` | FAIL (re-checked 2026-11-28): oma_lean_check.sh: errors=1 sorry_decls=0. First errors: w189_R1-H2-R1-H2_direct__tB.lean:14:2: error: failed to synthesize |
| `unverified/partial-results/WrittenOnTheWallII.GraphConjecture189/w189_R1-H2-R1-H2_direct__tC.lean` | `partial-results/WrittenOnTheWallII.GraphConjecture189/w189_R1-H2-R1-H2_direct__tC.lean` | FAIL (re-checked 2026-11-28): oma_lean_check.sh: errors=4 sorry_decls=0. First errors: w189_R1-H2-R1-H2_direct__tC.lean:4:2: error: failed to synthesize; w189_R1-H2-R1-H2_direct__tC.lean:6:2: error: failed to synthesize |
| `unverified/partial-results/mo-144208/v2_h_mo-144208_A__part_new.lean` | `partial-results/mo-144208/v2_h_mo-144208_A__part_new.lean` | FAIL (re-checked 2026-11-28): oma_lean_check.sh: errors=7 sorry_decls=0. First errors: v2_h_mo-144208_A__part_new.lean:4:0: error: unexpected identifier; expected command; v2_h_mo-144208_A__part_new.lean:66:10: error: expected token |
| `unverified/partial-results/mo-499750/red_06__red06_R1b.lean` | `partial-results/mo-499750/red_06__red06_R1b.lean` | FAIL (re-checked 2026-11-28): oma_lean_check.sh: errors=1 sorry_decls=0; oma_check_reduction.sh: VERDICT: FAIL. First errors: red_06__red06_R1b.lean:34:2: error: (kernel) deterministic timeout; Sub.lean:34:2: error: (kernel) deterministic timeout |
| `unverified/partial-results/oeis-a162657/h_oeis-a162657_split__split_t1.lean` | `partial-results/oeis-a162657/h_oeis-a162657_split__split_t1.lean` | FAIL (re-checked 2026-11-28): oma_lean_check.sh: errors=2 sorry_decls=0. First errors: h_oeis-a162657_split__split_t1.lean:12:78: error: unsolved goals; h_oeis-a162657_split__split_t1.lean:51:2: error: Tactic `simp` failed with a nested error: |
| `unverified/partial-results/oeis-a162657/h_oeis-a162657_split__split_t2.lean` | `partial-results/oeis-a162657/h_oeis-a162657_split__split_t2.lean` | FAIL (re-checked 2026-11-28): oma_lean_check.sh: TIMEOUT after 1800 s on the loaded machine (no error reported before the timeout). First errors: (see log) |
| `unverified/partial-results/oeis-a162657/red_02__red02_v1.lean` | `partial-results/oeis-a162657/red_02__red02_v1.lean` | FAIL (re-checked 2026-11-28): oma_lean_check.sh: errors=1 sorry_decls=0; oma_check_reduction.sh: VERDICT: FAIL. First errors: red_02__red02_v1.lean:99:10: error(lean.unknownIdentifier): Unknown constant `Nat.isPrimePow_iff_card_primeFactors_eq_one`; Sub.lean:99:10: error(lean.unknownIdentifier): Unknown constant `Nat.isPrimePow_iff_card_primeFactors_eq_one` |
| `unverified/partial-results/oeis-a279884/h_oeis-a279884_split__a279884_partial.lean` | `partial-results/oeis-a279884/h_oeis-a279884_split__a279884_partial.lean` | FAIL (re-checked 2026-11-28): oma_lean_check.sh: TIMEOUT after 1800 s on the loaded machine (no error reported before the timeout). First errors: (see log) |

Context:
- `mo-144208/v2_h_mo-144208_A__part_new.lean` is a fragment (it does not parse on its own). The same agent's complete file is
  `partial-results/mo-144208/v2_h_mo-144208_A__mo144208_partial_v2A.lean` (verified).
- `mo-499750/red_06__red06_R1b.lean` is a variant of the draft reduction `unsubmitted/reductions/mo-499750.R1.lean` (verified).
- `oeis-a162657/red_02__red02_v1.lean` is superseded by `partial-results/oeis-a162657/red_02__red02_v2.lean` (verified).
- The `WrittenOnTheWallII.GraphConjecture189/...direct__tB/tC.lean` files are test fragments of the complete proof
  `independent-proofs/site/WrittenOnTheWallII.GraphConjecture189.conjecture189.R1.H2.R1.H2.lean` (verified).
- `WrittenOnTheWallII.GraphConjecture189/w189_R1-H1-R1-H1-R1-H2_direct__d_small.lean` is a draft of the order-`2s+2` case, which is
  proved in `partial-results/WrittenOnTheWallII.GraphConjecture189/w189_R1-H1-R1-H1-R1-H2_closure__cl_tight.lean` (verified).
- `oeis-a162657/h_oeis-a162657_split__split_t1.lean` is an intermediate draft of the case split; the cases it covers are in
  `partial-results/oeis-a162657/h_oeis-a162657_split__split_partial.lean` (verified).
- `oeis-a162657/h_oeis-a162657_split__split_t2.lean` and `oeis-a279884/h_oeis-a279884_split__a279884_partial.lean` did not fail:
  they hit the 30-minute limit on a heavily loaded machine (both rely on large kernel computations) with no error reported
  before that point. We have no record of either file ever compiling to completion, so they are listed as unverified.
  The cases `split_t2` targets (prime powers) are also proved in the verified `split_partial.lean`.
