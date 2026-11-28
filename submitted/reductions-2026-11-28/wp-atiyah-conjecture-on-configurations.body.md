**Full disproof** of wp-atiyah-conjecture-on-configurations (Atiyah 2001, *Configurations of points*, Conjecture 2.1, Wikipedia-catalogue encoding).
Lean statement proved: `theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_atiyah_conjecture_on_configurations.main)`. In words: there is an n (here n = 69) and an injective `p : Fin n → Fin 3 → ℝ` with `(configurationMatrix p).det = 0`.

**Literature.** Jan Eickhoff, *Singular Atiyah Configurations*, arXiv:2610.33090v2, gives the 69-point counterexample. Eickhoff is the author of the mathematical disproof.

**Reused formalization (credit).** Lines 56–2914 are the body (lines 19–2877) of the merged, CI-checked site proof `proofs/AtiyahSutcliffe.conjecture_one.lean` (namespace `AtiyahBoundary`). They are copied byte for byte (checked with diff), and only that file's final `OMA.disproof` is left out. Credit for that formalization and its exact arithmetic certificate goes to its author, whose credit note is kept in the file. The 4 Formal Conjectures definitions it relies on (`Point`, `directionLift`, `linearFactor`, `pointPolynomial`, from `Arxiv/1102.4662/AtiyahSutcliffe.lean`) are inlined verbatim in `namespace AtiyahSutcliffe`, because the lint allows only Mathlib imports after the statement import. These definitions are intermediate only: the final theorem mentions only the statement's own `directionFactor` and `configurationMatrix`.

**New glue (`OMA.AtiyahTransfer`, about 95 lines).**
- `phi := MvPolynomial.aeval ![1, X]` is the dehomogenization.
- `factor_match`: for every v, `phi (linearFactor (directionLift v)) = C c * directionFactor v` with c ≠ 0. Here c = 1 at the north pole (‖v‖ = v 2), and c = −1/(‖v‖ − v 2) otherwise.
- `row_match`: the same holds for each column product, with c equal to a product of nonzero constants.
- `transfer`: if `det (configurationMatrix x) ≠ 0`, then the `pointPolynomial x` are linearly independent. Proof sketch:
  1. Apply phi to a linear relation Σ aᵢ Pᵢ = 0.
  2. Read off the first n coefficients. This gives `configurationMatrix.mulVec (a·c) = 0`.
  3. `Matrix.eq_zero_of_mulVec_eq_zero` then gives aᵢcᵢ = 0, so aᵢ = 0.
  No degree bound is needed.
- `inj_coe`: injectivity carries over from `Point` to `Fin 3 → ℝ`.

**Final step.** Assume wp `main` holds. `signChangeHasRoot` gives a t ∈ (0,1) with `pathDet t = 0`. Then `points t` is injective, `main` gives det ≠ 0, and `transfer` gives linear independence. This contradicts `AtiyahBoundary.final_bridge`.

**Hypotheses.** None. This is an unconditional disproof, not a reduction.

**Evidence.**
- `oma_check.sh wp-atiyah-conjecture-on-configurations` printed `VERDICT: PASS`: lint ok, compiles in about 50 s, and `OMA.disproof` depends only on the axioms propext, Classical.choice and Quot.sound.
- Rerun by the integrator: log in `attempts/focus/wp-atiyah-conjecture-on-configurations/integrator_gate.log`.
- A second, independent transfer route (`alt_direct_full.lean`: planar embedding, no MvPolynomial, rescaled real coefficient matrix) also passes the gate.

Lean glue written with AI assistance (Claude).
