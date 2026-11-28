import OMAStatements.S_oeis_a097332
import Mathlib

namespace OMA.A097332Proof

open PowerSeries OMA.S_oeis_a097332

lemma dnum (m : ℕ) [m.AtLeastTwo] : derivative ℚ (no_index (OfNat.ofNat m : ℚ⟦X⟧)) = 0 := by
  rw [← map_ofNat C m]; exact derivative_C

lemma cnum (m n : ℕ) [m.AtLeastTwo] (f : ℚ⟦X⟧) :
    coeff n ((no_index (OfNat.ofNat m : ℚ⟦X⟧)) * f) = (OfNat.ofNat m : ℚ) * coeff n f := by
  rw [← map_ofNat C m, coeff_C_mul]

lemma cx (f : ℚ⟦X⟧) (j k : ℕ) : coeff (k + j) (X ^ j * f) = coeff k f :=
  coeff_X_pow_mul f j k

lemma root_sq : rootSeries * rootSeries = (1 + X) * (1 - 3 * X) := by
  have h : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) * PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)
      = 1 + X := by
    rw [← PowerSeries.binomialSeries_add]
    have : (1 / 2 + 1 / 2 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
    rw [this, PowerSeries.binomialSeries_nat, pow_one]
  have h3 : (C (-3 : ℚ) : ℚ⟦X⟧) = -3 := by
    rw [map_neg, map_ofNat]
  unfold rootSeries
  have h2 := congrArg (rescale (-3 : ℚ)) h
  rw [map_mul, map_add, map_one, rescale_X, h3] at h2
  linear_combination
    (rescale (-3 : ℚ) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) *
      rescale (-3 : ℚ) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))) * h + (1 + X) * h2

lemma ode_R :
    2 * derivative ℚ rootSeries - 4 * (X ^ 1 * derivative ℚ rootSeries)
      - 6 * (X ^ 2 * derivative ℚ rootSeries) + 2 * rootSeries + 6 * (X ^ 1 * rootSeries) = 0 := by
  have hsq := root_sq
  have hD : derivative ℚ (rootSeries * rootSeries) = derivative ℚ ((1 + X) * (1 - 3 * X) : ℚ⟦X⟧) :=
    congrArg _ hsq
  have hP : derivative ℚ ((1 + X) * (1 - 3 * X) : ℚ⟦X⟧) = -2 - 6 * X := by
    simp [dnum]
    ring
  rw [hP, Derivation.leibniz, smul_eq_mul] at hD
  linear_combination (-2 * derivative ℚ rootSeries) * hsq + rootSeries * hD

lemma rec_R (k : ℕ) :
    2 * ((k : ℚ) + 4) * coeff (k + 4) rootSeries - 4 * ((k : ℚ) + 3) * coeff (k + 3) rootSeries
      - 6 * ((k : ℚ) + 2) * coeff (k + 2) rootSeries + 2 * coeff (k + 3) rootSeries
      + 6 * coeff (k + 2) rootSeries = 0 := by
  have h := congrArg (coeff (k + 3)) ode_R
  simp only [map_add, map_sub, cnum, map_zero] at h
  rw [cx _ 1 (k + 2), cx _ 2 (k + 1), cx _ 1 (k + 2)] at h
  simp only [coeff_derivative] at h
  push_cast at h
  linear_combination h

lemma gen_eq : 2 * (X ^ 1 * generatingSeries) - 2 * (X ^ 2 * generatingSeries)
    = 1 + X - rootSeries := by
  have hc : constantCoeff rootSeries = 1 := by
    unfold rootSeries
    rw [map_mul, binomialSeries_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
      coeff_zero_eq_constantCoeff_apply, binomialSeries_constantCoeff]
    norm_num
  have hU : (1 - X + rootSeries) * (1 - X + rootSeries)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [hc])
  have h1 : (1 - X : ℚ⟦X⟧) * (1 - X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hsq := root_sq
  unfold generatingSeries
  linear_combination (2 * X * (1 + 2 * X * (1 - X + rootSeries)⁻¹)) * h1
    + (1 - X - rootSeries) * hU + ((1 - X + rootSeries)⁻¹) * hsq

lemma diff_a (m : ℕ) :
    2 * coeff (m + 1) generatingSeries - 2 * coeff m generatingSeries
      = - coeff (m + 2) rootSeries := by
  have h := congrArg (coeff (m + 2)) gen_eq
  simp only [map_add, map_sub, cnum] at h
  rw [cx _ 1 (m + 1), cx _ 2 m] at h
  simp [coeff_one, coeff_X] at h
  linear_combination h

end OMA.A097332Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a097332.main := by
  intro k
  have h0 := OMA.A097332Proof.diff_a k
  have h1 := OMA.A097332Proof.diff_a (k + 1)
  have h2 := OMA.A097332Proof.diff_a (k + 2)
  have hr := OMA.A097332Proof.rec_R k
  simp only [OMA.S_oeis_a097332.a]
  linear_combination (((k : ℚ) + 4) / 2) * h2 + ((1 - 2 * ((k : ℚ) + 3)) / 2) * h1
    + ((6 - 3 * ((k : ℚ) + 3)) / 2) * h0 - (1 / 4) * hr
