import OMAStatements.S_oeis_a126362
import Mathlib

namespace OMA.A126362
open Finset Matrix PowerSeries OMA.S_oeis_a126362

theorem step (v w : Fin 8 → ℤ)
    (h : ∀ i : Fin 8, ∑ j : Fin 8, (if i.val ≤ j.val+1 ∧ j.val ≤ i.val+1 then (1:ℤ) else 0) * v j = w i) :
    adjacency *ᵥ v = w := by
  funext i
  simpa [adjacency, Matrix.mulVec, dotProduct] using h i

theorem v1 : adjacency ^ 1 *ᵥ ones = ![2,3,3,3,3,3,3,2] := by
  rw [pow_one]; apply step; decide +kernel

theorem v2 : adjacency ^ 2 *ᵥ ones = ![5,8,9,9,9,9,8,5] := by
  rw [pow_succ', ← mulVec_mulVec, v1]; apply step; decide +kernel

theorem v3 : adjacency ^ 3 *ᵥ ones = ![13,22,26,27,27,26,22,13] := by
  rw [pow_succ', ← mulVec_mulVec, v2]; apply step; decide +kernel

theorem v4 : adjacency ^ 4 *ᵥ ones = ![35,61,75,80,80,75,61,35] := by
  rw [pow_succ', ← mulVec_mulVec, v3]; apply step; decide +kernel

theorem hb : adjacency ^ 4 *ᵥ ones = (5:ℤ) • (adjacency ^ 3 *ᵥ ones) - (6:ℤ) • (adjacency ^ 2 *ᵥ ones)
    - adjacency ^ 1 *ᵥ ones + (2:ℤ) • (adjacency ^ 0 *ᵥ ones) := by
  rw [v4, v3, v2, v1, pow_zero, one_mulVec]
  funext i
  fin_cases i <;> simp [ones]

theorem hv (n : ℕ) : adjacency ^ (n+4) *ᵥ ones = (5:ℤ) • (adjacency ^ (n+3) *ᵥ ones)
    - (6:ℤ) • (adjacency ^ (n+2) *ᵥ ones) - adjacency ^ (n+1) *ᵥ ones + (2:ℤ) • (adjacency ^ n *ᵥ ones) := by
  have := congrArg (fun v => adjacency ^ n *ᵥ v) hb
  simp only [mulVec_add, mulVec_sub, mulVec_smul, mulVec_mulVec, ← pow_add] at this
  exact this

theorem rec (n : ℕ) : a (n+5) = 5 * a (n+4) - 6 * a (n+3) - a (n+2) + 2 * a (n+1) := by
  show ∑ i : Fin 8, (adjacency ^ (n+4) *ᵥ ones) i = 5 * ∑ i : Fin 8, (adjacency ^ (n+3) *ᵥ ones) i
    - 6 * ∑ i : Fin 8, (adjacency ^ (n+2) *ᵥ ones) i - ∑ i : Fin 8, (adjacency ^ (n+1) *ᵥ ones) i
    + 2 * ∑ i : Fin 8, (adjacency ^ n *ᵥ ones) i
  rw [hv]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem a1 : a 1 = 8 := by
  show ∑ i : Fin 8, (adjacency ^ 0 *ᵥ ones) i = 8
  simp [ones]

theorem a2 : a 2 = 22 := by
  show ∑ i : Fin 8, (adjacency ^ 1 *ᵥ ones) i = 22
  rw [v1]; simp [Fin.sum_univ_eight]

theorem a3 : a 3 = 62 := by
  show ∑ i : Fin 8, (adjacency ^ 2 *ᵥ ones) i = 62
  rw [v2]; simp [Fin.sum_univ_eight]

theorem a4 : a 4 = 176 := by
  show ∑ i : Fin 8, (adjacency ^ 3 *ᵥ ones) i = 176
  rw [v3]; simp [Fin.sum_univ_eight]

theorem cf (n : ℕ) : coeff n (denominator * generating) =
    a n - 5 * (if 1 ≤ n then a (n-1) else 0) + 6 * (if 2 ≤ n then a (n-2) else 0)
      + (if 3 ≤ n then a (n-3) else 0) - 2 * (if 4 ≤ n then a (n-4) else 0) := by
  have e : denominator * generating = -(C (2:ℤ) * (X^4 * PowerSeries.mk a)) + X^3 * PowerSeries.mk a
      + C (6:ℤ) * (X^2 * PowerSeries.mk a) - C (5:ℤ) * (X^1 * PowerSeries.mk a) + PowerSeries.mk a := by
    simp only [denominator, generating]; ring
  rw [e]
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow_mul', coeff_mk]
  simp only [mul_ite, mul_zero]
  ring

theorem cn (n : ℕ) : coeff n numerator =
    4 * (if n = 4 then 1 else 0) + (if n = 3 then 1 else 0) - 12 * (if n = 2 then 1 else 0)
      + 3 * (if n = 1 then 1 else 0) + (if n = 0 then 1 else 0) := by
  simp only [numerator, map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]

end OMA.A126362

theorem OMA.solution : type_of% @OMA.S_oeis_a126362.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    exact OMA.A126362.rec m
  · ext n
    rw [OMA.A126362.cf, OMA.A126362.cn]
    have h0 : OMA.S_oeis_a126362.a 0 = 1 := rfl
    by_cases h : n < 5
    · interval_cases n <;>
        simp [h0, OMA.A126362.a1, OMA.A126362.a2, OMA.A126362.a3, OMA.A126362.a4]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have := OMA.A126362.rec m
      simp
      linarith
