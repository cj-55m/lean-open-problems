import OMAStatements.S_oeis_a126360
import Mathlib

namespace OMA.A126360

open Finset Matrix PowerSeries OMA.S_oeis_a126360

lemma mv (u : Fin 6 → ℤ) : adjacency *ᵥ u =
    ![u 0 + u 1, u 0 + u 1 + u 2, u 1 + u 2 + u 3, u 2 + u 3 + u 4, u 3 + u 4 + u 5,
      u 4 + u 5] := by
  ext i
  fin_cases i <;> simp [adjacency, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

lemma v1 : adjacency *ᵥ ones = ![2, 3, 3, 3, 3, 2] := by
  rw [mv]; ext i; fin_cases i <;> simp [ones]

lemma v2 : adjacency ^ 2 *ᵥ ones = ![5, 8, 9, 9, 8, 5] := by
  rw [pow_two, ← mulVec_mulVec, v1, mv]; ext i; fin_cases i <;> simp

lemma v3 : adjacency ^ 3 *ᵥ ones = ![13, 22, 26, 26, 22, 13] := by
  rw [pow_succ', ← mulVec_mulVec, v2, mv]; ext i; fin_cases i <;> simp

lemma vec (m : ℕ) (i : Fin 6) : (adjacency ^ (m + 3) *ᵥ ones) i =
    4 * (adjacency ^ (m + 2) *ᵥ ones) i - 3 * (adjacency ^ (m + 1) *ᵥ ones) i
      - (adjacency ^ m *ᵥ ones) i := by
  have h : adjacency ^ 3 *ᵥ ones
      = (4 : ℤ) • (adjacency ^ 2 *ᵥ ones) - (3 : ℤ) • (adjacency *ᵥ ones) - ones := by
    rw [v3, v2, v1]; ext i; fin_cases i <;> simp [ones]
  have h2 : adjacency ^ (m + 3) *ᵥ ones = (4 : ℤ) • (adjacency ^ (m + 2) *ᵥ ones)
      - (3 : ℤ) • (adjacency ^ (m + 1) *ᵥ ones) - adjacency ^ m *ᵥ ones := by
    rw [pow_add adjacency m 3, pow_add adjacency m 2, pow_succ adjacency m, ← mulVec_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul]
  have h3 := congrFun h2 i
  simpa using h3

lemma rec (m : ℕ) : a (m + 4) = 4 * a (m + 3) - 3 * a (m + 2) - a (m + 1) := by
  simp only [a]
  rw [Finset.sum_congr rfl (fun i _ => vec m i)]
  simp [Finset.sum_sub_distrib, Finset.mul_sum]

lemma a1 : a 1 = 6 := by
  show ∑ i : Fin 6, (adjacency ^ 0 *ᵥ ones) i = 6
  simp [ones]

lemma a2 : a 2 = 16 := by
  show ∑ i : Fin 6, (adjacency ^ 1 *ᵥ ones) i = 16
  simp [v1, Fin.sum_univ_succ]

lemma a3 : a 3 = 44 := by
  show ∑ i : Fin 6, (adjacency ^ 2 *ᵥ ones) i = 44
  simp [v2, Fin.sum_univ_succ]

lemma a0 : a 0 = 1 := rfl

end OMA.A126360

open Finset Matrix PowerSeries OMA.S_oeis_a126360 OMA.A126360 in
theorem OMA.solution : type_of% @OMA.S_oeis_a126360.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    exact OMA.A126360.rec m
  · have e : denominator * generating = X ^ 3 * generating + C 3 * (X ^ 2 * generating)
        - C 4 * (X ^ 1 * generating) + generating := by
      unfold denominator; ring
    rw [e]
    unfold numerator generating
    ext n
    by_cases hn : n < 4
    · interval_cases n <;>
        simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow_mul', coeff_mk,
          coeff_one, coeff_X_pow, coeff_X] <;>
        simp [a0, a1, a2, a3]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have h := OMA.A126360.rec m
      simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow_mul', coeff_mk,
        coeff_one, coeff_X_pow, coeff_X]
      simp
      linarith
