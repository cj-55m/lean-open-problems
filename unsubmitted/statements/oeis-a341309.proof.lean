import OMAStatements.S_oeis_a341309
import Mathlib

namespace OMA.A341309Proof

open OMA.S_oeis_a341309

lemma sumIco (m k : ℕ) : (∑ i ∈ Finset.Ico m (m + k), i) * 2 + k = k * (2 * m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 from rfl, Finset.sum_Ico_succ_top (Nat.le_add_right m k)]
    nlinarith [ih]

lemma sumOdd (m j : ℕ) : ∑ i ∈ Finset.Ico m (m + (2 * j + 1)), i = (2 * j + 1) * (m + j) := by
  have h := sumIco m (2 * j + 1)
  nlinarith [h]

lemma le_t (n k : ℕ) : k ≤ A003056 n ↔ k * (k + 1) ≤ 2 * n := by
  unfold A003056
  have h1 : 1 ≤ Nat.sqrt (8 * n + 1) := Nat.le_sqrt.mpr (by omega)
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  constructor
  · intro h
    have h2 : 2 * k + 1 ≤ Nat.sqrt (8 * n + 1) := by omega
    have h3 := Nat.le_sqrt.mp h2
    nlinarith [h3]
  · intro h
    have h2 : 2 * k + 1 ≤ Nat.sqrt (8 * n + 1) := Nat.le_sqrt.mpr (by nlinarith [h])
    omega

end OMA.A341309Proof

open OMA.S_oeis_a341309 OMA.A341309Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a341309.main := by
  intro n hn
  unfold a totalParts oddConsecutive
  symm
  apply Finset.sum_nbij' (i := fun p => p.2) (j := fun d => (n / d - (d - 1) / 2, d))
  · rintro ⟨m, k⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨hm1, hm2⟩, hk1, hk2⟩, ⟨j, rfl⟩, hs⟩ := hp
    rw [sumOdd] at hs
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨⟨m + j, hs.symm⟩, by omega⟩, ⟨j, rfl⟩, ?_⟩
    rw [le_t]
    nlinarith [hs, hm1]
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨⟨c, rfl⟩, hn0⟩, ⟨j, rfl⟩, ht⟩ := hd
    rw [le_t] at ht
    have hc : j + 1 ≤ c := by
      by_contra hlt
      have : c ≤ j := by omega
      nlinarith [this]
    have hdiv : (2 * j + 1) * c / (2 * j + 1) = c := Nat.mul_div_cancel_left c (by omega)
    have hj : (2 * j + 1 - 1) / 2 = j := by omega
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, hdiv, hj]
    refine ⟨⟨⟨by omega, ?_⟩, by omega, ?_⟩, ⟨j, rfl⟩, ?_⟩
    · exact le_trans (Nat.sub_le _ _) (Nat.le_mul_of_pos_left _ (by omega))
    · nlinarith [hc]
    · rw [sumOdd]
      have : c - j + j = c := by omega
      rw [this]
  · rintro ⟨m, k⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨hm1, hm2⟩, hk1, hk2⟩, ⟨j, rfl⟩, hs⟩ := hp
    rw [sumOdd] at hs
    have hdiv : n / (2 * j + 1) = m + j := by
      rw [← hs]; exact Nat.mul_div_cancel_left _ (by omega)
    have hj : (2 * j + 1 - 1) / 2 = j := by omega
    simp only [hdiv, hj, Prod.mk.injEq, and_true]
    omega
  · intro d hd
    rfl
  · intro p hp
    rfl
