import OMAStatements.S_oeis_a307686
import Mathlib

namespace OMA.A307686Proof

open Finset PowerSeries
open OMA.S_oeis_a307686

/-- Pairs `(x, y)` of the two smaller sides of a triangle with perimeter `n`. -/
def P (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n + 1)) ×ˢ (range (n + 1))).filter fun p : ℕ × ℕ =>
    1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 + 2 * p.2 ≤ n ∧ n < 2 * p.1 + 2 * p.2

theorem a_eq (n : ℕ) : a n = ∑ p ∈ P n, p.1 := by
  unfold a P
  refine Finset.sum_nbij' (fun t => (t.1, t.2.1)) (fun p => (p.1, p.2, n - p.1 - p.2))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ ht
    simp only [mem_filter, mem_product, mem_range] at ht ⊢
    omega
  · rintro ⟨x, y⟩ hp
    simp only [mem_filter, mem_product, mem_range] at hp ⊢
    omega
  · rintro ⟨x, y, z⟩ ht
    simp only [mem_filter, mem_product, mem_range] at ht
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨x, y⟩ _
    rfl
  · rintro ⟨x, y, z⟩ _
    rfl

theorem a_small (n : ℕ) (hn : n < 3) : a n = 0 := by
  rw [a_eq]
  apply Finset.sum_eq_zero
  rintro ⟨x, y⟩ hp
  simp only [P, mem_filter, mem_product, mem_range] at hp
  omega

theorem a_step (n : ℕ) :
    a (n + 2) = a n + ∑ k ∈ Ioc ((n + 2) / 4) ((n + 2) / 3), k := by
  rw [a_eq, a_eq, ← Finset.sum_filter_add_sum_filter_not (P (n + 2)) (fun p => p.1 < p.2)]
  congr 1
  · refine Finset.sum_nbij' (fun p => (p.1, p.2 - 1)) (fun p => (p.1, p.2 + 1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [P, mem_filter, mem_product, mem_range] at hp ⊢
      omega
    · rintro ⟨x, y⟩ hp
      simp only [P, mem_filter, mem_product, mem_range] at hp ⊢
      omega
    · rintro ⟨x, y⟩ hp
      simp only [P, mem_filter, mem_product, mem_range] at hp
      simp only [Prod.mk.injEq, true_and]
      omega
    · rintro ⟨x, y⟩ hp
      simp only [Prod.mk.injEq, true_and]
      omega
    · rintro ⟨x, y⟩ _
      rfl
  · refine Finset.sum_nbij' (fun p => p.1) (fun k => (k, k)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [P, mem_filter, mem_product, mem_range, mem_Ioc] at hp ⊢
      omega
    · intro k hk
      simp only [P, mem_filter, mem_product, mem_range, mem_Ioc] at hk ⊢
      omega
    · rintro ⟨x, y⟩ hp
      simp only [P, mem_filter, mem_product, mem_range] at hp
      simp only [Prod.mk.injEq, true_and]
      omega
    · intro k _
      rfl
    · rintro ⟨x, y⟩ _
      rfl

theorem two_sum_Ioc (u v : ℕ) (h : u ≤ v) :
    2 * ((∑ k ∈ Ioc u v, k : ℕ) : ℤ) = (v : ℤ) * (v + 1) - (u : ℤ) * (u + 1) := by
  induction v, h using Nat.le_induction with
  | base => simp
  | succ w hw ih =>
    rw [Finset.sum_Ioc_succ_top hw]
    push_cast at ih ⊢
    linarith

theorem a_diff (m : ℕ) :
    2 * ((a (m + 2) : ℤ) - (a m : ℤ)) =
      (((m + 2) / 3 : ℕ) : ℤ) * ((((m + 2) / 3 : ℕ) : ℤ) + 1)
        - (((m + 2) / 4 : ℕ) : ℤ) * ((((m + 2) / 4 : ℕ) : ℤ) + 1) := by
  have h := two_sum_Ioc ((m + 2) / 4) ((m + 2) / 3) (by omega)
  rw [a_step]
  push_cast at h ⊢
  linarith

/-- The series with coefficients `(n / d) * (n / d + 1)`. -/
noncomputable def G (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((n / d : ℕ) : ℤ) * (((n / d : ℕ) : ℤ) + 1)

theorem G_step1 (d : ℕ) (hd : 0 < d) :
    (1 - X ^ d) * G d = PowerSeries.mk fun n => 2 * ((n / d : ℕ) : ℤ) := by
  ext n
  simp only [G, sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_mk]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, Nat.add_div_left m hd]
    push_cast
    ring
  · have h0 : n / d = 0 := Nat.div_eq_of_lt (by omega)
    simp [h0]

theorem G_step2 (d : ℕ) (hd : 0 < d) :
    (1 - X ^ d) * (PowerSeries.mk fun n => 2 * ((n / d : ℕ) : ℤ)) =
      PowerSeries.mk fun n => if d ≤ n then (2 : ℤ) else 0 := by
  ext n
  simp only [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_mk]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, Nat.add_div_left m hd]
    push_cast
    ring
  · have h0 : n / d = 0 := Nat.div_eq_of_lt (by omega)
    simp [h0]

theorem G_step3 (d : ℕ) :
    (1 - X ^ 1) * (PowerSeries.mk fun n => if d ≤ n then (2 : ℤ) else 0) =
      (X ^ d + X ^ d : PowerSeries ℤ) := by
  ext n
  simp only [sub_mul, one_mul, map_sub, map_add, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  split_ifs <;> omega

theorem G_full (d : ℕ) (hd : 0 < d) :
    (1 - X) * (1 - X ^ d) ^ 2 * G d = (X ^ d + X ^ d : PowerSeries ℤ) := by
  have e : (1 - X) * (1 - X ^ d) ^ 2 * G d
      = (1 - X ^ 1) * ((1 - X ^ d) * ((1 - X ^ d) * G d)) := by ring
  rw [e, G_step1 d hd, G_step2 d hd, G_step3 d]

theorem A_diff :
    (1 - X ^ 2) * PowerSeries.mk (fun n => (a n : ℤ))
      + (1 - X ^ 2) * PowerSeries.mk (fun n => (a n : ℤ)) = G 3 - G 4 := by
  ext n
  simp only [G, sub_mul, one_mul, map_sub, map_add, coeff_X_pow_mul', coeff_mk]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Nat.add_sub_cancel]
    have := a_diff m
    linarith
  · have h3 : n / 3 = 0 := by omega
    have h4 : n / 4 = 0 := by omega
    simp [h3, h4, a_small n (by omega)]

theorem one_sub_X_ne_zero : (2 : PowerSeries ℤ) * (1 - X) ^ 2 ≠ 0 := by
  intro h
  have h2 := congrArg (PowerSeries.coeff 0) h
  have e : (2 : PowerSeries ℤ) * (1 - X) ^ 2 = 1 + 1 - (X ^ 1 + X ^ 1 + X ^ 1 + X ^ 1)
      + (X ^ 2 + X ^ 2) := by ring
  rw [e] at h2
  simp only [map_add, map_sub, coeff_X_pow, map_zero] at h2
  simp at h2

theorem gf :
    (1 - X) ^ 4 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) ^ 2
        * PowerSeries.mk (fun n => (a n : ℤ)) =
      (X ^ 3 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : PowerSeries ℤ) := by
  have h3 := G_full 3 (by norm_num)
  have h4 := G_full 4 (by norm_num)
  have hA := A_diff
  apply mul_left_cancel₀ one_sub_X_ne_zero
  linear_combination (1 - X) * (1 - X ^ 3) ^ 2 * (1 - X ^ 4) ^ 2 * hA
    + (1 - X ^ 4) ^ 2 * h3 - (1 - X ^ 3) ^ 2 * h4

theorem rec (n : ℕ) (hn : 15 < n) :
    (a n : ℤ) = -a (n - 1) + 2 * a (n - 3) + 4 * a (n - 4) + 2 * a (n - 5) - a (n - 6)
        - 5 * a (n - 7) - 5 * a (n - 8) - a (n - 9) + 2 * a (n - 10) + 4 * a (n - 11)
        + 2 * a (n - 12) - a (n - 14) - a (n - 15) := by
  have h := congrArg (PowerSeries.coeff n) gf
  have c2 : (C 2 : PowerSeries ℤ) = 2 := map_ofNat C 2
  have c4 : (C 4 : PowerSeries ℤ) = 4 := map_ofNat C 4
  have c5 : (C 5 : PowerSeries ℤ) = 5 := map_ofNat C 5
  have eD : ((1 - X) ^ 4 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) ^ 2 : PowerSeries ℤ)
      = 1 + X ^ 1 - C 2 * X ^ 3 - C 4 * X ^ 4 - C 2 * X ^ 5 + X ^ 6 + C 5 * X ^ 7 + C 5 * X ^ 8
        + X ^ 9 - C 2 * X ^ 10 - C 4 * X ^ 11 - C 2 * X ^ 12 + X ^ 14 + X ^ 15 := by
    rw [c2, c4, c5]
    ring
  have eN : (X ^ 3 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : PowerSeries ℤ)
      = X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 := by ring
  rw [eD, eN] at h
  simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul,
    coeff_X_pow_mul', coeff_mk, coeff_X_pow,
    if_pos (show 1 ≤ n by omega), if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega),
    if_pos (show 5 ≤ n by omega), if_pos (show 6 ≤ n by omega), if_pos (show 7 ≤ n by omega),
    if_pos (show 8 ≤ n by omega), if_pos (show 9 ≤ n by omega), if_pos (show 10 ≤ n by omega),
    if_pos (show 11 ≤ n by omega), if_pos (show 12 ≤ n by omega), if_pos (show 14 ≤ n by omega),
    if_pos (show 15 ≤ n by omega),
    if_neg (show ¬ n = 3 by omega), if_neg (show ¬ n = 4 by omega),
    if_neg (show ¬ n = 5 by omega), if_neg (show ¬ n = 6 by omega),
    if_neg (show ¬ n = 7 by omega), if_neg (show ¬ n = 8 by omega),
    if_neg (show ¬ n = 9 by omega)] at h
  linarith

end OMA.A307686Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a307686.main :=
  ⟨OMA.A307686Proof.gf, OMA.A307686Proof.rec⟩
