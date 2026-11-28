import OMAStatements.S_oeis_a189912
import Mathlib

namespace OMA.A189912P

open OMA.S_oeis_a189912

theorem choose_odd_half (j : ℕ) : Nat.choose (2 * j + 1) j = (2 * j + 1) * catalan j := by
  have h1 := Nat.choose_mul_succ_eq (2 * j) j
  have h3 : Nat.choose (2 * j) j = (j + 1) * catalan j := by
    rw [← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom]
  rw [h3, show 2 * j + 1 - j = j + 1 by omega] at h1
  have hpos : 0 < j + 1 := Nat.succ_pos j
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← h1]
  ring

theorem extCatalan_even (m : ℕ) : extCatalan (2 * m) = catalan m := by
  unfold extCatalan centralBinomFloor
  have e1 : (2 * m + 1) / 2 = m := by omega
  have e2 : 2 * m / 2 = m := by omega
  rw [e1, e2, choose_odd_half]
  have h3 : Nat.choose (2 * m) m = (m + 1) * catalan m := by
    rw [← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom]
  rw [h3, Nat.gcd_mul_right]
  have : Nat.gcd (2 * m + 1) (m + 1) = 1 := by
    have h : 2 * m + 1 = m + (m + 1) := by ring
    rw [h, Nat.gcd_add_self_left]
    simp
  rw [this, one_mul]

theorem extCatalan_odd (m : ℕ) : extCatalan (2 * m + 1) = Nat.choose (2 * m + 1) m := by
  unfold extCatalan centralBinomFloor
  have e1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have e2 : (2 * m + 1) / 2 = m := by omega
  rw [e1, e2, Nat.choose_succ_succ', Nat.choose_symm_half]
  rw [← two_mul, Nat.gcd_mul_left_left]

theorem sum_even_odd (f : ℕ → ℕ) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), f k = ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

theorem sum_extend (f : ℕ → ℕ) (a b : ℕ) (hab : a ≤ b) (hf : ∀ k, a ≤ k → f k = 0) :
    ∑ k ∈ Finset.range a, f k = ∑ k ∈ Finset.range b, f k := by
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    simp only [Finset.mem_range, not_lt] at hx
    exact hf x hx

theorem term_eq (n j : ℕ) :
    Nat.choose n (2 * j) * extCatalan (2 * j) + Nat.choose n (2 * j + 1) * extCatalan (2 * j + 1)
      = (n + 1 - 2 * j) * motzkinCoeff n j := by
  unfold motzkinCoeff
  rw [extCatalan_even, extCatalan_odd, choose_odd_half]
  have h := Nat.choose_succ_right_eq n (2 * j)
  rcases Nat.lt_or_ge n (2 * j) with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · have e : n + 1 - 2 * j = 1 + (n - 2 * j) := by omega
    rw [e]
    calc Nat.choose n (2 * j) * catalan j + Nat.choose n (2 * j + 1) * ((2 * j + 1) * catalan j)
        = Nat.choose n (2 * j) * catalan j
          + Nat.choose n (2 * j + 1) * (2 * j + 1) * catalan j := by ring
      _ = Nat.choose n (2 * j) * catalan j + Nat.choose n (2 * j) * (n - 2 * j) * catalan j := by
          rw [h]
      _ = (1 + (n - 2 * j)) * (Nat.choose n (2 * j) * catalan j) := by ring

theorem main_proof : ∀ n : ℕ,
    a n = ∑ k ∈ Finset.range (n / 2 + 1), (n + 1 - 2 * k) * motzkinCoeff n k := by
  intro n
  unfold a
  rw [sum_extend (fun k => Nat.choose n k * extCatalan k) (n + 1) (2 * (n + 1)) (by omega)
      (fun k hk => by simp [Nat.choose_eq_zero_of_lt (show n < k by omega)])]
  rw [sum_even_odd]
  simp only [term_eq]
  symm
  apply sum_extend _ _ _ (by omega)
  intro k hk
  unfold motzkinCoeff
  rw [Nat.choose_eq_zero_of_lt (show n < 2 * k by omega)]
  simp

end OMA.A189912P

theorem OMA.solution : type_of% @OMA.S_oeis_a189912.main := OMA.A189912P.main_proof
