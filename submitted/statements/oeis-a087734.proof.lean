import OMAStatements.S_oeis_a087734
import Mathlib

namespace OMA.A087734Proof

open OMA.S_oeis_a087734

theorem size_two_mul_add (m r : ℕ) (hm : 1 ≤ m) (hr : r < 2) :
    Nat.size (2 * m + r) = Nat.size m + 1 := by
  have h1 := Nat.lt_size_self m
  have hs : 0 < Nat.size m := Nat.lt_size.2 (by simpa using hm)
  have h2 : 2 ^ (Nat.size m - 1) ≤ m := Nat.lt_size.1 (by omega)
  apply le_antisymm
  · apply Nat.size_le.2
    rw [pow_succ]
    omega
  · apply Nat.succ_le_of_lt
    apply Nat.lt_size.2
    have h3 : 2 ^ Nat.size m = 2 * 2 ^ (Nat.size m - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega

theorem f_two_mul_add (m r : ℕ) (hm : 1 ≤ m) (hr : r < 2) :
    f (2 * m + r) = 2 * f m + (1 - r) := by
  unfold f
  rw [size_two_mul_add m r hm hr, pow_succ]
  have h1 := Nat.lt_size_self m
  omega

theorem f_eq_zero_iff (m : ℕ) : f m = 0 ↔ m + 1 = 2 ^ Nat.size m := by
  unfold f
  have h1 := Nat.lt_size_self m
  omega

theorem f_zero : f 0 = 0 := by simp [f]

theorem f_one : f 1 = 0 := by simp [f]

theorem fr_of (n : ℕ) (h : ∃ k, n + 1 = 2 ^ k) : fr n = 1 := by
  obtain ⟨k, hk⟩ := h
  unfold fr
  rw [if_pos]
  refine ⟨k, ?_, hk⟩
  have := Nat.lt_two_pow_self (n := k)
  omega

theorem fr_of_not (n : ℕ) (h : ¬ ∃ k, n + 1 = 2 ^ k) : fr n = 0 := by
  unfold fr
  rw [if_neg]
  rintro ⟨k, -, hk⟩
  exact h ⟨k, hk⟩

theorem not_odd_pow (m : ℕ) (hm : 1 ≤ m) : ¬ ∃ k, 2 * m + 1 = 2 ^ k := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => simp at hk; omega
  | succ j => rw [pow_succ] at hk; omega

theorem size_of_succ_pow (m j : ℕ) (h : m + 1 = 2 ^ j) : Nat.size m = j := by
  apply le_antisymm
  · apply Nat.size_le.2
    omega
  · rcases Nat.eq_zero_or_pos j with hj | hj
    · omega
    · have h3 : 2 ^ j = 2 * 2 ^ (j - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have h4 : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
      have h5 : j - 1 < Nat.size m := Nat.lt_size.2 (by omega)
      omega

theorem a_step (m r : ℕ) (hm : 1 ≤ m) (hr : r < 2) :
    (a (2 * m + r) : ℤ) = 2 * (a m : ℤ) + (r : ℤ) - (fr (2 * m + r) : ℤ) := by
  unfold a
  rw [f_two_mul_add m r hm hr]
  rcases Nat.eq_zero_or_pos (f m) with h0 | hpos
  · have hs := (f_eq_zero_iff m).1 h0
    rw [h0]
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · rw [fr_of_not (2 * m + 0) (by simpa using not_odd_pow m hm)]
      simp [f_zero, f_one]
    · rw [fr_of _ ⟨Nat.size m + 1, by rw [pow_succ]; omega⟩]
      simp [f_zero]
  · rw [f_two_mul_add (f m) (1 - r) hpos (by omega)]
    have hfr : fr (2 * m + r) = 0 := by
      apply fr_of_not
      rintro ⟨k, hk⟩
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · exact not_odd_pow m hm ⟨k, hk⟩
      · cases k with
        | zero => simp at hk
        | succ j =>
          rw [pow_succ] at hk
          have hm1 : m + 1 = 2 ^ j := by omega
          have := size_of_succ_pow m j hm1
          have := (f_eq_zero_iff m).2 (by rw [this]; exact hm1)
          omega
    rw [hfr]
    push_cast
    omega

end OMA.A087734Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a087734.main := by
  refine ⟨by simp [OMA.S_oeis_a087734.a, OMA.A087734Proof.f_zero],
    by simp [OMA.S_oeis_a087734.a, OMA.A087734Proof.f_zero, OMA.A087734Proof.f_one], ?_⟩
  intro n hn
  have h := OMA.A087734Proof.a_step (n / 2) (n % 2) (by omega) (Nat.mod_lt _ (by omega))
  rw [Nat.div_add_mod] at h
  exact h
