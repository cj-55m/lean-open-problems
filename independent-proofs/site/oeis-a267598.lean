import OMAStatements.S_oeis_a267598
import Mathlib

namespace OMA.A267598Proof

open OMA.S_oeis_a267598

theorem rule_eq (l c r : Bool) : ruleOut 177 l c r = ((!c && !r) || (l && r)) := by
  cases l <;> cases c <;> cases r <;> decide

theorem cell_eq (t : ℕ) : ∀ i : ℤ, cell 177 (t + 1) i =
    decide (i < -((t : ℤ) + 1) ∨ (t : ℤ) + 1 ≤ i ∨ (i ≤ (t : ℤ) - 2 ∧ (i + t + 1) % 2 = 1)) := by
  induction t with
  | zero =>
    intro i
    simp only [cell, rule_eq]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    push_cast
    omega
  | succ t ih =>
    intro i
    rw [cell]
    simp only [ih, rule_eq]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    push_cast
    omega

theorem pow_eq (m : ℕ) : (1 - (-1 : ℤ) ^ m) / 2 = if m % 2 = 1 then 1 else 0 := by
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow, if_neg (by have := Nat.even_iff.1 h; omega)]; norm_num
  · rw [h.neg_one_pow, if_pos (Nat.odd_iff.1 h)]; norm_num

end OMA.A267598Proof

open OMA.S_oeis_a267598 OMA.A267598Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a267598.main := by
  intro n
  rw [pow_eq]
  have hr1 := Nat.sqrt_le n
  have hr2 := Nat.lt_succ_sqrt n
  simp only [a]
  generalize Nat.sqrt n = r at hr1 hr2 ⊢
  rcases r with _ | s
  · have h0 : n = 0 := by simpa using hr2
    subst h0
    have h2 : Nat.sqrt 2 = 1 := (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm
    simp [cell, h2]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr1
    have hk : k ≤ 2 * s + 2 := by
      simp only [Nat.succ_eq_add_one] at hr2
      nlinarith
    have he := Nat.even_mul_succ_self (s + 1)
    have he2 : (s + 1) * (s + 1) + (s + 1) = (s + 1) * (s + 1 + 1) := by ring
    rw [← he2, Nat.even_iff] at he
    rw [cell_eq, Nat.add_sub_cancel_left]
    by_cases hk2 : k ≤ 2 * s
    · have hs : Nat.sqrt ((s + 1) * (s + 1) + k + 2) = s + 1 :=
        (Nat.eq_sqrt.2 ⟨by nlinarith, by nlinarith⟩).symm
      rw [hs]
      generalize (s + 1) * (s + 1) = q at he ⊢
      simp only [decide_eq_true_eq]
      push_cast
      split_ifs <;> omega
    · have hs : Nat.sqrt ((s + 1) * (s + 1) + k + 2) = s + 2 :=
        (Nat.eq_sqrt.2 ⟨by nlinarith, by nlinarith⟩).symm
      rw [hs]
      generalize (s + 1) * (s + 1) = q at he ⊢
      simp only [decide_eq_true_eq]
      push_cast
      split_ifs <;> omega
