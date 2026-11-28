import OMAStatements.S_oeis_a112992
import Mathlib

/-!
OEIS A112992 conjecture: with c(k) = ceil(2^(2^k mod k) / 3), odd values of c(k) are Jacobsthal
numbers and even values are one plus a Jacobsthal number.

Proof idea. Nothing about the exponent r = 2^k mod k is used beyond its parity; the statement
holds for ceil(2^r / 3) with any natural r. The Jacobsthal numbers satisfy the closed forms
  3 * J(2m) + 1 = 4^m   and   3 * J(2m+1) = 2 * 4^m + 1
(simultaneous induction on m). Hence
  r = 2m    :  2^r / 3 = J(2m) + 1/3,    so c = J(2m) + 1,
  r = 2m+1  :  2^r / 3 = J(2m+1) - 1/3,  so c = J(2m+1).
Moreover J(n) is odd for every n >= 1. So for odd r the value c = J(r) is odd and is a
Jacobsthal number (the even clause is vacuous). For even r = 2m > 0 the value c = J(r) + 1 is
even and is one plus a Jacobsthal number (the odd clause is vacuous). For r = 0 (for instance
k = 1) we get c = 1 = J(1) = J(0) + 1, which is odd and a Jacobsthal number.
-/

namespace OMA.Work
open OMA.S_oeis_a112992

/-- Closed form, both parities at once (induction on m); feeds c_even and c_odd. -/
lemma J_formula (m : ℕ) : 3 * J (2 * m) + 1 = 4 ^ m ∧ 3 * J (2 * m + 1) = 2 * 4 ^ m + 1 := by
  induction m with
  | zero => simp [J]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : J (2 * (m + 1)) = J (2 * m + 1) + 2 * J (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, J]
    have e2 : J (2 * (m + 1) + 1) = J (2 * (m + 1)) + 2 * J (2 * m + 1) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, J, show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    constructor
    · rw [e1, pow_succ]; omega
    · rw [e2, e1, pow_succ]; omega

/-- J (n+1) is odd (induction via J (n+2) = J (n+1) + 2 * J n); feeds the parity case split. -/
lemma J_odd (n : ℕ) : Odd (J (n + 1)) := by
  induction n with
  | zero => simp [J]
  | succ n ih =>
    rw [J]
    exact ih.add_even (even_two_mul _)

/-- Even exponent r = 2m: 2^r/3 = J(2m) + 1/3, so the ceiling is J(2m) + 1. -/
lemma c_even (k m : ℕ) (h : 2 ^ k % k = 2 * m) : c k = (J (2 * m) : ℤ) + 1 := by
  unfold c
  rw [h, Int.ceil_eq_iff, pow_mul]
  have h1 := (J_formula m).1
  have h1' : (3 : ℚ) * (J (2 * m) : ℚ) + 1 = 4 ^ m := by exact_mod_cast h1
  push_cast
  constructor <;> norm_num <;> linarith

/-- Odd exponent r = 2m+1: 2^r/3 = J(2m+1) - 1/3, so the ceiling is J(2m+1). -/
lemma c_odd (k m : ℕ) (h : 2 ^ k % k = 2 * m + 1) : c k = (J (2 * m + 1) : ℤ) := by
  unfold c
  rw [h, Int.ceil_eq_iff, pow_succ, pow_mul]
  have h1 := (J_formula m).2
  have h1' : (3 : ℚ) * (J (2 * m + 1) : ℚ) = 2 * 4 ^ m + 1 := by exact_mod_cast h1
  push_cast
  constructor <;> norm_num <;> linarith

/-- Both clauses when the exponent is even (uses c_even, J_odd; m = 0 gives c = 1 = J 1). -/
lemma main_even_case (k m : ℕ) (h : 2 ^ k % k = 2 * m) :
    (Odd (c k) → ∃ j : ℕ, c k = (J j : ℤ)) ∧ (Even (c k) → ∃ j : ℕ, c k = (J j : ℤ) + 1) := by
  have hc := c_even k m h
  refine ⟨fun ho => ?_, fun _ => ⟨2 * m, hc⟩⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, by rw [hc]; simp [J]⟩
  · exfalso
    have : Odd (J (2 * m)) := by
      have := J_odd (2 * m - 1)
      rwa [show 2 * m - 1 + 1 = 2 * m by omega] at this
    rw [hc] at ho
    have : Odd ((J (2 * m) : ℤ)) := by exact_mod_cast this
    exact (Int.not_odd_iff_even.mpr (this.add_odd odd_one)) ho

/-- Both clauses when the exponent is odd (uses c_odd, J_odd; even clause vacuous). -/
lemma main_odd_case (k m : ℕ) (h : 2 ^ k % k = 2 * m + 1) :
    (Odd (c k) → ∃ j : ℕ, c k = (J j : ℤ)) ∧ (Even (c k) → ∃ j : ℕ, c k = (J j : ℤ) + 1) := by
  have hc := c_odd k m h
  refine ⟨fun _ => ⟨2 * m + 1, hc⟩, fun he => ?_⟩
  exfalso
  have : Odd ((J (2 * m + 1) : ℤ)) := by exact_mod_cast J_odd (2 * m)
  rw [hc] at he
  exact (Int.not_even_iff_odd.mpr this) he

end OMA.Work

open OMA.S_oeis_a112992 OMA.Work in
theorem OMA.solution : type_of% @OMA.S_oeis_a112992.main := by
  intro k _
  rcases Nat.even_or_odd' (2 ^ k % k) with ⟨m, h | h⟩
  · exact main_even_case k m h
  · exact main_odd_case k m h
