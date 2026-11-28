import OMAStatements.S_mse_437110
import Mathlib

namespace OMA.H437110

def P (n : ℕ) : Prop := ∀ d ∈ Nat.digits 10 n, d = 0 ∨ d = 1

theorem step (m : ℕ) (h : P m) : m % 10 ≤ 1 ∧ P (m / 10) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨by norm_num, h⟩
  · have hd : Nat.digits 10 m = (m % 10) :: Nat.digits 10 (m / 10) :=
      Nat.digits_def' (by norm_num) hm
    unfold P at h ⊢
    rw [hd] at h
    refine ⟨?_, fun d hd' => h d (List.mem_cons_of_mem _ hd')⟩
    have := h (m % 10) (List.mem_cons_self ..)
    omega

/-- Necessary condition: an odd square with all digits in {0,1} ends in 001. -/
theorem ends_001 (x : ℕ) (hx : Odd x) (h : P (x ^ 2)) : x ^ 2 % 1000 = 1 := by
  obtain ⟨h0, h1⟩ := step _ h
  obtain ⟨h1', h2⟩ := step _ h1
  obtain ⟨h2', _⟩ := step _ h2
  have h8 : x ^ 2 % 8 = 1 := by
    have hx2 : x % 2 = 1 := Nat.odd_iff.mp hx
    have hlt : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have hodd : x % 8 % 2 = 1 := by omega
    rw [Nat.pow_mod]
    interval_cases (x % 8) <;> simp_all
  omega

/-- Hence x is congruent to 1, 249, 251 or 499 modulo 500. -/
theorem x_mod_500 (x : ℕ) (hx : Odd x) (h : P (x ^ 2)) :
    x % 500 = 1 ∨ x % 500 = 249 ∨ x % 500 = 251 ∨ x % 500 = 499 := by
  have h1 := ends_001 x hx h
  have h500 : (x % 500) ^ 2 % 500 = 1 := by
    rw [← Nat.pow_mod]; omega
  have hlt : x % 500 < 500 := Nat.mod_lt _ (by norm_num)
  have key : ∀ r < 500, r ^ 2 % 500 = 1 → r = 1 ∨ r = 249 ∨ r = 251 ∨ r = 499 := by
    decide +kernel
  exact key _ hlt h500

end OMA.H437110
