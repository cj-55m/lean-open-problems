import OMAStatements.S_oeis_a231978
import Mathlib

/-!
# OEIS A231978 (conjecture: A231558 contains a square of a composite)

Witness: `m = 10150441 = 7 * 1450063` (composite), `n = m ^ 2 = 103031452494481 = 7 ^ 2 * 1450063 ^ 2`.
Since 7 and 1450063 are prime, the divisors of `n` are exactly the nine numbers `7 ^ i * 1450063 ^ j`
with `i, j ≤ 2`. The number `n` is odd, composite and odious, and for each of the nine divisors `d`
the numbers `n + d`, `n * d` and `n / d` are odious; this is checked by evaluating binary digit sums.
-/

namespace OMA.Work
open OMA.S_oeis_a231978

/-- Fuel-free reformulation hook: odious is decidable by evaluating digits. -/
theorem odious_iff (n : ℕ) : odious n ↔ (Nat.digits 2 n).sum % 2 = 1 := Iff.rfl

theorem prime_seven : Nat.Prime 7 := by norm_num

theorem prime_p : Nat.Prime 1450063 := by norm_num

theorem n_eq : (10150441 : ℕ) ^ 2 = 103031452494481 := by norm_num

theorem n_factor : (103031452494481 : ℕ) = 7 ^ 2 * 1450063 ^ 2 := by norm_num

theorem dvd_seven_sq (a : ℕ) (h : a ∣ 7 ^ 2) : a = 1 ∨ a = 7 ∨ a = 49 := by
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow prime_seven).1 h
  interval_cases i <;> simp

theorem dvd_p_sq (b : ℕ) (h : b ∣ 1450063 ^ 2) :
    b = 1 ∨ b = 1450063 ∨ b = 2102682703969 := by
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow prime_p).1 h
  interval_cases i <;> simp

theorem dvd_cases (d : ℕ) (h : d ∣ 103031452494481) :
    d = 1 ∨ d = 7 ∨ d = 49 ∨ d = 1450063 ∨ d = 10150441 ∨ d = 71053087 ∨
    d = 2102682703969 ∨ d = 14718778927783 ∨ d = 103031452494481 := by
  rw [n_factor] at h
  obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.dvd_mul).1 h
  rcases dvd_seven_sq a ha with rfl | rfl | rfl <;>
  rcases dvd_p_sq b hb with rfl | rfl | rfl <;> norm_num

theorem odious_n : odious 103031452494481 := by
  unfold odious; norm_num

theorem odious_add :
    odious (103031452494481 + 1) ∧ odious (103031452494481 + 7) ∧
    odious (103031452494481 + 49) ∧ odious (103031452494481 + 1450063) ∧
    odious (103031452494481 + 10150441) ∧ odious (103031452494481 + 71053087) ∧
    odious (103031452494481 + 2102682703969) ∧ odious (103031452494481 + 14718778927783) ∧
    odious (103031452494481 + 103031452494481) := by
  unfold odious; norm_num

theorem odious_mul :
    odious (103031452494481 * 1) ∧ odious (103031452494481 * 7) ∧
    odious (103031452494481 * 49) ∧ odious (103031452494481 * 1450063) ∧
    odious (103031452494481 * 10150441) ∧ odious (103031452494481 * 71053087) ∧
    odious (103031452494481 * 2102682703969) ∧ odious (103031452494481 * 14718778927783) ∧
    odious (103031452494481 * 103031452494481) := by
  unfold odious; norm_num

theorem odious_div :
    odious (103031452494481 / 1) ∧ odious (103031452494481 / 7) ∧
    odious (103031452494481 / 49) ∧ odious (103031452494481 / 1450063) ∧
    odious (103031452494481 / 10150441) ∧ odious (103031452494481 / 71053087) ∧
    odious (103031452494481 / 2102682703969) ∧ odious (103031452494481 / 14718778927783) ∧
    odious (103031452494481 / 103031452494481) := by
  unfold odious; norm_num

theorem composite_m : composite 10150441 := by
  refine ⟨by norm_num, ?_⟩
  have : (10150441 : ℕ) = 7 * 1450063 := by norm_num
  rw [this]
  exact Nat.not_prime_mul (by norm_num) (by norm_num)

theorem composite_n : composite 103031452494481 := by
  refine ⟨by norm_num, ?_⟩
  have : (103031452494481 : ℕ) = 10150441 * 10150441 := by norm_num
  rw [this]
  exact Nat.not_prime_mul (by norm_num) (by norm_num)

theorem divisor_conditions (d : ℕ) (h : d ∣ 103031452494481) :
    odious (103031452494481 + d) ∧ odious (103031452494481 * d) ∧
    odious (103031452494481 / d) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := odious_add
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := odious_mul
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := odious_div
  rcases dvd_cases d h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨a1, m1, q1⟩
  · exact ⟨a2, m2, q2⟩
  · exact ⟨a3, m3, q3⟩
  · exact ⟨a4, m4, q4⟩
  · exact ⟨a5, m5, q5⟩
  · exact ⟨a6, m6, q6⟩
  · exact ⟨a7, m7, q7⟩
  · exact ⟨a8, m8, q8⟩
  · exact ⟨a9, m9, q9⟩

theorem inA_n : inA231558 103031452494481 :=
  ⟨by norm_num, composite_n, odious_n, fun d _ h => divisor_conditions d h⟩

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_oeis_a231978.main := by
  refine ⟨10150441, OMA.Work.composite_m, ?_⟩
  rw [OMA.Work.n_eq]
  exact OMA.Work.inA_n
