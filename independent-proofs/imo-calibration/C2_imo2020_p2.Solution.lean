import Mathlib
namespace FrontierAttempt

theorem poly_ineq (a b c d : ℝ) (hd0 : 0 < d) (hdc : d ≤ c) (hcb : c ≤ b) (hba : b ≤ a) :
    (a + 2 * b + 3 * c + 4 * d) * (a * a + b * b + c * c + d * d) < (a + b + c + d) ^ 3 := by
  have hc0 : 0 < c := lt_of_lt_of_le hd0 hdc
  have hb0 : 0 < b := lt_of_lt_of_le hc0 hcb
  have ha0 : 0 < a := lt_of_lt_of_le hb0 hba
  have e1 : 0 ≤ a ^ 2 * (b - d) := mul_nonneg (by positivity) (by linarith)
  have e2 : 0 ≤ b ^ 2 * ((a - b) + (a - d)) := mul_nonneg (by positivity) (by linarith)
  have e3 : 0 ≤ c ^ 2 * (2 * (a - c)) := mul_nonneg (by positivity) (by linarith)
  have e4 : 0 ≤ c ^ 2 * (b - d) := mul_nonneg (by positivity) (by linarith)
  have e5 : 0 ≤ d ^ 2 * (2 * (a - d) + (b - d)) := mul_nonneg (by positivity) (by linarith)
  have e6 : 0 < a * b * c := by positivity
  have e7 : 0 < a * b * d := by positivity
  have e8 : 0 < a * c * d := by positivity
  have e9 : 0 < b * c * d := by positivity
  nlinarith [e1, e2, e3, e4, e5, e6, e7, e8, e9]

theorem solution (a b c d : ℝ) (hd0 : 0 < d) (hdc : d ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (h1 : a + b + c + d = 1) : (a + 2 * b + 3 * c + 4 * d) * a ^ a * b ^ b * c ^ c * d ^ d < 1 := by
  have hc0 : 0 < c := lt_of_lt_of_le hd0 hdc
  have hb0 : 0 < b := lt_of_lt_of_le hc0 hcb
  have ha0 : 0 < a := lt_of_lt_of_le hb0 hba
  have hgm : a ^ a * b ^ b * c ^ c * d ^ d ≤ a * a + b * b + c * c + d * d :=
    Real.geom_mean_le_arith_mean4_weighted ha0.le hb0.le hc0.le hd0.le
      ha0.le hb0.le hc0.le hd0.le h1
  have hp := poly_ineq a b c d hd0 hdc hcb hba
  rw [h1, one_pow] at hp
  have hS : 0 < a + 2 * b + 3 * c + 4 * d := by linarith
  calc (a + 2 * b + 3 * c + 4 * d) * a ^ a * b ^ b * c ^ c * d ^ d
      = (a + 2 * b + 3 * c + 4 * d) * (a ^ a * b ^ b * c ^ c * d ^ d) := by ring
    _ ≤ (a + 2 * b + 3 * c + 4 * d) * (a * a + b * b + c * c + d * d) :=
        mul_le_mul_of_nonneg_left hgm hS.le
    _ < 1 := hp

end FrontierAttempt
