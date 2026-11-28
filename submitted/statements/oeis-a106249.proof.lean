import OMAStatements.S_oeis_a106249
import Mathlib

namespace OMA.A106249P

open PowerSeries OMA.S_oeis_a106249

def g (k : ℕ) : ℤ := jacobiSym ((2 : ℤ) ^ k) (2 * k + 1)

theorem g_eq (k : ℕ) : g k = (ZMod.χ₈ ((2 * k + 1 : ℕ) : ZMod 8)) ^ k := by
  unfold g
  rw [jacobiSym.pow_left, jacobiSym.at_two (by exact odd_two_mul_add_one k)]

theorem g_add_four (k : ℕ) : g (k + 4) = g k := by
  rw [g_eq, g_eq]
  have h : ((2 * (k + 4) + 1 : ℕ) : ZMod 8) = ((2 * k + 1 : ℕ) : ZMod 8) := by
    push_cast; ring_nf; rw [show (9 : ZMod 8) = 1 from rfl]
  rw [h, pow_add]
  have h1 := ZMod.χ₈_nat_eq_if_mod_eight (2 * k + 1)
  have h2 : (2 * k + 1) % 2 = 1 := by omega
  rw [if_neg (by omega)] at h1
  split_ifs at h1 <;> rw [h1] <;> norm_num

theorem g0 : g 0 = 1 := by unfold g; norm_num
theorem g1 : g 1 = -1 := by unfold g; norm_num
theorem g2 : g 2 = 1 := by unfold g; norm_num
theorem g3 : g 3 = 1 := by unfold g; norm_num

theorem den_eq : den = (1 - X) * (1 - X ^ 4) := by unfold den; ring

theorem step1 : mk (fun n => ∑ k ∈ Finset.range (n + 1), g k) * (1 - X) = mk g := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mk, coeff_mk]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_mul_X, coeff_mk, Finset.sum_range_succ]; ring

theorem step2 : mk g * (1 - X ^ 4) = num := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mk, coeff_mul_X_pow', num]
  rcases n with _ | _ | _ | _ | n
  · simp [g0]
  · simp [g1, coeff_X, coeff_X_pow]
  · simp [g2, coeff_X, coeff_X_pow]
  · simp [g3, coeff_X, coeff_X_pow]
  · rw [if_pos (by omega), show n + 1 + 1 + 1 + 1 = n + 4 by omega, Nat.add_sub_cancel, g_add_four]
    simp [coeff_X, coeff_X_pow]

theorem main_proof : ∀ n : ℕ,
    a n = ∑ k ∈ Finset.range (n + 1), jacobiSym ((2 : ℤ) ^ k) (2 * k + 1) := by
  intro n
  set F : PowerSeries ℤ := mk (fun n => ∑ k ∈ Finset.range (n + 1), g k) with hF
  have hFd : F * den = num := by rw [den_eq, ← mul_assoc, step1, step2]
  have hinv : den * invOfUnit den 1 = 1 :=
    mul_invOfUnit den 1 (by simp [den])
  have : gf = F := by
    rw [gf, ← hFd, mul_assoc, hinv, mul_one]
  rw [a, this, hF, coeff_mk]
  rfl

end OMA.A106249P

theorem OMA.solution : type_of% @OMA.S_oeis_a106249.main := OMA.A106249P.main_proof
