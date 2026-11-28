import OMAStatements.S_oeis_a114698
import Mathlib

namespace OMA.A114698

open Finset

/-- Entries of the inverse of the min matrix (tridiagonal), on natural indices. -/
def t (n i j : ℕ) : ℚ :=
  (if i = j then (if j + 1 = n then (1 : ℚ) else 2) else 0) - (if i + 1 = j then (1 : ℚ) else 0)
    - (if i = j + 1 then (1 : ℚ) else 0)

theorem L (n k : ℕ) (hk : k < n) (g : ℕ → ℚ) :
    ∑ j ∈ range n, g j * t n j k
      = (if k + 1 = n then (1 : ℚ) else 2) * g k - (if 0 < k then g (k - 1) else 0)
        - (if k + 1 < n then g (k + 1) else 0) := by
  have h3 : ∑ j ∈ range n, (if j + 1 = k then g j else 0) = if 0 < k then g (k - 1) else 0 := by
    rcases k with _ | k
    · simp
    · have hk' : k < n := by omega
      simp [sum_ite_eq', hk']
  unfold t
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [h3, sum_ite_eq', sum_ite_eq']
  simp only [mem_range, hk, if_true]
  split_ifs <;> ring

def Tm (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => t n i.val j.val

theorem m_eq (i j : ℕ) :
    ((min (i + 1) (j + 1) : ℕ) : ℚ) = if i ≤ j then (i : ℚ) + 1 else (j : ℚ) + 1 := by
  split_ifs with h
  · rw [min_eq_left (by omega)]; push_cast; ring
  · rw [min_eq_right (by omega)]; push_cast; ring

theorem MT (n : ℕ) : OMA.S_oeis_a114698.M n * Tm n = 1 := by
  ext i k
  rw [Matrix.mul_apply]
  simp only [OMA.S_oeis_a114698.M, Tm, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((min (i.val + 1) (j + 1) : ℕ) : ℚ) * t n j k.val) n]
  rw [L n k.val k.isLt, Matrix.one_apply]
  simp only [m_eq, Fin.ext_iff]
  obtain ⟨i, hi⟩ := i
  obtain ⟨k, hk⟩ := k
  simp only
  rcases k with _ | k
  · simp only [Nat.lt_irrefl, if_false, Nat.zero_add]
    split_ifs <;>
      first
        | omega
        | (push_cast; linarith)
        | (have h : (i : ℚ) = 0 := by exact_mod_cast (by omega : i = 0)
           push_cast at h ⊢; linarith)
        | (have h : (i : ℚ) = 1 := by exact_mod_cast (by omega : i = 1)
           push_cast at h ⊢; linarith)
  · simp only [Nat.add_sub_cancel, Nat.succ_pos, if_true]
    split_ifs <;>
      first
        | omega
        | (push_cast; linarith)
        | (have h : (i : ℚ) = k + 1 := by exact_mod_cast (by omega : i = k + 1)
           push_cast at h ⊢; linarith)
        | (have h : (i : ℚ) = k + 2 := by exact_mod_cast (by omega : i = k + 2)
           push_cast at h ⊢; linarith)

/-- Entries of the square of the inverse. -/
def s (n i j : ℕ) : ℚ :=
  (if j + 1 = n then (1 : ℚ) else 2) * t n i j - (if 0 < j then t n i (j - 1) else 0)
    - (if j + 1 < n then t n i (j + 1) else 0)

theorem T3_diag (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    (Tm n ^ 3) i i = 20 - (if i.val = 0 then (6 : ℚ) else 0) - (if i.val + 2 = n then (1 : ℚ) else 0)
      - (if i.val + 1 = n then (15 : ℚ) else 0) := by
  have h2 : ∀ j : Fin n, (Tm n * Tm n) i j = s n i.val j.val := by
    intro j
    rw [Matrix.mul_apply]
    simp only [Tm, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k => t n i.val k * t n k j.val) n, L n j.val j.isLt]
    rfl
  rw [pow_succ, pow_two, Matrix.mul_apply]
  simp only [h2]
  simp only [Tm, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => s n i.val k * t n k i.val) n, L n i.val i.isLt]
  obtain ⟨i, hi⟩ := i
  simp only [s, t]
  rcases i with _ | i
  · simp
    split_ifs <;> first | omega | norm_num
  · simp
    split_ifs <;> first | omega | norm_num

theorem trace_T3 (n : ℕ) (hn : 2 ≤ n) : Matrix.trace (Tm n ^ 3) = 20 * (n : ℚ) - 22 := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, T3_diag n hn]
  rw [Fin.sum_univ_eq_sum_range (fun i => (20 : ℚ) - (if i = 0 then (6 : ℚ) else 0)
    - (if i + 2 = n then (1 : ℚ) else 0) - (if i + 1 = n then (15 : ℚ) else 0)) n]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [sum_sub_distrib, sum_const, card_range, Nat.add_right_cancel_iff, sum_ite_eq',
    mem_range]
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem a_eq (n : ℕ) (hn : 2 ≤ n) : OMA.S_oeis_a114698.a n = 20 * (n : ℚ) - 22 := by
  unfold OMA.S_oeis_a114698.a
  rw [Matrix.inv_eq_right_inv (MT n), trace_T3 n hn]

theorem a_one : OMA.S_oeis_a114698.a 1 = 1 := by
  unfold OMA.S_oeis_a114698.a
  rw [Matrix.inv_eq_right_inv (MT 1)]
  simp [Matrix.trace, pow_succ, Matrix.mul_apply, Tm, t]

end OMA.A114698

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a114698.main := by
  have hexp : (PowerSeries.mk fun n : ℕ => OMA.S_oeis_a114698.a (n + 1)) * (1 - X) ^ 2
      = (PowerSeries.mk fun n : ℕ => OMA.S_oeis_a114698.a (n + 1))
        - ((PowerSeries.mk fun n : ℕ => OMA.S_oeis_a114698.a (n + 1)) * X
          + (PowerSeries.mk fun n : ℕ => OMA.S_oeis_a114698.a (n + 1)) * X)
        + (PowerSeries.mk fun n : ℕ => OMA.S_oeis_a114698.a (n + 1)) * X ^ 2 := by ring
  have h16 : (16 : PowerSeries ℚ) = C (16 : ℚ) := (map_ofNat _ 16).symm
  have h3 : (3 : PowerSeries ℚ) = C (3 : ℚ) := (map_ofNat _ 3).symm
  rw [hexp, h16, h3]
  have a1 := OMA.A114698.a_one
  ext n
  rcases n with _ | _ | _ | n
  · simp [coeff_mul_X_pow', coeff_one, coeff_X, coeff_X_pow, a1]
  · have a2 := OMA.A114698.a_eq 2 (by norm_num)
    simp [coeff_mul_X_pow', coeff_one, coeff_X, coeff_X_pow, a1, a2]
    norm_num
  · have a2 := OMA.A114698.a_eq 2 (by norm_num)
    have a3 := OMA.A114698.a_eq 3 (by norm_num)
    simp [coeff_mul_X_pow', coeff_one, coeff_X, coeff_X_pow, a1, a2, a3]
    norm_num
  · have a2 := OMA.A114698.a_eq (n + 2) (by omega)
    have a3 := OMA.A114698.a_eq (n + 3) (by omega)
    have a4 := OMA.A114698.a_eq (n + 4) (by omega)
    simp [coeff_mul_X_pow', coeff_one, coeff_X, coeff_X_pow, a2, a3, a4]
    ring
