import OMAStatements.S_oeis_a193654
import Mathlib

namespace OMA.A193654P

open PowerSeries Finset OMA.S_oeis_a193654

theorem r_succ_eq (k : ℕ) : r (k + 1) = ∑ j ∈ range (k + 1), r j := by
  rw [r, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < k + 1 := Finset.mem_range.mp hi
  rw [show k + 1 - 1 - i = k - i by omega, show k - (k - i) = i by omega]

theorem sumA (n : ℕ) : ∑ j ∈ range (n + 1), r j = 2 ^ n := by
  induction n with
  | zero => simp [r]
  | succ n ih => rw [Finset.sum_range_succ, r_succ_eq, ih]; ring

theorem r_succ (k : ℕ) : r (k + 1) = 2 ^ k := by rw [r_succ_eq, sumA]

theorem sumB (n : ℕ) : ∑ j ∈ range (n + 1), (j : ℤ) * r j = ((n : ℤ) - 1) * 2 ^ n + 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, r_succ]; push_cast; ring

/-- sum of `r j` over odd `j ≤ 2m`. -/
theorem sumC (m : ℕ) :
    3 * ∑ j ∈ range (2 * m + 1), (if j % 2 = 1 then r j else 0) = 4 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, mul_add, mul_add, ih, if_pos (by omega), if_neg (by omega), r_succ,
      show (2:ℤ) ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num]
    ring

theorem two_p (n j : ℕ) (hj : j ≤ n) :
    2 * p n (n - j) = ((n : ℤ) + 1) * (2 * n + 2 - j)
      - (if n % 2 = 0 ∧ j % 2 = 1 then 1 else 0) := by
  unfold p
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show j + d - j = d by omega]
  have key : ∀ x : ℕ, (2 : ℤ) * ((x / 2 : ℕ) : ℤ) = x - ((x % 2 : ℕ) : ℤ) := by
    intro x; have := Nat.div_add_mod x 2; omega
  rw [key]
  have hm : ((j + d + 1) * (j + d + d + 2)) % 2 = if (j + d) % 2 = 0 ∧ j % 2 = 1 then 1 else 0 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one j with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one d with h2 | h2 <;>
      · have e1 : (j + d + 1) % 2 = (j % 2 + d % 2 + 1) % 2 := by omega
        have e2 : (j + d + d + 2) % 2 = (j % 2) % 2 := by omega
        have e3 : (j + d) % 2 = (j % 2 + d % 2) % 2 := by omega
        rw [e1, e2, e3, h1, h2]; simp
  rw [hm]
  split_ifs <;> push_cast <;> ring

theorem two_a (n : ℕ) :
    2 * a n = ((n : ℤ) + 1) * (2 * n + 2) * 2 ^ n - ((n : ℤ) + 1) * (((n : ℤ) - 1) * 2 ^ n + 1)
      - ∑ j ∈ range (n + 1), (if n % 2 = 0 ∧ j % 2 = 1 then r j else 0) := by
  unfold a
  rw [← Finset.sum_range_reflect, Finset.mul_sum]
  have : ∀ j ∈ range (n + 1), 2 * (p n (n + 1 - 1 - j) * r (n - (n + 1 - 1 - j)))
      = ((n : ℤ) + 1) * (2 * n + 2) * r j - ((n : ℤ) + 1) * ((j : ℤ) * r j)
        - (if n % 2 = 0 ∧ j % 2 = 1 then r j else 0) := by
    intro j hj
    have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
    rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega, ← mul_assoc,
      two_p n j hj']
    split_ifs <;> ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sumA, sumB]

theorem six_a_even (m : ℕ) :
    6 * a (2 * m) = 3 * ((2 * (m : ℤ) + 1) * (4 * m + 2) * 4 ^ m
      - (2 * (m : ℤ) + 1) * ((2 * (m : ℤ) - 1) * 4 ^ m + 1)) - (4 ^ m - 1) := by
  have h := two_a (2 * m)
  have hc : ∑ j ∈ range (2 * m + 1), (if (2 * m) % 2 = 0 ∧ j % 2 = 1 then r j else 0)
      = ∑ j ∈ range (2 * m + 1), (if j % 2 = 1 then r j else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [hc] at h
  have h3 := sumC m
  have e : (2:ℤ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  rw [e] at h
  push_cast at h
  linarith

theorem two_a_odd (m : ℕ) :
    2 * a (2 * m + 1) = (2 * (m : ℤ) + 2) * (4 * m + 4) * (2 * 4 ^ m)
      - (2 * (m : ℤ) + 2) * ((2 * (m : ℤ)) * (2 * 4 ^ m) + 1) := by
  have h := two_a (2 * m + 1)
  have hc : ∑ j ∈ range (2 * m + 1 + 1), (if (2 * m + 1) % 2 = 0 ∧ j % 2 = 1 then r j else 0)
      = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]; omega
  rw [hc] at h
  have e : (2:ℤ) ^ (2 * m + 1) = 2 * 4 ^ m := by rw [pow_succ, pow_mul]; norm_num; ring
  rw [e] at h
  push_cast at h
  linarith

theorem den_eq (F : PowerSeries ℤ) :
    F * ((1 + X) * (2 * X + 1) * (X - 1) ^ 2 * (2 * X - 1) ^ 3)
      = (C (-1 : ℤ) : PowerSeries ℤ) * F + (C (5 : ℤ) : PowerSeries ℤ) * (F * X ^ 1) + (C (-3 : ℤ) : PowerSeries ℤ) * (F * X ^ 2) + (C (-21 : ℤ) : PowerSeries ℤ) * (F * X ^ 3)
        + (C (36 : ℤ) : PowerSeries ℤ) * (F * X ^ 4) + (C (-32 : ℤ) : PowerSeries ℤ) * (F * X ^ 6) + (C (16 : ℤ) : PowerSeries ℤ) * (F * X ^ 7) := by
  simp only [map_neg, map_ofNat, map_one]; ring

theorem num_eq : (-1 - 2 * X + 4 * X ^ 2 + 4 * X ^ 3 - 8 * X ^ 5 : PowerSeries ℤ)
      = (C (-1 : ℤ) : PowerSeries ℤ) * (X ^ 0 : PowerSeries ℤ) + (C (-2 : ℤ) : PowerSeries ℤ) * (X ^ 1 : PowerSeries ℤ)
        + (C (4 : ℤ) : PowerSeries ℤ) * (X ^ 2 : PowerSeries ℤ)
        + (C (4 : ℤ) : PowerSeries ℤ) * (X ^ 3 : PowerSeries ℤ) + (C (-8 : ℤ) : PowerSeries ℤ) * (X ^ 5 : PowerSeries ℤ) := by
  simp only [map_neg, map_ofNat, map_one]; ring

theorem rec_even (m : ℕ) :
    -a (2 * m + 7) + 5 * a (2 * m + 6) - 3 * a (2 * m + 5) - 21 * a (2 * m + 4)
      + 36 * a (2 * m + 3) - 32 * a (2 * m + 1) + 16 * a (2 * m) = 0 := by
  have h7 := two_a_odd (m + 3)
  have h6 := six_a_even (m + 3)
  have h5 := two_a_odd (m + 2)
  have h4 := six_a_even (m + 2)
  have h3 := two_a_odd (m + 1)
  have h1 := two_a_odd m
  have h0 := six_a_even m
  rw [show 2 * (m + 3) + 1 = 2 * m + 7 by ring] at h7
  rw [show 2 * (m + 3) = 2 * m + 6 by ring] at h6
  rw [show 2 * (m + 2) + 1 = 2 * m + 5 by ring] at h5
  rw [show 2 * (m + 2) = 2 * m + 4 by ring] at h4
  rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring] at h3
  push_cast at h7 h6 h5 h4 h3 h1 h0
  simp only [pow_succ] at h7 h6 h5 h4 h3
  linarith

theorem rec_odd (m : ℕ) :
    -a (2 * m + 8) + 5 * a (2 * m + 7) - 3 * a (2 * m + 6) - 21 * a (2 * m + 5)
      + 36 * a (2 * m + 4) - 32 * a (2 * m + 2) + 16 * a (2 * m + 1) = 0 := by
  have h7 := six_a_even (m + 4)
  have h6 := two_a_odd (m + 3)
  have h5 := six_a_even (m + 3)
  have h4 := two_a_odd (m + 2)
  have h3 := six_a_even (m + 2)
  have h1 := six_a_even (m + 1)
  have h0 := two_a_odd m
  rw [show 2 * (m + 4) = 2 * m + 8 by ring] at h7
  rw [show 2 * (m + 3) + 1 = 2 * m + 7 by ring] at h6
  rw [show 2 * (m + 3) = 2 * m + 6 by ring] at h5
  rw [show 2 * (m + 2) + 1 = 2 * m + 5 by ring] at h4
  rw [show 2 * (m + 2) = 2 * m + 4 by ring] at h3
  rw [show 2 * (m + 1) = 2 * m + 2 by ring] at h1
  push_cast at h7 h6 h5 h4 h3 h1 h0
  simp only [pow_succ] at h7 h6 h5 h4 h3 h1
  linarith

theorem rec_all (n : ℕ) :
    -a (n + 7) + 5 * a (n + 6) - 3 * a (n + 5) - 21 * a (n + 4)
      + 36 * a (n + 3) - 32 * a (n + 1) + 16 * a n = 0 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact rec_even m
  · have := rec_odd m
    rw [show 2 * m + 1 + 7 = 2 * m + 8 by ring, show 2 * m + 1 + 6 = 2 * m + 7 by ring,
      show 2 * m + 1 + 5 = 2 * m + 6 by ring, show 2 * m + 1 + 4 = 2 * m + 5 by ring,
      show 2 * m + 1 + 3 = 2 * m + 4 by ring, show 2 * m + 1 + 1 = 2 * m + 2 by ring]
    exact this

theorem a0 : a 0 = 1 := by have := six_a_even 0; norm_num at this; linarith
theorem a1 : a 1 = 7 := by have := two_a_odd 0; norm_num at this; linarith
theorem a2 : a 2 = 28 := by have := six_a_even 1; norm_num at this; linarith
theorem a3 : a 3 = 94 := by have := two_a_odd 1; norm_num at this; linarith
theorem a4 : a 4 = 275 := by have := six_a_even 2; norm_num at this; linarith
theorem a5 : a 5 = 765 := by have := two_a_odd 2; norm_num at this; linarith
theorem a6 : a 6 = 2002 := by have := six_a_even 3; norm_num at this; linarith

theorem main_proof :
    (mk a : PowerSeries ℤ) * ((1 + X) * (2 * X + 1) * (X - 1) ^ 2 * (2 * X - 1) ^ 3)
      = -1 - 2 * X + 4 * X ^ 2 + 4 * X ^ 3 - 8 * X ^ 5 := by
  rw [den_eq, num_eq]
  ext n
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases n with _ | _ | _ | _ | _ | _ | _ | n
  · simp [a0]
  · simp [a0, a1]
  · simp [a0, a1, a2]
  · simp [a0, a1, a2, a3]
  · simp [a0, a1, a2, a3, a4]
  · simp [a1, a2, a3, a4, a5]
  · simp [a0, a2, a3, a4, a5, a6]
  · have h := rec_all n
    simp
    linarith

end OMA.A193654P

theorem OMA.solution : type_of% @OMA.S_oeis_a193654.main := OMA.A193654P.main_proof
