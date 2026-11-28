import OMAStatements.S_oeis_a173039
import Mathlib

namespace OMA.A173039P

open OMA.S_oeis_a173039 PowerSeries

theorem num_of_coprime (n x y : ℤ) (hn : n ≠ 0) (hy : 0 < y)
    (hq : (1 / 4 : ℚ) - 1 / (n : ℚ) ^ 2 = (x : ℚ) / (y : ℚ)) (hc : IsCoprime x y) :
    num n = x := by
  unfold num
  rw [if_neg hn, hq]
  exact Rat.num_div_eq_of_coprime hy (Int.isCoprime_iff_gcd_eq_one.mp hc)

theorem num_odd (t : ℤ) : num (2 * t + 1) = (2 * t + 1) ^ 2 - 4 := by
  have hn : (2 * t + 1 : ℤ) ≠ 0 := by omega
  apply num_of_coprime _ _ (4 * (2 * t + 1) ^ 2) hn (by positivity)
  · have : (2 * (t : ℚ) + 1) ≠ 0 := by exact_mod_cast hn
    have h4 : (4 * (2 * (t : ℚ) + 1) ^ 2) ≠ 0 := by positivity
    push_cast
    rw [eq_div_iff h4]
    field_simp
  · apply IsCoprime.mul_right
    · have h2 : IsCoprime ((2 * t + 1) ^ 2 - 4) 2 := ⟨1, -(2 * t ^ 2 + 2 * t - 2), by ring⟩
      have := h2.pow_right (n := 2)
      simpa using this
    · apply IsCoprime.pow_right
      have h2 : IsCoprime 2 (2 * t + 1) := ⟨-t, 1, by ring⟩
      have h4 : IsCoprime (-4) (2 * t + 1) := by
        have := h2.pow_left (m := 2); simpa using this.neg_left
      have := h4.add_mul_left_left (2 * t + 1)
      have e : (2 * t + 1) ^ 2 - 4 = -4 + (2 * t + 1) * (2 * t + 1) := by ring
      rw [e]; exact this

theorem num_four (j : ℤ) : num (4 * j) = 4 * j ^ 2 - 1 := by
  by_cases hj : j = 0
  · subst hj; simp [num]
  have hn : (4 * j : ℤ) ≠ 0 := by omega
  apply num_of_coprime _ _ (16 * j ^ 2) hn (by have h := sq_pos_of_ne_zero hj; linarith)
  · have : (j : ℚ) ≠ 0 := by exact_mod_cast hj
    have h4 : (16 * (j : ℚ) ^ 2) ≠ 0 := by positivity
    push_cast
    rw [eq_div_iff h4]
    field_simp
    ring
  · apply IsCoprime.mul_right
    · have h2 : IsCoprime (4 * j ^ 2 - 1) 2 := ⟨-1, 2 * j ^ 2, by ring⟩
      have := h2.pow_right (n := 4)
      simpa using this
    · apply IsCoprime.pow_right
      have h1 : IsCoprime (-1) j := isCoprime_one_left.neg_left
      have := h1.add_mul_left_left (4 * j)
      have e : 4 * j ^ 2 - 1 = -1 + j * (4 * j) := by ring
      rw [e]; exact this

theorem num_two (j : ℤ) : num (4 * j + 2) = j * (j + 1) := by
  have hn : (4 * j + 2 : ℤ) ≠ 0 := by omega
  apply num_of_coprime _ _ ((2 * j + 1) ^ 2) hn (sq_pos_of_ne_zero (by omega))
  · have : (2 * (j : ℚ) + 1) ≠ 0 := by exact_mod_cast (by omega : (2 * j + 1 : ℤ) ≠ 0)
    have h4 : ((2 * (j : ℚ) + 1) ^ 2) ≠ 0 := by positivity
    push_cast
    rw [eq_div_iff h4]
    have h2 : (4 * (j : ℚ) + 2) = 2 * (2 * (j : ℚ) + 1) := by ring
    rw [h2]
    field_simp
    ring
  · apply IsCoprime.pow_right
    apply IsCoprime.mul_left
    · exact ⟨-2, 1, by ring⟩
    · exact ⟨2, -1, by ring⟩

theorem isOddNum_iff (m : ℕ) : IsOddNum m ↔ m % 4 ≠ 0 := by
  unfold IsOddNum
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ m = 4 * q + r := ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 4).symm⟩
  interval_cases r
  · have : ((4 * q + 0 : ℕ) : ℤ) - 2 = 4 * ((q : ℤ) - 1) + 2 := by push_cast; ring
    rw [this, num_two]
    simp only [Nat.add_zero, Nat.mul_mod_right, ne_eq, not_true_eq_false, iff_false]
    rw [Int.not_odd_iff_even]
    exact Int.even_mul_succ_self _
  · have : ((4 * q + 1 : ℕ) : ℤ) - 2 = 2 * (2 * (q : ℤ) - 1) + 1 := by push_cast; ring
    rw [this, num_odd]
    simp only [ne_eq]
    constructor
    · intro; omega
    · intro; exact ⟨2 * (2 * (q:ℤ) - 1) ^ 2 + 2 * (2 * (q:ℤ) - 1) - 2, by ring⟩
  · have : ((4 * q + 2 : ℕ) : ℤ) - 2 = 4 * (q : ℤ) := by push_cast; ring
    rw [this, num_four]
    constructor
    · intro; omega
    · intro; exact ⟨2 * (q:ℤ) ^ 2 - 1, by ring⟩
  · have : ((4 * q + 3 : ℕ) : ℤ) - 2 = 2 * (2 * (q : ℤ)) + 1 := by push_cast; ring
    rw [this, num_odd]
    constructor
    · intro; omega
    · intro; exact ⟨2 * (2 * (q:ℤ)) ^ 2 + 2 * (2 * (q:ℤ)) - 2, by ring⟩

theorem pred_eq : IsOddNum = fun m => m % 4 ≠ 0 := funext fun m => propext (isOddNum_iff m)

theorem count_eq (m : ℕ) : Nat.count (fun m => m % 4 ≠ 0) m = m - (m + 3) / 4 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.count_succ, ih]
    split_ifs with h <;> omega

theorem nth_eq (k : ℕ) : Nat.nth IsOddNum k = 4 * (k / 3) + k % 3 + 1 := by
  rw [pred_eq]
  have hp : (4 * (k / 3) + k % 3 + 1) % 4 ≠ 0 := by omega
  have := Nat.nth_count (p := fun m => m % 4 ≠ 0) hp
  rw [count_eq] at this
  have h2 : 4 * (k / 3) + k % 3 + 1 - (4 * (k / 3) + k % 3 + 1 + 3) / 4 = k := by omega
  rw [h2] at this
  exact this

theorem a_formula (q : ℕ) :
    a (3 * q + 1) = (4 * (q : ℤ) - 1) ^ 2 - 4 ∧
    a (3 * q + 2) = 4 * (q : ℤ) ^ 2 - 1 ∧
    a (3 * q + 3) = (4 * (q : ℤ) + 1) ^ 2 - 4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold a
    rw [show 3 * q + 1 - 1 = 3 * q by omega, nth_eq, show 3 * q / 3 = q by omega,
      show 3 * q % 3 = 0 by omega]
    have : ((4 * q + 0 + 1 : ℕ) : ℤ) - 2 = 2 * (2 * (q : ℤ) - 1) + 1 := by push_cast; ring
    rw [this, num_odd]; ring
  · unfold a
    rw [show 3 * q + 2 - 1 = 3 * q + 1 by omega, nth_eq, show (3 * q + 1) / 3 = q by omega,
      show (3 * q + 1) % 3 = 1 by omega]
    have : ((4 * q + 1 + 1 : ℕ) : ℤ) - 2 = 4 * (q : ℤ) := by push_cast; ring
    rw [this, num_four]
  · unfold a
    rw [show 3 * q + 3 - 1 = 3 * q + 2 by omega, nth_eq, show (3 * q + 2) / 3 = q by omega,
      show (3 * q + 2) % 3 = 2 by omega]
    have : ((4 * q + 2 + 1 : ℕ) : ℤ) - 2 = 2 * (2 * (q : ℤ)) + 1 := by push_cast; ring
    rw [this, num_odd]; ring

theorem recur (n : ℕ) (hn : 10 ≤ n) : a n = 3 * a (n - 3) - 3 * a (n - 6) + a (n - 9) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ n = 3 * (q + 3) + r + 1 :=
    ⟨(n - 1) / 3 - 3, (n - 1) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · rw [show 3 * (q + 3) + 0 + 1 = 3 * (q + 3) + 1 by omega,
      show 3 * (q + 3) + 0 + 1 - 3 = 3 * (q + 2) + 1 by omega,
      show 3 * (q + 3) + 0 + 1 - 6 = 3 * (q + 1) + 1 by omega,
      show 3 * (q + 3) + 0 + 1 - 9 = 3 * q + 1 by omega]
    rw [(a_formula _).1, (a_formula _).1, (a_formula _).1, (a_formula _).1]; push_cast; ring
  · rw [show 3 * (q + 3) + 1 + 1 = 3 * (q + 3) + 2 by omega,
      show 3 * (q + 3) + 1 + 1 - 3 = 3 * (q + 2) + 2 by omega,
      show 3 * (q + 3) + 1 + 1 - 6 = 3 * (q + 1) + 2 by omega,
      show 3 * (q + 3) + 1 + 1 - 9 = 3 * q + 2 by omega]
    rw [(a_formula _).2.1, (a_formula _).2.1, (a_formula _).2.1, (a_formula _).2.1]; push_cast; ring
  · rw [show 3 * (q + 3) + 2 + 1 = 3 * (q + 3) + 3 by omega,
      show 3 * (q + 3) + 2 + 1 - 3 = 3 * (q + 2) + 3 by omega,
      show 3 * (q + 3) + 2 + 1 - 6 = 3 * (q + 1) + 3 by omega,
      show 3 * (q + 3) + 2 + 1 - 9 = 3 * q + 3 by omega]
    rw [(a_formula _).2.2, (a_formula _).2.2, (a_formula _).2.2, (a_formula _).2.2]; push_cast; ring

theorem vals : a 1 = -3 ∧ a 2 = -1 ∧ a 3 = -3 ∧ a 4 = 5 ∧ a 5 = 3 ∧ a 6 = 21 ∧
    a 7 = 45 ∧ a 8 = 15 ∧ a 9 = 77 := by
  have h0 := a_formula 0
  have h1 := a_formula 1
  have h2 := a_formula 2
  norm_num at h0 h1 h2
  exact ⟨h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2⟩

theorem gf :
    PowerSeries.mk (fun k => a (k + 1)) * ((X - 1) ^ 3 * (1 + X + X ^ 2) ^ 3) =
      (3 + X + 3 * X ^ 2 - 14 * X ^ 3 - 6 * X ^ 4 - 30 * X ^ 5 - 21 * X ^ 6 - 3 * X ^ 7
        - 5 * X ^ 8 : PowerSeries ℤ) := by
  set A : PowerSeries ℤ := PowerSeries.mk (fun k => a (k + 1)) with hA
  have hD : A * ((X - 1) ^ 3 * (1 + X + X ^ 2) ^ 3) =
      A * X ^ 9 - C (3 : ℤ) * (A * X ^ 6) + C (3 : ℤ) * (A * X ^ 3) - A := by
    simp only [map_ofNat]; ring
  have hP : (3 + X + 3 * X ^ 2 - 14 * X ^ 3 - 6 * X ^ 4 - 30 * X ^ 5 - 21 * X ^ 6 - 3 * X ^ 7
        - 5 * X ^ 8 : PowerSeries ℤ) = C (3 : ℤ) + C (1 : ℤ) * X ^ 1 + C (3 : ℤ) * X ^ 2
        - C (14 : ℤ) * X ^ 3 - C (6 : ℤ) * X ^ 4 - C (30 : ℤ) * X ^ 5 - C (21 : ℤ) * X ^ 6
        - C (3 : ℤ) * X ^ 7 - C (5 : ℤ) * X ^ 8 := by
    simp
  rw [hD, hP]
  ext k
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, hA,
    coeff_mk]
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := vals
  by_cases hk : 9 ≤ k
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 9 := ⟨k - 9, by omega⟩
    have r := recur (j + 10) (by omega)
    rw [show j + 10 - 3 = j + 6 + 1 by omega, show j + 10 - 6 = j + 3 + 1 by omega,
      show j + 10 - 9 = j + 1 by omega] at r
    simp
    rw [show j + 9 + 1 = j + 10 by omega, r]
    ring
  · push Not at hk
    interval_cases k <;> simp [v1, v2, v3, v4, v5, v6, v7, v8, v9]

end OMA.A173039P

theorem OMA.solution : type_of% @OMA.S_oeis_a173039.main := ⟨OMA.A173039P.recur, OMA.A173039P.gf⟩
