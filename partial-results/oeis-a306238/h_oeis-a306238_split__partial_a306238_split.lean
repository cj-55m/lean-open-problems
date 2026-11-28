import OMAStatements.S_oeis_a306238
import Mathlib

namespace OMA.A306238Split
open OMA.S_oeis_a306238

/-- Non-vacuity: for n >= 1 a least k exists. -/
theorem exists_least (n : ℕ) : ∃ k, IsLeastOddQuotient n k := by
  classical
  have h : ∃ k, 1 ≤ k ∧ Odd (n.factorial / k) :=
    ⟨n.factorial, n.factorial_pos, by rw [Nat.div_self n.factorial_pos]; exact odd_one⟩
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
  intro j hj1 hj
  exact Nat.find_min' h ⟨hj1, hj⟩

/-- For n >= 4 and 1 <= j <= n, n!/j is even. -/
theorem even_div_of_le (n j : ℕ) (hn : 4 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    Even (n.factorial / j) := by
  have h2 : 2 * j ∣ n.factorial := by
    rcases Nat.lt_or_ge j 3 with h | h
    · exact Nat.dvd_factorial (by omega) (by omega)
    · refine Dvd.dvd.trans ?_ (Nat.factorial_dvd_factorial hjn)
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      rw [Nat.factorial_succ, mul_comm 2]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial (by omega) (by omega))
  obtain ⟨c, hc⟩ := h2
  rw [hc, mul_comm 2 j, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  exact even_two_mul c

/-- Key lemma: for n >= 4 the least k exceeds n. -/
theorem lt_of_isLeast (n k : ℕ) (hn : 4 ≤ n) (h : IsLeastOddQuotient n k) : n < k := by
  by_contra hc
  exact (Nat.not_even_iff_odd.mpr h.2.1) (even_div_of_le n k hn h.1 (by omega))

theorem case_2 (k : ℕ) (h : IsLeastOddQuotient 2 k) : k = 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 2 = 2 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 2 := h3 2 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_3 (k : ℕ) (h : IsLeastOddQuotient 3 k) : k = 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 3 = 6 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 2 := h3 2 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_4 (k : ℕ) (h : IsLeastOddQuotient 4 k) : k = 7 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 4 = 24 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 7 := h3 7 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_5 (k : ℕ) (h : IsLeastOddQuotient 5 k) : k = 7 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 5 = 120 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 7 := h3 7 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_6 (k : ℕ) (h : IsLeastOddQuotient 6 k) : k = 11 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 6 = 720 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 11 := h3 11 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_7 (k : ℕ) (h : IsLeastOddQuotient 7 k) : k = 13 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 7 = 5040 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 13 := h3 13 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_8 (k : ℕ) (h : IsLeastOddQuotient 8 k) : k = 11 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 8 = 40320 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 11 := h3 11 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_9 (k : ℕ) (h : IsLeastOddQuotient 9 k) : k = 11 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 9 = 362880 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 11 := h3 11 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_10 (k : ℕ) (h : IsLeastOddQuotient 10 k) : k = 19 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 10 = 3628800 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 19 := h3 19 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_11 (k : ℕ) (h : IsLeastOddQuotient 11 k) : k = 13 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 11 = 39916800 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 13 := h3 13 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_12 (k : ℕ) (h : IsLeastOddQuotient 12 k) : k = 37 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 12 = 479001600 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 37 := h3 37 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_13 (k : ℕ) (h : IsLeastOddQuotient 13 k) : k = 17 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 13 = 6227020800 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 17 := h3 17 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_14 (k : ℕ) (h : IsLeastOddQuotient 14 k) : k = 19 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 14 = 87178291200 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 19 := h3 19 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_15 (k : ℕ) (h : IsLeastOddQuotient 15 k) : k = 17 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 15 = 1307674368000 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 17 := h3 17 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_16 (k : ℕ) (h : IsLeastOddQuotient 16 k) : k = 19 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 16 = 20922789888000 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 19 := h3 19 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_17 (k : ℕ) (h : IsLeastOddQuotient 17 k) : k = 19 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 17 = 355687428096000 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 19 := h3 19 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_18 (k : ℕ) (h : IsLeastOddQuotient 18 k) : k = 31 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 18 = 6402373705728000 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 31 := h3 31 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_19 (k : ℕ) (h : IsLeastOddQuotient 19 k) : k = 41 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 19 = 121645100408832000 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 41 := h3 41 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_20 (k : ℕ) (h : IsLeastOddQuotient 20 k) : k = 23 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 20 = 2432902008176640000 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 23 := h3 23 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_21 (k : ℕ) (h : IsLeastOddQuotient 21 k) : k = 23 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 21 = 51090942171709440000 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 23 := h3 23 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_22 (k : ℕ) (h : IsLeastOddQuotient 22 k) : k = 31 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 22 = 1124000727777607680000 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 31 := h3 31 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_23 (k : ℕ) (h : IsLeastOddQuotient 23 k) : k = 31 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 23 = 25852016738884976640000 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 31 := h3 31 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_24 (k : ℕ) (h : IsLeastOddQuotient 24 k) : k = 37 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 24 = 620448401733239439360000 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 37 := h3 37 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_25 (k : ℕ) (h : IsLeastOddQuotient 25 k) : k = 29 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 25 = 15511210043330985984000000 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 29 := h3 29 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_26 (k : ℕ) (h : IsLeastOddQuotient 26 k) : k = 31 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 26 = 403291461126605635584000000 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 31 := h3 31 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_27 (k : ℕ) (h : IsLeastOddQuotient 27 k) : k = 29 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 27 = 10888869450418352160768000000 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 29 := h3 29 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_28 (k : ℕ) (h : IsLeastOddQuotient 28 k) : k = 31 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 28 = 304888344611713860501504000000 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 31 := h3 31 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_29 (k : ℕ) (h : IsLeastOddQuotient 29 k) : k = 31 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 29 = 8841761993739701954543616000000 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 31 := h3 31 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

theorem case_30 (k : ℕ) (h : IsLeastOddQuotient 30 k) : k = 37 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : Nat.factorial 30 = 265252859812191058636308480000000 := by decide +kernel
  rw [hf] at h2 h3
  have hk : k ≤ 37 := h3 37 (by norm_num) (by decide +kernel)
  interval_cases k <;> first | rfl | (exfalso; revert h2; decide +kernel)

/-- main for 2 <= n <= 30. -/
theorem main_le_30 (n k : ℕ) (hn : 1 < n) (hn' : n ≤ 30) (h : IsLeastOddQuotient n k) :
    Nat.Prime k := by
  interval_cases n
  · rw [case_2 k h]; norm_num
  · rw [case_3 k h]; norm_num
  · rw [case_4 k h]; norm_num
  · rw [case_5 k h]; norm_num
  · rw [case_6 k h]; norm_num
  · rw [case_7 k h]; norm_num
  · rw [case_8 k h]; norm_num
  · rw [case_9 k h]; norm_num
  · rw [case_10 k h]; norm_num
  · rw [case_11 k h]; norm_num
  · rw [case_12 k h]; norm_num
  · rw [case_13 k h]; norm_num
  · rw [case_14 k h]; norm_num
  · rw [case_15 k h]; norm_num
  · rw [case_16 k h]; norm_num
  · rw [case_17 k h]; norm_num
  · rw [case_18 k h]; norm_num
  · rw [case_19 k h]; norm_num
  · rw [case_20 k h]; norm_num
  · rw [case_21 k h]; norm_num
  · rw [case_22 k h]; norm_num
  · rw [case_23 k h]; norm_num
  · rw [case_24 k h]; norm_num
  · rw [case_25 k h]; norm_num
  · rw [case_26 k h]; norm_num
  · rw [case_27 k h]; norm_num
  · rw [case_28 k h]; norm_num
  · rw [case_29 k h]; norm_num
  · rw [case_30 k h]; norm_num

end OMA.A306238Split
