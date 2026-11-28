import OMAStatements.S_oeis_a027481
import Mathlib

namespace OMA.A027481Proof

open OMA.S_oeis_a027481

theorem s1 (m : ℕ) : (Nat.stirlingFirst (m + 1) m : ℚ) = (m : ℚ) * (m + 1) / 2 := by
  induction m with
  | zero => simp [Nat.stirlingFirst]
  | succ m ih =>
    rw [Nat.stirlingFirst_succ_succ]
    push_cast
    rw [ih, Nat.stirlingFirst_self]
    push_cast
    ring

theorem s2 (m : ℕ) :
    (Nat.stirlingFirst (m + 2) m : ℚ) = (m + 2 : ℚ) * (m + 1) * m * (3 * m + 5) / 24 := by
  induction m with
  | zero => simp [Nat.stirlingFirst]
  | succ m ih =>
    have h := Nat.stirlingFirst_succ_succ (m + 2) m
    have h1 := s1 (m + 1)
    have e : m + 1 + 2 = m + 2 + 1 := by omega
    rw [e, h]
    push_cast
    push_cast at h1
    rw [ih, h1]
    ring

/-- The closed form, as a polynomial in `x = n`. -/
def q (x : ℚ) : ℚ :=
  x * (x - 1) * (x - 2) * (3 * x - 1) / 24 * (x * (x - 1) + 1) + x ^ 2 * (x - 1) ^ 2 * (x - 2) / 4

theorem T_eq (m : ℕ) : T (m + 2) m = q ((m : ℚ) + 2) := by
  unfold T
  have hsub : Finset.Icc 1 (m + 2) ⊆ Finset.range (m + 3) := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_range]
    omega
  have hzero : ∀ x ∈ Finset.range (m + 3), x ∉ Finset.Icc 1 (m + 2) →
      A (m + 2) x * A x m = 0 := by
    intro x hx hx'
    rw [Finset.mem_range] at hx
    rw [Finset.mem_Icc] at hx'
    have h0 : x = 0 := by omega
    subst h0
    simp [A, Nat.stirlingFirst]
  rw [Finset.sum_subset hsub hzero]
  have hlow : ∑ k ∈ Finset.range m, A (m + 2) k * A k m = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    simp [A, Nat.stirlingFirst_eq_zero_of_lt hk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hlow]
  have f1 : ((m + 1).factorial : ℚ) = (m + 1 : ℚ) * (m.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have f2 : ((m + 2).factorial : ℚ) = (m + 2 : ℚ) * ((m + 1 : ℚ) * (m.factorial : ℚ)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hf : (m.factorial : ℚ) ≠ 0 := by positivity
  have h1 := s1 m
  have h1' := s1 (m + 1)
  have h2 := s2 m
  push_cast at h1'
  simp only [A]
  rw [h1, h1', h2, Nat.stirlingFirst_self, Nat.stirlingFirst_self, f2, f1]
  unfold q
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem closed (n : ℕ) : a n = q (n : ℚ) := by
  unfold a
  by_cases h : 3 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [if_pos h]
    have e : m + 2 - 2 = m := by omega
    rw [e, T_eq]
    push_cast
    rfl
  · rw [if_neg h]
    have h' : n < 3 := by omega
    interval_cases n <;> norm_num [q]

theorem ch (k : ℕ) :
    ((Nat.choose (k + 6) 6 : ℕ) : ℚ)
      = (k + 1 : ℚ) * (k + 2) * (k + 3) * (k + 4) * (k + 5) * (k + 6) / 720 := by
  rw [Nat.cast_choose ℚ (by omega : 6 ≤ k + 6)]
  have e : k + 6 - 6 = k := by omega
  have f6 : ((k + 6).factorial : ℚ)
      = (k + 1 : ℚ) * (k + 2) * (k + 3) * (k + 4) * (k + 5) * (k + 6) * (k.factorial : ℚ) := by
    have : (k + 6).factorial
        = (k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5) * (k + 6) * k.factorial := by
      show (k + 1 + 1 + 1 + 1 + 1 + 1).factorial = _
      simp only [Nat.factorial_succ]
      ring
    rw [this]
    push_cast
    ring
  have s6 : ((Nat.factorial 6 : ℕ) : ℚ) = 720 := by
    norm_num [Nat.factorial]
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  rw [e, f6, s6]
  field_simp

theorem gf_aux :
    PowerSeries.mk a = PowerSeries.X ^ 3 * (13 * PowerSeries.X ^ 2 + 54 * PowerSeries.X + 23)
      * (PowerSeries.mk 1 : PowerSeries ℚ) ^ 7 := by
  have hp := PowerSeries.mk_one_pow_eq_mk_choose_add ℚ 6
  have e7 : (6 : ℕ) + 1 = 7 := rfl
  rw [e7] at hp
  rw [hp]
  have key : PowerSeries.X ^ 3 * (13 * PowerSeries.X ^ 2 + 54 * PowerSeries.X + 23)
      * (PowerSeries.mk fun n => ((Nat.choose (6 + n) 6 : ℕ) : ℚ))
      = PowerSeries.X ^ 5 * (PowerSeries.C (13 : ℚ) *
          (PowerSeries.mk fun n => ((Nat.choose (6 + n) 6 : ℕ) : ℚ)))
        + PowerSeries.X ^ 4 * (PowerSeries.C (54 : ℚ) *
          (PowerSeries.mk fun n => ((Nat.choose (6 + n) 6 : ℕ) : ℚ)))
        + PowerSeries.X ^ 3 * (PowerSeries.C (23 : ℚ) *
          (PowerSeries.mk fun n => ((Nat.choose (6 + n) 6 : ℕ) : ℚ))) := by
    have c13 : PowerSeries.C (13 : ℚ) = 13 := map_ofNat PowerSeries.C 13
    have c54 : PowerSeries.C (54 : ℚ) = 54 := map_ofNat PowerSeries.C 54
    have c23 : PowerSeries.C (23 : ℚ) = 23 := map_ofNat PowerSeries.C 23
    rw [c13, c54, c23]
    ring
  rw [key]
  ext n
  simp only [map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  rw [closed]
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> norm_num [q, Nat.choose]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have e5 : 6 + (5 + m - 5) = m + 6 := by omega
    have e4 : 6 + (5 + m - 4) = (m + 1) + 6 := by omega
    have e3 : 6 + (5 + m - 3) = (m + 2) + 6 := by omega
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), e5, e4, e3, ch, ch, ch]
    push_cast
    unfold q
    ring

end OMA.A027481Proof

open OMA.S_oeis_a027481 OMA.A027481Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a027481.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    have e1 : m + 10 - 1 = m + 9 := by omega
    have e2 : m + 10 - 2 = m + 8 := by omega
    have e3 : m + 10 - 3 = m + 7 := by omega
    have e4 : m + 10 - 4 = m + 6 := by omega
    have e5 : m + 10 - 5 = m + 5 := by omega
    have e6 : m + 10 - 6 = m + 4 := by omega
    have e7 : m + 10 - 7 = m + 3 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7]
    simp only [closed]
    push_cast
    unfold q
    ring
  · have h2 : (PowerSeries.mk 1 : PowerSeries ℚ) ^ 7 * (1 - PowerSeries.X) ^ 7 = 1 := by
      rw [← mul_pow, PowerSeries.mk_one_mul_one_sub_eq_one, one_pow]
    rw [gf_aux]
    linear_combination
      (-(PowerSeries.X ^ 3 * (13 * PowerSeries.X ^ 2 + 54 * PowerSeries.X + 23))) * h2
