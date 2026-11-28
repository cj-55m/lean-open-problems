import OMAStatements.S_oeis_a330889
import Mathlib

namespace OMA.A330889Proof

open OMA.S_oeis_a330889 PowerSeries

/-- The geometric series `1/(1 - x^k)` has coefficients the indicator of multiples of `k`. -/
theorem inv_eq (k : ℕ) (hk : 1 ≤ k) :
    invOfUnit (1 - (X : PowerSeries ℤ) ^ k) 1 =
      PowerSeries.mk fun j => if k ∣ j then (1 : ℤ) else 0 := by
  have hc : constantCoeff (1 - (X : PowerSeries ℤ) ^ k) = ((1 : ℤˣ) : ℤ) := by
    have : k ≠ 0 := by omega
    simp [this]
  have h1 := mul_invOfUnit (1 - (X : PowerSeries ℤ) ^ k) 1 hc
  have h2 : (1 - (X : PowerSeries ℤ) ^ k) *
      (PowerSeries.mk fun j => if k ∣ j then (1 : ℤ) else 0) = 1 := by
    ext n
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_mk, coeff_one]
    by_cases h0 : n = 0
    · subst h0
      have : ¬ k ≤ 0 := by omega
      simp [this]
    · by_cases hkn : k ≤ n
      · have : k ∣ n - k ↔ k ∣ n := by
          constructor
          · intro h
            have := Nat.dvd_add h (dvd_refl k)
            rwa [Nat.sub_add_cancel hkn] at this
          · intro h
            exact Nat.dvd_sub h (dvd_refl k)
        simp [hkn, h0, coeff_mk, this]
      · have : ¬ k ∣ n := fun h => hkn (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h)
        simp [hkn, h0, this]
  calc invOfUnit (1 - (X : PowerSeries ℤ) ^ k) 1
      = invOfUnit (1 - (X : PowerSeries ℤ) ^ k) 1 * ((1 - (X : PowerSeries ℤ) ^ k) *
          (PowerSeries.mk fun j => if k ∣ j then (1 : ℤ) else 0)) := by rw [h2, mul_one]
    _ = ((1 - (X : PowerSeries ℤ) ^ k) * invOfUnit (1 - (X : PowerSeries ℤ) ^ k) 1) *
          (PowerSeries.mk fun j => if k ∣ j then (1 : ℤ) else 0) := by ring
    _ = _ := by rw [h1, one_mul]

/-- Coefficient `n` of the `k`-th term of the conjectured series. -/
def T (n k : ℕ) : ℕ := if k * (3 * k - 1) / 2 ≤ n ∧ k ∣ n - k * (3 * k - 1) / 2 then k else 0

theorem coeff_term (n k : ℕ) (hk : 1 ≤ k) :
    coeff n ((k : PowerSeries ℤ) * (X : PowerSeries ℤ) ^ (k * (3 * k - 1) / 2) *
      invOfUnit (1 - (X : PowerSeries ℤ) ^ k) 1) = (T n k : ℤ) := by
  rw [inv_eq k hk, mul_assoc, ← nsmul_eq_mul, map_nsmul, coeff_X_pow_mul', T]
  by_cases h1 : k * (3 * k - 1) / 2 ≤ n
  · by_cases h2 : k ∣ n - k * (3 * k - 1) / 2
    · simp [h1, h2, coeff_mk]
    · simp [h1, h2, coeff_mk]
  · simp [h1]

theorem half (k : ℕ) (hk : 1 ≤ k) :
    k * (3 * k - 1) / 2 = 3 * (∑ i ∈ Finset.range k, i) + k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_id]
  obtain ⟨c, hc⟩ := Nat.even_mul_pred_self (j + 1)
  have e1 : (j + 1) * (j + 1 - 1) = (j + 1) * j := by simp
  have e2 : (j + 1) * (3 * (j + 1) - 1) = 3 * ((j + 1) * j) + 2 * (j + 1) := by
    have : 3 * (j + 1) - 1 = 3 * j + 2 := by omega
    rw [this]; ring
  rw [e1] at hc ⊢
  rw [e2]
  omega

theorem inner (n k : ℕ) (hk : 1 ≤ k) :
    (∑ m ∈ Finset.Icc 1 n, if ∑ i ∈ Finset.range k, (m + 3 * i) = n then k else 0) = T n k := by
  have hs : ∀ m, ∑ i ∈ Finset.range k, (m + 3 * i) = k * m + 3 * (∑ i ∈ Finset.range k, i) := by
    intro m
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      Finset.mul_sum]
  have hh := half k hk
  set s := ∑ i ∈ Finset.range k, i with hsdef
  simp only [hs]
  unfold T
  rw [hh]
  by_cases hc : 3 * s + k ≤ n ∧ k ∣ n - (3 * s + k)
  · rw [if_pos hc]
    obtain ⟨hle, q, hq⟩ := hc
    have key : ∀ m, (k * m + 3 * s = n) ↔ (q + 1 = m) := by
      intro m
      constructor
      · intro h
        have : k * m = k * (q + 1) := by rw [mul_add, mul_one, ← hq]; omega
        exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm
      · intro h
        subst h
        rw [mul_add, mul_one, ← hq]; omega
    simp only [key]
    rw [Finset.sum_ite_eq]
    have hmem : q + 1 ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]
      refine ⟨by omega, ?_⟩
      have : q ≤ k * q := Nat.le_mul_of_pos_left q (by omega)
      omega
    rw [if_pos hmem]
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [if_neg]
    intro h
    apply hc
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [mul_add, mul_one] at h
    refine ⟨by omega, m', ?_⟩
    omega

theorem T_zero (n k : ℕ) (hk : n < k) : T n k = 0 := by
  unfold T
  rw [if_neg]
  rintro ⟨h, -⟩
  have hh := half k (by omega)
  omega

theorem a_eq (n : ℕ) : a n = ∑ k ∈ Finset.Icc 1 n, T n k := by
  unfold a
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  exact inner n k hk.1

theorem coeff_psum (n N : ℕ) (h : n ≤ N) :
    coeff n (∑ k ∈ Finset.Icc 1 N,
        (k : PowerSeries ℤ) * (X : PowerSeries ℤ) ^ (k * (3 * k - 1) / 2) *
          invOfUnit (1 - (X : PowerSeries ℤ) ^ k) 1) = (a n : ℤ) := by
  rw [map_sum, a_eq, Nat.cast_sum]
  have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc le_rfl h
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact coeff_term n k hk.1
  · intro k hk hk'
    rw [Finset.mem_Icc] at hk hk'
    rw [coeff_term n k hk.1, T_zero n k (by omega)]
    rfl

end OMA.A330889Proof

open OMA.A330889Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a330889.main := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  apply tendsto_atTop_of_eventually_const (i₀ := n)
  intro N hN
  rw [coeff_psum n N hN, PowerSeries.coeff_mk]
