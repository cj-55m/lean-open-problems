import OMAStatements.S_oeis_a129654
import Mathlib

namespace OMA.A129654Proof

open PowerSeries OMA.S_oeis_a129654

/-- The power series `Sum_{i, t ∣ i} x^i`. -/
noncomputable def G (t : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun i => if t ∣ i then 1 else 0

theorem inv_eq (t : ℕ) (ht : 1 ≤ t) : (1 - X ^ t : ℚ⟦X⟧)⁻¹ = G t := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one]
  · ext i
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', G, coeff_mk, coeff_one]
    by_cases hi : i = 0
    · subst hi
      have : ¬ t ≤ 0 := by omega
      simp [this]
    · rw [if_neg hi]
      by_cases hti : t ≤ i
      · rw [if_pos hti, coeff_mk]
        have : t ∣ i ↔ t ∣ i - t := by
          constructor
          · intro h; exact Nat.dvd_sub h dvd_rfl
          · intro h
            have := Nat.dvd_add h (dvd_refl t)
            rwa [Nat.sub_add_cancel hti] at this
        by_cases h : t ∣ i
        · rw [if_pos h, if_pos (this.mp h)]; ring
        · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]; ring
      · rw [if_neg hti]
        have : ¬ t ∣ i := fun h => hti (Nat.le_of_dvd (by omega) h)
        rw [if_neg this]; ring
  · simp
    have : t ≠ 0 := by omega
    simp [this]

theorem tri_pos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ k * (k + 1) / 2 := by
  have h := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
  have : 2 ≤ k * (k + 1) := by nlinarith
  omega

theorem term_coeff (n k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.coeff n ((X : ℚ⟦X⟧) * X ^ k * (1 - X ^ (k * (k + 1) / 2))⁻¹) =
      if k + 1 ≤ n ∧ k * (k + 1) / 2 ∣ n - (k + 1) then 1 else 0 := by
  rw [inv_eq _ (tri_pos k hk), ← pow_succ', PowerSeries.coeff_X_pow_mul']
  by_cases h : k + 1 ≤ n
  · rw [if_pos h, G, coeff_mk]
    by_cases h2 : k * (k + 1) / 2 ∣ n - (k + 1)
    · rw [if_pos h2, if_pos ⟨h, h2⟩]
    · rw [if_neg h2, if_neg (fun h' => h2 h'.2)]
  · rw [if_neg h, if_neg (fun h' => h h'.1)]

theorem poly_eq (j k : ℕ) :
    polygonal (j + 2) (k + 1) = ((j * (k * (k + 1) / 2) + (k + 1) : ℕ) : ℤ) := by
  have h2 := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
  have h2' : (2 : ℤ) * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * (k + 1) := by
    exact_mod_cast h2
  unfold polygonal
  have : ((k + 1 : ℕ) : ℤ) * ((((j + 2 : ℕ) : ℤ) - 2) * ((k + 1 : ℕ) : ℤ) - (((j + 2 : ℕ) : ℤ) - 4))
      = 2 * ((j * (k * (k + 1) / 2) + (k + 1) : ℕ) : ℤ) := by
    generalize k * (k + 1) / 2 = T at h2' ⊢
    push_cast
    linear_combination (-(j : ℤ)) * h2'
  rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]

theorem lhs_eq (n : ℕ) :
    {p : ℕ × ℕ | 1 < p.1 ∧ 1 < p.2 ∧ polygonal p.1 p.2 = n} =
      (fun k => (2 + (n - (k + 1)) / (k * (k + 1) / 2), k + 1)) ''
        ↑((Finset.Icc 1 n).filter fun k => k + 1 ≤ n ∧ k * (k + 1) / 2 ∣ n - (k + 1)) := by
  ext ⟨m, r⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨hm, hr, h⟩
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [poly_eq] at h
    have h' : j * (k * (k + 1) / 2) + (k + 1) = n := by exact_mod_cast h
    have hk : 1 ≤ k := by omega
    have ht := tri_pos k hk
    refine ⟨k, ⟨⟨hk, by omega⟩, by omega, ?_⟩, ?_, rfl⟩
    · exact ⟨j, by rw [← h']; simp [mul_comm]⟩
    · have : n - (k + 1) = j * (k * (k + 1) / 2) := by omega
      rw [this, Nat.mul_div_cancel _ (by omega)]
      omega
  · rintro ⟨k, ⟨⟨hk1, hkn⟩, hle, hd⟩, hm, hr⟩
    subst hm hr
    have h0 := Nat.zero_le ((n - (k + 1)) / (k * (k + 1) / 2))
    refine ⟨by omega, by omega, ?_⟩
    rw [show 2 + (n - (k + 1)) / (k * (k + 1) / 2) = (n - (k + 1)) / (k * (k + 1) / 2) + 2 by
      ring, poly_eq]
    rw [Nat.div_mul_cancel hd]
    push_cast
    omega

theorem sol : ∀ n : ℕ, 2 ≤ n →
    (a n : ℚ) = PowerSeries.coeff n
      (∑ k ∈ Finset.Icc 1 n, (X : ℚ⟦X⟧) * X ^ k * (1 - X ^ (k * (k + 1) / 2))⁻¹) := by
  intro n _
  rw [map_sum]
  rw [Finset.sum_congr rfl (fun k hk => term_coeff n k (Finset.mem_Icc.mp hk).1)]
  rw [Finset.sum_boole]
  unfold a
  rw [lhs_eq, Set.ncard_image_of_injective _ (fun x y h => by simpa using congrArg Prod.snd h),
    Set.ncard_coe_finset]

end OMA.A129654Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a129654.main := OMA.A129654Proof.sol
