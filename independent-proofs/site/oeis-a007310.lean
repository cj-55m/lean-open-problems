import OMAStatements.S_oeis_a007310
import Mathlib

/-!
# OEIS A007310: n divides 1^14 + 2^14 + ... + n^14 iff n is coprime to 6

Proof idea. By Faulhaber, 90 * (1^14 + ... + n^14) = n * P(n) with the integer polynomial
P(n) = 6n^14 + 45n^13 + 105n^12 - 273n^10 + 715n^8 - 1287n^6 + 1365n^4 - 691n^2 + 105
(proved by induction on n and `ring`). Hence for n > 0, n divides the power sum iff
90 divides P(n). The value P(n) mod 90 only depends on n mod 90, and checking the 90
residues shows that 90 divides P(r) exactly when r mod 6 is 1 or 5.
-/

namespace OMA.Work

def P (n : ℤ) : ℤ :=
  6*n^14+45*n^13+105*n^12-273*n^10+715*n^8-1287*n^6+1365*n^4-691*n^2+105

lemma faulhaber (n : ℕ) : 90 * (∑ k ∈ Finset.Icc 1 n, (k:ℤ)^14) = n * P n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; simp only [P]; push_cast; ring

lemma P_modEq (n : ℤ) : P n ≡ P (n % 90) [ZMOD 90] := by
  unfold P; gcongr <;> exact (Int.mod_modEq n 90).symm

lemma P_residue (r : ℤ) (h0 : 0 ≤ r) (h1 : r < 90) :
    P r % 90 = 0 ↔ (r % 6 = 1 ∨ r % 6 = 5) := by
  interval_cases r <;> simp [P]

lemma P_dvd_iff (n : ℤ) : 90 ∣ P n ↔ (n % 6 = 1 ∨ n % 6 = 5) := by
  have h6 : n % 6 = (n % 90) % 6 := by omega
  rw [Int.dvd_iff_emod_eq_zero, (P_modEq n).eq, h6]
  exact P_residue _ (Int.emod_nonneg _ (by norm_num)) (Int.emod_lt_of_pos _ (by norm_num))

lemma cast_sum (n : ℕ) :
    ((∑ k ∈ Finset.Icc 1 n, k ^ 14 : ℕ) : ℤ) = ∑ k ∈ Finset.Icc 1 n, (k:ℤ)^14 := by
  push_cast; rfl

lemma int_dvd_iff (n : ℕ) (hn : 0 < n) :
    (n:ℤ) ∣ ∑ k ∈ Finset.Icc 1 n, (k:ℤ)^14 ↔ 90 ∣ P n := by
  have hk := faulhaber n
  have hn' : (n:ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have : (n:ℤ) * P n = n * (90 * t) := by rw [← hk, ht]; ring
    exact mul_left_cancel₀ hn' this
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have : (90:ℤ) * (∑ k ∈ Finset.Icc 1 n, (k:ℤ)^14) = 90 * (n * t) := by rw [hk, ht]; ring
    exact mul_left_cancel₀ (by norm_num) this

lemma mod6_cast (n : ℕ) :
    ((n:ℤ) % 6 = 1 ∨ (n:ℤ) % 6 = 5) ↔ (n % 6 = 1 ∨ n % 6 = 5) := by omega

lemma nat_dvd_iff (n : ℕ) (hn : 0 < n) :
    n ∣ ∑ k ∈ Finset.Icc 1 n, k ^ 14 ↔ 90 ∣ P n := by
  rw [← int_dvd_iff n hn, ← cast_sum, Int.natCast_dvd_natCast]

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_oeis_a007310.main := by
  intro n hn
  rw [OMA.Work.nat_dvd_iff n hn, OMA.Work.P_dvd_iff, OMA.Work.mod6_cast]
