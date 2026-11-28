import OMAStatements.S_oeis_a162657
import Mathlib

namespace OMA.A162657Split

open Finset

/-- sum of divisors -/
def sg (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

theorem den_eq (m : ℕ) (hm : 0 < m) :
    (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = m / Nat.gcd m (sg m) := by
  have h : (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)) = Rat.divInt (sg m : ℤ) (m : ℤ) := by
    rw [Rat.divInt_eq_div]; simp [sg]
  rw [h, Rat.den_divInt]
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [hm', Int.gcd_natCast_natCast, Nat.gcd_comm]

/-- criterion -/
theorem witness (n m : ℕ) (hm : 0 < m) (h : m / Nat.gcd m (sg m) = n) :
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = n :=
  ⟨m, hm, by rw [den_eq m hm, h]⟩

/-- Case 1: gcd(n, sigma n) = 1 -/
theorem case_coprime (n : ℕ) (hn : 0 < n) (h : Nat.Coprime n (sg n)) :
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = n :=
  witness n n hn (by rw [Nat.Coprime] at h; rw [h, Nat.div_one])

theorem coprime_prime_pow (p k : ℕ) (hp : p.Prime) : Nat.Coprime (p ^ k) (sg (p ^ k)) := by
  apply Nat.Coprime.pow_left
  rw [Nat.Prime.coprime_iff_not_dvd hp, sg, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ']
  intro hd
  have h2 : p ∣ ∑ i ∈ range k, p ^ (i + 1) :=
    Finset.dvd_sum (fun i _ => Dvd.intro_left (p ^ i) rfl)
  have h3 : p ∣ p ^ 0 := (Nat.dvd_add_right h2).mp hd
  rw [pow_zero] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

/-- Case 2: prime powers -/
theorem case_prime_pow (p k : ℕ) (hp : p.Prime) :
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = p ^ k :=
  case_coprime _ (pow_pos hp.pos k) (coprime_prime_pow p k hp)

example : 9360 / Nat.gcd 9360 (sg 9360) = 60 := by
  simp [sg, Nat.divisors_ofNat]

example : 9360 / Nat.gcd 9360 (sg 9360) = 60 := by
  unfold sg; decide +kernel

example : 798336 / Nat.gcd 798336 (sg 798336) = 60 := by
  simp [sg, Nat.divisors_ofNat]

end OMA.A162657Split
