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
  simp [hm.ne', Int.gcd_natCast_natCast]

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


theorem witness_mul (n a b : ℕ) (hc : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b)
    (h : (a * b) / Nat.gcd (a * b) (sg a * sg b) = n) :
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = n := by
  refine witness n (a * b) (Nat.mul_pos ha hb) ?_
  have e : sg (a * b) = sg a * sg b := Nat.Coprime.sum_divisors_mul hc
  rw [e, h]

theorem geom_two (k : ℕ) : ∑ i ∈ range k, 2 ^ i + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- Case 3: n = 2^a * p, p an odd prime, p + 1 = 2^v * t with t odd,
provided p does not divide 2^(a+v+1) - 1.  Witness m = 2^(a+v) * p. -/
theorem case_two_pow_mul_prime (a v t p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpt : p + 1 = 2 ^ v * t) (ht : Odd t) (hnd : ¬ p ∣ 2 ^ (a + v + 1) - 1) :
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 2 ^ a * p := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hc : Nat.Coprime (2 ^ (a + v)) p :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hodd)
  have hS : sg (2 ^ (a + v)) + 1 = 2 ^ (a + v + 1) := by
    rw [sg, Nat.sum_divisors_prime_pow Nat.prime_two]; exact geom_two _
  have hSv : sg (2 ^ (a + v)) = 2 ^ (a + v + 1) - 1 := by omega
  have hSodd : Odd (sg (2 ^ (a + v))) := by
    have h1 : 2 ^ (a + v + 1) = 2 * 2 ^ (a + v) := pow_succ' 2 (a + v)
    have h2 : 0 < 2 ^ (a + v) := Nat.pos_of_ne_zero (by positivity)
    exact ⟨2 ^ (a + v) - 1, by omega⟩
  have hP : sg p = 2 ^ v * t := by
    rw [sg, Nat.Prime.sum_divisors hp]; omega
  have hpt' : Nat.Coprime p t := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have h1 : p ∣ p + 1 := hpt ▸ Dvd.dvd.mul_left hd (2 ^ v)
    have h2 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  have hpS : Nat.Coprime p (sg (2 ^ (a + v))) := by
    rw [Nat.Prime.coprime_iff_not_dvd hp, hSv]; exact hnd
  have hcop : Nat.Coprime (2 ^ a * p) (sg (2 ^ (a + v)) * t) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (hSodd.mul ht)))
      (Nat.Coprime.mul_right hpS hpt')
  refine witness_mul _ (2 ^ (a + v)) p hc (by positivity) hp.pos ?_
  have e1 : 2 ^ (a + v) * p = 2 ^ v * (2 ^ a * p) := by rw [pow_add]; ring
  have e2 : sg (2 ^ (a + v)) * sg p = 2 ^ v * (sg (2 ^ (a + v)) * t) := by rw [hP]; ring
  rw [e2, e1, Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hcop, mul_one]
  exact Nat.mul_div_cancel_left _ (by positivity)

theorem w1 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 1 :=
  witness 1 1 (by norm_num) (by decide +kernel)
theorem w2 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 2 :=
  witness 2 2 (by norm_num) (by decide +kernel)
theorem w3 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 3 :=
  witness 3 3 (by norm_num) (by decide +kernel)
theorem w4 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 4 :=
  witness 4 4 (by norm_num) (by decide +kernel)
theorem w5 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 5 :=
  witness 5 5 (by norm_num) (by decide +kernel)
theorem w6 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 6 :=
  witness 6 18 (by norm_num) (by decide +kernel)
theorem w7 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 7 :=
  witness 7 7 (by norm_num) (by decide +kernel)
theorem w8 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 8 :=
  witness 8 8 (by norm_num) (by decide +kernel)
theorem w9 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 9 :=
  witness 9 9 (by norm_num) (by decide +kernel)
theorem w10 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 10 :=
  witness 10 20 (by norm_num) (by decide +kernel)
theorem w11 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 11 :=
  witness 11 11 (by norm_num) (by decide +kernel)
theorem w12 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 12 :=
  witness 12 48 (by norm_num) (by decide +kernel)
theorem w13 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 13 :=
  witness 13 13 (by norm_num) (by decide +kernel)
theorem w14 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 14 :=
  witness 14 112 (by norm_num) (by decide +kernel)
theorem w15 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 15 :=
  witness 15 45 (by norm_num) (by decide +kernel)
theorem w16 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 16 :=
  witness 16 16 (by norm_num) (by decide +kernel)
theorem w17 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 17 :=
  witness 17 17 (by norm_num) (by decide +kernel)
theorem w18 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 18 :=
  witness 18 468 (by norm_num) (by decide +kernel)
theorem w19 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 19 :=
  witness 19 19 (by norm_num) (by decide +kernel)
theorem w20 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 20 :=
  witness 20 480 (by norm_num) (by decide +kernel)
theorem w21 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 21 :=
  witness 21 21 (by norm_num) (by decide +kernel)
theorem w22 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 22 :=
  witness 22 88 (by norm_num) (by decide +kernel)
theorem w23 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 23 :=
  witness 23 23 (by norm_num) (by decide +kernel)
theorem w24 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 24 :=
  witness 24 72 (by norm_num) (by decide +kernel)
theorem w25 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 25 :=
  witness 25 25 (by norm_num) (by decide +kernel)
theorem w26 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 26 :=
  witness 26 52 (by norm_num) (by decide +kernel)
theorem w27 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 27 :=
  witness 27 27 (by norm_num) (by decide +kernel)
theorem w28 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 28 :=
  witness 28 196 (by norm_num) (by decide +kernel)
theorem w29 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 29 :=
  witness 29 29 (by norm_num) (by decide +kernel)
theorem w30 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 30 :=
  witness 30 180 (by norm_num) (by decide +kernel)
theorem w31 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 31 :=
  witness 31 31 (by norm_num) (by decide +kernel)
theorem w32 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 32 :=
  witness 32 32 (by norm_num) (by decide +kernel)
theorem w33 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 33 :=
  witness 33 99 (by norm_num) (by decide +kernel)
theorem w34 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 34 :=
  witness 34 68 (by norm_num) (by decide +kernel)
theorem w35 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 35 :=
  witness 35 35 (by norm_num) (by decide +kernel)
theorem w36 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 36 :=
  witness 36 36 (by norm_num) (by decide +kernel)
theorem w37 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 37 :=
  witness 37 37 (by norm_num) (by decide +kernel)
theorem w38 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 38 :=
  witness 38 152 (by norm_num) (by decide +kernel)
theorem w39 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 39 :=
  witness 39 39 (by norm_num) (by decide +kernel)
theorem w40 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 40 :=
  witness 40 80 (by norm_num) (by decide +kernel)
theorem w41 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 41 :=
  witness 41 41 (by norm_num) (by decide +kernel)
theorem w42 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 42 :=
  witness 42 1344 (by norm_num) (by decide +kernel)
theorem w43 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 43 :=
  witness 43 43 (by norm_num) (by decide +kernel)
theorem w44 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 44 :=
  witness 44 176 (by norm_num) (by decide +kernel)
theorem w45 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 45 :=
  witness 45 810 (by norm_num) (by decide +kernel)
theorem w46 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 46 :=
  witness 46 368 (by norm_num) (by decide +kernel)
theorem w47 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 47 :=
  witness 47 47 (by norm_num) (by decide +kernel)
theorem w48 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 48 :=
  witness 48 192 (by norm_num) (by decide +kernel)
theorem w49 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 49 :=
  witness 49 49 (by norm_num) (by decide +kernel)
theorem w50 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 50 :=
  witness 50 50 (by norm_num) (by decide +kernel)
theorem w51 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 51 :=
  witness 51 459 (by norm_num) (by decide +kernel)
theorem w52 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 52 :=
  witness 52 104 (by norm_num) (by decide +kernel)
theorem w53 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 53 :=
  witness 53 53 (by norm_num) (by decide +kernel)
theorem w54 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 54 :=
  witness 54 162 (by norm_num) (by decide +kernel)
theorem w55 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 55 :=
  witness 55 55 (by norm_num) (by decide +kernel)
theorem w56 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 56 :=
  witness 56 448 (by norm_num) (by decide +kernel)
theorem w57 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 57 :=
  witness 57 57 (by norm_num) (by decide +kernel)
theorem w58 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 58 :=
  witness 58 116 (by norm_num) (by decide +kernel)
theorem w59 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 59 :=
  witness 59 59 (by norm_num) (by decide +kernel)
theorem w60 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 60 :=
  witness_mul 60 80 117 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w61 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 61 :=
  witness 61 61 (by norm_num) (by decide +kernel)
theorem w62 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 62 :=
  witness 62 1984 (by norm_num) (by decide +kernel)
theorem w63 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 63 :=
  witness 63 63 (by norm_num) (by decide +kernel)
theorem w64 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 64 :=
  witness 64 64 (by norm_num) (by decide +kernel)
theorem w65 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 65 :=
  witness 65 65 (by norm_num) (by decide +kernel)
theorem w66 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 66 :=
  witness_mul 66 144 143 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w67 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 67 :=
  witness 67 67 (by norm_num) (by decide +kernel)
theorem w68 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 68 :=
  witness 68 136 (by norm_num) (by decide +kernel)
theorem w69 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 69 :=
  witness 69 207 (by norm_num) (by decide +kernel)
theorem w70 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 70 :=
  witness 70 980 (by norm_num) (by decide +kernel)
theorem w71 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 71 :=
  witness 71 71 (by norm_num) (by decide +kernel)
theorem w72 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 72 :=
  witness 72 1872 (by norm_num) (by decide +kernel)
theorem w73 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 73 :=
  witness 73 73 (by norm_num) (by decide +kernel)
theorem w74 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 74 :=
  witness 74 148 (by norm_num) (by decide +kernel)
theorem w75 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 75 :=
  witness 75 75 (by norm_num) (by decide +kernel)
theorem w76 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 76 :=
  witness 76 304 (by norm_num) (by decide +kernel)
theorem w77 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 77 :=
  witness 77 77 (by norm_num) (by decide +kernel)
theorem w78 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 78 :=
  witness 78 624 (by norm_num) (by decide +kernel)
theorem w79 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 79 :=
  witness 79 79 (by norm_num) (by decide +kernel)
theorem w80 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 80 :=
  witness 80 160 (by norm_num) (by decide +kernel)
theorem w81 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 81 :=
  witness 81 81 (by norm_num) (by decide +kernel)
theorem w82 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 82 :=
  witness 82 164 (by norm_num) (by decide +kernel)
theorem w83 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 83 :=
  witness 83 83 (by norm_num) (by decide +kernel)
theorem w84 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 84 :=
  witness 84 1764 (by norm_num) (by decide +kernel)
theorem w85 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 85 :=
  witness 85 85 (by norm_num) (by decide +kernel)
theorem w86 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 86 :=
  witness 86 344 (by norm_num) (by decide +kernel)
theorem w87 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 87 :=
  witness 87 261 (by norm_num) (by decide +kernel)
theorem w88 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 88 :=
  witness 88 352 (by norm_num) (by decide +kernel)
theorem w89 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 89 :=
  witness 89 89 (by norm_num) (by decide +kernel)
theorem w90 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 90 :=
  witness_mul 90 405 176 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w91 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 91 :=
  witness 91 637 (by norm_num) (by decide +kernel)
theorem w92 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 92 :=
  witness 92 736 (by norm_num) (by decide +kernel)
theorem w93 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 93 :=
  witness 93 93 (by norm_num) (by decide +kernel)
theorem w94 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 94 :=
  witness 94 1504 (by norm_num) (by decide +kernel)
theorem w95 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 95 :=
  witness 95 475 (by norm_num) (by decide +kernel)
theorem w96 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 96 :=
  witness_mul 96 256 219 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w97 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 97 :=
  witness 97 97 (by norm_num) (by decide +kernel)
theorem w98 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 98 :=
  witness 98 98 (by norm_num) (by decide +kernel)
theorem w99 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 99 :=
  witness 99 297 (by norm_num) (by decide +kernel)
theorem w100 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 100 :=
  witness 100 100 (by norm_num) (by decide +kernel)
theorem w101 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 101 :=
  witness 101 101 (by norm_num) (by decide +kernel)
theorem w102 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 102 :=
  witness_mul 102 891 272 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w103 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 103 :=
  witness 103 103 (by norm_num) (by decide +kernel)
theorem w104 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 104 :=
  witness 104 208 (by norm_num) (by decide +kernel)
theorem w105 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 105 :=
  witness 105 315 (by norm_num) (by decide +kernel)
theorem w106 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 106 :=
  witness 106 212 (by norm_num) (by decide +kernel)
theorem w107 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 107 :=
  witness 107 107 (by norm_num) (by decide +kernel)
theorem w108 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 108 :=
  witness_mul 108 81 176 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w109 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 109 :=
  witness 109 109 (by norm_num) (by decide +kernel)
theorem w110 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 110 :=
  witness 110 880 (by norm_num) (by decide +kernel)
theorem w111 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 111 :=
  witness 111 111 (by norm_num) (by decide +kernel)
theorem w112 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 112 :=
  witness 112 896 (by norm_num) (by decide +kernel)
theorem w113 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 113 :=
  witness 113 113 (by norm_num) (by decide +kernel)
theorem w114 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 114 :=
  witness 114 1368 (by norm_num) (by decide +kernel)
theorem w115 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 115 :=
  witness 115 115 (by norm_num) (by decide +kernel)
theorem w116 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 116 :=
  witness 116 232 (by norm_num) (by decide +kernel)
theorem w117 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 117 :=
  witness 117 702 (by norm_num) (by decide +kernel)
theorem w118 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 118 :=
  witness 118 472 (by norm_num) (by decide +kernel)
theorem w119 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 119 :=
  witness 119 119 (by norm_num) (by decide +kernel)
theorem w120 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 120 :=
  witness 120 720 (by norm_num) (by decide +kernel)
theorem w121 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 121 :=
  witness 121 121 (by norm_num) (by decide +kernel)
theorem w122 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 122 :=
  witness 122 244 (by norm_num) (by decide +kernel)
theorem w123 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 123 :=
  witness 123 369 (by norm_num) (by decide +kernel)
theorem w124 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 124 :=
  witness_mul 124 128 31 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w125 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 125 :=
  witness 125 125 (by norm_num) (by decide +kernel)
theorem w126 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 126 :=
  witness 126 1008 (by norm_num) (by decide +kernel)
theorem w127 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 127 :=
  witness 127 127 (by norm_num) (by decide +kernel)
theorem w128 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 128 :=
  witness 128 128 (by norm_num) (by decide +kernel)
theorem w129 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 129 :=
  witness 129 129 (by norm_num) (by decide +kernel)
theorem w130 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 130 :=
  witness_mul 130 96 65 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w131 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 131 :=
  witness 131 131 (by norm_num) (by decide +kernel)
theorem w132 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 132 :=
  witness 132 1584 (by norm_num) (by decide +kernel)
theorem w133 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 133 :=
  witness 133 133 (by norm_num) (by decide +kernel)
theorem w134 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 134 :=
  witness 134 536 (by norm_num) (by decide +kernel)
theorem w135 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 135 :=
  witness 135 405 (by norm_num) (by decide +kernel)
theorem w136 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 136 :=
  witness 136 272 (by norm_num) (by decide +kernel)
theorem w137 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 137 :=
  witness 137 137 (by norm_num) (by decide +kernel)
theorem w138 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 138 :=
  witness_mul 138 144 23 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w139 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 139 :=
  witness 139 139 (by norm_num) (by decide +kernel)
theorem w140 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 140 :=
  witness 140 2240 (by norm_num) (by decide +kernel)
theorem w141 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 141 :=
  witness 141 423 (by norm_num) (by decide +kernel)
theorem w142 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 142 :=
  witness 142 1136 (by norm_num) (by decide +kernel)
theorem w143 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 143 :=
  witness 143 143 (by norm_num) (by decide +kernel)
theorem w144 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 144 :=
  witness 144 144 (by norm_num) (by decide +kernel)
theorem w145 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 145 :=
  witness 145 725 (by norm_num) (by decide +kernel)
theorem w146 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 146 :=
  witness 146 292 (by norm_num) (by decide +kernel)
theorem w147 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 147 :=
  witness 147 441 (by norm_num) (by decide +kernel)
theorem w148 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 148 :=
  witness 148 296 (by norm_num) (by decide +kernel)
theorem w149 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 149 :=
  witness 149 149 (by norm_num) (by decide +kernel)
theorem w150 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 150 :=
  witness 150 450 (by norm_num) (by decide +kernel)
theorem w151 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 151 :=
  witness 151 151 (by norm_num) (by decide +kernel)
theorem w152 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 152 :=
  witness 152 608 (by norm_num) (by decide +kernel)
theorem w153 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 153 :=
  witness 153 1377 (by norm_num) (by decide +kernel)
theorem w154 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 154 :=
  witness_mul 154 64 77 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w155 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 155 :=
  witness 155 155 (by norm_num) (by decide +kernel)
theorem w156 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 156 :=
  witness_mul 156 36 169 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w157 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 157 :=
  witness 157 157 (by norm_num) (by decide +kernel)
theorem w158 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 158 :=
  witness_mul 158 32 79 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w159 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 159 :=
  witness_mul 159 81 53 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w160 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 160 :=
  witness 160 320 (by norm_num) (by decide +kernel)
theorem w161 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 161 :=
  witness 161 161 (by norm_num) (by decide +kernel)
theorem w162 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 162 :=
  witness 162 1944 (by norm_num) (by decide +kernel)
theorem w163 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 163 :=
  witness 163 163 (by norm_num) (by decide +kernel)
theorem w164 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 164 :=
  witness 164 328 (by norm_num) (by decide +kernel)
theorem w165 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 165 :=
  witness_mul 165 54 275 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w166 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 166 :=
  witness 166 664 (by norm_num) (by decide +kernel)
theorem w167 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 167 :=
  witness 167 167 (by norm_num) (by decide +kernel)
theorem w168 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 168 :=
  witness_mul 168 441 208 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w169 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 169 :=
  witness 169 169 (by norm_num) (by decide +kernel)
theorem w170 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 170 :=
  witness_mul 170 96 85 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w171 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 171 :=
  witness 171 171 (by norm_num) (by decide +kernel)
theorem w172 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 172 :=
  witness 172 688 (by norm_num) (by decide +kernel)
theorem w173 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 173 :=
  witness 173 173 (by norm_num) (by decide +kernel)
theorem w174 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 174 :=
  witness 174 1044 (by norm_num) (by decide +kernel)
theorem w175 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 175 :=
  witness 175 175 (by norm_num) (by decide +kernel)
theorem w176 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 176 :=
  witness 176 704 (by norm_num) (by decide +kernel)
theorem w177 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 177 :=
  witness 177 531 (by norm_num) (by decide +kernel)
theorem w178 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 178 :=
  witness 178 356 (by norm_num) (by decide +kernel)
theorem w179 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 179 :=
  witness 179 179 (by norm_num) (by decide +kernel)
theorem w180 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 180 :=
  witness_mul 180 243 160 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w181 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 181 :=
  witness 181 181 (by norm_num) (by decide +kernel)
theorem w182 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 182 :=
  witness_mul 182 245 104 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w183 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 183 :=
  witness 183 183 (by norm_num) (by decide +kernel)
theorem w184 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 184 :=
  witness 184 1472 (by norm_num) (by decide +kernel)
theorem w185 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 185 :=
  witness 185 185 (by norm_num) (by decide +kernel)
theorem w186 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 186 :=
  witness_mul 186 256 93 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w187 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 187 :=
  witness 187 187 (by norm_num) (by decide +kernel)
theorem w188 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 188 :=
  witness_mul 188 64 47 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w189 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 189 :=
  witness 189 189 (by norm_num) (by decide +kernel)
theorem w190 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 190 :=
  witness_mul 190 96 475 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w191 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 191 :=
  witness 191 191 (by norm_num) (by decide +kernel)
theorem w192 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 192 :=
  witness 192 768 (by norm_num) (by decide +kernel)
theorem w193 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 193 :=
  witness 193 193 (by norm_num) (by decide +kernel)
theorem w194 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 194 :=
  witness 194 388 (by norm_num) (by decide +kernel)
theorem w195 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 195 :=
  witness_mul 195 405 286 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w196 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 196 :=
  witness 196 1960 (by norm_num) (by decide +kernel)
theorem w197 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 197 :=
  witness 197 197 (by norm_num) (by decide +kernel)
theorem w198 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 198 :=
  witness_mul 198 64 297 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w199 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 199 :=
  witness 199 199 (by norm_num) (by decide +kernel)
theorem w200 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 200 :=
  witness 200 2400 (by norm_num) (by decide +kernel)
theorem w201 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 201 :=
  witness 201 201 (by norm_num) (by decide +kernel)
theorem w202 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 202 :=
  witness 202 404 (by norm_num) (by decide +kernel)
theorem w203 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 203 :=
  witness 203 203 (by norm_num) (by decide +kernel)
theorem w204 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 204 :=
  witness_mul 204 81 136 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w205 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 205 :=
  witness 205 205 (by norm_num) (by decide +kernel)
theorem w206 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 206 :=
  witness 206 1648 (by norm_num) (by decide +kernel)
theorem w207 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 207 :=
  witness 207 621 (by norm_num) (by decide +kernel)
theorem w208 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 208 :=
  witness 208 416 (by norm_num) (by decide +kernel)
theorem w209 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 209 :=
  witness 209 209 (by norm_num) (by decide +kernel)
theorem w210 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 210 :=
  witness_mul 210 4725 5632 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w211 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 211 :=
  witness 211 211 (by norm_num) (by decide +kernel)
theorem w212 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 212 :=
  witness 212 424 (by norm_num) (by decide +kernel)
theorem w213 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 213 :=
  witness 213 1917 (by norm_num) (by decide +kernel)
theorem w214 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 214 :=
  witness 214 856 (by norm_num) (by decide +kernel)
theorem w215 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 215 :=
  witness 215 215 (by norm_num) (by decide +kernel)
theorem w216 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 216 :=
  witness 216 648 (by norm_num) (by decide +kernel)
theorem w217 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 217 :=
  witness 217 217 (by norm_num) (by decide +kernel)
theorem w218 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 218 :=
  witness 218 436 (by norm_num) (by decide +kernel)
theorem w219 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 219 :=
  witness 219 219 (by norm_num) (by decide +kernel)
theorem w220 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 220 :=
  witness 220 1760 (by norm_num) (by decide +kernel)
theorem w221 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 221 :=
  witness 221 221 (by norm_num) (by decide +kernel)
theorem w222 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 222 :=
  witness 222 1776 (by norm_num) (by decide +kernel)
theorem w223 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 223 :=
  witness 223 223 (by norm_num) (by decide +kernel)
theorem w224 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 224 :=
  witness 224 1568 (by norm_num) (by decide +kernel)
theorem w225 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 225 :=
  witness 225 225 (by norm_num) (by decide +kernel)
theorem w226 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 226 :=
  witness 226 452 (by norm_num) (by decide +kernel)
theorem w227 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 227 :=
  witness 227 227 (by norm_num) (by decide +kernel)
theorem w228 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 228 :=
  witness_mul 228 64 57 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w229 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 229 :=
  witness 229 229 (by norm_num) (by decide +kernel)
theorem w230 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 230 :=
  witness_mul 230 32 115 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w231 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 231 :=
  witness 231 693 (by norm_num) (by decide +kernel)
theorem w232 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 232 :=
  witness 232 464 (by norm_num) (by decide +kernel)
theorem w233 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 233 :=
  witness 233 233 (by norm_num) (by decide +kernel)
theorem w234 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 234 :=
  witness_mul 234 405 104 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w235 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 235 :=
  witness 235 235 (by norm_num) (by decide +kernel)
theorem w236 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 236 :=
  witness 236 944 (by norm_num) (by decide +kernel)
theorem w237 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 237 :=
  witness 237 237 (by norm_num) (by decide +kernel)
theorem w238 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 238 :=
  witness_mul 238 49 68 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w239 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 239 :=
  witness 239 239 (by norm_num) (by decide +kernel)
theorem w240 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 240 :=
  witness_mul 240 81 160 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w241 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 241 :=
  witness 241 241 (by norm_num) (by decide +kernel)
theorem w242 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 242 :=
  witness 242 242 (by norm_num) (by decide +kernel)
theorem w243 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 243 :=
  witness 243 243 (by norm_num) (by decide +kernel)
theorem w244 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 244 :=
  witness 244 488 (by norm_num) (by decide +kernel)
theorem w245 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 245 :=
  witness 245 245 (by norm_num) (by decide +kernel)
theorem w246 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 246 :=
  witness 246 1476 (by norm_num) (by decide +kernel)
theorem w247 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 247 :=
  witness 247 247 (by norm_num) (by decide +kernel)
theorem w248 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 248 :=
  witness_mul 248 256 31 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w249 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 249 :=
  witness 249 747 (by norm_num) (by decide +kernel)
theorem w250 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 250 :=
  witness_mul 250 96 125 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w251 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 251 :=
  witness 251 251 (by norm_num) (by decide +kernel)
theorem w252 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 252 :=
  witness_mul 252 896 891 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w253 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 253 :=
  witness 253 253 (by norm_num) (by decide +kernel)
theorem w254 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 254 :=
  witness_mul 254 256 127 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w255 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 255 :=
  witness_mul 255 81 85 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w256 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 256 :=
  witness 256 256 (by norm_num) (by decide +kernel)
theorem w257 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 257 :=
  witness 257 257 (by norm_num) (by decide +kernel)
theorem w258 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 258 :=
  witness_mul 258 72 43 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w259 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 259 :=
  witness 259 259 (by norm_num) (by decide +kernel)
theorem w260 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 260 :=
  witness 260 1040 (by norm_num) (by decide +kernel)
theorem w261 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 261 :=
  witness 261 783 (by norm_num) (by decide +kernel)
theorem w262 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 262 :=
  witness 262 1048 (by norm_num) (by decide +kernel)
theorem w263 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 263 :=
  witness 263 263 (by norm_num) (by decide +kernel)
theorem w264 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 264 :=
  witness_mul 264 576 143 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w265 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 265 :=
  witness 265 265 (by norm_num) (by decide +kernel)
theorem w266 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 266 :=
  witness_mul 266 64 133 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w267 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 267 :=
  witness 267 2403 (by norm_num) (by decide +kernel)
theorem w268 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 268 :=
  witness 268 1072 (by norm_num) (by decide +kernel)
theorem w269 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 269 :=
  witness 269 269 (by norm_num) (by decide +kernel)
theorem w270 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 270 :=
  witness 270 1620 (by norm_num) (by decide +kernel)
theorem w271 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 271 :=
  witness 271 271 (by norm_num) (by decide +kernel)
theorem w272 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 272 :=
  witness 272 544 (by norm_num) (by decide +kernel)
theorem w273 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 273 :=
  witness_mul 273 63 169 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w274 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 274 :=
  witness 274 548 (by norm_num) (by decide +kernel)
theorem w275 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 275 :=
  witness 275 275 (by norm_num) (by decide +kernel)
theorem w276 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 276 :=
  witness_mul 276 81 736 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w277 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 277 :=
  witness 277 277 (by norm_num) (by decide +kernel)
theorem w278 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 278 :=
  witness 278 1112 (by norm_num) (by decide +kernel)
theorem w279 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 279 :=
  witness 279 279 (by norm_num) (by decide +kernel)
theorem w280 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 280 :=
  witness_mul 280 512 105 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w281 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 281 :=
  witness 281 281 (by norm_num) (by decide +kernel)
theorem w282 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 282 :=
  witness_mul 282 81 1504 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w283 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 283 :=
  witness 283 283 (by norm_num) (by decide +kernel)
theorem w284 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 284 :=
  witness 284 2272 (by norm_num) (by decide +kernel)
theorem w285 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 285 :=
  witness 285 1425 (by norm_num) (by decide +kernel)
theorem w286 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 286 :=
  witness 286 2288 (by norm_num) (by decide +kernel)
theorem w287 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 287 :=
  witness 287 2009 (by norm_num) (by decide +kernel)
theorem w288 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 288 :=
  witness_mul 288 32 81 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w289 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 289 :=
  witness 289 289 (by norm_num) (by decide +kernel)
theorem w290 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 290 :=
  witness_mul 290 100 29 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w291 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 291 :=
  witness 291 291 (by norm_num) (by decide +kernel)
theorem w292 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 292 :=
  witness 292 584 (by norm_num) (by decide +kernel)
theorem w293 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 293 :=
  witness 293 293 (by norm_num) (by decide +kernel)
theorem w294 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 294 :=
  witness_mul 294 648 539 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w295 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 295 :=
  witness 295 1475 (by norm_num) (by decide +kernel)
theorem w296 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 296 :=
  witness 296 592 (by norm_num) (by decide +kernel)
theorem w297 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 297 :=
  witness_mul 297 243 22 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w298 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 298 :=
  witness 298 596 (by norm_num) (by decide +kernel)
theorem w299 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 299 :=
  witness 299 299 (by norm_num) (by decide +kernel)
theorem w300 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 300 :=
  witness 300 1200 (by norm_num) (by decide +kernel)
theorem w301 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 301 :=
  witness 301 301 (by norm_num) (by decide +kernel)
theorem w302 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 302 :=
  witness 302 2416 (by norm_num) (by decide +kernel)
theorem w303 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 303 :=
  witness 303 909 (by norm_num) (by decide +kernel)
theorem w304 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 304 :=
  witness 304 1216 (by norm_num) (by decide +kernel)
theorem w305 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 305 :=
  witness 305 305 (by norm_num) (by decide +kernel)
theorem w306 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 306 :=
  witness_mul 306 81 68 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w307 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 307 :=
  witness 307 307 (by norm_num) (by decide +kernel)
theorem w308 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 308 :=
  witness_mul 308 128 77 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w309 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 309 :=
  witness 309 309 (by norm_num) (by decide +kernel)
theorem w310 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 310 :=
  witness_mul 310 240 961 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w311 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 311 :=
  witness 311 311 (by norm_num) (by decide +kernel)
theorem w312 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 312 :=
  witness 312 2496 (by norm_num) (by decide +kernel)
theorem w313 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 313 :=
  witness 313 313 (by norm_num) (by decide +kernel)
theorem w314 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 314 :=
  witness 314 628 (by norm_num) (by decide +kernel)
theorem w315 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 315 :=
  witness_mul 315 81 70 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w316 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 316 :=
  witness_mul 316 64 79 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w317 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 317 :=
  witness 317 317 (by norm_num) (by decide +kernel)
theorem w318 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 318 :=
  witness_mul 318 81 212 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w319 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 319 :=
  witness 319 319 (by norm_num) (by decide +kernel)
theorem w320 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 320 :=
  witness_mul 320 512 15 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w321 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 321 :=
  witness_mul 321 81 107 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w322 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 322 :=
  witness_mul 322 128 161 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
theorem w323 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 323 :=
  witness 323 323 (by norm_num) (by decide +kernel)
theorem w324 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 324 :=
  witness 324 324 (by norm_num) (by decide +kernel)
theorem w325 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 325 :=
  witness 325 325 (by norm_num) (by decide +kernel)
theorem w326 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 326 :=
  witness 326 1304 (by norm_num) (by decide +kernel)
theorem w327 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 327 :=
  witness 327 327 (by norm_num) (by decide +kernel)
theorem w328 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 328 :=
  witness 328 656 (by norm_num) (by decide +kernel)
theorem w329 : ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 329 :=
  witness 329 329 (by norm_num) (by decide +kernel)

/-- Case 4: every n < 330 (explicit witnesses). -/
theorem case_small (n : ℕ) (hn : 0 < n) (hlt : n < 330) :
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = n := by
  interval_cases n
  · exact w1
  · exact w2
  · exact w3
  · exact w4
  · exact w5
  · exact w6
  · exact w7
  · exact w8
  · exact w9
  · exact w10
  · exact w11
  · exact w12
  · exact w13
  · exact w14
  · exact w15
  · exact w16
  · exact w17
  · exact w18
  · exact w19
  · exact w20
  · exact w21
  · exact w22
  · exact w23
  · exact w24
  · exact w25
  · exact w26
  · exact w27
  · exact w28
  · exact w29
  · exact w30
  · exact w31
  · exact w32
  · exact w33
  · exact w34
  · exact w35
  · exact w36
  · exact w37
  · exact w38
  · exact w39
  · exact w40
  · exact w41
  · exact w42
  · exact w43
  · exact w44
  · exact w45
  · exact w46
  · exact w47
  · exact w48
  · exact w49
  · exact w50
  · exact w51
  · exact w52
  · exact w53
  · exact w54
  · exact w55
  · exact w56
  · exact w57
  · exact w58
  · exact w59
  · exact w60
  · exact w61
  · exact w62
  · exact w63
  · exact w64
  · exact w65
  · exact w66
  · exact w67
  · exact w68
  · exact w69
  · exact w70
  · exact w71
  · exact w72
  · exact w73
  · exact w74
  · exact w75
  · exact w76
  · exact w77
  · exact w78
  · exact w79
  · exact w80
  · exact w81
  · exact w82
  · exact w83
  · exact w84
  · exact w85
  · exact w86
  · exact w87
  · exact w88
  · exact w89
  · exact w90
  · exact w91
  · exact w92
  · exact w93
  · exact w94
  · exact w95
  · exact w96
  · exact w97
  · exact w98
  · exact w99
  · exact w100
  · exact w101
  · exact w102
  · exact w103
  · exact w104
  · exact w105
  · exact w106
  · exact w107
  · exact w108
  · exact w109
  · exact w110
  · exact w111
  · exact w112
  · exact w113
  · exact w114
  · exact w115
  · exact w116
  · exact w117
  · exact w118
  · exact w119
  · exact w120
  · exact w121
  · exact w122
  · exact w123
  · exact w124
  · exact w125
  · exact w126
  · exact w127
  · exact w128
  · exact w129
  · exact w130
  · exact w131
  · exact w132
  · exact w133
  · exact w134
  · exact w135
  · exact w136
  · exact w137
  · exact w138
  · exact w139
  · exact w140
  · exact w141
  · exact w142
  · exact w143
  · exact w144
  · exact w145
  · exact w146
  · exact w147
  · exact w148
  · exact w149
  · exact w150
  · exact w151
  · exact w152
  · exact w153
  · exact w154
  · exact w155
  · exact w156
  · exact w157
  · exact w158
  · exact w159
  · exact w160
  · exact w161
  · exact w162
  · exact w163
  · exact w164
  · exact w165
  · exact w166
  · exact w167
  · exact w168
  · exact w169
  · exact w170
  · exact w171
  · exact w172
  · exact w173
  · exact w174
  · exact w175
  · exact w176
  · exact w177
  · exact w178
  · exact w179
  · exact w180
  · exact w181
  · exact w182
  · exact w183
  · exact w184
  · exact w185
  · exact w186
  · exact w187
  · exact w188
  · exact w189
  · exact w190
  · exact w191
  · exact w192
  · exact w193
  · exact w194
  · exact w195
  · exact w196
  · exact w197
  · exact w198
  · exact w199
  · exact w200
  · exact w201
  · exact w202
  · exact w203
  · exact w204
  · exact w205
  · exact w206
  · exact w207
  · exact w208
  · exact w209
  · exact w210
  · exact w211
  · exact w212
  · exact w213
  · exact w214
  · exact w215
  · exact w216
  · exact w217
  · exact w218
  · exact w219
  · exact w220
  · exact w221
  · exact w222
  · exact w223
  · exact w224
  · exact w225
  · exact w226
  · exact w227
  · exact w228
  · exact w229
  · exact w230
  · exact w231
  · exact w232
  · exact w233
  · exact w234
  · exact w235
  · exact w236
  · exact w237
  · exact w238
  · exact w239
  · exact w240
  · exact w241
  · exact w242
  · exact w243
  · exact w244
  · exact w245
  · exact w246
  · exact w247
  · exact w248
  · exact w249
  · exact w250
  · exact w251
  · exact w252
  · exact w253
  · exact w254
  · exact w255
  · exact w256
  · exact w257
  · exact w258
  · exact w259
  · exact w260
  · exact w261
  · exact w262
  · exact w263
  · exact w264
  · exact w265
  · exact w266
  · exact w267
  · exact w268
  · exact w269
  · exact w270
  · exact w271
  · exact w272
  · exact w273
  · exact w274
  · exact w275
  · exact w276
  · exact w277
  · exact w278
  · exact w279
  · exact w280
  · exact w281
  · exact w282
  · exact w283
  · exact w284
  · exact w285
  · exact w286
  · exact w287
  · exact w288
  · exact w289
  · exact w290
  · exact w291
  · exact w292
  · exact w293
  · exact w294
  · exact w295
  · exact w296
  · exact w297
  · exact w298
  · exact w299
  · exact w300
  · exact w301
  · exact w302
  · exact w303
  · exact w304
  · exact w305
  · exact w306
  · exact w307
  · exact w308
  · exact w309
  · exact w310
  · exact w311
  · exact w312
  · exact w313
  · exact w314
  · exact w315
  · exact w316
  · exact w317
  · exact w318
  · exact w319
  · exact w320
  · exact w321
  · exact w322
  · exact w323
  · exact w324
  · exact w325
  · exact w326
  · exact w327
  · exact w328
  · exact w329

end OMA.A162657Split
