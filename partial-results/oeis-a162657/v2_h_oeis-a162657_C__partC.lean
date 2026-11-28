import OMAStatements.S_oeis_a162657
import Mathlib

namespace OMA.A162657C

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


/-- Composition (split) lemma: witnesses for coprime-interacting blocks multiply. -/
theorem witness_compose (n1 n2 m1 m2 : ℕ) (h1 : 0 < m1) (h2 : 0 < m2)
    (hc : Nat.Coprime m1 m2) (hc1 : Nat.Coprime m1 (sg m2)) (hc2 : Nat.Coprime m2 (sg m1))
    (e1 : m1 / Nat.gcd m1 (sg m1) = n1) (e2 : m2 / Nat.gcd m2 (sg m2) = n2) :
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = n1 * n2 := by
  refine witness_mul _ m1 m2 hc h1 h2 ?_
  have g1 : Nat.gcd m1 (sg m1 * sg m2) = Nat.gcd m1 (sg m1) :=
    Nat.Coprime.gcd_mul_right_cancel_right _ hc1.symm
  have g2 : Nat.gcd m2 (sg m1 * sg m2) = Nat.gcd m2 (sg m2) :=
    Nat.Coprime.gcd_mul_left_cancel_right _ hc2.symm
  have g : Nat.gcd (m1 * m2) (sg m1 * sg m2) = Nat.gcd m1 (sg m1) * Nat.gcd m2 (sg m2) := by
    rw [Nat.gcd_comm, Nat.Coprime.gcd_mul _ hc, Nat.gcd_comm _ m1, Nat.gcd_comm _ m2, g1, g2]
  rw [g, Nat.mul_div_mul_comm (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _), e1, e2]

/-- Unconditional infinite family: n = 2 * p for every prime p. -/
theorem case_two_mul_prime (p : ℕ) (hp : p.Prime) :
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = 2 * p := by
  by_cases h2 : p = 2
  · subst h2; exact witness _ 4 (by norm_num) (by decide +kernel)
  by_cases h3 : p = 3
  · subst h3; exact witness _ 18 (by norm_num) (by decide +kernel)
  obtain ⟨v, t, ht, hpt⟩ := Nat.exists_eq_two_pow_mul_odd (n := p + 1) (by omega)
  have key := case_two_pow_mul_prime 1 v t p hp h2 hpt ht ?_
  · simpa using key
  intro hd
  obtain ⟨k, hk⟩ := hd
  have hx : 0 < 2 ^ v := by positivity
  have e : 2 ^ (1 + v + 1) = 4 * 2 ^ v := by rw [pow_succ, pow_add]; ring
  rw [e] at hk
  generalize 2 ^ v = x at *
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    by_contra hlt
    have : p = 4 := by omega
    subst this; exact absurd hp (by norm_num)
  obtain ⟨s, hs⟩ := ht
  subst hs
  rcases Nat.eq_zero_or_pos s with hs0 | hs0
  · subst hs0
    have hpx : x = p + 1 := by omega
    subst hpx
    have h3' : p ∣ 3 := by
      have : p ∣ p * k := Dvd.intro k rfl
      rw [← hk] at this
      have h4 : 4 * (p + 1) - 1 = p * 4 + 3 := by omega
      rw [h4] at this
      exact (Nat.dvd_add_right (Dvd.intro 4 rfl)).mp this
    have := Nat.le_of_dvd (by norm_num) h3'
    omega
  · have hp3 : 3 * x ≤ p + 1 := by nlinarith
    rcases k with _ | _ | k
    · omega
    · have : x * (2 * s + 1) = x * 4 := by omega
      have : 2 * s + 1 = 4 := Nat.eq_of_mul_eq_mul_left hx this
      omega
    · have h2p : 2 * p ≤ p * (k + 1 + 1) := by nlinarith
      omega

end OMA.A162657C
