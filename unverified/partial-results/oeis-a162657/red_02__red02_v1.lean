import OMAStatements.S_oeis_a162657
import Mathlib

-- Reduction oeis-a162657.R1 of A162657 (every positive integer n is the denominator of sigma(m)/m)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Proved here (theorem repair, the one-prime repair): if n = p^a * u with p prime, p not dividing u,
--   and u is coprime to sigma(u) * sigma(p^e) where e = a + v_p(sigma(u)), then m = p^e * u works.
--   This covers n = 1, all prime powers, every n with gcd(n, sigma(n)) = 1, n = 2p, and about 76 percent
--   of all n up to 100000.
-- H1: the two-prime case n = p^a * q^b when the repair is obstructed at both primes
--   (18, 20, 45, 72, 96, 108, 117, ...; only 79 such n up to 100000).
-- H2: n with at least three distinct prime factors admitting no one-prime repair (30, 60, 66, 70, ...).

namespace OMA.R_oeis_a162657_R1

open Finset

def H1 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
    q ∣ ∑ d ∈ (p ^ (a + padicValNat p (∑ d ∈ (q ^ b).divisors, d))).divisors, d →
    p ∣ ∑ d ∈ (q ^ (b + padicValNat q (∑ d ∈ (p ^ a).divisors, d))).divisors, d →
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = p ^ a * q ^ b

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n.primeFactors.card →
    (∀ p a u : ℕ, p.Prime → ¬ p ∣ u → n = p ^ a * u →
      ¬ Nat.Coprime u ((∑ d ∈ u.divisors, d) *
        ∑ d ∈ (p ^ (a + padicValNat p (∑ d ∈ u.divisors, d))).divisors, d)) →
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = n

theorem den_eq (s m : ℕ) (hm : 0 < m) :
    (((s : ℕ) : ℚ) / (m : ℚ)).den = m / Nat.gcd m s := by
  have h : ((s : ℚ) / (m : ℚ)) = Rat.divInt (s : ℤ) (m : ℤ) := by
    rw [Rat.divInt_eq_div]; simp
  rw [h, Rat.den_divInt]
  simp [hm.ne', Int.gcd_natCast_natCast, Nat.gcd_comm]

/-- sigma(p^k) is prime to p. -/
theorem sigma_pp_coprime (p k : ℕ) (hp : p.Prime) :
    Nat.Coprime p (∑ d ∈ (p ^ k).divisors, d) := by
  rw [Nat.Prime.coprime_iff_not_dvd hp, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ']
  intro hd
  have h2 : p ∣ ∑ i ∈ range k, p ^ (i + 1) :=
    Finset.dvd_sum (fun i _ => Dvd.intro_left (p ^ i) rfl)
  have h3 : p ∣ p ^ 0 := (Nat.dvd_add_right h2).mp hd
  rw [pow_zero] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

/-- One-prime repair: for n = p^a * u, the number m = p^(a + v_p(sigma u)) * u is a witness as soon as
u is prime to sigma(u) * sigma(p^(a + v_p(sigma u))). -/
theorem repair (p a u : ℕ) (hp : p.Prime) (hpu : ¬ p ∣ u) (hu : 0 < u)
    (hc : Nat.Coprime u ((∑ d ∈ u.divisors, d) *
      ∑ d ∈ (p ^ (a + padicValNat p (∑ d ∈ u.divisors, d))).divisors, d)) :
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = p ^ a * u := by
  haveI := Fact.mk hp
  have hs0 : (∑ d ∈ u.divisors, d) ≠ 0 := by
    have : u ≤ ∑ d ∈ u.divisors, d :=
      Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors_self u hu.ne')
    omega
  have hnd := pow_succ_padicValNat_not_dvd (p := p) hs0
  obtain ⟨t, ht⟩ := pow_padicValNat_dvd (p := p) (n := ∑ d ∈ u.divisors, d)
  generalize padicValNat p (∑ d ∈ u.divisors, d) = v at hc hnd ht
  have hpt : ¬ p ∣ t := fun ⟨r, hr⟩ => hnd ⟨r, by rw [ht, hr, pow_succ, mul_assoc]⟩
  have hcpu : Nat.Coprime (p ^ (a + v)) u :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpu)
  have hm : 0 < p ^ (a + v) * u := Nat.mul_pos (pow_pos hp.pos _) hu
  refine ⟨p ^ (a + v) * u, hm, ?_⟩
  rw [den_eq _ _ hm, Nat.Coprime.sum_divisors_mul hcpu]
  have hcop : Nat.Coprime (p ^ a * u) ((∑ d ∈ (p ^ (a + v)).divisors, d) * t) := by
    apply Nat.Coprime.mul_left
    · exact Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (sigma_pp_coprime p _ hp)
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpt))
    · exact Nat.Coprime.mul_right hc.coprime_mul_left_right
        (Nat.Coprime.coprime_dvd_right (Dvd.intro_left (p ^ v) ht.symm) hc.coprime_mul_right_right)
  have e1 : p ^ (a + v) * u = p ^ v * (p ^ a * u) := by rw [pow_add]; ring
  have e2 : (∑ d ∈ (p ^ (a + v)).divisors, d) * (∑ d ∈ u.divisors, d)
      = p ^ v * ((∑ d ∈ (p ^ (a + v)).divisors, d) * t) := by rw [ht]; ring
  rw [e2, e1, Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hcop, mul_one]
  exact Nat.mul_div_cancel_left _ (pow_pos hp.pos _)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a162657.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n.primeFactors.card 3 with hlt | hge
  swap
  · by_cases hr : ∃ p a u : ℕ, p.Prime ∧ ¬ p ∣ u ∧ n = p ^ a * u ∧
        Nat.Coprime u ((∑ d ∈ u.divisors, d) *
          ∑ d ∈ (p ^ (a + padicValNat p (∑ d ∈ u.divisors, d))).divisors, d)
    · obtain ⟨p, a, u, hp, hpu, rfl, hc⟩ := hr
      exact repair p a u hp hpu (Nat.pos_of_mul_pos_left hn) hc
    · exact h2 n hge (fun p a u hp hpu hn' hc => hr ⟨p, a, u, hp, hpu, hn', hc⟩)
  have h012 : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by
    omega
  rcases h012 with h0 | h1' | h2'
  · rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h0
    have h1n : n = 1 := by omega
    subst h1n
    exact ⟨1, one_pos, by simp⟩
  · rw [← Nat.isPrimePow_iff_card_primeFactors_eq_one, isPrimePow_nat_iff] at h1'
    obtain ⟨p, k, hp, _, rfl⟩ := h1'
    have key := repair p k 1 hp (Nat.Prime.not_dvd_one hp) one_pos (Nat.coprime_one_left _)
    simp only [mul_one] at key
    exact key
  · obtain ⟨p, q, hne, hpq⟩ := Finset.card_eq_two.mp h2'
    have hpm : p ∈ n.primeFactors := by rw [hpq]; simp
    have hqm : q ∈ n.primeFactors := by rw [hpq]; simp
    have hp := (Nat.mem_primeFactors.mp hpm).1
    have hq := (Nat.mem_primeFactors.mp hqm).1
    have ha : 0 < n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp hn.ne' (Nat.mem_primeFactors.mp hpm).2.1
    have hb : 0 < n.factorization q :=
      Nat.Prime.factorization_pos_of_dvd hq hn.ne' (Nat.mem_primeFactors.mp hqm).2.1
    have hfac : n = p ^ n.factorization p * q ^ n.factorization q := by
      have e := Nat.factorization_prod_pow_eq_self hn.ne'
      rw [Nat.prod_factorization_eq_prod_primeFactors, hpq, Finset.prod_pair hne] at e
      exact e.symm
    generalize n.factorization p = a at ha hfac
    generalize n.factorization q = b at hb hfac
    subst hfac
    have hqp : ¬ q ∣ p ^ a := fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)).symm
    have hpq' : ¬ p ∣ q ^ b := fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
    by_cases c1 : q ∣ ∑ d ∈ (p ^ (a + padicValNat p (∑ d ∈ (q ^ b).divisors, d))).divisors, d
    · by_cases c2 : p ∣ ∑ d ∈ (q ^ (b + padicValNat q (∑ d ∈ (p ^ a).divisors, d))).divisors, d
      · exact h1 p q a b hp hq hne ha hb c1 c2
      · have key := repair q b (p ^ a) hq hqp (pow_pos hp.pos a)
          (Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (sigma_pp_coprime p a hp)
            ((Nat.Prime.coprime_iff_not_dvd hp).mpr c2)))
        rw [mul_comm] at key
        exact key
    · exact repair p a (q ^ b) hp hpq' (pow_pos hq.pos b)
        (Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (sigma_pp_coprime q b hq)
          ((Nat.Prime.coprime_iff_not_dvd hq).mpr c1)))

end OMA.R_oeis_a162657_R1
