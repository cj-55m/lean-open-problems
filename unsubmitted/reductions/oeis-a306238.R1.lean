import OMAStatements.S_oeis_a306238
import Mathlib

/-!
A306238 (a(n) = least k >= 1 with floor(n!/k) odd; conjecture: a(n) is prime for n > 1).

What is proved here (inside main):
* the conjecture for 2 <= n <= 30 (kernel computation of a(n));
* for n >= 16, every non-prime j with 1 <= j <= 2n satisfies 2j | n!, so floor(n!/j) is even;
  hence a least k with k <= 2n is automatically prime;
* for a prime p > n >= 2, floor(n!/p) is odd as soon as the residue n! mod p is odd.

What is left:
* H1 (the core): for n >= 31 some prime p > n lying below twice the next prime after n has an
  odd residue n! mod p.  This is a statement about residues of n! modulo primes only; the
  minimality in the definition of a(n) and all composite candidates are gone.
* H2 (elementary lemma): for n >= 31, composite j strictly between 2n and twice the next prime
  after n have floor(n!/j) even.  This widens the composite-free zone from 2n to 2q, which is
  best possible since j = 2q can have an odd quotient.
-/

namespace OMA.R_oeis_a306238_R1
open OMA.S_oeis_a306238 (IsLeastOddQuotient)

/-- For every n >= 31 there is a prime p > n, smaller than twice every prime exceeding n,
such that the residue of n! modulo p is odd. -/
def H1 : Prop :=
  ∀ n : ℕ, 31 ≤ n → ∃ p : ℕ, p.Prime ∧ n < p ∧ Odd (n.factorial % p) ∧
    ∀ q : ℕ, q.Prime → n < q → p < 2 * q

/-- For n >= 31, a non-prime j with 2n < j that is smaller than twice every prime exceeding n
has an even quotient floor(n!/j). -/
def H2 : Prop :=
  ∀ n j : ℕ, 31 ≤ n → 2 * n < j → ¬ j.Prime →
    (∀ q : ℕ, q.Prime → n < q → j < 2 * q) → Even (n.factorial / j)


theorem mul_dvd_fact (x y n : ℕ) (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ n) :
    x * y ∣ n.factorial := by
  refine Dvd.dvd.trans ?_ (Nat.factorial_dvd_factorial hy)
  obtain ⟨m, rfl⟩ : ∃ m, y = m + 1 := ⟨y - 1, by omega⟩
  rw [Nat.factorial_succ, mul_comm x]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial (by omega) (by omega))

theorem even_of_two_mul_dvd (N j : ℕ) (hj : 1 ≤ j) (h : 2 * j ∣ N) : Even (N / j) := by
  obtain ⟨c, hc⟩ := h
  rw [hc, mul_comm 2 j, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  exact even_two_mul c

/-- For n >= 16, every non-prime j with 1 <= j <= 2n has n!/j even. -/
theorem even_div_of_not_prime (n j : ℕ) (hn : 16 ≤ n) (hj1 : 1 ≤ j) (hj : j ≤ 2 * n)
    (hp : ¬ Nat.Prime j) : Even (n.factorial / j) := by
  apply even_of_two_mul_dvd _ _ hj1
  rcases Nat.lt_or_ge j 2 with h1 | h2
  · have : j = 1 := by omega
    subst this
    exact Nat.dvd_factorial (by omega) (by omega)
  have ha2 : 2 ≤ j.minFac := (Nat.minFac_prime (by omega)).two_le
  have hsq : j.minFac ^ 2 ≤ j := Nat.minFac_sq_le_self (by omega) hp
  obtain ⟨b, hb⟩ := Nat.minFac_dvd j
  generalize j.minFac = a at ha2 hsq hb
  subst hb
  have hab : a ≤ b := by nlinarith
  have hbn : b ≤ n := by nlinarith
  rcases lt_trichotomy (2 * a) b with h | h | h
  · have := mul_dvd_fact (2 * a) b n (by omega) h hbn
    rwa [mul_assoc] at this
  · subst h
    have h4 : 4 * a ≤ n := by
      by_contra hc
      have : n < 4 * a := by omega
      nlinarith
    have := mul_dvd_fact a (4 * a) n (by omega) (by omega) h4
    have e : 2 * (a * (2 * a)) = a * (4 * a) := by ring
    rwa [e]
  · have h2a : 2 * a ≤ n := by
      by_contra hc
      have : n < 2 * a := by omega
      nlinarith
    have := mul_dvd_fact b (2 * a) n (by omega) h h2a
    have e : 2 * (a * b) = b * (2 * a) := by ring
    rwa [e]

/-- Split: for n >= 16, if the least k is at most 2n then it is prime (and exceeds n). -/
theorem prime_of_le_two_mul (n k : ℕ) (hn : 16 ≤ n) (h : IsLeastOddQuotient n k)
    (hk : k ≤ 2 * n) : Nat.Prime k := by
  by_contra hp
  exact (Nat.not_even_iff_odd.mpr h.2.1) (even_div_of_not_prime n k hn h.1 hk hp)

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

/-- For n >= 2 and any p, an odd residue n! mod p forces an odd quotient n!/p. -/
theorem odd_div_of_odd_mod (n p : ℕ) (hn : 2 ≤ n) (hodd : Odd (n.factorial % p)) :
    Odd (n.factorial / p) := by
  have hE : Even n.factorial := even_iff_two_dvd.mpr (Nat.dvd_factorial (by norm_num) hn)
  by_contra hne
  rw [Nat.not_odd_iff_even] at hne
  have h := Nat.div_add_mod n.factorial p
  have h2 : Odd (p * (n.factorial / p) + n.factorial % p) := Even.add_odd (hne.mul_left p) hodd
  rw [h] at h2
  exact (Nat.not_odd_iff_even.mpr hE) h2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306238.main := by
  intro h1 h2 n k hn h
  rcases Nat.lt_or_ge n 31 with hlt | hge
  · exact main_le_30 n k hn (by omega) h
  obtain ⟨p, hp, hnp, hodd, hz⟩ := h1 n hge
  have hkp : k ≤ p := h.2.2 p hp.one_lt.le (odd_div_of_odd_mod n p (by omega) hodd)
  rcases Nat.lt_or_ge (2 * n) k with hbig | hsmall
  · by_contra hnp'
    have hev : Even (n.factorial / k) :=
      h2 n k hge hbig hnp' (fun q hq hnq => lt_of_le_of_lt hkp (hz q hq hnq))
    exact (Nat.not_even_iff_odd.mpr h.2.1) hev
  · exact prime_of_le_two_mul n k (by omega) h hsmall

end OMA.R_oeis_a306238_R1
