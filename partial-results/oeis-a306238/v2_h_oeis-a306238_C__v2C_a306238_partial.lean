import OMAStatements.S_oeis_a306238
import Mathlib

namespace OMA.A306238C
open OMA.S_oeis_a306238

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

/-- Strengthened sufficient statement: an odd quotient at some j <= 2n forces a(n) prime. -/
theorem prime_of_exists_odd (n k : ℕ) (hn : 16 ≤ n) (h : IsLeastOddQuotient n k)
    (hex : ∃ j, 1 ≤ j ∧ j ≤ 2 * n ∧ Odd (n.factorial / j)) : Nat.Prime k := by
  obtain ⟨j, hj1, hj2, hj3⟩ := hex
  exact prime_of_le_two_mul n k hn h (le_trans (h.2.2 j hj1 hj3) hj2)

end OMA.A306238C
