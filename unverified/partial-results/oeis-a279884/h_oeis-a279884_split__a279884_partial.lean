import OMAStatements.S_oeis_a279884
import Mathlib

namespace OMA.A279884Split

open OMA.S_oeis_a279884

/-- Fermat witness chain: `h b N d x = x^(b^(2^d)) mod N`, balanced recursion. -/
def h (b N : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x ^ b % N
  | d + 1, x =>
    match h b N d x with
    | 0 => h b N d 0
    | y + 1 => h b N d (y + 1)

theorem h_succ (b N d x : ℕ) : h b N (d + 1) x = h b N d (h b N d x) := by
  rw [h]
  cases h b N d x <;> rfl

theorem h_modEq (b N : ℕ) : ∀ d x, h b N d x ≡ x ^ (b ^ (2 ^ d)) [MOD N]
  | 0, x => by
    simpa [h] using Nat.mod_modEq (x ^ b) N
  | d + 1, x => by
    have h1 := h_modEq b N d (h b N d x)
    have h2 := (h_modEq b N d x).pow (b ^ (2 ^ d))
    have h3 := h1.trans h2
    rw [← pow_mul, ← pow_add, ← two_mul, ← pow_succ'] at h3
    rw [h_succ]
    exact h3

/-- Base-3 Fermat test certificate of compositeness for `b^(2^d)+1`. -/
theorem notprime (b d : ℕ)
    (hh : 3 < b ^ (2 ^ d) + 1 ∧ h b (b ^ (2 ^ d) + 1) d 3 % (b ^ (2 ^ d) + 1) ≠ 1) :
    ¬ Nat.Prime (b ^ (2 ^ d) + 1) := by
  intro hp
  obtain ⟨h3, hg⟩ := hh
  have hc : Nat.Coprime 3 (b ^ (2 ^ d) + 1) :=
    (Nat.coprime_primes Nat.prime_three hp).2 (by omega)
  have h1 := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hp, Nat.add_sub_cancel] at h1
  have h2 := (h_modEq b (b ^ (2 ^ d) + 1) d 3).trans h1
  apply hg
  rw [h2]
  exact Nat.mod_eq_of_lt (by omega)

theorem notprime_dvd (N d : ℕ) (h : Nat.Prime d ∧ d ∣ N ∧ d ≠ N) : ¬ Nat.Prime N := by
  intro hp
  exact h.2.2 ((Nat.prime_dvd_prime_iff_eq h.1 hp).mp h.2.1)

/-- Step 1: reduction to `n + 1` a power of two. -/
theorem pow_two (n : ℕ) (hn : 1 ≤ n) (hp : Nat.Prime (f n)) :
    Nat.Prime n ∨ ∃ k, n + 1 = 2 ^ k := by
  unfold f at hp
  rcases Nat.even_or_odd n with he | ho
  · left
    have hodd : Odd (n - 1) := by
      obtain ⟨c, hc⟩ := he
      exact ⟨c - 1, by omega⟩
    have hev : Even ((n - 1) ^ (n + 1) + 1) := (hodd.pow).add_one
    have h2 := (Nat.Prime.even_iff hp).mp hev
    have h1 : (n - 1) ^ (n + 1) = 1 := by omega
    have h3 : n - 1 = 1 := by
      rcases Nat.pow_eq_one.mp h1 with h | h
      · exact h
      · omega
    have : n = 2 := by omega
    rw [this]; exact Nat.prime_two
  · right
    have hn3 : 3 ≤ n := by
      obtain ⟨c, hc⟩ := ho
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0
        have : n = 1 := by omega
        subst this
        exact absurd hp (by norm_num)
      · omega
    refine ⟨(n + 1).primeFactorsList.length, ?_⟩
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hq hqd
    by_contra hq2
    have hqodd : Odd q := hq.odd_of_ne_two hq2
    obtain ⟨m, hm⟩ := hqd
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; omega
      · exact h
    have hdvd : (n - 1) ^ m + 1 ∣ ((n - 1) ^ m) ^ q + 1 ^ q := hqodd.nat_add_dvd_pow_add_pow _ _
    rw [one_pow, ← pow_mul, mul_comm m q, ← hm] at hdvd
    rcases (Nat.dvd_prime hp).mp hdvd with h | h
    · have : 0 < (n - 1) ^ m := Nat.pow_pos (by omega)
      omega
    · have hlt : (n - 1) ^ m < (n - 1) ^ (n + 1) :=
        Nat.pow_lt_pow_right (by omega) (by
          rw [hm]
          have := hq.two_le
          nlinarith)
      omega

set_option exponentiation.threshold 5000 in
/-- Partial result: the conjecture holds except possibly for `n = 2^k - 1` with `k ≥ 13`. -/
theorem partial_main (n : ℕ) (hn : 1 ≤ n) (hp : Nat.Prime (f n)) :
    Nat.Prime n ∨ ∃ k, 13 ≤ k ∧ n + 1 = 2 ^ k := by
  rcases pow_two n hn hp with h | ⟨k, hk⟩
  · exact Or.inl h
  · by_cases hk12 : 13 ≤ k
    · exact Or.inr ⟨k, hk12, hk⟩
    · left
      have hklt : k < 13 := by omega
      interval_cases k
      · omega
      · have : n = 4095 := by omega
        subst this
        have hp' : Nat.Prime (4094 ^ 4096 + 1) := hp
        exact absurd hp' (notprime 4094 12 (by decide +kernel))
      · omega
      · have : n = 1 := by omega
        subst this; exact absurd hp (by norm_num [f])
      · have : n = 3 := by omega
        subst this; norm_num
      · have : n = 7 := by omega
        subst this; norm_num
      · have : n = 15 := by omega
        subst this
        have hp' : Nat.Prime (14 ^ 16 + 1) := hp
        exact absurd hp' (notprime_dvd _ 193 (by decide +kernel))
      · have : n = 31 := by omega
        subst this; norm_num
      · have : n = 63 := by omega
        subst this
        have hp' : Nat.Prime (62 ^ 64 + 1) := hp
        exact absurd hp' (notprime_dvd _ 257 (by decide +kernel))
      · have : n = 127 := by omega
        subst this; norm_num
      · have : n = 255 := by omega
        subst this
        have hp' : Nat.Prime (254 ^ 256 + 1) := hp
        exact absurd hp' (notprime 254 8 (by decide +kernel))
      · have : n = 511 := by omega
        subst this
        have hp' : Nat.Prime (510 ^ 512 + 1) := hp
        exact absurd hp' (notprime 510 9 (by decide +kernel))
      · have : n = 1023 := by omega
        subst this
        have hp' : Nat.Prime (1022 ^ 1024 + 1) := hp
        exact absurd hp' (notprime 1022 10 (by decide +kernel))
      · have : n = 2047 := by omega
        subst this
        have hp' : Nat.Prime (2046 ^ 2048 + 1) := hp
        exact absurd hp' (notprime_dvd _ 16515073 (by decide +kernel))

end OMA.A279884Split
