import OMAStatements.S_oeis_a064097
import Mathlib

namespace OMA.A064097SafeV2A

open Real

theorem split_of_not_prime (n : ℕ) (hn : 1 < n) (hpr : ¬ n.Prime) :
    ∃ u k : ℕ, 1 < u ∧ 1 < k ∧ u < n ∧ k < n ∧ n = u * k := by
  obtain ⟨k, hk⟩ := Nat.minFac_dvd n
  have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hm1 : 1 < n.minFac := hmp.one_lt
  have hk1 : 1 < k := by
    rcases Nat.lt_or_ge 1 k with h' | h'
    · exact h'
    · exfalso
      interval_cases k
      · omega
      · apply hpr; rw [hk, mul_one]; exact hmp
  exact ⟨n.minFac, k, hm1, hk1, by nlinarith, by nlinarith, hk⟩

/-- `n ≤ 2 ^ a n` (lower bound) and `2 ^ a n ≤ n ^ 2` (unconditional weak upper bound,
i.e. `a n ≤ 2 log₂ n`). -/
theorem two_pow_bounds (a : ℕ → ℕ) (h1 : a 1 = 0)
    (hp : ∀ p : ℕ, p.Prime → a p = 1 + a (p - 1))
    (hm : ∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m) :
    ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ a n ∧ 2 ^ a n ≤ n ^ 2 := by
  have a2 : a 2 = 1 := by rw [hp 2 Nat.prime_two, h1]
  have a3 : a 3 = 2 := by rw [hp 3 Nat.prime_three, a2]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_or_lt_of_le hn with h | h
    · rw [← h, h1]; norm_num
    · by_cases hpr : n.Prime
      · rcases Nat.lt_or_ge 3 n with h3 | h3
        · have hodd : n % 2 = 1 := by
            rcases hpr.eq_two_or_odd with h' | h'
            · omega
            · exact h'
          obtain ⟨m, hmn⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
          have hm2 : 1 < m := by omega
          have e : a n = 2 + a m := by
            rw [hp n hpr, show n - 1 = 2 * m by omega, hm 2 m (by norm_num) hm2, a2]; ring
          obtain ⟨l, u⟩ := ih m (by omega) (by omega)
          rw [e, pow_add]
          constructor
          · omega
          · rw [hmn]; nlinarith
        · have : n = 2 ∨ n = 3 := by omega
          rcases this with h' | h'
          · rw [h', a2]; norm_num
          · rw [h', a3]; norm_num
      · obtain ⟨u, k, hu, hk, hun, hkn, e⟩ := split_of_not_prime n h hpr
        obtain ⟨l1, u1⟩ := ih u hun (by omega)
        obtain ⟨l2, u2⟩ := ih k hkn (by omega)
        have e3 : a n = a u + a k := by rw [e]; exact hm _ _ hu hk
        rw [e3, pow_add]
        constructor
        · calc n = u * k := e
            _ ≤ _ := Nat.mul_le_mul l1 l2
        · calc 2 ^ a u * 2 ^ a k ≤ u ^ 2 * k ^ 2 := Nat.mul_le_mul u1 u2
            _ = n ^ 2 := by rw [e]; ring

theorem lower (a : ℕ → ℕ) (h1 : a 1 = 0)
    (hp : ∀ p : ℕ, p.Prime → a p = 1 + a (p - 1))
    (hm : ∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m) :
    ∀ n : ℕ, 1 < n → Nat.log 2 n ≤ a n := by
  intro n hn
  have h := (two_pow_bounds a h1 hp hm n (by omega)).1
  calc Nat.log 2 n ≤ Nat.log 2 (2 ^ a n) := Nat.log_mono_right h
    _ = a n := Nat.log_pow (by norm_num) _

/-- Strengthened upper bound `a n ≤ (5/2) log n - 27/100` for all `n > 1`, assuming it only at
safe primes (primes `p > 3` with `(p - 1) / 2` prime). -/
theorem upper_of_safe (a : ℕ → ℕ) (h1 : a 1 = 0)
    (hp : ∀ p : ℕ, p.Prime → a p = 1 + a (p - 1))
    (hm : ∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m)
    (H : ∀ p : ℕ, p.Prime → ((p - 1) / 2).Prime → 3 < p →
      (a p : ℝ) ≤ 5 / 2 * log p - 27 / 100) :
    ∀ n : ℕ, 1 < n → (a n : ℝ) ≤ 5 / 2 * log n - 27 / 100 := by
  have hl2 : (0.693 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
  have a2 : a 2 = 1 := by rw [hp 2 Nat.prime_two, h1]
  have a3 : a 3 = 2 := by rw [hp 3 Nat.prime_three, a2]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hpr : n.Prime
    · rcases Nat.lt_or_ge 3 n with h3 | h3
      · have hodd : n % 2 = 1 := by
          rcases hpr.eq_two_or_odd with h' | h'
          · omega
          · exact h'
        obtain ⟨m, hmn⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
        have hm2 : 1 < m := by omega
        by_cases hmp : m.Prime
        · exact H n hpr (by rw [show (n - 1) / 2 = m by omega]; exact hmp) h3
        · obtain ⟨u, k, hu, hk, hun, hkn, e⟩ := split_of_not_prime m hm2 hmp
          have e1 := ih u (by omega) hu
          have e2 := ih k (by omega) hk
          have ea : a n = 2 + (a u + a k) := by
            rw [hp n hpr, show n - 1 = 2 * m by omega, hm 2 m (by norm_num) hm2, a2, e,
              hm u k hu hk]; ring
          have hu0 : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
          have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          have hlog : log 2 + (log u + log k) ≤ log n := by
            rw [← Real.log_mul hu0.ne' hk0.ne', ← Real.log_mul (by norm_num) (by positivity)]
            apply Real.log_le_log (by positivity)
            rw [hmn, e]; push_cast; linarith
          rw [ea]; push_cast; linarith
      · have : n = 2 ∨ n = 3 := by omega
        rcases this with h | h
        · rw [h, a2]; push_cast; linarith
        · rw [h, a3]
          have h9 : log (9 : ℝ) = 2 * log 3 := by
            have : (9 : ℝ) = 3 ^ 2 := by norm_num
            rw [this, Real.log_pow]; norm_num
          have h8 : log (8 : ℝ) = 3 * log 2 := by
            have : (8 : ℝ) = 2 ^ 3 := by norm_num
            rw [this, Real.log_pow]; norm_num
          have h89 : log (8 : ℝ) ≤ log 9 := Real.log_le_log (by norm_num) (by norm_num)
          push_cast; linarith
    · obtain ⟨u, k, hu, hk, hun, hkn, e⟩ := split_of_not_prime n hn hpr
      have e1 := ih u hun hu
      have e2 := ih k hkn hk
      have e3 : a n = a u + a k := by rw [e]; exact hm _ _ hu hk
      have e4 : log (n : ℝ) = log (u : ℝ) + log (k : ℝ) := by
        rw [e]; push_cast
        exact Real.log_mul (by positivity) (by positivity)
      rw [e3, e4]; push_cast; linarith

/-- `main` reduced to the (slightly strengthened) upper bound at safe primes only. -/
theorem main_of_safe :
    ∀ a : ℕ → ℕ, a 1 = 0 → (∀ p : ℕ, p.Prime → a p = 1 + a (p - 1)) →
      (∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m) →
      (∀ p : ℕ, p.Prime → ((p - 1) / 2).Prime → 3 < p →
        (a p : ℝ) ≤ 5 / 2 * log p - 27 / 100) →
      ∀ n : ℕ, 1 < n → Nat.log 2 n ≤ a n ∧ (a n : ℝ) < 5 / 2 * log n :=
  fun a h1 hp hm H n hn =>
    ⟨lower a h1 hp hm n hn, by have := upper_of_safe a h1 hp hm H n hn; linarith⟩

end OMA.A064097SafeV2A
