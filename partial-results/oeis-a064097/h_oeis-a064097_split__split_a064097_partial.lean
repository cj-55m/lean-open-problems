import OMAStatements.S_oeis_a064097
import Mathlib

namespace OMA.A064097Split

open Real

/-- Key lemma for the lower bound: `n ≤ 2 ^ a n`. -/
theorem le_two_pow (a : ℕ → ℕ) (h1 : a 1 = 0)
    (hp : ∀ p : ℕ, p.Prime → a p = 1 + a (p - 1))
    (hm : ∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m) :
    ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_or_lt_of_le hn with h | h
    · rw [← h, h1]; norm_num
    · by_cases hpr : n.Prime
      · have h2 := ih (n - 1) (by omega) (by omega)
        rw [hp n hpr, pow_add]
        have : 1 ≤ 2 ^ a (n - 1) := Nat.one_le_two_pow
        omega
      · have hne : n ≠ 1 := by omega
        have hmf : n.minFac ∣ n := Nat.minFac_dvd n
        obtain ⟨k, hk⟩ := hmf
        have hmp : n.minFac.Prime := Nat.minFac_prime hne
        have hm1 : 1 < n.minFac := hmp.one_lt
        have hk1 : 1 < k := by
          rcases Nat.lt_or_ge 1 k with h' | h'
          · exact h'
          · exfalso
            interval_cases k
            · omega
            · apply hpr; rw [hk, mul_one]; exact hmp
        have hlt1 : n.minFac < n := by nlinarith
        have hlt2 : k < n := by nlinarith
        have e1 := ih _ hlt1 (by omega)
        have e2 := ih _ hlt2 (by omega)
        have e3 : a n = a n.minFac + a k := by
          conv_lhs => rw [hk]
          exact hm _ _ hm1 hk1
        rw [e3, pow_add]
        calc n = n.minFac * k := hk
          _ ≤ _ := Nat.mul_le_mul e1 e2

/-- The lower bound half of `main`, fully proved. -/
theorem lower (a : ℕ → ℕ) (h1 : a 1 = 0)
    (hp : ∀ p : ℕ, p.Prime → a p = 1 + a (p - 1))
    (hm : ∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m) :
    ∀ n : ℕ, 1 < n → Nat.log 2 n ≤ a n := by
  intro n hn
  have h := le_two_pow a h1 hp hm n (by omega)
  calc Nat.log 2 n ≤ Nat.log 2 (2 ^ a n) := Nat.log_mono_right h
    _ = a n := Nat.log_pow (by norm_num) _

/-- The upper bound for all `n > 1` follows from the upper bound for primes `p ≡ 3 (mod 4)`. -/
theorem upper_of_primes (a : ℕ → ℕ) (h1 : a 1 = 0)
    (hp : ∀ p : ℕ, p.Prime → a p = 1 + a (p - 1))
    (hm : ∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m)
    (H : ∀ p : ℕ, p.Prime → p % 4 = 3 → 3 < p → (a p : ℝ) < 5 / 2 * log p) :
    ∀ n : ℕ, 1 < n → (a n : ℝ) < 5 / 2 * log n := by
  have hl2 : (0.69 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
  have a2 : a 2 = 1 := by rw [hp 2 Nat.prime_two, h1]
  have a3 : a 3 = 2 := by rw [hp 3 Nat.prime_three, a2]
  have a4 : a 4 = 2 := by
    have := hm 2 2 (by norm_num) (by norm_num)
    norm_num at this; rw [this, a2]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hpr : n.Prime
    · rcases Nat.lt_or_ge 3 n with h3 | h3
      · have hodd : n % 2 = 1 := by
          rcases hpr.eq_two_or_odd with h | h
          · omega
          · exact h
        by_cases h4 : n % 4 = 3
        · exact H n hpr h4 h3
        · -- n = 4 k + 1, k ≥ 1
          obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
          have hk1 : 1 ≤ k := by omega
          have hnk : n - 1 = 4 * k := by omega
          have hlog : log (4 * (k : ℝ)) ≤ log n := by
            apply Real.log_le_log
            · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
              linarith
            · rw [hk]; push_cast; linarith
          have hl4 : log (4 : ℝ) = 2 * log 2 := by
            have : (4 : ℝ) = 2 ^ 2 := by norm_num
            rw [this, Real.log_pow]; norm_num
          rcases Nat.eq_or_lt_of_le hk1 with hk' | hk'
          · -- k = 1
            rw [hp n hpr, hnk, ← hk', a4]
            rw [← hk'] at hlog
            push_cast at hlog ⊢
            rw [mul_one, hl4] at hlog
            linarith
          · have e : a (4 * k) = a 4 + a k := hm 4 k (by norm_num) hk'
            have ihk := ih k (by omega) hk'
            rw [Real.log_mul (by norm_num) (by positivity), hl4] at hlog
            rw [hp n hpr, hnk, e, a4]
            push_cast
            linarith
      · have : n = 2 ∨ n = 3 := by omega
        rcases this with h | h
        · rw [h, a2]; push_cast; linarith
        · rw [h, a3]
          have : log (2 : ℝ) ≤ log 3 := Real.log_le_log (by norm_num) (by norm_num)
          have h9 : log (9 : ℝ) = 2 * log 3 := by
            have : (9 : ℝ) = 3 ^ 2 := by norm_num
            rw [this, Real.log_pow]; norm_num
          have h8 : log (8 : ℝ) = 3 * log 2 := by
            have : (8 : ℝ) = 2 ^ 3 := by norm_num
            rw [this, Real.log_pow]; norm_num
          have h89 : log (8 : ℝ) ≤ log 9 := Real.log_le_log (by norm_num) (by norm_num)
          push_cast; linarith
    · have hne : n ≠ 1 := by omega
      obtain ⟨k, hk⟩ := Nat.minFac_dvd n
      have hmp : n.minFac.Prime := Nat.minFac_prime hne
      have hm1 : 1 < n.minFac := hmp.one_lt
      have hk1 : 1 < k := by
        rcases Nat.lt_or_ge 1 k with h' | h'
        · exact h'
        · exfalso
          interval_cases k
          · omega
          · apply hpr; rw [hk, mul_one]; exact hmp
      have hlt1 : n.minFac < n := by nlinarith
      have hlt2 : k < n := by nlinarith
      have e1 := ih _ hlt1 hm1
      have e2 := ih _ hlt2 hk1
      have e3 : a n = a n.minFac + a k := by
        conv_lhs => rw [hk]
        exact hm _ _ hm1 hk1
      have e4 : log (n : ℝ) = log (n.minFac : ℝ) + log (k : ℝ) := by
        conv_lhs => rw [hk]
        push_cast
        exact Real.log_mul (by positivity) (by positivity)
      rw [e3, e4]; push_cast; linarith

/-- `main` reduced to the upper bound at primes `p ≡ 3 (mod 4)`, `p > 3`. -/
theorem main_of_residual :
    ∀ a : ℕ → ℕ, a 1 = 0 → (∀ p : ℕ, p.Prime → a p = 1 + a (p - 1)) →
      (∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m) →
      (∀ p : ℕ, p.Prime → p % 4 = 3 → 3 < p → (a p : ℝ) < 5 / 2 * log p) →
      ∀ n : ℕ, 1 < n → Nat.log 2 n ≤ a n ∧ (a n : ℝ) < 5 / 2 * log n :=
  fun a h1 hp hm H n hn => ⟨lower a h1 hp hm n hn, upper_of_primes a h1 hp hm H n hn⟩

end OMA.A064097Split
