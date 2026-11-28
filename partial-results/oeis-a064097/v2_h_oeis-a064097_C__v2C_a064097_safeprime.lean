import OMAStatements.S_oeis_a064097
import Mathlib

namespace OMA.A064097V2C

open Real

theorem split_comp (n : ℕ) (hn : 1 < n) (hpr : ¬ n.Prime) :
    ∃ u k : ℕ, 1 < u ∧ 1 < k ∧ u < n ∧ k < n ∧ n = u * k := by
  obtain ⟨u, k, hu, hk, he⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hpr
  refine ⟨u, k, ?_, ?_, hu, hk, he.symm⟩
  · by_contra hc
    have : u * k ≤ 1 * k := Nat.mul_le_mul_right k (by omega)
    omega
  · by_contra hc
    have : u * k ≤ u * 1 := Nat.mul_le_mul_left u (by omega)
    omega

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
      · obtain ⟨u, k, hu, hk, hun, hkn, he⟩ := split_comp n h hpr
        have e1 := ih _ hun (by omega)
        have e2 := ih _ hkn (by omega)
        have e3 : a n = a u + a k := by rw [he]; exact hm _ _ hu hk
        rw [e3, pow_add]
        calc n = u * k := he
          _ ≤ _ := Nat.mul_le_mul e1 e2

/-- Strengthened, induction-friendly upper bound `a n + 2 ≤ 5/2 * log (2 n)`; it is
closed under products and under `p = 2 m + 1` with `m` composite, so the only residual
case is safe primes `p = 2 q + 1` with `q` prime. -/
theorem strong_upper (a : ℕ → ℕ) (h1 : a 1 = 0)
    (hp : ∀ p : ℕ, p.Prime → a p = 1 + a (p - 1))
    (hm : ∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m)
    (H : ∀ q : ℕ, q.Prime → (2 * q + 1).Prime →
      (a (2 * q + 1) : ℝ) + 2 ≤ 5 / 2 * log (2 * ((2 * q + 1 : ℕ) : ℝ))) :
    ∀ n : ℕ, 1 < n → (a n : ℝ) + 2 ≤ 5 / 2 * log (2 * (n : ℝ)) := by
  have hl2 : (0.69 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2' : log 2 < (0.7 : ℝ) := by have := Real.log_two_lt_d9; linarith
  have hl3 : (1 : ℝ) < log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  have a2 : a 2 = 1 := by rw [hp 2 Nat.prime_two, h1]
  have a3 : a 3 = 2 := by rw [hp 3 Nat.prime_three, a2]
  have hlm : ∀ x : ℕ, 1 ≤ x → log (2 * (x : ℝ)) = log 2 + log x := by
    intro x hx
    have : (0 : ℝ) < x := by exact_mod_cast hx
    exact Real.log_mul (by norm_num) (by positivity)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [hlm n (by omega)]
    by_cases hpr : n.Prime
    · rcases Nat.lt_or_ge 3 n with h3 | h3
      · have hodd : n % 2 = 1 := by
          rcases hpr.eq_two_or_odd with h | h
          · omega
          · exact h
        obtain ⟨m, hmn⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
        have hm2 : 1 < m := by omega
        by_cases hmp : m.Prime
        · have := H m hmp (hmn ▸ hpr)
          rw [← hmn, hlm n (by omega)] at this
          exact this
        · obtain ⟨u, k, hu, hk, hun, hkn, he⟩ := split_comp m hm2 hmp
          have e1 := ih u (by omega) hu
          have e2 := ih k (by omega) hk
          rw [hlm u (by omega)] at e1
          rw [hlm k (by omega)] at e2
          have e3 : a m = a u + a k := by rw [he]; exact hm _ _ hu hk
          have e4 : a n = 2 + a m := by
            rw [hp n hpr, show n - 1 = 2 * m by omega, hm 2 m (by norm_num) hm2, a2]
            omega
          have e5 : log (m : ℝ) = log (u : ℝ) + log (k : ℝ) := by
            rw [he]; push_cast
            exact Real.log_mul (by positivity) (by positivity)
          have e6 : log 2 + log (m : ℝ) ≤ log (n : ℝ) := by
            rw [← hlm m (by omega)]
            apply Real.log_le_log
            · have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
              linarith
            · rw [hmn]; push_cast; linarith
          rw [e4, e3]; push_cast; linarith
      · have : n = 2 ∨ n = 3 := by omega
        rcases this with h | h
        · rw [h, a2]; push_cast; linarith
        · rw [h, a3]; push_cast; linarith
    · obtain ⟨u, k, hu, hk, hun, hkn, he⟩ := split_comp n hn hpr
      have e1 := ih u hun hu
      have e2 := ih k hkn hk
      rw [hlm u (by omega)] at e1
      rw [hlm k (by omega)] at e2
      have e3 : a n = a u + a k := by rw [he]; exact hm _ _ hu hk
      have e5 : log (n : ℝ) = log (u : ℝ) + log (k : ℝ) := by
        rw [he]; push_cast
        exact Real.log_mul (by positivity) (by positivity)
      rw [e3, e5]; push_cast; linarith

/-- `main` reduced to the strengthened upper bound at safe primes only. -/
theorem main_of_safe_primes :
    ∀ a : ℕ → ℕ, a 1 = 0 → (∀ p : ℕ, p.Prime → a p = 1 + a (p - 1)) →
      (∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m) →
      (∀ q : ℕ, q.Prime → (2 * q + 1).Prime →
        (a (2 * q + 1) : ℝ) + 2 ≤ 5 / 2 * log (2 * ((2 * q + 1 : ℕ) : ℝ))) →
      ∀ n : ℕ, 1 < n → Nat.log 2 n ≤ a n ∧ (a n : ℝ) < 5 / 2 * log n := by
  intro a h1 hp hm H n hn
  refine ⟨?_, ?_⟩
  · have h := le_two_pow a h1 hp hm n (by omega)
    calc Nat.log 2 n ≤ Nat.log 2 (2 ^ a n) := Nat.log_mono_right h
      _ = a n := Nat.log_pow (by norm_num) _
  · have h := strong_upper a h1 hp hm H n hn
    have hl2' : log 2 < (0.7 : ℝ) := by have := Real.log_two_lt_d9; linarith
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [Real.log_mul (by norm_num) (by positivity)] at h
    linarith

end OMA.A064097V2C
