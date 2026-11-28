import OMAStatements.S_oeis_a064097
import Mathlib

-- Reduction oeis-a064097.R1 of OEIS A064097 (bounds for a quasi-logarithm)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Proved here: the whole lower bound (n ≤ 2 ^ a n), and the strengthened upper bound
--   a n ≤ (5/2) log n - 11/20 for every n > 1 that is NOT the top of a Cunningham chain
--   (first kind) of length ≥ 3, by strong induction (products, p = 2m+1 with m composite,
--   p = 4r+3 with 2r+1 prime and r composite, and p = 2, 3, 5, 7).
-- H1: the strengthened upper bound at p = 4r+3 where r, 2r+1, 4r+3 are prime and (r-1)/2 is not
--     (third members of chains whose first member r is a chain start: 11, 167, 359, 2039, ...).
-- H2: the strengthened upper bound at p = 8s+7 where s, 2s+1, 4s+3, 8s+7 are all prime
--     (fourth or later members of chains: 23, 47, 719, 1439, 2879, ...).

namespace OMA.R_oeis_a064097_R1

open Real

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 1 = 0 → (∀ p : ℕ, p.Prime → a p = 1 + a (p - 1)) →
    (∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m) →
    ∀ r : ℕ, r.Prime → (2 * r + 1).Prime → (4 * r + 3).Prime → ¬ ((r - 1) / 2).Prime →
      (a (4 * r + 3) : ℝ) ≤ 5 / 2 * Real.log ((4 * r + 3 : ℕ) : ℝ) - 11 / 20

def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 1 = 0 → (∀ p : ℕ, p.Prime → a p = 1 + a (p - 1)) →
    (∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m) →
    ∀ s : ℕ, s.Prime → (2 * s + 1).Prime → (4 * s + 3).Prime → (8 * s + 7).Prime →
      (a (8 * s + 7) : ℝ) ≤ 5 / 2 * Real.log ((8 * s + 7 : ℕ) : ℝ) - 11 / 20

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
      · obtain ⟨u, k, hu, hk, hun, hkn, he⟩ := split_comp n h hpr
        have e1 := ih _ hun (by omega)
        have e2 := ih _ hkn (by omega)
        have e3 : a n = a u + a k := by rw [he]; exact hm _ _ hu hk
        rw [e3, pow_add]
        calc n = u * k := he
          _ ≤ _ := Nat.mul_le_mul e1 e2

/-- Strengthened upper bound `a n ≤ (5/2) log n - 11/20` for all `n > 1`, assuming it only at
the third-or-later members of Cunningham chains of the first kind. -/
theorem strong_upper (a : ℕ → ℕ) (h1 : a 1 = 0)
    (hp : ∀ p : ℕ, p.Prime → a p = 1 + a (p - 1))
    (hm : ∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m)
    (K1 : ∀ r : ℕ, r.Prime → (2 * r + 1).Prime → (4 * r + 3).Prime → ¬ ((r - 1) / 2).Prime →
      (a (4 * r + 3) : ℝ) ≤ 5 / 2 * Real.log ((4 * r + 3 : ℕ) : ℝ) - 11 / 20)
    (K2 : ∀ s : ℕ, s.Prime → (2 * s + 1).Prime → (4 * s + 3).Prime → (8 * s + 7).Prime →
      (a (8 * s + 7) : ℝ) ≤ 5 / 2 * Real.log ((8 * s + 7 : ℕ) : ℝ) - 11 / 20) :
    ∀ n : ℕ, 1 < n → (a n : ℝ) ≤ 5 / 2 * log n - 11 / 20 := by
  have hl2 : (0.6931 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; norm_num
  have h8 : log (8 : ℝ) = 3 * log 2 := by
    have : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [this, Real.log_pow]; norm_num
  have h9 : log (9 : ℝ) = 2 * log 3 := by
    have : (9 : ℝ) = 3 ^ 2 := by norm_num
    rw [this, Real.log_pow]; norm_num
  have h89 : log (8 : ℝ) ≤ log 9 := Real.log_le_log (by norm_num) (by norm_num)
  have hl3 : (1.0396 : ℝ) < log 3 := by linarith
  have h24 : log (24 : ℝ) = 3 * log 2 + log 3 := by
    have : (24 : ℝ) = 8 * 3 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), h8]
  have h25 : log (25 : ℝ) = 2 * log 5 := by
    have : (25 : ℝ) = 5 ^ 2 := by norm_num
    rw [this, Real.log_pow]; norm_num
  have h2425 : log (24 : ℝ) ≤ log 25 := Real.log_le_log (by norm_num) (by norm_num)
  have hl5 : (1.55 : ℝ) < log 5 := by linarith
  have h48 : log (48 : ℝ) = 4 * log 2 + log 3 := by
    have : (48 : ℝ) = 2 ^ 4 * 3 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h49 : log (49 : ℝ) = 2 * log 7 := by
    have : (49 : ℝ) = 7 ^ 2 := by norm_num
    rw [this, Real.log_pow]; norm_num
  have h4849 : log (48 : ℝ) ≤ log 49 := Real.log_le_log (by norm_num) (by norm_num)
  have hl7 : (1.9 : ℝ) < log 7 := by linarith
  have a2 : a 2 = 1 := by rw [hp 2 Nat.prime_two, h1]
  have a3 : a 3 = 2 := by rw [hp 3 Nat.prime_three, a2]
  have a4 : a 4 = 2 := by
    have := hm 2 2 (by norm_num) (by norm_num)
    norm_num at this; rw [this, a2]
  have a5 : a 5 = 3 := by rw [hp 5 (by norm_num), a4]
  have a6 : a 6 = 3 := by
    have := hm 2 3 (by norm_num) (by norm_num)
    norm_num at this; rw [this, a2, a3]
  have a7 : a 7 = 4 := by rw [hp 7 (by norm_num), a6]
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
        obtain ⟨m, hmn⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
        have hm2 : 1 < m := by omega
        have e4 : a n = 2 + a m := by
          rw [hp n hpr, show n - 1 = 2 * m by omega, hm 2 m (by norm_num) hm2, a2]
          omega
        by_cases hmp : m.Prime
        · rcases Nat.lt_or_ge 3 m with hm3 | hm3
          · have hmodd : m % 2 = 1 := by
              rcases hmp.eq_two_or_odd with h | h
              · omega
              · exact h
            obtain ⟨r, hrm⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
            have hr2 : 1 < r := by omega
            have hnr : n = 4 * r + 3 := by omega
            by_cases hrp : r.Prime
            · by_cases hsp : ((r - 1) / 2).Prime
              · have hs2 : 2 ≤ (r - 1) / 2 := hsp.two_le
                have hrodd : r % 2 = 1 := by
                  rcases hrp.eq_two_or_odd with h | h
                  · omega
                  · exact h
                have hrs : r = 2 * ((r - 1) / 2) + 1 := by omega
                have hns : n = 8 * ((r - 1) / 2) + 7 := by omega
                have := K2 ((r - 1) / 2) hsp (by rw [← hrs]; exact hrp)
                  (by rw [show 4 * ((r - 1) / 2) + 3 = m by omega]; exact hmp)
                  (by rw [← hns]; exact hpr)
                rw [← hns] at this
                exact this
              · have := K1 r hrp (by rw [← hrm]; exact hmp) (by rw [← hnr]; exact hpr) hsp
                rw [← hnr] at this
                exact this
            · obtain ⟨u, k, hu, hk, hun, hkn, he⟩ := split_comp r hr2 hrp
              have e1 := ih u (by omega) hu
              have e2 := ih k (by omega) hk
              have e3 : a r = a u + a k := by rw [he]; exact hm _ _ hu hk
              have e5 : a m = 2 + a r := by
                rw [hp m hmp, show m - 1 = 2 * r by omega, hm 2 r (by norm_num) hr2, a2]
                omega
              have hu0 : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
              have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
              have e6 : log 4 + (log (u : ℝ) + log (k : ℝ)) ≤ log (n : ℝ) := by
                rw [← Real.log_mul hu0.ne' hk0.ne', ← Real.log_mul (by norm_num) (by positivity)]
                apply Real.log_le_log (by positivity)
                rw [hnr, he]; push_cast; linarith
              rw [e4, e5, e3]; push_cast; linarith
          · have hm23 : m = 2 ∨ m = 3 := by omega
            rcases hm23 with h | h
            · have : n = 5 := by omega
              rw [this, a5]; push_cast; linarith
            · have : n = 7 := by omega
              rw [this, a7]; push_cast; linarith
        · obtain ⟨u, k, hu, hk, hun, hkn, he⟩ := split_comp m hm2 hmp
          have e1 := ih u (by omega) hu
          have e2 := ih k (by omega) hk
          have e3 : a m = a u + a k := by rw [he]; exact hm _ _ hu hk
          have hu0 : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
          have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          have e6 : log 2 + (log (u : ℝ) + log (k : ℝ)) ≤ log (n : ℝ) := by
            rw [← Real.log_mul hu0.ne' hk0.ne', ← Real.log_mul (by norm_num) (by positivity)]
            apply Real.log_le_log (by positivity)
            rw [hmn, he]; push_cast; linarith
          rw [e4, e3]; push_cast; linarith
      · have : n = 2 ∨ n = 3 := by omega
        rcases this with h | h
        · rw [h, a2]; push_cast; linarith
        · rw [h, a3]; push_cast; linarith
    · obtain ⟨u, k, hu, hk, hun, hkn, he⟩ := split_comp n hn hpr
      have e1 := ih u hun hu
      have e2 := ih k hkn hk
      have e3 : a n = a u + a k := by rw [he]; exact hm _ _ hu hk
      have e5 : log (n : ℝ) = log (u : ℝ) + log (k : ℝ) := by
        rw [he]; push_cast
        exact Real.log_mul (by positivity) (by positivity)
      rw [e3, e5]; push_cast; linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a064097.main := by
  intro K1 K2 a h1 hp hm n hn
  refine ⟨?_, ?_⟩
  · have h := le_two_pow a h1 hp hm n (by omega)
    calc Nat.log 2 n ≤ Nat.log 2 (2 ^ a n) := Nat.log_mono_right h
      _ = a n := Nat.log_pow (by norm_num) _
  · have h := strong_upper a h1 hp hm (K1 a h1 hp hm) (K2 a h1 hp hm) n hn
    linarith

end OMA.R_oeis_a064097_R1
