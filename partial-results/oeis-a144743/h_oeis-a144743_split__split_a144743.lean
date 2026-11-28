import OMAStatements.S_oeis_a144743
import Mathlib

namespace OMA.A144743Split
open OMA.S_oeis_a144743

/-- Pell descent: any solution with `1 < k < m - 1` yields one with `1 < k'` and
`2 (m-1) k'^2 ≤ m^2 - 2`. -/
theorem descent (m : ℤ) (hm : 3 ≤ m) :
    ∀ K : ℕ, ∀ k s : ℤ, k.toNat = K → 1 < k → k < m - 1 →
      s ^ 2 = (m ^ 2 - 1) * (k ^ 2 - 1) + 1 →
      ∃ k' s' : ℤ, 1 < k' ∧ 2 * (m - 1) * k' ^ 2 ≤ m ^ 2 - 2 ∧
        s' ^ 2 = (m ^ 2 - 1) * (k' ^ 2 - 1) + 1 := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro k s hK hk1 hk2 hs
    by_cases hsmall : 2 * (m - 1) * k ^ 2 ≤ m ^ 2 - 2
    · exact ⟨k, s, hk1, hsmall, hs⟩
    · push Not at hsmall
      -- wlog s ≥ 0
      obtain ⟨t, ht0, ht⟩ : ∃ t : ℤ, 0 ≤ t ∧ t ^ 2 = (m ^ 2 - 1) * (k ^ 2 - 1) + 1 :=
        ⟨|s|, abs_nonneg s, by rw [sq_abs]; exact hs⟩
      have h1 : (m - 1) * k < t := by
        by_contra hcon
        push Not at hcon
        have : t ^ 2 ≤ ((m - 1) * k) ^ 2 := by
          apply pow_le_pow_left₀ ht0 hcon
        nlinarith
      have h2 : t < m * k := by
        by_contra hcon
        push Not at hcon
        have hmk : 0 ≤ m * k := by positivity
        have : (m * k) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hmk hcon 2
        nlinarith
      have h3 : m * k - t ≠ 1 := by
        intro h
        have ht' : t = m * k - 1 := by linarith
        rw [ht'] at ht
        have h4 : (m - k) ^ 2 = 1 := by linear_combination ht
        have h5 : 2 ≤ m - k := by linarith
        nlinarith
      have hk' : 1 < m * k - t := by omega
      have hlt : m * k - t < k := by linarith
      have hsq : (m * t - (m ^ 2 - 1) * k) ^ 2 =
          (m ^ 2 - 1) * ((m * k - t) ^ 2 - 1) + 1 := by
        linear_combination ht
      refine ih (m * k - t).toNat ?_ (m * k - t) _ rfl hk' (by linarith) hsq
      omega

/-- Bounded check implies the case for a given `m`. -/
theorem no_sol_of_bounded (m : ℤ) (hm : 3 ≤ m)
    (hb : ∀ k : ℤ, 1 < k → 2 * (m - 1) * k ^ 2 ≤ m ^ 2 - 2 →
      ¬ IsSquare ((m ^ 2 - 1) * (k ^ 2 - 1) + 1)) :
    ¬ ∃ k : ℤ, 1 < k ∧ k < m - 1 ∧ ∃ s : ℤ, s ^ 2 = (m ^ 2 - 1) * (k ^ 2 - 1) + 1 := by
  rintro ⟨k, hk1, hk2, s, hs⟩
  obtain ⟨k', s', h1, h2, h3⟩ := descent m hm k.toNat k s rfl hk1 hk2 hs
  exact hb k' h1 h2 ⟨s', by rw [← h3]; ring⟩

theorem a_ge (n : ℕ) : 3 ≤ a n := by
  induction n with
  | zero => simp [a]
  | succ n ih => simp only [a]; nlinarith

theorem a0 : a 0 = 3 := by simp [a]
theorem a1 : a 1 = 5 := by simp [a]
theorem a2 : a 2 = 19 := by simp [a]
theorem a3 : a 3 = 341 := by simp [a]
theorem a4 : a 4 = 115939 := by simp [a]

theorem chk19 : ∀ k : ℤ, 2 ≤ k → k ≤ 3 → ¬ IsSquare ((19 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel
theorem chk341 : ∀ k : ℤ, 2 ≤ k → k ≤ 13 → ¬ IsSquare ((341 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel
theorem chk115939 : ∀ k : ℤ, 2 ≤ k → k ≤ 240 →
    ¬ IsSquare ((115939 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

/-- The cases `n ≤ 4` of `main`. -/
theorem small (n : ℕ) (hn : n ≤ 4) : ¬ ∃ k : ℤ, 1 < k ∧ k < a n - 1 ∧
      ∃ s : ℤ, s ^ 2 = (a n ^ 2 - 1) * (k ^ 2 - 1) + 1 := by
  apply no_sol_of_bounded _ (a_ge n)
  intro k hk hb
  interval_cases n
  · rw [a0] at hb ⊢; nlinarith
  · rw [a1] at hb ⊢; nlinarith
  · rw [a2] at hb ⊢
    exact chk19 k (by omega) (by nlinarith)
  · rw [a3] at hb ⊢
    exact chk341 k (by omega) (by nlinarith)
  · rw [a4] at hb ⊢
    exact chk115939 k (by omega) (by nlinarith)

/-- Reduction of `main` to the residual: for `n ≥ 5`, no `k > 1` in the fundamental
range `2 (a n - 1) k^2 ≤ a n ^ 2 - 2` makes the expression a square. -/
theorem main_of_residual
    (hres : ∀ n : ℕ, 5 ≤ n → ∀ k : ℤ, 1 < k → 2 * (a n - 1) * k ^ 2 ≤ a n ^ 2 - 2 →
      ¬ IsSquare ((a n ^ 2 - 1) * (k ^ 2 - 1) + 1)) :
    type_of% @OMA.S_oeis_a144743.main := by
  intro n
  by_cases hn : n ≤ 4
  · exact small n hn
  · exact no_sol_of_bounded _ (a_ge n) (hres n (by omega))

end OMA.A144743Split
