import OMAStatements.S_oeis_a144743
import Mathlib

namespace OMA.A144743SplitB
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

theorem a5 : a 5 = 13441735781 := by simp [a]

set_option maxRecDepth 1000000 in
theorem chk5_0 : ∀ k : ℤ, 2 ≤ k → k ≤ 4001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_1 : ∀ k : ℤ, 4002 ≤ k → k ≤ 8001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_2 : ∀ k : ℤ, 8002 ≤ k → k ≤ 12001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_3 : ∀ k : ℤ, 12002 ≤ k → k ≤ 16001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_4 : ∀ k : ℤ, 16002 ≤ k → k ≤ 20001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_5 : ∀ k : ℤ, 20002 ≤ k → k ≤ 24001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_6 : ∀ k : ℤ, 24002 ≤ k → k ≤ 28001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_7 : ∀ k : ℤ, 28002 ≤ k → k ≤ 32001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_8 : ∀ k : ℤ, 32002 ≤ k → k ≤ 36001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_9 : ∀ k : ℤ, 36002 ≤ k → k ≤ 40001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_10 : ∀ k : ℤ, 40002 ≤ k → k ≤ 44001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_11 : ∀ k : ℤ, 44002 ≤ k → k ≤ 48001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_12 : ∀ k : ℤ, 48002 ≤ k → k ≤ 52001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_13 : ∀ k : ℤ, 52002 ≤ k → k ≤ 56001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_14 : ∀ k : ℤ, 56002 ≤ k → k ≤ 60001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_15 : ∀ k : ℤ, 60002 ≤ k → k ≤ 64001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_16 : ∀ k : ℤ, 64002 ≤ k → k ≤ 68001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_17 : ∀ k : ℤ, 68002 ≤ k → k ≤ 72001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_18 : ∀ k : ℤ, 72002 ≤ k → k ≤ 76001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_19 : ∀ k : ℤ, 76002 ≤ k → k ≤ 80001 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem chk5_20 : ∀ k : ℤ, 80002 ≤ k → k ≤ 81980 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  decide +kernel

theorem chk5 : ∀ k : ℤ, 2 ≤ k → k ≤ 81980 →
    ¬ IsSquare ((13441735781 ^ 2 - 1) * (k ^ 2 - 1) + 1) := by
  intro k h1 h2
  by_cases h_0 : k ≤ 4001
  · exact chk5_0 k (by omega) h_0
  by_cases h_1 : k ≤ 8001
  · exact chk5_1 k (by omega) h_1
  by_cases h_2 : k ≤ 12001
  · exact chk5_2 k (by omega) h_2
  by_cases h_3 : k ≤ 16001
  · exact chk5_3 k (by omega) h_3
  by_cases h_4 : k ≤ 20001
  · exact chk5_4 k (by omega) h_4
  by_cases h_5 : k ≤ 24001
  · exact chk5_5 k (by omega) h_5
  by_cases h_6 : k ≤ 28001
  · exact chk5_6 k (by omega) h_6
  by_cases h_7 : k ≤ 32001
  · exact chk5_7 k (by omega) h_7
  by_cases h_8 : k ≤ 36001
  · exact chk5_8 k (by omega) h_8
  by_cases h_9 : k ≤ 40001
  · exact chk5_9 k (by omega) h_9
  by_cases h_10 : k ≤ 44001
  · exact chk5_10 k (by omega) h_10
  by_cases h_11 : k ≤ 48001
  · exact chk5_11 k (by omega) h_11
  by_cases h_12 : k ≤ 52001
  · exact chk5_12 k (by omega) h_12
  by_cases h_13 : k ≤ 56001
  · exact chk5_13 k (by omega) h_13
  by_cases h_14 : k ≤ 60001
  · exact chk5_14 k (by omega) h_14
  by_cases h_15 : k ≤ 64001
  · exact chk5_15 k (by omega) h_15
  by_cases h_16 : k ≤ 68001
  · exact chk5_16 k (by omega) h_16
  by_cases h_17 : k ≤ 72001
  · exact chk5_17 k (by omega) h_17
  by_cases h_18 : k ≤ 76001
  · exact chk5_18 k (by omega) h_18
  by_cases h_19 : k ≤ 80001
  · exact chk5_19 k (by omega) h_19
  exact chk5_20 k (by omega) h2

/-- The cases `n ≤ 5` of `main`. -/
theorem small (n : ℕ) (hn : n ≤ 5) : ¬ ∃ k : ℤ, 1 < k ∧ k < a n - 1 ∧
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
  · rw [a5] at hb ⊢
    exact chk5 k (by omega) (by nlinarith)

/-- Reduction of `main` to the residual: for `n ≥ 6`, no `k > 1` in the fundamental
range `2 (a n - 1) k^2 ≤ a n ^ 2 - 2` makes the expression a square. -/
theorem main_of_residual
    (hres : ∀ n : ℕ, 6 ≤ n → ∀ k : ℤ, 1 < k → 2 * (a n - 1) * k ^ 2 ≤ a n ^ 2 - 2 →
      ¬ IsSquare ((a n ^ 2 - 1) * (k ^ 2 - 1) + 1)) :
    type_of% @OMA.S_oeis_a144743.main := by
  intro n
  by_cases hn : n ≤ 5
  · exact small n hn
  · exact no_sol_of_bounded _ (a_ge n) (hres n (by omega))

end OMA.A144743SplitB
