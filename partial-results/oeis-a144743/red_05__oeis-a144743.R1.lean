import OMAStatements.S_oeis_a144743
import Mathlib

/-! Partial result for the conjecture that A144743 and A130282 are disjoint.

Writing m = a n, a witness k with s^2 = (m^2 - 1) (k^2 - 1) + 1 is the same as a triple
(k, e, m) with e = m k - s on the Markov-type surface x^2 + y^2 + m^2 = 2 x y m + 2.
Proved here:
* a Pell descent k -> m k - s (strong induction) which, for every m >= 3, turns any witness
  1 < k < m - 1 into one in the fundamental range 2 (m - 1) k^2 <= m^2 - 2, that is
  k <= sqrt (m / 2) roughly;
* in that range the triple is ordered: 1 < k <= e < m, so m is the largest entry of a
  triple whose smallest entry exceeds 1;
* the cases n <= 5 completely (kernel-checked search of the fundamental range, k <= 81980
  for a 5 = 13441735781).
What is left is the ordered-triple statement for a 6 (finite) and for n >= 7. -/

namespace OMA.R_oeis_a144743_R1
open OMA.S_oeis_a144743

/-- The single term a 6 = 180680260792773944179 is not the largest entry of an ordered
triple 1 < x <= y < m on the surface x^2 + y^2 + m^2 = 2 x y m + 2 (finite: x < 9505794569). -/
def H1 : Prop :=
  ¬ ∃ x y : ℤ, 1 < x ∧ x ≤ y ∧ y < 180680260792773944179 ∧
    x ^ 2 + y ^ 2 + 180680260792773944179 ^ 2 = 2 * x * y * 180680260792773944179 + 2

/-- The tail: for n >= 7 the term a n is not the largest entry of such an ordered triple. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ¬ ∃ x y : ℤ, 1 < x ∧ x ≤ y ∧ y < a n ∧
    x ^ 2 + y ^ 2 + a n ^ 2 = 2 * x * y * a n + 2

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

/-- Any witness for `m` yields an ordered triple `1 < x ≤ y < m` on the Markov-type surface. -/
theorem triple_of_sol (m : ℤ) (hm : 3 ≤ m)
    (h : ∃ k : ℤ, 1 < k ∧ k < m - 1 ∧ ∃ s : ℤ, s ^ 2 = (m ^ 2 - 1) * (k ^ 2 - 1) + 1) :
    ∃ x y : ℤ, 1 < x ∧ x ≤ y ∧ y < m ∧ x ^ 2 + y ^ 2 + m ^ 2 = 2 * x * y * m + 2 := by
  obtain ⟨k0, hk1, hk2, s0, hs0⟩ := h
  obtain ⟨k, s, h1, hf, hs⟩ := descent m hm k0.toNat k0 s0 rfl hk1 hk2 hs0
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℤ, 0 ≤ t ∧ t ^ 2 = (m ^ 2 - 1) * (k ^ 2 - 1) + 1 :=
    ⟨|s|, abs_nonneg s, by rw [sq_abs]; exact hs⟩
  have hkm : k < m := by
    by_contra hcon
    push Not at hcon
    have h4 : m ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by linarith) hcon 2
    nlinarith
  refine ⟨k, m * k - t, h1, ?_, ?_, by linear_combination ht⟩
  · by_contra hcon
    push Not at hcon
    have hlt : (m - 1) * k < t := by linarith
    have h0 : 0 ≤ (m - 1) * k := by nlinarith
    have h5 : ((m - 1) * k) ^ 2 < t ^ 2 := pow_lt_pow_left₀ hlt h0 (by norm_num)
    nlinarith
  · by_contra hcon
    push Not at hcon
    have hle : t ≤ m * (k - 1) := by linarith
    have h5 : t ^ 2 ≤ (m * (k - 1)) ^ 2 := pow_le_pow_left₀ ht0 hle 2
    have h6 : k ^ 2 < m ^ 2 := pow_lt_pow_left₀ hkm (by linarith) (by norm_num)
    nlinarith [mul_nonneg (sq_nonneg m) (show (0 : ℤ) ≤ k - 2 by linarith)]

theorem a6 : a 6 = 180680260792773944179 := by simp [a]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a144743.main := by
  intro h1 h2 n
  by_cases hn : n ≤ 5
  · exact small n hn
  · intro h
    have ht := triple_of_sol (a n) (a_ge n) h
    by_cases h6 : n = 6
    · subst h6
      rw [a6] at ht
      exact h1 ht
    · exact h2 n (by omega) ht

end OMA.R_oeis_a144743_R1
