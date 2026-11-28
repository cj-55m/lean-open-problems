import OMAStatements.S_oeis_a373561
import Mathlib

/-!
# OEIS A373561: Granvik's gcd-grouped sum of x^2 + y^2 - z^2

Proof idea. For n ≥ 1 and any integer w, gcd(w, n) lies in {1, ..., n} (it is positive because
n ≠ 0 and at most n), so in the sum over k from 1 to n of the indicator `gcd(w, n) = k` each triple
(x, y, z) is counted exactly once. After moving the k-sum innermost (three `Finset.sum_comm`s) the
grouped sum is therefore the plain triple sum of x^2 + y^2 - z^2 over 1 ≤ x, y, z ≤ n, which is
n^2 * (1^2 + ... + n^2). With 6 * (1^2 + ... + n^2) = n (n+1) (2n+1) this gives the division-free
identity 6 * groupedSum n = n^3 (n+1) (2n+1) in the integers, and the stated formula follows by
casting to the rationals. The case n = 0 is separate (empty range of k; note gcd(w, 0) = |w|).
-/

namespace OMA.Work

open Finset OMA.S_oeis_a373561

/-- A1. For n ≥ 1 the gcd of any integer with n lies in {1..n}. -/
lemma gcd_mem_Icc (w : ℤ) (n : ℕ) (hn : 1 ≤ n) : Int.gcd w (n : ℤ) ∈ Icc 1 n := by
  have hne : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 : 0 < Int.gcd w (n : ℤ) := Int.gcd_pos_of_ne_zero_right w hne
  have h2 : Int.gcd w (n : ℤ) ≤ (n : ℤ).natAbs := Int.gcd_le_natAbs_right w hne
  rw [Int.natAbs_natCast] at h2
  exact Finset.mem_Icc.mpr ⟨h1, h2⟩

/-- A2. The k-sum of the indicator collapses to w. -/
lemma sum_k_ite (w : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Icc 1 n, if Int.gcd w (n : ℤ) = k then w else 0) = w := by
  rw [Finset.sum_ite_eq, if_pos (gcd_mem_Icc w n hn)]

/-- A3. n = 0 edge case. -/
lemma groupedSum_zero : groupedSum 0 = 0 := by
  simp [groupedSum]

/-- B1. Move the k-sum innermost. -/
lemma groupedSum_comm (n : ℕ) :
    groupedSum n = ∑ z ∈ range n, ∑ y ∈ range n, ∑ x ∈ range n, ∑ k ∈ Icc 1 n,
      if Int.gcd (weight (x+1) (y+1) (z+1)) (n : ℤ) = k then weight (x+1) (y+1) (z+1) else 0 := by
  unfold groupedSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]

/-- B2. The gcd grouping is vacuous for n ≥ 1. -/
lemma groupedSum_eq_triple (n : ℕ) (hn : 1 ≤ n) :
    groupedSum n = ∑ z ∈ range n, ∑ y ∈ range n, ∑ x ∈ range n, weight (x+1) (y+1) (z+1) := by
  rw [groupedSum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun x _ => ?_
  exact sum_k_ite _ n hn

/-- B3. The plain triple sum is n^2 times the sum of squares. -/
lemma triple_sum (n : ℕ) :
    (∑ z ∈ range n, ∑ y ∈ range n, ∑ x ∈ range n, weight (x+1) (y+1) (z+1))
      = (n : ℤ)^2 * ∑ i ∈ range n, ((i : ℤ) + 1)^2 := by
  simp only [weight, Nat.cast_add, Nat.cast_one, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- C1. Sum of squares, division-free. -/
lemma six_mul_sum_sq (n : ℕ) :
    6 * ∑ i ∈ range n, ((i : ℤ) + 1)^2 = (n : ℤ) * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- C2. Division-free closed form, valid for all n including 0. -/
lemma six_mul_groupedSum (n : ℕ) :
    6 * groupedSum n = (n : ℤ)^3 * (n + 1) * (2 * n + 1) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rw [groupedSum_zero]; simp
  · rw [groupedSum_eq_triple n h, triple_sum]
    have := six_mul_sum_sq n
    linear_combination (n : ℤ)^2 * this

/-- C3. Pure cast/algebra step. -/
lemma rat_of_six_mul (n : ℕ) (g : ℤ) (h : 6 * g = (n : ℤ)^3 * (n + 1) * (2 * n + 1)) :
    (1/3 : ℚ) * n^5 + (1/2 : ℚ) * n^4 + (1/6 : ℚ) * n^3 = (g : ℚ) := by
  have h' : (6 : ℚ) * g = (n : ℚ)^3 * (n + 1) * (2 * n + 1) := by exact_mod_cast h
  linear_combination (-1/6 : ℚ) * h'

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_oeis_a373561.main := by
  intro n
  exact OMA.Work.rat_of_six_mul n _ (OMA.Work.six_mul_groupedSum n)
