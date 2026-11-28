import OMAStatements.S_oeis_a188646
import Mathlib

namespace OMA.A188646Proof

open OMA.S_oeis_a188646

/-- Integer sequence with `b 0 = 1`, `b 1 = c - 1`, `b (n+2) = c * b (n+1) - b n`. -/
def b (c : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => c - 1
  | n + 2 => c * b c (n + 1) - b c n

theorem key (x : ℕ) (hx : 1 ≤ x) (y : ℤ) (hy : y = 1 ∨ y = -1) (n : ℕ) :
    a x y n = (b (4 * (x : ℤ) ^ 2 + 2 * y) n : ℝ) ∧
      a x y (n + 1) = (b (4 * (x : ℤ) ^ 2 + 2 * y) (n + 1) : ℝ) := by
  set s : ℝ := Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ)) with hs
  have hx' : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hy2 : (y : ℝ) ^ 2 = 1 := by
    rcases hy with h | h <;> subst h <;> norm_num
  have hyge : (-1 : ℝ) ≤ (y : ℝ) := by
    rcases hy with h | h <;> subst h <;> norm_num
  have hrad : 0 ≤ (x : ℝ) ^ 2 + (y : ℝ) := by nlinarith
  have hs2 : s ^ 2 = (x : ℝ) ^ 2 + (y : ℝ) := by
    rw [hs]; exact Real.sq_sqrt hrad
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hK : k x y = (s + x) ^ 2 := rfl
  generalize hKdef : k x y = K at hK
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (s - x) ^ 2 := ⟨_, rfl⟩
  have hKu : K * u = 1 := by
    rw [hK, hu]
    have : (s + x) ^ 2 * (s - x) ^ 2 = (s ^ 2 - (x : ℝ) ^ 2) ^ 2 := by ring
    rw [this, hs2]; ring_nf; exact hy2
  have hKpos : 0 < K := by rw [hK]; positivity
  have hc : K + u = 4 * (x : ℝ) ^ 2 + 2 * (y : ℝ) := by
    rw [hK, hu]; nlinarith [hs2]
  have hdiv : ∀ m : ℕ, (K - 1) / K ^ m = (K - 1) * u ^ m := by
    intro m
    have hne : K ^ m ≠ 0 := pow_ne_zero _ hKpos.ne'
    rw [div_eq_iff hne]
    have : u ^ m * K ^ m = 1 := by rw [← mul_pow, mul_comm, hKu, one_pow]
    linear_combination (-(K - 1)) * this
  have hstep : ∀ m : ℕ, a x y (m + 1) = a x y m * K - (K - 1) * u ^ (m + 1) := by
    intro m
    rw [← hdiv, ← hKdef]; rfl
  have closed : ∀ m : ℕ, a x y m * (K + 1) = K ^ (m + 1) + u ^ m := by
    intro m
    induction m with
    | zero => simp [a, ← hKdef]
    | succ m ih =>
      rw [hstep]
      linear_combination K * ih + (-(K * u ^ m)) * hKu
  have hK1 : K + 1 ≠ 0 := by linarith
  have rec2 : ∀ m : ℕ, a x y (m + 2) = (K + u) * a x y (m + 1) - a x y m := by
    intro m
    apply mul_right_cancel₀ hK1
    have h0 := closed m
    have h1 := closed (m + 1)
    have h2 := closed (m + 2)
    linear_combination h2 - (K + u) * h1 + h0 + (-(u ^ m + K ^ (m + 1))) * hKu
  induction n with
  | zero =>
    refine ⟨by simp [a, b], ?_⟩
    rw [hstep 0]
    simp only [a, b]
    push_cast
    linear_combination hc - hKu
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [rec2 n, ih.1, ih.2]
    simp only [b]
    push_cast
    linear_combination ((b (4 * (x : ℤ) ^ 2 + 2 * y) (n + 1) : ℤ) : ℝ) * hc

end OMA.A188646Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a188646.main := by
  intro x hx y hy n
  exact ⟨_, (OMA.A188646Proof.key x hx y hy n).1⟩
