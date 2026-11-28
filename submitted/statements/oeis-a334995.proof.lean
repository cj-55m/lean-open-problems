import OMAStatements.S_oeis_a334995
import Mathlib

namespace OMA.A334995Proof

open OMA.S_oeis_a334995 Real

/-- The closed form of A334995 as an exponential sum. -/
noncomputable def G (n : ℕ) : ℝ :=
  ((goldenRatio ^ 5) ^ n + (goldenConj ^ 5) ^ n - (-goldenConj ^ 3) ^ n - (-goldenRatio ^ 3) ^ n
    - 2 * (goldenRatio ^ 3) ^ n - 2 * (goldenConj ^ 3) ^ n + 2 * (-goldenConj) ^ n
    + 2 * (-goldenRatio) ^ n) / 5

theorem root_rec (r c : ℝ) (hr : r ^ 2 = c * r + 1)
    (hc : c = 11 ∨ c = 4 ∨ c = -4 ∨ c = -1) :
    r ^ 9 = 10 * r ^ 8 + 31 * r ^ 7 - 190 * r ^ 6 - 236 * r ^ 5 + 190 * r ^ 4 + 31 * r ^ 3
      - 10 * r ^ 2 - r := by
  rcases hc with h | h | h | h <;> subst h
  · linear_combination (r ^ 7 + r ^ 6 - 19 * r ^ 5 - 18 * r ^ 4 + 19 * r ^ 3 + r ^ 2 - r) * hr
  · linear_combination (r ^ 7 - 6 * r ^ 6 - 54 * r ^ 5 - 32 * r ^ 4 + 54 * r ^ 3 - 6 * r ^ 2 - r) * hr
  · linear_combination
      (r ^ 7 - 14 * r ^ 6 + 26 * r ^ 5 + 72 * r ^ 4 - 26 * r ^ 3 - 14 * r ^ 2 - r) * hr
  · linear_combination
      (r ^ 7 - 11 * r ^ 6 - 19 * r ^ 5 + 198 * r ^ 4 + 19 * r ^ 3 - 11 * r ^ 2 - r) * hr

theorem sq5 (x : ℝ) (hx : x ^ 2 = x + 1) : (x ^ 5) ^ 2 = 11 * x ^ 5 + 1 := by
  linear_combination
    (x ^ 8 + x ^ 7 + 2 * x ^ 6 + 3 * x ^ 5 + 5 * x ^ 4 - 3 * x ^ 3 + 2 * x ^ 2 - x + 1) * hx

theorem sq3 (x : ℝ) (hx : x ^ 2 = x + 1) : (x ^ 3) ^ 2 = 4 * x ^ 3 + 1 := by
  linear_combination (x ^ 4 + x ^ 3 + 2 * x ^ 2 - x + 1) * hx

theorem G_rec (n : ℕ) :
    G (n + 9) = 10 * G (n + 8) + 31 * G (n + 7) - 190 * G (n + 6) - 236 * G (n + 5)
      + 190 * G (n + 4) + 31 * G (n + 3) - 10 * G (n + 2) - G (n + 1) := by
  have hφ := goldenRatio_sq
  have hψ := goldenConj_sq
  have h1 := root_rec _ 11 (sq5 _ hφ) (by norm_num)
  have h2 := root_rec _ 11 (sq5 _ hψ) (by norm_num)
  have h3 := root_rec (-goldenConj ^ 3) (-4) (by linear_combination sq3 _ hψ) (by norm_num)
  have h4 := root_rec (-goldenRatio ^ 3) (-4) (by linear_combination sq3 _ hφ) (by norm_num)
  have h5 := root_rec _ 4 (sq3 _ hφ) (by norm_num)
  have h6 := root_rec _ 4 (sq3 _ hψ) (by norm_num)
  have h7 := root_rec (-goldenConj) (-1) (by linear_combination hψ) (by norm_num)
  have h8 := root_rec (-goldenRatio) (-1) (by linear_combination hφ) (by norm_num)
  unfold G
  simp only [pow_add]
  generalize (goldenRatio ^ 5) ^ n = A1 at *
  generalize (goldenConj ^ 5) ^ n = A2 at *
  generalize (-goldenConj ^ 3) ^ n = A3 at *
  generalize (-goldenRatio ^ 3) ^ n = A4 at *
  generalize (goldenRatio ^ 3) ^ n = A5 at *
  generalize (goldenConj ^ 3) ^ n = A6 at *
  generalize (-goldenConj) ^ n = A7 at *
  generalize (-goldenRatio) ^ n = A8 at *
  linear_combination (1 / 5 : ℝ) * (A1 * h1 + A2 * h2 - A3 * h3 - A4 * h4 - 2 * A5 * h5
    - 2 * A6 * h6 + 2 * A7 * h7 + 2 * A8 * h8)

theorem a_real (n : ℕ) : (a n : ℝ) = G n := by
  obtain ⟨D, hDdef⟩ : ∃ D : ℤ, D = ((Nat.fib (3 * n) : ℤ) - Nat.fib n)
      * ((Nat.fib (6 * n) : ℤ) - Nat.fib (2 * n))
      - ((Nat.fib (5 * n) : ℤ) - Nat.fib n) * ((Nat.fib (4 * n) : ℤ) - Nat.fib (2 * n)) :=
    ⟨_, rfl⟩
  have ha : (a n : ℝ) = ((D.natAbs : ℤ) : ℝ) := by
    simp only [a, twiceArea, F]
    rw [show n + n = 2 * n by ring, show n + 2 * n = 3 * n by ring, show n + 3 * n = 4 * n by ring,
      show n + 4 * n = 5 * n by ring, show n + 5 * n = 6 * n by ring, hDdef]
    exact (Int.cast_natCast _).symm
  have hfib : ∀ k : ℕ, (Nat.fib (k * n) : ℝ) =
      ((goldenRatio ^ n) ^ k - (goldenConj ^ n) ^ k) * (√5)⁻¹ := by
    intro k
    rw [coe_fib_eq, div_eq_mul_inv, ← pow_mul, ← pow_mul, mul_comm n k]
  have hfib1 : (Nat.fib n : ℝ) = (goldenRatio ^ n - goldenConj ^ n) * (√5)⁻¹ := by
    rw [coe_fib_eq, div_eq_mul_inv]
  have hu : ((√5)⁻¹) ^ 2 = (1 / 5 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hG : G n = ((goldenRatio ^ n) ^ 5 + (goldenConj ^ n) ^ 5
      - goldenRatio ^ n * (goldenConj ^ n) ^ 4 - (goldenRatio ^ n) ^ 4 * goldenConj ^ n
      - 2 * (goldenRatio ^ n) ^ 3 - 2 * (goldenConj ^ n) ^ 3
      + 2 * goldenRatio ^ n * (goldenConj ^ n) ^ 2
      + 2 * (goldenRatio ^ n) ^ 2 * goldenConj ^ n) / 5 := by
    have e3 : -goldenConj ^ 3 = goldenRatio * goldenConj ^ 4 := by
      linear_combination (-goldenConj ^ 3) * goldenRatio_mul_goldenConj
    have e4 : -goldenRatio ^ 3 = goldenRatio ^ 4 * goldenConj := by
      linear_combination (-goldenRatio ^ 3) * goldenRatio_mul_goldenConj
    have e7 : -goldenConj = goldenRatio * goldenConj ^ 2 := by
      linear_combination (-goldenConj) * goldenRatio_mul_goldenConj
    have e8 : -goldenRatio = goldenRatio ^ 2 * goldenConj := by
      linear_combination (-goldenRatio) * goldenRatio_mul_goldenConj
    unfold G
    rw [e3, e4, e7, e8]
    simp only [mul_pow, ← pow_mul]
    ring_nf
  have hX : 1 ≤ goldenRatio ^ n := one_le_pow₀ one_lt_goldenRatio.le
  have hY : |goldenConj ^ n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _)
      (abs_le.mpr ⟨neg_one_lt_goldenConj.le, by linarith [goldenConj_neg]⟩)
  have hXY : goldenRatio ^ n * goldenConj ^ n = (-1) ^ n := by
    rw [← mul_pow, goldenRatio_mul_goldenConj]
  generalize goldenRatio ^ n = X at *
  generalize goldenConj ^ n = Y at *
  have hXY2 : (X * Y) ^ 2 = 1 := by
    rw [hXY, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have habs : |X * Y| = 1 := by
    rw [hXY, abs_pow, abs_neg, abs_one, one_pow]
  -- the signed determinant
  have hD : (D : ℝ) = X * Y * G n := by
    rw [hDdef]
    push_cast
    rw [hfib 3, hfib 6, hfib 2, hfib 5, hfib 4, hfib1, hG]
    linear_combination
      (((X ^ 3 - Y ^ 3) - (X - Y)) * ((X ^ 6 - Y ^ 6) - (X ^ 2 - Y ^ 2))
        - ((X ^ 5 - Y ^ 5) - (X - Y)) * ((X ^ 4 - Y ^ 4) - (X ^ 2 - Y ^ 2))) * hu
      + (-(X * Y * (X - Y) ^ 2 * (X + Y)) / 5) * hXY2
  -- nonnegativity of the closed form
  have hG0 : 0 ≤ G n := by
    have hs : 0 ≤ X + Y := by
      have := (abs_le.mp hY).1
      linarith
    have hq : 0 ≤ X ^ 2 + Y ^ 2 - 2 := by
      have hm : (X * Y - 1) * (X * Y + 1) = 0 := by linear_combination hXY2
      rcases mul_eq_zero.mp hm with h | h
      · nlinarith [sq_nonneg (X - Y)]
      · nlinarith [sq_nonneg (X + Y)]
    have : G n = (X - Y) ^ 2 * (X + Y) * (X ^ 2 + Y ^ 2 - 2) / 5 := by
      rw [hG]; ring
    rw [this]
    have := sq_nonneg (X - Y)
    positivity
  rw [ha, Int.natCast_natAbs, Int.cast_abs, hD, abs_mul, habs, one_mul, abs_of_nonneg hG0]

end OMA.A334995Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a334995.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have key : (OMA.S_oeis_a334995.a (k + 9) : ℝ) =
      10 * OMA.S_oeis_a334995.a (k + 8) + 31 * OMA.S_oeis_a334995.a (k + 7)
      - 190 * OMA.S_oeis_a334995.a (k + 6) - 236 * OMA.S_oeis_a334995.a (k + 5)
      + 190 * OMA.S_oeis_a334995.a (k + 4) + 31 * OMA.S_oeis_a334995.a (k + 3)
      - 10 * OMA.S_oeis_a334995.a (k + 2) - OMA.S_oeis_a334995.a (k + 1) := by
    simp only [OMA.A334995Proof.a_real]
    exact OMA.A334995Proof.G_rec k
  have e1 : k + 9 - 1 = k + 8 := by omega
  have e2 : k + 9 - 2 = k + 7 := by omega
  have e3 : k + 9 - 3 = k + 6 := by omega
  have e4 : k + 9 - 4 = k + 5 := by omega
  have e5 : k + 9 - 5 = k + 4 := by omega
  have e6 : k + 9 - 6 = k + 3 := by omega
  have e7 : k + 9 - 7 = k + 2 := by omega
  have e8 : k + 9 - 8 = k + 1 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  exact_mod_cast key
