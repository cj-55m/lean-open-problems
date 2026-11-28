import OMAStatements.S_oeis_a175243
import Mathlib

open Polynomial Finset

namespace OMA.A175243

noncomputable def al (m : ℕ) : ℝ := 1 + (m:ℝ)/2 + Real.sqrt ((1 + (m:ℝ)/2)^2 - 1)
noncomputable def be (m : ℕ) : ℝ := 1 + (m:ℝ)/2 - Real.sqrt ((1 + (m:ℝ)/2)^2 - 1)

lemma al_mul_be (m : ℕ) : al m * be m = 1 := by
  have h0 : (0:ℝ) ≤ (1 + (m:ℝ)/2)^2 - 1 := by
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have := Real.sq_sqrt h0
  unfold al be
  linear_combination -this

lemma al_add_be (m : ℕ) : al m + be m = m + 2 := by unfold al be; ring

def c (m : ℕ) : ℕ → ℤ
  | 0 => 2
  | 1 => m + 2
  | (j+2) => (m + 2) * c m (j+1) - c m j

lemma c_cast (m : ℕ) (j : ℕ) : (c m j : ℝ) = al m ^ j + be m ^ j := by
  have key : ∀ j : ℕ, (c m j : ℝ) = al m ^ j + be m ^ j ∧
      (c m (j+1) : ℝ) = al m ^ (j+1) + be m ^ (j+1) := by
    intro j
    induction j with
    | zero =>
      constructor
      · norm_num [c]
      · norm_num [c, al_add_be]
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      have e : c m (j+1+1) = (m + 2) * c m (j+1) - c m j := rfl
      rw [e]; push_cast
      linear_combination ((m:ℝ)+2) * h2 - h1 - (al m ^ (j+1) + be m ^ (j+1)) * al_add_be m
        + (al m ^ j + be m ^ j) * al_mul_be m
  exact (key j).1

lemma two_T (m n : ℕ) :
    2 * (Chebyshev.T ℝ n).eval (1 + (m:ℝ)/2) = al m ^ n + be m ^ n := by
  have key : ∀ n : ℕ, 2 * (Chebyshev.T ℝ (n:ℤ)).eval (1 + (m:ℝ)/2) = al m ^ n + be m ^ n ∧
      2 * (Chebyshev.T ℝ ((n:ℤ)+1)).eval (1 + (m:ℝ)/2) = al m ^ (n+1) + be m ^ (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · norm_num
      · simp [al_add_be]; ring
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨by push_cast; exact h2, ?_⟩
      have e : Chebyshev.T ℝ (((n+1:ℕ):ℤ)+1)
          = 2 * X * Chebyshev.T ℝ ((n:ℤ)+1) - Chebyshev.T ℝ (n:ℤ) := by
        push_cast; rw [show (n:ℤ)+1+1 = n+2 by ring]; exact Chebyshev.T_add_two ℝ n
      rw [e]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
      linear_combination (2*(1 + (m:ℝ)/2)) * h2 - h1
        - (al m ^ (n+1) + be m ^ (n+1)) * al_add_be m + (al m ^ n + be m ^ n) * al_mul_be m
  exact (key n).1

noncomputable def quad (m j : ℕ) : ℤ[X] := X^2 + (C (-(c m (j+1))) * X + C 1)

lemma quad_monic (m j : ℕ) : (quad m j).Monic :=
  monic_X_pow_add (lt_of_le_of_lt (degree_linear_le) (by norm_num))

lemma quad_natDegree (m j : ℕ) : (quad m j).natDegree = 2 := by
  have h : (C (-(c m (j+1))) * X + C 1 : ℤ[X]).natDegree < (X^2 : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]; exact lt_of_le_of_lt natDegree_linear_le (by norm_num)
  unfold quad
  rw [natDegree_add_eq_left_of_natDegree_lt h, natDegree_X_pow]

lemma quad_eval (m j : ℕ) (x : ℝ) : ((quad m j).map (Int.castRingHom ℝ)).eval x
    = x^2 - (al m ^ (j+1) + be m ^ (j+1)) * x + 1 := by
  simp [quad, c_cast]; ring

noncomputable def R (m : ℕ) : ℤ[X] := (X - C 1) * ∏ j ∈ range (m-1), quad m j

lemma R_monic (m : ℕ) : (R m).Monic :=
  (monic_X_sub_C 1).mul (monic_prod_of_monic _ _ (fun j _ => quad_monic m j))

lemma R_natDegree (m : ℕ) : (R m).natDegree = 1 + 2*(m-1) := by
  unfold R
  rw [Monic.natDegree_mul (monic_X_sub_C 1)
    (monic_prod_of_monic _ _ (fun j _ => quad_monic m j)), natDegree_X_sub_C,
    natDegree_prod_of_monic _ _ (fun j _ => quad_monic m j)]
  simp [quad_natDegree]; omega

lemma R_root (m j : ℕ) (hj : j ≤ 2*(m-1)) :
    ((R m).map (Int.castRingHom ℝ)).eval (al m ^ j * be m ^ (m-1)) = 0 := by
  have hab := al_mul_be m
  unfold R
  rw [Polynomial.map_mul, eval_mul, Polynomial.map_prod, eval_prod]
  rcases lt_trichotomy j (m-1) with h | h | h
  · obtain ⟨i, hi⟩ : ∃ i, m-1 = j + i + 1 := ⟨m-1-j-1, by omega⟩
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (i := i) (mem_range.2 (by omega))
    rw [quad_eval, hi]
    have e : al m ^ j * be m ^ (j+i+1) = be m ^ (i+1) := by
      rw [show be m ^ (j+i+1) = be m ^ j * be m ^ (i+1) by ring, ← mul_assoc, ← mul_pow, hab,
        one_pow, one_mul]
    have e2 : al m ^ (i+1) * be m ^ (i+1) = 1 := by rw [← mul_pow, hab, one_pow]
    rw [e]
    linear_combination -e2
  · apply mul_eq_zero_of_left
    have : al m ^ j * be m ^ (m-1) = 1 := by rw [h, ← mul_pow, hab, one_pow]
    rw [this]; simp
  · obtain ⟨i, rfl⟩ : ∃ i, j = (m-1) + i + 1 := ⟨j-(m-1)-1, by omega⟩
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (i := i) (mem_range.2 (by omega))
    rw [quad_eval]
    have e : al m ^ (m-1+i+1) * be m ^ (m-1) = al m ^ (i+1) := by
      rw [show al m ^ (m-1+i+1) = al m ^ (i+1) * al m ^ (m-1) by ring, mul_assoc, ← mul_pow, hab,
        one_pow, mul_one]
    have e2 : al m ^ (i+1) * be m ^ (i+1) = 1 := by rw [← mul_pow, hab, one_pow]
    rw [e]
    linear_combination -e2

lemma key_sum (Q : ℝ[X]) (x : ℝ) (n : ℕ) :
    ∑ i ∈ range (Q.natDegree+1), Q.coeff i * (((n+i : ℕ) : ℝ) * x^(n+i))
      = n * x^n * Q.eval x + x^(n+1) * Q.derivative.eval x := by
  have hd : Q.derivative.eval x = ∑ i ∈ range (Q.natDegree+1), Q.coeff i * i * x^(i-1) := by
    rw [derivative_eval]; exact sum_over_range _ (by simp)
  rw [eval_eq_sum_range, hd, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases i with
  | zero => simp; ring
  | succ i => simp only [add_tsub_cancel_right]; push_cast; ring

lemma col_eq (m N : ℕ) : OMA.S_oeis_a175243.column m N
    = ∑ j ∈ range (2*(m-1)+1), ((-1:ℝ)^(2*(m-1)-j) * (Nat.choose (2*(m-1)) j) / m)
        * ((N:ℝ) * (al m ^ j * be m ^ (m-1))^N) := by
  have hk : (al m ^ N) * (be m ^ N) = 1 := by rw [← mul_pow, al_mul_be, one_pow]
  have key : 2 * (Chebyshev.T ℝ N).eval (1 + (m:ℝ)/2) - 2 = (al m ^ N + -1)^2 * be m ^ N := by
    rw [two_T]; linear_combination (2 - al m ^ N) * hk
  unfold OMA.S_oeis_a175243.column
  rw [key, mul_pow, ← pow_mul, add_pow, Finset.sum_mul, mul_sum, sum_div]
  apply sum_congr rfl
  intro j _
  ring

end OMA.A175243

open OMA.A175243 in
theorem OMA.solution : type_of% @OMA.S_oeis_a175243.main := by
  intro m hm
  refine ⟨(R m)^2, (R_monic m).pow 2, ?_, ?_⟩
  · rw [(R_monic m).natDegree_pow, R_natDegree]; omega
  · intro n _
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ[X], Q = ((R m)^2).map (Int.castRingHom ℝ) := ⟨_, rfl⟩
    have hdeg : Q.natDegree = ((R m)^2).natDegree := by
      rw [hQ]; exact ((R_monic m).pow 2).natDegree_map _
    have hcoef : ∀ i, (((R m)^2).coeff i : ℝ) = Q.coeff i := fun i => by rw [hQ, coeff_map]; simp
    rw [← hdeg]
    simp only [hcoef, col_eq, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j hj
    have hj' : j ≤ 2*(m-1) := by have := mem_range.1 hj; omega
    have h0 : Q.eval (al m ^ j * be m ^ (m-1)) = 0 := by
      rw [hQ, Polynomial.map_pow, eval_pow, R_root m j hj']; simp
    have h1 : Q.derivative.eval (al m ^ j * be m ^ (m-1)) = 0 := by
      rw [hQ, Polynomial.map_pow, derivative_pow, eval_mul, eval_mul, eval_pow, R_root m j hj']
      simp
    have := key_sum Q (al m ^ j * be m ^ (m-1)) n
    rw [h0, h1, mul_zero, mul_zero, add_zero] at this
    rw [← mul_zero ((-1:ℝ)^(2*(m-1)-j) * (Nat.choose (2*(m-1)) j) / m), ← this, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
