import OMAStatements.S_oeis_a005329
import Mathlib

namespace OMA.A005329Sol

open Polynomial Finset OMA.S_oeis_a005329

/-- The umbral linear functional sending `X ^ k` to `f k`. -/
noncomputable def L (f : ℕ → ℤ) : ℤ[X] →ₗ[ℤ] ℤ := (Polynomial.basisMonomials ℤ).constr ℤ f

lemma Lmon (f : ℕ → ℤ) (k : ℕ) (t : ℤ) : L f (monomial k t) = t * f k := by
  have h : (monomial k t : ℤ[X]) = t • (Polynomial.basisMonomials ℤ k) := by
    rw [Polynomial.coe_basisMonomials]
    simp [Polynomial.smul_monomial]
  rw [L, h, map_smul, (Polynomial.basisMonomials ℤ).constr_basis, smul_eq_mul]

lemma LC (f : ℕ → ℤ) (t : ℤ) (p : ℤ[X]) : L f (C t * p) = t * L f p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

lemma Lexp (f : ℕ → ℤ) (r : ℤ) (n j : ℕ) :
    L f (X ^ j * (C r * X + 1) ^ n) =
      ∑ m ∈ range (n + 1), (n.choose m : ℤ) * r ^ m * f (m + j) := by
  rw [add_pow, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  have h : (X ^ j * ((C r * X) ^ m * 1 ^ (n - m) * (n.choose m : ℤ[X])) : ℤ[X]) =
      monomial (m + j) ((n.choose m : ℤ) * r ^ m) := by
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, map_natCast, one_pow, mul_one]
    ring
  rw [h, Lmon]

lemma Lbin (f : ℕ → ℤ) (p : ℤ[X]) (t : ℤ) (n : ℕ) :
    L f ((p + C t) ^ n) =
      ∑ m ∈ range (n + 1), t ^ (n - m) * (n.choose m : ℤ) * L f (p ^ m) := by
  rw [add_pow, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  have h : (p ^ m * C t ^ (n - m) * (n.choose m : ℤ[X]) : ℤ[X]) =
      C (t ^ (n - m) * (n.choose m : ℤ)) * p ^ m := by
    simp only [map_mul, map_pow, map_natCast]
    ring
  rw [h, LC]

lemma a_succ (m : ℕ) : a (m + 1) = (2 ^ (m + 1) - 1) * a m := by
  unfold a
  rw [Finset.prod_Icc_succ_top (by omega)]
  ring

lemma step3 (n : ℕ) : L a ((X + 1) ^ (n + 1)) = 2 * L a ((C 2 * X + 1) ^ n) := by
  have e1 : ((X + 1) ^ (n + 1) : ℤ[X]) =
      X ^ 1 * (C 1 * X + 1) ^ n + X ^ 0 * (C 1 * X + 1) ^ n := by
    rw [map_one]; ring
  have e2 : ((C 2 * X + 1) ^ n : ℤ[X]) = X ^ 0 * (C 2 * X + 1) ^ n := by ring
  rw [e1, map_add, Lexp, Lexp, e2, Lexp, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [a_succ m]
  simp only [add_zero, one_pow]
  ring

lemma sumbb (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℤ) * L a ((C 2 * X + 1) ^ k) =
      2 ^ n * L a ((X + 1) ^ n) := by
  have h := Lbin a (C 2 * X + 1) 1 n
  have e : (C (2 : ℤ) : ℤ[X]) = 2 := map_ofNat C 2
  have e2 : (C (2 : ℤ) * X + 1 + C 1 : ℤ[X]) = C 2 * (X + 1) := by
    rw [map_one, e]; ring
  rw [e2, mul_pow, ← map_pow, LC] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro m _
  rw [one_pow, one_mul]

lemma inv (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * L a ((X + 1) ^ k) = a n := by
  have h := Lbin a (X + 1) (-1) n
  have e : (X + 1 + C (-1) : ℤ[X]) = X := by
    rw [map_neg, map_one]; ring
  rw [e, X_pow_eq_monomial, Lmon, one_mul] at h
  exact h.symm

lemma L_one : L a 1 = 1 := by
  rw [← monomial_zero_one, Lmon]
  simp [a]

lemma b_eq (n : ℕ) : b n = L a ((C 2 * X + 1) ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [b, pow_zero, L_one]
    | succ n =>
      have hF : (∑ k : Fin (n + 1), ((n + 1).choose k : ℤ) * b k) =
          ∑ k ∈ range (n + 1), ((n + 1).choose k : ℤ) * b k :=
        Fin.sum_univ_eq_sum_range (fun k => ((n + 1).choose k : ℤ) * b k) (n + 1)
      have hG : ∑ k ∈ range (n + 1), ((n + 1).choose k : ℤ) * b k =
          ∑ k ∈ range (n + 1), ((n + 1).choose k : ℤ) * L a ((C 2 * X + 1) ^ k) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [ih k (Finset.mem_range.mp hk)]
      have hs := sumbb (n + 1)
      rw [Finset.sum_range_succ, step3] at hs
      simp only [Nat.choose_self, Nat.cast_one, one_mul] at hs
      rw [b, hF, hG, ih n (Nat.lt_succ_self n)]
      linear_combination (-1 : ℤ) * hs

lemma c_eq (n : ℕ) : c n = L a ((X + 1) ^ n) := by
  cases n with
  | zero => rw [c, pow_zero, L_one]
  | succ n => rw [c, b_eq, step3]

end OMA.A005329Sol

open OMA.S_oeis_a005329 OMA.A005329Sol in
theorem OMA.solution : type_of% @OMA.S_oeis_a005329.main := by
  intro n
  refine (inv n).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [c_eq]
