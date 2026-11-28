import OMAStatements.S_oeis_a085640
import Mathlib

namespace OMA.A085640Proof

open Polynomial OMA.S_oeis_a085640

/-- Coefficients `(p, q)` of the remainder `p + q X` of `T_n` modulo `X^2 + X + 1`. -/
def pq : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | (n + 2) => (-2 * (pq (n + 1)).2 - (pq n).1, 2 * (pq (n + 1)).1 - 2 * (pq (n + 1)).2 - (pq n).2)

theorem pq_add_two (n : ℕ) : pq (n + 2) =
    (-2 * (pq (n + 1)).2 - (pq n).1, 2 * (pq (n + 1)).1 - 2 * (pq (n + 1)).2 - (pq n).2) := by
  rw [pq]

/-- The quotient of `T_n` by `X^2 + X + 1`. -/
noncomputable def Q : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 0
  | (n + 2) => 2 * X * Q (n + 1) - Q n + C (2 * (pq (n + 1)).2)

noncomputable def f2 : ℤ[X] := X ^ 2 + X + 1

theorem T_decomp : ∀ n : ℕ,
    Chebyshev.T ℤ (n : ℤ) = (C (pq n).1 + C (pq n).2 * X) + f2 * Q n
  | 0 => by simp [pq, Q]
  | 1 => by simp [pq, Q]
  | (n + 2) => by
    have h := Chebyshev.T_add_two ℤ (n : ℤ)
    have e1 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have e2 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, h, e2, T_decomp (n + 1), T_decomp n, pq_add_two, Q]
    simp only [f2, map_sub, map_mul, map_neg, map_ofNat]
    ring

theorem res_factor (g : ℤ[X]) :
    resultant (X ^ 3 - 1 : ℤ[X]) g = eval 1 g * resultant f2 g 2 g.natDegree := by
  have e : (X ^ 3 - 1 : ℤ[X]) = (X - C 1) * f2 := by
    simp only [f2, map_one]
    ring
  have d1 : (X - C (1 : ℤ)).natDegree = 1 := natDegree_X_sub_C 1
  have d2 : f2.natDegree = 2 := by
    unfold f2
    compute_degree!
  have d3 : (X ^ 3 - 1 : ℤ[X]).natDegree = 1 + 2 := by
    compute_degree!
  have h := resultant_mul_left (X - C 1) f2 g g.natDegree le_rfl
  rw [d1, d2, resultant_X_sub_C_left _ _ _ le_rfl, ← e] at h
  rw [← h, d3]

theorem res_reduce (r P : ℤ[X]) (hr : r.natDegree ≤ 1) :
    resultant f2 (r + f2 * P) 2 (r + f2 * P).natDegree = resultant f2 r 2 1 := by
  have c2 : f2.coeff 2 = 1 := by
    simp [f2, coeff_X, coeff_one]
  have d2 : f2.natDegree ≤ 2 := by
    unfold f2
    compute_degree!
  have h1 := resultant_add_right_deg f2 (r + f2 * P) 2 (r + f2 * P).natDegree
    (P.natDegree + 2) le_rfl
  have h2 := resultant_add_right_deg f2 r 2 1 ((r + f2 * P).natDegree + P.natDegree + 1) hr
  have h3 := resultant_add_mul_right f2 r P 2 ((r + f2 * P).natDegree + (P.natDegree + 2))
    (by omega) d2
  rw [c2, one_pow, one_mul] at h1 h2
  rw [← h1, h3, ← h2]
  congr 1
  omega

theorem res_lin (p q : ℤ) :
    resultant f2 (C p + C q * X) 2 1 = p ^ 2 - p * q + q ^ 2 := by
  unfold resultant
  show Matrix.det (sylvester f2 (C p + C q * X) 2 1 : Matrix (Fin 3) (Fin 3) ℤ) = _
  rw [Matrix.det_fin_three]
  have hc : ((p : ℤ[X])).coeff 1 = 0 := by
    have := coeff_C (a := p) (n := 1)
    simpa using this
  simp [sylvester, Fin.addCases, f2, coeff_X, coeff_one, hc]
  ring

/-- The norm form. -/
def N (n : ℕ) : ℤ := (pq n).1 ^ 2 - (pq n).1 * (pq n).2 + (pq n).2 ^ 2

theorem a_eq (n : ℕ) : a n = N n := by
  unfold a
  rw [res_factor, Chebyshev.T_eval_one, one_mul, T_decomp,
    res_reduce _ _ (by compute_degree), res_lin]
  rfl

theorem N_rec (n : ℕ) :
    N (n + 4) = 4 * N (n + 3) + 6 * N (n + 2) + 4 * N (n + 1) - N n := by
  have h4 := pq_add_two (n + 2)
  have h3 := pq_add_two (n + 1)
  have h2 := pq_add_two n
  simp only [N, show n + 4 = n + 2 + 2 by omega, show n + 3 = n + 1 + 2 by omega, h4, h3, h2]
  ring

theorem coeff_a (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.mk (fun n => a (n + 1))) = N (k + 1) := by
  simp [a_eq]

theorem gf :
    (1 - 4 * PowerSeries.X - 6 * PowerSeries.X ^ 2 - 4 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) *
        PowerSeries.mk (fun n => a (n + 1)) =
      1 + 3 * PowerSeries.X + 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by
  have h : (1 - 4 * PowerSeries.X - 6 * PowerSeries.X ^ 2 - 4 * PowerSeries.X ^ 3
      + PowerSeries.X ^ 4 : PowerSeries ℤ) =
      1 - PowerSeries.C 4 * PowerSeries.X ^ 1 - PowerSeries.C 6 * PowerSeries.X ^ 2
        - PowerSeries.C 4 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by
    simp only [map_ofNat]
    ring
  have h2 : (1 + 3 * PowerSeries.X + 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3
      : PowerSeries ℤ) = PowerSeries.C 1 + PowerSeries.C 3 * PowerSeries.X ^ 1
        + PowerSeries.C 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by
    simp only [map_ofNat, map_one]
    ring
  have v1 : N 1 = 1 := by decide
  have v2 : N 2 = 7 := by decide
  have v3 : N 3 = 37 := by decide
  have v4 : N 4 = 193 := by decide
  rw [h, h2]
  ext k
  simp only [sub_mul, add_mul, mul_assoc, one_mul, map_sub, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow,
    PowerSeries.coeff_C, coeff_a]
  rcases k with _ | _ | _ | _ | k
  · norm_num [v1]
  · norm_num [v1, v2]
  · norm_num [v1, v2, v3]
  · norm_num [v1, v2, v3, v4]
  · have h1 : ¬ (k + 1 + 1 + 1 + 1 = 1) := by omega
    have h2 : ¬ (k + 1 + 1 + 1 + 1 = 2) := by omega
    have h3 : ¬ (k + 1 + 1 + 1 + 1 = 3) := by omega
    have h0 : ¬ (k + 1 + 1 + 1 + 1 = 0) := by omega
    simp only [h0, h1, h2, h3, if_false, show 1 ≤ k + 1 + 1 + 1 + 1 by omega,
      show 2 ≤ k + 1 + 1 + 1 + 1 by omega, show 3 ≤ k + 1 + 1 + 1 + 1 by omega,
      show 4 ≤ k + 1 + 1 + 1 + 1 by omega, if_true,
      show k + 1 + 1 + 1 + 1 - 1 + 1 = k + 4 by omega,
      show k + 1 + 1 + 1 + 1 - 2 + 1 = k + 3 by omega,
      show k + 1 + 1 + 1 + 1 - 3 + 1 = k + 2 by omega,
      show k + 1 + 1 + 1 + 1 - 4 + 1 = k + 1 by omega,
      show k + 1 + 1 + 1 + 1 + 1 = k + 5 by omega]
    have := N_rec (k + 1)
    rw [show k + 1 + 4 = k + 5 by omega, show k + 1 + 3 = k + 4 by omega,
      show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at this
    rw [this]
    ring

end OMA.A085640Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a085640.main := OMA.A085640Proof.gf
