import OMAStatements.S_oeis_a135920
import Mathlib

namespace OMA.A135920Proof

open PowerSeries Finset OMA.S_oeis_a135920

/-- The factor `1 - k^2 x`. -/
noncomputable def f (k : ℕ) : PowerSeries ℚ := 1 - C ((k : ℚ) ^ 2) * X

/-- Its reciprocal. -/
noncomputable def g (k : ℕ) : PowerSeries ℚ := (f k)⁻¹

theorem const_f (k : ℕ) : constantCoeff (f k) = 1 := by simp [f]

theorem f_mul_g (k : ℕ) : f k * g k = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [const_f]; exact one_ne_zero)

theorem g_zero : g 0 = 1 := by
  have h0 : f 0 = 1 := by simp [f]
  have h := f_mul_g 0
  rw [h0, one_mul] at h
  exact h

theorem inv_prod (h : ℕ → ℕ) (n : ℕ) :
    (∏ i ∈ range n, f (h i))⁻¹ = ∏ i ∈ range n, g (h i) := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one]
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ => by rw [mul_comm]; exact f_mul_g _)
  · rw [map_prod]
    simp [const_f]

theorem coeff_mul_f (P : PowerSeries ℚ) (k n : ℕ) :
    coeff (n + 1) (P * f k) = coeff (n + 1) P - (k : ℚ) ^ 2 * coeff n P := by
  have e : P * f k = P - C ((k : ℚ) ^ 2) * (P * X) := by
    unfold f
    ring
  rw [e, map_sub, coeff_C_mul, coeff_succ_mul_X]

/-- Central factorial numbers: `T n m = [x^n] x^m / ((1 - x)(1 - 4x)...(1 - m^2 x))`. -/
def T : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, m + 1 => ((m : ℚ) + 1) ^ 2 * T n (m + 1) + T n m

theorem T_zero : ∀ n m : ℕ, n < m → T n m = 0 := by
  intro n
  induction n with
  | zero =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp [T]
  | succ n ih =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [T, ih (m' + 1) (by omega), ih m' (by omega)]
    simp

/-- The `m`-th summand of the o.g.f. -/
noncomputable def F (m : ℕ) : PowerSeries ℚ := X ^ m * ∏ k ∈ range (m + 1), g k

theorem F_zero : F 0 = 1 := by simp [F, g_zero]

theorem F_rec (m : ℕ) : F (m + 1) * f (m + 1) = X * F m := by
  unfold F
  rw [prod_range_succ _ (m + 1)]
  linear_combination (X ^ (m + 1) * ∏ k ∈ range (m + 1), g k) * f_mul_g (m + 1)

theorem coeff_F : ∀ n m : ℕ, coeff n (F m) = T n m := by
  intro n
  induction n with
  | zero =>
    intro m
    cases m with
    | zero => simp [F_zero, T]
    | succ m => simp [F, T]
  | succ n ih =>
    intro m
    cases m with
    | zero => simp [F_zero, T]
    | succ m =>
      have h := congrArg (coeff (n + 1)) (F_rec m)
      rw [coeff_mul_f, coeff_succ_X_mul, ih, ih] at h
      rw [T]
      push_cast at h
      linarith

theorem ogf_eq_sum (N : ℕ) : ogf N = ∑ m ∈ range (N + 1), F m := by
  unfold ogf F
  refine sum_congr rfl (fun m _ => ?_)
  have h := inv_prod (fun i => i) (m + 1)
  simp only [f] at h
  rw [h]

theorem coeff_ogf (n N : ℕ) (h : n ≤ N) :
    coeff n (ogf N) = ∑ m ∈ range (n + 1), T n m := by
  rw [ogf_eq_sum, map_sum]
  simp only [coeff_F]
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [mem_range] at hx ⊢
    omega
  · intro x _ hx
    simp only [mem_range] at hx
    exact T_zero n x (by omega)

/-- Shifted sums `Sum_{m<N} x^m / ((1-(j+1)^2 x)...(1-(j+m+1)^2 x))`. -/
noncomputable def S (N j : ℕ) : PowerSeries ℚ :=
  ∑ m ∈ range N, X ^ m * ∏ i ∈ range (m + 1), g (j + 1 + i)

theorem S_rec (N j : ℕ) : S (N + 1) j * f (j + 1) = 1 + X * S N (j + 1) := by
  unfold S
  rw [sum_range_succ', add_mul, sum_mul, mul_sum]
  have key : ∀ m ∈ range N,
      (X ^ (m + 1) * ∏ i ∈ range (m + 1 + 1), g (j + 1 + i)) * f (j + 1) =
        X * (X ^ m * ∏ i ∈ range (m + 1), g (j + 1 + 1 + i)) := by
    intro m _
    rw [prod_range_succ']
    have e : ∏ i ∈ range (m + 1), g (j + 1 + (i + 1)) =
        ∏ i ∈ range (m + 1), g (j + 1 + 1 + i) :=
      prod_congr rfl (fun i _ => by rw [show j + 1 + (i + 1) = j + 1 + 1 + i by omega])
    rw [e]
    linear_combination
      (X ^ (m + 1) * ∏ i ∈ range (m + 1), g (j + 1 + 1 + i)) * f_mul_g (j + 1)
  rw [sum_congr rfl key]
  have h0 : (X ^ 0 * ∏ i ∈ range (0 + 1), g (j + 1 + i)) * f (j + 1) = 1 := by
    simp only [pow_zero, one_mul, zero_add, prod_range_one, add_zero]
    rw [mul_comm]
    exact f_mul_g _
  rw [h0, add_comm]

theorem coeff_S : ∀ n N j : ℕ, n < N → coeff n (S N j) = (A369527 n j : ℚ) := by
  intro n
  induction n with
  | zero =>
    intro N j hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have h := congrArg constantCoeff (S_rec N' j)
    simp [const_f] at h
    simp [A369527, h]
  | succ n ih =>
    intro N j hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have h := congrArg (coeff (n + 1)) (S_rec N' j)
    rw [coeff_mul_f, map_add, coeff_succ_X_mul, ih (N' + 1) j (by omega),
      ih N' (j + 1) (by omega)] at h
    simp [coeff_one] at h
    simp only [A369527]
    push_cast
    linarith

theorem ogf_eq (N : ℕ) : ogf N = 1 + X * S N 0 := by
  rw [ogf_eq_sum, sum_range_succ', F_zero, add_comm]
  congr 1
  unfold S
  rw [mul_sum]
  refine sum_congr rfl (fun m _ => ?_)
  unfold F
  rw [prod_range_succ', g_zero]
  have e : ∏ i ∈ range (m + 1), g (i + 1) = ∏ i ∈ range (m + 1), g (0 + 1 + i) :=
    prod_congr rfl (fun i _ => by rw [show 0 + 1 + i = i + 1 by omega])
  rw [e]
  ring

theorem B_eq : ∀ n k : ℕ,
    (A369595 n k : ℚ) = ∑ j ∈ range (n + 2), T (n + 1) j * (j : ℚ) ^ k := by
  intro n
  induction n with
  | zero =>
    intro k
    simp [A369595, sum_range_succ, T]
  | succ n ih =>
    intro k
    simp only [A369595]
    push_cast
    rw [ih]
    simp_rw [ih]
    have e1 : ∑ i ∈ range (k + 1), (k.choose i : ℚ) *
        ∑ j ∈ range (n + 2), T (n + 1) j * (j : ℚ) ^ i =
        ∑ j ∈ range (n + 2), T (n + 1) j * ((j : ℚ) + 1) ^ k := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl (fun j _ => ?_)
      rw [add_pow, Finset.mul_sum]
      refine sum_congr rfl (fun i _ => ?_)
      simp only [one_pow, mul_one]
      ring
    have hs : ∑ j ∈ range (n + 2), T (n + 1) (j + 1) * ((j : ℚ) + 1) ^ (k + 2) =
        ∑ j ∈ range (n + 2), T (n + 1) j * (j : ℚ) ^ (k + 2) := by
      have h1 := sum_range_succ' (fun j => T (n + 1) j * (j : ℚ) ^ (k + 2)) (n + 2)
      have h2 := sum_range_succ (fun j => T (n + 1) j * (j : ℚ) ^ (k + 2)) (n + 2)
      rw [h1] at h2
      have t0 : T (n + 1) 0 = 0 := by rw [T]
      rw [T_zero (n + 1) (n + 2) (by omega), t0] at h2
      push_cast at h2
      linarith
    have e2 : ∑ j ∈ range (n + 1 + 2), T (n + 1 + 1) j * (j : ℚ) ^ k =
        ∑ j ∈ range (n + 2),
          (((j : ℚ) + 1) ^ 2 * T (n + 1) (j + 1) + T (n + 1) j) * ((j : ℚ) + 1) ^ k := by
      have t0 : T (n + 1 + 1) 0 = 0 := by rw [T]
      have step : ∀ j : ℕ, T (n + 1 + 1) (j + 1) =
          ((j : ℚ) + 1) ^ 2 * T (n + 1) (j + 1) + T (n + 1) j := fun j => by rw [T]
      rw [sum_range_succ', t0]
      simp only [step]
      push_cast
      simp
    rw [e1, e2, ← hs, ← sum_add_distrib]
    refine sum_congr rfl (fun j _ => ?_)
    ring

end OMA.A135920Proof

open OMA.A135920Proof PowerSeries Finset OMA.S_oeis_a135920 in
theorem OMA.solution : type_of% @OMA.S_oeis_a135920.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n N h
    unfold a
    rw [coeff_ogf n N h, coeff_ogf n n le_rfl]
  · unfold a
    rw [coeff_ogf 0 0 le_rfl]
    simp [T]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨?_, ?_⟩
    · unfold a
      rw [ogf_eq, map_add, coeff_succ_X_mul, coeff_S m (m + 1) 0 (by omega)]
      simp [coeff_one]
    · unfold a
      rw [coeff_ogf (m + 1) (m + 1) le_rfl, Nat.add_sub_cancel, B_eq]
      simp
