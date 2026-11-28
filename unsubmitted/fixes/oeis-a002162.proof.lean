import OMAStatements.S_oeis_a002162
import Mathlib

namespace OMA.A002162

open Filter Finset
open scoped Topology

/-- The rising product `(N+1)(N+2)⋯(N+m)`. -/
noncomputable def P (m N : ℕ) : ℝ := ∏ i ∈ range m, ((N : ℝ) + 1 + i)

/-- The normalising factor `(2k)!³/(16^k k!²)`. -/
noncomputable def A (k : ℕ) : ℝ :=
  ((2 * k).factorial : ℝ) ^ 3 / (16 ^ k * (k.factorial : ℝ) ^ 2)

/-- Numerator of the WZ certificate. -/
noncomputable def pk (K x : ℝ) : ℝ :=
  x ^ 3 / 2 + (14 * K + 5) * x ^ 2 / 4 + (2 * K + 1) * (4 * K + 1) * x
    + (2 * K + 1) ^ 2 * (10 * K + 1) / 8

/-- The summand of `S k`. -/
noncomputable def T (k n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1 + k + 1) * ((n : ℝ) + 1 + k) / (P (2 * k + 1) n) ^ 2

/-- The WZ certificate: `A (k+1) * T (k+1) n - A k * T k n = G k (n+1) - G k n`. -/
noncomputable def G (k n : ℕ) : ℝ :=
  A k * (-1 : ℝ) ^ (n + k) * pk k ((n : ℝ) + 1) / (P (2 * k + 2) n) ^ 2

theorem P_pos (m N : ℕ) : 0 < P m N := prod_pos (fun i _ => by positivity)

theorem P_succ (m N : ℕ) : P (m + 1) N = P m N * ((N : ℝ) + 1 + m) := by
  unfold P; rw [prod_range_succ]

theorem P_shift (m N : ℕ) : P m (N + 1) * ((N : ℝ) + 1) = P m N * ((N : ℝ) + 1 + m) := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    rw [P_succ, P_succ]; push_cast
    linear_combination ((N : ℝ) + 1 + 1 + m) * ih

theorem P_ge (m N : ℕ) : ((N : ℝ) + 1) ^ 2 ≤ P (m + 2) N := by
  induction m with
  | zero =>
    have h : P 2 N = ((N : ℝ) + 1) * ((N : ℝ) + 2) := by
      simp only [P, prod_range_succ, prod_range_zero, one_mul, Nat.cast_zero, Nat.cast_one,
        add_zero]
      ring
    rw [h]; nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  | succ m ih =>
    rw [show m + 1 + 2 = m + 2 + 1 from rfl, P_succ]
    refine ih.trans (le_mul_of_one_le_right (P_pos _ _).le ?_)
    push_cast
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem A_nonneg (k : ℕ) : 0 ≤ A k := by unfold A; positivity

theorem A_succ (k : ℕ) : A (k + 1) = A k * ((2 * (k : ℝ) + 1) ^ 3 * ((k : ℝ) + 1) / 2) := by
  unfold A
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ]
  have h1 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem key (a s q x K r : ℝ) (hq : q ≠ 0) (hx : x ≠ 0) (h1 : x + 2 * K + 1 ≠ 0)
    (h2 : x + 2 * K + 2 ≠ 0) (hr : r * x = q * (x + 2 * K + 1) * (x + 2 * K + 2)) :
    a * ((2 * K + 1) ^ 3 * (K + 1) / 2)
        * (-s * (x + K + 1) / (q * (x + 2 * K + 1) * (x + 2 * K + 2)) ^ 2)
      = a * (s * (x + K) / q ^ 2)
        + (a * (-s) * pk K (x + 1) / r ^ 2 - a * s * pk K x / (q * (x + 2 * K + 1)) ^ 2) := by
  have hr' : r = q * (x + 2 * K + 1) * (x + 2 * K + 2) / x := by
    field_simp; exact hr
  subst hr'
  unfold pk
  field_simp
  ring

theorem T_step (k n : ℕ) :
    A (k + 1) * T (k + 1) n = A k * T k n + (G k (n + 1) - G k n) := by
  have hq : P (2 * k + 1) n ≠ 0 := (P_pos _ _).ne'
  have h1 : P (2 * k + 2) n = P (2 * k + 1) n * ((n : ℝ) + 1 + 2 * k + 1) := by
    rw [show 2 * k + 2 = 2 * k + 1 + 1 from rfl, P_succ]; push_cast; ring
  have h2 : P (2 * (k + 1) + 1) n
      = P (2 * k + 1) n * ((n : ℝ) + 1 + 2 * k + 1) * ((n : ℝ) + 1 + 2 * k + 2) := by
    rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 from rfl, P_succ, h1]; push_cast; ring
  have h3 : P (2 * k + 2) (n + 1) * ((n : ℝ) + 1)
      = P (2 * k + 1) n * ((n : ℝ) + 1 + 2 * k + 1) * ((n : ℝ) + 1 + 2 * k + 2) := by
    rw [P_shift, h1]; push_cast; ring
  have s1 : (-1 : ℝ) ^ (n + 1 + (k + 1) + 1) = -(-1) ^ (n + k) := by ring
  have s2 : (-1 : ℝ) ^ (n + 1 + k + 1) = (-1) ^ (n + k) := by ring
  have s3 : (-1 : ℝ) ^ (n + 1 + k) = -(-1) ^ (n + k) := by ring
  have hk := key (A k) ((-1) ^ (n + k)) (P (2 * k + 1) n) ((n : ℝ) + 1) k (P (2 * k + 2) (n + 1))
    hq (by positivity) (by positivity) (by positivity) h3
  unfold T G
  rw [A_succ, h2, h1, s1, s2, s3]
  push_cast
  linear_combination hk

theorem sum_step (k N : ℕ) :
    ∑ n ∈ range N, A (k + 1) * T (k + 1) n
      = ∑ n ∈ range N, A k * T k n + (G k N - G k 0) := by
  simp_rw [T_step]
  rw [sum_add_distrib, sum_range_sub]

theorem pk_nonneg {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) : 0 ≤ pk K x := by
  unfold pk; positivity

theorem pk_le {K x : ℝ} (hK : 0 ≤ K) (hx : 1 ≤ x) : pk K x ≤ pk K 1 * x ^ 3 := by
  have e1 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx (by norm_num)
  have e2 : x ≤ x ^ 3 := le_self_pow₀ hx (by norm_num)
  have e3 : 1 ≤ x ^ 3 := one_le_pow₀ hx
  have c1 : 0 ≤ (14 * K + 5) / 4 := by positivity
  have c2 : 0 ≤ (2 * K + 1) * (4 * K + 1) := by positivity
  have c3 : 0 ≤ (2 * K + 1) ^ 2 * (10 * K + 1) / 8 := by positivity
  unfold pk
  nlinarith [mul_nonneg c1 (sub_nonneg.2 e1), mul_nonneg c2 (sub_nonneg.2 e2),
    mul_nonneg c3 (sub_nonneg.2 e3)]

theorem G_bound (k n : ℕ) : |G k n| ≤ A k * pk k 1 * (1 / ((n : ℝ) + 1)) := by
  have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hx0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hK : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hP : ((n : ℝ) + 1) ^ 2 ≤ P (2 * k + 2) n := P_ge (2 * k) n
  have hP2 : ((n : ℝ) + 1) ^ 4 ≤ (P (2 * k + 2) n) ^ 2 := by
    calc ((n : ℝ) + 1) ^ 4 = (((n : ℝ) + 1) ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hP 2
  have hpos : 0 < (P (2 * k + 2) n) ^ 2 := pow_pos (P_pos _ _) 2
  have hs : |(-1 : ℝ) ^ (n + k)| = 1 := by simp
  have hpk := pk_nonneg hK hx0.le
  have hpk1 : 0 ≤ pk k 1 := pk_nonneg hK zero_le_one
  have hA := A_nonneg k
  unfold G
  rw [abs_div, abs_mul, abs_mul, hs, mul_one, abs_of_nonneg hA, abs_of_nonneg hpk,
    abs_of_pos hpos, div_le_iff₀ hpos]
  calc A k * pk k ((n : ℝ) + 1) ≤ A k * (pk k 1 * ((n : ℝ) + 1) ^ 3) :=
        mul_le_mul_of_nonneg_left (pk_le hK hx) hA
    _ = A k * pk k 1 * (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ 4 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hP2 (by positivity)

theorem G_tendsto (k : ℕ) : Tendsto (G k) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (A k * pk k 1)
  rw [mul_zero] at h
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact G_bound k n) h

theorem G_rat (k : ℕ) : ∃ q : ℚ, G k 0 = q := by
  refine ⟨((2 * k).factorial : ℚ) ^ 3 / (16 ^ k * (k.factorial : ℚ) ^ 2) * (-1) ^ (0 + k)
    * ((((0 : ℕ) : ℚ) + 1) ^ 3 / 2 + (14 * (k : ℚ) + 5) * (((0 : ℕ) : ℚ) + 1) ^ 2 / 4
      + (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 1) * (((0 : ℕ) : ℚ) + 1)
      + (2 * (k : ℚ) + 1) ^ 2 * (10 * (k : ℚ) + 1) / 8)
    / (∏ i ∈ range (2 * k + 2), (((0 : ℕ) : ℚ) + 1 + i)) ^ 2, ?_⟩
  unfold G A pk P
  push_cast
  ring

theorem T_summable (j : ℕ) : Summable (T (j + 1)) := by
  have hg : Summable (fun n : ℕ => ((j : ℝ) + 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  refine Summable.of_norm_bounded hg (fun n => ?_)
  have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hx0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hP : ((n : ℝ) + 1) ^ 2 ≤ P (2 * (j + 1) + 1) n := P_ge (2 * j + 1) n
  have hP2 : ((n : ℝ) + 1) ^ 4 ≤ (P (2 * (j + 1) + 1) n) ^ 2 := by
    calc ((n : ℝ) + 1) ^ 4 = (((n : ℝ) + 1) ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hP 2
  have hpos : 0 < (P (2 * (j + 1) + 1) n) ^ 2 := pow_pos (P_pos _ _) 2
  have hs : |(-1 : ℝ) ^ (n + 1 + (j + 1) + 1)| = 1 := by simp
  have hnum : (0 : ℝ) ≤ (n : ℝ) + 1 + ((j + 1 : ℕ) : ℝ) := by positivity
  rw [Real.norm_eq_abs]
  unfold T
  rw [abs_div, abs_mul, hs, one_mul, abs_of_nonneg hnum, abs_of_pos hpos, div_le_iff₀ hpos]
  push_cast
  have hx2 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := le_self_pow₀ hx (by norm_num)
  calc (n : ℝ) + 1 + ((j : ℝ) + 1) ≤ ((j : ℝ) + 2) * ((n : ℝ) + 1) ^ 2 := by nlinarith
    _ = ((j : ℝ) + 2) * (1 / ((n : ℝ) + 1) ^ 2) * ((n : ℝ) + 1) ^ 4 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hP2 (by positivity)

/-- The alternating harmonic series converges to `log 2` (via Abel's limit theorem). -/
theorem alt_harmonic :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, (-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (Real.log 2)) := by
  have hanti : Antitone (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    intro a b hab
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨l, hl⟩ := hanti.tendsto_alternating_series_of_tendsto_zero
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hab := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hl
  have hcont : ContinuousAt (fun x : ℝ => Real.log (1 + x) / x) 1 :=
    ContinuousAt.div ((Real.continuousAt_log (by norm_num)).comp
      (continuousAt_const.add continuousAt_id)) continuousAt_id one_ne_zero
  have hlog : Tendsto (fun x : ℝ => Real.log (1 + x) / x) (𝓝[<] 1) (𝓝 (Real.log 2)) := by
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    have e : Real.log (1 + 1) / 1 = Real.log 2 := by norm_num
    rwa [e] at h
  have hev : (fun x : ℝ => ∑' n : ℕ, (-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1)) * x ^ n)
      =ᶠ[𝓝[<] 1] (fun x : ℝ => Real.log (1 + x) / x) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hs := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -x)
      (by rw [abs_neg, abs_of_pos hx.1]; exact hx.2)).mul_left (-1 / x)
    have hfun : (fun n : ℕ => -1 / x * ((-x) ^ (n + 1) / ((n : ℝ) + 1)))
        = (fun n : ℕ => (-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1)) * x ^ n) := by
      funext n
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [neg_pow]
      field_simp
      ring
    rw [hfun] at hs
    rw [hs.tsum_eq, sub_neg_eq_add]
    ring
  rw [← tendsto_nhds_unique (hab.congr' hev) hlog]
  exact hl

theorem base_term (n : ℕ) : A 0 * T 0 n = (-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1)) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [A, T, P, mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_pow, pow_zero,
    mul_one, div_one, one_mul, range_one, prod_singleton, Nat.cast_zero, add_zero]
  field_simp
  ring

theorem lim (k : ℕ) : ∃ c : ℚ,
    Tendsto (fun N : ℕ => ∑ n ∈ range N, A k * T k n) atTop (𝓝 (Real.log 2 - c)) := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    rw [Rat.cast_zero, sub_zero]
    simp_rw [base_term]
    exact alt_harmonic
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨q, hq⟩ := G_rat k
    refine ⟨c + q, ?_⟩
    have h := hc.add ((G_tendsto k).sub_const (G k 0))
    have e : Real.log 2 - ((c + q : ℚ) : ℝ) = Real.log 2 - c + (0 - G k 0) := by
      rw [hq]; push_cast; ring
    rw [e]
    exact h.congr (fun N => (sum_step k N).symm)

end OMA.A002162

theorem OMA.solution : type_of% @OMA.S_oeis_a002162.main := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨c, hc⟩ := OMA.A002162.lim (j + 1)
  refine ⟨c, ?_⟩
  have hS : OMA.S_oeis_a002162.S (j + 1) = ∑' n, OMA.A002162.T (j + 1) n := by
    unfold OMA.S_oeis_a002162.S
    refine tsum_congr (fun n => ?_)
    simp [OMA.A002162.T, OMA.A002162.P]
  have hsum : Summable (fun n => OMA.A002162.A (j + 1) * OMA.A002162.T (j + 1) n) :=
    (OMA.A002162.T_summable j).mul_left _
  have h2 := tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hc
  rw [tsum_mul_left] at h2
  rw [hS]
  change Real.log 2 = c + OMA.A002162.A (j + 1) * _
  linarith
