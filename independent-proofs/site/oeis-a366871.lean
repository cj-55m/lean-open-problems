import OMAStatements.S_oeis_a366871
import Mathlib

-- Problem oeis-a366871: A366871, a(0) = 0, a(n) = n - a(floor(a(n-1)/5)); a(n) ~ c n.

/-! Write `c = (3√5 - 5)/2`, the positive root of `c^2 = 5 - 5c`, with `0.85 ≤ c ≤ 0.86`.
The recurrence gives `a n ≤ n`, so with `m = a k / 5` we have `5 m ≤ k`, `a m ≤ k + 1` and the
natural subtraction is exact: `a (k+1) = k + 1 - a m`. Writing `a k = 5 m + ρ` with `0 ≤ ρ ≤ 4`
and using `c^2 = 5 - 5c`, the error `e n = a n - c n` satisfies the exact identity
`e (k+1) = (1 - c) + c ρ / 5 - (c/5) e k - e m`.
Since `√m ≤ 0.45 √(k+1)`, strong induction gives `|e n| ≤ 3 √n`
(the step needs `0.15 + 0.688 + 0.516 √(k+1) + 1.35 √(k+1) ≤ 3 √(k+1)`).
Hence `a n - c n = O(√n) = o(n) = o(c n)`, which is the claimed asymptotic equivalence. -/

namespace OMA.A366871

/-- G1. `c^2 = 5 - 5c` for `c = (3√5 - 5)/2`. -/
theorem c_sq : (3 * Real.sqrt 5 - 5) / 2 * ((3 * Real.sqrt 5 - 5) / 2)
    = 5 - 5 * ((3 * Real.sqrt 5 - 5) / 2) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- G1. Numeric enclosure of `c`. -/
theorem c_bounds : (0.85 : ℝ) ≤ (3 * Real.sqrt 5 - 5) / 2 ∧ (3 * Real.sqrt 5 - 5) / 2 ≤ 0.86 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

/-- G1. `a n ≤ n`. -/
theorem a_le (a : ℕ → ℕ) (h0 : a 0 = 0) (hr : ∀ n : ℕ, 1 ≤ n → a n = n - a (a (n - 1) / 5))
    (n : ℕ) : a n ≤ n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h, h0]
  · rw [hr n h]; exact Nat.sub_le _ _

/-- G1. The truncated subtraction is exact: real-cast recurrence. -/
theorem cast_rec (a : ℕ → ℕ) (h0 : a 0 = 0)
    (hr : ∀ n : ℕ, 1 ≤ n → a n = n - a (a (n - 1) / 5)) (k : ℕ) :
    (a (k + 1) : ℝ) = (k : ℝ) + 1 - (a (a k / 5) : ℝ) := by
  have hrec := hr (k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hrec
  have hak := a_le a h0 hr k
  have ham := a_le a h0 hr (a k / 5)
  have hmk : 5 * (a k / 5) ≤ k := by omega
  rw [hrec]; push_cast [Nat.cast_sub (show a (a k / 5) ≤ k + 1 by omega)]; ring

/-- G2. `5 m ≤ k → √m ≤ 0.45 √(k+1)`. -/
theorem sqrt_fifth (m k : ℕ) (hmk : 5 * m ≤ k) :
    Real.sqrt m ≤ 0.45 * Real.sqrt ((k : ℝ) + 1) := by
  rw [show (0.45 : ℝ) * Real.sqrt ((k : ℝ) + 1) = Real.sqrt (0.45 ^ 2 * ((k : ℝ) + 1)) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_le_sqrt
  have : (5 * m : ℝ) ≤ k := by exact_mod_cast hmk
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith

/-- G2. Pure real inequality behind the induction step. -/
theorem step_real (c ek em ρ sk s : ℝ) (hclo : 0.85 ≤ c) (hchi : c ≤ 0.86)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 4) (hsk0 : 0 ≤ sk) (hsk : sk ≤ s) (hs1 : 1 ≤ s)
    (hek : |ek| ≤ 3 * sk) (hem : |em| ≤ 3 * (0.45 * s)) :
    |(1 - c) + c * ρ / 5 - (c / 5) * ek - em| ≤ 3 * s := by
  rw [abs_le] at hek hem ⊢
  obtain ⟨e1l, e1u⟩ := hek
  obtain ⟨eml, emu⟩ := hem
  have hcρ : c * ρ ≤ 0.86 * 4 := mul_le_mul hchi hρ hρ0 (by norm_num)
  have hcρ0 : 0 ≤ c * ρ := mul_nonneg (by linarith) hρ0
  have hc5 : 0 ≤ c / 5 := by linarith
  have hc5' : c / 5 ≤ 0.172 := by linarith
  have hS : 0 ≤ 3 * sk := by linarith
  have p1 : (c / 5) * ek ≤ 0.172 * (3 * s) :=
    calc (c / 5) * ek ≤ (c / 5) * (3 * sk) := mul_le_mul_of_nonneg_left e1u hc5
      _ ≤ 0.172 * (3 * sk) := mul_le_mul_of_nonneg_right hc5' hS
      _ ≤ 0.172 * (3 * s) := by linarith
  have p2 : -(0.172 * (3 * s)) ≤ (c / 5) * ek :=
    calc -(0.172 * (3 * s)) ≤ -(0.172 * (3 * sk)) := by linarith
      _ ≤ -((c / 5) * (3 * sk)) := by linarith [mul_le_mul_of_nonneg_right hc5' hS]
      _ = (c / 5) * (-(3 * sk)) := by ring
      _ ≤ (c / 5) * ek := mul_le_mul_of_nonneg_left e1l hc5
  constructor <;> linarith

/-- G2. Exact error identity, with `m = a k / 5`, `ρ = a k % 5`. -/
theorem err_identity (a : ℕ → ℕ) (h0 : a 0 = 0)
    (hr : ∀ n : ℕ, 1 ≤ n → a n = n - a (a (n - 1) / 5)) (k : ℕ) :
    (a (k + 1) : ℝ) - (3 * Real.sqrt 5 - 5) / 2 * ((k : ℝ) + 1)
      = (1 - (3 * Real.sqrt 5 - 5) / 2) + (3 * Real.sqrt 5 - 5) / 2 * ((a k % 5 : ℕ) : ℝ) / 5
        - ((3 * Real.sqrt 5 - 5) / 2 / 5) * ((a k : ℝ) - (3 * Real.sqrt 5 - 5) / 2 * k)
        - ((a (a k / 5) : ℝ) - (3 * Real.sqrt 5 - 5) / 2 * ((a k / 5 : ℕ) : ℝ)) := by
  have hdec : (a k : ℝ) = 5 * ((a k / 5 : ℕ) : ℝ) + ((a k % 5 : ℕ) : ℝ) := by
    have : a k = 5 * (a k / 5) + a k % 5 := by omega
    exact_mod_cast this
  rw [cast_rec a h0 hr k, hdec]
  linear_combination (-(k : ℝ) / 5) * c_sq

/-- G3. Key bound `|a n - c n| ≤ 3 √n`. -/
theorem key (a : ℕ → ℕ) (h0 : a 0 = 0) (hr : ∀ n : ℕ, 1 ≤ n → a n = n - a (a (n - 1) / 5)) :
    ∀ n : ℕ, |(a n : ℝ) - (3 * Real.sqrt 5 - 5) / 2 * n| ≤ 3 * Real.sqrt n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [h0]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hak := a_le a h0 hr k
      have hmk : 5 * (a k / 5) ≤ k := by omega
      have e1 := ih k (by omega)
      have em := ih (a k / 5) (by omega)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hρ : ((a k % 5 : ℕ) : ℝ) ≤ 4 := by
        have : a k % 5 ≤ 4 := by omega
        exact_mod_cast this
      push_cast
      rw [err_identity a h0 hr k]
      exact step_real _ _ _ _ (Real.sqrt k) (Real.sqrt ((k : ℝ) + 1)) c_bounds.1 c_bounds.2
        (Nat.cast_nonneg _) hρ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith))
        (by rw [Real.one_le_sqrt]; linarith) e1
        (em.trans (by linarith [sqrt_fifth (a k / 5) k hmk]))

/-- G3. `√n = o(n)` along naturals. -/
theorem sqrt_isLittleO :
    (fun n : ℕ => Real.sqrt n) =o[Filter.atTop] (fun n : ℕ => (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (1 / ε ^ 2))] with n hn
  have hn' : 1 / ε ^ 2 ≤ (n : ℝ) := Nat.ceil_le.mp hn
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have h1e : 1 / ε ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, one_pow]; exact hn'
  rw [Real.norm_of_nonneg hs0, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have : 1 ≤ ε * Real.sqrt n := by
    have := mul_le_mul_of_nonneg_left h1e hε.le
    rwa [mul_one_div_cancel hε.ne'] at this
  calc Real.sqrt n = 1 * Real.sqrt n := by ring
    _ ≤ (ε * Real.sqrt n) * Real.sqrt n := mul_le_mul_of_nonneg_right this hs0
    _ = ε * n := by rw [mul_assoc, hss]

/-- G3. `n = O(c n)`. -/
theorem nat_isBigO_c : (fun n : ℕ => (n : ℝ)) =O[Filter.atTop]
    (fun n : ℕ => (3 * Real.sqrt 5 - 5) / 2 * (n : ℝ)) := by
  have hcpos : (0 : ℝ) < (3 * Real.sqrt 5 - 5) / 2 := by linarith [c_bounds.1]
  apply Asymptotics.IsBigO.of_bound (((3 * Real.sqrt 5 - 5) / 2)⁻¹)
  filter_upwards with n
  rw [norm_mul, ← mul_assoc, Real.norm_of_nonneg hcpos.le, inv_mul_cancel₀ hcpos.ne', one_mul]

/-- G3. `a n - c n = O(√n)`. -/
theorem err_isBigO_sqrt (a : ℕ → ℕ) (h0 : a 0 = 0)
    (hr : ∀ n : ℕ, 1 ≤ n → a n = n - a (a (n - 1) / 5)) :
    (fun n : ℕ => (a n : ℝ) - (3 * Real.sqrt 5 - 5) / 2 * (n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => Real.sqrt n) := by
  apply Asymptotics.IsBigO.of_bound 3
  filter_upwards with n
  simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using key a h0 hr n

end OMA.A366871

theorem OMA.solution : type_of% @OMA.S_oeis_a366871.main := by
  intro a h0 hr
  rw [Asymptotics.IsEquivalent]
  exact ((OMA.A366871.err_isBigO_sqrt a h0 hr).trans_isLittleO OMA.A366871.sqrt_isLittleO).trans_isBigO
    OMA.A366871.nat_isBigO_c
