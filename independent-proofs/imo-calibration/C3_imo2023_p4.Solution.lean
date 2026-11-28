import Mathlib
namespace FrontierAttempt

noncomputable def a (x : Finset.Icc 1 2023 → ℝ) (n : Finset.Icc 1 2023) : ℝ :=
  √((∑ i ∈ Finset.univ.filter (· ≤ n), x i) *
    (∑ i ∈ Finset.univ.filter (· ≤ n), (1 / x i)))

lemma L1 (S T x : ℝ) (hS : 0 ≤ S) (hT : 0 ≤ T) (hx : 0 < x) :
    √(S*T) + 1 ≤ √((S+x)*(T+1/x)) := by
  have hs := Real.sqrt_nonneg (S*T)
  have hss := Real.sq_sqrt (mul_nonneg hS hT)
  have hu : 0 ≤ S/x := by positivity
  have hv : 0 ≤ x*T := by positivity
  have huv : (S/x)*(x*T) = √(S*T)^2 := by rw [hss]; field_simp
  have key : 2*√(S*T) ≤ S/x + x*T := by nlinarith [sq_nonneg (S/x - x*T)]
  have e : (S+x)*(T+1/x) = S*T + (S/x + x*T) + 1 := by field_simp; ring
  apply Real.le_sqrt_of_sq_le
  rw [e]; nlinarith

lemma L2 (S T x : ℝ) (hS : 0 ≤ S) (hT : 0 ≤ T) (hx : 0 < x)
    (h : √((S+x)*(T+1/x)) = √(S*T) + 1) : S = x^2*T := by
  have hss := Real.sq_sqrt (mul_nonneg hS hT)
  have huv : (S/x)*(x*T) = √(S*T)^2 := by rw [hss]; field_simp
  have e : (S+x)*(T+1/x) = S*T + (S/x + x*T) + 1 := by field_simp; ring
  have hp : 0 ≤ (S+x)*(T+1/x) := by positivity
  have h2 := Real.sq_sqrt hp
  rw [h, e] at h2
  have h1 : S/x + x*T = 2*√(S*T) := by nlinarith
  have h4 : (S/x + x*T)^2 = (2*√(S*T))^2 := by rw [h1]
  have h5 : (S/x - x*T)^2 = 0 := by nlinarith
  have h6 : S/x - x*T = 0 := by simpa using h5
  have h3 : S/x = x*T := by linarith
  rw [div_eq_iff hx.ne'] at h3
  rw [h3]; ring

lemma L3 (S T x y : ℝ) (hT : 0 ≤ T) (hx : 0 < x) (hy : 0 < y)
    (h1 : S = x^2*T) (h2 : x + S = y^2*(1/x + T)) : y = x := by
  have hT' : 0 < 1/x + T := by positivity
  have h3 : x + S = x^2*(1/x + T) := by rw [h1]; field_simp
  have h4 : y^2 = x^2 := by
    apply mul_right_cancel₀ hT'.ne'
    linarith
  nlinarith [hx, hy, h4]

def F (n : ℕ) : Finset (Finset.Icc 1 2023) := Finset.univ.filter (fun i => (i:ℕ) ≤ n)

noncomputable def c (x : Finset.Icc 1 2023 → ℝ) (n : ℕ) : ℝ :=
  √((∑ i ∈ F n, x i) * (∑ i ∈ F n, 1 / x i))

lemma a_eq (x : Finset.Icc 1 2023 → ℝ) (n : ℕ) (h : n ∈ Finset.Icc 1 2023) :
    a x ⟨n, h⟩ = c x n := by
  have : (Finset.univ.filter (· ≤ (⟨n,h⟩ : Finset.Icc 1 2023))) = F n := by
    ext i; simp [F, ← Subtype.coe_le_coe]
  unfold a c; rw [this]

lemma F_succ (n : ℕ) (h : n+1 ∈ Finset.Icc 1 2023) : F (n+1) = insert ⟨n+1,h⟩ (F n) := by
  ext i
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Subtype.ext_iff]
  omega

lemma nm (n : ℕ) (h : n+1 ∈ Finset.Icc 1 2023) : (⟨n+1,h⟩ : Finset.Icc 1 2023) ∉ F n := by
  simp [F]

lemma c_step (x : Finset.Icc 1 2023 → ℝ) (hxp : ∀ i, 0 < x i) (n : ℕ)
    (h : n+1 ∈ Finset.Icc 1 2023) : c x n + 1 ≤ c x (n+1) := by
  unfold c
  rw [F_succ n h, Finset.sum_insert (nm n h), Finset.sum_insert (nm n h),
    add_comm (x ⟨n+1,h⟩) _, add_comm (1 / x ⟨n+1,h⟩) _]
  exact L1 _ _ _ (Finset.sum_nonneg fun i _ => (hxp i).le)
    (Finset.sum_nonneg fun i _ => by have := hxp i; positivity) (hxp _)

lemma c_eq (x : Finset.Icc 1 2023 → ℝ) (hxp : ∀ i, 0 < x i) (n : ℕ)
    (h : n+1 ∈ Finset.Icc 1 2023) (e : c x (n+1) = c x n + 1) :
    (∑ i ∈ F n, x i) = (x ⟨n+1,h⟩)^2 * (∑ i ∈ F n, 1 / x i) := by
  unfold c at e
  rw [F_succ n h, Finset.sum_insert (nm n h), Finset.sum_insert (nm n h),
    add_comm (x ⟨n+1,h⟩) _, add_comm (1 / x ⟨n+1,h⟩) _] at e
  exact L2 _ _ _ (Finset.sum_nonneg fun i _ => (hxp i).le)
    (Finset.sum_nonneg fun i _ => by have := hxp i; positivity) (hxp _) e

lemma two_step (x : Finset.Icc 1 2023 → ℝ) (hxp : ∀ i, 0 < x i) (hxi : x.Injective) (n : ℕ)
    (h1 : n+1 ∈ Finset.Icc 1 2023) (h2 : n+1+1 ∈ Finset.Icc 1 2023) :
    c x (n+1+1) ≠ c x n + 2 := by
  intro e
  have s1 := c_step x hxp n h1
  have s2 := c_step x hxp (n+1) h2
  have e1 : c x (n+1) = c x n + 1 := by linarith
  have e2 : c x (n+1+1) = c x (n+1) + 1 := by linarith
  have q1 := c_eq x hxp n h1 e1
  have q2 := c_eq x hxp (n+1) h2 e2
  rw [F_succ n h1, Finset.sum_insert (nm n h1), Finset.sum_insert (nm n h1)] at q2
  have := L3 _ _ _ _ (Finset.sum_nonneg fun i _ => by have := hxp i; positivity)
    (hxp _) (hxp _) q1 q2
  have := hxi this
  rw [Subtype.ext_iff] at this
  simp at this

lemma two_step' (x : Finset.Icc 1 2023 → ℝ) (hxp : ∀ i, 0 < x i) (hxi : x.Injective)
    (hxa : ∀ i : Finset.Icc 1 2023, ∃ k : ℤ, a x i = k) (n : ℕ)
    (h0 : n ∈ Finset.Icc 1 2023) (h2 : n+1+1 ∈ Finset.Icc 1 2023) :
    c x n + 3 ≤ c x (n+1+1) := by
  have h1 : n+1 ∈ Finset.Icc 1 2023 := by
    rw [Finset.mem_Icc] at *; omega
  have s1 := c_step x hxp n h1
  have s2 := c_step x hxp (n+1) h2
  have ne := two_step x hxp hxi n h1 h2
  obtain ⟨k0, e0⟩ := hxa ⟨n, h0⟩
  obtain ⟨k2, e2⟩ := hxa ⟨n+1+1, h2⟩
  rw [a_eq] at e0 e2
  rw [e0] at s1 ne ⊢
  rw [e2] at s2 ne ⊢
  have hlt : (k0:ℝ) + 2 < k2 := lt_of_le_of_ne (by linarith) (fun h => ne h.symm)
  have h3 : k0 + 2 < k2 := by exact_mod_cast hlt
  have h4 : k0 + 3 ≤ k2 := by omega
  have h5 : ((k0 + 3 : ℤ) : ℝ) ≤ k2 := by exact_mod_cast h4
  push_cast at h5
  linarith

lemma main (x : Finset.Icc 1 2023 → ℝ) (hxp : ∀ i, 0 < x i) (hxi : x.Injective)
    (hxa : ∀ i : Finset.Icc 1 2023, ∃ k : ℤ, a x i = k) :
    ∀ k : ℕ, 2*k+1 ≤ 2023 → (3*(k:ℝ)+1) ≤ c x (2*k+1) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : c x 0 + 1 ≤ c x (0+1) := c_step x hxp 0 (by simp)
    have h1 : 0 ≤ c x 0 := Real.sqrt_nonneg _
    show 3*((0:ℕ):ℝ)+1 ≤ c x (0+1)
    push_cast
    linarith
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have := two_step' x hxp hxi hxa (2*k+1) (by rw [Finset.mem_Icc]; omega)
      (by rw [Finset.mem_Icc]; omega)
    have e : 2*(k+1)+1 = 2*k+1+1+1 := by ring
    rw [e]
    push_cast
    linarith

theorem solution
    (x : Finset.Icc 1 2023 → ℝ)
    (hxp : ∀ i, 0 < x i)
    (hxi : x.Injective)
    (hxa : ∀ i : Finset.Icc 1 2023, ∃ k : ℤ, a x i = k)
    : 3034 ≤ a x ⟨2023, by simp⟩ := by
  rw [a_eq]
  have := main x hxp hxi hxa 1011 (by norm_num)
  norm_num at this
  exact this

end FrontierAttempt
