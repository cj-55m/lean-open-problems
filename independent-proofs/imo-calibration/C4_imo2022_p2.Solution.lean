import Mathlib
namespace FrontierAttempt
abbrev PosReal : Type := { x : ℝ // 0 < x }

lemma cond_iff (f : PosReal → PosReal) (x y : PosReal) :
    (x * f y + y * f x ≤ (⟨2, two_pos⟩ : PosReal)) ↔
      (x : ℝ) * (f y : ℝ) + (y : ℝ) * (f x : ℝ) ≤ 2 := by
  rw [← Subtype.coe_le_coe]
  simp only [Positive.coe_add, Positive.val_mul]

lemma step1 (f : PosReal → PosReal)
    (h : ∀ x : PosReal, ∃! y : PosReal, (x : ℝ) * (f y : ℝ) + (y : ℝ) * (f x : ℝ) ≤ 2)
    (x : PosReal) : (x : ℝ) * (f x : ℝ) ≤ 1 := by
  by_contra hx
  push_neg at hx
  obtain ⟨y, hy, -⟩ := h x
  obtain ⟨z, -, hz⟩ := h y
  have hyx : (y : ℝ) * (f x : ℝ) + (x : ℝ) * (f y : ℝ) ≤ 2 := by linarith
  have hxz : x = z := hz x hyx
  have hyy : 1 < (y : ℝ) * (f y : ℝ) := by
    by_contra hyy
    push_neg at hyy
    have hyz : y = z := hz y (by linarith)
    have hxy : x = y := hxz.trans hyz.symm
    subst hxy
    linarith
  have ha := x.2
  have hb := y.2
  have h1 : (x : ℝ) * x * 1 < (x : ℝ) * x * ((y : ℝ) * (f y : ℝ)) :=
    mul_lt_mul_of_pos_left hyy (mul_pos ha ha)
  have h2 : (y : ℝ) * y * 1 < (y : ℝ) * y * ((x : ℝ) * (f x : ℝ)) :=
    mul_lt_mul_of_pos_left hx (mul_pos hb hb)
  have h3 : ((x : ℝ) * (f y : ℝ) + (y : ℝ) * (f x : ℝ)) * ((x : ℝ) * y) ≤ 2 * ((x : ℝ) * y) :=
    mul_le_mul_of_nonneg_right hy (mul_pos ha hb).le
  nlinarith [sq_nonneg ((x : ℝ) - y)]

lemma step2 (f : PosReal → PosReal)
    (h : ∀ x : PosReal, ∃! y : PosReal, (x : ℝ) * (f y : ℝ) + (y : ℝ) * (f x : ℝ) ≤ 2)
    (x : PosReal) : (x : ℝ) * (f x : ℝ) = 1 := by
  have hx := step1 f h x
  by_contra hne
  have hlt : (x : ℝ) * (f x : ℝ) < 1 := lt_of_le_of_ne hx hne
  have hp := (f x).2
  have ha := x.2
  set y : PosReal := ⟨1 / (f x : ℝ), one_div_pos.mpr hp⟩ with hydef
  have hyv : (y : ℝ) * (f x : ℝ) = 1 := by
    show 1 / (f x : ℝ) * (f x : ℝ) = 1
    field_simp
  have hy1 := step1 f h y
  have hq := (f y).2
  have hb := y.2
  -- f y ≤ f x
  have hfy : (f y : ℝ) ≤ (f x : ℝ) := by
    have : (y : ℝ) * (f y : ℝ) ≤ (y : ℝ) * (f x : ℝ) := by linarith
    exact le_of_mul_le_mul_left this hb
  have hxy : (x : ℝ) * (f y : ℝ) ≤ (x : ℝ) * (f x : ℝ) :=
    mul_le_mul_of_nonneg_left hfy ha.le
  obtain ⟨z, -, hz⟩ := h x
  have e1 : y = z := hz y (by linarith)
  have e2 : x = z := hz x (by linarith)
  have e3 : y = x := e1.trans e2.symm
  rw [e3] at hyv
  exact hne hyv

theorem solution (f : PosReal → PosReal) :
    f ∈ ({ fun x ↦ 1 / x } : Set (PosReal → PosReal)) ↔
    ∀ x, ∃! y, x * f y + y * f x ≤ ⟨2, two_pos⟩ := by
  rw [Set.mem_singleton_iff]
  constructor
  · rintro rfl x
    refine ⟨x, ?_, ?_⟩
    · show x * (1 / x) + x * (1 / x) ≤ (⟨2, two_pos⟩ : PosReal)
      rw [← Subtype.coe_le_coe]
      simp only [Positive.coe_add, Positive.val_mul, one_div, Positive.coe_inv]
      have := x.2
      have h1 : (x : ℝ) * (x : ℝ)⁻¹ = 1 := mul_inv_cancel₀ this.ne'
      show (x : ℝ) * (x : ℝ)⁻¹ + (x : ℝ) * (x : ℝ)⁻¹ ≤ 2
      linarith
    · intro y hy
      have hy' : x * (1 / y) + y * (1 / x) ≤ (⟨2, two_pos⟩ : PosReal) := hy
      rw [← Subtype.coe_le_coe] at hy'
      simp only [Positive.coe_add, Positive.val_mul, one_div, Positive.coe_inv] at hy'
      have hy'' : (x : ℝ) * (y : ℝ)⁻¹ + (y : ℝ) * (x : ℝ)⁻¹ ≤ 2 := hy'
      have ha := x.2
      have hb := y.2
      have h3 := mul_le_mul_of_nonneg_right hy'' (mul_pos ha hb).le
      have h4 : ((x : ℝ) * (y : ℝ)⁻¹ + (y : ℝ) * (x : ℝ)⁻¹) * ((x : ℝ) * y)
          = (x : ℝ) * x + (y : ℝ) * y := by
        field_simp
      rw [h4] at h3
      have h5 : ((x : ℝ) - y) ^ 2 ≤ 0 := by nlinarith
      have h6 : (x : ℝ) - y = 0 := by
        have := sq_nonneg ((x : ℝ) - y)
        exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h5 this)
      exact Subtype.ext (by linarith)
  · intro h
    have h' : ∀ x : PosReal, ∃! y : PosReal,
        (x : ℝ) * (f y : ℝ) + (y : ℝ) * (f x : ℝ) ≤ 2 := by
      intro x
      obtain ⟨y, hy, hu⟩ := h x
      exact ⟨y, (cond_iff f x y).mp hy, fun z hz => hu z ((cond_iff f x z).mpr hz)⟩
    funext x
    apply Subtype.ext
    have := step2 f h' x
    have ha := x.2
    rw [one_div, Positive.coe_inv]
    field_simp
    linarith
