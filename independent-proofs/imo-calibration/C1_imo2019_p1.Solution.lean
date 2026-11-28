import Mathlib
namespace FrontierAttempt

theorem solution (f : ℤ → ℤ) :
    (∀ a b, f (2 * a) + 2 * (f b) = f (f (a + b))) ↔
      f ∈ ({ f | (∀ z, f z = 0) ∨ ∃ c, ∀ z, f z = 2 * z + c } : Set (ℤ → ℤ)) := by
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h
    have h1 : ∀ b, f 0 + 2 * f b = f (f b) := fun b => by simpa using h 0 b
    have h2 : ∀ a, f (2 * a) + 2 * f 0 = f (f a) := fun a => by simpa using h a 0
    have h3 : ∀ a b, f a + f b = f (a + b) + f 0 := by
      intro a b
      have := h a b
      have := h1 (a + b)
      have := h2 a
      have := h1 a
      linarith
    have h4 : ∀ n, f n = n * (f 1 - f 0) + f 0 := by
      intro n
      induction n using Int.induction_on with
      | zero => simp
      | succ i ih =>
        have := h3 i 1
        linarith
      | pred i ih =>
        have := h3 (-(i : ℤ) - 1) 1
        have e : -(i : ℤ) - 1 + 1 = -i := by ring
        rw [e] at this
        linarith
    have e0 := h1 0
    rw [h4 (f 0)] at e0
    have e1 := h1 1
    rw [h4 (f 1)] at e1
    have hm : (f 1 - f 0) * (f 1 - f 0 - 2) = 0 := by
      linear_combination e0 - e1
    rcases mul_eq_zero.mp hm with hm | hm
    · left
      intro z
      have hz := h4 z
      rw [hm] at hz e0
      linarith
    · right
      refine ⟨f 0, fun z => ?_⟩
      have h2' : f 1 - f 0 = 2 := by linarith
      have hz := h4 z
      rw [h2'] at hz
      linarith
  · rintro (h | ⟨c, h⟩) a b
    · simp [h]
    · simp only [h]
      ring
end FrontierAttempt
