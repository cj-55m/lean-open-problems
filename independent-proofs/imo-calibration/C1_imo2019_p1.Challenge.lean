import Mathlib
/-- IMO 2019 P1. Determine all f : ℤ → ℤ with f(2a) + 2 f(b) = f(f(a+b)). -/
theorem imo2019_p1 (f : ℤ → ℤ) :
    (∀ a b, f (2 * a) + 2 * (f b) = f (f (a + b))) ↔
      f ∈ ({ f | (∀ z, f z = 0) ∨ ∃ c, ∀ z, f z = 2 * z + c } : Set (ℤ → ℤ)) := by
  sorry
