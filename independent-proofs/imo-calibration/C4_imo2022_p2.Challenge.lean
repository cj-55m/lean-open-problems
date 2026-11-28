import Mathlib
namespace Imo2022P2
abbrev PosReal : Type := { x : ℝ // 0 < x }
/-- IMO 2022 P2. Determine all f : ℝ⁺ → ℝ⁺ such that for each x there is exactly one y with
x f(y) + y f(x) ≤ 2. Answer: f(x) = 1/x. -/
theorem imo2022_p2 (f : PosReal → PosReal) :
    f ∈ ({ fun x ↦ 1 / x } : Set (PosReal → PosReal)) ↔
    ∀ x, ∃! y, x * f y + y * f x ≤ ⟨2, two_pos⟩ := by
  sorry
end Imo2022P2
