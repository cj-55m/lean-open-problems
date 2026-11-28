import Mathlib
/-- IMO 2020 P2. a ≥ b ≥ c ≥ d > 0, a+b+c+d = 1 ⟹ (a+2b+3c+4d) a^a b^b c^c d^d < 1. -/
theorem imo2020_p2 (a b c d : ℝ) (hd0 : 0 < d) (hdc : d ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (h1 : a + b + c + d = 1) : (a + 2 * b + 3 * c + 4 * d) * a ^ a * b ^ b * c ^ c * d ^ d < 1 := by
  sorry
