import Mathlib
namespace OMA.W189D5
theorem T1 : ∀ d0, d0 ≤ 5 → ∀ d1, d1 ≤ 5 → (d1 ≤ 4 ∨ d0 = 0) → (d0 ≤ 1 + d1 ∧ d1 ≤ 1 + d0 ∧ 1 ≤ d0 + d1) → ¬(d0 = 5 ∧ d1 = 4) → (if d0 ≤ 1 then 1 else 0) ≤ (if d0 % 2 = 0 then 1 else 0) + 1 := by
  decide +kernel
theorem T2 : ∀ d0, d0 ≤ 5 → ∀ d1, d1 ≤ 5 → (d1 ≤ 4 ∨ d0 = 0) → (d0 ≤ 1 + d1 ∧ d1 ≤ 1 + d0 ∧ 1 ≤ d0 + d1) → ∀ d2, d2 ≤ 5 → (d2 ≤ 4 ∨ d0 = 0) → (d0 ≤ 2 + d2 ∧ d2 ≤ 2 + d0 ∧ 2 ≤ d0 + d2) → (d1 ≤ 1 + d2 ∧ d2 ≤ 1 + d1 ∧ 1 ≤ d1 + d2) → (if d0 ≤ 1 then 1 else 0) ≤ (if d0 % 2 = 0 then 1 else 0) + 1 := by
  decide +kernel
theorem T3 : ∀ d0, d0 ≤ 5 → ∀ d1, d1 ≤ 5 → (d1 ≤ 4 ∨ d0 = 0) → (d0 ≤ 1 + d1 ∧ d1 ≤ 1 + d0 ∧ 1 ≤ d0 + d1) → ∀ d2, d2 ≤ 5 → (d2 ≤ 4 ∨ d0 = 0) → (d0 ≤ 2 + d2 ∧ d2 ≤ 2 + d0 ∧ 2 ≤ d0 + d2) → (d1 ≤ 1 + d2 ∧ d2 ≤ 1 + d1 ∧ 1 ≤ d1 + d2) → ∀ d3, d3 ≤ 5 → (d3 ≤ 4 ∨ d0 = 0) → (d0 ≤ 3 + d3 ∧ d3 ≤ 3 + d0 ∧ 3 ≤ d0 + d3) → (d1 ≤ 2 + d3 ∧ d3 ≤ 2 + d1 ∧ 2 ≤ d1 + d3) → (d2 ≤ 1 + d3 ∧ d3 ≤ 1 + d2 ∧ 1 ≤ d2 + d3) → (if d0 ≤ 1 then 1 else 0) ≤ (if d0 % 2 = 0 then 1 else 0) + 1 := by
  decide +kernel
set_option diagnostics true in
theorem T4 : ∀ d0, d0 ≤ 5 → ∀ d1, d1 ≤ 5 → (d1 ≤ 4 ∨ d0 = 0) → (d0 ≤ 1 + d1 ∧ d1 ≤ 1 + d0 ∧ 1 ≤ d0 + d1) → ∀ d2, d2 ≤ 5 → (d2 ≤ 4 ∨ d0 = 0) → (d0 ≤ 2 + d2 ∧ d2 ≤ 2 + d0 ∧ 2 ≤ d0 + d2) → (d1 ≤ 1 + d2 ∧ d2 ≤ 1 + d1 ∧ 1 ≤ d1 + d2) → ∀ d3, d3 ≤ 5 → (d3 ≤ 4 ∨ d0 = 0) → (d0 ≤ 3 + d3 ∧ d3 ≤ 3 + d0 ∧ 3 ≤ d0 + d3) → (d1 ≤ 2 + d3 ∧ d3 ≤ 2 + d1 ∧ 2 ≤ d1 + d3) → (d2 ≤ 1 + d3 ∧ d3 ≤ 1 + d2 ∧ 1 ≤ d2 + d3) →  ∀ d4, d4 ≤ 5 → (d4 ≤ 4 ∨ d0 = 0) → (d0 ≤ 4 + d4 ∧ d4 ≤ 4 + d0 ∧ 4 ≤ d0 + d4) → (d1 ≤ 3 + d4 ∧ d4 ≤ 3 + d1 ∧ 3 ≤ d1 + d4) → (d2 ≤ 2 + d4 ∧ d4 ≤ 2 + d2 ∧ 2 ≤ d2 + d4) → (d3 ≤ 1 + d4 ∧ d4 ≤ 1 + d3 ∧ 1 ≤ d3 + d4) → (if d0 ≤ 1 then 1 else 0) ≤ (if d0 % 2 = 0 then 1 else 0) + 1 := by
  decide +kernel
end OMA.W189D5
