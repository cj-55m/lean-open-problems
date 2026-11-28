import Mathlib

namespace OMA.W189D5

theorem T1 : ∀ d0, d0 ≤ 5 → ∀ d1, d1 ≤ 5 → (d1 ≤ 4 ∨ d0 = 0) → (d0 ≤ 1 + d1 ∧ d1 ≤ 1 + d0 ∧ 1 ≤ d0 + d1) → (if d0 ≤ 1 then 1 else 0) ≤ (if d0 % 2 = 0 then 1 else 0) + 1 := by
  decide +kernel

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 4000000 in
theorem A1 : ∀ d0, d0 ≤ 5 → ∀ d1, d1 ≤ 5 → (d1 ≤ 4 ∨ d0 = 0) → (d0 ≤ 1 + d1 ∧ d1 ≤ 1 + d0 ∧ 1 ≤ d0 + d1) → ∀ d2, d2 ≤ 5 → (d2 ≤ 4 ∨ d0 = 0) → (d0 ≤ 2 + d2 ∧ d2 ≤ 2 + d0 ∧ 2 ≤ d0 + d2) → (d1 ≤ 1 + d2 ∧ d2 ≤ 1 + d1 ∧ 1 ≤ d1 + d2) → ∀ d3, d3 ≤ 5 → (d3 ≤ 4 ∨ d0 = 0) → (d0 ≤ 3 + d3 ∧ d3 ≤ 3 + d0 ∧ 3 ≤ d0 + d3) → (d1 ≤ 2 + d3 ∧ d3 ≤ 2 + d1 ∧ 2 ≤ d1 + d3) → (d2 ≤ 1 + d3 ∧ d3 ≤ 1 + d2 ∧ 1 ≤ d2 + d3) → ∀ d4, d4 ≤ 5 → (d4 ≤ 4 ∨ d0 = 0) → (d0 ≤ 4 + d4 ∧ d4 ≤ 4 + d0 ∧ 4 ≤ d0 + d4) → (d1 ≤ 3 + d4 ∧ d4 ≤ 3 + d1 ∧ 3 ≤ d1 + d4) → (d2 ≤ 2 + d4 ∧ d4 ≤ 2 + d2 ∧ 2 ≤ d2 + d4) → (d3 ≤ 1 + d4 ∧ d4 ≤ 1 + d3 ∧ 1 ≤ d3 + d4) → ∀ d5, d5 ≤ 5 → (d5 ≤ 4 ∨ d0 = 0) → (d0 ≤ 5 + d5 ∧ d5 ≤ 5 + d0 ∧ 5 ≤ d0 + d5) → (d1 ≤ 4 + d5 ∧ d5 ≤ 4 + d1 ∧ 4 ≤ d1 + d5) → (d2 ≤ 3 + d5 ∧ d5 ≤ 3 + d2 ∧ 3 ≤ d2 + d5) → (d3 ≤ 2 + d5 ∧ d5 ≤ 2 + d3 ∧ 2 ≤ d3 + d5) → (d4 ≤ 1 + d5 ∧ d5 ≤ 1 + d4 ∧ 1 ≤ d4 + d5) → ∀ d6, d6 ≤ 5 → (d6 ≤ 4 ∨ d0 = 0) → (d0 ≤ 5 + d6 ∧ d6 ≤ 5 + d0 ∧ 5 ≤ d0 + d6) → (d1 ≤ 4 + d6 ∧ d6 ≤ 4 + d1 ∧ 4 ≤ d1 + d6) → (d2 ≤ 3 + d6 ∧ d6 ≤ 3 + d2 ∧ 3 ≤ d2 + d6) → (d3 ≤ 3 + d6 ∧ d6 ≤ 3 + d3 ∧ 3 ≤ d3 + d6) → (d4 ≤ 2 + d6 ∧ d6 ≤ 2 + d4 ∧ 2 ≤ d4 + d6) → (d5 ≤ 1 + d6 ∧ d6 ≤ 1 + d5 ∧ 1 ≤ d5 + d6) → ∀ d7, d7 ≤ 5 → (d7 ≤ 4 ∨ d0 = 0) → (d0 ≤ 1 + d7 ∧ d7 ≤ 1 + d0 ∧ 1 ≤ d0 + d7) → (d1 ≤ 1 + d7 ∧ d7 ≤ 1 + d1 ∧ 1 ≤ d1 + d7) → (d2 ≤ 2 + d7 ∧ d7 ≤ 2 + d2 ∧ 2 ≤ d2 + d7) → (d3 ≤ 3 + d7 ∧ d7 ≤ 3 + d3 ∧ 3 ≤ d3 + d7) → (d4 ≤ 3 + d7 ∧ d7 ≤ 3 + d4 ∧ 3 ≤ d4 + d7) → (d5 ≤ 4 + d7 ∧ d7 ≤ 4 + d5 ∧ 4 ≤ d5 + d7) → (d6 ≤ 4 + d7 ∧ d7 ≤ 4 + d6 ∧ 4 ≤ d6 + d7) →
    (if d2 ≤ 1 then 1 else 0) + (if d3 ≤ 1 then 1 else 0) + (if d6 ≤ 1 then 1 else 0) + (if d6 ≤ 1 then 1 else 0) + (if d7 ≤ 1 then 1 else 0) + (if d0 = 0 then 1 else 0) ≤
    (if d0 % 2 = 0 then 1 else 0) + (if d1 % 2 = 0 then 1 else 0) + (if d3 % 2 = 0 then 1 else 0) + (if d4 % 2 = 0 then 1 else 0) + (if d5 % 2 = 0 then 1 else 0) := by
  decide +kernel

end OMA.W189D5
