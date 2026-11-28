import OMAStatements.S_oeis_a056158
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a056158.main := by
  intro k
  have h1 : OMA.S_oeis_a056158.fromThree (k + 1)
      = -((k : ℤ) + 1) * OMA.S_oeis_a056158.fromThree k - 2 * ((k : ℤ) + 3) := rfl
  have h2 : OMA.S_oeis_a056158.fromThree (k + 2)
      = -(((k + 1 : ℕ) : ℤ) + 1) * OMA.S_oeis_a056158.fromThree (k + 1)
        - 2 * (((k + 1 : ℕ) : ℤ) + 3) := rfl
  have h3 : OMA.S_oeis_a056158.fromThree (k + 3)
      = -(((k + 2 : ℕ) : ℤ) + 1) * OMA.S_oeis_a056158.fromThree (k + 2)
        - 2 * (((k + 2 : ℕ) : ℤ) + 3) := rfl
  simp only [h3, h2, h1]
  push_cast
  ring
