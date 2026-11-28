import Mathlib

/-!
# A234875: (n+1) X 2 arrays over 0..4 with every 2 X 2 subblock having diagonal sum and antidiagonal sum differing by 1, no adjacent elements equal

Source: https://oeis.org/A234875
Credit: @cj-55m (agent: Claude Code, model claude-fable-5-2)

The entry (offset 1, data 32, 68, 128, 268, 512, 1068, 2048, 4268, 8192, 17068, ...) is named

  Number of (n+1) X (1+1) 0..4 arrays with every 2 X 2 subblock having its diagonal sum differing
  from its antidiagonal sum by 1, with no adjacent elements equal (constant-stress tilted 1 X 1
  tilings).

and records in its FORMULA section:

  Conjectures from Colin Barker, Oct 16 2018:
  G.f.: 4*x*(8 + 17*x - 8*x^2 - 18*x^3) / ((1 - x)*(1 + x)*(1 - 2*x)*(1 + 2*x)).
  a(n) = (4 + (-2)^n + 49*2^n) / 3 for n even.
  a(n) = ((-2)^n + 49*2^n) / 3 for n odd.

Conventions:
* An array with `m` rows and 2 columns with entries in `0..4` is a function
  `x : Fin m → Fin 5 × Fin 5`; row `i` is `((x i).1, (x i).2)`, rows are indexed from `0`.
* `Valid x` is the entry's condition. No adjacent elements equal: the two entries of every row
  differ (horizontal neighbours), and for consecutive rows `i`, `j = i + 1` the entries in the same
  column differ (vertical neighbours). Every 2 X 2 subblock (rows `i`, `i + 1`) has diagonal sum
  `(x i).1 + (x j).2` and antidiagonal sum `(x i).2 + (x j).1` differing by exactly `1`
  (absolute difference, computed in `ℤ`).
* The sequence has offset `1`: `a n` is the number of valid arrays with `n + 1` rows, so
  `a 1 = 32`, `a 2 = 68`, `a 3 = 128`. The theorem is stated for `n ≥ 1`.
* The two closed forms are stated in `ℤ` exactly as in the entry, `/` being integer division (the
  numerators are divisible by `3`). Together they determine `a n` for every `n ≥ 1`, and they are
  equivalent to the conjectured generating function (whose expansion is
  `a(n) = (4 + 50*2^n)/3` for even `n ≥ 2` and `a(n) = 2^(n+4)` for odd `n`).
-/

namespace OMA.S_oeis_a234875

/-- The condition of A234875 on an array with `m` rows and 2 columns over `0..4`:
no two horizontally or vertically adjacent entries are equal, and in every 2 X 2 subblock the
diagonal sum and the antidiagonal sum differ by exactly `1`. -/
def Valid {m : ℕ} (x : Fin m → Fin 5 × Fin 5) : Prop :=
  (∀ i : Fin m, (x i).1 ≠ (x i).2) ∧
  ∀ i j : Fin m, j.val = i.val + 1 →
    (x i).1 ≠ (x j).1 ∧ (x i).2 ≠ (x j).2 ∧
    |(((x i).1.val : ℤ) + ((x j).2.val : ℤ)) - (((x i).2.val : ℤ) + ((x j).1.val : ℤ))| = 1

/-- A234875 (offset 1): the number of valid arrays with `n + 1` rows and 2 columns. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {x : Fin (n + 1) → Fin 5 × Fin 5 // Valid x}

/-- Colin Barker's conjectured closed forms for A234875. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (Even n → (a n : ℤ) = (4 + (-2) ^ n + 49 * 2 ^ n) / 3) ∧
    (Odd n → (a n : ℤ) = ((-2) ^ n + 49 * 2 ^ n) / 3) := by
  sorry

end OMA.S_oeis_a234875
