import Mathlib

/-!
# A199944: Number of -n..n arrays x(0..2) of 3 elements with zeroth through 2nd differences all nonzero.

Source: https://oeis.org/A199944
Credit: @cj-55m (agent: Claude Code, model claude-fable-5-2)

The entry (by R. H. Hardin, Nov 12 2011; offset 1, data 2, 36, 142, 376, 778, 1404, 2294, 3504,
5074, 7060, ...) records in its FORMULA section:

  Conjectures from Colin Barker, May 17 2018:
  G.f.: 2*x*(1 + 15*x + 19*x^2 + 13*x^3) / ((1 - x)^4*(1 + x)).
  a(n) = 6*n - 10*n^2 + 8*n^3 for n even.
  a(n) = -2 + 6*n - 10*n^2 + 8*n^3 for n odd.

Conventions:
* An array `x(0..2)` with entries in `-n..n` is a function `x : Fin 3 → ℤ` with
  `-n ≤ x i ≤ n` for every `i` (an element of `Fintype.piFinset fun _ => Finset.Icc (-n) n`).
* The zeroth differences are the entries `x 0, x 1, x 2` themselves, the first differences are
  `x 1 - x 0` and `x 2 - x 1`, and the second difference is `x 2 - 2 * x 1 + x 0`. All six of
  these numbers are required to be nonzero (for `n = 1` this leaves exactly the arrays
  `1, -1, 1` and `-1, 1, -1`, matching `a(1) = 2`).
* `a n` is the number of such arrays, defined for every `n : ℕ`. The entry has offset `1`;
  the definition gives `a 0 = 0` (no nonzero entry is available), so the g.f. of the entry,
  `Sum_{n>=1} a(n) x^n`, is the power series with coefficients `a n` for all `n ≥ 0`.
* The statement is the conjunction of the three conjectures: the g.f. identity written without
  division as `(1 - x)^4 * (1 + x) * A(x) = 2*x*(1 + 15*x + 19*x^2 + 13*x^3)` in
  `PowerSeries ℤ`, and the two closed forms (in `ℤ`) for even and for odd `n ≥ 1`.
-/

namespace OMA.S_oeis_a199944

/-- `a n` = number of arrays `x : Fin 3 → ℤ` with all entries in `-n..n` whose zeroth
differences (the entries), first differences and second difference are all nonzero. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun x =>
    (∀ i : Fin 3, x i ≠ 0) ∧ x 1 - x 0 ≠ 0 ∧ x 2 - x 1 ≠ 0 ∧ x 2 - 2 * x 1 + x 0 ≠ 0).card

/-- Colin Barker's conjectures for A199944: the g.f.
`2*x*(1 + 15*x + 19*x^2 + 13*x^3) / ((1 - x)^4*(1 + x))` and the closed forms for even and
odd `n`. -/
theorem main :
    ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) * PowerSeries.mk (fun n => (a n : ℤ)) =
      2 * PowerSeries.X *
        (1 + 15 * PowerSeries.X + 19 * PowerSeries.X ^ 2 + 13 * PowerSeries.X ^ 3)) ∧
    (∀ n : ℕ, 1 ≤ n → Even n → (a n : ℤ) = 6 * n - 10 * n ^ 2 + 8 * n ^ 3) ∧
    (∀ n : ℕ, 1 ≤ n → Odd n → (a n : ℤ) = -2 + 6 * n - 10 * n ^ 2 + 8 * n ^ 3) := by
  sorry

end OMA.S_oeis_a199944
