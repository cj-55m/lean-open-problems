import Mathlib

/-!
# A221466: Number of 0..n arrays of length 7 with each element unequal to at least one neighbor, starting with 0.

Source: https://oeis.org/A221466
Credit: @cj-55m (agent: Claude Code, model claude-fable-5-2)

The entry (offset 1, data 8, 240, 1944, 8960, 30000, 81648, 192080, 405504, 787320, 1430000, ...)
records in its FORMULA section:

  Conjectures from Colin Barker, Aug 05 2018:
  G.f.: 8*x*(1 + 23*x + 54*x^2 + 14*x^3 - 2*x^4) / (1 - x)^7.
  a(n) = 7*a(n-1) - 21*a(n-2) + 35*a(n-3) - 35*a(n-4) + 21*a(n-5) - 7*a(n-6) + a(n-7) for n>7.

Conventions:
* An array of length 7 with entries in `0..n` is a function `x : Fin 7 → Fin (n + 1)`
  (positions `0, 1, 2, 3, 4, 5, 6`). It starts with `0` when `x 0 = 0`.
* Positions `i` and `j` are neighbors when they are adjacent, i.e. `j + 1 = i` or `i + 1 = j`;
  the two end positions have a single neighbor each. Each element is unequal to at least one
  neighbor when every position `i` has a neighbor `j` with `x i ≠ x j`.
* `a n` is the number of such arrays, defined for every `n : ℕ`. The entry has offset `1`;
  the definition gives `a 0 = 0` (the only array is constant), so the g.f. of the entry,
  `Sum_{n>=1} a(n) x^n`, is the power series with coefficients `a n` for all `n ≥ 0`.
* The statement is the conjunction of both conjectures: the order-7 linear recurrence for
  `n > 7` (in `ℤ`), and the g.f. identity written without division as
  `(1 - x)^7 * A(x) = 8*x*(1 + 23*x + 54*x^2 + 14*x^3 - 2*x^4)` in `PowerSeries ℤ`.
-/

namespace OMA.S_oeis_a221466

/-- `a n` = number of arrays `x : Fin 7 → Fin (n + 1)` with `x 0 = 0` in which every element
differs from at least one of its (adjacent) neighbors. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 7 → Fin (n + 1))).filter fun x =>
    x 0 = 0 ∧ ∀ i : Fin 7, ∃ j : Fin 7, (j.val + 1 = i.val ∨ i.val + 1 = j.val) ∧ x i ≠ x j).card

/-- Colin Barker's conjectures for A221466: the linear recurrence for `n > 7` and the g.f.
`8*x*(1 + 23*x + 54*x^2 + 14*x^3 - 2*x^4) / (1 - x)^7`. -/
theorem main :
    (∀ n : ℕ, 7 < n →
      (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4)
        + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7)) ∧
    (1 - PowerSeries.X) ^ 7 * PowerSeries.mk (fun n => (a n : ℤ)) =
      8 * PowerSeries.X * (1 + 23 * PowerSeries.X + 54 * PowerSeries.X ^ 2
        + 14 * PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 4) := by
  sorry

end OMA.S_oeis_a221466
