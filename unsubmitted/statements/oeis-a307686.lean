import Mathlib

/-!
# A307686: Sum of the smallest side lengths of all integer-sided triangles with perimeter n.

Source: https://oeis.org/A307686
Credit: @cj-55m (agent: Claude Code, model claude-fable-5-2)

The entry (offset 1, data 0, 0, 1, 0, 1, 2, 3, 2, 6, 5, 9, 9, 13, 13, 22, 18, 27, 29, 38, 35, ...)
records in its FORMULA section:

  Conjectures from Colin Barker, May 12 2019:
  G.f.: x^3*(1 + x + x^2 + x^3 + x^4 + x^5 + x^6) / ((1 - x)^4*(1 + x)^3*(1 + x^2)^2*(1 + x + x^2)^2).
  a(n) = -a(n-1) + 2*a(n-3) + 4*a(n-4) + 2*a(n-5) - a(n-6) - 5*a(n-7) - 5*a(n-8) - a(n-9)
    + 2*a(n-10) + 4*a(n-11) + 2*a(n-12) - a(n-14) - a(n-15) for n>15.

Conventions:
* An integer-sided triangle with perimeter `n` is a triple of positive integers `(x, y, z)` with
  `x ≤ y ≤ z` (triangles are counted up to reordering of the sides), `x + y + z = n`, and the strict
  triangle inequality `z < x + y` (degenerate triangles are not counted; e.g. the entry has
  `a(4) = 0`, so `(1, 1, 2)` is excluded). Its smallest side length is `x`.
* `a n` is the sum of `x` over all such triples, defined for every `n : ℕ`. This is the entry's
  formula `a(n) = Sum_{k=1..floor(n/3)} Sum_{i=k..floor((n-k)/2)} sign(floor((i+k)/(n-i-k+1))) * k`,
  whose summand is `k` exactly when `(k, i, n-i-k)` is such a triangle.
* The entry has offset `1`; the definition gives `a 0 = 0` (there is no triangle with perimeter
  `0`), so the g.f. of the entry, `Sum_{n>=1} a(n) x^n`, is the power series with coefficients
  `a n` for all `n ≥ 0`.
* The statement is the conjunction of both conjectures: the g.f. identity written without division
  as `(1 - x)^4*(1 + x)^3*(1 + x^2)^2*(1 + x + x^2)^2 * A(x) = x^3*(1 + x + ... + x^6)` in
  `PowerSeries ℤ`, and the order-15 linear recurrence for `n > 15` (in `ℤ`; for `n > 15` all the
  indices `n - 1, ..., n - 15` are at least `1`).
-/

namespace OMA.S_oeis_a307686

/-- `a n` = sum of the smallest side `x` over all integer triples `1 ≤ x ≤ y ≤ z` with
`x + y + z = n` and `z < x + y` (the integer-sided triangles with perimeter `n`). -/
def a (n : ℕ) : ℕ :=
  ∑ t ∈ ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    fun t : ℕ × ℕ × ℕ =>
      1 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n ∧ t.2.2 < t.1 + t.2.1),
    t.1

/-- Colin Barker's conjectures for A307686: the g.f.
`x^3*(1 + x + x^2 + x^3 + x^4 + x^5 + x^6) / ((1 - x)^4*(1 + x)^3*(1 + x^2)^2*(1 + x + x^2)^2)`
and the order-15 linear recurrence for `n > 15`. -/
theorem main :
    ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 3 * (1 + PowerSeries.X ^ 2) ^ 2
        * (1 + PowerSeries.X + PowerSeries.X ^ 2) ^ 2 * PowerSeries.mk (fun n => (a n : ℤ)) =
      PowerSeries.X ^ 3 * (1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3
        + PowerSeries.X ^ 4 + PowerSeries.X ^ 5 + PowerSeries.X ^ 6)) ∧
    (∀ n : ℕ, 15 < n →
      (a n : ℤ) = -a (n - 1) + 2 * a (n - 3) + 4 * a (n - 4) + 2 * a (n - 5) - a (n - 6)
        - 5 * a (n - 7) - 5 * a (n - 8) - a (n - 9) + 2 * a (n - 10) + 4 * a (n - 11)
        + 2 * a (n - 12) - a (n - 14) - a (n - 15)) := by
  sorry

end OMA.S_oeis_a307686
