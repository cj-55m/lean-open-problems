import Mathlib

/-!
# A027481: Second subdiagonal of triangle A027477, constructed from the Stirling numbers of the first kind.

Source: https://oeis.org/A027481
Credit: @cj-55m (agent: Claude Code, model claude-fable-5-2)

The entry (offset 3, data 23, 215, 1035, 3535, 9730, 23058, 48930, 95370, 173745, 299585, ...)
records in its FORMULA section:

  Conjectures from Chai Wah Wu, Apr 08 2021:
  a(n) = 7*a(n-1) - 21*a(n-2) + 35*a(n-3) - 35*a(n-4) + 21*a(n-5) - 7*a(n-6) + a(n-7) for n > 9.
  G.f.: x^3*(-13*x^2 - 54*x - 23)/(x - 1)^7.

Conventions:
* A027477 is the triangle of the square of the normalized, unsigned Stirling matrix of the first
  kind. Its FORMULA section defines it as follows: let A be the lower triangular matrix with
  entries a[i, j] = (-1)^(i+j)*s(i, j)/i! if j <= i, 0 if j > i, where s(i, j) is the Stirling
  number of the first kind, and let N be the column vector (i!^2); T is the lower triangular
  matrix A.A.N, i.e. row `i` of the matrix product `A * A` multiplied by `i!^2` (as in the
  Mathematica program of that entry). Rows and columns are indexed from `1`.
* `(-1)^(i+j)*s(i, j)` is the unsigned Stirling number of the first kind, Mathlib's
  `Nat.stirlingFirst i j` (the number of permutations of `i` elements with `j` cycles); it is `0`
  for `j > i`, so `A i j = Nat.stirlingFirst i j / i!` in `ℚ` covers both cases of the definition.
* `T i j = i!^2 * Sum_{k=1..i} A i k * A k j`, a rational number (in fact an integer); the terms
  with `k > i` of the matrix product vanish because `A` is lower triangular. For example row 3
  is `T 3 1, T 3 2, T 3 3 = 23, 12, 1`.
* The second subdiagonal consists of the entries `T n (n - 2)` for `n ≥ 3`, and the entry has
  offset `3`: `a 3 = T 3 1 = 23`, `a 4 = T 4 2 = 215`, `a 5 = T 5 3 = 1035`. For `n < 3` we set
  `a n = 0`, so the g.f. of the entry, `Sum_{n>=3} a(n) x^n`, is the power series with
  coefficients `a n` for all `n ≥ 0`.
* The statement is the conjunction of both conjectures: the order-7 linear recurrence for `n > 9`
  (in `ℚ`; all indices `n - 1, ..., n - 7` are then at least `3`), and the g.f. identity written
  without division as `(x - 1)^7 * A(x) = x^3*(-13*x^2 - 54*x - 23)` in `PowerSeries ℚ`.
-/

namespace OMA.S_oeis_a027481

/-- Entry `(i, j)` of the normalized unsigned Stirling matrix of the first kind:
`(-1)^(i+j) * s(i, j) / i!`, where `(-1)^(i+j) * s(i, j) = Nat.stirlingFirst i j`. -/
def A (i j : ℕ) : ℚ :=
  (Nat.stirlingFirst i j : ℚ) / (i.factorial : ℚ)

/-- Entry `(i, j)` of the triangle A027477: row `i` of the matrix square `A * A`, multiplied by
`i!^2` (rows and columns indexed from `1`). -/
def T (i j : ℕ) : ℚ :=
  (i.factorial : ℚ) ^ 2 * ∑ k ∈ Finset.Icc 1 i, A i k * A k j

/-- A027481 (offset 3): the second subdiagonal `a n = T n (n - 2)` for `n ≥ 3`; `a n = 0` for
`n < 3`. -/
def a (n : ℕ) : ℚ :=
  if 3 ≤ n then T n (n - 2) else 0

/-- Chai Wah Wu's conjectures for A027481: the linear recurrence for `n > 9` and the g.f.
`x^3*(-13*x^2 - 54*x - 23)/(x - 1)^7`. -/
theorem main :
    (∀ n : ℕ, 9 < n →
      a n = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4)
        + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7)) ∧
    (PowerSeries.X - 1) ^ 7 * PowerSeries.mk a =
      PowerSeries.X ^ 3 * (-13 * PowerSeries.X ^ 2 - 54 * PowerSeries.X - 23) := by
  sorry

end OMA.S_oeis_a027481
