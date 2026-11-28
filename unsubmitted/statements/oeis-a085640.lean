import Mathlib

/-!
# A085640: Resultant of the polynomial x^3-1 and the Chebyshev polynomial of the first kind T_n(x).

Source: https://oeis.org/A085640
Credit: @cj-55m (agent: Claude Code, model claude-fable-5-2)

The entry (offset 1, data 1, 7, 37, 193, 1021, 5383, 28393, 149761, 789913, 4166407, ...)
records in its FORMULA section:

  From Creighton Dement, Jan 17 2009:
  G.f.: (1+3*x+3*x^2-x^3)/(1-4*x-6*x^2-4*x^3+x^4) (conjecture).

Conventions:
* `a n` is the resultant of `X^3 - 1` and the Chebyshev polynomial of the first kind `T_n`, both
  taken in `ℤ[X]`, in this order: `Polynomial.resultant (X^3 - 1) (Polynomial.Chebyshev.T ℤ n)`,
  the determinant of the Sylvester matrix with the actual degrees `3` and `n`. This is the
  quantity `polresultant(x^3 - 1, T_n)` computed by the PARI program of the entry, and it equals
  the product of `T_n(r)` over the three complex roots `r` of `x^3 - 1`. It is defined for every
  `n : ℕ` and gives `a 1 = 1`, `a 2 = 7`, `a 3 = 37`, `a 4 = 193`, as in the data.
* The entry has offset `1`, and the expansion of the conjectured g.f. begins
  `1 + 7*x + 37*x^2 + 193*x^3 + ...`, i.e. it lists the data starting from the constant term.
  So the g.f. is read as `Sum_{n>=0} a(n+1) x^n`, the power series with coefficients
  `a (n + 1)`. (The value `a 0 = 1`, the resultant with the constant polynomial `T_0 = 1`, is
  not part of the entry and is not used.)
* The g.f. identity is written without division, as
  `(1 - 4*x - 6*x^2 - 4*x^3 + x^4) * A(x) = 1 + 3*x + 3*x^2 - x^3` in `PowerSeries ℤ`.
-/

namespace OMA.S_oeis_a085640

/-- `a n` = resultant of `X^3 - 1` and the Chebyshev polynomial of the first kind `T_n`, over
`ℤ`. -/
noncomputable def a (n : ℕ) : ℤ :=
  Polynomial.resultant (Polynomial.X ^ 3 - 1 : Polynomial ℤ) (Polynomial.Chebyshev.T ℤ (n : ℤ))

/-- Creighton Dement's conjecture for A085640: the g.f. of the data `a(1), a(2), ...` is
`(1 + 3*x + 3*x^2 - x^3) / (1 - 4*x - 6*x^2 - 4*x^3 + x^4)`. -/
theorem main :
    (1 - 4 * PowerSeries.X - 6 * PowerSeries.X ^ 2 - 4 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) *
        PowerSeries.mk (fun n => a (n + 1)) =
      1 + 3 * PowerSeries.X + 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by
  sorry

end OMA.S_oeis_a085640
