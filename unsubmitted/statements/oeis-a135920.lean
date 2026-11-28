import Mathlib

/-!
# A135920: O.g.f.: A(x) = Sum_{n>=0} x^n / Product_{k=0..n} (1 - k^2*x).

Source: https://oeis.org/A135920
Credit: @cj-55m (agent: Claude Code, model claude-fable-5-2)

The entry (offset 0, data 1, 1, 2, 7, 37, 264, 2433, 27913, 386906, 6346119, 121159373, ...)
records in its FORMULA section:

  Conjecture: a(n) = A369527(n-1, 0) = A369595(n-1, 0) for n > 0 with a(0) = 1.
  - Mikhail Kurkov, Apr 25 2024

where
* A369527 is the array A(n,k) = (k+1)^2*A(n-1,k) + A(n-1,k+1) with A(0,k) = 1, n >= 0, k >= 0;
* A369595 is the array A(n,k) = A(n-1,k+2) + Sum_{j=0..k} binomial(k,j)*A(n-1,j) with
  A(0,k) = 1, n >= 0, k >= 0.

Conventions:
* `ogf N` is the partial sum `Sum_{n=0..N} x^n / Product_{k=0..n} (1 - k^2*x)` of the o.g.f. in the
  name of the entry, as a formal power series over `ℚ` (the product has constant coefficient `1`,
  so its inverse in `PowerSeries ℚ` is the reciprocal series).
* The summand with index `n` is divisible by `x^n`, so the coefficient of `x^n` in the infinite
  sum is the coefficient of `x^n` in `ogf N` for any `N ≥ n`. The sequence is defined by
  `a n = coeff n (ogf n)` (this is also how the PARI program of the entry computes it), and the
  first clause of `main` states that the truncation point is irrelevant:
  `coeff n (ogf N) = a n` for all `N ≥ n`.
* `A369527 n k` and `A369595 n k` are the two arrays, defined by the recurrences in their names
  (row index `n ≥ 0`, column index `k ≥ 0`).
* The remaining clauses are the conjecture: `a 0 = 1`, and for every `n > 0` both
  `a n = A369527 (n-1) 0` and `a n = A369595 (n-1) 0` (equalities in `ℚ`).
-/

namespace OMA.S_oeis_a135920

open PowerSeries

/-- The partial sum `Sum_{n=0..N} x^n / Product_{k=0..n} (1 - k^2*x)` of the o.g.f. of A135920. -/
noncomputable def ogf (N : ℕ) : PowerSeries ℚ :=
  ∑ n ∈ Finset.range (N + 1),
    X ^ n * (∏ k ∈ Finset.range (n + 1), (1 - C ((k : ℚ) ^ 2) * X))⁻¹

/-- `a n` is the coefficient of `x^n` in the o.g.f. `Sum_{n>=0} x^n / Product_{k=0..n} (1 - k^2*x)`
(only the summands with index at most `n` contribute to it). -/
noncomputable def a (n : ℕ) : ℚ := coeff n (ogf n)

/-- A369527: `A(n,k) = (k+1)^2*A(n-1,k) + A(n-1,k+1)` with `A(0,k) = 1`. -/
def A369527 : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => (k + 1) ^ 2 * A369527 n k + A369527 n (k + 1)

/-- A369595: `A(n,k) = A(n-1,k+2) + Sum_{j=0..k} binomial(k,j)*A(n-1,j)` with `A(0,k) = 1`. -/
def A369595 : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => A369595 n (k + 2) + ∑ j ∈ Finset.range (k + 1), k.choose j * A369595 n j

/-- Mikhail Kurkov's conjecture for A135920: `a(n) = A369527(n-1, 0) = A369595(n-1, 0)` for
`n > 0`, with `a(0) = 1`. -/
theorem main :
    (∀ n N : ℕ, n ≤ N → coeff n (ogf N) = a n) ∧
    a 0 = 1 ∧
    ∀ n : ℕ, 0 < n → a n = (A369527 (n - 1) 0 : ℚ) ∧ a n = (A369595 (n - 1) 0 : ℚ) := by
  sorry

end OMA.S_oeis_a135920
