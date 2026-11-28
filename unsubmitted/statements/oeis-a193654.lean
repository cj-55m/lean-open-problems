import Mathlib

/-!
# A193654: Q-residue of the triangle p(n,k) = floor((n+1)(n+k+2)/2), 0 <= k <= n, where Q is the triangular array t(i,j) = 1.

Source: https://oeis.org/A193654
Credit: @cj-55m (agent: Claude Code, model claude-fable-5-2)

The entry (offset 0, data 1, 7, 28, 94, 275, 765, 2002, 5116, 12625, 30715, 73040, 172026, ...)
records in its FORMULA section:

  Conjecture: G.f.: ( -1-2*x+4*x^2+4*x^3-8*x^5 ) / ( (1+x)*(2*x+1)*(x-1)^2*(2*x-1)^3 ).
  - R. J. Mathar, Feb 19 2015

Conventions:
* The sequence is indexed from `0`, as in the entry (offset 0).
* Q-residue (defined in A193649): for a vector `p = (p(0), ..., p(n))`, read as the polynomial
  `p(0)*x^n + ... + p(n)`, the Q-downstep replaces each `x^m` (`m ≥ 1`) by
  `q(m-1,x) = t(m-1,0)*x^(m-1) + ... + t(m-1,m-1)`, and the Q-residue is the constant obtained after
  `n` downsteps. Since the downstep is linear, the Q-residue of `p` is `Sum_{k=0..n} p(k)*r(n-k)`,
  where `r(m)` is the Q-residue of `x^m`: `r(0) = 1` and
  `r(m) = Sum_{i=0..m-1} t(m-1,i)*r(m-1-i)`. This is exactly the entry's Mathematica program
  (`r[0] = 1; r[k_] := Sum[q[k-1,i] r[k-1-i], {i,0,k-1}]`, `v[n_] := Sum[p[n,k] r[n-k], {k,0,n}]`),
  and it is the definition used here, with `t(i,j) = 1` (`q[n_, k_] := 1`).
* The triangle is `p(n,k) = floor((n+1)*(n+k+2)/2)`, as in the entry's Mathematica program
  (`p[n_, k_] := Floor[(n + 1) (n + k + 2)/2]`). The entry's name prints this as
  `floor((n+1)/(n+k+2)/2)`, which would be identically `0`; the product reading is the one that
  reproduces the DATA (1, 7, 28, 94, ...). The floor is natural-number division by `2`.
* The generating function claim `A(x) = N(x)/D(x)` is stated in the ring of formal power series
  over `ℤ` in the equivalent denominator-free form `A(x) * D(x) = N(x)`, where
  `D(x) = (1+x)*(2*x+1)*(x-1)^2*(2*x-1)^3` has constant coefficient `-1` and is therefore
  invertible, so this determines `A(x)` uniquely.
-/

namespace OMA.S_oeis_a193654

open PowerSeries

/-- `r m` is the Q-residue of `x^m` for the all-ones array `Q`: `r(0) = 1` and
`r(k+1) = Sum_{i=0..k} t(k,i) * r(k-i)` with `t(k,i) = 1`. -/
def r : ℕ → ℤ
  | 0 => 1
  | k + 1 => ∑ i ∈ Finset.range (k + 1), r (k - i)

/-- The triangle `p(n,k) = floor((n+1)*(n+k+2)/2)`, `0 ≤ k ≤ n`. -/
def p (n k : ℕ) : ℤ := (((n + 1) * (n + k + 2) / 2 : ℕ) : ℤ)

/-- A193654: `a n` is the Q-residue of row `n` of the triangle `p`, that is
`Sum_{k=0..n} p(n,k) * r(n-k)`. -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), p n k * r (n - k)

/-- The conjecture of A193654 (R. J. Mathar): the generating function of `a` is
`(-1-2*x+4*x^2+4*x^3-8*x^5) / ((1+x)*(2*x+1)*(x-1)^2*(2*x-1)^3)`. -/
theorem main :
    (mk a : PowerSeries ℤ) * ((1 + X) * (2 * X + 1) * (X - 1) ^ 2 * (2 * X - 1) ^ 3)
      = -1 - 2 * X + 4 * X ^ 2 + 4 * X ^ 3 - 8 * X ^ 5 := by
  sorry

end OMA.S_oeis_a193654
