import Mathlib

/-!
# A330889: a(n) is the total number of parts in all partitions of n into consecutive parts that differ by 3.

Source: https://oeis.org/A330889
Credit: @cj-55m (agent: Claude Code, model claude-fable-5-2)

The entry (offset 1, data 1, 1, 1, 1, 3, 1, 3, 1, 3, 1, 3, 4, 3, 1, 6, 1, 3, 4, 3, 1, 6, 5, ...)
records in its FORMULA section:

  Conjecture: G.f.: Sum_{n>=1} n*x^(n*(3*n-1)/2)/(1-x^n).

(The entry follows this line with an informal proof sketch by Matthew C. Russell, Nov 21 2020; the
line itself is still recorded as a conjecture.)

Conventions:
* A partition of `n` into consecutive parts that differ by 3 is a partition whose parts, in
  increasing order, are `m, m + 3, m + 6, ..., m + 3*(k-1)` for some number of parts `k ≥ 1` and
  some smallest part `m ≥ 1`; it is determined by the pair `(k, m)`, and it is a partition of `n`
  exactly when `Sum_{i=0..k-1} (m + 3*i) = n`. The one-part partition `n = n` is included
  (`k = 1`, `m = n`), as the entry's comment says. Since every part is at least 1, both `k ≤ n` and
  `m ≤ n`.
* `a n` is therefore the sum of `k` over all pairs `(k, m)` with `1 ≤ k ≤ n`, `1 ≤ m ≤ n` and
  `Sum_{i=0..k-1} (m + 3*i) = n`. For example `a 21 = 1 + 2 + 3 = 6` from `[21]`, `[9, 12]`,
  `[4, 7, 10]`, as in the entry's example. The offset is 1; with this definition `a 0 = 0`, which
  agrees with the conjectured generating function having no constant term.
* The generating function is the formal power series `Sum_{n>=0} a(n)*x^n` over the integers.
  The term of the conjectured series with index `k ≥ 1` is `k * x^(k*(3*k-1)/2) / (1 - x^k)`,
  where `k*(3*k-1)/2` is an exact (natural number) division and `1/(1 - x^k)` is the inverse of
  the power series `1 - x^k`, written `PowerSeries.invOfUnit (1 - X^k) 1` (the inverse of a power
  series whose constant coefficient is the unit `1`).
* The infinite sum is the limit of its finite sums `Sum_{k=1..N}` as `N → ∞` in the usual
  topology of formal power series (coefficientwise convergence, the integers being discrete):
  `PowerSeries.WithPiTopology`.
-/

open Filter Topology PowerSeries.WithPiTopology

namespace OMA.S_oeis_a330889

/-- A330889 (offset 1): the total number of parts in all partitions of `n` into consecutive parts
that differ by 3, i.e. the sum of `k` over all pairs `(k, m)` (number of parts, smallest part)
with `m + (m + 3) + ... + (m + 3*(k-1)) = n`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 n,
    if ∑ i ∈ Finset.range k, (m + 3 * i) = n then k else 0

/-- The conjecture of A330889: the generating function of `a` is
`Sum_{k>=1} k*x^(k*(3*k-1)/2)/(1-x^k)`. -/
theorem main :
    Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N,
        (k : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (k * (3 * k - 1) / 2) *
          PowerSeries.invOfUnit (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) 1)
      atTop
      (𝓝 (PowerSeries.mk fun n => (a n : ℤ))) := by
  sorry

end OMA.S_oeis_a330889
