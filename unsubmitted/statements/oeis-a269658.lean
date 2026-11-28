import Mathlib

/-!
# A269658: Number of length-5 0..n arrays with no adjacent pair x,x+1 repeated.

Source: https://oeis.org/A269658
Credit: @cj-55m (agent: Claude Code, model claude-fable-5-2)

The entry (offset 0, data 1, 26, 225, 988, 3065, 7686, 16681, 32600, 58833, 99730, ...)
records in its FORMULA section:

  Conjectures from Colin Barker, Jan 25 2019:
  G.f.: (1 + 20*x + 84*x^2 + 8*x^3 + 7*x^4) / (1 - x)^6.
  a(n) = 6*a(n-1) - 15*a(n-2) + 20*a(n-3) - 15*a(n-4) + 6*a(n-5) - a(n-6) for n >= 6.

Conventions:
* An array of length 5 with entries in `0..n` is a function `x : Fin 5 → Fin (n + 1)`
  (positions `0, 1, 2, 3, 4`).
* An adjacent pair is a pair of consecutive positions `(i, i+1)`; there are four of them,
  indexed by `i : Fin 4` (the positions are `i.castSucc` and `i.succ`). The adjacent pair at `i`
  is of the form `x, x+1` when the value at `i.succ` is the value at `i.castSucc` plus one
  (as natural numbers). Such a pair is repeated when a later adjacent pair `j > i` carries the
  same two values. This is the reading used in the entry's comments and examples: for `n = 1`
  the six excluded arrays are `(0,1,0,1,x)`, `(0,1,x,0,1)`, `(x,0,1,0,1)` with `x` in `0..1`.
* `a n` is the number of arrays with no such repeated pair, for every `n : ℕ` (offset `0`, as in
  the entry; `a 0 = 1`). The g.f. of the entry is the power series with coefficients `a n`.
* The statement is the conjunction of both conjectures: the g.f. identity written without
  division as `(1 - x)^6 * A(x) = 1 + 20*x + 84*x^2 + 8*x^3 + 7*x^4` in `PowerSeries ℤ`, and the
  order-6 linear recurrence for `n ≥ 6` (in `ℤ`).
-/

namespace OMA.S_oeis_a269658

/-- `a n` = number of arrays `x : Fin 5 → Fin (n + 1)` in which no adjacent pair of the form
`x, x+1` (at positions `i, i+1`) occurs again as a later adjacent pair (at positions `j, j+1`
with `i < j`). -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 5 → Fin (n + 1))).filter fun x =>
    ¬ ∃ i j : Fin 4, i < j ∧ (x i.castSucc).val + 1 = (x i.succ).val ∧
      x j.castSucc = x i.castSucc ∧ x j.succ = x i.succ).card

/-- Colin Barker's conjectures for A269658: the g.f.
`(1 + 20*x + 84*x^2 + 8*x^3 + 7*x^4) / (1 - x)^6` and the linear recurrence for `n ≥ 6`. -/
theorem main :
    (1 - PowerSeries.X) ^ 6 * PowerSeries.mk (fun n => (a n : ℤ)) =
      1 + 20 * PowerSeries.X + 84 * PowerSeries.X ^ 2 + 8 * PowerSeries.X ^ 3
        + 7 * PowerSeries.X ^ 4 ∧
    (∀ n : ℕ, 6 ≤ n →
      (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4)
        + 6 * a (n - 5) - a (n - 6)) := by
  sorry

end OMA.S_oeis_a269658
