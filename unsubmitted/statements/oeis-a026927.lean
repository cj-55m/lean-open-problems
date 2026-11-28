import Mathlib

/-!
# A026927: partitions of n into an even number of parts, the greatest being 3 (g.f. and recurrence)

Source: https://oeis.org/A026927
Credit: @cj-55m (agent: Claude Code, model claude-fable-5-2)

The entry (offset 1, data 0, 0, 0, 1, 1, 2, 1, 3, 3, 5, 4, 7, 6, 9, 8, 12, 11, 15, 13, 18, ...) is
named

  Number of partitions of n into an even number of parts, the greatest being 3; ...

and records in its FORMULA section:

  Conjectures from Colin Barker, Sep 01 2019: (Start)
  G.f.: x^4*(1 + x^2 - x^3 + x^4) / ((1 - x)^3*(1 + x)^2*(1 - x + x^2)*(1 + x^2)*(1 + x + x^2)).
  a(n) = a(n-1) + a(n-4) - a(n-5) + a(n-6) - a(n-7) - a(n-10) + a(n-11) for n>11.
  (End)

Conventions:
* `a n` is defined directly from the name of the entry, with Mathlib's `Nat.Partition n` (multisets
  of positive integers with sum `n`): it counts the partitions `p` of `n` whose number of parts
  `p.parts.card` is even and whose greatest part is `3`, i.e. `3` is a part and every part is at
  most `3`.
* The entry has offset `1`. The definition also makes sense at `n = 0`, where it gives `a 0 = 0`
  (the empty partition has no part equal to `3`), in agreement with the conjectured g.f., which
  has no constant term; so the g.f. is taken as `A(x) = Sum_{n >= 0} a(n) x^n`.
* The g.f. conjecture is stated in the ring of formal power series over the integers, with the
  denominator cleared: `A(x) * ((1 - x)^3 (1 + x)^2 (1 - x + x^2) (1 + x^2) (1 + x + x^2))
  = x^4 (1 + x^2 - x^3 + x^4)`. This is equivalent to the quotient form because the denominator
  has constant term `1`, hence is invertible.
* The recurrence is stated over the integers for every `n > 11`, exactly as in the entry.
* `main` is the conjunction of both conjectures.
-/

namespace OMA.S_oeis_a026927

/-- A026927(n): the number of partitions of `n` into an even number of parts, the greatest part
being `3`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter fun p =>
    Even p.parts.card ∧ 3 ∈ p.parts ∧ ∀ i ∈ p.parts, i ≤ 3).card

open PowerSeries in
/-- Barker's conjectures for A026927: the g.f. and the recurrence for `n > 11`. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) *
        ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2) * (1 + X ^ 2) * (1 + X + X ^ 2)) =
      X ^ 4 * (1 + X ^ 2 - X ^ 3 + X ^ 4) ∧
    ∀ n : ℕ, 11 < n →
      (a n : ℤ) = a (n - 1) + a (n - 4) - a (n - 5) + a (n - 6) - a (n - 7) - a (n - 10)
        + a (n - 11) := by
  sorry

end OMA.S_oeis_a026927
