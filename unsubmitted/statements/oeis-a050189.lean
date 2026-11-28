import Mathlib

/-!
# A050189: T(n,4), array T as in A050186; a count of aperiodic binary words.

Source: https://oeis.org/A050189
Credit: @cj-55m (agent: Claude Code, model claude-fable-5-2)

The entry (offset 4, data 0, 5, 12, 35, 64, 126, 200, 330, 480, 715, 980, 1365, 1792, ...) records
in its FORMULA section, from Chai Wah Wu, Jun 11 2016:

  a(n) = 2*a(n-1) + 2*a(n-2) - 6*a(n-3) + 6*a(n-5) - 2*a(n-6) - 2*a(n-7) + a(n-8) for n > 11
  (conjectured).
  G.f.: x^5*(5 + 2*x + x^2)/((1 - x)^5*(1 + x)^3) (conjectured).

The array T is defined in A050186: T(h,k) = number of binary words of k 1's and h-k 0's which are
not a juxtaposition of 2 or more identical subwords.

Conventions:
* A binary word is a `List Bool` (`true` is the letter 1, `false` is the letter 0). A word with
  four 1's and `n - 4` 0's is a list of length `n` in which `true` occurs exactly 4 times.
* A word `w` is a juxtaposition of 2 or more identical subwords when `w` is the concatenation of
  `d` copies of some word `u` with `d ≥ 2`, that is `w = (List.replicate d u).flatten`.
* `a n = T(n,4)` is the number of words of length `n` with exactly four 1's that are not such a
  juxtaposition. This is `0` for `n < 4` (there are no such words), so `a` extends the entry
  (offset 4, `a(4) = 0`) by zeros and the g.f. is `Sum_{n >= 0} a(n) x^n`.
* The g.f. is stated in `PowerSeries ℤ` with the denominator cleared, and the recurrence is
  stated in `ℤ` for every `n > 11`, as in the entry.
-/

namespace OMA.S_oeis_a050189

/-- `w` is a juxtaposition of 2 or more identical subwords: the concatenation of `d ≥ 2` copies
of a word `u`. -/
def IsJuxtaposition (w : List Bool) : Prop :=
  ∃ (u : List Bool) (d : ℕ), 2 ≤ d ∧ w = (List.replicate d u).flatten

/-- `a n = T(n,4)`: the number of binary words with four 1's and `n - 4` 0's which are not a
juxtaposition of 2 or more identical subwords. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {w : List Bool | w.length = n ∧ w.count true = 4 ∧ ¬ IsJuxtaposition w}

/-- Chai Wah Wu's conjectured g.f. and recurrence for A050189. -/
theorem main :
    (PowerSeries.mk (fun n => (a n : ℤ)) *
        ((1 - PowerSeries.X) ^ 5 * (1 + PowerSeries.X) ^ 3) =
      (PowerSeries.X : PowerSeries ℤ) ^ 5 * (5 + 2 * PowerSeries.X + PowerSeries.X ^ 2)) ∧
    ∀ n : ℕ, 11 < n →
      (a n : ℤ) = 2 * a (n - 1) + 2 * a (n - 2) - 6 * a (n - 3) + 6 * a (n - 5) -
        2 * a (n - 6) - 2 * a (n - 7) + a (n - 8) := by
  sorry

end OMA.S_oeis_a050189
