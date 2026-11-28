import OMAStatements.S_oeis_a002162
import Mathlib

namespace OMA.A002162K0

open OMA.S_oeis_a002162

/-- For `k = 0` the series is the (only conditionally convergent) alternating harmonic series,
so Mathlib's unconditional `tsum` returns the junk value `0`. -/
theorem S_zero : S 0 = 0 := by
  unfold S
  apply tsum_eq_zero_of_not_summable
  intro h
  have h2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    refine (summable_abs_iff.mpr h).congr ?_
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [mul_zero, zero_add, Finset.range_one, Finset.prod_singleton, add_zero,
      Nat.cast_add, Nat.cast_one]
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
      abs_of_pos hn]
    simp only [Nat.cast_zero, add_zero, abs_of_pos hn]
    field_simp
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).mp (by simpa using h2))

/-- Hence `main` (at `k = 0`) asserts that `log 2` is rational. -/
theorem main_implies_log_two_rational (h : type_of% @OMA.S_oeis_a002162.main) :
    ∃ c : ℚ, Real.log 2 = c := by
  obtain ⟨c, hc⟩ := h 0
  exact ⟨c, by rw [hc, S_zero]; simp⟩

end OMA.A002162K0
