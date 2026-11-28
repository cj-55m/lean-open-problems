import OMAStatements.S_oeis_a024469
import Mathlib

namespace OMA.A024469

open OMA.S_oeis_a024469 PowerSeries

theorem luc (d : ℕ) : lucas (d + 2) = lucas (d + 1) + lucas d := rfl

theorem ws_add (n m : ℕ) (h : m ≤ n + 1) :
    weightedSum (n + 2) m = weightedSum (n + 1) m + weightedSum n m := by
  unfold weightedSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
  obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
  rw [show k + d + 2 - k = d + 2 by omega, show k + d + 1 - k = d + 1 by omega,
    show k + d - k = d by omega, luc]
  ring

theorem cE (n j : ℕ) (h : n = 2 * j) : a (n + 2) - a (n + 1) - a n = lucas (j + 1) * lucas j := by
  subst h
  have h2 : a (2 * j + 2) = weightedSum (2 * j + 2) (j + 1) := by
    unfold a; rw [show (2 * j + 2 + 1) / 2 = j + 1 by omega]
  have h1 : a (2 * j + 1) = weightedSum (2 * j + 1) (j + 1) := by
    unfold a; rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega]
  have h0 : a (2 * j) = weightedSum (2 * j) j := by
    unfold a; rw [show (2 * j + 1) / 2 = j by omega]
  have s2 : weightedSum (2 * j + 2) (j + 1)
      = weightedSum (2 * j + 2) j + lucas (j + 1) * lucas (j + 2) := by
    unfold weightedSum; rw [Finset.sum_range_succ, show 2 * j + 2 - j = j + 2 by omega]
  have s1 : weightedSum (2 * j + 1) (j + 1)
      = weightedSum (2 * j + 1) j + lucas (j + 1) * lucas (j + 1) := by
    unfold weightedSum; rw [Finset.sum_range_succ, show 2 * j + 1 - j = j + 1 by omega]
  rw [h2, h1, h0, s2, s1, ws_add (2 * j) j (by omega), luc]
  ring

theorem cO (n j : ℕ) (h : n = 2 * j + 1) : a (n + 2) - a (n + 1) - a n = lucas (j + 2) ^ 2 := by
  subst h
  have h2 : a (2 * j + 1 + 2) = weightedSum (2 * j + 1 + 2) (j + 2) := by
    unfold a; rw [show (2 * j + 1 + 2 + 1) / 2 = j + 2 by omega]
  have h1 : a (2 * j + 1 + 1) = weightedSum (2 * j + 1 + 1) (j + 1) := by
    unfold a; rw [show (2 * j + 1 + 1 + 1) / 2 = j + 1 by omega]
  have h0 : a (2 * j + 1) = weightedSum (2 * j + 1) (j + 1) := by
    unfold a; rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega]
  have s2 : weightedSum (2 * j + 1 + 2) (j + 2)
      = weightedSum (2 * j + 1 + 2) (j + 1) + lucas (j + 2) * lucas (j + 2) := by
    unfold weightedSum
    rw [Finset.sum_range_succ, show 2 * j + 1 + 2 - (j + 1) = j + 2 by omega]
  rw [h2, h1, h0, s2, ws_add (2 * j + 1) (j + 1) (by omega)]
  ring

theorem vals : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 13 ∧ a 4 = 19 ∧ a 5 = 48 ∧ a 6 = 79 ∧
    a 7 = 176 := by
  decide +kernel

theorem rec8 (m : ℕ) : a (m + 8) - a (m + 7) - 3 * a (m + 6) + 2 * a (m + 5) + 2 * a (m + 3)
    + 3 * a (m + 2) - a (m + 1) - a m = 0 := by
  have e2 := luc m.succ
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' m
  · have h0 : a (m + 2) - a (m + 1) - a m = lucas (j + 1) * lucas j := cE m j hj
    have h2 : a (m + 4) - a (m + 3) - a (m + 2) = lucas (j + 2) * lucas (j + 1) :=
      cE (m + 2) (j + 1) (by omega)
    have h4 : a (m + 6) - a (m + 5) - a (m + 4) = lucas (j + 3) * lucas (j + 2) :=
      cE (m + 4) (j + 2) (by omega)
    have h6 : a (m + 8) - a (m + 7) - a (m + 6) = lucas (j + 4) * lucas (j + 3) :=
      cE (m + 6) (j + 3) (by omega)
    rw [luc (j + 2), luc (j + 1), luc j] at h6
    rw [luc (j + 1), luc j] at h4
    rw [luc j] at h2
    linear_combination h6 - 2 * h4 - 2 * h2 + h0
  · have h0 : a (m + 2) - a (m + 1) - a m = lucas (j + 2) ^ 2 := cO m j hj
    have h2 : a (m + 4) - a (m + 3) - a (m + 2) = lucas (j + 3) ^ 2 :=
      cO (m + 2) (j + 1) (by omega)
    have h4 : a (m + 6) - a (m + 5) - a (m + 4) = lucas (j + 4) ^ 2 :=
      cO (m + 4) (j + 2) (by omega)
    have h6 : a (m + 8) - a (m + 7) - a (m + 6) = lucas (j + 5) ^ 2 :=
      cO (m + 6) (j + 3) (by omega)
    rw [luc (j + 3), luc (j + 2), luc (j + 1)] at h6
    rw [luc (j + 2), luc (j + 1)] at h4
    rw [luc (j + 1)] at h2
    linear_combination h6 - 2 * h4 - 2 * h2 + h0

end OMA.A024469

open OMA.S_oeis_a024469 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a024469.main := by
  have hP : ((1 + X ^ 2 : ℤ⟦X⟧) * (1 + X - X ^ 2) * (1 - X - X ^ 2) ^ 2) * mk a
      = mk a - X ^ 1 * mk a - (X ^ 2 * mk a + X ^ 2 * mk a + X ^ 2 * mk a)
        + (X ^ 3 * mk a + X ^ 3 * mk a) + (X ^ 5 * mk a + X ^ 5 * mk a)
        + (X ^ 6 * mk a + X ^ 6 * mk a + X ^ 6 * mk a) - X ^ 7 * mk a - X ^ 8 * mk a := by
    ring
  rw [hP]
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := OMA.A024469.vals
  ext n
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n <;> simp only [map_add, map_sub, coeff_C_mul] <;>
      simp [coeff_X_pow_mul', coeff_X_pow, coeff_C_mul, coeff_X, coeff_mk, v0, v1, v2, v3, v4,
        v5, v6, v7]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have r := OMA.A024469.rec8 m
    simp only [map_add, map_sub, coeff_C_mul]
    simp [coeff_X_pow_mul', coeff_X_pow, coeff_C_mul, coeff_X, coeff_mk]
    linear_combination r
