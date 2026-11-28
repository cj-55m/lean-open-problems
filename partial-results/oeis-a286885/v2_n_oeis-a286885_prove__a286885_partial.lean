import OMAStatements.S_oeis_a286885
import Mathlib

namespace OMA.A286885Partial

def ok (n : ℕ) : Bool :=
  (List.range 6).any fun z => (List.range 25).any fun y => (List.range 43).any fun x =>
    x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 == 6 * n + 1

theorem ok_all : ∀ n < 300, ok n = true := by decide +kernel

/-- Bounded case of the conjecture: every `n < 300`. -/
theorem bounded (n : ℕ) (hn : n < 300) :
    ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * n + 1 := by
  have h := ok_all n hn
  simp only [ok, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨z, -, y, -, x, -, e⟩ := h
  exact ⟨x, y, z, e⟩

/-- Reduction: it suffices to write `6n+1 = x^2 + 3t` with `t = y^2 + 2w^2`, `t % 3 = 1`. -/
theorem reduction (m x y w : ℕ) (h : x ^ 2 + 3 * (y ^ 2 + 2 * w ^ 2) = m)
    (ht : (y ^ 2 + 2 * w ^ 2) % 3 = 1) :
    ∃ z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = m := by
  have hw : w % 3 = 0 := by
    have h1 : (y ^ 2 + 2 * w ^ 2) % 3 = ((y % 3) ^ 2 + 2 * (w % 3) ^ 2) % 3 := by
      simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    rw [h1] at ht
    have hy : y % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hw : w % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases hy' : y % 3 <;> interval_cases hw' : w % 3 <;> simp_all
  obtain ⟨z, rfl⟩ := Nat.dvd_of_mod_eq_zero hw
  exact ⟨z, by rw [← h]; ring⟩

end OMA.A286885Partial
