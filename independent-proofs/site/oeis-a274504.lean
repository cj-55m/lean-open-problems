import OMAStatements.S_oeis_a274504
import Mathlib

/-!
# OEIS A274504: primes with Kronecker symbol (p|14) different from 1

Proof idea. Since 14 = 2 * 7, the exponent of 2 in 14 is 1 and the statement's Kronecker symbol
unfolds to `kronecker a 14 = χ₈(a) * J(a|7)`, with `χ₈` the quadratic character mod 8 and `J` the
Jacobi symbol. Both factors are periodic in `a`: the first with period 8, the second with
period 7, and both periods divide 56. Hence `kronecker p 14` depends only on `p % 56`, and the
claimed equivalence becomes a finite table over the 56 residues, checked case by case using the
seven values of the Jacobi symbol mod 7. The twelve listed residues are exactly the units mod 56
at which the symbol equals 1. Primality of `p` is not used: the equivalence holds for every
natural number `p`.
-/

namespace OMA.A274504

open OMA.S_oeis_a274504

/-- A1. The exponent of 2 in 14 is 1. -/
lemma fac14 : (14 : ℕ).factorization 2 = 1 := by
  rw [show (14 : ℕ) = 2 * 7 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 7 by norm_num)]

/-- A2. Unfolding the statement's Kronecker symbol at n = 14. -/
lemma kronecker_14 (a : ℤ) :
    kronecker a 14 = ZMod.χ₈ (a : ZMod 8) * jacobiSym a 7 := by
  unfold OMA.S_oeis_a274504.kronecker
  rw [fac14]
  norm_num

/-- B1. The ZMod 8 cast only depends on p mod 56. -/
lemma cast8_mod56 (p : ℕ) : (((p : ℤ)) : ZMod 8) = ((p % 56 : ℕ) : ZMod 8) := by
  have h : ((p % 56 : ℕ) : ZMod 8) = (p : ZMod 8) := by
    rw [ZMod.natCast_eq_natCast_iff']
    omega
  rw [Int.cast_natCast]
  exact h.symm

/-- B2. The Jacobi symbol mod 7 only depends on p mod 56. -/
lemma jacobi7_mod56 (p : ℕ) :
    jacobiSym (p : ℤ) 7 = jacobiSym ((p % 56 : ℕ) : ℤ) 7 := by
  rw [jacobiSym.mod_left (p : ℤ) 7, jacobiSym.mod_left ((p % 56 : ℕ) : ℤ) 7]
  congr 1
  omega

/-- B3. Reduction of the symbol to the residue mod 56. -/
lemma key (p : ℕ) : kronecker p 14 =
    ZMod.χ₈ ((p % 56 : ℕ) : ZMod 8) * jacobiSym ((p % 56 : ℕ) : ℤ) 7 := by
  rw [kronecker_14, cast8_mod56, jacobi7_mod56]

/-- C1. The seven values of the Jacobi symbol mod 7. -/
lemma jacobi7_values :
    jacobiSym 0 7 = 0 ∧ jacobiSym 1 7 = 1 ∧ jacobiSym 2 7 = 1 ∧ jacobiSym 3 7 = -1 ∧
    jacobiSym 4 7 = 1 ∧ jacobiSym 5 7 = -1 ∧ jacobiSym 6 7 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- C2. The finite table over the 56 residues. -/
lemma table (r : ℕ) (h : r < 56) :
    (ZMod.χ₈ ((r : ℕ) : ZMod 8) * jacobiSym ((r : ℕ) : ℤ) 7 ≠ 1 ↔
      r ∉ ({1, 3, 5, 9, 13, 15, 19, 23, 25, 27, 39, 45} : Finset ℕ)) := by
  obtain ⟨j0, j1, j2, j3, j4, j5, j6⟩ := jacobi7_values
  interval_cases r <;> rw [jacobiSym.mod_left] <;> norm_num [j0, j1, j2, j3, j4, j5, j6]

end OMA.A274504

theorem OMA.solution : type_of% @OMA.S_oeis_a274504.main := by
  intro p _
  rw [OMA.A274504.key]
  exact OMA.A274504.table (p % 56) (Nat.mod_lt _ (by norm_num))
