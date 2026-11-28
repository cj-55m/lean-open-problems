import OMAStatements.S_oeis_a163767
import Mathlib

/-!
# OEIS A163767: tau_n(n) = n ^ k for n a product of k distinct primes

Proof idea. For n = prod of the primes in s we have n ≠ 0, so the set of tuples
f : Fin n → ℕ with product n is exactly the Mathlib finset `Nat.finMulAntidiag n n`.
The product of distinct primes is squarefree (induction on s, using pairwise coprimality),
and for squarefree n Mathlib gives `Nat.card_finMulAntidiag_of_squarefree`:
card (finMulAntidiag d n) = d ^ ω n (each prime factor of n is placed in one of the d slots).
Finally ω (∏ p ∈ s, p) = s.card by `Nat.primeFactors_prod`. Taking d = n gives a n = n ^ s.card.
The case s = ∅ (n = 1, k = 0) is covered uniformly.
-/

namespace OMA.Work

open Finset Nat

theorem prod_primes_ne_zero (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : (∏ p ∈ s, p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun p hp => (hs p hp).ne_zero

theorem prime_coprime_prod (a : ℕ) (s : Finset ℕ) (ha : a.Prime) (hs : ∀ p ∈ s, p.Prime)
    (has : a ∉ s) : Nat.Coprime a (∏ p ∈ s, p) := by
  apply Nat.Coprime.prod_right
  intro q hq
  exact (Nat.coprime_primes ha (hs q hq)).2 (fun h => has (h ▸ hq))

theorem sqfree (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hp : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    rw [Nat.squarefree_mul_iff]
    exact ⟨prime_coprime_prod a s hp hs' ha, hp.squarefree, ih hs'⟩

theorem set_eq (n : ℕ) (hn : n ≠ 0) :
    {f : Fin n → ℕ | ∏ i, f i = n} = ↑(Nat.finMulAntidiag n n) := by
  ext f
  simp [Nat.mem_finMulAntidiag, hn]

theorem a_eq_card (n : ℕ) (hn : n ≠ 0) :
    OMA.S_oeis_a163767.a n = (Nat.finMulAntidiag n n).card := by
  unfold OMA.S_oeis_a163767.a
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.setCongr (set_eq n hn))

theorem a_squarefree (n : ℕ) (hn : Squarefree n) :
    OMA.S_oeis_a163767.a n = n ^ ArithmeticFunction.cardDistinctFactors n := by
  rw [a_eq_card n hn.ne_zero, Nat.card_finMulAntidiag_of_squarefree hn]

theorem omega_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ArithmeticFunction.cardDistinctFactors (∏ p ∈ s, p) = s.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
  have h2 : (∏ p ∈ s, p).primeFactorsList.toFinset = (∏ p ∈ s, p).primeFactors := rfl
  rw [h2, Nat.primeFactors_prod hs]

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_oeis_a163767.main := by
  intro s hs
  rw [OMA.Work.a_squarefree _ (OMA.Work.sqfree s hs), OMA.Work.omega_prod s hs]
