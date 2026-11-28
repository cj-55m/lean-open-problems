import OMAStatements.S_mo_435208
import Mathlib

namespace OMA.Split435208
open OMA.S_mo_435208

/-- For a prime `q > 3` with `q % 3 = 2`, the number `3 * q` is odd, squarefree, non-Wieferich. -/
theorem three_mul_mem {q : ℕ} (hq : q.Prime) (h3 : 3 < q) (hmod : q % 3 = 2) :
    Odd (3 * q) ∧ Squarefree (3 * q) ∧ ¬ IsWieferich (3 * q) := by
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  have hcop : Nat.Coprime 3 q := by
    rw [Nat.coprime_primes Nat.prime_three hq]; omega
  refine ⟨Odd.mul (by decide) hodd, ?_, ?_⟩
  · rw [Nat.squarefree_mul_iff]
    exact ⟨hcop, Nat.prime_three.squarefree, hq.squarefree⟩
  · intro hW
    unfold IsWieferich at hW
    rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three, Nat.totient_prime hq] at hW
    have h9 : 9 ∣ 2 ^ ((3 - 1) * (q - 1)) - 1 :=
      Dvd.dvd.trans ⟨q ^ 2, by ring⟩ hW
    obtain ⟨k, hk⟩ : ∃ k, q - 1 = 3 * k + 1 := ⟨(q - 1) / 3, by omega⟩
    rw [hk, pow_mul] at h9
    have h4 : (2 ^ (3 - 1)) ^ (3 * k + 1) % 9 = 4 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    generalize (2 ^ (3 - 1)) ^ (3 * k + 1) = x at h9 h4
    omega

/-- The conclusion set of `main` is infinite, unconditionally. -/
theorem concl_infinite : {n : ℕ | Odd n ∧ Squarefree n ∧ ¬ IsWieferich n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨q, hqN, hq, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (N + 3) (q := 3) (a := 2) (by norm_num) (by norm_num)
  have hm : q % 3 = 2 := hmod
  exact ⟨3 * q, three_mul_mem hq (by omega) hm, by omega⟩

/-- `main` is equivalent to the infinitude of (odd) non-Wieferich primes. -/
theorem main_iff : (type_of% @OMA.S_mo_435208.main) ↔
    {p : ℕ | p.Prime ∧ p ≠ 2 ∧ ¬ IsWieferich p}.Infinite := by
  constructor
  · intro h hfin
    exact concl_infinite (h hfin)
  · intro h hfin
    exact absurd hfin h

end OMA.Split435208
