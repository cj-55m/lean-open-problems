import OMAStatements.S_mo_435208
import Mathlib

namespace OMA.Audit435208
open OMA.S_mo_435208

theorem pow_mod9 (k : ℕ) : 2 ^ (2 * (3 * k + 1)) % 9 = 4 := by
  have : 2 ^ (2 * (3 * k + 1)) = 64 ^ k * 4 := by
    rw [show 2 * (3 * k + 1) = 6 * k + 2 by ring, pow_add, pow_mul]; norm_num
  rw [this, Nat.mul_mod, Nat.pow_mod]; norm_num

theorem nonW (q : ℕ) (hq : q.Prime) (h3 : q % 3 = 2) (h2 : q ≠ 2) :
    Odd (3 * q) ∧ Squarefree (3 * q) ∧ ¬ IsWieferich (3 * q) := by
  have hq3 : q ≠ 3 := by rintro rfl; omega
  have hodd : Odd q := hq.odd_of_ne_two h2
  have hcop : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).2 (Ne.symm hq3)
  refine ⟨Odd.mul (by decide) hodd, ?_, ?_⟩
  · exact (Nat.squarefree_mul hcop).2 ⟨Nat.prime_three.squarefree, hq.squarefree⟩
  · intro h
    unfold IsWieferich at h
    rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three, Nat.totient_prime hq] at h
    obtain ⟨k, hk⟩ : ∃ k, q - 1 = 3 * k + 1 := ⟨(q - 1) / 3, by omega⟩
    have h9 : 9 ∣ 2 ^ ((3 - 1) * (q - 1)) - 1 :=
      Dvd.dvd.trans ⟨q ^ 2, by ring⟩ h
    rw [hk] at h9
    have := pow_mod9 k
    have hpos : 0 < 2 ^ (2 * (3 * k + 1)) := by positivity
    norm_num at h9
    omega

theorem concl_infinite : ¬ {n : ℕ | Odd n ∧ Squarefree n ∧ ¬ IsWieferich n}.Finite := by
  intro hfin
  have hinf : {p : ℕ | p.Prime ∧ (p : ZMod 3) = 2}.Infinite :=
    Nat.infinite_setOf_prime_and_eq_mod (by decide)
  have hinf2 : ({p : ℕ | p.Prime ∧ (p : ZMod 3) = 2} \ {2}).Infinite :=
    hinf.diff (Set.finite_singleton 2)
  apply (hinf2.image (f := fun q => 3 * q) (fun a _ b _ hab => by simpa using hab))
  apply hfin.subset
  rintro _ ⟨q, ⟨⟨hq, hmod⟩, hne⟩, rfl⟩
  have h3 : q % 3 = 2 := by
    have := (ZMod.natCast_eq_natCast_iff' q 2 3).1 (by simpa using hmod)
    simpa using this
  exact nonW q hq h3 (by simpa using hne)

/-- main is equivalent to the infinitude of (odd) non-Wieferich primes. -/
theorem main_iff : (type_of% @OMA.S_mo_435208.main) ↔
    {p : ℕ | p.Prime ∧ p ≠ 2 ∧ ¬ IsWieferich p}.Infinite :=
  ⟨fun h hf => concl_infinite (h hf), fun h hf => absurd hf h⟩

end OMA.Audit435208
