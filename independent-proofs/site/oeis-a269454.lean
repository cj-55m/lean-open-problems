import OMAStatements.S_oeis_a269454
import Mathlib

-- OEIS A269454: order of 2 modulo a product of two distinct safe primes not congruent to -1 mod 8

/-! Proof idea. Let `p` be a safe prime with `p % 8 ≠ 7` and put `p' = (p - 1) / 2`, a prime.
Then `p ≥ 5`, `p = 2 p' + 1`, and `p % 8 ∈ {3, 5}` (either `p' = 2`, `p = 5`, or `p'` is odd,
`p % 4 = 3`, and `7 mod 8` is excluded). So `2` is a quadratic non-residue mod `p`
(second supplementary law), and Euler's criterion gives `2 ^ p' ≠ 1` in `ZMod p`; also
`2 ^ 2 ≠ 1` since `p` does not divide `3`. As `p - 1 = 2 p'` has only the prime divisors
`2` and `p'`, and `2 ^ (p - 1) = 1` by Fermat, `2` has order exactly `p - 1` mod `p`
(it is a primitive root). By the Chinese remainder theorem the order of `2` mod `p q` is
`lcm (p - 1) (q - 1) = lcm (2 p') (2 q') = 2 p' q'` because `p' ≠ q'` are distinct primes,
and `φ(p q) = (p - 1) (q - 1) = 4 p' q'`, so the order is `φ(p q) / 2`. -/

namespace OMA.A269454

open OMA.S_oeis_a269454

/-- A1. A safe prime is at least 5 (p = 2 gives (p-1)/2 = 0, p = 3 gives 1). -/
lemma safe_ge_five {p : ℕ} (h : IsSafePrime p) : 5 ≤ p := by
  obtain ⟨hp, hp'⟩ := h
  by_contra hlt
  have h5 : p < 5 := by omega
  interval_cases p <;> revert hp hp' <;> norm_num

/-- A2. Members of A269454 are 3 or 5 mod 8. -/
lemma mem_mod_eight {p : ℕ} (h : InA269454 p) : p % 8 = 3 ∨ p % 8 = 5 := by
  have h5 := safe_ge_five h.1
  obtain ⟨⟨hp, hp'⟩, h8⟩ := h
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h2 <;> omega
  have h7 : p % 8 ≠ 7 := by
    intro h7
    apply h8
    unfold Int.ModEq
    omega
  rcases hp'.eq_two_or_odd with h2 | h2 <;> omega

/-- A3. Arithmetic: lcm (p-1) (q-1) = (p-1)(q-1)/2 for distinct safe primes. -/
lemma lcm_pred {p q : ℕ} (hpq : p ≠ q) (hp : IsSafePrime p) (hq : IsSafePrime q) :
    Nat.lcm (p - 1) (q - 1) = (p - 1) * (q - 1) / 2 := by
  have h5p := safe_ge_five hp
  have h5q := safe_ge_five hq
  obtain ⟨hp, hp'⟩ := hp
  obtain ⟨hq, hq'⟩ := hq
  have hoddp : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h2 <;> omega
  have hoddq : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h2 | h2 <;> omega
  have hne : (p - 1) / 2 ≠ (q - 1) / 2 := by omega
  have hcop : Nat.Coprime ((p - 1) / 2) ((q - 1) / 2) := (Nat.coprime_primes hp' hq').2 hne
  have ep : p - 1 = 2 * ((p - 1) / 2) := by omega
  have eq : q - 1 = 2 * ((q - 1) / 2) := by omega
  generalize (p - 1) / 2 = a at *
  generalize (q - 1) / 2 = b at *
  rw [ep, eq, Nat.lcm_mul_left, hcop.lcm_eq_mul,
    show 2 * a * (2 * b) = 2 * (a * b) * 2 by ring, Nat.mul_div_cancel _ (by norm_num)]

/-- A4. Totient of a product of two distinct primes. -/
lemma totient_mul_primes {p q : ℕ} (hpq : p ≠ q) (hp : p.Prime) (hq : q.Prime) :
    Nat.totient (p * q) = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hpq), Nat.totient_prime hp,
    Nat.totient_prime hq]

/-- Helper: 2 ≠ 0 in ZMod p for p ≥ 3. -/
lemma two_ne_zero_zmod {p : ℕ} (h3 : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
  have h2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h1)
  omega

/-- B1. 2 is a quadratic non-residue for p = 3, 5 mod 8, so Euler gives 2^((p-1)/2) ≠ 1. -/
lemma two_pow_half_ne_one {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3 ∨ p % 8 = 5) :
    (2 : ZMod p) ^ ((p - 1) / 2) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have hp2 : p ≠ 2 := by omega
  have e : p / 2 = (p - 1) / 2 := by omega
  have hsq : IsSquare (2 : ZMod p) :=
    (ZMod.euler_criterion p (two_ne_zero_zmod (by omega))).2 (by rw [e]; exact h)
  have := (ZMod.exists_sq_eq_two_iff hp2).1 hsq
  omega

/-- B2. 2^2 ≠ 1 mod p for p ≥ 5. -/
lemma two_sq_ne_one {p : ℕ} (_hp : p.Prime) (h5 : 5 ≤ p) : (2 : ZMod p) ^ 2 ≠ 1 := by
  intro h
  have h1 : ((3 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination h
  have h2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 p).1 h1)
  omega

/-- B3. Fermat: 2^(p-1) = 1 mod p for an odd prime. -/
lemma two_pow_pred {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : (2 : ZMod p) ^ (p - 1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  exact ZMod.pow_card_sub_one_eq_one (two_ne_zero_zmod (by omega))

/-- B4. 2 is a primitive root modulo every member of A269454. -/
lemma orderOf_two_mod {p : ℕ} (h : InA269454 p) : orderOf (2 : ZMod p) = p - 1 := by
  have h5 := safe_ge_five h.1
  have h8 := mem_mod_eight h
  obtain ⟨⟨hp, hp'⟩, -⟩ := h
  have ep : p - 1 = 2 * ((p - 1) / 2) := by omega
  refine orderOf_eq_of_pow_and_pow_div_prime (by omega) (two_pow_pred hp h5) ?_
  intro r hr hdvd
  rw [ep] at hdvd
  rcases (Nat.Prime.dvd_mul hr).1 hdvd with h2 | ha
  · have : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h2
    subst this
    exact two_pow_half_ne_one hp h8
  · have : r = (p - 1) / 2 := (Nat.prime_dvd_prime_iff_eq hr hp').1 ha
    have e2 : (p - 1) / r = 2 := by
      rw [this]
      exact Nat.div_eq_of_eq_mul_left hp'.pos ep
    rw [e2]
    exact two_sq_ne_one hp h5

/-- C1. CRT: the order of 2 mod p*q is the lcm of the orders mod p and mod q. -/
lemma orderOf_two_mul {p q : ℕ} (h : Nat.Coprime p q) :
    orderOf (2 : ZMod (p * q)) = Nat.lcm (orderOf (2 : ZMod p)) (orderOf (2 : ZMod q)) := by
  rw [← orderOf_injective (ZMod.chineseRemainder h : ZMod (p * q) →* ZMod p × ZMod q)
    (ZMod.chineseRemainder h).injective 2, Prod.orderOf]
  have h2 : (ZMod.chineseRemainder h) (2 : ZMod (p * q)) = ((2 : ZMod p), (2 : ZMod q)) := by
    rw [map_ofNat]
    rfl
  simp [h2]

end OMA.A269454

theorem OMA.solution : type_of% @OMA.S_oeis_a269454.main := by
  intro p q hpq hp hq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp.1.1 hq.1.1).2 hpq
  rw [OMA.A269454.orderOf_two_mul hcop, OMA.A269454.orderOf_two_mod hp, OMA.A269454.orderOf_two_mod hq,
    OMA.A269454.lcm_pred hpq hp.1 hq.1, OMA.A269454.totient_mul_primes hpq hp.1.1 hq.1.1]
