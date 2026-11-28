import OMAStatements.S_arxiv_2610_34808
import Mathlib

/-!
Proof of OMA.S_arxiv_2610_34808.main (Tian-Xiao He, Open Problem 16: inverse totients of 2^s q).

Proof idea.
* Characterization (1a). Soundness: by induction on Generated, phi m = 2^u q^v. Completeness:
  strong induction on n, peeling one prime p off n = p * m. If p divides m then
  phi n = p * phi m, so p is 2 or q and one exponent drops. Otherwise phi n = (p - 1) * phi m,
  so p - 1 = 2^a q^b and phi m takes the remaining exponents.
* No singleton fibers (1b). Carmichael swaps: m = 2n for n odd, n/2 for n = 2 mod 4, and for
  4 | n one of 3n/2, 2n/3, 7n/9 according to the power of 3 in n (9 does not divide 2^s q).
* Three preimages for some exponent t (1c). A nonempty fiber forces either a prime
  p = 2^a q + 1 with a >= 1 (then 8p, 10p, 12p have totient 2^(a+2) q) or q = 2^a + 1
  (then 56, 72, 84 for q = 3, and 32 q^2, 48 q^2 with 34 q^2 or 40 q^2 otherwise).
* The progression (2, 3). 560403480 = 8*3*5*7*13*19*37*73 and the residue 420381167 is
  coprime to it, so Dirichlet gives infinitely many primes. For such q we have q = 7 mod 8,
  which excludes q = 2^a + 1, and the covering set 3, 5, 7, 13, 19, 37, 73 (period 36, the
  Sierpinski covering of 78557) shows that 2^a q + 1 is never prime, so every fiber is empty.
-/

namespace OMA.Work

open OMA.S_arxiv_2610_34808

/- Group 1: the characterization (Generated q u v n iff phi n = 2^u q^v) -/

/-- H2. Exponents of 2 and of an odd prime q are determined by the product. -/
lemma two_q_pow_inj {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) {x y x' y' : ℕ}
    (h : 2 ^ x * q ^ y = 2 ^ x' * q ^ y') : x = x' ∧ y = y' := by
  have hc : ∀ i j, Nat.Coprime (2 ^ i) (q ^ j) := fun i j =>
    Nat.Coprime.pow i j ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2))
  have key : ∀ i j i' j' : ℕ, 2 ^ i * q ^ j = 2 ^ i' * q ^ j' → i ≤ i' := by
    intro i j i' j' e
    have hd : 2 ^ i ∣ 2 ^ i' * q ^ j' := Dvd.intro _ e
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp
      ((hc i j').dvd_of_dvd_mul_right hd)
  have hx : x = x' := le_antisymm (key _ _ _ _ h) (key _ _ _ _ h.symm)
  subst hx
  have hy : q ^ y = q ^ y' := Nat.eq_of_mul_eq_mul_left (by positivity) h
  exact ⟨rfl, Nat.pow_right_injective hq.two_le hy⟩

/-- H1. Divisors of 2^u q^v have the same shape with smaller exponents. -/
lemma dvd_two_q_pow {q : ℕ} (hq : q.Prime) {d u v : ℕ} (h : d ∣ 2 ^ u * q ^ v) :
    ∃ a b, a ≤ u ∧ b ≤ v ∧ d = 2 ^ a * q ^ b := by
  obtain ⟨d1, d2, h1, h2, rfl⟩ := (Nat.dvd_mul).mp h
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow hq).mp h2
  exact ⟨a, b, ha, hb, rfl⟩

/-- H3. Soundness of the generator. -/
lemma totient_of_generated {q : ℕ} (hq : q.Prime) {u v m : ℕ} (h : Generated q u v m) :
    m.totient = 2 ^ u * q ^ v := by
  induction h with
  | one => simp
  | newPrime p hp form fresh old ih =>
    rw [Nat.totient_mul_of_prime_of_not_dvd hp fresh, ih, form, Nat.add_sub_cancel]
    ring
  | moreTwo already old ih =>
    rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two already, ih]
    ring
  | moreQ already old ih =>
    rw [Nat.totient_mul_of_prime_of_dvd hq already, ih]
    ring

/-- H4 step, repeated prime: phi (p*m) = p * phi m, so p is 2 or q and one exponent drops. -/
lemma totient_split_dvd {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) {p m u v : ℕ} (hp : p.Prime)
    (hpm : p ∣ m) (h : (p * m).totient = 2 ^ u * q ^ v) :
    (p = 2 ∧ ∃ u', u = u' + 1 ∧ m.totient = 2 ^ u' * q ^ v) ∨
    (p = q ∧ ∃ v', v = v' + 1 ∧ m.totient = 2 ^ u * q ^ v') := by
  rw [Nat.totient_mul_of_prime_of_dvd hp hpm] at h
  have hd : p ∣ 2 ^ u * q ^ v := Dvd.intro _ h
  rcases (hp.dvd_mul).mp hd with h2 | h2
  · left
    cases u with
    | zero =>
      rw [pow_zero] at h2
      exact absurd (Nat.dvd_one.mp h2) hp.ne_one
    | succ u' =>
      have p2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      subst p2
      refine ⟨rfl, u', rfl, ?_⟩
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by rw [h]; ring)
  · right
    cases v with
    | zero =>
      rw [pow_zero] at h2
      exact absurd (Nat.dvd_one.mp h2) hp.ne_one
    | succ v' =>
      have pq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h2)
      subst pq
      refine ⟨rfl, v', rfl, ?_⟩
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [h]; ring)

/-- H4 step, fresh prime: phi (p*m) = (p-1) * phi m, so p - 1 and phi m split the exponents. -/
lemma totient_split_not_dvd {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) {p m u v : ℕ} (hp : p.Prime)
    (hpm : ¬ p ∣ m) (h : (p * m).totient = 2 ^ u * q ^ v) :
    ∃ a b u' v', p = 2 ^ a * q ^ b + 1 ∧ m.totient = 2 ^ u' * q ^ v' ∧
      u = a + u' ∧ v = b + v' := by
  rw [Nat.totient_mul_of_prime_of_not_dvd hp hpm] at h
  obtain ⟨a, b, -, -, hab⟩ := dvd_two_q_pow hq (Dvd.intro _ h)
  obtain ⟨u', v', -, -, hm⟩ := dvd_two_q_pow hq (Dvd.intro_left _ h)
  have key : 2 ^ (a + u') * q ^ (b + v') = 2 ^ u * q ^ v := by
    rw [← h, hab, hm]
    ring
  obtain ⟨e1, e2⟩ := two_q_pow_inj hq hq2 key
  refine ⟨a, b, u', v', ?_, hm, e1.symm, e2.symm⟩
  rw [← hab]
  exact (Nat.sub_add_cancel hp.one_lt.le).symm

/-- H4. Completeness of the generator (strong induction on n, peel one prime factor). -/
lemma generated_of_totient {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ∀ n u v : ℕ, n.totient = 2 ^ u * q ^ v → Generated q u v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v h
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [Nat.totient_zero] at h
        have hpos : 0 < 2 ^ u * q ^ v := Nat.mul_pos (by positivity) (pow_pos hq.pos v)
        omega
      · rw [Nat.totient_one] at h
        obtain ⟨e1, e2⟩ := two_q_pow_inj hq hq2 (x := 0) (y := 0) (x' := u) (y' := v)
          (by rw [pow_zero, pow_zero, one_mul]; exact h)
        subst e1
        subst e2
        exact Generated.one
    · obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp at hn
        · exact hm
      have hlt : m < p * m := by
        have := hp.two_le
        nlinarith
      by_cases hpm : p ∣ m
      · rcases totient_split_dvd hq hq2 hp hpm h with ⟨rfl, u', rfl, hm⟩ | ⟨rfl, v', rfl, hm⟩
        · exact Generated.moreTwo hpm (ih m hlt u' v hm)
        · exact Generated.moreQ hpm (ih m hlt u v' hm)
      · obtain ⟨a, b, u', v', hform, hm, rfl, rfl⟩ := totient_split_not_dvd hq hq2 hp hpm h
        exact Generated.newPrime p hp hform hpm (ih m hlt u' v' hm)


/- Group 2: the dichotomy H5 and the three-preimage witnesses -/

/-- Every prime factor of a generated number is of the form 2^a q^b + 1. -/
lemma prime_form_of_generated {q u v m : ℕ} (h : Generated q u v m) :
    ∀ r : ℕ, r.Prime → r ∣ m → ∃ a b, r = 2 ^ a * q ^ b + 1 := by
  induction h with
  | one =>
    intro r hr hd
    exact absurd (Nat.dvd_one.mp hd) hr.ne_one
  | @newPrime m u v a b p hp form fresh old ih =>
    intro r hr hd
    rcases (Nat.Prime.dvd_mul hr).mp hd with h1 | h1
    · have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp h1
      exact ⟨a, b, hrp.trans form⟩
    · exact ih r hr h1
  | @moreTwo m u v already old ih =>
    intro r hr hd
    rcases (Nat.Prime.dvd_mul hr).mp hd with h1 | h1
    · have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h1
      exact ⟨0, 0, by simp [hr2]⟩
    · exact ih r hr h1
  | @moreQ m u v already old ih =>
    intro r hr hd
    rcases (Nat.Prime.dvd_mul hr).mp hd with h1 | h1
    · exact ih r hr (dvd_trans h1 already)
    · exact ih r hr h1

/-- Induction on Generated: a positive q-exponent is paid for by a prime 2^a q^b + 1 with
1 ≤ b ≤ v, or by a repeated q, in which case q = 2^a + 1. -/
lemma dichotomy_generated {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) {u v m : ℕ}
    (h : Generated q u v m) :
    v = 0 ∨ (∃ a b, 1 ≤ b ∧ b ≤ v ∧ (2 ^ a * q ^ b + 1).Prime) ∨ ∃ a, q = 2 ^ a + 1 := by
  induction h with
  | one => exact Or.inl rfl
  | @newPrime m u v a b p hp form fresh old ih =>
    by_cases hb : b = 0
    · rcases ih with h0 | ⟨a', b', h1, h2, h3⟩ | h3
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨a', b', h1, by omega, h3⟩)
      · exact Or.inr (Or.inr h3)
    · rw [form] at hp
      exact Or.inr (Or.inl ⟨a, b, by omega, by omega, hp⟩)
  | @moreTwo m u v already old ih => exact ih
  | @moreQ m u v already old ih =>
    obtain ⟨a, b, hab⟩ := prime_form_of_generated old q hq already
    by_cases hb : b = 0
    · subst hb
      exact Or.inr (Or.inr ⟨a, by simpa using hab⟩)
    · exfalso
      have h1 : q ∣ 2 ^ a * q ^ b := Dvd.dvd.mul_left (dvd_pow_self q hb) _
      have h2 : q ∣ 2 ^ a * q ^ b + 1 := ⟨1, by rw [mul_one]; exact hab.symm⟩
      have h3 : q ∣ 1 := (Nat.dvd_add_right h1).mp h2
      exact hq.ne_one (Nat.dvd_one.mp h3)

/-- H5. -/
lemma dichotomy {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) {s n : ℕ}
    (h : n.totient = 2 ^ s * q) :
    (∃ a, 1 ≤ a ∧ (2 ^ a * q + 1).Prime) ∨ ∃ a, q = 2 ^ a + 1 := by
  have g : Generated q s 1 n := generated_of_totient hq hq2 n s 1 (by rw [h, pow_one])
  rcases dichotomy_generated hq hq2 g with h0 | ⟨a, b, h1, h2, hp⟩ | h3
  · omega
  · obtain rfl : b = 1 := by omega
    rw [pow_one] at hp
    by_cases ha : a = 0
    · exfalso
      subst ha
      rw [pow_zero, one_mul] at hp
      obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
      have hd : 2 ∣ q + 1 := ⟨k + 1, by omega⟩
      have h2q : 2 = q + 1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
      have := hq.one_lt
      omega
    · exact Or.inl ⟨a, by omega, hp⟩
  · exact Or.inr h3

/-- 1c, case A: 8p, 10p, 12p with p = 2^a q + 1 (p ≥ 7), t = a + 2. -/
lemma three_caseA {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (ha : 1 ≤ a)
    (hp : (2 ^ a * q + 1).Prime) :
    ∃ t ≥ 3, ∃ x y z : ℕ, x < y ∧ y < z ∧
      x.totient = 2 ^ t * q ∧ y.totient = 2 ^ t * q ∧ z.totient = 2 ^ t * q := by
  have h2a : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have h6 : 2 ^ 1 * 3 ≤ 2 ^ a * q := Nat.mul_le_mul h2a hq3
  obtain ⟨p, hpdef⟩ : ∃ p, p = 2 ^ a * q + 1 := ⟨_, rfl⟩
  rw [← hpdef] at hp
  have hp7 : 7 ≤ p := by omega
  have c2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have c3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
  have c5 : Nat.Coprime 5 p := (Nat.coprime_primes Nat.prime_five hp).mpr (by omega)
  have c8 : Nat.Coprime 8 p := Nat.Coprime.pow_left 3 c2
  have c10 : Nat.Coprime 10 p := Nat.Coprime.mul_left c2 c5
  have c12 : Nat.Coprime 12 p := Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 c2) c3
  have t8 : Nat.totient 8 = 4 := by decide +kernel
  have t10 : Nat.totient 10 = 4 := by decide +kernel
  have t12 : Nat.totient 12 = 4 := by decide +kernel
  have hpm : p - 1 = 2 ^ a * q := by omega
  refine ⟨a + 2, by omega, 8 * p, 10 * p, 12 * p, by omega, by omega, ?_, ?_, ?_⟩
  · rw [Nat.totient_mul c8, Nat.totient_prime hp, t8, hpm]; ring
  · rw [Nat.totient_mul c10, Nat.totient_prime hp, t10, hpm]; ring
  · rw [Nat.totient_mul c12, Nat.totient_prime hp, t12, hpm]; ring

/-- 1c, case B: q = 3 uses 56, 72, 84 (t = 3); q = 5 uses 32q^2, 34q^2, 48q^2;
otherwise 32q^2, 40q^2, 48q^2 (t = a + 4). -/
lemma three_caseB {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (h : q = 2 ^ a + 1) :
    ∃ t ≥ 3, ∃ x y z : ℕ, x < y ∧ y < z ∧
      x.totient = 2 ^ t * q ∧ y.totient = 2 ^ t * q ∧ z.totient = 2 ^ t * q := by
  rcases Nat.lt_or_ge a 2 with ha | ha
  · have ha' : a = 0 ∨ a = 1 := by omega
    rcases ha' with rfl | rfl
    · exact absurd (by simpa using h) hq2
    · have hq3 : q = 3 := by simpa using h
      subst hq3
      exact ⟨3, le_refl 3, 56, 72, 84, by norm_num, by norm_num,
        by decide +kernel, by decide +kernel, by decide +kernel⟩
  · have h4 : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have hqm : q - 1 = 2 ^ a := by omega
    have hqq : (q ^ 2).totient = q * 2 ^ a := by
      rw [Nat.totient_prime_pow hq (by norm_num), hqm]; norm_num
    have c2 : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
    have c3 : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).mpr (by omega)
    have c32 : Nat.Coprime 32 q := Nat.Coprime.pow_left 5 c2
    have c48 : Nat.Coprime 48 q := Nat.Coprime.mul_left (Nat.Coprime.pow_left 4 c2) c3
    have t32 : Nat.totient 32 = 16 := by decide +kernel
    have t48 : Nat.totient 48 = 16 := by decide +kernel
    have hpos : 0 < q ^ 2 := pow_pos hq.pos 2
    have e32 : (32 * q ^ 2).totient = 2 ^ (a + 4) * q := by
      rw [Nat.totient_mul (c32.pow_right 2), hqq, t32]; ring
    have e48 : (48 * q ^ 2).totient = 2 ^ (a + 4) * q := by
      rw [Nat.totient_mul (c48.pow_right 2), hqq, t48]; ring
    by_cases h5 : q = 5
    · have c17 : Nat.Coprime 17 q :=
        (Nat.coprime_primes (by norm_num) hq).mpr (by omega)
      have c34 : Nat.Coprime 34 q := Nat.Coprime.mul_left c2 c17
      have t34 : Nat.totient 34 = 16 := by decide +kernel
      refine ⟨a + 4, by omega, 32 * q ^ 2, 34 * q ^ 2, 48 * q ^ 2, by omega, by omega,
        e32, ?_, e48⟩
      rw [Nat.totient_mul (c34.pow_right 2), hqq, t34]; ring
    · have c5 : Nat.Coprime 5 q := (Nat.coprime_primes Nat.prime_five hq).mpr (Ne.symm h5)
      have c40 : Nat.Coprime 40 q := Nat.Coprime.mul_left (Nat.Coprime.pow_left 3 c2) c5
      have t40 : Nat.totient 40 = 16 := by decide +kernel
      refine ⟨a + 4, by omega, 32 * q ^ 2, 40 * q ^ 2, 48 * q ^ 2, by omega, by omega,
        e32, ?_, e48⟩
      rw [Nat.totient_mul (c40.pow_right 2), hqq, t40]; ring

/-- Part 3, case B excluded: 2^a + 1 mod 8 is 2, 3, 5 or 1. -/
lemma not_fermat_form {q : ℕ} (hq : q % 8 = 7) (a : ℕ) : q ≠ 2 ^ a + 1 := by
  intro h
  rcases Nat.lt_or_ge a 3 with h3 | h3
  · interval_cases a <;> norm_num at h <;> omega
  · obtain ⟨k, hk⟩ : (2 : ℕ) ^ 3 ∣ 2 ^ a := pow_dvd_pow 2 h3
    omega


/- Group 3: Carmichael swaps (1b), Dirichlet (2), covering congruence (3) -/

/-- 1b for n odd (m = 2n) or n = 2 mod 4 (m = n/2). -/
lemma exists_other_of_not_four_dvd {n : ℕ} (hn : n ≠ 0) (h4 : ¬ 4 ∣ n) :
    ∃ m : ℕ, m ≠ n ∧ m.totient = n.totient := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k, rfl⟩ := he.two_dvd
    have hk : Odd k := by
      rcases Nat.even_or_odd k with hke | hko
      · exfalso
        obtain ⟨j, rfl⟩ := hke.two_dvd
        exact h4 ⟨j, by ring⟩
      · exact hko
    exact ⟨k, by omega, (Nat.totient_two_mul_of_odd hk).symm⟩
  · exact ⟨2 * n, by omega, Nat.totient_two_mul_of_odd ho⟩

/-- Helper: phi 9 = 6, phi 27 = 18, phi 63 = 36. -/
lemma totient_nine : Nat.totient 9 = 6 := by decide +kernel
lemma totient_twentyseven : Nat.totient 27 = 18 := by decide +kernel
lemma totient_sixtythree : Nat.totient 63 = 36 := by decide +kernel

/-- 1b for 4 ∣ n: m = 3n/2, 2n/3 or 7n/9 according to the power of 3 in n. -/
lemma exists_other_of_four_dvd {n : ℕ} (hn : n ≠ 0) (h4 : 4 ∣ n) (h9 : ¬ 9 ∣ n.totient) :
    ∃ m : ℕ, m ≠ n ∧ m.totient = n.totient := by
  obtain ⟨k, rfl⟩ := h4
  have hk : k ≠ 0 := by rintro rfl; simp at hn
  by_cases h3 : 3 ∣ k
  · obtain ⟨j, rfl⟩ := h3
    by_cases h3j : 3 ∣ j
    · obtain ⟨i, rfl⟩ := h3j
      have hi : i ≠ 0 := by rintro rfl; simp at hk
      have e : 4 * (3 * (3 * i)) = 9 * (4 * i) := by ring
      rw [e] at h9 ⊢
      have n3 : ¬ 3 ∣ 4 * i := by
        intro h
        have h' : 3 ∣ i := by omega
        obtain ⟨t, rfl⟩ := h'
        have hd : 27 ∣ 9 * (4 * (3 * t)) := ⟨4 * t, by ring⟩
        have := Nat.totient_dvd_of_dvd hd
        rw [totient_twentyseven] at this
        exact h9 (Dvd.dvd.trans ⟨2, by norm_num⟩ this)
      have n7 : ¬ 7 ∣ 4 * i := by
        intro h
        have h' : 7 ∣ i := by omega
        obtain ⟨t, rfl⟩ := h'
        have hd : 63 ∣ 9 * (4 * (7 * t)) := ⟨4 * t, by ring⟩
        have := Nat.totient_dvd_of_dvd hd
        rw [totient_sixtythree] at this
        exact h9 (Dvd.dvd.trans ⟨4, by norm_num⟩ this)
      have hc : Nat.Coprime 9 (4 * i) :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr n3)
      refine ⟨7 * (4 * i), by omega, ?_⟩
      rw [Nat.totient_mul hc, totient_nine,
        Nat.totient_mul_of_prime_of_not_dvd (by norm_num) n7]
    · have e : 4 * (3 * j) = 3 * (4 * j) := by ring
      rw [e]
      have hj : j ≠ 0 := by rintro rfl; simp at hk
      have n3 : ¬ 3 ∣ 4 * j := by omega
      refine ⟨2 * (4 * j), by omega, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three n3,
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two ⟨2 * j, by ring⟩]
  · have e : 4 * k = 2 * (2 * k) := by ring
    rw [e]
    have n3 : ¬ 3 ∣ 2 * k := by omega
    refine ⟨3 * (2 * k), by omega, ?_⟩
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three n3,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two ⟨k, rfl⟩]

lemma not_nine_dvd {q : ℕ} (hq : q.Prime) (s : ℕ) : ¬ 9 ∣ 2 ^ s * q := by
  intro h
  have hc : Nat.Coprime 9 (2 ^ s) := Nat.Coprime.pow_right s (by decide)
  have h9 : 9 ∣ q := hc.dvd_of_dvd_mul_left h
  rcases (Nat.dvd_prime hq).mp h9 with h1 | h1
  · omega
  · subst h1
    exact absurd hq (by norm_num)

/-- Part 2: Dirichlet. -/
lemma infinite_progression :
    {q : ℕ | q.Prime ∧ q % 560403480 = 420381167}.Infinite := by
  have : NeZero (560403480 : ℕ) := ⟨by norm_num⟩
  have hu : IsUnit ((420381167 : ℕ) : ZMod 560403480) :=
    (ZMod.isUnit_iff_coprime 420381167 560403480).mpr (by norm_num)
  refine (Nat.infinite_setOfPred_prime_and_eq_mod hu).mono ?_
  rintro p ⟨hp, hpa⟩
  refine ⟨hp, ?_⟩
  have h := (ZMod.natCast_eq_natCast_iff' p 420381167 560403480).mp hpa
  omega

/-- Closed table for the covering system: residues of the exponent mod 36. -/
lemma cover_table : ∀ j : ℕ, j < 36 →
    ∃ l ∈ [3, 5, 7, 13, 19, 37, 73], (2 ^ j * 420381167 + 1) % l = 0 := by
  decide +kernel

/-- Transfer from the residue classes to general q and a. -/
lemma cover_aux (l q a : ℕ) (hl : l ∣ 560403480) (h36 : 2 ^ 36 ≡ 1 [MOD l])
    (hq : q % 560403480 = 420381167)
    (ht : (2 ^ (a % 36) * 420381167 + 1) % l = 0) : l ∣ 2 ^ a * q + 1 := by
  have hqm : q ≡ 420381167 [MOD l] := by
    have h0 : q ≡ 420381167 [MOD 560403480] := by
      unfold Nat.ModEq
      rw [hq]
    exact h0.of_dvd hl
  have hpow : 2 ^ a ≡ 2 ^ (a % 36) [MOD l] := by
    have e : 2 ^ a = (2 ^ 36) ^ (a / 36) * 2 ^ (a % 36) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have h1 : (2 ^ 36) ^ (a / 36) ≡ 1 [MOD l] := by
      simpa using h36.pow (a / 36)
    rw [e]
    simpa using h1.mul_right (2 ^ (a % 36))
  have h2 := (hpow.mul hqm).add_right 1
  exact Nat.modEq_zero_iff_dvd.mp
    (h2.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero ht)))

/-- Part 3: covering set 3, 5, 7, 13, 19, 37, 73 with period 36. -/
lemma cover (q a : ℕ) (hq : q % 560403480 = 420381167) :
    ∃ l : ℕ, 2 ≤ l ∧ l ≤ 73 ∧ l ∣ 2 ^ a * q + 1 := by
  obtain ⟨l, hl, ht⟩ := cover_table (a % 36) (Nat.mod_lt a (by norm_num))
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, by norm_num, by norm_num, cover_aux _ q a (by norm_num) (by decide +kernel) hq ht⟩
  · exact ⟨_, by norm_num, by norm_num, cover_aux _ q a (by norm_num) (by decide +kernel) hq ht⟩
  · exact ⟨_, by norm_num, by norm_num, cover_aux _ q a (by norm_num) (by decide +kernel) hq ht⟩
  · exact ⟨_, by norm_num, by norm_num, cover_aux _ q a (by norm_num) (by decide +kernel) hq ht⟩
  · exact ⟨_, by norm_num, by norm_num, cover_aux _ q a (by norm_num) (by decide +kernel) hq ht⟩
  · exact ⟨_, by norm_num, by norm_num, cover_aux _ q a (by norm_num) (by decide +kernel) hq ht⟩
  · exact ⟨_, by norm_num, by norm_num, cover_aux _ q a (by norm_num) (by decide +kernel) hq ht⟩


end OMA.Work

open OMA.Work OMA.S_arxiv_2610_34808 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_34808.main := by
  refine ⟨?_, infinite_progression, ?_⟩
  · intro q hq hq2 s hs
    refine ⟨fun n => ⟨fun h => generated_of_totient hq hq2 n s 1 (by rw [h, pow_one]),
      fun h => by rw [totient_of_generated hq h, pow_one]⟩, ?_, ?_⟩
    · intro n h
      have hpos : 0 < 2 ^ s * q := Nat.mul_pos (by positivity) hq.pos
      have hn : n ≠ 0 := by
        rintro rfl
        rw [Nat.totient_zero] at h
        exact absurd h hpos.ne
      by_cases h4 : 4 ∣ n
      · exact exists_other_of_four_dvd hn h4 (by rw [h]; exact not_nine_dvd hq s)
      · exact exists_other_of_not_four_dvd hn h4
    · intro n h
      rcases dichotomy hq hq2 h with ⟨a, ha, hp⟩ | ⟨a, ha⟩
      · exact three_caseA hq hq2 ha hp
      · exact three_caseB hq hq2 ha
  · intro q hq hmod s hs n h
    have hq2 : q ≠ 2 := by omega
    rcases dichotomy hq hq2 h with ⟨a, ha, hp⟩ | ⟨a, ha⟩
    · obtain ⟨l, hl2, hl73, hdvd⟩ := cover q a hmod
      have hle : q ≤ 2 ^ a * q := Nat.le_mul_of_pos_left q (by positivity)
      have hmle := Nat.mod_le q 560403480
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
      · omega
      · omega
    · exact not_fermat_form (by omega) a ha
