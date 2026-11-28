import OMAStatements.S_oeis_a357315
import Mathlib

/-!
OEIS A357315 is finite.

Every term m satisfies m < 16 ^ 516.

Idea. If p and q are distinct primes not dividing m with p^2 * q^2 ≤ m, the Chinese remainder
theorem gives k with 0 < k < p^2 * q^2 ≤ m, m * k ≡ 1 mod p^2 and m * k ≡ -1 mod q^2, so that
neither m * k - 1 nor m * k + 1 is squarefree and m is not a term.

Let w be the number of prime factors of m. Bertrand's postulate gives w + 2 distinct primes
below 2 ^ (w + 2), so two of them, p and q, do not divide m, and p^2 * q^2 ≤ 16 ^ (w + 2).
On the other hand at most 256 prime factors of m are below 256, hence m ≥ 256 ^ (w - 256),
which is at least 16 ^ (w + 2) once w ≥ 514. If w < 514 then 16 ^ (w + 2) ≤ 16 ^ 516.
So m ≥ 16 ^ 516 forces 16 ^ (w + 2) ≤ m and m is not a term.
-/

namespace OMA.Work

open OMA.S_oeis_a357315

/-- A1. A number divisible by the square of a prime is not squarefree (also covers n = 0). -/
lemma not_squarefree_of_prime_sq_dvd {p n : ℕ} (hp : p.Prime) (h : p ^ 2 ∣ n) :
    ¬ Squarefree n := by
  intro hs
  have h2 := (Nat.squarefree_iff_prime_squarefree.1 hs) p hp
  rw [← sq] at h2
  exact h2 h

/-- A2. Inverse of m modulo p^2 when the prime p does not divide m. -/
lemma exists_inv_mod_sq {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) :
    ∃ a, m * a % p ^ 2 = 1 := by
  have hc : Nat.Coprime m (p ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm).symm
  obtain ⟨a, -, ha⟩ :=
    Nat.exists_mul_mod_eq_one_of_coprime hc (Nat.one_lt_pow two_ne_zero hp.one_lt)
  exact ⟨a, ha⟩

/-- A3. A residue b with m*b + 1 divisible by q^2 when the prime q does not divide m. -/
lemma exists_neg_inv_mod_sq {m q : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) :
    ∃ b, q ^ 2 ∣ m * b + 1 := by
  obtain ⟨a, ha⟩ := exists_inv_mod_sq hq hqm
  have hpos : 0 < q ^ 2 := pow_pos hq.pos 2
  obtain ⟨s, hs⟩ : ∃ s, q ^ 2 = s + 1 := ⟨q ^ 2 - 1, by omega⟩
  have h : m * a = (s + 1) * (m * a / (s + 1)) + 1 := by
    have h1 := Nat.div_add_mod (m * a) (q ^ 2)
    rw [ha, hs] at h1
    exact h1.symm
  refine ⟨a * s, ?_⟩
  rw [hs]
  refine ⟨m * a / (s + 1) * s + 1, ?_⟩
  calc m * (a * s) + 1 = (m * a) * s + 1 := by ring
    _ = ((s + 1) * (m * a / (s + 1)) + 1) * s + 1 := by rw [← h]
    _ = (s + 1) * (m * a / (s + 1) * s + 1) := by ring

/-- A4. CRT witness: 0 < k < m with p^2 | m*k - 1 (Nat subtraction) and q^2 | m*k + 1. -/
lemma crt_witness {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpm : ¬ p ∣ m) (hqm : ¬ q ∣ m) (hle : p ^ 2 * q ^ 2 ≤ m) :
    ∃ k, 0 < k ∧ k < m ∧ p ^ 2 ∣ m * k - 1 ∧ q ^ 2 ∣ m * k + 1 := by
  obtain ⟨a, ha⟩ := exists_inv_mod_sq hp hpm
  obtain ⟨b, hb⟩ := exists_neg_inv_mod_sq hq hqm
  have co : Nat.Coprime (p ^ 2) (q ^ 2) :=
    Nat.Coprime.pow 2 2 ((Nat.coprime_primes hp hq).2 hpq)
  have hp2 : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.one_lt
  have hq2 : 0 < q ^ 2 := pow_pos hq.pos 2
  have hk1 : ((Nat.chineseRemainder co a b : ℕ)) ≡ a [MOD p ^ 2] :=
    (Nat.chineseRemainder co a b).2.1
  have hk2 : ((Nat.chineseRemainder co a b : ℕ)) ≡ b [MOD q ^ 2] :=
    (Nat.chineseRemainder co a b).2.2
  have hlt : ((Nat.chineseRemainder co a b : ℕ)) < p ^ 2 * q ^ 2 :=
    Nat.chineseRemainder_lt_mul co a b (by omega) (by omega)
  generalize ((Nat.chineseRemainder co a b : ℕ)) = k at hk1 hk2 hlt
  have hmk : m * k % p ^ 2 = 1 := by
    have h1 : m * k % p ^ 2 = m * a % p ^ 2 := hk1.mul_left m
    rw [h1, ha]
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.mul_zero, Nat.zero_mod] at hmk
      exact absurd hmk (by norm_num)
    · exact h0
  refine ⟨k, hk0, lt_of_lt_of_le hlt hle, ?_, ?_⟩
  · apply Nat.dvd_of_mod_eq_zero
    apply Nat.sub_mod_eq_zero_of_mod_eq
    rw [hmk, Nat.mod_eq_of_lt hp2]
  · exact (Nat.modEq_zero_iff_dvd).1
      (((hk2.mul_left m).add_right 1).trans ((Nat.modEq_zero_iff_dvd).2 hb))

/-- B1. Bertrand set: n distinct primes, all at most 2^n. -/
lemma bertrand_set (n : ℕ) :
    ∃ S : Finset ℕ, S.card = n ∧ ∀ p ∈ S, p.Prime ∧ p ≤ 2 ^ n := by
  induction n with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨S, hS, hSp⟩ := ih
    obtain ⟨r, hr, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (by positivity)
    have hrS : r ∉ S := fun h => absurd (hSp r h).2 (not_le.mpr hlt)
    refine ⟨insert r S, by rw [Finset.card_insert_of_notMem hrS, hS], ?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨hr, by rw [pow_succ]; omega⟩
    · exact ⟨(hSp p hp).1, (hSp p hp).2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))⟩

/-- B2. Pigeonhole: a finset with at least card T + 2 elements has two distinct elements outside T. -/
lemma two_outside {S T : Finset ℕ} (h : T.card + 2 ≤ S.card) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ p ∉ T ∧ q ∉ T := by
  have h1 : S.card - T.card ≤ (S \ T).card := Finset.le_card_sdiff T S
  have h2 : 1 < (S \ T).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
  rw [Finset.mem_sdiff] at ha hb
  exact ⟨a, ha.1, b, hb.1, hab, ha.2, hb.2⟩

/-- B4. Exponent arithmetic. -/
lemma sq_mul_sq_le {p q n : ℕ} (hp : p ≤ 2 ^ n) (hq : q ≤ 2 ^ n) :
    p ^ 2 * q ^ 2 ≤ 16 ^ n := by
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left hp 2) (Nat.pow_le_pow_left hq 2)
  have e : (2 ^ n) ^ 2 * (2 ^ n) ^ 2 = 16 ^ n := by
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    omega
  exact e ▸ h

/-- C1. At most 256 elements of any finset of naturals are below 256. -/
lemma card_filter_lt_le (T : Finset ℕ) : (T.filter (· < 256)).card ≤ 256 := by
  have hsub : T.filter (· < 256) ⊆ Finset.range 256 := by
    intro x hx
    exact Finset.mem_range.2 (Finset.mem_filter.1 hx).2
  have h := Finset.card_le_card hsub
  rwa [Finset.card_range] at h

/-- Helper for C2: the elements that are at least 256 number at least card T - 256. -/
lemma card_sub_le_card_filter_ge (T : Finset ℕ) :
    T.card - 256 ≤ (T.filter (256 ≤ ·)).card := by
  have h1 := card_filter_lt_le T
  have h2 : (T.filter (· < 256)).card + (T.filter (fun x => ¬ x < 256)).card = T.card :=
    Finset.card_filter_add_card_filter_not (s := T) (fun x => x < 256)
  have h3 : T.filter (fun x => ¬ x < 256) = T.filter (256 ≤ ·) :=
    Finset.filter_congr (fun x _ => not_lt)
  rw [h3] at h2
  omega

/-- C2. Product of a finset of positive naturals is at least 256^(card T - 256). -/
lemma pow_le_prod_of_pos (T : Finset ℕ) (hT : ∀ x ∈ T, 0 < x) :
    256 ^ (T.card - 256) ≤ ∏ x ∈ T, x := by
  have h1 : 256 ^ (T.card - 256) ≤ 256 ^ (T.filter (256 ≤ ·)).card :=
    Nat.pow_le_pow_right (by norm_num) (card_sub_le_card_filter_ge T)
  have h2 : 256 ^ (T.filter (256 ≤ ·)).card ≤ ∏ x ∈ T.filter (256 ≤ ·), x :=
    Finset.pow_card_le_prod (T.filter (256 ≤ ·)) (fun x => x) 256
      (fun x hx => (Finset.mem_filter.1 hx).2)
  have h3 : ∏ x ∈ T.filter (256 ≤ ·), x ≤ ∏ x ∈ T, x :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ T)
      (fun x hx _ => hT x hx)
  exact h1.trans (h2.trans h3)

/-- C4. Exponent arithmetic: 16^(w+2) ≤ 256^(w-256) for w ≥ 514. -/
lemma pow16_le_pow256 {w : ℕ} (hw : 514 ≤ w) : 16 ^ (w + 2) ≤ 256 ^ (w - 256) := by
  have h256 : (256 : ℕ) = 16 ^ 2 := by norm_num
  rw [h256, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A5 (Lemma A). CRT kill. -/
lemma crt_kill {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpm : ¬ p ∣ m) (hqm : ¬ q ∣ m) (hle : p ^ 2 * q ^ 2 ≤ m) : m ∉ terms := by
  rintro ⟨-, h⟩
  obtain ⟨k, hk0, hkm, h1, h2⟩ := crt_witness hp hq hpq hpm hqm hle
  rcases h k hk0 hkm with h' | h'
  · exact not_squarefree_of_prime_sq_dvd hp h1 h'
  · exact not_squarefree_of_prime_sq_dvd hq h2 h'

/-- B3 (Lemma B). Two distinct small primes not dividing m. -/
lemma two_missing_primes {m : ℕ} (hm : m ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ¬ p ∣ m ∧ ¬ q ∣ m ∧
      p ≤ 2 ^ (m.primeFactors.card + 2) ∧ q ≤ 2 ^ (m.primeFactors.card + 2) := by
  obtain ⟨S, hS, hSp⟩ := bertrand_set (m.primeFactors.card + 2)
  obtain ⟨p, hp, q, hq, hpq, hpT, hqT⟩ := two_outside (S := S) (T := m.primeFactors) (by omega)
  refine ⟨p, q, (hSp p hp).1, (hSp q hq).1, hpq, ?_, ?_, (hSp p hp).2, (hSp q hq).2⟩
  · exact fun h => hpT (Nat.mem_primeFactors.2 ⟨(hSp p hp).1, h, hm⟩)
  · exact fun h => hqT (Nat.mem_primeFactors.2 ⟨(hSp q hq).1, h, hm⟩)

/-- C3 (Lemma C). m is at least 256^(w - 256). -/
lemma pow_le_self {m : ℕ} (hm : m ≠ 0) : 256 ^ (m.primeFactors.card - 256) ≤ m := by
  refine (pow_le_prod_of_pos m.primeFactors ?_).trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m))
  exact fun x hx => (Nat.prime_of_mem_primeFactors hx).pos

/-- D1. For m ≥ 16^516 (m ≠ 0) we have 16^(w+2) ≤ m. -/
lemma pow_card_le {m : ℕ} (hm : 16 ^ 516 ≤ m) : 16 ^ (m.primeFactors.card + 2) ≤ m := by
  have hm0 : m ≠ 0 := (lt_of_lt_of_le (by positivity : (0 : ℕ) < 16 ^ 516) hm).ne'
  by_cases hw : 514 ≤ m.primeFactors.card
  · exact (pow16_le_pow256 hw).trans (pow_le_self hm0)
  · exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hm

/-- D2. Every term is below 16^516. -/
lemma terms_lt {m : ℕ} (hm : m ∈ terms) : m < 16 ^ 516 := by
  by_contra hlt
  have hbig : 16 ^ 516 ≤ m := not_lt.mp hlt
  have hm0 : m ≠ 0 := (lt_of_lt_of_le (by positivity : (0 : ℕ) < 16 ^ 516) hbig).ne'
  obtain ⟨p, q, hp, hq, hpq, hpm, hqm, hple, hqle⟩ := two_missing_primes hm0
  exact crt_kill hp hq hpq hpm hqm ((sq_mul_sq_le hple hqle).trans (pow_card_le hbig)) hm

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_oeis_a357315.main :=
  (Set.finite_lt_nat (16 ^ 516)).subset fun _ hm => OMA.Work.terms_lt hm
