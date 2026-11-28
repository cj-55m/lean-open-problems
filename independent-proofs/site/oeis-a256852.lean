import OMAStatements.S_oeis_a256852
import Mathlib

/-!
# OEIS A256852: prime(n) = a^2 + b^4 has at most two representations

Proof idea (uniqueness part of Fermat's two-squares theorem, as noted by J. Sondow).
Only primality of `p = Nat.nth Nat.Prime (n - 1)` is used.

* Lemma U (`nat_unique`): if `a, b, c, d ≥ 1` and `a^2 + b^2 = p = c^2 + d^2` with `p` prime, then
  `(a, b) = (c, d)` or `(a, b) = (d, c)`. Over `ℤ`: `(ad - bc)(ad + bc) = p (d^2 - b^2)`, so `p`
  divides `ad - bc` or `ad + bc`. By the Brahmagupta identities
  `(ac + bd)^2 + (ad - bc)^2 = p^2 = (ac - bd)^2 + (ad + bc)^2`, in the first case
  `(ad - bc)^2 < p^2`, hence `ad = bc`, `ac + bd = p` and `a = c`, `b = d`; in the second case
  `0 < ad + bc ≤ p` forces `ad + bc = p`, `ac = bd` and `a = d`, `b = c`.
* Counting: fix one solution `(a0, b0)` of `a^2 + b^4 = p`. Applying Lemma U to
  `a^2 + (b^2)^2 = a0^2 + (b0^2)^2`, any solution `(a, b)` is `(a0, b0)` or
  `(b0^2, Nat.sqrt a0)`. So the solution set lies in a set with at most two elements.
-/

namespace OMA.Work

open Finset OMA.S_oeis_a256852

/-- A1. Product identity. -/
lemma key_mul (a b c d p : ℤ) (h1 : a ^ 2 + b ^ 2 = p) (h2 : c ^ 2 + d ^ 2 = p) :
    (a * d - b * c) * (a * d + b * c) = p * (d ^ 2 - b ^ 2) := by
  linear_combination d ^ 2 * h1 - b ^ 2 * h2

/-- A2. Brahmagupta identity, first form. -/
lemma brah_minus (a b c d p : ℤ) (h1 : a ^ 2 + b ^ 2 = p) (h2 : c ^ 2 + d ^ 2 = p) :
    (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = p ^ 2 := by
  linear_combination (c ^ 2 + d ^ 2) * h1 + p * h2

/-- A3. Brahmagupta identity, second form. -/
lemma brah_plus (a b c d p : ℤ) (h1 : a ^ 2 + b ^ 2 = p) (h2 : c ^ 2 + d ^ 2 = p) :
    (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 = p ^ 2 := by
  linear_combination (c ^ 2 + d ^ 2) * h1 + p * h2

/-- A4. If p divides a positive integer m with m^2 ≤ p^2 then m = p. -/
lemma eq_of_dvd_of_sq_le (p m : ℤ) (hp : 0 < p) (hm : 0 < m) (hd : p ∣ m)
    (hle : m ^ 2 ≤ p ^ 2) : m = p := by
  have h1 : p ≤ m := Int.le_of_dvd hm hd
  have h2 : m ≤ p := by
    have := abs_le_of_sq_le_sq' hle hp.le
    exact this.2
  omega

/-- A5. If p divides m and m^2 < p^2 then m = 0. -/
lemma eq_zero_of_dvd_of_sq_lt (p m : ℤ) (hp : 0 < p) (hd : p ∣ m)
    (hlt : m ^ 2 < p ^ 2) : m = 0 := by
  have h := abs_lt_of_sq_lt_sq' hlt hp.le
  exact Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; exact h)

/-- B1. Case p ∣ ad + bc. -/
lemma case_plus (a b c d p : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hp : 0 < p) (h1 : a ^ 2 + b ^ 2 = p) (h2 : c ^ 2 + d ^ 2 = p)
    (hdvd : p ∣ a * d + b * c) : a = d ∧ b = c := by
  have hB := brah_plus a b c d p h1 h2
  have hpos : 0 < a * d + b * c := by positivity
  have hm : a * d + b * c = p :=
    eq_of_dvd_of_sq_le p _ hp hpos hdvd (by nlinarith [sq_nonneg (a * c - b * d)])
  have hz : (a * c - b * d) ^ 2 = 0 := by rw [hm] at hB; linarith
  have hac : a * c - b * d = 0 := by simpa using hz
  have hap : a * p = d * p := by
    linear_combination (-a) * h2 + d * hm + c * hac
  have had : a = d := mul_right_cancel₀ hp.ne' hap
  refine ⟨had, ?_⟩
  subst had
  have : a * c = a * b := by linear_combination hac
  exact (mul_left_cancel₀ ha.ne' this).symm

/-- B2. Case p ∣ ad - bc. -/
lemma case_minus (a b c d p : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hp : 0 < p) (h1 : a ^ 2 + b ^ 2 = p) (h2 : c ^ 2 + d ^ 2 = p)
    (hdvd : p ∣ a * d - b * c) : a = c ∧ b = d := by
  have hB := brah_minus a b c d p h1 h2
  have hpos : 0 < a * c + b * d := by positivity
  have hz : a * d - b * c = 0 :=
    eq_zero_of_dvd_of_sq_lt p _ hp hdvd (by nlinarith [pow_pos hpos 2])
  have hm : a * c + b * d = p := by
    rw [hz] at hB
    have h3 : (a * c + b * d) ^ 2 = p ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with h | h
    · exact h
    · linarith
  have hap : a * p = c * p := by
    linear_combination (-a) * h2 + c * hm + d * hz
  have hac : a = c := mul_right_cancel₀ hp.ne' hap
  refine ⟨hac, ?_⟩
  subst hac
  have : a * d = a * b := by linear_combination hz
  exact (mul_left_cancel₀ ha.ne' this).symm

/-- B3. Uniqueness of the two-squares representation of a prime, over ℤ. -/
lemma int_unique (a b c d p : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hp : Prime p) (hp0 : 0 < p) (h1 : a ^ 2 + b ^ 2 = p) (h2 : c ^ 2 + d ^ 2 = p) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hk := key_mul a b c d p h1 h2
  have hdvd : p ∣ (a * d - b * c) * (a * d + b * c) := ⟨_, hk⟩
  rcases hp.dvd_or_dvd hdvd with h | h
  · exact Or.inl (case_minus a b c d p ha hb hc hd hp0 h1 h2 h)
  · exact Or.inr (case_plus a b c d p ha hb hc hd hp0 h1 h2 h)

/-- B4. Lemma U over ℕ. -/
lemma nat_unique (a b c d p : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hp : p.Prime) (h1 : a ^ 2 + b ^ 2 = p) (h2 : c ^ 2 + d ^ 2 = p) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h := int_unique a b c d p (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast hd) (Nat.prime_iff_prime_int.mp hp)
    (by exact_mod_cast hp.pos) (by exact_mod_cast h1) (by exact_mod_cast h2)
  exact_mod_cast h

/-- C1. Squaring is injective on ℕ. -/
lemma sq_inj (b c : ℕ) (h : b ^ 2 = c ^ 2) : b = c := by
  exact Nat.pow_left_injective (by norm_num) h

/-- C2. A square root is the Nat.sqrt. -/
lemma eq_sqrt_of_sq (b m : ℕ) (h : b ^ 2 = m) : b = Nat.sqrt m := by
  subst h
  exact (Nat.sqrt_eq' b).symm

/-- C3. Any representation is one of two explicit pairs determined by a fixed one. -/
lemma rep_cases (p a b a0 b0 : ℕ) (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (ha0 : 0 < a0) (hb0 : 0 < b0) (h : a ^ 2 + b ^ 4 = p) (h0 : a0 ^ 2 + b0 ^ 4 = p) :
    (a, b) = (a0, b0) ∨ (a, b) = (b0 ^ 2, Nat.sqrt a0) := by
  have h' : a ^ 2 + (b ^ 2) ^ 2 = p := by rw [← h]; ring
  have h0' : a0 ^ 2 + (b0 ^ 2) ^ 2 = p := by rw [← h0]; ring
  rcases nat_unique a (b ^ 2) a0 (b0 ^ 2) p ha (by positivity) ha0 (by positivity) hp h' h0'
    with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl (Prod.ext e1 (sq_inj b b0 e2))
  · exact Or.inr (Prod.ext e1 (eq_sqrt_of_sq b a0 e2))

/-- C4. The solution set is contained in a pair. -/
lemma filter_subset_pair (p a0 b0 : ℕ) (hp : p.Prime) (ha0 : 0 < a0) (hb0 : 0 < b0)
    (h0 : a0 ^ 2 + b0 ^ 4 = p) :
    (Icc 1 p ×ˢ Icc 1 p).filter (fun ab : ℕ × ℕ => ab.1 ^ 2 + ab.2 ^ 4 = p) ⊆
      {(a0, b0), (b0 ^ 2, Nat.sqrt a0)} := by
  rintro ⟨a, b⟩ hab
  rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hab
  obtain ⟨⟨⟨ha, -⟩, ⟨hb, -⟩⟩, h⟩ := hab
  rw [mem_insert, mem_singleton]
  exact rep_cases p a b a0 b0 hp ha hb ha0 hb0 h h0

/-- C5. For a prime p there are at most two representations. -/
lemma count_le_two (p : ℕ) (hp : p.Prime) : count p ≤ 2 := by
  unfold count
  rcases Finset.eq_empty_or_nonempty
    ((Icc 1 p ×ˢ Icc 1 p).filter (fun ab : ℕ × ℕ => ab.1 ^ 2 + ab.2 ^ 4 = p)) with he | ⟨⟨a0, b0⟩, hmem⟩
  · rw [he]; simp
  · have hmem' := hmem
    rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hmem'
    obtain ⟨⟨⟨ha, -⟩, ⟨hb, -⟩⟩, h⟩ := hmem'
    exact (card_le_card (filter_subset_pair p a0 b0 hp ha hb h)).trans card_le_two

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_oeis_a256852.main := by
  intro n _
  exact OMA.Work.count_le_two _ (Nat.prime_nth_prime _)
