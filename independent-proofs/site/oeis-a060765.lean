import OMAStatements.S_oeis_a060765
import Mathlib

/-!
# OEIS A060765: Corneth's conjecture on prime divisors

A number `n > 0` belongs to A060765 when every difference of two consecutive divisors of `n`
divides `n`. Conjecture (D. Corneth, 2017): if `p` is a prime divisor of such an `n`, then
`p - 1` divides `n / p`.

Proof idea. Write `n = p * a`, so `a = n / p` is a proper divisor of `n`. Let `b` be the least
divisor of `n` that is larger than `a`; then `a < b` are consecutive divisors, so `b - a ∣ n`.
Put `g = n / b`. From `a < b` we get `0 < g < p`, so `g` is coprime to the prime `p`, and
`g * b = p * a` gives `g ∣ a`. Writing `a = g * m` we get `b = p * m` and
`b - a = (p - g) * m ∣ p * g * m`, hence `p - g ∣ p * g`. Since `p - g` is coprime to `p`,
it divides `g`, hence also `(p - g) + g = p`. A divisor of the prime `p` that is smaller than `p`
equals `1`, so `g = p - 1`, and `g ∣ a` is the claim.
-/

namespace OMA.Work

open OMA.S_oeis_a060765

/-- L1: the next divisor above a proper divisor exists, with an empty gap. -/
lemma exists_next_divisor (n a : ℕ) (han : a < n) :
    ∃ b : ℕ, b ∣ n ∧ a < b ∧ ∀ d : ℕ, d ∣ n → a < d → d < b → False := by
  classical
  have h : ∃ b : ℕ, b ∣ n ∧ a < b := ⟨n, dvd_rfl, han⟩
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
  intro d hd had hdb
  exact Nat.find_min h hdb ⟨hd, had⟩

/-- L2: the cofactor of a divisor above `a = n/p` is below `p`. -/
lemma cofactor_lt (p a g b : ℕ) (hp : 0 < p) (hab : a < b) (h : p * a = g * b) : g < p := by
  by_contra hge
  have hpg : p ≤ g := Nat.le_of_not_lt hge
  have h1 : p * a < p * b := Nat.mul_lt_mul_of_pos_left hab hp
  have h2 : p * b ≤ g * b := Nat.mul_le_mul_right b hpg
  omega

/-- L3: if `p * (g * m) = g * b` with `g > 0` then `b = p * m`. -/
lemma next_eq (p g m b : ℕ) (hg : 0 < g) (h : p * (g * m) = g * b) : b = p * m := by
  rw [Nat.mul_left_comm] at h
  exact (Nat.eq_of_mul_eq_mul_left hg h).symm

/-- L4: a positive number below a prime is coprime to it. -/
lemma coprime_of_lt_prime (p g : ℕ) (hp : p.Prime) (hg : 0 < g) (hgp : g < p) :
    Nat.Coprime g p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).mpr
    (fun h => absurd (Nat.le_of_dvd hg h) (Nat.not_le.mpr hgp))).symm

/-- L5: hence it divides the other factor. -/
lemma dvd_cofactor (p g a : ℕ) (hp : p.Prime) (hg : 0 < g) (hgp : g < p)
    (h : g ∣ p * a) : g ∣ a :=
  (coprime_of_lt_prime p g hp hg hgp).dvd_of_dvd_mul_left h

/-- L6: truncated subtraction is harmless here. -/
lemma sub_form (p g m : ℕ) : p * m - g * m = (p - g) * m :=
  (Nat.sub_mul p g m).symm

/-- L7: cancel the common positive factor `m`. -/
lemma dvd_cancel (p g m : ℕ) (hm : 0 < m) (h : (p - g) * m ∣ p * (g * m)) :
    p - g ∣ p * g := by
  rw [← Nat.mul_assoc] at h
  exact Nat.dvd_of_mul_dvd_mul_right hm h

/-- L8: `p - g` is coprime to `p`, so it divides `g`, hence `p`. -/
lemma sub_dvd_prime (p g : ℕ) (hp : p.Prime) (hg : 0 < g) (hgp : g < p)
    (h : p - g ∣ p * g) : p - g ∣ p := by
  have hcop : Nat.Coprime p (p - g) :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd => by
      have := Nat.le_of_dvd (by omega) hd
      omega)
  have hkg : p - g ∣ g := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm h
  have h2 : p - g ∣ (p - g) + g := Dvd.dvd.add dvd_rfl hkg
  rwa [Nat.sub_add_cancel hgp.le] at h2

/-- L9: a divisor `p - g < p` of a prime is 1. -/
lemma eq_pred_of_sub_dvd (p g : ℕ) (hp : p.Prime) (hg : 0 < g) (hgp : g < p)
    (h : p - g ∣ p) : g = p - 1 := by
  rcases Nat.Prime.eq_one_or_self_of_dvd hp (p - g) h with h1 | h1 <;> omega

/-- Assembly: the conjecture in the form `n = p * a`. -/
lemma key (p a : ℕ) (hp : p.Prime) (ha : 0 < a) (hb : belongs (p * a)) : p - 1 ∣ a := by
  obtain ⟨_, H⟩ := hb
  have han : a < p * a := by nlinarith [hp.two_le]
  obtain ⟨b, hbn, hab, hgap⟩ := exists_next_divisor (p * a) a han
  have hdiff : b - a ∣ p * a := H a b (Dvd.intro_left p rfl) hbn hab hgap
  obtain ⟨g, hg⟩ := hbn
  have hg' : p * a = g * b := by rw [hg, Nat.mul_comm]
  have hgp : g < p := cofactor_lt p a g b hp.pos hab hg'
  have hg0 : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · subst h0
      have : p * a = 0 := by simpa using hg'
      have := Nat.mul_pos hp.pos ha
      omega
    · exact h0
  have hga : g ∣ a := dvd_cofactor p g a hp hg0 hgp ⟨b, hg'⟩
  obtain ⟨m, rfl⟩ := hga
  have hm : 0 < m := Nat.pos_of_mul_pos_left ha
  have hbm : b = p * m := next_eq p g m b hg0 hg'
  subst hbm
  rw [sub_form] at hdiff
  have h1 : p - g ∣ p * g := dvd_cancel p g m hm hdiff
  have h2 : p - g ∣ p := sub_dvd_prime p g hp hg0 hgp h1
  have h3 : g = p - 1 := eq_pred_of_sub_dvd p g hp hg0 hgp h2
  rw [← h3]
  exact Dvd.intro m rfl

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_oeis_a060765.main := by
  intro n hn p hp hpn
  obtain ⟨a, rfl⟩ := hpn
  have ha : 0 < a := by
    have h0 := hn.1
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h
      simp at h0
    · exact h
  rw [Nat.mul_div_cancel_left a hp.pos]
  exact OMA.Work.key p a hp ha hn
