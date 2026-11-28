import OMAStatements.S_oeis_a002586
import Mathlib

namespace OMA.A002586Proof

lemma dvd257 (a k : ℕ) (ha : 257 ∣ 2 ^ a + 1) : 257 ∣ 2 ^ (a + 48 * k) + 1 := by
  have h0 : (2 : ℕ) ^ 48 ≡ 1 [MOD 257] := by norm_num [Nat.ModEq]
  have h1 : ((2 : ℕ) ^ 48) ^ k ≡ 1 [MOD 257] := by
    have := h0.pow k
    rwa [one_pow] at this
  have h2 : 2 ^ (a + 48 * k) + 1 ≡ 2 ^ a + 1 [MOD 257] := by
    rw [pow_add, pow_mul]
    have := (h1.mul_left (2 ^ a)).add_right 1
    rwa [mul_one] at this
  exact Nat.modEq_zero_iff_dvd.1 (h2.trans (Nat.modEq_zero_iff_dvd.2 ha))

lemma reduce (a p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ)
    (h : p ∣ 2 ^ (a + 48 * k) + 1) : p ∣ 2 ^ (a + 48 * (k % (p - 1))) + 1 := by
  haveI := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h3 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := Nat.le_of_dvd (by norm_num) h3
    have := hp.two_le
    omega
  have hf := ZMod.pow_card_sub_one_eq_one h2
  have hk : a + 48 * k = (p - 1) * (48 * (k / (p - 1))) + (a + 48 * (k % (p - 1))) := by
    conv_lhs => rw [← Nat.div_add_mod k (p - 1)]
    ring
  have e : ((2 ^ (a + 48 * k) + 1 : ℕ) : ZMod p)
      = ((2 ^ (a + 48 * (k % (p - 1))) + 1 : ℕ) : ZMod p) := by
    push_cast
    rw [hk, pow_add, pow_mul, hf, one_pow, one_mul]
  rw [← ZMod.natCast_eq_zero_iff] at h ⊢
  rw [← e]
  exact h

lemma check8 : ∀ q < 257, ∀ j < 256, 2 ≤ q → (2 ^ (8 + 48 * j) + 1) % q ≠ 0 := by
  decide +kernel

lemma check40 : ∀ q < 257, ∀ j < 256, 2 ≤ q → (2 ^ (40 + 48 * j) + 1) % q ≠ 0 := by
  decide +kernel

lemma key (a : ℕ) (ha0 : 0 < a) (ha : 257 ∣ 2 ^ a + 1)
    (hc : ∀ q < 257, ∀ j < 256, 2 ≤ q → (2 ^ (a + 48 * j) + 1) % q ≠ 0) (k : ℕ) :
    (2 ^ (a + 48 * k) + 1).minFac = 257 := by
  have hpos : 0 < 2 ^ (a + 48 * k) := by positivity
  have hn1 : 2 ^ (a + 48 * k) + 1 ≠ 1 := by omega
  have hp := Nat.minFac_prime hn1
  have hd := Nat.minFac_dvd (2 ^ (a + 48 * k) + 1)
  have hle := Nat.minFac_le_of_dvd (by norm_num) (dvd257 a k ha)
  by_contra hne
  have hlt : (2 ^ (a + 48 * k) + 1).minFac < 257 := lt_of_le_of_ne hle hne
  by_cases h2 : (2 ^ (a + 48 * k) + 1).minFac = 2
  · rw [h2] at hd
    have h3 : 2 ∣ 2 ^ (a + 48 * k) := dvd_pow_self 2 (by omega)
    have h4 := (Nat.dvd_add_right h3).1 hd
    omega
  · have h5 := reduce a _ hp h2 k hd
    have h6 := hp.two_le
    have h7 : k % ((2 ^ (a + 48 * k) + 1).minFac - 1) < 256 :=
      lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
    exact hc _ hlt _ h7 h6 (Nat.mod_eq_zero_of_dvd h5)

end OMA.A002586Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a002586.main := by
  intro k
  exact ⟨OMA.A002586Proof.key 8 (by norm_num) (by norm_num) OMA.A002586Proof.check8 k,
    OMA.A002586Proof.key 40 (by norm_num) (by norm_num) OMA.A002586Proof.check40 k⟩
