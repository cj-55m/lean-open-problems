import OMAStatements.S_oeis_a182151
import Mathlib

/-!
# OEIS A182151: Carmichael numbers divisible by 31

Every Carmichael number `C` divisible by 31 has one of the forms
`2790 n + 31`, `2790 n + 31 ^ 2`, `2790 n + 31 * 61`.

Proof idea. These three forms are exactly the residues 31, 961, 1891 modulo 2790, i.e. the
single class `31 ∣ C` and `30 ∣ C - 1`. So it suffices to show `30 ∣ C - 1` (the Korselt
condition for the prime factor 31), which we do directly from the definition:

* write `C = 31 ^ e * m` with `31 ∤ m` and pick by the Chinese remainder theorem a base `b`
  with `b ≡ 3 (mod 31)` and `b ≡ 1 (mod m)`; then `b` is coprime to `C`;
* the Carmichael property gives `b ^ (C - 1) ≡ 1 (mod C)`, hence `3 ^ (C - 1) ≡ 1 (mod 31)`;
* 3 is a primitive root modulo 31 (its powers `3 ^ r`, `0 < r < 30`, are never 1 mod 31),
  so `30 ∣ C - 1`;
* linear arithmetic (`omega`) with witness `n = C / 2790` finishes.

The hypothesis that `C` is not prime is not needed.
-/

namespace OMA.Work

open OMA.S_oeis_a182151

lemma exists_base (C : ℕ) (hC0 : C ≠ 0) : ∃ b : ℕ, b ≡ 3 [MOD 31] ∧ b.Coprime C := by
  obtain ⟨e, m, hm, hCe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hC0 31 (by norm_num)
  have hcop : Nat.Coprime 31 m := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hm
  obtain ⟨b, hb31, hbm⟩ := Nat.chineseRemainder hcop 3 1
  refine ⟨b, hb31, ?_⟩
  rw [hCe]
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.pow_right
    have : Nat.gcd b 31 = Nat.gcd 3 31 := hb31.gcd_eq
    simpa [Nat.Coprime] using this
  · have : Nat.gcd b m = Nat.gcd 1 m := hbm.gcd_eq
    simpa [Nat.Coprime] using this

lemma pow_three_mod (k : ℕ) : 3 ^ k % 31 = 3 ^ (k % 30) % 31 := by
  conv_lhs => rw [← Nat.div_add_mod k 30, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

lemma order_three (r : ℕ) (hr : r < 30) (h : 3 ^ r % 31 = 1) : r = 0 := by
  interval_cases r <;> simp_all

lemma three_pow_modEq (C : ℕ) (hC : IsCarmichael C) (h31 : 31 ∣ C) :
    3 ^ (C - 1) ≡ 1 [MOD 31] := by
  obtain ⟨h1, -, hb⟩ := hC
  obtain ⟨b, hb31, hbC⟩ := exists_base C (by omega)
  exact (hb31.pow _).symm.trans ((hb b hbC).of_dvd h31)

lemma sub_one_mod_thirty (C : ℕ) (h : 3 ^ (C - 1) ≡ 1 [MOD 31]) : (C - 1) % 30 = 0 := by
  unfold Nat.ModEq at h
  rw [pow_three_mod] at h
  exact order_three _ (Nat.mod_lt _ (by norm_num)) h

lemma forms (C : ℕ) (h1 : 1 < C) (h31 : 31 ∣ C) (h30 : (C - 1) % 30 = 0) :
    ∃ n : ℕ, C = 2790 * n + 31 ∨ C = 2790 * n + 31 ^ 2 ∨ C = 2790 * n + 31 * 61 := by
  refine ⟨C / 2790, ?_⟩
  omega

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_oeis_a182151.main := by
  intro C hC h31
  exact OMA.Work.forms C hC.1 h31
    (OMA.Work.sub_one_mod_thirty C (OMA.Work.three_pow_modEq C hC h31))
