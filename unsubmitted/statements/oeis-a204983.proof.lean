import OMAStatements.S_oeis_a204983
import Mathlib

namespace OMA.A204983Proof

open OMA.S_oeis_a204983

theorem setup (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, n = 2 ^ padicValNat 2 n * m ∧ oddPart n = m ∧ Nat.Coprime 2 m ∧ 0 < m := by
  obtain ⟨m, hm⟩ := (pow_padicValNat_dvd : 2 ^ padicValNat 2 n ∣ n)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, Nat.mul_zero] at hm
      omega
    · exact h
  have hmodd : ¬ 2 ∣ m := by
    intro h
    have h2 : 2 ^ (padicValNat 2 n + 1) ∣ n := by
      rw [pow_succ]
      nth_rewrite 2 [hm]
      exact Nat.mul_dvd_mul_left _ h
    exact pow_succ_padicValNat_not_dvd (by omega) h2
  refine ⟨m, hm, ?_, (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hmodd, hm0⟩
  unfold oddPart
  nth_rewrite 1 [hm]
  exact Nat.mul_div_cancel_left m (by positivity)

theorem ord_pos (n : ℕ) (hn : 1 ≤ n) : 0 < A007733 n := by
  obtain ⟨m, -, hop, hcop, hm0⟩ := setup n hn
  unfold A007733
  rw [hop, orderOf_pos_iff, isOfFinOrder_iff_pow_eq_one]
  refine ⟨Nat.totient m, Nat.totient_pos.2 hm0, ?_⟩
  have h := congrArg Units.val (ZMod.pow_totient (ZMod.unitOfCoprime 2 hcop))
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at h
  exact_mod_cast h

theorem key (n : ℕ) (hn : 1 ≤ n) (j k : ℕ) (hj : 1 ≤ j) (hjk : j < k) :
    n ∣ 2 ^ (k - 1) - 2 ^ (j - 1) ↔ padicValNat 2 n ≤ j - 1 ∧ A007733 n ∣ k - j := by
  obtain ⟨m, hm, hop, hcop, hm0⟩ := setup n hn
  obtain ⟨e, rfl⟩ : ∃ e, k = j + e := ⟨k - j, by omega⟩
  have he : 1 ≤ e := by omega
  have hfac : 2 ^ (j + e - 1) - 2 ^ (j - 1) = 2 ^ (j - 1) * (2 ^ e - 1) := by
    rw [show j + e - 1 = (j - 1) + e by omega, pow_add, Nat.mul_sub, Nat.mul_one]
  have hodd : ¬ 2 ∣ 2 ^ e - 1 := by
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    have : 1 ≤ 2 ^ f := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  have hc1 : Nat.Coprime (2 ^ padicValNat 2 n) (2 ^ e - 1) :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd)
  have hc2 : Nat.Coprime m (2 ^ (j - 1)) := (Nat.Coprime.pow_left _ hcop).symm
  have hc3 : Nat.Coprime (2 ^ padicValNat 2 n) m := Nat.Coprime.pow_left _ hcop
  have hord : m ∣ 2 ^ e - 1 ↔ A007733 n ∣ e := by
    unfold A007733
    rw [hop, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub Nat.one_le_two_pow, sub_eq_zero]
    push_cast
    rfl
  rw [hfac, show j + e - j = e by omega, ← hord, ← Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)]
  constructor
  · intro h
    have h1 : 2 ^ padicValNat 2 n ∣ 2 ^ (j - 1) * (2 ^ e - 1) :=
      Dvd.dvd.trans (Dvd.intro _ hm.symm) h
    have h2 : m ∣ 2 ^ (j - 1) * (2 ^ e - 1) :=
      Dvd.dvd.trans (Dvd.intro_left _ hm.symm) h
    exact ⟨hc1.dvd_of_dvd_mul_right h1, hc2.dvd_of_dvd_mul_left h2⟩
  · rintro ⟨h1, h2⟩
    rw [hm]
    exact Nat.mul_dvd_mul h1 h2

theorem kLeast_eq (n : ℕ) (hn : 1 ≤ n) : kLeast n = padicValNat 2 n + 1 + A007733 n := by
  have hd := ord_pos n hn
  unfold kLeast
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨padicValNat 2 n + 1, by omega, by omega, ?_⟩
    rw [key n hn _ _ (by omega) (by omega)]
    exact ⟨by omega, by rw [Nat.add_sub_cancel_left]⟩
  · rintro k ⟨j, hj, hjk, h⟩
    rw [key n hn j k hj hjk] at h
    have := Nat.le_of_dvd (by omega) h.2
    omega

theorem jLeast_eq (n : ℕ) (hn : 1 ≤ n) : jLeast n = padicValNat 2 n + 1 := by
  have hd := ord_pos n hn
  unfold jLeast
  rw [kLeast_eq n hn]
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨by omega, by omega, ?_⟩
    rw [key n hn _ _ (by omega) (by omega)]
    exact ⟨by omega, by rw [Nat.add_sub_cancel_left]⟩
  · rintro j ⟨hj, hjk, h⟩
    rw [key n hn j _ hj hjk] at h
    omega

theorem main' (n : ℕ) (hn : 1 ≤ n) : a n = 2 ^ padicValNat 2 n * (2 ^ A007733 n - 1) := by
  unfold a
  rw [kLeast_eq n hn, jLeast_eq n hn,
    show padicValNat 2 n + 1 + A007733 n - 1 = padicValNat 2 n + A007733 n by omega,
    show padicValNat 2 n + 1 - 1 = padicValNat 2 n by omega, pow_add, Nat.mul_sub, Nat.mul_one]

end OMA.A204983Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a204983.main :=
  OMA.A204983Proof.main'
