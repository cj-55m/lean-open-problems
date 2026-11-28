import OMAStatements.S_oeis_a006694
import Mathlib

namespace OMA.A006694

open OMA.S_oeis_a006694

lemma cop (m : ℕ) : Nat.Coprime 2 (3 ^ m) := Nat.Coprime.pow_right _ (by norm_num)

/-- 2 is a primitive root modulo `3 ^ (m + 1)`. -/
lemma ord (m : ℕ) :
    orderOf (ZMod.unitOfCoprime 2 (cop (m + 1)) : (ZMod (3 ^ (m + 1)))ˣ) = 2 * 3 ^ m := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
  · have := ZMod.pow_totient (ZMod.unitOfCoprime 2 (cop (m + 1)))
    rwa [Nat.totient_prime_pow_succ Nat.prime_three, mul_comm] at this
  · intro p hp hpd hg
    have hg' := congrArg Units.val hg
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at hg'
    rcases (Nat.Prime.dvd_mul hp).1 hpd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h
      rw [Nat.mul_div_cancel_left _ (by norm_num)] at hg'
      have h3 := congrArg (ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero m)) (ZMod 3)) hg'
      simp only [map_pow, map_natCast, map_one] at h3
      have e : ((2 : ℕ) : ZMod 3) = -1 := by decide
      rw [e, Odd.neg_one_pow (Odd.pow (by decide))] at h3
      exact absurd h3 (by decide)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h)
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := by
        rcases m with _ | j
        · norm_num at hpd
        · exact ⟨j, rfl⟩
      have e1 : 2 * 3 ^ (j + 1) / 3 = 2 * 3 ^ j := by
        rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by norm_num)]
      have hg2 : ((4 ^ 3 ^ j : ℕ) : ZMod (3 ^ (j + 1 + 1))) = ((1 : ℕ) : ZMod (3 ^ (j + 1 + 1))) := by
        rw [e1, pow_mul] at hg'
        norm_num at hg' ⊢
        exact hg'
      replace hg' := (ZMod.natCast_eq_natCast_iff _ _ _).1 hg2
      have hd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).1 hg'.symm
      have hv : padicValNat 3 (4 ^ 3 ^ j - 1 ^ 3 ^ j) = padicValNat 3 (4 - 1) + padicValNat 3 (3 ^ j) :=
        padicValNat.pow_sub_pow (by decide) (by norm_num) (by norm_num) (by norm_num) (by positivity)
      rw [padicValNat.prime_pow, one_pow] at hv
      have h1 : padicValNat 3 (4 - 1) = 1 := by norm_num
      have hne : 4 ^ 3 ^ j - 1 ≠ 0 := by
        have : 4 ^ 1 ≤ 4 ^ 3 ^ j := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ (by norm_num))
        omega
      have hle := (padicValNat_dvd_iff_le hne).1 (by simpa using hd)
      omega

lemma gen (m u : ℕ) (hu : ¬ 3 ∣ u) : ∃ k : ℕ, (u : ZMod (3 ^ m)) = 2 ^ k := by
  rcases m with _ | m
  · have : Subsingleton (ZMod (3 ^ 0)) := by
      show Subsingleton (Fin 1)
      infer_instance
    exact ⟨0, Subsingleton.elim _ _⟩
  · have hc : Nat.Coprime u (3 ^ (m + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hu).symm
    have htop : Subgroup.zpowers (ZMod.unitOfCoprime 2 (cop (m + 1))) = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, ord, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow_succ Nat.prime_three]
      exact mul_comm _ _
    have hmem : ZMod.unitOfCoprime u hc ∈ Subgroup.zpowers (ZMod.unitOfCoprime 2 (cop (m + 1))) :=
      htop ▸ Subgroup.mem_top _
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr hmem
    refine ⟨k, ?_⟩
    have := congrArg Units.val hk
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] at this
    rw [← this]
    norm_num

lemma inv (n : ℕ) (x y : ZMod (3 ^ n)) (h : SameCoset (3 ^ n) x y) :
    addOrderOf x = addOrderOf y := by
  obtain ⟨k, rfl⟩ := h
  have h2 : IsUnit ((2 : ZMod (3 ^ n)) ^ k) := by
    have := (ZMod.unitOfCoprime 2 (cop n)).isUnit.pow k
    simpa using this
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    have := addOrderOf_nsmul_eq_zero (2 ^ k * x)
    rw [nsmul_eq_mul, mul_left_comm] at this
    rw [nsmul_eq_mul]
    exact h2.mul_right_eq_zero.1 this
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, mul_left_comm, ← nsmul_eq_mul,
      addOrderOf_nsmul_eq_zero, mul_zero]

lemma ne0 (n : ℕ) (j : Fin n) : ((3 ^ j.1 : ℕ) : ZMod (3 ^ n)) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h
  omega

lemma key (n : ℕ) :
    Nat.card (Quot (fun x y : {x : ZMod (3 ^ n) // x ≠ 0} => SameCoset (3 ^ n) x.1 y.1)) = n := by
  have hbij : Function.Bijective (fun j : Fin n =>
      (Quot.mk (fun x y : {x : ZMod (3 ^ n) // x ≠ 0} => SameCoset (3 ^ n) x.1 y.1)
        ⟨((3 ^ j.1 : ℕ) : ZMod (3 ^ n)), ne0 n j⟩)) := by
    constructor
    · intro i j hij
      have h := congrArg (Quot.lift (fun x : {x : ZMod (3 ^ n) // x ≠ 0} => addOrderOf x.1)
        (fun a b hab => inv n a.1 b.1 hab)) hij
      simp only at h
      rw [ZMod.addOrderOf_coe _ (by positivity), ZMod.addOrderOf_coe _ (by positivity),
        Nat.gcd_eq_right (pow_dvd_pow 3 i.2.le), Nat.gcd_eq_right (pow_dvd_pow 3 j.2.le),
        Nat.pow_div i.2.le (by norm_num), Nat.pow_div j.2.le (by norm_num)] at h
      have := Nat.pow_right_injective (by norm_num : 2 ≤ 3) h
      apply Fin.ext
      have := i.2
      have := j.2
      omega
    · intro q
      induction q using Quot.ind with
      | _ x =>
      obtain ⟨x, hx⟩ := x
      have hv : x.val ≠ 0 := fun h => hx ((ZMod.val_eq_zero x).1 h)
      obtain ⟨j, u, hu, huv⟩ := Nat.exists_eq_pow_mul_and_not_dvd hv 3 (by norm_num)
      have hlt : x.val < 3 ^ n := ZMod.val_lt x
      have hj : j < n := by
        apply (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).1
        have : 0 < u := Nat.pos_of_ne_zero (fun h => hu (h ▸ dvd_zero 3))
        calc 3 ^ j ≤ 3 ^ j * u := Nat.le_mul_of_pos_right _ this
          _ < 3 ^ n := huv ▸ hlt
      obtain ⟨k, hk⟩ := gen n u hu
      refine ⟨⟨j, hj⟩, Quot.sound ⟨k, ?_⟩⟩
      show x = 2 ^ k * ((3 ^ j : ℕ) : ZMod (3 ^ n))
      calc x = ((x.val : ℕ) : ZMod (3 ^ n)) := (ZMod.natCast_zmod_val x).symm
        _ = ((3 ^ j * u : ℕ) : ZMod (3 ^ n)) := by rw [huv]
        _ = 2 ^ k * ((3 ^ j : ℕ) : ZMod (3 ^ n)) := by rw [Nat.cast_mul, hk, mul_comm]
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij)]
  simp

lemma keyN (N n : ℕ) (hN : N = 3 ^ n) :
    Nat.card (Quot (fun x y : {x : ZMod N // x ≠ 0} => SameCoset N x.1 y.1)) = n := by
  subst hN
  exact key n

end OMA.A006694

theorem OMA.solution : type_of% @OMA.S_oeis_a006694.main := by
  intro n
  have h : 2 * ((3 ^ n - 1) / 2) + 1 = 3 ^ n := by
    have h1 : 3 ^ n % 2 = 1 := by
      rw [Nat.pow_mod]
      simp
    have hpos : 0 < 3 ^ n := by positivity
    generalize 3 ^ n = t at *
    omega
  exact OMA.A006694.keyN _ n h
