import FormalConjectures.OEIS.«212334»

/-!
Proof of `OeisA212334.conjecture_1`: a(p) ≡ 1 (mod p^5) for primes p ≥ 5.
Chain (R := ZMod (p^2), u_k := (k : R)⁻¹):
  a p = 1 + Σ_{k=1}^{p-1} t p k;  k^3 t = p^3 U (exact, ℕ);  t = p^3 V with k^3 V = U;
  C(p-1,j) C(p+j,j) = (-1)^j in R;  (p+k) U = -k in R  ⟹  V = W := p u^4 - u^3 in R;
  W_k + W_{p-k} = 5 p u_k^4  ⟹  2 Σ W = 5 p Σ u^4;
  Σ k^{-4} = 0 in ZMod p for p ≥ 7; for p = 5, 5p = 25 = 0 in R;
  hence p^2 ∣ Σ V and p^5 ∣ Σ t.
-/

namespace FrontierAttempt

open Finset

/-- k-th summand of `OeisA212334.a p`. -/
def t (p k : ℕ) : ℕ := p.choose k * (p - 1).choose k * (p + k - 1).choose k ^ 2

/-- Reduced summand: `k^3 * t p k = p^3 * U p k`. -/
def U (p k : ℕ) : ℕ :=
  (p - 1).choose (k - 1) * (p - 1).choose k * (p + k - 1).choose (k - 1) ^ 2

/-- Closed form of `t p k / p^3` in `ZMod (p^2)`. -/
def W (p k : ℕ) : ZMod (p ^ 2) :=
  (p : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2))⁻¹) ^ 4 - ((k : ZMod (p ^ 2))⁻¹) ^ 3

/-! ## Group A: exact natural-number identities -/

/-- Split off the k = 0 term (which equals 1). -/
lemma a_split (p : ℕ) (hp : 1 ≤ p) :
    OeisA212334.a p = 1 + ∑ k ∈ Ico 1 p, t p k := by
  unfold OeisA212334.a
  rw [if_neg (by omega), Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp [t]

/-- Absorption: `k * C(p,k) = p * C(p-1,k-1)`. -/
lemma choose_absorb1 (p k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    k * p.choose k = p * (p - 1).choose (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Nat.add_one_mul_choose_eq, Nat.mul_comm]

/-- Absorption: `k * C(p+k-1,k) = p * C(p+k-1,k-1)`. -/
lemma choose_absorb2 (p k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    k * (p + k - 1).choose k = p * (p + k - 1).choose (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : p + (j + 1) - 1 = p + j := by omega
  rw [e, Nat.add_sub_cancel]
  have h := Nat.choose_succ_right_eq (p + j) j
  rw [Nat.add_sub_cancel] at h
  rw [Nat.mul_comm, h, Nat.mul_comm]

/-- `(p+k) * C(p+k-1,k-1) = k * C(p+k,k)`. -/
lemma choose_absorb3 (p k : ℕ) (hk : 1 ≤ k) :
    (p + k) * (p + k - 1).choose (k - 1) = k * (p + k).choose k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : p + (j + 1) - 1 = p + j := by omega
  rw [e, Nat.add_sub_cancel]
  have h := Nat.add_one_mul_choose_eq (p + j) j
  rw [Nat.mul_comm (j + 1)]
  exact h

/-- `k^3 * t = p^3 * U` (exact). From `choose_absorb1`, `choose_absorb2`. -/
lemma term_identity (p k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    k ^ 3 * t p k = p ^ 3 * U p k := by
  have h1 := choose_absorb1 p k hp hk
  have h2 := choose_absorb2 p k hp hk
  unfold t U
  calc k ^ 3 * (p.choose k * (p - 1).choose k * (p + k - 1).choose k ^ 2)
      = (k * p.choose k) * (p - 1).choose k * (k * (p + k - 1).choose k) ^ 2 := by ring
    _ = (p * (p - 1).choose (k - 1)) * (p - 1).choose k
          * (p * (p + k - 1).choose (k - 1)) ^ 2 := by rw [h1, h2]
    _ = p ^ 3 * ((p - 1).choose (k - 1) * (p - 1).choose k
          * (p + k - 1).choose (k - 1) ^ 2) := by ring

/-- Since `gcd(k,p)=1`, `p^3 ∣ t p k`, and the quotient `V` satisfies `k^3 * V = U`. -/
lemma term_factor (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    ∃ V : ℕ, t p k = p ^ 3 * V ∧ k ^ 3 * V = U p k := by
  have hid := term_identity p k hp.one_le hk
  have hcop : Nat.Coprime (p ^ 3) (k ^ 3) :=
    Nat.Coprime.pow 3 3 ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hk hkp))
  have hdvd : p ^ 3 ∣ t p k :=
    hcop.dvd_of_dvd_mul_left (Dvd.intro _ hid.symm)
  obtain ⟨V, hV⟩ := hdvd
  refine ⟨V, hV, ?_⟩
  have hpos : 0 < p ^ 3 := pow_pos hp.pos 3
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [← hid, hV]
  ring

/-! ## Group B: binomials modulo p^2 -/

/-- `1 ≤ k < p` is invertible in `ZMod (p^2)`. -/
lemma unit_cast (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    (k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ = 1 := by
  apply ZMod.coe_mul_inv_eq_one k
  apply Nat.Coprime.pow_right 2
  exact Nat.coprime_comm.1
    ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hk hkp))

/-- `p^2 = 0` in `ZMod (p^2)` (stated as a product so `linear_combination` can use it). -/
lemma p_sq_zero (p : ℕ) : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
  rw [← Nat.cast_mul, ← sq]
  exact ZMod.natCast_self _

/-- Helper (pure commutative-ring algebra) for the induction step of `central_prod`. -/
lemma central_step {R : Type*} [CommRing R] (a b a' b' c d P u s : R)
    (ih : a * b = s) (h1 : a' * c = a * d) (h2 : (P + c) * b = b' * c)
    (hd : d + c = P) (hu : c * u = 1) (hpp : P * P = 0) :
    a' * b' = s * (-1) := by
  linear_combination (-1 : R) * ih + (-(1 + u * c) * (a' * b' + a * b)) * hu
    + u ^ 2 * (b' * c * h1 - a * d * h2 + a * b * (P + c) * hd + a * b * hpp)

/-- Key congruence: `C(p-1,j) * C(p+j,j) ≡ (-1)^j (mod p^2)` for `j < p`.
Induction on j: `j * C(p-1,j) = (p-j) * C(p-1,j-1)` and `j * C(p+j,j) = (p+j) * C(p+j-1,j-1)`,
so `j^2 * A_j = (p^2 - j^2) * A_{j-1} = -j^2 * A_{j-1}`; cancel the unit `j^2`. -/
lemma central_prod (p j : ℕ) (hp : p.Prime) (hj : j < p) :
    (((p - 1).choose j : ℕ) : ZMod (p ^ 2)) * ((p + j).choose j : ℕ) = (-1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih' := ih (by omega)
    have h1 : (((p - 1).choose (j + 1) : ℕ) : ZMod (p ^ 2)) * ((j + 1 : ℕ) : ZMod (p ^ 2))
        = ((p - 1).choose j : ℕ) * ((p - 1 - j : ℕ) : ZMod (p ^ 2)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) (Nat.choose_succ_right_eq (p - 1) j)
      simpa only [Nat.cast_mul] using this
    have h2n : (p + j + 1) * (p + j).choose j = (p + (j + 1)).choose (j + 1) * (j + 1) :=
      Nat.add_one_mul_choose_eq (p + j) j
    have h2 : ((p : ZMod (p ^ 2)) + ((j + 1 : ℕ) : ZMod (p ^ 2))) * ((p + j).choose j : ℕ)
        = ((p + (j + 1)).choose (j + 1) : ℕ) * ((j + 1 : ℕ) : ZMod (p ^ 2)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) h2n
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this ⊢
      linear_combination this
    have hdn : (p - 1 - j) + (j + 1) = p := by omega
    have hd : ((p - 1 - j : ℕ) : ZMod (p ^ 2)) + ((j + 1 : ℕ) : ZMod (p ^ 2)) = p := by
      rw [← Nat.cast_add, hdn]
    have key := central_step _ _ _ _ _ _ _ _ _ ih' h1 h2 hd
      (unit_cast p (j + 1) hp (by omega) hj) (p_sq_zero p)
    rw [key, ← pow_succ]

/-- `(p+k) * U ≡ -k (mod p^2)`. From `central_prod` at `k-1` and `k`, and `choose_absorb3`. -/
lemma U_cast (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    ((p : ZMod (p ^ 2)) + k) * (U p k : ℕ) = -(k : ZMod (p ^ 2)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have c1 := central_prod p j hp (by omega)
  have c2 := central_prod p (j + 1) hp hkp
  have h2n : (p + j + 1) * (p + j).choose j = (p + (j + 1)).choose (j + 1) * (j + 1) :=
    Nat.add_one_mul_choose_eq (p + j) j
  have h2 : ((p : ZMod (p ^ 2)) + ((j + 1 : ℕ) : ZMod (p ^ 2))) * ((p + j).choose j : ℕ)
      = ((p + (j + 1)).choose (j + 1) : ℕ) * ((j + 1 : ℕ) : ZMod (p ^ 2)) := by
    have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) h2n
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this ⊢
    linear_combination this
  have e : p + (j + 1) - 1 = p + j := by omega
  have s : ((-1 : ZMod (p ^ 2))) ^ j * (-1) ^ (j + 1) = -1 := by
    rw [← pow_add]
    exact Odd.neg_one_pow ⟨j, by ring⟩
  unfold U
  rw [e, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  generalize (((p - 1).choose j : ℕ) : ZMod (p ^ 2)) = a at *
  generalize (((p - 1).choose (j + 1) : ℕ) : ZMod (p ^ 2)) = a' at *
  generalize (((p + j).choose j : ℕ) : ZMod (p ^ 2)) = b at *
  generalize (((p + (j + 1)).choose (j + 1) : ℕ) : ZMod (p ^ 2)) = b' at *
  generalize ((j + 1 : ℕ) : ZMod (p ^ 2)) = c at *
  generalize ((-1 : ZMod (p ^ 2))) ^ j = s0 at *
  generalize ((-1 : ZMod (p ^ 2))) ^ (j + 1) = s1 at *
  linear_combination a * a' * b * h2 + a' * b' * c * c1 + s0 * c * c2 + c * s

/-- If `k^3 * V = U` then `V ≡ p u^4 - u^3 (mod p^2)`.
(`(p+k)` has inverse `u - p u^2`; multiply `U_cast` through.) -/
lemma V_cast (p k V : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p)
    (hV : k ^ 3 * V = U p k) : (V : ZMod (p ^ 2)) = W p k := by
  have hu := unit_cast p k hp hk hkp
  have hpp := p_sq_zero p
  have hU := U_cast p k hp hk hkp
  rw [← hV, Nat.cast_mul, Nat.cast_pow] at hU
  unfold W
  generalize (k : ZMod (p ^ 2))⁻¹ = u at *
  generalize (k : ZMod (p ^ 2)) = c at *
  generalize (p : ZMod (p ^ 2)) = P at *
  generalize (V : ZMod (p ^ 2)) = v at *
  have hm : (P + c) * (u - P * u ^ 2) = 1 := by
    linear_combination (1 - P * u) * hu - u ^ 2 * hpp
  have hc3 : c ^ 3 * u ^ 3 = 1 := by
    linear_combination (c ^ 2 * u ^ 2 + c * u + 1) * hu
  linear_combination (-v) * hc3 + (-(c ^ 3 * u ^ 3 * v)) * hm
    + u ^ 3 * (u - P * u ^ 2) * hU + (-(u ^ 2 * (u - P * u ^ 2))) * hu

/-! ## Group C: the harmonic-type sum -/

/-- `(p-k)⁻¹ = -(u + p u^2)` in `ZMod (p^2)`. -/
lemma inv_reflect (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    (((p - k : ℕ) : ZMod (p ^ 2)))⁻¹ =
      -((k : ZMod (p ^ 2))⁻¹ + (p : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2))⁻¹) ^ 2) := by
  have hu := unit_cast p k hp hk hkp
  have hpp := p_sq_zero p
  apply ZMod.inv_eq_of_mul_eq_one
  rw [Nat.cast_sub hkp.le]
  linear_combination (1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹) * hu
    - ((k : ZMod (p ^ 2))⁻¹) ^ 2 * hpp

/-- Pairing `k ↔ p-k`. -/
lemma pair_sum (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    W p k + W p (p - k) = 5 * (p : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2))⁻¹) ^ 4 := by
  have hpp := p_sq_zero p
  unfold W
  rw [inv_reflect p k hp hk hkp]
  generalize (k : ZMod (p ^ 2))⁻¹ = u at *
  generalize (p : ZMod (p ^ 2)) = P at *
  linear_combination (7 * u ^ 5 + 7 * P * u ^ 6 + 4 * P ^ 2 * u ^ 7 + P ^ 3 * u ^ 8) * hpp

/-- `2 Σ W = 5 p Σ u^4`. From `pair_sum` and `Finset.sum_Ico_reflect`. -/
lemma two_sum_W (p : ℕ) (hp : p.Prime) :
    2 * ∑ k ∈ Ico 1 p, W p k =
      5 * (p : ZMod (p ^ 2)) * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2))⁻¹) ^ 4 := by
  have h := Finset.sum_Ico_reflect (fun j => W p j) 1 (m := p) (n := p) (Nat.le_succ p)
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at h
  rw [two_mul]
  nth_rewrite 2 [← h]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Ico] at hk
  exact pair_sum p k hp hk.1 hk.2

/-- `Σ_{k=1}^{p-1} k^{-4} = 0` in `ZMod p` for primes `p ≥ 7` (since `p - 1 ∤ 4`). -/
lemma powsum_modp (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ 4 = 0 := by
  haveI := Fact.mk hp
  have h1 : ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ 4 = ∑ k ∈ Ico 1 p, (k : ZMod p) ^ (p - 5) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk0 : (k : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.le_of_dvd (by omega) h0
      omega
    have h2 := ZMod.pow_card_sub_one_eq_one hk0
    rw [inv_pow]
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_add]
    have : p - 5 + 4 = p - 1 := by omega
    rw [this]
    exact h2
  have h2 : ∑ k ∈ Ico 1 p, (k : ZMod p) ^ (p - 5) = ∑ k ∈ range p, (k : ZMod p) ^ (p - 5) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p)]
    rw [Nat.cast_zero, zero_pow (by omega), zero_add]
  have h3 : ∑ k ∈ range p, (k : ZMod p) ^ (p - 5) = ∑ x : ZMod p, x ^ (p - 5) := by
    apply Finset.sum_nbij' (fun k : ℕ => (k : ZMod p)) (fun x : ZMod p => x.val)
    · intro a _
      exact Finset.mem_univ _
    · intro a _
      rw [Finset.mem_range]
      exact ZMod.val_lt a
    · intro a ha
      rw [Finset.mem_range] at ha
      exact ZMod.val_cast_of_lt ha
    · intro a _
      exact ZMod.natCast_zmod_val a
    · intro a _
      rfl
  rw [h1, h2, h3]
  apply FiniteField.sum_pow_lt_card_sub_one
  rw [ZMod.card p]
  omega

/-- An element of `ZMod (p^2)` that reduces to 0 mod p is killed by p. -/
lemma p_mul_eq_zero_of_cast (p : ℕ) (hp : p.Prime) (x : ZMod (p ^ 2))
    (hx : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) x = 0) :
    (p : ZMod (p ^ 2)) * x = 0 := by
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have h := congrArg (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))
    (ZMod.natCast_zmod_val x)
  rw [map_natCast, hx, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hm]
  exact ⟨m, by ring⟩

/-- `p * Σ u^4 = 0` in `ZMod (p^2)` for `p ≥ 7`. -/
lemma p_H4_zero (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 2)) * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2))⁻¹) ^ 4 = 0 := by
  haveI := Fact.mk hp
  apply p_mul_eq_zero_of_cast p hp
  rw [map_sum, ← powsum_modp p hp hp7]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Ico] at hk
  have hu := congrArg (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))
    (unit_cast p k hp hk.1 hk.2)
  rw [map_mul, map_natCast, map_one] at hu
  rw [map_pow, eq_inv_of_mul_eq_one_right hu]

/-- `5 p Σ u^4 = 0` for all primes `p ≥ 5` (`p = 5`: `25 = 0` in `ZMod 25`). -/
lemma five_p_H4_zero (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    5 * (p : ZMod (p ^ 2)) * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 2))⁻¹) ^ 4 = 0 := by
  rcases hp5.eq_or_lt with rfl | hlt
  · have h : (5 : ZMod (5 ^ 2)) * ((5 : ℕ) : ZMod (5 ^ 2)) = 0 := by
      have h0 := p_sq_zero 5
      rw [Nat.cast_ofNat] at h0 ⊢
      exact h0
    rw [h, zero_mul]
  · have hp7 : 7 ≤ p := by
      rcases Nat.lt_or_ge 6 p with h | h
      · exact h
      · have h6 : p = 6 := by omega
        subst h6
        exact absurd hp (by norm_num)
    rw [mul_assoc, p_H4_zero p hp hp7, mul_zero]

/-- `Σ W = 0` (2 is a unit of `ZMod (p^2)` for odd p). -/
lemma sum_W_zero (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∑ k ∈ Ico 1 p, W p k = 0 := by
  have h2 : 2 * ∑ k ∈ Ico 1 p, W p k = 0 := by
    rw [two_sum_W p hp, five_p_H4_zero p hp hp5]
  have hc : ((2 : ℕ) : ZMod (p ^ 2)) * ((2 : ℕ) : ZMod (p ^ 2))⁻¹ = 1 := by
    apply ZMod.coe_mul_inv_eq_one
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  rw [Nat.cast_ofNat] at hc
  generalize ∑ k ∈ Ico 1 p, W p k = S at *
  linear_combination (-S) * hc + (2 : ZMod (p ^ 2))⁻¹ * h2

/-! ## Assembly -/

/-- `p^5 ∣ Σ_{k=1}^{p-1} t p k`. Choose `V` by `term_factor`; `Σ t = p^3 Σ V`,
`(Σ V : ZMod (p^2)) = Σ W = 0` so `p^2 ∣ Σ V`. -/
lemma sum_t_dvd (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ^ 5 ∣ ∑ k ∈ Ico 1 p, t p k := by
  have h : ∀ k ∈ Ico 1 p, ∃ V : ℕ, t p k = p ^ 3 * V ∧ k ^ 3 * V = U p k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    exact term_factor p k hp hk.1 hk.2
  choose! V hV using h
  have hsum : ∑ k ∈ Ico 1 p, t p k = p ^ 3 * ∑ k ∈ Ico 1 p, V k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k hk => (hV k hk).1)
  have hcast : ((∑ k ∈ Ico 1 p, V k : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [Nat.cast_sum, ← sum_W_zero p hp hp5]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_Ico.1 hk
    exact V_cast p k (V k) hp hk'.1 hk'.2 (hV k hk).2
  have hd : p ^ 2 ∣ ∑ k ∈ Ico 1 p, V k := (ZMod.natCast_eq_zero_iff _ _).1 hcast
  rw [hsum, show p ^ 5 = p ^ 3 * p ^ 2 by ring]
  exact Nat.mul_dvd_mul_left _ hd

/-- OEIS A212334 conjecture 1. -/
theorem solution (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    OeisA212334.a p % (p ^ 5) = 1 := by
  rw [a_split p (by omega)]
  obtain ⟨m, hm⟩ := sum_t_dvd p hp hp5
  rw [hm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (Nat.one_lt_pow (by norm_num) (by omega))

end FrontierAttempt
