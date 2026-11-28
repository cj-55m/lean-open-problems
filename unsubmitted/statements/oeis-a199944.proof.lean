import OMAStatements.S_oeis_a199944
import Mathlib

namespace OMA.A199944Proof

open OMA.S_oeis_a199944

/-- The nonzero integers in `-n..n`. -/
noncomputable def S (n : ℕ) : Finset ℤ := (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0

theorem mem_S {n : ℕ} {z : ℤ} : z ∈ S n ↔ z ≠ 0 ∧ -(n : ℤ) ≤ z ∧ z ≤ n := by
  simp [S]

theorem sum_S (n : ℕ) (f : ℤ → ℤ) :
    ∑ z ∈ S n, f z = ∑ k ∈ Finset.range n, (f ((k : ℤ) + 1) + f (-((k : ℤ) + 1))) := by
  induction n with
  | zero =>
    have h : S 0 = ∅ := by
      ext z
      simp only [mem_S, Finset.notMem_empty, iff_false]
      push_cast
      omega
    simp [h]
  | succ n ih =>
    have h : S (n + 1) = insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) (S n)) := by
      ext z
      simp only [mem_S, Finset.mem_insert]
      push_cast
      omega
    have h1 : ((n : ℤ) + 1) ∉ insert (-((n : ℤ) + 1)) (S n) := by
      simp only [mem_S, Finset.mem_insert]
      omega
    have h2 : (-((n : ℤ) + 1)) ∉ S n := by
      simp only [mem_S]
      omega
    rw [h, Finset.sum_insert h1, Finset.sum_insert h2, ih, Finset.sum_range_succ]
    ring

theorem sum_one (n : ℕ) : ∑ _z ∈ S n, (1 : ℤ) = 2 * n := by
  rw [sum_S]
  simp
  ring

/-- parity indicator -/
def e (x : ℤ) : ℤ := if 2 ∣ x then 1 else 0

theorem sum_e (n : ℕ) : ∑ z ∈ S n, e z = (n : ℤ) - ((n % 2 : ℕ) : ℤ) := by
  rw [sum_S]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold e
    push_cast
    split_ifs <;> omega

theorem sum_ne (n : ℕ) (c : ℤ) {x : ℤ} (hx : x ∈ S n) :
    ∑ y ∈ S n, (if y ≠ x then c else 0) = (2 * n - 1) * c := by
  have h : ∀ y : ℤ, (if y ≠ x then c else 0) = c * 1 - (if y = x then c else 0) := by
    intro y
    by_cases hy : y = x <;> simp [hy]
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_one, Finset.sum_ite_eq', hx, if_true]
  ring

theorem sum_mid (n : ℕ) {x z : ℤ} (hx : x ∈ S n) (hz : z ∈ S n) :
    ∑ y ∈ S n, (if z + x = 2 * y then (1 : ℤ) else 0) =
      if 2 ∣ z + x ∧ z + x ≠ 0 then 1 else 0 := by
  rw [mem_S] at hx hz
  by_cases h : 2 ∣ z + x ∧ z + x ≠ 0
  · rw [if_pos h]
    obtain ⟨⟨c, hc⟩, h0⟩ := h
    have hcS : c ∈ S n := by
      rw [mem_S]
      omega
    have h' : ∀ y : ℤ, (z + x = 2 * y) ↔ y = c := by
      intro y
      omega
    simp only [h', Finset.sum_ite_eq', hcS, if_true]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro y hy
    rw [mem_S] at hy
    rw [if_neg]
    intro hEq
    exact h ⟨⟨y, hEq⟩, by omega⟩

theorem sum_par (n : ℕ) {x : ℤ} (hx : x ∈ S n) :
    ∑ z ∈ S n, (if z ≠ x then (if 2 ∣ z + x ∧ z + x ≠ 0 then (1 : ℤ) else 0) else 0) =
      e x * ((n : ℤ) - ((n % 2 : ℕ) : ℤ)) + (1 - e x) * ((n : ℤ) + ((n % 2 : ℕ) : ℤ)) - 2 := by
  have hx' := hx
  rw [mem_S] at hx'
  have hnx : -x ∈ S n := by
    rw [mem_S]
    omega
  have h : ∀ z : ℤ, (if z ≠ x then (if 2 ∣ z + x ∧ z + x ≠ 0 then (1 : ℤ) else 0) else 0) =
      (e x * e z + (1 - e x) * (1 - e z)) - (if z = x then 1 else 0)
        - (if z = -x then 1 else 0) := by
    intro z
    unfold e
    split_ifs <;> omega
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_e,
    sum_one, Finset.sum_ite_eq', hx, hnx, if_true]
  ring

theorem a_eq_card (n : ℕ) : a n = ((S n ×ˢ S n ×ˢ S n).filter (fun p : ℤ × ℤ × ℤ =>
    p.2.1 ≠ p.1 ∧ p.2.2 ≠ p.2.1 ∧ p.2.2 + p.1 ≠ 2 * p.2.1)).card := by
  unfold a
  refine Finset.card_bij' (fun x _ => (x 0, x 1, x 2)) (fun p _ => ![p.1, p.2.1, p.2.2])
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Fin.forall_fin_succ, Finset.mem_Icc,
      Finset.mem_product, mem_S] at hx ⊢
    simp at hx
    omega
  · intro p hp
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Fin.forall_fin_succ, Finset.mem_Icc,
      Finset.mem_product, mem_S] at hp ⊢
    simp
    omega
  · intro x hx
    funext i
    fin_cases i <;> rfl
  · intro p hp
    rfl

theorem a_eq (n : ℕ) :
    (a n : ℤ) = 8 * (n : ℤ) ^ 3 - 10 * (n : ℤ) ^ 2 + 6 * n - 2 * ((n % 2 : ℕ) : ℤ) := by
  rw [a_eq_card, Finset.card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_product]
  simp only [Finset.sum_product]
  have key : ∀ x y z : ℤ, (if y ≠ x ∧ z ≠ y ∧ z + x ≠ 2 * y then (1 : ℤ) else 0) =
      (if y ≠ x then (if z ≠ y then 1 else 0) else 0)
        - (if z ≠ x then (if z + x = 2 * y then 1 else 0) else 0) := by
    intro x y z
    split_ifs <;> omega
  simp only [key, Finset.sum_sub_distrib]
  have h1 : ∑ x ∈ S n, ∑ y ∈ S n, ∑ z ∈ S n,
      (if y ≠ x then (if z ≠ y then (1 : ℤ) else 0) else 0) =
      2 * n * ((2 * n - 1) * (2 * n - 1)) := by
    have i1 : ∀ x ∈ S n, ∑ y ∈ S n, ∑ z ∈ S n,
        (if y ≠ x then (if z ≠ y then (1 : ℤ) else 0) else 0) = (2 * n - 1) * (2 * n - 1) := by
      intro x hx
      rw [← sum_ne n (2 * (n : ℤ) - 1) hx]
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hyx : y ≠ x
      · simp only [hyx, if_true, ne_eq, not_false_eq_true]
        have := sum_ne n 1 hy
        simpa using this
      · simp [hyx]
    rw [Finset.sum_congr rfl i1, Finset.sum_const, nsmul_eq_mul]
    have := sum_one n
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    rw [this]
  have h2 : ∑ x ∈ S n, ∑ y ∈ S n, ∑ z ∈ S n,
      (if z ≠ x then (if z + x = 2 * y then (1 : ℤ) else 0) else 0) =
      ((n : ℤ) - ((n % 2 : ℕ) : ℤ)) * ((n : ℤ) - ((n % 2 : ℕ) : ℤ))
        + ((n : ℤ) + ((n % 2 : ℕ) : ℤ)) * ((n : ℤ) + ((n % 2 : ℕ) : ℤ)) - 2 * (2 * n) := by
    have i2 : ∀ x ∈ S n, ∑ y ∈ S n, ∑ z ∈ S n,
        (if z ≠ x then (if z + x = 2 * y then (1 : ℤ) else 0) else 0) =
        e x * ((n : ℤ) - ((n % 2 : ℕ) : ℤ)) + (1 - e x) * ((n : ℤ) + ((n % 2 : ℕ) : ℤ))
          - 2 := by
      intro x hx
      rw [Finset.sum_comm, ← sum_par n hx]
      apply Finset.sum_congr rfl
      intro z hz
      by_cases hzx : z ≠ x
      · simp only [hzx, if_true, ne_eq, not_false_eq_true]
        exact sum_mid n hx hz
      · simp [hzx]
    have hs2 : ∑ _x ∈ S n, (2 : ℤ) = 2 * (2 * n) := by
      rw [← sum_one n, Finset.mul_sum]
      simp
    rw [Finset.sum_congr rfl i2]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_e, sum_one, hs2]
    ring
  rw [h1, h2]
  have hr : (((n % 2 : ℕ) : ℤ)) * ((n % 2 : ℕ) : ℤ) = ((n % 2 : ℕ) : ℤ) := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  linear_combination (-2 : ℤ) * hr

/-- closed form as a function -/
def F (n : ℕ) : ℤ := 8 * (n : ℤ) ^ 3 - 10 * (n : ℤ) ^ 2 + 6 * n - 2 * ((n % 2 : ℕ) : ℤ)

theorem coeff_a (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.mk (fun n => (a n : ℤ))) = F k := by
  simp [a_eq, F]

theorem F_even (m : ℕ) : F (2 * m) = 8 * ((2 * m : ℕ) : ℤ) ^ 3 - 10 * ((2 * m : ℕ) : ℤ) ^ 2
    + 6 * ((2 * m : ℕ) : ℤ) := by
  have h : 2 * m % 2 = 0 := by omega
  simp [F, h]

theorem F_odd (m : ℕ) : F (2 * m + 1) = 8 * ((2 * m + 1 : ℕ) : ℤ) ^ 3
    - 10 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 + 6 * ((2 * m + 1 : ℕ) : ℤ) - 2 := by
  have h : (2 * m + 1) % 2 = 1 := by omega
  simp [F, h]

theorem F_rec (k : ℕ) :
    F (k + 5) - 3 * F (k + 4) + 2 * F (k + 3) + 2 * F (k + 2) - 3 * F (k + 1) + F k = 0 := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [show 2 * m + 5 = 2 * (m + 2) + 1 by ring, show 2 * m + 4 = 2 * (m + 2) by ring,
      show 2 * m + 3 = 2 * (m + 1) + 1 by ring, show 2 * m + 2 = 2 * (m + 1) by ring,
      F_odd, F_even, F_odd, F_even, F_odd, F_even]
    push_cast
    ring
  · rw [show 2 * m + 1 + 5 = 2 * (m + 3) by ring, show 2 * m + 1 + 4 = 2 * (m + 2) + 1 by ring,
      show 2 * m + 1 + 3 = 2 * (m + 2) by ring, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
      F_even, F_odd, F_even, F_odd, F_even, F_odd]
    push_cast
    ring

theorem gf : (1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) * PowerSeries.mk (fun n => (a n : ℤ)) =
      2 * PowerSeries.X *
        (1 + 15 * PowerSeries.X + 19 * PowerSeries.X ^ 2 + 13 * PowerSeries.X ^ 3) := by
  have h : ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) : PowerSeries ℤ) =
      1 - PowerSeries.C 3 * PowerSeries.X ^ 1 + PowerSeries.C 2 * PowerSeries.X ^ 2
        + PowerSeries.C 2 * PowerSeries.X ^ 3 - PowerSeries.C 3 * PowerSeries.X ^ 4
        + PowerSeries.X ^ 5 := by
    simp only [map_ofNat]
    ring
  have h2 : (2 * PowerSeries.X *
        (1 + 15 * PowerSeries.X + 19 * PowerSeries.X ^ 2 + 13 * PowerSeries.X ^ 3)
      : PowerSeries ℤ) = PowerSeries.C 2 * PowerSeries.X ^ 1 + PowerSeries.C 30 * PowerSeries.X ^ 2
        + PowerSeries.C 38 * PowerSeries.X ^ 3 + PowerSeries.C 26 * PowerSeries.X ^ 4 := by
    simp only [map_ofNat]
    ring
  rw [h, h2]
  ext k
  simp only [sub_mul, add_mul, mul_assoc, one_mul, map_sub, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, coeff_a]
  rcases k with _ | _ | _ | _ | _ | k
  · norm_num [F]
  · norm_num [F]
  · norm_num [F]
  · norm_num [F]
  · norm_num [F]
  · have h1 : ¬ (k + 1 + 1 + 1 + 1 + 1 = 1) := by omega
    have h2 : ¬ (k + 1 + 1 + 1 + 1 + 1 = 2) := by omega
    have h3 : ¬ (k + 1 + 1 + 1 + 1 + 1 = 3) := by omega
    have h4 : ¬ (k + 1 + 1 + 1 + 1 + 1 = 4) := by omega
    simp only [h1, h2, h3, h4, if_false, show 1 ≤ k + 1 + 1 + 1 + 1 + 1 by omega,
      show 2 ≤ k + 1 + 1 + 1 + 1 + 1 by omega, show 3 ≤ k + 1 + 1 + 1 + 1 + 1 by omega,
      show 4 ≤ k + 1 + 1 + 1 + 1 + 1 by omega, show 5 ≤ k + 1 + 1 + 1 + 1 + 1 by omega, if_true,
      show k + 1 + 1 + 1 + 1 + 1 - 1 = k + 4 by omega, show k + 1 + 1 + 1 + 1 + 1 - 2 = k + 3 by omega,
      show k + 1 + 1 + 1 + 1 + 1 - 3 = k + 2 by omega, show k + 1 + 1 + 1 + 1 + 1 - 4 = k + 1 by omega,
      show k + 1 + 1 + 1 + 1 + 1 - 5 = k by omega, show k + 1 + 1 + 1 + 1 + 1 = k + 5 by omega]
    have := F_rec k
    linarith

theorem even_form (n : ℕ) (_h1 : 1 ≤ n) (hn : Even n) :
    (a n : ℤ) = 6 * n - 10 * n ^ 2 + 8 * n ^ 3 := by
  have h : n % 2 = 0 := Nat.even_iff.mp hn
  rw [a_eq, h]
  push_cast
  ring

theorem odd_form (n : ℕ) (_h1 : 1 ≤ n) (hn : Odd n) :
    (a n : ℤ) = -2 + 6 * n - 10 * n ^ 2 + 8 * n ^ 3 := by
  have h : n % 2 = 1 := Nat.odd_iff.mp hn
  rw [a_eq, h]
  push_cast
  ring

end OMA.A199944Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a199944.main :=
  ⟨OMA.A199944Proof.gf, OMA.A199944Proof.even_form, OMA.A199944Proof.odd_form⟩
