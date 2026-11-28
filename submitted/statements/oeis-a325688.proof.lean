import OMAStatements.S_oeis_a325688
import Mathlib

namespace OMA.A325688Proof

open Finset

/-- The defining condition, for positive parts, in arithmetic form. -/
theorem cond_iff (x y z : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    (∀ u ∈ OMA.S_oeis_a325688.consecutive x y z, ∀ v ∈ OMA.S_oeis_a325688.consecutive x y z,
      u.sum = v.sum → u = v) ↔ (z ≠ x + y ∧ x ≠ y + z ∧ (x ≠ z ∨ x = y)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro hc
      have := h [z] (by simp [OMA.S_oeis_a325688.consecutive]) [x, y]
        (by simp [OMA.S_oeis_a325688.consecutive]) (by simp; omega)
      simp at this
    · intro hc
      have := h [x] (by simp [OMA.S_oeis_a325688.consecutive]) [y, z]
        (by simp [OMA.S_oeis_a325688.consecutive]) (by simp; omega)
      simp at this
    · by_contra hc
      have := h [x, y] (by simp [OMA.S_oeis_a325688.consecutive]) [y, z]
        (by simp [OMA.S_oeis_a325688.consecutive]) (by simp; omega)
      simp at this
      omega
  · rintro ⟨h1, h2, h3⟩ u hu v hv hs
    simp only [OMA.S_oeis_a325688.consecutive, List.mem_cons, List.not_mem_nil, or_false]
      at hu hv
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.sum_cons, List.sum_nil, add_zero, List.cons.injEq, and_true] at hs ⊢ <;>
      omega

/-- Pairs `(x, y)` of positive integers with `x + y < n`. -/
def P (n : ℕ) : Finset (ℕ × ℕ) := (Icc 1 n ×ˢ Icc 1 n).filter fun p => p.1 + p.2 < n

/-- The good pairs: `(x, y, n - x - y)` satisfies the condition. -/
def Q (n : ℕ) : Finset (ℕ × ℕ) :=
  (P n).filter fun p => 2 * (p.1 + p.2) ≠ n ∧ 2 * p.1 ≠ n ∧ (2 * p.1 + p.2 ≠ n ∨ p.1 = p.2)

theorem a_eq (n : ℕ) : OMA.S_oeis_a325688.a n = (Q n).card := by
  unfold OMA.S_oeis_a325688.a
  rw [Finset.filter_congr (q := fun t : ℕ × ℕ × ℕ => t.1 + t.2.1 + t.2.2 = n ∧
      (t.2.2 ≠ t.1 + t.2.1 ∧ t.1 ≠ t.2.1 + t.2.2 ∧ (t.1 ≠ t.2.2 ∨ t.1 = t.2.1)))]
  · apply Finset.card_nbij' (fun t => (t.1, t.2.1)) (fun p => (p.1, p.2, n - p.1 - p.2))
    · rintro ⟨x, y, z⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_Icc, P, Q] at h ⊢
      omega
    · rintro ⟨x, y⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_Icc, P, Q] at h ⊢
      omega
    · rintro ⟨x, y, z⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_Icc, P, Q, Prod.mk.injEq, true_and, and_true] at h ⊢
      omega
    · rintro ⟨x, y⟩ _
      rfl
  · rintro ⟨x, y, z⟩ h
    simp only [mem_product, mem_Icc] at h
    rw [cond_iff x y z h.1.1 h.2.1.1 h.2.2.1]

theorem card_P (n : ℕ) : 2 * (P n).card = (n - 1) * (n - 2) := by
  induction n with
  | zero =>
    have : P 0 = ∅ := by
      ext ⟨x, y⟩
      simp only [P, mem_filter, mem_product, mem_Icc, notMem_empty, iff_false]
      omega
    simp [this]
  | succ k ih =>
    have hD : ((Icc 1 (k + 1) ×ˢ Icc 1 (k + 1)).filter fun p : ℕ × ℕ => p.1 + p.2 = k).card =
        k - 1 := by
      have : ((Icc 1 (k + 1) ×ˢ Icc 1 (k + 1)).filter fun p : ℕ × ℕ => p.1 + p.2 = k).card =
          (Icc 1 (k - 1)).card := by
        apply Finset.card_nbij' (fun p => p.1) (fun x => (x, k - x))
        · rintro ⟨x, y⟩ h
          simp only [mem_coe, mem_filter, mem_product, mem_Icc] at h ⊢
          omega
        · intro x h
          simp only [mem_coe, mem_filter, mem_product, mem_Icc] at h ⊢
          omega
        · rintro ⟨x, y⟩ h
          simp only [mem_coe, mem_filter, mem_product, mem_Icc, Prod.mk.injEq, true_and, and_true] at h ⊢
          omega
        · intro x _
          rfl
      rw [this, Nat.card_Icc]
      omega
    have hU : P (k + 1) = P k ∪
        ((Icc 1 (k + 1) ×ˢ Icc 1 (k + 1)).filter fun p : ℕ × ℕ => p.1 + p.2 = k) := by
      ext ⟨x, y⟩
      simp only [P, mem_filter, mem_product, mem_Icc, mem_union]
      omega
    have hd : Disjoint (P k)
        ((Icc 1 (k + 1) ×ˢ Icc 1 (k + 1)).filter fun p : ℕ × ℕ => p.1 + p.2 = k) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [P, mem_filter, mem_product, mem_Icc] at h1 h2
      omega
    rw [hU, Finset.card_union_of_disjoint hd, hD, mul_add, ih]
    rcases k with _ | _ | k
    · rfl
    · rfl
    · show (k + 1) * k + 2 * (k + 1) = (k + 2) * (k + 1)
      ring

/-- The count of the first two bad families. -/
def E (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 - 1 else 0

theorem card_bad1 (n : ℕ) : ((P n).filter fun p => 2 * (p.1 + p.2) = n).card = E n := by
  unfold E
  split_ifs with hn
  · have : ((P n).filter fun p => 2 * (p.1 + p.2) = n).card = (Icc 1 (n / 2 - 1)).card := by
      apply Finset.card_nbij' (fun p => p.1) (fun x => (x, n / 2 - x))
      · rintro ⟨x, y⟩ h
        simp only [mem_coe, mem_filter, mem_product, mem_Icc, P] at h ⊢
        omega
      · intro x h
        simp only [mem_coe, mem_filter, mem_product, mem_Icc, P] at h ⊢
        omega
      · rintro ⟨x, y⟩ h
        simp only [mem_coe, mem_filter, mem_product, mem_Icc, P, Prod.mk.injEq, true_and, and_true] at h ⊢
        omega
      · intro x _
        rfl
    rw [this, Nat.card_Icc]
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ _
    omega

theorem card_bad2 (n : ℕ) : ((P n).filter fun p => 2 * p.1 = n).card = E n := by
  unfold E
  split_ifs with hn
  · have : ((P n).filter fun p => 2 * p.1 = n).card = (Icc 1 (n / 2 - 1)).card := by
      apply Finset.card_nbij' (fun p => p.2) (fun y => (n / 2, y))
      · rintro ⟨x, y⟩ h
        simp only [mem_coe, mem_filter, mem_product, mem_Icc, P] at h ⊢
        omega
      · intro y h
        simp only [mem_coe, mem_filter, mem_product, mem_Icc, P] at h ⊢
        omega
      · rintro ⟨x, y⟩ h
        simp only [mem_coe, mem_filter, mem_product, mem_Icc, P, Prod.mk.injEq, true_and, and_true] at h ⊢
        omega
      · intro y _
        rfl
    rw [this, Nat.card_Icc]
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ _
    omega

theorem card_C (n : ℕ) : ((P n).filter fun p => 2 * p.1 + p.2 = n).card = (n - 1) / 2 := by
  have : ((P n).filter fun p => 2 * p.1 + p.2 = n).card = (Icc 1 ((n - 1) / 2)).card := by
    apply Finset.card_nbij' (fun p => p.1) (fun x => (x, n - 2 * x))
    · rintro ⟨x, y⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_Icc, P] at h ⊢
      omega
    · intro x h
      simp only [mem_coe, mem_filter, mem_product, mem_Icc, P] at h ⊢
      omega
    · rintro ⟨x, y⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_Icc, P, Prod.mk.injEq, true_and, and_true] at h ⊢
      omega
    · intro x _
      rfl
  rw [this, Nat.card_Icc]
  omega

theorem card_D (n : ℕ) :
    ((P n).filter fun p => 2 * p.1 + p.2 = n ∧ p.1 = p.2).card = n / 3 - (n - 1) / 3 := by
  have : ((P n).filter fun p => 2 * p.1 + p.2 = n ∧ p.1 = p.2).card =
      (Ioc ((n - 1) / 3) (n / 3)).card := by
    apply Finset.card_nbij' (fun p => p.1) (fun x => (x, x))
    · rintro ⟨x, y⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_Icc, mem_Ioc, P, and_true, true_and] at h ⊢
      omega
    · intro x h
      simp only [mem_coe, mem_filter, mem_product, mem_Icc, mem_Ioc, P, and_true, true_and] at h ⊢
      omega
    · rintro ⟨x, y⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_Icc, P, Prod.mk.injEq, true_and, and_true] at h ⊢
      omega
    · intro x _
      rfl
  rw [this, Nat.card_Ioc]

/-- Closed form: `2 a(n) + 4 E(n) + 2 ⌊(n-1)/2⌋ = (n-1)(n-2) + 2 [3 ∣ n, n ≥ 3]`. -/
theorem cf (n : ℕ) :
    2 * OMA.S_oeis_a325688.a n + 4 * E n + 2 * ((n - 1) / 2) =
      (n - 1) * (n - 2) + 2 * (n / 3 - (n - 1) / 3) := by
  rw [a_eq]
  have h1 := Finset.card_filter_add_card_filter_not
    (s := P n) (fun p : ℕ × ℕ => 2 * (p.1 + p.2) = n)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (P n).filter fun p : ℕ × ℕ => ¬ 2 * (p.1 + p.2) = n) (fun p : ℕ × ℕ => 2 * p.1 = n)
  have h3 := Finset.card_filter_add_card_filter_not
    (s := ((P n).filter fun p : ℕ × ℕ => ¬ 2 * (p.1 + p.2) = n).filter
      fun p : ℕ × ℕ => ¬ 2 * p.1 = n) (fun p : ℕ × ℕ => 2 * p.1 + p.2 = n ∧ p.1 ≠ p.2)
  have h4 := Finset.card_filter_add_card_filter_not
    (s := (P n).filter fun p : ℕ × ℕ => 2 * p.1 + p.2 = n) (fun p : ℕ × ℕ => p.1 = p.2)
  have e2 : (((P n).filter fun p : ℕ × ℕ => ¬ 2 * (p.1 + p.2) = n).filter
      fun p : ℕ × ℕ => 2 * p.1 = n) = (P n).filter fun p : ℕ × ℕ => 2 * p.1 = n := by
    ext ⟨x, y⟩
    simp only [P, mem_filter, mem_product, mem_Icc]
    omega
  have e3 : ((((P n).filter fun p : ℕ × ℕ => ¬ 2 * (p.1 + p.2) = n).filter
      fun p : ℕ × ℕ => ¬ 2 * p.1 = n).filter
        fun p : ℕ × ℕ => 2 * p.1 + p.2 = n ∧ p.1 ≠ p.2) =
      (P n).filter fun p : ℕ × ℕ => 2 * p.1 + p.2 = n ∧ p.1 ≠ p.2 := by
    ext ⟨x, y⟩
    simp only [P, mem_filter, mem_product, mem_Icc]
    omega
  have e4 : ((((P n).filter fun p : ℕ × ℕ => ¬ 2 * (p.1 + p.2) = n).filter
      fun p : ℕ × ℕ => ¬ 2 * p.1 = n).filter
        fun p : ℕ × ℕ => ¬ (2 * p.1 + p.2 = n ∧ p.1 ≠ p.2)) = Q n := by
    ext ⟨x, y⟩
    simp only [Q, P, mem_filter, mem_product, mem_Icc]
    omega
  have e5 : (((P n).filter fun p : ℕ × ℕ => 2 * p.1 + p.2 = n).filter
      fun p : ℕ × ℕ => p.1 = p.2) =
      (P n).filter fun p : ℕ × ℕ => 2 * p.1 + p.2 = n ∧ p.1 = p.2 := by
    ext ⟨x, y⟩
    simp only [P, mem_filter, mem_product, mem_Icc]
    omega
  have e6 : (((P n).filter fun p : ℕ × ℕ => 2 * p.1 + p.2 = n).filter
      fun p : ℕ × ℕ => ¬ p.1 = p.2) =
      (P n).filter fun p : ℕ × ℕ => 2 * p.1 + p.2 = n ∧ p.1 ≠ p.2 := by
    ext ⟨x, y⟩
    simp only [P, mem_filter, mem_product, mem_Icc]
    omega
  rw [e2] at h2
  rw [e3, e4] at h3
  rw [e5, e6] at h4
  rw [card_bad1] at h1
  rw [card_bad2] at h2
  rw [card_D, card_C] at h4
  have hP := card_P n
  omega

theorem recur (m : ℕ) :
    OMA.S_oeis_a325688.a (m + 8) + OMA.S_oeis_a325688.a (m + 4) +
        2 * OMA.S_oeis_a325688.a (m + 3) =
      2 * OMA.S_oeis_a325688.a (m + 6) + OMA.S_oeis_a325688.a (m + 5) +
        OMA.S_oeis_a325688.a (m + 1) := by
  have f8 := cf (m + 8)
  have f6 := cf (m + 6)
  have f5 := cf (m + 5)
  have f4 := cf (m + 4)
  have f3 := cf (m + 3)
  have f1 := cf (m + 1)
  have p8 : (m + 8 - 1) * (m + 8 - 2) = m * m + 13 * m + 42 := by
    show (m + 7) * (m + 6) = _
    ring
  have p6 : (m + 6 - 1) * (m + 6 - 2) = m * m + 9 * m + 20 := by
    show (m + 5) * (m + 4) = _
    ring
  have p5 : (m + 5 - 1) * (m + 5 - 2) = m * m + 7 * m + 12 := by
    show (m + 4) * (m + 3) = _
    ring
  have p4 : (m + 4 - 1) * (m + 4 - 2) = m * m + 5 * m + 6 := by
    show (m + 3) * (m + 2) = _
    ring
  have p3 : (m + 3 - 1) * (m + 3 - 2) = m * m + 3 * m + 2 := by
    show (m + 2) * (m + 1) = _
    ring
  have p1 : (m + 1 - 1) * (m + 1 - 2) + m = m * m := by
    rcases m with _ | m
    · rfl
    · show (m + 1) * m + (m + 1) = (m + 1) * (m + 1)
      ring
  have q8 : E (m + 8) + m % 2 = E (m + 6) + 1 := by
    unfold E
    split_ifs <;> omega
  have q6 : E (m + 6) + m % 2 = E (m + 4) + 1 := by
    unfold E
    split_ifs <;> omega
  have q5 : E (m + 5) + (m + 1) % 2 = E (m + 3) + 1 := by
    unfold E
    split_ifs <;> omega
  have q3 : E (m + 3) + (m + 1) % 2 = E (m + 1) + 1 := by
    unfold E
    split_ifs <;> omega
  omega

theorem small (n : ℕ) (h : n < 8) :
    (OMA.S_oeis_a325688.a n : ℤ) =
      if n = 3 then 1 else if n = 5 then 4 else if n = 6 then 5 else if n = 7 then 12
      else 0 := by
  have f := cf n
  interval_cases n <;> simp [E] at f ⊢ <;> omega

end OMA.A325688Proof

open OMA.A325688Proof PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a325688.main := by
  have hrec : ∀ n : ℕ, 7 < n →
      (OMA.S_oeis_a325688.a n : ℤ) = 2 * OMA.S_oeis_a325688.a (n - 2) +
        OMA.S_oeis_a325688.a (n - 3) - OMA.S_oeis_a325688.a (n - 4) -
        2 * OMA.S_oeis_a325688.a (n - 5) + OMA.S_oeis_a325688.a (n - 7) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have h := recur m
    have e2 : m + 8 - 2 = m + 6 := rfl
    have e3 : m + 8 - 3 = m + 5 := rfl
    have e4 : m + 8 - 4 = m + 4 := rfl
    have e5 : m + 8 - 5 = m + 3 := rfl
    have e7 : m + 8 - 7 = m + 1 := rfl
    rw [e2, e3, e4, e5, e7]
    have hz := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at hz
    linarith
  refine ⟨?_, hrec⟩
  have hD : ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X + X ^ 2) : PowerSeries ℤ) =
      1 - C 2 * X ^ 2 - X ^ 3 + X ^ 4 + C 2 * X ^ 5 - X ^ 7 := by
    simp only [map_ofNat]
    ring
  have hN : ((X : PowerSeries ℤ) ^ 3 * (1 + 2 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4)) =
      X ^ 3 + C 2 * X ^ 5 + C 4 * X ^ 6 + C 5 * X ^ 7 := by
    simp only [map_ofNat]
    ring
  rw [hD, hN]
  ext n
  have hl : ∀ (c : ℤ) (k : ℕ), coeff n (mk (fun n => (OMA.S_oeis_a325688.a n : ℤ)) *
      (C c * X ^ k)) = if k ≤ n then c * OMA.S_oeis_a325688.a (n - k) else 0 := by
    intro c k
    rw [mul_comm, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_mk]
    split_ifs <;> simp
  have hl1 : ∀ k : ℕ, coeff n (mk (fun n => (OMA.S_oeis_a325688.a n : ℤ)) * X ^ k) =
      if k ≤ n then (OMA.S_oeis_a325688.a (n - k) : ℤ) else 0 := by
    intro k
    rw [coeff_mul_X_pow', coeff_mk]
  have hr : ∀ (c : ℤ) (k : ℕ), coeff n (C c * (X : PowerSeries ℤ) ^ k) =
      if n = k then c else 0 := by
    intro c k
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs <;> simp
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, hl, hl1, hr, coeff_mk, coeff_X_pow]
  by_cases hn : n < 8
  · have s0 := small n hn
    have s2 := small (n - 2) (by omega)
    have s3 := small (n - 3) (by omega)
    have s4 := small (n - 4) (by omega)
    have s5 := small (n - 5) (by omega)
    have s7 := small (n - 7) (by omega)
    interval_cases n <;> simp_all
  · rw [not_lt] at hn
    have := hrec n (by omega)
    have h1 : n ≠ 3 := by omega
    have h2 : n ≠ 5 := by omega
    have h3 : n ≠ 6 := by omega
    have h4 : n ≠ 7 := by omega
    simp only [show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
      show 5 ≤ n by omega, show 7 ≤ n by omega, h1, h2, h3, h4, if_true, if_false]
    linarith
