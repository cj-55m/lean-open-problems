import OMAStatements.S_oeis_a325690
import Mathlib

namespace OMA.A325690Proof

open Finset

/-- All length-3 partitions `x ≥ y ≥ z ≥ 1` of `n`. -/
def T (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter fun t =>
    t.1 + t.2.1 + t.2.2 = n ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1

/-- Number of partitions of `n` into exactly three parts. -/
def p : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | n + 3 => p n + (n + 2) / 2

/-- Number of excluded partitions `(y + z, y, z)` of `n`. -/
def b (n : ℕ) : ℕ := if n % 2 = 0 then n / 4 else 0

theorem T_small (n : ℕ) (h : n < 3) : T n = ∅ := by
  ext ⟨x, y, z⟩
  simp only [T, mem_filter, mem_product, mem_Icc, notMem_empty, iff_false]
  omega

theorem card_T_succ (n : ℕ) : (T (n + 3)).card = (T n).card + (n + 2) / 2 := by
  have h := Finset.card_filter_add_card_filter_not (s := T (n + 3))
    (fun t : ℕ × ℕ × ℕ => t.2.2 = 1)
  have h1 : ((T (n + 3)).filter fun t : ℕ × ℕ × ℕ => t.2.2 = 1).card = (n + 2) / 2 := by
    have : ((T (n + 3)).filter fun t : ℕ × ℕ × ℕ => t.2.2 = 1).card =
        (Icc 1 ((n + 2) / 2)).card := by
      apply Finset.card_nbij' (fun t => t.2.1) (fun y => (n + 2 - y, y, 1))
      · rintro ⟨x, y, z⟩ h
        simp [T] at h ⊢ <;> omega
      · intro y h
        simp [T] at h ⊢ <;> omega
      · rintro ⟨x, y, z⟩ h
        simp [T] at h ⊢ <;> omega
      · intro y _
        rfl
    rw [this, Nat.card_Icc]
    omega
  have h2 : ((T (n + 3)).filter fun t : ℕ × ℕ × ℕ => ¬ t.2.2 = 1).card = (T n).card := by
    apply Finset.card_nbij' (fun t => (t.1 - 1, t.2.1 - 1, t.2.2 - 1))
      (fun t => (t.1 + 1, t.2.1 + 1, t.2.2 + 1))
    · rintro ⟨x, y, z⟩ h
      simp [T] at h ⊢ <;> omega
    · rintro ⟨x, y, z⟩ h
      simp [T] at h ⊢ <;> omega
    · rintro ⟨x, y, z⟩ h
      simp [T] at h ⊢ <;> omega
    · rintro ⟨x, y, z⟩ h
      simp [T] at h ⊢
  omega

theorem card_T (n : ℕ) : (T n).card = p n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [T_small, p]
    | 1, _ => simp [T_small, p]
    | 2, _ => simp [T_small, p]
    | m + 3, ih => rw [card_T_succ, ih m (by omega), p]

theorem card_B (n : ℕ) :
    ((T n).filter fun t : ℕ × ℕ × ℕ => t.1 = t.2.1 + t.2.2).card = b n := by
  unfold b
  split_ifs with hn
  · have : ((T n).filter fun t : ℕ × ℕ × ℕ => t.1 = t.2.1 + t.2.2).card =
        (Icc 1 (n / 4)).card := by
      apply Finset.card_nbij' (fun t => t.2.2) (fun z => (n / 2, n / 2 - z, z))
      · rintro ⟨x, y, z⟩ h
        simp [T] at h ⊢ <;> omega
      · intro z h
        simp [T] at h ⊢ <;> omega
      · rintro ⟨x, y, z⟩ h
        simp [T] at h ⊢ <;> omega
      · intro z _
        rfl
    rw [this, Nat.card_Icc]
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, y, z⟩ h
    simp [T] at h ⊢
    omega

theorem a_add_b (n : ℕ) : OMA.S_oeis_a325690.a n + b n = p n := by
  have h := Finset.card_filter_add_card_filter_not (s := T n)
    (fun t : ℕ × ℕ × ℕ => t.1 = t.2.1 + t.2.2)
  have e : OMA.S_oeis_a325690.a n =
      ((T n).filter fun t : ℕ × ℕ × ℕ => ¬ t.1 = t.2.1 + t.2.2).card := by
    unfold OMA.S_oeis_a325690.a T
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro t _
    simp only [ne_eq]
    tauto
  rw [card_B, card_T] at h
  omega

theorem a_int (n : ℕ) : (OMA.S_oeis_a325690.a n : ℤ) = (p n : ℤ) - (b n : ℤ) := by
  have := a_add_b n
  omega

theorem p_succ (n : ℕ) : p (n + 3) = p n + (n + 2) / 2 := rfl

theorem b_comb (m : ℕ) :
    (b (m + 9) : ℤ) - b (m + 7) - b (m + 6) - b (m + 5) + b (m + 4) + b (m + 3) +
      b (m + 2) - b m = 0 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · simp only [b, show (2 * k + 9) % 2 = 1 by omega, show (2 * k + 7) % 2 = 1 by omega,
      show (2 * k + 6) % 2 = 0 by omega, show (2 * k + 5) % 2 = 1 by omega,
      show (2 * k + 4) % 2 = 0 by omega, show (2 * k + 3) % 2 = 1 by omega,
      show (2 * k + 2) % 2 = 0 by omega, show (2 * k) % 2 = 0 by omega]
    simp only [one_ne_zero, if_false, if_true]
    push_cast
    omega
  · simp only [b, show (2 * k + 1 + 9) % 2 = 0 by omega, show (2 * k + 1 + 7) % 2 = 0 by omega,
      show (2 * k + 1 + 6) % 2 = 1 by omega, show (2 * k + 1 + 5) % 2 = 0 by omega,
      show (2 * k + 1 + 4) % 2 = 1 by omega, show (2 * k + 1 + 3) % 2 = 0 by omega,
      show (2 * k + 1 + 2) % 2 = 1 by omega, show (2 * k + 1) % 2 = 1 by omega]
    simp only [one_ne_zero, if_false, if_true]
    push_cast
    omega

theorem recur (m : ℕ) :
    (OMA.S_oeis_a325690.a (m + 9) : ℤ) =
      OMA.S_oeis_a325690.a (m + 7) + OMA.S_oeis_a325690.a (m + 6) +
        OMA.S_oeis_a325690.a (m + 5) - OMA.S_oeis_a325690.a (m + 4) -
        OMA.S_oeis_a325690.a (m + 3) - OMA.S_oeis_a325690.a (m + 2) +
        OMA.S_oeis_a325690.a m := by
  simp only [a_int]
  have e9 : p (m + 9) = p (m + 6) + (m + 8) / 2 := p_succ (m + 6)
  have e7 : p (m + 7) = p (m + 4) + (m + 6) / 2 := p_succ (m + 4)
  have e5 : p (m + 5) = p (m + 2) + (m + 4) / 2 := p_succ (m + 2)
  have e3 : p (m + 3) = p m + (m + 2) / 2 := p_succ m
  have hb := b_comb m
  rw [e9, e7, e5, e3]
  push_cast
  omega

end OMA.A325690Proof

open OMA.A325690Proof PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a325690.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    rw [recur m]
    simp only [show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega,
      show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega,
      show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega,
      show m + 9 - 9 = m by omega]
  · have hD : ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) : PowerSeries ℤ) =
        1 - X ^ 2 - X ^ 3 - X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 - X ^ 9 := by ring
    rw [hD]
    ext n
    simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk,
      coeff_X_pow]
    rcases Nat.lt_or_ge n 9 with h | h
    · interval_cases n <;> simp [a_int, p, b]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      have r := recur m
      simp only [show 2 ≤ m + 9 by omega, show 3 ≤ m + 9 by omega, show 4 ≤ m + 9 by omega,
        show 5 ≤ m + 9 by omega, show 6 ≤ m + 9 by omega, show 7 ≤ m + 9 by omega,
        show 9 ≤ m + 9 by omega, if_true,
        show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega,
        show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega,
        show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega,
        show m + 9 - 9 = m by omega]
      simp
      omega
