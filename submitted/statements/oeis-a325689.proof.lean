import OMAStatements.S_oeis_a325689
import Mathlib

namespace OMA.A325689Proof

open Finset

/-- Pairs `(x, y)` of positive integers with `x + y < n`. -/
def P (n : ℕ) : Finset (ℕ × ℕ) := (Icc 1 n ×ˢ Icc 1 n).filter fun p => p.1 + p.2 < n

/-- The good pairs: `(x, y, n - x - y)` has no part equal to the sum of the other two. -/
def Q (n : ℕ) : Finset (ℕ × ℕ) :=
  (P n).filter fun p => 2 * p.1 ≠ n ∧ 2 * p.2 ≠ n ∧ 2 * (p.1 + p.2) ≠ n

theorem a_eq (n : ℕ) : OMA.S_oeis_a325689.a n = (Q n).card := by
  unfold OMA.S_oeis_a325689.a
  apply Finset.card_nbij' (fun t => (t.1, t.2.1)) (fun p => (p.1, p.2, n - p.1 - p.2))
  · rintro ⟨x, y, z⟩ h
    simp [P, Q] at h ⊢ <;> omega
  · rintro ⟨x, y⟩ h
    simp [P, Q] at h ⊢ <;> omega
  · rintro ⟨x, y, z⟩ h
    simp [P, Q] at h ⊢ <;> omega
  · rintro ⟨x, y⟩ _
    rfl

/-- The pairs with `x + y = n`. -/
def D (n : ℕ) : Finset (ℕ × ℕ) := (Icc 1 n ×ˢ Icc 1 n).filter fun p => p.1 + p.2 = n

theorem card_D (k : ℕ) : (D (k + 2)).card = k + 1 := by
  have : (D (k + 2)).card = (Icc 1 (k + 1)).card := by
    apply Finset.card_nbij' (fun p => p.1) (fun x => (x, k + 2 - x))
    · rintro ⟨x, y⟩ h
      simp [P, Q, D] at h ⊢ <;> omega
    · intro x h
      simp [P, Q, D] at h ⊢ <;> omega
    · rintro ⟨x, y⟩ h
      simp [P, Q, D] at h ⊢ <;> omega
    · intro x _
      rfl
  rw [this, Nat.card_Icc]
  omega

theorem card_P (k : ℕ) : 2 * (P (k + 2)).card = (k + 1) * k := by
  induction k with
  | zero =>
    have : P 2 = ∅ := by
      ext ⟨x, y⟩
      simp only [P, mem_filter, mem_product, mem_Icc, notMem_empty, iff_false]
      omega
    simp [this]
  | succ k ih =>
    have hU : P (k + 1 + 2) = P (k + 2) ∪ D (k + 2) := by
      ext ⟨x, y⟩
      simp only [P, D, mem_filter, mem_product, mem_Icc, mem_union]
      omega
    have hd : Disjoint (P (k + 2)) (D (k + 2)) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [P, D, mem_filter, mem_product, mem_Icc] at h1 h2
      omega
    rw [hU, Finset.card_union_of_disjoint hd, card_D, mul_add, ih]
    ring

theorem Q_odd (n : ℕ) (h : n % 2 = 1) : Q n = P n := by
  ext ⟨x, y⟩
  simp only [Q, P, mem_filter, mem_product, mem_Icc]
  omega

/-- For `n = 2 j + 2`, each of the three bad conditions picks out `j` pairs. -/
theorem card_bad1 (j : ℕ) :
    ((P (2 * j + 2)).filter fun p => 2 * p.1 = 2 * j + 2).card = j := by
  have : ((P (2 * j + 2)).filter fun p => 2 * p.1 = 2 * j + 2).card = (Icc 1 j).card := by
    apply Finset.card_nbij' (fun p => p.2) (fun y => (j + 1, y))
    · rintro ⟨x, y⟩ h
      simp [P, Q, D] at h ⊢ <;> omega
    · intro y h
      simp [P, Q, D] at h ⊢ <;> omega
    · rintro ⟨x, y⟩ h
      simp [P, Q, D] at h ⊢ <;> omega
    · intro y _
      rfl
  rw [this, Nat.card_Icc]
  omega

theorem card_bad2 (j : ℕ) :
    ((P (2 * j + 2)).filter fun p => 2 * p.2 = 2 * j + 2).card = j := by
  have : ((P (2 * j + 2)).filter fun p => 2 * p.2 = 2 * j + 2).card = (Icc 1 j).card := by
    apply Finset.card_nbij' (fun p => p.1) (fun x => (x, j + 1))
    · rintro ⟨x, y⟩ h
      simp [P, Q, D] at h ⊢ <;> omega
    · intro x h
      simp [P, Q, D] at h ⊢ <;> omega
    · rintro ⟨x, y⟩ h
      simp [P, Q, D] at h ⊢ <;> omega
    · intro x _
      rfl
  rw [this, Nat.card_Icc]
  omega

theorem card_bad3 (j : ℕ) :
    ((P (2 * j + 2)).filter fun p => 2 * (p.1 + p.2) = 2 * j + 2).card = j := by
  have : ((P (2 * j + 2)).filter fun p => 2 * (p.1 + p.2) = 2 * j + 2).card =
      (Icc 1 j).card := by
    apply Finset.card_nbij' (fun p => p.1) (fun x => (x, j + 1 - x))
    · rintro ⟨x, y⟩ h
      simp [P, Q, D] at h ⊢ <;> omega
    · intro x h
      simp [P, Q, D] at h ⊢ <;> omega
    · rintro ⟨x, y⟩ h
      simp [P, Q, D] at h ⊢ <;> omega
    · intro x _
      rfl
  rw [this, Nat.card_Icc]
  omega

theorem card_Q_even (j : ℕ) : (Q (2 * j + 2)).card + 3 * j = j * (2 * j + 1) := by
  set n := 2 * j + 2 with hn
  have h1 := Finset.card_filter_add_card_filter_not
    (s := P n) (fun p : ℕ × ℕ => 2 * p.1 = n)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (P n).filter fun p : ℕ × ℕ => ¬ 2 * p.1 = n) (fun p : ℕ × ℕ => 2 * p.2 = n)
  have h3 := Finset.card_filter_add_card_filter_not
    (s := ((P n).filter fun p : ℕ × ℕ => ¬ 2 * p.1 = n).filter
      fun p : ℕ × ℕ => ¬ 2 * p.2 = n) (fun p : ℕ × ℕ => 2 * (p.1 + p.2) = n)
  have e2 : (((P n).filter fun p : ℕ × ℕ => ¬ 2 * p.1 = n).filter
      fun p : ℕ × ℕ => 2 * p.2 = n) = (P n).filter fun p : ℕ × ℕ => 2 * p.2 = n := by
    ext ⟨x, y⟩
    simp only [P, mem_filter, mem_product, mem_Icc]
    omega
  have e3 : ((((P n).filter fun p : ℕ × ℕ => ¬ 2 * p.1 = n).filter
      fun p : ℕ × ℕ => ¬ 2 * p.2 = n).filter fun p : ℕ × ℕ => 2 * (p.1 + p.2) = n) =
      (P n).filter fun p : ℕ × ℕ => 2 * (p.1 + p.2) = n := by
    ext ⟨x, y⟩
    simp only [P, mem_filter, mem_product, mem_Icc]
    omega
  have e4 : ((((P n).filter fun p : ℕ × ℕ => ¬ 2 * p.1 = n).filter
      fun p : ℕ × ℕ => ¬ 2 * p.2 = n).filter fun p : ℕ × ℕ => ¬ 2 * (p.1 + p.2) = n) =
      Q n := by
    ext ⟨x, y⟩
    simp only [Q, P, mem_filter, mem_product, mem_Icc]
    omega
  rw [e2] at h2
  rw [e3, e4] at h3
  have hP := card_P (2 * j)
  have b1 := card_bad1 j
  have b2 := card_bad2 j
  have b3 := card_bad3 j
  rw [← hn] at b1 b2 b3 hP
  rw [b1] at h1
  rw [b2] at h2
  rw [b3] at h3
  have : 2 * j + 2 = n := hn.symm
  have key : 2 * ((Q n).card + 3 * j) = 2 * (j * (2 * j + 1)) := by
    rw [show n = 2 * j + 2 from rfl] at hP
    nlinarith
  omega

end OMA.A325689Proof

open OMA.A325689Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a325689.main := by
  intro n hn
  rw [OMA.A325689Proof.a_eq]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · -- n = 2 m with m ≥ 1, write m = j + 1
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have h := card_Q_even j
    have e : 2 * (j + 1) = 2 * j + 2 := by ring
    rw [e]
    have hq : ((Q (2 * j + 2)).card : ℤ) = 2 * (j : ℤ) * ((j : ℤ) - 1) := by
      have : ((Q (2 * j + 2)).card : ℤ) + 3 * j = j * (2 * j + 1) := by exact_mod_cast h
      linarith
    rw [hq]
    have hp : ((-1 : ℤ)) ^ (2 * j + 2) = 1 := by
      rw [pow_add, pow_mul]; norm_num
    rw [hp]
    push_cast
    rw [eq_comm, Int.ediv_eq_of_eq_mul_left (by norm_num)]
    ring
  · -- n = 2 m + 1
    rw [Q_odd _ (by omega)]
    rcases m with _ | i
    · have : P (2 * 0 + 1) = ∅ := by
        ext ⟨x, y⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.notMem_empty, iff_false]
        omega
      rw [this]
      norm_num
    · have h := card_P (2 * i + 1)
      have e : 2 * (i + 1) + 1 = 2 * i + 1 + 2 := by ring
      rw [e]
      have hq : ((P (2 * i + 1 + 2)).card : ℤ) = ((i : ℤ) + 1) * (2 * (i : ℤ) + 1) := by
        have : 2 * ((P (2 * i + 1 + 2)).card : ℤ) = (2 * i + 1 + 1) * (2 * i + 1) := by
          exact_mod_cast h
        linarith
      rw [hq]
      have hp : ((-1 : ℤ)) ^ (2 * i + 1 + 2) = -1 := by
        rw [show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring, pow_succ, pow_mul]; norm_num
      rw [hp]
      push_cast
      rw [eq_comm, Int.ediv_eq_of_eq_mul_left (by norm_num)]
      ring
