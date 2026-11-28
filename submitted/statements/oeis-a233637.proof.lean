import OMAStatements.S_oeis_a233637
import Mathlib

/-! Transfer matrix: count arrays by their first row. Splitting off the first row (`Fin.cons`)
gives `c (n+1) x = sum over y with BlockOK x y of c n y`; three unfoldings express
`a (n+3)`, `a (n+2)`, `a (n+1)` as linear forms in the nine values `c n y`, and the recurrence is
a linear identity among them. -/

namespace OMA.A233637Proof

open OMA.S_oeis_a233637

abbrev Row := Fin 2 → Fin 3

/-- Arrays with `n+1` rows whose first row is `x`. -/
def c (n : ℕ) (x : Row) : ℕ :=
  Fintype.card {A : Fin (n + 1) → Row // (∀ i : Fin n, BlockOK (A i.castSucc) (A i.succ)) ∧ A 0 = x}

lemma a_eq_sum (n : ℕ) : a n = ∑ x : Row, c n x := by
  unfold a c
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr
    { toFun := fun A => ⟨A.1 0, A.1, A.2, rfl⟩
      invFun := fun p => ⟨p.2.1, p.2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨x, A, h, rfl⟩
        rfl }

lemma c_zero (x : Row) : c 0 x = 1 := by
  unfold c
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨fun _ => x, fun i => i.elim0, rfl⟩, ?_⟩
  rintro ⟨A, h, hx⟩
  apply Subtype.ext
  funext i
  have : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
  subst this
  exact hx

lemma c_succ (n : ℕ) (x : Row) :
    c (n + 1) x = ∑ y : Row, if BlockOK x y then c n y else 0 := by
  unfold c
  rw [← Finset.sum_filter, Finset.sum_subtype (p := BlockOK x) _ (fun y => by simp)]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr
    { toFun := fun A => ⟨⟨A.1 1, by
          obtain ⟨A, h, hx⟩ := A
          subst hx
          exact h 0⟩, Fin.tail A.1, fun i => A.2.1 i.succ, rfl⟩
      invFun := fun p => ⟨Fin.cons x p.2.1, by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
            rw [p.2.2.2]
            exact p.1.2
          · have e : (j.succ).castSucc = j.castSucc.succ := rfl
            rw [e, Fin.cons_succ, Fin.cons_succ]
            exact p.2.2.1 j, rfl⟩
      left_inv := by
        rintro ⟨A, h, rfl⟩
        apply Subtype.ext
        exact Fin.cons_self_tail A
      right_inv := by
        rintro ⟨⟨y, hy⟩, B, hB, hB0⟩
        change B 0 = y at hB0
        subst hB0
        rfl }

lemma sum_row (g : Row → ℕ) : ∑ y : Row, g y = ∑ k : Fin 3, ∑ l : Fin 3, g ![k, l] := by
  rw [← Fintype.sum_prod_type', ← (finTwoArrowEquiv (Fin 3)).symm.sum_comp]
  simp

def p (n : ℕ) (k l : Fin 3) : ℕ := c n ![k, l]

lemma p_succ (n : ℕ) (i j : Fin 3) :
    p (n + 1) i j = ∑ k : Fin 3, ∑ l : Fin 3, if BlockOK ![i, j] ![k, l] then p n k l else 0 := by
  unfold p
  rw [c_succ, sum_row]

lemma p_succ_00 (n : ℕ) : p (n + 1) 0 0 = p n 0 1 + p n 1 0 + p n 1 1 := by
  rw [p_succ]
  simp [Fin.sum_univ_three, BlockOK, edgeSq]
  try ring

lemma p_succ_01 (n : ℕ) : p (n + 1) 0 1 = p n 0 0 + p n 0 1 + p n 1 1 := by
  rw [p_succ]
  simp [Fin.sum_univ_three, BlockOK, edgeSq]
  try ring

lemma p_succ_02 (n : ℕ) : p (n + 1) 0 2 = 0 := by
  rw [p_succ]
  simp [Fin.sum_univ_three, BlockOK, edgeSq]
  try ring

lemma p_succ_10 (n : ℕ) : p (n + 1) 1 0 = p n 0 0 + p n 1 0 + p n 1 1 := by
  rw [p_succ]
  simp [Fin.sum_univ_three, BlockOK, edgeSq]
  try ring

lemma p_succ_11 (n : ℕ) : p (n + 1) 1 1 = p n 0 0 + p n 0 1 + p n 1 0 + p n 1 2 + p n 2 1 + p n 2 2 := by
  rw [p_succ]
  simp [Fin.sum_univ_three, BlockOK, edgeSq]
  try ring

lemma p_succ_12 (n : ℕ) : p (n + 1) 1 2 = p n 1 1 + p n 1 2 + p n 2 2 := by
  rw [p_succ]
  simp [Fin.sum_univ_three, BlockOK, edgeSq]
  try ring

lemma p_succ_20 (n : ℕ) : p (n + 1) 2 0 = 0 := by
  rw [p_succ]
  simp [Fin.sum_univ_three, BlockOK, edgeSq]
  try ring

lemma p_succ_21 (n : ℕ) : p (n + 1) 2 1 = p n 1 1 + p n 2 1 + p n 2 2 := by
  rw [p_succ]
  simp [Fin.sum_univ_three, BlockOK, edgeSq]
  try ring

lemma p_succ_22 (n : ℕ) : p (n + 1) 2 2 = p n 1 1 + p n 1 2 + p n 2 1 := by
  rw [p_succ]
  simp [Fin.sum_univ_three, BlockOK, edgeSq]
  try ring

lemma a_eq_p (n : ℕ) : a n = ∑ k : Fin 3, ∑ l : Fin 3, p n k l := by
  rw [a_eq_sum, sum_row]
  rfl

lemma p_zero (k l : Fin 3) : p 0 k l = 1 := c_zero _

end OMA.A233637Proof

open OMA.A233637Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a233637.main := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [a_eq_p, Fin.sum_univ_three, p_succ_00, p_succ_01, p_succ_02, p_succ_10, p_succ_11, p_succ_12, p_succ_20, p_succ_21, p_succ_22, p_zero]
    norm_num
  · simp only [a_eq_p, Fin.sum_univ_three, p_succ_00, p_succ_01, p_succ_02, p_succ_10, p_succ_11, p_succ_12, p_succ_20, p_succ_21, p_succ_22, p_zero]
    norm_num
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
    simp only [a_eq_p, Fin.sum_univ_three, p_succ_00, p_succ_01, p_succ_02, p_succ_10, p_succ_11, p_succ_12, p_succ_20, p_succ_21, p_succ_22]
    ring
