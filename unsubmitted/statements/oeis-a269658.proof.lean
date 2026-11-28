import OMAStatements.S_oeis_a269658
import Mathlib

namespace OMA.A269658Proof

open OMA.S_oeis_a269658

abbrev P1 {n : ℕ} (x : Fin 5 → Fin (n + 1)) : Prop := (x 0).val + 1 = (x 1).val ∧ x 2 = x 0 ∧ x 3 = x 1
abbrev P2 {n : ℕ} (x : Fin 5 → Fin (n + 1)) : Prop := (x 0).val + 1 = (x 1).val ∧ x 3 = x 0 ∧ x 4 = x 1
abbrev P3 {n : ℕ} (x : Fin 5 → Fin (n + 1)) : Prop := (x 1).val + 1 = (x 2).val ∧ x 3 = x 1 ∧ x 4 = x 2

theorem pred_iff {n : ℕ} (x : Fin 5 → Fin (n + 1)) :
    (∃ i j : Fin 4, i < j ∧ (x i.castSucc).val + 1 = (x i.succ).val ∧
      x j.castSucc = x i.castSucc ∧ x j.succ = x i.succ) ↔ (P1 x ∨ P2 x ∨ P3 x) := by
  unfold P1 P2 P3
  constructor
  · rintro ⟨i, j, hij, h1, h2, h3⟩
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp at h1 h2 h3
    · exfalso
      have := congrArg Fin.val h2
      omega
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · exfalso
      have := congrArg Fin.val h2
      omega
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    · exfalso
      have := congrArg Fin.val h2
      omega
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨0, 2, by decide, h1, h2, h3⟩
    · exact ⟨0, 3, by decide, h1, h2, h3⟩
    · exact ⟨1, 3, by decide, h1, h2, h3⟩

theorem ind_split {n : ℕ} (x : Fin 5 → Fin (n + 1)) :
    (if (P1 x ∨ P2 x ∨ P3 x) then 1 else 0 : ℕ) =
      (if P1 x then 1 else 0) + (if P2 x then 1 else 0) + (if P3 x then 1 else 0) := by
  have e12 : ¬ (P1 x ∧ P2 x) := by
    rintro ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩
    have := congrArg Fin.val (a3.symm.trans b2)
    omega
  have e13 : ¬ (P1 x ∧ P3 x) := by
    rintro ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩
    have := congrArg Fin.val a2
    omega
  have e23 : ¬ (P2 x ∧ P3 x) := by
    rintro ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩
    have := congrArg Fin.val (a2.symm.trans b2)
    omega
  by_cases h1 : P1 x
  · have h2 : ¬ P2 x := fun h => e12 ⟨h1, h⟩
    have h3 : ¬ P3 x := fun h => e13 ⟨h1, h⟩
    rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, if_neg h3]
  · by_cases h2 : P2 x
    · have h3 : ¬ P3 x := fun h => e23 ⟨h2, h⟩
      rw [if_pos (Or.inr (Or.inl h2)), if_neg h1, if_pos h2, if_neg h3]
    · by_cases h3 : P3 x
      · rw [if_pos (Or.inr (Or.inr h3)), if_neg h1, if_neg h2, if_pos h3]
      · rw [if_neg (by tauto), if_neg h1, if_neg h2, if_neg h3]

def e5 (α : Type) : (Fin 5 → α) ≃ α × α × α × α × α where
  toFun x := (x 0, x 1, x 2, x 3, x 4)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl

theorem e5_symm {α : Type} (p : α × α × α × α × α) :
    (e5 α).symm p = ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2] := rfl

theorem sum_step {n : ℕ} (b : Fin (n + 1)) :
    (∑ c : Fin (n + 1), if b.val + 1 = c.val then 1 else 0) = if b.val < n then 1 else 0 := by
  by_cases h : b.val < n
  · have : ∀ c : Fin (n + 1), (b.val + 1 = c.val) ↔ (⟨b.val + 1, by omega⟩ : Fin (n + 1)) = c := by
      intro c
      rw [Fin.ext_iff]
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true, h]
  · have : ∀ c : Fin (n + 1), ¬ (b.val + 1 = c.val) := by
      intro c
      have := c.isLt
      omega
    simp [this, h]

theorem sum_pairs (n : ℕ) :
    (∑ b : Fin (n + 1), ∑ c : Fin (n + 1), if b.val + 1 = c.val then 1 else 0) = n := by
  simp only [sum_step]
  rw [Fin.sum_univ_castSucc]
  simp

theorem sum_pairsK (n K : ℕ) :
    (∑ b : Fin (n + 1), ∑ c : Fin (n + 1), if b.val + 1 = c.val then K else 0) = n * K := by
  have h : ∀ b c : Fin (n + 1), (if b.val + 1 = c.val then K else 0) =
      (if b.val + 1 = c.val then 1 else 0) * K := by
    intro b c
    split_ifs <;> simp
  simp only [h, ← Finset.sum_mul, sum_pairs]

theorem sum_pairsC (n : ℕ) :
    (∑ b : Fin (n + 1), (Finset.univ.filter fun c : Fin (n + 1) => b.val + 1 = c.val).card) = n := by
  simp only [Finset.card_filter]
  exact sum_pairs n

theorem cnt1 (n : ℕ) : (∑ x : Fin 5 → Fin (n + 1), if P1 x then 1 else 0) = n * (n + 1) := by
  have h : (∑ x : Fin 5 → Fin (n + 1), if P1 x then 1 else 0) =
      ∑ p0 : Fin (n + 1), ∑ p1 : Fin (n + 1), ∑ p2 : Fin (n + 1), ∑ p3 : Fin (n + 1),
        ∑ p4 : Fin (n + 1), if (p0.val + 1 = p1.val ∧ p2 = p0 ∧ p3 = p1) then 1 else 0 := by
    rw [← (e5 (Fin (n + 1))).symm.sum_comp]
    simp only [Fintype.sum_prod_type]
    rfl
  rw [h]
  simp [ite_and, Finset.sum_ite_irrel]
  exact sum_pairsK n (n + 1)

theorem cnt2 (n : ℕ) : (∑ x : Fin 5 → Fin (n + 1), if P2 x then 1 else 0) = n * (n + 1) := by
  have h : (∑ x : Fin 5 → Fin (n + 1), if P2 x then 1 else 0) =
      ∑ p0 : Fin (n + 1), ∑ p1 : Fin (n + 1), ∑ p2 : Fin (n + 1), ∑ p3 : Fin (n + 1),
        ∑ p4 : Fin (n + 1), if (p0.val + 1 = p1.val ∧ p3 = p0 ∧ p4 = p1) then 1 else 0 := by
    rw [← (e5 (Fin (n + 1))).symm.sum_comp]
    simp only [Fintype.sum_prod_type]
    rfl
  rw [h]
  simp [ite_and, Finset.sum_ite_irrel]
  exact sum_pairsK n (n + 1)

theorem cnt3 (n : ℕ) : (∑ x : Fin 5 → Fin (n + 1), if P3 x then 1 else 0) = n * (n + 1) := by
  have h : (∑ x : Fin 5 → Fin (n + 1), if P3 x then 1 else 0) =
      ∑ p0 : Fin (n + 1), ∑ p1 : Fin (n + 1), ∑ p2 : Fin (n + 1), ∑ p3 : Fin (n + 1),
        ∑ p4 : Fin (n + 1), if (p1.val + 1 = p2.val ∧ p3 = p1 ∧ p4 = p2) then 1 else 0 := by
    rw [← (e5 (Fin (n + 1))).symm.sum_comp]
    simp only [Fintype.sum_prod_type]
    rfl
  rw [h]
  simp [ite_and, Finset.sum_ite_irrel]
  rw [sum_pairsC]
  ring

theorem a_add (n : ℕ) : a n + 3 * (n * (n + 1)) = (n + 1) ^ 5 := by
  have h : a n = ((Finset.univ : Finset (Fin 5 → Fin (n + 1))).filter
      fun x => ¬ (P1 x ∨ P2 x ∨ P3 x)).card := by
    unfold a
    simp only [pred_iff]
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 5 → Fin (n + 1)))) (fun x => P1 x ∨ P2 x ∨ P3 x)
  have hb : ((Finset.univ : Finset (Fin 5 → Fin (n + 1))).filter
      fun x => (P1 x ∨ P2 x ∨ P3 x)).card = 3 * (n * (n + 1)) := by
    rw [Finset.card_filter]
    simp only [ind_split, Finset.sum_add_distrib, cnt1, cnt2, cnt3]
    ring
  rw [h, ← hb, add_comm, hc]
  simp

theorem a_int (n : ℕ) : (a n : ℤ) = ((n : ℤ) + 1) ^ 5 - 3 * (n * (n + 1)) := by
  have h := a_add n
  have h' : (a n : ℤ) + 3 * (n * (n + 1)) = ((n : ℤ) + 1) ^ 5 := by exact_mod_cast h
  linarith

theorem coeff_a (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.mk (fun n => (a n : ℤ))) =
      ((k : ℤ) + 1) ^ 5 - 3 * (k * (k + 1)) := by
  simp [a_int]

theorem gf : (1 - PowerSeries.X) ^ 6 * PowerSeries.mk (fun n => (a n : ℤ)) =
      1 + 20 * PowerSeries.X + 84 * PowerSeries.X ^ 2 + 8 * PowerSeries.X ^ 3
        + 7 * PowerSeries.X ^ 4 := by
  have h : (1 - PowerSeries.X : PowerSeries ℤ) ^ 6 =
      1 - PowerSeries.C 6 * PowerSeries.X ^ 1 + PowerSeries.C 15 * PowerSeries.X ^ 2
        - PowerSeries.C 20 * PowerSeries.X ^ 3 + PowerSeries.C 15 * PowerSeries.X ^ 4
        - PowerSeries.C 6 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6 := by
    simp only [map_ofNat]
    ring
  have h2 : (1 + 20 * PowerSeries.X + 84 * PowerSeries.X ^ 2 + 8 * PowerSeries.X ^ 3
        + 7 * PowerSeries.X ^ 4 : PowerSeries ℤ) =
      PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C 20 * PowerSeries.X ^ 1
        + PowerSeries.C 84 * PowerSeries.X ^ 2 + PowerSeries.C 8 * PowerSeries.X ^ 3
        + PowerSeries.C 7 * PowerSeries.X ^ 4 := by
    simp only [map_ofNat, map_one]
    ring
  rw [h, h2]
  ext k
  simp only [sub_mul, add_mul, mul_assoc, one_mul, map_sub, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, coeff_a]
  rcases k with _ | _ | _ | _ | _ | _ | k
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have h0 : ¬ (k + 1 + 1 + 1 + 1 + 1 + 1 = 0) := by omega
    have h1 : ¬ (k + 1 + 1 + 1 + 1 + 1 + 1 = 1) := by omega
    have h2 : ¬ (k + 1 + 1 + 1 + 1 + 1 + 1 = 2) := by omega
    have h3 : ¬ (k + 1 + 1 + 1 + 1 + 1 + 1 = 3) := by omega
    have h4 : ¬ (k + 1 + 1 + 1 + 1 + 1 + 1 = 4) := by omega
    simp only [h0, h1, h2, h3, h4, if_false, show 1 ≤ k + 1 + 1 + 1 + 1 + 1 + 1 by omega,
      show 2 ≤ k + 1 + 1 + 1 + 1 + 1 + 1 by omega, show 3 ≤ k + 1 + 1 + 1 + 1 + 1 + 1 by omega,
      show 4 ≤ k + 1 + 1 + 1 + 1 + 1 + 1 by omega, show 5 ≤ k + 1 + 1 + 1 + 1 + 1 + 1 by omega,
      show 6 ≤ k + 1 + 1 + 1 + 1 + 1 + 1 by omega, if_true]
    push_cast
    ring

theorem recur (n : ℕ) (hn : 6 ≤ n) :
    (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4)
        + 6 * a (n - 5) - a (n - 6) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  simp only [a_int, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega,
    show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
  push_cast
  ring

end OMA.A269658Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a269658.main :=
  ⟨OMA.A269658Proof.gf, OMA.A269658Proof.recur⟩
