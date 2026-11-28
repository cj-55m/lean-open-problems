import OMAStatements.S_oeis_a188861
import Mathlib

namespace OMA.A188861Proof

open OMA.S_oeis_a188861

abbrev Row := Fin 4 → Fin 2

/-- Row `s` may follow row `r` without creating the pattern. -/
def Compat (r s : Row) : Prop :=
  ∀ c d : Fin 4, (d.val = c.val ∨ d.val = c.val + 1 ∨ c.val = d.val + 1) → ¬ (r c = 0 ∧ s d = 1)

instance (r s : Row) : Decidable (Compat r s) := by unfold Compat; infer_instance

/-- Number of pattern-free arrays with `k + 1` rows whose first row is `s`. -/
def F : ℕ → Row → ℕ
  | 0, _ => 1
  | k + 1, s => ∑ t : Row, if Compat s t then F k t else 0

def ones : Row := fun _ => 1

def g1 (t : Row) : ℕ := ∑ u : Row, if Compat t u then 1 else 0

def g2 (t : Row) : ℕ := if t = ones then 41 else g1 t + (if g1 t = 4 then 1 else 0)

theorem F2 : ∀ t, F 2 t = g2 t := by decide +kernel

theorem F3aux : ∀ s, (∑ t : Row, if Compat s t then g2 t else 0) =
    g2 s + (if s = ones then 27 else 0) := by decide +kernel

theorem F3 (s : Row) : F 3 s = F 2 s + (if s = ones then 27 else 0) := by
  have h : F 3 s = ∑ t : Row, if Compat s t then F 2 t else 0 := rfl
  rw [h, F2 s]
  simp only [F2]
  exact F3aux s

theorem compat_ones : ∀ s, Compat s ones ↔ s = ones := by decide +kernel

theorem sum0 : (∑ s : Row, F 0 s) = 16 := by decide +kernel
theorem sum1 : (∑ s : Row, F 1 s) = 41 := by decide +kernel
theorem sum2 : (∑ s : Row, g2 s) = 68 := by decide +kernel

theorem lin (m : ℕ) : ∀ s, F (m + 2) s = F 2 s + (if s = ones then 27 * m else 0) := by
  induction m with
  | zero => intro s; simp
  | succ m ih =>
    intro s
    have h : F (m + 1 + 2) s = ∑ t : Row, if Compat s t then F (m + 2) t else 0 := rfl
    rw [h]
    simp only [ih]
    have hsplit : ∀ t, (if Compat s t then F 2 t + (if t = ones then 27 * m else 0) else 0) =
        (if Compat s t then F 2 t else 0) +
          (if t = ones then (if Compat s ones then 27 * m else 0) else 0) := by
      intro t
      by_cases ht : t = ones
      · subst ht; split_ifs <;> simp
      · simp [ht]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h3 : (∑ t : Row, if Compat s t then F 2 t else 0) = F 3 s := rfl
    rw [h3, F3 s]
    by_cases hs : s = ones
    · subst hs
      simp only [if_true, (compat_ones ones).2 rfl]
      ring
    · have hc : ¬ Compat s ones := fun h => hs ((compat_ones s).1 h)
      simp [hs, hc]

theorem hasPattern_succ {k : ℕ} (x : Fin (k + 2) → Row) :
    HasPattern x ↔ ¬ Compat (x 0) (x 1) ∨ HasPattern (Fin.tail x) := by
  constructor
  · rintro ⟨i, j, hij, c, d, hcd, h1, h2⟩
    by_cases hi : i.val = 0
    · left
      have hi' : i = 0 := Fin.ext hi
      have hj' : j = 1 := Fin.ext (by rw [hij, hi]; simp)
      subst hi' hj'
      intro h
      exact h c d hcd ⟨h1, h2⟩
    · right
      have hi0 : i ≠ 0 := fun h => hi (by rw [h]; rfl)
      have hj0 : j ≠ 0 := fun h => by rw [h] at hij; simp at hij
      refine ⟨i.pred hi0, j.pred hj0, ?_, c, d, hcd, ?_, ?_⟩
      · rw [Fin.val_pred, Fin.val_pred]; omega
      · simpa [Fin.tail] using h1
      · simpa [Fin.tail] using h2
  · rintro (h | ⟨i, j, hij, c, d, hcd, h1, h2⟩)
    · simp only [Compat, not_forall, not_not] at h
      obtain ⟨c, d, hcd, h1, h2⟩ := h
      exact ⟨0, 1, by simp, c, d, hcd, h1, h2⟩
    · exact ⟨i.succ, j.succ, by simp [hij], c, d, hcd, h1, h2⟩

def S (k : ℕ) (s : Row) : Finset (Fin (k + 1) → Row) :=
  Finset.univ.filter (fun x => ¬ HasPattern x ∧ x 0 = s)

theorem card_S (k : ℕ) : ∀ s, (S k s).card = F k s := by
  induction k with
  | zero =>
    intro s
    have : S 0 s = {fun _ => s} := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        funext i
        rw [Fin.fin_one_eq_zero i]
        exact h
      · rintro rfl
        refine ⟨?_, rfl⟩
        rintro ⟨i, j, hij, -⟩
        have := j.isLt
        omega
    rw [this]
    rfl
  | succ k ih =>
    intro s
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x 1) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    show _ = ∑ t : Row, if Compat s t then F k t else 0
    refine Finset.sum_congr rfl (fun t _ => ?_)
    split_ifs with hst
    · rw [← ih t]
      refine Finset.card_nbij' (fun x => Fin.tail x) (fun y => Fin.cons s y) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hx ⊢
        obtain ⟨⟨hp, h0⟩, h1⟩ := hx
        rw [hasPattern_succ] at hp
        push Not at hp
        exact ⟨hp.2, h1⟩
      · intro y hy
        simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hy ⊢
        obtain ⟨hp, h0⟩ := hy
        have e1 : (Fin.cons s y : Fin (k + 2) → Row) 1 = y 0 := rfl
        refine ⟨⟨?_, rfl⟩, by rw [e1, h0]⟩
        rw [hasPattern_succ, Fin.tail_cons]
        push Not
        refine ⟨?_, hp⟩
        rw [e1, h0]
        exact hst
      · intro x hx
        simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hx
        obtain ⟨⟨-, h0⟩, -⟩ := hx
        show Fin.cons s (Fin.tail x) = x
        rw [← h0]
        exact Fin.cons_self_tail x
      · intro y _
        funext i
        simp
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx h1
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨hp, h0⟩ := hx
      apply hp
      rw [hasPattern_succ]
      left
      rw [h0]
      exact fun h => hst (by simpa [h1] using h)

theorem a_succ (k : ℕ) : a (k + 1) = ∑ s : Row, F k s := by
  unfold a
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x 0) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [← card_S k s, Finset.filter_filter]
  rfl

end OMA.A188861Proof

open OMA.A188861Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a188861.main := by
  refine ⟨by rw [a_succ]; exact sum0, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rcases m with _ | m
  · rw [a_succ]; exact sum1
  · rw [show m + 1 + 2 = (m + 2) + 1 by ring, a_succ]
    rw [Finset.sum_congr rfl (fun s _ => lin m s), Finset.sum_add_distrib]
    simp only [F2, sum2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    omega
