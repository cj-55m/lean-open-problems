import OMAStatements.S_oeis_a265283
import Mathlib

namespace OMA.A265283Proof

open OMA.S_oeis_a265283

theorem r94 : ∀ l c r : Bool, rule94 l c r = if l then !r else (c || r) := by
  decide

/-- The shape of generation `n ≥ 1`. -/
abbrev P (n : ℕ) (i : ℤ) : Prop :=
  -(n : ℤ) ≤ i ∧ i ≤ n ∧ (i ≤ 1 - n ∨ (n : ℤ) - 1 ≤ i ∨ i % 2 = 1)

theorem ca_one (i : ℤ) : ca 1 i = decide (P 1 i) := by
  show rule94 (decide (i - 1 = 0)) (decide (i = 0)) (decide (i + 1 = 0)) = decide (P 1 i)
  rw [r94]
  unfold P
  by_cases h1 : i - 1 = 0 <;> by_cases h2 : i = 0 <;> by_cases h3 : i + 1 = 0 <;>
    simp [h1, h2, h3] <;> omega

theorem key (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    (h : D ↔ (A ∧ ¬ C) ∨ (¬ A ∧ (B ∨ C))) :
    (if decide A then !decide C else (decide B || decide C)) = decide D := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp_all

theorem ca_char (n : ℕ) (hn : 1 ≤ n) (i : ℤ) : ca n i = decide (P n i) := by
  induction n, hn using Nat.le_induction generalizing i with
  | base => exact ca_one i
  | succ n hn ih =>
    show rule94 (ca n (i - 1)) (ca n i) (ca n (i + 1)) = decide (P (n + 1) i)
    rw [ih, ih, ih, r94]
    apply key
    unfold P
    push_cast
    omega

theorem count_parity (c : ℕ) : ∀ m : ℕ,
    ((Finset.range m).filter fun k => (k + c) % 2 = 1).card = (m + c % 2) / 2 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega

theorem a_eq (n : ℕ) (hn : 2 ≤ n) : a n = (2 * n + 1 + n % 2) / 2 + 2 := by
  unfold a
  have hset : ((Finset.range (2 * n + 1)).filter fun k : ℕ => ca n ((k : ℤ) - (n : ℤ)) = true) =
      ((Finset.range (2 * n + 1)).filter fun k : ℕ => (k + n) % 2 = 1) ∪
      ((Finset.range (2 * n + 1)).filter fun k : ℕ =>
        (k ≤ 1 ∨ 2 * n - 1 ≤ k) ∧ ¬ (k + n) % 2 = 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range]
    rw [ca_char n (by omega)]
    simp only [decide_eq_true_eq]
    unfold P
    omega
  rw [hset, Finset.card_union_of_disjoint]
  · rw [count_parity]
    have h2 : ((Finset.range (2 * n + 1)).filter fun k : ℕ =>
        (k ≤ 1 ∨ 2 * n - 1 ≤ k) ∧ ¬ (k + n) % 2 = 1) = {n % 2, 2 * n - n % 2} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton]
      omega
    rw [h2, Finset.card_pair (by omega)]
  · rw [Finset.disjoint_filter]
    intro k _ h
    tauto

end OMA.A265283Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a265283.main := by
  intro n hn
  rw [OMA.A265283Proof.a_eq n hn]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow]
    obtain ⟨m, rfl⟩ := h
    push_cast
    omega
  · rw [h.neg_one_pow]
    obtain ⟨m, rfl⟩ := h
    push_cast
    omega
