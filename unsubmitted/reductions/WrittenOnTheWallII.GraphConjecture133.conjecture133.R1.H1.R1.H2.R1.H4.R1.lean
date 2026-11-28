import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1
import Mathlib

/-!
Radius two, gap at least four, every center of degree at least the gap.

Call a vertex outer for a center `c` when it is neither `c` nor adjacent to `c`, and heavy
when its local independence value is at least `path - 2`.  Writing `k` for the degree of `c`
and `h` for the number of heavy outer vertices, this file proves the bound whenever some
center satisfies `h * (k - (path - 3)) ≤ path - 2 + (path - 4) * k`.  The two hypotheses are
the remaining case, where every center has many heavy outer vertices, at gap exactly four
and at gap at least five.
-/

namespace OMA.W133H4Split
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1

open private Branches roots children branch exists_branches partition_counts root_count
  parent_count branch_sum l_le_of_sum penalty child_count_roots from
  OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1

variable {α : Type} [Fintype α] [DecidableEq α]

theorem excess_bound (G : SimpleGraph α) [Nonempty α] [DecidableRel G.Adj]
    (hG : G.Connected)
    (hc : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hr : G.radius.toNat ≤ 2)
    {c : α} (hcenter : G.eccent c = G.radius) {d : ℕ}
    (hex : (∑ x ∈ univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x), indepNeighborsCard G x)
        + 2 * (univ.filter (G.Adj c)).card
        + (univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x)).card
      ≤ d * ((univ.filter (G.Adj c)).card
        + (univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x)).card + 1)) :
    G.l ≤ (d : ℝ) := by
  obtain ⟨B, hB⟩ := exists_branches G hG hcenter hr
  subst hB
  obtain ⟨hcount, hsum⟩ := partition_counts B
  have hroot := root_count B
  have hpa : ∑ a ∈ roots B, indepNeighborsCard G a ≤
      (children B).card + (roots B).card := by
    have hl : ∑ a ∈ roots B, indepNeighborsCard G a ≤
        ∑ a ∈ roots B, ((branch B a).card + 1) :=
      sum_le_sum (fun a ha => Nat.le_trans (Nat.le_add_right _ _)
        (parent_count B hc (by simpa [roots] using ha)))
    simpa [sum_add_distrib, branch_sum B] using hl
  have hex' : (∑ x ∈ children B, indepNeighborsCard G x) + 2 * (roots B).card
      + (children B).card ≤ d * ((roots B).card + (children B).card + 1) := hex
  apply l_le_of_sum G
  rw [hsum, ← hcount]
  omega

/-- Outer vertices with `l u ≥ d` are `heavy`; each exceeds `d - 1` by at most `k + 1 - d`
where `k` is the degree of the center.  If the heavy outer vertices are few, `G.l ≤ d`. -/
theorem few_heavy_bound (G : SimpleGraph α) [Nonempty α] [DecidableRel G.Adj]
    (hG : G.Connected)
    (hc : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hr : G.radius.toNat ≤ 2)
    {c : α} (hcenter : G.eccent c = G.radius) {e : ℕ}
    (hfew : (univ.filter (fun x => (x ≠ c ∧ ¬ G.Adj c x) ∧ e + 2 ≤ indepNeighborsCard G x)).card
        * ((univ.filter (G.Adj c)).card - (e + 1))
      ≤ e + 2 + e * (univ.filter (G.Adj c)).card) :
    G.l ≤ ((e + 2 : ℕ) : ℝ) := by
  classical
  apply excess_bound G hG hc hr hcenter
  have hchild : ∀ x ∈ univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x),
      indepNeighborsCard G x ≤ (univ.filter (G.Adj c)).card := by
    intro x hx
    obtain ⟨B, hB⟩ := exists_branches G hG hcenter hr
    subst hB
    exact child_count_roots B hc (mem_filter.mp hx).2
  have hS : ∑ x ∈ univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x), indepNeighborsCard G x ≤
      ∑ x ∈ univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x),
        ((e + 1) + if e + 2 ≤ indepNeighborsCard G x then
          ((univ.filter (G.Adj c)).card - (e + 1)) else 0) := by
    apply sum_le_sum
    intro x hx
    have := hchild x hx
    split_ifs <;> omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul,
    filter_filter] at hS
  generalize (univ.filter (fun x => (x ≠ c ∧ ¬ G.Adj c x) ∧
    e + 2 ≤ indepNeighborsCard G x)).card * ((univ.filter (G.Adj c)).card - (e + 1)) = t
    at hS hfew
  generalize (univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x)).card = ch at hS ⊢
  generalize (univ.filter (G.Adj c)).card = k at hfew ⊢
  generalize (∑ x ∈ univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x), indepNeighborsCard G x) = S
    at hS ⊢
  nlinarith [hS, hfew]

theorem H4_few_heavy {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hc : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hr : G.radius.toNat = 2) (hp : 6 ≤ G.path)
    (hfew : ∃ c, G.eccent c = G.radius ∧
      (univ.filter (fun x => (x ≠ c ∧ ¬ G.Adj c x) ∧ G.path - 2 ≤ G.indepNeighborsCard x)).card
        * ((univ.filter (G.Adj c)).card - (G.path - 3))
      ≤ G.path - 2 + (G.path - 4) * (univ.filter (G.Adj c)).card) :
    (G.radius.toNat : ℝ) + G.l ≤ (G.path : ℝ) := by
  obtain ⟨c, hcenter, hf⟩ := hfew
  obtain ⟨q, hq⟩ : ∃ q, G.path = q + 6 := ⟨G.path - 6, by omega⟩
  rw [hq] at hf ⊢
  have e1 : q + 6 - 3 = q + 2 + 1 := by omega
  have e2 : q + 6 - 4 = q + 2 := by omega
  have e3 : q + 6 - 2 = q + 2 + 2 := by omega
  rw [e1, e2, e3] at hf
  have key := few_heavy_bound G hG hc hr.le hcenter (e := q + 2) hf
  rw [hr]
  push_cast at key ⊢
  linarith

/-- The few-heavy criterion with cardinalities stated without decidability instances. -/
theorem few_heavy_card {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hG : G.Connected)
    (hc : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hr : G.radius.toNat = 2) (hp : 6 ≤ G.path)
    {c : α} (hcenter : G.eccent c = G.radius)
    (hf : Nat.card {x : α // (x ≠ c ∧ ¬ G.Adj c x) ∧ G.path - 2 ≤ G.indepNeighborsCard x}
        * (Nat.card (G.neighborSet c) - (G.path - 3))
      ≤ G.path - 2 + (G.path - 4) * Nat.card (G.neighborSet c)) :
    (G.radius.toNat : ℝ) + G.l ≤ (G.path : ℝ) := by
  classical
  have e1 : Nat.card (G.neighborSet c) = (univ.filter (G.Adj c)).card := by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
      ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  have e2 : Nat.card {x : α // (x ≠ c ∧ ¬ G.Adj c x) ∧ G.path - 2 ≤ G.indepNeighborsCard x}
      = (univ.filter (fun x => (x ≠ c ∧ ¬ G.Adj c x) ∧
          G.path - 2 ≤ G.indepNeighborsCard x)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [e1, e2] at hf
  exact H4_few_heavy G hG hc hr hp ⟨c, hcenter, by convert hf⟩

/-- When the few-heavy inequality fails at a center of degree at least `p - 2`, the heavy
count `h` and the degree `k` satisfy a subtraction-free strict inequality. -/
theorem residual_arith (p k h : ℕ) (hp : 6 ≤ p) (hk : p - 2 ≤ k)
    (hn : ¬ h * (k - (p - 3)) ≤ p - 2 + (p - 4) * k) :
    p - 2 + (p - 4) * k + (p - 3) * h < h * k := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 6 := ⟨p - 6, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + (q + 3) := ⟨k - (q + 3), by omega⟩
  have e1 : q + 6 - 2 = q + 4 := by omega
  have e2 : q + 6 - 4 = q + 2 := by omega
  have e3 : q + 6 - 3 = q + 3 := by omega
  have e4 : j + (q + 3) - (q + 3) = j := by omega
  rw [e1, e2, e3] at hn ⊢
  rw [e4] at hn
  have hn' := not_le.mp hn
  nlinarith [hn']

end OMA.W133H4Split

namespace OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H4_R1

open SimpleGraph

/-- Gap exactly four at radius two: every center has degree at least four and its heavy
outer vertices (local independence at least four) are too many for the counting bound. -/
def H1 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    G.radius.toNat = 2 → G.path = 6 →
    (∀ c, G.eccent c = G.radius → 4 ≤ Nat.card (G.neighborSet c)) →
    (∀ c, G.eccent c = G.radius →
      4 + 2 * Nat.card (G.neighborSet c)
        + 3 * Nat.card {x : α // (x ≠ c ∧ ¬ G.Adj c x) ∧ 4 ≤ G.indepNeighborsCard x}
      < Nat.card {x : α // (x ≠ c ∧ ¬ G.Adj c x) ∧ 4 ≤ G.indepNeighborsCard x}
        * Nat.card (G.neighborSet c)) →
    (∃ v, 4 < G.indepNeighborsCard v) →
    4 * Fintype.card α < 2 * Nat.card G.edgeSet →
    G.l ≤ 4

/-- Gap at least five at radius two: every center has degree at least the gap and its heavy
outer vertices (local independence at least the gap) are too many for the counting bound. -/
def H2 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    G.radius.toNat = 2 → 7 ≤ G.path →
    (∀ c, G.eccent c = G.radius → G.path - 2 ≤ Nat.card (G.neighborSet c)) →
    (∀ c, G.eccent c = G.radius →
      G.path - 2 + (G.path - 4) * Nat.card (G.neighborSet c)
        + (G.path - 3) * Nat.card {x : α // (x ≠ c ∧ ¬ G.Adj c x) ∧ G.path - 2 ≤ G.indepNeighborsCard x}
      < Nat.card {x : α // (x ≠ c ∧ ¬ G.Adj c x) ∧ G.path - 2 ≤ G.indepNeighborsCard x}
        * Nat.card (G.neighborSet c)) →
    (∃ v, G.path < G.radius.toNat + G.indepNeighborsCard v) →
    (G.path - G.radius.toNat) * Fintype.card α < 2 * Nat.card G.edgeSet →
    (G.radius.toNat : ℝ) + G.l ≤ (G.path : ℝ)

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 α _ _ _ G hG hc hr hp hdeg hv hdense
  classical
  by_cases hfew : ∃ c, G.eccent c = G.radius ∧
      Nat.card {x : α // (x ≠ c ∧ ¬ G.Adj c x) ∧ G.path - 2 ≤ G.indepNeighborsCard x}
        * (Nat.card (G.neighborSet c) - (G.path - 3))
      ≤ G.path - 2 + (G.path - 4) * Nat.card (G.neighborSet c)
  · obtain ⟨c, hcR, hf⟩ := hfew
    exact OMA.W133H4Split.few_heavy_card G hG hc hr hp hcR hf
  have hres : ∀ c, G.eccent c = G.radius →
      G.path - 2 + (G.path - 4) * Nat.card (G.neighborSet c)
        + (G.path - 3) * Nat.card {x : α // (x ≠ c ∧ ¬ G.Adj c x) ∧ G.path - 2 ≤ G.indepNeighborsCard x}
      < Nat.card {x : α // (x ≠ c ∧ ¬ G.Adj c x) ∧ G.path - 2 ≤ G.indepNeighborsCard x}
        * Nat.card (G.neighborSet c) := by
    intro c hcR
    exact OMA.W133H4Split.residual_arith _ _ _ hp (hdeg c hcR)
      (fun hf => hfew ⟨c, hcR, hf⟩)
  by_cases hp6 : G.path = 6
  · have hl : G.l ≤ 4 := by
      refine h1 G hG hc hr hp6 ?_ ?_ ?_ ?_
      · intro c hcR
        have h := hdeg c hcR
        rw [hp6] at h
        exact h
      · intro c hcR
        have h := hres c hcR
        rw [hp6] at h
        exact h
      · obtain ⟨v, hv⟩ := hv
        exact ⟨v, by rw [hr, hp6] at hv; omega⟩
      · rw [hr, hp6] at hdense
        exact hdense
    rw [hr, hp6]
    push_cast
    linarith
  · exact h2 G hG hc hr (by omega) hdeg hres hv hdense

end OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H4_R1
