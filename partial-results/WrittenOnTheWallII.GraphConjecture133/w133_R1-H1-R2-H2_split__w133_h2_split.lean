import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2
import Mathlib

namespace OMA.W133H2Split

open SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2

/-- Residual of H2: the hypotheses of H2 together with the negated conclusion,
the consequence `3 < l`, and a vertex with at least four independent neighbours,
are contradictory. -/
def H2res : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    (¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    3 ≤ G.radius.toNat →
    G.radius.toNat + 3 ≤ SimpleGraph.path G →
    2 * G.radius.toNat - 1 ≤ SimpleGraph.path G →
    ((G.radius.toNat - 1 : ℕ) : ℝ) < SimpleGraph.l G →
    (3 : ℝ) < SimpleGraph.l G →
    (SimpleGraph.path G : ℝ) < (G.radius.toNat : ℝ) + SimpleGraph.l G →
    (∃ v : α, SimpleGraph.path G < G.radius.toNat + indepNeighborsCard G v ∧
      4 ≤ indepNeighborsCard G v) →
    (SimpleGraph.path G - G.radius.toNat) * Fintype.card α < 2 * Nat.card G.edgeSet →
    False

theorem H2_of_res : H2res → H2 := by
  intro h α _ _ _ G hconn hC4 hr hp hch hl hv he
  by_contra hcon
  have hcon' : (SimpleGraph.path G : ℝ) < (G.radius.toNat : ℝ) + SimpleGraph.l G :=
    lt_of_not_ge hcon
  have hp' : ((G.radius.toNat : ℝ) + 3) ≤ (SimpleGraph.path G : ℝ) := by exact_mod_cast hp
  obtain ⟨v, hv⟩ := hv
  exact h G hconn hC4 hr hp hch hl (by linarith) hcon' ⟨v, hv, by omega⟩ he

/-- H2 holds outright when `l ≤ 3`. -/
theorem H2_of_l_le_three {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hp : G.radius.toNat + 3 ≤ SimpleGraph.path G)
    (hl : SimpleGraph.l G ≤ 3) :
    (G.radius.toNat : ℝ) + SimpleGraph.l G ≤ (SimpleGraph.path G : ℝ) := by
  have hp' : ((G.radius.toNat : ℝ) + 3) ≤ (SimpleGraph.path G : ℝ) := by exact_mod_cast hp
  linarith

end OMA.W133H2Split
