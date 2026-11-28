import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H2_R1
import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2
import Mathlib

/-!
Split of step R1.H2.R1.H1 of WOWII conjecture 189 (diameter four with a triangle).

The small-order case `n ≤ 2σ + 2` follows from `theorem_C` of reduction R2 (no diameter,
triangle or Hall hypothesis needed). Since `n ≤ (δ + 1)(σ + 1)`, this covers every graph with
`δ ≤ 1`. What is left is `H1core`: the same statement with the two extra hypotheses
`2σ + 3 ≤ n` and `2 ≤ δ`.
-/

namespace OMA.W189SplitC

open SimpleGraph

/-- The residual case of the step: order at least `2σ + 3` and minimum degree at least two. -/
def H1core : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → G.diam = 4 →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    G.minDegree + secondSmallestDegree G + 1 < Fintype.card V →
    Fintype.card V ≤ (G.minDegree + 1) * (G.secondSmallestDegree + 1) →
    (∀ x, distEven G x ≤ 1 + secondSmallestDegree G) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) →
      I.card ≤ (Finset.univ.filter (fun x => ∃ a ∈ I, G.Adj a x)).card) →
    2 * secondSmallestDegree G + 3 ≤ Fintype.card V →
    2 ≤ G.minDegree →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem H1_of_core (h : H1core) :
    OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H2_R1.H1 := by
  intro V _ _ _ G _ hc hd tri hn1 hn2 hb hall
  by_cases hsmall : Fintype.card V ≤ 2 * secondSmallestDegree G + 2
  · exact OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2.theorem_C hc hb hsmall
  · have hbig : 2 * secondSmallestDegree G + 3 ≤ Fintype.card V := by omega
    have hdel : 2 ≤ G.minDegree := by
      by_contra hlt
      have h1 : G.minDegree + 1 ≤ 2 := by omega
      have h2 := Nat.mul_le_mul_right (G.secondSmallestDegree + 1) h1
      omega
    exact h G hc hd tri hn1 hn2 hb hall hbig hdel

end OMA.W189SplitC
