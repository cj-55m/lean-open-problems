import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H1_R1
import Mathlib

open SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H1_R1

namespace OMA.Split189H2

/-- Residual A: order exactly `2s+2`, and both neighbours of the degree-2 vertex have degree
exactly `s`. -/
def H2a : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.diam = 3 → G.minDegree = 2 →
    (∀ x, distEven G x ≤ 1 + G.secondSmallestDegree) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) →
      I.card ≤ (Finset.univ.filter (fun x => ∃ a ∈ I, G.Adj a x)).card) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) →
    Fintype.card V = 2 * G.secondSmallestDegree + 2 →
    ∀ v u w : V, u ≠ w → G.neighborFinset v = {u,w} →
      (∃ x, G.dist u x = 3) → (∃ x, G.dist w x = 3) →
      G.degree u = G.secondSmallestDegree → G.degree w = G.secondSmallestDegree →
      ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- Residual B: order at least `2s+3`. -/
def H2b : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.diam = 3 → G.minDegree = 2 →
    (∀ x, distEven G x ≤ 1 + G.secondSmallestDegree) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) →
      I.card ≤ (Finset.univ.filter (fun x => ∃ a ∈ I, G.Adj a x)).card) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) →
    2 * G.secondSmallestDegree + 3 ≤ Fintype.card V →
    Fintype.card V ≤ 3 * (G.secondSmallestDegree + 1) →
    ∀ v u w : V, u ≠ w → G.neighborFinset v = {u,w} →
      (∃ x, G.dist u x = 3) → (∃ x, G.dist w x = 3) →
      ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- In order `2s+2`, a neighbour of the degree-2 vertex either has degree exactly `s`
or the graph is traceable. -/
theorem degree_or_trace {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hm2 : G.minDegree = 2)
    (heven : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (heq : Fintype.card V = 2 * G.secondSmallestDegree + 2)
    (v u w : V) (huw : u ≠ w) (hn : G.neighborFinset v = {u,w}) :
    G.degree u = G.secondSmallestDegree ∨ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have neigh (x : V) : G.Adj v x ↔ x = u ∨ x = w := by
    rw [← G.mem_neighborFinset, hn]
    simp
  have hu := (neigh u).mpr (Or.inl rfl)
  have hw := (neigh w).mpr (Or.inr rfl)
  have hdv : G.degree v = 2 := by
    rw [← card_neighborFinset_eq_degree, hn, Finset.card_pair huw]
  have hv : G.minDegree = G.degree v := by rw [hm2, hdv]
  have hdeg := high_off_minimum hv.symm hu.ne.symm
  have hlim := (near_twins hc hu (fun x => (neigh x).mp) G.secondSmallestDegree
    (by simpa [Nat.add_comm] using heven v) hdeg).2
  have h3 : 3 ≤ Fintype.card V := by
    have hcard : ({v, u, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu.ne, hw.ne]), Finset.card_pair huw]
    rw [← hcard]
    exact Finset.card_le_univ _
  have hspos : 0 < G.secondSmallestDegree := by omega
  by_cases hd0 : G.degree u = G.secondSmallestDegree
  · exact Or.inl hd0
  right
  by_cases hd1 : G.degree u = G.secondSmallestDegree + 1
  · exact trace_of_boundary_neighbor hv hu heq hd1 hspos
  by_cases hauw : G.Adj u w
  · simp only [if_pos hauw] at hlim
    exact trace_of_boundary_triangle hv hu hw hauw heq (by omega)
  · simp only [if_neg hauw] at hlim
    omega

theorem split : H2a → H2b → H2 := by
  intro ha hb V _ _ _ G _ hc hd hm2 heven hhall htri hlo hhi v u w huw hn hfu hfw
  by_cases heq : Fintype.card V = 2 * G.secondSmallestDegree + 2
  · rcases degree_or_trace G hc hm2 heven heq v u w huw hn with hdu | h
    · rcases degree_or_trace G hc hm2 heven heq v w u huw.symm
          (by simpa [Finset.pair_comm] using hn) with hdw | h
      · exact ha G hc hd hm2 heven hhall htri heq v u w huw hn hfu hfw hdu hdw
      · exact h
    · exact h
  · exact hb G hc hd hm2 heven hhall htri (by omega) hhi v u w huw hn hfu hfw

end OMA.Split189H2
