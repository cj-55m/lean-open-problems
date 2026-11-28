import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Partial result for step R1.H1.R1.H2.R1.H1.R1.H2 of WOWII 133 (case of a dominating induced
five-cycle): in a C4-free graph, every vertex outside a dominating induced five-cycle has
local independence number at most three.
-/

namespace OMA.W133SplitA
open SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1

theorem outside_indep_le_three {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (hC : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (f : cycleGraph 5 ↪g G) (hd : G.IsDominating (Set.range f))
    (x : α) (hx : x ∉ Set.range f) : G.indepNeighborsCard x ≤ 3 := by
  classical
  obtain ⟨S, hS, hI, hc⟩ := exists_indepNeighbors G x
  rw [← hc]
  have hxf (j : Fin 5) : x ≠ f j := fun e => hx ⟨j, e.symm⟩
  have hsel : ∀ v : α, ∃ j : Fin 5, v = f j ∨ (v ∉ Set.range f ∧ G.Adj v (f j)) := by
    intro v
    by_cases hv : v ∈ Set.range f
    · obtain ⟨j, hj⟩ := hv
      exact ⟨j, Or.inl hj.symm⟩
    · rcases hd v with h | ⟨w, ⟨j, rfl⟩, hw⟩
      · exact (hv h).elim
      · exact ⟨j, Or.inr ⟨hv, hw⟩⟩
  choose g hg using hsel
  have cyc (a : Fin 5) : G.Adj (f a) (f (a + 1)) ∧ G.Adj (f a) (f (a - 1)) := by
    constructor
    · exact f.map_adj_iff.mpr (by revert a; decide)
    · exact f.map_adj_iff.mpr (by revert a; decide)
  -- injectivity of the key on S
  have hinj : Set.InjOn g (↑S : Set α) := by
    intro s hs t ht hst
    by_contra hne
    have hxs := hS s hs
    have hxt := hS t ht
    have hnst : ¬ G.Adj s t := hI hs ht hne
    rcases hg s with es | ⟨hsr, has⟩
    · rcases hg t with et | ⟨htr, hat⟩
      · exact hne (es.trans (hst ▸ et.symm))
      · rw [← hst, ← es] at hat
        exact hnst hat.symm
    · rcases hg t with et | ⟨htr, hat⟩
      · rw [hst, ← et] at has
        exact hnst has
      · rw [← hst] at hat
        exact hC ⟨x, s, f (g s), t, hxs.ne, hxf _, hxt.ne, has.ne, hne, hat.ne.symm,
          hxs, has, hat.symm, hxt.symm⟩
  -- an anchor whose two cycle neighbours are not keys
  have hF2 (a : Fin 5) (ha : G.Adj x (f a)) (s : α) (hs : s ∈ S) (hsr : s ∉ Set.range f)
      (b : Fin 5) (hb : G.Adj (f a) (f b)) : g s ≠ b := by
    intro e
    rcases hg s with es | ⟨_, has⟩
    · exact hsr ⟨_, es.symm⟩
    · rw [e] at has
      have hsa : f a ≠ s := fun h => hsr ⟨a, h⟩
      exact hC ⟨x, f a, f b, s, ha.ne, hxf _, (hS s hs).ne, hb.ne, hsa, has.ne.symm,
        ha, hb, has.symm, (hS s hs).symm⟩
  have hanchor : ∃ a : Fin 5, ∀ s ∈ S, g s ≠ a + 1 ∧ g s ≠ a - 1 := by
    by_cases hex : ∃ s0 ∈ S, s0 ∈ Set.range f
    · obtain ⟨s0, hs0, ⟨a, rfl⟩⟩ := hex
      refine ⟨a, fun s hs => ?_⟩
      have key (b : Fin 5) (hb : G.Adj (f a) (f b)) : g s ≠ b := by
        by_cases hsr : s ∈ Set.range f
        · intro e
          rcases hg s with es | ⟨hn, _⟩
          · rw [e] at es
            have hne : f a ≠ s := by rw [es]; exact hb.ne
            exact hI hs0 hs hne (es ▸ hb)
          · exact hn hsr
        · exact hF2 a (hS _ hs0) s hs hsr b hb
      exact ⟨key _ (cyc a).1, key _ (cyc a).2⟩
    · push Not at hex
      have hxa : G.Adj x (f (g x)) := by
        rcases hg x with e | ⟨_, h⟩
        · exact (hxf _ e).elim
        · exact h
      exact ⟨g x, fun s hs => ⟨hF2 _ hxa s hs (hex s hs) _ (cyc _).1,
        hF2 _ hxa s hs (hex s hs) _ (cyc _).2⟩⟩
  obtain ⟨a, ha⟩ := hanchor
  rw [← Finset.card_image_of_injOn hinj]
  have hsub : S.image g ⊆ Finset.univ.filter (fun j : Fin 5 => j ≠ a + 1 ∧ j ≠ a - 1) := by
    intro j hj
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj
    simpa using ha s hs
  have hcard : ∀ b : Fin 5,
      (Finset.univ.filter (fun j : Fin 5 => j ≠ b + 1 ∧ j ≠ b - 1)).card ≤ 3 := by decide
  exact (Finset.card_le_card hsub).trans (hcard a)

end OMA.W133SplitA
