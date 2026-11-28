import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1
import Mathlib

/-!
Partial result for step H3 (not a proof of H3):
in a C4-free graph in which every vertex has degree at least `k`, there is an
induced path on `k` vertices (greedy extension).  Consequently the hypotheses
of H3 are contradictory whenever the minimum degree exceeds the path number.
-/

namespace OMA.W133H3Split
open SimpleGraph Finset

variable {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)

def SqFree : Prop :=
  ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)

omit [Fintype α] in
lemma common_eq (hC : SqFree G)
    {x p s t : α} (hs : G.Adj x s) (hsp : G.Adj s p) (ht : G.Adj x t)
    (htp : G.Adj t p) (hxp : x ≠ p) : s = t := by
  by_contra hst
  exact hC ⟨x, s, p, t, hs.ne, hxp, ht.ne, hsp.ne, hst,
    htp.ne.symm, hs, hsp, htp.symm, ht.symm⟩

omit [Fintype α] [DecidableEq α] in
lemma cons_induced {t w : α} {rest : List α} (hl : G.isInducedPath (t :: rest))
    (hwt : G.Adj w t) (hw : ∀ x ∈ rest, ¬ G.Adj w x) (hn : w ∉ rest) :
    G.isInducedPath (w :: t :: rest) := by
  refine ⟨?_, ?_⟩
  · have h1 := hl.1
    rw [List.nodup_cons] at h1 ⊢
    refine ⟨?_, List.nodup_cons.mpr h1⟩
    simp only [List.mem_cons, not_or]
    exact ⟨hwt.ne, hn⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    rcases i with _ | i
    · rcases j with _ | _ | j
      · simp
      · simpa using hwt
      · have hj' : j < rest.length := by simpa using hj
        have hm : rest[j] ∈ rest := List.getElem_mem hj'
        have h2 := hw _ hm
        simp [h2]
    · rcases j with _ | j
      · rcases i with _ | i
        · simpa using hwt.symm
        · have hi' : i < rest.length := by simpa using hi
          have hm : rest[i] ∈ rest := List.getElem_mem hi'
          have h2 : ¬ G.Adj rest[i] w := fun h => hw _ hm h.symm
          simp [h2]
      · have h2 := hl.2 ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩
        simpa using h2

omit [Fintype α] [DecidableEq α] in
lemma adj_tip_eq {t p x : α} {rest : List α} (hl : G.isInducedPath (t :: p :: rest))
    (hx : x ∈ p :: rest) (hadj : G.Adj t x) : x = p := by
  rcases List.mem_cons.mp hx with h | h
  · exact h
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    have h2 := hl.2 ⟨0, by simp⟩ ⟨i + 2, by simpa using hi⟩
    simp at h2
    exact absurd hadj h2

lemma exists_extension [DecidableRel G.Adj] (hC : SqFree G) {t : α} {rest : List α}
    (hl : G.isInducedPath (t :: rest))
    (hdeg : rest.length + 2 ≤ (univ.filter (G.Adj t)).card) :
    ∃ w, G.isInducedPath (w :: t :: rest) := by
  have hnd := hl.1
  rw [List.nodup_cons] at hnd
  let A : Finset α := (univ.filter (G.Adj t)) ∩ rest.toFinset
  let B : Finset α := rest.toFinset.biUnion
    (fun x => univ.filter (fun w => G.Adj t w ∧ G.Adj w x))
  have hA : A.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [A, mem_inter, mem_filter, mem_univ, true_and, List.mem_toFinset] at ha hb
    cases rest with
    | nil => simp at ha
    | cons p rest' =>
      rw [adj_tip_eq G hl ha.2 ha.1, adj_tip_eq G hl hb.2 hb.1]
  have hB : B.card ≤ rest.toFinset.card * 1 := by
    apply Finset.card_biUnion_le_card_mul
    intro x hx
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    have hx' : x ∈ rest := List.mem_toFinset.mp hx
    have htx : t ≠ x := fun h => hnd.1 (h ▸ hx')
    exact common_eq G hC ha.1 ha.2 hb.1 hb.2 htx
  have hR : rest.toFinset.card ≤ rest.length := List.toFinset_card_le rest
  have hAB : (A ∪ B).card < (univ.filter (G.Adj t)).card := by
    have := Finset.card_union_le A B
    omega
  obtain ⟨w, hw, hwn⟩ := Finset.exists_mem_notMem_of_card_lt_card hAB
  have hwt : G.Adj t w := by simpa using hw
  have hwA : w ∉ A := fun h => hwn (mem_union_left _ h)
  have hwB : w ∉ B := fun h => hwn (mem_union_right _ h)
  refine ⟨w, cons_induced G hl hwt.symm ?_ ?_⟩
  · intro x hx hadj
    apply hwB
    simp only [B, mem_biUnion, List.mem_toFinset, mem_filter, mem_univ, true_and]
    exact ⟨x, hx, hwt, hadj⟩
  · intro hmem
    apply hwA
    simp only [A, mem_inter, mem_filter, mem_univ, true_and, List.mem_toFinset]
    exact ⟨hwt, hmem⟩

/-- Greedy induced path: C4-free and all degrees at least `k` give `k ≤ path G`. -/
theorem le_path_of_degree [Nonempty α] [DecidableRel G.Adj] (hC : SqFree G) (k : ℕ)
    (hdeg : ∀ v, k ≤ (univ.filter (G.Adj v)).card) : k ≤ SimpleGraph.path G := by
  have key : ∀ s, s + 1 ≤ k → ∃ l : List α, l.length = s + 1 ∧ G.isInducedPath l := by
    intro s
    induction s with
    | zero =>
      intro _
      obtain ⟨v⟩ := ‹Nonempty α›
      refine ⟨[v], rfl, by simp, ?_⟩
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      have hi' : i = 0 := by simpa using hi
      have hj' : j = 0 := by simpa using hj
      subst hi'
      subst hj'
      simp
    | succ s ih =>
      intro hs
      obtain ⟨l, hlen, hl⟩ := ih (by omega)
      cases l with
      | nil => simp at hlen
      | cons t rest =>
        have hr : rest.length = s := by simpa using hlen
        obtain ⟨w, hw⟩ := exists_extension G hC hl (by have := hdeg t; omega)
        exact ⟨w :: t :: rest, by simp [hr], hw⟩
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · omega
  · obtain ⟨l, hlen, hl⟩ := key (k - 1) (by omega)
    have := length_le_path_of_isInducedPath G l hl
    omega

end OMA.W133H3Split

namespace OMA.W133H3Split
open SimpleGraph

/-- H3 restricted to graphs whose minimum degree exceeds the path number
(this case is vacuous by the greedy bound). -/
theorem H3_of_large_min_degree
    {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
    (hc : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hmin : ∀ v, G.path < Nat.card (G.neighborSet v)) :
    (G.radius.toNat : ℝ) + G.l ≤ (G.path : ℝ) := by
  classical
  exfalso
  have h := le_path_of_degree G hc (G.path + 1) (by
    intro v
    have he : Nat.card (G.neighborSet v) = (Finset.univ.filter (G.Adj v)).card := by
      rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
        ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    have := hmin v
    omega)
  omega

end OMA.W133H3Split
