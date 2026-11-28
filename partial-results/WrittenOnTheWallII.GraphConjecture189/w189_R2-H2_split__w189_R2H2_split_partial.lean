import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2
import Mathlib

open SimpleGraph

namespace OMA.W189R2H2Split
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma exists_adj_of_walk {W : Type} {H : SimpleGraph W} {a b : W} (p : H.Walk a b) (h : a ≠ b) :
    ∃ t, H.Adj a t := by
  cases p with
  | nil => exact absurd rfl h
  | cons h' _ => exact ⟨_, h'⟩

/-- A. Every edge `xy` has at least `n - 2σ - 2` vertices equidistant from `x` and `y`. -/
lemma edge_equidistant [DecidableRel G.Adj] (hconn : G.Connected)
    (hH : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G) {x y : V} (hxy : G.Adj x y) :
    Fintype.card V ≤ 2 * secondSmallestDegree G + 2 +
      (Finset.univ.filter (fun z => G.dist x z = G.dist y z)).card := by
  classical
  have hsub : (Finset.univ : Finset V) ⊆
      (Finset.univ.filter (fun z => Even (G.dist x z))) ∪
      (Finset.univ.filter (fun z => Even (G.dist y z))) ∪
      (Finset.univ.filter (fun z => G.dist x z = G.dist y z)) := by
    intro z _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := hconn.dist_triangle (u := x) (v := y) (w := z)
    have h2 := hconn.dist_triangle (u := y) (v := x) (w := z)
    have h3 : G.dist x y = 1 := dist_eq_one_iff_adj.mpr hxy
    have h4 : G.dist y x = 1 := dist_eq_one_iff_adj.mpr hxy.symm
    by_cases he : G.dist x z = G.dist y z
    · exact Or.inr he
    · left
      rcases Nat.even_or_odd (G.dist x z) with h | h
      · exact Or.inl h
      · right
        rcases h with ⟨k, hk⟩
        have h5 : G.dist y z = 2 * k ∨ G.dist y z = 2 * (k + 1) := by omega
        rcases h5 with h | h <;> rw [h] <;> exact even_two_mul _
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hx : (Finset.univ.filter (fun z => Even (G.dist x z))).card = distEven G x := by
    simp only [distEven]
  have hy : (Finset.univ.filter (fun z => Even (G.dist y z))).card = distEven G y := by
    simp only [distEven]
  have hx' := hH x
  have hy' := hH y
  rw [Finset.card_univ] at hc
  omega

/-- B. 2-connectivity (as formalized in H2) gives minimum degree at least 2. -/
lemma two_le_degree [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (h2 : ∀ c : V, (G.induce {x | x ≠ c}).Connected) (v : V) : 2 ≤ G.degree v := by
  classical
  obtain ⟨w0, hw0⟩ : ∃ w, v ≠ w := by
    by_contra hcon
    push Not at hcon
    have hs : (Finset.univ : Finset V) ⊆ {v} := by
      intro w _
      simp [hcon w]
    have := Finset.card_le_card hs
    rw [Finset.card_univ, Finset.card_singleton] at this
    omega
  obtain ⟨p⟩ := hconn.preconnected v w0
  obtain ⟨u, hu⟩ := exists_adj_of_walk p hw0
  obtain ⟨w, hwv, hwu⟩ : ∃ w, w ≠ v ∧ w ≠ u := by
    by_contra hcon
    push Not at hcon
    have hs : (Finset.univ : Finset V) ⊆ {v, u} := by
      intro w _
      by_cases h : w = v
      · simp [h]
      · simp [hcon w h]
    have h1 := Finset.card_le_card hs
    have h2 := Finset.card_le_two (a := v) (b := u)
    rw [Finset.card_univ] at h1
    omega
  obtain ⟨q⟩ := (h2 u).preconnected ⟨v, hu.ne⟩ ⟨w, hwu⟩
  have hne : (⟨v, hu.ne⟩ : {x | x ≠ u}) ≠ ⟨w, hwu⟩ := by
    intro h
    exact hwv (congrArg Subtype.val h).symm
  obtain ⟨t, ht⟩ := exists_adj_of_walk q hne
  have htu : (t : V) ≠ u := t.2
  have hvt : G.Adj v t := ht
  have hsub : ({u, (t : V)} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · simpa using hu
    · simpa using hvt
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_pair (Ne.symm htu), SimpleGraph.card_neighborFinset_eq_degree] at h3
  exact h3

/-- C. The second smallest degree is attained. -/
lemma exists_degree_eq_second [DecidableRel G.Adj] [Nontrivial V] :
    ∃ v, G.degree v = secondSmallestDegree G := by
  classical
  have hlen : 1 < (degreeSequence G).length := by
    simpa [degreeSequence] using Fintype.one_lt_card (α := V)
  have hmem : secondSmallestDegree G ∈ degreeSequence G := by
    unfold secondSmallestDegree
    rw [List.getD_eq_getElem _ _ hlen]
    exact List.getElem_mem _
  simp only [degreeSequence, Multiset.mem_sort, Multiset.mem_map] at hmem
  obtain ⟨v, -, hv⟩ := hmem
  exact ⟨v, hv⟩

/-- E. Counting: `n ≤ 1 + deg v + σ + #{w at odd distance ≥ 3 from v}`. -/
lemma far_count [DecidableRel G.Adj] (hconn : G.Connected) (v : V)
    (hv : distEven G v ≤ 1 + secondSmallestDegree G) :
    Fintype.card V ≤ 1 + G.degree v + secondSmallestDegree G +
      (Finset.univ.filter (fun w => 3 ≤ G.dist v w ∧ Odd (G.dist v w))).card := by
  classical
  have h3 := lemma3b hconn v hv
  have hsub : (Finset.univ : Finset V) ⊆
      ({v} ∪ G.neighborFinset v) ∪ Finset.univ.filter (fun w => 2 ≤ G.dist v w) := by
    intro w _
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_neighborFinset]
    by_cases h : 2 ≤ G.dist v w
    · exact Or.inr h
    · left
      have h0 : G.dist v w = 0 ∨ G.dist v w = 1 := by omega
      rcases h0 with h0 | h0
      · exact Or.inl ((hconn.dist_eq_zero_iff).mp h0).symm
      · exact Or.inr (dist_eq_one_iff_adj.mp h0)
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [Finset.card_univ, Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree] at hc
  omega

/-- Structure theorem for the hypotheses of `H2`. -/
theorem H2_structure [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hH : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hn : 2 * secondSmallestDegree G + 3 ≤ Fintype.card V)
    (h2 : ∀ c : V, (G.induce {x | x ≠ c}).Connected) :
    (∀ v, 2 ≤ G.degree v) ∧ 2 ≤ secondSmallestDegree G ∧ 7 ≤ Fintype.card V ∧
    (∀ x y, G.Adj x y → ∃ z, G.dist x z = G.dist y z) ∧
    (∃ v, G.degree v = secondSmallestDegree G ∧
      2 ≤ (Finset.univ.filter (fun w => 3 ≤ G.dist v w ∧ Odd (G.dist v w))).card) ∧
    (∀ v, G.degree v ≤ secondSmallestDegree G + 1 → ∃ w, 3 ≤ G.dist v w ∧ Odd (G.dist v w)) := by
  classical
  have hdeg : ∀ v, 2 ≤ G.degree v := two_le_degree hconn (by omega) h2
  obtain ⟨v, hv⟩ := exists_degree_eq_second (G := G)
  have hs : 2 ≤ secondSmallestDegree G := hv ▸ hdeg v
  refine ⟨hdeg, hs, by omega, ?_, ⟨v, hv, ?_⟩, ?_⟩
  · intro x y hxy
    have h := edge_equidistant hconn hH hxy
    have hpos : 0 < (Finset.univ.filter (fun z => G.dist x z = G.dist y z)).card := by omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    exact ⟨z, (Finset.mem_filter.mp hz).2⟩
  · have h := far_count hconn v (hH v)
    omega
  · intro u hu
    have h := far_count hconn u (hH u)
    have hpos : 0 < (Finset.univ.filter (fun w => 3 ≤ G.dist u w ∧ Odd (G.dist u w))).card := by
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩

end OMA.W189R2H2Split
