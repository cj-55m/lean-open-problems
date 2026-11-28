import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1
import Mathlib

namespace OMA.W189SplitLevels

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]

omit [Nontrivial V] in
/-- The distance-two sphere has at most `σ` vertices. -/
theorem dist_two_card_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdist : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G) (x : V) :
    (Finset.univ.filter (fun y => G.dist x y = 2)).card ≤ secondSmallestDegree G := by
  classical
  have hsub : insert x (Finset.univ.filter (fun y => G.dist x y = 2)) ⊆
      Finset.univ.filter (fun w => Even (G.dist x w)) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · simp
    · have h2 : G.dist x y = 2 := (Finset.mem_filter.mp hy).2
      simp [h2]
  have hx : x ∉ Finset.univ.filter (fun y => G.dist x y = 2) := by simp
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hx] at hc
  have := hdist x
  unfold distEven at this
  omega

/-- Level decomposition from any vertex in a connected graph of diameter three. -/
theorem card_levels (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hd : G.diam = 3) (x : V) :
    Fintype.card V = 1 + G.degree x + (Finset.univ.filter (fun y => G.dist x y = 2)).card
      + (Finset.univ.filter (fun y => G.dist x y = 3)).card := by
  classical
  have hfin : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hc
  have hle : ∀ y, G.dist x y ≤ 3 := fun y => hd ▸ dist_le_diam hfin
  have h1 : G.neighborFinset x = Finset.univ.filter (fun y => G.dist x y = 1) := by
    ext y
    simp [dist_eq_one_iff_adj]
  have h0 : ({x} : Finset V) = Finset.univ.filter (fun y => G.dist x y = 0) := by
    ext y
    simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl
      simp
    · intro h
      exact ((hc.dist_eq_zero_iff).mp h).symm
  have hu : (Finset.univ : Finset V) =
      (Finset.univ.filter (fun y => G.dist x y = 0)) ∪ (Finset.univ.filter (fun y => G.dist x y = 1))
      ∪ (Finset.univ.filter (fun y => G.dist x y = 2)) ∪ (Finset.univ.filter (fun y => G.dist x y = 3)) := by
    ext y
    have := hle y
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hcard : Fintype.card V = (Finset.univ : Finset V).card := rfl
  have hdis : ∀ (A : Finset V) (k : ℕ), (∀ y ∈ A, G.dist x y < k) →
      Disjoint A (Finset.univ.filter (fun y => G.dist x y = k)) := by
    intro A k hA
    rw [Finset.disjoint_left]
    intro y hy hy'
    have h1 := hA y hy
    have h2 : G.dist x y = k := (Finset.mem_filter.mp hy').2
    omega
  have hU := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint (hdis _ 3 ?_),
    Finset.card_union_of_disjoint (hdis _ 2 ?_),
    Finset.card_union_of_disjoint (hdis _ 1 ?_), ← h0, ← h1, Finset.card_singleton,
    card_neighborFinset_eq_degree] at hU
  · rw [hcard, hU]
  all_goals
    intro y hy
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    omega

/-- Lower bound for the distance-three sphere. -/
theorem card_le_far (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hd : G.diam = 3) (hdist : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G) (x : V) :
    Fintype.card V ≤ 1 + G.degree x + secondSmallestDegree G
      + (Finset.univ.filter (fun y => G.dist x y = 3)).card := by
  have h1 := card_levels G hc hd x
  have h2 := dist_two_card_le G hdist x
  omega

/-- A vertex of eccentricity at most two has degree at least `n - 1 - σ`. -/
theorem degree_ge_of_ecc_le_two (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hd : G.diam = 3) (hdist : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G) (x : V)
    (hx : ∀ y, G.dist x y ≤ 2) :
    Fintype.card V ≤ 1 + G.degree x + secondSmallestDegree G := by
  have h1 := card_le_far G hc hd hdist x
  have h3 : (Finset.univ.filter (fun y => G.dist x y = 3)) = ∅ := by
    ext y
    have := hx y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [h3, Finset.card_empty] at h1
  omega

/-- Every vertex of degree below `n - 1 - σ` (in particular every minimum-degree vertex
under the hypotheses of the step) has at least `n - 1 - σ - deg` vertices at distance three. -/
theorem exists_far_of_small_degree (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hd : G.diam = 3) (hdist : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G) (x : V)
    (hx : G.degree x + secondSmallestDegree G + 1 < Fintype.card V) :
    ∃ z, G.dist x z = 3 := by
  by_contra hne
  simp only [not_exists] at hne
  have hfin : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hc
  have h := degree_ge_of_ecc_le_two G hc hd hdist x (fun y => by
    have h3 : G.dist x y ≤ 3 := hd ▸ dist_le_diam hfin
    have := hne y
    omega)
  omega

/-- Under the hypotheses of the step, a minimum-degree vertex has eccentricity three, all
vertices other than it have degree at least `σ`, and every vertex of eccentricity at most two
has degree strictly larger than the minimum degree. -/
theorem step_structure (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hd : G.diam = 3)
    (hn : G.minDegree + secondSmallestDegree G + 1 < Fintype.card V)
    (hdist : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G) :
    ∃ x z, G.degree x = G.minDegree ∧ G.dist x z = 3 ∧
      (∀ y, y ≠ x → secondSmallestDegree G ≤ G.degree y) ∧
      (∀ y, (∀ w, G.dist y w ≤ 2) → G.minDegree < G.degree y ∧
        Fintype.card V ≤ 1 + G.degree y + secondSmallestDegree G) := by
  obtain ⟨x, hx⟩ := G.exists_minimal_degree_vertex
  obtain ⟨z, hz⟩ := exists_far_of_small_degree G hc hd hdist x (by omega)
  refine ⟨x, z, hx.symm, hz, ?_, ?_⟩
  · intro y hy
    rcases OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1.Graph189Bipartite.degree_pair
      (G := G) x y (Ne.symm hy) with h | h
    · have := G.minDegree_le_degree y
      omega
    · exact h
  · intro y hy
    have h := degree_ge_of_ecc_le_two G hc hd hdist y hy
    constructor <;> omega

end OMA.W189SplitLevels
