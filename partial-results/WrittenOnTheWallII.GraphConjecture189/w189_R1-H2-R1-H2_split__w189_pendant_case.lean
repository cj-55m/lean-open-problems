import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H2_R1
import Mathlib

/-!
Partial result for step R1.H2.R1.H2 (diameter five, with a triangle).
The hypotheses of the step are contradictory when the minimum degree is one:
if the low end `m` of a distance-five pair is a pendant vertex with neighbour `u`, every vertex
is at even distance from `m` or from `u`, so `n ≤ 2σ + 2`; but the closed neighbourhoods of `u`
and of the far end `w` are disjoint and miss the fourth path vertex, so `n ≥ 2σ + 3`.
-/

namespace OMA.W189Split

open SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H2_R1

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- Core: a distance-five pair whose low end has degree one contradicts the even-distance
bound. -/
theorem pendant_low_false (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (m w : V) (hmw : G.dist m w = 5) (hm1 : G.degree m = 1)
    (hlow : G.degree m < secondSmallestDegree G) : False := by
  classical
  set s := secondSmallestDegree G with hsdef
  have hEv : ∀ x, (Finset.univ.filter (fun z => Even (G.dist x z))).card ≤ s + 1 := by
    intro x
    have h := hb x
    rw [Nat.add_comm] at h
    convert h using 1
    unfold distEven
    congr 1
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist m w
  have hlen : p.length = 5 := by omega
  have geo := fun i j (h : i ≤ j) (hj : j ≤ p.length) => geodesic hc p hp i j h hj
  set u := p.getVert 1 with hu
  set v := p.getVert 3 with hv
  have h0 : p.getVert 0 = m := p.getVert_zero
  have h5 : p.getVert 5 = w := by rw [← hlen]; exact p.getVert_length
  have dmu : G.dist m u = 1 := by
    have := geo 0 1 (by omega) (by omega)
    rwa [h0] at this
  have duw : G.dist u w = 4 := by
    have := geo 1 5 (by omega) (by omega)
    rwa [h5] at this
  have duv : G.dist u v = 2 := geo 1 3 (by omega) (by omega)
  have dvw : G.dist v w = 2 := by
    have := geo 3 5 (by omega) (by omega)
    rwa [h5] at this
  have dmv : G.dist m v = 3 := by
    have := geo 0 3 (by omega) (by omega)
    rwa [h0] at this
  have amu : G.Adj m u := dist_eq_one_iff_adj.mp dmu
  have hnu : u ≠ m := (G.ne_of_adj amu).symm
  have hnw : w ≠ m := by
    rintro rfl
    rw [SimpleGraph.dist_self] at hmw
    omega
  have hdu : s ≤ G.degree u := by
    rcases degree_pair (G := G) u m hnu with h | h
    · exact h
    · omega
  have hdw : s ≤ G.degree w := by
    rcases degree_pair (G := G) w m hnw with h | h
    · exact h
    · omega
  -- the only neighbour of `m` is `u`
  have honly : ∀ q, G.Adj q m → q = u := by
    intro q hq
    have hcard : (G.neighborFinset m).card ≤ 1 := by
      rw [card_neighborFinset_eq_degree]; omega
    exact Finset.card_le_one.mp hcard q ((G.mem_neighborFinset _ _).mpr hq.symm) u
      ((G.mem_neighborFinset _ _).mpr amu)
  have hpar : ∀ y, y ≠ m → G.dist m y = G.dist u y + 1 := by
    intro y hy
    obtain ⟨q, hq, hqd⟩ := exists_pred hc y m (Ne.symm hy)
    rw [honly q hq] at hqd
    rw [SimpleGraph.dist_comm (u := m), SimpleGraph.dist_comm (u := u)]
    exact hqd.symm
  -- upper bound on the order
  have hup : Fintype.card V ≤ 2 * s + 2 := by
    have hcov : (Finset.univ : Finset V) ⊆
        Finset.univ.filter (fun z => Even (G.dist m z)) ∪
          Finset.univ.filter (fun z => Even (G.dist u z)) := by
      intro y _
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hy : y = m
      · left
        rw [hy, SimpleGraph.dist_self]
        exact ⟨0, rfl⟩
      · rcases Nat.even_or_odd (G.dist u y) with h | h
        · exact Or.inr h
        · left
          rw [hpar y hy]
          exact h.add_one
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le (Finset.univ.filter (fun z => Even (G.dist m z)))
      (Finset.univ.filter (fun z => Even (G.dist u z)))
    have h3 := hEv m
    have h4 := hEv u
    rw [Finset.card_univ] at h1
    omega
  -- lower bound on the order
  have hlo : 2 * s + 3 ≤ Fintype.card V := by
    set A := insert u (G.neighborFinset u) with hA
    set B := insert w (G.neighborFinset w) with hB
    have memA : ∀ y, y ∈ A → G.dist u y ≤ 1 := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · simp
      · exact (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp hy)).le
    have memB : ∀ y, y ∈ B → G.dist y w ≤ 1 := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · simp
      · exact (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp hy).symm).le
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro y hyA hyB
      have h1 := memA y hyA
      have h2 := memB y hyB
      have := hc.dist_triangle (u := u) (v := y) (w := w)
      omega
    have hvA : v ∉ A := fun h => by
      have := memA v h
      omega
    have hvB : v ∉ B := fun h => by
      have := memB v h
      omega
    have hvAB : v ∉ A ∪ B := fun h => by
      rcases Finset.mem_union.mp h with h | h
      · exact hvA h
      · exact hvB h
    have cA : A.card = G.degree u + 1 := by
      rw [hA, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self _),
        card_neighborFinset_eq_degree]
    have cB : B.card = G.degree w + 1 := by
      rw [hB, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self _),
        card_neighborFinset_eq_degree]
    have hsub : insert v (A ∪ B) ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hvAB, Finset.card_union_of_disjoint hdisj, cA, cB,
      Finset.card_univ] at this
    omega
  omega

/-- The hypotheses of step R1.H2.R1.H2 are contradictory when the minimum degree is one
(the triangle, order and neighbourhood hypotheses are not needed). -/
theorem minDegree_one_false (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hd : G.diam = 5)
    (h5 : ∀ a b, G.dist a b = 5 →
      G.degree a < G.secondSmallestDegree ∨ G.degree b < G.secondSmallestDegree)
    (hb : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hmin : G.minDegree = 1) : False := by
  classical
  obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
  rw [hd] at hab
  obtain ⟨r, hr⟩ := G.exists_minimal_degree_vertex
  have key : ∀ m w : V, G.dist m w = 5 → G.degree m < G.secondSmallestDegree → False := by
    intro m w hmw hlow
    have hpos := pos_degree hc m
    have hm1 : G.degree m = 1 := by
      by_cases hmr : m = r
      · rw [hmr, ← hr, hmin]
      · rcases degree_pair (G := G) m r hmr with h | h
        · omega
        · rw [← hr, hmin] at h
          omega
    exact pendant_low_false G hc hb m w hmw hm1 hlow
  rcases h5 a b hab with h | h
  · exact key a b hab h
  · exact key b a (by rw [SimpleGraph.dist_comm]; exact hab) h

/-- Step R1.H2.R1.H2 restricted to graphs of minimum degree one. -/
theorem H2_of_minDegree_one :
    ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → G.diam = 5 →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ a b, G.dist a b = 5 →
      G.degree a < G.secondSmallestDegree ∨ G.degree b < G.secondSmallestDegree) →
    G.minDegree + secondSmallestDegree G + 1 < Fintype.card V →
    Fintype.card V ≤ (G.minDegree + 1) * (G.secondSmallestDegree + 1) →
    (∀ x, distEven G x ≤ 1 + secondSmallestDegree G) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) →
      I.card ≤ (Finset.univ.filter (fun x => ∃ a ∈ I, G.Adj a x)).card) →
    G.minDegree = 1 →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro V _ _ _ G _ hc hd _ h5 _ _ hb _ hmin
  exact (minDegree_one_false G hc hd h5 hb hmin).elim

end OMA.W189Split
