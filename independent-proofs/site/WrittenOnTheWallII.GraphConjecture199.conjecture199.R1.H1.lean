import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
import Mathlib

namespace OMA.C199H1

open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem tree_singleton (v : V) : (G.induce (↑({v} : Finset V) : Set V)).IsTree := by
  have hs : (↑({v} : Finset V) : Set V) = {v} := by simp
  rw [hs]
  let _ : Nonempty ↥({v} : Set V) := ⟨⟨v, by simp⟩⟩
  let _ : Subsingleton ↥({v} : Set V) := ⟨fun a b => Subtype.ext
    ((Set.mem_singleton_iff.mp a.property).trans (Set.mem_singleton_iff.mp b.property).symm)⟩
  exact IsTree.of_subsingleton

/-- An induced path on five vertices `a' - a - v - b - b'`. -/
theorem p5_bound {a' a v b b' : V} (h1 : G.Adj a' a) (h2 : G.Adj a v) (h3 : G.Adj v b)
    (h4 : G.Adj b b') (n1 : ¬ G.Adj a' v) (n2 : ¬ G.Adj a' b) (n3 : ¬ G.Adj a' b')
    (n4 : ¬ G.Adj a b) (n5 : ¬ G.Adj a b') (n6 : ¬ G.Adj v b')
    (d1 : a' ≠ v) (d2 : a' ≠ b) (d3 : a' ≠ b') (d4 : a ≠ b) (d5 : a ≠ b') (d6 : v ≠ b') :
    5 ≤ largestInducedTreeSize G := by
  have t1 := tree_singleton (G := G) v
  have m2 : a ∉ ({v} : Finset V) := by simp [h2.ne]
  have t2 := t1.induce_insert_of_unique_adj m2 (mem_singleton_self v) h2 (by
    intro x hx _
    exact mem_singleton.mp hx)
  have m3 : b ∉ insert a ({v} : Finset V) := by simp [h3.ne.symm, d4.symm]
  have t3 := t2.induce_insert_of_unique_adj m3 (by simp) h3.symm (by
    intro x hx hbx
    rcases mem_insert.mp hx with hx | hx
    · exact (n4 (hx ▸ hbx.symm)).elim
    · exact mem_singleton.mp hx)
  have m4 : a' ∉ insert b (insert a ({v} : Finset V)) := by simp [d2, h1.ne, d1]
  have t4 := t3.induce_insert_of_unique_adj m4 (by simp) h1 (by
    intro x hx hax
    rcases mem_insert.mp hx with hx | hx
    · exact (n2 (hx ▸ hax)).elim
    rcases mem_insert.mp hx with hx | hx
    · exact hx
    · exact (n1 (mem_singleton.mp hx ▸ hax)).elim)
  have m5 : b' ∉ insert a' (insert b (insert a ({v} : Finset V))) := by
    simp [d3.symm, h4.ne.symm, d5.symm, d6.symm]
  have t5 := t4.induce_insert_of_unique_adj m5 (by simp) h4.symm (by
    intro x hx hbx
    rcases mem_insert.mp hx with hx | hx
    · exact (n3 (hx ▸ hbx.symm)).elim
    rcases mem_insert.mp hx with hx | hx
    · exact hx
    rcases mem_insert.mp hx with hx | hx
    · exact (n5 (hx ▸ hbx.symm)).elim
    · exact (n6 (mem_singleton.mp hx ▸ hbx.symm)).elim)
  have h := card_le_largestInducedTreeSize t5
  rw [card_insert_of_notMem m5, card_insert_of_notMem m4, card_insert_of_notMem m3,
    card_insert_of_notMem m2, card_singleton] at h
  exact h

omit [Fintype V] in
theorem pairwise_pair {x y : V} (h : ¬ G.Adj x y) :
    ((↑({x, y} : Finset V)) : Set V).Pairwise (fun a b => ¬ G.Adj a b) := by
  intro a ha b hb hne
  simp only [mem_coe, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact h | exact (fun h' => h h'.symm) | contradiction

omit [Fintype V] in
theorem pairwise_triple {a b c : V} (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c)
    (hnbc : ¬ G.Adj b c) :
    ((↑({a, b, c} : Finset V)) : Set V).Pairwise (fun a b => ¬ G.Adj a b) := by
  intro x hx y hy hne
  simp only [mem_coe, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact hnab | exact hnac | exact hnbc | exact (fun h => hnab h.symm)
          | exact (fun h => hnac h.symm) | exact (fun h => hnbc h.symm) | contradiction

/-- A star whose leaves come from two mutually separated independent sets. -/
theorem star_bound_union (u : V) (S T : Finset V)
    (hS : (S : Set V).Pairwise (fun x y => ¬ G.Adj x y))
    (hT : (T : Set V).Pairwise (fun x y => ¬ G.Adj x y))
    (hST : ∀ x ∈ S, ∀ y ∈ T, x ≠ y ∧ ¬ G.Adj x y)
    (hSu : ∀ x ∈ S, G.Adj u x) (hTu : ∀ x ∈ T, G.Adj u x) :
    S.card + T.card + 1 ≤ largestInducedTreeSize G := by
  have hd : Disjoint S T := disjoint_left.mpr (fun x hx hy => (hST x hx x hy).1 rfl)
  have hp : ((↑(S ∪ T) : Set V)).Pairwise (fun x y => ¬ G.Adj x y) := by
    intro x hx y hy hne
    rcases mem_union.mp (mem_coe.mp hx) with hx | hx <;>
      rcases mem_union.mp (mem_coe.mp hy) with hy | hy
    · exact hS hx hy hne
    · exact (hST x hx y hy).2
    · exact fun h => (hST y hy x hx).2 h.symm
    · exact hT hx hy hne
  have h := star_bound u (S ∪ T) hp (by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact hSu x hx
    · exact hTu x hx)
  rw [card_union_of_disjoint hd] at h
  exact h

omit [DecidableEq V] in
/-- In a connected induced subgraph, a property holding somewhere and failing somewhere
changes along an edge. -/
theorem exists_adj_boundary (X : Set V) (hX : (G.induce X).Connected) (P : V → Prop)
    (x y : V) (hx : x ∈ X) (hy : y ∈ X) (hpx : P x) (hpy : ¬ P y) :
    ∃ a a', a ∈ X ∧ a' ∈ X ∧ P a ∧ ¬ P a' ∧ G.Adj a a' := by
  classical
  let T : Finset X := univ.filter (fun a => P a.val)
  have hT : T.Nonempty := ⟨⟨x, hx⟩, by simp [T, hpx]⟩
  have hTu : T ≠ univ := by
    intro he
    have h : (⟨y, hy⟩ : X) ∈ T := he ▸ mem_univ _
    exact hpy (mem_filter.mp h).2
  obtain ⟨b, hb, a, ha, hba⟩ := hX.exists_adj_finset_compl hT hTu
  exact ⟨a.val, b.val, a.property, b.property, (mem_filter.mp ha).2,
    fun h => hb (mem_filter.mpr ⟨mem_univ _, h⟩), (induce_adj.mp hba).symm⟩

/-- Each vertex of a two-vertex cut has a neighbour in each side. -/
theorem cut_meets (u v : V) (huv : u ≠ v) (A B : Set V)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (houtA : u ∉ A ∧ v ∉ A) (houtB : u ∉ B ∧ v ∉ B)
    (hs : ∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ ¬ G.Adj a b)
    (hcover : ∀ x, x ≠ u → x ≠ v → x ∈ A ∨ x ∈ B)
    (hκ : 2 ≤ vertexConnectivity G) : ∃ a ∈ A, G.Adj u a := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  let S : Finset V := {u,v}
  have hS : S.card ≤ vertexConnectivity G := by
    change ({u,v} : Finset V).card ≤ _
    rw [card_insert_of_notMem (show u ∉ ({v} : Finset V) from by simpa using huv), card_singleton]
    exact hκ
  have hbA : b ∉ A := fun he => (hs b he b hb).1 rfl
  obtain ⟨x, hx, _, hux⟩ := minCut_adj_side S u (by simp [S]) hS A
    ⟨a, ha, by simpa [S] using (show a ≠ u ∧ a ≠ v from
      ⟨fun e => houtA.1 (e ▸ ha), fun e => houtA.2 (e ▸ ha)⟩)⟩
    ⟨b, hbA, by simpa [S] using (show b ≠ u ∧ b ≠ v from
      ⟨fun e => houtB.1 (e ▸ hb), fun e => houtB.2 (e ▸ hb)⟩)⟩ (by
        intro x hx y hy _ hyS
        have hy' : y ≠ u ∧ y ≠ v := by simpa [S] using hyS
        exact (hs x hx y ((hcover y hy'.1 hy'.2).resolve_left hy)).2)
  exact ⟨x, hx, hux⟩

/-- Key structure lemma: if the side `A` of a two-vertex cut `{u, v}` is not a clique, then
the other side `B` is a clique all of whose vertices are adjacent to `u`. -/
theorem side_structure (u v : V) (huv : u ≠ v) (A B : Set V)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (houtA : u ∉ A ∧ v ∉ A) (houtB : u ∉ B ∧ v ∉ B)
    (hcA : (G.induce A).Connected) (hcB : (G.induce B).Connected)
    (hs : ∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ ¬ G.Adj a b)
    (hcover : ∀ x, x ≠ u → x ≠ v → x ∈ A ∨ x ∈ B)
    (hκ : 2 ≤ vertexConnectivity G) (ht : largestInducedTreeSize G ≤ 4)
    (hncl : ¬ G.IsClique A) :
    (∀ b ∈ B, G.Adj u b) ∧ (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) := by
  classical
  have hs' : ∀ b ∈ B, ∀ a ∈ A, b ≠ a ∧ ¬ G.Adj b a :=
    fun b hb a ha => ⟨(hs a ha b hb).1.symm, fun h => (hs a ha b hb).2 h.symm⟩
  obtain ⟨a0, ha0, hua0⟩ := cut_meets u v huv A B hA hB houtA houtB hs hcover hκ
  obtain ⟨b0, hb0, hub0⟩ := cut_meets u v huv B A hB hA houtB houtA hs'
    (fun x hx hy => (hcover x hx hy).symm) hκ
  obtain ⟨a1, ha1, a2, ha2, ha12, hn12⟩ : ∃ a1 ∈ A, ∃ a2 ∈ A, a1 ≠ a2 ∧ ¬ G.Adj a1 a2 := by
    by_contra hcon
    push Not at hcon
    exact hncl (fun x hx y hy hne => hcon x hx y hy hne)
  have hBall : ∀ b ∈ B, G.Adj u b := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy, hny⟩ := hcon
    obtain ⟨b, b', hb, hb', hub, hnub', hbb'⟩ :=
      exists_adj_boundary B hcB (fun z => G.Adj u z) b0 y hb0 hy hub0 hny
    have hAall : ∀ a ∈ A, G.Adj u a := by
      by_contra hcon2
      push Not at hcon2
      obtain ⟨x, hx, hnx⟩ := hcon2
      obtain ⟨a, a', ha, ha', hua, hnua', haa'⟩ :=
        exists_adj_boundary A hcA (fun z => G.Adj u z) a0 x ha0 hx hua0 hnx
      have h := p5_bound (G := G) haa'.symm hua.symm hub hbb'
        (fun h => hnua' h.symm) (hs a' ha' b hb).2 (hs a' ha' b' hb').2
        (hs a ha b hb).2 (hs a ha b' hb').2 hnub'
        (fun e => houtA.1 (e ▸ ha')) (hs a' ha' b hb).1 (hs a' ha' b' hb').1
        (hs a ha b hb).1 (hs a ha b' hb').1 (fun e => houtB.1 (e ▸ hb'))
      omega
    have h := arm_star_bound u b b' {a1, a2} (pairwise_pair hn12)
      (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hAall _ ha1
        · exact hAall _ ha2)
      hub hbb' hnub' (fun e => houtB.1 (e ▸ hb'))
      (by simp [(hs a1 ha1 b hb).1.symm, (hs a2 ha2 b hb).1.symm])
      (by simp [(hs a1 ha1 b' hb').1.symm, (hs a2 ha2 b' hb').1.symm])
      (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (hs' b' hb' _ ha1).2
        · exact (hs' b' hb' _ ha2).2)
      (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (hs' b hb _ ha1).2
        · exact (hs' b hb _ ha2).2)
    rw [card_pair ha12] at h
    omega
  refine ⟨hBall, ?_⟩
  intro b1 hb1 b2 hb2 hne
  by_contra hnadj
  have hBu : ∀ x ∈ ({b1, b2} : Finset V), G.Adj u x := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hBall _ hb1
    · exact hBall _ hb2
  by_cases hAall : ∀ a ∈ A, G.Adj u a
  · have h := star_bound_union u {a1, a2} {b1, b2} (pairwise_pair hn12) (pairwise_pair hnadj)
      (by
        intro x hx y hy
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact hs _ ha1 _ hb1
        · exact hs _ ha1 _ hb2
        · exact hs _ ha2 _ hb1
        · exact hs _ ha2 _ hb2)
      (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hAall _ ha1
        · exact hAall _ ha2)
      hBu
    rw [card_pair ha12, card_pair hne] at h
    omega
  · push Not at hAall
    obtain ⟨x, hx, hnx⟩ := hAall
    obtain ⟨a, a', ha, ha', hua, hnua', haa'⟩ :=
      exists_adj_boundary A hcA (fun z => G.Adj u z) a0 x ha0 hx hua0 hnx
    have h := arm_star_bound u a a' {b1, b2} (pairwise_pair hnadj) hBu
      hua haa' hnua' (fun e => houtA.1 (e ▸ ha'))
      (by simp [(hs a ha b1 hb1).1, (hs a ha b2 hb2).1])
      (by simp [(hs a' ha' b1 hb1).1, (hs a' ha' b2 hb2).1])
      (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (hs a' ha' _ hb1).2
        · exact (hs a' ha' _ hb2).2)
      (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (hs a ha _ hb1).2
        · exact (hs a ha _ hb2).2)
    rw [card_pair hne] at h
    omega

omit [Fintype V] [DecidableEq V] in
theorem chain_of_clique' (A : Set V)
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (L : List V) (hn : L.Nodup) (hmem : ∀ x ∈ L, x ∈ A) : L.IsChain G.Adj := by
  apply List.Pairwise.isChain
  apply List.pairwise_iff_get.mpr
  intro i j hij
  exact hA _ (hmem _ (List.get_mem _ _)) _ (hmem _ (List.get_mem _ _))
    (List.pairwise_iff_get.mp hn i j hij)

/-- If the cut vertex `u` is adjacent to all of `A`, and `B` is a clique joined to both
cut vertices, there is a Hamiltonian path `A, u, B, v`. -/
theorem ham_of_side_dominated (u v : V) (huv : u ≠ v) (A B : Set V)
    (hB : B.Nonempty) (houtA : u ∉ A ∧ v ∉ A) (houtB : u ∉ B ∧ v ∉ B)
    (hcA : (G.induce A).Connected)
    (hs : ∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ ¬ G.Adj a b)
    (hcover : ∀ x, x ≠ u → x ≠ v → x ∈ A ∨ x ∈ B)
    (ht : largestInducedTreeSize G ≤ 4)
    (hAu : ∀ a ∈ A, G.Adj u a) (hBu : ∀ b ∈ B, G.Adj u b) (hBv : ∀ b ∈ B, G.Adj v b)
    (hBc : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) :
    ∃ s t : V, ∃ p : G.Walk s t, p.IsHamiltonian := by
  classical
  obtain ⟨b0, hb0⟩ := hB
  have htri : ∀ a b c : ↥A, a ≠ b → a ≠ c → b ≠ c →
      ¬ (G.induce A).Adj a b → ¬ (G.induce A).Adj a c → ¬ (G.induce A).Adj b c → False := by
    intro a b c hab hac hbc nab nac nbc
    have hab' : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    have hac' : a.val ≠ c.val := fun h => hac (Subtype.ext h)
    have hbc' : b.val ≠ c.val := fun h => hbc (Subtype.ext h)
    have h := star_bound_union u {a.val, b.val, c.val} {b0}
      (pairwise_triple (fun h => nab h) (fun h => nac h) (fun h => nbc h)) (by simp)
      (by
        intro x hx y hy
        have hy' : y = b0 := mem_singleton.mp hy
        rw [hy']
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hs _ a.property _ hb0
        · exact hs _ b.property _ hb0
        · exact hs _ c.property _ hb0)
      (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hAu _ a.property
        · exact hAu _ b.property
        · exact hAu _ c.property)
      (by
        intro x hx
        rw [mem_singleton.mp hx]
        exact hBu _ hb0)
    have hcard : ({a.val, b.val, c.val} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [hab', hac']), card_insert_of_notMem (by simp [hbc']),
        card_singleton]
    rw [hcard, card_singleton] at h
    omega
  obtain ⟨x, y, q, hq⟩ := hamiltonian_of_no_independent_triple hcA htri
  let LA : List V := q.support.map Subtype.val
  have hLAn : LA.Nodup := List.Nodup.map Subtype.val_injective hq.isPath.support_nodup
  have hLAm : ∀ z, z ∈ LA ↔ z ∈ A := by
    intro z
    constructor
    · intro hz
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hz
      exact t.property
    · intro hz
      exact List.mem_map.mpr ⟨⟨z, hz⟩, hq.mem_support _, rfl⟩
  have hLAc : LA.IsChain G.Adj :=
    List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) q.isChain_adj_support
  let M : List V := (univ.filter (· ∈ B)).toList
  have hMn : M.Nodup := nodup_toList _
  have hMm : ∀ z, z ∈ M ↔ z ∈ B := by
    intro z
    simp [M]
  have hMne : M ≠ [] := List.ne_nil_of_mem ((hMm b0).mpr hb0)
  have hMc : M.IsChain G.Adj := chain_of_clique' B hBc M hMn (fun z hz => (hMm z).mp hz)
  have hlast : (M ++ [v]).IsChain G.Adj := by
    apply hMc.append (List.IsChain.singleton v)
    intro x hx y hy
    have hy' : v = y := by simpa using hy
    rw [← hy']
    exact (hBv x ((hMm x).mp (List.mem_of_mem_getLast? hx))).symm
  have hmid : (u :: (M ++ [v])).IsChain G.Adj := by
    apply hlast.cons
    intro z hz
    rw [List.head?_append_of_ne_nil _ hMne] at hz
    exact hBu z ((hMm z).mp (List.mem_of_mem_head? hz))
  let W := LA ++ u :: (M ++ [v])
  have hWc : W.IsChain G.Adj := by
    apply hLAc.append hmid
    intro x hx y hy
    have hy' : u = y := by simpa using hy
    rw [← hy']
    exact (hAu x ((hLAm x).mp (List.mem_of_mem_getLast? hx))).symm
  have huM : u ∉ M := fun h => houtB.1 ((hMm u).mp h)
  have hvM : v ∉ M := fun h => houtB.2 ((hMm v).mp h)
  have hWn : W.Nodup := by
    refine List.nodup_append.mpr ⟨hLAn, ?_, ?_⟩
    · apply List.nodup_cons.mpr
      refine ⟨by simp [huv, huM], List.nodup_append.mpr ⟨hMn, by simp, ?_⟩⟩
      intro x hx y hy
      have hyv : y = v := by simpa using hy
      rw [hyv]
      exact fun he => hvM (he ▸ hx)
    · intro x hx y hy
      have hxA := (hLAm x).mp hx
      rcases List.mem_cons.mp hy with rfl | hy
      · exact fun he => houtA.1 (he ▸ hxA)
      rcases List.mem_append.mp hy with hy | hy
      · exact (hs x hxA y ((hMm y).mp hy)).1
      · have he : y = v := by simpa using hy
        exact fun h => houtA.2 ((h.trans he) ▸ hxA)
  have hWm (x : V) : x ∈ W := by
    by_cases hu : x = u
    · simp [W, hu]
    by_cases hv : x = v
    · simp [W, hv]
    rcases hcover x hu hv with h | h
    · exact List.mem_append_left _ ((hLAm x).mpr h)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_left _ ((hMm x).mpr h)))
  have hWe : W ≠ [] := List.ne_nil_of_mem (hWm u)
  let p := Walk.ofSupport W hWe hWc
  have hp : p.support = W := Walk.support_ofSupport hWe hWc
  have hpath : p.IsPath := by
    apply Walk.IsPath.mk'
    rwa [hp]
  exact ⟨_, _, p, hpath.isHamiltonian_of_mem (fun x => by rw [hp]; exact hWm x)⟩

/-- Local structure of the non-neighbours of a cut vertex `u` inside a side `A`, given a
neighbour `b` of `u` with no neighbour in the vertices involved. -/
theorem nonnbr_structure (ht : largestInducedTreeSize G ≤ 4) (u b : V) (hub : G.Adj u b) :
    (∀ a k k' : V, G.Adj u a → ¬ G.Adj u k → ¬ G.Adj u k' → G.Adj a k → G.Adj k k' →
      ¬ G.Adj b a → ¬ G.Adj b k → ¬ G.Adj b k' → b ≠ a → b ≠ k → b ≠ k' → a ≠ k' → u ≠ k → u ≠ k' →
      G.Adj a k') ∧
    (∀ a k k' : V, G.Adj u a → ¬ G.Adj u k → ¬ G.Adj u k' → G.Adj a k → G.Adj a k' →
      ¬ G.Adj b a → ¬ G.Adj b k → ¬ G.Adj b k' → b ≠ a → b ≠ k → b ≠ k' → k ≠ k' → u ≠ k → u ≠ k' →
      G.Adj k k') ∧
    (∀ a1 a2 k : V, G.Adj u a1 → G.Adj u a2 → ¬ G.Adj u k → ¬ G.Adj a1 a2 → G.Adj a1 k →
      ¬ G.Adj b a1 → ¬ G.Adj b a2 → ¬ G.Adj b k → b ≠ a1 → b ≠ a2 → b ≠ k → a1 ≠ a2 →
      k ≠ a2 → u ≠ k → G.Adj a2 k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a k k' hua hnk hnk' hak hkk' nba nbk nbk' dba dbk dbk' dak' duk duk'
    by_contra hn
    have h := p5_bound (G := G) hub.symm hua hak hkk' nba nbk nbk' hnk hnk' hn
      dba dbk dbk' duk duk' dak'
    omega
  · intro a k k' hua hnk hnk' hak hak' nba nbk nbk' dba dbk dbk' dkk' duk duk'
    by_contra hn
    have h := arm_star_bound a u b {k, k'} (pairwise_pair hn)
      (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hak
        · exact hak')
      hua.symm hub (fun h => nba h.symm) dba
      (by simp [duk, duk']) (by simp [dbk, dbk'])
      (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact nbk
        · exact nbk')
      (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hnk
        · exact hnk')
    rw [card_pair dkk'] at h
    omega
  · intro a1 a2 k hu1 hu2 hnk hn12 h1k nb1 nb2 nbk db1 db2 dbk d12 dk2 duk
    by_contra hn
    have h := arm_star_bound u a1 k {a2, b} (pairwise_pair (fun h => nb2 h.symm))
      (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hu2
        · exact hub)
      hu1 h1k hnk duk.symm
      (by simp [d12, db1.symm]) (by simp [dk2, dbk.symm])
      (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact fun h => hn h.symm
        · exact fun h => nbk h.symm)
      (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hn12
        · exact fun h => nb1 h.symm)
    rw [card_pair db2.symm] at h
    omega

/-- Path assembly: a Hamiltonian path of the side `A` (given as a vertex list) whose last
vertex is adjacent to the cut vertex `u` extends to the Hamiltonian path `A, u, B, v` when
`B` is a clique joined to both cut vertices. -/
theorem ham_of_side_path (u v : V) (huv : u ≠ v) (A B : Set V)
    (hB : B.Nonempty) (houtA : u ∉ A ∧ v ∉ A) (houtB : u ∉ B ∧ v ∉ B)
    (hs : ∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ ¬ G.Adj a b)
    (hcover : ∀ x, x ≠ u → x ≠ v → x ∈ A ∨ x ∈ B)
    (hBu : ∀ b ∈ B, G.Adj u b) (hBv : ∀ b ∈ B, G.Adj v b)
    (hBc : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y)
    (LA : List V) (hLAn : LA.Nodup) (hLAm : ∀ z, z ∈ LA ↔ z ∈ A) (hLAc : LA.IsChain G.Adj)
    (hend : ∀ x ∈ LA.getLast?, G.Adj u x) :
    ∃ s t : V, ∃ p : G.Walk s t, p.IsHamiltonian := by
  classical
  obtain ⟨b0, hb0⟩ := hB
  let M : List V := (univ.filter (· ∈ B)).toList
  have hMn : M.Nodup := nodup_toList _
  have hMm : ∀ z, z ∈ M ↔ z ∈ B := by
    intro z
    simp [M]
  have hMne : M ≠ [] := List.ne_nil_of_mem ((hMm b0).mpr hb0)
  have hMc : M.IsChain G.Adj := chain_of_clique' B hBc M hMn (fun z hz => (hMm z).mp hz)
  have hlast : (M ++ [v]).IsChain G.Adj := by
    apply hMc.append (List.IsChain.singleton v)
    intro x hx y hy
    have hy' : v = y := by simpa using hy
    rw [← hy']
    exact (hBv x ((hMm x).mp (List.mem_of_mem_getLast? hx))).symm
  have hmid : (u :: (M ++ [v])).IsChain G.Adj := by
    apply hlast.cons
    intro z hz
    rw [List.head?_append_of_ne_nil _ hMne] at hz
    exact hBu z ((hMm z).mp (List.mem_of_mem_head? hz))
  let W := LA ++ u :: (M ++ [v])
  have hWc : W.IsChain G.Adj := by
    apply hLAc.append hmid
    intro x hx y hy
    have hy' : u = y := by simpa using hy
    rw [← hy']
    exact (hend x hx).symm
  have huM : u ∉ M := fun h => houtB.1 ((hMm u).mp h)
  have hvM : v ∉ M := fun h => houtB.2 ((hMm v).mp h)
  have hWn : W.Nodup := by
    refine List.nodup_append.mpr ⟨hLAn, ?_, ?_⟩
    · apply List.nodup_cons.mpr
      refine ⟨by simp [huv, huM], List.nodup_append.mpr ⟨hMn, by simp, ?_⟩⟩
      intro x hx y hy
      have hyv : y = v := by simpa using hy
      rw [hyv]
      exact fun he => hvM (he ▸ hx)
    · intro x hx y hy
      have hxA := (hLAm x).mp hx
      rcases List.mem_cons.mp hy with rfl | hy
      · exact fun he => houtA.1 (he ▸ hxA)
      rcases List.mem_append.mp hy with hy | hy
      · exact (hs x hxA y ((hMm y).mp hy)).1
      · have he : y = v := by simpa using hy
        exact fun h => houtA.2 ((h.trans he) ▸ hxA)
  have hWm (x : V) : x ∈ W := by
    by_cases hu : x = u
    · simp [W, hu]
    by_cases hv : x = v
    · simp [W, hv]
    rcases hcover x hu hv with h | h
    · exact List.mem_append_left _ ((hLAm x).mpr h)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_left _ ((hMm x).mpr h)))
  have hWe : W ≠ [] := List.ne_nil_of_mem (hWm u)
  let p := Walk.ofSupport W hWe hWc
  have hp : p.support = W := Walk.support_ofSupport hWe hWc
  have hpath : p.IsPath := by
    apply Walk.IsPath.mk'
    rwa [hp]
  exact ⟨_, _, p, hpath.isHamiltonian_of_mem (fun x => by rw [hp]; exact hWm x)⟩

/-- The precise residual of step `H1`:the clique side `B` is completely joined to both cut
vertices, and each cut vertex has a non-neighbour in the other side `A`. -/
def Residual : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    vertexConnectivity G = 2 → largestInducedTreeSize G ≤ 4 →
    ∀ (v w : V) (A B : Set V), v ≠ w →
    A.Nonempty → B.Nonempty → v ∉ A → w ∉ A → v ∉ B → w ∉ B →
    (G.induce A).Connected → (G.induce B).Connected →
    (∀ x, x ≠ v → x ≠ w → x ∈ A ∨ x ∈ B) →
    (∀ x ∈ A, ∀ y ∈ B, x ≠ y ∧ ¬ G.Adj x y) →
    G.IsClique B → (∀ b ∈ B, G.Adj v b) → (∀ b ∈ B, G.Adj w b) →
    (∃ a ∈ A, ¬ G.Adj v a) → (∃ a ∈ A, ¬ G.Adj w a) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem H1_core (hR : Residual) (hk : vertexConnectivity G = 2)
    (ht : largestInducedTreeSize G ≤ 4)
    (v w : V) (A B : Set V) (hvw : v ≠ w) (hA : A.Nonempty) (hB : B.Nonempty)
    (hvA : v ∉ A) (hwA : w ∉ A) (hvB : v ∉ B) (hwB : w ∉ B)
    (hcA : (G.induce A).Connected) (hcB : (G.induce B).Connected)
    (hcover : ∀ x, x ≠ v → x ≠ w → x ∈ A ∨ x ∈ B)
    (hs : ∀ x ∈ A, ∀ y ∈ B, x ≠ y ∧ ¬ G.Adj x y)
    (hncl : ¬ G.IsClique A) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hcover' : ∀ x, x ≠ w → x ≠ v → x ∈ A ∨ x ∈ B := fun x hx hy => hcover x hy hx
  obtain ⟨hBv, hBc⟩ := side_structure v w hvw A B hA hB ⟨hvA, hwA⟩ ⟨hvB, hwB⟩ hcA hcB hs
    hcover hk.ge ht hncl
  obtain ⟨hBw, _⟩ := side_structure w v hvw.symm A B hA hB ⟨hwA, hvA⟩ ⟨hwB, hvB⟩ hcA hcB hs
    hcover' hk.ge ht hncl
  by_cases hAv : ∀ a ∈ A, G.Adj v a
  · exact ham_of_side_dominated v w hvw A B hB ⟨hvA, hwA⟩ ⟨hvB, hwB⟩ hcA hs hcover ht
      hAv hBv hBw hBc
  by_cases hAw : ∀ a ∈ A, G.Adj w a
  · exact ham_of_side_dominated w v hvw.symm A B hB ⟨hwA, hvA⟩ ⟨hwB, hvB⟩ hcA hs hcover' ht
      hAw hBw hBv hBc
  push Not at hAv hAw
  exact hR G hk ht v w A B hvw hA hB hvA hwA hvB hwB hcA hcB hcover hs
    (fun x hx y hy hne => hBc x hx y hy hne) hBv hBw hAv hAw

/-- Checked reduction of `H1` to `Residual`. -/
theorem H1_of_residual (hR : Residual) : H1 := by
  intro V _ _ G hk ht v w A B hvw hA hB hvA hwA hvB hwB hcA hcB hcover hs hncl
  rcases hncl with hncl | hncl
  · exact H1_core hR hk ht v w A B hvw hA hB hvA hwA hvB hwB hcA hcB hcover hs hncl
  · exact H1_core hR hk ht v w B A hvw hB hA hvB hwB hvA hwA hcB hcA
      (fun x hx hy => (hcover x hx hy).symm)
      (fun b hb a ha => ⟨(hs a ha b hb).1.symm, fun h => (hs a ha b hb).2 h.symm⟩) hncl


/-! ### Path covers -/

omit [Fintype V] [DecidableEq V] in
theorem chain_rev {l : List V} (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact h.imp (fun _ _ hab => hab.symm)

omit [Fintype V] [DecidableEq V] in
theorem head_cons_eq {a p : V} {t : List V} (h : a ∈ (p :: t).head?) : a = p := by
  simp at h
  first | exact h | exact h.symm

omit [Fintype V] [DecidableEq V] in
theorem last_rev_eq {a p : V} {t : List V} (h : a ∈ ((p :: t).reverse).getLast?) : a = p := by
  rw [List.getLast?_reverse] at h
  exact head_cons_eq h

omit [Fintype V] [DecidableEq V] in
theorem head_app {P : V → Prop} (l1 l2 : List V) (h1 : ∀ x ∈ l1.head?, P x)
    (h2 : ∀ x ∈ l2.head?, P x) : ∀ x ∈ (l1 ++ l2).head?, P x := by
  cases l1 with
  | nil => exact h2
  | cons a t => exact h1

omit [Fintype V] [DecidableEq V] in
theorem last_app {P : V → Prop} (l1 l2 : List V) (h1 : ∀ x ∈ l1.getLast?, P x)
    (h2 : ∀ x ∈ l2.getLast?, P x) : ∀ x ∈ (l1 ++ l2).getLast?, P x := by
  cases l2 with
  | nil => rw [List.append_nil]; exact h1
  | cons a t => rw [List.getLast?_append_of_ne_nil l1 (List.cons_ne_nil a t)]; exact h2

omit [Fintype V] [DecidableEq V] in
theorem chain_of_pairwise (L : List V) (hn : L.Nodup)
    (h : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → G.Adj x y) : L.IsChain G.Adj := by
  apply List.Pairwise.isChain
  apply List.pairwise_iff_get.mpr
  intro i j hij
  exact h _ (List.get_mem _ _) _ (List.get_mem _ _) (List.pairwise_iff_get.mp hn i j hij)

omit [Fintype V] in
/-- A vertex set without an independent triple is covered by two disjoint paths. -/
theorem cover_two (N : Finset V)
    (h1 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, a ≠ b → a ≠ c → b ≠ c →
      ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False) :
    ∃ L1 L2 : List V, L1.IsChain G.Adj ∧ L2.IsChain G.Adj ∧ (L1 ++ L2).Nodup ∧
      ∀ x, x ∈ L1 ++ L2 ↔ x ∈ N := by
  induction N using Finset.induction_on with
  | empty => exact ⟨[], [], List.isChain_nil, List.isChain_nil, by simp, by simp⟩
  | @insert x N hx ih =>
    obtain ⟨L1, L2, c1, c2, nd, hm⟩ := ih (fun a ha b hb c hc =>
      h1 a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) c (mem_insert_of_mem hc))
    have hx1 : x ∉ L1 ++ L2 := fun h => hx ((hm x).mp h)
    have hmi : ∀ y, y ∈ insert x N ↔ y = x ∨ y ∈ L1 ++ L2 := fun y => by
      rw [mem_insert, hm y]
    rcases L1 with _ | ⟨p, t⟩
    · refine ⟨[x], L2, List.IsChain.singleton x, c2, List.nodup_cons.mpr ⟨hx1, nd⟩, fun y => ?_⟩
      rw [hmi y]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil]
      tauto
    rcases L2 with _ | ⟨q, s⟩
    · refine ⟨p :: t, [x], c1, List.IsChain.singleton x, ?_, fun y => ?_⟩
      · rw [List.append_nil] at nd hx1
        exact List.nodup_append.mpr ⟨nd, List.nodup_singleton x, fun a ha b hb he =>
          hx1 ((List.mem_singleton.mp hb) ▸ he ▸ ha)⟩
      · rw [hmi y]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil]
        tauto
    have hxp : x ≠ p := fun e => hx1 (by simp [e])
    have hxq : x ≠ q := fun e => hx1 (by simp [e])
    have ndd := List.nodup_append.mp nd
    have hpq : p ≠ q := ndd.2.2 p (by simp) q (by simp)
    have hpN : p ∈ N := (hm p).mp (by simp)
    have hqN : q ∈ N := (hm q).mp (by simp)
    by_cases hxp' : G.Adj x p
    · refine ⟨x :: p :: t, q :: s, c1.cons (fun y hy => ?_), c2,
        (List.nodup_cons (a := x) (l := p :: t ++ q :: s)).mpr ⟨hx1, nd⟩, fun y => ?_⟩
      · rw [head_cons_eq hy]; exact hxp'
      · rw [hmi y]
        simp only [List.mem_append, List.mem_cons]
        tauto
    by_cases hxq' : G.Adj x q
    · refine ⟨p :: t, x :: q :: s, c1, c2.cons (fun y hy => ?_),
        (List.nodup_middle (a := x) (l₁ := p :: t) (l₂ := q :: s)).mpr
          ((List.nodup_cons (a := x) (l := p :: t ++ q :: s)).mpr ⟨hx1, nd⟩), fun y => ?_⟩
      · rw [head_cons_eq hy]; exact hxq'
      · rw [hmi y]
        simp only [List.mem_append, List.mem_cons]
        tauto
    have hpq' : G.Adj p q := by
      by_contra hn
      exact h1 x (mem_insert_self x N) p (mem_insert_of_mem hpN) q (mem_insert_of_mem hqN)
        hxp hxq hpq hxp' hxq' hn
    refine ⟨(p :: t).reverse ++ q :: s, [x],
      (chain_rev c1).append c2 (fun a ha b hb => ?_), List.IsChain.singleton x, ?_, fun y => ?_⟩
    · rw [last_rev_eq ha, head_cons_eq hb]; exact hpq'
    · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_reverse.mpr ndd.1, ndd.2.1,
        fun a ha b hb => ndd.2.2 a (List.mem_reverse.mp ha) b hb⟩, List.nodup_singleton x,
        fun a ha b hb he => ?_⟩
      apply hx1
      rw [← List.mem_singleton.mp hb, ← he]
      rcases List.mem_append.mp ha with h | h
      · exact List.mem_append_left _ (List.mem_reverse.mp h)
      · exact List.mem_append_right _ h
    · rw [hmi y]
      simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil]
      tauto

omit [Fintype V] in
theorem cover_two' (N : Finset V)
    (h1 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, a ≠ b → a ≠ c → b ≠ c →
      ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False) (hc : 2 ≤ N.card) :
    ∃ L1 L2 : List V, L1.IsChain G.Adj ∧ L2.IsChain G.Adj ∧ (L1 ++ L2).Nodup ∧
      (∀ x, x ∈ L1 ++ L2 ↔ x ∈ N) ∧ L1 ≠ [] ∧ L2 ≠ [] := by
  obtain ⟨L1, L2, c1, c2, nd, hm⟩ := cover_two (G := G) N h1
  have hlen : N.card = (L1 ++ L2).length := by
    rw [← List.toFinset_card_of_nodup nd]
    congr 1
    ext x
    rw [List.mem_toFinset]
    exact (hm x).symm
  rcases L1 with _ | ⟨p, t⟩
  · rcases L2 with _ | ⟨q, s⟩
    · simp only [List.length_append, List.length_nil] at hlen
      omega
    · rcases s with _ | ⟨r, s⟩
      · simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      · exact ⟨[q], r :: s, List.IsChain.singleton q, c2.tail, nd, hm, by simp, by simp⟩
  · rcases L2 with _ | ⟨q, s⟩
    · rcases t with _ | ⟨r, t⟩
      · simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      · rw [List.append_nil] at nd
        refine ⟨[p], r :: t, List.IsChain.singleton p, c1.tail, nd, fun x => ?_, by simp, by simp⟩
        rw [← hm x, List.append_nil]
        rfl
    · exact ⟨_, _, c1, c2, nd, hm, by simp, by simp⟩

omit [Fintype V] in
/-- Abstract block structure: `N` has no independent triple, the `K`-neighbourhoods of the
vertices of `N` are cliques closed under adjacency in `K`, non-adjacent vertices of `N` have the
same `K`-neighbours, and every vertex of `K` has at least two neighbours in `N`.  Then `N ∪ K`
is covered by at most two paths with all ends in `N` (one path if `K` is nonempty). -/
theorem block_cover (n : ℕ) : ∀ (N K : Finset V), K.card = n →
    Disjoint N K →
    (∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, a ≠ b → a ≠ c → b ≠ c →
      ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False) →
    (∀ a ∈ N, ∀ k ∈ K, ∀ k' ∈ K, G.Adj a k → G.Adj a k' → k ≠ k' → G.Adj k k') →
    (∀ a ∈ N, ∀ k ∈ K, ∀ k' ∈ K, G.Adj a k → G.Adj k k' → G.Adj a k') →
    (∀ a ∈ N, ∀ a' ∈ N, ∀ k ∈ K, a ≠ a' → ¬ G.Adj a a' → G.Adj a k → G.Adj a' k) →
    (∀ k ∈ K, ∃ a ∈ N, G.Adj a k) →
    (∀ k ∈ K, ∀ a ∈ N, G.Adj a k → ∃ a' ∈ N, a' ≠ a ∧ G.Adj a' k) →
    ∃ L1 L2 : List V, L1.IsChain G.Adj ∧ L2.IsChain G.Adj ∧ (L1 ++ L2).Nodup ∧
      (∀ x, x ∈ L1 ++ L2 ↔ x ∈ N ∨ x ∈ K) ∧
      (∀ x ∈ L1.head?, x ∈ N) ∧ (∀ x ∈ L1.getLast?, x ∈ N) ∧
      (∀ x ∈ L2.head?, x ∈ N) ∧ (∀ x ∈ L2.getLast?, x ∈ N) ∧ (K.Nonempty → L2 = []) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N K hn hd h1 h2 h3 h4 h5 h6
  by_cases hK : K = ∅
  · subst hK
    obtain ⟨L1, L2, c1, c2, nd, hm⟩ := cover_two (G := G) N h1
    refine ⟨L1, L2, c1, c2, nd, fun x => ?_, ?_, ?_, ?_, ?_, fun h => ?_⟩
    · rw [hm x]; simp
    · intro x hx; exact (hm x).mp (List.mem_append_left _ (List.mem_of_mem_head? hx))
    · intro x hx; exact (hm x).mp (List.mem_append_left _ (List.mem_of_mem_getLast? hx))
    · intro x hx; exact (hm x).mp (List.mem_append_right _ (List.mem_of_mem_head? hx))
    · intro x hx; exact (hm x).mp (List.mem_append_right _ (List.mem_of_mem_getLast? hx))
    · exact absurd h (by simp)
  obtain ⟨k0, hk0⟩ := Finset.nonempty_iff_ne_empty.mpr hK
  obtain ⟨a0, ha0, ha0k⟩ := h5 k0 hk0
  let N' := N.filter (fun a => G.Adj a k0)
  let C := K.filter (fun k => G.Adj a0 k)
  have mN' : ∀ x, x ∈ N' ↔ x ∈ N ∧ G.Adj x k0 := fun x => by simp [N']
  have mC : ∀ x, x ∈ C ↔ x ∈ K ∧ G.Adj a0 x := fun x => by simp [C]
  have hk0C : k0 ∈ C := (mC k0).mpr ⟨hk0, ha0k⟩
  have dj : ∀ x, x ∈ N → x ∈ K → False := fun x hx hx' => Finset.disjoint_left.mp hd hx hx'
  have fNC : ∀ a ∈ N', ∀ k ∈ C, G.Adj a k := by
    intro a ha k hk
    obtain ⟨haN, hak0⟩ := (mN' a).mp ha
    obtain ⟨hkK, ha0k'⟩ := (mC k).mp hk
    by_cases he : k0 = k
    · exact he ▸ hak0
    · exact h3 a haN k0 hk0 k hkK hak0 (h2 a0 ha0 k0 hk0 k hkK ha0k ha0k' he)
  have fC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y := by
    intro x hx y hy hne
    exact h2 a0 ha0 x ((mC x).mp hx).1 y ((mC y).mp hy).1 ((mC x).mp hx).2 ((mC y).mp hy).2 hne
  have cross : ∀ a ∈ N', ∀ x ∈ N, x ∉ N' → G.Adj a x := by
    intro a ha x hx hxn
    obtain ⟨haN, hak0⟩ := (mN' a).mp ha
    by_contra hna
    have hne : a ≠ x := fun e => hxn (e ▸ ha)
    exact hxn ((mN' x).mpr ⟨hx, h4 a haN x hx k0 hk0 hne hna hak0⟩)
  have key : ∀ k ∈ K, k ∉ C → ∀ a ∈ N, G.Adj a k → a ∉ N' := by
    intro k hk hkC a ha hak haN'
    have hak0 := ((mN' a).mp haN').2
    have hne : k0 ≠ k := fun e => hkC (e ▸ hk0C)
    have hkk : G.Adj k0 k := h2 a ha k0 hk0 k hk hak0 hak hne
    exact hkC ((mC k).mpr ⟨hk, h3 a0 ha0 k0 hk0 k hk ha0k hkk⟩)
  have hcard : 2 ≤ N'.card := by
    obtain ⟨a', ha', hne, ha'k⟩ := h6 k0 hk0 a0 ha0 ha0k
    exact Finset.one_lt_card.mpr ⟨a0, (mN' a0).mpr ⟨ha0, ha0k⟩, a', (mN' a').mpr ⟨ha', ha'k⟩,
      hne.symm⟩
  obtain ⟨M1, M2, cM1, cM2, ndM, hmM, hM1, hM2⟩ := cover_two' (G := G) N'
    (fun a ha b hb c hc => h1 a ((mN' a).mp ha).1 b ((mN' b).mp hb).1 c ((mN' c).mp hc).1) hcard
  have hlt : (K \ C).card < n := by
    rw [← hn]
    exact Finset.card_lt_card (Finset.sdiff_ssubset (Finset.filter_subset _ _) ⟨k0, hk0C⟩)
  obtain ⟨L1, L2, c1, c2, nd, hm, e1, e2, e3, e4, -⟩ := ih (K \ C).card hlt (N \ N') (K \ C) rfl
    (hd.mono Finset.sdiff_subset Finset.sdiff_subset)
    (fun a ha b hb c hc => h1 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 c (mem_sdiff.mp hc).1)
    (fun a ha k hk k' hk' => h2 a (mem_sdiff.mp ha).1 k (mem_sdiff.mp hk).1 k' (mem_sdiff.mp hk').1)
    (fun a ha k hk k' hk' => h3 a (mem_sdiff.mp ha).1 k (mem_sdiff.mp hk).1 k' (mem_sdiff.mp hk').1)
    (fun a ha a' ha' k hk => h4 a (mem_sdiff.mp ha).1 a' (mem_sdiff.mp ha').1 k (mem_sdiff.mp hk).1)
    (by
      intro k hk
      obtain ⟨hkK, hkC⟩ := mem_sdiff.mp hk
      obtain ⟨a, ha, hak⟩ := h5 k hkK
      exact ⟨a, mem_sdiff.mpr ⟨ha, key k hkK hkC a ha hak⟩, hak⟩)
    (by
      intro k hk a ha hak
      obtain ⟨hkK, hkC⟩ := mem_sdiff.mp hk
      obtain ⟨a', ha', hne, ha'k⟩ := h6 k hkK a (mem_sdiff.mp ha).1 hak
      exact ⟨a', mem_sdiff.mpr ⟨ha', key k hkK hkC a' ha' ha'k⟩, hne, ha'k⟩)
  let Cl := C.toList
  have mCl : ∀ x, x ∈ Cl ↔ x ∈ C := fun x => by simp [Cl]
  have ndC : Cl.Nodup := nodup_toList _
  have cCl : Cl.IsChain G.Adj := chain_of_pairwise Cl ndC
    (fun x hx y hy => fC x ((mCl x).mp hx) y ((mCl y).mp hy))
  have hCl : Cl ≠ [] := List.ne_nil_of_mem ((mCl k0).mpr hk0C)
  have mM1 : ∀ x ∈ M1, x ∈ N' := fun x hx => (hmM x).mp (List.mem_append_left _ hx)
  have mM2 : ∀ x ∈ M2, x ∈ N' := fun x hx => (hmM x).mp (List.mem_append_right _ hx)
  have cA : (M2 ++ L2).IsChain G.Adj := cM2.append c2 (fun x hx y hy =>
    cross x (mM2 x (List.mem_of_mem_getLast? hx)) y (mem_sdiff.mp (e3 y hy)).1
      (mem_sdiff.mp (e3 y hy)).2)
  have cB : (Cl ++ (M2 ++ L2)).IsChain G.Adj := cCl.append cA (fun x hx y hy => by
    rw [List.head?_append_of_ne_nil _ hM2] at hy
    exact (fNC y (mM2 y (List.mem_of_mem_head? hy)) x
      ((mCl x).mp (List.mem_of_mem_getLast? hx))).symm)
  have cD : (M1 ++ (Cl ++ (M2 ++ L2))).IsChain G.Adj := cM1.append cB (fun x hx y hy => by
    rw [List.head?_append_of_ne_nil _ hCl] at hy
    exact fNC x (mM1 x (List.mem_of_mem_getLast? hx)) y ((mCl y).mp (List.mem_of_mem_head? hy)))
  have cE : (L1 ++ (M1 ++ (Cl ++ (M2 ++ L2)))).IsChain G.Adj := c1.append cD (fun x hx y hy => by
    rw [List.head?_append_of_ne_nil _ hM1] at hy
    exact (cross y (mM1 y (List.mem_of_mem_head? hy)) x (mem_sdiff.mp (e2 x hx)).1
      (mem_sdiff.mp (e2 x hx)).2).symm)
  have clL : ∀ x, x ∈ L1 ∨ x ∈ L2 → x ∉ N' ∧ x ∉ C ∧ (x ∈ N ∨ x ∈ K) := by
    intro x hx
    rcases (hm x).mp (List.mem_append.mpr hx) with h | h
    · obtain ⟨h1', h2'⟩ := mem_sdiff.mp h
      exact ⟨h2', fun hc => dj x h1' ((mC x).mp hc).1, Or.inl h1'⟩
    · obtain ⟨h1', h2'⟩ := mem_sdiff.mp h
      exact ⟨fun hc => dj x ((mN' x).mp hc).1 h1', h2', Or.inr h1'⟩
  have clM : ∀ x, x ∈ M1 ∨ x ∈ M2 → x ∈ N' ∧ x ∉ C := by
    intro x hx
    have h := (hmM x).mp (List.mem_append.mpr hx)
    exact ⟨h, fun hc => dj x ((mN' x).mp h).1 ((mC x).mp hc).1⟩
  have ndd := List.nodup_append.mp nd
  have nddM := List.nodup_append.mp ndM
  refine ⟨L1 ++ (M1 ++ (Cl ++ (M2 ++ L2))), [], cE, List.isChain_nil, ?_, fun x => ?_, ?_, ?_,
    by simp, by simp, fun _ => rfl⟩
  · rw [List.append_nil]
    refine List.nodup_append.mpr ⟨ndd.1, List.nodup_append.mpr ⟨nddM.1, List.nodup_append.mpr
      ⟨ndC, List.nodup_append.mpr ⟨nddM.2.1, ndd.2.1, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro x hx y hy he
      rw [← he] at hy
      exact (clL x (Or.inr hy)).1 (clM x (Or.inr hx)).1
    · intro x hx y hy he
      rw [← he] at hy
      have hxC := (mCl x).mp hx
      rcases List.mem_append.mp hy with h | h
      · exact (clM x (Or.inr h)).2 hxC
      · exact (clL x (Or.inr h)).2.1 hxC
    · intro x hx y hy he
      rw [← he] at hy
      rcases List.mem_append.mp hy with h | h
      · exact (clM x (Or.inl hx)).2 ((mCl x).mp h)
      rcases List.mem_append.mp h with h | h
      · exact nddM.2.2 x hx x h rfl
      · exact (clL x (Or.inr h)).1 (clM x (Or.inl hx)).1
    · intro x hx y hy he
      rw [← he] at hy
      rcases List.mem_append.mp hy with h | h
      · exact (clL x (Or.inl hx)).1 (clM x (Or.inl h)).1
      rcases List.mem_append.mp h with h | h
      · exact (clL x (Or.inl hx)).2.1 ((mCl x).mp h)
      rcases List.mem_append.mp h with h | h
      · exact (clL x (Or.inl hx)).1 (clM x (Or.inr h)).1
      · exact ndd.2.2 x hx x h rfl
  · rw [List.append_nil]
    constructor
    · intro h
      simp only [List.mem_append] at h
      rcases h with h | h | h | h | h
      · exact (clL x (Or.inl h)).2.2
      · exact Or.inl ((mN' x).mp (clM x (Or.inl h)).1).1
      · exact Or.inr ((mC x).mp ((mCl x).mp h)).1
      · exact Or.inl ((mN' x).mp (clM x (Or.inr h)).1).1
      · exact (clL x (Or.inr h)).2.2
    · intro h
      simp only [List.mem_append]
      by_cases hxN' : x ∈ N'
      · rcases List.mem_append.mp ((hmM x).mpr hxN') with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      by_cases hxC : x ∈ C
      · exact Or.inr (Or.inr (Or.inl ((mCl x).mpr hxC)))
      have hx' : x ∈ L1 ++ L2 := by
        rw [hm x]
        rcases h with h | h
        · exact Or.inl (mem_sdiff.mpr ⟨h, hxN'⟩)
        · exact Or.inr (mem_sdiff.mpr ⟨h, hxC⟩)
      rcases List.mem_append.mp hx' with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  · exact head_app (P := fun x => x ∈ N) L1 _ (fun x hx => (mem_sdiff.mp (e1 x hx)).1) (by
      rw [List.head?_append_of_ne_nil _ hM1]
      exact fun x hx => ((mN' x).mp (mM1 x (List.mem_of_mem_head? hx))).1)
  · rw [List.getLast?_append_of_ne_nil L1 (l₂ := M1 ++ (Cl ++ (M2 ++ L2))) (by simp [hM1]),
      List.getLast?_append_of_ne_nil M1 (l₂ := Cl ++ (M2 ++ L2)) (by simp [hCl]),
      List.getLast?_append_of_ne_nil Cl (l₂ := M2 ++ L2) (by simp [hM2])]
    exact last_app (P := fun x => x ∈ N) M2 L2
      (fun x hx => ((mN' x).mp (mM2 x (List.mem_of_mem_getLast? hx))).1)
      (fun x hx => (mem_sdiff.mp (e4 x hx)).1)

/-- The residual case of step `H1`. -/
theorem residual : Residual := by
  intro V _ _ G hκ ht v w A B hvw hA hB hvA hwA hvB hwB hcA hcB hcover hs hBc hBv hBw hAv _
  classical
  obtain ⟨b0, hb0⟩ := hB
  obtain ⟨a0, ha0, hva0⟩ := cut_meets v w hvw A B hA ⟨b0, hb0⟩ ⟨hvA, hwA⟩ ⟨hvB, hwB⟩ hs hcover
    hκ.ge
  let N : Finset V := univ.filter (fun x => x ∈ A ∧ G.Adj v x)
  let K : Finset V := univ.filter (fun x => x ∈ A ∧ ¬ G.Adj v x)
  have mN : ∀ x, x ∈ N ↔ x ∈ A ∧ G.Adj v x := fun x => by simp [N]
  have mK : ∀ x, x ∈ K ↔ x ∈ A ∧ ¬ G.Adj v x := fun x => by simp [K]
  have dNK : ∀ x, x ∈ N → x ∈ K → False := fun x hx hx' => ((mK x).mp hx').2 ((mN x).mp hx).2
  have nb : ∀ x ∈ A, ¬ G.Adj b0 x ∧ b0 ≠ x := fun x hx =>
    ⟨fun h => (hs x hx b0 hb0).2 h.symm, fun e => (hs x hx b0 hb0).1 e.symm⟩
  have nv : ∀ x ∈ A, v ≠ x := fun x hx e => hvA (e ▸ hx)
  obtain ⟨s1, s2, s3⟩ := nonnbr_structure ht v b0 (hBv b0 hb0)
  have h3 : ∀ a ∈ N, ∀ k ∈ K, ∀ k' ∈ K, G.Adj a k → G.Adj k k' → G.Adj a k' := by
    intro a ha k hk k' hk' hak hkk'
    obtain ⟨haA, hva⟩ := (mN a).mp ha
    obtain ⟨hkA, hvk⟩ := (mK k).mp hk
    obtain ⟨hkA', hvk'⟩ := (mK k').mp hk'
    exact s1 a k k' hva hvk hvk' hak hkk' (nb a haA).1 (nb k hkA).1 (nb k' hkA').1
      (nb a haA).2 (nb k hkA).2 (nb k' hkA').2 (fun e => hvk' (e ▸ hva)) (nv k hkA) (nv k' hkA')
  have h2 : ∀ a ∈ N, ∀ k ∈ K, ∀ k' ∈ K, G.Adj a k → G.Adj a k' → k ≠ k' → G.Adj k k' := by
    intro a ha k hk k' hk' hak hak' hne
    obtain ⟨haA, hva⟩ := (mN a).mp ha
    obtain ⟨hkA, hvk⟩ := (mK k).mp hk
    obtain ⟨hkA', hvk'⟩ := (mK k').mp hk'
    exact s2 a k k' hva hvk hvk' hak hak' (nb a haA).1 (nb k hkA).1 (nb k' hkA').1
      (nb a haA).2 (nb k hkA).2 (nb k' hkA').2 hne (nv k hkA) (nv k' hkA')
  have h4 : ∀ a ∈ N, ∀ a' ∈ N, ∀ k ∈ K, a ≠ a' → ¬ G.Adj a a' → G.Adj a k → G.Adj a' k := by
    intro a ha a' ha' k hk hne hna hak
    obtain ⟨haA, hva⟩ := (mN a).mp ha
    obtain ⟨haA', hva'⟩ := (mN a').mp ha'
    obtain ⟨hkA, hvk⟩ := (mK k).mp hk
    exact s3 a a' k hva hva' hvk hna hak (nb a haA).1 (nb a' haA').1 (nb k hkA).1
      (nb a haA).2 (nb a' haA').2 (nb k hkA).2 hne (fun e => hvk (e ▸ hva')) (nv k hkA)
  have h1 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, a ≠ b → a ≠ c → b ≠ c →
      ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False := by
    intro a ha b hb c hc hab hac hbc nab nac nbc
    obtain ⟨haA, hva⟩ := (mN a).mp ha
    obtain ⟨hbA, hvb⟩ := (mN b).mp hb
    obtain ⟨hcA', hvc⟩ := (mN c).mp hc
    have h := star_bound_union v {a, b, c} {b0} (pairwise_triple nab nac nbc) (by simp)
      (by
        intro x hx y hy
        rw [mem_singleton.mp hy]
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hs _ haA _ hb0
        · exact hs _ hbA _ hb0
        · exact hs _ hcA' _ hb0)
      (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hva
        · exact hvb
        · exact hvc)
      (by
        intro x hx
        rw [mem_singleton.mp hx]
        exact hBv _ hb0)
    have hcard : ({a, b, c} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]),
        card_singleton]
    rw [hcard, card_singleton] at h
    omega
  have h5 : ∀ k ∈ K, ∃ a ∈ N, G.Adj a k := by
    intro k hk
    by_contra hcon
    obtain ⟨x, y, hx, hy, hpx, hpy, hxy⟩ := exists_adj_boundary A hcA
      (fun z => z ∈ K ∧ ∀ a ∈ N, ¬ G.Adj a z) k a0 ((mK k).mp hk).1 ha0
      ⟨hk, fun a ha h => hcon ⟨a, ha, h⟩⟩ (fun h => ((mK a0).mp h.1).2 hva0)
    by_cases hvy : G.Adj v y
    · exact hpx.2 y ((mN y).mpr ⟨hy, hvy⟩) hxy.symm
    · have hyK : y ∈ K := (mK y).mpr ⟨hy, hvy⟩
      apply hpy
      refine ⟨hyK, fun a ha hay => ?_⟩
      exact hpx.2 a ha (h3 a ha y hyK x hpx.1 hay hxy.symm)
  let N1 : Finset V := N.filter (fun a => ∃ k ∈ K, G.Adj a k ∧ ∀ a' ∈ N, G.Adj a' k → a' = a)
  have mN1 : ∀ a, a ∈ N1 ↔ a ∈ N ∧ ∃ k ∈ K, G.Adj a k ∧ ∀ a' ∈ N, G.Adj a' k → a' = a :=
    fun a => by simp [N1]
  have N1N : ∀ x ∈ N1, x ∈ N := fun x hx => ((mN1 x).mp hx).1
  have uq : ∀ a ∈ N1, ∀ x ∈ K, G.Adj a x → ∀ a' ∈ N, G.Adj a' x → a' = a := by
    intro a ha x hx hax a' ha' ha'x
    obtain ⟨haN, k, hk, hak, hu⟩ := (mN1 a).mp ha
    by_cases he : x = k
    · exact hu a' ha' (he ▸ ha'x)
    · exact hu a' ha' (h3 a' ha' x hx k hk ha'x (h2 a haN x hx k hk hax hak he))
  have wn : ∀ a ∈ N1, ∃ k ∈ K, G.Adj a k ∧ G.Adj w k := by
    intro a ha
    obtain ⟨haN, k, hk, hak, -⟩ := (mN1 a).mp ha
    have haA := ((mN a).mp haN).1
    have hconn : (G.induce ({a} : Set V)ᶜ).Connected := by
      have h := connected_of_card_lt_vertexConnectivity (G := G) ({a} : Finset V)
        (by simp [hκ])
      rwa [coe_singleton] at h
    obtain ⟨x, y, hx, hy, hpx, hpy, hxy⟩ := exists_adj_boundary ({a} : Set V)ᶜ hconn
      (fun z => z ∈ K ∧ G.Adj a z) k v (by simpa using hak.ne.symm) (by simpa using nv a haA)
      ⟨hk, hak⟩ (fun h => hvA ((mK v).mp h.1).1)
    have hya : y ≠ a := by simpa using hy
    have hxK := hpx.1
    have hxA := ((mK x).mp hxK).1
    by_cases hyw : y = w
    · exact ⟨x, hxK, hpx.2, by rw [← hyw]; exact hxy.symm⟩
    by_cases hyv : y = v
    · exact absurd (by rw [← hyv]; exact hxy.symm) ((mK x).mp hxK).2
    rcases hcover y hyv hyw with hyA | hyB
    · by_cases hvy : G.Adj v y
      · exact absurd (uq a ha x hxK hpx.2 y ((mN y).mpr ⟨hyA, hvy⟩) hxy.symm) hya
      · have hyK := (mK y).mpr ⟨hyA, hvy⟩
        exact absurd ⟨hyK, h3 a haN x hxK y hyK hpx.2 hxy⟩ hpy
    · exact absurd hxy (hs x hxA y hyB).2
  have hN1 : N1.card ≤ 2 := by
    by_contra hcon
    obtain ⟨a1, m1, a2, m2, a3, m3, d12, d13, d23⟩ := Finset.two_lt_card.mp (not_le.mp hcon)
    obtain ⟨k1, hk1, hak1, hwk1⟩ := wn a1 m1
    obtain ⟨k2, hk2, hak2, hwk2⟩ := wn a2 m2
    obtain ⟨k3, hk3, hak3, hwk3⟩ := wn a3 m3
    have sep : ∀ a ∈ N1, ∀ a' ∈ N1, a ≠ a' → ∀ k ∈ K, ∀ k' ∈ K, G.Adj a k → G.Adj a' k' →
        k ≠ k' ∧ ¬ G.Adj k k' := by
      intro a ha a' ha' hne k hk k' hk' hak hak'
      have haN := N1N a ha
      constructor
      · intro e
        exact hne (uq a' ha' k' hk' hak' a haN (e ▸ hak))
      · intro hkk
        exact hne (uq a' ha' k' hk' hak' a haN (h3 a haN k hk k' hk' hak hkk))
    obtain ⟨e12, n12⟩ := sep a1 m1 a2 m2 d12 k1 hk1 k2 hk2 hak1 hak2
    obtain ⟨e13, n13⟩ := sep a1 m1 a3 m3 d13 k1 hk1 k3 hk3 hak1 hak3
    obtain ⟨e23, n23⟩ := sep a2 m2 a3 m3 d23 k2 hk2 k3 hk3 hak2 hak3
    have hA1 := ((mK k1).mp hk1).1
    have hA2 := ((mK k2).mp hk2).1
    have hA3 := ((mK k3).mp hk3).1
    have h := star_bound_union w {k1, k2, k3} {b0} (pairwise_triple n12 n13 n23) (by simp)
      (by
        intro x hx y hy
        rw [mem_singleton.mp hy]
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hs _ hA1 _ hb0
        · exact hs _ hA2 _ hb0
        · exact hs _ hA3 _ hb0)
      (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hwk1
        · exact hwk2
        · exact hwk3)
      (by
        intro x hx
        rw [mem_singleton.mp hx]
        exact hBw _ hb0)
    have hcard : ({k1, k2, k3} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [e12, e13]), card_insert_of_notMem (by simp [e23]),
        card_singleton]
    rw [hcard, card_singleton] at h
    omega
  let N' : Finset V := N \ N1
  let K' : Finset V := K.filter (fun k => ∀ a ∈ N1, ¬ G.Adj a k)
  have mN' : ∀ x, x ∈ N' ↔ x ∈ N ∧ x ∉ N1 := fun x => by simp [N']
  have mK' : ∀ x, x ∈ K' ↔ x ∈ K ∧ ∀ a ∈ N1, ¬ G.Adj a x := fun x => by simp [K']
  obtain ⟨L1, L2, c1, c2, nd, hm, -, e2, e3, e4, hL2⟩ := block_cover (G := G) K'.card N' K' rfl
    (Finset.disjoint_left.mpr (fun x hx hx' => dNK x ((mN' x).mp hx).1 ((mK' x).mp hx').1))
    (fun a ha b hb c hc => h1 a ((mN' a).mp ha).1 b ((mN' b).mp hb).1 c ((mN' c).mp hc).1)
    (fun a ha k hk k' hk' => h2 a ((mN' a).mp ha).1 k ((mK' k).mp hk).1 k' ((mK' k').mp hk').1)
    (fun a ha k hk k' hk' => h3 a ((mN' a).mp ha).1 k ((mK' k).mp hk).1 k' ((mK' k').mp hk').1)
    (fun a ha a' ha' k hk => h4 a ((mN' a).mp ha).1 a' ((mN' a').mp ha').1 k ((mK' k).mp hk).1)
    (by
      intro k hk
      obtain ⟨hkK, hkn⟩ := (mK' k).mp hk
      obtain ⟨a, ha, hak⟩ := h5 k hkK
      exact ⟨a, (mN' a).mpr ⟨ha, fun haN1 => hkn a haN1 hak⟩, hak⟩)
    (by
      intro k hk a ha hak
      obtain ⟨hkK, hkn⟩ := (mK' k).mp hk
      obtain ⟨haN, haN1⟩ := (mN' a).mp ha
      by_contra hcon
      apply haN1
      refine (mN1 a).mpr ⟨haN, k, hkK, hak, fun a' ha' ha'k => ?_⟩
      by_contra hne
      exact hcon ⟨a', (mN' a').mpr ⟨ha', fun h => hkn a' h ha'k⟩, hne, ha'k⟩)
  have hP : ∀ x ∈ L1.getLast?, G.Adj x v := fun x hx =>
    ((mN x).mp ((mN' x).mp (e2 x hx)).1).2.symm
  have adjN1 : ∀ a ∈ N1, ∀ x ∈ N, x ≠ a → G.Adj a x := by
    intro a ha x hx hne
    by_contra hna
    obtain ⟨haN, k, hk, hak, hu⟩ := (mN1 a).mp ha
    exact hne (hu x hx (h4 a haN x hx k hk (Ne.symm hne) hna hak))
  have seg : ∀ a ∈ N1, ∃ S : List V, S.IsChain G.Adj ∧ S.Nodup ∧
      (∀ x, x ∈ S ↔ x ∈ K ∧ G.Adj a x) ∧ (∀ x ∈ S.head?, G.Adj w x) ∧ S ≠ [] := by
    intro a ha
    obtain ⟨k, hk, hak, hwk⟩ := wn a ha
    have haN := N1N a ha
    let Ca : Finset V := K.filter (fun x => G.Adj a x)
    have mCa : ∀ x, x ∈ Ca ↔ x ∈ K ∧ G.Adj a x := fun x => by simp [Ca]
    have hmem : ∀ x, x ∈ k :: (Ca.erase k).toList ↔ x ∈ K ∧ G.Adj a x := by
      intro x
      rw [List.mem_cons, mem_toList, mem_erase, mCa x]
      constructor
      · rintro (e | ⟨-, h⟩)
        · rw [e]; exact ⟨hk, hak⟩
        · exact h
      · intro h
        by_cases e : x = k
        · exact Or.inl e
        · exact Or.inr ⟨e, h⟩
    have hnd : (k :: (Ca.erase k).toList).Nodup :=
      List.nodup_cons.mpr ⟨by simp, nodup_toList _⟩
    refine ⟨k :: (Ca.erase k).toList, ?_, hnd, hmem, fun x hx => ?_, by simp⟩
    · exact chain_of_pairwise _ hnd (fun x hx y hy hne =>
        h2 a haN x ((hmem x).mp hx).1 y ((hmem y).mp hy).1 ((hmem x).mp hx).2
          ((hmem y).mp hy).2 hne)
    · rw [head_cons_eq hx]; exact hwk
  have finish : ∀ (P T : List V), P.IsChain G.Adj → T.IsChain G.Adj →
      (∀ x ∈ P.getLast?, G.Adj x v) → (∀ x ∈ T.head?, G.Adj w x) →
      (P ++ T).Nodup → (∀ x, x ∈ P ++ T ↔ x ∈ A) →
      ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
    intro P T cP cT hPl hT ndPT hmPT
    let M : List V := (univ.filter (· ∈ B)).toList
    have hMn : M.Nodup := nodup_toList _
    have hMm : ∀ z, z ∈ M ↔ z ∈ B := by
      intro z
      simp [M]
    have hMne : M ≠ [] := List.ne_nil_of_mem ((hMm b0).mpr hb0)
    have hMc : M.IsChain G.Adj := chain_of_pairwise M hMn
      (fun x hx y hy hne => hBc ((hMm x).mp hx) ((hMm y).mp hy) hne)
    let W := P ++ v :: (M ++ w :: T)
    have q1 : (w :: T).IsChain G.Adj := cT.cons hT
    have q2 : (M ++ w :: T).IsChain G.Adj := hMc.append q1 (fun x hx y hy => by
      rw [head_cons_eq hy]
      exact (hBw x ((hMm x).mp (List.mem_of_mem_getLast? hx))).symm)
    have q3 : (v :: (M ++ w :: T)).IsChain G.Adj := q2.cons (fun y hy => by
      rw [List.head?_append_of_ne_nil _ hMne] at hy
      exact hBv y ((hMm y).mp (List.mem_of_mem_head? hy)))
    have hWc : W.IsChain G.Adj := cP.append q3 (fun x hx y hy => by
      rw [head_cons_eq hy]
      exact hPl x hx)
    have hWm : ∀ x, x ∈ W := by
      intro x
      by_cases hxv : x = v
      · simp [W, hxv]
      by_cases hxw : x = w
      · simp [W, hxw]
      rcases hcover x hxv hxw with h | h
      · rcases List.mem_append.mp ((hmPT x).mpr h) with h' | h'
        · exact List.mem_append_left _ h'
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ h')))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
          ((hMm x).mpr h)))
    have hWn : W.Nodup := by
      have ndd := List.nodup_append.mp ndPT
      have inA : ∀ x, x ∈ P ∨ x ∈ T → x ∈ A := fun x hx => (hmPT x).mp (List.mem_append.mpr hx)
      refine List.nodup_append.mpr ⟨ndd.1, List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr
        ⟨hMn, List.nodup_cons.mpr ⟨?_, ndd.2.1⟩, ?_⟩⟩, ?_⟩
      · intro h
        rcases List.mem_append.mp h with h | h
        · exact hvB ((hMm v).mp h)
        · rcases List.mem_cons.mp h with h | h
          · exact hvw h
          · exact hvA (inA v (Or.inr h))
      · intro h
        exact hwA (inA w (Or.inr h))
      · intro x hx y hy he
        rw [← he] at hy
        have hxB := (hMm x).mp hx
        rcases List.mem_cons.mp hy with h | h
        · exact hwB (h ▸ hxB)
        · exact (hs x (inA x (Or.inr h)) x hxB).1 rfl
      · intro x hx y hy he
        rw [← he] at hy
        have hxA := inA x (Or.inl hx)
        rcases List.mem_cons.mp hy with h | h
        · exact hvA (h ▸ hxA)
        rcases List.mem_append.mp h with h | h
        · exact (hs x hxA x ((hMm x).mp h)).1 rfl
        rcases List.mem_cons.mp h with h | h
        · exact hwA (h ▸ hxA)
        · exact ndd.2.2 x hx x h rfl
    have hWe : W ≠ [] := List.ne_nil_of_mem (hWm v)
    let p := Walk.ofSupport W hWe hWc
    have hp : p.support = W := Walk.support_ofSupport hWe hWc
    have hpath : p.IsPath := by
      apply Walk.IsPath.mk'
      rwa [hp]
    exact ⟨_, _, p, hpath.isHamiltonian_of_mem (fun x => by rw [hp]; exact hWm x)⟩
  have clL : ∀ x, x ∈ L1 ∨ x ∈ L2 →
      (x ∈ N ∧ x ∉ N1) ∨ (x ∈ K ∧ ∀ a ∈ N1, ¬ G.Adj a x) := by
    intro x hx
    rcases (hm x).mp (List.mem_append.mpr hx) with h | h
    · exact Or.inl ((mN' x).mp h)
    · exact Or.inr ((mK' x).mp h)
  have AofL : ∀ x, x ∈ L1 ∨ x ∈ L2 → x ∈ A := by
    intro x hx
    rcases clL x hx with ⟨h, _⟩ | ⟨h, _⟩
    · exact ((mN x).mp h).1
    · exact ((mK x).mp h).1
  have ndd := List.nodup_append.mp nd
  -- the general assembly when at least one vertex of `N` is the unique neighbour of a block
  have fin2 : ∀ a1 ∈ N1, ∀ R : List V, R.IsChain G.Adj → R.Nodup →
      (∀ y ∈ R.head?, y ∈ N1 ∧ y ≠ a1) →
      (∀ x, x ∈ R ↔ (x ∈ N1 ∧ x ≠ a1) ∨ (x ∈ K ∧ ∃ a ∈ N1, a ≠ a1 ∧ G.Adj a x)) →
      ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
    intro a1 ha1 R cR ndR hRh mR
    obtain ⟨S1, cS1, ndS1, mS1, hS1w, hS1ne⟩ := seg a1 ha1
    have cLR : (L2 ++ R).IsChain G.Adj := c2.append cR (fun x hx y hy => by
      obtain ⟨hy1, _⟩ := hRh y hy
      have hx' := (mN' x).mp (e4 x hx)
      exact (adjN1 y hy1 x hx'.1 (fun e => hx'.2 (e ▸ hy1))).symm)
    have cT' : (a1 :: (L2 ++ R)).IsChain G.Adj := cLR.cons
      (head_app (P := fun y => G.Adj a1 y) L2 R
        (fun y hy => by
          have hy' := (mN' y).mp (e3 y hy)
          exact adjN1 a1 ha1 y hy'.1 (fun e => hy'.2 (e ▸ ha1)))
        (fun y hy => by
          obtain ⟨hy1, hne⟩ := hRh y hy
          exact adjN1 a1 ha1 y (N1N y hy1) hne))
    have cT : (S1 ++ a1 :: (L2 ++ R)).IsChain G.Adj := cS1.append cT' (fun x hx y hy => by
      rw [head_cons_eq hy]
      exact ((mS1 x).mp (List.mem_of_mem_getLast? hx)).2.symm)
    have hTh : ∀ x ∈ (S1 ++ a1 :: (L2 ++ R)).head?, G.Adj w x := by
      rw [List.head?_append_of_ne_nil _ hS1ne]
      exact hS1w
    have clS : ∀ x ∈ S1, x ∈ K ∧ G.Adj a1 x := fun x hx => (mS1 x).mp hx
    have clR : ∀ x ∈ R, (x ∈ N1 ∧ x ≠ a1) ∨ (x ∈ K ∧ ∃ a ∈ N1, a ≠ a1 ∧ G.Adj a x) :=
      fun x hx => (mR x).mp hx
    have dLS : ∀ x, (x ∈ L1 ∨ x ∈ L2) → x ∈ S1 → False := by
      intro x h1' h2'
      obtain ⟨hK, had⟩ := clS x h2'
      rcases clL x h1' with ⟨hN, _⟩ | ⟨_, hno⟩
      · exact dNK x hN hK
      · exact hno a1 ha1 had
    have dLa : ∀ x, (x ∈ L1 ∨ x ∈ L2) → x = a1 → False := by
      intro x h1' e
      rcases clL x h1' with ⟨_, hn⟩ | ⟨hK, _⟩
      · exact hn (e ▸ ha1)
      · exact dNK x (N1N x (e ▸ ha1)) hK
    have dLR : ∀ x, (x ∈ L1 ∨ x ∈ L2) → x ∈ R → False := by
      intro x h1' h2'
      rcases clL x h1' with ⟨hN, hn⟩ | ⟨hK, hno⟩
      · rcases clR x h2' with ⟨hN1, _⟩ | ⟨hK', _⟩
        · exact hn hN1
        · exact dNK x hN hK'
      · rcases clR x h2' with ⟨hN1, _⟩ | ⟨_, a, ha, _, had⟩
        · exact dNK x (N1N x hN1) hK
        · exact hno a ha had
    have dSa : ∀ x ∈ S1, x = a1 → False := by
      intro x h e
      exact dNK x (N1N x (e ▸ ha1)) (clS x h).1
    have dSR : ∀ x ∈ S1, x ∈ R → False := by
      intro x h h2'
      obtain ⟨hK, had⟩ := clS x h
      rcases clR x h2' with ⟨hN1, _⟩ | ⟨_, a, ha, hne, had'⟩
      · exact dNK x (N1N x hN1) hK
      · exact hne (uq a1 ha1 x hK had a (N1N a ha) had')
    have daR : a1 ∈ R → False := by
      intro h
      rcases clR a1 h with ⟨_, hne⟩ | ⟨hK, _⟩
      · exact hne rfl
      · exact dNK a1 (N1N a1 ha1) hK
    refine finish L1 (S1 ++ a1 :: (L2 ++ R)) c1 cT hP hTh ?_ (fun x => ?_)
    · refine List.nodup_append.mpr ⟨ndd.1, List.nodup_append.mpr ⟨ndS1, List.nodup_cons.mpr
        ⟨?_, List.nodup_append.mpr ⟨ndd.2.1, ndR, ?_⟩⟩, ?_⟩, ?_⟩
      · intro h
        rcases List.mem_append.mp h with h | h
        · exact dLa a1 (Or.inr h) rfl
        · exact daR h
      · intro x hx y hy he
        rw [← he] at hy
        exact dLR x (Or.inr hx) hy
      · intro x hx y hy he
        rw [← he] at hy
        rcases List.mem_cons.mp hy with h | h
        · exact dSa x hx h
        rcases List.mem_append.mp h with h | h
        · exact dLS x (Or.inr h) hx
        · exact dSR x hx h
      · intro x hx y hy he
        rw [← he] at hy
        rcases List.mem_append.mp hy with h | h
        · exact dLS x (Or.inl hx) h
        rcases List.mem_cons.mp h with h | h
        · exact dLa x (Or.inl hx) h
        rcases List.mem_append.mp h with h | h
        · exact ndd.2.2 x hx x h rfl
        · exact dLR x (Or.inl hx) h
    · constructor
      · intro h
        simp only [List.mem_append, List.mem_cons] at h
        rcases h with h | h | h | h | h
        · exact AofL x (Or.inl h)
        · exact ((mK x).mp (clS x h).1).1
        · rw [h]; exact ((mN a1).mp (N1N a1 ha1)).1
        · exact AofL x (Or.inr h)
        · rcases clR x h with ⟨hN1, _⟩ | ⟨hK, _⟩
          · exact ((mN x).mp (N1N x hN1)).1
          · exact ((mK x).mp hK).1
      · intro hxA
        simp only [List.mem_append, List.mem_cons]
        by_cases hvx : G.Adj v x
        · have hN := (mN x).mpr ⟨hxA, hvx⟩
          by_cases hx1 : x ∈ N1
          · by_cases e : x = a1
            · exact Or.inr (Or.inr (Or.inl e))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ((mR x).mpr (Or.inl ⟨hx1, e⟩)))))
          · rcases List.mem_append.mp ((hm x).mpr (Or.inl ((mN' x).mpr ⟨hN, hx1⟩))) with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · have hK := (mK x).mpr ⟨hxA, hvx⟩
          by_cases hex : ∃ a ∈ N1, G.Adj a x
          · obtain ⟨a, ha, had⟩ := hex
            by_cases e : a = a1
            · exact Or.inr (Or.inl ((mS1 x).mpr ⟨hK, e ▸ had⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ((mR x).mpr (Or.inr ⟨hK, a, ha, e, had⟩)))))
          · rcases List.mem_append.mp ((hm x).mpr (Or.inr ((mK' x).mpr
              ⟨hK, fun a ha had => hex ⟨a, ha, had⟩⟩))) with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have hcases : N1.card = 0 ∨ N1.card = 1 ∨ N1.card = 2 := by omega
  rcases hcases with h0 | h0 | h0
  · have hN1x : ∀ x, x ∉ N1 := fun x hx => by
      have := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    obtain ⟨a, haA, hva⟩ := hAv
    have hL2' : L2 = [] := hL2 ⟨a, (mK' a).mpr ⟨(mK a).mpr ⟨haA, hva⟩,
      fun a' ha' => absurd ha' (hN1x a')⟩⟩
    rw [hL2'] at hm nd
    refine finish L1 [] c1 List.isChain_nil hP (by simp) nd (fun x => ?_)
    rw [hm x]
    constructor
    · rintro (h | h)
      · exact ((mN x).mp ((mN' x).mp h).1).1
      · exact ((mK x).mp ((mK' x).mp h).1).1
    · intro hxA
      by_cases hvx : G.Adj v x
      · exact Or.inl ((mN' x).mpr ⟨(mN x).mpr ⟨hxA, hvx⟩, hN1x x⟩)
      · exact Or.inr ((mK' x).mpr ⟨(mK x).mpr ⟨hxA, hvx⟩, fun a' ha' => absurd ha' (hN1x a')⟩)
  · obtain ⟨a1, hN1e⟩ := Finset.card_eq_one.mp h0
    have only1 : ∀ x ∈ N1, x = a1 := fun x hx => by
      rw [hN1e] at hx
      exact mem_singleton.mp hx
    have ha1 : a1 ∈ N1 := by
      rw [hN1e]
      exact mem_singleton_self a1
    refine fin2 a1 ha1 [] List.isChain_nil List.nodup_nil (by simp) (fun x => ?_)
    constructor
    · intro h
      simp at h
    · rintro (⟨h, hne⟩ | ⟨_, a, ha, hne, _⟩)
      · exact absurd (only1 x h) hne
      · exact absurd (only1 a ha) hne
  · obtain ⟨a1, a2, d12, hN1e⟩ := Finset.card_eq_two.mp h0
    have mem2 : ∀ x, x ∈ N1 ↔ x = a1 ∨ x = a2 := fun x => by
      rw [hN1e]
      simp
    have ha1 : a1 ∈ N1 := (mem2 a1).mpr (Or.inl rfl)
    have ha2 : a2 ∈ N1 := (mem2 a2).mpr (Or.inr rfl)
    obtain ⟨S2, cS2, ndS2, mS2, -, -⟩ := seg a2 ha2
    refine fin2 a1 ha1 (a2 :: S2)
      (cS2.cons (fun y hy => ((mS2 y).mp (List.mem_of_mem_head? hy)).2))
      (List.nodup_cons.mpr ⟨fun h => dNK a2 (N1N a2 ha2) ((mS2 a2).mp h).1, ndS2⟩)
      (fun y hy => by rw [head_cons_eq hy]; exact ⟨ha2, d12.symm⟩) (fun x => ?_)
    constructor
    · intro h
      rcases List.mem_cons.mp h with h | h
      · rw [h]
        exact Or.inl ⟨ha2, d12.symm⟩
      · exact Or.inr ⟨((mS2 x).mp h).1, a2, ha2, d12.symm, ((mS2 x).mp h).2⟩
    · rintro (⟨h, hne⟩ | ⟨hK, a, ha, hne, had⟩)
      · rcases (mem2 x).mp h with e | e
        · exact absurd e hne
        · exact List.mem_cons.mpr (Or.inl e)
      · rcases (mem2 a).mp ha with e | e
        · exact absurd e hne
        · exact List.mem_cons.mpr (Or.inr ((mS2 x).mpr ⟨hK, e ▸ had⟩))

end OMA.C199H1

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1.H1 :=
  OMA.C199H1.H1_of_residual OMA.C199H1.residual
