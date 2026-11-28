
section

private lemma r2_forest_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    (G.induce (S : Set V)).largestInducedForestSize ≤ G.largestInducedForestSize := by
  obtain ⟨F, _, hFac, hFcard⟩ := ncvr_exists_acyclic_subset_eq G S
  rw [← hFcard]
  exact ncvr_card_le_largestInducedForestSize G F hFac

private lemma r2_bip_le_induce_compl_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    G.largestInducedBipartiteSubgraphSize ≤
      (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).largestInducedBipartiteSubgraphSize
        + 1 := by
  obtain ⟨B, hBbip, hBcard⟩ := ncvr_exists_bipartite_card_eq G
  have hsub : B.erase v ⊆ (({v} : Finset V)ᶜ : Finset V) := by
    intro x hx
    rw [Finset.mem_compl, Finset.mem_singleton]
    exact Finset.ne_of_mem_erase hx
  have hbip : (G.induce ((B.erase v : Finset V) : Set V)).IsBipartite :=
    ncvr_induce_isBipartite_mono (Finset.erase_subset v B) hBbip
  have h1 := ncvr_card_le_induce_bipartite G _ _ hsub hbip
  have h2 : B.card - 1 ≤ (B.erase v).card := Finset.pred_card_le_card_erase
  omega

private lemma r2_pathCover_le_induce_compl_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    G.pathCoverNumber ≤
      (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber + 1 := by
  have h := ncvr_pathCoverNumber_le_sum_partition G
    (fun i : Bool => if i then (({v} : Finset V)ᶜ : Finset V) else ({v} : Finset V))
    (by
      intro i j hij
      cases i <;> cases j
      · exact (hij rfl).elim
      · simpa using disjoint_compl_right
      · simpa using disjoint_compl_left
      · exact (hij rfl).elim)
    (by
      intro x
      by_cases hx : x = v
      · exact ⟨false, by simp [hx]⟩
      · exact ⟨true, by simp [hx]⟩)
  rw [Fintype.sum_bool] at h
  have h' : G.pathCoverNumber ≤
      (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber +
        (G.induce (({v} : Finset V) : Set V)).pathCoverNumber := h
  have h1 := ncvr_pathCoverNumber_singleton_le G v
  omega

/-- Vertex deletion: if `G - v` is connected and satisfies the conjecture, then `G` satisfies it
as soon as the forest number drops or `p + b` does not drop. -/
private lemma r2_vertex_reduction {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V)
    (hK : (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber +
        (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).largestInducedBipartiteSubgraphSize
          + 1 ≤
      2 * (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).largestInducedForestSize)
    (hfail :
      (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).largestInducedForestSize <
        G.largestInducedForestSize ∨
      G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize ≤
        (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber +
        (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).largestInducedBipartiteSubgraphSize) :
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤
      2 * G.largestInducedForestSize := by
  have hf := r2_forest_induce_le G (({v} : Finset V)ᶜ : Finset V)
  have hb := r2_bip_le_induce_compl_add_one G v
  have hp := r2_pathCover_le_induce_compl_add_one G v
  rcases hfail with h | h <;> omega

private lemma r2_isPathCover_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G K : SimpleGraph V} (hle : K ≤ G) {P : Finset (Finset V)} (hP : K.IsPathCover P) :
    G.IsPathCover P := by
  rcases hP with ⟨hdisj, hcov, hpaths⟩
  refine ⟨hdisj, hcov, ?_⟩
  intro s hs
  rcases hpaths s hs with ⟨u, w, p, hp, rfl⟩
  refine ⟨u, w, p.mapLe hle, hp.mapLe hle, ?_⟩
  rw [Walk.support_mapLe_eq_support]

/-- Edge deletion: if `G - e` satisfies the conjecture and has no larger induced forest, then
`G` satisfies the conjecture. -/
private lemma r2_edge_reduction {V : Type} [Fintype V] [DecidableEq V] (G K : SimpleGraph V)
    (hle : K ≤ G)
    (hK : K.pathCoverNumber + K.largestInducedBipartiteSubgraphSize + 1 ≤
      2 * K.largestInducedForestSize)
    (hf : K.largestInducedForestSize ≤ G.largestInducedForestSize) :
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤
      2 * G.largestInducedForestSize := by
  have hp : G.pathCoverNumber ≤ K.pathCoverNumber := by
    obtain ⟨P, hPcard, hP⟩ := ncvr_exists_pathCover_card_eq K
    rw [← hPcard]
    unfold SimpleGraph.pathCoverNumber
    exact Nat.sInf_le ⟨P, rfl, r2_isPathCover_mono hle hP⟩
  have hb : G.largestInducedBipartiteSubgraphSize ≤ K.largestInducedBipartiteSubgraphSize := by
    obtain ⟨B, hBbip, hBcard⟩ := ncvr_exists_bipartite_card_eq G
    rw [← hBcard]
    unfold SimpleGraph.largestInducedBipartiteSubgraphSize
    apply le_csSup
    · exact ⟨Fintype.card V, fun _ ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
    · refine ⟨B, ?_, rfl⟩
      rw [SimpleGraph.induce_isBipartite_iff_exists_coloring] at hBbip ⊢
      rcases hBbip with ⟨c, hc⟩
      exact ⟨c, fun u hu w hw huw => hc u hu w hw (hle huw)⟩
  omega

private lemma r2_deleteEdges_ncard_lt {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : V)
    (hab : G.Adj a b) :
    (G.deleteEdges {s(a, b)}).edgeSet.ncard < G.edgeSet.ncard := by
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  rw [SimpleGraph.edgeSet_deleteEdges]
  refine ⟨Set.diff_subset, fun h => ?_⟩
  have hmem : s(a, b) ∈ G.edgeSet := hab
  exact (h hmem).2 rfl

/-- A graph on at least three vertices all of whose vertex-deleted subgraphs are connected has
no bridge. -/
private lemma r2_deleteEdges_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn3 : 3 ≤ Fintype.card V)
    (h2c : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) (a b : V) (hab : a ≠ b) :
    (G.deleteEdges {s(a, b)}).Connected := by
  have key : ∀ u : V, (u = a ∨ u = b) → ∀ x y : V, x ≠ u → y ≠ u →
      (G.deleteEdges {s(a, b)}).Reachable x y := by
    intro u hu x y hx hy
    let f : G.induce ({u}ᶜ : Set V) →g G.deleteEdges {s(a, b)} :=
      { toFun := Subtype.val
        map_rel' := by
          intro p q hpq
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hpq, ?_⟩
          intro hmem
          have hp : p.1 ≠ u := p.2
          have hq : q.1 ≠ u := q.2
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
          rcases hu with rfl | rfl <;> rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hp h1
          · exact hq h2
          · exact hq h2
          · exact hp h1 }
    exact ((h2c u).preconnected ⟨x, hx⟩ ⟨y, hy⟩).map f
  have hc : ∃ c : V, c ≠ a ∧ c ≠ b := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset V) ⊆ {a, b} := by
      intro x _
      by_cases hx : x = a
      · simp [hx]
      · simp [h x hx]
    have h1 := Finset.card_le_card hsub
    have h2 : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at h1
    omega
  rcases hc with ⟨c, hca, hcb⟩
  have hreach : ∀ x : V, (G.deleteEdges {s(a, b)}).Reachable x c := by
    intro x
    by_cases hx : x = a
    · subst hx
      exact key b (Or.inr rfl) x c hab hcb
    · exact key a (Or.inl rfl) x c hx hca
  exact { preconnected := fun x y => (hreach x).trans (hreach y).symm, nonempty := ⟨a⟩ }

end

theorem main : H1 → H2 → type_of% @WrittenOnTheWallII.GraphConjecture40.conjecture40 := by
  intro h1 h2 α _ _ _ G hconn hn
  rw [conjecture40_iff_nat]
  have hmain : ∀ (n m : ℕ) (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V),
      Fintype.card V = n → H.edgeSet.ncard = m → 1 < Fintype.card V → H.Connected →
      H.pathCoverNumber + H.largestInducedBipartiteSubgraphSize + 1 ≤
        2 * H.largestInducedForestSize := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih_n =>
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih_m =>
      intro V _ _ H hcard hedges hgt1 hHconn
      have ih : ∀ (W : Type) [Fintype W] [DecidableEq W] (K : SimpleGraph W),
          Fintype.card W < Fintype.card V → 1 < Fintype.card W → K.Connected →
          K.pathCoverNumber + K.largestInducedBipartiteSubgraphSize + 1 ≤
            2 * K.largestInducedForestSize := by
        intro W _ _ K hlt
        exact ih_n (Fintype.card W) (hcard ▸ hlt) K.edgeSet.ncard W K rfl rfl
      have ihe : ∀ K : SimpleGraph V, K.edgeSet.ncard < H.edgeSet.ncard → K.Connected →
          K.pathCoverNumber + K.largestInducedBipartiteSubgraphSize + 1 ≤
            2 * K.largestInducedForestSize := by
        intro K hlt hKconn
        exact ih_m K.edgeSet.ncard (hedges ▸ hlt) V K hcard rfl hgt1 hKconn
      by_cases hn2 : Fintype.card V = 2
      · exact card_two_bound H hHconn hn2
      · have hn3 : 3 ≤ Fintype.card V := by omega
        by_cases hsc : ∃ S : Finset V,
            H.pathCoverNumber + S.card ≤
              Nat.card (H.induce (S : Set V)ᶜ).ConnectedComponent
        · rcases hsc with ⟨S, hS⟩
          have hsb := scattering_bound H hHconn hgt1 S
          omega
        · push Not at hsc
          by_cases h2c : ∀ v : V, (H.induce ({v}ᶜ : Set V)).Connected
          · have hdel : ∀ v : V,
                (H.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber +
                  (H.induce ((({v} : Finset V)ᶜ : Finset V) :
                    Set V)).largestInducedBipartiteSubgraphSize + 1 ≤
                2 * (H.induce ((({v} : Finset V)ᶜ : Finset V) :
                    Set V)).largestInducedForestSize := by
              intro v
              have hset : ((({v} : Finset V)ᶜ : Finset V) : Set V) = ({v}ᶜ : Set V) := by
                ext x
                simp
              have hKconn : (H.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).Connected := by
                rw [hset]
                exact h2c v
              have hKcard : Fintype.card ((({v} : Finset V)ᶜ : Finset V) : Set V) =
                  Fintype.card V - 1 := by
                simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_compl,
                  Finset.card_singleton]
              exact ih _ _ (by omega) (by omega) hKconn
            by_cases hD : ∀ R : Finset V, 2 ≤ R.card → R.card < Fintype.card V →
                (H.induce (R : Set V)).Connected →
                (H.induce (R : Set V)).pathCoverNumber +
                    (H.induce (R : Set V)).largestInducedBipartiteSubgraphSize +
                    2 * H.largestInducedForestSize <
                  H.pathCoverNumber + H.largestInducedBipartiteSubgraphSize +
                    2 * (H.induce (R : Set V)).largestInducedForestSize
            swap
            · push Not at hD
              rcases hD with ⟨R, hR2, hRlt, hRconn, hRge⟩
              have hRcard : Fintype.card (R : Set V) = R.card := by
                simp only [Finset.coe_sort_coe, Fintype.card_coe]
              have hRih := ih _ (H.induce (R : Set V)) (by omega) (by omega) hRconn
              omega
            by_cases hfv : ∀ v : V,
                (H.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).largestInducedForestSize =
                  H.largestInducedForestSize
            · by_cases hpb : ∀ v : V,
                  (H.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber +
                    (H.induce ((({v} : Finset V)ᶜ : Finset V) :
                      Set V)).largestInducedBipartiteSubgraphSize <
                  H.pathCoverNumber + H.largestInducedBipartiteSubgraphSize
              · have hC : ∀ v : V,
                    (H.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber +
                      (H.induce ((({v} : Finset V)ᶜ : Finset V) :
                        Set V)).largestInducedBipartiteSubgraphSize + 1 ≤
                    2 * H.largestInducedForestSize := by
                  intro v
                  have h1' := hdel v
                  have h2' := hfv v
                  omega
                by_cases hfe : ∀ a b : V, H.Adj a b →
                    H.largestInducedForestSize <
                      (H.deleteEdges {s(a, b)}).largestInducedForestSize
                · by_cases hbip : H.IsBipartite
                  · have hn4 := two_connected_bipartite_card_ge_four H hn3 h2c hbip
                    have hb := bipartite_size_eq_card H hbip
                    have hpv : ∀ v : V,
                        (H.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber ≤
                          H.pathCoverNumber := by
                      intro v
                      have h1' := hpb v
                      have h2' := r2_bip_le_induce_compl_add_one H v
                      omega
                    have hD1 : ∀ R : Finset V, 2 ≤ R.card → R.card < Fintype.card V →
                        (H.induce (R : Set V)).Connected →
                        (H.induce (R : Set V)).pathCoverNumber + R.card +
                            2 * H.largestInducedForestSize <
                          H.pathCoverNumber + Fintype.card V +
                            2 * (H.induce (R : Set V)).largestInducedForestSize := by
                      intro R hR2 hRlt hRconn
                      have hRbip : (H.induce (R : Set V)).IsBipartite := by
                        rcases hbip with ⟨c⟩
                        exact ⟨c.comp (SimpleGraph.Embedding.induce (R : Set V)).toHom⟩
                      have hbR := bipartite_size_eq_card (H.induce (R : Set V)) hRbip
                      have hRcard : Fintype.card (R : Set V) = R.card := by
                        simp only [Finset.coe_sort_coe, Fintype.card_coe]
                      have h0 := hD R hR2 hRlt hRconn
                      omega
                    rw [hb]
                    exact h1 V H hn4 hHconn h2c hbip hsc hfv hC hpv hfe hD1
                  · by_cases hsub : ∃ B : Finset V,
                      (H.induce (B : Set V)).IsBipartite ∧
                      B.card = H.largestInducedBipartiteSubgraphSize ∧
                      H.pathCoverNumber ≤ (H.induce (B : Set V)).pathCoverNumber
                    · rcases hsub with ⟨B, hBbip, hBcard, hBp⟩
                      exact nonbip_sub_pathCover_reduction H hHconn hgt1 hbip B hBbip hBcard hBp ih
                    · push Not at hsub
                      exact h2 V H hn3 hHconn h2c hbip hsc hsub hfv hC hpb hfe hD
                · push Not at hfe
                  rcases hfe with ⟨a, b, hab, hle⟩
                  exact r2_edge_reduction H _ (SimpleGraph.deleteEdges_le _)
                    (ihe _ (r2_deleteEdges_ncard_lt H a b hab)
                      (r2_deleteEdges_connected H hn3 h2c a b hab.ne)) hle
              · push Not at hpb
                rcases hpb with ⟨v, hv⟩
                exact r2_vertex_reduction H v (hdel v) (Or.inr hv)
            · push Not at hfv
              rcases hfv with ⟨v, hv⟩
              have hle := r2_forest_induce_le H (({v} : Finset V)ᶜ : Finset V)
              exact r2_vertex_reduction H v (hdel v) (Or.inl (by omega))
          · push Not at h2c
            rcases h2c with ⟨v, hv⟩
            by_cases hleaf : ∃ u : V, u ≠ v ∧ ∀ w : V, H.Adj u w → w = v
            · rcases hleaf with ⟨u, huv, hdeg⟩
              exact leaf_reduction H hHconn hn3 u v huv hdeg ih
            · push Not at hleaf
              have hnoleaf : ∀ u : V, u ≠ v → ∃ w : V, w ≠ v ∧ H.Adj u w := by
                intro u huv
                rcases hleaf u huv with ⟨w, hadj, hw⟩
                exact ⟨w, hw, hadj⟩
              exact nontrivial_cut_vertex_reduction H hHconn hn3 v hv hnoleaf ih
  let e := Fintype.equivFin α
  let K := G.map e.toEmbedding
  have eK : G ≃g K := SimpleGraph.Iso.map e G
  have hKconn : K.Connected := eK.connected_iff.mp hconn
  have hKcard : Fintype.card (Fin (Fintype.card α)) = Fintype.card α := Fintype.card_fin _
  obtain ⟨hp, hb, hf⟩ := iso_invariance eK
  rw [hp, hb, hf]
  exact hmain (Fintype.card α) K.edgeSet.ncard (Fin (Fintype.card α)) K hKcard rfl
    (hKcard.symm ▸ hn) hKconn

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2
