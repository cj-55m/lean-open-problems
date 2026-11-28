import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H1_R1
import Mathlib

open SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H1_R1

namespace OMA.Direct189H2

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A vertex whose degree is at most `s` has a vertex at distance at least three, as soon as
the order is at least `2s+2` and the even-distance count is at most `1+s`. -/
lemma exists_far (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ)
    (heven : ∀ x, distEven G x ≤ 1 + s)
    (hn : 2 * s + 2 ≤ Fintype.card V) {x : V}
    (hx : G.degree x ≤ s) : ∃ y, 3 ≤ G.dist x y := by
  by_contra h
  push Not at h
  have h1 := order_from_center (G := G) (u := x) (fun y => by have := h y; omega)
  have h2 := heven x
  omega

lemma far_spec (G : SimpleGraph V) (hc : G.Connected) {x y : V} (h : 3 ≤ G.dist x y) :
    x ≠ y ∧ ¬ G.Adj x y ∧ ∀ z, G.Adj x z → ¬ G.Adj z y := by
  refine ⟨?_, ?_, ?_⟩
  · intro hxy
    rw [hxy, SimpleGraph.dist_self] at h
    omega
  · intro hxy
    rw [dist_eq_one_iff_adj.mpr hxy] at h
    omega
  · intro z hxz hzy
    have htri := hc.dist_triangle (u := x) (v := z) (w := y)
    rw [dist_eq_one_iff_adj.mpr hxz, dist_eq_one_iff_adj.mpr hzy] at htri
    omega

lemma dist_step (G : SimpleGraph V) (hc : G.Connected) {x y : V} {k : ℕ}
    (h : G.dist x y = k + 1) : ∃ a, G.Adj x a ∧ G.dist a y = k := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  rw [h] at hp
  cases p with
  | nil => simp at hp
  | cons hadj q =>
    refine ⟨_, hadj, ?_⟩
    have hq := dist_le q
    simp only [Walk.length_cons] at hp
    have htri := hc.dist_triangle (u := x) (v := _) (w := y)
    rw [dist_eq_one_iff_adj.mpr hadj] at htri
    omega

/-- The case of order exactly `2s+2`. -/
theorem trace_small [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hm2 : G.minDegree = 2)
    (heven : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (heq : Fintype.card V = 2 * G.secondSmallestDegree + 2)
    (v u w : V) (huw : u ≠ w) (hn : G.neighborFinset v = {u,w})
    (hfu : ∃ x, G.dist u x = 3) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  set s := G.secondSmallestDegree with hs
  have neigh (x : V) : G.Adj v x ↔ x = u ∨ x = w := by
    rw [← G.mem_neighborFinset, hn]
    simp
  have hvu : G.Adj v u := (neigh u).mpr (Or.inl rfl)
  have hvw : G.Adj v w := (neigh w).mpr (Or.inr rfl)
  have hdv : G.degree v = 2 := by
    rw [← card_neighborFinset_eq_degree, hn, Finset.card_pair huw]
  have hv : G.degree v = G.minDegree := by rw [hm2, hdv]
  have hlow {x : V} (hx : x ≠ v) : s ≤ G.degree x := high_off_minimum hv hx
  have hfar {x : V} (hx : G.degree x ≤ s) : ∃ y, 3 ≤ G.dist x y :=
    exists_far G s heven (by omega) hx
  apply hamiltonian_of_spanning_path
  by_contra hnopath
  obtain ⟨H, hGH, hH, hsat⟩ := maximal_nontraceable hnopath
  have hGle (x : V) : G.degree x ≤ H.degree x := degree_le_of_le hGH
  have hHlow {x : V} (hx : x ≠ v) : s ≤ H.degree x := (hlow hx).trans (hGle x)
  have huniv {x y : V} (hy : y ≠ v) (hxy : x ≠ y) (hbig : s + 1 ≤ H.degree x) :
      H.Adj x y := by
    by_contra h
    have h1 := hsat x y hxy h
    have h2 := hHlow hy
    omega
  have hsame {x y : V} (hx : H.degree x ≤ s) (hxv : x ≠ v) (h : H.Adj x y) : G.Adj x y := by
    by_contra hg
    have h1 := degree_grows_of_new_edge hGH h hg
    have h2 := hlow hxv
    omega
  have huv : u ≠ v := hvu.ne'
  have hwv : w ≠ v := hvw.ne'
  by_cases hA : ∃ z, z ≠ v ∧ s + 1 ≤ H.degree z
  · -- some vertex gained degree: then everything off `v` is a clique in `H`
    obtain ⟨z, hzv, hz⟩ := hA
    have hubig : s + 1 ≤ H.degree u := by
      by_contra hlt
      have hule : H.degree u ≤ s := by omega
      obtain ⟨x0, hx0⟩ := hfu
      obtain ⟨hne, hnadj, hncom⟩ := far_spec G hc (x := u) (y := x0) (by omega)
      have hx0v : x0 ≠ v := by
        intro h
        exact hnadj (h ▸ hvu.symm)
      have hzu : z ≠ u := by
        intro h
        rw [h] at hz
        omega
      have huz : G.Adj u z := hsame hule huv (huniv huv hzu hz).symm
      by_cases hx0big : s + 1 ≤ H.degree x0
      · exact hnadj (hsame hule huv (huniv huv hne.symm hx0big).symm)
      · have hzx0 : z ≠ x0 := by
          intro h
          rw [h] at hz
          exact hx0big hz
        have hx0z : G.Adj x0 z := hsame (by omega) hx0v (huniv hx0v hzx0 hz).symm
        exact hncom z huz hx0z.symm
    apply hH (path_of_clique_off_vertex (hGH hvu) ?_)
    intro x hx y hy hxy
    by_contra hnxy
    have hxs : H.degree x ≤ s := by
      by_contra h
      exact hnxy (huniv hy hxy (by omega))
    have hxu : x ≠ u := by
      intro h
      rw [h] at hxs
      omega
    have gxu : G.Adj x u := hsame hxs hx (huniv hx (Ne.symm hxu) hubig).symm
    obtain ⟨f, hf⟩ := hfar (x := x) (by have := hGle x; omega)
    obtain ⟨hne, hnadj, hncom⟩ := far_spec G hc hf
    have hfv : f ≠ v := by
      intro h
      exact hncom u gxu (h ▸ hvu.symm)
    by_cases hfbig : s + 1 ≤ H.degree f
    · exact hnadj (hsame hxs hx (huniv hx hne.symm hfbig).symm)
    · have hfu' : f ≠ u := by
        intro h
        rw [h] at hfbig
        exact hfbig hubig
      have gfu : G.Adj f u := hsame (by omega) hfv (huniv hfv (Ne.symm hfu') hubig).symm
      exact hncom u gxu gfu.symm
  · -- every vertex other than `v` has degree exactly `s` in `G`
    push Not at hA
    have hdeg {x : V} (hx : x ≠ v) : G.degree x = s := by
      have h1 := hA x hx
      have h2 := hlow hx
      have h3 := hGle x
      omega
    have cover {x y : V} (hx : x ≠ v) (hy : y ≠ v) (hd : 3 ≤ G.dist x y) (t : V) :
        (t = x ∨ G.Adj x t) ∨ (t = y ∨ G.Adj y t) := by
      obtain ⟨hne, hnadj, hncom⟩ := far_spec G hc hd
      have hdisj : Disjoint (insert x (G.neighborFinset x)) (insert y (G.neighborFinset y)) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_insert, mem_neighborFinset] at ha hb
        rcases ha with ha | ha
        · rcases hb with hb | hb
          · exact hne (ha.symm.trans hb)
          · rw [ha] at hb
            exact hnadj hb.symm
        · rcases hb with hb | hb
          · rw [hb] at ha
            exact hnadj ha
          · exact hncom a ha hb.symm
      have hcard : (insert x (G.neighborFinset x) ∪ insert y (G.neighborFinset y)).card
          = Fintype.card V := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem (by simp),
          Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree,
          card_neighborFinset_eq_degree, hdeg hx, hdeg hy, heq]
        ring
      have huni := Finset.eq_univ_of_card _ hcard
      have ht : t ∈ insert x (G.neighborFinset x) ∪ insert y (G.neighborFinset y) := by
        rw [huni]
        exact Finset.mem_univ t
      simpa [Finset.mem_union, Finset.mem_insert, mem_neighborFinset] using ht
    have key : ∀ p q : V, G.Adj v p → (∀ x, G.Adj v x → x = p ∨ x = q) →
        ∀ b, G.Adj p b → b ≠ v → b ≠ q → 3 ≤ G.dist b q := by
      intro p q hvp hpq b hpb hbv hbq
      obtain ⟨y, hy⟩ := hfar (x := b) (by rw [hdeg hbv])
      obtain ⟨hne, hnadj, hncom⟩ := far_spec G hc hy
      have hyv : y ≠ v := by
        intro h
        exact hncom p hpb.symm (h ▸ hvp.symm)
      rcases cover hbv hyv hy v with (h | h) | (h | h)
      · exact absurd h.symm hbv
      · rcases hpq b h.symm with hb | hb
        · exact absurd hb.symm hpb.ne
        · exact absurd hb hbq
      · exact absurd h.symm hyv
      · rcases hpq y h.symm with hyp | hyq
        · exact absurd (hyp ▸ hpb.symm) hnadj
        · exact hyq ▸ hy
    have keyu := key u w hvu (fun x hx => (neigh x).mp hx)
    have keyw := key w u hvw (fun x hx => ((neigh x).mp hx).symm)
    obtain ⟨x0, hx0⟩ := hfu
    obtain ⟨hne0, hnadj0, hncom0⟩ := far_spec G hc (x := u) (y := x0) (by omega)
    have hnuw : ¬ G.Adj u w := by
      intro hadj
      have hS : ∀ a b : V, (a = u ∨ a = v ∨ a = w) → G.Adj a b → (b = u ∨ b = v ∨ b = w) := by
        intro a b ha hab
        by_contra hb
        push Not at hb
        obtain ⟨hbu, hbv, hbw⟩ := hb
        rcases ha with ha | ha | ha
        · rw [ha] at hab
          exact (far_spec G hc (keyu b hab hbv hbw)).2.2 u hab.symm hadj
        · rw [ha] at hab
          rcases (neigh b).mp hab with h | h
          · exact hbu h
          · exact hbw h
        · rw [ha] at hab
          exact (far_spec G hc (keyw b hab hbv hbu)).2.2 w hab.symm hadj.symm
      obtain ⟨a, hua, hda⟩ := dist_step G hc (k := 2) hx0
      obtain ⟨a', haa', hda'⟩ := dist_step G hc (k := 1) hda
      have ha'x0 : G.Adj a' x0 := dist_eq_one_iff_adj.mp hda'
      have h1 := hS u a (Or.inl rfl) hua
      have h2 := hS a a' h1 haa'
      have h3 := hS a' x0 h2 ha'x0
      rcases h3 with h | h | h
      · exact hne0 h.symm
      · exact hnadj0 (h ▸ hvu.symm)
      · exact hnadj0 (h ▸ hadj)
    have hs2 : 2 ≤ s := by
      have h1 := G.minDegree_le_degree u
      have h2 := hdeg huv
      omega
    obtain ⟨b, hbmem, hbv⟩ := Finset.exists_mem_ne
      (s := G.neighborFinset u) (by rw [card_neighborFinset_eq_degree, hdeg huv]; omega) v
    obtain ⟨b', hb'mem, hb'v⟩ := Finset.exists_mem_ne
      (s := G.neighborFinset w) (by rw [card_neighborFinset_eq_degree, hdeg hwv]; omega) v
    rw [mem_neighborFinset] at hbmem hb'mem
    -- a vertex outside both closed neighbourhoods
    obtain ⟨t, ht⟩ : ∃ t, t ∉ insert u (G.neighborFinset u) ∪ insert w (G.neighborFinset w) := by
      by_contra hall
      push Not at hall
      have huni : insert u (G.neighborFinset u) ∪ insert w (G.neighborFinset w) = Finset.univ :=
        Finset.eq_univ_of_forall hall
      have hc1 := Finset.card_union_add_card_inter (insert u (G.neighborFinset u))
        (insert w (G.neighborFinset w))
      have hvin : v ∈ insert u (G.neighborFinset u) ∩ insert w (G.neighborFinset w) := by
        simp [hvu.symm, hvw.symm]
      have hpos : 0 < (insert u (G.neighborFinset u) ∩ insert w (G.neighborFinset w)).card :=
        Finset.card_pos.mpr ⟨v, hvin⟩
      rw [huni, Finset.card_univ, Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree, hdeg huv, hdeg hwv] at hc1
      omega
    simp only [Finset.mem_union, Finset.mem_insert, mem_neighborFinset, not_or] at ht
    obtain ⟨⟨htu, hntu⟩, ⟨htw, hntw⟩⟩ := ht
    have htv : t ≠ v := by
      intro h
      exact hntu (h ▸ hvu.symm)
    have hbt : ∀ c, G.Adj u c → c ≠ v → G.Adj c t := by
      intro c huc hcv
      have hcw : c ≠ w := by
        intro h
        exact hnuw (h ▸ huc)
      rcases cover hcv hwv (keyu c huc hcv hcw) t with (h | h) | (h | h)
      · exact absurd (h ▸ huc) hntu
      · exact h
      · exact absurd h htw
      · exact absurd h hntw
    have hbt' : ∀ c, G.Adj w c → c ≠ v → G.Adj c t := by
      intro c hwc hcv
      have hcu : c ≠ u := by
        intro h
        exact hnuw (h ▸ hwc).symm
      rcases cover hcv huv (keyw c hwc hcv hcu) t with (h | h) | (h | h)
      · exact absurd (h ▸ hwc) hntw
      · exact h
      · exact absurd h htu
      · exact absurd h hntu
    have hnocommon : ∀ c, G.Adj u c → G.Adj w c → c ≠ v → False := by
      intro c huc hwc hcv
      have hcw : c ≠ w := hwc.ne'
      exact (far_spec G hc (keyu c huc hcv hcw)).2.1 hwc.symm
    have hsle : s ≤ 2 := by
      have hsub : (G.neighborFinset u).erase v ∪ (G.neighborFinset w).erase v ⊆
          G.neighborFinset t := by
        intro c hcm
        rw [mem_neighborFinset]
        rcases Finset.mem_union.mp hcm with h | h
        · obtain ⟨hcv, hcu⟩ := Finset.mem_erase.mp h
          exact (hbt c ((G.mem_neighborFinset u c).mp hcu) hcv).symm
        · obtain ⟨hcv, hcw⟩ := Finset.mem_erase.mp h
          exact (hbt' c ((G.mem_neighborFinset w c).mp hcw) hcv).symm
      have hdis : Disjoint ((G.neighborFinset u).erase v) ((G.neighborFinset w).erase v) := by
        rw [Finset.disjoint_left]
        intro c h1 h2
        obtain ⟨hcv, hcu⟩ := Finset.mem_erase.mp h1
        obtain ⟨-, hcw⟩ := Finset.mem_erase.mp h2
        exact hnocommon c ((G.mem_neighborFinset u c).mp hcu) ((G.mem_neighborFinset w c).mp hcw) hcv
      have hcc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdis,
        Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr hvu.symm),
        Finset.card_erase_of_mem ((G.mem_neighborFinset w v).mpr hvw.symm),
        card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree, hdeg huv, hdeg hwv, hdeg htv] at hcc
      omega
    have hs_eq : s = 2 := by omega
    have hbw : b ≠ w := by
      intro h
      exact hnuw (h ▸ hbmem)
    have hb'u : b' ≠ u := by
      intro h
      exact hnuw (h ▸ hb'mem).symm
    have hbb' : b ≠ b' := by
      intro h
      exact hnocommon b hbmem (h ▸ hb'mem) hbv
    have hbtadj : G.Adj b t := hbt b hbmem hbv
    have hbu : b ≠ u := hbmem.ne'
    have hb'w : b' ≠ w := hb'mem.ne'
    have hb't : b' ≠ t := by
      intro h
      exact hntw (h ▸ hb'mem)
    have hbt_ne : b ≠ t := hbtadj.ne
    apply hnopath
    refine ⟨[b', w, v, u, b, t], ?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      refine ⟨⟨hb'w, hb'v, hb'u, Ne.symm hbb', hb't⟩, ⟨hwv, Ne.symm huw, Ne.symm hbw, Ne.symm htw⟩,
        ⟨Ne.symm huv, Ne.symm hbv, Ne.symm htv⟩, ⟨Ne.symm hbu, Ne.symm htu⟩, hbt_ne⟩
    · have hnd : ([b', w, v, u, b, t] : List V).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true]
        refine ⟨⟨hb'w, hb'v, hb'u, Ne.symm hbb', hb't⟩,
          ⟨hwv, Ne.symm huw, Ne.symm hbw, Ne.symm htw⟩,
          ⟨Ne.symm huv, Ne.symm hbv, Ne.symm htv⟩, ⟨Ne.symm hbu, Ne.symm htu⟩, hbt_ne⟩
      have hl : ([b', w, v, u, b, t] : List V).toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup hnd, heq, hs_eq]
        rfl
      intro x
      exact List.mem_toFinset.mp (hl ▸ Finset.mem_univ x)
    · refine List.isChain_cons_cons.mpr ⟨hb'mem.symm, List.isChain_cons_cons.mpr ⟨hvw.symm,
        List.isChain_cons_cons.mpr ⟨hvu, List.isChain_cons_cons.mpr ⟨hbmem,
        List.isChain_cons_cons.mpr ⟨hbtadj, List.isChain_singleton _⟩⟩⟩⟩⟩

/-- Residual: order at least `2s+3`. -/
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

theorem reduce : H2b → H2 := by
  intro hb V _ _ _ G _ hc hd hm2 heven hhall htri hlo hhi v u w huw hn hfu hfw
  by_cases heq : Fintype.card V = 2 * G.secondSmallestDegree + 2
  · exact trace_small G hc hm2 heven heq v u w huw hn hfu
  · exact hb G hc hd hm2 heven hhall htri (by omega) hhi v u w huw hn hfu hfw

end OMA.Direct189H2
