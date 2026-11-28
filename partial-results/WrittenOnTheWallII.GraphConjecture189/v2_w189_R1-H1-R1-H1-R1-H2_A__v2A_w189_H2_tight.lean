import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H1_R1
import Mathlib

open SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H1_R1

namespace OMA.Tight189H2

/-- Residual B: order at least `2s+3`, `u ~ w`, both degrees in `{s, s+1}`. -/
def H2b : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.diam = 3 → G.minDegree = 2 →
    (∀ x, distEven G x ≤ 1 + G.secondSmallestDegree) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) →
      I.card ≤ (Finset.univ.filter (fun x => ∃ a ∈ I, G.Adj a x)).card) →
    2 * G.secondSmallestDegree + 3 ≤ Fintype.card V →
    Fintype.card V ≤ 3 * (G.secondSmallestDegree + 1) →
    ∀ v u w : V, u ≠ w → G.neighborFinset v = {u,w} →
      (∃ x, G.dist u x = 3) → (∃ x, G.dist w x = 3) → G.Adj u w →
      G.secondSmallestDegree ≤ G.degree u → G.degree u ≤ G.secondSmallestDegree + 1 →
      G.secondSmallestDegree ≤ G.degree w → G.degree w ≤ G.secondSmallestDegree + 1 →
      ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- Residual C: order at least `2s+3`, `u` and `w` not adjacent, both of degree exactly `s`. -/
def H2c : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.diam = 3 → G.minDegree = 2 →
    (∀ x, distEven G x ≤ 1 + G.secondSmallestDegree) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) →
      I.card ≤ (Finset.univ.filter (fun x => ∃ a ∈ I, G.Adj a x)).card) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) →
    2 * G.secondSmallestDegree + 3 ≤ Fintype.card V →
    Fintype.card V ≤ 3 * (G.secondSmallestDegree + 1) →
    ∀ v u w : V, u ≠ w → G.neighborFinset v = {u,w} →
      (∃ x, G.dist u x = 3) → (∃ x, G.dist w x = 3) → ¬ G.Adj u w →
      G.degree u = G.secondSmallestDegree → G.degree w = G.secondSmallestDegree →
      ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- A vertex at distance 3 from `u` yields a vertex at even distance from `v` not adjacent to `u`. -/
theorem far_witness {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hc : G.Connected) (hd : G.diam = 3)
    {v u : V} (hu : G.Adj v u) (hfar : ∃ x, G.dist u x = 3) :
    ∃ y, Even (G.dist v y) ∧ ¬ G.Adj u y := by
  classical
  let _ : Nonempty V := ⟨v⟩
  obtain ⟨x, hx⟩ := hfar
  have hle := G.dist_le_diam (u := v) (v := x) (G.connected_iff_ediam_ne_top.mp hc)
  have htri := hc.dist_triangle (u := u) (v := v) (w := x)
  rw [dist_eq_one_iff_adj.mpr hu.symm] at htri
  have hnadj : ¬ G.Adj u x := by
    intro h
    rw [dist_eq_one_iff_adj.mpr h] at hx
    omega
  by_cases h2 : G.dist v x = 2
  · exact ⟨x, by rw [h2]; decide, hnadj⟩
  have h3 : G.dist v x = 3 := by omega
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v x
  rw [h3] at hp
  cases p with
  | nil => simp at hp
  | cons h1 q =>
    cases q with
    | nil => simp at hp
    | cons h2' r =>
      cases r with
      | nil => simp at hp
      | cons h3' t =>
        cases t with
        | cons h4 t' => simp at hp
        | nil =>
          rename_i y1 y2
          have hup : G.dist v y2 ≤ 2 := by
            have := dist_le ((Walk.nil : G.Walk y2 y2).cons h2' |>.cons h1)
            simpa using this
          have hlow := hc.dist_triangle (u := v) (v := y2) (w := x)
          rw [dist_eq_one_iff_adj.mpr h3'] at hlow
          refine ⟨y2, ?_, ?_⟩
          · have : G.dist v y2 = 2 := by omega
            rw [this]; decide
          · intro h
            have ht := hc.dist_triangle (u := u) (v := y2) (w := x)
            rw [dist_eq_one_iff_adj.mpr h, dist_eq_one_iff_adj.mpr h3'] at ht
            omega

/-- Sharpened degree bound for a neighbour `u` of the degree-2 vertex with eccentricity 3. -/
theorem degree_le_of_far {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hd : G.diam = 3)
    {v u w : V} (hu : G.Adj v u) (hneigh : ∀ x, G.Adj v x → x = u ∨ x = w)
    (s : ℕ) (hev : distEven G v ≤ s + 1) (hfar : ∃ x, G.dist u x = 3) :
    G.degree u ≤ s + (if G.Adj u w then 1 else 0) := by
  classical
  let E := Finset.univ.filter fun x => Even (G.dist v x)
  have hE : E.card ≤ s + 1 := hev
  have hout {x : V} (hadj : G.Adj u x) (hnot : x ∉ E) : x = w := by
    have htri := hc.dist_triangle (u := v) (v := u) (w := x)
    rw [dist_eq_one_iff_adj.mpr hu, dist_eq_one_iff_adj.mpr hadj] at htri
    have hodd : ¬ Even (G.dist v x) := by simpa [E] using hnot
    rw [Nat.even_iff] at hodd
    have hvx : G.Adj v x := dist_eq_one_iff_adj.mp (by omega)
    exact (hneigh x hvx).resolve_left hadj.ne.symm
  obtain ⟨y, hye, hyu⟩ := far_witness G hc hd hu hfar
  have hyE : y ∈ E := by simpa [E] using hye
  have hcardE := Finset.card_erase_of_mem hyE
  have hEpos : 0 < E.card := Finset.card_pos.mpr ⟨y, hyE⟩
  rw [← card_neighborFinset_eq_degree]
  by_cases huw : G.Adj u w
  · rw [if_pos huw]
    have hsub : G.neighborFinset u ⊆ insert w (E.erase y) := by
      intro x hx
      have hadj : G.Adj u x := (G.mem_neighborFinset u x).mp hx
      by_cases he : x ∈ E
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hyu (h ▸ hadj), he⟩)
      · exact Finset.mem_insert.mpr (Or.inl (hout hadj he))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le w (E.erase y)
    omega
  · rw [if_neg huw]
    have hsub : G.neighborFinset u ⊆ E.erase y := by
      intro x hx
      have hadj : G.Adj u x := (G.mem_neighborFinset u x).mp hx
      by_cases he : x ∈ E
      · exact Finset.mem_erase.mpr ⟨fun h => hyu (h ▸ hadj), he⟩
      · exact (huw (hout hadj he ▸ hadj)).elim
    have h1 := Finset.card_le_card hsub
    omega

/-- Both-sided degree information for a neighbour of the degree-2 vertex. -/
theorem degree_window {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hd : G.diam = 3)
    (hm2 : G.minDegree = 2)
    (heven : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (v u w : V) (huw : u ≠ w) (hn : G.neighborFinset v = {u,w})
    (hfar : ∃ x, G.dist u x = 3) :
    G.Adj v u ∧ G.minDegree = G.degree v ∧ G.secondSmallestDegree ≤ G.degree u ∧
      G.degree u ≤ G.secondSmallestDegree + (if G.Adj u w then 1 else 0) := by
  classical
  have neigh (x : V) : G.Adj v x ↔ x = u ∨ x = w := by
    rw [← G.mem_neighborFinset, hn]
    simp
  have hu := (neigh u).mpr (Or.inl rfl)
  have hdv : G.degree v = 2 := by
    rw [← card_neighborFinset_eq_degree, hn, Finset.card_pair huw]
  have hv : G.minDegree = G.degree v := by rw [hm2, hdv]
  exact ⟨hu, hv, high_off_minimum hv.symm hu.ne.symm,
    degree_le_of_far G hc hd hu (fun x => (neigh x).mp) G.secondSmallestDegree
      (by simpa [Nat.add_comm] using heven v) hfar⟩

/-- No graph of order `2s+2` satisfying the even-distance bound has all vertices other than
the degree-2 vertex `v` of degree exactly `s`. -/
theorem no_regular {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hd : G.diam = 3)
    (s : ℕ) (heven : ∀ x, distEven G x ≤ 1 + s)
    (htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)
    (hcard : Fintype.card V = 2 * s + 2)
    (v u w : V) (neigh : ∀ x, G.Adj v x ↔ x = u ∨ x = w)
    (hvdeg : G.degree v = 2) (hs2 : 2 ≤ s)
    (hreg : ∀ x, x ≠ v → G.degree x = s) : False := by
  classical
  have hu : G.Adj v u := (neigh u).mpr (Or.inl rfl)
  have hw : G.Adj v w := (neigh w).mpr (Or.inr rfl)
  have hdiam (x y : V) : G.dist x y ≤ 3 := by
    have := G.dist_le_diam (u := x) (v := y) (G.connected_iff_ediam_ne_top.mp hc)
    omega
  have two {x m y : V} (h1 : G.Adj x m) (h2 : G.Adj m y) : G.dist x y ≤ 2 := by
    have h := hc.dist_triangle (u := x) (v := m) (w := y)
    rw [dist_eq_one_iff_adj.mpr h1, dist_eq_one_iff_adj.mpr h2] at h
    exact h
  by_cases hs3 : 3 ≤ s
  · have far : ∀ x, x ≠ v → ∃ y, G.dist x y = 3 := by
      intro x hx
      by_contra h
      push Not at h
      have hall : ∀ y, G.dist x y ≤ 2 := fun y => by
        have := hdiam x y
        have := h y
        omega
      have h1 := order_from_center hall
      have h2 := heven x
      have h3 := hreg x hx
      omega
    have cover : ∀ x y, x ≠ v → y ≠ v → G.dist x y = 3 →
        ∀ z, (z = x ∨ G.Adj x z) ∨ (z = y ∨ G.Adj y z) := by
      intro x y hx hy hxy z
      by_contra hz
      push Not at hz
      obtain ⟨⟨hzx, hxz⟩, hzy, hyz⟩ := hz
      have hxy' : x ≠ y := by
        rintro rfl
        simp at hxy
      have hnadj : ¬ G.Adj x y := fun h => by
        rw [dist_eq_one_iff_adj.mpr h] at hxy
        omega
      have hcommon : ∀ t, G.Adj x t → ¬ G.Adj y t := fun t h1 h2 => by
        have := two h1 h2.symm
        omega
      let P := insert x (G.neighborFinset x)
      let Q := insert y (G.neighborFinset y)
      have hP : P.card = s + 1 := by
        rw [Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, hreg x hx]
      have hQ : Q.card = s + 1 := by
        rw [Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, hreg y hy]
      have hdis : Disjoint P Q := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [P, Q, Finset.mem_insert, mem_neighborFinset] at ht1 ht2
        rcases ht1 with h1 | h1
        · rcases ht2 with h2 | h2
          · exact hxy' (h1.symm.trans h2)
          · exact hnadj (h1 ▸ h2).symm
        · rcases ht2 with h2 | h2
          · exact hnadj (h2 ▸ h1)
          · exact hcommon t h1 h2
      have hzPQ : z ∉ P ∪ Q := by
        simp only [P, Q, Finset.mem_union, Finset.mem_insert, mem_neighborFinset]
        tauto
      have hc1 := Finset.card_le_univ (insert z (P ∪ Q))
      rw [Finset.card_insert_of_notMem hzPQ, Finset.card_union_of_disjoint hdis, hP, hQ,
        hcard] at hc1
      omega
    have key : ∀ u w : V, (∀ x, G.Adj v x ↔ x = u ∨ x = w) →
        ¬ G.Adj u w ∧ ∀ a, G.Adj u a → a ≠ v →
          G.dist a w = 3 ∧ ∀ z, (z = a ∨ G.Adj a z) ∨ (z = w ∨ G.Adj w z) := by
      intro u w neigh
      have hu : G.Adj v u := (neigh u).mpr (Or.inl rfl)
      have hw : G.Adj v w := (neigh w).mpr (Or.inr rfl)
      have hwv : w ≠ v := hw.ne'
      have base : ∀ a, G.Adj u a → a ≠ v → a ≠ w → G.dist a w = 3 := by
        intro a hua hav haw
        obtain ⟨y, hy⟩ := far a hav
        have hyv : y ≠ v := by
          rintro rfl
          have := two hua.symm hu.symm
          omega
        have hau : a ≠ u := hua.ne'
        rcases cover a y hav hyv hy v with (h | h) | (h | h)
        · exact (hav h.symm).elim
        · rcases (neigh a).mp h.symm with h' | h'
          · exact (hau h').elim
          · exact (haw h').elim
        · exact (hyv h.symm).elim
        · rcases (neigh y).mp h.symm with h' | h'
          · rw [h', dist_eq_one_iff_adj.mpr hua.symm] at hy
            omega
          · rw [h'] at hy
            exact hy
      have hdu : G.degree u = s := hreg u hu.ne'
      obtain ⟨a0, ha0, ha0n⟩ : ∃ a ∈ G.neighborFinset u, a ∉ ({v, w} : Finset V) := by
        apply Finset.exists_mem_notMem_of_card_lt_card
        rw [card_neighborFinset_eq_degree, hdu]
        have := Finset.card_le_two (a := v) (b := w)
        omega
      have ha0u : G.Adj u a0 := (G.mem_neighborFinset u a0).mp ha0
      have ha0v : a0 ≠ v := fun h => ha0n (by simp [h])
      have ha0w : a0 ≠ w := fun h => ha0n (by simp [h])
      have hnuw : ¬ G.Adj u w := by
        intro h
        have h1 := base a0 ha0u ha0v ha0w
        have h2 := two ha0u.symm h
        omega
      refine ⟨hnuw, fun a hua hav => ?_⟩
      have haw : a ≠ w := by
        rintro rfl
        exact hnuw hua
      have hd3 := base a hua hav haw
      exact ⟨hd3, cover a w hav hwv hd3⟩
    have neigh' : ∀ x, G.Adj v x ↔ x = w ∨ x = u := fun x => by
      rw [neigh x]
      exact or_comm
    obtain ⟨hnuw, hA⟩ := key u w neigh
    obtain ⟨-, hB⟩ := key w u neigh'
    let P := insert u (G.neighborFinset u)
    let Q := insert w (G.neighborFinset w)
    obtain ⟨z, hz⟩ : ∃ z, z ∉ P ∪ Q := by
      by_contra h
      push Not at h
      have huniv : P ∪ Q = Finset.univ := Finset.eq_univ_of_forall h
      have hvP : v ∈ P ∩ Q := by simp [P, Q, hu.symm, hw.symm]
      have hpos : 0 < (P ∩ Q).card := Finset.card_pos.mpr ⟨v, hvP⟩
      have hsum := Finset.card_union_add_card_inter P Q
      have hP : P.card = s + 1 := by
        rw [Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree,
          hreg u hu.ne']
      have hQ : Q.card = s + 1 := by
        rw [Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree,
          hreg w hw.ne']
      rw [huniv, Finset.card_univ, hcard, hP, hQ] at hsum
      omega
    simp only [P, Q, Finset.mem_union, Finset.mem_insert, mem_neighborFinset, not_or] at hz
    obtain ⟨⟨hzu, hnuz⟩, hzw, hnwz⟩ := hz
    have hzv : z ≠ v := by
      rintro rfl
      exact hnuz hu.symm
    have hsubA : (G.neighborFinset u).erase v ⊆ G.neighborFinset z := by
      intro a ha
      rw [Finset.mem_erase, mem_neighborFinset] at ha
      rw [mem_neighborFinset]
      rcases (hA a ha.2 ha.1).2 z with (h | h) | (h | h)
      · exact (hnuz (by rw [h]; exact ha.2)).elim
      · exact h.symm
      · exact (hzw h).elim
      · exact (hnwz h).elim
    have hsubB : (G.neighborFinset w).erase v ⊆ G.neighborFinset z := by
      intro b hb
      rw [Finset.mem_erase, mem_neighborFinset] at hb
      rw [mem_neighborFinset]
      rcases (hB b hb.2 hb.1).2 z with (h | h) | (h | h)
      · exact (hnwz (by rw [h]; exact hb.2)).elim
      · exact h.symm
      · exact (hzu h).elim
      · exact (hnuz h).elim
    have hdis : Disjoint ((G.neighborFinset u).erase v) ((G.neighborFinset w).erase v) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_erase, mem_neighborFinset] at ht1 ht2
      have h3 := (hA t ht1.2 ht1.1).1
      rw [dist_eq_one_iff_adj.mpr ht2.2.symm] at h3
      omega
    have hcu := Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr hu.symm)
    have hcw := Finset.card_erase_of_mem ((G.mem_neighborFinset w v).mpr hw.symm)
    rw [card_neighborFinset_eq_degree, hreg u hu.ne'] at hcu
    rw [card_neighborFinset_eq_degree, hreg w hw.ne'] at hcw
    have hle := Finset.card_le_card (Finset.union_subset hsubA hsubB)
    rw [Finset.card_union_of_disjoint hdis, hcu, hcw, card_neighborFinset_eq_degree,
      hreg z hzv] at hle
    omega
  · have hs : s = 2 := by omega
    have hdeg : ∀ x, G.degree x = 2 := fun x => by
      by_cases hx : x = v
      · rw [hx, hvdeg]
      · rw [hreg x hx, hs]
    have closed : ∀ p q r x : V, G.Adj p q → G.Adj p r → q ≠ r → G.Adj p x →
        x = q ∨ x = r := by
      intro p q r x hq hr hqr hx
      by_contra h
      push Not at h
      have hsub : ({q, r, x} : Finset V) ⊆ G.neighborFinset p := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rw [mem_neighborFinset]
        rcases ht with rfl | rfl | rfl <;> assumption
      have hc3 : ({q, r, x} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hqr, h.1.symm]), Finset.card_pair h.2.symm]
      have := Finset.card_le_card hsub
      rw [hc3, card_neighborFinset_eq_degree, hdeg p] at this
      omega
    obtain ⟨a, b, c, hab, hbc, hac⟩ := htri
    let T : Finset V := {a, b, c}
    obtain ⟨z, hz⟩ : ∃ z, z ∉ T := by
      by_contra h
      push Not at h
      have huniv : T = Finset.univ := Finset.eq_univ_of_forall h
      have h3 : T.card ≤ 3 := Finset.card_le_three
      rw [huniv, Finset.card_univ, hcard] at h3
      omega
    obtain ⟨p⟩ := hc.preconnected a z
    obtain ⟨d, -, hf1, hf2⟩ := p.exists_boundary_dart (T : Set V) (by simp [T])
      (by simpa using hz)
    have hadj := d.adj
    have hf1' : d.fst = a ∨ d.fst = b ∨ d.fst = c := by simpa [T] using hf1
    rcases hf1' with h | h | h
    · rw [h] at hadj
      rcases closed a b c d.snd hab hac hbc.ne hadj with h' | h'
      · exact hf2 (by simp [T, h'])
      · exact hf2 (by simp [T, h'])
    · rw [h] at hadj
      rcases closed b a c d.snd hab.symm hbc hac.ne hadj with h' | h'
      · exact hf2 (by simp [T, h'])
      · exact hf2 (by simp [T, h'])
    · rw [h] at hadj
      rcases closed c a b d.snd hac.symm hbc.symm hab.ne hadj with h' | h'
      · exact hf2 (by simp [T, h'])
      · exact hf2 (by simp [T, h'])

/-- The whole slice `|V| = 2s+2` of `H2`: no degree assumption on `u`, `w` is needed, and only
`u` has to have eccentricity three. -/
theorem tight_case {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hd : G.diam = 3)
    (hm2 : G.minDegree = 2)
    (heven : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree)
    (htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)
    (hcard : Fintype.card V = 2 * G.secondSmallestDegree + 2)
    (v u w : V) (huw : u ≠ w) (hn : G.neighborFinset v = {u,w})
    (hfu : ∃ x, G.dist u x = 3) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  set s := G.secondSmallestDegree with hs
  have neigh (x : V) : G.Adj v x ↔ x = u ∨ x = w := by
    rw [← G.mem_neighborFinset, hn]
    simp
  have hu : G.Adj v u := (neigh u).mpr (Or.inl rfl)
  have hvdeg : G.degree v = 2 := by
    rw [← card_neighborFinset_eq_degree, hn, Finset.card_pair huw]
  have hv : G.degree v = G.minDegree := by rw [hm2, hvdeg]
  have hlow {x : V} (hx : x ≠ v) : s ≤ G.degree x := high_off_minimum hv hx
  have hdu1 : G.degree u ≤ s + 1 := by
    have h := degree_le_of_far G hc hd hu (fun x => (neigh x).mp) s
      (by simpa [Nat.add_comm] using heven v) hfu
    split_ifs at h <;> omega
  apply hamiltonian_of_spanning_path
  by_contra hno
  obtain ⟨H, hGH, hH, hsat⟩ := maximal_nontraceable hno
  have hhigh {x : V} (hx : x ≠ v) : s ≤ H.degree x := (hlow hx).trans (degree_le_of_le hGH)
  have hadj {x y : V} (hxy : x ≠ y) (h : 2 * s + 1 ≤ H.degree x + H.degree y) : H.Adj x y := by
    by_contra h'
    have := hsat x y hxy h'
    omega
  have hsub {x : V} (h : H.degree x ≤ G.degree x) {y : V} (hy : H.Adj x y) : G.Adj x y := by
    by_contra h'
    have := degree_grows_of_new_edge hGH hy h'
    omega
  by_cases hK : ∃ c, c ≠ v ∧ s + 1 ≤ H.degree c
  · obtain ⟨c, hcv, hcdeg⟩ := hK
    have hbigu : s + 1 ≤ H.degree u := by
      by_contra hsmall
      have hule : H.degree u ≤ G.degree u := by
        have := hlow hu.ne'
        omega
      obtain ⟨y, hy⟩ := hfu
      have hcu : c ≠ u := by
        rintro rfl
        exact hsmall hcdeg
      have hGuc : G.Adj u c := hsub hule (hadj hcu.symm (by have := hhigh hu.ne'; omega))
      have hyu : y ≠ u := by
        rintro rfl
        simp at hy
      have hyv : y ≠ v := by
        rintro rfl
        rw [dist_eq_one_iff_adj.mpr hu.symm] at hy
        omega
      have hyc : y ≠ c := by
        rintro rfl
        rw [dist_eq_one_iff_adj.mpr hGuc] at hy
        omega
      by_cases hybig : s + 1 ≤ H.degree y
      · have hGuy : G.Adj u y := hsub hule (hadj hyu.symm (by have := hhigh hu.ne'; omega))
        rw [dist_eq_one_iff_adj.mpr hGuy] at hy
        omega
      · have hyle : H.degree y ≤ G.degree y := by
          have := hlow hyv
          omega
        have hGyc : G.Adj y c := hsub hyle (hadj hyc (by have := hhigh hyv; omega))
        have htri' := hc.dist_triangle (u := u) (v := c) (w := y)
        rw [dist_eq_one_iff_adj.mpr hGuc, dist_eq_one_iff_adj.mpr hGyc.symm] at htri'
        omega
    have hall : ∀ x, x ≠ v → s + 1 ≤ H.degree x := by
      intro x hxv
      by_contra hsmall
      have hxle : H.degree x ≤ G.degree x := by
        have := hlow hxv
        omega
      have hxs : G.degree x ≤ s := (degree_le_of_le hGH).trans (by omega)
      let Ks := Finset.univ.filter (fun y : V => y ≠ v ∧ s + 1 ≤ H.degree y)
      let Ss := Finset.univ.filter (fun y : V => y ≠ v ∧ ¬ s + 1 ≤ H.degree y)
      have hKs : Ks ⊆ G.neighborFinset x := by
        intro y hy
        simp only [Ks, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rw [mem_neighborFinset]
        have hxy : x ≠ y := by
          rintro rfl
          exact hsmall hy.2
        exact hsub hxle (hadj hxy (by have := hhigh hxv; omega))
      have hSs : Ss ⊆ (G.neighborFinset u).erase v := by
        intro y hy
        simp only [Ss, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rw [Finset.mem_erase, mem_neighborFinset]
        have hyu : y ≠ u := by
          rintro rfl
          exact hy.2 hbigu
        have hyle : H.degree y ≤ G.degree y := by
          have := hlow hy.1
          omega
        exact ⟨hy.1, (hsub hyle (hadj hyu (by have := hhigh hy.1; omega))).symm⟩
      have hcov : (Finset.univ : Finset V) ⊆ insert v (Ks ∪ Ss) := by
        intro y _
        simp only [Ks, Ss, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        tauto
      have h1 := Finset.card_le_card hcov
      have h2 := Finset.card_insert_le v (Ks ∪ Ss)
      have h3 := Finset.card_union_le Ks Ss
      have h4 := Finset.card_le_card hKs
      have h5 := Finset.card_le_card hSs
      rw [card_neighborFinset_eq_degree] at h4
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr hu.symm),
        card_neighborFinset_eq_degree] at h5
      rw [Finset.card_univ, hcard] at h1
      omega
    exact hH (path_of_clique_off_vertex (hGH hu) (fun x hx y hy hxy =>
      hadj hxy (by have := hall x hx; have := hall y hy; omega)))
  · push Not at hK
    have hreg : ∀ x, x ≠ v → G.degree x = s := by
      intro x hx
      have h1 := hK x hx
      have h2 := hlow hx
      have h3 : G.degree x ≤ H.degree x := degree_le_of_le hGH
      omega
    have hs2 : 2 ≤ s := by
      have h1 := hreg u hu.ne'
      have h2 := G.minDegree_le_degree u
      omega
    exact no_regular G hc hd s heven htri hcard v u w neigh hvdeg hs2 hreg

/-- `H2` follows from the two residual cases of order at least `2s+3`. -/
theorem split : H2b → H2c → H2 := by
  classical
  intro hb hcc V _ _ _ G _ hc hd hm2 heven hhall htri hlo hhi v u w huw hn hfu hfw
  by_cases heq : Fintype.card V = 2 * G.secondSmallestDegree + 2
  · exact tight_case G hc hd hm2 heven htri heq v u w huw hn hfu
  have hn' : G.neighborFinset v = {w,u} := by simpa [Finset.pair_comm] using hn
  obtain ⟨hu, hv, hul, huu⟩ := degree_window G hc hd hm2 heven v u w huw hn hfu
  obtain ⟨hw, -, hwl, hwu⟩ := degree_window G hc hd hm2 heven v w u huw.symm hn' hfw
  by_cases hauw : G.Adj u w
  · rw [if_pos hauw] at huu
    rw [if_pos hauw.symm] at hwu
    exact hb G hc hd hm2 heven hhall (by omega) hhi v u w huw hn hfu hfw hauw hul huu hwl hwu
  · rw [if_neg hauw] at huu
    rw [if_neg (fun h => hauw h.symm)] at hwu
    exact hcc G hc hd hm2 heven hhall htri (by omega) hhi v u w huw hn hfu hfw hauw
      (by omega) (by omega)

end OMA.Tight189H2
