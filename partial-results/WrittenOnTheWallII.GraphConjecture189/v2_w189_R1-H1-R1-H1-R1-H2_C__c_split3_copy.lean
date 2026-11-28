import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H1_R1
import Mathlib

open SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H1_R1

namespace OMA.Split189H2

/-- Residual A: order exactly `2s+2`, both neighbours of the degree-2 vertex have degree `s`. -/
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

theorem split : H2a → H2b → H2c → H2 := by
  classical
  intro ha hb hcc V _ _ _ G _ hc hd hm2 heven hhall htri hlo hhi v u w huw hn hfu hfw
  have hn' : G.neighborFinset v = {w,u} := by simpa [Finset.pair_comm] using hn
  obtain ⟨hu, hv, hul, huu⟩ := degree_window G hc hd hm2 heven v u w huw hn hfu
  obtain ⟨hw, -, hwl, hwu⟩ := degree_window G hc hd hm2 heven v w u huw.symm hn' hfw
  have h3 : 3 ≤ Fintype.card V := by
    have hcard : ({v, u, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu.ne, hw.ne]), Finset.card_pair huw]
    rw [← hcard]
    exact Finset.card_le_univ _
  by_cases hauw : G.Adj u w
  · rw [if_pos hauw] at huu
    rw [if_pos hauw.symm] at hwu
    by_cases heq : Fintype.card V = 2 * G.secondSmallestDegree + 2
    · have hspos : 0 < G.secondSmallestDegree := by omega
      by_cases hdu : G.degree u = G.secondSmallestDegree + 1
      · exact trace_of_boundary_neighbor hv hu heq hdu hspos
      by_cases hdw : G.degree w = G.secondSmallestDegree + 1
      · exact trace_of_boundary_neighbor hv hw heq hdw hspos
      exact ha G hc hd hm2 heven hhall htri heq v u w huw hn hfu hfw (by omega) (by omega)
    · exact hb G hc hd hm2 heven hhall (by omega) hhi v u w huw hn hfu hfw hauw hul huu hwl hwu
  · rw [if_neg hauw] at huu
    rw [if_neg (fun h => hauw h.symm)] at hwu
    by_cases heq : Fintype.card V = 2 * G.secondSmallestDegree + 2
    · exact ha G hc hd hm2 heven hhall htri heq v u w huw hn hfu hfw (by omega) (by omega)
    · exact hcc G hc hd hm2 heven hhall htri (by omega) hhi v u w huw hn hfu hfw hauw
        (by omega) (by omega)

end OMA.Split189H2
