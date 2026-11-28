import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H2_R1
import Mathlib

/-!
Partial result for step R1.H2.R1.H1 of WOWII conjecture 189 (diameter four with a triangle).

`pendant_structure`: if a connected graph of diameter four satisfies the even-distance bound and
has a vertex `r` of degree one (the case `minDegree = 1`), then the graph is rigid around `r`:
the order is exactly `2 * (σ + 1)`, there is a unique vertex `t` at distance four from `r`,
the neighbourhood of `t` is exactly the distance-three layer of `r`, and both the neighbour `a`
of `r` and `t` have degree exactly `σ`. No triangle hypothesis and no Hall hypothesis is used.
-/

namespace OMA.W189Split

open SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H2_R1

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem pendant_structure [Nontrivial V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hdiam : G.diam = 4)
    (hb : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (r : V) (hr : G.degree r = 1) :
    Fintype.card V = 2 * (secondSmallestDegree G + 1) ∧
    ∃ a t : V, G.Adj r a ∧ G.dist r t = 4 ∧ (∀ x, G.dist r x = 4 → x = t) ∧
      (∀ x, G.Adj t x ↔ G.dist r x = 3) ∧
      G.degree a = secondSmallestDegree G ∧ G.degree t = secondSmallestDegree G ∧
      (∀ x, x ≠ r → secondSmallestDegree G ≤ G.degree x) := by
  classical
  set s := secondSmallestDegree G with hsdef
  have hEv : ∀ x, (Finset.univ.filter (fun z => Even (G.dist x z))).card ≤ s + 1 := by
    intro x
    have h := hb x
    rw [Nat.add_comm] at h
    convert h using 1
    unfold distEven
    congr 1
  have tri := fun a b c => hconn.dist_triangle (u := a) (v := b) (w := c)
  have one : ∀ {a b : V}, G.Adj a b → G.dist a b = 1 := fun h => dist_eq_one_iff_adj.mpr h
  have hne_top : G.ediam ≠ ⊤ := ediam_ne_top_of_diam_ne_zero (by omega)
  have hle4 : ∀ x y, G.dist x y ≤ 4 := by
    intro x y
    rw [← hdiam]
    exact dist_le_diam hne_top
  -- the unique neighbour of `r`
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
    (show (G.neighborFinset r).card = 1 by rw [card_neighborFinset_eq_degree]; exact hr)
  have hra : G.Adj r a := by
    rw [← mem_neighborFinset, ha]
    exact Finset.mem_singleton_self a
  have huniq : ∀ x, G.Adj r x → x = a := by
    intro x hx
    rw [← mem_neighborFinset, ha] at hx
    exact Finset.mem_singleton.mp hx
  have har : a ≠ r := (G.ne_of_adj hra).symm
  have hdeg : ∀ x, x ≠ r → s ≤ G.degree x := by
    intro x hx
    rcases OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair
      (G := G) x r hx with h | h
    · exact h
    · have := pos_degree hconn x
      omega
  have hdist : ∀ x, x ≠ r → G.dist r x = G.dist a x + 1 := by
    intro x hx
    obtain ⟨p, hp, hpd⟩ := exists_pred hconn x r (Ne.symm hx)
    have hpa : p = a := huniq p hp.symm
    rw [hpa] at hpd
    rw [SimpleGraph.dist_comm (u := r), SimpleGraph.dist_comm (u := a)]
    exact hpd.symm
  have hda : G.dist r a = 1 := one hra
  set Er := Finset.univ.filter (fun z => Even (G.dist r z)) with hErdef
  set Ea := Finset.univ.filter (fun z => Even (G.dist a z)) with hEadef
  have hEac : Ea = Erᶜ := by
    ext x
    simp only [hEadef, hErdef, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    by_cases hx : x = r
    · subst hx
      rw [SimpleGraph.dist_comm, hda, SimpleGraph.dist_self]
      simp
    · rw [hdist x hx, Nat.even_add_one, not_not]
  have hsum : Er.card + Ea.card = Fintype.card V := by
    rw [hEac]
    exact Finset.card_add_card_compl Er
  have hEr : Er.card ≤ s + 1 := hEv r
  have hEa : Ea.card ≤ s + 1 := hEv a
  -- a vertex at distance four from `r` exists
  have hL4 : ∃ t, G.dist r t = 4 := by
    by_contra hno
    have h3 : ∀ x, G.dist r x ≤ 3 := by
      intro x
      have h1 := hle4 r x
      have h2 : G.dist r x ≠ 4 := fun h => hno ⟨x, h⟩
      omega
    have key : ∀ x y, G.dist x y = 4 → G.dist r x = 3 ∧ x ≠ r ∧ x ≠ a := by
      intro x y hxy
      have hxr : x ≠ r := by
        rintro rfl
        have := h3 y
        omega
      have hx := hdist x hxr
      have hyr : y ≠ r := by
        rintro rfl
        have := h3 x
        rw [SimpleGraph.dist_comm] at hxy
        omega
      have hy := hdist y hyr
      have h1 := h3 y
      have h2 := h3 x
      have h4 := tri x a y
      rw [SimpleGraph.dist_comm (u := x) (v := a)] at h4
      refine ⟨by omega, hxr, ?_⟩
      rintro rfl
      omega
    obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    rw [hdiam] at huv
    have hvu : G.dist v u = 4 := by rw [SimpleGraph.dist_comm]; exact huv
    obtain ⟨hu3, hur, hua⟩ := key u v huv
    obtain ⟨hv3, hvr, hva⟩ := key v u hvu
    have huv_ne : u ≠ v := by
      rintro rfl
      rw [SimpleGraph.dist_self] at huv
      omega
    set T : Finset V := {u, v, r, a} with hT
    have hTc : T.card = 4 := by
      rw [hT, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using har.symm
      · simp [hvr, hva]
      · simp [huv_ne, hur, hua]
    have hnb : ∀ x y, G.dist x y = 4 → G.dist r x = 3 → x ≠ r → ∀ z, G.Adj x z →
        z ≠ x ∧ z ≠ y ∧ z ≠ r ∧ z ≠ a := by
      intro x y hxy hx3 hxr z hz
      refine ⟨(G.ne_of_adj hz).symm, ?_, ?_, ?_⟩
      · rintro rfl
        rw [one hz] at hxy
        omega
      · rintro rfl
        have := huniq x hz.symm
        rw [this, hda] at hx3
        omega
      · rintro rfl
        have := tri r z x
        rw [hda, one hz.symm] at this
        omega
    have hsub : G.neighborFinset u ∪ G.neighborFinset v ⊆ Tᶜ := by
      intro z hz
      rw [Finset.mem_compl, hT]
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨h1, h2, h3', h4⟩ := hnb u v huv hu3 hur z ((G.mem_neighborFinset _ _).mp hz)
        simp [h1, h2, h3', h4]
      · obtain ⟨h1, h2, h3', h4⟩ := hnb v u hvu hv3 hvr z ((G.mem_neighborFinset _ _).mp hz)
        simp [h1, h2, h3', h4]
    have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      have := tri u x v
      rw [one ((G.mem_neighborFinset _ _).mp hx),
        one ((G.mem_neighborFinset _ _).mp hx').symm] at this
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree] at hcard
    have hcompl := Finset.card_add_card_compl T
    have hdu := hdeg u hur
    have hdv := hdeg v hvr
    omega
  obtain ⟨t, ht⟩ := hL4
  have htr : t ≠ r := by
    rintro rfl
    rw [SimpleGraph.dist_self] at ht
    omega
  set L4 := Finset.univ.filter (fun z => G.dist r z = 4) with hL4def
  set L3 := Finset.univ.filter (fun z => G.dist r z = 3) with hL3def
  have htL4 : t ∈ L4 := by simp [hL4def, ht]
  -- the even set of `r` contains `N(a)` and the fourth layer
  have hNa : ∀ z, G.Adj a z → G.dist r z = 0 ∨ G.dist r z = 2 := by
    intro z hz
    by_cases hzr : z = r
    · left
      rw [hzr, SimpleGraph.dist_self]
    · right
      rw [hdist z hzr, one hz]
  have hsubr : G.neighborFinset a ∪ L4 ⊆ Er := by
    intro z hz
    simp only [hErdef, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases hNa z ((G.mem_neighborFinset _ _).mp hz) with h | h <;> rw [h] <;> decide
    · simp only [hL4def, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [hz]
      decide
  have hdisjr : Disjoint (G.neighborFinset a) L4 := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [hL4def, Finset.mem_filter, Finset.mem_univ, true_and] at hz'
    rcases hNa z ((G.mem_neighborFinset _ _).mp hz) with h | h <;> omega
  have hcr := Finset.card_le_card hsubr
  rw [Finset.card_union_of_disjoint hdisjr, card_neighborFinset_eq_degree] at hcr
  have hL4pos : 1 ≤ L4.card := Finset.card_pos.mpr ⟨t, htL4⟩
  have hda_deg := hdeg a har
  have hL4one : L4.card ≤ 1 := by omega
  have hdega : G.degree a = s := by omega
  have hErc : Er.card = s + 1 := by omega
  have htuniq : ∀ x, G.dist r x = 4 → x = t := by
    intro x hx
    exact Finset.card_le_one.mp hL4one x (by simp [hL4def, hx]) t htL4
  -- the neighbourhood of `t` lies in the third layer
  have hNt : ∀ z, G.Adj t z → G.dist r z = 3 := by
    intro z hz
    have h1 := tri r z t
    rw [one hz.symm, ht] at h1
    have h2 := hle4 r z
    have h3 : G.dist r z ≠ 4 := fun h => G.ne_of_adj hz (htuniq z h).symm
    omega
  have hsubt : G.neighborFinset t ⊆ L3 := by
    intro z hz
    simp only [hL3def, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hNt z ((G.mem_neighborFinset _ _).mp hz)
  have hsuba : insert a L3 ⊆ Ea := by
    intro z hz
    simp only [hEadef, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rw [SimpleGraph.dist_self]
      decide
    · simp only [hL3def, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hzr : z ≠ r := by
        rintro rfl
        rw [SimpleGraph.dist_self] at hz
        omega
      have := hdist z hzr
      have h2 : G.dist a z = 2 := by omega
      rw [h2]
      decide
  have haL3 : a ∉ L3 := by
    simp only [hL3def, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hca := Finset.card_le_card hsuba
  rw [Finset.card_insert_of_notMem haL3] at hca
  have hct := Finset.card_le_card hsubt
  rw [card_neighborFinset_eq_degree] at hct
  have hdt := hdeg t htr
  have hdegt : G.degree t = s := by omega
  have hL3c : L3.card = s := by omega
  have hEac' : Ea.card = s + 1 := by omega
  have hNtL3 : G.neighborFinset t = L3 :=
    Finset.eq_of_subset_of_card_le hsubt (by rw [card_neighborFinset_eq_degree]; omega)
  refine ⟨by omega, a, t, hra, ht, htuniq, ?_, hdega, hdegt, hdeg⟩
  intro x
  rw [← mem_neighborFinset, hNtL3]
  simp [hL3def]

end OMA.W189Split
