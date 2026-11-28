import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H2_R1
import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H1_R1
import Mathlib

/-!
Partial result for step R1.H2.R1.H1 of WOWII conjecture 189 (diameter four with a triangle).

`trace_of_card_eq`: a connected graph of diameter four with the even-distance bound and exactly
`2 * σ + 2` vertices has a Hamiltonian path. No triangle and no Hall hypothesis is used.
Together with the degree-sum closure (`n ≤ 2 * σ + 1`) this settles the step whenever
`n ≤ 2 * σ + 2`, in particular whenever the minimum degree is one.
`H1_of_residual` reduces the step to `2 * σ + 3 ≤ n` (which forces minimum degree at least two).

Idea. Let `r` be a vertex of minimum degree; every other vertex has degree at least `σ`.
(1) Some vertex other than `r` has degree at least `σ + 1`. Otherwise every `x ≠ r` has a vertex at
distance three (count: `n = 2σ+2`, `σ` neighbours, at most `σ+1` even vertices), and for
`x, w ≠ r` at distance at least three the closed neighbourhoods are disjoint of total size `n`,
so they cover everything. A midpoint of a distance-four pair is not covered, so such a pair
contains `r`; say `dist r t = 4` with midpoint `y`. Partners `w1` of `t` and `w2` of `y` at distance
three then give `dist y w2 ≤ 2`, a contradiction.
(2) In an edge-maximal non-traceable supergraph `H`, non-adjacent vertices have degree sum at most
`2σ`, so a vertex off `r` of `H`-degree above `σ` is joined to all others off `r`, and the
vertices of `H`-degree `σ` keep their `G`-neighbourhood. If both kinds exist, any two vertices
off `r` are within distance two in `G`, contradicting diameter four. So `H - r` is complete and
`H` is traceable.
-/

namespace OMA.W189A

open SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H2_R1 (dist_le_two_of_adj H1)
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H1_R1_H1_R1
  (maximal_nontraceable path_of_clique_off_vertex hamiltonian_of_spanning_path
   degree_grows_of_new_edge high_off_minimum trace_at_most_twice_second_add_one)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma ball_card [DecidableRel G.Adj] (x : V) :
    (insert x (G.neighborFinset x)).card = G.degree x + 1 := by
  rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
    card_neighborFinset_eq_degree]

lemma mem_ball_dist [DecidableRel G.Adj] {x z : V} (h : z ∈ insert x (G.neighborFinset x)) :
    G.dist x z ≤ 1 := by
  rcases Finset.mem_insert.mp h with rfl | h
  · simp
  · exact (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp h)).le

/-- Two vertices of degree `s` at distance at least three in a graph on `2s+2` vertices:
their closed neighbourhoods cover the graph. -/
lemma cover [DecidableRel G.Adj] (hconn : G.Connected) (s : ℕ)
    (hn : Fintype.card V = 2 * s + 2) {x w : V} (hx : G.degree x = s) (hw : G.degree w = s)
    (hd : 3 ≤ G.dist x w) (z : V) : G.dist x z ≤ 1 ∨ G.dist w z ≤ 1 := by
  classical
  have hdisj : Disjoint (insert x (G.neighborFinset x)) (insert w (G.neighborFinset w)) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    have h1 := mem_ball_dist hy
    have h2 := mem_ball_dist hy'
    have h3 := hconn.dist_triangle (u := x) (v := y) (w := w)
    rw [SimpleGraph.dist_comm (u := y) (v := w)] at h3
    omega
  have hcard : (insert x (G.neighborFinset x) ∪ insert w (G.neighborFinset w)).card
      = Fintype.card V := by
    rw [Finset.card_union_of_disjoint hdisj, ball_card, ball_card, hx, hw, hn]
    omega
  have huniv : insert x (G.neighborFinset x) ∪ insert w (G.neighborFinset w) = Finset.univ :=
    (Finset.card_eq_iff_eq_univ _).mp hcard
  have hz : z ∈ insert x (G.neighborFinset x) ∪ insert w (G.neighborFinset w) := by
    rw [huniv]
    exact Finset.mem_univ z
  rcases Finset.mem_union.mp hz with h | h
  · exact Or.inl (mem_ball_dist h)
  · exact Or.inr (mem_ball_dist h)

/-- A vertex of degree `s` in a diameter-four graph on `2s+2` vertices with the even-distance
bound has a vertex at distance exactly three. -/
lemma far [DecidableRel G.Adj] (hdiam : G.diam = 4) (s : ℕ)
    (hn : Fintype.card V = 2 * s + 2) (hb : ∀ x, distEven G x ≤ 1 + s) {x : V}
    (hx : G.degree x = s) : ∃ w, G.dist x w = 3 := by
  classical
  by_contra hno
  have hne_top : G.ediam ≠ ⊤ := ediam_ne_top_of_diam_ne_zero (by omega)
  have hEv : (Finset.univ.filter (fun z => Even (G.dist x z))).card ≤ s + 1 := by
    have h := hb x
    rw [Nat.add_comm] at h
    convert h using 1
    unfold distEven
    congr 1
  have hsub : (Finset.univ : Finset V) ⊆
      G.neighborFinset x ∪ Finset.univ.filter (fun z => Even (G.dist x z)) := by
    intro z _
    have h4 : G.dist x z ≤ 4 := by
      rw [← hdiam]
      exact dist_le_diam hne_top
    have h3 : G.dist x z ≠ 3 := fun h => hno ⟨z, h⟩
    by_cases h1 : G.dist x z = 1
    · exact Finset.mem_union_left _ ((G.mem_neighborFinset _ _).mpr (dist_eq_one_iff_adj.mp h1))
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have : G.dist x z = 0 ∨ G.dist x z = 2 ∨ G.dist x z = 4 := by omega
      rcases this with h | h | h <;> rw [h] <;> decide
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (G.neighborFinset x)
    (Finset.univ.filter (fun z => Even (G.dist x z)))
  rw [Finset.card_univ] at h1
  rw [card_neighborFinset_eq_degree] at h2
  omega

lemma mid (hconn : G.Connected) {u v : V} (h : G.dist u v = 4) :
    ∃ m, G.dist u m = 2 ∧ G.dist m v = 2 := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have g1 := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.geodesic hconn p hp
    0 2 (by omega) (by omega)
  have g2 := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.geodesic hconn p hp
    2 4 (by omega) (by omega)
  rw [p.getVert_zero] at g1
  have e4 : p.getVert 4 = v := p.getVert_of_length_le (by omega)
  rw [e4] at g2
  exact ⟨p.getVert 2, g1, g2⟩

/-- Step (1): some vertex other than `r` has degree above `s`. -/
lemma exists_high [DecidableRel G.Adj] (hconn : G.Connected) (hdiam : G.diam = 4) (s : ℕ)
    (hn : Fintype.card V = 2 * s + 2) (hb : ∀ x, distEven G x ≤ 1 + s) (r : V)
    (hdeg : ∀ x, x ≠ r → s ≤ G.degree x) : ∃ c, c ≠ r ∧ s + 1 ≤ G.degree c := by
  classical
  by_contra hno
  have heq : ∀ x, x ≠ r → G.degree x = s := by
    intro x hx
    have h1 := hdeg x hx
    by_contra h2
    exact hno ⟨x, hx, by omega⟩
  have sym : ∀ a b : V, G.dist a b = G.dist b a := fun a b => SimpleGraph.dist_comm
  have tri := fun a b c => hconn.dist_triangle (u := a) (v := b) (w := c)
  have self : ∀ a : V, G.dist a a = 0 := fun a => SimpleGraph.dist_self
  have cov : ∀ x w, x ≠ r → w ≠ r → 3 ≤ G.dist x w → ∀ z, G.dist x z ≤ 1 ∨ G.dist w z ≤ 1 :=
    fun x w hx hw hd z => cover hconn s hn (heq x hx) (heq w hw) hd z
  have fr : ∀ x, x ≠ r → ∃ w, G.dist x w = 3 :=
    fun x hx => far hdiam s hn hb (heq x hx)
  haveI : Nonempty V := ⟨r⟩
  have hpair : ∃ t, G.dist r t = 4 := by
    obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    rw [hdiam] at huv
    by_cases hu : u = r
    · exact ⟨v, by rw [← hu]; exact huv⟩
    by_cases hv : v = r
    · exact ⟨u, by rw [sym r u, ← hv]; exact huv⟩
    exfalso
    obtain ⟨m, hm1, hm2⟩ := mid hconn huv
    have h1 := cov u v hu hv (by omega) m
    have h2 := sym v m
    omega
  obtain ⟨t, ht⟩ := hpair
  obtain ⟨y, hy1, hy2⟩ := mid hconn ht
  have htr : t ≠ r := by
    intro h
    rw [h, self] at ht
    omega
  have hyr : y ≠ r := by
    intro h
    rw [h, self] at hy1
    omega
  obtain ⟨w1, hw1⟩ := fr t htr
  obtain ⟨w2, hw2⟩ := fr y hyr
  have s1 := sym t r
  have s2 := sym y r
  have hw1r : w1 ≠ r := by
    intro h
    rw [h] at hw1
    omega
  have hw2r : w2 ≠ r := by
    intro h
    rw [h] at hw2
    omega
  have c2 := cov y w2 hyr hw2r (by omega) r
  have c3 := cov t w1 htr hw1r (by omega) y
  have c4 := cov t w1 htr hw1r (by omega) w2
  have s3 := sym t y
  have s4 := sym w2 r
  have t1 := tri r w2 t
  have s5 := sym t w2
  have t2 := tri y w1 w2
  have s6 := sym w1 y
  omega

/-- Diameter four, even-distance bound, exactly `2σ + 2` vertices: traceable. -/
theorem trace_of_card_eq [Nontrivial V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hdiam : G.diam = 4) (hb : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hn : Fintype.card V = 2 * secondSmallestDegree G + 2) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  set s := secondSmallestDegree G with hs
  obtain ⟨r, hr⟩ := G.exists_minimal_degree_vertex
  have hdeg : ∀ x, x ≠ r → s ≤ G.degree x := fun x hx => high_off_minimum hr.symm hx
  obtain ⟨c, hcr, hc⟩ := exists_high hconn hdiam s hn hb r hdeg
  apply hamiltonian_of_spanning_path
  by_contra hno
  obtain ⟨H, hGH, hH, hsat⟩ := maximal_nontraceable hno
  have hhigh : ∀ x, x ≠ r → s ≤ H.degree x :=
    fun x hx => (hdeg x hx).trans (degree_le_of_le hGH)
  have huniv : ∀ x, x ≠ r → s + 1 ≤ H.degree x → ∀ y, y ≠ r → x ≠ y → H.Adj x y := by
    intro x hx hxd y hy hxy
    by_contra h
    have h1 := hsat x y hxy h
    have h2 := hhigh y hy
    omega
  obtain ⟨u, hu⟩ := hconn.preconnected.exists_adj_of_nontrivial r
  apply hH (path_of_clique_off_vertex (hGH hu) ?_)
  have hall : ∀ y, y ≠ r → s + 1 ≤ H.degree y := by
    by_contra hex
    obtain ⟨y0, hy0⟩ := not_forall.mp hex
    obtain ⟨hy0r, hy0⟩ := Classical.not_imp.mp hy0
    have hSG : ∀ y, y ≠ r → H.degree y ≤ s → ∀ z, H.Adj y z → G.Adj y z := by
      intro y hy hyd z hz
      by_contra hg
      have h1 := degree_grows_of_new_edge hGH hz hg
      have h2 := hdeg y hy
      omega
    have hCS : ∀ x y, x ≠ r → y ≠ r → s + 1 ≤ H.degree x → H.degree y ≤ s → G.Adj y x := by
      intro x y hx hy hxd hyd
      have hxy : x ≠ y := by
        intro h
        rw [h] at hxd
        omega
      exact hSG y hy hyd x (huniv x hx hxd y hy hxy).symm
    have hcH : s + 1 ≤ H.degree c := hc.trans (degree_le_of_le hGH)
    have one : ∀ {a b : V}, G.Adj a b → G.dist a b = 1 := fun h => dist_eq_one_iff_adj.mpr h
    have hnear : ∀ p q, p ≠ r → q ≠ r → G.dist p q ≤ 2 := by
      intro p q hp hq
      by_cases hpd : s + 1 ≤ H.degree p
      · by_cases hqd : s + 1 ≤ H.degree q
        · exact dist_le_two_of_adj hconn (hCS p y0 hp hy0r hpd (by omega)).symm
            (hCS q y0 hq hy0r hqd (by omega))
        · have h1 := one (hCS p q hp hq hpd (by omega))
          rw [SimpleGraph.dist_comm]
          omega
      · by_cases hqd : s + 1 ≤ H.degree q
        · have h1 := one (hCS q p hq hp hqd (by omega))
          omega
        · exact dist_le_two_of_adj hconn (hCS c p hcr hp hcH (by omega))
            (hCS c q hcr hq hcH (by omega)).symm
    obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
    rw [hdiam] at hab
    have tri := fun a b c => hconn.dist_triangle (u := a) (v := b) (w := c)
    have hur : u ≠ r := (G.ne_of_adj hu).symm
    by_cases har : a = r
    · have hbr : b ≠ r := by
        intro h
        rw [har, h, SimpleGraph.dist_self] at hab
        omega
      have h1 := hnear u b hur hbr
      have h2 := tri r u b
      rw [one hu] at h2
      rw [har] at hab
      omega
    · by_cases hbr : b = r
      · have h1 := hnear a u har hur
        have h2 := tri a u r
        rw [one hu.symm] at h2
        rw [hbr] at hab
        omega
      · have h1 := hnear a b har hbr
        omega
  intro x hx y hy hxy
  exact huniv x hx (hall x hx) y hy hxy

/-- The step holds whenever the order is at most `2σ + 2`. -/
theorem trace_of_card_le [Nontrivial V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hdiam : G.diam = 4) (hb : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hn : Fintype.card V ≤ 2 * secondSmallestDegree G + 2) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  by_cases h : Fintype.card V ≤ 2 * G.secondSmallestDegree + 1
  · exact trace_at_most_twice_second_add_one hconn h
  · exact trace_of_card_eq hconn hdiam hb (by omega)

/-- The step holds whenever the minimum degree is one. -/
theorem trace_of_pendant [Nontrivial V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hdiam : G.diam = 4) (hb : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hmin : G.minDegree = 1)
    (hn : Fintype.card V ≤ (G.minDegree + 1) * (G.secondSmallestDegree + 1)) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  rw [hmin] at hn
  exact trace_of_card_le hconn hdiam hb (by omega)

/-- What is left of the step: orders from `2σ + 3` on. -/
def H1Residual : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → G.diam = 4 →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    2 * secondSmallestDegree G + 3 ≤ Fintype.card V →
    2 ≤ G.minDegree →
    Fintype.card V ≤ (G.minDegree + 1) * (G.secondSmallestDegree + 1) →
    (∀ x, distEven G x ≤ 1 + secondSmallestDegree G) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) →
      I.card ≤ (Finset.univ.filter (fun x => ∃ a ∈ I, G.Adj a x)).card) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem H1_of_residual (h : H1Residual) : H1 := by
  intro V _ _ _ G _ hc hd htri hn1 hn2 hb hall
  by_cases hsmall : Fintype.card V ≤ 2 * secondSmallestDegree G + 2
  · exact trace_of_card_le hc hd hb hsmall
  · have hmin : 2 ≤ G.minDegree := by
      by_contra hlt
      have h1 : G.minDegree + 1 ≤ 2 := by omega
      have h2 := Nat.mul_le_mul_right (G.secondSmallestDegree + 1) h1
      have h3 : 2 * (G.secondSmallestDegree + 1) = 2 * secondSmallestDegree G + 2 := by ring
      omega
    exact h G hc hd htri (by omega) hmin hn2 hb hall

end OMA.W189A
