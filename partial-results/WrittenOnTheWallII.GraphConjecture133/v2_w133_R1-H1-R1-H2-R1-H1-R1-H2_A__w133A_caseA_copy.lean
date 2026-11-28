import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Partial result for step R1.H1.R1.H2.R1.H1.R1.H2 of WOWII 133 (case of a dominating induced
five-cycle): in a C4-free graph, every vertex outside a dominating induced five-cycle has
local independence number at most three; the cycle vertices are bounded by their private
neighbours; hence the sum of local independence numbers is at most 3n - 5 + B, where B counts
the outside vertices with local independence number exactly three. Using that the graph has no
induced path on seven vertices, two such vertices with the same private cycle neighbour are
adjacent, which closes the count: the dominating five-cycle case of step H2 holds.
-/

namespace OMA.W133SplitA
open SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1

lemma fin5_ne : ∀ i : Fin 5, i ≠ i + 1 ∧ i ≠ i - 1 ∧ i ≠ i + 2 ∧ i ≠ i - 2 ∧
    i + 1 ≠ i + 2 ∧ i - 1 ≠ i - 2 := by decide

lemma fin5_adj : ∀ i : Fin 5, (cycleGraph 5).Adj i (i + 1) ∧ (cycleGraph 5).Adj i (i - 1) ∧
    (cycleGraph 5).Adj (i + 1) (i + 2) ∧ (cycleGraph 5).Adj (i - 1) (i - 2) := by decide

lemma fin5_cases : ∀ i j : Fin 5, j = i ∨ j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2 := by
  decide

lemma fin5_nbr : ∀ i j : Fin 5, (cycleGraph 5).Adj i j → j = i + 1 ∨ j = i - 1 := by decide


theorem outside_indep_le_three {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (hC : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (f : cycleGraph 5 ↪g G) (hd : G.IsDominating (Set.range f))
    (x : α) (hx : x ∉ Set.range f) : G.indepNeighborsCard x ≤ 3 := by
  classical
  obtain ⟨S, hS, hI, hc⟩ := exists_indepNeighbors G x
  rw [← hc]
  have hxf (j : Fin 5) : x ≠ f j := fun e => hx ⟨j, e.symm⟩
  have hsel : ∀ v : α, ∃ j : Fin 5, v = f j ∨ (v ∉ Set.range f ∧ G.Adj v (f j)) := by
    intro v
    by_cases hv : v ∈ Set.range f
    · obtain ⟨j, hj⟩ := hv
      exact ⟨j, Or.inl hj.symm⟩
    · rcases hd v with h | ⟨w, ⟨j, rfl⟩, hw⟩
      · exact (hv h).elim
      · exact ⟨j, Or.inr ⟨hv, hw⟩⟩
  choose g hg using hsel
  have cyc (a : Fin 5) : G.Adj (f a) (f (a + 1)) ∧ G.Adj (f a) (f (a - 1)) := by
    constructor
    · exact f.map_adj_iff.mpr (by revert a; decide)
    · exact f.map_adj_iff.mpr (by revert a; decide)
  -- injectivity of the key on S
  have hinj : Set.InjOn g (↑S : Set α) := by
    intro s hs t ht hst
    by_contra hne
    have hxs := hS s hs
    have hxt := hS t ht
    have hnst : ¬ G.Adj s t := hI hs ht hne
    rcases hg s with es | ⟨hsr, has⟩
    · rcases hg t with et | ⟨htr, hat⟩
      · exact hne (es.trans (hst ▸ et.symm))
      · rw [← hst, ← es] at hat
        exact hnst hat.symm
    · rcases hg t with et | ⟨htr, hat⟩
      · rw [hst, ← et] at has
        exact hnst has
      · rw [← hst] at hat
        exact hC ⟨x, s, f (g s), t, hxs.ne, hxf _, hxt.ne, has.ne, hne, hat.ne.symm,
          hxs, has, hat.symm, hxt.symm⟩
  -- an anchor whose two cycle neighbours are not keys
  have hF2 (a : Fin 5) (ha : G.Adj x (f a)) (s : α) (hs : s ∈ S) (hsr : s ∉ Set.range f)
      (b : Fin 5) (hb : G.Adj (f a) (f b)) : g s ≠ b := by
    intro e
    rcases hg s with es | ⟨_, has⟩
    · exact hsr ⟨_, es.symm⟩
    · rw [e] at has
      have hsa : f a ≠ s := fun h => hsr ⟨a, h⟩
      exact hC ⟨x, f a, f b, s, ha.ne, hxf _, (hS s hs).ne, hb.ne, hsa, has.ne.symm,
        ha, hb, has.symm, (hS s hs).symm⟩
  have hanchor : ∃ a : Fin 5, ∀ s ∈ S, g s ≠ a + 1 ∧ g s ≠ a - 1 := by
    by_cases hex : ∃ s0 ∈ S, s0 ∈ Set.range f
    · obtain ⟨s0, hs0, ⟨a, rfl⟩⟩ := hex
      refine ⟨a, fun s hs => ?_⟩
      have key (b : Fin 5) (hb : G.Adj (f a) (f b)) : g s ≠ b := by
        by_cases hsr : s ∈ Set.range f
        · intro e
          rcases hg s with es | ⟨hn, _⟩
          · rw [e] at es
            have hne : f a ≠ s := by rw [es]; exact hb.ne
            exact hI hs0 hs hne (es ▸ hb)
          · exact hn hsr
        · exact hF2 a (hS _ hs0) s hs hsr b hb
      exact ⟨key _ (cyc a).1, key _ (cyc a).2⟩
    · push Not at hex
      have hxa : G.Adj x (f (g x)) := by
        rcases hg x with e | ⟨_, h⟩
        · exact (hxf _ e).elim
        · exact h
      exact ⟨g x, fun s hs => ⟨hF2 _ hxa s hs (hex s hs) _ (cyc _).1,
        hF2 _ hxa s hs (hex s hs) _ (cyc _).2⟩⟩
  obtain ⟨a, ha⟩ := hanchor
  rw [← Finset.card_image_of_injOn hinj]
  have hsub : S.image g ⊆ Finset.univ.filter (fun j : Fin 5 => j ≠ a + 1 ∧ j ≠ a - 1) := by
    intro j hj
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj
    simpa using ha s hs
  have hcard : ∀ b : Fin 5,
      (Finset.univ.filter (fun j : Fin 5 => j ≠ b + 1 ∧ j ≠ b - 1)).card ≤ 3 := by decide
  exact (Finset.card_le_card hsub).trans (hcard a)


open scoped Classical in
lemma closed_card_le_one {α : Type} [DecidableEq α] (G : SimpleGraph α)
    (hC : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    {S : Finset α} (hI : G.IsIndepSet (↑S : Set α)) {c c' : α} (hne : c ≠ c')
    (hS : ∀ x ∈ S, G.Adj c x) :
    (S.filter (fun v => v = c' ∨ G.Adj v c')).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro s hs t ht
  rw [Finset.mem_filter] at hs ht
  by_contra hst
  have hn : ¬ G.Adj s t := hI hs.1 ht.1 hst
  rcases hs.2 with hs' | hs' <;> rcases ht.2 with ht' | ht'
  · exact hst (hs'.trans ht'.symm)
  · rw [hs'] at hn
    exact hn ht'.symm
  · rw [ht'] at hn
    exact hn hs'
  · exact hC ⟨c, s, c', t, (hS s hs.1).ne, hne, (hS t ht.1).ne, hs'.ne, hst, ht'.ne.symm,
      hS s hs.1, hs', ht'.symm, (hS t ht.1).symm⟩


section
variable {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)

omit [Fintype α] [DecidableEq α] in
lemma c4false (hC : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (a b c d : α) (hac : a ≠ c) (hbd : b ≠ d) (h1 : G.Adj a b) (h2 : G.Adj b c)
    (h3 : G.Adj c d) (h4 : G.Adj d a) : False :=
  hC ⟨a, b, c, d, h1.ne, hac, h4.ne.symm, h2.ne, hbd, h3.ne, h1, h2, h3, h4⟩

lemma fin7_key : ∀ i < 7, ∀ j < 7,
    (∀ k < 7, ((i + 1 = k ∨ k + 1 = i) ↔ (j + 1 = k ∨ k + 1 = j))) → i = j := by decide

lemma path7 (a0 a1 a2 a3 a4 a5 a6 : α)
    (h01 : G.Adj a0 a1) (h12 : G.Adj a1 a2) (h23 : G.Adj a2 a3) (h34 : G.Adj a3 a4)
    (h45 : G.Adj a4 a5) (h56 : G.Adj a5 a6)
    (n02 : ¬ G.Adj a0 a2) (n03 : ¬ G.Adj a0 a3) (n04 : ¬ G.Adj a0 a4) (n05 : ¬ G.Adj a0 a5)
    (n06 : ¬ G.Adj a0 a6) (n13 : ¬ G.Adj a1 a3) (n14 : ¬ G.Adj a1 a4) (n15 : ¬ G.Adj a1 a5)
    (n16 : ¬ G.Adj a1 a6) (n24 : ¬ G.Adj a2 a4) (n25 : ¬ G.Adj a2 a5) (n26 : ¬ G.Adj a2 a6)
    (n35 : ¬ G.Adj a3 a5) (n36 : ¬ G.Adj a3 a6) (n46 : ¬ G.Adj a4 a6) :
    7 ≤ G.path := by
  let v : ℕ → α := fun n => if n = 0 then a0 else if n = 1 then a1 else if n = 2 then a2
    else if n = 3 then a3 else if n = 4 then a4 else if n = 5 then a5 else a6
  have s01 := h01.symm
  have s12 := h12.symm
  have s23 := h23.symm
  have s34 := h34.symm
  have s45 := h45.symm
  have s56 := h56.symm
  have m02 : ¬ G.Adj a2 a0 := fun h => n02 h.symm
  have m03 : ¬ G.Adj a3 a0 := fun h => n03 h.symm
  have m04 : ¬ G.Adj a4 a0 := fun h => n04 h.symm
  have m05 : ¬ G.Adj a5 a0 := fun h => n05 h.symm
  have m06 : ¬ G.Adj a6 a0 := fun h => n06 h.symm
  have m13 : ¬ G.Adj a3 a1 := fun h => n13 h.symm
  have m14 : ¬ G.Adj a4 a1 := fun h => n14 h.symm
  have m15 : ¬ G.Adj a5 a1 := fun h => n15 h.symm
  have m16 : ¬ G.Adj a6 a1 := fun h => n16 h.symm
  have m24 : ¬ G.Adj a4 a2 := fun h => n24 h.symm
  have m25 : ¬ G.Adj a5 a2 := fun h => n25 h.symm
  have m26 : ¬ G.Adj a6 a2 := fun h => n26 h.symm
  have m35 : ¬ G.Adj a5 a3 := fun h => n35 h.symm
  have m36 : ¬ G.Adj a6 a3 := fun h => n36 h.symm
  have m46 : ¬ G.Adj a6 a4 := fun h => n46 h.symm
  have hadj : ∀ i j, i < 7 → j < 7 → (G.Adj (v i) (v j) ↔ i + 1 = j ∨ j + 1 = i) := by
    intro i j hi hj
    interval_cases i <;> interval_cases j <;> simp [v, *]
  refine OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1.le_path_of_fun G v 7
    (fun i j hi hj h => fin7_key i hi j hj (fun k hk => ?_)) hadj
  rw [← hadj i k hi hk, ← hadj j k hj hk, h]

/-- `x` is outside the cycle and its only possible cycle neighbour is `f i`. -/
def Priv (f : cycleGraph 5 ↪g G) (i : Fin 5) (x : α) : Prop :=
  x ∉ Set.range f ∧ ∀ j, G.Adj x (f j) → j = i

omit [Fintype α] [DecidableEq α] in
lemma priv_adj (f : cycleGraph 5 ↪g G) (hd : G.IsDominating (Set.range f)) {i : Fin 5} {x : α}
    (h : Priv G f i x) : G.Adj x (f i) := by
  rcases hd x with hx | ⟨w, ⟨j, hj⟩, hw⟩
  · exact (h.1 hx).elim
  · have e : j = i := h.2 j (hj ▸ hw)
    rw [← e, hj]
    exact hw

lemma fin5_all : ∀ m : Fin 5, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by decide

omit [DecidableEq α] in
open scoped Classical in
/-- A vertex with private cycle neighbour `g 0` and local independence number three has two
nonadjacent outside neighbours whose private cycle neighbours are `g 2` and `g 3`. -/
lemma bad_nbrs (hC : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (g : cycleGraph 5 ↪g G) (hd : G.IsDominating (Set.range g)) {x : α}
    (hx : Priv G g 0 x) (hl : G.indepNeighborsCard x = 3) :
    ∃ y z, G.Adj x y ∧ G.Adj x z ∧ ¬ G.Adj y z ∧ Priv G g 2 y ∧ Priv G g 3 z := by
  have c4 := c4false G hC
  have ge : ∀ {a b : Fin 5}, (cycleGraph 5).Adj a b → G.Adj (g a) (g b) :=
    fun h => g.map_adj_iff.mpr h
  have hx0 := priv_adj G g hd hx
  have nr : ∀ {u : α}, u ∉ Set.range g → ∀ m, u ≠ g m := fun hu m e => hu ⟨m, e.symm⟩
  obtain ⟨S, hS, hI, hc⟩ := exists_indepNeighbors G x
  have hsel : ∀ v : α, ∃ m : Fin 5, v = g m ∨ (v ∉ Set.range g ∧ G.Adj v (g m)) := by
    intro v
    by_cases hv : v ∈ Set.range g
    · obtain ⟨j, hj⟩ := hv
      exact ⟨j, Or.inl hj.symm⟩
    · rcases hd v with h | ⟨w, ⟨j, rfl⟩, hw⟩
      · exact (hv h).elim
      · exact ⟨j, Or.inr ⟨hv, hw⟩⟩
  have hA := closed_card_le_one G hC hI (c := x) (c' := g 0) (nr hx.1 0) hS
  have hB := closed_card_le_one G hC hI (c := x) (c' := g 2) (nr hx.1 2) hS
  have hD := closed_card_le_one G hC hI (c := x) (c' := g 3) (nr hx.1 3) hS
  have hsub : S ⊆ (S.filter (fun v => v = g 0 ∨ G.Adj v (g 0))) ∪
      ((S.filter (fun v => v = g 2 ∨ G.Adj v (g 2))) ∪
       (S.filter (fun v => v = g 3 ∨ G.Adj v (g 3)))) := by
    intro v hv
    obtain ⟨m, hm⟩ := hsel v
    have hm' : v = g m ∨ G.Adj v (g m) := hm.imp id (fun h => h.2)
    rcases fin5_all m with e | e | e | e | e
    · rw [e] at hm'
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hm'⟩)
    · exfalso
      rw [e] at hm
      rcases hm with h | ⟨hvr, h⟩
      · exact absurd (hx.2 1 (h ▸ hS v hv)) (by decide)
      · exact c4 x (g 0) (g 1) v (nr hx.1 1) (nr hvr 0).symm hx0 (ge (by decide)) h.symm
          (hS v hv).symm
    · rw [e] at hm'
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hm'⟩))
    · rw [e] at hm'
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hm'⟩))
    · exfalso
      rw [e] at hm
      rcases hm with h | ⟨hvr, h⟩
      · exact absurd (hx.2 4 (h ▸ hS v hv)) (by decide)
      · exact c4 x (g 0) (g 4) v (nr hx.1 4) (nr hvr 0).symm hx0 (ge (by decide)) h.symm
          (hS v hv).symm
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (S.filter (fun v => v = g 0 ∨ G.Adj v (g 0)))
      ((S.filter (fun v => v = g 2 ∨ G.Adj v (g 2))) ∪
       (S.filter (fun v => v = g 3 ∨ G.Adj v (g 3))))
  have h3 := Finset.card_union_add_card_inter (S.filter (fun v => v = g 2 ∨ G.Adj v (g 2)))
       (S.filter (fun v => v = g 3 ∨ G.Adj v (g 3)))
  have hyex : (S.filter (fun v => v = g 2 ∨ G.Adj v (g 2))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.empty_union] at h1 h2
    omega
  have hzex : (S.filter (fun v => v = g 3 ∨ G.Adj v (g 3))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.union_empty] at h1 h2
    omega
  obtain ⟨y, hy⟩ := hyex
  obtain ⟨z, hz⟩ := hzex
  have hyz : y ≠ z := by
    intro e
    have hin : y ∈ (S.filter (fun v => v = g 2 ∨ G.Adj v (g 2))) ∩
        (S.filter (fun v => v = g 3 ∨ G.Adj v (g 3))) :=
      Finset.mem_inter.mpr ⟨hy, e ▸ hz⟩
    have := Finset.card_pos.mpr ⟨y, hin⟩
    omega
  have hyS := (Finset.mem_filter.mp hy).1
  have hzS := (Finset.mem_filter.mp hz).1
  have hxy := hS y hyS
  have hxz := hS z hzS
  have hy2 : G.Adj y (g 2) := by
    rcases (Finset.mem_filter.mp hy).2 with h | h
    · exact absurd (hx.2 2 (h ▸ hxy)) (by decide)
    · exact h
  have hz3 : G.Adj z (g 3) := by
    rcases (Finset.mem_filter.mp hz).2 with h | h
    · exact absurd (hx.2 3 (h ▸ hxz)) (by decide)
    · exact h
  have nadj : ∀ {a b : Fin 5}, ¬ (cycleGraph 5).Adj a b → ¬ G.Adj (g a) (g b) :=
    fun h e => h (g.map_adj_iff.mp e)
  have hyr : y ∉ Set.range g := by
    rintro ⟨m, hm⟩
    have e : m = 0 := hx.2 m (hm ▸ hxy)
    rw [← hm, e] at hy2
    exact nadj (by decide) hy2
  have hzr : z ∉ Set.range g := by
    rintro ⟨m, hm⟩
    have e : m = 0 := hx.2 m (hm ▸ hxz)
    rw [← hm, e] at hz3
    exact nadj (by decide) hz3
  refine ⟨y, z, hxy, hxz, hI hyS hzS hyz, ⟨hyr, ?_⟩, ⟨hzr, ?_⟩⟩
  · intro j hj
    rcases fin5_all j with e | e | e | e | e
    · rw [e] at hj
      exact (c4 y (g 0) (g 1) (g 2) (nr hyr 1) (g.injective.ne (by decide)) hj (ge (by decide))
        (ge (by decide)) hy2.symm).elim
    · rw [e] at hj
      exact (c4 x (g 0) (g 1) y (nr hx.1 1) (nr hyr 0).symm hx0 (ge (by decide)) hj.symm
        hxy.symm).elim
    · exact e
    · rw [e] at hj
      exact (c4 x y (g 3) z (nr hx.1 3) hyz hxy hj hz3.symm hxz.symm).elim
    · rw [e] at hj
      exact (c4 x (g 0) (g 4) y (nr hx.1 4) (nr hyr 0).symm hx0 (ge (by decide)) hj.symm
        hxy.symm).elim
  · intro j hj
    rcases fin5_all j with e | e | e | e | e
    · rw [e] at hj
      exact (c4 z (g 0) (g 4) (g 3) (nr hzr 4) (g.injective.ne (by decide)) hj (ge (by decide))
        (ge (by decide)) hz3.symm).elim
    · rw [e] at hj
      exact (c4 x (g 0) (g 1) z (nr hx.1 1) (nr hzr 0).symm hx0 (ge (by decide)) hj.symm
        hxz.symm).elim
    · rw [e] at hj
      exact (c4 x z (g 2) y (nr hx.1 2) hyz.symm hxz hj hy2.symm hxy.symm).elim
    · exact e
    · rw [e] at hj
      exact (c4 x (g 0) (g 4) z (nr hx.1 4) (nr hzr 0).symm hx0 (ge (by decide)) hj.symm
        hxz.symm).elim

/-- Two distinct vertices with private cycle neighbour `g 0` and local independence number
three are adjacent, when the graph has no induced path on seven vertices. -/
lemma bad_pair_adj0 (hC : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hP : G.path ≤ 6)
    (g : cycleGraph 5 ↪g G) (hd : G.IsDominating (Set.range g)) {x1 x2 : α}
    (hx1 : Priv G g 0 x1) (hl1 : G.indepNeighborsCard x1 = 3)
    (hx2 : Priv G g 0 x2) (hl2 : G.indepNeighborsCard x2 = 3) (hne : x1 ≠ x2) :
    G.Adj x1 x2 := by
  by_contra hn
  have c4 := c4false G hC
  have ge : ∀ {a b : Fin 5}, (cycleGraph 5).Adj a b → G.Adj (g a) (g b) :=
    fun h => g.map_adj_iff.mpr h
  have nr : ∀ {u : α}, u ∉ Set.range g → ∀ m, u ≠ g m := fun hu m e => hu ⟨m, e.symm⟩
  have na : ∀ {u : α} {a : Fin 5}, Priv G g a u → ∀ b : Fin 5, b ≠ a → ¬ G.Adj u (g b) :=
    fun h b hb e => hb (h.2 b e)
  have na' : ∀ {u : α} {a : Fin 5}, Priv G g a u → ∀ b : Fin 5, b ≠ a → ¬ G.Adj (g b) u :=
    fun h b hb e => hb (h.2 b e.symm)
  have a1 := priv_adj G g hd hx1
  have a2 := priv_adj G g hd hx2
  obtain ⟨y1, z1, x1y1, x1z1, ny1z1, hy1, hz1⟩ := bad_nbrs G hC g hd hx1 hl1
  obtain ⟨y2, z2, x2y2, x2z2, ny2z2, hy2, hz2⟩ := bad_nbrs G hC g hd hx2 hl2
  have y1c := priv_adj G g hd hy1
  have y2c := priv_adj G g hd hy2
  have z1c := priv_adj G g hd hz1
  have z2c := priv_adj G g hd hz2
  have x1y2 : ¬ G.Adj x1 y2 := fun h =>
    c4 x1 (g 0) x2 y2 hne (nr hy2.1 0).symm a1 a2.symm x2y2 h.symm
  have x1z2 : ¬ G.Adj x1 z2 := fun h =>
    c4 x1 (g 0) x2 z2 hne (nr hz2.1 0).symm a1 a2.symm x2z2 h.symm
  have x2y1 : ¬ G.Adj x2 y1 := fun h =>
    c4 x2 (g 0) x1 y1 hne.symm (nr hy1.1 0).symm a2 a1.symm x1y1 h.symm
  have x2z1 : ¬ G.Adj x2 z1 := fun h =>
    c4 x2 (g 0) x1 z1 hne.symm (nr hz1.1 0).symm a2 a1.symm x1z1 h.symm
  have y1z2 : ¬ G.Adj y1 z2 := fun h =>
    c4 y1 (g 2) (g 3) z2 (nr hy1.1 3) (nr hz2.1 2).symm y1c (ge (by decide)) z2c.symm h.symm
  have y2z1 : ¬ G.Adj y2 z1 := fun h =>
    c4 y2 (g 2) (g 3) z1 (nr hy2.1 3) (nr hz1.1 2).symm y2c (ge (by decide)) z1c.symm h.symm
  by_cases hz : G.Adj z1 z2
  · have h7 := path7 G (g 1) (g 2) y2 x2 z2 z1 x1
      (ge (by decide)) y2c.symm x2y2.symm x2z2 hz.symm x1z1.symm
      (na' hy2 1 (by decide)) (na' hx2 1 (by decide)) (na' hz2 1 (by decide))
      (na' hz1 1 (by decide)) (na' hx1 1 (by decide))
      (na' hx2 2 (by decide)) (na' hz2 2 (by decide)) (na' hz1 2 (by decide))
      (na' hx1 2 (by decide))
      ny2z2 y2z1 (fun h => x1y2 h.symm)
      x2z1 (fun h => hn h.symm) (fun h => x1z2 h.symm)
    omega
  by_cases hy : G.Adj y1 y2
  · have h7 := path7 G (g 4) (g 3) z1 x1 y1 y2 x2
      (ge (by decide)) z1c.symm x1z1.symm x1y1 hy x2y2.symm
      (na' hz1 4 (by decide)) (na' hx1 4 (by decide)) (na' hy1 4 (by decide))
      (na' hy2 4 (by decide)) (na' hx2 4 (by decide))
      (na' hx1 3 (by decide)) (na' hy1 3 (by decide)) (na' hy2 3 (by decide))
      (na' hx2 3 (by decide))
      (fun h => ny1z1 h.symm) (fun h => y2z1 h.symm) (fun h => x2z1 h.symm)
      x1y2 hn (fun h => x2y1 h.symm)
    omega
  · have h7 := path7 G y1 x1 z1 (g 3) z2 x2 y2
      x1y1.symm x1z1 z1c z2c.symm x2z2.symm x2y2
      ny1z1 (na hy1 3 (by decide)) y1z2 (fun h => x2y1 h.symm) hy
      (na hx1 3 (by decide)) x1z2 hn x1y2
      hz (fun h => x2z1 h.symm) (fun h => y2z1 h.symm)
      (na' hx2 3 (by decide)) (na' hy2 3 (by decide)) (fun h => ny2z2 h.symm)
    omega

/-- The same statement at an arbitrary cycle vertex. -/
lemma bad_pair_adj (hC : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hP : G.path ≤ 6)
    (f : cycleGraph 5 ↪g G) (hd : G.IsDominating (Set.range f)) (i : Fin 5) {x1 x2 : α}
    (hx1 : Priv G f i x1) (hl1 : G.indepNeighborsCard x1 = 3)
    (hx2 : Priv G f i x2) (hl2 : G.indepNeighborsCard x2 = 3) (hne : x1 ≠ x2) :
    G.Adj x1 x2 := by
  let g : cycleGraph 5 ↪g G := ⟨⟨fun j => f (j + i), by
      intro a b h
      exact add_right_cancel (f.injective h)⟩, by
    intro a b
    change G.Adj (f (a + i)) (f (b + i)) ↔ _
    rw [f.map_adj_iff, cycleGraph_adj, cycleGraph_adj, add_sub_add_right_eq_sub,
      add_sub_add_right_eq_sub]⟩
  have hg (j : Fin 5) : g j = f (j + i) := rfl
  have hdg : G.IsDominating (Set.range g) := by
    intro v
    rcases hd v with ⟨j, e⟩ | ⟨w, ⟨j, e⟩, hw⟩
    · exact Or.inl ⟨j - i, by rw [hg, sub_add_cancel]; exact e⟩
    · exact Or.inr ⟨w, ⟨j - i, by rw [hg, sub_add_cancel]; exact e⟩, hw⟩
  have conv : ∀ {x : α}, Priv G f i x → Priv G g 0 x := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rintro ⟨j, e⟩
      exact hx.1 ⟨j + i, e⟩
    · intro j h
      have e : j + i = i := hx.2 (j + i) h
      exact add_right_cancel (e.trans (zero_add i).symm)
  exact bad_pair_adj0 G hC hP g hdg (conv hx1) hl1 (conv hx2) hl2 hne

open scoped Classical in
/-- Cycle vertex bound with the bad private neighbours charged. -/
theorem cycle_vertex_bad_le
    (hC : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hP : G.path ≤ 6)
    (f : cycleGraph 5 ↪g G) (hd : G.IsDominating (Set.range f)) (i : Fin 5) :
    G.indepNeighborsCard (f i) +
      (Finset.univ.filter (fun x : α => Priv G f i x ∧ G.indepNeighborsCard x = 3)).card ≤
      3 + (Finset.univ.filter (fun x : α => Priv G f i x)).card := by
  obtain ⟨S, hS, hI, hc⟩ := exists_indepNeighbors G (f i)
  rw [← hc]
  have hA := closed_card_le_one G hC hI (c := f i) (c' := f (i + 1))
    (f.injective.ne (fin5_ne i).1) hS
  have hB := closed_card_le_one G hC hI (c := f i) (c' := f (i - 1))
    (f.injective.ne (fin5_ne i).2.1) hS
  have hsub : S ⊆ (S.filter (fun v => v = f (i + 1) ∨ G.Adj v (f (i + 1)))) ∪
      (S.filter (fun v => v = f (i - 1) ∨ G.Adj v (f (i - 1)))) ∪
      (S.filter (fun x : α => Priv G f i x)) := by
    intro v hv
    by_cases h1 : v = f (i + 1) ∨ G.Adj v (f (i + 1))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, h1⟩))
    by_cases h2 : v = f (i - 1) ∨ G.Adj v (f (i - 1))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h2⟩))
    have hvr : v ∉ Set.range f := by
      rintro ⟨j, hj⟩
      have hadj : (cycleGraph 5).Adj i j := f.map_adj_iff.mp (hj ▸ hS v hv)
      rcases fin5_nbr i j hadj with e | e
      · exact h1 (Or.inl (by rw [← hj, e]))
      · exact h2 (Or.inl (by rw [← hj, e]))
    have hvn (j : Fin 5) : v ≠ f j := fun e => hvr ⟨j, e.symm⟩
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hvr, ?_⟩)
    intro j hj
    rcases fin5_cases i j with e | e | e | e | e
    · exact e
    · exact (h1 (Or.inr (e ▸ hj))).elim
    · exact (h2 (Or.inr (e ▸ hj))).elim
    · rw [e] at hj
      exact (hC ⟨v, f i, f (i + 1), f (i + 2), (hS v hv).ne.symm, hvn _, hvn _,
        f.injective.ne (fin5_ne i).1, f.injective.ne (fin5_ne i).2.2.1,
        f.injective.ne (fin5_ne i).2.2.2.2.1, (hS v hv).symm,
        f.map_adj_iff.mpr (fin5_adj i).1, f.map_adj_iff.mpr (fin5_adj i).2.2.1, hj.symm⟩).elim
    · rw [e] at hj
      exact (hC ⟨v, f i, f (i - 1), f (i - 2), (hS v hv).ne.symm, hvn _, hvn _,
        f.injective.ne (fin5_ne i).2.1, f.injective.ne (fin5_ne i).2.2.2.1,
        f.injective.ne (fin5_ne i).2.2.2.2.2, (hS v hv).symm,
        f.map_adj_iff.mpr (fin5_adj i).2.1, f.map_adj_iff.mpr (fin5_adj i).2.2.2, hj.symm⟩).elim
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((S.filter (fun v => v = f (i + 1) ∨ G.Adj v (f (i + 1)))) ∪
      (S.filter (fun v => v = f (i - 1) ∨ G.Adj v (f (i - 1)))))
      (S.filter (fun x : α => Priv G f i x))
  have h3 := Finset.card_union_le (S.filter (fun v => v = f (i + 1) ∨ G.Adj v (f (i + 1))))
      (S.filter (fun v => v = f (i - 1) ∨ G.Adj v (f (i - 1))))
  have hRO : S.filter (fun x : α => Priv G f i x) ⊆
      Finset.univ.filter (fun x : α => Priv G f i x) :=
    fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
  have hBO : (Finset.univ.filter (fun x : α => Priv G f i x ∧ G.indepNeighborsCard x = 3)) ⊆
      Finset.univ.filter (fun x : α => Priv G f i x) :=
    fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
  by_cases hb : (Finset.univ.filter
      (fun x : α => Priv G f i x ∧ G.indepNeighborsCard x = 3)).card ≤ 1
  · have h4 := Finset.card_le_card hRO
    omega
  · have hb' : 1 < (Finset.univ.filter
        (fun x : α => Priv G f i x ∧ G.indepNeighborsCard x = 3)).card := by omega
    obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp hb'
    have p1 := (Finset.mem_filter.mp hx1).2
    have p2 := (Finset.mem_filter.mp hx2).2
    have hadj := bad_pair_adj G hC hP f hd i p1.1 p1.2 p2.1 p2.2 hne
    have hpair : (Finset.univ.filter
        (fun x : α => Priv G f i x ∧ G.indepNeighborsCard x = 3)) ⊆ {x1, x2} := by
      intro w hw
      have pw := (Finset.mem_filter.mp hw).2
      by_contra hnot
      have hw1 : w ≠ x1 := fun e => hnot (by rw [e]; exact Finset.mem_insert_self _ _)
      have hw2 : w ≠ x2 := fun e => hnot (by
        rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have e1 := bad_pair_adj G hC hP f hd i pw.1 pw.2 p1.1 p1.2 hw1
      have e2 := bad_pair_adj G hC hP f hd i pw.1 pw.2 p2.1 p2.2 hw2
      exact c4false G hC w x1 (f i) x2 (fun e => pw.1.1 ⟨i, e.symm⟩) hne e1
        (priv_adj G f hd p1.1) (priv_adj G f hd p2.1).symm e2.symm
    have hcard2 : (Finset.univ.filter
        (fun x : α => Priv G f i x ∧ G.indepNeighborsCard x = 3)).card ≤ 2 :=
      (Finset.card_le_card hpair).trans Finset.card_le_two
    have hlt : (S.filter (fun x : α => Priv G f i x)).card <
        (Finset.univ.filter (fun x : α => Priv G f i x)).card := by
      by_cases hin : x1 ∈ S.filter (fun x : α => Priv G f i x)
      · have hout : x2 ∉ S.filter (fun x : α => Priv G f i x) := by
          intro h2in
          exact hI (Finset.mem_filter.mp hin).1 (Finset.mem_filter.mp h2in).1 hne hadj
        have hsub2 : S.filter (fun x : α => Priv G f i x) ⊆
            (Finset.univ.filter (fun x : α => Priv G f i x)).erase x2 := by
          intro v hv
          exact Finset.mem_erase.mpr ⟨fun e => hout (e ▸ hv), hRO hv⟩
        exact (Finset.card_le_card hsub2).trans_lt
          (Finset.card_erase_lt_of_mem (hBO hx2))
      · have hsub2 : S.filter (fun x : α => Priv G f i x) ⊆
            (Finset.univ.filter (fun x : α => Priv G f i x)).erase x1 := by
          intro v hv
          exact Finset.mem_erase.mpr ⟨fun e => hin (e ▸ hv), hRO hv⟩
        exact (Finset.card_le_card hsub2).trans_lt
          (Finset.card_erase_lt_of_mem (hBO hx1))
    omega

open scoped Classical in
/-- Dominating induced five-cycle, no four-cycle, no induced path on seven vertices: the sum of
the local independence numbers is at most three times the number of vertices. -/
theorem caseA_sum_le
    (hC : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hP : G.path ≤ 6)
    (f : cycleGraph 5 ↪g G) (hd : G.IsDominating (Set.range f)) :
    ∑ v, G.indepNeighborsCard v ≤ 3 * Fintype.card α := by
  obtain ⟨C, hCdef⟩ : ∃ C : Finset α, C = Finset.univ.image f := ⟨_, rfl⟩
  have hmemC : ∀ x, x ∈ C ↔ x ∈ Set.range f := by
    intro x
    rw [hCdef]
    simp
  have hcardC : C.card = 5 := by
    rw [hCdef, Finset.card_image_of_injective _ f.injective]
    simp
  have hsplit : C.card + Cᶜ.card = Fintype.card α := Finset.card_add_card_compl C
  have hO : ∑ i : Fin 5, (Finset.univ.filter (fun x : α => Priv G f i x)).card ≤
      (Cᶜ.filter (fun x : α => ∃ i, Priv G f i x)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) (fun p hp q hq hpq => ?_)
    · have h := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_compl.mpr (fun hm => h.1 ((hmemC _).mp hm)), ⟨p.1, h⟩⟩)
    · have hp' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      have hq' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
      have hpq' : p.2 = q.2 := hpq
      have e1 := priv_adj G f hd hp'
      have e2 : p.1 = q.1 := hq'.2 p.1 (hpq' ▸ e1)
      exact Sigma.ext e2 (heq_of_eq hpq')
  have hT := Finset.card_filter_add_card_filter_not (s := Cᶜ)
    (fun x : α => ∃ i, Priv G f i x)
  have hBad : (Cᶜ.filter (fun x : α => G.indepNeighborsCard x = 3 ∧ ∃ i, Priv G f i x)).card ≤
      ∑ i : Fin 5, (Finset.univ.filter
        (fun x : α => Priv G f i x ∧ G.indepNeighborsCard x = 3)).card := by
    refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
    intro x hx
    obtain ⟨hl, i, hi⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hl⟩⟩
  have hcyc : ∑ v ∈ C, G.indepNeighborsCard v = ∑ i : Fin 5, G.indepNeighborsCard (f i) := by
    rw [hCdef]
    exact Finset.sum_image (fun a _ b _ h => f.injective h)
  have h1 : ∑ i : Fin 5, (G.indepNeighborsCard (f i) + (Finset.univ.filter
        (fun x : α => Priv G f i x ∧ G.indepNeighborsCard x = 3)).card) ≤
      ∑ i : Fin 5, (3 + (Finset.univ.filter (fun x : α => Priv G f i x)).card) :=
    Finset.sum_le_sum (fun i _ => cycle_vertex_bad_le G hC hP f hd i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
  have h15 : ∑ _i : Fin 5, 3 = 15 := by simp
  have h2 : ∑ v ∈ Cᶜ, G.indepNeighborsCard v ≤
      ∑ v ∈ Cᶜ, (2 + (if (G.indepNeighborsCard v = 3 ∧ ∃ i, Priv G f i v) then 1 else 0) +
        (if ¬ (∃ i, Priv G f i v) then 1 else 0)) := by
    refine Finset.sum_le_sum (fun v hv => ?_)
    have h := outside_indep_le_three G hC f hd v
      (fun h => Finset.mem_compl.mp hv ((hmemC v).mpr h))
    by_cases hp : ∃ i, Priv G f i v
    · by_cases hl : G.indepNeighborsCard v = 3
      · simp [hp, hl]
      · simp only [hp, hl, false_and, if_false, not_true_eq_false]
        omega
    · simp only [hp, and_false, if_false, not_false_eq_true, if_true]
      omega
  have h2' : ∑ v ∈ Cᶜ, (2 + (if (G.indepNeighborsCard v = 3 ∧ ∃ i, Priv G f i v) then 1 else 0) +
        (if ¬ (∃ i, Priv G f i v) then 1 else 0)) =
      2 * Cᶜ.card +
        (Cᶜ.filter (fun x : α => G.indepNeighborsCard x = 3 ∧ ∃ i, Priv G f i x)).card +
        (Cᶜ.filter (fun x : α => ¬ ∃ i, Priv G f i x)).card := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Finset.card_filter, Finset.card_filter, mul_comm]
  have htot : ∑ v, G.indepNeighborsCard v =
      ∑ v ∈ C, G.indepNeighborsCard v + ∑ v ∈ Cᶜ, G.indepNeighborsCard v :=
    (Finset.sum_add_sum_compl C _).symm
  omega

/-- The dominating five-cycle case of step H2: the average local independence number is at
most three. Only C4-freeness and the absence of an induced seven-vertex path are used. -/
theorem caseA_l_le_three [Nonempty α]
    (hC : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hP : G.path ≤ 6)
    (f : cycleGraph 5 ↪g G) (hd : G.IsDominating (Set.range f)) :
    G.l ≤ 3 := by
  have hs' := caseA_sum_le G hC hP f hd
  have hpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  change (∑ x, (G.indepNeighborsCard x : ℝ)) / (Fintype.card α : ℝ) ≤ (3 : ℝ)
  exact (div_le_iff₀ hpos).mpr (by exact_mod_cast hs')

end

/-- The residual of step H2: only the clique alternative remains. -/
def H2Clique : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    G.radius.toNat = 3 → G.path = 6 →
    (∃ v, 3 < G.indepNeighborsCard v) →
    3 * Fintype.card α < 2 * Nat.card G.edgeSet →
    ¬ (cycleGraph 7).IsIndContained G →
    (∃ k : Finset α, 2 ≤ k.card ∧ k.card ≤ 3 ∧ G.IsClique (↑k : Set α) ∧
        ∀ v, ∃ u ∈ k, G.dist u v ≤ 2) →
    G.l ≤ 3

theorem H2_of_H2Clique (h : H2Clique) :
    OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro α _ _ _ G hG hc hr hp hv hd h7 hcase
  rcases hcase with ⟨f, hf⟩ | hk
  · exact caseA_l_le_three G hc (le_of_eq hp) f hf
  · exact h G hG hc hr hp hv hd h7 hk

end OMA.W133SplitA
