import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Partial result for step R1.H1.R1.H2.R1.H1.R1.H2 of WOWII 133 (case of a dominating induced
five-cycle): in a C4-free graph, every vertex outside a dominating induced five-cycle has
local independence number at most three; the cycle vertices are bounded by their private
neighbours; hence the sum of local independence numbers is at most 3n - 5 + B, where B counts
the outside vertices with local independence number exactly three.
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
lemma closed_card_le_one {α : Type} (G : SimpleGraph α)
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

open scoped Classical in
/-- A vertex of an induced five-cycle in a C4-free graph: its local independence number is at
most two plus the number of its private outside neighbours. -/
theorem cycle_vertex_le {α : Type} [Fintype α] (G : SimpleGraph α)
    (hC : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (f : cycleGraph 5 ↪g G) (i : Fin 5) :
    G.indepNeighborsCard (f i) ≤ 2 + (Finset.univ.filter
      (fun x : α => x ∉ Set.range f ∧ ∀ j, G.Adj x (f j) → j = i)).card := by
  obtain ⟨S, hS, hI, hc⟩ := exists_indepNeighbors G (f i)
  rw [← hc]
  have hA := closed_card_le_one G hC hI (c := f i) (c' := f (i + 1))
    (f.injective.ne (fin5_ne i).1) hS
  have hB := closed_card_le_one G hC hI (c := f i) (c' := f (i - 1))
    (f.injective.ne (fin5_ne i).2.1) hS
  have hsub : S ⊆ (S.filter (fun v => v = f (i + 1) ∨ G.Adj v (f (i + 1)))) ∪
      (S.filter (fun v => v = f (i - 1) ∨ G.Adj v (f (i - 1)))) ∪
      (Finset.univ.filter (fun x : α => x ∉ Set.range f ∧ ∀ j, G.Adj x (f j) → j = i)) := by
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
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvr, ?_⟩)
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
      (Finset.univ.filter (fun x : α => x ∉ Set.range f ∧ ∀ j, G.Adj x (f j) → j = i))
  have h3 := Finset.card_union_le (S.filter (fun v => v = f (i + 1) ∨ G.Adj v (f (i + 1))))
      (S.filter (fun v => v = f (i - 1) ∨ G.Adj v (f (i - 1))))
  omega

open scoped Classical in
/-- Case of a dominating induced five-cycle in a C4-free graph: the sum of the local
independence numbers is at most `3 n - 5 + B`, where `B` is the number of vertices outside
the cycle whose local independence number equals three. -/
theorem caseA_sum_bound {α : Type} [Fintype α] (G : SimpleGraph α)
    (hC : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (f : cycleGraph 5 ↪g G) (hd : G.IsDominating (Set.range f)) :
    ∑ v, G.indepNeighborsCard v + 5 ≤ 3 * Fintype.card α + (Finset.univ.filter
      (fun x : α => x ∉ Set.range f ∧ G.indepNeighborsCard x = 3)).card := by
  obtain ⟨C, hCdef⟩ : ∃ C : Finset α, C = Finset.univ.image f := ⟨_, rfl⟩
  have hmemC : ∀ x, x ∈ C ↔ x ∈ Set.range f := by
    intro x
    rw [hCdef]
    simp
  have hcardC : C.card = 5 := by
    rw [hCdef, Finset.card_image_of_injective _ f.injective]
    simp
  have hsplit : C.card + Cᶜ.card = Fintype.card α := Finset.card_add_card_compl C
  have hO : ∑ i : Fin 5, (Finset.univ.filter
      (fun x : α => x ∉ Set.range f ∧ ∀ j, G.Adj x (f j) → j = i)).card ≤ Cᶜ.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) (fun p hp q hq hpq => ?_)
    · have h := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1
      exact Finset.mem_coe.mpr (Finset.mem_compl.mpr (fun hm => h ((hmemC _).mp hm)))
    · have hp' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      have hq' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
      have hpq' : p.2 = q.2 := hpq
      rcases hd p.2 with h | ⟨w, ⟨j, hj⟩, hw⟩
      · exact (hp'.1 h).elim
      · have e1 : j = p.1 := hp'.2 j (hj ▸ hw)
        have e2 : j = q.1 := hq'.2 j (by rw [← hpq', hj]; exact hw)
        exact Sigma.ext (e1.symm.trans e2) (heq_of_eq hpq')
  have hcyc : ∑ v ∈ C, G.indepNeighborsCard v = ∑ i : Fin 5, G.indepNeighborsCard (f i) := by
    rw [hCdef]
    exact Finset.sum_image (fun a _ b _ h => f.injective h)
  have h1 : ∑ i : Fin 5, G.indepNeighborsCard (f i) ≤ ∑ i : Fin 5, (2 + (Finset.univ.filter
      (fun x : α => x ∉ Set.range f ∧ ∀ j, G.Adj x (f j) → j = i)).card) :=
    Finset.sum_le_sum (fun i _ => cycle_vertex_le G hC f i)
  have h1' : ∑ i : Fin 5, (2 + (Finset.univ.filter
      (fun x : α => x ∉ Set.range f ∧ ∀ j, G.Adj x (f j) → j = i)).card) =
      10 + ∑ i : Fin 5, (Finset.univ.filter
      (fun x : α => x ∉ Set.range f ∧ ∀ j, G.Adj x (f j) → j = i)).card := by
    rw [Finset.sum_add_distrib]
    simp
  have h2 : ∑ v ∈ Cᶜ, G.indepNeighborsCard v ≤
      ∑ v ∈ Cᶜ, (2 + if G.indepNeighborsCard v = 3 then 1 else 0) := by
    refine Finset.sum_le_sum (fun v hv => ?_)
    have h := outside_indep_le_three G hC f hd v
      (fun h => Finset.mem_compl.mp hv ((hmemC v).mpr h))
    split_ifs <;> omega
  have h2' : ∑ v ∈ Cᶜ, (2 + if G.indepNeighborsCard v = 3 then 1 else 0) =
      2 * Cᶜ.card + (Cᶜ.filter (fun v => G.indepNeighborsCard v = 3)).card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_filter, mul_comm]
  have hB : Cᶜ.filter (fun v => G.indepNeighborsCard v = 3) = Finset.univ.filter
      (fun x : α => x ∉ Set.range f ∧ G.indepNeighborsCard x = 3) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and, hmemC]
  have htot : ∑ v, G.indepNeighborsCard v =
      ∑ v ∈ C, G.indepNeighborsCard v + ∑ v ∈ Cᶜ, G.indepNeighborsCard v :=
    (Finset.sum_add_sum_compl C _).symm
  rw [← hB]
  omega

open scoped Classical in
/-- Case of a dominating induced five-cycle: if at most five vertices outside the cycle have
local independence number three, then the average local independence number is at most 3. -/
theorem caseA_l_le_three {α : Type} [Fintype α] [Nonempty α]
    (G : SimpleGraph α)
    (hC : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (f : cycleGraph 5 ↪g G) (hd : G.IsDominating (Set.range f))
    (hB : (Finset.univ.filter
      (fun x : α => x ∉ Set.range f ∧ G.indepNeighborsCard x = 3)).card ≤ 5) :
    G.l ≤ 3 := by
  have hs := caseA_sum_bound G hC f hd
  have hs' : ∑ v, G.indepNeighborsCard v ≤ 3 * Fintype.card α := by omega
  have hpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  change (∑ x, (G.indepNeighborsCard x : ℝ)) / (Fintype.card α : ℝ) ≤ (3 : ℝ)
  exact (div_le_iff₀ hpos).mpr (by exact_mod_cast hs')

end OMA.W133SplitA
