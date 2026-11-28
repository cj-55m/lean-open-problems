import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.W133Split
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1

/-- Key local lemma (residual): in a connected C4-free graph with radius 4 and path number 7,
a vertex has at most three pairwise nonadjacent neighbours that each have a neighbour
outside the closed neighbourhood of that vertex. -/
def KeyLemma : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    G.radius.toNat = 4 → G.path = 7 →
    ∀ (v : α) (S : Finset α), (∀ x ∈ S, G.Adj v x) → G.IsIndepSet (S : Set α) →
      (∀ x ∈ S, ∃ w, G.Adj x w ∧ w ≠ v ∧ ¬ G.Adj v w) → S.card ≤ 3

theorem h2_of_key : KeyLemma →
    OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1.H2 := by
  intro hK α _ _ _ G hG hc hr hp _ _
  classical
  let dead : α → Prop := fun x => ∀ a b, G.Adj x a → G.Adj x b → a = b ∨ G.Adj a b
  let Dead : Finset α := univ.filter dead
  have hA : ∀ v, dead v → indepNeighborsCard G v ≤ 1 := by
    intro v hd
    obtain ⟨S, hSA, hSI, hSc⟩ := exists_indepNeighbors G v
    rw [← hSc, Finset.card_le_one]
    intro a ha b hb
    rcases hd a b (hSA a ha) (hSA b hb) with h | h
    · exact h
    · by_contra hne
      exact hSI ha hb hne h
  have hB : ∀ v, indepNeighborsCard G v ≤ 3 + (Dead.bipartiteAbove G.Adj v).card := by
    intro v
    obtain ⟨S, hSA, hSI, hSc⟩ := exists_indepNeighbors G v
    have h1 : (S.filter dead).card ≤ (Dead.bipartiteAbove G.Adj v).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hxS, hxd⟩ := mem_filter.mp hx
      simp only [Finset.bipartiteAbove, mem_filter, Dead, mem_univ, true_and]
      exact ⟨hxd, hSA x hxS⟩
    have h2 : (S.filter (fun x => ¬ dead x)).card ≤ 3 := by
      apply hK G hG hc hr hp v
      · intro x hx
        exact hSA x (mem_filter.mp hx).1
      · intro a ha b hb hab
        exact hSI (mem_filter.mp (mem_coe.mp ha)).1 (mem_filter.mp (mem_coe.mp hb)).1 hab
      · intro x hx
        obtain ⟨hxS, hxd⟩ := mem_filter.mp hx
        have hvx := hSA x hxS
        simp only [dead] at hxd
        push Not at hxd
        obtain ⟨a, b, hxa, hxb, hab, hnab⟩ := hxd
        by_contra hno
        push Not at hno
        by_cases hav : a = v
        · subst hav
          exact hnab (hno b hxb (fun h => hab h.symm))
        by_cases hbv : b = v
        · subst hbv
          exact hnab (hno a hxa hav).symm
        have hva := hno a hxa hav
        have hvb := hno b hxb hbv
        exact hc ⟨v, a, x, b, fun h => hav h.symm, hvx.ne, fun h => hbv h.symm, hxa.ne.symm, hab,
          hxb.ne, hva, hxa.symm, hxb, hvb.symm⟩
    have hs : (S.filter dead).card + (S.filter (fun x => ¬ dead x)).card = S.card :=
      card_filter_add_card_filter_not _
    omega
  have hC : ∀ x ∈ Dead, ((univ : Finset α).bipartiteBelow G.Adj x).card ≤ 2 := by
    intro x hx
    have hxd : dead x := (mem_filter.mp hx).2
    by_contra hlt
    have h3 : 2 < ((univ : Finset α).bipartiteBelow G.Adj x).card := by omega
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h3
    simp only [Finset.bipartiteBelow, mem_filter, mem_univ, true_and] at ha hb hc'
    have hab' : G.Adj a b := (hxd a b ha.symm hb.symm).resolve_left hab
    have hbc' : G.Adj b c := (hxd b c hb.symm hc'.symm).resolve_left hbc
    exact hc ⟨x, a, b, c, ha.ne.symm, hb.ne.symm, hc'.ne.symm, hab, hac, hbc,
      ha.symm, hab', hbc', hc'⟩
  have hdouble : ∑ v, (Dead.bipartiteAbove G.Adj v).card ≤ 2 * Dead.card := by
    rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    calc ∑ x ∈ Dead, ((univ : Finset α).bipartiteBelow G.Adj x).card
        ≤ ∑ _x ∈ Dead, 2 := sum_le_sum hC
      _ = 2 * Dead.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have hpt : ∀ v, indepNeighborsCard G v + (if dead v then 2 else 0) ≤
      3 + (Dead.bipartiteAbove G.Adj v).card := by
    intro v
    by_cases hd : dead v
    · have := hA v hd
      simp only [if_pos hd]
      omega
    · have := hB v
      simp only [if_neg hd]
      omega
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ (univ : Finset α)) => hpt v)
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, card_univ] at hsum
  have hite : ∑ v : α, (if dead v then 2 else 0) = 2 * Dead.card := by
    rw [Finset.sum_ite, sum_const, sum_const_zero, smul_eq_mul, add_zero, Nat.mul_comm]
  rw [hite] at hsum
  have htot : ∑ x, indepNeighborsCard G x ≤ 3 * Fintype.card α := by omega
  have hpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  change (∑ x, (indepNeighborsCard G x : ℝ)) / (Fintype.card α : ℝ) ≤ 3
  exact (div_le_iff₀ hpos).mpr (by exact_mod_cast htot)

end OMA.W133Split
