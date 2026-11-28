import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1
import Mathlib

/-!
Radius four, path number seven, gap three.  The average bound `l ≤ 3` is proved here by a
discharging argument (every vertex whose neighbourhood is a clique sends charge to its at most
two neighbours) from a purely local statement: no vertex has four pairwise nonadjacent
neighbours each having a private neighbour at distance two.  That local statement is split by
the shape of the four distance-two vertices: two of them nonadjacent (`H1`), or all four
pairwise adjacent (`H2`).  The density and large-vertex assumptions of the target are not used.
-/

namespace OMA.W133Legs
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1

/-- Discharging: the local bound on live independent neighbours gives `l ≤ 3`. -/
theorem h2_of_key : (
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    G.radius.toNat = 4 → G.path = 7 →
    ∀ (v : α) (S : Finset α), (∀ x ∈ S, G.Adj v x) → G.IsIndepSet (S : Set α) →
      (∀ x ∈ S, ∃ w, G.Adj x w ∧ w ≠ v ∧ ¬ G.Adj v w) → S.card ≤ 3) →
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


end OMA.W133Legs

namespace OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H2_R1

open SimpleGraph Finset

/-- Four legs `v - xi - wi` at a vertex `v` (the `xi` pairwise nonadjacent neighbours of `v`,
each `wi` at distance two from `v`) cannot occur when two of the far ends are nonadjacent. -/
def H1 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    G.radius.toNat = 4 → G.path = 7 →
    ∀ (v x1 x2 x3 x4 w1 w2 w3 w4 : α),
      G.Adj v x1 → G.Adj v x2 → G.Adj v x3 → G.Adj v x4 →
      x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 →
      ¬ G.Adj x1 x2 → ¬ G.Adj x1 x3 → ¬ G.Adj x1 x4 →
      ¬ G.Adj x2 x3 → ¬ G.Adj x2 x4 → ¬ G.Adj x3 x4 →
      G.Adj x1 w1 → G.Adj x2 w2 → G.Adj x3 w3 → G.Adj x4 w4 →
      w1 ≠ v → w2 ≠ v → w3 ≠ v → w4 ≠ v →
      ¬ G.Adj v w1 → ¬ G.Adj v w2 → ¬ G.Adj v w3 → ¬ G.Adj v w4 →
      ¬ G.Adj w1 w2 → False

/-- Four such legs cannot occur when the four far ends are pairwise adjacent. -/
def H2 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    G.radius.toNat = 4 → G.path = 7 →
    ∀ (v x1 x2 x3 x4 w1 w2 w3 w4 : α),
      G.Adj v x1 → G.Adj v x2 → G.Adj v x3 → G.Adj v x4 →
      x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 →
      ¬ G.Adj x1 x2 → ¬ G.Adj x1 x3 → ¬ G.Adj x1 x4 →
      ¬ G.Adj x2 x3 → ¬ G.Adj x2 x4 → ¬ G.Adj x3 x4 →
      G.Adj x1 w1 → G.Adj x2 w2 → G.Adj x3 w3 → G.Adj x4 w4 →
      w1 ≠ v → w2 ≠ v → w3 ≠ v → w4 ≠ v →
      ¬ G.Adj v w1 → ¬ G.Adj v w2 → ¬ G.Adj v w3 → ¬ G.Adj v w4 →
      G.Adj w1 w2 → G.Adj w1 w3 → G.Adj w1 w4 → G.Adj w2 w3 → G.Adj w2 w4 → G.Adj w3 w4 → False

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  apply OMA.W133Legs.h2_of_key
  intro α _ _ _ G hG hc hr hp v S hSA hSI hfar
  by_contra hcard
  have h4 : 3 < S.card := by omega
  obtain ⟨a, ha⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have h3 : 2 < (S.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨b, c, d, hb, hc', hd, hbc, hbd, hcd⟩ := Finset.two_lt_card_iff.mp h3
  obtain ⟨hba, hb⟩ := Finset.mem_erase.mp hb
  obtain ⟨hca, hc'⟩ := Finset.mem_erase.mp hc'
  obtain ⟨hda, hd⟩ := Finset.mem_erase.mp hd
  have hI : ∀ p q, p ∈ S → q ∈ S → p ≠ q → ¬ G.Adj p q :=
    fun p q hp' hq' hpq => hSI (Finset.mem_coe.mpr hp') (Finset.mem_coe.mpr hq') hpq
  obtain ⟨wa, hawa, hwav, hvwa⟩ := hfar a ha
  obtain ⟨wb, hbwb, hwbv, hvwb⟩ := hfar b hb
  obtain ⟨wc, hcwc, hwcv, hvwc⟩ := hfar c hc'
  obtain ⟨wd, hdwd, hwdv, hvwd⟩ := hfar d hd
  have call : ∀ x1 x2 x3 x4 w1 w2 w3 w4 : α, x1 ∈ S → x2 ∈ S → x3 ∈ S → x4 ∈ S →
      x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 →
      G.Adj x1 w1 → G.Adj x2 w2 → G.Adj x3 w3 → G.Adj x4 w4 →
      w1 ≠ v → w2 ≠ v → w3 ≠ v → w4 ≠ v →
      ¬ G.Adj v w1 → ¬ G.Adj v w2 → ¬ G.Adj v w3 → ¬ G.Adj v w4 →
      ¬ G.Adj w1 w2 → False := by
    intro x1 x2 x3 x4 w1 w2 w3 w4 m1 m2 m3 m4 n12 n13 n14 n23 n24 n34
      a1 a2 a3 a4 f1 f2 f3 f4 g1 g2 g3 g4 hn
    exact h1 G hG hc hr hp v x1 x2 x3 x4 w1 w2 w3 w4
      (hSA x1 m1) (hSA x2 m2) (hSA x3 m3) (hSA x4 m4) n12 n13 n14 n23 n24 n34
      (hI x1 x2 m1 m2 n12) (hI x1 x3 m1 m3 n13) (hI x1 x4 m1 m4 n14)
      (hI x2 x3 m2 m3 n23) (hI x2 x4 m2 m4 n24) (hI x3 x4 m3 m4 n34)
      a1 a2 a3 a4 f1 f2 f3 f4 g1 g2 g3 g4 hn
  have hab : a ≠ b := fun h => hba h.symm
  have hac : a ≠ c := fun h => hca h.symm
  have had : a ≠ d := fun h => hda h.symm
  by_cases e1 : G.Adj wa wb
  swap
  · exact call a b c d wa wb wc wd ha hb hc' hd hab hac had hbc hbd hcd
      hawa hbwb hcwc hdwd hwav hwbv hwcv hwdv hvwa hvwb hvwc hvwd e1
  by_cases e2 : G.Adj wa wc
  swap
  · exact call a c b d wa wc wb wd ha hc' hb hd hac hab had hbc.symm hcd hbd
      hawa hcwc hbwb hdwd hwav hwcv hwbv hwdv hvwa hvwc hvwb hvwd e2
  by_cases e3 : G.Adj wa wd
  swap
  · exact call a d b c wa wd wb wc ha hd hb hc' had hab hac hbd.symm hcd.symm hbc
      hawa hdwd hbwb hcwc hwav hwdv hwbv hwcv hvwa hvwd hvwb hvwc e3
  by_cases e4 : G.Adj wb wc
  swap
  · exact call b c a d wb wc wa wd hb hc' ha hd hbc hba hbd hca hcd had
      hbwb hcwc hawa hdwd hwbv hwcv hwav hwdv hvwb hvwc hvwa hvwd e4
  by_cases e5 : G.Adj wb wd
  swap
  · exact call b d a c wb wd wa wc hb hd ha hc' hbd hba hbc hda hcd.symm hac
      hbwb hdwd hawa hcwc hwbv hwdv hwav hwcv hvwb hvwd hvwa hvwc e5
  by_cases e6 : G.Adj wc wd
  swap
  · exact call c d a b wc wd wa wb hc' hd ha hb hcd hca hbc.symm hda hbd.symm hab
      hcwc hdwd hawa hbwb hwcv hwdv hwav hwbv hvwc hvwd hvwa hvwb e6
  exact h2 G hG hc hr hp v a b c d wa wb wc wd
    (hSA a ha) (hSA b hb) (hSA c hc') (hSA d hd) hab hac had hbc hbd hcd
    (hI a b ha hb hab) (hI a c ha hc' hac) (hI a d ha hd had)
    (hI b c hb hc' hbc) (hI b d hb hd hbd) (hI c d hc' hd hcd)
    hawa hbwb hcwc hdwd hwav hwbv hwcv hwdv hvwa hvwb hvwc hvwd e1 e2 e3 e4 e5 e6

end OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H2_R1
