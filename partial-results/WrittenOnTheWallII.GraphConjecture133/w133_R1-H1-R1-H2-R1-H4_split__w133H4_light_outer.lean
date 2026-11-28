import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1
import Mathlib

/-!
Partial results for step conjecture133.R1.H1.R1.H2.R1.H4 (radius two, gap at least four).

* `excess_bound`: for a connected C4-free graph of radius at most two with a center `c`
  of degree `k` and `ch` outer vertices (neither `c` nor adjacent to `c`), if
  `S + 2 * k + ch ≤ d * (k + ch + 1)` where `S` is the sum of `l` over the outer vertices,
  then `G.l ≤ d`.
* `H4_light_outer`: H4 holds for every graph having a center all of whose outer vertices
  satisfy `l u + 3 ≤ path`.
-/

namespace OMA.W133H4Split
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1

open private Branches roots children branch exists_branches partition_counts root_count
  parent_count branch_sum l_le_of_sum penalty child_count_roots from
  OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1

variable {α : Type} [Fintype α] [DecidableEq α]

theorem excess_bound (G : SimpleGraph α) [Nonempty α] [DecidableRel G.Adj]
    (hG : G.Connected)
    (hc : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hr : G.radius.toNat ≤ 2)
    {c : α} (hcenter : G.eccent c = G.radius) {d : ℕ}
    (hex : (∑ x ∈ univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x), indepNeighborsCard G x)
        + 2 * (univ.filter (G.Adj c)).card
        + (univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x)).card
      ≤ d * ((univ.filter (G.Adj c)).card
        + (univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x)).card + 1)) :
    G.l ≤ (d : ℝ) := by
  obtain ⟨B, hB⟩ := exists_branches G hG hcenter hr
  subst hB
  obtain ⟨hcount, hsum⟩ := partition_counts B
  have hroot := root_count B
  have hpa : ∑ a ∈ roots B, indepNeighborsCard G a ≤
      (children B).card + (roots B).card := by
    have hl : ∑ a ∈ roots B, indepNeighborsCard G a ≤
        ∑ a ∈ roots B, ((branch B a).card + 1) :=
      sum_le_sum (fun a ha => Nat.le_trans (Nat.le_add_right _ _)
        (parent_count B hc (by simpa [roots] using ha)))
    simpa [sum_add_distrib, branch_sum B] using hl
  have hex' : (∑ x ∈ children B, indepNeighborsCard G x) + 2 * (roots B).card
      + (children B).card ≤ d * ((roots B).card + (children B).card + 1) := hex
  apply l_le_of_sum G
  rw [hsum, ← hcount]
  omega

/-- Outer vertices with `l u ≥ d` are `heavy`; each exceeds `d - 1` by at most `k + 1 - d`
where `k` is the degree of the center.  If the heavy outer vertices are few, `G.l ≤ d`. -/
theorem few_heavy_bound (G : SimpleGraph α) [Nonempty α] [DecidableRel G.Adj]
    (hG : G.Connected)
    (hc : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hr : G.radius.toNat ≤ 2)
    {c : α} (hcenter : G.eccent c = G.radius) {e : ℕ}
    (hfew : (univ.filter (fun x => (x ≠ c ∧ ¬ G.Adj c x) ∧ e + 2 ≤ indepNeighborsCard G x)).card
        * ((univ.filter (G.Adj c)).card - (e + 1))
      ≤ e + 2 + e * (univ.filter (G.Adj c)).card) :
    G.l ≤ ((e + 2 : ℕ) : ℝ) := by
  classical
  apply excess_bound G hG hc hr hcenter
  have hchild : ∀ x ∈ univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x),
      indepNeighborsCard G x ≤ (univ.filter (G.Adj c)).card := by
    intro x hx
    obtain ⟨B, hB⟩ := exists_branches G hG hcenter hr
    subst hB
    exact child_count_roots B hc (mem_filter.mp hx).2
  have hS : ∑ x ∈ univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x), indepNeighborsCard G x ≤
      ∑ x ∈ univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x),
        ((e + 1) + if e + 2 ≤ indepNeighborsCard G x then
          ((univ.filter (G.Adj c)).card - (e + 1)) else 0) := by
    apply sum_le_sum
    intro x hx
    have := hchild x hx
    split_ifs <;> omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul,
    filter_filter] at hS
  generalize (univ.filter (fun x => (x ≠ c ∧ ¬ G.Adj c x) ∧
    e + 2 ≤ indepNeighborsCard G x)).card * ((univ.filter (G.Adj c)).card - (e + 1)) = t
    at hS hfew
  generalize (univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x)).card = ch at hS ⊢
  generalize (univ.filter (G.Adj c)).card = k at hfew ⊢
  generalize (∑ x ∈ univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x), indepNeighborsCard G x) = S
    at hS ⊢
  nlinarith [hS, hfew]

theorem H4_few_heavy {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hc : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hr : G.radius.toNat = 2) (hp : 6 ≤ G.path)
    (hfew : ∃ c, G.eccent c = G.radius ∧
      (univ.filter (fun x => (x ≠ c ∧ ¬ G.Adj c x) ∧ G.path - 2 ≤ G.indepNeighborsCard x)).card
        * ((univ.filter (G.Adj c)).card - (G.path - 3))
      ≤ G.path - 2 + (G.path - 4) * (univ.filter (G.Adj c)).card) :
    (G.radius.toNat : ℝ) + G.l ≤ (G.path : ℝ) := by
  obtain ⟨c, hcenter, hf⟩ := hfew
  obtain ⟨q, hq⟩ : ∃ q, G.path = q + 6 := ⟨G.path - 6, by omega⟩
  rw [hq] at hf ⊢
  have e1 : q + 6 - 3 = q + 2 + 1 := by omega
  have e2 : q + 6 - 4 = q + 2 := by omega
  have e3 : q + 6 - 2 = q + 2 + 2 := by omega
  rw [e1, e2, e3] at hf
  have key := few_heavy_bound G hG hc hr.le hcenter (e := q + 2) hf
  rw [hr]
  push_cast at key ⊢
  linarith

theorem H4_light_outer {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hG : G.Connected)
    (hc : ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hr : G.radius.toNat = 2) (hp : 6 ≤ G.path)
    (hlight : ∃ c, G.eccent c = G.radius ∧
      ∀ u, u ≠ c → ¬ G.Adj c u → G.indepNeighborsCard u + 3 ≤ G.path) :
    (G.radius.toNat : ℝ) + G.l ≤ (G.path : ℝ) := by
  classical
  obtain ⟨c, hcenter, hl⟩ := hlight
  have key : G.l ≤ ((G.path - 2 : ℕ) : ℝ) := by
    apply excess_bound G hG hc hr.le hcenter
    have hS : ∑ x ∈ univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x), indepNeighborsCard G x ≤
        ∑ _x ∈ univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x), (G.path - 3) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨h1, h2⟩ := (mem_filter.mp hx).2
      have := hl x h1 h2
      omega
    rw [sum_const, smul_eq_mul] at hS
    generalize (univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x)).card = ch at hS ⊢
    generalize (univ.filter (G.Adj c)).card = k
    generalize (∑ x ∈ univ.filter (fun x => x ≠ c ∧ ¬ G.Adj c x), indepNeighborsCard G x) = S at hS ⊢
    obtain ⟨q, hq⟩ : ∃ q, G.path = q + 6 := ⟨G.path - 6, by omega⟩
    rw [hq] at hS ⊢
    have e1 : q + 6 - 3 = q + 3 := by omega
    have e2 : q + 6 - 2 = q + 4 := by omega
    rw [e1] at hS
    rw [e2]
    nlinarith [Nat.zero_le (q * k), Nat.zero_le (q * ch), Nat.zero_le k, Nat.zero_le ch]
  rw [hr]
  rw [Nat.cast_sub (by omega)] at key
  push_cast at key ⊢
  linarith

end OMA.W133H4Split
