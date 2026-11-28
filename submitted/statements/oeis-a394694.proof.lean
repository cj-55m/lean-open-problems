import OMAStatements.S_oeis_a394694
import Mathlib

namespace OMA.A394694P

open OMA.S_oeis_a394694

/-- Divisors `j` of `m` with `j * j ≤ m + j`. -/
def D (m : ℕ) : Finset ℕ := (Nat.divisors m).filter fun j => j * j ≤ m + j

def L (m : ℕ) : Finset ℕ := (Nat.divisors m).filter fun j => j * j < m

def E (m : ℕ) : Finset ℕ := (Nat.divisors m).filter fun j => j * j = m

def P (m : ℕ) : Finset ℕ := (Nat.divisors m).filter fun j => m < j * j ∧ j * j ≤ m + j

def H (m : ℕ) : Finset ℕ := (Nat.divisors m).filter fun j => m < j * j

theorem a_eq (m : ℕ) (hm : m ≠ 0) : a (m + 1) = (D m).card := by
  unfold a D
  apply Finset.card_nbij' (fun p => p.2) (fun j => (m / j + 1, j))
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨hi1, hi2⟩, hj1, hj2⟩, hji, hT⟩ := hp
    obtain ⟨i, j⟩ := p
    simp only at hi1 hi2 hj1 hj2 hji hT
    obtain ⟨u, rfl⟩ : ∃ u, i = u + 1 := ⟨i - 1, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, j = v + 1 := ⟨j - 1, by omega⟩
    simp only [T, Nat.add_sub_cancel] at hT
    have hm' : m = u * (v + 1) := by linarith
    simp only [Finset.coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq]
    refine ⟨⟨⟨u, by rw [hm']; ring⟩, hm⟩, ?_⟩
    rw [hm']
    nlinarith
  · intro j hj
    simp only [Finset.coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq] at hj
    obtain ⟨⟨⟨q, hq⟩, -⟩, hjj⟩ := hj
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp at hq; exact absurd hq hm
      · exact h
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; simp at hq; exact absurd hq hm
      · exact h
    have hdiv : m / j = q := by rw [hq]; exact Nat.mul_div_cancel_left q hj0
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq, hdiv]
    have hjq : j ≤ q + 1 := by
      have : j * j ≤ j * (q + 1) := by rw [hq] at hjj; linarith
      exact Nat.le_of_mul_le_mul_left this hj0
    obtain ⟨v, rfl⟩ : ∃ v, j = v + 1 := ⟨j - 1, by omega⟩
    refine ⟨⟨⟨by omega, ?_⟩, by omega, ?_⟩, hjq, ?_⟩
    · rw [hq]; nlinarith
    · rw [hq]; nlinarith
    · simp only [T, Nat.add_sub_cancel]
      rw [hq]; ring
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨hi1, hi2⟩, hj1, hj2⟩, hji, hT⟩ := hp
    obtain ⟨i, j⟩ := p
    simp only at hi1 hi2 hj1 hj2 hji hT
    obtain ⟨u, rfl⟩ : ∃ u, i = u + 1 := ⟨i - 1, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, j = v + 1 := ⟨j - 1, by omega⟩
    simp only [T, Nat.add_sub_cancel] at hT
    have hm' : m = (v + 1) * u := by linarith
    simp only [Prod.mk.injEq, and_true]
    rw [hm', Nat.mul_div_cancel_left u (by omega)]
  · intro j _
    rfl

theorem D_split (m : ℕ) : (D m).card = (L m).card + (E m).card + (P m).card := by
  have h1 : D m = (L m ∪ E m) ∪ P m := by
    ext j
    simp only [D, L, E, P, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hd, h⟩
      rcases lt_trichotomy (j * j) m with h' | h' | h'
      · exact Or.inl (Or.inl ⟨hd, h'⟩)
      · exact Or.inl (Or.inr ⟨hd, h'⟩)
      · exact Or.inr ⟨hd, h', h⟩
    · rintro ((⟨hd, h⟩ | ⟨hd, h⟩) | ⟨hd, h, h'⟩)
      · exact ⟨hd, by omega⟩
      · exact ⟨hd, by omega⟩
      · exact ⟨hd, h'⟩
  rw [h1, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [L, E, Finset.mem_filter] at hj hj'
    omega
  · rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [L, E, P, Finset.mem_union, Finset.mem_filter] at hj hj'
    omega

theorem div_split (m : ℕ) : (Nat.divisors m).card = (L m).card + (E m).card + (H m).card := by
  have h1 : Nat.divisors m = (L m ∪ E m) ∪ H m := by
    ext j
    simp only [L, E, H, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hd
      rcases lt_trichotomy (j * j) m with h' | h' | h'
      · exact Or.inl (Or.inl ⟨hd, h'⟩)
      · exact Or.inl (Or.inr ⟨hd, h'⟩)
      · exact Or.inr ⟨hd, h'⟩
    · rintro ((⟨hd, _⟩ | ⟨hd, _⟩) | ⟨hd, _⟩) <;> exact hd
  rw [h1, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [L, E, Finset.mem_filter] at hj hj'
    omega
  · rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [L, E, H, Finset.mem_union, Finset.mem_filter] at hj hj'
    omega

theorem H_card (m : ℕ) (hm : m ≠ 0) : (H m).card = (L m).card := by
  apply Finset.card_nbij' (fun j => m / j) (fun j => m / j)
  · intro j hj
    simp only [H, Finset.coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq] at hj
    obtain ⟨⟨hd, -⟩, hlt⟩ := hj
    obtain ⟨q, hq⟩ := hd
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp at hq; exact absurd hq hm
      · exact h
    have hdiv : m / j = q := by rw [hq]; exact Nat.mul_div_cancel_left q hj0
    simp only [L, Finset.coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq, hdiv]
    refine ⟨⟨⟨j, by rw [hq]; ring⟩, hm⟩, ?_⟩
    rw [hq] at hlt ⊢
    have : q < j := by nlinarith
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; simp at hq; exact absurd hq hm
      · exact h
    nlinarith
  · intro j hj
    simp only [L, Finset.coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq] at hj
    obtain ⟨⟨hd, -⟩, hlt⟩ := hj
    obtain ⟨q, hq⟩ := hd
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp at hq; exact absurd hq hm
      · exact h
    have hdiv : m / j = q := by rw [hq]; exact Nat.mul_div_cancel_left q hj0
    simp only [H, Finset.coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq, hdiv]
    refine ⟨⟨⟨j, by rw [hq]; ring⟩, hm⟩, ?_⟩
    rw [hq] at hlt ⊢
    have : j < q := by nlinarith
    nlinarith
  · intro j hj
    simp only [H, Finset.coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq] at hj
    exact Nat.div_div_self hj.1.1 hm
  · intro j hj
    simp only [L, Finset.coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq] at hj
    exact Nat.div_div_self hj.1.1 hm

open Classical in
theorem E_card (m : ℕ) (hm : m ≠ 0) :
    (E m).card = if IsSquare m then 1 else 0 := by
  split_ifs with hs
  · obtain ⟨s, hs⟩ := hs
    rw [Finset.card_eq_one]
    refine ⟨s, ?_⟩
    ext j
    simp only [E, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      rw [hs] at h
      exact Nat.mul_self_inj.mp h
    · rintro rfl
      exact ⟨⟨⟨j, hs⟩, hm⟩, hs.symm⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    simp only [E, Finset.mem_filter] at hj
    exact hs ⟨j, hj.2.symm⟩

open Classical in
theorem P_card (m : ℕ) (hm : m ≠ 0) :
    (P m).card = if IsPronic m then 1 else 0 := by
  split_ifs with hp
  · obtain ⟨k, hk⟩ := hp
    rw [Finset.card_eq_one]
    refine ⟨k + 1, ?_⟩
    ext j
    simp only [P, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h1, h2⟩
      rw [hk] at h1 h2
      have hkj : k < j := by nlinarith
      by_contra hne
      have : k + 2 ≤ j := by omega
      nlinarith
    · rintro rfl
      refine ⟨⟨⟨k, by rw [hk]; ring⟩, hm⟩, ?_, ?_⟩
      · rw [hk]; nlinarith
      · rw [hk]; nlinarith
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    simp only [P, Finset.mem_filter, Nat.mem_divisors] at hj
    obtain ⟨⟨⟨q, hq⟩, -⟩, h1, h2⟩ := hj
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp at hq; exact absurd hq hm
      · exact h
    rw [hq] at h1 h2
    have hqj : q < j := by nlinarith
    have hjq : j ≤ q + 1 := by
      have : j * j ≤ j * (q + 1) := by linarith
      exact Nat.le_of_mul_le_mul_left this hj0
    apply hp
    refine ⟨q, ?_⟩
    rw [hq, show j = q + 1 by omega]
    ring

theorem not_sq_and_pronic (m : ℕ) (hm : m ≠ 0) (hs : IsSquare m) (hp : IsPronic m) : False := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨k, hk⟩ := hp
  rw [hk] at hs
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hk; exact absurd hk hm
    · exact h
  have h1 : k < s := by nlinarith
  have h2 : s < k + 1 := by nlinarith
  omega

open Classical in
theorem main_proof : ∀ n : ℕ, 2 ≤ n →
    (a n : ℚ) = ((Nat.divisors (n - 1)).card : ℚ) / 2 + e n := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m ≠ 0 := by omega
  simp only [Nat.add_sub_cancel]
  rw [a_eq m hm, D_split, div_split, H_card m hm, E_card m hm, P_card m hm]
  have he : e (m + 1) = if IsSquare m then 1 / 2 else if IsPronic m then 1 else 0 := rfl
  rw [he]
  by_cases hs : IsSquare m
  · have hp : ¬ IsPronic m := fun hp => not_sq_and_pronic m hm hs hp
    rw [if_pos hs, if_pos hs, if_neg hp]
    push_cast
    ring
  · rw [if_neg hs, if_neg hs]
    by_cases hp : IsPronic m
    · rw [if_pos hp, if_pos hp]
      push_cast
      ring
    · rw [if_neg hp, if_neg hp]
      push_cast
      ring

end OMA.A394694P

theorem OMA.solution : type_of% @OMA.S_oeis_a394694.main := OMA.A394694P.main_proof
