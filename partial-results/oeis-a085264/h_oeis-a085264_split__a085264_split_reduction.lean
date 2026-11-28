import OMAStatements.S_oeis_a085264
import Mathlib

namespace OMA.A085264Split
open OMA.S_oeis_a085264

/-- growth of the representation count gives finiteness of every level (clause 2). -/
theorem fin_of_grow (hgrow : ∀ j, ∃ N, ∀ n, N < n → j < representations n) (j : ℕ) :
    (level j).Finite := by
  obtain ⟨N, hN⟩ := hgrow j
  refine (Set.finite_Iic N).subset ?_
  intro n hn
  by_contra h
  have h1 : N < n := by simpa using h
  have h2 := hN n h1
  have h3 : representations n = j := hn.2
  omega

/-- growth + surjectivity give a greatest element of every level (clause 1). -/
theorem greatest_of (hgrow : ∀ j, ∃ N, ∀ n, N < n → j < representations n)
    (hsurj : ∀ j, ∃ n, 0 < n ∧ representations n = j) (j : ℕ) :
    ∃ m, IsGreatest (level j) m := by
  have hf := fin_of_grow hgrow j
  have hne : (level j).Nonempty := by
    obtain ⟨n, h⟩ := hsurj j
    exact ⟨n, h⟩
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image (level j) id hf hne
  exact ⟨m, hm, fun b hb => hmax b hb⟩

/-- clause 1 conversely forces surjectivity, so surjectivity is a necessary residual. -/
theorem surj_of_greatest (h : ∀ j : ℕ, ∃ m : ℕ, IsGreatest (level j) m) (j : ℕ) :
    ∃ n, 0 < n ∧ representations n = j := by
  obtain ⟨m, hm, _⟩ := h j
  exact ⟨m, hm⟩

/-- with an explicit threshold every level `j ≤ J` is a decidable finite set. -/
theorem level_eq (B J : ℕ) (hB : ∀ n, B < n → J < representations n) (j : ℕ) (hj : j ≤ J) :
    level j = ↑((Finset.range (B + 1)).filter (fun n => 0 < n ∧ representations n = j)) := by
  ext n
  simp only [level, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_range]
  constructor
  · rintro ⟨h0, hr⟩
    refine ⟨?_, h0, hr⟩
    by_contra hlt
    have := hB n (by omega)
    omega
  · rintro ⟨_, h0, hr⟩
    exact ⟨h0, hr⟩

theorem one_mem : (1 : ℕ) ∈ level 0 := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

theorem thirteen_mem : (13 : ℕ) ∈ level 0 := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

theorem sixtyone_mem : (61 : ℕ) ∈ level 1 := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

/-- Full reduction of `main` to: growth (effective Estermann), surjectivity, the explicit
threshold 187425 for count > 100, and three finite decidable statements below the threshold. -/
theorem main_of
    (hgrow : ∀ j, ∃ N, ∀ n, N < n → j < representations n)
    (hsurj : ∀ j, ∃ n, 0 < n ∧ representations n = j)
    (hB : ∀ n, 187425 < n → 100 < representations n)
    (h0 : ∀ n, n < 187426 → 0 < n → representations n = 0 → n = 1 ∨ n = 13)
    (hlast : ∀ i : Fin lastTable.length,
      IsGreatest (↑((Finset.range (187425 + 1)).filter
        (fun n => 0 < n ∧ representations n = i.val)) : Set ℕ) (lastTable.get i))
    (hfreq : ∀ i : Fin frequencyTable.length,
      ((Finset.range (187425 + 1)).filter
        (fun n => 0 < n ∧ representations n = i.val)).card = frequencyTable.get i) :
    type_of% @OMA.S_oeis_a085264.main := by
  refine ⟨greatest_of hgrow hsurj, fin_of_grow hgrow, ?_, ?_, ?_⟩
  · ext n
    constructor
    · intro hn
      have hlt : n < 187426 := by
        by_contra hlt
        have := hB n (by omega)
        have := hn.2
        omega
      rcases h0 n hlt hn.1 hn.2 with h | h
      · left; exact h
      · right; exact h
    · rintro (h | h)
      · rw [h]; exact one_mem
      · rw [Set.mem_singleton_iff] at h; rw [h]; exact thirteen_mem
  · intro i
    have hi : i.val ≤ 100 := by
      have := i.isLt
      have hl : lastTable.length = 81 := by decide
      omega
    rw [level_eq 187425 100 hB i.val hi]
    exact hlast i
  · intro i
    have hi : i.val ≤ 100 := by
      have := i.isLt
      have hl : frequencyTable.length = 101 := by decide
      omega
    rw [level_eq 187425 100 hB i.val hi, Set.ncard_coe_finset]
    exact hfreq i

end OMA.A085264Split
