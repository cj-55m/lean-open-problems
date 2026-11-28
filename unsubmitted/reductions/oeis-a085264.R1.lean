import OMAStatements.S_oeis_a085264
import Mathlib

-- Reduction of the A085264 table conjectures (positive square plus squarefree) to:
-- qualitative growth of the representation count (Estermann), one explicit threshold,
-- attainment of every value above 100, and a finite decidable table check below 187425.

namespace OMA.R_oeis_a085264_R1
open OMA.S_oeis_a085264

/-- Growth (Estermann 1931, qualitative form): the representation count tends to infinity. -/
def H1 : Prop :=
  ∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, N < n → j < representations n

/-- Every value above 100 is attained by the representation count. -/
def H2 : Prop :=
  ∀ j : ℕ, 100 < j → ∃ n : ℕ, representations n = j

/-- Explicit threshold: beyond 187425 the representation count exceeds 100. -/
def H3 : Prop :=
  ∀ n : ℕ, 187425 < n → 100 < representations n

/-- Finite decidable table check on the range 1..187425: each printed last occurrence has the
right count and no later number in the range has it, and each printed frequency is the number
of n in the range with that count. -/
def H4 : Prop :=
  (∀ i : Fin lastTable.length,
    representations (lastTable.get i) = i.val ∧
    ∀ n : ℕ, lastTable.get i < n → n ≤ 187425 → representations n ≠ i.val) ∧
  (∀ i : Fin frequencyTable.length,
    ((Finset.Icc 1 187425).filter (fun n => representations n = i.val)).card
      = frequencyTable.get i)

theorem rep_zero : representations 0 = 0 := by
  simp [representations]

theorem rep_one : representations 1 = 0 := by
  decide +kernel

theorem rep_thirteen : representations 13 = 0 := by
  decide +kernel

theorem last_len : lastTable.length = 81 := by decide

theorem freq_len : frequencyTable.length = 101 := by decide

theorem last_pos : ∀ i : Fin lastTable.length, 0 < lastTable.get i := by
  decide +kernel

theorem freq_pos : ∀ i : Fin frequencyTable.length, 0 < frequencyTable.get i := by
  decide +kernel

/-- Growth gives finiteness of every level. -/
theorem fin_of_grow (hgrow : H1) (j : ℕ) : (level j).Finite := by
  obtain ⟨N, hN⟩ := hgrow j
  refine (Set.finite_Iic N).subset ?_
  intro n hn
  by_contra h
  have h1 : N < n := by simpa using h
  have h2 := hN n h1
  have h3 : representations n = j := hn.2
  omega

/-- With the explicit threshold, every level up to 100 is a finite filtered range. -/
theorem level_eq (hB : H3) (j : ℕ) (hj : j ≤ 100) :
    level j = ↑((Finset.Icc 1 187425).filter (fun n => representations n = j)) := by
  ext n
  simp only [level, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h0, hr⟩
    refine ⟨⟨h0, ?_⟩, hr⟩
    by_contra hlt
    have := hB n (by omega)
    omega
  · rintro ⟨⟨h0, _⟩, hr⟩
    exact ⟨h0, hr⟩

/-- Every level is nonempty: below 101 by the frequency table, above by H2. -/
theorem level_nonempty (h2 : H2) (h3 : H3) (h4 : H4) (j : ℕ) : (level j).Nonempty := by
  by_cases hj : j ≤ 100
  · rw [level_eq h3 j hj]
    have hlt : j < frequencyTable.length := by rw [freq_len]; omega
    have hc := h4.2 ⟨j, hlt⟩
    have hp := freq_pos ⟨j, hlt⟩
    have hcard : 0 < ((Finset.Icc 1 187425).filter (fun n => representations n = j)).card := by
      have hc' : ((Finset.Icc 1 187425).filter (fun n => representations n = j)).card
          = frequencyTable.get ⟨j, hlt⟩ := hc
      omega
    exact Finset.coe_nonempty.mpr (Finset.card_pos.mp hcard)
  · obtain ⟨n, hn⟩ := h2 j (by omega)
    refine ⟨n, ?_, hn⟩
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, rep_zero] at hn
      omega
    · exact h0

/-- The level of count zero is exactly {1, 13}: both lie in it and the table says it has
two elements. -/
theorem level_zero (h3 : H3) (h4 : H4) : level 0 = ({1, 13} : Set ℕ) := by
  rw [level_eq h3 0 (by omega)]
  have hlt : 0 < frequencyTable.length := by rw [freq_len]; omega
  have hc : ((Finset.Icc 1 187425).filter (fun n => representations n = 0)).card
      = frequencyTable.get ⟨0, hlt⟩ := h4.2 ⟨0, hlt⟩
  have h2 : frequencyTable.get ⟨0, hlt⟩ = 2 := rfl
  have hsub : ({1, 13} : Finset ℕ) ⊆
      (Finset.Icc 1 187425).filter (fun n => representations n = 0) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter, Finset.mem_Icc]
    rcases hx with h | h
    · rw [h]; exact ⟨⟨by norm_num, by norm_num⟩, rep_one⟩
    · rw [h]; exact ⟨⟨by norm_num, by norm_num⟩, rep_thirteen⟩
  have heq : ({1, 13} : Finset ℕ) =
      (Finset.Icc 1 187425).filter (fun n => representations n = 0) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hc, h2]
    decide
  rw [← heq]
  simp

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a085264.main := by
  intro h1 h2 h3 h4
  refine ⟨?_, fin_of_grow h1, level_zero h3 h4, ?_, ?_⟩
  · intro j
    obtain ⟨m, hm, hmax⟩ :=
      Set.exists_max_image (level j) id (fin_of_grow h1 j) (level_nonempty h2 h3 h4 j)
    exact ⟨m, hm, fun b hb => hmax b hb⟩
  · intro i
    have hi : i.val < 81 := by
      have hlt := i.isLt
      have hlen := last_len
      omega
    obtain ⟨hrep, hlater⟩ := h4.1 i
    refine ⟨⟨last_pos i, hrep⟩, ?_⟩
    intro n hn
    by_contra hlt
    have hlt' : lastTable.get i < n := by omega
    have hr : representations n = i.val := hn.2
    by_cases hbig : n ≤ 187425
    · exact hlater n hlt' hbig hr
    · have := h3 n (by omega)
      omega
  · intro i
    have hi : i.val ≤ 100 := by
      have hlt := i.isLt
      have hlen := freq_len
      omega
    rw [level_eq h3 i.val hi, Set.ncard_coe_finset]
    exact h4.2 i

end OMA.R_oeis_a085264_R1
