import OMAStatements.S_oeis_a307663
import Mathlib

namespace OMA.A307663Proof

open Finset

/-- inner sum without the factor `i` -/
def S (i : ℕ) : ℚ := ∑ j ∈ Finset.range i, (i.choose (j + 1) : ℚ) / ((j : ℚ) + 1)

/-- outer sum -/
def T (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, ((i : ℚ) + 1) * S (i + 1)

theorem sum_choose_succ (i : ℕ) :
    ∑ j ∈ Finset.range (i + 1), ((i + 1).choose (j + 1) : ℚ) = 2 ^ (i + 1) - 1 := by
  have h := Nat.sum_range_choose (i + 1)
  rw [Finset.sum_range_succ'] at h
  have h2 : (∑ j ∈ Finset.range (i + 1), ((i + 1).choose (j + 1) : ℚ)) + 1 = 2 ^ (i + 1) := by
    have := congrArg (fun x : ℕ => (x : ℚ)) h
    simpa using this
  linarith

theorem S_succ (i : ℕ) : S (i + 1) = S i + (2 ^ (i + 1) - 1) / ((i : ℚ) + 1) := by
  have hi : ((i : ℚ) + 1) ≠ 0 := by positivity
  have key : ∀ j : ℕ, ((i + 1).choose (j + 1) : ℚ) / ((j : ℚ) + 1)
      = (i.choose (j + 1) : ℚ) / ((j : ℚ) + 1) + ((i + 1).choose (j + 1) : ℚ) / ((i : ℚ) + 1) := by
    intro j
    have hj : ((j : ℚ) + 1) ≠ 0 := by positivity
    have h1 : ((i + 1).choose (j + 1) : ℚ) = (i.choose j : ℚ) + (i.choose (j + 1) : ℚ) := by
      rw [Nat.choose_succ_succ]; push_cast; ring
    have h2 : ((i : ℚ) + 1) * (i.choose j : ℚ) = ((i + 1).choose (j + 1) : ℚ) * ((j : ℚ) + 1) := by
      have := congrArg (fun x : ℕ => (x : ℚ)) (Nat.add_one_mul_choose_eq i j)
      simpa using this
    have h3 : (i.choose j : ℚ) = ((i + 1).choose (j + 1) : ℚ) * ((j : ℚ) + 1) / ((i : ℚ) + 1) := by
      field_simp
      linarith
    have h4 : ((i + 1).choose (j + 1) : ℚ) / ((j : ℚ) + 1)
        = (i.choose j : ℚ) / ((j : ℚ) + 1) + (i.choose (j + 1) : ℚ) / ((j : ℚ) + 1) := by
      rw [h1]; ring
    rw [h4, add_comm]
    congr 1
    rw [h3]
    field_simp
  unfold S
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib, Finset.sum_range_succ,
    ← Finset.sum_div, sum_choose_succ]
  simp [Nat.choose_succ_self]

theorem T_succ (n : ℕ) : T (n + 1) = T n + ((n : ℚ) + 1) * S (n + 1) := by
  unfold T
  rw [Finset.sum_range_succ]

theorem Icc_eq (n : ℕ) : Finset.Icc 1 n = Finset.Ico (0 + 1) (n + 1) := by
  ext x; simp [Finset.mem_Ico, Finset.mem_Icc]

theorem inner_eq (i : ℕ) :
    ∑ j ∈ Finset.Icc 1 i, (i.choose j : ℚ) * (i : ℚ) / (j : ℚ) = (i : ℚ) * S i := by
  unfold S
  rw [Finset.mul_sum, Finset.range_eq_Ico, Icc_eq, ← Finset.sum_Ico_add']
  refine Finset.sum_congr rfl ?_
  intro j _
  push_cast
  ring

theorem outer_eq (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 i, (i.choose j : ℚ) * (i : ℚ) / (j : ℚ) = T n := by
  unfold T
  rw [Finset.range_eq_Ico, Icc_eq, ← Finset.sum_Ico_add']
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [inner_eq]
  push_cast
  ring

theorem T_closed (n : ℕ) :
    T n = (n : ℚ) * ((n : ℚ) + 1) / 2 * S n - ((n : ℚ) - 2) * 2 ^ n - 2
      + (n : ℚ) * ((n : ℚ) - 1) / 4 := by
  induction n with
  | zero => simp [T, S]
  | succ k ih =>
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    rw [T_succ, ih, S_succ]
    push_cast
    field_simp
    ring

theorem a_eq (m : ℕ) : OMA.S_oeis_a307663.a (m + 1) = (m.factorial : ℚ) * T (m + 1) := by
  unfold OMA.S_oeis_a307663.a
  rw [outer_eq]
  simp

end OMA.A307663Proof

open OMA.A307663Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a307663.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 + 3 = (m + 3) + 1 from rfl, show m + 1 + 2 = (m + 2) + 1 from rfl,
    a_eq, a_eq, a_eq, a_eq]
  rw [show m + 3 + 1 = (m + 3) + 1 from rfl, T_succ (m + 3), T_succ (m + 2), T_succ (m + 1),
    S_succ (m + 3), S_succ (m + 2), S_succ (m + 1), T_closed (m + 1)]
  simp only [Nat.factorial_succ]
  push_cast
  have h1 : ((m : ℚ) + 1 + 1) ≠ 0 := by positivity
  have h2 : ((m : ℚ) + 2 + 1) ≠ 0 := by positivity
  have h3 : ((m : ℚ) + 3 + 1) ≠ 0 := by positivity
  have h4 : ((m : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  ring
