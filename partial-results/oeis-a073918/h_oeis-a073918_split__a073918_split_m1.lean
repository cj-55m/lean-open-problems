import OMAStatements.S_oeis_a073918
import Mathlib

namespace OMA.A073918Split
open OMA.S_oeis_a073918

/-- If no admissible prime exists for `k`, then `a k = 0` and every divisibility holds. -/
theorem empty_case (k N : ℕ)
    (h : {p : ℕ | p.Prime ∧ Squarefree (p - 1) ∧ (p - 1).primeFactors.card = k} = ∅) :
    N ∣ a k - 1 := by
  unfold a
  rw [h]
  simp

/-- When an admissible prime exists, `a k` is itself admissible. -/
theorem a_mem (k : ℕ)
    (h : {p : ℕ | p.Prime ∧ Squarefree (p - 1) ∧ (p - 1).primeFactors.card = k}.Nonempty) :
    (a k).Prime ∧ Squarefree (a k - 1) ∧ (a k - 1).primeFactors.card = k :=
  Nat.sInf_mem h

/-- For `k > 0`, `a k - 1` is even. -/
theorem two_dvd (k : ℕ) (hk : 0 < k) : 2 ∣ a k - 1 := by
  rcases Set.eq_empty_or_nonempty
    {p : ℕ | p.Prime ∧ Squarefree (p - 1) ∧ (p - 1).primeFactors.card = k} with h | h
  · exact empty_case k 2 h
  · obtain ⟨hp, -, hc⟩ := a_mem k h
    rcases hp.eq_two_or_odd' with h2 | hodd
    · rw [h2] at hc
      simp at hc
      omega
    · obtain ⟨t, ht⟩ := hodd
      exact ⟨t, by omega⟩

/-- The case `m = 1` of `main`. -/
theorem main_m1 : ∃ K : ℕ, ∀ k > K,
    primorial (Nat.nth Nat.Prime (1 - 1)) ∣ a k - 1 := by
  refine ⟨0, fun k hk => ?_⟩
  have h2 : primorial (Nat.nth Nat.Prime (1 - 1)) = 2 := by
    simp [Nat.nth_prime_zero_eq_two]
  rw [h2]
  exact two_dvd k hk

/-- Reduction: `main` follows from the cases `m ≥ 2`. -/
theorem main_of_ge_two
    (H : ∀ m : ℕ, 2 ≤ m → ∃ K : ℕ, ∀ k > K,
      primorial (Nat.nth Nat.Prime (m - 1)) ∣ a k - 1) :
    ∀ m : ℕ, 0 < m → ∃ K : ℕ, ∀ k > K,
      primorial (Nat.nth Nat.Prime (m - 1)) ∣ a k - 1 := by
  intro m hm
  rcases Nat.lt_or_ge m 2 with h | h
  · have : m = 1 := by omega
    subst this
    exact main_m1
  · exact H m h

end OMA.A073918Split
