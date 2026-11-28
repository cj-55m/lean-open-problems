import Mathlib

namespace OMA.Mo211283Partial

def f (k : ℕ) : ℕ := (Nat.digits 10 (2 ^ k)).sum

lemma f_mod (k : ℕ) : f k % 9 = 2 ^ k % 9 := (Nat.modEq_nine_digits_sum (2 ^ k)).symm

lemma pow_mod (k : ℕ) : 2 ^ k % 9 = 1 ∨ 2 ^ k % 9 = 2 ∨ 2 ^ k % 9 = 4 ∨ 2 ^ k % 9 = 8 ∨
    2 ^ k % 9 = 7 ∨ 2 ^ k % 9 = 5 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

lemma f_step (k : ℕ) : f (k + 1) % 9 = (2 * f k) % 9 := by
  rw [f_mod, pow_succ, Nat.mul_mod, ← f_mod]; omega

lemma f_upper (m : ℕ) (hm : 0 < m) : f (30 * m) ≤ 108 * m := by
  have hlen : (Nat.digits 10 (2 ^ (30 * m))).length ≤ 12 * m := by
    rw [Nat.digits_length_le_iff (by norm_num : 1 < 10)]
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hs : (Nat.digits 10 (2 ^ (30 * m))).sum ≤ (Nat.digits 10 (2 ^ (30 * m))).length • 9 :=
    List.sum_le_card_nsmul _ 9 (fun x hx => by
      have := Nat.digits_lt_base (by norm_num : 1 < 10) hx; omega)
  unfold f
  simp only [smul_eq_mul] at hs
  omega

/-- The case `n = 2` of mo-211283. -/
theorem case_two :
    Set.Infinite {k : ℕ | (Nat.digits 10 (2 ^ (k + 1))).sum < (Nat.digits 10 (2 ^ k)).sum} := by
  intro hfin
  obtain ⟨K, hK⟩ := hfin.bddAbove
  have mono : ∀ k, K < k → f k ≤ f (k + 1) := by
    intro k hk
    by_contra h
    have : k ∈ {k : ℕ | (Nat.digits 10 (2 ^ (k + 1))).sum < (Nat.digits 10 (2 ^ k)).sum} := by
      simpa [f] using h
    have := hK this
    omega
  have six : ∀ k, K < k → f k + 27 ≤ f (k + 6) := by
    intro k hk
    have m0 := mono k hk
    have m1 := mono (k + 1) (by omega)
    have m2 := mono (k + 2) (by omega)
    have m3 := mono (k + 3) (by omega)
    have m4 := mono (k + 4) (by omega)
    have m5 := mono (k + 5) (by omega)
    have s0 := f_step k
    have s1 := f_step (k + 1)
    have s2 := f_step (k + 2)
    have s3 := f_step (k + 3)
    have s4 := f_step (k + 4)
    have s5 := f_step (k + 5)
    have h0 := pow_mod k
    rw [← f_mod] at h0
    simp only [show k + 1 + 1 = k + 2 from rfl, show k + 2 + 1 = k + 3 from rfl,
      show k + 3 + 1 = k + 4 from rfl, show k + 4 + 1 = k + 5 from rfl,
      show k + 5 + 1 = k + 6 from rfl] at *
    rcases h0 with h | h | h | h | h | h <;> omega
  have lower : ∀ j, 27 * j ≤ f (6 * (K + 1) + 6 * j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := six (6 * (K + 1) + 6 * j) (by omega)
      rw [show 6 * (K + 1) + 6 * (j + 1) = 6 * (K + 1) + 6 * j + 6 by ring]
      omega
  have h1 := lower (4 * (K + 1) + 5)
  have h2 := f_upper (K + 2) (by omega)
  rw [show 6 * (K + 1) + 6 * (4 * (K + 1) + 5) = 30 * (K + 2) by ring] at h1
  omega

end OMA.Mo211283Partial
