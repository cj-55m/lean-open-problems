import OMAStatements.S_oeis_a341239
import Mathlib

/-!
# OEIS A341239: 1 < r*s*n - a(n) < 3 for a(n) = floor(r * floor(s*n)), r = 1 + √2, s = √2

Proof idea. Write q = √2, m = ⌊q n⌋ and f = q n - m. Then 0 < f < 1, where f > 0 uses the
irrationality of √2 and n ≥ 1. Using q² = 2 one gets the key identity

  r m = (1 + q) m = m + 2 n - q f,   with 0 < q f < 2.

Moreover q f ≠ 1: otherwise q m = 2 n - 1, hence 2 m² = (2 n - 1)², which is impossible by
parity. So exactly one of two cases occurs:

* q f < 1: a(n) = m + 2 n - 1 and r s n - a(n) = (q n + 2 n) - (m + 2 n - 1) = 1 + f, in (1, 2);
* q f > 1: a(n) = m + 2 n - 2 and r s n - a(n) = 2 + f, in (2, 3).

In both cases 1 < r s n - a(n) < 3.
-/

namespace OMA.A341239


/-! ### G1: basic facts about √2 and the fractional part of √2·n -/

/-- L1: defining property of √2. Used by every algebraic identity below. -/
lemma sqrt_two_mul_self : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

/-- L2: crude bounds on √2. Used to bound √2·f in the floor case lemmas. -/
lemma sqrt_two_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have h := sqrt_two_mul_self
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- L3: fractional part of √2·n is strictly positive for n ≥ 1 (irrationality). -/
lemma frac_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < Real.sqrt 2 * (n : ℝ) - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ) := by
  have hle := Int.floor_le (Real.sqrt 2 * (n : ℝ))
  rcases hle.lt_or_eq with h | h
  · linarith
  · exfalso
    have hirr : Irrational (Real.sqrt 2 * (n : ℝ)) :=
      irrational_sqrt_two.mul_natCast (Nat.pos_iff_ne_zero.mp hn)
    exact hirr.ne_int _ h.symm

/-- L4: fractional part is < 1. -/
lemma frac_lt_one (n : ℕ) :
    Real.sqrt 2 * (n : ℝ) - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ) < 1 := by
  have := Int.lt_floor_add_one (Real.sqrt 2 * (n : ℝ))
  linarith

/-- L9: (1+√2)·√2·n = √2·n + 2n. Rewrites the left term of the target difference. -/
lemma rs_identity (n : ℕ) :
    (1 + Real.sqrt 2) * Real.sqrt 2 * (n : ℝ) = Real.sqrt 2 * (n : ℝ) + 2 * (n : ℝ) := by
  have hs := sqrt_two_mul_self
  linear_combination (n : ℝ) * hs

/-! ### G2: parity obstruction and the key identity -/

/-- L5: parity obstruction in ℤ. -/
lemma parity_obstruction (m k : ℤ) : 2 * m ^ 2 ≠ (2 * k - 1) ^ 2 := by
  intro h
  have h2 : (2 * k - 1) ^ 2 = 2 * (2 * k ^ 2 - 2 * k) + 1 := by ring
  rw [h2] at h
  omega

/-- L6: √2·m is never the odd integer 2k-1 (real-number form of L5). -/
lemma sqrt_two_mul_int_ne_odd (m k : ℤ) : Real.sqrt 2 * (m : ℝ) ≠ 2 * (k : ℝ) - 1 := by
  intro h
  have hs := sqrt_two_mul_self
  have h3 : (2 : ℝ) * (m : ℝ) ^ 2 = (2 * (k : ℝ) - 1) ^ 2 := by
    rw [← h]
    linear_combination (-(m : ℝ) ^ 2) * hs
  exact parity_obstruction m k (by exact_mod_cast h3)

/-- L7: key identity r·m = m + 2n - √2·f with f = √2 n - m. -/
lemma key_identity (n : ℕ) :
    (1 + Real.sqrt 2) * (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)
      = (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ) + 2 * (n : ℝ)
        - Real.sqrt 2 * (Real.sqrt 2 * (n : ℝ) - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)) := by
  have hs := sqrt_two_mul_self
  linear_combination (n : ℝ) * hs

/-- L8: √2·f ≠ 1. -/
lemma qf_ne_one (n : ℕ) :
    Real.sqrt 2 * (Real.sqrt 2 * (n : ℝ) - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)) ≠ 1 := by
  intro h
  have hs := sqrt_two_mul_self
  apply sqrt_two_mul_int_ne_odd (⌊Real.sqrt 2 * (n : ℝ)⌋) (n : ℤ)
  push_cast
  linear_combination (n : ℝ) * hs - h

/-! ### G3: the two floor cases and the assembly -/

/-- L10: outer floor in case A (√2·f < 1). -/
lemma floor_caseA (n : ℕ) (hn : 1 ≤ n)
    (h : Real.sqrt 2 * (Real.sqrt 2 * (n : ℝ) - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)) < 1) :
    ⌊(1 + Real.sqrt 2) * (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)⌋
      = ⌊Real.sqrt 2 * (n : ℝ)⌋ + 2 * (n : ℤ) - 1 := by
  have hk := key_identity n
  have hf := frac_pos n hn
  have hb := sqrt_two_bounds
  have hp : 0 < Real.sqrt 2 * (Real.sqrt 2 * (n : ℝ) - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)) :=
    mul_pos (by linarith) hf
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- L11: outer floor in case B (1 < √2·f). -/
lemma floor_caseB (n : ℕ)
    (h : 1 < Real.sqrt 2 * (Real.sqrt 2 * (n : ℝ) - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ))) :
    ⌊(1 + Real.sqrt 2) * (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)⌋
      = ⌊Real.sqrt 2 * (n : ℝ)⌋ + 2 * (n : ℤ) - 2 := by
  have hk := key_identity n
  have hf := frac_lt_one n
  have hb := sqrt_two_bounds
  have hq : 0 < Real.sqrt 2 := by linarith
  have hm := mul_lt_mul_of_pos_left hf hq
  have hp : Real.sqrt 2 * (Real.sqrt 2 * (n : ℝ) - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)) < 2 := by
    linarith
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- L12: the difference is 1+f or 2+f. -/
lemma diff_cases (n : ℕ) (hn : 1 ≤ n) :
    (1 + Real.sqrt 2) * Real.sqrt 2 * (n : ℝ)
        - ((⌊(1 + Real.sqrt 2) * (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)⌋ : ℤ) : ℝ)
      = 1 + (Real.sqrt 2 * (n : ℝ) - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)) ∨
    (1 + Real.sqrt 2) * Real.sqrt 2 * (n : ℝ)
        - ((⌊(1 + Real.sqrt 2) * (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)⌋ : ℤ) : ℝ)
      = 2 + (Real.sqrt 2 * (n : ℝ) - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)) := by
  have hr := rs_identity n
  rcases lt_or_gt_of_ne (qf_ne_one n) with h | h
  · left
    rw [floor_caseA n hn h, hr]; push_cast; ring
  · right
    rw [floor_caseB n h, hr]; push_cast; ring

/-- L13: the statement with definitions unfolded. -/
lemma main_unfolded (n : ℕ) (hn : 1 ≤ n) :
    1 < (1 + Real.sqrt 2) * Real.sqrt 2 * (n : ℝ)
        - ((⌊(1 + Real.sqrt 2) * (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)⌋ : ℤ) : ℝ) ∧
    (1 + Real.sqrt 2) * Real.sqrt 2 * (n : ℝ)
        - ((⌊(1 + Real.sqrt 2) * (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)⌋ : ℤ) : ℝ) < 3 := by
  have h0 := frac_pos n hn
  have h1 := frac_lt_one n
  rcases diff_cases n hn with h | h <;> rw [h] <;> constructor <;> linarith

end OMA.A341239

theorem OMA.solution : type_of% @OMA.S_oeis_a341239.main := by
  intro n hn
  exact OMA.A341239.main_unfolded n hn
