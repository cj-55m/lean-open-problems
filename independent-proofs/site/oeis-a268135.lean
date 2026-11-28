import OMAStatements.S_oeis_a268135
import Mathlib

/-!
# OEIS A268135: digit sum of n^2 a proper divisor of digit sum of n

We show that there are infinitely many n > 0, not divisible by 10, such that the decimal digit
sum of n^2 is a proper divisor of the digit sum of n (this answers Chai Wah Wu's question in the
OEIS entry; the first conjunct follows from the second).

Proof idea: explicit family n_k = A * (10^(k+12) + 1) with A = 448999, i.e. two copies of the
six-digit block A separated by k + 6 zeros. Here ds(A) = 43, A^2 = 201600102001 (12 digits,
ds 13) and 2 * A^2 = 403200204002 (12 digits, ds 17). Since

  n_k^2 = A^2 + 10^(12+k) * (2 * A^2 + 10^(12+k) * A^2)

is a concatenation of three non-overlapping blocks, ds(n_k^2) = 13 + 17 + 13 = 43, while
ds(n_k) = 43 + 43 = 86. So ds(n_k^2) = 43 divides 86 and 43 < 86. The last digit of n_k is 9,
and k -> n_k is injective. The only general lemma is `ds_add`: the digit sum is additive over
block concatenation (from `Nat.digits_append_zeroes_append_digits`).
-/

namespace OMA.A268135Aux

open OMA.S_oeis_a268135

/-- Block concatenation: if `x` has exactly `L` decimal digits and `y > 0`, the digit sum of
`x + 10^(L+k) * y` (x, then k zeros, then y) is additive. -/
theorem ds_add (x y k L : ℕ) (hL : (Nat.digits 10 x).length = L) (hy : 0 < y) :
    digitSum (x + 10 ^ (L + k) * y) = digitSum x + digitSum y := by
  subst hL
  unfold digitSum
  rw [← Nat.digits_append_zeroes_append_digits (by norm_num) hy]
  simp [List.sum_append, List.sum_replicate]

/-- The witness family. -/
def f (k : ℕ) : ℕ := 448999 * (10 ^ (k + 12) + 1)

theorem f_pos (k : ℕ) : 0 < f k := by
  unfold f; positivity

theorem f_inj : Function.Injective f := by
  intro a b h
  unfold f at h
  have h0 : (10 : ℕ) ^ (a + 12) + 1 = 10 ^ (b + 12) + 1 :=
    Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 448999) h
  have h1 : (10 : ℕ) ^ (a + 12) = 10 ^ (b + 12) := by omega
  have h2 := Nat.pow_right_injective (by norm_num : 2 ≤ 10) h1
  omega

theorem f_not_dvd (k : ℕ) : ¬ 10 ∣ f k := by
  have h : f k = 10 * (448999 * 10 ^ (k + 11) + 44899) + 9 := by
    unfold f
    rw [show k + 12 = (k + 11) + 1 by omega, pow_succ]
    ring
  rw [h]
  omega

theorem f_eq (k : ℕ) : f k = 448999 + 10 ^ (6 + (k + 6)) * 448999 := by
  unfold f
  rw [show k + 12 = 6 + (k + 6) by omega]
  ring

theorem f_sq_eq (k : ℕ) : f k ^ 2 = 201600102001 + 10 ^ (12 + k) *
    (403200204002 + 10 ^ (12 + k) * 201600102001) := by
  unfold f
  rw [show k + 12 = 12 + k by omega]
  ring

theorem ds_f (k : ℕ) : digitSum (f k) = 86 := by
  rw [f_eq, ds_add 448999 448999 (k + 6) 6 (by norm_num) (by norm_num)]
  norm_num [digitSum]

theorem ds_f_sq (k : ℕ) : digitSum (f k ^ 2) = 43 := by
  rw [f_sq_eq, ds_add 201600102001 _ k 12 (by norm_num) (by positivity),
    ds_add 403200204002 201600102001 k 12 (by norm_num) (by norm_num)]
  norm_num [digitSum]

theorem f_mem (k : ℕ) : f k ∈ {n ∈ properTerms | ¬ 10 ∣ n} := by
  refine ⟨⟨f_pos k, ?_, ?_⟩, f_not_dvd k⟩
  · rw [ds_f, ds_f_sq]; norm_num
  · rw [ds_f, ds_f_sq]; norm_num

end OMA.A268135Aux

open OMA.S_oeis_a268135 OMA.A268135Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a268135.main := by
  have h2 : {n ∈ properTerms | ¬ 10 ∣ n}.Infinite :=
    Set.infinite_of_injective_forall_mem f_inj f_mem
  exact ⟨h2.mono (fun n hn => hn.1), h2⟩
