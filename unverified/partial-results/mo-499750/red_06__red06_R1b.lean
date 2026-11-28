import OMAStatements.S_mo_499750
import Mathlib

/-!
# mo-499750: reduction to a large-prime divisor statement

Target: for every `k > 78` some odd prime `p` has `p ≤ k % p + k / p % p` (the last two base-`p`
digits of `k` sum to at least `p`).

Proved here:
* the target for `78 < k < 1000079` (kernel computation with the primes `3, ..., 89`);
* the large-prime lemma: if `k + j = m * p` with `p` an odd prime and `1 ≤ j < m ≤ p`, then `p`
  is a witness for `k`. For `k < p * p` this is an equivalence (`large_prime_conv`), so for primes
  above `√k` the digit condition is exactly: `p` divides some `k + j` with `1 ≤ j` and `p * j ≤ k`.

Hence the target follows from a finite check (`H1`) and a digit-free statement about prime
divisors of `k + 1, k + 2, ...` in the window `√k < p ≤ 2√k` (`H2`).
-/

namespace OMA.R_mo_499750_R1

/-- Finite range: the original statement for `1000079 ≤ k < 10000000`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1000079 ≤ k → k < 10000000 → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ k % p + k / p % p

/-- Large-prime form: for `k ≥ 10000000` some prime `p` with `k < p * p ≤ 4 * k` divides `k + j`
for some `1 ≤ j` with `p * j ≤ k` (equivalently `k % p ≥ p - k / p`, `k % p ≠ 0`). -/
def H2 : Prop :=
  ∀ k : ℕ, 10000000 ≤ k → ∃ p j : ℕ, p.Prime ∧ k < p * p ∧ p * p ≤ 4 * k ∧ 1 ≤ j ∧ p * j ≤ k ∧ p ∣ k + j

theorem block_check : (List.range 1000).all (fun b => (List.range 1000).all (fun i =>
    [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89].any
      (fun p => Nat.ble p ((79 + 1000 * b + i) % p + (79 + 1000 * b + i) / p % p)))) = true := by
  decide +kernel

theorem list_prime : ∀ p ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
    71, 73, 79, 83, 89], p.Prime ∧ p ≠ 2 := by
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> constructor <;> norm_num

/-- Bounded range: the conjecture holds for `78 < k < 1000079`. -/
theorem bounded (k : ℕ) (h1 : 78 < k) (h2 : k < 1000079) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ k % p + k / p % p := by
  have h := block_check
  rw [List.all_eq_true] at h
  have hb := h ((k - 79) / 1000) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at hb
  have hi := hb ((k - 79) % 1000) (List.mem_range.mpr (by omega))
  rw [List.any_eq_true] at hi
  obtain ⟨p, hp, hle⟩ := hi
  have hk : 79 + 1000 * ((k - 79) / 1000) + (k - 79) % 1000 = k := by omega
  rw [hk] at hle
  exact ⟨p, (list_prime p hp).1, (list_prime p hp).2, Nat.le_of_ble_eq_true hle⟩

/-- Key lemma (large primes): if `k + j = m * p` with `1 ≤ j < m ≤ p`, then the last two base-`p`
digits of `k` are `p - j` and `m - 1`, whose sum is at least `p`. -/
theorem large_prime (k j m p : ℕ) (hpos : 0 < p) (hj : 1 ≤ j) (hjm : j < m)
    (hmp : m ≤ p) (h : k + j = m * p) : p ≤ k % p + k / p % p := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hk : k = (p - j) + p * m := by
    have : (m + 1) * p = p * m + p := by ring
    omega
  have h1 : k % p = p - j := by
    rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h2 : k / p = m := by
    rw [hk, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega)]; simp
  rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Converse for `k < p * p`: a witness `p` yields `j` with `1 ≤ j`, `p * j ≤ k`, `p ∣ k + j`.
Not used in `main`; it shows that `H2` loses nothing for primes above `√k`. -/
theorem large_prime_conv (k p : ℕ) (hpos : 0 < p) (hlt : k < p * p)
    (h : p ≤ k % p + k / p % p) : ∃ j : ℕ, 1 ≤ j ∧ p * j ≤ k ∧ p ∣ k + j := by
  have hq : k / p < p := Nat.div_lt_of_lt_mul hlt
  rw [Nat.mod_eq_of_lt hq] at h
  have hm := Nat.mod_lt k hpos
  have hd := Nat.div_add_mod k p
  refine ⟨p - k % p, by omega, ?_, ⟨k / p + 1, ?_⟩⟩
  · calc p * (p - k % p) ≤ p * (k / p) := Nat.mul_le_mul_left p (by omega)
      _ ≤ k := Nat.mul_div_le k p
  · have : p * (k / p + 1) = p * (k / p) + p := by ring
    omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_499750.main := by
  intro h1 h2 k hk
  by_cases hs : k < 1000079
  · exact bounded k hk hs
  by_cases hm : k < 10000000
  · exact h1 k (by omega) hm
  obtain ⟨p, j, hp, hlt, -, hj, hpj, m, hm'⟩ := h2 k (by omega)
  have hpos := hp.pos
  have hp2 : p ≠ 2 := by rintro rfl; omega
  refine ⟨p, hp, hp2, large_prime k j m p hpos hj ?_ ?_ (by rw [hm', Nat.mul_comm])⟩
  · have : p * j < p * m := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  · have hjp : j < p := by
      by_contra hc
      have : p * p ≤ p * j := Nat.mul_le_mul_left p (by omega)
      omega
    have : p * m < p * (p + 1) := by
      have : p * (p + 1) = p * p + p := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_left this
    omega

end OMA.R_mo_499750_R1
