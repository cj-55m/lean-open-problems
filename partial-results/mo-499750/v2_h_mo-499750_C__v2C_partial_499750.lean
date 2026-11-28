import OMAStatements.S_mo_499750
import Mathlib

namespace OMA.Split499750

/-- The target property for a single `k`. -/
def P (k : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ k % p + k / p % p

def ps : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

def good (k : ℕ) : Bool := ps.any (fun p => Nat.ble p (k % p + k / p % p))

def chk : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, k => good k && chk n (k + 1)

def chk2 : ℕ → ℕ → Bool
  | 0, _ => true
  | m + 1, k => chk 1000 k && chk2 m (k + 1000)

theorem ps_prime : ∀ p ∈ ps, p.Prime ∧ p ≠ 2 := by
  intro p hp
  simp only [ps, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> constructor <;> norm_num

theorem good_sound {k : ℕ} (h : good k = true) : P k := by
  unfold good at h
  rw [List.any_eq_true] at h
  obtain ⟨p, hp, hle⟩ := h
  exact ⟨p, (ps_prime p hp).1, (ps_prime p hp).2, Nat.le_of_ble_eq_true hle⟩

theorem chk_sound : ∀ n k, chk n k = true → ∀ j, j < n → P (k + j)
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, k, h, j, hj => by
    simp only [chk, Bool.and_eq_true] at h
    cases j with
    | zero => exact good_sound h.1
    | succ j =>
      have := chk_sound n (k + 1) h.2 j (by omega)
      rwa [show k + (j + 1) = k + 1 + j by omega]

theorem chk2_sound : ∀ m k, chk2 m k = true → ∀ j, j < 1000 * m → P (k + j)
  | 0, _, _, j, hj => absurd hj (by omega)
  | m + 1, k, h, j, hj => by
    simp only [chk2, Bool.and_eq_true] at h
    by_cases hj' : j < 1000
    · exact chk_sound 1000 k h.1 j hj'
    · have := chk2_sound m (k + 1000) h.2 (j - 1000) (by omega)
      rwa [show k + 1000 + (j - 1000) = k + j by omega] at this

theorem block1 : chk2 100 79 = true := by decide +kernel

/-- Bounded range: the conjecture holds for `78 < k < 100079`. -/
theorem bounded (k : ℕ) (h1 : 78 < k) (h2 : k < 100079) : P k := by
  have := chk2_sound 100 79 block1 (k - 79) (by omega)
  rwa [show 79 + (k - 79) = k by omega] at this

/-- Key lemma (large primes): if `k + j = m * p` with `p` an odd prime and `1 ≤ j < m ≤ p`,
then `p` is a witness for `k`. -/
theorem large_prime (k j m p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hj : 1 ≤ j) (hjm : j < m)
    (hmp : m ≤ p) (h : k + j = m * p) : P k := by
  refine ⟨p, hp, hp2, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hk : k = (p - j) + p * m := by
    have : (m + 1) * p = p * m + p := by ring
    omega
  have hpos := hp.pos
  have h1 : k % p = p - j := by
    rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h2 : k / p = m := by
    rw [hk, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega)]; simp
  rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Corollary: `k = 2p - 1`. -/
theorem two_p_sub_one (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : P (2 * p - 1) :=
  large_prime (2 * p - 1) 1 2 p hp hp2 le_rfl (by norm_num) hp.two_le (by have := hp.pos; omega)

/-- Residue classes handled by `p = 3, 5, 7`. -/
theorem mod3 (k : ℕ) (h : k % 9 = 5 ∨ k % 9 = 7 ∨ k % 9 = 8) : P k :=
  ⟨3, by norm_num, by norm_num, by omega⟩

theorem mod5 (k : ℕ) (h : 5 ≤ k % 25 % 5 + k % 25 / 5) : P k :=
  ⟨5, by norm_num, by norm_num, by omega⟩

theorem mod7 (k : ℕ) (h : 7 ≤ k % 49 % 7 + k % 49 / 7) : P k :=
  ⟨7, by norm_num, by norm_num, by omega⟩

/-- Reduction: `main` follows from the residual statement for `k ≥ 100079` lying in none of the
classes handled above. -/
theorem main_of_residual
    (R : ∀ k : ℕ, 100079 ≤ k → ¬ (k % 9 = 5 ∨ k % 9 = 7 ∨ k % 9 = 8) →
      k % 25 % 5 + k % 25 / 5 < 5 → k % 49 % 7 + k % 49 / 7 < 7 → P k) :
    type_of% @OMA.S_mo_499750.main := by
  intro k hk
  by_cases h2 : k < 100079
  · exact bounded k hk h2
  by_cases h3 : k % 9 = 5 ∨ k % 9 = 7 ∨ k % 9 = 8
  · exact mod3 k h3
  by_cases h5 : 5 ≤ k % 25 % 5 + k % 25 / 5
  · exact mod5 k h5
  by_cases h7 : 7 ≤ k % 49 % 7 + k % 49 / 7
  · exact mod7 k h7
  exact R k (by omega) h3 (by omega) (by omega)

end OMA.Split499750

namespace OMA.Split499750

/-- Exact characterisation for a large prime (`k < p * p`): `p` is a witness iff some `k + j`
with `1 ≤ j ≤ k / p` is divisible by `p`. One direction is `large_prime`; this is the converse. -/
theorem large_prime_conv (k p : ℕ) (hp : p.Prime) (hlt : k < p * p)
    (h : p ≤ k % p + k / p % p) : ∃ j m, 1 ≤ j ∧ j < m ∧ m ≤ p ∧ k + j = m * p := by
  have hpos := hp.pos
  have hq : k / p < p := Nat.div_lt_of_lt_mul hlt
  rw [Nat.mod_eq_of_lt hq] at h
  have hm := Nat.mod_lt k hpos
  have hd := Nat.div_add_mod k p
  refine ⟨p - k % p, k / p + 1, by omega, by omega, by omega, ?_⟩
  have : (k / p + 1) * p = p * (k / p) + p := by ring
  omega

/-- No finite set of primes can suffice: `k` divisible by `p * p` is never witnessed by `p`. -/
theorem sq_dvd_not_witness (k p : ℕ) (hp : 0 < p) (h : p * p ∣ k) : ¬ p ≤ k % p + k / p % p := by
  obtain ⟨c, rfl⟩ := h
  have h1 : p * p * c % p = 0 := by rw [Nat.mul_assoc]; exact Nat.mul_mod_right p _
  have h2 : p * p * c / p = p * c := by rw [Nat.mul_assoc]; exact Nat.mul_div_cancel_left _ hp
  rw [h1, h2, Nat.mul_mod_right]; omega

end OMA.Split499750
