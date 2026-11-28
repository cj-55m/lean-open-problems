import OMAStatements.S_mo_144208
import Mathlib

/-!
# Power sums: (1^a + ... + n^a)^b = 1^c + ... + n^c, reduction to b ≥ 3 and n ≡ 1, 2 (mod 4)

Source problem: https://mathoverflow.net/questions/144208

Proved here (in `main`), for every n ≥ 2:
* the case b = 2 completely: for a ≥ 2 the squeeze S_{2a}(n) < S_a(n)^2 < S_{2a+1}(n)
  leaves no room for c, and for a = 1 Nicomachus plus strict monotonicity in c gives c = 3;
* the case n ≡ 0, 3 (mod 4): with 2^(v+1) exactly dividing n or n + 1 (v ≥ 1), every power sum
  S_a(n) is divisible by 2^v while no S_c(n) is divisible by 2^(2v+1), which forces b = 2;
* the cases n = 2, 3, 4 by direct 2-adic and 3-adic arguments.

What is left is exactly b ≥ 3 with n ≥ 5 and n ≡ 1 or 2 (mod 4), where every power sum is odd
and the 2-adic method gives nothing. H1 and H2 are these two residue classes.
-/

namespace OMA.R_mo_144208_R1

/-- Residual case n ≡ 1 (mod 4): no solutions with b ≥ 3. -/
def H1 : Prop :=
  ∀ a b c n : ℕ, 0 < a → 3 ≤ b → 0 < c → 5 ≤ n → n % 4 = 1 →
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

/-- Residual case n ≡ 2 (mod 4): no solutions with b ≥ 3. -/
def H2 : Prop :=
  ∀ a b c n : ℕ, 0 < a → 3 ≤ b → 0 < c → 6 ≤ n → n % 4 = 2 →
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

open Finset

/-- 2-adic core: if X^b = Y, b ≥ 2, and both X, Y have 2-adic valuation 1 or 2 -/
lemma core (X Y b : ℕ) (hb : 2 ≤ b) (h : X ^ b = Y) (hX : X % 8 = 4 ∨ X % 4 = 2)
    (hY : Y % 8 = 4 ∨ Y % 4 = 2) : b = 2 ∧ X % 4 = 2 ∧ Y % 8 = 4 := by
  have h2 : 2 ∣ X := by omega
  have h4 : 4 ∣ Y := by
    have h1 : 2 ^ b ∣ X ^ b := pow_dvd_pow_of_dvd h2 b
    have h3 : 2 ^ 2 ∣ 2 ^ b := pow_dvd_pow 2 hb
    have := h3.trans h1
    rw [h] at this; simpa using this
  have hY8 : Y % 8 = 4 := by omega
  have hb2 : b = 2 := by
    by_contra hne
    have hb3 : 3 ≤ b := by omega
    have h1 : 2 ^ b ∣ X ^ b := pow_dvd_pow_of_dvd h2 b
    have h3 : 2 ^ 3 ∣ 2 ^ b := pow_dvd_pow 2 hb3
    have := h3.trans h1
    rw [h] at this
    omega
  refine ⟨hb2, ?_, hY8⟩
  rcases hX with hX | hX
  · exfalso
    have h4X : 4 ∣ X := by omega
    have h1 : 4 ^ 2 ∣ X ^ 2 := pow_dvd_pow_of_dvd h4X 2
    rw [hb2] at h
    rw [h] at h1
    omega
  · exact hX

lemma three_pow_even (k : ℕ) : 3 ^ (2 * k) % 8 = 1 := by
  rw [pow_mul, Nat.pow_mod]; simp
lemma three_pow_odd (k : ℕ) : 3 ^ (2 * k + 1) % 8 = 3 := by
  rw [pow_succ, Nat.mul_mod, three_pow_even]
lemma two_pow_even3 (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  rw [pow_mul, Nat.pow_mod]; simp
lemma two_pow_odd3 (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, two_pow_even3]
lemma four_pow3 (k : ℕ) : 4 ^ k % 3 = 1 := by
  rw [Nat.pow_mod]; simp
lemma three_pow3 (k : ℕ) (hk : 0 < k) : 3 ^ k % 3 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]; simp
lemma two_pow8 (k : ℕ) : 2 ^ (k + 3) % 8 = 0 := by
  rw [pow_add]; simp
lemma two_pow4 (k : ℕ) : 2 ^ (k + 2) % 4 = 0 := by
  rw [pow_add]; simp
lemma four_pow8 (k : ℕ) : 4 ^ (k + 2) % 8 = 0 := by
  rw [pow_add]; norm_num [Nat.mul_mod]
lemma four_pow4 (k : ℕ) : 4 ^ (k + 1) % 4 = 0 := by
  rw [pow_succ]; simp

/-- classification of 1 + 2^c + 3^c modulo 8 -/
lemma val3 (c : ℕ) (hc : 0 < c) :
    ((1 + 2 ^ c + 3 ^ c) % 8 = 4 ∧ c % 2 = 1 ∧ 3 ≤ c) ∨
    ((1 + 2 ^ c + 3 ^ c) % 4 = 2 ∧ (c = 1 ∨ c % 2 = 0)) := by
  rcases Nat.even_or_odd' c with ⟨k, rfl | rfl⟩
  · right
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 := three_pow_even (j + 1)
    have h2 := two_pow4 (2 * j)
    have e : 2 * (j + 1) = 2 * j + 2 := by ring
    rw [e] at h1 ⊢
    omega
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · right; simp
    · left
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have h1 := three_pow_odd (j + 1)
      have h2 := two_pow8 (2 * j)
      have e : 2 * (j + 1) + 1 = 2 * j + 3 := by ring
      rw [e] at h1 ⊢
      omega

/-- classification of 1 + 2^c + 3^c + 4^c modulo 8 -/
lemma val4 (c : ℕ) (hc : 0 < c) :
    ((1 + 2 ^ c + 3 ^ c + 4 ^ c) % 8 = 4 ∧ c % 2 = 1 ∧ 3 ≤ c) ∨
    ((1 + 2 ^ c + 3 ^ c + 4 ^ c) % 4 = 2 ∧ (c = 1 ∨ c % 2 = 0)) := by
  rcases Nat.even_or_odd' c with ⟨k, rfl | rfl⟩
  · right
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 := three_pow_even (j + 1)
    have h2 := two_pow4 (2 * j)
    have h3 := four_pow4 (2 * j + 1)
    have e : 2 * (j + 1) = 2 * j + 2 := by ring
    have e' : 2 * j + 1 + 1 = 2 * j + 2 := by ring
    rw [e'] at h3
    rw [e] at h1 ⊢
    omega
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · right; simp
    · left
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have h1 := three_pow_odd (j + 1)
      have h2 := two_pow8 (2 * j)
      have h3 := four_pow8 (2 * j + 1)
      have e : 2 * (j + 1) + 1 = 2 * j + 3 := by ring
      have e' : 2 * j + 1 + 2 = 2 * j + 3 := by ring
      rw [e'] at h3
      rw [e] at h1 ⊢
      omega

theorem n3 (a b c : ℕ) (ha : 0 < a) (hb : 2 ≤ b) (hc : 0 < c)
    (h : (1 + 2 ^ a + 3 ^ a) ^ b = 1 + 2 ^ c + 3 ^ c) : (a, b, c) = (1, 2, 3) := by
  have hX := val3 a ha
  have hY := val3 c hc
  have hcore := core _ _ b hb h (by tauto) (by tauto)
  obtain ⟨rfl, hX4, hY8⟩ := hcore
  have hc' : c % 2 = 1 ∧ 3 ≤ c := by omega
  have ha' : a = 1 ∨ a % 2 = 0 := by omega
  rcases ha' with rfl | ha2
  · have hc3 : c ≤ 3 := by
      by_contra hlt
      have h81 : 81 ≤ 3 ^ c :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 4 ≤ c))
      have e : (1 + 2 ^ 1 + 3 ^ 1) ^ 2 = 36 := by norm_num
      rw [e] at h
      linarith [Nat.zero_le (2 ^ c), Nat.zero_le (3 ^ c)]
    obtain rfl : c = 3 := by omega
    rfl
  · exfalso
    obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j + 1 := ⟨c / 2, by omega⟩
    have h1 := two_pow_even3 k
    have h2 := three_pow3 (2 * k) ha
    have h3 := two_pow_odd3 j
    have h4 := three_pow3 (2 * j + 1) hc
    have hXm : (1 + 2 ^ (2 * k) + 3 ^ (2 * k)) % 3 = 2 := by omega
    have hL : (1 + 2 ^ (2 * k) + 3 ^ (2 * k)) ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod, hXm]
    rw [h] at hL
    omega

theorem n4 (a b c : ℕ) (ha : 0 < a) (hb : 2 ≤ b) (hc : 0 < c)
    (h : (1 + 2 ^ a + 3 ^ a + 4 ^ a) ^ b = 1 + 2 ^ c + 3 ^ c + 4 ^ c) :
    (a, b, c) = (1, 2, 3) := by
  have hX := val4 a ha
  have hY := val4 c hc
  have hcore := core _ _ b hb h (by tauto) (by tauto)
  obtain ⟨rfl, hX4, hY8⟩ := hcore
  have hc' : c % 2 = 1 ∧ 3 ≤ c := by omega
  have ha' : a = 1 ∨ a % 2 = 0 := by omega
  rcases ha' with rfl | ha2
  · have hc3 : c ≤ 3 := by
      by_contra hlt
      have h256 : 256 ≤ 4 ^ c :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 4 ≤ c))
      have e : (1 + 2 ^ 1 + 3 ^ 1 + 4 ^ 1) ^ 2 = 100 := by norm_num
      rw [e] at h
      linarith [Nat.zero_le (2 ^ c), Nat.zero_le (3 ^ c)]
    obtain rfl : c = 3 := by omega
    rfl
  · exfalso
    obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j + 1 := ⟨c / 2, by omega⟩
    have h1 := two_pow_even3 k
    have h2 := three_pow3 (2 * k) ha
    have h3 := two_pow_odd3 j
    have h4 := three_pow3 (2 * j + 1) hc
    have h5 := four_pow3 (2 * k)
    have h6 := four_pow3 (2 * j + 1)
    have hXm : (1 + 2 ^ (2 * k) + 3 ^ (2 * k) + 4 ^ (2 * k)) % 3 = 0 := by omega
    have hL : (1 + 2 ^ (2 * k) + 3 ^ (2 * k) + 4 ^ (2 * k)) ^ 2 % 3 = 0 := by
      rw [Nat.pow_mod, hXm]
    rw [h] at hL
    omega

lemma geom_parity (x : ℕ) (hx : x % 2 = 1) (n : ℕ) :
    (∑ i ∈ range n, x ^ i) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : x ^ n % 2 = 1 := by rw [Nat.pow_mod, hx]; simp
    rw [sum_range_succ]; omega

/-- the case n = 2: a special case of Catalan, elementary -/
theorem n2 (a b c : ℕ) (ha : 0 < a) (hb : 2 ≤ b) (hc : 0 < c)
    (h : (1 + 2 ^ a) ^ b = 1 + 2 ^ c) : (a, b, c) = (1, 2, 3) := by
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  rcases Nat.even_or_odd' b with ⟨m, rfl | rfl⟩
  · -- even exponent
    have hm : 1 ≤ m := by omega
    have hyodd : (1 + 2 ^ a) ^ m % 2 = 1 := by
      have : (1 + 2 ^ a) % 2 = 1 := by
        obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
        rw [pow_succ]; omega
      rw [Nat.pow_mod, this]; simp
    have hy3 : 3 ≤ (1 + 2 ^ a) ^ m := by
      calc 3 ≤ (1 + 2 ^ a) ^ 1 := by rw [pow_one]; omega
        _ ≤ (1 + 2 ^ a) ^ m := Nat.pow_le_pow_right (by omega) hm
    obtain ⟨t, hyt⟩ : ∃ t, (1 + 2 ^ a) ^ m = 2 * t + 1 := ⟨(1 + 2 ^ a) ^ m / 2, by omega⟩
    have ht1 : 1 ≤ t := by omega
    rw [pow_mul', hyt] at h
    have hprod : 4 * (t * (t + 1)) = 2 ^ c := by nlinarith
    have hd1 : t ∣ 2 ^ c := ⟨4 * (t + 1), by rw [← hprod]; ring⟩
    have hd2 : (t + 1) ∣ 2 ^ c := ⟨4 * t, by rw [← hprod]; ring⟩
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd1
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd2
    have ht : t = 1 := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simpa using hi
      · exfalso
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp at hj; omega
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          rw [pow_succ] at hi hj; omega
    subst ht
    have hc3 : c = 3 := by
      have : 2 ^ c = 2 ^ 3 := by omega
      exact Nat.pow_right_injective (le_refl 2) this
    have hm1 : m = 1 := by
      by_contra hne
      have : (1 + 2 ^ a) ^ 2 ≤ (1 + 2 ^ a) ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    subst hm1
    rw [pow_one] at hyt
    have ha1 : a = 1 := by
      have : 2 ^ a = 2 ^ 1 := by omega
      exact Nat.pow_right_injective (le_refl 2) this
    subst ha1; subst hc3; rfl
  · -- odd exponent
    exfalso
    have hx : (2 ^ a + 1) % 2 = 1 := by
      obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
      rw [pow_succ]; omega
    have hg := geom_sum_mul_add (2 ^ a) (2 * m + 1)
    have hpar := geom_parity (2 ^ a + 1) hx (2 * m + 1)
    set G := ∑ i ∈ range (2 * m + 1), (2 ^ a + 1) ^ i with hG
    have hG2 : G * 2 ^ a = 2 ^ c := by
      have : (2 ^ a + 1) ^ (2 * m + 1) = 1 + 2 ^ c := by rw [← h]; ring
      omega
    have hd : G ∣ 2 ^ c := ⟨2 ^ a, hG2.symm⟩
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    have hG1 : G = 1 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using hj
      · exfalso
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [pow_succ] at hj; omega
    rw [hG1, one_mul] at hG2
    rw [← hG2] at h
    have : (1 + 2 ^ a) ^ 2 ≤ (1 + 2 ^ a) ^ (2 * m + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith

/-! ### general n: a = 1, b = 2 forces c = 3 -/

lemma gauss (n : ℕ) : 2 * ∑ k ∈ Icc 1 n, k = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring

lemma cubes (n : ℕ) : 4 * ∑ k ∈ Icc 1 n, k ^ 3 = (n * (n + 1)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring

lemma nico (n : ℕ) : (∑ k ∈ Icc 1 n, k) ^ 2 = ∑ k ∈ Icc 1 n, k ^ 3 := by
  have h1 := gauss n
  have h2 := cubes n
  have : 4 * (∑ k ∈ Icc 1 n, k) ^ 2 = 4 * ∑ k ∈ Icc 1 n, k ^ 3 := by
    rw [h2, ← h1]; ring
  omega

lemma strictMono_c (n : ℕ) (hn : 2 ≤ n) : StrictMono (fun c => ∑ k ∈ Icc 1 n, k ^ c) := by
  intro c d hcd
  apply sum_lt_sum
  · intro k hk
    exact Nat.pow_le_pow_right (by simp at hk; omega) hcd.le
  · exact ⟨2, by simp; omega, Nat.pow_lt_pow_right (by norm_num) hcd⟩

theorem a1b2 (c n : ℕ) (hn : 2 ≤ n)
    (h : (∑ k ∈ Icc 1 n, k ^ 1) ^ 2 = ∑ k ∈ Icc 1 n, k ^ c) : c = 3 := by
  simp only [pow_one] at h
  rw [nico] at h
  exact ((strictMono_c n hn).injective h).symm

/-- The conjecture for n ≤ 4. -/
theorem main_le_four : ∀ a b c n : ℕ, 0 < a → 2 ≤ b → 0 < c → 2 ≤ n → n ≤ 4 →
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b = ∑ k ∈ Finset.Icc 1 n, k ^ c → (a, b, c) = (1, 2, 3) := by
  intro a b c n ha hb hc hn hn4 h
  have e2 : ∀ a : ℕ, ∑ k ∈ Icc 1 2, k ^ a = 1 + 2 ^ a := by
    intro a; simp [sum_Icc_succ_top]
  have e3 : ∀ a : ℕ, ∑ k ∈ Icc 1 3, k ^ a = 1 + 2 ^ a + 3 ^ a := by
    intro a; simp [sum_Icc_succ_top]
  have e4 : ∀ a : ℕ, ∑ k ∈ Icc 1 4, k ^ a = 1 + 2 ^ a + 3 ^ a + 4 ^ a := by
    intro a; simp [sum_Icc_succ_top]
  interval_cases n
  · rw [e2, e2] at h; exact n2 a b c ha hb hc h
  · rw [e3, e3] at h; exact n3 a b c ha hb hc h
  · rw [e4, e4] at h; exact n4 a b c ha hb hc h

/-- The conjecture for a = 1, b = 2 and all n. -/
theorem main_a1_b2 : ∀ a b c n : ℕ, 0 < a → 2 ≤ b → 0 < c → 2 ≤ n → a = 1 → b = 2 →
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b = ∑ k ∈ Finset.Icc 1 n, k ^ c → (a, b, c) = (1, 2, 3) := by
  intro a b c n _ _ _ hn ha1 hb2 h
  subst ha1; subst hb2
  rw [a1b2 c n hn h]


/-! ### b = 2 for all n : squeeze S_{2a} < S_a^2 < S_{2a+1} for a ≥ 2 -/

lemma two_sum_le (a : ℕ) : ∀ n : ℕ, 2 * ∑ k ∈ Icc 1 n, k ^ (a + 1) ≤ n * (n + 1) ^ (a + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), mul_add]
    have h1 : (n + 1) ^ a ≤ (n + 2) ^ a := Nat.pow_le_pow_left (by omega) a
    calc 2 * ∑ k ∈ Icc 1 n, k ^ (a + 1) + 2 * (n + 1) ^ (a + 1)
        ≤ n * (n + 1) ^ (a + 1) + 2 * (n + 1) ^ (a + 1) := Nat.add_le_add_right ih _
      _ = (n + 2) * (n + 1) * (n + 1) ^ a := by ring
      _ ≤ (n + 2) * (n + 1) * (n + 2) ^ a := Nat.mul_le_mul_left _ h1
      _ = (n + 1) * (n + 1 + 1) ^ (a + 1) := by ring

lemma sq_upper (a n : ℕ) (hn : 2 ≤ n) :
    (∑ k ∈ Icc 1 n, k ^ (a + 2)) ^ 2 < ∑ k ∈ Icc 1 n, k ^ (2 * (a + 2) + 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have e2 : ∀ a : ℕ, ∑ k ∈ Icc 1 2, k ^ a = 1 + 2 ^ a := by
      intro a; simp [sum_Icc_succ_top]
    rw [e2, e2]
    have h4 : 4 ≤ 2 ^ (a + 2) := by
      have := Nat.one_le_two_pow (n := a)
      rw [pow_add]; omega
    have e1 : 2 ^ (2 * (a + 2) + 1) = 2 * (2 ^ (a + 2)) ^ 2 := by ring
    rw [e1]
    nlinarith
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
    have h := two_sum_le (a + 1) n
    have h2 : (n + 1) ^ (a + 2) * (2 * ∑ k ∈ Icc 1 n, k ^ (a + 2))
        ≤ (n + 1) ^ (a + 2) * (n * (n + 1) ^ (a + 2)) := Nat.mul_le_mul_left _ h
    calc (∑ k ∈ Icc 1 n, k ^ (a + 2) + (n + 1) ^ (a + 2)) ^ 2
        = (∑ k ∈ Icc 1 n, k ^ (a + 2)) ^ 2
          + (n + 1) ^ (a + 2) * (2 * ∑ k ∈ Icc 1 n, k ^ (a + 2))
          + ((n + 1) ^ (a + 2)) ^ 2 := by ring
      _ ≤ (∑ k ∈ Icc 1 n, k ^ (a + 2)) ^ 2
          + (n + 1) ^ (a + 2) * (n * (n + 1) ^ (a + 2))
          + ((n + 1) ^ (a + 2)) ^ 2 :=
          Nat.add_le_add_right (Nat.add_le_add_left h2 _) _
      _ = (∑ k ∈ Icc 1 n, k ^ (a + 2)) ^ 2 + (n + 1) ^ (2 * (a + 2) + 1) := by ring
      _ < ∑ k ∈ Icc 1 n, k ^ (2 * (a + 2) + 1) + (n + 1) ^ (2 * (a + 2) + 1) :=
          Nat.add_lt_add_right ih _

lemma sq_lower (e n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Icc 1 n, k ^ (2 * e) < (∑ k ∈ Icc 1 n, k ^ e) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have e2 : ∀ a : ℕ, ∑ k ∈ Icc 1 2, k ^ a = 1 + 2 ^ a := by
      intro a; simp [sum_Icc_succ_top]
    rw [e2, e2]
    have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have e1 : 2 ^ (2 * e) = (2 ^ e) ^ 2 := by ring
    rw [e1]
    nlinarith
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
    have e1 : (n + 1) ^ (2 * e) = ((n + 1) ^ e) ^ 2 := by ring
    rw [e1]
    nlinarith [Nat.zero_le ((∑ k ∈ Icc 1 n, k ^ e) * (n + 1) ^ e)]

/-- b = 2, every n ≥ 2. -/
theorem b2 (a c n : ℕ) (ha : 0 < a) (hn : 2 ≤ n)
    (h : (∑ k ∈ Icc 1 n, k ^ a) ^ 2 = ∑ k ∈ Icc 1 n, k ^ c) : a = 1 ∧ c = 3 := by
  rcases Nat.lt_or_ge a 2 with h1 | h2
  · obtain rfl : a = 1 := by omega
    exact ⟨rfl, a1b2 c n hn h⟩
  · exfalso
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
    have hu := sq_upper a' n hn
    have hl := sq_lower (a' + 2) n hn
    rw [h] at hu hl
    have m1 := (strictMono_c n hn).lt_iff_lt.1 hu
    have m2 := (strictMono_c n hn).lt_iff_lt.1 hl
    omega

/-! ### 2-adic valuation of power sums, giving b = 2 when n ≡ 0, 3 (mod 4) -/

lemma modEq_sum (d : ℕ) (s : Finset ℕ) (f g : ℕ → ℕ) (h : ∀ k ∈ s, f k ≡ g k [MOD d]) :
    ∑ k ∈ s, f k ≡ ∑ k ∈ s, g k [MOD d] := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact (h _ (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))

lemma int_modEq_sum (d : ℤ) (s : Finset ℕ) (f g : ℕ → ℤ) (h : ∀ k ∈ s, f k ≡ g k [ZMOD d]) :
    ∑ k ∈ s, f k ≡ ∑ k ∈ s, g k [ZMOD d] := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact (h _ (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))

lemma dbl (M c : ℕ) : ∑ k ∈ range (2 * M), k ^ c
    = ∑ k ∈ range M, k ^ c + ∑ k ∈ range M, (M + k) ^ c := by
  rw [two_mul, sum_range_add]

lemma low (c : ℕ) : ∀ v m : ℕ, 2 ^ v ∣ ∑ k ∈ range (2 ^ (v + 1) * m), k ^ c := by
  intro v
  induction v with
  | zero => intro m; simp
  | succ v ih =>
    intro m
    have e : 2 ^ (v + 1 + 1) * m = 2 * (2 ^ (v + 1) * m) := by ring
    rw [e, dbl]
    have h1 : ∑ k ∈ range (2 ^ (v + 1) * m), (2 ^ (v + 1) * m + k) ^ c
        ≡ ∑ k ∈ range (2 ^ (v + 1) * m), k ^ c [MOD 2 ^ (v + 1) * m] :=
      modEq_sum _ _ _ _ (fun k _ => Nat.ModEq.pow c (Nat.add_mod_left _ k))
    have h1' := h1.of_dvd (Dvd.intro m rfl : 2 ^ (v + 1) ∣ 2 ^ (v + 1) * m)
    have h3 := Nat.ModEq.add_left (∑ k ∈ range (2 ^ (v + 1) * m), k ^ c) h1'
    obtain ⟨t, ht⟩ := ih m
    have h4 : 2 ^ (v + 1) ∣ ∑ k ∈ range (2 ^ (v + 1) * m), k ^ c
        + ∑ k ∈ range (2 ^ (v + 1) * m), k ^ c := ⟨t, by rw [ht]; ring⟩
    exact (Nat.modEq_zero_iff_dvd).1 (h3.trans ((Nat.modEq_zero_iff_dvd).2 h4))

lemma parity (c : ℕ) (hc : 0 < c) : ∀ j : ℕ, (∑ k ∈ range (2 * j), k ^ c) % 2 = j % 2 := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    have ha : (2 * j) ^ c % 2 = 0 := by
      rw [Nat.pow_mod]; simp [hc.ne']
    have hb : (2 * j + 1) ^ c % 2 = 1 := by
      have : (2 * j + 1) % 2 = 1 := by omega
      rw [Nat.pow_mod, this]; simp
    omega

lemma shift_even (M k c : ℕ) (hM : Even M) (hc : Even c) :
    (M + k) ^ c ≡ k ^ c [MOD 2 * M] := by
  obtain ⟨M', rfl⟩ := hM
  obtain ⟨d, rfl⟩ := hc
  rw [← two_mul d, pow_mul, pow_mul]
  apply Nat.ModEq.pow
  have e : (M' + M' + k) ^ 2 = k ^ 2 + 2 * (M' + M') * (k + M') := by ring
  rw [e]
  exact Nat.add_mul_mod_self_left _ _ _

lemma arith1 (A B v : ℕ) (hA : A % 2 ^ (v + 1) = 2 ^ v) (hB : B ≡ A [MOD 2 ^ (v + 1 + 1)]) :
    (A + B) % 2 ^ (v + 1 + 1) = 2 ^ (v + 1) := by
  have h := Nat.mod_add_div A (2 ^ (v + 1))
  rw [hA] at h
  have h3 : (A + B) % 2 ^ (v + 1 + 1) = (A + A) % 2 ^ (v + 1 + 1) := Nat.ModEq.add_left A hB
  have h4 : A + A = 2 ^ (v + 1) + 2 ^ (v + 1 + 1) * (A / 2 ^ (v + 1)) := by
    conv_lhs => rw [← h]
    ring
  have h5 : 2 ^ (v + 1) < 2 ^ (v + 1 + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [h3, h4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h5]

lemma evenc (c : ℕ) (hc0 : 0 < c) (hce : Even c) : ∀ v m : ℕ, Odd m →
    (∑ k ∈ range (2 ^ (v + 1) * m), k ^ c) % 2 ^ (v + 1) = 2 ^ v := by
  intro v
  induction v with
  | zero =>
    intro m hm
    have h := parity c hc0 m
    have hm' : m % 2 = 1 := Nat.odd_iff.1 hm
    simpa [hm'] using h
  | succ v ih =>
    intro m hm
    have e : 2 ^ (v + 1 + 1) * m = 2 * (2 ^ (v + 1) * m) := by ring
    rw [e, dbl]
    have hMe : Even (2 ^ (v + 1) * m) := ⟨2 ^ v * m, by ring⟩
    have h1 : ∑ k ∈ range (2 ^ (v + 1) * m), (2 ^ (v + 1) * m + k) ^ c
        ≡ ∑ k ∈ range (2 ^ (v + 1) * m), k ^ c [MOD 2 * (2 ^ (v + 1) * m)] :=
      modEq_sum _ _ _ _ (fun k _ => shift_even _ k c hMe hce)
    have h1' := h1.of_dvd (⟨m, by ring⟩ : 2 ^ (v + 1 + 1) ∣ 2 * (2 ^ (v + 1) * m))
    exact arith1 _ _ v (ih m hm) h1'

lemma binom_int (x y : ℤ) (c : ℕ) :
    ∃ q : ℤ, (x + y) ^ (c + 1) = y ^ (c + 1) + (c + 1) * x * y ^ c + x ^ 2 * q := by
  induction c with
  | zero => exact ⟨0, by push_cast; ring⟩
  | succ c ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨q * (x + y) + (c + 1) * y ^ c, by
      rw [pow_succ (x + y) (c + 1), hq]; push_cast; ring⟩

/-- reflection congruence: 2 * Σ_{k<N} k^(2d+3) ≡ (2d+3) N Σ_{k<N} k^(2d+2) mod N^2 -/
lemma refl_cong (N d : ℕ) :
    2 * ∑ k ∈ range N, k ^ (2 * d + 3)
      ≡ (2 * d + 3) * N * ∑ k ∈ range N, k ^ (2 * d + 2) [MOD N ^ 2] := by
  have hrefl : ∑ k ∈ range (N + 1), (N - k) ^ (2 * d + 3) = ∑ k ∈ range (N + 1), k ^ (2 * d + 3) := by
    simpa using sum_range_reflect (fun k => k ^ (2 * d + 3)) (N + 1)
  have hterm : ∀ k ∈ range (N + 1),
      ((k : ℤ) ^ (2 * d + 3) + ((N : ℤ) - k) ^ (2 * d + 3))
        ≡ (2 * d + 3) * N * (k : ℤ) ^ (2 * d + 2) [ZMOD (N : ℤ) ^ 2] := by
    intro k _
    obtain ⟨q, hq⟩ := binom_int (N : ℤ) (-(k : ℤ)) (2 * d + 2)
    have ho : (-(k : ℤ)) ^ (2 * d + 2 + 1) = -(k : ℤ) ^ (2 * d + 2 + 1) :=
      Odd.neg_pow ⟨d + 1, by ring⟩ _
    have he : (-(k : ℤ)) ^ (2 * d + 2) = (k : ℤ) ^ (2 * d + 2) :=
      Even.neg_pow ⟨d + 1, by ring⟩ _
    have e : ((k : ℤ) ^ (2 * d + 3) + ((N : ℤ) - k) ^ (2 * d + 3))
        = (2 * d + 3) * N * (k : ℤ) ^ (2 * d + 2) + (N : ℤ) ^ 2 * q := by
      rw [sub_eq_add_neg, show 2 * d + 3 = 2 * d + 2 + 1 by ring, hq, ho, he]
      push_cast; ring
    rw [e]
    exact Int.add_mul_emod_self_left _ _ _
  have hsum := int_modEq_sum _ _ _ _ hterm
  have hcast : ((2 * ∑ k ∈ range (N + 1), k ^ (2 * d + 3) : ℕ) : ℤ)
      = ∑ k ∈ range (N + 1), ((k : ℤ) ^ (2 * d + 3) + ((N : ℤ) - k) ^ (2 * d + 3)) := by
    rw [two_mul]
    nth_rewrite 2 [← hrefl]
    push_cast
    rw [sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [Nat.cast_sub (by have := mem_range.1 hk; omega)]
  have hcast2 : (((2 * d + 3) * N * ∑ k ∈ range (N + 1), k ^ (2 * d + 2) : ℕ) : ℤ)
      = ∑ k ∈ range (N + 1), (2 * d + 3) * N * (k : ℤ) ^ (2 * d + 2) := by
    push_cast
    rw [mul_sum]
  rw [← hcast, ← hcast2] at hsum
  have hnat : 2 * ∑ k ∈ range (N + 1), k ^ (2 * d + 3)
      ≡ (2 * d + 3) * N * ∑ k ∈ range (N + 1), k ^ (2 * d + 2) [MOD N ^ 2] := by
    apply Int.natCast_modEq_iff.1
    simpa using hsum
  rw [sum_range_succ, sum_range_succ] at hnat
  -- strip the top terms, both divisible by N^2
  have e1 : 2 * (∑ k ∈ range N, k ^ (2 * d + 3) + N ^ (2 * d + 3))
      = 2 * ∑ k ∈ range N, k ^ (2 * d + 3) + N ^ 2 * (2 * N ^ (2 * d + 1)) := by ring
  have e2 : (2 * d + 3) * N * (∑ k ∈ range N, k ^ (2 * d + 2) + N ^ (2 * d + 2))
      = (2 * d + 3) * N * ∑ k ∈ range N, k ^ (2 * d + 2)
        + N ^ 2 * ((2 * d + 3) * N ^ (2 * d + 1)) := by ring
  rw [e1, e2] at hnat
  have l1 : 2 * ∑ k ∈ range N, k ^ (2 * d + 3) + N ^ 2 * (2 * N ^ (2 * d + 1))
      ≡ 2 * ∑ k ∈ range N, k ^ (2 * d + 3) [MOD N ^ 2] := Nat.add_mul_mod_self_left _ _ _
  have l2 : (2 * d + 3) * N * ∑ k ∈ range N, k ^ (2 * d + 2)
        + N ^ 2 * ((2 * d + 3) * N ^ (2 * d + 1))
      ≡ (2 * d + 3) * N * ∑ k ∈ range N, k ^ (2 * d + 2) [MOD N ^ 2] :=
    Nat.add_mul_mod_self_left _ _ _
  exact (l1.symm.trans hnat).trans l2

lemma oddc (d v m : ℕ) (hm : Odd m) :
    ¬ 2 ^ (2 * v + 1) ∣ ∑ k ∈ range (2 ^ (v + 1) * m), k ^ (2 * d + 3) := by
  intro hdiv
  have hc := refl_cong (2 ^ (v + 1) * m) d
  have hE := evenc (2 * d + 2) (by omega) ⟨d + 1, by ring⟩ v m hm
  have h := Nat.mod_add_div (∑ k ∈ range (2 ^ (v + 1) * m), k ^ (2 * d + 2)) (2 ^ (v + 1))
  rw [hE] at h
  have hd2 : 2 ^ (2 * v + 2) ∣ (2 ^ (v + 1) * m) ^ 2 := ⟨m ^ 2, by ring⟩
  have hc' := hc.of_dvd hd2
  have hl : 2 ^ (2 * v + 2) ∣ 2 * ∑ k ∈ range (2 ^ (v + 1) * m), k ^ (2 * d + 3) := by
    obtain ⟨t, ht⟩ := hdiv
    exact ⟨t, by rw [ht]; ring⟩
  have hr := (Nat.modEq_zero_iff_dvd).1 (hc'.symm.trans ((Nat.modEq_zero_iff_dvd).2 hl))
  rw [← h] at hr
  have e : (2 * d + 3) * (2 ^ (v + 1) * m) *
      (2 ^ v + 2 ^ (v + 1) *
        ((∑ k ∈ range (2 ^ (v + 1) * m), k ^ (2 * d + 2)) / 2 ^ (v + 1)))
      = 2 ^ (2 * v + 1) * ((2 * d + 3) * m *
        (2 * ((∑ k ∈ range (2 ^ (v + 1) * m), k ^ (2 * d + 2)) / 2 ^ (v + 1)) + 1)) := by
    ring
  rw [e, show 2 ^ (2 * v + 2) = 2 ^ (2 * v + 1) * 2 by ring] at hr
  have h2 := Nat.dvd_of_mul_dvd_mul_left (by positivity) hr
  have hodd : Odd ((2 * d + 3) * m *
      (2 * ((∑ k ∈ range (2 ^ (v + 1) * m), k ^ (2 * d + 2)) / 2 ^ (v + 1)) + 1)) :=
    ((show Odd (2 * d + 3) from ⟨d + 1, by ring⟩).mul hm).mul ⟨_, rfl⟩
  exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h2)

lemma S_eq (n a : ℕ) (ha : 0 < a) : ∑ k ∈ Icc 1 n, k ^ a = ∑ k ∈ range (n + 1), k ^ a := by
  induction n with
  | zero => simp [ha.ne']
  | succ n ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]

lemma val_low (n a v m : ℕ) (ha : 0 < a) (hN : n = 2 ^ (v + 1) * m ∨ n + 1 = 2 ^ (v + 1) * m) :
    2 ^ v ∣ ∑ k ∈ Icc 1 n, k ^ a := by
  rw [S_eq n a ha]
  rcases hN with hN | hN
  · rw [sum_range_succ, hN]
    apply dvd_add (low a v m)
    exact Dvd.dvd.trans ⟨2 * m, by ring⟩ (dvd_pow_self _ ha.ne')
  · rw [hN]; exact low a v m

lemma val_up (n c v m : ℕ) (hc : 0 < c) (hm : Odd m)
    (hN : n = 2 ^ (v + 1) * m ∨ n + 1 = 2 ^ (v + 1) * m) :
    ¬ 2 ^ (2 * v + 1) ∣ ∑ k ∈ Icc 1 n, k ^ c := by
  intro hdiv
  rcases Nat.lt_or_ge c 2 with hc1 | hc2
  · -- c = 1
    obtain rfl : c = 1 := by omega
    simp only [pow_one] at hdiv
    have hg := gauss n
    have h1 : 2 ^ (v + 1) ∣ ∑ k ∈ Icc 1 n, k :=
      (pow_dvd_pow 2 (by omega : v + 1 ≤ 2 * v + 1)).trans hdiv
    obtain ⟨t, ht⟩ := h1
    rw [ht] at hg
    have key : ∃ X, Odd X ∧ n * (n + 1) = 2 ^ (v + 1) * (m * X) := by
      rcases hN with hN | hN
      · refine ⟨n + 1, ⟨2 ^ v * m, by rw [hN]; ring⟩, ?_⟩
        nth_rewrite 1 [hN]; ring
      · refine ⟨n, ?_, by rw [hN]; ring⟩
        have e : 2 ^ (v + 1) * m = 2 * (2 ^ v * m) := by ring
        exact Nat.odd_iff.2 (by omega)
    obtain ⟨X, hX, hXe⟩ := key
    rw [hXe] at hg
    have h5 : 2 ^ (v + 1) * (2 * t) = 2 ^ (v + 1) * (m * X) := by rw [← hg]; ring
    have h6 := Nat.eq_of_mul_eq_mul_left (by positivity) h5
    exact (Nat.not_even_iff_odd.2 (hm.mul hX)) ⟨t, by omega⟩
  · rw [S_eq n c hc] at hdiv
    -- reduce to the sum over range N
    have hT : 2 ^ (2 * v + 1) ∣ ∑ k ∈ range (2 ^ (v + 1) * m), k ^ c := by
      rcases hN with hN | hN
      · rw [sum_range_succ, hN] at hdiv
        have hp : 2 ^ (2 * v + 1) ∣ (2 ^ (v + 1) * m) ^ c := by
          have h2 : (2 ^ (v + 1) * m) ^ 2 ∣ (2 ^ (v + 1) * m) ^ c := pow_dvd_pow _ hc2
          exact Dvd.dvd.trans ⟨2 * m ^ 2, by ring⟩ h2
        exact (Nat.dvd_add_left hp).1 hdiv
      · rw [hN] at hdiv; exact hdiv
    rcases Nat.even_or_odd' c with ⟨d, rfl | rfl⟩
    · have hE := evenc (2 * d) hc ⟨d, by ring⟩ v m hm
      have h1 : 2 ^ (v + 1) ∣ ∑ k ∈ range (2 ^ (v + 1) * m), k ^ (2 * d) :=
        (pow_dvd_pow 2 (by omega : v + 1 ≤ 2 * v + 1)).trans hT
      rw [Nat.mod_eq_zero_of_dvd h1] at hE
      have : 0 < 2 ^ v := by positivity
      omega
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [show 2 * (d' + 1) + 1 = 2 * d' + 3 by ring] at hT
      exact oddc d' v m hm hT

/-- For n ≡ 0, 3 (mod 4) the exponent b must be 2. -/
theorem b_eq_two (a b c n : ℕ) (ha : 0 < a) (hb : 2 ≤ b) (hc : 0 < c) (hn : 2 ≤ n)
    (h4 : n % 4 = 0 ∨ n % 4 = 3)
    (h : (∑ k ∈ Icc 1 n, k ^ a) ^ b = ∑ k ∈ Icc 1 n, k ^ c) : b = 2 := by
  obtain ⟨N, hNn, hN4, hN0⟩ : ∃ N, (n = N ∨ n + 1 = N) ∧ N % 4 = 0 ∧ N ≠ 0 := by
    rcases h4 with h4 | h4
    · exact ⟨n, Or.inl rfl, h4, by omega⟩
    · exact ⟨n + 1, Or.inr rfl, by omega, by omega⟩
  obtain ⟨k, m, hm, hk⟩ := Nat.exists_eq_two_pow_mul_odd hN0
  have hm' : m % 2 = 1 := Nat.odd_iff.1 hm
  rcases k with _ | _ | v
  · exfalso; simp at hk; omega
  · exfalso; simp at hk; omega
  have hN : n = 2 ^ (v + 1 + 1) * m ∨ n + 1 = 2 ^ (v + 1 + 1) * m := by
    rcases hNn with r | r
    · left; rw [r, hk]
    · right; rw [r, hk]
  have hlow := val_low n a (v + 1) m ha hN
  have hup := val_up n c (v + 1) m hc hm hN
  by_contra hne
  have hb3 : 3 ≤ b := by omega
  apply hup
  have h1 : (2 ^ (v + 1)) ^ b ∣ (∑ k ∈ Icc 1 n, k ^ a) ^ b := pow_dvd_pow_of_dvd hlow b
  rw [h, ← pow_mul] at h1
  have h3 : (v + 1) * 3 ≤ (v + 1) * b := Nat.mul_le_mul_left _ hb3
  exact (pow_dvd_pow 2 (by omega)).trans h1

/-- Partial result: the conjecture holds whenever b = 2, or n ≡ 0, 3 (mod 4), or n ≤ 4.
Residual open case: b ≥ 3 and n ≡ 1, 2 (mod 4), n ≥ 5. -/
theorem main_partial_aux : ∀ a b c n : ℕ, 0 < a → 2 ≤ b → 0 < c → 2 ≤ n →
    (b = 2 ∨ n % 4 = 0 ∨ n % 4 = 3 ∨ n ≤ 4) →
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b = ∑ k ∈ Finset.Icc 1 n, k ^ c → (a, b, c) = (1, 2, 3) := by
  intro a b c n ha hb hc hn hcase h
  by_cases hsmall : n ≤ 4
  · exact main_le_four a b c n ha hb hc hn hsmall h
  have hb2 : b = 2 := by
    rcases hcase with r | r | r | r
    · exact r
    · exact b_eq_two a b c n ha hb hc hn (Or.inl r) h
    · exact b_eq_two a b c n ha hb hc hn (Or.inr r) h
    · exact absurd r hsmall
  subst hb2
  obtain ⟨rfl, rfl⟩ := b2 a c n ha hn h
  rfl


theorem main : H1 → H2 → type_of% @OMA.S_mo_144208.main := by
  intro h1 h2 a b c n ha hb hc hn h
  by_cases hcase : b = 2 ∨ n % 4 = 0 ∨ n % 4 = 3 ∨ n ≤ 4
  · exact main_partial_aux a b c n ha hb hc hn hcase h
  · exfalso
    have hb3 : 3 ≤ b := by omega
    have hn5 : 5 ≤ n := by omega
    have hr : n % 4 = 1 ∨ n % 4 = 2 := by omega
    rcases hr with r | r
    · exact h1 a b c n ha hb3 hc hn5 r h
    · exact h2 a b c n ha hb3 hc (by omega) r h

end OMA.R_mo_144208_R1
