import Mathlib

namespace OMA.MO144208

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

end OMA.MO144208
