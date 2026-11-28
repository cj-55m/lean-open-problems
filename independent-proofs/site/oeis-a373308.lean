import OMAStatements.S_oeis_a373308
import Mathlib

/-!
OEIS A373308: the cube of the signed Thue-Morse generating function

Let a(n) be the coefficient of x^n in prod_{j >= 0} (1 - x^(2^j))^3, read off the truncation
of depth n+1.

Proof idea.
* Stabilisation: the factor (1 - x^(2^d))^3 does not change coefficients below 2^d, so a(n) is
  the coefficient of x^n in any truncation of depth d with n < 2^d.
* Functional equation: truncation (d+1) = (1 - X)^3 * expand 2 (truncation d).  Comparing even
  and odd coefficients of (1 - 3X + 3X^2 - X^3) * P(X^2) gives the recurrences
    a(2(n+1)) = a(n+1) + 3 a(n),   a(2(n+1)+1) = -3 a(n+1) - a(n),   a(0) = 1, a(1) = -3.
* Mod 3: strong induction on n (split n = 2q or 2q+1) with thue(2q) = thue(q) and
  thue(2q+1) = -thue(q) gives a(3n) = thue(n), a(3n+1) = a(3n+2) = 0 mod 3.
* Zeros: the recurrences give a(4k+3) = 8 a(k), a(4(k+1)+2) = 8 a(k), a(2) = 0, while a(4k) and
  a(4k+1) are odd.  On the other side, m = 3b with all base-4 digits of b in {0,1} is impossible
  for m = 1, 2 mod 4, and holds for 4m+3 (resp. 4(m+1)) iff it holds for m (resp. m+1), by
  peeling the lowest base-4 digit.  Strong induction on n then gives a(n) = 0 iff n+1 is such an m.
-/

namespace OMA.Work

open Polynomial OMA.S_oeis_a373308


/-- Functional equation: reindex the product and use `expand 2 (1 - X^(2^j)) = 1 - X^(2^(j+1))`. -/
lemma truncation_succ_expand (d : ℕ) :
    truncation (d + 1) = (1 - X) ^ 3 * expand ℤ 2 (truncation d) := by
  have h1 : truncation (d + 1)
      = (∏ j ∈ Finset.range d, ((1 : Polynomial ℤ) - X ^ (2 ^ (j + 1))) ^ 3) * (1 - X) ^ 3 := by
    unfold truncation
    rw [Finset.prod_range_succ']
    simp
  have h2 : expand ℤ 2 (truncation d)
      = ∏ j ∈ Finset.range d, ((1 : Polynomial ℤ) - X ^ (2 ^ (j + 1))) ^ 3 := by
    unfold truncation
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [map_pow, map_sub, map_one, map_pow, expand_X, ← pow_mul, pow_succ' 2 j]
  rw [h1, h2, mul_comm]

/-- Stabilisation: the factor `(1 - X^(2^d))^3` does not affect coefficients below `2^d`. -/
lemma coeff_truncation_succ (d n : ℕ) (h : n < 2 ^ d) :
    (truncation (d + 1)).coeff n = (truncation d).coeff n := by
  unfold truncation
  rw [Finset.prod_range_succ]
  have e : ((1 : Polynomial ℤ) - X ^ (2 ^ d)) ^ 3
      = 1 - X ^ (2 ^ d) * (3 - 3 * X ^ (2 ^ d) + X ^ (2 * 2 ^ d)) := by ring
  rw [e, mul_sub, mul_one, coeff_sub, ← mul_assoc,
    mul_comm (∏ j ∈ Finset.range d, ((1 : Polynomial ℤ) - X ^ (2 ^ j)) ^ 3) (X ^ (2 ^ d)),
    mul_assoc, coeff_X_pow_mul', if_neg (by omega), sub_zero]

/-- Helper: coefficients below `2^d` are stable under any number of further factors. -/
lemma coeff_truncation_add (d n : ℕ) (h : n < 2 ^ d) (e : ℕ) :
    (truncation (d + e)).coeff n = (truncation d).coeff n := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [← add_assoc, coeff_truncation_succ (d + e) n
      (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right d e))), ih]

/-- `a n` can be read off any truncation of depth `d` with `n < 2^d`. -/
lemma a_eq_coeff (d n : ℕ) (h : n < 2 ^ d) : a n = (truncation d).coeff n := by
  have hn : n < 2 ^ (n + 1) := by
    have := Nat.lt_two_pow_self (n := n + 1); omega
  unfold a
  rcases le_total d (n + 1) with hd | hd
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hd
    rw [he, coeff_truncation_add d n h e]
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hd
    rw [he, coeff_truncation_add (n + 1) n hn e]

lemma a_zero : a 0 = 1 := by
  rw [a_eq_coeff 0 0 (by norm_num)]
  simp [truncation]

lemma a_one : a 1 = -3 := by
  rw [a_eq_coeff 1 1 (by norm_num)]
  have e : truncation 1 = 1 - C 3 * X + C 3 * X ^ 2 - X ^ 3 := by
    unfold truncation
    rw [Finset.prod_range_one, pow_zero, pow_one]
    have : (C (3 : ℤ) : Polynomial ℤ) = 3 := rfl
    rw [this]; ring
  rw [e]
  simp [coeff_X, coeff_one, coeff_X_pow]


/-! Group B: generic coefficient extraction, Thue-Morse sign -/

/-- Helper: explicit expansion of the cube with `C 3` coefficients and `X ^ k` monomials. -/
lemma one_sub_X_cube :
    ((1 : Polynomial ℤ) - X) ^ 3 = 1 - C 3 * X ^ 1 + C 3 * X ^ 2 - X ^ 3 := by
  rw [show (C (3 : ℤ) : Polynomial ℤ) = 3 from map_ofNat C 3]
  ring

/-- Helper: coefficient of `X^k * P(X^2)` at an index `n = k + 2 * j`. -/
lemma coeff_X_pow_mul_expand_two (P : Polynomial ℤ) (k n j : ℕ) (h : n = k + 2 * j) :
    (X ^ k * expand ℤ 2 P).coeff n = P.coeff j := by
  rw [coeff_X_pow_mul', if_pos (by omega), coeff_expand (by norm_num), if_pos (by omega)]
  congr 1
  omega

/-- Helper: coefficient of `X^k * P(X^2)` at an index of parity opposite to `k` vanishes. -/
lemma coeff_X_pow_mul_expand_two_odd (P : Polynomial ℤ) (k n : ℕ) (h : (n + k) % 2 = 1) :
    (X ^ k * expand ℤ 2 P).coeff n = 0 := by
  rw [coeff_X_pow_mul']
  split_ifs with hk
  · rw [coeff_expand (by norm_num), if_neg (by omega)]
  · rfl

/-- Even coefficients of `(1 - X)^3 * P(X^2)`. -/
lemma coeff_cube_mul_expand_even (P : Polynomial ℤ) (m : ℕ) :
    ((1 - X) ^ 3 * expand ℤ 2 P).coeff (2 * (m + 1)) = P.coeff (m + 1) + 3 * P.coeff m := by
  have e0 := coeff_X_pow_mul_expand_two P 0 (2 * (m + 1)) (m + 1) (by omega)
  have e1 := coeff_X_pow_mul_expand_two_odd P 1 (2 * (m + 1)) (by omega)
  have e2 := coeff_X_pow_mul_expand_two P 2 (2 * (m + 1)) m (by omega)
  have e3 := coeff_X_pow_mul_expand_two_odd P 3 (2 * (m + 1)) (by omega)
  rw [pow_zero, one_mul] at e0
  rw [one_sub_X_cube, sub_mul, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc,
    coeff_sub, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, e0, e1, e2, e3]
  ring

/-- Odd coefficients of `(1 - X)^3 * P(X^2)`. -/
lemma coeff_cube_mul_expand_odd (P : Polynomial ℤ) (m : ℕ) :
    ((1 - X) ^ 3 * expand ℤ 2 P).coeff (2 * (m + 1) + 1) = -3 * P.coeff (m + 1) - P.coeff m := by
  have e0 := coeff_X_pow_mul_expand_two_odd P 0 (2 * (m + 1) + 1) (by omega)
  have e1 := coeff_X_pow_mul_expand_two P 1 (2 * (m + 1) + 1) (m + 1) (by omega)
  have e2 := coeff_X_pow_mul_expand_two_odd P 2 (2 * (m + 1) + 1) (by omega)
  have e3 := coeff_X_pow_mul_expand_two P 3 (2 * (m + 1) + 1) m (by omega)
  rw [pow_zero, one_mul] at e0
  rw [one_sub_X_cube, sub_mul, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc,
    coeff_sub, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, e0, e1, e2, e3]
  ring

lemma thue_two_mul (q : ℕ) : thue (2 * q) = thue q := by
  unfold thue
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · rw [Nat.digits_base_mul (by norm_num) hq, List.sum_cons, zero_add]

lemma thue_two_mul_add_one (q : ℕ) : thue (2 * q + 1) = -thue q := by
  unfold thue
  rw [show 2 * q + 1 = 1 + 2 * q by ring,
    Nat.digits_add 2 (by norm_num) 1 q (by norm_num) (Or.inl one_ne_zero),
    List.sum_cons, pow_add]
  simp


/-- Helper: peel the lowest base-4 digit. Used by the three zeroIndex lemmas below. -/
lemma digits_four_cons (c r : ℕ) (hr : r < 4) (hpos : 0 < 4 * c + r) :
    Nat.digits 4 (4 * c + r) = r :: Nat.digits 4 c := by
  rw [Nat.digits_def' (by norm_num) hpos]
  have h1 : (4 * c + r) % 4 = r := by omega
  have h2 : (4 * c + r) / 4 = c := by omega
  rw [h1, h2]

/-- Indices congruent to 1 or 2 mod 4 are never zero indices (lowest digit of b would be 3 or 2). -/
lemma not_zeroIndex_of_mod (m : ℕ) (h : m % 4 = 1 ∨ m % 4 = 2) : ¬ zeroIndex m := by
  rintro ⟨b, rfl, hb⟩
  obtain ⟨c, r, rfl, hr, hr2⟩ : ∃ c r, b = 4 * c + r ∧ r < 4 ∧ 2 ≤ r :=
    ⟨b / 4, b % 4, by omega, by omega, by omega⟩
  rw [digits_four_cons c r hr (by omega)] at hb
  have := hb r (List.mem_cons_self ..)
  omega

/-- Zero indices: 4m+3 = 3(4b'+1) iff m = 3b' (prepend digit 1). -/
lemma zeroIndex_four_mul_add_three (m : ℕ) : zeroIndex (4 * m + 3) ↔ zeroIndex m := by
  constructor
  · rintro ⟨b, h, hb⟩
    obtain ⟨c, rfl⟩ : ∃ c, b = 4 * c + 1 := ⟨b / 4, by omega⟩
    rw [digits_four_cons c 1 (by norm_num) (by omega)] at hb
    exact ⟨c, by omega, fun t ht => hb t (List.mem_cons_of_mem _ ht)⟩
  · rintro ⟨c, h, hc⟩
    refine ⟨4 * c + 1, by omega, ?_⟩
    rw [digits_four_cons c 1 (by norm_num) (by omega)]
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact le_rfl
    · exact hc t ht

/-- Zero indices: 4(m+1) = 3(4b') iff m+1 = 3b' (prepend digit 0). -/
lemma zeroIndex_four_mul (m : ℕ) : zeroIndex (4 * (m + 1)) ↔ zeroIndex (m + 1) := by
  constructor
  · rintro ⟨b, h, hb⟩
    obtain ⟨c, rfl⟩ : ∃ c, b = 4 * c + 0 := ⟨b / 4, by omega⟩
    rw [digits_four_cons c 0 (by norm_num) (by omega)] at hb
    exact ⟨c, by omega, fun t ht => hb t (List.mem_cons_of_mem _ ht)⟩
  · rintro ⟨c, h, hc⟩
    refine ⟨4 * c + 0, by omega, ?_⟩
    rw [digits_four_cons c 0 (by norm_num) (by omega)]
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Nat.zero_le _
    · exact hc t ht

/-- (R0) -/
lemma a_even (n : ℕ) : a (2 * (n + 1)) = a (n + 1) + 3 * a n := by
  have h1 : n + 1 < 2 ^ (n + 2) := by
    have := Nat.lt_two_pow_self (n := n + 2); omega
  have h0 : n < 2 ^ (n + 2) := by omega
  have h2 : 2 * (n + 1) < 2 ^ (n + 2 + 1) := by rw [pow_succ]; omega
  rw [a_eq_coeff (n + 2 + 1) _ h2, truncation_succ_expand, coeff_cube_mul_expand_even,
    ← a_eq_coeff _ _ h1, ← a_eq_coeff _ _ h0]

/-- (R1) -/
lemma a_odd (n : ℕ) : a (2 * (n + 1) + 1) = -3 * a (n + 1) - a n := by
  have h1 : n + 1 < 2 ^ (n + 2) := by
    have := Nat.lt_two_pow_self (n := n + 2); omega
  have h0 : n < 2 ^ (n + 2) := by omega
  have h2 : 2 * (n + 1) + 1 < 2 ^ (n + 2 + 1) := by rw [pow_succ]; omega
  rw [a_eq_coeff (n + 2 + 1) _ h2, truncation_succ_expand, coeff_cube_mul_expand_odd,
    ← a_eq_coeff _ _ h1, ← a_eq_coeff _ _ h0]

lemma a_two : a 2 = 0 := by
  have := a_even 0
  rw [a_zero, a_one] at this
  simpa using this

lemma a_three : a 3 = 8 := by
  have := a_odd 0
  rw [a_zero, a_one] at this
  simpa using this

/-- `a(4k+3) = 8 a(k)`. -/
lemma a_four_mul_add_three (k : ℕ) : a (4 * k + 3) = 8 * a k := by
  rcases k with _ | k
  · simpa [a_zero] using a_three
  · have e1 : 4 * (k + 1) + 3 = 2 * ((2 * (k + 1)) + 1) + 1 := by ring
    have e2 : 2 * (k + 1) + 1 + 1 = 2 * (k + 1 + 1) := by ring
    have h := a_odd (2 * (k + 1))
    rw [← e1, a_odd k, a_even k] at h
    rw [h]; ring

/-- `a(4(k+1)+2) = 8 a(k)`. -/
lemma a_four_mul_add_two (k : ℕ) : a (4 * (k + 1) + 2) = 8 * a k := by
  have e1 : 4 * (k + 1) + 2 = 2 * ((2 * (k + 1)) + 1) := by ring
  have h := a_even (2 * (k + 1))
  rw [← e1, a_odd k, a_even k] at h
  rw [h]; ring

/-- `a(4k)` and `a(4k+1)` are odd (strong induction using R0, R1 and the two `8 *` identities). -/
lemma a_parity (k : ℕ) : Odd (a (4 * k)) ∧ Odd (a (4 * k + 1)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | k
  · refine ⟨?_, ?_⟩
    · rw [Int.odd_iff]; simp [a_zero]
    · rw [Int.odd_iff]; simp [a_one]
  · have he := a_even (2 * k + 1)
    have ho := a_odd (2 * k + 1)
    have e1 : 4 * (k + 1) = 2 * (2 * k + 1 + 1) := by ring
    rw [e1, he, ho]
    have hp : (a (2 * k + 1 + 1) + a (2 * k + 1)) % 2 = 1 := by
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · have h1 := (ih j (by omega)).2
        rw [Int.odd_iff] at h1
        have e3 : 2 * (2 * j) + 1 = 4 * j + 1 := by ring
        have h2 : a (2 * (2 * j) + 1 + 1) % 2 = 0 := by
          rcases j with _ | j
          · simp [a_two]
          · have h8 := a_four_mul_add_two j
            have e : 2 * (2 * (j + 1)) + 1 + 1 = 4 * (j + 1) + 2 := by ring
            rw [e, h8]; omega
        rw [e3] at h2 ⊢
        omega
      · have h1 := (ih (j + 1) (by omega)).1
        rw [Int.odd_iff] at h1
        have e3 : 2 * (2 * j + 1) + 1 + 1 = 4 * (j + 1) := by ring
        have e4 : 2 * (2 * j + 1) + 1 = 4 * j + 3 := by ring
        have h8 := a_four_mul_add_three j
        rw [e3, e4, h8]
        omega
    rw [Int.odd_iff, Int.odd_iff]
    omega

/-- Second conjunct. Strong induction, split `n` mod 4. -/
lemma a_eq_zero_iff (n : ℕ) : a n = 0 ↔ zeroIndex (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  obtain ⟨k, hk⟩ : ∃ k, n = 4 * k ∨ n = 4 * k + 1 ∨ n = 4 * k + 2 ∨ n = 4 * k + 3 :=
    ⟨n / 4, by omega⟩
  rcases hk with rfl | rfl | rfl | rfl
  · have h1 := (a_parity k).1
    rw [Int.odd_iff] at h1
    have h2 := not_zeroIndex_of_mod (4 * k + 1) (by omega)
    constructor
    · intro h; rw [h] at h1; omega
    · intro h; exact absurd h h2
  · have h1 := (a_parity k).2
    rw [Int.odd_iff] at h1
    have h2 := not_zeroIndex_of_mod (4 * k + 1 + 1) (by omega)
    constructor
    · intro h; rw [h] at h1; omega
    · intro h; exact absurd h h2
  · have hz : zeroIndex (4 * k + 2 + 1) ↔ zeroIndex k := zeroIndex_four_mul_add_three k
    rw [hz]
    rcases k with _ | j
    · have h0 : zeroIndex 0 := ⟨0, by simp⟩
      simp [a_two, h0]
    · rw [a_four_mul_add_two j, ← ih j (by omega)]
      constructor
      · intro h; omega
      · intro h; rw [h]; ring
  · have hz : zeroIndex (4 * k + 3 + 1) ↔ zeroIndex (k + 1) := zeroIndex_four_mul k
    rw [hz, a_four_mul_add_three k, ← ih k (by omega)]
    constructor
    · intro h; omega
    · intro h; rw [h]; ring

/-- First conjunct. Strong induction on the index, split mod 6; uses only
`a_zero`, `a_one`, `a_even`, `a_odd`, `thue_two_mul`, `thue_two_mul_add_one`. -/
lemma a_mod_three (n : ℕ) :
    a (3 * n) ≡ thue n [ZMOD 3] ∧ (3 : ℤ) ∣ a (3 * n + 1) ∧ (3 : ℤ) ∣ a (3 * n + 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · rcases q with _ | r
    · refine ⟨?_, ?_, ?_⟩
      · simp [a_zero, thue]
      · simp [a_one]
      · simp [a_two]
    · obtain ⟨-, -, hr2⟩ := ih r (by omega)
      obtain ⟨hq0, hq1, -⟩ := ih (r + 1) (by omega)
      have e0 : 3 * (2 * (r + 1)) = 2 * (3 * r + 2 + 1) := by ring
      have e1 : 3 * (2 * (r + 1)) + 2 = 2 * (3 * (r + 1) + 1) := by ring
      have e2 : 3 * r + 2 + 1 = 3 * (r + 1) := by ring
      have f0 := a_even (3 * r + 2)
      have f1 := a_odd (3 * r + 2)
      have f2 := a_even (3 * (r + 1))
      rw [e1, f2, e0, f0, f1, e2, thue_two_mul]
      unfold Int.ModEq at hq0 ⊢
      refine ⟨by omega, by omega, by omega⟩
  · obtain ⟨hq0, hq1, hq2⟩ := ih q (by omega)
    have e0 : 3 * (2 * q + 1) = 2 * (3 * q + 1) + 1 := by ring
    have e1 : 3 * (2 * q + 1) + 1 = 2 * (3 * q + 1 + 1) := by ring
    have e2 : 3 * (2 * q + 1) + 2 = 2 * (3 * q + 1 + 1) + 1 := by ring
    have f0 := a_odd (3 * q)
    have f1 := a_even (3 * q + 1)
    have f2 := a_odd (3 * q + 1)
    have e3 : 3 * q + 1 + 1 = 3 * q + 2 := by ring
    rw [e2, f2, e1, f1, e0, f0, e3, thue_two_mul_add_one]
    unfold Int.ModEq at hq0 ⊢
    refine ⟨by omega, by omega, by omega⟩

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_oeis_a373308.main :=
  ⟨OMA.Work.a_mod_three, OMA.Work.a_eq_zero_iff⟩
