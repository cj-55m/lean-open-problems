import OMAStatements.S_oeis_a265210
import Mathlib

/-!
Proof idea (OEIS A265210, ternary digit columns of powers of 2). Write q = 2*3^j and look at
the digit of 2^n at position j+1.

* LTE by induction: 4^(3^j) = 1 + 3^(j+1) * w with 3 not dividing w. Hence
  2^(n+q) = 2^n + 3^(j+1) * (w * 2^n), so shifting n by q adds y = (w * 2^n) % 3, which is 1 or 2,
  to the digit (mod 3), and shifting by 2q adds 2y. So the digits at n, n+q, n+2q are a
  permutation of 0, 1, 2: this gives the period 3q = 2*3^(j+1), the equidistribution count
  (three blocks of length q), and shows that q is not a period.
* 3^(j+2) divides 2^(3^(j+1)) + 1, so 2^n + 2^(n+3^(j+1)) is divisible by 3^(j+2) and the digits
  at n and n + 3^(j+1) sum to 2. If 3^(j+1) were a period the digit would be constantly 1,
  contradicting the q-shift.
* Minimality: for a positive period t below 2*3^j, gcd(t, 2*3^j) is again a period (Bezout
  with forward shifts only, the domain 3^j <= 2^n being upward closed), and a proper divisor
  of 2*3^j divides 3^j or 2*3^(j-1), neither of which is a period.
-/

namespace OMA.Work

open Finset OMA.S_oeis_a265210

/-- Digits are below 3. -/
lemma digit_lt (j n : ℕ) : digit j n < 3 := Nat.mod_lt _ (by norm_num)

/-- A. Adding a multiple of 3^j shifts the j-th ternary digit. -/
lemma div_add_mul_mod (j x y : ℕ) :
    ((x + 3^j * y) / 3^j) % 3 = ((x / 3^j) % 3 + y) % 3 := by
  rw [Nat.add_mul_div_left _ _ (by positivity : 0 < 3^j)]
  omega

/-- B. 4^(3^j) = 1 + 3^(j+1) * w with 3 not dividing w (induction on j). -/
lemma four_pow_three_pow (j : ℕ) :
    ∃ w : ℕ, 4^(3^j) = 1 + 3^(j+1) * w ∧ ¬ 3 ∣ w := by
  induction j with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ j ih =>
    obtain ⟨w, hw, h3⟩ := ih
    refine ⟨w + 3 * (3^j * w^2 + 3^(2*j) * w^3), ?_, ?_⟩
    · rw [pow_succ 3 j, pow_mul, hw]
      ring
    · generalize 3^j * w^2 + 3^(2*j) * w^3 = X
      omega

/-- C. Shifting n by q = 2*3^j adds y in {1,2} to digit (j+1); shifting by 2q adds 2y. -/
lemma digit_shift (j n : ℕ) :
    ∃ y : ℕ, (y = 1 ∨ y = 2) ∧
      digit (j+1) (n + 2*3^j) = (digit (j+1) n + y) % 3 ∧
      digit (j+1) (n + 2*(2*3^j)) = (digit (j+1) n + 2*y) % 3 := by
  unfold digit
  obtain ⟨w, hw, h3⟩ := four_pow_three_pow j
  have h4 : (2:ℕ)^(2*3^j) = 4^(3^j) := by rw [pow_mul]; norm_num
  have e1 : 2^(n + 2*3^j) = 2^n + 3^(j+1) * (w * 2^n) := by
    rw [pow_add, h4, hw]; ring
  have e2 : 2^(n + 2*(2*3^j)) = 2^n + 3^(j+1) * (2*(w * 2^n) + 3 * (3^j * w^2 * 2^n)) := by
    rw [show n + 2*(2*3^j) = n + 2*3^j + 2*3^j by ring, pow_add, pow_add, h4, hw]; ring
  rw [e1, e2, div_add_mul_mod, div_add_mul_mod]
  have hy : ¬ 3 ∣ w * 2^n := by
    intro h
    rcases (Nat.prime_three.dvd_mul).mp h with h | h
    · exact h3 h
    · have := Nat.prime_three.dvd_of_dvd_pow h
      omega
  refine ⟨(w * 2^n) % 3, by omega, ?_, ?_⟩
  · omega
  · generalize 3^j * w^2 * 2^n = X
    generalize w * 2^n = Y
    generalize 2^n / 3^(j+1) = c
    omega

/-- D1. 3^(j+1) divides 2^(3^j) + 1. Used for the complement law of the shift by 3^(j+1). -/
lemma three_pow_dvd_two_pow_add_one (j : ℕ) : 3^(j+1) ∣ 2^(3^j) + 1 := by
  have h : ((3 : ℕ) : ℤ) ∣ (2 : ℤ) - (-1) := by norm_num
  have h2 := dvd_sub_pow_of_dvd_sub h j
  have hodd : Odd (3^j) := Odd.pow (by decide)
  rw [hodd.neg_one_pow] at h2
  have h3 : ((3^(j+1) : ℕ) : ℤ) ∣ ((2^(3^j) + 1 : ℕ) : ℤ) := by
    push_cast
    simpa using h2
  exact Int.natCast_dvd_natCast.mp h3

/-- Helper for D2 with 3^j generalized to M: if 3 | M, 3M | a + b and 3 does not divide a,
then the M-digits of a and b are complementary. -/
lemma digit_compl_aux (M a b : ℕ) (hM : 0 < M) (h3 : 3 ∣ M) (ha : ¬ 3 ∣ a)
    (hab : 3 * M ∣ a + b) : (a / M) % 3 + (b / M) % 3 = 2 := by
  have hra : 0 < a % M := by
    rcases Nat.eq_zero_or_pos (a % M) with h | h
    · exact absurd (dvd_trans h3 (Nat.dvd_of_mod_eq_zero h)) ha
    · exact h
  obtain ⟨k, hk⟩ := hab
  have a1 := Nat.mod_add_div a M
  have a2 := Nat.mod_add_div (a / M) 3
  have b1 := Nat.mod_add_div b M
  have b2 := Nat.mod_add_div (b / M) 3
  have hca : a / M % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hcb : b / M % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hra' : a % M < M := Nat.mod_lt _ hM
  have hrb' : b % M < M := Nat.mod_lt _ hM
  generalize a % M = ra at *
  generalize b % M = rb at *
  generalize a / M % 3 = ca at *
  generalize b / M % 3 = cb at *
  generalize a / M / 3 = ea at *
  generalize b / M / 3 = eb at *
  generalize a / M = qa at *
  generalize b / M = qb at *
  subst a2 b2 a1 b1
  have key : ra + rb + M * (ca + cb) + 3 * M * (ea + eb) = 3 * M * k := by
    rw [← hk]; ring
  have hS4 : M * (ca + cb) ≤ M * 4 := Nat.mul_le_mul_left _ (by omega)
  have hk1 : ea + eb < k := by
    by_contra hcon
    have hle : 3 * M * k ≤ 3 * M * (ea + eb) := Nat.mul_le_mul_left _ (not_lt.mp hcon)
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk1
  have key2 : ra + rb + M * (ca + cb) = 3 * M + 3 * M * d := by
    have e : 3 * M * (ea + eb + d + 1) = 3 * M * (ea + eb) + 3 * M + 3 * M * d := by ring
    omega
  have hd : d = 0 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exact h
    · have hle : 3 * M * 1 ≤ 3 * M * d := Nat.mul_le_mul_left _ h
      omega
  subst hd
  obtain ⟨S, hS⟩ : ∃ S, S = ca + cb := ⟨_, rfl⟩
  rw [← hS] at key2 ⊢
  have hSle : S ≤ 4 := by omega
  interval_cases S <;> omega

/-- D2. If 3^(j+1) | a + b and 3 does not divide a, the j-th digits of a and b sum to 2 (j > 0). -/
lemma digit_compl (j a b : ℕ) (hj : 0 < j) (ha : ¬ 3 ∣ a) (hab : 3^(j+1) ∣ a + b) :
    (a / 3^j) % 3 + (b / 3^j) % 3 = 2 := by
  have e : 3^(j+1) = 3 * 3^j := by ring
  rw [e] at hab
  exact digit_compl_aux (3^j) a b (by positivity) (dvd_pow_self 3 hj.ne') ha hab

/-- D. digit (j+1) (n + 3^(j+1)) = 2 - digit (j+1) n. -/
lemma digit_shift_three_pow (j n : ℕ) :
    digit (j+1) (n + 3^(j+1)) + digit (j+1) n = 2 := by
  show (2^(n + 3^(j+1)) / 3^(j+1)) % 3 + (2^n / 3^(j+1)) % 3 = 2
  have ha : ¬ 3 ∣ 2^n := by
    intro h
    have h2 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h
    omega
  have hab : 3^(j+1+1) ∣ 2^n + 2^(n + 3^(j+1)) := by
    have e : 2^n + 2^(n + 3^(j+1)) = 2^n * (2^(3^(j+1)) + 1) := by ring
    rw [e]
    exact Dvd.dvd.mul_left (three_pow_dvd_two_pow_add_one (j+1)) _
  have h := digit_compl (j+1) (2^n) (2^(n + 3^(j+1))) (Nat.succ_pos j) ha hab
  omega

/-- The domain {n | 3^j ≤ 2^n} is nonempty. -/
lemma exists_domain (j : ℕ) : ∃ n : ℕ, 3^j ≤ 2^n :=
  ⟨3^j, Nat.lt_two_pow_self.le⟩

/-- A multiple of a period is a period (the domain is upward closed). -/
lemma period_mul (j t k : ℕ) (h : columnPeriod j t) : columnPeriod j (k * t) := by
  induction k with
  | zero =>
    intro n _
    rw [Nat.zero_mul, Nat.add_zero]
  | succ k ih =>
    intro n hn
    have e : n + (k+1)*t = (n + k*t) + t := by ring
    have hn' : 3^j ≤ 2^(n + k*t) :=
      le_trans hn (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
    rw [e, h (n + k*t) hn', ih n hn]

/-- The gcd of two positive periods is a period (natural-number Bezout, forward shifts only). -/
lemma period_gcd (j t s : ℕ) (ht : 0 < t) (hs : 0 < s)
    (h1 : columnPeriod j t) (h2 : columnPeriod j s) : columnPeriod j (Nat.gcd t s) := by
  by_cases hgs : Nat.gcd t s = s
  · rw [hgs]; exact h2
  · have hlt : Nat.gcd t s < s := lt_of_le_of_ne (Nat.gcd_le_right t hs) hgs
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd hlt
    have hdm := Nat.div_add_mod (t*m) s
    rw [hm] at hdm
    intro n hn
    have hn' : 3^j ≤ 2^(n + Nat.gcd t s) :=
      le_trans hn (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
    have a1 := period_mul j s (t*m/s) h2 (n + Nat.gcd t s) hn'
    have a2 := period_mul j t m h1 n hn
    have e : n + Nat.gcd t s + t*m/s*s = n + m*t := by
      rw [mul_comm (t*m/s) s, mul_comm m t]; omega
    rw [← a1, e, a2]

/-- Proper divisors of 2*3^j divide 3^j or 2*3^(j-1). -/
lemma divisor_cases (j g : ℕ) (hg : g ∣ 2*3^j) (hlt : g < 2*3^j) :
    g ∣ 3^j ∨ ∃ i, j = i + 1 ∧ g ∣ 2*3^i := by
  by_cases hc : Nat.Coprime g 2
  · left; exact hc.dvd_of_dvd_mul_left hg
  · right
    have h2 : 2 ∣ g := (Nat.Prime.dvd_iff_not_coprime Nat.prime_two).2 (fun h => hc h.symm)
    obtain ⟨h, rfl⟩ := h2
    have hh : h ∣ 3^j := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hg
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hh
    have hkj : k < j :=
      lt_of_le_of_ne hk (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hkj
    exact ⟨k + i, rfl, Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 (Nat.le_add_right _ _))⟩

/-- Count: every window of length 3q contains each digit exactly q times. -/
lemma count_window (j start d : ℕ) (hd : d < 3) :
    ((Finset.range (2*3^(j+1))).filter (fun i => digit (j+1) (start+i) = d)).card = 2*3^j := by
  have key : ∀ i : ℕ,
      (if digit (j+1) (start+i) = d then 1 else 0)
        + (if digit (j+1) (start+(2*3^j+i)) = d then 1 else 0)
        + (if digit (j+1) (start+(2*3^j+2*3^j+i)) = d then 1 else 0) = 1 := by
    intro i
    obtain ⟨y, hy, h1, h2⟩ := digit_shift j (start+i)
    have e1 : start+(2*3^j+i) = start+i+2*3^j := by ring
    have e2 : start+(2*3^j+2*3^j+i) = start+i+2*(2*3^j) := by ring
    rw [e1, e2, h1, h2]
    have := digit_lt (j+1) (start+i)
    split_ifs <;> omega
  have e : 2*3^(j+1) = 2*3^j + 2*3^j + 2*3^j := by ring
  rw [Finset.card_filter, e, Finset.sum_range_add, Finset.sum_range_add,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl (fun i _ => key i)]
  simp

lemma digit_shift_ne (j n : ℕ) : digit (j+1) (n + 2*3^j) ≠ digit (j+1) n := by
  obtain ⟨y, hy, h1, -⟩ := digit_shift j n
  have := digit_lt (j+1) n
  omega

lemma digit_period (j : ℕ) : columnPeriod j (2*3^j) := by
  cases j with
  | zero =>
    intro n _
    show (2^(n + 2*3^0) / 3^0) % 3 = (2^n / 3^0) % 3
    have e : 2^(n + 2*3^0) = 2^n * 4 := by ring
    rw [e]; simp only [pow_zero, Nat.div_one]; omega
  | succ j =>
    intro n _
    obtain ⟨y, hy, h1, h2⟩ := digit_shift j n
    obtain ⟨y', hy', h1', h2'⟩ := digit_shift j (n + 2*3^j)
    have e : n + 2*3^(j+1) = n + 2*3^j + 2*(2*3^j) := by ring
    have e' : n + 2*3^j + 2*3^j = n + 2*(2*3^j) := by ring
    rw [e, h2']
    rw [e'] at h1'
    have := digit_lt (j+1) n
    omega

lemma not_period_q (j : ℕ) : ¬ columnPeriod (j+1) (2*3^j) := by
  intro h
  obtain ⟨n, hn⟩ := exists_domain (j+1)
  exact digit_shift_ne j n (h n hn)

lemma not_period_three_pow (j : ℕ) : ¬ columnPeriod j (3^j) := by
  intro h
  cases j with
  | zero =>
    have := h 0 (by norm_num)
    revert this
    show ¬ ((2^(0 + 3^0) / 3^0) % 3 = (2^0 / 3^0) % 3)
    norm_num
  | succ j =>
    obtain ⟨n, hn⟩ := exists_domain (j+1)
    have hn' : 3^(j+1) ≤ 2^(n + 2*3^j) :=
      le_trans hn (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
    have a1 := h n hn
    have a2 := h _ hn'
    have b1 := digit_shift_three_pow j n
    have b2 := digit_shift_three_pow j (n + 2*3^j)
    have c := digit_shift_ne j n
    omega

lemma period_dvd (j g t : ℕ) (h : columnPeriod j g) (hd : g ∣ t) : columnPeriod j t := by
  obtain ⟨k, rfl⟩ := hd
  rw [mul_comm]
  exact period_mul j g k h

lemma least (j t : ℕ) (ht : 0 < t) (hp : columnPeriod j t) : 2*3^j ≤ t := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hP : 0 < 2*3^j := by positivity
  have hg := period_gcd j t (2*3^j) ht hP hp (digit_period j)
  have hle : Nat.gcd t (2*3^j) ≤ t := Nat.gcd_le_left _ ht
  rcases divisor_cases j _ (Nat.gcd_dvd_right t (2*3^j)) (lt_of_le_of_lt hle hlt) with h | ⟨i, rfl, h⟩
  · exact not_period_three_pow j (period_dvd j _ _ hg h)
  · exact not_period_q i (period_dvd _ _ _ hg h)

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_oeis_a265210.main := by
  intro j
  refine ⟨⟨⟨by positivity, OMA.Work.digit_period j⟩, fun t ht => OMA.Work.least j t ht.1 ht.2⟩, ?_⟩
  intro hj start _ d hd
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [OMA.Work.count_window i start d hd]
  have : 2 * 3^(i+1) = (2*3^i) * 3 := by ring
  rw [this, Nat.mul_div_cancel _ (by norm_num)]
