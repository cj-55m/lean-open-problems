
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
    obtain ⟨j, hj⟩ := hm
    have hodd : Odd (m * (n + 1 + n)) := hm.mul ⟨n, by ring⟩
    have h2 : 2 ^ (v + 1) * 2 ∣ 2 ^ (v + 1) * (m * (n + 1 + n)) := by
      rcases hN with hN | hN
      · refine ⟨t + m * (2 ^ v * m), ?_⟩
        have : 2 ^ (v + 1) * (m * (n + 1 + n))
            = n * (n + 1) + 2 ^ (v + 1) * m * n := by rw [hN]; ring
        rw [this, ← hg]
        conv_lhs => rw [hN]
        ring
      · refine ⟨t + m * (2 ^ v * m), ?_⟩
        have : 2 ^ (v + 1) * (m * (n + 1 + n))
            = n * (n + 1) + (n + 1) * (2 ^ (v + 1) * m) := by rw [← hN]; ring
        rw [this, ← hg]
        ring
    have h3 := Nat.dvd_of_mul_dvd_mul_left (by positivity) h2
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h3)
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
theorem main_partial : ∀ a b c n : ℕ, 0 < a → 2 ≤ b → 0 < c → 2 ≤ n →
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

end OMA.MO144208
