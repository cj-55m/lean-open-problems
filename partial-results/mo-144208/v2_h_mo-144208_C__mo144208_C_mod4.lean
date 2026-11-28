import Mathlib

namespace OMA.MO144208C

open Finset

/-- `x = 2^e * odd` -/
def V (x e : ℕ) : Prop := ∃ u, x = 2 ^ e * (2 * u + 1)

lemma V_val {x e : ℕ} (h : V x e) : padicValNat 2 x = e := by
  obtain ⟨u, rfl⟩ := h
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

lemma V_ne {x e : ℕ} (h : V x e) : x ≠ 0 := by
  obtain ⟨u, rfl⟩ := h; positivity

lemma V_add {x y e : ℕ} (h : V x e) (hy : 2 ^ (e + 1) ∣ y) : V (x + y) e := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨q, rfl⟩ := hy
  exact ⟨u + q, by ring⟩

lemma V_of_mod {x s : ℕ} (h : x ≡ 2 ^ s [MOD 2 ^ (s + 1)]) : V x s := by
  have h1 : x % 2 ^ (s + 1) = 2 ^ s := by
    rw [h]; apply Nat.mod_eq_of_lt; rw [pow_succ]; have : 0 < 2 ^ s := by positivity
    omega
  refine ⟨x / 2 ^ (s + 1), ?_⟩
  have h2 := Nat.div_add_mod x (2 ^ (s + 1))
  rw [h1, pow_succ] at h2
  rw [pow_succ]
  linarith

lemma modEq_sum {s : Finset ℕ} {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i ∈ s, f i ≡ g i [MOD n]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD n] := by
  unfold Nat.ModEq
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod s n g]
  congr 1
  exact Finset.sum_congr rfl h

lemma shift_even (M r j : ℕ) (hM : 2 ∣ M) : (M + r) ^ (2 * j) ≡ r ^ (2 * j) [MOD 2 * M] := by
  rw [pow_mul, pow_mul]
  apply Nat.ModEq.pow
  obtain ⟨t, rfl⟩ := hM
  have e : (2 * t + r) ^ 2 = r ^ 2 + 2 * (2 * t) * (t + r) := by ring
  rw [e]
  exact Nat.add_mul_mod_self_left _ _ _

/-- power sums over a full residue system mod `2^(s+1)`, even exponent -/
lemma T_even (j : ℕ) : ∀ s : ℕ,
    (∑ r ∈ range (2 ^ (s + 1)), r ^ (2 * j + 2)) ≡ 2 ^ s [MOD 2 ^ (s + 1)] := by
  intro s
  induction s with
  | zero => simp [Finset.sum_range_succ, Nat.ModEq]
  | succ s ih =>
    have e : 2 ^ (s + 1 + 1) = 2 ^ (s + 1) + 2 ^ (s + 1) := by ring
    have e2 : 2 ^ (s + 1 + 1) = 2 * 2 ^ (s + 1) := by ring
    rw [e, Finset.sum_range_add, ← e, e2]
    have h1 : (∑ x ∈ range (2 ^ (s + 1)), (2 ^ (s + 1) + x) ^ (2 * j + 2)) ≡
        (∑ x ∈ range (2 ^ (s + 1)), x ^ (2 * j + 2)) [MOD 2 * 2 ^ (s + 1)] := by
      apply modEq_sum
      intro x _
      have := shift_even (2 ^ (s + 1)) x (j + 1) (Dvd.intro_left _ rfl)
      simpa [mul_add] using this
    have h2 := (Nat.ModEq.add_left (∑ x ∈ range (2 ^ (s + 1)), x ^ (2 * j + 2)) h1)
    refine h2.trans ?_
    have h3 := Nat.ModEq.mul_left' 2 ih
    rw [← two_mul]
    refine h3.trans ?_
    have e3 : 2 * 2 ^ s = 2 ^ (s + 1) := by ring
    rw [e3]

lemma block_sum (M c : ℕ) : ∀ m : ℕ,
    (∑ k ∈ range (M * m), k ^ c) ≡ m * (∑ r ∈ range M, r ^ c) [MOD M] := by
  intro m
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, add_mul, one_mul]
    apply Nat.ModEq.add ih
    apply modEq_sum
    intro x _
    apply Nat.ModEq.pow
    show (M * m + x) % M = x % M
    rw [Nat.add_comm, Nat.add_mul_mod_self_left]

/-- even exponent: range-sum up to `N = 2^(s+1) * odd` is `2^s * odd` -/
lemma R_even (s t j : ℕ) :
    V (∑ k ∈ range (2 ^ (s + 1) * (2 * t + 1)), k ^ (2 * j + 2)) s := by
  apply V_of_mod
  refine (block_sum (2 ^ (s + 1)) (2 * j + 2) (2 * t + 1)).trans ?_
  refine (Nat.ModEq.mul_left (2 * t + 1) (T_even j s)).trans ?_
  show (2 * t + 1) * 2 ^ s % 2 ^ (s + 1) = 2 ^ s % 2 ^ (s + 1)
  have e : (2 * t + 1) * 2 ^ s = 2 ^ s + 2 ^ (s + 1) * t := by ring
  rw [e, Nat.add_mul_mod_self_left]

lemma R_one (s t : ℕ) :
    V (∑ k ∈ range (2 ^ (s + 1) * (2 * t + 1)), k ^ 1) s := by
  simp only [pow_one]
  have h := Finset.sum_range_id_mul_two (2 ^ (s + 1) * (2 * t + 1))
  obtain ⟨p, hp⟩ : ∃ p, 2 ^ s * (2 * t + 1) = p + 1 :=
    ⟨2 ^ s * (2 * t + 1) - 1, by have : 0 < 2 ^ s * (2 * t + 1) := by positivity
                                 omega⟩
  have e : 2 ^ (s + 1) * (2 * t + 1) = 2 * (p + 1) := by rw [← hp]; ring
  have e' : 2 * (p + 1) - 1 = 2 * p + 1 := by omega
  rw [e, e'] at h
  rw [e]
  refine ⟨2 * t * p + t + p, ?_⟩
  have h' : (∑ i ∈ range (2 * (p + 1)), i) = (p + 1) * (2 * p + 1) := by nlinarith
  rw [h', ← hp]; ring

lemma term_odd (N k j : ℕ) (hk : k ≤ N) :
    ((N : ℤ) ^ 2) ∣ (k : ℤ) ^ (2 * j + 3) + ((N - k : ℕ) : ℤ) ^ (2 * j + 3)
      - (2 * j + 3) * N * (k : ℤ) ^ (2 * j + 2) := by
  obtain ⟨K, hK⟩ := Polynomial.powAddExpansion (-(k : ℤ)) (N : ℤ) (2 * j + 3)
  have e : 2 * j + 3 - 1 = 2 * j + 2 := by omega
  rw [e] at hK
  have o1 : (-(k : ℤ)) ^ (2 * j + 3) = -(k : ℤ) ^ (2 * j + 3) :=
    Odd.neg_pow ⟨j + 1, by ring⟩ _
  have o2 : (-(k : ℤ)) ^ (2 * j + 2) = (k : ℤ) ^ (2 * j + 2) :=
    Even.neg_pow ⟨j + 1, by ring⟩ _
  rw [o1, o2] at hK
  rw [Nat.cast_sub hk]
  refine ⟨K, ?_⟩
  have e3 : ((N : ℤ) - k) = -(k : ℤ) + N := by ring
  rw [e3, hK]
  push_cast
  ring

/-- odd exponent `≥ 3`: range-sum up to `N = 2^(s+1) * odd` is `2^(2s) * odd` -/
lemma R_odd (s t j : ℕ) :
    V (∑ k ∈ range (2 ^ (s + 1) * (2 * t + 1)), k ^ (2 * j + 3)) (2 * s) := by
  obtain ⟨u, hu⟩ := R_even s t j
  set N := 2 ^ (s + 1) * (2 * t + 1) with hN
  set Rc := ∑ k ∈ range N, k ^ (2 * j + 3) with hRc
  set Re := ∑ k ∈ range N, k ^ (2 * j + 2) with hRe
  have hsum : ((N : ℤ) ^ 2) ∣ ∑ k ∈ range (N + 1), ((k : ℤ) ^ (2 * j + 3)
      + ((N - k : ℕ) : ℤ) ^ (2 * j + 3) - (2 * j + 3) * N * (k : ℤ) ^ (2 * j + 2)) := by
    apply Finset.dvd_sum
    intro k hk
    exact term_odd N k j (by simp at hk; omega)
  have hrefl := Finset.sum_range_reflect (fun k : ℕ => (k : ℤ) ^ (2 * j + 3)) (N + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hrefl, ← Finset.mul_sum,
    Finset.sum_range_succ, Finset.sum_range_succ] at hsum
  have c1 : (∑ x ∈ range N, (x : ℤ) ^ (2 * j + 3)) = (Rc : ℤ) := by
    rw [hRc]; push_cast; rfl
  have c2 : (∑ x ∈ range N, (x : ℤ) ^ (2 * j + 2)) = (Re : ℤ) := by
    rw [hRe]; push_cast; rfl
  rw [c1, c2] at hsum
  obtain ⟨K, hK⟩ := hsum
  have hNz : (N : ℤ) = 2 ^ (s + 1) * (2 * t + 1) := by rw [hN]; push_cast; ring
  have hRez : (Re : ℤ) = 2 ^ s * (2 * u + 1) := by rw [hu]; push_cast; ring
  have hN2 : (N : ℤ) ^ 2 = 4 * 2 ^ (2 * s) * (2 * t + 1) ^ 2 := by rw [hNz]; ring
  have hNRe : (N : ℤ) * Re = 2 * 2 ^ (2 * s) * (2 * t + 1) * (2 * u + 1) := by
    rw [hNz, hRez]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (Rc : ℤ) = 2 ^ (2 * s) * (2 * z + 1) := by
    refine ⟨4 * j * t * u + 2 * j * u + 6 * t * u + 3 * u + 2 * j * t + j + 3 * t + 1
      + (K + (2 * j + 1) * (N : ℤ) ^ (2 * j + 1)) * (2 * t + 1) ^ 2, ?_⟩
    have h2 : (2 : ℤ) * Rc = 2 * (2 ^ (2 * s) * (2 * (4 * j * t * u + 2 * j * u + 6 * t * u
      + 3 * u + 2 * j * t + j + 3 * t + 1
      + (K + (2 * j + 1) * (N : ℤ) ^ (2 * j + 1)) * (2 * t + 1) ^ 2) + 1)) := by
      linear_combination hK + (2 * (j : ℤ) + 3) * hNRe
        + (K + (2 * j + 1) * (N : ℤ) ^ (2 * j + 1)) * hN2
    linarith
  have hz0 : 0 ≤ z := by
    by_contra hneg
    have : (2 : ℤ) ^ (2 * s) * (2 * z + 1) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by omega)
    have : (0 : ℤ) ≤ Rc := Int.natCast_nonneg _
    omega
  refine ⟨z.toNat, ?_⟩
  have hzz : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
  have : (Rc : ℤ) = ((2 ^ (2 * s) * (2 * z.toNat + 1) : ℕ) : ℤ) := by
    push_cast; rw [hzz]; exact hz
  exact_mod_cast this

lemma icc_eq (n c : ℕ) (hc : 0 < c) :
    ∑ k ∈ Icc 1 n, k ^ c = ∑ k ∈ range (n + 1), k ^ c := by
  induction n with
  | zero => simp [hc.ne']
  | succ n ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]

/-- 2-adic shape of the power sums `S_c(n)` when `n` or `n+1` is `2^(s+1) * odd`. -/
lemma S_shape (s t n c : ℕ) (hc : 0 < c)
    (hn : n = 2 ^ (s + 1) * (2 * t + 1) ∨ n + 1 = 2 ^ (s + 1) * (2 * t + 1)) :
    ((c = 1 ∨ c % 2 = 0) → V (∑ k ∈ Icc 1 n, k ^ c) s) ∧
    ((c % 2 = 1 ∧ 3 ≤ c) → V (∑ k ∈ Icc 1 n, k ^ c) (2 * s)) := by
  have hR1 : (c = 1 ∨ c % 2 = 0) → V (∑ k ∈ range (2 ^ (s + 1) * (2 * t + 1)), k ^ c) s := by
    rintro (rfl | h)
    · exact R_one s t
    · obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j + 2 := ⟨c / 2 - 1, by omega⟩
      exact R_even s t j
  have hR2 : (c % 2 = 1 ∧ 3 ≤ c) →
      V (∑ k ∈ range (2 ^ (s + 1) * (2 * t + 1)), k ^ c) (2 * s) := by
    rintro ⟨h1, h2⟩
    obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j + 3 := ⟨(c - 3) / 2, by omega⟩
    exact R_odd s t j
  rw [icc_eq n c hc]
  rcases hn with hn | hn
  · rw [sum_range_succ, hn]
    constructor
    · intro h
      apply V_add (hR1 h)
      exact (Dvd.intro _ rfl).trans (dvd_pow_self _ hc.ne')
    · intro h
      apply V_add (hR2 h)
      have h1 : (2 ^ (s + 1)) ^ c ∣ (2 ^ (s + 1) * (2 * t + 1)) ^ c :=
        pow_dvd_pow_of_dvd (Dvd.intro _ rfl) c
      refine Dvd.dvd.trans ?_ h1
      rw [← pow_mul]
      apply pow_dvd_pow
      nlinarith [h.2]
  · rw [hn]; exact ⟨hR1, hR2⟩

lemma decomp (N : ℕ) (h4 : N % 4 = 0) (hpos : 0 < N) :
    ∃ s t, N = 2 ^ (s + 1 + 1) * (2 * t + 1) := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
  obtain ⟨t, rfl⟩ := hm
  rcases k with _ | _ | k
  · omega
  · omega
  · exact ⟨k, t, rfl⟩

/-! ### a = 1, b = 2 forces c = 3 (from the first wave) -/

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

/-- The conjecture for all `n ≡ 0, 3 (mod 4)`, up to the single residual family
`b = 2`, `a` even, `c` odd `≥ 5`. -/
theorem main_mod4 : ∀ a b c n : ℕ, 0 < a → 2 ≤ b → 0 < c → 2 ≤ n → (n % 4 = 0 ∨ n % 4 = 3) →
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b = ∑ k ∈ Finset.Icc 1 n, k ^ c →
    (a, b, c) = (1, 2, 3) ∨ (b = 2 ∧ a % 2 = 0 ∧ c % 2 = 1 ∧ 3 ≤ c) := by
  intro a b c n ha hb hc hn hmod h
  obtain ⟨s, t, hst⟩ : ∃ s t, n = 2 ^ (s + 1 + 1) * (2 * t + 1) ∨
      n + 1 = 2 ^ (s + 1 + 1) * (2 * t + 1) := by
    rcases hmod with h0 | h3
    · obtain ⟨s, t, e⟩ := decomp n h0 (by omega); exact ⟨s, t, Or.inl e⟩
    · obtain ⟨s, t, e⟩ := decomp (n + 1) (by omega) (by omega); exact ⟨s, t, Or.inr e⟩
  have hA := S_shape (s + 1) t n a ha hst
  have hC := S_shape (s + 1) t n c hc hst
  have key : ∀ ea ec : ℕ, V (∑ k ∈ Icc 1 n, k ^ a) ea → V (∑ k ∈ Icc 1 n, k ^ c) ec →
      b * ea = ec := by
    intro ea ec h1 h2
    have : padicValNat 2 ((∑ k ∈ Icc 1 n, k ^ a) ^ b) = b * padicValNat 2 (∑ k ∈ Icc 1 n, k ^ a) := by
      apply padicValNat.pow
    rw [h, V_val h1, V_val h2] at this
    exact this.symm
  have hacase : (a = 1 ∨ a % 2 = 0) ∨ (a % 2 = 1 ∧ 3 ≤ a) := by omega
  have hccase : (c = 1 ∨ c % 2 = 0) ∨ (c % 2 = 1 ∧ 3 ≤ c) := by omega
  rcases hacase with ha1 | ha2
  · rcases hccase with hc1 | hc2
    · exfalso
      have := key _ _ (hA.1 ha1) (hC.1 hc1)
      nlinarith
    · have hk := key _ _ (hA.1 ha1) (hC.2 hc2)
      have hb2 : b = 2 := by
        have : (s + 1) * b = (s + 1) * 2 := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      rcases ha1 with rfl | ha1
      · left
        subst hb2
        rw [a1b2 c n hn h]
      · right; exact ⟨hb2, ha1, hc2.1, hc2.2⟩
  · exfalso
    rcases hccase with hc1 | hc2
    · have := key _ _ (hA.2 ha2) (hC.1 hc1)
      nlinarith
    · have := key _ _ (hA.2 ha2) (hC.2 hc2)
      nlinarith

/-! ### the residual family `b = 2`, `a` even, `c` odd dies mod 3 for `n % 9 ∈ {2,…,6}` -/

lemma pow_odd3 (k j : ℕ) : k ^ (2 * j + 1) ≡ k [MOD 3] := by
  induction j with
  | zero => simpa using Nat.ModEq.refl k
  | succ j ih =>
    have e : k ^ (2 * (j + 1) + 1) = k ^ (2 * j + 1) * k ^ 2 := by ring
    rw [e]
    have h3 : k * k ^ 2 ≡ k [MOD 3] := by
      unfold Nat.ModEq
      rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;>
        simp [Nat.mul_mod, Nat.pow_mod, h]
    exact (ih.mul_right _).trans h3

lemma pow_even3 (k j : ℕ) : k ^ (2 * j + 2) ≡ k ^ 2 [MOD 3] := by
  induction j with
  | zero => simpa using Nat.ModEq.refl (k ^ 2)
  | succ j ih =>
    have e : k ^ (2 * (j + 1) + 2) = k ^ (2 * j + 2) * k ^ 2 := by ring
    rw [e]
    have h3 : k ^ 2 * k ^ 2 ≡ k ^ 2 [MOD 3] := by
      unfold Nat.ModEq
      rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;>
        simp [Nat.mul_mod, Nat.pow_mod, h]
    exact (ih.mul_right _).trans h3

lemma squares (n : ℕ) : 6 * ∑ k ∈ Icc 1 n, k ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring

theorem mod3_kill (a c n : ℕ) (ha : 0 < a) (ha2 : a % 2 = 0) (hc2 : c % 2 = 1)
    (hr : n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6)
    (h : (∑ k ∈ Icc 1 n, k ^ a) ^ 2 = ∑ k ∈ Icc 1 n, k ^ c) : False := by
  obtain ⟨j, rfl⟩ : ∃ j, a = 2 * j + 2 := ⟨a / 2 - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, c = 2 * i + 1 := ⟨c / 2, by omega⟩
  have hx : (∑ k ∈ Icc 1 n, k ^ (2 * j + 2)) % 3 = (∑ k ∈ Icc 1 n, k ^ 2) % 3 :=
    modEq_sum (fun k _ => pow_even3 k j)
  have hy : (∑ k ∈ Icc 1 n, k ^ (2 * i + 1)) % 3 = (∑ k ∈ Icc 1 n, k) % 3 :=
    modEq_sum (fun k _ => pow_odd3 k i)
  have hsq : ((∑ k ∈ Icc 1 n, k ^ (2 * j + 2)) % 3) ^ 2 % 3
      = (∑ k ∈ Icc 1 n, k ^ (2 * i + 1)) % 3 := by
    rw [← h]; exact (Nat.pow_mod _ _ _).symm
  rw [hx, hy] at hsq
  have h1 := gauss n
  have h2 := squares n
  have hm : n ≡ n % 9 [MOD 9] := (Nat.mod_modEq n 9).symm
  have m1 : n * (n + 1) ≡ (n % 9) * (n % 9 + 1) [MOD 9] := hm.mul (hm.add_right 1)
  have m2 : n * (n + 1) * (2 * n + 1) ≡ (n % 9) * (n % 9 + 1) * (2 * (n % 9) + 1) [MOD 9] :=
    m1.mul ((hm.mul_left 2).add_right 1)
  rw [← h1] at m1
  rw [← h2] at m2
  unfold Nat.ModEq at m1 m2
  generalize (∑ k ∈ Icc 1 n, k ^ 2) = A at hsq m2
  generalize (∑ k ∈ Icc 1 n, k) = B at hsq m1
  rcases hr with hr | hr | hr | hr | hr <;> rw [hr] at m1 m2 <;> norm_num at m1 m2
  · have e1 : A % 3 = 2 := by omega
    have e2 : B % 3 = 0 := by omega
    rw [e1, e2] at hsq; norm_num at hsq
  · have e1 : A % 3 = 2 := by omega
    have e2 : B % 3 = 0 := by omega
    rw [e1, e2] at hsq; norm_num at hsq
  · have e1 : A % 3 = 0 := by omega
    have e2 : B % 3 = 1 := by omega
    rw [e1, e2] at hsq; norm_num at hsq
  · have e1 : A % 3 = 1 := by omega
    have e2 : B % 3 = 0 := by omega
    rw [e1, e2] at hsq; norm_num at hsq
  · have e1 : A % 3 = 1 := by omega
    have e2 : B % 3 = 0 := by omega
    rw [e1, e2] at hsq; norm_num at hsq

/-- The full conjecture for every `n` with `n % 4 ∈ {0, 3}` and `n % 9 ∈ {2, 3, 4, 5, 6}`
(i.e. `n % 36 ∈ {3, 4, 11, 12, 15, 20, 23, 24, 31, 32}`). -/
theorem main_mod36 : ∀ a b c n : ℕ, 0 < a → 2 ≤ b → 0 < c → 2 ≤ n → (n % 4 = 0 ∨ n % 4 = 3) →
    (n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6) →
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b = ∑ k ∈ Finset.Icc 1 n, k ^ c → (a, b, c) = (1, 2, 3) := by
  intro a b c n ha hb hc hn h4 h9 h
  rcases main_mod4 a b c n ha hb hc hn h4 h with h1 | ⟨rfl, ha2, hc2, -⟩
  · exact h1
  · exact (mod3_kill a c n ha ha2 hc2 h9 h).elim

end OMA.MO144208C
