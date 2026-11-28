import OMAStatements.S_oeis_a024206
import Mathlib

namespace OMA.A024206C
open OMA.S_oeis_a024206

theorem sqfree_primorial (n : ℕ) : Squarefree (primorial n) := by
  induction n with
  | zero => simp [primorial, Finset.filter_singleton, Nat.not_prime_zero]
  | succ n ih =>
    unfold primorial at ih ⊢
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.prod_insert (by simp)]
      rw [Nat.squarefree_mul_iff]
      refine ⟨?_, h.squarefree, ih⟩
      rw [Nat.Prime.coprime_iff_not_dvd h]
      intro hd
      have := (Nat.Prime.dvd_primorial_iff (n := n) h).1 (by simpa [primorial] using hd)
      omega
    · exact ih

theorem two_le_primorial {p : ℕ} (hp : p.Prime) : 2 ≤ primorial p := by
  have h2 : 2 ∣ primorial p := (Nat.Prime.dvd_primorial_iff Nat.prime_two).2 hp.two_le
  exact Nat.le_of_dvd (primorial_pos p) h2

/-- unfolding: the hypothesis is `(n+1)^2/4 = p#`. -/
theorem hyp_iff {n p : ℕ} (hn : 1 ≤ n) : a n + 1 = primorial p ↔ (n + 1) ^ 2 / 4 = primorial p := by
  unfold a
  have : 1 ≤ (n + 1) ^ 2 / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
  omega

/-- Case 1 (q even) is impossible. -/
theorem even_case {m p : ℕ} (hp : p.Prime) (h : (2 * m) ^ 2 / 4 = primorial p) : False := by
  have h1 : (2 * m) ^ 2 / 4 = m * m := by
    rw [show (2 * m) ^ 2 = 4 * (m * m) by ring]; exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [h1] at h
  have hs := sqfree_primorial p
  rw [← h] at hs
  have hu := hs m (dvd_refl _)
  have hm : m = 1 := Nat.isUnit_iff.1 hu
  have := two_le_primorial hp
  rw [← h, hm] at this
  omega

/-- So q = n+1 is odd and q^2 = 4 p# + 1. -/
theorem sq_eq {n p : ℕ} (hp : p.Prime) (h : (n + 1) ^ 2 / 4 = primorial p) :
    (n + 1) ^ 2 = 4 * primorial p + 1 := by
  rcases Nat.even_or_odd' (n + 1) with ⟨m, hm | hm⟩
  · rw [hm] at h; exact (even_case hp h).elim
  · rw [hm] at h ⊢
    have : (2 * m + 1) ^ 2 = 4 * (m * m + m) + 1 := by ring
    rw [this] at h ⊢
    omega

/-- Key lemma: every prime factor of q = n+1 exceeds p. -/
theorem factor_gt {n p r : ℕ} (hp : p.Prime) (h : (n + 1) ^ 2 / 4 = primorial p)
    (hr : r.Prime) (hd : r ∣ n + 1) : p < r := by
  by_contra hle
  have h1 : r ∣ primorial p := (Nat.Prime.dvd_primorial_iff hr).2 (by omega)
  have h2 : r ∣ (n + 1) ^ 2 := dvd_pow hd (by norm_num)
  rw [sq_eq hp h] at h2
  have h3 : r ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_left h1 4)).1 h2
  exact hr.one_lt.ne' (Nat.dvd_one.1 h3)

/-- Residual shape: a counterexample needs q = n+1 >= (p+1)^2. -/
theorem prime_of_small {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (h : (n + 1) ^ 2 / 4 = primorial p)
    (hs : n + 1 < (p + 1) ^ 2) : (n + 1).Prime := by
  by_contra hnp
  have hq : 2 ≤ n + 1 := by omega
  have hmf := Nat.minFac_prime (show n + 1 ≠ 1 by omega)
  have h1 := factor_gt hp h hmf (Nat.minFac_dvd _)
  obtain ⟨k, hk⟩ := Nat.minFac_dvd (n + 1)
  have hk1 : k ≠ 1 := by
    rintro rfl
    rw [mul_one] at hk
    exact hnp (hk ▸ hmf)
  have hkf := Nat.minFac_prime hk1
  have h2 := factor_gt hp h hkf ((Nat.minFac_dvd k).trans (Dvd.intro_left _ hk.symm))
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · omega
    · exact h0
  have h3 : k.minFac ≤ k := Nat.minFac_le hk0
  have : (p + 1) * (p + 1) ≤ (n + 1).minFac * k := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- Consequence: the statement holds for all primes p < 13 (since 4 p# + 1 < (p+1)^4 there). -/
theorem main_small : ∀ n p : ℕ, p < 13 → 1 ≤ n → p.Prime → a n + 1 = primorial p → (n + 1).Prime := by
  intro n p hp13 hn hp h
  rw [hyp_iff hn] at h
  apply prime_of_small hn hp h
  have hsq := sq_eq hp h
  have key : ∀ k : ℕ, k < 13 → 1 ≤ k → 4 * primorial k + 1 < ((k + 1) ^ 2) ^ 2 := by decide +kernel
  have hk := key p hp13 hp.one_lt.le
  by_contra hc
  rw [not_lt] at hc
  have := Nat.pow_le_pow_left hc 2
  omega


theorem nosq (N s q : ℕ) (h1 : s ^ 2 < N) (h2 : N < (s + 1) ^ 2) : q ^ 2 ≠ N := by
  intro h
  rw [← h] at h1 h2
  have a1 : s < q := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h1
  have a2 : q < s + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
  omega

theorem primes_lt_100 : ∀ k : ℕ, k < 100 → k.Prime → k < 13 ∨ k ∈ [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] := by
  decide +kernel
theorem prim_13 : primorial 13 = 30030 := by decide +kernel
theorem prim_17 : primorial 17 = 510510 := by decide +kernel
theorem prim_19 : primorial 19 = 9699690 := by decide +kernel
theorem prim_23 : primorial 23 = 223092870 := by decide +kernel
theorem prim_29 : primorial 29 = 6469693230 := by decide +kernel
theorem prim_31 : primorial 31 = 200560490130 := by decide +kernel
theorem prim_37 : primorial 37 = 7420738134810 := by decide +kernel
theorem prim_41 : primorial 41 = 304250263527210 := by decide +kernel
theorem prim_43 : primorial 43 = 13082761331670030 := by decide +kernel
theorem prim_47 : primorial 47 = 614889782588491410 := by decide +kernel
theorem prim_53 : primorial 53 = 32589158477190044730 := by decide +kernel
theorem prim_59 : primorial 59 = 1922760350154212639070 := by decide +kernel
theorem prim_61 : primorial 61 = 117288381359406970983270 := by decide +kernel
theorem prim_67 : primorial 67 = 7858321551080267055879090 := by decide +kernel
theorem prim_71 : primorial 71 = 557940830126698960967415390 := by decide +kernel
theorem prim_73 : primorial 73 = 40729680599249024150621323470 := by decide +kernel
theorem prim_79 : primorial 79 = 3217644767340672907899084554130 := by decide +kernel
theorem prim_83 : primorial 83 = 267064515689275851355624017992790 := by decide +kernel
theorem prim_89 : primorial 89 = 23768741896345550770650537601358310 := by decide +kernel
theorem prim_97 : primorial 97 = 2305567963945518424753102147331756070 := by decide +kernel

/-- The statement for all primes p < 100. -/
theorem main_lt_100 : ∀ n p : ℕ, p < 100 → 1 ≤ n → p.Prime → a n + 1 = primorial p → (n + 1).Prime := by
  intro n p hp100 hn hp h
  rcases primes_lt_100 p hp100 hp with h13 | hmem
  · exact main_small n p h13 hn hp h
  rw [hyp_iff hn] at h
  have hsq := sq_eq hp h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [prim_13] at hsq
    exact (nosq _ 346 _ (by norm_num) (by norm_num) hsq).elim
  · rw [prim_17] at hsq
    have a1 : n + 1 < 1430 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by rw [hsq]; norm_num)
    have a2 : 1428 < n + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by rw [hsq]; norm_num)
    have : n + 1 = 1429 := by omega
    rw [this]; norm_num
  · rw [prim_19] at hsq
    exact (nosq _ 6228 _ (by norm_num) (by norm_num) hsq).elim
  · rw [prim_23] at hsq
    exact (nosq _ 29872 _ (by norm_num) (by norm_num) hsq).elim
  · rw [prim_29] at hsq
    exact (nosq _ 160868 _ (by norm_num) (by norm_num) hsq).elim
  · rw [prim_31] at hsq
    exact (nosq _ 895679 _ (by norm_num) (by norm_num) hsq).elim
  · rw [prim_37] at hsq
    exact (nosq _ 5448206 _ (by norm_num) (by norm_num) hsq).elim
  · rw [prim_41] at hsq
    exact (nosq _ 34885542 _ (by norm_num) (by norm_num) hsq).elim
  · rw [prim_43] at hsq
    exact (nosq _ 228759798 _ (by norm_num) (by norm_num) hsq).elim
  · rw [prim_47] at hsq
    exact (nosq _ 1568298163 _ (by norm_num) (by norm_num) hsq).elim
  · rw [prim_53] at hsq
    exact (nosq _ 11417382971 _ (by norm_num) (by norm_num) hsq).elim
  · rw [prim_59] at hsq
    exact (nosq _ 87698582660 _ (by norm_num) (by norm_num) hsq).elim
  · rw [prim_61] at hsq
    exact (nosq _ 684947826799 _ (by norm_num) (by norm_num) hsq).elim
  · rw [prim_67] at hsq
    exact (nosq _ 5606539592682 _ (by norm_num) (by norm_num) hsq).elim
  · rw [prim_71] at hsq
    exact (nosq _ 47241542317189 _ (by norm_num) (by norm_num) hsq).elim
  · rw [prim_73] at hsq
    exact (nosq _ 403631914492642 _ (by norm_num) (by norm_num) hsq).elim
  · rw [prim_79] at hsq
    exact (nosq _ 3587558929043910 _ (by norm_num) (by norm_num) hsq).elim
  · rw [prim_83] at hsq
    exact (nosq _ 32684217334320603 _ (by norm_num) (by norm_num) hsq).elim
  · rw [prim_89] at hsq
    exact (nosq _ 308342289648017959 _ (by norm_num) (by norm_num) hsq).elim
  · rw [prim_97] at hsq
    exact (nosq _ 3036819365023555973 _ (by norm_num) (by norm_num) hsq).elim

end OMA.A024206C
