import OMAStatements.S_oeis_a024206
import Mathlib

namespace OMA.A024206V2A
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


/-- bitwise integer square root search (structural recursion, kernel friendly). -/
def bs (N : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | b + 1, acc => if (acc + 2 ^ b) ^ 2 ≤ N then bs N b (acc + 2 ^ b) else bs N b acc

theorem bs_spec (N q : ℕ) (hq : q ^ 2 = N) : ∀ b acc : ℕ, acc ≤ q → q < acc + 2 ^ b → bs N b acc = q := by
  intro b
  induction b with
  | zero => intro acc h1 h2; simp only [bs]; omega
  | succ b ih =>
    intro acc h1 h2
    simp only [bs]
    have h2' : q < acc + 2 ^ b + 2 ^ b := by rw [pow_succ] at h2; omega
    split_ifs with hc
    · apply ih _ _ h2'
      rw [← hq] at hc
      exact le_of_pow_le_pow_left₀ (by norm_num) (Nat.zero_le _) hc
    · apply ih _ h1
      by_contra hge
      rw [not_lt] at hge
      exact hc (hq ▸ Nat.pow_le_pow_left hge 2)

/-- The statement for all primes p < 300 (the only solutions are p = 2, 3, 5, 7, 17). -/
theorem main_lt300 : ∀ n p : ℕ, p < 300 → 1 ≤ n → p.Prime → a n + 1 = primorial p → (n + 1).Prime := by
  intro n p hpB hn hp h
  rw [hyp_iff hn] at h
  have hsq := sq_eq hp h
  have key : ∀ k : ℕ, k < 300 → 4 * primorial k + 1 < 2 ^ 512 ∧
      ((bs (4 * primorial k + 1) 256 0) ^ 2 = 4 * primorial k + 1 →
        bs (4 * primorial k + 1) 256 0 ∈ [1, 3, 5, 11, 29, 1429]) := by decide +kernel
  obtain ⟨hb, hk⟩ := key p hpB
  have hlt : n + 1 < 0 + 2 ^ 256 := by
    by_contra hc
    rw [not_lt] at hc
    have := Nat.pow_le_pow_left hc 2
    norm_num at this
    omega
  have hbs := bs_spec _ _ hsq 256 0 (Nat.zero_le _) hlt
  rw [hbs] at hk
  have hm := hk hsq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with h1 | h1 | h1 | h1 | h1 | h1
  · omega
  all_goals rw [h1]; norm_num

end OMA.A024206V2A
