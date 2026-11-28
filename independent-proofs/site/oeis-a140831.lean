import OMAStatements.S_oeis_a140831
import Mathlib

/-! OEIS A140831 (conjecture of Mike Jones): infinitely many `k` such that both `k` and `k + 1`
are terms, i.e. each has primes `p < q` dividing it whose prime-power components are inverted,
`q ^ v_q < p ^ v_p`.

Proof: an explicit arithmetic progression obtained from the Chinese remainder theorem,
`k_t = 28524 + 44100 * t` with `44100 = 4 * 9 * 25 * 49`.
* `k_t` is `0 mod 4` and `3 mod 9`, so `v_2 ≥ 2` and `v_3 = 1`: `3 ^ 1 < 4 ≤ 2 ^ v_2`.
* `k_t + 1` is `0 mod 25` and `7 mod 49`, so `v_5 ≥ 2` and `v_7 = 1`: `7 ^ 1 < 25 ≤ 5 ^ v_5`.
The map `t ↦ k_t` is injective, so the set of such `k` is infinite. -/

namespace OMA.A140831

open OMA.S_oeis_a140831

def fam (t : ℕ) : ℕ := 28524 + 44100 * t

lemma pow_le_pow_factorization {p a n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h : p ^ a ∣ n) :
    p ^ a ≤ p ^ (n.factorization p) :=
  Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization hn).mp h)

lemma factorization_eq_one {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0) (h1 : q ∣ n) (h2 : ¬ q ^ 2 ∣ n) :
    n.factorization q = 1 := by
  have a : 0 < n.factorization q := hq.factorization_pos_of_dvd hn h1
  have b : ¬ 2 ≤ n.factorization q := fun h => h2 ((hq.pow_dvd_iff_le_factorization hn).mpr h)
  omega

lemma pow_factorization_eq_self {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0) (h1 : q ∣ n)
    (h2 : ¬ q ^ 2 ∣ n) : q ^ (n.factorization q) = q := by
  rw [factorization_eq_one hq hn h1 h2, pow_one]

lemma inversion_of_dvd {p q a n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hn : 0 < n)
    (hpa : p ^ a ∣ n) (hpn : p ∣ n) (hq1 : q ∣ n) (hq2 : ¬ q ^ 2 ∣ n) (hlt : q < p ^ a) :
    inversion n := by
  refine ⟨hn, p, q, hp, hq, hpq, hpn, hq1, ?_⟩
  rw [pow_factorization_eq_self hq hn.ne' hq1 hq2]
  exact lt_of_lt_of_le hlt (pow_le_pow_factorization hp hn.ne' hpa)

lemma fam_pos (t : ℕ) : 0 < fam t := by unfold fam; omega

lemma fam_dvd_left (t : ℕ) : 2 ^ 2 ∣ fam t ∧ 2 ∣ fam t ∧ 3 ∣ fam t ∧ ¬ 3 ^ 2 ∣ fam t := by
  unfold fam; norm_num; omega

lemma fam_dvd_right (t : ℕ) :
    5 ^ 2 ∣ fam t + 1 ∧ 5 ∣ fam t + 1 ∧ 7 ∣ fam t + 1 ∧ ¬ 7 ^ 2 ∣ fam t + 1 := by
  unfold fam; norm_num; omega

lemma inversion_fam (t : ℕ) : inversion (fam t) := by
  obtain ⟨h1, h2, h3, h4⟩ := fam_dvd_left t
  exact inversion_of_dvd (a := 2) Nat.prime_two Nat.prime_three (by norm_num) (fam_pos t)
    h1 h2 h3 h4 (by norm_num)

lemma inversion_fam_succ (t : ℕ) : inversion (fam t + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := fam_dvd_right t
  exact inversion_of_dvd (a := 2) Nat.prime_five (by norm_num) (by norm_num) (Nat.succ_pos _)
    h1 h2 h3 h4 (by norm_num)

lemma fam_injective : Function.Injective fam := by
  intro a b h; unfold fam at h; omega

lemma fam_mem (t : ℕ) : fam t ∈ {k : ℕ | inversion k ∧ inversion (k + 1)} :=
  ⟨inversion_fam t, inversion_fam_succ t⟩

end OMA.A140831

theorem OMA.solution : type_of% @OMA.S_oeis_a140831.main :=
  Set.infinite_of_injective_forall_mem OMA.A140831.fam_injective OMA.A140831.fam_mem
