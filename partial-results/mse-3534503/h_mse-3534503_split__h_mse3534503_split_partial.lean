import OMAStatements.S_mse_3534503
import Mathlib

namespace OMA.Split3534503

open scoped ArithmeticFunction.sigma

/-- Key lemma: a prime dividing `σ(n^2)` but not `n` witnesses non-divisibility. -/
theorem of_prime_witness (n q : ℕ) (hq : q.Prime) (h1 : q ∣ σ 1 (n ^ 2)) (h2 : ¬ q ∣ n) (m : ℕ) :
    ¬ σ 1 (n ^ 2) ∣ (n ^ 2) ^ m := by
  intro h
  have h3 : q ∣ (n ^ 2) ^ m := h1.trans h
  exact h2 (hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow h3))

/-- Conversely, if `σ(n^2)` divides no power of `n^2`, there is such a prime witness. -/
theorem prime_witness_of (n : ℕ) (hn : n ≠ 0) (h : ∀ m : ℕ, ¬ σ 1 (n ^ 2) ∣ (n ^ 2) ^ m) :
    ∃ q : ℕ, q.Prime ∧ q ∣ σ 1 (n ^ 2) ∧ ¬ q ∣ n := by
  by_contra hc
  push_neg at hc
  have hs : σ 1 (n ^ 2) ≠ 0 := (ArithmeticFunction.sigma_pos 1 (n ^ 2) (pow_ne_zero 2 hn)).ne'
  have key : σ 1 (n ^ 2) ∣ n ^ (σ 1 (n ^ 2)).primeFactors.sup (σ 1 (n ^ 2)).factorization := by
    rw [← Nat.factorization_le_iff_dvd hs (pow_ne_zero _ hn)]
    intro q
    by_cases hq : q ∈ (σ 1 (n ^ 2)).primeFactors
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hqn : q ∣ n := hc q hqp (Nat.dvd_of_mem_primeFactors hq)
      have h1 : 1 ≤ n.factorization q := (hqp.dvd_iff_one_le_factorization hn).1 hqn
      have h2 : (σ 1 (n ^ 2)).factorization q ≤
          (σ 1 (n ^ 2)).primeFactors.sup (σ 1 (n ^ 2)).factorization :=
        Finset.le_sup (f := (σ 1 (n ^ 2)).factorization) hq
      rw [Nat.factorization_pow]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      calc (σ 1 (n ^ 2)).factorization q
          ≤ (σ 1 (n ^ 2)).primeFactors.sup (σ 1 (n ^ 2)).factorization := h2
        _ = (σ 1 (n ^ 2)).primeFactors.sup (σ 1 (n ^ 2)).factorization * 1 := (mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    · have : (σ 1 (n ^ 2)).factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hq
      rw [this]; exact Nat.zero_le _
  refine h ((σ 1 (n ^ 2)).primeFactors.sup (σ 1 (n ^ 2)).factorization) (key.trans ?_)
  rw [← pow_mul]
  exact pow_dvd_pow n (Nat.le_mul_of_pos_left _ (by norm_num))

/-- Coprime case: if `σ(n^2)` is coprime to `n` (and `n > 1`), the conjecture holds for `n`. -/
theorem of_coprime (n : ℕ) (hn : 1 < n) (hc : Nat.Coprime (σ 1 (n ^ 2)) n) (m : ℕ) :
    ¬ σ 1 (n ^ 2) ∣ (n ^ 2) ^ m := by
  have hne : σ 1 (n ^ 2) ≠ 1 := by
    rw [Ne, ArithmeticFunction.sigma_eq_one_iff]
    intro h
    have : n = 1 := by simpa using h
    omega
  obtain ⟨q, hq, hqs⟩ := Nat.exists_prime_and_dvd hne
  refine of_prime_witness n q hq hqs ?_ m
  intro hqn
  exact hq.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc hqs hqn)

/-- `σ(p^i) ≡ 1 (mod p)`, so `σ(p^i)` is coprime to `p`. -/
theorem sigma_prime_pow_coprime (p i : ℕ) (hp : p.Prime) : Nat.Coprime (σ 1 (p ^ i)) p := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ', pow_zero]
  have hd : p ∣ ∑ k ∈ Finset.range i, p ^ (k + 1) :=
    Finset.dvd_sum (fun k _ => Dvd.intro_left (p ^ k) (pow_succ p k).symm)
  obtain ⟨c, hc⟩ := hd
  rw [hc, Nat.coprime_comm, add_comm]
  exact (Nat.coprime_add_mul_left_right p 1 c).2 (Nat.coprime_one_right p)

/-- Prime power case of the conjecture: `2k+1 = p^a` (any prime `p`, `a ≥ 1`). -/
theorem prime_pow_case (k p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (hk : 2 * k + 1 = p ^ a) (m : ℕ) :
    ¬ σ 1 ((2 * k + 1) ^ 2) ∣ ((2 * k + 1) ^ 2) ^ m := by
  rw [hk]
  have h1 : 1 < p ^ a := Nat.one_lt_pow (by omega) hp.one_lt
  refine of_coprime (p ^ a) h1 ?_ m
  rw [← pow_mul]
  exact Nat.Coprime.pow_right a (sigma_prime_pow_coprime p (a * 2) hp)

/-- The conjecture is equivalent to the prime-witness form. -/
theorem main_iff_witness :
    (∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, ¬ σ 1 ((2 * k + 1) ^ 2) ∣ ((2 * k + 1) ^ 2) ^ m) ↔
    (∀ k : ℕ, 1 ≤ k → ∃ q : ℕ, q.Prime ∧ q ∣ σ 1 ((2 * k + 1) ^ 2) ∧ ¬ q ∣ 2 * k + 1) := by
  constructor
  · intro h k hk
    exact prime_witness_of (2 * k + 1) (by omega) (h k hk)
  · intro h k hk m
    obtain ⟨q, hq, h1, h2⟩ := h k hk
    exact of_prime_witness (2 * k + 1) q hq h1 h2 m

end OMA.Split3534503
