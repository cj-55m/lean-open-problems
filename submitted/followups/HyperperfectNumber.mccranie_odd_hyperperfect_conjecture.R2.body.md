Reduction R2 of McCranie's conjecture on odd hyperperfect numbers. The conjecture says every k-hyperperfect n with k odd and k > 1 has the form p²q, where p = (3k+1)/2 and q = 3k+4 are prime. R2 refines the merged R1: it keeps all of R1's proofs and narrows both of R1's hypotheses with new abundancy bounds that are proved in the file.

- **Proved in the file (inherited from R1):**
  - No prime power is hyperperfect.
  - The complete two-prime case, via the shape lemma (one odd exponent ≡ 1 mod 4), exp_le_three and p2q_classify, giving 2p = 3k+1 and q = 3k+4.
  - For every such n: all prime factors exceed k, σ(n) ≡ 2 (mod 4), and n has Euler form.
- **Proved in the file (new):**
  - sigma_prod_lt: σ(n)·∏(p−1) < n·∏p.
  - abund: (k+1)·∏(p−1) < k·∏p for k-hyperperfect n.
  - weier: an integer Weierstrass-type product bound.
  - small_factor: n has a prime factor p < ω(n)·(k+1), where ω(n) is the number of distinct prime factors.
  - Lib.second_prime_ineq: (k+1)(p−1)(m−1)^(ω−1) < k·p·m^(ω−1) when m is at most every other prime factor.
  - Lib.two_least_three: if ω(n) = 3, the least prime factor p and the second least q satisfy p < 3k and (p−k−1)(q−1) < 3kp. Since p > k and p, k are both odd, p−k−1 ≥ 1. So for each k only finitely many pairs (p, q) remain.
- **H1:** no odd-k (k > 1) hyperperfect n has exactly 3 distinct prime factors. The premises are R1's side conditions (all primes > k, σ ≡ 2 mod 4, Euler form) plus the two-least-primes bound above. This is open: no known odd hyperperfect number has 3 prime factors, and McCranie's search (J. Integer Sequences 3, 2000, Article 00.1.3) found none below 10^11.
- **H2:** no such n has ω(n) ≥ 4. The premises are the same side conditions plus some prime factor < ω(n)·(k+1). This is open.
- **Strictness:** each hypothesis is R1's corresponding hypothesis with an extra premise. main discharges each extra premise from proved lemmas, so R2 is strictly narrower than R1.
- **Literature:** D. Minoli and R. Bear, Hyperperfect numbers, Pi Mu Epsilon J. 6 (1975); J. S. McCranie, A study of hyperperfect numbers, J. Integer Seq. 3 (2000). The abundancy argument is the standard one: σ(n)/n < ∏ p/(p−1).
- **Gate:** oma_check_reduction.sh …R2 PASS (lint ok, 0 sorry, axioms propext/Classical.choice/Quot.sound).
