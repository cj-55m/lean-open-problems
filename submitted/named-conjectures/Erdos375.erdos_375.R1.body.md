Reduction of Erdős 375 (Grimm's conjecture) to the range `k < n < lcm(1, ..., k-1)`, split at `n = k^2`.

**Proved in Lean, with no compositeness assumption (`grimm_lcm`):** if `n ≥ 1` and `lcm(1, ..., k-1) ≤ n`, then `n+1, ..., n+k` have distinct prime divisors. The proof uses Hall's theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`). Suppose a family of members has fewer primes than members. Assign each prime to the member where its exponent is largest. Some member `N` gets no prime. Each exact prime power `p^e ‖ N` then also divides another member, so it divides a difference in `[1, k-1]`. Hence `N ∣ lcm(1, ..., k-1)`, which contradicts `N > n ≥ lcm(1, ..., k-1)`. This is the classical elementary argument going back to Grimm (Amer. Math. Monthly 76 (1969)). The lcm threshold is sharper than the textbook bounds `(k-1)^π(k-1)` and `(k-1)^(k-1)`. Both of those are also derived in the file (`lcm_le_pow_pi`, `grimm_pi`). Blocks with `n ≤ k` contain a prime by Bertrand's postulate, so those cases hold vacuously.

**Corollary (`grimm_exp`):** Grimm's conjecture holds whenever `220^(k-1) ≤ n`. This uses Mathlib's Chebyshev bound `ψ(x) ≤ (log 4 + 4)x`, which gives `lcm(1..m) ≤ 220^m`. So Grimm's conjecture holds for blocks of length `k ≤ 1 + log n / log 220`.

- `H1`: Grimm's conjecture for very long blocks, `k < n < k^2`. This is the prime-gap regime: such a run of composites is a prime gap longer than `√n`.
- `H2`: Grimm's conjecture for medium blocks, `k^2 ≤ n < lcm(1, ..., k-1)` (written `(Icc 1 (k-1)).lcm id`). Here the block length lies roughly between `log n` and `√n`.

Both hypotheses are strictly narrower than the target, and both are still open. The proved range, `k ≲ log n`, is weaker than the result of Ramachandra–Shorey–Tijdeman (1975), `k ≤ c (log n / log log n)^3`, which is not formalized here.

Thresholds `lcm(1..k-1)`: k=10 → 2520, k=20 → 2.3e8, k=30 → 2.3e12 (compare `(k-1)^π(k-1)`: 6561, 1.7e10, 4.2e14).

Numeric check over all composite blocks with `n < 2·10^5`, by bipartite matching: 8 instances in the H1 range and 376723 in the H2 range. Every one of them satisfies Grimm's conjecture.

Gate: `oma_check_reduction.sh Erdos375.erdos_375.R1` gives PASS. `main` uses only the standard axioms propext, Classical.choice and Quot.sound.
