**Erdos322.erdos_322.R1: the case k = 3 is proved inside (Mahler 1936, every exponent below 1/12); the problem reduces to k = 4 and k >= 5.**

Proved inside, with no sorry:
- `mahler_three_sharp (c : ℝ) (hc : c < 1/12)`: there are infinitely many n with n^c < representationCount 3 n. This is Mahler's theorem [Ma36] at the full exponent his identity gives. Reference: K. Mahler, Note on Hypothesis K of Hardy and Littlewood, J. London Math. Soc. 11 (1936) 136-138. The FC file cites it. This is classical mathematics, not a new result.
- `erdos_322_three`: the k = 3 case of `erdos_322` exactly as stated, taking c = 1/13.

Proof:
- `count_ge`: Mahler's polynomial identity is (9t^4)^3 + (3ty^3 - 9t^4)^3 + (y^4 - 9t^3y)^3 = y^12. Suppose 27m^3 <= y^3 and 1 <= t <= m. Then all three bases are positive and at most y^12. Different t give different first coordinates 9t^4. So m <= representationCount 3 (y^12).
- `eventually_rpow_lt`: if d < 1, then (3m)^d < m for all large m. The proof uses `tendsto_rpow_neg_atTop`.
- Take n = (3m)^12 with d = 12c. Then n^c = (3m)^(12c) < m <= count. The map m -> (3(m+M))^12 is injective, so the set of such n is infinite.

Hypotheses:
- H1 is the k = 4 case: there is some c > 0 with representationCount 4 n > n^c for infinitely many n. This is open, and it is the next open core of the problem.
- H2 covers all k >= 5, with the same statement for each k. This is open: Erdős [Er36] only gives a lower bound that holds infinitely often and is smaller than any power of n.
- `main : H1 -> H2 -> erdos_322` splits into k = 3, k = 4 and k >= 5. H1 is a strictly narrower statement than the target, and neither H1 nor H2 is vacuous.

Evidence and checks:
- The identity was checked numerically for all 1 <= t, y < 50.
- For m = 4..8, the m representations of (3m)^12 were checked to be distinct, with positive bases.
- `oma_check_reduction.sh Erdos322.erdos_322.R1` gives VERDICT: PASS: the lint is ok, the file compiles, and `main` uses only the axioms propext, Classical.choice and Quot.sound.

Provenance:
- This file replaces the earlier R1 output, which used a fixed c = 1/24 and has the same H1 and H2. That version is kept at attempts/focus/Erdos322.erdos_322/superseded/R1_c1over24.lean.
- The exponent exactly 1/12 is not attempted. A single family gives about 0.48y values of t, so the exact exponent would need permuted tuples and bookkeeping for collisions between them.
-
