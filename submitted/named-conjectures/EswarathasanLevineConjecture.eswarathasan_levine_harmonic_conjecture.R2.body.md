Reduces the Eswarathasan-Levine finiteness conjecture (J_p finite for every prime p) to Boyd's empty-level criterion, with the reusable part proved.
- Proved inside: the descent (n ∈ J_p and p ≤ n imply n / p ∈ J_p); J_2 = empty, J_3 ⊆ {2,7,22}, J_5 ⊆ {4,20,24} (so p < 7 is done); and if one p-adic level [p^k, p^(k+1)) of J_p is empty, then J_p ⊆ [1, p^k) is finite (strong induction plus descent).
- H1: for primes 7 ≤ p ≤ 547 with p ≠ 83, 127, 397, some level of J_p is empty. This is Boyd's computation (D. W. Boyd 1994, Experiment. Math. 3, 287-302), which proved finiteness exactly this way; it is not formalized.
- H2: the same for p = 83, 127, 397 and every prime p > 547 (open).
- Numeric example: below 1500, J_7 = {6, 42, 48, 295, 299, 337, 341} (our own check). The R1 docstring reports 13 elements in total, the largest 102728 (level 5), which would make level 6 empty.
- Gate: oma_check_reduction.sh ID.R2 gives PASS with standard axioms. R2 is the smallest unused number, since only R1 exists upstream.
