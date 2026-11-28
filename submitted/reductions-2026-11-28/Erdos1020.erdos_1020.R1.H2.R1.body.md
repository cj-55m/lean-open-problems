Reduction of H2 of the accepted reduction Erdos1020.erdos_1020.R1. That H2 is the upper bound of the Erdős matching conjecture for r ≥ 3, k ≥ 2 and rk ≤ n: f(n,r,k) ≤ max(C(rk-1,r), C(n,r) - C(n-k+1,r)).

**Proved in Lean inside `main` (no sorry; axioms propext, Classical.choice, Quot.sound only):**
1. **k = 2, every r ≥ 1 with 2r ≤ n (Erdős–Ko–Rado 1961).** A family with no 2-matching is intersecting. Two distinct disjoint edges would form a 2-matching, and an edge disjoint from itself is empty, which is impossible since r ≥ 1. Mathlib's `Finset.erdos_ko_rado` then gives |H| ≤ C(n-1,r-1). Pascal's rule turns this into C(n,r) - C(n-1,r), the second term of the max (`ekr_case`, `pascal_gap`).
2. **n = rk, every r ≥ 1 and k ≥ 1 (Kleitman 1968, perfect-matching case).** `kleitman_bound` works over any finite ground set. Fix k pairwise disjoint r-blocks and double count over all permutations. Each permutation maps at most k-1 blocks into the family. For each pair of r-sets, the number of permutations sending one to the other is the same (`perm_const`, via `Equiv.extendSubtype`). So k|F| ≤ (k-1)C(n,r) whenever rk ≤ n (`kleitman_f`). At n = rk, the identity k·C(rk-1,r) = (k-1)·C(rk,r) gives f ≤ C(rk-1,r), the first term of the max (`perfect_case`).

**Open hypotheses (what remains):**
- H1: r = 3, k ≥ 3, 3k < n. Triple systems. Frankl proved this case for all n (Combin. Probab. Comput. 26 (2017), "On the maximum number of edges in a triple system not containing a disjoint family of a given size"). It is not formalized.
- H2: r ≥ 4, k ≥ 3, rk < n. Open in general. It is known for n ≥ (2k-1)r - k + 1 (Frankl, JCTA 2013) and in some other ranges.

**Significance:** these are known theorems, now machine-checked. They are not new mathematics. The open range of R1.H2 shrinks from {k ≥ 2, rk ≤ n} to {k ≥ 3, rk < n}. The r = 3 part is split off as a hypothesis that the literature already settles. The general Kleitman inequality k·f(n,r,k) ≤ (k-1)·C(n,r) is also proved for every n ≥ rk, as a reusable lemma.

**Numeric checks:**
- n = 6, r = 3, k = 2: C(5,2) = 10 = max(C(5,3), C(6,3) - C(5,3)) = max(10, 10).
- n = 7, r = 3, k = 2: the bound is 15 = 35 - 20, which a star attains.
- n = 9, r = 3, k = 3: C(8,3) = 56 = max(56, 84 - 35 = 49), which the clique on 8 vertices attains.

**Gate evidence:** `oma_check_reduction.sh Erdos1020.erdos_1020.R1.H2.R1` printed `VERDICT: PASS — lint ok, compiles, standard axioms`. `oma_lean_check` gave errors=0 and sorry_decls=0. This replaces an earlier k = 2-only version of the same file, saved in attempts/focus/Erdos1020.erdos_1020/old_out/.
