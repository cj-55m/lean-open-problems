# Refuted strengthenings (PROVED counterexamples — do not use these)

## R1. "One-sided forests meet the bound" is FALSE (first failure n = 10)
Claim (scout, TARGET.md, sampled only): for connected bipartite G with classes X, Y there is an induced forest
containing all of X or all of Y with at least ⌈(n + p + 1)/2⌉ vertices.
Counterexample: g6 `I??FF?^Fo`, n = 10. Vertices 0,1,2 ~ {6,7};  3,4,5 ~ {8,9};  {6,7} ~ {8,9} completely.
Classes X = {0,1,2,8,9}, Y = {3,4,5,6,7}.
* p = 2: deleting {6,7,8,9} leaves 6 isolated vertices, so p >= 6 − 4 = 2; paths 0-6-1-7-2 and 3-8-4-9-5.
* Bound: ⌈(10 + 2 + 1)/2⌉ = 7. (Unrestricted f = 8: {0,1,2,3,4,5,6,8} is a double star with centres 6 ∈ Y and 8 ∈ X; machine: f=8, b=10, p=2.)
* Any two vertices of Y have two common neighbours in X (6,7 share 0,1,2; two of 3,4,5 share 8,9; one of 3,4,5
  and one of 6,7 share 8,9), so X ∪ Y' is acyclic only for |Y'| <= 1: at most 6 vertices. The map
  0,1,2 <-> 3,4,5, 6,7 <-> 8,9 is an automorphism swapping X and Y, so the same holds for Y ∪ X'.
Hence the best one-sided forest has 6 < 7 vertices. Machine check: code/lf_gm2 with arg 1 (n = 10: 1 failure,
this graph; n = 11: 2 failures). The conjecture itself is fine on this graph (slack 3); the optimal forests are genuinely two-sided.
(The PER-PATH one-sided statement without the +1 total still survives, see BOARD.)

## R2. "Canonical alternating sets" are FALSE (first failure n = 10)
Claim: for an irreducible path cover of a bipartite graph, choosing on every odd path its majority colour
class and on every even path p_1..p_2j a set {p_1,p_3,..,p_{2i−1}} ∪ {p_{2i},..,p_{2j}} always can be done so
that the union is an induced forest. TRUE for all bipartite graphs with n <= 7 (code/lf_canon), FALSE at n = 10.
Counterexample: g6 `IgEgLC@?G`: P = 0-1-2, Q = 3-4-5-6-7-8-9, plus the four edges {0,2} × {5,7}.
* {P, Q} is a minimum path cover: in any Hamiltonian path, 4 (neighbours 3,5) forces 3-4-5 unless 4 or 3 is an
  end, 6 (neighbours 5,7) forces 5-6-7 unless 6 is an end, 8-9 hangs off 7, and 1 (neighbours 0,2) forces 0-1-2;
  a short case check (or the machine) shows no Hamiltonian path exists. So p = 2.
* Both paths are odd, the majority classes are {0,2} and {3,5,7,9}, and 0-5-2-7-0 is a 4-cycle inside their union.
Machine check: `code/lf_canon 1 < ex` reports exactly this cover as the failure. A good forest still exists
(e.g. {0,1,2,3,4,6,9}: path 0-1-2, edge 3-4, isolated 6 and 9; it has 3 of P's 3 and 4 of Q's 7), so the per-path conjecture GMF
survives; only the rigid "alternate along the path" recipe dies. Any proof must be allowed to move the kept
set off the majority class.

## R3. Sharp deletion inequality has no universal "+1 bonus"
2f(G) >= p(G−S) + b(G) − min_B|S∩B| + cnt(G−S) + 1 for nonempty S is FALSE (K_3, S = one vertex: 4 < 5).
(The version with |S| instead of min_B|S∩B| has no violation for connected n <= 9 — CONJECTURED only.)
