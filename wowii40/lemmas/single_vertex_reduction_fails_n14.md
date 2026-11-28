# Lemma S — single-vertex reductions are NOT enough: four 14-vertex graphs in the genuine residual class

Author: R1 agent "nonbipartite-H2". Status: **PROVED by exact computation** (C++ DP `code/vals`, `code/h2_mink15`
and, independently, pure python `code/verify_sv_refuted.py`).

## Statement

Each of the following four graphs (graph6; bipartition {0..6} | {7..13}) is bipartite, 2-connected, has
n = 14, f = 11, b = 14, p = 2, scattering number 1, and satisfies for EVERY vertex v

    f(G - v) = f(G)   and   p(G - v) <= p(G).

    M????ZI`B_GOO_\_?      M????omsCOGOX?O_?      M???BAYP`GV?A_A_?      M???CdGWCGT?`?T_?

(last one as an edge list: 0-7 0-10 0-11 0-12 1-8 1-9 1-13 2-9 2-11 3-7 3-13 4-8 4-11 5-10 5-12 5-13 6-7 6-13.)

Consequences (notation of `deletion_reduction.md`):
1. They satisfy all hypotheses of H1 (2-connected bipartite, n >= 4, scattering < p). They are the smallest H1-graphs
   I know (n = 14; exhaustive searches by others found none with n <= 12).
2. No single-vertex deletion is a valid reduction for them (val(v) = (p(G-v)-p) - 1 + 1 + 0 - 1 <= -1 for all v).
   So the statement "every connected graph with p >= 2 has a valid single-vertex reduction" — TRUE for every
   connected graph with n <= 10 (exhaustive) — is FALSE at n = 14.
3. Each of them still has a valid reduction deleting TWO vertices (`h2_mink15`: mink = 2), and the conjecture holds
   on them with slack 2f - (p+b+1) = 5.

## How they were found
`code/pstable_sa.cpp`: annealing for 2-connected graphs with p >= 2 and p(G-v) <= p(G) for all v ("p-stable
non-traceable"). This class is EMPTY among 2-connected graphs with n <= 10 (`code/pstable.cpp`, exhaustive), and by
the hub corollary every 2-connected minimal counterexample lies in it. A 7-minute run found 9 such graphs at n = 14
(`code/pstable_found.g6`): 8 bipartite (4 of them with no forest-essential vertex = the four above; the other 4 have
4 forest-essential vertices each, reduction (A)) and 1 non-bipartite (`MCz?Oo?OYp_Byco??`, b = 12, f = 11, slack 7,
10 forest-essential vertices, not an H2-graph).
