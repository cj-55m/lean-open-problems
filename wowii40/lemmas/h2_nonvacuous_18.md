# Lemma N — the residual hypothesis H2 is NOT vacuous (explicit 18-vertex H2-graph)

Author: R1 agent "nonbipartite-H2". Status: **PROVED by exact computation** (two independent implementations:
C++ bitmask DP `code/h2_big.cpp`, and pure-python DFS/enumeration `code/verify18.py`).

## Statement

There is a graph G on 18 vertices satisfying every hypothesis of `H2` in
`oma/reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R1.lean`:

* 3 <= |V|, G connected, G - v connected for every v (2-connected),
* G is not bipartite,
* scattering: for all S, c(G - S) < p(G) + |S|   (max_S c(G-S) - |S| = 1 < 2 = p(G)),
* every maximum induced bipartite B has p(G[B]) < p(G)   (the unique such B is V - w, with p = 1 < 2).

So H2 cannot be discharged by showing its hypotheses contradictory. (The conjecture itself holds on G with
large slack: f = 14, b = 17, p = 2, 2f - (p + b + 1) = 8.)

## The graph  (graph6: `Q?ABAaoq??????@?_AO_WAB??@w`, generator `code/h2_example18.py`)

* D = the 10-vertex bipartite "gap" graph `I?ABAaoq?` on vertices 0..9 with edges
  0-5, 1-6, 2-6, 1-7, 3-7, 0-8, 2-8, 3-8, 0-9, 1-9, 4-9   (p(D) = 2 but scattering number 1);
* three extra vertices x_a = 10, x_c = 11, x_b = 12;
* four hubs s1 = 13, s2 = 14, s3 = 15, s4 = 16;
* apex w = 17.
* Further edges: 10-15, 10-16, 11-15, 11-16, 12-13, 12-14, 15-3, 13-5, 14-9, 16-4, 17-13, 17-14, 17-15, 17-16.

## Why it works (human-checkable argument)

Let S = {s1,s2,s3,s4}. G - S has components D, {x_a}, {x_b}, {x_c}, {w}.
* Splitting bound (see `deletion_reduction.md`): p(G) >= p(G-S) - |S| = (2+1+1+1+1) - 4 = 2.
* H = G - w is bipartite (classes {0,1,2,3,4,10,11,13,14} and {5,6,7,8,9,12,15,16}) and has the Hamiltonian path
  2,6,1,7,3,8,0,5,13,12,14,9,4,16,10,15,11, so p(H) = 1 and p(G) = 2.
* w is adjacent to two hubs in each colour class of H and H - v keeps the hubs in one component for every v,
  so G - v is non-bipartite for every v != w: b(G) = 17 and H is the unique maximum induced bipartite subgraph.
* The scattering number is 1 (exhaustive over all 2^18 sets S): the component D of G - S "costs" two paths but
  counts only once in c(G - S). This is exactly how p exceeds the scattering bound.

## Remarks

* Without the scattering hypothesis there are much smaller examples: 33 graphs of the form (bipartite H) + apex
  already at n = 11 (`code/h2_apex.cpp`), but all examples found with n <= 14 of that form are scattering-tight.
* Exhaustive search: NO graph with n <= 10 satisfies the H2 hypotheses (all 11,989,763 connected graphs, n <= 10,
  `code/h2_irr.cpp`); 2-connected graphs with p >= 2 > scattering number first appear at n = 10 (370 graphs, none
  bipartite, none in H2). So the smallest H2-graph has between 11 and 18 vertices.
* In this G the only valid single-vertex reductions (see `deletion_reduction.md`) are the four hubs (type B2:
  p(G - s) = 3 = p(G) + 1), output of `code/vals`.

## Companion: H1 is not vacuous either (explicit 18-vertex H1-graph) — PROVED by exact computation

Drop the apex w and add a fourth degree-2 vertex: D on 0..9 as above, x_a = 10, x_c = 11, x_b = 12, x_d = 13,
hubs s1..s4 = 14..17, extra edges 10-16, 10-17, 11-16, 11-17, 12-14, 12-15, 13-14, 13-15, 16-3, 14-5, 15-9, 17-4
(graph6 `Q?ABAaoq?????????_W?eCB?GK?`, generator `code/h1_example18.py`).
It is bipartite, 2-connected, p = 2 (no Hamiltonian path: splitting bound with S = hubs gives
p >= (2+1+1+1+1) - 4 = 2; a Hamiltonian path of G - x_d plus {x_d} is a cover), scattering number 1 < p.
So it satisfies every hypothesis of H1. Values: f = 15, b = 18, p = 2, slack 2f - (p+b+1) = 9.
Verified by `code/h2_big`/`code/vals` (C++ DP) and independently in pure python (DFS Hamiltonian-path search,
2^18 scattering enumeration).

Both examples are "splitting-tight" (p(G) = p(G-S) - |S| for S = hubs), so by the hub corollary of
`deletion_reduction.md` every hub is a valid single-vertex reduction: they lie in H1/H2 but NOT in the smaller
residual class left after Lemma D. No graph in that smaller class is known (see BOARD).
