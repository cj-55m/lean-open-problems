# Refuted: "single-vertex reduction" (SVR) and the pure Gallai-type criticality route

Status: PROVED by explicit counterexample (machine-checked twice: `code/cx_svr.cpp` and an independent slow Python
recomputation with different algorithms, `code/verify_py.py` routines). Author: R1 "counterexample" agent.

## Background
For a vertex v with G − v connected: slack(G) − slack(G − v) = 2Δf − Δb − Δp >= 0 iff
 (a) f(G−v) = f(G) − 1, or (b) b(G−v) = b(G) and p(G−v) >= p(G), or (c) p(G−v) = p(G) + 1
(lemmas/deletion_reduction.md C2, lemmas/minimal_counterexample_structure.md (ii),(iii)).
SVR := "every 2-connected graph with p >= 2 has a vertex with (a), (b) or (c)". SVR would prove the conjecture outright
(induct on n; p = 1 is the Lean lemma 2f >= b + 2; leaves/cut vertices are the Lean reductions).

## Facts
* TESTED (exhaustive): SVR holds for EVERY connected graph with p >= 2 on n <= 10 vertices (not only 2-connected ones;
  non-cut v), for all 13,351+ two-connected graphs with p > scattering number found on 10 and 11 vertices, and for all
  2-connected bipartite graphs on <= 13 vertices.
* PROVED: if S ≠ ∅ attains the scattering bound c(G−S) − |S| = p(G), every v ∈ S has (c).
  (c((G−v) − (S∖v)) − |S∖v| = p + 1 <= p(G−v) <= p + 1.) So SVR can only fail inside the residual domain p > scat.
* REFUTED at n = 14: graph6 `M???EA_W?o?o`aED?` (bipartite, 2-connected, 18 edges):
      0:{7,8,12} 1:{7,9} 2:{8,9} 3:{10,13} 4:{10,13} 5:{11,12} 6:{11,12}
      7:{0,1} 8:{0,2} 9:{1,2,13} 10:{3,4,12} 11:{5,6,13} 12:{0,5,6,10} 13:{3,4,9,11}
  f = 11, b = 14, p = 2, scattering number 1, slack 5. For every v: f(G−v) = 11 = f(G) and p(G−v) ∈ {1,2} <= p(G)
  (p(G−v) = 1 exactly for v ∈ {3,4,5,6}); b(G−v) = 13. So no vertex satisfies (a), (b) or (c).
  17 of the 40 graphs in `code/h1dom_n14.g6` (the 2-connected bipartite graphs on 14 vertices with p > scat found so far)
  behave like this.
* Consequence: the necessary conditions for a minimal counterexample "f(G−v) = f(G) and p(G−v) <= p(G) for all v"
  are satisfiable by honest 2-connected bipartite graphs with p >= 2. A Gallai-type structure theorem for
  "no vertex is forest-essential" cannot by itself give a contradiction; the numerical condition 2f <= b + p (or deletion of
  larger sets) must be used.
* What survives (TESTED, CONJECTURED): set-deletion reducibility — every connected graph on n >= 3 vertices has a nonempty S
  with G − S connected on >= 2 vertices and slack(G − S) <= slack(G). Exhaustive for all connected graphs n <= 10 and all
  connected bipartite graphs n <= 12; holds for the 40 graphs above with |S| <= 2 (`code/cx_irred.cpp`). The largest minimum
  |S| seen: 4 for Q_3 (→ C_4), 6 for two bipartite graphs on 12 vertices (all with p = 1).
