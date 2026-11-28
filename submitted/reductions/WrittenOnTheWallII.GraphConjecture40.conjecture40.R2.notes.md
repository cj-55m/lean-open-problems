# R2 reduction (Lean, sorry-free): H1' -> H2' -> Conjecture 40 with deletion-criticality hypotheses

Author: R2 agent "lean-R2" (2026-11-27). Status: **PROVED and machine-checked in Lean 4** (file below compiles with
0 errors, 0 sorry; axioms = propext, Classical.choice, Quot.sound; passes the site lint for
`reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R2.lean`).

Lean file: `attempts/wowii40/lean/WrittenOnTheWallII.GraphConjecture40.conjecture40.R2.lean`
(assembled by `lean/build.sh` from `lean/head.lean` + lines 43-2259 of the merged R1 file, verbatim + `lean/tail.lean`;
the R1 lemmas are `private` in R1 and a problem-level reduction may import only the problem module, so they are
reproduced, not imported).

Notation: p = path cover number, b = max induced bipartite order, f = max induced forest order,
Conj(H): p(H) + b(H) + 1 <= 2 f(H). "R1.H1 / R1.H2" = the residual classes of the merged R1 reduction.

## Statement (exactly what the Lean theorem `main : H1 -> H2 -> conjecture40` says)

H1 (R2) = R1.H1 (|V| >= 4, connected, G - v connected for all v, bipartite, c(G - S) < p + |S| for all S)
restricted to graphs that ALSO satisfy, for every vertex v and every edge ab:
  (A)  f(G - v) = f(G);
  (C)  p(G - v) + b(G - v) + 1 <= 2 f(G);
  (B1) p(G - v) <= p(G);
  (E)  f(G - ab) > f(G)            (G - ab = same vertex set, edge ab deleted; no connectivity side condition).
  (D1) for every vertex set R with 2 <= |R| < |V| and G[R] connected:
         p(G[R]) + |R| + 2 f(G) < p(G) + |V| + 2 f(G[R])     (i.e. slack(G[R]) > slack(G), slack = 2f - p - b - 1).
Conclusion: p + |V| + 1 <= 2f.

H2 (R2) = R1.H2 (|V| >= 3, connected, G - v connected for all v, non-bipartite, scattering condition, and
p(G[B]) < p(G) for every maximum induced bipartite B) restricted to graphs that ALSO satisfy (A), (C), (E) and
  (B)  p(G - v) + b(G - v) < p(G) + b(G)   for every v.
  (D)  for every vertex set R with 2 <= |R| < |V| and G[R] connected:
         p(G[R]) + b(G[R]) + 2 f(G) < p(G) + b(G) + 2 f(G[R])      (strict slack minimality).
Conclusion: p + b + 1 <= 2f.

Theorem R2. H1 and H2 together imply Conjecture 40 for every connected graph on >= 2 vertices.

In Lean, G - v is `G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)` and G - ab is `G.deleteEdges {s(a, b)}`.

## Proof

Strong induction on (|V|, |E|) lexicographically (Lean: outer `Nat.strong_induction_on` on `Fintype.card V`, inner on
`G.edgeSet.ncard`). The case tree of R1 (|V| = 2; scattering bound; leaf; cut vertex; non-bipartite with a maximum
bipartite B with p(G[B]) >= p(G)) is kept unchanged. In the remaining 2-connected case, |V| >= 3 and every G - v
is connected on |V| - 1 >= 2 vertices, so Conj(G - v) holds by induction for EVERY v (Lean: `hdel`). Then:

M1. f(G[S]) <= f(G) for every S (an induced forest of G[S] is an induced forest of G).      [`r2_forest_induce_le`]
M2. b(G) <= b(G - v) + 1 (delete v from a maximum induced bipartite set).        [`r2_bip_le_induce_compl_add_one`]
M3. p(G) <= p(G - v) + 1 (add the one-vertex path {v}; partition lemma of R1).  [`r2_pathCover_le_induce_compl_add_one`]
M4. If K <= G on the same vertex set then p(G) <= p(K) and b(G) <= b(K) (a path cover of K is a path cover of G;
    a 2-colouring proper for G[X] is proper for K[X]).                                     [inside `r2_edge_reduction`]
M5. If |V| >= 3 and every G - v is connected then G - ab is connected for every pair a != b: every two vertices
    different from a are joined in G - a, which is a subgraph of G - ab; likewise for b; pick c not in {a, b}, then
    every x != a reaches c avoiding a, and a reaches c avoiding b.                        [`r2_deleteEdges_connected`]

Vertex step [`r2_vertex_reduction`]: assume Conj(G - v).
 * If f(G - v) < f(G): p + b + 1 <= p(G-v) + b(G-v) + 3 <= 2 f(G-v) + 2 <= 2 f(G)  (M2, M3).   So (A) may be assumed.
 * If p(G-v) + b(G-v) >= p + b: p + b + 1 <= p(G-v) + b(G-v) + 1 <= 2 f(G-v) <= 2 f(G)  (M1).  So (B) may be assumed.
 * (C) is Conj(G - v) combined with (A).
 * In the bipartite class (B1) follows from (B) and M2: p(G-v) < p + b - b(G-v) <= p + 1.
Edge step [`r2_edge_reduction`]: if ab is an edge with f(G - ab) <= f(G), then G - ab is connected (M5), has the same
vertices and one edge fewer, so Conj(G - ab) holds by the inner induction, and by M4
p + b + 1 <= p(G-ab) + b(G-ab) + 1 <= 2 f(G-ab) <= 2 f(G). So (E) may be assumed.
Slack step (D): if some R with 2 <= |R| < |V|, G[R] connected, has p(G[R]) + b(G[R]) + 2f(G) >= p + b + 2f(G[R]),
then Conj(G[R]) (induction, |R| < |V|) gives p + b + 2f(G[R]) <= 2f(G[R]) - 1 + 2f(G), i.e. Conj(G). (This is Lemma D
of lemmas/deletion_reduction.md for connected R; pure arithmetic, no monotonicity needed. The negation of (D) is the
property called DRC on the board.) In the bipartite class b(G[R]) = |R| and b(G) = |V|, which gives the form (D1).
After these steps G satisfies all hypotheses of H1 (bipartite) or H2 (non-bipartite).  QED

## Remarks (PROVED, elementary; not needed by the Lean file)

R-a. (E) implies (A) at every non-isolated vertex: if f(G - ab) = f + 1, take U with |U| = f + 1 and (G - ab)[U]
     acyclic; U contains a and b (else G[U] is a forest of size f + 1), and U - a is an induced forest of G of
     size f avoiding a. So in H1/H2 the hypothesis (A) is redundant given (E); it is kept because it is free.
R-b. (C) with M2, M3 gives p + b <= 2f + 1: a graph in the R2 classes can miss the conjectured bound by at most 1
     in the parity sense (item (i) of lemmas/minimal_counterexample_structure.md).

## Tests (code/r2lean/)

* `r2check.cpp` — ALL connected graphs with 3 <= n <= 9 (geng -c; n = 9: 261,080 graphs), exhaustive over all
  vertices v and all edges e: M1-M4 (as f(G-v) in {f, f-1}, b(G-v) >= b-1, p(G) <= p(G-v)+1, p(G-e) >= p,
  b(G-e) >= b, f <= f(G-e) <= f+1): 0 violations. Vertex step and edge step (whenever their hypotheses hold the
  conclusion Conj(G) holds): 0 violations (1,907,182 resp. 3,712,532 firing instances at n = 9). M5 (2-connected
  => no bridge): 0 violations.
* Non-vacuity check of the filter: on every known member of the R1 classes the new hypotheses FAIL:
  - the 40 graphs of the R1.H1 class on 14 vertices (complete list per the R1 exhaustive run, code/h1dom_n14.g6)
    plus the 4 extra labelled ones (h1dom_n14_union44.g6): (A) holds for 21, (B),(C) for all 44, (E) for NONE;
  - all 4,224 grown R1.H1 graphs on 16 vertices (h1dom_n16_grown.g6): (A) 674, (B) 3,696, (C) 4,224, (E) NONE;
  - the 18-vertex R1.H2 example (h2_example18.py): (A),(C),(E) hold, (B) fails.
  Since R1.H1 is empty for n <= 13 and equals those 40 graphs at n = 14, **R2.H1 has no member with n <= 14**;
  R1.H2 (hence R2.H2) has no member with n <= 10 (R1 exhaustive data).

## The R2 classes are NOT empty: members of R2.H1 on 18 vertices (TESTED, two independent programs)

* code/r2lean/descent2.cpp (random deletion of non-f-critical edges keeping 2-connectivity, from the 7,508 grown
  R1.H1 graphs on 18 vertices) reaches f-edge-critical 2-connected bipartite graphs with p = 2 > sc = 1, f = 14,
  m in {25, 26, 27}; 294 distinct labelled ones also satisfy (B1) and hence ALL hypotheses of R2.H1
  (code/r2lean/r2h1_members_n18_labelled.g6). Three of them were re-verified from scratch by r2check.cpp (full
  recomputation of p, b, f for G, every G - v and every G - e) and by ecrit.cpp, e.g.
      Q???E@?K@OSoh_Q???Go@?GQ??G   (n = 18, m = 25, p = 2, b = 18, f = 14, sc = 1, slack 2f - (n+p+1) = 7).
  So H1 of R2 is a genuine (non-vacuous) residual statement from n = 18 on; it is vacuous for n <= 14 (exhaustive)
  and no member was found at n = 16 (in-class DFS from 1,000 of the 4,224 grown graphs, 18,316 nodes, and 21,120
  random descents from all 4,224: none ends f-edge-critical). All members found have slack 7.
* REFUTED strengthening ("BX"): "every 2-connected f-edge-critical graph has p = sc (path cover number equals the
  scattering number)". TRUE for all 2-connected bipartite graphs with n <= 14 (exhaustive: 26,796 f-edge-critical
  ones among 13,442,572 at n = 14; ecrit_bip_*.txt) and all 2-connected graphs with n <= 9, but FALSE in general:
  I?AEDEyv_ (n = 10, non-bipartite, m = 17, p = 2, sc = 1) and the bipartite 18-vertex graphs above.
* Every member found contains a Lemma-S configuration (lemmas/series_reduction_lemma_S.md), so it is removed by the
  series reduction, which is proved on paper but not yet in Lean.

## Addendum: hypothesis (D) (added to the Lean file after the first compile; final file hash below)

* With (D) included the Lean residual classes have NO known member: all 294 R2.H1 graphs on 18 vertices found above
  FAIL (D) already for some S = V \ R with |S| <= 2 (code/r2lean/dchk.cpp, dchk_members_n18.out: slack(G) = 7 and a
  connected G - S with slack 6 (212 graphs) or 7 (82 graphs)). So the n = 18 non-vacuity statement above concerns the
  class WITHOUT (D), i.e. hypotheses (A), (B), (C), (E) only.
* Other files tested against (E) only (code/r2lean/eonly.cpp): cx2_h1dom_n20_grown (4,916 graphs, n = 20),
  cx2_h1dom_sa_n15_22 (27), cx2_h1_lowslack (3), cx2_seeds_bip (650), cx2_seeds_bip2 (877), cx2_twogadget (14, n <= 24):
  NO graph is f-edge-critical. dom_n11 (all 13,752 two-connected graphs with p > sc on 11 vertices): 6 are
  f-edge-critical, none of them is in R1.H1/R1.H2 and all fail (B). psc10 (370 graphs, n = 10): 1 f-edge-critical,
  fails (B). The slack-2 graph G_4 = J??EDER~Fw? of lemmas/cx2_domain_slack2_family.md is not f-edge-critical.
* Final Lean file: sha256 c63368339c9c2d4ffc4a2337886aa3fcc59372cd9056d2ae12f6cd58b0caf7b0, 2,630 lines, 131,724 bytes.
  `oma_lean_check.sh`: `SUMMARY: file=WrittenOnTheWallII.GraphConjecture40.conjecture40.R2.lean secs=76 exit=0 errors=0
  sorry_decls=0`; site lint (tools/lint.py as reductions/...R2.lean): ok, no errors, hypothesis lengths 1245 / 1690
  (limit 2000); `#print axioms main`: propext, Classical.choice, Quot.sound.
