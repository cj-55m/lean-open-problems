# peel_critical_structure — structure of tau-edge-critical graphs (R2 "peel-critical")

Author: R2 peel-critical. Code: `code/peel_tool.cpp` (modes `c`, `k`, `s`), `code/peel_c3.py`, outputs in `code/peel_out/`.
Every item carries its own label.

## Notation
tau(G) = n - f(G) = minimum size of a feedback vertex set (FVS). An edge e is *critical* if tau(G-e) = tau(G) - 1
(equivalently f(G-e) = f(G) + 1). G is *tau-edge-critical* if it has at least one edge and every edge is critical.
(Theorem M of `endpoint_peeling.md`: a minimal counterexample to S is tau-edge-critical.)

## Lemma C1 (critical => 2-connected) — PROVED
Let G be a connected tau-edge-critical graph. Then G has no cut vertex (and n >= 3, so G is 2-connected).

Proof. K_2 is not critical (tau(K_2) = 0), so n >= 3. Suppose w is a cut vertex. Let K be one component of G-w,
G_1 = G[K + w], G_2 = G - K. Both are connected with >= 2 vertices, V(G_1) ∩ V(G_2) = {w}, E(G) is the disjoint
union of E(G_1) and E(G_2). A cycle meets w at most once, so every cycle of G (and of every spanning subgraph of
G) lies inside G_1 or inside G_2. Hence a set S is an FVS of G iff S ∩ V(G_i) is an FVS of G_i for i = 1, 2.
For i = 1, 2 put
  alpha_i = least size of an FVS of G_i avoiding w (V(G_i) - w is one),   sigma_i = tau(G_i - w).
An FVS of G_i avoiding w is an FVS of G_i - w, so sigma_i <= alpha_i. Splitting the FVS of G according to whether
they contain w:
  tau(G) = min( alpha_1 + alpha_2 , 1 + sigma_1 + sigma_2 ).                                   (1)
Take an edge e = wx of G_1 (G_1 is connected with >= 2 vertices). The same decomposition applies to G - e with
G_1 - e in place of G_1; let alpha_1' be the least size of an FVS of G_1 - e avoiding w. Since e is incident with
w, (G_1 - e) - w = G_1 - w, so tau((G_1-e)-w) = sigma_1 and alpha_1' >= sigma_1. Thus
  tau(G - e) = min( alpha_1' + alpha_2 , 1 + sigma_1 + sigma_2 ).                              (2)
e is critical: tau(G-e) = tau(G) - 1 <= sigma_1 + sigma_2 by (1), so the minimum in (2) is its first term and
sigma_1 + alpha_2 <= alpha_1' + alpha_2 <= sigma_1 + sigma_2, i.e. alpha_2 <= sigma_2, so alpha_2 = sigma_2.
By symmetry (an edge wy of G_2) alpha_1 = sigma_1. Now (1) gives tau(G) = sigma_1 + sigma_2, while (2) gives
tau(G-e) >= min(sigma_1 + sigma_2, 1 + sigma_1 + sigma_2) = tau(G). Contradiction with criticality of e. ∎

TESTED: `geng -c n | peel_tool k`, all connected graphs with 3 <= n <= 9 (261,080 at n = 9): the tau-edge-critical
ones number 1, 2, 3, 9, 27, 139, 1058 for n = 3..9 and all are 2-connected (0 `C1FAIL` lines); the counts agree
with the count of 2-connected critical graphs from `geng -C n | peel_tool c`.

## Lemma C2 (vertices and edges of a critical graph) — PROVED
Let G be tau-edge-critical, e = xy an edge. Then
 (i) there is an FVS T_e of G - e with |T_e| = tau - 1; it avoids x and y; G - T_e has exactly one cycle and this
     cycle passes through e (so e lies on the unique cycle of an induced subgraph with f+1 vertices and
     cyclomatic number 1);
 (ii) T_e + x and T_e + y are minimum FVS of G; hence every non-isolated vertex lies in some minimum FVS and is
     missed by some minimum FVS: tau(G - w) = tau(G) - 1 and f(G-w) = f(G) for every non-isolated w;
 (iii) G has no vertex of degree 1 (a pendant edge is never critical).
Proof. (i) T_e exists by criticality. If T_e contained x or y it would be an FVS of G of size tau - 1. G - T_e - e
is a forest and G - T_e is not, so adding e closes exactly one cycle. (ii) Both sets are FVS of G of size tau; the
first contains x and misses y. (iii) deleting a pendant edge does not destroy any cycle. ∎
TESTED: f(G-w) = f(G) for all w, all connected critical graphs n <= 9 (`peel_tool k`, 0 `C2FAIL`).

## Lemma C3 (subdivision / suppression) — PROVED
Let G be a graph, xy an edge, and G' obtained by replacing xy by a path x - z - y (z new). Then tau(G') = tau(G),
tau(G' - e') = tau(G - e') for every edge e' != xy of G, and tau(G' - xz) = tau(G' - zy) = tau(G - xy).
Consequently G' is tau-edge-critical iff G is. Equivalently: a vertex z of degree 2 with NON-adjacent neighbours
may be suppressed, and criticality and tau are preserved in both directions.
Proof. Cycles of G' are exactly the subdivisions of cycles of G. So an FVS of G is an FVS of G', and an FVS S' of
G' becomes an FVS of G of size <= |S'| after replacing z by x if z ∈ S'. This gives tau(G') = tau(G); the same
argument applied to G - e' (whose subdivision is G' - e') gives the second equality. In G' - xz the vertex z has
degree <= 1, so it lies on no cycle and tau(G' - xz) = tau(G' - xz - z) = tau(G - xy); same for zy. ∎
Remark: subdividing once destroys bipartiteness; subdividing an edge TWICE preserves it, so the class of bipartite
tau-edge-critical graphs is closed under replacing an edge by a path with 3 edges, and under the inverse operation
when the ends are non-adjacent.
TESTED (`peel_c3.py`): all 178 two-connected critical graphs with 5 <= n <= 8: 2,435 single-edge subdivisions stay
critical with f+1; 246 suppressions of degree-2 vertices with non-adjacent neighbours stay critical with f-1.
0 failures.

## Lemma C4 (degree-2 pair removal; addition (7) to Theorem M) — PROVED
Let G be any graph, va an edge, and suppose deg(a) = 2 or deg(v) = 2. Then no minimum FVS contains both v and a,
i.e. tau(G - v - a) >= tau(G) - 1, i.e. f(G - v - a) <= f(G) - 1.
Proof. Say deg(a) = 2 (the other case is symmetric). Every cycle through a uses both edges at a, hence passes
through v. If a minimum FVS T contained v and a, then T - a would still be an FVS. If tau(G-v-a) <= tau - 2, an FVS
of G-v-a of that size plus {v, a} would be a minimum FVS containing both. ∎
Corollary (7) for Theorem M. In a minimal counterexample (G, v) to S: deg(v) >= 3 and deg(a) >= 3 for every
neighbour a of v. (Immediate from Theorem M (4): f(G-v-a) = f(G) for every neighbour a.)
So in the residual case of (*) the pair-removal step X = {v, a} is available as soon as v or one of its neighbours
has degree 2 (and G - v - a has an edge and a has a neighbour other than v).
TESTED: in all "bad" pairs found (below) deg(v) >= 3 (deg histogram on bipartite n <= 13: 3: 1554, 4: 1859,
5: 614, 6: 27).

## Data: 2-connected tau-edge-critical graphs and the (*) witnesses — TESTED (exhaustive in the stated ranges)
`peel_tool c`. "bad pair" = (G, v) satisfying the checkable part of Theorem M: G 2-connected critical, no
Hamiltonian path from v, b(G-v) = b-1, f(G-v-a) = f(G) for every neighbour a. Witness kinds as in Corollary P'
((c) with the weak requirement "last vertex has a neighbour outside X").

| class | graphs scanned | critical | pairs (G,v) | unpeelable | bad pairs | shortest witness, bad pairs |
|---|---|---|---|---|---|---|
| all 2-connected, n = 9 (`geng -C`) | 194,066 | 1,058 | 9,522 | 0 | 10 | 3: 8, 4: 2 |
| all 2-connected, n = 10 | 9,743,542 | 13,703 | 137,030 | 0 | 66 | 3: 51, 4: 15 |
| bipartite, min deg >= 2, n = 10 (`genbg -c -d2`) | 1,455 | 49 | 490 | 0 | 11 | 4: 11 |
| bipartite n = 11 | 6,956 | 120 | 1,320 | 0 | 69 | 3: 5, 4: 62, 6: 2 |
| bipartite n = 12 (6+6 counted as bicoloured graphs) | 102,657 | 966 | 11,592 | 0 | 310 | 3: 12, 4: 285, 5: 5, 6: 8 |
| bipartite n = 13 | 830,392 | 3,611 | 46,943 | 0 | 3,662 | 3: 152, 4: 3,448, 5: 9, 6: 53 |

(The n = 11 and n = 13 bipartite totals equal `geng -cb -d2` counts 6,956 and 830,392, so the enumeration is
complete. For n <= 9 bipartite critical counts are 1, 0, 2, 1, 6, 9 for n = 4..9.)
So (*) holds for every vertex of every 2-connected tau-edge-critical graph with n <= 10 and every bipartite one
with n <= 13. Over all pairs the shortest witness length reaches 8 at n = 13 (2: 36,634; 3: 396; 4: 9,259; 5: 96;
6: 552; 7: 4; 8: 2), confirming that the witness length is unbounded-looking (dead end "bounded path length").

Classification attempt "is there always a witness that is a prefix (from v) of the cycle of an induced unicyclic
subgraph on f+1 vertices through v?" — **NO** (TESTED, refuted). Among pairs that are bad or have no Hamiltonian
path from v, (shortest witness, shortest on-cycle witness; 99 = none) at bipartite n = 13:
(2,2): 19,683; (3,3): 77; (3,4): 62; (3,99): 13; (4,4): 3,248; (4,6): 18; (4,99): 182; (5,99): 9; (6,6): 8;
(6,99): 45. First failures: 2 pairs at n = 10 (both bipartite 4+6). Example with no on-cycle witness and shortest
witness 6: `J?otA`_cF_?` (K_4 with every edge subdivided once plus an apex 10 joined to the four branch vertices;
tau = 3), v = 10, witness 10-0-4-1-7-3 with tau(G-X) = 0: the witness has to swallow the whole feedback number.
For all 2-connected critical graphs with n <= 9 and every pair that is bad or has no Hamiltonian path from v, the on-cycle witness has the same length as the shortest one.

(*) on the H1/H2 domain lists (`peel_tool s`, every v) — TESTED:
* `h1dom_n14.g6` (40 graphs, 560 pairs): 0 unpeelable; shortest |X| = 1: 108, 2: 452.
* `h1dom_n16_grown.g6` (4,224 graphs, 67,584 pairs): 0 unpeelable; |X| = 1: 25,057, 2: 42,527.
* `h1dom_n18_grown_from_sttight.g6` (7,508 graphs, 135,144 pairs): 0 unpeelable; |X| = 1: 61,082, 2: 73,838,
  3: 112, 4: 112 (the 224 pairs with |X| >= 3 are exactly the pairs passing the vertex part of the bad-pair test: no
  Hamiltonian path from v, b(G-v) = b-1, f(G-v-a) = f(G) for every neighbour a; these graphs are not critical).
* The two 18-vertex graphs of `h2_nonvacuous_18.md` (H2 graph and H1 graph, 36 pairs): 0 unpeelable, |X| <= 2.
Criticality of the domain graphs (`peel_tool c`, TESTED): none of the 40 + 4,224 + 7,508 H1-domain graphs is
tau-edge-critical, and neither is the 18-vertex H1 graph. The 18-vertex H2 graph `Q?ABAaoq??????@?_AO_WAB??@w` IS
2-connected and tau-edge-critical (tau = 4, m = 25, max degree 4 <= 2 tau), but it has no Theorem-M bad pair and
all its witnesses have |X| <= 2. So on all known H1/H2-domain graphs (*) is easy (|X| <= 4, no bad pair in a
critical graph); the hard instances of (*) are the critical graphs of the table above, which lie outside the
known H1/H2 domain.

## Conjecture C5 (Hajnal-type degree bound) — CONJECTURED, TESTED
In a tau-edge-critical graph every vertex has degree <= 2 tau.
TESTED: all 2-connected critical graphs n <= 10 (max degree by tau: tau=1: 2, tau=2: 4, tau=3: 6, tau=4: 8,
tau=5..7: 8, tau=8: 9 = K_10) and all bipartite critical graphs n <= 13 (tau=2: 4, tau=3: 6, tau=4: 6, tau=5: 6).
Tight for tau <= 4 (`EElw` n=6 tau=2 deg 4; `G?qkz{` n=8 tau=3 deg 6; `I?BDKmN^w` n=10 tau=4 deg 8).
No proof. (For alpha-critical graphs Hajnal's proof uses the lattice structure of maximum independent sets, which
minimum feedback vertex sets do not have.) Minimum FVS of critical graphs are NOT always independent.

## Remark (the extreme layer inside (*)) — PROVED (arithmetic)
For a balanced bipartite graph with f = m + 1 (n = 2m), Phi_v = 2f - b - p_v = 2 - p_v, so S says that EVERY vertex
is an end of a Hamiltonian path. Hence any proof of (*) contains "balanced bipartite, f = m+1 => Hamiltonian path
from every vertex" (the endpoint form of Theorem H of STATE section 3B); for |X| = 2 the peeling condition says
exactly that G - v - a is again in the extreme class (or disconnected).
