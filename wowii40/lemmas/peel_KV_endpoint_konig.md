REFEREE NOTE (R2 referee 1): correct — KV1-KV4, KV6, KV7 re-read line by line. Wording slip in KV1(a): for tau = 0 Claim K is not vacuous (it asks for one edge); it is the statement KV itself gives for T empty, so nothing is lost. KV5 (computer-assisted) was re-done from scratch by me with no shared code (code/referee1_r2/ref_kv.cpp: own criticality filter on `geng -cb -d2 n`, n = 4..13, 906,291 graphs read; own backtracking search for the (T,v)-forest): 4,372 critical graphs as unlabelled graphs (1,0,2,1,5,9,35,120,588,3611 for n = 4..13; the authors' 4,765 counts bicoloured graphs, the odd-n counts 9, 120, 3611 agree exactly), all 2-connected, 224,475 pairs (G,T), 1,973,385 triples with v outside T and 906,490 with v in T, 0 failures. My checker and peel_kv agree on every count for all connected bipartite graphs with n = 7, 8, 9, including the failure counts when 2 tau + 2 edges are demanded (125/80, 827/536, 1943/1570).

# peel_KV_endpoint_konig — Claim K with a prescribed endpoint (Claim KV): reductions, small cases, T-structured peeling

Author: R2 peel-critical. Code: `code/peel_kv.cpp` (tester, cross-checked by `code/peel_kv_check.py`),
`code/peel_kt.cpp` (T-structured peeling), `code/peel_kgen.cpp` (non-minimum T exploration). Outputs: `code/peel_out/`.
Every item carries its own label. NO complete proof of Claim KV, S, H1 or Conjecture 40 is claimed.

## Definitions
G a bipartite graph, tau = tau(G) = n - f(G). T a MINIMUM feedback vertex set, F = G - T, v any vertex.
A **(T,v)-forest** is a linear forest L ⊆ G (all components paths, isolated vertices allowed) with
 (L1) no edge of L has both ends in T;  (L2) deg_L(t) = 2 for every t ∈ T \ {v};  (L3) deg_L(v) <= 1.
l(G,T,v) = max |E(L)| over (T,v)-forests (−∞ if there is none).
**KV(G)**: l(G,T,v) >= 2 tau(G) + 1 for EVERY minimum FVS T and EVERY vertex v (v ∈ T allowed).
**Claim KV** (CONJECTURED, TESTED): KV(G) holds for every connected bipartite graph with n >= 2.

## Lemma KV1 (KV merges Claim K and S) — PROVED
(a) KV(G) implies Claim K of STATE 3C for G (for every minimum T).
(b) KV(G) implies S(G) (Phi_v >= 1 for every v) for bipartite G, hence Conjecture 40 for G; Claim KV implies
    S for all connected bipartite graphs, hence H1.
Proof. (a) If tau = 0 Claim K is vacuous. Otherwise take v ∉ T (F is nonempty); then (L2) gives deg_L(t) = 2 for
all t ∈ T. (b) Take any minimum FVS T and a (T,v)-forest L with >= 2 tau + 1 edges. The components of L form a path
cover with n - |E(L)| <= n - 2 tau - 1 paths in which v is an end, so p_v <= n - 2 tau - 1 = 2f - n - 1 = 2f - b - 1. ∎

## Lemma KV2 (components) — PROVED
Let H be a bipartite graph such that KV(K) holds for every component K with >= 2 vertices, T a minimum FVS of H,
v ∈ V(H). Then l(H,T,v) >= 2 tau(H) + c'(H) (c' = number of components with >= 2 vertices).
Proof. tau is additive and T ∩ K is a minimum FVS of K. For a component K with >= 2 vertices use the vertex v if
v ∈ K and otherwise a vertex of K \ T (nonempty) as prescribed vertex; the union of the resulting forests satisfies
(L1)-(L3) and has >= Σ (2 tau(K) + 1) edges. One-vertex components are not in T and stay isolated. ∎

## Theorem KV3 (shape of a minimal counterexample to Claim KV) — PROVED
Let G be a counterexample to Claim KV with n minimum and then |E| minimum. Then G is 2-connected and
tau-edge-critical (tau(G-e) = tau(G) - 1 for every edge e). The same holds for a minimal counterexample inside the
class {tau <= k}, for every k.
Proof. Let (T, v) violate KV(G) and let e be an edge with tau(G-e) = tau(G) (every bridge is such an edge). T is an
FVS of G - e of size tau(G-e), so it is a minimum FVS of G - e, and a (T,v)-forest of G - e is one of G:
l(G,T,v) >= l(G-e,T,v). If G - e is connected it is a connected bipartite graph with fewer edges, so KV(G-e) holds
and l(G,T,v) >= 2 tau + 1, a contradiction. If e is a bridge, the components of G - e with >= 2 vertices satisfy KV
by minimality of n, and Lemma KV2 gives l(G-e,T,v) >= 2 tau + c'(G-e); so c'(G-e) = 0, G = K_2, where tau = 0 and
the edge itself is a (∅,v)-forest with 1 edge; contradiction. Hence every edge is critical, and G is 2-connected by
Lemma C1 (`peel_critical_structure.md`). The graphs G - e and the components used have tau <= tau(G), so the
argument stays inside {tau <= k}. ∎

## Corollary KV4 (tau <= 1) — PROVED
KV(G) holds for every connected bipartite graph with n >= 2 and tau(G) <= 1.
Proof. By KV3 a minimal counterexample in {tau <= 1} is 2-connected and critical, so tau = 1 and G - e is a forest
for every edge e; a connected graph with this property is a cycle, here C_{2k}, k >= 2. Let T = {t}. If v = t,
delete an edge at t; if v != t, delete an edge at v not incident with t (v has two edges, at most one goes to t).
The remaining Hamiltonian path has v as an end, t has degree 2 unless t = v, and it has 2k - 1 >= 3 = 2 tau + 1
edges. For tau = 0 a critical graph does not exist. ∎

## Corollary KV5 (n <= 13) — PROVED modulo the exhaustive computation stated
KV(G) holds for every connected bipartite graph with n <= 13. Consequently S holds for every connected bipartite
graph with n <= 13 (previously n <= 12), and so does Conjecture 40.
Proof. By KV3 a counterexample with n <= 13 yields a 2-connected tau-edge-critical bipartite counterexample with at
most 13 vertices. `genbg -c -d2 a b` over all splits a <= b, a + b <= 13 (complete: totals 6,956 at n = 11 and
830,392 at n = 13 agree with `geng -cb -d2`) contains exactly 4,765 two-connected critical graphs (as bicoloured
graphs), listed in `code/peel_out/critbip_le13.g6`. `peel_kv` on this list: 242,534 pairs (G,T), 2,121,466 triples
with v ∉ T and 974,315 with v ∈ T, 0 failures. ∎

## Tests of Claim KV — TESTED
`peel_kv` computes l(G,T,v) exactly (subset DP over paths with the constraints, then a minimum constrained path
cover). Cross-check: `peel_kv_check.py` (independent edge-subset search) on every triple for n <= 7 and every 7th
triple at n = 8: 2,083 triples, 0 mismatches. Sensitivity: asking for 2 tau + 2 edges fails (36 pairs at n = 7).
* all connected bipartite graphs with tau >= 1, n <= 10, every minimum T, every v: n = 9: 683 graphs, 3,275 (G,T),
  29,475 triples; n = 10: 3,926 graphs, 22,427 (G,T), 224,270 triples. 0 failures.
* all 4,765 two-connected critical bipartite graphs with n <= 13: 0 failures (Corollary KV5).
* all 40 graphs of `h1dom_n14.g6`: 1,020 (G,T), 14,280 triples, 0 failures.
* first 150 graphs of `h1dom_n16_grown.g6`: 11,197 (G,T), 179,152 triples, 0 failures.
So the answer to "can Claim K be strengthened to prescribe an endpoint v?" is YES on all data, in the strongest
form: for every minimum T, every v, including v ∈ T (then v is exempt from (L2) and must have degree <= 1).

## Lemma KV6 (T-structured peeling) — PROVED
Let G be connected bipartite, T a minimum FVS, P = x_1 ... x_k a path with x_1 = v, X = V(P) != V, such that
 (i) no two consecutive vertices of P lie in T;  (ii) tau(G - X) = tau(G) - |T ∩ X|;
and assume KV(K) for every component K of G - X with >= 2 vertices. Then
 (b) if x_k ∉ T or k = 1:  l(G,T,v) >= (k - 1) + 2 (tau - |T ∩ X|) + c'(G - X);
 (c) if x_k has a neighbour u ∉ X ∪ T:  l(G,T,v) >= k + 2 (tau - |T ∩ X|) + c'(G - X).
Hence KV holds at (G,T,v) if (b) and k - 1 + c' >= 2|T ∩ X| + 1, or (c) and k + c' >= 2|T ∩ X| + 1, or X = V with
(x_k ∉ T or k = 1) (then |E(P)| = n - 1 >= 2 tau + 1 because 2f >= b + 2 = n + 2 for connected bipartite graphs).
Proof. T \ X is an FVS of G - X of size tau(G - X) by (ii), hence a minimum one. (b) Let L' be the forest of KV2 for
(G - X, T \ X, v') with v' ∉ T (so all of T \ X has degree 2), L = P ∪ L'. v is an end of P; an inner vertex of P in
T has both P-neighbours outside T by (i); x_k ∈ T only if k = 1, and then x_k = v is exempt. (c) Let L' be the forest
of KV2 for (G - X, T \ X, u), and L = P + x_k u + L'. Since deg_{L'}(u) <= 1, L is a linear forest; if x_k ∈ T and
k >= 2 its two L-neighbours x_{k-1}, u are outside T; the edge x_k u is not inside T. Count the edges. ∎
Relation to (*): under (ii) one has Delta f(X) = k - |T ∩ X| and Delta b(X) = k, so the numerical conditions are
exactly (b), (c) of Corollary P'. A T-structured witness is a (*)-witness that alternates correctly with T and keeps
T \ X minimum.

## T-structured peelability — TESTED (one form refuted)
`peel_kt` searches a path X as in KV6 for every (G, T, v) (requirement in (c): u ∉ T).
* **For every T: FALSE.** Connected bipartite n <= 8: 0 failures; n = 9: 5 failing triples of 29,475
  (`H?BfErw` v=8 T={0,1,7}; `H?r@fbo` v=1 T={0,7,8} and v=0 T={1,7,8}; `H?opuJE` v=5 T={4,6,8} and v=6 T={5,7,8});
  n = 10: 35 of 224,270; critical bipartite n <= 13: 5,575 of 3,095,781 triples. KV itself holds at all these
  triples. Why it breaks (`H?BfErw`, v = 8, T = {0,1,7}): every optimal (T,v)-forest is 2-5-0-6-1-8 plus 3-7-4;
  after peeling the path through v the remainder is the path 3-7-4, where T \ X = {7} is an FVS of a tree, not a
  minimum one (condition (ii) fails). So an induction on Claim KV by path peeling needs a hypothesis valid for some
  NON-minimum sets T' ("t has two F-neighbours in different trees"), and no hereditary class was found:
  "inclusion-minimal FVS with |N_F(T')| >= |T'| + 1 for all nonempty T' ⊆ T" is NOT sufficient for 2|T| + 1 edges
  (`G?`Ff_`, T = {0,1,2}; `peel_kgen`, n <= 8), although every minimum FVS satisfies that Hall+1 condition on all
  connected bipartite graphs with 6 <= n <= 8 (it is necessary for Claim K).
* **For some T: TRUE on all data.** For every (G, v) at least one minimum FVS T admits a T-structured witness:
  all connected bipartite graphs with tau >= 1, n <= 10 (6,147 pairs at n = 9; 39,260 at n = 10) and all 4,765
  critical bipartite graphs with n <= 13 (60,497 pairs): 0 failures. (CONJECTURED in general.) This is a
  strengthening of (*) for bipartite graphs: the (*)-witness can be chosen alternating with respect to some minimum
  FVS T and with T \ X still minimum in G - X. It is not by itself inductive (the T that works for (G - X, u) need
  not be T \ X).

## Where the proof of Claim KV stops
Minimal counterexample: 2-connected, tau-edge-critical, bipartite, tau >= 2, n >= 14. Deleting t ∈ T keeps T - t
minimum and G - t connected, the induction returns 2 tau - 1 edges with ONE prescribed low-degree vertex, and t needs
two free F-neighbours that are not the two ends of one path: one edge short ("+1 problem"); the +1 is only available
when G - X is disconnected or when (ii) holds for a longer path.

## Lemma KV7 (detached alternating path) — PROVED
Let G be connected bipartite, T a minimum FVS, v a vertex, Q a path of G with v ∉ V(Q) != ∅, both ends of Q outside
T, no two consecutive vertices of Q in T, and tau(G - Q) = tau(G) - |T ∩ Q|. Assume KV(K) for every component K of
G - Q with >= 2 vertices. Then l(G,T,v) >= |Q| - 1 + 2 (tau - |T ∩ Q|) + c'(G - Q); in particular KV holds at (G,T,v)
if |Q| + c'(G - Q) >= 2 |T ∩ Q| + 2. (Example: Q = a - t - b with t ∈ T, a, b ∈ F, tau(G - a - t - b) = tau - 1 and
G - Q not edgeless.)
Proof. T \ Q is a minimum FVS of G - Q; take the forest L' of Lemma KV2 for (G - Q, T \ Q, v) and L = Q ∪ L'.
Vertices of T on Q are inner vertices of Q with both Q-neighbours outside T; v ∈ V(L'). ∎

TESTED (`PEEL_DETACHED=1 peel_kt`, binary `peel_kt2`): "for EVERY (G,T,v) there is a path from v as in KV6 or a
detached path as in KV7":
* all connected bipartite graphs with tau >= 1, n <= 10: TRUE (0 failures in 29,475 + 224,270 triples; the 5 + 35
  triples that fail KV6 alone are all repaired by a detached path: five paths a - t - b at n = 9; at n = 10
  three paths a - t - b and 32 single vertices a ∉ T with tau(G - a) = tau);
* critical bipartite n <= 13: FALSE — 1,072 of 3,095,781 triples fail (n = 11: 28, n = 12: 56, n = 13: 988), down
  from 5,575 with KV6 alone; subdivision family n = 14, 15 (below): 125 of 921,585 fail.
  Smallest failure: `J?B@eQo]Fo?` (n = 11, tau = 4), T = {1,2,9,10}, v = 0. Its optimal (T,v)-forests are
  0-10-4-9-3-6-2-8 + 5-1-7 and two symmetric ones: BOTH a long path from v and a detached a-t-b are needed, and
  after removing either piece the rest of T is not a minimum FVS of the remainder. So Claim KV cannot be proved by
  removing one path at a time while keeping T minimum; the induction hypothesis would have to cover non-minimum
  FVS T' (where only FEASIBILITY — existence of a (T',u)-forest, which then automatically has >= 2|T'| edges — is
  needed), and no hereditary feasibility criterion is known.

## Further tests on larger critical graphs — TESTED (sampled family)
`peel_subdiv.py`: from the 2-connected critical graphs with n <= 10 (all graphs, not only bipartite), subdivide
exactly the monochromatic edges of a vertex 2-colouring (Lemma C3 keeps criticality, the result is bipartite);
1,200 graphs with n = 14 (285) and n = 15 (915), `code/peel_out/sub1415.g6`, all re-verified critical and
2-connected by `peel_tool c`.
* Claim KV: 62,292 pairs (G,T), 675,974 triples with v ∉ T and 245,611 with v ∈ T: 0 failures.
* (*) : 17,715 pairs (G,v), 0 unpeelable, 505 bad pairs.
* some-T T-structured witness (KV6): exists for all 17,715 pairs.
