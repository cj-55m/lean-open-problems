REFEREE NOTE (R1 referee 1; verdict for Fact 0, Lemma P, Corollary P', E1, E2, E3, Theorem M and (*) => S: correct; E2 and E3 additionally tested by an independent script on all connected graphs n <= 7, 0 failures) — one parenthetical is false as written and is not used anywhere: in the "v-step" bullet, "v forest-essential gives Phi_v(G) >= Phi_u(G-v) + 1 >= 2" needs the neighbour u to lie in a component of G-v with >= 2 vertices; for K_2 and for a star with centre v one has Phi_v = 1. The correct general statement is Phi_v(G) >= Phi_u(G-v) + 1 >= 1.

# Lemmas (endpoint-strengthened induction: peeling inequality, reductions, shape of a minimal S-counterexample)

Author: R1 "endpoint-induction". Status of every item is stated explicitly.
Code: `code/ei_tool.cpp` (modes 0,4,5,6,7), `code/ei_rand.py`. Enumeration by nauty `geng -c n` (all connected graphs).

## Notation
f, b, p as usual (max induced forest, max induced bipartite subgraph, path cover number); all three are defined
for arbitrary finite graphs and are additive over components.
* p_v(G) = least number of paths in a path cover of G in which v is an END of its path (a one-vertex path
  has its vertex as an end). p(G) <= p_v(G) <= p(G) + 1.
* Φ(G) = 2f − b − p,  Φ_v(G) = 2f − b − p_v.   Φ_v(K_1) = Φ(K_1) = 0.
* S(G): for every vertex v, Φ_v(G) >= 1.  **S-conjecture: S(G) holds for every connected G with n >= 2.**
  S(G) implies WOWII-40 for G because p <= p_v.
* c'(H) = number of components of H with at least 2 vertices.
* For X ⊆ V(G): Δf(X) = f(G) − f(G−X), Δb(X) = b(G) − b(G−X).  0 <= Δf(X), Δb(X) <= |X|.

TESTED (exhaustive): S(G) for all connected graphs with n <= 9 (261,080 graphs at n = 9; `ei_tool 0`),
0 violations. (The scout had only sampled.)

## Fact 0 (PROVED)
Let H be any graph such that S(K) holds for every component K of H with >= 2 vertices. Then for every
u ∈ V(H):  Φ_u(H) >= c'(H)  and  Φ(H) >= c'(H).
Proof. All of f, b, p are additive over components and p_u(H) = p_u(K_u) + Σ_{K != K_u} p(K). A one-vertex
component contributes 2·1 − 1 − 1 = 0, a larger one contributes >= 1 because p(K) <= p_x(K) and S(K). ∎

## Lemma P (peeling inequality) — PROVED
Let G be a graph, v a vertex, P a path of G starting at v, X = V(P) != V(G), x the last vertex of P. Then
 (b)  p_v(G) <= 1 + p(G−X), hence            Φ_v(G) >= 2Δf(X) − Δb(X) − 1 + Φ(G−X);
 (c)  if x has a neighbour u ∉ X, then p_v(G) <= p_u(G−X), hence   Φ_v(G) >= 2Δf(X) − Δb(X) + Φ_u(G−X).
Proof. (b) P together with a minimum path cover of G−X is a path cover of G in which v is an end of P.
(c) Take a minimum cover of G−X in which u is an end of its path Q; then P followed by Q (through the edge xu)
is a path with end v, and the number of paths is p_u(G−X). The Φ inequalities are the definitions. ∎

Corollary P' (PROVED). Assume S(K) for every connected graph K with fewer vertices than G. Then Φ_v(G) >= 1
as soon as there is a path P starting at v, X = V(P), with one of
 (a) X = V(G) and G connected with n >= 2 (then p_v = 1 and 2f >= b + 2, Lean: `bip_add_two_le_two_forest`);
 (b) 2Δf(X) + c'(G−X) >= Δb(X) + 2;
 (c) 2Δf(X) + c'(G−X) >= Δb(X) + 1 and the last vertex of P has a neighbour outside X.
(Combine Lemma P with Fact 0.)

Special cases, all PROVED by Corollary P':
* X = {v} ("v-step"): Φ_v(G) >= c'(G−v) + 2Δf(v) − Δb(v). So the induction closes at v unless
  G−v has at most one nontrivial component, f(G−v) = f(G) and b(G−v) = b(G) − 1.
  (v forest-essential, i.e. f(G−v) = f(G) − 1, even gives Φ_v(G) >= Φ_u(G−v) + 1 >= 2.)
* X = {v, a}, a ∈ N(v) ("pair removal", the scout's step 3): if f(G−v−a) <= f(G) − 1, a has another
  neighbour, and G−v−a has an edge, then Φ_v(G) >= 1.
* Leaf and cut-vertex steps of the scout are instances (X = {v} with c' >= 2, or X = {leaf}).

## Lemma E1 (edge deletion, endpoint version) — PROVED
If e is an edge of G with f(G−e) = f(G), then Φ_v(G) >= Φ_v(G−e) for every v (and Φ(G) >= Φ(G−e)).
Proof. An induced bipartite subgraph of G stays bipartite in G−e, so b(G−e) >= b(G); a path cover of G−e is a
path cover of G with the same ends, so p_v(G) <= p_v(G−e). ∎
TESTED: all connected graphs n <= 9, every non-bridge edge with f(G−e) = f(G), every v
(5,2 million instances at n = 9; `ei_tool 4`), 0 failures.

## Lemma E2 (deleting another vertex) — PROVED
For w != v:  Φ_v(G) = Φ_v(G−w) + 2Δf(w) − Δb(w) − (p_v(G) − p_v(G−w)),  with Δf, Δb ∈ {0,1} and
p_v(G) <= p_v(G−w) + 1. Hence Φ_v(G) >= Φ_v(G−w) whenever
 (i) f(G−w) = f(G) − 1, or (ii) p_v(G−w) >= p_v(G) + 1, or (iii) b(G−w) = b(G) and p_v(G−w) >= p_v(G).
(Trivial from the three monotonicities; (i) TESTED n <= 9 in `ei_tool 4`.) This is the endpoint analogue of
`lemmas/deletion_reduction.md` C2.

## Lemma E3 (cut vertex w != v in a bridgeless graph) — PROVED
Let w != v be a cut vertex of G, C_1 ∋ v, C_2, .., C_k (k >= 2) the components of G−w, u_2 ∈ N(w) ∩ C_2.
Then p_v(G) <= p_v(C_1) + p_{u_2}(C_2) + Σ_{i>=3} p(C_i) (append w to the path ending at u_2),
f(G) >= Σ f(C_i), b(G) <= Σ b(C_i) + 1, so  Φ_v(G) >= Φ_v(C_1) + Φ_{u_2}(C_2) + Σ_{i>=3} Φ(C_i) − 1.
If S holds for the C_i and at least two C_i are nontrivial, Φ_v(G) >= 1. ∎

## Theorem M (shape of a minimal counterexample to the S-conjecture) — PROVED
Let (G, v) be a counterexample to S (G connected, n >= 2, Φ_v(G) <= 0) with n minimum and then |E| minimum. Then
 (1) G has no bridge, and f(G−e) = f(G) + 1 for EVERY edge e ("τ-edge-critical");
     consequently f(G−w) = f(G) for every vertex w.
 (2) G is 2-connected.
 (3) Φ_v(G) = 0 exactly, i.e. 2f(G) = b(G) + p_v(G); b(G−v) = b(G) − 1; and Φ_u(G−v) = 1 for EVERY neighbour u
     of v (every neighbour is tight in G−v). In particular p_v(G) >= 2 (no Hamiltonian path starts at v).
 (4) f(G−v−a) = f(G) for every neighbour a of v (every edge at v lies in a minimum feedback vertex set).
 (5) For every w != v: p_v(G−w) <= p_v(G), and p_v(G−w) = p_v(G) − 1, Φ_v(G−w) = 1 whenever w is missed by
     some maximum induced bipartite set.
 (6) For every path P starting at v with X = V(P) != V:  2Δf(X) + c'(G−X) <= Δb(X) + 1, with
     2Δf(X) + c'(G−X) <= Δb(X) if the last vertex of P has a neighbour outside X.
Proof.
(1) Let e be an edge with f(G−e) = f(G) (this includes every bridge: a forest of G−e stays a forest when a bridge
is put back). By E1, Φ_v(G−e) <= Φ_v(G) <= 0. If e is not a bridge, G−e is a connected counterexample with fewer
edges. If e is a bridge, Fact 0 (S holds on both sides by minimality of n) gives Φ_v(G−e) >= c'(G−e), so both
sides are single vertices, G = K_2, and Φ_v(K_2) = 4 − 2 − 1 = 1; contradiction either way. So every edge e has
f(G−e) = f(G)+1 (deleting an edge raises f by at most 1). For w ∈ V pick an edge e = wx (n >= 2, connected) and
a forest F of G−e with f(G)+1 vertices; it contains w and x (else it is a forest of G), and F − w is an induced
forest of G with f(G) vertices avoiding w.
(2) No bridges means no leaves, so every component of G−w has >= 2 vertices. If w != v is a cut vertex, E3 gives
Φ_v(G) >= k − 1 >= 1. If v is a cut vertex, the v-step gives Φ_v(G) >= c'(G−v) − 1 >= 1 (Δf(v) = 0 by (1),
Δb <= 1). So there is no cut vertex; n >= 3 since K_2 satisfies S.
(3) G−v is connected with >= 2 vertices. Lemma P(c) with X = {v}: 0 >= Φ_v(G) >= Φ_u(G−v) − Δb(v) >= 1 − 1.
All equalities follow. p_v = 1 would give Φ_v = 2f − b − 1 >= 1.
(4) Let a ∈ N(v); a has a second neighbour (no leaves). If f(G−v−a) <= f(G) − 1, Corollary P'(c) with X = {v,a}
gives Φ_v(G) >= 2 − Δb + c'(G−v−a) >= c'(G−v−a), so G−v−a has no edge; as G has no leaves every other vertex
is adjacent to both v and a, G = K_{1,1,n−2}, where f = b = n−1 and p_v <= max(1, n−3), so Φ_v >= 1. Contradiction.
(5) G−w is connected (2), so Φ_v(G−w) >= 1; plug into E2 with Δf(w) = 0 and Φ_v(G) <= 0.
(6) Corollary P'. ∎

## Statement (★) — "peelability" — CONJECTURED, TESTED
(★) For every connected graph G with n >= 2 and every vertex v there is a path P starting at v such that
(a), (b) or (c) of Corollary P' holds.
* (★) is a statement about f and b only (p does not occur), and (★) for all graphs ⇒ S ⇒ WOWII-40
  (PROVED: induction on n via Corollary P').
* TESTED exhaustively (`ei_tool 5`, with the slightly STRONGER requirement in (c) that the outside neighbour
  lies in a nontrivial component): all (G, v) with G connected, n <= 10 (n = 9: 2,349,720 pairs; n = 10:
  117,165,710 pairs over all 11,716,571 connected graphs), 0 failures. Hence S, and WOWII-40, hold for n <= 10.
  Also all connected bipartite graphs with n = 11, 12 (`genbg -c a b`, all splits; 281,578 and 3,700,344 pairs),
  0 failures, so S holds for every connected bipartite graph with n <= 12.
  Sampled: 40,000 structured random connected graphs with 11 <= n <= 13 (`ei_rand.py`, seeds 1..16; G(n,p),
  random bipartite, two dense blobs, dense core + ears, multipartite, subdivisions): (★) 0 failures in 458,753
  pairs, and S checked directly on the same graphs (min Φ_v = 1).
* Shortest witness lengths |X| over pairs with no Hamiltonian path from v (n = 9): 1: 264,492; 2: 43,678;
  3: 1,238; 4: 30. So short prefixes almost always suffice but length is not bounded by 2 or 3.
* Bipartite reading: Δb(X) = |X|, so (c) for |X| = 2j asks for a path on 2j vertices from v with
  f(G−X) <= f(G) − j (+ c' >= 1), i.e. X meets every induced forest with more than f − j vertices.
  K_{m,m}: j = 1 (any edge).  Q_3: j = 2 (a 4-cycle face; no edge works — this is the scout's bad case).

## One-step residual (TESTED)
`ei_tool 7`: for 2-connected G and v with p_v >= 2, try in order: a non-critical edge (E1); the v-step; pair
removal; some w != v with Φ_v(G−w) <= Φ_v(G) (E2). n <= 10: every pair is caught (n = 9: 61,586 by E1, 112 by
the v-step, 147 by pair removal, 10 by E2, residual 0; n = 10, all 9,743,542 two-connected graphs: 1,703,656 by
E1, 1,165 by the v-step, 1,193 by pair removal, 66 by E2, residual 0). So through n = 10 no path longer than 2
is needed once E1/E2 are available. The E2-only pairs are the genuine "bad cases" (they satisfy (1)-(4) of
Theorem M with p_v >= 2); the tight one at n = 9 is g6 `H?opuJE`, v = 0 (bipartite 4+5, f = 6, p = 1, p_v = 2,
Φ_v = 1), whose shortest (★)-witness is the 4-vertex path 0-4-6-2 (Δf = 2, Δb = 4, c' = 1).
