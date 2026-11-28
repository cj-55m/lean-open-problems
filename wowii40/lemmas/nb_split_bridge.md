# nb_split_bridge — vertex-split bridge: one purely BIPARTITE statement (BM⁻) implies Conjecture 40 for ALL connected graphs

Author: R3 agent "nonbipartite-KB-bridge" (2026-11-27). Code: `code/nb_split.cpp`, `code/nb_bmm.cpp`, `code/nb_bm.cpp`, `code/nb_lm.cpp`,
`code/nb_gluecx.py`. Outputs in `code/nb_out/`.

Notation (STATE.md §0): l(G) = n − p(G) = max number of edges of a linear forest (subgraph whose components are paths),
tau = n − f, oct = n − b. Conjecture 40 for G  ⇔  l(G) ≥ 2 tau(G) − oct(G) + 1.
For a graph G and a matching M ⊆ E(G):
* l_M(G) := max |E(L)| over linear forests L of G with M ⊆ E(L)  (M itself is one, so l_M ≥ |M|);
* G/M := the SIMPLE graph obtained by contracting every edge of M (loops and parallel edges discarded).

## Lemma SB1 (contraction). PROVED.
Let G' be any graph, M a matching of G', H = G'/M, π : V(G') → V(H) the contraction map. Then
 (a) tau(H) ≤ tau(G');
 (b) l(H) ≥ l_M(G') − |M|.

Proof. (a) Let T' be a feedback vertex set of G', T̄ = π(T'), T'' = π⁻¹(T̄) ⊇ T'. Then |T̄| ≤ |T'| and G' − T'' is a forest.
Every vertex of H − T̄ is the image of one vertex or of one M-edge of G' − T'' (T'' is a union of fibres), and every edge of H − T̄ is the
image of an edge of G' − T''. So H − T̄ is a subgraph of the multigraph (G' − T'')/M₀, M₀ = the M-edges inside G' − T''. Contracting an edge of
a forest gives a forest (as a multigraph: no loop and no parallel edge can arise, because the two ends of a forest edge have no common
neighbour and no second path between them). Hence H − T̄ is a forest and tau(H) ≤ |T̄| ≤ |T'|.
(b) Let L' ⊇ M be a linear forest of G' with l_M(G') edges and let L be the image of E(L') − M in H. L is the contraction of the forest L'
along edges of L', hence a forest with exactly |E(L')| − |M| edges, none of them a loop or parallel (same remark), and all of them edges
of H. A vertex of H that is not a contracted edge keeps its degree ≤ 2; a vertex z = π(x) = π(y), xy ∈ M, has
deg_L(z) = (deg_{L'}(x) − 1) + (deg_{L'}(y) − 1) ≤ 2. So L is a linear forest of H with l_M(G') − |M| edges. ∎

## Definition (split graph).
Let G be a graph, O ⊆ V(G) with G − O bipartite, χ a proper 2-colouring of G − O with classes X, Y, and fix a linear order on O.
Sp(G, O, χ) has vertex set (V − O) ∪ {o^X, o^Y : o ∈ O} and edges
 * all edges of G − O;  * the split edges o^X o^Y (o ∈ O) — they form a matching M_O;
 * for o ∈ O and u ∈ N(o) − O:  o^X u if u ∈ Y,  o^Y u if u ∈ X;
 * for adjacent o, o' ∈ O: both o^X o'^Y and o^Y o'^X ("both" variant; the variant keeping only one of the two also satisfies SB2).

## Lemma SB2 (split). PROVED.
G' = Sp(G, O, χ) is bipartite with classes X ∪ {o^X}, Y ∪ {o^Y}; G'/M_O = G; G' is connected iff G is.
Proof. Each listed edge joins the two classes. Contracting the split edges maps every non-split edge of G' to an edge of G and every edge
of G has at least one preimage, so G'/M_O = G (as simple graphs). If G is connected: every edge uv of G has a lift u'v' with π(u') = u,
π(v') = v, and the two lifts of a vertex o ∈ O are adjacent, so every walk of G lifts to a walk of G'; conversely π maps walks to walks. ∎

## Theorem SB (bridge). PROVED.
Let G be a connected graph, O a MINIMUM odd cycle transversal (|O| = oct(G)), χ any proper 2-colouring of G − O, G' = Sp(G, O, χ), M = M_O.
If  l_M(G') ≥ 2 tau(G'/M) + 1  [this is statement BM⁻ for the pair (G', M)], then Conjecture 40 holds for G.
Proof. G'/M = G by SB2, so by SB1(b): l(G) ≥ l_M(G') − |O| ≥ 2 tau(G) + 1 − oct(G). ∎
(For bipartite G: O = ∅, G' = G, M = ∅ and BM⁻ is literally the bipartite Conjecture 40, l ≥ 2 tau + 1.)

**Corollary.** The purely bipartite statement

  **BM⁻ : for every connected bipartite graph G' on ≥ 2 vertices and every matching M of G':  l_M(G') ≥ 2 tau(G'/M) + 1**

implies Conjecture 40 for every connected graph on ≥ 2 vertices (bipartite or not; no 2-connectivity, no scattering hypothesis, so it
would replace BOTH H1 and H2). Only the pairs (Sp(G,O,χ), M_O) with O a minimum OCT are needed. BM⁻ is CONJECTURED (tests below).
Equivalent graph-language form of BM⁻ ("through" form, by SB1/SB2, PROVED equivalence): for every connected graph H, every O with H − O
bipartite and every 2-colouring (X, Y) of H − O there is a linear forest L of H with ≥ 2 tau(H) − |O| + 1 edges in which no o ∈ O has two
L-neighbours in X or two L-neighbours in Y (edges inside O are unrestricted except that the two L-edges at o, when lifted, use different
copies o^X, o^Y).

## Proposition (small cases). PROVED.
BM⁻ — and even the stronger inequality l_M(G') ≥ 2 tau(G') + 1 — holds whenever tau(G') ≤ 1.
Proof. tau = 0: need one edge; G' is connected with n ≥ 2, so M ≠ ∅ or any single edge works. tau = 1: need a linear forest ⊇ M with
3 edges. If |M| ≥ 3 take M. G' contains a cycle, of length ≥ 4, so |E| ≥ 4. Any 3 edges of a bipartite graph are acyclic, and they form a
linear forest unless all three share a vertex. |M| = 2: add any third edge e; a vertex lies in at most one M-edge, so no vertex has degree 3.
|M| = 1, M = {xy}: we need two further edges not both at x and not both at y. If no such pair existed, every pair of edges ≠ xy would meet
in x, or every pair in y... more precisely any two of the ≥ 3 other edges would share x or share y, and three edges pairwise sharing one of
x, y that are all ≠ xy share the same one, so all edges would be incident with x (or all with y): G' would be a star, contradiction.
M = ∅: three consecutive edges of a cycle. ∎

## What is FALSE (do not use).
**BM : l_M(G') ≥ 2 tau(G') + 1 for every connected bipartite G' and every matching M — REFUTED at n = 12 (true for all n ≤ 11).**
Smallest counterexamples: exactly 3 graphs on 12 vertices (`K??EFBo}Fw^_`, `K??FFBo}Fw^_`, `K??FFBo~Fw^_`), 6 maximal matchings each.
First one: classes {0..5}, {6..11}, N(0) = N(1) = {6..11}, N(2) = {7..11}, N(3) = {8..11}, N(4) = {9,10,11}, N(5) = {10,11} (a chain graph),
tau = 5 (f = 7), Hamiltonian path exists (l = 11), but for M = {0–9, 1–10, 2–11, 3–8} every linear forest containing M has ≤ 10 < 11 edges
(checked by the C++ DP `nb_lm` and by an independent Python item-DP in `nb_gluecx.py`). Hand check: every matched vertex has one free slot;
6 and 7 only see {0,1,2}, 4 and 5 only see {9,10,11}; after serving them, 3 and 8 have no neighbour with a free slot, so 3–8 is a separate
path. Here G'/M has tau = 2, so BM⁻ is far from violated (10 ≥ 5).
Consequently the right-hand side of the bridge statement must be tau of the CONTRACTED graph. (tau(G') ≥ tau(G'/M) by SB1(a).)

## Tests (all exhaustive unless stated).
* Lemma SB1/SB2 and Theorem SB (`nb_split`): every connected non-bipartite graph with n ≤ 9 (n = 9: 260,350 graphs, 1,826,377 triples
  (G, minimum O, colouring), up to 8 colourings per O; n ≤ 8: up to 16 colourings), and for n ≤ 7 every O with G − O bipartite (not only
  minimum; both edge variants): bipartite, connected, tau(G') ≥ tau(G), l(G) ≥ l_M(G') − |O|: 0 failures.
* The inequality actually needed, l_M(G') − |O| ≥ 2 tau(G) − oct + 1, for minimum O: holds for EVERY (minimum O, colouring) tested: all
  connected non-bipartite n ≤ 9; 120,000 of the 1,214,810 n = 12 domain graphs (first 3,000 lines of 40 of 100 chunks of `cx2_dom_n12.g6`,
  1,177,027 triples, SAMPLE); all 64 graphs of `cx2_h2_n18_family.g6` (H2 graphs, split graphs on 19 vertices). 0 failures.
  (For non-minimum O it fails, as it must: the bound loses 1 per extra vertex of O.)
* BM⁻ itself (`nb_bmm`, ALL matchings of ALL connected bipartite graphs): n ≤ 10: 0 failures (n = 10: 4,032 graphs, 844,826 matchings);
  n = 11: 25,598 graphs, 11,045,881 matchings, 0 failures; n = 12: see BOARD section "R3 nonbipartite-KB-bridge" for the final count.
  Tight (margin 0) pairs exist for every n.
* BM (stronger, false): all maximal matchings; n ≤ 11: 0 failures; n = 12: 212,780 graphs, 28,036,358 maximal matchings, 18 failing pairs
  on 3 graphs; n = 13: PARTIAL (413 of 440 geng shards; 1,495,288 graphs, 349,763,947 maximal matchings): 48 failing pairs on 8 graphs.
* ZM: l_M ≥ tau(G') + |M| (the consequence of R2's Claim Z): 0 failures in all of the BM runs above (n ≤ 12 complete, n = 13 partial).
