REFEREE NOTE (R3 referee 1): correct — with one repair. (d) cites the Proposition of nb_split_bridge.md, which is stated for tau(G') <= 1, while (d) needs tau(H) = tau(G'/M) <= 1 (and tau(H) <= tau(G') only). Repair: tau(H) = 0 needs one edge (trivial); if tau(H) = 1 then tau(G') >= 1, so G' contains a cycle, and the Proposition's tau = 1 argument uses only that G' contains a cycle (|E| >= 4, G' not a star), giving l_M >= 3. (a), (b), (c), (e) and the 'n <= N iff irreducible n <= N' equivalence re-read line by line (all reductions only invoke BM- on subgraph pairs with <= n vertices). BM- re-tested independently on ALL labelled connected bipartite graphs n <= 6 and all matchings (46,884 pairs, 0 failures; code/referee1_r3/ref1_r3_checks2.py). The n <= 13 result is computer-assisted (not re-run by me).
# nb_BM_reduction — reduction lemmas for the bridge statement BM⁻: a minimal counterexample is 2-connected and edge-critical

Author: R3 agent "nonbipartite-KB-bridge", second pass (2026-11-28). Builds on `nb_split_bridge.md` (Theorem SB: BM⁻ ⇒ Conjecture 40 for
all connected graphs). Code: `code/nb_bmred.cpp`, `code/nb_bmredchk.cpp`, `code/nb_bmirr.cpp`; outputs `code/nb_out/bmred*`, `code/nb_out/irr/`.

Notation. G' is a connected bipartite graph with n ≥ 2 vertices, M a matching of G', H = G'/M (simple contraction), π : V(G') → V(H).
l_M(G') = max number of edges of a linear forest L ⊆ G' with M ⊆ E(L).
**BM⁻(G', M):  l_M(G') ≥ 2 tau(G'/M) + 1.**  (M = ∅: the bipartite Conjecture 40.)
A pair is *smaller* than another if it has fewer vertices + edges, or the same number and a smaller matching (a well-order).

## Lemma BR. PROVED.
Let (G', M) be a counterexample to BM⁻ such that BM⁻ holds for every smaller pair. Then
 (a) G' is 2-connected (in particular n ≥ 4 and has no leaf);
 (b) for every edge e ∉ M:  tau((G' − e)/M) = tau(H) − 1;
 (c) for every edge e ∈ M:  tau(G'/(M − e)) = tau(H);
 (d) tau(H) ≥ 2.
Equivalently: BM⁻ holds for all pairs with n ≤ N  iff  it holds for all pairs with n ≤ N that are *irreducible*
(2-connected, (b), (c)).

Two standard facts used.
(F1) For any graph K and vertex x: tau(K) − 1 ≤ tau(K − x) ≤ tau(K), and tau(K − x) = tau(K) − 1 iff x lies in some minimum FVS of K.
(F2) Contraction does not increase tau: tau(G'/(M − e)) ≥ tau(G'/M), since G'/M = (G'/(M − e))/π(e) (Lemma SB1(a) of `nb_split_bridge.md`,
     which is stated for any graph and any matching; π(e) is a single edge, a matching).

Proof. (d) is the Proposition (small cases) of `nb_split_bridge.md` (BM⁻ holds when tau(H) ≤ 1).

(b) Let e ∉ M. If G' − e is connected and tau((G' − e)/M) = tau(H), then (G' − e, M) is smaller, bipartite, connected, M ⊆ E(G' − e), so
BM⁻ gives a linear forest L ⊆ G' − e ⊆ G' containing M with ≥ 2 tau(H) + 1 edges — contradiction. (G' − e)/M is a spanning subgraph of H,
so tau((G' − e)/M) ≤ tau(H), and deleting one edge lowers tau by at most 1 (put one end of e into a FVS). Hence tau((G' − e)/M) = tau(H) − 1
whenever G' − e is connected; by (a) G' − e is always connected.

(c) Let e = uv ∈ M and suppose tau(G'/(M − e)) ≥ tau(H) + 1 (by F2 the alternative to (c)). The pair (G', M − e) is smaller, so there is a
linear forest L ⊇ M − e with |E(L)| ≥ 2 tau(H) + 3. If e ∈ L we are done. Otherwise u, v are not covered by M − e, so no edge of L at u or
v is in M. Delete one L-edge at u if deg_L(u) = 2 and one at v if deg_L(v) = 2. If now u and v lie on the same path of L they are its two
ends; delete the L-edge at u on that path (u ≠ v, so there is one). Add e. At most 3 edges were deleted, none of them in M; u has degree ≤ 1
before adding e and lies in a different component from v (or is isolated), so the result is a linear forest containing M with
≥ 2 tau(H) + 3 − 3 + 1 = 2 tau(H) + 1 edges. Contradiction.

(a) G' is connected with n ≥ 2. If n = 2, G' = K_2 and BM⁻ holds trivially (tau = 0, one edge), and n = 3 is a path (tau = 0). So n ≥ 4 and
assume G' has a cut vertex c. Let D_1, …, D_r (r ≥ 2) be the components of G' − c. Choose one component D such that the M-partner c' of c
(if c is matched) is not in D; put G_2 = G'[D ∪ {c}], G_1 = G'[V(G') − D]. Both are connected, have ≥ 2 vertices and are smaller.
M_i := M ∩ E(G_i); every M-edge lies in G_1 or in G_2 (there are no edges between different D_j), and c is not covered by M_2.
H_i := G_i/M_i, tau_i := tau(H_i), w := π(c). Then H = H_1 ∪ H_2 with V(H_1) ∩ V(H_2) = {w} and no edges between H_1 − w and H_2 − w.
Every cycle of H lies in H_1 or in H_2, so the union of minimum FVSs of H_1 and H_2 is a FVS of H:
 (T1) tau(H) ≤ tau_1 + tau_2, and tau(H) ≤ tau_1 + tau_2 − 1 if w lies in a minimum FVS of H_1 and in a minimum FVS of H_2.
For a forest family we use: BM⁻ applies to each piece below (connected bipartite, ≥ 2 vertices, smaller); a piece with one vertex has
tau = 0 and contributes the empty forest. tau is additive over disjoint unions.

Case A: w is in no minimum FVS of H_2, i.e. (F1) tau(H_2 − w) = tau_2. Since c is not covered by M_2, H_2 − w = (G_2 − c)/M_2, the disjoint
union of C_j/M over the components C_j of G_2 − c. Take L_1 ⊇ M_1 in G_1 with ≥ 2 tau_1 + 1 edges and, for every C_j with ≥ 2 vertices,
L_{C_j} ⊇ M ∩ E(C_j) with ≥ 2 tau(C_j/M) + 1 edges. These forests are pairwise vertex-disjoint (C_j ⊆ V(G_2) − c is disjoint from V(G_1)),
so their union is a linear forest containing M with ≥ 2 tau_1 + 1 + 2 tau(H_2 − w) = 2(tau_1 + tau_2) + 1 ≥ 2 tau(H) + 1 edges (T1).

Case B1: w is in a minimum FVS of H_2 and in one of H_1. Then tau(H) ≤ tau_1 + tau_2 − 1 (T1). Take L_1 ⊇ M_1 in G_1 with ≥ 2tau_1 + 1
edges and L_2 ⊇ M_2 in G_2 with ≥ 2 tau_2 + 1 edges, and delete from L_2 its (at most 2) edges at c; none is in M_2. L_1 and the rest of
L_2 are vertex-disjoint except that c is untouched by the rest of L_2, so the union is a linear forest containing M with
≥ 2 tau_1 + 2 tau_2 ≥ 2 tau(H) + 2 edges.

Case B2: w is in a minimum FVS of H_2 but in none of H_1: tau(H_1 − w) = tau_1.
 * If c is not covered by M: H_1 − w = (G_1 − c)/M_1, and Case A with the roles of G_1, G_2 exchanged gives ≥ 2(tau_1 + tau_2) + 1 edges.
 * If cc' ∈ M (then cc' ∈ M_1 by the choice of D): put M_1' = M_1 − cc' and K = (G_1 − c)/M_1'. Removing the vertex π(c') from K gives
   (G_1 − c − c')/M_1' = H_1 − w, so tau(K) ≥ tau(H_1 − w) = tau_1 (F1). Let D'_j be the components of G_1 − c, with c' ∈ D'_1. Take
   L_2 ⊇ M_2 in G_2 with ≥ 2 tau_2 + 1 edges and, for every D'_j with ≥ 2 vertices, L_{D'_j} ⊇ M_1' ∩ E(D'_j) with ≥ 2 tau(D'_j/M) + 1
   edges; all these forests are pairwise vertex-disjoint. Delete one edge of L_2 at c if deg(c) = 2 (not an M-edge: c is not covered by
   M_2), delete one edge of L_{D'_1} at c' if deg(c') = 2 (not an M-edge: c' is not covered by M_1'), and add cc'. c and c' now have degree
   ≤ 2 and lie in different components before cc' is added, so the result is a linear forest containing M. Edge count: if |D'_1| ≥ 2,
   ≥ (2tau_2 + 1 − 1) + (2 tau(K) + #{j : |D'_j| ≥ 2}) − 1 + 1 ≥ 2 tau_2 + 2 tau_1 + 1; if D'_1 = {c'} (degree 0 in the forest, nothing
   deleted there), ≥ (2tau_2 + 1 − 1) + 2 tau(K) + 1 ≥ 2(tau_1 + tau_2) + 1. Either way ≥ 2 tau(H) + 1 by (T1).
In all cases (G', M) satisfies BM⁻, contradiction. Hence G' has no cut vertex. ∎

Corollary (e). PROVED. In a minimal counterexample every vertex of H lies in some minimum FVS of H.
Proof: every z ∈ V(H) is an end of the image of some non-M edge xy of G' (G' is 2-connected, so every vertex has a non-M edge); by (b)
tau(H − π(xy)) = tau(H) − 1 (the image of xy is not parallel to another edge unless deleting xy leaves H unchanged, which (b) excludes), and a
minimum FVS of H − π(xy) plus z is a minimum FVS of H containing z. (Direct proof also possible: if tau(H − π(x)) = tau(H) for an unmatched
x, the forests of the components of G' − x already have ≥ 2 tau(H) + 1 edges; for an M-edge e, the components of G' − V(e) plus e.)
Tested: adding (e) as a reduction removes no further pair (n ≤ 9), as the proof predicts.

Consequence. **Conjecture 40 (all connected graphs) ⇐ BM⁻ ⇐ BM⁻ for irreducible pairs (2-connected bipartite G', every non-M edge
tau-critical in the contraction, no M-edge whose un-contraction raises tau).** For M = ∅ the irreducible pairs are exactly the
2-connected tau-edge-critical bipartite graphs (the KV2/KV3 residual of R2). Irreducible pairs with M ≠ ∅ exist for every even and odd
n ≥ 4 (e.g. C_4 with one M-edge: H = K_3, margin 0), so the reductions do not eliminate M.

## Tests
* `nb_bmredchk` (exhaustive, all connected bipartite n ≤ 9, every matching, every cut vertex with the partition of the proof, every M-edge):
  checks the BM⁻-free inequalities used by the constructions — l_M ≥ l_{M−e} − 2; (T1); Case-A bound l_M(G') ≥ l(G_1,M_1) + Σ l(C_j);
  Case-B1 bound l(G_1) + l(G_2) − 2; Case-B2 bound — and the case decision (piece bounds ⇒ 2 tau(H) + 1). n = 9: 75,162 pairs, 95,262 cut
  instances (A 83,182 / B1 1,788 / B2 10,292): 0 failures. n ≤ 8: 0 failures. n = 10: see BOARD.
* Monotonicity F2 (tau(G'/(M−e)) ≥ tau(G'/M)): 0 failures, all pairs n ≤ 9 (`nb_bmred`).
* Irreducible pairs (`nb_bmred`): n = 4: 5 (4 with M ≠ ∅), n = 6: 27, n = 7: 18, n = 8: 148, n = 9: 394 (385 with M ≠ ∅) out of 75,162;
  min margin l_M − 2tau(H) − 1 over irreducible pairs: 0 (n even), 1 (n = 7, 9). The reduction leaves ~0.5% of the pairs at n = 9.

## Computer-assisted consequence (TESTED exhaustively; proof = Lemma BR + finite check)
**BM⁻ holds for every connected bipartite G' with n ≤ 13 and every matching M.** By Lemma BR it suffices that no irreducible pair with
n ≤ 13 violates BM⁻ (induction on n; within fixed n on (|E|, |M|)). `nb_bmirr` (geng -Cb, all matchings, irreducibility test (a)–(c),
exact l_M DP on the irreducible pairs):
| n | 2-conn. bip. graphs | pairs (G',M) | irreducible | irreducible, M ≠ ∅ | min margin | failures |
| ≤ 11 | 7,802 | 5,051,092 | 15,336 | 15,163 | 0 | 0 |
| 12 | 65,921 | 97,442,540 | 106,543 | 105,955 | 0 | 0 |
| 13 | 818,448 | 2,608,968,238 | 981,348 | 977,737 | 1 | 0 |
Cross-checks: (i) n ≤ 12 also directly, ALL matchings of ALL connected bipartite graphs (`nb_bmm`, 212,780 graphs / 200,624,484 matchings
at n = 12, 0 failures; shard 119, killed in R3, was rerun). (ii) independent pure-Python brute force `code/nb_bmred_xcheck.py` (own g6
parser, brute-force tau and l_M, own irreducibility test) reproduces the irreducible counts 5, 0, 27, 18, 148 for n = 4..8 and BM⁻ for all
pairs n ≤ 8. (iii) `nb_bmredchk` construction inequalities: n = 10 (844,826 pairs, 942,090 cut instances): 0 failures.
With Theorem SB: Conjecture 40 holds for every connected G with n + oct(G) ≤ 13 (G' = Sp(G,O) has n + oct vertices).
