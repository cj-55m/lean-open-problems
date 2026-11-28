# nb_exchange_inequality — the exchange inequality of a minimum FVS in a GENERAL graph (non-bipartite analogue of Lemma N / HPF)

Author: R3 agent "nonbipartite-KB-bridge" (2026-11-27). Code: `code/nb_exch.cpp`.

Setting: G any graph, T a MINIMUM feedback vertex set, F = G − T (a forest). For S ⊆ V(F) put
 c(S)  := { t ∈ T : |N_F(t) − S| ≤ 1 },   c₀(S) := { t ∈ T : N_F(t) ⊆ S } ⊆ c(S).
For t ∈ c(S) − c₀(S) let κ(t) be the component of F − S containing the unique neighbour of t in F − S.
K_S := the graph on c(S) ∪ {components of F − S} with edges: the edges of G[c(S)], and t κ(t) for t ∈ c(S) − c₀(S).

## Lemma EX. PROVED.
(i) For T'' ⊆ c(S):  G[(V(F) − S) ∪ T''] is a forest  ⇔  K_S − (c(S) − T'') is a forest.
(ii) (exact form) Let τ_K(S) be the minimum number of vertices of c(S) whose deletion makes K_S acyclic. Then |c(S)| ≤ |S| + τ_K(S).
(iii) (F-free forms)  α(G[c(S)]) ≤ |S|, equivalently |c(S)| ≤ |S| + vc(G[c(S)])  (vc = vertex cover number);
      f(G[c₀(S)]) ≤ |S|, equivalently |c₀(S)| ≤ |S| + tau(G[c₀(S)]).
(iv) (bipartite case) If G is bipartite and c(S) is replaced by c(S) ∩ X (one colour class), then c(S) ∩ X is independent and (iii) is
     Lemma N / HPF of `konig_decoupling.md`: #{t ∈ T ∩ X : |N_F(t) − S| ≤ 1} ≤ |S|.

Proof. (i) W := G[(V(F) − S) ∪ T'']. Each component of F − S is a tree, and each t ∈ T'' sends at most one edge into F − S. Contract every
component of F − S to a single vertex: contracting a connected acyclic subgraph does not change the cycle rank and creates no loops; it
creates no parallel edges either, because a t ∈ T'' has at most one edge to F − S and two distinct components of F − S are not adjacent.
The contracted graph is exactly K_S − (c(S) − T''). So W is acyclic iff K_S − (c(S) − T'') is.
(ii) Take D ⊆ c(S), |D| = τ_K(S), with K_S − D acyclic, T'' := c(S) − D. By (i), G − ((T − T'') ∪ S) = W is a forest, so (T − T'') ∪ S is a
feedback vertex set and |T| − |T''| + |S| ≥ |T|, i.e. |c(S)| − τ_K(S) = |T''| ≤ |S|.
(iii) If I ⊆ c(S) is independent in G, then K_S − (c(S) − I) is a disjoint union of stars (centres: components of F − S) and isolated
vertices, hence a forest, so τ_K(S) ≤ |c(S)| − α(G[c(S)]) = vc(G[c(S)]) and (ii) gives α(G[c(S)]) ≤ |S|. If J ⊆ c₀(S) induces a forest in
G, then the vertices of J have no neighbour in F − S, so K_S restricted to J ∪ components is G[J] plus isolated vertices; apply (i) and
minimality as in (ii): |J| ≤ |S|.
(iv) a colour class is independent. ∎

Remark (what cannot be improved). In (iii) the loss term vc(G[c(S)]) can NOT be replaced by the matching number, the feedback vertex
number, or the odd-cycle-transversal number of G[c(S)] (computed maxima of |c(S)| − |S| − g(G[c(S)]) over all connected graphs, all minimum
FVS T and all S ⊆ V(F), n ≤ 8: g = ν: 2 (first failure n = 5, `D~{` = K_5, T = 3 clique vertices, S = one vertex of F);
g = tau: 2 (first failure n = 5, `DT{`); g = oct: 2 (n = 5); g = vc: 0; g = number of edges of G[c(S)]: 0; g = τ_K: 0).
So "T' need not be independent" costs a vertex cover of G[T'], not an odd cycle transversal: the Hall-type hypothesis available for a
set-system formulation of the non-bipartite case is

  HP-nb :  for every S ⊆ B:  α(H[c(S)]) ≤ |S|,   c(S) = {t : |A_t − S| ≤ 1},  A_t = N_F(t),  H = G[T].

## Tests.
`nb_exch` on ALL connected graphs with n = 5, 6, 7, 8 (n = 8: 11,094 graphs with tau ≥ 1, 64,091 pairs (G, T), 2,444,304 triples (G, T, S)):
(iii) α(G[c(S)]) ≤ |S| and f(G[c₀(S)]) ≤ |S|: 0 failures; (ii): max of |c(S)| − |S| − τ_K(S) is 0 (attained); the maxima quoted in the Remark.
