# hamlayer — closure / lifting lemmas for the class C_m (balanced bipartite, f = m + 1) — all PROVED

Author: R2 "hamiltonicity-layer". C_m := bipartite graphs with classes X, Y, |X| = |Y| = m, having no induced forest on
m + 2 vertices (f = m + 1); C_1 := {K_2}. Known inputs (p2_bipartite_counterexample_shape.md, X4): for G in C_m, m >= 2:
any two vertices of one class have >= 2 common neighbours; G has a perfect matching; C_m is closed under adding X–Y edges.
TESTED: every statement below was checked on ALL graphs of C_m for m <= 7 (2, 8, 46, 775, 48,327 graphs for m = 3..7;
1,719,048 edges at m = 7), 0 failures (code/hamlayer/hamlayer_checkV.cpp; lists code/hamlayer/all_m*.txt).

## Lemma V (bypass closure) — PROVED
Let G in C_m, m >= 2, and xy an edge (x in X, y in Y). Let
   G'' := G − x − y + { x'y' : x' in N(y) − x, y' in N(x) − y }.
Then G'' has no induced forest on m + 1 vertices, i.e. G'' in C_{m−1}.

Proof. Let F'' ⊆ V(G'') induce a forest in G'' with |F''| = m + 1. G − x − y ⊆ G'', so F'' induces a forest in G.
F'' + x has m + 2 vertices, so G[F'' + x] has a cycle; it passes through x; so x has two neighbours y_1, y_2 in F''
(both in N(x) − y). Likewise y has two neighbours x_1, x_2 in F'' (in N(y) − x). All four pairs x_i y_j are edges of G'', so
x_1 y_1 x_2 y_2 is a 4-cycle of G''[F'']: contradiction. ∎
(f(G'') >= m is trivial for m >= 2, so f(G'') = m exactly.)

Remark (why V alone does not give Theorem H by induction). A Hamiltonian path of G'' lifts to G (replace x'y' by x'yxy')
only if it uses exactly one edge of the biclique K(N(y) − x, N(x) − y), all other edges being real. With a single
added edge the lift is automatic (Lemma C), but a single added edge does not always keep the class: TESTED, for m = 5, 6, 7
there are 1, 1, 4 edge-minimal graphs in C_m (e.g. I?BfEqw]? , K??FeW{{EWF_ , M???FB_}FoZon_^_?) in which for EVERY edge xy
and EVERY pair (x', y') the graph G − x − y + x'y' has an induced forest on m + 1 vertices (code hamlayer_virt.cpp).

## Lemma C (contraction and lifting) — PROVED
Let G be bipartite with perfect matching M, xy an edge not in M, x' = M(y), y' = M(x), and
G_c := G − x − y + x'y', M_c := M − {xy', x'y} + {x'y'} (a perfect matching of G_c).
(1) Every Hamiltonian path/cycle (more generally every system of k vertex-disjoint paths covering V(G_c)) of G_c containing
    M_c lifts to one of G containing M: replace the edge x'y' by the path x' y x y'.
(2) Hence if G_c in C_{m−1} and every perfect matching of every graph in C_{m−1} lies in a Hamiltonian cycle, then M lies in
    a Hamiltonian cycle of G.
(3) In digraph language (D_M: vertices = M-edges, arc i -> j iff y_i ~ x_j): G_c is the contraction of the arc
    (x'y) -> (xy'), and pc(D_M) <= pc(D_{M_c}).
Proof. x'y, yx, xy' are edges of G; the replaced path uses the M-edges x'y and xy'. ∎

## Lemma D2 (degree-2 vertices are reducible) — PROVED
Let G in C_m, m >= 2, and let y be a vertex of degree 2 with neighbours x, x'. Then
(1) x and x' are adjacent to every vertex of the class of y;
(2) G* := G − x' − y is in C_{m−1};
(3) every Hamiltonian path of G* extends to a Hamiltonian path of G.
Hence a non-traceable graph of minimum order in the union of the C_m has minimum degree >= 3.

Proof. (1) Any other y'' of the class of y has >= 2 common neighbours with y, and N(y) = {x, x'}. (2) If F* induces a
forest of G* on m + 1 vertices, then in G[F* + y] the vertex y has at most one neighbour (x; x' is deleted), so F* + y
induces a forest on m + 2 vertices of G: contradiction. (3) Let Q be a Hamiltonian path of G* (2(m−1) >= 2 vertices) and
b a neighbour of x on Q. Replace the edge xb of Q by the path x y x' b; x'b is an edge by (1). ∎

## Lemma GP (good pairs) — PROVED
Call an edge xy of G in C_m GOOD if G − x − y in C_{m−1} (equivalently: no minimum feedback vertex set of G contains both
x and y; equivalently every induced forest on m + 1 vertices meets {x, y}).
If xy is good and G − x − y has a Hamiltonian path from some x_1 in N(y) − x to some y_1 in N(x) − y, then G has a
Hamiltonian cycle through xy. (Trivial: close the path by x_1 y x y_1.)
TESTED obstruction: good edges need not exist. Graphs of C_m with NO good edge: 0, 1, 2, 18, 380 for m = 3..7 (among
edge-minimal graphs: 0, 1, 1, 12, 94; the smallest is the cube Q_3 = K_{4,4} minus a perfect matching). So induction on m by
deleting an adjacent pair inside the class is impossible in general (code hamlayer_pairs.cpp).

## Lemma S (scattering form for matching-forced covers) — PROVED
Let G be bipartite with perfect matching M (|M| = m), D = D_M, and suppose "pc(D') <= f(B(D')) − |V(D')|" (statement Q*)
holds for all proper induced subdigraphs D' of D. If some nonempty W ⊆ V(D) has pc(D − W) >= pc(D) + |W|, then Q* holds for D.
Proof. G' := G minus the 2|W| vertices of the M-edges in W is B(D − W), so
f(G) >= f(G') >= (m − |W|) + pc(D − W) >= m + pc(D). ∎
