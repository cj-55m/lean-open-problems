REFEREE: gap — (R1 referee 2) Statement is TRUE and items (1), (2) P0-P4 and the second ⟺ of (3) are correct and machine-confirmed (all connected graphs n <= 9, connected bipartite n = 10, disconnected balanced bipartite n <= 10: 0 failures). The gap is only in the first ⟺ of (3), direction ⇐: from 'balanced, f = m+1, not traceable' the proof only gets a violation with p >= 2, not a violating graph with p = 2 exactly. PATCH (fills the gap): if p >= 3 take a minimum path cover; balance gives #XX-paths = #YY-paths, so two different paths have ends x in X and y in Y (an XX and a YY path, or two XY paths); x,y are non-adjacent by minimality; G+xy is still balanced with f = m+1 by (P4), and p(G+xy) = p-1 exactly (merge the two paths; one added edge lowers p by at most 1). Repeat until p = 2. With this patch the lemma is correct.

REFEREE: gap — (R1 referee 1) Parts (1), (2) P0-P4 and the second equivalence of (3) are correct as written (re-checked by hand; P0-P4 and X4 re-tested by an independent script on all balanced bipartite graphs with f = m+1, m <= 5). The gap is the direction "some balanced f = m+1 graph is non-traceable => some bipartite graph with p = 2 violates the conjecture" in (3): the written proof only shows that such a graph violates the conjecture, not that a violator with p EXACTLY 2 exists (p <= 2 for this class is the open Claim T). REPAIR (short, verified by hand): add the missing X-Y edges one at a time until K_{m,m}; by (P4) every intermediate graph is balanced with f = m+1; p(G+e) >= p(G) - 1 (delete e from a cover of G+e) and p(K_{m,m}) = 1, so some intermediate graph has p = 2, and by (1) it violates the conjecture. With this sentence added the lemma is PROVED.

# Lemma (exact shape of a bipartite counterexample with p = 2; reduction to edge-minimal graphs)

Status: PROVED (elementary). TESTED: consistent with the exhaustive data (all connected graphs n <= 10; all connected
bipartite graphs with min degree >= 2 on n <= 13, n = 14 in progress — see BOARD "R1 counterexample"): every balanced bipartite
graph with f = m+1 found there is traceable. Author: R1 "counterexample" agent.

Notation: f = max order of an induced forest, p = path cover number, slack = 2f − b − p − 1. G connected bipartite with
classes X, Y, n = |X| + |Y| >= 2 (so b = n and the conjecture reads n + p + 1 <= 2f).

## Statement
(1) Let p(G) = 2. Then G violates the conjecture iff |X| = |Y| =: m and f(G) = m + 1.
(2) Let |X| = |Y| = m >= 2 and f(G) = m + 1 (G not assumed connected a priori). Then
    (P0) G is connected;
    (P1) any two vertices in the same class have at least two common neighbours (so diam G <= 3, and a vertex of
         degree 2 has both neighbours adjacent to its whole class);
    (P2) α(G) = m, hence G has a perfect matching (König);
    (P3) c(G − S) <= |S| + 1 for every S ⊆ V (scattering number <= 1): such a G is never "scattering-reducible";
    (P4) f(G + e) = m + 1 for every non-edge e between X and Y (the class is closed under adding X–Y edges).
(3) (Reduction to edge-minimal graphs.) Call a balanced bipartite graph H on X ∪ Y *f-minimal* if f(H) = m + 1 and
    f(H − e) >= m + 2 for every edge e. Then:
        some bipartite graph with p = 2 violates the conjecture
        ⟺ some bipartite graph with |X| = |Y| = m, f = m+1 is not traceable
        ⟺ some f-minimal graph is not traceable.
    Moreover by monotonicity an f-minimal subgraph of a given G with f(G) = m+1 is obtained by ONE pass over the edges
    in any order (delete e iff f stays m + 1).

## Proof
(1) X ∪ {y} and Y ∪ {x} induce a star plus isolated vertices, so f >= max(|X|,|Y|) + 1. If |X| ≠ |Y| then
2f >= 2 max + 2 >= (n + 1) + 2 = n + p + 1: no violation. If |X| = |Y| = m then 2f >= n + 2 and the conjecture asks
2f >= n + 3, so it fails iff f = m + 1.
(2) (P0) Suppose G is disconnected. If some component is a single vertex v, say v ∈ X, then Y ∪ {v, x} for any other
x ∈ X (m >= 2) induces a star plus isolated vertices: f >= m + 2. Otherwise there are two components C_1, C_2 with an
edge each; with X_i, Y_i their classes, take the larger class of every component plus one further vertex in each of
C_1, C_2: an induced forest of order >= Σ max(|X_i|,|Y_i|) + 2 >= m + 2. Contradiction.
(P1) For y ≠ y' in Y the set X ∪ {y, y'} has m + 2 vertices, so it contains a cycle; X is independent and y ≁ y', so the
cycle is y x y' x' y: two common neighbours. Symmetric for X.
(P2) If I is independent and I ≠ V, I ∪ {v} is a forest for v ∉ I, so α + 1 <= f = m + 1; and α >= m.
(P3) The scattering bound (Lean `scattering_bound` in the merged R1 file; valid for connected G, n >= 2):
c(G − S) + b + 1 <= 2f + |S|, i.e. c(G − S) + 2m + 1 <= 2m + 2 + |S|.
(P4) Adding an X–Y edge keeps G bipartite with the same classes and cannot create an induced forest (an induced
forest of G + e is an induced forest of G unless it contains e, and removing e from it leaves a forest of G on the
same vertex set). So f(G + e) <= f(G) = m + 1, and f(G + e) >= m + 1 by (1).
(3) First ⟺: by (1), a p = 2 violation is balanced with f = m + 1 and non-traceable. Conversely if |X| = |Y| = m,
f = m + 1 and p >= 2, then n + p + 1 >= 2m + 3 > 2f (G is connected by (P0)). Second ⟺: "⇐" trivial. "⇒": delete edges of G
one at a time as long as f stays m + 1; the result H is f-minimal, spans V(G), and a Hamiltonian path of H would be one
of G. One pass suffices: if deleting e raises f in the current graph, it still does after deleting further edges
(the forest witnessing f >= m + 2 stays a forest). ∎

## Use
* This is the complete first layer of H1: "balanced bipartite, no induced forest on m + 2 vertices ⟹ Hamiltonian path".
  Incidence graphs of biplanes are in the class (checked: the (7,4,2) and (11,5,2) biplanes have f = m + 1), so the
  class contains graphs of degree ~ sqrt(2m): no Dirac/Moon–Moser/Chvátal-type degree condition can prove it.
* `code/cx_minimal.cpp` samples random f-minimal graphs (start K_{m,m}, random deletion order) and computes p exactly:
  m = 7: 10542 samples, m = 8: 2168, m = 9: 489, m = 10: 130, m = 11: 28, m = 12: 5 — all traceable (TESTED, sampling).
