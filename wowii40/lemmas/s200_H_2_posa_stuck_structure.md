# s200_H_2 — Pósa rotation–extension in the class C_m: structure of a stuck configuration, the case |N(R)| = |R| + 1, tests, one refutation

Author: swarm200 job `w40_H_2` (second agent on Theorem H), 2026-11-28. Work dir (all code, outputs): `attempts/swarm200/w40_H_2/`
(`h2_run.sh` reproduces every computational claim; sources `h2_posa.cpp`, `h2_rule2.cpp`, `h2_lemF.cpp`, `h2_tight.py`).

**Theorem H is NOT proved here.** Status of every item: PROVED / PROVED (conditional) / TESTED / CONJECTURED / REFUTED.

Notation. C_m = bipartite graphs with classes of size m and no induced forest on m + 2 vertices (f = m + 1), m >= 2.
Known (p2_bipartite_counterexample_shape.md): G in C_m is connected, any two vertices of one class have >= 2 common neighbours.
"Laceable" = a Hamiltonian path between every pair of vertices of different classes. L(k) := "every graph of C_k is laceable"
(TESTED exhaustively by R2 hamiltonicity-layer for k <= 7; open in general).

## 0. Definitions (rotation with a fixed start)

Let G be a bipartite graph, P = p_0 p_1 … p_k a path, v = p_0. A *rotation* of a path Q = q_0 … q_k (q_0 = v) with end q_k uses an edge
q_k q_i, 0 <= i <= k − 2, and produces Q' = q_0 … q_i q_k q_{k−1} … q_{i+1} (same vertex set, same start, new end q_{i+1}; the edge q_i q_{i+1}
is removed, q_i q_k is added). Let 𝒫 = 𝒫(P) be the set of paths reachable from P by rotations, R the set of their ends, A := N(R).
(v, P) is *stuck* if V(P) != V(G) and no vertex of R has a neighbour outside V(P). A longest path starting at v, if not Hamiltonian, is stuck.
All paths of 𝒫 have k + 1 vertices and start at v, so R lies in one colour class; call it X, the other Y. Put ρ := |R|, j := |A| − |R|,
e := p_k, W := V(G) − V(P). succ_Q / pred_Q refer to the order of Q from v.

## 1. Lemma PS (segment structure of a stuck configuration) — PROVED (any bipartite G)

Let (v, P) be stuck. Then
(a) (invariant) every Q in 𝒫 contains every edge of P that has no end in R;
(b) (Pósa) A ⊆ V(P), v ∉ R, and every a in A has a P-neighbour in R; every P-neighbour of a vertex of R is in A;
(c) the P-edges with an end in R form a linear forest L on R ∪ A with exactly 2ρ − 1 edges and exactly **j + 1 components** ("segments")
    S_0, …, S_j (in the order of P). Each segment is a subpath of P alternating A, R, A, …; all start in A; S_0, …, S_{j−1} end in A and
    S_j ends at e. In particular 0 <= j <= ρ − 1 (this is Pósa's |N(R)| <= 2|R| − 1);
(d) (rigid stretches) for 1 <= i <= j let b_i := last vertex of S_{i−1}, c_i := first vertex of S_i, D_i := the subpath of P from b_i to c_i
    (it has >= 3 vertices, its interior avoids R ∪ A), and D_0 := the subpath from v to a* := first vertex of S_0. Every Q in 𝒫 contains all
    D_i as subpaths, starts with D_0, and all its other edges join R to A. So Q is a Hamiltonian path, from a* to a vertex of R and
    through the j "virtual edges" b_i c_i, of the graph G[R ∪ A] + {b_1c_1, …, b_jc_j};
(e) (closure) if Q in 𝒫 ends at r and a in N(r), a != pred_Q(r), then succ_Q(a) in R. Hence r is adjacent to no vertex of A whose
    Q-successor lies outside R: writing ε_i(Q) in {b_i, c_i} for the end of D_i met first by Q ("entry end"), **r is not adjacent to
    ε_1(Q), …, ε_j(Q)**. For every i >= 1 both orientations of D_i occur in 𝒫 (the P-neighbour of b_i in R is adjacent to b_i, so it only
    ends paths traversing D_i from c_i to b_i);
(f) if G is balanced (|X| = |Y| = m) then W ∩ Y != ∅, W ∩ Y ⊆ Y − A, and |X − R| = |Y − A| + j.

Proof. (a) A rotation removes one edge, and one end of it is the new end of the path, a vertex of R. By induction along rotations
E(P) − E(Q) consists of edges with an end in R.
(b) Let a ~ r, r in R, Q in 𝒫 with end r. Stuck gives a in V(P). v is never an end: the new end q_{i+1} has index >= 1 in Q, and v keeps
index 0. Suppose no P-neighbour of a is in R. Then by (a) all P-edges at a are in Q, so the Q-neighbours of a are exactly its P-neighbours
(if a = v, Q starts at a and its only Q-neighbour is p_1). None of them is r, so a = q_i with i <= k − 2 and the rotation with the edge r a
is allowed; its new end q_{i+1} is a P-neighbour of a, hence in R: contradiction. The last statement is trivial (P-neighbours are neighbours).
(c) R is independent (one colour class), e has one P-edge and every other vertex of R two (v ∉ R); all of them end in A by (b). So L has
2ρ − 1 edges on ρ + |A| vertices, is a subgraph of the path P, and has (ρ + |A|) − (2ρ − 1) = j + 1 components. A component is a subpath
of P; it cannot end at a vertex r != e of R because both P-edges of r belong to L; by (b) every vertex of A has an L-edge, so there are no
trivial components and a component alternates. Every segment contains a vertex of R, so j + 1 <= ρ.
(d) The edges of P outside L have no end in R; apply (a). b_i, c_i are in Y and distinct, non-consecutive on P, so D_i has an interior
vertex. A vertex of R has both its Q-edges (one for the end) in G[R, A]; every vertex of A interior to a segment has both P-edges in L,
so its Q-edges are edges to R or … precisely: the Q-edges not in E(P) − E(L) join the end of some path of 𝒫 to one of its neighbours, i.e.
R to A, and the Q-edges of E(L) join R to A.
(e) a in V(P) by stuckness and a != pred_Q(r), so the rotation is allowed and its new end is succ_Q(a). If Q enters D_i at ε_i(Q) then
succ_Q(ε_i(Q)) is an interior vertex of D_i, not in R. The P-neighbour r' of b_i in S_{i−1} is in R and adjacent to b_i, so a path of 𝒫
ending at r' has b_i as exit end of D_i; P itself has b_i as entry end.
(f) If |V(P)| is even, P and hence W is balanced and nonempty. If it is odd, v and e are in X, P has one more X-vertex, so W has one more
Y-vertex. A ⊆ V(P). |X − R| = m − ρ, |Y − A| = m − ρ − j. ∎

TESTED: `h2_rule2` asserts "number of segments = j + 1" on every stuck closure class it meets (m = 4, 5 all connected balanced bipartite graphs
of min degree >= 2: 220 and 24,650 classes; `h2_lemF`: 1,263,637 stuck classes in random bipartite graphs up to 14 + 10 vertices): `segbad = 0`.

## 2. Lemma T (class inheritance below a Pósa set) — PROVED

Let G in C_m, ∅ != R ⊊ X, A = N(R), j = |A| − |R|, and X' := X − R, Y' := Y − A.
(1) j >= 1 (this is the Lovász condition |N(S)| >= |S| + 1 of konig_decoupling Lemma N, restated).
(2) For x' in X' and B ⊆ A: if G[R ∪ B ∪ {x'}] is a forest then |B| <= j; if G[R ∪ B] is a forest then |B| <= j + 1.
(3) If B ⊆ A, |B| = j, and the vertices of B have pairwise disjoint neighbourhoods in R (always true for j = 1), then
    G_B := G[X' ∪ Y' ∪ B] is balanced with classes of size m' = m − |R| and has no induced forest on m' + 2 vertices; so G_B in C_{m'}
    when m' >= 2.

Proof. R ∪ Y' is independent and no vertex of Y' has a neighbour in R. (2) G[R ∪ B ∪ {x'} ∪ Y'] is G[R ∪ B ∪ {x'}] plus vertices whose only
possible neighbour in the set is x' (leaves or isolated vertices), hence a forest on |R| + |B| + 1 + (m − |R| − j) <= m + 1 vertices; same
without x'. (1) With B = {a}, any a in A, any x' in X': G[R ∪ {a, x'}] is a star at a, so 1 <= j. (3) |X'| = m − |R| = |Y'| + j. Let F ⊆ V(G_B)
induce a forest. In G[F ∪ R] every vertex of R has at most one neighbour (its neighbours lie in A, of which only B is present, and the
R-neighbourhoods of B are disjoint), so G[F ∪ R] is a forest and |F| + |R| <= m + 1. ∎

TESTED (`h2_tight.py`, all R in both classes, j <= 2): C_4: 296 pairs (R, B), C_5: 2,568 pairs, 0 violations; min j = 1 (out_tight.txt; C_6 in
out_tight_m6.txt).

## 3. Theorem J1 (a stuck configuration with j = 1 is reducible) — PROVED, conditional on L(m − |R|)

Let G in C_m and (v, P) stuck with |N(R)| = |R| + 1. Then m' := m − |R| >= 2, G_{b_1} = G[(X − R) ∪ (Y − A) ∪ {b_1}] is in C_{m'}, and
**if G_{b_1} has a Hamiltonian path from x_c to b_1, where x_c := pred_P(c_1) (in particular if L(m') holds), then G has a Hamiltonian path**
(from e to a*).

Proof. By Lemma PS(f), |X − R| = |Y − A| + 1 >= 2, so m' >= 2, and Lemma T(3) gives G_{b_1} in C_{m'}. By PS(c),(d): R ∪ A is the disjoint
union of V(S_0) and V(S_1), S_0 = a* … r b_1 with r in R, S_1 = c_1 … e, and x_c is an interior vertex of D_1, so x_c in X − R, x_c ~ c_1.
Let Π be a Hamiltonian path of G_{b_1} from x_c to b_1. Then
    (S_1 reversed: e … c_1) · c_1 x_c · Π · b_1 r · (S_0 − b_1 reversed: r … a*)
is a path of G; it covers V(S_1) ∪ V(G_{b_1}) ∪ (V(S_0) − b_1) = V(G). ∎

Corollary J1' (PROVED, conditional). Let m be minimal such that C_m contains a non-traceable graph G, and assume L(k) for all k < m
(computer-verified for k <= 7, so unconditional for m = 8). Then every stuck configuration of G — in particular the rotation closure of every
longest path, from either end — has **|N(R)| >= |R| + 2, hence |R| >= 3, at least 3 segments and two rigid stretches**.
(j = 0 is excluded by Lemma T(1), j = 1 by Theorem J1, and j <= |R| − 1.)

Corollary J1-pair (PROVED; the constraints a j = 1 stuck configuration in C_m must satisfy, for an unconditional attack).
Let G in C_m, (v, P) stuck, j = 1, X' = X − R. Then |X'| >= 2 and
(i) for every 3-set B ⊆ A, G[R ∪ B] contains a cycle;
(ii) for every pair a != a' in A and every x' in X': |N(a) ∩ N(a') ∩ (R ∪ {x'})| >= 2;
(iii) hence any two vertices of A have a common neighbour in R, and a pair with at most one common neighbour in R is complete to X'.
Proof. |X'| = |Y − A| + 1 >= 2 by PS(f). (i), (ii) are Lemma T(2) with j = 1 (|B| = 3 resp. |B| = 2 with x'), using that G[R ∪ {a, a'} ∪ {x'}]
is bipartite with one side {a, a'}, so it has a cycle iff a, a' have two common neighbours. (iii) apply (ii) to two distinct x', x'' in X'. ∎
(With PS(e) — every end r of a path of 𝒫 is non-adjacent to its entry end ε_1 — this is the full list of local constraints used so far; a proof
of Rule Φ for j = 1 must derive a contradiction from (i)–(iii) together with the rotation closure.)

Where the method stops. For j >= 2 the same gluing needs (i) B = {b_1, …, b_j} with pairwise disjoint R-neighbourhoods (not guaranteed) and
(ii) a spanning system of j disjoint paths of G_B with prescribed end pairs (N(c_i) ∩ X', b_i) — a linkage property, not laceability.
Even for j = 1 the hypothesis is laceability (both ends prescribed), while a rotation argument with a fixed start only returns
"Hamiltonian path from v": the induction does not close. This is the "merged piece must remember two ends" obstruction of STATE §5 again.

## 4. Statement PE and Rule Φ — TESTED / CONJECTURED

**PE (CONJECTURED).** In G in C_m no pair (v, P) is stuck: every non-Hamiltonian path can be extended at its far end after rotations with the
start fixed. PE ⟹ Theorem H in the strong form "a Hamiltonian path from every vertex, found greedily".
TESTED (`h2_posa`): exhaustive over ALL maximal non-Hamiltonian paths from ALL starts for all of C_3..C_6 (2, 8, 46, 775 graphs;
16 / 1,252 / 131,324 / 35,975,026 paths) and for the 589 edge-minimal graphs of C_7 (183,766,368 paths); 500 random maximal paths per
graph for all 48,327 graphs of C_7 (13,200,229 non-Hamiltonian paths). 0 stuck. Files out_posa_m3_6.txt (m <= 5 rerun; m = 6 in
out_posa_m6.txt), out_posa_m7min_0*.txt, out_posa_m7rnd500_0*.txt.
(PE is false as soon as f = m + 2: 24,650 stuck classes among the 1,037 connected 5 + 5 graphs of min degree >= 2, all in graphs with f >= m + 2.)

**Rule Φ (CONJECTURED; it is "PE with a local certificate").** In every stuck configuration of a connected balanced bipartite graph there is an
induced forest of the form R ∪ (Y − A) ∪ B ∪ Z, B ⊆ A, Z ⊆ X − R, |Z| <= 1, on m + 2 vertices; i.e.
    φ >= j + 2   or   z_1 >= j + 1,
φ := max{|B| : G[R ∪ B] forest}, z_1 := max over x' in X − R of max{|B| : G[R ∪ B ∪ x'] forest}. By Lemma T(2), Rule Φ ⟹ PE ⟹ Theorem H.
For j = 0 Rule Φ is Lemma T(1). TESTED (`h2_rule2`, one representative per closure class): all connected balanced bipartite graphs with
min degree >= 2 for m = 4 (41 graphs, 220 classes), m = 5 (1,037 graphs, 24,650 classes; j <= 1) and a 5/300 sample for m = 6
(673 graphs, 79,420 classes; j <= 1; `h2_run.sh rule`, out_rule2_m*.txt) plus a 5/400 sample with the older tool `h2_rule`
(1,028 graphs, 107,030 classes, j <= 2; `h2_run.sh rule1`, out_rule_m6_*.txt): 0 failures; φ >= j + 1 in all of them.

## 5. REFUTED: "Lemma F" (the canonical forest) — do not retry

Natural candidate: B(Q) := the last A-vertex of every segment of Q (the entry ends ε_i(Q) and pred_Q(end)), j + 1 vertices, each
non-adjacent to the end of Q by PS(e); claim "G[R ∪ B(Q)] is a forest for every Q in 𝒫" (it would give a canonical forest on m + 1 vertices
that only needs one more vertex). TRUE on every stuck class of the m = 4, 5 lists and the m = 6 sample above (column allB of `h2_rule2`),
but **FALSE in general**: `h2_lemF` finds 268 violating paths among 275,334 stuck classes of random 8 + 8 graphs (first with j = 1:
Q = 10 5 9 7 12 6 13 4 8 1, R = {1,4,5,7}, N(1) = {8,10}, N(4) = {8,13}, N(5) = {8,9,10,12}, N(7) = {8,9,12}; B(Q) = {12, 8} and
5 − 8 − 7 − 12 − 5 is a 4-cycle). The companion choice "first A-vertex of every segment" already fails at m = 5 (288 classes).
So no choice of B depending only on the segment order of one path Q works; B must depend on the adjacency inside G[R ∪ A].

## 6. Summary

PROVED: Lemma PS; Lemma T; Corollary J1-pair; Theorem J1 and Corollary J1' (conditional on laceability of smaller class members; unconditional for a
hypothetical non-traceable member of C_8). TESTED: PE (m <= 6 exhaustive, m = 7 partly exhaustive + sampled), Rule Φ (m <= 5 exhaustive, m = 6
sampled). REFUTED: Lemma F. OPEN: PE, Rule Φ, Theorem H.
Most promising next step: prove Rule Φ for j = 1 (two segments, one stretch D_1): by Lemma T(2) a counterexample has every pair of A sharing
>= 2 neighbours in R + x' for every x' in X − R and no end adjacent to its entry end; and replace L(m') in Theorem J1 by the statement that is
actually inductive, namely "Hamiltonian path from a prescribed vertex to a prescribed neighbour-set" (the form needed to glue at c_1).
