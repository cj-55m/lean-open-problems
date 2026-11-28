REFEREE NOTE (R2 referee 1): correct — with one repair in the proof of scat = 1, Case 1. The sentence "every vertex outside S of {hubs, free, y_i, c_4..c_r} is adjacent to s or equal to s" is false for the other hub s' (hubs are non-adjacent). Repair: if s' is outside S and some vertex of {x_1, x_2, y_1, y_2, y_3, c_4..c_r} is outside S, that vertex is a common neighbour of s and s', so s' lies in K and the argument goes through; otherwise all of x_1, x_2, y_1, y_2, y_3, c_4..c_r are in S, so |S| >= r + 2 >= 6 while G - S has at most 3 components (s, s', the rest of {c_1, c_2, c_3}), giving c(G-S) - |S| <= -3. CX2.0 needs Gamma nonempty (used in the proof; for the empty graph the statement fails). Independently recomputed by me from the definition for r = 4, 5, 6: f = 7, b = 9, p = 2, scat = 1, 2-connected (code/referee1_r2/cx2ref.py).

# Lemma CX2 — an infinite family of residual-domain graphs with slack exactly 2 (and the hub criterion)

Author: R2 agent "counterexample-domain". Status: **PROVED** (hand proof below) and machine-checked for r = 4..9
(`code/cx2_hubfam.py` + `code/cx2_eval`; G_4, G_5, G_6 also re-verified by the independent Python implementations
`code/verify_py.py` (f, b, p) and `code/cx2_verify_scat.py` (scat, 2-connectivity), output in `code/cx2_verify/fam_*.out`).

Notation: f, b, p as usual; scat(G) = max over S ⊊ V (S = ∅ allowed) of c(G−S) − |S|; slack = 2f − b − p − 1;
"domain" = 2-connected and p > scat (the hypotheses common to H1 and H2 of the merged R1 file).

## Why it matters
* The residual domain is NOT a region where the conjecture has growing room: for every n >= 11 it contains a graph with
  slack exactly 2 (best possible as far as anybody has found: no domain graph with slack <= 1 is known, see BOARD "R2 counterexample-domain").
* Any proof of H2 must be tight to within 2 on an explicit infinite family; in particular no argument that loses 3 can work.
* The same construction with more pendants gives p − scat = 2, 3 with slack 3, 4 (TESTED, see the end), which REFUTES the
  R1 guess "slack >= 2(p − scat)".

## Lemma CX2.0 (hub criterion) — PROVED
Let Γ be a graph, A ⊆ V(Γ), h >= 1. Let G = G(Γ, A, h) consist of Γ, h new vertices s_1..s_h ("hubs") and h new vertices
x_1..x_h ("free"), with every x_j adjacent to every hub and to nothing else, and every a ∈ A adjacent to every hub.
Then G has a Hamiltonian path iff Γ has a Hamiltonian path with at least one end in A.

Proof. (⇐) Let Q = a ... z be a Hamiltonian path of Γ with a ∈ A. Then x_1 s_1 x_2 s_2 ... x_h s_h a ... z is a
Hamiltonian path of G. (⇒) Let P be a Hamiltonian path of G. Every free vertex has all its P-neighbours among the hubs.
The hubs have 2h "slots" (P-degree <= 2 each). If no free vertex is an end of P, the free vertices use 2h slots, so every
P-edge at a hub goes to a free vertex and the hubs and free vertices form a union of components of P; as Γ is nonempty,
P is disconnected, contradiction. So k >= 1 free vertices are ends of P (k ∈ {1, 2}), and the free vertices use exactly
2h − k slots. Hubs are pairwise non-adjacent, so the number e of P-edges between hubs and V(Γ) (all of them hub–A edges)
satisfies e <= 2h − (2h − k) = k. Deleting hubs and free vertices from P leaves m >= 1 subpaths covering V(Γ). Each of the 2m
subpath-ends is either joined by a P-edge to a hub or is an end of P (for a one-vertex subpath count both sides); P has
2 − k ends in Γ. Hence 2m <= e + (2 − k) <= 2, so m = 1: the unique subpath Q is a Hamiltonian path of Γ. Moreover e >= 1
(P is connected and contains hubs), so one end of Q is joined to a hub, i.e. lies in A. ∎

## The family
For r >= 4 let G_r be the graph on n = r + 7 vertices:
* hubs s_1, s_2; free vertices x_1, x_2 (N(x_j) = {s_1, s_2});
* a clique C = {c_1, ..., c_r};
* pendants y_1, y_2, y_3 with y_i ~ c_i (i = 1, 2, 3);
* y_1, y_2, y_3 and c_4, ..., c_r are adjacent to both hubs. (c_1, c_2, c_3 are NOT adjacent to hubs.)
(In the notation above: Γ = K_r plus three pendant vertices, A = {y_1, y_2, y_3, c_4, ..., c_r}, h = 2.
G_4 is the R1 slack-2 graph `J??EDER~Fw?`: hubs {9,10}, free {4,5}, clique {0,6,7,8}, pendants 1,2,3.)
Hubs are pairwise non-adjacent in this construction.

## Lemma CX2.1 — PROVED
For every r >= 4: G_r is 2-connected, non-bipartite, f(G_r) = 7, b(G_r) = 9, p(G_r) = 2, scat(G_r) = 1.
Hence G_r lies in the residual domain (p > scat) and slack(G_r) = 2·7 − 9 − 2 − 1 = **2**, for every n = r + 7 >= 11.

Proof.
(2-connected) Delete one vertex v. The remaining clique vertices are pairwise adjacent (at least 3 remain); every pendant is
adjacent to a hub that remains, or (if a hub was deleted) to the other hub; every free vertex is adjacent to a remaining hub;
a remaining hub is adjacent to a remaining pendant y_i, hence joined to the clique through c_i, or — if v = c_i — through c_4
or another pendant. So G_r − v is connected. Non-bipartite: C contains a triangle.

(p = 2) In Γ the three pendants have degree 1, so Γ has no Hamiltonian path; by CX2.0, p(G_r) >= 2.
Cover by two paths: x_1 s_1 x_2 s_2 y_3 c_3 c_4 ... c_r c_1 y_1 and y_2 c_2.

(scat = 1) scat >= 1 by S = ∅. Let S ≠ ∅ and put S' = S ∩ V(Γ).
 Case 1: some hub s ∉ S. Every vertex outside S of {hubs, free, y_1, y_2, y_3, c_4..c_r} is adjacent to s or equal to s, so
 they lie in one component K. A vertex c_i (i <= 3) outside S is adjacent to all other clique vertices outside S and to y_i;
 so the clique vertices outside S lie in one component, and this component is different from K only if c_4, ..., c_r ∈ S and
 y_i ∈ S for each c_i ∉ S (i <= 3). Hence c(G−S) <= 2, with equality only if |S| >= (r − 3) + 1 >= 2. So c(G−S) − |S| <= 1.
 Case 2: both hubs in S. Let t = |S ∩ {x_1, x_2}|. Then c(G−S) = (2 − t) + c(Γ − S') and |S| = 2 + t + |S'|.
 In Γ − S': the clique vertices outside S' with their pendants form at most one component, and y_i is an isolated vertex only
 if c_i ∈ S'. So c(Γ − S') <= 1 + |S'| if some clique vertex survives, and c(Γ − S') <= 3 <= r <= |S'| otherwise.
 Therefore c(G−S) − |S| <= (2 − t) + (1 + |S'|) − (2 + t + |S'|) = 1 − 2t <= 1.

(f = 7) Lower bound: {s_1, x_1, x_2, y_1, y_2, y_3} induces a star with centre s_1, and c_1 is adjacent to y_1 only
 among these (c_1 is not adjacent to hubs): an induced forest (tree) on 7 vertices.
 Upper bound: let F be an induced forest. |F ∩ C| <= 2 (clique) and |F ∩ {s_1, s_2, x_1, x_2}| <= 3 (these induce C_4), so
 |F| <= 2 + 3 + 3 = 8, and |F| = 8 forces y_1, y_2, y_3 ∈ F, two clique vertices c_a, c_b ∈ F and three vertices of the C_4.
 (i) If both hubs are in F: s_1 y_1 s_2 y_2 s_1 is a 4-cycle in F. Contradiction.
 (ii) Otherwise exactly one hub s is in F (with x_1, x_2), and s ~ y_1, y_2, y_3.
   - a, b >= 4: s c_a c_b is a triangle.   - a >= 4, b <= 3: s c_a c_b y_b s is a 4-cycle.
   - a, b <= 3: s y_a c_a c_b y_b s is a 5-cycle.
 All cases contradict acyclicity, so |F| <= 7.

(b = 9) Upper bound: an induced bipartite subgraph contains at most 2 clique vertices and at most the 7 other vertices.
 Lower bound: V − C together with c_1 and c_4 is bipartite with classes {s_1, s_2, c_1} and {x_1, x_2, y_1, y_2, y_3, c_4}:
 the only edges inside this set are hub–free, hub–pendant, hub–c_4, c_1–y_1 and c_1–c_4, all between the classes. ∎

## Tested (not proved in general)
* `code/cx2_eval` on G_r for r = 4..9 (n = 11..16): f = 7, b = 9, p = 2, scat = 1, 2-connected, slack 2 — agrees with the proof.
* Same construction with 3 hubs/3 free: slack 2 as well (r = 4, 5: n = 13, 14; f = 8, b = 11).
* More pendants (q pendants on c_1..c_q, c_{q+1}..c_r and all pendants joined to the two hubs, at least one non-pendant clique
  vertex): TESTED values (exact, `code/cx2_hubfam.out`):
  q = 5, r = 6 (n = 15, graph6 `N]?GW[Nr}OW_o_oOWC?`): f = 9, b = 11, p = 3, scat = 1, slack **3**  (p − scat = 2);
  q = 7, r = 8 (n = 19): f = 11, b = 13, p = 4, scat = 1, slack **4** (p − scat = 3);
  q = 9, r = 9 (n = 22, no non-pendant clique vertex): p = 5, scat = 1, slack 6 (p − scat = 4).
  So slack = (p − scat) + 1 in this family for p − scat = 1, 2, 3: the R1 conjecture "slack >= 2(p − scat) in the domain" is FALSE
  (first failure found: n = 15, p − scat = 2, slack 3). CONJECTURED replacement: slack >= (p − scat) + 1 in the domain.
* None of these graphs satisfies H2's extra hypothesis (some maximum induced bipartite B has p(G[B]) >= p(G)); they are domain
  graphs but not H2 graphs.

## Test record for CX2.0 (hub criterion)
`code/cx2_hubcrit_test.cpp`: ALL graphs Γ (connected or not) on g <= 7 vertices, all nonempty A, h = 1, 2 (153,670 triples each,
G up to 11 vertices), and g <= 6 with h = 3 (11,081 triples, G up to 12 vertices): "G traceable <=> Γ has a Hamiltonian path with
an end in A" holds in every case (0 failures; exhaustive in the stated range).
