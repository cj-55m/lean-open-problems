# s200_H_1 — Theorem H: universal-twin replacement of a closed neighbourhood (any degree), exact lifting criterion at degree 3, conditional reduction to minimum degree >= 4

Author: swarm200 job `w40_H_1` (first agent on the Theorem-H angle), 2026-11-28. Not refereed.
Work dir: `attempts/swarm200/w40_H_1/`. `w40h1_run_all.sh` reproduces every computational claim (sources `w40h1_dd.cpp`,
`w40h1_d3.cpp`, `w40h1_lift_verify.py`; outputs `w40h1_dd_*out*.txt`, `w40h1_small_out.txt`, `w40h1_m7_out_0*.txt`,
`w40h1_lift_verify_out.txt`).

**Theorem H is NOT proved here.** Status labels: PROVED / PROVED (conditional) / TESTED / CONJECTURED.

Notation (as in hamlayer_class_closure_lemmas.md). C_m: bipartite graphs with classes X, Y, |X| = |Y| = m, with no induced forest on m + 2
vertices (f = m + 1); C_1 = {K_2}. Known: for G in C_m (m >= 2) two vertices of one class have >= 2 common neighbours.
Theorem H: every graph of C_m is traceable. Abbreviations for statements about C_k:
HC(k) every graph of C_k is Hamiltonian (k >= 2); EP_u(k) every graph of C_k has a Hamiltonian path with one end at any prescribed vertex
that is adjacent to the whole opposite class. HC(k) ⟹ EP_u(k) (delete a cycle edge at that vertex). Laceability of C_k ⟹ EP_u(k).
TESTED input (R2 hamiltonicity-layer, STATE §2): every graph of C_k, k <= 7, is Hamiltonian-laceable and Hamiltonian, so HC(k), EP_u(k) hold for k <= 7.

## 1. Lemma DD (universal-twin replacement of N[y]) — PROVED

Let G in C_m, m >= 2, y in Y of degree d (d >= 2 since two vertices of Y share 2 neighbours), N := N(y) = {x_1, …, x_d}. Put
    G''_y := G − N[y] + {u_1, …, u_{d−1}},   each new vertex u_i adjacent to every vertex of Y − y (and nothing else).
Then (a) every y' in Y − y has >= 2 neighbours in N; (b) G''_y is balanced with classes of size m − 1 and has no induced forest on m + 1 vertices,
i.e. **G''_y is in C_{m−1}**.

Proof. (a) y' and y have >= 2 common neighbours, all in N. (b) X'' = (X − N) ∪ {u_i} has m − d + d − 1 = m − 1 vertices, Y'' = Y − y has m − 1.
Let F induce a forest in G''_y with |F| = m + 1, U := F ∩ {u_i}, k := |U|, F_0 := F − U (so F_0 ⊆ V(G) − N[y]).
k = 0: y has no neighbour in F_0, so F_0 + y induces a forest of G on m + 2 vertices.
k = 1, U = {u}: G[F_0 + x_1] is a subgraph of G''_y[F_0 + u] under x_1 ↦ u (u is adjacent to all of F_0 ∩ Y, x_1 to a subset), hence a forest;
  y has exactly one neighbour (x_1) in F_0 + x_1, so F_0 + x_1 + y induces a forest of G on m + 2 vertices.
k >= 2: two vertices of U together with any two vertices of F_0 ∩ Y would form a 4-cycle, so |F_0 ∩ Y| <= 1. Then G[F_0 ∪ N] has at most one
  Y-vertex, hence is a star plus isolated vertices, a forest on (m + 1 − k) + d >= m + 2 vertices (k <= d − 1).
Each case contradicts G in C_m. The trivial forest Y'' + one X''-vertex has m vertices, so f(G''_y) = m. ∎

Remarks. For d = 2, G''_y is isomorphic to G* = G − x' − y of Lemma D2 (there x is adjacent to all of Y, so x plays the role of u_1); DD generalises
D2(2) to every degree. DD differs from Lemma V (bypass of an edge, biclique added): here a vertex is removed together with its whole
neighbourhood and only d − 1 twins come back.
TESTED (`w40h1_dd`): every vertex y of every graph of C_m, m = 3..7 (12, 64, 460, 9,300, 676,578 pairs (G, y), all degrees 2..7): (a) and (b) hold, 0 failures.

## 2. Lemma D3 (exact lifting criterion at a vertex of degree 3) — PROVED

Let d = 3, N(y) = {x_1, x_2, x_3}. By DD(a) every y' in Y − y misses at most one x_c; let Z_c := {y' in Y − y : N(y') ∩ N = N − x_c} (c = 1, 2, 3),
Z_0 := Y − y − (Z_1 ∪ Z_2 ∪ Z_3). G'' := G''_y has twins u_1, u_2. A Hamiltonian path Π of G'' (2m − 2 vertices, balanced) has one end s in X''
and one end e in Y''. Call Π **failing** if s ∉ {u_1, u_2} and there is c in {1,2,3} such that the (up to five) vertices
    a, b := the Π-neighbours of u_1,   c', d' := the Π-neighbours of u_2,   e
all lie in Z_c. A Hamiltonian cycle of G'' is **failing** if the four cycle-neighbours of u_1, u_2 all lie in one Z_c.

**Lemma D3.** (1) G is traceable ⟺ G'' has a non-failing Hamiltonian path. (2) G is Hamiltonian ⟺ G'' has a non-failing Hamiltonian cycle (m >= 3).
Every Hamiltonian path of G'' with an end in {u_1, u_2} is non-failing; hence **if G'' has a Hamiltonian path ending at u_1, G is traceable**.

Proof. Write miss(w) := c if w in Z_c (0 if w in Z_0); "x_i fits W" means x_i is adjacent to every vertex of W.
(1, ⟸) Case U: s = u_1 (s = u_2 is symmetric). Π = u_1 b … c' u_2 d' … e; u_2 is interior because the other end is in Y''. c', d' miss at most one label
each, so some x_j fits {c', d'}. Of the two other labels b misses at most one; call x_k one that fits b and x_i the third. Replace u_1 by x_i y x_k
and u_2 by x_j: x_i y, y x_k, x_k b, c' x_j, x_j d' are edges; the result is a Hamiltonian path of G.
Case I: u_1, u_2 interior, Π = s … a u_1 b … c' u_2 d' … e (order of u_1, u_2 along Π irrelevant; d' = e allowed). Three ways to lift:
  O1: u_1 ↦ x_i, u_2 ↦ x_j, append e x_k y, with x_i fitting {a,b}, x_j fitting {c',d'}, x_k fitting e, {i,j,k} = {1,2,3};
  O2: u_1 ↦ x_i y x_k (x_i ~ a, x_k ~ b), u_2 ↦ x_j fitting {c',d'};   O3: the same with the roles of u_1, u_2 exchanged.
Suppose all three fail. By Hall's theorem O1 fails iff (α) the roles {a,b} and {c',d'} each have the same single allowed label, i.e.
miss{a,b} = miss{c',d'} = {p,q} with p != q, or (β) some label c is forbidden for all three roles: c in miss{a,b}, c in miss{c',d'}, miss(e) = c.
(A role {e} allows >= 2 labels, so no other Hall violation is possible.) Under (α), say miss(a) = p, miss(b) = q: the only label fitting {c',d'} is
the third one r, and O2 with x_i = x_q (q != miss(a)), x_k = x_p (p != miss(b)) succeeds — contradiction. Under (β), say miss(a) = c. If miss(b) != c,
pick x_j fitting {c',d'} (j != c since c in miss{c',d'}); the remaining labels are c and some t != c; O2 with x_i = x_t (a misses only c) and
x_k = x_c (b does not miss c) succeeds — contradiction. So miss(b) = c, and by O3 symmetrically miss(c') = miss(d') = c; with miss(e) = c the path is
failing. Hence a non-failing Π lifts.
(1, ⟹) Let H be a Hamiltonian path of G (one end in X, one in Y). If y is interior, H contains x_i y x_k; let x_j be the third label. Delete y and x_k,
put u_1 in place of x_i (its new neighbours are the H-neighbours of x_i and x_k other than y, joined to u_1 by universality) and u_2 in place of x_j.
This is a Hamiltonian path of G''. If u_1 or u_2 is its X-end it is non-failing. Otherwise the two neighbours of u_1 are adjacent in G to x_i resp.
x_k and those of u_2 to x_j; a common missing label would have to avoid i, k and j — impossible. If y is an end, H = … e x_k y; delete x_k, y and put
u_1, u_2 in place of the other two labels; now e fits x_k, and again no label is missed by all of the relevant vertices.
(2) Same constructions: O2/O3 lift a cycle (no ends), and a cycle with a,b (resp. c',d') not both in one Z_ℓ, or with miss(a) != miss(b): if O2 and O3
both fail then miss(a) = miss(b) = ℓ != 0 (else O2 works with any x_j fitting {c',d'}, as above), miss(c') = miss(d') = ℓ' != 0, and O2 failing for both
labels j != ℓ' forces ℓ = ℓ'; so the cycle is failing. Contraction of a Hamiltonian cycle of G through x_i y x_k as in (1, ⟹) gives a non-failing cycle. ∎

TESTED (`w40h1_d3`, criterion vs. an independent subset-DP traceability/Hamiltonicity test of G; and `w40h1_lift_verify.py`, the explicit
constructions above executed and re-checked edge by edge):
* all (G, y), deg y = 3, in C_4, C_5, C_6 and in all 25,482 graphs of C_7 having a degree-3 vertex (26 / 88 / 1,008 / 36,298 pairs): DD(b) holds;
  "exists non-failing Hamiltonian path (cycle) of G''" ⟺ "G traceable (Hamiltonian)": 0 mismatches. 1,654,677,048 Hamiltonian paths of G'' at m = 7,
  3,698,856 failing (in 5,816 pairs); 212,747,720 directed cycles, 1,976,872 failing. **No pair (G, y) has all paths or all cycles failing.**
* random graphs with a planted degree-3 vertex satisfying only DD(a) (no forest hypothesis), m = 4..6, 20,000 each: criterion ⟺ DP, 0 mismatches
  (so (1), (2) are really statements about the local structure only, as the proof says).
* Python constructions, all (G, y) with m <= 5: 48,704 lifted paths, 227,632 contracted paths, 5,420 lifted / 16,080 contracted cycles; 0 bad.
* every failing Hamiltonian path of G'' seen (m <= 7) can be repaired by ONE edge exchange inside the 3-component linear forest G'' − u_1 − u_2 path
  pieces (counter "NO escaping 1-swap: 0") — TESTED only, no proof.

## 3. Consequences — PROVED (conditional) / computer-assisted

**Theorem D3-C.** Let m >= 3.
(i) If EP_u(m − 1) holds (in particular if HC(m − 1) holds), every graph of C_m with a vertex of degree 3 is traceable.
(ii) If C_{m−1} consists of traceable graphs, every graph of C_m with a vertex of degree 2 is traceable (= Lemma D2); if HC(m − 1) holds, every graph of
    C_m with a vertex of degree 2 is Hamiltonian.
(iii) Hence if HC(m − 1) holds, every non-traceable graph of C_m has minimum degree >= 4, and every non-Hamiltonian graph of C_m has minimum degree >= 3
    and, at each degree-3 vertex y, only failing Hamiltonian cycles in G''_y.
(iv) (computer-assisted, using the R2 census "every graph of C_7 is Hamiltonian") every graph of C_8 with minimum degree <= 3 is traceable.

Proof. (i) G''_y is in C_{m−1} (DD) and u_1 is adjacent to all of Y'', so EP_u gives a Hamiltonian path ending at u_1, non-failing by D3; lift it.
(ii) Lemma D2: N(y) = {x, x'}, x and x' are adjacent to all of Y, G* = G − x' − y in C_{m−1}. A Hamiltonian cycle of G* (>= 4 vertices) contains an
edge x b; replace it by x y x' b (x' ~ b). (iii) (i) + (ii); the cycle statement is D3(2). (iv) (iii) with m = 8. ∎

Honest size of the gain. Minimum-degree census of C_m (TESTED, `w40h1_dd`): m = 5: δ = 2,3,4,5: 12, 28, 5, 1; m = 6: 71, 504, 193, 6, 1 (δ = 6);
m = 7 (48,327 graphs): δ = 2: 1,023, δ = 3: 24,896, δ = 4: 22,002, δ = 5: 398, δ = 6: 7, δ = 7: 1. So about 46% of C_7 has δ >= 4 and is not touched
by D2/D3; the reduction removes the sparse members only. Corollary J1' of s200_H_2 (stuck Pósa sets have |N(R)| >= |R| + 2) applies on top.

## 4. Where it stops (OPEN / CONJECTURED)

* Self-sustaining induction. D3 consumes EP_u(m − 1) (or HC) but only returns traceability of G, not EP_u / HC for G. The cycle version needs a
  NON-FAILING Hamiltonian cycle of G''; failing cycles exist (m = 6: 42 pairs; m = 7: 5,816 pairs), never all of them (TESTED).
  CONJECTURED (D3-HC): for G in C_m and a degree-3 vertex y, G''_y has a non-failing Hamiltonian cycle. D3-HC + D2(ii) would make HC inductive on
  graphs with δ <= 3. A failing cycle forces, by the cycle-exchange at u_1 (u_1 is universal), the C-predecessor of every X-neighbour of b to lie in
  Z_c — the natural route to a contradiction with the forest bound, not completed.
* Degree >= 4. DD still gives G''_y in C_{m−1} with d − 1 universal twins, but a Y-vertex may miss d − 2 >= 2 labels, so neither "path ending at a
  twin" nor any single option lifts automatically; the lifting condition becomes a genuine Hall/linkage condition (not analysed).
* Dead ends not revisited: no induction inside C_m by deleting adjacent pairs, no one-virtual-edge contraction (STATE §5).

## 5. Summary
PROVED: Lemma DD (every closed neighbourhood can be replaced by deg − 1 universal twins inside the class C), Lemma D3 (exact two-way criterion for
traceability and Hamiltonicity at a degree-3 vertex), Theorem D3-C (HC(m−1) ⟹ non-traceable members of C_m have δ >= 4; D2 lifts Hamiltonicity).
Computer-assisted: members of C_8 with δ <= 3 are traceable. TESTED: all of the above on C_m, m <= 7. CONJECTURED: D3-HC. Theorem H: OPEN.
