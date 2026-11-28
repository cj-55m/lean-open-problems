# s200_LIT_1 — a Gallai–Milgram-type strengthening of Conjecture 40 for ALL graphs ("GM+": p + b ≤ α + f), what classical theorems give, and what is false

Author: swarm200 job `w40_LIT_1` (2026-11-28). Angle: literature / path partitions / Gallai–Milgram / Alon–Kahn–Seymour.
Overall status: **Conjecture 40, H1, H2 remain OPEN.** Nothing here proves any of them.
Scripts and outputs: `<repo>/pipeline/attempts/swarm200/w40_LIT_1/` (master script `lit1_run_all.sh`; every number below
names its output file there). Labels: PROVED (complete written proof below), TESTED (range stated, 0 failures unless said), CONJECTURED, REFUTED
(explicit graph, re-verified by the independent Python program `lit1_xcheck.py`).

## 0. Notation
G finite simple graph, n = |V|. p = path cover number (minimum number of vertex-disjoint paths covering V), α = independence number,
f = maximum order of an induced forest, b = maximum order of an induced bipartite subgraph, ν = matching number, κ = vertex connectivity,
sc(G) = max over S ≠ V of c(G − S) − |S| (so p ≥ sc). For X ⊆ V: τ(X) := |X| − f(G[X]) (feedback vertex number of G[X]).
τ_b(G) := max { τ(H) : H ⊆ V, G[H] bipartite }.  l = n − p, τ = τ(V) as in STATE.md.

## 1. The statements
* **C1 (GM+).** For every graph G:  p + b ≤ α + f.                                                            — CONJECTURED, TESTED (§5)
* **C1\* (GM\*).** For every graph G and every H ⊆ V with G[H] bipartite:  p(G) + τ(H) ≤ α(G), i.e. p ≤ α − τ_b.   — CONJECTURED, TESTED (§5)
* **GM-B∃.** Every graph has a maximum-order induced bipartite set B with p(G) + τ(B) ≤ α(G[B]).                 — CONJECTURED, TESTED (§5)
* **L2g (local form).** For every MINIMUM path cover 𝒫 of G and every H with G[H] bipartite there are a feedback vertex set T of G[H] and an
  independent set I of G with |I ∩ P| ≥ |T ∩ P| + 1 for every path P ∈ 𝒫.                                        — CONJECTURED, TESTED (§5)
  (H = ∅ is the Gallai–Milgram theorem for minimum covers: an independent set meeting every path.)

For H = ∅ C1\* is Gallai–Milgram (p ≤ α); for τ_b ≤ κ it is Chvátal–Erdős (Theorem 4). So C1\* reads: *the Gallai–Milgram bound improves by the
feedback vertex number of any induced bipartite subgraph.* No connectivity hypothesis and no "+1": the "+1" of Conjecture 40 is supplied by f ≥ α + 1.

## 2. Theorem 1 (PROVED) — implications
(a) L2g for one minimum path cover and H  ⇒  C1\* for (G, H).
(b) C1\* ⇒ C1, and GM-B∃ ⇒ C1.
(c) C1 for a connected graph G with n ≥ 2  ⇒  Conjecture 40 for G. Hence C1 ⇒ H1, H2 and all of Conjecture 40.
(d) For bipartite G: C1 ⇔ C1\* ⇔ GM-B∃ ⇔ p + ν ≤ f ⇔ l ≥ τ + ν (the inequality of `hamlayer_matching_forest_reduction.md`, HL1).
(e) p, b, α, f, τ(H) are additive over connected components; so C1, C1\* hold for G if they hold for every component.

Proof. (a) The paths partition V, so α ≥ |I| = Σ_P |I ∩ P| ≥ Σ_P (|T ∩ P| + 1) = |T| + p ≥ τ(H) + p.
(b) Let B be a maximum induced bipartite set. An induced forest of G[B] is an induced forest of G, so f(G[B]) ≤ f and τ(B) = b − f(G[B]) ≥ b − f.
C1\* with H = B gives p + b − f ≤ p + τ(B) ≤ α. For GM-B∃ use in addition α(G[B]) ≤ α(G).
(c) G connected with an edge: let J be a maximum independent set and v ∉ J (exists since G has an edge). Every edge of G[J ∪ {v}] contains v,
so G[J ∪ {v}] is a star plus isolated vertices, hence f ≥ α + 1 [Lean: `indep_add_one_le_forest`]. Then p + b + 1 ≤ α + f + 1 ≤ 2f.
(d) G bipartite: b = n and α = n − ν (König; isolated vertices are harmless). C1 reads p + n ≤ n − ν + f. For H ⊆ V, a maximum induced forest
F of G restricted to H gives f(G[H]) ≥ f − |V∖H|, i.e. τ(H) ≤ τ(V), so the case H = V of C1\* is the strongest and equals p + (n − f) ≤ n − ν.
B = V is the only maximum bipartite set, so GM-B∃ is the same inequality. Finally p + ν ≤ f ⇔ ν + (n − f) ≤ n − p.
(e) Clear (a path, an independent set, an induced forest/bipartite set of G is a disjoint union of such objects of the components). ∎

Remark. In the bipartite case nothing new is claimed: C1 is exactly the known conjecture p + ν ≤ f (exhaustive for connected bipartite n ≤ 14 by
R2). What is new is that the SAME inequality, written as p + b ≤ α + f (or p ≤ α − τ_b), survives on all graphs, so it is a single statement
containing H1 and H2, with no bridge needed, and that it has a Gallai–Milgram-style local form L2g valid for every minimum path cover tested.

## 3. Theorems 2–4 (PROVED) — where C1\* is true for classical reasons
**Lemma 2.1.** Let K be a graph with at least one vertex and X ⊆ V(K) with K[X] bipartite. Then τ(X) ≤ α(K) − 1.
Proof. If K[X] has no edge then τ(X) = 0 ≤ α(K) − 1. Otherwise let J be a maximum independent set of K[X]; some v ∈ X∖J exists, and K[J ∪ {v}] is
a star forest, so f(K[X]) ≥ α(K[X]) + 1 and τ(X) ≤ |X| − α(K[X]) − 1. K[X] is bipartite, so α(K[X]) ≥ |X|/2, hence |X| − α(K[X]) ≤ α(K[X]) ≤ α(K). ∎

**Theorem 2 (scattering form).** For every graph G, every S ⊊ V and every H with G[H] bipartite:  c(G − S) − |S| + τ(H) ≤ α(G).
Consequently sc(G) + τ_b(G) ≤ α(G), and **C1\*, C1 (and Conjecture 40) hold for every graph with p = sc** — the residual domain of C1\* is
p > sc, the same domain as for Conjecture 40 itself.
Proof. Let K_1, …, K_c (c ≥ 1) be the components of G − S and H_i = H ∩ V(K_i). Let T_i be a minimum feedback vertex set of G[H_i]. Then
(S ∩ H) ∪ T_1 ∪ … ∪ T_c is a feedback vertex set of G[H] (after deleting S ∩ H there are no edges between different H_i). By Lemma 2.1,
τ(H) ≤ |S| + Σ_i τ(H_i) ≤ |S| + Σ_i (α(K_i) − 1) = |S| − c + α(G − S) ≤ |S| − c + α(G). ∎

**Theorem 3 (deletion inequality).** Put s\*(G) = α − p − τ_b and s_1(G) = α + f − b − p. For every S ⊆ V:
   s\*(G) ≥ s\*(G − S) + (p(G − S) − p(G) − |S|),   s_1(G) ≥ s_1(G − S) + (p(G − S) − p(G) − |S|).
Consequently a counterexample to C1\* (or to C1) with the fewest vertices is connected and satisfies p(G − S) ≤ p(G) + |S| − 1 for every nonempty S.
Proof. α(G) ≥ α(G − S); for bipartite H, τ(H) ≤ |S ∩ H| + τ(H∖S) ≤ |S| + τ_b(G − S); b(G) ≤ b(G − S) + |S|; f(G) ≥ f(G − S). Substitute.
(Recall p(G − S) ≤ p(G) + |S| always: deleting a vertex from a path leaves at most two paths.) Connectivity: Theorem 1(e). ∎
Note (TESTED-false, do not try): there is NO leaf reduction for C1 — attaching a pendant vertex can lower s_1 and s\* by 1 (R4 below), in contrast
to Conjecture 40's own slack.

**Theorem 4 (Chvátal–Erdős range).** Let G be connected. If p(G) = 1, or τ_b(G) ≤ κ(G) (in particular if τ_b ≤ 1, i.e. no two "independent"
even-cycle obstructions), then C1\* holds for G.
Proof. p = 1: Lemma 2.1 with K = G gives 1 + τ(H) ≤ α. Otherwise p ≥ 2 and p ≤ max(1, α − κ) (path form of Chvátal–Erdős, proved in
`sufficient_conditions.md` (e)) forces p ≤ α − κ ≤ α − τ_b. ∎
Remarks. (i) p = α holds iff every component is complete (Chvátal–Erdős with κ ≥ 1), so "G has an induced even cycle ⇒ p ≤ α − 1" is the first
case of C1\*. (ii) C1\* and Chvátal–Erdős are incomparable (K_{m,m} plus a pendant vertex: κ = 1, τ_b = m − 1; K_n: κ = n − 1, τ_b = 0) and
cannot be added: p ≤ α − κ − τ_b + 1 fails for K_{m,m} (α = κ = m, τ_b = m − 1, p = 1), m ≥ 3.

## 4. What the classical theorems give (the literature question of the job)
All quoted theorems were re-checked numerically as inequalities before use (`lit1_cert.cpp`, `outcert/`), 0 violations in the stated ranges.
| theorem (as quoted) | checked on | Conj 40 certified by it (with exact p, b) |
|---|---|---|
| Gallai–Milgram p ≤ α, with f ≥ α + 1 (certifies iff b ≤ α + 1) | — | n = 9: 687 of 261,080 connected graphs; 11 of the 13,752 graphs of dom_n11; 0 of the 40 H1-domain graphs n = 14 |
| Chvátal–Erdős p ≤ max(1, α − κ) | all connected n ≤ 9 | n = 9: 215,953; dom_n11: 11,589; H1 n = 14: 0 |
| Alon–Kahn–Seymour f ≥ Σ_v min(1, 2/(d(v)+1)) | all connected n ≤ 9, connected subcubic n = 8, 10, 12 | n = 9: 219,401; dom_n11: 11,594; H1 n = 14: 6 of 40; subcubic n = 12: 19,419 of 19,430 |
| Alon–Mubayi–Thomas f ≥ n − m/4 − 1/4 (connected, triangle-free, Δ ≤ 3) | 87 / 705 / 7,409 such graphs, n = 8 / 10 / 12 | (sanity only) |
| Reed p ≤ ⌈n/9⌉ (connected cubic) | 5 / 19 / 85 cubic graphs, n = 8 / 10 / 12 | (sanity only) |
Quoted but NOT tested here: Chappell–Pelsmajer f ≥ ⌈2n/(k+1)⌉ for treewidth ≤ k; Berger–Hartman (Berge–Linial, k = 2): some path partition has
Σ_P min(|P|, 2) ≤ b. (The AKS/CE coverage numbers agree with the independent program of job w40_LIT_2: `../w40_LIT_2/out/all9.txt`.)

**Observation (PROVED, why no degree/degeneracy/treewidth bound can work).** K_{m,m} is tight for Conjecture 40 (p = 1, b = 2m, f = m + 1) and has
degeneracy = treewidth = all degrees = m; any lower bound on f that is a function of n and of the degree sequence, degeneracy or treewidth must be
valid for the m-regular bipartite graphs with f = O(n log m / m) hence is ≤ O(n log m / m) ≪ m + 1 = n/2 + 1. So every bound of the
Alon–Kahn–Seymour / Chappell–Pelsmajer type is off by a factor ~m/ log m exactly on the tight graphs; such bounds certify the sparse
end only (table: subcubic graphs almost completely, the H1 domain almost not at all). The usable classical frame is the α-based one
(Gallai–Milgram, Chvátal–Erdős), since on tight graphs f = α + 1; C1 is the candidate statement in that frame.
(The f = O(n log m/m) statement for suitable m-regular bipartite graphs is the standard random-graph fact and is used only for this heuristic
remark; the rigorous part is the K_{m,m} computation: AKS gives f ≥ 4m/(m+1) < 4 there.)

## 5. TESTED (all exact; 0 failures unless stated)
| statement | range | output |
|---|---|---|
| C1 and Conj 40 | all 11,716,571 connected graphs n = 10 (s_1 = 0 on 4,960 graphs, 34 of them bipartite); every stored list of earlier rounds: dom_n11 (13,752), cx2_dom_n12 (1,214,810 = full 2-connected p > sc domain at n = 12, min s_1 = 1), H1 lists n = 14/16/18 (40 / 4,224 / 7,508, min s_1 = 2), 64 H2 graphs n = 18 (s_1 ∈ {4,5}), seeds/annealing lists | `out10/`, `outdom/` |
| C1\* | all connected n = 10 (s\* = 0 on 792,322 graphs); dom_n11; cx2_dom_n12 (min s\* = 1); 64 H2 graphs n = 18 (s\* ∈ {4,5}); cx2_seeds_all; fixed-seed local search n = 11..16 (≈ 890,000 evaluated graphs, min s\* = 1 among p ≥ 2) | `out10s/`, `outdom/*_star.txt`, `outstar/`, `outclimb2/` |
| GM-B∃ | all connected n ≤ 10; dom_n11; cx2_dom_n12; 64 H2 graphs; all 442 violators of the "every B" form | `out10b/`, `outinB/`, `outdom/*_inB.txt`, `outstar/` |
| L2g, every minimum path cover, every induced bipartite H | all connected n ≤ 7 complete; n = 8 complete except 1 graph capped at 20,000 covers; n = 9: 215,173,432 covers, 335 graphs capped at 20,000; n = 10: first 300 covers of each graph (see §5a); dom_n11 complete (3,915,202 covers); psc10 list complete; cx2_dom_n12 first 300 covers | `outlocg/` |
| L2 (bipartite, T ⊆ V) and L1 (an independent set of size ≥ p + τ meeting every path) for every minimum cover | all connected bipartite n ≤ 10 complete (4,032 graphs, 673,340 covers at n = 10); n = 11 (25,598 graphs, 440 capped at 3,000 covers) | `outloc/` |
| M4: some induced bipartite H has τ(H) ≥ b − f and α(G[H]) − p(G[H]) ≤ α(G) − p(G) | all connected n ≤ 10; dom_n11; cx2_dom_n12; 64 H2 graphs; H1 n = 14; seeds | `outmono/` |
| independent Python re-implementation: C1\*, C1, Conj 40 for all connected n ≤ 7; L2g (all bipartite H, all T) for all connected n ≤ 6; the witnesses of §6 | | `xcheck_small.txt`, `xcheck_local.txt`, `xcheck_witnesses.txt` |

### 5a. n = 10 runs of L2g (cap 300 covers per graph)
All 11,716,571 connected graphs with n = 10 (geng -c 10, split 0/4..3/4: 2,931,724 + 2,708,143 + 3,017,224 + 3,059,480), first 300 minimum
path covers of each graph (2,940,523,112 covers checked; 8,677,864 graphs hit the cap, i.e. only part of their minimum covers was checked):
0 covers failing L2g, 0 graphs without an L2g cover (`outlocg/all10_cap300_r{0,1,2,3}.txt`). Same cap on the complete n = 12 2-connected p > sc
domain cx2_dom_n12 (1,214,810 graphs, 343,295,739 covers, 950,576 capped): 0 failures (`outlocg/cx2_dom_n12_cap300.txt`). Label: TESTED (partial
in the covers for capped graphs).

### 5b. L2g on IRREDUCIBLE (not only minimum) path covers — the inductive form (suggested step 2 of §8; done)
Definition (BOARD.md, GMF+): a path cover 𝒫 (any number of paths, a single vertex is a path with End = {v}) is *irreducible* if no path cover 𝒬
has |𝒬| < |𝒫| and End(𝒬) ⊆ End(𝒫). Minimum covers are irreducible; this is the class closed under the Gallai–Milgram end-deletion step.
L2gE := L2g with the extra requirement T ∩ End(𝒫) = ∅ (the feedback set avoids all path ends).
TESTED (`lit1_irr.cpp`, every path cover enumerated, irreducibility decided exactly by a subset-minimum transform over End sets, every
inclusion-maximal induced bipartite H, all induced forests S of G[H] with T = H ∖ S, all maximal independent I):
| n | connected graphs | irreducible covers | of which non-minimum | L2g failures | L2gE failures | output |
|---|---|---|---|---|---|---|
| 2–7 | 1 + 2 + 6 + 21 + 112 + 853 | 1 + 4 + 28 + 222 + 3,014 + 60,687 | 0, 0, 0, 0, 3, 45 | 0 | 0 | `outirr/all{2..7}.txt` |
| 8 | 11,117 (complete, no cap hit) | 2,471,887 | 1,181 | 0 | 0 | `outirr/all8_r{0..3}.txt` |
(Disconnected graphs need no separate test: a cover of G is irreducible iff its restriction to every component is, and L2g/L2gE split over
components with H.) Hand-checked example of a non-minimum irreducible cover: `ECpo` = 5-cycle 0-3-5-1-4-0 plus pendant 2 at 5, cover
{0-3-5-1-4, 2}, End = {0, 2, 4}: no Hamiltonian path has both ends in {0, 2, 4} (it must end at the leaf 2 and the other end is then 1 or 3).
Caveat: non-minimum irreducible covers are rare at n ≤ 8 (1,181 of 2.47M), so this is weak evidence for the non-minimum part of the class.
Consequence for the proof attempt: the induction in §7 may use the stronger invariant L2gE; see §7 for exactly where it still stalls.

M4 is a bridge: **(bipartite C1, i.e. p + ν ≤ f on bipartite graphs) + M4 ⇒ C1 for all graphs** (PROVED: for the H of M4,
b − f ≤ τ(H) ≤ α(G[H]) − p(G[H]) ≤ α(G) − p(G), the middle step being bipartite C1 for G[H]). M4 is only TESTED; it is not known to be easier
than C1, and the witness H cannot in general be a maximum bipartite set (M3 below).

## 6. REFUTED (explicit graphs; all re-verified by `lit1_xcheck.py wit`)
R1. **GM-B for EVERY maximum induced bipartite B** (p(G) + τ(B) ≤ α(G[B])): true for all connected n ≤ 10 and on the n = 11, 12 domain lists, FALSE
    at n = 12: `KBGXAs@ugQ@?` and `KiWpodEKACC?` (p = 3, b = 10, α = 7, f = 9; some maximum B has α(G[B]) − τ(B) = 2 < p, another has 6 ≥ p).
    442 violators with n = 12, 13, 14 in `climb_violators.g6`; in all of them C1\* and GM-B∃ hold. (Whether n = 11 has a violator is unknown.)
R2. The same for every inclusion-MAXIMAL induced bipartite B: false already at n = 6 (`E?~w`); 395 graphs at n = 9.
R3. **Deficiency monotonicity** d(X) := α(G[X]) − p(G[X]):
    M1 "d(G) ≥ d(G[H]) for every induced bipartite H": false at n = 6 (`ECR_`).  M2 "… for every maximum B": false at n = 8 (`G?`F@w`: d(G) = 2,
    a maximum B has d = 3).  M3 "… for SOME maximum B": true for all connected n ≤ 10 and on dom_n11, cx2_dom_n12, but FALSE on all 64 H2 graphs
    of `cx2_h2_n18_family.g6` (e.g. `Q?ABAaoq?G?OO?A??@_?E??o?N?`: p = 2, b = 17, α = 9, d(G) = 7, d(G[B]) = 8) — the same phenomenon that killed
    the re-insertion bridge R-1 of `nb_refuted_bridges.md`. So bipartite C1 cannot be transported through a maximum bipartite set.
R4. "α − p does not decrease when a vertex is added" (would give C1\* from its bipartite case at once): false. Two triangles x x1 x2, y y1 y2, a
    vertex u ~ x, y and a pendant vertex v ~ u: d(G − v) = 3 − 1 = 2, d(G) = 3 − 2 = 1 (u lies in every maximum independent set of G − v and is
    an end of no Hamiltonian path). The same example shows that a pendant vertex can lower s_1 and s\* by one.
R5. Higher analogue. Writing c_k / d_k for the maximum order of an induced k-colourable / k-degenerate subgraph, Gallai–Milgram is
    p ≤ c_1 − (c_1 − d_0) and C1 is p ≤ c_1 − (c_2 − d_1). The next line p ≤ c_1 − (c_3 − d_2) is FALSE: octahedron K_{2,2,2}
    (p = 1, α = 2, c_3 = 6, d_2 = 4). So C1 is a genuinely "level 2 = bipartite vs forest" phenomenon.
R6. Bounds on f through degrees, degeneracy or treewidth alone: cannot reach the tight graphs (Observation in §4).

## 7. Where it breaks / honest assessment
* C1, C1\*, GM-B∃, L2g are conjectures at least as strong as Conjecture 40; in the bipartite case C1 is the already known open inequality
  p + ν ≤ f (gaps G1/G1' of STATE.md). No new idea for the acyclicity gap comes out of the literature angle.
* A Gallai–Milgram-style induction for L2g (delete an end a of a path P of an irreducible cover) stalls at the same place as GMF+ of round 1:
  the induction returns (T', I') for G − a with |I' ∩ (P − a)| ≥ |T' ∩ (P − a)| + 1, which is exactly what is needed for P when a ∉ H or when
  T' stays a feedback vertex set of G[H] (i.e. a closes no cycle in H∖T'); otherwise a must be put into T and one more I-vertex on P is needed.
  The irreducible-cover form needed for the induction, even with T ∩ End(𝒫) = ∅ (L2gE), survives all connected n ≤ 8 (§5b). With L2gE the
  stall is located precisely: delete an end a of P, get (T', I') for G − a with T' ∩ End(𝒫') = ∅; the new end a' of P − a is then outside T'.
  Keeping a ∉ T forces T' to be a feedback set of G[H] (cycles through a must already be hit by T'), which nothing in the induction controls;
  and when T' fails this, the extra vertex must be added to T in the interior of some path Q, costing an I-vertex on Q, not on P. This is the
  Φ_v obstruction of round 1 again. NOT proved.
* Evidence caveat: the non-bipartite evidence beyond n = 10 consists of the stored domain lists (n = 11, 12 complete 2-connected p > sc domain;
  by Theorem 2 graphs with p = sc need no test, but connected non-2-connected graphs with p > sc at n ≥ 11 are NOT covered) and of local search.

## 8. Suggested next steps
1. Treat C1\* as the target for the non-bipartite side instead of KB/BM⁻: it needs no matching and no "+1", is closed under disjoint unions,
   holds in the scattering-tight regime by a three-line proof (Theorem 2) and in the Chvátal–Erdős range (Theorem 4).
2. (Done, §5b: L2g and L2gE hold for every irreducible cover, connected n ≤ 8.) Next: extend §5b to n = 9 and to the n = 10 psc10 list, where
   non-minimum irreducible covers are more frequent, and attempt the induction with invariant L2gE, choosing the deleted end a outside H when possible.
3. Prove M4 or find its first failure (needs graphs outside the n ≤ 12 lists; the H2 family passes).
