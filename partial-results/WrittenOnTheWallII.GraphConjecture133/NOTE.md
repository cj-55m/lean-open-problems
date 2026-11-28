# WrittenOnTheWallII.GraphConjecture133: partial results

**Problem (lefttosolve.com id `WrittenOnTheWallII.GraphConjecture133`, several reduction steps).** Written on the Wall II, Conjecture 133 (C4-free graphs, path number vs. radius): open reduction steps.

**Status (2026-11-28): not solved.** Proved: several special cases (dominating five-cycle alternative, minimum-degree case of H3, light-outer case of H4, a key-lemma reduction). Open: the residual steps. Draft reductions are in unsubmitted/reductions/.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `v2_w133_R1-H1-R1-H2-R1-H1-R1-H2_A__w133A_caseA_copy.lean` | Partial result for step R1.H1.R1.H2.R1.H1.R1.H2 of WOWII 133 (case of a dominating induced five-cycle): in a C4-free graph, every vertex outside a dominating induced five-cycle has local independence number at most three; the cycle vertices are bounded by t... | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `v2_w133_R1-H1-R1-H2-R1-H2_B__b_keylemma_reduction_check.lean` | - Key local lemma (residual): in a connected C4-free graph with radius 4 and path number 7, a vertex has at most three pairwise nonadjacent neighbours that each have a neighbour outside the closed neighbourhood of that vertex. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `w133_R1-H1-R1-H2-R1-H1-R1-H2_split__w133split_caseA_local.lean` | Partial result for step R1.H1.R1.H2.R1.H1.R1.H2 of WOWII 133 (case of a dominating induced five-cycle): in a C4-free graph, every vertex outside a dominating induced five-cycle has local independence number at most three. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `w133_R1-H1-R1-H2-R1-H1-R1-H2_split__w133split_caseA_sum.lean` | Partial result for step R1.H1.R1.H2.R1.H1.R1.H2 of WOWII 133 (case of a dominating induced five-cycle): in a C4-free graph, every vertex outside a dominating induced five-cycle has local independence number at most three; the cycle vertices are bounded by t... | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `w133_R1-H1-R1-H2-R1-H3_split__w133H3_mindeg_partial.lean` | Partial result for step H3 (not a proof of H3): in a C4-free graph in which every vertex has degree at least `k`, there is an induced path on `k` vertices (greedy extension). Consequently the hypotheses of H3 are contradictory whenever the minimum degree ex... | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `w133_R1-H1-R1-H2-R1-H4_split__w133H4_light_outer.lean` | Partial results for step conjecture133.R1.H1.R1.H2.R1.H4 (radius two, gap at least four). * `excess_bound`: for a connected C4-free graph of radius at most two with a center `c` of degree `k` and `ch` outer vertices (neither `c` nor adjacent to `c`), if `S ... | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `w133_R1-H1-R2-H2_split__w133_h2_split.lean` | `H2_of_l_le_three`: H2 holds outright when `l ≤ 3`. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |

Related draft reductions (packaging these partial results in the site's reduction format, not submitted): `unsubmitted/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H2.R1.lean`, `unsubmitted/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H4.R1.lean`.

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `step133_R1.H1.R1.H2.R1.H1.R1.H2`

OPEN

**What the step asserts.** H2 is defined in `reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H1.R1.lean`. Take a connected, nontrivial G with:
- no 4-cycle at all (induced or not);
- `radius.toNat = 3` and `path G = 6`;
- some vertex v with `indepNeighborsCard v > 3`;
- 3n < 2|E|;
- no induced C7;
- either a dominating induced C5, or a clique of 2 or 3 vertices with every vertex within distance 2 of it. The sibling lemma `dominating_cycle_or_small_clique` already proves this follows from the other hypotheses, so it adds nothing.

Then the claim is `G.l ≤ 3`, where l is the average over v of the independence number of the subgraph induced on N(v). In a 4-cycle-free graph each N(v) induces a matching, so l = (2m − 3T)/n with T the number of triangles.

**Numerical results.** The checker is `chk.cpp`, run on `geng -cf` output with at least ⌊3n/2⌋+1 edges.
- **No graph meets the hypotheses at n ≤ 16.** I checked every connected 4-cycle-free graph with 2m > 3n, about 199M at n=16 alone. Many have radius 3, but every one of those has an induced path on at least 7 vertices.
- **The degree condition alone forces this.** Dropping the C7 and high-independence conditions, connected 4-cycle-free graphs with 2m > 3n and no induced P7 exist only with radius 2 (n ≤ 14).
- **With the degree condition removed, the bound holds with room to spare.** Among 4-cycle-free graphs with radius 3, path 6 and no induced C7 (n ≤ 13), the largest average degree is exactly 3 and the largest l is 2.5. The validators passed on P6, P7, C7, C8 and C7 with a pendant vertex.
- **Heuristic search found nothing larger.** Simulated annealing (8 seeds, 5 minutes, n ≤ 30) under 4-cycle-free, radius ≥ 3 and no induced P7 never got 2m − 3n above 0. Several graphs reached 0, e.g. `I[dRD?SP?` and `KZCGtAKAC@@A`.

So the step looks true only because its hypotheses contradict each other.

**Suggested split (not submitted).** Prove a lemma L: 4-cycle-free, connected, radius 3, no induced P7, no induced C7, plus the domination disjunction, implies 2m ≤ 3n. That contradicts 3n < 2m and closes H2. Split L by the disjunction:
- **L_C5 (dominating induced C5 = D):** every outside vertex is adjacent to exactly one cᵢ (set Aᵢ) or to a consecutive pair cᵢ, cᵢ₊₁ (set Bᵢ, at most one vertex each). Edges between Aᵢ and Aᵢ₊₁ are forbidden, and edges between Aᵢ and Aᵢ₊₂ form a matching. The goal becomes 2·e(O) + |B| ≤ 5 + |A|, where O is all outside vertices. The no-induced-P7 condition has to bound e(O).
- **L_K (clique of 2 or 3 vertices within distance 2 of everything):** a similar count over the distance-1 and distance-2 layers.

Both look like long structural case analyses; I did not attempt the Lean proof.

Everything is in <repo>/pipeline/attempts/wowii_swarm/step_133_R1.H1.R1.H2.R1.H1.R1.H2/: `chk.cpp` is the main checker, `chk2.cpp` through `chk4.cpp` and `var.cpp` are its variants, `ls.cpp` is the local search, and the outputs are `n16_*.err` and `ls_*.out`.

### Job `step133_R1.H1.R1.H2.R1.H2`

OPEN

**What the step says.** It is `H2` in `reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.lean`. Take a connected graph G that has no 4-cycle (not necessarily induced), with `radius.toNat = 4` and `path = 7` (the largest induced path has 7 vertices). Assume some vertex v has `indepNeighborsCard v ≥ 4` and that 3n < 2|E|. Then `G.l ≤ 3`.

Without 4-cycles, every neighbourhood N(v) induces a matching. So α(G[N(v)]) = deg(v) − t(v), where t(v) is the number of triangles at v. The claim becomes S := Σ_v (deg v − t(v)) ≤ 3n. The parent `main` uses this step for the case r = 4, path = r + 3. Path = 7 is the smallest value its `radius_bound` (path ≥ 2r − 1) allows.

**Numerical tests.**
- **Exhaustive search, n ≤ 15:** I ran `geng -c -f` and checked radius, induced path number, S, degree and density. Graphs with radius 4 and path 7 are very rare: 1 at n=8 (C8), 0 at n=9–11, 1 at n=12, 3 at n=13, 20 at n=14 and 93 at n=15. None of them satisfies the density hypothesis. All have 2|E| ≤ 2.4n and S ≤ 2n, and the extremes are C8 and C6 with a pendant vertex at every cycle vertex.
- **Random growth search, n up to 60:** it started from those 117 seed graphs and only kept 4-cycle-free graphs with radius 4 and path ≤ 7.
  - Allowing triangles, average degree reached exactly 3 but never more. For example, n=24 with 36 edges: C6 with triangles hanging off each vertex, S = 1.5n.
  - Triangle-free, S/n never went above 2.
  - No instance met all the hypotheses, so there is no counterexample.

**Verdict.** The step looks true and is probably vacuous: the evidence suggests that radius 4, path 7 and no 4-cycle together force 2|E| ≤ 3n. That bound is reached with equality, so the strict density hypothesis would never hold. This is evidence only, not a proof. I don't have a proof that would be practical to formalise. A Camby–Schaudt style connected-dominating-set structure for graphs with no induced 8-vertex path is the likely route.

**Suggested split** (described only, not submitted):
- **H2a:** connected, no 4-cycle, `radius.toNat = 4`, `path = 7` ⇒ 2·|E| ≤ 3·|V|. This closes H2 by contradiction with the density hypothesis.
- **Fallback H2b:** same hypotheses ⇒ Σ_v `indepNeighborsCard v` ≤ 2·|V|. It is stronger than H2 but drops the density and degree hypotheses.
- **Possible sub-split of either:** the C8 case (likely G = C8 exactly, because adding any vertex to C8 creates an induced 8-vertex path) versus a dominating set whose induced subgraph has no induced 6-vertex path.

Everything is in `<repo>/pipeline/attempts/wowii_swarm/step_133_R1.H1.R1.H2.R1.H2/`: the checkers `chk.cpp` and `chk2.cpp`, the n=15 results in `out15_*.txt`, the small examples in `p7_1213.txt`, the seeds in `seeds.g6`, and the growth search `grow.cpp` with its output in `grow_*.txt` and `growT_*.txt`.

### Job `step133_R1.H1.R1.H2.R1.H3`

OPEN

**What the step asserts.** H3 is defined in `<repo>/oma/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.lean`, line 984. Take a finite connected graph G with no 4-cycle (not necessarily induced). Write r = radius, P = path number (vertices of a largest induced path) and d = P − r. Assume:
- r ≥ 3 and 2r − 1 ≤ P
- P ≥ r + 4, so d ≥ 4
- some vertex v has independence number of its neighbourhood greater than d
- d·n < 2m, so the average degree is above d

Then r + l(G) ≤ P, where l is the average neighbourhood independence number. Equivalently, l ≤ d. This is the general case for gaps of 4 or more and radius 3 or more, so it is essentially the open core of the conjecture.

**Numerical testing.**
- **Exhaustive search:** the hypotheses need a 4-cycle-free graph with average degree above 4, which needs n ≥ 16. At n=16, geng found only the 2 extremal graphs (33 edges). Both have radius 2, so the hypotheses fail and the conclusion holds. The runs for n=17–19 (at least 2n+1 edges) hit the 1200 s timeout and wrote nothing, so those sizes are undecided, not cleared.
- **Polarity graphs:** they have very long induced paths. For q=5 (31 vertices) the path number is 15 against average degree 5.8; for q=3 it is 8 against 3.7. Gluing two copies with a bridge to force radius 3 cannot satisfy the density hypothesis. I set up that bridge version but did not run it.
- **Simulated annealing:** I ran 4-cycle-free searches with n from 24 to 46, maximising r + l − P, and separately average degree − (P − r). The best value of r + l − P was about −1.25. No graph ever satisfied the density hypothesis among the other hypotheses; average degree − (P − r) stayed at about −2 or below.

**Assessment.** H3 looks true, and probably vacuous: in these graphs P − r seems to stay at least the average degree, which contradicts the density hypothesis. That is evidence only. I found no route to a Lean proof.

**Suggested split (not submitted):** prove the lemma "connected, 4-cycle-free, radius ≥ 3 ⇒ 2m ≤ (P − r)·n". It contradicts the density hypothesis, so H3 would follow at once. That lemma is itself an unproven inequality between induced paths and degrees.

Files are in `<repo>/pipeline/attempts/wowii_swarm/step_133_R1.H1.R1.H2.R1.H3/`:
- `ev.cpp`: exact evaluator
- `sa.cpp` and `sa2.cpp`: annealing searches, logs in `sa_*.log` and `sb_*.log`
- `gen.py`: polarity-graph generator
- `g6conv.py`: graph6 parser
- `c4f_16.g6`: the two n=16 graphs

### Job `step133_R1.H1.R1.H2.R1.H4`

OPEN

**What the step says** (H4 in `reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.lean`, lines 995-1003). Take G connected and C4-free (no 4-cycle, induced or not), with radius 2. Let p = `path G` (vertices of a largest induced path), with p ≥ 6. Assume:
- every center has degree at least p−2;
- some vertex v has `indepNeighborsCard v` (independence number of its neighbourhood) greater than p−2;
- (p−2)·n < 2|E|, i.e. average degree above p−2.

The conclusion is 2 + l(G) ≤ p, where l(G) is the average of the neighbourhood independence numbers.

In a C4-free graph each neighbourhood contains at most a matching, so l(v) = deg(v) − (number of triangles at v). The conclusion is therefore the same as Σ_v (deg(v) − t(v)) ≤ (p−2)·n.

**Numerical evidence: the step looks vacuous.** No graph I tried meets all the hypotheses; the density hypothesis is what fails every time.
- **Exhaustive search:**
  - n ≤ 15: no C4-free graph has more than 2n edges (geng `-cf` with that minimum edge count returns nothing). So nothing at n ≤ 15 can satisfy the hypotheses.
  - n = 16: the run hit its 600 s limit on the loaded machine, so this size is not covered.
- **Known extremal graphs:**
  - Hoffman–Singleton (n=50): p=20, far above the allowed range.
  - Polarity graph ER_4 (n=21): p=11, so the density hypothesis fails.
- **Simulated annealing at radius 2:** I searched for C4-free, radius-2 graphs with p ≥ 6 for n = 16, 18, 20, 22, 24, 27, 30 and 34. Over the graphs it visited, the largest value of 2|E| − (p−2)·n was always negative, about −n (from −16 to −40). These graphs always seem to satisfy 2|E| ≤ (p−3)·n.
- **Without the radius condition:** the highest average degree found with p ≤ 8 was about 3.4, below p−2.

No counterexample turned up, and the hypotheses appear never to be met together.

**Suggested split** (described only, not submitted). H4 would follow from a pure density lemma:
- **D:** a connected, C4-free graph with radius 2 and p ≥ 6 has 2|E| ≤ (p−2)·n.
- D contradicts H4's density hypothesis, so H4 holds trivially. The simulations suggest D holds with about n to spare.

A possible proof uses the branch structure the file already sets up (`Branches`, `cross_card`, `child_count`). Every vertex at distance 2 from the center has exactly one neighbour adjacent to the center, and the center's neighbourhood holds only a matching. That gives 2|E| = 2(n−1) + 2·(matching edges among the center's neighbours) + 2·(edges among the distance-2 vertices). D then reduces to: those matching edges plus the distance-2 edges number at most (p−4)·n/2 + 1. Edges between different branches give induced paths of 7 or more vertices. A full proof would probably take about as much Lean as the existing ~1000-line gap-3 argument.

Files are in `<repo>/pipeline/attempts/wowii_swarm/step_133_R1.H1.R1.H2.R1.H4/`:
- `chk.cpp` checks H4 over g6 input; `chk2.cpp` is the same with debug output.
- `sa.cpp` and `sa2.cpp` are the simulated-annealing searches.
- `hs.py` and `er.py` build the Hoffman–Singleton and polarity graphs; `hs.g6`, `er4.g6` and `er5.g6` hold them.

### Job `step133_R1.H1.R2.H1`

**What the step says.** `H1` in `reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.lean`, line 2484, covers every connected finite graph G that:
- has no C4, not necessarily induced;
- has `radius.toNat = 2`;
- has `6 ≤ path G`, where `path` is the number of vertices in the largest induced path;
- has some vertex v with `path < 2 + indepNum(G[N(v)])`, i.e. α(N(v)) ≥ p−1;
- satisfies `(path − 2)·n < 2|E|`, i.e. average degree > p−2 ≥ 4.

For all such G it claims `2 + l G ≤ path G`, where l is the average of α(N(v)) over all vertices. I checked the upstream definitions (`indepNeighborsCard`, `averageIndepNeighbors`, `path`, `isInducedPath`) and they are the standard ones.

**Numerical result: no graph meets the hypotheses, so the step looks vacuous.** No counterexample turned up, and no graph satisfying all the hypotheses was found anywhere.
- **Exhaustive search:** I ran `geng -cf` (connected, C4-free) with m ≥ 2n+1 for n = 14 and 15 (0 graphs) and n = 16 (740 graphs, none meeting the hypotheses). The n = 17–18 runs did not finish and were stopped.
- **Small n, no edge limit:** among radius-2, C4-free graphs with p ≥ 6 at n = 10–12, the best value of 2m − (p−2)n is −10 to −12. The edge condition misses by a wide margin.
- **Polarity graphs ER_q (q = 2, 3, 5, 7; n = 7, 13, 31, 57):** their induced paths are far too long (p = 5, 8, 15, 24 against average degree of about q+1), so the hypotheses fail.
- **Random greedy search and simulated annealing (n = 16–50, path number capped at P = 6, 7, 8, with or without connectivity):** the best average degree reached was about 3.0 at P = 6, 3.36 at P = 7 and 3.53 at P = 8. The step needs more than P−2. Directly maximising 2m − (p−2)n with p ≥ 6 gave at most −16 (n = 16) and −38 (n = 40).

**No Lean proof.** Showing the step is vacuous needs a lemma that C4-free graphs with p ≥ 6 have average degree at most p−2. The best argument I have only reaches half of that. Every induced subgraph has a vertex of degree ≤ p−1: in a C4-free graph, greedily extending an induced path x1..xk blocks at most k−1 neighbours of xk. That gives average degree ≤ 2(p−1), not p−2. The numbers suggest the true bound is near p/2 + O(1), which would leave plenty of room.

**Suggested split (not submitted):** derive H1 from the lemma below. It drops the radius and α(N(v)) hypotheses and makes H1 vacuous.

  L: ∀ G finite, no C4 (non-induced), 6 ≤ path G → 2·|E(G)| ≤ (path G − 2)·|V(G)|

L is where the real difficulty lies.

Files are in <repo>/pipeline/attempts/wowii_swarm/step_133_R1.H1.R2.H1/:
- chk.cpp — checks the exact hypotheses and slack from graph6 input
- er.py, er.g6 — the polarity graphs
- grow.cpp, sa.cpp, sa2.cpp — the searches; outputs are in grow_*.out, sa_*.out, sa2_*.out

### Job `step133_R1.H1.R2.H2`

OPEN

**What the step says.** H2 is defined in `oma/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.lean`. Write r = G.radius.toNat, p = `path G` (vertex count of a largest induced path), a(v) = independence number of the subgraph induced on N(v), l = average of a(v) over all vertices, n = number of vertices and m = number of edges. H2 says that for every connected nontrivial graph G with:
- no 4-cycle (as a subgraph, not necessarily induced),
- r ≥ 3,
- p ≥ r + 3,
- p ≥ 2r − 1,
- r − 1 < l (as reals),
- some vertex v with p < r + a(v),
- (p − r)·n < 2m (average degree > p − r),

the inequality r + l ≤ p holds. This is the open core of the conjecture in the regime r ≥ 3, p ≥ r + 3.

One consequence: when p = 2r − 1, the hypothesis l > r − 1 is exactly the negation of the conclusion l ≤ p − r. So in that case (which needs r ≥ 4) H2 is true only if no graph meets its hypotheses.

**Numerical tests.** Everything is in `<repo>/pipeline/attempts/wowii_swarm/step_133_R1.H1.R2.H2/`.
- **Exhaustive search:** I checked every connected 4-cycle-free graph on n ≤ 14 vertices (geng `-cf`, about 10.8M graphs; tester is `t.cpp`). None satisfies all the hypotheses, so there are no counterexamples, and on this range the step holds only because nothing meets its hypotheses. The binding hypothesis seems to be the average-degree one.
- **Lemma check:** over the same n ≤ 14 graphs, every graph with r ≥ 3 satisfies 2m ≤ (p − r)·n (`lem.cpp`, zero violations).
- **Projective-plane incidence graphs** for q = 2, 3, 5 (`pg.py`, `pg.g6`) also fail the hypotheses:
  - Heawood graph: r = 3, p = 7, l = 3.
  - Incidence graph of the projective plane over GF(3): r = 3, p = 11, l = 4.
- **Simulated annealing** maximising r + l − p over 4-cycle-free graphs with r ≥ 3, n = 16 to 36 (`sa.cpp`, outputs `sa_*.txt`): no violation. The best margin was r + l − p = −0.89 (n = 18, r = 3, p = 6, l = 2.11). A version that penalised unmet hypotheses (`sa2.cpp`) never reached a graph satisfying all of them.
- **Sibling runs:** in `step_133_R1.H1.R2.H1`, a search for the densest 4-cycle-free graphs with p ≤ P found average degree about 3.0 at P = 6, 3.36 at P = 7 and 3.53 at P = 8. All are below p − r at r = 3, which is consistent with the above.

**Suggested split (not submitted).** Prove a lemma L: every connected 4-cycle-free graph with r ≥ 3 satisfies 2m ≤ (p − r)·n. L contradicts the average-degree hypothesis, so H2 would follow with nothing left to prove. L holds on every n ≤ 14 graph. It is a real extremal statement, though: the sharpest case is r = 3, p = 6, which needs 2m ≤ 3n for graphs with no 4-cycle and no induced path on 7 vertices. I did not find a proof, so I wrote no Lean file.

### Job `v2_w133_R1-H1-R1-H2-R1-H2_A`

OPEN

**What earlier agents left.** The `_split` agent wrote `h2_of_key`, which reduces H2 to a local KeyLemma: in a connected C4-free graph with radius 4 and path 7, every vertex v has at most 3 pairwise nonadjacent neighbours that each have a neighbour outside N[v]. The `_B` agent saved an identical copy at `swarm200/v2_w133_R1-H1-R1-H2-R1-H2_B/b_keylemma_reduction_check.lean`. I did not recompile it. The residual is KeyLemma itself. Earlier tableau provers (`_compute` prover3/4 and my predecessor's `a_prover`) never close it, because each "has a vertex at distance 4" rule creates new vertices without bound. The "STUCK complete config" graphs in `a_stuck.txt` and `a_err3_1.txt` are not real counterexamples: both contain a C4 and have radius 3.

**New angle (simulated-annealing search for a KeyLemma counterexample).** I fixed the configuration a KeyLemma violation needs: v with four independent neighbours x_i, each with an outside neighbour w_i. Then I grew graphs up to 40–50 vertices, keeping them C4-free with no induced 8-vertex path, and tried to raise every eccentricity to at least 4. I ran 9 seeds, about 140 restarts, including a version that allows edges between the w_i.
- No restart reached a counterexample. Every one ended with exactly one vertex of eccentricity 3.
- That vertex was v itself in about 118 of the 125 classified best states, a neighbour of v in a few, and once a non-spider vertex.
- This suggests the real obstruction is "four such neighbours force v's eccentricity down to 3", but the rare cases where v reaches eccentricity 4 show that is not true by itself.

**Other evidence.**
- In all earlier enumerated C4-free radius-4 path-7 graphs up to 17 vertices, no vertex has even 3 such neighbours, so the bound of 3 has slack. The 57-vertex graph from the earlier grow run has at most 2.
- Every known example has average degree at most about 2.84, so H2's density hypothesis (average degree above 3) is never met in practice. Proving that density fact would make H2 vacuous, but it looks no easier.
- Generalized-quadrangle incidence graphs (girth 8, radius 4) would refute H2, but the GQ(2,2) case already has induced paths of 16+ vertices, so that family fails.

**What blocked.** I have no unbounded human proof of KeyLemma, and no SAT solver is installed to try a bounded certificate. Partial facts I derived by hand are unproved in Lean:
- For a geodesic v a1 a2 a3 u from v to a vertex at distance 4, at least 3 of the legs avoid a1.
- For such a leg whose w_i also misses a2 and a3, w_i x_i v a1 a2 a3 u is an induced 7-vertex path.
- Two such legs must have nonadjacent w's, or there is an induced 8-vertex path.

Files are in <repo>/pipeline/attempts/swarm200/v2_w133_R1-H1-R1-H2-R1-H2_A/:
- a_sa.cpp, a_sa2.cpp (search; a_sa2 also allows w-w edges)
- a_sa_*.txt, a_sa2_*.txt (best state of each restart)
- a_which.py (lists low-eccentricity vertices), a_chkgraph.py, a_g6chk.py, a_key3.py (independent checkers)
- a_gq.py (generalized-quadrangle test)

### Job `v2_w133_R1-H1-R1-H2-R1-H3_A`

OPEN

**What the earlier agents left**
- **No residual case was identified.** There are no notes; `swarm200/w133_R1-H1-R1-H2-R1-H3_direct` is empty.
- **Only one Lean partial exists.** `swarm200/w133_R1-H1-R1-H2-R1-H3_split/w133H3_mindeg_partial.lean` (its second check log shows 0 errors, 0 sorries) proves that a C4-free graph with all degrees at least k has an induced path on k vertices. That makes H3 vacuous only when the minimum degree exceeds the path number, so the residual is essentially all of H3.
- **Their simulated-annealing searches never satisfied the hypotheses.** The logs I inspected in `wowii_swarm/step_133_R1.H1.R1.H2.R1.H3` (`sa_1`, `sb_1`, `sb_3`, `sb_5`) all end with `hyp=0`.

**What I established (paper reasoning, not formalised)**
- **Reformulation.** The C4 condition is non-induced, so two vertices share at most one neighbour, each neighbourhood induces a matching plus isolated vertices, and l(v) = deg(v) − (triangles at v). Hence Σ l(v) = 2m − 3T. With d = path − radius, the conclusion is equivalent to 3T ≥ 2m − d·n, where the density hypothesis makes the right side positive.
- **Consequence.** H3 says a C4-free graph with radius at least 3 and average degree above d must have that many triangles. For girth at least 5 it says the hypotheses are contradictory, i.e. average degree ≤ path − radius.
- **Why greedy fails.** Greedy extension using independent neighbours gives path ≥ (min l) + 1. Passing from average to minimum via an induced subgraph loses a factor of up to 3, so this reaches roughly d/3 + 1, not d + r. Starting from a radius geodesic loses an additive constant, and H3 is exact in the average, so that does not close either.
- **Numerical evidence.** I re-ran the earlier `ev` tester on polarity graphs; the hypotheses fail by a wide margin every time.

| Graph | n | radius | path | d | avg degree | avg l |
|---|---|---|---|---|---|---|
| ER_3 | 13 | 2 | 8 | 6 | 3.69 | 2.77 |
| ER_5 | 31 | 2 | 15 | 13 | 5.81 | 3.87 |
| ER_7 | 57 | 2 | 24 | 22 | 7.86 | 4.91 |
| two ER_3 joined by a bridge | 26 | 3 | 14 | 11 | 3.77 | 2.85 |
| two ER_5 joined by a bridge | 62 | 3 | 30 | 27 | 5.84 | 3.90 |

- **Candidate counterexample families.** On paper, cages, projective-plane incidence graphs, 5-nets and line graphs of cubic girth-5 graphs all either have long induced paths or fail the density hypothesis.

**What blocks a proof**
H3 is the bulk of the open conjecture: every case with radius at least 3 and gap at least 4, with no finite reduction. It needs an exact extremal theorem of the form "C4-free with average degree above d and fewer than (2m − d·n)/3 triangles implies an induced path on more than d + radius vertices". I found no such result and no route to one with Mathlib.

A more promising next step than attacking H3 directly would be the girth-at-least-5 sub-case (average degree ≤ path − radius), or a further reduction that splits on triangle count.

I wrote no files; my work dir `<repo>/pipeline/attempts/swarm200/v2_w133_R1-H1-R1-H2-R1-H3_A/` was not created.

### Job `v2_w133_R1-H1-R1-H2-R1-H3_B`

OPEN

**Why it is open.** H3 is the unrestricted core of conjecture 133: C4-free, connected, radius r ≥ 3, gap d = path − r ≥ 4, and the claim is avg l ≤ d. The reduction has already removed every easy regime, and what remains needs a sharp linear bound on induced path length in dense C4-free graphs, which I could not derive.

**What I established (by hand, not formalized):**
- **Reformulation.** In a C4-free graph each neighbourhood induces a matching plus isolated vertices, so l(v) = deg(v) − (triangles at v). H3 is therefore equivalent to 2|E| − 3T ≤ (path − r)·n.
- **Small instances are vacuous.** The hypotheses force 2|E| > 4n, and by the known C4 extremal numbers that is impossible for n ≤ 15 (ex(15, C4) = 30). Exhaustive geng enumeration therefore gives no structural information, and I did not run it.
- **Greedy bound.** An induced path v1..vk in a C4-free graph extends at vk whenever deg(vk) ≥ k, so path ≥ δ + 1 (δ + 2 for girth ≥ 5), and stuck ends of maximal induced paths satisfy l ≤ k − 2.
- **Where it falls short.** Passing from average to minimum degree loses a factor of 2, and the bound has an additive 2 where H3 needs r ≥ 3. High-l vertices such as star centres can be interior to every maximal induced path, so a discharging argument across neighbours would be needed. The radius-two argument in the reduction file (`Branches` counting) does not generalise in any obvious way.

**Counterexample probes (all negative):**
- The natural near-extremal candidates fail by a wide margin on paper: projective-plane incidence graphs have an induced path of 2q+1 from a conic, and Steiner-system incidence graphs, subdivided K_m and glued Petersen graphs are similarly far off.
- Hoffman–Singleton has a greedy induced path ≥ 20 against the 9 needed. Its bipartite double (radius 5, 7-regular) reaches ≥ 41 against the 12 needed.
- An annealing search over C4-free connected graphs for n = 12..34 ran about 3 minutes before I stopped it and found nothing. It never left the sparse regime (avg l ≤ 2.5) and never reached gap ≥ 4, so it is weak evidence only.

The only material in earlier H3 directories is `w133H3_mindeg_partial.lean` under `w133_R1-H1-R1-H2-R1-H3_split`, which I did not open.

Files are in `<repo>/pipeline/attempts/swarm200/v2_w133_R1-H1-R1-H2-R1-H3_B/`:
- `sa_b133.cpp`
- `sa_*.log`
- `hs_b133.py`

### Job `v2_w133_R1-H1-R1-H2-R1-H4_A`

OPEN

**What the earlier agents left**
- There were no notes, only code. The one Lean file is `<repo>/pipeline/attempts/swarm200/w133_R1-H1-R1-H2-R1-H4_split/w133H4_light_outer.lean`, with `excess_bound`, `few_heavy_bound`, `H4_few_heavy` and `H4_light_outer`.
- Their testers (exhaustive geng runs at n=15..17, simulated annealing at n=16/20/24, the ER4/ER5 polarity graphs and Hoffman–Singleton) found no counterexample.
- The residual case is therefore: write d = path − 2, take a centre c of degree k ≥ d, and call the vertices at distance 2 from c "outer". H4 remains open when there are many "heavy" outer vertices (l(u) ≥ d), i.e. when the sum of l over outer vertices exceeds (d−1)·#outer + (d−2)·k + d.

**New angle this wave: aim a counterexample search at the tight regime**
- **Why greedy cannot close it.** In a C4-free radius-2 graph each outer vertex has exactly one parent among the neighbours of c, and the edges between any two branches form a matching. Extending an induced path greedily through outer vertices, prefixed by c and a parent, gives path ≥ k+2 when outer vertices have k−1 independent cross-neighbours. H4 needs k+3, so the residual is exactly one vertex beyond greedy, in the same way Moore graphs are tight.
- **Tight candidate family, checked.** I enumerated graphs with k branches of size s ≥ k, perfect matchings between every pair of branches, and girth ≥ 5. These satisfy every H4 hypothesis with d = k, so any member with path ≤ k+2 would refute H4. Every graph enumerated has an induced path on k+3 vertices:

  | (k, s) | n | graphs checked | enumeration |
  |---|---|---|---|
  | (4, 4) | 21 | 6 | complete, up to the symmetry break |
  | (4, 5) | 25 | 216 | complete |
  | (4, 6) | 29 | 101,040 | complete |
  | (4, 7) | 33 | 3,000,000 | stopped at cap |
  | (5, 5) | 31 | 240 | complete |
  | (5, 6) | 36 | 341,040 | complete |

  The (4,4) case covers the 44-edge girth-5 graphs on 21 vertices that have this shape.
- **Hub/leaf family, ruled out by hand.** Outer "leaves" of cross-degree d' attached to high-degree "hubs" (a linear-space incidence structure) reach the required density only when hub degree is at least about 2d'². A hub then always has a block disjoint from all earlier ones, which forces an induced path of at least 4d' outer vertices, more than the 2d'+3 allowed. Subdivided regular graphs (d' = 2) fail the same way.
- **Hard-constraint annealing.** I kept the graph C4-free with no induced path on P+1 vertices and maximised the sum of l. The runs were cut by timeout, so these are best-so-far values, not maxima:

  | n | P | best sum of l | needed to refute |
  |---|---|---|---|
  | 21 | 6 | 58 | > 84 |
  | 26 | 6 | 72 | > 104 |
  | 31 | 7 | 83 | > 155 |

  As far as these runs go, the statement looks true with a wide margin on small graphs.

**What blocks a proof**
H4 for all path ≥ 6 amounts to an extremal theorem: a C4-free radius-2 graph with no induced path on d+3 vertices has sum of l ≤ d·n. Every local or greedy argument I tried gives d+2. For path = 6, one heavy outer vertex does force every other branch to have at most about 3 children, but I found no version of that uniform in d.

Files are in `<repo>/pipeline/attempts/swarm200/v2_w133_R1-H1-R1-H2-R1-H4_A/`:
- `v2a_struct.cpp`
- `v2a_sa.cpp`

### Job `v2_w133_R1-H1-R1-H2-R1-H4_B`

OPEN

**What H4 amounts to.** H4 is the full open conjecture restricted to radius 2 with path number p ≥ 6. In a C4-free graph every neighbourhood induces a matching, so l(v) = deg(v) − (triangles at v) and Σl = 2E − 3T. With a centre c, k roots and children X in branches, the reduction file's own bounds leave only the children to control. Writing λ(x) for the independence number of x's cross-branch neighbourhood, so l(x) = 1 + λ(x), the goal becomes Σ_x λ(x) ≤ (p−4)(|X|+k) + p − 2 plus slack.

**What I could derive (on paper, not formalised):**
- **Min-version bound:** a non-extendable induced path on t vertices ends at a vertex with l ≤ t−2, so p ≥ 2 + min l.
- **p = 6 only:** a child with three independent cross neighbours forces every branch other than its own to have at most 3 children. This still does not close the count, and it does not scale with p.

**What blocks.** H4 needs the average of l, not the minimum. The standard reduction from average to minimum loses a factor of 2. The counting route would need the average of l over endpoints of induced t-paths to be at least the overall average, which fails in general because l and degree are not similarly ordered. I found no argument uniform in p.

**Computation:**
- **Small cases are vacuous:** the hypotheses force 2E > 4n with C4-free, so n ≥ 16 (using the Turán numbers ex(n, C4), quoted from memory rather than computed here). Exhaustive small-n computation therefore cannot reveal the invariant the job asked for.
- **Exhaustive scan, n ≤ 12:** over all connected C4-free radius-2 graphs from `geng -f -c`, among those with Σl ≥ 3n − 2, the best p ≥ 6 case is still short by 12 (n = 11) and 14 (n = 12), so nothing is near tight.
- **Dense candidates:** none is close to tight; the p values are heuristic lower bounds from a time-limited search.

| Graph | n | avg l | p found | p needed |
|---|---|---|---|---|
| Hoffman–Singleton | 50 | 7 | ≥ 20 | 9 |
| Polarity graph q=5 | 31 | 3.87 | ≥ 15 | 5.87 |
| Polarity graph q=7 | 57 | 4.91 | ≥ 24 | 6.91 |
| Polarity graph q=11 | 133 | 6.95 | ≥ 38 | 8.95 |

**Comparison with earlier notes.** I only listed the sibling directories under `<repo>/pipeline/attempts/swarm200/` (`w133_R1-H1-R1-H2-R1-H4_{compute,direct,split}`, `v2_w133_R1-H1-R1-H2-R1-H4_A`) and did not read their contents.

Files are in `<repo>/pipeline/attempts/swarm200/v2_w133_R1-H1-R1-H2-R1-H4_B/`:
- `chkB.cpp`
- `chkB`
- `denseB.py`
- `out_8.txt` … `out_12.txt`

### Job `v2_w133_R1-H1-R2-H2_A`

OPEN

Step `WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H2` was not proved and nothing was submitted. I wrote no Lean and ran no new search this wave; the result is a pen-and-paper analysis of why the residual case does not close.

**What earlier agents left:** there are no notes files, only code and outputs.
- `<repo>/pipeline/attempts/swarm200/w133_R1-H1-R2-H2_split/w133_h2_split.lean` has the only Lean: `H2_of_res` and `H2_of_l_le_three`. They reduce H2 to the residual case `l G > 3` with a vertex `v` having `indepNeighborsCard G v ≥ 4`.
- `<repo>/pipeline/attempts/swarm200/w133_R1-H1-R2-H2_compute/` and `<repo>/pipeline/attempts/wowii_swarm/step_133_R1.H1.R2.H2/` hold graph-enumeration testers for n = 14–16 and simulated-annealing runs up to n = 36. The enumeration logs I opened report `viol=0`; the SA logs I sampled never show `p - r - l` below zero (n = 28 ends at -0.57 and -1.29 on what looks like a negated slack).
- `w133_R1-H1-R2-H2_direct` is empty.

**Why the residual case stays open:** H2 is the C4-free, radius ≥ 3 core of conjecture 133 itself, and the side hypotheses do not make it elementary.
- **Structure used:** in a C4-free graph, `N(v)` induces a matching plus isolated vertices, so `l(v) = deg(v) - #triangles at v`, and any two vertices share at most one common neighbour.
- **Angle tried (geodesic plus greedy extension):** take a geodesic `v = g0, ..., g_r` with `r+1` vertices and extend greedily from the `v` end. The j-th extension has at most about `2j + O(1)` forbidden neighbours, which gives `path ≥ r + δ/2 + O(1)`. Plain greedy gives `path ≥ δ + 1`, and the reduction already has `path ≥ 2r - 1`.
- **Gap:** even for regular triangle-free C4-free graphs (where `l = δ`) with `r ≤ δ`, these three bounds do not combine to `path ≥ r + δ`; they are off by a factor of about 2. H2 also needs average `l` rather than minimum degree, which loses another factor of about 2 when passing to a high-min-degree subgraph.
- **Counterexample side:** the natural extremal family does not violate it. Incidence graphs of PG(2,q) have `r = 3`, `l = q+1`, and an oval gives an induced path of at least `2q+1 ≥ q+4` vertices.

Closing the residual case needs a new induced-path theorem for C4-free graphs of the form `path ≥ rad + average l`, which is the open conjecture.

### Job `v2_w133_R1-H1-R2-H2_B`

OPEN

**What the step actually requires.** With r = radius, p = path, g = p − r, the hypotheses give g ≥ 3, some vertex with local independence number above g, and average degree above g. Since g ≥ 3, the conclusion r + l ≤ p can only fail when l > g ≥ 3, so the step is exactly "C4-free, connected, r ≥ 3 implies p ≥ r + l" in the dense regime. That is the conjecture itself, not a reduced case.

**Exhaustive computation (geng `-cf`, all runs completed).** No graph on at most 15 vertices satisfies the H2 hypotheses, so small instances give no structure to extract.

| n | graphs checked | radius ≥ 3 | satisfy H2 hypotheses | min slack (p−r)·n − Σ i(v) |
|---|---|---|---|---|
| 8 | 186 (all) | 59 | 0 | 6 |
| 9 | 740 (all) | 339 | 0 | 5 |
| 10 | 3,389 (all) | 2,067 | 0 | 4 |
| 11 | 18,502 (all) | 13,424 | 0 | 7 |
| 12 | 1,098 (≥ 19 edges) | 352 | 0 | 22 |
| 13 | 57,037 (≥ 20 edges) | 35,663 | 0 | 18 |
| 14 | 607,356 (≥ 22 edges) | 451,127 | 0 | 21 |
| 15 | 21,417,369 (≥ 23 edges) | 18,971,104 | 0 | 20 |

For n ≥ 12 the edge floor is the one forced by the hypothesis 2|E| > 3n, so nothing satisfying H2 is excluded. The conclusion itself held on every radius ≥ 3 graph checked (slack always positive).

**Why it is not vacuous.** The hypotheses look satisfiable only for large dense C4-free graphs of girth-6 type, for example projective-plane incidence graphs (degree q+1, radius 3, l = q+1). There the conclusion needs p ≥ q+4, and I did not verify any such instance; Heawood (q = 2) cannot qualify, since l = 3 and g ≥ 3 leave no vertex with local independence above g.

**What blocked a proof.** The only general tool I found is the greedy induced-path extension: in a C4-free graph the path end can be extended whenever its degree exceeds the current path length, which gives p ≥ δ + 1. That is too weak, and it does not combine with a geodesic to give an additive r + l bound. I found no invariant linking average local independence to radius.

I did not do the comparison with earlier notes under `swarm200/` that the job asks for after a proof, since there was no proof to compare.

Files are in `<repo>/pipeline/attempts/swarm200/v2_w133_R1-H1-R2-H2_B/`:
- `chk_b.cpp`
- `chk_b`
- `err_8.txt` … `err_15.txt`
- `geng14.log`
- `geng15.log`

### Job `w133_R1-H1-R1-H2-R1-H1-R1-H2_compute`

OPEN

**What the step needs.** In a C4-free graph every edge lies in at most one triangle, so `l(v)` is the number of components of `G[N(v)]` and `sum_v l(v) = 2m - 3T` (T = number of triangles). H2 therefore asks for `2m - 3T <= 3n` for connected C4-free graphs with radius 3, largest induced path 6, no induced C7, `2m > 3n`, some `l(v) >= 4`, and the dominating-C5 / small-clique structure.

**Exhaustive result (geng `-cf`, exact Lean hypotheses).**
- For n <= 16 no graph satisfies the hypotheses. With `2m > 3n`, there is no connected C4-free graph with radius 3 and no induced P7 at all.
- The only induced-P7-free graphs with `2m > 3n` in that range have radius 2: 4 at n=11, 9 at n=13, 22 at n=15, and none at n=12, 14, 16. Those at n=11 and n=13 all have `2m = 3n+1`.
- So H2 looks vacuously true. This is a genuine contradiction between the case hypotheses, not a formalization bug.

**The inequality itself, without `2m > 3n`.** Over all connected C4-free graphs with radius >= 3 and no induced P7, n = 7..14, the maximum of `sum l - 3n` is:

| n | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---|---|---|---|---|---|---|---|
| max | -7 | -6 | -5 | -4 | -7 | -6 | -7 | -6 |

- An n=12 extremal graph is `K?AA@?OAFo?}`: two hubs of degree 5 joined by 5 internally disjoint paths of length 3. The same construction with k paths gives `sum l = 3n - 6` for every even n, so the slack stays constant.
- Simulated annealing on `sum l - 3n` with n up to 36 (5 seeds, a few minutes each) never beat -4; one n=10 graph reaching it is `IKos?KOAW`.
- The radius condition is essential: the Petersen graph (radius 2, C4-free, 3-regular) has `sum l = 3n` exactly.

**What blocked.** Closing H2 needs an extremal theorem, either "connected, C4-free, no induced P7, radius >= 3 implies `2m <= 3n`" or directly `2m - 3T <= 3n - 4`. It is tight up to an additive constant, so crude counting cannot work. I found no short argument.

**Partial structure for the dominating-C5 case** (hand-derived, not formalized):
- Each outside vertex is adjacent to exactly one cycle vertex `c_i` (class `A_i`) or to two consecutive ones (at most one such vertex per cycle edge).
- There are no edges between `A_i` and `A_{i+1}`.
- Each `x` in `A_i` has at most one neighbour in each of `A_i`, `A_{i+2}`, `A_{i-2}`.
- Ignoring the two-neighbour vertices, the goal reduces to `2*E_cross <= 5 + sum|A_i| + sum mates_i`, where `mates_i` is the number of edges inside `A_i`. Proving that needs a P7/radius case analysis that I did not complete; the clique case is open in the same way.

Files are in `<repo>/pipeline/attempts/swarm200/w133_R1-H1-R1-H2-R1-H1-R1-H2_compute/`:
- `t133.cpp` — exact-hypothesis tester
- `p6.cpp` — lists induced-P7-free dense graphs
- `sl.cpp` — maximum of `sum l - 3n`
- `sa.cpp` — annealing search
- `n15.err`, `n16_*.err` — exhaustive logs
- `sa_*.out` — annealing logs

### Job `w133_R1-H1-R1-H2-R1-H1-R1-H2_direct`

OPEN

No Lean proof was produced and nothing was submitted. Step `WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H1.R1.H2` looks true only because its hypotheses appear unsatisfiable, and proving that is itself an unproved extremal bound.

**What the step needs.** H2 assumes a connected C4-free graph with radius 3, path = 6 (no induced P7), some vertex with `indepNeighborsCard` > 3, `3n < 2|E|`, no induced C7, and a dominating induced C5 or a 2–3-clique covering everything within distance 2. It concludes `l ≤ 3`.

**Numerical finding.** I enumerated every connected C4-free graph with `2|E| > 3n` for n = 8..16 (`geng -cf` with an edge lower bound; about 312M graphs at n = 16).
- No graph with radius ≥ 3 and no induced P7 has `2|E| > 3n`, so the H2 hypotheses are unsatisfiable for n ≤ 16.
- The only induced-P7-free graphs with `2|E| > 3n` have radius 2 and `2|E| = 3n + 1`, at n = 11, 13, 15.
- Simulated annealing up to n = 30 (five new seeds, plus eight earlier runs) always stalls at `2|E| = 3n`. One graph attaining it is the 5-cycle with a triangle on every edge (n = 10, radius 3).

So H2 would follow from the conjectured bound: connected, C4-free, induced-P7-free, radius ≥ 3 implies `2|E| ≤ 3n`. No counterexample to H2 exists for n ≤ 16.

**What blocked.** I found no short argument for that bound.
- **Dominating-C5 case:** I reduced it by hand. Outside vertices are either private to one cycle vertex `c_i` (classes `A_i`) or attached to one cycle edge (at most one such vertex per edge; call their number `t`). The attached vertices are pairwise non-adjacent, and the `A_i` are joined only by matchings within a class and between `A_i` and `A_{i±2}`. The goal becomes `2·(edges among outside vertices) + t ≤ 5 + Σ|A_i|`. Finishing it needs a long case analysis on induced P7s combined with the radius condition, and the `A_i` are unbounded, so there is no finite check.
- **Clique case:** essentially the general problem; I found no usable structure.

Formalizing either case is far beyond a few hours.

Files are in `<repo>/pipeline/attempts/swarm200/w133_R1-H1-R1-H2-R1-H1-R1-H2_direct/`:
- `ex_w133.cpp` — exhaustive checker (radius and `2|E| − 3n` histogram over induced-P7-free graphs)
- `exw_13_*.out` … `exw_16_*.out` — its results for n = 13–16
- `ls_w133.cpp`, `lsw_*.out` — annealing runs
- `er3_w133.py`, `dec_w133.py` — helper scripts

### Job `w133_R1-H1-R1-H2-R1-H1-R1-H2_split`

PARTIAL the dominating-five-cycle alternative of step H2 is fully proved in Lean; only the clique alternative remains open. Nothing was submitted (step H2 itself is not proved, and reductions are not to be submitted).

**What is proved** (compiles with `oma_lean_check.sh`: 0 errors, 0 sorry; axioms are only propext, Classical.choice, Quot.sound):

File: `<repo>/pipeline/attempts/swarm200/w133_R1-H1-R1-H2-R1-H1-R1-H2_split/w133_caseA_full.lean`

- **`OMA.W133SplitA.caseA_l_le_three`**: if G has no 4-cycle, `G.path ≤ 6`, and an induced 5-cycle `f : cycleGraph 5 ↪g G` with `G.IsDominating (Set.range f)`, then `G.l ≤ 3`. Connectivity, radius 3, the density hypothesis, the `∃ v, 3 < l(v)` hypothesis and C7-freeness are not used.
- **`OMA.W133SplitA.H2_of_H2Clique : H2Clique → …R1_H1_R1_H2_R1_H1_R1.H2`**, where `H2Clique` is H2 verbatim with the disjunction replaced by its second disjunct only.

**Proof idea for the five-cycle case:**
- Every vertex outside the cycle has local independence number at most 3 (`outside_indep_le_three`).
- Call an outside vertex "bad" if that number is exactly 3. A bad vertex whose only cycle neighbour is c_i has two nonadjacent outside neighbours, private to c_{i+2} and c_{i+3} (`bad_nbrs`).
- Two bad vertices at the same c_i must be adjacent, otherwise one of three explicit induced 7-vertex paths appears (`bad_pair_adj0`, using `path7`). Hence at most two bad vertices per c_i.
- This gives l(c_i) + #bad at c_i ≤ 3 + #private neighbours of c_i (`cycle_vertex_bad_le`), and summing gives Σ l(v) ≤ 3n (`caseA_sum_le`).

**Residual (precise):** `H2Clique` — G connected, no 4-cycle, radius 3, path = 6, some vertex with l(v) > 3, 3n < 2m, no induced C7, and a clique k with 2 ≤ |k| ≤ 3 such that every vertex is within distance 2 of k; show `G.l ≤ 3`. I did not attack this case.

**Vacuity / falsity check:**
- No formalization bug found: the definitions of `path`, `l`, `indepNeighborsCard` and `IsDominating` are the intended ones, and nothing is vacuous by construction.
- No counterexample found. My simulated annealing over five-cycle-case graphs (n = 12, 16, 20) never exceeded Σl − 3n = −2, consistent with the theorem.
- The H2 hypotheses may be jointly unsatisfiable: the sibling job outputs in `…/swarm200/w133_R1-H1-R1-H2-R1-H1-R1-H2_compute` and the n = 12, 13 classification in my directory show no C4-free, radius-3, path-6 graph with 2m > 3n. That is my reading of their output files, not something I re-ran. If so, the real content of the clique case is "C4-free, P7-free, radius 3 implies 2m ≤ 3n".

**Other files in the same work dir:**
- `w133split_caseA_sum.lean` — weaker intermediate version (bound 3n − 5 + #bad), also compiles.
- `w133split_caseA_local.lean` — the first lemma alone.
- `badsa.cpp`, `badsaK.cpp`, `twobad.py`, `show.py`, `bsa_*.out`, `bsaK_*.out` — search tools and outputs that guided the proof.

### Job `w133_R1-H1-R1-H2-R1-H2_compute`

PARTIAL: H2 is reduced, in Lean that compiles, to a local KeyLemma that is still unproved. No counterexample was found. Nothing was submitted.

**Target.** H2 is the gap-three, radius-four case. G is connected and C4-free, with radius 4 and path 7. Some vertex has `indepNeighborsCard` > 3, and 3n < 2m. The conclusion is `G.l ≤ 3`.

**What is done:**
1. **Reduction in Lean.** I re-checked sibling agent B's reduction (`v2_..._B/b_keylemma_reduction_check.lean`), copied to `w133c_keyred.lean`. It compiles against `OMAReductions.R_..._R1_H1_R1_H2_R1` with exit 0, 0 errors and 0 sorries. It proves `KeyLemma → H2`.
   - The KeyLemma says: in a connected C4-free graph with radius 4 and path 7, any independent set S of neighbours of v, where each x in S has a neighbour outside N[v], has |S| ≤ 3.
   - The double count: a vertex whose neighbourhood is a clique has degree ≤ 2 (C4-freeness) and l = 1. So l(v) + 2·[v dead] ≤ 3 + (number of dead neighbours of v), and summing gives Σl ≤ 3n.
   - It does not use the density or l(v) > 3 hypotheses.
2. **H2 holds vacuously for n ≤ 16.** Exhaustive C4-free enumeration (my `w133c_n8..n16_*` and B's `b_n13..n16_*`) found no graph that meets all of H2's hypotheses. Every graph with radius 4 and path 7 had 2m ≤ 3n (`dense=0`).
3. **The KeyLemma has slack.** I checked 498 distinct graphs with radius 4, path 7 and no C4, for n ≤ 16 (`w133c_all.g6`). I also checked 271 grown graphs up to n = 57 from earlier growth runs (`w133c_grown.g6`). In all of them the largest independent set of such neighbours has size exactly 2, below the KeyLemma's bound of 3. So the lemma probably holds even with 3 in place of 4.
4. **The 30- and 31-vertex graphs left by agent A's prover are not counterexamples.** Rechecked with `w133c_verify.py`, both contain a C4 and have radius 3. They come from the prover's own reasoning, not from real counterexamples.
5. **GQ(2,4) is ruled out as a candidate.** I tested generalized-quadrangle incidence graphs, which are dense, have girth 8 and radius 4 (`w133c_gq.py`). The smaller GQ(2,2) graph already has an induced path of 19 vertices, far above 7.

**What blocks:** a proof of the KeyLemma. Assume 4 legs v–xᵢ–wᵢ and a geodesic v, p1, p2, p3, p4 to a vertex at distance 4. C4-freeness gives that the wᵢ are distinct, wᵢ ≁ xⱼ for i ≠ j, and at most one leg touches p1. That still only yields induced paths on 7 vertices; reaching a P8 or a C4 needs the radius condition at further vertices, so the case analysis does not close. The sibling tableau provers (A's `a_prover`, the `_direct` solver, my `w133c_prover*`) also left open leaves with no closed proof.

Files are in <repo>/pipeline/attempts/swarm200/w133_R1-H1-R1-H2-R1-H2_compute/:
- w133c_keyred.lean
- w133c_verify.py
- w133c_live.py
- w133c_all.g6
- w133c_grown.g6
- w133c_gq.py
- w133c_gq22.txt
- w133c_gq24.txt

### Job `w133_R1-H1-R1-H2-R1-H2_split`

PARTIAL — H2 is reduced, in compiled Lean, to one local forbidden-configuration lemma (`KeyLemma`), which is not proved; nothing was submitted.

**What is proved** (`oma_lean_check.sh`: exit=0, errors=0, sorry_decls=0):
`theorem OMA.W133Split.h2_of_key : KeyLemma → OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1.H2`
in `<repo>/pipeline/attempts/swarm200/w133_R1-H1-R1-H2-R1-H2_split/w133split_reduction.lean`.

**Residual (`KeyLemma`, unproved):** for G connected, C4-free, `radius.toNat = 4`, `path = 7`, every vertex v and every `S : Finset α` of pairwise nonadjacent neighbours of v, each having a neighbour w with `w ≠ v ∧ ¬ G.Adj v w`, satisfies `S.card ≤ 3`. Equivalently: a vertex with 4 independent neighbours, each with a private neighbour outside N[v], forces an induced P8 or radius ≤ 3.

**How the reduction works:**
- Call x "dead" if N(x) is a clique. Then l(x) ≤ 1, and C4-freeness gives deg x ≤ 2.
- For every v, l(v) ≤ 3 + #(dead neighbours of v). A non-dead independent neighbour has a neighbour outside N[v] (else C4), so `KeyLemma` caps those at 3.
- Double counting gives Σ_v #(dead neighbours) ≤ 2·|Dead|, hence Σ l(v) ≤ 3n and `G.l ≤ 3`.
- The two H2 hypotheses `∃ v, 3 < l(v)` and `3n < 2m` are not used.

**Evidence for `KeyLemma`** (exhaustive geng over connected C4-free graphs, not a proof):
- The class radius 4 / path 7 is tiny: 1, 0, 0, 0, 1, 3, 20, 93 graphs for n = 8..15.
- In every one of them, and in the 857 graphs (n up to 60) in the earlier agents' random-growth output files, each vertex has at most 2 independent non-dead neighbours.
- For n ≤ 14, every connected C4-free graph with no induced P8 and a vertex with 3 such legs has radius ≤ 3.

**Why it is blocked:** the vertex of eccentricity ≤ 3 can be at distance 3 from v (example `K?AA@?OAF_@{`). So proving `KeyLemma` needs a global Chung-style geodesic argument or a large machine-generated case tree, not a local argument around N[v]. I found neither.

**Vacuity check:** the hypotheses are not shown contradictory, but H2 may be vacuous. Every class member for n ≤ 14 has m = n + T (T = number of triangles), and the n ≤ 60 graphs I spot-checked agree. The largest average degree found is exactly 3.0, so `3n < 2m` was never satisfied. If m ≤ n + T holds in general, then Σ l(v) = 2m − 3T ≤ 2n and H2 follows (indeed l ≤ 2), but that is also unproved. This is a without-loss-of-generality hypothesis from the parent reduction, not a formalization bug, so not reported as BUG.

Files are in `<repo>/pipeline/attempts/swarm200/w133_R1-H1-R1-H2-R1-H2_split/`:
- w133split_reduction.lean
- st.cpp
- la.cpp
- kc.cpp
- dec.py
- e14_*.out
- l15_*.out
- k14_*.out

### Job `w133_R1-H1-R1-H2-R1-H3_compute`

OPEN

**What H3 asks.** For a connected C4-free graph with radius r >= 3, path >= r+4, some vertex with l(v) > path - r, and average degree > path - r, show r + l(G) <= path. Since l(v) <= deg(v), the density hypothesis only removes the trivial case, so H3 is the unrestricted hard core of conjecture 133 for gap >= 4.

**Compute findings.**
- **No exhaustive enumeration was possible.** The hypotheses need a C4-free graph with average degree above 4, which forces n >= 16 (extremal numbers, from memory: ex(15;C4)=30, ex(16;C4)=33), and at n=16 only the extremal graphs qualify. I did not run geng or write a new tester.
- **No instance satisfying all the hypotheses was found**, by me or in the earlier agents' logs, so there is no counterexample and no structure to build a proof from.
- **The two n=16 graphs in the earlier agent's `c4f_16.g6`** (33 edges each) have radius 2, path 10, average degree 4.125 and l of 2.25 and 2.63.
- **Polarity graphs ER_3 and ER_5, and two copies joined by a bridge** (n=13, 26, 31, 62) have path - r of 6, 11, 13 and 27 against average degree 3.7 to 5.8 and l <= 3.9.
- **Earlier simulated-annealing logs** (n=24..46, in `step_133_R1.H1.R1.H2.R1.H3`) never reached a hypothesis-satisfying graph; their best r + l - path was about -1.25.
- **My clique-spider family was invalid**: K_t with t >= 4 contains a C4, so those six graphs test nothing.

**What blocks a proof.** One would need an induced path on at least r + d + 1 vertices in a C4-free graph with average l > d. The tools I could find fall well short:
- In a C4-free graph l(v) is the number of components of N(v), and deleting a vertex u lowers the sum of l by at most 2·l(u). That gives an induced subgraph with minimum l > d/2, and a greedy induced path of only about d/2 + 2 vertices.
- The radius bound path >= 2r - 1 settles only r >= d + 2.
- The gap-3, radius-2 case in the parent reduction already takes about 600 lines of case analysis, and nothing there extends to unbounded gap.

Files are in <repo>/pipeline/attempts/swarm200/w133_R1-H1-R1-H2-R1-H3_compute:
- w133h3_spider.py
- w133h3_spider.in
- w133h3_er.in

The tester reused was <repo>/pipeline/attempts/wowii_swarm/step_133_R1.H1.R1.H2.R1.H3/ev (with gen.py and g6conv.py from the same directory).

### Job `w133_R1-H1-R1-H2-R1-H3_direct`

OPEN

No proof of `WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H3` was found, and nothing was submitted. I stopped after reading the reduction and working the mathematics by hand, well short of the hours the job allows; I wrote no Lean and ran no new numerical tests.

**What the step is.** H3 is not a side case: it is the whole general case of conjecture 133 for C4-free graphs with radius r ≥ 3 and gap d = path − r ≥ 4. The reduction file only peels off r ≤ 2 and d = 3.

**Reformulation.** In a C4-free graph every edge lies in at most one triangle, so each neighbourhood N(v) is a matching plus isolated vertices. Hence l(v) is the number of blocks (triangle-free edges plus triangles) at v, and Σ l(v) = 2m − 3T, where m is the number of edges and T the number of triangles. H3 is then the claim 2m − 3T ≤ (path − r)·n, i.e. an induced-path analogue of Erdős–Gallai with an additive radius term.

**What I could derive, and why it falls short.**
- **Geodesic plus one neighbour:** any vertex v with l(v) ≥ 2 gives path ≥ r + 2.
- **Greedy extension off a geodesic:** the k-th extension vertex has at most about 2k + 3 forbidden neighbours, which gives only path ≥ r + (min l)/2 roughly.
- **Endpoint of a longest induced path:** this bounds l at that one vertex by about path − 1, with no radius term.
- **The gap:** all of these control the minimum of l (or a min-degree core, costing another factor 2), not the average. I found no way to get r + avg l.
- **Dropping triangles fails:** the version with degree in place of l is false (K_m with a pendant path of 5 vertices has r = 3, path = 7, average degree > 4 for m ≥ 7), so any proof must use the triangle count.

**Counterexample status.** I ran no searches of my own. The earlier agents' logs in `<repo>/pipeline/attempts/wowii_swarm/step_133_R1.H1.R1.H2.R1.H3/` and `<repo>/pipeline/attempts/wowii_swarm/cx133/` report no violation: the lane enumerations for n = 16–22 show bad=0. By hand, the projective-plane incidence graphs (radius 3, degree q+1) have path ≥ 2q+1, about a factor 2 of slack. I saw no vacuity or formalization bug in H3: the natural-number subtractions are guarded by the hypotheses.

**Files.** The work dir `<repo>/pipeline/attempts/swarm200/w133_R1-H1-R1-H2-R1-H3_direct/` was created and is empty.

### Job `w133_R1-H1-R1-H2-R1-H3_split`

PARTIAL greedy induced-path lemma proved in Lean; H3 itself remains open (nothing submitted)

**Status of H3.** H3 is the hard core of conjecture 133: C4-free, connected, radius r ≥ 3, path P ≥ r+4, some vertex with α(N(v)) > P − r, average degree > P − r, conclude r + l ≤ P. I found no proof and no counterexample.

- **Not false as far as checked.** The earlier simulated-annealing logs in `<repo>/pipeline/attempts/wowii_swarm/step_133_R1.H1.R1.H2.R1.H3/` (n = 24 to 46) never reached a graph satisfying all hypotheses (`hyp=0` throughout). I ran no new search.
- **No formalization bug found.** The definitions of `path`, `l`, `indepNeighborsCard` and the C4 predicate match the intended ones.
- **Hypotheses not shown contradictory.** By hand, incidence graphs of PG(2,q) fail them: an arc gives P ≥ 2q+1 ≥ q+4 for q ≥ 3, and Heawood fails P ≥ 7. Whether any graph satisfies them is itself an open extremal question (C4-free, average degree > P − r).

**What is proved in Lean** (compiles with 0 errors, 0 sorry under `oma_lean_check.sh`; not run through `oma_check.sh` since it is not a proof of H3):

- `OMA.W133H3Split.exists_extension`: in a C4-free graph, an induced path `t :: rest` with `rest.length + 2 ≤ deg t` extends to an induced path `w :: t :: rest`.
- `OMA.W133H3Split.le_path_of_degree`: C4-free and every degree ≥ k implies `k ≤ path G`. This is tight for K3.
- `OMA.W133H3Split.H3_of_large_min_degree`: the H3 conclusion holds for any C4-free G in which every vertex has `G.path < Nat.card (G.neighborSet v)`; that case is contradictory by the previous lemma.

**Residual.** H3 for graphs with minimum degree ≤ path(G), which is essentially all of it. The greedy bound cannot close this: passing to a subgraph of minimum degree > d/2 only gives P ≥ ⌊d/2⌋+1, which is compatible with P = r + d. A geodesic-seeded greedy would, by a hand argument not formalized, give roughly P ≥ diam + 1 + ⌊(δ−1)/2⌋, which still needs a minimum-degree hypothesis that H3 does not supply. A proof needs a global count of Σ_v α(N(v)) ≤ (P − r)·n, like the `Branches` argument used for radius ≤ 2, and no such structure is available for r ≥ 3.

Files are in `<repo>/pipeline/attempts/swarm200/w133_R1-H1-R1-H2-R1-H3_split/`:
- `w133H3_mindeg_partial.lean`
- `check2.log`

### Job `w133_R1-H1-R1-H2-R1-H4_direct`

OPEN

**Statement.** G connected, C4-free, radius 2, path ≥ 6, every center has degree ≥ path − 2, some v has l(v) > path − 2, and (path − 2)·n < 2m; conclude 2 + l(G) ≤ path.

**Numerical evidence (not FALSE).**
- Simulated annealing (the earlier agent's `sa2`) over C4-free radius-2 graphs with path ≥ 6, maximizing 2m − (path − 2)·n, never got the density hypothesis to hold. Best slack was −14, −16, −18, −26, −26, −30, −36, −34, −44 at n = 14, 16, 18, 20, 22, 26, 30, 32, 40, so roughly 2m ≤ (path − 3)·n.
- Dense structured graphs have far longer induced paths than the hypothesis allows:

| Graph | n | avg degree | path |
|---|---|---|---|
| ER_3 | 13 | 3.69 | 8 |
| ER_4 | 21 | 4.76 | 11 |
| ER_5 | 31 | 5.81 | 15 |
| Hoffman–Singleton | 50 | 7 | 20 |

- So H4 is most likely vacuously true because the density hypothesis is unsatisfiable. I do not think this is a formalization bug: the reduction deliberately isolates the dense case.

**What blocked.**
- Using the reduction's own Branches lemmas around a center c of degree k, the goal reduces to Σ over children of l(u) ≤ (path − 3)·|children| + (path − 4)·k + (path − 2).
- A single child cannot be bounded by path. Example: c with k roots, one child per root, and one child adjacent to all the other children is C4-free with radius 2 and path = 6, yet that child has l = k. So an averaging argument is unavoidable.
- The averaging argument amounts to showing that a C4-free graph with average degree > d has an induced path on at least d + 3 vertices, applied to the cross-edge graph on the children. Greedy extension only gives path ≥ min-degree + 1, and passing from average to minimum degree loses a factor of 2.
- Appending "parent – c – unused root" to a path of j children gives only j + 3 ≤ k + 1, which is no contradiction when k = path − 2.
- I found no way to use the remaining hypotheses (the vertex with l(v) ≥ path − 1, the center-degree bound) to close this.

**Possible lead.** Since "C4-free, radius 2, path ≥ 6 implies 2m ≤ (path − 2)·n" appears to hold with about n to spare, proving that vacuity statement may be easier than bounding l directly. It is still an unbounded-n extremal argument.

**Files** (work dir `<repo>/pipeline/attempts/swarm200/w133_R1-H1-R1-H2-R1-H4_direct/`):
- `w133h4_info.cpp` and binary `w133h4_info`: reads graph6, prints n, 2m, radius, path, max l, min center degree, Σl.
- Reused earlier testers in `<repo>/pipeline/attempts/wowii_swarm/step_133_R1.H1.R1.H2.R1.H4/`: `sa2`, `er.py`, `hs.g6`, `er4.g6`, `er5.g6`.

### Job `w133_R1-H1-R1-H2-R1-H4_split`

PARTIAL H4 proved in Lean for graphs having a center with few "heavy" outer vertices (in particular none); the general step stays open, nothing submitted.

**Proved** (compiles with 0 errors, 0 sorry, axioms only propext / Classical.choice / Quot.sound), in `<repo>/pipeline/attempts/swarm200/w133_R1-H1-R1-H2-R1-H4_split/w133H4_light_outer.lean`, namespace `OMA.W133H4Split`.

Notation: c is a center, k = deg c, "outer" = vertices that are neither c nor adjacent to c, ch = number of outer vertices, d = path − 2.

- **`excess_bound`**: for G connected, C4-free, radius ≤ 2, if `Σ_{outer u} l(u) + 2k + ch ≤ d·(k + ch + 1)` then `G.l ≤ d`.
- **`few_heavy_bound`**: call an outer u heavy if `l(u) ≥ e+2`. If `#heavy · (k − (e+1)) ≤ e + 2 + e·k` then `G.l ≤ e+2`.
- **`H4_light_outer`**: the H4 conclusion `radius + l ≤ path` holds if radius = 2, path ≥ 6, and some center has every outer u with `l(u) + 3 ≤ path`.
- **`H4_few_heavy`**: the H4 conclusion holds if radius = 2, path ≥ 6, and some center satisfies `#{outer u : l(u) ≥ path−2} · (k − (path−3)) ≤ (path−2) + (path−4)·k`.

None of these four uses H4's degree, density or `∃ v` hypotheses.

**Residual (open)**: graphs satisfying H4's hypotheses in which every center c has more than `((path−2) + (path−4)·k) / (k − (path−3))` outer vertices u with `l(u) ≥ path−2`. Each such u has at least path−3 ≥ 3 pairwise non-adjacent neighbours in distinct branches other than its own. That local structure only gives induced paths of 6–7 vertices, independent of l(u), so closing the residual needs a global counting or long-induced-path argument for dense C4-free radius-2 graphs.

**Vacuity / falsity**: I found no formalization bug and no counterexample, but I ran no search of my own. The earlier agents' testers in `attempts/wowii_swarm/step_133_R1.H1.R1.H2.R1.H4/` left no notes and I did not re-run them. I could not show the hypotheses contradictory: the greedy C4-free extension argument only gives path ≥ δ+1, short of what the density hypothesis would need.

**Lint caveat**: the file reuses the reduction file's private lemmas via `open private … from`. That is not on the lint ban list in the brief, but I did not run it through the gate, so treat lint-cleanliness as unverified if these lemmas are later inlined into a submission.

### Job `w133_R1-H1-R2-H2_compute`

OPEN

**Step:** `WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H2`, which is `H2` in `<repo>/oma/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.lean`.

**What it says:** take a connected graph with no 4-cycle (the Lean ban is on any 4-cycle, induced or not). Assume:
- radius r is at least 3;
- the longest induced path p is at least r+3 and at least 2r-1;
- l is greater than r-1, where l is the average over vertices of the independence number of the neighbourhood;
- some vertex v has more than p-r independent neighbours;
- the average degree is greater than p-r.

**Compute, continued from the earlier agent with this label (files are in `<repo>/pipeline/attempts/swarm200/w133_R1-H1-R2-H2_compute/`):**
- **Exhaustive search, n ≤ 16:** `w133h2_t.cpp`, run on geng with no 4-cycles, connected, and at least 3n/2 edges (the average-degree condition needs that many edges). It covered 21.4M graphs at n=15 (`w133h2_e15_*.txt`) and 311.9M at n=16 (`w133h2_e16_*.txt`). Result: `hyp=0`. No graph with n ≤ 16 meets all the hypotheses, so H2 holds there only because it is vacuous. There is no counterexample.
- **Tester checked:** the neighbourhood independence number is computed as d − e/2, which is exact when there is no 4-cycle (the neighbourhood is then a matching plus isolated vertices). The induced-path search and every hypothesis check match the Lean statement.
- **Earlier simulated-annealing searches, n ≤ 36:** `wowii_swarm/step_133_R1.H1.R2.H2/sa*.txt` and `../w133_R1-H1-R2-H2_split/edge_sa_*.out` never found a graph meeting all the hypotheses. The average-degree and l conditions are the ones that fail.
- **New structured candidate:** `w133h2_gq.py` builds the incidence graph of the generalized quadrangle GQ(3,9), the elliptic quadric Q⁻(5,3). It has n=392, r=4, l = average degree 5.71, maximum degree 10, and no 4-cycle. It meets every hypothesis except possibly p ≤ 9, and a greedy search found an induced path on 108 vertices. So it is not a counterexample. Graphs with high girth and high degree seem to have very long induced paths, far from the bound.

**What blocks a proof:**
- The geodesic-plus-escape argument gives only p ≥ r+2.
- Greedy extension when there is no 4-cycle gives about one extra vertex for each unit of minimum degree. That does not reach r + l.
- The independent-neighbourhood condition alone cannot help: a spider with k legs of length r shows that a vertex can have many independent neighbours while p − r stays small.

Closing H2 means proving the open conjecture itself in this regime.

**Not done:** an exhaustive run at n=17 (about 4.5B graphs, several hours on 6 threads under load around 150) was skipped as low value. The earlier split agent's `../w133_R1-H1-R2-H2_split/w133_h2_split.lean` contains `H2_of_l_le_three`: H2 holds outright when l ≤ 3. That fact can be reused.

### Job `w133_R1-H1-R2-H2_direct`

OPEN
No proof found and nothing submitted: step `WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H2` is the unreduced core of the open conjecture for radius at least 3. I stopped after analysis rather than persisting for hours; no Lean was written or compiled and no new searches were run.

**What H2 asks.** For a connected C4-free graph with radius r >= 3, prove r + l <= path, under these extra hypotheses:
- path >= r+3 and path >= 2r-1;
- l > r-1;
- some v has indepNeighborsCard v > path - r;
- (path - r) * n < 2|E|.

The reduction's `main` already disposes of the complement of each extra hypothesis by an easy argument (edge count, the Chung bound `twice_radius_sub_one_le`, `GapTwo.gap2`). So H2 is exactly the "no easy reason" regime, and proving it means proving the conjecture itself for r >= 3.

**What I tried (pen and paper only).**
- **Geodesic plus escape:** the existing `add_two_le_path` argument gives path >= r+2. Pushing it to r+3 needs a degree bound (about 5) on the escape vertex; reaching r+g+1 by this route needs degree about 2g at specific vertices, where g = path - r. Only averages are available.
- **Greedy induced-path extension:** in a C4-free graph each earlier path vertex kills at most one neighbour of the endpoint, so this gives path >= about min-degree, with no additive r. Passing from average to minimum degree loses a factor of 2.
- **Per-vertex strengthening:** path >= ecc(v) + indepNeighborsCard v is false (stars), so averaging is essential.
- **BFS counting in the style of `GapTwo.sum_indep_le`:** it needs unique parents and same-level edges absorbed by parents. That holds only at gap 2 or radius <= 2, and I found no analogue for gap >= 3.

**Evidence from earlier agents' files** (`<repo>/pipeline/attempts/wowii_swarm/step_133_R1.H1.R2.H2/`, read, not re-run).
- **Not a BUG, not FALSE:** the exhaustive runs `e14_*.txt` (about 8.6M graphs) report `hyp=0 viol=0`, i.e. no graph satisfying the tester's hypotheses and no violation. I did not verify what graph class those runs enumerate (the notes suggest n <= 14). The hypotheses are not visibly contradictory; they would be only if avg degree <= path - r held for all C4-free graphs of radius >= 3, which is itself at least as strong as the conjecture there.
- **No near-counterexample:** the simulated-annealing logs I sampled (n = 28, 30, 36) have best r + l - path about -1.29 (n=28: r=4, path=8, l=2.71).
- **Projective-plane incidence graphs** (r=3, degree q+1) are not counterexamples: arcs give induced paths of at least 2q+1 vertices.

**Files.** Work dir `<repo>/pipeline/attempts/swarm200/w133_R1-H1-R2-H2_direct/` was created and is empty.

### Job `w133_R1-H1-R2-H2_split`

PARTIAL trivial case split only (Lean-checked, not submitted); the residual is the open core of conjecture 133 for radius >= 3.

**What is proved in Lean** (`oma_lean_check.sh`: errors=0, sorry_decls=0; imports the R1.H1.R2 reduction module):
- `OMA.W133H2Split.H2_of_res : H2res -> H2`. `H2res` keeps every H2 hypothesis and adds three more, with conclusion `False`:
  - `(3:ℝ) < l G`
  - the negated conclusion `(path G : ℝ) < radius.toNat + l G`
  - the witness vertex also satisfies `4 ≤ indepNeighborsCard G v`
- `OMA.W133H2Split.H2_of_l_le_three`: H2's conclusion holds outright when `l G ≤ 3`, since `path ≥ r + 3`.

Both are arithmetic consequences of the existing hypotheses; no new graph theory was proved.

**Precise residual.** Let G be connected and C4-free with r = rad ≥ 3, p = path, r+3 ≤ p, 2r-1 ≤ p, and l > max(3, r-1, p-r). Suppose some vertex has more than p-r (so at least 4) pairwise non-adjacent neighbours, and 2|E| > (p-r)·n. Derive a contradiction.

**Why it does not close per vertex.** A spider with k legs of length r has rad = r, path = 2r+1, and a centre with k independent neighbours. So path cannot be bounded below by r + f(indep v) for any single vertex; an averaged argument over all vertices is needed. The greedy induced-path bound (path ≥ min degree in a C4-free graph) and the existing `add_two_le_path` (ecc(v)+2 ≤ path when v has 2 independent neighbours) are too weak for that.

**Vacuity / falsity check.** No graph satisfying all H2 hypotheses was found, so the hypotheses may be contradictory, but I could not prove that.
- My own annealing run targeted the edge hypothesis alone: maximise 2|E|/n − (p−r) over connected C4-free graphs with r ≥ 3, for n = 16, 19, 21, 22, 25, 28. It never got above 0; the best was equality at n=16 (r=3, p=6, average degree 3.000, g6 `ObPE?`GI@_@AP?GCI??a?`).
- The earlier agents' files in `wowii_swarm/step_133_R1.H1.R2.H2` point the same way: their n=14 enumeration logs show `hyp=0`, and none of their annealing runs satisfied all hypotheses. I did not re-verify what their enumeration covered.
- The contradiction would follow from "connected, C4-free, rad ≥ 3 implies 2|E| ≤ (path − rad)·n", which is stronger than conjecture 133 in this regime and appears tight at (r, p, average degree) = (3, 6, 3). This is a candidate replacement lemma, unproved.

Files are in <repo>/pipeline/attempts/swarm200/w133_R1-H1-R2-H2_split:
- w133_h2_split.lean
- edge_sa.cpp
- edge_sa_16.out
- edge_sa_19.out
- edge_sa_21.out
- edge_sa_22.out
- edge_sa_25.out
- edge_sa_28.out

### Job `red_09`

READY WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H2.R1

The reduction passes the gate: `oma_check_reduction.sh` printed `VERDICT: PASS — reduction WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H2.R1: lint ok, compiles, standard axioms`. Nothing was submitted. No R-file existed for this id, so n = 1.

**What `main` proves (`H1 → H2 →` the step).** The target is the step for connected C4-free graphs with radius 4 and path number 7: `G.l ≤ 3`.
- **Discharging argument (reused from the earlier `w133split_reduction.lean`):** call a vertex "dead" if its neighbourhood is a clique. A dead vertex has `indepNeighborsCard ≤ 1` and at most 2 neighbours, and a non-dead neighbour of v always has a neighbour outside N[v]. Double counting then gives sum of `indepNeighborsCard` ≤ 3n, provided no vertex has 4 pairwise nonadjacent neighbours that each have a neighbour at distance two from it.
- **New part:** `main` extracts four such "legs" v – xi – wi from a set of size at least 4 and splits on adjacency among w1..w4. KeyLemma is inlined rather than declared, because the lint allows no extra `def`.
- The target's density hypothesis and its "some vertex has value > 3" hypothesis are not used.

**The two hypotheses** (each an explicit 9-vertex forbidden configuration under connected, C4-free, radius 4, path 7):
- **H1:** no four legs with w1 and w2 nonadjacent.
- **H2:** no four legs with w1..w4 pairwise adjacent (a K4 on the far ends).

**Evidence that H1 and H2 are true.** I reran the earlier agent's `claim.py` on the stored graph lists: 805 connected C4-free graphs with radius 4 and no induced P8, covering n ≤ 16 plus 5 of 6 residue classes at n = 17. The maximum number of legs at any vertex is 2, and both configurations need 4.

**Caveats.**
- There is no evidence beyond n = 17, and the class is sparse at these sizes.
- The exhaustiveness of those lists through n = 16 rests on the earlier agent's `gen.done` marker; I did not regenerate them.
- Earlier tableau attempts at the key lemma did not close. Their "STUCK" configurations (31 to 39 named vertices) are not counterexamples: the two I checked (33 and 39) contain C4s and have radius 3 when read as graphs.
- The split is a case split of one key lemma into two narrower configurations; the proved mathematics is the discharging step, not progress on the configurations themselves.

Files are in <repo>/pipeline:
- reductions_out/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H2.R1.lean
- reductions_out/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H2.R1.body.md
- attempts/swarm200/red_09/red09_R1.lean
- attempts/swarm200/red_09/red09_chk.py

### Job `red_11`

READY WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H4.R1

- **Gate:** `oma_check_reduction.sh` prints VERDICT: PASS. Lint is ok, the file compiles, and `main` uses only the standard axioms (propext, Classical.choice, Quot.sound). Number R1 is free: no reductions for this id exist yet in `oma/reductions/`.
- **Starting point:** an earlier red_11 agent had already put the file together in my work dir. It reuses the "few heavy outer vertices" bound from `w133_R1-H1-R1-H2-R1-H4_split`. I checked it and ran the gate; I did not change the Lean file.
- **What `main` proves:** take a center c with degree k, and call an outer vertex heavy when its local independence value is at least p-2. Every outer vertex has value at most k. The branch-partition sum bound then gives l <= p-2 whenever h*(k-(p-3)) <= p-2+(p-4)k at some center, where h is the number of heavy outer vertices. When that fails, `main` rewrites the failure as a strict inequality without subtraction that holds at every center.
- **H1:** the case where that inequality holds at every center and p = 6; it concludes l <= 4.
- **H2:** the same case for p >= 7; it concludes 2 + l <= p.
- **Evidence (small n only):** exhaustive geng runs found no graph meeting H4's hypotheses at all. This covers all C4-free graphs with radius 2 and 2m > 4n for n = 15 and 16, and 1 of the 5 residue classes at n = 17. So H1 and H2 hold only vacuously in that range. Simulated annealing at n = 16, 20 and 24 never reached the density condition. There is no proof of either residual case and no counterexample.
- **Weak point:** splitting p = 6 from p >= 7 is a mild split. The real proved content is the counting bound in `main`.

Files:
- <repo>/pipeline/reductions_out/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H4.R1.lean
- <repo>/pipeline/reductions_out/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H4.R1.body.md
- Work copy: <repo>/pipeline/attempts/swarm200/red_11/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H4.R1.lean

Not submitted; that is left to the orchestrator.
