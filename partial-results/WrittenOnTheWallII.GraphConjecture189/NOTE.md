# WrittenOnTheWallII.GraphConjecture189: partial results

**Problem (lefttosolve.com id `WrittenOnTheWallII.GraphConjecture189`, several reduction steps).** Written on the Wall II, Conjecture 189 (Hamiltonian paths under an even-distance degree bound): open reduction steps.

**Status (2026-11-28): not solved.** Proved: the order-2s+2 slice of R1.H1.R1.H1.R1.H2 and a 3-way split of it; small-order and pendant cases of R1.H2.R1.H1; structural lemmas for R1.H1.R1.H2 and R2.H2. Open: the residual cases.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `v2_w189_R1-H1-R1-H1-R1-H2_A__v2A_w189_H2_tight.lean` | `split`: `H2` follows from the two residual cases of order at least `2s+3`. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `v2_w189_R1-H1-R1-H1-R1-H2_C__c_split3_copy.lean` | `degree_window`: Both-sided degree information for a neighbour of the degree-2 vertex. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `v2_w189_R1-H2-R1-H1_A__v2A_small_order.lean` | Partial result for step R1.H2.R1.H1 of WOWII conjecture 189 (diameter four with a triangle). `trace_of_card_eq`: a connected graph of diameter four with the even-distance bound and exactly `2 * σ + 2` vertices has a Hamiltonian path. No triangle and no Hall... | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `v2_w189_R1-H2-R1-H1_C__v2C_split189.lean` | Split of step R1.H2.R1.H1 of WOWII conjecture 189 (diameter four with a triangle). The small-order case `n ≤ 2σ + 2` follows from `theorem_C` of reduction R2 (no diameter, triangle or Hall hypothesis needed). Since `n ≤ (δ + 1)(σ + 1)`, this covers every gr... | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `v2_w189_R2-H2_A__v2A_partial.lean` | `offpath_pair`: H (new). Of two distinct off-path vertices of a longest path, one has an off-path neighbour. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `w189_R1-H1-R1-H1-R1-H2_closure__cl_tight.lean` | `trace_tight`: The whole order-`2s+2` case: no diameter, Hall, triangle or eccentricity hypothesis needed. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `w189_R1-H1-R1-H1-R1-H2_split__w189_H2_split_reduction.lean` | `degree_or_trace`: In order `2s+2`, a neighbour of the degree-2 vertex either has degree exactly `s` or the graph is traceable. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `w189_R1-H1-R1-H2_split__w189s_levels.lean` | `step_structure`: Under the hypotheses of the step, a minimum-degree vertex has eccentricity three, all vertices other than it have degree at least `σ`, and every vertex of eccentricity at most two has degree strictly larger than the minimum degree. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `w189_R1-H2-R1-H1_split__w189s_pendant.lean` | Partial result for step R1.H2.R1.H1 of WOWII conjecture 189 (diameter four with a triangle). `pendant_structure`: if a connected graph of diameter four satisfies the even-distance bound and has a vertex `r` of degree one (the case `minDegree = 1`), then the... | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `w189_R1-H2-R1-H2_split__w189_pendant_case.lean` | Partial result for step R1.H2.R1.H2 (diameter five, with a triangle). The hypotheses of the step are contradictory when the minimum degree is one: if the low end `m` of a distance-five pair is a pendant vertex with neighbour `u`, every vertex is at even dis... | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `w189_R2-H2_split__w189_R2H2_split_partial.lean` | `H2_structure`: Structure theorem for the hypotheses of `H2`. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `w189_R1-H1-R1-H1-R1-H2_direct__d_small.lean` (moved to `unverified/partial-results/WrittenOnTheWallII.GraphConjecture189/w189_R1-H1-R1-H1-R1-H2_direct__d_small.lean`) | did not pass the re-check in this assembly (error or timeout) | FAIL (re-checked 2026-11-28): oma_lean_check.sh: errors=5 sorry_decls=0 |
| `w189_R1-H2-R1-H2_direct__tB.lean` (moved to `unverified/partial-results/WrittenOnTheWallII.GraphConjecture189/w189_R1-H2-R1-H2_direct__tB.lean`) | did not pass the re-check in this assembly (error or timeout) | FAIL (re-checked 2026-11-28): oma_lean_check.sh: errors=1 sorry_decls=0 |
| `w189_R1-H2-R1-H2_direct__tC.lean` (moved to `unverified/partial-results/WrittenOnTheWallII.GraphConjecture189/w189_R1-H2-R1-H2_direct__tC.lean`) | did not pass the re-check in this assembly (error or timeout) | FAIL (re-checked 2026-11-28): oma_lean_check.sh: errors=4 sorry_decls=0 |

Note: step `R1.H2.R1.H2` was proved completely by us (`independent-proofs/site/WrittenOnTheWallII.GraphConjecture189.conjecture189.R1.H2.R1.H2.lean`),
but another participant's proof of it had already been merged. Step `R1.H1.R1.H1.R1.H1` was proved and submitted (`submitted/steps/`, PR #20811).

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `step189_R1.H1.R1.H1.R1.H1`

PROVED+SUBMITTED

**What the step says.** `H1` is the "center case". Take a connected graph G with diam 3 and minDegree 2, where distEven(x) ≤ 1+s for every x and s is the second-smallest degree. Let v have exactly the neighbours u and w, with u adjacent to w. Suppose every vertex is within distance 2 of u, deg u = s+2, and n = 2s+3. Then G has a Hamiltonian path. (The Hall-type independent-set hypothesis is also there; the proof doesn't use it.)

**Numerical test.** I checked every graph meeting these hypotheses for n = 7, 9 and 11 (42 graphs up to n = 9, 1,684 at n = 11), using geng with at most 8 processes. None was a counterexample, and for every one the path-closure (adding edges between non-adjacent pairs with degree sum ≥ n−1) is the complete graph. Dropping the distEven bound breaks it (at n = 9) once the Hall hypothesis is dropped as well.

**Proof idea.** The proof lifts to a maximal non-traceable supergraph H using the reduction's `maximal_nontraceable` lemma.
- **Setup:** let A = N(u) minus {v, w} and B = the vertices other than u not adjacent to u. Both have size s.
- **Step 1:** the bound distEven(v) ≤ 1+s means w has no neighbour in B.
- **Step 2:** in H, u is adjacent to everything, and each vertex of B has degree at least s+1.
- **Step 3:** suppose some a in A and b in B are non-adjacent in H. Degree counting then forces:
  - w gains no new edges;
  - every vertex of B gains only the edge to u;
  - B is a clique in G.
- **Step 4:** a common neighbour a0 of u and b lies in A. Every vertex is within distance 2 of a0, so distEven gives deg a0 ≥ s+2.
- **Step 5:** that makes a0 adjacent to all of B and to a. Then every vertex is within distance 2 of a, which breaks distEven(a) ≤ 1+s. So A and B are completely joined in H.
- **Step 6:** the path v, w, u, then alternating between B and A (`alternating_chain`) is Hamiltonian in H, which contradicts H being non-traceable.

Files are in <repo>/pipeline/attempts/wowii_swarm/step_189_R1.H1.R1.H1.R1.H1/:
- WrittenOnTheWallII.GraphConjecture189.conjecture189.R1.H1.R1.H1.R1.H1.lean (the proof)
- t.cpp (the exhaustive tester), plus t2.cpp, cl.py and c2.py for the hypothesis-ablation and closure checks

### Job `step189_R1.H1.R1.H1.R1.H2`

OPEN

**What the step asserts** (`H2` in `<repo>/oma/reductions/WrittenOnTheWallII.GraphConjecture189.conjecture189.R1.H1.R1.H1.R1.lean`, line 716): G is a finite simple graph on a nontrivial type with s = secondSmallestDegree G. Assume all of the following:
- G is connected, has diam = 3 and minDegree = 2.
- For every x, distEven G x ≤ 1 + s.
- Hall condition on independent sets: every independent set I has |{x : ∃ a ∈ I, a ~ x}| ≥ |I|.
- G contains a triangle.
- 2s + 2 ≤ n ≤ 3(s + 1).
- Some vertex v has neighborFinset v = {u, w} with u ≠ w, and both u and w have eccentricity 3 (each has some x with dist = 3).

Then G has a Hamiltonian path. This is the "far" branch of `main`, the case where neither neighbour of the degree-2 vertex is a radius-2 center.

**Numerical tests** (code and output in `<repo>/pipeline/attempts/wowii_swarm/step_189_R1.H1.R1.H1.R1.H2/`):
- **Exhaustive search, n ≤ 11:** `chk.cpp` runs over all connected graphs with min degree ≥ 2 from geng and checks every hypothesis exactly. It found no counterexample. The number of graphs satisfying all hypotheses is n≤7: 0, n=8: 2, n=9: 1, n=10: 51, n=11: 80, and every one has a Hamiltonian path. The step is not vacuous. Every n ≤ 10 instance has s=3 or s=4; I did not record the s values for n=11.
- **Random search, n = 12–18:** `sa.cpp` is a 15-minute simulated-annealing search over 8 processes. It produced about 4.9M distinct labelled graphs that satisfy every hypothesis except the Hall condition. Hall is checked only on graphs with no Hamiltonian path, and the search found none of those. Random sampling like this proves nothing for these sizes.

**Assessment:** the step is plausibly true. But it is about as hard as the open conjecture: any counterexample to H2 is directly a counterexample to Conjecture 189, so proving it means proving the conjecture in this case. The tools already in the file (the maximal non-traceable supergraph with Ore degree sums ≤ n − 2, plus the alternating-chain constructions) only close the case n ≤ 2s + 1 and certain special cases with n = 2s + 2. They give nothing for 2s + 3 ≤ n ≤ 3s + 3.

**Suggested split** (not submitted):
- **(a) n = 2s + 2:** the Ore-tight case. Every pair of non-adjacent vertices other than v in the saturated graph has degree exactly s. This is the most likely part to yield a proof.
- **(b) 2s + 3 ≤ n ≤ 3s + 3:** this needs a structural argument from distEven ≤ s + 1, which forces at least s + 1 odd-distance vertices around every vertex, together with the Hall condition. It is genuinely open.

### Job `step189_R1.H1.R1.H2`

OPEN

**What the step asserts.** It is `H2` in `<repo>/oma/reductions/WrittenOnTheWallII.GraphConjecture189.conjecture189.R1.H1.R1.lean`. For a finite nontrivial graph G with n vertices, minimum degree δ, and σ the second-smallest entry of the sorted degree sequence:
- **Hypotheses:**
  - G is connected and `G.diam = 3`.
  - δ + σ + 1 < n ≤ (δ+1)(σ+1).
  - Every vertex x has `distEven G x ≤ 1 + σ`. Since the diameter is 3, this means |N₂(x)| ≤ σ.
  - Hall-type condition: every independent set I has |I| ≤ |N(I)|.
  - G contains a triangle.
  - δ ≥ 3.
- **Conclusion:** G has a Hamiltonian path.

This is the remaining part of the open conjecture: the cases with a triangle, diameter 3 and minimum degree at least 3. The bipartite and triangle-free cases are already proved in that file.

**Numerical test.** I ran a C++ checker over all connected graphs with minimum degree at least 3 from nauty geng, for n = 8 to 11 (n = 11 split into 8 parallel jobs).
- The hypotheses hold for 97, 2,491, 26,582 and 1,913,368 graphs at n = 8, 9, 10, 11 (n = 11 summed over the 8 jobs), so the step is not vacuous.
- Every one of them has a Hamiltonian path, even before applying the Hall condition. There is no counterexample up to n = 11, so the step looks true.

**Why I did not attempt a proof.** The two standard sufficient conditions I tested do not cover all cases, so neither gives a clean split:
- **Ore-type degree sums:** fail. The smallest sum of degrees over a non-adjacent pair falls below n−1 by as much as 3 at n = 10.
- **Chvátal–Erdős for paths (independence number α ≤ connectivity κ + 1):** fails for 7 graphs at n = 9 and 48 at n = 10 (α − κ reaches 3).

The graphs that satisfy the hypotheses vary widely in degree sequence and edge count, and I found no structural reduction. A general Lean proof looks like research-level work.

**Possible split (not submitted).** Separate the graphs with α ≤ κ + 1, which Chvátal–Erdős handles once it is formalised, from the rest. The rest is a small fraction (n=9: 7/2491; n=10: 48/26582), but the second case would still be open.

Files are in `<repo>/pipeline/attempts/wowii_swarm/step_189_R1.H1.R1.H2/`:
- `chk.cpp`: the full checker for the step's hypotheses plus the Hamiltonian-path test.
- `n11_*.out`: the n = 11 results.
- `hyp_le10.g6`: the 29,170 graphs with n ≤ 10 that satisfy the hypotheses.
- `ce.py`: the α/κ statistics.

### Job `step189_R1.H2.R1.H1`

OPEN

**What the step asserts** (`H1` in `reductions/WrittenOnTheWallII.GraphConjecture189.conjecture189.R1.H2.R1.lean`): take a finite connected graph G with at least two vertices, diameter exactly 4 and at least one triangle. Let δ be its minimum degree and σ its second-smallest degree. Suppose all of these hold:
- δ + σ + 1 < n
- n ≤ (δ+1)(σ+1)
- every vertex has at most 1+σ vertices at even distance from it (itself included)
- every independent set I satisfies |I| ≤ |N(I)|

Then G has a Hamiltonian path. This is the diameter-4, with-triangle leaf; the triangle-free case is already proved in that reduction file.

**Numerical test:** I checked every connected graph on n ≤ 11 vertices (geng plus a C++ checker), roughly 1.0 billion graphs at n=11.
- **Not vacuous:** 0 graphs meet all the hypotheses at n=5, 1 at n=6, 1 at n=7, and 855 at n=10. Counts at n=8 and n=9 were not totalled. At n=11, 673 graphs meet them, all with a triangle.
- **No counterexample:** every one of these graphs has a Hamiltonian path.
- **Diameter 4 plus the even-distance bound seem to be enough on their own:** with only those two hypotheses kept, there is still no failure for n ≤ 10 (856 graphs at n=10).

So the step looks true, but I don't have a proof. The diameter-4 case with triangles allowed has no simple layer structure. The triangle-free argument, which forces both sides to be independent, breaks down here.

**A possible split** (I'm describing it only, not submitting it), modelled on the distance-5 hypothesis in the sibling step `H2`:
- **(A)** Some pair of vertices at distance 4 both have degree ≥ σ. This case does occur, but only with δ = σ = 3 at n=10, and with δ=3, σ=4 or δ=σ=4 at n=11.
- **(B)** Every pair at distance 4 includes the unique vertex of degree below σ. This is the bulk of cases: at n=10 most have δ=1; at n=11 none do and δ is 2 or 3.

An argument like `trace_of_four` (counting even-distance sets along the length-4 path) might settle (A), or show it reduces to (B). Case (B) still needs a structural argument around the low-degree vertex.

Everything is in <repo>/pipeline/attempts/wowii_swarm/step_189_R1.H2.R1.H1/:
- `chk.cpp` is the full checker; `chk2.cpp` is the same checker with each hypothesis switchable off.
- `out10.txt` and `out11_*.txt` (merged into `out11.txt`) list the qualifying graphs in graph6 form.
- `stats.py` and `lay.py` (with helper `g6.py`) produce the breakdowns above.

### Job `step189_R1.H2.R1.H2`

OPEN

**What the step asserts.** It is `H2` in `oma/reductions/WrittenOnTheWallII.GraphConjecture189.conjecture189.R1.H2.R1.lean`. Take a finite nontrivial connected graph G with:
- diameter exactly 5 and a triangle;
- every pair at distance 5 has an endpoint with degree below σ, where σ is `secondSmallestDegree`, the second entry of the sorted degree sequence;
- δ + σ + 1 < n ≤ (δ + 1)(σ + 1), with δ the minimum degree;
- `distEven x ≤ 1 + σ` for every vertex x (`distEven x` counts the vertices at even distance from x, x itself included);
- the neighbourhood condition |I| ≤ |N(I)| for every independent set I.

Then G has a Hamiltonian path. The distance-5 condition forces a unique minimum-degree vertex z, and every pair at distance 5 contains z.

**Numerical tests (nauty geng plus C++, all connected graphs).**
- **n ≤ 11, all hypotheses:** no graph passes. On 11 vertices, 3,836 graphs pass everything up to the order bounds (`nbounds` in the logs), and all of them fail the `distEven` bound.
- **Stronger, n ≤ 11, without the triangle, order-bound or neighbourhood conditions:** diameter 5 plus the distance-5 condition plus `distEven ≤ 1+σ` never holds. Every such graph has a vertex with `distEven ≥ σ + 2`.
- **Simulated annealing, n = 13 to 23:** the best graphs found still had one vertex one over the bound. Nothing met it.
- **Conjectured lemma that would close the step:** for every shortest path z = v0, v1, …, v5 from the low vertex, `distEven v0 + distEven v3 ≥ 2σ + 3`. This holds on every such path in every graph with n ≤ 11 (228,056 paths at n = 11). Since each term is at most σ + 1, it would make the hypotheses contradictory.

**Why the existing proof method doesn't reach it.** The merged R1 lemmas compare weighted closed neighbourhoods against even-distance sets, vertex by vertex along a shortest path. I ran exact LP searches for certificates of that kind (C++ simplex) and none exist:
- with only the path vertices, even after adding the restriction that no vertex other than z is 5 away from anything;
- with one extra vertex of any distance profile;
- with path profiles counted as single vertices.

The LP's fractional solution needs vertex classes that no real graph can contain: a class at distance 3 from v3 has no neighbour class one step closer to it. Any proof therefore has to use that kind of fact, that each vertex at distance d from a path vertex has a neighbour at distance d − 1. Plain counting along the path is not enough.

**Possible split (not submitted):**
1. Diameter 5 plus `distEven ≤ 1+σ` everywhere is contradictory, which can be stated through the lemma above.
2. The current H2 then follows at once.

No Lean file was written. Everything is in `<repo>/pipeline/attempts/wowii_swarm/step_189_R1.H2.R1.H2/`: `chk.cpp` and `cx11_*.txt`/`log11_*.txt` for the full check, `near.cpp` and `geo3.cpp` with `g11_*.txt` for the near-miss and lemma tests, `lp4.py`/`lp6.py`/`dual.py` with `lps.cpp` for the LP work, and `sa.cpp` with `sa_*.log` for the annealing.

### Job `step189_R2.H1`

OPEN

**What the step asserts.** `R2.H1`, from `reductions/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.lean`, covers a finite connected graph G with these properties:
- every vertex x has `distEven G x ≤ 1 + σ`. Here `distEven` counts the vertices w with `Even (G.dist x w)`, x itself included, and σ = `secondSmallestDegree G` = `(degreeSequence G).getD 1 0`, the second entry of the degree sequence sorted in nondecreasing order.
- `2σ + 3 ≤ n`.
- some vertex c has `¬(G.induce {x | x ≠ c}).Connected`, i.e. c is a cut vertex.

Under these hypotheses the step claims G has a Hamiltonian path.

**Numerical test.** I checked every connected graph with n ≤ 11 against the hypotheses and then tested for a Hamiltonian path by bitmask DP. At n=11 that is about 1.007e9 graphs, split across 8 processes, and all 8 finished.

| n | Graphs meeting the hypotheses | Without a Hamiltonian path |
|---|---|---|
| 5, 6, 8 | 0 | 0 |
| 7 | 3 | 0 |
| 9 | 15 | 0 |
| 10 | 5 | 0 |
| 11 | 47 | 0 |

So the step is plausibly true. It is not vacuous, but graphs meeting its hypotheses are rare.

**Structure of the 70 graphs that meet the hypotheses.**
- Each has exactly one cut vertex c, and G−c always has exactly 2 components.
- Both components have at least σ vertices. Sizes are (2,4) or (3,3) at n=7, (3,5) or (4,4) at n=9, (3,6) or (4,5) at n=10, and (4,6) or (5,5) at n=11.
- Where σ was printed (n ≤ 10), n = 2σ+3 or 2σ+4.
- Bipartite graphs are excluded by a simple count. In a bipartite graph `distEven(x)` equals the size of x's colour class, so both classes would be at most 1+σ, giving n ≤ 2σ+2.

**Possible split (not submitted).**
- **H1a:** under the H1 hypotheses, G−c has exactly two components, each of size at least σ (or a single leaf).
- **H1b:** given that structure, each component together with c has a Hamiltonian path ending at c, and joining the two at c gives a Hamiltonian path of G.

H1a looks approachable with parity counting from c and from neighbours of c in each component. For a neighbour y of c in component C_i, every vertex at odd distance from c in the other components is at even distance from y. H1b is the hard core.

Files are in <repo>/pipeline/attempts/wowii_swarm/step_189_R2.H1/:
- t.cpp: the hypothesis filter and Hamiltonian-path checker
- an.py: the cut-vertex and component analysis
- n11_*.out / n11_*.err: the n=11 logs, with the hypothesis graphs printed in graph6

### Job `step189_R2.H2`

OPEN

**What the step asserts.** `R2.H2` comes from `reductions/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.lean`. It is the 2-connected case of conjecture 189 when n ≥ 2σ + 3. Take any finite type V and a graph G on it that is connected and stays connected after deleting any one vertex (`∀ c, (G.induce {x | x ≠ c}).Connected`). Suppose also that `distEven G x ≤ 1 + secondSmallestDegree G` for every x, and that `2σ + 3 ≤ card V`. Then G has a Hamiltonian path.
- `distEven G v` counts the vertices w with `Even (G.dist v w)`, and v itself is included.
- σ is `(degreeSequence G).getD 1 0`, the second-smallest degree.

**Numerical check.** I tested every 2-connected graph up to n = 11, using geng with `-C`, and also `-d2` for n = 11. Graphs meeting the hypotheses were found and tested; none lacked a Hamiltonian path.

| n | graphs meeting the hypotheses | without a Hamiltonian path |
|---|---|---|
| 5, 6 | 0 | 0 |
| 7 | 2, σ = 2 (one is C7) | 0 |
| 8 | 0 | 0 |
| 9 | 85, all σ = 3 | 0 |
| 10 | 24, all σ = 3 | 0 |
| 11 | 7139, all σ = 4 | 0 |

So the step is not vacuous and looks true.

**Why I did not write a proof.** This case is the open core of the conjecture. A simple degree-sum argument (Ore-type, as R2 uses for n ≤ 2σ + 2) does not work here. Among the graphs that meet the hypotheses, the smallest degree sum over non-adjacent pairs falls short of n − 1 by 1 to 4, and the diameter is 3 or 4. Every such graph also has a triangle, which fits with the fact that bipartite graphs force n ≤ 2σ + 2.

**Possible split.** In all the data, n ≤ 3σ + 1. Both n = 8 and σ = 3 at n = 11 are empty, as that bound predicts. This suggests splitting `H2` into two steps:
- **(a)** the hypotheses imply n ≤ 3σ + 1 (this needs only the parity-distance condition, not 2-connectivity);
- **(b)** the case 2σ + 3 ≤ n ≤ 3σ + 1, which is a much narrower window where a rotation or longest-path argument might work.

I have not proved (a), and the evidence only goes up to n = 11.

Files are in `<repo>/pipeline/attempts/wowii_swarm/step_189_R2.H2/`:
- `t.cpp`: the checker (hypothesis filter and Hamiltonian-path search)
- `s.cpp`: computes the statistics above
- `n11_*.out`: the n = 11 graphs that meet the hypotheses, in graph6

### Job `v2_w189_R1-H1-R1-H1-R1-H2_A`

PARTIAL: H2 is now reduced to its two residual cases of order at least 2s+3. The order-2s+2 slice is fully proved in Lean. The residual H2b/H2c is still open. Nothing was submitted.

**What is proved:** `<repo>/pipeline/attempts/swarm200/v2_w189_R1-H1-R1-H1-R1-H2_A/v2A_w189_H2_tight.lean`, namespace `OMA.Tight189H2`. It compiles (`tight1.log` in the same dir: exit 0, errors 0, no sorry).
- `far_witness`: if u, a neighbour of the degree-2 vertex v, has eccentricity 3, then some vertex at even distance from v is not adjacent to u.
- `degree_le_of_far`: such a u has degree at most s, plus 1 if u is adjacent to w (s is the second-smallest degree). `degree_window` combines this with degree at least s.
- `no_regular`: at order 2s+2, the even-distance bound rules out every vertex other than v having degree exactly s.
- `tight_case`: the whole order-2s+2 slice of H2. It needs no degree assumption on u or w and only u's eccentricity 3. This closes residual H2a, which the earlier split3 file left unproved.
- `split : H2b → H2c → H2`, where:
  - **H2b:** order at least 2s+3, u adjacent to w, both degrees in {s, s+1}.
  - **H2c:** order at least 2s+3, u not adjacent to w, both degrees exactly s, triangle present.

**What blocked:** In H2b/H2c, two non-adjacent vertices of degree s have degree sum 2s, less than n−1. So the Bondy–Chvátal closure argument (`path_closure` / `maximal_nontraceable`), which finished the tight case, no longer applies. Instances do exist: with n = 2s+3 at (11,4) and (13,5), and n = 2s+4 at (14,5). All are traceable. No instance with n ≥ 2s+5 turned up in the earlier agents' searches.

**New idea (checked only on the earlier agents' examples, not proved):** Write L2 and L3 for the vertices at distance 2 and 3 from v, and A, C for the neighbours of u and w other than v, u, w. In every example:
- |L2| = s and |L3| ∈ {s, s+1}.
- L2 is a clique or misses one edge; L3 is a near-clique.
- No two L3 vertices are at distance 3.

This points to a direct path: a Hamiltonian path of L3, then into L2 ending at a vertex of A, then u, v, w (or the mirror ending at w). The missing lemmas are:
1. n ≤ 2s+4.
2. L3 vertices are pairwise within distance 2.
3. L2 ∪ L3 has a Hamiltonian path ending in A or C.

For lemma 1, every edge xy gives n ≤ E(x) + E(y) − (#both at distance 2) + (#common neighbours) + (#both at distance 3), where E(x) counts vertices at even distance from x and is at most s+1. On the edge vu this forces L3 vertices outside the neighbourhood of A. I could not turn it into the bound.

The diagnostic scripts are `a_lay.py` and `a_prof2.py` in the same directory.

### Job `v2_w189_R1-H1-R1-H1-R1-H2_B`

PARTIAL: I found no proof of this step and submitted nothing. The computations below hold for every graph with up to 12 vertices.

**What the computation shows** (geng, then filtering for every H2 hypothesis, n ≤ 12; no counterexample, so the step looks true):
- **Results:** all 3,229 qualifying (graph, v) cases have a Hamiltonian path (n=6 to 11: 156 cases with all hypotheses; n=12: 3,073). The 3,206 cases I re-checked (all of n ≤ 12 except the two small ones) also have a Hamiltonian u–w path in G−v, which with v gives a Hamiltonian cycle.
- **Hypotheses not needed:** the result still holds at these sizes after dropping the independent-set (Hall) condition and the triangle condition. The constraint that does the work is the even-distance bound: graphs with n ≥ 2s+4 appear only when that bound fails at a vertex (n=10, s=3).
- **Order:** no qualifying graph has n ≥ 2s+4. Every one has n = 2s+2 or n = 2s+3.
- **n = 2s+3 forces u ~ w:** all 80 cases at n=11 (s=4) have u adjacent to w.
- **Shape at n = 2s+3:** these graphs look like a ring of dense clusters: v, u, N(u), the vertices at distance 3 from v, N(w), w, closed by the edge u–w. Five of them (all degree-4 except v, e.g. `J?`DeXs\Dc?`) are not handled by the closure argument used for the sibling step. Adding edges between pairs whose degrees sum to at least n−1 does not complete the graph, so that method cannot finish this case.

**Proof steps I worked out by hand (not in Lean)**, with A = N(u)∖{v,w}, B = N(w)∖{v,u}, L2 and L3 the vertices at distance 2 and 3 from v:
- **Distance-2 layer:** L2 = A∪B has at most s vertices. By the existing `near_twins` lemma, |B∖A| ≤ 1+ε and |A∖B| ≤ 1+ε, where ε = 1 if u ~ w and 0 otherwise.
- **Parity identity:** for any edge xy, n ≤ 2s+2 + (common neighbours of x and y) + (vertices at distance 3 from both) − (vertices at distance 2 from both).
- **Case u ≁ w, n ≥ 2s+3** (the open residual Agent A calls H2c): this forces |A∖B| = |B∖A| = 1, |A∩B| = s−2 and |L2| = s. It also forces both of these sets to be non-empty: P, the L3 vertices with no neighbour in A, and Q, the L3 vertices with no neighbour in B. I could not reach a contradiction from there.

**What blocked a proof:** I have no general argument that n ≤ 2s+3. I also have no Hamiltonian-cycle construction for the ring-shaped graphs at n = 2s+3 that would hold for every s.

**Comparison with earlier work** (read only after my own analysis): Agent A's `v2A_w189_H2_tight.lean` already compiles a proof of the whole n = 2s+2 slice (`tight_case`), plus `split : H2b → H2c → H2`. The two open residuals are both n ≥ 2s+3: H2b (u ~ w, both degrees in {s, s+1}) and H2c (u ≁ w, both degrees exactly s). The data suggests the best next targets are:
1. Prove H2c by contradiction: no such graph exists at n ≤ 12.
2. Prove that H2b at n ≥ 2s+4 is likewise empty.
3. Prove a Hamiltonian-cycle construction for H2b at exactly n = 2s+3.

Everything is in <repo>/pipeline/attempts/swarm200/v2_w189_R1-H1-R1-H1-R1-H2_B/:
- `filtB.cpp` and `ext.cpp`: the search programs
- `out_*.txt`: the qualifying graphs
- `fail11.g6`: the five graphs the closure argument cannot handle
- `clos.py`, `stats.py`, `hc.py`, `hc12.py`: the closure, layer-statistics and Hamiltonian-cycle checks

Agent A's file is <repo>/pipeline/attempts/swarm200/v2_w189_R1-H1-R1-H1-R1-H2_A/v2A_w189_H2_tight.lean.

### Job `v2_w189_R1-H1-R1-H1-R1-H2_C`

OPEN

**What exists in Lean**
- The earlier split still compiles (re-checked with `oma_lean_check.sh`: errors=0, sorry_decls=0): `H2a ∧ H2b ∧ H2c → H2`. I produced no new Lean beyond that re-check.
- The three residuals are all unproved:
  - **H2a:** n = 2s+2, deg u = deg w = s.
  - **H2b:** n ≥ 2s+3, u~w, deg u and deg w in {s, s+1}.
  - **H2c:** n ≥ 2s+3, u≁w, deg u = deg w = s.

**Why the closure route used for sibling H1 cannot close H2**
- **Closure does nothing on some genuine instances.** At n=11, s=4 (n = 2s+3) there are H2 instances with no eccentricity-2 vertex where the path closure (threshold n-1) adds no edges at all. Examples in graph6: `J?`DeXs\Dc?` (every vertex except v has degree 4), `J?`DdfK\Bg_`, `JCOeeesZDh?`; they leave 24–26 non-adjacent pairs among the non-v vertices. All are traceable, but only by structure, not by degree sums.
- **When an eccentricity-2 vertex exists, closure was complete in every example I checked.** This covers about 15k known instances, exhaustive for n ≤ 11 and annealing samples for n = 12–16. Such a vertex has degree ≥ n-1-s, so it is universal in any maximal non-traceable supergraph. I did not turn this into a proof.
- **H2a is the exact Ore boundary.** Degree sums reach n-2 where n-1 is needed. In a maximal non-traceable supergraph H, the vertices of H-degree > s are universal, and the rest keep their G-neighbourhood with degree exactly s. Finishing needs the classification of the extremal non-traceable graphs, with the Hall hypothesis excluding the K_s ∨ (s+2 independent vertices) type; that needs a full longest-path/rotation formalization.
- **H2b and H2c are beyond any degree-sum argument.** Degrees there are only about n/3 to n/2, so a proof would have to classify the near-regular diameter-3 graphs with at most s vertices at distance 2 from each vertex.

**Empirical shape of the instances**
- No counterexample exists in the earlier agents' exhaustive runs for n ≤ 11 or in the annealing samples up to n = 16.
- Every instance seen has n ≤ 2s+4 and at most s vertices at distance 2 from v (s-1 or s in practice).

**Suggested next split**
Split on whether an eccentricity-2 vertex exists. The "exists" branch looks provable by showing the closure is complete off v. The "none" branch is the hard residue: every non-v vertex x has some vertex at distance 3 and deg(x) ≤ n-2-(number at distance 2).

**Files**
- `<repo>/pipeline/attempts/swarm200/v2_w189_R1-H1-R1-H1-R1-H2_C/c_split3_copy.lean` — compiled copy of the split
- `<repo>/pipeline/attempts/swarm200/v2_w189_R1-H1-R1-H1-R1-H2_C/c_an.py` — layer/degree structure dump
- `<repo>/pipeline/attempts/swarm200/v2_w189_R1-H1-R1-H1-R1-H2_C/c_cl.py` — closure-completeness statistics
- `<repo>/pipeline/attempts/swarm200/w189_R1-H1-R1-H1-R1-H2_split/w189_H2_split3.lean` — original split

### Job `v2_w189_R1-H1-R1-H2_A`

OPEN

**What earlier agents left**
- No counterexample exists up to n = 11 (exhaustive), even without the Hall hypothesis.
- The only compiled Lean partials are the level-count lemmas in `<repo>/pipeline/attempts/swarm200/w189_R1-H1-R1-H2_split/w189s_levels.lean`.
- The closure agent saw the (n-1)-closure come out complete whenever a vertex of eccentricity at most 2 exists, and logged 7 graphs at n = 11 with radius 3 where it is not complete. That radius-3 set is the residual case.

**New finding: the closure / maximal-non-traceable route cannot close this step**
- **The 7 residual graphs are genuine instances.** All 7 satisfy every H2 hypothesis, including Hall and the triangle. One of them, `JCQbQpelCq?`, is 4-regular with exactly 4 vertices at distance 2 and 2 at distance 3 from every vertex, and its closure adds no edge at all.
- **There is an infinite family of the same kind.** The clique blow-up C7[K_t] (each vertex of a 7-cycle replaced by K_t, adjacent cliques fully joined) has n = 7t and is (3t-1)-regular with diameter 3. I machine-checked every H2 hypothesis for t = 2, 3, 4.
- **Why this defeats the method.** In C7[K_t] any two non-adjacent vertices have degree sum 6t-2, below the n-1 = 7t-1 that closure needs, so the closure is the graph itself. The saturation inequality exported by `maximal_nontraceable` (the sibling proof's tool) therefore gives no contradiction here. The same holds for Chvátal-type degree-sequence conditions, and Chvátal–Erdős fails too (independence minus connectivity reaches 3 on the n ≤ 10 instances).
- **The class is too rich to classify.** The same check that passes C7[K_t] passes Q[K_t] for any diameter-3 base graph Q in which every vertex has at most δ(Q) vertices at distance 2 (not machine-checked beyond C7). So H2 is essentially the full diameter-3 core of the open conjecture.

**Center case (pen and paper only, not formalized)**
If some vertex c has eccentricity at most 2, then:
- deg c ≥ n-1-σ, and the closure joins c to every non-neighbour r with deg r ≥ |N2(c)|, which is every vertex except possibly the minimum-degree one.
- G - c has at most 2 components.

This does not yet give a Hamiltonian path, and it says nothing about the radius-3 case, where the obstruction above lives.

**What a proof would need**
A real path construction for sparse graphs with degree around 3n/7, such as a rotation–extension argument that uses the bound of σ on each distance-2 sphere. I did not find one.

Files are in `<repo>/pipeline/attempts/swarm200/v2_w189_R1-H1-R1-H2_A/`:
- `a_an.py` (Hall, closure and distance-sphere analysis of g6 graphs)
- `a_blow.py` (hypothesis check for C7[K_t])

### Job `v2_w189_R1-H1-R1-H2_B`

OPEN

**What the step reduces to.** With diameter 3, the `distEven` hypothesis says every vertex has at most σ vertices at distance 2 (σ = second-smallest degree). The step is the case with a triangle and δ ≥ 3.

**Exhaustive check (geng, my own C++ checker).** Every graph satisfying the hypotheses (Hall condition not even needed) is traceable for n = 8, 9, 10:

| n | graphs satisfying hypotheses | non-traceable |
|---|---|---|
| 8 | 97 | 0 |
| 9 | 2,491 | 0 |
| 10 | 26,582 | 0 |

An earlier attempt's files show n = 11 was also enumerated; its `.done` marker and outputs are there, but I only read one shard's counts and saw no explicit "no counterexample" line.

**Invariants that fail.** Chvátal–Erdős (α ≤ κ+1) fails on 7 instances at n = 9, clique-cover number is not bounded by 3, and κ = 1 occurs. No single classical sufficient condition covers the class.

**Dichotomy found.** Call a vertex a center if its eccentricity is at most 2.

- **Center exists:** in every instance checked, the Bondy–Chvátal path closure (add uv when d(u)+d(v) ≥ n−1) is the complete graph, so the graph is traceable. This held for all of n = 8–10 (25,164 graphs), and for about 22,000 annealed samples at n = 12–13 (the earlier attempt's files) and about 12,000 at n = 14–16 (mine). The first step is easy: a center c has d(c) ≥ n−1−σ, so c joins every vertex of degree ≥ σ. I have no general proof that the closure then completes; there are tight cases (two cliques glued at c give degree sum exactly n−1).
- **No center:** the closure adds nothing in the instances I found. There is 1 such graph at n = 8 (cubic), 5 at n = 10 (all 4-regular), and 7 at n = 11. They look like blow-ups or powers of cycles, and the family is infinite: C_n^k with 4k+2 ≤ n ≤ 6k+1 satisfies the hypotheses with σ = 2k. This is a small-doubling condition (|B₂(v)| ≤ 2|B₁(v)| − 1 in the regular case), and I see no route to a Hamiltonian path without a structure theorem for it.

**One provable fragment.** If P is a longest path in a non-traceable instance and w is an isolated component of G − V(P), then the successors and predecessors of N(w) on P give n₂(w) ≥ d(w)+1, so w must be the unique vertex of degree below σ. I did not formalize this in Lean.

**What blocks a proof.** Both halves are needed, and neither is close:
1. "Center ⇒ closure complete" needs a delicate general argument. In the exhaustive data (n ≤ 11) and one n = 12 sample set, center instances had n ≤ 2σ+4, which may be the right lemma to aim for first.
2. The centerless case is the real open core of this step.

A useful next reduction would split this step into those two cases.

Files are in `<repo>/pipeline/attempts/swarm200/v2_w189_R1-H1-R1-H2_B/`:
- `chk.cpp` — hypothesis filter plus Hamiltonian-path DP
- `st.cpp` — α, κ, clique cover, Hall statistics
- `cen.py` — center and closure test
- `show.py` — distance-level display
- `out8.txt`, `out9.txt`, `out10.txt` — all instances
- `nocent.txt` — the 13 centerless instances for n = 8, 10, 11
- `sa_*.g6` — annealed samples for n = 14–16

### Job `v2_w189_R1-H1-R1-H2_C`

OPEN

**What the checks showed**

Data: all 29,170 hypothesis graphs with n ≤ 10 (`hyp_le10.g6`) and all 1,912,899 with n = 11 (`h11_*.txt`), both from earlier agents' enumerations.

- **Local Ore route is dead.** The Asratian–Khachatrian condition d(u)+d(v) ≥ |N(u)∪N(v)∪N(w)| for induced paths u‑w‑v fails in almost every hypothesis graph, with slack down to −3 (example `I?Betrw}G`). Even the "+1" path variant holds for under 3% of graphs.
- **Central vertex versus closure (n ≤ 10, plus 23 annealing-found graphs at n = 12 and 14).** Every graph with a vertex of eccentricity ≤ 2 has a complete (n−1)-closure, so is traceable by Bondy–Chvátal. That is 29,164 of the 29,170.
- **The six exceptions** have no central vertex and an incomplete closure: one at (n,δ,σ) = (8,3,3), `GCXmd_`, and five at (10,4,4), e.g. `I?`rnRWm?`.
- **n − 2σ ranges from 0 to 4** in the data, so the n ≤ 2σ+1 case leaves real work.

**Proposed split**

- **n ≤ 2σ+1:** already proved as `trace_at_most_twice_second_add_one` in the sibling reduction file `WrittenOnTheWallII.GraphConjecture189.conjecture189.R1.H1.R1.H1.R1.lean`. It is not importable for this step, so it would need copying (about 300 lines including `maximal_nontraceable`).
- **n ≥ 2σ+2 with a central vertex:** the target is "the closure is complete". It is supported by all the data but unproved.
- **n ≥ 2σ+2 with no central vertex:** closure fails here, so it needs a different argument; only six graphs up to n = 10.

**Paper facts (not formalised)**

Let m be the minimum-degree vertex and H an edge-maximal non-traceable supergraph, so H-nonadjacent pairs have degree sum ≤ n−2.

1. For every x, d(x) ≥ n−1−σ−n₃(x), where n₃ counts vertices at distance 3.
2. m is never central, because n > δ+σ+1.
3. Every central vertex c is universal in H: d(c) ≥ n−1−σ and every x ≠ m has degree ≥ σ, so c is joined to all x ≠ m; then d_H(c) ≥ n−2 and δ ≥ 3 give c ~ m.
4. Any H-non-universal vertex y ≠ m with an H-non-neighbour ≠ m has n₃(y) ≥ 1.
5. The chain of cliques K_a–K_b–K_c–K_d with a+b = σ+1 and c = d = σ satisfies all the degree/distance hypotheses with n = 3σ+1 (Hall and the n ≤ (δ+1)(σ+1) bound were only checked for the n = 10 instance). Its closure completes only in two rounds (A–C first, then A–D), so a proof of the central-vertex case has to be multi-round, as in the sibling step's proof.

**What blocked**

- **n = 2σ+2:** when no vertex gains an edge in H, G itself is σ-regular off m on 2σ+2 vertices. Closing that needs a Jackson / Nash-Williams type theorem for near-regular graphs, far beyond what I could formalise here.
- **Central-vertex case:** I found no invariant that drives the multi-round closure in general.

Files are in `<repo>/pipeline/attempts/swarm200/v2_w189_R1-H1-R1-H2_C/`:
- `v2c_ak.cpp`
- `v2c_ak11_0.out` … `v2c_ak11_5.out`
- `v2c_stat.py`

### Job `v2_w189_R1-H2-R1-H1_A`

PARTIAL — step H1 proved whenever n ≤ 2σ+2 (so in particular whenever minDegree = 1); the residual n ≥ 2σ+3 (which forces δ ≥ 2) is still open. Nothing was submitted, since there is no complete proof of H1.

**What is proved** (compiles with `oma_lean_check.sh`: errors=0, sorry_decls=0):
`<repo>/pipeline/attempts/swarm200/v2_w189_R1-H2-R1-H1_A/v2A_small_order.lean`

- **`trace_of_card_eq`**: G connected, diam = 4, distEven ≤ 1+σ everywhere, n = 2σ+2 ⇒ Hamiltonian path. Neither the triangle nor the Hall hypothesis is used.
- **`trace_of_card_le`**: the same for n ≤ 2σ+2, combining the above with the existing `trace_at_most_twice_second_add_one` for n ≤ 2σ+1.
- **`trace_of_pendant`**: the whole minDegree = 1 case, since then n ≤ 2(σ+1). This finishes what the earlier `pendant_structure` partial left open.
- **`H1Residual` / `H1_of_residual : H1Residual → H1`**: H1 with the two extra hypotheses `2σ+3 ≤ card V` and `2 ≤ minDegree`. This is the exact remaining target.

**Proof idea** (new relative to the earlier agents). Let r be a minimum-degree vertex, so every other vertex has degree ≥ σ.
1. **Some c ≠ r has degree ≥ σ+1** (`exists_high`). Otherwise every x ≠ r has degree exactly σ.
   - Counting n = 2σ+2 against σ neighbours and at most σ+1 even-distance vertices gives each such x a vertex at distance exactly 3 (`far`).
   - Two vertices ≠ r at distance ≥ 3 have disjoint closed neighbourhoods of total size n, so those cover V (`cover`).
   - The midpoint of a distance-4 pair is not covered, so every such pair contains r; say dist r t = 4 with midpoint y.
   - Distance-3 partners w1 of t and w2 of y then force dist y w2 ≤ 2, a contradiction.
2. **Closure.** Take an edge-maximal non-traceable H ⊇ G (`maximal_nontraceable`); non-adjacent pairs have H-degree sum ≤ 2σ.
   - A vertex off r with H-degree ≥ σ+1 is H-adjacent to every other vertex off r.
   - A vertex off r with H-degree σ keeps its G-neighbourhood.
   - If both kinds exist, any two vertices off r are within G-distance 2, contradicting diam 4.
   - So H − r is complete and H is traceable (`path_of_clique_off_vertex`), a contradiction.

**Caveat for reuse.** The file imports a second reduction module, `OMAReductions.R_..._R1_H1_R1_H1_R1`, for the closure lemmas. A final submission in site format would have to copy those lemmas in (about 300 lines) rather than import them.

**What blocks the rest.** For n ≥ 2σ+3 the degree-sum closure gives nothing. The earlier agents' exhaustive n ≤ 11 data contains near-regular residual graphs whose closure adds no edges:
- n=10: `ICOcePcL_`, degrees (2,3,3,3,3,3,3,3,3,4).
- n=11: one graph with degrees (2,4,4,4,4,4,4,4,4,4,4) and one with (2,4,…,4,5,5).

In that data the residual has 21 graphs at n=9, 5 at n=10 and 116 at n=11, all traceable; no counterexample is known. A proof there needs a different, structural argument, and I did not find one. The triangle and Hall hypotheses are untouched so far and are presumably needed only in this residual.

### Job `v2_w189_R1-H2-R1-H1_B`

OPEN

**What the exhaustive computation shows** (all connected graphs on n ≤ 10 via geng; n = 11 re-checked from job C's 673-graph list, whose completeness I did not verify because I stopped my own n = 11 run):

- **No counterexample.** Every graph satisfying the H1 hypotheses has a Hamiltonian path, so there is no FALSE or BUG finding.

  | n | 6 | 7 | 8 | 9 | 10 | 11 |
  |---|---|---|---|---|---|---|
  | instances | 1 | 1 | 19 | 20 | 855 | 673 |

- **Order is pinned near 2σ.** Every instance has 2σ+2 ≤ n ≤ 2σ+4. The 2σ+4 case occurs only at σ = 3, n = 10 (5 graphs); n = 12 was not enumerated. I have no proof of the upper bound.
- **Closure alone does not work.** The (n−1)-closure is complete for all instances except three: `ICOcePcL_` (n = 10), `JCOcbXkuDg?` and `JCOceqsZBW_` (n = 11). All three have δ = 2 and are almost σ-regular, so nonadjacent degree sums are only 2σ = n−4 or n−3.
- **No rigid layer structure.** From an eccentricity-4 vertex, layers are not forced to be cliques, and consecutive layers are not forced to be completely joined: missing edges grow with n (up to 13 at n = 11), and a layer can be independent. A "blow-up of a path" proof is ruled out.
- **Connectivity varies.** Among instances with n ≥ 2σ+3, vertex connectivity is 1 or 2. When δ = σ (n = 11, 10 graphs) it is always 1; the seven I displayed are two near-cliques K_{σ+1} glued through a cut vertex, but for δ = 2 or 3 the shapes are much more varied.

**One identity that may help later.** For adjacent x, y: n = distEven(x) + distEven(y) − E + O, where E and O count vertices equidistant from x and y at even and odd distance respectively. So when n ≥ 2σ+3, every edge lies in a triangle or has a common distance-3 vertex.

**Comparison with other attempts (read afterwards).**
- Job C's `v2C_split189.lean` reduces H1 to n ≥ 2σ+3 and δ ≥ 2, using `theorem_C` from reduction R2 for n ≤ 2σ+2. I did not compile it, and it imports the R2 module, which the stated submission format (reduction import plus Mathlib only) may not allow. My data is consistent with that split: every δ = 1 instance has n = 2σ+2.
- Wave 1's `w189s_pendant.lean` states the δ = 1 structure (n = 2σ+2, layers (1, 1, σ−1, σ, 1)); I did not compile it either.
- The sibling proof (R1.H1.R1.H1.R1.H1) covers a much more constrained diameter-3 sub-case and does not transfer.

**What blocks a proof.** The residual case needs two things I could not supply: a proof that n ≤ 2σ+4, and a stability-type argument for non-traceable graphs whose nonadjacent degree sums can fall to n−4 (Ore needs n−1), using the Hall and even-distance hypotheses to exclude the extremal configurations.

Files are in `<repo>/pipeline/attempts/swarm200/v2_w189_R1-H2-R1-H1_B/`:
- `filtB.cpp` — hypothesis filter plus Hamiltonian-path check
- `out4_6.txt` … `out4_9.txt`, `c10.txt`, `c11.txt` — instance lists
- `anaB.py`, `layB2.py`, `connB.py`, `showB.py` — closure, layer, connectivity and display analyses

### Job `v2_w189_R1-H2-R1-H1_C`

PARTIAL — the step is reduced in Lean to the residual case `2σ+3 ≤ n` and `δ ≥ 2`; that residual is still open and nothing was submitted.

**Proved in Lean** (compiles with 0 errors, 0 sorry under `oma_lean_check.sh`): `<repo>/pipeline/attempts/swarm200/v2_w189_R1-H2-R1-H1_C/v2C_split189.lean`
- `OMA.W189SplitC.H1core` is the step's statement with two extra hypotheses: `2 * secondSmallestDegree G + 3 ≤ Fintype.card V` and `2 ≤ G.minDegree`.
- `OMA.W189SplitC.H1_of_core : H1core → OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1_H2_R1.H1`.
- The case `n ≤ 2σ+2` is closed by `theorem_C` from reduction R2, which needs no diameter, triangle or Hall hypothesis.
- Because `n ≤ (δ+1)(σ+1)`, that case contains every graph with `δ ≤ 1`, so the whole pendant case is done (this supersedes the earlier `w189s_pendant.lean` partial).
- This file imports the R2 reduction module as well as R1.H2.R1, so it is not in submission format. A submittable version would need the roughly 1300 lines behind `theorem_C` inlined.

**What blocks the residual** (diameter 4, a triangle, `n ≥ 2σ+3`, `δ ≥ 2`):
- It is essentially R2's own open steps H1/H2 restricted to diameter 4 with a triangle.
- It is not structurally rigid. In the earlier exhaustive enumerations it has 20 graphs at n=9, 5 at n=10 and 673 at n=11, mixing graphs with and without a cut vertex and with zero or one low-degree vertex. In that data n is 2σ+3, or 2σ+4 for n=10, σ=3.
- A pure closure argument (the sibling's method) cannot work: the path closure (join non-adjacent u, v when deg u + deg v ≥ n−1) adds no edges at all on three residual graphs, `ICOcePcL_`, `JCOcbXkuDg?` and `JCOceqsZBW_`. The first two were already identified by wave 1.
- Chvátal–Erdős (α ≤ κ+1) also fails on many of the n=8–9 graphs satisfying the step's hypotheses.
- One necessary condition I derived on paper (not in Lean): in the residual every edge xy has a vertex z with d(x,z) = d(y,z) ∈ {1,3}. I found no way to turn it into a path construction.

Files are in `<repo>/pipeline/attempts/swarm200/v2_w189_R1-H2-R1-H1_C/`:
- `v2C_split189.lean`
- `resid_c.py`
- `clos_c.py`
- `show_c.py`

### Job `v2_w189_R1-H2-R1-H2_B`

SKIP

- No computation, Lean compile, or submission was run, and no work directory or files were created.
- I read the job file, `<repo>/pipeline/r4_brief.md`, the reduction file `<repo>/oma/reductions/WrittenOnTheWallII.GraphConjecture189.conjecture189.R1.H2.R1.lean` and the problem file.
- The target would have been `H2` in that reduction file (diameter five, with a triangle); it remains unattempted by this job.

### Job `v2_w189_R2-H2_A`

OPEN

**Earlier agents' work:** none of the earlier directories for this step contains a notes file or names a residual case. They hold only exhaustive and simulated-annealing testers (no counterexample for n ≤ 11) and one Lean partial, `w189_R2-H2_split/w189_R2H2_split_partial.lean`. So there was no residual case to attack; H2 as a whole is still the open core of the conjecture.

**New counterexample search (found none):**
- I searched weighted blow-ups: each vertex of a connected base graph becomes a clique or an independent set of chosen size.
- Coverage: all connected bases on 3–5 vertices with weights ≤ 6, 6 vertices with weights ≤ 5, 7 vertices with weights ≤ 4, and 8 vertices with weights ≤ 2 (n up to 30).
- About 104 million blow-ups satisfy `distEven ≤ 1+σ`; about 2.25 million of those also have `n ≥ 2σ+3`.
- None has a scattering certificate (a class-union set S with `c(G−S) ≥ |S|+2`), and a rotation-extension heuristic found a Hamiltonian path in every one (0 unknown).
- The search did not filter for 2-connectivity, so it tests the full conjecture on these families, not only H2.
- The hypothesis class is infinite and tight (for example C7[K_t] has n = 7t, σ = 3t−1), so any proof has to be sharp.

**New Lean partial (compiles: errors=0, sorry_decls=0 under `oma_lean_check.sh`):** it copies the earlier lemmas (`edge_equidistant`, `two_le_degree`, `exists_degree_eq_second`, `far_count`, `H2_structure`) and adds three.
- `pathNbrs_le`: generalizes the reduction's `lemma5c`. For a longest path `l` and an off-path vertex `y` with k ≥ 1 neighbours on `l`, `k + 2 ≤ distEven G y`, with no assumption on off-path neighbours. Under the hypothesis this means every off-path vertex has at most σ−1 path neighbours.
- `offpath_nbr`: under the distEven hypothesis and min degree ≥ 1, every off-path vertex with `σ ≤ deg y` has an off-path neighbour.
- `offpath_pair`: of any two distinct off-path vertices, at least one has an off-path neighbour. So `G − P` has at most one trivial component, and it can only be the unique vertex of degree below σ.

**What blocks:** in a non-traceable instance every longest path leaves components of size ≥ 2 (or the single low-degree vertex). Turning that into a contradiction needs a tight Ore/closure-type argument for 2-connected graphs with `|N₂(v) ∪ N₄(v) ∪ …| ≤ σ`. I found no such argument; this looks like a research-level gap, not a formalization one.

Files are in `<repo>/pipeline/attempts/swarm200/v2_w189_R2-H2_A/`:
- `v2A_partial.lean`
- `blowA.cpp`
- `blow_b*.err`
- `blow_b*.out`

### Job `v2_w189_R2-H2_B`

OPEN

I did not prove the step and submitted nothing. The step is the 2-connected case of WOWII conjecture 189 with n ≥ 2σ+3, which is essentially the whole open part of the conjecture. I found no paper proof that could go into Lean.

**What H2 asks.** For a 2-connected graph G where every vertex v has distEven(v) ≤ 1+σ and n ≥ 2σ+3, show that G has a Hamiltonian path.

**What I computed:**
- An earlier run left a scan of about 900M connected graphs with n=11. Combined with my own checks for n ≤ 10, there are 7248 graphs that meet all the hypotheses: n=9 (85), n=10 (24) and n=11 (7139).
- All 7248 have connectivity κ ≥ 2, which suggests H1 has no instances in this range.
- σ always takes its largest allowed value: 3 for n=9 and 10, 4 for n=11. Nothing meets the hypotheses for n ≤ 8, and nothing has σ=3 at n=11.
- In the examples I looked at, distEven(v) equals σ+1 at every vertex.
- **Stronger pattern:** all 7248 graphs have a Hamiltonian cycle, not just a path. There is no counterexample and no sign that the step is FALSE.
- **Chvátal–Erdős does not apply:** many of these graphs have κ=2 with α=4 or 5, so the usual "κ ≥ α−1" route to a Hamiltonian path fails.

**Partial theory, on paper only:**
1. The diameter is at least 3. If it were 2, every vertex would have degree at least n−1−σ, which is more than σ, so σ itself would be at least n−1−σ and n ≤ 2σ+1, a contradiction.
2. Every edge uv has a vertex at the same distance from u and from v. This is because |E(u)|+|E(v)| ≤ 2σ+2 < n, where E(v) is the set of vertices at even distance from v.
3. The graph whose edges join vertices at odd distance in G has minimum degree at least n−σ−1, which is more than n/2. So it satisfies Dirac's condition, but that does not give anything for G itself.
4. Take a longest cycle C and a vertex w off it with deg(w) ≥ σ, where {w} is a whole component of G−C. Then E(w) is exactly {w} plus the successors of w's neighbours on C, and also exactly {w} plus their predecessors. So C has even length 2a and w is adjacent to every other vertex of C.

**What blocked me.** When the component of G−C containing w has more than one vertex, the successor vertices no longer sit at a controlled parity of distance from w. I found no argument that closes this case, so there is no Lean development. The infrastructure in the R2 reduction file (degree_pair, rotation, the crossing-chord argument) would only matter once such an argument exists.

**Files** are in <repo>/pipeline/attempts/swarm200/v2_w189_R2-H2_B/b2/:
- `sat.g6`: all 7248 graphs that meet the hypotheses
- `hc.cpp`: Hamiltonian cycle check (all 7248 passed)
- `ka.cpp`: κ and α histogram
- `chk.cpp`: hypothesis and Hamiltonicity checker for larger n
- `an.py`: prints distance layers for a graph

The earlier agent's scans are one directory up, in `s11/`, `s9.txt` and `s10_*.txt`.

### Job `v2_w189_R2-H2_C`

OPEN

No new Lean was written in this job. The only Lean partial for this step is the earlier one at `<repo>/pipeline/attempts/swarm200/w189_R2-H2_split/w189_R2H2_split_partial.lean`, which I read but did not recompile.

**What the step is:** H2 is the 2-connected case with `n ≥ 2σ+3`, which is the regime where the Ore-type degree sum from `lemma4` gives nothing (`d(a)+d(b) ≤ m-1 ≤ n-2` is no contradiction).

**Strengthenings tested on earlier agents' enumerated lists of hypothesis graphs with `n ≥ 2σ+3`** (2 graphs at n=7, 85 at n=9, 24 at n=10; n=11 sampled, every 5th or every 20th of 7139):

| Candidate stronger statement | Result |
|---|---|
| Chvátal–Erdős for paths, `α ≤ κ+1` | False: fails at n=9 (10 graphs), n=10 (5), n=11 (57 of the 356 sampled), with α up to 5 and κ = 2 |
| Bondy–Chvátal `(n-1)`-closure is complete | Not established: the earlier closure agent's script was built to list failures, but its output was not saved |
| Ore-type degree sum | Fails: the deficit runs from -4 to -1 at n=11 (earlier agent's data) |
| Every such graph has a Hamiltonian cycle | Holds on all graphs checked, but is no easier to prove |
| Every such graph is 2-connected (which would make sibling H1 vacuous) | Holds on all graphs checked |
| Scattering number ≤ 0 | Holds on all graphs checked |
| `n ≤ 3σ+1` | Holds on all data: the only (n,σ) pairs occurring are (7,2), (9,3), (10,3), (11,4), and none occur at n=8 |

- **Slack at n=10:** an earlier agent's scan shows non-traceable 2-connected graphs with `n ≥ 2σ+3` exist at `max distEven = σ+3` but none at `σ+2`. The hypothesis in H2 is `≤ σ+1`.
- **Blow-up family:** C7 with each vertex replaced by a clique K_t satisfies the hypotheses with n = 7t and σ = 3t-1, so the hypothesis class is infinite.
- **Why no induction:** none of the surviving candidates is closed under vertex deletion, so none gives an inductive strengthening.

**Split that is available but does not close:** take a longest path P that is not Hamiltonian.
- **Closed case:** by `lemma5c` in the reduction file, any off-path vertex with all its neighbours on P has degree ≤ σ-1, so it must be the unique low-degree vertex x₀.
- **Open case:** every off-path vertex other than x₀ has an off-path neighbour, so G−P has a component with at least 2 vertices attached to P at 2 or more places. The parity of distances from that component to the successors of its attachment points is uncontrolled, and I found no argument.

Files are in `<repo>/pipeline/attempts/swarm200/v2_w189_R2-H2_C/`:
- `v2c_stat.py`
- `v2c_ce.py`
- `hyp7.g6`
- `hyp9.g6`
- `hyp10.g6`
- `hyp11.g6`

### Job `w189_R1-H1-R1-H1-R1-H2_closure`

PARTIAL the order-`2s+2` case of H2 is fully proved in Lean, so H2 is reduced to orders `n ≥ 2s+3`; H2 itself stays open and nothing was submitted.

**What was proved** (`oma_lean_check.sh`: `exit=0 errors=0 sorry_decls=0`)

File: `<repo>/pipeline/attempts/swarm200/w189_R1-H1-R1-H1-R1-H2_closure/cl_tight.lean`, namespace `OMA.Closure189`.

- **`trace_tight`**: if G is connected, `minDegree = 2`, `N(v) = {u,w}`, `distEven x ≤ 1 + s` for all x, and `card V = 2s+2`, then G has a Hamiltonian path. It does not use the diameter, Hall, triangle or eccentricity hypotheses.
- **`reduce : H2b → H2`**, where `H2b` is H2 with the lower bound `2s+2 ≤ card V` replaced by `2s+3 ≤ card V`. This is the same `H2b` as in the split job's `w189_H2_split_reduction.lean`, so its `H2a` residual is now discharged.

**Proof idea (closure/extremal)**

1. Take a maximal non-traceable H ⊇ G via `maximal_nontraceable`; non-adjacent pairs have H-degree sum ≤ 2s.
2. So any non-adjacent pair off v has both H-degrees equal to s, and a vertex off v with H-degree above s is adjacent to everything off v.
3. A vertex of G-degree s has a vertex at distance > 2 (from `order_from_center` and the distEven bound). A high-degree vertex would be a common neighbour that rules this out, so every vertex off v has degree exactly s and H = G.
4. For two such vertices x, y at distance > 2, the closed neighbourhoods partition V. If u ~ w, this forces `{u,v,w}` to be a component, contradicting connectivity.
5. If u ≁ w, then A = N(u)∖{v} and C = N(w)∖{v} are disjoint cliques of size s−1 and exactly one vertex r remains, adjacent to all of A. The spanning path is r, A…, u, v, w, C….

**Why H2 is not closed by this strategy**

- **Closure stalls at `n = 2s+3`:** on 5 of the 80 exhaustively enumerated hypothesis graphs at n=11, s=4, the (n−1)-closure adds no edge at all. Examples: ``J?`DeXs\Dc?``, `JCOedGtZEc?`, `JCOedJQZDi?`, `JCOeeesZDh?`, ``J?`DdfK\Bg_``. They are near-regular of degree s and are traceable, but only by a direct argument.
- **The gap `k = n − 2s − 2` is likely unbounded:** blowing up C7 with cliques of size t gives s = 3t−1, n = 7t, every |N2| = 2t ≤ s, so k = t ≈ s/3, and degree sums 6t−2 fall below n−1. I did not build a variant with a degree-2 vertex or check it against the full H2 hypotheses, so this is a heuristic, not a verified family.
- **Where closure does work:** it completes off v on all 51 graphs at n=10, 75 of 80 at n=11, and all sampled annealing hits at n=12–16 with k ≤ 2.

A full proof of `H2b` would need a local-condition Hamiltonicity theorem (Asratian–Khachatrian type) or a per-k structure theory. No counterexample was found, and the step is not FALSE as far as the data shows.

### Job `w189_R1-H1-R1-H1-R1-H2_compute`

OPEN

**Exhaustive test of the exact Lean statement** (`geng -c -d2`, all connected graphs with min degree at least 2):

| n | graphs read | satisfy all H2 hypotheses | no Hamiltonian path |
|---|---|---|---|
| 6, 7 | 61 / 507 | 0 | 0 |
| 8 | 7,442 | 2 | 0 |
| 9 | 197,772 | 1 | 0 |
| 10 | 9,808,209 | 51 | 0 |
| 11 | 902,884,343 | 80 | 0 |

For n = 12..18 I relied on the earlier agent's simulated-annealing logs (for example 1.83M distinct hypothesis-satisfying graphs at n=12), which also show no counterexample. My own s-targeted annealing run produced only 10 hits, all at n=14, s=5 and all traceable.

**What the data says about a proof:**

1. **The closure argument used in the parent file does not reach this step.** Every instance for n ≤ 11 has n = 2s+2 or 2s+3, but annealing found instances with n = 2s+4 (n=14, s=5, e.g. `MH[xRVHD`ml\Deox?`, layers from v of sizes 1, 2, 5, 6). So the gap n − 2s − 2 is not bounded by 1, and the "maximal non-traceable supergraph with degree sum < n − 1" argument cannot close it.

2. **The distEven bound is what excludes the non-traceable graphs, with slack.** I dropped only the hypothesis `distEven x ≤ 1 + s` and kept the rest.
   - The remaining hypotheses pass 2,832 graphs at n=9, 34,040 at n=10 and 3,288,427 at n=11.
   - Of those, the non-traceable ones number 4 at n=9 (s=2), 2 at n=10 (s=3) and 51 at n=11 (s=3).
   - Every one of them violates the distEven bound by at least 3 (max distEven − (1+s) is 3, 4 or 5).
   - The six at n = 9 and 10, which I inspected, are scattering-type graphs: sparse, with a small cut set (e.g. `I?AADxy~?`: removing {7,8,9} leaves 5 components).

3. **Partial structure, by hand and not formalized.** Let L2 and L3 be the vertices at distance 2 and 3 from v, and k = n − 2s − 2.
   - |L2| ≤ s and |L3| ≥ s + k − 1.
   - u and w are each adjacent to all but at most two vertices of L2.
   - Every vertex x satisfies deg x + #{y : dist x y = 3} ≥ s + 1 + k.
   - A cut vertex whose removal leaves 3 components is impossible: diameter 3 forces two of the components to be fully adjacent to it, which gives distEven ≥ s + 2.

**What blocked:** a full proof needs a theorem of the form "min degree about n/3, plus Hall, plus diameter 3, plus the distEven bound, implies traceable, with scattering exceptions". That is the core difficulty of the open conjecture and is not in Mathlib; I judged it out of reach for this job after the analysis above and did not start a Lean file. This reduction is not shown to be a dead end, since H2 looks true, but H2 keeps essentially the full difficulty.

Files are in `<repo>/pipeline/attempts/swarm200/w189_R1-H1-R1-H1-R1-H2_compute/`:
- `h2chk.cpp` — exact-statement tester (copied from the earlier agent's `chkp.cpp`)
- `h2exc.cpp` — same tester with the distEven hypothesis dropped, reporting the excess
- `sas.cpp` — annealing with a target s
- `an.py`, `show.py` — structure dumps
- `p8.out` .. `p11_*.out` — all 134 hypothesis-satisfying graphs for n ≤ 11
- `e9.out` .. `e11_*.out` — the 57 non-traceable graphs with distEven dropped
- `sas_14_5.out` — the n = 2s+4 instances

### Job `w189_R1-H1-R1-H1-R1-H2_split`

PARTIAL three-way split of H2 proved in Lean (no sorry, compiles clean); nothing submitted, residuals H2a/H2b/H2c remain open

**Not vacuous or false as formalized:** the hypotheses are satisfiable and no counterexample was found.
- Exhaustive over all graphs with n ≤ 10: 2 instances at n=8, 1 at n=9, 51 at n=10, all traceable.
- Simulated annealing at n=11..15 found about 1.47M distinct hypothesis-satisfying graphs, all traceable.

**Proved** in `<repo>/pipeline/attempts/swarm200/w189_R1-H1-R1-H1-R1-H2_split/w189_H2_split3.lean` (`oma_lean_check.sh`: errors=0, sorry_decls=0), namespace `OMA.Split189H2`, with s = `secondSmallestDegree`:
- **`far_witness`:** if `dist u x = 3` for some x, with diam 3 and v ~ u, then some y at even distance from v is not adjacent to u.
- **`degree_le_of_far`:** `deg u ≤ s + (if u ~ w then 1 else 0)`. This sharpens the reduction file's `near_twins` bound (s+2 / s+1) by one, using the eccentricity-3 hypothesis.
- **`degree_window`:** packages `s ≤ deg u ≤ s + [u~w]`, and symmetrically for w.
- **`split : H2a → H2b → H2c → H2`:** the n = 2s+2 subcase with deg u = s+1 or deg w = s+1 is closed by `trace_of_boundary_neighbor`.

**Precise residuals** (each keeps the H2 hypotheses plus the extra ones listed):
- **H2a:** n = 2s+2 and deg u = deg w = s; u ~ w is not fixed (both occur).
- **H2b:** 2s+3 ≤ n ≤ 3(s+1), u ~ w, and deg u, deg w ∈ {s, s+1}. The triangle hypothesis is dropped as redundant.
- **H2c:** 2s+3 ≤ n ≤ 3(s+1), u ≁ w, and deg u = deg w = s. This case is not vacuous: a targeted search (`split_sc.cpp`, output `split_sc_13.txt`) found 142 instances at n=13, s=5, all traceable.

**Empirical observations, not proved:** every instance found has n ≤ 2s+4, and the only n = 2s+4 instances (35, at n=14, s=5) have u ~ w and deg u = deg w = s+1. The untargeted runs found no u ≁ w instance with n ≥ 2s+3; only the targeted search did.

**What blocked a full proof:** all three residuals need a genuine Hamiltonian-path argument that I did not find. H2a is the tight case: in the saturated graph H from `maximal_nontraceable`, any two non-adjacent vertices other than v both have H-degree exactly s. Finishing it would need a Chvátal/Pósa-type argument that is not in Mathlib.

Search code and raw outputs (`split_feat*`, `split_sa*`, `split_sb*`, `split_sc*`) are in the same directory. The older two-way split `w189_H2_split_reduction.lean` there is superseded and was not recompiled.

### Job `w189_R1-H1-R1-H2_closure`

OPEN

**Why the closure strategy does not close this step**

Write s for the second-smallest degree and call a vertex *central* if its eccentricity is at most 2. In diameter 3 the hypothesis says every vertex has at most s vertices at distance 2.

- **Small order (pen-and-paper, not formalised):** if n ≤ 2s+1, every pair avoiding the one possible low-degree vertex has degree sum ≥ n-1, so the (n-1)-closure is complete and G is traceable.
- **Central vertex (pen-and-paper, not formalised):** a central vertex c has degree ≥ n-1-s, so c becomes universal in the closure.
- **Central vertex (empirical only):** whenever a central vertex exists, the closure came out complete in every hypothesis graph tested. That covers n ≤ 11 exhaustively (`geng -c -d3`, about 1.9M graphs at n=11) and roughly 62k annealing hits at n=12–14. I could not prove this; the closure needs several rounds and I found no lower bound on the number of central vertices.
- **No central vertex (the obstruction):** such graphs exist and the closure usually adds no edges at all. Counting only graphs with a triangle, there are 1 at n=8, 5 at n=10 and 8 at n=11 (7 of those 8 have incomplete closure). They include:
  - two copies of K_{s+1} minus an edge joined by two edges (e.g. `GCXmd_`, `ICdbJNWm?`);
  - the cycle power C_11^2 (`JCQbQpelCq?`).
- **Infinite family (by hand, only C_11^2 machine-checked):** by my distance count the powers C_n^r with 4r+2 ≤ n ≤ 6r+1 are all of this kind — 2r-regular, diameter 3, exactly 2r vertices at distance 2, with a triangle, and Hall's condition holds by regularity. Any proof of this step must handle that family, where no degree-sum closure applies.

**One reusable lemma (pen-and-paper, not formalised)**

If P is a longest path and w is off P with all its neighbours on P, then the successors and predecessors of those neighbours are at least d(w)+1 vertices at distance exactly 2 from w. So d(w) ≥ s is a contradiction. Consequently, a longest path in a counterexample cannot miss exactly one vertex of degree ≥ s. I could not extend this to larger components off the path, such as a clique hanging off a single path vertex.

**Other checks**

- No counterexample turned up: every hypothesis graph the earlier testers examined (n ≤ 11) is traceable, so this is not FALSE on that evidence.
- Chvátal–Erdős does not apply (independence number minus connectivity reaches 3 at n=10), and an Ore-type bound fails because n can reach 3s+1.

**Suggested split, if the orchestrator wants a new reduction**

- H_a: some vertex has eccentricity ≤ 2. This looks provable by closure but needs a Bondy–Chvátal path-closure lemma in Lean; the reduction file only has the Ore version (`trace_of_sum`).
- H_b: every vertex has a vertex at distance 3. This is the genuinely open core.

Files are in `<repo>/pipeline/attempts/swarm200/w189_R1-H1-R1-H2_closure/`:
- `w189c_t.cpp` — hypothesis filter, closure and central-vertex classifier
- `w189c_n11_*.out` — exhaustive n=11 results
- `w189c_nc11.g6` — the n=11 graphs with incomplete closure
- `w189c_sa.cpp` and `w189c_sa_*.g6` — annealing generator and its hits for n=12–14
- `w189c_an.py`, `w189c_cl.py`, `w189c_st.py`, `w189c_show.py`, `w189c_sm.py` — analysis scripts

### Job `w189_R1-H1-R1-H2_compute`

OPEN

**The statement.** H2 says: a connected graph with diameter 3, minimum degree δ ≥ 3, δ+σ+1 < n ≤ (δ+1)(σ+1), `distEven x ≤ 1+σ` for all x, the Hall condition on independent sets, and a triangle has a Hamiltonian path. With diameter 3 the `distEven` hypothesis is exactly |N2(v)| ≤ σ for every vertex, equivalently deg(v) + |N3(v)| ≥ n−1−σ. Vertices of eccentricity ≤ 2 therefore have degree ≥ n−1−σ.

**Counterexample search (all negative).**
- **Earlier exhaustive runs:** the previous agent's tester matches the Lean statement. Its `hyp_le10.g6` holds 29,170 hypothesis-satisfying graphs with n ≤ 10, and its eight n = 11 runs report about 1.9M more, all traceable. I reused these rather than re-running them, and did not confirm that the eight n = 11 parts cover every 11-vertex graph.
- **New blow-up search:** I took every connected base graph on 4 to 8 vertices and replaced each vertex by a clique or an independent set. Weights went up to 5 for bases on 4–5 vertices (n ≤ 22), 4 for 6 (n ≤ 22), 3 for 7 (n ≤ 21) and 2 for 8 (n ≤ 16). About 154M graphs were tested, about 1.39M satisfy the exact H2 hypotheses, and none is non-traceable.

**Why no proof.**
- **Ore fails:** the minimum degree sum over non-adjacent pairs falls 1 to 3 short of n−1 on sampled n = 10 instances.
- **Closure fails:** the (n−1)-closure is not complete for 6 of the 29,170 graphs — the cubic 8-vertex graph `GCXmd_` and five 4-regular 10-vertex graphs such as `I?`rnRWm?`.
- **No density bound:** n is not bounded by 2σ+2. There are cubic 10-vertex instances, and K_t blow-ups of C7 give n = 7t with σ = 3t−1. A tempting shortcut, that N(y) ⊆ N2(x) when dist(x,y) = 3, is false because N(y) can meet N3(x).
- **Longest-path argument stalls:** for a longest path v1..vk with an outside vertex w, {w, v1} ∪ N(w)⁺ is independent and deg(v1)+deg(vk) ≤ k−1. Hall then gives a contradiction only when n ≤ 2σ+2. In the sparse regime one would need a new local argument that uses |N2| ≤ σ directly, and I did not find one.

This step looks like the real open core of conjecture 189 rather than a formalization artifact. I found no vacuity or bug in the statement.

Files are in `<repo>/pipeline/attempts/swarm200/w189_R1-H1-R1-H2_compute/`:
- `w189c_stat.py`
- `w189c_blow.cpp`
- `w189c_b6.out`
- `w189c_b7.out`
- `w189c_b8a.out`
- `w189c_b8b.out`

### Job `w189_R1-H1-R1-H2_direct`

OPEN

No proof of `WrittenOnTheWallII.GraphConjecture189.conjecture189.R1.H1.R1.H2` was found, no Lean file was written, and nothing was submitted. The step is essentially the generic case of the open conjecture (diameter 3, contains a triangle, δ ≥ 3), and I found neither a counterexample nor a formalization bug.

**What the step says:** in diameter 3, `distEven x = 1 + |N2(x)|`, so the hypothesis is |N2(x)| ≤ σ for every x, while every vertex but at most one has degree ≥ σ.

**Numerical evidence**
- **Exhaustive check:** I re-enumerated n = 11 with `geng -c -d3` and the earlier tester `st3`, giving about 1.9M graphs satisfying the hypotheses. The earlier agents' n ≤ 11 runs report zero non-traceable ones.
- **Degree-sum closure:** for n ≤ 10 (29,170 hypothesis graphs) the Bondy–Chvátal (n−1)-closure is complete for all but 6. The exceptions are all regular with n = 2δ+2: one cubic graph on 8 vertices (`GCXmd_`) and five 4-regular graphs on 10 vertices (`I?`rnRWm?`, `I?ovUqs\?`, `ICQrThiu?`, `ICpdepkL_`, `ICdbJNWm?`). A pure closure proof therefore cannot work without a separate argument for these.
- **Chvátal–Erdős does not apply:** the blow-up of P4 with an independent end class (sizes 3,3,1,3; n = 10, δ = σ = 3) satisfies the hypotheses by hand calculation and has α = 4, κ = 1.
- **Extremal shapes are diverse:** they include two near-cliques joined by a few edges, P4 clique blow-ups (n = 3σ+1), and Hall-tight pieces such as `I?aJbdrbw`. No single "two cliques" structure theorem covers them.
- **Patterns that held throughout n ≤ 11 (unproved):** n ≤ δ + 2σ + 1 (no δ = σ = 3 graph at n = 11). For n ≤ 10 only, no three vertices are pairwise at distance 3.

**Proved on paper only (not formalized)**
1. **Off-path vertices:** if P = x_1…x_k is a longest path and w is off P with all neighbours on P, then the successors of its neighbours plus the predecessor of the first one are deg(w)+1 distinct vertices at distance exactly 2. So |N2(w)| ≥ deg(w)+1 > σ unless w is the unique minimum-degree vertex. Hence every other off-path vertex has an off-path neighbour.
2. **Complement of the distance-2 graph:** G ∪ G3 has minimum degree ≥ n−1−σ, so it is Hamiltonian once n ≥ 2σ+2. The case n ≤ 2σ+1 is already handled by `trace_at_most_twice_second_add_one` in the sibling file `...R1.H1.R1.H1.R1.lean`.
3. **Cut vertices:** a cut vertex with three or more components is impossible in diameter 3 under the hypotheses. In the case I worked through (an off-path component attached at a single vertex y, all of it adjacent to y), the component plus y is a K_{σ+1} and the neighbours of y on the other side form a clique. The rest of that side can still be a Hall-tight clique-plus-independent-set piece needing its own alternating-path argument.

**What blocked:** a complete proof seems to need a σ3-type traceability theorem with an exceptional-class analysis, or a long longest-path case analysis whose base cases already include the regular n = 2δ+2 graphs and the Hall-tight split-like pieces. Neither is in Mathlib, and neither looked formalizable in this session at the current machine load (about 187).

**Suggested next reductions**
- Prove n ≤ δ + 2σ + 1, which would give σ3 ≥ n−1.
- Split on whether a longest path misses only the minimum-degree vertex or misses a component of size ≥ 2, using item 1.
- Treat the regular n = 2δ+2 case separately from the closure-complete case.

Files are in `<repo>/pipeline/attempts/swarm200/w189_R1-H1-R1-H2_direct/`:
- `an1.py` (closure statistics)
- `an3.py` (distance-3 and degree-sum statistics)
- `run11.sh` (n = 11 enumeration)
- `h11_0.txt` … `h11_5.txt` (n = 11 hypothesis graphs as `ST n δ σ def g6` lines; a few lines are garbled by interleaved `EX` output)

### Job `w189_R1-H1-R1-H2_split`

PARTIAL structural lemmas for H2 proved in Lean (sorry-free); the Hamiltonian-path conclusion itself remains open, nothing submitted.

**Not vacuous, not a formalization bug.** I re-checked the 24 order-10 graphs left by the earlier agent (`wowii_swarm/step_189_R1.H1.R1.H2/ex10.txt`) against the Hall hypothesis, which the earlier tester did not check on traceable graphs. All 24 satisfy every hypothesis of H2 (δ = σ = 3). There is also an infinite family: two K_m joined by a partial matching of size k with 1 ≤ k < m and m ≥ 4, which has n = 2m and δ = σ = m−1. So the hypotheses are consistent for unbounded n and no finite check can close the step.

**No counterexample.** The earlier exhaustive run at n = 11 reports nonham 0 in the two shard outputs I read, and its n = 10 output lists only traceable graphs. Hand analysis of toughness-type obstructions (separator S with |S|+2 clique components) fails the distEven bound by exactly 1 in each family I tried:
- triangle with three pendant cliques;
- two hubs each complete to two cliques;
- twin-hub generalisations;
- K_{k,k}-like core plus cliques.

**Proved in Lean** (`oma_lean_check.sh`: errors=0, sorry_decls=0), in namespace `OMA.W189SplitLevels`, writing N2(x), N3(x) for the sets of vertices at distance 2 and 3 from x:
- `dist_two_card_le`: for every x, |N2(x)| ≤ σ (uses only the distEven hypothesis).
- `card_levels`: connected and diam = 3 give n = 1 + deg x + |N2(x)| + |N3(x)|.
- `card_le_far`: n ≤ 1 + deg x + σ + |N3(x)|.
- `degree_ge_of_ecc_le_two`: a vertex of eccentricity ≤ 2 has deg ≥ n − 1 − σ.
- `exists_far_of_small_degree`: deg x + σ + 1 < n implies some z at distance 3 from x.
- `step_structure`: under the H2 hypotheses there is a min-degree vertex x with a vertex at distance 3, every y ≠ x has deg y ≥ σ, and every vertex of eccentricity ≤ 2 has degree > δ and ≥ n − 1 − σ.

**Residual (open):** the lemmas do not split H2 into cases, so the residual is H2 itself: no Hamiltonian-path construction was found. The picture they give is: "low" vertices (deg < n−1−σ, all of eccentricity 3, all but at most one of degree ≥ σ) versus "high" vertices (eccentricity ≤ 2, deg ≥ n−1−σ), with every distance-2 sphere of size ≤ σ.

Standard sufficient conditions do not apply. Ore fails: the earlier agent's `ex10.txt` records minimum nonadjacent degree sums of n−2 to n−4 on these graphs. Chvátal–Erdős fails: my re-analysis finds graphs with α = 4, κ = 1.

One further fact, by paper argument only (not formalized): under H2 no cut vertex leaves ≥ 3 components. Two components fully adjacent to the cut vertex s would force every vertex a of the smaller one to have |N2(a)| > deg a, hence deg a < σ, hence a single vertex of degree 1, contradicting δ ≥ 3.

Files are in `<repo>/pipeline/attempts/swarm200/w189_R1-H1-R1-H2_split/`:
- `w189s_levels.lean`
- `w189s_an.py`

### Job `w189_R1-H2-R1-H1_closure`

OPEN

**Why the closure strategy fails here:** the Bondy–Chvátal closure for Hamiltonian paths (join nonadjacent u, v when deg u + deg v ≥ n−1) cannot prove H1 on its own. There are graphs satisfying every H1 hypothesis where no nonadjacent pair reaches that degree sum, so the closure adds no edge.

| Graphs satisfying all H1 hypotheses | Count | Closure complete | Closure adds nothing |
|---|---|---|---|
| n ≤ 9 (exhaustive lists from the `_compute` sibling) | 41 | 41 | 0 |
| n = 10 (exhaustive, earlier agent) | 855 | 854 | 1 |
| n = 11 (exhaustive, earlier agent) | 673 | 671 | 2 |
| Clique blow-ups of the three exceptions, n = 13..19 | 872 | 200 | 672 |

- **The three exceptions:** `ICOcePcL_` (n=10, δ=2, σ=3, Petersen-like), `JCOcbXkuDg?` and `JCOceqsZBW_` (n=11, δ=2, σ=4, near-bipartite 6+5 with a few inside edges).
- **Blow-up family:** replacing each vertex of an exception by a clique of size 1–3 keeps all H1 hypotheses in 872 weightings; the 672 closure-trivial ones span δ from 2 to 6 and σ from 5 to 8.
- **No counterexample:** all 872 blow-ups have a Hamiltonian path, as do all the exhaustive small cases.

**What closure does cover:** if n ≤ 2σ+1, the closure makes G minus the unique low-degree vertex complete, so G is traceable. I did not formalise this. Two vertices of degree ≥ σ at distance 4 force n ≥ 2σ+3, so the case only arises when every distance-4 pair contains the low vertex — not the general situation.

**What blocks a proof:**
- **Pendant case (δ=1):** n = 2σ+2 is forced, and the graph splits into the two even-distance sets of the pendant vertex and its neighbour. The remaining 2σ vertices have degree sums of only about 2σ−1, which is short of an Ore/Pósa/Chvátal-type degree condition for a Hamiltonian path from a prescribed side, and the triangles remove the rigidity that the triangle-free proof relied on.
- **Longest-path / Pósa rotation:** this only gives that rotation endpoints lie at distance ≤ 2 from the fixed end, which the bound distEven ≤ 1+σ absorbs without contradiction.
- **General difficulty:** H1 is exactly the diameter-4, triangle-containing case of the open conjecture, since its other hypotheses are consequences or earlier reductions.

Files are in `<repo>/pipeline/attempts/swarm200/w189_R1-H2-R1-H1_closure/`:
- `w189c_clos.py` — closure statistics
- `w189c_blow.py` — blow-up generator
- `w189c_blow.g6` — the 872 blow-up graphs
- `w189c_chk.cpp` — H1 hypothesis and Hamiltonian-path checker
- `w189c_blowpass.txt` — the 872 graphs that pass all hypotheses
- `w189c_show.py` — adjacency and even-set printer

### Job `w189_R1-H2-R1-H1_compute`

OPEN

**What the computation shows**
- **n ≤ 11, exhaustive (earlier agents, outputs reused):** every graph satisfying all H1 hypotheses has a Hamiltonian path. There are 855 such graphs at n=10 and 673 at n=11.
- **n = 12, pendant case (new, this run):** I enumerated all 187,095,836 connected 11-vertex graphs with min degree ≥ 4 and attached a pendant vertex at every admissible vertex. 336,419 configurations satisfy the H1 hypotheses and 0 lack a Hamiltonian path. The tester reproduces the known pendant-case counts at n=8 (15) and n=10 (756).
- **Blow-up search (leftover from the earlier interrupted run of this job):** clique/independent blow-ups of 7- and 8-vertex base graphs gave 0 toughness-type obstructions in every slice that finished. Two 8-vertex slices (`b83_1`, `b83_4`) had not finished.
- **n = 12 with min degree ≥ 2 was not searched.** I found no usable lower bound on σ, and unrestricted `geng 12` is about 1.6e11 graphs.

**Structure found**
- **Pendant case forces n = 2σ+2 in the data.** With a pendant w on a, Even(w) = Odd(a), so both parity classes of a have at most σ+1 vertices. Every pendant example (n = 8, 10, 12) has exactly σ+1 in each, so G−w has 2σ+1 vertices with all degrees ≥ σ except a (≥ σ−1), and the goal becomes a Hamiltonian path of G−w starting at a.
- **Min degree ≥ 2 is near-Dirac too.** At n ≤ 11, n − 2σ is 2, 3 or 4, so all vertices but one have degree at least (n−4)/2. I could not prove n ≤ 2σ+4 in general.
- **The Ore-type closure does not settle it.** The closure under deg u + deg v ≥ n−1 is complete on all but three of the passing graphs; the exceptions are `ICOcePcL_`, `JCOcbXkuDg?` and one more at n=11, where no edge can be added at all.
- **No rigid shape.** Unlike the triangle-free case, the 855 graphs at n=10 span triangle counts from 4 to 34 and max degrees 5 to 7.

**What blocked**
A proof needs a near-Dirac Hamiltonian-path theorem (rotation/extension with exceptional cases) plus a proof of the n ≤ 2σ+O(1) bound. Neither is in Mathlib, and I judged that out of reach for this session.

One thing to know: a process chain from the earlier interrupted run of this same job label (PID 802769, `blow 3` on 8-vertex graphs) was still running in the work directory when I last checked. I left it alone.

Files are in `<repo>/pipeline/attempts/swarm200/w189_R1-H2-R1-H1_compute/`:
- `pend12.cpp`
- `pd12_0.out` … `pd12_4.out` (with matching `.err` totals)
- `clos2.py`

### Job `w189_R1-H2-R1-H1_direct`

OPEN

No proof of `WrittenOnTheWallII.GraphConjecture189.conjecture189.R1.H2.R1.H1` (diameter four, with a triangle) and no counterexample; nothing was submitted and no Lean file was written.

**Why it is open:** every extra hypothesis of H1 is something reduction R1 already derives from the conjecture's own hypothesis, so H1 is exactly conjecture 189 restricted to diameter 4 with a triangle. I found no argument that closes it.

**What I established:**
- **No rigid structure.** On the earlier agents' lists of hypothesis-satisfying graphs (855 at n=10, 673 at n=11, all traceable), I profiled every vertex against every 4-geodesic. Outside the triangle-free case about 25 distinct distance profiles occur, so the pendant-bipartite structure used in `trace_of_four` does not generalise. Examples range from K_{s,s}-like graphs to clique chains K1-K1-K_{s-1}-K_s-K1 to two K_{s+1} joined through one vertex.
- **Where the low vertex sits.** In almost all cases the unique vertex of degree below σ is an endpoint of every diametral path (21137 of 21997 geodesics from each end). In the remaining cases no low vertex is on the path (848), or it sits at position 1 or 3 (6 each).
- **A lemma, proved on paper only.** Let P = v1..vk be a longest path and w off P with q ≥ 1 neighbours on P. The successors and predecessors of those neighbours are at distance exactly 2 from w and number at least q+1. So if deg w ≥ σ, w must have a neighbour off P.
- **That lemma cannot finish alone.** Over all connected non-traceable graphs with n ≤ 9, the statement "some vertex missed by a longest path has more than σ vertices at positive even distance" holds in 12647 of 12653 cases at n=9 but fails in 6 (2 at n=8). One failure is a triangle with a pendant triangle on each vertex (`HCOceQd`), where the violation is only at the cut vertices. A longest-path proof would need combined counts at w, its attachment vertex and the path ends.
- **Counterexample attempts by hand failed.** I tried a cut vertex with three components, and a clique separator S with |S|+2 clique components, parametrised by port and non-port counts. In each, the even-distance bounds contradict each other, always by exactly 1. The earlier agents' near-miss lists show many non-traceable graphs missing the hypothesis by exactly 1 for σ = 2, 3, 4, so any proof has to be delicate.

Files are in <repo>/pipeline/attempts/swarm200/w189_R1-H2-R1-H1_direct:
- prof_w189.py
- show_w189.py
- lp_w189.cpp
- lp2_w189.cpp

### Job `w189_R1-H2-R1-H1_split`

PARTIAL pendant case (minDegree = 1) reduced in Lean to a rigid layered structure; the Hamiltonian path itself is not proved, and nothing was submitted.

**Status of the step.** H1 (diameter 4, with a triangle) is neither vacuous nor refuted.
- Exhaustive check of all connected graphs with n = 5..9 (new) found 0, 1, 1, 19, 20 graphs satisfying the hypotheses; the earlier agent's runs found 855 at n = 10 and 673 at n = 11.
- Every one of them has a Hamiltonian path, so no counterexample exists for n ≤ 11.

**Proved in Lean** (compiles with 0 errors, 0 sorry via `oma_lean_check.sh`):
`<repo>/pipeline/attempts/swarm200/w189_R1-H2-R1-H1_split/w189s_pendant.lean`

```lean
theorem OMA.W189Split.pendant_structure [Nontrivial V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hdiam : G.diam = 4) (hb : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (r : V) (hr : G.degree r = 1) :
    Fintype.card V = 2 * (secondSmallestDegree G + 1) ∧
    ∃ a t : V, G.Adj r a ∧ G.dist r t = 4 ∧ (∀ x, G.dist r x = 4 → x = t) ∧
      (∀ x, G.Adj t x ↔ G.dist r x = 3) ∧
      G.degree a = secondSmallestDegree G ∧ G.degree t = secondSmallestDegree G ∧
      (∀ x, x ≠ r → secondSmallestDegree G ≤ G.degree x)
```

It uses neither the triangle nor the Hall hypothesis. With s = σ, a pendant vertex r forces the layers r – a – L2 – L3 – t, where |L2| = s−1, |L3| = s, a is complete to L2, t is complete to L3, and n = 2s+2. This matches the data: minDegree = 1 graphs occur only at n = 6, 8, 10 with n = 2σ+2, and none at n = 7, 9, 11.

**Case split and residual.**
- **Case A, minDegree = 1** (756 of 855 graphs at n = 10): by the lemma, it suffices to show H = G[L2 ∪ L3] has a Hamiltonian cycle, or a Hamiltonian path from an L2 vertex to an L3 vertex; then r, a, that path, t is Hamiltonian. H has 2s−1 vertices and minimum degree ≥ s−1, which is half a unit below Dirac's threshold. Closing it needs a Dirac/Pósa-type theorem with its extremal cases (to be excluded by the Hall condition and the even-distance bound); Mathlib has no Dirac or Ore theorem.
- **Case B, minDegree ≥ 2**: no structure proved. Observed classes are (δ,σ) = (2,2) at n = 7; (2,3) at n = 8, 9, 10; (3,3) at n = 9, 10; (2,4) at n = 10, 11; (3,4) at n = 10. In the (2,2) and (3,3) graphs some distance-4 pair has both ends of degree ≥ σ; in the others every distance-4 pair contains the unique low-degree vertex. Fully open.

Exhaustive outputs for n = 5..9 are `w189s_out{5..9}.txt` and `w189s_err{5..9}.txt` in the same directory.

### Job `w189_R1-H2-R1-H2_compute`

SKIP

The job rules say to stop and report SKIP on `not_found_or_solved`. So I wrote no tester, ran no Lean compiles and submitted nothing.

An earlier agent with this label had left files in the work dir `<repo>/pipeline/attempts/swarm200/w189_R1-H2-R1-H2_compute/`. They include C++ and Python testers (`blowsa.cpp`, `blowsa2.cpp`, `pairs.cpp`, `cmp_tree2.py`) and outputs (`masks_*.txt`, `tree_all.out`, `tree2.out`). I didn't open any of them, so I can't say what they contain. Notes from an older swarm for this step are in `<repo>/pipeline/attempts/wowii_swarm/step_189_R1.H2.R1.H2/`.

### Job `w189_R1-H2-R1-H2_direct`

SKIP

- **What the step is:** the Prop `H2` in <repo>/oma/reductions/WrittenOnTheWallII.GraphConjecture189.conjecture189.R1.H2.R1.lean. It is the diameter-5 case with a triangle; the file already proves the triangle-free case.
- **Why it is closed:** probably solved by another team or withdrawn. None of the sibling dirs under <repo>/pipeline/attempts/swarm200/w189_R1-H2-R1-H2_* has a SUBMIT line. No matching proof is in <repo>/oma/proofs either.
- **Files left by an earlier run:** <repo>/pipeline/attempts/swarm200/w189_R1-H2-R1-H2_direct/ already holds an earlier agent's work (testers t1–t3, prover*.py, gen.py/asm.py, full1.lean at 294 KB, tA/tB/tC.lean). I left it unchanged and did not check whether any of it compiles.

### Job `w189_R1-H2-R1-H2_split`

PARTIAL minimum-degree-1 case of R1.H2.R1.H2 proved in Lean (the hypotheses are contradictory there); minimum degree >= 2 remains open; nothing submitted.

**What was proved** (compiles with `oma_lean_check.sh`: exit 0, 0 errors, 0 sorry):
File: `<repo>/pipeline/attempts/swarm200/w189_R1-H2-R1-H2_split/w189_pendant_case.lean`
- `OMA.W189Split.pendant_low_false`: G connected, `∀ x, distEven G x ≤ 1 + σ`, `dist m w = 5`, `degree m = 1`, `degree m < σ` → False.
- `OMA.W189Split.minDegree_one_false`: connected, `diam = 5`, the distance-5 degree condition, the distEven bound and `minDegree = 1` → False. The triangle, order-bound and Hall hypotheses are not used.
- `OMA.W189Split.H2_of_minDegree_one`: the exact H2 statement with the extra hypothesis `G.minDegree = 1`.

**Proof idea.** Let m be the low end of a distance-5 pair (m, w), with only neighbour u.
- For every y ≠ m, dist(m,y) = dist(u,y) + 1, so every vertex is at even distance from m or from u. Hence n ≤ distEven(m) + distEven(u) ≤ 2σ + 2.
- N[u] and N[w] are disjoint (dist(u,w) = 4), each has at least σ + 1 vertices, and both miss the fourth geodesic vertex. Hence n ≥ 2σ + 3.

**Vacuity check.** This is a genuine mathematical contradiction, not a formalization bug. The hypotheses of H2 may be contradictory in general, but I could not prove or refute that:
- The earlier exhaustive run (`attempts/wowii_swarm/step_189_R1.H2.R1.H2/log11_*.txt`) found no graph with n = 11 satisfying diam 5, the distance-5 condition and the distEven bound.
- My simulated-annealing search (`sa2.cpp`, n = 14 to 36, about 4 minutes) found none either. The best near-misses at n = 14, 18 and 22 are path blow-ups with a single unit of excess, at the low vertex.

**Residual (open).** H2 with minimum degree ≥ 2, i.e. the unique vertex m of degree below σ has degree ≥ 2. Writing L_i for the distance layers from m and a_i for their sizes, the hand-derived (not formalized) necessary conditions are:
- m is the unique vertex of degree < σ, has eccentricity 5, and every distance-5 pair contains m.
- a2 + a4 ≤ σ.
- Every L1–L5 pair is at distance exactly 4, so a1 ≤ σ and a5 ≤ σ.
- a5 ≥ a2 + 1.

**Dead ends, for whoever picks this up:**
- The candidate key lemma "distEven(m) + distEven(v3) ≥ 2σ + 3 along a geodesic from m" holds in the earlier n ≤ 11 data but is false in general. My hand-built 16-vertex graph with layer sizes 1, 3, 1, 5, 2, 4 and σ = 4 gives a sum of 10 < 11 (hand-checked, not machine-checked); it violates the distEven bound at other vertices, so it is not a witness for H2's hypotheses.
- The earlier agent's LP over single-geodesic distance profiles also killed nothing (`lp4.out`, `lp6.out`).

### Job `w189_R2-H2_closure`

OPEN

**Why the closure/extremal strategy does not close it**
- H2 is the core of the open conjecture: no cut vertex, n ≥ 2σ+3, distEven ≤ 1+σ everywhere.
- Bondy–Chvátal closure has nothing to act on. C_7 satisfies H2's hypotheses (σ=2, n=7), as do the blow-ups C_7[K_t] and the cycle powers C_{6k+1}^k. Their degrees are about 3n/7, so no nonadjacent pair reaches degree sum n−1.
- The hypotheses are not monotone under adding edges, so the `maximal_nontraceable` template from the sibling step R1.H1.R1.H1.R1.H1 does not transfer. That step had n = 2σ+3 exactly and a vertex of degree σ+2, which is what made closure work there.
- Closure only helps when some vertex has eccentricity ≤ 2: such a vertex has degree ≥ n−1−σ and becomes universal in any maximal non-traceable supergraph. C_7-like graphs have no such vertex.

**What I established by hand (not formalized)**

Take a longest path P = v_1..v_m with m < n, R = V∖P, and x₀ the minimum-degree vertex.
1. Any off-path vertex with all its neighbours on P is x₀ (this is `lemma5c`). So every component of G[R] is either {x₀} or has at least 2 vertices.
2. No component of G[R] is a K_2. For such a component {y,z}, the successors and predecessors of y's attachments, plus z's attachments, give |D_2(y)| ≥ d(y)+1 unless there is a cut vertex or a pendant vertex.
3. Every y ∈ R∖{x₀} with a neighbour on P satisfies d_R(y) ≥ 1 + #{z ∈ R∖{y} at even distance from y}. So each larger component satisfies the Asratian–Khachatrian local condition internally.
4. The argument must use σ uniformly, i.e. |D_2(u)| ≤ σ ≤ d(w) for all u and all w ≠ x₀. The purely local version (each edge yz with z ≠ x₀ has |D_2(y)∖N(z)| ≤ 1 + #common neighbours) fails: 90 two-connected non-traceable graphs at n=9 satisfy it.

**Exhaustive checks (geng, all connected graphs)**
- The stronger statement "connected and |D_2(u)| ≤ σ for all u implies traceable" has no counterexample for n ≤ 10 (about 418k graphs satisfy the hypothesis at n=10). It drops both the 2-connectivity and the n ≥ 2σ+3 hypotheses and uses only distance-2 vertices.
- "No cut vertex, and at most one vertex with |D_2(u)| > d(u), implies traceable" also has no counterexample for n ≤ 10 (about 646k graphs).
- For n ≤ 9, every 2-connected non-traceable graph and every longest path has an off-path vertex u with |D_2(u)| > σ. This cannot be the proof route: it fails at n = 4r+2 with r ≥ 5. Take four cliques K_r and two hubs, each hub adjacent to one distinct vertex of each clique. Then σ = 4, every off-path vertex has |D_2| ≤ 3, and only the hubs violate the bound. A proof therefore has to use the bound at attachment vertices on the path as well.
- H2's hypotheses are satisfied by 2 graphs at n=7, none at n=8, 85 at n=9 and 24 at n=10 — all traceable. They have diameter 3 or 4 and irregular degree sequences, so no rigid structure theorem is visible.

**Files** (all in `<repo>/pipeline/attempts/swarm200/w189_R2-H2_closure/`)
- `w189c_t1.cpp` — tests the generalized statements above
- `w189c_t2.cpp`, `w189c_t3.cpp` — longest-path witness tests (connected / 2-connected)
- `w189c_t4.cpp` — the local edge condition test
- `w189c_show.cpp` — lists graphs satisfying H2's hypotheses with distance layers
- `hyp7.txt`, `hyp9.txt` — those listings
- `n10_*.err` — n=10 counts

### Job `w189_R2-H2_compute`

OPEN

**Exhaustive check of the exact H2 statement** (2-connected, all `distEven ≤ 1+σ`, `n ≥ 2σ+3`):

| n | graphs satisfying the hypotheses | σ | non-traceable |
|---|---|---|---|
| 5, 6, 8 | 0 | – | 0 |
| 7 | 2 (C7 and one with degrees 2233444) | 2 | 0 |
| 9 | 85 | 3 | 0 |
| 10 | 24 | 3 | 0 |
| 11 | 7139 | 4 | 0 |

- n = 5..10 are my runs over `geng -C`; n = 11 reuses the earlier tester output in `wowii_swarm/step_189_R2.H2`.
- All 7139 graphs at n = 11 turned out to be 2-connected.
- Every instance for n ≤ 10 also has a Hamiltonian cycle.

**Structure found**
- The class is infinite and `n` is not bounded by `2σ+3`: the blow-up C7[K_m] has σ = 3m−1, distEven = 2m+1, n = 7m.
- Diameter is always 3 or 4. Diameter ≤ 2 forces `n ≤ 2σ+1`, and bipartite forces `n ≤ 2σ+2`, so both are excluded.
- For every pair x, y the hypotheses give `|Odd(x)∩Odd(y)| − |Even(x)∩Even(y)| ≥ n−2σ−2 ≥ 1`. So every edge has a vertex at equal odd distance from both ends.
- The Bondy–Chvátal (n−1)-closure is complete for almost all instances: all at n = 9, 23 of 24 at n = 10, 7125 of 7139 at n = 11. The exceptions include C7 and the regular or near-regular σ = 4 graphs (e.g. `JCQbQpelCq?`, 4-regular on 11 vertices), so the closure alone does not prove H2.

**Partial lemma (pencil only, not formalized)**
Let P be a longest path and w a vertex off P with all its neighbours on P and `deg w ≥ σ`. Then the successors and predecessors on P of N(w) are at distance exactly 2 from w and number at least `deg w + 1`, so `distEven(w) ≥ deg w + 2 ≥ σ+2`, a contradiction. This uses neither 2-connectivity nor `n ≥ 2σ+3`.

**What blocks a proof**
When the off-path component H is larger than one vertex (for example a clique hanging on two path vertices), the local count no longer contradicts the hypothesis. A proof would need a global argument controlling distance-3 vertices, which I did not find.

**Counterexample search**
I ran simulated annealing over graphs with a scattering set (`c(G−S) ≥ |S|+2`, `|S|` = 1..5, component sizes 1..4, n ≤ 36), which are non-traceable by construction. Five seeds for about 3.5 minutes each found no graph meeting the distEven bound; the best violation reached was 2–3. Earlier heuristic searches in `wowii_swarm/c189_heur` were also negative.

Files are in `<repo>/pipeline/attempts/swarm200/w189_R2-H2_compute/`:
- `c5.out` … `c10.out` and `c5.err` … `c10.err` (instance lists and counts)
- `an.py`, `an2.py` (invariant and closure analysis)
- `sa.cpp`, `sa_1.out` … `sa_5.out`, `sa_1.err` … `sa_5.err` (scattering search)

### Job `w189_R2-H2_direct`

OPEN

No proof found and nothing submitted: `R2.H2` is the unreduced hard core of the open conjecture, and I found neither a proof nor a counterexample.

**Why the step resists the existing machinery:** `theorem_C` in the reduction file closes `n ≤ 2σ+2` by Ore-type counting on a longest path (`deg(a)+deg(b)+1 ≤ m`). With `n ≥ 2σ+3` that count gives no contradiction, so any proof has to use the `distEven` bound at several vertices with exact distance information.

**What I established (pen-and-paper, not formalized):**
- Every graph satisfying the hypotheses has diameter at least 3.
- For every edge `vw`, `E(v)+E(w) ≤ 2σ+2 ≤ n-1`, so some vertex is at the same odd distance from both ends.
- Any two vertices share a vertex at odd distance from both, since each vertex has at least `n-σ-1 ≥ (n+1)/2` vertices at odd distance.
- On a longest path, any off-path vertex with all neighbours on the path must be the minimum-degree vertex `x₀` (from `lemma5c`).
- If only `x₀` is off the path, the step amounts to showing `G - x₀` has a Hamiltonian path ending at a neighbour of `x₀`, which is essentially a Hamiltonian-cycle statement.

**Numerical findings:**
- **Small cases:** exhaustively for n ≤ 10, and for n = 11 using the earlier swarm's lists, the 2-connected graphs satisfying the hypotheses exist only at n = 7, 9, 11 with n = 2σ+3 exactly. There are 2, 85 and 7139 of them, and all have a Hamiltonian cycle, not just a path.
- **Larger cases are not rigid:** blow-ups of C7 by cliques of size s satisfy the hypotheses with n = 7s and σ = 3s-1 (n = 14, σ = 5 gives n = 2σ+4). Clique-paths with layer sizes (a,b,c,d), a+b = c+d+1, also qualify.
- **Classical conditions fail:** Chvátal–Erdős fails (α up to 5 with κ = 2 at n = 11), Fan's distance-2 condition fails on thousands of instances, and Ore fails.
- **Slack of one:** for every 2-connected non-traceable graph with n ≤ 10 and n ≥ 2σ+3, max distEven ≥ σ+3. The extremal graphs are K_{a,a+3}-like. So the strengthened statement with `distEven ≤ 2+σ` holds up to n = 10; in the range n ≤ 2σ+2 the bound σ+2 is tight (K_{2,4}).

**What blocked:** I could not find a vertex forced to have at least σ+1 vertices at even distance in a non-traceable graph. Path ends can have clique neighbourhoods, so the second-neighbourhood count from rotations gives only about deg-1, and off-path components with internal edges escape `lemma5c`. No Lean file was produced.

Files are in <repo>/pipeline/attempts/swarm200/w189_R2-H2_direct:
- a.cpp
- nt.cpp
- an.py
- fan.py
- hyp2c.g6
- nt10_0.txt … nt10_5.txt

### Job `w189_R2-H2_split`

PARTIAL structural lemmas for H2 proved in Lean (compiles, 0 errors, 0 sorry); the Hamiltonian-path conclusion itself remains open; nothing submitted.

**Status of the step**
- Not vacuous: the hypotheses are satisfiable. Among 2-connected graphs with n ≥ 2σ+3 there are 2 at n=7 (C7 and one with degrees 2233444), 0 at n=8, 85 at n=9 and 24 at n=10.
- Not false as far as checked: every one of those graphs is traceable; in fact every one has a Hamiltonian cycle. The same holds for the 2-connected graphs among the 7139 n=11 hypothesis graphs in the sibling's `all11.g6`.
- No formalization bug found: connectivity makes `dist` genuine, and "all vertex-deleted subgraphs connected" is ordinary 2-connectivity once n ≥ 3.

**Proved in Lean**
Checked with `oma_lean_check.sh` (not a submission file).
- **`edge_equidistant`**: for every edge xy, n ≤ 2σ + 2 + #{z | dist x z = dist y z}. Under H2 every edge therefore has an equidistant vertex, so G is not bipartite.
- **`two_le_degree`**: the H2 2-connectivity hypothesis with n ≥ 3 gives degree ≥ 2 at every vertex.
- **`exists_degree_eq_second`**: some vertex has degree exactly σ.
- **`far_count`**: n ≤ 1 + deg v + σ + #{w | dist v w ≥ 3 and odd}; this builds on the reduction's `lemma3b`.
- **`H2_structure`**: under exactly the H2 hypotheses:
  - minimum degree ≥ 2, σ ≥ 2 and n ≥ 7;
  - every edge has an equidistant vertex;
  - some vertex of degree σ has at least 2 vertices at odd distance ≥ 3;
  - every vertex of degree ≤ σ+1 has a vertex at odd distance ≥ 3, so the diameter is ≥ 3.

**Residual (open)**
The actual conclusion is untouched: a 2-connected graph with n ≥ 2σ+3 and distEven ≤ 1+σ everywhere has a Hamiltonian path. Observations from the data that could become case splits, none proved:
- **n ≤ 2σ+4** in every example (n=7, 9, 11 have n = 2σ+3; n=10 has n = 2σ+4). If provable, H2 splits into two "Ore-deficit 1 or 2" cases in the style of `theorem_C`.
- **Diameter is 3 or 4** in every example.
- **Hamiltonian cycle** exists in every example, so the stronger statement may be the right induction target.
- **Chvátal–Erdős (α ≤ κ+1) does not suffice**: it fails for 14 of the n≤10 graphs and about 1270 of the n=11 graphs (for example α=4, κ=2).
- **σ=2 slice**: empirically only the two n=7 graphs. A hand argument starts from a degree-2 vertex v: 2-connectivity forces |L2| = 2, L4 = ∅ and |L3| = n−5. I did not finish the n ≤ 7 bound or formalize it.

Files are in `<repo>/pipeline/attempts/swarm200/w189_R2-H2_split/`:
- `w189_R2H2_split_partial.lean`
- `st.cpp`
- `an2.cpp`
- `hyp_le10.txt`
