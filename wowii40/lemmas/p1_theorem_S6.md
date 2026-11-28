# p1_theorem_S6 — P1 for |T| ≤ 6 by a complete orderly enumeration of "last-element-critical" families (and a 4th verification of |T| ≤ 5)

Author: R3 agent "p1-counterexample-data", 2026-11-27. Notation and Lemmas A, B, H, 5.5 from `konig_pure_form.md` (R2, refereed).
Code: `code/r3data/tree.cpp` (+ `tree2.cpp` = same program with a faster HP test for large ground sets), independent re-implementation `code/r3data/ref6.cpp`.
Outputs: `code/r3data/out/k6/job_*.txt` (240 jobs), `code/r3data/out/ref6/job_*.txt` (1,500 jobs).

## 1. Statement
**Theorem S6 (computer-assisted).** P1 holds for every family with |T| ≤ 6: if c(S) ≤ |S| for all S ⊆ B, then for every v ∈ B there are 2-subsets
e_t ⊆ A_t forming a linear forest on B in which v has degree ≤ 1.
STATUS: PROVED (computer-assisted; complete enumeration finished 2026-11-28 01:20 UTC by two independent programs with identical isomorphism-invariant counts, 0 failures).
Proof dependencies: Lemmas A, B, H, 5.5 of `konig_pure_form.md` (refereed), Theorem S (|T| ≤ 5, R2, refereed), Lemma SB2 of `p1_size_bound_SB.md` (|B| ≤ 2|T| − 1 for a minimal counterexample; PROVED, used for the depth bound M = 11).

**Corollary S6.** WOWII Conjecture 40 (p + b + 1 ≤ 2f) holds for every connected bipartite graph that has a minimum feedback vertex set with at most 6
vertices in each colour class; in particular whenever f(G) ≥ n − 6. (Proof: the chain P1 ⟹ OS-K1 ⟹ Claim K ⟹ l ≥ 2 tau + 1 of `konig_pure_form.md` §3 is
applied to one graph and one T at a time and only uses P1 for the two families (N_F(t))_{t ∈ T∩X}, (N_F(t))_{t ∈ T∩Y}.)

## 2. Reduction to a finite tree (PROVED)
Call a family a *candidate* (for k = |T|) if (i) HP holds, (ii) |A_t| ≤ k + 1 for all t, (iii) no t has two private elements, (iv) every b ∈ B lies in a
tight set (c(S) = |S|, S ∋ b) — equivalently: deleting any one element of B destroys HP.

**Lemma C1.** If P1 holds for all families with fewer than k sets and for all candidates with k sets, then it holds for all families with k sets.
Proof. Take a counterexample with k sets and |B| minimum. Elements in no set can be deleted, so every element lies in a set. (ii), (iii) hold by Lemmas B, A
(which use P1 for k − 1 sets). (iv): if b lies in no tight set, deleting b keeps HP (c_new(S) = c(S + b) ≤ |S|), the smaller family has a path system for
every v ≠ b, and for v = b any path system of the smaller family (v unused) works; contradiction with minimality. ∎

A family is determined up to isomorphism by the multiset of *types* τ(b) = {t : b ∈ A_t} ≠ ∅, encoded as integers 1 … 2^k − 1 (bit t ↔ set t).
Write a family as the NONINCREASING sequence x_1 ≥ x_2 ≥ … ≥ x_m of its types. S_k acts on types; call the sequence *canonical* if its count vector
(n_{2^k−1}, …, n_1) is lexicographically largest in its orbit.

**Lemma C2 (prefix closure).** Every prefix of a canonical sequence is canonical.
Proof. Suppose a prefix a = (x_1..x_j) is not canonical: g(a), re-sorted, is lexicographically larger than a (as nonincreasing sequences; this is the
same order as on count vectors). Let i be the first position where sorted g(a) and a differ; sorted g(a) is larger there. Inserting the images of
x_{j+1}, …, x_m into sorted g(a) can only increase entries position-wise among the first j positions (an inserted element pushes smaller ones to the
right), while the first j entries of the full sequence are still x_1..x_j. Hence sorted g(x_1..x_m) is larger than (x_1..x_m) at the first position where
they differ, which is ≤ i: the full sequence is not canonical. ∎

**Lemma C3 (final sets).** In a nonincreasing sequence, once an element of type < 2^j has been placed, the sets j, …, k − 1 receive no further elements.
So for a prefix followed by an element of type x < 2^j: if the full family satisfies HP, the subfamily {A_t : t ≥ j} formed by the prefix alone satisfies HP
(HP is inherited by subfamilies, and later elements are not in these sets, so they cannot matter: a violating S may be taken inside the prefix).

**Lemma C4 (stop at the first HP).** If a proper prefix of the sequence of a family already satisfies HP (all k sets), the family is not a candidate.
Proof. HP is monotone under adding elements to sets / to B. So the family minus its last element (which contains the prefix) satisfies HP: the last
element lies in no tight set, contradicting (iv). ∎

**The enumeration.** Depth-first search over nonincreasing sequences; a node is extended by a type x ≤ last type if (ii), (iii) stay true, the
subfamily of the sets that become final passes HP (C3), and the extended sequence is canonical (C2). A node that satisfies HP is a LEAF: it is tested
(a path system, and for each type class one path system with a vertex of that class of degree ≤ 1; elements of equal type are interchangeable) and not
extended (C4). By C1–C4 every candidate, in canonical form, is a leaf. The search is run with depth bound M = 24 and reports the number `cut` of non-leaf
nodes at depth M; (ii) and (iii) give |B| ≤ k + (k(k+1) − k)/2 = 24 for k = 6 [each non-private element lies in ≥ 2 sets], and in every run `cut = 0`,
so the tree is exhausted. (Lemma SB of `p1_size_bound_SB.md` gives |B| ≤ 2k for candidates independently.)

**Depth bound actually used for k = 6 (final run): M = 11 = 2k − 1.** By Corollary SB2 (PROVED) a counterexample minimal in (|T|, |B|) has |B| ≤ 2k − 1, and it is a
candidate, hence (C2–C4) a leaf at depth |B| ≤ 11; nodes at depth 11 without HP have only descendants with |B| ≥ 12 and are cut (counted in `cut`, which is now
nonzero and harmless). History: the first k = 6 run with M = 24 finished 239 of 240 jobs with cut = 0 and 0 failures (they found NO candidate with |B| ≥ 12, as SB
predicts) but job 167 was still running after 2.4 h; the M = 11 run (`tree2 6 11 240 j 1`, outputs `code/r3data/out/k6m11/`) covers all 240 jobs in ~8 min. The
counts for |B| ≤ 11 of the 239 finished M = 24 jobs plus job 167 of the M = 11 run coincide with the M = 11 totals (e.g. |B| = 8: 3,895,347 + 29,246 = 3,924,593).

HP test: by the definition (all S ⊆ B) when |B| ≤ 11, by the packing form of Lemma H (all P ⊆ T, exact nu by a subset DP) when |B| > 11
(`tree2.cpp`; the two tests were compared on the complete k = 4, 5 trees by forcing each of them: identical node and leaf counts).

## 3. Results
| k | nodes | leaves | path-system searches | candidates (elem-minimal) by |B| | edge-minimal by |B| | failures |
|---|---|---|---|---|---|---|
| 2 | 8 | 2 | 5 | 3: 2 | 3: 1 | 0 |
| 3 | 79 | 24 | 108 | 4: 10, 5: 8 | 4: 3, 5: 1 | 0 |
| 4 | 2,603 | 1,133 | 7,272 | 5: 89, 6: 317, 7: 61 | 5: 8, 6: 10, 7: 1 | 0 |
| 5 | 493,195 | 275,205 | 2,405,987 | 6: 2,232, 7: 21,534, 8: 10,297, 9: 807 | 6: 53, 7: 125, 8: 34, 9: 1 | 0 |
| 6 (M = 11) | 230,888,707 | 122,106,864 | 1,228,130,616 | 7: 176,808, 8: 3,924,593, 9: 3,111,508, 10: 511,520, 11: 20,218 (total 7,744,647) | 7: 730, 8: 2,950, 9: 1,353, 10: 101, 11: 1 (total 5,135) | 0 |

k = 5 is a fourth, structurally different verification of Theorem S of R2 (4.5 s instead of 5.2·10^8 families). At k = 6 the leaves with |B| = 7 number
176,808 = the number of 6×7 bipartite graphs with HP found by R2 with genbg (every HP family with |B| = k + 1 is a leaf): an external check of the generator.

Independent re-implementation `ref6.cpp`: other order of types (highest set index descending, then code ASCENDING — a different canonical form and a
different tree), HP by the packing form everywhere, path systems by plain enumeration of pairs with a final union-find acyclicity test, element-minimality by
deleting each element. The numbers of leaves differ (they depend on the order) but the numbers of candidates and of edge-minimal families per |B| are
isomorphism invariants: for k = 3, 4, 5 they agree exactly with the table (ref6: 75 / 2,162 / 271,641 nodes, 119 / 7,280 / 1,583,985 searches, 0 failures).
k = 6 with ref6 (M = 11, 1,500 jobs, `code/r3data/out/ref6m11/`): 362,784,116 nodes, 804,111,578 searches, P-fail = P1-fail = 0, candidates by |B| 176,808 / 3,924,593 / 3,111,508 / 511,520 / 20,218 and edge-minimal 730 / 2,950 / 1,353 / 101 / 1 — IDENTICAL to tree2.

## 4. What the enumeration says about minimal counterexamples (TESTED = exhaustive for the stated k, under (ii), (iii))
* Candidates have k + 1 ≤ |B| ≤ 2k − 1 for k ≤ 6 (PROVED in general: |B| ≤ 2k, Lemma SB).
* For k = 2..6 there is exactly ONE edge-minimal candidate with |B| = 2k − 1 (k = 6: the count is 1; its shape was not printed, presumably the same hypertree): one 2-set and k − 1 triples forming a "hypertree"
  (k = 3: {1,3}, {0,3,4}, {0,1,2}; k = 4: {3,5}, {1,5,6}, {0,3,4}, {0,1,2}; k = 5: {5,7}, {3,7,8}, {1,5,6}, {0,3,4}, {0,1,2}).
* For k = 2..5 there is exactly ONE edge-minimal candidate having a vertex v with a UNIQUE path system: the chain A_i = {0, 1, …, i} (i = 1..k), v ∈ {0, 1}
  (`out/emin_k*.eval`; all other edge-minimal candidates have ≥ 2 path systems for every v). Minimum number of unrestricted path systems: 2, 4, 4, 8.
* Random and annealed edge-minimal HP families for 6 ≤ k ≤ 12 never came below 2 path systems except near the chain (see BOARD, R3 p1-counterexample-data).

## 5. Addendum (2026-11-28): |T| = 7, |B| = 8 — Theorem H7 (computer-assisted, two independent implementations)
**Theorem H7.** P1 holds for every family with |T| = 7 and |B| = 8; equivalently (|B| = |T| + 1) every bipartite graph H on 7 + 8 vertices whose family
satisfies HP has a Hamiltonian path starting at any prescribed vertex of B.
Proof. Elements in no set cannot occur (deleting one leaves an HP family with |B| = |T|, impossible since c(B − x) = |T|). |A_t| ≤ 8 = k + 1 holds trivially.
A set with two private elements is handled by Lemma A with Theorem S6 (k − 1 = 6). The remaining families are enumerated by `tree.cpp` (split depth 5,
binary `tree7_s5 7 8 600 j 0`, HP by the definition over all S ⊆ B): with |B| = k + 1 no proper prefix can satisfy HP (it would need ≥ k + 1 elements), so
EVERY HP family with |B| = 8 and ≤ 1 private element per set is a leaf. 600 jobs (`code/r3data/out/k7m8/`): 486,418,302 nodes, 48,783,795 leaves,
412,319,796 path-system searches, P-fail = P1-fail = 0. ∎
STATUS: PROVED (computer-assisted). Independent re-run with `ref7_s.cpp` (= ref6.cpp with packing arrays enlarged to 2^7; different type order, canonical form,
HP test and path search; binary `ref7_s5 7 8 600 j 0`, `code/r3data/out/ref7m8/`): 444,658,743 nodes, 48,783,795 leaves, 412,319,796 searches, 0 failures —
the leaf count (an isomorphism invariant here) and the search count agree exactly with tree.cpp.
