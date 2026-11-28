Reduction of step R1.H1.R2.H1 of WOWII Conjecture 40 (the bipartite graphs of R1.H1 with no maximum induced forest in the block class, while some maximum induced forest has at most three outside neighbours at every vertex). This file proves the step for every graph that is in the block class up to one exceptional vertex per colour class, and splits the rest into H1 and H2. It imports OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R2 (R1.H1.R2 is now merged).

- **Proved in main (compiled Lean, no sorry, standard axioms).** Let G be a connected bipartite graph on at least two vertices, U a maximum induced forest, and x1, x2 two vertices that are equal or of different colours. Suppose x1, x2 have at most three neighbours outside U when they lie in U, and every other vertex of U satisfies the block condition of R1.H1.R2. Then p + n + 1 ≤ 2f.
- **New set-system theorem GL3 (theorem_GL3).** Assume HP, every element lies in at most two sets except one element x in at most three. Then P1 holds: for every v there are 2-subsets of the sets that form a linear forest in which v has degree ≤ 1.
  - Call y bad at a set a if some L-tight collection of sets contains a and no other set containing y. Under HP an element is bad at no two of its sets (bad_unique, from tight_inter).
  - If v = x or v lies in ≤ 1 set, RF1 for x finishes. Otherwise v lies in exactly two sets. Take the set a ∋ v at which v is not bad, the other set b ∋ v, and two sets ti, ti' ∋ x at which x is not bad. Delete x from ti (or from ti') and v from a.
  - If both double deletions violate LC, each violating collection loses x and v and has |A(X)| = |X| + 2 (fail_shape). Both contain a and avoid b, and x ∈ A(X) ∩ A(Y) but x ∉ A(X ∩ Y). By submodularity, X ∩ Y or X ∪ Y is L-tight, so v is bad at a, a contradiction (core_pair). Lovász pairs of the doubly deleted family then give the linear forest (p1_of_sub).
- **theorem_BLX.** The Theorem BL induction, with the block condition required only at elements other than x and x in at most three sets. It uses cut elements (theorem_CE, lemma_SEP) and has GL3 as its base case. The graph part (p1_side, k2_bipartite_core) is copied from R1.H1.R2 and uses one exceptional vertex per colour side.
- **H1:** the remaining graphs (for every maximum induced forest U and every admissible pair x1, x2, some other vertex of U is bad) that have a maximum induced forest with all outside degrees ≤ 3 and at most two bad vertices of each colour.
- **H2:** the remaining graphs that have such a forest, where every such forest has three bad vertices of one colour.
- **Evidence (not part of the proof).** I enumerated every maximum induced forest with bo1_cover*.cpp in attempts/swarm200/w40_blockout_1. "Not block class" counts the graphs that R1.H1.R2 left open (its H1 and H2).

  | list | not block class | proved here | in H1 | in H2 | in R1.H1.R2's H2 |
  |---|---|---|---|---|---|
  | h1dom_n16_grown, all 4,224 | 2 | 2 | 0 | 0 | 0 |
  | h1dom_n18_grown, all 7,508 | 288 | 278 | 6 | 2 | 2 |
  | cx2_h1dom_n20_grown, all 4,916 | 230 | 118 | 55 | 17 | 40 |
  | annealed n = 15..22, all 27 | 1 | 1 | 0 | 0 | 0 |

  Examples: Q???EB?K@OWom?x_?@PO@?ACG?g (H1), Q???EB?K@O[ox_}??@HO@?ACG?g (H2). Both H1 and H2 have known members, so neither is claimed empty. Proving H1 for this class needs GL with two elements in three sets in one family. TESTED: P1 holds there (w40_blockout_0). Single deletions that keep HP, and the invariant LC + LT, both fail in general.
- **Gate:** oma_check_reduction.sh passes against upstream (R1.H1.R2 merged): lint is ok, the file compiles, and main uses only propext, Classical.choice and Quot.sound. H1 is 1,466 characters and H2 is 1,618, both under the 2,000 limit. The file has 1630 lines, 87877 bytes, sha256 18c87c25….
- **Name:** this is R1 of step R1.H1.R2.H1. Check open PRs again before submitting.
