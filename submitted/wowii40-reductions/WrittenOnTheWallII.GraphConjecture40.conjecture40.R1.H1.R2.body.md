Reduction of step R1.H1 of WOWII Conjecture 40. R1.H1 covers 2-connected bipartite graphs above the scattering bound, and asks for p + n + 1 ≤ 2f. This file proves the step for every graph that has a maximum induced forest in the "block class", and splits the remaining graphs into H1 and H2.

- **Proved in main (compiled Lean, no sorry, standard axioms).** Let G be a connected bipartite graph on at least two vertices. Let U be a maximum induced forest of G and H the graph of the edges between U and V − U. Suppose that for every x ∈ U, each component of H − x contains at most two outside neighbours of x. Then p + n + 1 ≤ 2f, which is Conjecture 40 for G. Two special cases:
  - every vertex of U has at most two neighbours outside U;
  - one colour class has maximum degree ≤ 2 (subdivision graphs). Inside R1.H1 this case is empty: a 2-connected graph of this kind is S(M), and its scattering bound is already attained at S = X.

  In the file the block condition is written without components: for any three distinct outside neighbours of x, some split of the outside vertices puts them on different sides. The split must be such that vertices on different sides share no neighbour in U other than x.

  Argument (Theorem BL and Corollary BLG of the note s200_K_1):
  - For each colour, the outside vertices of that colour and their neighbourhoods in U satisfy the Hall-type condition HP. This is the exchange argument `p1_hp`.
  - Theorem BL (`theorem_BL`, `BL_R3form`): if a family satisfies HP and is in the block class, then for every prescribed point v there are 2-subsets of the sets forming a linear forest in which v has degree ≤ 1. The proof is by induction on the number of sets. A point lying in three sets splits the family, and at most one side loses HP after deleting it (`lemma_SEP`). The two solutions are then glued (`theorem_CE`).
  - When every point lies in at most two sets, the base case is Theorem GL. HP implies the Lovász condition. The prescribed v is deleted from all sets but one while keeping that condition (`theorem_RF1`, via `lemma_LT`). The cited Lovász rainbow-forest theorem is proved here by deleting points from sets of size ≥ 3 (`shrink_step`, `lovasz_pairs`), so nothing is cited.
  - The two one-sided forests and one edge of U form a linear forest with 2(n − f) + 1 edges. That gives a path cover with 2f − n − 1 paths. The graph lemmas are copied from R1 and from a local, unmerged R3 of the problem.
- **H1:** the graphs of R1.H1 in which no maximum induced forest is in the block class, and some maximum induced forest U has every vertex with ≤ 3 neighbours outside U. Here "not in the block class" means: some x ∈ U has three outside neighbours that no split at x separates.
- **H2:** the graphs of R1.H1 in which no maximum induced forest is in the block class, and every maximum induced forest U contains a vertex with ≥ 4 distinct neighbours outside U.
- **Evidence (not part of the proof).** I enumerated every maximum induced forest of the known R1.H1-domain graphs:

  | list | graphs | proved here | left in H1 | left in H2 |
  |---|---|---|---|---|
  | n = 14, all | 40 | 40 | 0 | 0 |
  | n = 16 (grown), every 40th | 106 | 105 | 1 | 0 |
  | n = 18 (grown), every 300th | 26 | 25 | 1 | 0 |
  | n = 15..22 (annealed), all | 27 | 26 | 1 | 0 |

  So H1 has known members (for example 1 of 27 in the annealed list). H2 has none in these samples. No proof or disproof of H1 or H2 is claimed. P1 for |T| ≤ 5 (computer-assisted) and Conjecture 40 for bipartite n ≤ 13 are known separately.
- **Gate:** oma_check_reduction.sh WrittenOnTheWallII.GraphConjecture40.conjecture40.R1.H1.R2 gives PASS (lint ok, compiles, axioms propext/Classical.choice/Quot.sound). The file has 1954 lines, 103,713 bytes, sha256 78e3b43e…fea9.
- **Name:** R1.H1.R1 is taken by open PR #6994, so this is R1.H1.R2. Check open PRs again before submitting.
