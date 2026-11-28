Reduction of step R1.H1.R1.H2.R1.H2 (C4-free connected graphs, radius 4, path number 7: average local independence l <= 3).

**Proved in main (compiled Lean, standard axioms).** A discharging argument: call a vertex dead if its neighbourhood is a clique. A dead vertex has indepNeighborsCard <= 1 and, by C4-freeness, at most 2 neighbours; a non-dead neighbour x of v always has a neighbour outside N[v] (else a C4). Double counting dead-neighbour incidences gives sum of indepNeighborsCard <= 3n as soon as no vertex has 4 pairwise nonadjacent neighbours that each have a neighbour at distance two. main then extracts four such legs v - xi - wi and case-splits on the adjacency among w1..w4. The density hypothesis and the existence of a vertex with value > 3 in the target are not needed.

**H1.** In such a graph there is no vertex v with four distinct pairwise nonadjacent neighbours x1..x4 and vertices wi adjacent to xi, wi not in N[v], with w1 and w2 nonadjacent (an induced P5 w1 x1 v x2 w2 through v plus two more legs).

**H2.** Same configuration, but with w1..w4 pairwise adjacent (a K4 on the far ends).

**Evidence.** Both are special cases of the local key lemma (at most 3 independent neighbours with a far neighbour). Exhaustive check over all connected C4-free graphs with radius 4 and no induced P8 on n <= 16 vertices, plus 5 of 6 residue classes at n = 17 (805 graphs in total, geng + filter): the maximum number of such legs at any vertex is 2, so no instance of either configuration (which needs 4) exists in that range. Caveat: the class is sparse at these sizes; no evidence beyond n = 17, and earlier tableau-style proof attempts of the key lemma did not close (search got stuck at 31 to 39 named vertices, without producing a counterexample).
