Reduction R1 of the burning number conjecture (Bonato, Janssen, Roshanbin 2016: every connected graph on n vertices has b(G) ≤ ⌈√n⌉). The conjecture is reduced to trees on k² vertices with k ≥ 3, split into spiders and non-spiders. The path case and the small cases are proved inside the file.

- **Proved in the file (no sorry):**
  - Spanning-tree reduction (BJR16): b(G) ≤ b(T) for any spanning tree T ≤ G. This uses a general transfer lemma: a map that sends adjacent vertices to adjacent or equal ones and has a right inverse carries burning sequences across, because walks do not get longer.
  - Padding: attaching a pendant leaf to a tree (`T.map some ⊔ edge none (some w)` on `Option V`) gives a tree whose burning number is at least as large. Acyclicity is shown by pulling bridges back. By induction, any tree on n vertices pads to a tree on exactly ⌈√n⌉² vertices (since n ≤ ⌈√n⌉²).
  - Paths and cycles (BJR16): a connected graph of maximum degree ≤ 2 has a Hamiltonian path, proved by repeatedly extending a maximal path. Also b(P_n) ≤ ⌈√n⌉, using explicit centres at positions r² + r. So b(G) ≤ ⌈√n⌉ for all such graphs.
  - Small orders: a square-order graph with k ≤ 2 and a vertex of degree ≥ 3 has 4 vertices, all within distance 1 of that vertex, so b ≤ 2.
  - Ceiling-square-root arithmetic: ⌈√n⌉ ≤ t ↔ n ≤ t², and ⌈√(k²)⌉ = k.
- **H1 (known result):** spiders are trees with exactly one vertex of degree ≥ 3. On k² vertices with k ≥ 3, they burn in ≤ k rounds. The conjecture is known for spiders: Bonato and Lidbetter, "Bounds on the burning numbers of spiders and path-forests", Theoret. Comput. Sci. 794 (2019); independently Das, Dev, Sadhukhan, Sahoo and Sen, "Burning spiders", CALDAM 2018. H1 is a literal special case of the target.
- **H2 (open core):** trees on k² vertices with k ≥ 3 and at least two distinct vertices of degree ≥ 3 burn in ≤ k rounds. This is the open part. It is known asymptotically (Norin and Turcotte, JCTB 2024: b(G) ≤ (1+o(1))√n) and for several special tree classes, but not in general.
- **Degree** is `(T.neighborSet v).ncard`. The definitions are the formal-conjectures `IsBurningSequence` and `burningNumber`, used literally.
- **Gate:** oma_check_reduction.sh BurningNumberConjecture.burning_number_conjecture.R1 gives VERDICT: PASS (lint ok, compiles, axioms propext/Classical.choice/Quot.sound). R1 is the first reduction for this id.
