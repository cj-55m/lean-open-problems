**opg-behzads-conjecture.R2: Behzad's conjecture reduces to the Total Colouring Conjecture for Δ ≥ 3; the lower bound and all cases Δ ≤ 2 are proved**

Proved inside:
- `lower_bound`: every total colouring of a nonempty graph uses at least Δ+1 colours, because a vertex of maximum degree and its Δ incident edges pairwise conflict. With `Nat.sInf_mem`, this gives χ''(G) ≥ Δ+1 for every graph, unconditionally.
- `small_delta`: for Δ ≤ 1 there is an explicit (Δ+2)-total colouring (vertices 0/1 by index order, every edge the colour Δ+1).
- `coloring_four_of_maxDegree_le_two` / `delta_two`: every graph with Δ ≤ 2 has a 4-total colouring. The proof is by induction on the vertex set. When a vertex v with two earlier neighbours u, w is added, u is recoloured (its only other neighbour is fixed). The colours for u, v, uv and vw then come from a finite check over Fin 4 (`colour2`, done by `fin_cases` and `decide`). The cases with fewer neighbours are greedy.
- `main`: splits on Δ (≤ 1, = 2, 3..5, ≥ 6). It takes a (Δ+2)-colouring, so χ'' ≤ Δ+2 by `Nat.sInf_le`, and combines this with the lower bound at the attained minimum.

Hypotheses (each is the Total Colouring Conjecture upper bound χ'' ≤ Δ+2, stated as the existence of a (Δ+2)-total colouring):
- H1: the case 3 ≤ Δ ≤ 5. This is known in the literature: Rosenfeld (1971) and Vijayaditya (1971) proved Δ = 3, and Kostochka (1977, 1996) proved Δ ≤ 5. It is not formalised here.
- H2: the case Δ ≥ 6. This is open in general and is the core of the conjecture.

Significance: modest. This makes formal that Behzad's conjecture is exactly the TCC upper bound. The lower bound and the cases Δ ≤ 2 (paths and cycles, including χ''(C_n) = 4 when 3 does not divide n) are machine-checked. The Δ = 2 case is a genuine combinatorial induction and not just bookkeeping.

Evidence: oma_check_reduction.sh opg-behzads-conjecture.R2 gives VERDICT: PASS (lint ok, compiles, axioms propext, Classical.choice, Quot.sound). Team sources: attempts/focus/opg-behzads-conjecture/ (the Δ = 2 library is lib_delta2.lean).
