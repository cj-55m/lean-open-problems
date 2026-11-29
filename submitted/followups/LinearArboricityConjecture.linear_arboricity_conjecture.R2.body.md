Reduction R2 of the linear arboricity conjecture (Akiyama, Exoo and Harary 1980; Harary 1970). It reduces the general bound la(G) ≤ ⌈(Δ+1)/2⌉ = (Δ+2)/2 to regular graphs, split by the parity of the degree.

- **Proved in the file (no sorry):** `main : H1 → H2 → type_of% @linear_arboricity_conjecture`. This is the Akiyama–Exoo–Harary reduction to regular graphs (Akiyama, Exoo, Harary, *Covering and packing in graphs III*, Networks 10 (1980) / Math. Slovaca 1981).
  - **Pullback:** a linear forest decomposition of G' carries back to G along any injective adjacency-preserving map. Each forest is (D i).comap f ⊓ G, which stays acyclic with degrees ≤ 2.
  - **Doubling:** on V × Bool, take two copies of G and join (v,false)–(v,true) whenever deg v < D. Degrees below D go up by exactly 1 and the others are unchanged; this is computed with `ncard`.
  - **Induction** on m with D ≤ deg + m. After m doublings, a graph with maximum degree ≤ D sits inside a D-regular finite graph. We take D = maxDegree G and conclude with `Nat.sInf_le`.
- **H1:** every 2k-regular graph on a finite type decomposes into k+1 linear forests. This is the conjecture for even regular degree.
- **H2:** every (2k+1)-regular graph on a finite type decomposes into k+1 linear forests. This is the conjecture for odd regular degree.
- **Converse:** H1 and H2 both follow from the target, since la is attained (any finite graph has a decomposition, one edge per forest) and decompositions are monotone in k. So R1 is an exact reformulation in terms of regular graphs.
- **Known cases:** k = 0 is trivial for both hypotheses; the team also proved H2 at k = 0 in Lean. The literature covers Δ = 3, 4 (AEH 1980/81), Δ = 5, 6, 8 (Enomoto–Péroche 1984), and Δ = 10 (Guldan 1986). Alon (1988) and Ferber–Fox–Jain (2020) prove asymptotic versions. The general case is open.
- **Gate:** `oma_check_reduction.sh LinearArboricityConjecture.linear_arboricity_conjecture.R2` reports VERDICT: PASS (lint ok, compiles, axioms propext/Classical.choice/Quot.sound only).
