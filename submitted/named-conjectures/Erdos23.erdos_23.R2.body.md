**Erdos23.erdos_23.R2: reduce Erdős 23 to maximal triangle-free graphs with 2n^2 <= e < 5n^2**

`main : H1 → H2 → type_of% @Erdos23.erdos_23`. This is R1 with the dense range proved. For e >= 5n^2 = N^2/5, `main` proves the claim using the neighbourhood-cut averaging argument of Erdős–Faudree–Pach–Spencer (1988, "How to make a graph bipartite", JCTB 45). If the graph is triangle-free, no edge lies inside N(v). The edges that meet N(v) number at least sum_{u in N(v)} d(u). Summing over v gives sum_v e(V \ N(v)) <= N e - sum d^2 <= N e - 4e^2/N (Cauchy–Schwarz). A vertex with the minimum count has e(V \ N(v)) <= e - 4e^2/N^2, which is <= n^2 for N = 5n because (e - 5n^2)(4e - 5n^2) >= 0. The side S = N(v) then works. R1's proved parts are reused as they are: the extension to a maximal triangle-free graph, the conversion from a partition to a bipartite subgraph, and the sparse case.

H1: a maximal triangle-free graph on 5n vertices with 2n^2 <= e < 5n^2 has a partition with <= n^2 same-side edges. This is the middle density range only. R1.H1 also required the range e >= 5n^2, which is now proved.
H2: the elementary max-cut bound. Every finite graph has a partition with <= e/2 same-side edges. This is the same as R1.H2.

Numeric evidence for H1: we generated random greedy maximal triangle-free graphs and checked every vertex partition exhaustively. In the middle range the worst minimum number of same-side edges was 0 (bound 1) for N=5 (148 graphs), 3 (bound 4) for N=10 (1195 graphs) and 7 (bound 9) for N=15 (268 graphs).
Gate: oma_check_reduction.sh Erdos23.erdos_23.R2 -> VERDICT: PASS (standard axioms only).
