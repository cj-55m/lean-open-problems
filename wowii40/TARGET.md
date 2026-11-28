# TARGET: Written on the Wall II, Conjecture 40

decl `WrittenOnTheWallII.GraphConjecture40.conjecture40` — module `FormalConjectures.WrittenOnTheWallII.GraphConjecture40`

## Scout lead (UNVERIFIED, incomplete)
NOT a complete proof. This is the only lead in the shard worth a second look, and it stalls at the same core the site's existing reduction stalls at.

Statement in naturals: for connected G with n >= 2, p + b + 1 <= 2f (f = largest induced forest, b = largest induced bipartite subgraph, p = path cover number). Equivalent form: the largest linear forest has at least 2*tau - oct + 1 edges (tau = feedback vertex number, oct = n - b).

New idea: strengthen the induction hypothesis to S(G): for EVERY vertex v, p_v + b + 1 <= 2f, where p_v is the minimum path cover in which v is an endpoint of its path. Write Phi_v = 2f - b - p_v; the claim is Phi_v >= 1 for nontrivial connected G (K1 has Phi = 0).

Steps I checked by hand under S:
1. Leaf z attached to v: f and b each rise by 1. If the prescribed vertex is z, then p_z(G) <= p_v(G-z); otherwise p_w(G) <= p_w(G-z) + 1. Either way Phi does not drop, so we may assume min degree >= 2.
2. Prescribed v is a cut vertex: attach v to a prescribed endpoint in one component, giving Phi_v(G) >= (number of nontrivial components of G-v) - 1 >= 1.
3. Pair removal: for a neighbour a of v and u in N(a)\{v}, the path v-a-u gives p_v(G) <= p_u(G-v-a) and b(G) <= b(G-v-a) + 2. So if f(G) >= f(G-v-a) + 1 for some neighbour a, then Phi_v(G) >= Phi(G-v-a) >= 1.

Remaining bad case (unproved): v is not a cut vertex and f(G) = f(G-v-a) for every neighbour a of v. Q_3 is such a case, and there the slack comes from Phi_u(G-v) = 2. Closing it needs either (i) Phi_u(G-v) >= 2 for some neighbour u, or (ii) b(G) = b(G-v). That probably requires a refined invariant for unbalanced bipartite pieces (K_{m,m-1} has slack 2).

Other observations: in the bipartite case, one-sided forests (a whole colour class plus an acyclic subset of the other) already met the bound in every sample. The symmetric sum claim x' + y' >= p + 1 is false, so it cannot be used. Tight examples: K_2, stars, K_n, C_4, K_{m,m}, Q_3.

## Evidence
Checker: <scratch>/s00/w40.cpp (bitmask enumeration for f and b, Hamiltonian-path DP plus 3^n subset DP for p). Variants: <scratch>/s00/w40b.cpp (one-sided forests), <scratch>/s00/w40c.cpp (endpoint-prescribed p_v).

Random connected graphs, general and bipartite, n = 4..12, edge densities 0.25-0.7, about 10^5 graphs in total: no counterexample to the conjecture, minimum slack 0. The strengthened endpoint version S(G) was run for n = 4..11 on a few times 10^4 graphs: no violation. The one-sided bipartite bound was run for n = 6..12: no violation. The sum claim x' + y' >= p + 1 failed many times.

This is sampling, not exhaustive enumeration.

## Prior work
Web search ("Written on the Wall II conjecture 40 largest induced forest path covering number ... proof") found no proof, only the formal-conjectures documentation page; a preprint on a Lean proof of WOWII Conjecture 19 is unrelated.

Local: <repo>/oma/reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R1.lean (112 KB, merged). It reduces the conjecture to two residual hypotheses: H1 (2-connected bipartite graphs) and H2 (2-connected non-bipartite graphs where every maximum induced bipartite subgraph has smaller path cover number), both restricted to graphs where the scattering bound c(G-S) - |S| is strictly below p. It already contains leaf reduction, cut-vertex reduction, the scattering bound and iso-invariance. There is no file for this conjecture in oma/proofs.

So my steps 1-2 duplicate existing work. The endpoint-strengthened hypothesis and the pair-removal step 3 are, as far as I could see, new.

## Lean outlook
High. The mathematics is unfinished: the residual 2-connected case needs a new idea. If a paper proof appears, the Lean side is moderate, because the existing reduction file supplies the path-cover, induced-forest and induced-bipartite API (roughly 1-2k further lines).
