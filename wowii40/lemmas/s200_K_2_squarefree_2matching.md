# s200_K_2 — square-free 2-matchings: HP ⟹ a T-saturating system of pairs with no 4-cycle; l(G) ≥ ⌈5τ/3⌉ + 1 for bipartite G

Author: swarm200 agent w40_K_2 (angle: Claim K via matroid intersection / min–max duality), 2026-11-28.
Scripts and outputs: `attempts/swarm200/w40_K_2/` (`k2_run.sh` reproduces everything quoted here).
**Claim K, P, P1, H1 are NOT proved here.** What is proved is the best constant a polynomial min–max theorem can give:
the unconditional bound l ≥ ⌈3τ/2⌉ of Corollary L32 (`konig_decoupling.md`) is improved to l ≥ ⌈5τ/3⌉ + 1.
Notation as in `konig_pure_form.md` / `konig_decoupling.md`: family (A_t)_{t∈T}, A_t ⊆ B, H the bipartite graph on T ∪ B,
c(S) = #{t : |A_t − S| ≤ 1}, HP: c(S) ≤ |S| for all S ⊆ B.

## 0. The external theorem used (CITED; formula machine-checked on small cases)

**Theorem F (A. Frank, "Restricted t-matchings in bipartite graphs", Discrete Appl. Math. 131 (2003) 337–346; case t = 2 also
Z. Király 1999/2001 and D. Hartvigsen, JCTB 96 (2006)).** Let H = (V, E) be a simple bipartite graph. A *2-matching* is an edge set with
all degrees ≤ 2; it is *square-free* if none of its components is a 4-cycle. Then

    max{ |M| : M a square-free 2-matching }  =  min over Z ⊆ V of  2|Z| + i(V − Z) − c(Z),

where i(V − Z) is the number of edges of H induced by V − Z and c(Z) is the number of components of H − Z isomorphic to K_{2,2}.

The reference is quoted from memory (referees: please check the citation). To guard against a mis-remembered formula, both sides were
computed by brute force (TESTED, `k2_frank_check.cpp`, `out_frank_check.txt`): all bipartite graphs with (|T|,|B|) = (3,3), (3,4), (4,3),
(4,4), (4,5), (5,4) up to permutation of T (73,006 graphs) and 25,000 random graphs with (5,5), (5,6): 0 mismatches.

## 1. Theorem SF (square-free 2-matching) — PROVED (given Theorem F)

**Theorem SF.** If (A_t) satisfies HP, then there are 2-subsets e_t ⊆ A_t, **pairwise distinct**, such that every b ∈ B lies in at most two of them.
Equivalently: (B, {e_t}) is a *simple* graph of maximum degree ≤ 2 with |T| edges — vertex-disjoint paths and cycles of length ≥ 3;
equivalently H has a subgraph Q with deg_Q(t) = 2 (t ∈ T), deg_Q(b) ≤ 2 (b ∈ B) all of whose cycles have length ≥ 6 (≥ 3 vertices of T).

(Lemma 2M gave the same without "pairwise distinct", i.e. allowing 4-cycles t–b–t'–b'. Conjecture P asks for no cycle at all.)

*Proof.* A 2-matching M of H has |M| = Σ_t deg_M(t) ≤ 2|T|, with equality iff every t has degree 2; a 4-cycle component is exactly a pair
t ≠ t' with e_t = e_t'. So by Theorem F it suffices to show, for every Z ⊆ T ∪ B,

    2|Z| + i(V − Z) − c(Z) ≥ 2|T|.                                                                    (1)

Put Z_T = Z ∩ T, S = Z ∩ B, W = T − Z_T, d(t) = |A_t − S| and W_j = {t ∈ W : d(t) = j}. Since i(V − Z) = Σ_{t∈W} d(t) and
|T| = |Z_T| + |W|, (1) is equivalent to

    Φ(S, W) := 2|S| + Σ_{t∈W} (d(t) − 2)  ≥  c,        c := c(Z).                                     (2)

Let the K_{2,2}-components of H[W ∪ (B − S)] be Q_1, …, Q_c; Q_j has two T-vertices, both in W_2, and two B-vertices; pick one of
them, b_j ∈ B − S. The components are disjoint. Let S' = S ∪ {b_1, …, b_c}, |S'| = |S| + c. Every t ∈ W_0 ∪ W_1 has
|A_t − S'| ≤ |A_t − S| ≤ 1, and each of the 2c T-vertices of the squares has A_t − S' = one vertex. These 2c vertices lie in W_2,
hence are distinct from W_0 ∪ W_1. HP for S' gives

    |W_0| + |W_1| + 2c ≤ c(S') ≤ |S| + c,     i.e.     |S| ≥ |W_0| + |W_1| + c.                        (3)

Therefore
    Φ(S, W) = 2|S| − 2|W_0| − |W_1| + Σ_{d(t) ≥ 3} (d(t) − 2)  ≥  |W_1| + 2c + Σ_{d(t) ≥ 3} (d(t) − 2)  ≥  c.      (4)   ∎

Remark (slack). (4) shows the Frank condition holds with slack ≥ c + |W_1| + Σ_{d≥3}(d − 2); only HP for the sets S' and nothing else was used.

## 2. Theorem SF1 (prescribed non-interior vertex) — PROVED (given Theorem F)

**Theorem SF1.** If (A_t) satisfies HP and v ∈ B, the system of Theorem SF can be chosen with v in at most one pair e_t.
(In particular v lies on no cycle of (B, {e_t}).)

*Proof.* Add a new set t* and a new point v* with A_{t*} = {v, v*}; H⁺ is the new bipartite graph. A square-free 2-matching of H⁺ of size
2|T| + 2 contains t*v, so its restriction to H is as required. (The extended family need not satisfy HP, so (1) is verified directly.)
Let Z⁺ ⊆ V(H⁺), S⁺ = Z⁺ ∩ (B + v*), S = S⁺ ∩ B, W = T − Z⁺, and c_0 = number of K_{2,2}-components of H[W ∪ (B − S)]; Φ, W_j as in §1.
*Case t\* ∈ Z⁺.* The condition reads 2|S⁺| + Σ_{t∈W}(d(t) − 2) ≥ c⁺. v* is isolated or deleted, so c⁺ = c_0, and the left side is ≥ Φ(S,W) ≥ c_0 by (4).
*Case t\* ∉ Z⁺.* d(t*) = 2 − [v ∈ S] − [v* ∈ S⁺], so the condition reads Φ(S, W) − [v ∈ S] + [v* ∈ S⁺] ≥ c⁺. v* has degree ≤ 1, so t* is in
no K_{2,2}; a square of H⁺ − Z⁺ is a square of H[W ∪ (B − S)] not containing v, so c⁺ ≤ c_0. If v ∉ S we are done by (4).
If v ∈ S we need Φ(S, W) ≥ c_0 + 1. By (4) this holds unless c_0 = 0, W_1 = ∅ and no t ∈ W has d(t) ≥ 3; then Φ = 2(|S| − |W_0|).
If W_0 = ∅, Φ = 2|S| ≥ 2 because v ∈ S. If W_0 ≠ ∅: all A_t (t ∈ W_0) lie in S, and HP implies the Lovász condition
|A(W_0)| ≥ |W_0| + 1 (`konig_pure_form.md` §2), so |S| ≥ |W_0| + 1 and Φ ≥ 2. ∎

## 3. Consequences — PROVED (given Theorem F)

**Corollary SF2 (pure form).** HP ⟹ for every v ∈ B there is a linear forest L ⊆ H with deg_L(t) ≤ 2 for all t, deg_L(v) ≤ 1 and
|E(L)| ≥ 2|T| − ⌊|T|/3⌋; all but at most ⌊|T|/3⌋ vertices of T have degree 2 and those have degree 1.
*Proof.* Take Q from SF1; its cycles are disjoint and each contains ≥ 3 vertices of T; delete one edge of each. v was on no cycle. ∎

**Corollary SF3 (graphs).** Let G be bipartite with classes X, Y and with an edge, T a minimum FVS, τ = |T|, τ_X = |T ∩ X|, τ_Y = |T ∩ Y|,
F = G − T. If τ ≥ 1, then for every edge ab of F there is a linear forest of G containing ab, with no edge inside T, with at least

    2τ − ⌊τ_X/3⌋ − ⌊τ_Y/3⌋ + 1  ≥  ⌈5τ/3⌉ + 1   edges.

Hence l(G) ≥ ⌈5τ/3⌉ + 1, i.e. **p(G) + ⌈5(n − f(G))/3⌉ + 1 ≤ n for every bipartite graph with a cycle** (Conjecture 40 for bipartite G is
p + 2(n − f) + 1 ≤ n). Conjecture 40 holds whenever some minimum FVS has ≤ 2 vertices in each colour class (no computer needed; Cor. S6 is stronger).
*Proof.* By Lemma HPF the families (N_F(t))_{t∈T∩X} on F ∩ Y and (N_F(t))_{t∈T∩Y} on F ∩ X satisfy HP (Lemma D3 is not even needed: HPF is
stated for T itself). Let a ∈ X, b ∈ Y. Apply SF2 to the first family with v = b and to the second with v = a. By Lemma D the two linear
forests are vertex-disjoint, a has degree ≤ 1 in one and b degree ≤ 1 in the other, so adding ab keeps a linear forest. F has an edge since τ ≥ 1. ∎

Why this is the end of the min–max route (argued, not a theorem): for bipartite graphs, excluding cycles of length ≤ 4 from a 2-matching is
polynomial with a good characterisation (Theorem F); excluding cycles of length ≤ 6 is NP-hard in general (Geelen), and excluding all cycles is
the Hamiltonian-path problem. So 5/3 is what a general duality theorem yields; the last τ/3 must use HP as a Hamiltonicity-type condition
(same conclusion as STATE §3, now with the constant 5/3 instead of 3/2).

## 4. Tests — TESTED, 0 failures (`k2_sqfree_hp.cpp`, `out_sqfree_hp.txt`)

SF and SF1 (every v) directly, by backtracking, on every HP family (multisets of sets of size ≥ 2) with (|T|,|B|) = (3,5), (4,5), (3,6), (4,6), (5,6),
(4,7): 1,916 / 3,216 / 26,844 / 264,070 / 668,988 / 7,461,490 HP families; and on 5,000 random incidence-minimal HP families with
(6,8), (8,10), (10,12), (12,14). (In all of them the minimum number of cycles is in fact 0, i.e. Conjecture P holds — consistent with the record.)

## 5. Matroid / discrete-convexity route — REFUTED statements (explicit witnesses, `k2_witness.py`, `out_witness.txt`)

Background (PROVED, classical): the pairs-forming-a-forest systems ("rainbow forests", Lovász's theorem) are the common bases of two matroids
(graphic matroid of H, partition matroid "≤ 2 edges at t"), and the systems of Lemma 2M are common independent sets of two partition matroids.
A path system is a common independent set of three matroids (graphic, ≤ 2 at t, ≤ 2 at b); no two of the three constraints capture the third.
* W1 (REFUTED: M-convexity). For the HP family {0,1}, {0,2,3}, {1,2,4} the set D of B-degree vectors of rainbow forests (|D| = 8) violates the
  exchange axiom at d = (2,1,2,0,1), d' = (1,2,2,1,0), i = 4. So degree bounds on B are not a "valuated matroid" constraint on rainbow forests,
  and feasibility of the box d ≤ 2 cannot be read off from the set function min_d d(S).
* W2 (REFUTED: local optimality). HP family {3,6}, {0,2,5,6}, {2,3,4,5}, {0,4,6}, {0,3,4}: the rainbow forest (36, 26, 25, 06, 04) has a vertex of
  degree 3, and no re-choice of a single pair lowers Σ deg²; path systems exist (and are reachable by 1-moves that never increase Σ max(deg − 2, 0)).
  So single-exchange local search on Σ deg² does not prove P.
* W3 (REFUTED: closure certificate). For the (non-HP) family {1,5,6}, {0,2}, {0,2,7}, {1,4}, {1,7}, {5,6,7} there is a class of rainbow forests
  closed under excess-preserving 1-moves, with no excess-decreasing move, whose set E of ever-low vertices (deg ≤ 1 somewhere in the class)
  does NOT violate HP (the violating set is {0,1,3}). So "E of a stuck class violates HP" is false; the certificate is not the closure set.
(The excess-monotone reachability "from every rainbow forest of an HP family a path system is reachable by 1-moves with non-increasing excess"
was tested by the interrupted first run of this job on small families only; no output was kept, so it is NOT claimed here.)

## 6. Where it breaks / next step

Opening the cycles of length ≥ 6 of Q. A 6-cycle on t_1,t_2,t_3 / b_1,b_2,b_3 has an edge t_i b with b outside (Lovász condition), but b may be
interior on another component — the usual rotation problem. Suggested next step: choose Q square-free with the fewest cycles and use the
slack in (4) (≥ c + |W_1| + Σ(d − 2)) on Z built from a rotation closure of one cycle; or look for a "square-free + prescribed two ends"
strengthening of Theorem F's augmenting-path proof that carries the two-ended information the R3 agents found missing.
