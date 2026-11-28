# s200_K_1 — Claim K through matroid intersection / LP: what the two-matroid tools prove exactly (block class BL, cut-element reduction), and the LP form of the gap

Author: swarm200 agent w40_K_1 (angle: Claim K directly; matroid intersection, LP duality), 2026-11-28.
Scripts and outputs: `attempts/swarm200/w40_K_1/` (`k1_run_pure.sh`, `k1_run_cover.sh`, `k1_run_lp.sh` reproduce every number quoted here).
**Claim K, P, P1, H1, H2 and Conjecture 40 are NOT proved here.** Status labels: PROVED / TESTED / CONJECTURED on every item.
Companion file of the sibling agent with the same angle: `s200_K_2_squarefree_2matching.md` (Frank's min–max theorem, l ≥ ⌈5τ/3⌉ + 1); nothing below repeats it.

Notation (as in `konig_pure_form.md`): a family F = (A_t)_{t∈T}, A_t ⊆ B; H = H(F) the bipartite incidence graph on T ∪ B;
c(S) = #{t : |A_t − S| ≤ 1}; **HP**: c(S) ≤ |S| for all S ⊆ B; A(T') = ∪_{t∈T'} A_t.
A *path system* is a linear forest L ⊆ H with deg_L(t) = 2 for all t ∈ T. **P1(F)**: for every v ∈ B there is a path system with deg_L(v) ≤ 1.
Lovász condition **LC**: |A(T')| ≥ |T'| + 1 for all nonempty T' ⊆ T. HP ⟹ LC (`konig_pure_form.md` §2).
Lovász's theorem (CITED, Lovász 1970; used in `konig_decoupling.md`): LC ⟺ there are 2-subsets e_t ⊆ A_t such that the multigraph (B, {e_t}) is a forest
⟺ H has a forest with deg(t) = 2 for all t ("rainbow forest"). This is matroid intersection (graphic matroid of H ∩ partition matroid "2 at each t").
Facts used freely: HP is inherited by subfamilies (fewer sets, same or larger ground set); a path system is a common independent set of size 2|T| of three
matroids on E(H): graphic, "≤ 2 at t", "≤ 2 at b".

Summary of what is new:
* §1 PROVED: under HP, Lovász-tight sets with disjoint T-parts have disjoint neighbourhoods (LT); a rainbow forest can keep any prescribed v at degree ≤ 1 (RF1).
* §2 PROVED: P1 for families in which every element lies in ≤ 2 sets (GL) — here the third matroid is free and two-matroid intersection is exact.
* §3 PROVED: HP is super-additive over B-separators (SEP); **a cut element is always reducible for P1** (CE).
* §4 PROVED: **Theorem BL: HP ⟹ P1 whenever every element has at most 2 edges in each block of H** (contains GL and all forests/cacti H).
  Corollaries BLG, BLG2: Conjecture 40 (with Claim K and any prescribed F-edge) for every connected bipartite graph having a minimum FVS T such that
  every vertex outside T has ≤ 2 neighbours in T (more generally ≤ 2 per block of the T–F incidence graphs); in particular **for every connected bipartite
  graph one of whose colour classes has maximum degree ≤ 2 (all subdivision graphs S(M))**. No bound on τ, no computer.
* §5 PROVED: shape of a minimal counterexample to P1: H is connected, every cut vertex is a set t with exactly two sides, and t "straddles" two tight sets.
* §6 PROVED: the LP relaxation of P needs only the *balanced* forest constraints; FP1 (fractional P1, CONJECTURED) ⟹ fractional bipartite Conjecture 40.
  TESTED: on 1,538 residual-domain graphs the subtour-LP value is p* = p − 1/2 = sc + 1/2 (half-integral).
* §7 TESTED: sanity tests of all lemmas; coverage of BL on graph lists (e.g. 3,206 of the 3,514 KV8-free critical bipartite graphs n ≤ 13 have a minimum FVS in the class).

---------------------------------------------------------------------------------------------------------------------------------------------

## 1. Lovász-tight sets under HP; a rainbow forest with a prescribed leaf

Call a nonempty T' ⊆ T *L-tight* if |A(T')| = |T'| + 1. Put f(X) = |A(X)| − |X|; f is submodular (A(X ∪ Y) = A(X) ∪ A(Y), A(X ∩ Y) ⊆ A(X) ∩ A(Y)).

**Lemma LT (PROVED).** Assume HP. If P, Q ⊆ T are L-tight and P ∩ Q = ∅, then A(P) ∩ A(Q) = ∅.

Proof. Suppose x ∈ A(P) ∩ A(Q). LC for P ∪ Q gives |A(P) ∪ A(Q)| ≥ |P| + |Q| + 1 = |A(P)| + |A(Q)| − 1, so A(P) ∩ A(Q) = {x}.
Choose y_1 ∈ A(P) − x and y_2 ∈ A(Q) − x (both sets have ≥ 2 elements) and let S = (A(P) ∪ A(Q)) − {y_1, y_2}; |S| = |P| + |Q| − 1.
For t ∈ P: A_t ⊆ A(P) and y_2 ∉ A(P), so A_t − S ⊆ {y_1}; symmetrically for t ∈ Q. Hence c(S) ≥ |P| + |Q| > |S|, contradicting HP. ∎

**Theorem RF1 (PROVED).** Assume HP and let v ∈ B lie in at least one set. Then there is a set t_0 ∋ v such that the family A' obtained by deleting v from
every set except A_{t_0} still satisfies LC. Consequently there is a rainbow forest in which v lies in at most one pair
(a forest of H with deg(t) = 2 for all t and deg(v) ≤ 1).

Proof. Let t_1, …, t_d be the sets containing v and let A^{(i)} be the family with v deleted from all sets except A_{t_i}. Suppose every A^{(i)} violates
LC: there is a nonempty T_i with |A^{(i)}(T_i)| ≤ |T_i|. If t_i ∈ T_i or v ∉ A(T_i) then A^{(i)}(T_i) = A(T_i), impossible by LC for the original family.
So t_i ∉ T_i, v ∈ A(T_i), A^{(i)}(T_i) = A(T_i) − v and T_i is L-tight.
Claim: I_j := T_1 ∩ … ∩ T_j is nonempty, L-tight and v ∈ A(I_j). True for j = 1. Step: I_j and T_{j+1} are L-tight and v ∈ A(I_j) ∩ A(T_{j+1}), so by
Lemma LT they intersect. By submodularity and LC, 1 + 1 ≤ f(I_j ∪ T_{j+1}) + f(I_j ∩ T_{j+1}) ≤ f(I_j) + f(T_{j+1}) = 2, so I_{j+1} is L-tight and
equality holds in |A(X ∩ Y)| ≤ |A(X) ∩ A(Y)|, i.e. A(I_{j+1}) = A(I_j) ∩ A(T_{j+1}) ∋ v.
For j = d: v ∈ A(I_d), so some t ∈ I_d contains v, i.e. t = t_i for some i; but t_i ∉ T_i ⊇ I_d. Contradiction. The last sentence is Lovász's theorem for A'. ∎

Remarks. (i) RF1 is the rainbow-forest analogue of P1; it is not implied by Lovász's theorem with the gadget {v, v*} (a forest does not bound deg(v)).
(ii) The same argument with "all sets except two" gives nothing new; prescribing degree ≤ 2 at *all* elements simultaneously is Conjecture P.
(iii) HP is not inherited by A', so RF1 cannot be iterated — this is exactly where the third matroid enters.

## 2. Theorem GL (the third matroid is free) — PROVED

**Theorem GL.** Assume HP and that every element of B lies in at most two sets. Then P1 holds.

Proof. Let v ∈ B. If v lies in no set, take any rainbow forest R of H (LC + Lovász). Otherwise take A' and the forest R ⊆ H(A') ⊆ H from RF1.
deg_R(t) = 2 for all t, R is acyclic, deg_R(b) ≤ deg_H(b) ≤ 2 for all b, so R is a linear forest, and deg_R(v) ≤ 1. ∎

(For P alone LC suffices in this class; HP is needed only for the prescribed vertex: {v,x}, {v,y} satisfies LC and has no path system with deg(v) ≤ 1.)

## 3. B-separators: super-additivity of HP and the cut-element reduction — PROVED

For b ∈ B let K_1, …, K_m be the components of H − b that contain a vertex of T; T_i = T ∩ K_i, B_i = B ∩ K_i. Define the families
F_i^- = (A_t − b)_{t∈T_i} on B_i and F_i^+ = (A_t)_{t∈T_i} on B_i ∪ {b}.

**Lemma SEP.** Assume HP. Let Z ⊆ B and let T_1, …, T_m be pairwise disjoint subsets of T such that the sets B_i := A(T_i) − Z are pairwise disjoint.
For S_i ⊆ B_i let c_i(S_i) = #{t ∈ T_i : |A_t − Z − S_i| ≤ 1}. Then Σ_i (c_i(S_i) − |S_i|) ≤ |Z| for every choice of the S_i.
In particular, for Z = {b}: **at most one of the families F_i^- violates HP.**

Proof. Let S = Z ∪ S_1 ∪ … ∪ S_m. For t ∈ T_i, A_t − S = (A_t − Z) − S_i because A_t − Z ⊆ B_i is disjoint from S_j (j ≠ i). So
Σ_i c_i(S_i) ≤ c(S) ≤ |S| = |Z| + Σ_i |S_i|. If F_i^- and F_j^- (i ≠ j) both violated HP, witnesses S_i, S_j would give a sum ≥ 2 > 1. ∎

**Theorem CE (cut element).** Assume HP and let b ∈ B be such that H − b has m ≥ 2 components containing vertices of T. Then P1(F) follows from P1 for
those of the 2m families F_i^+, F_i^- that satisfy HP (each has fewer sets than F). The F_i^+ always satisfy HP; at most one F_i^- does not.

Proof. F_i^+ is a subfamily of F, so it satisfies HP. By SEP at most one index i_0 has F_{i_0}^- violating HP. Let v ∈ B.
For i ≠ i_0 (all i if there is no i_0) with v ∉ B_i, or v ∈ B_i: take a path system L_i of F_i^- (it avoids b), with deg(v) ≤ 1 if v ∈ B_i.
Exception when there is no i_0 and v ∈ B_j: nothing changes (F_j^- is used with v prescribed).
If i_0 exists: take a path system L_{i_0} of F_{i_0}^+ with deg(v) ≤ 1 if v ∈ B_{i_0} ∪ {b} (so in particular deg(b) ≤ 1 if v = b).
The L_i live in the pairwise disjoint vertex sets K_i (∪ {b} for i_0 only), so L = ∪ L_i is a linear forest, deg_L(t) = 2 for all t, and
deg_L(v) ≤ 1: if v = b and there is no i_0, b is unused; if v lies in no K_i and v ≠ b, v is unused. ∎

(The case "H has two components meeting T" is included: then every b works.)

## 4. Theorem BL (block class) and its graph corollaries — PROVED

**Class BL.** F ∈ BL if every element b ∈ B has at most two incident edges in each block of H. (Equivalently: every component of H − b contains at most
two neighbours of b.) BL contains: every F with all element-degrees ≤ 2; every F with H a forest or a cactus; and it is closed under taking subgraphs of H
(a block of a subgraph lies inside a block of H).

**Theorem BL.** If F ∈ BL satisfies HP, then P1 holds for F.

Proof. Induction on |T|; |T| = 0 is trivial. Case 1: some b ∈ B has ≥ 2 components of H − b meeting T. All F_i^± of §3 are in BL (their graphs are
subgraphs of H) and have fewer sets, so Theorem CE and induction give P1(F). Case 2: for every b, H − b has exactly one component meeting T. Then H has
one component K meeting T, and no b ∈ K is a cut vertex of H: every element b' ≠ b of K has a neighbour t ∈ T (K is connected with ≥ 2 vertices, B is
independent), so b' lies in the unique T-component of H − b. All edges at a non-cut vertex lie in one block, so deg_H(b) ≤ 2 for every b, and
Theorem GL applies (elements outside K lie in no set). ∎

**Corollary BLG (graphs).** Let G be a bipartite graph with classes X, Y, T a minimum feedback vertex set, τ = |T| ≥ 1, F = G − T, and let
H_1 (H_2) be the bipartite graph of the G-edges between T ∩ X and F ∩ Y (between T ∩ Y and F ∩ X). Suppose every vertex of F has at most two incident
edges in each block of H_1 and of H_2 — e.g. **every vertex outside T has at most two neighbours in T**. Then for every edge ab of F there is a linear
forest of G containing ab, with no edge inside T, deg 2 at every t ∈ T and exactly 2τ + 1 edges (Claim K/KE for this T). Hence l(G) ≥ 2τ + 1, and if G is
connected, WOWII Conjecture 40 holds for G: p + b + 1 = p + n + 1 ≤ 2f.

Proof. By Lemma HPF (`konig_decoupling.md`) the families (N_F(t))_{t∈T∩X} on F ∩ Y and (N_F(t))_{t∈T∩Y} on F ∩ X satisfy HP; their incidence graphs are
H_1, H_2, so both are in BL and Theorem BL gives path systems L_1 with deg(b) ≤ 1 and L_2 with deg(a) ≤ 1 (a ∈ X, b ∈ Y). L_1, L_2 are vertex-disjoint
(Lemma D), so L_1 ∪ L_2 + ab is a linear forest. F has an edge because F + t contains a cycle. Arithmetic of STATE §0. ∎

**Corollary BLG2 (one colour class of degree ≤ 2; subdivision graphs).** Let G be a connected bipartite graph on n ≥ 2 vertices with classes X, Y such that
every vertex of Y has degree ≤ 2 (e.g. G = S(M), the graph obtained by subdividing every edge of a connected graph M once). Then l(G) ≥ 2τ(G) + 1 and
Conjecture 40 holds for G.

Proof. If τ = 0, G is a tree with an edge. Let τ ≥ 1 and let T be a minimum FVS with |T ∩ Y| minimum. Suppose y ∈ T ∩ Y. By minimality of T there is a
cycle C through y in G − (T − y); so y has exactly two neighbours x_1, x_2, both outside T. T' = T − y + x_1 is an FVS: in G − T' the vertex y has degree
≤ 1, so a cycle of G − T' avoids y and is a cycle of G − T. |T'| = |T| and |T' ∩ Y| < |T ∩ Y|, contradiction. So T ⊆ X, every vertex outside T has at
most two neighbours in T (vertices of X − T have none, vertices of Y have degree ≤ 2), and Corollary BLG applies. ∎

Remark (what is and is not gained). BLG has no bound on τ (Corollary S6 needs ≤ 6 vertices of T per colour class) and uses no computer; it does not cover
K_{m,m}, m ≥ 6 (every minimum FVS leaves a vertex with ≥ 3 neighbours in T, in one block). It is a statement about ONE suitable T, which is all that
Conjecture 40 needs; Claim K ("every minimum T") is proved only for the T in the class.

## 5. Cut vertices in T; shape of a minimal counterexample to P1 — PROVED

**Lemma TC.** Assume HP, H connected, and let t ∈ T be a cut vertex of H; K_1, …, K_m (m ≥ 2) the components of H − t (each contains an element of A_t;
T_i = T ∩ K_i may be empty, B_i = B ∩ K_i), F_i = (A_s)_{s∈T_i} on B_i, and F_i^t = F_i together with the set A_t ∩ B_i.
(a) If m ≥ 3, P1(F) follows from P1(F_1), …, P1(F_m).
(b) If m = 2 and F_1^t satisfies HP, P1(F) follows from P1(F_1^t) and P1(F_2) (symmetrically for F_2^t).
(c) If m = 2 and neither F_1^t nor F_2^t satisfies HP, then for i = 1, 2 there is S_i ⊆ B_i with c_{F_i}(S_i) = |S_i| and |A_t ∩ B_i − S_i| = 1
    (t has exactly one element outside a tight set on each side).

Proof. The F_i are subfamilies, so they satisfy HP. (a) Given v, pick j ≠ k with v ∉ K_j ∪ K_k, b_j ∈ A_t ∩ B_j, b_k ∈ A_t ∩ B_k. Take path systems L_i
of F_i with deg(b_j) ≤ 1 in L_j, deg(b_k) ≤ 1 in L_k, deg(v) ≤ 1 in the L_i containing v. ∪ L_i + t b_j + t b_k is a linear forest (t joins two different
components). (b) Take L_1 for F_1^t and L_2 for F_2, with v prescribed in the one that contains it; they are vertex-disjoint.
(c) Let S_i ⊆ B_i violate HP for F_i^t: c_{F_i}(S_i) + [|A_t ∩ B_i − S_i| ≤ 1] > |S_i|. As c_{F_i}(S_i) ≤ |S_i|, we get c_{F_i}(S_i) = |S_i| and
|A_t ∩ B_i − S_i| ≤ 1. For S = S_1 ∪ S_2: sets of T_i counted by S_i are counted by S (A_s ⊆ B_i), so c(S) ≥ |S_1| + |S_2| + [|A_t − S| ≤ 1]; HP forces
|A_t − S| ≥ 2, hence exactly one element of A_t is left on each side. ∎

**Theorem MC (minimal counterexample).** Let F be a counterexample to P1 (F satisfies HP, P1(F) fails) with (|T|, |B|) lexicographically minimal. Then, in
addition to the known properties (`konig_pure_form.md` 5.5, `p1_size_bound_SB.md`): (1) H is connected and no element b ∈ B is a cut vertex of H;
(2) every cut vertex of H is a set t with exactly two sides K_1, K_2, and conclusion (c) of Lemma TC holds for it.

Proof. Every element lies in a set (5.5). (1) Theorem CE (all F_i^± have fewer sets). (2) Lemma TC (a), (b); in (b), F_1^t has |T_1| + 1 ≤ |T| sets, with
equality only if T_2 = ∅, and then its ground set B_1 is smaller. ∎

Use: candidates for the k = 7 enumeration (`p1_theorem_S6.md`) can be filtered by (1): incidence graphs with a cut element need not be tested.
The straddling vertex of (2)(c) is the same "two ends must be remembered" obstruction as in STATE §5 — it is the only way a 1-separation can survive.

## 6. LP form of the acyclicity gap

**Lemma BAL (balanced constraints) — PROVED.** Let x ∈ R^{E(H)}, x ≥ 0, x(δ(t)) = 2 for t ∈ T, x(δ(b)) ≤ 2 for b ∈ B. Then x lies in the forest polytope
of H (x(E[W]) ≤ |W| − 1 for all W with |W| ≥ 2) iff

    x(E(T', B − S)) ≥ 1    for all T' ⊆ T, S ⊆ B with |T'| = |S| ≥ 1.                                      (BAL)

Proof. For W = T' ∪ S (both nonempty): x(E[W]) = x(E(T', S)) ≤ min(2|T'|, 2|S|) by the degree constraints. If |S| ≥ |T'| + 1 then 2|T'| ≤ |W| − 1;
if |S| ≤ |T'| − 1 then 2|S| ≤ |W| − 1. If |S| = |T'| the constraint reads x(E(T', S)) ≤ 2|T'| − 1, i.e. x(E(T', B − S)) ≥ 1 since x(δ(T')) = 2|T'|. ∎

So the LP relaxation of Conjecture P is: a fractional T-saturating 2-matching in which every k sets send at least one unit outside every k elements.
For integral x this is "no union of cycles"; (BAL) with x replaced by a rainbow forest is automatic, with a 2-matching it is the missing acyclicity.

**FP1 (fractional P1) — CONJECTURED** (implied by P1; hence true wherever P1 is PROVED/TESTED: |T| ≤ 6, class BL, …): HP ⟹ for every v ∈ B there is
x ≥ 0 with x(δ(t)) = 2, x(δ(b)) ≤ 2, x(δ(v)) ≤ 1 and (BAL).
Equivalent form (PROVED equivalence, LP duality; the 2-matching polytope is integral): for every probability distribution ρ on balanced pairs (T', S)
there is a T-saturating 2-matching Q with deg_Q(v) ≤ 1 and E_ρ |Q ∩ E(T', B − S)| ≥ 1.

**Proposition FL (PROVED).** FP1 for the two one-sided families of (G, T) ⟹ l*(G) ≥ 2τ + 1, where l*(G) = max{x(E) : x ≥ 0, x(δ(u)) ≤ 2 ∀u,
x(E[W]) ≤ |W| − 1 ∀W} is the subtour-LP relaxation of the maximum linear forest; i.e. FP1 ⟹ p*(G) + n + 1 ≤ 2f(G) for connected bipartite G with
p* := n − l* ("fractional Conjecture 40").
Proof. Let ab ∈ E(F), x_1 on H_1 with x_1(δ(b)) ≤ 1, x_2 on H_2 with x_2(δ(a)) ≤ 1, x = x_1 + x_2 + 1_{ab}. H_1, H_2 are vertex-disjoint, a ∈ V(H_2),
b ∈ V(H_1). Degrees are ≤ 2. For W with W_i = W ∩ V(H_i): if both are nonempty x(E[W]) ≤ (|W_1| − 1) + (|W_2| − 1) + 1; if one is empty, ab ∉ E[W]. ∎

**TESTED (exact rational simplex with brute-force separation, `k1_data.py`, `k1_run_lp.sh`).** p*, p and the scattering number sc for graphs of the residual
domain p > sc: all 370 graphs of `code/psc10_2conn_p_gt_sc.g6`; every 20th graph of `code/dom_n11.g6` (688); every 3000th of `code/cx2_dom_n12.g6` (400);
all 40 H1-domain graphs n = 14; 40 graphs of `code/h1dom_n16_grown.g6` (every 100th). In all 1,538 graphs **p* = p − 1/2 = sc + 1/2**, with a
half-integral optimal vertex (1,514 graphs with (p*, p, sc) = (3/2, 2, 1), 24 with (5/2, 3, 2)). (sc ≤ p* ≤ p always: dual solution "1 on S, 1 on each
component of G − S".) Consequence worth recording: wherever p − p* < 1, the fractional inequality p* + b + 1 ≤ 2f implies Conjecture 40 by integrality.
Whether p − p* < 1 on the whole residual domain is OPEN (not claimed).

Why LP duality does not close the gap (argued): the dual of (BAL) is a weighting of balanced pairs; for a single pair the inequality is LC, for
σ-weights alone it is Hall, but mixed duals have no laminar/uncrossed normal form (three matroids), in line with `s200_K_2` §5 and STATE §3.

## 7. Tests — TESTED, 0 failures (`k1_pure.py`, `k1_cover.py`; outputs `out_pure.txt`, `out_cover.txt`)

Every statement above is proved by hand; the tests are sanity checks by brute force from the definitions.
* LT, RF1 (both the LC statement and the forest), GL, SEP/CE ("at most one part fails"), BL (P1 for every v by backtracking), TC (c):
  all multisets of k sets of size ≥ 2 covering m points for (k, m) = (2, 4..6), (3, 4..7), (4, 5), (4, 6) (525,188 families, 392,605 with HP; 62,616 in class BL,
  422,465 P1-instances in the class; sums of the `exh` lines of `out_pure.txt`); random families (5,8), (6,9), (6,10), (7,10), (7,11), (8,11) (7,992 HP families) and random sparse families
  (every element in 1–3 sets) with (k, m) = (6,10), (7,12), (8,13), (9,14) — see `out_pure.txt` for the exact counts of each check.
* Coverage of Corollary BLG (every minimum FVS T of every graph; "some" = at least one T in the class; P1 re-verified directly for every class pair):

  | list | graphs (τ ≥ 1) | pairs (G,T) | pairs in BL | graphs with some T in BL | every T in BL |
  |---|---|---|---|---|---|
  | all connected bipartite n = 9 | 683 | 3,275 | 2,969 | 669 | 632 |
  | all connected bipartite n = 10 | 3,926 | 22,427 | 18,458 | 3,743 | 3,210 |
  | all connected bipartite n = 11 | 25,363 | 160,539 | 119,310 | 23,073 | 16,843 |
  | H1 domain n = 14 (`h1dom_n14.g6`) | 40 | 1,020 | 964 | 40 | 24 |
  | KV8-free critical bipartite n ≤ 13 (list of w40_KV_1) | 3,514 | 192,992 | 84,291 | 3,206 | 137 |
  | `h1dom_n16_grown.g6`, every 8th | 528 | 16,258 | 14,159 | 527 | 255 |
  | `h1dom_n18_grown_from_sttight.g6`, every 25th | 301 | 8,165 | 5,537 | 289 | 114 |

  (n ≤ 8: every graph has a T in the class except 2 graphs at n = 8.) So for most small graphs of the hard lists Conjecture 40 now has a proof by
  hand through one good T; the uncovered graphs are those in which every minimum FVS leaves a vertex with ≥ 3 neighbours in T inside one block.

## 8. Where it breaks / next step

Two-matroid intersection (Lovász/Rado) is exact as soon as one of the three constraints is void on every block (BL); with the cut-element reduction
this is the full reach of the method. The remaining instances are 2-connected-in-B incidence graphs with an element having ≥ 3 edges in a block,
glued at straddling sets t (Theorem MC). There RF1 fixes ONE element but destroys HP, and no family property between LC and HP is known that
survives the deletion (HP itself cannot: K_{4,5} has no HP-subfamily with all element degrees ≤ 2).
Most promising next steps: (1) use Theorem MC (1) as a filter in the k = 7 enumeration; (2) prove FP1 — by Lemma BAL it is a statement about
fractional 2-matchings and balanced pairs only, and together with an integrality-gap bound p − p* < 1 on the domain (observed: exactly 1/2 on 1,538
graphs) it would give the conjecture; (3) a two-ended version of Theorem CE for the straddling sets of Lemma TC (c).
