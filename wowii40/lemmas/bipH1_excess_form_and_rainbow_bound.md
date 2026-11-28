REFEREE: gap — (R1 referee 2) X1, X2, X3, X4 are correct (proofs re-read; machine-confirmed on all connected bipartite graphs n <= 10, 0 failures). The gap is ONLY the sentence 'H1 for d in {2,3} is EQUIVALENT to Claim T'. What is proved is the one direction Claim T ⇒ H1 for d <= 3. The converse is not proved: a Claim-T violator (f = a+1, d >= 2) need not lie in the H1 domain with d in {2,3} (it may have d >= 4, and for a > b it may have a leaf/cut vertex). Partial repair: for a = b the converse does hold (d can be lowered to exactly 2 by adding X–Y edges between path ends, f stays m+1; such a graph is 2-connected by X4(i),(ii),(iv) and has scattering number <= 1 < p), and for a > b the scattering hypothesis is automatic from the Lean scattering_bound (c(G−S)−|S| <= a−b+1 < p), but 2-connectedness is not. Use 'Claim T implies H1 for d <= 3' only.

REFEREE: gap — (R1 referee 1) X1, X2, X3, X4 are correct as proved (X4/P0-P4 re-tested independently for m <= 5). The gap is only the sentence under X2 "H1 for d in {2,3} is EQUIVALENT to Claim T". What is proved is one direction: Claim T (for all connected bipartite graphs) => f >= a+2 whenever d >= 2 => H1 for d in {2,3}. The converse is not justified: Claim T also speaks about graphs with d >= 4 and about graphs outside the H1 domain (not 2-connected, or p <= scattering number), and nothing here derives those from H1 restricted to d in {2,3}. Use it as an implication only. (The Rado/Lovasz identification after X3 is cited, not proved, as the file already says.)

# Bipartite reformulation, the trivial range d <= 1, and the transversal (rainbow) bound — PROVED

Author: R1 "bipartite-H1". G connected bipartite with (unique) bipartition (A,B), a=|A| >= b=|B|,
n = a+b >= 2, p = path cover number, f = max induced forest, tau = n-f.

## Lemma X1 (excess form)
p >= a-b. Put d := p-(a-b) >= 0 ("excess"). Then C40(G)  <=>  f >= a + ceil((d+1)/2).
In any minimum path cover, if x = number of paths with both ends in B (a single B-vertex counts)
and e = number of paths with one end in A and one in B, then d = 2x+e.

Proof. A path alternates sides; a path with both ends in A has one more A- than B-vertex, both
ends in B one fewer, mixed ends equally many. So a-b = #AA-#BB, p = #AA+#BB+#AB = (a-b)+2#BB+#AB.
With b(G)=n: p+n+1 <= 2f <=> (a-b)+d+a+b+1 <= 2f <=> f >= a+(d+1)/2. QED

## Lemma X2 (d <= 1 is trivial)
f >= a+1 always. Hence C40(G) holds whenever d <= 1.
Proof. Pick any v in B; A+v induces a star plus isolated vertices. QED

Consequence for H1: in H1 the hypothesis (S := B) gives a-b <= sc < p, so d >= 1 always, and the
case p = a-b+1 is trivial. H1 for d in {2,3} is equivalent to
   "Claim T: a >= b, f = a+1  ==>  p <= a-b+1"      (OPEN; TESTED exhaustively n <= 12).

## Lemma X3 (transversal / rainbow bound)
For U a subset of B let N_2(U) = {v in A : |N(v) cap U| >= 2}. Then U + (A \ N_2(U)) induces a
star forest, so
     f >= st >= |U| + a - |N_2(U)|     for every U subset of B   (and symmetrically for A).
In particular for every partition Pi of B, with cross(Pi) = #{v in A : N(v) meets >= 2 parts},
     tau <= (b - |Pi|) + cross(Pi).
Proof. Every vertex of A \ N_2(U) has at most one neighbour in U, and U, A are independent, so each
component is a star centred in U (or an isolated vertex). For a partition take U a transversal;
N_2(U) is contained in the crossing vertices. QED

By Rado's theorem / matroid intersection (NOT re-proved here) the minimum over Pi equals nu_R(B),
the maximum number of vertices of A that can each pick two neighbours so that the picked pairs form
a forest on B (a "rainbow forest"); by Lovasz 1970 this is the largest X subset of A all of whose
nonempty subsets X' satisfy |N(X')| >= |X'|+1. So tau <= min(nu_R(A), nu_R(B)).
TESTED: tau <= min(nu_R(A),nu_R(B)) on all connected bipartite graphs n <= 13 (code/rain.cpp, 0 failures).
WARNING (refuted strengthening): "n-p >= 2 min(nu_R(A),nu_R(B)) + 1" is FALSE (first failures n=8,
graph6 G?`F?w and G?`F?{ ; 9929 failures at n=13).

## Lemma X4 (consequences of f = a+1, a >= b, b >= 2)
(Items (i),(ii) and alpha = m are also P1,P2 of lemmas/p2_bipartite_counterexample_shape.md; (iii),(iv) are new.)
 (i)   any two vertices of B have >= 2 common neighbours;
 (ii)  if a = b, any two vertices of A have >= 2 common neighbours;
 (iii) |N_2(U)| >= |U|-1 for all U subset of B, and |N_2(X)| + (a-b) >= |X|-1 for X subset of A;
 (iv)  if a = b: |N(X)| >= |X|+1 for every nonempty proper X subset of A (and of B), hence G has a
       perfect matching and is elementary.
Proof. (i) otherwise A+{u,u'} is a forest of order a+2. (ii) same with B+{v,v'} of order b+2=a+2.
(iii) is X3 with f=a+1. (iv) Let Y = B \ N(X); X+Y is independent. Pick w in N(X) (nonempty since
G connected) and v in A\X: in X+Y+{w,v}, vertices of Y have no neighbour in X, so every vertex of Y
has degree <= 1 (only possibly v), w is adjacent only to X and possibly v, and v only to Y and
possibly w; a cycle would need two internally disjoint v-w connections but every path from v other
than the edge vw ends in a leaf of Y. So it is a forest of order |X|+b-|N(X)|+2 <= a+1 = b+1. QED
