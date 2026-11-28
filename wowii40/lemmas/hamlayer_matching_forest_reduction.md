# hamlayer — reduction of H1 (all of bipartite Conjecture 40) to one König/Hall-type statement; the part that is PROVED

Author: R2 "hamiltonicity-layer". Everything in sections 1–4 is PROVED (complete proofs below).
Sections 5–6 list the statements that are only TESTED (ranges given) — they are NOT proved.

Notation. G bipartite with classes X, Y, n = |V|. p = path cover number, l = n − p = max number of edges of a
linear forest, nu = matching number, alpha = independence number, f = max order of an induced forest,
tau = n − f. def = n − 2 nu. For a set T with G − T a forest write F = G − T.

## 1. Lemma HL1 (arithmetic; PROVED): "p + nu <= f" implies bipartite Conjecture 40, hence H1 and Theorem H
(**)   p(G) + nu(G) <= f(G)          (equivalently l(G) >= nu(G) + tau(G)).
If (**) holds for a connected bipartite graph G on n >= 2 vertices, then p + n + 1 <= 2f (Conjecture 40 for G; b = n).

Proof. G has an edge, so a maximum independent set I is not V; for v not in I the set I + v induces a star plus
isolated vertices, so f >= alpha + 1. König–Egerváry: alpha = n − nu. Hence nu >= n − f + 1 and
p <= f − nu <= f − (n − f + 1) = 2f − n − 1. ∎

Consequences. (a) (**) for all bipartite graphs ⟹ H1 (H1's extra hypotheses are not needed).
(b) Theorem H: if |X| = |Y| = m and f = m + 1 then nu = m (X4 of bipH1_excess_form_and_rainbow_bound.md), so (**) gives p <= 1.
(c) (**) is STRONGER than the bipartite conjecture l >= 2 tau + 1, because nu >= tau + 1 always (this is f >= alpha + 1).
(d) (**) is trivially true when p <= def + 1 (then p + nu <= n − nu + 1 = alpha + 1 <= f). Always p >= def.
    So (**) says: "p − def <= f − alpha", the excess of the path cover number over the matching deficiency is at most
    the excess of the forest number over the independence number.

## 2. Lemma HL2 (PROVED): Claim Z implies (**)
Claim Z (CONJECTURED, see section 5). G bipartite, M ANY matching, T ANY minimum feedback vertex set, F = G − T.
Then there is a matching N ⊆ E(T, F) \ M that saturates T such that M ∪ N is acyclic (a linear forest).

Z ⟹ (**): take M maximum and T minimum; M ∪ N is a linear forest with nu + tau edges (N ∩ M = ∅), so
l >= nu + tau, i.e. p <= n − nu − tau = f − nu. ∎
For M perfect (|M| = m) this reads: G has at most f − m vertex-disjoint paths covering V, each of which starts and ends
with an M-edge and contains the M-edge at each of its vertices ("pc(D_M) <= f − m", statement Q* of the BOARD).

## 3. Lemma HL3 (PROVED): Claim Z without the acyclicity — the one-sided Hall argument
G bipartite, M any matching, T a minimum feedback vertex set, F = G − T. Then there is a matching
N ⊆ E(T, F) \ M saturating T. Consequently M ∪ N (M maximum) is a subgraph with nu + tau edges all of whose components are
paths or EVEN CYCLES ALTERNATING between M and N; every N-edge has exactly one end in T.

Proof. Let H_X be the bipartite graph with sides T ∩ X and F ∩ Y and edge set E(T ∩ X, F ∩ Y) \ M. Let S ⊆ T ∩ X and
W = N_{H_X}(S). Put T' = (T \ S) ∪ W. In G − T' = (F \ W) ∪ S every s in S has all its neighbours in Y; none of them is in S;
a neighbour in F \ W is joined to s by an M-edge (all non-M neighbours of s in F are in W), so s has at most one
neighbour in G − T'. Hence G − T' arises from the forest F \ W by adding vertices of degree <= 1 (S is independent): a forest.
So T' is a feedback vertex set and |T'| = |T| − |S| + |W| >= |T|, i.e. |W| >= |S|: Hall's condition. So H_X has a matching
N_X saturating T ∩ X; symmetrically H_Y (sides T ∩ Y, F ∩ X) has N_Y saturating T ∩ Y. N_X and N_Y are vertex-disjoint
(different sides), so N = N_X ∪ N_Y is a matching. M and N are matchings, so M ∪ N has maximum degree 2; a cycle in it
alternates between M and N. ∎

So the WHOLE remaining difficulty of H1 (via this route) is to choose N (and, for (**), also M and T — they may be chosen)
so that M ∪ N has no alternating cycle.

## 4. Lemma HL4 (PROVED): shape of a minimal counterexample to Z and to (**)
(Z) Let (G, M, T) be a counterexample to Claim Z with |V| + |E| minimum. Then
  (i)  tau(G − g) = tau(G) − 1 for every g in F (every vertex of G lies in a minimum feedback vertex set);
  (ii) tau(G − e) = tau(G) − 1 for every edge e not in M.
Proof. (i) If tau(G − g) = tau(G) then T is a minimum FVS of G − g; take N for (G − g, M − g, T). In G, M ∪ N is obtained
from (M − g) ∪ N by adding g and at most one edge at g (its M-edge), i.e. a new vertex of degree <= 1: still acyclic, and
N ⊆ E(T, F − g) \ M saturates T. (ii) If tau(G − e) = tau(G), T is a minimum FVS of G − e and an N for (G − e, M, T) is an N for (G, M, T). ∎

((**)) Put g(H) = p(H) + nu(H) (additive over components, as is f). If S is a nonempty vertex set with
g(G − S) >= g(G) and (**) holds for G − S, then (**) holds for G (f(G) >= f(G − S) >= g(G − S) >= g(G)).
So a vertex-minimal counterexample G to (**) satisfies g(G − S) <= g(G) − 1 for every nonempty S, and p >= def + 2.
In particular p(G − v) <= p(G) for every v, and p(G − v) = p(G) − 1 for every v missed by some maximum matching.

## 5. What is only TESTED (not proved) — exact ranges
* (**) p + nu <= f: ALL connected bipartite graphs n <= 14 (n = 14: 31,193,324 graphs; equality for 25,063 of them, the same
  number as the Conj-40-tight graphs), 0 failures; independent brute-force re-check n <= 9 (hamlayer_indep_check.py); 6,000 random connected bipartite graphs with 15 <= n <= 19; all 40 (+44) H1-domain graphs at n = 14, 600 at
  n = 16, 220 at n = 18 (there f − p − nu ∈ {2, 3}). Equality f = p + nu for n <= 12 occurs exactly as often as slack 0 in
  Conjecture 40 (n = 8, 10, 12: 7, 34, 458 graphs), i.e. (in that range) only for traceable balanced graphs with f = m + 1.
  code: code/hamlayer/hamlayer_pnu.cpp, hamlayer_pnu20.cpp, hamlayer_randbip.py, hamlayer_pnu_sa.cpp.
* Claim Z: all (G, M, T) with G connected bipartite, n <= 9, M ANY matching, T ANY minimum FVS (389,085 triples at n = 9);
  n = 10 all matchings (5,439,095 triples); n = 11 all MAXIMAL matchings (76,235,575 triples); all bipartite graphs with a
  perfect matching on 6 + 6 vertices, all perfect matchings, all minimum FVS (28,889,173 triples): 0 failures.
  code: code/hamlayer/hamlayer_Z.cpp.
* Deletion-reducibility of (**) (the induction of HL4): for every connected bipartite G with n <= 11, either p <= def + 1 or
  some nonempty S has g(G − S) >= g(G); min |S| = 1 except two graphs at n = 10 (|S| = 2); the 40 H1-domain graphs at n = 14
  all need |S| = 2 (a unique pair, one vertex in each class, p(G − S) = p + 1, nu(G − S) = nu − 1). code: hamlayer_pnured.cpp.

## 6. Why this is the right target
* Z is "Hall + acyclicity" for a minimum FVS: the Hall half is HL3. Z is p-free on the hypothesis side and holds for EVERY
  minimum FVS and EVERY matching in all tests, so there is a lot of freedom for an exchange argument.
* (**) has a one-line consequence chain (HL1) to bipartite Conjecture 40, H1 and Theorem H, and unlike H1 it is not vacuous
  for small n (H1's domain is empty for n <= 11), so exhaustive small-n tests are real evidence.
