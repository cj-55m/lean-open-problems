# konig_decoupling — Claim K splits into two independent one-sided problems; Hall/Lovász-type consequences of minimality

Author: R2 agent "konig-fvs", 2026-11-27. Status of every item is given explicitly.
Code: `code/konig_r2/` (konig_var.cpp, konig_k1.cpp, konig_k1big.cpp, konig_l32.cpp).

## Setting and notation

G is a bipartite graph with colour classes X, Y. T is a **minimum feedback vertex set** (FVS), tau = |T|, F = G − T (an induced forest).
T_X = T ∩ X, T_Y = T ∩ Y, F_X = V(F) ∩ X, F_Y = V(F) ∩ Y. N_F(t) = N(t) ∩ V(F), N_F(T') = union.
H = the bipartite graph of all T–F edges. l(G) = max number of edges of a linear forest of G (= n − p(G)).

**Exchange principle (EX), PROVED (trivial).** For T' ⊆ T and S ⊆ V(F): if G[(V(F) − S) ∪ T'] is acyclic then |S| ≥ |T'|.
(Proof: (T − T') ∪ S is then an FVS; T is minimum.) Every FVS has this form, so (EX) is equivalent to minimality of T.

## Lemma N (monochromatic neighbourhoods) — PROVED

For every nonempty T' ⊆ T_X (or T' ⊆ T_Y): |N_F(T')| ≥ |T'| + 1.

Proof. Let T' ⊆ T_X, N = N_F(T') ⊆ F_Y. T' is independent (one colour class).
If N = ∅, then G − (T − T') = F ⊔ (isolated vertices T') is a forest, so T − T' is a smaller FVS; contradiction.
Otherwise pick x ∈ N and put S = N − x. In G[(V(F) − S) ∪ T'] every t ∈ T' has all its neighbours inside {x}
(its F-neighbours lie in N, T' is independent), so T' consists of isolated vertices and leaves attached to x; the rest is a subforest of F.
Hence the graph is acyclic and (EX) gives |N| − 1 ≥ |T'|. ∎

## Lemma HPF (the "all-but-one" Hall condition) — PROVED

For every S ⊆ V(F):  #{ t ∈ T_X : |N_F(t) − S| ≤ 1 } ≤ |S|   (and the same for T_Y).

Proof. Let T' be the set counted on the left. In G[(V(F) − S) ∪ T'] each t ∈ T' has at most one neighbour (T' is independent and t has at most one
F-neighbour outside S), so T' is a set of leaves/isolated vertices attached to the forest F − S: acyclic. (EX) gives |S| ≥ |T'|. ∎

Lemma N is the special case S = N_F(T') − x. This condition is called **HP** in `konig_pure_form.md`; it does not mention F any more.

## Lemma 2M (2-matching) — PROVED

H has a subgraph Q with deg_Q(t) = 2 for every t ∈ T and deg_Q(b) ≤ 2 for every b ∈ V(F). Its components are paths with both ends in V(F)
and even cycles (each cycle contains at least 2 vertices of T).

Proof. By HPF and Lemma RM of `konig_pure_form.md` (HP ⟺ H − X has a T-perfect matching for every edge set X with at most one edge at each t),
applied on each colour side separately (the sides are vertex-disjoint, see Lemma D below):
take a T-perfect matching M1 of H (X = ∅), then a T-perfect matching M2 of H − M1 (X = M1). Q = M1 ∪ M2. ∎

(Direct flow proof, also checked: for T' ⊆ T_X let N_1/N_2 be the F-vertices with exactly one / at least two neighbours in T'. With one private
N_1-neighbour kept for each t that has one, (EX) gives |N_1| + |N_2| ≥ |T'| + k_1, and Lemma N on the remaining t's gives |N_2| ≥ |T'| − k_1,
so 2|N_2| + |N_1| ≥ 2|T'|, which is the max-flow/min-cut condition for Q.)

### Corollary L32 — PROVED (unconditional, all bipartite graphs)

l(G) ≥ ⌈3·tau(G)/2⌉ for every bipartite graph G, i.e. p(G) ≤ n − ⌈3(n − f(G))/2⌉.
(Delete one edge from every cycle of Q; there are at most ⌊tau/2⌋ cycles.) The conjecture needs 2·tau + 1; the trivial bound is l ≥ mu ≥ tau.

### Corollary (Lovász forest) — PROVED (cites Lovász 1970 / Rado)

By Lemma N and Lovász's theorem ("if every k of the sets have at least k+1 elements in their union, one can choose a 2-subset of each set so that the
chosen pairs form a forest"), H contains a forest with deg(t) = 2 for all t ∈ T. (Not linear in general; Claim K asks for a linear one.)

## Lemma D (decoupling) — PROVED

Every edge of H joins T_X to F_Y or T_Y to F_X. So H = H_1 ⊔ H_2 with H_1 on T_X ∪ F_Y and H_2 on T_Y ∪ F_X, **vertex-disjoint**. Consequently:

1. A subgraph L ⊆ H is a linear forest with deg_L(t) = 2 for all t ∈ T iff L ∩ H_1 and L ∩ H_2 are such linear forests for T_X and T_Y.
2. If L is as in 1 and ab is an edge of F (a ∈ F_X, b ∈ F_Y) with deg_L(a) ≤ 1 and deg_L(b) ≤ 1, then L + ab is a linear forest
   (a lies in the H_2-part and b in the H_1-part, so a and b are in different components of L).
3. T_X is a minimum FVS of G − T_Y, with the same forest F (a smaller FVS R of G − T_Y would give the FVS R ∪ T_Y of G). Same for T_Y.

## Theorem R (reduction of Claim K to a one-sided statement with one prescribed vertex) — PROVED

**OS-K1 (one-sided statement, CONJECTURED).** G bipartite with classes X, Y; T ⊆ X a minimum FVS of G; v ∈ Y. Then G[T ∪ Y] has a linear forest L
with deg_L(t) = 2 for every t ∈ T and deg_L(v) ≤ 1.

If OS-K1 holds for all (G, T, v), then for every bipartite G with tau ≥ 1, every minimum FVS T and **every edge ab of F = G − T**, there is a linear
forest L of G with no edge inside T, deg_L(t) = 2 for all t ∈ T, containing ab, with |E(L)| = 2|T| + 1 (Claim K with a prescribed extra edge, "KE").
Hence l(G) ≥ 2 tau + 1, i.e. the bipartite case of Conjecture 40, i.e. H1.

Proof. Apply OS-K1 to (G − T_Y, T_X, b) and to (G − T_X, T_Y, a) (legitimate by D3), get L_1 ⊆ H_1 with deg(b) ≤ 1 and L_2 ⊆ H_2 with deg(a) ≤ 1,
and use D1, D2. F has an edge because F + t contains a cycle for t ∈ T. If tau = 0, G is a tree with an edge and l ≥ 1. ∎

## What was tested (all exhaustive unless stated; 0 failures everywhere)

* Lemma N, Lemma 2M (their inequalities, every monochromatic T'), K1 (every minimum FVS T, every v ∈ V(F)) and KE (every minimum FVS, every F-edge
  prescribed as the extra edge): all connected bipartite graphs with n ≤ 12 (n = 12: 212,229 graphs with tau ≥ 1, 1,569,622 pairs (G,T),
  14,038,654 K1-instances, 11,223,582 KE-instances); all 40 H1-domain graphs at n = 14 (1,020 pairs); all 4,224 graphs of
  `code/h1dom_n16_grown.g6` (126,592 pairs, 1,540,943 K1-instances); all 7,508 graphs of `code/h1dom_n18_grown_from_sttight.g6`
  (211,032 pairs, 2,800,702 K1-instances).  [`konig_k1big.cpp`]
* Corollary L32: all connected bipartite graphs n ≤ 11, every minimum FVS. [`konig_l32.cpp`]
* FALSE variants (explicit counterexamples, `konig_var.cpp`, `konig_k1.cpp`):
  - inclusion-minimal (non-minimum) FVS: Claim K fails, already the forest version fails (K_{2,3} = `DFw`, T = two vertices of the 3-side).
  - "T is a minimum FVS of G + clique on T" (pairwise hypothesis): same counterexample.
  - two prescribed non-interior vertices on the same side (K2): fails, e.g. `EEz_`, T = {0,2}, u,v = 4,5.
  - prescribed vertex of degree 0 (K1z): fails.
  - non-bipartite analogue with no L-edge inside T and |E(L)| ≥ 2 tau − oct + 1: fails for every minimum FVS on K_6 (`E~~w`) and on 16 connected
    graphs with n = 8 (`konig_nonbip.cpp`, all connected graphs n ≤ 8); the ban on T–T edges is what breaks, not the saturation.
