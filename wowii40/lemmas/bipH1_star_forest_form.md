# Star-forest strengthening (ST): proved in the scattering-tight regime, open (and parity-tight) in the H1 domain

Author: R1 "bipartite-H1". G connected bipartite, n >= 2. st(G) = maximum order of an induced STAR forest
(induced subgraph each of whose components is a star K_{1,k}, k >= 0; equivalently an induced forest with no
induced P_4). Clearly st <= f.

## Statement (ST)  — CONJECTURED in general
    2 st(G) >= n + p(G) + 1.
(ST) implies Conjecture 40 for bipartite graphs, hence H1.

## Lemma ST1 — PROVED: (ST) holds whenever p(G) <= sc(G) (the regime removed by R1's scattering lemma)
Let S satisfy c(G-S) - |S| >= p, components C_1..C_c of G-S, c' of them with >= 2 vertices.
Case c' >= 1. In a nontrivial component take its larger colour class plus one vertex of the other class: a star
plus isolated vertices, of order >= |C_i|/2 + 1. In a trivial component take the vertex. There are no edges
between different components of G-S, so the union is an induced star forest of order
>= (n - |S| + c + c')/2 >= (n - |S| + c + 1)/2 >= (n + p + 1)/2.
Case c' = 0. V-S is independent of order c = n-|S|, and S is nonempty (G has an edge). Add one x in S:
(V-S)+x is a star plus isolated vertices. c - |S| >= p gives n - |S| >= p + |S| >= p+1, so
2(n-|S|+1) >= (n-|S|) + (p+|S|) + 2 = n + p + 2. QED

## Lemma ST2 — PROVED: the reductions E, V, A of lemmas/bipH1_reduction_lemmas.md hold for (ST)
st(G-e) >= st(G) (deleting an edge from an induced star forest leaves an induced star forest on the same set),
st(G) >= st(G-v) and st(G) >= sum_i st(C_i) over the components of G-S. The three proofs go through verbatim with
b = n. Also st >= |U| + |A \ N_2(U)| for every U subset of B (Lemma X3).

## Lemma ST3 — PROVED: d <= 1
st >= max(|A|,|B|) + 1 (a class plus one vertex), so (ST) holds if p <= ||A|-|B|| + 1.

## Tested
* (ST) holds for ALL connected bipartite graphs with n <= 13 (exhaustive via geng -c -b; code/rain.cpp; n=13: 2,241,730
  graphs, 0 failures). By ST1 this range is entirely scattering-tight for 2-connected graphs, so it is NOT evidence
  in the H1 domain.
* H1 domain (2-connected, p = 2 > sc = 1): 44 graphs at n = 14 (code/h1dom_n14_union44.g6), 4,224 labelled graphs at
  n = 16 (code/h1dom_n16_grown.g6) and 7,508 at n = 18 (code/h1dom_n18_grown_from_sttight.g6): 0 failures, BUT the
  minimum of 2 st - (n+p+1) is 1 at every n = 14, 16, 18, the smallest value parity allows (st = 9, 10, 11), while
  the forest slack 2f - (n+p+1) stays >= 5. So (ST) has no room in the H1 domain: it is either the "right" tight
  statement there or it fails slightly beyond n = 18. Treat as CONJECTURED, fragile.
