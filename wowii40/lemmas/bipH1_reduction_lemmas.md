# Three induction reductions (edge, vertex, separator) — PROVED

OVERLAP NOTE (added after reading the other R1 files): Lemma A below is the same statement as T1 / Lemma D of
lemmas/deletion_reduction.md (found independently), and Lemma V is its corollary (A). What is NOT in the other
files: Lemma E (edge reduction, for all p; lemmas/p2_bipartite_counterexample_shape.md has it only for p = 2),
the resulting f-edge-criticality of a minimal counterexample, and the remark that all three lemmas survive
when f is replaced by the star-forest number st.

Author: R1 "bipartite-H1". Notation: G connected, n >= 2; p = path cover number, b = max induced
bipartite order, f = max induced forest order. C40(G) is the statement p(G)+b(G)+1 <= 2 f(G).
All three lemmas hold for arbitrary (not only bipartite) graphs, and each stays inside the class of
bipartite graphs. They are meant to be used inside a strong induction on (n, |E|) (lexicographic).

## Lemma E (edge reduction)
Let e be a non-bridge edge of G with f(G-e) = f(G). If C40(G-e) holds then C40(G) holds.

Proof. G-e is connected on the same vertex set. Every path cover of G-e is a path cover of G, so
p(G) <= p(G-e). If G[X] is bipartite then (G-e)[X] is bipartite, so b(G) <= b(G-e). Hence
p(G)+b(G)+1 <= p(G-e)+b(G-e)+1 <= 2 f(G-e) = 2 f(G). QED

Remark: always f(G) <= f(G-e) <= f(G)+1 (delete an endpoint of e from a forest of G-e).
So in a counterexample that is edge-minimal among counterexamples on n vertices, EVERY non-bridge
edge e is "f-critical": f(G-e) = f(G)+1, i.e. there is a set U_e of f+1 vertices containing both
ends of e such that G[U_e] has exactly one cycle and that cycle passes through e.

## Lemma V (vertex reduction)
Let n >= 3 and let v be a non-cut vertex with f(G-v) = f(G)-1 (i.e. v lies in every maximum induced
forest). If C40(G-v) holds then C40(G) holds.

Proof. G-v is connected with >= 2 vertices. p(G) <= p(G-v)+1 (add the path {v}); b(G) <= b(G-v)+1.
So p(G)+b(G)+1 <= p(G-v)+b(G-v)+3 <= 2 f(G-v)+2 = 2 f(G). QED

(The leaf reduction of R1 is a special case in spirit: a leaf lies in every maximum induced forest;
but a leaf's neighbour may be a cut vertex only, the leaf itself is never a cut vertex.)

## Lemma A (separator induction)
Let S be a nonempty proper vertex subset, C_1..C_c the components of G-S, and c' the number of
components with >= 2 vertices. Assume C40(C_i) for every nontrivial component. If
        p(G-S) + c' >= p(G) + |S| + 1
then C40(G) holds.

Proof. For a nontrivial component, 2 f(C_i) >= p(C_i)+b(C_i)+1; for a single vertex,
2 f = 2 = p + b. The union of induced forests of distinct components of G-S is an induced forest
of G (there are no edges between components), so f(G) >= sum_i f(C_i). An induced bipartite
subgraph of G meets each C_i in an induced bipartite subgraph, so b(G) <= |S| + sum_i b(C_i).
And p(G-S) = sum_i p(C_i). Therefore
  2 f(G) >= sum_i (p(C_i)+b(C_i)) + c' >= p(G-S) + b(G) - |S| + c' >= p(G) + b(G) + 1. QED

Remarks.
* Always p(G-S) <= p(G)+|S| (deleting a vertex from a path cover adds at most one path), so the
  hypothesis says: S is within c'-1 of being tight for p(G) >= p(G-S)-|S|.
* It generalises the scattering lemma of R1 (which is the case where one only uses p(C_i) >= 1).
* S = {v}, v non-cut: the hypothesis is p(G-v) = p(G)+1.
* The same three lemmas hold verbatim with f replaced by st = max order of an induced STAR forest
  (every component a star K_{1,k}, k >= 0), restricted to bipartite G with b = n: st(G-e) >= st(G),
  st(G) >= sum st(C_i), and st(G-v) >= st(G)-1.

## Corollary (shape of a minimal counterexample)
Let G be a counterexample with n minimal and then |E| minimal. Then G is 2-connected with p > sc
(by R1), and
 (1) f(G-e) = f(G)+1 for every edge e (2-connected => no bridges);
 (2) f(G-v) = f(G) for every vertex v (every vertex is missed by some maximum induced forest;
     equivalently every vertex lies in a minimum feedback vertex set);
 (3) p(G-S) + c'(G-S) <= p(G) + |S| for every nonempty proper S; in particular
     p(G-v) <= p(G) for every v;
 (4) p(G)+b(G)+1-2f(G) is 1 or 2 (apply C40 to G-e: 2f+2 = 2f(G-e) >= p(G-e)+b(G-e)+1 >= p+b+1).

## Tested
Implementation: code/irred.cpp (flags a,b,c,d = Lemma E, Lemma V, Lemma A, scattering).
Since C40 itself is verified exhaustively on the same ranges (all connected graphs n<=9 by irred's
slack output and all connected bipartite graphs n<=13 by code/bip1.cpp), the lemmas are consistent
with all data; they are proved above, not merely tested.
