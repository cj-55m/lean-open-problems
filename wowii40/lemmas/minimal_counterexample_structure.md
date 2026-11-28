# Lemma (structure of a minimal counterexample: misses by exactly one, nothing is forest-essential, parity ⇒ hypo-path-cover)

Status: PROVED (elementary; uses only C(G−v) for the smaller graph G−v, p(G−v) >= p(G) − 1, b(G−v) >= b(G) − 1,
f(G−v) <= f(G)). Not directly machine-testable (it is a statement about counterexamples, and none exists for
n <= 10); the ingredient inequalities are the tested T1/T2 of code/lf_lem.cpp (all connected graphs n <= 9).

Setting. C(H): p(H) + b(H) + 1 <= 2f(H). Let G be a counterexample to the conjecture with the fewest vertices.
By the leaf and cut-vertex reductions already formalised in the R1 Lean file, G is 2-connected, n >= 3, so G−v is
connected with >= 2 vertices and C(G−v) holds for every vertex v.

## Statement
For every vertex v of G:
 (i)   2 f(G) = 2⌊(p + b)/2⌋, i.e. f(G) is exactly ONE less than the conjectured bound ⌈(p + b + 1)/2⌉;
 (ii)  f(G−v) = f(G)   (every vertex is avoided by some maximum induced forest; equivalently every vertex lies
       in some minimum feedback vertex set);
 (iii) p(G−v) + b(G−v) <= p(G) + b(G) − 1; hence p(G−v) <= p(G), and p(G−v) = p(G) − 1 whenever v is missed by
       some maximum induced bipartite set;
 (iv)  if p(G) + b(G) is odd, then p(G−v) = p(G) − 1 AND b(G−v) = b(G) − 1 for every v. In particular G is
       bipartite (b = n), and every vertex is a one-vertex path of some minimum path cover of G
       ("hypo-path-coverable": for p = 2 this says G is hypotraceable);
 (v)   consequently a NON-bipartite minimal counterexample has p + b even and 2f = p + b.

## Proof
G violates C, so 2f(G) <= p + b (write p, b, f for G). Fix v. Putting v back as a one-vertex path gives
p(G−v) >= p − 1, and deleting v from a maximum bipartite set gives b(G−v) >= b − 1. By C(G−v) and
f(G) >= f(G−v):
        2f(G) >= 2f(G−v) >= p(G−v) + b(G−v) + 1 >= p + b − 1.                       (★)
So p + b − 1 <= 2f(G) <= p + b; as 2f(G) is even this is (i). The middle of (★) gives
p(G−v) + b(G−v) + 1 <= 2f(G) <= p + b, which is (iii) (use b(G−v) >= b − 1 for the first consequence and
b(G−v) = b when v is outside a maximum bipartite set for the second).
(ii): by (★), p + b − 1 <= 2f(G−v) <= 2f(G). Explicitly: if p + b is even then 2f(G−v) >= p + b − 1 forces
2f(G−v) >= p + b = 2f(G); if p + b is odd then 2f(G) = p + b − 1 <= 2f(G−v). Either way f(G−v) = f(G).
(iv): if p + b is odd then 2f(G) = p + b − 1, so all inequalities in (★) are equalities:
p(G−v) + b(G−v) = p + b − 2, and since each term can drop by at most one, both drop. b(G−v) = b − 1 for every v
means every vertex lies in every maximum induced bipartite set, so that set is V. p(G−v) = p − 1 means a minimum
cover of G−v plus {v} is a minimum cover of G.  (v) is the contrapositive of (iv).   ∎

## Why it matters
* The conjecture is equivalent to: there is no 2-connected graph G with f(G−v) = f(G) for all v and
  2f(G) = 2⌊(p+b)/2⌋ (plus (iii)/(iv) and the deletion conditions (**) of lemmas/deletion_reduction.md).
* H1 splits by parity. n + p odd: G is a 2-connected bipartite graph in which EVERY vertex deletion lowers the
  path cover number (p(G−v) = p − 1 for all v) and 2f = n + p − 1. n + p even: 2f = n + p and every G−v with
  p(G−v) = p is itself tight for the conjecture.
* (ii) is a Gallai-lemma-type hypothesis ("no vertex is essential for f"); a structure theorem for such
  graphs (the analogue of "ν(G−v) = ν(G) ∀v ⇒ factor-critical") would be the natural next tool.
