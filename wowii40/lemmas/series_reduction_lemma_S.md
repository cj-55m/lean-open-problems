REFEREE NOTE (R2 referee 1): correct — (S1)-(S5) and the first sentence of the Corollary ("a minimal counterexample contains no such pair x, y") are proved. The paraphrase after the colon is NOT accurate: a thread can survive whenever its two attachment vertices COINCIDE or are adjacent, e.g. a 3-vertex thread x-y-z with a ~ x and a ~ z (a 4-cycle hanging at a: pair (x,y) has other neighbours a, z with az an edge; pair (y,z) has x, a with xa an edge), or a triangle a-x-y (a = b). Use only "no pair x, y with a != b and ab not an edge".

# Lemma S — series (ear) reduction: two adjacent degree-2 vertices can be suppressed, with one unit to spare

Author: R2 agent "lean-R2" (2026-11-27). Status: **PROVED** (elementary, full proof below) and **TESTED exhaustively**
on all connected graphs with n <= 9 (code/r2lean/series.cpp: 6,297 configurations in 5,096 of the 261,080 graphs at
n = 9, plus n = 5..8; 0 violations of any of the four claims) and on 294 bipartite graphs with n = 18.
NOT formalised in Lean (needs path/cycle surgery on walks; see "Lean" below).

Notation: p = path cover number, b = max induced bipartite order, f = max induced forest order,
Conj(H): p(H) + b(H) + 1 <= 2 f(H); slack(H) = 2f(H) - p(H) - b(H) - 1.

## Statement
Let G be a connected graph and x, y adjacent vertices with deg x = deg y = 2; let a be the other neighbour of x and
b the other neighbour of y. Assume a != b and ab is not an edge. Let G' = (G - {x, y}) + ab (the path a-x-y-b is
replaced by the edge ab). Then
 (S1) G' is a connected simple graph on n - 2 >= 2 vertices; G' is bipartite if G is;
 (S2) p(G) <= p(G') + 1;
 (S3) b(G) <= b(G') + 2;
 (S4) f(G) >= f(G') + 2;
 (S5) slack(G) >= slack(G') + 1. In particular Conj(G') implies Conj(G) (with strict inequality p + b + 2 <= 2f).
Corollary. A counterexample to Conjecture 40 with the fewest vertices contains no such pair x, y: every maximal
path of degree-2 vertices ("thread") has at most one vertex, except possibly a thread x-y whose two attachment
vertices are adjacent (a 4-cycle a-x-y-b glued along the edge ab). The same holds for a minimal counterexample
inside the class of bipartite graphs, because G' stays bipartite.

## Proof
(S1) a, b are not in {x, y} (a = y would give deg-2 vertex x a double edge; a != b by assumption), so G' has n - 2 >= 2
vertices and is simple because ab is not an edge of G. Let u, v be vertices of G' and P a u-v path in G. If P meets
{x, y} then, since u, v are not in {x, y} and x, y have degree 2, P contains a, x, y, b consecutively (in this or the
reverse order); replacing that segment by the edge ab gives a u-v walk in G'. If G has a proper 2-colouring, the
path a-x-y-b has odd length, so a and b get different colours and the colouring restricted to G' is proper.
(S2) Take a minimum path cover of G'. If one of its paths uses the edge ab, replace that edge by a-x-y-b: this is a
path of G (x, y are new vertices) and we get a cover of G with p(G') paths. Otherwise every path of the cover is a
path of G - {x, y}; add the path x-y.
(S3) Let B be a maximum induced bipartite set of G with a proper 2-colouring c of G[B], and B0 = B \ {x, y}.
 * x, y in B and a, b in B: c(a) != c(x) != c(y) != c(b) gives c(a) != c(b), so c is proper on G'[B0]; |B0| = b - 2.
 * x, y in B and not both a, b in B: G'[B0] = G[B0]; |B0| = b - 2.
 * at most one of x, y in B: |B0| >= b - 1. If not both a, b in B0 then G'[B0] = G[B0]; otherwise
   G'[B0 \ {a}] = G[B0 \ {a}] is bipartite of order >= b - 2.
(S4) Let F' be a maximum induced forest of G' and F = F' + x + y. Suppose G[F] contains a cycle C. G[F'] is a
subgraph of G'[F'], which is acyclic, so C meets {x, y}; as x, y have degree 2, C contains a, x, y, b consecutively,
so a, b are in F', and the rest of C is an a-b path Q in G[F'] of length >= 2 (ab is not an edge of G). Then Q + ab
is a cycle of G'[F'], a contradiction. So f(G) >= |F| = f(G') + 2.
(S5) 2f(G) - p(G) - b(G) - 1 >= 2f(G') + 4 - (p(G') + 1) - (b(G') + 2) - 1 = slack(G') + 1.   QED

## Why it matters here
* Every member of the R2.H1 residual class found so far (294 labelled 18-vertex graphs, code/r2lean/
  r2h1_members_n18_labelled.g6, and all 383+ f-edge-critical bipartite 2-connected graphs with p > sc found by
  descent) contains a Lemma-S configuration. So "R2 + S-free" has no known member (TESTED on a sample that is biased:
  the n = 18 start graphs were grown from smaller domain graphs).
* S-freeness alone is not rare: of the 6,974 f-edge-critical 2-connected bipartite graphs with p >= 2 on 14 vertices,
  5,840 are S-free (all of them have p = sc, so they are outside the residual class for a different reason).

## Lean
Formalising needs G' on the subtype `{v // v ∉ {x, y}}` as `G.induce _ ⊔ fromEdgeSet {s(a, b)}` and three surgeries:
(S2) splitting a path of G' at the dart (a, b) and re-gluing with a-x-y-b; (S4) the cycle argument (most conveniently
via `IsAcyclic` <-> "every edge is a bridge" or via path uniqueness); (S3) is a pure colouring argument and is easy.
Estimated 600-1000 lines; not attempted in round 2.

LEAN STATUS (R3 agent "lean-P1-reduction", 2026-11-27): Lemma S (S1)-(S5) is now formalised, sorry-free, for all graphs:
`ser_connected`, `ser_bip`, `ser_forest`, `ser_lift`, `ser_pathCover`, `ser_reduction` in
`lean/WrittenOnTheWallII.GraphConjecture40.conjecture40.R3.lean` (sources `lean/p1dev/partS{1,2,3}.lean`, about 760 lines).
The pair form of the corollary is a hypothesis of H2 there. See `lemmas/R3_lean_P1_reduction.md` item 9.
