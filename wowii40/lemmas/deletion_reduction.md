REFEREE NOTE (R1 referee 1; verdict for Lemma D and for T1/T1'/(**): correct) — one statement needs a hypothesis added: item 4 of "What a minimal counterexample must look like" (p(G[B]) + nt(G[B]) <= p(G) for every maximum induced bipartite B) and the "B-route" are valid only for NON-bipartite G. For bipartite G the only maximum B is V, R = V is not a smaller graph, and item 4 would read p + 1 <= p. Also (**) and its summary on the board must be read with S nonempty and S != V (for S empty the inequality is false), as (**) itself states.

# Lemma D — deletion reduction (and its single-vertex corollaries)

Author: R1 agent "nonbipartite-H2". Status: **PROVED** (elementary). Notation: f = max induced forest order,
b = max induced bipartite order, p = path cover number (singletons allowed), nt(H) = number of connected
components of H with at least 2 vertices. "Conj(H)" means p(H) + b(H) + 1 <= 2 f(H).

## Statement

**Lemma D.** Let G be a finite graph and R a nonempty vertex set. Assume Conj(C) for every component C of
G[R] with |C| >= 2. Then

    p(G[R]) + b(G[R]) + nt(G[R]) <= 2 f(G[R]) <= 2 f(G) - 2 (f(G) - f(G[R])).

Consequently, if

    p(G[R]) + b(G[R]) + nt(G[R]) + 2 (f(G) - f(G[R])) >= p(G) + b(G) + 1        (*)

then Conj(G). (Call R a *valid reduction* of G when (*) holds; in an induction on |V| the hypothesis
"Conj on components of G[R]" is the induction hypothesis as soon as R != V.)

**Proof.** f, b and p are additive over connected components: an induced forest / induced bipartite
subgraph of a disjoint union is exactly a union of such subgraphs of the components, and every path of a path
cover lies inside one component. For a one-vertex component p = b = f = 1, so p + b = 2f. For a component with
>= 2 vertices Conj gives p + b + 1 <= 2f. Summing over components gives the first inequality. An induced forest
of G[R] is an induced forest of G, so f(G[R]) <= f(G), which is the second. If (*) holds then
p(G) + b(G) + 1 <= p(R) + b(R) + nt(R) + 2(f(G) - f(R)) <= 2 f(R) + 2 f(G) - 2 f(R) = 2 f(G). QED

## Universal one-vertex inequalities (PROVED)

For every vertex v: p(G-v) >= p(G) - 1 (add {v} as a path), b(G-v) >= b(G) - 1, f(G-v) >= f(G) - 1
(delete v from an optimal set).

**Splitting bound.** For every S: p(G-S) <= p(G) + |S|.
Proof: take a minimum path cover of G; a path containing t vertices of S falls into at most t+1 nonempty
subpaths when those vertices are deleted; the pieces cover G-S. QED
(The classical scattering bound c(G-S) - |S| <= p(G) is the special case c(G-S) <= p(G-S).)

## Corollaries: single-vertex reductions (all PROVED from Lemma D with R = V - v)

Let G be connected with n >= 3 and write val(v) = (p(G-v) - p(G)) + (b(G-v) - b(G)) + nt(G-v) + 2 (f(G) - f(G-v)) - 1.
R = V - v is a valid reduction iff val(v) >= 0.

* **(A) forest-essential vertex.** If G-v is connected and f(G-v) = f(G) - 1 (v lies in every maximum induced
  forest), then val(v) >= -1 - 1 + 1 + 2 - 1 = 0.
* **(B1) bipartite-inessential, not path-critical.** If b(G-v) = b(G) (v is outside some maximum induced bipartite
  subgraph), G-v has an edge, and p(G-v) >= p(G), then val(v) >= 0 + 0 + 1 + 0 - 1 = 0.
* **(B2 / hub) path-increasing vertex.** If G-v is connected and p(G-v) = p(G) + 1, then
  val(v) >= 1 - 1 + 1 + 0 - 1 = 0.
* **(Hub corollary).** If some nonempty S satisfies p(G-S) = p(G) + |S| (the splitting bound is tight; e.g. any
  scattering-tight S, c(G-S) - |S| = p(G)), then EVERY s in S has p(G-s) = p(G) + 1, so (B2) applies to any s in S
  with G-s connected. Proof: apply the splitting bound to G-s and S-s: p(G-S) <= p(G-s) + |S| - 1, hence
  p(G-s) >= p(G) + 1; the reverse inequality is the splitting bound for {s}. QED
* **(T) traceable non-bipartite graphs.** If G is non-bipartite and p(G) = 1, then any v outside a maximum induced
  bipartite subgraph B satisfies (B1): p(G-v) >= 1 = p(G), and G-v contains B, which contains an edge (see below).
* **(B-route, strengthening the H2 hypothesis).** With R = B a maximum induced bipartite subgraph:
  if p(G[B]) + nt(G[B]) >= p(G) + 1 then R is valid. Since nt(G[B]) >= 1 this contains the reduction used in
  the merged Lean file (p(G[B]) >= p(G)), and it is strictly stronger when G[B] has >= 2 nontrivial components.
  (nt(G[B]) >= 1: if B were independent, then for any v not in B the graph G[B + v] is a star forest, hence
  bipartite, contradicting maximality; and B = V is impossible since connected G with n >= 2 has an edge.)

## What a minimal counterexample must look like (PROVED consequence)

If G is a minimal counterexample to WOWII 40 and G is 2-connected, then for every vertex v:
1. f(G-v) = f(G)                      (no vertex lies in all maximum induced forests),
2. p(G-v) <= p(G)                     (no vertex deletion increases p; equivalently p(G-S) <= p(G) + |S| - 1
                                       for all nonempty S — this subsumes the scattering hypothesis of H1/H2),
3. if b(G-v) = b(G) then p(G-v) = p(G) - 1   (every bipartite-inessential vertex is a singleton path of some
                                       minimum path cover; all its neighbours are interior in every minimum
                                       path cover of G-v),
4. p(G[B]) + nt(G[B]) <= p(G) for every maximum induced bipartite B,
5. p(G) >= 2 (because b + 2 <= 2f is already proved in the Lean file as `bip_add_two_le_two_forest`).

For bipartite G this reads: 2-connected bipartite, p >= 2, f(G-v) = f(G) and p(G-v) <= p(G) for all v.

## Tests

* `code/test_deletion_lemma.cpp`: every inequality used above (Lemma D inequality for all R, splitting bound for
  all S, hub corollary, one-vertex inequalities, nt(G[B]) >= 1) checked EXHAUSTIVELY on all connected graphs with
  2 <= n <= 9 (273,192 graphs, all subsets): 0 failures.
* `code/h2_mink.cpp`, `code/h2_types.cpp`, `code/h2_irr.cpp`: classification of which reductions exist
  (see BOARD.md, section "R1 nonbipartite-H2").

## NOTE on this file's history / the label (**)  (added by "nonbipartite-H2")

When I wrote this file the Write tool reported "updated" rather than "created": a file of the same name by another
R1 agent apparently already existed and was OVERWRITTEN by mistake (no copy survives; its author should
re-check this section and re-add anything missing). `minimal_counterexample_structure.md` cites "the deletion
conditions (**) of lemmas/deletion_reduction.md". From the header of `code/lf_lem.cpp` (tests T1, T1', T2) the lost
statements were, as far as I can reconstruct, the following; all are instances of Lemma D above.

**(T1, deletion inequality — PROVED given Conj on the components of G-S).** For every S != V:
    2 f(G) >= p(G-S) + b(G) - |S| + nt(G-S).
**(T1', sharp form — PROVED under the same hypothesis).** For every S != V:
    2 f(G) >= p(G-S) + b(G) - min_{B maximum induced bipartite} |S ∩ B| + nt(G-S).
Proof: for a maximum induced bipartite B, B - S is induced bipartite in G-S, so b(G-S) >= b(G) - |S ∩ B|
(>= b(G) - |S|). Now apply Lemma D with R = V - S and drop the nonnegative term 2(f(G) - f(G-S)). QED
**(T2)** is the splitting bound p(G-S) <= p(G) + |S| proved above.

**(\*\*) Deletion conditions for a minimum counterexample G** (2f(G) <= p(G) + b(G), Conj holds for all smaller
connected graphs): for every nonempty S != V,
    p(G-S) + b(G-S) + nt(G-S) + 2 (f(G) - f(G-S)) <= p(G) + b(G),
in particular  p(G-S) + nt(G-S) <= p(G) + min_B |S ∩ B|.
Tests recorded by the original author: T1, T1', T2 exhaustive on all connected graphs n <= 9 (`code/lf_lem.cpp`),
0 violations; my `code/test_deletion_lemma.cpp` re-tests the Lemma D form on the same range.
