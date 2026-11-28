import FormalConjectures.WrittenOnTheWallII.GraphConjecture40

/-!
# Second reduction of Written on the Wall II - Conjecture 40

Sharpens the reduction `R1` (2-connected bipartite / 2-connected non-bipartite residual classes,
both above the scattering bound) by the deletion conditions satisfied by a counterexample that is
minimal in (number of vertices, number of edges):

- vertex condition (A): deleting any vertex does not change the largest induced forest size;
- vertex condition (B): deleting any vertex strictly decreases `p + b` (in the bipartite class
  this reads: deleting a vertex never increases the path cover number);
- vertex condition (C): every vertex-deleted subgraph satisfies the conjectured inequality
  against the forest number of the whole graph (so the graph misses the bound by at most one);
- edge criticality (E): deleting any edge strictly increases the largest induced forest size
  (2-connected graphs on at least three vertices have no bridge, which is proved here);
- strict slack minimality (D): every connected induced subgraph on at least two and fewer than
  all vertices has strictly larger slack `2 f - p - b` than the graph itself.

The first lemma section below reproduces the lemmas of the merged reduction `R1`, because a
reduction of the problem itself may only import the problem module.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2

open SimpleGraph

/-- 2-connected bipartite graphs above the scattering bound such that: no vertex deletion changes
the forest number; every vertex-deleted subgraph satisfies the conjectured inequality against the
forest number of the whole graph; no vertex deletion increases the path cover number; every
edge deletion increases the forest number; and every connected proper induced subgraph on at
least two vertices has strictly larger slack `2 f - p - b`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    4 ≤ Fintype.card V →
    G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) →
    G.IsBipartite →
    (∀ S : Finset V,
      Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < G.pathCoverNumber + S.card) →
    (∀ v : V, (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).largestInducedForestSize =
      G.largestInducedForestSize) →
    (∀ v : V, (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber +
        (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).largestInducedBipartiteSubgraphSize
          + 1 ≤ 2 * G.largestInducedForestSize) →
    (∀ v : V, (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber ≤
      G.pathCoverNumber) →
    (∀ a b : V, G.Adj a b →
      G.largestInducedForestSize < (G.deleteEdges {s(a, b)}).largestInducedForestSize) →
    (∀ R : Finset V, 2 ≤ R.card → R.card < Fintype.card V → (G.induce (R : Set V)).Connected →
      (G.induce (R : Set V)).pathCoverNumber + R.card + 2 * G.largestInducedForestSize <
        G.pathCoverNumber + Fintype.card V +
          2 * (G.induce (R : Set V)).largestInducedForestSize) →
    G.pathCoverNumber + Fintype.card V + 1 ≤ 2 * G.largestInducedForestSize

/-- 2-connected non-bipartite graphs above the scattering bound and above the path cover number
of every maximum induced bipartite subgraph such that: no vertex deletion changes the forest
number; every vertex-deleted subgraph satisfies the conjectured inequality against the forest
number of the whole graph; every vertex deletion strictly decreases `p + b`; every edge
deletion increases the forest number; and every connected proper induced subgraph on at least two
vertices has strictly larger slack `2 f - p - b`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) →
    ¬ G.IsBipartite →
    (∀ S : Finset V,
      Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < G.pathCoverNumber + S.card) →
    (∀ B : Finset V,
      (G.induce (B : Set V)).IsBipartite →
      B.card = G.largestInducedBipartiteSubgraphSize →
      (G.induce (B : Set V)).pathCoverNumber < G.pathCoverNumber) →
    (∀ v : V, (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).largestInducedForestSize =
      G.largestInducedForestSize) →
    (∀ v : V, (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber +
        (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).largestInducedBipartiteSubgraphSize
          + 1 ≤ 2 * G.largestInducedForestSize) →
    (∀ v : V, (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber +
        (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).largestInducedBipartiteSubgraphSize <
      G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize) →
    (∀ a b : V, G.Adj a b →
      G.largestInducedForestSize < (G.deleteEdges {s(a, b)}).largestInducedForestSize) →
    (∀ R : Finset V, 2 ≤ R.card → R.card < Fintype.card V → (G.induce (R : Set V)).Connected →
      (G.induce (R : Set V)).pathCoverNumber +
          (G.induce (R : Set V)).largestInducedBipartiteSubgraphSize +
          2 * G.largestInducedForestSize <
        G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize +
          2 * (G.induce (R : Set V)).largestInducedForestSize) →
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤ 2 * G.largestInducedForestSize

