# Interval P1 and the biconvex case of WOWII #40

## Statement

Let B be linearly ordered and let (A_t) be a finite indexed family of intervals in B. Repeated intervals are allowed. Assume HP: for every S ⊆ B, the number of t with |A_t − S| ≤ 1 is at most |S|.

For every prescribed v ∈ B, there is a pair e_t ⊆ A_t for every t such that these edges make a linear forest on B and v has degree at most 1.

## Proof

HP implies LC: |N(J)| ≥ |J| + 1 for every nonempty group J of indices, where N(J) = ⋃_{t∈J} A_t. In fact, for any x ∈ N(J), apply HP to N(J) − {x}; every index in J contributes. HP at the empty set already excludes intervals of size at most 1, so N(J) is nonempty.

First, LC alone guarantees an unrooted linear forest when the A_t are intervals. Form a bipartite incidence graph from indices to gaps between consecutive elements of B. Join t to each gap contained in A_t. For a subfamily J, partition it into components of the interval intersection graph. Each component has an interval union U, and its intervals collectively contain all |U| − 1 internal gaps of U. LC says this is at least the number of indices in that component. Different components have disjoint vertex unions and gap sets. Hall's theorem therefore assigns distinct gaps to every t. Those gaps are edges of the path on B, giving a linear forest.

Prove the rooted claim by induction on the number of indices. The empty family is immediate.

* If v is in no LC-tight union N(J), delete v. Every nonempty group still satisfies LC, because it either loses no vertex or had at least one unit of slack. The intervals remain intervals on the induced order. Use the unrooted construction and restore v as an isolated vertex.
* Otherwise, choose an inclusion-maximal nonempty tight J with v ∈ U = N(J) and |U| = |J| + 1. If J is proper, each nonempty K outside J satisfies |N(K) − U| ≥ |K| + 1. Indeed, LC applied to J ∪ K gives at least |K| after subtracting |U|, and equality would contradict maximality. The outside intervals restricted to B − U therefore satisfy LC. Use the unrooted construction there, and induction on J inside U. The two forests are disjoint. HP for J on U follows by restricting to a subfamily.
* If J contains every index, write k = |J|, so |U| = k + 1. Apply HP to U minus its least and greatest points. At most k − 1 indices can have at most one point outside that set. Some interval therefore contains both extremes, hence all of U. Remove that interval and use induction on the remaining family, still on U. The resulting forest has k − 1 edges on k + 1 vertices and thus has two components. Join endpoints from different components using a pair from the removed universal interval. If a component containing v has at least two vertices, choose its other endpoint. If it is a singleton, using v gives degree 1.

## Consequence

In the existing [P1 reduction](https://github.com/cj-55m/lean-open-problems/blob/e6433c36f0130dd2a0c8bc85f6871c5231edd895/wowii40/lemmas/konig_pure_form.md), the one-sided neighborhoods of a minimum feedback vertex set satisfy HP. In a biconvex bipartite graph both sides admit orders in which every neighbor set is an interval. Deleting vertices and restricting the orders preserves intervals. Thus interval P1 gives WOWII #40 for every connected biconvex bipartite graph with at least two vertices. It also applies when some minimum feedback vertex set has consecutive-ones neighborhoods on both sides even if the whole graph lacks a biconvex order.

The accompanying direct backtracking check enumerates 312,611 multisets of intervals on up to seven points and tests 390,834 prescribed endpoints for the HP cases. It is a finite cross-check of the argument. This proof is written, with literature priority and Lean formalization still open.
