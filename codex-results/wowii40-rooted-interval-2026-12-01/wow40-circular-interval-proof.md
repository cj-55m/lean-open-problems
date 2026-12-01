# Rooted P1 for circular intervals

Let B be a finite cyclically ordered set. Let (A_t) be a finite indexed family of circular intervals, with repetitions allowed. Suppose HP holds: for every S ⊆ B, at most |S| indices t satisfy |A_t − S| ≤ 1. Then for every v ∈ B one can choose a pair e_t ⊆ A_t for each index so that the pairs form a linear forest and v has degree at most one.

A circular gap is a labeled edge between cyclically consecutive vertices. For a two-vertex circle its two gaps are parallel but retain distinct labels. An arc contains the gaps along its consecutive run. A full arc contains every gap. If points are deleted, label each surviving gap by the original segment that it replaces. An arc makes a surviving gap available precisely when it contains every gap of the original segment. For at least two surviving points, the arc's surviving vertices are connected by its available gaps whenever its restriction is nonempty. Indeed, traverse the original arc starting at its first vertex and list the surviving vertices encountered. Each successive pair in this list defines an available gap. A full arc permits all gaps.

## Two consequences of HP

HP implies the union inequality LC: every nonempty index subfamily J satisfies |N(J)| ≥ |J|+1, for N(J)=⋃_{t∈J} A_t. HP on the empty set first excludes sets of size at most one. HP on N(J) with any one vertex removed gives LC.

When the full family has k=|B|−1 indices, HP also gives pair coverage. For distinct r,s ∈ B, HP on B−{r,s} counts at most k−1 indices. Some arc must contain both r and s.

## Matching circular gaps under LC

On a ground set W with at least two points, suppose each nonempty arc restriction is connected via its available gaps. If the restrictions satisfy LC, then the indices can be matched injectively to their available gaps. For any index group, partition its arcs into components of the intersection graph on their restricted vertex sets. The union of the available-gap graphs in each component is connected, hence has at least |union|−1 gaps. LC makes this at least the component's number of indices, and the components have disjoint gap sets. Hall's theorem gives the matching. The matched gaps form a proper subset of the circle's gaps, since LC on the full family bounds its size by |W|−1. They therefore yield a linear forest, including for |W|=2 where at most one parallel gap is used. On |W|≤1, LC permits only the empty family.

## Rooted construction

The empty family is immediate. Call a nonempty group J tight if |N(J)|=|J|+1. Every tight group has a connected interval intersection graph, since LC summed across distinct intersection components would otherwise give |N(J)|≥|J|+2. Its union is a circular interval. If this union is proper in the ground circle, the arcs of J are ordinary intervals in the order of that run.

If v is in no tight union, delete v. LC survives, so the circular gap construction gives a forest, with v restored as an isolated vertex.

Otherwise choose a maximal tight group J containing v in U=N(J). If J is proper, every nonempty group K of outside indices satisfies |N(K)−U|≥|K|+1. LC on J∪K gives |K| as the lower bound, and equality would contradict maximality. The proper run U supports a rooted spanning path by the linear-interval HP theorem. The complement supports an unrooted linear forest by circular gap matching. The two vertex-disjoint forests give the claim.

It remains to handle the case when the full family is tight and contains v in its union. Restrict B to that union. This retains HP and the circular interval property, and gives k=|B|−1.

Choose a maximal proper nonempty tight group J whose union U contains v, if one exists. U is a proper run. The linear rooted HP theorem gives a spanning path on U starting at v, and let r be the other endpoint. If no such group exists, take J=∅, U={v}, and r=v. Set W=B−U and let m be the number of outside indices. We have |W|=m. For any nonempty proper group K of outside indices, |N(K)−U|≥|K|+1. For nonempty J this follows from LC on J∪K and maximality among proper tight groups. For empty J, a violation would require K to be tight with v in its union, contrary to the choice of J.

If |W|=1, pair coverage gives an outside arc containing r and the sole point of W, which joins the paths. Otherwise use the compressed circular gaps of W. Exactly one gap spans the deleted run U, and each proper outside family satisfies the gap form of Hall by the preceding inequality.

* If all m gaps occur among outside arcs, Hall also holds for the full outside family, giving a perfect matching. Remove the arc t matched to the gap across U. That arc contains all of U and both endpoints of the gap. The remaining matched gaps form a spanning path of W with those endpoints. Join r to either endpoint using t.
* If a gap does not occur, let s be one of its endpoints. By pair coverage some arc t contains r and s, and t is outside J. The remaining m−1 outside arcs satisfy LC and have a gap matching. Its m−1 gaps form a spanning path in W omitting the unavailable gap, with s as an endpoint. Join r to s using t.

In each case the resulting path on the tight full union starts at v. If the inner path was a singleton, the joining edge gives degree one at v.

This proof uses the linear rooted theorem from wow40-interval-proof.md. The cyclic extension is a written proof candidate pending independent review and formalization.

## Consequence and finite check

The same P1 reduction as for the linear case now applies when both sides of the bipartite graph admit cyclic orders in which all neighbor sets are circular intervals. Deleting or restricting vertices preserves the circular-interval property. The reduction also applies when only the required one-sided neighborhoods of a particular minimum feedback vertex set have the circular-interval property.

Direct backtracking in wow40_circular_interval_check.cpp passed on 5,393,374 circular interval multisets on two through seven points. Of these, 2,034,680 satisfied HP, giving 14,187,904 prescribed-root cases checked. Sizes above |B|−1 are excluded by LC.
