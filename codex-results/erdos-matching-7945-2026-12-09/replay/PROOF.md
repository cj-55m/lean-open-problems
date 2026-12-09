# Four-uniform matching at the \(s=5\) crossover

**The 7,945-edge case is settled.** Let \(F\subseteq\binom{[25]}4\) have matching number at most five and support of size at least 24. Then \(|F|\le 7,945\). Equality holds precisely when \(F\) consists of all quadruples on a 22-set \(C\), together with every quadruple that uses one vertex outside \(C\) and a triple in \(C\) through a fixed center. In particular, a family with at least 803 holes on every 22-set has at most **7,944** edges. The shifted certificate actually excludes equality as soon as every 22-set has at least one hole.

The proof uses three integer partition refutations and a separate integer check for the passage to arbitrary families. I screened the 50 matching jobs in the requested batch. Job 42 supplied the decisive search lead. I replayed it with a fixed set of partition constraints and checked the support and inverse-shift arguments. The workspace stayed read-only and nothing was published. · ·

## Analytic reduction for shifted families

Use one-based labels. A shifted family is a down-set in the coordinatewise order on increasing quadruples. In such a family, a \(b\)-matching can be lowered to a partition of \([4b]\) by replacing its vertices with their ranks in the matching union.

Suppose a shifted \(F\) has at least 7,945 edges, support at least 24, and \(\nu(F)\le5\). Support forces \((1,2,3,24)\). Deleting vertex 1 leaves at least \(7,945-\binom{24}{3}=5,921\) edges. The first finite check below rules out 5,782 edges in a shifted family on 24 vertices with matching number at most four. Thus \(F\) contains five disjoint edges avoiding 1, which can be lowered onto \([2,21]\). Among those five edges the largest \(j\)-th entry is at least \(5j+1\), since their first \(j\) entries occupy \(5j\) distinct labels. Lowering the respective edges forces
\[
(6,7,8,9),\qquad (2,11,12,13),\qquad
(2,3,16,17),\qquad (2,3,4,21).
\]

Take the common-star template with core \([22]\) and center 1. An edge outside this template either uses at least two vertices outside the core, forcing \((1,2,23,24)\), or uses one exterior vertex and omits 1, forcing \((2,3,4,23)\). The two 25-vertex checks below exclude these cases with the five required edges above. Hence \(F\) lies in the template. The template has \(\binom{22}{4}+3\binom{21}{2}=7,945\) edges and contains a five-matching in the core. A matching with an exterior edge has at most one such edge, leaving at most 19 core vertices for its other blocks. This gives the claimed matching cap and equality.

## Replayed finite calculations

Each row is an actual partition of \([4b]\) into \(b\) quadruples. The search starts by excluding the upper closure of \((b,2b,3b,4b)\), which dominates all blocks of the interleaved \(b\)-matching. At a search node, the pool contains every still-possible edge, and the required set consists of edges fixed present. Every partition wholly in the pool must lose a block. Omitting a block removes its entire upper closure. An omission that loses a required edge or leaves fewer than the quota is impossible. A sole eligible omission is forced. With several eligible omissions, branches enumerate the first omitted block by requiring earlier choices to be present in later branches. A node with no remaining row and no contradiction fails the certificate.

| Ground set | Forbidden matching size | Edge quota | Additional requirement at 25 vertices | Partition rows | Search calls |
|---|---:|---:|---|---:|---:|
| 24 | 5 | 5,782 | — | 10,612 | 6 |
| 25 | 6 | 7,945 | \((1,2,23,24)\) | 30,597 | 8,224 |
| 25 | 6 | 7,945 | \((2,3,4,23)\) | 30,598 | 9,764 |

The seed regenerates candidate rows. The checker verifies that each retained row is a partition, and the refutation uses only those verified constraints. The last branch uses one explicit additional partition extracted from the batch trace. There is no matching oracle or floating-point arithmetic in the replay.

## Passage to arbitrary families

**Support survives shifting at this quota.** An ordinary shift from \(j\) to \(i\) moves a sole \(j\)-extension of a triple to its \(i\)-extension. Shifting preserves size and cannot increase matching number. In a matching of the image, restore a moved edge to \(j\) if \(j\) is free. If \(j\) is occupied, that block’s \(i\)-extension was already present, so exchange the two endpoints.

Suppose a shift drops support from 24 to 23. On the 22 common vertices \(W\), the original endpoint links \(A,B\) are nonempty and disjoint, and there is no edge through both endpoints. Put \(b=|B|\le |A|\), let \(t\) count triples in neither link, and let \(M\) count core holes. Then \(t+M\le\binom{23}{4}-7,945=910\). If \(B\) is intersecting, fix \(U\in B\). Every partition of the 20 vertices of the shifted support outside \(U\) into five quadruples must hit a hole. A present block through the surviving endpoint would come from \(A\), allowing an all-present partition to lift and join the original edge through \(U\). Averaging gives at least \(\binom{20}{4}/5=969\) holes, a contradiction.

Otherwise fix disjoint \(U,V\in B\). Partition \(W\setminus U\) into a triple and four quadruples. Each partition charges a triple outside \(A\) or a core hole, since an all-present completion would extend the edge through \(U\) to a six-matching. Use profiles \((0;1,1,1,0)\) and \((1;1,1,0,0)\) for the numbers of vertices of \(V\) in the five blocks, with weights 560 and 630. Average over uniformly labelled partitions of each profile and the two orders of \(U,V\). The combined coefficient for a triple meeting neither anchor is at most \(560/\binom{16}{3}\). For one meeting an anchor it is at most \(630/(6\binom{16}{2})\). The corresponding quadruple coefficients are at most \((560+2\cdot630)/\binom{16}{4}\) and \((3\cdot560+2\cdot630)/(6\binom{16}{3})\). All four coefficients are at most one, and the two anchors are uncharged. Thus \(t+b-2+M\ge1190\), and \(b\ge282\).

Let \(N=1540\), \(u=N-t\), and \(E\) be the number of disjoint \(A,B\) pairs. The disjointness graph on triples of \(W\) has degree 969 and nonconstant adjacency eigenvalues \(-153,17,-1\). To derive them, let \(f_J(T)=\mathbf1_{J\subseteq T}\) and filter by the spans for \(|J|\le j\). Adjacency sends \(f_J\) to \(\binom{19-j}{3-j}\mathbf1_{J\cap T=\varnothing}\) for \(|J|=j\). Inclusion–exclusion gives the multiplier \((-1)^j\binom{19-j}{3-j}\) on the successive quotient. Apply the Laplacian to the function taking values \(1,-1,0\) on \(A,B\), and the unassigned triples. Its energy is \(4E\) plus the cut to the unassigned triples. The nonconstant Laplacian eigenvalues lie between 952 and 1122. Bounding that cut by either the degree sum or 1122 times the centered squared norm gives
\[
4NE\ \ge\ L:=952\bigl(Nu-(u-2b)^2\bigr)-\min(969Nt,1122tu).
\]

Every disjoint \(A,B\) pair requires at least 455 holes on its 16-vertex complement by partition averaging. For a fixed hole, partition its 18-vertex complement into six triples. If \(x\) belong to \(B\), the number of opposite-color pairs in the partition is at most \(x(6-x)\), and \(\mathbb E x\le 6b/816\). Concave interpolation on the integers, capped at \(x=3\), bounds the expected number of pairs by \(c/816\), where
\[
(q,a)=\operatorname{divmod}(\min(6b,2448),816),
\qquad
c=(816-a)q(6-q)+a(q+1)(5-q).
\]
Each fixed disjoint pair appears with probability \(30/(816\cdot455)\). Double counting pairs and holes now gives \(E\le Mc/30\), hence \(15L\le2N(910-t)c\). The integer loop below refutes this inequality at all 237,999 admissible points. The minimum violation is \(1,798,816,320\).

**Equality survives inverse shifting.** Use the criterion from job 35. For fixed shift endpoints, color each triple having exactly one extension in the image by its endpoint in the preimage. Two disjoint triples must agree in color if four image edges form a matching disjoint from both triples and both endpoints. Those four edges are unchanged by the shift. Opposite colors would give six disjoint preimage edges.

For the common-star template, endpoints of the same role have identical links away from the endpoints. For the other pairs, the forced agreements connect every transferable triple:

- **Center and ordinary core vertex.** Transferable triples use an exterior vertex and two ordinary core vertices. Any disjoint pair leaves 16 core vertices. Two triples have a common disjoint triple by choosing a fresh exterior vertex and a fresh core pair.
- **Ordinary core and exterior vertex.** The two types are ordinary core triples, and triples using another exterior vertex together with the center and one ordinary core vertex. Two disjoint triples of the first type leave 15 core vertices including the center. Use one exterior edge through the center and three core edges. A disjoint pair of different types leaves 16 core vertices. The first type is connected through common disjoint triples, and every triple of the second type has a disjoint neighbor of the first.
- **Center and exterior vertex.** The types are ordinary core triples, and triples using another exterior vertex with an ordinary core pair. A disjoint pair of different types leaves 16 core vertices. Every two triples of the first type have a common disjoint neighbor of the second, and every triple of the second type has a disjoint neighbor of the first.

Thus all colors agree, so each preimage is the template up to an endpoint exchange. Repeated nontrivial shifts terminate because they decrease the sum of all edge labels. The support check allows the shifted theorem to be applied at termination, and inverse rigidity gives the arbitrary-family equality statement.
