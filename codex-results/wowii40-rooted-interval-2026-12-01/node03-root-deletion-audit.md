# WOWII #40 prescribed-root deletion strictness audit

The graph in the pool snapshot entry `wow-0-3` has 23 vertices and 28 edges. On Betelgeuse node03, an independent union-find verifier tested every vertex deletion set of cardinality at most three. It recovered `{t1,t2,t3}` as the unique minimum feedback vertex set.

| Cardinality | Candidates | Feedback vertex sets |
| ---: | ---: | ---: |
| 0 | 1 | 0 |
| 1 | 23 | 0 |
| 2 | 253 | 0 |
| 3 | 1771 | 1 |

The uniqueness also follows directly. If a feedback vertex set omits $k$ of the three $t_i$, it contains the other $3-k$ and needs $2k$ additional vertices to hit the two disjoint private remainders of each omitted vertex's 4-cycles. Deleting all three $t_i$ leaves six disjoint three-vertex paths and the edge $vc$.

The nonempty neighborhood family has three rows $\{v\}\cup D_i$, where the $D_i$ are pairwise disjoint sets of four private neighbors. The verifier checked HP on all 16,384 subsets of the full opposite color class, including the leaf $c$. Deleting $v$ permits the linear order $c,D_1,D_2,D_3$. In a cyclic order each row would contain a cyclic neighbor of $v$, but the three rows would need distinct neighbors and $v$ has only two. A nonsingleton saturated block with $k$ internal rows has $k+1$ vertices and must contain their union of size $1+4k$, which is impossible for $k\ge 1$. Singleton blocks retain the cyclic obstruction. The other neighborhood family is empty, so $vc$ qualifies as the forest edge in the graph reduction.

## A 17-vertex witness

Use $T=\{t_1,t_2,t_3\}$, vertices $v,c$, and four private vertices $a_i,b_i,d_i,e_i$ for each $i$. Include exactly the edges from the six 4-cycles $t_i,a_i,b_i,d_i,t_i$ and $t_i,v,c,e_i,t_i$. The latter three cycles share the edge $vc$. The graph is connected and bipartite, with $T$, $c$, and the $b_i$ on one side. Deleting $T$ leaves three disjoint paths $a_i,b_i,d_i$ and the star centered at $c$ with leaves $v,e_1,e_2,e_3$.

If a feedback vertex set omits $k\ge 1$ of the $t_i$, it must hit the private square of each omitted $t_i$ at a distinct vertex. The square through $vc$ for any omitted $t_i$ requires another vertex, because it meets none of those private remainders. Thus the feedback vertex set has at least $(3-k)+k+1=4$ vertices. This proves uniqueness of the minimum set $T$.

The neighborhood rows are $\{v\}\cup D_i$ with $D_i=\{a_i,d_i,e_i\}$. Each counted row in HP contributes at least two distinct private vertices to the tested subset. Ordering the three $D_i$ consecutively after deleting $v$ makes each restriction an interval, and $vc$ qualifies as the forest edge since the other family is empty. The same two-neighbor cyclic obstruction applies. A nonsingleton saturated block with $k$ internal rows requires $k+1$ vertices but must contain their union of size $1+3k$. Hence both previous graph criteria still fail.

On node03 the verifier checked all 834 deletion sets of size at most three, with counts $1,17,136,680$ and only $T$ yielding a forest. It also checked all 1,024 HP subsets and the post-deletion order.

## Optimality for three neighborhoods intersecting only at the root

Suppose $T$ consists of three vertices on the same side of a bipartite graph, is the unique minimum feedback vertex set, and the three neighborhoods in $F=G-T$ intersect pairwise exactly at $v$. Every $t\in T$ has at least four neighbors in $F$. Indeed, if it had at most three, every cycle of $F+t$ would use the path in $F$ between two of those neighbors. At least one pair lies in a common tree because otherwise $T-\{t\}$ would already be a feedback vertex set. If exactly one pair lies in a common tree, deleting either endpoint hits every cycle. If three neighbors lie in a common tree, their unique tree median lies on all three pairwise paths, so deleting it hits every cycle. In either case that deletion swaps one vertex for $t$, contradicting uniqueness.

The opposite side therefore has at least $1+3\cdot 3=10$ vertices. There are at least four vertices on the side of $T$ outside $T$. Deleting all such vertices leaves just the three stars on $T$ whose leaves overlap only at $v$, and any remaining isolates. This gives a feedback vertex set disjoint from $T$, so it must have size at least four. Altogether there are at least $10+3+4=17$ vertices under these hypotheses.

[Verifier](wow40_root_deletion_check.py). Node03 ran both examples with `python3 -B /tmp/wow40-root-deletion-small.fOl8lqTz/check.py`.
