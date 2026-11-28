# s200_KV_1 — Claim KV: two reductions for degree-2 vertices of a minimal counterexample (KV8, KV9)

Author: swarm200 agent w40_KV_1 (2026-11-28). Work dir / scripts: `attempts/swarm200/w40_KV_1/`.
**Claim KV itself is NOT proved here (status unchanged: CONJECTURED, TESTED n <= 13). No proof of H1, H2 or Conjecture 40.**
Labels per item. Notation of `peel_KV_endpoint_konig.md`: G bipartite, tau = n - f, T a MINIMUM FVS, F = G - T,
(T,v)-forest = linear forest L with (L1) no edge inside T, (L2) deg_L(t) = 2 for t in T - v, (L3) deg_L(v) <= 1;
l(G,T,v) = max |E(L)|; KV(G): l(G,T,v) >= 2 tau + 1 for all T, v.

## Lemma KV8 (series pair) — PROVED
Let G be connected bipartite, x ~ y with deg x = deg y = 2, a the other neighbour of x, b the other neighbour of y,
a != b (automatic: G is bipartite) and ab not an edge. Put G' = (G - {x,y}) + ab. If KV(G') holds then
l(G,T,v) >= 2 tau(G) + 2 for every minimum FVS T of G and every vertex v; in particular KV(G) holds (strictly).

Proof. By Lemma S (S1), G' is a connected bipartite simple graph on n - 2 >= 2 vertices, and by (S4)
f(G) >= f(G') + 2, i.e. tau(G) <= tau(G'). Write P = a-x-y-b. Every cycle of G through x or y contains all of P.

(0) T contains at most one of x, y; if x in T then a, y, b are not in T (and symmetrically for y). Indeed if x in T and
z in T for another vertex z of P, every cycle avoiding T - x contains x, hence z: T - x would be an FVS.

Define T' = T if T ∩ {x,y} is empty, T' = T - x + a if x in T, T' = T - y + b if y in T. T' is an FVS of G': a cycle of
G' not using ab is a cycle of G - {x,y} and meets T - {x,y} ⊆ T'; a cycle C' using ab becomes a cycle C of G when ab is
replaced by P, T meets C, and if it meets C only in x (resp. y) then a (resp. b) is in T' ∩ C'. So
tau(G') <= |T'| = tau(G) <= tau(G'): tau(G') = tau(G) =: tau and T' is a MINIMUM FVS of G'. For u in V(G') let
L'(u) be a (T',u)-forest of G' with >= 2 tau + 1 edges (KV(G')). G' - T' is nonempty; fix u0 in V(G') - T'.
Note for (L1): an edge of G' - ab with both ends in T is an edge with both ends in T - {x,y} ⊆ T'.

Case A: x, y not in T (T' = T).
 A1, v not in {x,y}: L' = L'(v). If ab in L', L = L' - ab + ax + xy + yb (an edge is subdivided; degrees of old vertices
   unchanged; x, y not in T so (L1) holds): |E(L)| = |E(L')| + 2. If ab not in L', L = L' + xy (x, y are new vertices):
   |E(L)| = |E(L')| + 1.
 A2, v = x (v = y symmetric): L' = L'(u0), so every t in T has degree 2. If ab in L', L = L' - ab + ax + yb (a path is
   cut at ab and gets two pendant ends; deg a, deg b unchanged, deg x = 1). Otherwise L = L' + xy. Both: +1 edge.
Case B: x in T (so a, y, b not in T; T' = T - x + a; the case y in T is symmetric).
 B1, v not in {x, y, a}: L' = L'(v), deg_{L'}(a) = 2. If ab in L': L = L' - ab + ax + xy + yb (+2; ax, xy, yb are not
   inside T). Otherwise let c be an L'-neighbour of a; c is not in T' (L1 for L'), hence not in T; L = L' - ac + ax + xy:
   in L' - ac the vertex a is an end of its path and a-x-y is attached there; deg_L(x) = 2, the degrees of T - x are
   unchanged, deg_L(v) <= deg_{L'}(v) <= 1; +1 edge.
 B2, v = a: L' = L'(a), deg_{L'}(a) <= 1. L = L' minus the edge at a (if any; its other end is not in T') + ax + xy:
   deg_L(a) = 1, deg_L(x) = 2; at least +1 edge.
 B3, v = x: L' = L'(a) (so T' - a = T - x has degree 2 and deg a <= 1). If ab in L': L = L' - ab + ax + yb (deg x = 1).
   Otherwise L = L' + xy (deg x = 1). +1 edge.
 B4, v = y: L' = L'(a); L = L' minus the edge at a (if any) + ax + xy: deg x = 2, deg y = 1; at least +1 edge.
In every case L is a (T,v)-forest of G with >= 2 tau + 2 edges. ∎

Corollary KV8a — PROVED. A counterexample to Claim KV with n minimum (also inside {tau <= k}, since tau(G') = tau(G))
contains no two adjacent degree-2 vertices whose outer neighbours are non-adjacent. Together with KV3 (which needs the
order "n, then |E|"; KV8 only uses minimality of n, so both apply to the same graph): the minimal counterexample is
2-connected, tau-edge-critical, and every thread of degree-2 vertices is a single vertex or the pair x-y of a 4-cycle
a-x-y-b hanging on an edge ab ("4-cycle ear"). Equivalently it is not obtained from a smaller (critical, by C3) bipartite
graph by replacing an edge by a 3-edge path.
Corollary KV8b — PROVED (uses KV5): KV, hence S and Conjecture 40, holds for every connected bipartite graph with
n <= 15 that contains a series pair as in KV8 (apply KV8 once: G' has n - 2 <= 13 vertices).

NOT covered: the 4-cycle ear (ab an edge). There G - {x,y} has tau - 1 in a critical graph, T - x is its minimum FVS,
and one is back in the "+1 problem" (2 tau edges with one prescribed vertex); deleting ab first and then applying KV8
returns G - {x,y} with the edge ab, i.e. nothing.

## Lemma KV9 (contracting a degree-2 vertex) — PROVED (conditional on T)
Let G be connected bipartite, n >= 4, x a vertex of degree 2 with neighbours a, c, and G/x the simple graph obtained by
identifying a, x, c to one vertex w (bipartite, connected, n - 2 vertices). Let T be a minimum FVS of G with
a, c not in T, and assume tau(G/x) = tau(G) and KV(G/x). Then l(G,T,v) >= 2 tau(G) + 2 for every v.

Proof. T* := T if x not in T, T* := T - x + w if x in T. T* is an FVS of G/x: if x not in T, G/x - T is the forest
G - T with the path a-x-c contracted (no parallel edge arises: a second common neighbour d of a, c outside T would
give the cycle a-x-c-d in G - T); if x in T, G/x - T* = G - T - {a,c}. |T*| = tau = tau(G/x), so T* is minimum.
"Lifting" an edge wd of G/x means choosing an edge ad or cd of G. Let L* be a (T*,u)-forest of G/x, >= 2 tau + 1 edges.
 x not in T (w not in T*):
  v not in {a,x,c}: u = v. Lift L*. If the (<= 2) edges at w were lifted one to a and one to c, or deg w <= 1, add
   a-x-c (the result contracts to L*, so it is a linear forest): +2. If both were lifted to a (or both to c), add only
   xc (resp. xa): a has degree 2, x and c degree 1: +1. No edge is dropped, so (L2) is kept; x, a, c are not in T.
  v = x: u = w, deg_{L*}(w) <= 1; lift and add xc if the edge was lifted to a (else xa; any one if deg w = 0): +1.
  v = a (v = c symmetric): u = w; if the edge at w was lifted to a add xc, if to c (or absent) add a-x-c: deg a <= 1; +1.
 x in T (then a, c not in T anyway; w in T*, so the L*-neighbours of w are not in T* and not in T):
  v not in {a,x,c}: u = v, deg_{L*}(w) = 2 with neighbours d1, d2. If they can be lifted to different ends:
   d1-a-x-c-d2, +2. If both only to a: drop a d1, keep a d2, add a-x-c: +1 (d1 is not in T). deg x = 2.
  v = x: u = w; lift the edge wd (if any) to a, say, and add xc: deg x = 1, T - x keeps degree 2; +1.
  v = a (v = c symmetric): u = w; if the edge wd can be lifted to c: a-x-c-d (+2); otherwise drop it: a-x-c (+1).
In every case L is a (T,v)-forest of G with >= 2 tau + 2 edges. ∎

Corollary KV9a — PROVED. In a minimal counterexample (G,T,v) (n minimum): for every degree-2 vertex x with neighbours
a, c, either T meets {a,c} or tau(G/x) = tau - 1; in the latter case G has a minimum FVS containing both a and c, or a, c
have a second common neighbour.
Where KV9 stops (why it is not a full reduction): if a in T, T* = T - a + w and w has degree 2 in L*, but both edges at
w may only be liftable to c; then a keeps only the edge ax and (L2) fails at a. So degree-2 vertices are NOT eliminated;
only the T avoiding N(x) are.

## Computations — TESTED (reproducible)
`attempts/swarm200/w40_KV_1/w40kv1_run.sh` (12 s): exact l(G,T,v) from `code/peel_kv` (PEEL_DUMP) for all connected
bipartite graphs with tau >= 1, 4 <= n <= 10 (4,815 graphs, 26,648 (G,T), 261,060 triples), checked by
`w40kv1_check.py` (own graph6 decoder, own tau and contraction): output `w40kv1_check_le10.out`.
* KV8: 686 graphs with a series pair, 36,024 triples: l >= 2 tau + 2 always; l = 2 tau + 2 on 32 triples (the "+2" is sharp).
* KV9: every (x, T, v) with deg x = 2, T ∩ N(x) empty, tau(G/x) = tau: 147,874 triples, l >= 2 tau + 2 always,
  equality on 1,778. (Of 8,944 pairs (G,x) with such a T, tau(G/x) = tau - 1 for 3,386: the hypothesis is needed.)
`w40kv1_census.py` on `code/peel_out/critbip_le13.g6` (4,765 two-connected critical bipartite graphs, n <= 13):
1,251 contain a KV8 series pair; 3,514 are KV8-free (list: `w40kv1_critbip_le13_kv8free.g6`), of which 310 have a 4-cycle
ear and only 149 have minimum degree >= 3 (n = 13: 3,611 total, 919 reducible, 2,692 KV8-free, 105 with min degree >= 3).

## What was tried for the full claim and where it breaks (no new dead end beyond STATE §5)
Minimal-counterexample induction with T fixed always returns 2 tau edges: delete t in T (2 tau - 1 edges, one prescribed
vertex, t needs two free F-neighbours); contract a-t-b with a, b in different trees of F (KV on the contraction with the
merged vertex prescribed gives Claim K for G but uses up the single prescription, so v is lost — this is the known
"merged vertex must remember two ends" obstruction); v in T deleted (2 tau after re-attaching v). Criticality only
supplies FVS S_e of G - e unrelated to the given T unless F + t is unicyclic. The 4-cycle ear and single degree-2
vertices with a neighbour in T remain. Suggested next step: a KV-reduction for a degree-2 vertex x with a in T (needs an
induction hypothesis with a prescribed vertex AND a prescribed lift at w, i.e. the two-ended model), or exhaustive KV at
n = 14 restricted to KV8-free critical graphs.
