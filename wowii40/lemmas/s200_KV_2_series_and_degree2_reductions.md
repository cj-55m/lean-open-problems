# s200_KV_2 — Claim KV: series reduction, degree-2 reductions, and exhaustive verification for n <= 15

Author: swarm200 job w40_KV_2 (2026-11-28). Work dir (all code and outputs):
`<repo>/pipeline/attempts/swarm200/w40_KV_2/`.
Builds on `peel_KV_endpoint_konig.md` (KV1–KV7) and `peel_critical_structure.md` (C1–C4).
**NO complete proof of Claim KV, H1, H2 or Conjecture 40 is claimed.** Every item carries its own label.

## 0. Definitions (as in peel_KV_endpoint_konig.md)
G bipartite, tau = tau(G), T a MINIMUM feedback vertex set, F = G - T, v any vertex.
A **(T,v)-forest** is a linear forest L ⊆ G with (L1) no edge inside T, (L2) deg_L(t) = 2 for t ∈ T \ {v}, (L3) deg_L(v) <= 1.
l(G,T,v) = max |E(L)|. KV(G,T,v): l(G,T,v) >= 2 tau + 1. KV(G): KV(G,T,v) for every minimum FVS T and every vertex v.
Claim KV: KV(G) for every connected bipartite G with n >= 2.
"KV below G" := KV(H) holds for every connected bipartite graph H with 2 <= |V(H)| < |V(G)|.

Facts used repeatedly.
* (F1) If t ∈ T (T a minimum FVS) then t has >= 2 neighbours in F (otherwise T - t is an FVS).
* (F2) = Lemma C4: if uw is an edge and deg(u) = 2 or deg(w) = 2, then tau(G - u - w) >= tau(G) - 1.
  (Proof: every cycle through the degree-2 end passes through the other end, so no minimum FVS contains both.)
* (F3) = Lemma KV2: if KV(K) holds for every component K of H with >= 2 vertices, T' is a minimum FVS of H and one vertex
  v_K is prescribed in each such component, then H has a linear forest L' with no edge inside T', deg 2 at every
  t ∈ T' \ {v_K}, deg(v_K) <= 1 for every prescribed vertex, and >= 2 tau(H) + c'(H) edges (c' = number of components with
  >= 2 vertices). (KV2 is stated with one global v; its proof prescribes one vertex per component, which is what is used here.)
* (F4) If tau(H) >= 1 then c'(H) >= 1 (H has a cycle).

## 1. Lemma SR-KV (series reduction for KV) — PROVED
Let G be a connected bipartite graph with adjacent vertices z1, z2 of degree 2, N(z1) = {x, z2}, N(z2) = {z1, y}, and
x, y NON-adjacent (x != y holds automatically, G has no triangle). Let G' = G - {z1, z2} + xy. Then G' is connected and
bipartite, tau(G') = tau(G), and **KV(G') implies KV(G)**. More precisely, for every minimum FVS T of G and every v there is a
minimum FVS T' of G' and a vertex v' with l(G,T,v) >= l(G',T',v') (and >= l(G',T',v') + 1 unless v = z_i ∈ T).

Proof. x and y are joined by a path of length 3, so they lie in different colour classes and G' is bipartite; it is clearly
connected. The cycles of G' correspond bijectively to the cycles of G (replace the edge xy by the path x z1 z2 y); a cycle of
G passes through z1 iff it passes through z2 iff it contains the path x z1 z2 y.
Let T be a minimum FVS of G. T does not contain both z1 and z2 (every cycle through z2 passes through z1).

*tau.* Every FVS S' of G' is an FVS of G (a cycle of G avoiding S' would give a cycle of G' avoiding S'), so tau(G) <= tau(G').
The sets T' constructed below are FVS of G' of size tau(G); hence tau(G') = tau(G) and T' is a minimum FVS of G'.

**Case 1: T ∩ {z1, z2} = ∅.** T' := T is an FVS of G' (cycle correspondence).
 (1a) v ∉ {z1, z2}. Let L' be a (T,v)-forest of G' with >= 2 tau + 1 edges. If xy ∈ L' put L = L' - xy + x z1 + z1 z2 + z2 y,
 otherwise L = L' + z1 z2. L is a linear forest of G, degrees of old vertices are unchanged, the new edges have an end
 outside T, so L is a (T,v)-forest with >= 2 tau + 2 edges.
 (1b) v = z1 (z2 symmetric). Let v' be any vertex of G' outside T (V(G') != T since T is a minimum FVS of G'), and L' a
 (T,v')-forest of G' with >= 2 tau + 1 edges; all of T has degree 2 in L'. If xy ∈ L' put L = L' - xy + x z1 + z2 y (z1 has
 degree 1), otherwise L = L' + z1 z2. In both cases L is a (T,z1)-forest with >= 2 tau + 2 edges.

**Case 2: z1 ∈ T** (z2 ∈ T symmetric). Then z2, x, y ∉ T (each of them lies on every cycle through z1, so T - z1 would be an
FVS). T' := T - z1 + x is an FVS of G': a cycle of G' avoiding T' avoids x, hence avoids the edge xy, hence is a cycle of G
that avoids T - z1 and x, so it avoids z1 as well — impossible. Put v' := v if v ∉ {z1, z2}, and v' := x if v ∈ {z1, z2}.
Let L' be a (T',v')-forest of G' with >= 2 tau + 1 edges. Note: every L'-edge at x has its other end outside T' (L1), hence
outside T; and T \ {z1} = T' \ {x}.
 (2a) v ∉ {z1, z2, x}. deg_{L'}(x) = 2. If xy ∈ L': L = L' - xy + x z1 + z1 z2 + z2 y. Otherwise pick an L'-neighbour a of x
 and put L = L' - xa + x z1 + z1 z2. z1 has degree 2 with neighbours x, z2 ∉ T; every t ∈ T \ {z1, v} keeps its two edges
 (the removed edge xa has a ∉ T); deg_L(v) <= deg_{L'}(v) <= 1; no edge of L lies inside T. |E(L)| >= 2 tau + 2.
 (2b) v = x (so v' = x ∈ T', exempt, deg_{L'}(x) <= 1 and all of T' \ {x} = T \ {z1} has degree 2). If deg_{L'}(x) = 0:
 L = L' + x z1 + z1 z2. If the L'-edge at x is xy: L = L' - xy + x z1 + z1 z2 + z2 y. If it is xa, a != y: L = L' - xa + x z1 +
 z1 z2 (a ∉ T). In all cases deg_L(x) = 1, z1 has degree 2, |E(L)| >= 2 tau + 2.
 (2c) v = z1 (v ∈ T is exempt and needs degree <= 1; T \ {v} = T' \ {x}); v' = x. If xy ∈ L': L = L' - xy + x z1 + z2 y;
 otherwise L = L' + z1 z2. deg_L(z1) = 1, |E(L)| >= 2 tau + 1.
 (2d) v = z2; v' = x, deg_{L'}(x) <= 1. If deg_{L'}(x) = 0: L = L' + x z1 + z1 z2. If the L'-edge at x is xy:
 L = L' - xy + x z1 + z1 z2. If it is xa: L = L' - xa + x z1 + z1 z2. deg_L(z2) = 1, z1 has degree 2, |E(L)| >= 2 tau + 2. ∎

Remarks. (i) No criticality or minimality is used: SR-KV is a statement about any G with the configuration.
(ii) The proof uses the "v ∈ T" half of KV (cases 2b–2d prescribe x ∈ T'); the restricted claim "v ∉ T only" is not obviously
closed under this reduction. (iii) This is the KV analogue of Lemma S (`series_reduction_lemma_S.md`).

## 2. Lemma A (prescribed degree-2 vertex next to T) — PROVED
Let G be bipartite, tau(G) >= 2, T a minimum FVS, z ∉ T with deg(z) = 2 and a neighbour x ∈ T. Assume KV(K) for every
component K (>= 2 vertices) of G - x - z. Then KV(G,T,z).
Proof. H = G - x - z. T - x is an FVS of H and tau(H) >= tau - 1 by (F2) (edge xz, deg z = 2), so T - x is a minimum FVS of H
and tau(H) = tau - 1 >= 1, c'(H) >= 1. By (F1) x has a neighbour a ∉ T, a != z. Take the forest L' of (F3) with a prescribed
in its component (if a is isolated in H nothing is needed). L = L' + xa + xz is a linear forest, x has degree 2 with both
neighbours outside T, deg_L(z) = 1, and |E(L)| >= 2(tau - 1) + 1 + 2. ∎

## 3. Lemma B (prescribed degree-2 vertex) — PROVED
Let G be bipartite with tau >= 2 and KV below G. Let v have degree 2. If v ∈ T, or v has a neighbour in T, then KV(G,T,v).
Proof. If v ∉ T this is Lemma A. Let v ∈ T, N(v) = {x, y}. x, y ∉ T (else T - v is an FVS). T_x = T - v + x is a minimum FVS
(every cycle through v passes through x), v ∉ T_x, x ∈ T_x: by Lemma A there is a (T_x, v)-forest L with >= 2 tau + 1 edges.
L is a (T,v)-forest: T \ {v} ⊆ T_x has degree 2; deg_L(v) <= 1; an L-edge inside T would be inside T_x \ {x} (excluded by
(L1) for T_x) or incident with v, whose neighbours x, y are not in T. ∎

## 4. Lemma D (adjacent degree-2 vertices, arbitrary outer neighbours) — PROVED
Let G be bipartite, tau >= 2, KV below G, z1 z2 an edge with deg(z1) = deg(z2) = 2, N(z1) = {x, z2}, N(z2) = {z1, y}
(x != y; x, y may be adjacent). Let T be a minimum FVS.
 **(D1)** If z1 ∈ T (or z2 ∈ T), then KV(G,T,v) holds for EVERY v.
 **(D2)** If T ∩ {z1, z2} = ∅ and x ∈ T, then KV(G,T,v) holds for every v ∈ {z1, z2} ∪ T (symmetrically with y ∈ T).
Proof. (D1) x, y, z2 ∉ T as before.
 v ∉ {z1, z2}: H = G - x - z1; T - z1 is a minimum FVS of H by (F2) (edge x z1). In H the vertex z2 is a leaf at y, so
 c'(H) >= 1 and deg_{L'}(z2) <= 1 for every linear forest L' of H. Take L' from (F3), prescribing v in its component if
 v != x. L = L' + x z1 + z1 z2: z1 has degree 2 with neighbours outside T, x has degree 1 (fine also if v = x), other degrees
 unchanged except z2 (not in T, != v). |E(L)| >= 2(tau - 1) + 1 + 2.
 v = z2: H = G - z1 - z2, T - z1 minimum by (F2) (edge z1 z2), tau(H) = tau - 1 >= 1. Prescribe x. L = L' + x z1 + z1 z2.
 v = z1 (exempt, needs degree <= 1): same H, prescribe y. L = L' + z1 z2 + z2 y: deg(z1) = 1, T \ {z1} has degree 2,
 |E(L)| >= 2(tau - 1) + 1 + 2 = 2 tau + 1.
(D2) v = z1: Lemma A. v = z2: H = G - x - z1, T - x minimum by (F2); a ∈ N(x) \ T, a != z1 (F1); a != z2 because
 N(z2) = {z1, y} and y != x. Prescribe a; L = L' + xa + x z1; deg_L(z2) = deg_{L'}(z2) <= 1 because z2 is a leaf of H.
 v = x: H = G - x - z1, any L' from (F3); L = L' + x z1 + z1 z2 (deg_{L'}(z2) <= 1), deg_L(x) = 1, T \ {x} has degree 2,
 >= 2 tau + 1 edges.
 v ∈ T \ {x}: H = G - {x, z1, z2}. tau(H) = tau(G - x - z1) (z2 has degree <= 1 there) = tau - 1, so T - x is a minimum FVS
 of H. Take a as above, L' from (F3) with a prescribed in its component and v prescribed in its component if that is a
 different one. L0 = L' + xa + x z1 + z1 z2 has >= 2(tau - 1) + 1 + 3 = 2 tau + 2 edges, satisfies (L1), and has degree 2 at
 all of T except possibly v. If deg_{L0}(v) = 2 delete one L0-edge at v: its other end is outside T (L1), so (L2) is not
 damaged. The result is a (T,v)-forest with >= 2 tau + 1 edges. ∎

## 5. Theorem (shape of a minimal counterexample to Claim KV) — PROVED (items 1–2 are KV3/KV4/KV7; 3–6 new), n >= 16 computer-assisted
Let G be a counterexample to Claim KV with n minimum, then |E| minimum, and (T, v) any violating pair. Then
 1. G is 2-connected and tau-edge-critical, tau >= 2 (KV3, KV4);
 2. (KV6/KV7 instances) if v ∉ T and x ∈ N(v) ∩ T then tau(G - v - x) = tau - 2; for t ∈ T - v and distinct
    a, b ∈ N(t) \ (T ∪ {v}): tau(G - t - a - b) <= tau - 2;
 3. G has no two adjacent degree-2 vertices whose outer neighbours are non-adjacent (SR-KV); i.e. every pair of adjacent
    degree-2 vertices lies on a 4-cycle x z1 z2 y, and the degree-2 vertices otherwise form an independent set;
 4. if z1 z2 is such a pair then z1, z2 ∉ T (D1), hence x ∈ T or y ∈ T, and therefore v ∉ T ∪ {z1, z2} (D2);
 5. if deg(v) = 2 then v ∉ T and N(v) ∩ T = ∅ (Lemma B);
 6. n >= 16 (Section 6).
Proof of 2. First part: H = G - v - x. tau(H) >= tau - 2, and T - x is an FVS of H, so tau(H) ∈ {tau - 2, tau - 1}. If
tau(H) = tau - 1 then T - x is minimum in H, c'(H) >= 1 (F4), and x has a neighbour a ∉ T ∪ {v} (F1: x has two neighbours
outside T, v is one of them). Take L' from (F3) with a prescribed in its component; L' + xa + xv is a (T,v)-forest with
>= 2(tau - 1) + 1 + 2 edges, a contradiction. Second part: if tau(G - {a,t,b}) = tau - 1 (>= 1, so G - {a,t,b} has a
component with >= 2 vertices), Lemma KV7 with Q = a t b gives l(G,T,v) >= 2 + 2(tau - 1) + 1. ∎

## 6. Corollary KV5' (n <= 15) — PROVED modulo the exhaustive computation stated (TESTED part reproducible)
**KV(G) holds for every connected bipartite graph with n <= 15. Hence S and Conjecture 40 hold for every connected bipartite
graph with n <= 15** (previously n <= 13; KV1 gives S and Conj 40).
Proof. By KV3 it suffices to check KV on all 2-connected tau-edge-critical bipartite graphs with n <= 15.
`kv2_crit` (own branch-and-bound FVS, no shared code) filters `geng -cb -d2 n` (critical graphs have min degree >= 2, C2):

| n | graphs read (`geng -cb -d2`) | 2-connected critical | (G,T) pairs | triples v ∉ T | triples v ∈ T | failures |
|---|---|---|---|---|---|---|
| 4..13 | 906,291 (n = 13: 830,392) | 1,0,2,1,5,9,35,120,588,3611 | 224,475 | 1,973,385 | 906,490 | 0 |
| 14 | 13,539,344 | 26,796 | 1,877,407 | 17,781,042 | 8,502,656 | 0 |
| 15 | 288,643,968 | 265,498 | 22,727,904 | 228,892,328 | 112,026,232 | 0 |

The counts for n <= 13 (critical graphs, pairs, triples) coincide exactly with R2 referee 1's independent numbers.
`kv2_check` (backtracking search for the forest; independent of the subset DP of `peel_kv`) agrees with `peel_kv` on the
sensitivity test "2 tau + 2 edges" for all connected bipartite graphs with n = 8, 9 (827/536 and 1943/1570 failing triples).
Completeness: `recount15.sh` re-counts `geng -cb -d2 -u 15 r/240` for every part r and matches the "read" count of `kv2_crit`
in every part (total 288,643,968, 0 mismatches; `out/recount15_summary.txt`). Cross-check at n = 15: `xcheck15.sh` runs
`code/peel_kv` (independent subset DP) and `kv2_check` on every 200th critical graph (1,328 graphs): identical counts,
113,193 (G,T) pairs, 1,140,377 triples v ∉ T, 557,518 triples v ∈ T, 0 failures in both (`out/xcheck15.txt`). ∎

Reproduce: `./run14.sh 14 48; ./run14.sh 15 240` (criticality filter, 6 processes), then `./kv2_check 0 < list`;
outputs in `out/` (`crit14.g6`, `crit15.g6`, `kv_check_n4_13.txt`, `kv_check_n14.txt`, `kv_check_n15.txt`).

## 7. Data on the reductions — TESTED
* `kv2_lemma_test.py n`: the constructive inequalities behind SR-KV, Lemma A, D1, D2 (l(G,T,v) >= l(G',T',v') + gain), with
  exact l from `code/peel_kv` (PEEL_DUMP), for ALL connected bipartite graphs with the configuration, n = 6..10:
  0 violations (n = 10: 4,032 graphs, 242,848 checked instances — SR 94,660, A 98,882, D1 18,920, D2 30,386 — in `out/lemma_test_n10.txt`; n = 6..9 in `out/lemma_test_n6_9.txt`).
* `kv2_stats.py`: among the 2-connected critical bipartite graphs, graphs containing an SR-KV configuration / SR-free /
  min degree >= 3:  n = 12: 160 / 428 / 29 of 588;  n = 13: 919 / 2,692 / 105 of 3,611;  n = 14: 5,749 / 21,047 / 1,222 of
  26,796; n = 15: 46,831 / 218,667 / 10,450 of 265,498 (`out/stats15.txt`; SR-free lists `out/crit<n>_srfree.g6`). So SR-KV removes about a quarter of the critical graphs; single degree-2 vertices (parity gadgets,
  cf. C3) are what remains, and they are NOT removed by any lemma here.

## 8. Where the induction still stops (honest account)
All reductions above are of one type: remove a small set X containing exactly the T-vertices that get their two edges
inside X ∪ {one prescribed outside vertex}, keep T \ X minimum (via C4), and use the single prescribed slot of the induction
hypothesis. A degree-2 neighbour helps because a LEAF of the reduced graph is a free second prescribed vertex. The cases
left open in items 3–5 are exactly those where two independent prescribed vertices are needed (the "+1 problem" of
peel_KV_endpoint_konig.md): e.g. x ∈ T with a degree-2 neighbour z ∉ T and v ∈ F far away needs a ∈ N_F(x) - z with spare
capacity AND deg(v) <= 1. In Lemma D2 the pair z1 z2 gives one spare edge (2 tau + 2), which pays for v ∈ T but not for
v ∈ F (the edge to delete at v may go to T). No statement with two prescribed vertices that is both true and hereditary
was found (the known candidates are refuted, STATE §5), so Claim KV remains CONJECTURED for n >= 16.
