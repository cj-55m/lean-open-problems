# s200_P1_1 — P1 is NOT proved. One closure lemma (tight quotient in the surplus class), a Hall-violator lemma for point orders, and four new refuted induction schemes

Author: s200 job w40_P1_1, 2026-11-28. Angle: "real proof of P1 for all |T| (induction, matroid/Rado/Hall, augmenting paths)".
RESULT: **P1 remains CONJECTURED (OPEN).** No proof of P1, H1, H2 or Conjecture 40. Nothing here was refereed.
Labels: PROVED (complete written proof below) / TESTED (range stated, script named) / REFUTED (explicit witness, script named) / CONJECTURED.
Setting and notation: `p1open_ham_form.md`. Family (A_t)_{t in T} on B, f(J) = #{t : |A_t ∩ J| >= 2}; (★): f(J) >= |J| − 1 for all J ⊆ B;
star-system = ★ and |T| = |B| − 1; tight J: |J| >= 2, f(J) = |J| − 1; T_J = labels meeting J twice; E(v,w) = rainbow Hamiltonian path v -> w.
"★-family" = ★ with ANY number of labels (the surplus class of P1+). All scripts: `attempts/swarm200/w40_P1_1/` (p11_lib.py is the common library;
every script is a brute force from the definitions, independent of code/p1open).

## 1. Lemma Q+ (PROVED) — the surplus class is closed under tight quotients if the labels of T_J are KEPT

Let (B,T,A) be a ★-family (any |T|) and J ⊆ B with |J| >= 2 and f(J) <= |J| − 1 (i.e. J tight). Define the quotient+ on B' = (B − J) + j*:
A'_t = (A_t − J) ∪ {j*} if A_t ∩ J ≠ ∅, and A'_t = A_t otherwise, for EVERY t in T (labels with |A'_t| <= 1 may be discarded; they never count in f').
**Claim.** (B', T, A') is a ★-family. Moreover, if the labels of T_J are all deleted, ★ still holds for every J' containing j*.

Proof. Let J' ⊆ B'. If j* ∉ J', then A'_t ∩ J' = A_t ∩ J' for all t, so f'(J') = f(J') >= |J'| − 1.
If j* ∈ J', put J'' = (J' − j*) ∪ J, so |J''| = |J'| − 1 + |J| and f(J'') >= |J'| + |J| − 2. Let t meet J'' twice but |A'_t ∩ J'| <= 1.
If A_t met J' − j* twice we would have |A'_t ∩ J'| >= 2; if A_t met J' − j* once and J at least once, then A'_t ∩ J' ⊇ {that point, j*}. So A_t ∩ (J' − j*) = ∅
or A_t ∩ J = ∅ with one point in J' − j*; the latter contradicts "meets J'' twice". Hence both points of A_t ∩ J'' lie in J: t ∈ T_J.
So f'(J') >= f(J'') − |T_J| >= |J'| + |J| − 2 − (|J| − 1) = |J'| − 1. In this count only labels outside T_J were used, which gives the "moreover". ∎

Consequences / limits.
* (PROVED) The class of ★-families is closed under (i) restriction to any J ⊆ B (p1open) and (ii) quotient+ by any tight set (compare 5.4 of
  konig_pure_form, the contraction of a 2-label, which is the case |J| = 2 with a 2-label; and N1 of p1open, where T_J is dropped and closure fails).
* (REFUTED as a proof route) A Berge Hamiltonian path of the quotient+ may use labels of T_J away from j* (N1 of p1open: U, {02}, {13}, J = {0,1}: every
  Hamiltonian path of B uses U = T_J outside J). Then J cannot be traversed as one segment, so Q+ alone does not give an induction; one needs a
  path of the quotient+ AVOIDING the |J| − 1 "phantom" labels T_J, and the system without them is ★ only on sets through j* (which is insufficient, N8).
* TESTED: p11_n12.py — quotient+ is ★ for all 19,572 pairs (star-system, proper tight set) with n <= 5 (0 failures; sanity check of the proof).

## 2. Lemma HV (PROVED) — the Hall violator of a point order has q spare labels, none of which contains one of its junctions

Fix a star-system and an order π = (b_0 = v, b_1, …, b_{n−1}) of B; junction i = {b_{i−1}, b_i}, N_i = {t : junction i ⊆ A_t}. A rainbow Hamiltonian path
from v with this order is a perfect matching of the bipartite graph Γ_π (junctions ~ labels). Dually, for an order (t_1..t_{n−1}) of the LABELS a path is a
system of distinct representatives of {v} ∩ A_{t_1}, A_{t_1} ∩ A_{t_2}, …, A_{t_{n−2}} ∩ A_{t_{n−1}}, A_{t_{n−1}} (Hall: #{i : D_i ⊆ S} <= |S| for all S ⊆ B).
**Lemma HV.** Suppose Γ_π has no perfect matching; let M be a maximum matching, i_0 an unmatched junction, I the set of junctions reachable from i_0 by
M-alternating paths, N(I) = ∪_{i in I} N_i, J the set of points of the junctions of I and q the number of runs (maximal intervals of π) of I.
Then |N(I)| = |I| − 1, |J| = |I| + q, and there are at least q labels s ∉ N(I) with |A_s ∩ J| >= 2; every such s contains no junction of I
(its points in J are pairwise non-consecutive inside the runs).
Proof. |N(I)| = |I| − 1 is the standard alternating-closure fact (N(I) = M(I − i_0), else M could be augmented). I is a linear forest on J with q components,
so |J| = |I| + q. By ★, f(J) >= |I| + q − 1, and every label of N(I) meets J twice, so at least q labels outside N(I) meet J twice; a label containing a junction
of I is in N(I) by definition. ∎
Meaning: each run of a deficient junction set carries one spare label that joins two NON-adjacent points of the runs (a 2-opt chord). This is the exact
Chvátal–Erdős-type surplus of ★ over Hall. What is missing is a potential that decreases under the 2-opt/rotation that makes such a chord a junction (§4, R4).

## 3. Proved small facts used above (PROVED)

* (T) Terminal tight segment. K proper tight, v ∉ K, P1-Ham known for |K| points. If the quotient ((B − K) + k*, T − T_K) has a rainbow Hamiltonian path from v
  to k*, then B has one from v. (The last label s is outside T_K, so it meets K in exactly one point a; continue with a path of the star-system (K, T_K) from a, F3.)
  By Lemma Q+ this quotient satisfies ★ on all sets through k*, and it has |B − K| labels on |B − K| + 1 points.
* (G) (ATTEMPT THAT DOES NOT GO THROUGH; recorded so that it is not repeated — this is not a proof that no gadget exists.) Deriving P1 from P / P+ by gluing
  copies at v: for two copies of a star-system glued at v one only gets f'(J) >= |J| − 2 for J avoiding v and meeting both copies (PROVED: f' = f(J_1) + f(J_2));
  after adding one universal label Ω the glued family is a ★-family, but the argument "v is a cut point, so the path splits at v" fails: Ω may attach a
  Hamiltonian path of B_2 − v to an end of a Hamiltonian path of B_1 in which v is interior. With k copies and k − 1 universal labels the edge count
  (edges inside copies <= k(n−2) + 2, needed k(n−1)) forces at least k − 2 universal labels to be used, which makes v an end in two copies, but does not exclude
  k − 1, where nothing is forced at v. A pendant gadget (new label {v,x}, x a new point) violates HP as soon as some S containing v has c(S) = |S| (PROVED: the new label is counted for S, so c'(S) = c(S) + 1 > |S|).

## 4. New refuted schemes (REFUTED — do not retry)

R1. **"The quotient of a star-system by an inclusion-MAXIMAL proper tight set K (labels T_K removed) is a star-system."** True for all 7,570 pairs with n <= 5
    (p11_maxtight.py: 120 at n = 4, 7,450 at n = 5, sizes of maximal proper tight sets at n = 5: 2 (2,160), 3 (1,290), 4 (4,000)), FALSE at n = 6:
    labels {012345}, {024}, {125}, {035}, {134}; K = {0,1} is a maximal proper tight set (T_K = {012345}) and J' = {2,3} is met twice by no label outside T_K.
    (p11_n12.py; proper tight sets of this system: {01}, {23}, {45}, {024}, {125}, {035}, {134}; P1-Ham holds in it, every v reaches all 5 ends.)
R2. **Two-sided Claim-X hypothesis is not one-step closed either.** Hyp2(v,w) := "no tight set contains w and avoids v" OR "no tight set contains v and avoids w"
    (Claim X ⟺ Hyp2 ⟹ E(v,w), by symmetry of E). Step: there is a first edge (v,u,t) or a last edge (u,w,t) whose deletion leaves a star-system in which Hyp2
    holds for the new pair. Holds for all 360 Hyp2 pairs at n = 4; FAILS for 1,580 of 29,120 Hyp2 pairs at n = 5, e.g. {01}, {012}, {0134}, {0234}, (v,w) = (0,3).
R3. **P1 through the same step** ("some w with Hyp2(v,w)", or "a first edge at v leaving a star-system", or "a last edge (u,w,t) leaving a star-system with
    Hyp2(v,u)"): holds for all 232 pairs at n = 4, FAILS for 420 of 16,080 pairs (system, v) at n = 5, e.g. {01}, {012}, {034}, {1234}, v = 3. (R2, R3: p11_step2.py.)
    Also: E(v,w) is NOT characterised by two-sided separation: 180 pairs at n = 4 and 25,620 at n = 5 are separated both ways and still joined by a path
    (p11_xchar.py; it re-confirms Claim X: 0 failures on 156 / 9,580 non-E pairs).
R4. **Single-exchange augmentation in the "paths + free labels" model.** State: each label free or placed on a pair inside its set, the pairs forming a linear
    forest with deg(v) <= 1 (m paths, m − 1 free labels; no cycles are ever allowed). Move: place a free label on a pair; if valid this joins two paths (progress),
    otherwise remove one old edge to restore validity. "From every state with m >= 2 a progress state is reachable": true for n = 4 (8,140 states), FALSE at n = 5:
    34,560 of 2,351,640 two-path states are trapped, in 2,780 of the 16,080 pairs (system, v); smallest picture: chain {01}, {012}, {0123}, {01234}, v = 0,
    state 0–2, 2–1, 1–3 with {01} free and 4 isolated (the only pair of the free label is 0–1 and v = 0 already has degree 1). (p11_aug.cpp, modes 2 and 0;
    all m >= 2 at n = 5: 4,408,935 states, the same 34,560 trapped ones, i.e. every trapped state has exactly two paths.) So matroid-intersection-style augmentation needs at least double exchanges, in agreement with
    Theorem DE of p1plus (commit moves) and N4 of p1open (rotation closures): three different local models, the same obstruction.

## 5. Where it breaks, exactly

Every contraction that keeps ★ (Lemma Q+) keeps the labels of T_J as usable labels, and a Hamiltonian path of the quotient may spend them outside J; every
contraction that removes them (so that J can be re-expanded as one segment) leaves a system that is ★ only on the sets through j*, and for such systems the
needed statement is two-ended (path from v to j*), false in general, and not one-step closed in any Claim-X form (R2, R3). Lemma HV isolates the quantitative
content of ★ for a fixed order (q spare chords for q runs) but the chords are not exchangeable one at a time (R4).

## 6. Most promising next step (CONJECTURED direction, nothing tested beyond the above)

Work in the surplus class with a marked set Φ of phantom labels: state (B, T, Φ ⊆ T) with ★ counted over T and the path required to avoid Φ, and look for the
weakest count that (a) holds for (quotient+ by tight J, Φ = T_J) and (b) is closed under quotient+; test first, on all star-systems with n <= 6, whether for every v
some proper tight J has a Φ-avoiding path of the quotient+ from v (resp. from j*) whose labels at j* have ports a_1 ≠ a_2 in J with E_J(a_1,a_2) — this is the
two-port version of the segment observation of p1open and it is the only statement not excluded by N1–N11, DE, R1–R4.
