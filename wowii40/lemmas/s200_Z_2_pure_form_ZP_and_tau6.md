# s200_Z_2 — Claim Z: the pure form ZP (abstract matching), Claim Z for |T ∩ X|, |T ∩ Y| ≤ 6, and why the acyclicity gap stays open

Author: swarm200 job `w40_Z_2`, 2026-11-28. NOT refereed.
Work dir (all scripts and outputs): `<repo>/pipeline/attempts/swarm200/w40_Z_2/` (file names below are relative to it).

**STATUS SUMMARY.** Claim Z and p + nu ≤ f are **NOT proved in general (OPEN)**. No proof of H1, H2 or Conjecture 40. No counterexample.
What is new:
* PROVED: a pure set-system statement **ZP** (HP family + an ARBITRARY abstract matching M on T ⊔ B) with ZP ⟹ Claim Z (§2) and ZP ⟹ P1 (§3);
  ZP is closed under "commit one N-edge and contract" (§4), which Claim Z and P1 are not. Reductions and finiteness for ZP (§4).
* PROVED (computer-assisted, §5): **ZP holds for |T| ≤ 6**. Hence **Claim Z holds for every bipartite G, every matching M and every minimum FVS T
  with at most 6 vertices in each colour class** (more generally: whenever every component of the T–F bipartite graph has ≤ 6 T-vertices), and
  **p + nu ≤ f** for every bipartite graph with such a T (in particular whenever f ≥ n − 6). Independent re-proof of Theorem S6 (P1, |T| ≤ 6).
* PROVED + TESTED negative results (§6): the family-level heredity HL ("some commit keeps HP, against any M") is TRUE for |T| ≤ 5 (second proof of
  ZP for |T| ≤ 5) and FALSE at |T| = 6 (explicit family); HP is not necessary for "solvable for every M" (explicit family). So an inductive proof
  needs an M-aware invariant. §7: the cycle-opening lemma that IS provable and the exact place where the exchange argument stops.

Notation (as in `konig_pure_form.md`, `hamlayer_matching_forest_reduction.md`): sets A_t ⊆ B (t ∈ T), c(S) = #{t : |A_t − S| ≤ 1},
HP: c(S) ≤ |S| for all S ⊆ B. HP is inherited by subfamilies and is monotone (adding elements to sets or to B keeps HP).

---------------------------------------------------------------------------------------------------------------------------------------------

## 1. The statement ZP

**Definition.** A *Z-system* is (T, B, (A_t)_{t∈T}, M): T, B finite disjoint, A_t ⊆ B, and M a set of pairwise disjoint 2-subsets of the point
set T ⊔ B. ALL kinds of pairs are allowed: T–T, B–B, and T–B (with b ∈ A_t or not). A *solution* is an injective N : T → B with
(i) N(t) ∈ A_t, (ii) {t, N(t)} ∉ M, (iii) the graph Γ(M, N) on T ⊔ B with edge set M ∪ {tN(t) : t ∈ T} has no cycle.
(Γ has maximum degree 2, so (iii) says: Γ is a disjoint union of paths.)

**Statement ZP (CONJECTURED).** If (A_t) satisfies HP then every Z-system (T, B, (A_t), M) has a solution.
ZP(k) := ZP for all Z-systems with |T| ≤ k.

Trivial facts (PROVED, one line each):
* (mono-M) a solution for M' ⊇ M is a solution for M. So it suffices to treat M PERFECT on T ⊔ B ⊔ {d} (d a dummy point, used only if |T| + |B| is odd;
  a pair containing d, or containing an element of B that lies in no A_t, is a pendant edge of Γ and never lies on a cycle).
* (mono-A) if A_t ⊆ A'_t ⊆ B' for all t, a solution for (T, B, A, M restricted to T ⊔ B) is a solution for (T, B', A', M): a cycle of Γ consists of
  vertices having an N-edge, so it uses only M-pairs inside T ⊔ N(T) ⊆ T ⊔ B. Hence ZP(k) follows from ZP for INCLUSION-MINIMAL HP families with ≤ k sets.

## 2. Theorem ZP1 (PROVED): ZP ⟹ Claim Z, colour class by colour class, component by component

**Lemma SEQ (sequential solving).** Let T = T_1 ⊔ T_2, B = B_1 ⊔ B_2 with A_t ⊆ B_i for t ∈ T_i. If the families (A_t)_{t∈T_1} on B_1 and (A_t)_{t∈T_2} on B_2
both have a solution for EVERY abstract matching, then (T, B, A, M) has a solution for every M.

Proof. Put P_i = T_i ⊔ B_i. Let M_1 = {e ∈ M : e ⊆ P_1} and let N_1 be a solution of (T_1, B_1, A, M_1). Γ_1 := M ∪ N_1 (all of M) is acyclic: every vertex of a
cycle has an N_1-edge, so lies in P_1, so the M-edges of the cycle are in M_1, contradicting (iii) for N_1. Γ_1 has maximum degree 2, so it is a disjoint union
of paths. A point of P_2 has no N_1-edge, so it has degree ≤ 1 in Γ_1: it is an end (or an isolated vertex) of its component. Define
M_2 := {{u, w} : u ≠ w ∈ P_2 are the two ends of one component of Γ_1}, a set of disjoint pairs of P_2, and let N_2 be a solution of (T_2, B_2, A, M_2).
N := N_1 ∪ N_2 is injective with N(t) ∈ A_t.
(ii): an N_1-edge lies in P_1, so if it were in M it would be in M_1. If an N_2-edge {t, b} were in M, then t and b (degree ≤ 1 in Γ_1) would form a whole
component of Γ_1 with ends t, b ∈ P_2, i.e. {t, b} ∈ M_2, contradicting (ii) for N_2.
(iii): let C be a cycle of M ∪ N_1 ∪ N_2. It is not inside Γ_1, so it contains r ≥ 1 edges of N_2; deleting them cuts C into r segments, each a path of Γ_1 with
at least one edge (N_2 is a matching) whose two end vertices are ends of N_2-edges, hence in P_2, hence of degree ≤ 1 in Γ_1: each segment is a whole component of
Γ_1 with both ends in P_2, i.e. its ends form a pair of M_2. Replacing every segment by its pair gives a closed walk through 2r distinct vertices alternating
between N_2 and M_2. For r = 1 this says that an N_2-edge is a pair of M_2 (contradicting (ii)); for r ≥ 2 it is a cycle of Γ(M_2, N_2) (contradicting (iii)). ∎

**Lemma HPF (PROVED in `konig_decoupling.md`, Lemma N; repeated for completeness).** G bipartite with classes X, Y, T a minimum FVS, F = G − T. For every
S ⊆ V(F): #{t ∈ T ∩ X : |N_F(t) − S| ≤ 1} ≤ |S ∩ Y|, and the same with X, Y exchanged.
Proof. Let C be that set and T' = (T − C) ∪ (S ∩ Y). In G − T' the vertices of C are pairwise non-adjacent (same class), have no neighbour in T − T' ⊆ C,
and at most one neighbour in F − S (N_F(t) ⊆ Y); so G − T' is the forest F − (S ∩ Y) plus vertices of degree ≤ 1: a forest. |T'| ≥ |T| gives |C| ≤ |S ∩ Y|. ∎

**Theorem ZP1.** Let G be bipartite (classes X, Y), M a matching of G, T a minimum FVS, F = G − T, and let H be the bipartite graph (T, V(F); E(T, F)).
If ZP holds for all families with at most k sets and every connected component of H has at most k vertices in T, then Claim Z holds for (G, M, T):
there is a matching N ⊆ E(T, F) − M saturating T with M ∪ N acyclic. In particular ZP(k) ⟹ Claim Z for every (G, M, T) with |T ∩ X| ≤ k and |T ∩ Y| ≤ k,
and ZP ⟹ Claim Z ⟹ p + nu ≤ f (HL2) ⟹ bipartite Conjecture 40 (HL1) ⟹ H1.

Proof. Let A_t = N_F(t). A component K of H has all its T-vertices in one colour class (T ∩ X is joined only to F ∩ Y) and its family (A_t)_{t ∈ T∩K} satisfies HP
on the ground set V(F) ∩ K (HPF, applied with S ⊆ V(F) ∩ K; HP only involves the union of the sets). Distinct components have disjoint ground sets. Apply Lemma SEQ
repeatedly (induction on the number of components; the abstract matching handed to the next component is the M_2 of the proof, the remaining components being
merged into "P_2" at each step — formally: SEQ shows that a disjoint union of two universally solvable families is universally solvable). The resulting N is a
solution of the Z-system (T, V(F), (N_F(t)), M), where M is now the matching of G regarded as an abstract matching: N is a matching of E(T, F) saturating T,
N ∩ M = ∅ and M ∪ N is acyclic. ∎

Remark. The abstract matching is what makes this work: after one colour class (or one component) is solved, the paths of M ∪ N_1 become T–T, B–B or T–B pairs
between points that need not be adjacent in G. Claim Z itself (M ⊆ E(G)) is not closed under this step.

## 3. Lemma ZP2 (PROVED): ZP(k) ⟹ P1 for |T| ≤ k

P1 (`konig_pure_form.md`): HP ⟹ for every v ∈ B there are 2-subsets e_t ⊆ A_t forming a linear forest on B in which v has degree ≤ 1.

Proof from ZP. By Lemma H of `konig_pure_form.md`, |A(P)| ≥ |P| + 1 for every nonempty P ⊆ T, so the family (A_t − v) satisfies Hall's condition: there is an injective
m : T → B − v with m(t) ∈ A_t. Let M = {{t, m(t)} : t ∈ T} and let N be a solution of (T, B, A, M). Put e_t = {m(t), N(t)} (two distinct elements of A_t by (ii)).
Every b ∈ B is m(t) for at most one t and N(t) for at most one t, so it lies in at most two of the e_t; v is not a value of m, so it lies in at most one.
A cycle b_1 b_2 … b_r (r ≥ 2, e_{t_i} = {b_i, b_{i+1}}, t_i distinct) in the multigraph of the e_t lifts to the cycle b_1 t_1 b_2 t_2 … of Γ(M, N), because the two edges
t m(t), t N(t) of Γ join t to the two elements of e_t. So the e_t are pairwise distinct and form a linear forest. ∎

So ZP is the statement "for EVERY system of distinct representatives m there is a second one, N, different from m at every t, such that the pairs
{m(t), N(t)} form a linear forest" — and more (m partial, virtual, T–T and B–B pairs). It implies both proved chains of STATE §3:
ZP ⟹ P1 ⟹ OS-K1 ⟹ Claim K ⟹ l ≥ 2tau+1, and ZP ⟹ Claim Z ⟹ p + nu ≤ f.

## 4. Lemma ZP3 (PROVED): commit/contract closure, reductions, finiteness

**(a) Commit.** Let (T, B, A, M) be a Z-system, t ∈ T, b ∈ A_t, {t, b} ∉ M. Let u, w be the M-partners of t and of b (if they exist). The *committed system* is
(T − t, B − b, (A_s − b)_{s ≠ t}, M') where M' = M minus the pairs at t and b, plus the pair {u, w} if both exist. If N' is a solution of the committed system then
N = N' + (t ↦ b) is a solution of the original one.
Proof. N is injective, N(s) ∈ A_s. (ii): {t, b} ∉ M; for s ≠ t, {s, N'(s)} ∉ M' and it is not one of the removed pairs (it avoids t and b). (iii): t and b have degree
≤ 2 in Γ(M, N), their edges being tb and the pairs ut, bw; a cycle must use tb, both pairs, and the path u t b w; replacing that path by the pair {u, w} gives a
cycle of Γ(M', N') — or, if the cycle is u t b w u, shows that the N'-edge uw is the pair {u, w} ∈ M'. Both are excluded. ∎
(The committed FAMILY does not depend on M; whether it satisfies HP is the heredity question of §6.)

**(b) Lemma ZB (large sets).** Suppose ZP(k − 1) holds, |T| = k, HP holds and |A_{t0}| ≥ k + 1 for some t0. Then every Z-system on the family has a solution.
Proof. Let M^- = M minus the pair {t0, x} at t0 (if any) and N' a solution for (A_t)_{t ≠ t0} (HP is inherited) with M^-. Γ' := M ∪ N' is acyclic (the pair at t0
is a pendant edge: t0 has no N'-edge). Γ' is a union of paths, t0 is an end of its path Q. Choose b ∈ A_{t0} with b ∉ N'(T − t0), b ≠ x, and b not the other end y of Q.
Then N' + (t0 ↦ b) is a solution: b has no N'-edge, so it has degree ≤ 1 in Γ'; if it is in Q it is the end y, excluded; so t0 b joins two components.
The forbidden set has at most k elements: N'(T − t0) has k − 1, and {x, y} adds at most one (if x ∈ B is not used by N' then Q = t0 x and y = x; if x is used by N',
or x ∈ T, or x does not exist, only y is new). ∎

**(c) Lemma ZA (two private elements).** Suppose ZP(k − 1), |T| = k, HP, and A_{t0} contains two elements x_1, x_2 lying in no other set. Then every Z-system on the
family has a solution. Proof. As in (b); x_1, x_2 are not used by N'. If the partner x of t0 is x_1, then x_1 has degree 1 in Γ', Q = t0 x_1, and b = x_2 is admissible
(same with indices exchanged). Otherwise only y is forbidden among x_1, x_2. ∎

**(d) Finiteness.** A counterexample to ZP with |T| = k minimum can be chosen with: the family inclusion-minimal for HP (mono-A), no element of B outside all sets
(drop it together with its pair), hence element-minimal (if deleting b kept HP, the family with b removed from all sets — a proper subfamily of the family with one
incidence (t, b) removed — would satisfy HP, so that one-incidence deletion would too), hence **|B| ≤ 2k** by Lemma SB.6 of `p1_size_bound_SB.md`; |A_t| ≤ k for all t
(ZB); no set with two private elements (ZA); and M perfect on T ⊔ B (⊔ dummy). For each k this is a finite list.

## 5. Theorem ZP6 (PROVED, computer-assisted): ZP holds for |T| ≤ 6

**Statement.** Every Z-system whose family satisfies HP and has at most 6 sets has a solution.

**Proof.** By mono-A and mono-M it suffices to check, for every inclusion-minimal HP family (up to isomorphism) with k ≤ 6 sets and no empty elements, every perfect
matching M of T ⊔ B (⊔ dummy).
* k ≤ 5, WITHOUT using ZA/ZB: `z2_zp enum k` enumerates ALL inclusion-minimal HP families by the orderly tree of `p1_theorem_S6.md` §2 (nonincreasing type
  sequences, canonical under S_k — Lemma C2 there —, "final sets must satisfy HP", stop at the first HP node, depth ≤ 2k by SB.6), with no further pruning.
  Result: 1, 2, 6, 25, 238 families for k = 1..5 (k = 5 by |B|: 6: 53, 7: 133, 8: 47, 9: 4, 10: 1). `z2_zp check` then tests every perfect matching:
  3 + 30 + 1,470 + 61,425 + 10,852,380 matchings, **0 unsolvable** (`z2_check_k5.out`; k ≤ 4 printed by the same command).
* k = 6: by §4(d) (with ZP(5) just proved) a minimal counterexample is an inclusion-minimal HP family with |A_t| ≤ 6 ≤ k + 1 and no set with two private
  elements, i.e. an "edge-minimal candidate" of `p1_theorem_S6.md`; these are the 5,135 families of `code/r3data/out/emin_k6.txt` (by |B|: 7: 730, 8: 2,950, 9: 1,353,
  10: 101, 11: 1; completeness of this list is the refereed two-program enumeration of Theorem S6 — a DEPENDENCY of the present proof). `z2_run_k6.sh`
  re-verifies HP and inclusion-minimality of each of them and tests every perfect matching: 3,479,050,575 matchings (= 3,680·135,135 + 1,454·2,027,025 + 34,459,425),
  **0 unsolvable** (`z2_check_k6_s0..5.out`, 6 processes, 75 s). ∎

Checks of the computation.
* `z2_cmp_lists.py`: my enumeration for k = 2..5, filtered by the candidate conditions, equals the shared lists `emin_k2..5.txt` up to isomorphism (1, 4, 19, 213).
* `z2_xcheck.py` (independent Python, no shared code: all injective N, union-find acyclicity, ALL matchings including non-perfect ones): every family with
  k + m ≤ 10 points from `z2_emin_k1..4.txt` (30 families, 149,358 matchings), 0 unsolvable.
* The solver in `z2_zp.cpp` keeps for every point the other end of its path of M ∪ N; adding tb is rejected iff b is the partner of t or the other end of t's path.

**Corollary ZP6a (Claim Z).** Claim Z holds for every bipartite graph G, every matching M and every minimum feedback vertex set T such that every component of
the T–F graph has at most 6 vertices of T — in particular whenever |T ∩ X| ≤ 6 and |T ∩ Y| ≤ 6. (Theorem ZP1.)

**Corollary ZP6b (p + nu ≤ f).** p(G) + nu(G) ≤ f(G) for every bipartite graph G that has a minimum feedback vertex set with at most 6 vertices in each colour
class, in particular for every bipartite G with f ≥ n − 6. For such connected G (n ≥ 2), p + n + 1 ≤ 2f (HL1). Also l_M(G) ≥ |M| + tau for every matching M (ZM).
(Corollary S6 gave Conjecture 40 for the same graphs; p + nu ≤ f is strictly stronger. Before this, Claim Z and p + nu ≤ f were only TESTED: n ≤ 10/11 resp. n ≤ 14.)

**Corollary ZP6c.** P1 holds for |T| ≤ 6 (Lemma ZP2): an independent proof of Theorem S6 by a different computation (given the same list of families for k = 6).

TESTED beyond the proved range (random inclusion-minimal HP families generated by `z2_rand`, EVERY perfect matching M, `z2_run_samples.sh`):
see the "samples" lines of §8.

## 6. Heredity: what is true, what is false

**HL(k).** For every HP family with |T| = k ≥ 1 and every partial injective x (x_t ∈ B or undefined; x_t = the B-partner of t under M) there is a *safe* pair
(t, b): b ∈ A_t, b ≠ x_t, and the committed family (A_s − b)_{s ≠ t} satisfies HP on B − b.

**Lemma HLI (PROVED).** HL(j) for all j ≤ k ⟹ ZP(k). Proof: induction on |T| with §4(a); |T| = 0 is trivial (N empty, Γ = M is a matching). ∎
HL is monotone like ZP (a safe pair of a subfamily on the same T is safe for the family), so it need only be tested on inclusion-minimal families.

**Fact HL5 (PROVED, computer-assisted).** HL(k) holds for k ≤ 5 (`z2_zp hl z2_emin_k{1..5}.txt`: 272 families, 0 failures; the earlier direct runs
`z2_hl_small.out` over ALL HP families of sizes 4×5, 4×6, 4×7, 5×6 agree). With HLI this is a second proof of ZP(5) in which M is never enumerated.

**Fact HL6 (REFUTATION, explicit).** HL(6) is FALSE. B = {0,…,6}, A = {4,5,6}, {3,5,6}, {0,1,2,6}, {0,1,2,5}, {0,1,2,3}, {0,1,2,3,4} (hex 70 68 47 27 f 1f; HP holds,
inclusion-minimal). The only safe pairs are (t_5, 3) and (t_6, 4) (tight sets {0,1,2}, {0,1,2,3}, {0,1,2,4}, {0,1,2,3,5}, …; `python3 z2_show.py 7 70 68 47 27 f 1f`).
With M ∋ {t_5, 3}, {t_6, 4} every admissible commit destroys HP. 60 of the 5,135 edge-minimal candidates with k = 6 fail HL (`z2_hl_emin_k6.out`), all with |B| = 7.
The Z-systems on these families are nevertheless solvable (Theorem ZP6). **Dead end: "one commit keeps HP" as an induction for ZP / Claim Z / P1 with a prescribed
representative.** TESTED (sample, `z2_zs_*.out`, states = random inclusion-minimal family + partial injective m with m(t) ∈ A_t): a sequence of ≤ 2 admissible commits
reaching an HP state existed for all 8,252,247 + 4,459,092 + 4,218,608 states at 6×7, 6×8, 6×9 and all 12,604,812 at 7×9; at 7×8, 14 of 13,251,092 states need 3.

**Fact U (TESTED, exhaustive for the sizes listed; `z2_nec.out`).** HP is NOT necessary for "solvable for every M": the family {0,1,2}, {0,1,2}, {0,1,3} on B = {0,1,2,3}
violates HP (S = {0,1}) but has a solution for each of the 105 perfect matchings of its 8 points (dummy included). Counts of non-HP families that are solvable for
every M: 3×4: 12 of 758; 3×5: 60 of 4,068; 4×5: 1,855 of 49,144; none for k ≤ 2 or |B| = k. In the same runs every HP family (58, 1,916, 3,216, …) is solvable for every M.
So the class of "universally solvable" families is strictly larger than HP and no characterisation is known; HP is merely the hypothesis the graph provides.

## 7. The part of the acyclicity argument that goes through, and where it stops

**Lemma ZC (cycle opening, PROVED).** Let (T, B, A, M) be a Z-system and N injective with (i), (ii) and with the fewest cycles in Γ(M, N). If t lies on a cycle of
Γ, then every element of A_t is used by N (A_t ⊆ N(T)). Hence if some N satisfies (i), (ii) and every t that is paired by M has an element of A_t outside
N(T) for every such N (e.g. |A_t| ≥ |T| + 1), there is a solution.
Proof. Let C be the cycle, b_0 = N(t), z ∈ A_t − N(T). Every vertex of C has an N-edge, so z ∉ C; the M-partner of t is on C, so {t, z} ∉ M.
N' = N with t ↦ z satisfies (i), (ii). Γ(M, N') is Γ(M, N) minus the edge t b_0 (C becomes a path with end t) plus the edge tz, whose end z has no N-edge and lies in
another component: no new cycle, one cycle fewer. ∎

Where it stops. Rerouting t to a USED element z = N(s) frees s. If z lies in another component this is a legal step (state: all of T − s matched, acyclic). If z
lies in t's own path, the step is legal only when the N-edge sz lies between t and z on the path (a Pósa rotation); when the path reaches z through its M-edge the
step leaves a cycle. In the one-sided model (all pairs of M of type T–B, m(t) ∈ A_t) EVERY chord inside a cycle is of the blocked kind: there Γ is the functional
digraph t → t' iff N(t) = m(t'), and ZP says exactly: *the digraph on B with arcs m(t) → x (x ∈ A_t − m(t)) has a spanning family of directed paths whose terminal
vertices are exactly the elements of B − m(T)* (for |B| = |T| + 1: a Hamiltonian path ending in the unique sink). HP is a condition on closed out-neighbourhoods only
(#{v ∈ m(T) : |N⁺[v] − S| ≤ 1} ≤ |S|). So the missing step is a directed-Hamiltonicity theorem with an out-neighbourhood ("HP") hypothesis; rotations are not available
in digraphs, and by Fact HL6 a one-commit induction on the family is not available either. I did NOT find the acyclicity argument.

What an eventual proof must use (consequences of §6): an invariant of the STATE (family, M) that is implied by HP for every M, is preserved by some admissible commit,
and is weaker than HP of the family (Fact HL6) — for instance a condition on the committed system that already "knows" the contracted pair {u, w}.
ZP is the right setting for such an invariant because commits stay inside it (§4(a)); P1 and Claim Z are the special cases M = {t m(t)} and M ⊆ E(G).

## 8. Reproduction

```
cd <repo>/pipeline/attempts/swarm200/w40_Z_2
g++ -O2 -o z2_zp z2_zp.cpp
for k in 1 2 3 4 5; do ./z2_zp enum $k > z2_emin_k$k.txt; done        # k = 5: ~2 min; summary on stderr
for k in 1 2 3 4 5; do ./z2_zp check z2_emin_k$k.txt; ./z2_zp hl z2_emin_k$k.txt; done
./z2_run_k6.sh                                                          # ZP, k = 6, 3.48e9 matchings, ~6 CPU-min
./z2_zp hl ../../wowii40/code/r3data/out/emin_k6.txt                    # 60 HLFAIL lines
python3 z2_cmp_lists.py; python3 z2_xcheck.py 10 z2_emin_k1.txt z2_emin_k2.txt z2_emin_k3.txt z2_emin_k4.txt
for a in "3 4" "3 5" "4 5"; do ./z2_zp nec $a; done                     # Fact U
./z2_run_samples.sh                                                     # sampled k = 7, 8
```
A line starting with `UNSOLV` in any `z2_check_*.out` would be a counterexample to ZP (none exists). Each output ends with `END` iff the run is complete.

Samples (TESTED, NOT exhaustive: random inclusion-minimal HP families from `z2_rand`, which are not a uniform sample, and EVERY perfect matching M of
T ⊔ B (⊔ dummy) for each one). 0 unsolvable in every run:
* k = 7, |B| = 8: 1,500 families, 3,040,537,500 matchings (`z2_check_s7n8_{0,1}.out`)
* k = 7, |B| = 9: 1,831 families, 3,711,482,775 matchings (`z2_check_s7n9_{0,1}.out`)
* k = 8, |B| = 9: 40 families, 1,378,377,000 matchings (`z2_check_s8n9.out`)
* k = 8, |B| = 10: 40 families, 1,378,377,000 matchings (`z2_check_s8n10.out`)
* k = 9, |B| = 10 and |B| = 11: 3 + 3 families, 654,729,075 matchings each (`z2_check_s9n1{0,1}_{0,1,2}.out`, via `z2_run_samples9.sh`)

Process note. The first k = 9 run crashed (`*** buffer overflow detected ***` in `z2_run_samples.log`) because the point arrays were too small. After
they were enlarged to 24 entries, `z2_zp` was rebuilt. The k ≤ 6 proof runs were then REPEATED with the fixed binary: `z2_check_k1to5_v2.out` and
`z2_check_k6v2_s0..5.out`, byte-identical to the earlier outputs. The k = 6 total is 3,479,050,575 matchings, 0 unsolvable. Theorem ZP6 rests on
the v2 outputs.
