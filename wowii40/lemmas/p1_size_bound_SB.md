# p1_size_bound_SB — a minimal counterexample to P1 has |T| + 1 ≤ |B| ≤ 2|T| − 1 (Lemmas SB, SB')

Author: R3 agent "p1-counterexample-data", 2026-11-27. Notation of `konig_pure_form.md`: sets A_t ⊆ B (t ∈ T), c(S) = #{t : |A_t − S| ≤ 1},
HP: c(S) ≤ |S| for all S ⊆ B. For P ⊆ T: A(P) = ∪_{t∈P} A_t, nu(P) = max |X| over X ⊆ A(P) with |X ∩ A_t| ≤ 1 for all t ∈ P ("packing").
Lemma H (R2, proved): HP ⟺ |A(P)| − nu(P) ≥ |P| for all nonempty P.

Definitions. d(P) = 2|P| − |A(P)|, e(P) = |P| − nu(P) (d(∅) = e(∅) = 0). P ≠ ∅ is *tight* if |A(P)| − nu(P) = |P|, i.e. d(P) = e(P).
S ⊆ B is *tight* if S ≠ ∅ and c(S) = |S|. The family is *element-minimal* if every b ∈ B lies in a tight S (equivalently, by konig_pure_form 5.5,
deleting any single element destroys HP).

## Lemma SB (PROVED)
Let (A_t) satisfy HP and let W* be the union of all tight P ⊆ T (W* = ∅ if there is none).
1. nu(P) ≤ |P|, so e(P) ≥ 0, and d(P) ≤ e(P) for every P (this is HP).
2. e is monotone: Q ⊆ P ⟹ e(Q) ≤ e(P).
3. d is supermodular: d(P ∪ Q) + d(P ∩ Q) ≥ d(P) + d(Q).
4. If S is a tight subset of B and T_S = {t : |A_t − S| ≤ 1}, then T_S is tight and S ⊆ A(T_S).
5. d(W*) ≥ d(P) ≥ 0 for every tight P.
6. If the family is element-minimal then B = A(W*) and |B| = 2|W*| − d(W*) ≤ 2|W*| − max{d(P) : P tight} ≤ 2|T|.

Proof.
1. Let X be a packing for P. Every x ∈ X lies in some A_t, t ∈ P (X ⊆ A(P)); choose one such t = φ(x). φ is injective because A_t contains at most
   one element of X. So |X| ≤ |P|. By Lemma H, |A(P)| ≥ |P| + nu(P), i.e. d(P) = 2|P| − |A(P)| ≤ |P| − nu(P) = e(P) (P ≠ ∅; trivial for ∅).
2. Let X be a maximum packing for P. X ∩ A(Q) is a packing for Q. An element of X − A(Q) lies in no set of Q, hence in some set of P − Q, and
   the map φ of step 1 sends X − A(Q) injectively into P − Q. So nu(Q) ≥ nu(P) − |P − Q| and e(Q) = |Q| − nu(Q) ≤ |Q| − nu(P) + |P| − |Q| = e(P).
3. A(P ∪ Q) = A(P) ∪ A(Q) and A(P ∩ Q) ⊆ A(P) ∩ A(Q), so |A(P ∪ Q)| + |A(P ∩ Q)| ≤ |A(P)| + |A(Q)|; |P ∪ Q| + |P ∩ Q| = |P| + |Q|.
4. Put P = T_S, so |P| = c(S) = |S| > 0. X := A(P) − S is a packing for P (|A_t ∩ X| ≤ |A_t − S| ≤ 1 for t ∈ P). Hence
   nu(P) ≥ |A(P)| − |A(P) ∩ S| ≥ |A(P)| − |S|. Lemma H gives nu(P) ≤ |A(P)| − |P| = |A(P)| − |S|. So equality holds throughout:
   |A(P)| − nu(P) = |P| (P is tight) and |A(P) ∩ S| = |S| (S ⊆ A(P)).
5. Let P_1, …, P_r be all tight sets, in any order, W_j = P_1 ∪ … ∪ P_j. Claim d(W_j) ≥ d(W_{j−1}) for j ≥ 2. By 3, 1 (applied to W_{j−1} ∩ P_j), tightness
   of P_j, and 2:  d(W_j) ≥ d(W_{j−1}) + d(P_j) − d(W_{j−1} ∩ P_j) ≥ d(W_{j−1}) + e(P_j) − e(W_{j−1} ∩ P_j) ≥ d(W_{j−1}).
   Hence d(W*) = d(W_r) ≥ d(W_1) = d(P_1) = e(P_1) ≥ 0, and P_1 can be any tight set.
6. Every b lies in a tight S, and S ⊆ A(T_S) with T_S tight (4), so b ∈ A(W*). |B| = |A(W*)| = 2|W*| − d(W*); now use 5. ∎

## Corollary SB1 (PROVED) — a second, independent finiteness reduction for P1
A counterexample to P1 that is minimal in (|T|, |B|) (lexicographically) is element-minimal (konig_pure_form 5.5), so it has |B| ≤ 2|T|.
Together with |B| ≥ |T| + 1 (HP at S = B − x) this bounds the ground set without using Lemmas A and B of `konig_pure_form.md`:
for each k there are finitely many candidates, all with k + 1 ≤ |B| ≤ 2k.

## TESTED
`code/r3data/test_sb.cpp` (everything by brute force from the definitions: c(S) over all S, nu(P) over all X ⊆ A(P)): statements 1, 2, 4, 5, 6 on ALL
bipartite graphs `genbg -d2:1 k m` with HP, (k, m) ∈ {(2,3..5), (3,4..7), (4,5..9), (5,6), (5,7)}: 102,404 HP families, 26,280 element-minimal, 0 violations.

## Lemma SB' (PROVED) — the extremal case |B| = 2|T|
Let (A_t) satisfy HP, be element-minimal, and have |B| = 2|T|. Then some set A_t has two private elements (elements lying in no other set).

Proof. Write k = |T|.
(a) W* = T and d(T) = 0. Indeed B = A(W*) (SB.6), so 2k = |B| ≤ 2|W*| − d(W*) ≤ 2|W*| forces W* = T and d(W*) = 0.
(b) For tight P, Q: d(P) = 0, A(P) ∩ A(Q) = A(P ∩ Q), and P ∩ Q is tight or empty. Indeed, list all tight sets starting with P, Q. By SB.5 the numbers
    d(W_1) ≤ d(W_2) ≤ … ≤ d(W_r) = d(T) = 0 and d(W_1) = d(P) = e(P) ≥ 0, so d(P) = d(P ∪ Q) = 0, and the chain
    d(P ∪ Q) ≥ d(P) + d(Q) − d(P ∩ Q) ≥ d(P) + e(Q) − e(P ∩ Q) ≥ d(P) consists of equalities. Equality in the first step is
    |A(P ∪ Q)| + |A(P ∩ Q)| = |A(P)| + |A(Q)|, i.e. |A(P ∩ Q)| = |A(P) ∩ A(Q)|, i.e. A(P ∩ Q) = A(P) ∩ A(Q). Equality in the second is d(P ∩ Q) = e(P ∩ Q):
    P ∩ Q is tight if nonempty.
(c) For a tight P: |A(P)| = 2|P| and nu(P) = |P| (d(P) = 0 and tightness). In a maximum packing X of P every set of P contains exactly one element of X and
    every element of X lies in exactly one set of P (the map φ of SB.1 is a bijection X → P and no x lies in two sets of P, since the sets containing distinct
    elements of X are distinct and there are only |P| = |X| sets). Call an element of A_t (t ∈ P) *P-private* if it lies in no other set of P.
(d) By (a) every t lies in a tight set; by (b) the intersection P_t of all tight sets containing t is tight: the smallest tight set containing t.
    Choose t with P_t inclusion-maximal among {P_s : s ∈ T} and put Q = P_t.
(e) Every Q-private element z of A_t is private. Suppose z ∈ A_s, s ≠ t. Then s ∉ Q (z is Q-private). By (b), z ∈ A(Q) ∩ A(P_s) = A(Q ∩ P_s), so z ∈ A_r for
    some r ∈ Q ∩ P_s; z being Q-private, r = t. So t ∈ P_s, hence Q = P_t ⊆ P_s, hence P_s = Q by maximality, hence s ∈ Q: contradiction.
(f) Let X be a maximum packing of Q and x the element of X in A_t; x is Q-private (c), hence private (e). By element-minimality x lies in a tight S ⊆ B. By SB.4,
    Q' := T_S is tight, S ⊆ A(Q'), and X' := A(Q') − S is a maximum packing of Q' (it is a packing of size |A(Q')| − |S| = nu(Q')). As x ∈ A(Q') and x is private,
    t ∈ Q', so Q ⊆ Q'. Let y be the element of X' in A_t (c). y ≠ x because x ∈ S. y is Q'-private, hence Q-private, hence private (e).
    So A_t has the two private elements x, y. ∎

## Corollary SB2 (PROVED)
A counterexample to P1 that is minimal in (|T|, |B|) has  |T| + 1 ≤ |B| ≤ 2|T| − 1.
Proof. It is element-minimal, so |B| ≤ 2|T| (SB1). If |B| = 2|T|, SB' gives a set with two private elements, and Lemma A of `konig_pure_form.md`
(P1 holds for fewer sets by minimality) shows that P1 holds for the family. ∎
Remark: for |B| ≥ 2|T| a path system of disjoint "cherries" need not exist, so this is not the trivial Hall case; SB2 says the Hall-2 deficient case is the only one.

## TESTED (SB', SB2)
* `test_sb.cpp`, same list of sizes: all 50 element-minimal HP families with |B| = 2k (k = 2, 3, 4: 2, 7, 41) have a set with two private elements;
  element-minimal families with |B| = 2k − 1 and no such set exist (2, 8, 61 for k = 2, 3, 4), so 2k − 1 is sharp.
* Complete enumerations of `p1_theorem_S6.md` (candidates = element-minimal, |A_t| ≤ k + 1, no two private elements in a set): none with |B| ≥ 2k for k ≤ 5
  (and k = 6, see that file); the numbers with |B| = 2k − 1 are 2, 8, 61, 807 for k = 2..5.
