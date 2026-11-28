REFEREE: false — (R3 referee 1) ONLY Lemma Z(c) as written: the second equivalence "Z = {r} iff ... i.e. r lies in at most one label" is false (witness: labels {012},{01}, h = (1,0), g = (0,1), r = 2 lies in one label but Z = {0,2}); the correct statement is "Z = {r} iff every label containing r has h(t) = r", which implies (not equivalent to) "r lies in at most one label". Everything else in this file is correct: Lemma U, F1-F4, Lemma R1 and Corollary R1a, Lemma Z(a),(b) re-read line by line; census n <= 6 recomputed independently (code/referee1_r3/ref1_r3_crit6.py: 668,988 labelled star-systems, 15,135 critical, 53 classes, 3 without a 2-label; n = 3,4,5: 3/21/315 labelled, 1/3/8 classes); P1-Ham and the G(v)-empty counts 16/232, 1,100/16,080 at n = 4, 5 reproduced; Lemma U padding equivalence and Lemma Z(a) re-tested (ref1_r3_checks.py).
# p1open_ham_form — P1 is equivalent to a Hamiltonian (Berge) path statement; deletion step; alternating closures are tight sets

Author: R3 agent "p1-cycle-opening", 2026-11-27. Every item is labelled PROVED / TESTED / CONJECTURED.
Code: `code/p1open/` (verify_lemmas.py, star_enum.cpp, star_crit.cpp, claimx.cpp, randx.cpp, p1plus.cpp, seg2.cpp).
Context: `konig_pure_form.md` (HP, P1, Lemma RM, Lemma H, 5.2). P1 itself is NOT proved here.

Notation. A family (A_t)_{t in T}, A_t ⊆ B. For J ⊆ B put

    f(J) = #{ t in T : |A_t ∩ J| >= 2 }        ("labels meeting J twice").

c(S) = #{t : |A_t − S| <= 1} = |T| − f(B − S), so with d := |B| − |T|

    HP  <=>  f(J) >= |J| − d  for every J ⊆ B.                                   (0)

HP forces d >= 1 when B ≠ ∅ (take S = B − x: c(S) = |T| <= |B| − 1).

## 1. Lemma U (PROVED) — P1 for all families <=> P1 for "star-systems"

**Definition.** A *star-system* is a family with |T| = |B| − 1 (d = 1) and

    (★)   f(J) >= |J| − 1   for every J ⊆ B.

(So a star-system is exactly an HP family with d = 1.) A *rainbow Hamiltonian path from v* is an ordering v = b_0, b_1, …, b_{n−1} of B and a
bijection i -> t_i from {1..n−1} to T with {b_{i−1}, b_i} ⊆ A_{t_i}. In hypergraph language: a Hamiltonian Berge path of the hypergraph (B, {A_t})
starting at v; in the incidence graph H on T ∪ B: a Hamiltonian path of H starting at v.

**P1-Ham.** In every star-system, for every v in B there is a rainbow Hamiltonian path from v.

**Lemma U.** P1 (for all HP families) <=> P1-Ham.

Proof. (=>) In a star-system a path system (linear forest on B with |T| = |B| − 1 edges, one per label) is a Hamiltonian path; deg(v) <= 1 means that
v is an end. (<=) Let (A_t)_{t in T} satisfy HP, |B| >= 2, d = |B| − |T| >= 1. Add d − 1 new labels u_1..u_{d−1} with A_{u_i} = B.
The new family has |B| − 1 labels and f'(J) = f(J) + (d − 1) >= |J| − 1 for |J| >= 2 by (0), and f'(J) = 0 >= |J| − 1 for |J| <= 1: it is a star-system.
A rainbow Hamiltonian path from v in it, after deleting the d − 1 edges labelled u_i, is a linear forest on B that uses every label of T exactly
once on a pair inside its set, and v still has degree <= 1. (|B| = 1: T = ∅, trivial.) ∎

Consequences. (i) The parameter d disappears: only the Hamiltonian case of P1 has to be proved. (ii) P1 for all families with |B| <= N is
equivalent to P1-Ham for n <= N points. (iii) The existing exhaustive 6x7 test of konig_pure.cpp is P1-Ham for n = 7; with Lemma U it covers every
HP family with |B| <= 7 whatever |T| is.
Tested: verify_lemmas.py — HP(A) <=> ★(A padded) for all 6,841 families with |B| <= 5, |T| <= 4 (0 mismatches).

## 2. Basic facts about star-systems (PROVED)

Let (B, T, A) be a star-system, n = |B| >= 2.

F1. Every label has |A_t| >= 2 (f(B) >= n − 1 = |T|). Every pair {a,b} lies in a common label (f({a,b}) >= 1).
F2. Two labels of size 2 are disjoint. Proof: f(B − b) >= n − 2, so at most one label has <= 1 element outside b, i.e. at most one 2-label
    contains b. ∎
F3 (restriction to a tight set; this is 5.2 of konig_pure_form in the present language). Call J *tight* if |J| >= 2 and f(J) = |J| − 1, and let
    T_J be the labels meeting J twice. Then (J, (A_t ∩ J)_{t in T_J}) is a star-system. Proof: for K ⊆ J every label meeting K twice meets J twice,
    so f_J(K) = f(K) >= |K| − 1, and |T_J| = |J| − 1. ∎
F4. B − x is tight <=> x lies in exactly one 2-label {a,x} (the labels not meeting B − x twice are exactly the 2-labels containing x; use F2).
    Then every rainbow Hamiltonian path has x adjacent to a.

## 3. Lemma R1 (PROVED) — deleting the start vertex

**Lemma R1.** Let (B,T,A) be a star-system, n >= 2, v in B, and t a label containing v such that no tight K ⊆ B − v has |A_t ∩ K| >= 2.
Then (B − v, (A_s − v)_{s != t}) is a star-system. Consequently, if P1-Ham holds for n − 1 points, then for every u in A_t − v there is a
rainbow Hamiltonian path of B that starts v, u (first label t).

Proof. For K ⊆ B − v: f'(K) = f(K) − [|A_t ∩ K| >= 2]. If |A_t ∩ K| >= 2 then K is not tight, so f(K) >= |K| and f'(K) >= |K| − 1; otherwise
f'(K) = f(K) >= |K| − 1. The number of labels is n − 2. A Hamiltonian path of B − v from u (labels T − t) together with the edge vu labelled t
is a rainbow Hamiltonian path of B from v. ∎

**Corollary R1a (PROVED, conditional).** Assume P1-Ham for n − 1 points. Then P1-Ham holds at v in every n-point star-system in which
G(v) := {t containing v : no tight K ⊆ B − v is met twice by t} is nonempty. In particular it holds at every v of a *free* star-system
(no tight set J with 2 <= |J| <= n − 1), with the first edge (v, u, t) arbitrary, and at every v that has a 2-label.

Where it stops (TESTED, star_enum.cpp, all star-systems): G(v) = ∅ for 16 of 232 pairs (system, v) at n = 4, 1,100 of 16,080 at n = 5 and
296,802 of 4,013,928 at n = 6. Smallest example: labels {0,1}, {0,2,3}, {1,2,3}, v = 2 (the tight pairs {0,3}, {1,3} block both labels at 2).

## 4. Lemma Z (PROVED) — the alternating closure of the free end is a tight set

Let H be the incidence graph, and M_h, M_g two edge-disjoint matchings of H saturating T (h, g : T -> B injective, h(t) != g(t), h(t), g(t) in A_t).
In a star-system these exist with h missing a prescribed vertex v: h is an SDR into B − v because |A(T')| >= |T'| + 1 (Lovász condition, Lemma H),
and g exists by Lemma RM applied to X = M_h. g misses exactly one vertex r. The arcs g(t) -> h(t) form a spanning subgraph with all in- and
out-degrees <= 1, in-degree 0 at v and out-degree 0 at r: **a directed path from v to r together with directed cycles** (the endpoint condition
on v is free at the 2-matching level).

Define Z ⊆ B as the smallest set with r in Z and: if some b in Z lies in A_t − h(t), then g(t) in Z. Let T_Z = {t : g(t) in Z}.

**Lemma Z.** (a) |T_Z| = |Z| − 1; every t in T_Z has |A_t ∩ Z| >= 2; every t not in T_Z has A_t ∩ Z ⊆ {h(t)}. Hence f(Z) = |Z| − 1:
Z is a tight set (or Z = {r}). (b) For every z in Z there is a T-saturating matching g' disjoint from M_h, equal to g outside T_Z, that misses z.
(c) Z = {r} iff every label containing r has h(t) = r, i.e. r lies in at most one label.

Proof. (a) g is injective and misses r, and every z in Z − r was put into Z as g(t) for a label t having an element b != h(t) already in Z; at that
moment g(t) was not in Z, so b != g(t) and |A_t ∩ Z| >= 2. The labels with g(t) in Z are exactly these, so |T_Z| = |Z − r|. If t is not in T_Z
then by closure no element of A_t − h(t) lies in Z. So the labels meeting Z twice are exactly T_Z. (b) Follow the chain of labels by which z entered Z
(z = g(t_1), t_1 has b_1 in Z − h(t_1), b_1 = g(t_2), …, ending at r) and shift: g'(t_1) = b_1, g'(t_2) = b_2, …; g' avoids h because b_i != h(t_i).
(c) is the closure rule for the first step. ∎

Note that (a) does not use ★: in ANY family with two disjoint T-saturating matchings the alternating closure satisfies f(Z) = |Z| − 1. So the Hall
part of the "closure" argument can only ever produce tight sets (c(S) = |S|), never a violation of HP; the extra unit has to come from the cycles.
By symmetry the h-alternating closure Z_v of v in H − M_g is a tight set containing v (or {v}) whose outside labels meet it only at g(t).
Tested: verify_lemmas.py, 3,000 random star-systems with n in {4..7}: (a) holds in all, the matchings always exist.

## 5. Census of incidence-minimal ("critical") star-systems (PROVED by enumeration for n <= 6)

P1-Ham is monotone under adding incidences, so it suffices to prove it for critical star-systems (deleting any incidence destroys ★;
equivalently every incidence (t,b) has a tight J with A_t ∩ J = {b, b'}). Complete lists up to isomorphism (star_crit.cpp, `code/p1open/crit6.txt`):

    n = 3: 1     n = 4: 3     n = 5: 8     n = 6: 53        (labelled: 3, 21, 315, 15,135)

n = 4: {01}{012}{0123}; {01}{23}{0123}; {01}{023}{123}. All critical systems with n <= 5 have a 2-label and a full chain of tight sets
J_2 ⊂ J_3 ⊂ … ⊂ J_n = B. Both properties FAIL at n = 6 (3 of the 53 classes have no 2-label), e.g.
{0,4,5}, {0,1,3,4}, {1,3,5}, {0,2,5}, {1,2,3,4} is critical, has no 2-label and no tight 5-set (verify_lemmas.py).
