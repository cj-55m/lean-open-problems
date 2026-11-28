REFEREE NOTE (R2 referee 1): correct — sections 2, 3, 5 and Lemmas A, B re-read line by line. Theorem S (computer-assisted) was re-done by an independent implementation (code/referee1_r2/ref_p1.cpp: different enumeration order, brute-force packing for Lemma H, endpoint-array path search): k = 2, 3, 4, 5 give 6 / 261 / 108,694 / 516,227,028 families and 4 / 202 / 100,036 / 510,930,093 with HP, identical to the authors' counts, 0 failures (k = 5: 1,977,925,873 searches). k = 1 has no reduced family (Lemma A covers it). In 5.5 "minimal counterexample" must mean minimal in (|T|, |B|) lexicographically; with that order all three claims hold. 5.2 (plain and weighted), 5.4 and Lemma H were also machine-tested by me on all families with |T| <= 3, |B| <= 5 and 1,500 random ones with |T| in {4,5} (code/referee1_r2/pure.py), 0 failures. P1, P, PCAP remain CONJECTURED.

# konig_pure_form — an F-free Hall-type statement (P1) that implies Claim K, bipartite Conjecture 40 and H1; proved for |T| ≤ 5

Author: R2 agent "konig-fvs", 2026-11-27. Each item is labelled PROVED / TESTED / CONJECTURED.
Code: `code/konig_r2/` (konig_pure.cpp, konig_pcap.cpp, konig_pure_rand.cpp, konig_pure_small.cpp, konig_pure_k5.cpp, konig_caph*.cpp,
konig_capb*.cpp, konig_red.cpp). Companion file: `konig_decoupling.md`.

## 1. The pure setting

A finite family of sets (A_t)_{t ∈ T}, A_t ⊆ B (equivalently a bipartite graph H on T ∪ B with N(t) = A_t). For S ⊆ B put

    c(S) = #{ t ∈ T : |A_t − S| ≤ 1 }.

**HP** (hypothesis):  c(S) ≤ |S| for every S ⊆ B.

A **path system** is a linear forest L ⊆ H with deg_L(t) = 2 for every t ∈ T (so every component is a path B–T–B–…–B; equivalently: one can
choose a 2-subset e_t ⊆ A_t for each t so that the graph (B, {e_t}) is a linear forest).

* **Conjecture P (CONJECTURED).** HP ⟹ a path system exists.
* **Conjecture P1 (CONJECTURED).** HP ⟹ for every v ∈ B there is a path system with deg_L(v) ≤ 1.
* **Conjecture PCAP (CONJECTURED, weighted form).** Let U ⊆ B. If 2c(S) ≤ 2|S| − |S ∩ U| + 1 for every S ⊆ B, then there is a path system
  with deg_L(u) ≤ 1 for every u ∈ U. (U = ∅ or U = {v}: the hypothesis is HP and the statement is P / P1. U ⊇ ∪A_t: Hall, see 5.1.)

Special case of P1 worth remembering: |B| = |T| + 1. Then HP says "every j-subset J of B contains at least two elements of at least j − 1 of the
sets", and P1 says H has a Hamiltonian path starting at any prescribed v ∈ B. So P1 contains Theorem H of STATE.md (balanced, f = m+1 ⟹ traceable).

## 2. Equivalent forms of HP — PROVED

**Lemma RM (robust matching).** HP ⟺ for every edge set X ⊆ E(H) with at most one edge at each t, H − X has a matching saturating T.

Proof. (⟹) Let W ⊆ T and S = N_{H−X}(W). Every t ∈ W has A_t − S ⊆ {the deleted neighbour}, so W is counted by c(S), |W| ≤ c(S) ≤ |S|: Hall's
condition holds in H − X. (⟸) Given S, let W be the set counted by c(S) and delete, for each t ∈ W with A_t ⊄ S, its unique edge leaving S.
Then N_{H−X}(W) ⊆ S and Hall gives |W| ≤ |S|. ∎

**Lemma H (packing form).** For T' ⊆ T let A(T') = ∪_{t∈T'} A_t and nu(T') = the maximum size of a set X ⊆ A(T') with |X ∩ A_t| ≤ 1 for all t ∈ T'.
Then HP ⟺ |A(T')| − nu(T') ≥ |T'| for every nonempty T' ⊆ T.

Proof. If c(S) > |S|, let T' be the set counted by c(S); X = A(T') − S meets every A_t (t ∈ T') at most once, so |S| ≥ |A(T')| − nu(T'), giving
|A(T')| − nu(T') < |T'|. Conversely, for X attaining nu(T'), S = A(T') − X has c(S) ≥ |T'|. ∎

**Corollary (Lovász condition).** HP ⟹ |A(T')| ≥ |T'| + 1 for all nonempty T' (take nu ≥ 1), hence by Lovász's theorem a *forest* of pairs exists.
**Corollary (2-matching).** HP ⟹ two edge-disjoint T-saturating matchings M1, M2 (RM with X = ∅, then X = M1): a subgraph with all t of degree 2,
all b of degree ≤ 2 — paths and even cycles. Only acyclicity is missing for P.

## 3. From the graph problem to the pure problem — PROVED

**Theorem.** P1 (for all families) ⟹ OS-K1 ⟹ Claim K with any prescribed extra F-edge (KE) ⟹ l(G) ≥ 2 tau(G) + 1 for every bipartite graph with an
edge ⟹ the bipartite case of WOWII Conjecture 40 ⟹ H1.

Proof. Let G be bipartite with classes X, Y, T a minimum FVS, F = G − T. By Lemma HPF of `konig_decoupling.md` the family (N_F(t))_{t ∈ T_X} on
B = F_Y satisfies HP, and so does (N_F(t))_{t ∈ T_Y} on F_X. P1 gives the two one-sided path systems with a prescribed non-interior vertex each;
Theorem R of `konig_decoupling.md` does the rest. ∎

So the forest F, connectivity, 2-connectivity, the scattering number and the path cover number have all disappeared: **H1 follows from a statement
about finite set systems.** The pure hypothesis uses only the "F-independent" exchanges; it is strictly weaker than "T is a minimum FVS".

## 4. P1 for small |T| — PROVED (computer-assisted, complete enumeration)

**Lemma A (two private elements).** Assume P1 for families of k − 1 sets. If |T| = k, HP holds and some t has two elements p, p' lying in no other
set, then P1 holds for the family. Proof: T − t satisfies HP (subfamily); take its path system with deg(v) ≤ 1 and add t–p, t–p'
(p, p' are unused; if v ∈ {p,p'} it has degree 1). ∎

**Lemma B (big sets are free).** Assume P1 for families of k − 1 sets. If |T| = k, HP holds and |A_t| ≥ k + 2 for some t, then P1 holds for the family.
Proof: take a path system L' for T − t with deg(v) ≤ 1. A linear forest with k − 1 edges on B has at most k − 2 vertices of degree 2.
A_t minus these minus v has at least 3 elements, all of degree ≤ 1 in L'; three vertices cannot be pairwise "the two ends of one path",
so two of them, a and b, lie in different components. Add t–a, t–b. ∎

**Reduction to a finite check.** A family is determined up to isomorphism by the multiplicities mu(tau) of its types (tau = {t : b ∈ A_t}, tau ≠ ∅).
By Lemmas A and B, for |T| = k it suffices to check the families with 2 ≤ |A_t| ≤ k + 1 for all t and mu({t}) ≤ 1: finitely many.
HP is decided exactly by Lemma H (cross-checked against the brute-force definition for k = 3, 4: same counts 815 and 446,543).
For every HP-family the program finds a path system and, for every type, one in which a vertex of that type has degree ≤ 1.

**Theorem S (PROVED by complete enumeration).** P1 holds for all families with |T| ≤ 5.
  k = 2: 6 families, 4 with HP. k = 3: 261 families, 202 with HP. k = 4: 108,694 families, 100,036 with HP, 224,160 path-system searches.
  k = 5: 516,227,028 families (the number agrees with an independent dynamic-programming count), 510,930,093 with HP,
  1,377,009,928 path-system searches, 96 jobs, all finished (`code/konig_r2/out/k5/job_*.txt`). 0 failures throughout (`konig_pure_k5.cpp k J job`).
  Independent earlier runs without Lemma A: `konig_pure_small.cpp` (k = 4: 555,183 families, 3,251,820 searches, 0 failures) and, with a cruder
  cap, `konig_pure_k3.cpp` (k = 3: 78,125 multiplicity vectors). The induction is: k = 0 trivial; Lemmas A, B at level k use P1 at level k − 1.
  k = 6 is out of reach of this enumeration (63 types).

**Corollary S (PROVED, computer-assisted).** Let G be a connected bipartite graph on n ≥ 2 vertices having a minimum feedback vertex set with at most
5 vertices in each colour class (in particular whenever tau(G) ≤ 5, i.e. f(G) ≥ n − 5). Then Claim K holds for that T with any prescribed extra edge,
l(G) ≥ 2 tau + 1, and WOWII Conjecture 40 holds for G: p + b + 1 = p + n + 1 ≤ 2f.
(The 40 H1-domain graphs at n = 14 have tau = 3, so they are covered by a proof and not only by computation.)
This is NOT a proof of H1: H1 has no bound on tau.

## 5. Facts towards an induction — PROVED unless stated

5.1 **Hall base case of PCAP.** If U ⊇ ∪A_t and the PCAP hypothesis holds, then |A(T')| ≥ 2|T'| for all T' (take S = A(T') − x:
2|T'| ≤ 2(|A(T')| − 1) − (|A(T')| − 1) + 1), so by Hall each t gets two private elements: a path system of disjoint cherries.

5.2 **Tight sets split off the outside exactly as in Hall's theorem.** If c(S) = |S| and T_S is the set counted by c(S), then the outside family
(A_t − S)_{t ∉ T_S} on B − S satisfies HP: c_out(S_2) = c(S ∪ S_2) − c(S) ≤ |S_2|. In the weighted form, if S is tight
(2c(S) = 2|S| − |S∩U| + 1) the outside satisfies 2c_out(S_2) ≤ 2|S_2| − |S_2 ∩ U|, i.e. it has half a unit to spare: one further outside vertex z may be
put into U (or, if z ∈ U, deleted).

5.3 **One-port gluing.** In the situation of 5.2 suppose the inside family T_S has a path system L_in which respects U on S and has total degree
exactly 1 on B − S (a single edge t_z z). Then a path system for the whole family respecting U exists as soon as PCAP holds for the (smaller) outside
family: by 5.2 the outside admits L_out with deg(z) ≤ 1 (or avoiding z if z ∈ U); L_in ∪ L_out share at most z, so the union is a linear forest.

5.4 **Degree-2 contraction keeps HP.** If A_t = {b, b'}, then the family obtained by deleting t and identifying b and b' satisfies HP
(for S' not containing the new vertex, c'(S') ≤ c(S' + b) − 1; for S' = S'' + z, c'(S') = c(S'' + b + b') − 1).
Lifting a path system back needs the two edges at the merged vertex to go to different ends — this is not expressible in the language of P.

5.5 **Shape of a minimal counterexample to P1.** Every b ∈ B lies in a tight set (else delete b: HP survives and a solution without b is a solution
with deg(b) = 0). In an inclusion-minimal HP family every pair (t, b), b ∈ A_t, is critical: there is a tight S with A_t − S = {b, b'}.
All |A_t| ≤ |T| + 1 and no t has two private elements (Lemmas A, B).

5.6 **Tight sets are not a lattice** (c is not supermodular: a set counted for S and S' need not be counted for S ∩ S'). This is the precise point
where the Hall-style induction stops, and where the Hamiltonicity content of the statement sits.

NEGATIVE (TESTED): the one-port decomposition 5.3 is not always available. In the graph formulation (tight FVS R ⊆ T ∪ B, U maximal inside N(T),
H connected) every instance with n ≤ 9 has a one-port tight set, but 13 of 31,577 instances at n = 10 and 135 of 270,927 at n = 11 have none
(`konig_capb3.cpp`). Smallest picture: A_5 = {0,1}, A_7 = {2,3}, A_9 = {0,1,2,3,4}, U = {4}; the only solutions are 1–5–0–9–x–7–y type paths
with two "ports", so a tight set cannot be saturated. Likewise "commit one path x–t–y, contract, keep the weighted hypothesis" (`konig_red.cpp`) always
has an admissible first step from U = ∅ (all families up to 5×6) but the hypothesis is not preserved in general for U ≠ ∅ (`FEhe?`, U = {3}).
POSITIVE (TESTED, `konig_step3.cpp`, all families up to 5×6 and 4×7): if HP holds and every |A_t| ≥ 3, there are t0 and a 3-subset U ⊆ A_t0 such that
T − t0 with U satisfies the PCAP hypothesis; then a path system of T − t0 keeping U non-interior extends to t0 (two of three non-interior vertices lie in
different components). The step is blocked exactly by tight sets S (c(S) = |S|, t0 not counted) containing two elements of U. So P would follow from
PCAP for |U| = 3 one level down; what is missing is an invariant that survives repeated steps (the merged vertex must remember its two ends).

## 6. Tests of the conjectures (0 failures everywhere)

* P and P1: all bipartite graphs H with (|T|, |B|) ≤ (6,7), (5,8), (4,8), (3,8) and min T-degree 2 (genbg; 1,374,249 graphs for 6×7, 176,808 with HP);
  84,338 random inclusion-minimal HP families with 6 ≤ |T| ≤ 12, |B| ≤ 13, every v. [`konig_pure.cpp`, `konig_pure_rand.cpp`]
* PCAP, all U ⊆ B: all H up to 6×7 and 5×7, 4×7 (1,414,464 pairs (H,U) with hypothesis at 6×7). [`konig_pcap.cpp`]. RM ⟺ HP re-checked by brute force
  for |T| ≤ 4.
* Graph versions (hypotheses stronger than the pure ones, so these are weaker tests, but they include the H1 domain):
  CAPH (every FVS R has |R ∩ U| ≤ 2(|R| − tau) + 1 ⟹ U can be kept non-interior): all connected bipartite n ≤ 10, every minimum FVS, every U ⊆ V(F)
  (5.17M sets U at n = 10), and the 40 H1-domain graphs at n = 14 (2,088,960 sets U). CAPH_B (one-sided T ⊆ A which is only minimum among FVS inside
  T ∪ B, hypothesis only over such FVS): all connected bipartite n ≤ 11 (94,867 pairs (G,T), 11,873 of them with T not a minimum FVS; 4,220,345 sets U).
  K1 / KE on n ≤ 12 and the H1-domain lists at n = 14, 16, 18: see `konig_decoupling.md`.
