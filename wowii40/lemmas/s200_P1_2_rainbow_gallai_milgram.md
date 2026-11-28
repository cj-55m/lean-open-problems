# s200_P1_2 — P1 as a rainbow Gallai–Milgram statement: reformulations, one sufficient criterion, a sharper conjecture (RGM), and what is refuted

Author: swarm200 agent w40_P1_2, 2026-11-28. **P1 is NOT proved here (status of P1: OPEN / CONJECTURED).**
Every item is labelled PROVED / TESTED / CONJECTURED / REFUTED. Notation of `konig_pure_form.md`: sets A_t ⊆ B (t ∈ T), n = |B|, k = |T|,
d = n − k, c(S) = #{t : |A_t − S| ≤ 1}, HP: c(S) ≤ |S| for all S. Code and outputs: `attempts/swarm200/w40_P1_2/` (`w40p12_run.sh` regenerates
everything in `out/`; file names are given at each claim).

## 1. Lemma VC (PROVED) — HP is a vertex-cover condition; P is "Gallai–Milgram with colours"

For I ⊆ T let G_I be the graph on B whose edges are the pairs lying in a common A_t, t ∈ I (a union of cliques), alpha_I its independence number
(= max |Y|, Y ⊆ B, |Y ∩ A_t| ≤ 1 for all t ∈ I) and vc(G_I) = n − alpha_I its vertex cover number.

**Lemma VC.** HP ⟺ vc(G_I) ≥ |I| for every I ⊆ T.
Proof. Lemma H of `konig_pure_form.md` says HP ⟺ |A(I)| − nu(I) ≥ |I| for I ≠ ∅, where nu(I) is the largest I-independent subset of A(I).
A maximum I-independent subset of B is such a set plus all of B − A(I), so alpha_I = nu(I) + n − |A(I)| and vc(G_I) = |A(I)| − nu(I). ∎
(Checked by brute force on 6,917 families, `w40p12_verify.py` item (1).)

Reading. For ONE graph G the Gallai–Milgram theorem (path partition number ≤ alpha) gives a linear forest with n − alpha(G) = vc(G) edges.
Conjecture P is the rainbow version for families of cliques: *if vc(G_I) ≥ |I| for all I, one edge can be chosen in each clique K_{A_t} so that
the chosen edges form a linear forest*; P1 adds deg(v) ≤ 1. The case A_t = A for all t is exactly Gallai–Milgram for K_A.

## 2. Theorem G (PROVED) — heads own their labels; a Gallai–Milgram criterion for P1

For an injective h : T → B with h(t) ∈ A_t (an SDR) let D_h be the digraph on B with arcs a → h(t) for all t and all a ∈ A_t − h(t).
R = B − h(T) has |R| = d and its vertices have in-degree 0.

**Lemma E (PROVED).** A path system (one pair e_t ⊆ A_t per label, linear forest) with deg(v) ≤ 1 exists ⟺ there is an SDR h with v ∉ h(T)
such that D_h has a partition into exactly d vertex-disjoint directed paths.
Proof. (⇐) Each vertex of R has in-degree 0, so it starts its path; d paths means every path starts in R and the partition has n − d = k arcs.
The arc entering h(t) has its tail in A_t; give it the label t. Heads are distinct, so labels are distinct and all k labels are used: a path system.
v ∈ R is the first vertex of its path, so deg(v) ≤ 1. (⇒) Orient every path of the system so that v (if it has an edge) is a first vertex,
let h(t) be the head of the edge e_t; h is an SDR missing v and the oriented system is a partition of D_h into n − k paths. ∎

**Theorem G (PROVED).** If some SDR h with v ∉ h(T) has alpha(D_h) ≤ d, then P1 holds at v for this family (HP is not needed).
Here alpha(D_h) = max |Y| over Y ⊆ B such that A_t ∩ Y = {h(t)} for every t with h(t) ∈ Y.
Proof. By Gallai–Milgram D_h has a path partition with at most alpha(D_h) ≤ d paths; it has at least d because the d vertices of R are
first vertices. Apply Lemma E. ∎
TESTED (`w40p12_verify.py` item (5)): the criterion is sound (0 contradictions) and applies to 304 of the 468 HP pairs (family, v) with n = 4, k ≤ 3
and to 11,375 of the 27,345 with n = 5, k ≤ 4. It can never apply to a star-system (d = 1) unless v lies in every label (alpha = 1 forces an arc
v → h(t) for all t). So Gallai–Milgram for a single fixed h is too weak; h has to move — this is §4.

## 3. REFUTED routes (each by an explicit witness; all re-checked by the scripts named)

N-T1 **Topological Hall with the linear-forest complex.** Let LF(G) be the simplicial complex of linear forests of a (multi)graph G and
eta = (homological connectivity) + 2. The Aharoni–Haxell–Meshulam theorem would give P from "eta(LF(G_I^{lab})) ≥ |I|", G_I^{lab} = the labelled
multigraph. FALSE already for K_4: reduced Betti numbers of LF(K_4) are (b_0,b_1,b_2) = (0,1,3), of LF(K_5): (0,0,6,12) (`hom.py`, fields GF(2), GF(3),
GF(5), GF(10007)), so eta(LF(K_n)) = n − 2 < vc(K_n) = n − 1 for n = 4, 5; and for ALL 58 HP families with n = 4, k = 3 (and all 232 rooted ones,
deg(v) ≤ 1) the labelled complex has eta = 2 < 3 (`w40p12_fam_topo.py`, `out/fam_topo_4_3*.txt`). The directed complex (out-/in-degree ≤ 1, acyclic)
fails at K_3 (two disjoint triangles, eta = 1 < 2; `dtopo.py`). The topological route loses exactly one unit at every star-system.
N-G1 **Rainbow Gallai–Milgram for arbitrary graphs G_t** (vc(∪_{t∈I} G_t) ≥ |I| ⟹ rainbow linear forest): FALSE. The three perfect matchings of K_4,
G_1 = {01,23}, G_2 = {03,12}, G_3 = {02,13}: vc of any 1, 2, 3 of them is 2, 2, 3, but a rainbow linear forest with 3 edges would be a
Hamiltonian path of K_4, whose first and last edge lie in the same perfect matching. (`w40p12_verify.py` (2); found by `w40p12_rgm 4 4 50000 sym 31`.)
So the clique structure of the labels is essential; no proof can use only the vertex-cover numbers.
N-G2 **Digraph families** (hypothesis on the underlying graphs): FALSE, D_1 = {a→b, c→d}, D_2 = {a→d, c→b} (underlying 4-cycle, vc = 2; any two
arcs of different labels share a tail or a head).
N-G3 **Gallai–Milgram form for arbitrary graphs** ("every non-full rainbow path partition P has a full Q with ter(Q) ⊂ ter(P)"): FALSE even when a full
one exists: n = 5, G_1 = {34}, G_2 = {01,04,13,23}, G_3 = {04,13,14}, P = {2→3 (G_2), 1→4 (G_3)}, ter(P) = {0,3,4}; the full systems (e.g. 0–1–4–3)
have no orientation with terminal set inside {0,3,4}. (`out/rgm_5_4_sym.txt`.)
N-C1..N-C4 **Canonical certificates for §4** (clique families, P a ter-minimal non-full rainbow path partition, U its unused labels):
 (C1) "P has a transversal independent for ALL labels" — false: {01},{01},{0123}, P = 0→1→2 (144 of 1,236 cases at n = 4; `w40p12_cert2.py`);
 (C2) "Y = ter(P) ∪ {tails of arcs with label ∉ I} works for some I ⊇ U" — false: {01},{02},{13}, P = {2→0, 3→1} (`w40p12_cert3.py`);
 (C3) "I* = union of U(P') over all P' with ter(P') = ter(P) violates HP by the right amount" — false, same family, I* = {{01}} (`w40p12_istar.py`);
 (C4) the transversal certificate of Conjecture C below in SINK mode — false: {01},{012},{013}, sink 0, P = 3→1→2 (`out/cert_4_3_1.txt`).

## 4. Conjecture RGM (CONJECTURED, TESTED) — a rainbow Gallai–Milgram inequality for clique families; it implies P1

Definitions. A *rainbow path partition* (RPP) of Σ = (B, T, A) is a set of arcs a → b, each carrying a label t with a, b ∈ A_t, labels pairwise
distinct, out- and in-degrees ≤ 1, no directed cycle. tails(P) = set of tails, ter(P) = B − tails(P). *Sink mode at v*: no arc may leave v.
P is *full* if it uses all k labels.

    mu(Σ)  = the minimum size of an inclusion-maximal set among { tails(P) : P an RPP }      (the worst "stuck" partition)
    rho(Σ) = min over I ⊆ T of  vc(G_I) + |T − I|.

**Conjecture RGM.** For every family of sets (no hypothesis), in both modes:  mu(Σ) ≥ rho(Σ).
Equivalently: if P is an RPP and no RPP Q has ter(Q) ⊊ ter(P), then there are I ⊆ T and an I-independent Y with |Y| ≥ n − |I| + (k − |P|).

**Proposition 4.1 (PROVED).** (i) HP ⟺ rho(Σ) = k. (ii) RGM in sink mode at v ⟹ under HP every RPP P (in particular the empty one) has a full RPP Q with
ter(Q) ⊆ ter(P) ⟹ P1 at v. RGM without sink ⟹ Conjecture P in the Gallai–Milgram form (every choice of one end per path of a partial system
can be shrunk to the end set of a full system).
Proof. (i) I = ∅ gives rho ≤ k; rho ≥ k iff vc(G_I) ≥ |I| for all I; Lemma VC. (ii) tails(P) lies in a maximal tail set W = tails(Q); |W| ≥ mu ≥ rho = k,
so Q is full and ter(Q) = B − W ⊆ ter(P). In sink mode v has no out-arc, so v has degree ≤ 1 in the underlying linear forest. ∎

**Lemma 4.2 (PROVED) — three valid reductions.** Let RGM hold for Σ'. Then it holds for Σ in each case:
 (V) Σ' = Σ − y (delete a point from B and from all labels; if y is the sink, Σ' is a system without sink) and mu(Σ') ≤ mu(Σ) − 1;
 (L) Σ' = Σ with one label deleted and mu(Σ') ≤ mu(Σ) − 1;
 (A) Σ' = Σ with one incidence added (A_t replaced by A_t + b) and mu(Σ') ≤ mu(Σ).
Proof. (V) vc(G_I − y) ≥ vc(G_I) − 1 for every I, so rho(Σ') ≥ rho(Σ) − 1 and mu(Σ) ≥ mu(Σ') + 1 ≥ rho(Σ') + 1 ≥ rho(Σ).
(L) for I ⊆ T − t, vc(G_I) + |T − t − I| = vc(G_I) + |T − I| − 1 ≥ rho(Σ) − 1; conclude as in (V). (A) adding an incidence adds edges to every G_I,
so rho(Σ') ≥ rho(Σ) and mu(Σ) ≥ mu(Σ') ≥ rho(Σ') ≥ rho(Σ). ∎
Also PROVED (base cases): mu = k (I = ∅); ter(P) all-label-independent for a maximal P with |P| = mu (I = T, Y = ter(P)).

**Lemma 4.3 (PROVED) — the Gallai–Milgram step and exactly how it can fail.** Let P be an RPP with tails(P) maximal, X = ter(P), and let y ∈ X have
the in-arc y' → y with label r. If X − y + y' is a minimal terminal set of Σ − y, then mu(Σ − y) ≤ |P| − 1 (so (V) applies when |P| = mu(Σ)).
If it is not, i.e. some RPP Q' of Σ − y has ter(Q') ⊊ X − y + y', then one of the following holds:
 (a) ter(Q') = X − y; then Q' together with the trivial path y is an RPP of Σ with the same terminal set X and the same number of arcs as P, in which
     y is a trivial path;
 (b) y' ∈ ter(Q') and EVERY label containing {y', y} (in particular r) is used by Q'.
Proof. P − (y'→y) is an RPP of Σ − y with terminal set X − y + y' and |P| − 1 arcs; if that set is minimal, its tail set is maximal, whence the bound.
Otherwise take Q'. If y' ∉ ter(Q') then ter(Q') ⊆ X − y and Q' + {y} has terminal set ter(Q') + y ⊆ X; maximality of tails(P) forces equality: (a).
If y' ∈ ter(Q') and a label s ∋ y', y is unused by Q', then Q' + (y'→y, s) is an RPP of Σ with terminal set ter(Q') − y' + y, a subset of X of
size |ter(Q')| < |X|, contradicting the maximality of tails(P): so (b). ∎
In the one-graph Gallai–Milgram proof (a) and (b) cannot occur (a second terminal in-neighbour x of y absorbs (a); labels do not exist in (b)).
They do occur here: {01},{01},{023}, X = {2,3} is of type (a) for both terminals; {01},{012},{013}, X = {0,1}, P = {2→0, 3→1} is of type (b).

TESTED (0 violations of mu ≥ rho everywhere; `w40p12_mu.cpp`, ALL families of labels of size ≥ 2, HP or not, both modes):
 n = 4, k ≤ 4: 1,364 families; n = 5, k ≤ 5: 169,910 families (5,469 HP; no HP family has a non-full maximal tail set);
 random n = 6, k ≤ 6: 40,000 per mode; random n = 7, k ≤ 7: 3,000 per mode. (`out/mu_*.txt`.)
 Gallai–Milgram form under HP only (`w40p12_rgm.cpp`): 20,000 random HP families n = 6, 3,000 with n = 7, per mode: 0 failures.
Census of reductions (`out/mu_5_5_*.txt`, `out/mu2_5_4_*.txt`): among the non-full families with n = 5, k ≤ 5 a step (V) exists for 154,356 of 154,926
(no sink; y ≠ sink not counted in sink mode: 151,977 of 153,504), a step (L) for 99,132; **330 (resp. 123) families admit neither** (90 resp. 65 for
k ≤ 4, where (A) does not help either). All irreducible families found have mu = rho. Smallest: {01},{012},{013} (mu = rho = 2, I = T, Y = {2,3});
in sink mode {0a},{0b} with sink 0 (reducible by deleting the sink, which the census did not count).

**Conjecture C (CONJECTURED, TESTED, no-sink mode only; a structured form of RGM).** If tails(P) is maximal and U = unused labels ≠ ∅, there are I with
U ⊆ I ⊆ T and an I-independent Y meeting every path of P_I (= P restricted to the arcs with labels in I). Then |Y| = n − |P_I| = n − |I| + |U|.
0 failures: all 363 families n = 4, k ≤ 3 (1,236 partitions), 1,500 random families n = 5, k ≤ 4 (`w40p12_cert.py`, `w40p12_cert2.py`). False in sink
mode (N-C4), where only the counting form RGM survives.

## 5. Where it breaks, and the most promising next step

* P1 is equivalent (Lemma E) to a path partition of D_h into d paths for a *suitable* SDR h; Gallai–Milgram settles it only when alpha(D_h) ≤ d.
* The colour-free induction of Gallai–Milgram (delete a terminal vertex) lifts for free in the counting form (Lemma 4.2 (V)); it fails exactly in the two
  situations (a), (b) of Lemma 4.3, and 0.4 % of the small families are irreducible for (V), (L), (A) altogether. An inductive proof of RGM needs one more
  reduction that handles tight irreducible families such as {01},{012},{013} (a set S with |S| ≥ 2 has to be removed at once: mu(Σ − {0,1}) = 0 = mu − 2).
* Any proof must use that labels are cliques (N-G1) and cannot be the standard topological Hall argument (N-T1).
Next step: prove "a non-full Σ with mu(Σ − y) ≥ mu(Σ) for all y and mu(Σ∖t) ≥ mu(Σ) for all t has mu = rho" — i.e. classify the (V),(L)-irreducible
families (lists: `grep IRREDUCIBLE out/mu_5_5_0.txt`); by Lemma 4.2 this is equivalent to RGM, hence would give P1, bipartite Conjecture 40 and H1.

## 6. Addendum (resumed session, 2026-11-28): structure of the (V),(L)-irreducible families (TESTED) and one more refuted certificate

Reproducibility: the interrupted run was completed; `out/verify.txt`, `out/rgm_*.txt` now exist and reproduce §§1–4 (Lemma VC 6,917 families 0 mismatches;
K_4 1-factorisation witness; N-G2; Theorem G counts 304/468 and 11,375/27,345; RGM clique/cliquesink 0 failures at n = 6, 7; N-G3 witness = FAIL 3 in
`out/rgm_5_4_sym.txt`).
* TESTED (`w40p12_irr_rho.py` → `out/irr_rho_5.txt`): for ALL 330 (no sink) + 123 (sink) irreducible families with n = 5, rho is attained by I = T and
  by NO proper I ⊊ T. So the only missing case of the induction of Lemma 4.2 is: Σ non-full, (V),(L)-irreducible, and then one needs exactly
  mu(Σ) ≥ vc(G_T) = n − alpha(G_T) (the "all labels" Gallai–Milgram bound). Shapes: one label of size 2, the rest of sizes 3–4 (no sink);
  in sink mode mostly all labels of size 2 (matchings through the sink).
* REFUTED N-C5 (`w40p12_irr_ter.py` → `out/irr_ter_5.txt`; mu cross-checked against `w40p12_mu_all` by an independent Python enumerator,
  `w40p12_irr_mucheck.py`, 453 families, 0 mismatches): "in an irreducible family the terminal set of a stuck partition (or of a stuck partition with
  |tails| = mu) is G_T-independent" fails in ALL 453 families. Example {01},{012},{013}: P = {2→0, 3→1}, ter = {0,1,4} ⊇ {0,1}; the certificate
  for rho = 2 is the different set Y = {2,3,4}. Hence the irreducible case also needs a counting (not a terminal-set) certificate, as for Conjecture C.
Status of P1 unchanged: OPEN. RGM stays CONJECTURED. Precise target: *Σ non-full, mu(Σ − y) ≥ mu(Σ) for all non-sink y and mu(Σ∖t) ≥ mu(Σ) for all t
⟹ alpha(G_T) ≥ n − mu(Σ).*
