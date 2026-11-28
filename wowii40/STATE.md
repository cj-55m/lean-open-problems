# STATE — WOWII Conjecture 40, after round 2 of 3 (lead reconciliation, 2026-11-27)

Claim: connected G, n >= 2: p + b + 1 <= 2f. STATUS: OPEN. No complete proof of H1, H2 or the conjecture; no counterexample.
Labels: PROVED (written proof; both R2 referees "correct"), TESTED (range stated), CONJECTURED. Round-1 state is kept in STATE_after_R1.md.
Referee outcome R2: all 32 claimed lemmas "correct" by both referees (0 gap, 0 false). Wording repairs noted at top of the files:
series_reduction_lemma_S.md (use only the pair form of the corollary), cx2_domain_slack2_family.md (one-line repair in scat = 1, Case 1),
konig_pure_form.md 5.5 ("minimal" = lexicographic in (|T|,|B|)), CX2.0 needs Gamma nonempty.

## 0. Notation / reformulation (PROVED, arithmetic)
l = n - p (max edges of a linear forest), tau = n - f, oct = n - b, nu = matching number.
Conj 40 <=> l >= 2 tau - oct + 1. Bipartite: l >= 2 tau + 1  (<=> p + n + 1 <= 2f).

## 1. Established lemmas
Round 1 (see STATE_after_R1.md §1; unchanged): deletion_reduction, minimal_counterexample_structure, bipH1_reduction_lemmas (Lemma E),
endpoint_peeling (Lemma P, Theorem M), excess form X1–X4, star-forest ST1–ST3, p2 shape (repaired), sufficient_conditions, h2_nonvacuous_18, refutations.

Round 2 (all PROVED unless marked):
konig_decoupling.md
- Lemma D: G bipartite (X,Y), T min FVS, F = G-T. T–F edges split into two vertex-disjoint sides (T∩X–F∩Y, T∩Y–F∩X); an F-edge ab can be added
  iff a, b non-interior; T∩X is a min FVS of G-(T∩Y). Theorem R: OS-K1 (one-sided: T ⊆ X min FVS, v in Y => linear forest in G[T∪Y], deg 2 at each t,
  deg(v) <= 1) => Claim K with any prescribed F-edge.
- Lemma N / HPF: for every S ⊆ V(F): #{t in T∩X : |N_F(t) - S| <= 1} <= |S| (same for Y). In particular |N_F(T')| >= |T'|+1 for monochromatic T'.
- Lemma 2M / Cor. L32: T–F subgraph with deg 2 at every t, deg <= 2 on F (paths + even cycles). Unconditional: l >= ceil(3 tau/2) for bipartite G.
konig_pure_form.md
- HP for a family (A_t ⊆ B, t in T): c(S) := #{t : |A_t - S| <= 1} <= |S| for all S ⊆ B.
- Lemma RM / H: HP <=> every deletion of <= 1 edge per t leaves a T-saturating matching <=> |A(T')| - nu(T') >= |T'| for all T' != ∅.
  HP => Lovász condition and two edge-disjoint T-saturating matchings.
- P1 (CONJECTURED): HP => for every v in B there are 2-subsets e_t ⊆ A_t forming a linear forest on B with deg(v) <= 1.
- Reduction theorem: P1 => OS-K1 => Claim K (any prescribed F-edge) => l >= 2 tau+1 (bipartite) => bipartite Conj 40 => H1.
- Theorem S (computer-assisted; authors + 2 independent referee re-implementations, identical counts 516,227,028 / 510,930,093 at |T| = 5):
  P1 holds for |T| <= 5. Corollary S: Conj 40 holds for every connected bipartite graph with a min FVS having <= 5 vertices per colour class
  (in particular f >= n-5).
- Induction facts 5.1–5.5: Hall base case; tight-set split (c(S) = |S| => outside family satisfies HP); one-port gluing; degree-2 contraction keeps HP;
  minimal counterexample to P1: every b in a tight set, all |A_t| <= |T|+1, no set with two private elements.
hamlayer_matching_forest_reduction.md
- HL1: (bipartite, connected, n >= 2)  p + nu <= f  =>  Conj 40. [p + nu <= f is CONJECTURED; strictly stronger than l >= 2 tau+1.]
- HL2: Claim Z (CONJ.: any matching M, any min FVS T => matching N ⊆ E(T,F)-M saturating T with M ∪ N acyclic) => p + nu <= f.
- HL3: Hall half of Z: such N exists without the acyclicity (so a {path, even cycle}-subgraph with nu + tau edges exists).
- HL4: minimal counterexample to Z: tau(G-g) = tau-1 for all g in F, every non-M edge tau-critical; to p+nu<=f: p(G-S)+nu(G-S) <= p+nu-1 for all S != ∅.
hamlayer_class_closure_lemmas.md (class C_m = balanced m+m bipartite, f = m+1)
- Lemma V (bypass closure), Lemma C (contraction + lifting through a perfect matching), Lemma D2 (degree-2 vertices reducible => minimal non-traceable
  member has min degree >= 3), Lemma GP, Lemma S(digraph).
peel_critical_structure.md
- C1: tau-edge-critical connected => 2-connected. C2: every vertex in one min FVS and outside another; no degree 1. C3: subdivision/suppression
  preserves tau and criticality. C4: edge with a degree-2 end is not inside any min FVS.
peel_KV_endpoint_konig.md
- Claim KV (CONJ.): every min FVS T, every vertex v: linear forest, no edge inside T, deg 2 at t in T-v, deg(v) <= 1, >= 2 tau+1 edges.
- KV1: KV => Claim K and => S (bipartite) => H1. KV2/KV3: a minimal counterexample to KV is 2-connected tau-edge-critical. KV4: tau <= 1.
- KV5 (computer-assisted, 3 implementations): KV holds for all connected bipartite n <= 13  => S and Conj 40 for all connected bipartite n <= 13.
- KV6/KV7: conditional T-structured peeling lemmas (existence of the path for every T is REFUTED).
Lean: lean/WrittenOnTheWallII.GraphConjecture40.conjecture40.R2.lean (2,630 lines, sorry-free, lint ok, sha256 c63368…f7b0; recompiled by both referees):
  main : H1 -> H2 -> conjecture40 with residuals = R1 residuals + (A) f(G-v) = f, (B) p(G-v)+b(G-v) < p+b, (C) p(G-v)+b(G-v)+1 <= 2f,
  (E) f(G-ab) > f for every edge, (D) every proper connected induced R (|R| >= 2) has strictly larger slack. NOT YET SUBMITTED to the site (owner decision).
series_reduction_lemma_S.md — Lemma S (paper only): adjacent degree-2 x~y with distinct non-adjacent outer neighbours a, b: Conj(G-{x,y}+ab) => Conj(G).
R2_lean_reduction.md — (E) => (A).
cx2_domain_slack2_family.md — CX2.0 hub criterion; CX2.1: explicit infinite family G_r (n = r+7 >= 11) in the residual domain with slack exactly 2.

## 2. Data (TESTED unless stated)
- Conj 40: all connected n <= 11; all 2-connected p > sc graphs at n = 12 (complete enumeration of 153,620,333,545 2-connected graphs: 1,214,810 in
  the domain, all non-bipartite, min slack 2, none satisfies H2's extra hypothesis). Bipartite: PROVED-by-computation for n <= 13 (KV5),
  p + nu <= f exhaustive for all connected bipartite n <= 14 (31,193,324 graphs; equality on 25,063 = the tight graphs).
- H1/H2 domains: empty for n <= 12. H1 domain first at n = 14 (40 graphs, slack 5). Smallest known H2 graph n = 18; n = 13..17 open (not exhaustive).
- Domain slack: never below 2 (n <= 22 sampled, exhaustive n <= 12); bipartite domain never below 5. REFUTED: slack >= 2(p - sc); data suggests
  slack >= (p - sc) + 1.
- Claim K / K1 / KE: every min FVS, all connected bipartite n <= 12 (1,569,622 (G,T) at n = 12) + domain lists n = 14/16/18. 0 failures.
- P1: all families up to 6x7, 5x8, 4x8; 84,338 random inclusion-minimal HP families 6 <= |T| <= 12. Weighted PCAP: all up to 6x7. 0 failures.
- Claim Z: all matchings x all min FVS, connected bipartite n <= 10; maximal matchings n = 11; all perfect matchings of 6+6 graphs. 0 failures.
- KB (all graphs; T-T edges allowed; >= 2 tau - oct + 1 edges, deg 2 at T): all connected n <= 10, every min FVS (91.3M pairs). 0 failures.
- C_m: every member with m <= 7 is Hamiltonian-laceable and every perfect matching lies in a Hamiltonian cycle. Non-traceable balanced bipartite
  graphs have f >= m+3 (m <= 7 exhaustive).
- R2 residual without (D): 294 labelled 18-vertex bipartite members (slack 7), all killed by (D) and all containing a Lemma-S configuration;
  so the Lean R2 residual has no known member.

## 3. Proof architecture (bipartite / H1) — where everything now converges
    Conj 40 (bip)  <=  l >= 2 tau+1  <=  Claim K  <=  OS-K1  <=  P1 (pure set-system statement)          [all implications PROVED]
                   <=  p + nu <= f   <=  Claim Z                                                          [implications PROVED]
    Claim KV => Claim K; minimal KV-counterexample is 2-connected tau-edge-critical, n >= 14, tau >= 2... and by Cor. S has >= 6 T-vertices in a class.
LEAD OBSERVATION (structural, argued not formal): P1, Claim Z and Claim K are the SAME kind of gap. In each one the degree part is PROVED
(Lemma 2M / HL3: a subgraph with deg 2 at T whose components are paths and even cycles) and what is missing is ACYCLICITY: opening every cycle.
Deciding existence of such an acyclic system in general is a Hamiltonian-path-type problem, so there is no matroid-intersection min-max to hope for;
HP must be used like a toughness / Chvátal–Erdős-type sufficient condition: extremal choice (fewest cycles) + alternating/rotation closure whose
closed set S violates c(S) <= |S|.

## 4. Precise remaining gaps
G1 (main). P1 for |T| >= 6. Equivalent work: cycle elimination in the 2M structure under HP.
G1'. Claim Z cycle elimination (gives the stronger p + nu <= f). G1''. Claim KV on 2-connected tau-edge-critical bipartite graphs.
     Any ONE of G1, G1', G1'' proves H1 (indeed all of bipartite Conj 40).
G2. Non-bipartite: H2 is inhabited (n = 18) and not an inductive class. Only candidate statement: KB (tested n <= 10). No reduction of KB or H2 to a
    bipartite/set-system statement exists yet.
G3. Lean: the chain P1 => H1 is not formalised; Lemma S is not formalised.

## 5. Dead ends — do not revisit (R1 list in STATE_after_R1.md §5 still applies)
- Claim K for inclusion-minimal non-minimum FVS (false, K_{2,3}); "T minimum in G + clique on T" (false); two prescribed non-interior vertices (false);
  prescribed degree-0 vertex (false); non-bipartite Claim K with no edge inside T (false on K_n).
- Hall-style induction on tight sets with one-port gluing (one-port tight sets need not exist; tight sets not closed under intersection).
- Induction on |T| by committing x–t0–y and contracting to a single weighted vertex (hypothesis not preserved; the merged vertex must remember two ends).
- Theorem H in isolation: induction inside C_m by deleting an adjacent pair (no usable edge: Q_3, …), one-virtual-edge contraction, pivot forests
  (false at m = 6), alpha(D_M) <= f-m (false on Q_3), Gallai–Milgram deletion of an initial vertex.
- Single-vertex deletion for p + nu <= f (fails on all 40 n = 14 domain graphs). 2-switches inside one alternating cycle for Claim Z.
- (*) witnesses on the cycle of an induced unicyclic (f+1)-subgraph (refuted n = 10). One-path-at-a-time induction on KV keeping T minimum for every T
  (refuted, 1,072 critical triples n = 11..13). Bounded witness length. Hajnal-type degree bound (unproved, no lattice structure).
- "2-connected f-edge-critical => p = sc" (false: I?AEDEyv_, and bipartite at n = 18). Edge-criticality alone closing H1 (294 members at n = 18).
- Deriving new Lean reductions from R1's `main` as a black box (lemmas private, no size localisation) — copy the lemma section instead.
- Small-n exhaustive tests of H1/H2 themselves (domains empty for n <= 12).
Process: unique file prefixes per agent; partial scans labelled partial; annealers must re-check bipartiteness of seeds (a leak happened in R2).
