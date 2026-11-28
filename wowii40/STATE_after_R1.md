# STATE — WOWII Conjecture 40, after round 1 of 3 (lead reconciliation, 2026-11-27)

Claim: for connected G, n >= 2: p + b + 1 <= 2f. STATUS: OPEN. No complete proof of H1, H2 or the conjecture; no counterexample.
Labels: PROVED (written proof, both referees "correct" or repaired + re-verified), TESTED (range stated), CONJECTURED.

## 0. Reformulation used below (PROVED, arithmetic)
Let l(G) = max number of edges of a linear forest (subgraph whose components are paths) = n - p,
tau(G) = n - f (feedback vertex number), oct(G) = n - b (odd cycle transversal number). Then
  Conj 40  <=>  l(G) >= 2 tau(G) - oct(G) + 1;   bipartite case (H1 territory):  l(G) >= 2 tau(G) + 1.
Extreme layer: balanced m+m bipartite with tau = m-1 (f = m+1) must be traceable.

## 1. Established lemmas (files in lemmas/)
Merged Lean (others, R1 file): leaf reduction, cut-vertex reduction, scattering bound (conj holds if p <= sc), max-bipartite route; H1 -> H2 -> conj.
- deletion_reduction.md — Lemma D / T1 (PROVED, tested all conn. n <= 9, all subsets): if conj holds on nontrivial components of G-S then
  2f(G) >= p(G-S) + |B \ S| + cnt(G-S) for every induced bipartite B. Corollaries for G-v connected: valid reduction if (A) f(G-v) < f(G),
  (B1) b(G-v) = b and p(G-v) >= p, (B2) p(G-v) = p+1. Splitting p(G-S) <= p(G)+|S|; hub corollary. CAVEATS (referees): minimal-counterexample
  condition is for NONEMPTY S != V only; the "B-route"/item 4 needs G non-bipartite.
- minimal_counterexample_structure.md (PROVED): min counterexample is 2-connected, misses by exactly one in the parity sense, f(G-v) = f(G) for all v,
  p(G-v)+b(G-v) <= p+b-1 for all v; if p+b odd then G bipartite and p(G-v) = p-1 for every v.
- bipH1_reduction_lemmas.md — Lemma E (PROVED): non-bridge e with f(G-e) = f(G): conj for G-e => conj for G. Min counterexample in (n,|E|) is
  f-edge-critical (tau-edge-critical), misses by 1 or 2. Lemma V, Lemma A = (A), T1 above.
- endpoint_peeling.md (all PROVED, both referees correct): Phi_v = 2f - b - p_v (p_v = min path cover with v an end of its path).
  Fact 0; Lemma P (peeling a path X from v: Phi_v(G) >= 2Df(X) - Db(X) - 1 + Phi(G-X), and >= 2Df - Db + Phi_u(G-X) if last vertex has outside nbr u);
  Corollary P'; E1 (edge deletion, endpoint form); E2/E3; Theorem M (shape of a minimal counterexample to S: 2-connected, tau-edge-critical,
  Phi_v = 0, b(G-v) = b-1, Phi_u(G-v) = 1 for nbrs u, f(G-v-a) = f(G) for nbrs a, p_v >= 2); "(*) => S => Conj 40".
  DISREGARD the unused parenthetical "v forest-essential gives Phi_v >= 2" (false for K_2, stars).
- bipH1_excess_form_and_rainbow_bound.md: X1/X2 (PROVED): bipartite, a >= b, d = p-(a-b): conj <=> f >= a + ceil((d+1)/2); trivial for d <= 1; d >= 1 in H1.
  ONLY AN IMPLICATION: Claim T => H1 for d <= 3 (the word "equivalent" is NOT established; converse holds for a = b only). X3 (PROVED) star-forest
  transversal bound. X4 (PROVED): balanced f = m+1 => |N(X)| >= |X|+1 (elementary, perfect matching), |N_2(U)| >= |U|-1; same-class pairs have >= 2 common nbrs.
- bipH1_star_forest_form.md ST1–ST3 (PROVED): 2 st >= n+p+1 for bipartite when p <= sc, and when p <= ||A|-|B||+1; reductions E/V/A hold for st.
- p2_bipartite_counterexample_shape.md — ESTABLISHED WITH REPAIR (both referees found the same gap, both gave a repair; lead re-verified):
  bipartite p = 2 violator <=> balanced with f = m+1. Such graphs: connected, >= 2 common nbrs per same-class pair, alpha = m, sc <= 1, closed under adding
  X–Y edges. Repair of (3): given a non-traceable balanced f = m+1 graph, repeatedly add an edge joining an X-end and a Y-end of two different paths of a
  minimum cover (always available in a balanced graph: #XX-paths = #YY-paths); f stays m+1 (P4), p drops by exactly 1; stop at p = 2.
  So: a bipartite p = 2 counterexample exists <=> some (edge-minimal) balanced bipartite graph with f = m+1 is non-traceable.
- sufficient_conditions.md (PROVED; (e),(f) cite Chvatal–Erdos, (d) cites Konig): f >= alpha+1; p >= n-2mu; conj if p+b <= 2alpha+1; bipartite conj if p <= n-2mu+1; conj if b <= alpha+kappa+1.
- h2_nonvacuous_18.md (PROVED by computation, 3 independent recomputations): Q?ABAaoq??????@?_AO_WAB??@w satisfies all H2 hypotheses (slack 8);
  Q?ABAaoq?????????_W?eCB?GK? satisfies all H1 hypotheses (slack 9).
- Refutations (PROVED by explicit graph): refuted_strengthenings.md R1 (one-sided forests, I??FF?^Fo), R2 (alternate-along-paths recipe, IgEgLC@?G), R3;
  single_vertex_reduction_fails.md and ..._n14.md (single-vertex deletion induction fails on 17 of the 40 H1-domain graphs at n = 14).

## 2. Data (TESTED)
- Conj 40: all connected graphs n <= 11 (1,006,700,565 at n = 11), all connected bipartite delta >= 2 graphs n <= 14. No violation.
- Tight graphs (slack 0): all have p = 1 for n <= 11 (96,949 at n = 11; lists code/tight_n2..n10.txt). Bipartite tight = balanced, traceable, f = m+1. p >= 2 => slack >= 1 (n <= 11).
- H1/H2 domains EMPTY for n <= 11 (so every small-n test is vacuous for H1/H2). 2-connected with p > sc: none n <= 9; 370 at n = 10; 13,752 at n = 11 (all nonbipartite, all fail H2's extra hypothesis).
- H1 domain at n = 14: exactly 40 graphs (code/h1dom_n14.g6), all p = 2, sc = 1, f = 11, slack 5. Grown domain graphs n = 16 (4,224 labelled), n = 18 (7,508): slack 5 or 7.
  All have a valid reduction with |S| <= 2. Star-forest slack 2st-(n+p+1) = 1 (parity minimum) at n = 14, 16, 18.
- S (endpoint form, Phi_v >= 1 for all v): all connected n <= 11 (counterexample agent) / n <= 10 (endpoint agent), bipartite n <= 12.
- (*) peelability: all connected n <= 10, bipartite n <= 12; 49 hard n = 14 graphs with |X| <= 2.
- DRC (some nonempty S, G-S connected >= 2 vertices, slack(G-S) <= slack(G)): all connected n <= 10, bipartite n <= 12, bipartite delta >= 2 n = 13 and 12.16M of 13.54M at n = 14.
- Edge-minimal balanced f = m+1 graphs, random samples m = 7..12: all traceable.
- NEW (lead, code/konig.py, konig_ind.py, konig_file.py) Claim K below: all connected bipartite graphs n <= 10 with tau >= 1, EVERY minimum FVS T
  (exhaustive, 0 failures); all 40 H1-domain graphs at n = 14 (1,020 (G,T) pairs) and the first 150 of h1dom_n16_grown.g6 (11,197 pairs): 0 failures.

## 3. Best proof architecture (none closes yet)
(A) Endpoint peeling: S via Lemma P; remaining gap is (*) on 2-connected tau-edge-critical graphs satisfying Theorem M (1)-(6).
    In tau-language for bipartite G: find a path X from v, last vertex with an outside neighbour, with tau(G) - tau(G-X) <= (|X| + c'(G-X) - 1)/2.
(B) First layer as a Hamiltonicity theorem (Theorem H, CONJECTURED): balanced bipartite, f = m+1 => traceable. Equivalent to "no bipartite p = 2
    counterexample"; needed by any proof. Inputs: X4 (elementary), edge-minimality, >= 2 common neighbours.
(C) NEW Konig-type form (CONJECTURED, tested as in §2). Claim K: G connected bipartite, T ANY minimum feedback vertex set (F = G - T a forest).
    Then G has a linear forest L with deg_L(t) = 2 for every t in T, no L-edge inside T, and |E(L)| >= 2|T| + 1.
    Claim K => bipartite Conj 40 => H1 (by §0). It is p-free on the hypothesis side, has a fixed certificate shape (2 forest-neighbours per t plus one
    forest edge), holds for every minimum T (so T may be chosen), and is a Hall/matroid-type statement on "forest + T". Not yet attacked.
(D) Lean: Lemma D + Lemma E + min-counterexample structure are elementary and could be merged as a further reduction R2 with a single smaller residual.

## 4. Precise remaining gaps
G1. (*) for 2-connected tau-edge-critical (G, v) in the Theorem-M bad case.  G2. Theorem H / Claim T (a >= b, f = a+1 => p <= a-b+1).
G3. Claim K (or any forest-side construction valid when p > sc).  G4. Non-bipartite: H2 is not an inductive class; need l >= 2tau - oct + 1 directly
or a reduction of the nonbipartite residual to the bipartite statement.

## 5. Dead ends — do not revisit
One-sided forests; fixed "alternate along each path" recipe; single-vertex deletion induction / Gallai-type criticality alone; proving H2 hypotheses
contradictory (H2 is inhabited at n = 18); H2 in isolation; "some max bipartite B has p(G[B]) >= p(G)" (false from n = 11); weighted scattering bound
(fails from n = 6); Chvatal–Erdos / degree conditions as explanation of traceability of tight graphs (biplanes); tau <= rainbow-forest bound as forest side
(too lossy; linear-vs-rainbow inequality false at n = 8); "tau-edge-critical => p = max(1, sc)" (false, I?AEDEyv_); one-level bonus potentials for Phi_v;
bounded peeling-path length; Posa rotation for Claim T by induction on |B| (stalls); bipartite doubles/subdivisions of n = 10 p > sc graphs;
exhaustive small-n tests as evidence about H1/H2 (vacuous for n <= 11; first H1 graphs at n = 14).
Process: unique file names per agent in code/ and lemmas/ (two overwrites happened); never pkill by generic pattern; partial scans must be labelled partial.
