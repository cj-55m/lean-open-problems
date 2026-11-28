# nb_refuted_bridges — bridge statements for the non-bipartite case that are FALSE (explicit counterexamples; do not revisit)

Author: R3 agent "nonbipartite-KB-bridge" (2026-11-27). Every item is REFUTED by an explicit graph found by exhaustive search; the
smallest size is stated. Notation: l = n − p, tau = n − f, oct = n − b; nt(H) = number of components of H with ≥ 2 vertices;
l_M = max edges of a linear forest containing the matching M. Code and outputs: `code/nb_*.cpp`, `code/nb_out/`.

R-1. **Re-insertion of a minimum OCT in the "true l" form.** For an odd cycle transversal O let gain(O) = l(G) − l(G − O),
  δτ(O) = tau(G) − tau(G − O). The bipartite conjecture in component form gives l(G − O) ≥ 2 tau(G − O) + nt(G − O), so
  BR(O): gain(O) ≥ 2 δτ(O) − oct + 1 − nt(G − O) would give Conjecture 40 for G.
  * "BR(O) for EVERY minimum O": false, first at n = 7 (`F?Bcw`, `F?bao`); 8 graphs at n = 8, 61 at n = 9, 556 at n = 10.
  * "BR(O) for SOME minimum O": TRUE for all connected non-bipartite graphs n ≤ 10 (11,712,539 graphs at n = 10), all 13,752 domain graphs
    of `dom_n11.g6`, all 1,214,810 graphs of `cx2_dom_n12.g6`, but **FALSE on 52 of the 64 H2 graphs** of `cx2_h2_n18_family.g6`
    (n = 18; e.g. `Q?ABAaoq?G?O_?A??@_?E??o?N?`: unique minimum O = {w}, G − w traceable so gain = 0, tau(G − w) = tau(G) − 1 = 3, nt = 1,
    need gain ≥ 1). Smallest failing graph unknown (between 11 and 18 vertices; none in the n ≤ 12 domain).
    Reason: l(G − O) is far above its lower bound 2 tau(G − O) + nt there (16 vs 7); the gain must be measured against a STRUCTURED small
    forest, not against a maximum one. (BR over all, also non-minimum, O is equivalent to the conjecture itself: take G − O = one edge.)
  * "gain(O) ≥ |O|" (RI) or "gain(O) ≥ |O| + 1 − nt" for every minimum O: false at n = 7 (3 graphs; e.g. P_6 + a vertex joined to the 2nd
    and 5th path vertex, O = {that vertex}); for some minimum O: true n ≤ 10 and on the n = 11, 12 domain lists, false on all 64 H2 graphs.
R-2. **BM: l_M(G) ≥ 2 tau(G) + 1 for connected bipartite G and every matching M.** True for all n ≤ 11, FALSE at n = 12
  (3 graphs; `K??EFBo}Fw^_` with M = {0–9, 1–10, 2–11, 3–8}: tau = 5, l_M = 10; two independent implementations). See
  `nb_split_bridge.md`: the correct bridge statement BM⁻ has tau(G/M) on the right.
R-3. **Endpoint-prescribed forms of BM.** "for every vertex v there is such an L with deg_L(v) ≤ 1": false at n = 8 (Q_3 = `G?rff_`,
  M = {0–6, 1–7, 2–5}, v = 0: A_1 = 6 < 7). Restricted to M-unsaturated v: true n ≤ 9, false at n = 10 (`I?BFFbw}?`, M = {1–8, 2–9, 3–7},
  v = 0: l_M = 9, with deg(v) ≤ 1 only 8, without v only 7). Restricted to v with tau(G − v) = tau(G): no failure for n ≤ 10 (TESTED only;
  all failing rooted types for n ≤ 11 have tau(G − v) = tau(G) − 1 as far as checked: n ≤ 10 with the δ-flag, n = 11 without it).
  Pitfall recorded: tau is NOT additive over a cut vertex (tau(G_1 ∪_v G_2) = tau_1 + tau_2 − 1 if v lies in a minimum FVS of both sides),
  so the two rooted instances above do not glue to a counterexample (glued graph: tau = 6, l_M = 14 ≥ 13).
R-4. **T-structured forms with a prescribed matching.**
  KM: "every minimum FVS T, every matching M: a linear forest ⊇ M with deg 2 at every t ∈ T and ≥ 2 tau + 1 edges": false at n = 7
  (`F?rf_`, `FEhf?`; the degree condition is infeasible). In every failing triple found (n ≤ 9, all matchings; also for the contracted
  version KBT of `nb_kbt.cpp`) the failure is INFEASIBILITY of the degree condition — whenever some linear forest ⊇ M with deg 2 on T exists,
  one with ≥ 2 tau + 1 edges exists (TESTED n ≤ 9, not proved, probably not useful).
  KM1: the same with M ⊆ E(T, F) (a matching between T and F; "Claim K with prescribed T–F edges"): true for all connected bipartite
  n ≤ 9 (30,237 triples at n = 9), **false at n = 10** (`I?BFFbw}?`, T = {0,1,3,4}, 18 triples on 2 graphs, again by infeasibility).
R-5. **SPLIT-FVS**: "some split graph Sp(G, O, χ) (O minimum) has a minimum FVS containing exactly one end of every split edge": false
  at n = 6 (`ECxw`), 12 graphs at n = 7, 308 at n = 8. So the bridge cannot be routed through T–F-prescribed forms of Claim K.
R-6. Loss terms in the exchange inequality: |c(S)| ≤ |S| + g(G[c(S)]) is false for g = matching number, feedback vertex number,
  odd cycle transversal number (n = 5); true exactly for g = vertex cover number (`nb_exchange_inequality.md`).
R-7. Gadget reduction of BM⁻ to the plain bipartite conjecture (replace each M-edge by a bipartite gadget and apply l ≥ 2 tau + 1):
  cannot work by counting — a bipartite gadget forcing k extra FVS vertices has ≥ 2k + 2 vertices and then contributes up to 2k + 1
  edges of its own to a linear forest, so one edge per M-edge is lost; this only reproduces the trivial bound l(G) ≥ 2(tau − oct) + 1.
  (Argued, not a theorem; recorded so nobody repeats the K_{m,m}-handle computation.)
