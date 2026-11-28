# R3 reduction (Lean, sorry-free): P1(critical) -> H2(series-free) -> Conjecture 40 — the bipartite residual is a pure set-system statement

Author: R3 agent "lean-P1-reduction" (2026-11-27). Status: **PROVED and machine-checked in Lean 4**
(0 errors, 0 sorry; axioms = propext, Classical.choice, Quot.sound; passes the site lint as
`reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R3.lean`). P1 itself stays CONJECTURED.

Lean file: `lean/WrittenOnTheWallII.GraphConjecture40.conjecture40.R3.lean` (4,411 lines, 214,359 bytes,
sha256 d049e54ade647162be9dcd05d3a3c1b28b40ef5875a649c1bfa3b3343905db4e), assembled by `lean/build_R3.sh` from
`lean/p1dev/head3.lean` + lines 43-2259 of the merged R1 file (verbatim) + `lean/p1dev/tail3.lean`
(= R2 deletion lemmas + `lean/p1dev/part{A,B,P,C,D,S1,S2,S3}.lean` + main). The file number R3 is local; on the
site it would be the next free reduction number of the problem. (Earlier snapshot without criticality and without
the series condition: `lean/p1dev/R3_without_series.lean.txt`, sha256 a1d1d96b…2797, also compiles.)

Checker output (final file):
* `oma_lean_check.sh`: `SUMMARY: file=WrittenOnTheWallII.GraphConjecture40.conjecture40.R3.lean secs=59 exit=0 errors=0 sorry_decls=0`
* `tools/lint.py` (run on a copy placed at `reductions/…R3.lean`): `'ok': True, 'errors': []`, type reduction,
  theorem `OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R3.main`; hypothesis lengths 1041 / 1869 (limit 2000).
* `#print axioms main`: `[propext, Classical.choice, Quot.sound]`.

## Statement (verbatim Lean)

```lean
def H1 : Prop :=
  ∀ (T B : Type) [Fintype T] [Fintype B] [DecidableEq B] (A : T → Finset B),
    (∀ S : Finset B, (Finset.univ.filter (fun t : T => (A t \ S).card ≤ 1)).card ≤ S.card) →
    (∀ (t : T) (b : B), b ∈ A t → ∃ S : Finset B, b ∉ S ∧ (A t \ S).card = 2 ∧
      S.card ≤ (Finset.univ.filter (fun t' : T => (A t' \ S).card ≤ 1)).card) →
    ∀ v : B, ∃ e : T → B × B,
      (∀ t : T, (e t).1 ∈ A t ∧ (e t).2 ∈ A t ∧ (e t).1 ≠ (e t).2) ∧
      Function.Injective (fun t : T => s((e t).1, (e t).2)) ∧
      (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).IsAcyclic ∧
      (∀ x a b c : B,
        (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj x a →
        (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj x b →
        (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj x c →
        a = b ∨ a = c ∨ b = c) ∧
      (∀ a b : B,
        (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj v a →
        (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj v b → a = b)
```

This is Conjecture P1 of `konig_pure_form.md` restricted to CRITICAL families: HP (for every S ⊆ B at most |S| of
the sets have at most one element outside S) and, for every incidence b ∈ A_t, a tight set S (c(S) ≥ |S|) with
b ∉ S and |A_t − S| = 2 (equivalently: deleting b from A_t destroys HP; this is fact 5.5 of `konig_pure_form.md`,
"every pair (t, b) is critical"). Conclusion: for every v ∈ B one can choose 2-subsets e_t ⊆ A_t, pairwise distinct,
forming a linear forest on B (acyclic, all degrees ≤ 2) with deg(v) ≤ 1. No graph G, forest, connectivity, path
cover number or scattering number occurs in H1. In a critical family automatically 2 ≤ |A_t| ≤ |T| + 1 (for b ∈ A_t
the tight S has |S ∩ A_t| = |A_t| − 2 and |S| = c(S) ≤ |T| − 1), so Lemma B of `konig_pure_form.md` is subsumed.

H2 is the non-bipartite residual of the local R2 reduction (R1.H2 + the deletion conditions (A), (C), (B), (E), (D)
of `R2_lean_reduction.md`) with ONE MORE hypothesis, series-freeness (Lemma S of `series_reduction_lemma_S.md`,
now formalised):

```lean
    (∀ x y a b : V, G.Adj x y → G.Adj x a → G.Adj y b → a ≠ y → b ≠ x → a ≠ b → ¬ G.Adj a b →
      (∀ z, G.Adj x z → z = y ∨ z = a) → (∀ z, G.Adj y z → z = x ∨ z = b) → False) →
```

i.e.: 3 ≤ |V|, connected, every G − v connected, not bipartite, scattering condition, p(G[B]) < p(G) for every
maximum induced bipartite B, f(G − v) = f(G), p(G−v) + b(G−v) + 1 ≤ 2f(G), p(G−v) + b(G−v) < p(G) + b(G),
f(G − ab) > f(G) for every edge, strict slack minimality for connected induced subgraphs, no two adjacent
degree-2 vertices x, y whose outer neighbours a, b are distinct and non-adjacent; conclusion p + b + 1 ≤ 2f.

`theorem main : H1 → H2 → conjecture40`.

## Proof (what the Lean file does; all of it PROVED)

Key new lemma `p1_bipartite`: H1 ⟹ for every connected bipartite G on n ≥ 2 vertices, p + n + 1 ≤ 2f.
(So H1 gives ALL of bipartite Conjecture 40, not only the R1/R2 residual class; `main` uses it in the bipartite
branch of the R2 case tree and never needs 2-connectivity or the scattering condition there.)

Let c be a proper 2-colouring, U a maximum induced forest (|U| = f), N = V − U (a minimum FVS, tau = n − f).

1. `p1_reach_map`. If ψ : V → W sends every edge of G to an edge of H or to a single vertex, then
   G-reachable pairs are mapped to H-reachable pairs. (Induction on a walk.) This one lemma replaces all cycle
   arguments: acyclicity is always used/proved in the form "every edge is a bridge"
   (`isAcyclic_iff_forall_adj_isBridge`).
2. `p1_exchange_acyclic` (= exchange principle EX + Lemma HPF of `konig_decoupling.md`). U induced forest, R ⊆ U,
   D ∩ U = ∅, D independent, every d ∈ D has at most one neighbour in R ⟹ G[R ∪ D] is acyclic.
   Proof: an edge at d ∈ D is a bridge because after deleting it d is isolated; for an edge uw inside R map
   every d ∈ D to its unique R-neighbour (or to u if it has none) and apply 1 with H = G[U] − uw, where uw is a
   bridge because G[U] is acyclic.
3. `p1_hp` (HP). For a colour i and S ⊆ V: D = {t ∉ U : c t = i, |N(t) ∩ U − S| ≤ 1} is independent (one colour),
   so (U − S) ∪ D is an induced forest by 2 and |U − S| + |D| ≤ |U| gives |D| ≤ |S|. So the family
   A_t = N(t) ∩ U, t ∈ T_i = {t ∉ U : c t = i}, with ground set B = V, satisfies HP.
4. `p1_side`. Apply P1 (= H1 through item 8, `p1_full`) to (T_i, V, A, v) for a prescribed v ∈ U and let
   E_i = { {t, (e t).1}, {t, (e t).2} : t ∈ T_i }. Then: every element of E_i is a G-edge between T_i and U;
   |E_i| = 2|T_i| (T–U edges determine t, and (e t).1 ≠ (e t).2); no vertex lies on three edges of E_i (a vertex
   t has only its two; at x ∈ U distinct edges {x,t} give distinct pair-graph neighbours of x by injectivity of
   t ↦ e_t); v lies on at most one; and every edge {t0, x} of E_i (x = (e t0).k) is a bridge of (V, E_i): apply 1 with
   ψ(t0) = the other element y of e_t0, ψ(t) = (e t).1 for t ≠ t0, ψ = id on U and
   H = pair graph − xy, in which x, y are not reachable because the pair graph is acyclic (injectivity of
   t ↦ e_t shows that the image of an edge {t, (e t).2}, t ≠ t0, is not the deleted edge).
5. `p1_bipartite`. U is not independent, because a connected graph on ≥ 2 vertices has f ≥ alpha + 1
   (`indep_add_one_le_forest` of R1); take an edge ab inside U. Apply 4 with (i, v) = (c b, a) and (c a, b):
   E_0 lives on the "side" s0 = {z : z ∈ U ⟺ c z = c a} ∋ a and E_1 on its complement ∋ b (Lemma D, decoupling).
   E = E_0 ⊔ E_1 ⊔ {ab} has 2 tau + 1 elements, all G-edges; no vertex on three of them (a, b have at most one
   edge in their side); every edge is a bridge of (V, E): for ab map to the side indicator (target: empty graph);
   for an edge of E_0 map the whole other side to a (target (V, E_0 − e)), symmetrically for E_1 (Theorem R).
6. `p1_linear_forest_cover`. If E is a finite set of non-loop pairs, no vertex on three of them, and every
   {x,y} ∈ E has x, y unreachable in (V, E − xy), then (V, E) has a path cover P with |P| + |E| = n.
   Induction on subsets E' ⊆ E by inserting one edge xy: x and y lie in different paths of the cover (unreachable),
   each is an end of its path (`p1_path_interior`: an inner vertex of a path has two distinct neighbours, but x has
   at most one in E'), so the two paths can be concatenated through xy.
7. Arithmetic: p ≤ |P| = n − 2(n − f) − 1, i.e. p + n + 1 ≤ 2f.

8. `p1_full` (criticality is free). Induction on Σ_t |A_t|: if some incidence b0 ∈ A_t0 has no tight witness, the
   family A' (b0 deleted from A_t0) still satisfies HP — a violating S would have c'(S) = c(S) + 1 = |S| + 1 with t0
   newly counted, hence b0 ∉ S, |A_t0 − S| = 2 and c(S) = |S|, a witness — and a solution for A' is a solution for A.
9. Lemma S in Lean (`ser_connected`, `ser_bip`, `ser_forest`, `ser_lift`, `ser_pathCover`, `ser_reduction`), for ALL
   graphs: x ~ y of degree 2 with outer neighbours a ≠ b, ab ∉ E; G' = G − {x,y} + ab on the subtype
   `{z // z ≠ x ∧ z ≠ y}`. (S1) G' connected: collapse x ↦ a, y ↦ b and use 1. (S3) b(G) ≤ b(G') + 2: keep the
   colouring of a maximum bipartite set B; if x, y ∈ B the colours of a, b differ; otherwise drop a.
   (S4) f(G') + 2 ≤ f(G): F = F' + x + y is acyclic, every edge is a bridge by the collapsing maps
   (x,y) ↦ (a,b), (b,b), (a,a) or by isolating {x}, {y}, {x,y}; done on spanning subgraphs to avoid nested subtypes
   (`p1_span_acyclic`, `IsAcyclic.comap`). (S2) p(G) ≤ p(G') + 1: every path of G' lifts to a path of G on the same
   vertices with x, y inserted iff it uses the edge ab (`ser_lift`, induction on the walk); lift a minimum cover and
   add the path x–y if no path used ab. In `main` the series reduction is applied in the 2-connected non-bipartite
   branch with the vertex-number induction hypothesis (G' has n − 2 ≥ 2 vertices).

## Tests

* The Lean form of P1 WITHOUT the criticality hypothesis (so a stronger statement than H1) was transcribed literally to a brute-force program (`code/r3lean/p1_leanform_check.py`,
  ALL families, including empty and one-element sets, up to permutation of T):
  (|T|,|B|) = (1,4), (2,5), (3,5), (3,6), (4,5): 16 / 528 / 5,984 / 45,760 / 52,360 families, 11 / 311 / 1,916 /
  26,844 / 3,216 with HP, every v: 0 failures. (The R2 tests of P1 — all families up to 6x7, Theorem S for |T| ≤ 5 —
  are tests of the same statement.)
* The graph-level lemmas 2, 3, 5 are the Lean versions of Lemma HPF, Lemma D, Theorem R (R2: tested on all connected
  bipartite graphs n ≤ 12, every minimum FVS).

* Criticality (`code/r3lean/p1_critical_stats.py`, all families up to permutation of T): HP / critical counts
  (2,5): 311 / 45; (3,5): 1,916 / 195; (3,6): 26,844 / 870; (4,5): 3,216 / 315; "tight witness exists ⟺ deleting b
  destroys HP" checked on every incidence: 0 mismatches. So H1 quantifies over roughly a tenth (or less) of the HP
  families.
* Lemma S itself: exhaustive tests of R2 (all connected graphs n ≤ 9, 6,297 configurations at n = 9).

## What this buys

* A proof of H1 (P1) in Lean now closes the whole bipartite case of Conjecture 40 with no graph theory left to do,
  and the statement is small (882 characters) and self-contained.
* By-products usable elsewhere (all `private` in the file, copy them): linear forest ⟹ path cover
  (`p1_linear_forest_cover`), the reachability-collapsing lemma, the exchange lemma.
