# s200 LIT_2 — literature-type sufficient conditions for WOWII Conj 40 (Chvátal–Erdős sharpened, degeneracy, treewidth)

Agent: s200 w40_LIT_2 (2026-11-28). Work dir (all scripts/outputs): `attempts/swarm200/w40_LIT_2/`.
**Overall status: Conj 40, H1, H2 remain OPEN.** This file contains two PROVED sufficient conditions (Theorems A, B), one
CONJECTURED inequality with exhaustive tests (BT / LP) and its conditional consequence (Theorem C), and coverage data showing
exactly where every known "theorem from the literature" stops. No dead end of STATE §5 is revisited.

Notation: G connected, n >= 2; p path cover number, f max induced forest, b max induced bipartite, alpha independence number,
kappa vertex connectivity, nu matching number, tau = n - f, l = n - p (max number of edges of a linear forest), dg = degeneracy
(max over subgraphs H of delta(H)), tw = treewidth, sc = scattering number. Conj 40: p + b + 1 <= 2f; bipartite: l >= 2 tau + 1 (STATE §0).

External theorems used (cited, not re-proved): Chvátal–Erdős 1972 (alpha <= kappa, n >= 3 => Hamiltonian); Ore 1960 (sigma_2 >= n,
n >= 3 => Hamiltonian); König (bipartite: alpha = n - nu). Everything else is proved here.

---------------------------------------------------------------------------------------------------------------------------
## Theorem B (PROVED) — sharpened Chvátal–Erdős condition

**Statement.** Let G be connected, n >= 2. If p = 1, or  b + alpha + 1 <= 2f + kappa,  then p + b + 1 <= 2f.
More precisely, for every connected G with p >= 2:   2f - p - b - 1 >= (2f + kappa) - (b + alpha + 1).

**Proof.**
(1) f >= alpha + 1: take a maximum independent set I and a vertex v outside I (G has an edge); every edge of G[I + v] contains v,
    so G[I + v] is a star plus isolated vertices. (sufficient_conditions.md (a).)
(2) p = 1: a maximum induced bipartite subgraph has a colour class of size >= ceil(b/2), an independent set; so alpha >= ceil(b/2) and by (1)
    2f >= 2 ceil(b/2) + 2 >= b + 2 = p + b + 1.
(3) p >= 2: then alpha > kappa (if alpha <= kappa, G is K_2 or, for n >= 3, Hamiltonian by Chvátal–Erdős, so p = 1). Put m = alpha - kappa >= 1 and let
    G+ be G plus m new vertices, each adjacent to all other vertices of G+. G is not complete (a complete graph has alpha = 1 <= kappa), so G+ is not
    complete. An independent set of G+ containing a new vertex is a singleton, so alpha(G+) = alpha. A separator S of G+ contains every new vertex (a new
    vertex outside S is adjacent to everything left) and S ∩ V(G) separates G, so |S| >= m + kappa; a minimum separator of G plus all new vertices attains
    this. Hence kappa(G+) = kappa + m = alpha. n(G+) >= 3, so G+ has a Hamiltonian cycle; deleting the m new vertices from it leaves at most m paths covering V(G).
    Hence p <= alpha - kappa and  p + b + 1 <= alpha - kappa + b + 1 <= 2f  under the hypothesis.  ∎

**Bipartite form.** b = n and alpha = n - nu (König), so the hypothesis reads  **nu + kappa >= 2 tau + 1**.

**Relation to earlier lemmas.** sufficient_conditions.md (f) (hypothesis b <= alpha + kappa + 1) is the special case obtained by throwing away
2f >= 2 alpha + 2; Theorem B keeps f. The difference is decisive on the residual domain (table below): (f) covers 0 graphs of every H1-domain list,
B covers all of them up to n = 18.

**Corollary B1 (PROVED, shape of a counterexample).** A counterexample G to Conj 40 satisfies p >= 2 and b + alpha >= 2f + kappa.
A minimal one is 2-connected with p > sc (merged Lean reduction), hence b + alpha >= 2f + 2; if bipartite: 2 tau >= nu + kappa >= nu + 2, i.e.
f <= n - (nu + 2)/2 and (with f >= alpha + 1 = n - nu + 1)  nu >= kappa + 2, tau >= (nu + kappa)/2.

**Corollary B2 (computer-assisted, TESTED/PROVED-by-computation; re-derives known ranges by literature theorems only).**
"p <= sc" (Lean-merged scattering condition) or Theorem B holds for: every connected graph with n <= 9 (273,192 graphs), every connected
bipartite graph with n <= 13 (2,241,730 at n = 13), every graph of the complete n = 12 residual domain `code/cx2_dom_n12.g6` (1,214,810 2-connected graphs
with p > sc: ALL satisfy Theorem B, margin 2f + kappa - b - alpha - 1 in {0,...,6}), the complete n = 14 H1 domain (40 graphs, margin 2), all 4,224 / 7,508
listed H1-domain graphs at n = 16 / 18 (margins {1,3} / {0,2}) and the 64 H2 graphs at n = 18 (margins {3,5}).

**Where B stops (TESTED).** First domain graphs violating the hypothesis of B (margin -1 in all cases; they still satisfy Conj 40):
* non-bipartite, n = 13: `LUjaB?KzC]g@OI`, `Li?iWDGkgCHjRd` (p = 2, f = 8, b = 11, alpha = 7, kappa = 2, slack 2 — members of the CX2.1 slack-2 family);
  also one graph each at n = 14 and n = 16 (g6 strings in `out/misc_lists.txt`, lines DOM_UNCOV).
* bipartite (H1 domain), n = 20: 180 of the 4,916 graphs of `code/cx2_h1dom_n20_grown.g6`, e.g. the first DOM_UNCOV line of `out/h1dom20_a.txt`
  (p = 2, f = 14, alpha = 10, kappa = 2, slack 5).
Reason: in the domain p = 2 while alpha - kappa grows like n/2 - 2; Chvátal–Erdős is far from tight there (margin of B decreases by 1 per two vertices in
the grown H1 families: 2, 1, 0, -1 at n = 14, 16, 18, 20). So B cannot prove H1; it proves it only for tau <= (nu + kappa - 1)/2.

---------------------------------------------------------------------------------------------------------------------------
## Theorem A (PROVED) — degeneracy

**Statement.** Let G be connected bipartite, n >= 2. Then (i) tau >= dg - 1 (any graph); (ii) l >= 2 dg - 1.
Consequently **Conj 40 holds for every connected bipartite graph with tau = dg - 1** (equivalently tau <= dg - 1).

**Proof.** Let d = dg >= 1 and H a subgraph of G with delta(H) >= d.
(i) Let T be a feedback vertex set of G. If V(H) ⊆ T then |T| >= |V(H)| >= d + 1. Otherwise H - T is a non-empty forest and has a vertex x of degree <= 1
    in H - T; x has >= d neighbours in H, so >= d - 1 of them lie in T. Hence tau >= d - 1.
(ii) Let P = x_1 x_2 ... x_m be a longest path of H. Every H-neighbour of x_1 lies on P (else P extends). H is bipartite, so every neighbour of x_1 is some
    x_j with j even. x_1 has >= d neighbours, at distinct even indices, so the largest index is >= 2d; thus m >= 2d and P has >= 2d - 1 edges.
    A path of H is a linear forest of G, so l >= 2d - 1.
If tau <= d - 1 then l >= 2d - 1 >= 2 tau + 1, which is the bipartite form of Conj 40.  ∎

Sharpness: K_{d,d} (tau = d - 1, l = 2d - 1). Coverage (TESTED): tau = dg - 1 for 643 / 983 connected bipartite graphs with n <= 9, 1,705 / 4,032 (n = 10),
6,784 / 25,598 (n = 11), 29,460 / 212,780 (n = 12); in the n = 14 H1 domain: 0 of 40 (tau = 3, dg in {2,3}). So A, like B, misses the hard core.

---------------------------------------------------------------------------------------------------------------------------
## Conjecture BT / LP (CONJECTURED; TESTED exhaustively n <= 12) and Theorem C (conditional, PROVED implication)

**BT ("bipartite Birmelé").** Every bipartite graph with tw >= 2 has a cycle of length >= 2 tw.
**LP (weaker).** Every bipartite graph with tw >= 1 has a path with >= 2 tw vertices (2 tw - 1 edges).
BT => LP (a cycle of length 2tw contains a path with 2tw vertices; tw = 1 needs one edge). Birmelé's theorem gives only circumference >= tw + 1 (all graphs);
I do not know BT in the literature — it must be treated as open. K_{k,N} is extremal for both (tw = k, circumference 2k).
Since dg <= tw, LP would strictly generalise Theorem A(ii).

**Theorem C (conditional).** tau >= tw - 1 for every graph [PROVED: G - T is a forest, tw <= 1; adding T to every bag gives width <= tau + 1].
Hence LP => Conj 40 for every connected bipartite graph with **tau = tw - 1**:  l >= 2 tw - 1 = 2 tau + 1.

**TESTED.** BT, LP and A(ii) (l >= 2dg - 1): all connected bipartite graphs with 2 <= n <= 12 (243,393 graphs), 0 failures (exact subset-DP treewidth,
Hamiltonian-path DP for longest path/circumference; single implementation, sanity-checked on K_{3,3}, Q_3, C_6). The class tau = tw - 1 contains
941 / 983 (n <= 9), 3,637 / 4,032 (n = 10), 21,888 / 25,598 (n = 11), 169,333 / 212,780 (n = 12) of the connected bipartite graphs, but only 2 of the 40
graphs of the n = 14 H1 domain (tau = 3; tw = 2: 18 graphs, tw = 3: 20, tw = 4: 2).
So even a proof of BT would not close H1: on the domain tau exceeds tw - 1.

---------------------------------------------------------------------------------------------------------------------------
## Other classical bounds tested as sufficient conditions (each PROVED sufficient, trivially; coverage TESTED)

* **Ore**: p <= max(1, n - sigma_2), sigma_2 = min degree sum of a non-adjacent pair (join k = n - sigma_2 universal vertices, apply Ore's theorem, delete them).
  Condition: p = 1 or n - sigma_2 + b + 1 <= 2f. 0 violations of the inequality itself (all runs below). Coverage: 771,252 / 1,214,810 of the n = 12 domain,
  76,246 / 212,780 connected bipartite n = 12, 0 / 16,648 of the H1-domain lists n = 16, 18, 20 (so nothing beyond B there).
* **Gallai–Milgram alone** (p <= alpha): condition alpha + b + 1 <= 2f. Covers 1,204,336 / 1,214,810 of the n = 12 domain but only 81,607 / 212,780 bipartite n = 12 and 9,378 / 16,648 of the H1 lists n = 16–20 (always a subset of B).
* **Alon–Kahn–Seymour** f >= sum_v min(1, 2/(d(v)+1)): condition 2 ceil(sum) >= p + b + 1. Covers 888,085 / 1,214,810 (n = 12 domain), 6 / 40 (H1 n = 14),
  326 / 4,224 (n = 16), 0 at n = 18, 20: the AKS bound is too far below f on the H1 domain (those graphs have many degree >= 3 vertices but f ~ 0.7 n).
* **Berge–Linial (k = 2) path-partition theorem** (Berger–Hartman): some path partition has sum_P min(|P|, 2) <= alpha_2 = b. It involves b, but for bipartite G
  it is vacuous (all singletons), and in general it bounds p only by (b + #singletons)/2; no route to 2f - b - 1. Not pursued (no test needed).
In every exhaustive list, "none of SC, (f), A, B, AKS" = 0 graphs up to n = 13 bipartite / n = 12 domain; the first graphs covered by NO literature
condition are the B-failures listed above (n = 13 non-bipartite, n = 20 bipartite).

---------------------------------------------------------------------------------------------------------------------------
## Coverage table (reproducible)

| list | graphs | SC (p <= sc) | (f) | **B** | B or SC | A | AKS | none |
|---|---|---|---|---|---|---|---|---|
| all connected n = 9 | 261,080 | 260,433 | 215,953 | 260,984 | all | – | 219,401 | 0 |
| connected bipartite n = 12 | 212,780 | 212,704 | 161 | 172,821 | all | 29,460 | 89,249 | 0 |
| connected bipartite n = 13 | 2,241,730 | 2,241,335 | 227 | 1,962,336 | all | (not computed) | 577,873 | 0 |
| domain n = 12 (2-conn, p > sc; complete) | 1,214,810 | 0 | 863,184 | **all** | all | – | 888,085 | 0 |
| H1 domain n = 14 (complete) | 40 | 0 | 0 | **all** (margin 2) | all | 0 | 6 | 0 |
| H1 domain list n = 16 | 4,224 | 0 | 0 | **all** (margin 1, 3) | all | – | 326 | 0 |
| H1 domain list n = 18 | 7,508 | 0 | 0 | **all** (margin 0, 2) | all | – | 0 | 0 |
| H1 domain list n = 20 | 4,916 | 0 | 0 | 4,736 (margin -1: 180) | 4,736 | – | 0 | 180 |
| H2 family n = 18 | 64 | 0 | 0 | **all** (margin 3, 5) | all | – | 64 | 0 |
| misc domain lists (ann, bbv, sa, twogadget, …) | 173 | 0 | 28 | 167 | 167 | – | 59 | 6 |

Reproduction (work dir `attempts/swarm200/w40_LIT_2/`): `lit2_cov.cpp` (+ `lit2_lib.h` = copy of `code/cx2_lib.h`), `lit2_cov2.cpp` (adds Ore / Gallai–Milgram
columns); `lit2_run1.sh` (n <= 11, domain n = 10, 12, list heads), `lit2_run2.sh` (full lists n = 16, 18, 20, misc, bipartite n = 12 with tw, bipartite n = 13 in
5 parts), `lit2_run3.sh` (Ore/GM columns, tw data on H1 n = 14), `lit2_run4.sh` (bipartite n <= 9 and n = 10..12 with tw tests), `lit2_run5.sh` (all connected n <= 8, plus a direct check f >= ceil(AKS sum): 0 failures). Outputs in `out/`.
Each run also re-checks Conj 40 itself (`viol=0` everywhere), Chvátal–Erdős path form p <= max(1, alpha - kappa) (`CEfail=0`) and Ore form (`fail=0`).

---------------------------------------------------------------------------------------------------------------------------
## Where it breaks / what this says about the open core

1. All three "width" parameters give tau from BELOW (tau >= dg - 1, tau >= tw - 1) and path length from below, so they prove the conjecture only when tau
   sits at its lower bound. The H1 domain has tau = 3 with tw = 2: the feedback number there is not explained by a dense/large-width piece, so no
   min-degree or treewidth path theorem can reach 2 tau + 1.
2. Path-cover upper bounds from the literature (Gallai–Milgram, Chvátal–Erdős, Ore) are all of the form p <= alpha - (something); the domain has p = 2 and
   alpha ~ n/2, so they are wasteful by ~n/2 and survive only while 2f - b - alpha is large (bipartite: f - n/2 - alpha/2, i.e. tau small against nu).
   B is the best possible statement of this type (it uses the exact f) and dies at n = 20 (bipartite) / n = 13 (non-bipartite).
3. No candidate inequality tested here was refuted (BT, LP hold to n = 12), but none implies H1.

## Next step suggested
Prove BT (bipartite graphs: circumference >= 2 tw) — it looks like a genuine, clean, possibly new extremal statement (Birmelé-style induction on a
2-connected bipartite graph with a longest cycle; K_{k,N} extremal). It would give Conj 40 for ~80% of small bipartite graphs in one stroke, though not H1.
For H1 itself the literature route is exhausted: a usable bound must control p by a toughness-type quantity (sc) rather than by alpha.
