**arxiv-1807.06436.R1: the "only if" half of the Levene–Oblak–Šmigoc conjecture, proved; the "if" half split at 7 vertices**

Statement (Conjecture 1.2, arXiv:1807.06436): q(G) + q(Gᶜ) ≤ n + 2 holds if and only if G is not isomorphic to P4, P5, P5ᶜ or T22.

Proved in Lean (fully, no hypotheses used): if G is isomorphic to P4, P5, P5ᶜ or T22, then q(G) + q(Gᶜ) > n + 2.
- Annihilation lemma (`aeval_prod`, `pow_entry_eq_zero`, `q_ge_of_entry`): a real symmetric matrix is killed by the product of (X − r) over its distinct eigenvalues (spectral theorem). So if the (u,v) entry of A^d is nonzero while the (u,v) entries of A^0, ..., A^(d−1) are 0, A has at least d+1 distinct eigenvalues. This is the unique-shortest-path bound of Ahmadi, Alinaghipour, Cavers, Fallat, Meagher, Nasserasr, "Minimum number of distinct eigenvalues of graphs", ELA 26 (2013), Thm 3.2, specialised to the cases used here.
- Concrete bounds: q(P4) ≥ 4, q(P4ᶜ) ≥ 4 (P4ᶜ ≅ P4), q(P5) ≥ 5, q(P5ᶜ) ≥ 3, q(T22) ≥ 4, q(T22ᶜ) ≥ 4. Each is obtained by computing the zero pattern of A^j entries for an arbitrary A in S(G). The sums 8 > 6, 8 > 7, 8 > 7 and 8 > 7 violate n + 2.
- Isomorphism invariance (`q_iso`, `iso_compl`, `card_iso`): q is invariant under graph isomorphism between Fin n and Fin m (via reindexing and `charpoly_reindex`). Isomorphisms pass to complements and force n = m.

Hypotheses (the open "if" direction):
- H1: every graph on n ≤ 7 vertices that is not isomorphic to one of the four exceptional graphs satisfies q(G) + q(Gᶜ) ≤ n + 2. The source paper verified this (it checks all graphs on at most 7 vertices). It is not formalised here.
- H2: every graph on n ≥ 8 vertices satisfies q(G) + q(Gᶜ) ≤ n + 2. This is open. All exceptional graphs have at most 5 vertices, so H2 has no exceptions. The paper proves it for trees, unicyclic graphs and graphs with q(G) ≤ 4.

Significance: moderate. It machine-checks one half of the conjectured characterisation, along with a reusable spectral lemma (the distinct-eigenvalue lower bound from a nonzero power entry). It isolates the open content exactly as the case n ≥ 8. Both directions proved here were already known on paper.

Evidence: oma_check_reduction.sh arxiv-1807.06436.R1 gives VERDICT: PASS (lint ok, compiles, axioms propext, Classical.choice, Quot.sound). The file has 372 lines, no sorry, and no defs besides H1 and H2.
