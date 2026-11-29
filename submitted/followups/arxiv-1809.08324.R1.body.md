**arxiv-1809.08324.R1: the Seymour–Spirkl bipartite short-cycle conjecture, with the paper's cases k = 1 and k = 2 machine-checked; the open part is k ≥ 3 with 2α + β ≤ 1**

Literature: P. Seymour and S. Spirkl, "Short directed cycles in bipartite digraphs", arXiv 1809.08324 (Combinatorica 2020). Conjecture 1.5 is the statement; the paper proves k = 1 and k = 2, and also weaker versions for k = 3, 4 (a sufficient condition of the form α+β > 2/(k+1)) and the symmetric conjecture for k = 1, 2, 3, 4, 6; those extra results are not formalized here. The conjecture implies Caccetta–Häggkvist.

What this file proves in Lean (no sorry):
- `digon` (k = 1): if α + β > 1 and the degree bounds hold, there are a, b with r a b and s b a (a digon). Proof: count pairs over A × B; with no digon, β|A||B| + α|A||B| ≤ |A||B|.
- `four` (k = 2): if 2α + β > 1 (and β > 0), there is a closed walk a0 b0 a1 b1 a0. Proof: a double count, not the paper's argument. Shrink each out-set of a to O_a with |O_a| = q = ⌈β|B|⌉. Let N(a,a') = #{b ∈ O_a : s b a'}. With no closed walk of length 2 or 4, N(a,a') + N(a',a) + |O_a ∩ O_a'| ≤ q for every ordered pair. Summing, and applying Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`) to f(b) = #{a : b ∈ O_a}, gives 2α ≤ 1 − q/|B| ≤ 1 − β, a contradiction.
- `main : H1 → H2 → main`: k = 1 comes from `digon`. For every k ≥ 2 with 2α + β > 1, `four` gives a witness with j = 2. The rest of the range goes to H1 or H2. With 2α + β ≤ 1, the case k = 2 is vacuous.

Hypotheses (both are the conjecture restricted to the range not covered by the k = 1, 2 arguments proved here; part of H1 is covered by the paper's weaker k = 3 result):
- H1: k = 3, α, β > 0, 3α + β > 1 and 2α + β ≤ 1; then there is a closed walk of length 2j for some j ≤ 3.
- H2: every k ≥ 4, α, β > 0, kα + β > 1 and 2α + β ≤ 1; then there is a closed walk of length 2j for some j ≤ k.
Both hypotheses are weaker than the corresponding cases of the conjecture, because they add the assumption 2α + β ≤ 1. They use the same definitions as the statement: the conclusion is the statement's ∃ j, 1 ≤ j ≤ k, a, b sequences.

Evidence:
- Site lint (tools/lint.py, type reduction): ok.
- Gate: VERDICT: PASS. Axioms of `OMA.R_arxiv_1809_08324_R1.main`: propext, Classical.choice, Quot.sound.
- Caveat: the gate needs a statement olean that the local checkout lacks. The statement module OMAStatements.S_arxiv_1809_08324 is missing from oma/.oma/formal-conjectures, so the stock gate fails at the import. We compiled oma/statements/arxiv-1809.08324.lean unchanged to a scratch olean. The gate ran with that olean first on LEAN_PATH; the script was otherwise identical.
- Independent check: the same body with the statement pasted in (int_R1_inline.lean) compiles with errors=0. Its one sorry is the statement's own `main`.
