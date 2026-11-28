Proved inside `main` (machine-checked, 0 sorry, standard axioms): Kelly's lemma that a hypomorphism preserves every vertex degree (`deg_hyp`, via the card identity sum_u deg_{G-v} u + 2 deg v = sum deg, summed over the deck with n >= 3), and its corollary that regular graphs are reconstructible (`regular_case`): one card isomorphism G-v -> H-sigma(v) extends by v -> sigma(v), since u ~ v iff deg_{G-v} u = d - 1.
Literature: P. J. Kelly, Pacific J. Math. 7 (1957); F. Harary (1964); J. A. Bondy, A graph reconstructor's manual (1991), Sections 4-5.
The complement trick (G, H hypomorphic implies their complements are hypomorphic) is also proved, so H1 is used for both G and its complement.
H1: disconnected graphs on >= 3 vertices are reconstructible (classical theorem of Kelly; listed as solved in Formal Conjectures as reconstruction_conjecture.variants.disconnected).
H2: the remaining open case: G not regular, G connected, and its complement connected.
So the conjecture reduces to non-regular graphs that are connected and whose complement is also connected (H1 is a known result, so H2 is the only open input).
Numeric evidence: the full conjecture has been checked by computer for all graphs with at most 11 vertices (McKay 1997), which covers H2 in that range.
