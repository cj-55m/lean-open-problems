Step Erdos23.erdos_23.R2.H2: hypothesis H2 (elementary max-cut bound) of reduction Erdos23.erdos_23.R2.
H2 is verbatim identical to R1.H2; the proof reuses the merged R1.H2 proof (credit @JamesSlash) with only the import/namespace renamed.
Argument: for an edge uv, S -> S symmDiff {u} swaps sets keeping u,v on one side with those separating them, so each edge is one-sided for half of all 2^n sets; averaging gives some S with at most |E|/2 one-sided edges.
Checked against the locally built OMAReductions.R_Erdos23_erdos_23_R2: 0 errors, 0 sorry, axioms [propext, Classical.choice, Quot.sound].
Pending: submit only after the R2 reduction PR merges.
