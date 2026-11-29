Reduction of Byun-Poznanović Conjecture 1.1 (arXiv:2604.14639). The l = 1 case of part (a) is proved here in full, for every m and every real a > 0.
- Proved inside `main` (`unimodal_l1`): for l = 1, the sequence x_r = (sum_{i<=r} C(m,i) a^i) / (1+a)^r is unimodal for every m and every real a > 0. This is the theorem of Byun-Poznanović, arXiv:2305.16631, which generalises Glasby-Paseman (l = a = 1). The proof is now machine-checked.
- Proof: the denominator equals (1+a)^r, so x_r <= x_{r+1} iff a*S_r <= T_{r+1}, with T_i = C(m,i) a^i. When a(m-r-1) > (a+1)(r+2), a geometric-ratio induction S_k (D-r) <= T_k D, with D = a(m-r+1), shows the sequence increases. Otherwise T_{r+2} <= (a+1) T_{r+1}, so once the sequence decreases it keeps decreasing. The first index where it decreases (Nat.find) is the unimodal witness.
- H1: part (a) for l >= 2, the open remainder of (a).
- H2, H3, H4: parts (b), (c), (d), copied unchanged.
- Numeric evidence for the open hypotheses (from the statement's notes): exact rational computation with a in {1/10,...,50}, l <= 6 and m <= 45 found no failure of (a) or (c). (d) was checked numerically for several (l, a).
- Honest scope: this proves only the l = 1 part of (a) and does not touch (b), (c) or (d).
