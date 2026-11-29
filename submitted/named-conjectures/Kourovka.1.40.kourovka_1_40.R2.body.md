**Kourovka.1.40.kourovka_1_40.R2: Kemkhadze's question reduces to the non-nilpotent, non-direct cases. Fitting's theorem is proved.**

Proved inside: (1) `fitting_class`, Fitting's theorem (Fitting 1938; Robinson, A Course in the Theory of Groups, 5.2.8). If H and K are normal, H ⊔ K = G, H.lowerCentralSeries c = ⊥ and K.lowerCentralSeries d = ⊥, then γ_{c+d}(G) = ⊥. So G is nilpotent of class at most c+d. The proof works with G-level series. Each γ_n(G) lies in the join, over a+b = n+1, of H'_a ⊓ K'_b, where H'_0 = G and H'_{a+1} = γ_a(H). The commutator-with-a-join steps go through `iSup_induction` with a normal target. This theorem is not in Mathlib.
(2) Nilpotent implies Engel: [x,_n y] ∈ γ_n(G).
(3) `direct_case`: if H ⊓ K = ⊥, then H and K commute elementwise and G is the image of H × K under `noncommCoprod`. An Engel group's direct product with another is Engel (take n1 + n2; once [x,_m y] = 1, it stays 1), and so is its homomorphic image.
H1 covers the remaining case where neither H nor K is nilpotent (with H ⊓ K ≠ ⊥). H2 covers the mixed case: H is nilpotent, K is Engel but not nilpotent, and H ⊓ K ≠ ⊥. The symmetric mixed case is derived from H2 inside main. Both are open: they are the remaining cases (they still contain some easier subcases, e.g. H ⊓ K central, or G finite).
Significance: modest. Fitting's theorem and the direct-product case are textbook. The value is that Fitting's theorem is now machine-checked (it is absent from Mathlib) and that the open core is isolated precisely.
Numeric evidence: not applicable, since this is a structural result proved for all groups.
Gate: oma_check_reduction.sh Kourovka.1.40.kourovka_1_40.R2 gives VERDICT: PASS (axioms: propext, Classical.choice, Quot.sound).
