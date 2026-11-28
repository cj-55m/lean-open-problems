REFEREE: false — (R3 referee 1) ONLY the two "PROVED implications" (i) and (ii) under Claim X; N1-N11 are correct (every witness re-checked by my own brute force, code/referee1_r3/ref1_r3_checks.py) and Claim X itself stays CONJECTURED. (i) "X(n) => P1-Ham at every v lying in no proper tight set (take any w)" is not justified: X needs a w lying in no tight set that avoids v, and such a w need not exist — {012},{013},{023}, v = 0: v is in no proper tight set but every w != v lies in a tight pair avoiding v (4 such (system,v) at n = 4, 390 at n = 5; ref1_r3_claimx_i.py). Only (iii) is a valid implication. (ii) "inside a minimal tight K containing v, X gives E_K(v,a) for every a" is not justified: minimality of K among tight sets CONTAINING v does not exclude tight J subset K with a in J, v not in J (e.g. {01},{023},{234},U on 5 points, v = 2, K = {0,2,3,4}, J = {0,3}; 7,260 of 46,620 triples at n = 5 have the X-hypothesis failing, ref1_r3_claimx_ii.py). The conclusions E_K(v,a) were true in every tested case (0 failures, n <= 5), so (ii) is TESTED, not proved.
# p1open_refuted_and_claimX — what the cycle-opening / tight-set induction can NOT be, with explicit witnesses; and one surviving two-ended conjecture (Claim X)

Author: R3 agent "p1-cycle-opening", 2026-11-27. Setting and notation: `p1open_ham_form.md` (star-system: |T| = |B| − 1, f(J) >= |J| − 1 for all J;
tight J: |J| >= 2, f(J) = |J| − 1; T_J = labels meeting J twice; E(v,w) = "there is a rainbow Hamiltonian path from v to w").
Sets are written as strings of points, U = the whole point set. Each negative item is PROVED by the explicit witness given (all witnesses were found
and re-checked by the programs named; small ones can be checked by hand). Claim X is TESTED / CONJECTURED only. P1 is NOT proved.

## A. Refuted statements (PROVED false)

N1. **"The quotient of a star-system by a tight set is a star-system."** False. Labels U = {0123}, {02}, {13} on B = {0,1,2,3} form a star-system;
    J = {0,1} is tight with T_J = {U}; the quotient (B/J, T − T_J) has points j, 2, 3 and labels {j2}, {j3}: the pair {2,3} is uncovered.
    Reason in general: a label of T_J may be the only label meeting some K' ⊆ B − J twice. Only the restriction to J is a star-system (F3), not the
    outside. Consequently "path of the quotient from j*, then a path of J from the port" is not available, and in this example every Hamiltonian path
    from 0 (0-2-3-1, 0-2-1-3) has J = {0,1} non-contiguous.
N2. **"A critical star-system has a 2-label / a pendant vertex / a chain of tight sets of all sizes."** True for n <= 5, false at n = 6:
    {045}, {0134}, {135}, {025}, {1234} (critical, no 2-label, no tight 5-set). 3 of the 53 critical classes at n = 6 have no 2-label.
N3. **"The first label, or the second vertex, of the path from v can be prescribed."** False: {012}, {01}, v = 0: the only path is 0-1-2 with
    first label {01}.
N4. **Naive rotation closure.** For a family with n − 1 labels and a root v take all cycle-minimal degree-<=2 systems (path from v + cycles), Z = the
    set of far ends of the path, CYC = the union of the cycle vertices. In the 8,945 pairs (family, v) with n = 5 that have such a system but no
    Hamiltonian path from v (104 at n = 4), NONE of J = Z, J = Z ∪ CYC, J = CYC violates ★, and J = Z ∪ CYC ∪ {v} does in only 600; a violating
    set inside Z ∪ CYC exists in 7,645 of them, one containing Z in 8,885. (closure_test.cpp.) Smallest picture: {01},{01}, v = 2: Z = {2},
    CYC = {0,1}, the violated sets are {0,2} and {1,2} — an end plus an "independent" part of the cycle, Chvátal–Erdős style, not the closure itself.
    Lemma Z explains why: Hall-type alternating closures are always exactly tight.
N5. **Prefix invariants.** State = (visited prefix from v, current end u, used labels), R = unvisited points.
    INV: every K ⊆ R (u not in K, |K| >= 2) is met twice by >= |K| − 1 unused labels [+ every unused label meets R ∪ u twice].
    INV is not sound: at n = 5 there are 5,690 reachable INV-states with no completion (24 at n = 4), e.g. labels {03}, {013}, U, prefix 1-U-2
    (the end 2 lies in no unused label). (inv_test.cpp, mode 1.)
N6. **Claim Y** ("in a ★-family with n labels on n points, for every label W there is a rainbow Hamiltonian path avoiding W that starts in W"):
    false, {01},{01},{012}, W = {012}. (claimy.cpp: 110 failures at n = 4.)
N7. **Claim XW** ("if no tight K has W ⊆ K ⊆ B − v then some path from v ends in W"): false for |W| >= 2: {03}, {023}, U, v = 2, W = {0,3}
    (every path from 2 ends at 1). (claimxw.cpp: 24 failures at n = 4.)
N8. **Claim X+** (Claim X below with the ★ hypothesis kept only on sets containing w): false: {12}, {13}, U, v = 0, w = 1. (claimxp.cpp.)
    Likewise "★ on the sets containing r implies a Hamiltonian path from r" is false (same family, r = 1).
N9. **One-step closure of the hypothesis of Claim X.** Hyp(v,w) := ★ and f(K) >= |K| for all K containing w, not v, |K| >= 2.
    "There is a first edge (v,u,t) such that (B − v, T − t) satisfies Hyp(u,w)" fails: {12}, {012}, U, v = 3, w = 0 (1,920 failures at n = 5);
    "there is a last edge (u,w,t) such that (B − w, T − t) satisfies Hyp(v,u)" fails: {012}, {023}, {123}, v = 3, w = 2 (3,280 failures at n = 5).
    (stepx.cpp, stepx2.cpp.)
N10. **Tight terminal segment.** "If G(v) = ∅ then some tight K ⊆ B − v is the terminal segment of a Hamiltonian path from v": true for n <= 5,
    false at n = 6 for 2,340 pairs, e.g. {01}, {013}, {45}, {02345}, {12345}, v = 2. (termseg.cpp.)
N11. **Initial segment through a minimal tight set.** "If G(v) = ∅ then for some inclusion-minimal tight set K containing v (K != B) a
    Hamiltonian path from v has K as initial segment": fails for 80 of the 1,100 bad pairs at n = 5 (for every minimal K the outer system
    (B − K) + k*, labels outside T_K, has no Hamiltonian path from k* leaving K at a point != v), e.g. {01}, {034}, {134}, U (5 points), v = 3;
    and the outer system is a star-system for some minimal K in only 450 of the 1,100. (minK.cpp.)

## B. What survives (TESTED, not proved)

**Claim X (CONJECTURED).** Let (B,T,A) be a star-system and v != w. If no tight set contains w and avoids v, then E(v,w): there is a rainbow
Hamiltonian path from v to w.
Tested: all star-systems with n <= 6 (668,988 systems at n = 6; 5,359,800 ordered pairs satisfying the hypothesis; 0 failures; claimx.cpp), and
random star-systems obtained by random incidence deletion from the universal system, 3,000 with n = 7 and 600 with n = 8 (41,274 hypothesis pairs,
0 failures; randx.cpp). The two-sided form: if E(v,w) fails then v and w are separated both ways by tight sets.
What X would give (PROVED implications): (i) X(n) => P1-Ham at every v that lies in no proper tight set (take any w); (ii) inside an
inclusion-minimal tight set K containing v, X gives E_K(v,a) for EVERY a in K − v (tightness of subsets of K is the same in K and in B);
(iii) X(n) => P1-Ham at v unless the tight sets avoiding v cover B − v. X does not imply P1 (see N9–N11 for the routes that fail).

**Segment observation (TESTED, n <= 6 exhaustive, seg2.cpp).** For every star-system and every v with G(v) = ∅ (296,802 pairs at n = 6) there is a
proper tight K and a Hamiltonian path from v in which K is a contiguous segment using exactly T_K inside K, and K can always be taken either
initial (v in K) or terminal (v not in K); neither alternative alone suffices (no initial: 33,312 pairs; no terminal: 2,340).

**P1+ (CONJECTURED, surplus / Berge form).** Any family with ANY number of labels and f(J) >= |J| − 1 for all J has a rainbow (Berge) Hamiltonian
path from every v. This is not a formal consequence of P1 (the family need not contain a star-system with n − 1 labels: {01},{02},{12}).
Tested: all families with (n, k) = (3, <=5), (4, <=6), (5, 5), (5, 6): 258,986 ★-families at (5,6), of which 16,557 contain no exact star-subfamily;
0 failures (p1plus.cpp). P1+ is hereditary under restriction to every J ⊆ B.
