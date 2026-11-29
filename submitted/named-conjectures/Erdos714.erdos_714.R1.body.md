**Erdos714.erdos_714.R1: the r = 2 case (ex(n; K_{2,2}) >> n^{3/2}) proved; the problem reduced to r = 3 (known) and r >= 4 (open)**

Proved inside (`case_two`): ex(n; K_{2,2}) >= n^{3/2}/64 for every n >= 16. This is the classical lower bound of Klein, Erdős–Rényi–Sós [ERS66] and Brown [Br66] (true asymptotics ex(n; C4) ~ n^{3/2}/2).
Construction (`graph_bound`): for a prime p, the affine point-line incidence graph over ZMod p ((x, y) ~ (m, c) iff y = m x + c) has exactly p^3 edges (explicit injection F^3 -> edges) and is K_{2,2}-free, because (m1 - m2)(x1 - x2) = 0 forces two distinct points to share at most one line. Padding with isolated vertices gives p^3 <= ex(2p^2 + k; K_{2,2}) for all k, which avoids a monotonicity lemma. Bertrand's postulate on floor(sqrt(n)/4) gives a prime p with sqrt(n) < 4p and 2p^2 <= n.
H1: the r = 3 case, ex(n; K_{3,3}) >> n^{5/3}. Known (Brown 1966, unit-sphere graph over F_p^3; Füredi 1996 asymptotics), but a substantial separate formalization.
H2: every r >= 4, ex(n; K_{r,r}) >> n^{2-1/r}. Open; the n^{2-1/r} lower bound is known only for K_{r,s} with s > (r-1)! (Kollár–Rónyai–Szabó 1996, Alon–Rónyai–Szabó 1999). The upper bound O(n^{2-1/r}) is Kővári–Sós–Turán.
main splits r = 2 / r = 3 / r >= 4; the r = 2 branch is fully proved, so the reduction isolates the open core in H2.
Numeric sanity: p = 2, 3, 5, 7 give K_{2,2}-free graphs with 8, 27, 125, 343 edges on 8, 18, 50, 98 vertices (known ex(8; C4) = 11, ex(18; C4) = 39, consistent).
Gate: oma_check_reduction.sh Erdos714.erdos_714.R1 -> VERDICT: PASS (standard axioms only).
