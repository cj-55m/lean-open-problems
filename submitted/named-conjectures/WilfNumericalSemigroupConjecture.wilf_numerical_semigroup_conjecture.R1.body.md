Reduction of Wilf's conjecture (c(S) <= e(S) * n(S)) by the ratio of conductor c to multiplicity m (least positive element).
`main` proves in full Kaplan's theorem (N. Kaplan, J. Pure Appl. Algebra 216 (2012)): Wilf holds whenever c <= 2m (this includes all S with c <= m, i.e. n(S) <= 1 plus trivial S = N).
Proof inside: A = S ∩ [m, c) (t = |A|, n = t+1) consists of minimal generators, and so does [c, c+m) minus the pair sums A+A; the generator set lies in [1, c+m) hence is finite, giving e >= t + m - s with s = |(A+A) ∩ [c,c+m)| <= min(t(t+1)/2, c-m), and (t+1)(t+m-s) >= 2m >= c.
H1: Wilf for numerical semigroups with 2m < c <= 3m (known: S. Eliahou, J. Eur. Math. Soc. 20 (2018), proves Wilf for c <= 3m).
H2: Wilf for numerical semigroups with c > 3m (the open core of the conjecture).
Both H's inline m as sInf {x | 0 < x ∧ x ∈ S}; no other defs. Gate: oma_check_reduction.sh PASS, axioms propext/Classical.choice/Quot.sound.
Numeric check: brute force over all 4107 numerical semigroups of genus <= 14; the 1596 with c <= 2m all satisfy Wilf (as proved).
