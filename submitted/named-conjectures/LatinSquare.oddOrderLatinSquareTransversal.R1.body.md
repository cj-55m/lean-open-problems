**LatinSquare.oddOrderLatinSquareTransversal.R1: Ryser's conjecture is proved for odd-order squares isotopic to a group table or to a symmetric Latin square. The open remainder is the squares that are neither.**

Proved inside:
- `sq_injective_of_odd`: in a finite group of odd order 2k+1, squaring is injective, because x = (x*x)^(k+1).
- `groupBased_transversal`: let n be odd and L i j = γ(e⁻¹(e(α i) * e(β j))) for some group G with e : Fin n ≃ G and permutations α, β, γ. Then σ = β⁻¹ ∘ α is a transversal. The symbol in row i is γ(e⁻¹(e(α i)²)), which is injective in i. This is the easy direction of Hall–Paige for odd order and covers every cyclic square Z_n.
- `symm_diag_surjective` and `symmetricBased_transversal`: a symmetric Latin square of odd order has its main diagonal as a transversal. For each symbol s, the map sending a row to the column where s sits in that row is an involution on n points. Since n is odd it has a fixed point (`Equiv.Perm.exists_fixed_point_of_prime`, p = 2). The result transfers to any isotope L i j = γ(S(α i)(β j)) via σ = β⁻¹ ∘ α. This is the classical fact that the diagonal of a symmetric Latin square of odd order is a transversal (see Wanless, *Transversals in Latin squares: a survey*, 2011).
- `main : H1 → H2 → type_of% @LatinSquare.oddOrderLatinSquareTransversal`: the group-isotopic and symmetric-isotopic cases are handled inside; what remains is split by order.

Hypotheses (both quantify only over odd n and squares L that are NOT isotopic to a group Cayley table and NOT isotopic to a symmetric Latin square):
- H1: the case n ≤ 9. This is known by exhaustive computation (McKay, McLeod, Wanless, *The number of transversals in a Latin square*, Des. Codes Cryptogr. 2006). The same fact is the file's solved statement `oddOrderLeq9LatinSquareTransversal`. Here it is restricted further, so H1 is weaker than that statement.
- H2: the case n ≥ 11. This is the genuinely open part of Ryser's conjecture.
The split by order exists because the site lint requires 2–4 hypotheses and allows no auxiliary definitions. The two predicates are therefore written out inline in each hypothesis.

Non-vacuity and strictness (team side files, not part of this submission, all with errors=0 and sorry_decls=0): `lib_cyclicGroupBased.lean` shows that the Z_n table satisfies the group-isotopic predicate. `alt_R_groupOrSymmetric.lean` gives an explicit order-7 symmetric square (a commutative non-associative loop) that is symmetric-isotopic but not group-isotopic, checked by `decide` through the quadrangle criterion. So the symmetric case strictly enlarges the covered class.

Significance: modest. These are classical easy subclasses. The value is that they are machine-checked, and the open content of the conjecture is isolated to squares that are neither group-based nor commutative-isotopic, in orders of 11 or more.

Gate: oma_check_reduction.sh LatinSquare.oddOrderLatinSquareTransversal.R1 gives VERDICT: PASS (lint ok; axioms: propext, Classical.choice, Quot.sound).
