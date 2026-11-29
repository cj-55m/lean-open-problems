**ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.R1: the divisible case k | n is proved, and the main conjecture reduces to the open core 4k <= n < 8k^2 with k not dividing n**

Proved inside Lean:
- `average`: the permutation-averaging lemma, copied verbatim from the merged reduction variants.pokrovskiy.R1.
- `cyclic_bound`: for every 1 <= k <= n and real x summing to 0, C(n,k) <= (n / gcd(n,k)) * N, where N = nonnegSubsetCount n k x. Proof (Katona-style cyclic averaging): with g = gcd(n,k), the n/g cyclic blocks {mk, ..., mk+k-1} mod n cover Z/n exactly k/g times. Under any relabelling their sums therefore add to (k/g) * 0 = 0, so at least one block is nonnegative. `average` with d = 1 then gives the bound.
- `dvd_case`: if k | n (and n > 0, k >= 1), then C(n-1,k-1) <= N. It follows from `cyclic_bound` with g = k and the identity (n/k) C(n-1,k-1) = C(n,k). This is the classical result of Manickam–Miklós [MM88] and Manickam–Singhi [MS88], and it does not need n >= 4k. The case k = 1 is a special case.
- `main : H1 -> H2 -> manickam_miklos_singhi_conjecture`. It splits into three cases: n >= 8k^2 uses H1, k | n uses dvd_case, and every other case uses H2 (k not dividing n forces k >= 2).

Hypotheses:
- H1 is the quadratic range: for 1 <= k and 8k^2 <= n, the MMS bound holds. This is the statement of `variants.quadratic`, from Chowdhury–Sarkis–Shahriari [CSS14], and it is already proved on the site.
- H2 is the open core: for 2 <= k, 4k <= n < 8k^2 and k not dividing n, the MMS bound holds. It is open in general. Pokrovskiy [Po15] covers n >= 10^46 k, which does not reach this window.

Significance: moderate. This is the first reduction of the main conjecture itself. It machine-checks the classical divisible case and narrows the conjecture to 4k <= n < 8k^2 with k not dividing n. `cyclic_bound` is a general lemma, gcd(n,k) C(n,k) <= n N, that holds for all n and k. Only the case k | n is new in strength, since otherwise the bound is weaker than the conjecture by the factor gcd(n,k)/k.

Evidence: the extremal vector x = (n-1, -1, ..., -1) has N = C(n-1,k-1) exactly, so dvd_case is tight. Three teammates proved dvd_case independently by two routes (finProdFinEquiv blocks and cyclic blocks), and all three files passed oma_lean_check with errors=0 and sorry_decls=0.
Gate: oma_check_reduction.sh ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.R1 gives VERDICT: PASS (lint ok, compiles, axioms: propext, Classical.choice, Quot.sound).
