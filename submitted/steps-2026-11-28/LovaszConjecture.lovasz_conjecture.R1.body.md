**LovaszConjecture.lovasz_conjecture.R1: Lovász's conjecture split by the number of prime factors of the order, with the prime-order case (Turner 1967) proved in Lean**

What is proved in Lean (no sorry):
- `turner`: every connected vertex-transitive graph whose number of vertices is a prime p has a Hamiltonian path (the `IsHamiltonian` walk from the statement, read literally). The proof goes like this. Orbit-stabilizer gives p | |Aut G|. Cauchy then gives an automorphism σ of order p. Because p is prime, the map i ↦ σ^i v is injective on [0,p) for any vertex v that σ moves. A neighbour w of v equals σ^s v for some s, and τ = σ^s still has order p. Then v, τv, ..., τ^(p-1)v is a walk with consecutive vertices adjacent that visits every vertex once.
- Order 1 is trivial: the empty walk is Hamiltonian. Order 0 is ruled out by connectivity.
- `composite_cases`: every n ≥ 2 that is not prime is either p*q or p*q*r*m with m > 0.
- `main : H1 → H2 → lovasz_conjecture`.

Hypotheses:
- H1: the conjecture for graphs of order p*q, with p and q prime, covering p² and 2p. This case is a known theorem but is not formalized. Du, Kutnar and Marušič (Combinatorica 41, 2021, "Resolving the Hamiltonian problem for vertex-transitive graphs of order a product of two primes") show that every such connected graph other than the Petersen graph has a Hamiltonian cycle. The Petersen graph has a Hamiltonian path. So H1 is true by the literature.
- H2: the conjecture for orders with at least three prime factors, counted with multiplicity. This is open in general. Special cases are known, for example p^3 and p^4 (Marušič; Zhang) and some small multiples of primes.

Literature: Turner, "Point-symmetric graphs with a prime number of points", J. Combin. Theory 3 (1967). Lovász's problem (1970).

Significance: modest. This is the first nontrivial infinite family of the conjecture to be machine-checked, and it makes the reduction to composite orders formal. The open content now sits entirely in H2, plus the unformalized known theorem H1.

Evidence: `oma_check_reduction.sh LovaszConjecture.lovasz_conjecture.R1` gives VERDICT: PASS (lint ok, compiles, axioms propext, Classical.choice, Quot.sound). Teammates also checked the Turner proof independently in direct_turner.lean and lib_all.lean (errors=0, sorry_decls=0). No R* reduction for the main statement exists upstream; only `variants.dense.R1` does.
