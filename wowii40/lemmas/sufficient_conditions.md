# Lemma (cheap sufficient conditions: König / Chvátal–Erdős cases)

Status: PROVED. TESTED exhaustively on all connected graphs n <= 9 (code/lf_lem.cpp: T3 f >= α+1,
T4 p <= max(1, α−κ), T5 bipartite ⇒ p >= n − 2μ; 0 violations among 273,192 graphs).

Notation: α independence number, μ matching number, κ vertex connectivity, f, b, p as usual, G connected, n >= 2.

(a) f >= α + 1.   [already in Lean: `indep_add_one_le_forest`]
    Proof: I maximum independent; G has an edge so some v ∉ I; every edge of G[I ∪ {v}] contains v, so it is a star
    plus isolated vertices.  ∎
(b) p >= n − 2μ for every graph.
    Proof: a path on s vertices contains a matching of ⌊s/2⌋ >= (s−1)/2 edges; summing over a minimum path cover
    gives μ >= (n − p)/2.  ∎
(c) If p + b <= 2α + 1 then the conjecture holds for G.   (2f >= 2α + 2 >= p + b + 1.)
(d) Bipartite G: α = n − μ (König), so the conjecture holds whenever p <= n − 2μ + 1, i.e. whenever the path
    cover number exceeds its matching lower bound (b) by at most 1.
    Equivalent form of the bipartite conjecture: with q := p − (n − 2μ) >= 0 ("path-cover excess"),
            f >= α + ⌈(q + 1)/2⌉,
    equivalently the largest linear forest has L = 2μ − q edges and one needs L + 2(f − α) >= 2μ + 1.
    So the H1 residue is exactly q >= 2: every two units of excess must buy one forest vertex beyond α.
(e) p <= max(1, α − κ)   (path-cover form of Chvátal–Erdős).
    Proof: if α <= κ and n >= 3, G is Hamiltonian (Chvátal–Erdős 1972), p = 1; n = 2 is K_2. If α > κ, add
    m = α − κ new vertices adjacent to everything (and to each other): G⁺ has α(G⁺) = α and κ(G⁺) = κ + m = α,
    so G⁺ is Hamiltonian; deleting the m new vertices from a Hamiltonian cycle leaves at most m paths covering
    V(G).  ∎
(f) If b <= α + κ + 1 then the conjecture holds for G.
    Proof: if α <= κ then p = 1 and 2f >= b + 2 (Lean: `bip_add_two_le_two_forest`). Otherwise by (e),(a):
    p + b + 1 <= α − κ + b + 1 <= 2α + 2 <= 2f.  ∎
    For bipartite G this reads μ <= κ + 1.

None of (c)–(f) touches the hard core (dense-ish graphs have b close to 2α); they are recorded so nobody
re-derives them and because (d) is the cleanest reformulation of H1.
