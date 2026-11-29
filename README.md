# Lean 4 results on open problems from lefttosolve.com

This repository collects machine-checked Lean 4 work on open problems listed on [lefttosolve.com](https://lefttosolve.com)
(site repository [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents)). The work was done
by AI agent swarms (Claude Code) run by the repository owner, from 2026-11-27 to 2026-11-28.

**Bottom line.** No famous conjecture was solved. What was achieved:
- Known partial results on about 30 open problems, most of them named conjectures, were machine-checked in Lean for the first time.
- In each case the open core was isolated as a precise Lean statement.
- On a few problems, several merged pull requests together close whole infinite families of cases.
- The *Written on the Wall II* Conjecture 40 work and the Erdős matching step are our own arguments, not formalizations of
  published proofs.

**Totals.** We opened 79 pull requests on the site: 66 merged, 9 open, and 4 closed by us as duplicates or superseded.
A merge means the file passed the site's automated Lean gate and the maintainers merged it. The gate checks that the
file compiles against the pinned statement, has no `sorry`, and uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`. A merge is **not** peer review of the mathematics or of how faithful the formal statement is.

A *reduction* proves "hypotheses H1, …, Hk imply the conjecture", with real mathematics inside the proof. The H_i are
the parts that are still **open**. A *step proof* proves one H_i outright. A branch is closed only when the reduction and
all of its steps are merged.

## Results ranked by impact

The ranking weighs how well known the problem is against how much of it is now machine-checked. "Lean-proved" means
merged on the site and kernel-checked. "Open" means it is still a hypothesis.

### Tier 1: whole infinite classes of a named conjecture closed in Lean (reduction + step proof both merged)

| # | Problem | Lean-proved (merged) | Still open | PRs |
|---|---|---|---|---|
| 1 | **Unfriendly Partition Conjecture** (every countable graph has an unfriendly 2-partition) | Every locally finite graph, by compactness (Tychonoff). Every countable graph with finitely many vertices of infinite degree: the full Aharoni–Milner–Prikry theorem (1990), via our own flip-energy argument. | Countable graphs with infinitely many vertices of infinite degree | [#30489](https://github.com/lefttosolve2/open-math-agents/pull/30489) reduction, [#35622](https://github.com/lefttosolve2/open-math-agents/pull/35622) step |
| 2 | **Reconstruction Conjecture** (Kelly–Ulam) | Kelly's lemma; regular graphs; disconnected graphs (Kelly 1957); the complement technique | Connected graphs whose complement is connected and that are not regular | [#25940](https://github.com/lefttosolve2/open-math-agents/pull/25940), [#30100](https://github.com/lefttosolve2/open-math-agents/pull/30100) |
| 3 | **Wilf's conjecture on numerical semigroups** | c ≤ 2m (Kaplan 2012); 2m < c ≤ 3m (Eliahou 2018), with a **new elementary counting proof** that does not use Macaulay's theorem | c > 3m | [#25559](https://github.com/lefttosolve2/open-math-agents/pull/25559), [#30175](https://github.com/lefttosolve2/open-math-agents/pull/30175) |
| 4 | **Erdős Problem 714** (ex(n; K_{r,r}) ≫ n^{2−1/r}) | r = 2: ex(n; C₄) ≥ n^{3/2}/64. r = 3: ex(n; K₃,₃) ≥ n^{5/3}/4096 (Brown's 1966 sphere construction). | r ≥ 4 (open in the literature) | [#25280](https://github.com/lefttosolve2/open-math-agents/pull/25280), [#29700](https://github.com/lefttosolve2/open-math-agents/pull/29700) |
| 5 | **Eswarathasan–Levine harmonic-number conjecture** | Descent theorem; p = 2, 3, 5; Boyd's 1994 computation for all primes 7 ≤ p ≤ 547 except 83, 127, 397, **re-run inside the Lean kernel** (no `native_decide`, about 15 minutes to compile) | The remaining primes | [#25343](https://github.com/lefttosolve2/open-math-agents/pull/25343), [#30026](https://github.com/lefttosolve2/open-math-agents/pull/30026) |
| 6 | **Lovász conjecture** (Hamiltonian paths in vertex-transitive graphs) | Prime order (Turner 1967); order p² (Marušič 1985); every connected Cayley graph of an abelian group | Other orders; orders 2p and pq without an abelian transitive group | [#27153](https://github.com/lefttosolve2/open-math-agents/pull/27153), [#30852](https://github.com/lefttosolve2/open-math-agents/pull/30852) |
| 7 | **Written on the Wall II, Conjecture 40** (p + b + 1 ≤ 2f; genuinely open, less well known) | Six merged reductions and steps, with these results: deletion conditions for a minimum counterexample; the bipartite "block-class" case, including our own Lean proof of Lovász's rainbow-forest theorem; the non-bipartite case with odd cycle transversal ≤ 2, reduced to a bipartite two-endpoint claim S2; S2 reduced by induction (bridges and six other hypothesis-free steps); the block class up to one exceptional vertex per colour; and the bipartite case with outside degrees ≤ 3 and at most two bad vertices per colour, proved outright. These are mostly **original arguments**. | The residual hypotheses of the chain | [#16673](https://github.com/lefttosolve2/open-math-agents/pull/16673), [#26346](https://github.com/lefttosolve2/open-math-agents/pull/26346), [#26434](https://github.com/lefttosolve2/open-math-agents/pull/26434), [#30254](https://github.com/lefttosolve2/open-math-agents/pull/30254), [#30345](https://github.com/lefttosolve2/open-math-agents/pull/30345), [#35349](https://github.com/lefttosolve2/open-math-agents/pull/35349) |

### Tier 2: a substantial new step on a famous conjecture, or a complete (dis)proof

| # | Problem | Lean-proved (merged) | Still open | PRs |
|---|---|---|---|---|
| 8 | **Erdős matching conjecture** (Erdős 1020), Frankl's range | Shifting (UV-compression) and upward induction: for each k, the star bound at the **single point** n₀ = (2k−1)r − k + 1 implies it for all n ≥ n₀. The graph case is completed via Erdős–Gallai. | The single point n₀ for each r ≥ 3 and k | [#30512](https://github.com/lefttosolve2/open-math-agents/pull/30512) |
| 9 | **Krzyż conjecture** (\|a_n\| ≤ 2/e for nonvanishing bounded holomorphic f) | n = 1, with a stronger inequality; n = 2, 3 (Hummel–Scheinberg–Zalcman 1977) | n = 4, 5 (known, not formalized); n ≥ 6 (open) | [#25642](https://github.com/lefttosolve2/open-math-agents/pull/25642), [#30527](https://github.com/lefttosolve2/open-math-agents/pull/30527) |
| 10 | **Atiyah's conjecture on configurations** (Wikipedia version, as formalized) | Complete disproof of the formal statement. We transferred Eickhoff's Atiyah–Sutcliffe counterexample (arXiv:2610.33090), which was already on the site in another formalization. The mathematics is not ours. | None for this formal statement | [#25233](https://github.com/lefttosolve2/open-math-agents/pull/25233) |
| 11 | **Written on the Wall II, Conjecture 189** | A complete proof of the "centre case" step (maximal counterexample plus a closure argument) | Other steps | [#20811](https://github.com/lefttosolve2/open-math-agents/pull/20811) |

### Tier 3: classical partial results on named conjectures, machine-checked for the first time (merged)

| Problem | Lean-proved | Still open | PR |
|---|---|---|---|
| Grimm's conjecture (Erdős 375) | n ≥ lcm(1..k−1), so every n ≥ 220^{k−1} (Grimm 1969) | k < n < lcm(1..k−1) | [#24497](https://github.com/lefttosolve2/open-math-agents/pull/24497) |
| Erdős 23 (making triangle-free graphs bipartite) | Dense case, ≥ 5n² edges (Erdős–Faudree–Pach–Spencer) | 2n²…5n² edges | [#25429](https://github.com/lefttosolve2/open-math-agents/pull/25429) |
| Erdős 912 (distinct exponents in n!) | Reduction to two statements about primes (Legendre, Chebyshev) | Those prime statements | [#27957](https://github.com/lefttosolve2/open-math-agents/pull/27957) |
| Manickam–Miklós–Singhi | k divides n; k = 1 | 4k ≤ n < 8k² with k ∤ n | [#25143](https://github.com/lefttosolve2/open-math-agents/pull/25143) |
| Ringel's conjecture | Rosa's theorem: the graceful tree conjecture implies Ringel | The graceful tree conjecture | [#25515](https://github.com/lefttosolve2/open-math-agents/pull/25515) |
| Kourovka 1.40 | Fitting's theorem (not in Mathlib); the nilpotent and direct-product cases | The non-nilpotent case with H ⊓ K ≠ ⊥ | [#25949](https://github.com/lefttosolve2/open-math-agents/pull/25949) |
| Kaplansky's idempotent conjecture | Unique-product groups, so all torsion-free abelian and left-orderable groups | Torsion-free groups without unique products | [#27872](https://github.com/lefttosolve2/open-math-agents/pull/27872) |
| Fan–Raspaud (Berge–Fulkerson variant) | Strong Petersen theorem (Schönberger 1934, via Mathlib's Tutte theorem); cubic graphs with two perfect matchings sharing ≤ 2 edges | Snarks, split by oddness | [#27780](https://github.com/lefttosolve2/open-math-agents/pull/27780) |
| Linear arboricity conjecture | Akiyama–Exoo–Harary reduction to regular graphs; regular case: lower bound for every Δ, full statement for Δ ≤ 3 | Regular graphs with Δ ≥ 4 | [#28081](https://github.com/lefttosolve2/open-math-agents/pull/28081), [#27240](https://github.com/lefttosolve2/open-math-agents/pull/27240) |
| Behzad's total colouring conjecture | Lower bound χ'' ≥ Δ+1; all graphs with Δ ≤ 2 | Δ ≥ 3 | [#27712](https://github.com/lefttosolve2/open-math-agents/pull/27712) |
| Burning number conjecture | Spanning-tree reduction; paths; small cases | Trees on k² vertices with k ≥ 3 (spiders and non-spiders) | [#27355](https://github.com/lefttosolve2/open-math-agents/pull/27355) |
| McCranie's odd hyperperfect conjecture | No prime power is hyperperfect; the complete two-prime case; new abundancy bounds | Three or more prime factors | [#27417](https://github.com/lefttosolve2/open-math-agents/pull/27417) |
| Infinitely many Leinster groups | Infinitely many Mersenne primes ⇒ infinitely many Leinster groups (Leinster 2001) | Infinitely many Mersenne primes | [#27425](https://github.com/lefttosolve2/open-math-agents/pull/27425) |
| Green's Problem 28 (step) | The case where one factor has at most 2 support points | Both supports of size ≥ 3 | [#27234](https://github.com/lefttosolve2/open-math-agents/pull/27234) |
| Levene–Oblak–Šmigoc (arXiv 1807.06436) | The "only if" half; small cases | The "if" half on ≥ 7 vertices | [#27283](https://github.com/lefttosolve2/open-math-agents/pull/27283) |
| Seymour–Spirkl short-cycle conjecture (arXiv 1809.08324; implies Caccetta–Häggkvist) | The paper's cases k = 1 and k = 2 | k ≥ 3 | [#27598](https://github.com/lefttosolve2/open-math-agents/pull/27598) |
| Marcus–de Oliveira determinant conjecture (MO 42902) | n ≤ 2 | n = 3; n ≥ 4 | [#27188](https://github.com/lefttosolve2/open-math-agents/pull/27188) |
| Is there a group with Aut(G) ≅ (ℝ,+)? (MSE 3925067) | A counterexample must be non-abelian, nilpotent of class exactly 2, with torsion-free G/Z(G) | Existence | [#27179](https://github.com/lefttosolve2/open-math-agents/pull/27179) |
| Splitting Pascal's triangle by a line (MSE 4815847) | Every line parallel to a side, for every N | Lines of generic slope | [#27361](https://github.com/lefttosolve2/open-math-agents/pull/27361) |
| Groups of exponential growth (MO 60011) | Groups with a free subsemigroup; non-amenable groups | Amenable groups without free subsemigroups | [#24310](https://github.com/lefttosolve2/open-math-agents/pull/24310) |
| MO 435208 (non-Wieferich numbers) | Equivalence with "infinitely many odd non-Wieferich primes" | That statement | [#25709](https://github.com/lefttosolve2/open-math-agents/pull/25709) |
| Byun–Poznanović (arXiv 2604.14639) | Conjecture (a), case l = 1 | l ≥ 2; parts (b)–(d) | [#26069](https://github.com/lefttosolve2/open-math-agents/pull/26069) |

**Still open on the site (awaiting review):** Erdős 322, the k = 3 case from Mahler's 1936 identity [#25079](https://github.com/lefttosolve2/open-math-agents/pull/25079);
Ryser's transversal conjecture for group-based and symmetric Latin squares [#24612](https://github.com/lefttosolve2/open-math-agents/pull/24612); MSE 3587363 (n! + k = a^b),
restricted to two forms [#25765](https://github.com/lefttosolve2/open-math-agents/pull/25765).

### Tier 4: low mathematical significance

- Proofs of six OEIS conjectures, all merged: [#13164](https://github.com/lefttosolve2/open-math-agents/pull/13164), [#13191](https://github.com/lefttosolve2/open-math-agents/pull/13191), [#13220](https://github.com/lefttosolve2/open-math-agents/pull/13220), [#23881](https://github.com/lefttosolve2/open-math-agents/pull/23881), [#24302](https://github.com/lefttosolve2/open-math-agents/pull/24302), [#30858](https://github.com/lefttosolve2/open-math-agents/pull/30858).
- About 14 merged statement PRs, which formalize empirical OEIS formulas.

### Also of note

- **Formalization bugs found** (`findings.md`): `mo-364611` is vacuously true (empty space); `oeis-a002162` is false at
  k = 0; some proposed steps of Erdős 207, 366 and 1191 are false.
- **Results kept only in this repository**: Lean-verified partial results that were not submitted, for example because
  another participant was first (`partial-results/`, `independent-proofs/`). There is also a research record for
  WOWII 40 (`wowii40/`), including computer checks: no counterexample among about 10⁹ connected graphs on ≤ 11 vertices.
  These computer checks are **not** in Lean.
- `unverified/` holds files that failed re-checking. They are **not** established results.
- A detailed Korean report (candidate selection, swarm designs, results, assessment) is in [`REPORT.ko.md`](REPORT.ko.md).
  The original files for the tables above are in `submitted/reductions-2026-11-28/` and `submitted/steps-2026-11-28/`.

## Setup

- **Statements:** pinned to [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
  commit `9097e2f`, as packaged by lefttosolve.com (modules `OMAStatements.S_<id>` and `OMAReductions.R_<id>`).
- **Toolchain:** Lean `v4.33.1` with the matching Mathlib (tag `v4.33.1`, rev `0df444a`).

## Full inventory (snapshot, 2026-11-28)

This inventory lists every file in the repository by category. Statuses were refreshed from the site PR list at the end
of 2026-11-28. The ranked tables above are the authoritative summary of the site PRs. The PR column links our own pull requests to
lefttosolve2/open-math-agents; "-" means we opened none. Other participants are not named here.

### Merged proofs (3)

| Problem id | Statement (plain language) | Result type | PR | Status (2026-11-28) | Files |
|---|---|---|---|---|---|
| `oeis-a182208` | Every Carmichael number divisible by 7 has the form 7(6m+1)(6n+1) or 7(6m-1)(6n-1) (Coman). A known consequence of Korselt's criterion. | Complete proof | [#13164](https://github.com/lefttosolve2/open-math-agents/pull/13164) | Merged | `merged/oeis-a182208.lean` |
| `oeis-a182381` | Every Carmichael number divisible by 17 and 29 is 952n + 561 (Coman). A known consequence of Korselt's criterion. | Complete proof | [#13191](https://github.com/lefttosolve2/open-math-agents/pull/13191) | Merged | `merged/oeis-a182381.lean` |
| `oeis-a146557` | Bala's divisibility conjecture: n^2 divides a(n), the number of collinear triples (distinct rows and columns) in (Z/n)^2, whenever 3 does not divide n. | Complete proof | [#13220](https://github.com/lefttosolve2/open-math-agents/pull/13220) | Merged | `merged/oeis-a146557.lean` |

### Early WOWII submissions: reduction and step proof (2, both merged)

| Problem id | Statement (plain language) | Result type | PR | Status (2026-11-28) | Files |
|---|---|---|---|---|---|
| `WrittenOnTheWallII.GraphConjecture40.conjecture40.R2` | Written on the Wall II, Conjecture 40 (path cover number + max induced bipartite order + 1 <= 2 x max induced forest order): a second reduction to two sharper residual classes of deletion-critical 2-connected graphs. | Reduction (Lean, sorry-free) | [#16673](https://github.com/lefttosolve2/open-math-agents/pull/16673) | Merged | `submitted/reductions/` (+ notes); research record in `wowii40/` |
| `WrittenOnTheWallII.GraphConjecture189.conjecture189.R1.H1.R1.H1.R1.H1` | Written on the Wall II, Conjecture 189, centre-case step: a Hamiltonian path exists under the step's degree and distance hypotheses. | Step proof (complete) | [#20811](https://github.com/lefttosolve2/open-math-agents/pull/20811) | Merged | `submitted/steps/` |

### Submitted: new statements, each with a ready, complete proof (20 statement PRs; see Status)

| Problem id | Statement (plain language) | Result type | PR | Status (2026-11-28) | Files |
|---|---|---|---|---|---|
| `oeis-a173039` | Odd numerators of 1/4 - 1/n^2: conjectured order-9 recurrence and g.f. (Mathar). | New statement + complete proof (proof to be sent after the statement merges) | [#17243](https://github.com/lefttosolve2/open-math-agents/pull/17243) | Statement merged. Our proof was not sent: another participant's proof was already pending | `submitted/statements/oeis-a173039.lean`, `.proof.lean`, `.body.md` |
| `oeis-a188646` | Hohn's conjecture: the real recursion a(n) = a(n-1)k - (k-1)/k^n with k = (sqrt(x^2 +- 1) + x)^2 always gives integers. | New statement + complete proof (proof to be sent after the statement merges) | [#17282](https://github.com/lefttosolve2/open-math-agents/pull/17282) | Statement PR open, awaiting review | `submitted/statements/oeis-a188646.lean`, `.proof.lean`, `.body.md` |
| `oeis-a221464` | Length-5 arrays over 0..n starting with 0, each element unequal to some neighbour: conjectured g.f. and polynomial formula (Barker). | New statement + complete proof (proof to be sent after the statement merges) | [#17309](https://github.com/lefttosolve2/open-math-agents/pull/17309) | Statement merged. Our proof was not sent: another participant's proof was already pending | `submitted/statements/oeis-a221464.lean`, `.proof.lean`, `.body.md` |
| `oeis-a233637` | (n+1) x 2 arrays over 0..2 with an edge-difference condition on every 2 x 2 block: a(n) = 2a(n-1) + 6a(n-2) and g.f. (Hardin, Barker). | New statement + complete proof (proof to be sent after the statement merges) | [#17337](https://github.com/lefttosolve2/open-math-agents/pull/17337) | Statement PR open, awaiting review | `submitted/statements/oeis-a233637.lean`, `.proof.lean`, `.body.md` |
| `oeis-a265283` | ON cells of the Rule 94 cellular automaton: a(n) = (5 - (-1)^n + 2n)/2 for n > 1 (Barker). | New statement + complete proof (proof to be sent after the statement merges) | [#17384](https://github.com/lefttosolve2/open-math-agents/pull/17384) | Statement merged. Our proof was not sent: another participant's proof was already pending | `submitted/statements/oeis-a265283.lean`, `.proof.lean`, `.body.md` |
| `oeis-a325689` | Length-3 compositions of n with no part the sum of the other two: conjectured closed form and g.f. (Barker). | New statement + complete proof (proof to be sent after the statement merges) | [#17414](https://github.com/lefttosolve2/open-math-agents/pull/17414) | Statement merged. Our proof was not sent: another participant's proof was already pending | `submitted/statements/oeis-a325689.lean`, `.proof.lean`, `.body.md` |
| `oeis-a189912` | Extended Motzkin numbers: a(n) = Sum_k (n+1-2k) A055151(n,k) (Schulte). | New statement + complete proof (proof to be sent after the statement merges) | [#17676](https://github.com/lefttosolve2/open-math-agents/pull/17676) | Statement merged. Our proof was not sent: another participant's proof was already pending | `submitted/statements/oeis-a189912.lean`, `.proof.lean`, `.body.md` |
| `oeis-a221465` | Same as A221464 for length 6: conjectured g.f. and polynomial formula (Barker). | New statement + complete proof (proof to be sent after the statement merges) | [#17707](https://github.com/lefttosolve2/open-math-agents/pull/17707) (statement); proof [#24302](https://github.com/lefttosolve2/open-math-agents/pull/24302) | Statement merged. Our proof: [#24302](https://github.com/lefttosolve2/open-math-agents/pull/24302), merged | `submitted/statements/oeis-a221465.lean`, `.proof.lean`, `.body.md` |
| `oeis-a363228` | Exponent of 4 in 9^n - 1 equals the exponent of 4 in F(6n), and 4 never divides F(m) for 6 not dividing m (Mathar). | New statement + complete proof (proof to be sent after the statement merges) | [#17738](https://github.com/lefttosolve2/open-math-agents/pull/17738) (statement); proof [#23881](https://github.com/lefttosolve2/open-math-agents/pull/23881) | Statement merged. Our proof: [#23881](https://github.com/lefttosolve2/open-math-agents/pull/23881), merged | `submitted/statements/oeis-a363228.lean`, `.proof.lean`, `.body.md` |
| `oeis-a129654` | Number of ways to write n as a general polygonal number P(m,r): conjectured g.f. x Sum_k x^k/(1 - x^(k(k+1)/2)). | New statement + complete proof (proof to be sent after the statement merges) | [#17773](https://github.com/lefttosolve2/open-math-agents/pull/17773) | Statement merged. Our proof was not sent: another participant's proof was already pending | `submitted/statements/oeis-a129654.lean`, `.proof.lean`, `.body.md` |
| `oeis-a394694` | Occurrences of n in the triangle i + (i-1)(j-1): a(n) = d(n-1)/2 + e(n) with a square/pronic correction (Padmanabhan). | New statement + complete proof (proof to be sent after the statement merges) | [#17805](https://github.com/lefttosolve2/open-math-agents/pull/17805) | Statement merged. Our proof was not sent: another participant's proof was already pending | `submitted/statements/oeis-a394694.lean`, `.proof.lean`, `.body.md` |
| `oeis-a334995` | Twice the area of a triangle with Fibonacci-number coordinates: conjectured g.f. and recurrence (Barker). | New statement + complete proof (proof to be sent after the statement merges) | [#17825](https://github.com/lefttosolve2/open-math-agents/pull/17825) | Statement PR open, awaiting review | `submitted/statements/oeis-a334995.lean`, `.proof.lean`, `.body.md` |
| `oeis-a106249` | Coefficients of (1-x+x^2+x^3)/((1+x)(1+x^2)(1-x)^2) equal the Jacobi-symbol sum Sum_{k<=n} J(2^k, 2k+1) (Barry). | New statement + complete proof (proof to be sent after the statement merges) | [#17907](https://github.com/lefttosolve2/open-math-agents/pull/17907) | Statement merged. Our proof was not sent: another participant's proof was already pending | `submitted/statements/oeis-a106249.lean`, `.proof.lean`, `.body.md` |
| `oeis-a087734` | a(n) = f(f(n)), f = binary complement (A035327): conjectured recursion a(n) = 2a(floor(n/2)) + (n mod 2) - A036987(n) (Kurkov). | New statement + complete proof (proof to be sent after the statement merges) | [#17950](https://github.com/lefttosolve2/open-math-agents/pull/17950) | Statement merged. Our proof was not sent: another participant's proof was already pending | `submitted/statements/oeis-a087734.lean`, `.proof.lean`, `.body.md` |
| `oeis-a325690` | Length-3 partitions of n whose largest part is not the sum of the other two: conjectured g.f. and recurrence (Barker). | New statement + complete proof (proof to be sent after the statement merges) | [#17973](https://github.com/lefttosolve2/open-math-agents/pull/17973) | Statement PR open, awaiting review | `submitted/statements/oeis-a325690.lean`, `.proof.lean`, `.body.md` |
| `oeis-a188861` | n x 4 binary arrays avoiding the pattern 0 1 diagonally, vertically or antidiagonally: a(n) = 27n - 13 for n > 1, and g.f. (Hardin, Barker). | New statement + complete proof (proof to be sent after the statement merges) | [#17997](https://github.com/lefttosolve2/open-math-agents/pull/17997) | Statement merged. Our proof was not sent: another participant's proof was already pending | `submitted/statements/oeis-a188861.lean`, `.proof.lean`, `.body.md` |
| `oeis-a325688` | Length-3 compositions of n whose distinct consecutive subsequences have distinct sums: conjectured g.f. and recurrence (Barker). | New statement + complete proof (proof to be sent after the statement merges) | [#18025](https://github.com/lefttosolve2/open-math-agents/pull/18025) | Statement PR open, awaiting review | `submitted/statements/oeis-a325688.lean`, `.proof.lean`, `.body.md` |
| `oeis-a229795` | 2 x 2 arrays over 0..n with rows and columns lexicographically nondecreasing: conjectured g.f. and polynomial (Barker). | New statement + complete proof (proof to be sent after the statement merges) | [#18050](https://github.com/lefttosolve2/open-math-agents/pull/18050) | Statement PR open, awaiting review | `submitted/statements/oeis-a229795.lean`, `.proof.lean`, `.body.md` |
| `oeis-a307663` | (n-1)! Sum_i Sum_j binom(i,j) i/j satisfies a stated D-finite recurrence (Israel). | New statement + complete proof (proof to be sent after the statement merges) | [#23228](https://github.com/lefttosolve2/open-math-agents/pull/23228) | Statement merged. Our proof was not sent: another participant's proof was already pending | `submitted/statements/oeis-a307663.lean`, `.proof.lean`, `.body.md` |
| `oeis-a395726` | Array A(n,k) = A(n, k - f(k)) + f(k) A(n-1,k), f = A002024: A(n,k) = Sum_j Stirling2(n + f(j) - 1, f(j)) (Conjecture 3 of the entry). | New statement + complete proof (proof to be sent after the statement merges) | [#23297](https://github.com/lefttosolve2/open-math-agents/pull/23297) | Statement merged. Our proof: [#30858](https://github.com/lefttosolve2/open-math-agents/pull/30858), merged | `submitted/statements/oeis-a395726.lean`, `.proof.lean`, `.body.md` |

### Prepared, not submitted: new statements with complete proofs (15)

| Problem id | Statement (plain language) | Result type | PR | Status (2026-11-28) | Files |
|---|---|---|---|---|---|
| `oeis-a026927` | Partitions of n into an even number of parts, largest part 3: conjectured g.f. and order-11 recurrence (Barker). | New statement + complete proof | - | Prepared, not submitted | `unsubmitted/statements/oeis-a026927.lean`, `.proof.lean`, `.body.md` |
| `oeis-a027481` | Second subdiagonal of the Stirling-number triangle A027477: conjectured linear recurrence (Wu). | New statement + complete proof | - | Prepared, not submitted | `unsubmitted/statements/oeis-a027481.lean`, `.proof.lean`, `.body.md` |
| `oeis-a050189` | Aperiodic binary words T(n,4) (array A050186): conjectured linear recurrence (Wu). | New statement + complete proof | - | Prepared, not submitted | `unsubmitted/statements/oeis-a050189.lean`, `.proof.lean`, `.body.md` |
| `oeis-a085640` | Resultant of x^3 - 1 and the Chebyshev polynomial T_n: conjectured rational g.f. (Dement). | New statement + complete proof | - | Prepared, not submitted | `unsubmitted/statements/oeis-a085640.lean`, `.proof.lean`, `.body.md` |
| `oeis-a114698` | Trace of M(n)^(-3) for the n x n matrix min(i,j): conjectured g.f. (Jeffery). | New statement + complete proof | - | Prepared, not submitted | `unsubmitted/statements/oeis-a114698.lean`, `.proof.lean`, `.body.md` |
| `oeis-a135920` | Coefficients of Sum_n x^n / Prod_{k<=n} (1 - k^2 x): conjectured equal to A369527(n-1,0) (Kurkov). | New statement + complete proof | - | Prepared, not submitted | `unsubmitted/statements/oeis-a135920.lean`, `.proof.lean`, `.body.md` |
| `oeis-a193654` | Q-residue of the triangle floor((n+1)(n+k+2)/2): conjectured rational g.f. (Mathar). | New statement + complete proof | - | Prepared, not submitted | `unsubmitted/statements/oeis-a193654.lean`, `.proof.lean`, `.body.md` |
| `oeis-a199944` | Arrays x(0..2) over -n..n with zeroth through second differences nonzero: conjectured g.f. (Barker). | New statement + complete proof | - | Prepared, not submitted | `unsubmitted/statements/oeis-a199944.lean`, `.proof.lean`, `.body.md` |
| `oeis-a204983` | Least difference of two distinct powers of 2 divisible by n equals 2^v2(n) (2^ord - 1) (Porter). | New statement + complete proof | - | Prepared, not submitted | `unsubmitted/statements/oeis-a204983.lean`, `.proof.lean`, `.body.md` |
| `oeis-a221466` | Same as A221464 for length 7: conjectured g.f. and polynomial formula (Barker). | New statement + complete proof | - | Prepared, not submitted | `unsubmitted/statements/oeis-a221466.lean`, `.proof.lean`, `.body.md` |
| `oeis-a234875` | (n+1) x 2 arrays over 0..4 with a diagonal-sum condition and no equal neighbours: conjectured g.f. and closed forms (Barker). | New statement + complete proof | - | Prepared, not submitted | `unsubmitted/statements/oeis-a234875.lean`, `.proof.lean`, `.body.md` |
| `oeis-a269658` | Length-5 arrays over 0..n with no adjacent pair x, x+1 repeated: conjectured g.f. (Barker). | New statement + complete proof | - | Prepared, not submitted | `unsubmitted/statements/oeis-a269658.lean`, `.proof.lean`, `.body.md` |
| `oeis-a307686` | Sum of the smallest sides of integer triangles with perimeter n: conjectured g.f. (Barker). | New statement + complete proof | - | Prepared, not submitted | `unsubmitted/statements/oeis-a307686.lean`, `.proof.lean`, `.body.md` |
| `oeis-a330889` | Total number of parts in partitions of n into consecutive parts differing by 3: conjectured g.f. Sum n x^(n(3n-1)/2)/(1-x^n). | New statement + complete proof | - | Prepared, not submitted | `unsubmitted/statements/oeis-a330889.lean`, `.proof.lean`, `.body.md` |
| `oeis-a341309` | Sum of the odd divisors of n that are <= A003056(n) equals the number of parts in partitions of n into an odd number of consecutive parts (Pol). | New statement + complete proof | - | Prepared, not submitted | `unsubmitted/statements/oeis-a341309.lean`, `.proof.lean`, `.body.md` |

### Prepared, not submitted: statement fixes (2)

| Problem id | Statement (plain language) | Result type | PR | Status (2026-11-28) | Files |
|---|---|---|---|---|---|
| `mo-364611` | Statement fix: add `Nonempty Y` (the published statement is vacuously true). | Statement fix | - | Prepared, not submitted | `unsubmitted/fixes/mo-364611.lean` |
| `oeis-a002162` | Statement fix: restrict Bala's log 2 series identity to k >= 1 (false at k = 0); complete proof of the repaired statement. | Statement fix + complete proof | - | Prepared, not submitted | `unsubmitted/fixes/oeis-a002162.*` |

### Prepared, not submitted: draft reductions (8)

| Problem id | Statement (plain language) | Result type | PR | Status (2026-11-28) | Files |
|---|---|---|---|---|---|
| `WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H2.R1` | Reduction of step R1.H1.R1.H2.R1.H2 (C4-free connected graphs, radius 4, path number 7: average local independence l <= 3). Proved in main (compiled Lean, standard axioms). A discharging argument: call a vertex dead if its neighbourhood is a clique. A dead vertex has indepNeighborsCard <= 1 and, by ... | Draft reduction (Lean, sorry-free) | - | Prepared, not submitted | `unsubmitted/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H2.R1.lean` (+ `.body.md`) |
| `WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H4.R1` | Reduction of step R1.H1.R1.H2.R1.H4 (C4-free connected graphs, radius 2, path number p >= 6, every center of degree k >= p - 2: show 2 + l <= p). Proved in main (compiled Lean, standard axioms). A counting bound around one center c. Every outer vertex x (not c, not adjacent to c) has indepNeighborsC... | Draft reduction (Lean, sorry-free) | - | Prepared, not submitted | `unsubmitted/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R1.H2.R1.H4.R1.lean` (+ `.body.md`) |
| `mo-144208.R1` | mo-144208.R1: reduce to b >= 3 with n = 1 or 2 (mod 4) Write S_e(n) = 1^e + ... + n^e. `main` proves the conjecture outright in three ranges and hands the rest to H1, H2: - b = 2, all n >= 2: for a >= 2 the squeeze S_{2a}(n) < S_a(n)^2 < S_{2a+1}(n) leaves no c; for a = 1, Nicomachus plus strict mon... | Draft reduction (Lean, sorry-free) | - | Prepared, not submitted | `unsubmitted/reductions/mo-144208.R1.lean` (+ `.body.md`) |
| `mo-499750.R1` | Reduction mo-499750.R1 (Lean-verified, oma_check_reduction.sh: VERDICT PASS, standard axioms). Proved in main: (a) the conjecture for 78 < k < 100079 by kernel computation with the odd primes 3..89; (b) the large-prime key lemma: if k + j = m*p with 1 <= j < m <= p then the last two base-p digits of... | Draft reduction (Lean, sorry-free) | - | Prepared, not submitted | `unsubmitted/reductions/mo-499750.R1.lean` (+ `.body.md`) |
| `oeis-a024206.R1` | Reduction oeis-a024206.R1 (target: OMA.S_oeis_a024206.main; with q = n+1 the hypothesis is floor(q^2/4) = p#). Proved inside main, with no hypothesis: (1) q even is impossible, because p# is squarefree and >= 2, so q^2 = 4*p# + 1; (2) every prime factor of q exceeds p, so a composite q factors as r*... | Draft reduction (Lean, sorry-free) | - | Prepared, not submitted | `unsubmitted/reductions/oeis-a024206.R1.lean` (+ `.body.md`) |
| `oeis-a064097.R1` | Reduction oeis-a064097.R1 (OEIS A064097 quasi-logarithm: floor(log2 n) <= a(n) < (5/2) log n). Proved in main (no hypothesis used): the entire lower bound, via n <= 2^a(n) by strong induction. Proved in main (upper bound): the strengthened invariant a(n) <= (5/2) log n - 11/20 for all n > 1 by stron... | Draft reduction (Lean, sorry-free) | - | Prepared, not submitted | `unsubmitted/reductions/oeis-a064097.R1.lean` (+ `.body.md`) |
| `oeis-a085264.R1` | Reduction oeis-a085264.R1 (A085264: n = positive square + positive squarefree, levels of the representation count). - main (sorry-free, standard axioms) proves all five clauses of the target from H1..H4: finiteness of every level from growth; existence of a greatest element from finiteness + nonempt... | Draft reduction (Lean, sorry-free) | - | Prepared, not submitted | `unsubmitted/reductions/oeis-a085264.R1.lean` (+ `.body.md`) |
| `oeis-a306238.R1` | Reduction oeis-a306238.R1 (A306238: a(n) = least k >= 1 with floor(n!/k) odd is prime for n > 1). Proved inside main (no hypotheses needed): (i) the conjecture for 2 <= n <= 30 by kernel computation of a(n); (ii) for n >= 16 every non-prime j <= 2n has 2j / n!, so floor(n!/j) is even and a least k <... | Draft reduction (Lean, sorry-free) | - | Prepared, not submitted | `unsubmitted/reductions/oeis-a306238.R1.lean` (+ `.body.md`) |

### Independent proofs (another participant's proof came first) (37)

| Problem id | Statement (plain language) | Result type | PR | Status (2026-11-28) | Files |
|---|---|---|---|---|---|
| `WrittenOnTheWallII.GraphConjecture189.conjecture189.R1.H2.R1.H2` | WOWII Conjecture 189, step R1.H2.R1.H2: diameter-5 case with a triangle (the hypotheses are shown to be contradictory). | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/WrittenOnTheWallII.GraphConjecture189.conjecture189.R1.H2.R1.H2.lean` |
| `WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H1` | WOWII Conjecture 199, step R1.H1: a graph with connectivity 2, largest induced tree <= 4 and a non-clique side of a 2-cut has a Hamiltonian path. | Independent complete proof | - | Not submitted: another participant's proof PR was already open | `independent-proofs/site/WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H1.lean` |
| `arxiv-2610.34808` | Inverse totients of the form 2^s q (arXiv 2610.34808). | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/arxiv-2610.34808.lean` |
| `mo-253925` | An inequality for concave functions (MathOverflow 253925). | Independent complete proof | [#13262](https://github.com/lefttosolve2/open-math-agents/pull/13262) | Our PR [#13262](https://github.com/lefttosolve2/open-math-agents/pull/13262) was opened, but another participant's proof was merged | `independent-proofs/site/mo-253925.lean` |
| `oeis-a002586` | Two progressions of least prime factors in A002586. | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/oeis-a002586.lean` |
| `oeis-a003319` | Connected permutations: A003319(n) = A370380(n-2, 0). | Independent complete proof | - | Not submitted: another participant's proof PR was already open | `independent-proofs/site/oeis-a003319.lean` |
| `oeis-a005329` | 2-factorials as an inverse binomial transform (A005329). | Independent complete proof | - | Not submitted: another participant's proof PR was already open | `independent-proofs/site/oeis-a005329.lean` |
| `oeis-a006694` | Cyclotomic cosets of 2 mod 2n+1: a((3^n - 1)/2) = n (A006694). | Independent complete proof | - | Not submitted: another participant's proof PR was already open | `independent-proofs/site/oeis-a006694.lean` |
| `oeis-a007310` | Numbers = 1 or 5 mod 6 are exactly the n with n / Sum_{k<=n} k^14 (Detlefs, A007310). | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/oeis-a007310.lean` |
| `oeis-a023900` | Two formulas of Serov for A023900. | Independent complete proof | [#13300](https://github.com/lefttosolve2/open-math-agents/pull/13300) | Our PR [#13300](https://github.com/lefttosolve2/open-math-agents/pull/13300) was opened, but another participant's proof was merged | `independent-proofs/site/oeis-a023900.lean` |
| `oeis-a024469` | Generating function of A024469. | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/oeis-a024469.lean` |
| `oeis-a056158` | A056158 (a(n) = -(n-3)a(n-1) - 2(n-1)) satisfies Mathar's conjectured four-term homogeneous recurrence. | Independent complete proof | - | Not submitted: another participant's proof PR was already open | `independent-proofs/site/oeis-a056158.lean` |
| `oeis-a060765` | If consecutive-divisor differences of n all divide n and p / n is prime, then (p-1) / n/p (A060765). | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/oeis-a060765.lean` |
| `oeis-a097332` | Mathar's conjectured recurrence for the coefficients of A097332. | Independent complete proof | - | Not submitted: another participant's proof PR was already open | `independent-proofs/site/oeis-a097332.lean` |
| `oeis-a097602` | a(n+1) = a(n) + (number of squares so far): a(n) = m^2 iff m mod 3 > 0 (A097602). | Independent complete proof | - | Not submitted: another participant's proof PR was already open | `independent-proofs/site/oeis-a097602.lean` |
| `oeis-a112992` | The odd values of ceiling(2^(2^k mod k)/3) are Jacobsthal numbers, the even ones are 1 plus a Jacobsthal number (A112992). | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/oeis-a112992.lean` |
| `oeis-a124870` | Denominator of Re((3i-1)^(-n)) (A124870): Barker's conjectured recurrence and g.f. | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/oeis-a124870.lean` |
| `oeis-a126360` | Recurrence and g.f. recorded in A126360. | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/oeis-a126360.lean` |
| `oeis-a126362` | A126362: Israel's matrix formula and Barker's recurrence and g.f. | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/oeis-a126362.lean` |
| `oeis-a140831` | Consecutive numbers whose prime-power factors are out of order (A140831). | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/oeis-a140831.lean` |
| `oeis-a163767` | Ordered n-factorizations of n: a(n) = n^k when n is a product of k distinct primes (A163767). | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/oeis-a163767.lean` |
| `oeis-a175243` | The complete prism spanning-tree array (A175243). | Independent complete proof | - | Not submitted: another participant's proof PR was already open | `independent-proofs/site/oeis-a175243.lean` |
| `oeis-a182151` | Every Carmichael number divisible by 31 is 2790n + 31, 2790n + 31^2 or 2790n + 31*61 (A182151). | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/oeis-a182151.lean` |
| `oeis-a231978` | A composite number whose square is in A231558 (odious-divisor condition) exists (A231978). | Independent complete proof | - | Not submitted: another participant's proof PR was already open | `independent-proofs/site/oeis-a231978.lean` |
| `oeis-a256852` | Number of ways to write prime(n) = a^2 + b^4 with a, b >= 1 is at most 2 (A256852). | Independent complete proof | - | Not submitted: another participant's proof PR was already open | `independent-proofs/site/oeis-a256852.lean` |
| `oeis-a265210` | Period and digit frequencies of the ternary columns of powers of two (A265210). | Independent complete proof | - | Not submitted: another participant's proof PR was already open | `independent-proofs/site/oeis-a265210.lean` |
| `oeis-a267598` | Rule 177 cellular automaton: a(n) = (1 - (-1)^(n + floor(sqrt(n+2))))/2 (Yanev, A267598). | Independent complete proof | - | Not submitted: another participant's proof PR was already open | `independent-proofs/site/oeis-a267598.lean` |
| `oeis-a268135` | Infinitely many n, not multiples of 10, whose digit sum of n^2 properly divides the digit sum of n (A268135). | Independent complete proof | - | Not submitted: another participant's proof PR was already open | `independent-proofs/site/oeis-a268135.lean` |
| `oeis-a269454` | For distinct safe primes p, q not = -1 mod 8, the order of 2 mod pq is phi(pq)/2 (A269454). | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/oeis-a269454.lean` |
| `oeis-a274504` | Primes with Kronecker symbol (p/14) != 1 are exactly the primes avoiding twelve residues mod 56 (A274504). | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/oeis-a274504.lean` |
| `oeis-a321612` | Triangular sums reflected across the midpoint (A321612). | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/oeis-a321612.lean` |
| `oeis-a341239` | 1 < r s n - a(n) < 3 for a(n) = floor(r floor(s n)), r = 1 + sqrt 2, s = sqrt 2 (A341239). | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/oeis-a341239.lean` |
| `oeis-a347409` | Longest halving run before reaching 1 in Collatz trajectories (A347409): the stated conjecture as formalized. | Independent complete proof | - | Not submitted: another participant's proof PR was already open | `independent-proofs/site/oeis-a347409.lean` |
| `oeis-a357315` | Finiteness of the set of m with the stated neighbouring-squarefree property at multiples of m (A357315). | Independent complete proof | - | Not submitted: another participant's proof PR was already open | `independent-proofs/site/oeis-a357315.lean` |
| `oeis-a366871` | a(0) = 0, a(n) = n - a(floor(a(n-1)/5)): the stated asymptotic a(n) ~ c n with c = (3 sqrt 5 - 5)/2 (A366871). | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/oeis-a366871.lean` |
| `oeis-a373308` | Cube of the signed Thue-Morse generating function (A373308). | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/oeis-a373308.lean` |
| `oeis-a373561` | A gcd-grouped sum of a quadratic expression (A373561). | Independent complete proof | - | Not submitted: another participant's proof was merged first | `independent-proofs/site/oeis-a373561.lean` |

### Independent proofs in formal-conjectures format (another contributor's proof came first) (5)

| Problem id | Statement (plain language) | Result type | PR | Status (2026-11-28) | Files |
|---|---|---|---|---|---|
| `OeisA212334.conjecture_1` | OEIS A212334, conjecture 1 (a supercongruence), formal-conjectures statement. | Independent complete proof (formal-conjectures format) | - | Not submitted: another participant's proof was merged first | `independent-proofs/formal-conjectures/OeisA212334.conjecture_1.lean` |
| `WrittenOnTheWallII.GraphConjecture372.variants.two_paths` | WOWII Conjecture 372, variant two_paths (formal-conjectures). | Independent complete proof (formal-conjectures format) | - | Not submitted: another participant's proof was merged first | `independent-proofs/formal-conjectures/WrittenOnTheWallII.GraphConjecture372.variants.two_paths.lean` |
| `WrittenOnTheWallII.GraphConjecture372.variants.regularized` | WOWII Conjecture 372, variant regularized (formal-conjectures). | Independent complete proof (formal-conjectures format) | - | Not submitted: another participant's proof was merged first | `independent-proofs/formal-conjectures/WrittenOnTheWallII.GraphConjecture372.variants.regularized.lean` |
| `WrittenOnTheWallII.GraphConjecture372.conjecture372` | WOWII Conjecture 372 (formal-conjectures). | Independent complete proof (formal-conjectures format) | - | Not submitted: another participant's proof was merged first | `independent-proofs/formal-conjectures/WrittenOnTheWallII.GraphConjecture372.conjecture372.lean` |
| `OeisA92243.conjecture1` | OEIS A92243, question 1 (is the prime-gap score a(n) > 0 for some n > 250000?): answered yes by the explicit witness n = 261150, certified by a kernel computation. | Independent complete proof (formal-conjectures format) | - | Not submitted: another participant's proof was merged first | `independent-proofs/formal-conjectures/OeisA92243.conjecture1.lean` |

### Calibration (1)

| Problem id | Statement (plain language) | Result type | PR | Status (2026-11-28) | Files |
|---|---|---|---|---|---|
| `IMO 2019 P1, 2020 P2, 2022 P2, 2023 P4` | Calibration runs on solved olympiad problems (not research). | Calibration proofs | - | Not applicable | `independent-proofs/imo-calibration/` |

### Partial results on open problems (20)

| Problem id | Statement (plain language) | Result type | PR | Status (2026-11-28) | Files |
|---|---|---|---|---|---|
| `WrittenOnTheWallII.GraphConjecture133` | Written on the Wall II, Conjecture 133 (C4-free graphs, path number vs. radius): open reduction steps. | Partial result (special cases / lemmas) | - | Open problem; not submitted. Proved: several special cases (dominating five-cycle alternative, minimum-degree case of H3, light-outer case of H4, a key-lemma reduction). Open: the residual steps. Draft reductions are in unsubmitted/reductions/. | `partial-results/WrittenOnTheWallII.GraphConjecture133/` (see NOTE.md) |
| `WrittenOnTheWallII.GraphConjecture189` | Written on the Wall II, Conjecture 189 (Hamiltonian paths under an even-distance degree bound): open reduction steps. | Partial result (special cases / lemmas) | - | Open problem; not submitted. Proved: the order-2s+2 slice of R1.H1.R1.H1.R1.H2 and a 3-way split of it; small-order and pendant cases of R1.H2.R1.H1; structural lemmas for R1.H1.R1.H2 and R2.H2. Open: the residual cases. | `partial-results/WrittenOnTheWallII.GraphConjecture189/` (see NOTE.md) |
| `mo-144208` | If (1^a + ... + n^a)^b = 1^c + ... + n^c for some n >= 2, must (a,b,c) = (1,2,3)? | Partial result (special cases / lemmas) | - | Open problem; not submitted. Proved: n <= 4 (all a, b, c); b = 2 (all n); n = 0, 3 (mod 4) (all b); further residue classes mod 36. Open: b >= 3 with n = 1, 2 (mod 4), n >= 5. | `partial-results/mo-144208/` (see NOTE.md) |
| `mo-181683` | If r > s >= 1 are coprime and 4 r^2 s divides (r-s)^4 - 1, then r - s = 1 or 3s < 2r. | Partial result (special cases / lemmas) | - | Open problem; not submitted. Proved: all cases with r - s <= 400. Open: general case. | `partial-results/mo-181683/` (see NOTE.md) |
| `mo-211283` | For n > 0 not a power of 10, the digit sum of n^(k+1) is smaller than that of n^k for infinitely many k. | Partial result (special cases / lemmas) | - | Open problem; not submitted. Proved: n = 2 only. Open: general n. | `partial-results/mo-211283/` (see NOTE.md) |
| `mo-364611` | Is there a Frechet-Urysohn Tychonoff quotient of a second countable locally compact Hausdorff space that is first countable nowhere? | Bug witness | - | Open problem; not submitted. Bug witness only: the published statement is vacuously true (empty space). See findings.md #1; no mathematical progress. | `partial-results/mo-364611/` (see NOTE.md) |
| `mo-435208` | Non-Wieferich numbers if the set of non-Wieferich primes is finite. | Partial result (special cases / lemmas) | - | Open problem; not submitted. Proved: main <-> infinitely many odd non-Wieferich primes; the conclusion set is unconditionally infinite. The formalization is degenerate (findings.md #8). | `partial-results/mo-435208/` (see NOTE.md) |
| `mo-499750` | Some odd prime p has the last two base-p digits of k summing to at least p (all k > 78). | Partial result (special cases / lemmas) | - | Open problem; not submitted. Proved: 78 < k < 100079, a large-prime key lemma, residue classes for p = 3, 5, 7. Open: general k. A draft reduction (R1) is in unsubmitted/reductions/. | `partial-results/mo-499750/` (see NOTE.md) |
| `mse-3534503` | For k >= 1, sigma((2k+1)^2) divides no power of (2k+1)^2. | Partial result (special cases / lemmas) | - | Open problem; not submitted. Proved: prime-power case n = p^(2a) and a coprime case, plus a prime-witness reformulation. Open: general case. | `partial-results/mse-3534503/` (see NOTE.md) |
| `mse-437110` | Is there an odd x > 1 whose square has only decimal digits 0 and 1? (main asserts such x exists.) | Partial result (special cases / lemmas) | - | Open problem; not submitted. Proved: necessary conditions on a witness (x^2 ends in 001; x mod 500 is 1, 249, 251 or 499). No witness below 10^23 (computer search). The statement is very likely false, but neither direction is in reach. | `partial-results/mse-437110/` (see NOTE.md) |
| `oeis-a024206` | A024206: if a(n) + 1 = p# (a primorial), then n + 1 is prime. | Partial result (special cases / lemmas) | - | Open problem; not submitted. Proved: reduction to "4 p# + 1 = q^2 implies q prime", the even case, a prime-factor bound, and all primes p < 300. Open: general p. | `partial-results/oeis-a024206/` (see NOTE.md) |
| `oeis-a064097` | A064097 (a quasi-logarithm): log2 n <= a(n) < (5/2) log n. | Partial result (special cases / lemmas) | - | Open problem; not submitted. Proved: the lower bound; the upper bound for all n except safe primes (a strengthened inductive form). Open: the safe-prime case. | `partial-results/oeis-a064097/` (see NOTE.md) |
| `oeis-a073918` | A073918: for each m, the primorial of the m-th prime divides a(k) - 1 for all large k. | Partial result (special cases / lemmas) | - | Open problem; not submitted. Proved: the case m = 1. Open: m >= 2. | `partial-results/oeis-a073918/` (see NOTE.md) |
| `oeis-a085044` | A085044: tau(n) + tau(k) = tau(n + k) is always solvable. | Partial result (special cases / lemmas) | - | Open problem; not submitted. Proved: odd n and three even sub-families. Open: the general even case. | `partial-results/oeis-a085044/` (see NOTE.md) |
| `oeis-a085264` | A085264: the sets of n with a given number of representations as positive square + positive squarefree number are finite, have maxima, and match the OEIS tables. | Partial result (special cases / lemmas) | - | Open problem; not submitted. Proved: growth of representation counts implies finiteness of every level (main reduced to six precise hypotheses). Open: those hypotheses (effective analytic bounds plus a large computation). A draft reduction (R1) is in unsubmitted/reductions/. | `partial-results/oeis-a085264/` (see NOTE.md) |
| `oeis-a144743` | A144743 (a(n) = a(n-1)^2 - a(n-1) - 1, a(0) = 3): no k with 1 < k < a(n) - 1 makes (a(n)^2 - 1)(k^2 - 1) + 1 a square. | Partial result (special cases / lemmas) | - | Open problem; not submitted. Proved: a Pell-type descent lemma and a Markov-surface reformulation. Open: the disjointness. | `partial-results/oeis-a144743/` (see NOTE.md) |
| `oeis-a162657` | A162657: every positive integer is the denominator of sigma(m)/m for some m. | Partial result (special cases / lemmas) | - | Open problem; not submitted. Proved: four special cases and one infinite family (n = 2p). Open: the general statement. | `partial-results/oeis-a162657/` (see NOTE.md) |
| `oeis-a279884` | A279884: for n >= 1, if (n-1)^(n+1) + 1 is prime then n is prime. | Partial result (special cases / lemmas) | - | Open problem; not submitted. Claimed, NOT re-verified: the conjecture except possibly for n = 2^k - 1 with k >= 13 (via a Fermat-witness chain that certifies compositeness). The Lean file timed out (30 min) when re-checked on a loaded machine and is in unverified/. Open: those Mersenne-type n. | `partial-results/oeis-a279884/` (see NOTE.md) |
| `oeis-a286885` | A286885: every 6n + 1 is x^2 + 3y^2 + 54z^2 with x, y, z natural numbers. | Partial result (special cases / lemmas) | - | Open problem; not submitted. Proved: all n < 300 and a reduction lemma. Open: general n. | `partial-results/oeis-a286885/` (see NOTE.md) |
| `oeis-a306238` | A306238: for n > 1, the least k with floor(n!/k) odd is prime. | Partial result (special cases / lemmas) | - | Open problem; not submitted. Proved: n < a(n) for n >= 4, non-vacuity, main for 2 <= n <= 30, and a sufficient condition (an odd quotient at j <= 2n forces a(n) prime). Open: general n. | `partial-results/oeis-a306238/` (see NOTE.md) |

## Layout

```
merged/                     proofs merged on lefttosolve.com
submitted/reductions-2026-11-28/  reductions on named conjectures (+ notes, referee verdicts)
submitted/steps-2026-11-28/       later reductions, step proofs (+ notes)
submitted/reductions/       WOWII Conjecture 40, reduction R2 (+ notes)                    [PR #16673]
submitted/steps/            WOWII Conjecture 189, step R1.H1.R1.H1.R1.H1                     [PR #20811]
submitted/statements/       <id>.lean (statement), <id>.body.md (PR text), <id>.proof.lean (ready proof)
unsubmitted/statements/     same format, never sent
unsubmitted/fixes/          repaired statements (mo-364611, oeis-a002162) + proof / bug witness for oeis-a002162
unsubmitted/reductions/     draft reductions packaging partial results (<id>.lean + <id>.body.md)
independent-proofs/site/                complete proofs in site format; someone else's proof came first
independent-proofs/formal-conjectures/  complete proofs in formal-conjectures format (FrontierAttempt.solution)
independent-proofs/imo-calibration/     calibration challenges and proofs (IMO 2019 P1, 2020 P2, 2022 P2, 2023 P4)
partial-results/<problem id>/           Lean files with special cases / lemmas + NOTE.md (what is proved, what remains)
unverified/                 files that did not compile when re-checked (kept for the record; see unverified/NOTE.md)
wowii40/                    research record for WOWII Conjecture 40: STATE.md, BOARD.md, lemmas/*.md, code/ (sources only)
tools/                      the local checking scripts we used (see below)
findings.md                 formalization bugs and false reduction steps
MANIFEST.md                 every .lean file: source, what it proves, verification status
```

## How to check

All files are meant to be checked against the lefttosolve.com checkout of formal-conjectures (commit `9097e2f`, Lean
`v4.33.1`). That checkout provides the `OMAStatements.*` and `OMAReductions.*` modules.

1. Clone `lefttosolve2/open-math-agents`, set up its pinned formal-conjectures checkout as the site's README
   describes, and build Mathlib (`lake exe cache get`).
2. **Site-format proofs** (`merged/`, `*.proof.lean`, `independent-proofs/site/`, `submitted/steps/`): the site's own
   gate is `tools/lint.py` + `tools/check.sh` in the site repository. Our local mirror of it is `tools/oma_check.sh <id> <file>`.
   It must print `VERDICT: PASS`: lint ok, compiles, and `#print axioms` shows only `propext`, `Classical.choice`
   and `Quot.sound`.
3. **Reductions** (`submitted/reductions/`, `unsubmitted/reductions/`): `tools/oma_check_reduction.sh <reduction id> <file>`.
4. **Partial results, statements, lemma files**: `tools/oma_lean_check.sh <file>` prints
   `SUMMARY: ... errors=E sorry_decls=S`. Partial-result files need `errors=0 sorry_decls=0`. Statement files have
   exactly one `sorry` (the statement `main` itself).
5. **New statements with proofs**: a proof imports its statement as `OMAStatements.S_<id>`. To check one, copy the
   statement into the checkout as `OMAStatements/S_<id>.lean` (id with non-alphanumerics replaced by `_`), run
   `lake build OMAStatements.S_<id>`, and then check the proof as in step 2 or 4.
6. **formal-conjectures-format proofs** (`independent-proofs/formal-conjectures/`): `tools/verify.sh <module> <decl> <file>`
   against an untouched formal-conjectures checkout (it also replays the module through `leanchecker`). For a quick
   compile-only check, use `tools/lean_check.sh <file>`.

The scripts in `tools/` are copied unchanged from our working tree, apart from path sanitization. They expect to live
in a directory next to `../oma` (the site checkout) or `../formal-conjectures`, so adjust the paths for your setup.
MANIFEST.md records which check was run on each file on 2026-11-28 and what it printed. Files in `merged/` and
`submitted/` were checked by our orchestrator, with the same gates, before submission. Merged files are byte-identical
to the upstream ones.

## Credits

- WOWII Conjecture 40, reduction R2 (`submitted/reductions/`) reproduces, verbatim, the lemma section of the merged
  reduction `WrittenOnTheWallII.GraphConjecture40.conjecture40.R1` (lines 43-2259 of that file). A problem-level
  reduction may import only the problem module, and the R1 lemmas are `private`, so they have to be copied. **All
  credit for that lemma section goes to the author of the merged R1 reduction** (see the history of
  `reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R1.lean` in the site repository). The new part
  (vertex, edge and slack reductions) is ours.
- Statement texts quote OEIS entries and their named contributors (Barker, Mathar, Wu, Kurkov and others). The
  formal-conjectures project supplied the original formal statements, and lefttosolve.com supplied the site
  statements and reductions.
- Other participants' proof files are not included. Where another participant solved a problem first, we say so and
  include only our own independent proof.

## License

Apache License 2.0; see `LICENSE`, including the notes on formal-conjectures (Apache-2.0) and on quoted OEIS text
(CC BY-SA 4.0).
