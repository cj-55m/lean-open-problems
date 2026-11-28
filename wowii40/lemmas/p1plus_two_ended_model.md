# p1plus — the two-ended ("segment") model for P1, its Hall-type hypothesis HP+, the exact step criterion, and why HP+ is NOT an inductive invariant

Author: R3 agent "p1-two-ended-induction", 2026-11-27. Every item is labelled PROVED / TESTED / CONJECTURED / REFUTED.
Code: `code/p1plus/` (p1plus_cand.cpp, p1plus_rules.cpp, p1plus_pend.cpp, p1plus_rand.cpp, p1plus_allrand.cpp, p1plus_hc.cpp,
p1plus_diag.py, p1plus_cert.py, p1plus_stepcheck.py, p1plus_ancestor.py, p1plus_multistep.py, p1plus_twophase.py; outputs in `code/p1plus/out/`).
Builds on `konig_pure_form.md` (HP, P, P1, PCAP) — read that first.

STATUS IN ONE LINE. A hypothesis HP+ for the two-ended model was found by computer; it is the unique survivor of an 18-candidate grid, reduces
to HP (P and P1 starts) and to the PCAP hypothesis, was never found false (about 2.3·10^9 states exhaustively, 2.4·10^6 random larger ones), and
is preserved by some commit move in EVERY state with (|T|,|B|) ≤ (4,7), (5,6), (3,7). But it is NOT hereditary in general: explicit HP+ states with
|T| = 4, |B| = 8 (three segments) have solutions and no HP+-preserving move, and they are reachable from HP families with M = ∅. So the induction
"commit x–t0–y and keep HP+" does not prove P1. No proof of H1, H2 or Conjecture 40 results.

## 1. The model

A **state** Σ = (T, B, (A_t)_{t∈T}, M): finite sets T, B; A_t ⊆ B; M a matching on B (a set of disjoint 2-subsets, the *segments*; the two
elements of a pair are the two **ends** of a committed path). U = V(M). Elements of B − U are *free*.
A pair {p,q} ⊆ B is **admissible** if p ≠ q and {p,q} ∉ M.
A **solution** of Σ: 2-subsets e_t ⊆ A_t (t ∈ T) such that the multigraph (B, M ∪ {e_t}) is a linear forest (max degree ≤ 2, no cycle; in particular
every u ∈ U gets at most one e-edge, no e_t is an M-pair, and no two e_t coincide).
A **commit move** (t0; x,y), {x,y} ⊆ A_t0 admissible, produces Σ' : put D = {x,y} ∩ U, x* = the M-partner of x if x ∈ U and x* = x otherwise
(same for y); T' = T − t0, B' = B − D, A'_t = A_t − D, M' = (M minus the pairs meeting {x,y}) ∪ {{x*,y*}}.

**Lemma N (normal form; PROVED).** (i) x* ≠ y*, x*,y* ∈ B', so Σ' is a state. (ii) Solutions of Σ' correspond exactly to the solutions of Σ with
e_t0 = {x,y}. (iii) The general problem "L0 a linear forest on B, interior vertices unusable, an end may take one more edge, an isolated vertex two,
the two ends of one segment may not be joined; choose e_t ⊆ A_t with L0 ∪ {e_t} a linear forest" is the state obtained by deleting the interior
vertices of L0 from B and from all A_t and letting M = {the pairs of ends of the nontrivial components of L0}.
Proof. (i) If x ∈ U, y ∉ U then x* = partner(x) ∈ U, so x* ≠ y = y*; if both are in U, partners of distinct elements are distinct and x* ≠ y, y* ≠ x
because {x,y} ∉ M; if both are free it is x ≠ y. x* ∈ D would mean x* = y. (ii) In (B, M ∪ {e_t}) with e_t0 = {x,y}, the component of x,y is the path
x* … x – y … y*; an element of D has degree 2 already (its M-edge and e_t0), so no other e_t uses it; contracting that path to the M'-pair {x*,y*}
preserves degrees ≤ 2 and (a)cyclicity. (iii) Same contraction applied to every component of L0. ∎

So "ground set with segments" = "matching M on B", and P1 with prescribed v is the state M = {{v, d}}, d a new element lying in no A_t
(a **pendant** pair; d is a *dead end*).

## 2. The hypothesis HP+

For S ⊆ B let C(S) = { t : A_t − S contains no admissible pair } = { t : |A_t − S| ≤ 1 or A_t − S ∈ M },  c_M(S) = |C(S)|,
ρ(S) = |S| − ⌊|S ∩ U| / 2⌋,  σ(S) = ρ(S) − c_M(S).

    HP+ :   c_M(S) ≤ |S| − ⌊|S ∩ U| / 2⌋   for every S ⊆ B.        (equivalently 2 c_M(S) ≤ 2|S| − |S ∩ U| + 1,  i.e.  c_M(S) ≤ ⌈cap(S)/2⌉,
                                                                    cap = 2 on free elements, 1 on ends)

S is **tight** if σ(S) = 0.

**Lemma I (initial states; PROVED).** (a) If M = ∅ then HP+ ⟺ HP. (b) If M = {{v,d}} with d in no A_t, then HP+ ⟺ HP for the family (A_t).
(c) If every pair of M has a dead end (M = {{u_i, d_i}}, all d_i in no A_t), then HP+ ⟺ the PCAP hypothesis of `konig_pure_form.md` for
U0 = {u_i} on B0 = B − {d_i}: 2c(S) ≤ 2|S| − |S ∩ U0| + 1 for all S ⊆ B0.
Proof. In (a)–(c) no A_t − S can be an M-pair (it would contain a dead end), so c_M = c. (a) U = ∅. (c) Let S ⊆ B and S0 = S ∩ B0. Dead ends lie in no set, so
c(S) = c(S0). Adding one element to a set raises |S| by 1 and ⌊|S∩U|/2⌋ by at most 1, so ρ(S) ≥ ρ(S0); hence the inequalities for S ⊆ B0 imply all of
them. For S ⊆ B0 we have S ∩ U = S ∩ U0 and the inequality is c(S) ≤ |S| − ⌊|S∩U0|/2⌋ ⟺ 2c(S) ≤ 2|S| − |S∩U0| + 1. (b) is (c) with one pair: ⌊|S ∩ {v}|/2⌋ = 0. ∎

**Conjecture P+ (CONJECTURED; new).** Every state satisfying HP+ has a solution.
By Lemma I, P+ contains P (M = ∅), P1 (one pendant pair) and PCAP (all pairs pendant), and adds the two-ended constraint.
P+ ⟹ P1 ⟹ OS-K1 ⟹ Claim K ⟹ bipartite Conjecture 40 ⟹ H1 (chain of `konig_pure_form.md` §3).

TESTED (0 counterexamples to P+): ALL states with (|T|,|B|) = (2,5), (3,5), (3,6), (4,5), (4,6), (3,7), (5,6), (4,7) — 33,360,644 / 51,395,240 /
429,913,136 / 1,847,510,988 states for (4,6) / (3,7) / (5,6) / (4,7), of which 1,564,834 / 31,385,642 / 668,988 / 322,760,670 satisfy HP+
(`p1plus_cand.cpp`, multisets of sets of size ≥ 2 × all matchings, no isomorphism reduction); 2,293,938 random HP+ states with
(|T|,|B|) ∈ {(5,7),(3,8),(4,8),(5,8),(6,8),(3,9),(4,9),(5,9),(6,9),(7,9),(7,10)} (`p1plus_allrand.cpp`, brute-force solver).
Also all states with (|T|,|B|) = (1,5), (1,6), (1,7), (2,6), (2,7) (848,072 states at (2,7)).
Graph form: for a connected bipartite graph on n ≤ 8 vertices, a minimum FVS T and a colour class X, the family (N_F(t))_{t ∈ T∩X} on F∩Y satisfies HP
(Lemma HPF), so |F∩Y| ≥ |T∩X| + 1, hence |T∩X| ≤ 3 and |F∩Y| ≤ 7: every P / P1 start state coming from such a graph, and every state reachable from it,
lies inside the exhaustive pure ranges above. No separate graph enumeration was run.

How HP+ was found (TESTED, `p1plus_cand.cpp`): 18 candidates "2·count(S) ≤ 2|S| − 2 m_in(S) − a·m_∂(S) + d for all S", count ∈ {c, c_M},
a ∈ {0,1,2}, d ∈ {0,1,2} (m_in / m_∂ = number of M-pairs with both / exactly one end in S). Three tests on all states up to 3×6:
INIT (implied by HP in the P and P1 start states), TRUTH (implies solvable), HEREDITY (some commit move keeps it). Only (c_M, a = 1, d = 1) = HP+ passes
all three. Failures of the others: a = 2 fails INIT (P1 start) and HEREDITY ({0,1,2},{0,3,4,5},{1,2,3,4,5}, M = (23)(45)); count = c with a = 1 is
FALSE ({0,1},{2,3},{0,1,2,3,4}, M = (23)(45)); a = 0 is FALSE ({0,1},{0,1,2}, M = (03)(14)); d = 2 is FALSE; d = 0 fails INIT.

**REFUTED: the 2-set encoding.** "Replace every segment by the 2-set of its ends, merge chains of 2-sets, require HP" (essentially the candidate
count = c, a = 2) is implied by P but is not hereditary: the HP family {0,1},{2,3},{0,1,2,4},{0,1,3,5},{2,3,4,5} (|B| = |T|+1 = 6) has no shrink
A_t → 2-subset and no single-element deletion after which the normalised family satisfies HP (1,080 labelled 5×6 families; none for ≤ 4×7;
`p1plus_hc.cpp`). HP+ handles these (0 dead ends at 5×6).

## 3. Lemma STEP — the exact criterion for a commit move to preserve HP+ (PROVED)

Let Σ satisfy HP+, (t0; x,y) a commit move, D, x*, y* as in §1, P = {x*,y*}, d = |D|. For S ⊇ D put u = |S ∩ U|, e = |S ∩ ({x,y} − U)|,

    tw(S) = #{ t ≠ t0 : A_t − S = P },      δ(S) = d + ⌊(u − d + e)/2⌋ − ⌊u/2⌋ ∈ {0,1}.

(δ = 0 if d = 0, e = 0;  δ = [u odd] if (d,e) = (0,1) or (1,0);  δ = 1 if (d,e) ∈ {(0,2), (1,1), (2,0)}.)

**Lemma STEP.** Σ' satisfies HP+  ⟺  for every S with D ⊆ S ⊆ B:   tw(S) + δ(S) ≤ σ(S) + [t0 ∈ C(S)].

Proof. S' ↦ S = S' ∪ D is a bijection from subsets of B' to subsets of B containing D. For t ≠ t0, A'_t − S' = A_t − S ⊆ B − D. The M'-pairs are P and the
M-pairs disjoint from D, and an M-pair meeting D is not contained in B − D. Hence t ∈ C'(S') iff |A_t − S| ≤ 1, or A_t − S ∈ M, or A_t − S = P; the last
case is disjoint from the first two because P ∉ M and |P| = 2 (Lemma N(i)). So c'(S') = c_M(S) − [t0 ∈ C(S)] + tw(S).
U' = (U − D) ∪ ({x,y} − U), so |S' ∩ U'| = (u − d) + e and ρ'(S') = |S| − d − ⌊(u − d + e)/2⌋ = ρ(S) − δ(S). The inequality c'(S') ≤ ρ'(S') is
therefore tw(S) + δ(S) ≤ σ(S) + [t0 ∈ C(S)]. The table for δ is arithmetic. ∎

Consequences (PROVED, immediate): a move is destroyed only by sets S ⊇ D with σ(S) ≤ tw(S); if no t ≠ t0 contains both x* and y* (tw ≡ 0)
the move is good iff there is no TIGHT S ⊇ D with δ(S) = 1 and t0 ∉ C(S). This is the two-ended version of the round-2 observation
"the step is blocked exactly by tight sets not counting t0 that contain two elements of U".
Machine check of Lemma STEP against the definition: 4,000 random HP+ states (|B| ≤ 7, |T| ≤ 4), 50,047 moves, 0 mismatches (`p1plus_stepcheck.py`).

## 4. Heredity: where it holds (TESTED) and where it breaks (PROVED by finite verification)

Call a move **good** if Σ' satisfies HP+, and an HP+ state with T ≠ ∅, with a solution, and without good move a **dead end**.

TESTED, no dead end:
* ALL states with (|T|,|B|) ≤ (4,7), (5,6), (3,7) (the counts of §2).
* ALL P starts and ALL P1 starts (every v) of HP families with |T| ≤ 5 and |B| ≤ 7: 121,030,960 families / 847,216,720 P1 starts at 5×7;
  668,988 / 4,013,928 at 5×6; 5,680,536 / 39,763,752 at 4×7; 244,774 / 1,468,644 at 4×6; 126,218 / 883,526 at 3×7; also 3×4…3×6, 2×5…2×7, 4×5
  (`p1plus_pend.cpp`; families whose union is all of B, multisets of sets, no isomorphism reduction). The 6×7 run was stopped unfinished.
* Random walks of good moves from random (mostly inclusion-minimal) HP families with M = ∅, (|T|,|B|) up to (8,9): about 320,000 states visited, no walk got
  stuck (dead ends exist but are rare, see Theorem DE(b)); ALL states reachable by good moves from 56 HP families 5×6 (24,852 states) and 18 families 6×7 (82,562 states): no dead end (`p1plus_rand.cpp`).

**Theorem DE (HP+ is not hereditary; PROVED by finite verification, C++ and independent Python implementation).**
(a) The state Σ* with B = {0,…,7}, M = {05, 26, 37}, t1 = {2,7}, t2 = {1,4,5,7}, t3 = {1,3,4,6}, t4 = {1,2,4,5} satisfies HP+, has 8 solutions
(e.g. t1: 2–7, t2: 1–4, t3: 1–3, t4: 4–5, giving the path 0 5 4 1 3 7 2 6), and NONE of its 19 commit moves is good. Certificate (new state, violating S'):

    t1: 2-7 -> {1,4,5} {1,3,4,6} {1,4,5}, M'=(05)(36)            : S'={1,4}   counts 3 > 2
    t2: 1-4 -> {2,7} {1,3,4,6} {1,2,4,5}, M'=(05)(14)(26)(37)    : S'={2,5}   counts 2 > 1
    t2: 1-5 -> {2,7} {1,3,4,6} {1,2,4},   M'=(01)(26)(37)        : S'={1,2}   counts 2 > 1
    t2: 1-7 -> {2} …                                             : S'={}      counts 1 > 0
    t2: 4-5 -> {2,7} {1,3,4,6} {1,2,4},   M'=(04)(26)(37)        : S'={2,4}   counts 2 > 1
    t2: 4-7 -> {2} …                                             : S'={}      counts 1 > 0
    t2: 5-7 -> {2} …                                             : S'={}      counts 1 > 0
    t3: 1-3 -> {2,7} {1,4,5,7} {1,2,4,5}, M'=(05)(17)(26)        : S'={2,4,5} counts 3 > 2
    t3: 1-4 -> {2,7} {1,4,5,7} {1,2,4,5}, M'=(05)(14)(26)(37)    : S'={2,5}   counts 2 > 1
    t3: 1-6 -> {2,7} {1,4,5,7} {1,2,4,5}, M'=(05)(12)(37)        : S'={4,5,7} counts 3 > 2
    t3: 3-4 -> {2,7} {1,4,5,7} {1,2,4,5}, M'=(05)(26)(47)        : S'={1,2,5} counts 3 > 2
    t3: 3-6 -> {2,7} {1,4,5,7} {1,2,4,5}, M'=(05)(27)            : S'={}      counts 1 > 0   ({2,7} is an M'-pair)
    t3: 4-6 -> {2,7} {1,4,5,7} {1,2,4,5}, M'=(05)(24)(37)        : S'={1,5,7} counts 3 > 2
    t4: 1-2 -> {7} …                                             : S'={}      counts 1 > 0
    t4: 1-4 -> {2,7} {1,4,5,7} {1,3,4,6}, M'=(05)(14)(26)(37)    : S'={5,7}   counts 2 > 1
    t4: 1-5 -> {2,7} {1,4,7} {1,3,4,6},   M'=(01)(26)(37)        : S'={1,7}   counts 2 > 1
    t4: 2-4 -> {7} …                                             : S'={}      counts 1 > 0
    t4: 2-5 -> {7} …                                             : S'={}      counts 1 > 0
    t4: 4-5 -> {2,7} {1,4,7} {1,3,4,6},   M'=(04)(26)(37)        : S'={4,7}   counts 2 > 1

(b) Σ* is reachable from an HP family with M = ∅ by good moves: the family t1,…,t4, B, B, B (7 sets on 8 elements) satisfies HP, and committing the three
copies of B to 0–5, 2–6, 3–7 keeps HP+ at each step. So even the class "HP+ states reachable from HP families" contains dead ends.
(c) P1 starts: the HP family {0,1,2}, {0,1,2,3,5}, {0,1,4,5}, {0,1,6}, {2,4,6}, {3,4,5,6} on B = {0,…,6} with v = 5 (pendant pair {5,d}) satisfies HP+
(= HP), has 148 solutions with deg(5) ≤ 1, and none of its 31 first moves is good (`out/cert_6x7pend.txt`). No P1 start with |T| ≤ 5 and |B| ≤ 7 is a dead end
(exhaustive, §4 list); |T| ≤ 5 with |B| ≥ 8 was not enumerated.
Verification: `p1plus_cert.py 27,1457,1346,1245 05,26,37 anc` (Python, own HP+ and solver) and `p1plus_allrand` (C++), `out/cert_4x8.txt`. ∎

Shape of the dead ends found (TESTED, 128 random examples, `out/allrand_*.txt`): smallest |T| is 4 (the nine found at 4×8 all have 3 segments; none among
766,901 random HP+ states with |T| = 3, |B| ∈ {8,9}, none among 135,728 random 5×7 states, and none exhaustively up to 4×7, 5×6, 3×7); 127 of the 128 are
"Hamiltonian-tight": |T| = (number of free elements + number of segments) − 1,
so every solution is a single path through all components. They are not unsolvable — P+ is not contradicted — they only leave HP+ for a while:
of 68 dead ends examined, 65 return to HP+ after 2 suitable moves and 3 need 3 moves (`p1plus_multistep.py`), no bound is evident.
The cause is visible in line 1 of the certificate: after the forced move t1: 2–7 the set S' = {1,4} of two FREE elements is asked to serve three sets
(two with remainder {5}, one whose remainder {3,6} is the new segment). That is perfectly feasible (capacity 4), but any HP-type count
"each element of S serves one set" forbids it. HP for the original family holds because of the FVS exchange in the graph; after a commitment
no exchange argument backs the count any more.

Further candidates REFUTED as hereditary invariants (TESTED):
* refined count c* (far ends of all segments with a near end in S form one class): more dead ends (4×8, 5×8, 6×9; `p1plus_allrand … 2`).
* not counting the pendant end v in U (two variants): hundreds of stuck states at 6×7 … 8×9.
* move-selection rules (all on HP+ states up to 4×6 / 3×6, `p1plus_rules.cpp`): "every t has a good move" false (224,970 of 1,564,834 states at 4×6);
  "a forced move (|A_t| = 2) is good" false at 3×6 ({0,1},{0,1,2,3},{2,4,5}, M = (04)(15): the forced move 0–1 leaves {2,3},{2,4,5}, M' = (45),
  S' = {2} counts 2 > 1); "grow an existing segment whenever an end is usable" false; "some/every minimal tight set S0 has a good move at a
  t0 ∈ C(S0)" false at 3×6; "a marked free element v can always be avoided by a good move" false (and then P1(v) itself is false in states with segments).
* TESTED true but unproved: "if there is no nonempty tight set then EVERY admissible move is good" (39,888 states at 3×6 and 17,674 at 4×6, 0 failures).

## 5. What survives for P1 (TESTED only)

Two-phase scheme: keep v as an ordinary free element inside the sets, make good moves that avoid v, at some point one "closing" move (t0; v,y) after which v is
deleted from all other sets and HP+ must hold, then ordinary good moves. On the 7 distinct P1-start dead ends found at 6×7 this scheme succeeds greedily
(first-found move at each level, no backtracking; `p1plus_twophase.py`). It is NOT an invariant-based proof: its phase-2 states are states with a dead end,
for which heredity fails in general (Theorem DE(c)).

## 6. Not done
* No graph-side exchange inequality for L0 ≠ ∅ was derived (task item (b) beyond L0 = ∅): HP+ at M = ∅ is HP (Lemma HPF); for M ≠ ∅ the states produced by
  commit moves do NOT satisfy any exchange-backed count (Theorem DE(b)).
* The one-sided form of Claim Z is not literally this model: there every t takes ONE new edge next to its M-edge, i.e. t itself is a segment end
  ("half-committed" set). States with T-ends were not enumerated.
