# lx_component_weighted_hypothesis — the hypothesis LX for P1 with a pre-existing linear forest L0 (elementary facts PROVED; the conjecture is only TESTED)

Author: R3 agent "p1-counterexample-data", 2026-11-28. Notation of `konig_pure_form.md`: sets A_t ⊆ B (t ∈ T).
Code: `code/r3data/test_l0.cpp` (modes 5, 6, 7), `code/r3data/lx_ind.cpp`, independent pure-Python verifier `code/r3data/lx_verify.py`.
Outputs: `code/r3data/out/l0/`, `code/r3data/out/lx/`.

## Setting
A *state* is (A, L0, U): a family (A_t)_{t∈T} on B, a linear forest L0 on B (pre-committed path pieces), and U ⊆ B.
w(b) = deg_L0(b) + [b ∈ U], required ≤ 2. Components = components of the graph (B, L0) (an isolated element is its own component).
For S ⊆ B: c*(S) = #{t : A_t − S meets at most one component}.
**LX:** 2 c*(S) ≤ 2|S| − w(S) + 1 for every S ⊆ B.
**Goal:** 2-subsets e_t ⊆ A_t such that L0 + {e_t} is a linear forest on B in which every b has degree ≤ 2 − [b ∈ U].

## PROVED facts
**F1 (special cases).** L0 = ∅, U = ∅: LX is HP and Goal is a path system (Conjecture P). L0 = ∅: LX is the PCAP hypothesis (c* = c), Goal is the PCAP
conclusion; U = {v}: P1.  Proof: with L0 = ∅ every element is its own component, so c* = c; 2c ≤ 2|S| + 1 ⟺ c ≤ |S| for integers. ∎

**F2 (U is redundant).** (A, L0, U) and (A, L0 + {u u' : u ∈ U}, ∅), with a fresh element u' for each u ∈ U lying in no set, have the same Goal and
equivalent LX. Proof. Goal: u' lies in no set, so its degree stays 1, and deg(u) ≤ 2 in the new state ⟺ the new edges give u degree ≤ 1 − deg_L0(u) more,
exactly the old constraint; no new cycle can pass through the leaf u'. LX: components only merge u' into u's component, and u' lies in no set, so c* is
unchanged for S not containing any u'; adding u' to S raises 2|S| − w(S) by 2 − 1 = 1, so the binding sets S contain no u'; on such S the two w's agree. ∎

**F3 (LX implies the two earlier hypotheses).** LX ⟹ HYPC (the contracted family — each component of L0 merged into one element, A_t containing it iff A_t
meets the component — satisfies HP) and LX ⟹ HYPW (2c(S) ≤ 2|S| − deg_L0(S) + 1).
Proof. HYPW: c(S) ≤ c*(S) and w ≥ deg_L0. HYPC: for a set S' of contracted elements let S be the union of the corresponding components. A component with s
elements has s − 1 edges, so it contributes s to |S| and at least 2(s − 1) to w(S); hence 2|S| − w(S) ≤ 2|S'|. And A_t − S meets ≤ 1 component iff
|C_t − S'| ≤ 1, so c*(S) = c'(S'). LX gives 2c'(S') ≤ 2|S'| + 1, i.e. c'(S') ≤ |S'|. ∎

**F4 (HYPC ∧ HYPW is NOT sufficient; LX excludes the failure).** A_1 = {0,1,2,3,4}, A_2 = {3,4,5,6}, A_3 = {5,6}, L0 = {1–5, 2–6, 3–4}, U = ∅.
HP, HYPC, HYPW hold, Goal fails, LX fails (S = {5,6}: c* = 2 since A_2 − S = {3,4} is one component, 2·2 = 4 > 4 − 2 + 1).
Proof: finite check, done by `test23.cpp` mode 3 and independently by `lx_verify.py` (brute force from the definitions). Why Goal fails: A_3 forces 5–6, which
saturates 5 and 6 and closes 1–5–6–2; A_2 is left with {3,4}, one L0-component. ∎

**F5 (LX is NOT an inductive invariant for single commits).** A_1 = {0,1,5,6}, A_2 = {2,3,5,6}, A_3 = {2,4,5,6}, A_4 = {3,4}, L0 = {0–4, 1–3}, U = {2}.
LX holds and Goal holds, but for every t and every admissible pair {a, b} ⊆ A_t (different components, w ≤ 1) the state (T − t, L0 + ab, U) violates LX.
By F2 the same phenomenon exists with U = ∅ (add a dummy leaf at 2). Proof: finite check, `lx_ind.cpp` and independently `lx_verify.py`
(instance 2 there uses the larger twin {0,1,3,4,5,6}, {2,3,4,5}, {2,4,5,6}, {3,6}, L0 = {0–6, 1–3}, U = {2}; output: LX True, solvable True,
LX-preserving steps []). Hence: an induction "commit one path edge, keep LX" cannot prove LX ⟹ Goal; the same holds for HP+ of the two-ended model (BOARD,
p1-two-ended-induction), and LX is a hypothesis of the same kind.

## CONJECTURE LX (CONJECTURED; TESTED, 0 failures)
LX ⟹ Goal. It contains P, P1 and PCAP (F1) and the L0-version needed for "two-ended" and "p + nu ≤ f"-type inductions.
Tests (all families `genbg -d2:1 k m`, exhaustive for the stated (k, m)):
* L0 a matching, U = ∅ (`test_l0` mode 6): 3×5 … 3×8, 4×6, 4×7, 4×8, 5×7 — LX-instances 273 / 4,874 / 46,928 / 329,364 / 6,038 / 233,772 / 4,769,925 / 345,592,
  0 failures. At 4×8, HYPC ∧ HYPW has 1,900 failures and LX removes all of them while keeping 4,769,925 of the 4,831,034 solvable HYPC ∧ HYPW instances.
* L0 a matching, |U| ≤ u (`test_l0` mode 7): 3×7 (u = 3): 1,108,771; 3×8 (u = 2): 8,412,176; 4×7 (u = 2): 1,893,213; 5×6 (u = 2): 15,624;
  5×7 (u = 1): 2,129,650 LX-instances, 0 failures.
* L0 ANY linear forest, |U| ≤ u (`lx_ind`): 2×5, 2×6 (u = 2), 2×7 (u = 1), 3×6 (u = 2), 3×7 (u = 1), 4×6 (u = 2), 4×7 (u = 1), 5×6 (u = 1):
  2,516 / 38,287 / 319,009 / 55,312 / 929,009 / 41,758 / 1,735,641 / 15,624 LX-states, Goal-failures 0; single-step failures (F5) 0 except 6 states at 4×7
  (all with |L0| = 2, |U| = 1).
* PCAP (= LX with L0 = ∅) was tested by R2 to 6×7.
