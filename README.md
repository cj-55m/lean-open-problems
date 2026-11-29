# Agent swarms × Lean 4 on open mathematical problems

Machine-checked contributions to open problems, produced by an **orchestrated swarm of AI agents (Claude Code)**.
Every result is proved in **Lean 4** and checked by the Lean kernel. The problems come from
[lefttosolve.com](https://lefttosolve.com), a public registry of open problems that accepts Lean proofs
(site repository [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents)).

| | |
|---|---|
| **Pull requests merged on the site** | **66** (79 opened, 9 still under review) |
| **Open problems with Lean-verified progress** | about **30**, most of them named conjectures (Erdős problems, Lovász, Wilf, Reconstruction, Kaplansky, Ringel, Krzyż, …) |
| **Infinite families of cases closed end to end** | 7 conjectures where a reduction *and* its step proofs are all merged |
| **Problems screened by scout agents** | 1,740 open problems, 1,303 open sub-steps, 1,643 conjectures checked for partial-result potential |
| **Agents run** | about 700 in total; up to about 136 at the same time |
| **Trust base** | Lean kernel + `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no extra axioms, no `native_decide` |

**Contents:**
[1. How open problems are attacked with AI and Lean today](#1-how-open-problems-are-attacked-with-ai-and-lean-today) ·
[2. How partial progress becomes a verified contribution](#2-how-partial-progress-becomes-a-verified-contribution) ·
[3. A worked example](#3-a-worked-example-the-unfriendly-partition-conjecture) ·
[4. Our pipeline](#4-our-pipeline) ·
[5. Results ranked by impact](#5-results-ranked-by-impact) ·
[6. Scope](#6-scope-what-these-results-are-and-are-not) ·
[7. Repository and how to check](#7-repository-layout)

---

## 1. How open problems are attacked with AI and Lean today

A recent line of work has changed how AI systems approach open mathematical problems. A single language model asked
to reason at length about a conjecture tends to write proofs that sound plausible but have gaps. Current systems
combine two ingredients instead.

**1. A proof assistant as the judge.** [Lean 4](https://lean-lang.org) checks every inference down to the axioms. A
written proof can hide a wrong step; a Lean proof that compiles cannot. With [Mathlib](https://github.com/leanprover-community/mathlib4),
Lean's community library, much of undergraduate and graduate mathematics is already available. Projects such as
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) publish open conjectures as
precise Lean statements. The question "was problem X solved?" then becomes a check a machine can run.

**2. Many cooperating agents instead of one long chain of thought.** An orchestrator splits the problem into pieces. It
sends agents with different roles after them (literature, proof attempts, counterexample search, formalization,
refereeing). The agents share what they find, and the system moves effort to whichever direction is working.

```mermaid
flowchart TB
    O["Orchestrator<br/>plans, splits, allocates agents"] --> L["Literature<br/>known theorems"]
    O --> D["Provers<br/>direct / alternative routes"]
    O --> C["Critics<br/>counterexamples, flaw hunting"]
    O --> F["Formalizers<br/>Lean files"]
    L & D & C & F <--> M[("Shared memory<br/>board, lemma files,<br/>failed attempts")]
    M --> G{"Lean kernel<br/>+ axiom audit"}
    G -->|pass| V["Verified result"]
    G -->|fail| O
```

Large efforts on famous problems follow this pattern. Examples are DeepMind's
[AlphaProof](https://deepmind.google/blog/ai-solves-imo-problems-at-silver-medal-level/) (Lean plus reinforcement
learning), research agents such as [Aletheia](https://arxiv.org/abs/2602.10177) and [QED](https://arxiv.org/abs/2604.24021),
large-scale formal proof search on Erdős and OEIS problems ([arXiv:2605.22763](https://arxiv.org/abs/2605.22763)),
and open-world agent environments ([arXiv:2608.23691](https://arxiv.org/abs/2608.23691)). In late 2026 there were also
high-profile AI-assisted claims on the Riemann Hypothesis and on Navier–Stokes, backed by very large Lean developments.
Those claims are still under review by the community (see the
[Lean community statement](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)).

The checks that make a Lean result trustworthy apply at every scale, including ours:

| Check | Why it matters | How we enforce it |
|---|---|---|
| **The statement is the right one** | Proving an easier or garbled statement proves nothing | Statements are pinned to the site's files; `type_of%` ties each `main` to the official statement; referees look for vacuous or degenerate formalizations |
| **No hidden gaps** | `sorry` or a new `axiom` would make anything provable | Lint bans `sorry`, `axiom`, `native_decide` and metaprogramming; `#print axioms` must list only `propext`, `Classical.choice`, `Quot.sound` |
| **Independent re-check** | Guards against tooling bugs | Our formal-conjectures gate (`tools/verify.sh`) replays modules through `leanchecker`; the site re-runs its own gate before merging |

## 2. How partial progress becomes a verified contribution

Big conjectures are rarely solved in one step. Mathematicians split them: "the conjecture holds for regular graphs",
"…for n ≤ 3", "…if this lemma holds". lefttosolve.com builds that practice into the formal record.

- A **reduction** is a Lean file `reductions/<id>.R<n>.lean`. It defines 2–4 hypotheses `H1 … Hk : Prop`, each
  narrower than the target. It then proves `theorem main : H1 → … → target`, with the real mathematics inside
  `main`. The hypotheses are what remains **open**.
- Each hypothesis `Hk` becomes a new open problem, a **step**. A step can be proved outright (a step proof) or reduced
  further.
- The result is a dependency tree. When every leaf is proved, the kernel has checked the original conjecture.

```mermaid
flowchart TD
    T["Conjecture T"] --> R["Reduction R1<br/>main : H1 → H2 → T<br/>(proved)"]
    R --> H1["Step H1"]
    R --> H2["Step H2"]
    H1 --> P1["Step proof<br/>(proved)"]
    H2 --> R2["Reduction of H2<br/>main : H2.H1 → H2.H2 → H2<br/>(proved)"]
    R2 --> A["H2.H1 (proved)"]
    R2 --> B["H2.H2 (open)"]
    classDef done fill:#d1fae5,stroke:#059669,color:#064e3b
    classDef open fill:#fef3c7,stroke:#d97706,color:#78350f
    class R,P1,R2,A done
    class B,T open
```

A merged reduction is a permanent, checkable contribution. It certifies that a known partial result (a special case,
a classical theorem, a weaker bound) really holds for the formal statement. It also isolates the open core exactly, so
the next contributor only has to prove one sharp hypothesis. Most of our results have this form.

## 3. A worked example: the Unfriendly Partition Conjecture

*Conjecture:* every countable graph has a 2-colouring of its vertices in which each vertex has at least as many
neighbours of the other colour as of its own.

**The official statement** (site file, from Wikipedia's list of unsolved problems):

```lean
theorem main :
    ∀ (V : Type) [Countable V] (G : SimpleGraph V), ∃ f : V → Bool, IsUnfriendlyPartition G f := by
  sorry
```

**Our reduction** ([#30489](https://github.com/lefttosolve2/open-math-agents/pull/30489), merged) proves the locally finite
case by compactness, and splits off two hypotheses:

```lean
-- Countable graphs with finitely many, but at least one, vertices of infinite degree
-- have unfriendly 2-partitions (Aharoni, Milner and Prikry, JCTB 50, 1990).
def H1 : Prop := ∀ (V : Type) [Countable V] (G : SimpleGraph V),
    {v | (G.neighborSet v).Infinite}.Nonempty → {v | (G.neighborSet v).Infinite}.Finite →
    ∃ f : V → Bool, ∀ v : V,
      Cardinal.mk {w // G.Adj v w ∧ f w = f v} ≤ Cardinal.mk {w // G.Adj v w ∧ f w ≠ f v}

-- Countable graphs with infinitely many vertices of infinite degree (open).
def H2 : Prop := ...

theorem main : H1 → H2 → type_of% @OMA.S_wp_unfriendly_partition_conjecture.main := by
  intro h1 h2 V _ G
  by_cases hD : {v | (G.neighborSet v).Infinite}.Infinite
  · exact h2 V G hD                                  -- open case
  · rcases Set.eq_empty_or_nonempty {v | (G.neighborSet v).Infinite} with he | hne
    · exact locallyFinite_unfriendly G (...)         -- proved here: Tychonoff + finite minimisation
    · exact h1 V G hne (Set.not_infinite.mp hD)      -- handed to H1
```

**Our step proof of H1** ([#35622](https://github.com/lefttosolve2/open-math-agents/pull/35622), merged) is a
325-line formalization of the Aharoni–Milner–Prikry theorem. It uses our own "flip-energy" argument:

```lean
theorem OMA.solution : OMA.R_wp_unfriendly_partition_conjecture_R2.H1 :=
  fun _ _ G _ hI => OMA.AMPH1.amp G hI
```

**Where this leaves the conjecture:**

```mermaid
flowchart TD
    T["Unfriendly Partition Conjecture<br/>(all countable graphs)"] --> R["R2: locally finite graphs<br/>PROVED (#30489)"]
    R --> H1["H1: finitely many vertices of infinite degree<br/>PROVED (#35622)"]
    R --> H2["H2: infinitely many vertices of infinite degree<br/>OPEN"]
    classDef done fill:#d1fae5,stroke:#059669,color:#064e3b
    classDef open fill:#fef3c7,stroke:#d97706,color:#78350f
    class R,H1 done
    class H2,T open
```

The whole conjecture now depends, in Lean, on one sharply stated case. That case is the one that is open in the
literature.

## 4. Our pipeline

### 4.1 Overview

```mermaid
flowchart LR
    A["Scout<br/>screen all open problems<br/>and sub-steps"] --> B["Rank<br/>feasibility × significance"]
    B --> C["Attack<br/>swarm per candidate"]
    C --> D["Integrate<br/>one site file"]
    D --> E{"Gate<br/>lint · compile · axioms"}
    E -->|fail| C
    E -->|pass| F{"Adversarial<br/>referee"}
    F -->|reject| C
    F -->|accept| G["Submit PR<br/>(lease, branch, PR)"]
    G --> H["Site gate + merge"]
    H --> I["Watchers: pre-proved<br/>steps sent as soon as<br/>the parent merges"]
    I --> G
```

The orchestrator is a Claude Code session that writes and launches **workflow scripts**. These are small JavaScript
programs that start sub-agents in parallel, pass their results along, and enforce structured outputs. Every agent has
a Lean 4 toolchain, Mathlib, and the pinned problem statements. Agents never push to GitHub. Submission is a separate,
scripted step that runs only after the gate and the referee have passed.

### 4.2 Stage by stage

| Stage | What happens | Scale |
|---|---|---|
| **Scout** | One agent per batch of problems reads each Lean statement literally, checks the site for existing proofs and open PRs, estimates the chance of success, and writes a proof plan. It also flags statements that are vacuous or false as formalized. | 1,740 open problems, 367 known-result items, 350 new items, 1,303 open sub-steps; then 681 Erdős problems + 962 other conjectures screened for partial results; 242 shortlisted |
| **Attack** | Several agents work on each candidate (designs in 4.3). Lemmas go into shared files; progress goes on a shared `BOARD.md`. | 4–40+ agents per candidate |
| **Integrate** | One agent assembles a single sorry-free site file from the teammates' lemmas and fills the remaining gaps. | 1 per candidate |
| **Gate** | `tools/oma_check.sh` / `oma_check_reduction.sh` reproduce the site's lint, compile against the pinned statement library, and audit axioms. Output: `VERDICT: PASS`. | every file, every time |
| **Referee** | An independent agent re-runs the gate and checks for duplicates upstream. It rejects a reduction that is only a case split or an `H ∨ ¬H` trick, whose hypotheses are trivially equivalent to the target, or that relies on a formalization bug. It also checks the PR text for overclaiming. Default: reject when in doubt. | first panel: 76 files → **24 accepted, 52 rejected** |
| **Submit** | A script leases the problem on the site, branches, opens the PR with a reviewer note, and releases the lease. It retries, deduplicates against open PRs, and renumbers when another participant has taken the same reduction number. | 79 PRs |
| **Watch** | Background watchers keep step proofs prepared ahead of time. A step becomes an open problem only after its parent reduction merges; the watcher submits our proof within minutes of that merge. | e.g. #35349, #35622, #30852 |

### 4.3 Swarm designs

We used six designs. The orchestrator chose among them by problem type.

**(a) Scout → attack pipeline**, for breadth. Scouts score many problems; attackers start only on the ones above a
threshold.

**(b) Focus team**, for a promising partial result. Four strategist roles work in parallel, then one integrator and one
referee:

```mermaid
flowchart LR
    subgraph Team["One candidate problem"]
      direction TB
      S1["DIRECT<br/>main argument end to end"]
      S2["LIBRARY<br/>wrap Mathlib, bookkeeping lemmas"]
      S3["ALTERNATIVE<br/>different or more general route;<br/>report if the target is false or vacuous"]
      S4["PACKAGING<br/>site skeleton with sorry placeholders,<br/>filled from teammates' lemmas"]
    end
    S1 & S2 & S3 & S4 <--> B[("BOARD.md<br/>+ lemma files")]
    B --> I["INTEGRATOR<br/>one sorry-free file, gate PASS"]
    I --> R["REFEREE<br/>accept / reject"]
```

**(c) Research swarm**, for a genuinely open conjecture (*Written on the Wall II*, Conjecture 40). Five to eight
researchers took different strategies in three rounds: counterexample search, endpoint induction, König-type
reformulation, Hamiltonicity layer, non-bipartite case, literature. Two referees independently re-checked every claimed
lemma, by hand and by recomputing on billions of graphs. A lead agent kept `STATE.md`, the authoritative summary, up to
date between rounds. The full record is in [`wowii40/`](wowii40/).

**(d) Strategy-diverse attack** on a single open step. Three or four agents are assigned different methods: direct,
maximal counterexample with closure, compute-then-find-structure, case split. Later rounds mix agents that continue
earlier partial proofs with agents that start again independently.

**(e) Referee panel.** One independent referee per ready file, using the checks listed above.

**(f) Formalize-and-pre-prove**, for problems that do not yet have a site statement. One agent writes the statement and
its proof. Two referees check that the statement matches the source. When the statement merges, a watcher submits the
proof.

**Reallocation.** Effort followed the evidence. Early waves were broad, with many problems and few agents each. When
scouting showed that almost every unclaimed problem was either famous and hard or already claimed, the swarm switched
to partial results on named conjectures. It then put teams of 40 or more agents on the most promising candidates and
on the open steps of our own merged reductions.

### 4.4 Lessons the pipeline encodes

- **Read the statement literally.** Several site statements turned out to be vacuous, false at an edge case, or
  degenerate ([`findings.md`](findings.md)). We report these and never "prove" them as if they were results.
- **Check for prior work first.** Easy problems on the site are taken within minutes. Scouts check merged proofs, open
  PRs and the site's lease desk before any proof effort starts.
- **Prepare the next step in advance.** A merged reduction opens new steps, and other participants race for them. Our
  step proofs were ready before the parent merged.
- **Machine-check everything you claim.** Paper arguments and computer searches without Lean appear here only with an
  explicit "not machine-checked" label.

## 5. Results ranked by impact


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
  The original files for the tables above are in `submitted/named-conjectures/` and `submitted/followups/`.

## 6. Scope: what these results are and are not

- **They are kernel-checked theorems about the official formal statements.** Each merged file passed the site's gate
  and ours: no `sorry`, no extra axioms.
- **They are mostly partial results.** None of the headline conjectures (Lovász, Reconstruction, Wilf, Erdős matching,
  …) is fully resolved here. What is new is that these cases now exist as machine-checked mathematics, and that the open
  remainder is stated exactly.
- **Many of them formalize known theorems.** Brown, Kelly, Aharoni–Milner–Prikry, Boyd, Fitting, Rosa and others. The
  original mathematical credit belongs to those authors, and each PR cites them. Some arguments are our own: WOWII 40,
  the Erdős matching single-point reduction, the elementary proof for Wilf with 2m < c ≤ 3m, and the flip-energy proof
  of AMP.
- **A merge is not peer review.** The site's maintainers check the Lean gate and the format. They do not referee the
  mathematics, and they do not certify that a formal statement is faithful to its informal source.
- **Results outside Lean are labelled.** Exhaustive computer searches and paper proofs (for example in `wowii40/`) are
  marked as not machine-checked. Files in `unverified/` failed re-checking and are not results.

## 7. Repository layout

```
merged/                     proofs merged on lefttosolve.com
submitted/named-conjectures/  reductions on named conjectures (+ notes, referee verdicts)
submitted/followups/       later reductions, step proofs (+ notes)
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
INVENTORY.md                every file, by category, with status (Korean: INVENTORY.ko.md)
REPORT.ko.md                detailed report in Korean
MANIFEST.md                 every .lean file: source, what it proves, verification status
```

## 8. How to check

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

## 9. Credits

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

## 10. License

Apache License 2.0; see `LICENSE`, including the notes on formal-conjectures (Apache-2.0) and on quoted OEIS text
(CC BY-SA 4.0).
