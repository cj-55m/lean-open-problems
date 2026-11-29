Reduction of step H1 of WOWII Conjecture 40 R1.H2.R1, the two-endpoint claim S2. S2: a connected bipartite graph H on n vertices, with x and y of different colours, has a path cover with at most 2f − n − 1 paths in which x and y are path ends. Here f is the largest induced forest size and p the path cover number. Write slack = 2f − n − 1 − p.

- **Proved in main (compiled Lean, no sorry, axioms [propext, Classical.choice, Quot.sound]).** `theorem main : H1 → H2 → R1.H2.R1.H1`. The proof is a strong induction on n, then on the number of edges. Seven steps need no hypothesis:
  - **Bridges** (`step_bridge`, w40_S2_1). For a bridge ab with sides K and R, f(H) ≥ f(K) + f(R). S2 on each side gives S2 for H. Leaves and K_2 are included.
  - **Cut vertices** (`step_cut`, w40_S2_0). H is bridgeless, so it has no leaves (`noleaf_of_bridgeless`). Let H − w be disconnected.
    - `choose_u` picks a neighbour u of w, with u ≠ x, y, opposite in colour to every cap in its component K.
    - Apply S2 on K with caps {x, y, u}, and the component form on the other components (`comp_all`). Attach w to the end u.
    - Both K and the rest contain an edge, so the bound has one unit to spare on each.
  - **Non-critical edges** (`step_edge`, w40_S2_1). If H − e is connected and f(H − e) ≤ f(H), a cover of H − e works.
  - **Feedback vertex number ≤ 2, i.e. f ≥ n − 2** (`s2b_small`, `s2t_small2`, w40_S2_2). The cover is built from short paths found on cycles that avoid prescribed vertices.
  - **Slack ≥ 2** (`slack_two`, w40_S2_3). Cut a minimum cover at x, then at y.
  - **Peeling paths** (`step_path` + `attach_path`, w40_S2_0). This is the S2 form of (★)(c) in `endpoint_peeling.md`, and it contains pair removal (Theorem M(4)) as the 2-vertex case.
    - Let q be a path from x to d avoiding y, with c(d) ≠ c(x), a neighbour e of d off q, and an edge off q. If 2f(H − q) + |V(q)| ≤ 2f(H), S2 holds for (x, y).
    - Proof: e has x's colour, so e ≠ y. Take the component form of S2 on H − q with caps {e, y}, then glue q onto e through the edge de. The same works at y.
  - **Conjecture 40 from one peeling pair** (in `reduce`). If any opposite pair has a peeling path, the cover from `step_path` gives p + n + 1 ≤ 2f.
- **Residual class.** Connected bipartite graphs that are bridgeless, 2-connected, τ-edge-critical (f(H − e) > f(H) for all e), and have f ≤ n − 3.
  - **H1.** p + n + 1 ≤ 2f, only for class graphs in which no opposite pair has a peeling path.
  - **H2.** S2 for (x, y), only when the slack is 0 or 1 and neither x (avoiding y) nor y (avoiding x) has a peeling path.
- **Census** (TESTED; `attempts/swarm200/w40_S2_0/code/s20_census.c`, run over every connected bipartite graph from `geng -cb n`). It uses the class with f ≤ n − 2, a superset of the residual class.

  | n | class graphs | H2 residual: surviving (x, y) pairs | H1 residual: graphs with no peelable pair |
  |---|---|---|---|
  | 6 | 1 | 0 | 0 |
  | 7 | 1 | 0 | 0 |
  | 8 | 4 | 0 | 0 |
  | 9 | 9 | 0 | 0 |
  | 10 | 34 | 0 | 0 |
  | 11 | 120 | 0 | 0 |
  | 12 | 587 | 0 (93 slack-0/1 graphs, 6564 pairs, all peelable) | 0 |
  | 13 | 3611 (of 2,241,730 connected bipartite) | 0 (688 slack-1 graphs, no slack 0, 57580 pairs, all peelable) | 0 |

  So neither residual has a known instance; these tables are the evidence. A residual instance would be a counterexample to the S2 form of the peeling conjecture (★). (★) is CONJECTURED in `endpoint_peeling.md` and was tested there for the one-end form only.
- **Not claimed.** Neither H1 nor H2 is proved. S2, which contains bipartite Conjecture 40, is still open. The 2-connectivity hypothesis does not shrink the class, by lemma C1 of `peel_critical_structure.md`. The computer counts are evidence only.
- **Gate.** The parent R1.H2.R1 is merged (PR #26434). `oma_check_reduction.sh` passes: lint ok (2 hypotheses, no extra defs), compiles, and `main` depends only on [propext, Classical.choice, Quot.sound].
- **Files.** Source is `attempts/swarm200/w40_S2_0/s20_R5.lean` (2301 lines, sha256 4b7fbcd3…). It is built from `w40_S2_1/s21_combined.lean`, w40_S2_0's `s20_cut.lean` and `s20_path.lean`, and w40_S2_2's `s2t_tau2.lean` block.
