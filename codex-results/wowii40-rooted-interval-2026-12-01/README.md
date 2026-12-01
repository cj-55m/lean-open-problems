# Rooted representative pairs for WOWII Conjecture 40

These notes prove a rooted representative-pair theorem for linear and circular interval families. They imply Conjecture 40 for connected bipartite graphs having a minimum feedback vertex set whose opposite-side neighborhood families admit circular orders. The 17-vertex root-deletion example distinguishes that sufficient condition from a less restrictive root-deletion criterion.

The written proofs, a separate proof review, and the exact finite cross-checks are included. HPConsequences.lean checks two consequences of the HP hypothesis. The circular theorem and the graph application are given as mathematical arguments. The original conjecture remains open.

Run the checkers from this directory:

```sh
lean HPConsequences.lean
c++ -O3 -std=c++17 -include cstdlib wow40_circular_interval_check.cpp -o /tmp/wow40-circular-check
/tmp/wow40-circular-check
python3 wow40_root_deletion_check.py
```

[Original conjecture and upstream tracking](https://lefttosolve.com/p/WrittenOnTheWallII.GraphConjecture40.conjecture40) · [Previously merged sublemma](https://github.com/lefttosolve2/open-math-agents/pull/35349) · [Related work by C. Ozuya](https://github.com/cozuya/wowii-conjecture-40)
