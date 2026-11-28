#!/usr/bin/env python3
"""Counts, among all families (multisets of k subsets of an m-set) with HP, those that are CRITICAL in the sense of
the Lean H1 of R3: for all t, b in A_t there is S with b not in S, |A_t \\ S| = 2 and |S| <= c(S).
Cross-checks the Lean lemma p1_full: (t,b) is non-critical  <=>  deleting b from A_t keeps HP."""
import sys, itertools
k, m = int(sys.argv[1]), int(sys.argv[2])
subsets = list(range(1 << m)); pc = [bin(x).count("1") for x in subsets]
def c(fam, S): return sum(1 for A in fam if pc[A & ~S] <= 1)
def hp(fam): return all(c(fam, S) <= pc[S] for S in subsets)
nhp = ncrit = mismatch = 0
for fam in itertools.combinations_with_replacement(subsets, k):
    if not hp(fam): continue
    nhp += 1; crit = True
    for i, A in enumerate(fam):
        for b in range(m):
            if not A >> b & 1: continue
            wit = any((not S >> b & 1) and pc[A & ~S] == 2 and pc[S] <= c(fam, S) for S in subsets)
            fam2 = list(fam); fam2[i] = A & ~(1 << b)
            if wit == hp(fam2): mismatch += 1
            if not wit: crit = False
    ncrit += crit
print(f"k={k} m={m}: HP={nhp} critical={ncrit} mismatches(critical-witness vs deletion-keeps-HP)={mismatch}")
