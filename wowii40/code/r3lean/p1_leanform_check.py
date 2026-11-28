#!/usr/bin/env python3
"""Brute-force test of the Lean statement H1 (= P1) of the R3 reduction, transcribed literally:
for all families A : T -> subsets of B (no restriction on sizes, empty sets allowed),
  HP: for all S subset of B, #{t : |A_t \\ S| <= 1} <= |S|
  => for all v in B there is e : T -> B x B with e_t.1, e_t.2 in A_t, e_t.1 != e_t.2, t -> {e_t.1,e_t.2} injective,
     pair graph acyclic, all degrees <= 2, deg(v) <= 1.
Usage: p1_leanform_check.py k m   (|T| = k, |B| = m; exhaustive over all (2^m)^k families up to order of T)"""
import sys, itertools
k, m = int(sys.argv[1]), int(sys.argv[2])
subsets = list(range(1 << m))
pc = [bin(x).count("1") for x in subsets]
def hp(fam):
    for S in subsets:
        if sum(1 for A in fam if pc[A & ~S] <= 1) > pc[S]: return False
    return True
def solve(fam, v):
    # DFS over t; union-find by component labels, degree array, set of used pairs
    deg = [0]*m; comp = list(range(m)); used = set()
    def rec(i):
        if i == len(fam): return True
        A = fam[i]; el = [x for x in range(m) if A >> x & 1]
        for x, y in itertools.combinations(el, 2):
            if (x, y) in used or comp[x] == comp[y]: continue
            cap = lambda z: 1 if z == v else 2
            if deg[x] >= cap(x) or deg[y] >= cap(y): continue
            old = comp[:]; cx, cy = comp[x], comp[y]
            for z in range(m):
                if comp[z] == cy: comp[z] = cx
            deg[x] += 1; deg[y] += 1; used.add((x, y))
            if rec(i+1): return True
            used.discard((x, y)); deg[x] -= 1; deg[y] -= 1; comp[:] = old
        return False
    return rec(0)
nf = nhp = fail = 0
for fam in itertools.combinations_with_replacement(subsets, k):
    nf += 1
    if not hp(fam): continue
    nhp += 1
    for v in range(m):
        if not solve(fam, v):
            fail += 1; print("FAIL", fam, v)
print(f"k={k} m={m}: families(multisets)={nf} HP={nhp} failures={fail}")
