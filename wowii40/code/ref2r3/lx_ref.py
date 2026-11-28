#!/usr/bin/env python3
"""R3 referee 2: independent check of the LX facts F4, F5 (lx_component_weighted_hypothesis.md) and F1-F3 on random/exhaustive small states."""
import itertools, random

def comps(B, L0):
    par = {b: b for b in B}
    def find(x):
        while par[x] != x: x = par[x]
        return x
    for u, v in L0: par[find(u)] = find(v)
    return {b: find(b) for b in B}

def lx(A, B, L0, U, witness=False):
    cm = comps(B, L0)
    deg = {b: 0 for b in B}
    for u, v in L0: deg[u] += 1; deg[v] += 1
    w = {b: deg[b] + (1 if b in U else 0) for b in B}
    Bl = sorted(B)
    for r in range(len(Bl) + 1):
        for S in itertools.combinations(Bl, r):
            S = set(S)
            cs = sum(1 for a in A if len({cm[x] for x in set(a) - S}) <= 1)
            if 2 * cs > 2 * len(S) - sum(w[x] for x in S) + 1:
                return (False, S, cs) if witness else False
    return (True, None, None) if witness else True

def goal(A, B, L0, U):
    opts = [list(itertools.combinations(sorted(a), 2)) for a in A]
    for ch in itertools.product(*opts):
        E = list(L0) + list(ch)
        if len({frozenset(e) for e in E}) < len(E): continue
        deg = {b: 0 for b in B}; ok = True
        par = {b: b for b in B}
        def find(x):
            while par[x] != x: x = par[x]
            return x
        for u, v in E:
            deg[u] += 1; deg[v] += 1
            ru, rv = find(u), find(v)
            if ru == rv: ok = False; break
            par[ru] = rv
        if not ok: continue
        if all(deg[b] <= 2 - (1 if b in U else 0) for b in B): return True
    return False

def HP(A, B):
    for r in range(len(B) + 1):
        for S in itertools.combinations(sorted(B), r):
            if sum(1 for a in A if len(set(a) - set(S)) <= 1) > len(S): return False
    return True

def hypc(A, B, L0):
    cm = comps(B, L0); C = sorted(set(cm.values()))
    Ac = [{cm[x] for x in a} for a in A]
    return HP(Ac, C)

def hypw(A, B, L0):
    deg = {b: 0 for b in B}
    for u, v in L0: deg[u] += 1; deg[v] += 1
    for r in range(len(B) + 1):
        for S in itertools.combinations(sorted(B), r):
            c = sum(1 for a in A if len(set(a) - set(S)) <= 1)
            if 2 * c > 2 * len(S) - sum(deg[x] for x in S) + 1: return False
    return True

def admissible(B, L0, U, a, b):
    cm = comps(B, L0)
    deg = {x: 0 for x in B}
    for u, v in L0: deg[u] += 1; deg[v] += 1
    w = lambda x: deg[x] + (1 if x in U else 0)
    return cm[a] != cm[b] and w(a) <= 1 and w(b) <= 1

def main():
    B = list(range(7))
    A = [{0, 1, 2, 3, 4}, {3, 4, 5, 6}, {5, 6}]; L0 = [(1, 5), (2, 6), (3, 4)]
    print("F4: HP", HP(A, B), "HYPC", hypc(A, B, L0), "HYPW", hypw(A, B, L0), "Goal", goal(A, B, L0, set()), "LX", lx(A, B, L0, set(), True))
    B = list(range(7)); A = [{0, 1, 5, 6}, {2, 3, 5, 6}, {2, 4, 5, 6}, {3, 4}]; L0 = [(0, 4), (1, 3)]; U = {2}
    print("F5: LX", lx(A, B, L0, U), "Goal", goal(A, B, L0, U))
    keep1 = []; keep2 = []
    for t in range(4):
        for a, b in itertools.combinations(sorted(A[t]), 2):
            if not admissible(B, L0, U, a, b): continue
            A2 = A[:t] + A[t + 1:]
            if lx(A2, B, L0 + [(a, b)], U): keep1.append((t, a, b))
    print("F5: single commits keeping LX:", keep1)
    for t, s in itertools.combinations(range(4), 2):
        for a, b in itertools.combinations(sorted(A[t]), 2):
            if not admissible(B, L0, U, a, b): continue
            L1 = L0 + [(a, b)]
            for c, d in itertools.combinations(sorted(A[s]), 2):
                if not admissible(B, L1, U, c, d): continue
                A2 = [A[i] for i in range(4) if i not in (t, s)]
                if lx(A2, B, L1 + [(c, d)], U): keep2.append(((t, a, b), (s, c, d)))
    print("F5: two-set commits keeping LX:", len(keep2), keep2[:8])
    # F1-F3 random check
    random.seed(1); bad = 0; nlx = 0
    for it in range(3000):
        nB = random.randint(3, 6); k = random.randint(1, 3); B = list(range(nB))
        A = [set(random.sample(B, random.randint(2, nB))) for _ in range(k)]
        # random linear forest
        L0 = []; deg = {b: 0 for b in B}
        for _ in range(random.randint(0, 2)):
            a, b = random.sample(B, 2)
            if deg[a] < 2 and deg[b] < 2 and comps(B, L0)[a] != comps(B, L0)[b]:
                L0.append((a, b)); deg[a] += 1; deg[b] += 1
        U = set(x for x in B if deg[x] < 2 and random.random() < 0.2)
        if lx(A, B, L0, U):
            nlx += 1
            if not (hypc(A, B, L0) and hypw(A, B, L0)): bad += 1
            if not goal(A, B, L0, U): bad += 1000
        if not L0 and not U and lx(A, B, L0, U) != HP(A, B): bad += 1
    print(f"F1/F3 random: LX states={nlx} failures={bad} (also LX=>Goal on these)")

main()
