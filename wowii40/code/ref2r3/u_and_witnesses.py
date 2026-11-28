#!/usr/bin/env python3
"""R3 referee 2: Lemma U (padding) exhaustive check and brute-force re-check of the explicit witnesses N1-N11
of p1open_refuted_and_claimX.md. Own code, written from the lemma statements only."""
import itertools, sys
from functools import lru_cache

def pc(x): return bin(x).count('1')

def HP(A, n):
    for S in range(1 << n):
        c = sum(1 for a in A if pc(a & ~S) <= 1)
        if c > pc(S): return False
    return True

def f(A, J): return sum(1 for a in A if pc(a & J) >= 2)

def star(A, n):  # f(J) >= |J|-1 for all J
    return all(f(A, J) >= pc(J) - 1 for J in range(1 << n))

def paths(A, n, v, w=None, first=None):
    """all rainbow Hamiltonian paths from v (list of vertex sequences with label sequences)."""
    out = []
    k = len(A)
    def rec(cur, vis, used, seq, lab):
        if vis == (1 << n) - 1:
            if (w is None or cur == w) and len(lab) == n - 1:
                out.append((tuple(seq), tuple(lab)))
            return
        for t in range(k):
            if used >> t & 1 or not (A[t] >> cur & 1): continue
            for u in range(n):
                if (A[t] >> u & 1) and not (vis >> u & 1):
                    rec(u, vis | 1 << u, used | 1 << t, seq + [u], lab + [t])
    rec(v, 1 << v, 0, [v], [])
    return out

def P1(A, n, v):
    """linear forest with one edge per label (distinct pairs), deg(v)<=1."""
    k = len(A)
    pairs = [[(x, y) for x in range(n) for y in range(x + 1, n) if A[t] >> x & 1 and A[t] >> y & 1] for t in range(k)]
    def ok(edges):
        deg = [0] * n; par = list(range(n))
        def find(x):
            while par[x] != x: par[x] = par[par[x]]; x = par[x]
            return x
        for x, y in edges:
            deg[x] += 1; deg[y] += 1
            if deg[x] > 2 or deg[y] > 2: return False
            rx, ry = find(x), find(y)
            if rx == ry: return False
            par[rx] = ry
        return deg[v] <= 1
    for ch in itertools.product(*pairs):
        if len(set(ch)) == len(ch) and ok(ch): return True
    return False

def m(s): return sum(1 << int(c) for c in s)

def lemmaU():
    tot = mism = p1mis = 0
    for n in range(1, 6):
        for k in range(0, 5):
            for A in itertools.combinations_with_replacement(range(1 << n), k):
                tot += 1
                hp = HP(A, n)
                d = n - k
                if d < 1:
                    if hp: mism += 1  # HP should force d>=1 for B nonempty
                    continue
                Ap = list(A) + [(1 << n) - 1] * (d - 1)
                if hp != star(Ap, n): mism += 1
                if hp and n <= 5 and k <= 3:
                    for v in range(n):
                        if P1(A, n, v) != bool(paths(Ap, n, v)): p1mis += 1
    print(f"Lemma U: families={tot} HP<=>star(padded) mismatches={mism}; P1(A,v)<=>Ham(padded,v) mismatches (k<=3)={p1mis}")

def tightsets(A, n):
    return [J for J in range(1 << n) if pc(J) >= 2 and f(A, J) == pc(J) - 1]

def witnesses():
    res = {}
    # N1
    A = [m('0123'), m('02'), m('13')]; n = 4
    J = m('01'); TJ = [a for a in A if pc(a & J) >= 2]
    quot = [a for a in A if pc(a & J) < 2]  # labels outside T_J, on points j,2,3
    qq = []
    for a in quot:
        b = (1 if a & J else 0) | ((a >> 2 & 1) << 1) | ((a >> 3 & 1) << 2); qq.append(b)
    ham0 = paths(A, n, 0)
    contig = [p for p, _ in ham0 if abs(p.index(0) - p.index(1)) == 1]
    res['N1'] = star(A, n) and J in tightsets(A, n) and not star(qq, 3) and len(contig) == 0
    # N2
    A = [m('045'), m('0134'), m('135'), m('025'), m('1234')]; n = 6
    crit = star(A, n) and all(not star(A[:t] + [A[t] & ~(1 << b)] + A[t + 1:], n) for t in range(5) for b in range(6) if A[t] >> b & 1)
    res['N2'] = crit and all(pc(a) > 2 for a in A) and not any(pc(J) == 5 for J in tightsets(A, n))
    # N3
    A = [m('012'), m('01')]; n = 3
    P = paths(A, n, 0); res['N3'] = star(A, n) and len(P) == 1 and P[0][0] == (0, 1, 2) and P[0][1][0] == 1
    # N4 smallest picture: {01},{01}, v=2, n=3 (n-1 labels)
    A = [m('01'), m('01')]; n = 3
    viol = [J for J in range(1 << n) if f(A, J) < pc(J) - 1]
    res['N4'] = (not paths(A, n, 2)) and set(viol) == {m('02'), m('12')}
    res['N4_detail'] = [bin(J) for J in viol]
    # N5 witness: labels {03},{013},U (n=4), prefix 1-U-2 : unused labels {03},{013}; end 2 lies in no unused label -> no completion
    A = [m('03'), m('013'), m('0123')]; n = 4
    R = m('03'); ok_inv = True
    unused = [A[0], A[1]]
    for K in range(1 << n):
        if K & ~R or pc(K) < 2: continue
        if sum(1 for a in unused if pc(a & K) >= 2) < pc(K) - 1: ok_inv = False
    # completion: from 2 with labels unused over R
    comp = any(True for _ in [0] if any((a >> 2 & 1) for a in unused))
    res['N5'] = ok_inv and not comp and star(A, n)
    # N6 Claim Y: n labels on n points, family {01},{01},{012}, W={012}: no rainbow Ham path avoiding W starting in W
    A = [m('01'), m('01'), m('012')]; n = 3
    star_n = all(f(A, J) >= pc(J) - 1 for J in range(1 << n))
    ok = False
    Aw = [A[0], A[1]]
    for s in range(3):
        if paths(Aw, n, s): ok = True
    res['N6'] = star_n and not ok
    # N7 {03},{023},U, v=2, W={0,3}; hypothesis: no tight K with W<=K<=B-v ; every path from 2 ends at 1
    A = [m('03'), m('023'), m('0123')]; n = 4
    W = m('03'); hyp = not any((K & W) == W and not (K >> 2 & 1) for K in tightsets(A, n))
    ends = {p[-1] for p, _ in paths(A, n, 2)}
    res['N7'] = star(A, n) and hyp and ends == {1}
    # N8 Claim X+: {12},{13},U (n=4), v=0, w=1 : star on sets containing w ; f(K)>=|K| for K containing w, not v; no path 0->1
    A = [m('12'), m('13'), m('0123')]; n = 4
    starw = all(f(A, J) >= pc(J) - 1 for J in range(1 << n) if J >> 1 & 1)
    hypX = not any((K >> 1 & 1) and not (K & 1) for K in tightsets(A, n))
    res['N8'] = starw and hypX and not paths(A, n, 0, w=1) and not star(A, n)
    res['N8b'] = starw and not paths(A, n, 1)  # 'star on sets containing r implies Ham path from r' false, r=1
    # N9 (first form): {12},{012},U on 4 points, v=3, w=0
    def Hyp(A, n, v, w):
        if not star(A, n): return False
        return all(f(A, K) >= pc(K) for K in range(1 << n) if pc(K) >= 2 and (K >> w & 1) and not (K >> v & 1))
    def restrict(A, n, x, t):  # delete point x and label t, relabel
        out = []
        for s, a in enumerate(A):
            if s == t: continue
            b = 0; q = 0
            for i in range(n):
                if i == x: continue
                if a >> i & 1: b |= 1 << q
                q += 1
            out.append(b)
        return out
    def ren(i, x): return i - (1 if i > x else 0)
    A = [m('12'), m('012'), m('0123')]; n = 4; v, w = 3, 0
    first_ok = any(Hyp(restrict(A, n, v, t), n - 1, ren(u, v), ren(w, v)) for t in range(3) if A[t] >> v & 1 for u in range(n) if u != v and A[t] >> u & 1 and u != w)
    res['N9a'] = Hyp(A, n, v, w) and not first_ok
    A = [m('012'), m('023'), m('123'), m('0123')][:3]; n = 4; v, w = 3, 2
    last_ok = any(Hyp(restrict(A, n, w, t), n - 1, ren(v, w), ren(u, w)) for t in range(3) if A[t] >> w & 1 for u in range(n) if u != w and A[t] >> u & 1 and u != v)
    res['N9b'] = Hyp(A, n, v, w) and not last_ok
    # N10: {01},{013},{45},{02345},{12345}, v=2: G(v)=empty and no tight K <= B-v is a terminal segment of a Ham path from v
    A = [m('01'), m('013'), m('45'), m('02345'), m('12345')]; n = 6; v = 2
    TS = tightsets(A, n)
    G = [t for t in range(5) if A[t] >> v & 1 and not any(not (K >> v & 1) and pc(A[t] & K) >= 2 for K in TS)]
    P = paths(A, n, v)
    term = any(sum(1 << x for x in p[n - pc(K):]) == K for p, _ in P for K in TS if not (K >> v & 1) and K != (1 << n) - 1)
    res['N10'] = star(A, n) and G == [] and len(P) > 0 and not term
    # N11: {01},{034},{134},U(5), v=3
    A = [m('01'), m('034'), m('134'), m('01234')]; n = 5; v = 3
    TS = tightsets(A, n)
    G = [t for t in range(4) if A[t] >> v & 1 and not any(not (K >> v & 1) and pc(A[t] & K) >= 2 for K in TS)]
    cont = [K for K in TS if K >> v & 1 and K != (1 << n) - 1]
    minK = [K for K in cont if not any(K2 != K and (K2 & K) == K2 for K2 in cont)]
    P = paths(A, n, v)
    init = any(sum(1 << x for x in p[:pc(K)]) == K for p, _ in P for K in minK)
    res['N11'] = star(A, n) and G == [] and len(P) > 0 and not init
    res['R1_smallest'] = None
    A = [m('01'), m('023'), m('123')]; n = 4; v = 2; TS = tightsets(A, n)
    res['R1_smallest'] = [t for t in range(3) if A[t] >> v & 1 and not any(not (K >> v & 1) and pc(A[t] & K) >= 2 for K in TS)] == [] and star(A, n)
    # Lemma U padding example, N-free: Claim X small exhaustive check (n<=5) as bonus
    for k_, v_ in res.items(): print(k_, v_)

def claimX(nmax=5):
    fails = pairs = 0
    for n in range(3, nmax + 1):
        subs = [s for s in range(1 << n) if pc(s) >= 2]
        for A in itertools.combinations_with_replacement(subs, n - 1):
            if not star(A, n): continue
            TS = tightsets(A, n)
            for v in range(n):
                for w in range(n):
                    if v == w: continue
                    if any((K >> w & 1) and not (K >> v & 1) for K in TS): continue
                    pairs += 1
                    if not paths(list(A), n, v, w=w): fails += 1
    print(f"Claim X (conjectured; bonus) n<={nmax}: hypothesis pairs={pairs} failures={fails}")

if __name__ == '__main__':
    witnesses()
    lemmaU()
    claimX(5)
