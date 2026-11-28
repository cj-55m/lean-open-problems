#!/usr/bin/env python3
"""R3 referee 2: independent re-implementation of the two-ended model (p1plus_two_ended_model.md):
Lemma N(ii) (commit move = solutions with e_t0 fixed), Lemma I (a),(b), Lemma STEP criterion vs. definition, Theorem DE certificate,
and the 2-set-encoding witness. Written from the lemma file's definitions only."""
import itertools, sys

def pc(x): return bin(x).count('1')

def matchings(B):
    B = list(B)
    if not B: yield []; return
    a = B[0]
    for rest in matchings(B[1:]): yield rest  # a unmatched
    for i in range(1, len(B)):
        b = B[i]; R = B[1:i] + B[i + 1:]
        for rest in matchings(R): yield [(a, b)] + rest

class State:
    def __init__(s, B, A, M):
        s.B = frozenset(B); s.A = [frozenset(a) for a in A]; s.M = [frozenset(p) for p in M]
        s.U = frozenset(x for p in s.M for x in p); s.Mset = set(s.M)
    def C(s, S):
        out = []
        for t, a in enumerate(s.A):
            r = a - S
            if len(r) <= 1 or r in s.Mset: out.append(t)
        return out
    def rho(s, S): return len(S) - len(S & s.U) // 2
    def hpplus(s, witness=False):
        Bl = sorted(s.B)
        for r in range(len(Bl) + 1):
            for S in itertools.combinations(Bl, r):
                S = frozenset(S)
                if len(s.C(S)) > s.rho(S): return (False, S) if witness else False
        return (True, None) if witness else True
    def moves(s):
        for t, a in enumerate(s.A):
            for x, y in itertools.combinations(sorted(a), 2):
                if frozenset((x, y)) not in s.Mset: yield (t, x, y)
    def partner(s, x):
        for p in s.M:
            if x in p: return next(iter(p - {x}))
        return None
    def commit(s, t0, x, y):
        D = {z for z in (x, y) if z in s.U}
        xs = s.partner(x) if x in s.U else x; ys = s.partner(y) if y in s.U else y
        M2 = [p for p in s.M if not (p & {x, y})] + [frozenset((xs, ys))]
        A2 = [a - D for t, a in enumerate(s.A) if t != t0]
        return State(s.B - D, A2, M2), D, frozenset((xs, ys))
    def solutions(s, limit=None):
        sols = []
        opts = [[frozenset(p) for p in itertools.combinations(sorted(a), 2)] for a in s.A]
        for ch in itertools.product(*opts):
            if len(set(ch)) < len(ch): continue
            if any(e in s.Mset for e in ch): continue
            edges = list(s.M) + list(ch)
            deg = {b: 0 for b in s.B}; par = {b: b for b in s.B}
            def find(z):
                while par[z] != z: z = par[z]
                return z
            ok = True
            for e in edges:
                u, w = tuple(e)
                deg[u] += 1; deg[w] += 1
                if deg[u] > 2 or deg[w] > 2: ok = False; break
                ru, rw = find(u), find(w)
                if ru == rw: ok = False; break
                par[ru] = rw
            if ok:
                sols.append(ch)
                if limit and len(sols) >= limit: return sols
        return sols

def HP(A, B):
    Bl = sorted(B)
    for r in range(len(Bl) + 1):
        for S in itertools.combinations(Bl, r):
            S = set(S)
            if sum(1 for a in A if len(set(a) - S) <= 1) > len(S): return False
    return True

def step_criterion(s, t0, x, y):
    _, D, P = s.commit(t0, x, y)
    d = len(D); rest = sorted(s.B - D)
    for r in range(len(rest) + 1):
        for S0 in itertools.combinations(rest, r):
            S = frozenset(S0) | D
            u = len(S & s.U); e = len(S & ({x, y} - s.U))
            tw = sum(1 for t, a in enumerate(s.A) if t != t0 and (a - S) == P)
            delta = d + (u - d + e) // 2 - u // 2
            sigma = s.rho(S) - len(s.C(S))
            if tw + delta > sigma + (1 if t0 in s.C(S) else 0): return False
    return True

def exhaustive(k, nB, check_sol=False):
    B = list(range(nB))
    subs = [frozenset(c) for r in range(2, nB + 1) for c in itertools.combinations(B, r)]
    nst = nhp = nmov = mism = Ifail = Nfail = 0
    Ms = list(matchings(B))
    for A in itertools.combinations_with_replacement(subs, k):
        hp = HP(A, B)
        for M in Ms:
            s = State(B, A, M); nst += 1
            h = s.hpplus()
            if not M and h != hp: Ifail += 1
            if not h: continue
            nhp += 1
            for (t0, x, y) in s.moves():
                nmov += 1
                s2, D, P = s.commit(t0, x, y)
                if s2.hpplus() != step_criterion(s, t0, x, y): mism += 1
                if check_sol:
                    # Lemma N(ii): #solutions of s2 == #solutions of s with e_t0 = {x,y}
                    a = len(s2.solutions())
                    b = sum(1 for ch in s.solutions() if ch[t0] == frozenset((x, y)))
                    if a != b: Nfail += 1
    print(f"exhaustive (|T|,|B|)=({k},{nB}): states={nst} HP+={nhp} moves={nmov} STEP mismatches={mism} LemmaI(a) mismatches={Ifail} LemmaN(ii) mismatches={Nfail}")

def lemmaIb(k, nB):
    # pendant pair {v,d}, d new element in no set: HP+ <=> HP
    B = list(range(nB)); d = nB
    subs = [frozenset(c) for r in range(2, nB + 1) for c in itertools.combinations(B, r)]
    fails = n = 0
    for A in itertools.combinations_with_replacement(subs, k):
        hp = HP(A, B)
        for v in B:
            s = State(B + [d], A, [(v, d)]); n += 1
            if s.hpplus() != hp: fails += 1
    print(f"Lemma I(b) ({k},{nB}): states={n} mismatches={fails}")

def theoremDE():
    A = [{2, 7}, {1, 4, 5, 7}, {1, 3, 4, 6}, {1, 2, 4, 5}]
    s = State(range(8), A, [(0, 5), (2, 6), (3, 7)])
    ok = s.hpplus(); sols = s.solutions()
    mv = list(s.moves()); good = [m_ for m_ in mv if s.commit(*m_)[0].hpplus()]
    print(f"DE(a): HP+={ok} solutions={len(sols)} moves={len(mv)} good={len(good)}")
    # (b) reachability: t1..t4,B,B,B with M empty, commit copies of B to 0-5, 2-6, 3-7
    Bf = set(range(8))
    s0 = State(range(8), A + [Bf, Bf, Bf], [])
    print("DE(b): HP of 7x8 family =", HP(A + [Bf] * 3, range(8)), " HP+ =", s0.hpplus())
    cur = s0; okb = True
    for (x, y) in [(0, 5), (2, 6), (3, 7)]:
        t0 = len(cur.A) - 1
        cur, _, _ = cur.commit(t0, x, y)
        okb &= cur.hpplus()
    same = sorted(map(sorted, cur.A)) == sorted(map(sorted, s.A)) and set(cur.M) == set(s.M)
    print("DE(b): three moves keep HP+ =", okb, " reaches Σ* =", same)
    # (c) P1 start
    A = [{0, 1, 2}, {0, 1, 2, 3, 5}, {0, 1, 4, 5}, {0, 1, 6}, {2, 4, 6}, {3, 4, 5, 6}]
    s = State(list(range(7)) + [7], A, [(5, 7)])
    mv = list(s.moves()); good = [m_ for m_ in mv if s.commit(*m_)[0].hpplus()]
    sols = s.solutions()
    print(f"DE(c): HP={HP(A, range(7))} HP+={s.hpplus()} solutions(deg5<=1)={len(sols)} first moves={len(mv)} good={len(good)}")

def twoset():
    """2-set encoding witness: HP family {01},{23},{0124},{0135},{2345}; normalisation = merge path components of the
    2-sets into one 2-set of their ends (interior points deleted everywhere); invalid if a component of the 2-set graph
    has a vertex of degree >= 3 or a cycle. Ops: shrink A_t to a 2-subset; delete one element from one A_t."""
    A0 = [frozenset(a) for a in ({0, 1}, {2, 3}, {0, 1, 2, 4}, {0, 1, 3, 5}, {2, 3, 4, 5})]
    B0 = frozenset(range(6))
    def normalise(A, B):
        A = list(A); B = set(B)
        while True:
            two = [a for a in A if len(a) == 2]
            deg = {}
            for a in two:
                for z in a: deg[z] = deg.get(z, 0) + 1
            if any(v >= 3 for v in deg.values()): return None
            # find a degree-2 vertex (interior of a chain)
            inner = [z for z, v in deg.items() if v == 2]
            if not inner: return A, B
            z = inner[0]
            e1, e2 = [a for a in two if z in a][:2]
            if e1 == e2: return None  # 2-cycle
            p, q = next(iter(e1 - {z})), next(iter(e2 - {z}))
            if p == q: return None
            A.remove(e1); A.remove(e2)
            A = [a - {z} for a in A] + [frozenset((p, q))]; B.discard(z)
            if any(len(a) < 2 for a in A): return None
    assert HP(A0, B0)
    ops = []
    for t, a in enumerate(A0):
        if len(a) > 2:
            for e in itertools.combinations(sorted(a), 2): ops.append(('shrink', t, e, A0[:t] + [frozenset(e)] + A0[t + 1:]))
        for b in a:
            if len(a) > 2: ops.append(('del', t, b, A0[:t] + [a - {b}] + A0[t + 1:]))
    good = []
    for op in ops:
        r = normalise(op[3], B0)
        if r is None: continue
        A, B = r
        if HP(A, B): good.append(op[:3])
    print(f"2-set encoding: original HP={HP(A0, B0)} ops={len(ops)} ops keeping HP after normalisation={good}")

if __name__ == '__main__':
    theoremDE()
    twoset()
    lemmaIb(2, 4); lemmaIb(3, 4); lemmaIb(2, 5)
    exhaustive(2, 4, check_sol=True); exhaustive(3, 4, check_sol=True); exhaustive(2, 5, check_sol=True)
    exhaustive(3, 5)
    exhaustive(2, 6)
