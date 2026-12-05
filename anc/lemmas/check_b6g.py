# Exact sanity checks for B6_GENERAL.md (written from scratch, session 7). Integers + sympy only.
import itertools, sympy as sp
ok = True
def arc(s, L, m): return frozenset((s + i) % m for i in range(L))
# (i) Lemma W
for m in range(4, 16):
    W = {x: arc(x - 2, 3, m) for x in range(m)}
    for t in range(1, 6):
        for T in itertools.combinations(range(m), t):
            X = [x for x in range(m) if set(T) <= W[x]]
            if len(X) > max(0, 4 - t): ok = False; print('FAIL W', m, T)
            if t == 2 and len(X) == 2:
                t1, t2 = T
                adj = (t2 - t1) % m in (1, m - 1)
                anti = (m == 4 and (t2 - t1) % m == 2)
                if adj:
                    s = t1 if (t2 - t1) % m == 1 else t2
                    if set(X) != {(s + 1) % m, (s + 2) % m}: ok = False; print('FAIL W2adj', m, T, X)
                elif anti:
                    if set(X) != set(T): ok = False; print('FAIL W2anti', m, T, X)
                else: ok = False; print('FAIL W2class', m, T, X)
# (ii) five-arcs
for m in range(6, 16):
    W5 = {u: arc(u - 1, 5, m) for u in range(m)}
    for P in itertools.combinations(range(m), 4):
        if sum(1 for u in range(m) if set(P) <= W5[u]) > 2: ok = False; print('FAIL W5', m, P)
# (iii) gap-crossing 3-arcs (a = 0 by rotation; b = a + |P(b)|)
for m in range(6, 16):
    a = 0
    for lb in range(3, m - 2):
        b = lb; Gb = {(a + 2 + i) % m for i in range(lb - 1)}; Ga = {(b + 2 + i) % m for i in range(m - lb - 1)}
        assert len(Ga) >= 2 and len(Gb) >= 2 and not (Ga & Gb) and len(Ga | Gb) == m - 2
        for v in range(m):
            A = arc(v, 3, m)
            if (A & Ga) and (A & Gb) and A not in (arc(a, 3, m), arc(b, 3, m)): ok = False; print('FAIL gap', m, lb, v)
# (iv) 5-arc determinant identity
for m in (6, 7):
    s = sp.symbols('s0:%d' % m); cy = sp.symbols('cy0:%d' % m); rx = sp.symbols('rx0:%d' % m)
    dxx, dxy, dyx, dyy = sp.symbols('dxx dxy dyx dyy')
    n = m + 2; M = sp.zeros(n, n)
    for i in range(m): M[i, (i + 1) % m] = s[i]; M[i, m + 1] = cy[i]; M[m, i] = rx[i]
    M[m, m] = dxx; M[m, m + 1] = dxy; M[m + 1, m] = dyx; M[m + 1, m + 1] = dyy
    for i in range(m):
        for L in range(3, m - 2):
            g = [(i + t) % m for t in range(L)]; u = g[-1]; idx = g + [m, m + 1]
            d = sp.expand(M.extract(idx, idx).det())
            mono = sp.Mul(*[s[l] for l in g[:-1]]) * cy[u] * rx[i] * dyx
            if not (sp.expand(d - mono) == 0 or sp.expand(d + mono) == 0): ok = False; print('FAIL det', m, i, L, d)
print('ALL PASS' if ok else 'FAILURES')
