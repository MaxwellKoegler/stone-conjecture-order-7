# Independent exact check of algebraic identities used in Cao arXiv 2611.38511.
import itertools, sympy as sp, sys
def build(m, p, s, zeroC=(), zeroR=()):
    n = m + p
    M = sp.zeros(n, n)
    for i in range(m): M[i, (i+1) % m] = s[i]
    for i in range(m):
        for k in range(m, n):
            M[i, k] = 0 if k in zeroC else sp.Symbol(f'c{i}_{k}')
            M[k, i] = 0 if k in zeroR else sp.Symbol(f'r{k}_{i}')
    for k in range(m, n):
        for l in range(m, n): M[k, l] = sp.Symbol(f'd{k}_{l}')
    return M
def ppt(M, beta):
    n = M.shape[0]; b = list(beta); nb = [i for i in range(n) if i not in beta]
    A11 = M.extract(b, b); A12 = M.extract(b, nb); A21 = M.extract(nb, b); A22 = M.extract(nb, nb)
    inv = A11.inv()
    P = sp.zeros(n, n)
    blocks = {(0,0): inv, (0,1): -inv*A12, (1,0): A21*inv, (1,1): A22 - A21*inv*A12}
    idx = [b, nb]
    for (x, y), blk in blocks.items():
        for a, ia in enumerate(idx[x]):
            for c, ic in enumerate(idx[y]): P[ia, ic] = blk[a, c]
    return P.applyfunc(sp.simplify)
bad = 0
for m in (4, 5, 6):
    for s in itertools.product((1, -1), repeat=m):
        if s.count(1) % 2 or s.count(1) == 0: continue
        for p in (1, 2):
            if m == 6 and p == 2 and s != (1, 1, -1, 1, -1, -1): continue
            M = build(m, p, s); n = m + p; alpha = set(range(m))
            assert sp.expand(M.extract(list(range(m)), list(range(m))).det()) == -1
            Ma = ppt(M, alpha)
            for i in range(m):
                for k in range(m, n):
                    if sp.expand(Ma[(i+1) % m, k] + s[i]*M[i, k]) != 0: bad += 1; print('c~ fail', m, s, i, k)
                    if sp.expand(Ma[k, i] - s[i]*M[k, (i+1) % m]) != 0: bad += 1; print('r~ fail', m, s, i, k)
            # (ii) PPT minor identity, all J
            for r in range(1, n+1):
                for J in itertools.combinations(range(n), r):
                    S = sorted(alpha.symmetric_difference(J))
                    lhs = Ma.extract(list(J), list(J)).det()
                    rhs = (M.extract(S, S).det() if S else 1) / (-1)
                    if sp.simplify(lhs - rhs) != 0: bad += 1; print('minor fail', m, s, J)
            # (iii) contiguous arcs
            for i in range(m):
                for L in range(2, m-1):
                    g = [(i+t) % m for t in range(L)]; u = g[-1]
                    for k in range(m, n):
                        d = sp.expand(M.extract(g+[k], g+[k]).det())
                        pr = sp.prod([s[j] for j in g[:-1]])
                        if sp.expand(d - (-1)**L*pr*M[u, k]*M[k, i]) != 0: bad += 1; print('arc fail', m, s, g, k, d)
        print('done', m, s, flush=True)
# (iv) 3x3 minors in Thm 4.2 case m in {4,5}: c_{.,m}=0, r_{m+1,.}=0
for m, s in ((4, (1,1,1,1)), (5, (-1,1,1,1,1))):
    M = build(m, 2, s, zeroC=(m,), zeroR=(m+1,)); Ma = ppt(M, set(range(m)))
    for i in range(m):
        d1 = sp.expand(M.extract([i, m, m+1], [i, m, m+1]).det())
        e1 = sp.Symbol(f'c{i}_{m+1}')*sp.Symbol(f'r{m}_{i}')*sp.Symbol(f'd{m+1}_{m}')
        j = (i+1) % m
        d2 = sp.expand(Ma.extract([j, m, m+1], [j, m, m+1]).det())
        e2 = -s[i]*s[(i+1) % m]*sp.Symbol(f'c{i}_{m+1}')*sp.Symbol(f'r{m}_{(i+2) % m}')*sp.Symbol(f'd{m+1}_{m}')
        if sp.expand(d1-e1) or sp.expand(d2-e2): bad += 1; print('3x3 fail', m, i, d1, d2)
print('TOTAL FAILURES', bad)
