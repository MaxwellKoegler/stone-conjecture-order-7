import os, sys; HERE = os.path.dirname(os.path.abspath(__file__))
# Session 6. Sign-level exclusion of a whole CLASS of row types, valid for every p (monotonicity, NOTES 2026-12-04 s6).
# Independent re-implementation (does not import engine.py). Integer sign logic only.
import itertools, ast, sys
S = {'O': (1, -1, 1, -1), 'F': (1, 1, 1, 1)}
def load(cfg):
    out = []
    for l in open(os.path.join(HERE,'types.txt')):
        if l.startswith(cfg + ' r '):
            a = l.split(' c ')
            r = ast.literal_eval(a[0][len(cfg) + 3:]); c = ast.literal_eval(a[1].split(' flags')[0])
            out.append((tuple(r), tuple(c)))
    return out
def chains(s):
    Ip = [i for i in range(4) if s[i] == 1]
    nxt = {j: Ip[(Ip.index(j) + 1) % len(Ip)] for j in Ip}; prv = {j: Ip[(Ip.index(j) - 1) % len(Ip)] for j in Ip}
    P = {j: [u % 4 for u in range(prv[j] + 1, prv[j] + 1 + ((j - prv[j] - 1) % 4) + 1)] for j in Ip}
    return Ip, P, nxt, prv
def dual(s, rows):
    s2 = tuple(s[(-j - 1) % 4] for j in range(4))
    return s2, [(tuple(s[(-j) % 4] * r[(-j + 1) % 4] for j in range(4)), tuple(-s[(-j - 1) % 4] * c[(-j - 1) % 4] for j in range(4))) for r, c in rows]
def glob(s, rows):
    Ip, P, nxt, prv = chains(s)
    for j in Ip:
        if not any(r[u] < 0 for r, c in rows for u in P[j]): return 'peel%d' % j
        if not any(c[j] > 0 or any(c[u] < 0 for u in P[nxt[j]]) for r, c in rows): return 'break%d' % j
    if len(Ip) == 2:
        for b in Ip:
            U = [u for u in P[b] if u != (prv[b] + 1) % 4]
            if not any(r[u] < 0 for r, c in rows for u in U): return 'cut-%d' % b
            if not any(r[u] > 0 for r, c in rows for u in U): return 'cut+%d' % b
    return None
def Bsolv(s, q):
    for pat in itertools.product((0, 1), repeat=4):   # pat[i]=1: z_i may be >0 and w_i=0; else z_i=0
        ok = True
        for i in range(4):   # row i involves only z_{i+1}
            v = (i + 1) % 4
            if pat[i]:   # need s_i z_v + q_i = 0 with z_v>=0, z_v=0 if pat[v]=0
                if pat[v]: ok &= (-q[i] * s[i] >= 0)
                else: ok &= (q[i] == 0)
            else:        # need s_i z_v + q_i >= 0
                if pat[v]: ok &= (s[i] == 1 or q[i] >= 0)
                else: ok &= (q[i] >= 0)
        # consistency: a z_v that is forced by row v-1 (pat[v-1]=1) has a single value; rows are disjoint in v, so fine
        if ok: return True
    return False
def tvecs(s):
    return [q for q in itertools.product((-1, 0, 1), repeat=4)
            if all(not (s[i] == -1 and q[i] < 0) for i in range(4)) and not Bsolv(s, q)]
def branch_survives(s, rows, q):
    qa = [-s[(i - 1) % 4] * q[(i - 1) % 4] for i in range(4)]
    K = len(rows)
    for comp in itertools.product((0, 1), repeat=4):
        if not any(comp[i] and q[i] <= 0 for i in range(4)): continue
        if not any((not comp[i]) and qa[i] <= 0 for i in range(4)): continue
        # vars: ('z',i), ('w',i), ('k',k); dead: z_i if comp[i]==0, w_i if comp[i]==1
        dead = {('z', i) if comp[i] == 0 else ('w', i) for i in range(4)}
        eqs = []
        for i in range(4):
            co = {('w', i): 1, ('z', (i + 1) % 4): -s[i]}
            for k in range(K):
                if rows[k][1][i]: co[('k', k)] = co.get(('k', k), 0) - rows[k][1][i]
            eqs.append((co, q[i]))
        feas = True
        for co, cst in eqs:
            sg = {a for v, a in co.items() if v not in dead and a}
            if cst > 0 and 1 not in sg: feas = False
            if cst < 0 and -1 not in sg: feas = False
        if not feas: continue
        bnd = set(dead); ch = True
        while ch:
            ch = False
            for co, cst in eqs:
                pos = [v for v, a in co.items() if a > 0 and v not in dead]
                neg = [v for v, a in co.items() if a < 0 and v not in dead]
                for A, Bs in ((pos, neg), (neg, pos)):
                    if all(v in bnd for v in A):
                        for v in Bs:
                            if v not in bnd: bnd.add(v); ch = True
        pb = any(r[i] < 0 and ('z', i) not in bnd for r, c in rows for i in range(4))
        db = any(s[i] * r[(i + 1) % 4] < 0 and ('w', i) not in bnd for r, c in rows for i in range(4))
        if pb and db: return True
    return False
def analyse(cfg, rows):
    s = S[cfg]
    w = glob(s, rows)
    if w: return 'P:' + w
    s2, r2 = dual(s, rows)
    w = glob(s2, r2)
    if w: return 'D:' + w
    for q in tvecs(s):
        if not branch_survives(s, rows, q): return 'LCP' + str(q)
    return None
if __name__ == '__main__':
    for cfg in ('F', 'O'):
        T = load(cfg); print(cfg, len(T), 'tv', tvecs(S[cfg]))
        Z = [x for x in T if not any(x[1])]; W = [x for x in T if not any(x[0]) and any(x[1])]
        X = [x for x in T if any(x[0]) and any(x[1])]
        print(' kinds Z W X', len(Z), len(W), len(X))
        for name, cl in [('all', T), ('noZ', W + X), ('noW', Z + X), ('noX', Z + W), ('Z', Z), ('W', W), ('X', X)]:
            print(cfg, name, len(cl), analyse(cfg, cl))
