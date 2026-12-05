# Sign-level exclusion engine for Stone n=7, m=4 (canonical form of Cao 2611.38511).
# Everything is integer sign arithmetic; every rule is a proved necessary condition (see NOTES.md).
import itertools, sys
from functools import lru_cache

CONFIGS = {'O': (1, -1, 1, -1), 'F': (1, 1, 1, 1)}
m = 4
SG = (-1, 0, 1)

def perm_sign(p):
    s, seen = 1, [False]*len(p)
    for i in range(len(p)):
        if not seen[i]:
            j, L = i, 0
            while not seen[j]:
                seen[j] = True; j = p[j]; L += 1
            if L % 2 == 0: s = -s
    return s

def det_signs(S):
    """set of signs of nonzero Leibniz terms of sign matrix S (list of lists)."""
    n = len(S); out = set()
    for p in itertools.permutations(range(n)):
        t = perm_sign(p)
        for i in range(n):
            t *= S[i][p[i]]
            if t == 0: break
        if t: out.add(t)
    return out

def possible(ts):
    if not ts: return {0}
    if len(ts) == 1: return set(ts)
    return {-1, 0, 1}

def pure_cycle_ok(S):
    """S 4x4 sign block with det<0 forced: must be a pure Hamiltonian 4-cycle, k+ in {2,4}, + arcs non-adjacent if 2."""
    nz = [(i, j) for i in range(4) for j in range(4) if S[i][j]]
    if len(nz) != 4: return False
    succ = {}
    for i, j in nz:
        if i in succ or i == j: return False
        succ[i] = j
    if sorted(succ.values()) != [0, 1, 2, 3] or len(succ) != 4: return False
    cyc = [0]
    while True:
        nx = succ[cyc[-1]]
        if nx == 0: break
        cyc.append(nx)
    if len(cyc) != 4: return False
    signs = [S[cyc[t]][cyc[(t+1) % 4]] for t in range(4)]
    kp = signs.count(1)
    if kp == 4: return True
    if kp == 2: return signs[0] == signs[2]  # positives on opposite arcs
    return False

def primal_block(s, r, c, d):
    # indices 0..3 alpha, 4 = k
    P = [[0]*5 for _ in range(5)]
    for i in range(4): P[i][(i+1) % 4] = s[i]; P[i][4] = c[i]; P[4][i] = r[i]
    P[4][4] = d
    return P

def dual_block(s, r, c, dt):
    Q = [[0]*5 for _ in range(5)]
    for i in range(4):
        Q[(i+1) % 4][i] = s[i]                 # B^{-1}
        Q[(i+1) % 4][4] = -s[i]*c[i]           # c~_{i+1} = -s_i c_i
        Q[4][i] = s[i]*r[(i+1) % 4]            # r~_i = s_i r_{i+1}
    Q[4][4] = dt
    return Q

def sub(S, J): return [[S[a][b] for b in J] for a in J]

def row_ok(s, r, c, d, dt):
    # identity d~ = d - sum_i s_i r_{i+1} c_i  (sign consistency)
    terms = [dt, -d] + [s[i]*r[(i+1) % 4]*c[i] for i in range(4)]
    nzs = {x for x in terms if x}
    if len(nzs) == 1: return False
    P = primal_block(s, r, c, d); Q = dual_block(s, r, c, dt)
    for size in range(0, 5):
        for Ja in itertools.combinations(range(4), size):
            J = list(Ja) + [4]
            Jd = [i for i in range(4) if i not in Ja] + [4]
            pos = possible(det_signs(sub(P, J)))
            # det(M^a)_{Jd} = -det M_J
            pos &= {-x for x in possible(det_signs(sub(Q, Jd)))}
            if len(J) <= 3: pos -= {-1}
            if len(Jd) <= 3: pos -= {1}
            if not pos: return False
            if pos == {-1} and len(J) == 4 and not pure_cycle_ok(sub(P, J)): return False
            if pos == {1} and len(Jd) == 4 and not pure_cycle_ok(sub(Q, Jd)): return False
    return True

def row_types(cfg):
    s = CONFIGS[cfg]; out = []
    for r in itertools.product(SG, repeat=4):
        for c in itertools.product(SG, repeat=4):
            for d in (0, 1):
                for dt in (0, 1):
                    if row_ok(s, r, c, d, dt): out.append((r, c, d, dt))
    return out

# ---------- frame data ----------
def chains(s):
    Ip = [i for i in range(4) if s[i] == 1]
    nxt = {j: Ip[(Ip.index(j) + 1) % len(Ip)] for j in Ip}
    prv = {j: Ip[(Ip.index(j) - 1) % len(Ip)] for j in Ip}
    P = {}
    for j in Ip:
        ch = []; u = (prv[j] + 1) % 4
        while True:
            ch.append(u)
            if u == j: break
            u = (u + 1) % 4
        P[j] = ch
    return Ip, P, nxt, prv

def dual_frame(s, rows):
    # relabel j -> -j: s'_j = s_{-j-1}; c'_j = -s_{-j-1} c_{-j-1}; r'_j = s_{-j} r_{-j+1}
    s2 = tuple(s[(-j-1) % 4] for j in range(4))
    rows2 = []
    for (r, c, d, dt) in rows:
        c2 = tuple(-s[(-j-1) % 4]*c[(-j-1) % 4] for j in range(4))
        r2 = tuple(s[(-j) % 4]*r[(-j+1) % 4] for j in range(4))
        rows2.append((r2, c2, dt, d))
    return s2, rows2

def global_ok_frame(s, rows):
    Ip, P, nxt, prv = chains(s)
    # chain-peeling (Lemma 3.1(3))
    for j in Ip:
        if not any(r[u] < 0 for (r, c, _, _) in rows for u in P[j]): return 'peel'
    # chain-breaking (Lemma 3.1(4))
    for j in Ip:
        if not any(c[j] > 0 or any(c[u] < 0 for u in P[nxt[j]]) for (r, c, _, _) in rows): return 'break'
    # cut-peeling (Lemma 3.2), k_+=2
    if len(Ip) == 2:
        for b in Ip:
            a = prv[b]
            Sset = [u for u in P[b] if u != (a+1) % 4]
            if not any(r[u] < 0 for (r, c, _, _) in rows for u in Sset): return 'cut-'
            if not any(r[u] > 0 for (r, c, _, _) in rows for u in Sset): return 'cut+'
    return None

# ---------- LCP propagation ----------
def B_lcp_solvable(s, q):
    # exact check over complementary bases: w_i = s_i z_{i+1} + q_i
    for Z in itertools.product((0, 1), repeat=4):  # Z[i]=1: z_i basic (w_i=0)
        # w_i=0 rows give z_{i+1} = -q_i/s_i ; z_i=0 for nonbasic
        z = [None]*4; ok = True
        for i in range(4):
            if not Z[i]: z[i] = 0
        for i in range(4):
            if Z[i]:
                v = -q[i]*s[i]
                if z[(i+1) % 4] is None: z[(i+1) % 4] = v
                elif z[(i+1) % 4] != v: ok = False
        if not ok: continue
        z = [0 if x is None else x for x in z]
        if any(x < 0 for x in z): continue
        w = [s[i]*z[(i+1) % 4] + q[i] for i in range(4)]
        if any(w[i] < 0 for i in range(4)): continue
        if any(Z[i] == 0 and False for i in range(4)): continue
        if all(z[i]*w[i] == 0 for i in range(4)): return True
    return False

def test_vectors(s):
    out = []
    for q in itertools.product(SG, repeat=4):
        if any(s[i] == -1 and q[i] < 0 for i in range(4)): continue  # infeasible
        if B_lcp_solvable(s, q): continue
        out.append(q)
    return out

def lcp_excluded(s, rows, q):
    """True if no solution branch survives for LCP((q, t1), M), t large."""
    K = len(rows)
    qa = [-s[(i-1) % 4]*q[(i-1) % 4] for i in range(4)]  # q^alpha on alpha
    # variables: z0..z3 (0..3), w0..w3 (4..7), zk (8..8+K-1)
    for comp in itertools.product((0, 1), repeat=4):  # comp[i]=0: z_i=0 ; 1: w_i=0
        # E0 of M: some i with comp=1 and q_i<=0 ; E0 of M^alpha: some i with comp=0 and qa_i<=0
        if not any(comp[i] == 1 and q[i] <= 0 for i in range(4)): continue
        if not any(comp[i] == 0 and qa[i] <= 0 for i in range(4)): continue
        for sup in itertools.product((0, 1), repeat=K):
            if not any(sup): continue
            zero = set()
            for i in range(4): zero.add(i if comp[i] == 0 else 4 + i)
            for k in range(K):
                if not sup[k]: zero.add(8 + k)
            # equations: w_i - s_i z_{i+1} - sum_k c_ik z_k = q_i
            eqs = []
            for i in range(4):
                coef = {4 + i: 1, (i+1) % 4: -s[i]}
                for k in range(K):
                    if rows[k][1][i]: coef[8 + k] = -rows[k][1][i]
                eqs.append((coef, q[i]))
            # sign feasibility: sum coef*x = const, x>=0
            feas = True
            for coef, const in eqs:
                live = [v for v, a in coef.items() if v not in zero]
                sg = {coef[v] for v in live}
                if const > 0 and not any(x > 0 for x in sg): feas = False
                if const < 0 and not any(x < 0 for x in sg): feas = False
                if const == 0 and len(sg) == 1: pass  # all vars could be zero; fine
            if not feas: continue
            bounded = set(zero)
            changed = True
            while changed:
                changed = False
                for coef, const in eqs:
                    pos = [v for v, a in coef.items() if a > 0 and v not in zero]
                    neg = [v for v, a in coef.items() if a < 0 and v not in zero]
                    for A, Bs in ((pos, neg), (neg, pos)):
                        if all(v in bounded for v in A):
                            for v in Bs:
                                if v not in bounded: bounded.add(v); changed = True
            # primal barrier: exists k in sup with some r_{k,i}<0 and z_i unbounded
            pb = any(sup[k] and any(rows[k][0][i] < 0 and i not in bounded for i in range(4)) for k in range(K))
            # dual barrier: r~_{k,i} = s_i r_{k,i+1} <0 with w_i unbounded
            db = any(sup[k] and any(s[i]*rows[k][0][(i+1) % 4] < 0 and (4+i) not in bounded for i in range(4)) for k in range(K))
            if pb and db:
                return False  # a branch survives
    return True

def analyse(cfg, rows):
    s = CONFIGS[cfg]
    why = global_ok_frame(s, rows)
    if why: return 'P:' + why
    s2, rows2 = dual_frame(s, rows)
    why = global_ok_frame(s2, rows2)
    if why: return 'D:' + why
    for q in TV[cfg]:
        if lcp_excluded(s, rows, q): return 'LCP' + str(q)
    return None

TV = {c: test_vectors(CONFIGS[c]) for c in CONFIGS}

if __name__ == '__main__':
    cfg = sys.argv[1]
    types = row_types(cfg)
    print(cfg, 'row types:', len(types), 'test vectors:', len(TV[cfg]), TV[cfg], flush=True)
    from collections import Counter
    reasons = Counter(); surv = []
    for trip in itertools.combinations_with_replacement(range(len(types)), 3):
        rows = [types[t] for t in trip]
        why = analyse(cfg, rows)
        if why is None: surv.append(rows)
        else: reasons[why.split('(')[0]] += 1
    print('reasons', dict(reasons))
    print('SURVIVORS', len(surv))
    for rows in surv[:60]:
        print(rows)
