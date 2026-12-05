# Independent re-check (written from scratch, not importing engine.py) of:
#   "no sign pattern of (C,R) for config O (s=+,-,+,-), n=7, m=4 satisfies the proved necessary conditions".
# Different code path: M^alpha computed by symbolic inversion in sympy; minors expanded as polynomials;
# sign possibilities read from monomials; dual frame relabelled by tracing the cycle; B-LCP solvability by complete grid.
import itertools, sympy as sp, sys

s = (1, 1, 1, 1) if (len(sys.argv) > 1 and sys.argv[1] == "F") else (1, -1, 1, -1)
n0 = 4
c = sp.symbols('c0:4'); r = sp.symbols('r0:4'); d, dt = sp.symbols('d dt')
M = sp.zeros(5, 5)
for i in range(4):
    M[i, (i+1) % 4] = s[i]; M[i, 4] = c[i]; M[4, i] = r[i]
M[4, 4] = d
Bm = M[:4, :4]; Bi = Bm.inv()
Ma = sp.zeros(5, 5)
Ma[:4, :4] = Bi; Ma[:4, 4] = -Bi*M[:4, 4]; Ma[4, :4] = M[4, :4]*Bi
dtilde_expr = sp.expand(M[4, 4] - (M[4, :4]*Bi*M[:4, 4])[0, 0])
DTE = None
Ma[4, 4] = dt   # d~ treated as its own sign variable, tied to dtilde_expr below
assert sp.expand(Bm.det()) == -1

_parsed = {}
def _parse(expr):
    key = sp.srepr(expr)
    if key not in _parsed:
        e = sp.expand(expr); terms = []
        if e != 0:
            for term in sp.Add.make_args(e):
                coeff, mon = term.as_coeff_Mul()
                fs = [] if mon == 1 else [f.as_base_exp() for f in sp.Mul.make_args(mon)]
                terms.append((1 if coeff > 0 else -1, [(b, int(ex)) for b, ex in fs]))
        _parsed[key] = terms
    return _parsed[key]

class P_:
    def __init__(self, expr): self.terms = _parse(expr)
def polysigns(expr, val):
    """possible signs of polynomial expr under sign assignment val (dict sym->-1/0/1)."""
    terms = expr.terms if isinstance(expr, P_) else _parse(expr)
    ts = set()
    for sg, fs in terms:
        for b, ex in fs:
            sg *= val[b] ** ex
            if sg == 0: break
        if sg: ts.add(sg)
    if not ts: return {0}
    return ts if len(ts) == 1 else {-1, 0, 1}

DTE = P_(dtilde_expr)
# precompute minors
minP = {}; minD = {}
for size in range(0, 5):
    for Ja in itertools.combinations(range(4), size):
        J = list(Ja) + [4]
        Jd = [i for i in range(4) if i not in Ja] + [4]
        minP[Ja] = (J, P_(M.extract(J, J).det()))
        minD[Ja] = (Jd, P_(Ma.extract(Jd, Jd).det()))
entP = {(a, b): P_(M[a, b]) for a in range(5) for b in range(5)}
entD = {(a, b): P_(Ma[a, b]) for a in range(5) for b in range(5)}

def is_pure_cycle(Smat):
    nz = [(i, j) for i in range(4) for j in range(4) if Smat[i][j] != 0]
    if len(nz) != 4: return False
    succ = dict(nz)
    if len(succ) != 4 or set(succ.values()) != {0, 1, 2, 3} or any(i == j for i, j in nz): return False
    x, seen = 0, []
    for _ in range(4):
        seen.append(x); x = succ[x]
    if x != 0 or len(set(seen)) != 4: return False
    arcs = [Smat[seen[t]][succ[seen[t]]] for t in range(4)]
    pos = [t for t in range(4) if arcs[t] > 0]
    return len(pos) == 4 or (len(pos) == 2 and (pos[1] - pos[0]) == 2)

def row_valid(rv, cv, dv, dtv):
    val = {c[i]: cv[i] for i in range(4)}; val.update({r[i]: rv[i] for i in range(4)}); val[d] = dv; val[dt] = dtv
    # tie d~ to its expression
    if dtv not in polysigns(DTE, val): return False
    for Ja in minP:
        J, pdet = minP[Ja]; Jd, ddet = minD[Ja]
        P = polysigns(pdet, val) & {-x for x in polysigns(ddet, val)}
        if len(J) <= 3: P.discard(-1)
        if len(Jd) <= 3: P.discard(1)
        if not P: return False
        if P == {-1} and len(J) == 4:
            Sm = [[next(iter(polysigns(entP[(a, b)], val))) if len(polysigns(entP[(a, b)], val)) == 1 else 9 for b in J] for a in J]
            if not is_pure_cycle(Sm): return False
        if P == {1} and len(Jd) == 4:
            Sm = [[next(iter(polysigns(entD[(a, b)], val))) if len(polysigns(entD[(a, b)], val)) == 1 else 9 for b in Jd] for a in Jd]
            if not is_pure_cycle(Sm): return False
    return True

types = set()
for rv in itertools.product((-1, 0, 1), repeat=4):
    for cv in itertools.product((-1, 0, 1), repeat=4):
        for dv in (0, 1):
            for dtv in (0, 1):
                if row_valid(rv, cv, dv, dtv): types.add((rv, cv))
types = sorted(types)
print('independent (r,c) row types:', len(types), flush=True)

# frame helpers --------------------------------------------------------
def frame_data(sv):
    Ip = [i for i in range(4) if sv[i] == 1]
    P = {}
    for j in Ip:
        ch = [j]; u = (j - 1) % 4
        while sv[u] != 1:
            ch.insert(0, u); u = (u - 1) % 4
        P[j] = ch
    nxt = {}
    for j in Ip:
        u = (j + 1) % 4
        while sv[u] != 1: u = (u + 1) % 4
        nxt[j] = u
    return Ip, P, nxt

def dual_rows(rows):
    """Compute signs of (c~, r~) of M^alpha from the symbolic entries, then relabel so the cycle runs i -> i+1."""
    # M^alpha alpha-block: Bi entries; find successor map
    succ = {}
    for a in range(4):
        for b in range(4):
            if Bi[a, b] != 0: succ[a] = b
    order = [0]
    while len(order) < 4: order.append(succ[order[-1]])
    sv = tuple(int(sp.sign(Bi[order[t], order[(t+1) % 4]])) for t in range(4))
    out = []
    for (rv, cv) in rows:
        val = {c[i]: cv[i] for i in range(4)}; val.update({r[i]: rv[i] for i in range(4)})
        cn = tuple(next(iter(polysigns(entD[(order[t], 4)], val))) for t in range(4))
        rn = tuple(next(iter(polysigns(entD[(4, order[t])], val))) for t in range(4))
        out.append((rn, cn))
    return sv, out

def comb_ok(sv, rows):
    Ip, P, nxt = frame_data(sv)
    for j in Ip:   # chain peeling
        if not any(rv[u] < 0 for rv, cv in rows for u in P[j]): return False
    for j in Ip:   # chain breaking
        if not any(cv[j] > 0 or any(cv[u] < 0 for u in P[nxt[j]]) for rv, cv in rows): return False
    if len(Ip) == 2:  # cut peeling
        for b in Ip:
            a = [x for x in Ip if x != b][0]
            S = [u for u in P[b] if u != (a + 1) % 4]
            if not any(rv[u] < 0 for rv, cv in rows for u in S): return False
            if not any(rv[u] > 0 for rv, cv in rows for u in S): return False
    return True

def B_solvable(q):
    for z in itertools.product((0, 1, 2), repeat=4):
        w = [s[i]*z[(i+1) % 4] + q[i] for i in range(4)]
        if min(w) >= 0 and all(z[i]*w[i] == 0 for i in range(4)): return True
    return False

TVs = [q for q in itertools.product((-1, 0, 1), repeat=4)
       if all(q[i] >= 0 for i in range(4) if s[i] < 0) and not B_solvable(q)]
print('test vectors:', TVs, flush=True)

def q_kills(rows, q):
    qa = [int(sp.sign(-(Bi*sp.Matrix(q))[i])) for i in range(4)]
    rt = []  # r~ signs per row (unrelabelled, index i of M^alpha)
    for rv, cv in rows:
        val = {c[i]: cv[i] for i in range(4)}; val.update({r[i]: rv[i] for i in range(4)})
        rt.append([next(iter(polysigns(entD[(4, i)], val))) for i in range(4)])
    nK = len(rows)
    for zs in itertools.product((0, 1), repeat=4):      # zs[i]=1: z_i may be >0 (w_i=0); 0: z_i=0
        if not any(zs[i] and q[i] <= 0 for i in range(4)): continue
        if not any((not zs[i]) and qa[i] <= 0 for i in range(4)): continue
        for ks in itertools.product((0, 1), repeat=nK):
            if not any(ks): continue
            # variables: ('z',i), ('w',i), ('k',k)
            zero = {('z', i) for i in range(4) if not zs[i]} | {('w', i) for i in range(4) if zs[i]} | {('k', k) for k in range(nK) if not ks[k]}
            eqs = []
            for i in range(4):
                lhs = {('w', i): 1, ('z', (i+1) % 4): -s[i]}
                for k in range(nK):
                    if rows[k][1][i]: lhs[('k', k)] = -rows[k][1][i]
                eqs.append(({v: a for v, a in lhs.items() if v not in zero}, q[i]))
            bad = False
            for lhs, const in eqs:
                sg = set(lhs.values())
                if (const > 0 and 1 not in sg) or (const < 0 and -1 not in sg): bad = True
            if bad: continue
            bnd = set(zero); ch = True
            while ch:
                ch = False
                for lhs, const in eqs:
                    P_ = [v for v, a in lhs.items() if a > 0]; N_ = [v for v, a in lhs.items() if a < 0]
                    for X, Y in ((P_, N_), (N_, P_)):
                        if all(v in bnd for v in X):
                            for v in Y:
                                if v not in bnd: bnd.add(v); ch = True
            prim = any(ks[k] and any(rows[k][0][i] < 0 and ('z', i) not in bnd for i in range(4)) for k in range(nK))
            dual = any(ks[k] and any(rt[k][i] < 0 and ('w', i) not in bnd for i in range(4)) for k in range(nK))
            if prim and dual: return False
    return True

sv2, _ = dual_rows([((0,)*4, (0,)*4)])
print('dual frame signs', sv2, flush=True)
survivors = 0; checked = 0
for trip in itertools.combinations_with_replacement(range(len(types)), 3):
    rows = [types[t] for t in trip]
    checked += 1
    if not comb_ok(s, rows): continue
    sv2, rows2 = dual_rows(rows)
    if not comb_ok(sv2, rows2): continue
    if any(q_kills(rows, q) for q in TVs): continue
    survivors += 1
    print('SURVIVOR', rows, flush=True)
print('checked', checked, 'survivors', survivors)
