import os, sys; HERE = os.path.dirname(os.path.abspath(__file__))
# Referee's from-scratch enumerator (2026-12-03). Sign-level, exact (sympy polynomials, integer signs).
import sys, itertools, sympy as sp
from collections import Counter
cfg = sys.argv[1]
S = {'O': (1,-1,1,-1), 'F': (1,1,1,1)}[cfg]
r = sp.symbols('r0:4'); c = sp.symbols('c0:4'); d, t = sp.symbols('d t')
M = sp.zeros(5,5)
for i in range(4):
    M[i,(i+1)%4] = S[i]; M[i,4] = c[i]; M[4,i] = r[i]
M[4,4] = d
A = list(range(4)); K=[4]
Binv = M[:4,:4].inv()
MA = sp.zeros(5,5)
MA[:4,:4] = Binv; MA[:4,4] = -Binv*M[:4,4]; MA[4,:4] = M[4,:4]*Binv; MA[4,4] = sp.expand(M[4,4] - (M[4,:4]*Binv*M[:4,4])[0,0])
MAt = MA.copy(); MAt[4,4] = t
VARS = list(r)+list(c)+[d,t]
def polyterms(e):
    e = sp.expand(e)
    if e == 0: return []
    P = sp.Poly(e, *VARS)
    return [(int(co), mon) for mon, co in P.terms()]
subsets = [T for n in range(1,6) for T in itertools.combinations(range(5),n) if 4 in T]
minors = []  # (frame, T, [termlists])
for T in subsets:
    minors.append(('M', T, [polyterms(M.extract(list(T),list(T)).det())]))
    minors.append(('A', T, [polyterms(MA.extract(list(T),list(T)).det()), polyterms(MAt.extract(list(T),list(T)).det())]))
dtil = polyterms(MA[4,4])
# sanity: Jacobi identity det(M^a)_J = -det M_{a xor J}
for T in subsets:
    J = sorted(set(T) ^ set(A))
    assert sp.expand(MA.extract(list(T),list(T)).det() + M.extract(J,J).det()) == 0
def sgn_terms(terms, val):
    out=set()
    for co,mon in terms:
        s = 1 if co>0 else -1
        for v,e in zip(val,mon):
            if e: s *= v**e
            if s==0: break
        if s: out.add(s)
    return out
def forced(ts):  # returns forced sign or None
    if not ts: return 0
    if len(ts)==1: return next(iter(ts))
    return None
def pure_cycle(P):
    nz=[(i,j) for i in range(4) for j in range(4) if P[i][j]]
    if len(nz)!=4: return False
    succ={}
    for i,j in nz:
        if i==j or i in succ: return False
        succ[i]=j
    if len(set(succ.values()))!=4: return False
    cyc=[0]
    while succ[cyc[-1]]!=0: cyc.append(succ[cyc[-1]])
    if len(cyc)!=4: return False
    sg=[P[cyc[q]][cyc[(q+1)%4]] for q in range(4)]
    p=[x>0 for x in sg]
    if sum(p)==4: return True
    if sum(p)==2: return not any(p[q] and p[(q+1)%4] for q in range(4))
    return False
def signmat(frame, rv, cv, dv, tv):
    P=[[0]*5 for _ in range(5)]
    if frame=='M':
        for i in range(4): P[i][(i+1)%4]=S[i]; P[i][4]=cv[i]; P[4][i]=rv[i]
        P[4][4]=dv
    else:
        for i in range(4):
            P[(i+1)%4][i]=S[i]          # B^{-1}_{i+1,i}=s_i
            P[(i+1)%4][4]=-S[i]*cv[i]   # c~_{i+1}=-s_i c_i
            P[4][i]=S[i]*rv[(i+1)%4]    # r~_i = s_i r_{i+1}
        P[4][4]=tv
    return P
# check the sign formulas for M^a against sympy
for i in range(4):
    assert sp.simplify(MA[(i+1)%4,4] + S[i]*c[i])==0 and sp.simplify(MA[4,i]-S[i]*r[(i+1)%4])==0
def row_ok(rv,cv,dv,tv):
    val = list(rv)+list(cv)+[dv,tv]
    # d~ identity
    f = forced(sgn_terms(dtil,val))
    if f is not None and f!=tv: return False
    if f is None:
        ts=sgn_terms(dtil,val)
        if tv==0 and False: pass
    # Thm 1.2 (m=4): r_i != 0 => c_{i+1} = 0
    for i in range(4):
        if rv[i] and cv[(i+1)%4]: return False
    for frame,T,tls in minors:
        for tl in tls:
            f = forced(sgn_terms(tl,val))
            if f is None: continue
            if len(T)<=3 and f<0: return False
            if len(T)==4 and f<0:
                P=signmat(frame,rv,cv,dv,tv)
                if not pure_cycle([[P[a][b] for b in T] for a in T]): return False
    return True
types=[]
for rv in itertools.product((-1,0,1),repeat=4):
    for cv in itertools.product((-1,0,1),repeat=4):
        for dv in (0,1):
            for tv in (0,1):
                if row_ok(rv,cv,dv,tv): types.append((rv,cv,dv,tv))
RC=sorted({(a,b) for a,b,_,_ in types})
print(cfg,'row types',len(types),'rc',len(RC),flush=True)
# frames for triple rules: list of (s, R(list of 4-tuples per row), C(list of 4-tuples per column))
def dual(s,R,C):
    s2=tuple(s[(-a-1)%4] for a in range(4))
    C2=[tuple(-s[(-a-1)%4]*col[(-a-1)%4] for a in range(4)) for col in C]
    R2=[tuple(s[(-a)%4]*row[(-a+1)%4] for a in range(4)) for row in R]
    return s2,R2,C2
def chains(s):
    Ip=[i for i in range(4) if s[i]>0]
    P={}
    for j in Ip:
        u=(j-1)%4; ch=[j]
        while s[u]<0: ch.append(u); u=(u-1)%4
        P[j]=ch[::-1]
    nxt={j:min((x for x in Ip if x>j),default=min(Ip)) for j in Ip}
    return Ip,P,nxt
def triple_ok(s,R,C):
    Ip,P,nxt=chains(s)
    for j in Ip:
        if not any(row[u]<0 for row in R for u in P[j]): return 'peel'
        if not any(col[j]>0 or any(col[u]<0 for u in P[nxt[j]]) for col in C): return 'break'
    if len(Ip)==2:
        for b in Ip:
            Pb=P[b][1:]
            if not any(row[u]<0 for row in R for u in Pb): return 'cut-'
            if not any(row[u]>0 for row in R for u in Pb): return 'cut+'
    return None
surv=[]; why=Counter()
for trip in itertools.combinations_with_replacement(range(len(RC)),3):
    rows=[RC[x] for x in trip]
    R=[a for a,b in rows]; C=[b for a,b in rows]
    w=triple_ok(S,R,C)
    if w is None:
        s2,R2,C2=dual(S,R,C); w=triple_ok(s2,R2,C2)
        if w: w='dual-'+w
    if w: why[w]+=1
    else: surv.append(tuple(rows))
print('kills',dict(why)); print('SURV',len(surv))
with open(os.path.join(HERE,'surv_%s.txt'%cfg),'w') as fh:
    for x in surv: fh.write(repr(x)+'\n')
