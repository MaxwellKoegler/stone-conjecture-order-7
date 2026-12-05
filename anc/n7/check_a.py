import os, sys; HERE = os.path.dirname(os.path.abspath(__file__))
# Independent check (written from scratch, session 3) of the finite/algebraic claims behind
# the shape-(a) exclusion (RESULT §5) and Lemma K / WWZ (NOTES session 3). Exact sympy only.
import ast, itertools, sympy as sp
ok = True
def claim(name, cond):
    global ok
    print(('PASS ' if cond else 'FAIL ') + name); ok &= bool(cond)
# ---- part 1: pattern classification of the 2510 F survivors (independent checker output)
S = [tuple(ast.literal_eval(l[9:])) for l in open(os.path.join(HERE,'verify_O_F.out')) if l.startswith('SURVIVOR')]
claim('2510 survivors', len(S) == 2510)
def kind(row): return 'Z' if not any(row[1]) else ('W' if not any(row[0]) else 'X')
wzz = [x for x in S if sorted(map(kind, x)) == ['W','Z','Z']]
wwz = [x for x in S if sorted(map(kind, x)) == ['W','W','Z']]
wxz = [x for x in S if sorted(map(kind, x)) == ['W','X','Z']]
claim('shape counts 626/1200/684', (len(wzz), len(wwz), len(wxz)) == (626, 1200, 684))
claim('every WZZ has c_W = +-(1,1,1,1)', all(next(r for r in x if kind(r)=='W')[1] in [(1,1,1,1),(-1,-1,-1,-1)] for x in wzz))
claim('every WWZ has Z row r=(-,-,-,-)', all(next(r for r in x if kind(r)=='Z')[0] == (-1,-1,-1,-1) for x in wwz))
# ---- part 2: symbolic identities. Index order: alpha=0..3, then K = [W, k1, k2] = 4,5,6
def ppt(M, Sidx):
    n = M.shape[0]; T = [i for i in range(n) if i not in Sidx]
    A = M.extract(Sidx, Sidx); Ai = A.inv()
    N = sp.zeros(n, n)
    for a, i in enumerate(Sidx):
        for b, j in enumerate(Sidx): N[i, j] = Ai[a, b]
    MST = M.extract(Sidx, T); MTS = M.extract(T, Sidx); MTT = M.extract(T, T)
    X = -Ai * MST; Y = MTS * Ai; Zs = MTT - MTS * Ai * MST
    for a, i in enumerate(Sidx):
        for b, j in enumerate(T): N[i, j] = X[a, b]
    for a, i in enumerate(T):
        for b, j in enumerate(Sidx): N[i, j] = Y[a, b]
        for b, j in enumerate(T): N[i, j] = Zs[a, b]
    return N.applyfunc(sp.simplify)
B = sp.zeros(4, 4)
for i in range(4): B[i, (i+1) % 4] = 1
c = sp.symbols('c0:4'); r1 = sp.symbols('ra0:4'); r2 = sp.symbols('rb0:4')
a, p1, p2, u1, u2, e1, e2, f12, f21 = sp.symbols('a p1 p2 u1 u2 e1 e2 f12 f21')
def build(c, rW, r1, r2, D, cK1=(0,)*4, cK2=(0,)*4):
    M = sp.zeros(7, 7); M[:4, :4] = B
    for i in range(4):
        M[i, 4], M[i, 5], M[i, 6] = c[i], cK1[i], cK2[i]
        M[4, i], M[5, i], M[6, i] = rW[i], r1[i], r2[i]
    M[4:, 4:] = sp.Matrix(D); return M
D = [[a, p1, p2], [u1, e1, f12], [u2, f21, e2]]
M = build(c, (0,)*4, r1, r2, D)
# 3x3 minor {i,W,k}
claim('minor {i,W,k} = c_i p_k r_{k,i}', all(sp.expand(M.extract([i,4,5],[i,4,5]).det() - c[i]*p1*r1[i]) == 0 for i in range(4)))
# pivot on W (a != 0): alpha block B, C-cols -c p_k/a, R rows unchanged, row W = -(0,p1,p2)/a
MW = ppt(M, [4])
claim('M^W alpha block = B', MW[:4,:4] == B)
claim('M^W C-col k1 = -c p1/a', all(sp.simplify(MW[i,5] + c[i]*p1/a) == 0 for i in range(4)))
claim('M^W R rows unchanged, row W off-diag', all(MW[5,i]==r1[i] and MW[4,i]==0 for i in range(4)) and sp.simplify(MW[4,5]+p1/a)==0)
# T2 determinant lemma
x = sp.symbols('x0:4')
X = sp.Matrix(4,1,list(x)); Cv = sp.Matrix(4,1,list(c))
claim('det(B - c x^T) = -(1 - x^T B^{-1} c)', sp.expand((B - Cv*X.T).det() + (1 - (X.T*B.inv()*Cv)[0])) == 0)
claim('B^{-1} c = (c3,c0,c1,c2)', list(B.inv()*Cv) == [c[3], c[0], c[1], c[2]])
# Lemma Z, u_k>0 case (a=0): alpha block of M^{W,k1} = B - c (r1/u1)^T
M0 = M.subs(a, 0); MWk = ppt(M0, [4, 5])
claim('Lemma Z: M^{W,1} alpha = B - c r1^T/u1', sp.simplify(MWk[:4,:4] - (B - Cv*sp.Matrix(1,4,list(r1))/u1)) == sp.zeros(4,4))
# M^alpha entries (general)
Ma = ppt(M, [0,1,2,3])
claim('d~_{kW} = u - sum_i r_{k,i+1} c_i', sp.expand(Ma[5,4] - (u1 - sum(r1[(i+1)%4]*c[i] for i in range(4)))) == 0)
claim('d~_WW=a, d~_Wk=p_k (r_W=0)', Ma[4,4]==a and Ma[4,5]==p1 and Ma[4,6]==p2)
claim('c~_{i+1,W} = -c_i, r~_{k,i} = r_{k,i+1}', all(sp.simplify(Ma[(i+1)%4,4]+c[i])==0 and sp.simplify(Ma[5,i]-r1[(i+1)%4])==0 for i in range(4)))
# u_k = 0 case: PPT on {W,k} of M^alpha has alpha block B^{-1} - c~ x^T with x ∝ r~_k
M1 = M.subs({a:0, u1:0}); Ma1 = ppt(M1, [0,1,2,3]); delta = Ma1[5,4]
MaWk = ppt(Ma1, [4,5])
ct = sp.Matrix(4,1,[Ma1[i,4] for i in range(4)]); rt = sp.Matrix(1,4,[Ma1[5,i] for i in range(4)])
claim('u_k=0: alpha block = B^{-1} - c~ r~_k^T / delta', sp.simplify(MaWk[:4,:4] - (B.inv() - ct*rt/delta)) == sp.zeros(4,4))
# Step 3: e1>0 pivot on k1 with a=0, p2=0, r1=0
M3 = build(c, (0,)*4, (0,)*4, r2, [[0,p1,0],[u1,e1,f12],[u2,f21,e2]]); M31 = ppt(M3, [5])
claim('step3: alpha=B, c_W kept, r_W=0, r2 kept', M31[:4,:4]==B and all(M31[i,4]==c[i] and M31[i,5]==0 and M31[i,6]==0 and M31[4,i]==0 and M31[6,i]==r2[i] for i in range(4)))
claim('step3: d\'_WW=-p1 u1/e1, d\'_W2=-p1 f12/e1', sp.simplify(M31[4,4]+p1*u1/e1)==0 and sp.simplify(M31[4,6]+p1*f12/e1)==0)
# Step 4: e1=0, pivot on {k1,k2}: r'_W = nonzero multiple of r2, C-col W = c, alpha = B
M4 = M3.subs(e1, 0); M412 = ppt(M4, [5,6])
lam = sp.simplify(M412[4,0]/r2[0])
claim('step4: r_W new = lam*r2 with lam = -p1/f21 (nonzero)', all(sp.simplify(M412[4,i]-lam*r2[i])==0 for i in range(4)) and sp.simplify(lam + p1/f21) == 0)
claim('step4: alpha=B, C-col W = c', M412[:4,:4]==B and all(sp.simplify(M412[i,4]-c[i])==0 for i in range(4)))
# Step 5: f21=0
D5 = sp.Matrix([[0,p1,0],[u1,0,f12],[u2,0,e2]])
claim('step5: det D = -p1(u1 e2 - f12 u2)', sp.expand(D5.det() + p1*(u1*e2 - f12*u2)) == 0)
claim('step5: adj(D)_{W,2} = p1 f12', sp.expand(D5.adjugate()[0,2] - p1*f12) == 0)
M5 = build(c, (0,)*4, (0,)*4, r2, D5.tolist()); 
M5K_alpha = (B - sp.Matrix(4,3,lambda i,j: [c[i],0,0][j]) * D5.inv() * sp.Matrix(3,4,lambda k,i: [0,0,r2[i]][k]))
claim('step5: M^K alpha = B - c (D^-1)_{W2} r2^T', sp.simplify(M5K_alpha - (B - Cv*sp.Matrix(1,4,list(r2))*p1*f12/D5.det())) == sp.zeros(4,4))
Ma5 = ppt(M5, [0,1,2,3]); Dt = Ma5[4:,4:]
sig = -sum(r2[(i+1)%4]*c[i] for i in range(4))
claim('step5: D~ = D except (2,W) = u2+sigma', sp.simplify(Dt - (D5 + sp.Matrix(3,3,lambda i,j: sig if (i,j)==(2,0) else 0))) == sp.zeros(3,3))
claim('step5: det D~ = p1 f12 sigma when u1 e2 = f12 u2', sp.simplify(Dt.det().subs(u1, f12*u2/e2) - p1*f12*sig) == 0)
claim('step5: adj(D~)_{W2} = p1 f12', sp.expand(Dt.adjugate()[0,2] - p1*f12) == 0)
# Lemma K: K=[W, X(unused), Z], c_Z=0, r_W=0, r_Z=rz
rz = sp.symbols('z0:4'); dd = sp.Matrix(3,3,sp.symbols('d0:9'))
cx = sp.symbols('cx0:4'); rx = sp.symbols('rx0:4')
MK = build(c, (0,)*4, rx, rz, dd.tolist(), cK1=cx)
claim('Lemma K: minor {i,W,Z} = c_i d_WZ r_Zi', all(sp.expand(MK.extract([i,4,6],[i,4,6]).det() - c[i]*dd[0,2]*rz[i])==0 for i in range(4)))
MaK = ppt(MK, [0,1,2,3])
claim('Lemma K: d~_WW,d~_WZ,d~_ZZ unchanged; d~_ZW = d_ZW - sum r_{Z,i} c_{i-1}',
      MaK[4,4]==dd[0,0] and MaK[4,6]==dd[0,2] and MaK[6,6]==dd[2,2] and sp.expand(MaK[6,4]-(dd[2,0]-sum(rz[i]*c[(i-1)%4] for i in range(4))))==0)
MaKS = ppt(MaK, [4,6]); detN = MaK[4,4]*MaK[6,6]-MaK[4,6]*MaK[6,4]
claim('Lemma K: alpha diag_l = (-d_WZ/det) c_{l-1} r_{Z,l+1}', all(sp.simplify(MaKS[l,l] - (-dd[0,2]/detN)*c[(l-1)%4]*rz[(l+1)%4]) == 0 for l in range(4)))
print('ALL PASS' if ok else 'SOME FAIL')
