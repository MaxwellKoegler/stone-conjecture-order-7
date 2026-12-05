import os, sys; HERE = os.path.dirname(os.path.abspath(__file__))
# Exact sympy check of the algebraic identities behind Theorem Z (Lemmas P, K'), DEL0 setting, and R1 (session 3).
import sympy as sp
exec('def ppt' + open(os.path.join(HERE,'check_a.py')).read().split('def ppt')[1].split('B = sp.zeros')[0])  # ppt()
ok=True
def claim(n,c):
    global ok; print(('PASS ' if c else 'FAIL ')+n); ok&=bool(c)
B=sp.zeros(4,4)
for i in range(4): B[i,(i+1)%4]=1
ck=sp.symbols('c0:4'); rk=sp.symbols('r0:4'); rz=sp.symbols('z0:4'); cw=sp.symbols('w0:4'); rw=sp.symbols('v0:4')
dd=sp.Matrix(3,3,sp.symbols('d0:9'))
# K = [k, other, Z]; c_Z = 0; r_k general; other row general
M=sp.zeros(7,7); M[:4,:4]=B
for i in range(4):
    M[i,4],M[i,5],M[i,6]=ck[i],cw[i],0
    M[4,i],M[5,i],M[6,i]=rk[i],rw[i],rz[i]
M[4:,4:]=dd
# Lemma P: pivot on Z: alpha=B, C-col k unchanged, r'_k = r_k - d_kZ r_Z/d_ZZ
MZ=ppt(M,[6])
claim('P: alpha block B', MZ[:4,:4]==B)
claim('P: c_k unchanged, r\'_k = r_k - d_kZ r_Z/d_ZZ', all(sp.simplify(MZ[i,4]-ck[i])==0 and sp.simplify(MZ[4,i]-(rk[i]-dd[0,2]*rz[i]/dd[2,2]))==0 for i in range(4)))
# Lemma K': d_ZZ = 0
M0=M.subs(dd[2,2],0)
claim("K': minor {i,k,Z} = c_ik d_kZ r_Zi (d_ZZ=0)", all(sp.expand(M0.extract([i,4,6],[i,4,6]).det()-ck[i]*dd[0,2]*rz[i])==0 for i in range(4)))
Ma=ppt(M0,[0,1,2,3])
claim("K': d~_ZZ=0, d~_kZ=d_kZ, d~_Zk=d_Zk-sum r_Zi c_{i-1,k}", Ma[6,6]==0 and sp.simplify(Ma[4,6]-dd[0,2])==0 and sp.expand(Ma[6,4]-(dd[2,0]-sum(rz[i]*ck[(i-1)%4] for i in range(4))))==0)
MaS=ppt(Ma,[4,6]); det=-(Ma[4,6]*Ma[6,4])
claim("K': alpha diag_l = -(c_{l-1,k} d_kZ) r_{Z,l+1}/det", all(sp.simplify(MaS[l,l]+ck[(l-1)%4]*dd[0,2]*rz[(l+1)%4]/det)==0 for l in range(4)))
# R1: A = B - c x^T: 2x2 minors {l,l+1} = c_{l+1} x_l, {l,l+2} = 0, diag = -c_l x_l; and for B^{-1}: {l,l+1} = c_l x_{l+1}
x=sp.symbols('x0:4'); C=sp.Matrix(4,1,list(ck)); X=sp.Matrix(1,4,list(x))
A=B-C*X; Ai=B.T-C*X
claim('R1: {l,l+1} minor = c_{l+1} x_l', all(sp.expand(A.extract([l,(l+1)%4],[l,(l+1)%4]).det()-ck[(l+1)%4]*x[l])==0 for l in range(4)))
claim('R1: {l,l+2} minor = 0', all(sp.expand(A.extract([l,(l+2)%4],[l,(l+2)%4]).det())==0 for l in range(4)))
claim('R1~ (B^{-1}): {l,l+1} minor = c_l x_{l+1}', all(sp.expand(Ai.extract([l,(l+1)%4],[l,(l+1)%4]).det()-ck[l]*x[(l+1)%4])==0 for l in range(4)))
# PPT on {k,Z} of M with d_ZZ=0: alpha = B - c_k (-d_kZ/det) r_Z^T  (the r_k term drops)
MkZ=ppt(M0,[4,6]); det0=-(dd[0,2]*dd[2,0])
claim('alpha of M^{k,Z} (d_ZZ=0) = B - c_k mu r_Z^T, mu=-d_kZ/det', sp.simplify(MkZ[:4,:4]-(B-C*sp.Matrix(1,4,list(rz))*(-dd[0,2]/det0)))==sp.zeros(4,4))
# W pivot (r_k = 0): c'_other = c_other - c_k d_k,other/d_kk, r'_other unchanged
MW=ppt(M.subs({rk[i]:0 for i in range(4)}),[4])
claim('pivot on W (r_W=0): alpha=B, r rows kept, c\'_X = c_X - c_W d_WX/d_WW', MW[:4,:4]==B and all(MW[5,i]==rw[i] and sp.simplify(MW[i,5]-(cw[i]-ck[i]*dd[0,1]/dd[0,0]))==0 for i in range(4)))
print('ALL PASS' if ok else 'SOME FAIL')
