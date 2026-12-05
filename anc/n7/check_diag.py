import os, sys; HERE = os.path.dirname(os.path.abspath(__file__))
# Exact sympy check of LEMMA DIAG (session 4), all j, both variants.
import sympy as sp
exec('def ppt' + open(os.path.join(HERE,'check_a.py')).read().split('def ppt')[1].split('B = sp.zeros')[0])
ok=True
ck=sp.symbols('c0:4'); rk=sp.symbols('r0:4'); rz=sp.symbols('z0:4'); co=sp.symbols('o0:4'); ro=sp.symbols('p0:4')
D=sp.Matrix(3,3,sp.symbols('d0:9'))   # K order: k=4, other=5, Z=6
def build(rk_, dzz):
    M=sp.zeros(7,7)
    for i in range(4): M[i,(i+1)%4]=1
    for i in range(4):
        M[i,4],M[i,5],M[i,6]=ck[i],co[i],0
        M[4,i],M[5,i],M[6,i]=rk_[i],ro[i],rz[i]
    M[4:,4:]=D; M[6,6]=dzz; return M
for name,rk_,dzz in (('r_k=0, general d_ZZ',(0,)*4,D[2,2]),('general r_k, d_ZZ=0',rk,0)):
    M=build(rk_,dzz)
    for j in range(4):
        Sx=sorted([j,4,6]); det=M.extract(Sx,Sx).det()
        c1 = sp.expand(det-ck[j]*D[0,2]*rz[j])==0
        N=ppt(M,Sx); c2 = sp.simplify(N[(j-1)%4,(j-1)%4] + rz[(j-1)%4]/rz[j])==0
        print(('PASS' if c1 and c2 else 'FAIL'), name, 'j=%d'%j, 'det', c1, 'diag', c2); ok&=c1 and c2
print('ALL PASS' if ok else 'SOME FAIL')
