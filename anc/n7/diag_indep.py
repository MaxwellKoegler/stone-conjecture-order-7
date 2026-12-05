import sympy as sp
# full 6x6 relevant part: alpha={0,1,2,3}, k=4, Z=5; F-cycle; c_Z=0
r=sp.Matrix(2,4,lambda a,b: sp.Symbol('r%d%d'%(a,b))); c=sp.Matrix(4,1,lambda a,b: sp.Symbol('c%d'%a))
d=sp.Matrix(2,2,lambda a,b: sp.Symbol('d%d%d'%(a,b)))
for j in range(4):
    M=sp.zeros(6,6)
    for i in range(4): M[i,(i+1)%4]=1; M[i,4]=c[i]; M[4,i]=r[0,i]; M[5,i]=r[1,i]
    M[4:,4:]=d
    S=[j,4,5]; O=[x for x in range(6) if x not in S]
    N=M.extract(S,S); dt=sp.factor(N.det())
    Ni=N.inv()
    jm=(j-1)%4
    ent=sp.simplify(M[jm,jm]-(M.extract([jm],S)*Ni*M.extract(S,[jm]))[0,0])
    for sub,name in (({r[0,a]:0 for a in range(4)},'r_k=0'),({d[1,1]:0},'dZZ=0')):
        e1=sp.simplify(ent.subs(sub)); e2=sp.factor(dt.subs(sub))
        print(j,name,'det=',e2,' entry=',e1, ' OK' if sp.simplify(e1+r[1,jm]/r[1,j])==0 else ' FAIL')
