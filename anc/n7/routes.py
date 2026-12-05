import os, sys; HERE = os.path.dirname(os.path.abspath(__file__))
import ast
from collections import Counter
mine=[ast.literal_eval(l) for l in open(os.path.join(HERE,'surv_F.txt'))]
theirs=[tuple(ast.literal_eval(l[9:])) for l in open(os.path.join(HERE,'verify_O_F.out')) if l.startswith('SURVIVOR')]
canon=lambda x: tuple(sorted(x))
print('same set:', set(map(canon,mine))==set(map(canon,theirs)), len(mine), len(theirs))
def cb(cols): return all(any(c[j]>0 or c[(j+1)%4]<0 for c in cols) for j in range(4))
def kind(rc): return 'Z' if not any(rc[1]) else ('W' if not any(rc[0]) else 'X')
def A(rows):
    for a,(rr,cc) in enumerate(rows):
        if not any(rr) and 0 not in cc and len(set(cc))==1 and all(not any(rows[b][1]) for b in range(3) if b!=a): return True
    return False
def Zstar(rows):
    # my own reading of the proved lemmas: need column Z zero off-diagonal
    for z,(rz,cz) in enumerate(rows):
        if any(cz): continue
        oth=[b for b in range(3) if b!=z]
        if any(not any(rows[b][1]) for b in oth): continue
        diagbad=lambda j: rz[j]!=0 and rz[j]*rz[(j-1)%4]>0   # DIAG: c_jk!=0 & r_Zj r_Z,j-1>0 impossible if d_kZ!=0
        okall=True
        for k in oth:
            rk,ck=rows[k]
            diag=any(ck[j] and diagbad(j) for j in range(4))
            if not any(rk):
                ok=diag   # DIAG valid for any d_ZZ when r_k=0 (pattern fixed: a killed nonzero c_jk refutes d_kZ!=0)
                if not ok:
                    # chain-breaking variant: if d_kZ!=0 then c_jk=0 at diagbad j; pattern already has those zero -> no info
                    pass
            else:
                piv=any(ck[u] and rz[(u-1)%4]!=0 for u in range(4))  # d_ZZ>0: Thm1.2 in M^Z (r_{k,u-1}=0 already in M)
                ok=piv and diag
            okall&=ok
        if okall: return True
    return False
cnt=Counter(); left=[]
for x in mine:
    sh=''.join(sorted(map(kind,x)))
    a=A(x); zz=Zstar(x)
    cnt[(sh,a,zz)]+=1
    if not a and not zz: left.append(x)
print(cnt); print('uncovered',len(left)); print(left[:5])
