import os, sys; HERE = os.path.dirname(os.path.abspath(__file__))
# Referee's from-scratch LCP-propagation layer (L4) for the O survivors of the sound sign filter.
import ast, itertools
from collections import Counter
s=(1,-1,1,-1)
surv=[ast.literal_eval(l) for l in open(os.path.join(HERE,'surv_O.txt'))]
QS={'q0':(-1,1,1,1),'q2':(1,1,-1,1)}
def killed(rows,q):
    # feasibility precondition: q_i>=0 where s_i=-1
    assert all(q[i]>=0 for i in range(4) if s[i]<0)
    qa=[-s[(i-1)%4]*q[(i-1)%4] for i in range(4)]   # q^alpha_i = -s_{i-1} q_{i-1}
    R=[r for r,c in rows]; C=[c for r,c in rows]
    for st in itertools.product('zw0',repeat=4):
        for ks in range(1,8):
            zK=[(ks>>k)&1 for k in range(3)]
            zpos={('z',i):st[i]=='z' for i in range(4)}
            zpos.update({('w',i):st[i]=='w' for i in range(4)})
            zpos.update({('k',k):bool(zK[k]) for k in range(3)})
            # alpha equations: w_i - s_i z_{i+1} - sum_k c_ik z_k - q_i = 0 ; terms (coef sign, var)
            eqs=[]
            ok=True
            for i in range(4):
                terms=[(1,('w',i)),(-s[i],('z',(i+1)%4))]+[(-C[k][i],('k',k)) for k in range(3) if C[k][i]]
                sg={co for co,v in terms if zpos[v]}
                const=-q[i]
                if const: sg.add(1 if const>0 else -1)
                if len(sg)==1: ok=False; break   # all nonzero parts one sign: sum can't be 0
                eqs.append(terms)
            if not ok: continue
            if not any(st[i]=='z' and q[i]<=0 for i in range(4)): continue   # E0 of M
            if not any(st[i]=='w' and qa[i]<=0 for i in range(4)): continue  # E0 of M^alpha
            bnd={v for v in zpos if not zpos[v]}
            ch=True
            while ch:
                ch=False
                for terms in eqs:
                    P=[v for co,v in terms if co>0 and zpos[v]]; N=[v for co,v in terms if co<0 and zpos[v]]
                    for A_,B_ in ((P,N),(N,P)):
                        if all(v in bnd for v in A_) and not all(v in bnd for v in B_):
                            bnd|=set(B_); ch=True
            d_ok=any(zK[k] and any(R[k][i]<0 and ('z',i) not in bnd for i in range(4)) for k in range(3))
            e_ok=any(zK[k] and any(s[i]*R[k][(i+1)%4]<0 and ('w',i) not in bnd for i in range(4)) for k in range(3))
            if d_ok and e_ok: return False   # branch alive
    return True
cnt=Counter(); alive=[]
for x in surv:
    a=killed(x,QS['q0']); b=killed(x,QS['q2'])
    cnt[(a,b)]+=1
    if not (a or b): alive.append(x)
print(cnt,'alive',len(alive)); print(alive[:3])
