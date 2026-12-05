import os, sys; HERE = os.path.dirname(os.path.abspath(__file__))
# INDEPENDENT certificate checker (session 4, written from scratch): every one of the 2510 F survivor patterns is excluded by
# one of two PROVED routes. Integer/sign logic only.
#  Route A  (RESULT §5): some row W has r_W = 0, c_W in {+(1111), -(1111)}, and the two other C-columns are 0.
#  Route Z* (RESULT §8): some row Z has c_Z = 0, every other row k has c_k != 0, and for every such k, d_kZ != 0 is refuted:
#     W-kind (r_k = 0): DIAG kills c_jk at every j with r_Zj*r_Z,j-1 > 0 (valid for any d_ZZ); refuted if the restricted c_k is 0
#        or chain-breaking (each j witnessed by some c_{j,l}>0 or c_{j+1,l}<0) fails for the modified C.
#     X-kind (r_k != 0): case d_ZZ>0 refuted if some u in supp c_k has r_{k,u-1}=0 and r_{Z,u-1}!=0 (Thm 1.2 in M and M^Z);
#        case d_ZZ=0 refuted if some j in supp c_k has r_Zj*r_Z,j-1 > 0 (DIAG). Both cases needed.
#     Then column Z is 0 off the diagonal -> DEL0.
import ast
S=[tuple(ast.literal_eval(l[9:])) for l in open(os.path.join(HERE,'verify_O_F.out')) if l.startswith('SURVIVOR')]
assert len(S)==2510
def cb_ok(cols):
    return all(any(c[j]>0 or c[(j+1)%4]<0 for c in cols) for j in range(4))
def routeA(rows):
    for a,(r,c) in enumerate(rows):
        if not any(r) and c in [(1,1,1,1),(-1,-1,-1,-1)] and all(not any(rows[b][1]) for b in range(3) if b!=a): return True
    return False
def routeZ(rows):
    for z,(rz,cz) in enumerate(rows):
        if any(cz): continue
        others=[b for b in range(3) if b!=z]
        if any(not any(rows[b][1]) for b in others): continue
        good=True
        for k in others:
            rk,ck=rows[k]
            dbad=[j for j in range(4) if rz[j]*rz[(j-1)%4]>0]
            if not any(rk):
                ck2=tuple(0 if j in dbad else ck[j] for j in range(4))
                cols=[ck2]+[rows[l][1] for l in others if l!=k]
                ok = (not any(ck2)) or (not cb_ok(cols))
            else:
                pos = any(ck[u] and rk[(u-1)%4]==0 and rz[(u-1)%4]!=0 for u in range(4))
                zero = any(ck[j] and j in dbad for j in range(4))
                ok = pos and zero
            good &= ok
        if good: return True
    return False
from collections import Counter
cnt=Counter(); left=[]
for x in S:
    if routeA(x): cnt['A']+=1
    elif routeZ(x): cnt['Z*']+=1
    else: left.append(x)
print(cnt,'uncovered',len(left)); print(left[:5])
