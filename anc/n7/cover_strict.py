import os, sys; HERE = os.path.dirname(os.path.abspath(__file__))
# Proposition (coverage) of the paper, checked literally from its statement, using the survivor list surv_F.txt
# written by ref_enum.py.  s = F = (+,+,+,+), so s_{j-1} = 1 in Definition "settled".
# Form (A): one row W with r_W = 0 and c_W four nonzero entries of one sign, the two other rows with c = 0.
# Form (B): one row Z with c_Z = 0, the other two rows have c != 0 and each pair (k, Z) is settled:
#   (i)  r_k = 0 and some j in supp c_k has r_{Z,j-1} r_{Z,j} > 0;
#   (ii) some u in supp c_k has r_{Z,u-1} != 0 and some j in supp c_k has r_{Z,j-1} r_{Z,j} > 0.
import ast
from collections import Counter
rows_list = [ast.literal_eval(l) for l in open(os.path.join(HERE, 'surv_F.txt'))]
def nz(v): return any(x != 0 for x in v)
def formA(P):
    for w in range(3):
        r, c = P[w]
        if not nz(r) and (all(x > 0 for x in c) or all(x < 0 for x in c)) \
           and all(not nz(P[b][1]) for b in range(3) if b != w):
            return True
    return False
def settled(rk, ck, rz):
    T = [j for j in range(4) if ck[j] != 0]
    diag = any(rz[(j - 1) % 4] * rz[j] > 0 for j in T)
    if not nz(rk):
        return diag
    return diag and any(rz[(u - 1) % 4] != 0 for u in T)
def formB(P):
    for z in range(3):
        rz, cz = P[z]
        if nz(cz): continue
        others = [P[b] for b in range(3) if b != z]
        if all(nz(c) for r, c in others) and all(settled(r, c, rz) for r, c in others):
            return True
    return False
cnt = Counter()
for P in rows_list:
    cnt[(formA(P), formB(P))] += 1
print('patterns', len(rows_list))
print('(formA, formB) counts', dict(cnt))
print('uncovered', sum(v for (a, b), v in cnt.items() if not a and not b))
