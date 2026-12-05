import os, sys; HERE = os.path.dirname(os.path.abspath(__file__))
import sys, itertools; sys.path.insert(0, HERE)
from full_class import load, analyse, S, glob, dual
cfg = sys.argv[1]; maxsz = int(sys.argv[2])
T = load(cfg); X = [x for x in T if min(x[0]) < 0 and any(x[1])]
mins = []
for sz in range(1, maxsz + 1):
    cnt = 0
    for idx in itertools.combinations(range(len(X)), sz):
        st = set(idx)
        if any(m <= st for m in mins): continue
        rows = [X[i] for i in idx]
        if glob(S[cfg], rows): continue
        s2, r2 = dual(S[cfg], rows)
        if glob(s2, r2): continue
        if analyse(cfg, rows) is None:
            mins.append(frozenset(idx)); cnt += 1
    print(cfg, 'size', sz, 'new minimal survivors', cnt, flush=True)
for m in mins[:40]: print(cfg, 'MIN', [X[i] for i in sorted(m)])
