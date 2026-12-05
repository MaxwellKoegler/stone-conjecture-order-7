import os, sys; HERE = os.path.dirname(os.path.abspath(__file__))
# all 4-multisets of kind-X rows (no row deletable in M for any D) passing every engine filter, cfg given
import sys; sys.path.insert(0, HERE)
from common import *
cfg = sys.argv[1]; s = engine.CONFIGS[cfg]; T = rc_types(cfg)
X = [t for t in T if kind(t) == 'X']
print(cfg, 'X rows', len(X))
surv = []
for q in itertools.combinations_with_replacement(range(len(X)), 4):
    rows = [(X[i][0], X[i][1], 0, 0) for i in q]
    if engine.analyse(cfg, rows) is None: surv.append([X[i] for i in q])
print('all-X survivors (multisets, engine filters in frame M)', len(surv))
for r in surv: print('  ', r, ' kinds in M^a:', [kind(dual_row(s, t)[1]) for t in r])
