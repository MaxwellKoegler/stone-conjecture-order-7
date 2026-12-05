import os, sys; HERE = os.path.dirname(os.path.abspath(__file__))
import sys, time, itertools; sys.path.insert(0, HERE)
import engine
from collections import Counter
cfg = sys.argv[1]
t0 = time.time()
T = engine.row_types(cfg)
RC = sorted({(r, c) for (r, c, d, dt) in T})
types = [(r, c, 0, 0) for (r, c) in RC]
print(cfg, 'types', len(T), 'rc-types', len(RC), 'TV', engine.TV[cfg], 'time', round(time.time()-t0), flush=True)
s = engine.CONFIGS[cfg]
reasons = Counter(); surv = []
for trip in itertools.combinations_with_replacement(range(len(types)), 3):
    rows = [types[t] for t in trip]
    why = engine.analyse(cfg, rows)
    if why is None: surv.append(rows)
    else: reasons[why.split('(')[0]] += 1
print('reasons', dict(reasons), 'time', round(time.time()-t0))
print('SURVIVORS', len(surv))
for rows in surv[:80]: print([(r, c) for (r, c, _, _) in rows])
