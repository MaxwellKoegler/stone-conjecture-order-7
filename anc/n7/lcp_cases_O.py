import os, sys; HERE = os.path.dirname(os.path.abspath(__file__))
import sys, itertools; sys.path.insert(0, HERE)
import engine
from collections import Counter, defaultdict
cfg='O'; s=engine.CONFIGS[cfg]
RC = sorted({(r, c) for (r, c, d, dt) in engine.row_types(cfg)})
types = [(r, c, 0, 0) for (r, c) in RC]
byq = Counter(); shapes = defaultdict(list)
for trip in itertools.combinations_with_replacement(range(len(types)), 3):
    rows = [types[t] for t in trip]
    if engine.global_ok_frame(s, rows): continue
    s2, rows2 = engine.dual_frame(s, rows)
    if engine.global_ok_frame(s2, rows2): continue
    kills = [q for q in engine.TV[cfg] if engine.lcp_excluded(s, rows, q)]
    byq[tuple(kills)] += 1
    key = tuple(sorted((r, c) for (r, c, _, _) in rows if any(c)))
    shapes[key].append(tuple(sorted(r for (r, c, _, _) in rows if not any(c))))
print('kill sets', byq)
print('distinct c!=0 row-multisets:', len(shapes))
for key, v in sorted(shapes.items(), key=lambda kv: -len(kv[1]))[:40]:
    print(len(v), key)
