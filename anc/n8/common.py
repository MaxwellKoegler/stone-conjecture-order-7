import os, sys; HERE = os.path.dirname(os.path.abspath(__file__))
# DELETION CHECK p = 4 (2026-12-04). Shared helpers: row types, requirement masks, symmetry group.
import sys, itertools
sys.path.insert(0, os.path.join(HERE, '..', 'n7'))
import engine

def rc_types(cfg):
    T = engine.row_types(cfg)
    return sorted({(r, c) for (r, c, d, dt) in T})

def req_masks(s, rc):
    """bitmask of monotone requirements (peel/break/cut-/cut+) that a single row meets in frame s."""
    Ip, P, nxt, prv = engine.chains(s)
    r, c = rc
    bits = []
    for j in Ip: bits.append(any(r[u] < 0 for u in P[j]))
    for j in Ip: bits.append(c[j] > 0 or any(c[u] < 0 for u in P[nxt[j]]))
    if len(Ip) == 2:
        for b in Ip:
            a = prv[b]; S = [u for u in P[b] if u != (a+1) % 4]
            bits.append(any(r[u] < 0 for u in S)); bits.append(any(r[u] > 0 for u in S))
    return sum(1 << i for i, x in enumerate(bits) if x), len(bits)

def dual_row(s, rc):
    s2, rows2 = engine.dual_frame(s, [(rc[0], rc[1], 0, 0)])
    return s2, (rows2[0][0], rows2[0][1])

def rot(rc, k):
    r, c = rc
    return (tuple(r[(i+k) % 4] for i in range(4)), tuple(c[(i+k) % 4] for i in range(4)))

def group_maps(cfg):
    """list of row maps g (functions on (r,c)) forming the symmetry group of the configuration (frames map to frames)."""
    s = engine.CONFIGS[cfg]
    maps = []
    for k in range(4):
        if tuple(s[(i+k) % 4] for i in range(4)) == s:
            maps.append(('rot%d' % k, (lambda kk: (lambda rc: rot(rc, kk)))(k)))
    s2, _ = dual_row(s, ((0,)*4, (0,)*4))
    for k in range(4):
        if tuple(s2[(i+k) % 4] for i in range(4)) == s:
            maps.append(('dual.rot%d' % k, (lambda kk: (lambda rc: rot(dual_row(s, rc)[1], kk)))(k)))
    return maps

def kind(rc):
    r, c = rc
    neg = any(x < 0 for x in r); cz = not any(c)
    if cz and not neg: return 'ZW'   # c = 0 and r >= 0
    if cz: return 'Z'
    if not neg: return 'W'
    return 'X'
