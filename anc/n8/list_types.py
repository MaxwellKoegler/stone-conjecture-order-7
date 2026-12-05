import os, sys; HERE = os.path.dirname(os.path.abspath(__file__))
import sys; sys.path.insert(0, os.path.join(HERE, '..', 'n7'))
import engine
for cfg in ('F','O'):
    T=engine.row_types(cfg)
    RC=sorted({(r,c) for (r,c,d,dt) in T})
    print(cfg,len(RC))
    for r,c in RC:
        fl=sorted({(d,dt) for (rr,cc,d,dt) in T if (rr,cc)==(r,c)})
        print(cfg,'r',r,'c',c,'flags',fl)
