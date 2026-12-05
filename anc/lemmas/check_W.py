# CHECK (integer, exhaustive): window lemma W and the m=5 fact used in Thm 4.2 subcase 2b.
import itertools
ok = True
for m in range(4, 10):
    win = lambda x: {(x-2) % m, (x-1) % m, x % m}
    for t in range(1, m+1):
        for T in itertools.combinations(range(m), t):
            cnt = sum(1 for x in range(m) if set(T) <= win(x))
            bound = max(0, 4 - t) if t <= 3 else 0
            if cnt > bound: ok = False; print('FAIL W', m, T, cnt)
m = 5
for b in range(5):
    S = {b, (b+2) % 5, (b+3) % 5}
    if any(S <= {u % 5, (u+1) % 5, (u+2) % 5} for u in range(5)): ok = False; print('FAIL 2b', b)
print('ALL PASS' if ok else 'FAILURES')
