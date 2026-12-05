# Session 6: exact sympy check of the general-s pair identities used in DELETION.md §4 (m = 4, any p; one k, one Z).
# Frame block on alpha ∪ {k, Z} (6x6); c_Z = 0 (Z has zero C-column). s ranges over all of {±1}^4 (det B = -1 or +1 both
# checked; identities are polynomial and do not use det B = -1 except via B^{-1}).
import sympy as sp, itertools
def frame(s, cZ0=True):
    c = sp.symbols('c0:4'); r = sp.symbols('r0:4'); z = sp.symbols('z0:4')
    dkk, dkZ, dZk, dZZ = sp.symbols('dkk dkZ dZk dZZ')
    M = sp.zeros(6, 6)
    for i in range(4):
        M[i, (i+1) % 4] = s[i]; M[i, 4] = c[i]; M[4, i] = r[i]; M[5, i] = z[i]
    M[4, 4] = dkk; M[4, 5] = dkZ; M[5, 4] = dZk; M[5, 5] = dZZ
    return M, c, r, z, (dkk, dkZ, dZk, dZZ)
def ppt(M, g):
    n = M.shape[0]; g = list(g); h = [i for i in range(n) if i not in g]
    X = M.extract(g, g).inv(); P = sp.zeros(n, n)
    for a, i in enumerate(g):
        for b, j in enumerate(g): P[i, j] = X[a, b]
    Mgh = M.extract(g, h); Mhg = M.extract(h, g)
    A = -X * Mgh; Bm = Mhg * X; Cm = M.extract(h, h) - Mhg * X * Mgh
    for a, i in enumerate(g):
        for b, j in enumerate(h): P[i, j] = A[a, b]
    for a, i in enumerate(h):
        for b, j in enumerate(g): P[i, j] = Bm[a, b]
    for a, i in enumerate(h):
        for b, j in enumerate(h): P[i, j] = Cm[a, b]
    return P
fails = 0
for s in itertools.product((1, -1), repeat=4):
    M, c, r, z, (dkk, dkZ, dZk, dZZ) = frame(s)
    Ma = ppt(M, [0, 1, 2, 3])
    # A1.1 formulas
    for i in range(4):
        if sp.simplify(Ma[(i+1) % 4, 4] + s[i]*c[i]) != 0: fails += 1
        if sp.simplify(Ma[4, i] - s[i]*r[(i+1) % 4]) != 0: fails += 1
    if sp.simplify(Ma[5, 5] - dZZ) != 0 or sp.simplify(Ma[4, 5] - dkZ) != 0 or Ma[0:4, 5] != sp.zeros(4, 1): fails += 1
    for i in range(4):
        # GK(a): 3x3 minor {i,k,Z} of M = c_i dkZ z_i - c_i r_i dZZ
        m3 = M.extract([i, 4, 5], [i, 4, 5]).det()
        if sp.expand(m3 - (c[i]*dkZ*z[i] - c[i]*r[i]*dZZ)) != 0: fails += 1; print('GKa', s, i)
        # GK(b): 3x3 minor {i,k,Z} of M^alpha = -s_{i-1}s_i c_{i-1} dkZ z_{i+1} + (terms with r_k * dZZ)
        m3a = sp.expand(sp.simplify(Ma.extract([i, 4, 5], [i, 4, 5]).det()))
        target = -s[(i-1) % 4]*s[i]*c[(i-1) % 4]*dkZ*z[(i+1) % 4]
        rest = sp.expand(m3a - target)
        if sp.expand(rest.subs(dZZ, 0)) != 0 or sp.expand(rest.subs({r[l]: 0 for l in range(4)})) != 0:
            fails += 1; print('GKb', s, i, rest)
    for j in range(4):
        # DIAG: PPT on {j,k,Z}, entry (j-1,j-1) = -s_{j-1} z_{j-1}/z_j when dZZ=0 or r_k=0
        for sub in ({dZZ: 0}, {r[l]: 0 for l in range(4)}):
            Ms = M.subs(sub)
            det = Ms.extract([j, 4, 5], [j, 4, 5]).det()
            if sp.expand(det - c[j]*dkZ*z[j]) != 0: fails += 1; print('DIAGdet', s, j)
            P = ppt(Ms, [j, 4, 5])
            e = sp.simplify(P[(j-1) % 4, (j-1) % 4] + s[(j-1) % 4]*z[(j-1) % 4]/z[j])
            if e != 0: fails += 1; print('DIAG', s, j, e)
    # Generalised Lemma P: pivot on Z keeps B and c_k, r'_k = r_k - dkZ z / dZZ
    P = ppt(M, [5])
    for i in range(4):
        if sp.simplify(P[i, (i+1) % 4] - s[i]) != 0 or sp.simplify(P[i, 4] - c[i]) != 0: fails += 1
        if sp.simplify(P[4, i] - (r[i] - dkZ*z[i]/dZZ)) != 0: fails += 1
print('pair identities, all 16 sign vectors: FAILS =', fails)
