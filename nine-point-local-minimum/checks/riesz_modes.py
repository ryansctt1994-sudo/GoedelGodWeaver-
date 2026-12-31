"""Square + regular pentagon on the unit 3-sphere, Riesz s-energy (s=0 means logarithmic).

Normalisation: pair potential f with f'(t) = (1-t)^(-n), n = 1+s/2, t = inner product. This is a positive
multiple of |x-y|^(-s) for s>0, of -log|x-y| for s=0 and of -|x-y|^|s| for -2<s<0 (plus a constant).
Part 1 (numpy)  : full numerical Hessian against the closed form for the pentagon's out-of-plane m=2 modes.
Part 2 (sympy)  : exact weighted quartic for s=0 and s=2, hard variables eliminated exactly.
Part 3 (mpmath) : the exact quartics against direct high-precision energies.
"""
import numpy as np, sympy as sp, mpmath as mp, sys
from sympy import Rational as R
ok = True
def config():
    a, b = np.pi/2*np.arange(4), 2*np.pi/5*np.arange(5); X = np.zeros((9, 4))
    X[:4, 0], X[:4, 1], X[4:, 2], X[4:, 3] = np.cos(a), np.sin(a), np.cos(b), np.sin(b); return X
def hess(X, n):
    N = len(X); T = [np.linalg.svd(x[None])[2][1:] for x in X]; H = np.zeros((3*N, 3*N))
    for i in range(N):
        for j in range(N):
            if i == j: continue
            t = X[i] @ X[j]; f1 = (1-t)**(-n); f2 = n*(1-t)**(-n-1); gi, gj = T[i] @ X[j], T[j] @ X[i]
            H[3*i:3*i+3, 3*i:3*i+3] += f2*np.outer(gi, gi) - f1*t*np.eye(3)
            H[3*i:3*i+3, 3*j:3*j+3] += f2*np.outer(gi, gj) + f1*(T[i] @ T[j].T)
    return H
x = 1/np.sqrt(5); soft = lambda n: 2*(n-((1+x)**n-(1-x)**n)/(2*x))
print("   s    predicted soft eigenvalue   nearest Hessian eigenvalue   #neg  #zero   smallest other")
for s in (-1.5, -1, -.5, 0, .25, .5, 1, 1.5, 1.75, 2, 2.5, 3, 4):
    n = 1+s/2; e = np.linalg.eigvalsh(hess(config(), n)); p = soft(n)
    near = np.sort(np.abs(e-p))[:4]; ok &= near[-1] < 1e-9
    neg = int((e < -1e-9).sum()); zero = int((abs(e) < 1e-9).sum()); rest = np.sort(np.delete(e, np.argsort(abs(e-p))[:4]))
    other = min(v for v in rest if abs(v) > 1e-9)
    want = (4, 6) if (s < 0 or s > 2) else (0, 10) if s in (0, 2) else (0, 6)
    ok &= (neg, zero) == want
    print(f"{s:5.2f}  {p:18.12f}  {e[np.argmin(abs(e-p))]:24.12f}  {neg:8d} {zero:6d}  {other:14.6f}")
# the harmonic spectrum printed by Ballinger et al. (arXiv math/0611451, Section 3.3); our f is twice |x-y|^-2
pub = [0]*10+[4]+[7/4]*2+[9/2]*4+[9]*2+[(25+k*209**.5)/8 for k in (1, -1)]*2+[(31+k*161**.5)/8 for k in (1, -1)]*2
d = np.max(np.abs(np.sort(pub)-np.sort(np.linalg.eigvalsh(hess(config(), 2))/2))); ok &= d < 1e-9
own = [0]*10+[1/2]*2+[3/4]*4+[2]+[9/4]*4+[3]*2+[4]*4      # characteristic polynomial in the reconciliation note, Section 2
d0 = np.max(np.abs(np.sort(own)-np.sort(np.linalg.eigvalsh(hess(config(), 1))/2))); ok &= d0 < 1e-9
print(f"logarithmic Hessian against the 27 eigenvalues in the reconciliation note: largest difference {d0:.1e}")
print(f"harmonic Hessian against the 27 published eigenvalues: largest difference {d:.1e}")
# ---------- part 2
C, S = sp.symbols('C S'); names = 'a b c d t1 t2 t3 v1 v2 w1 w2 k1 k2 l1 l2 m1 m2 g11 g12 g21 g22'
V = sp.symbols(names); a, b, c, d, t1, t2, t3, v1, v2, w1, w2, k1, k2, l1, l2, m1, m2, g11, g12, g21, g22 = V; hard = V[4:]
h = R(1, 2)
e1, e2, sg = [1, 0, -1, 0], [0, 1, 0, -1], [1, -1, 1, -1]
f1, f2 = [1, C, -C-h, -C-h, C], [0, S, 2*S*C, -2*S*C, -S]; F1, F2 = [1, -C-h, C, C, -C-h], [0, 2*S*C, -S, S, -2*S*C]
def red(p):
    """normal form modulo S^2 = 3/4 + C/2, C^2 = 1/4 - C/2"""
    P = sp.Poly(sp.expand(p), S, C); out = {}
    cp = {0: (1, 0), 1: (0, 1)}
    for k in range(2, 60): u, w = cp[k-1]; cp[k] = (w*R(1, 4), u-w*h)          # C^k = u + w C
    res = 0
    for (i, j), co in P.terms():
        q = sp.Integer(1)
        base = sp.Poly((R(3, 4)+C/2)**(i//2)*C**j, C)
        u = sum(cf*cp[m[0]][0] for m, cf in base.terms()); w = sum(cf*cp[m[0]][1] for m, cf in base.terms())
        res += co*(u+w*C)*S**(i % 2)
    return sp.expand(res)
r5 = sp.sqrt(5); toQ = lambda e: sp.nsimplify(sp.expand(sp.expand(e).subs(C, (r5-1)/4)))
sqp = lambda i: [e1[i], e2[i]]
th = [t1*e1[i]+t2*e2[i]+t3*sg[i] for i in range(4)]; ta = [v1*f1[j]+v2*f2[j]+w1*F1[j]+w2*F2[j] for j in range(5)]
q1 = [k1+5*(g11*e1[i]+g21*e2[i])+sg[i]*l1 for i in range(4)]; q2 = [k2+5*(g12*e1[i]+g22*e2[i])+sg[i]*l2 for i in range(4)]
z1 = [a*F1[j]+b*F2[j] for j in range(5)]; z2 = [c*F1[j]+d*F2[j] for j in range(5)]
P1 = [m1+4*(g11*f1[j]+g12*f2[j]) for j in range(5)]; P2 = [m2+4*(g21*f1[j]+g22*f2[j]) for j in range(5)]
# points as dictionaries weight -> 4-vector
pts = []
for i in range(4):
    nn = -(th[i]**2+q1[i]**2+q2[i]**2)/2
    pts.append({0: [e1[i], e2[i], 0, 0], 2: [-th[i]*e2[i], th[i]*e1[i], q1[i], q2[i]], 4: [nn*e1[i], nn*e2[i], 0, 0]})
for j in range(5):
    zz = z1[j]**2+z2[j]**2; r2 = -zz/2; r3 = -(z1[j]*P1[j]+z2[j]*P2[j]); r4 = -(P1[j]**2+P2[j]**2+ta[j]**2)/2-zz**2/8
    pts.append({0: [0, 0, f1[j], f2[j]], 1: [z1[j], z2[j], 0, 0], 2: [P1[j], P2[j], r2*f1[j]-ta[j]*f2[j], r2*f2[j]+ta[j]*f1[j]],
                3: [0, 0, r3*f1[j], r3*f2[j]], 4: [0, 0, r4*f1[j], r4*f2[j]]})
dot = lambda u, w: sum(x*y for x, y in zip(u, w))
def tw(p, q, k): return sum(dot(p[i], q[k-i]) for i in p if (k-i) in q)
def invD(i, j):
    if i > j: i, j = j, i
    if i < 4 and j < 4: return h if (j-i) == 2 else sp.Integer(1)
    if i < 4: return sp.Integer(1)
    return (6+4*C)/5 if (j-i) in (1, 4) else (4-4*C)/5
def quartic(n):
    """exact weight-4 form; lower weights must vanish identically"""
    tot = {k: 0 for k in range(1, 5)}
    for i in range(9):
        for j in range(i+1, 9):
            X = {k: tw(pts[i], pts[j], k) for k in range(1, 5)}; w = invD(i, j)
            co = [w**n, sp.Rational(n)*w**(n+1)/2, sp.Rational(n*(n+1))*w**(n+2)/6, sp.Rational(n*(n+1)*(n+2))*w**(n+3)/24]
            pw = {1: X}
            for m in (2, 3, 4): pw[m] = {k: sum(pw[m-1].get(p, 0)*X.get(k-p, 0) for p in range(1, k)) for k in range(1, 5)}
            for m in range(1, 5):
                for k in range(m, 5): tot[k] += co[m-1]*pw[m][k]
    for k in (1, 2, 3): assert red(tot[k]) == 0, (n, k)
    return red(tot[4])
u1, u2 = a*a+b*b, c*c+d*d
for n, scale, name in ((1, h, "logarithmic, -sum log|x-y|"), (2, h, "harmonic, sum |x-y|^-2")):
    W = sp.expand(scale*quartic(n)); assert not W.has(S)
    W = sp.expand(W.subs(C, (r5-1)/4)); rem = W; pos = []
    P = sp.Poly(W, *hard); Hm = sp.Matrix(17, 17, lambda i, j: sp.radsimp(sp.diff(W, hard[i], hard[j]).subs({v: 0 for v in V})))
    g0 = sp.Matrix([sp.expand(sp.diff(W, y).subs({v: 0 for v in hard})) for y in hard])
    # eliminate block by block
    seen = set(); Q = sp.expand(W.subs({v: 0 for v in hard})); Y = [0]*17; minors = True
    for i in range(17):
        if i in seen: continue
        blk = [i]; 
        for r_ in blk:
            for j in range(17):
                if Hm[r_, j] != 0 and j not in blk: blk.append(j)
        seen |= set(blk); M = Hm.extract(blk, blk); g = g0.extract(blk, [0])
        for k in range(1, len(blk)+1): minors &= bool(M[:k, :k].det() > 0)
        sol = -M.LUsolve(g); Q += sp.expand((g.T*sol)[0]/2)
        for p_, s_ in zip(blk, sol): Y[p_] = sp.expand(sp.radsimp(sp.expand(s_)))
    Q = sp.expand(sp.radsimp(sp.expand(Q)))
    al = sp.radsimp(Q.coeff(a, 4)); be = sp.radsimp(sp.expand(Q).coeff(a, 2).coeff(c, 2)); de = sp.radsimp(sp.expand(Q).coeff(a, 2).coeff(d, 2)-sp.expand(Q).coeff(a, 2).coeff(c, 2))
    form = al*(u1**2+u2**2)+be*u1*u2+de*(a*d-b*c)**2; good = sp.simplify(sp.expand(Q-form)) == 0
    pd = bool(al > 0) and bool(2*al+sp.Min(be, 0) > 0) and bool(de >= 0); ok &= good and pd and minors
    print(f"\n{name}\n  relaxed quartic = {sp.nsimplify(al)}*(A^2+B^2) + ({sp.nsimplify(be)})*A*B + {sp.nsimplify(de)}*(ad-bc)^2"
          f"\n  numerically {float(al):.10f}, {float(be):.10f}, {float(de):.10f};  form exact: {good}, hard block positive definite: {minors}, quartic positive definite: {pd}")
    # ---------- part 3
    mp.mp.dps = 60; rng = np.random.default_rng(5); sc = {C: mp.cos(2*mp.pi/5), S: mp.sin(2*mp.pi/5)}
    fY = [sp.lambdify((a, b, c, d), y, 'mpmath') for y in Y]; fQ = sp.lambdify((a, b, c, d), form, 'mpmath')
    for trial in range(3):
        w = [mp.mpf(int(q))/10 for q in rng.integers(-10, 11, 4)]; yv = [f(*w) for f in fY]; sub = dict(zip(V, w+yv)); sub.update(sc)
        num = [{k: [sp.sympify(q).subs(sub) if not isinstance(q, int) else q for q in p[k]] for k in p if k < 3} for p in pts]
        num = [{k: [mp.mpf(str(sp.N(q, 60))) for q in p[k]] for k in p} for p in num]
        def en(rho):
            Z = []
            for p in num:
                y = [sum(rho**k*p[k][m] for k in p) for m in range(4)]; nr = mp.sqrt(sum(q*q for q in y)); Z.append([q/nr for q in y])
            D = [sum((p-q)**2 for p, q in zip(Z[i], Z[j])) for i in range(9) for j in range(i)]
            return -sum(mp.log(q) for q in D)/2 if n == 1 else sum(1/q for q in D)
        ex = [mp.mpf(10)**-6, mp.mpf(10)**-7]; vals = [(en(r_)-en(mp.mpf(0)))/r_**4 for r_ in ex]
        lim = (10*vals[1]-vals[0])/9; err = abs(lim-fQ(*w)); ok &= err < mp.mpf(10)**-9*(1+abs(fQ(*w)))
        print(f"  direct energy / rho^4 -> {mp.nstr(lim, 14)}   exact quartic {mp.nstr(fQ(*w), 14)}")
print("\nALL CHECKS PASSED" if ok else "\nSOMETHING FAILED"); sys.exit(not ok)
