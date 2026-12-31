"""Orthogonal regular p-gon + regular q-gon on the unit 3-sphere, logarithmic energy.

For 3 <= p <= q <= 12 this compares the full numerical Hessian (on the 3(p+q)-dimensional
tangent space, built directly from the energy, not from the note's formulas) with the closed-form
spectrum in Section 2 of NINE_POINTS.md, and prints the stability label.   Needs numpy only.
"""
import numpy as np
def config(p, q):
    a, b = 2*np.pi*np.arange(p)/p, 2*np.pi*np.arange(q)/q
    X = np.zeros((p+q, 4)); X[:p, 0], X[:p, 1] = np.cos(a), np.sin(a); X[p:, 2], X[p:, 3] = np.cos(b), np.sin(b)
    return X
def hessian(X):
    """Riemannian Hessian of -sum_{i<j} log|x_i-x_j| in an orthonormal tangent frame, from first principles:
    second derivative of f(t)=-(1/2)log(2-2t) along geodesics, t=<x_i,x_j>."""
    n = len(X); T = []
    for x in X:
        u, s, vt = np.linalg.svd(x[None]); T.append(vt[1:])          # 3x4 orthonormal tangent basis
    H = np.zeros((3*n, 3*n))
    for i in range(n):
        for j in range(n):
            if i == j: continue
            t = X[i] @ X[j]; f1 = 1/(2*(1-t)); f2 = 1/(2*(1-t)**2)
            gi, gj = T[i] @ X[j], T[j] @ X[i]
            H[3*i:3*i+3, 3*i:3*i+3] += f2*np.outer(gi, gi) - f1*t*np.eye(3)
            H[3*i:3*i+3, 3*j:3*j+3] += f2*np.outer(gi, gj) + f1*(T[i] @ T[j].T)
    grad = [sum(T[i] @ X[j]/(2*(1-X[i] @ X[j])) for j in range(n) if j != i) for i in range(n)]
    return H, np.max(np.abs(grad))
def predicted(p, q):
    """eigenvalues of the Hessian = 2 * (coefficients of the second-order energy E2)"""
    ev = [0]*6 + [(p+q)/8]*4                                          # rotations; relative tilt
    for a, b in ((p, q), (q, p)):                                     # b-gon next to an a-gon
        ev += [(a/2-(m-1)*(b-1-m))/4 for m in range(2, b-1) for _ in range(2)]   # out of plane
        ev += [m*(b-m)/4 for m in range(2, b-1)]                      # in plane
        al, be, ga = (a-1+b/2)/4, (b-1)/4, np.sqrt(a*b/8)           # mean height of a-gon + in-plane m=1 of b-gon
        ev += list(np.linalg.eigvalsh([[al, ga/2], [ga/2, be]]))*2
    return 2*np.sort(ev)
bad = 0; stable = []; marginal = []
for p in range(3, 13):
    for q in range(p, 13):
        H, g = hessian(config(p, q)); e = np.linalg.eigvalsh(H); pr = np.sort(predicted(p, q))
        err = np.max(np.abs(e-pr)); zero = int(np.sum(np.abs(e) < 1e-9)); neg = int(np.sum(e < -1e-9))
        if err > 1e-9 or g > 1e-12: bad += 1; print("MISMATCH", p, q, err, g)
        if neg == 0: (stable if zero == 6 else marginal).append((p, q))
print("pairs compared:", sum(1 for p in range(3, 13) for q in range(p, 13)), " mismatches:", bad)
print("nonnegative Hessian, kernel = rotations only:", stable)
print("nonnegative Hessian, extra zero modes       :", marginal)
raise SystemExit(bad != 0 or stable != [(3, 3), (3, 4), (4, 4), (5, 5)] or marginal != [(4, 5)])
