#!/usr/bin/env python3
"""Standalone verification of W19-04: Disproof of Nima Ghanbari (2021) Conjecture 3.8 (arXiv:2108.08552v1)."""
import sympy as sp
import numpy as np

def build_sombor_matrix(a, c, b1, b2):
    n = a + c + b1 + b2
    A, C = list(range(0, a)), list(range(a, a + c))
    B1, B2 = list(range(a + c, a + c + b1)), list(range(a + c + b1, n))
    deg = {u: b1 + b2 for u in A}
    deg.update({u: b1 for u in C})
    deg.update({u: a + c for u in B1})
    deg.update({u: a for u in B2})
    M = sp.zeros(n, n)
    for u in A:
        for v in B1 + B2:
            w = sp.sqrt(deg[u]**2 + deg[v]**2)
            M[u, v] = M[v, u] = w
    for u in C:
        for v in B1:
            w = sp.sqrt(deg[u]**2 + deg[v]**2)
            M[u, v] = M[v, u] = w
    return M

k = sp.Symbol('k', positive=True, integer=True)
for name, (a, c, b1, b2), exp_en in [
    ("G_k", (2*k, 3*k, k, 15*k), 200*k**2),
    ("H_k", (2*k, 4*k, 17*k, 25*k), 1020*k**2),
]:
    w11_sq = (b1 + b2)**2 + (a + c)**2
    w12_sq = (b1 + b2)**2 + a**2
    w21_sq = b1**2 + (a + c)**2
    tr = sp.simplify(a*b1*w11_sq + a*b2*w12_sq + c*b1*w21_sq)
    det = sp.simplify(sp.sqrt(a*c*b1*b2*w12_sq*w21_sq))
    en = sp.simplify(2 * sp.sqrt(tr + 2 * det))
    assert sp.simplify(en - exp_en) == 0

for (a, c, b1, b2), exp_val in [((2, 3, 1, 15), 200), ((4, 6, 2, 30), 800), ((2, 4, 17, 25), 1020)]:
    M = build_sombor_matrix(a, c, b1, b2)
    evals = np.linalg.eigvalsh(np.array(M.evalf(), dtype=float))
    assert abs(float(np.sum(np.abs(evals))) - exp_val) < 1e-8

print("W19-04 Ghanbari Conj 3.8: PASS (Two infinite families G_k -> 200k^2, H_k -> 1020k^2 verified symbolically & via full eigvalsh)")
