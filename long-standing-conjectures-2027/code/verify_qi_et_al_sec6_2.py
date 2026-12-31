#!/usr/bin/env python3
"""Standalone verification of W19-06: Qi-Li-Yu-Du-Guo (2019/2021) Sec 6.2 & 6.1 Open Problems (arXiv:1911.05883v1)."""
import mpmath as mp
import sympy as sp

mp.mp.dps = 50

x = sp.Symbol('x', positive=True)
f = 1 / (sp.exp(1 / x) - 1)
q = sp.exp(1 / x) * (1 - 2 * x) + 2 * x + 1
assert sp.simplify(sp.diff(f, x, 2) - sp.exp(1 / x) * q / ((sp.exp(1 / x) - 1)**3 * x**4)) == 0
assert sp.simplify(sp.diff(q, x, 2) - sp.exp(1 / x) / x**4) == 0
assert sp.limit(q, x, sp.oo) == 0 and sp.limit(sp.diff(q, x), x, sp.oo) == 0 and sp.limit(f, x, 0, '+') == 0

def mu_rho(s, lam, rho):
    m, n = len(lam), len(lam[0])
    alpha = [sum(lam[i][j] for j in range(n)) for i in range(m)]
    beta = [sum(lam[i][j] for i in range(m)) for j in range(n)]
    return (
        sum(mp.mpf(1) / mp.expm1(s / a) for a in alpha)
        + sum(mp.mpf(1) / mp.expm1(s / b) for b in beta)
        - mp.mpf(rho) * sum(mp.mpf(1) / mp.expm1(s / lam[i][j]) for i in range(m) for j in range(n))
    )

def test_matrix(lam, rhos, ts):
    m, n = len(lam), len(lam[0])
    alpha = [sum(lam[i][j] for j in range(n)) for i in range(m)]
    beta = [sum(lam[i][j] for i in range(m)) for j in range(n)]
    Lambda = sum(alpha)
    M = max(alpha + beta)
    for rho in rhos:
        rho_mp = mp.mpf(rho)
        for t in ts:
            t_mp = mp.mpf(t)
            lhs1 = sum(a * mp.digamma(1 + a * t_mp) for a in alpha) + sum(b * mp.digamma(1 + b * t_mp) for b in beta) - rho_mp * sum(lam[i][j] * mp.digamma(1 + lam[i][j] * t_mp) for i in range(m) for j in range(n))
            rhs1 = -mp.euler * (2 - rho_mp) * Lambda + mp.quad(lambda s: (1 - mp.exp(-t_mp * s)) * mu_rho(s, lam, rho_mp), [0, M, 5*M, 20*M, mp.inf])
            assert abs(lhs1 - rhs1) < mp.mpf('1e-30')
            lhs2 = sum(a**2 * mp.polygamma(1, 1 + a * t_mp) for a in alpha) + sum(b**2 * mp.polygamma(1, 1 + b * t_mp) for b in beta) - rho_mp * sum(lam[i][j]**2 * mp.polygamma(1, 1 + lam[i][j] * t_mp) for i in range(m) for j in range(n))
            rhs2 = mp.quad(lambda s: s * mp.exp(-t_mp * s) * mu_rho(s, lam, rho_mp), [0, M, 5*M, 20*M, mp.inf])
            assert abs(lhs2 - rhs2) < mp.mpf('1e-30')
        if rho_mp == 2:
            tm_num = mp.quad(lambda s: mu_rho(s, lam, 2), [0, M, 5*M, 20*M, mp.inf])
            tm_ex = sum(a*mp.log(a) for a in alpha) + sum(b*mp.log(b) for b in beta) - 2*sum(lam[i][j]*mp.log(lam[i][j]) for i in range(m) for j in range(n))
            assert abs(tm_num - tm_ex) < mp.mpf('1e-30')

test_matrix([[mp.mpf('0.2'), mp.mpf('0.5')], [mp.mpf('0.3'), mp.mpf('0.9')]], [2, 1.5], [0.1, 2.5])
test_matrix([[mp.mpf('0.1'), mp.mpf('0.4'), mp.mpf('0.6')], [mp.mpf('0.25'), mp.mpf('0.35'), mp.mpf('0.8')]], [2, 1], [0.5, 4.0])
assert mu_rho(mp.mpf('1e-3'), [[mp.mpf('0.3'), mp.mpf('0.7')], [mp.mpf('0.5'), mp.mpf('1.1')]], mp.mpf('2.01')) < 0
print("W19-06 Qi et al. Sec 6.2 & 6.1: PASS (50-dps numerical + SymPy symbolic convexity & total mass verified)")
