#!/usr/bin/env python3
"""Independent verification for W18-05: Disproof of Feng Qi (2020) Remark 7.4."""
import sympy as sp
import mpmath as mp

def main():
    mp.mp.dps = 100
    x, lam = sp.Symbol('x', positive=True), sp.Symbol('lam', real=True)

    R_lam = (x**2 + lam*x + 12) / (12 * x**4 * (x + 1)**2)
    R_lam_ser = sp.series(R_lam, x, 0, 0).removeO()
    psi1_ser = 1/x**2 + sp.pi**2/6 - 2*sp.zeta(3)*x
    psi2_ser = -2/x**3 - 2*sp.zeta(3)
    Psi_ser = sp.series(psi1_ser**2 + psi2_ser, x, 0, 0).removeO()
    h_ser = sp.collect(sp.expand(sp.series(Psi_ser - R_lam_ser, x, 0, -1).removeO()), x)
    print("Symbolic Laurent expansion of h_lam(x) as x -> 0+:", h_ser)

    expected = -lam/(12*x**3) + (4*sp.pi**2 - 37 + 2*lam)/(12*x**2)
    assert sp.simplify(h_ser - expected) == 0

    def Psi(t):
        return mp.polygamma(1, t)**2 + mp.polygamma(2, t)
    def h(t, l):
        return Psi(t) - (t**2 + l*t + 12) / (12 * t**4 * (t + 1)**2)

    # First-derivative violations (must be <= 0 for CM!)
    d_mu4 = mp.diff(lambda t: t**4 * (-h(t, mp.mpf(4))), mp.mpf('0.01'))
    d_lam_neg1 = mp.diff(lambda t: t**4 * h(t, mp.mpf(-1)), mp.mpf('0.01'))
    d_lam0 = mp.diff(lambda t: t**4 * h(t, mp.mpf(0)), mp.mpf('0.01'))
    d_lam0_25 = mp.diff(lambda t: t**mp.mpf('2.5') * h(t, mp.mpf(0)), mp.mpf('0.001'))

    print(f"d/dx[x^4(-h_4(x))]|_{{0.01}} = {mp.nstr(d_mu4, 12)} > 0")
    print(f"d/dx[x^4 h_-1(x)]|_{{0.01}}  = {mp.nstr(d_lam_neg1, 12)} > 0")
    print(f"d/dx[x^4 h_0(x)]|_{{0.01}}   = {mp.nstr(d_lam0, 12)} > 0")
    print(f"d/dx[x^2.5 h_0(x)]|_{{0.001}} = {mp.nstr(d_lam0_25, 12)} > 0")
    assert d_mu4 > 0 and d_lam_neg1 > 0 and d_lam0 > 0 and d_lam0_25 > 0
    print("W18-05 PASS: Feng Qi (2020) Remark 7.4 completely disproved.")

if __name__ == "__main__":
    main()
