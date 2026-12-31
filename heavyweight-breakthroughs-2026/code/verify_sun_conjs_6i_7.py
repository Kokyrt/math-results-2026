#!/usr/bin/env python3
"""Independent symbolic + 60-digit verification of Zhi-Wei Sun (2023/2025)
Conjecture 6(i) [eqs. (23)-(24)] and Conjecture 7 [eq. (26)] from arXiv:2210.07238v9.
"""
import sympy as sp
import mpmath as mp

def main():
    # 1. Exact Hagen-Rothe derivative check for k=1..10
    b = sp.Symbol('b')
    for k in range(1, 11):
        lhs = sum((b / (b + 3*n)) * sp.binomial(b + 3*n, n) * sp.binomial(3*(k - n), k - n)
                  for n in range(1, k + 1)) + sp.binomial(3*k, k)
        rhs = sp.binomial(b + 3*k, k)
        assert sp.simplify(sp.expand(lhs - rhs)) == 0
        dlhs = sp.limit(sp.diff(lhs, b), b, 0)
        drhs = sp.binomial(3*k, k) * (sp.harmonic(3*k) - sp.harmonic(2*k))
        assert sp.simplify(dlhs - drhs) == 0
    print("CHECK 1 PASS: Hagen-Rothe identity & b=0 derivative verified symbolically for k=1..10.")

    # 2. Exact partial fraction identity in S_3(z) integral
    w, v = sp.symbols('w v', positive=True)
    u = 1 + (w - 1) * v**3
    t = w * v / u
    Fz = w / (3 - 2*w)
    Fzt3 = u / (3 - 2*u)
    integrand = sp.simplify(((Fz - Fzt3) / (1 - t)) * sp.diff(t, v))
    pf = (w / (3 - 2*w)) * (3*(w - 1)*v**2 / (1 + (w - 1)*v**3)
                            - 3*(w - 1)*(v + 1) / ((w - 1)*v**2 + (w - 1)*v - 1))
    assert sp.simplify(integrand - pf) == 0
    print("CHECK 2 PASS: Exact partial fraction identity for S_3(z) verified symbolically.")

    # 3. Symbolic algebraic values for Conj 6(i) and Conj 7
    s3 = sp.sqrt(3)
    w6 = sp.Rational(3, 2) * (s3 - 1)
    assert sp.simplify(2*w6**3 - 27*w6 + 27) == 0
    assert sp.simplify(w6 / (3 - 2*w6) - (1 + s3)/2) == 0
    a6 = sp.sqrtdenest(sp.sqrt(sp.simplify((w6 + 3) / (4*(w6 - 1)))))
    assert sp.simplify(2*a6 - (3 + 2*s3)) == 0
    ratio6 = sp.simplify(((2*a6 - 3)*(2*a6 + 1)) / ((2*a6 + 3)*(2*a6 - 1)))
    assert ratio6 == sp.Rational(1, 2)

    phi = (1 + sp.sqrt(5)) / 2
    z7 = (3 + sp.sqrt(5)) / 54
    w7 = 3 / phi**2
    assert sp.simplify(z7 * w7**3 - (w7 - 1)) == 0
    assert sp.simplify(w7 / (3 - 2*w7) - phi) == 0
    print("CHECK 3 PASS: Exact algebraic specializations for Conj 6(i) and Conj 7 verified.")

    # 4. 60-digit numerical checks
    mp.mp.dps = 60
    H = [mp.mpf(0)]
    N = 400
    for j in range(1, 3*N + 1):
        H.append(H[-1] + mp.mpf(1) / j)

    z6 = mp.mpf(2) / 27
    s2_lhs = mp.fsum(mp.binomial(3*k, k) * z6**k * H[2*k] for k in range(N))
    s3_lhs = mp.fsum(mp.binomial(3*k, k) * z6**k * H[3*k] for k in range(N))
    sq3 = mp.sqrt(3)
    eq23_rhs = mp.mpf('1.5') * (1 + sq3) * mp.log(1 + sq3 / 3) - sq3 * mp.log(2)
    eq24_rhs = mp.mpf('0.5') * (1 + sq3) * (2 * mp.log(1 + sq3) - mp.log(3) / 2) - sq3 * mp.log(2)
    assert abs(s2_lhs - eq23_rhs) < mp.mpf('1e-55')
    assert abs(s3_lhs - eq24_rhs) < mp.mpf('1e-55')

    phi_m = (1 + mp.sqrt(5)) / 2
    z7_m = (3 + mp.sqrt(5)) / 54
    eq26_lhs = mp.fsum(mp.binomial(3*k, k) * z7_m**k * (H[3*k] - H[2*k]) for k in range(N))
    eq26_rhs = phi_m * (mp.log(3) - 2 * mp.log(phi_m))
    assert abs(eq26_lhs - eq26_rhs) < mp.mpf('1e-55')
    print(f"CHECK 4 PASS (60 digits): |eq23|={float(abs(s2_lhs-eq23_rhs)):.2e}, |eq24|={float(abs(s3_lhs-eq24_rhs)):.2e}, |eq26|={float(abs(eq26_lhs-eq26_rhs)):.2e}.")
    print("OVERALL BT-06: PASS")

if __name__ == "__main__":
    main()
