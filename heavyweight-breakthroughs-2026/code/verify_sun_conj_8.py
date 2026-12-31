#!/usr/bin/env python3
"""Independent symbolic + 55-digit verification of Zhi-Wei Sun (2023/2025)
Conjecture 8 [eq. (27)] from arXiv:2210.07238v9:
  sum_{k>=0} C(4k, 2k) (x(1-x)/4)^k (2H_{4k} - 3H_{2k} + H_k) = sqrt(1-x)/(2x-1) * log(1-x)
for (1 - sqrt(2))/2 <= x < 1/2.
"""
import sympy as sp
import mpmath as mp

def main():
    # 1. Exact algebraic identities in Steps 3-5
    r0, r1, v = sp.symbols('r0 r1 v', positive=True)
    sp_p = r1 - r0
    sp_n = r1 + r0
    # Modulo r0^2 + r1^2 = 1 -> substitute r0^2 = 1 - r1^2
    id1 = sp.expand((1 + sp_p)*(1 + sp_n) - 2*r1*(1 + r1)).subs(r0**2, 1 - r1**2)
    assert sp.simplify(id1) == 0
    id2 = sp.expand((1 - r0)*(1 + sp_n)**2 - (1 + r0)*(1 + sp_p)**2)
    id2 = sp.simplify(id2.subs(r1**2, 1 - r0**2))
    assert id2 == 0

    # Partial fraction identity in Step 4
    lhs_pf = (r1 / (r1**2 - r0**2)) * (2*v*(2*v**2 - 1) / ((v**2 - r1**2)*(v**2 - r0**2))) \
             - 2*v**2 / ((v**2 - r1**2)*(v**2 - r0**2))
    rhs_pf = (1 / (r1**2 - r0**2)) * (2*r1 / (v + r1) + 2*r1*v / (v**2 - r0**2) + 2*r0**2 / (v**2 - r0**2))
    diff_pf = sp.together(lhs_pf - rhs_pf)
    num_pf = sp.expand(sp.numer(diff_pf)).subs(r0**2, 1 - r1**2)
    assert sp.simplify(num_pf) == 0
    print("CHECK 1 PASS: Exact algebraic & partial-fraction identities verified symbolically.")

    # 2. Monotonicity of a_k = C(4k,2k)/16^k * (2H_{4k}-3H_{2k}+H_k) for k=1..200
    mp.mp.dps = 55
    H = [mp.mpf(0)]
    N = 1500
    for j in range(1, 4*N + 1):
        H.append(H[-1] + mp.mpf(1) / j)
    a = [mp.binomial(4*k, 2*k) * mp.power(16, -k) * (2*H[4*k] - 3*H[2*k] + H[k]) for k in range(201)]
    for k in range(1, 200):
        assert a[k + 1] < a[k], f"Monotonicity failed at k={k}"
    print("CHECK 2 PASS: Strict monotonicity a_{k+1} < a_k verified for k=1..199.")

    # 3. 55-digit checks across interior points of ((1-sqrt(2))/2, 1/2)
    for x_str in ['0.35', '0.25', '0.1', '0.0', '-0.1', '-0.18']:
        x = mp.mpf(x_str)
        u = x * (1 - x) / 4
        lhs = mp.fsum(mp.binomial(4*k, 2*k) * u**k * (2*H[4*k] - 3*H[2*k] + H[k]) for k in range(N))
        rhs = mp.sqrt(1 - x) / (2*x - 1) * mp.log(1 - x)
        err = abs(lhs - rhs)
        assert err < mp.mpf('1e-45'), f"Mismatch at x={x_str}: err={err}"
    print("CHECK 3 PASS: 55-digit summation agrees to < 1e-45 across interior points.")
    print("OVERALL BT-07: PASS")

if __name__ == "__main__":
    main()
