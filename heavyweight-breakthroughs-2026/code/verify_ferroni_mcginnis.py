#!/usr/bin/env python3
"""Independent verification of Ferroni-McGinnis Conjecture 4.5 (arXiv:2202.11808).
Checks:
1. Direct combinatorial definition of p_{n,m,c}(x) vs Theorem 3.11 multiaffine lift.
2. Exact palindromicity of p_{n,m,c}(x).
3. Exact 3-term recurrence and z=0 specialization of R_n(z,t).
4. Exact Mobius contraction identities.
5. Exact Sturm unit-circle root verification for diagonal L_{n,k}(z) (1<=k<=n<=12) and non-uniform c.
"""
import itertools
import sympy as sp

def cycle_decomposition(perm):
    n = len(perm)
    visited = [False] * n
    cycles = []
    for i in range(n):
        if not visited[i]:
            cyc = []
            cur = i
            while not visited[cur]:
                visited[cur] = True
                cyc.append(cur)
                cur = perm[cur]
            cycles.append(cyc)
    return cycles

def p_direct(n, m, c, x):
    k = m + 1
    poly = sp.Integer(0)
    for perm in itertools.permutations(range(n)):
        cycs = cycle_decomposition(perm)
        if len(cycs) == k:
            prod = sp.Integer(1)
            for cyc in cycs:
                s = sum(c[i] for i in cyc)
                prod *= sum(x**w for w in range(s))
            poly += prod
    return sp.expand(poly)

def P_elem(a, b, r):
    # elementary symmetric polynomial e_r of {a, a+1, ..., b}
    vals = list(range(a, b + 1))
    t = sp.Symbol('t')
    prod = sp.Integer(1)
    for v in vals:
        prod *= (t + v)
    poly = sp.Poly(sp.expand(prod), t)
    deg = len(vals)
    idx = deg - r
    if idx < 0 or idx > deg:
        return sp.Integer(0)
    return poly.nth(idx)

def p_lift(n, m, c, x):
    k = m + 1
    Q = sp.Integer(0)
    for j in range(n + 1):
        coeff = (-1)**j * P_elem(-j + 1, n - 1 - j, n - k)
        ej = sum(sp.prod(x**c[i] for i in comb) for comb in itertools.combinations(range(n), j))
        Q += coeff * ej
    q, rem = sp.div(sp.expand(Q), (1 - x)**k, x)
    assert rem == 0
    return sp.expand(q)

def is_unit_circle_rooted_palindromic(poly_expr, x):
    P = sp.Poly(sp.expand(poly_expr), x)
    d = P.degree()
    coeffs = P.all_coeffs()
    assert coeffs == list(reversed(coeffs)), "Not palindromic!"
    if d == 0:
        return True
    # Reduce factor (x+1) if odd degree
    f = sp.Poly(poly_expr, x)
    if d % 2 == 1:
        f, rem = sp.div(f, sp.Poly(x + 1, x))
        assert rem == 0
        d -= 1
    if d == 0:
        return True
    # Write f(x) = x^(d/2) * g(x + x^-1) via Chebyshev recursion
    m = d // 2
    c = f.all_coeffs()  # c[0]*x^d + ... + c[d]
    v = sp.Symbol('v')
    # T_r(v) = x^r + x^-r: T_0 = 2, T_1 = v, T_{r+1} = v*T_r - T_{r-1}
    T = [sp.Integer(2), v]
    for r in range(2, m + 1):
        T.append(sp.expand(v * T[-1] - T[-2]))
    g = sp.Integer(c[m])
    for r in range(1, m + 1):
        g += c[m - r] * T[r]
    g = sp.expand(g)
    # Count real roots in [-2, 2] with multiplicity using square-free decomposition
    sqf_const, sqf_list = sp.sqf_list(g, v)
    total_roots_in_interval = 0
    for fac, mult in sqf_list:
        pfac = sp.Poly(fac, v)
        cnt = pfac.count_roots(-2, 2)
        total_roots_in_interval += cnt * mult
    return total_roots_in_interval == m

def main():
    x, z, t = sp.symbols('x z t')
    # 1 & 2: Direct vs lift & palindromicity
    test_cases = [
        (3, 0, (1, 1, 1)), (3, 1, (1, 1, 1)), (3, 2, (1, 1, 1)),
        (3, 0, (1, 2, 3)), (3, 1, (1, 2, 3)), (3, 1, (2, 2, 5)),
        (4, 0, (1, 2, 1, 3)), (4, 1, (1, 2, 1, 3)), (4, 2, (1, 2, 1, 3)),
        (4, 1, (2, 3, 4, 5)), (5, 2, (1, 1, 2, 2, 3)),
    ]
    for n, m, c in test_cases:
        pd = p_direct(n, m, c, x)
        pl = p_lift(n, m, c, x)
        assert sp.expand(pd - pl) == 0, f"Mismatch on {(n,m,c)}"
        d = sum(c) - (m + 1)
        assert sp.Poly(pd, x).degree() == d
        assert sp.expand(pd - x**d * pd.subs(x, 1/x)) == 0
    print(f"CHECK 1-2 PASS: Direct combinatorial == Theorem 3.11 lift & palindromic on {len(test_cases)} cases.")

    # 3: R_n(z,t) recurrence & z=0
    R = {1: sp.Integer(1), 2: (1 + z) + t * (1 - z)}
    for n in range(3, 13):
        R[n] = sp.expand(((1 + z) + t * (1 - z) / (n - 1)) * R[n - 1] - z * R[n - 2])
    # Compare with Q_n(z,t) = sum_j C(n,j) (-t)_j (t)_{n-j} z^j
    for n in range(1, 13):
        Qn = sp.Integer(0)
        for j in range(n + 1):
            term = sp.binomial(n, j) * sp.rf(-t, j) * sp.rf(t, n - j) * z**j
            Qn += term
        expected_Rn = sp.simplify(Qn / (sp.factorial(n - 1) * t * (1 - z)))
        assert sp.simplify(R[n] - expected_Rn) == 0, f"R_{n} mismatch"
        z0_expected = sp.prod(1 + t / j for j in range(1, n))
        assert sp.simplify(R[n].subs(z, 0) - z0_expected) == 0
    print("CHECK 3 PASS: R_n(z,t) 3-term recurrence and z=0 specialization verified identically for n=1..12.")

    # 4: Mobius contraction identities
    for n in range(2, 8):
        wn = sp.together(R[n] / R[n - 1])
        qn = sp.together((wn - 1) / (wn - z))
        if n == 2:
            assert sp.simplify(1 / (1 - qn) - (1 / (1 - z) + t)) == 0
        else:
            wn_prev = sp.together(R[n - 1] / R[n - 2])
            qn_prev = sp.together((wn_prev - 1) / (wn_prev - z))
            assert sp.simplify((1 - z * qn_prev) - wn_prev * (1 - z) / (wn_prev - z)) == 0
            assert sp.simplify(1 / (1 - qn) - (1 / (1 - z * qn_prev) + t / (n - 1))) == 0
    print("CHECK 4 PASS: Exact Mobius contraction identities verified for n=2..7.")

    # 5: Exact Sturm unit-circle check on all L_{n,k}(z) for 1<=k<=n<=12
    diag_cnt = 0
    for n in range(1, 13):
        poly_t = sp.Poly(sp.expand(R[n] * sp.factorial(n - 1)), t)
        for k in range(1, n + 1):
            num = poly_t.nth(k - 1)
            Lnk, rem = sp.div(sp.expand(num), (1 - z)**(k - 1), z)
            assert rem == 0
            assert is_unit_circle_rooted_palindromic(Lnk, z), f"Failed L_{n},{k}"
            diag_cnt += 1
    nonunif_cases = [
        (3, 0, (1, 2, 3)), (3, 1, (2, 5, 7)), (3, 2, (3, 4, 6)),
        (4, 0, (1, 2, 3, 4)), (4, 1, (1, 3, 5, 2)), (4, 2, (2, 2, 3, 5)),
        (5, 1, (1, 2, 1, 3, 2)), (5, 2, (2, 1, 3, 2, 4)), (6, 2, (1, 1, 2, 2, 3, 1)),
    ]
    for n, m, c in nonunif_cases:
        pl = p_lift(n, m, c, x)
        assert is_unit_circle_rooted_palindromic(pl, x), f"Failed {(n,m,c)}"
    print(f"CHECK 5 PASS: Exact Sturm unit-circle check passed on all {diag_cnt} diagonal L_{{n,k}} (n<=12) and {len(nonunif_cases)} non-uniform cases.")
    print("OVERALL BT-01: PASS")

if __name__ == "__main__":
    main()
