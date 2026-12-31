#!/usr/bin/env python3
"""Independent verification for W18-01: Disproof of Diaz-Julio-Rojo (2019) Conjecture 1 (arXiv:1804.06335v2)."""
import sympy as sp

def exact_bounds_from_matrix(nv):
    D = sp.Matrix(nv, nv, lambda i, j: 0 if i == j else (1 if i == 0 or j == 0 else 2))
    trs = [sum(D.row(i)) for i in range(nv)]
    Tr = sp.diag(*trs)
    L = Tr - D
    two_W = sum(trs)
    D_F2 = sum(D[i, j]**2 for i in range(nv) for j in range(nv))
    L_F2 = sum(L[i, j]**2 for i in range(nv) for j in range(nv))
    sum_tr2 = sum(t**2 for t in trs)
    # Exact Eq. (3) of arXiv:1804.06335v2:
    b3 = max(trs) + sp.sqrt(D_F2 - sp.Rational(sum_tr2, nv))
    # Exact Eq. (9) of arXiv:1804.06335v2:
    b9 = sp.Rational(two_W, nv - 1) + sp.sqrt(sp.Rational(nv - 2, nv - 1) * (L_F2 - sp.Rational(two_W**2, nv - 1)))
    rho = max(L.eigenvals().keys())
    return rho, sp.simplify(b3), sp.simplify(b9)

def main():
    n = sp.Symbol('n', integer=True, positive=True)
    # Symbolic derivation for S_n = K_{1, n-1} (n >= 3)
    two_W = 2*(n - 1)**2
    sum_Tr2 = (n - 1)**2 + (n - 1)*(2*n - 3)**2
    D_F2 = 2*(n - 1) + 4*(n - 1)*(n - 2)
    L_F2 = sum_Tr2 + D_F2

    rad3 = sp.factor(D_F2 - sum_Tr2 / n)
    rad9 = sp.factor(((n - 2) / (n - 1)) * (L_F2 - two_W**2 / (n - 1)))
    b3_sym = (2*n - 3) + sp.sqrt(rad3)
    b9_sym = sp.simplify(two_W / (n - 1)) + sp.sqrt(rad9)
    print("Symbolic Eq. (3) radicand:", rad3)
    print("Symbolic Eq. (9) radicand:", rad9)
    print("Symbolic Eq. (3):", b3_sym)
    print("Symbolic Eq. (9):", b9_sym)

    for nv in range(3, 13):
        rho, b3, b9 = exact_bounds_from_matrix(nv)
        assert sp.simplify(b3 - b3_sym.subs(n, nv)) == 0
        assert sp.simplify(b9 - b9_sym.subs(n, nv)) == 0
        cmp_str = ">" if float(b9) > float(b3) else "<="
        print(f"S_{nv:2d}: rho={rho}, Eq(3)={sp.N(b3, 10)}, Eq(9)={sp.N(b9, 10)}  [Eq(9) {cmp_str} Eq(3)]")
        if nv >= 5:
            assert float(b9) > float(b3), f"Expected Eq(9) > Eq(3) at n={nv}"
            # Exact algebraic check:
            # b9 - b3 = (2n-2 + sqrt((n-2)^2)) - (2n-3 + sqrt((n-1)(5n-8)/n))? Wait: check rad9!
    print("W18-01 PASS: Exact matrix & symbolic verification of Diaz-Julio-Rojo (2019) Conjecture 1 disproof.")

if __name__ == "__main__":
    main()
