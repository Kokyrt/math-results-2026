#!/usr/bin/env python3
"""Independent exact symbolic verification of counterexamples to Teng Zhang (2014/2018)
Conjecture 4.1 (arXiv:1411.5058v3):
  ||A(BC+CB)D + D(BC+CB)A|| <= (1/64) ||A+B+C+D||^4  for PSD A,B,C,D.
"""
import sympy as sp

def spectral_norm_sym(M):
    # For real symmetric 2x2 matrix M, ||M||_2 = max(|lambda_1|, |lambda_2|)
    eigs = list(M.eigenvals().keys())
    return max(sp.Abs(e) for e in eigs)

def check_case(name, A, B, C, D, strict_pd=False):
    for label, X in [("A", A), ("B", B), ("C", C), ("D", D)]:
        assert X == X.T, f"{label} not symmetric"
        eigs = [sp.N(e, 30) for e in X.eigenvals().keys()]
        min_e = min(eigs)
        if strict_pd:
            assert min_e > 0, f"{name}: {label} not strictly PD (min eig {min_e})"
        else:
            assert min_e >= 0, f"{name}: {label} not PSD (min eig {min_e})"
    S = A + B + C + D
    M = A * (B * C + C * B) * D + D * (B * C + C * B) * A
    assert M == M.T
    lhs = sp.simplify(spectral_norm_sym(M))
    norm_S = sp.simplify(spectral_norm_sym(S))
    rhs = sp.simplify(norm_S**4 / 64)
    ratio = sp.simplify(lhs / rhs)
    assert lhs > rhs, f"{name}: not violated!"
    print(f"[{name}] ||M|| = {lhs}, ||S|| = {norm_S}, RHS = {rhs}, ratio = {ratio} ({float(ratio):.12f}) -> VIOLATED PASS")

def main():
    # Counterexample 1A: Integer PSD (B = C)
    A1 = sp.Matrix([[1, 2], [2, 4]])
    B1 = sp.Matrix([[3, 0], [0, 0]])
    C1 = sp.Matrix([[3, 0], [0, 0]])
    D1 = sp.Matrix([[1, -2], [-2, 4]])
    check_case("1A Integer PSD", A1, B1, C1, D1, strict_pd=False)

    # Counterexample 1B: Strictly PD Integer (B = C)
    A2 = sp.Matrix([[11, 20], [20, 41]])
    B2 = sp.Matrix([[31, 0], [0, 1]])
    C2 = sp.Matrix([[31, 0], [0, 1]])
    D2 = sp.Matrix([[11, -20], [-20, 41]])
    check_case("1B Strictly PD (B=C)", A2, B2, C2, D2, strict_pd=True)

    # Counterexample 1C: Strictly PD Integer (All 4 distinct)
    A3 = sp.Matrix([[11, 20], [20, 41]])
    B3 = sp.Matrix([[31, 1], [1, 1]])
    C3 = sp.Matrix([[31, -1], [-1, 1]])
    D3 = sp.Matrix([[11, -20], [-20, 41]])
    assert len({tuple(X) for X in [A3, B3, C3, D3]}) == 4
    check_case("1C Strictly PD (All 4 Distinct)", A3, B3, C3, D3, strict_pd=True)
    print("OVERALL BT-03: PASS")

if __name__ == "__main__":
    main()
