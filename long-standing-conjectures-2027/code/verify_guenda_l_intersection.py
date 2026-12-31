#!/usr/bin/env python3
"""Independent verification for W18-04: Disproof of Guenda-Gulliver-Jitman-Thipworawimon (2018/2019) Conj 2.1 & Prop 3.8."""
import itertools

def wt(v):
    return sum(1 for x in v if x != 0)

def exhaustively_check_fq(q, m):
    """Exhaustively check that NO [n, m, q^(m-1)]_q code contains a weight-n codeword (for small q, m)."""
    n = (q**m - 1) // (q - 1)
    d2 = q**(m - 1)
    # By monomial equivalence, any weight-n codeword can be rescaled to (1, 1, ..., 1).
    # For m = 2: any 2-dim code containing (1,...,1) has a basis {(1,...,1), b} with b in F_q^n.
    assert m == 2
    one = (1,) * n
    found_valid = False
    for b in itertools.product(range(q), repeat=n):
        # Skip scalar multiples of one
        if len(set(b)) == 1:
            continue
        # Generate all nonzero codewords a*one + c*b (a, c in F_q)
        min_w = n + 1
        for a in range(q):
            for c in range(q):
                if a == 0 and c == 0:
                    continue
                cw = tuple((a * one[i] + c * b[i]) % q for i in range(n))
                w = wt(cw)
                if w < min_w:
                    min_w = w
        if min_w >= d2:
            found_valid = True
            break
    assert not found_valid, f"Unexpected valid code for q={q}, m={m}"
    print(f"Exhaustive check F_{q}^{n} ([{n},1,{n}]_{q}, [{n},2,{d2}]_{q}, ell=1): 0 solutions (CONFIRMED IMPOSSIBLE).")

def main():
    # Exhaustively verify smallest binary (q=2, n=3) and non-binary MDS (q=3, n=4; q=5, n=6) cases
    exhaustively_check_fq(2, 2)  # [3,1,3]_2 and [3,2,2]_2
    exhaustively_check_fq(3, 2)  # [4,1,4]_3 and [4,2,3]_3 (MDS counterexample to Conj 2.1 & Prop 3.8!)
    exhaustively_check_fq(5, 2)  # [6,1,6]_5 and [6,2,5]_5 (MDS counterexample!)

    # Symbolic verification of the double-counting proof for all q >= 2, m >= 2:
    import sympy as sp
    q, m = sp.symbols('q m', integer=True, positive=True)
    n = (q**m - 1) / (q - 1)
    total_wt = sp.simplify(n * (q - 1) * q**(m - 1))
    num_nonzero = q**m - 1
    avg_wt = sp.simplify(total_wt / num_nonzero)
    assert sp.simplify(avg_wt - q**(m - 1)) == 0
    diff = sp.simplify(n - q**(m - 1))
    assert sp.simplify(diff - (q**(m - 1) - 1) / (q - 1)) == 0
    print("Symbolic double counting: avg_wt =", avg_wt, ", n - q^(m-1) =", diff, ">= 1 for q>=2, m>=2.")
    print("W18-04 PASS: Conjecture 2.1 & Proposition 3.8 completely disproved.")

if __name__ == "__main__":
    main()
