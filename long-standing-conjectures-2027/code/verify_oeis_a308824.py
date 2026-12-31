#!/usr/bin/env python3
"""Standalone verification of W19-10: Proof of Colin Barker (2019) Conjecture for OEIS A308824."""
import sympy as sp

x = sp.Symbol('x')
A_derived = sp.cancel(
    x**5 / ((1-x)*(1-x**2)*(1-x**3)*(1-x**4)*(1-x**5))
    * (1 + x**5/(1-x**5) + x**4/(1-x**4))
)
N_conj = x**5 * (1 + x**3 + x**6)
D_conj = (1-x)**6 * (1+x)**3 * (1+x**2)**2 * (1+x+x**2+x**3+x**4)**2
A_conj = sp.cancel(N_conj / D_conj)
assert sp.simplify(A_derived - A_conj) == 0

rec_rhs = {1:1, 2:1, 3:-1, 4:2, 6:-4, 8:1, 9:-3, 10:4, 11:4, 12:-3, 13:1, 15:-4, 17:2, 18:-1, 19:1, 20:1, 21:-1}
assert sp.expand(D_conj - (1 - sum(c * x**k for k, c in rec_rhs.items()))) == 0

def a_direct(n):
    total = 0
    for l in range(1, n//5 + 1):
        for k in range(l, (n - l)//4 + 1):
            for j in range(k, (n - k - l)//3 + 1):
                for i in range(j, (n - j - k - l)//2 + 1):
                    total += k
    return total

ser = sp.Poly(sp.series(A_conj, x, 0, 61).removeO(), x)
a_gf = [int(ser.nth(n)) for n in range(61)]
a_bf = [a_direct(n) for n in range(61)]
assert a_gf == a_bf
for n in range(21, 61):
    assert a_bf[n] == sum(c * a_bf[n - k] for k, c in rec_rhs.items())

print("W19-10 OEIS A308824: PASS (Algebraic Ferrers-difference GF + order-21 recurrence + brute-force n=0..60 verified)")
