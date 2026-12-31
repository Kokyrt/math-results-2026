#!/usr/bin/env python3
"""Independent verification for PB-07: Algebraic disproof of GuessPolC([[0,1],[c,1]],N,x,2) for all c != 1, 2."""
import sympy as sp

c, x1, x2 = sp.symbols("c x1 x2")
# Generalized Cassini polynomial P_c(x1, x2) = (x1^2 + c*x1*x2 - x2^2)^2 - 1
P = sp.expand((x1**2 + c * x1 * x2 - x2**2)**2 - 1)

# Verify symbolic shift invariance: if x3 = c*x2 + x1, then x2^2 + c*x2*x3 - x3^2 == -(x1^2 + c*x1*x2 - x2^2)
x3 = c * x2 + x1
Q1 = x1**2 + c * x1 * x2 - x2**2
Q2 = x2**2 + c * x2 * x3 - x3**2
assert sp.simplify(Q1 + Q2) == 0, "Sign-alternating Cassini invariant failed!"

# Verify numerically for c = 1..15 and n = 0..40
for cv in range(1, 16):
    a = [0, 1]
    for _ in range(40):
        a.append(cv * a[-1] + a[-2])
    for n in range(40):
        val = (a[n]**2 + cv * a[n] * a[n + 1] - a[n + 1]**2)
        assert val == (-1) ** (n + 1)
        assert val**2 - 1 == 0

# Explicit counterexample c = 3
P3 = sp.expand(P.subs(c, 3))
assert P3 == x1**4 + 6*x1**3*x2 + 7*x1**2*x2**2 - 6*x1*x2**3 + x2**4 - 1
print("PASS PB-07: Symbolic Cassini invariant Q1 + Q2 = 0, degree-4 vanishing polynomial for all c, and explicit c=3 counterexample verified.")
