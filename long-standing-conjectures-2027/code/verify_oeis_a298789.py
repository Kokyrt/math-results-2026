#!/usr/bin/env python3
"""Standalone verification of W19-07: OEIS A298789 (bey net, tetravalent node)."""
from collections import deque

def neighbors_sigrist(x, y):
    xm, ym = x % 4, y % 6
    if ym == 0: return [(x-1,y),(x+1,y),(x,y-1)] + ([(x,y+2)] if xm % 2 == 0 else [])
    if ym == 2: return [(x-1,y),(x+1,y),(x,y+1)] + ([(x,y-2)] if xm % 2 == 0 else [])
    if ym == 3: return [(x-1,y),(x+1,y),(x,y-1)] + ([(x,y+2)] if xm % 2 == 1 else [])
    if ym == 5: return [(x-1,y),(x+1,y),(x,y+1)] + ([(x,y-2)] if xm % 2 == 1 else [])
    raise ValueError(y)

def phi(x, y):
    k, s = divmod(y, 6)
    return (x, 4 * k + {0: 0, 2: 1, 3: 2, 5: 3}[s])

def neighbors_col(x, r):
    res = [(x-1, r), (x+1, r)]
    j = r // 2
    if r % 2 == 0:
        res.append((x, r-1))
        if (x - j) % 2 == 0: res.append((x, r+1))
    else:
        res.append((x, r+1))
        if (x - j) % 2 == 0: res.append((x, r-1))
    return res

def L_formula(x, r):
    t = 0 if r == 0 else ((r - 1)//2 if r > 0 else (-r)//2)
    ax = abs(x)
    return abs(r) + (ax if ax >= t else t + ((t - ax) % 2))

def a_closed(n):
    if n == 0: return 1
    k, rem = divmod(n, 3)
    return 10*k if rem == 0 else (11*k + 4 if rem == 1 else 11*k + 7)

for x in range(-10, 11):
    for y in range(-18, 19):
        if y % 6 in (0, 2, 3, 5):
            assert {phi(*v) for v in neighbors_sigrist(x, y)} == set(neighbors_col(*phi(x, y)))

MAX_D = 80
dist = {(0, 0): 0}; q = deque([(0, 0)]); shells = [0]*(MAX_D + 1)
while q:
    u = q.popleft(); d = dist[u]; shells[d] += 1
    assert d == L_formula(*u)
    if d == MAX_D: continue
    for v in neighbors_col(*u):
        if v not in dist:
            dist[v] = d + 1; q.append(v)

assert shells == [a_closed(n) for n in range(MAX_D + 1)]
for n in range(7, MAX_D + 1):
    assert shells[n] == 2*shells[n-3] - shells[n-6]

import sympy as sp
xs = sp.Symbol('x')
gf = (1 + xs)**4 * (1 + xs**2) / ((1 - xs)**2 * (1 + xs + xs**2)**2)
ser = sp.Poly(sp.series(gf, xs, 0, 50).removeO(), xs)
assert [int(ser.nth(n)) for n in range(50)] == shells[:50]
print(f"W19-07 OEIS A298789: PASS (Isomorphism + BFS d<={MAX_D} [{len(dist)} vertices] + exact GF & recurrence verified)")
