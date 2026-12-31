#!/usr/bin/env python3
"""Standalone verification of W19-09: OEIS A298788 (bey net, trivalent node)."""
from collections import deque
import sympy as sp

def sigrist_neighbors(x, y):
    xm, ym = x % 4, y % 6
    if ym == 0: return [(x-1,y),(x+1,y),(x,y-1)] + ([(x,y+2)] if xm in (0,2) else [])
    if ym == 2: return [(x-1,y),(x+1,y),(x,y+1)] + ([(x,y-2)] if xm in (0,2) else [])
    if ym == 3: return [(x-1,y),(x+1,y),(x,y-1)] + ([(x,y+2)] if xm in (1,3) else [])
    if ym == 5: return [(x-1,y),(x+1,y),(x,y+1)] + ([(x,y-2)] if xm in (1,3) else [])
    raise ValueError(y)

def r_to_y(r):
    q, rem = divmod(r, 4)
    return 6 * q + [0, 2, 3, 5][rem]

def bey_neighbors(dx, r):
    x = 1 + dx
    res = [(dx-1, r), (dx+1, r)]
    rm = r % 4
    if rm == 0: res.append((dx, r-1)); (res.append((dx, r+1)) if x % 2 == 0 else None)
    elif rm == 1: res.append((dx, r+1)); (res.append((dx, r-1)) if x % 2 == 0 else None)
    elif rm == 2: res.append((dx, r-1)); (res.append((dx, r+1)) if x % 2 == 1 else None)
    else: res.append((dx, r+1)); (res.append((dx, r-1)) if x % 2 == 1 else None)
    return res

def D_formula(dx, r):
    adx = abs(dx)
    if r == 0: return adx
    if r > 0:
        k = (r + 1) // 2
        if adx >= k: return r + adx
        base = 3*k - 1 if r % 2 == 1 else 3*k
        return base + (1 if (dx - k) % 2 != 0 else 0)
    if r in (-1, -2): return abs(r) + adx
    return 3 + D_formula(dx, -3 - r)

for r in range(-8, 9):
    for dx in range(-8, 9):
        assert set(sigrist_neighbors(1 + dx, r_to_y(r))) == {(1 + ndx, r_to_y(nr)) for ndx, nr in bey_neighbors(dx, r)}

N = 45
dist = {(0, 0): 0}; q = deque([(0, 0)])
while q:
    u = q.popleft(); d = dist[u]
    assert d == D_formula(*u)
    if d == N: continue
    for v in bey_neighbors(*u):
        if v not in dist:
            dist[v] = d + 1; q.append(v)

counts = [sum(1 for d in dist.values() if d == n) for n in range(N + 1)]
for n in range(7, N + 1):
    assert counts[n] == 2*counts[n-3] - counts[n-6]

xs = sp.Symbol('x')
gf = (1 + xs)**2 * (1 + xs + 4*xs**2 + xs**3 + xs**4) / ((1 - xs)**2 * (1 + xs + xs**2)**2)
ser = sp.Poly(sp.series(gf, xs, 0, N + 1).removeO(), xs)
assert [int(ser.nth(n)) for n in range(N + 1)] == counts
print(f"W19-09 OEIS A298788: PASS (Isomorphism + BFS n<={N} [{len(dist)} vertices] + exact GF & recurrence verified)")
