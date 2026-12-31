#!/usr/bin/env python3
"""Independent verification for PB-04: 3-Player ZLs([m1,m2,m3], s) via PIE + Canonical Bitmask DP."""
from fractions import Fraction
from itertools import combinations, product
import math

def brute_c_r(m1, m2, m3):
    """Brute-force count of compatible subsets S of [m1]x[m2]x[m3] by cardinality r.
    Compatible iff no two triples agree in two coordinates."""
    cells = list(product(range(m1), range(m2), range(m3)))
    counts = {}
    def compatible(S):
        for i in range(len(S)):
            for j in range(i + 1, len(S)):
                same = sum(S[i][t] == S[j][t] for t in range(3))
                if same >= 2:
                    return False
        return True
    for r in range(len(cells) + 1):
        c = 0
        for S in combinations(cells, r):
            if compatible(S):
                c += 1
        if c > 0:
            counts[r] = c
    return counts

def dp_p_rk(m2, m3):
    """Compute p_{r,k}(m2, m3) = # of sets of k nonempty pairwise-disjoint non-empty matchings
    (subsets of [m2]x[m3] with no shared row/col) whose total size is r.
    Then c_r(m1, m2, m3) = sum_k p_{r,k}(m2, m3) * (m1)_k."""
    # Generate all nonempty matchings in K_{m2, m3} represented as bitmask of m2*m3 cells
    # Actually each slice a in [m1] is a matching in K_{m2, m3}!
    # And two distinct slices a != a' cannot share any cell (b, c)!
    # So we partition a subset of [m2]x[m3] into k unordered nonempty matchings!
    all_cells = [(b, c) for b in range(m2) for c in range(m3)]
    cell_idx = {cell: idx for idx, cell in enumerate(all_cells)}
    matchings = []
    def gen_match(b, used_c, mask, sz):
        if b == m2:
            if sz > 0:
                matchings.append((mask, sz))
            return
        gen_match(b + 1, used_c, mask, sz)
        for c in range(m3):
            if not (used_c & (1 << c)):
                gen_match(b + 1, used_c | (1 << c), mask | (1 << cell_idx[(b, c)]), sz + 1)
    gen_match(0, 0, 0, 0)
    # Group matchings by their lowest set bit to enforce canonical unordered partition!
    by_lsb = {}
    for mask, sz in matchings:
        lsb = (mask & -mask).bit_length() - 1
        by_lsb.setdefault(lsb, []).append((mask, sz))

    # DP over (used_mask, k) -> count; r = popcount(used_mask)
    # To avoid overcounting unordered sets of matchings, enforce strictly increasing lsb!
    dp = {(0, 0): 1}
    total_bits = m2 * m3
    for bit in range(total_bits):
        if bit not in by_lsb:
            continue
        ndp = dict(dp)
        for (used, k), cnt in dp.items():
            if used & (1 << bit):
                continue
            for m_mask, _ in by_lsb[bit]:
                if (used & m_mask) == 0:
                    key = (used | m_mask, k + 1)
                    ndp[key] = ndp.get(key, 0) + cnt
        dp = ndp

    p_rk = {}
    for (used, k), cnt in dp.items():
        r = used.bit_count()
        p_rk[(r, k)] = p_rk.get((r, k), 0) + cnt
    return p_rk

def c_r_from_p(p_rk, m1):
    res = {}
    for (r, k), cnt in p_rk.items():
        if k <= m1:
            res[r] = res.get(r, 0) + cnt * math.perm(m1, k)
    return res

def ZLs_3(m1, m2, m3, s, p_rk=None):
    if p_rk is None:
        p_rk = dp_p_rk(m2, m3)
    cr = c_r_from_p(p_rk, m1)
    N = m1 * m2 * m3
    total = Fraction(0)
    for r, c in cr.items():
        if r >= s:
            term = Fraction(math.comb(r, s) * c, N ** r)
            total += term if (r - s) % 2 == 0 else -term
    return total

# 1. Verify DP == brute force for [2,2,2] and [3,2,2]
p22 = dp_p_rk(2, 2)
assert c_r_from_p(p22, 2) == brute_c_r(2, 2, 2)
assert c_r_from_p(p22, 3) == brute_c_r(3, 2, 2)

# 2. Verify probability distribution sums to 1 for [2,2,2], [3,3,3], [4,4,3]
p33 = dp_p_rk(3, 3)
c333 = c_r_from_p(p33, 3)
assert c333[9] == 12, f"Expected c_9(3,3,3)=12, got {c333.get(9)}"
assert sum(ZLs_3(3, 3, 3, s, p33) for s in range(10)) == 1

p43 = dp_p_rk(4, 3)
c443 = c_r_from_p(p43, 4)
assert c443[12] == 576, f"Expected c_12(4,4,3)=576, got {c443.get(12)}"
assert sum(ZLs_3(4, 4, 3, s, p43) for s in range(13)) == 1

# 3. Verify exact closed form for [m, 2, 2]
for m in range(1, 10):
    cr = c_r_from_p(p22, m)
    assert cr[0] == 1
    assert cr[1] == 4 * m
    assert cr[2] == 2 * m + 6 * m * (m - 1)
    assert cr.get(3, 0) == 4 * m * (m - 1) + 4 * m * (m - 1) * (m - 2)
    assert cr.get(4, 0) == m * (m - 1) + 2 * m * (m - 1) * (m - 2) + m * (m - 1) * (m - 2) * (m - 3)

# 4. Verify m1 -> infinity limit = Bin(m2*m3, 1/(m2*m3)) for (m2, m3) = (2, 2)
for s in range(5):
    z_big = float(ZLs_3(5000, 2, 2, s, p22))
    bin_lim = math.comb(4, s) * (0.25 ** s) * (0.75 ** (4 - s))
    assert abs(z_big - bin_lim) < 1e-3

print("PASS PB-04: 3-player ZLs bitmask DP, brute-force equivalence, c_9(3,3,3)=12, c_12(4,4,3)=576, [m,2,2] closed form, and Binomial limit verified.")
