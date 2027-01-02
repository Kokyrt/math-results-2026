#!/usr/bin/env python3
"""
Independent exact full-enumeration verifier for Covering Arrays CA(N; t, k, v).
Supports arbitrary (t, k, v) with fast bitset-DFS acceleration for binary (v = 2)
and general exact tuple enumeration for v >= 2.

Usage:
    python3 ca_verify.py <array_file> <t> <v>
"""

import itertools
import sys
import time


def load_array(path):
    rows = []
    with open(path, "r", encoding="utf-8") as f:
        for line_no, raw in enumerate(f, 1):
            s = raw.strip()
            if not s:
                continue
            vals = [int(tok) for tok in s.split()]
            if rows and len(vals) != len(rows[0]):
                raise ValueError(f"Line {line_no}: ragged row length {len(vals)} != {len(rows[0])}")
            rows.append(vals)
    if not rows:
        raise ValueError("Empty array file")
    return rows


def verify_binary_bitset(rows, t):
    """Exact full-enumeration verification for v=2 using Python big-int bitsets."""
    n = len(rows)
    k = len(rows[0])
    full_mask = (1 << n) - 1
    col_bits = [0] * k
    for r, row in enumerate(rows):
        bit = 1 << r
        for c, val in enumerate(row):
            if val not in (0, 1):
                raise ValueError(f"Invalid binary symbol {val} at row {r}, col {c}")
            if val == 1:
                col_bits[c] |= bit
    col_inv = [full_mask ^ b for b in col_bits]

    # Recursive DFS over column subsets of size t:
    # At each column c, split every active partition block into (block & col_bits[c]) and (block & col_inv[c]).
    # If any branch becomes 0, an uncovered t-tuple is immediately found.
    missing = 0
    checked_tuples = 0

    def dfs(start, depth, masks):
        nonlocal missing, checked_tuples
        if depth == t:
            checked_tuples += 1
            return
        need = t - depth
        limit = k - need + 1
        for c in range(start, limit):
            cb = col_bits[c]
            ci = col_inv[c]
            next_masks = []
            ok = True
            for m in masks:
                m0 = m & ci
                if m0 == 0:
                    missing += 1
                    ok = False
                    break
                m1 = m & cb
                if m1 == 0:
                    missing += 1
                    ok = False
                    break
                next_masks.append(m0)
                next_masks.append(m1)
            if ok:
                dfs(c + 1, depth + 1, next_masks)
            else:
                # Still count failure and stop early if requested; here report exact first failure
                return

    dfs(0, 0, [full_mask])
    return missing == 0, checked_tuples, missing


def verify_general(rows, t, v):
    """Exact full-enumeration verification for general v >= 2."""
    n = len(rows)
    k = len(rows[0])
    for r, row in enumerate(rows):
        for c, val in enumerate(row):
            if not (0 <= val < v):
                raise ValueError(f"Invalid symbol {val} (expected 0..{v-1}) at row {r}, col {c}")
    target = v ** t
    cols = [[rows[r][c] for r in range(n)] for c in range(k)]
    checked = 0
    for comb in itertools.combinations(range(k), t):
        seen = set(zip(*(cols[c] for c in comb)))
        checked += 1
        if len(seen) < target:
            return False, checked, target - len(seen)
    return True, checked, 0


def main():
    if len(sys.argv) != 4:
        print("Usage: python3 ca_verify.py <array_file> <t> <v>", file=sys.stderr)
        sys.exit(2)
    path = sys.argv[1]
    t = int(sys.argv[2])
    v = int(sys.argv[3])
    t0 = time.time()
    rows = load_array(path)
    n = len(rows)
    k = len(rows[0])
    if v == 2:
        ok, checked, missing = verify_binary_bitset(rows, t)
    else:
        ok, checked, missing = verify_general(rows, t, v)
    dt = time.time() - t0
    if ok:
        print(f"PASS: CA({n}; {t}, {k}, {v}) verified ({checked} column tuples, {dt:.2f}s)")
        sys.exit(0)
    else:
        print(f"FAIL: CA({n}; {t}, {k}, {v}) has uncovered tuples (missing>={missing}, {dt:.2f}s)")
        sys.exit(1)


if __name__ == "__main__":
    main()
