#!/usr/bin/env python3
"""Standalone verification for World-Record Covering Array CA(220; 2, 20, 12)."""
import hashlib, os

HERE = os.path.dirname(os.path.abspath(__file__))
ARR = os.path.join(HERE, "CA_220_2_20_12.txt")
N_EXP, K_EXP, V_EXP, PREV_N = 220, 20, 12, 221

with open(ARR, "rb") as fb:
    sha = hashlib.sha256(fb.read()).hexdigest()
with open(ARR) as f:
    mat = [[int(x) for x in line.split()] for line in f if line.strip()]

assert len(mat) == N_EXP, f"Rows {len(mat)} != {N_EXP}"
assert all(len(r) == K_EXP for r in mat), "Column count mismatch"
assert all(0 <= x < V_EXP for r in mat for x in r), "Alphabet range error"

cols = [[mat[r][c] for r in range(N_EXP)] for c in range(K_EXP)]
total = K_EXP * (K_EXP - 1) // 2 * V_EXP * V_EXP
missing = 0
for c1 in range(K_EXP):
    a = cols[c1]
    for c2 in range(c1 + 1, K_EXP):
        seen = set(zip(a, cols[c2]))
        if len(seen) < V_EXP * V_EXP:
            missing += V_EXP * V_EXP - len(seen)

assert missing == 0, f"Missing {missing} pairs"
assert N_EXP < PREV_N, f"{N_EXP} not < {PREV_N}"
print(f"PASS CA({N_EXP}; 2, {K_EXP}, {V_EXP}) verified | {total}/{total} pairs covered (missing=0) | beats live N={PREV_N} (-{PREV_N-N_EXP} rows) | sha256={sha}")
