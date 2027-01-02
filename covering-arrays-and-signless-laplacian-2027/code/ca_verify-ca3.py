#!/usr/bin/env python3
"""
Standalone exhaustive Covering Array verifier (matches ca_verify.c).
Author: K. Itsuwa

Usage:
  python3 ca_verify.py <file1.txt> [file2.txt ...]
  python3 ca_verify.py --dir <directory_of_CA_N_t_k_v_files>

Parses parameters (N, t, k, v) from filename `CA_<N>_<t>_<k>_<v>.txt`,
validates canonical formatting (0-indexed space-separated integers, no header),
and exhaustively verifies that every t-tuple over all C(k, t) column subsets
appears at least once.
"""

import argparse
import hashlib
import itertools
import os
import re
import sys
import time
from typing import List, Tuple

FNAME_RE = re.compile(r"^CA_(\d+)_(\d+)_(\d+)_(\d+)\.txt$")


def verify_array(path: str) -> Tuple[bool, str]:
    fname = os.path.basename(path)
    m = FNAME_RE.match(fname)
    if not m:
        return False, f"Filename does not match CA_N_t_k_v.txt: {fname}"
    N, t, k, v = map(int, m.groups())

    with open(path, "rb") as f:
        raw = f.read()
    sha256 = hashlib.sha256(raw).hexdigest()

    lines = raw.decode("ascii").splitlines()
    if len(lines) != N:
        return False, f"Row count mismatch: expected {N}, got {len(lines)}"

    cols: List[List[int]] = [[] for _ in range(k)]
    for r_idx, line in enumerate(lines):
        tokens = line.strip().split()
        if len(tokens) != k:
            return False, f"Row {r_idx} column count mismatch: expected {k}, got {len(tokens)}"
        for c_idx, tok in enumerate(tokens):
            val = int(tok)
            if val < 0 or val >= v:
                return False, f"Out-of-range symbol {val} at ({r_idx}, {c_idx}) for v={v}"
            cols[c_idx].append(val)

    t0 = time.time()
    target_tuples = v ** t
    total_sets = 0

    if t == 2:
        for i in range(k):
            ci = cols[i]
            for j in range(i + 1, k):
                cj = cols[j]
                total_sets += 1
                seen = set()
                for r in range(N):
                    seen.add(ci[r] * v + cj[r])
                if len(seen) < target_tuples:
                    return False, f"Uncovered 2-tuple in columns ({i}, {j}): {len(seen)}/{target_tuples}"
    elif t == 3:
        v2 = v * v
        for i in range(k):
            ci = cols[i]
            for j in range(i + 1, k):
                cj = cols[j]
                ij = [ci[r] * v2 + cj[r] * v for r in range(N)]
                for l in range(j + 1, k):
                    cl = cols[l]
                    total_sets += 1
                    seen = set()
                    for r in range(N):
                        seen.add(ij[r] + cl[r])
                    if len(seen) < target_tuples:
                        return False, f"Uncovered 3-tuple in columns ({i}, {j}, {l}): {len(seen)}/{target_tuples}"
    else:
        for comb in itertools.combinations(range(k), t):
            total_sets += 1
            seen = set()
            for r in range(N):
                code = 0
                for c in comb:
                    code = code * v + cols[c][r]
                seen.add(code)
            if len(seen) < target_tuples:
                return False, f"Uncovered {t}-tuple in columns {comb}: {len(seen)}/{target_tuples}"

    dt = time.time() - t0
    return True, (
        f"VERIFIED CA({N}; {t}, {k}, {v}) | sets={total_sets:,}, tuples/set={target_tuples} "
        f"| {dt:.2f}s | sha256={sha256}"
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Exhaustive Covering Array verifier")
    parser.add_argument("files", nargs="*", help="Covering array files (CA_N_t_k_v.txt)")
    parser.add_argument("--dir", help="Directory containing CA_N_t_k_v.txt files")
    args = parser.parse_args()

    targets: List[str] = list(args.files)
    if args.dir:
        for name in sorted(os.listdir(args.dir)):
            if FNAME_RE.match(name):
                targets.append(os.path.join(args.dir, name))

    if not targets:
        parser.print_help()
        return 1

    all_ok = True
    for path in targets:
        ok, msg = verify_array(path)
        status = "PASS" if ok else "FAIL"
        print(f"[{status}] {os.path.basename(path)}: {msg}")
        if not ok:
            all_ok = False

    print(f"\nSummary: {len(targets)} checked, {'ALL PASSED' if all_ok else 'FAILURES DETECTED'}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
