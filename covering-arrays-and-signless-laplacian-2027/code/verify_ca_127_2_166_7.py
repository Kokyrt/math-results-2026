#!/usr/bin/env python3
"""Standalone verifier for : CA(127; 2, 166, 7)."""
import base64, gzip, hashlib, sys

EXPECTED_N = 127
EXPECTED_K = 166
EXPECTED_V = 7
EXPECTED_SHA256 = "c72626059309fc3dcbd78dd5713b5f0a2726c3b69c9a12a33db53283d5e6efbf"
PAYLOAD_GZ_B64 = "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"

def main():
    raw = gzip.decompress(base64.b64decode(PAYLOAD_GZ_B64))
    sha = hashlib.sha256(raw).hexdigest()
    assert sha == EXPECTED_SHA256, f"SHA-256 mismatch: {sha} != {EXPECTED_SHA256}"
    lines = [l.strip() for l in raw.decode("ascii").splitlines() if l.strip()]
    assert len(lines) == EXPECTED_N, f"Row count mismatch: {len(lines)} != {EXPECTED_N}"
    rows = [[int(x) for x in l.split()] for l in lines]
    for r_idx, r in enumerate(rows):
        assert len(r) == EXPECTED_K, f"Row {r_idx} length mismatch: {len(r)} != {EXPECTED_K}"
        for val in r:
            assert 0 <= val < EXPECTED_V, f"Out-of-range symbol {val}"
    missing = 0
    for c1 in range(EXPECTED_K):
        for c2 in range(c1 + 1, EXPECTED_K):
            seen = set()
            for r in range(EXPECTED_N):
                seen.add((rows[r][c1], rows[r][c2]))
            if len(seen) < EXPECTED_V * EXPECTED_V:
                missing += EXPECTED_V * EXPECTED_V - len(seen)
    assert missing == 0, f"Verification FAILED: {missing} missing 2-way interactions"
    print(f"PASS : CA({EXPECTED_N}; 2, {EXPECTED_K}, {EXPECTED_V}) | "
          f"pairs={EXPECTED_K*(EXPECTED_K-1)//2} | tuples={EXPECTED_K*(EXPECTED_K-1)//2*EXPECTED_V**2} | "
          f"missing=0 | sha256={sha}")

if __name__ == "__main__":
    main()
