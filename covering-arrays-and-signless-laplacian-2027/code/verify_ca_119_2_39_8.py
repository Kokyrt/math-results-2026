#!/usr/bin/env python3
"""Standalone verifier for : CA(119; 2, 39, 8)."""
import base64, gzip, hashlib, sys

EXPECTED_N = 119
EXPECTED_K = 39
EXPECTED_V = 8
EXPECTED_SHA256 = "bf4616df2e29024f5aaa70957a132b1e3322674a07672e8ee6cdafba2c622d8b"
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
