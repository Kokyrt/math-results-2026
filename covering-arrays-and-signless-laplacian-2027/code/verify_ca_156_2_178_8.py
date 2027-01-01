#!/usr/bin/env python3
"""Standalone verifier for : CA(156; 2, 178, 8)."""
import base64, gzip, hashlib, sys

EXPECTED_N = 156
EXPECTED_K = 178
EXPECTED_V = 8
EXPECTED_SHA256 = "71a0521820e92858ab5edc7f80d94db63414f6ed97fe30359f264c5bc333e9e2"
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
