#!/usr/bin/env python3
"""Standalone verifier for : CA(125; 2, 158, 7)."""
import base64, gzip, hashlib, sys

EXPECTED_N = 125
EXPECTED_K = 158
EXPECTED_V = 7
EXPECTED_SHA256 = "e5c5c2aee1986e7a77ac6712b1786b776d704aae77e35d429353b12a8b0a0951"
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
