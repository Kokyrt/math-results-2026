#!/usr/bin/env python3
"""Standalone verifier for : CA(116; 2, 38, 8)."""
import base64, gzip, hashlib, sys

EXPECTED_N = 116
EXPECTED_K = 38
EXPECTED_V = 8
EXPECTED_SHA256 = "21697be9a9443a71f2182e816276f497970e91500c9056bd818295d0052e7127"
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
