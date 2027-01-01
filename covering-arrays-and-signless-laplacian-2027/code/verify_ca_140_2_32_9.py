#!/usr/bin/env python3
"""Standalone verifier for : CA(140; 2, 32, 9)."""
import base64, gzip, hashlib, sys

EXPECTED_N = 140
EXPECTED_K = 32
EXPECTED_V = 9
EXPECTED_SHA256 = "65b57e41ebfce4e0bbf1a31230808de54c249a9931cc758f61cc3628ef8f52d3"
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
