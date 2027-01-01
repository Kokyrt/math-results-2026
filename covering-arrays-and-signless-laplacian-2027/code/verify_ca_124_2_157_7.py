#!/usr/bin/env python3
"""Standalone verifier for : CA(124; 2, 157, 7)."""
import base64, gzip, hashlib, sys

EXPECTED_N = 124
EXPECTED_K = 157
EXPECTED_V = 7
EXPECTED_SHA256 = "9f5eab826261fa8e386f24a31391b1bb125a8771100a347e2c731527d75f15fd"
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
