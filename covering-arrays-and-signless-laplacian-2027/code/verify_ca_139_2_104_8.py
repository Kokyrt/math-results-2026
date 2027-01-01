#!/usr/bin/env python3
"""Standalone verifier for : CA(139; 2, 104, 8)."""
import base64, gzip, hashlib, sys

EXPECTED_N = 139
EXPECTED_K = 104
EXPECTED_V = 8
EXPECTED_SHA256 = "865b257b46cc119dc34d20913d2ff6aa581191e17b486b41b0bf2faa9e25931d"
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
