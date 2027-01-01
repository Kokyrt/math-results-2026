#!/usr/bin/env python3
"""Standalone verifier for : CA(151; 2, 85, 9)."""
import base64, gzip, hashlib, sys

EXPECTED_N = 151
EXPECTED_K = 85
EXPECTED_V = 9
EXPECTED_SHA256 = "710835b1a84e11ded9037816cc91ecddbdd4d98f7dc5420b8af60da115d7bffd"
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
