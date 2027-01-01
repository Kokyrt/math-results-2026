#!/usr/bin/env python3
"""Standalone verifier for : CA(86; 2, 22, 7)."""
import base64, gzip, hashlib, sys

EXPECTED_N = 86
EXPECTED_K = 22
EXPECTED_V = 7
EXPECTED_SHA256 = "ddb1c9541d3f7319070561688525282f700680a679b0819fe0260fcb349353af"
PAYLOAD_GZ_B64 = "H4sIAAAAAAACA31X27HrMAj8pwqXgCSg/9KuBMvKSe6c8YzjyBLPZcH6zGc9kfeZd3/Gvo+95vuajz62/83H5Kyv/X/slbNL93V2Wa7o3uP7fs5Osf0vUoql/KPB8kzgZL3fMmXlu6Nt5a+mlpnyjuTA79YuZZunVStlBKyyfLLUclZNZmrV9OLsHbBjwqaJk/tZLC3Tl/4B/RPeltxtl6zUdKyIP63YuqV0eu72fAqs9FNdW4eUZRVTTRmaMUkLU4KlF3tVFB4EdAZiNnI144onk/Gh92r315NX3mWkNoeekqyUrC/JSxz7Vka5sFM5HMDQStn7vQysWUY1c5nvZq4seHr2nJgZYq9EjxE9RvTsU1LRrvsCfkpmQPdoZEpHbDJikxGb16/jhwSQMJCTsqYqoHJS1p+68JQfjGh8PXeER+KskBHMU1XNTInrIj3xUP4GsavErgFvUdUn9TYQma4xQ/aM2dP0zVHDgTxH1yKqciJGSxSZRR6/GMLIENsL6XOFoEJwEMH2QvCSiZgGaq2QNPOMw14vOVmbxkuhc7FOKnfnlIkBS86sGbM2mbWMkijqMsAQZUPHqq3PGOXeimrL7BOLFk3wzgDr2J+sk/mQ8r5zo4hRs15xEfAqvUe5c734sXem51KIqjVHLSqsatau3Qv4ncDBAi5/bbbEg6dGIyKNiDQiMjMgi/l2ZiGYY8f+xLsUxt7WGq2dtDbrV4obCoOTcppNjGwSydVgbfL0IE8ru0VGVroHTuJc2QkXO6EjDgZOb/QqPbtn8o0o0Knwq1DbHW4yg4cng8zgZFUjqy6y6ulZ/vQVjz+//7q3bFnSvUoRSaXt7IE4Z2LIgpHVjazuiB/4Su6EoKxkZyUPVrImVzu4u9H79r3RO9FjFdH/reL1quKV3FcYceDhE+2TaD/1Vr1hfnT6yU4fr04/xMH1mCeAjt9Ov5/kdjxDBqp3jRejgEll8HmQVYOseqNweB0YQvwn9rd3Su+2JxLUt1gxA9NSZ6FOHt+M0QnYuv7TZz33Ks52ZzF2lvdcoGlvSVpgjKrvtvJ2Y0vua46Z7BiDHeNVbRsPDuwZ60MxS353LQVH9VTq7O2OXA/0sJ0n6S482Ivt1ScG2cRyhuFch7eDUpVSM+YSwEewvxotXbe/5t6eqoNT9bsLTHaBQB3Hz5TxPc9F2lsS7INNjGwSrJSaUwfe/D0ROOT26vcE45xgsnqlo+1kkjcqF1F5+max9oKM7+nTOX1q2vvr+Z2mLxcaYjYgpavIWUWTVRTgh0b/9wTud345e6S/cAa/cAa/cAa/cCpvjYZFNCyiYRENNUctdNgbL6X/i1Wc+ZMA5wSn6vcErJyAHTZMzKp/TdbVA5ydob/2Jr/2OFMfeeLk8suAzg5nFzno3cYvpu5rSs6e0BhZx/frpnlxYa5xsA6mT/kHKrqKj8gOAAA="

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
