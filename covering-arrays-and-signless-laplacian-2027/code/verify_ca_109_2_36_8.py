#!/usr/bin/env python3
"""Standalone verifier for : CA(109; 2, 36, 8)."""
import base64, gzip, hashlib, sys

EXPECTED_N = 109
EXPECTED_K = 36
EXPECTED_V = 8
EXPECTED_SHA256 = "fd00b6e9ebe175982cd89a2f1eb38b85a48e37db14eaa6afa0b3680f02b8cb8c"
PAYLOAD_GZ_B64 = "H4sIAAAAAAACA6VZWZKsMAz79yn6CJD1/jd7xLJZNNWoul5N0ZAV4liK7Gmf+pmf7fhtx+/0az2vp3Y89U/5jM9+/Pbjd/i1ntfTams+brPNR04v1+NveI81bvXu/rzquo8q3nfz99YY428yrudxPC+/FysZ1n3MdT1L3We4X+VPzXb0m1Z8xvXGNfd653rXmm/ZqP8pc/81V3P74GvHaR3csx4r6Y+24VbZoo/PZ9XnG5+8F2+d5121N/++ctinfbqXdr+Otfp1tPml2vHbbA9vaOFFXK6+P81tXsIq9/L0PS023DbL54pf1VfcvcfulkXNjBr0HtG7+bcdb7b00/Tb9NP02/TzFn6ffp5+P7Bmu/wJ/pX+lv6X/pj+mf6a/gtPGbb5jMW/tnj7fq6ru73mua7q86Nfjptu/Wo8juflcTxvh+UMCLmuZ6m6Ze5Xo5odu2s9LNrCclwuYfkaFuby5l84bYc/uq9Nt2Px3Z2+h+28Z33W5bjdEbL854nHC3+MR5S5fwXWDIzTgqHKec/6PVjp3lbcLqgHgrttXuvf5vfd69t5V+14Knbvs7kV26Ovasdvt8Rt4jhxnThX7fD3Zj1Ogy1OCS7PQFMJFHIZqCmWuE6cJ+6TBxLXifPEffLA8LVXY3wz/hnfjH/UVWN8M/4Z34z/HX5pLU6OxGQN5N2xnuuebrl28h7Gua8a45Jxy7hk3Ob5pfCs+CDn+YbjLH/jgSxjbdUYv4xvxj/zAzigm8Kz4gO0bjYcNzXO6Xnes373b2zuGdXfjXvWgzF3Y55gHmGeYB4Bp1e7n93VLTsfZ7hud/Tbr/jm9hl4n1FTokeywR4zqPY9dILSAUpHAJ9Ltygd8K4jhlu7GutY1rmsgxvpZDBrN6VHlZ71rzn2i3mAeYJ5hHkGZ/7yn3deULySeN9ixXtYhsszLDHCYlyGpy49r/u9vQfc30zxguKVHR5qWq+/6/2wkSleULwSJ7VxHMBxwt844BknwIbdfo0DuB3aq9uv+Ob2ONPsmz7I8jd9MM/T2rWvaT2h9Ijvof3lgSdPMI8wz+CEX+eXioff42lEzOv8eo+HVTyNGHaY0v0qboAnLP3zjH85Gub4mePr5A2lA5SOwLp3S8QCYdOfMw7Nuua2Q33W5TicbNN0/PAefyDSq1bDq7Y4vVp444xTisvcHzu4GfME8wjzBPNID95oJ29M4obkjS34od76JJ+MsMi0X+MJbs845cL/OO0Ldu/nPr21g4t3+3b+Z/mbfshyqCBTeFZ8EBrIOO7guITjFo5rgllN5R1U3iJ0mqm8g8pbtMhLqLyDyltsYHrTvPDOK1ee7T1foPINsR/GPMA8wTzCPIPczm4XboHjbzjPMvcP5Jrqp94zYp5f8wfcnjhVeUadp6wPvVFD6SU/XTHJ815v7S2Yb7j++S3vyO1Qws2UnlB6BFqvm8Kz4gPwRjEVP6j4A/1W/uc9f6HyH6GCTOUvVP6j40w0lb9Q+Y8JjJnKv6v8ffLGt7giy9/jisuC0/nnnRcUryADUUzrgHcdAebfLBnkHjukWkm/Tja7xyBXvWcrTfVT72mhN1QcouKY5I3f8xmDYhW3mv2qL7i9Rn5D6QmlRxBfIH5/y1eqfCc4Dvn5+/7w/vH+8P7N2C+Vb1L5qg5fNYUfhb84MUzpdaX3ocNX3PSef1f5e/jhZiqfovIx4DGcO0qvv+l9nCDQvW/7qvziwvu1vxlNXHapMbKE3p6nXcbpA/P8P+P//J8IHDf/Oy7AHjT7B2sNyUCoHgAA"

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
