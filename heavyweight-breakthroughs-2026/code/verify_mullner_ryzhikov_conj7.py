#!/usr/bin/env python3
"""
Independent Verification for BT-09:
Complete Infinite-Family Disproof of Mullner-Ryzhikov Conjecture 7
and Follow-Up Sum Conjecture (arXiv:1901.07502v1 / LATA 2019).

Counterexample base word w_40 of length 40:
  w1 = 0000000000
  w2 = 1110101111
  w3 = 0010001100
  w4 = 1111111110
Satisfies |p1 p1'| = 18 < 20 = n/2, |p2 p2'| = 18 < 20 = n/2,
and |p1 p1'| + |p2 p2'| = 36 < 40 = n.
Uniform k-blowup W_k = phi_k(w_40) of length 40k satisfies
|p1 p1'| = |p2 p2'| = 18k = (9/20)n and sum = 36k = (9/10)n for ALL k >= 1.
"""

def lcs_len_and_witness(a, b):
    n, m = len(a), len(b)
    dp = [[0] * (m + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        ai = a[i - 1]
        row = dp[i]
        prev = dp[i - 1]
        for j in range(1, m + 1):
            if ai == b[j - 1]:
                row[j] = prev[j - 1] + 1
            else:
                v1, v2 = prev[j], row[j - 1]
                row[j] = v1 if v1 >= v2 else v2
    # Reconstruct one optimal witness
    i, j = n, m
    w = []
    while i > 0 and j > 0:
        if a[i - 1] == b[j - 1]:
            w.append(a[i - 1])
            i -= 1
            j -= 1
        elif dp[i - 1][j] >= dp[i][j - 1]:
            i -= 1
        else:
            j -= 1
    w.reverse()
    return dp[n][m], "".join(w)

def is_subseq(sub, s):
    it = iter(s)
    return all(ch in it for ch in sub)

def blowup(s, k):
    return "".join(ch * k for ch in s)

def main():
    w1 = "0000000000"
    w2 = "1110101111"
    w3 = "0010001100"
    w4 = "1111111110"
    assert len(w1) == len(w2) == len(w3) == len(w4) == 10
    w40 = w1 + w2 + w3 + w4
    assert len(w40) == 40

    # Cut 1: p1 in w1 w2, p1' = p1^R in w3 w4  <=> p1 is common subseq of w1 w2 and (w3 w4)^R
    l1, p1 = lcs_len_and_witness(w1 + w2, (w3 + w4)[::-1])
    # Cut 2: p2 in w2 w3, p2' = p2^R in w4 w1  <=> p2 is common subseq of w2 w3 and (w4 w1)^R
    l2, p2 = lcs_len_and_witness(w2 + w3, (w4 + w1)[::-1])

    assert l1 == 9 and l2 == 9, f"Unexpected LCS: l1={l1}, l2={l2}"
    assert is_subseq(p1, w1 + w2) and is_subseq(p1[::-1], w3 + w4)
    assert is_subseq(p2, w2 + w3) and is_subseq(p2[::-1], w4 + w1)
    assert 2 * l1 == 18 < 20 and 2 * l2 == 18 < 20
    assert 2 * l1 + 2 * l2 == 36 < 40
    print(f"CHECK 1 PASS: Base w_40 (n=40): |p1 p1'|=2*{l1}=18 < 20 (p1={p1}), |p2 p2'|=2*{l2}=18 < 20 (p2={p2}), sum=36 < 40.")

    # Verify Block-LCS Lemma on uniform k-blowups for k=1..6
    for k in range(1, 7):
        bw1, bw2, bw3, bw4 = blowup(w1, k), blowup(w2, k), blowup(w3, k), blowup(w4, k)
        kl1, _ = lcs_len_and_witness(bw1 + bw2, (bw3 + bw4)[::-1])
        kl2, _ = lcs_len_and_witness(bw2 + bw3, (bw4 + bw1)[::-1])
        assert kl1 == 9 * k and kl2 == 9 * k, f"Blowup failed at k={k}: {kl1}, {kl2}"
        print(f"  k={k} (n={40*k:3d}): |p1 p1'|={2*kl1:3d}, |p2 p2'|={2*kl2:3d}, max/n={2*kl1/(40*k):.4f} < 0.5, sum/n={4*kl1/(40*k):.4f} < 1.0")
    print("CHECK 2 PASS: Uniform k-blowup family verified for k=1..6 (exact 9/20 and 9/10 ratios).")
    print("OVERALL BT-09: PASS")

if __name__ == "__main__":
    main()
