#!/usr/bin/env python3
"""
Independent Verification Script for Breakthrough #9:
Complete Proof of Conjecture 6.1 (conj:two) in Cohen-Rider, Riehl, Wang Hu (arXiv:2612.00880).

Verifies:
  1. Exhaustive brute-force enumeration of ALL (2n-1)!! leximin DOWs for n = 3, 4, 5, 6
     and exact verification of PI(w) == 2 count against (7/3)n^3 - 6n^2 - (7/3)n + 10.
  2. Exact construction of S_RR(n), S_RP(n), S_PR(n), S_PP(n) and verification of every
     piece of the inclusion-exclusion proof for n = 4..18:
     - |S_RR(n)| == |S_PP(n)| == n^2(n-1)/2
     - Exact multiplicity-1 and multiplicity-2 classification in S_RR(n)
     - |S_RP(n)| == |S_PR(n)| == (2/3)n^3 - (1/2)n^2 - (1/6)n - 2
     - Exact multiplicity-2 (1 word) and multiplicity-3 (C(n,2)-1 words) classification in S_RP(n)
     - S_RR(n) & S_PP(n) == empty set
     - |S_RR(n) & S_RP(n)| == |S_PR(n) & S_PP(n)| == 2n^2 - 3n (exact single-symbol insertions)
     - |S_RR(n) & S_PR(n)| == |S_RP(n) & S_PP(n)| == 8, and contained in S_RP / S_PR respectively
     - |S_RP(n) & S_PR(n)| == 8n - 14, matching the 8 explicit disjoint families identically
     - |S_RR U S_RP U S_PR U S_PP| == (7/3)n^3 - 6n^2 - (7/3)n + 10.
"""

from collections import Counter


def canonicalize(word: tuple[int, ...]) -> tuple[int, ...]:
    mapping = {}
    nxt = 1
    out = []
    for x in word:
        if x not in mapping:
            mapping[x] = nxt
            nxt += 1
        out.append(mapping[x])
    return tuple(out)


def is_repeat(word: tuple[int, ...]) -> bool:
    m = len(word) // 2
    return word[:m] == word[m:]


def is_return(word: tuple[int, ...]) -> bool:
    m = len(word) // 2
    return word[:m] == word[m:][::-1]


def is_pi1(word: tuple[int, ...]) -> bool:
    return is_repeat(word) or is_return(word)


def base_word(kind: str, k: int) -> tuple[int, ...]:
    seq = tuple(range(1, k + 1))
    return seq + seq if kind == "R" else seq + seq[::-1]


def insert_pattern(base_kind: str, ins_kind: str, n: int, k: int, i: int, j: int) -> tuple[int, ...]:
    """Insert repeat/return pattern of size m = n - k into base R_k or P_k at positions 0 <= i <= j <= 2k."""
    b = base_word(base_kind, k)
    m = n - k
    p1 = tuple(range(k + 1, n + 1))
    p2 = p1 if ins_kind == "R" else p1[::-1]
    w = b[:i] + p1 + b[i:j] + p2 + b[j:]
    return canonicalize(w)


def build_family(base_kind: str, ins_kind: str, n: int) -> Counter:
    c = Counter()
    for k in range(1, n):
        for i in range(0, 2 * k + 1):
            for j in range(i, 2 * k + 1):
                w = insert_pattern(base_kind, ins_kind, n, k, i, j)
                if not is_pi1(w):
                    c[w] += 1
    return c


def explicit_rp_inter_pr(n: int) -> set[tuple[int, ...]]:
    """The 8 explicit disjoint families of S_RP(n) & S_PR(n), total 8n - 14 words."""
    fams = []
    # 1. A A B B^R, a = 1..n-1
    f1 = set()
    for a in range(1, n):
        A = tuple(range(1, a + 1))
        B = tuple(range(a + 1, n + 1))
        f1.add(canonicalize(A + A + B + B[::-1]))
    fams.append(f1)

    # 2. B B^R A A, b = 1..n-1
    f2 = set()
    for b in range(1, n):
        B = tuple(range(1, b + 1))
        A = tuple(range(b + 1, n + 1))
        f2.add(canonicalize(B + B[::-1] + A + A))
    fams.append(f2)

    # 3. A B A B^R, a = 1..n-2
    f3 = set()
    for a in range(1, n - 1):
        A = tuple(range(1, a + 1))
        B = tuple(range(a + 1, n + 1))
        f3.add(canonicalize(A + B + A + B[::-1]))
    fams.append(f3)

    # 4. A B B^R A, a = 2..n-1
    f4 = set()
    for a in range(2, n):
        A = tuple(range(1, a + 1))
        B = tuple(range(a + 1, n + 1))
        f4.add(canonicalize(A + B + B[::-1] + A))
    fams.append(f4)

    # 5. B A A B^R, b = 1..n-2
    f5 = set()
    for b in range(1, n - 1):
        B = tuple(range(1, b + 1))
        A = tuple(range(b + 1, n + 1))
        f5.add(canonicalize(B + A + A + B[::-1]))
    fams.append(f5)

    # 6. B A B^R A, b = 2..n-1
    f6 = set()
    for b in range(2, n):
        B = tuple(range(1, b + 1))
        A = tuple(range(b + 1, n + 1))
        f6.add(canonicalize(B + A + B[::-1] + A))
    fams.append(f6)

    # 7. A' x A' B B^R x, a = 2..n-1
    f7 = set()
    for a in range(2, n):
        Ap = tuple(range(1, a))
        x = (a,)
        B = tuple(range(a + 1, n + 1))
        f7.add(canonicalize(Ap + x + Ap + B + B[::-1] + x))
    fams.append(f7)

    # 8. x B' B'^R A x A, b = 2..n-1
    f8 = set()
    for b in range(2, n):
        x = (1,)
        Bp = tuple(range(2, b + 1))
        A = tuple(range(b + 1, n + 1))
        f8.add(canonicalize(x + Bp + Bp[::-1] + A + x + A))
    fams.append(f8)

    # Verify pairwise disjointness and exact sizes
    expected_sizes = [n - 1, n - 1, n - 2, n - 2, n - 2, n - 2, n - 2, n - 2]
    for idx, (f, sz) in enumerate(zip(fams, expected_sizes), 1):
        assert len(f) == sz, f"Family {idx} size {len(f)} != {sz} at n={n}"
        for w in f:
            assert not is_pi1(w)
    union = set()
    for f in fams:
        assert union.isdisjoint(f), f"Overlap among 8 families at n={n}"
        union |= f
    assert len(union) == 8 * n - 14
    return union


def enumerate_leximin_dows(n: int):
    """Generate all (2n-1)!! leximin DOWs of size n."""
    word = [0] * (2 * n)
    results = []

    def backtrack(pos: int, nxt_sym: int, open_syms: list[int]):
        if pos == 2 * n:
            results.append(tuple(word))
            return
        if nxt_sym <= n:
            word[pos] = nxt_sym
            open_syms.append(nxt_sym)
            backtrack(pos + 1, nxt_sym + 1, open_syms)
            open_syms.pop()
        for idx in range(len(open_syms)):
            sym = open_syms[idx]
            word[pos] = sym
            open_syms.pop(idx)
            backtrack(pos + 1, nxt_sym, open_syms)
            open_syms.insert(idx, sym)

    backtrack(0, 1, [])
    return results


def has_pi2_bruteforce(word: tuple[int, ...], n: int) -> bool:
    """Directly test if word has PI == 2 by checking if deleting some contiguous-pair repeat/return pattern leaves PI == 1."""
    if is_pi1(word):
        return False
    # Check if there exists a subset S of symbols (1 <= |S| <= n-1) whose occurrences form
    # two contiguous blocks (a repeat or return pattern) and whose deletion leaves a repeat or return word.
    # Equivalent to checking whether word is in S_RR U S_RP U S_PR U S_PP; here we do direct deletion!
    L = 2 * n
    for m in range(1, n):
        for i in range(0, L - 2 * m + 1):
            p1 = word[i : i + m]
            if len(set(p1)) != m:
                continue
            s_set = set(p1)
            for j in range(i + m, L - m + 1):
                p2 = word[j : j + m]
                if p2 == p1 or p2 == p1[::-1]:
                    rem = tuple(x for x in word if x not in s_set)
                    if is_pi1(canonicalize(rem)):
                        return True
    return False


def conj_formula(n: int) -> int:
    num = 7 * n**3 - 18 * n**2 - 7 * n + 30
    assert num % 3 == 0
    return num // 3


def verify_all():
    print("=== Breakthrough #9 Verification: Cohen-Rider, Riehl, Wang Hu (arXiv:2612.00880) conj:two ===")

    # 1. Brute-force check on ALL leximin DOWs for n = 3..6
    for n in range(3, 7):
        dows = enumerate_leximin_dows(n)
        pi2_count = sum(1 for w in dows if has_pi2_bruteforce(w, n))
        expected = conj_formula(n)
        assert pi2_count == expected, f"n={n}: got {pi2_count} != {expected}"
        print(f"  [BRUTE] n={n}: total DOWs={len(dows):5d}, PI=2 count={pi2_count:4d} == conj {expected:4d} OK")
    print("[PASS] Step 1: Exhaustive brute-force check passed for n=3..6.")

    # 2. Inclusion-exclusion + multiplicity + explicit family checks for n = 4..18
    for n in range(4, 19):
        cRR = build_family("R", "R", n)
        cRP = build_family("R", "P", n)
        cPR = build_family("P", "R", n)
        cPP = build_family("P", "P", n)

        RR, RP, PR, PP = set(cRR), set(cRP), set(cPR), set(cPP)

        # Sizes
        exp_RR = n * n * (n - 1) // 2
        exp_RP = (4 * n**3 - 3 * n**2 - n - 12) // 6
        assert len(RR) == exp_RR and len(PP) == exp_RR
        assert len(RP) == exp_RP and len(PR) == exp_RP

        # Multiplicity distributions
        mult_RR = Counter(cRR.values())
        assert set(mult_RR.keys()).issubset({1, 2})
        assert mult_RR[1] == 2 * (n * (n - 1) * (n - 2) // 6)

        mult_RP = Counter(cRP.values())
        assert set(mult_RP.keys()).issubset({1, 2, 3})
        assert mult_RP[2] == 1
        assert mult_RP[3] == n * (n - 1) // 2 - 1

        # Intersections
        assert len(RR & PP) == 0
        assert len(RR & RP) == 2 * n * n - 3 * n
        assert len(PR & PP) == 2 * n * n - 3 * n
        assert len(RR & PR) == 8 and (RR & PR).issubset(RP)
        assert len(RP & PP) == 8 and (RP & PP).issubset(PR)

        # Exact match of RP & PR with the 8 explicit families
        exp_rp_pr = explicit_rp_inter_pr(n)
        assert (RP & PR) == exp_rp_pr, f"RP & PR mismatch at n={n}"

        # Exact union size
        U = RR | RP | PR | PP
        assert len(U) == conj_formula(n)
        if n in (4, 5, 6, 9, 10, 15, 18):
            print(
                f"  [IE] n={n:2d}: |RR|={len(RR):4d}, |RP|={len(RP):4d}, "
                f"|RR&RP|={len(RR&RP):3d}, |RR&PR|=8, |RP&PR|={len(RP&PR):3d}, |U|={len(U):5d} OK"
            )

    print("[PASS] Step 2: All inclusion-exclusion, multiplicity, and explicit family checks passed for n=4..18.")
    print("ALL VERIFICATION CHECKS PASSED (Breakthrough #9).")


if __name__ == "__main__":
    verify_all()
