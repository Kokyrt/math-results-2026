#!/usr/bin/env python3
"""Independent verification for W18-06: Disproof of Kok-Sudev-Chithra (2016) Conjecture 6.2."""
import itertools

def analyze_path_b_colorings(n, k):
    """Exhaustively enumerate all proper k-b-colorings of P_n."""
    b_colorings = []
    for col in itertools.product(range(1, k + 1), repeat=n):
        # Proper coloring check
        if any(col[i] == col[i + 1] for i in range(n - 1)):
            continue
        # b-coloring check: every color c in 1..k has a vertex adjacent to all other colors
        ok = True
        for c in range(1, k + 1):
            has_b = False
            for i in range(n):
                if col[i] == c:
                    nbr_cols = set()
                    if i > 0:
                        nbr_cols.add(col[i - 1])
                    if i + 1 < n:
                        nbr_cols.add(col[i + 1])
                    if len(nbr_cols) == k - 1:
                        has_b = True
                        break
            if not has_b:
                ok = False
                break
        if ok:
            w = sum(col)
            b_colorings.append((w, col))
    return b_colorings

def canonical_mod_rev(col):
    return min(col, col[::-1])

def canonical_mod_perm_and_rev(col, k):
    best = None
    for perm in itertools.permutations(range(1, k + 1)):
        mapped = tuple(perm[c - 1] for c in col)
        for cand in (mapped, mapped[::-1]):
            if best is None or cand < best:
                best = cand
    return best

def main():
    # Check P_4 (phi(P_4) = 2)
    b4_3 = analyze_path_b_colorings(4, 3)
    assert len(b4_3) == 0
    b4_2 = analyze_path_b_colorings(4, 2)
    w_min4 = min(w for w, _ in b4_2)
    w_max4 = max(w for w, _ in b4_2)
    max4 = [c for w, c in b4_2 if w == w_max4]
    min4 = [c for w, c in b4_2 if w == w_min4]
    assert w_min4 == 6 and w_max4 == 6 and len(max4) == 2 and len(min4) == 2
    print(f"P_4 (phi=2): phi'={w_min4}, phi+={w_max4}, labeled max count={len(max4)} (!=1), mod-rev min count={len(set(canonical_mod_rev(c) for c in min4))} (!=2)")

    # Check P_7 (phi(P_7) = 3)
    b7_3 = analyze_path_b_colorings(7, 3)
    w_min7 = min(w for w, _ in b7_3)
    w_max7 = max(w for w, _ in b7_3)
    max7 = [c for w, c in b7_3 if w == w_max7]
    min7 = [c for w, c in b7_3 if w == w_min7]
    max7_rev = set(canonical_mod_rev(c) for c in max7)
    max7_full = set(canonical_mod_perm_and_rev(c, 3) for c in max7)
    min7_rev = set(canonical_mod_rev(c) for c in min7)
    min7_full = set(canonical_mod_perm_and_rev(c, 3) for c in min7)
    assert w_min7 == 12 and w_max7 == 16
    assert len(max7) == 6 and len(max7_rev) == 3 and len(max7_full) == 2
    assert len(min7) == 6 and len(min7_rev) == 3 and len(min7_full) == 2
    print(f"P_7 (phi=3): phi'={w_min7}, phi+={w_max7}")
    print(f"  phi+ counts: labeled={len(max7)}, mod-rev={len(max7_rev)}, mod-(perm+rev)={len(max7_full)} (ALL > 1!)")
    print(f"  phi' counts: labeled={len(min7)}, mod-rev={len(min7_rev)}, mod-(perm+rev)={len(min7_full)}")
    print("W18-06 PASS: Kok-Sudev-Chithra (2016) Conjecture 6.2 completely disproved under all equivalence interpretations.")

if __name__ == "__main__":
    main()
