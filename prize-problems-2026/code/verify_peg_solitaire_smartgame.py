#!/usr/bin/env python3
"""Standalone independent verification for PB-11:
Zeilberger Math 640 (Spring 2019, HW#22) $20 Peg Solitaire SmartGame Challenge.

Verifies the D4-symmetric 5-feature integer evaluation function:
  f(S, B) = 2 * |Moves(S, B)|
            - 4 * sum_{(i,j) in S} (|i - 4| + |j - 4|)
            - 4 * outer(S)
            - 4 * corners(S)
            - 5 * c3(S)

Exact definitions:
  PSB(2,2) = {(i,j) in {1..7}^2 : i in {3,4,5} or j in {3,4,5}}  (33 cells)
  IP(2,2)  = PSB(2,2) \ {(4,4)}                                  (32 pegs)
  Moves(S, B) = all orthogonal jump moves from S within B
  outer(S)    = |{(i,j) in S : i in {1,7} or j in {1,7}}|
  corners(S)  = |{(i,j) in S : (i in {1,7} and j in {3,5}) or (j in {1,7} and i in {3,5})}|
  c3(S)       = |{(i,j) in S : |i - 4| <= 1 and |j - 4| <= 1}|

Checks:
  1. Exhaustive tie-breaking DFS from IP(2,2) under f(S, B):
     ALL 128 trajectories terminate in EXACTLY 31 moves with 1 peg at (4,4).
  2. Exact invariance of f(S, B) under all 8 symmetries of the dihedral group D4.
  3. Deterministic tie-free variant f_strict(S, B) = 10000*f(S, B) - sum(8*i + j)
     has 0 ties at every step and terminates in 31 moves with 1 peg at (4,4).
"""
from collections import Counter

PSB = frozenset(
    (i, j) for i in range(1, 8) for j in range(1, 8)
    if i in (3, 4, 5) or j in (3, 4, 5)
)
CENTER = (4, 4)
IP = PSB - {CENTER}
DIRS = ((0, 1), (0, -1), (1, 0), (-1, 0))


def legal_moves_with_desc(S, B=PSB):
    """Return list of (next_state_frozenset, (from_cell, over_cell, to_cell))."""
    res = []
    for (i, j) in S:
        for di, dj in DIRS:
            over = (i + di, j + dj)
            to = (i + 2 * di, j + 2 * dj)
            if over in S and to in B and to not in S:
                nxt = (S - {(i, j), over}) | {to}
                res.append((nxt, ((i, j), over, to)))
    return res


def legal_moves(S, B=PSB):
    return [nxt for nxt, _ in legal_moves_with_desc(S, B)]


def outer(S):
    return sum(1 for (i, j) in S if i in (1, 7) or j in (1, 7))


def corners(S):
    return sum(
        1 for (i, j) in S
        if (i in (1, 7) and j in (3, 5)) or (j in (1, 7) and i in (3, 5))
    )


def c3(S):
    return sum(1 for (i, j) in S if abs(i - 4) <= 1 and abs(j - 4) <= 1)


def f_sol(S, B=PSB):
    nm = len(legal_moves(S, B))
    manh = sum(abs(i - 4) + abs(j - 4) for (i, j) in S)
    return 2 * nm - 4 * manh - 4 * outer(S) - 4 * corners(S) - 5 * c3(S)


def f_strict(S, B=PSB):
    return 10000 * f_sol(S, B) - sum(8 * i + j for (i, j) in S)


def d4_symmetries(S):
    """Return all 8 D4 images of a set of board cells centered at (4,4)."""
    imgs = []
    for flip in (False, True):
        for rot in range(4):
            def transform(cell):
                x, y = cell[0] - 4, cell[1] - 4
                if flip:
                    x = -x
                for _ in range(rot):
                    x, y = -y, x
                return (x + 4, y + 4)
            imgs.append(frozenset(transform(p) for p in S))
    return imgs


def main():
    assert len(PSB) == 33, f"Expected 33 cells, got {len(PSB)}"
    assert len(IP) == 32, f"Expected 32 pegs, got {len(IP)}"

    # 1. Exhaustive tie-breaking DFS under f_sol
    outcomes = Counter()
    lengths = Counter()
    witness = None

    def dfs(S, path):
        nonlocal witness
        moves = legal_moves_with_desc(S, PSB)
        if not moves:
            outcomes[(len(S), S == frozenset({CENTER}))] += 1
            lengths[len(path)] += 1
            if witness is None:
                witness = list(path)
            return
        scored = [(f_sol(nxt, PSB), desc, nxt) for nxt, desc in moves]
        best = max(sc for sc, _, _ in scored)
        best_moves = [(desc, nxt) for sc, desc, nxt in scored if sc == best]
        best_moves.sort(key=lambda item: item[0])
        for desc, nxt in best_moves:
            path.append((desc, best, len(nxt)))
            dfs(nxt, path)
            path.pop()

    dfs(IP, [])
    total_paths = sum(outcomes.values())
    assert outcomes == Counter({(1, True): 128}), f"Unexpected outcomes: {outcomes}"
    assert lengths == Counter({31: 128}), f"Unexpected path lengths: {lengths}"
    assert total_paths == 128

    # 2. D4 symmetry invariance check along witness trajectory
    cur = IP
    base_val = f_sol(cur, PSB)
    for img in d4_symmetries(cur):
        assert f_sol(img, PSB) == base_val
    for (desc, sc, _), _ in zip(witness, range(31)):
        frm, over, to = desc
        cur = (cur - {frm, over}) | {to}
        val = f_sol(cur, PSB)
        assert val == sc
        for img in d4_symmetries(cur):
            assert f_sol(img, PSB) == val

    # 3. Deterministic tie-free variant f_strict
    cur_s = IP
    ties = 0
    steps = 0
    while True:
        moves = legal_moves_with_desc(cur_s, PSB)
        if not moves:
            break
        scored = [(f_strict(nxt, PSB), nxt) for nxt, _ in moves]
        best = max(sc for sc, _ in scored)
        top = [nxt for sc, nxt in scored if sc == best]
        if len(top) > 1:
            ties += 1
        cur_s = top[0]
        steps += 1
    assert steps == 31 and cur_s == frozenset({CENTER}) and ties == 0

    print(f"Board PSB(2,2): {len(PSB)} cells; Initial position IP(2,2): {len(IP)} pegs; Center: {CENTER}")
    print(f"Exhaustive tie-break outcomes (pegs_left, is_center): {dict(outcomes)}")
    print(f"Exhaustive path lengths (# moves): {dict(lengths)}")
    print("PASS: ALL 128 tie-breaking paths under f_sol end with EXACTLY 1 peg at (4,4) in 31 moves!")
    print("PASS: f_sol is invariant under all 8 symmetries of the dihedral group D4 on all 32 states along witness path!")
    print(f"PASS: f_strict: steps={steps}, final_pegs={len(cur_s)}, final_set={set(cur_s)}, ties={ties}")
    print("\nExplicit 31-move witness trajectory (from -> to [over], f_sol, pegs_left):")
    for idx, ((frm, over, to), sc, left) in enumerate(witness, start=1):
        print(f"  {idx:2d}. {frm} -> {to} [over {over}] | f_sol={sc:4d} | pegs_left={left:2d}")


if __name__ == "__main__":
    main()
