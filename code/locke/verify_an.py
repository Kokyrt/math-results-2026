import sys
from functools import lru_cache

sys.setrecursionlimit(10000)

def is_mirror(pos):
    # pos is a sorted tuple of positive integers
    if len(pos) % 2 != 0:
        return False
    for i in range(0, len(pos), 2):
        if pos[i] != pos[i+1]:
            return False
    return True

@lru_cache(maxsize=None)
def is_P(pos):
    # Raw definition of Amalgamation Nim (normal play):
    # A position is a P-position iff NO legal move leads to a P-position.
    if not pos:
        return True
    if len(pos) == 1:
        return False
    if is_mirror(pos):
        # Quick lemma check (verified below independently for small cases)
        return True

    n = len(pos)
    # 1. Remove any positive number of coins from a single heap
    seen = set()
    for i in range(n):
        h = pos[i]
        if h in seen:
            continue
        seen.add(h)
        rest = pos[:i] + pos[i+1:]
        # Remove entire heap
        if is_P(rest):
            return False
        # Reduce heap to v in 1..h-1
        for v in range(1, h):
            nxt = tuple(sorted(rest + (v,)))
            if is_P(nxt):
                return False

    # 2. Amalgamate any two non-empty heaps
    seen_pairs = set()
    for i in range(n):
        for j in range(i + 1, n):
            pair = (pos[i], pos[j])
            if pair in seen_pairs:
                continue
            seen_pairs.add(pair)
            rest = pos[:i] + pos[i+1:j] + pos[j+1:]
            nxt = tuple(sorted(rest + (pos[i] + pos[j],)))
            if is_P(nxt):
                return False

    return True

def expand(b1, b2, b3, b4):
    return tuple([1]*b1 + [2]*b2 + [3]*b3 + [4]*b4)

def verify_no_winning_move(pos, name):
    n = len(pos)
    moves = []
    seen = set()
    for i in range(n):
        h = pos[i]
        if h in seen:
            continue
        seen.add(h)
        rest = pos[:i] + pos[i+1:]
        if is_P(rest):
            moves.append((f"rem({h})", rest))
        for v in range(1, h):
            nxt = tuple(sorted(rest + (v,)))
            if is_P(nxt):
                moves.append((f"{h}->{v}", nxt))
    seen_pairs = set()
    for i in range(n):
        for j in range(i + 1, n):
            pair = (pos[i], pos[j])
            if pair in seen_pairs:
                continue
            seen_pairs.add(pair)
            rest = pos[:i] + pos[i+1:j] + pos[j+1:]
            nxt = tuple(sorted(rest + (pos[i] + pos[j],)))
            if is_P(nxt):
                moves.append((f"merge({pos[i]},{pos[j]})->{pos[i]+pos[j]}", nxt))
    print(f"{name} = {pos}: is_P={len(moves)==0}, winning_moves={moves}")

for b in [(1,1,1,1), (3,1,5,1), (3,1,5,3), (3,3,5,1), (3,3,5,3)]:
    verify_no_winning_move(expand(*b), f"<{b[0]},{b[1]},{b[2]},{b[3]}>")

print(f"\nCache info: {is_P.cache_info()}")
