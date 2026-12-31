import sys
from functools import lru_cache

sys.setrecursionlimit(10000)

def is_mirror(pos):
    if len(pos) % 2 != 0: return False
    for i in range(0, len(pos), 2):
        if pos[i] != pos[i+1]: return False
    return True

@lru_cache(maxsize=None)
def is_P(pos):
    if not pos: return True
    if len(pos) == 1: return False
    if is_mirror(pos): return True
    counts = {}
    for x in pos: counts[x] = counts.get(x, 0) + 1
    odds = sorted(x for x, c in counts.items() if c % 2 == 1)
    if len(odds) in (1, 2): return False
    if len(odds) == 3 and odds[0] + odds[1] == odds[2]: return False

    n = len(pos)
    seen = set()
    for i in range(n):
        h = pos[i]
        if h in seen: continue
        seen.add(h)
        rest = pos[:i] + pos[i+1:]
        if is_P(rest): return False
        for v in range(1, h):
            if is_P(tuple(sorted(rest + (v,)))): return False
    seen_p = set()
    for i in range(n):
        for j in range(i+1, n):
            p = (pos[i], pos[j])
            if p in seen_p: continue
            seen_p.add(p)
            rest = pos[:i] + pos[i+1:j] + pos[j+1:]
            if is_P(tuple(sorted(rest + (pos[i]+pos[j],)))): return False
    return True

print("=== Checking [1^k, 2, 3, k+3] ===")
for k in range(1, 9):
    pos = tuple([1]*k + [2, 3, k+3])
    print(f"k={k}: {pos} -> {'P' if is_P(pos) else 'N'} (sum={sum(pos)})")

print("\n=== Verifying <1,1,5,9> ===")
pos = tuple([1]*1 + [2]*1 + [3]*5 + [4]*9)
print(f"<1,1,5,9> (n={len(pos)}, sum={sum(pos)}): {'P' if is_P(pos) else 'N'}")
