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
    # Lemma 8 pruning (sound)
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

def find_reply(pos):
    counts = {}
    for x in pos: counts[x] = counts.get(x, 0) + 1
    odds = sorted(x for x, c in counts.items() if c % 2 == 1)
    if len(odds) == 1: return f"Lemma 8(a): rem({odds[0]})"
    if len(odds) == 2: return f"Lemma 8(b): {odds[1]}->{odds[0]}"
    if len(odds) == 3 and odds[0] + odds[1] == odds[2]:
        return f"Lemma 8(c): merge({odds[0]},{odds[1]})->{odds[2]}"

    n = len(pos)
    seen = set()
    for i in range(n):
        h = pos[i]
        if h in seen: continue
        seen.add(h)
        rest = pos[:i] + pos[i+1:]
        if is_P(rest): return f"rem({h}) -> {rest}"
        for v in range(1, h):
            nxt = tuple(sorted(rest + (v,)))
            if is_P(nxt): return f"{h}->{v} -> {nxt}"
    seen_p = set()
    for i in range(n):
        for j in range(i+1, n):
            p = (pos[i], pos[j])
            if p in seen_p: continue
            seen_p.add(p)
            rest = pos[:i] + pos[i+1:j] + pos[j+1:]
            nxt = tuple(sorted(rest + (pos[i]+pos[j],)))
            if is_P(nxt): return f"merge({pos[i]},{pos[j]})->{pos[i]+pos[j]} -> {nxt}"
    return "NONE (IT IS A P-POSITION!)"

def dump_cert(b):
    pos = tuple([1]*b[0] + [2]*b[1] + [3]*b[2] + [4]*b[3])
    print(f"=== Certificate for <{b[0]},{b[1]},{b[2]},{b[3]}> = {pos} ===")
    n = len(pos)
    seen = set()
    for i in range(n):
        h = pos[i]
        if h in seen: continue
        seen.add(h)
        rest = pos[:i] + pos[i+1:]
        print(f"  rem({h})          : {find_reply(rest)}")
        for v in range(1, h):
            nxt = tuple(sorted(rest + (v,)))
            print(f"  {h}->{v}            : {find_reply(nxt)}")
    seen_p = set()
    for i in range(n):
        for j in range(i+1, n):
            p = (pos[i], pos[j])
            if p in seen_p: continue
            seen_p.add(p)
            rest = pos[:i] + pos[i+1:j] + pos[j+1:]
            nxt = tuple(sorted(rest + (pos[i]+pos[j],)))
            print(f"  merge({pos[i]},{pos[j]})->{pos[i]+pos[j]} : {find_reply(nxt)}")

dump_cert((3,1,5,3))
print()
dump_cert((3,3,5,1))
