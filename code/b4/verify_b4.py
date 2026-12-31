import itertools
import math

WITNESSES = [
    (7, 219, [0, 8, 14, 129, 158, 214, 219]),
    (8, 489, [0, 2, 9, 175, 386, 403, 452, 489]),
    (9, 1027, [0, 4, 5, 215, 277, 398, 958, 977, 1027]),
    (10, 2065, [0, 81, 270, 599, 1477, 1722, 1740, 1913, 2052, 2065]),
]

all_ok = True
for k, exp_diam, A in WITNESSES:
    assert len(A) == k, f"Wrong length for k={k}"
    assert A == sorted(set(A)), f"Not strictly increasing for k={k}"
    assert A[0] == 0 and A[-1] == exp_diam, f"Unexpected endpoints for k={k}"
    assert all(isinstance(x, int) for x in A)

    expected_sums = math.comb(k + 4 - 1, 4)
    sums = [a + b + c + d for a, b, c, d in itertools.combinations_with_replacement(A, 4)]
    assert len(sums) == expected_sums
    distinct = len(set(sums))
    diam = max(A) - min(A)
    N = diam + 1
    # Verify shifted set in {1,...,N}
    A_shift = [x + 1 for x in A]
    assert min(A_shift) == 1 and max(A_shift) == N
    sums_shift = [a + b + c + d for a, b, c, d in itertools.combinations_with_replacement(A_shift, 4)]
    assert len(set(sums_shift)) == expected_sums

    ok = (distinct == expected_sums)
    if not ok:
        all_ok = False
    # Negative control: shift interior element A[1] by +1
    A_bad = list(A)
    A_bad[1] += 1
    bad_sums = [a + b + c + d for a, b, c, d in itertools.combinations_with_replacement(A_bad, 4)]
    bad_cols = len(bad_sums) - len(set(bad_sums))
    print(f"PY_VERIFY k={k}: diam={diam} R4^-1<={N} sums={len(sums)} distinct={distinct} "
          f"status={'PASS' if ok else 'FAIL'} (neg_ctrl_collisions={bad_cols})")

assert all_ok, "One or more witnesses failed!"
print("ALL PYTHON EXACT-INTEGER CHECKS PASSED.")
