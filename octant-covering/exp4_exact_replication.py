"""Independent exact replication of the exp4 shallow-optimum trend.

For a 3D antichain P and depth m, compute exactly
    c*(m,P) = min_H  max_{octant T, |T cap P| = m} |T cap H|
              s.t.   |T cap H| >= 1 for every such T,
via MILP (scipy/HiGHS).  This is NOT Glimmer's script (which lives on
the Lenovo); it checks whether the reported growth of the shallow
optimum with n at fixed m reproduces under an exact formulation.
"""
import itertools
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy import sparse

def m_octant_subsets(P, m):
    n = len(P)
    # thresholds: -inf plus each coordinate value (open octant x>a etc.)
    axes = []
    for d in range(3):
        vals = sorted(set(P[:, d]))
        axes.append([np.ones(n, bool)] + [P[:, d] > v for v in vals])
    subsets = set()
    for mx in axes[0]:
        for my in axes[1]:
            mxy = mx & my
            if mxy.sum() < m:
                continue
            for mz in axes[2]:
                idx = np.flatnonzero(mxy & mz)
                if len(idx) == m:
                    subsets.add(tuple(idx.tolist()))
    return sorted(subsets)

def shallow_optimum(P, m):
    n = len(P)
    subsets = m_octant_subsets(P, m)
    if not subsets:
        return None, 0
    # variables: h_0..h_{n-1} binary, t integer
    rows, lb, ub = [], [], []
    for S in subsets:
        row = np.zeros(n + 1); row[list(S)] = 1.0
        rows.append(row); lb.append(1.0); ub.append(np.inf)   # hitting
        row2 = row.copy(); row2[n] = -1.0
        rows.append(row2); lb.append(-np.inf); ub.append(0.0)  # shallow
    A = sparse.csr_matrix(np.array(rows))
    c = np.zeros(n + 1); c[n] = 1.0
    integrality = np.ones(n + 1)
    bounds = Bounds(np.zeros(n + 1), np.array([1.0] * n + [float(m)]))
    res = milp(c, integrality=integrality, bounds=bounds,
               constraints=LinearConstraint(A, lb, ub))
    assert res.success, res.message
    return int(round(res.fun)), len(subsets)

def y_monotone_antichain(n, rng):
    x = np.arange(n, dtype=float) + rng.random(n) * 0.1
    y = -np.arange(n, dtype=float) + rng.random(n) * 0.1
    z = rng.random(n) * n
    return np.column_stack([x, y, z])

if __name__ == "__main__":
    for m in (6, 10):
        for n in (20, 30, 40):
            vals = []
            for seed in range(3):
                rng = np.random.default_rng(20270102 + seed)
                P = y_monotone_antichain(n, rng)
                opt, nsub = shallow_optimum(P, m)
                vals.append(opt)
                print(f"m={m} n={n} seed={seed} c*={opt} m-octants={nsub}", flush=True)
            print(f"==> m={m} n={n}: c* values {vals}")
