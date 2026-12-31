#!/usr/bin/env python3
"""Independent verification of Tomohiro Hayashi (2018/2019, LAA 566) Problems 4 & 5.
Verifies:
1. Symbolic algebraic identities of the rank-1 perturbation A_{gamma, eps}.
2. Exact numerical witness violations for non-commuting U on singular D with repeated eigenvalues
   at induction steps k=1 and k=2.
3. Direct block-matrix PSD and norm check for H = [[A, D], [D, C]].
"""
import numpy as np
import sympy as sp

def random_unitary(n, rng):
    Z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    Q, R = np.linalg.qr(Z)
    d = np.diag(R)
    Q = Q * (d / np.abs(d))
    return Q

def main():
    # 1. Symbolic check of inverse identity (gamma*I + eps*Q)^(-1) on rank-1 projection Q^2 = Q
    gamma, eps, lam = sp.symbols('gamma eps lam', positive=True)
    # In basis {xi, xi_perp}, Q = diag(1, 0), D_k = diag(lam, mu)
    mu = sp.Symbol('mu', nonnegative=True)
    Q = sp.diag(1, 0)
    Dk = sp.diag(lam, mu)
    A = gamma * sp.eye(2) + eps * Q
    A_inv_formula = (1 / gamma) * sp.eye(2) - (eps / (gamma * (gamma + eps))) * Q
    assert sp.simplify(A * A_inv_formula - sp.eye(2)) == sp.zeros(2, 2)
    Dk2_Ainv = sp.simplify(Dk**2 * A_inv_formula)
    Dk2_formula = Dk**2 / gamma - (lam**2 * eps / (gamma * (gamma + eps))) * Q
    assert sp.simplify(Dk2_Ainv - Dk2_formula) == sp.zeros(2, 2)
    print("CHECK 1 PASS: Exact symbolic Sherman-Morrison & perturbation identities verified.")

    # 2. Numerical witness violation for singular D = diag(3, 3, 2, 2, 0) with repeated eigenvalues
    rng = np.random.default_rng(20261231)
    D = np.diag([3.0, 3.0, 2.0, 2.0, 0.0])
    lam1, lam2 = 3.0, 2.0

    # Step k=1: U does not preserve E1 = span{e0, e1}
    viol_k1 = 0
    for _ in range(100):
        U = random_unitary(5, rng)
        # pick xi in E1 not mapped into E1
        best_xi = None
        for idx in [0, 1]:
            e = np.zeros(5, dtype=complex); e[idx] = 1.0
            if np.linalg.norm(U @ e - np.array([(U @ e)[0], (U @ e)[1], 0, 0, 0])) > 1e-6:
                best_xi = e; break
        if best_xi is None:
            continue
        Q_mat = np.outer(best_xi, best_xi.conj())
        gamma_val = 200.0
        eps_val = 1e-2
        A_mat = gamma_val * np.eye(5) + eps_val * Q_mat
        A_inv = np.linalg.inv(A_mat)
        lhs = np.linalg.norm(A_mat + D @ D @ A_inv, 2)
        rhs = np.linalg.norm(A_mat + U.conj().T @ (D @ D @ A_inv) @ U, 2)
        if lhs > rhs + 1e-12:
            viol_k1 += 1
    assert viol_k1 == 100, f"Expected 100/100 violations at k=1, got {viol_k1}"

    # Step k=2: U preserves E1 but mixes E2 = span{e2, e3} with ker(D) = span{e4}
    viol_k2 = 0
    for _ in range(100):
        U1 = random_unitary(2, rng)
        U2 = random_unitary(3, rng)
        U = np.zeros((5, 5), dtype=complex)
        U[:2, :2] = U1
        U[2:, 2:] = U2
        xi = np.zeros(5, dtype=complex); xi[2] = 1.0
        Q_mat = np.outer(xi, xi.conj())
        gamma_val = 200.0
        eps_val = 1e-2
        A_mat = np.zeros((5, 5), dtype=complex)
        A_mat[:2, :2] = D[:2, :2]
        A_mat[2:, 2:] = gamma_val * np.eye(3) + eps_val * Q_mat[2:, 2:]
        A_inv = np.linalg.inv(A_mat)
        lhs = np.linalg.norm(A_mat + D @ D @ A_inv, 2)
        rhs = np.linalg.norm(A_mat + U.conj().T @ (D @ D @ A_inv) @ U, 2)
        if lhs > rhs + 1e-12:
            viol_k2 += 1
    assert viol_k2 == 100, f"Expected 100/100 violations at k=2, got {viol_k2}"
    print(f"CHECK 2 PASS: Multi-eigenspace singular D violations: k=1 -> {viol_k1}/100, k=2 -> {viol_k2}/100.")

    # 3. Direct block-matrix check
    theta = 0.05
    c, s = np.cos(theta), np.sin(theta)
    U = np.eye(5)
    U[2:5, 2:5] = np.array([[c, 0, -s], [0, 1, 0], [s, 0, c]])
    xi = np.array([0, 0, 1, 0, 0], dtype=float)
    Q_mat = np.outer(xi, xi)
    gamma_val, eps_val = 100.0, 0.05
    A_mat = np.zeros((5, 5))
    A_mat[:2, :2] = D[:2, :2]
    A_mat[2:, 2:] = gamma_val * np.eye(3) + eps_val * Q_mat[2:, 2:]
    C_mat = D @ np.linalg.inv(A_mat) @ D
    H = np.block([[A_mat, D], [D, C_mat]])
    eigs_H = np.linalg.eigvalsh(H)
    assert eigs_H[0] > -1e-11, f"H not PSD: {eigs_H[0]}"
    norm_H = np.linalg.norm(H, 2)
    norm_rhs = np.linalg.norm(A_mat + U.T @ C_mat @ U, 2)
    assert norm_H > norm_rhs + 1e-8
    print(f"CHECK 3 PASS: Direct block matrix ||H||={norm_H:.12f} > ||A+U*CU||={norm_rhs:.12f}, min_eig(H)={eigs_H[0]:.2e}.")
    print("OVERALL BT-02: PASS")

if __name__ == "__main__":
    main()
