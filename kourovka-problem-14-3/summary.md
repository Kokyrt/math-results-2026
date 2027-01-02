# Wave 31 Summary — Complete Disproof of Kourovka Notebook Problem 14.3

- **Problem**: Kourovka Notebook Problem 14.3 (R. Zh. Aleev, 1999; 27+ years open; confirmed open in Kourovka Notebook No. 21, Dec 21, 2026).
- **Result**: **Complete Disproof (Negative Answer)** via an explicit finite solvable group $G = \mathbb{F}_{81} \rtimes P$ of order **$20{,}736$** and an explicit central unit $u \in \mathcal{Z}(\mathbb{Z}G)^\times$ satisfying $u^* = z u$ where $Z(G) = \langle z \rangle \cong C_2$ ($z \notin Z(G)^2 = \{1\}$).
- **Key Construction**:
  - $P = \langle h, a \mid h^{16} = 1, a^{16} = h^8, a h a^{-1} = h^3 \rangle$ ($|P| = 256$, $H = \langle h \rangle \cong C_{16}$, $z = h^8$, $H \cap Z(P) = \langle z \rangle$).
  - $u_+ = -4(1+z) + (h^2+h^6)(1-z) + 3h^4(2+z) + 3(-h+h^3+h^5-h^7)(1+z) \in \mathbb{Z}[H]^\times$.
  - $u_P = -4(1+z) + (h^2+h^6)(1-z) + 3a^8(2+z) + 3(h^4+h^{12})(-a^2+a^6+a^{10}-a^{14}) \in \mathcal{Z}(\mathbb{Z}[P])^\times$.
  - Both units have 16 nonzero terms, coefficients in $\{-4,-3,-1,1,3,6\}$, $u_+^* = z u_+$, $u_P^* = z u_P$, and $u_P \equiv u_+ \pmod 3$.
  - Setting $v_+ = u_+^{27}$, $U_P = u_P^{27}$ (so $U_P \equiv v_+ \equiv a^j(v_+) \pmod{81}$ and $a^4(v_+) = v_+$) and gluing along the four $a$-permuted symmetric idempotents $e_0, e_1, e_2, e_3 \in \frac{1}{81}\mathbb{Z}[V]$ and $e_V$ yields
    $$u = v_+ + \sum_{j=1}^3 e_j (a^j(v_+) - v_+) + e_V(U_P - v_+) \in \mathcal{Z}(\mathbb{Z}G)^\times$$
    with $u^* = z u$, which cannot be factored as $c s$ ($c \in Z(G), s^* = s$).
- **Prior-Art Audit**: Clean across Kourovka No. 21 (`21tkt-2.pdf`, `arXiv:1401.0300v52`), all 9 mandatory registries, extended AI/Lean registries, MathOverflow, GitHub, and arXiv (logged in `search_log.md`).
- **Verification**: Direct GAP group-ring verification on $\mathbb{Z}[P_{256}]$ passed (`ALL TRUE`), plus complete elementary hand-verifiable proof and standalone Python/GAP verifiers archived in `AI作業/wave31-20270102`.

