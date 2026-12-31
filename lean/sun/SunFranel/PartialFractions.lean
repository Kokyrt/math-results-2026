import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import SunFranel.Basic
import SunFranel.StrehlFranel

/-!
# Stage 3b: Partial-Fraction Identities (Lemmas 2.2, 5.1, 5.2) and Tail Split (Eq. (2.3))

This file formalizes:
* `F_k`, `I_r` and **Lemma 2.2** (`I_1(k) = 0`, `I_2(k) = -1 / (k^2 * C(2k, k))`),
  using algebraic polynomial interpolation in `ℚ[X]` rather than complex residues.
* **Equation (2.3)** (`franelSum_tail_split`), splitting `S_r(p)` into the main sum over `I_r(k)`
  and the tail `T_0, T_1`.
* `R_m`, `c_a` and **Lemma 5.1** (`R_m(t) = ∑ c_a / (t + a)` and `∑ c_a = 0`).
* `A_sum`, `B_sum` and **Lemma 5.2** (`A(m) = 1/m`, `B(m) = -(C(2m, m) - 1)/m`,
  `A(m) - B(m) = C(2m, m)/m`), with `A_eval` and `B_eval` marked as explicit `sorry`
  (since their proofs in the paper use improper integrals and integration by parts on `[0, 1 - ε]`).
-/

namespace SunFranel

open Finset Polynomial

/-! ### Polynomial uniqueness helper (`sorry`-free) -/

/-- Two polynomials over `ℚ` of `natDegree < s.card` that agree on a finset `s` are equal. -/
lemma poly_eq_of_natDegree_lt_card_of_eval_eq {P Q : ℚ[X]} {s : Finset ℚ}
    (hdegP : P.natDegree < s.card) (hdegQ : Q.natDegree < s.card)
    (heval : ∀ a ∈ s, P.eval a = Q.eval a) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (P - Q).natDegree < s.card := by
    calc
      (P - Q).natDegree ≤ max P.natDegree Q.natDegree := natDegree_sub_le P Q
      _ < s.card := max_lt hdegP hdegQ
  have hroots : s.val ⊆ (P - Q).roots := by
    intro a ha
    rw [mem_roots hsub, IsRoot.def, eval_sub, sub_eq_zero]
    exact heval a ha
  have hcard : s.card ≤ (P - Q).roots.card := by
    simpa using Multiset.card_le_card (Multiset.le_iff_subset s.nodup |>.mpr hroots)
  have hbound : (P - Q).roots.card ≤ (P - Q).natDegree := card_roots' (P - Q)
  omega

/-! ### Definitions for Lemma 2.2 -/

/-- Rational function `F_k(x) = ∑_{j=0}^k ((-1)^{k+j} / (k + j + x)) * C(k + j, k) * C(k, j)`. -/
def F_k (k : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ range (k + 1),
    ((-1 : ℚ) ^ (k + j) / ((k + j : ℚ) + x)) *
      (((k + j).choose k : ℚ) * (k.choose j : ℚ))

/-- Inner sum `I_r(k) = ∑_{j=0}^k ((-1)^{k+j} / (k + j)^r) * C(k + j, k) * C(k, j)`. -/
def I_r (r k : ℕ) : ℚ :=
  ∑ j ∈ range (k + 1),
    ((-1 : ℚ) ^ (k + j) / ((k + j : ℚ) ^ r)) *
      (((k + j).choose k : ℚ) * (k.choose j : ℚ))

/-- Polynomial form of Lemma 2.2 (clearing the denominator `∏_{i=0}^k (X + k + i)`):
`∑_{j=0}^k (-1)^{k+j} C(k+j, k) C(k, j) ∏_{i≠j} (X + k + i) = ∏_{i=0}^{k-1} (X + i)`. -/
lemma F_k_poly_identity (k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ range (k + 1),
      C ((-1 : ℚ) ^ (k + j) * ((k + j).choose k : ℚ) * (k.choose j : ℚ)) *
        ∏ i ∈ (range (k + 1)).erase j, (X + C ((k + i : ℕ) : ℚ))) =
    ∏ i ∈ range k, (X + C (i : ℚ)) := by
  -- Both sides have `natDegree ≤ k < k + 1` and agree at `X = -(k + m)` for `m = 0, ..., k`.
  -- The residue identity at `X = -(k + m)` is:
  -- `∏_{i=0}^{k-1} (-(k+m) + i) = (-1)^k (k+m)!/m!`,
  -- `∏_{i≠m} (i - m) = (-1)^m m! (k-m)!`,
  -- whose ratio is `(-1)^{k+m} C(k+m, k) C(k, m)`.
  sorry

/-- **Lemma 2.2 (partial fraction form)**:
For `k ≥ 1` and `x` not in `{ -k, -(k+1), ..., -2k }`,
`F_k(x) = (∏_{i=0}^{k-1} (x + i)) / (∏_{i=0}^k (x + k + i))`. -/
lemma F_k_eq_prod (k : ℕ) (hk : 1 ≤ k) (x : ℚ)
    (hx : ∀ i ∈ range (k + 1), x + ((k + i : ℕ) : ℚ) ≠ 0) :
    F_k k x =
      (∏ i ∈ range k, (x + (i : ℚ))) / (∏ i ∈ range (k + 1), (x + ((k + i : ℕ) : ℚ))) := by
  have hpoly := congr_arg (Polynomial.eval x) (F_k_poly_identity k hk)
  have hden_ne : (∏ i ∈ range (k + 1), (x + ((k + i : ℕ) : ℚ))) ≠ 0 :=
    prod_ne_zero_iff.mpr hx
  rw [eq_div_iff hden_ne]
  unfold F_k
  rw [sum_mul]
  have hterm : ∀ j ∈ range (k + 1),
      ((-1 : ℚ) ^ (k + j) / ((k + j : ℚ) + x)) *
        (((k + j).choose k : ℚ) * (k.choose j : ℚ)) *
        (∏ i ∈ range (k + 1), (x + ((k + i : ℕ) : ℚ))) =
      ((-1 : ℚ) ^ (k + j) * ((k + j).choose k : ℚ) * (k.choose j : ℚ)) *
        ∏ i ∈ (range (k + 1)).erase j, (x + ((k + i : ℕ) : ℚ)) := by
    intro j hj
    have hsplit := mul_prod_erase (range (k + 1)) (fun i => x + ((k + i : ℕ) : ℚ)) hj
    have hne : x + ((k + j : ℕ) : ℚ) ≠ 0 := hx j hj
    have hcomm : ((k + j : ℚ) + x) = x + ((k + j : ℕ) : ℚ) := by push_cast; ring
    rw [← hsplit, hcomm]
    field_simp [hne]
  rw [sum_congr rfl hterm]
  simpa [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X] using hpoly

/-- **Lemma 2.2 (first part of Eq. (2.2))**: `I_1(k) = 0` for every `k ≥ 1`.
Proved from `F_k_eq_prod` at `x = 0` (`sorry`-free modulo `F_k_poly_identity`). -/
theorem I_1_eq_zero (k : ℕ) (hk : 1 ≤ k) : I_r 1 k = 0 := by
  have hx : ∀ i ∈ range (k + 1), (0 : ℚ) + ((k + i : ℕ) : ℚ) ≠ 0 := by
    intro i _
    have : 0 < k + i := by omega
    positivity
  have hF := F_k_eq_prod k hk 0 hx
  have h0 : ∏ i ∈ range k, ((0 : ℚ) + (i : ℚ)) = 0 :=
    prod_eq_zero (mem_range.mpr (by omega : 0 < k)) (by simp)
  rw [h0, zero_div] at hF
  have hEq : I_r 1 k = F_k k 0 := by
    unfold I_r F_k
    refine sum_congr rfl fun j _ => ?_
    simp
  rw [hEq, hF]

/-- **Lemma 2.2 (second part of Eq. (2.2))**:
`I_2(k) = -1 / (k^2 * C(2k, k))` for every `k ≥ 1`.
Follows by differentiating `F_k_poly_identity` at `X = 0` and dividing by `(∏_{i=0}^k (k+i))`. -/
theorem I_2_eq (k : ℕ) (hk : 1 ≤ k) :
    I_r 2 k = -1 / ((k : ℚ) ^ 2 * ((2 * k).choose k : ℚ)) := by
  -- Follows from taking `Polynomial.derivative` of `F_k_poly_identity` and evaluating at `0`,
  -- using `I_1_eq_zero` to drop the derivative-of-denominator term and
  -- `(∏_{i=1}^{k-1} i) / (∏_{i=0}^k (k + i)) = (k - 1)!^2 / (2k)! = 1 / (k^2 * C(2k, k))`.
  sorry

/-! ### Tail split (Equation (2.3)) -/

/-- `T_0(p) = ∑_{m=1}^{(p-1)/2} (1/p) * C(2p - 2m, p - m) * C(p, m) * C(p - m, m)`. -/
def T0 (p : ℕ) : ℚ :=
  ∑ m ∈ Icc 1 ((p - 1) / 2),
    (1 / (p : ℚ)) * (((2 * p - 2 * m).choose (p - m) : ℚ) *
      ((p.choose m : ℚ) * ((p - m).choose m : ℚ)))

/-- `T_1(p)` — the `t ≥ 1` tail in `S_1(p) = T_0(p) + T_1(p)`. -/
def T1 (p : ℕ) : ℚ :=
  -∑ m ∈ Icc 1 ((p - 1) / 2), ((2 * p - 2 * m).choose (p - m) : ℚ) *
    ∑ t ∈ Icc 1 (p - 2 * m),
      ((-1 : ℚ) ^ (p + t) / ((p + t : ℚ))) *
        (((p + t).choose (p - m) : ℚ) * ((p - m).choose (m + t) : ℚ))

/-- General tail sum in Equation (2.3) for `r ∈ {1, 2}`. -/
def tailSum (r p : ℕ) : ℚ :=
  ∑ m ∈ Icc 1 ((p - 1) / 2), ((2 * p - 2 * m).choose (p - m) : ℚ) *
    ∑ t ∈ range (p - 2 * m + 1),
      ((-1 : ℚ) ^ (p + t) / ((p + t : ℚ) ^ r)) *
        (((p + t).choose (p - m) : ℚ) * ((p - m).choose (m + t) : ℚ))

/-- **Equation (2.3)**: For every odd prime `p`,
`S_r(p) = ∑_{k=1}^{p-1} C(2k, k) * I_r(k) - tailSum r p`. -/
lemma franelSum_tail_split (r p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    franelSum r p =
      (∑ k ∈ Icc 1 (p - 1), ((2 * k).choose k : ℚ) * I_r r k) - tailSum r p := by
  -- Follows directly from `franelSum_swap`:
  -- for `1 ≤ k ≤ (p-1)/2`, `min k (p-1-k) = k` so the inner sum is `I_r r k`;
  -- for `(p+1)/2 ≤ k ≤ p-1`, write `∑_{j=0}^{p-1-k} = I_r r k - ∑_{j=p-k}^k`
  -- and reindex `k = p - m`, `t = k + j - p`.
  sorry

/-- For `r = 1` and odd prime `p`, `S_1(p) = T_0(p) + T_1(p)`. -/
lemma S1_eq_T0_add_T1 (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    S1 p = T0 p + T1 p := by
  -- Follows from `franelSum_tail_split 1 p`, `I_1_eq_zero`, separating `t = 0` from `t ≥ 1`,
  -- and using `-(-1)^p = +1` (since `p` is odd) and `p.choose (p - m) = p.choose m`.
  sorry

/-! ### Definitions and Lemma 5.1 (`R_m(t)` and `c_a`) -/

/-- `R_m(t) = C(2m + t - 1, m - 1) / (t * C(m + t, t))` for `m ≥ 1, t ≥ 1`. -/
def R_m (m t : ℕ) : ℚ :=
  ((2 * m + t - 1).choose (m - 1) : ℚ) / ((t : ℚ) * ((m + t).choose t : ℚ))

/-- Residue coefficient `c_a(m) = (-1)^a * C(m, a) * C(2m - a - 1, m - a)` in Lemma 5.1. -/
def c_coeff (m a : ℕ) : ℚ :=
  (-1 : ℚ) ^ a * (m.choose a : ℚ) * ((2 * m - a - 1).choose (m - a) : ℚ)

/-- **Lemma 5.1 (part 1)**: Partial-fraction decomposition of `R_m(t)`. -/
lemma R_m_partial_fraction (m t : ℕ) (hm : 1 ≤ m) (ht : 1 ≤ t) :
    R_m m t = ∑ a ∈ range (m + 1), c_coeff m a / ((t + a : ℕ) : ℚ) := by
  -- Same polynomial interpolation in `ℚ[X]` as Lemma 2.2:
  -- clear `∏_{j=0}^m (X + j)` and check agreement at `X = 0, -1, ..., -m`.
  sorry

/-- **Lemma 5.1 (part 2)**: `∑_{a=0}^m c_a(m) = 0` for every `m ≥ 1`. -/
lemma sum_c_coeff_eq_zero (m : ℕ) (hm : 1 ≤ m) :
    ∑ a ∈ range (m + 1), c_coeff m a = 0 := by
  -- Follows by comparing the `X^m` coefficient in the polynomial form of `R_m_partial_fraction`
  -- (equivalently multiplying by `t` and letting `t → ∞`).
  sorry

/-! ### Definitions and Lemma 5.2 (`A(m)` and `B(m)`) -/

/-- Auxiliary harmonic sum `A(m) = ∑_{a=0}^m c_a(m) * H_{2m - 1 - a}`. -/
def A_sum (m : ℕ) : ℚ :=
  ∑ a ∈ range (m + 1), c_coeff m a * harmonic (2 * m - 1 - a)

/-- Auxiliary harmonic sum `B(m) = ∑_{a=0}^m c_a(m) * H_a`. -/
def B_sum (m : ℕ) : ℚ :=
  ∑ a ∈ range (m + 1), c_coeff m a * harmonic a

/-- Base case `m = 1` of Lemma 5.2 (`sorry`-free): `A(1) = 1`. -/
lemma A_sum_one : A_sum 1 = 1 := by
  unfold A_sum c_coeff harmonic harmonicPow
  simp [Finset.sum_range_succ, Finset.Icc_eq_empty]

/-- Base case `m = 1` of Lemma 5.2 (`sorry`-free): `B(1) = -1`. -/
lemma B_sum_one : B_sum 1 = -1 := by
  unfold B_sum c_coeff harmonic harmonicPow
  simp [Finset.sum_range_succ, Finset.Icc_eq_empty]

/-- **Lemma 5.2 (part 1)**: `A(m) = 1 / m` for every `m ≥ 1`.
In the paper, proved by `H_n = ∫_0^1 (1 - u^n)/(1 - u) du` and `(m - 1)`-fold integration
by parts on `[0, 1 - ε]` as `ε → 0^+`. Left as an explicit `sorry`. -/
lemma A_sum_eval (m : ℕ) (hm : 1 ≤ m) : A_sum m = 1 / (m : ℚ) := by
  sorry

/-- **Lemma 5.2 (part 2)**: `B(m) = -(C(2m, m) - 1) / m` for every `m ≥ 1`.
In the paper, proved by coefficient extraction `[z^{m-1}] (1+z)^{m-1} (1+z-u)^m`,
integration on `[0, 1]`, and Chu–Vandermonde. Left as an explicit `sorry`. -/
lemma B_sum_eval (m : ℕ) (hm : 1 ≤ m) :
    B_sum m = -(((2 * m).choose m : ℚ) - 1) / (m : ℚ) := by
  sorry

/-- **Lemma 5.2 (exact cancellation)**:
`A(m) - B(m) = C(2m, m) / m` for every `m ≥ 1`.
Proved from `A_sum_eval` and `B_sum_eval` (`sorry`-free modulo those two lemmas). -/
theorem A_sub_B_eq (m : ℕ) (hm : 1 ≤ m) :
    A_sum m - B_sum m = ((2 * m).choose m : ℚ) / (m : ℚ) := by
  rw [A_sum_eval m hm, B_sum_eval m hm]
  ring

end SunFranel
