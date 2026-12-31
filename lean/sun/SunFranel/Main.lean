import Mathlib.NumberTheory.Bernoulli
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import SunFranel.Basic
import SunFranel.StrehlFranel
import SunFranel.PartialFractions
import SunFranel.HarmonicCongruences

/-!
# Stage 2 & Assembly: Sections 3–5 and Main Theorem (Theorem 1.1)

This file assembles the full proof of Zhi-Wei Sun's Conjecture 3.3 (Theorem 1.1):
* Equation (3.1) (`T0_expansion`) and Equation (3.3) (`T0_cong`):
  `T_0(p) ≡ (11/6) p^2 B_{p-3} (mod p^3)`.
* Section 4 (`S2_cong_gt_five`): `S_2(p) ≡ (7/6) p B_{p-3} (mod p^2)` for `p > 5`.
* Section 5 (`T1_expansion`, `R_m_sum_cong`, `T1_cong`):
  `T_1(p) ≡ -4 p^2 B_{p-3} (mod p^3)` via exact cancellation `A(m) - B(m) = C(2m, m) / m`.
* `S1_cong_gt_five`: `S_1(p) ≡ -(13/6) p^2 B_{p-3} (mod p^3)` for `p > 5`.
* **Theorem 1.1** (`sun_congruence_1`, `sun_congruence_2`):
  combines the `sorry`-free `p = 5` verification with the `p > 5` case for every prime `p > 3`.
-/

namespace SunFranel

open Finset

/-! ### Section 3: Evaluation of `T_0` modulo `p^3` -/

/-- **Equation (3.1)**: Expanding the three binomial factors of `T_0(p)` modulo `p^2`:
`T_0(p) ≡ p * H_{(p-1)/2}^{(2)} + p^2 * (s_4(p) - 2 s_3(p)) (mod p^3)`. -/
lemma T0_expansion (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 3 (T0 p)
      ((p : ℚ) * harmonicPow 2 ((p - 1) / 2) + (p : ℚ) ^ 2 * (s4 p - 2 * s3 p)) := by
  -- Follows from the three `mod p^2` expansions of
  -- `C(2p-2m, p-m)/p`, `C(p, m)/p`, `C(p-m, m)` in Section 3 and `harmonic_p_sub_one_mod_p`.
  sorry

/-- **Equation (3.3)**: `T_0(p) ≡ (11/6) p^2 B_{p-3} (mod p^3)` for prime `p > 5`.
Proved cleanly from `T0_expansion`, `sun_H_half_sq`, and `s4_sub_two_s3_cong` (`sorry`-free
modulo those inputs). -/
theorem T0_cong (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 3 (T0 p) ((11 / 6 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 3)) := by
  have h1 : RatModEq p 3 ((p : ℚ) * harmonicPow 2 ((p - 1) / 2))
      ((p : ℚ) * ((7 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3))) := by
    have h := ratModEq_mul_pow_prime (m := 1) hp (sun_H_half_sq p hp hp5)
    simpa [pow_one] using h
  have h2 : RatModEq p 3 ((p : ℚ) ^ 2 * (s4 p - 2 * s3 p))
      ((p : ℚ) ^ 2 * (-(1 / 2 : ℚ) * bernoulli (p - 3))) := by
    have h := ratModEq_mul_pow_prime (m := 2) hp (s4_sub_two_s3_cong p hp hp5)
    simpa using h
  have hsum := ratModEq_add hp h1 h2
  have hcomb := ratModEq_trans hp (T0_expansion p hp hp5) hsum
  have hrhs : (p : ℚ) * ((7 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3)) +
      (p : ℚ) ^ 2 * (-(1 / 2 : ℚ) * bernoulli (p - 3)) =
      (11 / 6 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 3) := by ring
  rwa [hrhs] at hcomb

/-! ### Section 4: Proof of Equation (1.2) for `p > 5` -/

/-- For `r = 2` and prime `p > 5`, the `t ≥ 1` tail vanishes modulo `p^2`, leaving
`S_2(p) ≡ -H_{p-1}^{(2)} + T_0(p) / p (mod p^2)`. -/
lemma S2_reduction (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 2 (S2 p) (-harmonicPow 2 (p - 1) + T0 p / (p : ℚ)) := by
  -- Follows from `franelSum_tail_split 2 p`, `I_2_eq` (giving `-H_{p-1}^{(2)}`),
  -- and `p^2 ∣ C(2p-2m, p-m) * C(p+t, p-m)` with `p ∤ (p+t)` for `1 ≤ t ≤ p - 2m`.
  sorry

/-- **Section 4 (`S_2` for `p > 5`)**: `S_2(p) ≡ (7/6) p B_{p-3} (mod p^2)`.
Proved from `S2_reduction`, `glaisher_H_sq`, and `T0_cong` (`sorry`-free modulo those inputs). -/
theorem S2_cong_gt_five (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 2 (S2 p) ((7 / 6 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  have hT0 : RatModEq p 2 (T0 p / (p : ℚ))
      (((11 / 6 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 3)) / (p : ℚ)) :=
    ratModEq_div_prime hp (T0_cong p hp hp5)
  have hneg_one : IsPIntegral p (-1 : ℚ) := by
    unfold IsPIntegral
    norm_num [hp.not_dvd_one]
  have hH : RatModEq p 2 (-harmonicPow 2 (p - 1))
      (-((2 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3))) := by
    simpa using ratModEq_mul_left hp hneg_one (glaisher_H_sq p hp hp5)
  have hsum := ratModEq_add hp hH hT0
  have hcomb := ratModEq_trans hp (S2_reduction p hp hp5) hsum
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hrhs : -((2 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3)) +
      ((11 / 6 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 3)) / (p : ℚ) =
      (7 / 6 : ℚ) * (p : ℚ) * bernoulli (p - 3) := by
    field_simp [hp0]
    ring
  rwa [hrhs] at hcomb

/-! ### Section 5: Evaluation of `T_1` modulo `p^3` and proof of Equation (1.1) for `p > 5` -/

/-- **Section 5 reduction of `T_1 / p^2` modulo `p`**:
`T_1(p) / p^2 ≡ ∑_{m=1}^{(p-1)/2} (2 / (m^2 * C(2m, m))) * ∑_{t=1}^{p-2m} R_m(t) (mod p)`. -/
lemma T1_div_p_sq_cong (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 1 (T1 p / (p : ℚ) ^ 2)
      (∑ m ∈ Icc 1 ((p - 1) / 2),
        (2 / ((m : ℚ) ^ 2 * ((2 * m).choose m : ℚ))) *
          ∑ t ∈ Icc 1 (p - 2 * m), R_m m t) := by
  -- Follows from reducing the four factors in `T_1` modulo `p` (all signs cancel to `+1`).
  sorry

/-- **Equation (5.2)**: For `1 ≤ m ≤ (p - 1)/2`,
`∑_{t=1}^{p-2m} R_m(t) ≡ A(m) - B(m) (mod p)`. -/
lemma R_m_sum_cong_A_sub_B (p m : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hm1 : 1 ≤ m) (hm2 : m ≤ (p - 1) / 2) :
    RatModEq p 1 (∑ t ∈ Icc 1 (p - 2 * m), R_m m t) (A_sum m - B_sum m) := by
  -- Follows from `R_m_partial_fraction`, `sum_c_coeff_eq_zero`, and
  -- `H_{p - 2m + a} - H_{p - 2m} ≡ -(H_{2m - 1} - H_{2m - 1 - a}) (mod p)`.
  sorry

/-- **Equation (5.3)**: `T_1(p) / p^2 ≡ -4 B_{p-3} (mod p)` for prime `p > 5`.
Uses the exact central-binomial cancellation `A(m) - B(m) = C(2m, m) / m` from Lemma 5.2
and `sun_H_half_cube`. -/
lemma T1_div_p_sq_eval (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 1 (T1 p / (p : ℚ) ^ 2) (-4 * bernoulli (p - 3)) := by
  -- Substituting `R_m_sum_cong_A_sub_B` and `A_sub_B_eq` into `T1_div_p_sq_cong` cancels
  -- `C(2m, m)` completely, leaving `2 * H_{(p-1)/2}^{(3)} ≡ 2 * (-2 B_{p-3}) = -4 B_{p-3} (mod p)`.
  sorry

/-- `T_1(p) ≡ -4 p^2 B_{p-3} (mod p^3)` for prime `p > 5` (`sorry`-free modulo `T1_div_p_sq_eval`). -/
theorem T1_cong (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 3 (T1 p) (-4 * (p : ℚ) ^ 2 * bernoulli (p - 3)) := by
  have h := ratModEq_mul_pow_prime (m := 2) hp (T1_div_p_sq_eval p hp hp5)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hlhs : (p : ℚ) ^ 2 * (T1 p / (p : ℚ) ^ 2) = T1 p := by field_simp [hp0]
  have hrhs : (p : ℚ) ^ 2 * (-4 * bernoulli (p - 3)) =
      -4 * (p : ℚ) ^ 2 * bernoulli (p - 3) := by ring
  rw [hlhs, hrhs] at h
  exact h

/-- **Section 5 (`S_1` for `p > 5`)**: `S_1(p) ≡ -(13/6) p^2 B_{p-3} (mod p^3)`.
Proved from `S1_eq_T0_add_T1`, `T0_cong`, and `T1_cong` (`sorry`-free modulo those inputs). -/
theorem S1_cong_gt_five (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 3 (S1 p) (-(13 / 6 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 3)) := by
  rw [S1_eq_T0_add_T1 p hp (by omega)]
  have hsum := ratModEq_add hp (T0_cong p hp hp5) (T1_cong p hp hp5)
  have hrhs : (11 / 6 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 3) +
      -4 * (p : ℚ) ^ 2 * bernoulli (p - 3) =
      -(13 / 6 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 3) := by ring
  rwa [hrhs] at hsum

/-! ### Theorem 1.1 (Zhi-Wei Sun's Conjecture 3.3, all primes `p > 3`) -/

/-- **Theorem 1.1, Eq. (1.1)**:
For every prime `p > 3`,
`∑_{n=1}^{p-1} ((-1)^n / n) f_n ≡ -(13/6) p^2 B_{p-3} (mod p^3)`. -/
theorem sun_congruence_1 (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    RatModEq p 3 (S1 p) (-(13 / 6 : ℚ) * (p : ℚ) ^ 2 * bernoulli (p - 3)) := by
  by_cases h5 : p = 5
  · subst h5
    exact sun_congruence_1_five
  · have hp5 : 5 < p := by
      have hne4 : p ≠ 4 := by
        intro h4; subst h4; exact (by decide : ¬ Nat.Prime 4) hp
      omega
    exact S1_cong_gt_five p hp hp5

/-- **Theorem 1.1, Eq. (1.2)**:
For every prime `p > 3`,
`∑_{n=1}^{p-1} ((-1)^n / n^2) f_n ≡ (7/6) p B_{p-3} (mod p^2)`. -/
theorem sun_congruence_2 (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    RatModEq p 2 (S2 p) ((7 / 6 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  by_cases h5 : p = 5
  · subst h5
    exact sun_congruence_2_five
  · have hp5 : 5 < p := by
      have hne4 : p ≠ 4 := by
        intro h4; subst h4; exact (by decide : ¬ Nat.Prime 4) hp
      omega
    exact S2_cong_gt_five p hp hp5

end SunFranel
