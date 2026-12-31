import Mathlib.NumberTheory.Bernoulli
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Factorial
import SunFranel.Basic
import SunFranel.StrehlFranel
import SunFranel.PartialFractions
import SunFranel.HarmonicCongruences

/-!
# Stage 2 & Assembly: Sections 3–5 and Main Theorem (Theorem 1.1)

Category C `sorry`s eliminated in this file (5/5):
* `T0_expansion` — Eq. (3.1) via exact factorial simplification and `prod_one_add_mul_p_mod_p_sq`
* `S2_reduction` — Section 4 reduction from `franelSum_tail_split`, `I_2_eq`, and `p^2`-divisibility
* `T1_div_p_sq_cong` — Section 5 mod-`p` reduction of the four factors in `T_1 / p^2`
* `R_m_sum_cong_A_sub_B` — Eq. (5.2) via `R_m_partial_fraction` and `harmonic_reflect_mod_p`
* `T1_div_p_sq_eval` — Eq. (5.3) via exact `C(2m, m)` cancellation (`A_sub_B_eq`) and `sun_H_half_cube`

This file is now `sorry`-free (modulo the 4 Category A congruences in `HarmonicCongruences.lean`
and the 2 Category B evaluations in `PartialFractions.lean`).
-/

namespace SunFranel

open Finset

/-! ### Helper lemmas for `p`-adic expansions and factorial products -/

/-- `(∏ r ∈ Icc (a + 1) b, (r : ℚ)) * a! = b!` for `a ≤ b`. -/
lemma prod_Icc_mul_factorial {a b : ℕ} (hab : a ≤ b) :
    (∏ r ∈ Icc (a + 1) b, (r : ℚ)) * (a.factorial : ℚ) = (b.factorial : ℚ) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ n ih =>
    by_cases h : a = n + 1
    · subst h
      have hemp : Icc (n + 2) (n + 1) = ∅ := Icc_eq_empty (by omega)
      simp [hemp]
    · have han : a ≤ n := by omega
      have hIcc : Icc (a + 1) (n + 1) = insert (n + 1) (Icc (a + 1) n) := by
        ext r; simp only [mem_Icc, mem_insert]; omega
      have hnot : (n + 1) ∉ Icc (a + 1) n := by simp
      rw [hIcc, prod_insert hnot, mul_assoc, ih han, Nat.factorial_succ]
      push_cast
      ring

/-- `(∏ r ∈ Icc a b, ((p - r : ℕ) : ℚ)) * (p - b - 1)! = (p - a)!` for `1 ≤ a`, `b < p`. -/
lemma prod_Icc_sub_mul_factorial {p a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 1) (hb : b < p) :
    (∏ r ∈ Icc a b, ((p - r : ℕ) : ℚ)) * ((p - b - 1).factorial : ℚ) =
      ((p - a).factorial : ℚ) := by
  have hreindex :
      ∏ r ∈ Icc a b, ((p - r : ℕ) : ℚ) = ∏ j ∈ Icc (p - b) (p - a), (j : ℚ) := by
    refine prod_nbij' (fun r => p - r) (fun j => p - j) ?_ ?_ ?_ ?_ ?_
    · intro r hr; simp only [mem_Icc] at hr ⊢; omega
    · intro j hj; simp only [mem_Icc] at hj ⊢; omega
    · intro r hr; simp only [mem_Icc] at hr; omega
    · intro j hj; simp only [mem_Icc] at hj; omega
    · intro r _; rfl
  rw [hreindex]
  have h1 : p - b = (p - b - 1) + 1 := by omega
  rw [h1]
  exact prod_Icc_mul_factorial (by omega)

/-- `(∏ r ∈ Icc 1 k, ((p + r : ℕ) : ℚ)) * p! = (p + k)!`. -/
lemma prod_Icc_add_mul_factorial (p k : ℕ) :
    (∏ r ∈ Icc 1 k, ((p + r : ℕ) : ℚ)) * (p.factorial : ℚ) = ((p + k).factorial : ℚ) := by
  have hreindex :
      ∏ r ∈ Icc 1 k, ((p + r : ℕ) : ℚ) = ∏ j ∈ Icc (p + 1) (p + k), (j : ℚ) := by
    refine prod_nbij' (fun r => p + r) (fun j => j - p) ?_ ?_ ?_ ?_ ?_
    · intro r hr; simp only [mem_Icc] at hr ⊢; omega
    · intro j hj; simp only [mem_Icc] at hj ⊢; omega
    · intro r _; omega
    · intro j hj; simp only [mem_Icc] at hj; omega
    · intro r _; rfl
  rw [hreindex]
  exact prod_Icc_mul_factorial (by omega)

/-- First-order `p`-adic expansion: `∏ (1 + p * f i) ≡ 1 + p * ∑ f i (mod p^2)`. -/
lemma prod_one_add_mul_p_mod_p_sq {p : ℕ} (hp : p.Prime) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, IsPIntegral p (f i)) :
    RatModEq p 2 (∏ i ∈ s, (1 + (p : ℚ) * f i)) (1 + (p : ℚ) * ∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty, mul_zero, add_zero]
    exact ratModEq_refl p 2 hp 1
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have hfa : IsPIntegral p (f a) := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, IsPIntegral p (f i) := fun i hi => hf i (mem_insert_of_mem hi)
    have ih' := ih hfs
    have hfac_a : IsPIntegral p (1 + (p : ℚ) * f a) :=
      isPIntegral_add hp (isPIntegral_natCast hp 1)
        (isPIntegral_mul hp (isPIntegral_natCast hp p) hfa)
    have hstep1 : RatModEq p 2
        ((1 + (p : ℚ) * f a) * ∏ i ∈ s, (1 + (p : ℚ) * f i))
        ((1 + (p : ℚ) * f a) * (1 + (p : ℚ) * ∑ i ∈ s, f i)) :=
      ratModEq_mul_left hp hfac_a ih'
    have hsum_int : IsPIntegral p (∑ i ∈ s, f i) := isPIntegral_sum hp s f hfs
    have hstep2 : RatModEq p 2
        ((1 + (p : ℚ) * f a) * (1 + (p : ℚ) * ∑ i ∈ s, f i))
        (1 + (p : ℚ) * (f a + ∑ i ∈ s, f i)) := by
      rw [ratModEq_iff_exists_pIntegral hp]
      refine ⟨f a * ∑ i ∈ s, f i, isPIntegral_mul hp hfa hsum_int, ?_⟩
      ring
    exact ratModEq_trans hp hstep1 hstep2

/-- Multiplicativity of `RatModEq` over a finite product of `p`-integral terms. -/
lemma ratModEq_prod {p k : ℕ} (hp : p.Prime) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, IsPIntegral p (f i))
    (hg : ∀ i ∈ s, IsPIntegral p (g i))
    (hfg : ∀ i ∈ s, RatModEq p k (f i) (g i)) :
    RatModEq p k (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact ratModEq_refl p k hp 1
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have hfs : ∀ i ∈ s, IsPIntegral p (f i) := fun i hi => hf i (mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, IsPIntegral p (g i) := fun i hi => hg i (mem_insert_of_mem hi)
    exact ratModEq_mul hp (hf a (mem_insert_self a s)) (isPIntegral_prod hp s g hgs)
      (hfg a (mem_insert_self a s)) (ih hfs hgs fun i hi => hfg i (mem_insert_of_mem hi))

/-- Canceling a `p`-unit factor from a `RatModEq` congruence. -/
lemma ratModEq_div_of_mul {p k : ℕ} (hp : p.Prime) {a b b' c : ℚ}
    (ha : IsPIntegral p a) (hinv : IsPIntegral p (1 / b')) (hb'0 : b' ≠ 0)
    (hab : RatModEq p k (a * b) c) (hbb' : RatModEq p k b b') :
    RatModEq p k a (c / b') := by
  have h1 : RatModEq p k (a * b') (a * b) :=
    ratModEq_mul_left hp ha (ratModEq_symm hbb')
  have h2 : RatModEq p k (a * b') c := ratModEq_trans hp h1 hab
  have h3 := ratModEq_mul_left hp hinv h2
  have hlhs : (1 / b') * (a * b') = a := by field_simp [hb'0]
  have hrhs : (1 / b') * c = c / b' := by ring
  rwa [hlhs, hrhs] at h3

lemma not_dvd_factorial_of_lt {p n : ℕ} (hp : p.Prime) (hn : n < p) :
    ¬ (p ∣ n.factorial) :=
  mt hp.dvd_factorial.mp (by omega)

lemma not_dvd_choose_of_lt {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) (hn : n < p) :
    ¬ (p ∣ n.choose k) := by
  intro hdvd
  apply not_dvd_factorial_of_lt hp hn
  rw [← Nat.choose_mul_factorial_mul_factorial hkn]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _

lemma prime_dvd_choose_two_p_sub {p m : ℕ} (hp : p.Prime) (hm1 : 1 ≤ m) (hm2 : m ≤ (p - 1) / 2) :
    p ∣ (2 * p - 2 * m).choose (p - m) := by
  have hle : p - m ≤ 2 * p - 2 * m := by omega
  have hfac := Nat.choose_mul_factorial_mul_factorial hle
  have hsub : 2 * p - 2 * m - (p - m) = p - m := by omega
  rw [hsub] at hfac
  have hdvd_rhs : p ∣ (2 * p - 2 * m).factorial := hp.dvd_factorial.mpr (by omega)
  rw [← hfac] at hdvd_rhs
  have hnd : ¬ (p ∣ (p - m).factorial) := not_dvd_factorial_of_lt hp (by omega)
  rcases hp.dvd_mul.mp hdvd_rhs with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h11 | h12
    · exact h11
    · exact absurd h12 hnd
  · exact absurd h2 hnd

lemma prime_dvd_choose_p_add {p m t : ℕ} (hp : p.Prime) (hm1 : 1 ≤ m) (hm2 : m ≤ (p - 1) / 2)
    (ht1 : 1 ≤ t) (ht2 : t ≤ p - 2 * m) :
    p ∣ (p + t).choose (p - m) := by
  have hle : p - m ≤ p + t := by omega
  have hfac := Nat.choose_mul_factorial_mul_factorial hle
  have hsub : p + t - (p - m) = m + t := by omega
  rw [hsub] at hfac
  have hdvd_rhs : p ∣ (p + t).factorial := hp.dvd_factorial.mpr (by omega)
  rw [← hfac] at hdvd_rhs
  have hnd1 : ¬ (p ∣ (p - m).factorial) := not_dvd_factorial_of_lt hp (by omega)
  have hnd2 : ¬ (p ∣ (m + t).factorial) := not_dvd_factorial_of_lt hp (by omega)
  rcases hp.dvd_mul.mp hdvd_rhs with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h11 | h12
    · exact h11
    · exact absurd h12 hnd1
  · exact absurd h2 hnd2

lemma prod_Icc_sub_mod_p {p a b : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hb : b < p) :
    RatModEq p 1 (∏ r ∈ Icc a b, ((p - r : ℕ) : ℚ))
      ((-1 : ℚ) ^ (Icc a b).card * ∏ r ∈ Icc a b, (r : ℚ)) := by
  have hrhs : (-1 : ℚ) ^ (Icc a b).card * ∏ r ∈ Icc a b, (r : ℚ) =
      ∏ r ∈ Icc a b, (-(r : ℚ)) := by
    rw [← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun r _ => by ring
  rw [hrhs]
  refine ratModEq_prod hp (Icc a b) _ _
    (fun r _ => isPIntegral_natCast hp (p - r))
    (fun r _ => isPIntegral_neg (isPIntegral_natCast hp r))
    fun r hr => ?_
  have hr_le : r ≤ p := by have := (mem_Icc.mp hr).2; omega
  rw [ratModEq_iff_exists_pIntegral hp]
  refine ⟨1, isPIntegral_natCast hp 1, ?_⟩
  rw [Nat.cast_sub hr_le]
  ring

lemma prod_Icc_add_mod_p {p k : ℕ} (hp : p.Prime) :
    RatModEq p 1 (∏ r ∈ Icc 1 k, ((p + r : ℕ) : ℚ)) (k.factorial : ℚ) := by
  have hfac : (k.factorial : ℚ) = ∏ r ∈ Icc 1 k, (r : ℚ) := by
    have h := prod_Icc_mul_factorial (a := 0) (b := k) (Nat.zero_le k)
    simpa using h.symm
  rw [hfac]
  refine ratModEq_prod hp (Icc 1 k) _ _
    (fun r _ => isPIntegral_natCast hp (p + r))
    (fun r _ => isPIntegral_natCast hp r)
    fun r _ => ?_
  rw [ratModEq_iff_exists_pIntegral hp]
  refine ⟨1, isPIntegral_natCast hp 1, ?_⟩
  push_cast
  ring

/-! ### Section 3: Evaluation of `T_0` modulo `p^3` -/

/-- **Equation (3.1)**: Expanding the binomial product in `T_0(p)` modulo `p^3`:
`T_0(p) ≡ p * H_{(p-1)/2}^{(2)} + p^2 * (s_4(p) - 2 s_3(p)) (mod p^3)` (`sorry`-free). -/
lemma T0_expansion (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 3 (T0 p)
      ((p : ℚ) * harmonicPow 2 ((p - 1) / 2) + (p : ℚ) ^ 2 * (s4 p - 2 * s3 p)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  -- Rewrite the RHS as a single sum over `m ∈ Icc 1 ((p - 1) / 2)`
  have hrhs_eq :
      (p : ℚ) * harmonicPow 2 ((p - 1) / 2) + (p : ℚ) ^ 2 * (s4 p - 2 * s3 p) =
      ∑ m ∈ Icc 1 ((p - 1) / 2),
        (p : ℚ) * ((1 / (m : ℚ) ^ 2) *
          (1 + (p : ℚ) * (harmonic (2 * m - 1) - 2 * harmonic (m - 1)))) := by
    unfold harmonicPow s4 s3
    rw [mul_sum, mul_sub, mul_sum, ← mul_assoc, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    ring
  rw [hrhs_eq]
  unfold T0
  refine ratModEq_sum hp (Icc 1 ((p - 1) / 2)) _ _ fun m hm => ?_
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  have hm2 : m ≤ (p - 1) / 2 := (mem_Icc.mp hm).2
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hnd_m : ¬ (p ∣ m) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  -- Exact factorial simplification of the `m`-th summand of `T_0`:
  -- `(1/p) * C(2p-2m, p-m) * C(p, m) * C(p-m, m)`
  -- `= p * (1/m^2) * (∏_{r=1}^{m-1} (1 - p/r))^2 * (∏_{r=1}^{p-2m} (1 + p/r))`
  have hexact :
      (1 / (p : ℚ)) * (((2 * p - 2 * m).choose (p - m) : ℚ) *
        ((p.choose m : ℚ) * ((p - m).choose m : ℚ))) =
      (p : ℚ) * ((1 / (m : ℚ) ^ 2) *
        ((∏ r ∈ Icc 1 (m - 1), (1 + (p : ℚ) * (-(1 / (r : ℚ))))) ^ 2 *
          ∏ r ∈ Icc 1 (p - 2 * m), (1 + (p : ℚ) * (1 / (r : ℚ))))) := by
    -- Express the two products via factorials
    have hP1 :
        (∏ r ∈ Icc 1 (m - 1), (1 + (p : ℚ) * (-(1 / (r : ℚ))))) ^ 2 *
          (((m - 1).factorial : ℚ) * ((p - m).factorial : ℚ)) ^ 2 =
        (((p - 1).factorial : ℚ)) ^ 2 := by
      have hterm1 :
          ∏ r ∈ Icc 1 (m - 1), (1 + (p : ℚ) * (-(1 / (r : ℚ)))) =
          (-1 : ℚ) ^ (m - 1) *
            (∏ r ∈ Icc 1 (m - 1), ((p - r : ℕ) : ℚ)) /
            (∏ r ∈ Icc 1 (m - 1), (r : ℚ)) := by
        have hcard : (Icc 1 (m - 1)).card = m - 1 := by simp [Nat.card_Icc]
        rw [show (-1 : ℚ) ^ (m - 1) = ∏ _x ∈ Icc 1 (m - 1), (-1 : ℚ) by rw [prod_const, hcard],
          ← prod_mul_distrib, ← prod_div_distrib]
        refine prod_congr rfl fun r hr => ?_
        have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
        have hrp : r ≤ p := by have := (mem_Icc.mp hr).2; omega
        have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
        rw [Nat.cast_sub hrp]
        field_simp [hr0]
        ring
      have hfac_m1 : (∏ r ∈ Icc 1 (m - 1), (r : ℚ)) = ((m - 1).factorial : ℚ) := by
        have h := prod_Icc_mul_factorial (a := 0) (b := m - 1) (Nat.zero_le _)
        simpa using h
      have hsub_fac := prod_Icc_sub_mul_factorial (p := p) (a := 1) (b := m - 1)
        (le_refl 1) (by omega) (by omega)
      have hpm_eq : p - (m - 1) - 1 = p - m := by omega
      rw [hpm_eq] at hsub_fac
      have hm1_fac0 : ((m - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      rw [hterm1, hfac_m1]
      have hsq : ((-1 : ℚ) ^ (m - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc
        ((-1 : ℚ) ^ (m - 1) * (∏ r ∈ Icc 1 (m - 1), ((p - r : ℕ) : ℚ)) /
            ((m - 1).factorial : ℚ)) ^ 2 *
          (((m - 1).factorial : ℚ) * ((p - m).factorial : ℚ)) ^ 2
            = ((-1 : ℚ) ^ (m - 1)) ^ 2 *
                ((∏ r ∈ Icc 1 (m - 1), ((p - r : ℕ) : ℚ)) * ((p - m).factorial : ℚ)) ^ 2 := by
              field_simp [hm1_fac0]
        _ = 1 * ((p - 1).factorial : ℚ) ^ 2 := by rw [hsq, hsub_fac]
        _ = ((p - 1).factorial : ℚ) ^ 2 := one_mul _
    have hP2 :
        (∏ r ∈ Icc 1 (p - 2 * m), (1 + (p : ℚ) * (1 / (r : ℚ)))) *
          (((p - 2 * m).factorial : ℚ) * (p.factorial : ℚ)) =
        ((2 * p - 2 * m).factorial : ℚ) := by
      have hterm2 :
          ∏ r ∈ Icc 1 (p - 2 * m), (1 + (p : ℚ) * (1 / (r : ℚ))) =
          (∏ r ∈ Icc 1 (p - 2 * m), ((p + r : ℕ) : ℚ)) /
            (∏ r ∈ Icc 1 (p - 2 * m), (r : ℚ)) := by
        rw [← prod_div_distrib]
        refine prod_congr rfl fun r hr => ?_
        have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
        have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
        push_cast
        field_simp [hr0]
        ring
      have hfac_d : (∏ r ∈ Icc 1 (p - 2 * m), (r : ℚ)) = ((p - 2 * m).factorial : ℚ) := by
        have h := prod_Icc_mul_factorial (a := 0) (b := p - 2 * m) (Nat.zero_le _)
        simpa using h
      have hadd := prod_Icc_add_mul_factorial p (p - 2 * m)
      have h2p : p + (p - 2 * m) = 2 * p - 2 * m := by omega
      rw [h2p] at hadd
      have hd0 : ((p - 2 * m).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      rw [hterm2, hfac_d]
      calc
        ((∏ r ∈ Icc 1 (p - 2 * m), ((p + r : ℕ) : ℚ)) / ((p - 2 * m).factorial : ℚ)) *
            (((p - 2 * m).factorial : ℚ) * (p.factorial : ℚ))
            = (∏ r ∈ Icc 1 (p - 2 * m), ((p + r : ℕ) : ℚ)) * (p.factorial : ℚ) := by
              field_simp [hd0]
        _ = ((2 * p - 2 * m).factorial : ℚ) := hadd
    -- Combine with the three binomial factorial identities
    have hc1 : ((2 * p - 2 * m).choose (p - m) : ℚ) *
        (((p - m).factorial : ℚ) * ((p - m).factorial : ℚ)) =
        ((2 * p - 2 * m).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * p - 2 * m) (k := p - m) (by omega)
      have hs : 2 * p - 2 * m - (p - m) = p - m := by omega
      rw [hs] at h
      exact_mod_cast (by linarith : (2 * p - 2 * m).choose (p - m) *
        ((p - m).factorial * (p - m).factorial) = (2 * p - 2 * m).factorial)
    have hc2 : (p.choose m : ℚ) * ((m.factorial : ℚ) * ((p - m).factorial : ℚ)) =
        (p.factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (n := p) (k := m) (by omega)
      exact_mod_cast (by linarith : p.choose m * (m.factorial * (p - m).factorial) = p.factorial)
    have hc3 : ((p - m).choose m : ℚ) * ((m.factorial : ℚ) * ((p - 2 * m).factorial : ℚ)) =
        ((p - m).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (n := p - m) (k := m) (by omega)
      have hs : p - m - m = p - 2 * m := by omega
      rw [hs] at h
      exact_mod_cast (by linarith : (p - m).choose m *
        (m.factorial * (p - 2 * m).factorial) = (p - m).factorial)
    have hm_fac : (m.factorial : ℚ) = (m : ℚ) * ((m - 1).factorial : ℚ) := by
      have h : m = (m - 1) + 1 := by omega
      have hcast : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by exact_mod_cast h.symm
      conv_lhs => rw [h, Nat.factorial_succ]
      push_cast
      rw [hcast]
    have hp_fac : (p.factorial : ℚ) = (p : ℚ) * ((p - 1).factorial : ℚ) := by
      have h : p = (p - 1) + 1 := by omega
      have hcast : ((p - 1 : ℕ) : ℚ) + 1 = (p : ℚ) := by exact_mod_cast h.symm
      conv_lhs => rw [h, Nat.factorial_succ]
      push_cast
      rw [hcast]
    have hpm_f0 : ((p - m).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hm_f0 : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hm1_f0 : ((m - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hd_f0 : ((p - 2 * m).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hp_f0 : (p.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    -- Clear denominators on both sides and compare
    have hL : ((2 * p - 2 * m).choose (p - m) : ℚ) =
        ((2 * p - 2 * m).factorial : ℚ) / (((p - m).factorial : ℚ) ^ 2) := by
      field_simp [hpm_f0]; linear_combination hc1
    have hC2 : (p.choose m : ℚ) =
        (p.factorial : ℚ) / ((m.factorial : ℚ) * ((p - m).factorial : ℚ)) := by
      field_simp [hm_f0, hpm_f0]; linear_combination hc2
    have hC3 : ((p - m).choose m : ℚ) =
        ((p - m).factorial : ℚ) / ((m.factorial : ℚ) * ((p - 2 * m).factorial : ℚ)) := by
      field_simp [hm_f0, hd_f0]; linear_combination hc3
    have hQ1 : (∏ r ∈ Icc 1 (m - 1), (1 + (p : ℚ) * (-(1 / (r : ℚ))))) ^ 2 =
        (((p - 1).factorial : ℚ) ^ 2) / ((((m - 1).factorial : ℚ) * ((p - m).factorial : ℚ)) ^ 2) := by
      rw [eq_div_iff (by positivity : ((((m - 1).factorial : ℚ) * ((p - m).factorial : ℚ)) ^ 2) ≠ 0)]
      linear_combination hP1
    have hQ2 : (∏ r ∈ Icc 1 (p - 2 * m), (1 + (p : ℚ) * (1 / (r : ℚ)))) =
        ((2 * p - 2 * m).factorial : ℚ) / (((p - 2 * m).factorial : ℚ) * (p.factorial : ℚ)) := by
      rw [eq_div_iff (by positivity : (((p - 2 * m).factorial : ℚ) * (p.factorial : ℚ)) ≠ 0)]
      linear_combination hP2
    rw [hL, hC2, hC3, hQ1, hQ2, hm_fac, hp_fac]
    field_simp [hp0, hm0, hm1_f0, hpm_f0, hd_f0]
  rw [hexact]
  -- Now expand the two products modulo `p^2` and multiply by `p / m^2`
  have hf1 : ∀ r ∈ Icc 1 (m - 1), IsPIntegral p (-(1 / (r : ℚ))) := fun r hr => by
    have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
    have hrp : r < p := by have := (mem_Icc.mp hr).2; omega
    have hnd : ¬ (p ∣ r) := Nat.not_dvd_of_pos_of_lt (by omega) hrp
    simpa [one_div] using isPIntegral_neg (isPIntegral_inv_nat hp hnd)
  have hf2 : ∀ r ∈ Icc 1 (p - 2 * m), IsPIntegral p (1 / (r : ℚ)) := fun r hr => by
    have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
    have hrp : r < p := by have := (mem_Icc.mp hr).2; omega
    have hnd : ¬ (p ∣ r) := Nat.not_dvd_of_pos_of_lt (by omega) hrp
    simpa [one_div] using isPIntegral_inv_nat hp hnd
  have hprod1 := prod_one_add_mul_p_mod_p_sq hp (Icc 1 (m - 1)) _ hf1
  have hsum1 : ∑ r ∈ Icc 1 (m - 1), -(1 / (r : ℚ)) = -harmonic (m - 1) := by
    unfold harmonic harmonicPow
    rw [sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun r _ => by simp [pow_one]
  rw [hsum1] at hprod1
  have hprod2 := prod_one_add_mul_p_mod_p_sq hp (Icc 1 (p - 2 * m)) _ hf2
  have hsum2 : ∑ r ∈ Icc 1 (p - 2 * m), (1 / (r : ℚ)) = harmonic (p - 2 * m) := by
    unfold harmonic harmonicPow
    refine sum_congr rfl fun r _ => by simp [pow_one]
  rw [hsum2] at hprod2
  -- Square `hprod1`: `(1 - p H_{m-1})^2 ≡ 1 - 2 p H_{m-1} (mod p^2)`
  have hP1_int : IsPIntegral p (∏ r ∈ Icc 1 (m - 1), (1 + (p : ℚ) * (-(1 / (r : ℚ))))) :=
    isPIntegral_prod hp _ _ fun r hr =>
      isPIntegral_add hp (isPIntegral_natCast hp 1)
        (isPIntegral_mul hp (isPIntegral_natCast hp p) (hf1 r hr))
  have hH_m1_int : IsPIntegral p (harmonic (m - 1)) := isPIntegral_harmonic hp (by omega)
  have hH_2m1_int : IsPIntegral p (harmonic (2 * m - 1)) := isPIntegral_harmonic hp (by omega)
  have hH_p2m_int : IsPIntegral p (harmonic (p - 2 * m)) := isPIntegral_harmonic hp (by omega)
  have hlin1_int : IsPIntegral p (1 + (p : ℚ) * -harmonic (m - 1)) :=
    isPIntegral_add hp (isPIntegral_natCast hp 1)
      (isPIntegral_mul hp (isPIntegral_natCast hp p) (isPIntegral_neg hH_m1_int))
  have hprod1_sq : RatModEq p 2
      ((∏ r ∈ Icc 1 (m - 1), (1 + (p : ℚ) * (-(1 / (r : ℚ))))) ^ 2)
      (1 + (p : ℚ) * (-2 * harmonic (m - 1))) := by
    have hsq1 := ratModEq_mul hp hP1_int hlin1_int hprod1 hprod1
    have hsq2 : RatModEq p 2
        ((1 + (p : ℚ) * -harmonic (m - 1)) * (1 + (p : ℚ) * -harmonic (m - 1)))
        (1 + (p : ℚ) * (-2 * harmonic (m - 1))) := by
      rw [ratModEq_iff_exists_pIntegral hp]
      refine ⟨harmonic (m - 1) ^ 2, isPIntegral_pow hp hH_m1_int 2, ?_⟩
      ring
    simpa [sq] using ratModEq_trans hp hsq1 hsq2
  -- Use `harmonic_reflect_mod_p`: `H_{p - 2m} ≡ H_{2m - 1} (mod p)` ⇒ `p H_{p - 2m} ≡ p H_{2m - 1} (mod p^2)`
  have href := harmonic_reflect_mod_p p (2 * m) hp (by omega) (by omega) (by omega)
  have hprod2' : RatModEq p 2
      (∏ r ∈ Icc 1 (p - 2 * m), (1 + (p : ℚ) * (1 / (r : ℚ))))
      (1 + (p : ℚ) * harmonic (2 * m - 1)) := by
    have hp_ref := ratModEq_mul_pow_prime (m := 1) hp href
    simp only [pow_one] at hp_ref
    have hadd_ref := ratModEq_add hp (ratModEq_refl p 2 hp 1) hp_ref
    exact ratModEq_trans hp hprod2 hadd_ref
  -- Multiply the two `mod p^2` expansions
  have hP1_sq_int : IsPIntegral p ((∏ r ∈ Icc 1 (m - 1), (1 + (p : ℚ) * (-(1 / (r : ℚ))))) ^ 2) :=
    isPIntegral_pow hp hP1_int 2
  have hlin2_int : IsPIntegral p (1 + (p : ℚ) * harmonic (2 * m - 1)) :=
    isPIntegral_add hp (isPIntegral_natCast hp 1)
      (isPIntegral_mul hp (isPIntegral_natCast hp p) hH_2m1_int)
  have hmul12 := ratModEq_mul hp hP1_sq_int hlin2_int hprod1_sq hprod2'
  have hcross : RatModEq p 2
      ((1 + (p : ℚ) * (-2 * harmonic (m - 1))) * (1 + (p : ℚ) * harmonic (2 * m - 1)))
      (1 + (p : ℚ) * (harmonic (2 * m - 1) - 2 * harmonic (m - 1))) := by
    rw [ratModEq_iff_exists_pIntegral hp]
    refine ⟨-2 * harmonic (m - 1) * harmonic (2 * m - 1),
      isPIntegral_mul hp (isPIntegral_mul hp (isPIntegral_intCast hp (-2)) hH_m1_int) hH_2m1_int,
      ?_⟩
    ring
  have hinner := ratModEq_trans hp hmul12 hcross
  have hinv_msq : IsPIntegral p (1 / (m : ℚ) ^ 2) := by
    have hinv_m : IsPIntegral p (1 / (m : ℚ)) := by
      simpa [one_div] using isPIntegral_inv_nat hp hnd_m
    simpa [one_div, inv_pow] using isPIntegral_pow hp hinv_m 2
  have hscaled := ratModEq_mul_left hp hinv_msq hinner
  have hfinal := ratModEq_mul_pow_prime (m := 1) hp hscaled
  simpa [pow_one] using hfinal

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
`S_2(p) ≡ -H_{p-1}^{(2)} + T_0(p) / p (mod p^2)` (`sorry`-free). -/
lemma S2_reduction (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 2 (S2 p) (-harmonicPow 2 (p - 1) + T0 p / (p : ℚ)) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hneg_p : (-1 : ℚ) ^ p = -1 := Odd.neg_one_pow hodd
  unfold S2
  rw [franelSum_tail_split 2 p hp (by omega)]
  -- First sum equals `-H_{p-1}^{(2)}` by `I_2_eq`
  have hfirst :
      ∑ k ∈ Icc 1 (p - 1), ((2 * k).choose k : ℚ) * I_r 2 k = -harmonicPow 2 (p - 1) := by
    unfold harmonicPow
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hch0 : ((2 * k).choose k : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : k ≤ 2 * k)).ne'
    rw [I_2_eq k hk1]
    field_simp [hch0]
  rw [hfirst]
  -- Split `-tailSum 2 p` into `t = 0` (`T_0 / p`) plus `t ≥ 1` terms
  have htail_split :
      -tailSum 2 p = T0 p / (p : ℚ) +
        ∑ m ∈ Icc 1 ((p - 1) / 2),
          ∑ t ∈ Icc 1 (p - 2 * m),
            -(((2 * p - 2 * m).choose (p - m) : ℚ) *
              (((-1 : ℚ) ^ (p + t) / ((p + t : ℚ) ^ 2)) *
                (((p + t).choose (p - m) : ℚ) * ((p - m).choose (m + t) : ℚ)))) := by
    unfold tailSum T0
    rw [sum_div, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hm2 : m ≤ (p - 1) / 2 := (mem_Icc.mp hm).2
    have hsplit : range (p - 2 * m + 1) = insert 0 (Icc 1 (p - 2 * m)) := by
      ext t; simp only [mem_range, mem_insert, mem_Icc]; omega
    have h0_not : (0 : ℕ) ∉ Icc 1 (p - 2 * m) := by simp
    rw [hsplit, sum_insert h0_not, mul_add, mul_sum, neg_add, ← sum_neg_distrib]
    have hch : p.choose (p - m) = p.choose m := Nat.choose_symm (by omega)
    simp only [add_zero, hneg_p, hch]
    congr 1
    ring
  have hgoal :
      -harmonicPow 2 (p - 1) - tailSum 2 p =
      (-harmonicPow 2 (p - 1) + T0 p / (p : ℚ)) +
        ∑ m ∈ Icc 1 ((p - 1) / 2),
          ∑ t ∈ Icc 1 (p - 2 * m),
            -(((2 * p - 2 * m).choose (p - m) : ℚ) *
              (((-1 : ℚ) ^ (p + t) / ((p + t : ℚ) ^ 2)) *
                (((p + t).choose (p - m) : ℚ) * ((p - m).choose (m + t) : ℚ)))) := by
    linarith [htail_split]
  rw [hgoal]
  -- Show the double sum over `t ≥ 1` is `0 (mod p^2)`
  have hvanish :
      RatModEq p 2
        (∑ m ∈ Icc 1 ((p - 1) / 2),
          ∑ t ∈ Icc 1 (p - 2 * m),
            -(((2 * p - 2 * m).choose (p - m) : ℚ) *
              (((-1 : ℚ) ^ (p + t) / ((p + t : ℚ) ^ 2)) *
                (((p + t).choose (p - m) : ℚ) * ((p - m).choose (m + t) : ℚ))))) 0 := by
    have hzero_sum : (0 : ℚ) = ∑ m ∈ Icc 1 ((p - 1) / 2), ∑ _t ∈ Icc 1 (p - 2 * m), (0 : ℚ) := by
      simp
    rw [hzero_sum]
    refine ratModEq_sum hp _ _ _ fun m hm => ratModEq_sum hp _ _ _ fun t ht => ?_
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hm2 : m ≤ (p - 1) / 2 := (mem_Icc.mp hm).2
    have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
    have ht2 : t ≤ p - 2 * m := (mem_Icc.mp ht).2
    rcases prime_dvd_choose_two_p_sub hp hm1 hm2 with ⟨a, ha⟩
    rcases prime_dvd_choose_p_add hp hm1 hm2 ht1 ht2 with ⟨b, hb⟩
    have hnd_pt : ¬ (p ∣ p + t) := by
      intro hdvd
      have hdvd_t : p ∣ t := (Nat.dvd_add_right (dvd_refl p)).mp hdvd
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd_t
    have hinv_pt2 : IsPIntegral p (1 / ((p + t : ℚ) ^ 2)) := by
      have h1 : IsPIntegral p (1 / ((p + t : ℕ) : ℚ)) := by
        simpa [one_div] using isPIntegral_inv_nat hp hnd_pt
      have h2 := isPIntegral_pow hp h1 2
      simpa [one_div, inv_pow] using h2
    rw [ratModEq_iff_exists_pIntegral hp]
    refine ⟨-(a : ℚ) * (b : ℚ) * (-1 : ℚ) ^ (p + t) *
        ((p - m).choose (m + t) : ℚ) * (1 / ((p + t : ℚ) ^ 2)), ?_, ?_⟩
    · refine isPIntegral_mul hp
        (isPIntegral_mul hp
          (isPIntegral_mul hp
            (isPIntegral_mul hp (isPIntegral_neg (isPIntegral_natCast hp a))
              (isPIntegral_natCast hp b))
            (isPIntegral_pow hp (isPIntegral_intCast hp (-1)) (p + t)))
          (isPIntegral_natCast hp ((p - m).choose (m + t))))
        hinv_pt2
    · rw [ha, hb]
      push_cast
      ring
  have hadd := ratModEq_add hp (ratModEq_refl p 2 hp (-harmonicPow 2 (p - 1) + T0 p / (p : ℚ)))
    hvanish
  simpa using hadd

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
`T_1(p) / p^2 ≡ ∑_{m=1}^{(p-1)/2} (2 / (m^2 * C(2m, m))) * ∑_{t=1}^{p-2m} R_m(t) (mod p)`
(`sorry`-free). -/
lemma T1_div_p_sq_cong (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 1 (T1 p / (p : ℚ) ^ 2)
      (∑ m ∈ Icc 1 ((p - 1) / 2),
        (2 / ((m : ℚ) ^ 2 * ((2 * m).choose m : ℚ))) *
          ∑ t ∈ Icc 1 (p - 2 * m), R_m m t) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hneg_p : (-1 : ℚ) ^ p = -1 := Odd.neg_one_pow hodd
  -- Rewrite `T1 p / p^2` as a sum over `m` matching the RHS shape
  have hlhs_eq :
      T1 p / (p : ℚ) ^ 2 =
      ∑ m ∈ Icc 1 ((p - 1) / 2),
        (((2 * p - 2 * m).choose (p - m) : ℚ) / (p : ℚ)) *
          ∑ t ∈ Icc 1 (p - 2 * m),
            (-((-1 : ℚ) ^ (p + t) / ((p + t : ℚ)))) *
              ((((p + t).choose (p - m) : ℚ) / (p : ℚ)) * ((p - m).choose (m + t) : ℚ)) := by
    unfold T1
    rw [neg_div, sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun m _ => ?_
    conv_rhs => rw [mul_sum]
    conv_lhs => rw [mul_sum]
    rw [← neg_div ((p : ℚ) ^ 2), ← sum_neg_distrib, sum_div]
    refine sum_congr rfl fun t _ => ?_
    field_simp [hp0]
  rw [hlhs_eq]
  refine ratModEq_sum hp (Icc 1 ((p - 1) / 2)) _ _ fun m hm => ?_
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  have hm2 : m ≤ (p - 1) / 2 := (mem_Icc.mp hm).2
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hch2m_pos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  have hch2m0 : ((2 * m).choose m : ℚ) ≠ 0 := by exact_mod_cast hch2m_pos.ne'
  have hnd_m : ¬ (p ∣ m) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnd_ch2m : ¬ (p ∣ (2 * m).choose m) :=
    not_dvd_choose_of_lt hp (by omega) (by omega)
  -- Factor 1: `C(2p - 2m, p - m) / p ≡ -2 / (m * C(2m, m)) (mod p)`
  have hF1_int : IsPIntegral p (((2 * p - 2 * m).choose (p - m) : ℚ) / (p : ℚ)) := by
    rcases prime_dvd_choose_two_p_sub hp hm1 hm2 with ⟨a, ha⟩
    have hEq : ((2 * p - 2 * m).choose (p - m) : ℚ) / (p : ℚ) = (a : ℚ) := by
      rw [ha]; push_cast; field_simp [hp0]
    rw [hEq]
    exact isPIntegral_natCast hp a
  have hF1 : RatModEq p 1
      (((2 * p - 2 * m).choose (p - m) : ℚ) / (p : ℚ))
      (-(2 / ((m : ℚ) * ((2 * m).choose m : ℚ)))) := by
    -- Exact identity: `(C(2p-2m, p-m)/p) * (∏_{r=m}^{2m-1} (p-r))`
    -- `= (∏_{r=1}^{m-1} (p-r)) * (∏_{r=1}^{p-2m} (1 + p/r))`
    set A : ℚ := ((2 * p - 2 * m).choose (p - m) : ℚ) / (p : ℚ)
    set B : ℚ := ∏ r ∈ Icc m (2 * m - 1), ((p - r : ℕ) : ℚ)
    set P1 : ℚ := ∏ r ∈ Icc 1 (m - 1), ((p - r : ℕ) : ℚ)
    set P2 : ℚ := ∏ r ∈ Icc 1 (p - 2 * m), (1 + (p : ℚ) * (1 / (r : ℚ)))
    have hAB_eq : A * B = P1 * P2 := by
      have hc1 : ((2 * p - 2 * m).choose (p - m) : ℚ) *
          (((p - m).factorial : ℚ) ^ 2) = ((2 * p - 2 * m).factorial : ℚ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * p - 2 * m) (k := p - m) (by omega)
        have hs : 2 * p - 2 * m - (p - m) = p - m := by omega
        rw [hs] at h
        exact_mod_cast (by linarith : (2 * p - 2 * m).choose (p - m) *
          ((p - m).factorial ^ 2) = (2 * p - 2 * m).factorial)
      have hB_fac : B * ((p - 2 * m).factorial : ℚ) = ((p - m).factorial : ℚ) := by
        have h := prod_Icc_sub_mul_factorial (p := p) (a := m) (b := 2 * m - 1)
          hm1 (by omega) (by omega)
        have h1 : p - (2 * m - 1) - 1 = p - 2 * m := by omega
        rwa [h1] at h
      have hP1_fac : P1 * ((p - m).factorial : ℚ) = ((p - 1).factorial : ℚ) := by
        have h := prod_Icc_sub_mul_factorial (p := p) (a := 1) (b := m - 1)
          (le_refl 1) (by omega) (by omega)
        have h1 : p - (m - 1) - 1 = p - m := by omega
        rwa [h1] at h
      have hP2_fac : P2 * (((p - 2 * m).factorial : ℚ) * (p.factorial : ℚ)) =
          ((2 * p - 2 * m).factorial : ℚ) := by
        have hterm2 : P2 = (∏ r ∈ Icc 1 (p - 2 * m), ((p + r : ℕ) : ℚ)) /
            (∏ r ∈ Icc 1 (p - 2 * m), (r : ℚ)) := by
          rw [← prod_div_distrib]
          refine prod_congr rfl fun r hr => ?_
          have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
          have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
          push_cast; field_simp [hr0]; ring
        have hfac_d : (∏ r ∈ Icc 1 (p - 2 * m), (r : ℚ)) = ((p - 2 * m).factorial : ℚ) := by
          have h := prod_Icc_mul_factorial (a := 0) (b := p - 2 * m) (Nat.zero_le _)
          simpa using h
        have hadd := prod_Icc_add_mul_factorial p (p - 2 * m)
        have h2p : p + (p - 2 * m) = 2 * p - 2 * m := by omega
        rw [h2p] at hadd
        have hd0 : ((p - 2 * m).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        rw [hterm2, hfac_d]
        calc
          ((∏ r ∈ Icc 1 (p - 2 * m), ((p + r : ℕ) : ℚ)) / ((p - 2 * m).factorial : ℚ)) *
              (((p - 2 * m).factorial : ℚ) * (p.factorial : ℚ))
              = (∏ r ∈ Icc 1 (p - 2 * m), ((p + r : ℕ) : ℚ)) * (p.factorial : ℚ) := by
                field_simp [hd0]
          _ = ((2 * p - 2 * m).factorial : ℚ) := hadd
      have hp_fac : (p.factorial : ℚ) = (p : ℚ) * ((p - 1).factorial : ℚ) := by
        have h : p = (p - 1) + 1 := by omega
        have hcast : ((p - 1 : ℕ) : ℚ) + 1 = (p : ℚ) := by exact_mod_cast h.symm
        conv_lhs => rw [h, Nat.factorial_succ]
        push_cast
        rw [hcast]
      have hpm_f0 : ((p - m).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hd_f0 : ((p - 2 * m).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hp_f0 : (p.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hA_val : A = ((2 * p - 2 * m).factorial : ℚ) / ((p : ℚ) * ((p - m).factorial : ℚ) ^ 2) := by
        change ((2 * p - 2 * m).choose (p - m) : ℚ) / (p : ℚ) = _
        have h := hc1
        field_simp [hp0, hpm_f0]; linear_combination hc1
      have hB_val : B = ((p - m).factorial : ℚ) / ((p - 2 * m).factorial : ℚ) := by
        field_simp [hd_f0]; linear_combination hB_fac
      have hP1_val : P1 = ((p - 1).factorial : ℚ) / ((p - m).factorial : ℚ) := by
        field_simp [hpm_f0]; linear_combination hP1_fac
      have hP2_val : P2 = ((2 * p - 2 * m).factorial : ℚ) /
          (((p - 2 * m).factorial : ℚ) * (p.factorial : ℚ)) := by
        field_simp [hd_f0, hp_f0]; linear_combination hP2_fac
      rw [hA_val, hB_val, hP1_val, hP2_val, hp_fac]
      field_simp [hp0, hpm_f0, hd_f0]
    -- Reduce `P1`, `P2`, `B` modulo `p`
    have hP1_mod : RatModEq p 1 P1 ((-1 : ℚ) ^ (m - 1) * ((m - 1).factorial : ℚ)) := by
      have h := prod_Icc_sub_mod_p (p := p) (a := 1) (b := m - 1) hp (le_refl 1) (by omega)
      have hcard : (Icc 1 (m - 1)).card = m - 1 := by simp [Nat.card_Icc]
      have hfac : ∏ r ∈ Icc 1 (m - 1), (r : ℚ) = ((m - 1).factorial : ℚ) := by
        have h0 := prod_Icc_mul_factorial (a := 0) (b := m - 1) (Nat.zero_le _)
        simpa using h0
      simpa [P1, hcard, hfac] using h
    have hP2_mod : RatModEq p 1 P2 1 := by
      have hf2 : ∀ r ∈ Icc 1 (p - 2 * m), IsPIntegral p (1 / (r : ℚ)) := fun r hr => by
        have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
        have hrp : r < p := by have := (mem_Icc.mp hr).2; omega
        simpa [one_div] using isPIntegral_inv_nat hp (Nat.not_dvd_of_pos_of_lt (by omega) hrp)
      have h2 := prod_one_add_mul_p_mod_p_sq hp (Icc 1 (p - 2 * m)) _ hf2
      have h1 := ratModEq_of_le hp (show 1 ≤ 2 by omega) h2
      have hlin : RatModEq p 1 (1 + (p : ℚ) * ∑ r ∈ Icc 1 (p - 2 * m), (1 / (r : ℚ))) 1 := by
        rw [ratModEq_iff_exists_pIntegral hp]
        refine ⟨∑ r ∈ Icc 1 (p - 2 * m), (1 / (r : ℚ)), isPIntegral_sum hp _ _ hf2, ?_⟩
        ring
      exact ratModEq_trans hp h1 hlin
    have hB_mod : RatModEq p 1 B
        ((-1 : ℚ) ^ m * (((2 * m - 1).factorial : ℚ) / ((m - 1).factorial : ℚ))) := by
      have h := prod_Icc_sub_mod_p (p := p) (a := m) (b := 2 * m - 1) hp hm1 (by omega)
      have hcard : (Icc m (2 * m - 1)).card = m := by simp [Nat.card_Icc]; omega
      have hfac : ∏ r ∈ Icc m (2 * m - 1), (r : ℚ) =
          ((2 * m - 1).factorial : ℚ) / ((m - 1).factorial : ℚ) := by
        have h0 := prod_Icc_mul_factorial (a := m - 1) (b := 2 * m - 1) (by omega)
        have h1 : (m - 1) + 1 = m := by omega
        rw [h1] at h0
        have hm1_f0 : ((m - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        field_simp [hm1_f0]; linear_combination h0
      simpa [B, hcard, hfac] using h
    have hAB_mod : RatModEq p 1 (A * B) ((-1 : ℚ) ^ (m - 1) * ((m - 1).factorial : ℚ)) := by
      rw [hAB_eq]
      have hP1_int : IsPIntegral p P1 :=
        isPIntegral_prod hp _ _ fun r _ => isPIntegral_natCast hp (p - r)
      have hmul := ratModEq_mul hp hP1_int (isPIntegral_natCast hp 1) hP1_mod hP2_mod
      simpa using hmul
    set b' : ℚ := (-1 : ℚ) ^ m * (((2 * m - 1).factorial : ℚ) / ((m - 1).factorial : ℚ))
    have h2m1_f0 : ((2 * m - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hm1_f0 : ((m - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hb'0 : b' ≠ 0 := by
      simp only [b', ne_eq, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and,
        div_eq_zero_iff, h2m1_f0, hm1_f0, or_self, not_false_eq_true]
    have hinv_b' : IsPIntegral p (1 / b') := by
      have hEq : 1 / b' = (-1 : ℚ) ^ m * (((m - 1).factorial : ℚ) / ((2 * m - 1).factorial : ℚ)) := by
        simp only [b']
        have hsq : ((-1 : ℚ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        field_simp [h2m1_f0, hm1_f0]
        linear_combination -hsq
      rw [hEq]
      exact isPIntegral_mul hp (isPIntegral_pow hp (isPIntegral_intCast hp (-1)) m)
        (isPIntegral_div_nat hp (isPIntegral_natCast hp _)
          (not_dvd_factorial_of_lt hp (by omega)))
    have hdiv := ratModEq_div_of_mul hp hF1_int hinv_b' hb'0 hAB_mod hB_mod
    -- Simplify `((-1)^(m-1) * (m-1)!) / b' = -2 / (m * C(2m, m))`
    have hsimp : ((-1 : ℚ) ^ (m - 1) * ((m - 1).factorial : ℚ)) / b' =
        -(2 / ((m : ℚ) * ((2 * m).choose m : ℚ))) := by
      have hch_eq : ((2 * m).choose m : ℚ) * ((m.factorial : ℚ) ^ 2) = ((2 * m).factorial : ℚ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
        have hs : 2 * m - m = m := by omega
        rw [hs] at h
        exact_mod_cast (by linarith : (2 * m).choose m * (m.factorial ^ 2) = (2 * m).factorial)
      have hm_fac : (m.factorial : ℚ) = (m : ℚ) * ((m - 1).factorial : ℚ) := by
        have h : m = (m - 1) + 1 := by omega
        have hcast : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by exact_mod_cast h.symm
        conv_lhs => rw [h, Nat.factorial_succ]
        push_cast
        rw [hcast]
      have h2m_fac : ((2 * m).factorial : ℚ) = (2 * m : ℚ) * ((2 * m - 1).factorial : ℚ) := by
        have h : 2 * m = (2 * m - 1) + 1 := by omega
        have hcast : ((2 * m - 1 : ℕ) : ℚ) + 1 = (2 * m : ℚ) := by exact_mod_cast h.symm
        conv_lhs => rw [h, Nat.factorial_succ]
        push_cast
        rw [hcast]
      have hsign : (-1 : ℚ) ^ m = -((-1 : ℚ) ^ (m - 1)) := by
        have h : m = (m - 1) + 1 := by omega
        conv_lhs => rw [h, pow_succ]
        ring
      have hsign_ne : (-1 : ℚ) ^ (m - 1) ≠ 0 := by simp
      simp only [b', hsign]
      rw [hm_fac, h2m_fac] at hch_eq
      have hch2 : ((m - 1).factorial : ℚ) ^ 2 * (m : ℚ) * ((2 * m).choose m : ℚ) =
          2 * ((2 * m - 1).factorial : ℚ) := by
        apply mul_left_cancel₀ hm0
        calc (m : ℚ) * (((m - 1).factorial : ℚ) ^ 2 * (m : ℚ) * ((2 * m).choose m : ℚ))
            = ((2 * m).choose m : ℚ) * ((m : ℚ) * ((m - 1).factorial : ℚ)) ^ 2 := by ring
          _ = 2 * (m : ℚ) * ((2 * m - 1).factorial : ℚ) := hch_eq
          _ = (m : ℚ) * (2 * ((2 * m - 1).factorial : ℚ)) := by ring
      field_simp [h2m1_f0, hm1_f0, hm0, hch2m0, hsign_ne]
      linear_combination -hch2
    rwa [hsimp] at hdiv
  -- Now reduce the inner sum over `t ∈ Icc 1 (p - 2 * m)` modulo `p`
  have hinner_sum :
      RatModEq p 1
        (∑ t ∈ Icc 1 (p - 2 * m),
          (-((-1 : ℚ) ^ (p + t) / ((p + t : ℚ)))) *
            ((((p + t).choose (p - m) : ℚ) / (p : ℚ)) * ((p - m).choose (m + t) : ℚ)))
        (∑ t ∈ Icc 1 (p - 2 * m), (-(1 / (m : ℚ))) * R_m m t) := by
    refine ratModEq_sum hp (Icc 1 (p - 2 * m)) _ _ fun t ht => ?_
    have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
    have ht2 : t ≤ p - 2 * m := (mem_Icc.mp ht).2
    have ht0 : (t : ℚ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    have hnd_t : ¬ (p ∣ t) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hnd_pt : ¬ (p ∣ p + t) := by
      intro hdvd
      exact hnd_t ((Nat.dvd_add_right (dvd_refl p)).mp hdvd)
    have hnd_mt_fac : ¬ (p ∣ (m + t).factorial) := not_dvd_factorial_of_lt hp (by omega)
    have hmt_f0 : ((m + t).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hm1_f0 : ((m - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hm_f0 : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have ht_f0 : (t.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hch_mt_pos : 0 < (m + t).choose t := Nat.choose_pos (by omega)
    have hch_mt0 : ((m + t).choose t : ℚ) ≠ 0 := by exact_mod_cast hch_mt_pos.ne'
    have hnd_ch_mt : ¬ (p ∣ (m + t).choose t) := not_dvd_choose_of_lt hp (by omega) (by omega)
    -- Subfactor 1: `-((-1)^(p+t) / (p+t)) ≡ (-1)^t / t (mod p)`
    have hS1_int : IsPIntegral p (-((-1 : ℚ) ^ (p + t) / ((p + t : ℚ)))) := by
      have h1 : IsPIntegral p (1 / ((p + t : ℕ) : ℚ)) := by
        simpa [one_div] using isPIntegral_inv_nat hp hnd_pt
      have h2 := isPIntegral_mul hp (isPIntegral_neg (isPIntegral_pow hp (isPIntegral_intCast hp (-1)) (p + t))) h1
      simpa [div_eq_mul_inv] using h2
    have hS1 : RatModEq p 1 (-((-1 : ℚ) ^ (p + t) / ((p + t : ℚ)))) ((-1 : ℚ) ^ t / (t : ℚ)) := by
      have hsign : -((-1 : ℚ) ^ (p + t)) = (-1 : ℚ) ^ t := by
        rw [pow_add, hneg_p]; ring
      rw [show -((-1 : ℚ) ^ (p + t) / ((p : ℚ) + (t : ℚ))) =
          (-((-1 : ℚ) ^ (p + t))) / ((p : ℚ) + (t : ℚ)) by ring, hsign]
      rw [ratModEq_iff_exists_pIntegral hp]
      have hpt0 : (p : ℚ) + (t : ℚ) ≠ 0 := by positivity
      refine ⟨-((-1 : ℚ) ^ t) * (1 / ((t : ℚ) * ((p + t : ℕ) : ℚ))), ?_, ?_⟩
      · have hinv_t : IsPIntegral p (1 / (t : ℚ)) := by
          simpa [one_div] using isPIntegral_inv_nat hp hnd_t
        have hinv_pt : IsPIntegral p (1 / ((p + t : ℕ) : ℚ)) := by
          simpa [one_div] using isPIntegral_inv_nat hp hnd_pt
        have hprod := isPIntegral_mul hp hinv_t hinv_pt
        have hmul := isPIntegral_mul hp
          (isPIntegral_neg (isPIntegral_pow hp (isPIntegral_intCast hp (-1)) t)) hprod
        simpa [one_div, mul_inv, mul_comm ((t : ℚ))⁻¹ (((p : ℚ) + (t : ℚ))⁻¹)] using hmul
      · push_cast
        field_simp [ht0, hpt0]
        ring
    -- Subfactor 2: `C(p+t, p-m) / p ≡ (-1)^(m-1) / (m * C(m+t, t)) (mod p)`
    have hS2_int : IsPIntegral p (((p + t).choose (p - m) : ℚ) / (p : ℚ)) := by
      rcases prime_dvd_choose_p_add hp hm1 hm2 ht1 ht2 with ⟨b, hb⟩
      have hEq : ((p + t).choose (p - m) : ℚ) / (p : ℚ) = (b : ℚ) := by
        rw [hb]; push_cast; field_simp [hp0]
      rw [hEq]
      exact isPIntegral_natCast hp b
    have hS2 : RatModEq p 1
        (((p + t).choose (p - m) : ℚ) / (p : ℚ))
        ((-1 : ℚ) ^ (m - 1) / ((m : ℚ) * ((m + t).choose t : ℚ))) := by
      have hex2 :
          ((p + t).choose (p - m) : ℚ) / (p : ℚ) =
          ((∏ r ∈ Icc 1 (m - 1), ((p - r : ℕ) : ℚ)) *
            (∏ r ∈ Icc 1 t, ((p + r : ℕ) : ℚ))) / ((m + t).factorial : ℚ) := by
        have hch := Nat.choose_mul_factorial_mul_factorial (n := p + t) (k := p - m) (by omega)
        have hsub : p + t - (p - m) = m + t := by omega
        rw [hsub] at hch
        have hchq : ((p + t).choose (p - m) : ℚ) *
            (((p - m).factorial : ℚ) * ((m + t).factorial : ℚ)) = ((p + t).factorial : ℚ) := by
          exact_mod_cast (by linarith : (p + t).choose (p - m) *
            ((p - m).factorial * (m + t).factorial) = (p + t).factorial)
        have hP1 := prod_Icc_sub_mul_factorial (p := p) (a := 1) (b := m - 1)
          (le_refl 1) (by omega) (by omega)
        have h1 : p - (m - 1) - 1 = p - m := by omega
        rw [h1] at hP1
        have hP2 := prod_Icc_add_mul_factorial p t
        have hp_fac : (p.factorial : ℚ) = (p : ℚ) * ((p - 1).factorial : ℚ) := by
          have h : p = (p - 1) + 1 := by omega
          have hcast : ((p - 1 : ℕ) : ℚ) + 1 = (p : ℚ) := by exact_mod_cast h.symm
          conv_lhs => rw [h, Nat.factorial_succ]
          push_cast
          rw [hcast]
        have hpm_f0 : ((p - m).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        have hp_f0 : (p.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        have hA : ((p + t).choose (p - m) : ℚ) =
            ((p + t).factorial : ℚ) / (((p - m).factorial : ℚ) * ((m + t).factorial : ℚ)) := by
          field_simp [hpm_f0, hmt_f0]; linarith
        have hB1 : (∏ r ∈ Icc 1 (m - 1), ((p - r : ℕ) : ℚ)) =
            ((p - 1).factorial : ℚ) / ((p - m).factorial : ℚ) := by
          field_simp [hpm_f0]; linarith
        have hB2 : (∏ r ∈ Icc 1 t, ((p + r : ℕ) : ℚ)) =
            ((p + t).factorial : ℚ) / (p.factorial : ℚ) := by
          field_simp [hp_f0]; linarith
        rw [hA, hB1, hB2, hp_fac]
        field_simp [hp0, hpm_f0, hmt_f0]
      rw [hex2]
      have hP1_mod : RatModEq p 1
          (∏ r ∈ Icc 1 (m - 1), ((p - r : ℕ) : ℚ))
          ((-1 : ℚ) ^ (m - 1) * ((m - 1).factorial : ℚ)) := by
        have h := prod_Icc_sub_mod_p (p := p) (a := 1) (b := m - 1) hp (le_refl 1) (by omega)
        have hcard : (Icc 1 (m - 1)).card = m - 1 := by simp [Nat.card_Icc]
        have hfac : ∏ r ∈ Icc 1 (m - 1), (r : ℚ) = ((m - 1).factorial : ℚ) := by
          have h0 := prod_Icc_mul_factorial (a := 0) (b := m - 1) (Nat.zero_le _)
          simpa using h0
        simpa [hcard, hfac] using h
      have hP2_mod : RatModEq p 1 (∏ r ∈ Icc 1 t, ((p + r : ℕ) : ℚ)) (t.factorial : ℚ) :=
        prod_Icc_add_mod_p hp
      have hP1_int : IsPIntegral p (∏ r ∈ Icc 1 (m - 1), ((p - r : ℕ) : ℚ)) :=
        isPIntegral_prod hp _ _ fun r _ => isPIntegral_natCast hp (p - r)
      have hprod := ratModEq_mul hp hP1_int (isPIntegral_natCast hp t.factorial) hP1_mod hP2_mod
      have hinv := isPIntegral_inv_nat hp hnd_mt_fac
      have hdiv := ratModEq_mul_left hp hinv hprod
      have hsimp_l : (((m + t).factorial : ℚ)⁻¹) *
          ((∏ r ∈ Icc 1 (m - 1), ((p - r : ℕ) : ℚ)) * (∏ r ∈ Icc 1 t, ((p + r : ℕ) : ℚ))) =
          ((∏ r ∈ Icc 1 (m - 1), ((p - r : ℕ) : ℚ)) * (∏ r ∈ Icc 1 t, ((p + r : ℕ) : ℚ))) /
            ((m + t).factorial : ℚ) := by ring
      have hsimp_r : (((m + t).factorial : ℚ)⁻¹) *
          (((-1 : ℚ) ^ (m - 1) * ((m - 1).factorial : ℚ)) * (t.factorial : ℚ)) =
          (-1 : ℚ) ^ (m - 1) / ((m : ℚ) * ((m + t).choose t : ℚ)) := by
        have hch := Nat.choose_mul_factorial_mul_factorial (n := m + t) (k := t) (by omega)
        have hsub : m + t - t = m := by omega
        rw [hsub] at hch
        have hchq : ((m + t).choose t : ℚ) * ((t.factorial : ℚ) * (m.factorial : ℚ)) =
            ((m + t).factorial : ℚ) := by
          exact_mod_cast (by linarith : (m + t).choose t * (t.factorial * m.factorial) =
            (m + t).factorial)
        have hm_fac : (m.factorial : ℚ) = (m : ℚ) * ((m - 1).factorial : ℚ) := by
          have h : m = (m - 1) + 1 := by omega
          have hcast : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by exact_mod_cast h.symm
          conv_lhs => rw [h, Nat.factorial_succ]
          push_cast
          rw [hcast]
        rw [hm_fac] at hchq
        field_simp [hmt_f0, hm0, hch_mt0]
        nlinarith
      rwa [hsimp_l, hsimp_r] at hdiv
    -- Subfactor 3: `C(p-m, m+t) ≡ (-1)^(m+t) * C(2m+t-1, m-1) (mod p)`
    have hS3 : RatModEq p 1
        (((p - m).choose (m + t) : ℚ))
        ((-1 : ℚ) ^ (m + t) * ((2 * m + t - 1).choose (m - 1) : ℚ)) := by
      have hex3 :
          ((p - m).choose (m + t) : ℚ) =
          (∏ r ∈ Icc m (2 * m + t - 1), ((p - r : ℕ) : ℚ)) / ((m + t).factorial : ℚ) := by
        have hch := Nat.choose_mul_factorial_mul_factorial (n := p - m) (k := m + t) (by omega)
        have hsub : p - m - (m + t) = p - 2 * m - t := by omega
        rw [hsub] at hch
        have hchq : ((p - m).choose (m + t) : ℚ) *
            (((m + t).factorial : ℚ) * ((p - 2 * m - t).factorial : ℚ)) =
            ((p - m).factorial : ℚ) := by
          exact_mod_cast (by linarith : (p - m).choose (m + t) *
            ((m + t).factorial * (p - 2 * m - t).factorial) = (p - m).factorial)
        have hP := prod_Icc_sub_mul_factorial (p := p) (a := m) (b := 2 * m + t - 1)
          hm1 (by omega) (by omega)
        have h1 : p - (2 * m + t - 1) - 1 = p - 2 * m - t := by omega
        rw [h1] at hP
        have hd0 : ((p - 2 * m - t).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        field_simp [hmt_f0]
        have hmul : ((p - m).choose (m + t) : ℚ) * ((m + t).factorial : ℚ) *
            ((p - 2 * m - t).factorial : ℚ) =
            (∏ r ∈ Icc m (2 * m + t - 1), ((p - r : ℕ) : ℚ)) *
            ((p - 2 * m - t).factorial : ℚ) := by
          rw [hP]; linarith
        exact mul_right_cancel₀ hd0 hmul
      rw [hex3]
      have hP_mod := prod_Icc_sub_mod_p (p := p) (a := m) (b := 2 * m + t - 1) hp hm1 (by omega)
      have hcard : (Icc m (2 * m + t - 1)).card = m + t := by simp [Nat.card_Icc]; omega
      rw [hcard] at hP_mod
      have hinv := isPIntegral_inv_nat hp hnd_mt_fac
      have hdiv := ratModEq_mul_left hp hinv hP_mod
      have hsimp_l : (((m + t).factorial : ℚ)⁻¹) *
          (∏ r ∈ Icc m (2 * m + t - 1), ((p - r : ℕ) : ℚ)) =
          (∏ r ∈ Icc m (2 * m + t - 1), ((p - r : ℕ) : ℚ)) / ((m + t).factorial : ℚ) := by ring
      have hsimp_r : (((m + t).factorial : ℚ)⁻¹) *
          ((-1 : ℚ) ^ (m + t) * ∏ r ∈ Icc m (2 * m + t - 1), (r : ℚ)) =
          (-1 : ℚ) ^ (m + t) * ((2 * m + t - 1).choose (m - 1) : ℚ) := by
        have hfac := prod_Icc_mul_factorial (a := m - 1) (b := 2 * m + t - 1) (by omega)
        have h1 : (m - 1) + 1 = m := by omega
        rw [h1] at hfac
        have hch := Nat.choose_mul_factorial_mul_factorial
          (n := 2 * m + t - 1) (k := m - 1) (by omega)
        have hsub : 2 * m + t - 1 - (m - 1) = m + t := by omega
        rw [hsub] at hch
        have hchq : ((2 * m + t - 1).choose (m - 1) : ℚ) *
            (((m - 1).factorial : ℚ) * ((m + t).factorial : ℚ)) =
            ((2 * m + t - 1).factorial : ℚ) := by
          exact_mod_cast (by linarith : (2 * m + t - 1).choose (m - 1) *
            ((m - 1).factorial * (m + t).factorial) = (2 * m + t - 1).factorial)
        have hprod_val : ∏ r ∈ Icc m (2 * m + t - 1), (r : ℚ) =
            ((2 * m + t - 1).choose (m - 1) : ℚ) * ((m + t).factorial : ℚ) := by
          apply mul_right_cancel₀ hm1_f0
          rw [hfac]; linarith
        rw [hprod_val]
        field_simp [hmt_f0]
      rwa [hsimp_l, hsimp_r] at hdiv
    -- Multiply the three subfactors for `(m, t)`
    have hS3_rhs_int : IsPIntegral p
        ((-1 : ℚ) ^ (m + t) * ((2 * m + t - 1).choose (m - 1) : ℚ)) :=
      isPIntegral_mul hp (isPIntegral_pow hp (isPIntegral_intCast hp (-1)) (m + t))
        (isPIntegral_natCast hp _)
    have hS23 := ratModEq_mul hp hS2_int hS3_rhs_int hS2 hS3
    have hS2_rhs_int : IsPIntegral p ((-1 : ℚ) ^ (m - 1) / ((m : ℚ) * ((m + t).choose t : ℚ))) := by
      have hinv1 := isPIntegral_inv_nat hp hnd_m
      have hinv2 := isPIntegral_inv_nat hp hnd_ch_mt
      have h := isPIntegral_mul hp (isPIntegral_pow hp (isPIntegral_intCast hp (-1)) (m - 1))
        (isPIntegral_mul hp hinv1 hinv2)
      simpa [div_eq_mul_inv, mul_inv, mul_comm ((m : ℚ))⁻¹ (((m + t).choose t : ℚ))⁻¹] using h
    have hS123 := ratModEq_mul hp hS1_int (isPIntegral_mul hp hS2_rhs_int hS3_rhs_int) hS1 hS23
    -- Simplify the product of the three RHS expressions to `-(1 / m) * R_m m t`
    have hsign_prod : (-1 : ℚ) ^ t * (-1 : ℚ) ^ (m - 1) * (-1 : ℚ) ^ (m + t) = -1 := by
      have h : t + (m - 1) + (m + t) = 2 * (m + t - 1) + 1 := by omega
      rw [← pow_add, ← pow_add, h, pow_succ, pow_mul]
      norm_num
    have hrhs_t :
        ((-1 : ℚ) ^ t / (t : ℚ)) *
          (((-1 : ℚ) ^ (m - 1) / ((m : ℚ) * ((m + t).choose t : ℚ))) *
            ((-1 : ℚ) ^ (m + t) * ((2 * m + t - 1).choose (m - 1) : ℚ))) =
        (-(1 / (m : ℚ))) * R_m m t := by
      unfold R_m
      have hnum : (-1 : ℚ) ^ t * (-1 : ℚ) ^ (m - 1) * (-1 : ℚ) ^ (m + t) *
          ((2 * m + t - 1).choose (m - 1) : ℚ) =
          -((2 * m + t - 1).choose (m - 1) : ℚ) := by
        rw [hsign_prod]; ring
      field_simp [ht0, hm0, hch_mt0]
      linarith
    rwa [hrhs_t] at hS123
  -- Combine Factor 1 with the inner sum
  have hinner_rhs_int : IsPIntegral p (∑ t ∈ Icc 1 (p - 2 * m), (-(1 / (m : ℚ))) * R_m m t) := by
    refine isPIntegral_sum hp _ _ fun t ht => ?_
    have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
    have ht2 : t ≤ p - 2 * m := (mem_Icc.mp ht).2
    have hnd_t : ¬ (p ∣ t) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hnd_ch_mt : ¬ (p ∣ (m + t).choose t) := not_dvd_choose_of_lt hp (by omega) (by omega)
    unfold R_m
    have h1 := isPIntegral_neg (isPIntegral_inv_nat hp hnd_m)
    have h2 := isPIntegral_mul hp (isPIntegral_natCast hp ((2 * m + t - 1).choose (m - 1)))
      (isPIntegral_mul hp (isPIntegral_inv_nat hp hnd_t) (isPIntegral_inv_nat hp hnd_ch_mt))
    simpa [div_eq_mul_inv, one_div, mul_inv, mul_comm ((t : ℚ))⁻¹ (((m + t).choose t : ℚ))⁻¹] using isPIntegral_mul hp h1 h2
  have hcomb := ratModEq_mul hp hF1_int hinner_rhs_int hF1 hinner_sum
  have hfinal_m :
      (-(2 / ((m : ℚ) * ((2 * m).choose m : ℚ)))) *
        (∑ t ∈ Icc 1 (p - 2 * m), (-(1 / (m : ℚ))) * R_m m t) =
      (2 / ((m : ℚ) ^ 2 * ((2 * m).choose m : ℚ))) * ∑ t ∈ Icc 1 (p - 2 * m), R_m m t := by
    rw [← mul_sum]
    field_simp [hm0, hch2m0]
  rwa [hfinal_m] at hcomb

/-- **Equation (5.2)**: For `1 ≤ m ≤ (p - 1)/2`,
`∑_{t=1}^{p-2m} R_m(t) ≡ A(m) - B(m) (mod p)` (`sorry`-free). -/
lemma R_m_sum_cong_A_sub_B (p m : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hm1 : 1 ≤ m) (hm2 : m ≤ (p - 1) / 2) :
    RatModEq p 1 (∑ t ∈ Icc 1 (p - 2 * m), R_m m t) (A_sum m - B_sum m) := by
  -- Expand each `R_m m t` by partial fractions and swap summation order
  have hpf :
      ∑ t ∈ Icc 1 (p - 2 * m), R_m m t =
      ∑ a ∈ range (m + 1), c_coeff m a * (harmonic (p - 2 * m + a) - harmonic a) := by
    have h1 :
        ∑ t ∈ Icc 1 (p - 2 * m), R_m m t =
        ∑ t ∈ Icc 1 (p - 2 * m), ∑ a ∈ range (m + 1), c_coeff m a / ((t : ℚ) + (a : ℚ)) := by
      refine sum_congr rfl fun t ht => by simpa using R_m_partial_fraction m t hm1 (mem_Icc.mp ht).1
    rw [h1, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    have hinner :
        ∑ t ∈ Icc 1 (p - 2 * m), c_coeff m a / ((t : ℚ) + (a : ℚ)) =
        c_coeff m a * ∑ t ∈ Icc 1 (p - 2 * m), 1 / ((t + a : ℕ) : ℚ) := by
      rw [mul_sum]
      refine sum_congr rfl fun t _ => by push_cast; ring
    rw [hinner]
    congr 1
    -- `∑_{t=1}^{p-2m} 1/(t+a) = H_{p - 2m + a} - H_a`
    have hreindex :
        ∑ t ∈ Icc 1 (p - 2 * m), (1 : ℚ) / ((t + a : ℕ) : ℚ) =
        ∑ j ∈ Icc (a + 1) (p - 2 * m + a), (1 : ℚ) / (j : ℚ) := by
      refine sum_nbij' (fun t => t + a) (fun j => j - a) ?_ ?_ ?_ ?_ ?_
      · intro t ht; simp only [mem_Icc] at ht ⊢; omega
      · intro j hj; simp only [mem_Icc] at hj ⊢; omega
      · intro t _; omega
      · intro j hj; simp only [mem_Icc] at hj; omega
      · intro t _; rfl
    rw [hreindex]
    unfold harmonic harmonicPow
    have hdisj : Disjoint (Icc 1 a) (Icc (a + 1) (p - 2 * m + a)) := by
      rw [disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
    have hunion : Icc 1 (p - 2 * m + a) = Icc 1 a ∪ Icc (a + 1) (p - 2 * m + a) := by
      ext x; simp only [mem_Icc, mem_union]; omega
    rw [hunion, sum_union hdisj]
    have hpow : ∑ j ∈ Icc (a + 1) (p - 2 * m + a), (1 : ℚ) / (j : ℚ) ^ 1 =
        ∑ j ∈ Icc (a + 1) (p - 2 * m + a), (1 : ℚ) / (j : ℚ) :=
      sum_congr rfl fun j _ => by simp [pow_one]
    rw [hpow]
    ring
  rw [hpf]
  have hrhs :
      A_sum m - B_sum m =
      ∑ a ∈ range (m + 1), c_coeff m a * (harmonic (2 * m - 1 - a) - harmonic a) := by
    unfold A_sum B_sum
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun a _ => by ring
  rw [hrhs]
  refine ratModEq_sum hp (range (m + 1)) _ _ fun a ha => ?_
  have ham : a ≤ m := by simp only [mem_range] at ha; omega
  -- `c_coeff m a` is an integer, hence `p`-integral
  have hc_int : IsPIntegral p (c_coeff m a) := by
    unfold c_coeff
    exact isPIntegral_mul hp
      (isPIntegral_mul hp (isPIntegral_pow hp (isPIntegral_intCast hp (-1)) a)
        (isPIntegral_natCast hp (m.choose a)))
      (isPIntegral_natCast hp ((2 * m - 1 - a).choose (m - 1)))
  -- `H_{p - 2m + a} = H_{p - (2m - a)} ≡ H_{2m - 1 - a} (mod p)` by `harmonic_reflect_mod_p`
  have href := harmonic_reflect_mod_p p (2 * m - a) hp (by omega) (by omega) (by omega)
  have hidx1 : p - (2 * m - a) = p - 2 * m + a := by omega
  have hidx2 : 2 * m - a - 1 = 2 * m - 1 - a := by omega
  rw [hidx1, hidx2] at href
  exact ratModEq_mul_left hp hc_int (ratModEq_sub hp href (ratModEq_refl p 1 hp (harmonic a)))

/-- **Equation (5.3)**: `T_1(p) / p^2 ≡ -4 B_{p-3} (mod p)` for prime `p > 5`.
Uses the exact central-binomial cancellation `A(m) - B(m) = C(2m, m) / m` from Lemma 5.2
and `sun_H_half_cube` (`sorry`-free modulo those inputs). -/
lemma T1_div_p_sq_eval (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 1 (T1 p / (p : ℚ) ^ 2) (-4 * bernoulli (p - 3)) := by
  have hstep1 := T1_div_p_sq_cong p hp hp5
  have hstep2 :
      RatModEq p 1
        (∑ m ∈ Icc 1 ((p - 1) / 2),
          (2 / ((m : ℚ) ^ 2 * ((2 * m).choose m : ℚ))) *
            ∑ t ∈ Icc 1 (p - 2 * m), R_m m t)
        (2 * harmonicPow 3 ((p - 1) / 2)) := by
    have hrhs :
        2 * harmonicPow 3 ((p - 1) / 2) =
        ∑ m ∈ Icc 1 ((p - 1) / 2),
          (2 / ((m : ℚ) ^ 2 * ((2 * m).choose m : ℚ))) *
            (((2 * m).choose m : ℚ) / (m : ℚ)) := by
      unfold harmonicPow
      rw [mul_sum]
      refine sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
      have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hch0 : ((2 * m).choose m : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : m ≤ 2 * m)).ne'
      field_simp [hm0, hch0]
    rw [hrhs]
    refine ratModEq_sum hp (Icc 1 ((p - 1) / 2)) _ _ fun m hm => ?_
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hm2 : m ≤ (p - 1) / 2 := (mem_Icc.mp hm).2
    have hnd_m : ¬ (p ∣ m) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hnd_ch : ¬ (p ∣ (2 * m).choose m) := not_dvd_choose_of_lt hp (by omega) (by omega)
    have hcoef_int : IsPIntegral p (2 / ((m : ℚ) ^ 2 * ((2 * m).choose m : ℚ))) := by
      have h1 := isPIntegral_pow hp (isPIntegral_inv_nat hp hnd_m) 2
      have h2 := isPIntegral_inv_nat hp hnd_ch
      have h := isPIntegral_mul hp (isPIntegral_natCast hp 2) (isPIntegral_mul hp h1 h2)
      simpa [div_eq_mul_inv, one_div, inv_pow, mul_inv, mul_comm (((m : ℚ) ^ 2)⁻¹)] using h
    have hR := R_m_sum_cong_A_sub_B p m hp hp5 hm1 hm2
    rw [A_sub_B_eq m hm1] at hR
    exact ratModEq_mul_left hp hcoef_int hR
  have hstep3 : RatModEq p 1 (2 * harmonicPow 3 ((p - 1) / 2)) (-4 * bernoulli (p - 3)) := by
    have h := ratModEq_mul_left hp (isPIntegral_natCast hp 2) (sun_H_half_cube p hp hp5)
    have hrhs : ((2 : ℕ) : ℚ) * (-2 * bernoulli (p - 3)) = -4 * bernoulli (p - 3) := by
      push_cast; ring
    rw [hrhs] at h
    simpa using h
  exact ratModEq_trans hp (ratModEq_trans hp hstep1 hstep2) hstep3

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
