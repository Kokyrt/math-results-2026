import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic

/-!
# Stage 1: Definitions, Rational Congruence in `ℤ_(p)`, and `p = 5` Verification

This file formalizes the core objects of
*Two supercongruences for Franel numbers: a proof of a conjecture of Zhi-Wei Sun*
(`sun-franel-supercongruences-v3.tex`):

* `franel n` — the `n`-th Franel number `f_n = ∑_{k=0}^n C(n, k)^3`.
* `harmonicPow r n` and `harmonic n` — generalized harmonic numbers `H_n^{(r)}` and `H_n`.
* `S1 p` and `S2 p` — the two alternating sums in Theorem 1.1 ((1.1) and (1.2)).
* `RatModEq p k a b` — exact congruence `a ≡ b (mod p^k)` in the localization `ℤ_(p) ⊂ ℚ`.
* Complete, `sorry`-free verification of Theorem 1.1 for `p = 5`.
-/

namespace SunFranel

open Finset

/-- The `n`-th Franel number `f_n = ∑_{k=0}^{n} C(n, k)^3`. -/
def franel (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), (n.choose k) ^ 3

/-- Generalized harmonic number `H_n^{(r)} = ∑_{k=1}^{n} 1 / k^r` (empty sum is `0`). -/
def harmonicPow (r n : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 n, (1 : ℚ) / (k : ℚ) ^ r

/-- Ordinary harmonic number `H_n = ∑_{k=1}^{n} 1 / k`. -/
def harmonic (n : ℕ) : ℚ :=
  harmonicPow 1 n

/-- Left-hand side `S_r(p) = ∑_{n=1}^{p-1} ((-1)^n / n^r) * f_n` of Theorem 1.1. -/
def franelSum (r p : ℕ) : ℚ :=
  ∑ n ∈ Icc 1 (p - 1), ((-1 : ℚ) ^ n / (n : ℚ) ^ r) * (franel n : ℚ)

/-- `S_1(p) = ∑_{n=1}^{p-1} ((-1)^n / n) * f_n` in (1.1). -/
abbrev S1 (p : ℕ) : ℚ := franelSum 1 p

/-- `S_2(p) = ∑_{n=1}^{p-1} ((-1)^n / n^2) * f_n` in (1.2). -/
abbrev S2 (p : ℕ) : ℚ := franelSum 2 p

/-- Congruence `a ≡ b (mod p^k)` in `ℤ_(p) ⊂ ℚ`:
the reduced difference `a - b` has numerator divisible by `p^k` and denominator not divisible by `p`.
For a prime `p`, this is equivalent to `a - b ∈ p^k ℤ_(p)`. -/
def RatModEq (p k : ℕ) (a b : ℚ) : Prop :=
  ((p ^ k : ℕ) : ℤ) ∣ (a - b).num ∧ ¬ (p ∣ (a - b).den)

/-- `a ∈ ℤ_(p)`: the reduced denominator of `a` is not divisible by `p`. -/
def IsPIntegral (p : ℕ) (a : ℚ) : Prop :=
  ¬ (p ∣ a.den)

/-! ### Basic properties of `RatModEq` -/

lemma ratModEq_refl (p k : ℕ) (hp : p.Prime) (a : ℚ) : RatModEq p k a a := by
  unfold RatModEq
  simp [hp.not_dvd_one]

lemma ratModEq_symm {p k : ℕ} {a b : ℚ} (h : RatModEq p k a b) : RatModEq p k b a := by
  rcases h with ⟨hnum, hden⟩
  have hneg : b - a = -(a - b) := by ring
  rw [RatModEq, hneg, Rat.neg_num, Rat.neg_den]
  exact ⟨dvd_neg.mpr hnum, hden⟩

/-- Characterization of `RatModEq p k a b`: `a - b = (p^k : ℚ) * c` for some `p`-integral `c`. -/
lemma ratModEq_iff_exists_pIntegral {p k : ℕ} (hp : p.Prime) {a b : ℚ} :
    RatModEq p k a b ↔ ∃ c : ℚ, IsPIntegral p c ∧ a - b = (p ^ k : ℚ) * c := by
  constructor
  · rintro ⟨⟨m, hm⟩, hden⟩
    refine ⟨(m : ℚ) / ((a - b).den : ℚ), ?_, ?_⟩
    · unfold IsPIntegral
      intro hdvd
      have hden_pos : ((a - b).den : ℚ) ≠ 0 := by exact_mod_cast (a - b).pos.ne'
      have hmul : ((m : ℚ) / ((a - b).den : ℚ)).den ∣ (a - b).den := by
        have hq : (m : ℚ) / ((a - b).den : ℚ) = Rat.divInt m ((a - b).den : ℤ) := by
          rw [Rat.divInt_eq_div]
          norm_cast
        rw [hq]
        have hd := Rat.den_dvd m ((a - b).den : ℤ)
        exact_mod_cast hd
      exact hden (dvd_trans hdvd hmul)
    · have hrepr : a - b = ((a - b).num : ℚ) / ((a - b).den : ℚ) := (Rat.num_div_den (a - b)).symm
      nth_rewrite 1 [hrepr]
      rw [hm]
      push_cast
      ring
  · rintro ⟨c, hc, hEq⟩
    rw [RatModEq, hEq]
    have hc_repr : c = (c.num : ℚ) / (c.den : ℚ) := (Rat.num_div_den c).symm
    have hden_ne : (c.den : ℤ) ≠ 0 := by exact_mod_cast c.pos.ne'
    have hprod : (p ^ k : ℚ) * c = Rat.divInt (((p ^ k : ℕ) : ℤ) * c.num) (c.den : ℤ) := by
      nth_rewrite 1 [hc_repr]
      rw [Rat.divInt_eq_div]
      push_cast
      ring
    rw [hprod]
    constructor
    · -- Reduced numerator divides `p^k * c.num`, and `gcd(p^k * c.num, c.den)` is coprime to `p`
      -- because `p ∤ c.den`.
      have hgcd : Nat.Coprime (p ^ k) c.den := (hp.coprime_iff_not_dvd.mpr hc).pow_left k
      have hden_dvd : (Rat.divInt (((p ^ k : ℕ) : ℤ) * c.num) (c.den : ℤ)).den ∣ c.den := by
        have hd := Rat.den_dvd (((p ^ k : ℕ) : ℤ) * c.num) (c.den : ℤ)
        exact_mod_cast hd
      have hEq' : (Rat.divInt (((p ^ k : ℕ) : ℤ) * c.num) (c.den : ℤ)).num * (c.den : ℤ) =
          (((p ^ k : ℕ) : ℤ) * c.num) *
            ((Rat.divInt (((p ^ k : ℕ) : ℤ) * c.num) (c.den : ℤ)).den : ℤ) := by
        have hq := Rat.num_div_den (Rat.divInt (((p ^ k : ℕ) : ℤ) * c.num) (c.den : ℤ))
        rw [Rat.divInt_eq_div] at hq
        have h1 : ((Rat.divInt (((p ^ k : ℕ) : ℤ) * c.num) (c.den : ℤ)).den : ℚ) ≠ 0 := by
          exact_mod_cast (Rat.divInt (((p ^ k : ℕ) : ℤ) * c.num) (c.den : ℤ)).pos.ne'
        have h2 : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.pos.ne'
        have hq' : ((Rat.divInt (((p ^ k : ℕ) : ℤ) * c.num) (c.den : ℤ)).num : ℚ) * (c.den : ℚ) =
            ((((p ^ k : ℕ) : ℤ) * c.num : ℤ) : ℚ) *
              ((Rat.divInt (((p ^ k : ℕ) : ℤ) * c.num) (c.den : ℤ)).den : ℚ) := by
          field_simp [h1, h2] at hq
          simp only [← Rat.divInt_eq_div] at hq
          linear_combination hq
        exact_mod_cast hq'
      have hdvd_prod : ((p ^ k : ℕ) : ℤ) ∣
          (Rat.divInt (((p ^ k : ℕ) : ℤ) * c.num) (c.den : ℤ)).num * (c.den : ℤ) := by
        rw [hEq']
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have hcop_int : IsCoprime (((p ^ k : ℕ) : ℤ)) (c.den : ℤ) := by
        exact_mod_cast hgcd.isCoprime
      exact hcop_int.dvd_of_dvd_mul_right hdvd_prod
    · intro hdvd
      have hd : (Rat.divInt (((p ^ k : ℕ) : ℤ) * c.num) (c.den : ℤ)).den ∣ c.den := by
        have hd' := Rat.den_dvd (((p ^ k : ℕ) : ℤ) * c.num) (c.den : ℤ)
        exact_mod_cast hd'
      exact hc (dvd_trans hdvd hd)

lemma isPIntegral_add {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : IsPIntegral p a) (hb : IsPIntegral p b) : IsPIntegral p (a + b) := by
  intro hdvd
  have hsub : (a + b).den ∣ a.den * b.den := Rat.add_den_dvd a b
  have hp_mul : p ∣ a.den * b.den := dvd_trans hdvd hsub
  rcases hp.dvd_mul.mp hp_mul with h1 | h2
  · exact ha h1
  · exact hb h2

lemma isPIntegral_mul {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : IsPIntegral p a) (hb : IsPIntegral p b) : IsPIntegral p (a * b) := by
  intro hdvd
  have hsub : (a * b).den ∣ a.den * b.den := Rat.mul_den_dvd a b
  have hp_mul : p ∣ a.den * b.den := dvd_trans hdvd hsub
  rcases hp.dvd_mul.mp hp_mul with h1 | h2
  · exact ha h1
  · exact hb h2

lemma ratModEq_trans {p k : ℕ} (hp : p.Prime) {a b c : ℚ}
    (h1 : RatModEq p k a b) (h2 : RatModEq p k b c) : RatModEq p k a c := by
  rw [ratModEq_iff_exists_pIntegral hp] at h1 h2 ⊢
  rcases h1 with ⟨x, hx, h1⟩
  rcases h2 with ⟨y, hy, h2⟩
  refine ⟨x + y, isPIntegral_add hp hx hy, ?_⟩
  linarith

lemma ratModEq_add {p k : ℕ} (hp : p.Prime) {a b c d : ℚ}
    (h1 : RatModEq p k a b) (h2 : RatModEq p k c d) : RatModEq p k (a + c) (b + d) := by
  rw [ratModEq_iff_exists_pIntegral hp] at h1 h2 ⊢
  rcases h1 with ⟨x, hx, h1⟩
  rcases h2 with ⟨y, hy, h2⟩
  refine ⟨x + y, isPIntegral_add hp hx hy, ?_⟩
  linarith

lemma ratModEq_sub {p k : ℕ} (hp : p.Prime) {a b c d : ℚ}
    (h1 : RatModEq p k a b) (h2 : RatModEq p k c d) : RatModEq p k (a - c) (b - d) := by
  rw [ratModEq_iff_exists_pIntegral hp] at h1 h2 ⊢
  rcases h1 with ⟨x, hx, h1⟩
  rcases h2 with ⟨y, hy, h2⟩
  have hneg : IsPIntegral p (-y) := by simpa [IsPIntegral] using hy
  refine ⟨x + (-y), isPIntegral_add hp hx hneg, ?_⟩
  linarith

lemma ratModEq_mul_left {p k : ℕ} (hp : p.Prime) {a b c : ℚ}
    (hc : IsPIntegral p c) (h : RatModEq p k a b) : RatModEq p k (c * a) (c * b) := by
  rw [ratModEq_iff_exists_pIntegral hp] at h ⊢
  rcases h with ⟨x, hx, hEq⟩
  refine ⟨c * x, isPIntegral_mul hp hc hx, ?_⟩
  have : c * a - c * b = c * (a - b) := by ring
  rw [this, hEq]
  ring

lemma ratModEq_mul_pow_prime {p k m : ℕ} (hp : p.Prime) {a b : ℚ}
    (h : RatModEq p k a b) :
    RatModEq p (k + m) ((p ^ m : ℚ) * a) ((p ^ m : ℚ) * b) := by
  rw [ratModEq_iff_exists_pIntegral hp] at h ⊢
  rcases h with ⟨x, hx, hEq⟩
  refine ⟨x, hx, ?_⟩
  have : (p ^ m : ℚ) * a - (p ^ m : ℚ) * b = (p ^ m : ℚ) * (a - b) := by ring
  rw [this, hEq, pow_add]
  ring

lemma ratModEq_div_prime {p k : ℕ} (hp : p.Prime) {a b : ℚ}
    (h : RatModEq p (k + 1) a b) :
    RatModEq p k (a / (p : ℚ)) (b / (p : ℚ)) := by
  rw [ratModEq_iff_exists_pIntegral hp] at h ⊢
  rcases h with ⟨x, hx, hEq⟩
  refine ⟨x, hx, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [← sub_div, hEq, pow_succ]
  field_simp [hp0]

/-! ### Direct verification of Theorem 1.1 for `p = 5` (`sorry`-free) -/

lemma franel_1 : franel 1 = 2 := by decide
lemma franel_2 : franel 2 = 10 := by decide
lemma franel_3 : franel 3 = 56 := by decide
lemma franel_4 : franel 4 = 346 := by decide

lemma S1_five : S1 5 = 425 / 6 := by
  unfold S1 franelSum
  have hIcc : Icc 1 (5 - 1) = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [sum_insert, mem_insert, mem_singleton, OfNat.one_ne_ofNat,
    OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, not_false_eq_true, sum_singleton]
  rw [franel_1, franel_2, franel_3, franel_4]
  norm_num

lemma S2_five : S2 5 = 1145 / 72 := by
  unfold S2 franelSum
  have hIcc : Icc 1 (5 - 1) = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [sum_insert, mem_insert, mem_singleton, OfNat.one_ne_ofNat,
    OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, not_false_eq_true, sum_singleton]
  rw [franel_1, franel_2, franel_3, franel_4]
  norm_num

/-- Equation (1.1) of Theorem 1.1 for `p = 5`:
`S_1(5) - (-13/6 * 5^2 * B_2) = 2875 / 36 = 23 * 5^3 / 36 ≡ 0 (mod 5^3)`. -/
theorem sun_congruence_1_five :
    RatModEq 5 3 (S1 5) (-(13 / 6 : ℚ) * (5 : ℚ) ^ 2 * bernoulli (5 - 3)) := by
  rw [S1_five]
  have hb2 : bernoulli (5 - 3) = 1 / 6 := by
    change bernoulli 2 = 1 / 6
    rw [bernoulli_two]; norm_num
  rw [hb2]
  have hdiff : (425 / 6 : ℚ) - (-(13 / 6 : ℚ) * (5 : ℚ) ^ 2 * (1 / 6 : ℚ)) = 2875 / 36 := by
    norm_num
  rw [RatModEq, hdiff]
  norm_num

/-- Equation (1.2) of Theorem 1.1 for `p = 5`:
`S_2(5) - (7/6 * 5 * B_2) = 1075 / 72 = 43 * 5^2 / 72 ≡ 0 (mod 5^2)`. -/
theorem sun_congruence_2_five :
    RatModEq 5 2 (S2 5) ((7 / 6 : ℚ) * (5 : ℚ) * bernoulli (5 - 3)) := by
  rw [S2_five]
  have hb2 : bernoulli (5 - 3) = 1 / 6 := by
    change bernoulli 2 = 1 / 6
    rw [bernoulli_two]; norm_num
  rw [hb2]
  have hdiff : (1145 / 72 : ℚ) - ((7 / 6 : ℚ) * (5 : ℚ) * (1 / 6 : ℚ)) = 1075 / 72 := by
    norm_num
  rw [RatModEq, hdiff]
  norm_num

end SunFranel
