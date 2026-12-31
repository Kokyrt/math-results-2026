import Mathlib.NumberTheory.Bernoulli
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import SunFranel.Basic

/-!
# Stage 4: Classical Harmonic-Number Congruences & Section 3 Derivations

Category C `sorry`s eliminated in this file (5/5):
* `harmonic_p_sub_one_mod_p` (`H_{p-1} ≡ 0 (mod p)`)
* `harmonicPow_cube_mod_p` (`H_{p-1}^{(3)} ≡ 0 (mod p)`)
* `harmonic_reflect_mod_p` (`H_{p-k} ≡ H_{k-1} (mod p)`)
* `s2_cong` (`s_2 ≡ (1/4) B_{p-3} (mod p)`)
* `s3_cong` (`s_3 ≡ (3/2) B_{p-3} (mod p)`)

Remaining `sorry`s in this file (Category A only — 4 classical congruences not in Mathlib,
declared as unproved lemmas, NOT `axiom`s):
* `glaisher_H_sq`, `sun_H_half_sq`, `sun_H_half_cube`, `sun_tauraso_s1`.
-/

namespace SunFranel

open Finset

/-! ### Additional `IsPIntegral` & `RatModEq` algebra helpers (`sorry`-free) -/

lemma isPIntegral_natCast {p : ℕ} (hp : p.Prime) (n : ℕ) : IsPIntegral p (n : ℚ) := by
  unfold IsPIntegral
  simpa using hp.not_dvd_one

lemma isPIntegral_intCast {p : ℕ} (hp : p.Prime) (z : ℤ) : IsPIntegral p (z : ℚ) := by
  unfold IsPIntegral
  simpa using hp.not_dvd_one

lemma isPIntegral_neg {p : ℕ} {a : ℚ} (ha : IsPIntegral p a) : IsPIntegral p (-a) := by
  simpa [IsPIntegral] using ha

lemma isPIntegral_inv_nat {p n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) :
    IsPIntegral p ((n : ℚ)⁻¹) := by
  unfold IsPIntegral
  by_cases hn0 : n = 0
  · subst hn0; simp [hp.not_dvd_one]
  · intro hdvd
    have hden : ((n : ℚ)⁻¹).den ∣ n := by
      have hq : (n : ℚ)⁻¹ = Rat.divInt 1 (n : ℤ) := by
        rw [Rat.divInt_eq_div]; norm_cast; simp
      rw [hq]
      have h := Rat.den_dvd 1 (n : ℤ)
      exact_mod_cast h
    exact hn (dvd_trans hdvd hden)

lemma isPIntegral_div_nat {p : ℕ} (hp : p.Prime) {a : ℚ} {n : ℕ}
    (ha : IsPIntegral p a) (hn : ¬ p ∣ n) : IsPIntegral p (a / (n : ℚ)) := by
  rw [div_eq_mul_inv]
  exact isPIntegral_mul hp ha (isPIntegral_inv_nat hp hn)

lemma isPIntegral_pow {p : ℕ} (hp : p.Prime) {a : ℚ} (ha : IsPIntegral p a) (r : ℕ) :
    IsPIntegral p (a ^ r) := by
  induction r with
  | zero => simpa [IsPIntegral] using hp.not_dvd_one
  | succ r ih => rw [pow_succ]; exact isPIntegral_mul hp ih ha

lemma isPIntegral_sum {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPIntegral p (f i)) : IsPIntegral p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [IsPIntegral] using hp.not_dvd_one
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact isPIntegral_add hp (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma isPIntegral_prod {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPIntegral p (f i)) : IsPIntegral p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [IsPIntegral] using hp.not_dvd_one
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact isPIntegral_mul hp (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma ratModEq_sum {p k : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (h : ∀ i ∈ s, RatModEq p k (f i) (g i)) :
    RatModEq p k (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ratModEq_refl p k hp 0
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact ratModEq_add hp (h a (mem_insert_self a s))
      (ih fun i hi => h i (mem_insert_of_mem hi))

lemma ratModEq_mul {p k : ℕ} (hp : p.Prime) {a b c d : ℚ}
    (ha : IsPIntegral p a) (hd : IsPIntegral p d)
    (h1 : RatModEq p k a b) (h2 : RatModEq p k c d) :
    RatModEq p k (a * c) (b * d) := by
  have h1' : RatModEq p k (a * c) (a * d) := ratModEq_mul_left hp ha h2
  have h2' : RatModEq p k (a * d) (b * d) := by
    have := ratModEq_mul_left hp hd h1
    simpa [mul_comm] using this
  exact ratModEq_trans hp h1' h2'

lemma ratModEq_of_le {p k₁ k₂ : ℕ} (hp : p.Prime) (hle : k₁ ≤ k₂) {a b : ℚ}
    (h : RatModEq p k₂ a b) : RatModEq p k₁ a b := by
  rw [ratModEq_iff_exists_pIntegral hp] at h ⊢
  rcases h with ⟨c, hc, hEq⟩
  refine ⟨(p ^ (k₂ - k₁) : ℚ) * c, isPIntegral_mul hp (isPIntegral_pow hp (isPIntegral_natCast hp p) _) hc, ?_⟩
  rw [hEq, ← mul_assoc]
  congr 1
  rw [← pow_add, Nat.add_sub_of_le hle]

lemma ratModEq_inv_sub_neg {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    RatModEq p 1 (1 / ((p - k : ℕ) : ℚ)) (-(1 / (k : ℚ))) := by
  have hnd1 : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnd2 : ¬ p ∣ (p - k) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hpk0 : ((p - k : ℕ) : ℚ) ≠ 0 := by
    have : 0 < p - k := by omega
    positivity
  rw [ratModEq_iff_exists_pIntegral hp]
  refine ⟨1 / ((k : ℚ) * ((p - k : ℕ) : ℚ)), ?_, ?_⟩
  · rw [one_div, mul_inv]
    exact isPIntegral_mul hp (isPIntegral_inv_nat hp hnd1) (isPIntegral_inv_nat hp hnd2)
  · rw [pow_one, Nat.cast_sub (by omega : k ≤ p)]
    have hne : (-(k : ℚ) + (p : ℚ)) ≠ 0 := by
      have hlt : (k : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : k < p)
      exact ne_of_gt (by linarith)
    field_simp [hk0, hpk0, hne]
    nth_rewrite 1 [show (1 : ℚ) = (-(k : ℚ) + (p : ℚ)) * (-(k : ℚ) + (p : ℚ))⁻¹ from
      (mul_inv_cancel₀ hne).symm]
    ring

lemma ratModEq_inv_sq_sub {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    RatModEq p 1 (1 / ((p - k : ℕ) : ℚ) ^ 2) (1 / (k : ℚ) ^ 2) := by
  have hnd1 : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnd2 : ¬ p ∣ (p - k) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h1 := ratModEq_inv_sub_neg hp hk1 hkp
  have ha : IsPIntegral p (1 / ((p - k : ℕ) : ℚ)) := by
    simpa [one_div] using isPIntegral_inv_nat hp hnd2
  have hd : IsPIntegral p (-(1 / (k : ℚ))) :=
    isPIntegral_neg (by simpa [one_div] using isPIntegral_inv_nat hp hnd1)
  have hsq := ratModEq_mul hp ha hd h1 h1
  have hlhs : (1 / ((p - k : ℕ) : ℚ)) * (1 / ((p - k : ℕ) : ℚ)) = 1 / ((p - k : ℕ) : ℚ) ^ 2 := by ring
  have hrhs : (-(1 / (k : ℚ))) * (-(1 / (k : ℚ))) = 1 / (k : ℚ) ^ 2 := by ring
  rwa [hlhs, hrhs] at hsq

lemma isPIntegral_harmonic {p n : ℕ} (hp : p.Prime) (hn : n ≤ p - 1) :
    IsPIntegral p (harmonic n) := by
  unfold harmonic harmonicPow
  refine isPIntegral_sum hp _ _ fun k hk => ?_
  have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
  have hkn : k ≤ n := (mem_Icc.mp hk).2
  have hnd : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  simpa [one_div, pow_one] using isPIntegral_inv_nat hp hnd

/-! ### Auxiliary sums `s_1, s_2, s_3, s_4` from Section 3 -/

/-- `s_1(p) = ∑_{k=1}^{p-1} H_{k-1} / k^2`. -/
def s1 (p : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 (p - 1), harmonic (k - 1) / (k : ℚ) ^ 2

/-- `s_2(p) = ∑_{k=1}^{p-1} (-1)^k H_{k-1} / k^2`. -/
def s2 (p : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 (p - 1), (-1 : ℚ) ^ k * harmonic (k - 1) / (k : ℚ) ^ 2

/-- `s_3(p) = ∑_{m=1}^{(p-1)/2} H_{m-1} / m^2`. -/
def s3 (p : ℕ) : ℚ :=
  ∑ m ∈ Icc 1 ((p - 1) / 2), harmonic (m - 1) / (m : ℚ) ^ 2

/-- `s_4(p) = ∑_{m=1}^{(p-1)/2} H_{2m-1} / m^2`. -/
def s4 (p : ℕ) : ℚ :=
  ∑ m ∈ Icc 1 ((p - 1) / 2), harmonic (2 * m - 1) / (m : ℚ) ^ 2

/-! ### The 4 classical harmonic-number congruences in Eq. (3.2) [Category A — explicit `sorry`] -/

/-- Classical congruence (1/4) in Eq. (3.2) [Z.-H. Sun (2000), Cor. 5.1]:
`H_{p-1}^{(2)} ≡ (2/3) p B_{p-3} (mod p^2)` for prime `p > 5`. -/
lemma glaisher_H_sq (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 2 (harmonicPow 2 (p - 1)) ((2 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  sorry

/-- Classical congruence (2/4) in Eq. (3.2) [Z.-H. Sun (2000), Cor. 5.2]:
`H_{(p-1)/2}^{(2)} ≡ (7/3) p B_{p-3} (mod p^2)` for prime `p > 5`. -/
lemma sun_H_half_sq (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 2 (harmonicPow 2 ((p - 1) / 2)) ((7 / 3 : ℚ) * (p : ℚ) * bernoulli (p - 3)) := by
  sorry

/-- Classical congruence (3/4) in Eq. (3.2) [Z.-H. Sun (2000), Cor. 5.2]:
`H_{(p-1)/2}^{(3)} ≡ -2 B_{p-3} (mod p)` for prime `p > 5`. -/
lemma sun_H_half_cube (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 1 (harmonicPow 3 ((p - 1) / 2)) (-2 * bernoulli (p - 3)) := by
  sorry

/-- Classical congruence (4/4) in Eq. (3.2) [Sun–Tauraso, recorded in Sun (2012), Rem. 1.1]:
`s_1(p) = ∑_{k=1}^{p-1} H_{k-1} / k^2 ≡ B_{p-3} (mod p)` for prime `p > 5`. -/
lemma sun_tauraso_s1 (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 1 (s1 p) (bernoulli (p - 3)) := by
  sorry

/-! ### Elementary `p`-adic reflection congruences (`sorry`-free) -/

/-- `H_{p-1} ≡ 0 (mod p)` for prime `p > 3` (by pairing `k` and `p - k`, `sorry`-free). -/
lemma harmonic_p_sub_one_mod_p (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    RatModEq p 1 (harmonic (p - 1)) 0 := by
  have hreflect : harmonic (p - 1) = ∑ k ∈ Icc 1 (p - 1), 1 / ((p - k : ℕ) : ℚ) := by
    unfold harmonic harmonicPow
    refine sum_nbij' (fun k => p - k) (fun k => p - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro k hk
      simp only [mem_Icc] at hk
      rw [pow_one, show p - (p - k) = k by omega]
  have h2 : 2 * harmonic (p - 1) =
      ∑ k ∈ Icc 1 (p - 1), (1 / (k : ℚ) + 1 / ((p - k : ℕ) : ℚ)) := by
    rw [two_mul, sum_add_distrib]
    conv_lhs => rhs; rw [hreflect]
    unfold harmonic harmonicPow
    simp [pow_one]
  have hsum_zero : RatModEq p 1 (2 * harmonic (p - 1)) 0 := by
    rw [h2]
    have h0 : (0 : ℚ) = ∑ _k ∈ Icc 1 (p - 1), (0 : ℚ) := by simp
    rw [h0]
    refine ratModEq_sum hp _ _ _ fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkp : k ≤ p - 1 := (mem_Icc.mp hk).2
    have hinv := ratModEq_inv_sub_neg hp hk1 hkp
    have hadd := ratModEq_add hp (ratModEq_refl p 1 hp (1 / (k : ℚ))) hinv
    simpa using hadd
  have hinv2 : IsPIntegral p ((2 : ℕ) : ℚ)⁻¹ :=
    isPIntegral_inv_nat hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hmul := ratModEq_mul_left hp hinv2 hsum_zero
  simpa using hmul

/-- `H_{p-1}^{(3)} ≡ 0 (mod p)` for prime `p > 3` (by `k ↦ p - k`, `sorry`-free). -/
lemma harmonicPow_cube_mod_p (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    RatModEq p 1 (harmonicPow 3 (p - 1)) 0 := by
  have hreflect : harmonicPow 3 (p - 1) = ∑ k ∈ Icc 1 (p - 1), 1 / ((p - k : ℕ) : ℚ) ^ 3 := by
    unfold harmonicPow
    refine sum_nbij' (fun k => p - k) (fun k => p - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro k hk
      simp only [mem_Icc] at hk
      rw [show p - (p - k) = k by omega]
  have h2 : 2 * harmonicPow 3 (p - 1) =
      ∑ k ∈ Icc 1 (p - 1), (1 / (k : ℚ) ^ 3 + 1 / ((p - k : ℕ) : ℚ) ^ 3) := by
    rw [two_mul, sum_add_distrib]
    conv_lhs => rhs; rw [hreflect]
    rfl
  have hsum_zero : RatModEq p 1 (2 * harmonicPow 3 (p - 1)) 0 := by
    rw [h2]
    have h0 : (0 : ℚ) = ∑ _k ∈ Icc 1 (p - 1), (0 : ℚ) := by simp
    rw [h0]
    refine ratModEq_sum hp _ _ _ fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkp : k ≤ p - 1 := (mem_Icc.mp hk).2
    have h1 := ratModEq_inv_sub_neg hp hk1 hkp
    have h2' := ratModEq_inv_sq_sub hp hk1 hkp
    have hnd1 : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hnd2 : ¬ p ∣ (p - k) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have ha : IsPIntegral p (1 / ((p - k : ℕ) : ℚ)) := by
      simpa [one_div] using isPIntegral_inv_nat hp hnd2
    have hd : IsPIntegral p (1 / (k : ℚ) ^ 2) := by
      simpa [one_div, inv_pow] using isPIntegral_pow hp (isPIntegral_inv_nat hp hnd1) 2
    have hcube := ratModEq_mul hp ha hd h1 h2'
    have hlhs : (1 / ((p - k : ℕ) : ℚ)) * (1 / ((p - k : ℕ) : ℚ) ^ 2) =
        1 / ((p - k : ℕ) : ℚ) ^ 3 := by ring
    have hrhs : (-(1 / (k : ℚ))) * (1 / (k : ℚ) ^ 2) = -(1 / (k : ℚ) ^ 3) := by ring
    rw [hlhs, hrhs] at hcube
    have hadd := ratModEq_add hp (ratModEq_refl p 1 hp (1 / (k : ℚ) ^ 3)) hcube
    simpa using hadd
  have hinv2 : IsPIntegral p ((2 : ℕ) : ℚ)⁻¹ :=
    isPIntegral_inv_nat hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hmul := ratModEq_mul_left hp hinv2 hsum_zero
  simpa using hmul

/-- `H_{p-k} ≡ H_{k-1} (mod p)` for `1 ≤ k ≤ p - 1` (`sorry`-free). -/
lemma harmonic_reflect_mod_p (p k : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    RatModEq p 1 (harmonic (p - k)) (harmonic (k - 1)) := by
  -- `H_{p-1} = H_{p-k} + ∑_{j=p-k+1}^{p-1} 1/j = H_{p-k} + ∑_{i=1}^{k-1} 1/(p-i)`
  have hsplit : harmonic (p - 1) =
      harmonic (p - k) + ∑ i ∈ Icc 1 (k - 1), 1 / ((p - i : ℕ) : ℚ) := by
    unfold harmonic harmonicPow
    have hdisj : Disjoint (Icc 1 (p - k)) (Icc (p - k + 1) (p - 1)) := by
      rw [disjoint_left]
      intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
    have hunion : Icc 1 (p - 1) = Icc 1 (p - k) ∪ Icc (p - k + 1) (p - 1) := by
      ext x; simp only [mem_Icc, mem_union]; omega
    rw [hunion, sum_union hdisj]
    congr 1
    refine sum_nbij' (fun j => p - j) (fun i => p - i) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Icc] at hj ⊢; omega
    · intro i hi; simp only [mem_Icc] at hi ⊢; omega
    · intro j hj; simp only [mem_Icc] at hj; omega
    · intro i hi; simp only [mem_Icc] at hi; omega
    · intro j hj
      simp only [mem_Icc] at hj
      rw [pow_one, show p - (p - j) = j by omega]
  have htail : RatModEq p 1 (∑ i ∈ Icc 1 (k - 1), 1 / ((p - i : ℕ) : ℚ)) (-harmonic (k - 1)) := by
    unfold harmonic harmonicPow
    rw [← sum_neg_distrib]
    refine ratModEq_sum hp _ _ _ fun i hi => ?_
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hip : i ≤ p - 1 := by have := (mem_Icc.mp hi).2; omega
    simpa [pow_one] using ratModEq_inv_sub_neg hp hi1 hip
  have hzero := harmonic_p_sub_one_mod_p p hp hp3
  have hsub := ratModEq_sub hp hzero htail
  have hlhs : harmonic (p - 1) - ∑ i ∈ Icc 1 (k - 1), 1 / ((p - i : ℕ) : ℚ) = harmonic (p - k) := by
    linarith
  have hrhs : (0 : ℚ) - -harmonic (k - 1) = harmonic (k - 1) := by ring
  rwa [hlhs, hrhs] at hsub

/-- `H_{p - k - 1} ≡ H_k (mod p)` for `1 ≤ k ≤ p - 1` (`sorry`-free). -/
lemma harmonic_reflect_pred_mod_p (p k : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    RatModEq p 1 (harmonic (p - k - 1)) (harmonic k) := by
  have hstep1 : harmonic (p - k) = harmonic (p - k - 1) + 1 / ((p - k : ℕ) : ℚ) := by
    unfold harmonic harmonicPow
    have hIcc : Icc 1 (p - k) = insert (p - k) (Icc 1 (p - k - 1)) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hnot : (p - k) ∉ Icc 1 (p - k - 1) := by simp; omega
    rw [hIcc, sum_insert hnot, pow_one, add_comm]
  have hstep2 : harmonic k = harmonic (k - 1) + 1 / (k : ℚ) := by
    unfold harmonic harmonicPow
    have hIcc : Icc 1 k = insert k (Icc 1 (k - 1)) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hnot : k ∉ Icc 1 (k - 1) := by simp; omega
    rw [hIcc, sum_insert hnot, pow_one, add_comm]
  have h1 := harmonic_reflect_mod_p p k hp hp3 hk1 hkp
  have h2 := ratModEq_inv_sub_neg hp hk1 hkp
  have hsub := ratModEq_sub hp h1 h2
  have hlhs : harmonic (p - k) - 1 / ((p - k : ℕ) : ℚ) = harmonic (p - k - 1) := by linarith
  have hrhs : harmonic (k - 1) - -(1 / (k : ℚ)) = harmonic k := by linarith
  rwa [hlhs, hrhs] at hsub

/-! ### Derived congruences for `s_2, s_3, s_4` in Section 3 (`sorry`-free modulo Category A) -/

/-- Exact identity `s_4(p) = 2 * (s_1(p) + s_2(p))` for every odd `p` (`sorry`-free). -/
lemma s4_eq_two_mul_s1_add_s2 (p : ℕ) (hodd : p % 2 = 1) :
    s4 p = 2 * (s1 p + s2 p) := by
  unfold s4 s1 s2
  rw [← sum_add_distrib, mul_sum]
  have hterm : ∀ k ∈ Icc 1 (p - 1),
      2 * (harmonic (k - 1) / (k : ℚ) ^ 2 + (-1 : ℚ) ^ k * harmonic (k - 1) / (k : ℚ) ^ 2) =
      if Even k then harmonic (k - 1) / ((k / 2 : ℕ) : ℚ) ^ 2 else 0 := by
    intro k _
    by_cases he : Even k
    · rcases he with ⟨m, rfl⟩
      have hpow : (-1 : ℚ) ^ (m + m) = 1 := by
        rw [show m + m = 2 * m by omega, pow_mul]
        norm_num
      have hdiv : (m + m) / 2 = m := by omega
      rw [if_pos ⟨m, rfl⟩, hpow, hdiv]
      push_cast
      ring
    · rw [if_neg he]
      have hodd_k : Odd k := Nat.not_even_iff_odd.mp he
      have hpow : (-1 : ℚ) ^ k = -1 := Odd.neg_one_pow hodd_k
      rw [hpow]
      ring
  rw [sum_congr rfl hterm, ← sum_filter (p := Even)]
  symm
  refine sum_nbij' (fun k => k / 2) (fun m => 2 * m) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk ⊢
    rcases hk.2 with ⟨m, rfl⟩
    constructor <;> omega
  · intro m hm
    simp only [mem_filter, mem_Icc] at hm ⊢
    refine ⟨⟨by omega, by omega⟩, ⟨m, by ring⟩⟩
  · intro k hk
    simp only [mem_filter] at hk
    rcases hk.2 with ⟨m, rfl⟩
    omega
  · intro m _
    omega
  · intro k hk
    simp only [mem_filter] at hk
    rcases hk.2 with ⟨m, rfl⟩
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv]
    congr 2 <;> omega

/-- Exact alternating cubic sum identity:
`∑_{k=1}^{p-1} (-1)^k / k^3 = (1/4) H_{(p-1)/2}^{(3)} - H_{p-1}^{(3)}` for odd `p` (`sorry`-free). -/
lemma alt_harmonicPow_cube_eq (p : ℕ) (hodd : p % 2 = 1) :
    ∑ k ∈ Icc 1 (p - 1), (-1 : ℚ) ^ k / (k : ℚ) ^ 3 =
      (1 / 4 : ℚ) * harmonicPow 3 ((p - 1) / 2) - harmonicPow 3 (p - 1) := by
  have hadd : (∑ k ∈ Icc 1 (p - 1), (-1 : ℚ) ^ k / (k : ℚ) ^ 3) + harmonicPow 3 (p - 1) =
      (1 / 4 : ℚ) * harmonicPow 3 ((p - 1) / 2) := by
    unfold harmonicPow
    rw [← sum_add_distrib, mul_sum]
    have hterm : ∀ k ∈ Icc 1 (p - 1),
        (-1 : ℚ) ^ k / (k : ℚ) ^ 3 + 1 / (k : ℚ) ^ 3 =
        if Even k then (1 / 4 : ℚ) * (1 / ((k / 2 : ℕ) : ℚ) ^ 3) else 0 := by
      intro k _
      by_cases he : Even k
      · rcases he with ⟨m, rfl⟩
        have hpow : (-1 : ℚ) ^ (m + m) = 1 := by
          rw [show m + m = 2 * m by omega, pow_mul]; norm_num
        have hdiv : (m + m) / 2 = m := by omega
        rw [if_pos ⟨m, rfl⟩, hpow, hdiv]
        push_cast; ring
      · rw [if_neg he, Odd.neg_one_pow (Nat.not_even_iff_odd.mp he)]
        ring
    rw [sum_congr rfl hterm, ← sum_filter (p := Even)]
    symm
    refine sum_nbij' (fun m => 2 * m) (fun k => k / 2) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_filter, mem_Icc] at hm ⊢; exact ⟨⟨by omega, by omega⟩, ⟨m, by omega⟩⟩
    · intro k hk; simp only [mem_filter, mem_Icc] at hk ⊢; rcases hk.2 with ⟨m, rfl⟩; omega
    · intro m _; omega
    · intro k hk; simp only [mem_filter] at hk; rcases hk.2 with ⟨m, rfl⟩; omega
    · intro m _; rw [show (2 * m) / 2 = m by omega]
  linarith

/-- `s_2(p) ≡ (1/4) B_{p-3} (mod p)` for prime `p > 5` (`sorry`-free modulo `sun_H_half_cube`). -/
lemma s2_cong (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 1 (s2 p) ((1 / 4 : ℚ) * bernoulli (p - 3)) := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hneg_p : (-1 : ℚ) ^ p = -1 := Odd.neg_one_pow (hp.odd_of_ne_two (by omega))
  -- Step 1: Substitute `k ↦ p - k` in `s2 p`
  have hs2_refl : s2 p =
      ∑ k ∈ Icc 1 (p - 1), -((-1 : ℚ) ^ k) * harmonic (p - k - 1) * (1 / ((p - k : ℕ) : ℚ) ^ 2) := by
    unfold s2
    refine sum_nbij' (fun k => p - k) (fun k => p - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro k hk
      simp only [mem_Icc] at hk
      have hsign : (-1 : ℚ) ^ (p - k) = -((-1 : ℚ) ^ k) := by
        have h1 : (-1 : ℚ) ^ (p - k) * (-1 : ℚ) ^ k = (-1 : ℚ) ^ p := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ p)]
        have h2 : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by rw [← mul_pow]; norm_num
        rw [hneg_p] at h1
        calc
          (-1 : ℚ) ^ (p - k) = (-1 : ℚ) ^ (p - k) * ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) := by rw [h2, mul_one]
          _ = ((-1 : ℚ) ^ (p - k) * (-1 : ℚ) ^ k) * (-1 : ℚ) ^ k := by ring
          _ = -((-1 : ℚ) ^ k) := by rw [h1]; ring
      rw [show p - (p - k) = k by omega, hsign]
      ring
  -- Step 2: `s2 p ≡ -s2 p - ∑ (-1)^k / k^3 (mod p)`
  have hcong1 : RatModEq p 1 (s2 p)
      (-s2 p - ∑ k ∈ Icc 1 (p - 1), (-1 : ℚ) ^ k / (k : ℚ) ^ 3) := by
    rw [hs2_refl]
    have hrhs_sum : -s2 p - ∑ k ∈ Icc 1 (p - 1), (-1 : ℚ) ^ k / (k : ℚ) ^ 3 =
        ∑ k ∈ Icc 1 (p - 1), -((-1 : ℚ) ^ k) * harmonic k * (1 / (k : ℚ) ^ 2) := by
      unfold s2
      rw [← sum_neg_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hstep : harmonic k = harmonic (k - 1) + 1 / (k : ℚ) := by
        unfold harmonic harmonicPow
        have hIcc : Icc 1 k = insert k (Icc 1 (k - 1)) := by
          ext j; simp only [mem_Icc, mem_insert]; omega
        have hnot : k ∉ Icc 1 (k - 1) := by simp; omega
        rw [hIcc, sum_insert hnot, pow_one, add_comm]
      rw [hstep]
      ring
    have hrhs_eq : (-∑ k ∈ Icc 1 (p - 1), -(-1 : ℚ) ^ k * harmonic (p - k - 1) *
          (1 / ((p - k : ℕ) : ℚ) ^ 2)) -
        ∑ k ∈ Icc 1 (p - 1), (-1 : ℚ) ^ k / (k : ℚ) ^ 3 =
        ∑ k ∈ Icc 1 (p - 1), -((-1 : ℚ) ^ k) * harmonic k * (1 / (k : ℚ) ^ 2) := by
      rw [← hs2_refl]; exact hrhs_sum
    rw [hrhs_eq]
    refine ratModEq_sum hp _ _ _ fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkp : k ≤ p - 1 := (mem_Icc.mp hk).2
    have hnd1 : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hH := harmonic_reflect_pred_mod_p p k hp (by omega) hk1 hkp
    have hsq := ratModEq_inv_sq_sub hp hk1 hkp
    have hsign_int : IsPIntegral p (-((-1 : ℚ) ^ k)) :=
      isPIntegral_neg (isPIntegral_pow hp (isPIntegral_intCast hp (-1)) k)
    have hH_int : IsPIntegral p (harmonic (p - k - 1)) :=
      isPIntegral_harmonic hp (by omega)
    have hsq_int : IsPIntegral p (1 / (k : ℚ) ^ 2) := by
      simpa [one_div, inv_pow] using isPIntegral_pow hp (isPIntegral_inv_nat hp hnd1) 2
    have hprod := ratModEq_mul hp hH_int hsq_int hH hsq
    have hmul := ratModEq_mul_left hp hsign_int hprod
    simpa [mul_assoc] using hmul
  -- Step 3: Evaluate `-∑ (-1)^k / k^3 ≡ (1/2) B_{p-3} (mod p)`
  have halt : RatModEq p 1 (∑ k ∈ Icc 1 (p - 1), (-1 : ℚ) ^ k / (k : ℚ) ^ 3)
      (-(1 / 2 : ℚ) * bernoulli (p - 3)) := by
    rw [alt_harmonicPow_cube_eq p hodd]
    have hinv4 : IsPIntegral p (1 / 4 : ℚ) := by
      simpa [one_div] using isPIntegral_inv_nat hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) : ¬ p ∣ 4)
    have h1 := ratModEq_mul_left hp hinv4 (sun_H_half_cube p hp hp5)
    have h2 := harmonicPow_cube_mod_p p hp (by omega)
    have hsub := ratModEq_sub hp h1 h2
    have hrhs : (1 / 4 : ℚ) * (-2 * bernoulli (p - 3)) - 0 = -(1 / 2 : ℚ) * bernoulli (p - 3) := by ring
    rwa [hrhs] at hsub
  -- Step 4: Combine `2 * s2 p ≡ (1/2) B_{p-3} (mod p)` and divide by `2`
  have h2s2 : RatModEq p 1 (2 * s2 p) ((1 / 2 : ℚ) * bernoulli (p - 3)) := by
    have hadd := ratModEq_add hp hcong1 (ratModEq_refl p 1 hp (s2 p))
    have hadd' : RatModEq p 1 (2 * s2 p) (-(∑ k ∈ Icc 1 (p - 1), (-1 : ℚ) ^ k / (k : ℚ) ^ 3)) := by
      have hlhs : s2 p + s2 p = 2 * s2 p := by ring
      have hrhs : -s2 p - ∑ k ∈ Icc 1 (p - 1), (-1 : ℚ) ^ k / (k : ℚ) ^ 3 + s2 p =
          -(∑ k ∈ Icc 1 (p - 1), (-1 : ℚ) ^ k / (k : ℚ) ^ 3) := by ring
      rwa [hlhs, hrhs] at hadd
    have hneg_alt : RatModEq p 1 (-(∑ k ∈ Icc 1 (p - 1), (-1 : ℚ) ^ k / (k : ℚ) ^ 3))
        ((1 / 2 : ℚ) * bernoulli (p - 3)) := by
      have h := ratModEq_mul_left hp (isPIntegral_intCast hp (-1)) halt
      simpa [neg_mul] using h
    exact ratModEq_trans hp hadd' hneg_alt
  have hinv2 : IsPIntegral p ((2 : ℕ) : ℚ)⁻¹ :=
    isPIntegral_inv_nat hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hfin := ratModEq_mul_left hp hinv2 h2s2
  have hlhs : ((2 : ℕ) : ℚ)⁻¹ * (2 * s2 p) = s2 p := by ring
  have hrhs : ((2 : ℕ) : ℚ)⁻¹ * ((1 / 2 : ℚ) * bernoulli (p - 3)) =
      (1 / 4 : ℚ) * bernoulli (p - 3) := by ring
  rwa [hlhs, hrhs] at hfin

/-- `s_4(p) ≡ (5/2) B_{p-3} (mod p)` for prime `p > 5` (`sorry`-free modulo Category A). -/
lemma s4_cong (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 1 (s4 p) ((5 / 2 : ℚ) * bernoulli (p - 3)) := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  rw [s4_eq_two_mul_s1_add_s2 p hodd]
  have hsum := ratModEq_add hp (sun_tauraso_s1 p hp hp5) (s2_cong p hp hp5)
  have htwo : IsPIntegral p (2 : ℚ) := isPIntegral_natCast hp 2
  have hmul := ratModEq_mul_left hp htwo hsum
  have hrhs : (2 : ℚ) * (bernoulli (p - 3) + (1 / 4 : ℚ) * bernoulli (p - 3)) =
      (5 / 2 : ℚ) * bernoulli (p - 3) := by ring
  rwa [hrhs] at hmul

/-- `s_3(p) ≡ (3/2) B_{p-3} (mod p)` for prime `p > 5` (`sorry`-free modulo Category A). -/
lemma s3_cong (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 1 (s3 p) ((3 / 2 : ℚ) * bernoulli (p - 3)) := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  -- Split `s1 p = s3 p + ∑_{m=1}^{(p-1)/2} H_{p-m-1} / (p-m)^2`
  have hs1_split : s1 p =
      s3 p + ∑ m ∈ Icc 1 ((p - 1) / 2), harmonic (p - m - 1) * (1 / ((p - m : ℕ) : ℚ) ^ 2) := by
    unfold s1 s3
    have hdisj : Disjoint (Icc 1 ((p - 1) / 2)) (Icc ((p - 1) / 2 + 1) (p - 1)) := by
      rw [disjoint_left]
      intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
    have hunion : Icc 1 (p - 1) = Icc 1 ((p - 1) / 2) ∪ Icc ((p - 1) / 2 + 1) (p - 1) := by
      ext x; simp only [mem_Icc, mem_union]; omega
    rw [hunion, sum_union hdisj]
    congr 1
    refine sum_nbij' (fun k => p - k) (fun m => p - m) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro m hm; simp only [mem_Icc] at hm ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro m hm; simp only [mem_Icc] at hm; omega
    · intro k hk
      simp only [mem_Icc] at hk
      rw [show p - (p - k) = k by omega]
      ring
  -- Second half is congruent to `s3 p + H_{(p-1)/2}^{(3)}` mod `p`
  have hhalf : RatModEq p 1
      (∑ m ∈ Icc 1 ((p - 1) / 2), harmonic (p - m - 1) * (1 / ((p - m : ℕ) : ℚ) ^ 2))
      (s3 p + harmonicPow 3 ((p - 1) / 2)) := by
    have hrhs_sum : s3 p + harmonicPow 3 ((p - 1) / 2) =
        ∑ m ∈ Icc 1 ((p - 1) / 2), harmonic m * (1 / (m : ℚ) ^ 2) := by
      unfold s3 harmonicPow
      rw [← sum_add_distrib]
      refine sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
      have hstep : harmonic m = harmonic (m - 1) + 1 / (m : ℚ) := by
        unfold harmonic harmonicPow
        have hIcc : Icc 1 m = insert m (Icc 1 (m - 1)) := by
          ext j; simp only [mem_Icc, mem_insert]; omega
        have hnot : m ∉ Icc 1 (m - 1) := by simp; omega
        rw [hIcc, sum_insert hnot, pow_one, add_comm]
      rw [hstep]; ring
    rw [hrhs_sum]
    refine ratModEq_sum hp _ _ _ fun m hm => ?_
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hmp : m ≤ p - 1 := by have := (mem_Icc.mp hm).2; omega
    have hnd1 : ¬ p ∣ m := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hH := harmonic_reflect_pred_mod_p p m hp (by omega) hm1 hmp
    have hsq := ratModEq_inv_sq_sub hp hm1 hmp
    have hH_int : IsPIntegral p (harmonic (p - m - 1)) := isPIntegral_harmonic hp (by omega)
    have hsq_int : IsPIntegral p (1 / (m : ℚ) ^ 2) := by
      simpa [one_div, inv_pow] using isPIntegral_pow hp (isPIntegral_inv_nat hp hnd1) 2
    exact ratModEq_mul hp hH_int hsq_int hH hsq
  -- Hence `B_{p-3} ≡ s1 p ≡ 2 s3 p - 2 B_{p-3} (mod p)`
  have hs1_cong : RatModEq p 1 (s1 p) (2 * s3 p - 2 * bernoulli (p - 3)) := by
    rw [hs1_split]
    have h1 := ratModEq_add hp (ratModEq_refl p 1 hp (s3 p)) hhalf
    have h2 := ratModEq_add hp (ratModEq_refl p 1 hp (2 * s3 p)) (sun_H_half_cube p hp hp5)
    have h1' : RatModEq p 1
        (s3 p + ∑ m ∈ Icc 1 ((p - 1) / 2), harmonic (p - m - 1) * (1 / ((p - m : ℕ) : ℚ) ^ 2))
        (2 * s3 p + harmonicPow 3 ((p - 1) / 2)) := by
      have : s3 p + (s3 p + harmonicPow 3 ((p - 1) / 2)) =
          2 * s3 p + harmonicPow 3 ((p - 1) / 2) := by ring
      rwa [this] at h1
    have htrans := ratModEq_trans hp h1' h2
    have hrhs : 2 * s3 p + -2 * bernoulli (p - 3) = 2 * s3 p - 2 * bernoulli (p - 3) := by ring
    rwa [hrhs] at htrans
  have h2s3_sub : RatModEq p 1 (2 * s3 p - 2 * bernoulli (p - 3)) (bernoulli (p - 3)) :=
    ratModEq_trans hp (ratModEq_symm hs1_cong) (sun_tauraso_s1 p hp hp5)
  have h2s3 : RatModEq p 1 (2 * s3 p) (3 * bernoulli (p - 3)) := by
    have h := ratModEq_add hp h2s3_sub (ratModEq_refl p 1 hp (2 * bernoulli (p - 3)))
    have hlhs : 2 * s3 p - 2 * bernoulli (p - 3) + 2 * bernoulli (p - 3) = 2 * s3 p := by ring
    have hrhs : bernoulli (p - 3) + 2 * bernoulli (p - 3) = 3 * bernoulli (p - 3) := by ring
    rwa [hlhs, hrhs] at h
  have hinv2 : IsPIntegral p ((2 : ℕ) : ℚ)⁻¹ :=
    isPIntegral_inv_nat hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hfin := ratModEq_mul_left hp hinv2 h2s3
  have hlhs : ((2 : ℕ) : ℚ)⁻¹ * (2 * s3 p) = s3 p := by ring
  have hrhs : ((2 : ℕ) : ℚ)⁻¹ * (3 * bernoulli (p - 3)) = (3 / 2 : ℚ) * bernoulli (p - 3) := by ring
  rwa [hlhs, hrhs] at hfin

/-- Combined Section 3 harmonic sum: `s_4(p) - 2 s_3(p) ≡ -(1/2) B_{p-3} (mod p)`
(`sorry`-free modulo Category A). -/
lemma s4_sub_two_s3_cong (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 1 (s4 p - 2 * s3 p) (-(1 / 2 : ℚ) * bernoulli (p - 3)) := by
  have htwo : IsPIntegral p (2 : ℚ) := isPIntegral_natCast hp 2
  have h2s3 := ratModEq_mul_left hp htwo (s3_cong p hp hp5)
  have hsub := ratModEq_sub hp (s4_cong p hp hp5) h2s3
  have hrhs : (5 / 2 : ℚ) * bernoulli (p - 3) - 2 * ((3 / 2 : ℚ) * bernoulli (p - 3)) =
      -(1 / 2 : ℚ) * bernoulli (p - 3) := by ring
  rwa [hrhs] at hsub

end SunFranel
