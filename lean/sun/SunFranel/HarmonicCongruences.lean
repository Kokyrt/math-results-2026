import Mathlib.NumberTheory.Bernoulli
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import SunFranel.Basic

/-!
# Stage 4: Classical Harmonic-Number Congruences (Glaisher, Z.-H. Sun, Sun–Tauraso)

Per the specification, classical harmonic-number congruences not currently in Mathlib are
**NOT** declared as `axiom`s; instead they are declared as explicit unproved lemmas (`sorry`)
with full bibliographic references:

1. `glaisher_H_sq`: `H_{p-1}^{(2)} ≡ (2/3) p B_{p-3} (mod p^2)` (Z.-H. Sun 2000, Cor. 5.1).
2. `sun_H_half_sq`: `H_{(p-1)/2}^{(2)} ≡ (7/3) p B_{p-3} (mod p^2)` (Z.-H. Sun 2000, Cor. 5.2).
3. `sun_H_half_cube`: `H_{(p-1)/2}^{(3)} ≡ -2 B_{p-3} (mod p)` (Z.-H. Sun 2000, Cor. 5.2).
4. `sun_tauraso_s1`: `s_1 := ∑_{k=1}^{p-1} H_{k-1} / k^2 ≡ B_{p-3} (mod p)` (Sun 2012, Rem. 1.1).

From these four inputs (plus elementary `k ↦ p - k` reflection congruences), Section 3
derives the auxiliary sums `s_2, s_3, s_4` and `s_4 - 2 s_3 ≡ -(1/2) B_{p-3} (mod p)`.
-/

namespace SunFranel

open Finset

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

/-! ### The 4 classical harmonic-number congruences in Eq. (3.2) (NOT in Mathlib; explicit `sorry`) -/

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

/-! ### Elementary `p`-adic reflection congruences (explicit `sorry` targets) -/

/-- `H_{p-1} ≡ 0 (mod p)` for prime `p > 3` (by pairing `k` and `p - k`). -/
lemma harmonic_p_sub_one_mod_p (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    RatModEq p 1 (harmonic (p - 1)) 0 := by
  sorry

/-- `H_{p-1}^{(3)} ≡ 0 (mod p)` for prime `p > 3` (by substituting `k ↦ p - k`). -/
lemma harmonicPow_cube_mod_p (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    RatModEq p 1 (harmonicPow 3 (p - 1)) 0 := by
  sorry

/-- `H_{p-k} ≡ H_{k-1} (mod p)` for `1 ≤ k ≤ p - 1` (from `H_{p-1} ≡ 0 (mod p)`). -/
lemma harmonic_reflect_mod_p (p k : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    RatModEq p 1 (harmonic (p - k)) (harmonic (k - 1)) := by
  sorry

/-! ### Derived congruences for `s_2, s_3, s_4` in Section 3 -/

/-- Exact identity `s_4(p) = 2 * (s_1(p) + s_2(p))` for every odd `p` (`sorry`-free). -/
lemma s4_eq_two_mul_s1_add_s2 (p : ℕ) (hodd : p % 2 = 1) :
    s4 p = 2 * (s1 p + s2 p) := by
  unfold s4 s1 s2
  rw [← sum_add_distrib, mul_sum]
  -- For `k = 2m` (even), `(1 + (-1)^k) = 2` so `2 * (2 * H_{2m-1} / (2m)^2) = H_{2m-1} / m^2`.
  -- For `k = 2m - 1` (odd), `(1 + (-1)^k) = 0`.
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
  refine sum_nbij' (fun m => 2 * m) (fun k => k / 2) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter, mem_Icc] at hm ⊢
    refine ⟨⟨by omega, by omega⟩, ⟨m, by omega⟩⟩
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk ⊢
    rcases hk.2 with ⟨m, rfl⟩
    omega
  · intro m _
    omega
  · intro k hk
    simp only [mem_filter] at hk
    rcases hk.2 with ⟨m, rfl⟩
    omega
  · intro m _
    have hdiv : (2 * m) / 2 = m := by omega
    rw [hdiv]

/-- `s_2(p) ≡ (1/4) B_{p-3} (mod p)` for prime `p > 5`. -/
lemma s2_cong (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 1 (s2 p) ((1 / 4 : ℚ) * bernoulli (p - 3)) := by
  -- Follows from substituting `k ↦ p - k` in `s_2`, using `harmonic_reflect_mod_p`,
  -- `harmonicPow_cube_mod_p`, and `sun_H_half_cube`.
  sorry

/-- `s_4(p) ≡ (5/2) B_{p-3} (mod p)` for prime `p > 5`.
Proved from `s4_eq_two_mul_s1_add_s2`, `sun_tauraso_s1`, and `s2_cong` (`sorry`-free). -/
lemma s4_cong (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 1 (s4 p) ((5 / 2 : ℚ) * bernoulli (p - 3)) := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  rw [s4_eq_two_mul_s1_add_s2 p hodd]
  have hsum := ratModEq_add hp (sun_tauraso_s1 p hp hp5) (s2_cong p hp hp5)
  have htwo : IsPIntegral p (2 : ℚ) := by
    unfold IsPIntegral
    norm_num [hp.not_dvd_one]
  have hmul := ratModEq_mul_left hp htwo hsum
  have hrhs : (2 : ℚ) * (bernoulli (p - 3) + (1 / 4 : ℚ) * bernoulli (p - 3)) =
      (5 / 2 : ℚ) * bernoulli (p - 3) := by ring
  rwa [hrhs] at hmul

/-- `s_3(p) ≡ (3/2) B_{p-3} (mod p)` for prime `p > 5`. -/
lemma s3_cong (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 1 (s3 p) ((3 / 2 : ℚ) * bernoulli (p - 3)) := by
  -- Follows from splitting `s_1(p)` at `(p - 1)/2`, substituting `k = p - m` in the second half,
  -- using `harmonic_reflect_mod_p`, `sun_tauraso_s1`, and `sun_H_half_cube`.
  sorry

/-- Combined Section 3 harmonic sum: `s_4(p) - 2 s_3(p) ≡ -(1/2) B_{p-3} (mod p)` (`sorry`-free
modulo `s4_cong` and `s3_cong`). -/
lemma s4_sub_two_s3_cong (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    RatModEq p 1 (s4 p - 2 * s3 p) (-(1 / 2 : ℚ) * bernoulli (p - 3)) := by
  have htwo : IsPIntegral p (2 : ℚ) := by
    unfold IsPIntegral
    norm_num [hp.not_dvd_one]
  have h2s3 := ratModEq_mul_left hp htwo (s3_cong p hp hp5)
  have hsub := ratModEq_sub hp (s4_cong p hp hp5) h2s3
  have hrhs : (5 / 2 : ℚ) * bernoulli (p - 3) - 2 * ((3 / 2 : ℚ) * bernoulli (p - 3)) =
      -(1 / 2 : ℚ) * bernoulli (p - 3) := by ring
  rwa [hrhs] at hsub

end SunFranel
