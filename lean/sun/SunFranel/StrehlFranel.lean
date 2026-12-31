import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import SunFranel.Basic

/-!
# Stage 3a: Strehl–Franel Identity (Lemma 2.1) and Summation Interchange (Eq. (2.1))

All results in this file are proved **without `sorry`**:
* `choose_mul_symm` — binomial absorption + symmetry without `ℕ`-subtraction edge cases.
* `macmahon_identity` — `∑_k C(n, k)^3 = ∑_k C(n, k)^2 * C(2k, n)` via Chu–Vandermonde.
* `strehl_termwise` — `C(n, k)^2 * C(2k, n) = C(2k, k) * C(n, k) * C(k, n - k)`.
* `strehl_franel` (Lemma 2.1) — `f_n = ∑_{k=0}^n C(2k, k) * C(n, k) * C(k, n - k)`.
* `franelSum_swap` (Eq. (2.1)) — interchanging the order of summation in `S_r(p)`.
-/

namespace SunFranel

open Finset

/-- For `j ≤ n` and `k ≤ n`,
`C(n, k) * C(k, j) = C(n, j) * C(n - j, n - k)`.
Both sides vanish automatically when `k < j`. -/
lemma choose_mul_symm {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) :
    n.choose k * k.choose j = n.choose j * (n - j).choose (n - k) := by
  by_cases hjk : j ≤ k
  · have h1 : n.choose k * k.choose j = n.choose j * (n - j).choose (k - j) := by
      rw [Nat.choose_mul hjk]
    have h2 : (n - j).choose (k - j) = (n - j).choose (n - k) := by
      have hsub : n - j - (k - j) = n - k := by omega
      rw [← hsub]
      exact (Nat.choose_symm (by omega)).symm
    rw [h1, h2]
  · have hlt1 : k < j := by omega
    have hlt2 : n - j < n - k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
    simp

/-- Chu–Vandermonde in symmetric `range (n + 1)` form:
`∑_{s=0}^n C(n - j, s) * C(j, s) = C(n, j)` for `j ≤ n`. -/
lemma chu_vandermonde_symm {n j : ℕ} (hj : j ≤ n) :
    ∑ s ∈ range (n + 1), (n - j).choose s * j.choose s = n.choose j := by
  have hsplit : n = (n - j) + j := by omega
  have hcv := Nat.add_choose_eq (n - j) j j
  rw [← hsplit] at hcv
  rw [hcv]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (n - j).choose a * j.choose b) j]
  have hsymm : ∑ s ∈ range (j + 1), (n - j).choose s * j.choose (j - s) =
      ∑ s ∈ range (j + 1), (n - j).choose s * j.choose s := by
    refine sum_congr rfl fun s hs => ?_
    have hsj : s ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hs)
    rw [Nat.choose_symm hsj]
  rw [hsymm]
  symm
  refine sum_subset (range_mono (by omega : j + 1 ≤ n + 1)) ?_
  intro s hs hns
  have hgt : j < s := by
    simp only [mem_range] at hs hns
    omega
  rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]

/-- MacMahon's identity:
`∑_{k=0}^n C(n, k)^3 = ∑_{k=0}^n C(n, k)^2 * C(2k, n)`. -/
lemma macmahon_identity (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k) ^ 3 =
    ∑ k ∈ range (n + 1), (n.choose k) ^ 2 * (2 * k).choose n := by
  -- Expand C(2k, n) = ∑_{j=0}^n C(k, j) * C(k, n - j) via Chu–Vandermonde
  have h2k : ∀ k : ℕ, (2 * k).choose n =
      ∑ j ∈ range (n + 1), k.choose j * k.choose (n - j) := by
    intro k
    have h := Nat.add_choose_eq k k n
    rw [show k + k = 2 * k by omega] at h
    rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => k.choose a * k.choose b) n]
  symm
  calc
    ∑ k ∈ range (n + 1), (n.choose k) ^ 2 * (2 * k).choose n
        = ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1),
            (n.choose k * k.choose j) * (n.choose k * k.choose (n - j)) := by
          refine sum_congr rfl fun k _ => ?_
          rw [h2k k, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          ring
    _ = ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
          (n.choose k * k.choose j) * (n.choose k * k.choose (n - j)) := sum_comm
    _ = ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
          (n.choose j) ^ 2 * ((n - j).choose (n - k) * j.choose (n - k)) := by
          refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
          have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
          have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have h1 := choose_mul_symm hj' hk'
          have h2 := choose_mul_symm (show n - j ≤ n by omega) hk'
          rw [Nat.choose_symm hj', show n - (n - j) = j by omega] at h2
          rw [h1, h2]
          ring
    _ = ∑ j ∈ range (n + 1), (n.choose j) ^ 2 *
          ∑ s ∈ range (n + 1), (n - j).choose s * j.choose s := by
          refine sum_congr rfl fun j _ => ?_
          rw [← mul_sum]
          congr 1
          exact sum_range_reflect (fun s => (n - j).choose s * j.choose s) (n + 1)
    _ = ∑ j ∈ range (n + 1), (n.choose j) ^ 3 := by
          refine sum_congr rfl fun j hj => ?_
          have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
          rw [chu_vandermonde_symm hj']
          ring

/-- Termwise identity in Lemma 2.1:
`C(n, k)^2 * C(2k, n) = C(2k, k) * C(n, k) * C(k, n - k)` for all `n, k : ℕ`. -/
lemma strehl_termwise (n k : ℕ) :
    (n.choose k) ^ 2 * (2 * k).choose n =
    (2 * k).choose k * n.choose k * k.choose (n - k) := by
  by_cases hkn : k ≤ n
  · by_cases hn2k : n ≤ 2 * k
    · -- Nonzero region: `0 ≤ n - k ≤ k ≤ n ≤ 2k`
      have h1 : (2 * k).choose n * n.choose k = (2 * k).choose k * (2 * k - k).choose (n - k) := by
        -- Use `Nat.choose_mul` with `k ≤ n ≤ 2k`
        rw [Nat.choose_mul hkn]
      have h2 : 2 * k - k = k := by omega
      rw [h2] at h1
      calc
        (n.choose k) ^ 2 * (2 * k).choose n
            = n.choose k * ((2 * k).choose n * n.choose k) := by ring
        _ = n.choose k * ((2 * k).choose k * k.choose (n - k)) := by rw [h1]
        _ = (2 * k).choose k * n.choose k * k.choose (n - k) := by ring
    · -- `2k < n`, hence `k < n - k`
      have hlt1 : 2 * k < n := by omega
      have hlt2 : k < n - k := by omega
      rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
      simp
  · -- `n < k`, so `n.choose k = 0`
    have hlt : n < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

/-- **Lemma 2.1 (Strehl–Franel identity)**:
For every `n : ℕ`, `f_n = ∑_{k=0}^n C(2k, k) * C(n, k) * C(k, n - k)`. -/
theorem strehl_franel (n : ℕ) :
    franel n = ∑ k ∈ range (n + 1), (2 * k).choose k * n.choose k * k.choose (n - k) := by
  unfold franel
  rw [macmahon_identity n]
  exact sum_congr rfl fun k _ => strehl_termwise n k

/-- **Equation (2.1)**: Substituting Lemma 2.1 into `S_r(p)`, interchanging the order of
summation, and putting `j = n - k`. -/
theorem franelSum_swap (r p : ℕ) :
    franelSum r p =
    ∑ k ∈ Icc 1 (p - 1), ((2 * k).choose k : ℚ) *
      ∑ j ∈ range (min k (p - 1 - k) + 1),
        ((-1 : ℚ) ^ (k + j) / ((k + j : ℚ) ^ r)) *
          (((k + j).choose k : ℚ) * (k.choose j : ℚ)) := by
  unfold franelSum
  -- Step 1: Replace `franel n` by `strehl_franel n` and drop the `k = 0` term (since `n ≥ 1` gives `0.choose n = 0`)
  have h1 : ∀ n ∈ Icc 1 (p - 1),
      ((-1 : ℚ) ^ n / (n : ℚ) ^ r) * (franel n : ℚ) =
      ∑ k ∈ Icc 1 (p - 1),
        if k ≤ n ∧ n - k ≤ k then
          ((-1 : ℚ) ^ n / (n : ℚ) ^ r) *
            (((2 * k).choose k : ℚ) * ((n.choose k : ℚ) * (k.choose (n - k) : ℚ)))
        else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hnp : n ≤ p - 1 := (mem_Icc.mp hn).2
    rw [strehl_franel n, Nat.cast_sum, mul_sum]
    have hsplit : ∑ k ∈ range (n + 1),
        ((-1 : ℚ) ^ n / (n : ℚ) ^ r) *
          (((2 * k).choose k * n.choose k * k.choose (n - k) : ℕ) : ℚ) =
      ∑ k ∈ Icc 1 (p - 1),
        if k ≤ n ∧ n - k ≤ k then
          ((-1 : ℚ) ^ n / (n : ℚ) ^ r) *
            (((2 * k).choose k : ℚ) * ((n.choose k : ℚ) * (k.choose (n - k) : ℚ)))
        else 0 := by
      -- Restrict both sums to `{k | 1 ≤ k ∧ k ≤ n ∧ n - k ≤ k}` where the summand is nonzero
      have hzero_left : ∀ k ∈ range (n + 1), ¬ (1 ≤ k ∧ k ≤ n ∧ n - k ≤ k) →
          ((-1 : ℚ) ^ n / (n : ℚ) ^ r) *
            (((2 * k).choose k * n.choose k * k.choose (n - k) : ℕ) : ℚ) = 0 := by
        intro k hk hnot
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        by_cases hk0 : k = 0
        · subst hk0
          have h0 : (0 : ℕ).choose n = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [h0]
        · have hgt : k < n - k := by omega
          rw [Nat.choose_eq_zero_of_lt hgt]
          simp
      rw [← sum_filter_of_ne (fun k hk hne => by
        by_contra hnot; exact hne (hzero_left k hk hnot))]
      rw [← sum_filter (p := fun k => k ≤ n ∧ n - k ≤ k)]
      refine sum_congr ?_ (fun k _ => by push_cast; ring)
      ext k
      simp only [mem_filter, mem_range, mem_Icc]
      omega
    exact hsplit
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
  have hkp : k ≤ p - 1 := (mem_Icc.mp hk).2
  rw [mul_sum]
  rw [← sum_filter (p := fun n => k ≤ n ∧ n - k ≤ k)]
  -- Reindex `n ∈ filter (k ≤ n ∧ n - k ≤ k) (Icc 1 (p-1))` via `j = n - k ∈ range (min k (p-1-k) + 1)`
  refine sum_nbij' (fun n => n - k) (fun j => k + j) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_Icc, mem_range] at hn ⊢
    omega
  · intro j hj
    simp only [mem_filter, mem_Icc, mem_range] at hj ⊢
    omega
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    omega
  · intro j _
    omega
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    have hkn : k + (n - k) = n := by omega
    have hn' : (n : ℚ) = (k : ℚ) + ((n - k : ℕ) : ℚ) := by exact_mod_cast hkn.symm
    rw [hn', ← hkn]
    simp only [Nat.add_sub_cancel_left]
    ring

end SunFranel
