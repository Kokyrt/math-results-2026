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

Category C `sorry`s eliminated in this file (6/6):
* `F_k_poly_identity` (Lemma 2.2 polynomial identity via Lagrange interpolation in `ℚ[X]`)
* `I_2_eq` (Lemma 2.2 second part via formal derivative of `F_k_poly_identity` at `0`)
* `franelSum_tail_split` (Eq. (2.3))
* `S1_eq_T0_add_T1` (Section 5 decomposition `S_1 = T_0 + T_1`)
* `R_m_partial_fraction` (Lemma 5.1 part 1 via polynomial interpolation in `ℚ[X]`)
* `sum_c_coeff_eq_zero` (Lemma 5.1 part 2 via `coeff m` comparison)

Remaining `sorry`s in this file (Category B only — 2):
* `A_sum_eval`, `B_sum_eval` (Lemma 5.2 general `m`).
-/

namespace SunFranel

open Finset Polynomial

/-! ### Polynomial & factorial helpers (`sorry`-free) -/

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
    simpa using Multiset.card_le_card ((Multiset.le_iff_subset s.nodup).mpr hroots)
  have hbound : (P - Q).roots.card ≤ (P - Q).natDegree := card_roots' (P - Q)
  omega

/-- Product of `X + C (f i)` over `s` has `natDegree ≤ s.card`. -/
lemma natDegree_prod_X_add_C_le {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    (∏ i ∈ s, (X + C (f i))).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha]
    calc
      ((X + C (f a)) * ∏ i ∈ s, (X + C (f i))).natDegree
          ≤ (X + C (f a)).natDegree + (∏ i ∈ s, (X + C (f i))).natDegree := natDegree_mul_le
      _ ≤ 1 + s.card := by
          have h1 : (X + C (f a)).natDegree ≤ 1 := by
            calc
              (X + C (f a)).natDegree ≤ max X.natDegree (C (f a)).natDegree := natDegree_add_le _ _
              _ ≤ 1 := by simp
          omega
      _ = s.card + 1 := by omega

/-- Product of `X + C (f i)` over `s` is monic of `natDegree = s.card`. -/
lemma prod_X_add_C_monic_and_deg {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    (∏ i ∈ s, (X + C (f i))).Monic ∧ (∏ i ∈ s, (X + C (f i))).natDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hlin : (X + C (f a)).Monic := monic_X_add_C (f a)
    have hlin_deg : (X + C (f a)).natDegree = 1 := natDegree_X_add_C (f a)
    rw [prod_insert ha, card_insert_of_notMem ha]
    refine ⟨hlin.mul ih.1, ?_⟩
    rw [hlin.natDegree_mul ih.1, hlin_deg, ih.2]
    omega

/-- `∏ i ∈ range m, ((i : ℚ) - (m : ℚ)) = (-1)^m * m!`. -/
lemma prod_range_sub_eq_neg_factorial (m : ℕ) :
    ∏ i ∈ range m, ((i : ℚ) - (m : ℚ)) = (-1 : ℚ) ^ m * (m.factorial : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ']
    have hshift : ∏ i ∈ range m, (((i + 1 : ℕ) : ℚ) - ((m + 1 : ℕ) : ℚ)) =
        ∏ i ∈ range m, ((i : ℚ) - (m : ℚ)) := by
      refine prod_congr rfl fun i _ => ?_
      push_cast; ring
    rw [hshift, ih, Nat.factorial_succ]
    push_cast
    ring

/-- `∏ i ∈ Ioc m k, ((i : ℚ) - (m : ℚ)) = (k - m)!` for `m ≤ k`. -/
lemma prod_Ioc_sub_eq_factorial {m k : ℕ} (hmk : m ≤ k) :
    ∏ i ∈ Ioc m k, ((i : ℚ) - (m : ℚ)) = ((k - m).factorial : ℚ) := by
  have hbij : ∏ i ∈ Ioc m k, ((i : ℚ) - (m : ℚ)) = ∏ t ∈ range (k - m), ((t + 1 : ℕ) : ℚ) := by
    refine prod_nbij' (fun i => i - m - 1) (fun t => m + t + 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_Ioc, mem_range] at hi ⊢; omega
    · intro t ht; simp only [mem_Ioc, mem_range] at ht ⊢; omega
    · intro i hi; simp only [mem_Ioc] at hi; omega
    · intro t _; omega
    · intro i hi
      simp only [mem_Ioc] at hi
      have h1 : (i - m - 1) + 1 = i - m := by omega
      rw [h1, Nat.cast_sub (by omega : m ≤ i)]
  rw [hbij]
  have hfac : ∀ n : ℕ, ∏ t ∈ range n, ((t + 1 : ℕ) : ℚ) = (n.factorial : ℚ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, ih, Nat.factorial_succ]
      push_cast; ring
  exact hfac (k - m)

/-- `∏ i ∈ (range (k + 1)).erase m, ((i : ℚ) - (m : ℚ)) = (-1)^m * m! * (k - m)!` for `m ≤ k`. -/
lemma prod_erase_sub_eq {k m : ℕ} (hmk : m ≤ k) :
    ∏ i ∈ (range (k + 1)).erase m, ((i : ℚ) - (m : ℚ)) =
      (-1 : ℚ) ^ m * (m.factorial : ℚ) * ((k - m).factorial : ℚ) := by
  have hdisj : Disjoint (range m) (Ioc m k) := by
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [mem_range, mem_Ioc] at hx1 hx2
    omega
  have hunion : (range (k + 1)).erase m = range m ∪ Ioc m k := by
    ext x
    simp only [mem_erase, mem_range, mem_union, mem_Ioc]
    omega
  rw [hunion, prod_union hdisj, prod_range_sub_eq_neg_factorial m, prod_Ioc_sub_eq_factorial hmk]

/-- `∏ i ∈ range k, ((i : ℚ) - ((k + m : ℕ) : ℚ)) * m! = (-1)^k * (k + m)!`. -/
lemma prod_range_sub_add_eq (k m : ℕ) :
    (∏ i ∈ range k, ((i : ℚ) - ((k + m : ℕ) : ℚ))) * (m.factorial : ℚ) =
      (-1 : ℚ) ^ k * ((k + m).factorial : ℚ) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ']
    have hshift : ∏ i ∈ range k, (((i + 1 : ℕ) : ℚ) - ((k + 1 + m : ℕ) : ℚ)) =
        ∏ i ∈ range k, ((i : ℚ) - ((k + m : ℕ) : ℚ)) := by
      refine prod_congr rfl fun i _ => ?_
      push_cast; ring
    rw [hshift]
    have hfac : ((k + 1 + m).factorial : ℚ) = ((k + 1 + m : ℕ) : ℚ) * ((k + m).factorial : ℚ) := by
      have : k + 1 + m = (k + m) + 1 := by omega
      rw [this, Nat.factorial_succ]
      push_cast; ring
    rw [hfac]
    calc
      ((∏ i ∈ range k, ((i : ℚ) - ((k + m : ℕ) : ℚ))) * ((0 : ℕ) - ((k + 1 + m : ℕ) : ℚ))) *
          (m.factorial : ℚ)
          = -((k + 1 + m : ℕ) : ℚ) *
              ((∏ i ∈ range k, ((i : ℚ) - ((k + m : ℕ) : ℚ))) * (m.factorial : ℚ)) := by
            push_cast; ring
      _ = -((k + 1 + m : ℕ) : ℚ) * ((-1 : ℚ) ^ k * ((k + m).factorial : ℚ)) := by rw [ih m]
      _ = (-1 : ℚ) ^ (k + 1) * (((k + 1 + m : ℕ) : ℚ) * ((k + m).factorial : ℚ)) := by
            rw [pow_succ]; ring

/-- `∏ i ∈ range (k + 1), ((k + i : ℕ) : ℚ) * (k - 1)! = (2k)!` for `k ≥ 1`. -/
lemma prod_range_add_mul_factorial {k : ℕ} (hk : 1 ≤ k) :
    (∏ i ∈ range (k + 1), ((k + i : ℕ) : ℚ)) * ((k - 1).factorial : ℚ) =
      ((2 * k).factorial : ℚ) := by
  have hgen : ∀ n : ℕ,
      (∏ i ∈ range n, ((k + i : ℕ) : ℚ)) * ((k - 1).factorial : ℚ) =
        ((k - 1 + n).factorial : ℚ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ]
      have hidx : k - 1 + (n + 1) = (k - 1 + n) + 1 := by omega
      have hval : k + n = (k - 1 + n) + 1 := by omega
      rw [hidx, Nat.factorial_succ, ← hval]
      calc
        ((∏ i ∈ range n, ((k + i : ℕ) : ℚ)) * ((k + n : ℕ) : ℚ)) * ((k - 1).factorial : ℚ)
            = ((k + n : ℕ) : ℚ) *
                ((∏ i ∈ range n, ((k + i : ℕ) : ℚ)) * ((k - 1).factorial : ℚ)) := by ring
        _ = ((k + n : ℕ) : ℚ) * ((k - 1 + n).factorial : ℚ) := by rw [ih]
        _ = _ := by push_cast; ring
  have h := hgen (k + 1)
  have h2k : k - 1 + (k + 1) = 2 * k := by omega
  rwa [h2k] at h

/-! ### Definitions and Lemma 2.2 (`sorry`-free) -/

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
  set s : Finset ℚ := (range (k + 1)).image (fun m : ℕ => -((k + m : ℕ) : ℚ))
  have hcard : s.card = k + 1 := by
    rw [card_image_of_injective]
    · exact card_range (k + 1)
    · intro a b hab
      have h1 : (k + a : ℕ) = (k + b : ℕ) := by exact_mod_cast neg_inj.mp hab
      omega
  refine poly_eq_of_natDegree_lt_card_of_eval_eq (s := s) ?_ ?_ ?_
  · rw [hcard]
    calc
      (∑ j ∈ range (k + 1),
          C ((-1 : ℚ) ^ (k + j) * ((k + j).choose k : ℚ) * (k.choose j : ℚ)) *
            ∏ i ∈ (range (k + 1)).erase j, (X + C ((k + i : ℕ) : ℚ))).natDegree
          ≤ (range (k + 1)).sup (fun j =>
              (C ((-1 : ℚ) ^ (k + j) * ((k + j).choose k : ℚ) * (k.choose j : ℚ)) *
                ∏ i ∈ (range (k + 1)).erase j, (X + C ((k + i : ℕ) : ℚ))).natDegree) :=
            natDegree_sum_le _ _
      _ ≤ k := by
          refine Finset.sup_le fun j hj => ?_
          calc
            (C _ * ∏ i ∈ (range (k + 1)).erase j, (X + C ((k + i : ℕ) : ℚ))).natDegree
                ≤ (C _).natDegree +
                    (∏ i ∈ (range (k + 1)).erase j, (X + C ((k + i : ℕ) : ℚ))).natDegree :=
                  natDegree_mul_le
            _ ≤ 0 + ((range (k + 1)).erase j).card := by
                  simp only [natDegree_C, zero_add]
                  exact natDegree_prod_X_add_C_le _ _
            _ = k := by
                  rw [card_erase_of_mem hj, card_range]
                  omega
      _ < k + 1 := Nat.lt_succ_self k
  · rw [hcard]
    calc
      (∏ i ∈ range k, (X + C (i : ℚ))).natDegree ≤ (range k).card :=
        natDegree_prod_X_add_C_le _ _
      _ = k := card_range k
      _ < k + 1 := Nat.lt_succ_self k
  · intro x hx
    rcases mem_image.mp hx with ⟨m, hm, rfl⟩
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
    simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X]
    -- Only the `j = m` term survives in the LHS sum
    rw [sum_eq_single m]
    · -- Simplify the surviving `j = m` term
      have hprod_lhs : ∏ i ∈ (range (k + 1)).erase m, (-((k + m : ℕ) : ℚ) + ((k + i : ℕ) : ℚ)) =
          (-1 : ℚ) ^ m * (m.factorial : ℚ) * ((k - m).factorial : ℚ) := by
        have hrew : ∀ i ∈ (range (k + 1)).erase m,
            (-((k + m : ℕ) : ℚ) + ((k + i : ℕ) : ℚ)) = (i : ℚ) - (m : ℚ) := by
          intro i _; push_cast; ring
        rw [prod_congr rfl hrew, prod_erase_sub_eq hmk]
      rw [hprod_lhs]
      -- Simplify RHS using `prod_range_sub_add_eq`
      have hprod_rhs : (∏ i ∈ range k, (-((k + m : ℕ) : ℚ) + (i : ℚ))) * (m.factorial : ℚ) =
          (-1 : ℚ) ^ k * ((k + m).factorial : ℚ) := by
        have hrew : ∀ i ∈ range k, (-((k + m : ℕ) : ℚ) + (i : ℚ)) = (i : ℚ) - ((k + m : ℕ) : ℚ) := by
          intro i _; ring
        rw [prod_congr rfl hrew]
        exact prod_range_sub_add_eq k m
      have hmfac_ne : (m.factorial : ℚ) ≠ 0 := by positivity
      have hkfac_ne : (k.factorial : ℚ) ≠ 0 := by positivity
      have hch1 : ((k + m).choose k : ℚ) * (k.factorial : ℚ) * (m.factorial : ℚ) =
          ((k + m).factorial : ℚ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + m by omega)
        rw [show k + m - k = m by omega] at h
        exact_mod_cast h
      have hch2 : (k.choose m : ℚ) * (m.factorial : ℚ) * ((k - m).factorial : ℚ) =
          (k.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
      -- Multiply both sides by `m! * k!`
      apply mul_right_cancel₀ hmfac_ne
      apply mul_right_cancel₀ hkfac_ne
      rw [hprod_rhs]
      have hsign : (-1 : ℚ) ^ (k + m) * (-1 : ℚ) ^ m = (-1 : ℚ) ^ k := by
        rw [pow_add]
        have : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
          rw [← mul_pow]; norm_num
        calc
          (-1 : ℚ) ^ k * (-1 : ℚ) ^ m * (-1 : ℚ) ^ m
              = (-1 : ℚ) ^ k * ((-1 : ℚ) ^ m * (-1 : ℚ) ^ m) := by ring
          _ = (-1 : ℚ) ^ k := by rw [this, mul_one]
      calc
        (-1 : ℚ) ^ (k + m) * ((k + m).choose k : ℚ) * (k.choose m : ℚ) *
            ((-1 : ℚ) ^ m * (m.factorial : ℚ) * ((k - m).factorial : ℚ)) *
            (m.factorial : ℚ) * (k.factorial : ℚ)
            = ((-1 : ℚ) ^ (k + m) * (-1 : ℚ) ^ m) *
                (((k + m).choose k : ℚ) * (k.factorial : ℚ) * (m.factorial : ℚ)) *
                ((k.choose m : ℚ) * (m.factorial : ℚ) * ((k - m).factorial : ℚ)) := by ring
        _ = (-1 : ℚ) ^ k * ((k + m).factorial : ℚ) * (k.factorial : ℚ) := by
              rw [hsign, hch1, hch2]
    · intro j hj hne
      have hm_mem : m ∈ (range (k + 1)).erase j := mem_erase.mpr ⟨hne.symm, hm⟩
      have hzero : ∏ i ∈ (range (k + 1)).erase j, (-((k + m : ℕ) : ℚ) + ((k + i : ℕ) : ℚ)) = 0 :=
        prod_eq_zero hm_mem (by ring)
      rw [hzero, mul_zero]
    · intro hnot
      exact absurd hm hnot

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

/-- **Lemma 2.2 (first part of Eq. (2.2))**: `I_1(k) = 0` for every `k ≥ 1` (`sorry`-free). -/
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
`I_2(k) = -1 / (k^2 * C(2k, k))` for every `k ≥ 1` (`sorry`-free). -/
theorem I_2_eq (k : ℕ) (hk : 1 ≤ k) :
    I_r 2 k = -1 / ((k : ℚ) ^ 2 * ((2 * k).choose k : ℚ)) := by
  set D : ℚ[X] := ∏ i ∈ range (k + 1), (X + C ((k + i : ℕ) : ℚ))
  have hderiv := congr_arg (fun P : ℚ[X] => (Polynomial.derivative P).eval 0)
    (F_k_poly_identity k hk)
  -- Step 1: Evaluate RHS derivative at 0: `((k - 1)! : ℚ)`
  have hrhs_deriv : (Polynomial.derivative (∏ i ∈ range k, (X + C (i : ℚ)))).eval 0 =
      ((k - 1).factorial : ℚ) := by
    have hsplit : ∏ i ∈ range k, (X + C (i : ℚ)) =
        X * ∏ i ∈ range (k - 1), (X + C (((i + 1 : ℕ) : ℚ))) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, prod_range_succ']
      simp [mul_comm]
    rw [hsplit, derivative_mul, derivative_X]
    simp only [eval_add, eval_mul, eval_one, eval_X, zero_mul, add_zero, one_mul, eval_prod,
      eval_C]
    have hfac : ∀ n : ℕ, ∏ i ∈ range n, ((0 : ℚ) + ((i + 1 : ℕ) : ℚ)) = (n.factorial : ℚ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [prod_range_succ, ih, Nat.factorial_succ]
        push_cast; ring
    simpa [eval_add, eval_X, eval_C] using hfac (k - 1)
  -- Step 2: Evaluate LHS derivative at 0 using `D = (X + C (k + j)) * Q_j`
  have hlhs_deriv :
      (Polynomial.derivative (∑ j ∈ range (k + 1),
        C ((-1 : ℚ) ^ (k + j) * ((k + j).choose k : ℚ) * (k.choose j : ℚ)) *
          ∏ i ∈ (range (k + 1)).erase j, (X + C ((k + i : ℕ) : ℚ)))).eval 0 =
      (Polynomial.derivative D).eval 0 * I_r 1 k - D.eval 0 * I_r 2 k := by
    rw [derivative_sum, eval_finsetSum]
    have hterm : ∀ j ∈ range (k + 1),
        (Polynomial.derivative (C ((-1 : ℚ) ^ (k + j) * ((k + j).choose k : ℚ) * (k.choose j : ℚ)) *
          ∏ i ∈ (range (k + 1)).erase j, (X + C ((k + i : ℕ) : ℚ)))).eval 0 =
        (Polynomial.derivative D).eval 0 *
          (((-1 : ℚ) ^ (k + j) / ((k + j : ℚ) ^ 1)) * (((k + j).choose k : ℚ) * (k.choose j : ℚ))) -
        D.eval 0 *
          (((-1 : ℚ) ^ (k + j) / ((k + j : ℚ) ^ 2)) * (((k + j).choose k : ℚ) * (k.choose j : ℚ))) := by
      intro j hj
      set Qj : ℚ[X] := ∏ i ∈ (range (k + 1)).erase j, (X + C ((k + i : ℕ) : ℚ))
      have hD_eq : D = (X + C ((k + j : ℕ) : ℚ)) * Qj :=
        (mul_prod_erase (range (k + 1)) (fun i => X + C ((k + i : ℕ) : ℚ)) hj).symm
      have hD0 : D.eval 0 = ((k + j : ℕ) : ℚ) * Qj.eval 0 := by
        have h := congr_arg (Polynomial.eval 0) hD_eq
        simpa [eval_mul, eval_add, eval_X, eval_C] using h
      have hD'0 : (Polynomial.derivative D).eval 0 =
          Qj.eval 0 + ((k + j : ℕ) : ℚ) * (Polynomial.derivative Qj).eval 0 := by
        have h := congr_arg (fun P => (Polynomial.derivative P).eval 0) hD_eq
        simpa [derivative_mul, derivative_add, derivative_X, derivative_C,
          eval_add, eval_mul, eval_one, eval_X, eval_C] using h
      have hkj_ne : ((k + j : ℕ) : ℚ) ≠ 0 := by
        have : 0 < k + j := by omega
        positivity
      have hQ'0 : (Polynomial.derivative Qj).eval 0 =
          (Polynomial.derivative D).eval 0 / ((k + j : ℕ) : ℚ) -
            D.eval 0 / ((k + j : ℕ) : ℚ) ^ 2 := by
        have hQ0 : Qj.eval 0 = D.eval 0 / ((k + j : ℕ) : ℚ) := by
          rw [hD0]; field_simp [hkj_ne]
        rw [hQ0] at hD'0
        field_simp [hkj_ne] at hD'0 ⊢
        linarith
      rw [derivative_C_mul, eval_mul, eval_C, hQ'0]
      push_cast
      field_simp [hkj_ne]
    rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum, ← mul_sum]
    rfl
  rw [hlhs_deriv, hrhs_deriv, I_1_eq_zero k hk, mul_zero, zero_sub] at hderiv
  -- Step 3: Compute `D.eval 0 = (2k)! / (k - 1)!` and solve for `I_r 2 k`
  have hD0_val : D.eval 0 = ∏ i ∈ range (k + 1), ((k + i : ℕ) : ℚ) := by
    simp [D, eval_prod, eval_add, eval_X, eval_C]
  have hD0_ne : D.eval 0 ≠ 0 := by
    rw [hD0_val]
    refine prod_ne_zero_iff.mpr fun i _ => ?_
    have : 0 < k + i := by omega
    positivity
  have hch : ((2 * k).choose k : ℚ) * (k.factorial : ℚ) * (k.factorial : ℚ) =
      ((2 * k).factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega] at h
    exact_mod_cast h
  have hkfac : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, Nat.factorial_succ]
    have hcast : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by exact_mod_cast hk1.symm
    push_cast
    rw [hcast]
  have hprod_fac : D.eval 0 * ((k - 1).factorial : ℚ) = ((2 * k).factorial : ℚ) := by
    rw [hD0_val]
    exact prod_range_add_mul_factorial hk
  have hk_ne : (k : ℚ) ≠ 0 := by positivity
  have hch_ne : ((2 * k).choose k : ℚ) ≠ 0 := by
    have : 0 < (2 * k).choose k := Nat.choose_pos (by omega)
    positivity
  have hD0_eq_ch : D.eval 0 =
      (k : ℚ) ^ 2 * ((2 * k).choose k : ℚ) * ((k - 1).factorial : ℚ) := by
    have hkm1_ne : ((k - 1).factorial : ℚ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hkm1_ne
    rw [hprod_fac, ← hch, hkfac]
    ring
  rw [hD0_eq_ch] at hderiv
  have hkm1_ne : ((k - 1).factorial : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hk_ne) hch_ne)]
  have h2 : (k : ℚ) ^ 2 * ((2 * k).choose k : ℚ) * I_r 2 k = -1 := by
    apply mul_right_cancel₀ hkm1_ne
    calc ((k : ℚ) ^ 2 * ((2 * k).choose k : ℚ) * I_r 2 k) * ((k - 1).factorial : ℚ)
        = -(-((k : ℚ) ^ 2 * ((2 * k).choose k : ℚ) * ((k - 1).factorial : ℚ) * I_r 2 k)) := by ring
      _ = -((k - 1).factorial : ℚ) := by rw [hderiv]
      _ = -1 * ((k - 1).factorial : ℚ) := by ring
  linear_combination h2

/-! ### Tail split (Equation (2.3)) and `S_1 = T_0 + T_1` (`sorry`-free) -/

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
`S_r(p) = ∑_{k=1}^{p-1} C(2k, k) * I_r(k) - tailSum r p` (`sorry`-free). -/
lemma franelSum_tail_split (r p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    franelSum r p =
      (∑ k ∈ Icc 1 (p - 1), ((2 * k).choose k : ℚ) * I_r r k) - tailSum r p := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  rw [franelSum_swap r p]
  -- Rewrite the inner sum at each `k ∈ Icc 1 (p - 1)` as `I_r r k - tail_k`
  have hsplit_k : ∀ k ∈ Icc 1 (p - 1),
      ((2 * k).choose k : ℚ) *
        ∑ j ∈ range (min k (p - 1 - k) + 1),
          ((-1 : ℚ) ^ (k + j) / ((k + j : ℚ) ^ r)) *
            (((k + j).choose k : ℚ) * (k.choose j : ℚ)) =
      ((2 * k).choose k : ℚ) * I_r r k -
      if (p - 1) / 2 < k then
        ((2 * k).choose k : ℚ) *
          ∑ j ∈ Icc (p - k) k,
            ((-1 : ℚ) ^ (k + j) / ((k + j : ℚ) ^ r)) *
              (((k + j).choose k : ℚ) * (k.choose j : ℚ))
      else 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkp : k ≤ p - 1 := (mem_Icc.mp hk).2
    by_cases hgt : (p - 1) / 2 < k
    · rw [if_pos hgt]
      have hmin : min k (p - 1 - k) + 1 = p - k := by omega
      rw [hmin]
      have hdisj : Disjoint (range (p - k)) (Icc (p - k) k) := by
        rw [disjoint_left]
        intro x hx1 hx2
        simp only [mem_range, mem_Icc] at hx1 hx2
        omega
      have hunion : range (k + 1) = range (p - k) ∪ Icc (p - k) k := by
        ext x
        simp only [mem_range, mem_union, mem_Icc]
        omega
      have hI : I_r r k =
          (∑ j ∈ range (p - k),
            ((-1 : ℚ) ^ (k + j) / ((k + j : ℚ) ^ r)) *
              (((k + j).choose k : ℚ) * (k.choose j : ℚ))) +
          (∑ j ∈ Icc (p - k) k,
            ((-1 : ℚ) ^ (k + j) / ((k + j : ℚ) ^ r)) *
              (((k + j).choose k : ℚ) * (k.choose j : ℚ))) := by
        unfold I_r
        rw [hunion, sum_union hdisj]
      rw [hI]
      ring
    · rw [if_neg hgt]
      have hmin : min k (p - 1 - k) = k := by omega
      rw [hmin, sub_zero]
      rfl
  rw [sum_congr rfl hsplit_k, sum_sub_distrib]
  congr 1
  -- Reindex the tail sum: `k = p - m` and `t = k + j - p`
  rw [← sum_filter (p := fun k => (p - 1) / 2 < k)]
  unfold tailSum
  refine sum_nbij' (fun k => p - k) (fun m => p - m) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [mem_filter, mem_Icc] at hk ⊢; omega
  · intro m hm; simp only [mem_filter, mem_Icc] at hm ⊢; omega
  · intro k hk; simp only [mem_filter, mem_Icc] at hk; omega
  · intro m hm; simp only [mem_Icc] at hm; omega
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk
    have h2k : 2 * k = 2 * p - 2 * (p - k) := by omega
    have hk_eq : p - (p - k) = k := by omega
    rw [h2k, hk_eq]
    congr 1
    refine sum_nbij' (fun j => k + j - p) (fun t => p - k + t) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
    · intro t ht; simp only [mem_Icc, mem_range] at ht ⊢; omega
    · intro j hj; simp only [mem_Icc] at hj; omega
    · intro t _; omega
    · intro j hj
      simp only [mem_Icc] at hj
      set t := k + j - p with ht_def
      have h1 : k + j = p + t := by omega
      have h2 : j = (p - k) + t := by omega
      rw [h1, h2]
      have hcast : ((p - k + t : ℕ) : ℚ) = (p : ℚ) - k + t := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : k ≤ p)]
      rw [hcast]
      push_cast
      ring_nf

/-- For `r = 1` and odd prime `p`, `S_1(p) = T_0(p) + T_1(p)` (`sorry`-free). -/
lemma S1_eq_T0_add_T1 (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    S1 p = T0 p + T1 p := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hneg_p : (-1 : ℚ) ^ p = -1 := Odd.neg_one_pow hodd
  unfold S1
  rw [franelSum_tail_split 1 p hp hp2]
  have hI1_zero : ∑ k ∈ Icc 1 (p - 1), ((2 * k).choose k : ℚ) * I_r 1 k = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [I_1_eq_zero k (mem_Icc.mp hk).1, mul_zero]
  rw [hI1_zero, zero_sub]
  unfold tailSum T0 T1
  rw [← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  have hm2 : m ≤ (p - 1) / 2 := (mem_Icc.mp hm).2
  have hsplit : range (p - 2 * m + 1) = insert 0 (Icc 1 (p - 2 * m)) := by
    ext t
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have h0_not_mem : (0 : ℕ) ∉ Icc 1 (p - 2 * m) := by simp
  rw [hsplit, sum_insert h0_not_mem]
  have hch : p.choose (p - m) = p.choose m := Nat.choose_symm (by omega)
  simp only [add_zero, pow_one, hneg_p, hch]
  ring

/-! ### Definitions and Lemma 5.1 (`R_m(t)` and `c_a`, `sorry`-free) -/

/-- `R_m(t) = C(2m + t - 1, m - 1) / (t * C(m + t, t))` for `m ≥ 1, t ≥ 1`. -/
def R_m (m t : ℕ) : ℚ :=
  ((2 * m + t - 1).choose (m - 1) : ℚ) / ((t : ℚ) * ((m + t).choose t : ℚ))

/-- Residue coefficient `c_a(m) = (-1)^a * C(m, a) * C(2m - a - 1, m - a)` in Lemma 5.1. -/
def c_coeff (m a : ℕ) : ℚ :=
  (-1 : ℚ) ^ a * (m.choose a : ℚ) * ((2 * m - a - 1).choose (m - a) : ℚ)

/-- Polynomial identity underlying Lemma 5.1:
`∑_{a=0}^m c_a(m) ∏_{j≠a} (X + j) = m * ∏_{j=1}^{m-1} (X + m + j)` (`sorry`-free). -/
lemma R_m_poly_identity (m : ℕ) (hm : 1 ≤ m) :
    (∑ a ∈ range (m + 1),
      C (c_coeff m a) * ∏ j ∈ (range (m + 1)).erase a, (X + C (j : ℚ))) =
    C (m : ℚ) * ∏ j ∈ Icc 1 (m - 1), (X + C ((m + j : ℕ) : ℚ)) := by
  set s : Finset ℚ := (range (m + 1)).image (fun a : ℕ => -(a : ℚ))
  have hcard : s.card = m + 1 := by
    rw [card_image_of_injective]
    · exact card_range (m + 1)
    · intro a b hab
      exact_mod_cast neg_inj.mp hab
  refine poly_eq_of_natDegree_lt_card_of_eval_eq (s := s) ?_ ?_ ?_
  · rw [hcard]
    calc
      (∑ a ∈ range (m + 1),
          C (c_coeff m a) * ∏ j ∈ (range (m + 1)).erase a, (X + C (j : ℚ))).natDegree
          ≤ (range (m + 1)).sup (fun a =>
              (C (c_coeff m a) * ∏ j ∈ (range (m + 1)).erase a, (X + C (j : ℚ))).natDegree) :=
            natDegree_sum_le _ _
      _ ≤ m := by
          refine Finset.sup_le fun a ha => ?_
          calc
            (C (c_coeff m a) * ∏ j ∈ (range (m + 1)).erase a, (X + C (j : ℚ))).natDegree
                ≤ (C (c_coeff m a)).natDegree +
                    (∏ j ∈ (range (m + 1)).erase a, (X + C (j : ℚ))).natDegree :=
                  natDegree_mul_le
            _ ≤ 0 + ((range (m + 1)).erase a).card := by
                  simp only [natDegree_C, zero_add]
                  exact natDegree_prod_X_add_C_le _ _
            _ = m := by
                  rw [card_erase_of_mem ha, card_range]
                  omega
      _ < m + 1 := Nat.lt_succ_self m
  · rw [hcard]
    calc
      (C (m : ℚ) * ∏ j ∈ Icc 1 (m - 1), (X + C ((m + j : ℕ) : ℚ))).natDegree
          ≤ (C (m : ℚ)).natDegree +
              (∏ j ∈ Icc 1 (m - 1), (X + C ((m + j : ℕ) : ℚ))).natDegree := natDegree_mul_le
      _ ≤ 0 + (Icc 1 (m - 1)).card := by
            simp only [natDegree_C, zero_add]
            exact natDegree_prod_X_add_C_le _ _
      _ = m - 1 := by simp [Nat.card_Icc]
      _ < m + 1 := by omega
  · intro x hx
    rcases mem_image.mp hx with ⟨a, ha, rfl⟩
    have ham : a ≤ m := Nat.lt_succ_iff.mp (mem_range.mp ha)
    simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X]
    rw [sum_eq_single a]
    · -- LHS surviving term at `X = -a`
      have hprod_lhs : ∏ j ∈ (range (m + 1)).erase a, (-(a : ℚ) + (j : ℚ)) =
          (-1 : ℚ) ^ a * (a.factorial : ℚ) * ((m - a).factorial : ℚ) := by
        have hrew : ∀ j ∈ (range (m + 1)).erase a, (-(a : ℚ) + (j : ℚ)) = (j : ℚ) - (a : ℚ) := by
          intro j _; ring
        rw [prod_congr rfl hrew, prod_erase_sub_eq ham]
      rw [hprod_lhs]
      -- RHS product `∏_{j=1}^{m-1} (m - a + j) = (2m - a - 1)! / (m - a)!`
      have hprod_rhs : (∏ j ∈ Icc 1 (m - 1), (-(a : ℚ) + ((m + j : ℕ) : ℚ))) *
          ((m - a).factorial : ℚ) = ((2 * m - a - 1).factorial : ℚ) := by
        have hrew : ∀ j ∈ Icc 1 (m - 1),
            (-(a : ℚ) + ((m + j : ℕ) : ℚ)) = ((m - a + j : ℕ) : ℚ) := by
          intro j _
          have : m - a + j = m + j - a := by omega
          rw [this, Nat.cast_sub (by omega : a ≤ m + j)]
          ring
        rw [prod_congr rfl hrew]
        have hgen : ∀ n : ℕ,
            (∏ j ∈ Icc 1 n, ((m - a + j : ℕ) : ℚ)) * ((m - a).factorial : ℚ) =
              ((m - a + n).factorial : ℚ) := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
              ext j; simp only [mem_Icc, mem_insert]; omega
            have hnot : (n + 1) ∉ Icc 1 n := by simp
            rw [hIcc, prod_insert hnot]
            have hidx : m - a + (n + 1) = (m - a + n) + 1 := by omega
            rw [hidx, Nat.factorial_succ]
            calc
              (((m - a + n) + 1 : ℕ) : ℚ) * (∏ j ∈ Icc 1 n, ((m - a + j : ℕ) : ℚ)) *
                  ((m - a).factorial : ℚ)
                  = (((m - a + n) + 1 : ℕ) : ℚ) *
                      ((∏ j ∈ Icc 1 n, ((m - a + j : ℕ) : ℚ)) * ((m - a).factorial : ℚ)) := by ring
              _ = (((m - a + n) + 1 : ℕ) : ℚ) * ((m - a + n).factorial : ℚ) := by rw [ih]
              _ = _ := by push_cast; ring
        have h := hgen (m - 1)
        have hidx : m - a + (m - 1) = 2 * m - a - 1 := by omega
        rwa [hidx] at h
      have hma_ne : ((m - a).factorial : ℚ) ≠ 0 := by positivity
      have hm1_ne : ((m - 1).factorial : ℚ) ≠ 0 := by positivity
      have hch1 : (m.choose a : ℚ) * (a.factorial : ℚ) * ((m - a).factorial : ℚ) =
          (m.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial ham
      have hch2 : ((2 * m - a - 1).choose (m - a) : ℚ) * ((m - a).factorial : ℚ) *
          ((m - 1).factorial : ℚ) = ((2 * m - a - 1).factorial : ℚ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show m - a ≤ 2 * m - a - 1 by omega)
        rw [show 2 * m - a - 1 - (m - a) = m - 1 by omega] at h
        exact_mod_cast h
      have hmfac : (m.factorial : ℚ) = (m : ℚ) * ((m - 1).factorial : ℚ) := by
        have hm1 : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm1, Nat.factorial_succ]
        push_cast
        have : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by exact_mod_cast hm1.symm
        rw [this]
      have hsign : (-1 : ℚ) ^ a * (-1 : ℚ) ^ a = 1 := by
        rw [← mul_pow]; norm_num
      apply mul_right_cancel₀ hma_ne
      apply mul_right_cancel₀ hm1_ne
      unfold c_coeff
      calc
        (-1 : ℚ) ^ a * (m.choose a : ℚ) * ((2 * m - a - 1).choose (m - a) : ℚ) *
            ((-1 : ℚ) ^ a * (a.factorial : ℚ) * ((m - a).factorial : ℚ)) *
            ((m - a).factorial : ℚ) * ((m - 1).factorial : ℚ)
            = ((-1 : ℚ) ^ a * (-1 : ℚ) ^ a) *
                ((m.choose a : ℚ) * (a.factorial : ℚ) * ((m - a).factorial : ℚ)) *
                (((2 * m - a - 1).choose (m - a) : ℚ) * ((m - a).factorial : ℚ) *
                  ((m - 1).factorial : ℚ)) := by ring
        _ = 1 * (m.factorial : ℚ) * ((2 * m - a - 1).factorial : ℚ) := by
              rw [hsign, hch1, hch2]
        _ = (m : ℚ) * ((2 * m - a - 1).factorial : ℚ) * ((m - 1).factorial : ℚ) := by
              rw [hmfac]; ring
        _ = (m : ℚ) * (∏ j ∈ Icc 1 (m - 1), (-(a : ℚ) + ((m + j : ℕ) : ℚ))) *
              ((m - a).factorial : ℚ) * ((m - 1).factorial : ℚ) := by
              rw [← hprod_rhs]; ring
    · intro j hj hne
      have ha_mem : a ∈ (range (m + 1)).erase j := mem_erase.mpr ⟨hne.symm, ha⟩
      have hzero : ∏ i ∈ (range (m + 1)).erase j, (-(a : ℚ) + (i : ℚ)) = 0 :=
        prod_eq_zero ha_mem (by ring)
      rw [hzero, mul_zero]
    · intro hnot
      exact absurd ha hnot

/-- **Lemma 5.1 (part 1)**: Partial-fraction decomposition of `R_m(t)` (`sorry`-free). -/
lemma R_m_partial_fraction (m t : ℕ) (hm : 1 ≤ m) (ht : 1 ≤ t) :
    R_m m t = ∑ a ∈ range (m + 1), c_coeff m a / ((t + a : ℕ) : ℚ) := by
  have hpoly := congr_arg (Polynomial.eval (t : ℚ)) (R_m_poly_identity m hm)
  have hden_ne : (∏ j ∈ range (m + 1), ((t : ℚ) + (j : ℚ))) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun j _ => ?_
    positivity
  -- Express `R_m m t` as `(m * ∏_{j=1}^{m-1} (m + t + j)) / (∏_{j=0}^m (t + j))`
  have hRm : R_m m t =
      ((m : ℚ) * ∏ j ∈ Icc 1 (m - 1), ((t : ℚ) + ((m + j : ℕ) : ℚ))) /
        (∏ j ∈ range (m + 1), ((t : ℚ) + (j : ℚ))) := by
    unfold R_m
    have ht_ne : (t : ℚ) ≠ 0 := by positivity
    have hch_den_ne : ((m + t).choose t : ℚ) ≠ 0 := by
      have : 0 < (m + t).choose t := Nat.choose_pos (by omega)
      positivity
    rw [div_eq_div_iff (mul_ne_zero ht_ne hch_den_ne) hden_ne]
    -- Multiply both sides by `(m - 1)! * (m + t)! * m! * t!` via factorial identities
    have hnum_prod : (∏ j ∈ Icc 1 (m - 1), ((t : ℚ) + ((m + j : ℕ) : ℚ))) *
        ((m + t).factorial : ℚ) = ((2 * m + t - 1).factorial : ℚ) := by
      have hrew : ∀ j ∈ Icc 1 (m - 1),
          ((t : ℚ) + ((m + j : ℕ) : ℚ)) = ((m + t + j : ℕ) : ℚ) := by
        intro j _; push_cast; ring
      rw [prod_congr rfl hrew]
      have hgen : ∀ n : ℕ,
          (∏ j ∈ Icc 1 n, ((m + t + j : ℕ) : ℚ)) * ((m + t).factorial : ℚ) =
            ((m + t + n).factorial : ℚ) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
            ext j; simp only [mem_Icc, mem_insert]; omega
          have hnot : (n + 1) ∉ Icc 1 n := by simp
          rw [hIcc, prod_insert hnot]
          have hidx : m + t + (n + 1) = (m + t + n) + 1 := by omega
          rw [hidx, Nat.factorial_succ]
          calc
            (((m + t + n) + 1 : ℕ) : ℚ) * (∏ j ∈ Icc 1 n, ((m + t + j : ℕ) : ℚ)) *
                ((m + t).factorial : ℚ)
                = (((m + t + n) + 1 : ℕ) : ℚ) *
                    ((∏ j ∈ Icc 1 n, ((m + t + j : ℕ) : ℚ)) * ((m + t).factorial : ℚ)) := by ring
            _ = (((m + t + n) + 1 : ℕ) : ℚ) * ((m + t + n).factorial : ℚ) := by rw [ih]
            _ = _ := by push_cast; ring
      have h := hgen (m - 1)
      have hidx : m + t + (m - 1) = 2 * m + t - 1 := by omega
      rwa [hidx] at h
    have hden_prod : (∏ j ∈ range (m + 1), ((t : ℚ) + (j : ℚ))) * ((t - 1).factorial : ℚ) =
        ((m + t).factorial : ℚ) := by
      have hrew : ∀ j ∈ range (m + 1), ((t : ℚ) + (j : ℚ)) = ((t + j : ℕ) : ℚ) := by
        intro j _; push_cast; ring
      rw [prod_congr rfl hrew]
      have hgen : ∀ n : ℕ,
          (∏ j ∈ range n, ((t + j : ℕ) : ℚ)) * ((t - 1).factorial : ℚ) =
            ((t - 1 + n).factorial : ℚ) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [prod_range_succ]
          have hidx : t - 1 + (n + 1) = (t - 1 + n) + 1 := by omega
          have hval : t + n = (t - 1 + n) + 1 := by omega
          rw [hidx, Nat.factorial_succ, ← hval]
          calc
            ((∏ j ∈ range n, ((t + j : ℕ) : ℚ)) * ((t + n : ℕ) : ℚ)) * ((t - 1).factorial : ℚ)
                = ((t + n : ℕ) : ℚ) *
                    ((∏ j ∈ range n, ((t + j : ℕ) : ℚ)) * ((t - 1).factorial : ℚ)) := by ring
            _ = ((t + n : ℕ) : ℚ) * ((t - 1 + n).factorial : ℚ) := by rw [ih]
            _ = _ := by push_cast; ring
      have h := hgen (m + 1)
      have hidx : t - 1 + (m + 1) = m + t := by omega
      rwa [hidx] at h
    have hch1 : ((2 * m + t - 1).choose (m - 1) : ℚ) * ((m - 1).factorial : ℚ) *
        ((m + t).factorial : ℚ) = ((2 * m + t - 1).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show m - 1 ≤ 2 * m + t - 1 by omega)
      rw [show 2 * m + t - 1 - (m - 1) = m + t by omega] at h
      exact_mod_cast h
    have hch2 : ((m + t).choose t : ℚ) * (t.factorial : ℚ) * (m.factorial : ℚ) =
        ((m + t).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show t ≤ m + t by omega)
      rw [show m + t - t = m by omega] at h
      exact_mod_cast h
    have hmfac : (m.factorial : ℚ) = (m : ℚ) * ((m - 1).factorial : ℚ) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1, Nat.factorial_succ]
      push_cast
      have : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by exact_mod_cast hm1.symm
      rw [this]
    have htfac : (t.factorial : ℚ) = (t : ℚ) * ((t - 1).factorial : ℚ) := by
      have ht1 : t = (t - 1) + 1 := by omega
      conv_lhs => rw [ht1, Nat.factorial_succ]
      push_cast
      have : ((t - 1 : ℕ) : ℚ) + 1 = (t : ℚ) := by exact_mod_cast ht1.symm
      rw [this]
    have hm1_ne : ((m - 1).factorial : ℚ) ≠ 0 := by positivity
    have ht1_ne : ((t - 1).factorial : ℚ) ≠ 0 := by positivity
    have hmt_ne : ((m + t).factorial : ℚ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hm1_ne
    apply mul_right_cancel₀ ht1_ne
    apply mul_right_cancel₀ hmt_ne
    calc
      ((2 * m + t - 1).choose (m - 1) : ℚ) * (∏ j ∈ range (m + 1), ((t : ℚ) + (j : ℚ))) *
          ((m - 1).factorial : ℚ) * ((t - 1).factorial : ℚ) * ((m + t).factorial : ℚ)
          = (((2 * m + t - 1).choose (m - 1) : ℚ) * ((m - 1).factorial : ℚ) *
              ((m + t).factorial : ℚ)) *
            ((∏ j ∈ range (m + 1), ((t : ℚ) + (j : ℚ))) * ((t - 1).factorial : ℚ)) := by ring
      _ = ((2 * m + t - 1).factorial : ℚ) * ((m + t).factorial : ℚ) := by
            rw [hch1, hden_prod]
      _ = ((∏ j ∈ Icc 1 (m - 1), ((t : ℚ) + ((m + j : ℕ) : ℚ))) * ((m + t).factorial : ℚ)) *
            (((m + t).choose t : ℚ) * ((t : ℚ) * ((t - 1).factorial : ℚ)) *
              ((m : ℚ) * ((m - 1).factorial : ℚ))) := by
            rw [hnum_prod, ← hmfac, ← htfac, hch2]
      _ = (m : ℚ) * (∏ j ∈ Icc 1 (m - 1), ((t : ℚ) + ((m + j : ℕ) : ℚ))) *
            ((t : ℚ) * ((m + t).choose t : ℚ)) *
            ((m - 1).factorial : ℚ) * ((t - 1).factorial : ℚ) * ((m + t).factorial : ℚ) := by ring
  rw [hRm, div_eq_iff hden_ne, sum_mul]
  have hterm : ∀ a ∈ range (m + 1),
      c_coeff m a / ((t + a : ℕ) : ℚ) * (∏ j ∈ range (m + 1), ((t : ℚ) + (j : ℚ))) =
      c_coeff m a * ∏ j ∈ (range (m + 1)).erase a, ((t : ℚ) + (j : ℚ)) := by
    intro a ha
    have hsplit := mul_prod_erase (range (m + 1)) (fun j => (t : ℚ) + (j : ℚ)) ha
    have hne : (t : ℚ) + (a : ℚ) ≠ 0 := by positivity
    rw [← hsplit]
    push_cast
    field_simp [hne]
  rw [sum_congr rfl hterm]
  simpa [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X] using hpoly.symm

/-- **Lemma 5.1 (part 2)**: `∑_{a=0}^m c_a(m) = 0` for every `m ≥ 1` (`sorry`-free). -/
lemma sum_c_coeff_eq_zero (m : ℕ) (hm : 1 ≤ m) :
    ∑ a ∈ range (m + 1), c_coeff m a = 0 := by
  have hcoeff := congr_arg (fun P : ℚ[X] => P.coeff m) (R_m_poly_identity m hm)
  have hrhs_zero : (C (m : ℚ) * ∏ j ∈ Icc 1 (m - 1), (X + C ((m + j : ℕ) : ℚ))).coeff m = 0 := by
    refine coeff_eq_zero_of_natDegree_lt ?_
    calc
      (C (m : ℚ) * ∏ j ∈ Icc 1 (m - 1), (X + C ((m + j : ℕ) : ℚ))).natDegree
          ≤ (C (m : ℚ)).natDegree +
              (∏ j ∈ Icc 1 (m - 1), (X + C ((m + j : ℕ) : ℚ))).natDegree := natDegree_mul_le
      _ ≤ 0 + (Icc 1 (m - 1)).card := by
            simp only [natDegree_C, zero_add]
            exact natDegree_prod_X_add_C_le _ _
      _ = m - 1 := by simp [Nat.card_Icc]
      _ < m := by omega
  have hlhs_sum :
      (∑ a ∈ range (m + 1),
        C (c_coeff m a) * ∏ j ∈ (range (m + 1)).erase a, (X + C (j : ℚ))).coeff m =
      ∑ a ∈ range (m + 1), c_coeff m a := by
    rw [finsetSum_coeff]
    refine sum_congr rfl fun a ha => ?_
    rw [coeff_C_mul]
    have hmd := prod_X_add_C_monic_and_deg ((range (m + 1)).erase a) (fun j : ℕ => (j : ℚ))
    have hcard : ((range (m + 1)).erase a).card = m := by
      rw [card_erase_of_mem ha, card_range]; omega
    have hlc : (∏ j ∈ (range (m + 1)).erase a, (X + C (j : ℚ))).coeff m = 1 := by
      have h := hmd.1.leadingCoeff
      rw [leadingCoeff, hmd.2, hcard] at h
      exact h
    rw [hlc, mul_one]
  rw [hlhs_sum, hrhs_zero] at hcoeff
  exact hcoeff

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

/-- **Lemma 5.2 (part 1)** [Category B — explicit `sorry`]:
`A(m) = 1 / m` for every `m ≥ 1`. -/
lemma A_sum_eval (m : ℕ) (hm : 1 ≤ m) : A_sum m = 1 / (m : ℚ) := by
  sorry

/-- **Lemma 5.2 (part 2)** [Category B — explicit `sorry`]:
`B(m) = -(C(2m, m) - 1) / m` for every `m ≥ 1`. -/
lemma B_sum_eval (m : ℕ) (hm : 1 ≤ m) :
    B_sum m = -(((2 * m).choose m : ℚ) - 1) / (m : ℚ) := by
  sorry

/-- **Lemma 5.2 (exact cancellation)**:
`A(m) - B(m) = C(2m, m) / m` for every `m ≥ 1` (`sorry`-free modulo `A_sum_eval`, `B_sum_eval`). -/
theorem A_sub_B_eq (m : ℕ) (hm : 1 ≤ m) :
    A_sum m - B_sum m = ((2 * m).choose m : ℚ) / (m : ℚ) := by
  rw [A_sum_eval m hm, B_sum_eval m hm]
  ring

end SunFranel
