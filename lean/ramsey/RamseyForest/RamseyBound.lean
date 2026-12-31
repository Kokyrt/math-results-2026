import RamseyForest.ForestDecomp

/-!
# Linear Ordered Ramsey Bound and Exact Value for `ℓ = 3` (Theorem 3.1 & Corollary 3.2)

This file formalizes Section 3 of `ramsey-forest-decomposition.tex`:
- `exists_proper_coloring_of_apFree`: greedy coloring along a `(2ℓ - 5)`-degeneracy
  ordering gives `χ(B) ≤ 2(ℓ - 2)` (Corollary 2.2).
- `theorem_3_1_ramsey_upper`: `R_ord(K_k, AP_ℓ) ≤ 2(ℓ - 2)(k - 1) + 1` for all
  `k ≥ 2` and `ℓ ≥ 3`.
- `corollary_3_2_lower`: `R_ord(K_k, AP_3) > 2k - 2` via the blue matching
  `(0, 1), (2, 3), ..., (2k - 4, 2k - 3)`.
- `corollary_3_2_exact`: `R_ord(K_k, AP_3) = 2k - 1` for all `k ≥ 2`.
-/

open scoped BigOperators

namespace RamseyForest

/-- **Corollary 2.2 (chromatic number)**: Every `AP_ℓ`-free ordered graph (`ℓ ≥ 3`)
on a finite linearly ordered type `V` admits a proper `2(ℓ - 2)`-coloring. -/
theorem exists_proper_coloring_of_apFree {V : Type*} [Fintype V] [LinearOrder V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hfree : APFree B ℓ) :
    ∃ c : V → Fin (2 * (ℓ - 2)), ∀ u v, B.Adj u v → c u ≠ c v := by
  classical
  -- Prove by induction on `S.card` that every `S : Finset V` admits a proper coloring on `S`.
  have hS_col : ∀ (m : ℕ) (S : Finset V), S.card = m →
      ∃ c : V → Fin (2 * (ℓ - 2)), ∀ u ∈ S, ∀ v ∈ S, B.Adj u v → c u ≠ c v := by
    intro m
    induction m with
    | zero =>
      intro S hcard
      have hpos : 0 < 2 * (ℓ - 2) := by omega
      refine ⟨fun _ => ⟨0, hpos⟩, fun u hu => ?_⟩
      rw [Finset.card_eq_zero.mp hcard] at hu
      cases hu
    | succ m ih =>
      intro S hcard
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvS, hv_deg⟩ := exists_low_degree_vertex B hℓ hfree S hne
      have herase_card : (S.erase v).card = m := by
        rw [Finset.card_erase_of_mem hvS, hcard]
        omega
      obtain ⟨c', hc'⟩ := ih (S.erase v) herase_card
      let nbrs : Finset V := S.filter (fun u => B.Adj v u)
      let used : Finset (Fin (2 * (ℓ - 2))) := nbrs.image c'
      have hused_lt : used.card < (Finset.univ : Finset (Fin (2 * (ℓ - 2)))).card := by
        have h1 : used.card ≤ nbrs.card := Finset.card_image_le
        have h2 : (Finset.univ : Finset (Fin (2 * (ℓ - 2)))).card = 2 * (ℓ - 2) := by simp
        have h3 : nbrs.card ≤ 2 * ℓ - 5 := hv_deg
        omega
      have hex_col : (Finset.univ \ used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset (Fin (2 * (ℓ - 2)))) ⊆ used :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨col, hcol⟩ := hex_col
      have hcol_not_used : col ∉ used := (Finset.mem_sdiff.mp hcol).2
      let c : V → Fin (2 * (ℓ - 2)) := Function.update c' v col
      refine ⟨c, ?_⟩
      intro x hx y hy hadj
      by_cases hxv : x = v
      · subst hxv
        have hyv : y ≠ x := B.ne_of_adj hadj.symm
        have hynbr : y ∈ nbrs := Finset.mem_filter.mpr ⟨hy, hadj⟩
        simp only [c, Function.update_self, Function.update_of_ne hyv]
        intro heq
        exact hcol_not_used (Finset.mem_image.mpr ⟨y, hynbr, heq.symm⟩)
      · by_cases hyv : y = v
        · subst hyv
          have hxnbr : x ∈ nbrs := Finset.mem_filter.mpr ⟨hx, hadj.symm⟩
          simp only [c, Function.update_self, Function.update_of_ne hxv]
          intro heq
          exact hcol_not_used (Finset.mem_image.mpr ⟨x, hxnbr, heq⟩)
        · simp only [c, Function.update_of_ne hxv, Function.update_of_ne hyv]
          exact hc' x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hadj
  obtain ⟨c, hc⟩ := hS_col (Fintype.card V) Finset.univ Finset.card_univ
  exact ⟨c, fun u v hadj => hc u (Finset.mem_univ u) v (Finset.mem_univ v) hadj⟩

/-- **Theorem 3.1**: For all integers `k ≥ 2` and `ℓ ≥ 3`,
`R_ord(K_k, AP_ℓ) ≤ 2(ℓ - 2)(k - 1) + 1`. -/
theorem theorem_3_1_ramsey_upper {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 3 ≤ ℓ) :
    HasOrderedRamseyProperty (2 * (ℓ - 2) * (k - 1) + 1) k ℓ := by
  classical
  intro B
  by_cases hAP : HasAP B ℓ
  · exact Or.inr hAP
  · left
    obtain ⟨c, hc⟩ := exists_proper_coloring_of_apFree B hℓ hAP
    -- Pigeonhole principle on the `2(ℓ - 2)` color classes.
    have hsum :
        ∑ col : Fin (2 * (ℓ - 2)), (Finset.univ.filter (fun v => c v = col)).card =
          2 * (ℓ - 2) * (k - 1) + 1 := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (f := c) (s := (Finset.univ : Finset (Fin (2 * (ℓ - 2) * (k - 1) + 1))))
        (t := (Finset.univ : Finset (Fin (2 * (ℓ - 2)))))
        (fun _ _ => Finset.mem_univ _)
      simpa using hpart.symm
    have hex_large : ∃ col : Fin (2 * (ℓ - 2)),
        k ≤ (Finset.univ.filter (fun v => c v = col)).card := by
      by_contra hno
      push_neg at hno
      have hle :
          ∑ col : Fin (2 * (ℓ - 2)), (Finset.univ.filter (fun v => c v = col)).card ≤
            ∑ _col : Fin (2 * (ℓ - 2)), (k - 1) :=
        Finset.sum_le_sum (fun col _ => by have := hno col; omega)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega
    obtain ⟨col, hcol_card⟩ := hex_large
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcol_card
    refine ⟨S, hS_card, ?_⟩
    intro u hu v hv _ hadj
    have hcu : c u = col := (Finset.mem_filter.mp (hS_sub hu)).2
    have hcv : c v = col := (Finset.mem_filter.mp (hS_sub hv)).2
    exact hc u v hadj (hcu.trans hcv.symm)

/-- Lower-bound coloring for `ℓ = 3` on `2k - 2` vertices: blue edges are
`(0, 1), (2, 3), ..., (2k - 4, 2k - 3)`. -/
def matchingGraph (k : ℕ) : SimpleGraph (Fin (2 * k - 2)) where
  Adj u v := u.val / 2 = v.val / 2 ∧ u ≠ v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

theorem matchingGraph_apFree (k : ℕ) : APFree (matchingGraph k) 3 := by
  rw [apFree_three_iff_atMostOneLeftNeighbor]
  intro v u₁ u₂ hu₁ hu₂ h₁ h₂
  apply Fin.ext
  have hv1 : u₁.val < v.val := hu₁
  have hv2 : u₂.val < v.val := hu₂
  have hq1 : u₁.val / 2 = v.val / 2 := h₁.1
  have hq2 : u₂.val / 2 = v.val / 2 := h₂.1
  omega

theorem matchingGraph_no_red_clique {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasRedClique (matchingGraph k) k := by
  rintro ⟨S, hScard, hind⟩
  let f : Fin (2 * k - 2) → Fin (k - 1) := fun v => ⟨v.val / 2, by omega⟩
  have hinj : Set.InjOn f S := by
    intro u hu v hv heq
    by_contra hne
    have hdiv : u.val / 2 = v.val / 2 := congrArg Fin.val heq
    exact hind u hu v hv hne ⟨hdiv, hne⟩
  have hle : S.card ≤ (Finset.univ : Finset (Fin (k - 1))).card := by
    calc
      S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin (k - 1))).card := Finset.card_le_card (Finset.subset_univ _)
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- **Corollary 3.2 (lower bound)**: `R_ord(K_k, AP_3) > 2k - 2` for all `k ≥ 2`. -/
theorem corollary_3_2_lower {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasOrderedRamseyProperty (2 * k - 2) k 3 := by
  intro h
  rcases h (matchingGraph k) with hred | hblue
  · exact matchingGraph_no_red_clique hk hred
  · exact matchingGraph_apFree k hblue

/-- **Corollary 3.2 (exact value)**: For all `k ≥ 2`, `R_ord(K_k, AP_3) = 2k - 1`
(upper bound holds at `2k - 1` and fails at `2k - 2`). -/
theorem corollary_3_2_exact {k : ℕ} (hk : 2 ≤ k) :
    HasOrderedRamseyProperty (2 * k - 1) k 3 ∧
    ¬ HasOrderedRamseyProperty (2 * k - 2) k 3 := by
  constructor
  · have hup := theorem_3_1_ramsey_upper (k := k) (ℓ := 3) hk (by decide)
    have heq : 2 * (3 - 2) * (k - 1) + 1 = 2 * k - 1 := by omega
    rwa [heq] at hup
  · exact corollary_3_2_lower hk

end RamseyForest
