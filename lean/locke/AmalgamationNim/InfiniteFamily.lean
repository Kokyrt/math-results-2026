import AmalgamationNim.Mirror

/-!
# Infinite Family of P-Positions (Theorem 1.6)

This file formalizes Section 2 of *Counterexamples and an infinite P-position family
in Amalgamation Nim*:

  For all nonnegative integers `k₁, k₂, k₄`,
    `⟨2k₁ + 1, 2k₂ + 1, 0, 2k₄ + 1⟩ ∈ P`.

The proof proceeds by induction on `k₄` (with `k₁, k₂` fixed), checking all 13
legal move types (7 reductions/removals, 3 distinct merges, 3 equal merges).
-/

namespace AmalgamationNim

/-- Half of the paired part of `⟨2k₁+1, 2k₂+1, 0, 2k₄+1⟩`. -/
def familyM (k₁ k₂ k₄ : ℕ) : Pos :=
  Multiset.replicate k₁ p1 + Multiset.replicate k₂ p2 + Multiset.replicate k₄ p4

/-- Explicit decomposition of `ofCounts (2*k₁+1) (2*k₂+1) 0 (2*k₄+1)` as
`p1 ::ₘ p2 ::ₘ p4 ::ₘ (familyM k₁ k₂ k₄ + familyM k₁ k₂ k₄)`. -/
theorem ofCounts_family_eq (k₁ k₂ k₄ : ℕ) :
    ofCounts (2 * k₁ + 1) (2 * k₂ + 1) 0 (2 * k₄ + 1) =
      p1 ::ₘ p2 ::ₘ p4 ::ₘ (familyM k₁ k₂ k₄ + familyM k₁ k₂ k₄) := by
  have hrep : ∀ (k : ℕ) (a : ℕ+),
      Multiset.replicate (2 * k + 1) a =
        a ::ₘ (Multiset.replicate k a + Multiset.replicate k a) := by
    intro k a
    rw [two_mul, Multiset.replicate_succ, Multiset.replicate_add]
  unfold ofCounts familyM
  rw [hrep k₁ p1, hrep k₂ p2, hrep k₄ p4]
  simp only [Multiset.replicate_zero, add_zero, ← Multiset.singleton_add]
  ac_rfl

private theorem p1_ne_p2 : p1 ≠ p2 := by intro h; have h2 := congrArg Subtype.val h; simp only [p1, p2] at h2; exact absurd h2 (by decide)
private theorem p1_ne_p4 : p1 ≠ p4 := by intro h; have h2 := congrArg Subtype.val h; simp only [p1, p4] at h2; exact absurd h2 (by decide)
private theorem p2_ne_p4 : p2 ≠ p4 := by intro h; have h2 := congrArg Subtype.val h; simp only [p2, p4] at h2; exact absurd h2 (by decide)

private theorem p1_add_p1 : p1 + p1 = p2 := Subtype.ext (by decide)
private theorem p1_add_p2 : p1 + p2 = p3 := Subtype.ext (by decide)
private theorem p1_add_p4 : p1 + p4 = p5 := Subtype.ext (by decide)
private theorem p2_add_p2 : p2 + p2 = p4 := Subtype.ext (by decide)
private theorem p2_add_p4 : p2 + p4 = p6 := Subtype.ext (by decide)

private theorem mem_family_cases {k₁ k₂ k₄ : ℕ} {x : ℕ+}
    (hx : x ∈ p1 ::ₘ p2 ::ₘ p4 ::ₘ (familyM k₁ k₂ k₄ + familyM k₁ k₂ k₄)) :
    x = p1 ∨ x = p2 ∨ x = p4 := by
  simp only [familyM, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_replicate] at hx
  rcases hx with rfl | rfl | rfl | (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩)) <;>
    simp

private theorem lt_p2_eq_p1 {y : ℕ+} (h : (y : ℕ) < (p2 : ℕ)) : y = p1 := by
  apply Subtype.ext
  have hy : 0 < (y : ℕ) := y.pos
  change (y : ℕ) = 1
  change (y : ℕ) < 2 at h
  omega

private theorem lt_p4_cases {y : ℕ+} (h : (y : ℕ) < (p4 : ℕ)) :
    y = p1 ∨ y = p2 ∨ y = p3 := by
  have hy : 0 < (y : ℕ) := y.pos
  change (y : ℕ) < 4 at h
  have : (y : ℕ) = 1 ∨ (y : ℕ) = 2 ∨ (y : ℕ) = 3 := by omega
  rcases this with h1 | h2 | h3
  · exact Or.inl (Subtype.ext h1)
  · exact Or.inr (Or.inl (Subtype.ext h2))
  · exact Or.inr (Or.inr (Subtype.ext h3))

private theorem family_count_p1 (k₁ k₂ k₄ : ℕ) :
    (p1 ::ₘ p2 ::ₘ p4 ::ₘ (familyM k₁ k₂ k₄ + familyM k₁ k₂ k₄)).count p1 = 2 * k₁ + 1 := by
  simp [familyM, Multiset.count_cons, Multiset.count_add, Multiset.count_replicate,
    p1_ne_p2, p1_ne_p4, p1_ne_p2.symm, p1_ne_p4.symm]
  omega

private theorem family_count_p2 (k₁ k₂ k₄ : ℕ) :
    (p1 ::ₘ p2 ::ₘ p4 ::ₘ (familyM k₁ k₂ k₄ + familyM k₁ k₂ k₄)).count p2 = 2 * k₂ + 1 := by
  simp [familyM, Multiset.count_cons, Multiset.count_add, Multiset.count_replicate,
    p1_ne_p2, p2_ne_p4, p1_ne_p2.symm, p2_ne_p4.symm]
  omega

private theorem family_count_p4 (k₁ k₂ k₄ : ℕ) :
    (p1 ::ₘ p2 ::ₘ p4 ::ₘ (familyM k₁ k₂ k₄ + familyM k₁ k₂ k₄)).count p4 = 2 * k₄ + 1 := by
  simp [familyM, Multiset.count_cons, Multiset.count_add, Multiset.count_replicate,
    p1_ne_p4, p2_ne_p4, p1_ne_p4.symm, p2_ne_p4.symm]
  omega

private theorem familyM_succ_k1 (k₁ k₂ k₄ : ℕ) :
    familyM (k₁ + 1) k₂ k₄ = p1 ::ₘ familyM k₁ k₂ k₄ := by
  simp only [familyM, Multiset.replicate_succ, ← Multiset.singleton_add]
  ac_rfl

private theorem familyM_succ_k2 (k₁ k₂ k₄ : ℕ) :
    familyM k₁ (k₂ + 1) k₄ = p2 ::ₘ familyM k₁ k₂ k₄ := by
  simp only [familyM, Multiset.replicate_succ, ← Multiset.singleton_add]
  ac_rfl

private theorem familyM_succ_k4 (k₁ k₂ k₄ : ℕ) :
    familyM k₁ k₂ (k₄ + 1) = p4 ::ₘ familyM k₁ k₂ k₄ := by
  simp only [familyM, Multiset.replicate_succ, ← Multiset.singleton_add]
  ac_rfl

/-- Unified move analysis for `⟨2k₁+1, 2k₂+1, 0, 2k₄+1⟩`:
every move other than `merge(4, 4)` leads to an `N`-position by Lemma 8;
`merge(4, 4)` requires `k₄ ≥ 1` and is answered by `rem(8)` using the IH. -/
private theorem family_step (k₁ k₂ k₄ : ℕ)
    (hIH : k₄ > 0 → IsP (p1 ::ₘ p2 ::ₘ p4 ::ₘ (familyM k₁ k₂ (k₄ - 1) + familyM k₁ k₂ (k₄ - 1)))) :
    IsP (p1 ::ₘ p2 ::ₘ p4 ::ₘ (familyM k₁ k₂ k₄ + familyM k₁ k₂ k₄)) := by
  rw [isP_iff_forall_move_isN]
  intro Q hmove
  set M := familyM k₁ k₂ k₄
  generalize hP : p1 ::ₘ p2 ::ₘ p4 ::ₘ (M + M) = P at hmove
  cases hmove with
  | remove Q x =>
    have hx : x = p1 ∨ x = p2 ∨ x = p4 :=
      mem_family_cases (by rw [hP]; exact Multiset.mem_cons_self x Q)
    rcases hx with rfl | rfl | rfl
    · have hR : Q = p2 ::ₘ p4 ::ₘ (M + M) := (Multiset.cons_inj_right p1).mp hP.symm
      rw [hR]; exact lemma8_b M p2 p4 (by decide)
    · have hR : Q = p1 ::ₘ p4 ::ₘ (M + M) := by
        have h1 : p2 ::ₘ Q = p2 ::ₘ p1 ::ₘ p4 ::ₘ (M + M) := by
          rw [← hP]; simp only [← Multiset.singleton_add]; ac_rfl
        exact (Multiset.cons_inj_right p2).mp h1
      rw [hR]; exact lemma8_b M p1 p4 (by decide)
    · have hR : Q = p1 ::ₘ p2 ::ₘ (M + M) := by
        have h1 : p4 ::ₘ Q = p4 ::ₘ p1 ::ₘ p2 ::ₘ (M + M) := by
          rw [← hP]; simp only [← Multiset.singleton_add]; ac_rfl
        exact (Multiset.cons_inj_right p4).mp h1
      rw [hR]; exact lemma8_b M p1 p2 (by decide)
  | reduce R x y hxy =>
    have hx : x = p1 ∨ x = p2 ∨ x = p4 :=
      mem_family_cases (by rw [hP]; exact Multiset.mem_cons_self x R)
    rcases hx with rfl | rfl | rfl
    · exfalso; have hy := y.pos; change (y : ℕ) < 1 at hxy; omega
    · have hy : y = p1 := lt_p2_eq_p1 hxy
      subst hy
      have hR : R = p1 ::ₘ p4 ::ₘ (M + M) := by
        have h1 : p2 ::ₘ R = p2 ::ₘ p1 ::ₘ p4 ::ₘ (M + M) := by
          rw [← hP]; simp only [← Multiset.singleton_add]; ac_rfl
        exact (Multiset.cons_inj_right p2).mp h1
      have hQ : p1 ::ₘ R = p4 ::ₘ ((p1 ::ₘ M) + (p1 ::ₘ M)) := by
        rw [hR]; simp only [← Multiset.singleton_add]; ac_rfl
      rw [hQ]; exact lemma8_a (p1 ::ₘ M) p4
    · have hR : R = p1 ::ₘ p2 ::ₘ (M + M) := by
        have h1 : p4 ::ₘ R = p4 ::ₘ p1 ::ₘ p2 ::ₘ (M + M) := by
          rw [← hP]; simp only [← Multiset.singleton_add]; ac_rfl
        exact (Multiset.cons_inj_right p4).mp h1
      rcases lt_p4_cases hxy with rfl | rfl | rfl
      · have hQ : p1 ::ₘ R = p2 ::ₘ ((p1 ::ₘ M) + (p1 ::ₘ M)) := by
          rw [hR]; simp only [← Multiset.singleton_add]; ac_rfl
        rw [hQ]; exact lemma8_a (p1 ::ₘ M) p2
      · have hQ : p2 ::ₘ R = p1 ::ₘ ((p2 ::ₘ M) + (p2 ::ₘ M)) := by
          rw [hR]; simp only [← Multiset.singleton_add]; ac_rfl
        rw [hQ]; exact lemma8_a (p2 ::ₘ M) p1
      · have hQ : p3 ::ₘ R = p1 ::ₘ p2 ::ₘ (p1 + p2) ::ₘ (M + M) := by
          rw [hR, p1_add_p2]; simp only [← Multiset.singleton_add]; ac_rfl
        rw [hQ]; exact lemma8_c M p1 p2
  | merge R x y =>
    have hx : x = p1 ∨ x = p2 ∨ x = p4 :=
      mem_family_cases (by rw [hP]; exact Multiset.mem_cons_self x (y ::ₘ R))
    have hy : y = p1 ∨ y = p2 ∨ y = p4 :=
      mem_family_cases (by rw [hP]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self y R))
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · -- merge(1, 1) -> 2
      have hcnt : 2 ≤ (p1 ::ₘ p2 ::ₘ p4 ::ₘ (M + M)).count p1 := by
        rw [hP, Multiset.count_cons_self, Multiset.count_cons_self]; omega
      rw [family_count_p1] at hcnt
      obtain ⟨k₁', hk1⟩ : ∃ k₁', k₁ = k₁' + 1 := ⟨k₁ - 1, by omega⟩
      have hM' : M = p1 ::ₘ familyM k₁' k₂ k₄ := by
        change familyM k₁ k₂ k₄ = _; rw [hk1]; exact familyM_succ_k1 k₁' k₂ k₄
      have hR : R = p1 ::ₘ p2 ::ₘ p4 ::ₘ (familyM k₁' k₂ k₄ + familyM k₁' k₂ k₄) := by
        have h1 : p1 ::ₘ p1 ::ₘ R =
            p1 ::ₘ p1 ::ₘ (p1 ::ₘ p2 ::ₘ p4 ::ₘ (familyM k₁' k₂ k₄ + familyM k₁' k₂ k₄)) := by
          rw [← hP, hM']; simp only [← Multiset.singleton_add]; ac_rfl
        exact (Multiset.cons_inj_right p1).mp ((Multiset.cons_inj_right p1).mp h1)
      have hQ : (p1 + p1) ::ₘ R =
          p1 ::ₘ p4 ::ₘ ((p2 ::ₘ familyM k₁' k₂ k₄) + (p2 ::ₘ familyM k₁' k₂ k₄)) := by
        rw [p1_add_p1, hR]; simp only [← Multiset.singleton_add]; ac_rfl
      rw [hQ]; exact lemma8_b (p2 ::ₘ familyM k₁' k₂ k₄) p1 p4 (by decide)
    · -- merge(1, 2) -> 3
      have hR : R = p4 ::ₘ (M + M) :=
        (Multiset.cons_inj_right p2).mp ((Multiset.cons_inj_right p1).mp hP.symm)
      rw [hR, p1_add_p2]; exact lemma8_b M p3 p4 (by decide)
    · -- merge(1, 4) -> 5
      have hR : R = p2 ::ₘ (M + M) := by
        have h1 : p1 ::ₘ p4 ::ₘ R = p1 ::ₘ p4 ::ₘ p2 ::ₘ (M + M) := by
          rw [← hP]; simp only [← Multiset.singleton_add]; ac_rfl
        exact (Multiset.cons_inj_right p4).mp ((Multiset.cons_inj_right p1).mp h1)
      rw [hR, p1_add_p4, Multiset.cons_swap]; exact lemma8_b M p2 p5 (by decide)
    · -- merge(2, 1) -> 3
      have hR : R = p4 ::ₘ (M + M) := by
        have h1 : p2 ::ₘ p1 ::ₘ R = p2 ::ₘ p1 ::ₘ p4 ::ₘ (M + M) := by
          rw [← hP]; simp only [← Multiset.singleton_add]; ac_rfl
        exact (Multiset.cons_inj_right p1).mp ((Multiset.cons_inj_right p2).mp h1)
      rw [hR, add_comm, p1_add_p2]; exact lemma8_b M p3 p4 (by decide)
    · -- merge(2, 2) -> 4
      have hcnt : 2 ≤ (p1 ::ₘ p2 ::ₘ p4 ::ₘ (M + M)).count p2 := by
        rw [hP, Multiset.count_cons_self, Multiset.count_cons_self]; omega
      rw [family_count_p2] at hcnt
      obtain ⟨k₂', hk2⟩ : ∃ k₂', k₂ = k₂' + 1 := ⟨k₂ - 1, by omega⟩
      have hM' : M = p2 ::ₘ familyM k₁ k₂' k₄ := by
        change familyM k₁ k₂ k₄ = _; rw [hk2]; exact familyM_succ_k2 k₁ k₂' k₄
      have hR : R = p1 ::ₘ p2 ::ₘ p4 ::ₘ (familyM k₁ k₂' k₄ + familyM k₁ k₂' k₄) := by
        have h1 : p2 ::ₘ p2 ::ₘ R =
            p2 ::ₘ p2 ::ₘ (p1 ::ₘ p2 ::ₘ p4 ::ₘ (familyM k₁ k₂' k₄ + familyM k₁ k₂' k₄)) := by
          rw [← hP, hM']; simp only [← Multiset.singleton_add]; ac_rfl
        exact (Multiset.cons_inj_right p2).mp ((Multiset.cons_inj_right p2).mp h1)
      have hQ : (p2 + p2) ::ₘ R =
          p1 ::ₘ p2 ::ₘ ((p4 ::ₘ familyM k₁ k₂' k₄) + (p4 ::ₘ familyM k₁ k₂' k₄)) := by
        rw [p2_add_p2, hR]; simp only [← Multiset.singleton_add]; ac_rfl
      rw [hQ]; exact lemma8_b (p4 ::ₘ familyM k₁ k₂' k₄) p1 p2 (by decide)
    · -- merge(2, 4) -> 6
      have hR : R = p1 ::ₘ (M + M) := by
        have h1 : p2 ::ₘ p4 ::ₘ R = p2 ::ₘ p4 ::ₘ p1 ::ₘ (M + M) := by
          rw [← hP]; simp only [← Multiset.singleton_add]; ac_rfl
        exact (Multiset.cons_inj_right p4).mp ((Multiset.cons_inj_right p2).mp h1)
      rw [hR, p2_add_p4, Multiset.cons_swap]; exact lemma8_b M p1 p6 (by decide)
    · -- merge(4, 1) -> 5
      have hR : R = p2 ::ₘ (M + M) := by
        have h1 : p4 ::ₘ p1 ::ₘ R = p4 ::ₘ p1 ::ₘ p2 ::ₘ (M + M) := by
          rw [← hP]; simp only [← Multiset.singleton_add]; ac_rfl
        exact (Multiset.cons_inj_right p1).mp ((Multiset.cons_inj_right p4).mp h1)
      rw [hR, add_comm, p1_add_p4, Multiset.cons_swap]; exact lemma8_b M p2 p5 (by decide)
    · -- merge(4, 2) -> 6
      have hR : R = p1 ::ₘ (M + M) := by
        have h1 : p4 ::ₘ p2 ::ₘ R = p4 ::ₘ p2 ::ₘ p1 ::ₘ (M + M) := by
          rw [← hP]; simp only [← Multiset.singleton_add]; ac_rfl
        exact (Multiset.cons_inj_right p2).mp ((Multiset.cons_inj_right p4).mp h1)
      rw [hR, add_comm, p2_add_p4, Multiset.cons_swap]; exact lemma8_b M p1 p6 (by decide)
    · -- merge(4, 4) -> 8: impossible when k₄ = 0; otherwise reply rem(8) and apply IH
      have hcnt : 2 ≤ (p1 ::ₘ p2 ::ₘ p4 ::ₘ (M + M)).count p4 := by
        rw [hP, Multiset.count_cons_self, Multiset.count_cons_self]; omega
      rw [family_count_p4] at hcnt
      have hk4pos : k₄ > 0 := by omega
      have hM' : M = p4 ::ₘ familyM k₁ k₂ (k₄ - 1) := by
        have hk4 : k₄ = (k₄ - 1) + 1 := by omega
        change familyM k₁ k₂ k₄ = _
        conv_lhs => rw [hk4]
        exact familyM_succ_k4 k₁ k₂ (k₄ - 1)
      have hR : R = p1 ::ₘ p2 ::ₘ p4 ::ₘ (familyM k₁ k₂ (k₄ - 1) + familyM k₁ k₂ (k₄ - 1)) := by
        have h1 : p4 ::ₘ p4 ::ₘ R =
            p4 ::ₘ p4 ::ₘ (p1 ::ₘ p2 ::ₘ p4 ::ₘ (familyM k₁ k₂ (k₄ - 1) + familyM k₁ k₂ (k₄ - 1))) := by
          rw [← hP, hM']; simp only [← Multiset.singleton_add]; ac_rfl
        exact (Multiset.cons_inj_right p4).mp ((Multiset.cons_inj_right p4).mp h1)
      refine ⟨R, Move.remove R (p4 + p4), ?_⟩
      rw [hR]
      exact hIH hk4pos

/-- **Theorem 1.6** (Infinite family of `P`-positions):
For all nonnegative integers `k₁, k₂, k₄`, `⟨2k₁+1, 2k₂+1, 0, 2k₄+1⟩ ∈ P`. -/
theorem theorem_1_6 (k₁ k₂ k₄ : ℕ) :
    IsP (ofCounts (2 * k₁ + 1) (2 * k₂ + 1) 0 (2 * k₄ + 1)) := by
  rw [ofCounts_family_eq]
  induction k₄ with
  | zero =>
    exact family_step k₁ k₂ 0 (fun h => absurd h (by omega))
  | succ k₄ ih =>
    exact family_step k₁ k₂ (k₄ + 1) (fun _ => ih)

end AmalgamationNim
