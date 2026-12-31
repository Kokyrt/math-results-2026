import AmalgamationNim.Decision

/-!
# Counterexamples to Locke–Handley Conjecture 10 (Theorem 1.4 & Table 1)

This file proves that the three counterexamples reported in Section 1 / Table 1 of
*Counterexamples and an infinite P-position family in Amalgamation Nim* are `P`-positions:

1. `⟨3, 3, 5, 1⟩` (`counterexample_3351`)
2. `⟨3, 1, 5, 3⟩` (`counterexample_3153`)
3. `⟨1, 1, 5, 9⟩` (`counterexample_1159`)

and deduces `not_conjecture10 : ¬ Conjecture10`.

**Trust note**: Each finite evaluation `decideP ... = true` is discharged by `native_decide`,
which invokes the Lean 4 compiler rather than the kernel reducer. All mathematical soundness
(that `decideP p = true → IsP (toPos p)`) is kernel-checked in `AmalgamationNim/Decision.lean`
with zero `sorry`.
-/

namespace AmalgamationNim

/-- Executable list constructor corresponding to `ofCounts b₁ b₂ b₃ b₄`. -/
def ofCountsList (b₁ b₂ b₃ b₄ : ℕ) : LPos :=
  List.replicate b₁ 1 ++ List.replicate b₂ 2 ++ List.replicate b₃ 3 ++ List.replicate b₄ 4

theorem validList_ofCountsList (b₁ b₂ b₃ b₄ : ℕ) :
    ValidList (ofCountsList b₁ b₂ b₃ b₄) := by
  intro x hx
  unfold ofCountsList at hx
  simp only [List.mem_append, List.mem_replicate] at hx
  rcases hx with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega

private theorem toPos_append (l₁ l₂ : LPos) :
    toPos (l₁ ++ l₂) = toPos l₁ + toPos l₂ := by
  simp [toPos, List.filterMap_append]

private theorem toPos_replicate {n a : ℕ} (ha : 0 < a) :
    toPos (List.replicate n a) = Multiset.replicate n (pnatOf a ha) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, toPos_cons ha, ih, Multiset.replicate_succ]

theorem toPos_ofCountsList (b₁ b₂ b₃ b₄ : ℕ) :
    toPos (ofCountsList b₁ b₂ b₃ b₄) = ofCounts b₁ b₂ b₃ b₄ := by
  unfold ofCountsList ofCounts
  rw [toPos_append, toPos_append, toPos_append,
      toPos_replicate (by decide : 0 < 1),
      toPos_replicate (by decide : 0 < 2),
      toPos_replicate (by decide : 0 < 3),
      toPos_replicate (by decide : 0 < 4)]
  rfl

/-- Counterexample 1: `⟨3, 3, 5, 1⟩ ∈ P` (smallest counterexample, 12 heaps, `ε = 40`). -/
theorem counterexample_3351 : IsP (ofCounts 3 3 5 1) := by
  rw [← toPos_ofCountsList]
  exact isP_of_decideP (validList_ofCountsList 3 3 5 1) (by native_decide)

/-- Counterexample 2: `⟨3, 1, 5, 3⟩ ∈ P` (12 heaps, `ε = 44`). -/
theorem counterexample_3153 : IsP (ofCounts 3 1 5 3) := by
  rw [← toPos_ofCountsList]
  exact isP_of_decideP (validList_ofCountsList 3 1 5 3) (by native_decide)

set_option maxHeartbeats 3200000 in
/-- Counterexample 3: `⟨1, 1, 5, 9⟩ ∈ P` (16 heaps, `ε = 70`). -/
theorem counterexample_1159 : IsP (ofCounts 1 1 5 9) := by
  rw [← toPos_ofCountsList]
  exact isP_of_decideP (validList_ofCountsList 1 1 5 9) (by native_decide)

/-- **Theorem 1.4**: Locke–Handley Conjecture 10 is false. -/
theorem not_conjecture10 : ¬ Conjecture10 := by
  intro hconj
  have hN : IsN (ofCounts 3 3 5 1) :=
    hconj 3 3 5 1 ⟨4, by decide⟩ (Or.inl ⟨1, by decide⟩)
  exact not_isP_and_isN (ofCounts 3 3 5 1) ⟨counterexample_3351, hN⟩

end AmalgamationNim
