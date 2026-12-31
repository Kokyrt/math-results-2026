import AmalgamationNim.Basic

/-!
# Mirror Positions (Locke–Handley Lemma 6) and Odd-Multiplicity Lemmas (Lemma 8)

This file proves:
- `isMirror_iff_exists_double`: a position has all even multiplicities iff it has
  the form `M + M`.
- `isP_double` / `lemma6_mirror`: every mirror position is a `P`-position
  (Locke–Handley, Lemma 6; Lemma 1.1 of the paper).
- `lemma8_a`, `lemma8_b`, `lemma8_c`: positions with `|O| = 1`, `|O| = 2`, or
  `O = {i, j, i + j}` are `N`-positions (Locke–Handley, Lemma 8; Lemma 1.2).
-/

namespace AmalgamationNim

/-- A mirror position is one in which every heap size occurs with even multiplicity. -/
def IsMirror (P : Pos) : Prop :=
  ∀ a : ℕ+, Even (P.count a)

/-- Characterization of mirror positions as doubled multisets `M + M`. -/
theorem isMirror_iff_exists_double (P : Pos) :
    IsMirror P ↔ ∃ M : Pos, P = M + M := by
  constructor
  · intro hM
    induction hcard : P.card using Nat.strong_induction_on generalizing P with
    | _ n ih =>
      by_cases h0 : P = 0
      · exact ⟨0, by simp [h0]⟩
      · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h0
        have hpos : 0 < P.count a := Multiset.count_pos.mpr ha
        obtain ⟨k, hk⟩ := hM a
        have hkpos : 1 ≤ k := by omega
        have ha2 : 2 ≤ P.count a := by omega
        let P₁ : Pos := P.erase a
        have hP1 : a ::ₘ P₁ = P := Multiset.cons_erase ha
        have ha1 : a ∈ P₁ := by
          rw [← Multiset.count_pos]
          have hc : P₁.count a = P.count a - 1 := Multiset.count_erase_self a P
          omega
        let P₂ : Pos := P₁.erase a
        have hP2 : a ::ₘ P₂ = P₁ := Multiset.cons_erase ha1
        have hPeq : P = a ::ₘ a ::ₘ P₂ := by
          rw [← hP1, ← hP2]
        have hM2 : IsMirror P₂ := by
          intro b
          by_cases hba : b = a
          · subst hba
            refine ⟨k - 1, ?_⟩
            have hcnt : P.count b = P₂.count b + 2 := by
              rw [hPeq, Multiset.count_cons_self, Multiset.count_cons_self]
            omega
          · have hcnt : P.count b = P₂.count b := by
              rw [hPeq, Multiset.count_cons_of_ne hba, Multiset.count_cons_of_ne hba]
            rw [← hcnt]
            exact hM b
        have hlt : P₂.card < n := by
          rw [← hcard, hPeq]
          simp only [Multiset.card_cons]
          omega
        obtain ⟨M₂, hM2eq⟩ := ih P₂.card hlt P₂ hM2 rfl
        refine ⟨a ::ₘ M₂, ?_⟩
        rw [hPeq, hM2eq, Multiset.cons_add, Multiset.add_cons]
  · rintro ⟨M, rfl⟩ a
    refine ⟨M.count a, ?_⟩
    rw [Multiset.count_add]

/-- Every doubled position `M + M` is a `P`-position (strategy-stealing / mirror reply). -/
theorem isP_double : ∀ M : Pos, IsP (M + M) := by
  intro M
  induction hpot : potential M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    rw [isP_iff_forall_move_isN]
    intro Q hmove
    obtain ⟨P, hP : P = M + M⟩ : ∃ P : Pos, P = M + M := ⟨M + M, rfl⟩
    rw [← hP] at hmove
    cases hmove with
    | remove Q x =>
      -- Here `M + M = x ::ₘ Q` and `Q = Q`.
      have hEq : M + M = _ := hP.symm
      have hx : x ∈ M := by
        have : x ∈ M + M := by rw [hEq]; exact Multiset.mem_cons_self x Q
        simpa [Multiset.mem_add] using this
      let M' : Pos := M.erase x
      have hM : M = x ::ₘ M' := (Multiset.cons_erase hx).symm
      have hR : Q = x ::ₘ (M' + M') := by
        have h1 : x ::ₘ Q = x ::ₘ x ::ₘ (M' + M') := by
          calc x ::ₘ Q = M + M := hEq.symm
            _ = (x ::ₘ M') + (x ::ₘ M') := by rw [hM]
            _ = x ::ₘ x ::ₘ (M' + M') := by rw [Multiset.cons_add, Multiset.add_cons]
        exact (Multiset.cons_inj_right x).mp h1
      refine ⟨M' + M', ?_, ?_⟩
      · rw [hR]; exact Move.remove (M' + M') x
      · have hlt : potential M' < n := by
          rw [← hpot, hM, potential_cons]
          have hxpos : 0 < (x : ℕ) := x.pos
          omega
        exact ih (potential M') hlt M' rfl
    | reduce R x y hxy =>
      -- Here `M + M = x ::ₘ R` and `Q = y ::ₘ R`.
      have hEq : M + M = _ := hP.symm
      have hx : x ∈ M := by
        have : x ∈ M + M := by rw [hEq]; exact Multiset.mem_cons_self x R
        simpa [Multiset.mem_add] using this
      let M' : Pos := M.erase x
      have hM : M = x ::ₘ M' := (Multiset.cons_erase hx).symm
      have hR : R = x ::ₘ (M' + M') := by
        have h1 : x ::ₘ R = x ::ₘ x ::ₘ (M' + M') := by
          calc x ::ₘ R = M + M := hEq.symm
            _ = (x ::ₘ M') + (x ::ₘ M') := by rw [hM]
            _ = x ::ₘ x ::ₘ (M' + M') := by rw [Multiset.cons_add, Multiset.add_cons]
        exact (Multiset.cons_inj_right x).mp h1
      refine ⟨(y ::ₘ M') + (y ::ₘ M'), ?_, ?_⟩
      · rw [hR, Multiset.cons_swap, Multiset.cons_add, Multiset.add_cons]
        exact Move.reduce (y ::ₘ (M' + M')) x y hxy
      · have hlt : potential (y ::ₘ M') < n := by
          rw [← hpot, hM, potential_cons, potential_cons]
          omega
        exact ih (potential (y ::ₘ M')) hlt (y ::ₘ M') rfl
    | merge R x y =>
      -- Here `M + M = x ::ₘ y ::ₘ R` and `Q = (x + y) ::ₘ R`.
      have hEq : M + M = _ := hP.symm
      have hx : x ∈ M := by
        have : x ∈ M + M := by rw [hEq]; exact Multiset.mem_cons_self x (y ::ₘ R)
        simpa [Multiset.mem_add] using this
      let M₁ : Pos := M.erase x
      have hM1 : M = x ::ₘ M₁ := (Multiset.cons_erase hx).symm
      by_cases hxy : x = y
      · subst hxy
        have hR : R = M₁ + M₁ := by
          have h1 : x ::ₘ x ::ₘ R = x ::ₘ x ::ₘ (M₁ + M₁) := by
            calc x ::ₘ x ::ₘ R = M + M := hEq.symm
              _ = (x ::ₘ M₁) + (x ::ₘ M₁) := by rw [hM1]
              _ = x ::ₘ x ::ₘ (M₁ + M₁) := by rw [Multiset.cons_add, Multiset.add_cons]
          exact (Multiset.cons_inj_right x).mp ((Multiset.cons_inj_right x).mp h1)
        refine ⟨M₁ + M₁, ?_, ?_⟩
        · rw [hR]; exact Move.remove (M₁ + M₁) (x + x)
        · have hlt : potential M₁ < n := by
            rw [← hpot, hM1, potential_cons]
            have hxpos : 0 < (x : ℕ) := x.pos
            omega
          exact ih (potential M₁) hlt M₁ rfl
      · have hyM : y ∈ M := by
          have : y ∈ M + M := by
            rw [hEq]
            exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self y R)
          simpa [Multiset.mem_add] using this
        have hy1 : y ∈ M₁ := (Multiset.mem_erase_of_ne (Ne.symm hxy)).mpr hyM
        let M₂ : Pos := M₁.erase y
        have hM2 : M₁ = y ::ₘ M₂ := (Multiset.cons_erase hy1).symm
        have hM : M = x ::ₘ y ::ₘ M₂ := by rw [hM1, hM2]
        have hR : R = x ::ₘ y ::ₘ (M₂ + M₂) := by
          have h1 : x ::ₘ y ::ₘ R = x ::ₘ y ::ₘ (x ::ₘ y ::ₘ (M₂ + M₂)) := by
            calc x ::ₘ y ::ₘ R = M + M := hEq.symm
              _ = (x ::ₘ y ::ₘ M₂) + (x ::ₘ y ::ₘ M₂) := by rw [hM]
              _ = x ::ₘ y ::ₘ (x ::ₘ y ::ₘ (M₂ + M₂)) := by
                rw [Multiset.cons_add, Multiset.cons_add, Multiset.add_cons, Multiset.add_cons]
          exact (Multiset.cons_inj_right y).mp ((Multiset.cons_inj_right x).mp h1)
        refine ⟨((x + y) ::ₘ M₂) + ((x + y) ::ₘ M₂), ?_, ?_⟩
        · rw [hR, Multiset.cons_add, Multiset.add_cons]
          have hswap :
              (x + y) ::ₘ x ::ₘ y ::ₘ (M₂ + M₂) = x ::ₘ y ::ₘ ((x + y) ::ₘ (M₂ + M₂)) := by
            rw [Multiset.cons_swap (x + y) x, Multiset.cons_swap (x + y) y]
          rw [hswap]
          exact Move.merge ((x + y) ::ₘ (M₂ + M₂)) x y
        · have hlt : potential ((x + y) ::ₘ M₂) < n := by
            rw [← hpot, hM, potential_cons, potential_cons, potential_cons, PNat.add_coe]
            omega
          exact ih (potential ((x + y) ::ₘ M₂)) hlt ((x + y) ::ₘ M₂) rfl

/-- **Locke–Handley Lemma 6** (Lemma 1.1 of the paper):
Every mirror position is a `P`-position. -/
theorem lemma6_mirror {P : Pos} (h : IsMirror P) : IsP P := by
  obtain ⟨M, rfl⟩ := (isMirror_iff_exists_double P).mp h
  exact isP_double M

/-- **Locke–Handley Lemma 8(a)**: a single odd-multiplicity heap size yields an `N`-position. -/
theorem lemma8_a (M : Pos) (a : ℕ+) : IsN (a ::ₘ (M + M)) :=
  ⟨M + M, Move.remove (M + M) a, isP_double M⟩

/-- **Locke–Handley Lemma 8(b)**: two distinct odd-multiplicity heap sizes yield an `N`-position. -/
theorem lemma8_b (M : Pos) (a b : ℕ+) (h : (a : ℕ) < (b : ℕ)) :
    IsN (a ::ₘ b ::ₘ (M + M)) := by
  refine ⟨(a ::ₘ M) + (a ::ₘ M), ?_, isP_double (a ::ₘ M)⟩
  rw [Multiset.cons_swap a b, Multiset.cons_add, Multiset.add_cons]
  exact Move.reduce (a ::ₘ (M + M)) b a h

/-- Symmetric form of Lemma 8(b) when only `a ≠ b` is known. -/
theorem lemma8_b_ne (M : Pos) (a b : ℕ+) (h : a ≠ b) :
    IsN (a ::ₘ b ::ₘ (M + M)) := by
  rcases lt_or_gt_of_ne (fun heq => h (Subtype.ext heq)) with hlt | hgt
  · exact lemma8_b M a b hlt
  · rw [Multiset.cons_swap]
    exact lemma8_b M b a hgt

/-- **Locke–Handley Lemma 8(c)**: three odd-multiplicity heap sizes `{i, j, i + j}` yield
an `N`-position (replying `merge(i, j) → i + j`). -/
theorem lemma8_c (M : Pos) (i j : ℕ+) :
    IsN (i ::ₘ j ::ₘ (i + j) ::ₘ (M + M)) := by
  refine ⟨((i + j) ::ₘ M) + ((i + j) ::ₘ M), ?_, isP_double ((i + j) ::ₘ M)⟩
  rw [Multiset.cons_add, Multiset.add_cons]
  exact Move.merge ((i + j) ::ₘ (M + M)) i j

end AmalgamationNim
