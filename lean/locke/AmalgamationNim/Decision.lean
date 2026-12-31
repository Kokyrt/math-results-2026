import AmalgamationNim.Mirror

/-!
# Verified Memoized Decision Procedure for Amalgamation Nim

This file constructs an executable, memoized decision procedure `decideP : List ℕ → Bool`
for normal-play Amalgamation Nim, using:
- sorted `List ℕ` as canonical position representation,
- a self-contained `Trie` memoization table (avoiding `Std.HashMap` / `RBMap` version drift),
- Lemma 6 (mirror positions) and Lemma 8(a)–(c) (odd-multiplicity shortcuts) via `oddElems`,
- fuel-indexed structural recursion on `potentialList p` (avoiding `termination_by` WF drift).

Main soundness theorem:
  `theorem isP_of_decideP {p : List ℕ} (hp : ValidList p) (h : decideP p = true) : IsP (toPos p)`
-/

namespace AmalgamationNim

/-- Build a `ℕ+` from a positive natural (avoids anonymous-constructor
unfolding issues with the semireducible `PNat` definition). -/
def pnatOf (n : ℕ) (h : 0 < n) : ℕ+ := ⟨n, h⟩

/-- Executable representation of a position as a list of positive natural numbers. -/
abbrev LPos := List ℕ

/-- Validity predicate: all entries in the list are strictly positive. -/
def ValidList (l : LPos) : Prop :=
  ∀ x ∈ l, 0 < x

/-- Interpret a list of natural numbers as a `Pos` (`Multiset ℕ+`), dropping any zeros. -/
def toPos (l : LPos) : Pos :=
  ((l.filterMap (fun n => if h : 0 < n then some (pnatOf n h) else none) : List ℕ+) : Multiset ℕ+)

@[simp] theorem toPos_nil : toPos [] = 0 := rfl

theorem toPos_cons {a : ℕ} (ha : 0 < a) (l : LPos) :
    toPos (a :: l) = (pnatOf a ha) ::ₘ toPos l := by
  simp only [toPos, List.filterMap_cons, dif_pos ha]
  exact (Multiset.cons_coe _ _).symm

theorem validList_nil : ValidList [] := by
  intro x hx; cases hx

theorem validList_cons {a : ℕ} {l : LPos} :
    ValidList (a :: l) ↔ 0 < a ∧ ValidList l := by
  simp [ValidList]

/-- Insert `x` into a nondecreasing list. -/
def insertSorted (x : ℕ) : LPos → LPos
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

theorem validList_insertSorted {x : ℕ} {l : LPos} (hx : 0 < x) (hl : ValidList l) :
    ValidList (insertSorted x l) := by
  induction l with
  | nil =>
    intro a ha; simp [insertSorted] at ha; subst ha; exact hx
  | cons y ys ih =>
    rcases validList_cons.mp hl with ⟨hy, hys⟩
    unfold insertSorted
    split
    · intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | hmem
      · exact hx
      · exact hy
      · exact hys a hmem
    · exact validList_cons.mpr ⟨hy, ih hys⟩

theorem toPos_insertSorted {x : ℕ} (hx : 0 < x) (l : LPos) (hl : ValidList l) :
    toPos (insertSorted x l) = (pnatOf x hx) ::ₘ toPos l := by
  induction l with
  | nil =>
    simp [insertSorted, toPos_cons hx]
  | cons y ys ih =>
    rcases validList_cons.mp hl with ⟨hy, hys⟩
    unfold insertSorted
    split
    · rw [toPos_cons hx, toPos_cons hy]
    · rw [toPos_cons hy, ih hys, toPos_cons hy, Multiset.cons_swap (pnatOf x hx) (pnatOf y hy) (toPos ys)]

/-- Insertion sort on `LPos`. -/
def sortList : LPos → LPos
  | [] => []
  | x :: xs => insertSorted x (sortList xs)

theorem validList_sortList {l : LPos} (hl : ValidList l) : ValidList (sortList l) := by
  induction l with
  | nil => exact validList_nil
  | cons x xs ih =>
    rcases validList_cons.mp hl with ⟨hx, hxs⟩
    exact validList_insertSorted hx (ih hxs)

theorem toPos_sortList {l : LPos} (hl : ValidList l) : toPos (sortList l) = toPos l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rcases validList_cons.mp hl with ⟨hx, hxs⟩
    rw [sortList, toPos_insertSorted hx _ (validList_sortList hxs), ih hxs, toPos_cons hx]

/-- Potential `ε` computed directly on `LPos`. -/
def potentialList : LPos → ℕ
  | [] => 0
  | x :: xs => (1 + x) + potentialList xs

theorem potentialList_eq_potential {l : LPos} (hl : ValidList l) :
    potentialList l = potential (toPos l) := by
  induction l with
  | nil => simp [potentialList]
  | cons x xs ih =>
    rcases validList_cons.mp hl with ⟨hx, hxs⟩
    rw [potentialList, toPos_cons hx, potential_cons, ih hxs]; simp [pnatOf]

/-! ### Odd-multiplicity cancellation and Lemma 6 / Lemma 8 shortcut -/

/-- Cancel adjacent equal pairs in a list. On a sorted list this extracts the exact set
of heap sizes of odd multiplicity; soundness holds unconditionally for any list. -/
def oddElems : LPos → LPos
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x == y then oddElems rest else x :: oddElems (y :: rest)

theorem oddElems_decomp : ∀ (l : LPos), ValidList l →
    ∃ M : Pos, toPos l = toPos (oddElems l) + (M + M) ∧ ValidList (oddElems l) := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    intro hl
    match l with
    | [] =>
      exact ⟨0, by simp [oddElems], validList_nil⟩
    | [x] =>
      exact ⟨0, by simp [oddElems], hl⟩
    | x :: y :: rest =>
      rcases validList_cons.mp hl with ⟨hx, hyrest⟩
      rcases validList_cons.mp hyrest with ⟨hy, hrest⟩
      by_cases hxy : x = y
      · subst hxy
        have hlt : rest.length < n := by rw [← hlen]; simp; omega
        obtain ⟨M, hMeq, hMval⟩ := ih rest.length hlt rest rfl hrest
        refine ⟨(pnatOf x hx) ::ₘ M, ?_, ?_⟩
        · simp only [oddElems, beq_self_eq_true, ↓reduceIte]
          rw [toPos_cons hx, toPos_cons hx, hMeq]
          simp only [← Multiset.singleton_add]
          ac_rfl
        · simp only [oddElems, beq_self_eq_true, ↓reduceIte]
          exact hMval
      · have hbeq : (x == y) = false := beq_false_of_ne hxy
        have hlt : (y :: rest).length < n := by rw [← hlen]; simp
        obtain ⟨M, hMeq, hMval⟩ := ih (y :: rest).length hlt (y :: rest) rfl hyrest
        refine ⟨M, ?_, ?_⟩
        · simp only [oddElems, hbeq, Bool.false_eq_true, ↓reduceIte]
          rw [toPos_cons hx, toPos_cons hx, hMeq, Multiset.cons_add (pnatOf x hx) (toPos (oddElems (y :: rest))) (M + M)]
        · simp only [oddElems, hbeq, Bool.false_eq_true, ↓reduceIte]
          exact validList_cons.mpr ⟨hx, hMval⟩

/-- Fast decision via Lemma 6 (`some true`) and Lemma 8(a)–(c) (`some false`). -/
def lemma8Check (l : LPos) : Option Bool :=
  match oddElems l with
  | [] => some true
  | [_] => some false
  | [a, b] => if a != b then some false else none
  | [a, b, c] => if a + b == c then some false else none
  | _ => none

theorem lemma8Check_sound {l : LPos} (hl : ValidList l) {b : Bool}
    (h : lemma8Check l = some b) :
    if b then IsP (toPos l) else IsN (toPos l) := by
  obtain ⟨M, hMeq, hOval⟩ := oddElems_decomp l hl
  unfold lemma8Check at h
  cases hO : oddElems l with
  | nil =>
    rw [hO] at h hMeq
    simp only [Option.some.injEq] at h
    subst h
    simp only [↓reduceIte, toPos_nil, zero_add] at hMeq ⊢
    rw [hMeq]
    exact isP_double M
  | cons a t1 =>
    cases t1 with
    | nil =>
      rw [hO] at h hMeq hOval
      simp only [Option.some.injEq] at h
      subst h
      rcases validList_cons.mp hOval with ⟨ha, _⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hMeq, toPos_cons ha, toPos_nil, Multiset.cons_add, zero_add]
      exact lemma8_a M (pnatOf a ha)
    | cons b1 t2 =>
      cases t2 with
      | nil =>
        rw [hO] at h hMeq hOval
        rcases validList_cons.mp hOval with ⟨ha, hbval⟩
        rcases validList_cons.mp hbval with ⟨hb1, _⟩
        dsimp only at h
        split at h
        · rename_i hne
          simp only [Option.some.injEq] at h
          subst h
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hab : (pnatOf a ha) ≠ (pnatOf b1 hb1) := by
            intro heq
            have hval : a = b1 := congrArg Subtype.val heq
            simp [hval] at hne
          rw [hMeq, toPos_cons ha, toPos_cons hb1, toPos_nil,
              Multiset.cons_add, Multiset.cons_add, zero_add]
          exact lemma8_b_ne M (pnatOf a ha) (pnatOf b1 hb1) hab
        · cases h
      | cons c t3 =>
        cases t3 with
        | nil =>
          rw [hO] at h hMeq hOval
          rcases validList_cons.mp hOval with ⟨ha, hbc⟩
          rcases validList_cons.mp hbc with ⟨hb1, hcval⟩
          rcases validList_cons.mp hcval with ⟨hc, _⟩
          dsimp only at h
          split at h
          · rename_i hsum
            simp only [Option.some.injEq] at h
            subst h
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hsum' : a + b1 = c := beq_iff_eq.mp hsum
            have hpeq : (pnatOf a ha) + (pnatOf b1 hb1) = (pnatOf c hc) := Subtype.ext hsum'
            rw [hMeq, toPos_cons ha, toPos_cons hb1, toPos_cons hc, toPos_nil,
                Multiset.cons_add, Multiset.cons_add, Multiset.cons_add, zero_add, ← hpeq]
            exact lemma8_c M (pnatOf a ha) (pnatOf b1 hb1)
          · cases h
        | cons d t4 =>
          rw [hO] at h
          cases h

/-! ### Complete legal move generator on `LPos` -/

/-- All ways to extract one element `(x, rest)` from a list. -/
def splits : LPos → List (ℕ × LPos)
  | [] => []
  | x :: xs => (x, xs) :: (splits xs).map (fun p => (p.1, x :: p.2))

theorem splits_sound {l : LPos} {x : ℕ} {rest : LPos}
    (hmem : (x, rest) ∈ splits l) (hl : ValidList l) :
    ∃ hx : 0 < x, ValidList rest ∧ toPos l = (pnatOf x hx) ::ₘ toPos rest := by
  induction l generalizing x rest with
  | nil => simp [splits] at hmem
  | cons a xs ih =>
    rcases validList_cons.mp hl with ⟨ha, has⟩
    simp only [splits, List.mem_cons, List.mem_map, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨⟨y, r⟩, hmem', rfl, rfl⟩
    · exact ⟨ha, has, toPos_cons ha _⟩
    · obtain ⟨hy, hrval, hreq⟩ := ih hmem' has
      refine ⟨hy, validList_cons.mpr ⟨ha, hrval⟩, ?_⟩
      rw [toPos_cons ha, hreq, toPos_cons ha, Multiset.cons_swap]

theorem splits_complete {l : LPos} (hl : ValidList l) (a : ℕ+) (R : Pos)
    (heq : toPos l = a ::ₘ R) :
    ∃ rest, ((a : ℕ), rest) ∈ splits l ∧ ValidList rest ∧ toPos rest = R := by
  induction l generalizing R with
  | nil =>
    rw [toPos_nil] at heq
    exact False.elim (Multiset.cons_ne_zero heq.symm)
  | cons x xs ih =>
    rcases validList_cons.mp hl with ⟨hx, hxs⟩
    rw [toPos_cons hx] at heq
    by_cases hxa : (pnatOf x hx) = a
    · subst hxa
      have hR : toPos xs = R := (Multiset.cons_inj_right (pnatOf x hx)).mp heq
      exact ⟨xs, by simp [splits, pnatOf], hxs, hR⟩
    · have ha_mem : a ∈ toPos xs := by
        have h1 : a ∈ (pnatOf x hx) ::ₘ toPos xs := by rw [heq]; exact Multiset.mem_cons_self a R
        rcases Multiset.mem_cons.mp h1 with h2 | h2
        · exact False.elim (hxa h2.symm)
        · exact h2
      have hx_mem : (pnatOf x hx) ∈ R := by
        have h1 : (pnatOf x hx) ∈ a ::ₘ R := by rw [← heq]; exact Multiset.mem_cons_self _ _
        rcases Multiset.mem_cons.mp h1 with h2 | h2
        · exact False.elim (hxa h2)
        · exact h2
      let R' : Pos := R.erase (pnatOf x hx)
      have hR' : (pnatOf x hx) ::ₘ R' = R := Multiset.cons_erase hx_mem
      have hxs_eq : toPos xs = a ::ₘ R' := by
        have h1 : (pnatOf x hx) ::ₘ toPos xs = (pnatOf x hx) ::ₘ (a ::ₘ R') := by
          rw [heq, ← hR', Multiset.cons_swap]
        exact (Multiset.cons_inj_right (pnatOf x hx)).mp h1
      obtain ⟨rest, hmem, hrval, hreq⟩ := ih hxs R' hxs_eq
      refine ⟨x :: rest, ?_, validList_cons.mpr ⟨hx, hrval⟩, ?_⟩
      · simp only [splits, List.mem_cons, List.mem_map]
        exact Or.inr ⟨((a : ℕ), rest), hmem, rfl⟩
      · rw [toPos_cons hx, hreq, hR']

/-- Positive integers strictly less than `x`: `[x-1, x-2, ..., 1]`. -/
def reduceTargets : ℕ → List ℕ
  | 0 => []
  | 1 => []
  | n + 2 => (n + 1) :: reduceTargets (n + 1)

theorem mem_reduceTargets_iff {x y : ℕ} :
    y ∈ reduceTargets x ↔ 0 < y ∧ y < x := by
  induction x with
  | zero => simp [reduceTargets]
  | succ n ih =>
    cases n with
    | zero => simp [reduceTargets]; omega
    | succ m =>
      simp only [reduceTargets, List.mem_cons, ih]
      omega

/-- Remove duplicate positions from a move list. -/
def dedupMoves : List LPos → List LPos
  | [] => []
  | m :: ms => if ms.contains m then dedupMoves ms else m :: dedupMoves ms

theorem mem_dedupMoves_iff {m : LPos} {ms : List LPos} :
    m ∈ dedupMoves ms ↔ m ∈ ms := by
  induction ms with
  | nil => simp [dedupMoves]
  | cons x xs ih =>
    unfold dedupMoves
    split
    · rename_i hcont
      have hx : x ∈ xs := by simpa using hcont
      simp only [ih, List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · rintro (rfl | h); exact hx; exact h
    · simp [ih]

/-- Raw list of all legal moves (removals, reductions, merges), maintaining sortedness
when the input is sorted. -/
def movesRaw (l : LPos) : List LPos :=
  let sp := splits l
  let rems := sp.map (fun p => p.2)
  let reds := sp.flatMap (fun p => (reduceTargets p.1).map (fun y => insertSorted y p.2))
  let mrgs := sp.flatMap (fun p => (splits p.2).map (fun q => insertSorted (p.1 + q.1) q.2))
  rems ++ reds ++ mrgs

/-- Deduplicated list of all legal moves from `l`. -/
def allMoves (l : LPos) : List LPos :=
  dedupMoves (movesRaw l)

theorem allMoves_valid {l m : LPos} (hl : ValidList l) (hm : m ∈ allMoves l) :
    ValidList m := by
  rw [allMoves, mem_dedupMoves_iff] at hm
  unfold movesRaw at hm
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hm
  rcases hm with (⟨⟨x, rest⟩, hsp, rfl⟩ | ⟨⟨x, rest⟩, hsp, y, hy, rfl⟩) |
      ⟨⟨x, rest⟩, hsp, ⟨y, rest2⟩, hsp2, rfl⟩
  · obtain ⟨_, hrval, _⟩ := splits_sound hsp hl
    exact hrval
  · obtain ⟨_, hrval, _⟩ := splits_sound hsp hl
    have hypos : 0 < y := (mem_reduceTargets_iff.mp hy).1
    exact validList_insertSorted hypos hrval
  · obtain ⟨hx, hrval, _⟩ := splits_sound hsp hl
    obtain ⟨hy, hr2val, _⟩ := splits_sound hsp2 hrval
    exact validList_insertSorted (by omega) hr2val

theorem allMoves_sound {l m : LPos} (hl : ValidList l) (hm : m ∈ allMoves l) :
    Move (toPos l) (toPos m) := by
  rw [allMoves, mem_dedupMoves_iff] at hm
  unfold movesRaw at hm
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hm
  rcases hm with (⟨⟨x, rest⟩, hsp, rfl⟩ | ⟨⟨x, rest⟩, hsp, y, hy, rfl⟩) |
      ⟨⟨x, rest⟩, hsp, ⟨y, rest2⟩, hsp2, rfl⟩
  · obtain ⟨hx, _, hreq⟩ := splits_sound hsp hl
    rw [hreq]
    exact Move.remove (toPos rest) (pnatOf x hx)
  · obtain ⟨hx, hrval, hreq⟩ := splits_sound hsp hl
    obtain ⟨hypos, hylt⟩ := mem_reduceTargets_iff.mp hy
    rw [hreq, toPos_insertSorted hypos rest hrval]
    exact Move.reduce (toPos rest) (pnatOf x hx) (pnatOf y hypos) hylt
  · obtain ⟨hx, hrval, hreq⟩ := splits_sound hsp hl
    obtain ⟨hy, hr2val, hr2eq⟩ := splits_sound hsp2 hrval
    have hxypos : 0 < x + y := by omega
    rw [hreq, hr2eq, toPos_insertSorted hxypos rest2 hr2val]
    have hadd : (pnatOf (x + y) hxypos) = (pnatOf x hx) + (pnatOf y hy) := Subtype.ext rfl
    rw [hadd]
    exact Move.merge (toPos rest2) (pnatOf x hx) (pnatOf y hy)

theorem allMoves_complete {l : LPos} (hl : ValidList l) {Q : Pos} (hmove : Move (toPos l) Q) :
    ∃ m ∈ allMoves l, toPos m = Q := by
  generalize hP : toPos l = P at hmove
  cases hmove with
  | remove Q x =>
    obtain ⟨rest, hsp, _, hreq⟩ := splits_complete hl x Q hP
    refine ⟨rest, ?_, hreq⟩
    rw [allMoves, mem_dedupMoves_iff]
    unfold movesRaw
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl ⟨((x : ℕ), rest), hsp, rfl⟩)
  | reduce R x y hxy =>
    obtain ⟨rest, hsp, hrval, hreq⟩ := splits_complete hl x R hP
    refine ⟨insertSorted (y : ℕ) rest, ?_, ?_⟩
    · rw [allMoves, mem_dedupMoves_iff]
      unfold movesRaw
      simp only [List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl (Or.inr ⟨((x : ℕ), rest), hsp, (y : ℕ),
        mem_reduceTargets_iff.mpr ⟨y.pos, hxy⟩, rfl⟩)
    · rw [toPos_insertSorted y.pos rest hrval, hreq]; congr 1
  | merge R x y =>
    obtain ⟨rest, hsp, hrval, hreq⟩ := splits_complete hl x (y ::ₘ R) hP
    obtain ⟨rest2, hsp2, hr2val, hr2eq⟩ := splits_complete hrval y R hreq
    refine ⟨insertSorted ((x : ℕ) + (y : ℕ)) rest2, ?_, ?_⟩
    · rw [allMoves, mem_dedupMoves_iff]
      unfold movesRaw
      simp only [List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨((x : ℕ), rest), hsp, ((y : ℕ), rest2), hsp2, rfl⟩
    · have hpos : 0 < (x : ℕ) + (y : ℕ) := by have := x.pos; omega
      rw [toPos_insertSorted hpos rest2 hr2val, hr2eq]
      have hadd : (pnatOf ((x : ℕ) + (y : ℕ)) hpos) = x + y := Subtype.ext rfl
      rw [hadd]

theorem allMoves_potential_lt {l m : LPos} (hl : ValidList l) (hm : m ∈ allMoves l) :
    potentialList m < potentialList l := by
  have hmval := allMoves_valid hl hm
  rw [potentialList_eq_potential hmval, potentialList_eq_potential hl]
  exact potential_lt_of_move (allMoves_sound hl hm)

/-! ### Self-contained Trie memoization table -/

/-- Prefix tree mapping `LPos` keys to `Bool` (`true` = P-position, `false` = N-position). -/
inductive Trie : Type
  | node (val : Option Bool) (children : List (ℕ × Trie)) : Trie

namespace Trie

def empty : Trie := .node none []

def lookupList (a : ℕ) : List (ℕ × Trie) → Option Trie
  | [] => none
  | (k, t) :: rest => if a == k then some t else lookupList a rest

def lookup : Trie → LPos → Option Bool
  | .node val _, [] => val
  | .node _ children, a :: as =>
    match lookupList a children with
    | none => none
    | some child => lookup child as

def updateList (a : ℕ) (f : Trie → Trie) : List (ℕ × Trie) → List (ℕ × Trie)
  | [] => [(a, f empty)]
  | (k, t) :: rest =>
    if a == k then (k, f t) :: rest
    else (k, t) :: updateList a f rest

def insert : Trie → LPos → Bool → Trie
  | .node _ children, [], b => .node (some b) children
  | .node val children, a :: as, b =>
    .node val (updateList a (fun child => insert child as b) children)

theorem lookup_empty (p : LPos) : empty.lookup p = none := by
  cases p <;> rfl

theorem lookupList_updateList (a a' : ℕ) (f : Trie → Trie) (cs : List (ℕ × Trie)) :
    lookupList a' (updateList a f cs) =
      if a' == a then
        some (f ((lookupList a cs).getD empty))
      else
        lookupList a' cs := by
  induction cs with
  | nil =>
    simp only [updateList, lookupList]
    split
    · rfl
    · rfl
  | cons p rest ih =>
    rcases p with ⟨k, t⟩
    simp only [updateList]
    by_cases hak : a = k
    · subst hak
      simp only [beq_self_eq_true, ↓reduceIte, lookupList]
      by_cases ha' : a' = a
      · subst ha'; simp
      · have h1 : (a' == a) = false := beq_false_of_ne ha'
        simp [h1]
    · have h1 : (a == k) = false := beq_false_of_ne hak
      simp only [h1, Bool.false_eq_true, ↓reduceIte, lookupList]
      by_cases ha'k : a' = k
      · subst ha'k
        have h2 : (a' == a) = false := beq_false_of_ne (Ne.symm hak)
        simp [h2]
      · have h2 : (a' == k) = false := beq_false_of_ne ha'k
        simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem lookup_insert_mem (t : Trie) (k k' : LPos) (b b' : Bool)
    (h : (t.insert k b).lookup k' = some b') :
    (k' = k ∧ b' = b) ∨ t.lookup k' = some b' := by
  induction k generalizing t k' with
  | nil =>
    cases t with
    | node val children =>
      cases k' with
      | nil =>
        simp only [insert, lookup, Option.some.injEq] at h
        exact Or.inl ⟨rfl, h.symm⟩
      | cons a' as' =>
        simp only [insert, lookup] at h
        exact Or.inr h
  | cons a as ih =>
    cases t with
    | node val children =>
      cases k' with
      | nil =>
        simp only [insert, lookup] at h
        exact Or.inr h
      | cons a' as' =>
        simp only [insert, lookup, lookupList_updateList] at h
        by_cases ha : a' = a
        · subst ha
          simp only [beq_self_eq_true, ↓reduceIte] at h
          rcases ih ((lookupList a' children).getD empty) as' h with ⟨rfl, rfl⟩ | hold
          · exact Or.inl ⟨rfl, rfl⟩
          · right
            simp only [lookup]
            cases hlu : lookupList a' children with
            | none =>
              rw [hlu] at hold
              simp only [Option.getD_none, lookup_empty] at hold
              cases hold
            | some child =>
              rw [hlu] at hold
              simpa only [Option.getD_some] using hold
        · have hne : (a' == a) = false := beq_false_of_ne ha
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
          right
          simp only [lookup]
          exact h

end Trie

/-- Cache soundness invariant: every stored entry accurately classifies `toPos p`. -/
def CacheSound (t : Trie) : Prop :=
  ∀ p b, ValidList p → t.lookup p = some b →
    if b then IsP (toPos p) else IsN (toPos p)

theorem cacheSound_empty : CacheSound Trie.empty := by
  intro p b _ h
  rw [Trie.lookup_empty] at h
  cases h

theorem cacheSound_insert {t : Trie} {p : LPos} {b : Bool}
    (ht : CacheSound t) (hb : if b then IsP (toPos p) else IsN (toPos p)) :
    CacheSound (t.insert p b) := by
  intro q b' hq hlu
  rcases Trie.lookup_insert_mem t p q b b' hlu with ⟨rfl, rfl⟩ | hold
  · exact hb
  · exact ht q b' hq hold

/-! ### Fuel-indexed memoized solver and soundness proof -/

/-- Test each move in `ms` using `step`; returns `false` as soon as a move to a `P`-position
is found (meaning the current position is `N`), or `true` if every move leads to `N`. -/
def checkMoves (step : LPos → Trie → Bool × Trie) : List LPos → Trie → Bool × Trie
  | [], t => (true, t)
  | m :: ms, t =>
    let r := step m t
    if r.1 then (false, r.2)
    else checkMoves step ms r.2

theorem checkMoves_sound {step : LPos → Trie → Bool × Trie} {ms : List LPos} {t : Trie}
    (ht : CacheSound t)
    (hstep : ∀ m ∈ ms, ∀ t', CacheSound t' →
      CacheSound (step m t').2 ∧
      (if (step m t').1 then IsP (toPos m) else IsN (toPos m))) :
    CacheSound (checkMoves step ms t).2 ∧
    (if (checkMoves step ms t).1 then ∀ m ∈ ms, IsN (toPos m)
     else ∃ m ∈ ms, IsP (toPos m)) := by
  induction ms generalizing t with
  | nil =>
    refine ⟨ht, ?_⟩
    simp only [checkMoves, ↓reduceIte]
    intro m hm; cases hm
  | cons m ms ih =>
    have hm_step := hstep m (by simp) t ht
    rcases hm_step with ⟨ht', hres⟩
    unfold checkMoves
    dsimp only
    by_cases hval : (step m t).1 = true
    · rw [hval] at hres
      simp only [hval, ↓reduceIte, Bool.false_eq_true] at hres ⊢
      exact ⟨ht', ⟨m, by simp, hres⟩⟩
    · have hval' : (step m t).1 = false := Bool.eq_false_iff.mpr hval
      rw [hval'] at hres
      simp only [hval', Bool.false_eq_true, ↓reduceIte] at hres ⊢
      have hih := ih ht' (fun m' hm' => hstep m' (List.mem_cons_of_mem m hm'))
      rcases hih with ⟨ht'', hms⟩
      refine ⟨ht'', ?_⟩
      cases hcm : (checkMoves step ms (step m t).2).1 with
      | true =>
        rw [hcm] at hms
        simp only [↓reduceIte] at hms ⊢
        intro m' hm'
        rcases List.mem_cons.mp hm' with rfl | hmem
        · exact hres
        · exact hms m' hmem
      | false =>
        rw [hcm] at hms
        simp only [Bool.false_eq_true, ↓reduceIte] at hms ⊢
        rcases hms with ⟨m', hm', hP'⟩
        exact ⟨m', List.mem_cons_of_mem m hm', hP'⟩

/-- Fuel-indexed memoized decision procedure for `IsP`. -/
def solveFuel : ℕ → LPos → Trie → Bool × Trie
  | 0, _, t => (true, t)
  | fuel + 1, p, t =>
    match t.lookup p with
    | some b => (b, t)
    | none =>
      match lemma8Check p with
      | some b => (b, t)
      | none =>
        let r := checkMoves (solveFuel fuel) (allMoves p) t
        (r.1, r.2.insert p r.1)

theorem solveFuel_sound : ∀ (fuel : ℕ) (p : LPos) (t : Trie),
    ValidList p → potentialList p ≤ fuel → CacheSound t →
    CacheSound (solveFuel fuel p t).2 ∧
    (if (solveFuel fuel p t).1 then IsP (toPos p) else IsN (toPos p)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro p t hp hpot ht
    cases p with
    | nil =>
      refine ⟨ht, ?_⟩
      simp only [solveFuel, ↓reduceIte, toPos_nil]
      exact isP_double 0
    | cons x xs =>
      simp only [potentialList] at hpot
      omega
  | succ fuel ih =>
    intro p t hp hpot ht
    unfold solveFuel
    cases hlu : t.lookup p with
    | some b =>
      exact ⟨ht, ht p b hp hlu⟩
    | none =>
      cases hl8 : lemma8Check p with
      | some b =>
        exact ⟨ht, lemma8Check_sound hp hl8⟩
      | none =>
        have hstep : ∀ m ∈ allMoves p, ∀ t', CacheSound t' →
            CacheSound (solveFuel fuel m t').2 ∧
            (if (solveFuel fuel m t').1 then IsP (toPos m) else IsN (toPos m)) := by
          intro m hm t' ht'
          have hmval := allMoves_valid hp hm
          have hmlt := allMoves_potential_lt hp hm
          exact ih m t' hmval (by omega) ht'
        have hcm := checkMoves_sound ht hstep
        rcases hcm with ⟨ht', hres⟩
        dsimp only
        cases hb : (checkMoves (solveFuel fuel) (allMoves p) t).1 with
        | true =>
          rw [hb] at hres
          simp only [↓reduceIte] at hres ⊢
          have hP : IsP (toPos p) := by
            rw [isP_iff_forall_move_isN]
            intro Q hmove
            obtain ⟨m, hm, hmeq⟩ := allMoves_complete hp hmove
            rw [← hmeq]
            exact hres m hm
          exact ⟨cacheSound_insert ht' (by simpa using hP), hP⟩
        | false =>
          rw [hb] at hres
          simp only [Bool.false_eq_true, ↓reduceIte] at hres ⊢
          rcases hres with ⟨m, hm, hPm⟩
          have hN : IsN (toPos p) := ⟨toPos m, allMoves_sound hp hm, hPm⟩
          exact ⟨cacheSound_insert ht' (by simpa using hN), hN⟩

/-- Top-level executable decision procedure for `IsP`: sorts the input, then runs
`solveFuel` with exact fuel `potentialList (sortList p)`. -/
def decideP (p : LPos) : Bool :=
  let s := sortList p
  (solveFuel (potentialList s) s Trie.empty).1

/-- Soundness of `decideP` for `P`-positions. -/
theorem isP_of_decideP {p : LPos} (hp : ValidList p) (h : decideP p = true) :
    IsP (toPos p) := by
  have hsval : ValidList (sortList p) := validList_sortList hp
  have hsound := solveFuel_sound (potentialList (sortList p)) (sortList p) Trie.empty
    hsval le_rfl cacheSound_empty
  have hres := hsound.2
  unfold decideP at h
  dsimp only at h
  rw [h] at hres
  simp only [↓reduceIte] at hres
  rw [← toPos_sortList hp]
  exact hres

/-- Soundness of `decideP` for `N`-positions. -/
theorem isN_of_decideP {p : LPos} (hp : ValidList p) (h : decideP p = false) :
    IsN (toPos p) := by
  have hsval : ValidList (sortList p) := validList_sortList hp
  have hsound := solveFuel_sound (potentialList (sortList p)) (sortList p) Trie.empty
    hsval le_rfl cacheSound_empty
  have hres := hsound.2
  unfold decideP at h
  dsimp only at h
  rw [h] at hres
  simp only [Bool.false_eq_true, ↓reduceIte] at hres
  rw [← toPos_sortList hp]
  exact hres

end AmalgamationNim
