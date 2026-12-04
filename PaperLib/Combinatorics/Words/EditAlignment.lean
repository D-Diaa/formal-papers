module

public import PaperLib.Combinatorics.Words.EditDistance
public import PaperLib.Combinatorics.Words.PrefixOrder

/-!
# Two-Row Sequence Alignments and Leftmost Optimal Alignments

This module formalizes two-row sequence alignments over an arbitrary alphabet (`List.EditCol`),
together with their top and bottom projections, edit cost, operation counts, equivalence with the
Levenshtein string edit distance `List.editDist`, match/mismatch index lists, exhaustive alignment
enumeration (`List.allAlignments`), and leftmost optimal alignments
(`List.IsLeftmostOptimalAlignment`).

## Main declarations

- `List.EditCol`: inductive type of two-row alignment columns (`matchCol`, `mismatchCol`,
  `deleteCol`, `insertCol`), with `List.EditCol.topChar`, `List.EditCol.botChar`,
  `List.EditCol.cost`, Boolean classifiers, `List.EditCol.toOptionPair`,
  `List.EditCol.equivOptionPair`, and `List.EditCol.instDecidableEq`.
- `List.alignTop`, `List.alignBot`, `List.alignCost`, `List.matchCount`, `List.mismatchCount`,
  `List.deleteCount`, `List.insertCount`: alignment projections, cost, and operation counts with
  additive and length identities (`List.alignTop_length_eq`, `List.alignBot_length_eq`,
  `List.alignCost_eq`, `List.length_eq_sum_counts`, `List.length_le_alignTop_add_alignBot`).
- `List.IsAlignment`, `List.IsOptimalAlignment`, `List.editDist_le_alignCost`,
  `List.exists_alignment_cost_eq_editDist`, `List.isLeast_alignCost`: characterization of
  `List.editDist` as the minimum cost of an alignment.
- `List.matchMismatchIndicesAux`, `List.matchMismatchIndices`, `List.allAlignments`,
  `List.mem_allAlignments_iff`, `List.IsLeftmostOptimalAlignment`,
  `List.exists_isLeftmostOptimalAlignment`: match/mismatch index sequences, finite alignment
  enumeration, and existence of leftmost optimal alignments.
- `List.IsOptimalAlignment.no_adj_insert_delete`,
  `List.IsOptimalAlignment.no_adj_delete_insert`,
  `List.IsLeftmostOptimalAlignment.no_adj_insert_mismatch`,
  `List.IsLeftmostOptimalAlignment.ne_of_insert_block_match`: structural invariants of optimal and
  leftmost optimal alignments, together with positive, negative, and non-uniqueness witnesses.
-/

@[expose] public section

namespace List

section EditColumn

/-- A single column in a two-row sequence alignment over an alphabet $\alpha$: an exact match, a
mismatch of distinct symbols, a deletion from the top word, or an insertion into the bottom
word. -/
inductive EditCol (α : Type*) : Type _
  /-- Both rows carry the same symbol $a$. -/
  | matchCol (a : α) : EditCol α
  /-- Top row carries $a$ and bottom row carries $b$ with $a \ne b$. -/
  | mismatchCol (a b : α) (hne : a ≠ b) : EditCol α
  /-- Top row carries $a$ and bottom row has a gap. -/
  | deleteCol (a : α) : EditCol α
  /-- Top row has a gap and bottom row carries $b$. -/
  | insertCol (b : α) : EditCol α

namespace EditCol

variable {α : Type*}

/-- Canonical default alignment column given an inhabited alphabet. -/
instance instInhabited [Inhabited α] : Inhabited (EditCol α) := ⟨matchCol default⟩

/-- The optional symbol in the top row of an alignment column. -/
def topChar : EditCol α → Option α
  | matchCol a => some a
  | mismatchCol a _ _ => some a
  | deleteCol a => some a
  | insertCol _ => none

@[simp, grind =] lemma topChar_matchCol (a : α) : (matchCol a).topChar = some a := rfl
@[simp, grind =] lemma topChar_mismatchCol (a b : α) (hne : a ≠ b) :
    (mismatchCol a b hne).topChar = some a := rfl
@[simp, grind =] lemma topChar_deleteCol (a : α) : (deleteCol a).topChar = some a := rfl
@[simp, grind =] lemma topChar_insertCol (b : α) : (insertCol b).topChar = none := rfl

/-- The optional symbol in the bottom row of an alignment column. -/
def botChar : EditCol α → Option α
  | matchCol a => some a
  | mismatchCol _ b _ => some b
  | deleteCol _ => none
  | insertCol b => some b

@[simp, grind =] lemma botChar_matchCol (a : α) : (matchCol a).botChar = some a := rfl
@[simp, grind =] lemma botChar_mismatchCol (a b : α) (hne : a ≠ b) :
    (mismatchCol a b hne).botChar = some b := rfl
@[simp, grind =] lemma botChar_deleteCol (a : α) : (deleteCol a).botChar = none := rfl
@[simp, grind =] lemma botChar_insertCol (b : α) : (insertCol b).botChar = some b := rfl

/-- The unit edit cost of an alignment column: $0$ for a match and $1$ for a mismatch, deletion,
or insertion. -/
def cost : EditCol α → ℕ
  | matchCol _ => 0
  | mismatchCol _ _ _ => 1
  | deleteCol _ => 1
  | insertCol _ => 1

@[simp, grind =] lemma cost_matchCol (a : α) : (matchCol a).cost = 0 := rfl
@[simp, grind =] lemma cost_mismatchCol (a b : α) (hne : a ≠ b) :
    (mismatchCol a b hne).cost = 1 := rfl
@[simp, grind =] lemma cost_deleteCol (a : α) : (deleteCol a).cost = 1 := rfl
@[simp, grind =] lemma cost_insertCol (b : α) : (insertCol b).cost = 1 := rfl

/-- Boolean indicator testing whether a column is a match. -/
def isMatch : EditCol α → Bool
  | matchCol _ => true
  | _ => false

@[simp, grind =] lemma isMatch_matchCol (a : α) : (matchCol a).isMatch = true := rfl
@[simp, grind =] lemma isMatch_mismatchCol (a b : α) (hne : a ≠ b) :
    (mismatchCol a b hne).isMatch = false := rfl
@[simp, grind =] lemma isMatch_deleteCol (a : α) : (deleteCol a).isMatch = false := rfl
@[simp, grind =] lemma isMatch_insertCol (b : α) : (insertCol b).isMatch = false := rfl

/-- Boolean indicator testing whether a column is a mismatch. -/
def isMismatch : EditCol α → Bool
  | mismatchCol _ _ _ => true
  | _ => false

@[simp, grind =] lemma isMismatch_matchCol (a : α) : (matchCol a).isMismatch = false := rfl
@[simp, grind =] lemma isMismatch_mismatchCol (a b : α) (hne : a ≠ b) :
    (mismatchCol a b hne).isMismatch = true := rfl
@[simp, grind =] lemma isMismatch_deleteCol (a : α) : (deleteCol a).isMismatch = false := rfl
@[simp, grind =] lemma isMismatch_insertCol (b : α) : (insertCol b).isMismatch = false := rfl

/-- Boolean indicator testing whether a column is a deletion. -/
def isDelete : EditCol α → Bool
  | deleteCol _ => true
  | _ => false

@[simp, grind =] lemma isDelete_matchCol (a : α) : (matchCol a).isDelete = false := rfl
@[simp, grind =] lemma isDelete_mismatchCol (a b : α) (hne : a ≠ b) :
    (mismatchCol a b hne).isDelete = false := rfl
@[simp, grind =] lemma isDelete_deleteCol (a : α) : (deleteCol a).isDelete = true := rfl
@[simp, grind =] lemma isDelete_insertCol (b : α) : (insertCol b).isDelete = false := rfl

/-- Boolean indicator testing whether a column is an insertion. -/
def isInsert : EditCol α → Bool
  | insertCol _ => true
  | _ => false

@[simp, grind =] lemma isInsert_matchCol (a : α) : (matchCol a).isInsert = false := rfl
@[simp, grind =] lemma isInsert_mismatchCol (a b : α) (hne : a ≠ b) :
    (mismatchCol a b hne).isInsert = false := rfl
@[simp, grind =] lemma isInsert_deleteCol (a : α) : (deleteCol a).isInsert = false := rfl
@[simp, grind =] lemma isInsert_insertCol (b : α) : (insertCol b).isInsert = true := rfl

/-- Boolean indicator testing whether a column is either a match or a mismatch. -/
def isMatchOrMismatch : EditCol α → Bool
  | matchCol _ => true
  | mismatchCol _ _ _ => true
  | _ => false

@[simp, grind =] lemma isMatchOrMismatch_matchCol (a : α) :
    (matchCol a).isMatchOrMismatch = true := rfl
@[simp, grind =] lemma isMatchOrMismatch_mismatchCol (a b : α) (hne : a ≠ b) :
    (mismatchCol a b hne).isMatchOrMismatch = true := rfl
@[simp, grind =] lemma isMatchOrMismatch_deleteCol (a : α) :
    (deleteCol a).isMatchOrMismatch = false := rfl
@[simp, grind =] lemma isMatchOrMismatch_insertCol (b : α) :
    (insertCol b).isMatchOrMismatch = false := rfl

lemma isMatchOrMismatch_eq_or (c : EditCol α) :
    c.isMatchOrMismatch = (c.isMatch || c.isMismatch) := by
  cases c <;> rfl

/-- Forgetful pair encoding sending a column to `(c.topChar, c.botChar)`. -/
def toOptionPair (c : EditCol α) : Option α × Option α := (c.topChar, c.botChar)

lemma toOptionPair_def (c : EditCol α) : c.toOptionPair = (c.topChar, c.botChar) := rfl

@[simp, grind =] lemma toOptionPair_matchCol (a : α) :
    (matchCol a).toOptionPair = (some a, some a) := rfl
@[simp, grind =] lemma toOptionPair_mismatchCol (a b : α) (hne : a ≠ b) :
    (mismatchCol a b hne).toOptionPair = (some a, some b) := rfl
@[simp, grind =] lemma toOptionPair_deleteCol (a : α) :
    (deleteCol a).toOptionPair = (some a, none) := rfl
@[simp, grind =] lemma toOptionPair_insertCol (b : α) :
    (insertCol b).toOptionPair = (none, some b) := rfl

lemma toOptionPair_ne (c : EditCol α) : c.toOptionPair ≠ (none, none) := by
  cases c <;> simp

lemma toOptionPair_injective : Function.Injective (toOptionPair (α := α)) := by
  intro c₁ c₂ h
  cases c₁ <;> cases c₂ <;> simp only [toOptionPair_matchCol, toOptionPair_mismatchCol,
    toOptionPair_deleteCol, toOptionPair_insertCol, Prod.mk.injEq, Option.some.injEq,
    reduceCtorEq, and_false, false_and] at h
  case matchCol.matchCol => exact congrArg matchCol h.1
  case matchCol.mismatchCol hne => exact absurd (h.1.symm.trans h.2) hne
  case mismatchCol.matchCol hne _ => exact absurd (h.1.trans h.2.symm) hne
  case mismatchCol.mismatchCol => obtain ⟨rfl, rfl⟩ := h; rfl
  case deleteCol.deleteCol => exact congrArg deleteCol h.1
  case insertCol.insertCol => exact congrArg insertCol h.2

@[simp, grind =] lemma toOptionPair_inj {c₁ c₂ : EditCol α} :
    c₁.toOptionPair = c₂.toOptionPair ↔ c₁ = c₂ :=
  toOptionPair_injective.eq_iff

/-- Decidable equality on alignment columns over a decidable alphabet. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (EditCol α) :=
  fun c₁ c₂ ↦ decidable_of_iff (c₁.toOptionPair = c₂.toOptionPair) toOptionPair_inj

/-- Canonical bijection between alignment columns over $\alpha$ and non-both-gap pairs in
`Option α × Option α`. -/
def equivOptionPair [DecidableEq α] :
    EditCol α ≃ { p : Option α × Option α // p ≠ (none, none) } where
  toFun c := ⟨c.toOptionPair, c.toOptionPair_ne⟩
  invFun p :=
    match h : p.1 with
    | (some a, some b) => if hab : a = b then matchCol a else mismatchCol a b hab
    | (some a, none) => deleteCol a
    | (none, some b) => insertCol b
    | (none, none) => absurd h p.2
  left_inv c := by
    cases c with
    | matchCol a => simp [toOptionPair]
    | mismatchCol a b hne => simp [toOptionPair, hne]
    | deleteCol a => simp [toOptionPair]
    | insertCol b => simp [toOptionPair]
  right_inv p := by
    rcases p with ⟨⟨x, y⟩, hp⟩
    ext1
    cases x with
    | none => cases y with
      | none => exact absurd rfl hp
      | some b => rfl
    | some a => cases y with
      | none => rfl
      | some b =>
        dsimp only
        split_ifs with hab
        · subst hab; rfl
        · rfl

@[simp, grind =] lemma coe_equivOptionPair [DecidableEq α] (c : EditCol α) :
    (equivOptionPair c).1 = c.toOptionPair := rfl

lemma equivOptionPair_symm_some_some [DecidableEq α] (a b : α)
    (h : (some a, some b) ≠ (none, none)) :
    equivOptionPair.symm ⟨(some a, some b), h⟩ =
      if hab : a = b then matchCol a else mismatchCol a b hab := rfl

@[simp, grind =] lemma equivOptionPair_symm_some_none [DecidableEq α] (a : α)
    (h : (some a, (none : Option α)) ≠ (none, none)) :
    equivOptionPair.symm ⟨(some a, none), h⟩ = deleteCol a := rfl

@[simp, grind =] lemma equivOptionPair_symm_none_some [DecidableEq α] (b : α)
    (h : ((none : Option α), some b) ≠ (none, none)) :
    equivOptionPair.symm ⟨(none, some b), h⟩ = insertCol b := rfl

end EditCol

end EditColumn

section AlignmentProjections

variable {α : Type*}

/-- The top word projected from a sequence of alignment columns by keeping all non-gap top
symbols. -/
def alignTop (A : List (EditCol α)) : List α := A.filterMap EditCol.topChar
/-- The bottom word projected from a sequence of alignment columns by keeping all non-gap bottom
symbols. -/
def alignBot (A : List (EditCol α)) : List α := A.filterMap EditCol.botChar
/-- The total edit cost of an alignment, equal to the sum of its column costs. -/
def alignCost (A : List (EditCol α)) : ℕ := (A.map EditCol.cost).sum
/-- Number of match columns in an alignment. -/
def matchCount (A : List (EditCol α)) : ℕ := A.countP EditCol.isMatch
/-- Number of mismatch columns in an alignment. -/
def mismatchCount (A : List (EditCol α)) : ℕ := A.countP EditCol.isMismatch
/-- Number of deletion columns in an alignment. -/
def deleteCount (A : List (EditCol α)) : ℕ := A.countP EditCol.isDelete
/-- Number of insertion columns in an alignment. -/
def insertCount (A : List (EditCol α)) : ℕ := A.countP EditCol.isInsert

lemma alignTop_def (A : List (EditCol α)) : alignTop A = A.filterMap EditCol.topChar := rfl
lemma alignBot_def (A : List (EditCol α)) : alignBot A = A.filterMap EditCol.botChar := rfl
lemma alignCost_def (A : List (EditCol α)) : alignCost A = (A.map EditCol.cost).sum := rfl
lemma matchCount_def (A : List (EditCol α)) : matchCount A = A.countP EditCol.isMatch := rfl
lemma mismatchCount_def (A : List (EditCol α)) :
    mismatchCount A = A.countP EditCol.isMismatch := rfl
lemma deleteCount_def (A : List (EditCol α)) : deleteCount A = A.countP EditCol.isDelete := rfl
lemma insertCount_def (A : List (EditCol α)) : insertCount A = A.countP EditCol.isInsert := rfl

@[simp, grind =] lemma alignTop_nil : alignTop ([] : List (EditCol α)) = [] := rfl
@[simp, grind =] lemma alignTop_append (A B : List (EditCol α)) :
    alignTop (A ++ B) = alignTop A ++ alignTop B := List.filterMap_append
lemma alignTop_cons (c : EditCol α) (A : List (EditCol α)) :
    alignTop (c :: A) = c.topChar.toList ++ alignTop A := by cases c <;> rfl
@[simp, grind =] lemma alignTop_cons_matchCol (a : α) (A : List (EditCol α)) :
    alignTop (EditCol.matchCol a :: A) = a :: alignTop A := rfl
@[simp, grind =] lemma alignTop_cons_mismatchCol (a b : α) (hne : a ≠ b) (A : List (EditCol α)) :
    alignTop (EditCol.mismatchCol a b hne :: A) = a :: alignTop A := rfl
@[simp, grind =] lemma alignTop_cons_deleteCol (a : α) (A : List (EditCol α)) :
    alignTop (EditCol.deleteCol a :: A) = a :: alignTop A := rfl
@[simp, grind =] lemma alignTop_cons_insertCol (b : α) (A : List (EditCol α)) :
    alignTop (EditCol.insertCol b :: A) = alignTop A := rfl
@[simp, grind =] lemma alignBot_nil : alignBot ([] : List (EditCol α)) = [] := rfl
@[simp, grind =] lemma alignBot_append (A B : List (EditCol α)) :
    alignBot (A ++ B) = alignBot A ++ alignBot B := List.filterMap_append
lemma alignBot_cons (c : EditCol α) (A : List (EditCol α)) :
    alignBot (c :: A) = c.botChar.toList ++ alignBot A := by cases c <;> rfl
@[simp, grind =] lemma alignBot_cons_matchCol (a : α) (A : List (EditCol α)) :
    alignBot (EditCol.matchCol a :: A) = a :: alignBot A := rfl
@[simp, grind =] lemma alignBot_cons_mismatchCol (a b : α) (hne : a ≠ b) (A : List (EditCol α)) :
    alignBot (EditCol.mismatchCol a b hne :: A) = b :: alignBot A := rfl
@[simp, grind =] lemma alignBot_cons_deleteCol (a : α) (A : List (EditCol α)) :
    alignBot (EditCol.deleteCol a :: A) = alignBot A := rfl
@[simp, grind =] lemma alignBot_cons_insertCol (b : α) (A : List (EditCol α)) :
    alignBot (EditCol.insertCol b :: A) = b :: alignBot A := rfl
@[simp, grind =] lemma alignCost_nil : alignCost ([] : List (EditCol α)) = 0 := rfl
@[simp, grind =] lemma alignCost_cons (c : EditCol α) (A : List (EditCol α)) :
    alignCost (c :: A) = c.cost + alignCost A := rfl
@[simp, grind =] lemma alignCost_append (A B : List (EditCol α)) :
    alignCost (A ++ B) = alignCost A + alignCost B := by simp [alignCost, List.sum_append]
@[simp, grind =] lemma matchCount_nil : matchCount ([] : List (EditCol α)) = 0 := rfl
@[simp, grind =] lemma matchCount_cons (c : EditCol α) (A : List (EditCol α)) :
    matchCount (c :: A) = (if c.isMatch then 1 else 0) + matchCount A := by
  unfold matchCount; rw [List.countP_cons]; split_ifs <;> simp_all [Nat.add_comm]
@[simp, grind =] lemma matchCount_append (A B : List (EditCol α)) :
    matchCount (A ++ B) = matchCount A + matchCount B := List.countP_append
@[simp, grind =] lemma mismatchCount_nil : mismatchCount ([] : List (EditCol α)) = 0 := rfl
@[simp, grind =] lemma mismatchCount_cons (c : EditCol α) (A : List (EditCol α)) :
    mismatchCount (c :: A) = (if c.isMismatch then 1 else 0) + mismatchCount A := by
  unfold mismatchCount; rw [List.countP_cons]; split_ifs <;> simp_all [Nat.add_comm]
@[simp, grind =] lemma mismatchCount_append (A B : List (EditCol α)) :
    mismatchCount (A ++ B) = mismatchCount A + mismatchCount B := List.countP_append
@[simp, grind =] lemma deleteCount_nil : deleteCount ([] : List (EditCol α)) = 0 := rfl
@[simp, grind =] lemma deleteCount_cons (c : EditCol α) (A : List (EditCol α)) :
    deleteCount (c :: A) = (if c.isDelete then 1 else 0) + deleteCount A := by
  unfold deleteCount; rw [List.countP_cons]; split_ifs <;> simp_all [Nat.add_comm]
@[simp, grind =] lemma deleteCount_append (A B : List (EditCol α)) :
    deleteCount (A ++ B) = deleteCount A + deleteCount B := List.countP_append
@[simp, grind =] lemma insertCount_nil : insertCount ([] : List (EditCol α)) = 0 := rfl
@[simp, grind =] lemma insertCount_cons (c : EditCol α) (A : List (EditCol α)) :
    insertCount (c :: A) = (if c.isInsert then 1 else 0) + insertCount A := by
  unfold insertCount; rw [List.countP_cons]; split_ifs <;> simp_all [Nat.add_comm]
@[simp, grind =] lemma insertCount_append (A B : List (EditCol α)) :
    insertCount (A ++ B) = insertCount A + insertCount B := List.countP_append

/-- The length of the top word projected from $A$ equals the number of match, mismatch, and
deletion columns in $A$. -/
@[simp, grind =] lemma alignTop_length_eq (A : List (EditCol α)) :
    (alignTop A).length = matchCount A + mismatchCount A + deleteCount A := by
  induction A with
  | nil => simp
  | cons c A ih => cases c <;> simp [ih] <;> omega

/-- The length of the bottom word projected from $A$ equals the number of match, mismatch, and
insertion columns in $A$. -/
@[simp, grind =] lemma alignBot_length_eq (A : List (EditCol α)) :
    (alignBot A).length = matchCount A + mismatchCount A + insertCount A := by
  induction A with
  | nil => simp
  | cons c A ih => cases c <;> simp [ih] <;> omega

/-- The total cost of an alignment $A$ equals the sum of its mismatch, deletion, and insertion
counts. -/
@[grind =] lemma alignCost_eq (A : List (EditCol α)) :
    alignCost A = mismatchCount A + deleteCount A + insertCount A := by
  induction A with
  | nil => simp
  | cons c A ih => cases c <;> simp [ih] <;> omega

/-- The number of columns in an alignment $A$ partitions into the four operation counts. -/
@[grind =] lemma length_eq_sum_counts (A : List (EditCol α)) :
    A.length = matchCount A + mismatchCount A + deleteCount A + insertCount A := by
  induction A with
  | nil => simp
  | cons c A ih => cases c <;> simp [ih] <;> omega

/-- Every alignment $A$ has at most $|\pi_{\mathrm{top}}(A)| + |\pi_{\mathrm{bot}}(A)|$
columns. -/
lemma length_le_alignTop_add_alignBot (A : List (EditCol α)) :
    A.length ≤ (alignTop A).length + (alignBot A).length := by
  rw [length_eq_sum_counts, alignTop_length_eq, alignBot_length_eq]
  omega

/-- An alignment $A$ aligns $(u, v)$ when its top projection is $u$ and its bottom projection is
$v$. -/
def IsAlignment (A : List (EditCol α)) (u v : List α) : Prop :=
  alignTop A = u ∧ alignBot A = v

lemma isAlignment_def (A : List (EditCol α)) (u v : List α) :
    IsAlignment A u v = (alignTop A = u ∧ alignBot A = v) := rfl

@[simp, grind =] lemma isAlignment_iff {A : List (EditCol α)} {u v : List α} :
    IsAlignment A u v ↔ alignTop A = u ∧ alignBot A = v := Iff.rfl

@[grind =] lemma isAlignment_nil_left_iff {u v : List α} :
    IsAlignment ([] : List (EditCol α)) u v ↔ u = [] ∧ v = [] := by
  rw [IsAlignment, alignTop_nil, alignBot_nil]
  exact and_congr eq_comm eq_comm

/-- Concatenation of alignments of $(u_1, v_1)$ and $(u_2, v_2)$ aligns $(u_1 u_2, v_1 v_2)$. -/
lemma IsAlignment.append {A₁ A₂ : List (EditCol α)} {u₁ u₂ v₁ v₂ : List α}
    (h₁ : IsAlignment A₁ u₁ v₁) (h₂ : IsAlignment A₂ u₂ v₂) :
    IsAlignment (A₁ ++ A₂) (u₁ ++ u₂) (v₁ ++ v₂) :=
  ⟨by simp [h₁.1, h₂.1], by simp [h₁.2, h₂.2]⟩

lemma isAlignment_append_self_iff {A₁ A₂ : List (EditCol α)} {u₂ v₂ : List α} :
    IsAlignment (A₁ ++ A₂) (alignTop A₁ ++ u₂) (alignBot A₁ ++ v₂) ↔ IsAlignment A₂ u₂ v₂ := by
  simp [IsAlignment]

lemma IsAlignment.length_le {A : List (EditCol α)} {u v : List α} (h : IsAlignment A u v) :
    A.length ≤ u.length + v.length := by
  simpa [h.1, h.2] using length_le_alignTop_add_alignBot A

lemma IsAlignment.cons_matchCol {A : List (EditCol α)} {u v : List α} (a : α)
    (h : IsAlignment A u v) :
    IsAlignment (EditCol.matchCol a :: A) (a :: u) (a :: v) :=
  ⟨by simp [h.1], by simp [h.2]⟩

lemma IsAlignment.cons_mismatchCol {A : List (EditCol α)} {u v : List α} (a b : α) (hne : a ≠ b)
    (h : IsAlignment A u v) :
    IsAlignment (EditCol.mismatchCol a b hne :: A) (a :: u) (b :: v) :=
  ⟨by simp [h.1], by simp [h.2]⟩

lemma IsAlignment.cons_deleteCol {A : List (EditCol α)} {u v : List α} (a : α)
    (h : IsAlignment A u v) :
    IsAlignment (EditCol.deleteCol a :: A) (a :: u) v :=
  ⟨by simp [h.1], by simp [h.2]⟩

lemma IsAlignment.cons_insertCol {A : List (EditCol α)} {u v : List α} (b : α)
    (h : IsAlignment A u v) :
    IsAlignment (EditCol.insertCol b :: A) u (b :: v) :=
  ⟨by simp [h.1], by simp [h.2]⟩

@[simp] lemma alignTop_map_deleteCol (u : List α) : alignTop (u.map EditCol.deleteCol) = u := by
  induction u <;> simp [*]

@[simp] lemma alignBot_map_deleteCol (u : List α) : alignBot (u.map EditCol.deleteCol) = [] := by
  induction u <;> simp [*]

@[simp] lemma alignCost_map_deleteCol (u : List α) :
    alignCost (u.map EditCol.deleteCol) = u.length := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih, Nat.add_comm]

@[simp] lemma alignTop_map_insertCol (v : List α) : alignTop (v.map EditCol.insertCol) = [] := by
  induction v <;> simp [*]

@[simp] lemma alignBot_map_insertCol (v : List α) : alignBot (v.map EditCol.insertCol) = v := by
  induction v <;> simp [*]

@[simp] lemma alignCost_map_insertCol (v : List α) :
    alignCost (v.map EditCol.insertCol) = v.length := by
  induction v with
  | nil => simp
  | cons b v ih => simp [ih, Nat.add_comm]

private lemma alignTop_eq_nil_of_all_isInsert {ins : List (EditCol α)}
    (hins : ∀ c ∈ ins, c.isInsert = true) : alignTop ins = [] := by
  induction ins with
  | nil => rfl
  | cons c ins ih =>
    have hc : c.isInsert = true := hins c mem_cons_self
    cases c <;> simp at hc
    simpa using ih fun x hx ↦ hins x (mem_cons_of_mem _ hx)

private lemma alignCost_of_all_isInsert {ins : List (EditCol α)}
    (hins : ∀ c ∈ ins, c.isInsert = true) : alignCost ins = ins.length := by
  induction ins with
  | nil => rfl
  | cons c ins ih =>
    have hc : c.isInsert = true := hins c mem_cons_self
    cases c <;> simp at hc
    simp [ih fun x hx ↦ hins x (mem_cons_of_mem _ hx), Nat.add_comm]

private lemma alignTop_eq_alignBot_of_alignCost_eq_zero {B : List (EditCol α)}
    (hcost : alignCost B = 0) : alignTop B = alignBot B := by
  induction B with
  | nil => rfl
  | cons c B ih =>
    cases c with
    | matchCol a =>
      simp only [alignCost_cons, EditCol.cost_matchCol, zero_add] at hcost
      simp [ih hcost]
    | mismatchCol _ _ _ => simp [alignCost_cons] at hcost
    | deleteCol _ => simp [alignCost_cons] at hcost
    | insertCol _ => simp [alignCost_cons] at hcost

end AlignmentProjections

section EditDistanceEquivalence

variable {α : Type*} [DecidableEq α]

/-- Every alignment $A$ of $(u, v)$ has cost at least $\mathrm{ED}(u, v)$. -/
theorem editDist_le_alignCost {A : List (EditCol α)} {u v : List α} (h : IsAlignment A u v) :
    editDist u v ≤ alignCost A := by
  induction A generalizing u v with
  | nil =>
    obtain ⟨rfl, rfl⟩ := isAlignment_nil_left_iff.mp h
    simp
  | cons c A ih =>
    have ihA := ih (u := alignTop A) (v := alignBot A) ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := h
    cases c with
    | matchCol a =>
      simpa using (editDist_cons_same_le a (alignTop A) (alignBot A)).trans ihA
    | mismatchCol a b hne =>
      have hle := editDist_cons_cons_le a b (alignTop A) (alignBot A)
      simp only [hne, ↓reduceIte] at hle
      simpa [Nat.add_comm] using hle.trans (Nat.add_le_add_right ihA 1)
    | deleteCol a =>
      simpa [Nat.add_comm] using
        (editDist_cons_left_le a (alignTop A) (alignBot A)).trans (Nat.add_le_add_right ihA 1)
    | insertCol b =>
      simpa [Nat.add_comm] using
        (editDist_cons_right_le (alignTop A) b (alignBot A)).trans (Nat.add_le_add_right ihA 1)

private lemma editDist_cons_cons_cases' (a b : α) (u v : List α) :
    editDist (a :: u) (b :: v) = editDist u (b :: v) + 1 ∨
      editDist (a :: u) (b :: v) = editDist (a :: u) v + 1 ∨
      editDist (a :: u) (b :: v) = editDist u v + if a = b then 0 else 1 := by
  rw [editDist_cons_cons]; omega

/-- For any two words $u$ and $v$, there exists an alignment achieving the exact cost
$\mathrm{ED}(u, v)$. -/
theorem exists_alignment_cost_eq_editDist (u v : List α) :
    ∃ A : List (EditCol α), IsAlignment A u v ∧ alignCost A = editDist u v := by
  induction u generalizing v with
  | nil =>
    refine ⟨v.map EditCol.insertCol, ⟨alignTop_map_insertCol v, alignBot_map_insertCol v⟩, ?_⟩
    simp
  | cons a u ih_u =>
    induction v with
    | nil =>
      refine ⟨(a :: u).map EditCol.deleteCol,
        ⟨alignTop_map_deleteCol (a :: u), alignBot_map_deleteCol (a :: u)⟩, ?_⟩
      simp [Nat.add_comm]
    | cons b v ih_v =>
      rcases editDist_cons_cons_cases' a b u v with h | h | h
      · obtain ⟨A, hA, hcost⟩ := ih_u (b :: v)
        refine ⟨EditCol.deleteCol a :: A, hA.cons_deleteCol a, ?_⟩
        rw [h, alignCost_cons, EditCol.cost_deleteCol, hcost, Nat.add_comm]
      · obtain ⟨A, hA, hcost⟩ := ih_v
        refine ⟨EditCol.insertCol b :: A, hA.cons_insertCol b, ?_⟩
        rw [h, alignCost_cons, EditCol.cost_insertCol, hcost, Nat.add_comm]
      · obtain ⟨A, hA, hcost⟩ := ih_u v
        by_cases hab : a = b
        · subst hab
          refine ⟨EditCol.matchCol a :: A, hA.cons_matchCol a, ?_⟩
          simp [h, hcost]
        · refine ⟨EditCol.mismatchCol a b hab :: A, hA.cons_mismatchCol a b hab, ?_⟩
          simp only [hab, ↓reduceIte] at h
          rw [h, alignCost_cons, EditCol.cost_mismatchCol, hcost, Nat.add_comm]

/-- Levenshtein edit distance `List.editDist u v` is the minimum cost of an alignment of
$(u, v)$. -/
theorem isLeast_alignCost (u v : List α) :
    IsLeast {k : ℕ | ∃ A : List (EditCol α), IsAlignment A u v ∧ alignCost A = k} (editDist u v) :=
  ⟨let ⟨A, hA, hcost⟩ := exists_alignment_cost_eq_editDist u v; ⟨A, hA, hcost⟩,
    fun _ ⟨_, hA, hk⟩ ↦ hk ▸ editDist_le_alignCost hA⟩

/-- Predicate asserting that $A$ aligns $(u, v)$ with minimum possible cost $\mathrm{ED}(u, v)$. -/
def IsOptimalAlignment (A : List (EditCol α)) (u v : List α) : Prop :=
  IsAlignment A u v ∧ alignCost A = editDist u v

lemma isOptimalAlignment_def (A : List (EditCol α)) (u v : List α) :
    IsOptimalAlignment A u v = (IsAlignment A u v ∧ alignCost A = editDist u v) := rfl

@[simp, grind =] lemma isOptimalAlignment_iff {A : List (EditCol α)} {u v : List α} :
    IsOptimalAlignment A u v ↔ IsAlignment A u v ∧ alignCost A = editDist u v := Iff.rfl

lemma IsOptimalAlignment.isAlignment {A : List (EditCol α)} {u v : List α}
    (h : IsOptimalAlignment A u v) : IsAlignment A u v := h.1

lemma IsOptimalAlignment.alignCost_eq {A : List (EditCol α)} {u v : List α}
    (h : IsOptimalAlignment A u v) : alignCost A = editDist u v := h.2

lemma IsOptimalAlignment.alignCost_le {A B : List (EditCol α)} {u v : List α}
    (hA : IsOptimalAlignment A u v) (hB : IsAlignment B u v) : alignCost A ≤ alignCost B :=
  hA.2 ▸ editDist_le_alignCost hB

lemma isOptimalAlignment_iff_isAlignment_and_le {A : List (EditCol α)} {u v : List α} :
    IsOptimalAlignment A u v ↔
      IsAlignment A u v ∧ ∀ B, IsAlignment B u v → alignCost A ≤ alignCost B :=
  ⟨fun h ↦ ⟨h.1, fun _ hB ↦ h.alignCost_le hB⟩, fun ⟨hA, hmin⟩ ↦ by
    obtain ⟨B, hB, hcost⟩ := exists_alignment_cost_eq_editDist u v
    exact ⟨hA, le_antisymm (hcost ▸ hmin B hB) (editDist_le_alignCost hA)⟩⟩

end EditDistanceEquivalence

section MatchMismatchIndices

variable {α : Type*}

/-- Auxiliary shifted list of column indices in $A$ that are either matches or mismatches,
starting at offset $k$. -/
def matchMismatchIndicesAux (k : ℕ) : List (EditCol α) → List ℕ
  | [] => []
  | c :: A =>
    if c.isMatchOrMismatch then k :: matchMismatchIndicesAux (k + 1) A
    else matchMismatchIndicesAux (k + 1) A

/-- List of $0$-based column positions at which $A$ has a match or mismatch column. -/
def matchMismatchIndices (A : List (EditCol α)) : List ℕ := matchMismatchIndicesAux 0 A

lemma matchMismatchIndices_def (A : List (EditCol α)) :
    matchMismatchIndices A = matchMismatchIndicesAux 0 A := rfl

@[simp, grind =] lemma matchMismatchIndicesAux_nil (k : ℕ) :
    matchMismatchIndicesAux k ([] : List (EditCol α)) = [] := rfl

@[simp, grind =] lemma matchMismatchIndicesAux_cons (k : ℕ) (c : EditCol α) (A : List (EditCol α)) :
    matchMismatchIndicesAux k (c :: A) =
      if c.isMatchOrMismatch then k :: matchMismatchIndicesAux (k + 1) A
      else matchMismatchIndicesAux (k + 1) A := rfl

@[simp, grind =] lemma matchMismatchIndices_nil :
    matchMismatchIndices ([] : List (EditCol α)) = [] := rfl

/-- Shifting the starting offset adds the shift to every recorded index. -/
lemma matchMismatchIndicesAux_add (k n : ℕ) (A : List (EditCol α)) :
    matchMismatchIndicesAux (k + n) A = (matchMismatchIndicesAux k A).map (· + n) := by
  induction A generalizing k with
  | nil => simp
  | cons c A ih =>
    rw [matchMismatchIndicesAux_cons, matchMismatchIndicesAux_cons]
    have hih := ih (k + 1)
    rw [Nat.add_right_comm k 1 n] at hih
    split_ifs <;> simp [hih]

lemma matchMismatchIndicesAux_eq_map_add (k : ℕ) (A : List (EditCol α)) :
    matchMismatchIndicesAux k A = (matchMismatchIndices A).map (· + k) := by
  rw [matchMismatchIndices_def, ← matchMismatchIndicesAux_add, Nat.zero_add]

lemma matchMismatchIndicesAux_append (k : ℕ) (A B : List (EditCol α)) :
    matchMismatchIndicesAux k (A ++ B) =
      matchMismatchIndicesAux k A ++ matchMismatchIndicesAux (k + A.length) B := by
  induction A generalizing k with
  | nil => simp
  | cons c A ih =>
    rw [cons_append, matchMismatchIndicesAux_cons, matchMismatchIndicesAux_cons]
    have hih := ih (k + 1)
    have hlen : k + 1 + A.length = k + (c :: A).length := by simp; omega
    rw [hlen] at hih
    split_ifs <;> simp [hih]

/-- Concatenation formula for `List.matchMismatchIndices`. -/
@[simp, grind =] lemma matchMismatchIndices_append (A B : List (EditCol α)) :
    matchMismatchIndices (A ++ B) =
      matchMismatchIndices A ++ (matchMismatchIndices B).map (· + A.length) := by
  rw [matchMismatchIndices_def, matchMismatchIndicesAux_append, Nat.zero_add,
    matchMismatchIndicesAux_eq_map_add A.length B]
  rfl

lemma length_matchMismatchIndicesAux (k : ℕ) (A : List (EditCol α)) :
    (matchMismatchIndicesAux k A).length = matchCount A + mismatchCount A := by
  induction A generalizing k with
  | nil => simp
  | cons c A ih => cases c <;> simp [ih] <;> omega

/-- The length of `List.matchMismatchIndices A` equals `matchCount A + mismatchCount A`. -/
@[simp, grind =] lemma length_matchMismatchIndices (A : List (EditCol α)) :
    (matchMismatchIndices A).length = matchCount A + mismatchCount A :=
  length_matchMismatchIndicesAux 0 A

lemma mem_matchMismatchIndicesAux_iff {k i : ℕ} {A : List (EditCol α)} :
    i ∈ matchMismatchIndicesAux k A ↔
      ∃ (j : ℕ) (hj : j < A.length), i = k + j ∧ A[j].isMatchOrMismatch = true := by
  induction A generalizing k with
  | nil => simp
  | cons c A ih =>
    rw [matchMismatchIndicesAux_cons]
    split_ifs with hc
    · rw [mem_cons, ih]
      constructor
      · rintro (rfl | ⟨j, hj, rfl, hmem⟩)
        · exact ⟨0, Nat.zero_lt_succ _, rfl, hc⟩
        · exact ⟨j + 1, Nat.succ_lt_succ hj, by omega, hmem⟩
      · rintro ⟨j, hj, rfl, hmem⟩
        cases j with
        | zero => exact Or.inl rfl
        | succ j => exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, by omega, hmem⟩
    · rw [ih]
      constructor
      · rintro ⟨j, hj, rfl, hmem⟩
        exact ⟨j + 1, Nat.succ_lt_succ hj, by omega, hmem⟩
      · rintro ⟨j, hj, rfl, hmem⟩
        cases j with
        | zero => simp [hc] at hmem
        | succ j => exact ⟨j, Nat.lt_of_succ_lt_succ hj, by omega, hmem⟩

lemma le_of_mem_matchMismatchIndicesAux {k i : ℕ} {A : List (EditCol α)}
    (hi : i ∈ matchMismatchIndicesAux k A) : k ≤ i := by
  obtain ⟨j, _, rfl, _⟩ := mem_matchMismatchIndicesAux_iff.mp hi
  omega

/-- Membership characterization for `List.matchMismatchIndices`: `i ∈ matchMismatchIndices A`
iff $i < |A|$ and $A[i]$ is a match or mismatch column. -/
lemma mem_matchMismatchIndices_iff {i : ℕ} {A : List (EditCol α)} :
    i ∈ matchMismatchIndices A ↔ ∃ (hi : i < A.length), A[i].isMatchOrMismatch = true := by
  rw [matchMismatchIndices_def, mem_matchMismatchIndicesAux_iff]
  exact ⟨fun ⟨j, hj, hij, h⟩ ↦ ⟨by simpa [hij] using hj, by simpa [hij] using h⟩,
    fun ⟨hi, h⟩ ↦ ⟨i, hi, (Nat.zero_add i).symm, h⟩⟩

lemma pairwise_lt_matchMismatchIndicesAux (k : ℕ) (A : List (EditCol α)) :
    (matchMismatchIndicesAux k A).Pairwise (· < ·) := by
  induction A generalizing k with
  | nil => simp
  | cons c A ih =>
    rw [matchMismatchIndicesAux_cons]
    split_ifs with hc
    · refine List.pairwise_cons.mpr ⟨fun j hj ↦ ?_, ih (k + 1)⟩
      exact Nat.lt_of_succ_le (le_of_mem_matchMismatchIndicesAux hj)
    · exact ih (k + 1)

/-- The recorded match/mismatch indices in `List.matchMismatchIndices A` are strictly
increasing. -/
lemma pairwise_lt_matchMismatchIndices (A : List (EditCol α)) :
    (matchMismatchIndices A).Pairwise (· < ·) :=
  pairwise_lt_matchMismatchIndicesAux 0 A

private lemma matchMismatchIndicesAux_append_of_all_isInsert (k : ℕ)
    {ins T : List (EditCol α)} (hins : ∀ c ∈ ins, c.isInsert = true) :
    matchMismatchIndicesAux k (ins ++ T) = matchMismatchIndicesAux (k + ins.length) T := by
  induction ins generalizing k with
  | nil => simp
  | cons c ins ih =>
    have hc : c.isInsert = true := hins c mem_cons_self
    cases c <;> simp at hc
    rw [cons_append, matchMismatchIndicesAux_cons]
    simp only [EditCol.isMatchOrMismatch_insertCol, Bool.false_eq_true, ↓reduceIte,
      ih (k + 1) fun x hx ↦ hins x (mem_cons_of_mem _ hx), length_cons]
    congr 1; omega

private lemma matchMismatchIndicesAux_eq_range'_of_alignCost_eq_zero (k : ℕ) {B : List (EditCol α)}
    (hcost : alignCost B = 0) :
    matchMismatchIndicesAux k B = List.range' k B.length := by
  induction B generalizing k with
  | nil => simp
  | cons c B ih =>
    cases c with
    | matchCol a =>
      simp only [alignCost_cons, EditCol.cost_matchCol, zero_add] at hcost
      simp [matchMismatchIndicesAux_cons, ih (k + 1) hcost, List.range'_succ]
    | mismatchCol _ _ _ => simp [alignCost_cons] at hcost
    | deleteCol _ => simp [alignCost_cons] at hcost
    | insertCol _ => simp [alignCost_cons] at hcost

private lemma exists_wordLexLe_min (L : List (List (EditCol α))) (hL : L ≠ []) :
    ∃ A ∈ L, ∀ B ∈ L, WordLexLe (matchMismatchIndices A) (matchMismatchIndices B) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons A L ih =>
    cases L with
    | nil =>
      refine ⟨A, mem_singleton_self A, fun B hB ↦ ?_⟩
      simp only [mem_singleton] at hB
      subst hB
      exact wordLexLe_refl _
    | cons B₀ L' =>
      obtain ⟨M, hM, hmin⟩ := ih (cons_ne_nil B₀ L')
      rcases wordLexLe_total (matchMismatchIndices A) (matchMismatchIndices M) with hAM | hMA
      · refine ⟨A, mem_cons_self, fun B hB ↦ ?_⟩
        rcases mem_cons.mp hB with rfl | hBL
        · exact wordLexLe_refl _
        · exact wordLexLe_trans hAM (hmin B hBL)
      · refine ⟨M, mem_cons_of_mem A hM, fun B hB ↦ ?_⟩
        rcases mem_cons.mp hB with rfl | hBL
        · exact hMA
        · exact hmin B hBL

end MatchMismatchIndices

section LeftmostOptimalAndEnumeration

variable {α : Type*} [DecidableEq α]

/-- An alignment $A$ of $(u, v)$ is *leftmost optimal* if it is optimal and its match/mismatch
index list `List.matchMismatchIndices A` is lexicographically minimal (`List.WordLexLe`) among
all optimal alignments of $(u, v)$. -/
def IsLeftmostOptimalAlignment (A : List (EditCol α)) (u v : List α) : Prop :=
  IsOptimalAlignment A u v ∧
    ∀ B, IsOptimalAlignment B u v → WordLexLe (matchMismatchIndices A) (matchMismatchIndices B)

lemma isLeftmostOptimalAlignment_def (A : List (EditCol α)) (u v : List α) :
    IsLeftmostOptimalAlignment A u v =
      (IsOptimalAlignment A u v ∧
        ∀ B, IsOptimalAlignment B u v →
          WordLexLe (matchMismatchIndices A) (matchMismatchIndices B)) := rfl

lemma isLeftmostOptimalAlignment_iff {A : List (EditCol α)} {u v : List α} :
    IsLeftmostOptimalAlignment A u v ↔
      IsOptimalAlignment A u v ∧
        ∀ B, IsOptimalAlignment B u v →
          WordLexLe (matchMismatchIndices A) (matchMismatchIndices B) := Iff.rfl

lemma IsLeftmostOptimalAlignment.isOptimalAlignment {A : List (EditCol α)} {u v : List α}
    (h : IsLeftmostOptimalAlignment A u v) : IsOptimalAlignment A u v := h.1

lemma IsLeftmostOptimalAlignment.isAlignment {A : List (EditCol α)} {u v : List α}
    (h : IsLeftmostOptimalAlignment A u v) : IsAlignment A u v := h.1.1

lemma IsLeftmostOptimalAlignment.wordLexLe {A B : List (EditCol α)} {u v : List α}
    (hA : IsLeftmostOptimalAlignment A u v) (hB : IsOptimalAlignment B u v) :
    WordLexLe (matchMismatchIndices A) (matchMismatchIndices B) :=
  hA.2 B hB

/-- Exhaustive finite list of all alignments of $(u, v)$, constructed by structural recursion on
$u$ and $v$. -/
def allAlignments : List α → List α → List (List (EditCol α))
  | [], [] => [[]]
  | a :: u, [] => (allAlignments u []).map (EditCol.deleteCol a :: ·)
  | [], b :: v => (allAlignments [] v).map (EditCol.insertCol b :: ·)
  | a :: u, b :: v =>
    let diagCol : EditCol α :=
      if h : a = b then EditCol.matchCol a else EditCol.mismatchCol a b h
    (allAlignments u (b :: v)).map (EditCol.deleteCol a :: ·) ++
      (allAlignments (a :: u) v).map (EditCol.insertCol b :: ·) ++
      (allAlignments u v).map (diagCol :: ·)

@[simp, grind =] lemma allAlignments_nil_nil :
    allAlignments ([] : List α) ([] : List α) = [[]] := by
  conv_lhs => unfold allAlignments

@[simp, grind =] lemma allAlignments_cons_nil (a : α) (u : List α) :
    allAlignments (a :: u) [] = (allAlignments u []).map (EditCol.deleteCol a :: ·) := by
  conv_lhs => unfold allAlignments

@[simp, grind =] lemma allAlignments_nil_cons (b : α) (v : List α) :
    allAlignments [] (b :: v) = (allAlignments [] v).map (EditCol.insertCol b :: ·) := by
  conv_lhs => unfold allAlignments

@[simp, grind =] lemma allAlignments_cons_cons (a b : α) (u v : List α) :
    allAlignments (a :: u) (b :: v) =
      (allAlignments u (b :: v)).map (EditCol.deleteCol a :: ·) ++
        (allAlignments (a :: u) v).map (EditCol.insertCol b :: ·) ++
        (allAlignments u v).map
          ((if h : a = b then EditCol.matchCol a else EditCol.mismatchCol a b h) :: ·) := by
  conv_lhs => unfold allAlignments

/-- Completeness and soundness of `List.allAlignments`: $A$ appears in `allAlignments u v` if
and only if $A$ aligns $(u, v)$. -/
theorem mem_allAlignments_iff {A : List (EditCol α)} {u v : List α} :
    A ∈ allAlignments u v ↔ IsAlignment A u v := by
  induction A generalizing u v with
  | nil =>
    rcases u with _ | ⟨a, u⟩ <;> rcases v with _ | ⟨b, v⟩ <;> simp [IsAlignment]
  | cons c A ih =>
    cases u with
    | nil =>
      cases v with
      | nil =>
        simp only [allAlignments_nil_nil, mem_singleton, cons_ne_nil, IsAlignment, false_iff,
          not_and]
        cases c <;> simp
      | cons b v =>
        simp only [allAlignments_nil_cons, mem_map, cons.injEq, IsAlignment]
        constructor
        · rintro ⟨B, hB, ⟨rfl, rfl⟩⟩
          obtain ⟨ht, hb⟩ := (ih (u := []) (v := v)).mp hB
          simp [ht, hb]
        · rintro ⟨ht, hb⟩
          cases c with
          | matchCol _ | mismatchCol _ _ _ | deleteCol _ => simp at ht
          | insertCol y =>
            simp only [alignTop_cons_insertCol, alignBot_cons_insertCol, cons.injEq] at ht hb
            exact ⟨A, (ih (u := []) (v := v)).mpr ⟨ht, hb.2⟩, hb.1 ▸ rfl, rfl⟩
    | cons a u =>
      cases v with
      | nil =>
        simp only [allAlignments_cons_nil, mem_map, cons.injEq, IsAlignment]
        constructor
        · rintro ⟨B, hB, ⟨rfl, rfl⟩⟩
          obtain ⟨ht, hb⟩ := (ih (u := u) (v := [])).mp hB
          simp [ht, hb]
        · rintro ⟨ht, hb⟩
          cases c with
          | matchCol _ | mismatchCol _ _ _ | insertCol _ => simp at hb
          | deleteCol x =>
            simp only [alignTop_cons_deleteCol, alignBot_cons_deleteCol, cons.injEq] at ht hb
            exact ⟨A, (ih (u := u) (v := [])).mpr ⟨ht.2, hb⟩, ht.1 ▸ rfl, rfl⟩
      | cons b v =>
        simp only [allAlignments_cons_cons, mem_append, mem_map, cons.injEq, IsAlignment]
        constructor
        · rintro ((⟨B, hB, rfl, rfl⟩ | ⟨B, hB, rfl, rfl⟩) | ⟨B, hB, rfl, rfl⟩)
          · obtain ⟨ht, hb⟩ := (ih (u := u) (v := b :: v)).mp hB; simp [ht, hb]
          · obtain ⟨ht, hb⟩ := (ih (u := a :: u) (v := v)).mp hB; simp [ht, hb]
          · obtain ⟨ht, hb⟩ := (ih (u := u) (v := v)).mp hB
            split_ifs with hab
            · subst hab; simp [ht, hb]
            · simp [ht, hb]
        · rintro ⟨ht, hb⟩
          cases c with
          | matchCol x =>
            simp only [alignTop_cons_matchCol, alignBot_cons_matchCol, cons.injEq] at ht hb
            rcases ht with ⟨rfl, htu⟩
            rcases hb with ⟨rfl, hbv⟩
            exact Or.inr ⟨A, (ih (u := u) (v := v)).mpr ⟨htu, hbv⟩, by simp, rfl⟩
          | mismatchCol x y hxy =>
            simp only [alignTop_cons_mismatchCol, alignBot_cons_mismatchCol, cons.injEq] at ht hb
            rcases ht with ⟨rfl, htu⟩
            rcases hb with ⟨rfl, hbv⟩
            exact Or.inr ⟨A, (ih (u := u) (v := v)).mpr ⟨htu, hbv⟩, by simp [hxy], rfl⟩
          | deleteCol x =>
            simp only [alignTop_cons_deleteCol, alignBot_cons_deleteCol, cons.injEq] at ht hb
            exact Or.inl (Or.inl ⟨A, (ih (u := u) (v := b :: v)).mpr ⟨ht.2, hb⟩,
              ht.1 ▸ rfl, rfl⟩)
          | insertCol y =>
            simp only [alignTop_cons_insertCol, alignBot_cons_insertCol, cons.injEq] at ht hb
            exact Or.inl (Or.inr ⟨A, (ih (u := a :: u) (v := v)).mpr ⟨ht, hb.2⟩,
              hb.1 ▸ rfl, rfl⟩)

/-- Every pair of words $(u, v)$ admits a leftmost optimal alignment. -/
theorem exists_isLeftmostOptimalAlignment (u v : List α) :
    ∃ A : List (EditCol α), IsLeftmostOptimalAlignment A u v := by
  let opt : List (List (EditCol α)) :=
    (allAlignments u v).filter (fun A ↦ decide (alignCost A = editDist u v))
  have hmem_opt : ∀ {A}, A ∈ opt ↔ IsOptimalAlignment A u v := by
    intro A; simp [opt, mem_filter, mem_allAlignments_iff, IsOptimalAlignment]
  have hne : opt ≠ [] := by
    obtain ⟨A₀, hA₀, hcost⟩ := exists_alignment_cost_eq_editDist u v
    exact ne_nil_of_mem (hmem_opt.mpr ⟨hA₀, hcost⟩)
  obtain ⟨A, hA, hmin⟩ := exists_wordLexLe_min opt hne
  exact ⟨A, hmem_opt.mp hA, fun B hB ↦ hmin B (hmem_opt.mpr hB)⟩

end LeftmostOptimalAndEnumeration

section StructuralInvariants

variable {α : Type*} [DecidableEq α]

private lemma not_wordLexLe_cons_of_lt {m₁ m₂ : ℕ} {t₁ t₂ : List ℕ} (h : m₂ < m₁) :
    ¬ WordLexLe (m₁ :: t₁) (m₂ :: t₂) := by
  rintro (heq | hlex)
  · exact h.ne' (cons.inj heq).1
  · cases hlex with
    | rel hlt => omega
    | cons => omega

private lemma IsOptimalAlignment.no_factor_of_pair {A : List (EditCol α)} {u v : List α}
    (hA : IsOptimalAlignment A u v) {P S p : List (EditCol α)} {a b : α}
    (hp_top : alignTop p = [a]) (hp_bot : alignBot p = [b]) (hp_cost : 2 ≤ alignCost p) :
    A ≠ P ++ p ++ S := by
  rintro rfl
  let d : EditCol α := if h : a = b then EditCol.matchCol a else EditCol.mismatchCol a b h
  let B : List (EditCol α) := P ++ [d] ++ S
  have hB_align : IsAlignment B u v := by
    have hd_top : d.topChar = some a := by dsimp [d]; split_ifs <;> rfl
    have hd_bot : d.botChar = some b := by dsimp [d]; split_ifs with h <;> simp [h]
    obtain ⟨hu, hv⟩ := hA.1
    refine ⟨?_, ?_⟩
    · simp only [B, alignTop_append, alignTop_cons, Option.toList, hd_top, alignTop_nil]
      simpa [alignTop_append, hp_top] using hu
    · simp only [B, alignBot_append, alignBot_cons, Option.toList, hd_bot, alignBot_nil]
      simpa [alignBot_append, hp_bot] using hv
  have hcost_le := hA.alignCost_le hB_align
  have hd_cost : d.cost ≤ 1 := by dsimp [d]; split_ifs <;> simp
  simp only [B, alignCost_append, alignCost_cons, alignCost_nil] at hcost_le
  omega

/-- No optimal alignment contains an adjacent insertion immediately followed by a deletion. -/
theorem IsOptimalAlignment.no_adj_insert_delete {A : List (EditCol α)} {u v : List α}
    (hA : IsOptimalAlignment A u v) (P : List (EditCol α)) (b a : α) (S : List (EditCol α)) :
    A ≠ P ++ [EditCol.insertCol b, EditCol.deleteCol a] ++ S :=
  hA.no_factor_of_pair (p := [EditCol.insertCol b, EditCol.deleteCol a]) rfl rfl (by simp)

/-- No optimal alignment contains an adjacent deletion immediately followed by an insertion. -/
theorem IsOptimalAlignment.no_adj_delete_insert {A : List (EditCol α)} {u v : List α}
    (hA : IsOptimalAlignment A u v) (P : List (EditCol α)) (a b : α) (S : List (EditCol α)) :
    A ≠ P ++ [EditCol.deleteCol a, EditCol.insertCol b] ++ S :=
  hA.no_factor_of_pair (p := [EditCol.deleteCol a, EditCol.insertCol b]) rfl rfl (by simp)

/-- No leftmost optimal alignment contains an adjacent insertion immediately followed by a
mismatch. -/
theorem IsLeftmostOptimalAlignment.no_adj_insert_mismatch {A : List (EditCol α)} {u v : List α}
    (hA : IsLeftmostOptimalAlignment A u v) (P : List (EditCol α)) (y a b : α) (hne : a ≠ b)
    (S : List (EditCol α)) :
    A ≠ P ++ [EditCol.insertCol y, EditCol.mismatchCol a b hne] ++ S := by
  rintro rfl
  by_cases hya : a = y
  · let B : List (EditCol α) := P ++ [EditCol.matchCol a, EditCol.insertCol b] ++ S
    have hB_align : IsAlignment B u v := by
      obtain ⟨hu, hv⟩ := hA.isAlignment
      exact ⟨by simpa [B, alignTop_append] using hu, by simpa [B, hya, alignBot_append] using hv⟩
    have hle := hA.isOptimalAlignment.alignCost_le hB_align
    simp only [B, alignCost_append, alignCost_cons, alignCost_nil, EditCol.cost_insertCol,
      EditCol.cost_mismatchCol, EditCol.cost_matchCol] at hle
    omega
  · let B : List (EditCol α) := P ++ [EditCol.mismatchCol a y hya, EditCol.insertCol b] ++ S
    have hB_align : IsAlignment B u v := by
      obtain ⟨hu, hv⟩ := hA.isAlignment
      exact ⟨by simpa [B, alignTop_append] using hu, by simpa [B, alignBot_append] using hv⟩
    have hB_opt : IsOptimalAlignment B u v := by
      refine ⟨hB_align, le_antisymm ?_ (editDist_le_alignCost hB_align)⟩
      rw [← hA.isOptimalAlignment.2]; simp [B]
    have hlex := hA.wordLexLe hB_opt
    have hA_suf :
        (matchMismatchIndices ([EditCol.insertCol y, EditCol.mismatchCol a b hne] ++ S)).map
          (· + P.length) =
          (1 + P.length) :: (matchMismatchIndices S).map (· + (P.length + 2)) := by
      rw [matchMismatchIndices_def, cons_append, matchMismatchIndicesAux_cons]
      simp only [EditCol.isMatchOrMismatch_insertCol, Bool.false_eq_true, ↓reduceIte,
        cons_append, matchMismatchIndicesAux_cons, EditCol.isMatchOrMismatch_mismatchCol,
        nil_append, map_cons, Nat.zero_add]
      rw [matchMismatchIndicesAux_eq_map_add, map_map]
      congr 1; refine List.map_congr_left fun x _ ↦ ?_; dsimp; omega
    have hB_suf :
        (matchMismatchIndices ([EditCol.mismatchCol a y hya, EditCol.insertCol b] ++ S)).map
          (· + P.length) =
          (0 + P.length) :: (matchMismatchIndices S).map (· + (P.length + 2)) := by
      rw [matchMismatchIndices_def, cons_append, matchMismatchIndicesAux_cons]
      simp only [EditCol.isMatchOrMismatch_mismatchCol, ↓reduceIte, cons_append,
        matchMismatchIndicesAux_cons, EditCol.isMatchOrMismatch_insertCol, Bool.false_eq_true,
        nil_append, map_cons]
      rw [matchMismatchIndicesAux_eq_map_add, map_map]
      congr 1; refine List.map_congr_left fun x _ ↦ ?_; dsimp; omega
    have hA_idx :
        matchMismatchIndices (P ++ [EditCol.insertCol y, EditCol.mismatchCol a b hne] ++ S) =
          matchMismatchIndices P ++
            (1 + P.length) :: (matchMismatchIndices S).map (· + (P.length + 2)) := by
      rw [append_assoc, matchMismatchIndices_append, hA_suf]
    have hB_idx : matchMismatchIndices B =
        matchMismatchIndices P ++
          (0 + P.length) :: (matchMismatchIndices S).map (· + (P.length + 2)) := by
      rw [show B = P ++ ([EditCol.mismatchCol a y hya, EditCol.insertCol b] ++ S) by simp [B],
        matchMismatchIndices_append, hB_suf]
    rw [hA_idx, hB_idx, wordLexLe_append_left_iff] at hlex
    exact not_wordLexLe_cons_of_lt (by omega) hlex

/-- If a leftmost optimal alignment contains an insertion block `EditCol.insertCol y :: ins`
immediately followed by `EditCol.matchCol a`, then the leading inserted character `y` must be
distinct from `a`; otherwise sliding `matchCol a` to the left of the insertion block preserves
both the alignment projections and total cost while strictly decreasing `matchMismatchIndices`
lexicographically. -/
theorem IsLeftmostOptimalAlignment.ne_of_insert_block_match
    {A : List (EditCol α)} {u v : List α} (hA : IsLeftmostOptimalAlignment A u v)
    {P ins S : List (EditCol α)} {y a : α}
    (hins : ∀ c ∈ ins, c.isInsert = true)
    (heq : A = P ++ EditCol.insertCol y :: ins ++ [EditCol.matchCol a] ++ S) :
    y ≠ a := by
  intro rfl
  let B : List (EditCol α) := P ++ EditCol.matchCol y :: ins ++ [EditCol.insertCol y] ++ S
  have hins_top : alignTop ins = [] := alignTop_eq_nil_of_all_isInsert hins
  have hins_cost : alignCost ins = ins.length := alignCost_of_all_isInsert hins
  have hB_align : IsAlignment B u v := by
    obtain ⟨hu, hv⟩ := hA.isAlignment
    rw [heq] at hu hv
    refine ⟨?_, ?_⟩
    · simp only [B, alignTop_append, alignTop_cons_matchCol, hins_top, alignTop_cons_insertCol,
        alignTop_nil] at hu ⊢
      simpa [alignTop_append, hins_top] using hu
    · simp only [B, alignBot_append, alignBot_cons_matchCol, alignBot_cons_insertCol,
        append_assoc, cons_append, nil_append] at hv ⊢
      simpa [alignBot_append, append_assoc] using hv
  have hB_opt : IsOptimalAlignment B u v := by
    refine ⟨hB_align, le_antisymm ?_ (editDist_le_alignCost hB_align)⟩
    rw [← hA.isOptimalAlignment.2, heq]
    simp only [B, alignCost_append, alignCost_cons, EditCol.cost_matchCol, EditCol.cost_insertCol,
      alignCost_nil, hins_cost]
    omega
  have hlex := hA.wordLexLe hB_opt
  have hA_suf :
      (matchMismatchIndices (EditCol.insertCol y :: (ins ++ EditCol.matchCol y :: S))).map
        (· + P.length) =
        (1 + ins.length + P.length) ::
          (matchMismatchIndices S).map (· + (P.length + ins.length + 2)) := by
    rw [matchMismatchIndices_def, matchMismatchIndicesAux_cons]
    simp only [EditCol.isMatchOrMismatch_insertCol, Bool.false_eq_true, ↓reduceIte]
    rw [matchMismatchIndicesAux_append_of_all_isInsert 1 hins, matchMismatchIndicesAux_cons]
    simp only [EditCol.isMatchOrMismatch_matchCol, ↓reduceIte, map_cons]
    rw [matchMismatchIndicesAux_eq_map_add, map_map]
    congr 1; refine List.map_congr_left fun x _ ↦ ?_; dsimp; omega
  have hB_suf :
      (matchMismatchIndices (EditCol.matchCol y :: (ins ++ EditCol.insertCol y :: S))).map
        (· + P.length) =
        (0 + P.length) :: (matchMismatchIndices S).map (· + (P.length + ins.length + 2)) := by
    rw [matchMismatchIndices_def, matchMismatchIndicesAux_cons]
    simp only [EditCol.isMatchOrMismatch_matchCol, ↓reduceIte]
    rw [matchMismatchIndicesAux_append_of_all_isInsert 1 hins, matchMismatchIndicesAux_cons]
    simp only [EditCol.isMatchOrMismatch_insertCol, Bool.false_eq_true, ↓reduceIte, map_cons]
    rw [matchMismatchIndicesAux_eq_map_add, map_map]
    congr 1; refine List.map_congr_left fun x _ ↦ ?_; dsimp; omega
  have hA_idx : matchMismatchIndices A =
      matchMismatchIndices P ++
        (1 + ins.length + P.length) ::
          (matchMismatchIndices S).map (· + (P.length + ins.length + 2)) := by
    rw [heq, show P ++ EditCol.insertCol y :: ins ++ [EditCol.matchCol y] ++ S =
      P ++ (EditCol.insertCol y :: (ins ++ EditCol.matchCol y :: S)) by simp [append_assoc],
      matchMismatchIndices_append, hA_suf]
  have hB_idx : matchMismatchIndices B =
      matchMismatchIndices P ++
        (0 + P.length) :: (matchMismatchIndices S).map (· + (P.length + ins.length + 2)) := by
    rw [show B = P ++ (EditCol.matchCol y :: (ins ++ EditCol.insertCol y :: S)) by
      simp [B, append_assoc], matchMismatchIndices_append, hB_suf]
  rw [hA_idx, hB_idx, wordLexLe_append_left_iff] at hlex
  exact not_wordLexLe_cons_of_lt (by omega) hlex

end StructuralInvariants

section Witnesses

private lemma length_eq_alignTop_length_of_alignCost_eq_zero {α : Type*} {B : List (EditCol α)}
    (hcost : alignCost B = 0) : B.length = (alignTop B).length := by
  induction B with
  | nil => rfl
  | cons c B ih =>
    cases c with
    | matchCol _ =>
      simp only [alignCost_cons, EditCol.cost_matchCol, zero_add] at hcost
      simp [ih hcost]
    | mismatchCol _ _ _ => simp [alignCost_cons] at hcost
    | deleteCol _ => simp [alignCost_cons] at hcost
    | insertCol _ => simp [alignCost_cons] at hcost

private lemma editDist_align_assign :
    editDist ['a', 'l', 'i', 'g', 'n'] ['a', 's', 's', 'i', 'g', 'n'] = 2 := by simp
private lemma editDist_lign_assign :
    editDist ['l', 'i', 'g', 'n'] ['a', 's', 's', 'i', 'g', 'n'] = 3 := by simp
private lemma editDist_align_ssign :
    editDist ['a', 'l', 'i', 'g', 'n'] ['s', 's', 'i', 'g', 'n'] = 2 := by simp
private lemma editDist_ign_ssign :
    editDist ['i', 'g', 'n'] ['s', 's', 'i', 'g', 'n'] = 2 := by simp
private lemma align_toList_eq : "align".toList = ['a', 'l', 'i', 'g', 'n'] := by decide
private lemma assign_toList_eq : "assign".toList = ['a', 's', 's', 'i', 'g', 'n'] := by decide

/-- Positive witness over `List Char`: aligning `"align"` and `"assign"` with one mismatch and one
insertion achieves the optimal edit cost $2 = \mathrm{ED}(\mathrm{align}, \mathrm{assign})$. -/
theorem align_assign_optimal_witness :
    IsOptimalAlignment
      [.matchCol 'a', .mismatchCol 'l' 's' (by decide), .insertCol 's',
        .matchCol 'i', .matchCol 'g', .matchCol 'n']
      "align".toList "assign".toList := by
  rw [align_toList_eq, assign_toList_eq, isOptimalAlignment_iff, editDist_align_assign]
  exact ⟨⟨rfl, rfl⟩, by simp [alignCost]⟩

/-- Positive witness over `List Char`: placing the mismatch before the insertion yields a leftmost
optimal alignment of `"align"` and `"assign"`. -/
theorem align_assign_leftmost_witness :
    IsLeftmostOptimalAlignment
      [.matchCol 'a', .mismatchCol 'l' 's' (by decide), .insertCol 's',
        .matchCol 'i', .matchCol 'g', .matchCol 'n']
      "align".toList "assign".toList := by
  refine ⟨align_assign_optimal_witness, fun B hB ↦ ?_⟩
  obtain ⟨⟨ht, hb⟩, hcost⟩ := hB
  rw [align_toList_eq] at ht hcost
  rw [assign_toList_eq] at hb hcost
  rw [editDist_align_assign] at hcost
  have hidx_target :
      matchMismatchIndices
          [.matchCol 'a', .mismatchCol 'l' 's' (by decide), .insertCol 's',
            .matchCol 'i', .matchCol 'g', .matchCol 'n'] =
        [0, 1, 3, 4, 5] := by decide
  rw [hidx_target]
  rcases B with _ | ⟨c₀, B₁⟩; · simp at ht
  cases c₀ with
  | deleteCol _ =>
    simp only [alignTop_cons_deleteCol, alignBot_cons_deleteCol, cons.injEq] at ht hb
    simp only [alignCost_cons, EditCol.cost_deleteCol] at hcost
    have hle := editDist_le_alignCost (A := B₁) ⟨ht.2, hb⟩
    have : editDist ['l', 'i', 'g', 'n'] ['a', 's', 's', 'i', 'g', 'n'] ≤ 1 := hle.trans (by omega)
    rw [editDist_lign_assign] at this; omega
  | insertCol _ =>
    simp only [alignTop_cons_insertCol, alignBot_cons_insertCol, cons.injEq] at ht hb
    simp only [alignCost_cons, EditCol.cost_insertCol] at hcost
    have hle := editDist_le_alignCost (A := B₁) ⟨ht, hb.2⟩
    have : editDist ['a', 'l', 'i', 'g', 'n'] ['s', 's', 'i', 'g', 'n'] ≤ 1 := hle.trans (by omega)
    rw [editDist_align_ssign] at this; omega
  | mismatchCol x₀ y₀ hxy =>
    simp only [alignTop_cons_mismatchCol, alignBot_cons_mismatchCol, cons.injEq] at ht hb
    exact absurd (ht.1.trans hb.1.symm) hxy
  | matchCol a₀ =>
    simp only [alignTop_cons_matchCol, alignBot_cons_matchCol, cons.injEq] at ht hb
    simp only [alignCost_cons, EditCol.cost_matchCol, zero_add] at hcost
    rcases B₁ with _ | ⟨c₁, B₂⟩; · simp at ht
    cases c₁ with
    | deleteCol _ =>
      simp only [alignTop_cons_deleteCol, alignBot_cons_deleteCol, cons.injEq] at ht hb
      simp only [alignCost_cons, EditCol.cost_deleteCol] at hcost
      have hle := editDist_le_alignCost (A := B₂) ⟨ht.2.2, hb.2⟩
      have : editDist ['i', 'g', 'n'] ['s', 's', 'i', 'g', 'n'] ≤ 1 := hle.trans (by omega)
      rw [editDist_ign_ssign] at this; omega
    | matchCol _ =>
      simp only [alignTop_cons_matchCol, alignBot_cons_matchCol, cons.injEq] at ht hb
      exact absurd (ht.2.1.symm.trans hb.2.1) (by decide)
    | insertCol y₁ =>
      have hlen_gt : 0 < matchCount B₂ + mismatchCount B₂ := by
        have htop_len := congrArg List.length ht.2
        have hbot_len := congrArg List.length hb.2
        simp only [alignTop_cons_insertCol, alignTop_length_eq, alignBot_cons_insertCol,
          alignBot_length_eq, length_cons, length_nil] at htop_len hbot_len
        have hcost_eq : alignCost B₂ = 1 := by
          simpa [alignCost_cons, EditCol.cost_insertCol, Nat.add_comm] using hcost
        rw [alignCost_eq] at hcost_eq
        omega
      have ht_eq :
          matchMismatchIndices (EditCol.matchCol a₀ :: EditCol.insertCol y₁ :: B₂) =
            0 :: matchMismatchIndicesAux 2 B₂ := by simp [matchMismatchIndices]
      rw [ht_eq]
      rcases htail : matchMismatchIndicesAux 2 B₂ with _ | ⟨i₁, r⟩
      · have hlen := length_matchMismatchIndicesAux 2 B₂
        rw [htail, length_nil] at hlen; omega
      · have hi₁ : 2 ≤ i₁ := le_of_mem_matchMismatchIndicesAux (htail ▸ mem_cons_self)
        exact Or.inr (List.Lex.cons (List.Lex.rel (by omega)))
    | mismatchCol _ _ _ =>
      simp only [alignTop_cons_mismatchCol, alignBot_cons_mismatchCol, cons.injEq] at ht hb
      simp only [alignCost_cons, EditCol.cost_mismatchCol] at hcost
      rcases B₂ with _ | ⟨c₂, B₃⟩; · simp at ht
      cases c₂ with
      | deleteCol _ =>
        simp only [alignTop_cons_deleteCol, alignBot_cons_deleteCol, cons.injEq] at ht hb
        simp only [alignCost_cons, EditCol.cost_deleteCol] at hcost
        have heq := alignTop_eq_alignBot_of_alignCost_eq_zero (B := B₃) (by omega)
        rw [ht.2.2.2, hb.2.2] at heq; simp at heq
      | mismatchCol _ _ _ =>
        simp only [alignTop_cons_mismatchCol, alignBot_cons_mismatchCol, cons.injEq] at ht hb
        simp only [alignCost_cons, EditCol.cost_mismatchCol] at hcost
        have heq := alignTop_eq_alignBot_of_alignCost_eq_zero (B := B₃) (by omega)
        rw [ht.2.2.2, hb.2.2.2] at heq; simp at heq
      | matchCol _ =>
        simp only [alignTop_cons_matchCol, alignBot_cons_matchCol, cons.injEq] at ht hb
        exact absurd (ht.2.2.1.symm.trans hb.2.2.1) (by decide)
      | insertCol _ =>
        simp only [alignTop_cons_insertCol, alignBot_cons_insertCol, cons.injEq] at ht hb
        simp only [alignCost_cons, EditCol.cost_insertCol] at hcost
        have hcost0 : alignCost B₃ = 0 := by omega
        have hlen3 : B₃.length = 3 := by
          rw [length_eq_alignTop_length_of_alignCost_eq_zero hcost0, ht.2.2]; rfl
        have hB₃ : matchMismatchIndicesAux 3 B₃ = [3, 4, 5] := by
          rw [matchMismatchIndicesAux_eq_range'_of_alignCost_eq_zero 3 hcost0, hlen3]; rfl
        change WordLexLe [0, 1, 3, 4, 5] (0 :: 1 :: matchMismatchIndicesAux 3 B₃)
        rw [hB₃]; exact wordLexLe_refl _

/-- Negative witness over `List Char`: an optimal alignment of `"align"` and `"assign"` placing an
insertion immediately before a mismatch is not leftmost optimal. -/
theorem align_assign_optimal_not_leftmost_witness :
    IsOptimalAlignment
        [.matchCol 'a', .insertCol 's', .mismatchCol 'l' 's' (by decide),
          .matchCol 'i', .matchCol 'g', .matchCol 'n']
        "align".toList "assign".toList ∧
      ¬ IsLeftmostOptimalAlignment
          [.matchCol 'a', .insertCol 's', .mismatchCol 'l' 's' (by decide),
            .matchCol 'i', .matchCol 'g', .matchCol 'n']
          "align".toList "assign".toList := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [align_toList_eq, assign_toList_eq, isOptimalAlignment_iff, editDist_align_assign]
    exact ⟨⟨rfl, rfl⟩, by simp [alignCost]⟩
  · exact h.no_adj_insert_mismatch [.matchCol 'a'] 's' 'l' 's' (by decide)
      [.matchCol 'i', .matchCol 'g', .matchCol 'n'] rfl

/-- Negative witness over `List ℕ`: `[insertCol 0, deleteCol 1]` aligns `[1]` and `[0]` without
being optimal. -/
theorem insert_delete_not_optimal_witness :
    IsAlignment [EditCol.insertCol (0 : ℕ), EditCol.deleteCol 1] [1] [0] ∧
      ¬ IsOptimalAlignment [EditCol.insertCol (0 : ℕ), EditCol.deleteCol 1] [1] [0] :=
  ⟨⟨rfl, rfl⟩, fun h ↦ h.no_adj_insert_delete [] 0 1 [] rfl⟩

private lemma editDist_nonunique_witness_eq :
    editDist ([0, 1, 0, 9, 8] : List ℕ) [1, 0, 1, 9, 8] = 2 := by simp

private lemma editDist_1098_0198 :
    editDist ([1, 0, 9, 8] : List ℕ) [0, 1, 9, 8] = 2 := by simp

private lemma isLeftmostOptimalAlignment_nonunique_helper {A : List (EditCol ℕ)}
    (hopt : IsOptimalAlignment A [0, 1, 0, 9, 8] [1, 0, 1, 9, 8]) :
    matchMismatchIndices A = [1, 2, 4, 5] := by
  obtain ⟨⟨ht, hb⟩, hcost⟩ := hopt
  rw [editDist_nonunique_witness_eq] at hcost
  rcases A with _ | ⟨c₀, A₁⟩; · simp at ht
  cases c₀ with
  | matchCol _ =>
    simp only [alignTop_cons_matchCol, alignBot_cons_matchCol, cons.injEq] at ht hb; omega
  | mismatchCol _ _ _ =>
    simp only [alignTop_cons_mismatchCol, alignBot_cons_mismatchCol, cons.injEq] at ht hb
    simp only [alignCost_cons, EditCol.cost_mismatchCol] at hcost
    have hle := editDist_le_alignCost (A := A₁) ⟨ht.2, hb.2⟩
    have : editDist ([1, 0, 9, 8] : List ℕ) [0, 1, 9, 8] ≤ 1 := hle.trans (by omega)
    rw [editDist_1098_0198] at this; omega
  | deleteCol _ =>
    simp only [alignTop_cons_deleteCol, alignBot_cons_deleteCol, cons.injEq] at ht hb
    simp only [alignCost_cons, EditCol.cost_deleteCol] at hcost
    rcases A₁ with _ | ⟨c₁, A₂⟩; · simp at ht
    cases c₁ with
    | deleteCol _ =>
      simp only [alignTop_cons_deleteCol, alignBot_cons_deleteCol, cons.injEq] at ht hb
      simp only [alignCost_cons, EditCol.cost_deleteCol] at hcost
      have heq := alignTop_eq_alignBot_of_alignCost_eq_zero (B := A₂) (by omega)
      rw [ht.2.2, hb] at heq; simp at heq
    | insertCol _ =>
      simp only [alignTop_cons_insertCol, alignBot_cons_insertCol, cons.injEq] at ht hb
      simp only [alignCost_cons, EditCol.cost_insertCol] at hcost
      have heq := alignTop_eq_alignBot_of_alignCost_eq_zero (B := A₂) (by omega)
      rw [ht.2, hb.2] at heq; simp at heq
    | mismatchCol _ _ hne =>
      simp only [alignTop_cons_mismatchCol, alignBot_cons_mismatchCol, cons.injEq] at ht hb
      exact absurd (ht.2.1.trans hb.1.symm) hne
    | matchCol _ =>
      simp only [alignTop_cons_matchCol, alignBot_cons_matchCol, cons.injEq] at ht hb
      simp only [alignCost_cons, EditCol.cost_matchCol, zero_add] at hcost
      rcases A₂ with _ | ⟨c₂, A₃⟩; · simp at ht
      cases c₂ with
      | deleteCol _ =>
        simp only [alignTop_cons_deleteCol, alignBot_cons_deleteCol, cons.injEq] at ht hb
        simp only [alignCost_cons, EditCol.cost_deleteCol] at hcost
        have heq := alignTop_eq_alignBot_of_alignCost_eq_zero (B := A₃) (by omega)
        rw [ht.2.2.2, hb.2] at heq; simp at heq
      | insertCol _ =>
        simp only [alignTop_cons_insertCol, alignBot_cons_insertCol, cons.injEq] at ht hb
        simp only [alignCost_cons, EditCol.cost_insertCol] at hcost
        have heq := alignTop_eq_alignBot_of_alignCost_eq_zero (B := A₃) (by omega)
        rw [ht.2.2, hb.2.2] at heq; simp at heq
      | mismatchCol _ _ hne =>
        simp only [alignTop_cons_mismatchCol, alignBot_cons_mismatchCol, cons.injEq] at ht hb
        exact absurd (ht.2.2.1.trans hb.2.1.symm) hne
      | matchCol _ =>
        simp only [alignTop_cons_matchCol, alignBot_cons_matchCol, cons.injEq] at ht hb
        simp only [alignCost_cons, EditCol.cost_matchCol, zero_add] at hcost
        rcases A₃ with _ | ⟨c₃, A₄⟩; · simp at ht
        cases c₃ with
        | deleteCol _ =>
          simp only [alignTop_cons_deleteCol, alignBot_cons_deleteCol, cons.injEq] at ht hb
          simp only [alignCost_cons, EditCol.cost_deleteCol] at hcost
          have heq := alignTop_eq_alignBot_of_alignCost_eq_zero (B := A₄) (by omega)
          rw [ht.2.2.2.2, hb.2.2] at heq; simp at heq
        | mismatchCol _ _ _ =>
          simp only [alignTop_cons_mismatchCol, alignBot_cons_mismatchCol, cons.injEq] at ht hb
          simp only [alignCost_cons, EditCol.cost_mismatchCol] at hcost
          have heq := alignTop_eq_alignBot_of_alignCost_eq_zero (B := A₄) (by omega)
          rw [ht.2.2.2.2, hb.2.2.2] at heq; simp at heq
        | matchCol _ =>
          simp only [alignTop_cons_matchCol, alignBot_cons_matchCol, cons.injEq] at ht hb; omega
        | insertCol _ =>
          simp only [alignTop_cons_insertCol, alignBot_cons_insertCol, cons.injEq] at ht hb
          simp only [alignCost_cons, EditCol.cost_insertCol] at hcost
          have hcost0 : alignCost A₄ = 0 := by omega
          have hlen2 : A₄.length = 2 := by
            rw [length_eq_alignTop_length_of_alignCost_eq_zero hcost0, ht.2.2.2]; rfl
          have hA₄ : matchMismatchIndicesAux 4 A₄ = [4, 5] := by
            rw [matchMismatchIndicesAux_eq_range'_of_alignCost_eq_zero 4 hcost0, hlen2]; rfl
          change 1 :: 2 :: matchMismatchIndicesAux 4 A₄ = [1, 2, 4, 5]
          rw [hA₄]
  | insertCol _ =>
    simp only [alignTop_cons_insertCol, alignBot_cons_insertCol, cons.injEq] at ht hb
    simp only [alignCost_cons, EditCol.cost_insertCol] at hcost
    rcases A₁ with _ | ⟨c₁, A₂⟩; · simp at ht
    cases c₁ with
    | insertCol _ =>
      simp only [alignTop_cons_insertCol, alignBot_cons_insertCol, cons.injEq] at ht hb
      simp only [alignCost_cons, EditCol.cost_insertCol] at hcost
      have heq := alignTop_eq_alignBot_of_alignCost_eq_zero (B := A₂) (by omega)
      rw [ht, hb.2.2] at heq; simp at heq
    | deleteCol _ =>
      simp only [alignTop_cons_deleteCol, alignBot_cons_deleteCol, cons.injEq] at ht hb
      simp only [alignCost_cons, EditCol.cost_deleteCol] at hcost
      have heq := alignTop_eq_alignBot_of_alignCost_eq_zero (B := A₂) (by omega)
      rw [ht.2, hb.2] at heq; simp at heq
    | mismatchCol _ _ hne =>
      simp only [alignTop_cons_mismatchCol, alignBot_cons_mismatchCol, cons.injEq] at ht hb
      exact absurd (ht.1.trans hb.2.1.symm) hne
    | matchCol _ =>
      simp only [alignTop_cons_matchCol, alignBot_cons_matchCol, cons.injEq] at ht hb
      simp only [alignCost_cons, EditCol.cost_matchCol, zero_add] at hcost
      rcases A₂ with _ | ⟨c₂, A₃⟩; · simp at ht
      cases c₂ with
      | insertCol _ =>
        simp only [alignTop_cons_insertCol, alignBot_cons_insertCol, cons.injEq] at ht hb
        simp only [alignCost_cons, EditCol.cost_insertCol] at hcost
        have heq := alignTop_eq_alignBot_of_alignCost_eq_zero (B := A₃) (by omega)
        rw [ht.2, hb.2.2.2] at heq; simp at heq
      | deleteCol _ =>
        simp only [alignTop_cons_deleteCol, alignBot_cons_deleteCol, cons.injEq] at ht hb
        simp only [alignCost_cons, EditCol.cost_deleteCol] at hcost
        have heq := alignTop_eq_alignBot_of_alignCost_eq_zero (B := A₃) (by omega)
        rw [ht.2.2, hb.2.2] at heq; simp at heq
      | mismatchCol _ _ hne =>
        simp only [alignTop_cons_mismatchCol, alignBot_cons_mismatchCol, cons.injEq] at ht hb
        exact absurd (ht.2.1.trans hb.2.2.1.symm) hne
      | matchCol _ =>
        simp only [alignTop_cons_matchCol, alignBot_cons_matchCol, cons.injEq] at ht hb
        simp only [alignCost_cons, EditCol.cost_matchCol, zero_add] at hcost
        rcases A₃ with _ | ⟨c₃, A₄⟩; · simp at ht
        cases c₃ with
        | insertCol _ =>
          simp only [alignTop_cons_insertCol, alignBot_cons_insertCol, cons.injEq] at ht hb
          simp only [alignCost_cons, EditCol.cost_insertCol] at hcost
          have heq := alignTop_eq_alignBot_of_alignCost_eq_zero (B := A₄) (by omega)
          rw [ht.2.2, hb.2.2.2.2] at heq; simp at heq
        | mismatchCol _ _ _ =>
          simp only [alignTop_cons_mismatchCol, alignBot_cons_mismatchCol, cons.injEq] at ht hb
          simp only [alignCost_cons, EditCol.cost_mismatchCol] at hcost
          have heq := alignTop_eq_alignBot_of_alignCost_eq_zero (B := A₄) (by omega)
          rw [ht.2.2.2, hb.2.2.2.2] at heq; simp at heq
        | matchCol _ =>
          simp only [alignTop_cons_matchCol, alignBot_cons_matchCol, cons.injEq] at ht hb; omega
        | deleteCol _ =>
          simp only [alignTop_cons_deleteCol, alignBot_cons_deleteCol, cons.injEq] at ht hb
          simp only [alignCost_cons, EditCol.cost_deleteCol] at hcost
          have hcost0 : alignCost A₄ = 0 := by omega
          have hlen2 : A₄.length = 2 := by
            rw [length_eq_alignTop_length_of_alignCost_eq_zero hcost0, ht.2.2.2]; rfl
          have hA₄ : matchMismatchIndicesAux 4 A₄ = [4, 5] := by
            rw [matchMismatchIndicesAux_eq_range'_of_alignCost_eq_zero 4 hcost0, hlen2]; rfl
          change 1 :: 2 :: matchMismatchIndicesAux 4 A₄ = [1, 2, 4, 5]
          rw [hA₄]

/-- Non-uniqueness witness over `List ℕ`: `[0, 1, 0, 9, 8]` and `[1, 0, 1, 9, 8]` admit two
distinct leftmost optimal alignments sharing the same match/mismatch index sequence `[1, 2, 4, 5]`,
demonstrating why `IsLeftmostOptimalAlignment` uses non-strict lexicographic minimality. -/
theorem nonunique_leftmostOptimal_witness :
    let A₁ : List (EditCol ℕ) :=
      [.deleteCol 0, .matchCol 1, .matchCol 0, .insertCol 1, .matchCol 9, .matchCol 8]
    let A₂ : List (EditCol ℕ) :=
      [.insertCol 1, .matchCol 0, .matchCol 1, .deleteCol 0, .matchCol 9, .matchCol 8]
    A₁ ≠ A₂ ∧
      IsLeftmostOptimalAlignment A₁ [0, 1, 0, 9, 8] [1, 0, 1, 9, 8] ∧
      IsLeftmostOptimalAlignment A₂ [0, 1, 0, 9, 8] [1, 0, 1, 9, 8] ∧
      matchMismatchIndices A₁ = matchMismatchIndices A₂ := by
  intro A₁ A₂
  have hopt₁ : IsOptimalAlignment A₁ [0, 1, 0, 9, 8] [1, 0, 1, 9, 8] := by
    rw [isOptimalAlignment_iff, editDist_nonunique_witness_eq]
    exact ⟨⟨rfl, rfl⟩, by simp [A₁, alignCost]⟩
  have hopt₂ : IsOptimalAlignment A₂ [0, 1, 0, 9, 8] [1, 0, 1, 9, 8] := by
    rw [isOptimalAlignment_iff, editDist_nonunique_witness_eq]
    exact ⟨⟨rfl, rfl⟩, by simp [A₂, alignCost]⟩
  have hidx₁ : matchMismatchIndices A₁ = [1, 2, 4, 5] := by decide
  have hidx₂ : matchMismatchIndices A₂ = [1, 2, 4, 5] := by decide
  refine ⟨by decide, ⟨hopt₁, fun B hB ↦ ?_⟩, ⟨hopt₂, fun B hB ↦ ?_⟩, hidx₁.trans hidx₂.symm⟩
  · rw [hidx₁, isLeftmostOptimalAlignment_nonunique_helper hB]; exact wordLexLe_refl _
  · rw [hidx₂, isLeftmostOptimalAlignment_nonunique_helper hB]; exact wordLexLe_refl _

end Witnesses

end List
