module

public import PaperLib.Combinatorics.Young.Tableau.Basic
public import PaperLib.Combinatorics.Young.TableauReading
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Combinatorics.Young.KnuthCorrespondence
public import TauCeti.Combinatorics.Young.RSK
public import TauCeti.Combinatorics.Young.RowInsertion
public import TauCeti.Combinatorics.Young.Schensted.Basic
public import TauCeti.Combinatorics.Young.Schensted.Bumping

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.OfFn
import TauCeti.Combinatorics.Young.Schensted.Symmetry

/-!
# Schensted Row Insertion, Bumping Routes, and the Robinson–Schensted–Knuth Bijection

This module builds on `PaperLib.Combinatorics.Young.Tableau.Basic` and TauCeti's row-insertion
and RSK foundations to provide a `YoungDiagram.SemistandardTableau` and
`YoungDiagram.StandardTableau` interface for Schensted row insertion, bumping routes, reverse
deletion, Knuth-equivalence invariance, the biword and nonnegative integer matrix RSK bijections,
RSK transpose symmetry, and the Frobenius–Young sum-of-squares identity.

## Main declarations

- `YoungDiagram.schenstedInsert`, `YoungDiagram.schenstedInsertRow`,
  `YoungDiagram.schenstedInsertCorner`: Schensted row insertion on `SemistandardTableau`, together
  with row-list, weight, row-length, and cardinality API.
- `YoungDiagram.rowBumpCol`, `YoungDiagram.bumpingCols`, `YoungDiagram.schenstedBumpingRoute`:
  column indices and cell coordinates traversed during Schensted row insertion, with weak leftward
  monotonicity `YoungDiagram.bumpingCols_antitone` and the two cases of the Row Bumping Lemma
  `YoungDiagram.bumpingCols_lt_of_le` and `YoungDiagram.bumpingCols_le_of_lt`.
- `YoungDiagram.schenstedDelete`, `YoungDiagram.schenstedDelete_schenstedInsert`,
  `YoungDiagram.schenstedInsert_schenstedDelete`, `YoungDiagram.schenstedInsertEquiv`: reverse
  Schensted deletion from a removable corner and the resulting two-sided bijection.
- `YoungDiagram.schenstedInsertWord`, `YoungDiagram.schenstedInsertWord_eq_iff_knuthCon`,
  `YoungDiagram.schenstedInsertWord_rowWord`: iterated word insertion, characterization of equal
  insertion tableaux by Knuth equivalence, and recovery of a tableau from its row reading word.
- `YoungDiagram.rskBiwordBijection`, `YoungDiagram.matrixEquivSortedBiword`,
  `YoungDiagram.rskBijection`, `YoungDiagram.weight_rskBijection_fst`,
  `YoungDiagram.weight_rskBijection_snd`: full Robinson–Schensted–Knuth bijection for
  lexicographically sorted biwords and nonnegative integer matrices with column/row weight
  preservation.
- `YoungDiagram.rskBijection_transpose`: RSK transpose symmetry sending `Aᵀ` to `(Q, P)`, proved
  by standardization reduction to permutation RSK inversion symmetry.
- `YoungDiagram.rskPermBijection`, `YoungDiagram.rskPermBijection_inv`,
  `YoungDiagram.sum_sq_card_standardTableau`: permutation RSK bijection on `StandardTableau` and
  the Frobenius–Young sum-of-squares identity `∑ μ, (f^μ)^2 = n!`.
- `YoungDiagram.rskWitnessMatrix`, `YoungDiagram.rskBijection_witness_transpose`,
  `YoungDiagram.sum_sq_card_standardTableau_three`: concrete non-degenerate witnesses.
-/

public section

universe u v

namespace YoungDiagram

open scoped Nat

private theorem toRows_sigmaRowsEquiv_symm {α : Type u} [LinearOrder α]
    (r : {rows : List (List α) // rows.IsTableauRows}) :
    ((SemistandardTableau.sigmaRowsEquiv α).symm r).2.toRows = r.1 := by
  rw [← SemistandardTableau.sigmaRowsEquiv_apply_coe,
    (SemistandardTableau.sigmaRowsEquiv α).apply_symm_apply]

private theorem length_getD_toRows_eq {μ : YoungDiagram} {α : Type u} [LinearOrder α]
    (T : SemistandardTableau μ α) (i : ℕ) :
    (T.toRows.getD i []).length = μ.rowLen i := by
  rw [List.getD_eq_getElem?_getD, SemistandardTableau.length_getD_toRows]

private theorem count_flatten_toRows_eq {μ : YoungDiagram} {α : Type u} [LinearOrder α]
    (T : SemistandardTableau μ α) (a : α) :
    T.toRows.flatten.count a = T.weight a := by
  rw [← SemistandardTableau.count_rowWord, SemistandardTableau.rowWord_def,
    (List.rowReading_perm_flatten T.toRows).count_eq]

private theorem eq_of_perm_sortedLE {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : l₁.SortedLE) (h₂ : l₂.SortedLE) (hp : l₁.Perm l₂) : l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm) (List.sortedLE_iff_pairwise.mp h₁)
    (List.sortedLE_iff_pairwise.mp h₂)

private theorem sigma_prod_ext {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    {p q : Σ μ : YoungDiagram, SemistandardTableau μ β × SemistandardTableau μ α}
    (h1 : p.2.1.toRows = q.2.1.toRows) (h2 : p.2.2.toRows = q.2.2.toRows) : p = q := by
  rcases p with ⟨μ₁, P₁, Q₁⟩; rcases q with ⟨μ₂, P₂, Q₂⟩
  have hμ : μ₁ = μ₂ := by rw [← P₁.tableauShape_toRows, ← P₂.tableauShape_toRows]; congr 1
  subst hμ
  exact congrArg (Sigma.mk μ₁) (Prod.ext (SemistandardTableau.toRows_injective h1)
    (SemistandardTableau.toRows_injective h2))

/-! ### Section 1: Schensted row bumping -/

section SchenstedInsert

variable {α : Type u} [LinearOrder α] {μ : YoungDiagram}

/-- Schensted row insertion of a letter `x : α` into a semistandard Young tableau `T`, returning
the new Young diagram shape paired with the resulting semistandard tableau. -/
def schenstedInsert (T : SemistandardTableau μ α) (x : α) :
    Σ μ' : YoungDiagram, SemistandardTableau μ' α :=
  (SemistandardTableau.sigmaRowsEquiv α).symm
    ⟨TauCeti.rowInsert x T.toRows, T.isTableauRows_toRows.rowInsert x⟩

/-- Zero-indexed row in which the newly created corner box appears when inserting `x` into `T`. -/
def schenstedInsertRow (T : SemistandardTableau μ α) (x : α) : ℕ :=
  TauCeti.rowInsertIndex x T.toRows

/-- Defining formula for `schenstedInsertRow`. -/
theorem schenstedInsertRow_def (T : SemistandardTableau μ α) (x : α) :
    schenstedInsertRow T x = TauCeti.rowInsertIndex x T.toRows := by rfl

/-- Cell coordinates `(r, μ.rowLen r)` of the new corner box added when inserting `x` into `T`. -/
def schenstedInsertCorner (T : SemistandardTableau μ α) (x : α) : ℕ × ℕ :=
  (schenstedInsertRow T x, μ.rowLen (schenstedInsertRow T x))

/-- Defining formula for `schenstedInsertCorner`. -/
theorem schenstedInsertCorner_def (T : SemistandardTableau μ α) (x : α) :
    schenstedInsertCorner T x =
      (schenstedInsertRow T x, μ.rowLen (schenstedInsertRow T x)) := by rfl

/-- Row list of `schenstedInsert T x` equals `TauCeti.rowInsert x T.toRows`. -/
@[simp, grind =]
theorem toRows_schenstedInsert (T : SemistandardTableau μ α) (x : α) :
    (schenstedInsert T x).2.toRows = TauCeti.rowInsert x T.toRows :=
  toRows_sigmaRowsEquiv_symm _

/-- Row lengths of the shape after inserting `x` into `T`: only row `schenstedInsertRow T x`
grows by `1`. -/
@[simp, grind =]
theorem rowLen_schenstedInsert_fst (T : SemistandardTableau μ α) (x : α) (i : ℕ) :
    (schenstedInsert T x).1.rowLen i =
      μ.rowLen i + if i = schenstedInsertRow T x then 1 else 0 := by
  rw [← length_getD_toRows_eq (schenstedInsert T x).2 i, toRows_schenstedInsert,
    TauCeti.length_getD_rowInsert, length_getD_toRows_eq, schenstedInsertRow_def]

/-- Total box count increases by `1` under Schensted row insertion. -/
@[simp, grind =]
theorem card_schenstedInsert_fst (T : SemistandardTableau μ α) (x : α) :
    (schenstedInsert T x).1.card = μ.card + 1 := by
  have h1 : (schenstedInsert T x).1 =
      (TauCeti.rowInsert x T.toRows).tableauShape (T.isTableauRows_toRows.rowInsert x) := by
    simp [schenstedInsert]
  rw [h1, List.card_tableauShape, (TauCeti.flatten_rowInsert_perm x T.toRows).length_eq,
    List.length_cons, ← List.card_tableauShape T.toRows T.isTableauRows_toRows,
    SemistandardTableau.tableauShape_toRows]

/-- Weight after inserting `x` into `T` increases by `1` at `x` and is unchanged elsewhere. -/
@[simp, grind =]
theorem weight_schenstedInsert (T : SemistandardTableau μ α) (x : α) :
    (schenstedInsert T x).2.weight = T.weight + Finsupp.single x 1 := by
  classical
  ext a
  rw [← count_flatten_toRows_eq, toRows_schenstedInsert,
    (TauCeti.flatten_rowInsert_perm x T.toRows).count_eq, List.count_cons,
    count_flatten_toRows_eq, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hax : x = a <;> simp [hax]

/-- Pointwise weight formula after Schensted row insertion. -/
theorem weight_schenstedInsert_apply (T : SemistandardTableau μ α) (x a : α) :
    (schenstedInsert T x).2.weight a = T.weight a + if x = a then 1 else 0 := by
  rw [weight_schenstedInsert, Finsupp.add_apply, Finsupp.single_apply]

/-- The insertion row index is bounded above by `μ.colLen 0`. -/
theorem schenstedInsertRow_le_colLen (T : SemistandardTableau μ α) (x : α) :
    schenstedInsertRow T x ≤ μ.colLen 0 := by
  rw [schenstedInsertRow_def, ← SemistandardTableau.length_toRows T]
  exact TauCeti.rowInsertIndex_le_length x T.toRows

/-- After inserting `x`, row `schenstedInsertRow T x` is strictly longer than the row below it, so
the newly added box is a removable corner. -/
theorem rowLen_succ_schenstedInsertRow_lt (T : SemistandardTableau μ α) (x : α) :
    (schenstedInsert T x).1.rowLen (schenstedInsertRow T x + 1) <
      (schenstedInsert T x).1.rowLen (schenstedInsertRow T x) := by
  rw [← length_getD_toRows_eq (schenstedInsert T x).2,
    ← length_getD_toRows_eq (schenstedInsert T x).2, toRows_schenstedInsert, schenstedInsertRow_def]
  exact TauCeti.length_getD_succ_rowInsertIndex_lt T.isTableauRows_toRows.sortedGE_map_length x

/-- The newly inserted corner belongs to the new shape `(schenstedInsert T x).1`. -/
theorem schenstedInsertCorner_mem (T : SemistandardTableau μ α) (x : α) :
    schenstedInsertCorner T x ∈ (schenstedInsert T x).1 := by
  rw [schenstedInsertCorner_def, YoungDiagram.mem_iff_lt_rowLen, rowLen_schenstedInsert_fst]; simp

/-- The newly inserted corner does not belong to the original shape `μ`. -/
theorem schenstedInsertCorner_notMem (T : SemistandardTableau μ α) (x : α) :
    schenstedInsertCorner T x ∉ μ := by
  rw [schenstedInsertCorner_def, YoungDiagram.mem_iff_lt_rowLen]; exact lt_irrefl _

end SchenstedInsert

/-! ### Section 2: Bumping-route lemma -/

section BumpingRoute

variable {α : Type u} [LinearOrder α]

/-- Zero-indexed column position in `row` where `TauCeti.rowBump x row` places `x` (either the
first index with `x < row[j]`, or `row.length` if `x` is appended at the end). -/
def rowBumpCol (x : α) : List α → ℕ
  | [] => 0
  | y :: row => if x < y then 0 else rowBumpCol x row + 1

@[simp, grind =]
theorem rowBumpCol_nil (x : α) : rowBumpCol x ([] : List α) = 0 := by rfl

theorem rowBumpCol_cons (x y : α) (row : List α) :
    rowBumpCol x (y :: row) = if x < y then 0 else rowBumpCol x row + 1 := by rfl

/-- `rowBumpCol x row` never exceeds `row.length`. -/
theorem rowBumpCol_le_length (x : α) (row : List α) : rowBumpCol x row ≤ row.length := by
  induction row with
  | nil => simp
  | cons y rest ih =>
    rw [rowBumpCol_cons]; split_ifs <;> [exact Nat.zero_le _; exact Nat.succ_le_succ ih]

/-- When no element is bumped from `row`, `rowBumpCol x row = row.length`. -/
theorem rowBumpCol_eq_length_of_none {x : α} {row : List α}
    (h : (TauCeti.rowBump x row).2 = none) : rowBumpCol x row = row.length := by
  induction row with
  | nil => rfl
  | cons y rest ih =>
    have hall := (TauCeti.rowBump_snd_eq_none_iff x (y :: rest)).mp h
    rw [rowBumpCol_cons, ite_eq_right_iff.mpr fun hlt ↦
        absurd hlt (not_lt.mpr (hall y List.mem_cons_self)), List.length_cons]
    exact congrArg Nat.succ (ih ((TauCeti.rowBump_snd_eq_none_iff x rest).mpr
      fun z hz ↦ hall z (List.mem_cons_of_mem y hz)))

private theorem rowBumpCol_lt_length_of_some {x y : α} {row : List α}
    (h : (TauCeti.rowBump x row).2 = some y) : rowBumpCol x row < row.length := by
  induction row with
  | nil => simp [TauCeti.rowBump_nil] at h
  | cons z rest ih =>
    rw [TauCeti.rowBump_cons] at h; rw [rowBumpCol_cons]; split_ifs with hlt
    · exact Nat.zero_lt_succ _
    · simp only [hlt, ↓reduceIte] at h; exact Nat.succ_lt_succ (ih h)

private theorem getElem_rowBumpCol_of_some {x y : α} {row : List α}
    (h : (TauCeti.rowBump x row).2 = some y) :
    row[rowBumpCol x row]'(rowBumpCol_lt_length_of_some h) = y := by
  induction row with
  | nil => simp [TauCeti.rowBump_nil] at h
  | cons z rest ih =>
    rw [TauCeti.rowBump_cons] at h; by_cases hlt : x < z
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h; simp [rowBumpCol_cons, hlt]
    · simp only [hlt, ↓reduceIte] at h; simp [rowBumpCol_cons, hlt, ih h]

private theorem getElem_le_of_lt_rowBumpCol {x : α} {row : List α} {i : ℕ}
    (hi : i < rowBumpCol x row) :
    row[i]'(lt_of_lt_of_le hi (rowBumpCol_le_length x row)) ≤ x := by
  induction row generalizing i with
  | nil => simp at hi
  | cons z rest ih =>
    rw [rowBumpCol_cons] at hi; split_ifs at hi with hlt
    · omega
    · cases i with | zero => simp [not_lt.mp hlt] | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem rowBumpCol_lt_of_le {x y : α} {row : List α} (hxy : x ≤ y) :
    rowBumpCol x row < rowBumpCol y (TauCeti.rowBump x row).1 := by
  induction row with
  | nil => simp [TauCeti.rowBump_nil, rowBumpCol_cons, not_lt.mpr hxy]
  | cons z rest ih =>
    by_cases hxz : x < z
    · rw [TauCeti.rowBump_cons_of_lt rest hxz]
      simp only [rowBumpCol_cons, hxz, not_lt.mpr hxy, ↓reduceIte]; exact Nat.zero_lt_succ _
    · have hzx := not_lt.mp hxz; rw [TauCeti.rowBump_cons_of_le rest hzx]
      simp only [rowBumpCol_cons, hxz, not_lt.mpr (hzx.trans hxy), ↓reduceIte]
      exact Nat.succ_lt_succ ih

private theorem rowBumpCol_le_of_lt {x y : α} {row : List α} (hyx : y < x) :
    rowBumpCol y (TauCeti.rowBump x row).1 ≤ rowBumpCol x row := by
  induction row with
  | nil => simp [TauCeti.rowBump_nil, rowBumpCol_cons, hyx]
  | cons z rest ih =>
    by_cases hxz : x < z
    · rw [TauCeti.rowBump_cons_of_lt rest hxz]; simp [rowBumpCol_cons, hxz, hyx]
    · rw [TauCeti.rowBump_cons_of_le rest (not_lt.mp hxz)]
      simp only [rowBumpCol_cons, hxz, ↓reduceIte]
      split_ifs <;> [exact Nat.zero_le _; exact Nat.succ_le_succ ih]

private theorem rowBump_bumped_lt_of_lt {x y x' y' : α} {row : List α} (hyx : y < x)
    (hx : (TauCeti.rowBump x row).2 = some x')
    (hy : (TauCeti.rowBump y (TauCeti.rowBump x row).1).2 = some y') : y' < x' := by
  induction row with
  | nil => simp [TauCeti.rowBump_nil] at hx
  | cons z rest ih =>
    by_cases hxz : x < z
    · rw [TauCeti.rowBump_cons_of_lt rest hxz] at hx hy
      rw [TauCeti.rowBump_cons_of_lt rest hyx] at hy
      simp only [Option.some.injEq] at hx hy; subst hx hy; exact hxz
    · have hzx := not_lt.mp hxz; rw [TauCeti.rowBump_cons_of_le rest hzx] at hx hy
      by_cases hyz : y < z
      · rw [TauCeti.rowBump_cons_of_lt _ hyz] at hy; simp only [Option.some.injEq] at hy
        subst hy; exact lt_of_le_of_lt hzx (TauCeti.lt_of_rowBump_snd_eq_some hx)
      · rw [TauCeti.rowBump_cons_of_le _ (not_lt.mp hyz)] at hy; exact ih hx hy

/-- List of column indices modified in rows `0, 1, ..., r` during `TauCeti.rowInsert x rows`. -/
def bumpingCols (x : α) : List (List α) → List ℕ
  | [] => [0]
  | row :: rows =>
    match (TauCeti.rowBump x row).2 with
    | none => [rowBumpCol x row]
    | some y => rowBumpCol x row :: bumpingCols y rows

@[simp, grind =]
theorem bumpingCols_nil (x : α) : bumpingCols x ([] : List (List α)) = [0] := by rfl

private theorem bumpingCols_cons_of_none {x : α} {row : List α} (rows : List (List α))
    (h : (TauCeti.rowBump x row).2 = none) :
    bumpingCols x (row :: rows) = [rowBumpCol x row] := by simp [bumpingCols, h]

private theorem bumpingCols_cons_of_some {x y : α} {row : List α} (rows : List (List α))
    (h : (TauCeti.rowBump x row).2 = some y) :
    bumpingCols x (row :: rows) = rowBumpCol x row :: bumpingCols y rows := by simp [bumpingCols, h]

/-- The bumping-column list has length `TauCeti.rowInsertIndex x rows + 1`. -/
@[simp, grind =]
theorem length_bumpingCols (x : α) (rows : List (List α)) :
    (bumpingCols x rows).length = TauCeti.rowInsertIndex x rows + 1 := by
  induction rows generalizing x with
  | nil => simp [bumpingCols, TauCeti.rowInsertIndex_nil]
  | cons row rest ih =>
    cases h : (TauCeti.rowBump x row).2 with
    | none =>
      rw [bumpingCols_cons_of_none rest h, TauCeti.rowInsertIndex_cons_of_eq_none rest h]; rfl
    | some y =>
      rw [bumpingCols_cons_of_some rest h, TauCeti.rowInsertIndex_cons_of_eq_some rest h,
        List.length_cons, ih y]

/-- `bumpingCols x rows` is always nonempty. -/
theorem bumpingCols_ne_nil (x : α) (rows : List (List α)) : bumpingCols x rows ≠ [] := by
  intro h; have := congrArg List.length h; simp at this

/-- The final column in `bumpingCols x rows` equals the length of the row where the new box is
appended. -/
theorem getLast_bumpingCols (x : α) (rows : List (List α)) :
    (bumpingCols x rows).getLast (bumpingCols_ne_nil x rows) =
      (rows.getD (TauCeti.rowInsertIndex x rows) []).length := by
  induction rows generalizing x with
  | nil => simp [bumpingCols, TauCeti.rowInsertIndex_nil]
  | cons row rest ih =>
    cases h : (TauCeti.rowBump x row).2 with
    | none =>
      rw [TauCeti.rowInsertIndex_cons_of_eq_none rest h]
      simp [bumpingCols_cons_of_none rest h, rowBumpCol_eq_length_of_none h]
    | some y =>
      rw [TauCeti.rowInsertIndex_cons_of_eq_some rest h]
      simp only [List.getD_cons_succ]; rw [← ih y]
      simp [bumpingCols_cons_of_some rest h, List.getLast_cons (bumpingCols_ne_nil y rest)]

/-- The bumping route of inserting `x` into a semistandard tableau `T`, represented as the list of
cell coordinates `(k, j_k)` visited from row `0` down to `schenstedInsertRow T x`. -/
def schenstedBumpingRoute {μ : YoungDiagram} (T : SemistandardTableau μ α) (x : α) :
    List (ℕ × ℕ) :=
  (bumpingCols x T.toRows).mapIdx Prod.mk

/-- Length of `schenstedBumpingRoute T x` equals `schenstedInsertRow T x + 1`. -/
@[simp, grind =]
theorem length_schenstedBumpingRoute {μ : YoungDiagram} (T : SemistandardTableau μ α) (x : α) :
    (schenstedBumpingRoute T x).length = schenstedInsertRow T x + 1 := by
  simp [schenstedBumpingRoute, schenstedInsertRow_def]

/-- The final cell of `schenstedBumpingRoute T x` is `schenstedInsertCorner T x`. -/
theorem getLast_schenstedBumpingRoute {μ : YoungDiagram} (T : SemistandardTableau μ α) (x : α) :
    (schenstedBumpingRoute T x).getLast
      (by intro h; have := congrArg List.length h; simp at this) =
      schenstedInsertCorner T x := by
  have hne := bumpingCols_ne_nil x T.toRows
  rw [List.getLast_eq_getElem]
  simp only [schenstedBumpingRoute, List.getElem_mapIdx, List.length_mapIdx]
  rw [schenstedInsertCorner_def]
  refine Prod.ext (by dsimp only; rw [length_bumpingCols, schenstedInsertRow_def]; omega) ?_
  have hlast : (bumpingCols x T.toRows)[(bumpingCols x T.toRows).length - 1]'(by
      rw [length_bumpingCols]; omega) = (bumpingCols x T.toRows).getLast hne :=
    (List.getLast_eq_getElem hne).symm
  dsimp only; rw [hlast, getLast_bumpingCols, length_getD_toRows_eq, schenstedInsertRow_def]

private theorem bumpingCols_head_le_of_isRowAbove {x y : α} {row₁ row₂ : List α}
    (habove : row₁.IsRowAbove row₂) (h : (TauCeti.rowBump x row₁).2 = some y) :
    rowBumpCol y row₂ ≤ rowBumpCol x row₁ := by
  by_contra hlt; push Not at hlt
  have hcol := habove.getElem_lt (rowBumpCol x row₁) (rowBumpCol_lt_length_of_some h)
    (lt_of_lt_of_le hlt (rowBumpCol_le_length y row₂))
  rw [getElem_rowBumpCol_of_some h] at hcol
  exact not_lt_of_ge (getElem_le_of_lt_rowBumpCol hlt) hcol

private theorem bumpingCols_sortedGE {rows : List (List α)} (hrows : rows.IsTableauRows) (x : α) :
    (bumpingCols x rows).SortedGE := by
  induction rows generalizing x with
  | nil => rw [List.sortedGE_iff_isChain]; simp [bumpingCols]
  | cons row rest ih =>
    cases h : (TauCeti.rowBump x row).2 with
    | none => rw [bumpingCols_cons_of_none rest h, List.sortedGE_iff_isChain]; simp
    | some y =>
      rw [bumpingCols_cons_of_some rest h, List.sortedGE_iff_isChain]
      have htail := List.sortedGE_iff_isChain.mp (ih ⟨fun hnil ↦
        hrows.nil_notMem (.tail row hnil), fun r hr ↦ hrows.sortedLE r (.tail row hr),
        hrows.isChain.tail⟩ y)
      cases rest with
      | nil => simp [bumpingCols]
      | cons row₂ rest₂ =>
        have hstep :=
          bumpingCols_head_le_of_isRowAbove (List.isChain_cons_cons.mp hrows.isChain).1 h
        cases h2 : (TauCeti.rowBump y row₂).2 with
        | none =>
          rw [bumpingCols_cons_of_none rest₂ h2] at htail ⊢
          exact List.isChain_cons_cons.mpr ⟨hstep, htail⟩
        | some z =>
          rw [bumpingCols_cons_of_some rest₂ h2] at htail ⊢
          exact List.isChain_cons_cons.mpr ⟨hstep, htail⟩

/-- Along a single Schensted row insertion into a semistandard tableau `T`, the bumped column
indices move weakly left (`j_{k₂} ≤ j_{k₁}` whenever `k₁ ≤ k₂`). -/
theorem bumpingCols_antitone {μ : YoungDiagram} (T : SemistandardTableau μ α) (x : α)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h₂ : k₂ < (bumpingCols x T.toRows).length) :
    (bumpingCols x T.toRows)[k₂] ≤ (bumpingCols x T.toRows)[k₁]'(lt_of_le_of_lt hk h₂) :=
  List.sortedGE_iff_getElem_ge_getElem_of_le.mp (bumpingCols_sortedGE T.isTableauRows_toRows x) hk

private theorem bumpingCols_lt_of_le_aux {rows : List (List α)}
    (hrows : ∀ row ∈ rows, row.SortedLE) {x y : α} (hxy : x ≤ y) :
    ∀ k (hk : k < (bumpingCols y (TauCeti.rowInsert x rows)).length),
      (bumpingCols x rows)[k]'(by
        rw [length_bumpingCols] at hk ⊢
        exact lt_of_lt_of_le hk (Nat.succ_le_succ (TauCeti.rowInsertIndex_le_of_le hrows hxy))) <
      (bumpingCols y (TauCeti.rowInsert x rows))[k]'hk := by
  induction rows generalizing x y with
  | nil =>
    intro k hk; have hnyx : ¬ y < x := not_lt.mpr hxy
    have hnone : (TauCeti.rowBump y [x]).2 = none := by
      simp [TauCeti.rowBump_cons, hnyx, TauCeti.rowBump_nil]
    have hk0 : k = 0 := by
      rw [TauCeti.rowInsert_nil, bumpingCols_cons_of_none [] hnone] at hk; simp at hk; omega
    subst hk0; simp [TauCeti.rowInsert_nil, bumpingCols, hnone, hnyx, rowBumpCol_cons]
  | cons row rest ih =>
    have hrow := hrows row List.mem_cons_self
    have hrest : ∀ r ∈ rest, r.SortedLE := fun r hr ↦ hrows r (.tail row hr)
    cases hx : (TauCeti.rowBump x row).2 with
    | none =>
      have hy : (TauCeti.rowBump y (TauCeti.rowBump x row).1).2 = none := by
        have hxs := (TauCeti.rowBump_snd_eq_none_iff x row).mp hx
        rw [show (TauCeti.rowBump x row).1 = row ++ [x] by
            rw [TauCeti.rowBump_of_forall_le x row hxs], TauCeti.rowBump_snd_eq_none_iff]
        exact fun z hz ↦ (List.mem_append.mp hz).elim (fun h ↦ (hxs z h).trans hxy)
          (fun h ↦ List.mem_singleton.mp h ▸ hxy)
      intro k hk
      have heq2 : bumpingCols y (TauCeti.rowInsert x (row :: rest)) =
          [rowBumpCol y (TauCeti.rowBump x row).1] := by
        rw [TauCeti.rowInsert_cons_of_eq_none rest hx, bumpingCols_cons_of_none rest hy]
      have hk0 : k = 0 := by rw [heq2] at hk; simp at hk; omega
      subst hk0
      simpa [bumpingCols_cons_of_none rest hx, heq2] using rowBumpCol_lt_of_le (row := row) hxy
    | some x' =>
      intro k hk; simp only [TauCeti.rowInsert_cons_of_eq_some rest hx] at hk ⊢
      cases hy : (TauCeti.rowBump y (TauCeti.rowBump x row).1).2 with
      | none =>
        have heq2 := bumpingCols_cons_of_none (TauCeti.rowInsert x' rest) hy
        have hk0 : k = 0 := by rw [heq2] at hk; simp at hk; omega
        subst hk0
        simpa [bumpingCols_cons_of_some rest hx, heq2] using rowBumpCol_lt_of_le (row := row) hxy
      | some y' =>
        cases k with
        | zero =>
          simpa [bumpingCols_cons_of_some rest hx, bumpingCols_cons_of_some _ hy] using
            rowBumpCol_lt_of_le (row := row) hxy
        | succ k' =>
          simpa [bumpingCols_cons_of_some rest hx, bumpingCols_cons_of_some _ hy] using
            ih hrest (TauCeti.rowBump_bumped_le_of_le hrow hxy hx hy) k'
              (by rw [bumpingCols_cons_of_some _ hy] at hk; exact Nat.lt_of_succ_lt_succ hk)

/-- **Row Bumping Lemma (case `x ≤ y`)**: inserting `x` then `y` into `T` produces a new corner for
`y` weakly above the new corner for `x`, strictly to the right in every row visited by `y`, and
with strictly greater terminal column. -/
theorem bumpingCols_lt_of_le {μ : YoungDiagram} (T : SemistandardTableau μ α) {x y : α}
    (hxy : x ≤ y) :
    schenstedInsertRow (schenstedInsert T x).2 y ≤ schenstedInsertRow T x ∧
      (∀ k (hk : k < (bumpingCols y (schenstedInsert T x).2.toRows).length),
        (bumpingCols x T.toRows)[k]'(by
          rw [length_bumpingCols] at hk ⊢; rw [toRows_schenstedInsert] at hk
          exact lt_of_lt_of_le hk (Nat.succ_le_succ
            (TauCeti.rowInsertIndex_le_of_le T.isTableauRows_toRows.sortedLE hxy))) <
          (bumpingCols y (schenstedInsert T x).2.toRows)[k]'hk) ∧
      (schenstedInsertCorner T x).2 < (schenstedInsertCorner (schenstedInsert T x).2 y).2 :=
  ⟨by rw [schenstedInsertRow_def, schenstedInsertRow_def, toRows_schenstedInsert]
      exact TauCeti.rowInsertIndex_le_of_le T.isTableauRows_toRows.sortedLE hxy,
    fun k hk ↦ (by
      simpa [toRows_schenstedInsert] using bumpingCols_lt_of_le_aux
        T.isTableauRows_toRows.sortedLE hxy k (by simpa [toRows_schenstedInsert] using hk)),
    by rw [schenstedInsertCorner_def, schenstedInsertCorner_def]; dsimp only
       rw [← length_getD_toRows_eq T, ← length_getD_toRows_eq (schenstedInsert T x).2,
         toRows_schenstedInsert, schenstedInsertRow_def, schenstedInsertRow_def,
         toRows_schenstedInsert]
       exact TauCeti.rowInsert_column_lt_of_le T.isTableauRows_toRows hxy⟩

private theorem bumpingCols_le_of_lt_aux {rows : List (List α)} {x y : α} (hyx : y < x) :
    ∀ k (hk : k < (bumpingCols x rows).length),
      (bumpingCols y (TauCeti.rowInsert x rows))[k]'(by
        rw [length_bumpingCols] at hk ⊢
        exact lt_trans hk (Nat.succ_lt_succ (TauCeti.rowInsertIndex_lt_of_lt (rows := rows) hyx))) ≤
      (bumpingCols x rows)[k]'hk := by
  induction rows generalizing x y with
  | nil =>
    intro k hk; have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp [TauCeti.rowInsert_nil, bumpingCols, rowBumpCol_cons, hyx]
  | cons row rest ih =>
    obtain ⟨y', hy', _⟩ := TauCeti.exists_rowBump_snd_eq_some_le_of_lt hyx row
    cases hx : (TauCeti.rowBump x row).2 with
    | none =>
      intro k hk; have heq1 := bumpingCols_cons_of_none rest hx
      have hk0 : k = 0 := by rw [heq1] at hk; simp at hk; omega
      subst hk0; simp only [TauCeti.rowInsert_cons_of_eq_none rest hx]
      simpa [heq1, bumpingCols_cons_of_some rest hy'] using rowBumpCol_le_of_lt (row := row) hyx
    | some x' =>
      intro k hk; simp only [TauCeti.rowInsert_cons_of_eq_some rest hx]
      cases k with
      | zero =>
        simpa [bumpingCols_cons_of_some rest hx, bumpingCols_cons_of_some _ hy'] using
          rowBumpCol_le_of_lt (row := row) hyx
      | succ k' =>
        simpa [bumpingCols_cons_of_some rest hx, bumpingCols_cons_of_some _ hy'] using
          ih (rowBump_bumped_lt_of_lt hyx hx hy') k'
            (by rw [bumpingCols_cons_of_some rest hx] at hk; exact Nat.lt_of_succ_lt_succ hk)

/-- **Row Bumping Lemma (case `y < x`)**: inserting `x` then `y` into `T` produces a new corner for
`y` strictly below the new corner for `x`, weakly to the left in every row visited by `x`, and with
weakly smaller terminal column. -/
theorem bumpingCols_le_of_lt {μ : YoungDiagram} (T : SemistandardTableau μ α) {x y : α}
    (hyx : y < x) :
    schenstedInsertRow T x < schenstedInsertRow (schenstedInsert T x).2 y ∧
      (∀ k (hk : k < (bumpingCols x T.toRows).length),
        (bumpingCols y (schenstedInsert T x).2.toRows)[k]'(by
          rw [length_bumpingCols] at hk ⊢; rw [toRows_schenstedInsert]
          exact lt_trans hk
            (Nat.succ_lt_succ (TauCeti.rowInsertIndex_lt_of_lt (rows := T.toRows) hyx))) ≤
          (bumpingCols x T.toRows)[k]'hk) ∧
      (schenstedInsertCorner (schenstedInsert T x).2 y).2 ≤ (schenstedInsertCorner T x).2 :=
  ⟨by rw [schenstedInsertRow_def, schenstedInsertRow_def, toRows_schenstedInsert]
      exact TauCeti.rowInsertIndex_lt_of_lt hyx,
    fun k hk ↦ (by
      simpa [toRows_schenstedInsert] using bumpingCols_le_of_lt_aux (rows := T.toRows) hyx k hk),
    by rw [schenstedInsertCorner_def, schenstedInsertCorner_def]; dsimp only
       rw [← length_getD_toRows_eq T, ← length_getD_toRows_eq (schenstedInsert T x).2,
         toRows_schenstedInsert, schenstedInsertRow_def, schenstedInsertRow_def,
         toRows_schenstedInsert]
       exact TauCeti.rowInsert_column_le_of_lt (fun i j hij ↦ by
         dsimp only; rw [length_getD_toRows_eq, length_getD_toRows_eq]; exact μ.rowLen_anti i j hij)
         hyx⟩

end BumpingRoute

/-! ### Section 3: Reverse deletion inverse -/

section ReverseDelete

/-- Reverse Schensted row deletion starting from the removable corner at the end of row `k` of `T`,
returning the smaller semistandard tableau (paired with its shape) and the ejected letter. -/
def schenstedDelete {α : Type u} [LinearOrder α] {μ : YoungDiagram} (T : SemistandardTableau μ α)
    (k : ℕ) (hk : μ.rowLen (k + 1) < μ.rowLen k) :
    (Σ μ' : YoungDiagram, SemistandardTableau μ' α) × α :=
  let res := TauCeti.rowInsertEquiv.symm
    ⟨(T.toRows, k), T.isTableauRows_toRows, by
      rw [length_getD_toRows_eq, length_getD_toRows_eq]; exact hk⟩
  ((SemistandardTableau.sigmaRowsEquiv α).symm res.1, res.2)

/-- Row list of the tableau produced by `schenstedDelete T k hk`. -/
@[simp, grind =]
theorem toRows_schenstedDelete {α : Type u} [LinearOrder α] {μ : YoungDiagram}
    (T : SemistandardTableau μ α) (k : ℕ) (hk : μ.rowLen (k + 1) < μ.rowLen k) :
    (schenstedDelete T k hk).1.2.toRows = (TauCeti.reverseRowInsert k T.toRows).1 :=
  (toRows_sigmaRowsEquiv_symm _).trans (TauCeti.rowInsertEquiv_symm_apply_fst_coe _)

/-- Reverse deletion at the newly inserted corner is a left inverse to `schenstedInsert`. -/
theorem schenstedDelete_schenstedInsert {α : Type u} [LinearOrder α] {μ : YoungDiagram}
    (T : SemistandardTableau μ α) (x : α) :
    schenstedDelete (schenstedInsert T x).2 (schenstedInsertRow T x)
      (rowLen_succ_schenstedInsertRow_lt T x) = (⟨μ, T⟩, x) := by
  dsimp only [schenstedDelete]
  have harg : (⟨((schenstedInsert T x).2.toRows, schenstedInsertRow T x),
      (schenstedInsert T x).2.isTableauRows_toRows, by
        rw [length_getD_toRows_eq, length_getD_toRows_eq]
        exact rowLen_succ_schenstedInsertRow_lt T x⟩ :
      {p : List (List α) × ℕ //
        p.1.IsTableauRows ∧ (p.1.getD (p.2 + 1) []).length < (p.1.getD p.2 []).length}) =
      TauCeti.rowInsertEquiv (SemistandardTableau.sigmaRowsEquiv α ⟨μ, T⟩, x) :=
    Subtype.ext (by
      dsimp only
      rw [TauCeti.rowInsertEquiv_apply_coe, SemistandardTableau.sigmaRowsEquiv_apply_coe,
        toRows_schenstedInsert, schenstedInsertRow_def])
  rw [harg, Equiv.symm_apply_apply]
  exact Prod.ext ((SemistandardTableau.sigmaRowsEquiv α).symm_apply_apply ⟨μ, T⟩) rfl

/-- Inserting the ejected letter back into the deleted tableau recovers `⟨μ, T⟩` and the deleted
corner row `k`. -/
theorem schenstedInsert_schenstedDelete {α : Type u} [LinearOrder α] {μ : YoungDiagram}
    (T : SemistandardTableau μ α) (k : ℕ) (hk : μ.rowLen (k + 1) < μ.rowLen k) :
    schenstedInsert (schenstedDelete T k hk).1.2 (schenstedDelete T k hk).2 = ⟨μ, T⟩ ∧
      schenstedInsertRow (schenstedDelete T k hk).1.2 (schenstedDelete T k hk).2 = k := by
  let p : {p : List (List α) × ℕ //
      p.1.IsTableauRows ∧ (p.1.getD (p.2 + 1) []).length < (p.1.getD p.2 []).length} :=
    ⟨(T.toRows, k), T.isTableauRows_toRows, by
      rw [length_getD_toRows_eq, length_getD_toRows_eq]; exact hk⟩
  have happ := congrArg Subtype.val (TauCeti.rowInsertEquiv.apply_symm_apply p)
  rw [TauCeti.rowInsertEquiv_apply_coe] at happ
  have hrow1 : (schenstedDelete T k hk).1.2.toRows = (TauCeti.rowInsertEquiv.symm p).1.1 :=
    toRows_sigmaRowsEquiv_symm (TauCeti.rowInsertEquiv.symm p).1
  refine ⟨(SemistandardTableau.sigmaRowsEquiv α).injective (Subtype.ext ?_),
    by rw [schenstedInsertRow_def, hrow1]; exact congrArg Prod.snd happ⟩
  simp only [SemistandardTableau.sigmaRowsEquiv_apply_coe, toRows_schenstedInsert, hrow1]
  exact congrArg Prod.fst happ

/-- Canonical bijection between pairs `(T, x)` of a semistandard tableau and a letter, and pairs
`(T', k)` of a semistandard tableau and a removable corner row `k`. -/
def schenstedInsertEquiv (α : Type u) [LinearOrder α] :
    (Σ μ : YoungDiagram, SemistandardTableau μ α) × α ≃
      {p : (Σ μ : YoungDiagram, SemistandardTableau μ α) × ℕ //
        p.1.1.rowLen (p.2 + 1) < p.1.1.rowLen p.2} where
  toFun q := ⟨(schenstedInsert q.1.2 q.2, schenstedInsertRow q.1.2 q.2),
    rowLen_succ_schenstedInsertRow_lt q.1.2 q.2⟩
  invFun p := schenstedDelete p.1.1.2 p.1.2 p.2
  left_inv q := schenstedDelete_schenstedInsert q.1.2 q.2
  right_inv p := Subtype.ext (let h := schenstedInsert_schenstedDelete p.1.1.2 p.1.2 p.2
    Prod.ext h.1 h.2)

@[simp, grind =]
theorem schenstedInsertEquiv_apply_coe {α : Type u} [LinearOrder α]
    (q : (Σ μ : YoungDiagram, SemistandardTableau μ α) × α) :
    (schenstedInsertEquiv α q : (Σ μ : YoungDiagram, SemistandardTableau μ α) × ℕ) =
      (schenstedInsert q.1.2 q.2, schenstedInsertRow q.1.2 q.2) := by
  rfl

@[simp, grind =]
theorem schenstedInsertEquiv_symm_apply {α : Type u} [LinearOrder α]
    (p : {p : (Σ μ : YoungDiagram, SemistandardTableau μ α) × ℕ //
      p.1.1.rowLen (p.2 + 1) < p.1.1.rowLen p.2}) :
    (schenstedInsertEquiv α).symm p = schenstedDelete p.1.1.2 p.1.2 p.2 := by
  rfl

end ReverseDelete

/-! ### Section 4: Knuth equivalence on words -/

section KnuthInvariance

variable {α : Type u} [LinearOrder α]

/-- Iterated Schensted row insertion of a word `w : List α` starting from the empty tableau,
returning the insertion tableau paired with its Young diagram shape. -/
def schenstedInsertWord (w : List α) : Σ μ : YoungDiagram, SemistandardTableau μ α :=
  (SemistandardTableau.sigmaRowsEquiv α).symm
    ⟨(TauCeti.robinsonSchensted w).1, TauCeti.isTableauRows_robinsonSchensted_fst w⟩

/-- Row list of `schenstedInsertWord w` equals `(TauCeti.robinsonSchensted w).1`. -/
@[simp, grind =]
theorem toRows_schenstedInsertWord (w : List α) :
    (schenstedInsertWord w).2.toRows = (TauCeti.robinsonSchensted w).1 :=
  toRows_sigmaRowsEquiv_symm _

/-- Inserting the empty word yields the empty tableau `ofBot α`. -/
@[simp, grind =]
theorem schenstedInsertWord_nil :
    schenstedInsertWord ([] : List α) = ⟨⊥, SemistandardTableau.ofBot α⟩ :=
  (SemistandardTableau.sigmaRowsEquiv α).injective (Subtype.ext (by
    rw [SemistandardTableau.sigmaRowsEquiv_apply_coe, SemistandardTableau.sigmaRowsEquiv_apply_coe,
      toRows_schenstedInsertWord, TauCeti.robinsonSchensted_nil, SemistandardTableau.toRows_def]
    simp))

/-- Appending a single letter to `w` corresponds to one step of `schenstedInsert`. -/
@[simp, grind =]
theorem schenstedInsertWord_append_singleton (w : List α) (x : α) :
    schenstedInsertWord (w ++ [x]) = schenstedInsert (schenstedInsertWord w).2 x :=
  (SemistandardTableau.sigmaRowsEquiv α).injective (Subtype.ext (by
    simp [TauCeti.robinsonSchensted_append_singleton]))

/-- Two words yield the same Schensted insertion tableau if and only if they are Knuth
equivalent. -/
theorem schenstedInsertWord_eq_iff_knuthCon {u v : List α} :
    schenstedInsertWord u = schenstedInsertWord v ↔
      FreeMonoid.knuthCon α (FreeMonoid.ofList u) (FreeMonoid.ofList v) := by
  rw [FreeMonoid.KnuthRel.knuthCon_iff_robinsonSchensted_fst_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ (SemistandardTableau.sigmaRowsEquiv α).injective (Subtype.ext ?_)⟩
  · simpa [toRows_schenstedInsertWord] using
      congrArg (fun p : Σ μ : YoungDiagram, SemistandardTableau μ α ↦ p.2.toRows) h
  · simpa [toRows_schenstedInsertWord] using h

/-- Iterated Schensted insertion of the row reading word `T.rowWord` recovers `⟨μ, T⟩`. -/
@[simp, grind =]
theorem schenstedInsertWord_rowWord {μ : YoungDiagram} (T : SemistandardTableau μ α) :
    schenstedInsertWord T.rowWord = ⟨μ, T⟩ :=
  (SemistandardTableau.sigmaRowsEquiv α).injective (Subtype.ext (by
    simp [SemistandardTableau.robinsonSchensted_rowWord]))

end KnuthInvariance

/-! ### Section 5: Full Robinson–Schensted–Knuth bijection -/

section RSKBijection

private theorem length_le_of_length_getD_eq {γ δ : Type*} [Preorder γ]
    {r₁ : List (List γ)} {r₂ : List (List δ)} (hr₁ : r₁.IsTableauRows)
    (hs : ∀ i, (r₁.getD i []).length = (r₂.getD i []).length) : r₁.length ≤ r₂.length := by
  by_contra hlt; push Not at hlt
  have h0 : (r₂.getD r₂.length []).length = 0 := by rw [List.getD_eq_default _ _ le_rfl]; rfl
  have hpos : 0 < (r₁.getD r₂.length []).length := by
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.length_pos_iff_ne_nil.mpr fun heq ↦ hr₁.nil_notMem (heq ▸ List.getElem_mem hlt)
  have := hs r₂.length; omega

private theorem map_length_eq_of_length_getD_eq {α β : Type*} [Preorder α] [Preorder β]
    {rows₁ : List (List β)} {rows₂ : List (List α)}
    (h₁ : rows₁.IsTableauRows) (h₂ : rows₂.IsTableauRows)
    (hshape : ∀ i, (rows₁.getD i []).length = (rows₂.getD i []).length) :
    rows₂.map List.length = rows₁.map List.length := by
  have hlen : rows₂.length = rows₁.length := le_antisymm
    (length_le_of_length_getD_eq h₂ fun i ↦ (hshape i).symm) (length_le_of_length_getD_eq h₁ hshape)
  refine List.ext_getElem (by simp [hlen]) fun i hi₂ hi₁ ↦ ?_
  simp only [List.getElem_map]
  have := (hshape i).symm
  rwa [List.getD_eq_getElem _ _ (by simpa using hi₂),
    List.getD_eq_getElem _ _ (by simpa using hi₁)] at this

private def rowsPairEquiv (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β] :
    {p : List (List β) × List (List α) //
      p.1.IsTableauRows ∧ p.2.IsTableauRows ∧
        ∀ i, (p.1.getD i []).length = (p.2.getD i []).length} ≃
      Σ μ : YoungDiagram, SemistandardTableau μ β × SemistandardTableau μ α where
  toFun p :=
    ⟨p.1.1.tableauShape p.2.1, SemistandardTableau.ofRows p.2.1,
      SemistandardTableau.ofRowsShape p.2.2.1
        ((map_length_eq_of_length_getD_eq p.2.1 p.2.2.1 p.2.2.2).trans
          (List.rowLens_tableauShape p.1.1 p.2.1).symm)⟩
  invFun q :=
    ⟨(q.2.1.toRows, q.2.2.toRows), q.2.1.isTableauRows_toRows, q.2.2.isTableauRows_toRows,
      fun i ↦ by rw [length_getD_toRows_eq, length_getD_toRows_eq]⟩
  left_inv p := Subtype.ext (Prod.ext (SemistandardTableau.toRows_ofRows p.2.1)
    (SemistandardTableau.toRows_ofRowsShape _ _))
  right_inv q := sigma_prod_ext (SemistandardTableau.toRows_ofRows _)
    (SemistandardTableau.toRows_ofRowsShape _ _)

/-- **Robinson–Schensted–Knuth bijection on lexicographically sorted biwords**: canonical
equivalence between sorted biwords over linearly ordered alphabets `α` and `β` and same-shape pairs
`(P, Q)` of semistandard Young tableaux with entries in `β` and `α`, respectively. -/
noncomputable def rskBiwordBijection (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β] :
    {ws : List (α × β) // (ws.map toLex).SortedLE} ≃
      Σ μ : YoungDiagram, SemistandardTableau μ β × SemistandardTableau μ α :=
  (TauCeti.robinsonSchenstedKnuthEquiv (α := α) (β := β)).trans (rowsPairEquiv α β)

/-- Insertion tableau row list of `rskBiwordBijection`. -/
@[simp, grind =]
theorem toRows_rskBiwordBijection_fst {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    (ws : {ws : List (α × β) // (ws.map toLex).SortedLE}) :
    (rskBiwordBijection α β ws).2.1.toRows = (TauCeti.robinsonSchenstedKnuth ws.1).1 := by
  dsimp only [rskBiwordBijection, Equiv.trans_apply, rowsPairEquiv, Equiv.coe_fn_mk]
  rw [SemistandardTableau.toRows_ofRows, TauCeti.robinsonSchenstedKnuthEquiv_apply_coe]

/-- Recording tableau row list of `rskBiwordBijection`. -/
@[simp, grind =]
theorem toRows_rskBiwordBijection_snd {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    (ws : {ws : List (α × β) // (ws.map toLex).SortedLE}) :
    (rskBiwordBijection α β ws).2.2.toRows = (TauCeti.robinsonSchenstedKnuth ws.1).2 := by
  dsimp only [rskBiwordBijection, Equiv.trans_apply, rowsPairEquiv, Equiv.coe_fn_mk]
  rw [SemistandardTableau.toRows_ofRowsShape, TauCeti.robinsonSchenstedKnuthEquiv_apply_coe]

/-- Weight of the insertion tableau `P` equals the letter multiplicities of the bottom row of the
biword. -/
@[simp, grind =]
theorem weight_rskBiwordBijection_fst {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    (ws : {ws : List (α × β) // (ws.map toLex).SortedLE}) (b : β) :
    (rskBiwordBijection α β ws).2.1.weight b = (ws.1.map Prod.snd).count b := by
  rw [← count_flatten_toRows_eq, toRows_rskBiwordBijection_fst,
    (TauCeti.flatten_robinsonSchenstedKnuth_fst_perm ws.1).count_eq]

/-- Weight of the recording tableau `Q` equals the letter multiplicities of the top row of the
biword. -/
@[simp, grind =]
theorem weight_rskBiwordBijection_snd {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    (ws : {ws : List (α × β) // (ws.map toLex).SortedLE}) (a : α) :
    (rskBiwordBijection α β ws).2.2.weight a = (ws.1.map Prod.fst).count a := by
  rw [← count_flatten_toRows_eq, toRows_rskBiwordBijection_snd,
    (TauCeti.flatten_robinsonSchenstedKnuth_snd_perm ws.1).count_eq]

private def matrixToBiword {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : List (Fin m × Fin n) :=
  (List.finRange m).flatMap fun i ↦
    (List.finRange n).flatMap fun j ↦ List.replicate (A i j) (i, j)

private theorem sortedLE_matrixToBiword {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    ((matrixToBiword A).map toLex).SortedLE := by
  rw [List.sortedLE_iff_pairwise, matrixToBiword, List.map_flatMap, List.pairwise_flatMap]
  refine ⟨fun i _ ↦ ?_, List.Pairwise.imp (fun {i₁ i₂} hi x hx y hy ↦ ?_)
      (List.sortedLT_finRange m).pairwise⟩
  · rw [List.map_flatMap, List.pairwise_flatMap]
    refine ⟨fun j _ ↦ by rw [List.map_replicate, List.pairwise_replicate]; exact Or.inr le_rfl,
      List.Pairwise.imp (fun {j₁ j₂} hj x hx y hy ↦ ?_) (List.sortedLT_finRange n).pairwise⟩
    rw [List.map_replicate, List.mem_replicate] at hx hy; rw [hx.2, hy.2]
    exact (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hj⟩) : toLex (i, j₁) < toLex (i, j₂)).le
  · rw [List.map_flatMap, List.mem_flatMap] at hx hy
    obtain ⟨j₁, _, hx₁⟩ := hx; obtain ⟨j₂, _, hy₂⟩ := hy
    rw [List.map_replicate, List.mem_replicate] at hx₁ hy₂; rw [hx₁.2, hy₂.2]
    exact (Prod.Lex.lt_iff.mpr (Or.inl hi) : toLex (i₁, j₁) < toLex (i₂, j₂)).le

private theorem count_flatMap_eq_sum {ι α : Type*} [BEq α]
    (l : List ι) (f : ι → List α) (a : α) :
    (l.flatMap f).count a = (l.map fun i ↦ (f i).count a).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.count_append, ih]

private theorem count_map_matrixToBiword {m n : ℕ} {γ : Type*} [DecidableEq γ]
    (A : Matrix (Fin m) (Fin n) ℕ) (f : Fin m × Fin n → γ) (c : γ) :
    ((matrixToBiword A).map f).count c =
      ∑ i : Fin m, ∑ j : Fin n, if f (i, j) = c then A i j else 0 := by
  rw [matrixToBiword, List.map_flatMap, count_flatMap_eq_sum, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [List.map_flatMap, count_flatMap_eq_sum, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [List.map_replicate, List.count_replicate]; by_cases h : f (i, j) = c <;> simp [h]

private theorem count_matrixToBiword {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin m) (j : Fin n) : (matrixToBiword A).count (i, j) = A i j := by
  have h := count_map_matrixToBiword A id (i, j)
  rw [List.map_id] at h; rw [h]; simp [Prod.mk.injEq, ite_and, Finset.sum_ite_eq']

/-- Canonical equivalence between nonnegative integer `m × n` matrices and lexicographically sorted
biwords over `Fin m × Fin n`. -/
def matrixEquivSortedBiword (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℕ ≃ {ws : List (Fin m × Fin n) // (ws.map toLex).SortedLE} where
  toFun A := ⟨matrixToBiword A, sortedLE_matrixToBiword A⟩
  invFun ws := Matrix.of fun i j ↦ ws.1.count (i, j)
  left_inv A := by ext i j; simp [count_matrixToBiword]
  right_inv ws := Subtype.ext <| List.map_injective_iff.mpr toLex.injective <|
    eq_of_perm_sortedLE (sortedLE_matrixToBiword _) ws.2 <|
      (List.perm_iff_count.mpr fun ⟨i, j⟩ ↦ by simp [count_matrixToBiword]).map toLex

@[simp, grind =]
theorem matrixEquivSortedBiword_symm_apply {m n : ℕ}
    (ws : {ws : List (Fin m × Fin n) // (ws.map toLex).SortedLE}) (i : Fin m) (j : Fin n) :
    (matrixEquivSortedBiword m n).symm ws i j = ws.1.count (i, j) := by rfl

@[simp, grind =]
theorem count_matrixEquivSortedBiword {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin m) (j : Fin n) : (matrixEquivSortedBiword m n A).1.count (i, j) = A i j :=
  count_matrixToBiword A i j

/-- **Full Robinson–Schensted–Knuth bijection** between nonnegative integer `m × n` matrices and
same-shape pairs `(P, Q)` of semistandard Young tableaux with entries in `Fin n` and `Fin m`. -/
noncomputable def rskBijection (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℕ ≃
      Σ μ : YoungDiagram, SemistandardTableau μ (Fin n) × SemistandardTableau μ (Fin m) :=
  (matrixEquivSortedBiword m n).trans (rskBiwordBijection (Fin m) (Fin n))

/-- Weight preservation for the insertion tableau `P`: the multiplicity of column index `j` in `P`
equals the `j`-th column sum of `A`. -/
@[simp, grind =]
theorem weight_rskBijection_fst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (j : Fin n) :
    (rskBijection m n A).2.1.weight j = ∑ i : Fin m, A i j := by
  dsimp only [rskBijection, Equiv.trans_apply]; rw [weight_rskBiwordBijection_fst]
  change ((matrixToBiword A).map Prod.snd).count j = _
  simpa using count_map_matrixToBiword A Prod.snd j

/-- Weight preservation for the recording tableau `Q`: the multiplicity of row index `i` in `Q`
equals the `i`-th row sum of `A`. -/
@[simp, grind =]
theorem weight_rskBijection_snd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) :
    (rskBijection m n A).2.2.weight i = ∑ j : Fin n, A i j := by
  dsimp only [rskBijection, Equiv.trans_apply]; rw [weight_rskBiwordBijection_snd]
  change ((matrixToBiword A).map Prod.fst).count i = _
  rw [count_map_matrixToBiword, Finset.sum_comm]; simp

end RSKBijection

/-! ### Section 6: RSK Symmetry (`Aᵀ ↔ (Q, P)`) -/

section RSKSymmetry

private def IsStandardized {α β : Type*} [LinearOrder α]
    (g : α → β) (P : List (List α)) : Prop :=
  P.IsTableauRows ∧ P.flatten.Nodup ∧
    ∀ r₁ r₂, r₁ < r₂ → ∀ y ∈ P.getD r₁ [], ∀ z ∈ P.getD r₂ [], g y = g z → z < y

private theorem mem_getD_of_mem_flatten {α : Type*} {rows : List (List α)} {z : α}
    (hz : z ∈ rows.flatten) : ∃ idx < rows.length, z ∈ rows.getD idx [] := by
  obtain ⟨r, hr, hzr⟩ := List.mem_flatten.mp hz
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hr
  exact ⟨idx, hidx, by rwa [List.getD_eq_getElem _ _ hidx]⟩

private theorem mem_flatten_of_mem_getD {α : Type*} {rows : List (List α)} {r : ℕ} {z : α}
    (hz : z ∈ rows.getD r []) : z ∈ rows.flatten := by
  by_cases hlt : r < rows.length
  · rw [List.getD_eq_getElem _ _ hlt] at hz
    exact List.mem_flatten.mpr ⟨rows[r], List.getElem_mem hlt, hz⟩
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hz; simp at hz

private theorem rowBump_map_of_standard {α β : Type*} [LinearOrder α] [LinearOrder β]
    {g : α → β} (hg : Monotone g) {x : α} {row : List α}
    (hstd : ∀ z ∈ row, g z = g x → z < x) :
    (TauCeti.rowBump (g x) (row.map g)).1 = (TauCeti.rowBump x row).1.map g ∧
      (TauCeti.rowBump (g x) (row.map g)).2 = (TauCeti.rowBump x row).2.map g := by
  induction row with
  | nil => simp [TauCeti.rowBump_nil]
  | cons y rest ih =>
    have hiff : g x < g y ↔ x < y :=
      ⟨fun hlt ↦ by by_contra hle; exact not_lt_of_ge (hg (not_lt.mp hle)) hlt,
        fun hlt ↦ (lt_or_eq_of_le (hg hlt.le)).elim id fun hgeq ↦
          absurd (hstd y List.mem_cons_self hgeq.symm) (lt_asymm hlt)⟩
    rw [List.map_cons, TauCeti.rowBump_cons, TauCeti.rowBump_cons]
    by_cases hlt : x < y
    · simp [hlt, hiff.mpr hlt]
    · obtain ⟨h1, h2⟩ := ih fun z hz ↦ hstd z (List.mem_cons_of_mem y hz)
      simp [hlt, mt hiff.mp hlt, h1, h2]

private theorem rowInsert_standardization {α β : Type*} [LinearOrder α] [LinearOrder β]
    {g : α → β} (hg : Monotone g) {P : List (List α)} (hP : IsStandardized g P)
    {x : α} (hx_not : x ∉ P.flatten) (hx_std : ∀ z ∈ P.flatten, g z = g x → z < x) :
    TauCeti.rowInsert (g x) (P.map (List.map g)) = (TauCeti.rowInsert x P).map (List.map g) ∧
      TauCeti.rowInsertIndex (g x) (P.map (List.map g)) = TauCeti.rowInsertIndex x P ∧
      IsStandardized g (TauCeti.rowInsert x P) := by
  induction P generalizing x with
  | nil =>
    refine ⟨by simp [TauCeti.rowInsert_nil], by simp [TauCeti.rowInsertIndex_nil],
      hP.1.rowInsert x, by simp [TauCeti.rowInsert_nil], fun r₁ r₂ hr _ _ _ hz _ ↦ ?_⟩
    rw [TauCeti.rowInsert_nil] at hz; cases r₂ with | zero => omega | succ _ => simp at hz
  | cons row rest ih =>
    obtain ⟨hTab, hNodup, hOrd⟩ := hP
    obtain ⟨hnd_row, hnd_rest, hdisj⟩ :=
      List.nodup_append.mp (by rwa [List.flatten_cons] at hNodup)
    obtain ⟨hb1, hb2⟩ := rowBump_map_of_standard hg fun z hz ↦
      hx_std z (by rw [List.flatten_cons]; exact List.mem_append_left _ hz)
    have hnd_ins : (TauCeti.rowInsert x (row :: rest)).flatten.Nodup :=
      (TauCeti.flatten_rowInsert_perm x (row :: rest)).nodup_iff.mpr
        (List.nodup_cons.mpr ⟨hx_not, hNodup⟩)
    cases hbx : (TauCeti.rowBump x row).2 with
    | none =>
      have hbg : (TauCeti.rowBump (g x) (row.map g)).2 = none := by rw [hb2, hbx]; rfl
      refine ⟨by rw [List.map_cons, TauCeti.rowInsert_cons_of_eq_none _ hbg,
          TauCeti.rowInsert_cons_of_eq_none _ hbx, List.map_cons, hb1],
        by rw [List.map_cons, TauCeti.rowInsertIndex_cons_of_eq_none _ hbg,
          TauCeti.rowInsertIndex_cons_of_eq_none _ hbx],
        hTab.rowInsert x, hnd_ins, fun r₁ r₂ hr a ha b hb heq ↦ ?_⟩
      rw [TauCeti.rowInsert_cons_of_eq_none rest hbx] at ha hb
      have hrow_eq : (TauCeti.rowBump x row).1 = row ++ [x] := by
        rw [TauCeti.rowBump_of_forall_le x row ((TauCeti.rowBump_snd_eq_none_iff x row).mp hbx)]
      cases r₂ with
      | zero => omega
      | succ r₂' =>
        simp only [List.getD_cons_succ] at hb
        cases r₁ with
        | zero =>
          simp only [List.getD_cons_zero, hrow_eq, List.mem_append, List.mem_singleton] at ha
          rcases ha with h | rfl
          · exact hOrd 0 (r₂' + 1) (Nat.zero_lt_succ _) a (by simpa using h) b
              (by simpa using hb) heq
          · exact hx_std b (by
              rw [List.flatten_cons]; exact List.mem_append_right _ (mem_flatten_of_mem_getD hb))
              heq.symm
        | succ r₁' =>
          simp only [List.getD_cons_succ] at ha
          exact hOrd (r₁' + 1) (r₂' + 1) hr a (by simpa using ha) b (by simpa using hb) heq
    | some y =>
      have hbg : (TauCeti.rowBump (g x) (row.map g)).2 = some (g y) := by rw [hb2, hbx]; rfl
      have hy_row := TauCeti.mem_of_rowBump_snd_eq_some hbx
      obtain ⟨ih_ins, ih_idx, ih_std⟩ := ih
        ⟨⟨fun h ↦ hTab.nil_notMem (.tail row h), fun r hr ↦ hTab.sortedLE r (.tail row hr),
          hTab.isChain.tail⟩, hnd_rest, fun r₁ r₂ hr y hy z hz heq ↦
            hOrd (r₁ + 1) (r₂ + 1) (Nat.succ_lt_succ hr) y (by simpa using hy) z
              (by simpa using hz) heq⟩
        (fun h ↦ hdisj y hy_row y h rfl)
        fun z hz heq ↦ let ⟨idx, _, hzr⟩ := mem_getD_of_mem_flatten hz
          hOrd 0 (idx + 1) (Nat.zero_lt_succ _) y (by simpa using hy_row) z
            (by simpa using hzr) heq.symm
      refine ⟨by rw [List.map_cons, TauCeti.rowInsert_cons_of_eq_some _ hbg,
          TauCeti.rowInsert_cons_of_eq_some _ hbx, List.map_cons, hb1, ih_ins],
        by rw [List.map_cons, TauCeti.rowInsertIndex_cons_of_eq_some _ hbg,
          TauCeti.rowInsertIndex_cons_of_eq_some _ hbx, ih_idx],
        hTab.rowInsert x, hnd_ins, fun r₁ r₂ hr a ha b hb heq ↦ ?_⟩
      rw [TauCeti.rowInsert_cons_of_eq_some rest hbx] at ha hb
      obtain ⟨before, after, hrow_dec, hres_dec, hbef, _⟩ :=
        (TauCeti.rowBump_eq_some_iff x y row (TauCeti.rowBump x row).1).mp (Prod.ext rfl hbx)
      have hgx_lt_gy := TauCeti.lt_of_rowBump_snd_eq_some hbg
      cases r₂ with
      | zero => omega
      | succ r₂' =>
        simp only [List.getD_cons_succ] at hb
        cases r₁ with
        | succ r₁' =>
          simp only [List.getD_cons_succ] at ha
          exact ih_std.2.2 r₁' r₂' (Nat.lt_of_succ_lt_succ hr) a ha b hb heq
        | zero =>
          simp only [List.getD_cons_zero, hres_dec, List.mem_append, List.mem_cons] at ha
          have hb_mem : b = y ∨ b ∈ rest.flatten := List.mem_cons.mp
            ((TauCeti.flatten_rowInsert_perm y rest).mem_iff.mp (mem_flatten_of_mem_getD hb))
          rcases ha with ha_bef | rfl | ha_aft
          · rcases hb_mem with rfl | hb_rest
            · exact False.elim (not_lt_of_ge (hg (hbef a ha_bef)) (heq.symm ▸ hgx_lt_gy))
            · obtain ⟨idx, _, hbr⟩ := mem_getD_of_mem_flatten hb_rest
              exact hOrd 0 (idx + 1) (Nat.zero_lt_succ _) a
                (by simpa [hrow_dec] using List.mem_append_left (y :: after) ha_bef) b
                (by simpa using hbr) heq
          · exact hb_mem.elim (fun h ↦ False.elim (ne_of_lt hgx_lt_gy (h ▸ heq)))
              (fun h ↦ hx_std b (by rw [List.flatten_cons]; exact List.mem_append_right _ h)
                heq.symm)
          · rcases hb_mem with rfl | hb_rest
            · have hlt_row := (hTab.sortedLE row List.mem_cons_self).sortedLT_of_nodup hnd_row
              rw [hrow_dec, List.sortedLT_iff_pairwise, List.pairwise_append] at hlt_row
              exact (List.pairwise_cons.mp hlt_row.2.1).1 a ha_aft
            · obtain ⟨idx, _, hbr⟩ := mem_getD_of_mem_flatten hb_rest
              exact hOrd 0 (idx + 1) (Nat.zero_lt_succ _) a
                (by rw [List.getD_cons_zero, hrow_dec]
                    exact List.mem_append_right _ (List.mem_cons_of_mem y ha_aft)) b
                (by simpa using hbr) heq

private theorem appendToRow_map {α β : Type*} (h : α → β) (a : α) (r : ℕ)
    (rows : List (List α)) :
    (TauCeti.appendToRow a r rows).map (List.map h) =
      TauCeti.appendToRow (h a) r (rows.map (List.map h)) := by
  induction rows generalizing r with
  | nil => simp
  | cons row rest ih =>
    cases r with
    | zero => simp [TauCeti.appendToRow_zero_cons]
    | succ r' => simp [TauCeti.appendToRow_succ_cons, ih]

private theorem take_finRange_succ {N m : ℕ} (hm : m < N) :
    (List.finRange N).take (m + 1) = (List.finRange N).take m ++ [(⟨m, hm⟩ : Fin N)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hm)]
  simp [List.getElem_finRange]

private theorem val_lt_of_mem_take_finRange {N m : ℕ} {k : Fin N}
    (hk : k ∈ (List.finRange N).take m) : k.1 < m := by
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hk
  have hidx' : idx < m := lt_of_lt_of_le hidx (by simp)
  rw [List.getElem_take, List.getElem_finRange] at hget; rw [← hget]; exact hidx'

private theorem rsk_prefix_standardization {N : ℕ} {α β : Type*} [LinearOrder β]
    (π : Equiv.Perm (Fin N)) (h : Fin N → α) (g : Fin N → β) (hg : Monotone g)
    (hstd : ∀ i j : Fin N, i < j → g (π i) = g (π j) → π i < π j) :
    ∀ m, m ≤ N →
      let pref := (List.finRange N).take m
      let ws := pref.map fun k ↦ (h k, g (π k))
      let ws₀ := pref.map fun k ↦ (k, π k)
      (TauCeti.robinsonSchenstedKnuth ws).1 =
          (TauCeti.robinsonSchenstedKnuth ws₀).1.map (List.map g) ∧
        (TauCeti.robinsonSchenstedKnuth ws).2 =
          (TauCeti.robinsonSchenstedKnuth ws₀).2.map (List.map h) ∧
        IsStandardized g (TauCeti.robinsonSchenstedKnuth ws₀).1 := by
  intro m; induction m with
  | zero =>
    intro _; refine ⟨by simp [TauCeti.robinsonSchenstedKnuth_nil],
      by simp [TauCeti.robinsonSchenstedKnuth_nil],
      ⟨by simp [TauCeti.robinsonSchenstedKnuth_nil], by simp [TauCeti.robinsonSchenstedKnuth_nil],
        by simp [TauCeti.robinsonSchenstedKnuth_nil]⟩,
      by simp [TauCeti.robinsonSchenstedKnuth_nil],
      fun _ _ _ _ hy ↦ by simp [TauCeti.robinsonSchenstedKnuth_nil] at hy⟩
  | succ m ih =>
    intro hm; have hm_lt : m < N := Nat.lt_of_succ_le hm
    obtain ⟨ihP, ihQ, ihStd⟩ := ih (Nat.le_of_succ_le hm)
    have hmem_iff : ∀ z, z ∈ (TauCeti.robinsonSchenstedKnuth
        (((List.finRange N).take m).map fun k ↦ (k, π k))).1.flatten ↔
        ∃ k ∈ (List.finRange N).take m, π k = z := fun z ↦ by
      rw [(TauCeti.flatten_robinsonSchenstedKnuth_fst_perm _).mem_iff, List.map_map]
      simp only [Function.comp_apply, List.mem_map]
    obtain ⟨hPstep, hIstep, hStdStep⟩ := rowInsert_standardization hg ihStd
      (by
        rw [hmem_iff]; rintro ⟨k, hk, heq⟩
        have hkm := val_lt_of_mem_take_finRange hk
        have hkeq := congrArg Fin.val (π.injective heq); dsimp only at hkeq; omega)
      (fun z hz heq ↦ let ⟨k, hk, hkz⟩ := (hmem_iff z).mp hz
        hkz ▸ hstd k ⟨m, hm_lt⟩ (val_lt_of_mem_take_finRange hk) (hkz ▸ heq))
    simp only [take_finRange_succ hm_lt, List.map_append, List.map_cons, List.map_nil,
      TauCeti.robinsonSchenstedKnuth_append_singleton]
    exact ⟨by rw [ihP, hPstep], by rw [ihP, ihQ, hIstep, ← appendToRow_map], hStdStep⟩

private theorem rskKnuth_fst_eq_rs_fst {α β : Type*} [LinearOrder β]
    (ws : List (α × β)) :
    (TauCeti.robinsonSchenstedKnuth ws).1 = (TauCeti.robinsonSchensted (ws.map Prod.snd)).1 := by
  induction ws using List.reverseRecOn with
  | nil => simp [TauCeti.robinsonSchenstedKnuth_nil, TauCeti.robinsonSchensted_nil]
  | append_singleton ws w ih =>
    simp [TauCeti.robinsonSchenstedKnuth_append_singleton,
      TauCeti.robinsonSchensted_append_singleton, ih]

private theorem rskKnuth_snd_getD_eq_filter {N : ℕ} (π : Equiv.Perm (Fin N)) :
    ∀ m, m ≤ N → ∀ i : ℕ,
      let pref := (List.finRange N).take m
      let ws₀ := pref.map fun k ↦ (k, π k)
      let rword := (TauCeti.robinsonSchensted (pref.map π)).2
      (TauCeti.robinsonSchenstedKnuth ws₀).2.getD i [] =
        pref.filter fun k ↦ rword[k.1]?.getD (N + 1) = i := by
  intro m; induction m with
  | zero => intro _ i; simp [TauCeti.robinsonSchenstedKnuth_nil]
  | succ m ih =>
    intro hm i; have hm_lt : m < N := Nat.lt_of_succ_le hm; have hm' := Nat.le_of_succ_le hm
    let pref := (List.finRange N).take m; let ws₀ := pref.map fun k ↦ (k, π k)
    let r := TauCeti.rowInsertIndex (π ⟨m, hm_lt⟩) (TauCeti.robinsonSchenstedKnuth ws₀).1
    let rword' := (TauCeti.robinsonSchensted ((pref ++ [(⟨m, hm_lt⟩ : Fin N)]).map π)).2
    have hr_le : r ≤ (TauCeti.robinsonSchenstedKnuth ws₀).2.length := by
      rw [TauCeti.length_robinsonSchenstedKnuth_snd]; exact TauCeti.rowInsertIndex_le_length _ _
    have hlen_rword : (TauCeti.robinsonSchensted (pref.map π)).2.length = m := by
      rw [TauCeti.length_robinsonSchensted_snd, List.length_map, List.length_take,
        List.length_finRange]; exact Nat.min_eq_left hm'
    have hrec_eq : rword' = (TauCeti.robinsonSchensted (pref.map π)).2 ++ [r] := by
      simp only [rword', List.map_append, List.map_cons, List.map_nil,
        TauCeti.robinsonSchensted_append_singleton]
      have hfst : (TauCeti.robinsonSchensted (pref.map π)).1 =
          (TauCeti.robinsonSchenstedKnuth ws₀).1 := by
        rw [rskKnuth_fst_eq_rs_fst, List.map_map]; rfl
      simp [r, hfst]
    dsimp only
    rw [take_finRange_succ hm_lt, List.map_append, List.map_cons, List.map_nil,
      TauCeti.robinsonSchenstedKnuth_append_singleton,
      TauCeti.getD_appendToRow _ hr_le, List.filter_append, List.filter_cons, List.filter_nil]
    have hpref_filter : pref.filter (fun k ↦ rword'[k.1]?.getD (N + 1) = i) =
        pref.filter (fun k ↦
          ((TauCeti.robinsonSchensted (pref.map π)).2)[k.1]?.getD (N + 1) = i) :=
      List.filter_congr fun k hk ↦ by
        have := val_lt_of_mem_take_finRange hk; rw [hrec_eq, List.getElem?_append_left (by omega)]
    rw [show pref.filter (fun k ↦ ((TauCeti.robinsonSchensted
        ((pref ++ [(⟨m, hm_lt⟩ : Fin N)]).map π)).2)[k.1]?.getD (N + 1) = i) =
        pref.filter (fun k ↦ rword'[k.1]?.getD (N + 1) = i) from rfl, hpref_filter, ← ih hm' i]
    have hdec : decide (rword'[m]?.getD (N + 1) = i) = decide (r = i) := by
      rw [hrec_eq, List.getElem?_append_right (by omega)]; simp [hlen_rword]
    change (if i = r then _ else _) = _ ++ if decide (rword'[m]?.getD (N + 1) = i) = true
      then [(⟨m, hm_lt⟩ : Fin N)] else []
    rw [hdec]; by_cases hir : i = r
    · subst hir; simp only [↓reduceIte, decide_true]; rfl
    · simp only [hir, Ne.symm hir, ↓reduceIte, decide_false, Bool.false_eq_true, List.append_nil]
      rfl

private theorem rskKnuth_snd_map_val_eq_rsk_snd {N : ℕ} (π : Equiv.Perm (Fin N)) :
    (TauCeti.robinsonSchenstedKnuth (List.ofFn fun k : Fin N ↦ (k, π k))).2.map
        (List.map Fin.val) = (TauCeti.rsk N π).2.2.toRows.map (List.map Fin.val) := by
  let ws₀ := List.ofFn fun k : Fin N ↦ (k, π k)
  let Q₁ := (TauCeti.robinsonSchenstedKnuth ws₀).2; let Q₂ := (TauCeti.rsk N π).2.2
  have hQ₁_len : Q₁.length = Q₂.toRows.length := by
    rw [TauCeti.length_robinsonSchenstedKnuth_snd, rskKnuth_fst_eq_rs_fst,
      show ws₀.map Prod.snd = List.ofFn π by simp [ws₀, List.map_ofFn, Function.comp_def],
      TauCeti.StandardYoungTableau.length_toRows]
    have hlen := congrArg List.length (Equiv.Perm.rowLens_ofPartition_rsk_apply π)
    rw [YoungDiagram.length_rowLens, List.length_map] at hlen; exact hlen.symm
  have hQ₁_getD : ∀ i, Q₁.getD i [] = (List.finRange N).filter fun k ↦
      (TauCeti.robinsonSchensted (List.ofFn π)).2[k.1]?.getD (N + 1) = i := fun i ↦ by
    have h := rskKnuth_snd_getD_eq_filter π N le_rfl i; dsimp only at h
    rw [List.take_of_length_le (by simp)] at h
    rwa [show ((List.finRange N).map fun k ↦ (k, π k)) = ws₀ from List.ofFn_eq_map.symm,
      show (List.finRange N).map π = List.ofFn π from List.ofFn_eq_map.symm] at h
  have hcard : (YoungDiagram.ofPartition (TauCeti.rsk N π).1).card = N :=
    YoungDiagram.card_ofPartition _
  have hrw := Equiv.Perm.rowWord_rsk_apply π
  refine List.ext_getElem (by rw [List.length_map, List.length_map]; exact hQ₁_len)
    fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_map]
  have hi2' : i < Q₂.toRows.length := by simpa using hi₂
  have hd1 : Q₁[i]'(by simpa using hi₁) = Q₁.getD i [] := (List.getD_eq_getElem _ _ _).symm
  have hflat : Q₂.toRows.flatten.Nodup :=
    Q₂.flatten_toRows_perm.nodup_iff.mpr (List.nodup_finRange _)
  refine eq_of_perm_sortedLE
    (by rw [hd1, hQ₁_getD, List.sortedLE_iff_pairwise, List.pairwise_map]
        exact List.Pairwise.imp (fun h ↦ le_of_lt h) ((List.sortedLT_finRange N).pairwise.filter _))
    (by rw [List.sortedLE_iff_pairwise, List.pairwise_map]
        exact List.Pairwise.imp (fun h ↦ h) (List.sortedLE_iff_pairwise.mp
          (Q₂.isTableauRows_toRows.sortedLE _ (List.getElem_mem hi2'))))
    ((List.perm_ext_iff_of_nodup
      (by rw [hd1, hQ₁_getD]; exact ((List.nodup_finRange N).filter _).map Fin.val_injective)
      (((List.nodup_flatten.mp hflat).1 _ (List.getElem_mem hi2')).map Fin.val_injective)).mpr
        fun a ↦ ?_)
  rw [hd1, hQ₁_getD, List.mem_map, List.mem_map]; constructor
  · rintro ⟨k, hk, rfl⟩; rw [List.mem_filter] at hk
    let l : Fin (YoungDiagram.ofPartition (TauCeti.rsk N π).1).card :=
      ⟨k.1, lt_of_lt_of_eq k.isLt hcard.symm⟩
    refine ⟨l, ?_, rfl⟩
    have hget? : (TauCeti.robinsonSchensted (List.ofFn π)).2[k.1]? =
        some (TauCeti.YoungTableau.rowIndex Q₂.toTableau l) := by
      rw [← hrw, List.getElem?_eq_getElem
        (by rw [TauCeti.StandardYoungTableau.length_rowWord]; exact l.isLt), Q₂.getElem_rowWord]
    have hrow_eq : TauCeti.YoungTableau.rowIndex Q₂.toTableau l = i := by
      have hk2 := hk.2; rw [hget?] at hk2; simpa using hk2
    have hfind := Q₂.findIdx?_mem_toRows l; rw [hrow_eq] at hfind
    exact of_decide_eq_true (List.findIdx?_eq_some_iff_getElem.mp hfind).2.1
  · rintro ⟨l, hl, rfl⟩
    refine ⟨⟨l.1, lt_of_lt_of_eq l.isLt hcard⟩, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, rfl⟩
    have hrow_eq : TauCeti.YoungTableau.rowIndex Q₂.toTableau l = i := by
      obtain ⟨hj_lt, hl_j, _⟩ := List.findIdx?_eq_some_iff_getElem.mp (Q₂.findIdx?_mem_toRows l)
      by_contra hne; have hdisj := (List.nodup_flatten.mp hflat).2
      exact ((lt_or_gt_of_ne hne).elim
        (fun hlt ↦ (List.pairwise_iff_getElem.mp hdisj _ _ hj_lt hi2' hlt).symm)
        (fun hgt ↦ List.pairwise_iff_getElem.mp hdisj _ _ hi2' hj_lt hgt)) hl
        (of_decide_eq_true hl_j)
    have hget? : (TauCeti.robinsonSchensted (List.ofFn π)).2[l.1]? = some i := by
      rw [← hrw, List.getElem?_eq_getElem
        (by rw [TauCeti.StandardYoungTableau.length_rowWord]; exact l.isLt),
        Q₂.getElem_rowWord, hrow_eq]
    simp [hget?]

/-- **RSK Transpose Symmetry**: under the Robinson–Schensted–Knuth bijection, transposing a
nonnegative integer matrix `A` preserves the common Young diagram shape and swaps the insertion and
recording tableaux `(P, Q) ↦ (Q, P)`. -/
theorem rskBijection_transpose (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℕ) :
    rskBijection n m A.transpose =
      ⟨(rskBijection m n A).1, (rskBijection m n A).2.2, (rskBijection m n A).2.1⟩ := by
  let wsA : List (Fin m × Fin n) := (matrixEquivSortedBiword m n A).1
  let N : ℕ := wsA.length; let u : Fin N → Fin m := fun k ↦ wsA[k].1
  let v : Fin N → Fin n := fun k ↦ wsA[k].2
  have hwsA_ofFn : wsA = List.ofFn fun k : Fin N ↦ (u k, v k) :=
    List.ext_getElem (by simp [N]) fun k _ _ ↦ by simp [u, v]
  have hlex_A : ∀ a b : Fin N, a ≤ b → toLex (u a, v a) ≤ toLex (u b, v b) := fun a b hab ↦ by
    have h := List.sortedLE_iff_getElem_le_getElem_of_le.mp (matrixEquivSortedBiword m n A).2
      (hi := by rw [List.length_map]; exact a.isLt)
      (hj := by rw [List.length_map]; exact b.isLt) (Fin.le_def.mp hab)
    rwa [List.getElem_map, List.getElem_map] at h
  have hu_mono : Monotone u := fun a b hab ↦
    (Prod.Lex.le_iff.mp (hlex_A a b hab)).elim le_of_lt (fun h ↦ le_of_eq h.1)
  have huv_lex : ∀ a b : Fin N, a ≤ b → u a = u b → v a ≤ v b := fun a b hab huab ↦
    (Prod.Lex.le_iff.mp (hlex_A a b hab)).elim (fun hlt ↦ False.elim (ne_of_lt hlt huab)) And.right
  let τ : Equiv.Perm (Fin N) := Tuple.sort v; let σ : Equiv.Perm (Fin N) := τ⁻¹
  let f : Fin N → Fin n := v ∘ τ; have hf_mono : Monotone f := Tuple.monotone_sort v
  have hτ_stable : ∀ i j : Fin N, v i = v j → (i ≤ j ↔ σ i ≤ σ j) :=
    (Tuple.isStable_iff v τ).mp (Tuple.isStable_sort v)
  have hστ : ∀ k : Fin N, σ (τ k) = k := fun k ↦ τ.symm_apply_apply k
  have hf_σ : ∀ k : Fin N, f (σ k) = v k := fun k ↦ congrArg v (τ.apply_symm_apply k)
  let wsAT_cand : List (Fin n × Fin m) := List.ofFn fun j : Fin N ↦ (f j, u (τ j))
  have hwsAT_sorted : (wsAT_cand.map toLex).SortedLE :=
    List.sortedLE_iff_getElem_le_getElem_of_le.mpr fun a b ha hb hab ↦ by
      simp only [wsAT_cand, List.length_map, List.length_ofFn] at ha hb
      simp only [wsAT_cand, List.getElem_map, List.getElem_ofFn]
      exact (lt_or_eq_of_le (hf_mono (Fin.mk_le_mk.mpr hab))).elim
        (fun hflt ↦ Prod.Lex.le_iff.mpr (Or.inl hflt))
        (fun hfeq ↦ Prod.Lex.le_iff.mpr (Or.inr ⟨hfeq, hu_mono
          ((hτ_stable (τ ⟨a, ha⟩) (τ ⟨b, hb⟩) hfeq).mpr
            (by rw [hστ, hστ]; exact Fin.mk_le_mk.mpr hab))⟩))
  have hwsAT_eq : (matrixEquivSortedBiword n m A.transpose).1 = wsAT_cand := by
    have hperm : (matrixEquivSortedBiword n m A.transpose).1.Perm wsAT_cand := by
      rw [List.perm_iff_count]; rintro ⟨j, i⟩
      rw [count_matrixEquivSortedBiword A.transpose, Matrix.transpose_apply,
        ← count_matrixEquivSortedBiword A]
      change wsA.count (i, j) = wsAT_cand.count (j, i)
      rw [hwsA_ofFn, List.count_ofFn, List.count_ofFn]
      refine Finset.card_bij (fun k _ ↦ σ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
        (fun k hk ↦ ⟨τ k, ?_, hστ k⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hk ⊢
        exact ⟨by rw [hf_σ]; exact hk.2, (congrArg u (τ.apply_symm_apply k)).trans hk.1⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hk ⊢
        exact ⟨hk.2, hk.1⟩
    exact List.map_injective_iff.mpr toLex.injective
      (eq_of_perm_sortedLE (matrixEquivSortedBiword n m A.transpose).2 hwsAT_sorted
        (hperm.map toLex))
  have hstd_σ : ∀ i j : Fin N, i < j → f (σ i) = f (σ j) → σ i < σ j := fun i j hij hfeq ↦ by
    rw [hf_σ, hf_σ] at hfeq
    exact lt_of_le_of_ne ((hτ_stable i j hfeq).mp hij.le) (fun heq ↦ ne_of_lt hij (σ.injective heq))
  have hstd_τ : ∀ i j : Fin N, i < j → u (τ i) = u (τ j) → τ i < τ j := fun i j hij hueq ↦ by
    by_contra hnot
    have hgt := lt_of_le_of_ne (not_lt.mp hnot) (fun heq ↦ ne_of_lt hij (τ.injective heq.symm))
    have hveq := le_antisymm (hf_mono hij.le) (huv_lex (τ j) (τ i) hgt.le hueq.symm)
    exact not_lt_of_ge ((hτ_stable (τ i) (τ j) hveq).mpr (by rw [hστ, hστ]; exact hij.le)) hgt
  have hRSK_A := rsk_prefix_standardization σ u f hf_mono hstd_σ N le_rfl
  have hRSK_AT := rsk_prefix_standardization τ f u hu_mono hstd_τ N le_rfl
  dsimp only at hRSK_A hRSK_AT; rw [List.take_of_length_le (by simp)] at hRSK_A hRSK_AT
  rw [show ((List.finRange N).map fun k ↦ (u k, f (σ k))) = wsA by
      rw [hwsA_ofFn, List.ofFn_eq_map]; congr 1; funext k; simp [hf_σ],
    ← List.ofFn_eq_map (f := fun k ↦ (k, σ k))] at hRSK_A
  rw [show ((List.finRange N).map fun k ↦ (f k, u (τ k))) = wsAT_cand from List.ofFn_eq_map.symm,
    ← List.ofFn_eq_map (f := fun k ↦ (k, τ k))] at hRSK_AT
  have hfst_val : ∀ π : Equiv.Perm (Fin N),
      (TauCeti.robinsonSchenstedKnuth (List.ofFn fun k : Fin N ↦ (k, π k))).1.map
          (List.map Fin.val) = (TauCeti.rsk N π).2.1.toRows.map (List.map Fin.val) := fun π ↦ by
    rw [rskKnuth_fst_eq_rs_fst, show (List.ofFn fun k : Fin N ↦ (k, π k)).map Prod.snd =
      List.ofFn π by simp [List.map_ofFn, Function.comp_def]]
    exact (Equiv.Perm.map_val_toRows_rsk_apply π).symm
  have hinv : TauCeti.rsk N τ =
      ⟨(TauCeti.rsk N σ).1, (TauCeti.rsk N σ).2.2, (TauCeti.rsk N σ).2.1⟩ := by
    simpa [σ] using Equiv.Perm.rsk_inv σ
  have hval_swap :
      ((TauCeti.rsk N τ).2.1.toRows.map (List.map Fin.val) =
        (TauCeti.rsk N σ).2.2.toRows.map (List.map Fin.val)) ∧
      ((TauCeti.rsk N τ).2.2.toRows.map (List.map Fin.val) =
        (TauCeti.rsk N σ).2.1.toRows.map (List.map Fin.val)) := by rw [hinv]; exact ⟨rfl, rfl⟩
  have hmap_inj : Function.Injective (List.map (List.map (Fin.val : Fin N → ℕ))) :=
    List.map_injective_iff.mpr (List.map_injective_iff.mpr Fin.val_injective)
  refine sigma_prod_ext ?_ ?_
  · dsimp only [rskBijection, Equiv.trans_apply]
    rw [toRows_rskBiwordBijection_fst, toRows_rskBiwordBijection_snd, hwsAT_eq,
      hRSK_AT.1, hRSK_A.2.1,
      hmap_inj ((hfst_val τ).trans (hval_swap.1.trans (rskKnuth_snd_map_val_eq_rsk_snd σ).symm))]
  · dsimp only [rskBijection, Equiv.trans_apply]
    rw [toRows_rskBiwordBijection_snd, toRows_rskBiwordBijection_fst, hwsAT_eq,
      hRSK_AT.2.1, hRSK_A.1,
      hmap_inj ((rskKnuth_snd_map_val_eq_rsk_snd τ).trans (hval_swap.2.trans (hfst_val σ).symm))]

end RSKSymmetry

/-! ### Section 7: Frobenius–Young sum-of-squares identity -/

section FrobeniusYoung

/-- Canonical permutation Robinson–Schensted bijection between `Equiv.Perm (Fin n)` and same-shape
pairs of `YoungDiagram.StandardTableau` of size `n`. -/
noncomputable def rskPermBijection (n : ℕ) :
    Equiv.Perm (Fin n) ≃
      Σ μ : n.Partition,
        StandardTableau (YoungDiagram.ofPartition μ) ×
          StandardTableau (YoungDiagram.ofPartition μ) :=
  (TauCeti.rsk n).trans <| Equiv.sigmaCongrRight fun μ ↦
    Equiv.prodCongr (StandardTableau.equivTauCeti (YoungDiagram.ofPartition μ)).symm
      (StandardTableau.equivTauCeti (YoungDiagram.ofPartition μ)).symm

/-- Inversion symmetry for `rskPermBijection`: inverting a permutation swaps its insertion and
recording standard Young tableaux. -/
theorem rskPermBijection_inv (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    rskPermBijection n σ⁻¹ =
      ⟨(rskPermBijection n σ).1, (rskPermBijection n σ).2.2, (rskPermBijection n σ).2.1⟩ := by
  dsimp only [rskPermBijection, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    Equiv.prodCongr_apply]
  rw [Equiv.Perm.rsk_inv σ]; rfl

/-- **Frobenius–Young sum-of-squares identity**: the sum of squares of the numbers of standard
Young tableaux over all partitions of `n` equals `n!`. -/
theorem sum_sq_card_standardTableau (n : ℕ) :
    ∑ μ : n.Partition, Fintype.card (StandardTableau (YoungDiagram.ofPartition μ)) ^ 2 = n ! := by
  have h := Fintype.card_congr (rskPermBijection n)
  simp only [Fintype.card_perm, Fintype.card_fin, Fintype.card_sigma, Fintype.card_prod, ← sq] at h
  exact h.symm

end FrobeniusYoung

/-! ### Section 8: Concrete non-degenerate witnesses -/

section Witnesses

/-- Non-symmetric `2 × 2` nonnegative integer matrix witnessing nontrivial RSK bumping and
transpose symmetry. -/
def rskWitnessMatrix : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of ![![1, 2], ![1, 0]]

private theorem rsk_witness_compute :
    TauCeti.robinsonSchenstedKnuth (matrixEquivSortedBiword 2 2 rskWitnessMatrix).1 =
      ([[(0 : Fin 2), 0, 1], [1]], [[(0 : Fin 2), 0, 0], [1]]) := by
  have hbw : (matrixEquivSortedBiword 2 2 rskWitnessMatrix).1 =
      ((([] ++ [(0, 0)]) ++ [(0, 1)]) ++ [(0, 1)]) ++ [(1, 0)] := by decide
  have h1 : (TauCeti.rowBump (1 : Fin 2) [0]).2 = none := by simp [TauCeti.rowBump_nil]
  have h2 : (TauCeti.rowBump (1 : Fin 2) [0, 1]).2 = none := by simp [TauCeti.rowBump_nil]
  have h3 : (TauCeti.rowBump (0 : Fin 2) [0, 1, 1]).2 = some 1 := by simp
  rw [hbw]
  simp only [TauCeti.robinsonSchenstedKnuth_append_singleton, TauCeti.robinsonSchenstedKnuth_nil,
    TauCeti.rowInsert_nil, TauCeti.rowInsertIndex_nil, TauCeti.appendToRow_nil]
  rw [TauCeti.rowInsert_cons_of_eq_none [] h1, TauCeti.rowInsertIndex_cons_of_eq_none [] h1]
  simp only [TauCeti.rowBump_cons, TauCeti.rowBump_nil, TauCeti.appendToRow_zero_cons,
    Fin.isValue, show ¬ ((1 : Fin 2) < 0) by decide, ↓reduceIte, List.cons_append, List.nil_append]
  rw [TauCeti.rowInsert_cons_of_eq_none [] h2, TauCeti.rowInsertIndex_cons_of_eq_none [] h2]
  simp only [TauCeti.rowBump_cons, TauCeti.rowBump_nil, TauCeti.appendToRow_zero_cons,
    Fin.isValue, show ¬ ((1 : Fin 2) < 0) by decide, show ¬ ((1 : Fin 2) < 1) by decide,
    ↓reduceIte, List.cons_append, List.nil_append]
  rw [TauCeti.rowInsert_cons_of_eq_some [] h3, TauCeti.rowInsertIndex_cons_of_eq_some [] h3,
    TauCeti.rowInsert_nil, TauCeti.rowInsertIndex_nil, TauCeti.appendToRow_succ_cons,
    TauCeti.appendToRow_nil]; simp

/-- Non-degenerate RSK witness: for `A = Matrix.of ![![1, 2], ![1, 0]]`, the insertion and
recording tableaux `P` and `Q` are distinct (with row lists `[[0, 0, 1], [1]]` and
`[[0, 0, 0], [1]]`), and RSK maps `Aᵀ` to `(Q, P)`. -/
theorem rskBijection_witness_transpose :
    (rskBijection 2 2 rskWitnessMatrix).2.1.toRows = [[0, 0, 1], [1]] ∧
      (rskBijection 2 2 rskWitnessMatrix).2.2.toRows = [[0, 0, 0], [1]] ∧
      (rskBijection 2 2 rskWitnessMatrix).2.1 ≠ (rskBijection 2 2 rskWitnessMatrix).2.2 ∧
      rskBijection 2 2 rskWitnessMatrix.transpose =
        ⟨(rskBijection 2 2 rskWitnessMatrix).1,
          (rskBijection 2 2 rskWitnessMatrix).2.2,
          (rskBijection 2 2 rskWitnessMatrix).2.1⟩ := by
  refine ⟨?_, ?_, fun h ↦ ?_, rskBijection_transpose 2 2 rskWitnessMatrix⟩
  · dsimp only [rskBijection, Equiv.trans_apply]
    rw [toRows_rskBiwordBijection_fst, rsk_witness_compute]
  · dsimp only [rskBijection, Equiv.trans_apply]
    rw [toRows_rskBiwordBijection_snd, rsk_witness_compute]
  · have hw := congrArg (fun T : SemistandardTableau _ (Fin 2) ↦ T.weight 0) h
    rw [weight_rskBijection_fst, weight_rskBijection_snd] at hw
    simp [rskWitnessMatrix, Fin.sum_univ_two] at hw

private theorem card_standardTableau_staircaseTwoOne :
    Fintype.card (StandardTableau staircaseTwoOne) = 2 := by
  have hm00 : (0, 0) ∈ staircaseTwoOne := (mem_staircaseTwoOne_iff _).mpr (Or.inl rfl)
  have hm01 : (0, 1) ∈ staircaseTwoOne := (mem_staircaseTwoOne_iff _).mpr (Or.inr (Or.inl rfl))
  have hm10 : (1, 0) ∈ staircaseTwoOne := (mem_staircaseTwoOne_iff _).mpr (Or.inr (Or.inr rfl))
  let c00 : staircaseTwoOne.cells := ⟨(0, 0), hm00⟩
  let c01 : staircaseTwoOne.cells := ⟨(0, 1), hm01⟩
  let c10 : staircaseTwoOne.cells := ⟨(1, 0), hm10⟩
  have hcard : staircaseTwoOne.card = 3 := card_staircaseTwoOne
  have hinj : Function.Injective (fun T : StandardTableau staircaseTwoOne ↦ (T c01 : ℕ) == 1) := by
    intro T U h
    have hval : ∀ S : StandardTableau staircaseTwoOne, (S c00 : ℕ) = 0 ∧
        (((S c01 : ℕ) = 1 ∧ (S c10 : ℕ) = 2) ∨ ((S c01 : ℕ) = 2 ∧ (S c10 : ℕ) = 1)) := fun S ↦ by
      have h01 : (S c00 : ℕ) < (S c01 : ℕ) := S.row_strict (by omega) hm01
      have h10 : (S c00 : ℕ) < (S c10 : ℕ) := S.col_strict (by omega) hm10
      have hne : (S c01 : ℕ) ≠ (S c10 : ℕ) := fun heq ↦ by
        have := S.bijective.1 (Fin.ext heq); simp [c01, c10] at this
      have := (S c00).isLt; have := (S c01).isLt; have := (S c10).isLt; omega
    obtain ⟨hT0, hT12⟩ := hval T; obtain ⟨hU0, hU12⟩ := hval U; ext ⟨c, hc⟩
    rcases (mem_staircaseTwoOne_iff c).mp hc with rfl | rfl | rfl
    · exact hT0.trans hU0.symm
    · rcases hT12 with ⟨hT1, _⟩ | ⟨hT1, _⟩ <;> rcases hU12 with ⟨hU1, _⟩ | ⟨hU1, _⟩ <;>
        simp [c01, hT1, hU1] at h ⊢
    · rcases hT12 with ⟨hT1, hT2⟩ | ⟨hT1, hT2⟩ <;> rcases hU12 with ⟨hU1, hU2⟩ | ⟨hU1, hU2⟩ <;>
        simp [c01, hT1, hU1] at h <;> exact hT2.trans hU2.symm
  exact le_antisymm (by simpa using Fintype.card_le_of_injective _ hinj)
    (Fintype.one_lt_card_iff_nontrivial.mpr standardTableau_staircaseTwoOne_nontrivial.1)

/-- Explicit Frobenius–Young sum-of-squares check for `n = 3`:
`∑ μ : Partition 3, (f^μ)^2 = 3! = 6`, with `f^{(2, 1)} = 2` witnessing `1^2 + 2^2 + 1^2 = 6`. -/
theorem sum_sq_card_standardTableau_three :
    (∑ μ : (3 : ℕ).Partition,
      Fintype.card (StandardTableau (YoungDiagram.ofPartition μ)) ^ 2) = 6 ∧
      Fintype.card (StandardTableau staircaseTwoOne) = 2 :=
  ⟨by simpa [Nat.factorial] using sum_sq_card_standardTableau 3,
    card_standardTableau_staircaseTwoOne⟩

end Witnesses

end YoungDiagram
