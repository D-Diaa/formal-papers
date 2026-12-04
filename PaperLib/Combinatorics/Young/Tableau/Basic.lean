module

public import PaperLib.Combinatorics.Young.DominanceKostka
public import PaperLib.Combinatorics.Young.TableauReading
public import Mathlib.Data.Fintype.Pi
public import TauCeti.Combinatorics.Young.Schensted.Shape
public import TauCeti.Combinatorics.Young.StandardTableau.Basic

import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.List.OfFn
import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Semistandard and Standard Young Tableaux over Ordered Alphabets

This module builds directly on Mathlib's `YoungDiagram` and `PaperLib.Combinatorics.Young`
foundations to formalize universe-polymorphic semistandard Young tableaux over arbitrary linearly
ordered alphabets, standard Young tableaux, tableau weights, Kostka counts, row reading words,
canonical row-list equivalences, and transpose conjugation.

## Main declarations

- `YoungDiagram.SemistandardTableau`: semistandard Young tableaux of shape `μ` with entries in a
  linearly ordered alphabet `α`, weakly increasing along rows and strictly increasing down columns,
  together with `FunLike`, `@[ext]`, `DecidableEq`, `Fintype`, and order-embedding functoriality
  `YoungDiagram.SemistandardTableau.mapOrderEmb`.
- `YoungDiagram.SemistandardTableau.equivNat`, `YoungDiagram.SemistandardTableau.equivBoundedSSYT`:
  canonical equivalences bridging `SemistandardTableau μ ℕ` to Mathlib's
  `SemistandardYoungTableau μ` and `SemistandardTableau μ (Fin n)` to `TauCeti.BoundedSSYT n μ`.
- `YoungDiagram.SemistandardTableau.toRows`, `YoungDiagram.SemistandardTableau.ofRows`,
  `YoungDiagram.SemistandardTableau.rowsEquiv`, `YoungDiagram.SemistandardTableau.sigmaRowsEquiv`:
  canonical bijections between semistandard tableaux and row lists satisfying `List.IsTableauRows`.
- `YoungDiagram.SemistandardTableau.weight`: finitely supported letter-multiplicity function
  `α →₀ ℕ`, with `weight_apply`, `sum_weight`, and `content_equivNat`.
- `YoungDiagram.SemistandardTableau.rowWord`: bottom-to-top, left-to-right reading word, with
  `length_rowWord`, `count_rowWord`, `rowWord_injective`, and `robinsonSchensted_rowWord`.
- `YoungDiagram.kostkaCount`: Kostka number counting `SemistandardTableau μ ℕ` of content
  `ν.rowLen`, with `kostkaCount_eq_diagramKostkaNumber`, `kostkaCount_self`,
  `kostkaCount_eq_zero_of_not_dominates`, and `kostkaCount_pos_iff_dominates`.
- `YoungDiagram.StandardTableau`: bijective fillings of `μ.cells` by `Fin μ.card` strictly
  increasing along rows and columns, with `toSemistandard`, `equivTauCeti`, `Fintype`,
  `transpose`, `transposeEquiv`, and `card_transpose`.
- `YoungDiagram.staircaseTwoOne`, `YoungDiagram.standardTableau_staircaseTwoOne_nontrivial`,
  `YoungDiagram.kostkaCount_staircaseTwoOne_witnesses`: concrete non-degenerate witnesses on the
  shape `(2, 1)`.
-/

public section

universe u v

namespace YoungDiagram

private theorem eq_of_rowLens_eq {μ ν : YoungDiagram} (h : μ.rowLens = ν.rowLens) : μ = ν :=
  YoungDiagram.rowLen_injective <| funext fun i ↦ by
    rw [← YoungDiagram.getD_rowLens, ← YoungDiagram.getD_rowLens, h]

/-! ### Semistandard Young tableaux over arbitrary linearly ordered alphabets -/

/-- A **semistandard Young tableau** of shape `μ` over a linearly ordered alphabet `α` is a filling
of the cells `μ.cells` by elements of `α` that is weakly increasing left-to-right along every row
and strictly increasing top-to-bottom down every column. -/
structure SemistandardTableau (μ : YoungDiagram) (α : Type u) [LinearOrder α] where
  /-- Entry assigned to each cell `c ∈ μ.cells`. -/
  entry : μ.cells → α
  /-- Entries are weakly increasing left-to-right along each row. -/
  row_weak' : ∀ {i j₁ j₂ : ℕ} (h : j₁ < j₂) (hcell : (i, j₂) ∈ μ),
    entry ⟨(i, j₁), μ.up_left_mem le_rfl h.le hcell⟩ ≤ entry ⟨(i, j₂), hcell⟩
  /-- Entries are strictly increasing top-to-bottom down each column. -/
  col_strict' : ∀ {i₁ i₂ j : ℕ} (h : i₁ < i₂) (hcell : (i₂, j) ∈ μ),
    entry ⟨(i₁, j), μ.up_left_mem h.le le_rfl hcell⟩ < entry ⟨(i₂, j), hcell⟩

namespace SemistandardTableau

section Basic

variable {μ : YoungDiagram} {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]

/-- Coercion from `SemistandardTableau μ α` to functions `μ.cells → α`. -/
instance instFunLike : FunLike (SemistandardTableau μ α) μ.cells α where
  coe := SemistandardTableau.entry
  coe_injective T U h := by
    cases T
    cases U
    congr

/-- Extensionality for semistandard tableaux on their cells. -/
@[ext]
theorem ext {T U : SemistandardTableau μ α} (h : ∀ c : μ.cells, T c = U c) : T = U :=
  DFunLike.ext T U h

@[simp]
theorem entry_eq_coe (T : SemistandardTableau μ α) (c : μ.cells) : T.entry c = T c := by
  rfl

/-- Entries of a semistandard tableau increase weakly left-to-right along each row. -/
theorem row_weak (T : SemistandardTableau μ α) {i j₁ j₂ : ℕ} (h : j₁ < j₂) (hcell : (i, j₂) ∈ μ) :
    T ⟨(i, j₁), μ.up_left_mem le_rfl h.le hcell⟩ ≤ T ⟨(i, j₂), hcell⟩ :=
  T.row_weak' h hcell

/-- Entries of a semistandard tableau increase weakly for `j₁ ≤ j₂` along each row. -/
theorem row_weak_of_le (T : SemistandardTableau μ α) {i j₁ j₂ : ℕ} (h : j₁ ≤ j₂)
    (hcell : (i, j₂) ∈ μ) :
    T ⟨(i, j₁), μ.up_left_mem le_rfl h hcell⟩ ≤ T ⟨(i, j₂), hcell⟩ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact T.row_weak hlt hcell

/-- Entries of a semistandard tableau increase strictly top-to-bottom down each column. -/
theorem col_strict (T : SemistandardTableau μ α) {i₁ i₂ j : ℕ} (h : i₁ < i₂)
    (hcell : (i₂, j) ∈ μ) :
    T ⟨(i₁, j), μ.up_left_mem h.le le_rfl hcell⟩ < T ⟨(i₂, j), hcell⟩ :=
  T.col_strict' h hcell

/-- Entries of a semistandard tableau increase weakly for `i₁ ≤ i₂` down each column. -/
theorem col_weak (T : SemistandardTableau μ α) {i₁ i₂ j : ℕ} (h : i₁ ≤ i₂) (hcell : (i₂, j) ∈ μ) :
    T ⟨(i₁, j), μ.up_left_mem h le_rfl hcell⟩ ≤ T ⟨(i₂, j), hcell⟩ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (T.col_strict hlt hcell).le

/-- Monotonicity of entries in both coordinates simultaneously. -/
theorem entry_le_of_le (T : SemistandardTableau μ α) {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂)
    (hj : j₁ ≤ j₂) (hcell : (i₂, j₂) ∈ μ) :
    T ⟨(i₁, j₁), μ.up_left_mem hi hj hcell⟩ ≤ T ⟨(i₂, j₂), hcell⟩ :=
  (T.row_weak_of_le hj (μ.up_left_mem hi le_rfl hcell)).trans (T.col_weak hi hcell)

/-- Decidable equality on `SemistandardTableau μ α`. -/
instance instDecidableEq : DecidableEq (SemistandardTableau μ α) :=
  fun T U ↦ decidable_of_iff (∀ c : μ.cells, T c = U c)
    ⟨fun h ↦ ext h, fun h c ↦ congrArg (fun S : SemistandardTableau μ α ↦ S c) h⟩

/-- `Fintype` instance on `SemistandardTableau μ α` when `α` is finite. -/
instance instFintype [Fintype α] : Fintype (SemistandardTableau μ α) :=
  let P : (μ.cells → α) → Prop := fun f ↦
    (∀ c₁ c₂ : μ.cells, c₁.1.1 = c₂.1.1 → c₁.1.2 < c₂.1.2 → f c₁ ≤ f c₂) ∧
    (∀ c₁ c₂ : μ.cells, c₁.1.1 < c₂.1.1 → c₁.1.2 = c₂.1.2 → f c₁ < f c₂)
  Fintype.ofEquiv {f : μ.cells → α // P f}
    { toFun := fun f ↦
        { entry := f.1
          row_weak' := fun h hcell ↦ f.2.1 _ _ rfl h
          col_strict' := fun h hcell ↦ f.2.2 _ _ h rfl }
      invFun := fun T ↦
        ⟨T,
          ⟨fun c₁ c₂ hi hj ↦ by
            rcases c₁ with ⟨⟨i₁, j₁⟩, h₁⟩
            rcases c₂ with ⟨⟨i₂, j₂⟩, h₂⟩
            dsimp only at hi hj
            subst hi
            exact T.row_weak hj h₂,
           fun c₁ c₂ hi hj ↦ by
            rcases c₁ with ⟨⟨i₁, j₁⟩, h₁⟩
            rcases c₂ with ⟨⟨i₂, j₂⟩, h₂⟩
            dsimp only at hi hj
            subst hj
            exact T.col_strict hi h₂⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ ext fun _ ↦ rfl }

/-- Map entries of a semistandard tableau along a strictly order-preserving embedding. -/
def mapOrderEmb (e : α ↪o β) (T : SemistandardTableau μ α) : SemistandardTableau μ β where
  entry c := e (T c)
  row_weak' h hcell := e.monotone (T.row_weak h hcell)
  col_strict' h hcell := e.strictMono (T.col_strict h hcell)

@[simp, grind =]
theorem mapOrderEmb_apply (e : α ↪o β) (T : SemistandardTableau μ α) (c : μ.cells) :
    T.mapOrderEmb e c = e (T c) := by
  rfl

end Basic

/-- The unique semistandard tableau of empty shape `⊥`. -/
def ofBot (α : Type u) [LinearOrder α] : SemistandardTableau ⊥ α where
  entry c := nomatch c.2
  row_weak' _ hcell := nomatch hcell
  col_strict' _ hcell := nomatch hcell

instance instUniqueBot {α : Type u} [LinearOrder α] : Unique (SemistandardTableau ⊥ α) where
  default := ofBot α
  uniq _ := ext fun c ↦ nomatch c.2

/-- The **highest-weight** semistandard tableau of shape `μ` over `ℕ`, placing `i` in every cell
of row `i`. -/
def highestWeight (μ : YoungDiagram) : SemistandardTableau μ ℕ where
  entry c := c.1.1
  row_weak' _ _ := le_rfl
  col_strict' h _ := h

@[simp, grind =]
theorem highestWeight_apply (μ : YoungDiagram) (c : μ.cells) :
    highestWeight μ c = c.1.1 := by
  rfl

instance instInhabitedNat (μ : YoungDiagram) : Inhabited (SemistandardTableau μ ℕ) :=
  ⟨highestWeight μ⟩

/-- The **highest-weight** semistandard tableau of shape `μ` over `Fin n` when `μ.colLen 0 ≤ n`. -/
def highestWeightFin {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    SemistandardTableau μ (Fin n) where
  entry c := ⟨c.1.1, (YoungDiagram.lt_colLen_zero_of_mem c.2).trans_le hμ⟩
  row_weak' _ _ := le_rfl
  col_strict' h _ := h

@[simp, grind =]
theorem highestWeightFin_apply {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (c : μ.cells) :
    (highestWeightFin hμ c : ℕ) = c.1.1 := by
  rfl

/-! ### Canonical bridges to Mathlib `SemistandardYoungTableau` and `TauCeti.BoundedSSYT` -/

section Bridges

/-- Canonical equivalence between `SemistandardTableau μ ℕ` and Mathlib's
`SemistandardYoungTableau μ`. -/
def equivNat (μ : YoungDiagram) : SemistandardTableau μ ℕ ≃ SemistandardYoungTableau μ where
  toFun T :=
    { entry := fun i j ↦ if h : (i, j) ∈ μ then T ⟨(i, j), h⟩ else 0
      row_weak' := fun {i j₁ j₂} hj hcell ↦ by
        rw [dite_eq_left (μ.up_left_mem le_rfl hj.le hcell), dite_eq_left hcell]
        exact T.row_weak hj hcell
      col_strict' := fun {i₁ i₂ j} hi hcell ↦ by
        rw [dite_eq_left (μ.up_left_mem hi.le le_rfl hcell), dite_eq_left hcell]
        exact T.col_strict hi hcell
      zeros' := fun hnot ↦ dite_eq_right hnot }
  invFun T :=
    { entry := fun c ↦ T c.1.1 c.1.2
      row_weak' := fun hj hcell ↦ T.row_weak hj hcell
      col_strict' := fun hi hcell ↦ T.col_strict hi hcell }
  left_inv T := ext fun ⟨⟨i, j⟩, h⟩ ↦ dite_eq_left h
  right_inv T := SemistandardYoungTableau.ext fun i j ↦ by
    change (if h : (i, j) ∈ μ then T i j else 0) = T i j
    by_cases h : (i, j) ∈ μ
    · exact dite_eq_left h
    · rw [dite_eq_right h, T.zeros h]

@[simp, grind =]
theorem equivNat_apply (μ : YoungDiagram) (T : SemistandardTableau μ ℕ) (i j : ℕ) :
    equivNat μ T i j = if h : (i, j) ∈ μ then T ⟨(i, j), h⟩ else 0 := by
  rfl

@[simp, grind =]
theorem equivNat_symm_apply (μ : YoungDiagram) (T : SemistandardYoungTableau μ) (c : μ.cells) :
    (equivNat μ).symm T c = T c.1.1 c.1.2 := by
  rfl

/-- Canonical equivalence between `SemistandardTableau μ (Fin n)` and `TauCeti.BoundedSSYT n μ`. -/
def equivBoundedSSYT (n : ℕ) (μ : YoungDiagram) :
    SemistandardTableau μ (Fin n) ≃ TauCeti.BoundedSSYT n μ where
  toFun T :=
    ⟨{ entry := fun i j ↦ if h : (i, j) ∈ μ then (T ⟨(i, j), h⟩ : ℕ) else 0
       row_weak' := fun {i j₁ j₂} hj hcell ↦ by
         rw [dite_eq_left (μ.up_left_mem le_rfl hj.le hcell), dite_eq_left hcell]
         exact T.row_weak hj hcell
       col_strict' := fun {i₁ i₂ j} hi hcell ↦ by
         rw [dite_eq_left (μ.up_left_mem hi.le le_rfl hcell), dite_eq_left hcell]
         exact T.col_strict hi hcell
       zeros' := fun hnot ↦ dite_eq_right hnot },
      fun i j h ↦ by
        change (if h' : (i, j) ∈ μ then (T ⟨(i, j), h'⟩ : ℕ) else 0) < n
        rw [dite_eq_left h]
        exact (T ⟨(i, j), h⟩).isLt⟩
  invFun T :=
    { entry := fun c ↦ ⟨T.1 c.1.1 c.1.2, T.2 c.1.1 c.1.2 c.2⟩
      row_weak' := fun hj hcell ↦ T.1.row_weak hj hcell
      col_strict' := fun hi hcell ↦ T.1.col_strict hi hcell }
  left_inv T := ext fun ⟨⟨i, j⟩, h⟩ ↦ Fin.ext (dite_eq_left h)
  right_inv T := Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ by
    change (if h : (i, j) ∈ μ then T.1 i j else 0) = T.1 i j
    by_cases h : (i, j) ∈ μ
    · exact dite_eq_left h
    · rw [dite_eq_right h, T.1.zeros h])

@[simp, grind =]
theorem equivBoundedSSYT_apply (n : ℕ) (μ : YoungDiagram) (T : SemistandardTableau μ (Fin n))
    (i j : ℕ) :
    (equivBoundedSSYT n μ T).1 i j = if h : (i, j) ∈ μ then (T ⟨(i, j), h⟩ : ℕ) else 0 := by
  rfl

@[simp, grind =]
theorem equivBoundedSSYT_symm_apply (n : ℕ) (μ : YoungDiagram) (T : TauCeti.BoundedSSYT n μ)
    (c : μ.cells) :
    ((equivBoundedSSYT n μ).symm T c : ℕ) = T.1 c.1.1 c.1.2 := by
  rfl

end Bridges

/-! ### Row-list representation and canonical equivalences -/

section Rows

variable {μ : YoungDiagram} {α : Type u} [LinearOrder α]

/-- List of nonempty rows of a semistandard tableau, ordered from top row `0` down to
`μ.colLen 0 - 1`. -/
def toRows (T : SemistandardTableau μ α) : List (List α) :=
  List.ofFn fun i : Fin (μ.colLen 0) ↦
    List.ofFn fun j : Fin (μ.rowLen i) ↦
      T ⟨(i, j), YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt⟩

/-- Explicit `List.ofFn` formula for `toRows`. -/
theorem toRows_def (T : SemistandardTableau μ α) :
    T.toRows = List.ofFn fun i : Fin (μ.colLen 0) ↦
      List.ofFn fun j : Fin (μ.rowLen i) ↦
        T ⟨(i, j), YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt⟩ := by
  rfl

@[simp, grind =]
theorem length_toRows (T : SemistandardTableau μ α) : T.toRows.length = μ.colLen 0 := by
  simp [toRows]

@[simp, grind =]
theorem map_length_toRows (T : SemistandardTableau μ α) : T.toRows.map List.length = μ.rowLens := by
  apply List.ext_getElem
  · simp [YoungDiagram.length_rowLens]
  · intro i h₁ h₂
    simp [toRows, YoungDiagram.get_rowLens]

/-- Explicit `i`-th row of `T.toRows`. -/
theorem getElem_toRows (T : SemistandardTableau μ α) (i : ℕ) (hi : i < T.toRows.length) :
    T.toRows[i] = List.ofFn fun j : Fin (μ.rowLen i) ↦
      T ⟨(i, j), YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt⟩ := by
  simp [toRows]

@[simp, grind =]
theorem length_getD_toRows (T : SemistandardTableau μ α) (i : ℕ) :
    (T.toRows[i]?.getD []).length = μ.rowLen i := by
  rw [← List.getD_eq_getElem?_getD]
  by_cases hi : i < μ.colLen 0
  · have hi' : i < T.toRows.length := by simpa using hi
    rw [List.getD_eq_getElem _ _ hi', getElem_toRows]
    simp
  · have hi' : T.toRows.length ≤ i := by simpa using Nat.le_of_not_lt hi
    rw [List.getD_eq_default _ _ hi',
      YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.le_of_not_lt hi)]
    rfl

/-- Entry lookup in `T.toRows` recovers `T c`. -/
theorem getElem?_getD_toRows (T : SemistandardTableau μ α) (c : μ.cells) :
    (T.toRows.getD c.1.1 [])[c.1.2]? = some (T c) := by
  have hi : c.1.1 < T.toRows.length := by
    rw [length_toRows]
    exact YoungDiagram.lt_colLen_zero_of_mem c.2
  have hj : c.1.2 < μ.rowLen c.1.1 := YoungDiagram.mem_iff_lt_rowLen.mp c.2
  rw [List.getD_eq_getElem _ _ hi, getElem_toRows]
  simp [hj]

/-- The row list of any semistandard tableau satisfies `List.IsTableauRows`. -/
theorem isTableauRows_toRows (T : SemistandardTableau μ α) : T.toRows.IsTableauRows where
  nil_notMem h := by
    rw [toRows, List.mem_ofFn] at h
    obtain ⟨i, hi⟩ := h
    have hlen : (List.ofFn fun j : Fin (μ.rowLen i) ↦
        T ⟨(i, j), YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt⟩).length = 0 := by
      rw [hi]; rfl
    rw [List.length_ofFn] at hlen
    have hpos : 0 < μ.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)
    omega
  sortedLE row hrow := by
    rw [toRows, List.mem_ofFn] at hrow
    obtain ⟨i, rfl⟩ := hrow
    rw [List.sortedLE_iff_pairwise, List.pairwise_iff_getElem]
    intro j₁ j₂ h₁ h₂ hj
    simp only [List.getElem_ofFn]
    exact T.row_weak hj (YoungDiagram.mem_iff_lt_rowLen.mpr (by simpa using h₂))
  isChain := by
    rw [List.isChain_iff_getElem]
    intro i hi
    refine ⟨?_, ?_⟩
    · simp only [toRows, List.getElem_ofFn, List.length_ofFn]
      exact μ.rowLen_anti i (i + 1) (Nat.le_succ i)
    · intro j hu hl
      simp only [toRows, List.getElem_ofFn, List.length_ofFn] at hu hl ⊢
      exact T.col_strict (Nat.lt_succ_self i) (YoungDiagram.mem_iff_lt_rowLen.mpr hl)

/-- The shape of `T.toRows` equals `μ`. -/
@[simp, grind =]
theorem tableauShape_toRows (T : SemistandardTableau μ α) :
    T.toRows.tableauShape T.isTableauRows_toRows = μ :=
  eq_of_rowLens_eq (by rw [List.rowLens_tableauShape, map_length_toRows])

/-- Injectivity of `toRows` on tableaux of a fixed shape. -/
theorem toRows_injective : Function.Injective (toRows (μ := μ) (α := α)) := by
  intro T U h
  ext c
  have h1 := getElem?_getD_toRows T c
  have h2 := getElem?_getD_toRows U c
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

private theorem rowLen_tableauShape {rows : List (List α)} (hrows : rows.IsTableauRows) (i : ℕ) :
    (rows.tableauShape hrows).rowLen i = (rows.getD i []).length := by
  rw [← YoungDiagram.getD_rowLens, List.rowLens_tableauShape]
  by_cases hi : i < rows.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getD_eq_getElem _ _ hi]
  · have hge : rows.length ≤ i := Nat.le_of_not_lt hi
    rw [List.getD_eq_default _ _ (by simpa using hge), List.getD_eq_default _ _ hge]
    rfl

/-- Construct a `SemistandardTableau` from a valid row list `rows : List (List α)` on its induced
shape `rows.tableauShape hrows`. -/
def ofRows {rows : List (List α)} (hrows : rows.IsTableauRows) :
    SemistandardTableau (rows.tableauShape hrows) α where
  entry c :=
    (rows.getD c.1.1 [])[c.1.2]'(by
      rw [← rowLen_tableauShape hrows]
      exact YoungDiagram.mem_iff_lt_rowLen.mp c.2)
  row_weak' {i j₁ j₂} hj hcell := by
    have h2 : j₂ < (rows.getD i []).length := by
      rw [← rowLen_tableauShape hrows]
      exact YoungDiagram.mem_iff_lt_rowLen.mp hcell
    have hi : i < rows.length := by
      by_contra hnot
      rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hnot)] at h2
      simp at h2
    have hsort : (rows.getD i []).SortedLE := by
      rw [List.getD_eq_getElem _ _ hi]
      exact hrows.sortedLE _ (List.getElem_mem hi)
    exact (List.pairwise_iff_getElem.mp (List.sortedLE_iff_pairwise.mp hsort))
      j₁ j₂ (hj.trans h2) h2 hj
  col_strict' {i₁ i₂ j} hi hcell := by
    have hstep : ∀ k : ℕ, (h1 : j < (rows.getD k []).length) →
        (h2 : j < (rows.getD (k + 1) []).length) →
        (rows.getD k [])[j]'h1 < (rows.getD (k + 1) [])[j]'h2 :=
      fun k h1 h2 ↦ (hrows.isRowAbove_getD k).getElem_lt j h1 h2
    have hj_i2 : j < (rows.getD i₂ []).length := by
      rw [← rowLen_tableauShape hrows]
      exact YoungDiagram.mem_iff_lt_rowLen.mp hcell
    have hj_i1 : j < (rows.getD i₁ []).length := by
      rw [← rowLen_tableauShape hrows]
      exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.up_left_mem _ hi.le le_rfl hcell)
    have hrec : ∀ d : ℕ, (hd : j < (rows.getD (i₁ + (d + 1)) []).length) →
        (h0 : j < (rows.getD i₁ []).length) →
        (rows.getD i₁ [])[j]'h0 < (rows.getD (i₁ + (d + 1)) [])[j]'hd := by
      intro d
      induction d with
      | zero => exact fun hd h0 ↦ hstep i₁ h0 hd
      | succ d ih =>
        intro hd h0
        have hmid : j < (rows.getD (i₁ + (d + 1)) []).length :=
          lt_of_lt_of_le hd (hrows.length_getD_succ_le (i₁ + (d + 1)))
        exact (ih hmid h0).trans (hstep (i₁ + (d + 1)) hmid hd)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi
    exact hrec d hj_i2 hj_i1

/-- `toRows` recovers the original row list from `ofRows`. -/
@[simp, grind =]
theorem toRows_ofRows {rows : List (List α)} (hrows : rows.IsTableauRows) :
    (ofRows hrows).toRows = rows := by
  have hcol : (rows.tableauShape hrows).colLen 0 = rows.length := by
    have hlen := congrArg List.length (List.rowLens_tableauShape rows hrows)
    rw [YoungDiagram.length_rowLens, List.length_map] at hlen
    exact hlen
  apply List.ext_getElem
  · rw [length_toRows, hcol]
  · intro i h₁ h₂
    rw [getElem_toRows]
    apply List.ext_getElem
    · rw [List.length_ofFn, rowLen_tableauShape hrows, List.getD_eq_getElem _ _ h₂]
    · intro j hj₁ hj₂
      rw [List.getElem_ofFn]
      change (rows.getD i [])[j]'(by
        rw [List.getD_eq_getElem _ _ h₂]; exact hj₂) = rows[i][j]
      have hd : rows.getD i [] = rows[i] := List.getD_eq_getElem _ _ h₂
      grind

/-- Construct a `SemistandardTableau μ α` from a row list `rows` whose row lengths match
`μ.rowLens`. -/
def ofRowsShape {rows : List (List α)} (hrows : rows.IsTableauRows)
    (hshape : rows.map List.length = μ.rowLens) : SemistandardTableau μ α :=
  eq_of_rowLens_eq ((List.rowLens_tableauShape rows hrows).trans hshape) ▸ ofRows hrows

@[simp, grind =]
theorem toRows_ofRowsShape {rows : List (List α)} (hrows : rows.IsTableauRows)
    (hshape : rows.map List.length = μ.rowLens) :
    (ofRowsShape hrows hshape).toRows = rows := by
  have heq : rows.tableauShape hrows = μ :=
    eq_of_rowLens_eq ((List.rowLens_tableauShape rows hrows).trans hshape)
  unfold ofRowsShape
  cases heq
  exact toRows_ofRows hrows

@[simp, grind =]
theorem ofRowsShape_toRows (T : SemistandardTableau μ α) :
    ofRowsShape T.isTableauRows_toRows T.map_length_toRows = T :=
  toRows_injective (toRows_ofRowsShape _ _)

end Rows

/-- Canonical equivalence between semistandard tableaux of fixed shape `μ` and valid row lists of
shape `μ.rowLens`. -/
def rowsEquiv (μ : YoungDiagram) (α : Type u) [LinearOrder α] :
    SemistandardTableau μ α ≃
      {rows : List (List α) // rows.IsTableauRows ∧ rows.map List.length = μ.rowLens} where
  toFun T := ⟨T.toRows, T.isTableauRows_toRows, T.map_length_toRows⟩
  invFun r := ofRowsShape r.2.1 r.2.2
  left_inv T := ofRowsShape_toRows T
  right_inv r := Subtype.ext (toRows_ofRowsShape r.2.1 r.2.2)

@[simp, grind =]
theorem rowsEquiv_apply_coe {μ : YoungDiagram} {α : Type u} [LinearOrder α]
    (T : SemistandardTableau μ α) :
    (rowsEquiv μ α T : List (List α)) = T.toRows := by
  rfl

/-- Canonical equivalence between all semistandard tableaux over `α` (paired with their shape)
and all row lists satisfying `List.IsTableauRows`. -/
def sigmaRowsEquiv (α : Type u) [LinearOrder α] :
    (Σ μ : YoungDiagram, SemistandardTableau μ α) ≃
      {rows : List (List α) // rows.IsTableauRows} where
  toFun p := ⟨p.2.toRows, p.2.isTableauRows_toRows⟩
  invFun r := ⟨r.1.tableauShape r.2, ofRows r.2⟩
  left_inv p := by
    rcases p with ⟨μ, T⟩
    have hshape : T.toRows.tableauShape T.isTableauRows_toRows = μ := T.tableauShape_toRows
    have hrow : ofRowsShape T.isTableauRows_toRows T.map_length_toRows = T :=
      ofRowsShape_toRows T
    unfold ofRowsShape at hrow
    refine Sigma.ext hshape ?_
    exact (eqRec_heq_iff (h := hshape)).mp (by rw [hrow])
  right_inv r := Subtype.ext (toRows_ofRows r.2)

@[simp, grind =]
theorem sigmaRowsEquiv_apply_coe {α : Type u} [LinearOrder α]
    (p : Σ μ : YoungDiagram, SemistandardTableau μ α) :
    (sigmaRowsEquiv α p : List (List α)) = p.2.toRows := by
  rfl

@[simp, grind =]
theorem sigmaRowsEquiv_symm_fst {α : Type u} [LinearOrder α]
    (r : {rows : List (List α) // rows.IsTableauRows}) :
    ((sigmaRowsEquiv α).symm r).1 = r.1.tableauShape r.2 := by
  rfl

/-! ### Weight (content) and row reading word -/

section WeightAndReading

variable {μ : YoungDiagram} {α : Type u} [LinearOrder α]

/-- The **weight** (or content) of a semistandard tableau `T : SemistandardTableau μ α`, recording
the multiplicity of each letter `a : α` in `T`. -/
noncomputable def weight (T : SemistandardTableau μ α) : α →₀ ℕ := by
  classical
  exact Finsupp.onFinset (Finset.univ.image fun c : μ.cells ↦ T c)
    (fun a ↦ (Finset.univ.filter fun c : μ.cells ↦ T c = a).card)
    (fun a ha ↦ by
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ha)
      rw [Finset.mem_filter] at hc
      exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc.2⟩)

/-- Defining formula for `SemistandardTableau.weight`. -/
theorem weight_apply (T : SemistandardTableau μ α) (a : α) :
    T.weight a = (Finset.univ.filter fun c : μ.cells ↦ T c = a).card := by
  classical
  simp [weight]

/-- Support of `T.weight` equals the image of `T` on `μ.cells`. -/
theorem support_weight (T : SemistandardTableau μ α) :
    T.weight.support = Finset.univ.image (fun c : μ.cells ↦ T c) := by
  classical
  ext a
  simp only [Finsupp.mem_support_iff, weight_apply, Finset.card_ne_zero, Finset.filter_nonempty_iff,
    Finset.mem_univ, true_and, Finset.mem_image]

/-- The sum of all weight multiplicities equals the number of boxes `μ.card`. -/
@[simp, grind =]
theorem sum_weight (T : SemistandardTableau μ α) :
    T.weight.sum (fun _ k ↦ k) = μ.card := by
  classical
  rw [Finsupp.sum, support_weight]
  simp_rw [weight_apply]
  have h := Finset.card_eq_sum_card_image (fun c : μ.cells ↦ T c) (Finset.univ : Finset μ.cells)
  simpa [Fintype.card_coe] using h.symm

/-- Weight compatibility with `equivNat` and `SemistandardYoungTableau.content`. -/
@[simp, grind =]
theorem content_equivNat (T : SemistandardTableau μ ℕ) :
    SemistandardYoungTableau.content (equivNat μ T) = T.weight := by
  ext a
  rw [SemistandardYoungTableau.content_apply, weight_apply]
  refine Finset.card_bij (fun c hc ↦ (⟨c, (Finset.mem_filter.mp hc).1⟩ : μ.cells)) ?_ ?_ ?_
  · intro c hc
    obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [equivNat_apply, dite_eq_left ((YoungDiagram.mem_cells c).mp hmem)] using heq
  · intro c₁ _ c₂ _ h
    exact congrArg Subtype.val h
  · intro c hc
    obtain ⟨_, heq⟩ := Finset.mem_filter.mp hc
    refine ⟨c.1, Finset.mem_filter.mpr ⟨c.2, ?_⟩, rfl⟩
    simpa [equivNat_apply, dite_eq_left ((YoungDiagram.mem_cells c.1).mp c.2)] using heq

/-- Weight of the highest-weight tableau over `ℕ` equals the row-length function `μ.rowLen`. -/
@[simp, grind =]
theorem weight_highestWeight (μ : YoungDiagram) :
    ⇑(highestWeight μ).weight = μ.rowLen := by
  have heq : equivNat μ (highestWeight μ) = SemistandardYoungTableau.highestWeight μ := by
    ext i j
    simp [equivNat_apply, SemistandardYoungTableau.highestWeight_apply]
  rw [← content_equivNat, heq]
  exact SemistandardYoungTableau.content_highestWeight μ

/-- Weight of `mapOrderEmb e T` pushes forward along `e`. -/
theorem weight_mapOrderEmb_apply {β : Type v} [LinearOrder β] (e : α ↪o β)
    (T : SemistandardTableau μ α) (a : α) :
    (T.mapOrderEmb e).weight (e a) = T.weight a := by
  simp only [weight_apply, mapOrderEmb_apply, e.injective.eq_iff]

/-- The **row reading word** of a semistandard tableau `T`, reading rows from bottom to top and
left to right within each row. -/
def rowWord (T : SemistandardTableau μ α) : List α :=
  T.toRows.rowReading

/-- Defining formula for `SemistandardTableau.rowWord`. -/
theorem rowWord_def (T : SemistandardTableau μ α) :
    T.rowWord = T.toRows.rowReading := by
  rfl

private theorem count_flatten_toRows (T : SemistandardTableau μ α) (a : α) :
    T.toRows.flatten.count a = T.weight a := by
  classical
  rw [weight_apply, toRows, List.count_flatten, List.map_ofFn, List.sum_ofFn]
  have h2 : ∀ i : Fin (μ.colLen 0),
      (List.ofFn fun j : Fin (μ.rowLen i) ↦
        T ⟨(i, j), YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt⟩).count a =
      ((Finset.range (μ.rowLen i)).filter fun j ↦
        if h : (i.1, j) ∈ μ then T ⟨(i.1, j), h⟩ = a else False).card := by
    intro i
    rw [List.count_ofFn]
    refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_range.mpr j.isLt, ?_⟩
      rw [dite_eq_left (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt)]
      exact hj.2
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨⟨j, hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hmem : (i.1, j) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hj.1
      simpa [dite_eq_left hmem] using hj.2
  simp_rw [Function.comp_apply, h2]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦
    ((Finset.range (μ.rowLen i)).filter fun j ↦
      if h : (i, j) ∈ μ then T ⟨(i, j), h⟩ = a else False).card) (μ.colLen 0)]
  rw [← YoungDiagram.card_filter_cells μ
    (fun p : ℕ × ℕ ↦ if h : p ∈ μ then T ⟨p, h⟩ = a else False) le_rfl]
  refine Finset.card_bij (fun c hc ↦ ⟨c, (Finset.mem_filter.mp hc).1⟩) ?_ ?_ ?_
  · intro c hc
    obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hc
    rw [dite_eq_left ((YoungDiagram.mem_cells c).mp hmem)] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  · intro c₁ _ c₂ _ h
    exact congrArg Subtype.val h
  · intro c hc
    obtain ⟨_, hp⟩ := Finset.mem_filter.mp hc
    refine ⟨c.1, Finset.mem_filter.mpr ⟨c.2, ?_⟩, rfl⟩
    rw [dite_eq_left ((YoungDiagram.mem_cells c.1).mp c.2)]
    exact hp

/-- Letter multiplicity in `T.rowWord` equals `T.weight`. -/
@[simp, grind =]
theorem count_rowWord (T : SemistandardTableau μ α) (a : α) :
    T.rowWord.count a = T.weight a := by
  rw [rowWord_def, (List.rowReading_perm_flatten T.toRows).count_eq, count_flatten_toRows]

/-- The length of `T.rowWord` equals `μ.card`. -/
@[simp, grind =]
theorem length_rowWord (T : SemistandardTableau μ α) :
    T.rowWord.length = μ.card := by
  have h1 : T.rowWord.length = T.toRows.flatten.length :=
    (List.rowReading_perm_flatten T.toRows).length_eq
  have h2 : T.toRows.flatten.length = (T.toRows.tableauShape T.isTableauRows_toRows).card :=
    (List.card_tableauShape T.toRows T.isTableauRows_toRows).symm
  rw [h1, h2, tableauShape_toRows]

/-- The row reading word uniquely determines a semistandard tableau of fixed shape `μ`. -/
theorem rowWord_injective : Function.Injective (rowWord (μ := μ) (α := α)) := by
  intro T U h
  exact toRows_injective ((T.isTableauRows_toRows.rowReading_eq_iff U.isTableauRows_toRows).mp h)

/-- Schensted insertion of `T.rowWord` recovers `T.toRows`. -/
@[simp, grind =]
theorem robinsonSchensted_rowWord (T : SemistandardTableau μ α) :
    (TauCeti.robinsonSchensted T.rowWord).1 = T.toRows :=
  T.isTableauRows_toRows.robinsonSchensted_rowReading

/-- `Fintype` instance on semistandard tableaux of shape `μ` over `ℕ` with prescribed content. -/
noncomputable instance instFintypeWeightEq (μ : YoungDiagram) (w : ℕ → ℕ) :
    Fintype {T : SemistandardTableau μ ℕ // ⇑T.weight = w} := by
  have _ : Finite {T : SemistandardTableau μ ℕ // ⇑T.weight = w} :=
    Finite.of_equiv {T : SemistandardYoungTableau μ // ⇑(SemistandardYoungTableau.content T) = w}
      { toFun := fun T ↦ ⟨(equivNat μ).symm T.1, by
          have h := content_equivNat ((equivNat μ).symm T.1)
          rw [(equivNat μ).apply_symm_apply] at h
          rw [← h]; exact T.2⟩
        invFun := fun T ↦ ⟨equivNat μ T.1, by rw [content_equivNat]; exact T.2⟩
        left_inv := fun T ↦ Subtype.ext ((equivNat μ).apply_symm_apply T.1)
        right_inv := fun T ↦ Subtype.ext ((equivNat μ).symm_apply_apply T.1) }
  exact Fintype.ofFinite _

end WeightAndReading

end SemistandardTableau

/-! ### Kostka numbers and dominance characterization -/

section Kostka

/-- The **Kostka number** `kostkaCount μ ν` counting semistandard Young tableaux of shape `μ`
over `ℕ` whose weight equals the row-length profile `ν.rowLen`. -/
noncomputable def kostkaCount (μ ν : YoungDiagram) : ℕ :=
  Nat.card {T : SemistandardTableau μ ℕ // ⇑T.weight = ν.rowLen}

/-- Defining formula for `YoungDiagram.kostkaCount`. -/
theorem kostkaCount_def (μ ν : YoungDiagram) :
    kostkaCount μ ν = Nat.card {T : SemistandardTableau μ ℕ // ⇑T.weight = ν.rowLen} := by
  rfl

/-- Bridge equating `YoungDiagram.kostkaCount μ ν` with `TauCeti.diagramKostkaNumber μ ν.rowLen`. -/
theorem kostkaCount_eq_diagramKostkaNumber (μ ν : YoungDiagram) :
    kostkaCount μ ν = TauCeti.diagramKostkaNumber μ ν.rowLen := by
  rw [kostkaCount_def, TauCeti.diagramKostkaNumber_def]
  refine Nat.card_congr
    { toFun := fun T ↦ ⟨SemistandardTableau.equivNat μ T.1, by
        rw [SemistandardTableau.content_equivNat]; exact T.2⟩
      invFun := fun T ↦ ⟨(SemistandardTableau.equivNat μ).symm T.1, by
        have h := SemistandardTableau.content_equivNat ((SemistandardTableau.equivNat μ).symm T.1)
        rw [(SemistandardTableau.equivNat μ).apply_symm_apply] at h
        rw [← h]; exact T.2⟩
      left_inv := fun T ↦ Subtype.ext ((SemistandardTableau.equivNat μ).symm_apply_apply T.1)
      right_inv := fun T ↦ Subtype.ext ((SemistandardTableau.equivNat μ).apply_symm_apply T.1) }

/-- Bridge equating `kostkaCount` on partitions with `TauCeti.kostkaNumber`. -/
theorem kostkaCount_ofPartition {n : ℕ} (μ ν : n.Partition) :
    kostkaCount (ofPartition μ) (ofPartition ν) = TauCeti.kostkaNumber μ ν := by
  rw [kostkaCount_eq_diagramKostkaNumber, TauCeti.kostkaNumber_def]

/-- `kostkaCount μ ν` equals the `Fintype.card` of semistandard tableaux of shape `μ` and weight
`ν.rowLen`. -/
theorem kostkaCount_eq_card (μ ν : YoungDiagram) :
    kostkaCount μ ν = Fintype.card {T : SemistandardTableau μ ℕ // ⇑T.weight = ν.rowLen} := by
  rw [kostkaCount_def, Nat.card_eq_fintype_card]

/-- Diagonal Kostka number: `kostkaCount μ μ = 1`. -/
@[simp, grind =]
theorem kostkaCount_self (μ : YoungDiagram) : kostkaCount μ μ = 1 := by
  rw [kostkaCount_eq_diagramKostkaNumber]
  exact TauCeti.diagramKostkaNumber_rowLen μ

/-- Triangularity of Kostka numbers: `kostkaCount μ ν = 0` whenever `μ` does not dominate `ν`. -/
theorem kostkaCount_eq_zero_of_not_dominates {μ ν : YoungDiagram} (h : ¬ μ.Dominates ν) :
    kostkaCount μ ν = 0 := by
  rw [kostkaCount_eq_diagramKostkaNumber]
  by_contra hne
  apply h
  rw [YoungDiagram.dominates_iff]
  intro k
  have hle := TauCeti.sum_le_sum_take_rowLens_of_diagramKostkaNumber_ne_zero hne k
  rwa [YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
    ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst] at hle

/-- Dominance positivity: for Young diagrams of equal cardinality, `0 < kostkaCount μ ν` if and
only if `μ.Dominates ν`. -/
theorem kostkaCount_pos_iff_dominates {μ ν : YoungDiagram} (hcard : μ.card = ν.card) :
    0 < kostkaCount μ ν ↔ μ.Dominates ν := by
  constructor
  · intro hpos
    by_contra hnd
    have h0 := kostkaCount_eq_zero_of_not_dominates hnd
    omega
  · intro hdom
    rw [kostkaCount_eq_diagramKostkaNumber]
    exact TauCeti.diagramKostkaNumber_pos_of_dominates hcard hdom

end Kostka

/-! ### Standard Young tableaux and transpose conjugation -/

/-- A **standard Young tableau** of shape `μ` is a bijective filling of `μ.cells` by `Fin μ.card`
whose entries increase strictly along every row and down every column. -/
structure StandardTableau (μ : YoungDiagram) where
  /-- Bijective filling of `μ.cells` by `Fin μ.card`. -/
  toEquiv : μ.cells ≃ Fin μ.card
  /-- Entries are strictly increasing left-to-right along each row. -/
  row_strict' : ∀ {i j₁ j₂ : ℕ} (h : j₁ < j₂) (hcell : (i, j₂) ∈ μ),
    toEquiv ⟨(i, j₁), μ.up_left_mem le_rfl h.le hcell⟩ < toEquiv ⟨(i, j₂), hcell⟩
  /-- Entries are strictly increasing top-to-bottom down each column. -/
  col_strict' : ∀ {i₁ i₂ j : ℕ} (h : i₁ < i₂) (hcell : (i₂, j) ∈ μ),
    toEquiv ⟨(i₁, j), μ.up_left_mem h.le le_rfl hcell⟩ < toEquiv ⟨(i₂, j), hcell⟩

namespace StandardTableau

section Basic

variable {μ : YoungDiagram}

/-- Coercion from `StandardTableau μ` to functions `μ.cells → Fin μ.card`. -/
instance instFunLike : FunLike (StandardTableau μ) μ.cells (Fin μ.card) where
  coe T := T.toEquiv
  coe_injective T U h := by
    cases T
    cases U
    congr
    exact Equiv.coe_fn_injective h

/-- Extensionality for standard tableaux on their cells. -/
@[ext]
theorem ext {T U : StandardTableau μ} (h : ∀ c : μ.cells, T c = U c) : T = U :=
  DFunLike.ext T U h

@[simp]
theorem toEquiv_apply (T : StandardTableau μ) (c : μ.cells) : T.toEquiv c = T c := by
  rfl

/-- Every standard tableau is a bijection `μ.cells → Fin μ.card`. -/
theorem bijective (T : StandardTableau μ) : Function.Bijective T :=
  T.toEquiv.bijective

/-- Entries increase strictly left-to-right along each row. -/
theorem row_strict (T : StandardTableau μ) {i j₁ j₂ : ℕ} (h : j₁ < j₂) (hcell : (i, j₂) ∈ μ) :
    T ⟨(i, j₁), μ.up_left_mem le_rfl h.le hcell⟩ < T ⟨(i, j₂), hcell⟩ :=
  T.row_strict' h hcell

/-- Entries increase strictly top-to-bottom down each column. -/
theorem col_strict (T : StandardTableau μ) {i₁ i₂ j : ℕ} (h : i₁ < i₂) (hcell : (i₂, j) ∈ μ) :
    T ⟨(i₁, j), μ.up_left_mem h.le le_rfl hcell⟩ < T ⟨(i₂, j), hcell⟩ :=
  T.col_strict' h hcell

/-- Forgetful embedding of a standard tableau into `SemistandardTableau μ (Fin μ.card)`. -/
def toSemistandard (T : StandardTableau μ) : SemistandardTableau μ (Fin μ.card) where
  entry c := T c
  row_weak' h hcell := (T.row_strict h hcell).le
  col_strict' h hcell := T.col_strict h hcell

@[simp, grind =]
theorem toSemistandard_apply (T : StandardTableau μ) (c : μ.cells) :
    T.toSemistandard c = T c := by
  rfl

/-- `toSemistandard` is injective. -/
theorem toSemistandard_injective : Function.Injective (toSemistandard (μ := μ)) :=
  fun _ _ h ↦ ext fun c ↦ congrArg (fun S : SemistandardTableau μ (Fin μ.card) ↦ S c) h

/-- Every letter in `Fin μ.card` has multiplicity `1` in a standard tableau. -/
@[simp, grind =]
theorem weight_toSemistandard (T : StandardTableau μ) (k : Fin μ.card) :
    T.toSemistandard.weight k = 1 := by
  rw [SemistandardTableau.weight_apply]
  have hset : (Finset.univ.filter fun c : μ.cells ↦ T.toSemistandard c = k) =
      {T.toEquiv.symm k} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, toSemistandard_apply,
      Finset.mem_singleton, ← toEquiv_apply]
    exact (T.toEquiv.eq_symm_apply).symm
  rw [hset, Finset.card_singleton]

/-- Canonical equivalence bridging `YoungDiagram.StandardTableau μ` and
`TauCeti.StandardYoungTableau μ`. -/
def equivTauCeti (μ : YoungDiagram) : StandardTableau μ ≃ TauCeti.StandardYoungTableau μ where
  toFun T :=
    { toTableau := T.toEquiv
      row_strict' := fun h hcell ↦ T.row_strict h hcell
      col_strict' := fun h hcell ↦ T.col_strict h hcell }
  invFun T :=
    { toEquiv := T.toTableau
      row_strict' := fun h hcell ↦ T.row_strict h hcell
      col_strict' := fun h hcell ↦ T.col_strict h hcell }
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := TauCeti.StandardYoungTableau.ext fun _ ↦ rfl

@[simp, grind =]
theorem equivTauCeti_apply (μ : YoungDiagram) (T : StandardTableau μ) (c : μ.cells) :
    equivTauCeti μ T c = T c := by
  rfl

@[simp, grind =]
theorem equivTauCeti_symm_apply (μ : YoungDiagram) (T : TauCeti.StandardYoungTableau μ)
    (c : μ.cells) :
    (equivTauCeti μ).symm T c = T c := by
  rfl

/-- Decidable equality on `StandardTableau μ`. -/
instance instDecidableEq : DecidableEq (StandardTableau μ) :=
  fun T U ↦ decidable_of_iff (∀ c : μ.cells, T c = U c)
    ⟨fun h ↦ ext h, fun h c ↦ congrArg (fun S : StandardTableau μ ↦ S c) h⟩

/-- `Fintype` instance on `StandardTableau μ` transferred from `TauCeti.StandardYoungTableau μ`. -/
noncomputable instance instFintype (μ : YoungDiagram) : Fintype (StandardTableau μ) :=
  Fintype.ofEquiv (TauCeti.StandardYoungTableau μ) (equivTauCeti μ).symm

/-- Number of standard tableaux of shape `μ` agrees with `TauCeti.standardCount μ`. -/
theorem card_eq_standardCount (μ : YoungDiagram) :
    Fintype.card (StandardTableau μ) = TauCeti.standardCount μ := by
  rw [TauCeti.standardCount_def]
  exact Fintype.card_congr (equivTauCeti μ)

/-- Transpose conjugation of a standard Young tableau, sending `(i, j) ∈ μ.transpose` to the entry
at `(j, i) ∈ μ`. -/
def transpose (T : StandardTableau μ) : StandardTableau μ.transpose where
  toEquiv := (μ.transposeCellsEquiv.trans T.toEquiv).trans
    (finCongr (YoungDiagram.card_transpose μ).symm)
  row_strict' {i j₁ j₂} hj hcell := by
    simp only [Equiv.trans_apply, finCongr_apply, Fin.lt_def, Fin.val_cast,
      YoungDiagram.transposeCellsEquiv_apply, Prod.swap_prod_mk]
    exact T.col_strict hj (YoungDiagram.mem_transpose.mp hcell)
  col_strict' {i₁ i₂ j} hi hcell := by
    simp only [Equiv.trans_apply, finCongr_apply, Fin.lt_def, Fin.val_cast,
      YoungDiagram.transposeCellsEquiv_apply, Prod.swap_prod_mk]
    exact T.row_strict hi (YoungDiagram.mem_transpose.mp hcell)

@[simp, grind =]
theorem transpose_apply_val (T : StandardTableau μ) (c : μ.transpose.cells) :
    (T.transpose c : ℕ) = (T ⟨c.1.swap, YoungDiagram.mem_transpose.mp c.2⟩ : ℕ) := by
  rw [← toEquiv_apply]
  change (((μ.transposeCellsEquiv.trans T.toEquiv).trans
    (finCongr (YoungDiagram.card_transpose μ).symm)) c : ℕ) = _
  simp [YoungDiagram.transposeCellsEquiv_apply]

/-- Canonical transpose involution equivalence `StandardTableau μ ≃ StandardTableau μ.transpose`. -/
def transposeEquiv (μ : YoungDiagram) : StandardTableau μ ≃ StandardTableau μ.transpose where
  toFun := transpose
  invFun T :=
    { toEquiv := (μ.transposeCellsEquiv.symm.trans T.toEquiv).trans
        (finCongr (YoungDiagram.card_transpose μ))
      row_strict' := fun {i j₁ j₂} hj hcell ↦ by
        simp only [Equiv.trans_apply, finCongr_apply, Fin.lt_def, Fin.val_cast,
          YoungDiagram.transposeCellsEquiv_symm_apply, Prod.swap_prod_mk]
        exact T.col_strict hj (YoungDiagram.mem_transpose.mpr hcell)
      col_strict' := fun {i₁ i₂ j} hi hcell ↦ by
        simp only [Equiv.trans_apply, finCongr_apply, Fin.lt_def, Fin.val_cast,
          YoungDiagram.transposeCellsEquiv_symm_apply, Prod.swap_prod_mk]
        exact T.row_strict hi (YoungDiagram.mem_transpose.mpr hcell) }
  left_inv T := ext fun c ↦ Fin.ext (by
    rw [← toEquiv_apply]
    change (((μ.transposeCellsEquiv.symm.trans (T.transpose).toEquiv).trans
      (finCongr (YoungDiagram.card_transpose μ))) c : ℕ) = (T c : ℕ)
    simp [transpose, YoungDiagram.transposeCellsEquiv_apply,
      YoungDiagram.transposeCellsEquiv_symm_apply])
  right_inv T := ext fun c ↦ Fin.ext (by
    rw [← toEquiv_apply]
    change (((μ.transposeCellsEquiv.trans ((μ.transposeCellsEquiv.symm.trans T.toEquiv).trans
      (finCongr (YoungDiagram.card_transpose μ)))).trans
      (finCongr (YoungDiagram.card_transpose μ).symm)) c : ℕ) = (T c : ℕ)
    simp [YoungDiagram.transposeCellsEquiv_apply, YoungDiagram.transposeCellsEquiv_symm_apply])

@[simp, grind =]
theorem transposeEquiv_apply (T : StandardTableau μ) : transposeEquiv μ T = T.transpose := by
  rfl

/-- Transpose preserves the number of standard Young tableaux. -/
theorem card_transpose (μ : YoungDiagram) :
    Fintype.card (StandardTableau μ.transpose) = Fintype.card (StandardTableau μ) :=
  (Fintype.card_congr (transposeEquiv μ)).symm

end Basic

end StandardTableau

/-! ### Non-degenerate concrete witnesses on shape `(2, 1)` -/

section Witnesses

/-- The self-conjugate staircase Young diagram `(2, 1)` of size `3`. -/
def staircaseTwoOne : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![2, 1] (by decide)

theorem rowLen_staircaseTwoOne_zero : staircaseTwoOne.rowLen 0 = 2 := by
  simpa [staircaseTwoOne] using YoungDiagram.rowLen_ofRowLensFin ![2, 1] (by decide) 0

theorem rowLen_staircaseTwoOne_one : staircaseTwoOne.rowLen 1 = 1 := by
  simpa [staircaseTwoOne] using YoungDiagram.rowLen_ofRowLensFin ![2, 1] (by decide) 1

theorem rowLen_staircaseTwoOne_add_two (i : ℕ) : staircaseTwoOne.rowLen (i + 2) = 0 := by
  rw [staircaseTwoOne, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega : 2 ≤ i + 2)]

theorem card_staircaseTwoOne : staircaseTwoOne.card = 3 := by
  rw [staircaseTwoOne, YoungDiagram.card_ofRowLensFin]
  simp [Fin.sum_univ_two]

theorem mem_staircaseTwoOne_iff (c : ℕ × ℕ) :
    c ∈ staircaseTwoOne ↔ c = (0, 0) ∨ c = (0, 1) ∨ c = (1, 0) := by
  rcases c with ⟨i, j⟩
  rw [YoungDiagram.mem_iff_lt_rowLen]
  rcases i with _ | _ | i
  · rw [rowLen_staircaseTwoOne_zero]
    constructor
    · intro hj; interval_cases j <;> simp
    · rintro (h | h | h) <;> simp_all
  · rw [rowLen_staircaseTwoOne_one]
    constructor
    · intro hj; interval_cases j; simp
    · rintro (h | h | h) <;> simp_all
  · rw [rowLen_staircaseTwoOne_add_two]
    simp

private def sytTwoOneA : StandardTableau staircaseTwoOne where
  toEquiv :=
    { toFun := fun c ↦
        if c.1 = (0, 0) then ⟨0, by rw [card_staircaseTwoOne]; omega⟩
        else if c.1 = (0, 1) then ⟨1, by rw [card_staircaseTwoOne]; omega⟩
        else ⟨2, by rw [card_staircaseTwoOne]; omega⟩
      invFun := fun k ↦
        if k.1 = 0 then ⟨(0, 0), (mem_staircaseTwoOne_iff _).mpr (Or.inl rfl)⟩
        else if k.1 = 1 then ⟨(0, 1), (mem_staircaseTwoOne_iff _).mpr (Or.inr (Or.inl rfl))⟩
        else ⟨(1, 0), (mem_staircaseTwoOne_iff _).mpr (Or.inr (Or.inr rfl))⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        rcases (mem_staircaseTwoOne_iff c).mp hc with rfl | rfl | rfl <;> rfl
      right_inv := fun ⟨k, hk⟩ ↦ by
        rw [card_staircaseTwoOne] at hk
        interval_cases k <;> rfl }
  row_strict' {i j₁ j₂} hj hcell := by
    rcases (mem_staircaseTwoOne_iff _).mp hcell with h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have hj1 : j₁ = 0 := by omega
      subst hj1
      change (0 : ℕ) < 1
      omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
  col_strict' {i₁ i₂ j} hi hcell := by
    rcases (mem_staircaseTwoOne_iff _).mp hcell with h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have hi1 : i₁ = 0 := by omega
      subst hi1
      change (0 : ℕ) < 2
      omega

private def sytTwoOneB : StandardTableau staircaseTwoOne where
  toEquiv :=
    { toFun := fun c ↦
        if c.1 = (0, 0) then ⟨0, by rw [card_staircaseTwoOne]; omega⟩
        else if c.1 = (0, 1) then ⟨2, by rw [card_staircaseTwoOne]; omega⟩
        else ⟨1, by rw [card_staircaseTwoOne]; omega⟩
      invFun := fun k ↦
        if k.1 = 0 then ⟨(0, 0), (mem_staircaseTwoOne_iff _).mpr (Or.inl rfl)⟩
        else if k.1 = 1 then ⟨(1, 0), (mem_staircaseTwoOne_iff _).mpr (Or.inr (Or.inr rfl))⟩
        else ⟨(0, 1), (mem_staircaseTwoOne_iff _).mpr (Or.inr (Or.inl rfl))⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        rcases (mem_staircaseTwoOne_iff c).mp hc with rfl | rfl | rfl <;> rfl
      right_inv := fun ⟨k, hk⟩ ↦ by
        rw [card_staircaseTwoOne] at hk
        interval_cases k <;> rfl }
  row_strict' {i j₁ j₂} hj hcell := by
    rcases (mem_staircaseTwoOne_iff _).mp hcell with h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have hj1 : j₁ = 0 := by omega
      subst hj1
      change (0 : ℕ) < 2
      omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
  col_strict' {i₁ i₂ j} hi hcell := by
    rcases (mem_staircaseTwoOne_iff _).mp hcell with h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have hi1 : i₁ = 0 := by omega
      subst hi1
      change (0 : ℕ) < 1
      omega

/-- Non-vacuity witness: `StandardTableau staircaseTwoOne` is nontrivial, and the two distinct
standard tableaux of shape `(2, 1)` have distinct row reading words. -/
theorem standardTableau_staircaseTwoOne_nontrivial :
    Nontrivial (StandardTableau staircaseTwoOne) ∧
      ∃ T₁ T₂ : StandardTableau staircaseTwoOne,
        T₁ ≠ T₂ ∧ T₁.toSemistandard.rowWord ≠ T₂.toSemistandard.rowWord := by
  have hne : sytTwoOneA ≠ sytTwoOneB := by
    intro h
    have hval := congrArg (fun T : StandardTableau staircaseTwoOne ↦
      (T ⟨(0, 1), (mem_staircaseTwoOne_iff _).mpr (Or.inr (Or.inl rfl))⟩ : ℕ)) h
    change (1 : ℕ) = 2 at hval
    omega
  exact ⟨⟨⟨sytTwoOneA, sytTwoOneB, hne⟩⟩, sytTwoOneA, sytTwoOneB, hne,
    fun hw ↦ hne (StandardTableau.toSemistandard_injective
      (SemistandardTableau.rowWord_injective hw))⟩

/-- Concrete Kostka-number witnesses on diagrams of size `3`: diagonal value `1`, strict dominance
positivity for `(2, 1) ▷ (1, 1, 1)`, and vanishing when dominance fails for `(1, 1, 1) ⋫ (2, 1)`. -/
theorem kostkaCount_staircaseTwoOne_witnesses :
    kostkaCount staircaseTwoOne staircaseTwoOne = 1 ∧
      0 < kostkaCount staircaseTwoOne (YoungDiagram.ofRowLensFin ![1, 1, 1] (by decide)) ∧
      kostkaCount (YoungDiagram.ofRowLensFin ![1, 1, 1] (by decide)) staircaseTwoOne = 0 := by
  set colThree := YoungDiagram.ofRowLensFin ![1, 1, 1] (by decide)
  have hcard : staircaseTwoOne.card = colThree.card := by
    rw [card_staircaseTwoOne, YoungDiagram.card_ofRowLensFin]
    simp [Fin.sum_univ_three]
  have hdom : staircaseTwoOne.Dominates colThree := by
    rw [YoungDiagram.dominates_iff]
    intro k
    have hc0 : colThree.rowLen 0 = 1 :=
      YoungDiagram.rowLen_ofRowLensFin ![1, 1, 1] (by decide) 0
    have hc1 : colThree.rowLen 1 = 1 :=
      YoungDiagram.rowLen_ofRowLensFin ![1, 1, 1] (by decide) 1
    have hc2 : colThree.rowLen 2 = 1 :=
      YoungDiagram.rowLen_ofRowLensFin ![1, 1, 1] (by decide) 2
    rcases k with _ | _ | _ | k
    · simp
    · simp [rowLen_staircaseTwoOne_zero, hc0]
    · simp [Finset.sum_range_succ, rowLen_staircaseTwoOne_zero, rowLen_staircaseTwoOne_one,
        hc0, hc1]
    · have hcol1 : staircaseTwoOne.colLen 0 ≤ k + 3 :=
        (YoungDiagram.colLen_zero_ofRowLensFin_le ![2, 1] (by decide)).trans (by omega)
      have hcol2 : colThree.colLen 0 ≤ k + 3 :=
        (YoungDiagram.colLen_zero_ofRowLensFin_le ![1, 1, 1] (by decide)).trans (by omega)
      rw [← YoungDiagram.card_eq_sum_range_rowLen _ hcol1,
        ← YoungDiagram.card_eq_sum_range_rowLen _ hcol2, hcard]
  have hnd : ¬ colThree.Dominates staircaseTwoOne := by
    intro h
    have h1 := YoungDiagram.dominates_iff.mp h 1
    have hc0 : colThree.rowLen 0 = 1 :=
      YoungDiagram.rowLen_ofRowLensFin ![1, 1, 1] (by decide) 0
    simp [rowLen_staircaseTwoOne_zero, hc0] at h1
  exact ⟨kostkaCount_self staircaseTwoOne,
    (kostkaCount_pos_iff_dominates hcard).mpr hdom,
    kostkaCount_eq_zero_of_not_dominates hnd⟩

end Witnesses

end YoungDiagram
