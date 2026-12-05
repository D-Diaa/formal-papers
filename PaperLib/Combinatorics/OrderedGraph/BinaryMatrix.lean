module

public import PaperLib.Combinatorics.OrderedGraph.ExtremalRamsey
public import Mathlib.Data.Matrix.Basic

/-!
# Binary Matrices and Ordered Bipartite Graph Equivalence

Binary ($0$–$1$) matrix containment, Hamming weight, single-entry augmentation, saturation
predicates, greedy extension, extremal binary matrix saturation functions, and the order-isomorphic
and saturation-preserving bridge to ordered bipartite simple graphs on
`SimpleGraph.orderedBipartiteCompleteGraph`.

## Main declarations

- `Matrix.BinaryMatrix.instBooleanAlgebraBool`, `Matrix.BinaryMatrix.bot_apply_bool`,
  `Matrix.le_iff_bool`: scoped pointwise Boolean lattice structure on `Matrix R C Bool`
  (`false < true`).
- `Matrix.BinaryMatrixCopy`, `Matrix.HasBinarySubmatrix`, `Matrix.BinaryMatrixFree`:
  order-preserving row/column submatrix embeddings (`1`-entries preserved), containment, and
  avoidance, with reflexivity, transitivity, order-isomorphism invariance, and transpose symmetry.
- `Matrix.binaryWeight`, `Matrix.setTrue`: Hamming weight and single-entry `true` augmentation
  `A[r, c ↦ 1]`.
- `Matrix.IsBinarySaturated`, `Matrix.exists_isBinarySaturated_ge`: binary matrix saturation
  and greedy extension for finite preordered index types.
- `Matrix.binaryMatrixSatSet`, `Matrix.binaryMatrixSat`, `Matrix.squareBinaryMatrixSat`,
  `Matrix.balancedBinaryMatrixSat`: binary matrix saturation number `sat₀₁(m, n, P)`, square
  function `sat₀₁(n, P)`, and balanced bipartite function `sat_bip(n, P)`, with attainment,
  trivial `m * n` upper bound, zero-pattern criterion, reindexing invariance, and transpose
  symmetry.
- `SimpleGraph.orderedBipartiteGraph`, `SimpleGraph.orderedBipartiteGraphOrderIso`,
  `SimpleGraph.OrderedBipartiteCopy`, `SimpleGraph.IsOrderedBipartiteContained`,
  `SimpleGraph.OrderedBipartiteFree`, `SimpleGraph.IsOrderedBipartiteSaturated`,
  `SimpleGraph.hasBinarySubmatrix_iff_isOrderedBipartiteContained`,
  `SimpleGraph.isBinarySaturated_iff_isOrderedBipartiteSaturated`,
  `SimpleGraph.orderedBipartiteSatSet`, `SimpleGraph.orderedBipartiteSat`,
  `SimpleGraph.squareOrderedBipartiteSat`, `SimpleGraph.balancedOrderedBipartiteSat`,
  `SimpleGraph.orderedBipartiteSat_eq_binaryMatrixSat`: order isomorphism between
  `Matrix (Fin m) (Fin n) Bool` and spanning subgraphs of `orderedBipartiteCompleteGraph m n`,
  lifting binary matrix containment and saturation identically to ordered bipartite graphs.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Matrix

/-! ### 1. Binary matrix containment, saturation, and greedy extension -/

section BoolOrder

variable {R C : Type*}

namespace BinaryMatrix

/-- Pointwise Boolean algebra structure on `Matrix R C Bool` (with `false < true`, `⊥` all-`false`,
and `⊤` all-`true`), scoped to `Matrix.BinaryMatrix`. -/
scoped instance instBooleanAlgebraBool : BooleanAlgebra (Matrix R C Bool) :=
  inferInstanceAs (BooleanAlgebra (R → C → Bool))

/-- Every entry of the all-`false` matrix `⊥` is `false`. -/
theorem bot_apply_bool (i : R) (j : C) :
    (⊥ : Matrix R C Bool) i j = false := rfl

attribute [scoped simp] bot_apply_bool

end BinaryMatrix

end BoolOrder

open scoped Matrix.BinaryMatrix

/-- Pointwise order `A ≤ B` on Boolean matrices holds iff `B` has `true` wherever `A` does. -/
theorem le_iff_bool {R C : Type*} {A B : Matrix R C Bool} :
    A ≤ B ↔ ∀ i j, A i j = true → B i j = true := by
  refine ⟨fun h i j hij ↦ ?_, fun h i j ↦ ?_⟩
  · have hij' : A i j ≤ B i j := h i j
    rw [hij] at hij'
    exact top_unique hij'
  · cases hA : A i j
    · exact Bool.false_le _
    · rw [h i j hA]

section BinaryMatrixCopy

variable {R C R' C' R'' C'' : Type*} [Preorder R] [Preorder C] [Preorder R'] [Preorder C']
  [Preorder R''] [Preorder C'']

/-- A binary (`0`–`1`) matrix copy of `P` in `A`: strictly monotone row and column embeddings
preserving `true` (`1`) entries. -/
@[ext] structure BinaryMatrixCopy (P : Matrix R C Bool) (A : Matrix R' C' Bool) where
  /-- Strictly monotone row map. -/
  rowMap : R → R'
  /-- Strictly monotone column map. -/
  colMap : C → C'
  /-- Strict monotonicity of `rowMap`. -/
  strictMono_row : StrictMono rowMap
  /-- Strict monotonicity of `colMap`. -/
  strictMono_col : StrictMono colMap
  /-- Preservation of `true` entries. -/
  map_true : ∀ ⦃i j⦄, P i j = true → A (rowMap i) (colMap j) = true

namespace BinaryMatrixCopy

/-- The identity binary matrix copy of `P` in itself. -/
@[refl] def id (P : Matrix R C Bool) : BinaryMatrixCopy P P :=
  ⟨_root_.id, _root_.id, strictMono_id, strictMono_id, fun _ _ h ↦ h⟩

@[simp] theorem id_rowMap (P : Matrix R C Bool) : (id P).rowMap = _root_.id := rfl

@[simp] theorem id_colMap (P : Matrix R C Bool) : (id P).colMap = _root_.id := rfl

/-- Composition of binary matrix copies. -/
def comp {P : Matrix R C Bool} {A : Matrix R' C' Bool} {B : Matrix R'' C'' Bool}
    (g : BinaryMatrixCopy A B) (f : BinaryMatrixCopy P A) : BinaryMatrixCopy P B :=
  ⟨g.rowMap ∘ f.rowMap, g.colMap ∘ f.colMap, g.strictMono_row.comp f.strictMono_row,
    g.strictMono_col.comp f.strictMono_col, fun _ _ h ↦ g.map_true (f.map_true h)⟩

@[simp] theorem comp_rowMap {P : Matrix R C Bool} {A : Matrix R' C' Bool} {B : Matrix R'' C'' Bool}
    (g : BinaryMatrixCopy A B) (f : BinaryMatrixCopy P A) :
    (g.comp f).rowMap = g.rowMap ∘ f.rowMap := rfl

@[simp] theorem comp_colMap {P : Matrix R C Bool} {A : Matrix R' C' Bool} {B : Matrix R'' C'' Bool}
    (g : BinaryMatrixCopy A B) (f : BinaryMatrixCopy P A) :
    (g.comp f).colMap = g.colMap ∘ f.colMap := rfl

/-- Transpose of a binary matrix copy, swapping row and column maps. -/
def transpose {P : Matrix R C Bool} {A : Matrix R' C' Bool} (f : BinaryMatrixCopy P A) :
    BinaryMatrixCopy P.transpose A.transpose :=
  ⟨f.colMap, f.rowMap, f.strictMono_col, f.strictMono_row, fun _ _ h ↦ f.map_true h⟩

@[simp] theorem transpose_rowMap {P : Matrix R C Bool} {A : Matrix R' C' Bool}
    (f : BinaryMatrixCopy P A) : f.transpose.rowMap = f.colMap := rfl

@[simp] theorem transpose_colMap {P : Matrix R C Bool} {A : Matrix R' C' Bool}
    (f : BinaryMatrixCopy P A) : f.transpose.colMap = f.rowMap := rfl

/-- Inclusion copy between pointwise-ordered Boolean matrices on the same index types. -/
def ofLE {A₁ A₂ : Matrix R C Bool} (h : A₁ ≤ A₂) : BinaryMatrixCopy A₁ A₂ :=
  ⟨_root_.id, _root_.id, strictMono_id, strictMono_id, fun i j hij ↦ le_iff_bool.mp h i j hij⟩

@[simp] theorem ofLE_rowMap {A₁ A₂ : Matrix R C Bool} (h : A₁ ≤ A₂) :
    (ofLE h).rowMap = _root_.id := rfl

@[simp] theorem ofLE_colMap {A₁ A₂ : Matrix R C Bool} (h : A₁ ≤ A₂) :
    (ofLE h).colMap = _root_.id := rfl

/-- Reindexing a matrix along row and column order isomorphisms yields a canonical copy. -/
def ofSubmatrixOrderIso (P : Matrix R C Bool) (eR : R' ≃o R) (eC : C' ≃o C) :
    BinaryMatrixCopy (P.submatrix eR eC) P :=
  ⟨eR, eC, eR.strictMono, eC.strictMono, fun _ _ h ↦ h⟩

@[simp] theorem ofSubmatrixOrderIso_rowMap (P : Matrix R C Bool) (eR : R' ≃o R) (eC : C' ≃o C) :
    (ofSubmatrixOrderIso P eR eC).rowMap = eR := rfl

@[simp] theorem ofSubmatrixOrderIso_colMap (P : Matrix R C Bool) (eR : R' ≃o R) (eC : C' ≃o C) :
    (ofSubmatrixOrderIso P eR eC).colMap = eC := rfl

end BinaryMatrixCopy

/-- `HasBinarySubmatrix P A` means `A` contains a binary matrix copy of `P`. -/
def HasBinarySubmatrix (P : Matrix R C Bool) (A : Matrix R' C' Bool) : Prop :=
  Nonempty (BinaryMatrixCopy P A)

/-- Definitional expansion of `Matrix.HasBinarySubmatrix`. -/
theorem hasBinarySubmatrix_def (P : Matrix R C Bool) (A : Matrix R' C' Bool) :
    HasBinarySubmatrix P A = Nonempty (BinaryMatrixCopy P A) := rfl

@[simp, grind =] theorem hasBinarySubmatrix_iff {P : Matrix R C Bool} {A : Matrix R' C' Bool} :
    HasBinarySubmatrix P A ↔ Nonempty (BinaryMatrixCopy P A) := Iff.rfl

/-- `BinaryMatrixFree P A` means `A` contains no binary matrix copy of `P`. -/
def BinaryMatrixFree (P : Matrix R C Bool) (A : Matrix R' C' Bool) : Prop :=
  ¬ HasBinarySubmatrix P A

/-- Definitional expansion of `Matrix.BinaryMatrixFree`. -/
theorem binaryMatrixFree_def (P : Matrix R C Bool) (A : Matrix R' C' Bool) :
    BinaryMatrixFree P A = ¬ HasBinarySubmatrix P A := rfl

@[simp, grind =] theorem binaryMatrixFree_iff {P : Matrix R C Bool} {A : Matrix R' C' Bool} :
    BinaryMatrixFree P A ↔ ¬ HasBinarySubmatrix P A := Iff.rfl

/-- Reflexivity of binary submatrix containment. -/
@[refl] protected theorem HasBinarySubmatrix.refl (P : Matrix R C Bool) : HasBinarySubmatrix P P :=
  ⟨BinaryMatrixCopy.id P⟩

/-- Transitivity of binary submatrix containment. -/
protected theorem HasBinarySubmatrix.trans {P : Matrix R C Bool} {A : Matrix R' C' Bool}
    {B : Matrix R'' C'' Bool} (h₁ : HasBinarySubmatrix P A) (h₂ : HasBinarySubmatrix A B) :
    HasBinarySubmatrix P B := let ⟨f⟩ := h₁; let ⟨g⟩ := h₂; ⟨g.comp f⟩

/-- Pointwise dominance `A₁ ≤ A₂` implies submatrix containment. -/
theorem HasBinarySubmatrix.of_le {A₁ A₂ : Matrix R C Bool} (h : A₁ ≤ A₂) :
    HasBinarySubmatrix A₁ A₂ := ⟨BinaryMatrixCopy.ofLE h⟩

/-- Monotonicity of binary submatrix containment under `A₁ ≤ A₂`. -/
theorem HasBinarySubmatrix.mono_right {P : Matrix R C Bool} {A₁ A₂ : Matrix R' C' Bool}
    (h : HasBinarySubmatrix P A₁) (hle : A₁ ≤ A₂) : HasBinarySubmatrix P A₂ := h.trans (.of_le hle)

/-- Anti-monotonicity of binary pattern avoidance under `A₁ ≤ A₂`. -/
theorem BinaryMatrixFree.mono {P : Matrix R C Bool} {A₁ A₂ : Matrix R' C' Bool}
    (h : BinaryMatrixFree P A₂) (hle : A₁ ≤ A₂) : BinaryMatrixFree P A₁ :=
  fun hc ↦ h (hc.mono_right hle)

/-- Transpose symmetry of `HasBinarySubmatrix`. -/
theorem hasBinarySubmatrix_transpose_iff {P : Matrix R C Bool} {A : Matrix R' C' Bool} :
    HasBinarySubmatrix P.transpose A.transpose ↔ HasBinarySubmatrix P A :=
  ⟨fun ⟨f⟩ ↦ ⟨f.transpose⟩, fun ⟨f⟩ ↦ ⟨f.transpose⟩⟩

/-- Transpose symmetry of `BinaryMatrixFree`. -/
theorem binaryMatrixFree_transpose_iff {P : Matrix R C Bool} {A : Matrix R' C' Bool} :
    BinaryMatrixFree P.transpose A.transpose ↔ BinaryMatrixFree P A :=
  hasBinarySubmatrix_transpose_iff.not

/-- Reindexing the pattern along row and column order isomorphisms preserves containment. -/
theorem hasBinarySubmatrix_submatrix_orderIso_left {P : Matrix R C Bool} {A : Matrix R' C' Bool}
    (eR : R'' ≃o R) (eC : C'' ≃o C) :
    HasBinarySubmatrix (P.submatrix eR eC) A ↔ HasBinarySubmatrix P A :=
  ⟨fun ⟨f⟩ ↦ ⟨f.rowMap ∘ eR.symm, f.colMap ∘ eC.symm,
      f.strictMono_row.comp eR.symm.strictMono, f.strictMono_col.comp eC.symm.strictMono,
      fun _ _ hij ↦ f.map_true (by simp [hij])⟩,
    fun ⟨f⟩ ↦ ⟨f.comp (BinaryMatrixCopy.ofSubmatrixOrderIso P eR eC)⟩⟩

/-- Reindexing the host along row and column order isomorphisms preserves containment. -/
theorem hasBinarySubmatrix_submatrix_orderIso_right {P : Matrix R C Bool} {A : Matrix R' C' Bool}
    (eR : R'' ≃o R') (eC : C'' ≃o C') :
    HasBinarySubmatrix P (A.submatrix eR eC) ↔ HasBinarySubmatrix P A :=
  ⟨fun ⟨f⟩ ↦ ⟨(BinaryMatrixCopy.ofSubmatrixOrderIso A eR eC).comp f⟩,
    fun ⟨f⟩ ↦ ⟨eR.symm ∘ f.rowMap, eC.symm ∘ f.colMap,
      eR.symm.strictMono.comp f.strictMono_row, eC.symm.strictMono.comp f.strictMono_col,
      fun _ _ hij ↦ by simp [f.map_true hij]⟩⟩

/-- If `P` has at least one `true` entry, the all-`false` matrix `⊥` is `P`-free. -/
theorem binaryMatrixFree_bot {P : Matrix R C Bool} (hP : ∃ i j, P i j = true) :
    BinaryMatrixFree P (⊥ : Matrix R' C' Bool) :=
  fun ⟨f⟩ ↦ let ⟨_, _, hij⟩ := hP; Bool.false_ne_true (f.map_true hij)

end BinaryMatrixCopy

section WeightAndSetTrue

variable {R C R' C' : Type*}

/-- The Hamming weight of a finite Boolean matrix: the number of `true` (`1`) entries. -/
def binaryWeight [Fintype R'] [Fintype C'] (A : Matrix R' C' Bool) : ℕ :=
  #(Finset.univ.filter fun p : R' × C' ↦ A p.1 p.2 = true)

/-- Definitional expansion of `Matrix.binaryWeight`. -/
theorem binaryWeight_def [Fintype R'] [Fintype C'] (A : Matrix R' C' Bool) :
    A.binaryWeight = #(Finset.univ.filter fun p : R' × C' ↦ A p.1 p.2 = true) := rfl

@[simp] theorem binaryWeight_bot [Fintype R'] [Fintype C'] :
    (⊥ : Matrix R' C' Bool).binaryWeight = 0 := by simp [binaryWeight]

/-- Total-entries upper bound `A.binaryWeight ≤ |R'| * |C'|`. -/
theorem binaryWeight_le_mul [Fintype R'] [Fintype C'] (A : Matrix R' C' Bool) :
    A.binaryWeight ≤ Fintype.card R' * Fintype.card C' :=
  (Finset.card_filter_le _ _).trans_eq (by simp [Finset.card_univ, Fintype.card_prod])

@[simp] theorem binaryWeight_transpose [Fintype R'] [Fintype C'] (A : Matrix R' C' Bool) :
    A.transpose.binaryWeight = A.binaryWeight := by
  rw [binaryWeight_def, binaryWeight_def]
  exact Finset.card_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    (fun p hp ↦ ⟨(p.2, p.1),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)

@[simp] theorem binaryWeight_submatrix_equiv [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    (A : Matrix R' C' Bool) (eR : R ≃ R') (eC : C ≃ C') :
    (A.submatrix eR eC).binaryWeight = A.binaryWeight := by
  rw [binaryWeight_def, binaryWeight_def]
  exact Finset.card_bij (fun p _ ↦ (eR p.1, eC p.2))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (eR.injective (Prod.mk.inj h).1) (eC.injective (Prod.mk.inj h).2))
    (fun p hp ↦ ⟨(eR.symm p.1, eC.symm p.2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hp).2⟩,
      by simp⟩)

/-- Row-sum decomposition of `Matrix.binaryWeight`. -/
theorem binaryWeight_eq_sum_rows [Fintype R'] [Fintype C'] (A : Matrix R' C' Bool) :
    A.binaryWeight = ∑ i : R', #(Finset.univ.filter fun j : C' ↦ A i j = true) := by
  calc A.binaryWeight
      = ∑ p : R' × C', if A p.1 p.2 = true then 1 else 0 := by
        rw [binaryWeight_def, Finset.card_filter]
    _ = ∑ i : R', ∑ j : C', if A i j = true then 1 else 0 := Fintype.sum_prod_type _
    _ = ∑ i : R', #(Finset.univ.filter fun j : C' ↦ A i j = true) := by simp_rw [Finset.card_filter]

/-- Setting entry `(r, c)` of a Boolean matrix `A` to `true` (`A[r, c ↦ 1]`). -/
noncomputable def setTrue (A : Matrix R' C' Bool) (r : R') (c : C') : Matrix R' C' Bool :=
  by classical exact Matrix.of fun i j ↦ if i = r ∧ j = c then true else A i j

/-- Definitional expansion of `Matrix.setTrue`. -/
theorem setTrue_def (A : Matrix R' C' Bool) (r : R') (c : C') :
    A.setTrue r c = @Matrix.of R' C' Bool fun i j ↦
      @ite Bool (i = r ∧ j = c) (Classical.propDecidable _) true (A i j) := by
  ext i j; dsimp [setTrue]; congr

@[grind =] theorem setTrue_eq_true_iff {A : Matrix R' C' Bool} {r i : R'} {c j : C'} :
    A.setTrue r c i j = true ↔ (i = r ∧ j = c) ∨ A i j = true := by
  classical
  have h : A.setTrue r c i j = if i = r ∧ j = c then true else A i j := by
    rw [setTrue_def, Matrix.of_apply]; congr
  rw [h]; by_cases hrc : i = r ∧ j = c <;> simp [hrc]

@[simp] theorem setTrue_same (A : Matrix R' C' Bool) (r : R') (c : C') :
    A.setTrue r c r c = true := setTrue_eq_true_iff.mpr (.inl ⟨rfl, rfl⟩)

/-- Off-target entries are unchanged by `Matrix.setTrue`. -/
theorem setTrue_apply_of_ne (A : Matrix R' C' Bool) {r i : R'} {c j : C'} (h : i ≠ r ∨ j ≠ c) :
    A.setTrue r c i j = A i j := by
  rw [Bool.eq_iff_iff, setTrue_eq_true_iff]
  exact ⟨fun h' ↦ h'.resolve_left fun ⟨hi, hj⟩ ↦ h.elim (· hi) (· hj), .inr⟩

/-- Augmenting a single entry increases the Boolean matrix under `≤`. -/
theorem le_setTrue (A : Matrix R' C' Bool) (r : R') (c : C') : A ≤ A.setTrue r c :=
  le_iff_bool.mpr fun _ _ h ↦ setTrue_eq_true_iff.mpr (.inr h)

@[simp] theorem transpose_setTrue (A : Matrix R' C' Bool) (r : R') (c : C') :
    (A.setTrue r c).transpose = A.transpose.setTrue c r := by
  ext i j
  rw [Matrix.transpose_apply, Bool.eq_iff_iff, setTrue_eq_true_iff, setTrue_eq_true_iff,
    Matrix.transpose_apply, and_comm]

@[simp] theorem binaryWeight_setTrue_of_false [Fintype R'] [Fintype C'] {A : Matrix R' C' Bool}
    {r : R'} {c : C'} (h : A r c = false) :
    (A.setTrue r c).binaryWeight = A.binaryWeight + 1 := by
  classical
  rw [binaryWeight_def, binaryWeight_def]
  have hEq : (Finset.univ.filter fun p : R' × C' ↦ A.setTrue r c p.1 p.2 = true) =
      insert (r, c) (Finset.univ.filter fun p : R' × C' ↦ A p.1 p.2 = true) := by
    ext ⟨i, j⟩; simp [setTrue_eq_true_iff, Prod.ext_iff]
  rw [hEq, Finset.card_insert_of_notMem (by simp [h])]

end WeightAndSetTrue

section BinarySaturation

variable {R C R' C' R₁ C₁ : Type*} [Preorder R] [Preorder C] [Preorder R'] [Preorder C']
  [Preorder R₁] [Preorder C₁]

/-- `IsBinarySaturated P A` holds when `A` is `P`-free and setting any `false` entry of `A` to
`true` creates a binary matrix copy of `P`. -/
def IsBinarySaturated (P : Matrix R C Bool) (A : Matrix R' C' Bool) : Prop :=
  BinaryMatrixFree P A ∧ ∀ r c, A r c = false → HasBinarySubmatrix P (A.setTrue r c)

/-- Definitional expansion of `Matrix.IsBinarySaturated`. -/
theorem isBinarySaturated_def (P : Matrix R C Bool) (A : Matrix R' C' Bool) :
    IsBinarySaturated P A =
      (BinaryMatrixFree P A ∧ ∀ r c, A r c = false → HasBinarySubmatrix P (A.setTrue r c)) := rfl

@[simp, grind =] theorem isBinarySaturated_iff {P : Matrix R C Bool} {A : Matrix R' C' Bool} :
    IsBinarySaturated P A ↔
      BinaryMatrixFree P A ∧ ∀ r c, A r c = false → HasBinarySubmatrix P (A.setTrue r c) := Iff.rfl

/-- Transpose symmetry of `Matrix.IsBinarySaturated`. -/
theorem isBinarySaturated_transpose_iff {P : Matrix R C Bool} {A : Matrix R' C' Bool} :
    IsBinarySaturated P.transpose A.transpose ↔ IsBinarySaturated P A := by
  simp only [isBinarySaturated_iff, binaryMatrixFree_transpose_iff]
  refine and_congr_right fun _ ↦ ⟨fun h r c hrc ↦ ?_, fun h c r hcr ↦ ?_⟩
  · have h' := h c r hrc; rwa [← transpose_setTrue, hasBinarySubmatrix_transpose_iff] at h'
  · rw [← transpose_setTrue, hasBinarySubmatrix_transpose_iff]; exact h r c hcr

/-- Reindexing the pattern along order isomorphisms preserves `IsBinarySaturated`. -/
theorem isBinarySaturated_submatrix_orderIso_left {P : Matrix R C Bool} {A : Matrix R' C' Bool}
    (eR : R₁ ≃o R) (eC : C₁ ≃o C) :
    IsBinarySaturated (P.submatrix eR eC) A ↔ IsBinarySaturated P A := by
  simp only [isBinarySaturated_iff, binaryMatrixFree_iff,
    hasBinarySubmatrix_submatrix_orderIso_left eR eC]

/-- Reindexing the host along order isomorphisms preserves `IsBinarySaturated`. -/
theorem isBinarySaturated_submatrix_orderIso_right {P : Matrix R C Bool} {A : Matrix R' C' Bool}
    (eR : R₁ ≃o R') (eC : C₁ ≃o C') :
    IsBinarySaturated P (A.submatrix eR eC) ↔ IsBinarySaturated P A := by
  have hset : ∀ r c, (A.submatrix eR eC).setTrue r c = (A.setTrue (eR r) (eC c)).submatrix eR eC :=
    fun r c ↦ by
      ext i j
      have lhs := setTrue_eq_true_iff (A := A.submatrix eR eC) (r := r) (c := c) (i := i) (j := j)
      have rhs := setTrue_eq_true_iff (A := A) (r := eR r) (c := eC c) (i := eR i) (j := eC j)
      rw [Bool.eq_iff_iff, lhs]
      change (i = r ∧ j = c) ∨ A (eR i) (eC j) = true ↔
        A.setTrue (eR r) (eC c) (eR i) (eC j) = true
      rw [rhs, eR.injective.eq_iff, eC.injective.eq_iff]
  simp only [isBinarySaturated_iff, binaryMatrixFree_iff,
    hasBinarySubmatrix_submatrix_orderIso_right eR eC]
  refine and_congr_right fun _ ↦ ⟨fun h r c hrc ↦ ?_, fun h r c hrc ↦ ?_⟩
  · have h' := h (eR.symm r) (eC.symm c) (by simpa using hrc)
    rwa [hset, eR.apply_symm_apply, eC.apply_symm_apply,
      hasBinarySubmatrix_submatrix_orderIso_right eR eC] at h'
  · rw [hset, hasBinarySubmatrix_submatrix_orderIso_right eR eC]; exact h (eR r) (eC c) hrc

/-- Greedy matrix extension: every `P`-free Boolean matrix `A₀` on finite preordered index types
extends to a `P`-saturated matrix `A ≥ A₀`. -/
theorem exists_isBinarySaturated_ge [Finite R'] [Finite C'] {P : Matrix R C Bool}
    {A₀ : Matrix R' C' Bool} (hfree : BinaryMatrixFree P A₀) :
    ∃ A : Matrix R' C' Bool, A₀ ≤ A ∧ IsBinarySaturated P A := by
  have : Fintype R' := Fintype.ofFinite R'
  have : Fintype C' := Fintype.ofFinite C'
  let S : Set ℕ :=
    { w : ℕ | ∃ A : Matrix R' C' Bool, A₀ ≤ A ∧ BinaryMatrixFree P A ∧ A.binaryWeight = w }
  have hne : S.Nonempty := ⟨A₀.binaryWeight, A₀, le_rfl, hfree, rfl⟩
  have hbdd : BddAbove S := ⟨Fintype.card R' * Fintype.card C', by
    rintro _ ⟨A, -, -, rfl⟩; exact binaryWeight_le_mul A⟩
  obtain ⟨A, hle, hAfree, hw⟩ := Nat.sSup_mem hne hbdd
  refine ⟨A, hle, hAfree, fun r c hrc ↦ by_contra fun hnot ↦ ?_⟩
  have hle_sup : (A.setTrue r c).binaryWeight ≤ sSup S :=
    le_csSup hbdd ⟨A.setTrue r c, hle.trans (le_setTrue A r c), hnot, rfl⟩
  rw [← hw, binaryWeight_setTrue_of_false hrc] at hle_sup; omega

/-- The set `𝒮₀₁(m, n, P)` of Hamming weights of `P`-saturated `m × n` Boolean matrices. -/
def binaryMatrixSatSet (m n : ℕ) (P : Matrix R C Bool) : Set ℕ :=
  { w : ℕ | ∃ A : Matrix (Fin m) (Fin n) Bool, IsBinarySaturated P A ∧ A.binaryWeight = w }

/-- Definitional expansion of `Matrix.binaryMatrixSatSet`. -/
theorem binaryMatrixSatSet_def (m n : ℕ) (P : Matrix R C Bool) :
    binaryMatrixSatSet m n P =
      { w : ℕ | ∃ A : Matrix (Fin m) (Fin n) Bool,
        IsBinarySaturated P A ∧ A.binaryWeight = w } := rfl

@[simp, grind =] theorem mem_binaryMatrixSatSet_iff {m n : ℕ} {P : Matrix R C Bool} {w : ℕ} :
    w ∈ binaryMatrixSatSet m n P ↔
      ∃ A : Matrix (Fin m) (Fin n) Bool, IsBinarySaturated P A ∧ A.binaryWeight = w := Iff.rfl

/-- The binary matrix saturation number `sat₀₁(m, n, P) := sInf (binaryMatrixSatSet m n P)`
(with `sInf ∅ = 0`). -/
noncomputable def binaryMatrixSat (m n : ℕ) (P : Matrix R C Bool) : ℕ :=
  sInf (binaryMatrixSatSet m n P)

/-- Definitional expansion of `Matrix.binaryMatrixSat`. -/
theorem binaryMatrixSat_def (m n : ℕ) (P : Matrix R C Bool) :
    binaryMatrixSat m n P = sInf (binaryMatrixSatSet m n P) := rfl

/-- The square `n × n` binary matrix saturation function `sat₀₁(n, P) := sat₀₁(n, n, P)`. -/
noncomputable def squareBinaryMatrixSat (n : ℕ) (P : Matrix R C Bool) : ℕ := binaryMatrixSat n n P

/-- Definitional expansion of `Matrix.squareBinaryMatrixSat`. -/
theorem squareBinaryMatrixSat_def (n : ℕ) (P : Matrix R C Bool) :
    squareBinaryMatrixSat n P = binaryMatrixSat n n P := rfl

/-- The balanced `n`-vertex ordered bipartite binary matrix saturation function
`sat_bip(n, P) := sat₀₁(⌊n / 2⌋, n - ⌊n / 2⌋, P)`. -/
noncomputable def balancedBinaryMatrixSat (n : ℕ) (P : Matrix R C Bool) : ℕ :=
  binaryMatrixSat (n / 2) (n - n / 2) P

/-- Definitional expansion of `Matrix.balancedBinaryMatrixSat`. -/
theorem balancedBinaryMatrixSat_def (n : ℕ) (P : Matrix R C Bool) :
    balancedBinaryMatrixSat n P = binaryMatrixSat (n / 2) (n - n / 2) P := rfl

/-- `binaryMatrixSatSet m n P` is nonempty iff the all-`false` `m × n` matrix is `P`-free. -/
theorem binaryMatrixSatSet_nonempty_iff {m n : ℕ} {P : Matrix R C Bool} :
    (binaryMatrixSatSet m n P).Nonempty ↔ BinaryMatrixFree P (⊥ : Matrix (Fin m) (Fin n) Bool) :=
  ⟨fun ⟨_, _, hSat, _⟩ ↦ hSat.1.mono bot_le, fun hfree ↦
    let ⟨A, _, hSat⟩ := exists_isBinarySaturated_ge hfree; ⟨A.binaryWeight, A, hSat, rfl⟩⟩

/-- Whenever `P` has at least one `true` entry, `binaryMatrixSatSet m n P` is nonempty. -/
theorem binaryMatrixSatSet_nonempty_of_exists_true {m n : ℕ} {P : Matrix R C Bool}
    (hP : ∃ i j, P i j = true) : (binaryMatrixSatSet m n P).Nonempty :=
  binaryMatrixSatSet_nonempty_iff.mpr (binaryMatrixFree_bot hP)

/-- Every `P`-saturated `m × n` Boolean matrix has weight at least `binaryMatrixSat m n P`. -/
theorem binaryMatrixSat_le_of_isBinarySaturated {m n : ℕ} {P : Matrix R C Bool}
    {A : Matrix (Fin m) (Fin n) Bool} (h : IsBinarySaturated P A) :
    binaryMatrixSat m n P ≤ A.binaryWeight := Nat.sInf_le ⟨A, h, rfl⟩

/-- Attainment of `binaryMatrixSat m n P` whenever `binaryMatrixSatSet m n P` is nonempty. -/
theorem exists_isBinarySaturated_binaryWeight {m n : ℕ} {P : Matrix R C Bool}
    (hne : (binaryMatrixSatSet m n P).Nonempty) :
    ∃ A : Matrix (Fin m) (Fin n) Bool,
      IsBinarySaturated P A ∧ A.binaryWeight = binaryMatrixSat m n P := Nat.sInf_mem hne

/-- Lower-bound characterization for `binaryMatrixSat m n P` when nonempty. -/
theorem le_binaryMatrixSat_iff {m n k : ℕ} {P : Matrix R C Bool}
    (hne : (binaryMatrixSatSet m n P).Nonempty) :
    k ≤ binaryMatrixSat m n P ↔
      ∀ A : Matrix (Fin m) (Fin n) Bool, IsBinarySaturated P A → k ≤ A.binaryWeight :=
  ⟨fun hk _ hSat ↦ hk.trans (binaryMatrixSat_le_of_isBinarySaturated hSat), fun hall ↦
    let ⟨A, hSat, hw⟩ := exists_isBinarySaturated_binaryWeight hne; hw ▸ hall A hSat⟩

/-- Universal trivial upper bound `binaryMatrixSat m n P ≤ m * n`. -/
theorem binaryMatrixSat_le_mul (m n : ℕ) (P : Matrix R C Bool) :
    binaryMatrixSat m n P ≤ m * n := by
  by_cases hne : (binaryMatrixSatSet m n P).Nonempty
  · obtain ⟨A, -, hw⟩ := exists_isBinarySaturated_binaryWeight hne
    rw [← hw]; simpa [Fintype.card_fin] using binaryWeight_le_mul A
  · rw [binaryMatrixSat_def, Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]
    exact Nat.zero_le _

/-- If `P` is all-`false` on `Fin k × Fin l` and `k ≤ m`, `l ≤ n`, then
`binaryMatrixSat m n P = 0`. -/
theorem binaryMatrixSat_eq_zero_of_forall_false {k l m n : ℕ} {P : Matrix (Fin k) (Fin l) Bool}
    (hP : ∀ i j, P i j = false) (hm : k ≤ m) (hn : l ≤ n) :
    binaryMatrixSat m n P = 0 := by
  have hemp : binaryMatrixSatSet m n P = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty, binaryMatrixSatSet_nonempty_iff, binaryMatrixFree_iff,
      not_not]
    exact ⟨Fin.castLE hm, Fin.castLE hn, Fin.strictMono_castLE hm, Fin.strictMono_castLE hn,
      fun i j hij ↦ False.elim (Bool.false_ne_true ((hP i j).symm.trans hij))⟩
  rw [binaryMatrixSat_def, hemp, Nat.sInf_empty]

/-- Order-isomorphism invariance of `binaryMatrixSatSet` under reindexing `P`. -/
theorem binaryMatrixSatSet_submatrix_orderIso (m n : ℕ) (P : Matrix R C Bool)
    (eR : R₁ ≃o R) (eC : C₁ ≃o C) :
    binaryMatrixSatSet m n (P.submatrix eR eC) = binaryMatrixSatSet m n P := by
  ext w; simp only [mem_binaryMatrixSatSet_iff, isBinarySaturated_submatrix_orderIso_left eR eC]

/-- Order-isomorphism invariance of `binaryMatrixSat` under reindexing `P`. -/
theorem binaryMatrixSat_congr (m n : ℕ) (P : Matrix R C Bool) (eR : R₁ ≃o R) (eC : C₁ ≃o C) :
    binaryMatrixSat m n (P.submatrix eR eC) = binaryMatrixSat m n P := by
  rw [binaryMatrixSat_def, binaryMatrixSat_def, binaryMatrixSatSet_submatrix_orderIso]

/-- Transpose symmetry of `binaryMatrixSatSet`. -/
theorem binaryMatrixSatSet_transpose (m n : ℕ) (P : Matrix R C Bool) :
    binaryMatrixSatSet n m P.transpose = binaryMatrixSatSet m n P := by
  ext w; simp only [mem_binaryMatrixSatSet_iff]
  refine ⟨fun ⟨A, hSat, hw⟩ ↦
      ⟨A.transpose, isBinarySaturated_transpose_iff.mp (by simpa using hSat), by simpa using hw⟩,
    fun ⟨A, hSat, hw⟩ ↦ ⟨A.transpose, isBinarySaturated_transpose_iff.mpr hSat, by simpa using hw⟩⟩

/-- Transpose symmetry: `sat₀₁(n, m, Pᵀ) = sat₀₁(m, n, P)`. -/
@[simp] theorem binaryMatrixSat_transpose (m n : ℕ) (P : Matrix R C Bool) :
    binaryMatrixSat n m P.transpose = binaryMatrixSat m n P := by
  rw [binaryMatrixSat_def, binaryMatrixSat_def, binaryMatrixSatSet_transpose]

end BinarySaturation

end Matrix

namespace SimpleGraph

open scoped Matrix.BinaryMatrix

/-! ### 2. Ordered bipartite graph equivalence -/

section OrderedBipartiteBridge

/-- The ordered bipartite graph `G_{m, n}(A) ≤ orderedBipartiteCompleteGraph m n` on `Fin (m + n)`
with cross-edge `{i, m + j}` iff `A i j = true`. -/
def orderedBipartiteGraph (m n : ℕ) (A : Matrix (Fin m) (Fin n) Bool) :
    SimpleGraph (Fin (m + n)) where
  Adj u v :=
    (∃ (h₁ : u.1 < m) (_ : m ≤ v.1), A ⟨u.1, h₁⟩ ⟨v.1 - m, by omega⟩ = true) ∨
      (∃ (h₁ : v.1 < m) (_ : m ≤ u.1), A ⟨v.1, h₁⟩ ⟨u.1 - m, by omega⟩ = true)
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := by rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

/-- Definitional expansion of `SimpleGraph.orderedBipartiteGraph`. -/
theorem orderedBipartiteGraph_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) Bool) :
    orderedBipartiteGraph m n A =
      SimpleGraph.mk (fun u v : Fin (m + n) ↦
        (∃ (h₁ : u.1 < m) (_ : m ≤ v.1), A ⟨u.1, h₁⟩ ⟨v.1 - m, by omega⟩ = true) ∨
          (∃ (h₁ : v.1 < m) (_ : m ≤ u.1), A ⟨v.1, h₁⟩ ⟨u.1 - m, by omega⟩ = true))
        ⟨fun _ _ h ↦ h.symm⟩ ⟨fun _ h ↦ by rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega⟩ := rfl

/-- Adjacency in `orderedBipartiteGraph m n A` is decidable. -/
instance instDecidableRelOrderedBipartiteGraphAdj (m n : ℕ) (A : Matrix (Fin m) (Fin n) Bool) :
    DecidableRel (orderedBipartiteGraph m n A).Adj :=
  fun u v ↦ inferInstanceAs <| Decidable <|
    (∃ (h₁ : u.1 < m) (_ : m ≤ v.1), A ⟨u.1, h₁⟩ ⟨v.1 - m, by omega⟩ = true) ∨
      (∃ (h₁ : v.1 < m) (_ : m ≤ u.1), A ⟨v.1, h₁⟩ ⟨u.1 - m, by omega⟩ = true)

/-- Every `orderedBipartiteGraph m n A` is a spanning subgraph of `K_{m, n}^<`. -/
theorem orderedBipartiteGraph_le (m n : ℕ) (A : Matrix (Fin m) (Fin n) Bool) :
    orderedBipartiteGraph m n A ≤ orderedBipartiteCompleteGraph m n :=
  fun _ _ h ↦ h.elim (fun ⟨h₁, h₂, _⟩ ↦ .inl ⟨h₁, h₂⟩) (fun ⟨h₁, h₂, _⟩ ↦ .inr ⟨h₁, h₂⟩)

@[simp, grind =] theorem orderedBipartiteGraph_adj_cross (m n : ℕ)
    (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) (j : Fin n) :
    (orderedBipartiteGraph m n A).Adj (Fin.castAdd n i) (Fin.natAdd m j) ↔ A i j = true := by
  change ((∃ (h₁ : i.1 < m) (_ : m ≤ m + j.1), A ⟨i.1, h₁⟩ ⟨(m + j.1) - m, by omega⟩ = true) ∨
      (∃ (h₁ : m + j.1 < m) (_ : m ≤ i.1), A ⟨m + j.1, h₁⟩ ⟨i.1 - m, by omega⟩ = true)) ↔
    A i j = true
  refine ⟨?_, fun hA ↦ Or.inl ⟨i.isLt, Nat.le_add_right m j.1, by convert hA; omega⟩⟩
  rintro (⟨_, _, hA⟩ | ⟨h₁, _, _⟩)
  · convert hA; omega
  · omega

@[simp] theorem orderedBipartiteGraph_bot (m n : ℕ) : orderedBipartiteGraph m n ⊥ = ⊥ := by
  ext u v; simp [orderedBipartiteGraph]

private theorem castAdd_mk_eq {m n : ℕ} {u : Fin (m + n)} (h : u.1 < m) :
    Fin.castAdd n (⟨u.1, h⟩ : Fin m) = u := Fin.ext rfl

private theorem natAdd_sub_eq {m n : ℕ} {v : Fin (m + n)} (h : m ≤ v.1) :
    Fin.natAdd m (⟨v.1 - m, by omega⟩ : Fin n) = v := Fin.ext (by dsimp; omega)

/-- Order isomorphism between `m × n` Boolean matrices and spanning subgraphs of
`orderedBipartiteCompleteGraph m n`, sending `A` to the subgraph with cross-edge `{i, m + j}` iff
`A i j = true`. -/
noncomputable def orderedBipartiteGraphOrderIso (m n : ℕ) :
    Matrix (Fin m) (Fin n) Bool ≃o
      {G : SimpleGraph (Fin (m + n)) // G ≤ orderedBipartiteCompleteGraph m n} where
  toFun A := ⟨orderedBipartiteGraph m n A, orderedBipartiteGraph_le m n A⟩
  invFun G :=
    Matrix.of fun i j ↦
      @decide (G.1.Adj (Fin.castAdd n i) (Fin.natAdd m j)) (Classical.propDecidable _)
  left_inv A := by
    ext i j; dsimp only
    rw [Bool.eq_iff_iff, Matrix.of_apply,
      @decide_eq_true_iff _ (Classical.propDecidable _), orderedBipartiteGraph_adj_cross]
  right_inv G := by
    ext u v; constructor
    · rintro (⟨h₁, h₂, hA⟩ | ⟨h₁, h₂, hA⟩)
      · dsimp only at hA
        rw [Matrix.of_apply, @decide_eq_true_iff _ (Classical.propDecidable _),
          castAdd_mk_eq h₁, natAdd_sub_eq h₂] at hA
        exact hA
      · dsimp only at hA
        rw [Matrix.of_apply, @decide_eq_true_iff _ (Classical.propDecidable _),
          castAdd_mk_eq h₁, natAdd_sub_eq h₂] at hA
        exact hA.symm
    · intro huv
      rcases (orderedBipartiteCompleteGraph_adj m n).mp (G.2 huv) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · refine .inl ⟨h₁, h₂, ?_⟩; dsimp only
        rw [Matrix.of_apply, @decide_eq_true_iff _ (Classical.propDecidable _),
          castAdd_mk_eq h₁, natAdd_sub_eq h₂]
        exact huv
      · refine .inr ⟨h₁, h₂, ?_⟩; dsimp only
        rw [Matrix.of_apply, @decide_eq_true_iff _ (Classical.propDecidable _),
          castAdd_mk_eq h₁, natAdd_sub_eq h₂]
        exact huv.symm
  map_rel_iff' {A B} := by
    refine ⟨fun h ↦ Matrix.le_iff_bool.mpr fun i j hij ↦
      (orderedBipartiteGraph_adj_cross m n B i j).mp
        (h ((orderedBipartiteGraph_adj_cross m n A i j).mpr hij)), fun h u v huv ↦ ?_⟩
    rcases huv with ⟨h₁, h₂, hA⟩ | ⟨h₁, h₂, hA⟩
    · exact Or.inl ⟨h₁, h₂, Matrix.le_iff_bool.mp h _ _ hA⟩
    · exact Or.inr ⟨h₁, h₂, Matrix.le_iff_bool.mp h _ _ hA⟩

@[simp] theorem coe_orderedBipartiteGraphOrderIso_apply (m n : ℕ)
    (A : Matrix (Fin m) (Fin n) Bool) :
    (orderedBipartiteGraphOrderIso m n A).1 = orderedBipartiteGraph m n A := rfl

/-- Adjacency of cross-pairs in `(orderedBipartiteGraphOrderIso m n A).1`. -/
theorem orderedBipartiteGraphOrderIso_adj_cross (m n : ℕ) (A : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) :
    (orderedBipartiteGraphOrderIso m n A).1.Adj (Fin.castAdd n i) (Fin.natAdd m j) ↔
      A i j = true := orderedBipartiteGraph_adj_cross m n A i j

@[simp, grind =] theorem orderedBipartiteGraphOrderIso_symm_apply (m n : ℕ)
    (G : {G : SimpleGraph (Fin (m + n)) // G ≤ orderedBipartiteCompleteGraph m n})
    (i : Fin m) (j : Fin n) :
    (orderedBipartiteGraphOrderIso m n).symm G i j = true ↔
      G.1.Adj (Fin.castAdd n i) (Fin.natAdd m j) := by
  change @decide (G.1.Adj (Fin.castAdd n i) (Fin.natAdd m j))
      (Classical.propDecidable _) = true ↔
    G.1.Adj (Fin.castAdd n i) (Fin.natAdd m j)
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- The edge count of `(orderedBipartiteGraphOrderIso m n A).1` equals `A.binaryWeight`. -/
theorem card_edgeFinset_orderedBipartiteGraphOrderIso (m n : ℕ) (A : Matrix (Fin m) (Fin n) Bool)
    [Fintype (orderedBipartiteGraphOrderIso m n A).1.edgeSet] :
    #(orderedBipartiteGraphOrderIso m n A).1.edgeFinset = A.binaryWeight := by
  rw [Matrix.binaryWeight_def]; symm
  refine Finset.card_bij (fun p _ ↦ s(Fin.castAdd n p.1, Fin.natAdd m p.2))
    (fun p hp ↦ ?_) (fun p q _ _ h ↦ ?_) (fun e he ↦ ?_)
  · rw [mem_edgeFinset, mem_edgeSet, orderedBipartiteGraphOrderIso_adj_cross]
    exact (Finset.mem_filter.mp hp).2
  · rw [Sym2.eq_iff] at h; rcases h with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · have hv₁ := congrArg Fin.val h₁; have hv₂ := congrArg Fin.val h₂; dsimp at hv₁ hv₂
      exact Prod.ext (Fin.ext hv₁) (Fin.ext (by omega))
    · have hv₁ := congrArg Fin.val h₁; dsimp at hv₁; omega
  · induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    rcases (orderedBipartiteGraphOrderIso m n A).2 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨(⟨u.1, h₁⟩, ⟨v.1 - m, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rwa [← orderedBipartiteGraphOrderIso_adj_cross, castAdd_mk_eq h₁, natAdd_sub_eq h₂]⟩,
        Sym2.eq_iff.mpr (.inl ⟨castAdd_mk_eq h₁, natAdd_sub_eq h₂⟩)⟩
    · exact ⟨(⟨v.1, h₁⟩, ⟨u.1 - m, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← orderedBipartiteGraphOrderIso_adj_cross, castAdd_mk_eq h₁, natAdd_sub_eq h₂]
        exact he.symm⟩, Sym2.eq_iff.mpr (.inr ⟨castAdd_mk_eq h₁, natAdd_sub_eq h₂⟩)⟩

private theorem orderedBipartiteGraphOrderIso_setTrue (m n : ℕ) (A : Matrix (Fin m) (Fin n) Bool)
    (r : Fin m) (c : Fin n) :
    (orderedBipartiteGraphOrderIso m n (A.setTrue r c)).1 =
      (orderedBipartiteGraphOrderIso m n A).1 ⊔ edge (Fin.castAdd n r) (Fin.natAdd m c) := by
  have hle : (orderedBipartiteGraphOrderIso m n A).1 ⊔ edge (Fin.castAdd n r) (Fin.natAdd m c) ≤
      orderedBipartiteCompleteGraph m n := by
    refine sup_le (orderedBipartiteGraphOrderIso m n A).2 fun u v huv ↦ ?_
    rw [edge_adj] at huv; rcases huv.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨r.isLt, Nat.le_add_right m c.1⟩
    · exact Or.inr ⟨r.isLt, Nat.le_add_right m c.1⟩
  have hEq : orderedBipartiteGraphOrderIso m n (A.setTrue r c) =
      ⟨(orderedBipartiteGraphOrderIso m n A).1 ⊔ edge (Fin.castAdd n r) (Fin.natAdd m c), hle⟩ := by
    apply (orderedBipartiteGraphOrderIso m n).symm.injective; ext i j
    rw [OrderIso.symm_apply_apply, Bool.eq_iff_iff, Matrix.setTrue_eq_true_iff,
      orderedBipartiteGraphOrderIso_symm_apply, sup_adj,
      orderedBipartiteGraphOrderIso_adj_cross, edge_adj, or_comm]
    refine or_congr_right ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨h, _⟩ ↦ ?_⟩
    · subst h₁ h₂
      exact ⟨Or.inl ⟨rfl, rfl⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
      · exact ⟨Fin.castAdd_injective m n h₁, Fin.natAdd_injective n m h₂⟩
      · have := congrArg Fin.val h₁; dsimp at this; omega
  exact congrArg Subtype.val hEq

/-- A part-preserving ordered copy between ordered graphs on `Fin (k + l)` and `Fin (m + n)`,
mapping the left part `[0, k)` into `[0, m)` and the right part `[k, k + l)` into `[m, m + n)`. -/
structure OrderedBipartiteCopy (k l m n : ℕ) (G₁ : SimpleGraph (Fin (k + l)))
    (G₂ : SimpleGraph (Fin (m + n))) extends G₁.OrderedCopy G₂ where
  /-- Part preservation: vertices `< k` map to vertices `< m`, and vertices `≥ k` map to `≥ m`. -/
  map_part_iff : ∀ v : Fin (k + l), v.1 < k ↔ (toOrderedCopy v).1 < m

namespace OrderedBipartiteCopy

variable {k l m n p q : ℕ} {G₁ : SimpleGraph (Fin (k + l))} {G₂ : SimpleGraph (Fin (m + n))}
  {G₃ : SimpleGraph (Fin (p + q))}

/-- Coerce an `OrderedBipartiteCopy` to its underlying vertex map. -/
instance : FunLike (OrderedBipartiteCopy k l m n G₁ G₂) (Fin (k + l)) (Fin (m + n)) where
  coe f := f.toOrderedCopy
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact DFunLike.coe_injective h

@[simp] theorem toOrderedCopy_apply (f : OrderedBipartiteCopy k l m n G₁ G₂) (v : Fin (k + l)) :
    f.toOrderedCopy v = f v := rfl

@[ext] theorem ext {f g : OrderedBipartiteCopy k l m n G₁ G₂} (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext _ _ h

/-- Identity part-preserving ordered bipartite copy. -/
@[refl] def id (k l : ℕ) (G : SimpleGraph (Fin (k + l))) : OrderedBipartiteCopy k l k l G G :=
  ⟨OrderedCopy.id G, fun _ ↦ Iff.rfl⟩

@[simp] theorem id_apply (k l : ℕ) (G : SimpleGraph (Fin (k + l))) (v : Fin (k + l)) :
    id k l G v = v := rfl

/-- Composition of part-preserving ordered bipartite copies. -/
def comp (g : OrderedBipartiteCopy m n p q G₂ G₃) (f : OrderedBipartiteCopy k l m n G₁ G₂) :
    OrderedBipartiteCopy k l p q G₁ G₃ :=
  ⟨g.toOrderedCopy.comp f.toOrderedCopy, fun v ↦ (f.map_part_iff v).trans (g.map_part_iff (f v))⟩

@[simp] theorem comp_apply (g : OrderedBipartiteCopy m n p q G₂ G₃)
    (f : OrderedBipartiteCopy k l m n G₁ G₂) (v : Fin (k + l)) :
    (g.comp f) v = g (f v) := rfl

end OrderedBipartiteCopy

/-- `IsOrderedBipartiteContained k l m n G₁ G₂` holds when `G₂` contains a part-preserving ordered
bipartite copy of `G₁`. -/
def IsOrderedBipartiteContained (k l m n : ℕ) (G₁ : SimpleGraph (Fin (k + l)))
    (G₂ : SimpleGraph (Fin (m + n))) : Prop := Nonempty (OrderedBipartiteCopy k l m n G₁ G₂)

/-- Definitional expansion of `SimpleGraph.IsOrderedBipartiteContained`. -/
theorem isOrderedBipartiteContained_def (k l m n : ℕ) (G₁ : SimpleGraph (Fin (k + l)))
    (G₂ : SimpleGraph (Fin (m + n))) :
    IsOrderedBipartiteContained k l m n G₁ G₂ =
      Nonempty (OrderedBipartiteCopy k l m n G₁ G₂) := rfl

@[simp, grind =] theorem isOrderedBipartiteContained_iff {k l m n : ℕ}
    {G₁ : SimpleGraph (Fin (k + l))} {G₂ : SimpleGraph (Fin (m + n))} :
    IsOrderedBipartiteContained k l m n G₁ G₂ ↔
      Nonempty (OrderedBipartiteCopy k l m n G₁ G₂) := Iff.rfl

/-- `OrderedBipartiteFree k l m n G₁ G₂` holds when `G₂` avoids part-preserving ordered bipartite
copies of `G₁`. -/
def OrderedBipartiteFree (k l m n : ℕ) (G₁ : SimpleGraph (Fin (k + l)))
    (G₂ : SimpleGraph (Fin (m + n))) : Prop := ¬ IsOrderedBipartiteContained k l m n G₁ G₂

/-- Definitional expansion of `SimpleGraph.OrderedBipartiteFree`. -/
theorem orderedBipartiteFree_def (k l m n : ℕ) (G₁ : SimpleGraph (Fin (k + l)))
    (G₂ : SimpleGraph (Fin (m + n))) :
    OrderedBipartiteFree k l m n G₁ G₂ = ¬ IsOrderedBipartiteContained k l m n G₁ G₂ := rfl

@[simp, grind =] theorem orderedBipartiteFree_iff {k l m n : ℕ} {G₁ : SimpleGraph (Fin (k + l))}
    {G₂ : SimpleGraph (Fin (m + n))} :
    OrderedBipartiteFree k l m n G₁ G₂ ↔ ¬ IsOrderedBipartiteContained k l m n G₁ G₂ := Iff.rfl

/-- `IsOrderedBipartiteSaturated k l m n G H` holds when `H ≤ K_{m, n}^<`, `H` avoids
part-preserving ordered bipartite copies of `G`, and inserting any missing cross-edge of
`K_{m, n}^<` creates one. -/
def IsOrderedBipartiteSaturated (k l m n : ℕ) (G : SimpleGraph (Fin (k + l)))
    (H : SimpleGraph (Fin (m + n))) : Prop :=
  H ≤ orderedBipartiteCompleteGraph m n ∧ OrderedBipartiteFree k l m n G H ∧
    ∀ (i : Fin m) (j : Fin n), ¬ H.Adj (Fin.castAdd n i) (Fin.natAdd m j) →
      IsOrderedBipartiteContained k l m n G (H ⊔ edge (Fin.castAdd n i) (Fin.natAdd m j))

/-- Definitional expansion of `SimpleGraph.IsOrderedBipartiteSaturated`. -/
theorem isOrderedBipartiteSaturated_def (k l m n : ℕ) (G : SimpleGraph (Fin (k + l)))
    (H : SimpleGraph (Fin (m + n))) :
    IsOrderedBipartiteSaturated k l m n G H =
      (H ≤ orderedBipartiteCompleteGraph m n ∧ OrderedBipartiteFree k l m n G H ∧
        ∀ (i : Fin m) (j : Fin n), ¬ H.Adj (Fin.castAdd n i) (Fin.natAdd m j) →
          IsOrderedBipartiteContained k l m n G
            (H ⊔ edge (Fin.castAdd n i) (Fin.natAdd m j))) := rfl

@[simp, grind =] theorem isOrderedBipartiteSaturated_iff {k l m n : ℕ}
    {G : SimpleGraph (Fin (k + l))} {H : SimpleGraph (Fin (m + n))} :
    IsOrderedBipartiteSaturated k l m n G H ↔
      H ≤ orderedBipartiteCompleteGraph m n ∧ OrderedBipartiteFree k l m n G H ∧
        ∀ (i : Fin m) (j : Fin n), ¬ H.Adj (Fin.castAdd n i) (Fin.natAdd m j) →
          IsOrderedBipartiteContained k l m n G
            (H ⊔ edge (Fin.castAdd n i) (Fin.natAdd m j)) := Iff.rfl

/-- Exact bridge between binary submatrix containment and part-preserving ordered bipartite
subgraph containment. -/
theorem hasBinarySubmatrix_iff_isOrderedBipartiteContained {k l m n : ℕ}
    (P : Matrix (Fin k) (Fin l) Bool) (A : Matrix (Fin m) (Fin n) Bool) :
    P.HasBinarySubmatrix A ↔
      IsOrderedBipartiteContained k l m n (orderedBipartiteGraphOrderIso k l P).1
        (orderedBipartiteGraphOrderIso m n A).1 := by
  constructor
  · rintro ⟨f⟩
    let φ : Fin (k + l) → Fin (m + n) := fun v ↦
      if hv : v.1 < k then Fin.castAdd n (f.rowMap ⟨v.1, hv⟩)
      else Fin.natAdd m (f.colMap ⟨v.1 - k, by omega⟩)
    have hmono : StrictMono φ := fun u v huv ↦ by
      by_cases hu : u.1 < k <;> by_cases hv : v.1 < k <;> simp only [φ, hu, hv, ↓reduceDIte]
      · exact Fin.strictMono_castAdd n (f.strictMono_row huv)
      · change (f.rowMap ⟨u.1, hu⟩).1 < m + (f.colMap ⟨v.1 - k, _⟩).1
        have := (f.rowMap ⟨u.1, hu⟩).isLt; omega
      · omega
      · change m + (f.colMap ⟨u.1 - k, _⟩).1 < m + (f.colMap ⟨v.1 - k, _⟩).1
        have hlt_col : (⟨u.1 - k, by omega⟩ : Fin l) < ⟨v.1 - k, by omega⟩ :=
          Fin.lt_def.mpr (by dsimp; omega)
        have := f.strictMono_col hlt_col
        omega
    refine ⟨OrderedCopy.ofStrictMono φ hmono fun {u v} huv ↦ ?_, fun v ↦ by
      dsimp only [OrderedCopy.ofStrictMono_apply, φ]; split_ifs with hv
      · exact ⟨fun _ ↦ (f.rowMap _).isLt, fun _ ↦ hv⟩
      · change v.1 < k ↔ m + (f.colMap _).1 < m; omega⟩
    rcases huv with ⟨h₁, _, hP⟩ | ⟨h₁, _, hP⟩
    · simp only [φ, h₁, show ¬ v.1 < k by omega, ↓reduceDIte]
      exact (orderedBipartiteGraph_adj_cross m n A _ _).mpr (f.map_true hP)
    · simp only [φ, h₁, show ¬ u.1 < k by omega, ↓reduceDIte]
      exact ((orderedBipartiteGraph_adj_cross m n A _ _).mpr (f.map_true hP)).symm
  · rintro ⟨φ⟩
    have hpart : ∀ v : Fin (k + l), v.1 < k ↔ (φ v).1 < m := fun v ↦ φ.map_part_iff v
    have hright : ∀ j : Fin l, m ≤ (φ (Fin.natAdd k j)).1 := fun j ↦ by
      have := (hpart (Fin.natAdd k j)).not.mp (by dsimp; omega); omega
    refine ⟨⟨fun i ↦ ⟨(φ (Fin.castAdd l i)).1, (hpart _).mp i.isLt⟩,
      fun j ↦ ⟨(φ (Fin.natAdd k j)).1 - m, by
        have := hright j
        have := (φ (Fin.natAdd k j)).isLt
        omega⟩,
      fun _ _ h ↦ φ.toOrderedCopy.strictMono (Fin.strictMono_castAdd l h), fun j₁ j₂ h ↦ by
        have hlt := φ.toOrderedCopy.strictMono
          (Fin.lt_def.mpr (show (Fin.natAdd k j₁).1 < (Fin.natAdd k j₂).1 by
            have : j₁.1 < j₂.1 := h; dsimp; omega))
        have hval : (φ (Fin.natAdd k j₁)).1 < (φ (Fin.natAdd k j₂)).1 := hlt
        have hm₁ := hright j₁
        have hm₂ := hright j₂
        change (φ (Fin.natAdd k j₁)).1 - m < (φ (Fin.natAdd k j₂)).1 - m
        omega,
      fun i j hP ↦ ?_⟩⟩
    have hadj := φ.toOrderedCopy.map_adj ((orderedBipartiteGraph_adj_cross k l P i j).mpr hP)
    rwa [← orderedBipartiteGraph_adj_cross, castAdd_mk_eq, natAdd_sub_eq (hright j)]

/-- Exact bridge between binary matrix saturation and ordered bipartite graph saturation. -/
theorem isBinarySaturated_iff_isOrderedBipartiteSaturated {k l m n : ℕ}
    (P : Matrix (Fin k) (Fin l) Bool) (A : Matrix (Fin m) (Fin n) Bool) :
    P.IsBinarySaturated A ↔
      IsOrderedBipartiteSaturated k l m n (orderedBipartiteGraphOrderIso k l P).1
        (orderedBipartiteGraphOrderIso m n A).1 := by
  rw [Matrix.isBinarySaturated_iff, isOrderedBipartiteSaturated_iff, Matrix.binaryMatrixFree_iff,
    orderedBipartiteFree_iff, hasBinarySubmatrix_iff_isOrderedBipartiteContained]
  refine ⟨fun ⟨hfree, hsat⟩ ↦ ⟨(orderedBipartiteGraphOrderIso m n A).2, hfree, fun i j hnot ↦ ?_⟩,
    fun ⟨_, hfree, hsat⟩ ↦ ⟨hfree, fun i j hij ↦ ?_⟩⟩
  · rw [orderedBipartiteGraphOrderIso_adj_cross, Bool.not_eq_true] at hnot
    rw [← orderedBipartiteGraphOrderIso_setTrue,
      ← hasBinarySubmatrix_iff_isOrderedBipartiteContained]
    exact hsat i j hnot
  · rw [hasBinarySubmatrix_iff_isOrderedBipartiteContained, orderedBipartiteGraphOrderIso_setTrue]
    exact hsat i j (by simp [hij])

/-- Set of edge counts of ordered bipartite `G`-saturated graphs in `K_{m, n}^<`. -/
def orderedBipartiteSatSet (m n k l : ℕ) (G : SimpleGraph (Fin (k + l))) : Set ℕ :=
  { w : ℕ | ∃ (H : SimpleGraph (Fin (m + n))) (_ : Fintype H.edgeSet),
    IsOrderedBipartiteSaturated k l m n G H ∧ #H.edgeFinset = w }

/-- Definitional expansion of `SimpleGraph.orderedBipartiteSatSet`. -/
theorem orderedBipartiteSatSet_def (m n k l : ℕ) (G : SimpleGraph (Fin (k + l))) :
    orderedBipartiteSatSet m n k l G =
      { w : ℕ | ∃ (H : SimpleGraph (Fin (m + n))) (_ : Fintype H.edgeSet),
        IsOrderedBipartiteSaturated k l m n G H ∧ #H.edgeFinset = w } := rfl

@[simp, grind =] theorem mem_orderedBipartiteSatSet_iff {m n k l w : ℕ}
    {G : SimpleGraph (Fin (k + l))} :
    w ∈ orderedBipartiteSatSet m n k l G ↔
      ∃ (H : SimpleGraph (Fin (m + n))) (_ : Fintype H.edgeSet),
        IsOrderedBipartiteSaturated k l m n G H ∧ #H.edgeFinset = w := Iff.rfl

/-- The ordered bipartite saturation number on `(Fin m, Fin n)` (`sInf ∅ = 0`). -/
noncomputable def orderedBipartiteSat (m n k l : ℕ) (G : SimpleGraph (Fin (k + l))) : ℕ :=
  sInf (orderedBipartiteSatSet m n k l G)

/-- Definitional expansion of `SimpleGraph.orderedBipartiteSat`. -/
theorem orderedBipartiteSat_def (m n k l : ℕ) (G : SimpleGraph (Fin (k + l))) :
    orderedBipartiteSat m n k l G = sInf (orderedBipartiteSatSet m n k l G) := rfl

/-- The square `(n, n)` ordered bipartite saturation function. -/
noncomputable def squareOrderedBipartiteSat (n k l : ℕ) (G : SimpleGraph (Fin (k + l))) : ℕ :=
  orderedBipartiteSat n n k l G

/-- Definitional expansion of `SimpleGraph.squareOrderedBipartiteSat`. -/
theorem squareOrderedBipartiteSat_def (n k l : ℕ) (G : SimpleGraph (Fin (k + l))) :
    squareOrderedBipartiteSat n k l G = orderedBipartiteSat n n k l G := rfl

/-- The balanced `n`-vertex `(⌊n / 2⌋, n - ⌊n / 2⌋)` ordered bipartite saturation function. -/
noncomputable def balancedOrderedBipartiteSat (n k l : ℕ) (G : SimpleGraph (Fin (k + l))) : ℕ :=
  orderedBipartiteSat (n / 2) (n - n / 2) k l G

/-- Definitional expansion of `SimpleGraph.balancedOrderedBipartiteSat`. -/
theorem balancedOrderedBipartiteSat_def (n k l : ℕ) (G : SimpleGraph (Fin (k + l))) :
    balancedOrderedBipartiteSat n k l G = orderedBipartiteSat (n / 2) (n - n / 2) k l G := rfl

/-- Exact equality between `orderedBipartiteSatSet` and `Matrix.binaryMatrixSatSet`. -/
theorem orderedBipartiteSatSet_eq_binaryMatrixSatSet {m n k l : ℕ}
    {G : SimpleGraph (Fin (k + l))} (hG : G ≤ orderedBipartiteCompleteGraph k l) :
    orderedBipartiteSatSet m n k l G =
      Matrix.binaryMatrixSatSet m n ((orderedBipartiteGraphOrderIso k l).symm ⟨G, hG⟩) := by
  set P := (orderedBipartiteGraphOrderIso k l).symm ⟨G, hG⟩
  have hPG : (orderedBipartiteGraphOrderIso k l P).1 = G :=
    congrArg Subtype.val ((orderedBipartiteGraphOrderIso k l).apply_symm_apply ⟨G, hG⟩)
  ext w; simp only [mem_orderedBipartiteSatSet_iff, Matrix.mem_binaryMatrixSatSet_iff]
  constructor
  · rintro ⟨H, _, hSat, hw⟩
    let A := (orderedBipartiteGraphOrderIso m n).symm ⟨H, hSat.1⟩
    have hAH : (orderedBipartiteGraphOrderIso m n A).1 = H :=
      congrArg Subtype.val ((orderedBipartiteGraphOrderIso m n).apply_symm_apply ⟨H, hSat.1⟩)
    refine ⟨A, ?_, ?_⟩
    · rw [isBinarySaturated_iff_isOrderedBipartiteSaturated, hPG, hAH]; exact hSat
    · classical rw [← card_edgeFinset_orderedBipartiteGraphOrderIso m n A]; convert hw
  · rintro ⟨A, hSat, rfl⟩
    classical
    refine ⟨(orderedBipartiteGraphOrderIso m n A).1, inferInstance, ?_,
      card_edgeFinset_orderedBipartiteGraphOrderIso m n A⟩
    rw [← hPG, ← isBinarySaturated_iff_isOrderedBipartiteSaturated]; exact hSat

/-- Exact equality between ordered bipartite saturation numbers and binary matrix saturation
numbers. -/
theorem orderedBipartiteSat_eq_binaryMatrixSat {m n k l : ℕ}
    {G : SimpleGraph (Fin (k + l))} (hG : G ≤ orderedBipartiteCompleteGraph k l) :
    orderedBipartiteSat m n k l G =
      Matrix.binaryMatrixSat m n ((orderedBipartiteGraphOrderIso k l).symm ⟨G, hG⟩) := by
  rw [orderedBipartiteSat_def, Matrix.binaryMatrixSat_def,
    orderedBipartiteSatSet_eq_binaryMatrixSatSet hG]

end OrderedBipartiteBridge

end SimpleGraph
