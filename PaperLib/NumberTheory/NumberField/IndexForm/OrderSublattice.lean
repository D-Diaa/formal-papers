/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.NumberField.IndexForm.Basic
public import PaperLib.NumberTheory.NumberField.IndexForm.Monogenization
public import TauCeti.LinearAlgebra.Basis.LatticeOfMatrix
public import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Basic

import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Localization.Module
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Existence
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Unique

/-!
# Row-Style Hermite Normal Form, Full-Rank Order Sublattices, and Index Forms

This module develops row-style Hermite normal form (lower-triangular integer matrices whose
transpose is in column-style Hermite normal form), classifies full-rank sublattices and orders
relative to a fixed `ℤ`-basis, tracks index-form change of basis across subalgebras and
number-field orders, and characterizes order monogenicity via `|I_b(x)| = 1`.

## Main declarations

* `PaperLib.Matrix.IsRowHermiteNormalForm`, `PaperLib.Matrix.isRowHermiteNormalForm_iff`,
  `PaperLib.Matrix.blockOne`, `PaperLib.Matrix.det_blockOne`,
  `PaperLib.Matrix.isRowHermiteNormalForm_blockOne_iff`, and
  `PaperLib.Matrix.eq_blockOne_of_isRowHermiteNormalForm`: row-HNF matrices and `blockOne`
  bordering.
* `PaperLib.Module.Basis.basisOfIsRowHNF`,
  `PaperLib.Module.Basis.cardQuot_latticeOfMatrix_of_isRowHNF`,
  `PaperLib.Module.Basis.existsUnique_isRowHNF_latticeOfMatrix`,
  `PaperLib.Module.Basis.rowHNFLatticeEquiv`: canonical bases, indices, and bijection between
  row-HNF matrices and full-rank sublattices.
* `PaperLib.Module.Basis.one_mem_latticeOfMatrix_of_isRowHNF`,
  `PaperLib.Module.Basis.indexForm_comp_ringHom`,
  `PaperLib.Module.Basis.indexForm_comp_basis_change`: unital first-column criterion and
  index-form change of basis.
* `PaperLib.NumberFieldOrder.existsUnique_rowHNF_toSubmodule`,
  `PaperLib.NumberFieldOrder.index_eq_natAbs_det_of_rowHNF`,
  `PaperLib.NumberFieldOrder.isMonogenic_iff_exists_indexForm_natAbs_eq_one`, and
  `PaperLib.NumberFieldOrder.isMonogenic_iff_exists_indexForm_natAbs_eq_one_zero_fst`: row-HNF
  classification and index-form monogenicity criteria for number-field orders.
-/

public section

namespace PaperLib.Matrix

open scoped _root_.Matrix

/-! ### 1. Row-style Hermite normal form and `blockOne` -/

/-- A square integer matrix `M` is in **row-style Hermite normal form** if its transpose `Mᵀ` is
in (column-style, upper) Hermite normal form: `M` is lower triangular with positive diagonal
entries and subdiagonal entries reduced modulo the pivot above them (`0 ≤ M i j < M j j` for
`j < i`). -/
def IsRowHermiteNormalForm {d : ℕ} (M : _root_.Matrix (Fin d) (Fin d) ℤ) : Prop :=
  Mᵀ.IsHermiteNormalForm

/-- Definitional characterization of `PaperLib.Matrix.IsRowHermiteNormalForm`. -/
theorem isRowHermiteNormalForm_def {d : ℕ} (M : _root_.Matrix (Fin d) (Fin d) ℤ) :
    IsRowHermiteNormalForm M ↔ Mᵀ.IsHermiteNormalForm := Iff.rfl

/-- Entrywise characterization of `PaperLib.Matrix.IsRowHermiteNormalForm`. -/
theorem isRowHermiteNormalForm_iff {d : ℕ} (M : _root_.Matrix (Fin d) (Fin d) ℤ) :
    IsRowHermiteNormalForm M ↔
      (∀ ⦃i j : Fin d⦄, i < j → M i j = 0) ∧
      (∀ i : Fin d, 0 < M i i) ∧
      (∀ ⦃i j : Fin d⦄, j < i → 0 ≤ M i j ∧ M i j < M j j) := by
  refine ⟨fun hM ↦ ?_, fun ⟨hz, hd, hr⟩ ↦
    _root_.Matrix.IsHermitePivotedBy.isHermiteNormalForm (p := id)
      { strictMono := strictMono_id, pivot_pos := fun j ↦ hd j,
        eq_zero_of_lt := fun j {i} h ↦ hz h, nonneg_of_lt := fun {j j'} h ↦ (hr h).1,
        lt_pivot_of_lt := fun {j j'} h ↦ (hr h).2 }⟩
  have hp := hM.isHermitePivotedBy_id
  exact ⟨fun i j hij ↦ by simpa using hp.eq_zero_of_lt i hij, fun i ↦ hp.pivot_pos i,
    fun i j hji ↦ ⟨by simpa using hp.nonneg_of_lt hji, by simpa using hp.lt_pivot_of_lt hji⟩⟩

namespace IsRowHermiteNormalForm

variable {d : ℕ} {M : _root_.Matrix (Fin d) (Fin d) ℤ}

/-- Entries strictly above the main diagonal vanish in row-style Hermite normal form. -/
theorem eq_zero_of_lt (hM : IsRowHermiteNormalForm M) {i j : Fin d} (hij : i < j) :
    M i j = 0 := ((isRowHermiteNormalForm_iff M).mp hM).1 hij

/-- A matrix in row-style Hermite normal form is lower triangular. -/
theorem isLowerTriangular (hM : IsRowHermiteNormalForm M) : M.IsLowerTriangular :=
  fun _ _ hij ↦ hM.eq_zero_of_lt hij

/-- Every diagonal entry of a matrix in row-style Hermite normal form is positive. -/
theorem diag_pos (hM : IsRowHermiteNormalForm M) (i : Fin d) : 0 < M i i :=
  ((isRowHermiteNormalForm_iff M).mp hM).2.1 i

/-- Subdiagonal entries of a matrix in row-style Hermite normal form are nonnegative. -/
theorem nonneg_of_gt (hM : IsRowHermiteNormalForm M) {i j : Fin d} (hji : j < i) :
    0 ≤ M i j := (((isRowHermiteNormalForm_iff M).mp hM).2.2 hji).1

/-- Subdiagonal entries of a matrix in row-style Hermite normal form are strictly bounded by the
diagonal pivot above them. -/
theorem lt_diag_of_gt (hM : IsRowHermiteNormalForm M) {i j : Fin d} (hji : j < i) :
    M i j < M j j := (((isRowHermiteNormalForm_iff M).mp hM).2.2 hji).2

/-- The determinant of a matrix in row-style Hermite normal form equals the product of its
diagonal entries. -/
theorem det_eq_prod_diag (hM : IsRowHermiteNormalForm M) : M.det = ∏ i, M i i := by
  rw [← _root_.Matrix.det_transpose]
  simpa using _root_.Matrix.IsHermiteNormalForm.det_eq_prod_diag hM

/-- Every matrix in row-style Hermite normal form has strictly positive determinant. -/
theorem det_pos (hM : IsRowHermiteNormalForm M) : 0 < M.det := by
  rw [← _root_.Matrix.det_transpose]
  exact _root_.Matrix.IsHermiteNormalForm.det_pos hM

/-- The identity matrix is in row-style Hermite normal form. -/
theorem one : IsRowHermiteNormalForm (1 : _root_.Matrix (Fin d) (Fin d) ℤ) := by
  rw [isRowHermiteNormalForm_def, _root_.Matrix.transpose_one]
  exact _root_.Matrix.IsHermiteNormalForm.one

end IsRowHermiteNormalForm

section BlockOne

variable {R : Type*} {m n d : ℕ}

/-- Extend an `m × n` matrix `M` by bordering with `(1, 0, …, 0)` as row `0` and `(1, 0, …, 0)ᵀ`
as column `0`. -/
def blockOne [Zero R] [One R] (M : _root_.Matrix (Fin m) (Fin n) R) :
    _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) R :=
  _root_.Matrix.of (Fin.cases (Fin.cases 1 fun _ ↦ 0) (fun i ↦ Fin.cases 0 (M i)))

/-- Definitional equation for `PaperLib.Matrix.blockOne`. -/
theorem blockOne_def [Zero R] [One R] (M : _root_.Matrix (Fin m) (Fin n) R) :
    blockOne M =
      _root_.Matrix.of (Fin.cases (Fin.cases 1 fun _ ↦ 0) (fun i ↦ Fin.cases 0 (M i))) := by
  rfl

@[simp, grind =] theorem blockOne_zero_zero [Zero R] [One R]
    (M : _root_.Matrix (Fin m) (Fin n) R) :
    blockOne M 0 0 = 1 := by rfl

@[simp, grind =] theorem blockOne_zero_succ [Zero R] [One R]
    (M : _root_.Matrix (Fin m) (Fin n) R)
    (j : Fin n) : blockOne M 0 j.succ = 0 := by rfl

@[simp, grind =] theorem blockOne_succ_zero [Zero R] [One R]
    (M : _root_.Matrix (Fin m) (Fin n) R)
    (i : Fin m) : blockOne M i.succ 0 = 0 := by rfl

@[simp, grind =] theorem blockOne_succ_succ [Zero R] [One R]
    (M : _root_.Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) : blockOne M i.succ j.succ = M i j := by rfl

@[simp] theorem blockOne_transpose [Zero R] [One R] (M : _root_.Matrix (Fin m) (Fin n) R) :
    (blockOne M)ᵀ = blockOne Mᵀ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

@[simp] theorem blockOne_one [Zero R] [One R] :
    blockOne (1 : _root_.Matrix (Fin d) (Fin d) R) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [_root_.Matrix.one_apply, Fin.succ_ne_zero, Ne.symm]

@[simp] theorem blockOne_mul [Semiring R] {k : ℕ} (M : _root_.Matrix (Fin m) (Fin n) R)
    (N : _root_.Matrix (Fin n) (Fin k) R) : blockOne (M * N) = blockOne M * blockOne N := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [_root_.Matrix.mul_apply, Fin.sum_univ_succ]

/-- The determinant of `PaperLib.Matrix.blockOne M` equals `M.det`. -/
@[simp] theorem det_blockOne [CommRing R] (M : _root_.Matrix (Fin d) (Fin d) R) :
    (blockOne M).det = M.det := by
  rw [_root_.Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have htail : (∑ x : Fin d, (-1 : R) ^ (x.succ : ℕ) * blockOne M 0 x.succ *
      ((blockOne M).submatrix Fin.succ x.succ.succAbove).det) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp
  have hsub : (blockOne M).submatrix Fin.succ Fin.succ = M := by ext i j; simp
  rw [Fin.val_zero, pow_zero, one_mul, blockOne_zero_zero, one_mul,
    Fin.succAbove_zero, hsub, htail, add_zero]

/-- `PaperLib.Matrix.blockOne M` is in row-style Hermite normal form if and only if `M` is. -/
@[simp] theorem isRowHermiteNormalForm_blockOne_iff (M : _root_.Matrix (Fin d) (Fin d) ℤ) :
    IsRowHermiteNormalForm (blockOne M) ↔ IsRowHermiteNormalForm M := by
  rw [isRowHermiteNormalForm_iff, isRowHermiteNormalForm_iff]
  refine ⟨fun ⟨hz, hd, hr⟩ ↦ ⟨fun i j h ↦ by simpa using hz (Fin.succ_lt_succ_iff.mpr h),
    fun i ↦ by simpa using hd i.succ, fun i j h ↦ by simpa using hr (Fin.succ_lt_succ_iff.mpr h)⟩,
    fun ⟨hz, _hd, hr⟩ ↦ ⟨fun i j hij ↦ ?_, fun i ↦ by cases i using Fin.cases <;> simp [*],
      fun i j hji ↦ ?_⟩⟩
  · cases i using Fin.cases <;> cases j using Fin.cases
    · exact absurd hij (lt_irrefl _)
    · simp
    · exact absurd hij (Fin.not_lt_zero _)
    · exact hz (Fin.succ_lt_succ_iff.mp hij)
  · cases i using Fin.cases <;> cases j using Fin.cases
    · exact absurd hji (Fin.not_lt_zero _)
    · exact absurd hji (Fin.not_lt_zero _)
    · simp
    · simpa using hr (Fin.succ_lt_succ_iff.mp hji)

/-- A row-style Hermite normal form matrix whose first column is `(1, 0, …, 0)ᵀ` splits as
`PaperLib.Matrix.blockOne` of its bottom-right `(d × d)` minor, which is itself in
row-style HNF. -/
theorem eq_blockOne_of_isRowHermiteNormalForm
    {M : _root_.Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    (hM : IsRowHermiteNormalForm M) (h00 : M 0 0 = 1) (hcol : ∀ i ≠ 0, M i 0 = 0) :
    M = blockOne (M.submatrix Fin.succ Fin.succ) ∧
      IsRowHermiteNormalForm (M.submatrix Fin.succ Fin.succ) := by
  have heq : M = blockOne (M.submatrix Fin.succ Fin.succ) := by
    ext i j; cases i using Fin.cases <;> cases j using Fin.cases
    · simpa using h00
    · simpa using hM.eq_zero_of_lt (Fin.succ_pos _)
    · simpa using hcol _ (Fin.succ_ne_zero _)
    · rfl
  exact ⟨heq, by rw [← isRowHermiteNormalForm_blockOne_iff, ← heq]; exact hM⟩

end BlockOne

end PaperLib.Matrix

/-! ### 2. Full-rank sublattices, row-HNF classification, and index forms -/

namespace PaperLib.Module.Basis

open _root_.Matrix _root_.Module

section RowHNFLattice

variable {A : Type*} [AddCommGroup A] {d : ℕ} (b : Basis (Fin d) ℤ A)

/-- The canonical `ℤ`-basis of `b.latticeOfMatrix Mᵀ` formed by the rows `∑ j, M i j • b j`
when `M` is in row-style Hermite normal form. -/
noncomputable def basisOfIsRowHNF {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : PaperLib.Matrix.IsRowHermiteNormalForm M) :
    Basis (Fin d) ℤ (b.latticeOfMatrix Mᵀ) := by
  let v : Fin d → b.latticeOfMatrix Mᵀ := fun i ↦
    ⟨∑ j, M i j • b j, by rw [b.latticeOfMatrix_eq_span]; exact Submodule.subset_span ⟨i, rfl⟩⟩
  have hv_equiv (i : Fin d) : b.equivFun (v i : A) = M i := by
    change b.equivFun (∑ j, M i j • b j) = M i
    rw [← b.equivFun_symm_apply (M i), LinearEquiv.apply_symm_apply]
  have hmul_equiv (c : Fin d → ℤ) : b.equivFun (∑ i : Fin d, c i • (v i : A)) = Mᵀ *ᵥ c := by
    rw [map_sum]; ext j
    simp only [Finset.sum_apply, map_zsmul, Pi.smul_apply, smul_eq_mul, hv_equiv,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hli : LinearIndependent ℤ v := by
    refine linearIndependent_iff.mpr fun l hl ↦ ?_
    have hval : (∑ i : Fin d, l i • (v i : A)) = 0 := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using congrArg Subtype.val hl
    have hmul : Mᵀ *ᵥ (fun i ↦ l i) = Mᵀ *ᵥ 0 := by
      rw [Matrix.mulVec_zero, ← hmul_equiv]; simp [hval]
    have hl0 := (Matrix.mulVec_injective_iff.mpr hM.linearIndependent_cols) hmul
    ext i; exact congrFun hl0 i
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro x _; obtain ⟨c, hc⟩ := b.mem_latticeOfMatrix.mp x.2
    have hx : x = ∑ i : Fin d, c i • v i := by
      apply Subtype.ext; apply b.equivFun.injective; push_cast; rw [hmul_equiv, hc]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact Basis.mk hli hsp

@[simp, grind =] theorem coe_basisOfIsRowHNF {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : PaperLib.Matrix.IsRowHermiteNormalForm M) (i : Fin d) :
    ((basisOfIsRowHNF b hM i : b.latticeOfMatrix Mᵀ) : A) = ∑ j, M i j • b j := by
  simp [basisOfIsRowHNF]

/-- A sublattice cut out by a square row-HNF matrix has rank `d`. -/
theorem finrank_latticeOfMatrix_eq_of_isRowHNF {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : PaperLib.Matrix.IsRowHermiteNormalForm M) :
    Module.finrank ℤ (b.latticeOfMatrix Mᵀ) = d := by
  rw [Module.finrank_eq_card_basis (basisOfIsRowHNF b hM), Fintype.card_fin]

/-- The additive quotient index `[A : b.latticeOfMatrix Mᵀ]` equals `M.det.natAbs` whenever `M`
is in row-style Hermite normal form. -/
theorem cardQuot_latticeOfMatrix_of_isRowHNF {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : PaperLib.Matrix.IsRowHermiteNormalForm M) :
    (b.latticeOfMatrix Mᵀ).cardQuot = M.det.natAbs := by
  have : Module.Free ℤ A := Module.Free.of_basis b
  have : Module.Finite ℤ A := Module.Finite.of_basis b
  have hdet : b.det ((↑) ∘ basisOfIsRowHNF b hM) = M.det := by
    rw [Basis.det_apply, ← Matrix.det_transpose]; congr 1; ext i j
    simp [Basis.toMatrix_apply, Finsupp.single_apply]
  rw [Submodule.cardQuot_apply, ← hdet]
  exact (Submodule.natAbs_det_basis_change b _ (basisOfIsRowHNF b hM)).symm

/-- Integer-valued form of `cardQuot_latticeOfMatrix_of_isRowHNF`. -/
theorem intCast_cardQuot_latticeOfMatrix_of_isRowHNF {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : PaperLib.Matrix.IsRowHermiteNormalForm M) :
    ((b.latticeOfMatrix Mᵀ).cardQuot : ℤ) = M.det := by
  rw [cardQuot_latticeOfMatrix_of_isRowHNF b hM, Int.natAbs_of_nonneg hM.det_pos.le]

/-- Every full-rank `ℤ`-submodule `L` of `A` is represented by a unique square matrix `M` in
row-style Hermite normal form via `b.latticeOfMatrix Mᵀ = L`. -/
theorem existsUnique_isRowHNF_latticeOfMatrix (L : Submodule ℤ A) (hL : Module.finrank ℤ L = d) :
    ∃! M : Matrix (Fin d) (Fin d) ℤ,
      PaperLib.Matrix.IsRowHermiteNormalForm M ∧ b.latticeOfMatrix Mᵀ = L := by
  let L' : Submodule ℤ (Fin d → ℤ) := L.map (b.equivFun : A →ₗ[ℤ] Fin d → ℤ)
  have hL' : Module.finrank ℤ L' = d := by
    simpa [L'] using (LinearEquiv.finrank_map_eq b.equivFun L).trans hL
  obtain ⟨k, H, hH, hHL⟩ := Matrix.exists_isHermiteNormalForm_range_mulVecLin_eq L'
  have hk : d = k := by have hr := hH.rank_eq; rw [Matrix.rank, hHL, hL'] at hr; exact hr
  subst hk
  refine ⟨Hᵀ, ⟨by simpa [PaperLib.Matrix.IsRowHermiteNormalForm] using hH,
    b.latticeOfMatrix_eq_iff.mpr (by simpa using hHL)⟩, fun M' ⟨hM', hM'L⟩ ↦ ?_⟩
  have hT : M'ᵀ = H := Matrix.IsHermiteNormalForm.eq_of_range_mulVecLin_eq hM' hH
    ((b.latticeOfMatrix_eq_iff.mp hM'L).trans hHL.symm)
  exact Matrix.transpose_injective (by simpa using hT)

/-- Equivalence between `d × d` row-style Hermite normal form matrices and full-rank `ℤ`-submodules
of a rank-`d` free `ℤ`-module `A` with fixed basis `b`. -/
noncomputable def rowHNFLatticeEquiv :
    {M : Matrix (Fin d) (Fin d) ℤ // PaperLib.Matrix.IsRowHermiteNormalForm M} ≃
      {L : Submodule ℤ A // Module.finrank ℤ L = d} where
  toFun M := ⟨b.latticeOfMatrix M.1ᵀ, finrank_latticeOfMatrix_eq_of_isRowHNF b M.2⟩
  invFun L :=
    ⟨(existsUnique_isRowHNF_latticeOfMatrix b L.1 L.2).choose,
      (existsUnique_isRowHNF_latticeOfMatrix b L.1 L.2).choose_spec.1.1⟩
  left_inv M := Subtype.ext
    ((existsUnique_isRowHNF_latticeOfMatrix b (b.latticeOfMatrix M.1ᵀ)
      (finrank_latticeOfMatrix_eq_of_isRowHNF b M.2)).choose_spec.2 M.1 ⟨M.2, rfl⟩).symm
  right_inv L :=
    Subtype.ext (existsUnique_isRowHNF_latticeOfMatrix b L.1 L.2).choose_spec.1.2

@[simp] theorem coe_rowHNFLatticeEquiv
    (M : {M : Matrix (Fin d) (Fin d) ℤ // PaperLib.Matrix.IsRowHermiteNormalForm M}) :
    (rowHNFLatticeEquiv b M).1 = b.latticeOfMatrix M.1ᵀ := by rfl

@[simp] theorem latticeOfMatrix_transpose_rowHNFLatticeEquiv_symm
    (L : {L : Submodule ℤ A // Module.finrank ℤ L = d}) :
    b.latticeOfMatrix ((rowHNFLatticeEquiv b).symm L).1ᵀ = L.1 :=
  (existsUnique_isRowHNF_latticeOfMatrix b L.1 L.2).choose_spec.1.2

/-- Characterization of the inverse equivalence `rowHNFLatticeEquiv.symm`. -/
theorem rowHNFLatticeEquiv_symm_eq_iff
    (L : {L : Submodule ℤ A // Module.finrank ℤ L = d})
    (M : {M : Matrix (Fin d) (Fin d) ℤ // PaperLib.Matrix.IsRowHermiteNormalForm M}) :
    (rowHNFLatticeEquiv b).symm L = M ↔ b.latticeOfMatrix M.1ᵀ = L.1 := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, coe_rowHNFLatticeEquiv, eq_comm]

@[simp] theorem rowHNFLatticeEquiv_one :
    rowHNFLatticeEquiv b ⟨1, PaperLib.Matrix.IsRowHermiteNormalForm.one⟩ =
      ⟨⊤, by rw [finrank_top, Module.finrank_eq_card_basis b, Fintype.card_fin]⟩ := by
  apply Subtype.ext; simp

@[simp] theorem rowHNFLatticeEquiv_symm_top :
    (rowHNFLatticeEquiv b).symm
        ⟨⊤, by rw [finrank_top, Module.finrank_eq_card_basis b, Fintype.card_fin]⟩ =
      ⟨1, PaperLib.Matrix.IsRowHermiteNormalForm.one⟩ := by
  rw [Equiv.symm_apply_eq]; exact (rowHNFLatticeEquiv_one b).symm

/-- The additive index of the sublattice associated to `M` equals `M.det.natAbs`. -/
theorem cardQuot_coe_rowHNFLatticeEquiv
    (M : {M : Matrix (Fin d) (Fin d) ℤ // PaperLib.Matrix.IsRowHermiteNormalForm M}) :
    (rowHNFLatticeEquiv b M).1.cardQuot = M.1.det.natAbs :=
  cardQuot_latticeOfMatrix_of_isRowHNF b M.2

end RowHNFLattice

/-- If `b 0 = 1` in a ring `A` and `1` lies in the row-HNF lattice `b.latticeOfMatrix Mᵀ`, then
the `0`-th column of `M` is `(1, 0, …, 0)ᵀ`. -/
theorem one_mem_latticeOfMatrix_of_isRowHNF {A : Type*} [Ring A] {d : ℕ} [NeZero d]
    (b : Basis (Fin d) ℤ A) (hb0 : b 0 = 1) {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : PaperLib.Matrix.IsRowHermiteNormalForm M) (h1 : (1 : A) ∈ b.latticeOfMatrix Mᵀ) :
    M 0 0 = 1 ∧ ∀ i ≠ 0, M i 0 = 0 := by
  have hrange : b.equivFun (1 : A) ∈ LinearMap.range Mᵀ.mulVecLin := b.mem_latticeOfMatrix.mp h1
  have heq : b.equivFun (1 : A) = Pi.single 0 1 := by
    ext i; by_cases hi : i = 0 <;> simp [← hb0, hi, Ne.symm]
  rw [heq] at hrange
  have hdvd : M 0 0 ∣ 1 := by
    simpa using hM.isHermitePivotedBy_id.pivot_dvd_of_mem_range_mulVecLin hrange (j := 0)
      fun i (hi : 0 < i) ↦ by simp [hi.ne']
  have h00 : M 0 0 = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with h | h
    · exact h
    · exact absurd (hM.diag_pos 0) (by omega)
  refine ⟨h00, fun i hi ↦ ?_⟩
  have hpos := Fin.pos_iff_ne_zero.mpr hi
  have hge := hM.nonneg_of_gt hpos
  have hlt := hM.lt_diag_of_gt hpos
  omega

/-- Under a ring homomorphism `f : O' →+* O` mapping `b' i` to `∑ j, M i j • b j`, the index form
transforms by `M.det * I_{b'}(x) = I_b(x ᵥ* M)`. -/
theorem indexForm_comp_ringHom {O O' : Type*} [CommRing O] [CommRing O'] {d : ℕ}
    (b : Basis (Fin d) ℤ O) (b' : Basis (Fin d) ℤ O') (f : O' →+* O)
    (M : Matrix (Fin d) (Fin d) ℤ) (hb' : ∀ i, f (b' i) = ∑ j, M i j • b j)
    (x : Fin d → ℤ) :
    M.det * PaperLib.NumberField.indexForm b' x = PaperLib.NumberField.indexForm b (x ᵥ* M) := by
  let α' : O' := ∑ i : Fin d, x i • b' i
  have hfα : f α' = ∑ j : Fin d, (x ᵥ* M) j • b j := by
    simp only [α', map_sum, map_zsmul, hb', Finset.smul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [Matrix.vecMul, dotProduct, mul_smul, Finset.sum_smul]
  have hmat : b.toMatrix (PaperLib.NumberField.powerTuple d (∑ j, (x ᵥ* M) j • b j)) =
      Mᵀ * b'.toMatrix (PaperLib.NumberField.powerTuple d α') := by
    rw [← hfα]; ext j k
    have hpow : f (α' ^ (k : ℕ)) =
        ∑ i : Fin d, b'.toMatrix (PaperLib.NumberField.powerTuple d α') i k • f (b' i) := by
      have hdecomp : α' ^ (k : ℕ) =
          ∑ i : Fin d, b'.toMatrix (PaperLib.NumberField.powerTuple d α') i k • b' i := by
        simpa [PaperLib.NumberField.powerTuple_apply] using
          (b'.sum_toMatrix_smul_self (PaperLib.NumberField.powerTuple d α') k).symm
      rw [hdecomp]; simp only [map_sum, map_zsmul]
    simp only [Basis.toMatrix_apply, PaperLib.NumberField.powerTuple_apply, ← map_pow, hpow,
      map_sum, map_zsmul, hb', Basis.repr_self, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [PaperLib.NumberField.indexForm_eq_det_toMatrix,
    PaperLib.NumberField.indexForm_eq_det_toMatrix, hmat, Matrix.det_mul, Matrix.det_transpose]

/-- Specialization of `PaperLib.Module.Basis.indexForm_comp_ringHom` to a `ℤ`-subalgebra `O'`
of `O`. -/
theorem indexForm_comp_basis_change {O : Type*} [CommRing O] [Algebra ℤ O]
    (O' : Subalgebra ℤ O) {d : ℕ} (b : Basis (Fin d) ℤ O) (b' : Basis (Fin d) ℤ O')
    (M : Matrix (Fin d) (Fin d) ℤ) (hb' : ∀ i, (b' i : O) = ∑ j, M i j • b j) (x : Fin d → ℤ) :
    M.det * PaperLib.NumberField.indexForm b' x = PaperLib.NumberField.indexForm b (x ᵥ* M) :=
  indexForm_comp_ringHom b b' O'.val.toRingHom M hb' x

end PaperLib.Module.Basis

/-! ### 3. Extension lemmas on `NumberFieldOrder` -/

section Orders

open Matrix Module
open scoped _root_.NumberField nonZeroDivisors

namespace PaperLib.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K]

/-- Every order `O` in a number field `K` is a free `ℤ`-module of rank `[K : ℚ]`. -/
theorem finrank_toSubalgebra (O : TauCeti.GlobalNumberFields.NumberFieldOrder K) :
    Module.finrank ℤ O.toSubalgebra = Module.finrank ℚ K := by
  classical
  have : Module.Free ℤ O.toSubalgebra := Module.free_of_finite_type_torsion_free'
  set bO := Module.Free.chooseBasis ℤ O.toSubalgebra
  let bK := bO.localizationLocalization ℚ ℤ⁰ K
  rw [Module.finrank_eq_card_chooseBasisIndex, Module.finrank_eq_card_basis bK]

/-- Inside `𝓞 K`, the underlying `ℤ`-submodule of an order `O` has rank `[K : ℚ]`. -/
theorem finrank_toRingOfIntegers (O : TauCeti.GlobalNumberFields.NumberFieldOrder K) :
    Module.finrank ℤ (Subalgebra.toSubmodule O.toRingOfIntegers) = Module.finrank ℚ K := by
  let e : O.toRingOfIntegers ≃ₗ[ℤ] O.toSubalgebra :=
    O.toRingOfIntegersEquiv.toAddEquiv.toIntLinearEquiv
  rw [((Subalgebra.toSubmoduleEquiv O.toRingOfIntegers).trans e).finrank_eq,
    finrank_toSubalgebra O]

/-- Relative to any integral basis `ω` of `𝓞 K`, an order `O` corresponds to a unique matrix `M`
in row-style Hermite normal form with `ω.latticeOfMatrix Mᵀ = Subalgebra.toSubmodule
O.toRingOfIntegers`. -/
theorem existsUnique_rowHNF_toSubmodule (O : TauCeti.GlobalNumberFields.NumberFieldOrder K)
    (ω : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) :
    ∃! M : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℤ,
      PaperLib.Matrix.IsRowHermiteNormalForm M ∧
        ω.latticeOfMatrix Mᵀ = Subalgebra.toSubmodule O.toRingOfIntegers :=
  PaperLib.Module.Basis.existsUnique_isRowHNF_latticeOfMatrix ω _ (finrank_toRingOfIntegers O)

/-- The order index `[𝓞 K : O]` equals the determinant of the row-HNF matrix representing `O`
in an integral basis `ω` of `𝓞 K`. -/
theorem index_eq_natAbs_det_of_rowHNF (O : TauCeti.GlobalNumberFields.NumberFieldOrder K) {d : ℕ}
    (ω : Module.Basis (Fin d) ℤ (𝓞 K)) {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : PaperLib.Matrix.IsRowHermiteNormalForm M)
    (hML : ω.latticeOfMatrix Mᵀ = Subalgebra.toSubmodule O.toRingOfIntegers) :
    O.index = M.det.natAbs := by
  rw [O.index_def, ← Submodule.cardQuot_apply, ← hML]
  exact PaperLib.Module.Basis.cardQuot_latticeOfMatrix_of_isRowHNF ω hM

/-- Integer-valued form of `index_eq_natAbs_det_of_rowHNF`. -/
theorem intCast_index_eq_det_of_rowHNF (O : TauCeti.GlobalNumberFields.NumberFieldOrder K) {d : ℕ}
    (ω : Module.Basis (Fin d) ℤ (𝓞 K)) {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : PaperLib.Matrix.IsRowHermiteNormalForm M)
    (hML : ω.latticeOfMatrix Mᵀ = Subalgebra.toSubmodule O.toRingOfIntegers) :
    (O.index : ℤ) = M.det := by
  rw [O.index_def, ← Submodule.cardQuot_apply, ← hML]
  exact PaperLib.Module.Basis.intCast_cardQuot_latticeOfMatrix_of_isRowHNF ω hM

/-- When `ω 0 = 1`, the row-HNF matrix representing an order `O` has first column
`(1, 0, …, 0)ᵀ`. -/
theorem rowHNF_col_zero_of_one (O : TauCeti.GlobalNumberFields.NumberFieldOrder K) {d : ℕ}
    [NeZero d] (ω : Module.Basis (Fin d) ℤ (𝓞 K)) (hω0 : ω 0 = 1)
    {M : Matrix (Fin d) (Fin d) ℤ} (hM : PaperLib.Matrix.IsRowHermiteNormalForm M)
    (hML : ω.latticeOfMatrix Mᵀ = Subalgebra.toSubmodule O.toRingOfIntegers) :
    M 0 0 = 1 ∧ ∀ i ≠ 0, M i 0 = 0 :=
  PaperLib.Module.Basis.one_mem_latticeOfMatrix_of_isRowHNF ω hω0 hM
    (hML ▸ (O.toRingOfIntegers.one_mem : (1 : 𝓞 K) ∈ Subalgebra.toSubmodule O.toRingOfIntegers))

/-- Relating the index form of an order basis `bO` to that of an integral basis `ω` of `𝓞 K`
via a row-HNF change-of-basis matrix `M`. -/
theorem index_mul_indexForm_eq_of_rowHNF (O : TauCeti.GlobalNumberFields.NumberFieldOrder K) {d : ℕ}
    (ω : Module.Basis (Fin d) ℤ (𝓞 K)) (bO : Module.Basis (Fin d) ℤ O.toSubalgebra)
    {M : Matrix (Fin d) (Fin d) ℤ} (hM : PaperLib.Matrix.IsRowHermiteNormalForm M)
    (hML : ω.latticeOfMatrix Mᵀ = Subalgebra.toSubmodule O.toRingOfIntegers)
    (hbO : ∀ i, ((O.toRingOfIntegersEquiv.symm (bO i) : O.toRingOfIntegers) : 𝓞 K) =
      ∑ j, M i j • ω j) (x : Fin d → ℤ) :
    (O.index : ℤ) * PaperLib.NumberField.indexForm bO x =
      PaperLib.NumberField.indexForm ω (x ᵥ* M) := by
  rw [intCast_index_eq_det_of_rowHNF O ω hM hML]
  exact PaperLib.Module.Basis.indexForm_comp_ringHom ω bO
    (O.toRingOfIntegers.val.toRingHom.comp O.toRingOfIntegersEquiv.symm.toRingHom) M hbO x

/-- An order `O` in a number field `K` is monogenic if and only if the index form attached to a
`ℤ`-basis `b` of `O` takes value `±1` at some integer vector `x`. -/
theorem isMonogenic_iff_exists_indexForm_natAbs_eq_one
    (O : TauCeti.GlobalNumberFields.NumberFieldOrder K) {d : ℕ}
    (b : Module.Basis (Fin d) ℤ O.toSubalgebra) :
    IsMonogenic O ↔ ∃ x : Fin d → ℤ, (PaperLib.NumberField.indexForm b x).natAbs = 1 := by
  have hd : Module.finrank ℚ K = d := by
    rw [← finrank_toSubalgebra O, Module.finrank_eq_card_basis b, Fintype.card_fin]
  rw [isMonogenic_def O, PaperLib.NumberField.isMonogenicRing_def]
  constructor
  · rintro ⟨ξ, hξ⟩
    let pb := (powerBasisOfMonogenizer O ξ hξ).reindex (finCongr hd)
    refine ⟨fun i ↦ b.repr ξ i, Int.isUnit_iff_natAbs_eq.mp ?_⟩
    have hpow : PaperLib.NumberField.powerTuple d ξ = pb := by
      ext k; simp [pb, PaperLib.NumberField.powerTuple_apply, powerBasisOfMonogenizer_apply]
    rw [PaperLib.NumberField.indexForm_def, b.sum_repr ξ, hpow]
    exact b.isUnit_det pb
  · rintro ⟨x, hx⟩
    have hunit : IsUnit (b.det (PaperLib.NumberField.powerTuple d (∑ i, x i • b i))) := by
      rw [← PaperLib.NumberField.indexForm_def]; exact Int.isUnit_iff_natAbs_eq.mpr hx
    have hspan : Submodule.span ℤ
        (Set.range (PaperLib.NumberField.powerTuple d (∑ i, x i • b i))) = ⊤ :=
      (b.is_basis_iff_det.mpr hunit).2
    have hle : Submodule.span ℤ
          (Set.range (PaperLib.NumberField.powerTuple d (∑ i, x i • b i))) ≤
        Subalgebra.toSubmodule (Algebra.adjoin ℤ ({∑ i, x i • b i} : Set O.toSubalgebra)) :=
      Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun k ↦ by
        rw [PaperLib.NumberField.powerTuple_apply]
        exact Subalgebra.pow_mem _
          (Algebra.subset_adjoin (Set.mem_singleton (∑ i, x i • b i))) (k : ℕ)
    refine ⟨∑ i, x i • b i, ?_⟩
    rw [PaperLib.NumberField.isRingMonogenizer_def, eq_top_iff]
    exact fun _ _ ↦ hle (hspan ▸ trivial)

/-- When `b 0 = 1`, monogenicity of `O` is equivalent to
`|(PaperLib.NumberField.indexForm b x)| = 1` for some vector `x` with `x 0 = 0`. -/
theorem isMonogenic_iff_exists_indexForm_natAbs_eq_one_zero_fst
    (O : TauCeti.GlobalNumberFields.NumberFieldOrder K) {d : ℕ} [NeZero d]
    (b : Module.Basis (Fin d) ℤ O.toSubalgebra) (hb0 : b 0 = 1) :
    IsMonogenic O ↔
      ∃ x : Fin d → ℤ, x 0 = 0 ∧ (PaperLib.NumberField.indexForm b x).natAbs = 1 := by
  rw [isMonogenic_iff_exists_indexForm_natAbs_eq_one O b]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨Function.update x 0 0, Function.update_self 0 0 x, ?_⟩,
    fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩
  have hupd : Function.update x 0 0 = Function.update x 0 (x 0 + (-x 0)) := by simp
  rw [hupd, PaperLib.NumberField.indexForm_add_intCast b hb0, hx]

end PaperLib.NumberFieldOrder

end Orders

/-! ### 4. Concrete examples -/

namespace PaperLib.GaussianInt

open _root_.Matrix _root_.Module

/-- The `2 × 2` row-HNF matrix `blockOne !![2]` representing the index-`2` order `ℤ[2i]` inside
`GaussianInt`. -/
def indexTwoMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  PaperLib.Matrix.blockOne (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℤ))

/-- `PaperLib.GaussianInt.indexTwoMatrix` is in row-style Hermite normal form. -/
theorem isRowHermiteNormalForm_indexTwoMatrix :
    PaperLib.Matrix.IsRowHermiteNormalForm indexTwoMatrix := by
  rw [indexTwoMatrix, PaperLib.Matrix.isRowHermiteNormalForm_blockOne_iff,
    PaperLib.Matrix.isRowHermiteNormalForm_iff]
  refine ⟨fun i j hij ↦ absurd hij (by omega), fun i ↦ by fin_cases i; decide,
    fun i j hji ↦ absurd hji (by omega)⟩

/-- The `2 × 2` diagonal row-HNF matrix `diag(2, 1)` cutting out the non-unital sublattice
`2ℤ + ℤi ⊆ GaussianInt`. -/
def nonUnitalMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else 1) else 0

/-- `PaperLib.GaussianInt.nonUnitalMatrix` is in row-style Hermite normal form. -/
theorem isRowHermiteNormalForm_nonUnitalMatrix :
    PaperLib.Matrix.IsRowHermiteNormalForm nonUnitalMatrix := by
  rw [PaperLib.Matrix.isRowHermiteNormalForm_iff]
  refine ⟨fun i j hij ↦ by simp [nonUnitalMatrix, hij.ne],
    fun i ↦ by fin_cases i <;> decide,
    fun i j hji ↦ by fin_cases i <;> fin_cases j <;> simp_all [nonUnitalMatrix]⟩

/-- The sublattice `2ℤ + ℤi ⊆ GaussianInt` is a full-rank sublattice of index `2` represented
by a row-HNF matrix, yet `1` does not belong to it (so it is not an order). -/
theorem not_one_mem_nonUnitalLattice :
    let b := PaperLib.NumberField.gaussianIntBasis
    let L := b.latticeOfMatrix nonUnitalMatrixᵀ
    Module.finrank ℤ L = 2 ∧ L.cardQuot = 2 ∧ (1 : GaussianInt) ∉ L := by
  intro b L
  have hM := isRowHermiteNormalForm_nonUnitalMatrix
  refine ⟨PaperLib.Module.Basis.finrank_latticeOfMatrix_eq_of_isRowHNF b hM, ?_, fun h1 ↦ ?_⟩
  · rw [PaperLib.Module.Basis.cardQuot_latticeOfMatrix_of_isRowHNF b hM]
    have hdet : nonUnitalMatrix.det = 2 := by rw [Matrix.det_fin_two]; simp [nonUnitalMatrix]
    rw [hdet]; decide
  · have hcol := PaperLib.Module.Basis.one_mem_latticeOfMatrix_of_isRowHNF b
      PaperLib.NumberField.gaussianIntBasis_zero hM h1
    have h2 : nonUnitalMatrix 0 0 = 2 := by simp [nonUnitalMatrix]
    omega

end PaperLib.GaussianInt

namespace PaperLib.NumberField

/-- The maximal order of `ℚ(i) = CyclotomicField 4 ℚ` is monogenic, so any integral basis `b`
with `b 0 = 1` admits an index-form unit with `0`-th coordinate `0`. -/
theorem maximalOrder_cyclotomicField_four_exists_indexForm_eq_one :
    let K := CyclotomicField 4 ℚ
    let O := TauCeti.GlobalNumberFields.maximalNumberFieldOrder K
    ∀ (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ O.toSubalgebra),
      b ⟨0, Module.finrank_pos⟩ = 1 → ∃ x : Fin (Module.finrank ℚ K) → ℤ,
        x ⟨0, Module.finrank_pos⟩ = 0 ∧ (PaperLib.NumberField.indexForm b x).natAbs = 1 := by
  intro K O b hb0
  have : NeZero (Module.finrank ℚ K) := ⟨Module.finrank_pos.ne'⟩
  change b 0 = 1 at hb0
  change ∃ x, x 0 = 0 ∧ (PaperLib.NumberField.indexForm b x).natAbs = 1
  rw [← PaperLib.NumberFieldOrder.isMonogenic_iff_exists_indexForm_natAbs_eq_one_zero_fst O b hb0,
    PaperLib.NumberFieldOrder.isMonogenic_def,
    ← isMonogenic_iff_isMonogenicRing_maximalOrder]
  exact TauCeti.NumberField.isMonogenic_cyclotomicField_four

/-- On the rank-`3` commutative `ℤ`-algebra `ℤ × ℤ × ℤ` equipped with the unital basis
`((1, 1, 1), (0, 1, 0), (0, 0, 1))`, the index form evaluates to `x₁ x₂ (x₂ - x₁)`, which is
always even and hence never takes value `±1`. -/
theorem not_natAbs_indexForm_eq_one_intTriple :
    ∃ b : Module.Basis (Fin 3) ℤ (ℤ × ℤ × ℤ), b 0 = 1 ∧
      ∀ x : Fin 3 → ℤ, (PaperLib.NumberField.indexForm b x).natAbs ≠ 1 := by
  let b : Module.Basis (Fin 3) ℤ (ℤ × ℤ × ℤ) := Module.Basis.ofEquivFun
    { toFun := fun v ↦ ![v.1, v.2.1 - v.1, v.2.2 - v.1]
      invFun := fun f ↦ (f 0, f 0 + f 1, f 0 + f 2)
      map_add' := fun u v ↦ by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun c v ↦ by ext k; fin_cases k <;> simp <;> ring
      left_inv := fun v ↦ by ext <;> simp
      right_inv := fun f ↦ by ext k; fin_cases k <;> simp }
  have hb0 : b 0 = 1 := by ext <;> simp [b]
  refine ⟨b, hb0, fun x hx ↦ ?_⟩
  have hshift :
      PaperLib.NumberField.indexForm b x = PaperLib.NumberField.indexForm b ![0, x 1, x 2] := by
    have hupd : Function.update x 0 (x 0 + (-x 0)) = ![0, x 1, x 2] := by
      ext k; fin_cases k <;> simp
    rw [← hupd, PaperLib.NumberField.indexForm_add_intCast b hb0]
  have heval : PaperLib.NumberField.indexForm b ![0, x 1, x 2] = x 1 * x 2 * (x 2 - x 1) := by
    have hsum : ∑ i : Fin 3, (![0, x 1, x 2] : Fin 3 → ℤ) i • b i = (0, x 1, x 2) := by
      ext <;> simp [Fin.sum_univ_three, b]
    rw [PaperLib.NumberField.indexForm_eq_det_toMatrix, hsum, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, PaperLib.NumberField.powerTuple_apply, b]; ring
  rw [hshift, heval] at hx
  have hmod : (x 1 * x 2 * (x 2 - x 1)) % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one (x 1) with h1 | h1 <;>
      rcases Int.emod_two_eq_zero_or_one (x 2) with h2 | h2 <;>
      simp [Int.mul_emod, Int.sub_emod, h1, h2]
  rcases Int.natAbs_eq_iff.mp hx with h | h <;> omega

end PaperLib.NumberField
