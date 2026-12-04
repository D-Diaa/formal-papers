/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.Analysis.Matrix.LogDet
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Interoperability Bridges for Cholesky, Schur Complements, `log det`, and Positive-Definite Cones

This module establishes exact interoperability bridges across the matrix factorization,
positive-definite cone, log-determinant, Schur-complement, and Woodbury APIs in `Mathlib`,
`TauCeti`, and `PaperLib`, entirely under standard Lean axioms.

## Cholesky convention reconciliation

Three distinct Cholesky conventions coexist in upstream libraries:
1. `Matrix.PosDef.choleskyUpper` (`PaperLib.Analysis.Matrix.UnitarySVD`): upper-triangular
   factor `R` with positive diagonal satisfying `Rᴴ * R = S` (over `ℝ`: `Rᵀ * R = S`).
2. `TauCeti.cholesky` (`TauCeti.LinearAlgebra.Matrix.Cholesky.Basic`): lower-triangular real factor
   `L` with positive diagonal satisfying `L * Lᵀ = A`.
3. `Matrix.PosSemidef.choleskyLower` (`PaperLib.Analysis.Matrix.Cholesky`): lower-triangular
   factor `L` with nonnegative diagonal satisfying `Lᴴ * L = M` (not `L * Lᴴ = M`).

We define `Matrix.FactorizationInterop.choleskyLower hS := hS.choleskyUpperᴴ` as the canonical
lower-triangular positive-diagonal factor satisfying `L * Lᴴ = S`. Over `ℝ` on `Fin p`, it agrees
identically with `(TauCeti.cholesky A).1`, whereas on non-diagonal positive-definite matrices such
as `![![1, 1], ![1, 2]]` the `Lᴴ * L = S` factor `hS.posSemidef.choleskyLower` is strictly distinct
from `(TauCeti.cholesky A).1`, yet satisfies the exact inversion duality
`(hS.posSemidef.choleskyLower)⁻¹ = choleskyLower hS.inv` and shares the same determinant and
log-determinant formulas `S.det = (∏ i, L i i) ^ 2` and
`Real.log S.det = 2 * ∑ i, Real.log (L i i)`.

## Main declarations

- **Positive-definite carrier equivalence**:
  `Matrix.FactorizationInterop.posDefMatrixEquivTauCeti`,
  `Matrix.FactorizationInterop.posDefMatrixHomeomorphTauCeti`.
- **Canonical lower Cholesky factor and three-way Cholesky bridges**:
  `Matrix.FactorizationInterop.choleskyLower`,
  `Matrix.FactorizationInterop.choleskyLower_mul_conjTranspose`,
  `Matrix.FactorizationInterop.eq_choleskyLower_of_isLowerTriangular`,
  `Matrix.FactorizationInterop.choleskyLower_eq_tauCeti_cholesky`,
  `Matrix.FactorizationInterop.choleskyUpper_eq_transpose_tauCeti_cholesky`,
  `Matrix.FactorizationInterop.inv_posSemidef_choleskyLower_eq_choleskyLower_inv`,
  `Matrix.FactorizationInterop.posSemidef_choleskyLower_eq_inv_tauCeti_cholesky_inv`,
  `Matrix.FactorizationInterop.det_eq_prod_choleskyLower_diag_sq`,
  `Matrix.FactorizationInterop.log_det_eq_two_mul_sum_log_choleskyLower_diag`,
  `Matrix.FactorizationInterop.log_det_eq_two_mul_sum_log_tauCeti_cholesky_diag`,
  `Matrix.FactorizationInterop.log_det_eq_two_mul_sum_log_posSemidef_choleskyLower_diag`.
- **Log-determinant cross-stack bridge**:
  `Matrix.FactorizationInterop.logDet_eq_tauCeti_logDet`,
  `Matrix.FactorizationInterop.negLogDetEReal_eq_neg_log_det_sub_integral_trace`,
  `Matrix.FactorizationInterop.negLogDetEReal_eq_neg_two_mul_sum_log_tauCeti_cholesky`.
- **Block `PosDef`/`PosSemidef` Schur complements, Haynsworth determinant, and Woodbury bridge**:
  `Matrix.FactorizationInterop.fromBlocks_posSemidef_iff_schurComplement_of_posDef₁₁`,
  `Matrix.FactorizationInterop.fromBlocks_posSemidef_iff_schurComplement_of_posDef₂₂`,
  `Matrix.FactorizationInterop.fromBlocks_posDef_iff_schurComplement`,
  `Matrix.FactorizationInterop.fromBlocks_posDef_iff_schurComplement₂₂`,
  `Matrix.FactorizationInterop.det_fromBlocks_eq_mul_det_schurComplement₁₁`,
  `Matrix.FactorizationInterop.det_fromBlocks_eq_mul_det_schurComplement₂₂`,
  `Matrix.FactorizationInterop.log_det_fromBlocks_eq_add_log_det_schurComplement`,
  `Matrix.FactorizationInterop.fromBlocks_inv_toBlocks₁₁_eq_schur_and_woodbury`,
  `Matrix.FactorizationInterop.posDef_woodbury_inv_eq_fromBlocks_inv_toBlocks₁₁`.
- **Non-degenerate witnesses**:
  `Matrix.FactorizationInterop.cholesky_convention_bridge_and_separation_witness_fin_two`,
  `Matrix.FactorizationInterop.fromBlocks_schur_posDef_woodbury_witness`.
-/

public section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Matrix.FactorizationInterop

/-! ### 1. Positive-Definite Carrier Equivalence (`Matrix.PosDefMatrix` ↔ `TauCeti.PosDefMatrix`) -/

section PosDefCarrierEquiv

/-- Canonical bijection between `Matrix.PosDefMatrix (Fin n)` and `TauCeti.PosDefMatrix n`
preserving the underlying `n × n` real matrix. -/
def posDefMatrixEquivTauCeti (n : ℕ) :
    Matrix.PosDefMatrix (Fin n) ≃ TauCeti.PosDefMatrix n where
  toFun Q := ⟨⟨Q.val, Matrix.isHermitian_iff_isSelfAdjoint.mp Q.prop.isHermitian⟩, Q.prop⟩
  invFun A := ⟨A.1.1, A.2⟩
  left_inv Q := by
    cases Q
    rfl
  right_inv A := by
    rcases A with ⟨⟨M, hM⟩, hpd⟩
    rfl

/-- `posDefMatrixEquivTauCeti` preserves the underlying `Matrix (Fin n) (Fin n) ℝ`. -/
@[simp, grind =]
theorem posDefMatrixEquivTauCeti_apply_val (n : ℕ) (Q : Matrix.PosDefMatrix (Fin n)) :
    ((posDefMatrixEquivTauCeti n Q).1 : Matrix (Fin n) (Fin n) ℝ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

/-- `(posDefMatrixEquivTauCeti n).symm` preserves the underlying `Matrix (Fin n) (Fin n) ℝ`. -/
@[simp, grind =]
theorem posDefMatrixEquivTauCeti_symm_apply_val (n : ℕ) (A : TauCeti.PosDefMatrix n) :
    ((posDefMatrixEquivTauCeti n).symm A : Matrix (Fin n) (Fin n) ℝ) =
      (A.1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

/-- `posDefMatrixEquivTauCeti` maps the identity matrix `1 : Matrix.PosDefMatrix (Fin n)` to the
identity matrix in `TauCeti.PosDefMatrix n`. -/
theorem posDefMatrixEquivTauCeti_one (n : ℕ) :
    ((posDefMatrixEquivTauCeti n 1).1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rfl

/-- `posDefMatrixEquivTauCeti n` is continuous with respect to the induced subspace topologies. -/
theorem continuous_posDefMatrixEquivTauCeti (n : ℕ) :
    Continuous (posDefMatrixEquivTauCeti n) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  exact Matrix.PosDefMatrix.isEmbedding_coe.continuous

/-- `(posDefMatrixEquivTauCeti n).symm` is continuous with respect to the induced subspace
topologies. -/
theorem continuous_posDefMatrixEquivTauCeti_symm (n : ℕ) :
    Continuous (posDefMatrixEquivTauCeti n).symm := by
  rw [Matrix.PosDefMatrix.isEmbedding_coe.continuous_iff]
  exact continuous_subtype_val.comp continuous_subtype_val

/-- Canonical homeomorphism `Matrix.PosDefMatrix (Fin n) ≃ₜ TauCeti.PosDefMatrix n`. -/
def posDefMatrixHomeomorphTauCeti (n : ℕ) :
    Matrix.PosDefMatrix (Fin n) ≃ₜ TauCeti.PosDefMatrix n where
  toEquiv := posDefMatrixEquivTauCeti n
  continuous_toFun := continuous_posDefMatrixEquivTauCeti n
  continuous_invFun := continuous_posDefMatrixEquivTauCeti_symm n

/-- The underlying equivalence of `posDefMatrixHomeomorphTauCeti` is `posDefMatrixEquivTauCeti`. -/
@[simp, grind =]
theorem posDefMatrixHomeomorphTauCeti_toEquiv (n : ℕ) :
    (posDefMatrixHomeomorphTauCeti n).toEquiv = posDefMatrixEquivTauCeti n := by
  rfl

/-- Forward application of `posDefMatrixHomeomorphTauCeti` agrees with
`posDefMatrixEquivTauCeti`. -/
@[simp, grind =]
theorem posDefMatrixHomeomorphTauCeti_apply (n : ℕ) (Q : Matrix.PosDefMatrix (Fin n)) :
    posDefMatrixHomeomorphTauCeti n Q = posDefMatrixEquivTauCeti n Q := by
  rfl

/-- Inverse application of `posDefMatrixHomeomorphTauCeti` agrees with
`(posDefMatrixEquivTauCeti n).symm`. -/
@[simp, grind =]
theorem posDefMatrixHomeomorphTauCeti_symm_apply (n : ℕ) (A : TauCeti.PosDefMatrix n) :
    (posDefMatrixHomeomorphTauCeti n).symm A = (posDefMatrixEquivTauCeti n).symm A := by
  rfl

end PosDefCarrierEquiv

/-! ### 2. Canonical Lower Cholesky Factor (`L * Lᴴ = S`) and Three-Way Cholesky Bridges -/

section CholeskyBridges

private lemma rclike_star_eq_self_of_pos {𝕜 : Type*} [RCLike 𝕜] {x : 𝕜} (hx : 0 < x) :
    star x = x := by
  obtain ⟨r, _, rfl⟩ := RCLike.pos_iff_exists_ofReal.mp hx
  rw [RCLike.star_def, RCLike.conj_ofReal]

private lemma rclike_pos_of_nonneg_of_ne_zero {𝕜 : Type*} [RCLike 𝕜] {x : 𝕜}
    (hx0 : 0 ≤ x) (hxne : x ≠ 0) : 0 < x := by
  obtain ⟨r, hr0, rfl⟩ := RCLike.nonneg_iff_exists_ofReal.mp hx0
  have hrne : r ≠ 0 := fun h ↦ hxne (by rw [h, RCLike.ofReal_zero])
  rw [← RCLike.ofReal_zero, RCLike.ofReal_lt_ofReal]
  exact lt_of_le_of_ne hr0 hrne.symm

private lemma rclike_inv_pos_of_pos {𝕜 : Type*} [RCLike 𝕜] {x : 𝕜} (hx : 0 < x) :
    0 < x⁻¹ := by
  obtain ⟨r, hr0, rfl⟩ := RCLike.pos_iff_exists_ofReal.mp hx
  rw [← RCLike.ofReal_inv, ← RCLike.ofReal_zero, RCLike.ofReal_lt_ofReal]
  exact inv_pos.mpr hr0

private lemma isLowerTriangular_conjTranspose_iff {R n : Type*} [Semiring R] [StarRing R]
    [LinearOrder n] {M : Matrix n n R} :
    Mᴴ.IsLowerTriangular ↔ M.IsUpperTriangular := by
  constructor
  · intro h i j hij
    have hji : Mᴴ j i = 0 := h (OrderDual.toDual_lt_toDual.mpr hij)
    rw [conjTranspose_apply, star_eq_zero] at hji
    exact hji
  · intro h i j hij
    rw [conjTranspose_apply, h (OrderDual.toDual_lt_toDual.mp hij), star_zero]

private lemma isUpperTriangular_conjTranspose_iff {R n : Type*} [Semiring R] [StarRing R]
    [LinearOrder n] {M : Matrix n n R} :
    Mᴴ.IsUpperTriangular ↔ M.IsLowerTriangular := by
  constructor
  · intro h i j hij
    have hji : Mᴴ j i = 0 := h (OrderDual.toDual_lt_toDual.mp hij)
    rw [conjTranspose_apply, star_eq_zero] at hji
    exact hji
  · intro h i j hij
    have hij' : j < i := hij
    rw [conjTranspose_apply, h (OrderDual.toDual_lt_toDual.mpr hij'), star_zero]

private lemma mul_apply_diag_of_isLowerTriangular {R n : Type*} [Semiring R] [Fintype n]
    [LinearOrder n] {L₁ L₂ : Matrix n n R} (h₁ : L₁.IsLowerTriangular)
    (h₂ : L₂.IsLowerTriangular) (i : n) :
    (L₁ * L₂) i i = L₁ i i * L₂ i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [h₂ (OrderDual.toDual_lt_toDual.mpr hlt), mul_zero]
    · rw [h₁ (OrderDual.toDual_lt_toDual.mpr hgt), zero_mul]
  · simp

private lemma inv_apply_diag_of_isLowerTriangular {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [LinearOrder n] {L : Matrix n n 𝕜} (hL : L.IsLowerTriangular) (hLunit : IsUnit L) (i : n) :
    L⁻¹ i i = (L i i)⁻¹ := by
  let _ : Invertible L := hLunit.invertible
  have hLinv : L⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hL
  have hmul : L⁻¹ i i * L i i = 1 := by
    rw [← mul_apply_diag_of_isLowerTriangular hLinv hL i,
      Matrix.nonsing_inv_mul L ((Matrix.isUnit_iff_isUnit_det L).mp hLunit),
      Matrix.one_apply_eq]
  have hne : L i i ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  exact eq_inv_of_mul_eq_one_left hmul

section GeneralCholesky

variable {𝕜 n : Type*} [RCLike 𝕜] [LinearOrder n] [Fintype n]

/-- The canonical lower-triangular positive-diagonal Cholesky factor `L` of a positive-definite
matrix `S` satisfying `L * Lᴴ = S`, defined as `hS.choleskyUpperᴴ`. -/
noncomputable def choleskyLower {S : Matrix n n 𝕜} (hS : S.PosDef) : Matrix n n 𝕜 :=
  hS.choleskyUpperᴴ

/-- Definitional expansion of `Matrix.FactorizationInterop.choleskyLower`. -/
theorem choleskyLower_def {S : Matrix n n 𝕜} (hS : S.PosDef) :
    choleskyLower hS = hS.choleskyUpperᴴ := by
  rfl

/-- `choleskyLower hS` is lower triangular. -/
theorem isLowerTriangular_choleskyLower {S : Matrix n n 𝕜} (hS : S.PosDef) :
    (choleskyLower hS).IsLowerTriangular := by
  rw [choleskyLower_def, isLowerTriangular_conjTranspose_iff]
  exact hS.isUpperTriangular_choleskyUpper

/-- Every diagonal entry of `choleskyLower hS` is strictly positive. -/
theorem choleskyLower_diag_pos {S : Matrix n n 𝕜} (hS : S.PosDef) (i : n) :
    0 < choleskyLower hS i i := by
  rw [choleskyLower_def, conjTranspose_apply,
    rclike_star_eq_self_of_pos (hS.choleskyUpper_diag_pos i)]
  exact hS.choleskyUpper_diag_pos i

/-- Reconstruction identity `choleskyLower hS * (choleskyLower hS)ᴴ = S`. -/
@[simp, grind =]
theorem choleskyLower_mul_conjTranspose {S : Matrix n n 𝕜} (hS : S.PosDef) :
    choleskyLower hS * (choleskyLower hS)ᴴ = S := by
  rw [choleskyLower_def, conjTranspose_conjTranspose, hS.conjTranspose_choleskyUpper_mul_self]

/-- Real reconstruction identity `choleskyLower hS * (choleskyLower hS)ᵀ = S`. -/
@[simp, grind =]
theorem choleskyLower_mul_transpose {S : Matrix n n ℝ} (hS : S.PosDef) :
    choleskyLower hS * (choleskyLower hS)ᵀ = S := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using choleskyLower_mul_conjTranspose hS

/-- Uniqueness of the lower-triangular positive-diagonal Cholesky factor `L` with `L * Lᴴ = S`. -/
theorem eq_choleskyLower_of_isLowerTriangular {S L : Matrix n n 𝕜} (hS : S.PosDef)
    (hL : L.IsLowerTriangular) (hLpos : ∀ i, 0 < L i i) (hLgram : L * Lᴴ = S) :
    L = choleskyLower hS := by
  have hRtri : Lᴴ.IsUpperTriangular := isUpperTriangular_conjTranspose_iff.mpr hL
  have hRpos : ∀ i, 0 < Lᴴ i i := fun i ↦ by
    rw [conjTranspose_apply, rclike_star_eq_self_of_pos (hLpos i)]
    exact hLpos i
  have hRgram : (Lᴴ)ᴴ * Lᴴ = S := by
    rwa [conjTranspose_conjTranspose]
  have hReq : Lᴴ = hS.choleskyUpper :=
    hS.eq_choleskyUpper_of_isUpperTriangular hRtri hRpos hRgram
  rw [choleskyLower_def, ← hReq, conjTranspose_conjTranspose]

/-- Existence and uniqueness of the lower-triangular positive-diagonal Cholesky factor `L` with
`L * Lᴴ = S`. -/
theorem existsUnique_isLowerTriangular_mul_conjTranspose_self {S : Matrix n n 𝕜} (hS : S.PosDef) :
    ∃! L : Matrix n n 𝕜, L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ L * Lᴴ = S := by
  refine ⟨choleskyLower hS,
    ⟨isLowerTriangular_choleskyLower hS, choleskyLower_diag_pos hS,
      choleskyLower_mul_conjTranspose hS⟩, ?_⟩
  rintro L ⟨hLtri, hLpos, hLgram⟩
  exact eq_choleskyLower_of_isLowerTriangular hS hLtri hLpos hLgram

/-- Real existence and uniqueness of the lower-triangular positive-diagonal Cholesky factor `L`
with `L * Lᵀ = S`. -/
theorem existsUnique_isLowerTriangular_mul_transpose_self {S : Matrix n n ℝ} (hS : S.PosDef) :
    ∃! L : Matrix n n ℝ, L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ L * Lᵀ = S := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    existsUnique_isLowerTriangular_mul_conjTranspose_self hS

/-- `choleskyLower hS` is invertible. -/
theorem isUnit_choleskyLower {S : Matrix n n 𝕜} (hS : S.PosDef) :
    IsUnit (choleskyLower hS) := by
  rw [choleskyLower_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit_choleskyUpper).star

/-- Inverse factorization `S⁻¹ = (choleskyLower hS)⁻¹ᴴ * (choleskyLower hS)⁻¹`. -/
theorem inv_eq_conjTranspose_choleskyLower_inv_mul {S : Matrix n n 𝕜} (hS : S.PosDef) :
    S⁻¹ = (choleskyLower hS)⁻¹ᴴ * (choleskyLower hS)⁻¹ := by
  rw [choleskyLower_def, ← conjTranspose_nonsing_inv, conjTranspose_conjTranspose]
  exact hS.inv_eq_choleskyUpper_inv_mul_conjTranspose

/-- Real inverse factorization `S⁻¹ = (choleskyLower hS)⁻¹ᵀ * (choleskyLower hS)⁻¹`. -/
theorem inv_eq_transpose_choleskyLower_inv_mul {S : Matrix n n ℝ} (hS : S.PosDef) :
    S⁻¹ = (choleskyLower hS)⁻¹ᵀ * (choleskyLower hS)⁻¹ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    inv_eq_conjTranspose_choleskyLower_inv_mul hS

/-- The upper Cholesky factor is the conjugate transpose of `choleskyLower hS`. -/
theorem choleskyUpper_eq_conjTranspose_choleskyLower {S : Matrix n n 𝕜} (hS : S.PosDef) :
    hS.choleskyUpper = (choleskyLower hS)ᴴ := by
  rw [choleskyLower_def, conjTranspose_conjTranspose]

/-- Over `ℝ`, the upper Cholesky factor is the transpose of `choleskyLower hS`. -/
theorem choleskyUpper_eq_transpose_choleskyLower {S : Matrix n n ℝ} (hS : S.PosDef) :
    hS.choleskyUpper = (choleskyLower hS)ᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    choleskyUpper_eq_conjTranspose_choleskyLower hS

/-- Exact bridge to `TauCeti.cholesky`: for every `A : TauCeti.PosDefMatrix p`, the canonical
lower Cholesky factor `choleskyLower A.2` equals `(TauCeti.cholesky A).1`. -/
theorem choleskyLower_eq_tauCeti_cholesky {p : ℕ} (A : TauCeti.PosDefMatrix p) :
    choleskyLower A.2 = (TauCeti.cholesky A).1 := by
  symm
  refine eq_choleskyLower_of_isLowerTriangular A.2
    (TauCeti.cholesky A).2.1 (TauCeti.cholesky A).2.2 ?_
  simpa only [conjTranspose_eq_transpose_of_trivial] using TauCeti.cholesky_mul_transpose A

/-- Exact bridge between `Matrix.PosDef.choleskyUpper` and `TauCeti.cholesky`:
`A.2.choleskyUpper = ((TauCeti.cholesky A).1)ᵀ`. -/
theorem choleskyUpper_eq_transpose_tauCeti_cholesky {p : ℕ} (A : TauCeti.PosDefMatrix p) :
    A.2.choleskyUpper = ((TauCeti.cholesky A).1)ᵀ := by
  rw [choleskyUpper_eq_transpose_choleskyLower, choleskyLower_eq_tauCeti_cholesky]

/-- For a positive-definite matrix `S`, every diagonal entry of `hS.posSemidef.choleskyLower`
(satisfying `Lᴴ * L = S`) is strictly positive. -/
theorem posSemidef_choleskyLower_diag_pos {S : Matrix n n 𝕜} (hS : S.PosDef) (i : n) :
    0 < hS.posSemidef.choleskyLower i i := by
  have hdet_ne : S.det ≠ 0 := hS.det_pos.ne'
  rw [hS.posSemidef.det_eq_prod_choleskyLower_diag_sq] at hdet_ne
  have hprod_ne : (∏ j : n, hS.posSemidef.choleskyLower j j) ≠ 0 :=
    fun h ↦ hdet_ne (by rw [h, zero_pow two_ne_zero])
  have hi_ne : hS.posSemidef.choleskyLower i i ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)
  exact rclike_pos_of_nonneg_of_ne_zero (hS.posSemidef.choleskyLower_diag_nonneg i) hi_ne

/-- For a positive-definite matrix `S`, `hS.posSemidef.choleskyLower` is invertible. -/
theorem isUnit_posSemidef_choleskyLower {S : Matrix n n 𝕜} (hS : S.PosDef) :
    IsUnit hS.posSemidef.choleskyLower := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.det_of_isLowerTriangular _ hS.posSemidef.isLowerTriangular_choleskyLower]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (posSemidef_choleskyLower_diag_pos hS i).ne'

/-- Inversion duality between the two lower-triangular Cholesky conventions:
the inverse of `hS.posSemidef.choleskyLower` (`Lᴴ * L = S`) is precisely `choleskyLower hS.inv`
(`K * Kᴴ = S⁻¹`). -/
theorem inv_posSemidef_choleskyLower_eq_choleskyLower_inv {S : Matrix n n 𝕜} (hS : S.PosDef) :
    (hS.posSemidef.choleskyLower)⁻¹ = choleskyLower hS.inv := by
  have hLunit : IsUnit hS.posSemidef.choleskyLower := isUnit_posSemidef_choleskyLower hS
  let _ : Invertible hS.posSemidef.choleskyLower := hLunit.invertible
  have hLinv_tri : (hS.posSemidef.choleskyLower)⁻¹.IsLowerTriangular :=
    Matrix.blockTriangular_inv_of_blockTriangular hS.posSemidef.isLowerTriangular_choleskyLower
  have hLinv_pos : ∀ i, 0 < (hS.posSemidef.choleskyLower)⁻¹ i i := fun i ↦ by
    rw [inv_apply_diag_of_isLowerTriangular hS.posSemidef.isLowerTriangular_choleskyLower hLunit i]
    exact rclike_inv_pos_of_pos (posSemidef_choleskyLower_diag_pos hS i)
  have hLinv_gram :
      (hS.posSemidef.choleskyLower)⁻¹ * (hS.posSemidef.choleskyLower)⁻¹ᴴ = S⁻¹ := by
    exact (Matrix.inv_eq_inv_mul_conjTranspose_of_eq_conjTranspose_mul_self
      hS.posSemidef.eq_conjTranspose_choleskyLower_mul_self).symm
  exact eq_choleskyLower_of_isLowerTriangular hS.inv hLinv_tri hLinv_pos hLinv_gram

/-- Inversion duality solved for `hS.posSemidef.choleskyLower`:
`hS.posSemidef.choleskyLower = (choleskyLower hS.inv)⁻¹`. -/
theorem posSemidef_choleskyLower_eq_inv_choleskyLower_inv {S : Matrix n n 𝕜} (hS : S.PosDef) :
    hS.posSemidef.choleskyLower = (choleskyLower hS.inv)⁻¹ := by
  have hLunit : IsUnit hS.posSemidef.choleskyLower := isUnit_posSemidef_choleskyLower hS
  let _ : Invertible hS.posSemidef.choleskyLower := hLunit.invertible
  rw [← inv_posSemidef_choleskyLower_eq_choleskyLower_inv hS,
    Matrix.inv_inv_of_invertible hS.posSemidef.choleskyLower]

/-- Uniqueness of the lower-triangular positive-diagonal Gram factor `L` with `Lᴴ * L = S` for
positive-definite `S`. -/
theorem eq_posSemidef_choleskyLower_of_isLowerTriangular {S L : Matrix n n 𝕜} (hS : S.PosDef)
    (hL : L.IsLowerTriangular) (hLpos : ∀ i, 0 < L i i) (hLgram : Lᴴ * L = S) :
    L = hS.posSemidef.choleskyLower := by
  have hLunit : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_of_isLowerTriangular L hL]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hLpos i).ne'
  let _ : Invertible L := hLunit.invertible
  have hLinv_tri : L⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hL
  have hLinv_pos : ∀ i, 0 < L⁻¹ i i := fun i ↦ by
    rw [inv_apply_diag_of_isLowerTriangular hL hLunit i]
    exact rclike_inv_pos_of_pos (hLpos i)
  have hLinv_gram : L⁻¹ * L⁻¹ᴴ = S⁻¹ :=
    (Matrix.inv_eq_inv_mul_conjTranspose_of_eq_conjTranspose_mul_self hLgram.symm).symm
  have hinv_eq : L⁻¹ = choleskyLower hS.inv :=
    eq_choleskyLower_of_isLowerTriangular hS.inv hLinv_tri hLinv_pos hLinv_gram
  rw [posSemidef_choleskyLower_eq_inv_choleskyLower_inv hS, ← hinv_eq,
    Matrix.inv_inv_of_invertible L]

/-- Existence and uniqueness of the lower-triangular positive-diagonal Gram factor `L` with
`Lᴴ * L = S` for positive-definite `S`. -/
theorem existsUnique_isLowerTriangular_conjTranspose_mul_self {S : Matrix n n 𝕜} (hS : S.PosDef) :
    ∃! L : Matrix n n 𝕜, L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ Lᴴ * L = S := by
  refine ⟨hS.posSemidef.choleskyLower,
    ⟨hS.posSemidef.isLowerTriangular_choleskyLower, posSemidef_choleskyLower_diag_pos hS,
      hS.posSemidef.conjTranspose_choleskyLower_mul_self⟩, ?_⟩
  rintro L ⟨hLtri, hLpos, hLgram⟩
  exact eq_posSemidef_choleskyLower_of_isLowerTriangular hS hLtri hLpos hLgram

/-- Real bridge between `Matrix.PosSemidef.choleskyLower` and `TauCeti.cholesky` via inversion on
`TauCeti.PosDefMatrix p`. -/
theorem posSemidef_choleskyLower_eq_inv_tauCeti_cholesky_inv {p : ℕ}
    (A : TauCeti.PosDefMatrix p) :
    A.2.posSemidef.choleskyLower =
      ((TauCeti.cholesky (posDefMatrixEquivTauCeti p ((posDefMatrixEquivTauCeti p).symm A)⁻¹)).1)⁻¹
    := by
  rw [posSemidef_choleskyLower_eq_inv_choleskyLower_inv A.2]
  congr 1
  exact choleskyLower_eq_tauCeti_cholesky
    (posDefMatrixEquivTauCeti p ((posDefMatrixEquivTauCeti p).symm A)⁻¹)

/-! ### 3. Cholesky Determinant and Log-Determinant Identities -/

/-- Determinant identity `S.det = (∏ i, choleskyLower hS i i) ^ 2` over any `RCLike` scalar
field. -/
theorem det_eq_prod_choleskyLower_diag_sq {S : Matrix n n 𝕜} (hS : S.PosDef) :
    S.det = (∏ i, choleskyLower hS i i) ^ 2 := by
  have hdetL : (choleskyLower hS).det = ∏ i, choleskyLower hS i i :=
    Matrix.det_of_isLowerTriangular _ (isLowerTriangular_choleskyLower hS)
  have hstar_prod :
      star (∏ i, choleskyLower hS i i) = ∏ i, choleskyLower hS i i := by
    rw [star_prod]
    exact Finset.prod_congr rfl fun i _ ↦ rclike_star_eq_self_of_pos (choleskyLower_diag_pos hS i)
  calc S.det
      = (choleskyLower hS * (choleskyLower hS)ᴴ).det := by
        rw [choleskyLower_mul_conjTranspose]
    _ = (choleskyLower hS).det * star (choleskyLower hS).det := by
        rw [Matrix.det_mul, Matrix.det_conjTranspose]
    _ = (∏ i, choleskyLower hS i i) * (∏ i, choleskyLower hS i i) := by
        rw [hdetL, hstar_prod]
    _ = (∏ i, choleskyLower hS i i) ^ 2 := (sq _).symm

/-- Determinant identity for `TauCeti.cholesky`:
`(A.1 : Matrix (Fin p) (Fin p) ℝ).det = (∏ i, (TauCeti.cholesky A).1 i i) ^ 2`. -/
theorem det_eq_prod_tauCeti_cholesky_diag_sq {p : ℕ} (A : TauCeti.PosDefMatrix p) :
    (A.1 : Matrix (Fin p) (Fin p) ℝ).det = (∏ i, (TauCeti.cholesky A).1 i i) ^ 2 := by
  rw [← choleskyLower_eq_tauCeti_cholesky A]
  exact det_eq_prod_choleskyLower_diag_sq A.2

/-- Real log-determinant identity via `choleskyLower`:
`Real.log S.det = 2 * ∑ i, Real.log (choleskyLower hS i i)`. -/
theorem log_det_eq_two_mul_sum_log_choleskyLower_diag {S : Matrix n n ℝ} (hS : S.PosDef) :
    Real.log S.det = 2 * ∑ i, Real.log (choleskyLower hS i i) := by
  rw [det_eq_prod_choleskyLower_diag_sq hS, Real.log_pow, Nat.cast_ofNat,
    Real.log_prod fun i _ ↦ (choleskyLower_diag_pos hS i).ne']

/-- Real log-determinant identity via `TauCeti.cholesky`:
`Real.log (A.1 : Matrix (Fin p) (Fin p) ℝ).det = 2 * ∑ i, Real.log ((TauCeti.cholesky A).1 i i)`. -/
theorem log_det_eq_two_mul_sum_log_tauCeti_cholesky_diag {p : ℕ} (A : TauCeti.PosDefMatrix p) :
    Real.log (A.1 : Matrix (Fin p) (Fin p) ℝ).det =
      2 * ∑ i, Real.log ((TauCeti.cholesky A).1 i i) := by
  rw [← choleskyLower_eq_tauCeti_cholesky A]
  exact log_det_eq_two_mul_sum_log_choleskyLower_diag A.2

/-- Real log-determinant identity via `Matrix.PosSemidef.choleskyLower`:
`Real.log S.det = 2 * ∑ i, Real.log (hS.posSemidef.choleskyLower i i)`. -/
theorem log_det_eq_two_mul_sum_log_posSemidef_choleskyLower_diag {S : Matrix n n ℝ}
    (hS : S.PosDef) :
    Real.log S.det = 2 * ∑ i, Real.log (hS.posSemidef.choleskyLower i i) := by
  rw [hS.posSemidef.det_eq_prod_choleskyLower_diag_sq, Real.log_pow, Nat.cast_ofNat,
    Real.log_prod fun i _ ↦ (posSemidef_choleskyLower_diag_pos hS i).ne']

end GeneralCholesky

end CholeskyBridges

/-! ### 4. Cross-Stack Log-Determinant Bridge (`PaperLib` ↔ `TauCeti`) -/

section LogDetBridge

open scoped Matrix.Norms.Operator

private lemma posDef_segment_of_mem_Icc {ι : Type*} [Finite ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (A + t • (B - A)).PosDef := by
  have := Fintype.ofFinite ι
  have hseg : A + t • (B - A) = (1 - t) • A + t • B := by module
  rw [hseg]
  exact TauCeti.convex_setOfPred_posDef hA hB (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- Exact equivalence between the integral-of-trace formula in `TauCeti.Analysis.Matrix.LogDet`
and the Fréchet derivative formula in `PaperLib.Analysis.Matrix.LogDet` along the segment
joining two real positive-definite matrices. -/
theorem logDet_eq_tauCeti_logDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log B.det - Real.log A.det =
      ∫ t in (0 : ℝ)..1,
        fderiv ℝ (fun M : Matrix ι ι ℝ ↦ Real.log M.det) (A + t • (B - A)) (B - A) := by
  rw [Matrix.log_det_sub_eq_integral_trace_of_posDef hA hB]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := by
    simpa only [Set.uIcc_of_le zero_le_one] using ht
  exact (Matrix.fderiv_log_det_apply_of_posDef (posDef_segment_of_mem_Icc hA hB htIcc) (B - A)).symm

/-- Bridge between the extended-real barrier `Matrix.negLogDetEReal` and the segment trace integral
of `TauCeti.Analysis.Matrix.LogDet`. -/
theorem negLogDetEReal_eq_neg_log_det_sub_integral_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Matrix.negLogDetEReal B =
      ((-(Real.log A.det + ∫ t in (0 : ℝ)..1, ((A + t • (B - A))⁻¹ * (B - A)).trace) : ℝ) : EReal)
    := by
  rw [Matrix.negLogDetEReal_of_posDef hB]
  have hdiff := Matrix.log_det_sub_eq_integral_trace_of_posDef hA hB
  congr 1
  linarith

/-- Evaluation of the extended-real barrier `Matrix.negLogDetEReal` via `choleskyLower`. -/
theorem negLogDetEReal_eq_neg_two_mul_sum_log_choleskyLower {n : Type*} [LinearOrder n]
    [Fintype n] {S : Matrix n n ℝ} (hS : S.PosDef) :
    Matrix.negLogDetEReal S =
      ((-(2 * ∑ i, Real.log (choleskyLower hS i i)) : ℝ) : EReal) := by
  rw [Matrix.negLogDetEReal_of_posDef hS, log_det_eq_two_mul_sum_log_choleskyLower_diag hS]

/-- Evaluation of the extended-real barrier `Matrix.negLogDetEReal` on a `TauCeti.PosDefMatrix`
via the diagonal entries of `TauCeti.cholesky`. -/
theorem negLogDetEReal_eq_neg_two_mul_sum_log_tauCeti_cholesky {p : ℕ}
    (A : TauCeti.PosDefMatrix p) :
    Matrix.negLogDetEReal (A.1 : Matrix (Fin p) (Fin p) ℝ) =
      ((-(2 * ∑ i, Real.log ((TauCeti.cholesky A).1 i i)) : ℝ) : EReal) := by
  rw [Matrix.negLogDetEReal_of_posDef A.2, log_det_eq_two_mul_sum_log_tauCeti_cholesky_diag A]

end LogDetBridge

/-! ### 5. Block `PosDef`/`PosSemidef` Schur Complements, Haynsworth Formula, and Woodbury Bridge -/

section SchurWoodburyBridge

private lemma posDef_toBlocks₁₁_of_fromBlocks {𝕜 m n : Type*} [RCLike 𝕜]
    {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {D : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A B Bᴴ D).PosDef) : A.PosDef := by
  have hsub : ((Matrix.fromBlocks A B Bᴴ D).submatrix Sum.inl Sum.inl).PosDef :=
    hM.submatrix Sum.inl_injective
  have heq : (Matrix.fromBlocks A B Bᴴ D).submatrix Sum.inl Sum.inl = A := by
    ext i j; rfl
  rwa [heq] at hsub

private lemma posDef_toBlocks₂₂_of_fromBlocks {𝕜 m n : Type*} [RCLike 𝕜]
    {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {D : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A B Bᴴ D).PosDef) : D.PosDef := by
  have hsub : ((Matrix.fromBlocks A B Bᴴ D).submatrix Sum.inr Sum.inr).PosDef :=
    hM.submatrix Sum.inr_injective
  have heq : (Matrix.fromBlocks A B Bᴴ D).submatrix Sum.inr Sum.inr = D := by
    ext i j; rfl
  rwa [heq] at hsub

/-- `2 × 2` block positive-semidefiniteness criterion via the `(1, 1)` Schur complement when the
top-left block `A` is positive definite (requiring no separate `[Invertible A]` instance). -/
theorem fromBlocks_posSemidef_iff_schurComplement_of_posDef₁₁ {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Finite n] {A : Matrix m m 𝕜} (B : Matrix m n 𝕜)
    (D : Matrix n n 𝕜) (hA : A.PosDef) :
    (Matrix.fromBlocks A B Bᴴ D).PosSemidef ↔ (D - Bᴴ * A⁻¹ * B).PosSemidef := by
  let _ : Invertible A := hA.isUnit.invertible
  exact hA.fromBlocks₁₁ B D

/-- `2 × 2` block positive-semidefiniteness criterion via the `(2, 2)` Schur complement when the
bottom-right block `D` is positive definite (requiring no separate `[Invertible D]` instance). -/
theorem fromBlocks_posSemidef_iff_schurComplement_of_posDef₂₂ {𝕜 m n : Type*} [RCLike 𝕜]
    [Finite m] [Fintype n] [DecidableEq n] (A : Matrix m m 𝕜) (B : Matrix m n 𝕜)
    {D : Matrix n n 𝕜} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᴴ D).PosSemidef ↔ (A - B * D⁻¹ * Bᴴ).PosSemidef := by
  let _ : Invertible D := hD.isUnit.invertible
  exact hD.fromBlocks₂₂ A B

/-- Real specialization of `fromBlocks_posSemidef_iff_schurComplement_of_posDef₁₁`. -/
theorem fromBlocks_posSemidef_iff_schurComplement_of_posDef₁₁_real {m n : Type*}
    [Fintype m] [DecidableEq m] [Finite n] {A : Matrix m m ℝ} (B : Matrix m n ℝ)
    (D : Matrix n n ℝ) (hA : A.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosSemidef ↔ (D - Bᵀ * A⁻¹ * B).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    fromBlocks_posSemidef_iff_schurComplement_of_posDef₁₁ B D hA

/-- Real specialization of `fromBlocks_posSemidef_iff_schurComplement_of_posDef₂₂`. -/
theorem fromBlocks_posSemidef_iff_schurComplement_of_posDef₂₂_real {m n : Type*}
    [Finite m] [Fintype n] [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    {D : Matrix n n ℝ} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosSemidef ↔ (A - B * D⁻¹ * Bᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    fromBlocks_posSemidef_iff_schurComplement_of_posDef₂₂ A B hD

/-- **Schur-complement criterion for `2 × 2` block positive definiteness (top-left pivot)**:
`fromBlocks A B Bᴴ D` is positive definite if and only if `A` and the Schur complement
`D - Bᴴ * A⁻¹ * B` are both positive definite. -/
theorem fromBlocks_posDef_iff_schurComplement {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Finite n] (A : Matrix m m 𝕜) (B : Matrix m n 𝕜)
    (D : Matrix n n 𝕜) :
    (Matrix.fromBlocks A B Bᴴ D).PosDef ↔ A.PosDef ∧ (D - Bᴴ * A⁻¹ * B).PosDef := by
  classical
  have := Fintype.ofFinite n
  constructor
  · intro hM
    have hA : A.PosDef := posDef_toBlocks₁₁_of_fromBlocks hM
    refine ⟨hA, ?_⟩
    let _ : Invertible A := hA.isUnit.invertible
    have hSpsd : (D - Bᴴ * A⁻¹ * B).PosSemidef :=
      (fromBlocks_posSemidef_iff_schurComplement_of_posDef₁₁ B D hA).mp hM.posSemidef
    have hSunit : IsUnit (D - Bᴴ * A⁻¹ * B) := by
      have h := (Matrix.isUnit_fromBlocks_iff_of_invertible₁₁ (A := A) (B := B) (C := Bᴴ)
        (D := D)).mp hM.isUnit
      simpa only [Matrix.invOf_eq_nonsing_inv] using h
    exact hSpsd.posDef_iff_isUnit.mpr hSunit
  · rintro ⟨hA, hS⟩
    let _ : Invertible A := hA.isUnit.invertible
    have hMpsd : (Matrix.fromBlocks A B Bᴴ D).PosSemidef :=
      (fromBlocks_posSemidef_iff_schurComplement_of_posDef₁₁ B D hA).mpr hS.posSemidef
    have hMunit : IsUnit (Matrix.fromBlocks A B Bᴴ D) := by
      refine (Matrix.isUnit_fromBlocks_iff_of_invertible₁₁ (A := A) (B := B) (C := Bᴴ)
        (D := D)).mpr ?_
      simpa only [Matrix.invOf_eq_nonsing_inv] using hS.isUnit
    exact hMpsd.posDef_iff_isUnit.mpr hMunit

/-- **Schur-complement criterion for `2 × 2` block positive definiteness (bottom-right pivot)**:
`fromBlocks A B Bᴴ D` is positive definite if and only if `D` and the Schur complement
`A - B * D⁻¹ * Bᴴ` are both positive definite. -/
theorem fromBlocks_posDef_iff_schurComplement₂₂ {𝕜 m n : Type*} [RCLike 𝕜]
    [Finite m] [Fintype n] [DecidableEq n] (A : Matrix m m 𝕜) (B : Matrix m n 𝕜)
    (D : Matrix n n 𝕜) :
    (Matrix.fromBlocks A B Bᴴ D).PosDef ↔ D.PosDef ∧ (A - B * D⁻¹ * Bᴴ).PosDef := by
  classical
  have := Fintype.ofFinite m
  constructor
  · intro hM
    have hD : D.PosDef := posDef_toBlocks₂₂_of_fromBlocks hM
    refine ⟨hD, ?_⟩
    let _ : Invertible D := hD.isUnit.invertible
    have hSpsd : (A - B * D⁻¹ * Bᴴ).PosSemidef :=
      (fromBlocks_posSemidef_iff_schurComplement_of_posDef₂₂ A B hD).mp hM.posSemidef
    have hSunit : IsUnit (A - B * D⁻¹ * Bᴴ) := by
      have h := (Matrix.isUnit_fromBlocks_iff_of_invertible₂₂ (A := A) (B := B) (C := Bᴴ)
        (D := D)).mp hM.isUnit
      simpa only [Matrix.invOf_eq_nonsing_inv] using h
    exact hSpsd.posDef_iff_isUnit.mpr hSunit
  · rintro ⟨hD, hS⟩
    let _ : Invertible D := hD.isUnit.invertible
    have hMpsd : (Matrix.fromBlocks A B Bᴴ D).PosSemidef :=
      (fromBlocks_posSemidef_iff_schurComplement_of_posDef₂₂ A B hD).mpr hS.posSemidef
    have hMunit : IsUnit (Matrix.fromBlocks A B Bᴴ D) := by
      refine (Matrix.isUnit_fromBlocks_iff_of_invertible₂₂ (A := A) (B := B) (C := Bᴴ)
        (D := D)).mpr ?_
      simpa only [Matrix.invOf_eq_nonsing_inv] using hS.isUnit
    exact hMpsd.posDef_iff_isUnit.mpr hMunit

/-- Real specialization of `fromBlocks_posDef_iff_schurComplement` using `Bᵀ`. -/
theorem fromBlocks_posDef_iff_schurComplement_real {m n : Type*} [Fintype m] [DecidableEq m]
    [Finite n] (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ A.PosDef ∧ (D - Bᵀ * A⁻¹ * B).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    fromBlocks_posDef_iff_schurComplement A B D

/-- Real specialization of `fromBlocks_posDef_iff_schurComplement₂₂` using `Bᵀ`. -/
theorem fromBlocks_posDef_iff_schurComplement₂₂_real {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ D.PosDef ∧ (A - B * D⁻¹ * Bᵀ).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    fromBlocks_posDef_iff_schurComplement₂₂ A B D

/-- **Haynsworth/Schur determinant formula (top-left pivot)**: if `A` is invertible over a
commutative ring `R`, then `(fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det`. -/
theorem det_fromBlocks_eq_mul_det_schurComplement₁₁ {R m n : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m R} (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    (hA : IsUnit A) :
    (Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det := by
  let _ : Invertible A := hA.invertible
  simpa only [Matrix.invOf_eq_nonsing_inv] using Matrix.det_fromBlocks₁₁ A B C D

/-- **Haynsworth/Schur determinant formula (bottom-right pivot)**: if `D` is invertible over a
commutative ring `R`, then `(fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det`. -/
theorem det_fromBlocks_eq_mul_det_schurComplement₂₂ {R m n : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) {D : Matrix n n R}
    (hD : IsUnit D) :
    (Matrix.fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det := by
  let _ : Invertible D := hD.invertible
  simpa only [Matrix.invOf_eq_nonsing_inv] using Matrix.det_fromBlocks₂₂ A B C D

/-- Additive log-determinant decomposition of a real block positive-definite matrix via its
`(1, 1)` Schur complement. -/
theorem log_det_fromBlocks_eq_add_log_det_schurComplement {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hM : (Matrix.fromBlocks A B Bᵀ D).PosDef) :
    Real.log (Matrix.fromBlocks A B Bᵀ D).det =
      Real.log A.det + Real.log (D - Bᵀ * A⁻¹ * B).det := by
  obtain ⟨hA, hS⟩ := (fromBlocks_posDef_iff_schurComplement_real A B D).mp hM
  rw [det_fromBlocks_eq_mul_det_schurComplement₁₁ B Bᵀ D hA.isUnit,
    Real.log_mul hA.det_pos.ne' hS.det_pos.ne']

/-- Additive log-determinant decomposition of a real block positive-definite matrix via its
`(2, 2)` Schur complement. -/
theorem log_det_fromBlocks_eq_add_log_det_schurComplement₂₂ {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {D : Matrix n n ℝ} (hM : (Matrix.fromBlocks A B Bᵀ D).PosDef) :
    Real.log (Matrix.fromBlocks A B Bᵀ D).det =
      Real.log D.det + Real.log (A - B * D⁻¹ * Bᵀ).det := by
  obtain ⟨hD, hS⟩ := (fromBlocks_posDef_iff_schurComplement₂₂_real A B D).mp hM
  rw [det_fromBlocks_eq_mul_det_schurComplement₂₂ A B Bᵀ hD.isUnit,
    Real.log_mul hD.det_pos.ne' hS.det_pos.ne']

/-- **Block-inversion Schur–Woodbury identity**: when `A`, `D`, `D - C * A⁻¹ * B`, and
`A - B * D⁻¹ * C` are all units over a commutative ring `R`, the top-left block of
`(fromBlocks A B C D)⁻¹` equals `(A - B * D⁻¹ * C)⁻¹` and also equals the Woodbury expansion
`A⁻¹ + A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹`. -/
theorem fromBlocks_inv_toBlocks₁₁_eq_schur_and_woodbury {R m n : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m R} {B : Matrix m n R} {C : Matrix n m R} {D : Matrix n n R}
    (hA : IsUnit A) (hD : IsUnit D) (hS₁ : IsUnit (D - C * A⁻¹ * B))
    (hS₂ : IsUnit (A - B * D⁻¹ * C)) :
    (Matrix.fromBlocks A B C D)⁻¹.toBlocks₁₁ = (A - B * D⁻¹ * C)⁻¹ ∧
      (A - B * D⁻¹ * C)⁻¹ = A⁻¹ + A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹ := by
  let _ : Invertible A := hA.invertible
  let _ : Invertible D := hD.invertible
  have hS₁' : Invertible (D - C * ⅟A * B) := by
    simpa only [Matrix.invOf_eq_nonsing_inv] using hS₁.invertible
  have hS₂' : Invertible (A - B * ⅟D * C) := by
    simpa only [Matrix.invOf_eq_nonsing_inv] using hS₂.invertible
  let _ : Invertible (Matrix.fromBlocks A B C D) := Matrix.fromBlocks₂₂Invertible A B C D
  have h₂₂ : (Matrix.fromBlocks A B C D)⁻¹.toBlocks₁₁ = (A - B * D⁻¹ * C)⁻¹ := by
    have hinv := Matrix.invOf_fromBlocks₂₂_eq A B C D
    rw [Matrix.invOf_eq_nonsing_inv] at hinv
    have hblk := congrArg Matrix.toBlocks₁₁ hinv
    simpa only [Matrix.toBlocks_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv] using hblk
  have h₁₁ :
      (Matrix.fromBlocks A B C D)⁻¹.toBlocks₁₁ =
        A⁻¹ + A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹ := by
    have hinv := Matrix.invOf_fromBlocks₁₁_eq A B C D
    rw [Matrix.invOf_eq_nonsing_inv] at hinv
    have hblk := congrArg Matrix.toBlocks₁₁ hinv
    simpa only [Matrix.toBlocks_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv] using hblk
  exact ⟨h₂₂, h₂₂.symm.trans h₁₁⟩

/-- **Positive-definite Woodbury inverse as a block-matrix Schur inverse**: for positive-definite
`P`, `Q` over `RCLike 𝕜` and any `U : Matrix k n 𝕜`, the Woodbury inverse `(P + Uᴴ * Q * U)⁻¹`
coincides with the top-left block of `(Matrix.fromBlocks P Uᴴ (-U) Q⁻¹)⁻¹`. -/
theorem posDef_woodbury_inv_eq_fromBlocks_inv_toBlocks₁₁ {𝕜 n k : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {P : Matrix n n 𝕜} {Q : Matrix k k 𝕜} (hP : P.PosDef) (hQ : Q.PosDef) (U : Matrix k n 𝕜) :
    (P + Uᴴ * Q * U)⁻¹ = (Matrix.fromBlocks P Uᴴ (-U) Q⁻¹)⁻¹.toBlocks₁₁ := by
  let _ : Invertible Q := hQ.isUnit.invertible
  have hQinv_inv : (Q⁻¹)⁻¹ = Q := Matrix.inv_inv_of_invertible Q
  have hS₁eq : Q⁻¹ - (-U) * P⁻¹ * Uᴴ = Q⁻¹ + U * P⁻¹ * Uᴴ := by
    simp only [Matrix.neg_mul, sub_neg_eq_add]
  have hS₂eq : P - Uᴴ * (Q⁻¹)⁻¹ * (-U) = P + Uᴴ * Q * U := by
    simp only [hQinv_inv, Matrix.mul_neg, sub_neg_eq_add]
  have hS₁ : IsUnit (Q⁻¹ - (-U) * P⁻¹ * Uᴴ) := by
    rw [hS₁eq]
    exact hP.woodbury_capacitance_isUnit hQ U
  have hS₂ : IsUnit (P - Uᴴ * (Q⁻¹)⁻¹ * (-U)) := by
    rw [hS₂eq]
    exact hP.woodbury_isUnit hQ U
  have hbridge :=
    (fromBlocks_inv_toBlocks₁₁_eq_schur_and_woodbury hP.isUnit hQ.inv.isUnit hS₁ hS₂).1
  rw [hS₂eq] at hbridge
  exact hbridge.symm

/-- Real specialization of `posDef_woodbury_inv_eq_fromBlocks_inv_toBlocks₁₁` using `Uᵀ`. -/
theorem posDef_woodbury_inv_eq_fromBlocks_inv_toBlocks₁₁_real {n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {P : Matrix n n ℝ} {Q : Matrix k k ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (U : Matrix k n ℝ) :
    (P + Uᵀ * Q * U)⁻¹ = (Matrix.fromBlocks P Uᵀ (-U) Q⁻¹)⁻¹.toBlocks₁₁ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posDef_woodbury_inv_eq_fromBlocks_inv_toBlocks₁₁ hP hQ U

end SchurWoodburyBridge

/-! ### 6. Non-Degenerate Concrete Witnesses -/

section Witnesses

/-- Concrete non-diagonal `Fin 2` witness `A = ![![1, 1], ![1, 2]]` verifying:
1. `A.PosDef` and `A.det = 1`;
2. exact coincidence
   `choleskyLower hA = (TauCeti.cholesky _).1 = hA.choleskyUpperᵀ = ![![1, 0], ![1, 1]]`;
3. strict convention separation `hA.posSemidef.choleskyLower ≠ (TauCeti.cholesky _).1` because
   `hA.posSemidef.choleskyLower` solves `Lᵀ * L = A` rather than `L * Lᵀ = A`. -/
theorem cholesky_convention_bridge_and_separation_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 2]]
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
    ∃ hA : A.PosDef,
      choleskyLower hA = L ∧
      (TauCeti.cholesky (posDefMatrixEquivTauCeti 2 ⟨A, hA⟩)).1 = L ∧
      hA.choleskyUpperᵀ = L ∧
      A.det = 1 ∧
      hA.posSemidef.choleskyLower ≠ (TauCeti.cholesky (posDefMatrixEquivTauCeti 2 ⟨A, hA⟩)).1 := by
  intro A L
  have hLtri : L.IsLowerTriangular := by
    intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    fin_cases i <;> fin_cases j <;> simp_all [L]
  have hLpos : ∀ i : Fin 2, 0 < L i i := by
    intro i
    fin_cases i <;> simp [L]
  have hLgram : L * Lᵀ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, L, Matrix.mul_apply, Fin.sum_univ_two]
  have hLdet : L.det = 1 := by
    rw [Matrix.det_fin_two]
    norm_num [L]
  have hLunit : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, hLdet]
    exact isUnit_one
  have hA : A.PosDef := by
    rw [← hLgram]
    have hpd := Matrix.PosDef.mul_conjTranspose_self L (Matrix.vecMul_injective_of_isUnit hLunit)
    simpa only [conjTranspose_eq_transpose_of_trivial] using hpd
  have hchol : choleskyLower hA = L := by
    symm
    refine eq_choleskyLower_of_isLowerTriangular hA hLtri hLpos ?_
    simpa only [conjTranspose_eq_transpose_of_trivial] using hLgram
  have htau : (TauCeti.cholesky (posDefMatrixEquivTauCeti 2 ⟨A, hA⟩)).1 = L := by
    rw [← choleskyLower_eq_tauCeti_cholesky (posDefMatrixEquivTauCeti 2 ⟨A, hA⟩)]
    exact hchol
  have hupper : hA.choleskyUpperᵀ = L := by
    rw [← hchol, choleskyUpper_eq_transpose_choleskyLower, Matrix.transpose_transpose]
  have hdet : A.det = 1 := by
    rw [det_eq_prod_choleskyLower_diag_sq hA, hchol, Fin.prod_univ_two]
    norm_num [L]
  have hsep :
      hA.posSemidef.choleskyLower ≠ (TauCeti.cholesky (posDefMatrixEquivTauCeti 2 ⟨A, hA⟩)).1 := by
    rw [htau]
    intro heq
    have hmul := hA.posSemidef.transpose_choleskyLower_mul_self
    rw [heq] at hmul
    have h00 := congrFun (congrFun hmul 0) 0
    norm_num [A, L, Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact ⟨hA, hchol, htau, hupper, hdet, hsep⟩

/-- Concrete non-diagonal `Fin 2 ⊕ Fin 1` block positive-definite witness verifying the
Schur-complement criterion, the Haynsworth determinant formula, and the Woodbury inverse-Schur
identity simultaneously. -/
theorem fromBlocks_schur_posDef_woodbury_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let U : Matrix (Fin 1) (Fin 2) ℝ := Bᵀ
    (Matrix.fromBlocks A B Bᵀ D).PosDef ∧
      (Matrix.fromBlocks A B Bᵀ D).det = 4 ∧
      (A + Uᵀ * Q * U)⁻¹ = (Matrix.fromBlocks A Uᵀ (-U) Q⁻¹)⁻¹.toBlocks₁₁ ∧
      (A + Uᵀ * Q * U)⁻¹ = (1 / 5 : ℝ) • Matrix.of ![![2, -1], ![-1, 3]] := by
  intro A B D Q U
  have hAinv_mul : A * ((1 / 3 : ℝ) • Matrix.of ![![2, -1], ![-1, 2]]) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hAinv : A⁻¹ = (1 / 3 : ℝ) • Matrix.of ![![2, -1], ![-1, 2]] :=
    Matrix.inv_eq_right_inv hAinv_mul
  have hA : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [A]
    · intro x hx
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hx
        ext i
        fin_cases i
        · exact h.1
        · exact h.2
      have hval :
          star x ⬝ᵥ A *ᵥ x = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, A, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [hval]
      rcases hne with h0 | h1 <;> positivity
  have hS_eq : D - Bᵀ * A⁻¹ * B = Matrix.of ![![(4 / 3 : ℝ)]] := by
    ext i j
    fin_cases i
    fin_cases j
    rw [hAinv]
    norm_num [B, D, Matrix.mul_apply, Fin.sum_univ_two]
  have hS : (D - Bᵀ * A⁻¹ * B).PosDef := by
    rw [hS_eq]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      fin_cases i
      fin_cases j
      simp
    · intro x hx
      have h0 : x 0 ≠ 0 := by
        intro h
        apply hx
        ext i
        fin_cases i
        exact h
      have hval : star x ⬝ᵥ Matrix.of ![![(4 / 3 : ℝ)]] *ᵥ x = (4 / 3 : ℝ) * (x 0) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial, Matrix.of_apply,
          Matrix.cons_val_zero]
        ring
      rw [hval]
      positivity
  have hM : (Matrix.fromBlocks A B Bᵀ D).PosDef :=
    (fromBlocks_posDef_iff_schurComplement_real A B D).mpr ⟨hA, hS⟩
  have hAdet : A.det = 3 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  have hSdet : (D - Bᵀ * A⁻¹ * B).det = 4 / 3 := by
    rw [hS_eq, Matrix.det_fin_one]
    norm_num
  have hMdet : (Matrix.fromBlocks A B Bᵀ D).det = 4 := by
    rw [det_fromBlocks_eq_mul_det_schurComplement₁₁ B Bᵀ D hA.isUnit, hAdet, hSdet]
    norm_num
  have hQ : Q.PosDef := by
    have hQone : Q = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i
      fin_cases j
      simp [Q]
    rw [hQone]
    exact Matrix.PosDef.one
  have hwood : (A + Uᵀ * Q * U)⁻¹ = (Matrix.fromBlocks A Uᵀ (-U) Q⁻¹)⁻¹.toBlocks₁₁ :=
    posDef_woodbury_inv_eq_fromBlocks_inv_toBlocks₁₁_real hA hQ U
  have hW_eq : A + Uᵀ * Q * U = Matrix.of ![![3, 1], ![1, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Q, U, Function.swap, Matrix.mul_apply]
  have hWmul : (A + Uᵀ * Q * U) * ((1 / 5 : ℝ) • Matrix.of ![![2, -1], ![-1, 3]]) = 1 := by
    rw [hW_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hWinv : (A + Uᵀ * Q * U)⁻¹ = (1 / 5 : ℝ) • Matrix.of ![![2, -1], ![-1, 3]] :=
    Matrix.inv_eq_right_inv hWmul
  exact ⟨hM, hMdet, hwood, hWinv⟩

end Witnesses

end Matrix.FactorizationInterop
