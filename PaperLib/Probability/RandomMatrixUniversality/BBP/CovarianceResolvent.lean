module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Linearized Sample Covariance Resolvents, Leave-One-Out Identities, and Ward Identities

Under standard Lean axioms, deterministic linear algebra for the linearized `(p + n) × (p + n)`
sample covariance
resolvent `G(w) = [-w I_p, X; Xᴴ, -I_n]⁻¹`:

* Exact 4-block inverse formula `fromBlocks G₁ (G₁ * X) (Xᴴ * G₁) (w • G₂)` where
  `G₁ = (X Xᴴ - w • 1)⁻¹` and `G₂ = (Xᴴ X - w • 1)⁻¹`, together with the exact trace relation
  `w * (G₁.trace - G₂.trace) = n - p`.
* Zeroed-row (`zeroRows X T`) and zeroed-column (`zeroCol X μ`) resolvent decoupling on the fixed
  index type `Fin p ⊕ Fin n`, yielding all eight row/column diagonal, off-diagonal, and rank-one
  Schur complement identities without dependent-subtype casts.
* All four exact Ward identities for the four blocks of `G(w)`, nonnegativity of
  `Im (1 + w * p⁻¹ * G₁.trace)` on `ℂ₊`, deterministic entrywise and inverse-diagonal bounds,
  Lipschitz continuity in `w`, the exact self-consistent Marchenko--Pastur quadratic residual
  identity, and deterministic multi-row removal stability (`|T| ≤ m`).

## Main declarations

* `Matrix.sampleCovResolvent`, `Matrix.companionResolvent`, `Matrix.linearizedMatrix`,
  `Matrix.linearizedResolvent`, `Matrix.zeroRows`, `Matrix.zeroCol`.
* `Matrix.linearizedResolvent_eq_fromBlocks`, `Matrix.isUnit_linearizedMatrix`,
  `Matrix.mul_sub_trace_sampleCovResolvent_companionResolvent`.
* `Matrix.inv_linearizedResolvent_inl_self`, `Matrix.linearizedResolvent_inl_apply_of_ne`,
  `Matrix.linearizedResolvent_apply_inl_of_ne`, `Matrix.linearizedResolvent_sub_zeroRows_single`,
  `Matrix.inv_linearizedResolvent_inr_self`, `Matrix.linearizedResolvent_inr_apply_of_ne`,
  `Matrix.linearizedResolvent_apply_inr_of_ne`, `Matrix.linearizedResolvent_sub_zeroCol`.
* `Matrix.sum_norm_linearizedResolvent_inl_inl_sq`,
  `Matrix.sum_norm_linearizedResolvent_inl_inr_sq`,
  `Matrix.sum_norm_linearizedResolvent_inr_inl_col_sq`,
  `Matrix.sum_norm_linearizedResolvent_inr_inl_sq`,
  `Matrix.sum_norm_linearizedResolvent_inl_inr_col_sq`,
  `Matrix.sum_norm_linearizedResolvent_inr_inr_sq`.
* `Matrix.norm_linearizedResolvent_apply_le`, `Matrix.norm_inv_linearizedResolvent_inl_le`,
  `Matrix.norm_linearizedResolvent_sub_param_le`, `Matrix.mp_selfConsistent_residual_eq`,
  `Matrix.linearizedResolvent_zeroRows_bounds_of_good`.
-/

public section
noncomputable section

open Complex
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Matrix

section LinearizedDefs

variable {p n : ℕ}

/-- Sample covariance resolvent `(X * Xᴴ - w • 1)⁻¹` on `Fin p`. -/
def sampleCovResolvent (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  (X * Xᴴ - w • 1)⁻¹

/-- Definitional expansion of `Matrix.sampleCovResolvent`. -/
theorem sampleCovResolvent_def (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ) :
    sampleCovResolvent X w = (X * Xᴴ - w • 1)⁻¹ := (rfl)

/-- Companion Gram resolvent `(Xᴴ * X - w • 1)⁻¹` on `Fin n`. -/
def companionResolvent (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Xᴴ * X - w • 1)⁻¹

/-- Definitional expansion of `Matrix.companionResolvent`. -/
theorem companionResolvent_def (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ) :
    companionResolvent X w = (Xᴴ * X - w • 1)⁻¹ := (rfl)

/-- Linearized `(p + n) × (p + n)` block matrix `[-w I_p, X; Xᴴ, -I_n]`. -/
def linearizedMatrix (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ) :
    Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (-w • 1) X Xᴴ (-1)

/-- Definitional expansion of `Matrix.linearizedMatrix`. -/
theorem linearizedMatrix_def (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ) :
    linearizedMatrix X w = Matrix.fromBlocks (-w • 1) X Xᴴ (-1) := (rfl)

/-- Linearized `(p + n) × (p + n)` sample covariance resolvent `(linearizedMatrix X w)⁻¹`. -/
def linearizedResolvent (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ) :
    Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℂ :=
  (linearizedMatrix X w)⁻¹

/-- Definitional expansion of `Matrix.linearizedResolvent`. -/
theorem linearizedResolvent_def (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ) :
    linearizedResolvent X w = (linearizedMatrix X w)⁻¹ := (rfl)

/-- Zero out all rows `i ∈ T` of `X`. -/
def zeroRows (X : Matrix (Fin p) (Fin n) ℂ) (T : Finset (Fin p)) : Matrix (Fin p) (Fin n) ℂ :=
  Matrix.of fun i μ ↦ if i ∈ T then 0 else X i μ

/-- Definitional expansion of `Matrix.zeroRows`. -/
theorem zeroRows_def (X : Matrix (Fin p) (Fin n) ℂ) (T : Finset (Fin p)) :
    zeroRows X T = Matrix.of fun i μ ↦ if i ∈ T then 0 else X i μ := (rfl)

/-- Entrywise evaluation of `Matrix.zeroRows`. -/
@[simp, grind =] theorem zeroRows_apply (X : Matrix (Fin p) (Fin n) ℂ) (T : Finset (Fin p))
    (i : Fin p) (μ : Fin n) : zeroRows X T i μ = if i ∈ T then 0 else X i μ := (rfl)

/-- Zeroing out the empty set of rows returns `X`. -/
@[simp, grind =] theorem zeroRows_empty (X : Matrix (Fin p) (Fin n) ℂ) :
    zeroRows X ∅ = X := by ext i μ; simp

/-- Successively zeroing out `T` and `S` zeros out `T ∪ S`. -/
theorem zeroRows_zeroRows (X : Matrix (Fin p) (Fin n) ℂ) (T S : Finset (Fin p)) :
    zeroRows (zeroRows X T) S = zeroRows X (T ∪ S) := by
  ext i μ; by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

/-- Zeroing out row `a` after `T` equals zeroing out `insert a T`. -/
theorem zeroRows_singleton_zeroRows (X : Matrix (Fin p) (Fin n) ℂ) (T : Finset (Fin p))
    (a : Fin p) : zeroRows (zeroRows X T) {a} = zeroRows X (insert a T) := by
  rw [zeroRows_zeroRows, Finset.union_comm, Finset.singleton_union]

/-- Zero out column `μ₀` of `X`. -/
def zeroCol (X : Matrix (Fin p) (Fin n) ℂ) (μ₀ : Fin n) : Matrix (Fin p) (Fin n) ℂ :=
  Matrix.of fun i μ ↦ if μ = μ₀ then 0 else X i μ

/-- Definitional expansion of `Matrix.zeroCol`. -/
theorem zeroCol_def (X : Matrix (Fin p) (Fin n) ℂ) (μ₀ : Fin n) :
    zeroCol X μ₀ = Matrix.of fun i μ ↦ if μ = μ₀ then 0 else X i μ := (rfl)

/-- Entrywise evaluation of `Matrix.zeroCol`. -/
@[simp, grind =] theorem zeroCol_apply (X : Matrix (Fin p) (Fin n) ℂ) (μ₀ : Fin n)
    (i : Fin p) (μ : Fin n) : zeroCol X μ₀ i μ = if μ = μ₀ then 0 else X i μ := (rfl)

end LinearizedDefs

section LinearizedAlgebra

variable {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) {w : ℂ}

private lemma posSemidef_mul_conjTranspose : (X * Xᴴ).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose X

private lemma isHermitian_mul_conjTranspose : (X * Xᴴ).IsHermitian :=
  (posSemidef_mul_conjTranspose X).isHermitian

private lemma posSemidef_conjTranspose_mul : (Xᴴ * X).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self X

private lemma isHermitian_conjTranspose_mul : (Xᴴ * X).IsHermitian :=
  (posSemidef_conjTranspose_mul X).isHermitian

/-- Intertwining identity `G₁ * X = X * G₂` for non-real `w`. -/
theorem sampleCovResolvent_mul_eq (hw : w.im ≠ 0) :
    sampleCovResolvent X w * X = X * companionResolvent X w := by
  have h1 := (isUnit_iff_isUnit_det _).mp
    ((isHermitian_mul_conjTranspose X).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hw))
  have h2 := (isUnit_iff_isUnit_det _).mp
    ((isHermitian_conjTranspose_mul X).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hw))
  have hinter : (X * Xᴴ - w • 1) * X = X * (Xᴴ * X - w • 1) := by
    simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [sampleCovResolvent_def, companionResolvent_def]
  calc (X * Xᴴ - w • 1)⁻¹ * X
      = (X * Xᴴ - w • 1)⁻¹ * (X * ((Xᴴ * X - w • 1) * (Xᴴ * X - w • 1)⁻¹)) := by
          rw [Matrix.mul_nonsing_inv _ h2, Matrix.mul_one]
    _ = ((X * Xᴴ - w • 1)⁻¹ * ((X * Xᴴ - w • 1) * X)) * (Xᴴ * X - w • 1)⁻¹ := by
          rw [← Matrix.mul_assoc X, ← hinter, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = X * (Xᴴ * X - w • 1)⁻¹ := by
          rw [← Matrix.mul_assoc (X * Xᴴ - w • 1)⁻¹, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]

/-- Dual intertwining identity `Xᴴ * G₁ = G₂ * Xᴴ` for non-real `w`. -/
theorem conjTranspose_mul_sampleCovResolvent_eq (hw : w.im ≠ 0) :
    Xᴴ * sampleCovResolvent X w = companionResolvent X w * Xᴴ := by
  have h1 := (isUnit_iff_isUnit_det _).mp
    ((isHermitian_mul_conjTranspose X).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hw))
  have h2 := (isUnit_iff_isUnit_det _).mp
    ((isHermitian_conjTranspose_mul X).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hw))
  have hinter : Xᴴ * (X * Xᴴ - w • 1) = (Xᴴ * X - w • 1) * Xᴴ := by
    simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [sampleCovResolvent_def, companionResolvent_def]
  calc Xᴴ * (X * Xᴴ - w • 1)⁻¹
      = ((Xᴴ * X - w • 1)⁻¹ * (Xᴴ * X - w • 1)) * Xᴴ * (X * Xᴴ - w • 1)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ h2, Matrix.one_mul]
    _ = (Xᴴ * X - w • 1)⁻¹ * (Xᴴ * (X * Xᴴ - w • 1)) * (X * Xᴴ - w • 1)⁻¹ := by
          rw [Matrix.mul_assoc (Xᴴ * X - w • 1)⁻¹, ← hinter]
    _ = (Xᴴ * X - w • 1)⁻¹ * Xᴴ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h1, Matrix.mul_one]

private lemma linearizedMatrix_mul_explicit (hw : w.im ≠ 0) :
    linearizedMatrix X w *
      Matrix.fromBlocks (sampleCovResolvent X w) (sampleCovResolvent X w * X)
        (Xᴴ * sampleCovResolvent X w) (w • companionResolvent X w) = 1 := by
  have h1 := (isUnit_iff_isUnit_det _).mp
    ((isHermitian_mul_conjTranspose X).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hw))
  have h2 := (isUnit_iff_isUnit_det _).mp
    ((isHermitian_conjTranspose_mul X).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hw))
  have h11 : (-w • (1 : Matrix (Fin p) (Fin p) ℂ)) * sampleCovResolvent X w +
      X * (Xᴴ * sampleCovResolvent X w) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.add_mul, neg_smul, add_comm, ← sub_eq_add_neg,
      sampleCovResolvent_def, Matrix.mul_nonsing_inv _ h1]
  have h12 : (-w • (1 : Matrix (Fin p) (Fin p) ℂ)) * (sampleCovResolvent X w * X) +
      X * (w • companionResolvent X w) = 0 := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, sampleCovResolvent_mul_eq X hw,
      neg_smul, neg_add_cancel]
  have h21 : Xᴴ * sampleCovResolvent X w +
      (-1 : Matrix (Fin n) (Fin n) ℂ) * (Xᴴ * sampleCovResolvent X w) = 0 := by
    rw [Matrix.neg_mul, Matrix.one_mul, add_neg_cancel]
  have h22 : Xᴴ * (sampleCovResolvent X w * X) +
      (-1 : Matrix (Fin n) (Fin n) ℂ) * (w • companionResolvent X w) = 1 := by
    rw [sampleCovResolvent_mul_eq X hw, ← Matrix.mul_assoc, neg_mul, Matrix.one_mul,
      ← sub_eq_add_neg, show w • companionResolvent X w = (w • 1) * companionResolvent X w by
        rw [Matrix.smul_mul, Matrix.one_mul], ← Matrix.sub_mul, companionResolvent_def,
      Matrix.mul_nonsing_inv _ h2]
  rw [linearizedMatrix_def, Matrix.fromBlocks_multiply, h11, h12, h21, h22, Matrix.fromBlocks_one]

/-- Explicit 4-block inverse formula for `Matrix.linearizedResolvent X w` when `w.im ≠ 0`. -/
theorem linearizedResolvent_eq_fromBlocks (hw : w.im ≠ 0) :
    linearizedResolvent X w =
      Matrix.fromBlocks (sampleCovResolvent X w) (sampleCovResolvent X w * X)
        (Xᴴ * sampleCovResolvent X w) (w • companionResolvent X w) := by
  rw [linearizedResolvent_def]
  exact Matrix.inv_eq_right_inv (linearizedMatrix_mul_explicit X hw)

/-- `linearizedMatrix X w` is a unit whenever `w.im ≠ 0`. -/
theorem isUnit_linearizedMatrix (hw : w.im ≠ 0) : IsUnit (linearizedMatrix X w) := by
  have hR := linearizedMatrix_mul_explicit X hw
  rw [← linearizedResolvent_eq_fromBlocks X hw] at hR
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_exists_inv.mpr ⟨(linearizedResolvent X w).det,
      by rw [← Matrix.det_mul, hR, Matrix.det_one]⟩)

/-- Right inverse identity `linearizedMatrix X w * linearizedResolvent X w = 1` for `w.im ≠ 0`. -/
theorem linearizedMatrix_mul_linearizedResolvent (hw : w.im ≠ 0) :
    linearizedMatrix X w * linearizedResolvent X w = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_linearizedMatrix X hw))

/-- Left inverse identity `linearizedResolvent X w * linearizedMatrix X w = 1` for `w.im ≠ 0`. -/
theorem linearizedResolvent_mul_linearizedMatrix (hw : w.im ≠ 0) :
    linearizedResolvent X w * linearizedMatrix X w = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_linearizedMatrix X hw))

/-- Block `(1,1)` entry of `linearizedResolvent X w` equals `sampleCovResolvent X w i j`. -/
theorem linearizedResolvent_inl_inl (hw : w.im ≠ 0) (i j : Fin p) :
    linearizedResolvent X w (Sum.inl i) (Sum.inl j) = sampleCovResolvent X w i j := by
  rw [linearizedResolvent_eq_fromBlocks X hw]; rfl

/-- Block `(1,2)` entry of `linearizedResolvent X w` equals `(sampleCovResolvent X w * X) i μ`. -/
theorem linearizedResolvent_inl_inr (hw : w.im ≠ 0) (i : Fin p) (μ : Fin n) :
    linearizedResolvent X w (Sum.inl i) (Sum.inr μ) = (sampleCovResolvent X w * X) i μ := by
  rw [linearizedResolvent_eq_fromBlocks X hw]; rfl

/-- Block `(2,1)` entry of `linearizedResolvent X w` equals `(Xᴴ * sampleCovResolvent X w) μ i`. -/
theorem linearizedResolvent_inr_inl (hw : w.im ≠ 0) (μ : Fin n) (i : Fin p) :
    linearizedResolvent X w (Sum.inr μ) (Sum.inl i) = (Xᴴ * sampleCovResolvent X w) μ i := by
  rw [linearizedResolvent_eq_fromBlocks X hw]; rfl

/-- Block `(2,2)` entry of `linearizedResolvent X w` equals `w * companionResolvent X w μ ν`. -/
theorem linearizedResolvent_inr_inr (hw : w.im ≠ 0) (μ ν : Fin n) :
    linearizedResolvent X w (Sum.inr μ) (Sum.inr ν) = w * companionResolvent X w μ ν := by
  rw [linearizedResolvent_eq_fromBlocks X hw]; rfl

/-- Exact trace relation `w * (G₁.trace - G₂.trace) = (n : ℂ) - p` for `w.im ≠ 0`. -/
theorem mul_sub_trace_sampleCovResolvent_companionResolvent (hw : w.im ≠ 0) :
    w * ((sampleCovResolvent X w).trace - (companionResolvent X w).trace) = (n : ℂ) - p := by
  have h1 := (isUnit_iff_isUnit_det _).mp
    ((isHermitian_mul_conjTranspose X).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hw))
  have h2 := (isUnit_iff_isUnit_det _).mp
    ((isHermitian_conjTranspose_mul X).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hw))
  have ht1 : (sampleCovResolvent X w * (X * Xᴴ)).trace - w * (sampleCovResolvent X w).trace =
      (p : ℂ) := by
    have ht := congrArg Matrix.trace (Matrix.nonsing_inv_mul _ h1)
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_one, Fintype.card_fin] at ht
    exact ht
  have ht2 : (companionResolvent X w * (Xᴴ * X)).trace - w * (companionResolvent X w).trace =
      (n : ℂ) := by
    have ht := congrArg Matrix.trace (Matrix.nonsing_inv_mul _ h2)
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_one, Fintype.card_fin] at ht
    exact ht
  have htr_eq : (sampleCovResolvent X w * (X * Xᴴ)).trace =
      (companionResolvent X w * (Xᴴ * X)).trace := by
    rw [← Matrix.mul_assoc, sampleCovResolvent_mul_eq X hw, Matrix.mul_assoc,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  linear_combination ht2 - ht1 + htr_eq

/-- Diagonal `(1,1)` entry of `linearizedResolvent X w` has positive imaginary part on `ℂ₊`. -/
theorem im_linearizedResolvent_inl_pos (hw : 0 < w.im) (i : Fin p) :
    0 < (linearizedResolvent X w (Sum.inl i) (Sum.inl i)).im := by
  rw [linearizedResolvent_inl_inl X hw.ne', sampleCovResolvent_def]
  exact (isHermitian_mul_conjTranspose X).im_inv_sub_smul_one_apply_self_pos (by simpa using hw) i

/-- Diagonal `(1,1)` entry of `linearizedResolvent X w` is nonzero for `w.im ≠ 0`. -/
theorem linearizedResolvent_inl_ne_zero (hw : w.im ≠ 0) (i : Fin p) :
    linearizedResolvent X w (Sum.inl i) (Sum.inl i) ≠ 0 := by
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · have hpos' : 0 < (conj w).im := by simpa using neg_pos.mpr hneg
    have him := (isHermitian_mul_conjTranspose X).im_inv_sub_smul_one_apply_self_pos
      (z := conj w) (by simpa using hpos') i
    rw [← (isHermitian_mul_conjTranspose X).conjTranspose_inv_sub_smul_one w,
      Matrix.conjTranspose_apply, ← sampleCovResolvent_def,
      ← linearizedResolvent_inl_inl X hw] at him
    exact fun h0 ↦ by simp [h0] at him
  · exact fun h0 ↦ by have := im_linearizedResolvent_inl_pos X hpos i; simp [h0] at this

/-- Diagonal `(2,2)` entry of `linearizedResolvent X w` is nonzero for `w.im ≠ 0`. -/
theorem linearizedResolvent_inr_ne_zero (hw : w.im ≠ 0) (μ : Fin n) :
    linearizedResolvent X w (Sum.inr μ) (Sum.inr μ) ≠ 0 := by
  rw [linearizedResolvent_inr_inr X hw]
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  refine mul_ne_zero hw0 ?_
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · have hpos' : 0 < (conj w).im := by simpa using neg_pos.mpr hneg
    have him := (isHermitian_conjTranspose_mul X).im_inv_sub_smul_one_apply_self_pos
      (z := conj w) (by simpa using hpos') μ
    rw [← (isHermitian_conjTranspose_mul X).conjTranspose_inv_sub_smul_one w,
      Matrix.conjTranspose_apply, ← companionResolvent_def] at him
    exact fun h0 ↦ by simp [h0] at him
  · have him := (isHermitian_conjTranspose_mul X).im_inv_sub_smul_one_apply_self_pos
      (by simpa using hpos) μ
    exact fun h0 ↦ by rw [companionResolvent_def] at h0; simp [h0] at him

/-- First resolvent identity for `linearizedResolvent`: changing both `X` and `w`. -/
theorem linearizedResolvent_sub_linearizedResolvent (Y : Matrix (Fin p) (Fin n) ℂ) {w₁ w₂ : ℂ}
    (hw₁ : w₁.im ≠ 0) (hw₂ : w₂.im ≠ 0) :
    linearizedResolvent X w₁ - linearizedResolvent Y w₂ =
      linearizedResolvent X w₁ * (linearizedMatrix Y w₂ - linearizedMatrix X w₁) *
        linearizedResolvent Y w₂ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    linearizedMatrix_mul_linearizedResolvent Y hw₂, Matrix.mul_one,
    linearizedResolvent_mul_linearizedMatrix X hw₁, Matrix.one_mul]

/-- Dual first resolvent identity for `linearizedResolvent`. -/
theorem linearizedResolvent_sub_linearizedResolvent' (Y : Matrix (Fin p) (Fin n) ℂ) {w₁ w₂ : ℂ}
    (hw₁ : w₁.im ≠ 0) (hw₂ : w₂.im ≠ 0) :
    linearizedResolvent X w₁ - linearizedResolvent Y w₂ =
      linearizedResolvent Y w₂ * (linearizedMatrix Y w₂ - linearizedMatrix X w₁) *
        linearizedResolvent X w₁ := by
  have h := linearizedResolvent_sub_linearizedResolvent Y X hw₂ hw₁
  rw [← neg_sub (linearizedResolvent X w₁), ← neg_sub (linearizedMatrix Y w₂),
    Matrix.mul_neg, Matrix.neg_mul] at h
  exact neg_injective h

/-- On a zeroed row `i`, `linearizedResolvent (zeroRows X {i}) w` decouples: off-diagonal entries
in row/column `inl i` vanish and the diagonal entry is `-w⁻¹`. -/
theorem linearizedResolvent_zeroRows_single_inl (hw : w.im ≠ 0) (i : Fin p) :
    linearizedResolvent (zeroRows X {i}) w (Sum.inl i) (Sum.inl i) = -w⁻¹ ∧
      (∀ b, b ≠ Sum.inl i → linearizedResolvent (zeroRows X {i}) w (Sum.inl i) b = 0) ∧
      (∀ a, a ≠ Sum.inl i → linearizedResolvent (zeroRows X {i}) w a (Sum.inl i) = 0) := by
  set X' := zeroRows X {i}
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hM_row (c : Fin p ⊕ Fin n) : linearizedMatrix X' w (Sum.inl i) c =
      if c = Sum.inl i then -w else 0 := by
    cases c with
    | inl j =>
      rw [linearizedMatrix_def, Matrix.fromBlocks_apply₁₁]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    | inr μ => rw [linearizedMatrix_def, Matrix.fromBlocks_apply₁₂]; simp [X']
  have hM_col (c : Fin p ⊕ Fin n) : linearizedMatrix X' w c (Sum.inl i) =
      if c = Sum.inl i then -w else 0 := by
    cases c with
    | inl j =>
      rw [linearizedMatrix_def, Matrix.fromBlocks_apply₁₁]
      by_cases hji : j = i <;> simp [hji]
    | inr μ =>
      rw [linearizedMatrix_def, Matrix.fromBlocks_apply₂₁]; simp [X', Matrix.conjTranspose_apply]
  have hleft (b : Fin p ⊕ Fin n) :
      (-w) * linearizedResolvent X' w (Sum.inl i) b = if Sum.inl i = b then 1 else 0 := by
    have hm := congrFun (congrFun (linearizedMatrix_mul_linearizedResolvent X' hw) (Sum.inl i)) b
    rw [Matrix.mul_apply] at hm
    have hsum : ∑ c : Fin p ⊕ Fin n,
        linearizedMatrix X' w (Sum.inl i) c * linearizedResolvent X' w c b =
        (-w) * linearizedResolvent X' w (Sum.inl i) b := by
      rw [Finset.sum_eq_single (Sum.inl i)]
      · rw [hM_row]; simp
      · intro c _ hc; rw [hM_row, ite_eq_right_iff.mpr (fun h ↦ absurd h hc), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hm; simpa [Matrix.one_apply] using hm
  have hright (a : Fin p ⊕ Fin n) :
      linearizedResolvent X' w a (Sum.inl i) * (-w) = if a = Sum.inl i then 1 else 0 := by
    have hm := congrFun (congrFun (linearizedResolvent_mul_linearizedMatrix X' hw) a) (Sum.inl i)
    rw [Matrix.mul_apply] at hm
    have hsum : ∑ c : Fin p ⊕ Fin n,
        linearizedResolvent X' w a c * linearizedMatrix X' w c (Sum.inl i) =
        linearizedResolvent X' w a (Sum.inl i) * (-w) := by
      rw [Finset.sum_eq_single (Sum.inl i)]
      · rw [hM_col]; simp
      · intro c _ hc; rw [hM_col, ite_eq_right_iff.mpr (fun h ↦ absurd h hc), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hm; simpa [Matrix.one_apply] using hm
  refine ⟨?_, fun b hb ↦ ?_, fun a ha ↦ ?_⟩
  · have h := hleft (Sum.inl i); simp only [↓reduceIte] at h
    exact mul_left_cancel₀ (neg_ne_zero.mpr hw0)
      (by rw [h, neg_mul, mul_neg, neg_neg, mul_inv_cancel₀ hw0])
  · have h := hleft b; simp only [hb.symm, ↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hw0)
  · have h := hright a; simp only [ha, ↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_right (neg_ne_zero.mpr hw0)

/-- On a zeroed column `μ`, `linearizedResolvent (zeroCol X μ) w` decouples: off-diagonal entries
in row/column `inr μ` vanish and the diagonal entry is `-1`. -/
theorem linearizedResolvent_zeroCol_inr (hw : w.im ≠ 0) (μ : Fin n) :
    linearizedResolvent (zeroCol X μ) w (Sum.inr μ) (Sum.inr μ) = -1 ∧
      (∀ b, b ≠ Sum.inr μ → linearizedResolvent (zeroCol X μ) w (Sum.inr μ) b = 0) ∧
      (∀ a, a ≠ Sum.inr μ → linearizedResolvent (zeroCol X μ) w a (Sum.inr μ) = 0) := by
  set X' := zeroCol X μ
  have hM_row (c : Fin p ⊕ Fin n) : linearizedMatrix X' w (Sum.inr μ) c =
      if c = Sum.inr μ then -1 else 0 := by
    cases c with
    | inl j =>
      rw [linearizedMatrix_def, Matrix.fromBlocks_apply₂₁]; simp [X', Matrix.conjTranspose_apply]
    | inr ν =>
      rw [linearizedMatrix_def, Matrix.fromBlocks_apply₂₂]
      by_cases hμν : μ = ν <;> simp [hμν, eq_comm]
  have hM_col (c : Fin p ⊕ Fin n) : linearizedMatrix X' w c (Sum.inr μ) =
      if c = Sum.inr μ then -1 else 0 := by
    cases c with
    | inl j => rw [linearizedMatrix_def, Matrix.fromBlocks_apply₁₂]; simp [X']
    | inr ν =>
      rw [linearizedMatrix_def, Matrix.fromBlocks_apply₂₂]
      by_cases hνμ : ν = μ <;> simp [hνμ]
  have hleft (b : Fin p ⊕ Fin n) :
      (-1 : ℂ) * linearizedResolvent X' w (Sum.inr μ) b = if Sum.inr μ = b then 1 else 0 := by
    have hm := congrFun (congrFun (linearizedMatrix_mul_linearizedResolvent X' hw) (Sum.inr μ)) b
    rw [Matrix.mul_apply] at hm
    have hsum : ∑ c : Fin p ⊕ Fin n,
        linearizedMatrix X' w (Sum.inr μ) c * linearizedResolvent X' w c b =
        (-1 : ℂ) * linearizedResolvent X' w (Sum.inr μ) b := by
      rw [Finset.sum_eq_single (Sum.inr μ)]
      · rw [hM_row]; simp
      · intro c _ hc; rw [hM_row, ite_eq_right_iff.mpr (fun h ↦ absurd h hc), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hm; simpa [Matrix.one_apply] using hm
  have hright (a : Fin p ⊕ Fin n) :
      linearizedResolvent X' w a (Sum.inr μ) * (-1 : ℂ) = if a = Sum.inr μ then 1 else 0 := by
    have hm := congrFun (congrFun (linearizedResolvent_mul_linearizedMatrix X' hw) a) (Sum.inr μ)
    rw [Matrix.mul_apply] at hm
    have hsum : ∑ c : Fin p ⊕ Fin n,
        linearizedResolvent X' w a c * linearizedMatrix X' w c (Sum.inr μ) =
        linearizedResolvent X' w a (Sum.inr μ) * (-1 : ℂ) := by
      rw [Finset.sum_eq_single (Sum.inr μ)]
      · rw [hM_col]; simp
      · intro c _ hc; rw [hM_col, ite_eq_right_iff.mpr (fun h ↦ absurd h hc), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hm; simpa [Matrix.one_apply] using hm
  refine ⟨?_, fun b hb ↦ ?_, fun a ha ↦ ?_⟩
  · have h := hleft (Sum.inr μ); simp only [↓reduceIte] at h; linear_combination -h
  · have h := hleft b; simp only [hb.symm, ↓reduceIte] at h; linear_combination -h
  · have h := hright a; simp only [ha, ↓reduceIte] at h; linear_combination -h

private lemma linearizedMatrix_sub_zeroRows_single_apply (i : Fin p) (c d : Fin p ⊕ Fin n) :
    (linearizedMatrix (zeroRows X {i}) w - linearizedMatrix X w) c d =
      match c, d with
      | Sum.inl j, Sum.inr μ => if j = i then -X i μ else 0
      | Sum.inr μ, Sum.inl j => if j = i then -star (X i μ) else 0
      | _, _ => 0 := by
  cases c <;> cases d <;>
    simp [linearizedMatrix_def, Matrix.fromBlocks, Matrix.conjTranspose_apply]
  · split_ifs with h <;> simp [h]
  · split_ifs with h <;> simp [h]

private lemma mul_zeroRows_diff_mul_apply (P Q : Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℂ)
    (i : Fin p) (a b : Fin p ⊕ Fin n) :
    (P * (linearizedMatrix (zeroRows X {i}) w - linearizedMatrix X w) * Q) a b =
      -(P a (Sum.inl i) * ∑ μ : Fin n, X i μ * Q (Sum.inr μ) b) -
        (∑ μ : Fin n, P a (Sum.inr μ) * star (X i μ)) * Q (Sum.inl i) b := by
  set D := linearizedMatrix (zeroRows X {i}) w - linearizedMatrix X w
  have hrow1 (j : Fin p) : (P * D) a (Sum.inl j) =
      if j = i then -(∑ μ : Fin n, P a (Sum.inr μ) * star (X i μ)) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 : ∑ k : Fin p, P a (Sum.inl k) * D (Sum.inl k) (Sum.inl j) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [show D (Sum.inl k) (Sum.inl j) = 0 from
          linearizedMatrix_sub_zeroRows_single_apply X i _ _, mul_zero]
    rw [h1, zero_add]
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [show D (Sum.inr μ) (Sum.inl j) = -star (X j μ) by
        simpa [D] using linearizedMatrix_sub_zeroRows_single_apply X j (Sum.inr μ) (Sum.inl j),
        mul_neg]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji)]
      exact Finset.sum_eq_zero fun μ _ ↦ by
        rw [show D (Sum.inr μ) (Sum.inl j) = 0 by
          simpa [D, hji] using
            linearizedMatrix_sub_zeroRows_single_apply X i (Sum.inr μ) (Sum.inl j), mul_zero]
  have hrow2 (μ : Fin n) : (P * D) a (Sum.inr μ) = -(P a (Sum.inl i) * X i μ) := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h2 : ∑ ν : Fin n, P a (Sum.inr ν) * D (Sum.inr ν) (Sum.inr μ) = 0 :=
      Finset.sum_eq_zero fun ν _ ↦ by
        rw [show D (Sum.inr ν) (Sum.inr μ) = 0 from
          linearizedMatrix_sub_zeroRows_single_apply X i _ _, mul_zero]
    rw [h2, add_zero, Finset.sum_eq_single i]
    · rw [show D (Sum.inl i) (Sum.inr μ) = -X i μ by
        simpa [D] using linearizedMatrix_sub_zeroRows_single_apply X i (Sum.inl i) (Sum.inr μ),
        mul_neg]
    · intro k _ hk
      rw [show D (Sum.inl k) (Sum.inr μ) = 0 by
        simpa [D, hk] using linearizedMatrix_sub_zeroRows_single_apply X i (Sum.inl k) (Sum.inr μ),
        mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hpart1 : ∑ j : Fin p, (P * D) a (Sum.inl j) * Q (Sum.inl j) b =
      -((∑ μ : Fin n, P a (Sum.inr μ) * star (X i μ)) * Q (Sum.inl i) b) := by
    rw [Finset.sum_eq_single i]
    · rw [hrow1 i, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), neg_mul]
    · intro j _ hj; rw [hrow1 j, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpart2 : ∑ μ : Fin n, (P * D) a (Sum.inr μ) * Q (Sum.inr μ) b =
      -(P a (Sum.inl i) * ∑ μ : Fin n, X i μ * Q (Sum.inr μ) b) := by
    calc ∑ μ : Fin n, (P * D) a (Sum.inr μ) * Q (Sum.inr μ) b
        = ∑ μ : Fin n, -(P a (Sum.inl i) * (X i μ * Q (Sum.inr μ) b)) :=
          Finset.sum_congr rfl fun μ _ ↦ by rw [hrow2 μ]; ring
      _ = -(P a (Sum.inl i) * ∑ μ : Fin n, X i μ * Q (Sum.inr μ) b) := by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hpart1, hpart2]; ring

/-- Off-diagonal left row Schur identity for `linearizedResolvent`: for `b ≠ inl i`,
`G (inl i) b = -G (inl i) (inl i) * ∑ μ, X i μ * G^{[i]} (inr μ) b`. -/
theorem linearizedResolvent_inl_apply_of_ne (hw : w.im ≠ 0) (i : Fin p) {b : Fin p ⊕ Fin n}
    (hb : b ≠ Sum.inl i) :
    linearizedResolvent X w (Sum.inl i) b =
      -(linearizedResolvent X w (Sum.inl i) (Sum.inl i) *
        ∑ μ : Fin n, X i μ * linearizedResolvent (zeroRows X {i}) w (Sum.inr μ) b) := by
  have h := congrFun (congrFun
    (linearizedResolvent_sub_linearizedResolvent X (zeroRows X {i}) hw hw) (Sum.inl i)) b
  rw [Matrix.sub_apply, mul_zeroRows_diff_mul_apply,
    (linearizedResolvent_zeroRows_single_inl X hw i).2.1 b hb] at h
  simpa using h

/-- Off-diagonal right row Schur identity for `linearizedResolvent`: for `a ≠ inl i`,
`G a (inl i) = -(∑ μ, G^{[i]} a (inr μ) * star (X i μ)) * G (inl i) (inl i)`. -/
theorem linearizedResolvent_apply_inl_of_ne (hw : w.im ≠ 0) (i : Fin p) {a : Fin p ⊕ Fin n}
    (ha : a ≠ Sum.inl i) :
    linearizedResolvent X w a (Sum.inl i) =
      -((∑ μ : Fin n, linearizedResolvent (zeroRows X {i}) w a (Sum.inr μ) * star (X i μ)) *
        linearizedResolvent X w (Sum.inl i) (Sum.inl i)) := by
  have h := congrFun (congrFun
    (linearizedResolvent_sub_linearizedResolvent' X (zeroRows X {i}) hw hw) a) (Sum.inl i)
  rw [Matrix.sub_apply, mul_zeroRows_diff_mul_apply,
    (linearizedResolvent_zeroRows_single_inl X hw i).2.2 a ha] at h
  simpa using h

/-- Exact row rank-one update: for `b ≠ inl i`,
`G a b - G^{[i]} a b = G a (inl i) * G (inl i) b / G (inl i) (inl i)`. -/
theorem linearizedResolvent_sub_zeroRows_single (hw : w.im ≠ 0) (i : Fin p)
    {a b : Fin p ⊕ Fin n} (hb : b ≠ Sum.inl i) :
    linearizedResolvent X w a b - linearizedResolvent (zeroRows X {i}) w a b =
      linearizedResolvent X w a (Sum.inl i) * linearizedResolvent X w (Sum.inl i) b /
        linearizedResolvent X w (Sum.inl i) (Sum.inl i) := by
  have h := congrFun (congrFun
    (linearizedResolvent_sub_linearizedResolvent X (zeroRows X {i}) hw hw) a) b
  rw [Matrix.sub_apply, mul_zeroRows_diff_mul_apply,
    (linearizedResolvent_zeroRows_single_inl X hw i).2.1 b hb, mul_zero, sub_zero] at h
  have hrow := linearizedResolvent_inl_apply_of_ne X hw i hb
  have hne := linearizedResolvent_inl_ne_zero X hw i
  rw [h, hrow]; field_simp [hne]

/-- Exact diagonal row Schur complement identity:
`(G (inl i) (inl i))⁻¹ = -w - ∑ μ, ∑ ν, X i μ * G^{[i]} (inr μ) (inr ν) * star (X i ν)`. -/
theorem inv_linearizedResolvent_inl_self (hw : w.im ≠ 0) (i : Fin p) :
    (linearizedResolvent X w (Sum.inl i) (Sum.inl i))⁻¹ =
      -w - ∑ μ : Fin n, ∑ ν : Fin n,
        X i μ * linearizedResolvent (zeroRows X {i}) w (Sum.inr μ) (Sum.inr ν) * star (X i ν) := by
  have h := congrFun (congrFun
    (linearizedResolvent_sub_linearizedResolvent X (zeroRows X {i}) hw hw) (Sum.inl i)) (Sum.inl i)
  rw [Matrix.sub_apply, mul_zeroRows_diff_mul_apply] at h
  have hd := linearizedResolvent_zeroRows_single_inl X hw i
  have hne := linearizedResolvent_inl_ne_zero X hw i
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hsum0 : ∑ μ : Fin n, X i μ * linearizedResolvent (zeroRows X {i}) w (Sum.inr μ) (Sum.inl i) =
      0 := Finset.sum_eq_zero fun μ _ ↦ by rw [hd.2.2 _ (by simp), mul_zero]
  rw [hd.1, hsum0, mul_zero, neg_zero, zero_sub] at h
  have hrow : ∑ ν : Fin n, linearizedResolvent X w (Sum.inl i) (Sum.inr ν) * star (X i ν) =
      -(linearizedResolvent X w (Sum.inl i) (Sum.inl i) *
        ∑ μ : Fin n, ∑ ν : Fin n,
          X i μ * linearizedResolvent (zeroRows X {i}) w (Sum.inr μ) (Sum.inr ν) *
            star (X i ν)) := by
    calc ∑ ν : Fin n, linearizedResolvent X w (Sum.inl i) (Sum.inr ν) * star (X i ν)
        = ∑ ν : Fin n, -(linearizedResolvent X w (Sum.inl i) (Sum.inl i) *
            ∑ μ : Fin n, X i μ *
              linearizedResolvent (zeroRows X {i}) w (Sum.inr μ) (Sum.inr ν)) * star (X i ν) :=
          Finset.sum_congr rfl fun ν _ ↦ by
            rw [linearizedResolvent_inl_apply_of_ne X hw i (by simp)]
      _ = -(linearizedResolvent X w (Sum.inl i) (Sum.inl i) *
            ∑ μ : Fin n, ∑ ν : Fin n,
              X i μ * linearizedResolvent (zeroRows X {i}) w (Sum.inr μ) (Sum.inr ν) *
                star (X i ν)) := by
          simp only [neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          congr 2; refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [Finset.mul_sum]
  rw [hrow] at h
  have hmul : linearizedResolvent X w (Sum.inl i) (Sum.inl i) *
      (-w - ∑ μ : Fin n, ∑ ν : Fin n,
        X i μ * linearizedResolvent (zeroRows X {i}) w (Sum.inr μ) (Sum.inr ν) *
          star (X i ν)) = 1 := by
    have h' : (linearizedResolvent X w (Sum.inl i) (Sum.inl i) - -w⁻¹) * (-w) =
        (-(-(linearizedResolvent X w (Sum.inl i) (Sum.inl i) *
          ∑ μ : Fin n, ∑ ν : Fin n,
            X i μ * linearizedResolvent (zeroRows X {i}) w (Sum.inr μ) (Sum.inr ν) *
              star (X i ν)) * -w⁻¹)) * (-w) := congrArg (· * (-w)) h
    field_simp [hw0] at h'
    linear_combination h'
  exact mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hmul])

private lemma linearizedMatrix_sub_zeroCol_apply (μ : Fin n) (c d : Fin p ⊕ Fin n) :
    (linearizedMatrix (zeroCol X μ) w - linearizedMatrix X w) c d =
      match c, d with
      | Sum.inl i, Sum.inr ν => if ν = μ then -X i μ else 0
      | Sum.inr ν, Sum.inl i => if ν = μ then -star (X i μ) else 0
      | _, _ => 0 := by
  cases c <;> cases d <;>
    simp [linearizedMatrix_def, Matrix.fromBlocks, Matrix.conjTranspose_apply]
  · split_ifs with h <;> simp [h]
  · split_ifs with h <;> simp [h]

private lemma mul_zeroCol_diff_mul_apply (P Q : Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℂ)
    (μ : Fin n) (a b : Fin p ⊕ Fin n) :
    (P * (linearizedMatrix (zeroCol X μ) w - linearizedMatrix X w) * Q) a b =
      -(P a (Sum.inr μ) * ∑ i : Fin p, star (X i μ) * Q (Sum.inl i) b) -
        (∑ i : Fin p, P a (Sum.inl i) * X i μ) * Q (Sum.inr μ) b := by
  set D := linearizedMatrix (zeroCol X μ) w - linearizedMatrix X w
  have hrow1 (j : Fin p) : (P * D) a (Sum.inl j) = -(P a (Sum.inr μ) * star (X j μ)) := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 : ∑ k : Fin p, P a (Sum.inl k) * D (Sum.inl k) (Sum.inl j) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [show D (Sum.inl k) (Sum.inl j) = 0 from
          linearizedMatrix_sub_zeroCol_apply X μ _ _, mul_zero]
    rw [h1, zero_add, Finset.sum_eq_single μ]
    · rw [show D (Sum.inr μ) (Sum.inl j) = -star (X j μ) by
        simpa [D] using linearizedMatrix_sub_zeroCol_apply X μ (Sum.inr μ) (Sum.inl j), mul_neg]
    · intro ν _ hν
      rw [show D (Sum.inr ν) (Sum.inl j) = 0 by
        simpa [D, hν] using linearizedMatrix_sub_zeroCol_apply X μ (Sum.inr ν) (Sum.inl j),
        mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrow2 (ν : Fin n) : (P * D) a (Sum.inr ν) =
      if ν = μ then -(∑ i : Fin p, P a (Sum.inl i) * X i μ) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h2 : ∑ τ : Fin n, P a (Sum.inr τ) * D (Sum.inr τ) (Sum.inr ν) = 0 :=
      Finset.sum_eq_zero fun τ _ ↦ by
        rw [show D (Sum.inr τ) (Sum.inr ν) = 0 from
          linearizedMatrix_sub_zeroCol_apply X μ _ _, mul_zero]
    rw [h2, add_zero]
    by_cases hν : ν = μ
    · subst hν; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show D (Sum.inl i) (Sum.inr ν) = -X i ν by
        simpa [D] using linearizedMatrix_sub_zeroCol_apply X ν (Sum.inl i) (Sum.inr ν), mul_neg]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hν)]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [show D (Sum.inl i) (Sum.inr ν) = 0 by
          simpa [D, hν] using linearizedMatrix_sub_zeroCol_apply X μ (Sum.inl i) (Sum.inr ν),
          mul_zero]
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hpart1 : ∑ j : Fin p, (P * D) a (Sum.inl j) * Q (Sum.inl j) b =
      -(P a (Sum.inr μ) * ∑ j : Fin p, star (X j μ) * Q (Sum.inl j) b) := by
    calc ∑ j : Fin p, (P * D) a (Sum.inl j) * Q (Sum.inl j) b
        = ∑ j : Fin p, -(P a (Sum.inr μ) * (star (X j μ) * Q (Sum.inl j) b)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hrow1 j]; ring
      _ = -(P a (Sum.inr μ) * ∑ j : Fin p, star (X j μ) * Q (Sum.inl j) b) := by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hpart2 : ∑ ν : Fin n, (P * D) a (Sum.inr ν) * Q (Sum.inr ν) b =
      -((∑ i : Fin p, P a (Sum.inl i) * X i μ) * Q (Sum.inr μ) b) := by
    rw [Finset.sum_eq_single μ]
    · rw [hrow2 μ, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), neg_mul]
    · intro ν _ hν; rw [hrow2 ν, ite_eq_right_iff.mpr (fun h ↦ absurd h hν), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hpart1, hpart2]; ring

/-- Off-diagonal left column Schur identity: for `b ≠ inr μ`,
`G (inr μ) b = -G (inr μ) (inr μ) * ∑ i, star (X i μ) * G^{[col μ]} (inl i) b`. -/
theorem linearizedResolvent_inr_apply_of_ne (hw : w.im ≠ 0) (μ : Fin n) {b : Fin p ⊕ Fin n}
    (hb : b ≠ Sum.inr μ) :
    linearizedResolvent X w (Sum.inr μ) b =
      -(linearizedResolvent X w (Sum.inr μ) (Sum.inr μ) *
        ∑ i : Fin p, star (X i μ) * linearizedResolvent (zeroCol X μ) w (Sum.inl i) b) := by
  have h := congrFun (congrFun
    (linearizedResolvent_sub_linearizedResolvent X (zeroCol X μ) hw hw) (Sum.inr μ)) b
  rw [Matrix.sub_apply, mul_zeroCol_diff_mul_apply,
    (linearizedResolvent_zeroCol_inr X hw μ).2.1 b hb] at h
  simpa using h

/-- Off-diagonal right column Schur identity: for `a ≠ inr μ`,
`G a (inr μ) = -(∑ i, G^{[col μ]} a (inl i) * X i μ) * G (inr μ) (inr μ)`. -/
theorem linearizedResolvent_apply_inr_of_ne (hw : w.im ≠ 0) (μ : Fin n) {a : Fin p ⊕ Fin n}
    (ha : a ≠ Sum.inr μ) :
    linearizedResolvent X w a (Sum.inr μ) =
      -((∑ i : Fin p, linearizedResolvent (zeroCol X μ) w a (Sum.inl i) * X i μ) *
        linearizedResolvent X w (Sum.inr μ) (Sum.inr μ)) := by
  have h := congrFun (congrFun
    (linearizedResolvent_sub_linearizedResolvent' X (zeroCol X μ) hw hw) a) (Sum.inr μ)
  rw [Matrix.sub_apply, mul_zeroCol_diff_mul_apply,
    (linearizedResolvent_zeroCol_inr X hw μ).2.2 a ha] at h
  simpa using h

/-- Exact column rank-one update: for `b ≠ inr μ`,
`G a b - G^{[col μ]} a b = G a (inr μ) * G (inr μ) b / G (inr μ) (inr μ)`. -/
theorem linearizedResolvent_sub_zeroCol (hw : w.im ≠ 0) (μ : Fin n)
    {a b : Fin p ⊕ Fin n} (hb : b ≠ Sum.inr μ) :
    linearizedResolvent X w a b - linearizedResolvent (zeroCol X μ) w a b =
      linearizedResolvent X w a (Sum.inr μ) * linearizedResolvent X w (Sum.inr μ) b /
        linearizedResolvent X w (Sum.inr μ) (Sum.inr μ) := by
  have h := congrFun (congrFun
    (linearizedResolvent_sub_linearizedResolvent X (zeroCol X μ) hw hw) a) b
  rw [Matrix.sub_apply, mul_zeroCol_diff_mul_apply,
    (linearizedResolvent_zeroCol_inr X hw μ).2.1 b hb, mul_zero, sub_zero] at h
  have hrow := linearizedResolvent_inr_apply_of_ne X hw μ hb
  have hne := linearizedResolvent_inr_ne_zero X hw μ
  rw [h, hrow]; field_simp [hne]

/-- Exact diagonal column Schur complement identity:
`(G (inr μ) (inr μ))⁻¹ = -1 - ∑ i, ∑ j, star (X i μ) * G^{[col μ]} (inl i) (inl j) * X j μ`. -/
theorem inv_linearizedResolvent_inr_self (hw : w.im ≠ 0) (μ : Fin n) :
    (linearizedResolvent X w (Sum.inr μ) (Sum.inr μ))⁻¹ =
      -1 - ∑ i : Fin p, ∑ j : Fin p,
        star (X i μ) * linearizedResolvent (zeroCol X μ) w (Sum.inl i) (Sum.inl j) * X j μ := by
  have h := congrFun (congrFun
    (linearizedResolvent_sub_linearizedResolvent X (zeroCol X μ) hw hw) (Sum.inr μ)) (Sum.inr μ)
  rw [Matrix.sub_apply, mul_zeroCol_diff_mul_apply] at h
  have hd := linearizedResolvent_zeroCol_inr X hw μ
  have hne := linearizedResolvent_inr_ne_zero X hw μ
  have hsum0 : ∑ i : Fin p, star (X i μ) *
      linearizedResolvent (zeroCol X μ) w (Sum.inl i) (Sum.inr μ) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hd.2.2 _ (by simp), mul_zero]
  rw [hd.1, hsum0, mul_zero, neg_zero, zero_sub] at h
  have hrow : ∑ j : Fin p, linearizedResolvent X w (Sum.inr μ) (Sum.inl j) * X j μ =
      -(linearizedResolvent X w (Sum.inr μ) (Sum.inr μ) *
        ∑ i : Fin p, ∑ j : Fin p,
          star (X i μ) * linearizedResolvent (zeroCol X μ) w (Sum.inl i) (Sum.inl j) *
            X j μ) := by
    calc ∑ j : Fin p, linearizedResolvent X w (Sum.inr μ) (Sum.inl j) * X j μ
        = ∑ j : Fin p, -(linearizedResolvent X w (Sum.inr μ) (Sum.inr μ) *
            ∑ i : Fin p, star (X i μ) *
              linearizedResolvent (zeroCol X μ) w (Sum.inl i) (Sum.inl j)) * X j μ :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [linearizedResolvent_inr_apply_of_ne X hw μ (by simp)]
      _ = -(linearizedResolvent X w (Sum.inr μ) (Sum.inr μ) *
            ∑ i : Fin p, ∑ j : Fin p,
              star (X i μ) * linearizedResolvent (zeroCol X μ) w (Sum.inl i) (Sum.inl j) *
                X j μ) := by
          simp only [neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
  rw [hrow] at h
  have hmul : linearizedResolvent X w (Sum.inr μ) (Sum.inr μ) *
      (-1 - ∑ i : Fin p, ∑ j : Fin p,
        star (X i μ) * linearizedResolvent (zeroCol X μ) w (Sum.inl i) (Sum.inl j) * X j μ) =
      1 := by linear_combination -h
  exact mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hmul])

/-! ### Exact Ward identities for all four blocks of `linearizedResolvent` -/

private lemma gram_resolvent_diag_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (k : Fin m) :
    ((A - z • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹ * A *
      (A - z • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹ᴴ) k k =
      (((z * (A - z • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹ k k).im / z.im : ℝ) : ℂ) := by
  have hu := (isUnit_iff_isUnit_det _).mp (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  set R : Matrix (Fin m) (Fin m) ℂ := (A - z • 1)⁻¹
  have hR_mul : R * A = 1 + z • R := by
    have hm : R * (A - z • 1) = 1 := Matrix.nonsing_inv_mul _ hu
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at hm
    exact eq_add_of_sub_eq hm
  have hR_sub : R - Rᴴ = (z - conj z) • (R * Rᴴ) := by
    rw [hA.conjTranspose_inv_sub_smul_one z,
      hA.inv_sub_smul_one_sub_inv_sub_smul_one_eq (by simpa using hz) (by simpa using hz)]
  have hmul : R * A * Rᴴ = Rᴴ + z • (R * Rᴴ) := by
    rw [hR_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  have h2i : z - conj z = ((2 * z.im : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sub_conj]
  have hne : z - conj z ≠ 0 := by
    rw [h2i]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero hz)) I_ne_zero
  have hRR : (z - conj z) * (R * Rᴴ) k k = R k k - conj (R k k) := by
    have h := congrFun (congrFun hR_sub k) k
    simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
      Complex.star_def] using h.symm
  have hdiag : (z - conj z) * (R * A * Rᴴ) k k = z * R k k - conj (z * R k k) := by
    have h := congrFun (congrFun hmul k) k
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
      Complex.star_def] at h
    rw [h, mul_add, ← mul_assoc, mul_comm (z - conj z) z, mul_assoc, hRR, map_mul]
    ring
  apply mul_left_cancel₀ hne
  rw [hdiag, Complex.sub_conj, h2i]
  push_cast; field_simp [hz]

/-- Ward identity `(1,1)` block: `∑ j, ‖G (inl i) (inl j)‖ ^ 2 = (G (inl i) (inl i)).im / w.im`. -/
theorem sum_norm_linearizedResolvent_inl_inl_sq (hw : w.im ≠ 0) (i : Fin p) :
    ∑ j : Fin p, ‖linearizedResolvent X w (Sum.inl i) (Sum.inl j)‖ ^ 2 =
      (linearizedResolvent X w (Sum.inl i) (Sum.inl i)).im / w.im := by
  simp_rw [linearizedResolvent_inl_inl X hw, sampleCovResolvent_def]
  simpa using (isHermitian_mul_conjTranspose X).sum_norm_inv_sub_smul_one_apply_sq
    (by simpa using hw) i

/-- Ward identity `(1,2)` block (row sum):
`∑ μ, ‖G (inl i) (inr μ)‖ ^ 2 = (w * G (inl i) (inl i)).im / w.im`. -/
theorem sum_norm_linearizedResolvent_inl_inr_sq (hw : w.im ≠ 0) (i : Fin p) :
    ∑ μ : Fin n, ‖linearizedResolvent X w (Sum.inl i) (Sum.inr μ)‖ ^ 2 =
      (w * linearizedResolvent X w (Sum.inl i) (Sum.inl i)).im / w.im := by
  apply Complex.ofReal_injective
  have hprod : (sampleCovResolvent X w * X) * (sampleCovResolvent X w * X)ᴴ =
      sampleCovResolvent X w * (X * Xᴴ) * (sampleCovResolvent X w)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have hsum : ((∑ μ : Fin n, ‖linearizedResolvent X w (Sum.inl i) (Sum.inr μ)‖ ^ 2 : ℝ) : ℂ) =
      (sampleCovResolvent X w * (X * Xᴴ) * (sampleCovResolvent X w)ᴴ) i i := by
    rw [← hprod, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [linearizedResolvent_inl_inr X hw, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.mul_conj', Complex.ofReal_pow]
  rw [hsum, linearizedResolvent_inl_inl X hw, sampleCovResolvent_def]
  exact gram_resolvent_diag_eq (isHermitian_mul_conjTranspose X) hw i

/-- Ward identity `(2,1)` block (column sum):
`∑ μ, ‖G (inr μ) (inl i)‖ ^ 2 = (w * G (inl i) (inl i)).im / w.im`. -/
theorem sum_norm_linearizedResolvent_inr_inl_col_sq (hw : w.im ≠ 0) (i : Fin p) :
    ∑ μ : Fin n, ‖linearizedResolvent X w (Sum.inr μ) (Sum.inl i)‖ ^ 2 =
      (w * linearizedResolvent X w (Sum.inl i) (Sum.inl i)).im / w.im := by
  have hwc : (conj w).im ≠ 0 := by simpa using hw
  have hnorm (μ : Fin n) : ‖linearizedResolvent X w (Sum.inr μ) (Sum.inl i)‖ =
      ‖linearizedResolvent X (conj w) (Sum.inl i) (Sum.inr μ)‖ := by
    have hconj : (sampleCovResolvent X (conj w) * X)ᴴ = Xᴴ * sampleCovResolvent X w := by
      rw [Matrix.conjTranspose_mul, sampleCovResolvent_def, sampleCovResolvent_def,
        (isHermitian_mul_conjTranspose X).conjTranspose_inv_sub_smul_one, starRingEnd_self_apply]
    rw [linearizedResolvent_inr_inl X hw, linearizedResolvent_inl_inr X hwc, ← hconj,
      Matrix.conjTranspose_apply, norm_star]
  simp_rw [hnorm, sum_norm_linearizedResolvent_inl_inr_sq X hwc i]
  rw [linearizedResolvent_inl_inl X hw, linearizedResolvent_inl_inl X hwc,
    sampleCovResolvent_def, sampleCovResolvent_def,
    ← (isHermitian_mul_conjTranspose X).conjTranspose_inv_sub_smul_one w,
    Matrix.conjTranspose_apply, Complex.star_def, ← map_mul, Complex.conj_im, Complex.conj_im]
  ring

/-- Ward identity `(2,1)` block (row sum):
`∑ j, ‖G (inr μ) (inl j)‖ ^ 2 = (G (inr μ) (inr μ)).im / w.im`. -/
theorem sum_norm_linearizedResolvent_inr_inl_sq (hw : w.im ≠ 0) (μ : Fin n) :
    ∑ j : Fin p, ‖linearizedResolvent X w (Sum.inr μ) (Sum.inl j)‖ ^ 2 =
      (linearizedResolvent X w (Sum.inr μ) (Sum.inr μ)).im / w.im := by
  apply Complex.ofReal_injective
  have heq : (companionResolvent X w * Xᴴ) * (companionResolvent X w * Xᴴ)ᴴ =
      companionResolvent X w * (Xᴴ * X) * (companionResolvent X w)ᴴ := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hsum : ((∑ j : Fin p, ‖linearizedResolvent X w (Sum.inr μ) (Sum.inl j)‖ ^ 2 : ℝ) : ℂ) =
      (companionResolvent X w * (Xᴴ * X) * (companionResolvent X w)ᴴ) μ μ := by
    rw [← heq, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [linearizedResolvent_inr_inl X hw, conjTranspose_mul_sampleCovResolvent_eq X hw,
      Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [hsum, linearizedResolvent_inr_inr X hw, companionResolvent_def]
  exact gram_resolvent_diag_eq (isHermitian_conjTranspose_mul X) hw μ

/-- Ward identity `(1,2)` block (column sum):
`∑ j, ‖G (inl j) (inr μ)‖ ^ 2 = (G (inr μ) (inr μ)).im / w.im`. -/
theorem sum_norm_linearizedResolvent_inl_inr_col_sq (hw : w.im ≠ 0) (μ : Fin n) :
    ∑ j : Fin p, ‖linearizedResolvent X w (Sum.inl j) (Sum.inr μ)‖ ^ 2 =
      (linearizedResolvent X w (Sum.inr μ) (Sum.inr μ)).im / w.im := by
  have hwc : (conj w).im ≠ 0 := by simpa using hw
  have hnorm (j : Fin p) : ‖linearizedResolvent X w (Sum.inl j) (Sum.inr μ)‖ =
      ‖linearizedResolvent X (conj w) (Sum.inr μ) (Sum.inl j)‖ := by
    have hconj : (Xᴴ * sampleCovResolvent X (conj w))ᴴ = sampleCovResolvent X w * X := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, sampleCovResolvent_def,
        sampleCovResolvent_def, (isHermitian_mul_conjTranspose X).conjTranspose_inv_sub_smul_one,
        starRingEnd_self_apply]
    rw [linearizedResolvent_inl_inr X hw, linearizedResolvent_inr_inl X hwc, ← hconj,
      Matrix.conjTranspose_apply, norm_star]
  simp_rw [hnorm, sum_norm_linearizedResolvent_inr_inl_sq X hwc μ]
  rw [linearizedResolvent_inr_inr X hw, linearizedResolvent_inr_inr X hwc,
    companionResolvent_def, companionResolvent_def,
    ← (isHermitian_conjTranspose_mul X).conjTranspose_inv_sub_smul_one w,
    Matrix.conjTranspose_apply, Complex.star_def, ← map_mul, Complex.conj_im, Complex.conj_im]
  ring

/-- Ward identity `(2,2)` block:
`∑ ν, ‖G (inr μ) (inr ν)‖ ^ 2 = (conj w * G (inr μ) (inr μ)).im / w.im`. -/
theorem sum_norm_linearizedResolvent_inr_inr_sq (hw : w.im ≠ 0) (μ : Fin n) :
    ∑ ν : Fin n, ‖linearizedResolvent X w (Sum.inr μ) (Sum.inr ν)‖ ^ 2 =
      (conj w * linearizedResolvent X w (Sum.inr μ) (Sum.inr μ)).im / w.im := by
  simp_rw [linearizedResolvent_inr_inr X hw, norm_mul, mul_pow, ← Finset.mul_sum,
    companionResolvent_def]
  rw [(isHermitian_conjTranspose_mul X).sum_norm_inv_sub_smul_one_apply_sq (by simpa using hw) μ,
    RCLike.im_eq_complex_im, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.im_ofReal_mul, mul_div_assoc]

/-- Nonnegativity of `Im (w * G₁ i i)` on `ℂ₊`. -/
theorem im_mul_sampleCovResolvent_self_nonneg (hw : 0 < w.im) (i : Fin p) :
    0 ≤ (w * sampleCovResolvent X w i i).im := by
  have h := sum_norm_linearizedResolvent_inl_inr_sq X hw.ne' i
  rw [linearizedResolvent_inl_inl X hw.ne', eq_div_iff hw.ne'] at h
  have hnn : 0 ≤ (∑ μ : Fin n, ‖linearizedResolvent X w (Sum.inl i) (Sum.inr μ)‖ ^ 2) * w.im :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hw.le
  linarith

/-- Nonnegativity of `Im (1 + w * p⁻¹ * G₁.trace)` on `ℂ₊`. -/
theorem im_one_add_mul_normalized_trace_nonneg (hw : 0 < w.im) :
    0 ≤ (1 + w * (((p : ℂ)⁻¹) * (sampleCovResolvent X w).trace)).im := by
  have heq : w * ((p : ℂ)⁻¹ * (sampleCovResolvent X w).trace) =
      (((p : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin p, w * sampleCovResolvent X w i i := by
    simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring
  rw [Complex.add_im, Complex.one_im, zero_add, heq, Complex.im_ofReal_mul, Complex.im_sum]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
    im_mul_sampleCovResolvent_self_nonneg X hw i)

/-! ### Deterministic entrywise, operator-norm, and Lipschitz bounds -/

/-- Entrywise bound `‖sampleCovResolvent X w i j‖ ≤ (w.im)⁻¹` for `0 < w.im`. -/
theorem norm_sampleCovResolvent_apply_le (hw : 0 < w.im) (i j : Fin p) :
    ‖sampleCovResolvent X w i j‖ ≤ (w.im)⁻¹ := by
  have hop := (isHermitian_mul_conjTranspose X).l2_opNorm_inv_sub_smul_one_le
    (z := w) (by simpa using hw.ne')
  rw [RCLike.im_eq_complex_im, abs_of_pos hw] at hop
  exact (Matrix.norm_apply_le_l2_opNorm _ i j).trans hop

/-- Entrywise bound `‖companionResolvent X w μ ν‖ ≤ (w.im)⁻¹` for `0 < w.im`. -/
theorem norm_companionResolvent_apply_le (hw : 0 < w.im) (μ ν : Fin n) :
    ‖companionResolvent X w μ ν‖ ≤ (w.im)⁻¹ := by
  have hop := (isHermitian_conjTranspose_mul X).l2_opNorm_inv_sub_smul_one_le
    (z := w) (by simpa using hw.ne')
  rw [RCLike.im_eq_complex_im, abs_of_pos hw] at hop
  exact (Matrix.norm_apply_le_l2_opNorm _ μ ν).trans hop

private lemma sq_le_max_norm_div_im_sq {x y : ℝ} {z : ℂ} (hxy : x ^ 2 ≤ y)
    (hy : y ≤ ‖z‖ * (z.im)⁻¹ / z.im) : x ^ 2 ≤ (max 1 ‖z‖ / z.im) ^ 2 := by
  have hM : 1 ≤ max 1 ‖z‖ := le_max_left _ _
  have hW : ‖z‖ ≤ max 1 ‖z‖ := le_max_right _ _
  calc x ^ 2 ≤ ‖z‖ * (z.im)⁻¹ / z.im := hxy.trans hy
    _ = ‖z‖ / z.im ^ 2 := by ring
    _ ≤ max 1 ‖z‖ ^ 2 / z.im ^ 2 := div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
    _ = (max 1 ‖z‖ / z.im) ^ 2 := (div_pow _ _ 2).symm

/-- Universal entrywise bound `‖linearizedResolvent X w a b‖ ≤ max 1 ‖w‖ / w.im` for `0 < w.im`. -/
theorem norm_linearizedResolvent_apply_le (hw : 0 < w.im) (a b : Fin p ⊕ Fin n) :
    ‖linearizedResolvent X w a b‖ ≤ max 1 ‖w‖ / w.im := by
  have hM : 1 ≤ max 1 ‖w‖ := le_max_left _ _
  have hW : ‖w‖ ≤ max 1 ‖w‖ := le_max_right _ _
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      rw [linearizedResolvent_inl_inl X hw.ne', div_eq_mul_inv]
      exact (norm_sampleCovResolvent_apply_le X hw i j).trans
        (le_mul_of_one_le_left (inv_nonneg.mpr hw.le) hM)
    | inr μ =>
      have h1 : ‖linearizedResolvent X w (Sum.inl i) (Sum.inr μ)‖ ^ 2 ≤
          ∑ ν : Fin n, ‖linearizedResolvent X w (Sum.inl i) (Sum.inr ν)‖ ^ 2 :=
        Finset.single_le_sum (f := fun ν ↦ ‖linearizedResolvent X w (Sum.inl i) (Sum.inr ν)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ μ)
      rw [sum_norm_linearizedResolvent_inl_inr_sq X hw.ne' i,
        linearizedResolvent_inl_inl X hw.ne'] at h1
      have h2 : (w * sampleCovResolvent X w i i).im ≤ ‖w‖ * (w.im)⁻¹ :=
        (Complex.im_le_norm _).trans ((norm_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left (norm_sampleCovResolvent_apply_le X hw i i) (norm_nonneg w)))
      exact le_of_sq_le_sq
        (sq_le_max_norm_div_im_sq h1 (div_le_div_of_nonneg_right h2 hw.le)) (by positivity)
  | inr μ =>
    cases b with
    | inl i =>
      have h1 : ‖linearizedResolvent X w (Sum.inr μ) (Sum.inl i)‖ ^ 2 ≤
          ∑ ν : Fin n, ‖linearizedResolvent X w (Sum.inr ν) (Sum.inl i)‖ ^ 2 :=
        Finset.single_le_sum (f := fun ν ↦ ‖linearizedResolvent X w (Sum.inr ν) (Sum.inl i)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ μ)
      rw [sum_norm_linearizedResolvent_inr_inl_col_sq X hw.ne' i,
        linearizedResolvent_inl_inl X hw.ne'] at h1
      have h2 : (w * sampleCovResolvent X w i i).im ≤ ‖w‖ * (w.im)⁻¹ :=
        (Complex.im_le_norm _).trans ((norm_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left (norm_sampleCovResolvent_apply_le X hw i i) (norm_nonneg w)))
      exact le_of_sq_le_sq
        (sq_le_max_norm_div_im_sq h1 (div_le_div_of_nonneg_right h2 hw.le)) (by positivity)
    | inr ν =>
      rw [linearizedResolvent_inr_inr X hw.ne', norm_mul, div_eq_mul_inv]
      exact mul_le_mul hW (norm_companionResolvent_apply_le X hw μ ν) (norm_nonneg _)
        (by positivity)

/-- Deterministic upper bound on `‖(G (inl i) (inl i))⁻¹‖` via the row Euclidean norm. -/
theorem norm_inv_linearizedResolvent_inl_le (hw : 0 < w.im) (i : Fin p) :
    ‖(linearizedResolvent X w (Sum.inl i) (Sum.inl i))⁻¹‖ ≤
      ‖w‖ + (‖w‖ / w.im) * ∑ μ : Fin n, ‖X i μ‖ ^ 2 := by
  rw [inv_linearizedResolvent_inl_self X hw.ne' i]
  have h1 : ‖-w - ∑ μ : Fin n, ∑ ν : Fin n,
      X i μ * linearizedResolvent (zeroRows X {i}) w (Sum.inr μ) (Sum.inr ν) * star (X i ν)‖ ≤
      ‖w‖ + ‖∑ μ : Fin n, ∑ ν : Fin n,
        X i μ * linearizedResolvent (zeroRows X {i}) w (Sum.inr μ) (Sum.inr ν) * star (X i ν)‖ :=
    (norm_sub_le _ _).trans_eq (by rw [norm_neg])
  refine h1.trans (add_le_add_right ?_ ‖w‖)
  set G₂ := companionResolvent (zeroRows X {i}) w
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun μ ↦ star (X i μ))
  have hquad : ∑ μ : Fin n, ∑ ν : Fin n,
      X i μ * linearizedResolvent (zeroRows X {i}) w (Sum.inr μ) (Sum.inr ν) * star (X i ν) =
      w * ⟪v, Matrix.toEuclideanLin G₂ v⟫_ℂ := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [RCLike.inner_apply, v, WithLp.ofLp_toLp, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, starRingEnd_apply, star_star, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [linearizedResolvent_inr_inr _ hw.ne']; ring
  have hop : ‖G₂‖ ≤ (w.im)⁻¹ := by
    have h := (isHermitian_conjTranspose_mul (zeroRows X {i})).l2_opNorm_inv_sub_smul_one_le
      (z := w) (by simpa using hw.ne')
    rwa [RCLike.im_eq_complex_im, abs_of_pos hw] at h
  have hv_sq : ‖v‖ ^ 2 = ∑ μ : Fin n, ‖X i μ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun μ _ ↦ by simp [v]
  rw [hquad, norm_mul]
  have hcs : ‖⟪v, Matrix.toEuclideanLin G₂ v⟫_ℂ‖ ≤ (w.im)⁻¹ * ∑ μ : Fin n, ‖X i μ‖ ^ 2 := by
    calc ‖⟪v, Matrix.toEuclideanLin G₂ v⟫_ℂ‖
        ≤ ‖v‖ * ‖Matrix.toEuclideanLin G₂ v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖G₂‖ * ‖v‖) := mul_le_mul_of_nonneg_left
          (by simpa [Matrix.l2_opNorm_def] using
            ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin G₂).toContinuousLinearMap v)
          (norm_nonneg v)
      _ = ‖G₂‖ * ‖v‖ ^ 2 := by ring
      _ ≤ (w.im)⁻¹ * ∑ μ : Fin n, ‖X i μ‖ ^ 2 := by
          rw [hv_sq]; exact mul_le_mul_of_nonneg_right hop (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc ‖w‖ * ‖⟪v, Matrix.toEuclideanLin G₂ v⟫_ℂ‖
      ≤ ‖w‖ * ((w.im)⁻¹ * ∑ μ : Fin n, ‖X i μ‖ ^ 2) := mul_le_mul_of_nonneg_left hcs (norm_nonneg w)
    _ = (‖w‖ / w.im) * ∑ μ : Fin n, ‖X i μ‖ ^ 2 := by ring

private lemma sqrt_sum_inl_le (hw : 0 < w.im) (c : Fin p ⊕ Fin n) :
    Real.sqrt (∑ k : Fin p, ‖linearizedResolvent X w c (Sum.inl k)‖ ^ 2) ≤ max 1 ‖w‖ / w.im ∧
    Real.sqrt (∑ k : Fin p, ‖linearizedResolvent X w (Sum.inl k) c‖ ^ 2) ≤ max 1 ‖w‖ / w.im := by
  have hM : 1 ≤ max 1 ‖w‖ := le_max_left _ _
  have hW : ‖w‖ ≤ max 1 ‖w‖ := le_max_right _ _
  have hbound_inl (i : Fin p) : (linearizedResolvent X w (Sum.inl i) (Sum.inl i)).im / w.im ≤
      (max 1 ‖w‖ / w.im) ^ 2 := by
    have h1 : (linearizedResolvent X w (Sum.inl i) (Sum.inl i)).im ≤ (w.im)⁻¹ := by
      rw [linearizedResolvent_inl_inl X hw.ne']
      exact (Complex.im_le_norm _).trans (norm_sampleCovResolvent_apply_le X hw i i)
    rw [div_pow]
    calc (linearizedResolvent X w (Sum.inl i) (Sum.inl i)).im / w.im
        ≤ (w.im)⁻¹ / w.im := div_le_div_of_nonneg_right h1 hw.le
      _ = 1 / w.im ^ 2 := by ring
      _ ≤ max 1 ‖w‖ ^ 2 / w.im ^ 2 := div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hbound_inr (μ : Fin n) : (linearizedResolvent X w (Sum.inr μ) (Sum.inr μ)).im / w.im ≤
      (max 1 ‖w‖ / w.im) ^ 2 := by
    have h1 : (linearizedResolvent X w (Sum.inr μ) (Sum.inr μ)).im ≤ ‖w‖ * (w.im)⁻¹ := by
      rw [linearizedResolvent_inr_inr X hw.ne']
      exact (Complex.im_le_norm _).trans ((norm_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (norm_companionResolvent_apply_le X hw μ μ) (norm_nonneg w)))
    rw [div_pow]
    calc (linearizedResolvent X w (Sum.inr μ) (Sum.inr μ)).im / w.im
        ≤ (‖w‖ * (w.im)⁻¹) / w.im := div_le_div_of_nonneg_right h1 hw.le
      _ = ‖w‖ / w.im ^ 2 := by ring
      _ ≤ max 1 ‖w‖ ^ 2 / w.im ^ 2 := div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  cases c with
  | inl i =>
    refine ⟨Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
    · rw [sum_norm_linearizedResolvent_inl_inl_sq X hw.ne' i]; exact hbound_inl i
    · have hwc : (conj w).im ≠ 0 := by simpa using hw.ne'
      have hsym (k : Fin p) : ‖linearizedResolvent X w (Sum.inl k) (Sum.inl i)‖ =
          ‖linearizedResolvent X (conj w) (Sum.inl i) (Sum.inl k)‖ := by
        rw [linearizedResolvent_inl_inl X hw.ne', linearizedResolvent_inl_inl X hwc,
          sampleCovResolvent_def, sampleCovResolvent_def,
          ← (isHermitian_mul_conjTranspose X).conjTranspose_inv_sub_smul_one w,
          Matrix.conjTranspose_apply, norm_star]
      simp_rw [hsym, sum_norm_linearizedResolvent_inl_inl_sq X hwc i]
      have him_eq : (linearizedResolvent X (conj w) (Sum.inl i) (Sum.inl i)).im / (conj w).im =
          (linearizedResolvent X w (Sum.inl i) (Sum.inl i)).im / w.im := by
        rw [linearizedResolvent_inl_inl X hw.ne', linearizedResolvent_inl_inl X hwc,
          sampleCovResolvent_def, sampleCovResolvent_def,
          ← (isHermitian_mul_conjTranspose X).conjTranspose_inv_sub_smul_one w,
          Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im, Complex.conj_im,
          neg_div_neg_eq]
      rw [him_eq]; exact hbound_inl i
  | inr μ =>
    refine ⟨Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
    · rw [sum_norm_linearizedResolvent_inr_inl_sq X hw.ne' μ]; exact hbound_inr μ
    · rw [sum_norm_linearizedResolvent_inl_inr_col_sq X hw.ne' μ]; exact hbound_inr μ

/-- Lipschitz continuity of `linearizedResolvent X w` in the spectral parameter `w` on `ℂ₊`. -/
theorem norm_linearizedResolvent_sub_param_le {w₁ w₂ : ℂ} (hw₁ : 0 < w₁.im) (hw₂ : 0 < w₂.im)
    (a b : Fin p ⊕ Fin n) :
    ‖linearizedResolvent X w₁ a b - linearizedResolvent X w₂ a b‖ ≤
      ‖w₁ - w₂‖ * (max 1 ‖w₁‖ / w₁.im) * (max 1 ‖w₂‖ / w₂.im) := by
  have hdiff := congrFun (congrFun
    (linearizedResolvent_sub_linearizedResolvent X X hw₁.ne' hw₂.ne') a) b
  set E : Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℂ :=
    Matrix.fromBlocks ((w₁ - w₂) • (1 : Matrix (Fin p) (Fin p) ℂ)) 0 0 0
  have hM : linearizedMatrix X w₂ - linearizedMatrix X w₁ = E := by
    ext a b
    rcases a with i | μ <;> rcases b with j | ν <;>
      simp [E, linearizedMatrix_def, Matrix.fromBlocks, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, sub_eq_neg_add]
  rw [Matrix.sub_apply, hM] at hdiff
  have hsum : (linearizedResolvent X w₁ * E * linearizedResolvent X w₂) a b =
      (w₁ - w₂) * ∑ k : Fin p,
        linearizedResolvent X w₁ a (Sum.inl k) * linearizedResolvent X w₂ (Sum.inl k) b := by
    have hPE1 (k : Fin p) : (linearizedResolvent X w₁ * E) a (Sum.inl k) =
        linearizedResolvent X w₁ a (Sum.inl k) * (w₁ - w₂) := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h2 : ∑ μ : Fin n,
          linearizedResolvent X w₁ a (Sum.inr μ) * E (Sum.inr μ) (Sum.inl k) = 0 :=
        Finset.sum_eq_zero fun μ _ ↦ by simp [E]
      rw [h2, add_zero, Finset.sum_eq_single k]
      · simp [E]
      · intro j _ hj; simp [E, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hPE2 (μ : Fin n) : (linearizedResolvent X w₁ * E) a (Sum.inr μ) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [E]
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h2 : ∑ μ : Fin n, (linearizedResolvent X w₁ * E) a (Sum.inr μ) *
        linearizedResolvent X w₂ (Sum.inr μ) b = 0 :=
      Finset.sum_eq_zero fun μ _ ↦ by rw [hPE2 μ, zero_mul]
    rw [h2, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [hPE1 k]; ring
  rw [hdiff, hsum, norm_mul]
  have hcs : ‖∑ k : Fin p,
      linearizedResolvent X w₁ a (Sum.inl k) * linearizedResolvent X w₂ (Sum.inl k) b‖ ≤
      Real.sqrt (∑ k : Fin p, ‖linearizedResolvent X w₁ a (Sum.inl k)‖ ^ 2) *
        Real.sqrt (∑ k : Fin p, ‖linearizedResolvent X w₂ (Sum.inl k) b‖ ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_mul]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k : Fin p ↦ ‖linearizedResolvent X w₁ a (Sum.inl k)‖)
      (fun k : Fin p ↦ ‖linearizedResolvent X w₂ (Sum.inl k) b‖)
    exact le_of_sq_le_sq (by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hsq)
      (by positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul (sqrt_sum_inl_le X hw₁ a).1 (sqrt_sum_inl_le X hw₂ b).2
      (Real.sqrt_nonneg _) (by positivity)))
    (norm_nonneg _)

/-! ### Self-consistent quadratic residual and multi-row removal stability -/

/-- Exact self-consistent Marchenko--Pastur residual identity for `X` with variance scale `σ`:
writing `m₁ = p⁻¹ Tr G₁`, `A₀ = -(w + σ² (γ - 1) + σ² γ w m₁)`, and
`ϒ i = σ² n⁻¹ (Tr G₂₂ - Tr G₂₂^{[i]}) - Z i`, we have
`σ² γ w m₁² + (w + σ² (γ - 1)) m₁ + 1 = A₀⁻¹ (p⁻¹ ∑ i, ϒ i) - p⁻¹ ∑ i, ϒ i² / (A₀ (A₀ + ϒ i))`. -/
theorem mp_selfConsistent_residual_eq (hp : 1 ≤ p) (hn : 1 ≤ n) (σ : ℝ) (hw : w.im ≠ 0)
    (hA0 : -(w + ((σ ^ 2 : ℝ) : ℂ) * ((p : ℂ) / n - 1) +
      ((σ ^ 2 : ℝ) : ℂ) * ((p : ℂ) / n) * w * (((p : ℂ)⁻¹) * (sampleCovResolvent X w).trace)) ≠ 0) :
    let γ : ℂ := (p : ℂ) / n
    let m₁ : ℂ := ((p : ℂ)⁻¹) * (sampleCovResolvent X w).trace
    let A₀ : ℂ := -(w + ((σ ^ 2 : ℝ) : ℂ) * (γ - 1) + ((σ ^ 2 : ℝ) : ℂ) * γ * w * m₁)
    let Z : Fin p → ℂ := fun i ↦
      (∑ μ : Fin n, ∑ ν : Fin n,
        X i μ * linearizedResolvent (zeroRows X {i}) w (Sum.inr μ) (Sum.inr ν) * star (X i ν)) -
      (((σ ^ 2 : ℝ) : ℂ) / n) * ∑ μ : Fin n,
        linearizedResolvent (zeroRows X {i}) w (Sum.inr μ) (Sum.inr μ)
    let ϒ : Fin p → ℂ := fun i ↦
      (((σ ^ 2 : ℝ) : ℂ) / n) * ∑ μ : Fin n,
        (linearizedResolvent X w (Sum.inr μ) (Sum.inr μ) -
          linearizedResolvent (zeroRows X {i}) w (Sum.inr μ) (Sum.inr μ)) - Z i
    ((σ ^ 2 : ℝ) : ℂ) * γ * w * m₁ ^ 2 + (w + ((σ ^ 2 : ℝ) : ℂ) * (γ - 1)) * m₁ + 1 =
      A₀⁻¹ * (((p : ℂ)⁻¹) * ∑ i : Fin p, ϒ i) -
        ((p : ℂ)⁻¹) * ∑ i : Fin p, ϒ i ^ 2 / (A₀ * (A₀ + ϒ i)) := by
  intro γ m₁ A₀ Z ϒ
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htr22 : (((σ ^ 2 : ℝ) : ℂ) / n) * ∑ μ : Fin n,
      linearizedResolvent X w (Sum.inr μ) (Sum.inr μ) =
      ((σ ^ 2 : ℝ) : ℂ) * (γ - 1) + ((σ ^ 2 : ℝ) : ℂ) * γ * w * m₁ := by
    have htr := mul_sub_trace_sampleCovResolvent_companionResolvent X hw
    have hsum : ∑ μ : Fin n, linearizedResolvent X w (Sum.inr μ) (Sum.inr μ) =
        w * (companionResolvent X w).trace := by
      simp_rw [linearizedResolvent_inr_inr X hw, ← Finset.mul_sum]; rfl
    rw [hsum]
    have hm1_tr : (sampleCovResolvent X w).trace = (p : ℂ) * m₁ := by
      dsimp only [m₁]; field_simp [hpC]
    have h2 : w * (companionResolvent X w).trace = w * (p : ℂ) * m₁ + ((p : ℂ) - n) := by
      rw [hm1_tr] at htr; linear_combination -htr
    rw [h2]; dsimp only [γ]; field_simp [hnC]; ring
  have hinv_eq (i : Fin p) : (linearizedResolvent X w (Sum.inl i) (Sum.inl i))⁻¹ = A₀ + ϒ i := by
    rw [inv_linearizedResolvent_inl_self X hw i]
    have hsub : (((σ ^ 2 : ℝ) : ℂ) / n) * ∑ μ : Fin n,
        (linearizedResolvent X w (Sum.inr μ) (Sum.inr μ) -
          linearizedResolvent (zeroRows X {i}) w (Sum.inr μ) (Sum.inr μ)) =
        (((σ ^ 2 : ℝ) : ℂ) / n) * ∑ μ : Fin n, linearizedResolvent X w (Sum.inr μ) (Sum.inr μ) -
        (((σ ^ 2 : ℝ) : ℂ) / n) * ∑ μ : Fin n,
          linearizedResolvent (zeroRows X {i}) w (Sum.inr μ) (Sum.inr μ) := by
      rw [Finset.sum_sub_distrib, mul_sub]
    dsimp only [A₀, ϒ, Z]; rw [hsub, htr22]; ring
  have hA0' : A₀ ≠ 0 := hA0
  have hstep (i : Fin p) : linearizedResolvent X w (Sum.inl i) (Sum.inl i) - A₀⁻¹ =
      -ϒ i / A₀ ^ 2 + ϒ i ^ 2 / (A₀ ^ 2 * (A₀ + ϒ i)) := by
    have hne : A₀ + ϒ i ≠ 0 := by
      rw [← hinv_eq i]; exact inv_ne_zero (linearizedResolvent_inl_ne_zero X hw i)
    have hG : linearizedResolvent X w (Sum.inl i) (Sum.inl i) = (A₀ + ϒ i)⁻¹ := by
      rw [← hinv_eq i, inv_inv]
    rw [hG]; field_simp [hA0', hne]; ring
  have havg : m₁ - A₀⁻¹ =
      -(A₀ ^ 2)⁻¹ * (((p : ℂ)⁻¹) * ∑ i : Fin p, ϒ i) +
        ((p : ℂ)⁻¹) * ∑ i : Fin p, ϒ i ^ 2 / (A₀ ^ 2 * (A₀ + ϒ i)) := by
    have hm1_eq : m₁ = ((p : ℂ)⁻¹) * ∑ i : Fin p,
        linearizedResolvent X w (Sum.inl i) (Sum.inl i) := by
      dsimp only [m₁]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ (linearizedResolvent_inl_inl X hw i i).symm
    calc m₁ - A₀⁻¹
        = ((p : ℂ)⁻¹) * ∑ i : Fin p, (linearizedResolvent X w (Sum.inl i) (Sum.inl i) - A₀⁻¹) := by
          rw [hm1_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hpC, one_mul]
      _ = ((p : ℂ)⁻¹) * ∑ i : Fin p, (-ϒ i / A₀ ^ 2 + ϒ i ^ 2 / (A₀ ^ 2 * (A₀ + ϒ i))) := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ hstep i
      _ = -(A₀ ^ 2)⁻¹ * (((p : ℂ)⁻¹) * ∑ i : Fin p, ϒ i) +
            ((p : ℂ)⁻¹) * ∑ i : Fin p, ϒ i ^ 2 / (A₀ ^ 2 * (A₀ + ϒ i)) := by
          rw [Finset.sum_add_distrib, mul_add]
          congr 1
          simp_rw [div_eq_mul_inv, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
          ring
  have hmulA : (-A₀) * (m₁ - A₀⁻¹) =
      (-A₀) * (-(A₀ ^ 2)⁻¹ * (((p : ℂ)⁻¹) * ∑ i : Fin p, ϒ i) +
        ((p : ℂ)⁻¹) * ∑ i : Fin p, ϒ i ^ 2 / (A₀ ^ 2 * (A₀ + ϒ i))) :=
    congrArg (fun u ↦ (-A₀) * u) havg
  have hlhs : (-A₀) * (m₁ - A₀⁻¹) =
      ((σ ^ 2 : ℝ) : ℂ) * γ * w * m₁ ^ 2 + (w + ((σ ^ 2 : ℝ) : ℂ) * (γ - 1)) * m₁ + 1 := by
    rw [mul_sub, neg_mul A₀ m₁, neg_mul A₀ A₀⁻¹, mul_inv_cancel₀ hA0', sub_neg_eq_add]
    dsimp only [A₀]; ring
  rw [hlhs] at hmulA; rw [hmulA, mul_add, sub_eq_add_neg]
  congr 1
  · field_simp [hA0']
  · rw [← mul_assoc, mul_comm (-A₀), mul_assoc, Finset.mul_sum, ← mul_neg,
      ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : A₀ + ϒ i ≠ 0 := by
      rw [← hinv_eq i]; exact inv_ne_zero (linearizedResolvent_inl_ne_zero X hw i)
    field_simp [hA0', hne]

/-- Deterministic multi-row removal stability: if `G(X)` has diagonal entries bounded below by
`2 * c₁` and off-diagonal entries bounded by `Φ_o` with `8 * m * Φ_o ≤ c₁`, then for every
`T : Finset (Fin p)` with `T.card ≤ m` and `a, b ∉ inl '' T`:
1. `‖G^{[T]} a b‖ ≤ (1 + T.card / m) * Φ_o ≤ 2 * Φ_o` for `a ≠ b`,
2. `‖G^{[T]} a a - G a a‖ ≤ (T.card / m) * Φ_o ≤ Φ_o`. -/
theorem linearizedResolvent_zeroRows_bounds_of_good (hw : w.im ≠ 0) {c₁ Φ_o : ℝ} {m : ℕ}
    (hc₁ : 0 < c₁) (hΦ : 0 ≤ Φ_o) (hm : 1 ≤ m) (hsmall : 8 * (m : ℝ) * Φ_o ≤ c₁)
    (hdiag : ∀ a : Fin p ⊕ Fin n, 2 * c₁ ≤ ‖linearizedResolvent X w a a‖)
    (hoff : ∀ a b : Fin p ⊕ Fin n, a ≠ b → ‖linearizedResolvent X w a b‖ ≤ Φ_o)
    (T : Finset (Fin p)) (hT : T.card ≤ m) :
    (∀ a b : Fin p ⊕ Fin n, (∀ i ∈ T, a ≠ Sum.inl i) → (∀ i ∈ T, b ≠ Sum.inl i) → a ≠ b →
      ‖linearizedResolvent (zeroRows X T) w a b‖ ≤ (1 + (T.card : ℝ) / m) * Φ_o) ∧
    (∀ a : Fin p ⊕ Fin n, (∀ i ∈ T, a ≠ Sum.inl i) →
      ‖linearizedResolvent (zeroRows X T) w a a - linearizedResolvent X w a a‖ ≤
        ((T.card : ℝ) / m) * Φ_o) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun a b _ _ hab ↦ by simpa using hoff a b hab, fun a _ ↦ by simp⟩
  | insert i S hiS ih =>
    have hScard : S.card ≤ m :=
      (Nat.le_succ S.card).trans (by simpa [Finset.card_insert_of_notMem hiS] using hT)
    obtain ⟨ih_off, ih_diag⟩ := ih hScard
    have hcard_eq : ((insert i S).card : ℝ) = (S.card : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem hiS]; push_cast; ring
    have hS_div_le : (S.card : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hScard)
    have hS_off_le : (1 + (S.card : ℝ) / m) * Φ_o ≤ 2 * Φ_o :=
      mul_le_mul_of_nonneg_right (by linarith) hΦ
    have hGi_ge : c₁ ≤ ‖linearizedResolvent (zeroRows X S) w (Sum.inl i) (Sum.inl i)‖ := by
      have hi_not : ∀ j ∈ S, (Sum.inl i : Fin p ⊕ Fin n) ≠ Sum.inl j := fun j hj h ↦
        hiS (Sum.inl.inj h ▸ hj)
      have hdiff := ih_diag (Sum.inl i) hi_not
      have htri := norm_sub_norm_le (linearizedResolvent X w (Sum.inl i) (Sum.inl i))
        (linearizedResolvent (zeroRows X S) w (Sum.inl i) (Sum.inl i))
      rw [norm_sub_rev] at hdiff
      have hΦ_le : Φ_o ≤ c₁ := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      have hmul_le : (S.card : ℝ) / m * Φ_o ≤ Φ_o := mul_le_of_le_one_left hΦ hS_div_le
      linarith [hdiag (Sum.inl i)]
    have hstep_bound : (2 * Φ_o) ^ 2 / c₁ ≤ Φ_o / m := by
      rw [div_le_div_iff₀ hc₁ hm_pos]; nlinarith
    have hupd (a b : Fin p ⊕ Fin n) (ha : ∀ j ∈ insert i S, a ≠ Sum.inl j)
        (hb : ∀ j ∈ insert i S, b ≠ Sum.inl j) :
        ‖linearizedResolvent (zeroRows X (insert i S)) w a b -
          linearizedResolvent (zeroRows X S) w a b‖ ≤ Φ_o / m := by
      have hai : a ≠ Sum.inl i := ha i (Finset.mem_insert_self i S)
      have hbi : b ≠ Sum.inl i := hb i (Finset.mem_insert_self i S)
      have haS : ∀ j ∈ S, a ≠ Sum.inl j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
      have hbS : ∀ j ∈ S, b ≠ Sum.inl j := fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
      have hiS' : ∀ j ∈ S, (Sum.inl i : Fin p ⊕ Fin n) ≠ Sum.inl j := fun j hj h ↦
        hiS (Sum.inl.inj h ▸ hj)
      rw [← zeroRows_singleton_zeroRows, norm_sub_rev,
        linearizedResolvent_sub_zeroRows_single (zeroRows X S) hw i hbi, norm_div, norm_mul]
      have h1 : ‖linearizedResolvent (zeroRows X S) w a (Sum.inl i)‖ ≤ 2 * Φ_o :=
        (ih_off a (Sum.inl i) haS hiS' hai).trans hS_off_le
      have h2 : ‖linearizedResolvent (zeroRows X S) w (Sum.inl i) b‖ ≤ 2 * Φ_o :=
        (ih_off (Sum.inl i) b hiS' hbS hbi.symm).trans hS_off_le
      have hnum : ‖linearizedResolvent (zeroRows X S) w a (Sum.inl i)‖ *
          ‖linearizedResolvent (zeroRows X S) w (Sum.inl i) b‖ ≤ (2 * Φ_o) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      exact ((div_le_div_of_nonneg_right hnum (hc₁.le.trans hGi_ge)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hc₁ hGi_ge)).trans hstep_bound
    refine ⟨fun a b ha hb hab ↦ ?_, fun a ha ↦ ?_⟩
    · have haS : ∀ j ∈ S, a ≠ Sum.inl j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
      have hbS : ∀ j ∈ S, b ≠ Sum.inl j := fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
      have h1 := norm_add_le
        (linearizedResolvent (zeroRows X (insert i S)) w a b -
          linearizedResolvent (zeroRows X S) w a b)
        (linearizedResolvent (zeroRows X S) w a b)
      rw [sub_add_cancel] at h1
      calc ‖linearizedResolvent (zeroRows X (insert i S)) w a b‖
          ≤ Φ_o / m + (1 + (S.card : ℝ) / m) * Φ_o :=
            h1.trans (add_le_add (hupd a b ha hb) (ih_off a b haS hbS hab))
        _ = (1 + ((insert i S).card : ℝ) / m) * Φ_o := by rw [hcard_eq]; ring
    · have haS : ∀ j ∈ S, a ≠ Sum.inl j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
      have h1 := norm_add_le
        (linearizedResolvent (zeroRows X (insert i S)) w a a -
          linearizedResolvent (zeroRows X S) w a a)
        (linearizedResolvent (zeroRows X S) w a a - linearizedResolvent X w a a)
      rw [sub_add_sub_cancel] at h1
      calc ‖linearizedResolvent (zeroRows X (insert i S)) w a a - linearizedResolvent X w a a‖
          ≤ Φ_o / m + ((S.card : ℝ) / m) * Φ_o :=
            h1.trans (add_le_add (hupd a a ha ha) (ih_diag a haS))
        _ = (((insert i S).card : ℝ) / m) * Φ_o := by rw [hcard_eq]; ring

end LinearizedAlgebra

end Matrix
