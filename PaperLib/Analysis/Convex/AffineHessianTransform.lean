/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.EuclideanHessian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Affine, Sign-Flip, and Permutation Transformations of Euclidean Hessians

Affine coordinate transformations, sign reversals, and coordinate permutations preserving convexity,
concavity, and Hessian definiteness on `EuclideanSpace ℝ (Fin m)`:

1. **Affine coordinate transformations**: `PaperLib.Convex.affineCoordMap`,
   `PaperLib.Convex.affineFunTransform`, preservation of convexity and concavity for arbitrary
   matrices `T`, strict convexity, strict concavity, `IsPosConvexOn`, and `IsNegConcaveOn` for
   injective `T.mulVec`, exact Hessian congruence `PaperLib.Convex.hessianMat_affineFunTransform`,
   PSD/NSD preservation, equivalence of `IsPosConvexOn` and `IsNegConcaveOn` for invertible square
   `T`, and singular sharpness counterexamples (`T = 0`).
2. **Linear isometries and coordinate sign flips**: general invariance under linear isometries
   `EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)`, `PaperLib.Convex.signFlipCoord`,
   `PaperLib.Convex.signFlipTransform`, exact diagonal Hessian congruence, and full preservation
   across all ten convexity/definiteness predicates.
3. **Coordinate permutations**: `PaperLib.Convex.permCoord`, `PaperLib.Convex.permFunTransform`,
   exact submatrix Hessian congruence, and full preservation across all ten convexity/definiteness
   predicates.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace Matrix

namespace PaperLib

namespace Convex

section AffineTransforms

variable {m n : ℕ}

/-- Affine coordinate map $\mathcal{T}_A(\mathbf{w}) = \mathbf{T}\mathbf{w} + \mathbf{b}$. -/
def affineCoordMap (T : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (T *ᵥ w.ofLp) + b

@[simp, grind =] theorem affineCoordMap_apply (T : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n)) :
    affineCoordMap T b w = WithLp.toLp 2 (T *ᵥ w.ofLp) + b := by rw [affineCoordMap]

theorem affineCoordMap_def (T : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    affineCoordMap T b = fun w ↦ WithLp.toLp 2 (T *ᵥ w.ofLp) + b :=
  funext (affineCoordMap_apply T b)

/-- Pullback transformation $\widehat{\mathcal{T}}_A(\phi) = \phi \circ \mathcal{T}_A$ along
`affineCoordMap T b`. -/
def affineFunTransform (T : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ := φ ∘ affineCoordMap T b

theorem affineFunTransform_def (T : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    affineFunTransform T b φ = φ ∘ affineCoordMap T b := by rw [affineFunTransform]

@[simp, grind =] theorem affineFunTransform_apply (T : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : affineFunTransform T b φ w = φ (affineCoordMap T b w) := by
  rw [affineFunTransform]; rfl

private noncomputable def matrixCoordCLM (T : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
    (T.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)).toContinuousLinearMap

private lemma affineCoordMap_combo (T : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (w₁ w₂ : EuclideanSpace ℝ (Fin n)) {a c : ℝ} (hac : a + c = 1) :
    affineCoordMap T b (a • w₁ + c • w₂) =
      a • affineCoordMap T b w₁ + c • affineCoordMap T b w₂ := by
  ext i; simp only [affineCoordMap_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc a * (T *ᵥ w₁.ofLp) i + c * (T *ᵥ w₂.ofLp) i + b.ofLp i
      = a * (T *ᵥ w₁.ofLp) i + c * (T *ᵥ w₂.ofLp) i + (a + c) * b.ofLp i := by rw [hac, one_mul]
    _ = a * ((T *ᵥ w₁.ofLp) i + b.ofLp i) + c * ((T *ᵥ w₂.ofLp) i + b.ofLp i) := by ring

/-- Smoothness of `affineCoordMap T b`. -/
theorem contDiff_affineCoordMap (T : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ ⊤ (affineCoordMap T b) := by
  rw [show affineCoordMap T b = fun w ↦ matrixCoordCLM T w + b from rfl]
  exact (matrixCoordCLM T).contDiff.add contDiff_const

/-- Preimage of an open set under `affineCoordMap T b` is open. -/
theorem isOpen_preimage_affineCoordMap (T : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D) :
    IsOpen (affineCoordMap T b ⁻¹' D) := hD.preimage (contDiff_affineCoordMap T b).continuous

/-- Preimage of a convex set under `affineCoordMap T b` is convex. -/
theorem convex_preimage_affineCoordMap (T : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {D : Set (EuclideanSpace ℝ (Fin m))} (hD : Convex ℝ D) :
    Convex ℝ (affineCoordMap T b ⁻¹' D) := fun w₁ hw₁ w₂ hw₂ a c ha hc hac ↦ by
  change affineCoordMap T b (a • w₁ + c • w₂) ∈ D
  rw [affineCoordMap_combo T b w₁ w₂ hac]; exact hD hw₁ hw₂ ha hc hac

/-- Any affine coordinate transformation preserves convexity on the preimage domain. -/
theorem convexOn_affineFunTransform (T : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {D : Set (EuclideanSpace ℝ (Fin m))} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ConvexOn ℝ D φ) : ConvexOn ℝ (affineCoordMap T b ⁻¹' D) (affineFunTransform T b φ) :=
  ⟨convex_preimage_affineCoordMap T b hφ.1, fun w₁ hw₁ w₂ hw₂ a c ha hc hac ↦ by
    simp only [affineFunTransform_apply, affineCoordMap_combo T b w₁ w₂ hac]
    exact hφ.2 hw₁ hw₂ ha hc hac⟩

/-- Any affine coordinate transformation preserves concavity on the preimage domain. -/
theorem concaveOn_affineFunTransform (T : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {D : Set (EuclideanSpace ℝ (Fin m))} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ConcaveOn ℝ D φ) : ConcaveOn ℝ (affineCoordMap T b ⁻¹' D) (affineFunTransform T b φ) :=
  ⟨convex_preimage_affineCoordMap T b hφ.1, fun w₁ hw₁ w₂ hw₂ a c ha hc hac ↦ by
    simp only [affineFunTransform_apply, affineCoordMap_combo T b w₁ w₂ hac]
    exact hφ.2 hw₁ hw₂ ha hc hac⟩

/-- An affine coordinate transformation with injective `T.mulVec` preserves strict convexity. -/
theorem strictConvexOn_affineFunTransform {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : Function.Injective T.mulVec) (b : EuclideanSpace ℝ (Fin m))
    {D : Set (EuclideanSpace ℝ (Fin m))} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : StrictConvexOn ℝ D φ) :
    StrictConvexOn ℝ (affineCoordMap T b ⁻¹' D) (affineFunTransform T b φ) :=
  ⟨convex_preimage_affineCoordMap T b hφ.1, fun w₁ hw₁ w₂ hw₂ hne a c ha hc hac ↦ by
    have hne_aff : affineCoordMap T b w₁ ≠ affineCoordMap T b w₂ := fun heq ↦ by
      rw [affineCoordMap_apply, affineCoordMap_apply] at heq
      exact hne (by ext i; exact congrFun (hT (congrArg WithLp.ofLp (add_right_cancel heq))) i)
    simp only [affineFunTransform_apply, affineCoordMap_combo T b w₁ w₂ hac]
    exact hφ.2 hw₁ hw₂ hne_aff ha hc hac⟩

/-- An affine coordinate transformation with injective `T.mulVec` preserves strict concavity. -/
theorem strictConcaveOn_affineFunTransform {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : Function.Injective T.mulVec) (b : EuclideanSpace ℝ (Fin m))
    {D : Set (EuclideanSpace ℝ (Fin m))} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : StrictConcaveOn ℝ D φ) :
    StrictConcaveOn ℝ (affineCoordMap T b ⁻¹' D) (affineFunTransform T b φ) := by
  have htr := strictConvexOn_affineFunTransform hT b (neg_strictConvexOn_iff.mpr hφ)
  rw [show affineFunTransform T b (-φ) = -(affineFunTransform T b φ) by
    ext w; simp [affineFunTransform_apply]] at htr
  exact neg_strictConvexOn_iff.mp htr

/-- Pointwise chain-rule congruence for `hessianMat` under `affineFunTransform` when `φ` is $C^2$
at `affineCoordMap T b w`. -/
theorem hessianMat_affineFunTransform_at (T : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ (affineCoordMap T b w)) :
    hessianMat (affineFunTransform T b φ) w = Tᵀ * hessianMat φ (affineCoordMap T b w) * T := by
  let L := matrixCoordCLM T
  have haff_deriv : ∀ z : EuclideanSpace ℝ (Fin n), HasFDerivAt (affineCoordMap T b) L z :=
    fun z ↦ (L.hasFDerivAt (x := z)).add_const b
  have hev_c2 : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ 2 φ (affineCoordMap T b z) :=
    (contDiff_affineCoordMap T b).continuous.continuousAt.tendsto.eventually
      (hφ.eventually (by simp))
  have hfd_eq : fderiv ℝ (affineFunTransform T b φ) =ᶠ[𝓝 w]
      fun z ↦ (fderiv ℝ φ (affineCoordMap T b z)).comp L :=
    hev_c2.mono fun z hz ↦ ((hz.differentiableAt two_ne_zero).hasFDerivAt.comp z
      (haff_deriv z)).fderiv
  let postCLM : (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ℝ).flip L
  have hd_fderiv := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : HasFDerivAt (fun z ↦ (fderiv ℝ φ (affineCoordMap T b z)).comp L)
      (postCLM.comp ((fderiv ℝ (fderiv ℝ φ) (affineCoordMap T b w)).comp L)) w :=
    postCLM.hasFDerivAt.comp w (hd_fderiv.hasFDerivAt.comp w (haff_deriv w))
  ext i j; rw [hessianMat_apply, hfd_eq.fderiv_eq, h2.fderiv]
  change fderiv ℝ (fderiv ℝ φ) (affineCoordMap T b w)
      (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1)) =
    (Tᵀ * hessianMat φ (affineCoordMap T b w) * T) i j
  rw [fderiv_fderiv_eq_dotProduct_hessianMat, Matrix.mul_assoc]
  have hLs : ∀ k : Fin n, (L (EuclideanSpace.single k 1)).ofLp = T.col k := fun k ↦ by
    change T *ᵥ (EuclideanSpace.single k (1 : ℝ)).ofLp = T.col k
    simp [PiLp.ofLp_single, Matrix.mulVec_single]
  rw [hLs i, hLs j]
  simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply]

/-- **Chain-rule Hessian congruence under affine transformations** on open `D` for $C^2$ `φ`. -/
theorem hessianMat_affineFunTransform (T : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {D : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hD_open : IsOpen D) (hφ : ContDiffOn ℝ 2 φ D)
    {w : EuclideanSpace ℝ (Fin n)} (hw : affineCoordMap T b w ∈ D) :
    hessianMat (affineFunTransform T b φ) w = Tᵀ * hessianMat φ (affineCoordMap T b w) * T :=
  hessianMat_affineFunTransform_at T b (hφ.contDiffAt (hD_open.mem_nhds hw))

/-- Arbitrary affine coordinate transformations preserve `IsPosSemidefHessianOn`. -/
theorem isPosSemidefHessianOn_affineFunTransform (T : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {D : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hD_open : IsOpen D) (hφ : ContDiffOn ℝ 2 φ D)
    (hpsd : IsPosSemidefHessianOn D φ) :
    IsPosSemidefHessianOn (affineCoordMap T b ⁻¹' D) (affineFunTransform T b φ) := by
  rw [isPosSemidefHessianOn_iff]; intro w hw
  have hw' : affineCoordMap T b w ∈ D := hw
  have h1 := ((isPosSemidefHessianOn_iff.mp hpsd)
    (affineCoordMap T b w) hw').conjTranspose_mul_mul_same T
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial,
    ← hessianMat_affineFunTransform T b hD_open hφ hw'] at h1

/-- Arbitrary affine coordinate transformations preserve `IsNegSemidefHessianOn`. -/
theorem isNegSemidefHessianOn_affineFunTransform (T : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {D : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hD_open : IsOpen D) (hφ : ContDiffOn ℝ 2 φ D)
    (hnsd : IsNegSemidefHessianOn D φ) :
    IsNegSemidefHessianOn (affineCoordMap T b ⁻¹' D) (affineFunTransform T b φ) := by
  have hneg : affineFunTransform T b (-φ) = -affineFunTransform T b φ := by
    ext w; simp [affineFunTransform_apply]
  rw [isNegSemidefHessianOn_iff_isPosSemidefHessianOn_neg, ← hneg]
  exact isPosSemidefHessianOn_affineFunTransform T b hD_open hφ.neg
    (isNegSemidefHessianOn_iff_isPosSemidefHessianOn_neg.mp hnsd)

/-- An affine coordinate transformation with injective `T.mulVec` preserves `IsPosConvexOn`. -/
theorem isPosConvexOn_affineFunTransform {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : Function.Injective T.mulVec) (b : EuclideanSpace ℝ (Fin m))
    {D : Set (EuclideanSpace ℝ (Fin m))} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hD_open : IsOpen D) (hφ : ContDiffOn ℝ 2 φ D) (hpos : IsPosConvexOn D φ) :
    IsPosConvexOn (affineCoordMap T b ⁻¹' D) (affineFunTransform T b φ) := by
  rw [isPosConvexOn_iff]; intro w hw
  have hw' : affineCoordMap T b w ∈ D := hw
  have h1 := ((isPosConvexOn_iff.mp hpos)
    (affineCoordMap T b w) hw').conjTranspose_mul_mul_same hT
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial,
    ← hessianMat_affineFunTransform T b hD_open hφ hw'] at h1

/-- An affine coordinate transformation with injective `T.mulVec` preserves `IsNegConcaveOn`. -/
theorem isNegConcaveOn_affineFunTransform {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : Function.Injective T.mulVec) (b : EuclideanSpace ℝ (Fin m))
    {D : Set (EuclideanSpace ℝ (Fin m))} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hD_open : IsOpen D) (hφ : ContDiffOn ℝ 2 φ D) (hneg : IsNegConcaveOn D φ) :
    IsNegConcaveOn (affineCoordMap T b ⁻¹' D) (affineFunTransform T b φ) := by
  have htr : affineFunTransform T b (-φ) = -affineFunTransform T b φ := by
    ext w; simp [affineFunTransform_apply]
  rw [isNegConcaveOn_iff_isPosConvexOn_neg, ← htr]
  exact isPosConvexOn_affineFunTransform hT b hD_open hφ.neg
    (isNegConcaveOn_iff_isPosConvexOn_neg.mp hneg)

/-- For square invertible `T` (`IsUnit T.det`), `IsPosConvexOn` is preserved and reflected by
`affineFunTransform T b φ`. -/
theorem isPosConvexOn_affineFunTransform_iff {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : IsUnit T.det) (b : EuclideanSpace ℝ (Fin m)) {D : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hD_open : IsOpen D) (hφ : ContDiffOn ℝ 2 φ D) :
    IsPosConvexOn (affineCoordMap T b ⁻¹' D) (affineFunTransform T b φ) ↔ IsPosConvexOn D φ := by
  have hT_unit : IsUnit T := T.isUnit_iff_isUnit_det.mpr hT
  have hT_inj : Function.Injective T.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hT_unit
  rw [isPosConvexOn_iff, isPosConvexOn_iff]
  refine ⟨fun hpre u hu ↦ ?_, fun hD w hw ↦ ?_⟩
  · let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (T⁻¹ *ᵥ (u.ofLp - b.ofLp))
    have hTw : affineCoordMap T b w = u := by
      have hmul : T *ᵥ (T⁻¹ *ᵥ (u.ofLp - b.ofLp)) = u.ofLp - b.ofLp := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T hT, Matrix.one_mulVec]
      ext i; simp only [w, affineCoordMap_apply, WithLp.ofLp_add, Pi.add_apply]
      have hi := congrFun hmul i; simp only [Pi.sub_apply] at hi; linarith
    have hwD : w ∈ affineCoordMap T b ⁻¹' D := by rw [mem_preimage, hTw]; exact hu
    have hpd_w : (Tᵀ * hessianMat φ u * T).PosDef := by
      have hp := hpre w hwD; rwa [hessianMat_affineFunTransform T b hD_open hφ hwD, hTw] at hp
    have hconj := hpd_w.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_nonsing_inv_iff.mpr hT_unit))
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hconj
    have hcancel : (T⁻¹)ᵀ * (Tᵀ * hessianMat φ u * T) * T⁻¹ = hessianMat φ u := by
      calc (T⁻¹)ᵀ * (Tᵀ * hessianMat φ u * T) * T⁻¹
          = (T * T⁻¹)ᵀ * hessianMat φ u * (T * T⁻¹) := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = hessianMat φ u := by
              rw [Matrix.mul_nonsing_inv T hT, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rwa [hcancel] at hconj
  · have hw' : affineCoordMap T b w ∈ D := hw
    have h1 := (hD (affineCoordMap T b w) hw').conjTranspose_mul_mul_same hT_inj
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial,
      ← hessianMat_affineFunTransform T b hD_open hφ hw'] at h1

/-- For square invertible `T` (`IsUnit T.det`), `IsNegConcaveOn` is preserved and reflected by
`affineFunTransform T b φ`. -/
theorem isNegConcaveOn_affineFunTransform_iff {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : IsUnit T.det) (b : EuclideanSpace ℝ (Fin m)) {D : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hD_open : IsOpen D) (hφ : ContDiffOn ℝ 2 φ D) :
    IsNegConcaveOn (affineCoordMap T b ⁻¹' D) (affineFunTransform T b φ) ↔ IsNegConcaveOn D φ := by
  have hneg : affineFunTransform T b (-φ) = -affineFunTransform T b φ := by
    ext w; simp [affineFunTransform_apply]
  have hφ_neg : ContDiffOn ℝ 2 (-φ) D := hφ.neg
  rw [isNegConcaveOn_iff_isPosConvexOn_neg, isNegConcaveOn_iff_isPosConvexOn_neg, ← hneg]
  exact isPosConvexOn_affineFunTransform_iff hT b hD_open hφ_neg

private lemma isPosConvexOn_sq_finOne :
    IsPosConvexOn Set.univ (fun u : EuclideanSpace ℝ (Fin 1) ↦ (u.ofLp 0) ^ 2) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hf1 : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 1) ↦ (u.ofLp 0) ^ 2) =
      fun u ↦ ((2 : ℝ) * p0 u) • p0 := by
    ext u v
    have hd : HasFDerivAt ((fun s : ℝ ↦ s ^ 2) ∘ p0) (((2 : ℝ) * p0 u) • p0) u :=
      (by simpa using hasDerivAt_pow 2 (p0 u) :
        HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * p0 u) (p0 u)).comp_hasFDerivAt u p0.hasFDerivAt
    exact DFunLike.congr_fun hd.fderiv v
  rw [isPosConvexOn_iff]; intro u _
  have hf2 : HasFDerivAt (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z.ofLp 0) ^ 2))
      (((2 : ℝ) • p0).smulRight p0) u := by
    rw [hf1]; exact ((p0.hasFDerivAt (x := u)).const_mul (2 : ℝ)).smul_const p0
  have hmat : hessianMat (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z.ofLp 0) ^ 2) u =
      Matrix.of fun _ _ ↦ (2 : ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [hessianMat_apply, hf2.fderiv, p0]
  rw [hmat]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; rfl) fun {x} hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
  have hdot : star x ⬝ᵥ (Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ)) *ᵥ x) = 2 * (x 0) ^ 2 := by
    simp [dotProduct, Matrix.mulVec]; ring
  rw [hdot]; positivity

/-- **Sharpness counterexample for singular `T = 0` (strict convexity)**: `u ↦ (u 0) ^ 2` is
strictly convex on `Set.univ`, whereas its pullback along `affineCoordMap 0 0` is not. -/
theorem not_strictConvexOn_affineFunTransform_zero :
    StrictConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin 1) ↦ (u.ofLp 0) ^ 2) ∧
      ¬ StrictConvexOn ℝ (affineCoordMap (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 ⁻¹' Set.univ)
        (affineFunTransform (0 : Matrix (Fin 1) (Fin 1) ℝ) 0
          (fun u : EuclideanSpace ℝ (Fin 1) ↦ (u.ofLp 0) ^ 2)) := by
  have hc2 : ContDiffOn ℝ 2 (fun u : EuclideanSpace ℝ (Fin 1) ↦ (u.ofLp 0) ^ 2) Set.univ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow 2).contDiffOn
  refine ⟨strictConvexOn_of_isPosConvexOn isOpen_univ convex_univ hc2 isPosConvexOn_sq_finOne,
    fun hsc0 ↦ ?_⟩
  have hne : (0 : EuclideanSpace ℝ (Fin 1)) ≠ EuclideanSpace.single 0 1 := fun heq ↦ by
    have h01 : (0 : ℝ) = 1 := by simpa using congrArg (fun v ↦ v.ofLp 0) heq
    norm_num at h01
  have hineq := hsc0.2 (mem_univ 0) (mem_univ (EuclideanSpace.single 0 1)) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp [affineFunTransform_apply, affineCoordMap_apply] at hineq

/-- **Sharpness counterexample for singular `T = 0` (positive convexity)**: `u ↦ (u 0) ^ 2` is
positive convex on `Set.univ`, whereas its pullback along `affineCoordMap 0 0` is only positive
semidefinite and not positive convex. -/
theorem isPosSemidefHessianOn_and_not_isPosConvexOn_affineFunTransform_zero :
    IsPosConvexOn Set.univ (fun u : EuclideanSpace ℝ (Fin 1) ↦ (u.ofLp 0) ^ 2) ∧
      IsPosSemidefHessianOn Set.univ
        (affineFunTransform (0 : Matrix (Fin 1) (Fin 1) ℝ) 0
          (fun u : EuclideanSpace ℝ (Fin 1) ↦ (u.ofLp 0) ^ 2)) ∧
      ¬ IsPosConvexOn Set.univ
        (affineFunTransform (0 : Matrix (Fin 1) (Fin 1) ℝ) 0
          (fun u : EuclideanSpace ℝ (Fin 1) ↦ (u.ofLp 0) ^ 2)) := by
  have hconst : affineFunTransform (0 : Matrix (Fin 1) (Fin 1) ℝ) 0
      (fun u : EuclideanSpace ℝ (Fin 1) ↦ (u.ofLp 0) ^ 2) = fun _ ↦ 0 := by
    ext w; simp [affineFunTransform_apply, affineCoordMap_apply]
  refine ⟨isPosConvexOn_sq_finOne, ?_, fun hpos ↦ ?_⟩
  · rw [isPosSemidefHessianOn_iff]; intro w _
    rw [hconst, hessianMat_const]; exact Matrix.PosSemidef.zero
  · have hdiag := (isPosConvexOn_iff.mp hpos 0 (mem_univ 0)).diag_pos (i := (0 : Fin 1))
    rw [hconst, hessianMat_const] at hdiag; simp at hdiag

end AffineTransforms

section SymmetryTransforms

variable {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))} {φ : EuclideanSpace ℝ (Fin m) → ℝ}

/-- Second Fréchet derivative chain rule under a linear isometry `iso`. -/
theorem fderiv_fderiv_comp_lie
    (iso : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) (u v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (φ ∘ iso)) u v w = fderiv ℝ (fderiv ℝ φ) (iso u) (iso v) (iso w) := by
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) := iso.toContinuousLinearEquiv
  let post : (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
    e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have h1 : fderiv ℝ (φ ∘ e) = post ∘ (fderiv ℝ φ ∘ e) := by
    ext z x; rw [e.comp_right_fderiv]; simp [post, ContinuousLinearEquiv.arrowCongr_apply]
  change fderiv ℝ (fderiv ℝ (φ ∘ e)) u v w = fderiv ℝ (fderiv ℝ φ) (e u) (e v) (e w)
  rw [h1, post.comp_fderiv, e.comp_right_fderiv]
  simp [post, ContinuousLinearEquiv.arrowCongr_apply]

/-- Symmetry of `hessianMat` is invariant under precomposition with a linear isometry. -/
theorem hessianMat_isSymm_comp_lie_iff
    (iso : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    (hessianMat (φ ∘ iso) u).IsSymm ↔ (hessianMat φ (iso u)).IsSymm := by
  have symm_iff : ∀ M : Matrix (Fin m) (Fin m) ℝ,
      M.IsSymm ↔ ∀ v w : EuclideanSpace ℝ (Fin m),
        v.ofLp ⬝ᵥ (M *ᵥ w.ofLp) = w.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := fun M ↦
    ⟨fun hM v w ↦ by
      rw [Matrix.dotProduct_mulVec, ← hM.eq, Matrix.vecMul_transpose, dotProduct_comm, hM.eq],
     fun h ↦ by
      ext i j; simpa [Matrix.transpose_apply, dotProduct, Matrix.mulVec, PiLp.ofLp_single] using
        h (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)⟩
  rw [symm_iff, symm_iff]
  simp_rw [← fderiv_fderiv_eq_dotProduct_hessianMat, fderiv_fderiv_comp_lie]
  exact ⟨fun h v w ↦ by simpa using h (iso.symm v) (iso.symm w), fun h v w ↦ h (iso v) (iso w)⟩

/-- Positive convexity is invariant under precomposition with a linear isometry. -/
theorem isPosConvexOn_comp_lie_iff
    (iso : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsPosConvexOn (iso ⁻¹' D) (φ ∘ iso) ↔ IsPosConvexOn D φ := by
  rw [isPosConvexOn_iff, isPosConvexOn_iff]
  have pt : ∀ u, (hessianMat (φ ∘ iso) u).PosDef ↔ (hessianMat φ (iso u)).PosDef := fun u ↦ by
    rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec,
      Matrix.isHermitian_iff_isSymm, Matrix.isHermitian_iff_isSymm,
      hessianMat_isSymm_comp_lie_iff]
    refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
    · let v : EuclideanSpace ℝ (Fin m) := iso.symm (WithLp.toLp 2 x)
      have hv : v.ofLp ≠ 0 := fun h0 ↦ hx (by
        have hv0 : v = 0 := by ext i; exact congrFun h0 i
        exact congrArg WithLp.ofLp (by simpa [v] using congrArg iso hv0 : WithLp.toLp 2 x = 0))
      have heq := fderiv_fderiv_comp_lie iso φ u v v
      rw [fderiv_fderiv_eq_dotProduct_hessianMat, fderiv_fderiv_eq_dotProduct_hessianMat] at heq
      have hp := h hv; rw [star_trivial, heq] at hp; simpa [v] using hp
    · let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
      have hv : (iso v).ofLp ≠ 0 := fun h0 ↦ hx (by
        have hiso0 : iso v = 0 := by ext i; exact congrFun h0 i
        exact congrArg WithLp.ofLp (iso.injective (hiso0.trans (map_zero iso).symm)))
      have heq := fderiv_fderiv_comp_lie iso φ u v v
      rw [fderiv_fderiv_eq_dotProduct_hessianMat, fderiv_fderiv_eq_dotProduct_hessianMat] at heq
      have hp := h hv; rw [star_trivial, ← heq] at hp; simpa [v] using hp
  exact ⟨fun h u hu ↦ by simpa using (pt (iso.symm u)).mp (h (iso.symm u) (by simp [hu])),
    fun h u hu ↦ (pt u).mpr (h (iso u) hu)⟩

/-- Positive semidefiniteness of the Hessian is invariant under a linear isometry. -/
theorem isPosSemidefHessianOn_comp_lie_iff
    (iso : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsPosSemidefHessianOn (iso ⁻¹' D) (φ ∘ iso) ↔ IsPosSemidefHessianOn D φ := by
  rw [isPosSemidefHessianOn_iff, isPosSemidefHessianOn_iff]
  have pt : ∀ u, (hessianMat (φ ∘ iso) u).PosSemidef ↔ (hessianMat φ (iso u)).PosSemidef :=
    fun u ↦ by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec,
        Matrix.isHermitian_iff_isSymm, Matrix.isHermitian_iff_isSymm,
        hessianMat_isSymm_comp_lie_iff]
      refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
      · let v : EuclideanSpace ℝ (Fin m) := iso.symm (WithLp.toLp 2 x)
        have heq := fderiv_fderiv_comp_lie iso φ u v v
        rw [fderiv_fderiv_eq_dotProduct_hessianMat, fderiv_fderiv_eq_dotProduct_hessianMat] at heq
        have hp := h v.ofLp; rw [star_trivial, heq] at hp; simpa [v] using hp
      · let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
        have heq := fderiv_fderiv_comp_lie iso φ u v v
        rw [fderiv_fderiv_eq_dotProduct_hessianMat, fderiv_fderiv_eq_dotProduct_hessianMat] at heq
        have hp := h (iso v).ofLp; rw [star_trivial, ← heq] at hp; simpa [v] using hp
  exact ⟨fun h u hu ↦ by simpa using (pt (iso.symm u)).mp (h (iso.symm u) (by simp [hu])),
    fun h u hu ↦ (pt u).mpr (h (iso u) hu)⟩

/-- Convexity of a set is invariant under preimage by a linear isometry. -/
theorem convex_preimage_lie_iff
    (iso : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    Convex ℝ (iso ⁻¹' D) ↔ Convex ℝ D :=
  ⟨fun h ↦ by simpa [preimage_preimage] using h.linear_preimage iso.symm.toLinearMap,
    fun h ↦ h.linear_preimage iso.toLinearMap⟩

/-- Convexity of a function is invariant under precomposition with a linear isometry. -/
theorem convexOn_comp_lie_iff
    (iso : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ (iso ⁻¹' D) (φ ∘ iso) ↔ ConvexOn ℝ D φ :=
  ⟨fun h ↦ ⟨(convex_preimage_lie_iff iso).mp h.1, fun x hx y hy a b ha hb hab ↦ by
      simpa [Function.comp_def, map_add, map_smul, smul_eq_mul] using
        h.2 (show iso.symm x ∈ iso ⁻¹' D by simp [hx])
          (show iso.symm y ∈ iso ⁻¹' D by simp [hy]) ha hb hab⟩,
   fun h ↦ ⟨(convex_preimage_lie_iff iso).mpr h.1, fun x hx y hy a b ha hb hab ↦ by
      simpa [Function.comp_def, map_add, map_smul, smul_eq_mul] using h.2 hx hy ha hb hab⟩⟩

/-- Strict convexity of a function is invariant under precomposition with a linear isometry. -/
theorem strictConvexOn_comp_lie_iff
    (iso : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    StrictConvexOn ℝ (iso ⁻¹' D) (φ ∘ iso) ↔ StrictConvexOn ℝ D φ :=
  ⟨fun h ↦ ⟨(convex_preimage_lie_iff iso).mp h.1, fun x hx y hy hne a b ha hb hab ↦ by
      simpa [Function.comp_def, map_add, map_smul, smul_eq_mul] using
        h.2 (show iso.symm x ∈ iso ⁻¹' D by simp [hx])
          (show iso.symm y ∈ iso ⁻¹' D by simp [hy])
          (fun heq ↦ hne (by simpa using congrArg iso heq)) ha hb hab⟩,
   fun h ↦ ⟨(convex_preimage_lie_iff iso).mpr h.1, fun x hx y hy hne a b ha hb hab ↦ by
      simpa [Function.comp_def, map_add, map_smul, smul_eq_mul] using
        h.2 hx hy (iso.injective.ne hne) ha hb hab⟩⟩

/-- Uniform positive convexity is invariant under precomposition with a linear isometry. -/
theorem isUnifPosConvexOn_comp_lie_iff
    (iso : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsUnifPosConvexOn (iso ⁻¹' D) (φ ∘ iso) ↔ IsUnifPosConvexOn D φ := by
  rw [isUnifPosConvexOn_iff, isUnifPosConvexOn_iff]
  refine and_congr ?_ (exists_congr fun c ↦ and_congr_right fun _ ↦ ?_)
  · exact ⟨fun h u hu ↦ by
        simpa using (hessianMat_isSymm_comp_lie_iff iso φ (iso.symm u)).mp
          (h (iso.symm u) (by simp [hu])),
      fun h u hu ↦ (hessianMat_isSymm_comp_lie_iff iso φ u).mpr (h (iso u) hu)⟩
  · simp_rw [← fderiv_fderiv_eq_dotProduct_hessianMat, fderiv_fderiv_comp_lie]
    exact ⟨fun h u hu x ↦ by
        simpa [iso.symm.norm_map] using h (iso.symm u) (by simp [hu]) (iso.symm x),
      fun h u hu x ↦ by simpa [iso.norm_map] using h (iso u) hu (iso x)⟩

/-- Coordinatewise sign-flip map $(\varepsilon_1 u_1, \ldots, \varepsilon_m u_m)$. -/
def signFlipCoord (ε : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ ε i * u.ofLp i)

@[simp, grind =] theorem signFlipCoord_apply (ε : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    signFlipCoord ε u = WithLp.toLp 2 (fun i ↦ ε i * u.ofLp i) := by rw [signFlipCoord]

theorem signFlipCoord_def (ε : Fin m → ℝ) :
    signFlipCoord ε = fun u ↦ WithLp.toLp 2 (fun i ↦ ε i * u.ofLp i) :=
  funext (signFlipCoord_apply ε)

/-- Pullback of `φ` along `signFlipCoord ε`, representing $\phi(\pm u_1, \ldots, \pm u_m)$. -/
def signFlipTransform (ε : Fin m → ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    EuclideanSpace ℝ (Fin m) → ℝ := φ ∘ signFlipCoord ε

theorem signFlipTransform_def (ε : Fin m → ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    signFlipTransform ε φ = φ ∘ signFlipCoord ε := by rw [signFlipTransform]

@[simp, grind =] theorem signFlipTransform_apply (ε : Fin m → ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : signFlipTransform ε φ u = φ (signFlipCoord ε u) := by
  rw [signFlipTransform]; rfl

/-- `signFlipCoord ε` coincides with `affineCoordMap (Matrix.diagonal ε) 0`. -/
theorem signFlipCoord_eq_affineCoordMap (ε : Fin m → ℝ) :
    signFlipCoord ε = affineCoordMap (Matrix.diagonal ε) 0 := by
  ext u i; simp [signFlipCoord_apply, affineCoordMap_apply, Matrix.mulVec_diagonal]

/-- `signFlipTransform ε φ` coincides with `affineFunTransform (Matrix.diagonal ε) 0 φ`. -/
theorem signFlipTransform_eq_affineFunTransform (ε : Fin m → ℝ)
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    signFlipTransform ε φ = affineFunTransform (Matrix.diagonal ε) 0 φ := by
  rw [signFlipTransform_def, affineFunTransform_def, signFlipCoord_eq_affineCoordMap]

/-- Involutivity of `signFlipCoord ε` when every `ε i` is `±1`. -/
theorem signFlipCoord_involutive {ε : Fin m → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    Function.Involutive (signFlipCoord ε) := fun u ↦ by
  ext i; have hsq : ε i * ε i = 1 := by rcases hε i with h | h <;> simp [h]
  simp only [signFlipCoord_apply, ← mul_assoc, hsq, one_mul]

/-- Bijectivity of `signFlipCoord ε` when every `ε i` is `±1`. -/
theorem signFlipCoord_bijective {ε : Fin m → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    Function.Bijective (signFlipCoord ε) := (signFlipCoord_involutive hε).bijective

/-- Involutivity of `signFlipTransform ε` when every `ε i` is `±1`. -/
theorem signFlipTransform_involutive {ε : Fin m → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    Function.Involutive (signFlipTransform ε) := fun ψ ↦ by
  ext u; rw [signFlipTransform_apply, signFlipTransform_apply, signFlipCoord_involutive hε u]

/-- Euclidean norm invariance of `signFlipCoord ε` when every `ε i` is `±1`. -/
theorem norm_signFlipCoord {ε : Fin m → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (u : EuclideanSpace ℝ (Fin m)) : ‖signFlipCoord ε u‖ = ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hε i with h1 | hm1 <;> [simp [signFlipCoord_apply, h1]; simp [signFlipCoord_apply, hm1]]

private noncomputable def signFlipLIE {ε : Fin m → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun := signFlipCoord ε
  invFun := signFlipCoord ε
  left_inv := signFlipCoord_involutive hε
  right_inv := signFlipCoord_involutive hε
  map_add' x y := by ext i; simp [signFlipCoord_apply, mul_add]
  map_smul' c x := by ext i; simp [signFlipCoord_apply, mul_left_comm]
  norm_map' := norm_signFlipCoord hε

/-- Exact Hessian congruence under `signFlipTransform ε` when every `ε i` is `±1`. -/
theorem hessianMat_signFlipTransform {ε : Fin m → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    hessianMat (signFlipTransform ε φ) u =
      Matrix.diagonal ε * hessianMat φ (signFlipCoord ε u) * Matrix.diagonal ε := by
  ext i j; rw [hessianMat_apply, signFlipTransform_def]
  change fderiv ℝ (fderiv ℝ (φ ∘ signFlipLIE hε)) u
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
  rw [fderiv_fderiv_comp_lie (signFlipLIE hε)]
  change fderiv ℝ (fderiv ℝ φ) (signFlipCoord ε u)
      (signFlipCoord ε (EuclideanSpace.single i 1))
      (signFlipCoord ε (EuclideanSpace.single j 1)) = _
  have hs : ∀ k : Fin m, signFlipCoord ε (EuclideanSpace.single k 1) =
      ε k • EuclideanSpace.single k 1 := fun k ↦ by
    ext l; simp only [signFlipCoord_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
    split_ifs with hlk <;> simp [hlk]
  have hsm : fderiv ℝ (fderiv ℝ φ) (signFlipCoord ε u) (ε i • EuclideanSpace.single i 1)
      (ε j • EuclideanSpace.single j 1) =
      ε i * (ε j * hessianMat φ (signFlipCoord ε u) i j) := by
    rw [map_smul, map_smul]
    change ε j * (ε i * fderiv ℝ (fderiv ℝ φ) (signFlipCoord ε u)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = _
    rw [← hessianMat_apply]; ring
  rw [hs i, hs j, hsm]; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]; ring

theorem convexOn_signFlipTransform_iff {ε : Fin m → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ConvexOn ℝ (signFlipCoord ε ⁻¹' D) (signFlipTransform ε φ) ↔ ConvexOn ℝ D φ := by
  rw [signFlipTransform_def]; exact convexOn_comp_lie_iff (signFlipLIE hε)

theorem strictConvexOn_signFlipTransform_iff {ε : Fin m → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    StrictConvexOn ℝ (signFlipCoord ε ⁻¹' D) (signFlipTransform ε φ) ↔ StrictConvexOn ℝ D φ := by
  rw [signFlipTransform_def]; exact strictConvexOn_comp_lie_iff (signFlipLIE hε)

theorem concaveOn_signFlipTransform_iff {ε : Fin m → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ConcaveOn ℝ (signFlipCoord ε ⁻¹' D) (signFlipTransform ε φ) ↔ ConcaveOn ℝ D φ := by
  rw [← neg_convexOn_iff, ← neg_convexOn_iff, signFlipTransform_def]
  exact convexOn_comp_lie_iff (signFlipLIE hε) (φ := -φ)

theorem strictConcaveOn_signFlipTransform_iff {ε : Fin m → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    StrictConcaveOn ℝ (signFlipCoord ε ⁻¹' D) (signFlipTransform ε φ) ↔ StrictConcaveOn ℝ D φ := by
  rw [← neg_strictConvexOn_iff, ← neg_strictConvexOn_iff, signFlipTransform_def]
  exact strictConvexOn_comp_lie_iff (signFlipLIE hε) (φ := -φ)

theorem isPosConvexOn_signFlipTransform_iff {ε : Fin m → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsPosConvexOn (signFlipCoord ε ⁻¹' D) (signFlipTransform ε φ) ↔ IsPosConvexOn D φ := by
  rw [signFlipTransform_def]; exact isPosConvexOn_comp_lie_iff (signFlipLIE hε)

theorem isNegConcaveOn_signFlipTransform_iff {ε : Fin m → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsNegConcaveOn (signFlipCoord ε ⁻¹' D) (signFlipTransform ε φ) ↔ IsNegConcaveOn D φ := by
  rw [isNegConcaveOn_iff_isPosConvexOn_neg, isNegConcaveOn_iff_isPosConvexOn_neg,
    signFlipTransform_def]
  exact isPosConvexOn_comp_lie_iff (signFlipLIE hε) (φ := -φ)

theorem isPosSemidefHessianOn_signFlipTransform_iff {ε : Fin m → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsPosSemidefHessianOn (signFlipCoord ε ⁻¹' D) (signFlipTransform ε φ) ↔
      IsPosSemidefHessianOn D φ := by
  rw [signFlipTransform_def]; exact isPosSemidefHessianOn_comp_lie_iff (signFlipLIE hε)

theorem isNegSemidefHessianOn_signFlipTransform_iff {ε : Fin m → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsNegSemidefHessianOn (signFlipCoord ε ⁻¹' D) (signFlipTransform ε φ) ↔
      IsNegSemidefHessianOn D φ := by
  rw [isNegSemidefHessianOn_iff_isPosSemidefHessianOn_neg,
    isNegSemidefHessianOn_iff_isPosSemidefHessianOn_neg, signFlipTransform_def]
  exact isPosSemidefHessianOn_comp_lie_iff (signFlipLIE hε) (φ := -φ)

theorem isUnifPosConvexOn_signFlipTransform_iff {ε : Fin m → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsUnifPosConvexOn (signFlipCoord ε ⁻¹' D) (signFlipTransform ε φ) ↔ IsUnifPosConvexOn D φ := by
  rw [signFlipTransform_def]; exact isUnifPosConvexOn_comp_lie_iff (signFlipLIE hε)

theorem isUnifNegConcaveOn_signFlipTransform_iff {ε : Fin m → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsUnifNegConcaveOn (signFlipCoord ε ⁻¹' D) (signFlipTransform ε φ) ↔
      IsUnifNegConcaveOn D φ := by
  rw [isUnifNegConcaveOn_def, isUnifNegConcaveOn_def, signFlipTransform_def]
  exact isUnifPosConvexOn_comp_lie_iff (signFlipLIE hε) (φ := -φ)

/-- Coordinate-permutation map `u ↦ (u (σ 0), …, u (σ (m - 1)))` on `EuclideanSpace ℝ (Fin m)`. -/
def permCoord (σ : Equiv.Perm (Fin m)) (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ u.ofLp (σ i))

@[simp, grind =] theorem permCoord_apply (σ : Equiv.Perm (Fin m)) (u : EuclideanSpace ℝ (Fin m)) :
    permCoord σ u = WithLp.toLp 2 (fun i ↦ u.ofLp (σ i)) := by rw [permCoord]

theorem permCoord_def (σ : Equiv.Perm (Fin m)) :
    permCoord σ = fun u ↦ WithLp.toLp 2 (fun i ↦ u.ofLp (σ i)) := funext (permCoord_apply σ)

/-- Pullback of `φ` along `permCoord σ`. -/
def permFunTransform (σ : Equiv.Perm (Fin m)) (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    EuclideanSpace ℝ (Fin m) → ℝ := φ ∘ permCoord σ

theorem permFunTransform_def (σ : Equiv.Perm (Fin m)) (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    permFunTransform σ φ = φ ∘ permCoord σ := by rw [permFunTransform]

@[simp, grind =] theorem permFunTransform_apply (σ : Equiv.Perm (Fin m))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    permFunTransform σ φ u = φ (permCoord σ u) := by rw [permFunTransform]; rfl

/-- Left inverse law for `permCoord`. -/
theorem permCoord_symm_permCoord (σ : Equiv.Perm (Fin m)) (u : EuclideanSpace ℝ (Fin m)) :
    permCoord σ.symm (permCoord σ u) = u := by ext i; simp [permCoord_apply]

/-- Right inverse law for `permCoord`. -/
theorem permCoord_permCoord_symm (σ : Equiv.Perm (Fin m)) (u : EuclideanSpace ℝ (Fin m)) :
    permCoord σ (permCoord σ.symm u) = u := by ext i; simp [permCoord_apply]

/-- Bijectivity of `permCoord σ`. -/
theorem permCoord_bijective (σ : Equiv.Perm (Fin m)) : Function.Bijective (permCoord σ) :=
  ⟨fun u v h ↦ by rw [← permCoord_symm_permCoord σ u, h, permCoord_symm_permCoord],
    fun u ↦ ⟨permCoord σ.symm u, permCoord_permCoord_symm σ u⟩⟩

/-- Involutivity of `permCoord σ` for any involutive permutation (such as `Equiv.swap i j`). -/
theorem permCoord_involutive_of_involutive {σ : Equiv.Perm (Fin m)}
    (hσ : Function.Involutive σ) : Function.Involutive (permCoord σ) :=
  fun u ↦ by ext i; simp [permCoord_apply, hσ i]

/-- Inverse law for `permFunTransform`. -/
theorem permFunTransform_symm_permFunTransform (σ : Equiv.Perm (Fin m))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) : permFunTransform σ.symm (permFunTransform σ φ) = φ := by
  ext u; rw [permFunTransform_apply, permFunTransform_apply, permCoord_permCoord_symm]

/-- Euclidean norm invariance of `permCoord σ`. -/
theorem norm_permCoord (σ : Equiv.Perm (Fin m)) (u : EuclideanSpace ℝ (Fin m)) :
    ‖permCoord σ u‖ = ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
  simpa [permCoord_apply] using Equiv.sum_comp σ (fun i ↦ ‖u.ofLp i‖ ^ (2 : ℝ))

private noncomputable def permLIE (σ : Equiv.Perm (Fin m)) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun := permCoord σ
  invFun := permCoord σ.symm
  left_inv := permCoord_symm_permCoord σ
  right_inv := permCoord_permCoord_symm σ
  map_add' x y := by ext i; simp [permCoord_apply]
  map_smul' c x := by ext i; simp [permCoord_apply]
  norm_map' := norm_permCoord σ

/-- Exact Hessian submatrix identity under `permFunTransform σ`. -/
theorem hessianMat_permFunTransform (σ : Equiv.Perm (Fin m))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    hessianMat (permFunTransform σ φ) u =
      (hessianMat φ (permCoord σ u)).submatrix σ.symm σ.symm := by
  ext i j; rw [hessianMat_apply, permFunTransform_def]
  change fderiv ℝ (fderiv ℝ (φ ∘ permLIE σ)) u
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
  rw [fderiv_fderiv_comp_lie (permLIE σ)]
  have hs : ∀ k : Fin m, permCoord σ (EuclideanSpace.single k 1) =
      EuclideanSpace.single (σ.symm k) 1 := fun k ↦ by
    ext l; simp [permCoord_apply, PiLp.single_apply, σ.eq_symm_apply]
  change fderiv ℝ (fderiv ℝ φ) (permCoord σ u)
      (permCoord σ (EuclideanSpace.single i 1))
      (permCoord σ (EuclideanSpace.single j 1)) = _
  rw [hs i, hs j, Matrix.submatrix_apply, hessianMat_apply]

theorem convexOn_permFunTransform_iff (σ : Equiv.Perm (Fin m)) :
    ConvexOn ℝ (permCoord σ ⁻¹' D) (permFunTransform σ φ) ↔ ConvexOn ℝ D φ := by
  rw [permFunTransform_def]; exact convexOn_comp_lie_iff (permLIE σ)

theorem strictConvexOn_permFunTransform_iff (σ : Equiv.Perm (Fin m)) :
    StrictConvexOn ℝ (permCoord σ ⁻¹' D) (permFunTransform σ φ) ↔ StrictConvexOn ℝ D φ := by
  rw [permFunTransform_def]; exact strictConvexOn_comp_lie_iff (permLIE σ)

theorem concaveOn_permFunTransform_iff (σ : Equiv.Perm (Fin m)) :
    ConcaveOn ℝ (permCoord σ ⁻¹' D) (permFunTransform σ φ) ↔ ConcaveOn ℝ D φ := by
  rw [← neg_convexOn_iff, ← neg_convexOn_iff, permFunTransform_def]
  exact convexOn_comp_lie_iff (permLIE σ) (φ := -φ)

theorem strictConcaveOn_permFunTransform_iff (σ : Equiv.Perm (Fin m)) :
    StrictConcaveOn ℝ (permCoord σ ⁻¹' D) (permFunTransform σ φ) ↔ StrictConcaveOn ℝ D φ := by
  rw [← neg_strictConvexOn_iff, ← neg_strictConvexOn_iff, permFunTransform_def]
  exact strictConvexOn_comp_lie_iff (permLIE σ) (φ := -φ)

theorem isPosConvexOn_permFunTransform_iff (σ : Equiv.Perm (Fin m)) :
    IsPosConvexOn (permCoord σ ⁻¹' D) (permFunTransform σ φ) ↔ IsPosConvexOn D φ := by
  rw [permFunTransform_def]; exact isPosConvexOn_comp_lie_iff (permLIE σ)

theorem isNegConcaveOn_permFunTransform_iff (σ : Equiv.Perm (Fin m)) :
    IsNegConcaveOn (permCoord σ ⁻¹' D) (permFunTransform σ φ) ↔ IsNegConcaveOn D φ := by
  rw [isNegConcaveOn_iff_isPosConvexOn_neg, isNegConcaveOn_iff_isPosConvexOn_neg,
    permFunTransform_def]
  exact isPosConvexOn_comp_lie_iff (permLIE σ) (φ := -φ)

theorem isPosSemidefHessianOn_permFunTransform_iff (σ : Equiv.Perm (Fin m)) :
    IsPosSemidefHessianOn (permCoord σ ⁻¹' D) (permFunTransform σ φ) ↔
      IsPosSemidefHessianOn D φ := by
  rw [permFunTransform_def]; exact isPosSemidefHessianOn_comp_lie_iff (permLIE σ)

theorem isNegSemidefHessianOn_permFunTransform_iff (σ : Equiv.Perm (Fin m)) :
    IsNegSemidefHessianOn (permCoord σ ⁻¹' D) (permFunTransform σ φ) ↔
      IsNegSemidefHessianOn D φ := by
  rw [isNegSemidefHessianOn_iff_isPosSemidefHessianOn_neg,
    isNegSemidefHessianOn_iff_isPosSemidefHessianOn_neg, permFunTransform_def]
  exact isPosSemidefHessianOn_comp_lie_iff (permLIE σ) (φ := -φ)

theorem isUnifPosConvexOn_permFunTransform_iff (σ : Equiv.Perm (Fin m)) :
    IsUnifPosConvexOn (permCoord σ ⁻¹' D) (permFunTransform σ φ) ↔ IsUnifPosConvexOn D φ := by
  rw [permFunTransform_def]; exact isUnifPosConvexOn_comp_lie_iff (permLIE σ)

theorem isUnifNegConcaveOn_permFunTransform_iff (σ : Equiv.Perm (Fin m)) :
    IsUnifNegConcaveOn (permCoord σ ⁻¹' D) (permFunTransform σ φ) ↔ IsUnifNegConcaveOn D φ := by
  rw [isUnifNegConcaveOn_def, isUnifNegConcaveOn_def, permFunTransform_def]
  exact isUnifPosConvexOn_comp_lie_iff (permLIE σ) (φ := -φ)

end SymmetryTransforms

end Convex

end PaperLib
