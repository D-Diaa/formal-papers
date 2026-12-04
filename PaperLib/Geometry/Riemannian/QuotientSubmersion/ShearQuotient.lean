/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.QuotientSubmersion.MetricDescent
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Geometry.Manifold.Algebra.TypeTags

import PaperLib.Geometry.Riemannian.MatrixMetric

/-!
# Curved Shear Planes and Sharpness Checks for Quotient Submersions

This module instantiates the quotient manifold and Riemannian metric descent theorems on a
non-flat, non-compact free proper Lie group action, and establishes sharpness counterexamples for
both the freeness hypothesis and the `G`-invariance hypothesis (all proved under standard Lean
axioms):

1. **Curved non-compact witness (`PaperLib.Geometry.Riemannian.CurvedShearPlane`)**:
   `G = Multiplicative ℝ` acting freely, smoothly, and properly by horizontal translation along the
   first coordinate on `ℝ²` equipped with the variable-curvature `G`-invariant metric
   `(1 + y²) dx² + dy²`.
2. **Sharpness of freeness**: `ℝˣ` acting smoothly on `ℝ²` by scalar multiplication has a fixed
   point at `0`, failing `IsCancelSMul`, `isotropy_eq_bot`, and `finrank_orbitTangent_eq`.
3. **Sharpness of `G`-invariance (`PaperLib.Geometry.Riemannian.NonInvariantShearPlane`)**:
   `G = Multiplicative ℝ` acting freely, smoothly, and properly on `ℝ²` equipped with the
   non-invariant metric `dx² + (1 + x²) dy²` admits a smooth quotient manifold `M / G` yet admits
   *no* Riemannian bundle metric on `M / G` making `π : M → M / G` a Riemannian submersion.

## Main definitions

* `PaperLib.Geometry.Riemannian.E2`, `PaperLib.Geometry.Riemannian.I2`,
  `PaperLib.Geometry.Riemannian.e2Zero`, `PaperLib.Geometry.Riemannian.e2One`: two-dimensional
  Euclidean ambient model `ℝ²` and standard basis vectors `(1, 0)` and `(0, 1)`.
* `PaperLib.Geometry.Riemannian.curvedShearMetric`,
  `PaperLib.Geometry.Riemannian.CurvedShearPlane`: the smooth `G`-invariant Riemannian metric
  `(1 + y²) dx² + dy²` on `ℝ²` and its `TauCeti.WithMetric` manifold carrier.
* `PaperLib.Geometry.Riemannian.nonInvariantShearMetric`,
  `PaperLib.Geometry.Riemannian.NonInvariantShearPlane`: the non-invariant smooth Riemannian metric
  `dx² + (1 + x²) dy²` on `ℝ²` and its `TauCeti.WithMetric` carrier.

## Main results

* `PaperLib.Geometry.Riemannian.isInvariantRiemannianMetric_curvedShearPlane`,
  `PaperLib.Geometry.Riemannian.curvedShearPlane_nonconstant_metric`,
  `PaperLib.Geometry.Riemannian.finrank_quotientModel_curvedShearPlane`,
  `PaperLib.Geometry.Riemannian.isRiemannianSubmersion_curvedShearQuotient`,
  `PaperLib.Geometry.Riemannian.mgradient_curvedShear_invariant_mem_horizontal`:
  curved quotient Riemannian submersion and gradient horizontality on `CurvedShearPlane`.
* `PaperLib.Geometry.Riemannian.not_isCancelSMul_units_real_euclideanTwo`,
  `PaperLib.Geometry.Riemannian.orbitTangent_units_real_euclideanTwo_zero`:
  sharpness counterexample showing freeness cannot be dropped.
* `PaperLib.Geometry.Riemannian.not_isInvariantRiemannianMetric_nonInvariantShearPlane`,
  `PaperLib.Geometry.Riemannian.not_exists_riemannianSubmersion_nonInvariantShearPlane`:
  sharpness counterexample showing `G`-invariance cannot be dropped.

## References

* B. O'Neill, *The fundamental equations of a submersion*, Michigan Mathematical Journal 13 (1966),
  459–469, §1.
* [J. Lee, *Introduction to Smooth Manifolds*][lee2012], 2nd ed. 2013, Springer New York,
  Chapters 7 and 21, doi:10.1007/978-1-4419-9982-5.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 2.

## Tags

Riemannian submersion, quotient manifold, metric descent, shear metric, sharpness counterexample
-/

public section

noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold Matrix Real Topology

namespace PaperLib.Geometry.Riemannian

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- Two-dimensional Euclidean ambient space `ℝ²` for quotient-submersion witnesses. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Standard model with corners on `ℝ²`. -/
abbrev I2 : ModelWithCorners ℝ E2 E2 := 𝓘(ℝ, E2)

/-- First standard basis vector `(1, 0)` in `E2`. -/
@[expose]
def e2Zero : E2 := EuclideanSpace.single 0 1

/-- Second standard basis vector `(0, 1)` in `E2`. -/
@[expose]
def e2One : E2 := EuclideanSpace.single 1 1

/-- First coordinate of `e2Zero` equals `1`. -/
@[simp, grind =]
theorem e2Zero_apply_zero : e2Zero 0 = 1 := by simp [e2Zero]

/-- Second coordinate of `e2Zero` equals `0`. -/
@[simp, grind =]
theorem e2Zero_apply_one : e2Zero 1 = 0 := by simp [e2Zero]

/-- First coordinate of `e2One` equals `0`. -/
@[simp, grind =]
theorem e2One_apply_zero : e2One 0 = 0 := by simp [e2One]

/-- Second coordinate of `e2One` equals `1`. -/
@[simp, grind =]
theorem e2One_apply_one : e2One 1 = 1 := by simp [e2One]

/-! ### Horizontal Translation Helpers on `TauCeti.WithMetric` -/

section HorizontalTranslationHelpers

variable (gM : Bundle.ContMDiffRiemannianMetric I2 ∞ E2 (fun x : E2 ↦ TangentSpace I2 x))

private lemma horizTrans_mul_smul_eq (g h : Multiplicative ℝ) (x : TauCeti.WithMetric gM) :
    TauCeti.WithMetric.toWithMetric gM
        (x.ofWithMetric + Multiplicative.toAdd (g * h) • e2Zero) =
      TauCeti.WithMetric.toWithMetric gM
        ((TauCeti.WithMetric.toWithMetric gM
          (x.ofWithMetric + Multiplicative.toAdd h • e2Zero)).ofWithMetric +
          Multiplicative.toAdd g • e2Zero) := by
  apply congrArg (TauCeti.WithMetric.toWithMetric gM)
  simp only [toAdd_mul, add_smul]
  abel

private lemma withMetric_inner_cast (x : TauCeti.WithMetric gM) (u v : TangentSpace I2 x) :
    inner ℝ u v = gM.inner x.ofWithMetric
      ((NormedSpace.fromTangentSpace x.ofWithMetric).symm ((tangentSpaceCastModel I2 x) u))
      ((NormedSpace.fromTangentSpace x.ofWithMetric).symm ((tangentSpaceCastModel I2 x) v)) := by
  rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  rfl

variable [MulAction (Multiplicative ℝ) (TauCeti.WithMetric gM)]

private lemma horizTrans_contMDiffSMul
    (hsmul : ∀ (g : Multiplicative ℝ) (x : TauCeti.WithMetric gM),
      (g • x).ofWithMetric = x.ofWithMetric + Multiplicative.toAdd g • e2Zero) :
    ContMDiffSMul 𝓘(ℝ) I2 ∞ (Multiplicative ℝ) (TauCeti.WithMetric gM) where
  contMDiff_smul := by
    have heq : (fun p : Multiplicative ℝ × TauCeti.WithMetric gM ↦ p.1 • p.2) =
        TauCeti.WithMetric.toWithMetric gM ∘
          (fun p : Multiplicative ℝ × TauCeti.WithMetric gM ↦
            p.2.ofWithMetric + Multiplicative.toAdd p.1 • e2Zero) := by
      ext ⟨g, x⟩ i
      exact congrArg (fun z : E2 ↦ z i) (hsmul g x)
    rw [heq]
    have h1 : ContMDiff (𝓘(ℝ).prod I2) I2 ∞
        (fun p : Multiplicative ℝ × TauCeti.WithMetric gM ↦
          p.2.ofWithMetric + Multiplicative.toAdd p.1 • e2Zero) := by
      have hfst : ContMDiff (𝓘(ℝ).prod I2) 𝓘(ℝ) ∞
          (fun p : Multiplicative ℝ × TauCeti.WithMetric gM ↦ Multiplicative.toAdd p.1) :=
        contMDiff_fst
      have hsnd : ContMDiff (𝓘(ℝ).prod I2) I2 ∞
          (fun p : Multiplicative ℝ × TauCeti.WithMetric gM ↦ p.2.ofWithMetric) :=
        (TauCeti.WithMetric.contMDiff_ofWithMetric (g := gM) (n := ∞)).comp contMDiff_snd
      exact hsnd.add (hfst.smul contMDiff_const)
    exact (TauCeti.WithMetric.contMDiff_toWithMetric (g := gM) (n := ∞)).comp h1

private lemma horizTrans_isCancelSMul
    (hsmul : ∀ (g : Multiplicative ℝ) (x : TauCeti.WithMetric gM),
      (g • x).ofWithMetric = x.ofWithMetric + Multiplicative.toAdd g • e2Zero) :
    IsCancelSMul (Multiplicative ℝ) (TauCeti.WithMetric gM) where
  right_cancel' g h x hgh := by
    have h0 := congrArg (fun z : TauCeti.WithMetric gM ↦ z.ofWithMetric 0) hgh
    simp only [hsmul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2Zero_apply_zero, mul_one,
      add_right_inj] at h0
    exact Multiplicative.toAdd.injective h0

private lemma horizTrans_properSMul
    (hsmul : ∀ (g : Multiplicative ℝ) (x : TauCeti.WithMetric gM),
      (g • x).ofWithMetric = x.ofWithMetric + Multiplicative.toAdd g • e2Zero) :
    ProperSMul (Multiplicative ℝ) (TauCeti.WithMetric gM) := by
  have hcont : ContinuousSMul (Multiplicative ℝ) (TauCeti.WithMetric gM) := ⟨by
    have heq : (fun p : Multiplicative ℝ × TauCeti.WithMetric gM ↦ p.1 • p.2) =
        TauCeti.WithMetric.toWithMetric gM ∘
          (fun p : Multiplicative ℝ × TauCeti.WithMetric gM ↦
            p.2.ofWithMetric + Multiplicative.toAdd p.1 • e2Zero) := by
      ext ⟨g, x⟩ i
      exact congrArg (fun z : E2 ↦ z i) (hsmul g x)
    rw [heq]
    have hfst : Continuous (fun p : Multiplicative ℝ × TauCeti.WithMetric gM ↦
        Multiplicative.toAdd p.1) := continuous_fst
    have hsnd : Continuous (fun p : Multiplicative ℝ × TauCeti.WithMetric gM ↦ p.2.ofWithMetric) :=
      TauCeti.WithMetric.continuous_ofWithMetric.comp continuous_snd
    exact TauCeti.WithMetric.continuous_toWithMetric.comp
      (hsnd.add (hfst.smul continuous_const))⟩
  rw [properSMul_iff_continuousSMul_ultrafilter_tendsto_t2]
  refine ⟨hcont, fun 𝒰 x₁ x₂ h ↦ ?_⟩
  let ρ : TauCeti.WithMetric gM × TauCeti.WithMetric gM → Multiplicative ℝ :=
    fun p ↦ Multiplicative.ofAdd ((p.1.ofWithMetric - p.2.ofWithMetric) 0)
  have hρ_cont : Continuous ρ := by
    have hc1 : Continuous
        (fun p : TauCeti.WithMetric gM × TauCeti.WithMetric gM ↦ p.1.ofWithMetric) :=
      TauCeti.WithMetric.continuous_ofWithMetric.comp continuous_fst
    have hc2 : Continuous
        (fun p : TauCeti.WithMetric gM × TauCeti.WithMetric gM ↦ p.2.ofWithMetric) :=
      TauCeti.WithMetric.continuous_ofWithMetric.comp continuous_snd
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (hc1.sub hc2)
  refine ⟨ρ (x₁, x₂), ?_⟩
  have hcomp : ρ ∘ (fun gx : Multiplicative ℝ × TauCeti.WithMetric gM ↦
      (gx.1 • gx.2, gx.2)) = Prod.fst := by
    ext ⟨g, x⟩
    simp [ρ, hsmul]
  have ht := (hρ_cont.continuousAt.tendsto).comp h
  rwa [Function.comp_def, show (fun gx : Multiplicative ℝ × TauCeti.WithMetric gM ↦
      ρ (gx.1 • gx.2, gx.2)) = Prod.fst from hcomp] at ht

private lemma mfderiv_horizTrans_smul
    (hsmul : ∀ (g : Multiplicative ℝ) (x : TauCeti.WithMetric gM),
      (g • x).ofWithMetric = x.ofWithMetric + Multiplicative.toAdd g • e2Zero)
    (g : Multiplicative ℝ) (x : TauCeti.WithMetric gM) :
    mfderiv I2 I2 (fun y : TauCeti.WithMetric gM ↦ g • y) x =
      (ContinuousLinearMap.id ℝ E2 : TangentSpace I2 x →L[ℝ] TangentSpace I2 (g • x)) := by
  have hcomp : (fun y : TauCeti.WithMetric gM ↦ g • y) =
      TauCeti.WithMetric.toWithMetric gM ∘ (fun z : E2 ↦ z + Multiplicative.toAdd g • e2Zero) ∘
        TauCeti.WithMetric.ofWithMetric := by
    funext y
    exact TauCeti.WithMetric.ofWithMetric_injective (hsmul g y)
  have h1 : MDifferentiableAt I2 I2
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gM → E2) x :=
    (TauCeti.WithMetric.contMDiff_ofWithMetric (g := gM) (n := ∞) x
      ).mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have h2 : MDifferentiableAt I2 I2 (fun z : E2 ↦ z + Multiplicative.toAdd g • e2Zero)
      x.ofWithMetric :=
    (contDiff_id.add contDiff_const).contMDiff.mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have h3 : MDifferentiableAt I2 I2 (TauCeti.WithMetric.toWithMetric gM)
      (x.ofWithMetric + Multiplicative.toAdd g • e2Zero) :=
    (TauCeti.WithMetric.contMDiff_toWithMetric (g := gM) (n := ∞) _
      ).mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  rw [hcomp, mfderiv_comp x h3 (h2.comp x h1), mfderiv_comp x h2 h1,
    TauCeti.WithMetric.mfderiv_ofWithMetric, TauCeti.WithMetric.mfderiv_toWithMetric]
  have hadd : mfderiv I2 I2 (fun z : E2 ↦ z + Multiplicative.toAdd g • e2Zero) x.ofWithMetric =
      ContinuousLinearMap.id ℝ E2 := by
    rw [mfderiv_eq_fderiv]
    exact (hasFDerivAt_id x.ofWithMetric |>.add_const _).fderiv
  rw [hadd]
  ext v
  rfl

private lemma mfderiv_horizTrans_smul_apply
    (hsmul : ∀ (g : Multiplicative ℝ) (x : TauCeti.WithMetric gM),
      (g • x).ofWithMetric = x.ofWithMetric + Multiplicative.toAdd g • e2Zero)
    (g : Multiplicative ℝ) (x : TauCeti.WithMetric gM) (v : TangentSpace I2 x) :
    mfderiv I2 I2 (fun y : TauCeti.WithMetric gM ↦ g • y) x v =
      (tangentSpaceCastModel I2 (g • x)).symm (tangentSpaceCastModel I2 x v) :=
  DFunLike.congr_fun (mfderiv_horizTrans_smul gM hsmul g x) v

private lemma fundamentalVectorField_horizTrans
    (hsmul : ∀ (g : Multiplicative ℝ) (x : TauCeti.WithMetric gM),
      (g • x).ofWithMetric = x.ofWithMetric + Multiplicative.toAdd g • e2Zero)
    (ξ : GroupLieAlgebra 𝓘(ℝ) (Multiplicative ℝ)) (x : TauCeti.WithMetric gM) :
    fundamentalVectorField I2 ξ x =
      (tangentSpaceCastModel 𝓘(ℝ) (1 : Multiplicative ℝ) ξ) •
        (tangentSpaceCastModel I2 x).symm e2Zero := by
  rw [fundamentalVectorField_apply]
  have hcomp : (fun t : Multiplicative ℝ ↦ t • x) =
      TauCeti.WithMetric.toWithMetric gM ∘
        (fun t : Multiplicative ℝ ↦ x.ofWithMetric + Multiplicative.toAdd t • e2Zero) := by
    funext t
    exact TauCeti.WithMetric.ofWithMetric_injective (hsmul t x)
  have h1 : MDifferentiableAt 𝓘(ℝ) I2
      (fun t : Multiplicative ℝ ↦ x.ofWithMetric + Multiplicative.toAdd t • e2Zero)
      (1 : Multiplicative ℝ) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have h2 : MDifferentiableAt I2 I2 (TauCeti.WithMetric.toWithMetric gM)
      (x.ofWithMetric + Multiplicative.toAdd (1 : Multiplicative ℝ) • e2Zero) :=
    (TauCeti.WithMetric.contMDiff_toWithMetric (g := gM) (n := ∞) _
      ).mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  have hmf : mfderiv 𝓘(ℝ) I2 (fun t : Multiplicative ℝ ↦ t • x) (1 : Multiplicative ℝ) =
      (mfderiv I2 I2 (TauCeti.WithMetric.toWithMetric gM)
        (x.ofWithMetric + Multiplicative.toAdd (1 : Multiplicative ℝ) • e2Zero)).comp
        (mfderiv 𝓘(ℝ) I2
          (fun t : Multiplicative ℝ ↦ x.ofWithMetric + Multiplicative.toAdd t • e2Zero)
          (1 : Multiplicative ℝ)) := by
    rw [hcomp]
    exact mfderiv_comp (1 : Multiplicative ℝ) h2 h1
  rw [TauCeti.WithMetric.mfderiv_toWithMetric] at hmf
  have hcont : Continuous (fun t : Multiplicative ℝ ↦
      x.ofWithMetric + Multiplicative.toAdd t • e2Zero) := by
    have hfst : Continuous (fun t : Multiplicative ℝ ↦ Multiplicative.toAdd t) := continuous_id
    exact continuous_const.add (hfst.smul continuous_const)
  have hf : HasFDerivAt (fun r : ℝ ↦ x.ofWithMetric + r • e2Zero)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e2Zero) 0 := by
    convert (hasFDerivAt_const x.ofWithMetric (0 : ℝ)).add
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const e2Zero) using 1
    · rfl
    · rw [zero_add]; rfl
  have hmfat : HasMFDerivAt 𝓘(ℝ) I2
      (fun t : Multiplicative ℝ ↦ x.ofWithMetric + Multiplicative.toAdd t • e2Zero)
      (1 : Multiplicative ℝ)
      (ContinuousLinearMap.smulRight
        (tangentSpaceCastModel 𝓘(ℝ) (1 : Multiplicative ℝ)).toContinuousLinearMap
        ((tangentSpaceCastModel I2
          (x.ofWithMetric + Multiplicative.toAdd (1 : Multiplicative ℝ) • e2Zero)).symm e2Zero)) :=
    ⟨hcont.continuousAt, hf.hasFDerivWithinAt⟩
  rw [hmf, hmfat.mfderiv]
  rfl

end HorizontalTranslationHelpers

/-! ### 1. Curved Non-Compact Witness: `(1 + y²) dx² + dy²` under Translation -/

private def curvedShearMatrix (z : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 + (z 1) ^ 2 else 1

private lemma curvedShearMatrix_smooth (i j : Fin 2) :
    ContDiff ℝ ∞ (fun z : E2 ↦ curvedShearMatrix z i j) := by
  fin_cases i <;> fin_cases j <;> simp only [curvedShearMatrix, Matrix.diagonal_apply]
  · exact contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

private lemma curvedShearMatrix_posDef (z : E2) : (curvedShearMatrix z).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> positivity

/-- The smooth Riemannian metric `(1 + y²) dx² + dy²` on `ℝ²`, which is non-flat and invariant
under translation along the first coordinate. -/
def curvedShearMetric :
    Bundle.ContMDiffRiemannianMetric I2 ∞ E2 (fun x : E2 ↦ TangentSpace I2 x) :=
  matrixRiemannianMetric curvedShearMatrix curvedShearMatrix_smooth curvedShearMatrix_posDef

/-- Coordinate inner-product formula for `curvedShearMetric`. -/
@[simp, grind =]
theorem curvedShearMetric_inner (x : E2) (v w : TangentSpace I2 x) :
    curvedShearMetric.inner x v w =
      (1 + (x 1) ^ 2) * (NormedSpace.fromTangentSpace x v 0) *
        (NormedSpace.fromTangentSpace x w 0) +
      (NormedSpace.fromTangentSpace x v 1) * (NormedSpace.fromTangentSpace x w 1) := by
  simp [curvedShearMetric, matrixRiemannianMetric_inner, Fin.sum_univ_two, curvedShearMatrix]

/-- The curved two-dimensional manifold `(ℝ², (1 + y²) dx² + dy²)`. -/
abbrev CurvedShearPlane : Type := TauCeti.WithMetric curvedShearMetric

instance instMulActionMultiplicativeCurvedShearPlane :
    MulAction (Multiplicative ℝ) CurvedShearPlane where
  smul g x := TauCeti.WithMetric.toWithMetric curvedShearMetric
    (x.ofWithMetric + Multiplicative.toAdd g • e2Zero)
  one_smul x := congrArg (TauCeti.WithMetric.toWithMetric curvedShearMetric) (by simp)
  mul_smul g h x := by exact horizTrans_mul_smul_eq curvedShearMetric g h x

/-- Underlying coordinate formula for horizontal translation on `CurvedShearPlane`. -/
@[simp, grind =]
theorem ofWithMetric_smul_curvedShearPlane (g : Multiplicative ℝ) (x : CurvedShearPlane) :
    (g • x).ofWithMetric = x.ofWithMetric + Multiplicative.toAdd g • e2Zero :=
  rfl

instance instContMDiffSMulMultiplicativeCurvedShearPlane :
    ContMDiffSMul 𝓘(ℝ) I2 ∞ (Multiplicative ℝ) CurvedShearPlane :=
  horizTrans_contMDiffSMul curvedShearMetric ofWithMetric_smul_curvedShearPlane

instance instIsCancelSMulMultiplicativeCurvedShearPlane :
    IsCancelSMul (Multiplicative ℝ) CurvedShearPlane :=
  horizTrans_isCancelSMul curvedShearMetric ofWithMetric_smul_curvedShearPlane

instance instProperSMulMultiplicativeCurvedShearPlane :
    ProperSMul (Multiplicative ℝ) CurvedShearPlane :=
  horizTrans_properSMul curvedShearMetric ofWithMetric_smul_curvedShearPlane

/-- The curved metric `(1 + y²) dx² + dy²` is `(Multiplicative ℝ)`-invariant. -/
theorem isInvariantRiemannianMetric_curvedShearPlane :
    IsInvariantRiemannianMetric I2 (Multiplicative ℝ) CurvedShearPlane := by
  rw [isInvariantRiemannianMetric_def]
  intro g x u v
  rw [withMetric_inner_cast curvedShearMetric (g • x),
    withMetric_inner_cast curvedShearMetric x,
    mfderiv_horizTrans_smul_apply curvedShearMetric ofWithMetric_smul_curvedShearPlane g x u,
    mfderiv_horizTrans_smul_apply curvedShearMetric ofWithMetric_smul_curvedShearPlane g x v,
    curvedShearMetric_inner, curvedShearMetric_inner]
  simp only [ContinuousLinearEquiv.apply_symm_apply, ofWithMetric_smul_curvedShearPlane,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2Zero_apply_one, mul_zero, add_zero]

/-- The curved witness metric is genuinely non-constant across transverse slices. -/
theorem curvedShearPlane_nonconstant_metric (u₁ : TangentSpace I2 e2One)
    (u₀ : TangentSpace I2 (0 : E2))
    (hu₁ : NormedSpace.fromTangentSpace e2One u₁ = e2Zero)
    (hu₀ : NormedSpace.fromTangentSpace (0 : E2) u₀ = e2Zero) :
    curvedShearMetric.inner e2One u₁ u₁ = 2 ∧
    curvedShearMetric.inner (0 : E2) u₀ u₀ = 1 := by
  simp only [curvedShearMetric_inner, hu₁, hu₀]
  norm_num

/-- The quotient manifold of `CurvedShearPlane` by `Multiplicative ℝ` has model dimension `1`. -/
theorem finrank_quotientModel_curvedShearPlane :
    Module.finrank ℝ (QuotientModel ℝ E2) = 1 := by
  rw [Module.finrank_fin_fun]
  norm_num [E2]

instance instChartedSpaceCurvedShearQuotient :
    ChartedSpace (QuotientModel ℝ E2)
      (MulAction.orbitRel.Quotient (Multiplicative ℝ) CurvedShearPlane) :=
  freeProperQuotientChartedSpace 𝓘(ℝ) (Multiplicative ℝ) I2 CurvedShearPlane

/-- The quotient `(Multiplicative ℝ) \ CurvedShearPlane` is a smooth `1`-manifold. -/
instance isManifold_curvedShearQuotient :
    IsManifold (𝓘(ℝ, QuotientModel ℝ E2)) ∞
      (MulAction.orbitRel.Quotient (Multiplicative ℝ) CurvedShearPlane) :=
  isManifold_freeProperQuotient 𝓘(ℝ) (Multiplicative ℝ) I2 CurvedShearPlane

instance instIsManifoldOneCurvedShearQuotient :
    IsManifold (𝓘(ℝ, QuotientModel ℝ E2)) 1
      (MulAction.orbitRel.Quotient (Multiplicative ℝ) CurvedShearPlane) :=
  IsManifold.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)

/-- The orbit projection `CurvedShearPlane → (Multiplicative ℝ) \ CurvedShearPlane` is a smooth
Riemannian submersion for the descended quotient metric. -/
theorem isRiemannianSubmersion_curvedShearQuotient :
    let _ : RiemannianBundle
        (fun q : MulAction.orbitRel.Quotient (Multiplicative ℝ) CurvedShearPlane ↦
          TangentSpace (𝓘(ℝ, QuotientModel ℝ E2)) q) :=
      ⟨(quotientRiemannianMetric 𝓘(ℝ) (Multiplicative ℝ) I2 ∞ le_rfl
        (isSubmersion_quotientMk_freeProper 𝓘(ℝ) (Multiplicative ℝ) I2 CurvedShearPlane)
        isInvariantRiemannianMetric_curvedShearPlane).toRiemannianMetric⟩
    TauCeti.IsRiemannianSubmersion I2 (𝓘(ℝ, QuotientModel ℝ E2))
      (Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) CurvedShearPlane)) :=
  isRiemannianSubmersion_quotientMk 𝓘(ℝ) (Multiplicative ℝ) I2 ∞ le_rfl
    (isSubmersion_quotientMk_freeProper 𝓘(ℝ) (Multiplicative ℝ) I2 CurvedShearPlane)
    isInvariantRiemannianMetric_curvedShearPlane

/-- The Riemannian gradient of the invariant coordinate function `(x, y) ↦ y²` on
`CurvedShearPlane` is horizontal everywhere. -/
theorem mgradient_curvedShear_invariant_mem_horizontal (x : CurvedShearPlane) :
    Manifold.mgradient I2 (fun z : CurvedShearPlane ↦ (z.ofWithMetric 1) ^ 2) x ∈
      ((InfinitesimalAction.fundamental 𝓘(ℝ) (Multiplicative ℝ) I2
        CurvedShearPlane).orbitTangent x)ᗮ := by
  refine (mgradient_invariant_mem_horizontal 𝓘(ℝ) (Multiplicative ℝ) I2 ∞ le_rfl
    (isSubmersion_quotientMk_freeProper 𝓘(ℝ) (Multiplicative ℝ) I2 CurvedShearPlane)
    isInvariantRiemannianMetric_curvedShearPlane (fun a z ↦ ?_) ?_).2
  · simp
  · have hf : ContMDiff I2 𝓘(ℝ) ∞ (fun z : CurvedShearPlane ↦ (z.ofWithMetric 1) ^ 2) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2).contMDiff).comp
        (TauCeti.WithMetric.contMDiff_ofWithMetric (g := curvedShearMetric) (n := ∞))
    exact (hf x).mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)

/-! ### 2. Sharpness Witness for Freeness: `ℝˣ` Acting on `ℝ²` -/

/-- Scalar multiplication of `ℝˣ` on `ℝ²` is a smooth Lie group action that fails freeness
(`IsCancelSMul`) because every unit fixes the origin. -/
theorem not_isCancelSMul_units_real_euclideanTwo : ¬ IsCancelSMul ℝˣ E2 := by
  intro h
  have hfix : (-1 : ℝˣ) • (0 : E2) = (1 : ℝˣ) • (0 : E2) := by simp
  have heq : (-1 : ℝˣ) = (1 : ℝˣ) := h.right_cancel' (-1) 1 0 hfix
  have hval := congrArg Units.val heq
  norm_num at hval

/-- At the origin, the orbit tangent space of `ℝˣ` acting on `ℝ²` collapses to `⊥` (dimension `0`
rather than `dim ℝ = 1`), showing that `IsCancelSMul` is essential for constant-rank orbit tangent
spaces. -/
theorem orbitTangent_units_real_euclideanTwo_zero :
    (InfinitesimalAction.fundamental 𝓘(ℝ) ℝˣ I2 E2).orbitTangent (0 : E2) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨ξ, rfl⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ _).1 hv
  rw [InfinitesimalAction.fundamental_apply, fundamentalVectorField_apply]
  have hconst : (fun g : ℝˣ ↦ g • (0 : E2)) = fun _ ↦ (0 : E2) := by
    ext g; simp
  rw [hconst, mfderiv_const]
  rfl

/-! ### 3. Sharpness Witness for `G`-Invariance: `dx² + (1 + x²) dy²` under Translation -/

private def nonInvariantShearMatrix (z : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else 1 + (z 0) ^ 2

private lemma nonInvariantShearMatrix_smooth (i j : Fin 2) :
    ContDiff ℝ ∞ (fun z : E2 ↦ nonInvariantShearMatrix z i j) := by
  fin_cases i <;> fin_cases j <;> simp only [nonInvariantShearMatrix, Matrix.diagonal_apply]
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2)

private lemma nonInvariantShearMatrix_posDef (z : E2) : (nonInvariantShearMatrix z).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> positivity

/-- The non-invariant smooth Riemannian metric `dx² + (1 + x²) dy²` on `ℝ²`. -/
def nonInvariantShearMetric :
    Bundle.ContMDiffRiemannianMetric I2 ∞ E2 (fun x : E2 ↦ TangentSpace I2 x) :=
  matrixRiemannianMetric nonInvariantShearMatrix nonInvariantShearMatrix_smooth
    nonInvariantShearMatrix_posDef

/-- Coordinate inner-product formula for `nonInvariantShearMetric`. -/
@[simp, grind =]
theorem nonInvariantShearMetric_inner (x : E2) (v w : TangentSpace I2 x) :
    nonInvariantShearMetric.inner x v w =
      (NormedSpace.fromTangentSpace x v 0) * (NormedSpace.fromTangentSpace x w 0) +
      (1 + (x 0) ^ 2) * (NormedSpace.fromTangentSpace x v 1) *
        (NormedSpace.fromTangentSpace x w 1) := by
  simp [nonInvariantShearMetric, matrixRiemannianMetric_inner, Fin.sum_univ_two,
    nonInvariantShearMatrix]

/-- The Riemannian manifold `(ℝ², dx² + (1 + x²) dy²)` with free proper `Multiplicative ℝ`
translation action. -/
abbrev NonInvariantShearPlane : Type := TauCeti.WithMetric nonInvariantShearMetric

instance instMulActionMultiplicativeNonInvariantShearPlane :
    MulAction (Multiplicative ℝ) NonInvariantShearPlane where
  smul g x := TauCeti.WithMetric.toWithMetric nonInvariantShearMetric
    (x.ofWithMetric + Multiplicative.toAdd g • e2Zero)
  one_smul x := congrArg (TauCeti.WithMetric.toWithMetric nonInvariantShearMetric) (by simp)
  mul_smul g h x := by exact horizTrans_mul_smul_eq nonInvariantShearMetric g h x

/-- Underlying coordinate formula for horizontal translation on `NonInvariantShearPlane`. -/
@[simp, grind =]
theorem ofWithMetric_smul_nonInvariantShearPlane (g : Multiplicative ℝ)
    (x : NonInvariantShearPlane) :
    (g • x).ofWithMetric = x.ofWithMetric + Multiplicative.toAdd g • e2Zero :=
  rfl

instance instContMDiffSMulMultiplicativeNonInvariantShearPlane :
    ContMDiffSMul 𝓘(ℝ) I2 ∞ (Multiplicative ℝ) NonInvariantShearPlane :=
  horizTrans_contMDiffSMul nonInvariantShearMetric ofWithMetric_smul_nonInvariantShearPlane

instance instIsCancelSMulMultiplicativeNonInvariantShearPlane :
    IsCancelSMul (Multiplicative ℝ) NonInvariantShearPlane :=
  horizTrans_isCancelSMul nonInvariantShearMetric ofWithMetric_smul_nonInvariantShearPlane

instance instProperSMulMultiplicativeNonInvariantShearPlane :
    ProperSMul (Multiplicative ℝ) NonInvariantShearPlane :=
  horizTrans_properSMul nonInvariantShearMetric ofWithMetric_smul_nonInvariantShearPlane

/-- The metric `dx² + (1 + x²) dy²` is not `(Multiplicative ℝ)`-invariant. -/
theorem not_isInvariantRiemannianMetric_nonInvariantShearPlane :
    ¬ IsInvariantRiemannianMetric I2 (Multiplicative ℝ) NonInvariantShearPlane := by
  intro hinv
  rw [isInvariantRiemannianMetric_def] at hinv
  let g : Multiplicative ℝ := Multiplicative.ofAdd 1
  let x₀ : NonInvariantShearPlane := TauCeti.WithMetric.toWithMetric nonInvariantShearMetric 0
  let v₀ : TangentSpace I2 x₀ := (tangentSpaceCastModel I2 x₀).symm e2One
  have h := hinv g x₀ v₀ v₀
  rw [withMetric_inner_cast nonInvariantShearMetric (g • x₀),
    withMetric_inner_cast nonInvariantShearMetric x₀,
    mfderiv_horizTrans_smul_apply nonInvariantShearMetric
      ofWithMetric_smul_nonInvariantShearPlane g x₀ v₀,
    nonInvariantShearMetric_inner, nonInvariantShearMetric_inner] at h
  simp only [x₀, g, v₀, ofWithMetric_smul_nonInvariantShearPlane, toAdd_ofAdd, one_smul, zero_add,
    ContinuousLinearEquiv.apply_symm_apply, e2One_apply_zero, zero_mul, e2Zero_apply_zero, one_pow,
    e2One_apply_one, mul_one, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at h
  norm_num at h

instance instChartedSpaceNonInvariantShearQuotient :
    ChartedSpace (QuotientModel ℝ E2)
      (MulAction.orbitRel.Quotient (Multiplicative ℝ) NonInvariantShearPlane) :=
  freeProperQuotientChartedSpace 𝓘(ℝ) (Multiplicative ℝ) I2 NonInvariantShearPlane

instance instIsManifoldNonInvariantShearQuotient :
    IsManifold (𝓘(ℝ, QuotientModel ℝ E2)) ∞
      (MulAction.orbitRel.Quotient (Multiplicative ℝ) NonInvariantShearPlane) :=
  isManifold_freeProperQuotient 𝓘(ℝ) (Multiplicative ℝ) I2 NonInvariantShearPlane

instance instIsManifoldOneNonInvariantShearQuotient :
    IsManifold (𝓘(ℝ, QuotientModel ℝ E2)) 1
      (MulAction.orbitRel.Quotient (Multiplicative ℝ) NonInvariantShearPlane) :=
  IsManifold.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)

private lemma ker_mfderiv_nonInvariantShearQuotient (x : NonInvariantShearPlane) :
    (mfderiv I2 (𝓘(ℝ, QuotientModel ℝ E2))
      (Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) NonInvariantShearPlane)) x).ker =
      Submodule.span ℝ ({(tangentSpaceCastModel I2 x).symm e2Zero} : Set (TangentSpace I2 x)) := by
  rw [ker_mfderiv_quotientMk_freeProper 𝓘(ℝ) (Multiplicative ℝ) I2 x]
  ext w
  rw [InfinitesimalAction.mem_orbitTangent_iff, Submodule.mem_span_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨ξ, rfl⟩
    rw [InfinitesimalAction.fundamental_apply]
    exact ⟨tangentSpaceCastModel 𝓘(ℝ) (1 : Multiplicative ℝ) ξ,
      (fundamentalVectorField_horizTrans nonInvariantShearMetric
        ofWithMetric_smul_nonInvariantShearPlane ξ x).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(tangentSpaceCastModel 𝓘(ℝ) (1 : Multiplicative ℝ)).symm a, by
      rw [InfinitesimalAction.fundamental_apply,
        fundamentalVectorField_horizTrans nonInvariantShearMetric
          ofWithMetric_smul_nonInvariantShearPlane]; rfl⟩

/-- When `G`-invariance fails, no Riemannian metric on the smooth quotient `(Multiplicative ℝ) \
NonInvariantShearPlane` can make the orbit projection `π` a Riemannian submersion. -/
theorem not_exists_riemannianSubmersion_nonInvariantShearPlane :
    ¬ ∃ (_ : RiemannianBundle
          (fun q : MulAction.orbitRel.Quotient (Multiplicative ℝ) NonInvariantShearPlane ↦
            TangentSpace (𝓘(ℝ, QuotientModel ℝ E2)) q)),
        TauCeti.IsRiemannianSubmersion I2 (𝓘(ℝ, QuotientModel ℝ E2))
          (Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) NonInvariantShearPlane)) := by
  rintro ⟨r, hr⟩
  let _ : RiemannianBundle
      (fun q : MulAction.orbitRel.Quotient (Multiplicative ℝ) NonInvariantShearPlane ↦
        TangentSpace (𝓘(ℝ, QuotientModel ℝ E2)) q) := r
  let g : Multiplicative ℝ := Multiplicative.ofAdd 1
  let x₀ : NonInvariantShearPlane := TauCeti.WithMetric.toWithMetric nonInvariantShearMetric 0
  let x₁ : NonInvariantShearPlane := g • x₀
  let te0 (x : NonInvariantShearPlane) : TangentSpace I2 x :=
    (tangentSpaceCastModel I2 x).symm e2Zero
  let te1 (x : NonInvariantShearPlane) : TangentSpace I2 x :=
    (tangentSpaceCastModel I2 x).symm e2One
  -- Step 1: Verify `te1 x` is horizontal and evaluate `‖te1 x₀‖² = 1`, `‖te1 x₁‖² = 2`.
  have hinner_e0_e1 (x : NonInvariantShearPlane) : inner ℝ (te0 x) (te1 x) = 0 := by
    rw [withMetric_inner_cast nonInvariantShearMetric x, nonInvariantShearMetric_inner]
    simp [te0, te1]
  have hu_orth (x : NonInvariantShearPlane) :
      te1 x ∈ (mfderiv I2 (𝓘(ℝ, QuotientModel ℝ E2))
        (Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) NonInvariantShearPlane)) x).kerᗮ := by
    rw [ker_mfderiv_nonInvariantShearQuotient x]
    intro w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [real_inner_smul_left, hinner_e0_e1 x, mul_zero]
  have hnorm0 : ‖te1 x₀‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), withMetric_inner_cast nonInvariantShearMetric x₀,
      nonInvariantShearMetric_inner]
    simp [te1, x₀]
  have hnorm1 : ‖te1 x₁‖ ^ 2 = 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), withMetric_inner_cast nonInvariantShearMetric x₁,
      nonInvariantShearMetric_inner]
    simp [te1, x₁, g, x₀]
    norm_num
  -- Step 2: Differentiate `π ∘ (g • ·) = π` at `x₀` to compare `dπ_{x₁}(te1 x₁) = dπ_{x₀}(te1 x₀)`.
  have hd_eq : (mfderiv I2 (𝓘(ℝ, QuotientModel ℝ E2))
        (Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) NonInvariantShearPlane)) x₁
        (te1 x₁) : QuotientModel ℝ E2) =
      (mfderiv I2 (𝓘(ℝ, QuotientModel ℝ E2))
        (Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) NonInvariantShearPlane)) x₀
        (te1 x₀) : QuotientModel ℝ E2) := by
    have hπ : MDifferentiableAt I2 (𝓘(ℝ, QuotientModel ℝ E2))
        (Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) NonInvariantShearPlane)) x₁ :=
      (hr.isSubmersion.contMDiff.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0))
    have hg_diff : MDifferentiableAt I2 I2 (fun y : NonInvariantShearPlane ↦ g • y) x₀ :=
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ)) (I' := I2) (n := ∞) g).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hcomp : Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) NonInvariantShearPlane) ∘
        (fun y : NonInvariantShearPlane ↦ g • y) =
        Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) NonInvariantShearPlane) :=
      funext fun y ↦ Quotient.sound (⟨g, rfl⟩ :
        (MulAction.orbitRel (Multiplicative ℝ) NonInvariantShearPlane).r (g • y) y)
    have hchain := DFunLike.congr_fun (mfderiv_comp x₀ hπ hg_diff) (te1 x₀)
    have hchain' : mfderiv I2 (𝓘(ℝ, QuotientModel ℝ E2))
        (Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) NonInvariantShearPlane) ∘
          (fun y : NonInvariantShearPlane ↦ g • y)) x₀ (te1 x₀) =
        mfderiv I2 (𝓘(ℝ, QuotientModel ℝ E2))
          (Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) NonInvariantShearPlane)) x₁
          (mfderiv I2 I2 (fun y : NonInvariantShearPlane ↦ g • y) x₀ (te1 x₀)) := hchain
    rw [hcomp, mfderiv_horizTrans_smul_apply nonInvariantShearMetric
      ofWithMetric_smul_nonInvariantShearPlane g x₀ (te1 x₀)] at hchain'
    exact hchain'.symm
  -- Step 3: Compare the projected quotient norms in `T_{π(x₀)} (M / G)` to obtain `1 = 2`.
  have hr0 := congrArg (· ^ 2) (hr.norm_mfderiv x₀ (te1 x₀) (hu_orth x₀))
  have hr1 := congrArg (· ^ 2) (hr.norm_mfderiv x₁ (te1 x₁) (hu_orth x₁))
  have hq : Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) NonInvariantShearPlane) x₁ =
      Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) NonInvariantShearPlane) x₀ :=
    Quotient.sound (⟨g, rfl⟩ :
      (MulAction.orbitRel (Multiplicative ℝ) NonInvariantShearPlane).r x₁ x₀)
  have hnorm_q : ‖mfderiv I2 (𝓘(ℝ, QuotientModel ℝ E2))
      (Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) NonInvariantShearPlane)) x₁
      (te1 x₁)‖ ^ 2 =
      ‖mfderiv I2 (𝓘(ℝ, QuotientModel ℝ E2))
        (Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) NonInvariantShearPlane)) x₀
        (te1 x₀)‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℝ)]
    have hinner_eq : ∀ {q₁ q₀ : MulAction.orbitRel.Quotient (Multiplicative ℝ)
        NonInvariantShearPlane} (hq : q₁ = q₀) (v₁ : TangentSpace (𝓘(ℝ, QuotientModel ℝ E2)) q₁)
        (v₀ : TangentSpace (𝓘(ℝ, QuotientModel ℝ E2)) q₀),
        (v₁ : QuotientModel ℝ E2) = (v₀ : QuotientModel ℝ E2) →
        inner ℝ v₁ v₁ = inner ℝ v₀ v₀ := by
      rintro q₁ q₀ rfl v₁ v₀ hv
      have : v₁ = v₀ := hv
      rw [this]
    exact hinner_eq hq _ _ hd_eq
  linarith [hnorm0, hnorm1, hr0, hr1, hnorm_q]

end PaperLib.Geometry.Riemannian
