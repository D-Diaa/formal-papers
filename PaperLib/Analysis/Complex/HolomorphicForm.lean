module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.PiecewisePath

import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Holomorphic One-Forms and Iterated Path Integrals on Complex Manifolds

Global holomorphic `1`-forms on complex manifolds modeled on complex normed spaces, exterior
differentials, holomorphic pullbacks, closedness and wedge-zero integrability conditions (with
automatic satisfaction on curves and pullbacks from curves, plus non-vacuity counterexamples on
`ℂ × ℂ`), concrete logarithmic `1`-forms on punctured planes `ℂ \ Σ`, curve pullbacks along
piecewise-`C¹` paths, iterated path integrals on lists and tensor powers, pullback naturality, and
Chen's path-concatenation formulas.

## Main declarations

* `Complex.HolomorphicOneForm`, `Complex.HolomorphicOneForm.d`,
  `Complex.HolomorphicOneForm.pullback`, `Complex.HolomorphicOneForm.smulFun`
* `Complex.IsClosedForm`, `Complex.WedgeZero`,
  `Complex.isClosedForm_of_finrank_le_one`, `Complex.wedgeZero_of_finrank_le_one`,
  `Complex.isClosedForm_pullback_of_finrank_le_one`,
  `Complex.wedgeZero_pullback_of_finrank_le_one`
* `Complex.dzForm`, `Complex.zdzForm`, `Complex.ofHolomorphicOnOpens`,
  `Complex.puncturedSingletonOpens`, `Complex.puncturedPlaneOpens`,
  `Complex.dlogOneForm`, `Complex.dlogOnPuncturedPlane`
* `Complex.pathPullback`, `Complex.pathConcat`, `Complex.pathReverse`,
  `Complex.iteratedIntegralList`, `Complex.iteratedIntegralTensor`,
  `Complex.iteratedIntegralPath`
* `Complex.iteratedIntegralList_pullback`, `Complex.iteratedIntegralList_chen_concat`,
  `Complex.iteratedIntegralList_subinterval_chen`
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff DirectSum Interval Manifold TensorProduct

noncomputable section

namespace Complex

section ChartExpr
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]

/-- Chart expression of `f y : TangentSpace 𝓘(ℂ, E) y →L[ℂ] ℂ` at `y₀ : Y`. -/
def HolomorphicOneForm.chartExpr (f : (y : Y) → TangentSpace 𝓘(ℂ, E) y →L[ℂ] ℂ)
    (y₀ : Y) (z : E) : E →L[ℂ] ℂ :=
  ((f ((extChartAt 𝓘(ℂ, E) y₀).symm z)).comp
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) y₀).symm z)).comp
    ((tangentSpaceCastModel 𝓘(ℂ, E) z).symm : E →L[ℂ] TangentSpace 𝓘(ℂ, E) z)

@[simp, grind =] theorem HolomorphicOneForm.chartExpr_apply
    (f : (y : Y) → TangentSpace 𝓘(ℂ, E) y →L[ℂ] ℂ) (y₀ : Y) (z v : E) :
    HolomorphicOneForm.chartExpr f y₀ z v = f ((extChartAt 𝓘(ℂ, E) y₀).symm z)
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) y₀).symm z
        ((tangentSpaceCastModel 𝓘(ℂ, E) z).symm v)) := rfl
end ChartExpr

/-- A global holomorphic `1`-form on a complex manifold `Y` modeled on `E`. -/
structure HolomorphicOneForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : Type*) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y] where
  /-- The underlying `ℂ`-linear functional on each tangent fiber. -/
  toFun : (y : Y) → TangentSpace 𝓘(ℂ, E) y →L[ℂ] ℂ
  /-- Analyticity of the chart expression on every preferred extended chart target. -/
  contDiffOn_chartExpr : ∀ y₀ : Y, ContDiffOn ℂ ω
    (HolomorphicOneForm.chartExpr toFun y₀) (extChartAt 𝓘(ℂ, E) y₀).target

section OneForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]

namespace HolomorphicOneForm

instance : DFunLike (HolomorphicOneForm E Y) Y (fun y ↦ TangentSpace 𝓘(ℂ, E) y →L[ℂ] ℂ) where
  coe := HolomorphicOneForm.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {η₁ η₂ : HolomorphicOneForm E Y} (h : ∀ y, η₁ y = η₂ y) :
    η₁ = η₂ := DFunLike.ext η₁ η₂ h

/-- Chart expression of `η` in the extended chart centered at `y₀`. -/
abbrev inChartAt (η : HolomorphicOneForm E Y) (y₀ : Y) : E → E →L[ℂ] ℂ := chartExpr η.toFun y₀

instance : Zero (HolomorphicOneForm E Y) :=
  ⟨⟨0, fun y₀ ↦ (show chartExpr (E := E) (Y := Y) 0 y₀ = 0 by ext _ _; rfl) ▸ contDiffOn_const⟩⟩

instance : Inhabited (HolomorphicOneForm E Y) := ⟨0⟩

instance : Add (HolomorphicOneForm E Y) :=
  ⟨fun η₁ η₂ ↦ ⟨η₁.toFun + η₂.toFun, fun y₀ ↦
    (show chartExpr (η₁.toFun + η₂.toFun) y₀ = η₁.inChartAt y₀ + η₂.inChartAt y₀ by
      ext _ _; rfl) ▸ (η₁.contDiffOn_chartExpr y₀).add (η₂.contDiffOn_chartExpr y₀)⟩⟩

instance : Neg (HolomorphicOneForm E Y) :=
  ⟨fun η ↦ ⟨-η.toFun, fun y₀ ↦ (show chartExpr (-η.toFun) y₀ = -η.inChartAt y₀ by
    ext _ _; rfl) ▸ (η.contDiffOn_chartExpr y₀).neg⟩⟩

instance : Sub (HolomorphicOneForm E Y) :=
  ⟨fun η₁ η₂ ↦ ⟨η₁.toFun - η₂.toFun, fun y₀ ↦
    (show chartExpr (η₁.toFun - η₂.toFun) y₀ = η₁.inChartAt y₀ - η₂.inChartAt y₀ by
      ext _ _; rfl) ▸ (η₁.contDiffOn_chartExpr y₀).sub (η₂.contDiffOn_chartExpr y₀)⟩⟩

instance : SMul ℂ (HolomorphicOneForm E Y) :=
  ⟨fun c η ↦ ⟨c • η.toFun, fun y₀ ↦ (show chartExpr (c • η.toFun) y₀ = c • η.inChartAt y₀ by
    ext _ _; rfl) ▸ (η.contDiffOn_chartExpr y₀).const_smul c⟩⟩

@[simp, grind =] theorem zero_apply (y : Y) : (0 : HolomorphicOneForm E Y) y = 0 := rfl

@[simp, grind =] theorem add_apply (η₁ η₂ : HolomorphicOneForm E Y) (y : Y) :
    (η₁ + η₂) y = η₁ y + η₂ y := rfl

@[simp, grind =] theorem neg_apply (η : HolomorphicOneForm E Y) (y : Y) : (-η) y = -η y := rfl

@[simp, grind =] theorem sub_apply (η₁ η₂ : HolomorphicOneForm E Y) (y : Y) :
    (η₁ - η₂) y = η₁ y - η₂ y := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (η : HolomorphicOneForm E Y) (y : Y) :
    (c • η) y = c • η y := rfl

instance : AddCommGroup (HolomorphicOneForm E Y) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  neg_add_cancel _ := by ext; simp
  add_comm _ _ := by ext; simp [add_comm]
  sub_eq_add_neg _ _ := by ext; simp [sub_eq_add_neg]
  nsmul := nsmulRec; zsmul := zsmulRec

instance : Module ℂ (HolomorphicOneForm E Y) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [smul_add]
  add_smul _ _ _ := by ext; simp [add_smul]
  zero_smul _ := by ext; simp

private lemma d_chartExpr_eqOn {f : Y → ℂ} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f) (y₀ : Y) :
    EqOn (chartExpr (fun y ↦ ((tangentSpaceCastModel 𝓘(ℂ, ℂ)
      (f y)).toContinuousLinearMap).comp (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f y)) y₀)
      (fderiv ℂ (f ∘ (extChartAt 𝓘(ℂ, E) y₀).symm)) (extChartAt 𝓘(ℂ, E) y₀).target := by
  intro z hz; let e := extChartAt 𝓘(ℂ, E) y₀
  have hmd := ((contMDiffOn_extChartAt_symm y₀).mdifferentiableOn WithTop.top_ne_zero z
    hz).mdifferentiableAt ((isOpen_extChartAt_target y₀).mem_nhds hz)
  ext v; change tangentSpaceCastModel 𝓘(ℂ, ℂ) (f (e.symm z)) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f
    (e.symm z) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z ((tangentSpaceCastModel 𝓘(ℂ, E) z).symm v))) = _
  rw [← ContinuousLinearMap.comp_apply,
    ← mfderiv_comp z ((hf (e.symm z)).mdifferentiableAt (by simp)) hmd, mfderiv_eq_fderiv]; rfl

/-- Exterior differential `df` of a complex-analytic function `f : Y → ℂ`. -/
def d {f : Y → ℂ} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f) : HolomorphicOneForm E Y where
  toFun y := ((tangentSpaceCastModel 𝓘(ℂ, ℂ) (f y)).toContinuousLinearMap).comp
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f y)
  contDiffOn_chartExpr y₀ := by
    let e := extChartAt 𝓘(ℂ, E) y₀
    have hcomp : ContDiffOn ℂ ω (f ∘ e.symm) e.target := by
      simpa [e, contMDiffOn_iff_contDiffOn] using
        hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm y₀)
    have ht := isOpen_extChartAt_target (I := 𝓘(ℂ, E)) y₀
    exact ((hcomp.fderivWithin ht.uniqueDiffOn (m := ω) (n := ω) (by simp)).congr
      fun z hz ↦ (fderivWithin_of_isOpen ht hz).symm).congr (d_chartExpr_eqOn hf y₀)

@[simp, grind =] theorem d_apply {f : Y → ℂ} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f) (y : Y)
    (v : TangentSpace 𝓘(ℂ, E) y) : d hf y v =
      tangentSpaceCastModel 𝓘(ℂ, ℂ) (f y) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f y v) := rfl

private lemma pullback_chartExpr_helper {F Z : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ω Z]
    {φ : Y → Z} (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω φ) (η : HolomorphicOneForm F Z)
    (y₀ : Y) {z₀ : E} (hz₀ : z₀ ∈ (extChartAt 𝓘(ℂ, E) y₀).target) :
    let eY := extChartAt 𝓘(ℂ, E) y₀; let x₀ := eY.symm z₀
    let eZ := extChartAt 𝓘(ℂ, F) (φ x₀); let s := eY.target ∩ (φ ∘ eY.symm) ⁻¹' eZ.source
    IsOpen s ∧ z₀ ∈ s ∧ ContDiffOn ℂ ω (eZ ∘ φ ∘ eY.symm) s ∧
      EqOn (chartExpr (fun y ↦ (η (φ y)).comp (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) φ y)) y₀)
        (fun w ↦ (η.inChartAt (φ x₀) ((eZ ∘ φ ∘ eY.symm) w)).comp
          (fderiv ℂ (eZ ∘ φ ∘ eY.symm) w)) s := by
  let eY := extChartAt 𝓘(ℂ, E) y₀; let x₀ := eY.symm z₀
  let eZ := extChartAt 𝓘(ℂ, F) (φ x₀); let s := eY.target ∩ (φ ∘ eY.symm) ⁻¹' eZ.source
  have hs_open : IsOpen s := (hφ.continuous.comp_continuousOn
    (continuousOn_extChartAt_symm y₀)).isOpen_inter_preimage
    (isOpen_extChartAt_target y₀) (isOpen_extChartAt_source (φ x₀))
  let ψ : E → F := eZ ∘ φ ∘ eY.symm
  have hψ : ContDiffOn ℂ ω ψ s := by
    have h1 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω (φ ∘ eY.symm) s :=
      hφ.comp_contMDiffOn ((contMDiffOn_extChartAt_symm y₀).mono inter_subset_left)
    simpa [ψ, eZ, contMDiffOn_iff_contDiffOn] using
      (contMDiffOn_extChartAt (I := 𝓘(ℂ, F)) (x := φ x₀)).comp h1 fun _ hw ↦ by
        rw [← extChartAt_source (I := 𝓘(ℂ, F))]; exact hw.2
  refine ⟨hs_open, ⟨hz₀, mem_extChartAt_source (φ x₀)⟩, hψ, fun w hw ↦ ?_⟩
  ext v; simp only [chartExpr_apply, ContinuousLinearMap.comp_apply]
  have heZ_s := ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, F)) (φ x₀)).mdifferentiableOn
    WithTop.top_ne_zero _ (eZ.map_source hw.2)).mdifferentiableAt
    ((isOpen_extChartAt_target (φ x₀)).mem_nhds (eZ.map_source hw.2))
  have hψw := ((hψ.differentiableOn WithTop.top_ne_zero w hw).differentiableAt
    (hs_open.mem_nhds hw)).mdifferentiableAt
  have hev : eZ.symm ∘ ψ =ᶠ[𝓝 w] φ ∘ eY.symm :=
    Filter.eventually_of_mem (hs_open.mem_nhds hw) fun _ hu ↦ eZ.left_inv hu.2
  have hch1 := mfderiv_comp w heZ_s hψw
  have hch2 := mfderiv_comp w ((hφ (eY.symm w)).mdifferentiableAt (by simp))
    (((contMDiffOn_extChartAt_symm y₀).mdifferentiableOn WithTop.top_ne_zero w
      hw.1).mdifferentiableAt ((isOpen_extChartAt_target y₀).mem_nhds hw.1))
  have hcast : ∀ {a b : Z} (_ : a = b) (u : TangentSpace 𝓘(ℂ, F) a),
      η a u = η b (tangentSpaceCast 𝓘(ℂ, F) a b u) := by rintro a _ rfl u; rfl
  have hmf : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) ψ w ((tangentSpaceCastModel 𝓘(ℂ, E) w).symm v) =
      (tangentSpaceCastModel 𝓘(ℂ, F) (ψ w)).symm (fderiv ℂ ψ w v) := by
    rw [mfderiv_eq_fderiv]; rfl
  calc (η (φ (eY.symm w))) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) φ (eY.symm w)
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) eY.symm w ((tangentSpaceCastModel 𝓘(ℂ, E) w).symm v)))
      = η ((φ ∘ eY.symm) w) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) (φ ∘ eY.symm) w
          ((tangentSpaceCastModel 𝓘(ℂ, E) w).symm v)) := by
        rw [hch2, ContinuousLinearMap.comp_apply]; rfl
    _ = η ((eZ.symm ∘ ψ) w) (tangentSpaceCast 𝓘(ℂ, F) ((φ ∘ eY.symm) w) ((eZ.symm ∘ ψ) w)
          (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) (φ ∘ eY.symm) w
            ((tangentSpaceCastModel 𝓘(ℂ, E) w).symm v))) := hcast (eZ.left_inv hw.2).symm _
    _ = η ((eZ.symm ∘ ψ) w) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) (eZ.symm ∘ ψ) w
          ((tangentSpaceCastModel 𝓘(ℂ, E) w).symm v)) := by rw [hev.mfderiv_eq]; rfl
    _ = η (eZ.symm (ψ w)) (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) eZ.symm (ψ w)
          ((tangentSpaceCastModel 𝓘(ℂ, F) (ψ w)).symm (fderiv ℂ ψ w v))) := by
        rw [hch1, ContinuousLinearMap.comp_apply, hmf]; rfl

/-- Pullback of a holomorphic `1`-form `η` on `Z` along a complex-analytic map `φ : Y → Z`. -/
def pullback {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ω Z]
    {φ : Y → Z} (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω φ) (η : HolomorphicOneForm F Z) :
    HolomorphicOneForm E Y where
  toFun y := (η (φ y)).comp (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) φ y)
  contDiffOn_chartExpr y₀ z₀ hz₀ := by
    obtain ⟨hs_open, hzs, hψ, heq⟩ := pullback_chartExpr_helper hφ η y₀ hz₀
    let eY := extChartAt 𝓘(ℂ, E) y₀; let eZ := extChartAt 𝓘(ℂ, F) (φ (eY.symm z₀))
    let ψ := eZ ∘ φ ∘ eY.symm; let s := eY.target ∩ (φ ∘ eY.symm) ⁻¹' eZ.source
    have hdψ : ContDiffOn ℂ ω (fderiv ℂ ψ) s :=
      (hψ.fderivWithin hs_open.uniqueDiffOn (m := ω) (n := ω) (by simp)).congr
        fun w hw ↦ (fderivWithin_of_isOpen hs_open hw).symm
    have hclm : ContDiffOn ℂ ω (fun w ↦ (η.inChartAt _ (ψ w)).comp (fderiv ℂ ψ w)) s :=
      ((η.contDiffOn_chartExpr _).comp hψ fun _ hw ↦ eZ.map_source hw.2).clm_comp hdψ
    exact (((hclm z₀ hzs).contDiffAt (hs_open.mem_nhds hzs)).congr_of_eventuallyEq
      (heq.eventuallyEq_of_mem (hs_open.mem_nhds hzs))).contDiffWithinAt

@[simp, grind =] theorem pullback_apply {F Z : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ω Z]
    {φ : Y → Z} (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω φ) (η : HolomorphicOneForm F Z)
    (y : Y) (v : TangentSpace 𝓘(ℂ, E) y) :
    η.pullback hφ y v = η (φ y) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) φ y v) := rfl

@[simp] theorem pullback_id (η : HolomorphicOneForm E Y) :
    η.pullback (contMDiff_id (I := 𝓘(ℂ, E))) = η := by ext y v; simp

/-- Pullback of a holomorphic `1`-form is contravariantly functorial under composition. -/
theorem pullback_comp {F Z G W : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ω Z]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace W] [ChartedSpace G W]
    [IsManifold 𝓘(ℂ, G) ω W] {φ : Y → Z} (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω φ)
    {ψ : Z → W} (hψ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, G) ω ψ) (η : HolomorphicOneForm G W) :
    η.pullback (hψ.comp hφ) = (η.pullback hψ).pullback hφ := by
  ext y v; simp only [pullback_apply]
  rw [mfderiv_comp y ((hψ (φ y)).mdifferentiableAt (by simp))
    ((hφ y).mdifferentiableAt (by simp))]; rfl

/-- Multiply a holomorphic `1`-form `η` by a complex-analytic function `f : Y → ℂ`. -/
def smulFun {f : Y → ℂ} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (η : HolomorphicOneForm E Y) : HolomorphicOneForm E Y where
  toFun y := f y • η y
  contDiffOn_chartExpr y₀ := by
    have hcomp : ContDiffOn ℂ ω (f ∘ (extChartAt 𝓘(ℂ, E) y₀).symm)
        (extChartAt 𝓘(ℂ, E) y₀).target := by
      simpa [contMDiffOn_iff_contDiffOn] using
        hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm y₀)
    exact (hcomp.smul (η.contDiffOn_chartExpr y₀)).congr fun _ _ ↦ by ext; rfl

@[simp, grind =] theorem smulFun_apply {f : Y → ℂ} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f)
    (η : HolomorphicOneForm E Y) (y : Y) : η.smulFun hf y = f y • η y := rfl

end HolomorphicOneForm

/-- Closedness of a holomorphic `1`-form via symmetry of chart Fréchet derivatives. -/
def IsClosedForm (η : HolomorphicOneForm E Y) : Prop :=
  ∀ (y₀ : Y) (z : E), z ∈ (extChartAt 𝓘(ℂ, E) y₀).target → ∀ v w : E,
    fderiv ℂ (η.inChartAt y₀) z v w = fderiv ℂ (η.inChartAt y₀) z w v

/-- Definitional characterization of `IsClosedForm`. -/
theorem isClosedForm_def (η : HolomorphicOneForm E Y) :
    IsClosedForm η ↔ ∀ (y₀ : Y) (z : E), z ∈ (extChartAt 𝓘(ℂ, E) y₀).target → ∀ v w : E,
      fderiv ℂ (η.inChartAt y₀) z v w = fderiv ℂ (η.inChartAt y₀) z w v := Iff.rfl

/-- The zero holomorphic `1`-form is closed. -/
theorem isClosedForm_zero : IsClosedForm (0 : HolomorphicOneForm E Y) := fun y₀ z _ v w ↦ by
  have h0 : (0 : HolomorphicOneForm E Y).inChartAt y₀ = 0 := by ext _ _; rfl
  simp [h0]

/-- The sum of two closed holomorphic `1`-forms is closed. -/
theorem IsClosedForm.add {η₁ η₂ : HolomorphicOneForm E Y} (h₁ : IsClosedForm η₁)
    (h₂ : IsClosedForm η₂) : IsClosedForm (η₁ + η₂) := fun y₀ z hz v w ↦ by
  have hd (η : HolomorphicOneForm E Y) : DifferentiableAt ℂ (η.inChartAt y₀) z :=
    ((η.contDiffOn_chartExpr y₀).differentiableOn (by simp) z hz).differentiableAt
      ((isOpen_extChartAt_target y₀).mem_nhds hz)
  have hsum : (η₁ + η₂).inChartAt y₀ = η₁.inChartAt y₀ + η₂.inChartAt y₀ := by ext _ _; rfl
  rw [hsum, fderiv_add (hd η₁) (hd η₂)]; simp [h₁ y₀ z hz v w, h₂ y₀ z hz v w]

/-- A scalar multiple of a closed holomorphic `1`-form is closed. -/
theorem IsClosedForm.smul {η : HolomorphicOneForm E Y} (c : ℂ) (h : IsClosedForm η) :
    IsClosedForm (c • η) := fun y₀ z hz v w ↦ by
  have hsmul : (c • η).inChartAt y₀ = c • η.inChartAt y₀ := by ext _ _; rfl
  rw [hsmul, fderiv_const_smul_field]; simp [h y₀ z hz v w]

/-- The exterior differential `df` of a holomorphic function `f` is closed. -/
theorem isClosedForm_d {f : Y → ℂ} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f) :
    IsClosedForm (HolomorphicOneForm.d hf) := fun y₀ z hz v w ↦ by
  let e := extChartAt 𝓘(ℂ, E) y₀
  have hcomp : ContDiffOn ℂ ω (f ∘ e.symm) e.target := by
    simpa [e, contMDiffOn_iff_contDiffOn] using hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm y₀)
  have hsymm := (((hcomp z hz).contDiffAt ((isOpen_extChartAt_target y₀).mem_nhds hz)).of_le
    (by simp)).isSymmSndFDerivAt (𝕜 := ℂ) (n := 2) (by simp)
  have heq : (HolomorphicOneForm.d hf).inChartAt y₀ =ᶠ[𝓝 z] fderiv ℂ (f ∘ e.symm) :=
    (HolomorphicOneForm.d_chartExpr_eqOn hf y₀).eventuallyEq_of_mem
      ((isOpen_extChartAt_target y₀).mem_nhds hz)
  rw [heq.fderiv_eq]; exact hsymm.eq v w

/-- Holomorphic pullback preserves closedness of `1`-forms. -/
theorem IsClosedForm.pullback {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ω Z]
    {φ : Y → Z} (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω φ) {η : HolomorphicOneForm F Z}
    (hη : IsClosedForm η) : IsClosedForm (η.pullback hφ) := fun y₀ z₀ hz₀ v w ↦ by
  obtain ⟨hs_open, hzs, hψ, heq⟩ := HolomorphicOneForm.pullback_chartExpr_helper hφ η y₀ hz₀
  let eY := extChartAt 𝓘(ℂ, E) y₀; let x₀ := eY.symm z₀
  let eZ := extChartAt 𝓘(ℂ, F) (φ x₀); let ψ := eZ ∘ φ ∘ eY.symm
  have hψ_at : ContDiffAt ℂ ω ψ z₀ := (hψ z₀ hzs).contDiffAt (hs_open.mem_nhds hzs)
  have hα_at := ((η.contDiffOn_chartExpr (φ x₀)) (ψ z₀) (eZ.map_source hzs.2)).contDiffAt
    ((isOpen_extChartAt_target (φ x₀)).mem_nhds (eZ.map_source hzs.2))
  have hd_α : HasFDerivAt (fun u ↦ η.inChartAt (φ x₀) (ψ u))
      ((fderiv ℂ (η.inChartAt (φ x₀)) (ψ z₀)).comp (fderiv ℂ ψ z₀)) z₀ :=
    (hα_at.differentiableAt (by simp)).hasFDerivAt.comp z₀
      (hψ_at.differentiableAt (by simp)).hasFDerivAt
  have hd_fψ : HasFDerivAt (fderiv ℂ ψ) (fderiv ℂ (fderiv ℂ ψ) z₀) z₀ :=
    ((hψ_at.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h_eval (a b : E) :
      fderiv ℂ (fun u ↦ (η.inChartAt (φ x₀) (ψ u)).comp (fderiv ℂ ψ u)) z₀ a b =
        fderiv ℂ (η.inChartAt (φ x₀)) (ψ z₀) (fderiv ℂ ψ z₀ a) (fderiv ℂ ψ z₀ b) +
          η.inChartAt (φ x₀) (ψ z₀) (fderiv ℂ (fderiv ℂ ψ) z₀ a b) := by
    rw [(hd_α.clm_comp hd_fψ).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      add_comm]; rfl
  have hpeq : (η.pullback hφ).inChartAt y₀ = HolomorphicOneForm.chartExpr
      (fun y ↦ (η (φ y)).comp (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) φ y)) y₀ := rfl
  rw [hpeq, (heq.eventuallyEq_of_mem (hs_open.mem_nhds hzs)).fderiv_eq, h_eval v w, h_eval w v,
    hη (φ x₀) (ψ z₀) (eZ.map_source hzs.2) (fderiv ℂ ψ z₀ v) (fderiv ℂ ψ z₀ w),
    ((hψ_at.of_le (by simp)).isSymmSndFDerivAt (𝕜 := ℂ) (n := 2) (by simp)).eq v w]

/-- Vanishing wedge product `η₁ ∧ η₂ = 0`. -/
def WedgeZero (η₁ η₂ : HolomorphicOneForm E Y) : Prop :=
  ∀ (y : Y) (v w : TangentSpace 𝓘(ℂ, E) y), η₁ y v * η₂ y w = η₁ y w * η₂ y v

/-- Definitional characterization of `WedgeZero`. -/
theorem wedgeZero_def (η₁ η₂ : HolomorphicOneForm E Y) :
    WedgeZero η₁ η₂ ↔ ∀ (y : Y) (v w : TangentSpace 𝓘(ℂ, E) y),
      η₁ y v * η₂ y w = η₁ y w * η₂ y v := Iff.rfl

/-- Symmetry of the `WedgeZero` relation on holomorphic `1`-forms. -/
theorem WedgeZero.symm {η₁ η₂ : HolomorphicOneForm E Y} (h : WedgeZero η₁ η₂) :
    WedgeZero η₂ η₁ := fun y v w ↦ by simpa only [mul_comm] using (h y w v)

/-- Chart expression of the `WedgeZero` condition at `y₀`. -/
theorem WedgeZero.inChartAt {η₁ η₂ : HolomorphicOneForm E Y} (h : WedgeZero η₁ η₂)
    (y₀ : Y) (z v w : E) :
    η₁.inChartAt y₀ z v * η₂.inChartAt y₀ z w = η₁.inChartAt y₀ z w * η₂.inChartAt y₀ z v :=
  h ((extChartAt 𝓘(ℂ, E) y₀).symm z) _ _

/-- Holomorphic pullback preserves the `WedgeZero` relation. -/
theorem WedgeZero.pullback {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ω Z]
    {φ : Y → Z} (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω φ)
    {η₁ η₂ : HolomorphicOneForm F Z} (h : WedgeZero η₁ η₂) :
    WedgeZero (η₁.pullback hφ) (η₂.pullback hφ) := fun y v w ↦
  h (φ y) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) φ y v) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) φ y w)

/-- On complex manifolds of dimension `≤ 1`, every holomorphic `1`-form is closed. -/
theorem isClosedForm_of_finrank_le_one [FiniteDimensional ℂ E] (hE : Module.finrank ℂ E ≤ 1)
    (η : HolomorphicOneForm E Y) : IsClosedForm η := fun y₀ z _ v w ↦ by
  obtain ⟨e, he⟩ := finrank_le_one_iff.mp hE
  obtain ⟨a, rfl⟩ := he v; obtain ⟨b, rfl⟩ := he w
  simp only [map_smul, smul_apply, smul_eq_mul]; ring

/-- On complex manifolds of dimension `≤ 1`, any two holomorphic `1`-forms satisfy `WedgeZero`. -/
theorem wedgeZero_of_finrank_le_one [FiniteDimensional ℂ E] (hE : Module.finrank ℂ E ≤ 1)
    (η₁ η₂ : HolomorphicOneForm E Y) : WedgeZero η₁ η₂ := fun y v w ↦ by
  obtain ⟨e, he⟩ := finrank_le_one_iff.mp hE
  obtain ⟨a, ha⟩ := he (tangentSpaceCastModel 𝓘(ℂ, E) y v)
  obtain ⟨b, hb⟩ := he (tangentSpaceCastModel 𝓘(ℂ, E) y w)
  have hv : v = a • (tangentSpaceCastModel 𝓘(ℂ, E) y).symm e :=
    (tangentSpaceCastModel 𝓘(ℂ, E) y).injective (by simpa [map_smul] using ha.symm)
  have hw : w = b • (tangentSpaceCastModel 𝓘(ℂ, E) y).symm e :=
    (tangentSpaceCastModel 𝓘(ℂ, E) y).injective (by simpa [map_smul] using hb.symm)
  rw [hv, hw]; simp only [map_smul, smul_eq_mul]; ring

/-- Any pullback from a complex manifold of dimension `≤ 1` is closed. -/
theorem isClosedForm_pullback_of_finrank_le_one {F Z : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] [TopologicalSpace Z] [ChartedSpace F Z]
    [IsManifold 𝓘(ℂ, F) ω Z] (hF : Module.finrank ℂ F ≤ 1) {φ : Y → Z}
    (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω φ) (η : HolomorphicOneForm F Z) :
    IsClosedForm (η.pullback hφ) := (isClosedForm_of_finrank_le_one hF η).pullback hφ

/-- Any two forms pulled back from a complex manifold of dimension `≤ 1` satisfy `WedgeZero`. -/
theorem wedgeZero_pullback_of_finrank_le_one {F Z : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] [TopologicalSpace Z] [ChartedSpace F Z]
    [IsManifold 𝓘(ℂ, F) ω Z] (hF : Module.finrank ℂ F ≤ 1) {φ : Y → Z}
    (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω φ) (η₁ η₂ : HolomorphicOneForm F Z) :
    WedgeZero (η₁.pullback hφ) (η₂.pullback hφ) :=
  (wedgeZero_of_finrank_le_one hF η₁ η₂).pullback hφ

end OneForms

section ConcreteForms

/-- The coordinate `1`-form `dz` on `ℂ`. -/
def dzForm : HolomorphicOneForm ℂ ℂ := HolomorphicOneForm.d (contMDiff_id (I := 𝓘(ℂ, ℂ)))

@[simp, grind =] theorem dzForm_apply (z : ℂ) (v : TangentSpace 𝓘(ℂ, ℂ) z) :
    dzForm z v = tangentSpaceCastModel 𝓘(ℂ, ℂ) z v := by simp [dzForm, mfderiv_id]

/-- The coordinate `1`-form `dz` on `ℂ` is nonzero. -/
theorem dzForm_ne_zero : dzForm ≠ 0 := fun h ↦ by
  have := congrArg (fun η : HolomorphicOneForm ℂ ℂ ↦ η 0 ((tangentSpaceCastModel 𝓘(ℂ, ℂ) 0).symm 1))
    h
  simp at this

/-- The holomorphic `1`-form `z dz` on `ℂ`. -/
def zdzForm : HolomorphicOneForm ℂ ℂ := dzForm.smulFun (contMDiff_id (I := 𝓘(ℂ, ℂ)))

@[simp, grind =] theorem zdzForm_apply (z : ℂ) (v : TangentSpace 𝓘(ℂ, ℂ) z) :
    zdzForm z v = z * tangentSpaceCastModel 𝓘(ℂ, ℂ) z v := by simp [zdzForm, smul_eq_mul]

/-- The holomorphic `1`-form `z dz` on `ℂ` is nonzero. -/
theorem zdzForm_ne_zero : zdzForm ≠ 0 := fun h ↦ by
  have := congrArg (fun η : HolomorphicOneForm ℂ ℂ ↦ η 1 ((tangentSpaceCastModel 𝓘(ℂ, ℂ) 1).symm 1))
    h
  simp at this

/-- Negative witness on `ℂ × ℂ`: `dz₁ ∧ dz₂ ≠ 0`, so `WedgeZero` fails in dimension `2`. -/
theorem exists_not_wedgeZero_prod :
    ∃ η₁ η₂ : HolomorphicOneForm (ℂ × ℂ) (ℂ × ℂ), ¬ WedgeZero η₁ η₂ := by
  refine ⟨HolomorphicOneForm.d (contDiff_fst.contMDiff : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ω Prod.fst),
    HolomorphicOneForm.d (contDiff_snd.contMDiff : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ω Prod.snd),
    fun h ↦ ?_⟩
  have h0 := h (0, 0) ((tangentSpaceCastModel 𝓘(ℂ, ℂ × ℂ) (0, 0)).symm (1, 0))
    ((tangentSpaceCastModel 𝓘(ℂ, ℂ × ℂ) (0, 0)).symm (0, 1))
  simp only [HolomorphicOneForm.d_apply, mfderiv_eq_fderiv, hasFDerivAt_fst.fderiv,
    hasFDerivAt_snd.fderiv, ContinuousLinearMap.comp_apply] at h0
  change (1 : ℂ) * 1 = 0 * 0 at h0
  norm_num at h0

/-- Negative witness on `ℂ × ℂ`: `z₂ dz₁` is not closed (`d(z₂ dz₁) = dz₂ ∧ dz₁ ≠ 0`). -/
theorem exists_not_isClosedForm_prod :
    ∃ η : HolomorphicOneForm (ℂ × ℂ) (ℂ × ℂ), ¬ IsClosedForm η := by
  let hfst : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ω (Prod.fst : ℂ × ℂ → ℂ) := contDiff_fst.contMDiff
  let hsnd : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ω (Prod.snd : ℂ × ℂ → ℂ) := contDiff_snd.contMDiff
  refine ⟨(HolomorphicOneForm.d hfst).smulFun hsnd, fun h ↦ ?_⟩
  have hchart : ((HolomorphicOneForm.d hfst).smulFun hsnd).inChartAt (0, 0) =
      fun p : ℂ × ℂ ↦ p.2 • ContinuousLinearMap.fst ℂ ℂ ℂ := by
    funext p; apply ContinuousLinearMap.ext; intro v
    change p.2 * (tangentSpaceCastModel 𝓘(ℂ, ℂ) p.1
      (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) Prod.fst p
        (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) id p
          ((tangentSpaceCastModel 𝓘(ℂ, ℂ × ℂ) p).symm v)))) = p.2 * v.1
    simp only [mfderiv_id, ContinuousLinearMap.id_apply, mfderiv_eq_fderiv, hasFDerivAt_fst.fderiv,
      ContinuousLinearMap.comp_apply]
    rfl
  have hderiv : HasFDerivAt (fun p : ℂ × ℂ ↦ p.2 • ContinuousLinearMap.fst ℂ ℂ ℂ)
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (ContinuousLinearMap.fst ℂ ℂ ℂ)) (0, 0) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.smul_const (ContinuousLinearMap.fst ℂ ℂ ℂ)
  have h0 := h (0, 0) (0, 0) (by simp) (1, 0) (0, 1)
  rw [hchart, hderiv.fderiv] at h0
  simp at h0

/-- Construct `g(z) dz` on an open subset `U : TopologicalSpace.Opens ℂ`. -/
def ofHolomorphicOnOpens (U : TopologicalSpace.Opens ℂ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) : HolomorphicOneForm ℂ U :=
  let hg' : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : U ↦ g z.1) := fun z ↦
    ((hg.analyticOnNhd U.isOpen z.1 z.2).contDiffAt.contMDiffAt).comp z
      ((contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (n := ω) (U := U)) z)
  (dzForm.pullback (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (n := ω) (U := U))).smulFun hg'

@[simp, grind =] theorem ofHolomorphicOnOpens_apply (U : TopologicalSpace.Opens ℂ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (z : U) (v : TangentSpace 𝓘(ℂ, ℂ) z) :
    ofHolomorphicOnOpens U hg z v = g z.1 * tangentSpaceCastModel 𝓘(ℂ, ℂ) z.1
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Subtype.val : U → ℂ) z v) := by
  change g z.1 * dzForm z.1 (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Subtype.val : U → ℂ) z v) = _
  rw [dzForm_apply]

private lemma opens_extChartAt_target (U : TopologicalSpace.Opens ℂ) (y₀ : U) :
    (extChartAt 𝓘(ℂ, ℂ) y₀).target = (U : Set ℂ) := by
  ext w; constructor
  · intro hw
    have hmem : ((extChartAt 𝓘(ℂ, ℂ) y₀).symm w).1 ∈ (U : Set ℂ) :=
      ((extChartAt 𝓘(ℂ, ℂ) y₀).symm w).2
    have hval : ((extChartAt 𝓘(ℂ, ℂ) y₀).symm w).1 = w := by
      simpa [extChartAt, TopologicalSpace.Opens.chartAt_eq] using
        (OpenPartialHomeomorph.refl ℂ).subtypeRestr_symm_apply (U := U) ⟨y₀⟩
          (by simpa [extChartAt, TopologicalSpace.Opens.chartAt_eq] using hw)
    rwa [hval] at hmem
  · intro hw
    have hms := (OpenPartialHomeomorph.refl ℂ).map_subtype_source (s := U) ⟨y₀⟩
      (x := ⟨w, hw⟩) (mem_chart_source ℂ w)
    simpa [extChartAt, TopologicalSpace.Opens.chartAt_eq] using hms

private lemma opens_extChartAt_symm_val (U : TopologicalSpace.Opens ℂ) (y₀ : U) {w : ℂ}
    (hw : w ∈ (U : Set ℂ)) : ((extChartAt 𝓘(ℂ, ℂ) y₀).symm w).1 = w := by
  have htgt : w ∈ ((OpenPartialHomeomorph.refl ℂ).subtypeRestr (s := U) ⟨y₀⟩).target := by
    have h := (opens_extChartAt_target U y₀).symm ▸ hw
    simpa [extChartAt, TopologicalSpace.Opens.chartAt_eq] using h
  simpa [extChartAt, TopologicalSpace.Opens.chartAt_eq] using
    (OpenPartialHomeomorph.refl ℂ).subtypeRestr_symm_apply (U := U) ⟨y₀⟩ htgt

/-- Chart expression of `ofHolomorphicOnOpens U hg` at `y₀ : U` is `w ↦ g w * ·` on `U`. -/
theorem ofHolomorphicOnOpens_inChartAt (U : TopologicalSpace.Opens ℂ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (y₀ : U) {w : ℂ} (hw : w ∈ (U : Set ℂ)) (v : ℂ) :
    (ofHolomorphicOnOpens U hg).inChartAt y₀ w v = g w * v := by
  have htgt : w ∈ (extChartAt 𝓘(ℂ, ℂ) y₀).target := (opens_extChartAt_target U y₀).symm ▸ hw
  have hmd1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Subtype.val : U → ℂ)
      ((extChartAt 𝓘(ℂ, ℂ) y₀).symm w) :=
    (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (n := ω) (U := U) _).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (extChartAt 𝓘(ℂ, ℂ) y₀).symm w :=
    ((contMDiffOn_extChartAt_symm y₀).mdifferentiableOn WithTop.top_ne_zero w
      htgt).mdifferentiableAt ((isOpen_extChartAt_target y₀).mem_nhds htgt)
  have hev : (Subtype.val : U → ℂ) ∘ (extChartAt 𝓘(ℂ, ℂ) y₀).symm =ᶠ[𝓝 w] id :=
    Filter.eventually_of_mem (U.isOpen.mem_nhds hw) fun z hz ↦ opens_extChartAt_symm_val U y₀ hz
  change ofHolomorphicOnOpens U hg ((extChartAt 𝓘(ℂ, ℂ) y₀).symm w)
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (extChartAt 𝓘(ℂ, ℂ) y₀).symm w
        ((tangentSpaceCastModel 𝓘(ℂ, ℂ) w).symm v)) = g w * v
  rw [ofHolomorphicOnOpens_apply, ← ContinuousLinearMap.comp_apply, ← mfderiv_comp w hmd1 hmd2,
    hev.mfderiv_eq, mfderiv_id, opens_extChartAt_symm_val U y₀ hw]
  rfl

/-- The punctured plane `ℂ \ {σ}` as an open subset of `ℂ`. -/
def puncturedSingletonOpens (σ : ℂ) : TopologicalSpace.Opens ℂ := ⟨{z : ℂ | z ≠ σ}, isOpen_ne⟩

/-- The punctured plane `ℂ \ range σ` as an open subset of `ℂ`. -/
def puncturedPlaneOpens {m : ℕ} (σ : Fin m → ℂ) : TopologicalSpace.Opens ℂ :=
  ⟨(Set.range σ)ᶜ, (Set.finite_range σ).isClosed.isOpen_compl⟩

@[simp, grind =] theorem mem_puncturedPlaneOpens_iff {m : ℕ} (σ : Fin m → ℂ) (z : ℂ) :
    z ∈ puncturedPlaneOpens σ ↔ ∀ i, z ≠ σ i := by
  simp [puncturedPlaneOpens, Set.mem_range, eq_comm]

/-- On `puncturedPlaneOpens σ`, the preferred extended chart is the subtype coercion. -/
@[grind =] theorem puncturedPlaneOpens_extChartAt_apply {m : ℕ} (σ : Fin m → ℂ)
    (y₀ z : puncturedPlaneOpens σ) :
    extChartAt 𝓘(ℂ, ℂ) y₀ z = z.1 := rfl

/-- The extended chart target of `puncturedPlaneOpens σ` is `puncturedPlaneOpens σ`. -/
@[grind =] theorem puncturedPlaneOpens_extChartAt_target {m : ℕ} (σ : Fin m → ℂ)
    (y₀ : puncturedPlaneOpens σ) :
    (extChartAt 𝓘(ℂ, ℂ) y₀).target = (puncturedPlaneOpens σ : Set ℂ) :=
  opens_extChartAt_target (puncturedPlaneOpens σ) y₀

/-- Right-inverse value of the preferred extended chart on `puncturedPlaneOpens σ`. -/
theorem puncturedPlaneOpens_extChartAt_symm_val {m : ℕ} (σ : Fin m → ℂ)
    (y₀ : puncturedPlaneOpens σ) {w : ℂ} (hw : w ∈ (puncturedPlaneOpens σ : Set ℂ)) :
    ((extChartAt 𝓘(ℂ, ℂ) y₀).symm w).1 = w :=
  opens_extChartAt_symm_val (puncturedPlaneOpens σ) y₀ hw

/-- The logarithmic `1`-form `dz / (z - σ)` on `ℂ \ {σ}`. -/
def dlogOneForm (σ : ℂ) : HolomorphicOneForm ℂ (puncturedSingletonOpens σ) :=
  ofHolomorphicOnOpens (puncturedSingletonOpens σ) fun _ hz ↦
    ((differentiableAt_id.sub_const σ).inv (sub_ne_zero.mpr hz)).differentiableWithinAt

@[simp, grind =] theorem dlogOneForm_apply (σ : ℂ) (z : puncturedSingletonOpens σ)
    (v : TangentSpace 𝓘(ℂ, ℂ) z) : dlogOneForm σ z v = (z.1 - σ)⁻¹ *
      tangentSpaceCastModel 𝓘(ℂ, ℂ) z.1 (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
        (Subtype.val : puncturedSingletonOpens σ → ℂ) z v) := by simp [dlogOneForm]

/-- The logarithmic `1`-form `dz / (z - σ_i)` on `ℂ \ Σ`. -/
def dlogOnPuncturedPlane {m : ℕ} (σ : Fin m → ℂ) (i : Fin m) :
    HolomorphicOneForm ℂ (puncturedPlaneOpens σ) :=
  ofHolomorphicOnOpens (puncturedPlaneOpens σ) fun _ hz ↦
    ((differentiableAt_id.sub_const (σ i)).inv
      (sub_ne_zero.mpr ((mem_puncturedPlaneOpens_iff σ _).mp hz i))).differentiableWithinAt

@[simp, grind =] theorem dlogOnPuncturedPlane_apply {m : ℕ} (σ : Fin m → ℂ) (i : Fin m)
    (z : puncturedPlaneOpens σ) (v : TangentSpace 𝓘(ℂ, ℂ) z) :
    dlogOnPuncturedPlane σ i z v = (z.1 - σ i)⁻¹ * tangentSpaceCastModel 𝓘(ℂ, ℂ) z.1
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Subtype.val : puncturedPlaneOpens σ → ℂ) z v) := by
  simp [dlogOnPuncturedPlane]

/-- Chart expression of `dlogOnPuncturedPlane σ i` on `puncturedPlaneOpens σ`. -/
theorem dlogOnPuncturedPlane_inChartAt {m : ℕ} (σ : Fin m → ℂ) (i : Fin m)
    (y₀ : puncturedPlaneOpens σ) {w : ℂ} (hw : w ∈ (puncturedPlaneOpens σ : Set ℂ)) (v : ℂ) :
    (dlogOnPuncturedPlane σ i).inChartAt y₀ w v = (w - σ i)⁻¹ * v :=
  ofHolomorphicOnOpens_inChartAt (puncturedPlaneOpens σ) _ y₀ hw v

end ConcreteForms

section PathCombinators

/-- Concatenation of two paths `γ₁, γ₂ : ℝ → Y` parametrized on `[0, 1]`. -/
def pathConcat {Y : Type*} (γ₁ γ₂ : ℝ → Y) (t : ℝ) : Y :=
  if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)

/-- Time-reversed path `t ↦ γ (1 - t)` on `[0, 1]`. -/
def pathReverse {Y : Type*} (γ : ℝ → Y) (t : ℝ) : Y := γ (1 - t)

@[simp] theorem pathConcat_zero {Y : Type*} (γ₁ γ₂ : ℝ → Y) :
    pathConcat γ₁ γ₂ 0 = γ₁ 0 := by simp [pathConcat]

@[simp] theorem pathConcat_one {Y : Type*} (γ₁ γ₂ : ℝ → Y) :
    pathConcat γ₁ γ₂ 1 = γ₂ 1 := by norm_num [pathConcat]

@[simp] theorem pathReverse_zero {Y : Type*} (γ : ℝ → Y) :
    pathReverse γ 0 = γ 1 := by simp [pathReverse]

@[simp] theorem pathReverse_one {Y : Type*} (γ : ℝ → Y) :
    pathReverse γ 1 = γ 0 := by simp [pathReverse]

end PathCombinators

section PiecewisePaths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]

private lemma mdifferentiableAt_restrictScalars_real {F Z : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [TopologicalSpace Z] [ChartedSpace F Z] {φ : Y → Z} {y : Y}
    (hφ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) φ y) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) φ y := by
  have hfℂ := (mdifferentiableAt_iff φ y).mp hφ
  have hdℂ : DifferentiableAt ℂ (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, F) y φ)
      ((extChartAt 𝓘(ℂ, E) y) y) := differentiableWithinAt_univ.mp (by simpa using hfℂ.2)
  exact (mdifferentiableAt_iff φ y).mpr
    ⟨hfℂ.1, by simpa using (hdℂ.restrictScalars ℝ).differentiableWithinAt⟩

private lemma mfderiv_restrictScalars_real {F Z : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [TopologicalSpace Z] [ChartedSpace F Z] {φ : Y → Z} {y : Y}
    (hφ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) φ y) (v : TangentSpace 𝓘(ℝ, E) y) :
    (tangentSpaceCastModel 𝓘(ℂ, F) (φ y)).symm
        (tangentSpaceCastModel 𝓘(ℝ, F) (φ y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ y v)) =
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) φ y
        ((tangentSpaceCastModel 𝓘(ℂ, E) y).symm (tangentSpaceCastModel 𝓘(ℝ, E) y v)) := by
  have hdℂ : DifferentiableAt ℂ (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, F) y φ)
      ((extChartAt 𝓘(ℂ, E) y) y) :=
    differentiableWithinAt_univ.mp (by simpa using ((mdifferentiableAt_iff φ y).mp hφ).2)
  rw [(mdifferentiableAt_restrictScalars_real hφ).mfderiv, hφ.mfderiv]
  simp only [ContinuousLinearMap.comp_apply, modelWithCornersSelf_coe, Set.range_id,
    fderivWithin_univ]
  change (tangentSpaceCastModel 𝓘(ℂ, F) (φ y)).symm
      (fderiv ℝ (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, F) y φ) ((extChartAt 𝓘(ℂ, E) y) y)
        (tangentSpaceCastModel 𝓘(ℝ, E) y v)) = _
  rw [hdℂ.fderiv_restrictScalars (𝕜 := ℝ)]; rfl

/-- Positive affine reparametrization preserves piecewise-`C¹` regularity. -/
theorem isPiecewiseContMDiffOn_affine_pos {γ : ℝ → Y} {a b u v : ℝ} (ha : 0 < a)
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ (a * u + b) (a * v + b)) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 (fun t ↦ γ (a * t + b)) u v := by
  have hre := hγ.induction_on
    (P := fun s₁ s₂ ↦ TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1
      (fun t ↦ γ (a * t + b)) ((s₁ - b) / a) ((s₂ - b) / a))
    (fun s₁ s₂ hs₁₂ hp ↦ .of_contMDiffOn (div_lt_div_of_pos_right (sub_lt_sub_right hs₁₂ b) ha)
      (hp.comp ((contDiff_id.const_smul a).add contDiff_const).contMDiff.contMDiffOn fun t ht ↦
        ⟨by have := mul_le_mul_of_nonneg_left ht.1 ha.le
            rw [mul_div_cancel₀ _ ha.ne'] at this; linarith,
         by have := mul_le_mul_of_nonneg_left ht.2 ha.le
            rw [mul_div_cancel₀ _ ha.ne'] at this; linarith⟩))
    (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
  simpa [ha.ne'] using hre

/-- Concatenating two piecewise-`C¹` paths with `γ₁ 1 = γ₂ 0` yields a piecewise-`C¹` path. -/
theorem isPiecewiseContMDiffOn_pathConcat {γ₁ γ₂ : ℝ → Y}
    (hγ₁ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ₁ 0 1)
    (hγ₂ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ₂ 0 1) (hjoin : γ₁ 1 = γ₂ 0) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 (pathConcat γ₁ γ₂) 0 1 := by
  have hp1 : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1
      (fun t ↦ γ₁ (2 * t)) 0 (1 / 2) := by
    simpa using isPiecewiseContMDiffOn_affine_pos (E := E) (γ := γ₁) (a := 2) (b := 0)
      (u := 0) (v := 1 / 2) (by norm_num) (by simpa using hγ₁)
  have hp2 : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1
      (fun t ↦ γ₂ (2 * t - 1)) (1 / 2) 1 := by
    simpa [sub_eq_add_neg] using isPiecewiseContMDiffOn_affine_pos (E := E) (γ := γ₂)
      (a := 2) (b := -1) (u := 1 / 2) (v := 1) (by norm_num) (by norm_num; exact hγ₂)
  refine (hp1.congr (δ := pathConcat γ₁ γ₂) fun t ht ↦ ?_).trans
    (hp2.congr (δ := pathConcat γ₁ γ₂) fun t ht ↦ ?_)
  · simp only [pathConcat]; split_ifs with h <;> first | rfl | linarith [ht.2]
  · simp only [pathConcat]; split_ifs with h
    · obtain rfl : t = 1 / 2 := le_antisymm h ht.1; norm_num [hjoin]
    · rfl

/-- Time reversal preserves piecewise-`C¹` regularity on `[0, 1]`. -/
theorem isPiecewiseContMDiffOn_pathReverse {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 (pathReverse γ) 0 1 := by
  simpa using hγ.induction_on
    (P := fun s₁ s₂ ↦ TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1
      (pathReverse γ) (1 - s₂) (1 - s₁))
    (fun s₁ s₂ hs₁₂ hpiece ↦ .of_contMDiffOn (by linarith)
      (hpiece.comp ((contDiff_const.sub contDiff_id).contMDiff.contMDiffOn)
        fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩))
    (fun _ _ _ _ _ h₁ h₂ ↦ h₂.trans h₁)

private lemma contMDiff_restrictScalars_real {F Z : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [TopologicalSpace Z] [ChartedSpace F Z] {φ : Y → Z}
    (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω φ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 φ := fun y ↦ by
  have hy := contMDiffAt_iff.mp (hφ y)
  have hc : ContDiffAt ℂ ω (extChartAt 𝓘(ℂ, F) (φ y) ∘ φ ∘ (extChartAt 𝓘(ℂ, E) y).symm)
      ((extChartAt 𝓘(ℂ, E) y) y) := contDiffWithinAt_univ.mp (by simpa using hy.2)
  exact contMDiffAt_iff.mpr
    ⟨hy.1, by simpa using ((hc.restrict_scalars ℝ).of_le le_top).contDiffWithinAt⟩

/-- Holomorphic maps preserve piecewise-`C¹` paths. -/
theorem isPiecewiseContMDiffOn_comp {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace Z] [ChartedSpace F Z] {φ : Y → Z} (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω φ)
    {γ : ℝ → Y} {a b : ℝ} (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ a b) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, F) 1 (φ ∘ γ) a b :=
  hγ.induction_on (fun _ _ huv hp ↦
      .of_contMDiffOn huv ((contMDiff_restrictScalars_real hφ).comp_contMDiffOn hp))
    (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)

private lemma exists_finite_mdifferentiableAt {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ s ∈ Icc (0 : ℝ) 1, s ∉ S →
      MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s := by
  obtain ⟨k, τ, hτ0, hτ1, _, hpieces⟩ := hγ.exists_partition
  refine ⟨Set.range τ, Set.finite_range τ, fun s hs hs_not ↦ ?_⟩
  have hm : ∃ i : Fin (k + 1), s ∈ Icc (τ i.castSucc) (τ i.succ) := by
    by_contra hnone; push Not at hnone
    have hlt : ∀ j : Fin (k + 2), τ j < s := fun j ↦ by
      induction j using Fin.induction with
      | zero => exact lt_of_le_of_ne (hτ0 ▸ hs.1) fun h ↦ hs_not ⟨0, h⟩
      | succ j ih =>
        rcases le_or_gt (τ j.succ) s with hle | hgt
        · exact lt_of_le_of_ne hle fun h ↦ hs_not ⟨j.succ, h⟩
        · exact (hnone j ⟨ih.le, hgt.le⟩).elim
    have := hlt (Fin.last (k + 1)); rw [hτ1] at this; linarith [hs.2]
  obtain ⟨i, hi⟩ := hm
  exact ((hpieces i).mdifferentiableOn one_ne_zero s hi).mdifferentiableAt
    (Icc_mem_nhds (lt_of_le_of_ne hi.1 fun h ↦ hs_not ⟨i.castSucc, h⟩)
      (lt_of_le_of_ne hi.2 fun h ↦ hs_not ⟨i.succ, h.symm⟩))

end PiecewisePaths

section IteratedIntegrals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]

private lemma isManifold_real : IsManifold 𝓘(ℝ, E) 1 Y :=
  (IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ω Y)).of_le le_top

/-- Pullback of a holomorphic `1`-form `η` along a curve `γ : ℝ → Y` at time `t : ℝ`. -/
def pathPullback (γ : ℝ → Y) (η : HolomorphicOneForm E Y) (t : ℝ) : ℂ :=
  η (γ t) ((tangentSpaceCastModel 𝓘(ℂ, E) (γ t)).symm
    (tangentSpaceCastModel 𝓘(ℝ, E) (γ t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, E) γ t)))

@[simp] theorem pathPullback_zero (γ : ℝ → Y) (t : ℝ) :
    pathPullback γ (0 : HolomorphicOneForm E Y) t = 0 := by simp [pathPullback]

@[simp] theorem pathPullback_add (γ : ℝ → Y) (η₁ η₂ : HolomorphicOneForm E Y) (t : ℝ) :
    pathPullback γ (η₁ + η₂) t = pathPullback γ η₁ t + pathPullback γ η₂ t := by
  simp [pathPullback]

@[simp] theorem pathPullback_sub (γ : ℝ → Y) (η₁ η₂ : HolomorphicOneForm E Y) (t : ℝ) :
    pathPullback γ (η₁ - η₂) t = pathPullback γ η₁ t - pathPullback γ η₂ t := by
  simp [pathPullback]

@[simp] theorem pathPullback_smul (γ : ℝ → Y) (c : ℂ) (η : HolomorphicOneForm E Y) (t : ℝ) :
    pathPullback γ (c • η) t = c * pathPullback γ η t := by simp [pathPullback, smul_eq_mul]

/-- Local chart expression of `pathPullback γ η t` at a differentiable point `t`. -/
theorem pathPullback_eq_inChartAt (y₀ : Y) {γ : ℝ → Y} (η : HolomorphicOneForm E Y) {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t)
    (hsrc : γ t ∈ (extChartAt 𝓘(ℂ, E) y₀).source) :
    pathPullback γ η t = η.inChartAt y₀
      (extChartAt 𝓘(ℂ, E) y₀ (γ t)) (deriv (extChartAt 𝓘(ℂ, E) y₀ ∘ γ) t) := by
  have : IsManifold 𝓘(ℝ, E) 1 Y := isManifold_real
  let e := extChartAt 𝓘(ℂ, E) y₀
  have he_md := ((contMDiffOn_extChartAt_symm y₀).mdifferentiableOn WithTop.top_ne_zero _
    (e.map_source hsrc)).mdifferentiableAt ((isOpen_extChartAt_target y₀).mem_nhds
      (e.map_source hsrc))
  have he_md_f : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) e (γ t) :=
    mdifferentiableAt_extChartAt ((extChartAt_source (I := 𝓘(ℂ, E)) y₀).symm ▸ hsrc)
  have he_f := mdifferentiableAt_restrictScalars_real he_md_f
  have hcomp_d : HasDerivAt (e ∘ γ) (deriv (e ∘ γ) t) t :=
    ((he_f.comp t hγ).differentiableAt).hasDerivAt
  have hev : γ =ᶠ[𝓝 t] e.symm ∘ (e ∘ γ) := Filter.eventually_of_mem
    (hγ.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source y₀).mem_nhds hsrc))
    fun _ hs ↦ (e.left_inv hs).symm
  have hvel : TauCeti.Manifold.curveVelocity 𝓘(ℝ, E) γ t =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e (γ t)) (deriv (e ∘ γ) t) := by
    rw [hev.curveVelocity_eq]
    exact (mdifferentiableAt_restrictScalars_real he_md).curveVelocity_comp_mfderiv hcomp_d
  have hcast : ∀ {a b : Y} (_ : a = b) (w : E), η b ((tangentSpaceCastModel 𝓘(ℂ, E) b).symm w) =
      η a ((tangentSpaceCastModel 𝓘(ℂ, E) a).symm w) := by rintro a _ rfl w; rfl
  rw [pathPullback, hvel]
  change η (γ t) ((tangentSpaceCastModel 𝓘(ℂ, E) (γ t)).symm (tangentSpaceCastModel 𝓘(ℝ, E)
      (e.symm (e (γ t))) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e (γ t)) (deriv (e ∘ γ) t)))) = _
  rw [hcast (e.left_inv hsrc), mfderiv_restrictScalars_real he_md]; rfl

/-- Compatibility of curve pullback with holomorphic map pullback. -/
theorem pathPullback_pullback {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ω Z]
    {φ : Y → Z} (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω φ) {γ : ℝ → Y}
    (η : HolomorphicOneForm F Z) {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) :
    pathPullback γ (η.pullback hφ) t = pathPullback (φ ∘ γ) η t := by
  have hφ_md : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) φ (γ t) := (hφ (γ t)).mdifferentiableAt (by simp)
  have hvel := TauCeti.Manifold.curveVelocityWithin_map
    (mdifferentiableAt_restrictScalars_real hφ_md) uniqueDiffWithinAt_univ
    hγ.mdifferentiableWithinAt
  simp only [TauCeti.Manifold.curveVelocityWithin_univ] at hvel
  rw [pathPullback, HolomorphicOneForm.pullback_apply, pathPullback, hvel]
  exact (congrArg (η (φ (γ t))) (mfderiv_restrictScalars_real hφ_md _)).symm

/-- Chain rule for `pathPullback` under a differentiable real reparametrization. -/
theorem pathPullback_comp_affine {γ : ℝ → Y} (η : HolomorphicOneForm E Y) {φ : ℝ → ℝ}
    {c t : ℝ} (hφ : HasDerivAt φ c t) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (φ t)) :
    pathPullback (γ ∘ φ) η t = c * pathPullback γ η (φ t) := by
  rw [pathPullback, TauCeti.Manifold.curveVelocity_comp hφ hγ]
  have hsmul : ∀ (y : Y) (v : TangentSpace 𝓘(ℝ, E) y),
      (tangentSpaceCastModel 𝓘(ℂ, E) y).symm (tangentSpaceCastModel 𝓘(ℝ, E) y (c • v)) =
        (c : ℂ) • (tangentSpaceCastModel 𝓘(ℂ, E) y).symm
          (tangentSpaceCastModel 𝓘(ℝ, E) y v) := fun y v ↦ (Complex.coe_smul c _).symm
  dsimp only [Function.comp_apply]; rw [hsmul, map_smul, smul_eq_mul]; rfl

/-- On a `C¹` curve segment `Icc u v` (`u < v`), `pathPullback γ η` is interval-integrable. -/
theorem intervalIntegrable_pathPullback_of_contMDiffOn {γ : ℝ → Y} (η : HolomorphicOneForm E Y)
    {u v : ℝ} (huv : u < v) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc u v)) :
    IntervalIntegrable (pathPullback γ η) volume u v := by
  have : IsManifold 𝓘(ℝ, E) 1 Y := isManifold_real
  let f : ℝ → ℂ := fun t ↦ η (γ t) ((tangentSpaceCastModel 𝓘(ℂ, E) (γ t)).symm
    (tangentSpaceCastModel 𝓘(ℝ, E) (γ t)
      (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, E) γ (Icc u v) t)))
  have hf_cont : ContinuousOn f (Icc u v) := by
    intro t₀ ht₀; let e := extChartAt 𝓘(ℂ, E) (γ t₀); let s := Icc u v ∩ γ ⁻¹' e.source
    have hpre : ∀ t ∈ s, γ ⁻¹' e.source ∈ 𝓝[Icc u v] t := fun t ht ↦ (hγ.continuousOn t
      ht.1).preimage_mem_nhdsWithin ((isOpen_extChartAt_source (γ t₀)).mem_nhds ht.2)
    have hd_within : ContDiffOn ℝ 1 (e ∘ γ) s := by
      have hm := (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := γ t₀)).comp
        (hγ.mono inter_subset_left) fun _ hx ↦ by
          rw [← extChartAt_source (I := 𝓘(ℝ, E))]; exact hx.2
      simpa [s, e, contMDiffOn_iff_contDiffOn] using hm
    have huniq : UniqueDiffOn ℝ s := fun t ht ↦ (uniqueDiffOn_Icc huv t ht.1).mono_nhds
      (le_of_eq (nhdsWithin_inter_of_mem' (hpre t ht)).symm)
    have hfeq : EqOn f (fun t ↦ η.inChartAt (γ t₀) (e (γ t)) (derivWithin (e ∘ γ) s t)) s :=
      fun t ht ↦ by
      have hd_eγ :=
        (hd_within.differentiableOn one_ne_zero t ht).hasFDerivWithinAt.hasDerivWithinAt
      have he_symmℂ := ((contMDiffOn_extChartAt_symm (γ t₀)).mdifferentiableOn
        WithTop.top_ne_zero _ (e.map_source ht.2)).mdifferentiableAt
        ((isOpen_extChartAt_target (γ t₀)).mem_nhds (e.map_source ht.2))
      have hcomp_mf : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e.symm ∘ (e ∘ γ)) s t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e (γ t))
            (derivWithin (e ∘ γ) s t))) :=
        ((mdifferentiableAt_restrictScalars_real he_symmℂ).hasMFDerivAt.comp_hasMFDerivWithinAt t
          (hd_eγ.hasFDerivWithinAt.hasMFDerivWithinAt :
            HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e ∘ γ) s t _)).congr_mfderiv
          (ContinuousLinearMap.ext fun r : ℝ ↦ by
            change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e (γ t))
                (r • (derivWithin (e ∘ γ) s t : TangentSpace 𝓘(ℝ, E) (e (γ t)))) =
              r • mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e (γ t)) (derivWithin (e ∘ γ) s t)
            exact map_smul _ r _)
      have hmf_γ := hcomp_mf.congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hr ↦ (e.left_inv hr.2).symm)
        (e.left_inv ht.2).symm
      have hvel_eq : TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, E) γ (Icc u v) t =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e (γ t)) (derivWithin (e ∘ γ) s t) := by
        rw [← TauCeti.Manifold.curveVelocityWithin_subset inter_subset_left (huniq t ht)
          (hγ.mdifferentiableOn one_ne_zero t ht.1),
          TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt hmf_γ (huniq t ht)]
      have hcast : ∀ {a b : Y} (_ : a = b) (w : E),
          η b ((tangentSpaceCastModel 𝓘(ℂ, E) b).symm w) =
          η a ((tangentSpaceCastModel 𝓘(ℂ, E) a).symm w) := by rintro a _ rfl w; rfl
      dsimp only [f]; rw [hvel_eq]
      change η (γ t) ((tangentSpaceCastModel 𝓘(ℂ, E) (γ t)).symm (tangentSpaceCastModel 𝓘(ℝ, E)
          (e.symm (e (γ t))) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e (γ t))
            (derivWithin (e ∘ γ) s t)))) = _
      rw [hcast (e.left_inv ht.2), mfderiv_restrictScalars_real he_symmℂ]; rfl
    have ht₀s : t₀ ∈ s := ⟨ht₀, mem_extChartAt_source (γ t₀)⟩
    have hcont_rhs := (((η.contDiffOn_chartExpr (γ t₀)).continuousOn.comp
      ((continuousOn_extChartAt (γ t₀)).comp (hγ.continuousOn.mono inter_subset_left)
        fun _ hx ↦ hx.2) fun _ hx ↦ e.map_source hx.2)).clm_apply
      (hd_within.derivWithin (m := 0) huniq le_rfl).continuousOn
    exact ((hcont_rhs t₀ ht₀s).congr (fun _ ht ↦ hfeq ht) (hfeq ht₀s)).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (hpre t₀ ht₀s))
  refine (hf_cont.intervalIntegrable_of_Icc huv.le).congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le huv.le]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton v)] with t htv ht_ioc
  simp only [f, pathPullback, TauCeti.Manifold.curveVelocityWithin_of_mem_nhds
    (Icc_mem_nhds ht_ioc.1 (lt_of_le_of_ne ht_ioc.2 htv))]

/-- `pathPullback γ η` is interval-integrable along any piecewise-`C¹` path `γ`. -/
theorem intervalIntegrable_pathPullback {γ : ℝ → Y} (η : HolomorphicOneForm E Y) {a b : ℝ}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ a b) :
    IntervalIntegrable (pathPullback γ η) volume a b :=
  hγ.induction_on (fun _ _ huv h ↦ intervalIntegrable_pathPullback_of_contMDiffOn η huv h)
    (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)

/-- Iterated path integral of a list of holomorphic `1`-forms `ws` along `γ` on `[0, t]`. -/
noncomputable def iteratedIntegralList (γ : ℝ → Y) : List (HolomorphicOneForm E Y) → ℝ → ℂ
  | [], _ => 1
  | η :: rest, t => ∫ s in (0 : ℝ)..t, pathPullback γ η s * iteratedIntegralList γ rest s

@[simp] theorem iteratedIntegralList_nil (γ : ℝ → Y) (t : ℝ) :
    iteratedIntegralList (E := E) γ [] t = 1 := rfl

@[simp] theorem iteratedIntegralList_cons (γ : ℝ → Y) (η : HolomorphicOneForm E Y)
    (rest : List (HolomorphicOneForm E Y)) (t : ℝ) :
    iteratedIntegralList γ (η :: rest) t =
      ∫ s in (0 : ℝ)..t, pathPullback γ η s * iteratedIntegralList γ rest s := rfl

@[simp] theorem iteratedIntegralList_zero (γ : ℝ → Y) (ws : List (HolomorphicOneForm E Y)) :
    iteratedIntegralList γ ws 0 = if ws = [] then 1 else 0 := by
  cases ws <;> simp [iteratedIntegralList_nil (E := E)]

/-- Along a piecewise-`C¹` path `γ` on `[0, 1]`, `iteratedIntegralList γ ws` is continuous. -/
theorem continuousOn_iteratedIntegralList {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1)
    (ws : List (HolomorphicOneForm E Y)) : ContinuousOn (iteratedIntegralList γ ws) (Icc 0 1) := by
  induction ws with
  | nil => exact continuousOn_const
  | cons η rest ih =>
    have hint := (intervalIntegrable_pathPullback η hγ).mul_continuousOn
      (uIcc_of_le (zero_le_one' ℝ) ▸ ih)
    have hfun : iteratedIntegralList γ (η :: rest) =
        fun t ↦ ∫ s in (0 : ℝ)..t, pathPullback γ η s * iteratedIntegralList γ rest s :=
      funext fun _ ↦ rfl
    rw [hfun]
    simpa only [uIcc_of_le (zero_le_one' ℝ)] using
      intervalIntegral.continuousOn_primitive_interval' hint
        (left_mem_uIcc : (0 : ℝ) ∈ [[0, 1]])

/-- Interval integrability of the iterated-integral integrand on any subinterval of `[0, 1]`. -/
theorem intervalIntegrable_iteratedList {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1)
    (η : HolomorphicOneForm E Y) (rest : List (HolomorphicOneForm E Y))
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ pathPullback γ η s * iteratedIntegralList γ rest s)
      volume a b :=
  ((intervalIntegrable_pathPullback η hγ).mul_continuousOn
    (uIcc_of_le (zero_le_one' ℝ) ▸ continuousOn_iteratedIntegralList hγ rest)).mono_set
    (uIcc_subset_uIcc (by simpa [uIcc_of_le (zero_le_one' ℝ)] using ha)
      (by simpa [uIcc_of_le (zero_le_one' ℝ)] using hb))

/-- Naturality of iterated integrals under holomorphic pullback. -/
theorem iteratedIntegralList_pullback {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ω Z]
    {φ : Y → Z} (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω φ) {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1)
    (ws : List (HolomorphicOneForm F Z)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedIntegralList γ (ws.map (HolomorphicOneForm.pullback hφ)) t =
      iteratedIntegralList (φ ∘ γ) ws t := by
  obtain ⟨S, hS_fin, hS⟩ := exists_finite_mdifferentiableAt hγ
  induction ws generalizing t with
  | nil => simp [iteratedIntegralList_nil (E := E), iteratedIntegralList_nil (E := F)]
  | cons η rest ih =>
    simp only [List.map_cons, iteratedIntegralList_cons]
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le ht.1]
    filter_upwards [compl_mem_ae_iff.mpr (hS_fin.measure_zero volume)] with s hs_not hs_ioc
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs_ioc.1.le, hs_ioc.2.trans ht.2⟩
    rw [pathPullback_pullback hφ η (hS s hs01 hs_not), ih hs01]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hadd := intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_apply] at hadd
    rw [hadd, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Time reversal negates the `1`-form path integral `iteratedIntegralList γ [η] 1`. -/
theorem iteratedIntegralList_pathReverse_singleton {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1)
    (η : HolomorphicOneForm E Y) :
    iteratedIntegralList (pathReverse γ) [η] 1 = -iteratedIntegralList γ [η] 1 := by
  obtain ⟨S, hS_fin, hS⟩ := exists_finite_mdifferentiableAt hγ
  have hS_pre : ((fun s : ℝ ↦ 1 - s) ⁻¹' S).Finite :=
    hS_fin.preimage (show Function.Injective (fun s : ℝ ↦ 1 - s) from fun _ _ h ↦ by linarith).injOn
  simp only [iteratedIntegralList_cons, iteratedIntegralList_nil, mul_one]
  have hcongr : ∫ s in (0 : ℝ)..1, pathPullback (pathReverse γ) η s =
      ∫ s in (0 : ℝ)..1, -pathPullback γ η (1 - s) := by
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le zero_le_one]
    filter_upwards [compl_mem_ae_iff.mpr (hS_pre.measure_zero volume)] with s hs_not hs_ioc
    have hd : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1 : ℝ) s := (hasDerivAt_id s).const_sub (1 : ℝ)
    have hrev : pathReverse γ = γ ∘ fun x : ℝ ↦ 1 - x := rfl
    rw [hrev, pathPullback_comp_affine η hd
      (hS (1 - s) ⟨by linarith [hs_ioc.2], by linarith [hs_ioc.1]⟩ hs_not)]
    simp
  rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left]
  norm_num

private lemma iteratedIntegralList_concat_left {γ₁ γ₂ : ℝ → Y}
    (hγ₁ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ₁ 0 1)
    (ws : List (HolomorphicOneForm E Y)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    iteratedIntegralList (pathConcat γ₁ γ₂) ws t = iteratedIntegralList γ₁ ws (2 * t) := by
  obtain ⟨S₁, hS₁_fin, hS₁⟩ := exists_finite_mdifferentiableAt hγ₁
  have hS_pre : ((fun s : ℝ ↦ 2 * s) ⁻¹' S₁).Finite :=
    hS₁_fin.preimage (mul_right_injective₀ (by norm_num : (2 : ℝ) ≠ 0)).injOn
  induction ws generalizing t with
  | nil => simp [iteratedIntegralList_nil (E := E)]
  | cons η rest ih =>
    simp only [iteratedIntegralList_cons]
    have hcongr : ∫ s in (0 : ℝ)..t, pathPullback (pathConcat γ₁ γ₂) η s *
        iteratedIntegralList (pathConcat γ₁ γ₂) rest s = ∫ s in (0 : ℝ)..t, (2 : ℂ) *
          (pathPullback γ₁ η (2 * s) * iteratedIntegralList γ₁ rest (2 * s)) := by
      refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le ht.1]
      filter_upwards [compl_mem_ae_iff.mpr (hS_pre.measure_zero volume),
        compl_mem_ae_iff.mpr (measure_singleton (1 / 2 : ℝ))] with s hs_not hs_ne hs_ioc
      have hs_lt : s < 1 / 2 := lt_of_le_of_ne ((mem_Ioc.mp hs_ioc).2.trans ht.2) hs_ne
      have hev : pathConcat γ₁ γ₂ =ᶠ[𝓝 s] γ₁ ∘ fun u ↦ 2 * u := by
        filter_upwards [Iio_mem_nhds hs_lt] with u hu
        simp only [pathConcat, Function.comp_apply]
        split_ifs with h <;> first | rfl | linarith [mem_Iio.mp hu]
      have hcomp := pathPullback_comp_affine η (hasDerivAt_id s |>.const_mul 2)
        (hS₁ (2 * s) ⟨by linarith [(mem_Ioc.mp hs_ioc).1], by linarith [hs_lt]⟩ hs_not)
      have hpb : pathPullback (pathConcat γ₁ γ₂) η s = 2 * pathPullback γ₁ η (2 * s) := by
        have hpt : pathConcat γ₁ γ₂ s = γ₁ (2 * s) := by
          simp only [pathConcat]; split_ifs with h <;> first | rfl | linarith
        rw [pathPullback, hev.curveVelocity_eq, hpt]; simpa [pathPullback] using hcomp
      rw [hpb, ih ⟨(mem_Ioc.mp hs_ioc).1.le, hs_lt.le⟩]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    have := intervalIntegral.integral_comp_mul_left
      (fun u ↦ pathPullback γ₁ η u * iteratedIntegralList γ₁ rest u)
      (by norm_num : (2 : ℝ) ≠ 0) (a := (0 : ℝ)) (b := t)
    simpa [smul_eq_mul, mul_zero] using congrArg (fun z ↦ (2 : ℂ) * z) this

/-- **Chen's path-concatenation formula** on `[1/2, 1]`. -/
theorem iteratedIntegralList_concat_right {γ₁ γ₂ : ℝ → Y}
    (hγ₁ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ₁ 0 1)
    (hγ₂ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ₂ 0 1)
    (hjoin : γ₁ 1 = γ₂ 0) (ws : List (HolomorphicOneForm E Y))
    {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    iteratedIntegralList (pathConcat γ₁ γ₂) ws t =
      ∑ k ∈ Finset.range (ws.length + 1),
        iteratedIntegralList γ₂ (ws.take k) (2 * t - 1) *
          iteratedIntegralList γ₁ (ws.drop k) 1 := by
  have hγ := isPiecewiseContMDiffOn_pathConcat hγ₁ hγ₂ hjoin
  obtain ⟨S₂, hS₂_fin, hS₂⟩ := exists_finite_mdifferentiableAt hγ₂
  have hS_pre : ((fun s : ℝ ↦ 2 * s - 1) ⁻¹' S₂).Finite :=
    hS₂_fin.preimage (show Function.Injective (fun s : ℝ ↦ 2 * s - 1) from
      fun _ _ h ↦ by linarith).injOn
  induction ws generalizing t with
  | nil => simp [iteratedIntegralList_nil (E := E)]
  | cons η rest ih =>
    simp only [iteratedIntegralList_cons, List.length_cons]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (c := t)
      (intervalIntegrable_iteratedList hγ η rest (by norm_num) (by norm_num))
      (intervalIntegrable_iteratedList hγ η rest (by norm_num)
        ⟨by linarith [ht.1], ht.2⟩)).symm
    have hleft : (∫ s in (0 : ℝ)..(1 / 2), pathPullback (pathConcat γ₁ γ₂) η s *
        iteratedIntegralList (pathConcat γ₁ γ₂) rest s) =
        iteratedIntegralList γ₁ (η :: rest) 1 := by
      simpa using iteratedIntegralList_concat_left hγ₁ (γ₂ := γ₂) (η :: rest)
        (t := 1 / 2) ⟨by norm_num, le_rfl⟩
    have hcongr : ∫ s in (1 / 2 : ℝ)..t, pathPullback (pathConcat γ₁ γ₂) η s *
        iteratedIntegralList (pathConcat γ₁ γ₂) rest s =
        ∫ s in (1 / 2 : ℝ)..t, ∑ k ∈ Finset.range (rest.length + 1),
          ((2 : ℂ) * (pathPullback γ₂ η (2 * s - 1) *
            iteratedIntegralList γ₂ (rest.take k) (2 * s - 1))) *
            iteratedIntegralList γ₁ (rest.drop k) 1 := by
      refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le ht.1]
      filter_upwards [compl_mem_ae_iff.mpr (hS_pre.measure_zero volume)] with s hs_not hs_ioc
      have hs_gt : 1 / 2 < s := (mem_Ioc.mp hs_ioc).1
      have hev : pathConcat γ₁ γ₂ =ᶠ[𝓝 s] γ₂ ∘ fun u ↦ 2 * u - 1 := by
        filter_upwards [Ioi_mem_nhds hs_gt] with u hu
        simp only [pathConcat, Function.comp_apply]
        split_ifs with h <;> first | rfl | linarith [mem_Ioi.mp hu]
      have hcomp := pathPullback_comp_affine η ((hasDerivAt_id s |>.const_mul 2).sub_const 1)
        (hS₂ (2 * s - 1) ⟨by linarith [hs_gt], by linarith [(mem_Ioc.mp hs_ioc).2, ht.2]⟩
          hs_not)
      have hpb : pathPullback (pathConcat γ₁ γ₂) η s = 2 * pathPullback γ₂ η (2 * s - 1) := by
        have hpt : pathConcat γ₁ γ₂ s = γ₂ (2 * s - 1) := by
          simp only [pathConcat]; split_ifs with h <;> first | rfl | linarith
        rw [pathPullback, hev.curveVelocity_eq, hpt]; simpa [pathPullback] using hcomp
      rw [hpb, ih ⟨hs_gt.le, (mem_Ioc.mp hs_ioc).2.trans ht.2⟩, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hright : (∫ s in (1 / 2 : ℝ)..t, pathPullback (pathConcat γ₁ γ₂) η s *
        iteratedIntegralList (pathConcat γ₁ γ₂) rest s) =
        ∑ k ∈ Finset.range (rest.length + 1),
          iteratedIntegralList γ₂ (η :: rest.take k) (2 * t - 1) *
            iteratedIntegralList γ₁ (rest.drop k) 1 := by
      rw [hcongr, intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
        have hsub := intervalIntegral.integral_comp_mul_sub
          (fun u ↦ pathPullback γ₂ η u * iteratedIntegralList γ₂ (rest.take k) u)
          (by norm_num : (2 : ℝ) ≠ 0) (1 : ℝ) (a := (1 / 2 : ℝ)) (b := t)
        have hsub' : (∫ s in (1 / 2 : ℝ)..t, pathPullback γ₂ η (2 * s - 1) *
            iteratedIntegralList γ₂ (rest.take k) (2 * s - 1)) =
            (2⁻¹ : ℂ) * iteratedIntegralList γ₂ (η :: rest.take k) (2 * t - 1) := by
          simpa [smul_eq_mul, mul_comm, mul_assoc] using hsub
        rw [hsub', ← mul_assoc]; norm_num
      · intro k _
        have hint2 : IntervalIntegrable (fun u ↦ pathPullback γ₂ η u *
            iteratedIntegralList γ₂ (rest.take k) u)
            volume (2 * (1 / 2 : ℝ) - 1) (2 * t - 1) := by
          simpa using intervalIntegrable_iteratedList hγ₂ η (rest.take k)
            (a := 0) (b := 2 * t - 1) (by norm_num) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hcomp2 := ((hint2.comp_sub_right (1 : ℝ)).comp_mul_left (c := (2 : ℝ))).const_mul
          (2 : ℂ)
        have hcomp2' : IntervalIntegrable (fun x ↦ (2 : ℂ) *
            (pathPullback γ₂ η (2 * x - 1) * iteratedIntegralList γ₂ (rest.take k) (2 * x - 1)))
            volume (1 / 2) t := by convert hcomp2 using 1 <;> norm_num
        exact hcomp2'.mul_const _
    rw [hsplit, hleft, hright]; conv_rhs => rw [Finset.sum_range_succ']
    simp [iteratedIntegralList_nil (E := E), add_comm]

/-- **Chen's path-concatenation identity** at `t = 1`. -/
theorem iteratedIntegralList_chen_concat {γ₁ γ₂ : ℝ → Y}
    (hγ₁ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ₁ 0 1)
    (hγ₂ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ₂ 0 1)
    (hjoin : γ₁ 1 = γ₂ 0) (ws : List (HolomorphicOneForm E Y)) :
    iteratedIntegralList (pathConcat γ₁ γ₂) ws 1 =
      ∑ k ∈ Finset.range (ws.length + 1),
        iteratedIntegralList γ₂ (ws.take k) 1 * iteratedIntegralList γ₁ (ws.drop k) 1 := by
  have := iteratedIntegralList_concat_right hγ₁ hγ₂ hjoin ws (t := 1) ⟨by norm_num, le_rfl⟩
  norm_num at this; exact this

/-- **Sub-interval Chen formula**: splitting `iteratedIntegralList γ ws` at `t₀ < t₁`. -/
theorem iteratedIntegralList_subinterval_chen {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ ≤ 1)
    (ws : List (HolomorphicOneForm E Y)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    iteratedIntegralList γ ws (t₀ + u * (t₁ - t₀)) =
      ∑ k ∈ Finset.range (ws.length + 1),
        iteratedIntegralList (fun s ↦ γ (t₀ + s * (t₁ - t₀))) (ws.take k) u *
          iteratedIntegralList γ (ws.drop k) t₀ := by
  let d : ℝ := t₁ - t₀
  have hd : 0 < d := sub_pos.mpr ht₀₁
  let seg : ℝ → Y := fun s ↦ γ (t₀ + s * d)
  have hseg : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 seg 0 1 := by
    have hre := isPiecewiseContMDiffOn_affine_pos (E := E) (γ := γ) (a := d) (b := t₀)
      (u := 0) (v := 1) hd (by simpa [d, add_comm] using hγ.mono ht₀ ht₀₁ ht₁)
    exact hre.congr fun t _ ↦ by simp [seg, mul_comm, add_comm]
  obtain ⟨S, hS_fin, hS⟩ := exists_finite_mdifferentiableAt hγ
  have hS_pre : ((fun r : ℝ ↦ t₀ + r * d) ⁻¹' S).Finite :=
    hS_fin.preimage (show Function.Injective (fun r : ℝ ↦ t₀ + r * d) from
      fun _ _ h ↦ mul_right_cancel₀ hd.ne' (add_left_cancel h)).injOn
  induction ws generalizing u with
  | nil => simp [iteratedIntegralList_nil (E := E)]
  | cons η rest ih =>
    simp only [iteratedIntegralList_cons, List.length_cons]
    have ht01 : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀, ht₀₁.le.trans ht₁⟩
    have htu01 : t₀ + u * d ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := t₀)
      (c := t₀ + u * d) (intervalIntegrable_iteratedList hγ η rest (by norm_num) ht01)
      (intervalIntegrable_iteratedList hγ η rest ht01 htu01)).symm
    have hsub_var : (∫ s in t₀..(t₀ + u * d),
        pathPullback γ η s * iteratedIntegralList γ rest s) =
        ∫ r in (0 : ℝ)..u, (d : ℂ) *
          (pathPullback γ η (t₀ + r * d) * iteratedIntegralList γ rest (t₀ + r * d)) := by
      have hc := intervalIntegral.integral_comp_mul_add
        (fun s ↦ pathPullback γ η s * iteratedIntegralList γ rest s)
        hd.ne' t₀ (a := (0 : ℝ)) (b := u)
      have hc' : (∫ r in (0 : ℝ)..u,
          pathPullback γ η (d * r + t₀) * iteratedIntegralList γ rest (d * r + t₀)) =
          (d : ℂ)⁻¹ * ∫ s in t₀..(t₀ + u * d),
            pathPullback γ η s * iteratedIntegralList γ rest s := by
        simpa [smul_eq_mul, mul_comm, add_comm] using hc
      rw [intervalIntegral.integral_const_mul]
      have hfun : (fun r ↦ pathPullback γ η (t₀ + r * d) *
          iteratedIntegralList γ rest (t₀ + r * d)) =
          (fun r ↦ pathPullback γ η (d * r + t₀) *
            iteratedIntegralList γ rest (d * r + t₀)) := by ext r; ring_nf
      rw [hfun, hc', ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne'), one_mul]
    have hcongr : (∫ r in (0 : ℝ)..u, (d : ℂ) *
        (pathPullback γ η (t₀ + r * d) * iteratedIntegralList γ rest (t₀ + r * d))) =
        ∫ r in (0 : ℝ)..u, ∑ k ∈ Finset.range (rest.length + 1),
          (pathPullback seg η r * iteratedIntegralList seg (rest.take k) r) *
            iteratedIntegralList γ (rest.drop k) t₀ := by
      refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hu.1]
      filter_upwards [compl_mem_ae_iff.mpr (hS_pre.measure_zero volume)] with r hr_not hr_ioc
      have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨hr_ioc.1.le, hr_ioc.2.trans hu.2⟩
      have hφ_d : HasDerivAt (fun x : ℝ ↦ t₀ + x * d) d r := by
        simpa using (hasDerivAt_id r |>.mul_const d).const_add t₀
      have hpb : pathPullback seg η r = (d : ℂ) * pathPullback γ η (t₀ + r * d) :=
        pathPullback_comp_affine η hφ_d (hS (t₀ + r * d)
          ⟨by nlinarith [hr01.1], by nlinarith [hr01.2]⟩ hr_not)
      rw [ih hr01, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hpb]; ring
    rw [hsplit, hsub_var, hcongr, intervalIntegral_finset_sum]
    · conv_rhs => rw [Finset.sum_range_succ']
      simp only [List.take_zero, List.drop_zero, iteratedIntegralList_nil (E := E), one_mul,
        List.take_succ_cons, List.drop_succ_cons, iteratedIntegralList_cons, add_comm]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_mul_const]
    · intro k _
      exact (intervalIntegrable_iteratedList hseg η (rest.take k) (by norm_num) hu).mul_const _

/-! ### Multilinear tensor-power extension of iterated integrals -/

/-- Recursive integral fold used to establish multilinearity of iterated integrals. -/
def foldIntegralList (f : HolomorphicOneForm E Y → ℝ → ℂ) :
    List (HolomorphicOneForm E Y) → ℝ → ℂ
  | [], _ => 1
  | η :: rest, t => ∫ s in (0 : ℝ)..t, f η s * foldIntegralList f rest s

private lemma continuousOn_foldIntegralList {f : HolomorphicOneForm E Y → ℝ → ℂ}
    (hf : ∀ η, IntervalIntegrable (f η) volume 0 1) (ws : List (HolomorphicOneForm E Y)) :
    ContinuousOn (foldIntegralList f ws) (Icc 0 1) := by
  induction ws with
  | nil => exact continuousOn_const
  | cons η rest ih =>
    have hint := (hf η).mul_continuousOn (uIcc_of_le (zero_le_one' ℝ) ▸ ih)
    have hfun : foldIntegralList f (η :: rest) =
        fun t ↦ ∫ s in (0 : ℝ)..t, f η s * foldIntegralList f rest s := funext fun _ ↦ rfl
    rw [hfun]
    simpa only [uIcc_of_le (zero_le_one' ℝ)] using
      intervalIntegral.continuousOn_primitive_interval' hint
        (left_mem_uIcc : (0 : ℝ) ∈ [[0, 1]])

private lemma intervalIntegrable_foldIntegralList {f : HolomorphicOneForm E Y → ℝ → ℂ}
    (hf : ∀ η, IntervalIntegrable (f η) volume 0 1) (η : HolomorphicOneForm E Y)
    (rest : List (HolomorphicOneForm E Y)) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ f η s * foldIntegralList f rest s) volume a b :=
  ((hf η).mul_continuousOn (uIcc_of_le (zero_le_one' ℝ) ▸
    continuousOn_foldIntegralList hf rest)).mono_set
    (uIcc_subset_uIcc (by simpa [uIcc_of_le zero_le_one] using ha)
      (by simpa [uIcc_of_le zero_le_one] using hb))

/-- Additivity in each slot of `foldIntegralList` when `f` is additive and integrable. -/
theorem foldIntegralList_ofFn_update_add {f : HolomorphicOneForm E Y → ℝ → ℂ}
    (hf : ∀ η, IntervalIntegrable (f η) volume 0 1)
    (hf_add : ∀ η₁ η₂ s, f (η₁ + η₂) s = f η₁ s + f η₂ s) :
    ∀ (w : ℕ) (ws : Fin w → HolomorphicOneForm E Y) (i : Fin w)
      (η₁ η₂ : HolomorphicOneForm E Y) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      foldIntegralList f (List.ofFn (Function.update ws i (η₁ + η₂))) t =
        foldIntegralList f (List.ofFn (Function.update ws i η₁)) t +
          foldIntegralList f (List.ofFn (Function.update ws i η₂)) t
  | 0, _, i, _, _, _, _ => Fin.elim0 i
  | n + 1, ws, i, η₁, η₂, t, ht => by
    classical
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    cases i using Fin.cases with
    | zero =>
      simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _),
        foldIntegralList, hf_add, add_mul]
      exact intervalIntegral.integral_add
        (intervalIntegrable_foldIntegralList hf η₁ _ (by norm_num) ht)
        (intervalIntegrable_foldIntegralList hf η₂ _ (by norm_num) ht)
    | succ j =>
      simp only [Function.update_of_ne (Fin.succ_ne_zero _).symm, foldIntegralList]
      have hupd : ∀ η, (fun k : Fin n ↦ Function.update ws j.succ η k.succ) =
          Function.update (fun k : Fin n ↦ ws k.succ) j η := fun η ↦ by
        ext k; simp [Function.update_apply, Fin.succ_inj]
      simp only [hupd]
      have hcongr : ∫ s in (0 : ℝ)..t, f (ws 0) s * foldIntegralList f
          (List.ofFn (Function.update (fun k ↦ ws k.succ) j (η₁ + η₂))) s =
          ∫ s in (0 : ℝ)..t, f (ws 0) s * foldIntegralList f
            (List.ofFn (Function.update (fun k ↦ ws k.succ) j η₁)) s +
            f (ws 0) s * foldIntegralList f
              (List.ofFn (Function.update (fun k ↦ ws k.succ) j η₂)) s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        rw [foldIntegralList_ofFn_update_add hf hf_add n _ j η₁ η₂ s
          ⟨hs.1, hs.2.trans ht.2⟩, mul_add]
      rw [hcongr]
      exact intervalIntegral.integral_add
        (intervalIntegrable_foldIntegralList hf (ws 0) _ (by norm_num) ht)
        (intervalIntegrable_foldIntegralList hf (ws 0) _ (by norm_num) ht)

/-- Homogeneity in each slot of `foldIntegralList` when `f` is `ℂ`-homogeneous and integrable. -/
theorem foldIntegralList_ofFn_update_smul {f : HolomorphicOneForm E Y → ℝ → ℂ}
    (hf : ∀ η, IntervalIntegrable (f η) volume 0 1)
    (hf_smul : ∀ c η s, f (c • η) s = c * f η s) :
    ∀ (w : ℕ) (ws : Fin w → HolomorphicOneForm E Y) (i : Fin w) (c : ℂ)
      (η : HolomorphicOneForm E Y) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      foldIntegralList f (List.ofFn (Function.update ws i (c • η))) t =
        c * foldIntegralList f (List.ofFn (Function.update ws i η)) t
  | 0, _, i, _, _, _, _ => Fin.elim0 i
  | n + 1, ws, i, c, η, t, ht => by
    classical
    rw [List.ofFn_succ, List.ofFn_succ]
    cases i using Fin.cases with
    | zero =>
      simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _),
        foldIntegralList, hf_smul, mul_assoc, intervalIntegral.integral_const_mul]
    | succ j =>
      simp only [Function.update_of_ne (Fin.succ_ne_zero _).symm, foldIntegralList]
      have hupd : ∀ η', (fun k : Fin n ↦ Function.update ws j.succ η' k.succ) =
          Function.update (fun k : Fin n ↦ ws k.succ) j η' := fun η' ↦ by
        ext k; simp [Function.update_apply, Fin.succ_inj]
      simp only [hupd]
      have hcongr : ∫ s in (0 : ℝ)..t, f (ws 0) s * foldIntegralList f
          (List.ofFn (Function.update (fun k ↦ ws k.succ) j (c • η))) s =
          ∫ s in (0 : ℝ)..t, c * (f (ws 0) s * foldIntegralList f
            (List.ofFn (Function.update (fun k ↦ ws k.succ) j η)) s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        rw [foldIntegralList_ofFn_update_smul hf hf_smul n _ j c η s
          ⟨hs.1, hs.2.trans ht.2⟩]; ring
      rw [hcongr, intervalIntegral.integral_const_mul]

private lemma iteratedIntegralList_eq_fold (γ : ℝ → Y) (ws : List (HolomorphicOneForm E Y))
    (t : ℝ) : iteratedIntegralList γ ws t = foldIntegralList (pathPullback γ) ws t := by
  induction ws generalizing t <;> simp [foldIntegralList, *]

/-- Iterated path integral as a `ℂ`-linear functional on `⨂[ℂ]^w (HolomorphicOneForm E Y)`. -/
def iteratedIntegralTensor {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1) (w : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (⨂[ℂ]^w (HolomorphicOneForm E Y)) →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift
    { toFun := fun ws ↦ iteratedIntegralList γ (List.ofFn ws) t
      map_update_add' := fun {_} ws i η₁ η₂ ↦ by
        simp only [iteratedIntegralList_eq_fold]
        convert foldIntegralList_ofFn_update_add (fun η ↦ intervalIntegrable_pathPullback η hγ)
          (pathPullback_add γ) w ws i η₁ η₂ t ht
      map_update_smul' := fun {_} ws i c η ↦ by
        simp only [iteratedIntegralList_eq_fold, smul_eq_mul]
        convert foldIntegralList_ofFn_update_smul (fun η ↦ intervalIntegrable_pathPullback η hγ)
          (fun c η s ↦ pathPullback_smul γ c η s) w ws i c η t ht }

@[simp] theorem iteratedIntegralTensor_tprod {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1) (w : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ws : Fin w → HolomorphicOneForm E Y) :
    iteratedIntegralTensor hγ w ht (PiTensorProduct.tprod ℂ ws) =
      iteratedIntegralList γ (List.ofFn ws) t :=
  PiTensorProduct.lift.tprod ws

/-- Iterated path integral as a `ℂ`-linear functional on `⨁ w, ⨂[ℂ]^w H`. -/
def iteratedIntegralPath {H : Submodule ℂ (HolomorphicOneForm E Y)} {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (⨁ w : ℕ, ⨂[ℂ]^w H) →ₗ[ℂ] ℂ :=
  DirectSum.toModule ℂ ℕ ℂ fun w ↦
    (iteratedIntegralTensor hγ w ht).comp (PiTensorProduct.map fun _ : Fin w ↦ H.subtype)

@[simp] theorem iteratedIntegralPath_of {H : Submodule ℂ (HolomorphicOneForm E Y)} {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (w : ℕ) (ws : Fin w → H) :
    iteratedIntegralPath hγ ht (DirectSum.of (fun w ↦ ⨂[ℂ]^w H) w (PiTensorProduct.tprod ℂ ws)) =
      iteratedIntegralList γ (List.ofFn fun i ↦ (ws i : HolomorphicOneForm E Y)) t := by
  change (DirectSum.toModule ℂ ℕ ℂ _) (DirectSum.lof ℂ ℕ (fun w ↦ ⨂[ℂ]^w H) w
    (PiTensorProduct.tprod ℂ ws)) = _
  rw [DirectSum.toModule_lof]; simp

end IteratedIntegrals

end Complex
