module

public import PaperLib.Analysis.Microlocal.ManifoldWaveFront
public import PaperLib.Geometry.PseudoRiemannian.VolumeDensity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.Support

import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Distributions, Singular Support, and Wavefront Sets on Smooth Manifolds

This module develops a chart-based theory of complex-valued distributions on smooth boundaryless
finite-dimensional Hausdorff manifolds `M` modeled on `I : ModelWithCorners ℝ E H`, built directly
upon `Distribution` (`𝓓'(Ω, ℂ)`), `Distribution.singularSupport`, `Distribution.waveFrontSet`,
and `TauCeti.CotangentBundle I M`:

1. **Chart test-function transport and smooth compactly supported test functions**:
   - `Microlocal.chartTargetOpens I α`: the open target `(extChartAt I α).target : Opens E`.
   - `Microlocal.chartPushforwardTest α φ`: extension by zero of `φ ∘ extChartAt I α` from
     `(extChartAt I α).source` to `M`, proved smooth and compactly supported when `[T2Space M]`.
   - `Microlocal.ManifoldTestFun I M`: bundled smooth compactly supported complex-valued test
     functions on `M`, with `AddCommGroup`, `Module ℂ`, `smulSmooth`, and `ofChartTest`.
2. **Manifold distributions and canonical constructors**:
   - `Microlocal.ManifoldDist I M`: `ℂ`-linear functionals `toLinearMap` paired with compatible
     chart representatives `inChart α : 𝓓'(chartTargetOpens I α, ℂ)`, uniquely determined by
     `toLinearMap` (`ManifoldDist.ext`).
   - `Microlocal.ManifoldDist.smulSmooth`, `Microlocal.ManifoldDist.delta`, and
     `Microlocal.ManifoldDist.ofContinuousFun`: multiplication by smooth functions, Dirac point
     masses, and regular distributions induced by continuous functions with respect to a smooth
     nondegenerate metric volume measure `g.volume`.
3. **Support, singular support, and wavefront set on `CotangentBundle I M`**:
   - `Microlocal.chartCovectorToVec`, `Microlocal.ManifoldDist.dsupport`,
     `Microlocal.ManifoldDist.IsSmoothNear`, `Microlocal.ManifoldDist.singularSupport`, and
     `Microlocal.ManifoldDist.waveFrontSet`.
   - Conicity (`waveFrontSet_subset_punctured`, `isCone_waveFrontSet`), Hörmander's manifold
     projection theorem (`proj_image_waveFrontSet`), algebraic and smooth-multiplier inclusions,
     exact computations for `delta` and smooth densities, and `EuclideanSpace ℝ (Fin 2)` witnesses.

## Main declarations

* `Microlocal.chartTargetOpens`, `Microlocal.chartPushforwardTest`, `Microlocal.ManifoldTestFun`,
  `Microlocal.ManifoldTestFun.smulSmooth`, `Microlocal.ManifoldTestFun.ofChartTest`.
* `Microlocal.ManifoldDist`, `Microlocal.ManifoldDist.ext`,
  `Microlocal.ManifoldDist.smulSmooth`, `Microlocal.ManifoldDist.delta`,
  `Microlocal.chartHaarFactor`, `Microlocal.ManifoldDist.ofContinuousFun`.
* `Microlocal.chartCovectorToVec`, `Microlocal.ManifoldDist.dsupport`,
  `Microlocal.ManifoldDist.mem_dsupport_iff_forall_nhds`,
  `Microlocal.ManifoldDist.IsSmoothNear`, `Microlocal.ManifoldDist.singularSupport`,
  `Microlocal.ManifoldDist.waveFrontSet`.
* `Microlocal.ManifoldDist.waveFrontSet_subset_punctured`,
  `Microlocal.ManifoldDist.isCone_waveFrontSet`,
  `Microlocal.ManifoldDist.proj_image_waveFrontSet`,
  `Microlocal.ManifoldDist.singularSupport_subset_dsupport`,
  `Microlocal.ManifoldDist.waveFrontSet_smulSmooth_subset`,
  `Microlocal.ManifoldDist.waveFrontSet_delta`,
  `Microlocal.ManifoldDist.singularSupport_delta`,
  `Microlocal.ManifoldDist.dsupport_delta`,
  `Microlocal.ManifoldDist.waveFrontSet_ofContinuousFun_eq_empty`,
  `Microlocal.ManifoldDist.singularSupport_ofContinuousFun_eq_empty`.
* `Microlocal.euclideanTwo_smoothConst_waveFrontSet_eq_empty`,
  `Microlocal.euclideanTwo_delta_waveFrontSet_witness`.
-/

public section

noncomputable section

open Bundle Complex Filter Function MeasureTheory Set TestFunction TopologicalSpace
open TauCeti (CotangentBundle)
open TauCeti.Manifold (ContMDiffNondegenerateMetric)
open scoped ContDiff Distributions Manifold RealInnerProductSpace Topology

namespace Microlocal

/-! ### 1. Chart coordinate domains and test-function transport -/

section ChartTransport

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The open target `(extChartAt I α).target` of the extended chart at `α`, packaged as
`Opens E`. -/
@[expose] def chartTargetOpens (α : M) : Opens E :=
  ⟨(extChartAt I α).target, isOpen_extChartAt_target α⟩

/-- Definitional equation for `Microlocal.chartTargetOpens`. -/
theorem chartTargetOpens_def (α : M) :
    chartTargetOpens I α = ⟨(extChartAt I α).target, isOpen_extChartAt_target α⟩ :=
  rfl

/-- The underlying set of `chartTargetOpens I α` is `(extChartAt I α).target`. -/
@[simp, grind =]
theorem coe_chartTargetOpens (α : M) :
    ((chartTargetOpens I α : Opens E) : Set E) = (extChartAt I α).target :=
  rfl

/-- Membership characterization for `chartTargetOpens I α`. -/
theorem mem_chartTargetOpens_iff {α : M} {y : E} :
    y ∈ chartTargetOpens I α ↔ y ∈ (extChartAt I α).target :=
  Iff.rfl

variable {I}

/-- Pushforward of a chart test function `φ : 𝓓(chartTargetOpens I α, ℂ)` to `M` by extending
`φ ∘ extChartAt I α` by zero outside `(extChartAt I α).source`. -/
@[expose] def chartPushforwardTest (α : M) (φ : 𝓓(chartTargetOpens I α, ℂ)) (x : M) : ℂ :=
  (extChartAt I α).source.indicator (fun z ↦ φ (extChartAt I α z)) x

/-- Definitional equation for `Microlocal.chartPushforwardTest`. -/
theorem chartPushforwardTest_def (α : M) (φ : 𝓓(chartTargetOpens I α, ℂ)) :
    chartPushforwardTest α φ =
      (extChartAt I α).source.indicator (fun z ↦ φ (extChartAt I α z)) :=
  rfl

/-- Pointwise evaluation of `chartPushforwardTest`. -/
@[simp, grind =]
theorem chartPushforwardTest_apply (α : M) (φ : 𝓓(chartTargetOpens I α, ℂ)) (x : M) :
    chartPushforwardTest α φ x =
      (extChartAt I α).source.indicator (fun z ↦ φ (extChartAt I α z)) x :=
  rfl

/-- On `(extChartAt I α).source`, `chartPushforwardTest α φ` evaluates `φ ∘ extChartAt I α`. -/
theorem chartPushforwardTest_apply_of_mem {α : M} (φ : 𝓓(chartTargetOpens I α, ℂ))
    {x : M} (hx : x ∈ (extChartAt I α).source) :
    chartPushforwardTest α φ x = φ (extChartAt I α x) := by
  rw [chartPushforwardTest_apply, Set.indicator_of_mem hx]

/-- Outside `(extChartAt I α).source`, `chartPushforwardTest α φ` vanishes. -/
theorem chartPushforwardTest_apply_of_notMem {α : M} (φ : 𝓓(chartTargetOpens I α, ℂ))
    {x : M} (hx : x ∉ (extChartAt I α).source) :
    chartPushforwardTest α φ x = 0 := by
  rw [chartPushforwardTest_apply, Set.indicator_of_notMem hx]

/-- Evaluating `chartPushforwardTest α φ` at `(extChartAt I α).symm y` recovers `φ y` on the
chart target. -/
theorem chartPushforwardTest_apply_symm {α : M} (φ : 𝓓(chartTargetOpens I α, ℂ))
    {y : E} (hy : y ∈ (extChartAt I α).target) :
    chartPushforwardTest α φ ((extChartAt I α).symm y) = φ y := by
  rw [chartPushforwardTest_apply_of_mem φ ((extChartAt I α).map_target hy),
    (extChartAt I α).right_inv hy]

/-- Pushing forward the zero chart test function yields the zero function. -/
@[simp]
theorem chartPushforwardTest_zero (α : M) :
    chartPushforwardTest (I := I) α 0 = 0 := by
  ext x
  simp

/-- `chartPushforwardTest` is additive in the chart test function. -/
theorem chartPushforwardTest_add (α : M) (φ ψ : 𝓓(chartTargetOpens I α, ℂ)) :
    chartPushforwardTest α (φ + ψ) = chartPushforwardTest α φ + chartPushforwardTest α ψ := by
  ext x
  simp [Set.indicator_add]

/-- `chartPushforwardTest` commutes with complex scalar multiplication. -/
theorem chartPushforwardTest_smul (α : M) (c : ℂ) (φ : 𝓓(chartTargetOpens I α, ℂ)) :
    chartPushforwardTest α (c • φ) = c • chartPushforwardTest α φ := by
  ext x
  by_cases hx : x ∈ (extChartAt I α).source
  · simp only [Pi.smul_apply, smul_eq_mul, chartPushforwardTest_apply_of_mem _ hx,
      smul_apply]
  · simp only [Pi.smul_apply, smul_eq_mul, chartPushforwardTest_apply_of_notMem _ hx, mul_zero]

section HausdorffSupport

variable [T2Space M]

/-- The topological support of `chartPushforwardTest α φ` is contained in the compact image
`(extChartAt I α).symm '' tsupport φ`, hence inside `(extChartAt I α).source`. -/
theorem tsupport_chartPushforwardTest_subset_image (α : M) (φ : 𝓓(chartTargetOpens I α, ℂ)) :
    tsupport (chartPushforwardTest α φ) ⊆ (extChartAt I α).symm '' tsupport φ := by
  have hKc : IsCompact ((extChartAt I α).symm '' tsupport φ) :=
    φ.hasCompactSupport.image_of_continuousOn
      ((continuousOn_extChartAt_symm α).mono φ.tsupport_subset)
  refine closure_minimal (fun x hx ↦ ?_) hKc.isClosed
  by_cases hx_src : x ∈ (extChartAt I α).source
  · have hφ_ne : φ (extChartAt I α x) ≠ 0 := by
      have hx' : (extChartAt I α).source.indicator (fun z ↦ φ (extChartAt I α z)) x ≠ 0 := hx
      rwa [Set.indicator_of_mem hx_src] at hx'
    exact ⟨extChartAt I α x, subset_tsupport _ hφ_ne, (extChartAt I α).left_inv hx_src⟩
  · exact absurd (chartPushforwardTest_apply_of_notMem φ hx_src) hx

/-- The topological support of `chartPushforwardTest α φ` lies in `(extChartAt I α).source`. -/
theorem tsupport_chartPushforwardTest_subset (α : M) (φ : 𝓓(chartTargetOpens I α, ℂ)) :
    tsupport (chartPushforwardTest α φ) ⊆ (extChartAt I α).source :=
  (tsupport_chartPushforwardTest_subset_image α φ).trans fun _ ⟨_, hy, hxy⟩ ↦
    hxy ▸ (extChartAt I α).map_target (φ.tsupport_subset hy)

/-- `chartPushforwardTest α φ` has compact support on any Hausdorff manifold. -/
theorem hasCompactSupport_chartPushforwardTest (α : M) (φ : 𝓓(chartTargetOpens I α, ℂ)) :
    HasCompactSupport (chartPushforwardTest α φ) :=
  (φ.hasCompactSupport.image_of_continuousOn
    ((continuousOn_extChartAt_symm α).mono φ.tsupport_subset)).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_chartPushforwardTest_subset_image α φ)

/-- `chartPushforwardTest α φ` is globally smooth on `M`. -/
theorem contMDiff_chartPushforwardTest [IsManifold I ∞ M]
    (α : M) (φ : 𝓓(chartTargetOpens I α, ℂ)) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (chartPushforwardTest α φ) := by
  intro x
  by_cases hx : x ∈ (extChartAt I α).source
  · have h_ev : chartPushforwardTest α φ =ᶠ[𝓝 x] fun z ↦ φ (extChartAt I α z) :=
      Filter.eventually_of_mem ((isOpen_extChartAt_source α).mem_nhds hx) fun z hz ↦
        chartPushforwardTest_apply_of_mem φ hz
    have hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (φ : E → ℂ) (extChartAt I α x) :=
      (φ.contDiff.contMDiff.of_le (by simp)).contMDiffAt
    have he : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I α) x :=
      (contMDiffOn_extChartAt (I := I) (n := ∞) (x := α)).contMDiffAt
        ((chartAt H α).open_source.mem_nhds (by simpa [extChartAt_source I] using hx))
    exact (hφ.comp x he).congr_of_eventuallyEq h_ev
  · have hx_not : x ∉ tsupport (chartPushforwardTest α φ) :=
      fun h ↦ hx (tsupport_chartPushforwardTest_subset α φ h)
    exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hx_not)

end HausdorffSupport

end ChartTransport

/-! ### 2. Smooth compactly supported test functions on `M` -/

section TestFun

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth compactly supported complex-valued test functions on a manifold `M`. -/
structure ManifoldTestFun where
  /-- The underlying complex-valued function on `M`. -/
  protected toFun : M → ℂ
  /-- Smoothness on `M`. -/
  protected contMDiff' : ContMDiff I 𝓘(ℝ, ℂ) ∞ toFun
  /-- Compactness of the topological support. -/
  protected hasCompactSupport' : HasCompactSupport toFun

variable {I M}

namespace ManifoldTestFun

instance : FunLike (ManifoldTestFun I M) M ℂ where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

/-- Extensionality for `ManifoldTestFun`. -/
@[ext]
theorem ext {φ ψ : ManifoldTestFun I M} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  DFunLike.ext _ _ h

/-- Coercion to functions agrees with `toFun`. -/
@[simp]
theorem toFun_eq_coe (φ : ManifoldTestFun I M) : φ.toFun = φ :=
  rfl

protected theorem contMDiff (φ : ManifoldTestFun I M) : ContMDiff I 𝓘(ℝ, ℂ) ∞ φ :=
  φ.contMDiff'

protected theorem continuous (φ : ManifoldTestFun I M) : Continuous φ :=
  φ.contMDiff.continuous

protected theorem hasCompactSupport (φ : ManifoldTestFun I M) : HasCompactSupport φ :=
  φ.hasCompactSupport'

instance : Zero (ManifoldTestFun I M) where
  zero := ⟨0, contMDiff_const, HasCompactSupport.zero⟩

instance : IsZeroApply (ManifoldTestFun I M) where

instance : Add (ManifoldTestFun I M) where
  add φ ψ := ⟨φ + ψ, φ.contMDiff.add ψ.contMDiff, φ.hasCompactSupport.add ψ.hasCompactSupport⟩

instance : IsAddApply (ManifoldTestFun I M) where

instance : Neg (ManifoldTestFun I M) where
  neg φ := ⟨-φ, φ.contMDiff.neg, φ.hasCompactSupport.neg⟩

instance : IsNegApply (ManifoldTestFun I M) where

instance : Sub (ManifoldTestFun I M) where
  sub φ ψ := ⟨φ - ψ, φ.contMDiff.sub ψ.contMDiff, φ.hasCompactSupport.sub ψ.hasCompactSupport⟩

instance : IsSubApply (ManifoldTestFun I M) where

instance {R : Type*} [Semiring R] [Module R ℂ] [SMulCommClass ℝ R ℂ] [ContinuousConstSMul R ℂ] :
    SMul R (ManifoldTestFun I M) where
  smul c φ :=
    let L : ℂ →L[ℝ] ℂ :=
      { toFun := fun z ↦ c • z
        map_add' := smul_add c
        map_smul' := fun r z ↦ (smul_comm r c z).symm
        cont := continuous_const_smul c }
    ⟨c • φ, L.contMDiff.comp φ.contMDiff, φ.hasCompactSupport.smul_left⟩

instance {R : Type*} [Semiring R] [Module R ℂ] [SMulCommClass ℝ R ℂ] [ContinuousConstSMul R ℂ] :
    IsSMulApply R (ManifoldTestFun I M) where
  smul_apply _ _ _ := rfl

instance : AddCommGroup (ManifoldTestFun I M) := fast_instance% FunLike.addCommGroup

instance {R : Type*} [Semiring R] [Module R ℂ] [SMulCommClass ℝ R ℂ] [ContinuousConstSMul R ℂ] :
    Module R (ManifoldTestFun I M) := fast_instance% FunLike.module

/-- Multiplication of a manifold test function by a globally smooth function `χ : M → ℂ`. -/
@[expose] def smulSmooth {χ : M → ℂ} (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ χ) (φ : ManifoldTestFun I M) :
    ManifoldTestFun I M where
  toFun x := χ x * φ x
  contMDiff' := ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp hχ).clm_apply φ.contMDiff
  hasCompactSupport' := φ.hasCompactSupport.mul_left

/-- Definitional equation for `ManifoldTestFun.smulSmooth`. -/
theorem smulSmooth_def {χ : M → ℂ} (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ χ) (φ : ManifoldTestFun I M) :
    (smulSmooth hχ φ : M → ℂ) = fun x ↦ χ x * φ x :=
  rfl

/-- Pointwise evaluation of `ManifoldTestFun.smulSmooth`. -/
@[simp, grind =]
theorem smulSmooth_apply {χ : M → ℂ} (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ χ)
    (φ : ManifoldTestFun I M) (x : M) :
    smulSmooth hχ φ x = χ x * φ x :=
  rfl

theorem smulSmooth_add {χ : M → ℂ} (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ χ)
    (φ ψ : ManifoldTestFun I M) :
    smulSmooth hχ (φ + ψ) = smulSmooth hχ φ + smulSmooth hχ ψ := by
  ext x
  simp [mul_add]

theorem smulSmooth_smul {χ : M → ℂ} (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ χ)
    (c : ℂ) (φ : ManifoldTestFun I M) :
    smulSmooth hχ (c • φ) = c • smulSmooth hχ φ := by
  ext x
  simp [mul_left_comm]

/-- A smooth compactly supported chart test function `φ : 𝓓(chartTargetOpens I α, ℂ)` viewed as a
global test function on `M`. -/
@[expose] def ofChartTest [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    (α : M) (φ : 𝓓(chartTargetOpens I α, ℂ)) : ManifoldTestFun I M where
  toFun := chartPushforwardTest α φ
  contMDiff' := contMDiff_chartPushforwardTest α φ
  hasCompactSupport' := hasCompactSupport_chartPushforwardTest α φ

/-- Definitional equation for `ManifoldTestFun.ofChartTest`. -/
theorem ofChartTest_def [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    (α : M) (φ : 𝓓(chartTargetOpens I α, ℂ)) :
    (ofChartTest α φ : M → ℂ) = chartPushforwardTest α φ :=
  rfl

/-- Pointwise evaluation of `ManifoldTestFun.ofChartTest`. -/
@[simp, grind =]
theorem ofChartTest_apply [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    (α : M) (φ : 𝓓(chartTargetOpens I α, ℂ)) (x : M) :
    ofChartTest α φ x = chartPushforwardTest α φ x :=
  rfl

@[simp]
theorem ofChartTest_zero [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] (α : M) :
    ofChartTest (I := I) α 0 = 0 := by
  ext x
  simp

theorem ofChartTest_add [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    (α : M) (φ ψ : 𝓓(chartTargetOpens I α, ℂ)) :
    ofChartTest α (φ + ψ) = ofChartTest α φ + ofChartTest α ψ := by
  ext x
  exact congrFun (chartPushforwardTest_add α φ ψ) x

theorem ofChartTest_smul [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    (α : M) (c : ℂ) (φ : 𝓓(chartTargetOpens I α, ℂ)) :
    ofChartTest α (c • φ) = c • ofChartTest α φ := by
  ext x
  exact congrFun (chartPushforwardTest_smul α c φ) x

theorem tsupport_ofChartTest_subset [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    (α : M) (φ : 𝓓(chartTargetOpens I α, ℂ)) :
    tsupport (ofChartTest α φ) ⊆ (extChartAt I α).source :=
  tsupport_chartPushforwardTest_subset α φ

end ManifoldTestFun

end TestFun

/-! ### 3. Manifold distributions, algebraic structure, and canonical constructors -/

section ManifoldDistributions

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A **complex-valued distribution** on a smooth boundaryless Hausdorff manifold `M`, given by a
`ℂ`-linear functional on `ManifoldTestFun I M` together with compatible chart distributions
`inChart α : 𝓓'(chartTargetOpens I α, ℂ)`. -/
structure ManifoldDist where
  /-- The global `ℂ`-linear functional on smooth compactly supported test functions. -/
  toLinearMap : ManifoldTestFun I M →ₗ[ℂ] ℂ
  /-- The chart representative in `chartTargetOpens I α`. -/
  inChart : (α : M) → 𝓓'(chartTargetOpens I α, ℂ)
  /-- Compatibility of `inChart α` with `toLinearMap` via `ManifoldTestFun.ofChartTest`. -/
  inChart_spec : ∀ (α : M) (φ : 𝓓(chartTargetOpens I α, ℂ)),
    (inChart α).complexPairing φ = toLinearMap (ManifoldTestFun.ofChartTest α φ)

variable {I M}

namespace ManifoldDist

/-- Uniqueness of chart representatives: `inChart α` is uniquely determined by `toLinearMap`. -/
theorem inChart_eq_of_toLinearMap_eq {u v : ManifoldDist I M}
    (h : ∀ φ, u.toLinearMap φ = v.toLinearMap φ) (α : M) :
    u.inChart α = v.inChart α := by
  ext ψ
  have h1 := u.inChart_spec α (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ)
  have h2 := v.inChart_spec α (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ)
  rw [Distribution.complexPairing_postcompCLM_ofRealCLM] at h1 h2
  rw [h1, h2, h]

instance : FunLike (ManifoldDist I M) (ManifoldTestFun I M) ℂ where
  coe u := u.toLinearMap
  coe_injective u v h := by
    cases u with
    | mk fu inu hinu =>
      cases v with
      | mk fv inv hinv =>
        have hlin : fu = fv := LinearMap.ext (fun φ ↦ congrFun h φ)
        subst hlin
        have hin : inu = inv := funext fun α ↦
          inChart_eq_of_toLinearMap_eq (u := ⟨fu, inu, hinu⟩) (v := ⟨fu, inv, hinv⟩)
            (fun _ ↦ rfl) α
        subst hin
        rfl

/-- Extensionality for `ManifoldDist`: two distributions agree iff they agree on all test
functions. -/
@[ext]
theorem ext {u v : ManifoldDist I M} (h : ∀ φ, u φ = v φ) : u = v :=
  DFunLike.ext _ _ h

/-- Coercion of `u` agrees with `u.toLinearMap`. -/
@[simp]
theorem toLinearMap_apply (u : ManifoldDist I M) (φ : ManifoldTestFun I M) :
    u.toLinearMap φ = u φ :=
  rfl

instance : Zero (ManifoldDist I M) where
  zero :=
    { toLinearMap := 0
      inChart := fun _ ↦ 0
      inChart_spec := fun _ _ ↦ by simp [Distribution.complexPairing_apply] }

instance : IsZeroApply (ManifoldDist I M) where

instance : Add (ManifoldDist I M) where
  add u v :=
    { toLinearMap := u.toLinearMap + v.toLinearMap
      inChart := fun α ↦ u.inChart α + v.inChart α
      inChart_spec := fun α φ ↦ by simp [u.inChart_spec, v.inChart_spec] }

instance : IsAddApply (ManifoldDist I M) where

instance : Neg (ManifoldDist I M) where
  neg u :=
    { toLinearMap := -u.toLinearMap
      inChart := fun α ↦ -(u.inChart α)
      inChart_spec := fun α φ ↦ by
        rw [← neg_one_smul ℂ (u.inChart α), Distribution.complexPairing_smul, u.inChart_spec]
        simp }

instance : IsNegApply (ManifoldDist I M) where

instance : Sub (ManifoldDist I M) where
  sub u v :=
    { toLinearMap := u.toLinearMap - v.toLinearMap
      inChart := fun α ↦ u.inChart α - v.inChart α
      inChart_spec := fun α φ ↦ by
        rw [sub_eq_add_neg, Distribution.complexPairing_add, ← neg_one_smul ℂ (v.inChart α),
          Distribution.complexPairing_smul, u.inChart_spec, v.inChart_spec]
        simp [sub_eq_add_neg] }

instance : IsSubApply (ManifoldDist I M) where

instance : SMul ℂ (ManifoldDist I M) where
  smul c u :=
    { toLinearMap := c • u.toLinearMap
      inChart := fun α ↦ c • u.inChart α
      inChart_spec := fun α φ ↦ by simp [u.inChart_spec] }

instance : IsSMulApply ℂ (ManifoldDist I M) where
  smul_apply _ _ _ := rfl

instance : SMul ℕ (ManifoldDist I M) where
  smul n u :=
    { toLinearMap := n • u.toLinearMap
      inChart := fun α ↦ (n : ℂ) • u.inChart α
      inChart_spec := fun α φ ↦ by
        simp [Distribution.complexPairing_smul, u.inChart_spec] }

instance : IsSMulApply ℕ (ManifoldDist I M) where
  smul_apply _ _ _ := rfl

instance : SMul ℤ (ManifoldDist I M) where
  smul z u :=
    { toLinearMap := z • u.toLinearMap
      inChart := fun α ↦ (z : ℂ) • u.inChart α
      inChart_spec := fun α φ ↦ by
        simp [Distribution.complexPairing_smul, u.inChart_spec] }

instance : IsSMulApply ℤ (ManifoldDist I M) where
  smul_apply _ _ _ := rfl

instance : AddCommGroup (ManifoldDist I M) := fast_instance% FunLike.addCommGroup

instance : Module ℂ (ManifoldDist I M) := fast_instance% FunLike.module

@[simp, grind =]
theorem inChart_zero (α : M) : (0 : ManifoldDist I M).inChart α = 0 :=
  rfl

@[simp, grind =]
theorem inChart_add (u v : ManifoldDist I M) (α : M) :
    (u + v).inChart α = u.inChart α + v.inChart α :=
  rfl

@[simp, grind =]
theorem inChart_neg (u : ManifoldDist I M) (α : M) :
    (-u).inChart α = -(u.inChart α) :=
  rfl

@[simp, grind =]
theorem inChart_sub (u v : ManifoldDist I M) (α : M) :
    (u - v).inChart α = u.inChart α - v.inChart α :=
  rfl

@[simp, grind =]
theorem inChart_smul (c : ℂ) (u : ManifoldDist I M) (α : M) :
    (c • u).inChart α = c • u.inChart α :=
  rfl

theorem inChart_sum {ι : Type*} (s : Finset ι) (u : ι → ManifoldDist I M) (α : M) :
    (∑ i ∈ s, u i).inChart α = ∑ i ∈ s, (u i).inChart α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

omit [T2Space M] in
/-- Pullback smoothness of `χ ∘ (extChartAt I α).symm` on `chartTargetOpens I α`. -/
theorem contDiffOn_comp_extChartAt_symm {χ : M → ℂ} (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ χ) (α : M) :
    ContDiffOn ℝ ∞ (χ ∘ (extChartAt I α).symm) (chartTargetOpens I α) :=
  contMDiffOn_iff_contDiffOn.1 <|
    hχ.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I) (n := ∞) α)

section SmulSmooth

variable [FiniteDimensional ℝ E]

/-- Multiplication of a manifold distribution `u` by a globally smooth function `χ : M → ℂ`. -/
@[expose] def smulSmooth {χ : M → ℂ} (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ χ) (u : ManifoldDist I M) :
    ManifoldDist I M where
  toLinearMap :=
    { toFun := fun φ ↦ u (ManifoldTestFun.smulSmooth hχ φ)
      map_add' := fun φ ψ ↦ by
        rw [ManifoldTestFun.smulSmooth_add]
        exact u.toLinearMap.map_add _ _
      map_smul' := fun c φ ↦ by
        rw [ManifoldTestFun.smulSmooth_smul]
        exact u.toLinearMap.map_smul _ _ }
  inChart := fun α ↦ Distribution.smulLeftOnCLM (contDiffOn_comp_extChartAt_symm hχ α) (u.inChart α)
  inChart_spec := fun α φ ↦ by
    let gα := contDiffOn_comp_extChartAt_symm hχ α
    let ψ : 𝓓(chartTargetOpens I α, ℂ) := TestFunction.smulLeftOnCLM gα φ
    have hψ_ext : ManifoldTestFun.ofChartTest α ψ =
        ManifoldTestFun.smulSmooth hχ (ManifoldTestFun.ofChartTest α φ) := by
      ext x
      by_cases hx : x ∈ (extChartAt I α).source
      · simp only [ManifoldTestFun.ofChartTest_apply, ManifoldTestFun.smulSmooth_apply,
          chartPushforwardTest_apply_of_mem _ hx, ψ, TestFunction.smulLeftOnCLM_apply,
          Function.comp_apply, (extChartAt I α).left_inv hx, smul_eq_mul]
      · simp only [ManifoldTestFun.ofChartTest_apply, ManifoldTestFun.smulSmooth_apply,
          chartPushforwardTest_apply_of_notMem _ hx, mul_zero]
    rw [Distribution.complexPairing_smulLeftOnCLM gα (u.inChart α) φ ψ (fun x ↦ by simp [ψ]),
      u.inChart_spec α ψ, hψ_ext]
    rfl

/-- Definitional equation for `ManifoldDist.smulSmooth`. -/
theorem smulSmooth_def {χ : M → ℂ} (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ χ) (u : ManifoldDist I M) :
    (u.smulSmooth hχ : ManifoldTestFun I M → ℂ) = fun φ ↦ u (ManifoldTestFun.smulSmooth hχ φ) :=
  rfl

/-- Pairing `u.smulSmooth hχ` against a test function `φ` pairs `u` with `χ * φ`. -/
@[simp, grind =]
theorem smulSmooth_apply {χ : M → ℂ} (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ χ)
    (u : ManifoldDist I M) (φ : ManifoldTestFun I M) :
    u.smulSmooth hχ φ = u (ManifoldTestFun.smulSmooth hχ φ) :=
  rfl

/-- Chart representative of `u.smulSmooth hχ`. -/
@[simp, grind =]
theorem inChart_smulSmooth {χ : M → ℂ} (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ χ)
    (u : ManifoldDist I M) (α : M) :
    (u.smulSmooth hχ).inChart α =
      Distribution.smulLeftOnCLM (contDiffOn_comp_extChartAt_symm hχ α) (u.inChart α) :=
  rfl

end SmulSmooth

/-- The Dirac point-mass distribution `δ_p : φ ↦ φ(p)` on `M`. -/
@[expose] def delta (p : M) : ManifoldDist I M where
  toLinearMap :=
    { toFun := fun φ ↦ φ p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  inChart := fun α ↦
    (extChartAt I α).source.indicator
      (fun q ↦ Distribution.mapCLM Complex.ofRealCLM (Distribution.delta (extChartAt I α q))) p
  inChart_spec := fun α φ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hp : p ∈ (extChartAt I α).source
    · rw [Set.indicator_of_mem hp, Distribution.complexPairing_mapCLM_ofRealCLM_delta,
        ManifoldTestFun.ofChartTest_apply, chartPushforwardTest_apply_of_mem φ hp]
    · rw [Set.indicator_of_notMem hp, ManifoldTestFun.ofChartTest_apply,
        chartPushforwardTest_apply_of_notMem φ hp]
      simp [Distribution.complexPairing_apply]

/-- Definitional equation for `ManifoldDist.delta`. -/
theorem delta_def (p : M) :
    (delta (I := I) p : ManifoldTestFun I M → ℂ) = fun φ ↦ φ p :=
  rfl

/-- Pointwise evaluation of `ManifoldDist.delta p`. -/
@[simp, grind =]
theorem delta_apply (p : M) (φ : ManifoldTestFun I M) :
    delta (I := I) p φ = φ p :=
  rfl

/-- Chart representative of `ManifoldDist.delta p`. -/
@[simp, grind =]
theorem inChart_delta (p α : M) :
    (delta (I := I) p).inChart α =
      (extChartAt I α).source.indicator
        (fun q ↦ Distribution.mapCLM Complex.ofRealCLM (Distribution.delta (extChartAt I α q)))
        p :=
  rfl

theorem inChart_delta_of_mem {p α : M} (hp : p ∈ (extChartAt I α).source) :
    (delta (I := I) p).inChart α =
      Distribution.mapCLM Complex.ofRealCLM (Distribution.delta (extChartAt I α p)) := by
  rw [inChart_delta, Set.indicator_of_mem hp]

theorem inChart_delta_of_notMem {p α : M} (hp : p ∉ (extChartAt I α).source) :
    (delta (I := I) p).inChart α = 0 := by
  rw [inChart_delta, Set.indicator_of_notMem hp]

end ManifoldDist

end ManifoldDistributions

/-- Positive Haar scaling factor relating `(Module.finBasis ℝ E).addHaar` (used by
`ContMDiffNondegenerateMetric.volume`) to the canonical inner-product `volume` on `E`. -/
@[expose] def chartHaarFactor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  (Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar (volume : Measure E) : ℝ)

/-- Definitional equation for `Microlocal.chartHaarFactor`. -/
theorem chartHaarFactor_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    chartHaarFactor E =
      (Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar (volume : Measure E) : ℝ) :=
  rfl

/-- `chartHaarFactor E` is strictly positive. -/
theorem chartHaarFactor_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    0 < chartHaarFactor E :=
  Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

private theorem setIntegral_finBasis_eq_chartHaarFactor_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [mE : MeasurableSpace E] [hBE : BorelSpace E] (s : Set E) (h : E → ℂ) :
    @MeasureTheory.integral E ℂ _ _ (TauCeti.extChartAtMeasurableSpaceE (E := E))
      (@MeasureTheory.Measure.restrict E (TauCeti.extChartAtMeasurableSpaceE (E := E))
        (@Module.Basis.addHaar _ E _ _ _ (TauCeti.extChartAtMeasurableSpaceE (E := E))
          (@BorelSpace.mk E _ (TauCeti.extChartAtMeasurableSpaceE (E := E)) rfl)
          (Module.finBasis ℝ E)) s) h =
      chartHaarFactor E • ∫ y in s, h y ∂volume := by
  obtain rfl : mE = borel E := hBE.measurable_eq
  let _ : MeasurableSpace E := borel E
  let μ' : Measure E := (Module.finBasis ℝ E).addHaar
  have hμ' : μ' = Measure.addHaarScalarFactor μ' (volume : Measure E) • (volume : Measure E) :=
    Measure.isAddLeftInvariant_eq_smul μ' volume
  change ∫ y in s, h y ∂μ' = _
  rw [hμ', Measure.restrict_smul, integral_smul_nnreal_measure]
  rfl

namespace ManifoldDist

section RegularDistributions

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace E] [BorelSpace E] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem continuousOn_chartDensity_mul_fun
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {f : M → ℂ} (hf : Continuous f) (α : M) :
    ContinuousOn
      (fun y ↦ (chartHaarFactor E : ℂ) *
        (g.chartVolumeDensity α ((extChartAt I α).symm y) : ℂ) * f ((extChartAt I α).symm y))
      (chartTargetOpens I α) := by
  have hρ : ContinuousOn (fun y ↦ g.chartVolumeDensity α ((extChartAt I α).symm y))
      (extChartAt I α).target := by
    refine (g.contMDiffOn_chartVolumeDensity α).continuousOn.comp
      (continuousOn_extChartAt_symm α) fun y hy ↦ ?_
    simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source I] using
      (extChartAt I α).symm.map_source hy
  have hf_comp : ContinuousOn (fun y ↦ f ((extChartAt I α).symm y)) (extChartAt I α).target :=
    hf.comp_continuousOn (continuousOn_extChartAt_symm α)
  exact ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hρ)).mul hf_comp)

/-- The regular manifold distribution associated with a continuous function `f : M → ℂ` and the
volume measure `g.volume` of a smooth nondegenerate metric `g`. -/
@[expose] def ofContinuousFun (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℂ) (hf : Continuous f) : ManifoldDist I M where
  toLinearMap :=
    { toFun := fun φ ↦ ∫ x, φ x * f x ∂g.volume
      map_add' := fun φ ψ ↦ by
        have hint (θ : ManifoldTestFun I M) : Integrable (fun x ↦ θ x * f x) g.volume :=
          (θ.continuous.mul hf).integrable_of_hasCompactSupport θ.hasCompactSupport.mul_right
        have hadd : (fun x ↦ (φ + ψ) x * f x) = fun x ↦ φ x * f x + ψ x * f x :=
          funext fun x ↦ add_mul _ _ _
        rw [hadd]
        exact integral_add (hint φ) (hint ψ)
      map_smul' := fun c φ ↦ by
        have hsmul : (fun x ↦ (c • φ) x * f x) = fun x ↦ c * (φ x * f x) :=
          funext fun x ↦ mul_assoc _ _ _
        rw [hsmul, integral_const_mul]
        rfl }
  inChart := fun α ↦
    Distribution.ofFun (chartTargetOpens I α)
      (fun y ↦ (chartHaarFactor E : ℂ) *
        (g.chartVolumeDensity α ((extChartAt I α).symm y) : ℂ) * f ((extChartAt I α).symm y))
      volume ⊤
  inChart_spec := fun α φ ↦ by
    let Fα : E → ℂ := fun y ↦ (chartHaarFactor E : ℂ) *
      (g.chartVolumeDensity α ((extChartAt I α).symm y) : ℂ) * f ((extChartAt I α).symm y)
    have hloc : LocallyIntegrableOn Fα (chartTargetOpens I α) volume :=
      (continuousOn_chartDensity_mul_fun g hf α).locallyIntegrableOn
        (isOpen_extChartAt_target α).measurableSet
    rw [Distribution.complexPairing_ofFun hloc φ]
    have hcompl_M : ∀ x ∉ (chartAt H α).source,
        ManifoldTestFun.ofChartTest α φ x * f x = 0 := fun x hx ↦ by
      have hx' : x ∉ (extChartAt I α).source := by simpa [extChartAt_source I] using hx
      rw [ManifoldTestFun.ofChartTest_apply, chartPushforwardTest_apply_of_notMem φ hx', zero_mul]
    have hcompl_E : ∀ y ∉ (extChartAt I α).target, φ y * Fα y = 0 := fun y hy ↦ by
      have hy' : y ∉ (chartTargetOpens I α : Set E) := hy
      simp [φ.zero_on_compl hy']
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_E,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_M,
      g.setIntegral_volume_of_subset Subset.rfl (chartAt H α).open_source.measurableSet]
    have himg : (extChartAt I α) '' (chartAt H α).source = (extChartAt I α).target := by
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I α).image_source_eq_target
    rw [himg, setIntegral_finBasis_eq_chartHaarFactor_smul (extChartAt I α).target,
      ← integral_smul]
    refine setIntegral_congr_fun (isOpen_extChartAt_target α).measurableSet fun y hy ↦ ?_
    have hφ : ManifoldTestFun.ofChartTest α φ ((extChartAt I α).symm y) = φ y :=
      chartPushforwardTest_apply_symm φ hy
    simp only [Fα, hφ, Complex.real_smul]
    ring

/-- Definitional equation for `ManifoldDist.ofContinuousFun`. -/
theorem ofContinuousFun_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℂ) (hf : Continuous f) :
    (ofContinuousFun g f hf : ManifoldTestFun I M → ℂ) = fun φ ↦ ∫ x, φ x * f x ∂g.volume :=
  rfl

/-- Pairing `ofContinuousFun g f hf` against `φ` equals `∫ x, φ x * f x ∂g.volume`. -/
@[simp, grind =]
theorem ofContinuousFun_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℂ) (hf : Continuous f) (φ : ManifoldTestFun I M) :
    ofContinuousFun g f hf φ = ∫ x, φ x * f x ∂g.volume :=
  rfl

/-- Chart representative of `ofContinuousFun g f hf`. -/
@[simp, grind =]
theorem inChart_ofContinuousFun (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℂ) (hf : Continuous f) (α : M) :
    (ofContinuousFun g f hf).inChart α =
      Distribution.ofFun (chartTargetOpens I α)
        (fun y ↦ (chartHaarFactor E : ℂ) *
          (g.chartVolumeDensity α ((extChartAt I α).symm y) : ℂ) * f ((extChartAt I α).symm y))
        volume ⊤ :=
  rfl

end RegularDistributions

end ManifoldDist

/-! ### 4. Covector coordinates, support, singular support, and wavefront set -/

section WaveFrontSetTheory

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Coordinate vector in `E` corresponding to a covector `ξ : TangentSpace I x →L[ℝ] ℝ` in the
canonical tangent trivialization at `α`, obtained via the Riesz dual of `E`. -/
@[expose] def chartCovectorToVec (α x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    (ξ ∘L (trivializationAt E (TangentSpace I) α).symmL ℝ x)

/-- Definitional equation for `Microlocal.chartCovectorToVec`. -/
theorem chartCovectorToVec_def (α x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    chartCovectorToVec (I := I) α x ξ =
      (InnerProductSpace.toDual ℝ E).symm
        (ξ ∘L (trivializationAt E (TangentSpace I) α).symmL ℝ x) :=
  rfl

/-- Pointwise inner-product characterization of `chartCovectorToVec`. -/
@[simp, grind =]
theorem chartCovectorToVec_apply (α x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : E) :
    ⟪chartCovectorToVec (I := I) α x ξ, v⟫ =
      ξ ((trivializationAt E (TangentSpace I) α).symmL ℝ x v) := by
  simp [chartCovectorToVec]

@[simp]
theorem chartCovectorToVec_zero (α x : M) :
    chartCovectorToVec (I := I) α x 0 = 0 := by
  simp [chartCovectorToVec]

theorem chartCovectorToVec_smul (α x : M) (t : ℝ) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    chartCovectorToVec (I := I) α x (t • ξ) = t • chartCovectorToVec (I := I) α x ξ := by
  simp [chartCovectorToVec, ContinuousLinearMap.smul_comp]

@[simp]
theorem chartCovectorToVec_self_eq_zero_iff {x : M} {ξ : TangentSpace I x →L[ℝ] ℝ} :
    chartCovectorToVec (I := I) x x ξ = 0 ↔ ξ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ chartCovectorToVec_zero x x⟩
  ext v
  let w : E := v
  have hv : ⟪chartCovectorToVec (I := I) x x ξ, w⟫ = 0 := by
    rw [h, inner_zero_left]
  rw [chartCovectorToVec_apply, TauCeti.Manifold.symmL_trivializationAt_self] at hv
  exact hv

theorem surjective_chartCovectorToVec_self (x : M) :
    Function.Surjective (chartCovectorToVec (I := I) x x) := by
  intro η
  let ξ : TangentSpace I x →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E η
  refine ⟨ξ, ?_⟩
  apply (InnerProductSpace.toDual ℝ E).injective
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, chartCovectorToVec_apply,
    TauCeti.Manifold.symmL_trivializationAt_self]
  exact InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := E) (x := η) (y := v)

variable [I.Boundaryless] [T2Space M]

namespace ManifoldDist

/-- Distributional support `supp(u) ⊆ M`, tested in the preferred chart centered at each point. -/
@[expose] def dsupport (u : ManifoldDist I M) : Set M :=
  {x : M | extChartAt I x x ∈ Distribution.dsupport (u.inChart x)}

omit [FiniteDimensional ℝ E] in
/-- Definitional equation for `ManifoldDist.dsupport`. -/
theorem dsupport_def (u : ManifoldDist I M) :
    u.dsupport = {x : M | extChartAt I x x ∈ Distribution.dsupport (u.inChart x)} :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- Membership characterization for `ManifoldDist.dsupport`. -/
@[simp, grind =]
theorem mem_dsupport_iff {u : ManifoldDist I M} {x : M} :
    x ∈ u.dsupport ↔ extChartAt I x x ∈ Distribution.dsupport (u.inChart x) :=
  Iff.rfl

private noncomputable def chartPullbackTest {α : M} (φ : ManifoldTestFun I M)
    (hφ : tsupport φ ⊆ (extChartAt I α).source) : 𝓓(chartTargetOpens I α, ℂ) where
  toFun := (extChartAt I α).target.indicator fun y ↦ φ ((extChartAt I α).symm y)
  contDiff' := by
    have hKc : IsCompact ((extChartAt I α) '' tsupport φ) :=
      φ.hasCompactSupport.image_of_continuousOn ((continuousOn_extChartAt α).mono hφ)
    have hK_sub : (extChartAt I α) '' tsupport φ ⊆ (extChartAt I α).target := by
      rintro _ ⟨z, hz, rfl⟩
      exact (extChartAt I α).map_source (hφ hz)
    refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
    by_cases hy : y ∈ (extChartAt I α).target
    · have hev :
          (extChartAt I α).target.indicator (fun z ↦ φ ((extChartAt I α).symm z)) =ᶠ[𝓝 y]
            fun z ↦ φ ((extChartAt I α).symm z) :=
        Filter.eventually_of_mem ((isOpen_extChartAt_target α).mem_nhds hy) fun z hz ↦
          Set.indicator_of_mem hz _
      have hsmooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (φ ∘ (extChartAt I α).symm)
          (extChartAt I α).target :=
        (φ.contMDiff.of_le (by simp)).comp_contMDiffOn
          (contMDiffOn_extChartAt_symm (I := I) (n := ∞) α)
      exact (((contMDiffOn_iff_contDiffOn.1 hsmooth).contDiffAt
        ((isOpen_extChartAt_target α).mem_nhds hy)).of_le (mod_cast le_top)).congr_of_eventuallyEq
          hev
    · have hy_not : y ∉ (extChartAt I α) '' tsupport φ := fun h ↦ hy (hK_sub h)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hy_not] with z hz
      by_cases hzt : z ∈ (extChartAt I α).target
      · have hsymm : (extChartAt I α).symm z ∉ tsupport φ := fun h ↦
          hz ⟨_, h, (extChartAt I α).right_inv hzt⟩
        rw [Set.indicator_of_mem hzt, image_eq_zero_of_notMem_tsupport hsymm]
      · rw [Set.indicator_of_notMem hzt]
  hasCompactSupport' := by
    have hKc : IsCompact ((extChartAt I α) '' tsupport φ) :=
      φ.hasCompactSupport.image_of_continuousOn ((continuousOn_extChartAt α).mono hφ)
    refine hKc.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun y hy ↦ ?_) hKc.isClosed)
    obtain ⟨hyt, hne⟩ := Set.indicator_apply_ne_zero.1 hy
    exact ⟨(extChartAt I α).symm y, subset_tsupport _ hne, (extChartAt I α).right_inv hyt⟩
  tsupport_subset' := by
    have hKc : IsCompact ((extChartAt I α) '' tsupport φ) :=
      φ.hasCompactSupport.image_of_continuousOn ((continuousOn_extChartAt α).mono hφ)
    refine (closure_minimal (fun y hy ↦ ?_) hKc.isClosed).trans fun _ ⟨z, hz, h⟩ ↦
      h ▸ (extChartAt I α).map_source (hφ hz)
    obtain ⟨hyt, hne⟩ := Set.indicator_apply_ne_zero.1 hy
    exact ⟨(extChartAt I α).symm y, subset_tsupport _ hne, (extChartAt I α).right_inv hyt⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem chartPullbackTest_apply {α : M} (φ : ManifoldTestFun I M)
    (hφ : tsupport φ ⊆ (extChartAt I α).source) (y : E) :
    chartPullbackTest φ hφ y =
      (extChartAt I α).target.indicator (fun z ↦ φ ((extChartAt I α).symm z)) y :=
  rfl

omit [FiniteDimensional ℝ E] in
private theorem ofChartTest_chartPullbackTest {α : M} (φ : ManifoldTestFun I M)
    (hφ : tsupport φ ⊆ (extChartAt I α).source) :
    ManifoldTestFun.ofChartTest α (chartPullbackTest φ hφ) = φ := by
  ext z
  by_cases hz : z ∈ (extChartAt I α).source
  · rw [ManifoldTestFun.ofChartTest_apply, chartPushforwardTest_apply_of_mem _ hz,
      chartPullbackTest_apply, Set.indicator_of_mem ((extChartAt I α).map_source hz),
      (extChartAt I α).left_inv hz]
  · rw [ManifoldTestFun.ofChartTest_apply, chartPushforwardTest_apply_of_notMem _ hz]
    exact (image_eq_zero_of_notMem_tsupport fun h ↦ hz (hφ h)).symm

/-- Intrinsic chart-independent characterization of `u.dsupport`: `x ∉ u.dsupport` iff `u`
vanishes on all test functions supported in some open neighborhood of `x`. -/
theorem mem_dsupport_iff_forall_nhds (u : ManifoldDist I M) (x : M) :
    x ∈ u.dsupport ↔
      ∀ U : Set M, IsOpen U → x ∈ U → ∃ φ : ManifoldTestFun I M, tsupport φ ⊆ U ∧ u φ ≠ 0 := by
  classical
  rw [← not_iff_not, mem_dsupport_iff]
  push Not
  constructor
  · intro hx
    let W : Set E := (Distribution.dsupport (u.inChart x))ᶜ ∩ (extChartAt I x).target
    have hWo : IsOpen W :=
      Distribution.isClosed_dsupport.isOpen_compl.inter (isOpen_extChartAt_target x)
    let U : Set M := (extChartAt I x).source ∩ (extChartAt I x) ⁻¹' W
    have hUo : IsOpen U := (continuousOn_extChartAt x).isOpen_inter_preimage
      (isOpen_extChartAt_source x) hWo
    refine ⟨U, hUo, ⟨mem_extChartAt_source x, hx, mem_extChartAt_target x⟩, fun φ hφ ↦ ?_⟩
    let ψ := chartPullbackTest φ (hφ.trans inter_subset_left)
    have hψ_disj : Disjoint (tsupport ψ) (Distribution.dsupport (u.inChart x)) := by
      refine disjoint_left.2 fun y hy hyD ↦ ?_
      have hK : tsupport ψ ⊆ (extChartAt I x) '' tsupport φ := by
        refine closure_minimal (fun z hz ↦ ?_)
          (φ.hasCompactSupport.image_of_continuousOn
            ((continuousOn_extChartAt x).mono (hφ.trans inter_subset_left))).isClosed
        rw [Function.mem_support, chartPullbackTest_apply] at hz
        by_cases hzt : z ∈ (extChartAt I x).target
        · rw [Set.indicator_of_mem hzt] at hz
          exact ⟨(extChartAt I x).symm z, subset_tsupport _ hz, (extChartAt I x).right_inv hzt⟩
        · rw [Set.indicator_of_notMem hzt] at hz
          exact absurd rfl hz
      obtain ⟨z, hzφ, rfl⟩ := hK hy
      exact (hφ hzφ).2.1 hyD
    have hre_disj : Disjoint (tsupport (postcompCLM (𝕜 := ℝ) Complex.reCLM ψ))
        (Distribution.dsupport (u.inChart x)) :=
      hψ_disj.mono_left (tsupport_comp_subset (map_zero Complex.reCLM) ψ)
    have him_disj : Disjoint (tsupport (postcompCLM (𝕜 := ℝ) Complex.imCLM ψ))
        (Distribution.dsupport (u.inChart x)) :=
      hψ_disj.mono_left (tsupport_comp_subset (map_zero Complex.imCLM) ψ)
    rw [← ofChartTest_chartPullbackTest φ (hφ.trans inter_subset_left), ← u.toLinearMap_apply,
      ← u.inChart_spec x ψ, Distribution.complexPairing_apply,
      Distribution.map_eq_zero_of_disjoint_dsupport (u.inChart x) hre_disj,
      Distribution.map_eq_zero_of_disjoint_dsupport (u.inChart x) him_disj, mul_zero, add_zero]
  · rintro ⟨U, hUo, hxU, hvan⟩
    let V : Set E := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U
    have hVo : IsOpen V := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
      (isOpen_extChartAt_target x) hUo
    have hvan_chart : Distribution.IsVanishingOn (u.inChart x) V := by
      intro ψ hψV
      let ψℂ : 𝓓(chartTargetOpens I x, ℂ) := postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ
      have hψ_src : tsupport (ManifoldTestFun.ofChartTest x ψℂ) ⊆ U := by
        refine (tsupport_chartPushforwardTest_subset_image x ψℂ).trans ?_
        rintro _ ⟨y, hy, rfl⟩
        have hyV : y ∈ V := hψV (tsupport_comp_subset (map_zero Complex.ofRealCLM) ψ hy)
        exact hyV.2
      rw [← Distribution.complexPairing_postcompCLM_ofRealCLM (u.inChart x) ψ, u.inChart_spec]
      exact hvan (ManifoldTestFun.ofChartTest x ψℂ) hψ_src
    have hdisj := (Distribution.isVanishingOn_iff_disjoint_dsupport (u.inChart x) hVo).1 hvan_chart
    exact hdisj.notMem_of_mem_left ⟨mem_extChartAt_target x, by simpa using hxU⟩

section BorelSingularSupport

variable [MeasurableSpace E] [BorelSpace E]

/-- `u` is **smooth near `x : M`** if its chart representative `u.inChart x` is locally smooth
near `extChartAt I x x`. -/
@[expose] def IsSmoothNear (u : ManifoldDist I M) (x : M) : Prop :=
  (u.inChart x).IsSmoothNear (extChartAt I x x)

/-- Definitional equation for `ManifoldDist.IsSmoothNear`. -/
theorem isSmoothNear_def (u : ManifoldDist I M) (x : M) :
    u.IsSmoothNear x = (u.inChart x).IsSmoothNear (extChartAt I x x) :=
  rfl

/-- Characterization of `ManifoldDist.IsSmoothNear`. -/
@[simp, grind =]
theorem isSmoothNear_iff {u : ManifoldDist I M} {x : M} :
    u.IsSmoothNear x ↔ (u.inChart x).IsSmoothNear (extChartAt I x x) :=
  Iff.rfl

/-- The **singular support** `singsupp(u) ⊆ M` of a manifold distribution `u`. -/
@[expose] def singularSupport (u : ManifoldDist I M) : Set M :=
  {x : M | ¬ u.IsSmoothNear x}

/-- Definitional equation for `ManifoldDist.singularSupport`. -/
theorem singularSupport_def (u : ManifoldDist I M) :
    u.singularSupport = {x : M | ¬ u.IsSmoothNear x} :=
  rfl

/-- Membership characterization for `ManifoldDist.singularSupport`. -/
@[simp, grind =]
theorem mem_singularSupport_iff {u : ManifoldDist I M} {x : M} :
    x ∈ u.singularSupport ↔ ¬ u.IsSmoothNear x :=
  Iff.rfl

end BorelSingularSupport

/-- The **wavefront set** `WF(u) ⊆ CotangentBundle I M` of a manifold distribution `u`. -/
@[expose] def waveFrontSet (u : ManifoldDist I M) : Set (CotangentBundle I M) :=
  {z : CotangentBundle I M |
    (extChartAt I z.proj z.proj, chartCovectorToVec (I := I) z.proj z.proj z.2) ∈
      (u.inChart z.proj).waveFrontSet}

/-- Definitional equation for `ManifoldDist.waveFrontSet`. -/
theorem waveFrontSet_def (u : ManifoldDist I M) :
    u.waveFrontSet =
      {z : CotangentBundle I M |
        (extChartAt I z.proj z.proj, chartCovectorToVec (I := I) z.proj z.proj z.2) ∈
          (u.inChart z.proj).waveFrontSet} :=
  rfl

/-- Membership characterization for `ManifoldDist.waveFrontSet`. -/
@[simp, grind =]
theorem mem_waveFrontSet_iff {u : ManifoldDist I M} {z : CotangentBundle I M} :
    z ∈ u.waveFrontSet ↔
      (extChartAt I z.proj z.proj, chartCovectorToVec (I := I) z.proj z.proj z.2) ∈
        (u.inChart z.proj).waveFrontSet :=
  Iff.rfl

/-- Every point of `u.waveFrontSet` lies in the punctured cotangent bundle `T*M \ 0`. -/
theorem waveFrontSet_subset_punctured (u : ManifoldDist I M) :
    u.waveFrontSet ⊆ TauCeti.CotangentBundle.punctured I M := by
  intro z hz
  have hne : chartCovectorToVec (I := I) z.proj z.proj z.2 ≠ 0 :=
    (Distribution.mem_waveFrontSet_iff.1 hz).2.1
  exact TauCeti.CotangentBundle.mem_punctured_iff.2 fun h0 ↦ hne (by simp [h0])

/-- `u.waveFrontSet` is a cotangent cone in `CotangentBundle I M`. -/
theorem isCone_waveFrontSet (u : ManifoldDist I M) :
    TauCeti.CotangentBundle.IsCone u.waveFrontSet := by
  refine TauCeti.CotangentBundle.isCone_iff.2 ⟨u.waveFrontSet_subset_punctured, fun z hz t ht ↦ ?_⟩
  rw [mem_waveFrontSet_iff, TauCeti.CotangentBundle.fiberSmul_proj,
    TauCeti.CotangentBundle.fiberSmul_snd, chartCovectorToVec_smul]
  exact (Distribution.smul_mem_waveFrontSet_iff ht).2 hz

section BorelProjection

variable [MeasurableSpace E] [BorelSpace E]

/-- **Hörmander's wavefront projection theorem on manifolds:** the base projection of
`u.waveFrontSet` is `u.singularSupport`. -/
theorem proj_image_waveFrontSet (u : ManifoldDist I M) :
    Bundle.TotalSpace.proj '' u.waveFrontSet = u.singularSupport := by
  ext x
  simp only [mem_image, mem_waveFrontSet_iff, mem_singularSupport_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩ hsm
    have hs : extChartAt I z.proj z.proj ∈ (u.inChart z.proj).singularSupport :=
      Distribution.fst_image_waveFrontSet (u.inChart z.proj) ▸ ⟨_, hz, rfl⟩
    exact (Distribution.mem_singularSupport_iff_not_isSmoothNear.1 hs).2 hsm
  · intro hns
    have hs : extChartAt I x x ∈ (u.inChart x).singularSupport :=
      Distribution.mem_singularSupport_iff_not_isSmoothNear.2 ⟨mem_extChartAt_target x, hns⟩
    rw [← Distribution.fst_image_waveFrontSet (u.inChart x)] at hs
    obtain ⟨⟨y, η⟩, hWF, hy⟩ := hs
    dsimp only at hy
    subst hy
    obtain ⟨ξ, hξ⟩ := surjective_chartCovectorToVec_self (I := I) x η
    refine ⟨TotalSpace.mk' (E →L[ℝ] ℝ) x ξ, ?_, rfl⟩
    simpa [hξ] using hWF

/-- `u.waveFrontSet = ∅ ↔ u.singularSupport = ∅`. -/
theorem waveFrontSet_eq_empty_iff_singularSupport_eq_empty (u : ManifoldDist I M) :
    u.waveFrontSet = ∅ ↔ u.singularSupport = ∅ := by
  rw [← proj_image_waveFrontSet u, image_eq_empty]

/-- The singular support of a manifold distribution is contained in its distributional support. -/
theorem singularSupport_subset_dsupport (u : ManifoldDist I M) :
    u.singularSupport ⊆ u.dsupport := fun x hx ↦ by
  by_contra hnot
  exact hx (Distribution.isSmoothNear_of_notMem_dsupport (mem_extChartAt_target x) hnot)

end BorelProjection

/-! ### 5. Algebraic calculus, Dirac masses, and smooth densities -/

@[simp]
theorem waveFrontSet_zero : (0 : ManifoldDist I M).waveFrontSet = ∅ := by
  ext z
  simp [Distribution.waveFrontSet_zero]

@[simp]
theorem singularSupport_zero [MeasurableSpace E] [BorelSpace E] :
    (0 : ManifoldDist I M).singularSupport = ∅ := by
  simp [← proj_image_waveFrontSet]

@[simp]
theorem dsupport_zero : (0 : ManifoldDist I M).dsupport = ∅ := by
  ext x
  rw [mem_dsupport_iff, inChart_zero, (Distribution.dsupport_eq_empty_iff _).2 rfl]
  simp

theorem waveFrontSet_add_subset (u v : ManifoldDist I M) :
    (u + v).waveFrontSet ⊆ u.waveFrontSet ∪ v.waveFrontSet := fun z hz ↦ by
  have h := Distribution.waveFrontSet_add_subset (u.inChart z.proj) (v.inChart z.proj) hz
  rcases h with hu | hv
  · exact Or.inl hu
  · exact Or.inr hv

theorem singularSupport_add_subset [MeasurableSpace E] [BorelSpace E] (u v : ManifoldDist I M) :
    (u + v).singularSupport ⊆ u.singularSupport ∪ v.singularSupport := by
  intro x hx
  rcases Distribution.singularSupport_add_subset (u.inChart x) (v.inChart x)
      (Distribution.mem_singularSupport_iff_not_isSmoothNear.2
        ⟨mem_extChartAt_target x, hx⟩) with hu | hv
  · exact Or.inl (Distribution.mem_singularSupport_iff_not_isSmoothNear.1 hu).2
  · exact Or.inr (Distribution.mem_singularSupport_iff_not_isSmoothNear.1 hv).2

omit [FiniteDimensional ℝ E] in
theorem dsupport_add_subset (u v : ManifoldDist I M) :
    (u + v).dsupport ⊆ u.dsupport ∪ v.dsupport := fun x hx ↦
  Distribution.dsupport_add_subset (u.inChart x) (v.inChart x) hx

theorem waveFrontSet_sub_subset (u v : ManifoldDist I M) :
    (u - v).waveFrontSet ⊆ u.waveFrontSet ∪ v.waveFrontSet := fun z hz ↦ by
  have h := Distribution.waveFrontSet_sub_subset (u.inChart z.proj) (v.inChart z.proj) hz
  rcases h with hu | hv
  · exact Or.inl hu
  · exact Or.inr hv

theorem singularSupport_sub_subset [MeasurableSpace E] [BorelSpace E] (u v : ManifoldDist I M) :
    (u - v).singularSupport ⊆ u.singularSupport ∪ v.singularSupport := by
  intro x hx
  rcases Distribution.singularSupport_sub_subset (u.inChart x) (v.inChart x)
      (Distribution.mem_singularSupport_iff_not_isSmoothNear.2
        ⟨mem_extChartAt_target x, hx⟩) with hu | hv
  · exact Or.inl (Distribution.mem_singularSupport_iff_not_isSmoothNear.1 hu).2
  · exact Or.inr (Distribution.mem_singularSupport_iff_not_isSmoothNear.1 hv).2

theorem waveFrontSet_smul_subset (c : ℂ) (u : ManifoldDist I M) :
    (c • u).waveFrontSet ⊆ u.waveFrontSet := fun z hz ↦
  Distribution.waveFrontSet_smul_subset c (u.inChart z.proj) hz

theorem singularSupport_smul_subset [MeasurableSpace E] [BorelSpace E]
    (c : ℂ) (u : ManifoldDist I M) :
    (c • u).singularSupport ⊆ u.singularSupport := fun x hx ↦
  (Distribution.mem_singularSupport_iff_not_isSmoothNear.1
    (Distribution.singularSupport_smul_subset c (u.inChart x)
      (Distribution.mem_singularSupport_iff_not_isSmoothNear.2
        ⟨mem_extChartAt_target x, hx⟩))).2

@[simp]
theorem waveFrontSet_neg (u : ManifoldDist I M) :
    (-u).waveFrontSet = u.waveFrontSet := by
  ext z
  simp [Distribution.waveFrontSet_neg]

@[simp]
theorem singularSupport_neg [MeasurableSpace E] [BorelSpace E] (u : ManifoldDist I M) :
    (-u).singularSupport = u.singularSupport := by
  ext x
  simp [← proj_image_waveFrontSet]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem extChartAt_mem_tsupport_comp_symm {χ : M → ℂ} {x : M}
    (hx : extChartAt I x x ∈ tsupport (χ ∘ (extChartAt I x).symm)) : x ∈ tsupport χ := by
  by_contra hnot
  have hev : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
  have hcont : ContinuousAt (extChartAt I x).symm (extChartAt I x x) :=
    (continuousOn_extChartAt_symm x).continuousAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hev_symm : χ ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x x)] 0 := by
    rw [show x = (extChartAt I x).symm (extChartAt I x x) from
      ((extChartAt I x).left_inv (mem_extChartAt_source x)).symm] at hev
    exact hcont.tendsto.eventually hev
  exact (notMem_tsupport_iff_eventuallyEq.2 hev_symm) hx

/-- Multiplication by a smooth function `χ : M → ℂ` restricts `waveFrontSet` to
`u.waveFrontSet ∩ {z | z.proj ∈ tsupport χ}`. -/
theorem waveFrontSet_smulSmooth_subset {χ : M → ℂ} (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ χ)
    (u : ManifoldDist I M) :
    (u.smulSmooth hχ).waveFrontSet ⊆ u.waveFrontSet ∩ {z | z.proj ∈ tsupport χ} := by
  intro z hz
  have hsub := Distribution.waveFrontSet_smulLeftOnCLM_subset (u.inChart z.proj)
    (contDiffOn_comp_extChartAt_symm hχ z.proj) hz
  exact ⟨hsub.1, extChartAt_mem_tsupport_comp_symm hsub.2.1⟩

/-- Multiplication by a smooth function `χ : M → ℂ` restricts `singularSupport` to
`tsupport χ ∩ u.singularSupport`. -/
theorem singularSupport_smulSmooth_subset [MeasurableSpace E] [BorelSpace E]
    {χ : M → ℂ} (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ χ) (u : ManifoldDist I M) :
    (u.smulSmooth hχ).singularSupport ⊆ tsupport χ ∩ u.singularSupport := by
  intro x hx
  have hsub := Distribution.singularSupport_smulLeftOnCLM_subset (u.inChart x)
    (contDiffOn_comp_extChartAt_symm hχ x)
    (Distribution.mem_singularSupport_iff_not_isSmoothNear.2 ⟨mem_extChartAt_target x, hx⟩)
  exact ⟨extChartAt_mem_tsupport_comp_symm hsub.1,
    (Distribution.mem_singularSupport_iff_not_isSmoothNear.1 hsub.2).2⟩

/-- Exact wavefront set of the manifold Dirac point mass `delta p`: the full punctured cotangent
fiber over `p`. -/
@[simp]
theorem waveFrontSet_delta (p : M) :
    (delta (I := I) p).waveFrontSet = {z : CotangentBundle I M | z.proj = p ∧ z.2 ≠ 0} := by
  ext z
  simp only [mem_waveFrontSet_iff, mem_ofPred_eq]
  by_cases hzp : z.proj = p
  · subst hzp
    rw [inChart_delta_of_mem (mem_extChartAt_source z.proj),
      Distribution.waveFrontSet_delta (mem_extChartAt_target z.proj)]
    simp
  · refine ⟨fun hz ↦ ?_, fun h ↦ absurd h.1 hzp⟩
    by_cases hp : p ∈ (extChartAt I z.proj).source
    · rw [inChart_delta_of_mem hp, Distribution.waveFrontSet_delta
        ((extChartAt I z.proj).map_source hp)] at hz
      exact absurd ((extChartAt I z.proj).injOn (mem_extChartAt_source z.proj) hp hz.1) hzp
    · rw [inChart_delta_of_notMem hp, Distribution.waveFrontSet_zero] at hz
      exact hz.elim

/-- On a manifold of positive dimension (`[Nontrivial E]`), `singularSupport (delta p) = {p}`. -/
@[simp]
theorem singularSupport_delta [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (p : M) :
    (delta (I := I) p).singularSupport = {p} := by
  rw [← proj_image_waveFrontSet, waveFrontSet_delta]
  ext x
  simp only [mem_image, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨z, ⟨rfl, _⟩, rfl⟩
    rfl
  · rintro rfl
    obtain ⟨η, hη⟩ := exists_ne (0 : E)
    obtain ⟨ξ, hξ⟩ := surjective_chartCovectorToVec_self (I := I) x η
    have hξ0 : ξ ≠ 0 := fun h0 ↦ hη (by rw [← hξ, h0, chartCovectorToVec_zero])
    exact ⟨TotalSpace.mk' (E →L[ℝ] ℝ) x ξ, ⟨rfl, hξ0⟩, rfl⟩

/-- Exact distributional support of the manifold Dirac point mass: `dsupport (delta p) = {p}`. -/
@[simp]
theorem dsupport_delta (p : M) :
    (delta (I := I) p).dsupport = {p} := by
  ext x
  simp only [mem_dsupport_iff, mem_singleton_iff]
  constructor
  · intro hx
    by_contra hxp
    by_cases hp : p ∈ (extChartAt I x).source
    · rw [inChart_delta_of_mem hp] at hx
      have hsub : Distribution.dsupport
          ⇑(Distribution.mapCLM Complex.ofRealCLM (Distribution.delta (extChartAt I x p)) :
            𝓓'(chartTargetOpens I x, ℂ)) ⊆ {extChartAt I x p} :=
        Distribution.dsupport_apply_apply_subset Complex.ofRealCLM.toLinearMap.toAddMonoidHom
      exact hxp ((extChartAt I x).injOn (mem_extChartAt_source x) hp (hsub hx))
    · rw [inChart_delta_of_notMem hp] at hx
      have h0 : Distribution.dsupport ⇑(0 : 𝓓'(chartTargetOpens I x, ℂ)) = ∅ :=
        (Distribution.dsupport_eq_empty_iff _).2 rfl
      rw [h0] at hx
      exact hx
  · rintro rfl
    rw [inChart_delta_of_mem (mem_extChartAt_source x)]
    by_contra hnot
    let W : Set E := (Distribution.dsupport
      ⇑(Distribution.mapCLM Complex.ofRealCLM (Distribution.delta (extChartAt I x x)) :
        𝓓'(chartTargetOpens I x, ℂ)))ᶜ ∩ (extChartAt I x).target
    have hWo : IsOpen W :=
      Distribution.isClosed_dsupport.isOpen_compl.inter (isOpen_extChartAt_target x)
    obtain ⟨χ, hχ, -, hχ1, hχc, hχs⟩ :=
      (isCompact_singleton (x := extChartAt I x x)).exists_contDiff_cutoff
        hWo (singleton_subset_iff.2 ⟨hnot, mem_extChartAt_target x⟩)
    let ψ : 𝓓(chartTargetOpens I x, ℝ) := ⟨χ, hχ, hχc, hχs.trans inter_subset_right⟩
    have hdisj : Disjoint (tsupport ψ)
        (Distribution.dsupport
          ⇑(Distribution.mapCLM Complex.ofRealCLM (Distribution.delta (extChartAt I x x)) :
            𝓓'(chartTargetOpens I x, ℂ))) :=
      disjoint_left.2 fun y hy hyD ↦ (hχs hy).1 hyD
    have h0 := Distribution.map_eq_zero_of_disjoint_dsupport
      (Distribution.mapCLM Complex.ofRealCLM (Distribution.delta (extChartAt I x x)) :
        𝓓'(chartTargetOpens I x, ℂ)) hdisj
    have hψ1 : χ (extChartAt I x x) = 1 := interior_subset (hχ1 rfl)
    have h0' : χ (extChartAt I x x) = 0 := by simpa [ψ] using h0
    exact one_ne_zero (hψ1.symm.trans h0')

section SmoothDensities

variable [MeasurableSpace E] [BorelSpace E] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Every regular distribution `ofContinuousFun g f hf.continuous` induced by a smooth function
`f : M → ℂ` has empty wavefront set. -/
theorem waveFrontSet_ofContinuousFun_eq_empty
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) :
    (ofContinuousFun g f hf.continuous).waveFrontSet = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun z hz ↦ ?_
  have hsm : ContDiffOn ℝ ∞
      (fun y ↦ (chartHaarFactor E : ℂ) *
        (g.chartVolumeDensity z.proj ((extChartAt I z.proj).symm y) : ℂ) *
        f ((extChartAt I z.proj).symm y))
      (chartTargetOpens I z.proj) := by
    have hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
        (fun y ↦ g.chartVolumeDensity z.proj ((extChartAt I z.proj).symm y))
        (extChartAt I z.proj).target := by
      refine (g.contMDiffOn_chartVolumeDensity z.proj).comp
        (contMDiffOn_extChartAt_symm (I := I) (n := ∞) z.proj) fun y hy ↦ ?_
      simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source I] using
        (extChartAt I z.proj).symm.map_source hy
    have hρC : ContDiffOn ℝ ∞
        (fun y ↦ (g.chartVolumeDensity z.proj ((extChartAt I z.proj).symm y) : ℂ))
        (chartTargetOpens I z.proj) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 hρ)
    have hfC : ContDiffOn ℝ ∞ (fun y ↦ f ((extChartAt I z.proj).symm y))
        (chartTargetOpens I z.proj) :=
      contDiffOn_comp_extChartAt_symm hf z.proj
    exact (contDiffOn_const.mul hρC).mul hfC
  have hw := Distribution.waveFrontSet_ofFun_eq_empty hsm
  rw [mem_waveFrontSet_iff, inChart_ofContinuousFun, hw] at hz
  exact hz

/-- Every regular distribution `ofContinuousFun g f hf.continuous` induced by a smooth function
`f : M → ℂ` has empty singular support. -/
theorem singularSupport_ofContinuousFun_eq_empty
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) :
    (ofContinuousFun g f hf.continuous).singularSupport = ∅ := by
  rw [← waveFrontSet_eq_empty_iff_singularSupport_eq_empty]
  exact waveFrontSet_ofContinuousFun_eq_empty g hf

end SmoothDensities

end ManifoldDist

end WaveFrontSetTheory

/-! ### 6. Concrete witnesses on Euclidean 2-space -/

section ConcreteWitnesses

private def euclideanTwoMetric :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)) where
  toContMDiffSection :=
    ⟨fun _ ↦ innerSL ℝ, by
      refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
        (F₁ := EuclideanSpace ℝ (Fin 2)) (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (F₂ := EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (W := fun x ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ)
        (c := fun _ ↦ innerSL ℝ) fun a x _ hx₂ ↦ ?_
      ext u v
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space]
      let L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ := innerSL ℝ u
      change ((trivializationAt (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (fun y ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y →L[ℝ] ℝ) a).continuousLinearMapAt
        ℝ x L) v = _
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
      dsimp only
      rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
      rfl⟩
  symm _ := ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply]; exact real_inner_comm v u⟩
  nondegenerate _ := by
    constructor <;> (intro u hu; exact inner_self_eq_zero.1 (hu u))

/-- Witness on `EuclideanSpace ℝ (Fin 2)`: there exists a smooth nondegenerate metric on `ℝ²`
for which the constant unit density has empty wavefront set and empty singular support. -/
theorem euclideanTwo_smoothConst_waveFrontSet_eq_empty :
    ∃ g : ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)),
      let u := ManifoldDist.ofContinuousFun g (fun _ ↦ (1 : ℂ)) continuous_const
      u.waveFrontSet = ∅ ∧ u.singularSupport = ∅ :=
  ⟨euclideanTwoMetric,
    ManifoldDist.waveFrontSet_ofContinuousFun_eq_empty euclideanTwoMetric contMDiff_const,
    ManifoldDist.singularSupport_ofContinuousFun_eq_empty euclideanTwoMetric contMDiff_const⟩

/-- Witness on `EuclideanSpace ℝ (Fin 2)`: the Dirac mass at `0` has nonempty wavefront set
containing `(0, e₀^*)`, singular support `{0}`, and distributional support `{0}`. -/
theorem euclideanTwo_delta_waveFrontSet_witness :
    let δ₀ := ManifoldDist.delta (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (0 : EuclideanSpace ℝ (Fin 2))
    let ξ₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 (1 : ℝ))
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (0 : EuclideanSpace ℝ (Fin 2)) ξ₀ ∈
        δ₀.waveFrontSet ∧
      δ₀.waveFrontSet.Nonempty ∧
      δ₀.singularSupport = {(0 : EuclideanSpace ℝ (Fin 2))} ∧
      δ₀.dsupport = {(0 : EuclideanSpace ℝ (Fin 2))} := by
  intro δ₀ ξ₀
  have hξ₀ : ξ₀ ≠ 0 := by
    intro h0
    have hval : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 (1 : ℝ))) (EuclideanSpace.single 0 (1 : ℝ)) = 0 :=
      congrArg (fun L ↦ L (EuclideanSpace.single 0 (1 : ℝ))) h0
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left] at hval
    simp at hval
  have hmem : TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (0 : EuclideanSpace ℝ (Fin 2)) ξ₀ ∈ δ₀.waveFrontSet := by
    rw [ManifoldDist.waveFrontSet_delta]; exact ⟨rfl, hξ₀⟩
  exact ⟨hmem, ⟨_, hmem⟩, ManifoldDist.singularSupport_delta 0, ManifoldDist.dsupport_delta 0⟩
end ConcreteWitnesses
end Microlocal
end
