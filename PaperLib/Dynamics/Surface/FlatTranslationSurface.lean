module

public import PaperLib.Geometry.StrebelDessinModuli.QuadraticDifferential.Divisor
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.MetricSpace.Completion
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.SMulGroupoid
public import TauCeti.Geometry.Manifold.Topology

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.HasPrimitives
import TauCeti.Analysis.Complex.LocalNormalForm
import TauCeti.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.RiemannSurface.Differential.IdentityTheorem
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

/-!
# Flat Translation and Half-Translation Surfaces, Normal Forms, and Completion Singularities

General differential-geometric, complex-analytic, and metric foundations of translation surfaces
and half-translation surfaces (of finite or infinite topological type):

* **Planar translation and half-translation groupoids and flat Riemannian geometry**:
  `Dynamics.PlanarHalfTranslation`, `Dynamics.pureTranslationSubgroup`,
  `Dynamics.translationGroupoid`, `Dynamics.halfTranslationGroupoid`, the canonical flat `C^ω`
  Riemannian metric `Dynamics.flatRiemannianMetric`, distance `Dynamics.flatEDist` /
  `Dynamics.flatDist`, metric space `Dynamics.flatMetricSpace`, local Euclidean chart isometry
  `Dynamics.flatEDist_eq_edist_of_ball`, and Riemannian area measure `Dynamics.flatAreaMeasure`.
* **Canonical differentials and analytic local normal forms**:
  on any translation (resp. half-translation) manifold, `Dynamics.canonicalTranslationOneForm`
  (resp. `Dynamics.canonicalHalfTranslationQuadDiff`) has unit coordinate coefficient in every
  flat chart; conversely, for any holomorphic `1`-form `ω`, flat charts exist near every regular
  point (`Dynamics.exists_isFlatChart`), transition maps between flat charts lie in
  `translationGroupoid` (`Dynamics.flatChart_symm_trans_mem_translationGroupoid`), and near a zero
  of finite order `k` there exists a centered holomorphic chart in which `ω = (k + 1) z^k dz`
  (`Dynamics.exists_centered_chart_oneForm_pow`).
* **Constructive vertex cone-angle quantization and completion singularities**:
  closed translation corner cycles quantize total cone angle to integer multiples of `2π`
  (`Dynamics.PolygonCornerCycle.sum_sectorAngle_eq_two_pi_mul`), squaring `ω` embeds analytic
  translation surfaces into analytic half-translation surfaces
  (`Dynamics.AnalyticTranslationSurface.toHalfTranslation`), and metric completion
  `Dynamics.FlatCompletion` classifies regular, conical, infinite-angle, and wild singularities
  (`Dynamics.IsTameSingularityAssignment`, `Dynamics.IsWildSingularityAssignment`).
-/

public section
noncomputable section

open Bundle Complex Filter Function IsManifold MeasureTheory Metric Set Topology
open TauCeti.RiemannSurface
open scoped Bundle ComplexConjugate ContDiff ENNReal Manifold MatrixGroups NNReal Pointwise

namespace Dynamics

/-! ### 1. Planar Half-Translations, Structure Groupoids, and Flat Riemannian Metric -/

/-- Element `(flip, trans)` of the planar half-translation group `{±1} ⋉ ℂ` acting on `ℂ` by
`z ↦ (-1)^flip * z + trans` (`false` gives `+z + trans`, `true` gives `-z + trans`). -/
@[ext]
structure PlanarHalfTranslation where
  /-- Half-turn flag (`false` for `+1`, `true` for `-1`). -/
  flip : Bool
  /-- Planar translation vector in `ℂ`. -/
  trans : ℂ

namespace PlanarHalfTranslation

/-- Sign scalar `±1 ∈ ℂ` associated with `flip : Bool`. -/
def signComplex (b : Bool) : ℂ := if b then -1 else 1

@[simp] theorem signComplex_false : signComplex false = 1 := by rfl
@[simp] theorem signComplex_true : signComplex true = -1 := by rfl

@[simp]
theorem signComplex_bne (a b : Bool) : signComplex (bne a b) = signComplex a * signComplex b := by
  cases a <;> cases b <;> simp

@[simp]
theorem signComplex_mul_self (a : Bool) : signComplex a * signComplex a = 1 := by
  cases a <;> simp

instance instOne : One PlanarHalfTranslation := ⟨⟨false, 0⟩⟩

@[simp] theorem one_flip : (1 : PlanarHalfTranslation).flip = false := by rfl
@[simp] theorem one_trans : (1 : PlanarHalfTranslation).trans = 0 := by rfl

instance instMul : Mul PlanarHalfTranslation :=
  ⟨fun a b ↦ ⟨bne a.flip b.flip, signComplex a.flip * b.trans + a.trans⟩⟩

@[simp]
theorem mul_flip (a b : PlanarHalfTranslation) : (a * b).flip = bne a.flip b.flip := by rfl

@[simp]
theorem mul_trans (a b : PlanarHalfTranslation) :
    (a * b).trans = signComplex a.flip * b.trans + a.trans := by rfl

instance instInv : Inv PlanarHalfTranslation :=
  ⟨fun a ↦ ⟨a.flip, -(signComplex a.flip * a.trans)⟩⟩

@[simp] theorem inv_flip (a : PlanarHalfTranslation) : a⁻¹.flip = a.flip := by rfl

@[simp]
theorem inv_trans (a : PlanarHalfTranslation) :
    a⁻¹.trans = -(signComplex a.flip * a.trans) := by rfl

instance instGroup : Group PlanarHalfTranslation where
  mul_assoc a b c := by
    ext
    · simp only [mul_flip]
      cases a.flip <;> cases b.flip <;> cases c.flip <;> decide
    · cases a.flip <;> cases b.flip <;> simp <;> ring
  one_mul a := by
    ext
    · simp only [mul_flip, one_flip]
      cases a.flip <;> decide
    · simp
  mul_one a := by
    ext
    · simp only [mul_flip, one_flip]
      cases a.flip <;> decide
    · cases a.flip <;> simp
  inv_mul_cancel a := by
    ext
    · simp only [mul_flip, inv_flip, one_flip]
      cases a.flip <;> decide
    · cases a.flip <;> simp

instance instMulActionComplex : MulAction PlanarHalfTranslation ℂ where
  smul g z := signComplex g.flip * z + g.trans
  one_smul z := by change signComplex false * z + 0 = z; simp
  mul_smul a b z := by
    change signComplex (bne a.flip b.flip) * z + (signComplex a.flip * b.trans + a.trans) =
      signComplex a.flip * (signComplex b.flip * z + b.trans) + a.trans
    rw [signComplex_bne]
    ring

@[simp]
theorem smul_apply (g : PlanarHalfTranslation) (z : ℂ) :
    g • z = signComplex g.flip * z + g.trans := by rfl

instance instContinuousConstSMul : ContinuousConstSMul PlanarHalfTranslation ℂ where
  continuous_const_smul g := by
    change Continuous fun z : ℂ ↦ signComplex g.flip * z + g.trans
    fun_prop

/-- Pure planar translation `z ↦ z + c` as a `PlanarHalfTranslation`. -/
def translation (c : ℂ) : PlanarHalfTranslation := ⟨false, c⟩

@[simp] theorem translation_flip (c : ℂ) : (translation c).flip = false := by rfl
@[simp] theorem translation_trans (c : ℂ) : (translation c).trans = c := by rfl

theorem translation_smul (c z : ℂ) : translation c • z = z + c := by
  simp [translation]

end PlanarHalfTranslation

/-- Subgroup `{g : PlanarHalfTranslation | g.flip = false}` of pure planar translations
`z ↦ z + c`. -/
def pureTranslationSubgroup : Subgroup PlanarHalfTranslation where
  carrier := {g | g.flip = false}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, PlanarHalfTranslation.mul_flip] at *
    rw [ha, hb]
    rfl
  inv_mem' {a} ha := ha

@[simp]
theorem mem_pureTranslationSubgroup_iff {g : PlanarHalfTranslation} :
    g ∈ pureTranslationSubgroup ↔ g.flip = false := Iff.rfl

instance instContinuousConstSMulPureTranslation :
    ContinuousConstSMul pureTranslationSubgroup ℂ where
  continuous_const_smul g := continuous_const_smul g.1

/-- Structure groupoid on `ℂ` whose local transitions are pure translations `w ↦ w + c`. -/
def translationGroupoid : StructureGroupoid ℂ :=
  TauCeti.smulGroupoid pureTranslationSubgroup ℂ

theorem translationGroupoid_def :
    translationGroupoid = TauCeti.smulGroupoid pureTranslationSubgroup ℂ := by rfl

/-- Structure groupoid on `ℂ` whose local transitions are half-translations `w ↦ ±w + c`. -/
def halfTranslationGroupoid : StructureGroupoid ℂ :=
  TauCeti.smulGroupoid PlanarHalfTranslation ℂ

theorem halfTranslationGroupoid_def :
    halfTranslationGroupoid = TauCeti.smulGroupoid PlanarHalfTranslation ℂ := by rfl

/-- Every translation transition is a half-translation transition. -/
theorem translationGroupoid_le_halfTranslationGroupoid :
    translationGroupoid ≤ halfTranslationGroupoid :=
  TauCeti.smulGroupoid_le fun g ↦ ⟨g.1, fun _ ↦ rfl⟩

/-- Local characterization of `translationGroupoid`. -/
theorem mem_translationGroupoid_iff {e : OpenPartialHomeomorph ℂ ℂ} :
    e ∈ translationGroupoid ↔ ∀ z ∈ e.source, ∃ c : ℂ, e =ᶠ[𝓝 z] fun w ↦ w + c := by
  rw [translationGroupoid_def, TauCeti.mem_smulGroupoid_iff]
  refine forall₂_congr fun z _ ↦ ⟨fun ⟨g, hg⟩ ↦ ⟨g.1.trans, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · refine hg.trans (Eventually.of_forall fun w ↦ ?_)
    change PlanarHalfTranslation.signComplex g.1.flip * w + g.1.trans = w + g.1.trans
    rw [mem_pureTranslationSubgroup_iff.mp g.2]
    simp
  · refine ⟨⟨PlanarHalfTranslation.translation c, rfl⟩,
      hc.trans (Eventually.of_forall fun w ↦ ?_)⟩
    exact (PlanarHalfTranslation.translation_smul c w).symm

/-- Local characterization of `halfTranslationGroupoid`. -/
theorem mem_halfTranslationGroupoid_iff {e : OpenPartialHomeomorph ℂ ℂ} :
    e ∈ halfTranslationGroupoid ↔
      ∀ z ∈ e.source, ∃ (ε c : ℂ), (ε = 1 ∨ ε = -1) ∧ e =ᶠ[𝓝 z] fun w ↦ ε * w + c := by
  rw [halfTranslationGroupoid_def, TauCeti.mem_smulGroupoid_iff]
  refine forall₂_congr fun z _ ↦ ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨ε, c, hε, hc⟩ ↦ ?_⟩
  · refine ⟨PlanarHalfTranslation.signComplex g.flip, g.trans, ?_,
      hg.trans (Eventually.of_forall fun _ ↦ rfl)⟩
    cases g.flip <;> simp
  · rcases hε with rfl | rfl
    · refine ⟨⟨false, c⟩, hc.trans (Eventually.of_forall fun w ↦ ?_)⟩
      simp
    · refine ⟨⟨true, c⟩, hc.trans (Eventually.of_forall fun w ↦ ?_)⟩
      simp

private theorem halfTranslationGroupoid_contDiffOn {e : OpenPartialHomeomorph ℂ ℂ}
    (he : e ∈ halfTranslationGroupoid) : ContDiffOn ℂ ω e e.source := by
  intro z hz
  obtain ⟨ε, c, -, hfg⟩ := mem_halfTranslationGroupoid_iff.mp he z hz
  exact ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffAt.congr_of_eventuallyEq
    hfg |>.contDiffWithinAt

/-- Every half-translation transition map is complex analytic (`contDiffGroupoid ω 𝓘(ℂ)`). -/
theorem halfTranslationGroupoid_le_contDiffGroupoid :
    halfTranslationGroupoid ≤ contDiffGroupoid ω 𝓘(ℂ) := fun e he ↦
  ⟨by simpa [contDiffPregroupoid] using halfTranslationGroupoid_contDiffOn he,
    by simpa [contDiffPregroupoid] using
      halfTranslationGroupoid_contDiffOn (halfTranslationGroupoid.symm he)⟩

/-- Every translation transition map is complex analytic (`contDiffGroupoid ω 𝓘(ℂ)`). -/
theorem translationGroupoid_le_contDiffGroupoid :
    translationGroupoid ≤ contDiffGroupoid ω 𝓘(ℂ) :=
  translationGroupoid_le_halfTranslationGroupoid.trans halfTranslationGroupoid_le_contDiffGroupoid

/-- A half-translation charted space is a complex analytic `1`-manifold. -/
theorem isManifold_of_hasGroupoid_halfTranslationGroupoid (M : Type*) [TopologicalSpace M]
    [ChartedSpace ℂ M] [HasGroupoid M halfTranslationGroupoid] : IsManifold 𝓘(ℂ) ω M :=
  { hasGroupoid_of_le ‹HasGroupoid M halfTranslationGroupoid›
      halfTranslationGroupoid_le_contDiffGroupoid with }

/-- A translation charted space is a half-translation charted space. -/
theorem hasGroupoid_halfTranslation_of_translation (M : Type*) [TopologicalSpace M]
    [ChartedSpace ℂ M] [HasGroupoid M translationGroupoid] :
    HasGroupoid M halfTranslationGroupoid :=
  hasGroupoid_of_le ‹HasGroupoid M translationGroupoid›
    translationGroupoid_le_halfTranslationGroupoid

/-- A translation charted space is a complex analytic `1`-manifold. -/
theorem isManifold_of_hasGroupoid_translationGroupoid (M : Type*) [TopologicalSpace M]
    [ChartedSpace ℂ M] [HasGroupoid M translationGroupoid] : IsManifold 𝓘(ℂ) ω M :=
  have : HasGroupoid M halfTranslationGroupoid := hasGroupoid_halfTranslation_of_translation M
  isManifold_of_hasGroupoid_halfTranslationGroupoid M

/-- A half-translation charted space is a real analytic `2`-manifold modelled on `𝓘(ℝ, ℂ)`. -/
theorem isManifold_real_of_halfTranslation (M : Type*) [TopologicalSpace M]
    [ChartedSpace ℂ M] [HasGroupoid M halfTranslationGroupoid] : IsManifold 𝓘(ℝ, ℂ) ω M :=
  (isManifold_of_hasGroupoid_halfTranslationGroupoid M).restrictScalars ℝ

private theorem hasFDerivAt_sign_mul_add (ε : ℝ) (c z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ (ε : ℂ) * w + c)
      (ε • ContinuousLinearMap.id ℝ ℂ) z := by
  have hd : HasDerivAt (fun w : ℂ ↦ (ε : ℂ) * w + c) (ε : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (ε : ℂ)).add_const c
  convert hd.hasFDerivAt.restrictScalars ℝ using 1
  ext v
  simp [ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul, mul_comm]

private theorem chartTransition_halfTrans_isometry {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [HasGroupoid M halfTranslationGroupoid] {x₀ x : M}
    (hx : x ∈ (chartAt ℂ x₀).source) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      fderiv ℝ (chartAt ℂ x ∘ (chartAt ℂ x₀).symm) (chartAt ℂ x₀ x) =
        ε • ContinuousLinearMap.id ℝ ℂ := by
  have hmem : chartAt ℂ x₀ x ∈ ((chartAt ℂ x₀).symm ≫ₕ chartAt ℂ x).source := by
    simp [hx, mem_chart_source]
  obtain ⟨ε, c, hε, hev⟩ := mem_halfTranslationGroupoid_iff.mp
    (StructureGroupoid.compatible halfTranslationGroupoid (chart_mem_atlas ℂ x₀)
      (chart_mem_atlas ℂ x)) (chartAt ℂ x₀ x) hmem
  rcases hε with rfl | rfl
  · refine ⟨1, Or.inl rfl, ?_⟩
    have hfdR := (hasFDerivAt_sign_mul_add 1 c (chartAt ℂ x₀ x)).congr_of_eventuallyEq
      (by simpa using hev)
    exact hfdR.fderiv
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have hfdR := (hasFDerivAt_sign_mul_add (-1) c (chartAt ℂ x₀ x)).congr_of_eventuallyEq
      (by simpa using hev)
    exact hfdR.fderiv

local instance instIsNormableSpaceTangentRealComplex {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] (x : M) : IsNormableSpace ℝ (TangentSpace 𝓘(ℝ, ℂ) x) :=
  instIsNormableSpaceTangentSpace 𝓘(ℝ, ℂ) x

/-- Read a real tangent vector `v : TangentSpace 𝓘(ℝ, ℂ) x` as a complex number in `ℂ`. -/
def tangentToComplex {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {x : M}
    (v : TangentSpace 𝓘(ℝ, ℂ) x) : ℂ := v

private theorem mvfderiv_chartAt_self_apply {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] (x : M) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ x) x v = tangentToComplex v := by
  unfold tangentToComplex
  refine TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt ?_ v
  exact Eventually.of_forall fun z ↦ by simp [extChartAt]

/-- Canonical flat `C^ω` Riemannian metric on any half-translation (hence any translation)
manifold `M`, induced by the Euclidean inner product of `ℂ` in flat charts. -/
def flatRiemannianMetric (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [HasGroupoid M halfTranslationGroupoid] :
    have : IsManifold 𝓘(ℝ, ℂ) ω M := isManifold_real_of_halfTranslation M
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ω ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  let _ : IsManifold 𝓘(ℝ, ℂ) ω M := isManifold_real_of_halfTranslation M
  let g₀ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (riemannianMetricVectorSpace ℂ).inner 0
  { inner x := g₀.bilinearComp
      (mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ x) x) (mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ x) x)
    symm x v w := by
      change inner ℝ (mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ x) x v) (mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ x) x w) =
        inner ℝ (mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ x) x w) (mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ x) x v)
      exact real_inner_comm _ _
    pos x _ hv := by
      have hinj : Function.Injective (mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ x) x) := fun v₁ v₂ h ↦ by
        rw [mvfderiv_chartAt_self_apply, mvfderiv_chartAt_self_apply] at h
        exact h
      change 0 < inner ℝ (mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ x) x _)
        (mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ x) x _)
      exact real_inner_self_pos.2 ((map_ne_zero_iff _ hinj).2 hv)
    isVonNBounded x := by
      have hinj : Function.Injective (mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ x) x) := fun v₁ v₂ h ↦ by
        rw [mvfderiv_chartAt_self_apply, mvfderiv_chartAt_self_apply] at h
        exact h
      let A : ℂ →L[ℝ] ℂ := mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ x) x
      obtain ⟨K, -, hK⟩ := A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
      refine NormedSpace.isVonNBounded_of_isBounded ℝ (E := ℂ)
        ((hK.isBounded_preimage (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1))).subset ?_)
      intro v hv
      have hv' : inner ℝ (A v) (A v) < 1 := hv
      rw [real_inner_self_eq_norm_sq] at hv'
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, ContinuousLinearMap.coe_coe]
      nlinarith only [hv']
    contMDiff x₀ := (contMDiffAt_section_iff x₀).2 <| by
      refine (contMDiffAt_const (c := g₀)).congr_of_eventuallyEq ?_
      filter_upwards [(chartAt ℂ x₀).open_source.mem_nhds (mem_chart_source ℂ x₀)] with x hx
      obtain ⟨ε, hε, hfd⟩ := chartTransition_halfTrans_isometry hx
      ext v w
      rw [Bundle.trivializationAt_bilinearForm_apply hx]
      let tv : TangentSpace 𝓘(ℝ, ℂ) x := tangentCoordChange 𝓘(ℝ, ℂ) x₀ x x v
      let tw : TangentSpace 𝓘(ℝ, ℂ) x := tangentCoordChange 𝓘(ℝ, ℂ) x₀ x x w
      change inner ℝ (mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ x) x tv)
          (mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ x) x tw) = inner ℝ v w
      rw [mvfderiv_chartAt_self_apply, mvfderiv_chartAt_self_apply]
      change inner ℝ (tangentCoordChange 𝓘(ℝ, ℂ) x₀ x x v)
        (tangentCoordChange 𝓘(ℝ, ℂ) x₀ x x w) = inner ℝ v w
      have hcoord : tangentCoordChange 𝓘(ℝ, ℂ) x₀ x x = ε • ContinuousLinearMap.id ℝ ℂ := by
        simpa [tangentCoordChange, extChartAt] using hfd
      rw [hcoord]
      rcases hε with rfl | rfl <;> simp }

@[simp]
theorem flatRiemannianMetric_inner (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [HasGroupoid M halfTranslationGroupoid]
    (x : M) (v w : TangentSpace 𝓘(ℝ, ℂ) x) :
    let _ : IsManifold 𝓘(ℝ, ℂ) ω M := isManifold_real_of_halfTranslation M
    (flatRiemannianMetric M).inner x v w =
      inner ℝ (tangentToComplex v) (tangentToComplex w) := by
  change inner ℝ (mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ x) x v) (mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ x) x w) =
    inner ℝ (tangentToComplex v) (tangentToComplex w)
  rw [mvfderiv_chartAt_self_apply, mvfderiv_chartAt_self_apply]

/-- In any chart in `halfTranslationGroupoid.maximalAtlas M`, the real vector-valued differential
preserves the Euclidean inner product. -/
theorem inner_mvfderiv_of_mem_halfTranslation {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [HasGroupoid M halfTranslationGroupoid] {e : OpenPartialHomeomorph M ℂ}
    (he : e ∈ halfTranslationGroupoid.maximalAtlas M) {y : M} (hy : y ∈ e.source)
    (v w : TangentSpace 𝓘(ℝ, ℂ) y) :
    inner ℝ (mvfderiv 𝓘(ℝ, ℂ) e y v) (mvfderiv 𝓘(ℝ, ℂ) e y w) =
      inner ℝ (tangentToComplex v) (tangentToComplex w) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ω M := isManifold_real_of_halfTranslation M
  have hmem : chartAt ℂ y y ∈ ((chartAt ℂ y).symm ≫ₕ e).source := by
    simp [hy, mem_chart_source]
  obtain ⟨ε, c, hε, hev⟩ := mem_halfTranslationGroupoid_iff.mp
    ((he (chartAt ℂ y) (chart_mem_atlas ℂ y)).2) (chartAt ℂ y y) hmem
  have hcomp : e =ᶠ[𝓝 y] ((fun u : ℂ ↦ ε * u + c) ∘ chartAt ℂ y) := by
    filter_upwards [((chartAt ℂ y).continuousAt (mem_chart_source ℂ y)).eventually hev,
      (chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y)] with z hz hzs
    dsimp only [Function.comp_apply]
    simpa [(chartAt ℂ y).left_inv hzs] using hz
  have hmd_chart : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ y) y :=
    mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ y) (mem_chart_source ℂ y)
  rw [hcomp.mvfderiv_eq]
  rcases hε with rfl | rfl
  · have hfd : HasFDerivAt (fun w : ℂ ↦ (1 : ℂ) * w + c)
        ((1 : ℝ) • ContinuousLinearMap.id ℝ ℂ) (chartAt ℂ y y) := by
      simpa only [Complex.ofReal_one] using hasFDerivAt_sign_mul_add 1 c (chartAt ℂ y y)
    have h1 := TauCeti.mvfderiv_comp_apply_of_differentiableAt (I := 𝓘(ℝ, ℂ))
      hfd.differentiableAt hmd_chart
    rw [h1 v, h1 w, hfd.fderiv, mvfderiv_chartAt_self_apply, mvfderiv_chartAt_self_apply]
    simp
  · have hfd : HasFDerivAt (fun w : ℂ ↦ (-1 : ℂ) * w + c)
        ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℂ) (chartAt ℂ y y) := by
      simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
        hasFDerivAt_sign_mul_add (-1) c (chartAt ℂ y y)
    have h1 := TauCeti.mvfderiv_comp_apply_of_differentiableAt (I := 𝓘(ℝ, ℂ))
      hfd.differentiableAt hmd_chart
    rw [h1 v, h1 w, hfd.fderiv, mvfderiv_chartAt_self_apply, mvfderiv_chartAt_self_apply]
    simp

/-- Extended flat Riemannian distance on a half-translation manifold `M`. -/
def flatEDist (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [HasGroupoid M halfTranslationGroupoid] (x y : M) : ℝ≥0∞ :=
  let _ : IsManifold 𝓘(ℝ, ℂ) ω M := isManifold_real_of_halfTranslation M
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    ⟨(flatRiemannianMetric M).toRiemannianMetric⟩
  Manifold.riemannianEDist 𝓘(ℝ, ℂ) x y

theorem flatEDist_def (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [HasGroupoid M halfTranslationGroupoid] (x y : M) :
    flatEDist M x y =
      let _ : IsManifold 𝓘(ℝ, ℂ) ω M := isManifold_real_of_halfTranslation M
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
        ⟨(flatRiemannianMetric M).toRiemannianMetric⟩
      Manifold.riemannianEDist 𝓘(ℝ, ℂ) x y := by rfl

/-- Real-valued flat distance `(flatEDist M x y).toReal` on `M`. -/
def flatDist (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [HasGroupoid M halfTranslationGroupoid] (x y : M) : ℝ :=
  (flatEDist M x y).toReal

@[simp]
theorem flatDist_def (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [HasGroupoid M halfTranslationGroupoid] (x y : M) :
    flatDist M x y = (flatEDist M x y).toReal := by rfl

theorem flatEDist_comm {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [HasGroupoid M halfTranslationGroupoid] (x y : M) :
    flatEDist M x y = flatEDist M y x := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ω M := isManifold_real_of_halfTranslation M
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    ⟨(flatRiemannianMetric M).toRiemannianMetric⟩
  exact Manifold.riemannianEDist_comm

theorem flatEDist_triangle {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [HasGroupoid M halfTranslationGroupoid] (x y z : M) :
    flatEDist M x z ≤ flatEDist M x y + flatEDist M y z := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ω M := isManifold_real_of_halfTranslation M
  let _ : RiemannianBundle (fun u : M ↦ TangentSpace 𝓘(ℝ, ℂ) u) :=
    ⟨(flatRiemannianMetric M).toRiemannianMetric⟩
  exact Manifold.riemannianEDist_triangle

/-- Compatible `MetricSpace` induced by `flatEDist` on any preconnected Hausdorff half-translation
manifold `M`. -/
@[instance_reducible]
def flatMetricSpace (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [HasGroupoid M halfTranslationGroupoid] [PreconnectedSpace M] :
    MetricSpace M :=
  let _ : IsManifold 𝓘(ℝ, ℂ) ω M := isManifold_real_of_halfTranslation M
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ℂ M
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    ⟨(flatRiemannianMetric M).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ω ℂ (fun z : M ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    Bundle.instIsContMDiffRiemannianBundle (flatRiemannianMetric M)
  let _ : IsContinuousRiemannianBundle ℂ (fun z : M ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := ω)
  TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) M

/-- Canonical Riemannian flat area measure on a Lindelöf Borel half-translation manifold `M`. -/
def flatAreaMeasure (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [HasGroupoid M halfTranslationGroupoid] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] :
    Measure M :=
  let _ : IsManifold 𝓘(ℝ, ℂ) ω M := isManifold_real_of_halfTranslation M
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    ⟨(flatRiemannianMetric M).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ω ℂ (fun z : M ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    Bundle.instIsContMDiffRiemannianBundle (flatRiemannianMetric M)
  let _ : IsContinuousRiemannianBundle ℂ (fun z : M ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := ω)
  TauCeti.riemannianVolume 𝓘(ℝ, ℂ) M

/-- Local finiteness of `flatAreaMeasure` (hence finite area on compact manifolds). -/
theorem isLocallyFiniteMeasure_flatAreaMeasure (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [HasGroupoid M halfTranslationGroupoid] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] :
    IsLocallyFiniteMeasure (flatAreaMeasure M) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ω M := isManifold_real_of_halfTranslation M
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    ⟨(flatRiemannianMetric M).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ω ℂ (fun z : M ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    Bundle.instIsContMDiffRiemannianBundle (flatRiemannianMetric M)
  let _ : IsContinuousRiemannianBundle ℂ (fun z : M ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := ω)
  exact TauCeti.isLocallyFiniteMeasure_riemannianVolume

/-- On a flat coordinate ball `e ⁻¹' ball (e x₀) (δ / 3)` with `ball (e x₀) δ ⊆ e.target`, the
global Riemannian extended distance `flatEDist M x y` coincides with Euclidean distance
`edist (e x) (e y)`. -/
theorem flatEDist_eq_edist_of_ball {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [HasGroupoid M halfTranslationGroupoid] {e : OpenPartialHomeomorph M ℂ}
    (he : e ∈ halfTranslationGroupoid.maximalAtlas M) {x₀ : M}
    {δ : ℝ} (hδ : 0 < δ) (hball : ball (e x₀) δ ⊆ e.target)
    {x y : M} (hx : x ∈ e.source) (hy : y ∈ e.source)
    (hxb : e x ∈ ball (e x₀) (δ / 3)) (hyb : e y ∈ ball (e x₀) (δ / 3)) :
    flatEDist M x y = edist (e x) (e y) := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ω M := isManifold_real_of_halfTranslation M
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    ⟨(flatRiemannianMetric M).toRiemannianMetric⟩
  have hemax_r : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ω M := by
    let _ : IsManifold 𝓘(ℂ) ω M := isManifold_of_hasGroupoid_halfTranslationGroupoid M
    exact IsManifold.maximalAtlas_subset_restrictScalars ℝ
      (StructureGroupoid.maximalAtlas_mono halfTranslationGroupoid_le_contDiffGroupoid he)
  have heC : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e e.source :=
    (contMDiffOn_of_mem_maximalAtlas hemax_r).of_le (by simp)
  have hesC : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e.symm e.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas hemax_r).of_le (by simp)
  have hnorm_mv : ∀ z ∈ e.source, ∀ v : TangentSpace 𝓘(ℝ, ℂ) z,
      ‖mvfderiv 𝓘(ℝ, ℂ) e z v‖ = ‖v‖ := fun z hz v ↦ by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    refine congrArg Real.sqrt ?_
    rw [(flatRiemannianMetric M).inner_riemannianBundle z v v, flatRiemannianMetric_inner]
    exact inner_mvfderiv_of_mem_halfTranslation he hz v v
  have hnorm_e : ∀ z ∈ e.source, ∀ v : TangentSpace 𝓘(ℝ, ℂ) z,
      ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z v‖ = ‖v‖ := fun z hz v ↦ by
    rw [norm_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace_apply,
      ← mvfderiv_apply_eq_mfderiv_apply, hnorm_mv z hz v]
  have hnorm_es : ∀ w ∈ e.target, ∀ v : ℂ,
      ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm w v‖ = ‖v‖ := fun w hw v ↦ by
    have hz : e.symm w ∈ e.source := e.map_target hw
    let vt : TangentSpace 𝓘(ℝ, ℂ) w := v
    have hid : mvfderiv 𝓘(ℝ, ℂ) e (e.symm w)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm w vt) = v := by
      rw [mvfderiv_apply_eq_mfderiv_apply]
      have hc : (e ∘ e.symm) =ᶠ[𝓝 w] id := e.eventually_right_inverse hw
      have hm := mfderiv_comp w
        ((heC _ hz).contMDiffAt (e.open_source.mem_nhds hz) |>.mdifferentiableAt one_ne_zero)
        ((hesC _ hw).contMDiffAt (e.open_target.mem_nhds hw) |>.mdifferentiableAt one_ne_zero)
      rw [hc.mfderiv_eq, mfderiv_id] at hm
      exact (DFunLike.congr_fun hm vt).symm
    rw [← hnorm_mv (e.symm w) hz (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm w vt), hid]
  refine le_antisymm ?_ ?_
  · let c : ℝ → ℂ := fun τ ↦ e x + τ • (e y - e x)
    have hcseg : ∀ τ ∈ Icc (0 : ℝ) 1, c τ ∈ e.target := fun τ hτ ↦ by
      refine hball (ball_subset_ball (by linarith)
        ((convex_ball (e x₀) (δ / 3)).segment_subset hxb hyb ?_))
      rw [segment_eq_image']
      exact ⟨τ, hτ, rfl⟩
    have hcderiv : ∀ τ : ℝ, HasDerivAt c (e y - e x) τ := fun τ ↦
      (((hasDerivAt_id' τ).smul_const (e y - e x)).const_add (e x)).congr_deriv (one_smul ℝ _)
    have hc_cm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 c := by
      rw [contMDiff_iff_contDiff]
      exact contDiff_const.add (contDiff_id.smul contDiff_const)
    have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (e.symm ∘ c) (Icc 0 1) := fun τ hτ ↦
      ((hesC (c τ) (hcseg τ hτ)).contMDiffAt
        (e.open_target.mem_nhds (hcseg τ hτ))).comp_contMDiffWithinAt τ
          hc_cm.contMDiffAt.contMDiffWithinAt
    have h0 : (e.symm ∘ c) 0 = x := by simp [c, e.left_inv hx]
    have h1 : (e.symm ∘ c) 1 = y := by simp [c, e.left_inv hy]
    refine (Manifold.riemannianEDist_le_pathELength hsmooth h0 h1 zero_le_one).trans ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo, edist_comm (e x) (e y), edist_dist,
      dist_eq_norm, ← show ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal ‖e y - e x‖ =
        ENNReal.ofReal ‖e y - e x‖ by simp]
    refine setLIntegral_mono' measurableSet_Ioo fun τ hτ ↦ ?_
    have hτ' := hcseg τ (Ioo_subset_Icc_self hτ)
    have hm1 := ((hesC (c τ) hτ').contMDiffAt (e.open_target.mem_nhds hτ')).mdifferentiableAt
      one_ne_zero
    have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (e.symm ∘ c) τ (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (c τ) (e y - e x) := by
      rw [← TauCeti.Manifold.curveVelocity_apply (I := 𝓘(ℝ, ℂ))]
      exact hm1.curveVelocity_comp_mfderiv (hcderiv τ)
    have hvel_norm : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (e.symm ∘ c) τ 1‖ = ‖e y - e x‖ := by
      change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (e.symm ∘ c) τ (1 : ℝ)‖ = ‖e y - e x‖
      rw [hvel, hnorm_es (c τ) hτ' (e y - e x)]
    rw [← ofReal_norm, hvel_norm]
  · refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
    let Uδ : Set M := e.source ∩ e ⁻¹' ball (e x₀) δ
    have hUδ_open : IsOpen Uδ := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
    have hcase : ∀ (b : ℝ) (_ : 0 ≤ b) (_ : b ≤ 1) (_ : ∀ t ∈ Icc 0 b, γ t ∈ Uδ),
        edist (e x) (e (γ b)) ≤ Manifold.pathELength 𝓘(ℝ, ℂ) γ 0 b := fun b hb0 hb1 hsub ↦ by
      have hγb : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ (Icc 0 b) :=
        hγ.mono fun t ht ↦ ⟨ht.1, ht.2.trans hb1⟩
      have he_comp : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (e ∘ γ) (Icc 0 b) := fun t ht ↦
        ((heC _ (hsub t ht).1).contMDiffAt
          (e.open_source.mem_nhds (hsub t ht).1)).comp_contMDiffWithinAt t (hγb t ht)
      have hbd := TauCeti.Manifold.enorm_sub_le_mul_pathELength (I := 𝓘(ℝ, ℂ)) (f := e) (γ := γ)
        (C := 1) hb0 (hγb.mdifferentiableOn one_ne_zero) he_comp
        (fun t ht ↦ ((heC _ (hsub t ht).1).contMDiffAt
          (e.open_source.mem_nhds (hsub t ht).1)).mdifferentiableAt one_ne_zero)
        (fun t ht ↦ by
          simp only [ENNReal.coe_one, one_mul]
          let w : TangentSpace 𝓘(ℝ, ℂ) (γ t) := mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ (Icc 0 b) t 1
          change ‖mvfderiv 𝓘(ℝ, ℂ) e (γ t) w‖ₑ ≤ ‖w‖ₑ
          rw [← ofReal_norm, ← ofReal_norm, hnorm_mv (γ t) (hsub t ht).1 w])
      simpa [hγ0, edist_comm (e x) (e (γ b)), eDist_eq_eNorm_sub] using hbd
    by_cases hall : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Uδ
    · simpa [hγ1] using hcase 1 zero_le_one le_rfl hall
    · push Not at hall
      let S : Set ℝ := (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ''
        {t : Icc (0 : ℝ) 1 | γ t.1 ∉ Uδ}
      have hS_eq : S = {t ∈ Icc (0 : ℝ) 1 | γ t ∉ Uδ} := by
        ext t
        simp only [S, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
        exact ⟨fun ⟨u, hu, hnot, htu⟩ ↦ htu ▸ ⟨hu, hnot⟩, fun ⟨ht, hnot⟩ ↦ ⟨t, ht, hnot, rfl⟩⟩
      have hS_closed : IsClosed S :=
        isClosed_Icc.isClosedEmbedding_subtypeVal.isClosedMap _
          (hUδ_open.isClosed_compl.preimage hγ.continuousOn.domRestrict)
      rw [hS_eq] at hS_closed
      obtain ⟨t_bad, ht_bad⟩ := hall
      let S' : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ Uδ}
      have hS_ne : S'.Nonempty := ⟨t_bad, ht_bad⟩
      have hS_bdd : BddBelow S' := ⟨0, fun t ht ↦ ht.1.1⟩
      let t₁ := sInf S'
      have ht₁_mem : t₁ ∈ S' := hS_closed.csInf_mem hS_ne hS_bdd
      have ht₁_pos : 0 < t₁ := by
        refine lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ ht₁_mem.2 ?_
        rw [← h0, hγ0]
        exact ⟨hx, ball_subset_ball (by linarith) hxb⟩
      have hlt_mem : ∀ t ∈ Ico 0 t₁, γ t ∈ Uδ := fun t ht ↦ by
        by_contra hnot
        have hle := csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩, hnot⟩
        exact absurd hle (not_le_of_gt ht.2)
      have hxy_lt : edist (e x) (e y) ≤ ENNReal.ofReal (2 * δ / 3) := by
        have hd_xy : dist (e x) (e y) ≤ 2 * δ / 3 := by
          have h1 : dist (e x) (e x₀) < δ / 3 := mem_ball.mp hxb
          have h2 : dist (e y) (e x₀) < δ / 3 := mem_ball.mp hyb
          linarith [dist_triangle_right (e x) (e y) (e x₀)]
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal hd_xy
      have h_lt_path : ∀ r : ℝ, r < δ →
          ENNReal.ofReal (r - δ / 3) ≤ Manifold.pathELength 𝓘(ℝ, ℂ) γ 0 1 := fun r hr ↦ by
        rcases le_or_gt r (δ / 3) with hr0 | hr0
        · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hr0)]; exact bot_le
        · let K : Set M := e.symm '' closedBall (e x₀) r
          have hK_compact : IsCompact K := (isCompact_closedBall (e x₀) r).image_of_continuousOn
            (e.continuousOn_symm.mono (closedBall_subset_ball hr |>.trans hball))
          have hK_closed : IsClosed K := hK_compact.isClosed
          have hK_sub : K ⊆ Uδ := by
            rintro _ ⟨w, hw, rfl⟩
            have hwt : w ∈ e.target := hball (closedBall_subset_ball hr hw)
            exact ⟨e.map_target hwt, by simpa [e.right_inv hwt] using closedBall_subset_ball hr hw⟩
          have h_exists_s : ∃ s ∈ Ico 0 t₁, γ s ∉ K := by
            by_contra h_all
            push Not at h_all
            have hIco_sub : Ico 0 t₁ ⊆ Icc 0 1 := fun t ht ↦ ⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩
            have hmem_cl : t₁ ∈ closure (Ico 0 t₁) := by
              rw [closure_Ico (ne_of_lt ht₁_pos)]; exact right_mem_Icc.mpr ht₁_pos.le
            have _ : (𝓝[Ico 0 t₁] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
            have hγt₁_K : γ t₁ ∈ K := hK_closed.mem_of_tendsto
              ((hγ.continuousOn.continuousWithinAt ht₁_mem.1).mono_left
                (nhdsWithin_mono t₁ hIco_sub))
              (eventually_nhdsWithin_of_forall h_all)
            exact ht₁_mem.2 (hK_sub hγt₁_K)
          obtain ⟨s, hs, hsK⟩ := h_exists_s
          have hs_mem : γ s ∈ Uδ := hlt_mem s hs
          have h_dist_gt : r < dist (e (γ s)) (e x₀) := by
            by_contra hle; push Not at hle
            exact hsK ⟨e (γ s), hle, e.left_inv hs_mem.1⟩
          have h_dx : r - δ / 3 ≤ dist (e x) (e (γ s)) := by
            have hx_b : dist (e x) (e x₀) < δ / 3 := mem_ball.mp hxb
            have htri := dist_triangle_left (e (γ s)) (e x₀) (e x)
            linarith [dist_comm (e x) (e (γ s))]
          have hs1 : s ≤ 1 := hs.2.le.trans ht₁_mem.1.2
          have hpath_s := hcase s hs.1 hs1 fun t ht ↦
            hlt_mem t ⟨ht.1, ht.2.trans_lt hs.2⟩
          refine (ENNReal.ofReal_le_ofReal h_dx).trans ?_
          rw [← edist_dist]
          exact hpath_s.trans (Manifold.pathELength_mono le_rfl hs1)
      have h_main : ENNReal.ofReal (2 * δ / 3) ≤ Manifold.pathELength 𝓘(ℝ, ℂ) γ 0 1 := by
        by_contra hlt
        push Not at hlt
        have htop : Manifold.pathELength 𝓘(ℝ, ℂ) γ 0 1 ≠ ⊤ := hlt.ne_top
        let L := (Manifold.pathELength 𝓘(ℝ, ℂ) γ 0 1).toReal
        have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
        have hr_lt : L < 2 * δ / 3 := by
          have hlt' : ENNReal.ofReal L < ENNReal.ofReal (2 * δ / 3) := by
            simpa [L, ENNReal.ofReal_toReal htop] using hlt
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt'
        let r : ℝ := (δ + (L + δ / 3)) / 2
        have hr_bound : r < δ := by dsimp [r]; linarith
        have h1 : ENNReal.ofReal (r - δ / 3) ≤ ENNReal.ofReal L := by
          simpa [L, ENNReal.ofReal_toReal htop] using h_lt_path r hr_bound
        have h2 : r - δ / 3 ≤ L := (ENNReal.ofReal_le_ofReal_iff hL_nonneg).mp h1
        dsimp [r] at h2
        linarith
      exact hxy_lt.trans h_main

/-! ### 2. Canonical Differentials, Flat Charts, and Local Power Normal Forms -/

/-- Canonical nowhere-vanishing holomorphic `1`-form `dz` on any translation manifold `M`. -/
def canonicalTranslationOneForm (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M] : OneForm M :=
  fun x ↦ mvfderiv 𝓘(ℂ) (chartAt ℂ x) x

/-- In any chart `e ∈ translationGroupoid.maximalAtlas M`, the coefficient of
`canonicalTranslationOneForm M` is identically `1` on `e.target`. -/
theorem canonicalTranslationOneForm_coeff {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [HasGroupoid M translationGroupoid] {e : OpenPartialHomeomorph M ℂ}
    (he : e ∈ translationGroupoid.maximalAtlas M) {z : ℂ} (hz : z ∈ e.target) :
    (canonicalTranslationOneForm M).coeff e z = 1 := by
  let _ : IsManifold 𝓘(ℂ) ω M := isManifold_of_hasGroupoid_translationGroupoid M
  let y := e.symm z
  have hy : y ∈ e.source := e.map_target hz
  have he_ω : e ∈ maximalAtlas 𝓘(ℂ) ω M :=
    StructureGroupoid.maximalAtlas_mono translationGroupoid_le_contDiffGroupoid he
  have he_1 : e ∈ maximalAtlas 𝓘(ℂ) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω) he_ω
  have hc_1 : chartAt ℂ y ∈ maximalAtlas 𝓘(ℂ) 1 M := chart_mem_maximalAtlas y
  have hmem : chartAt ℂ y y ∈ ((chartAt ℂ y).symm ≫ₕ e).source := by
    simp [hy, mem_chart_source]
  obtain ⟨c, hev⟩ := mem_translationGroupoid_iff.mp
    ((he (chartAt ℂ y) (chart_mem_atlas ℂ y)).2) (chartAt ℂ y y) hmem
  have hd : deriv (e ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) = 1 := by
    have hev' : (e ∘ (chartAt ℂ y).symm) =ᶠ[𝓝 (chartAt ℂ y y)] fun w ↦ w + c := hev
    rw [hev'.deriv_eq]
    exact ((hasDerivAt_id (chartAt ℂ y y)).add_const c).deriv
  have hm := OneForm.mvfderiv_eq_deriv_smul (f := e) hc_1 (mem_chart_source ℂ y)
  rw [hd, one_smul] at hm
  have hiff := (OneForm.coeff_eq_iff (canonicalTranslationOneForm M) he_1 hy (c := 1)).mpr
    (by simpa [canonicalTranslationOneForm] using hm)
  simpa [y, e.right_inv hz] using hiff

/-- `canonicalTranslationOneForm M` is holomorphic and nonzero at every point of `M`. -/
theorem canonicalTranslationOneForm_holomorphicAt_and_ne_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [HasGroupoid M translationGroupoid] (x : M) :
    let _ : IsManifold 𝓘(ℂ) ω M := isManifold_of_hasGroupoid_translationGroupoid M
    (canonicalTranslationOneForm M).HolomorphicAt x ∧ canonicalTranslationOneForm M x ≠ 0 := by
  let _ : IsManifold 𝓘(ℂ) ω M := isManifold_of_hasGroupoid_translationGroupoid M
  have hc_tr : chartAt ℂ x ∈ translationGroupoid.maximalAtlas M :=
    StructureGroupoid.subset_maximalAtlas translationGroupoid (chart_mem_atlas ℂ x)
  have hc_1 : chartAt ℂ x ∈ maximalAtlas 𝓘(ℂ) 1 M := chart_mem_maximalAtlas x
  refine ⟨?_, OneForm.mvfderiv_ne_zero hc_1 (mem_chart_source ℂ x)⟩
  rw [OneForm.holomorphicAt_iff_of_mem_maximalAtlas hc_1 (mem_chart_source ℂ x)]
  refine (analyticAt_const (v := (1 : ℂ))).congr ?_
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds
    ((chartAt ℂ x).map_source (mem_chart_source ℂ x))] with z hz
  exact (canonicalTranslationOneForm_coeff hc_tr hz).symm

/-- Canonical nowhere-vanishing holomorphic quadratic differential `dz²` on any half-translation
manifold `M`. -/
def canonicalHalfTranslationQuadDiff (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M] :
    QuadraticDifferential M :=
  OneForm.sq (fun x ↦ mvfderiv 𝓘(ℂ) (chartAt ℂ x) x)

/-- In any chart `e ∈ halfTranslationGroupoid.maximalAtlas M`, the coefficient of
`canonicalHalfTranslationQuadDiff M` is identically `1` on `e.target`. -/
theorem canonicalHalfTranslationQuadDiff_coeff {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [HasGroupoid M halfTranslationGroupoid] {e : OpenPartialHomeomorph M ℂ}
    (he : e ∈ halfTranslationGroupoid.maximalAtlas M) {z : ℂ} (hz : z ∈ e.target) :
    (canonicalHalfTranslationQuadDiff M).coeff e z = 1 := by
  let _ : IsManifold 𝓘(ℂ) ω M := isManifold_of_hasGroupoid_halfTranslationGroupoid M
  let y := e.symm z
  have hy : y ∈ e.source := e.map_target hz
  have he_ω : e ∈ maximalAtlas 𝓘(ℂ) ω M :=
    StructureGroupoid.maximalAtlas_mono halfTranslationGroupoid_le_contDiffGroupoid he
  have he_1 : e ∈ maximalAtlas 𝓘(ℂ) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω) he_ω
  have hc_1 : chartAt ℂ y ∈ maximalAtlas 𝓘(ℂ) 1 M := chart_mem_maximalAtlas y
  have hmem : chartAt ℂ y y ∈ ((chartAt ℂ y).symm ≫ₕ e).source := by
    simp [hy, mem_chart_source]
  obtain ⟨ε, c, hε, hev⟩ := mem_halfTranslationGroupoid_iff.mp
    ((he (chartAt ℂ y) (chart_mem_atlas ℂ y)).2) (chartAt ℂ y y) hmem
  have hd : deriv (e ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) = ε := by
    have hev' : (e ∘ (chartAt ℂ y).symm) =ᶠ[𝓝 (chartAt ℂ y y)] fun w ↦ ε * w + c := hev
    rw [hev'.deriv_eq]
    simp
  have hm := OneForm.mvfderiv_eq_deriv_smul (f := e) hc_1 (mem_chart_source ℂ y)
  rw [hd] at hm
  have hsq_ε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hm' : ε • mvfderiv 𝓘(ℂ) e y = mvfderiv 𝓘(ℂ) (chartAt ℂ y) y := by
    rw [hm, smul_smul, hsq_ε, one_smul]
  let ω₀ : OneForm M := fun x ↦ mvfderiv 𝓘(ℂ) (chartAt ℂ x) x
  have h1 : ω₀.coeff e z = ε := by
    rw [← e.right_inv hz, OneForm.coeff_eq_iff ω₀ he_1 hy]
    exact hm'
  change ω₀.sq.coeff e z = 1
  rw [QuadraticDifferential.coeff_sq, Pi.pow_apply, h1, sq, hsq_ε]

/-- Zero locus `{x : X | ωf x = 0}` of a `1`-form `ωf` on a Riemann surface `X`. -/
def oneFormZeroSet {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (ωf : OneForm X) : Set X :=
  {x : X | ωf x = 0}

@[simp]
theorem mem_oneFormZeroSet_iff {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {ωf : OneForm X} {x : X} : x ∈ oneFormZeroSet ωf ↔ ωf x = 0 := Iff.rfl

/-- Holomorphic chart `φ` in which `ωf = dφ` (`ωf.coeff φ z = 1` on `φ.target`). -/
def isFlatChart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (ωf : OneForm X) (φ : OpenPartialHomeomorph X ℂ) : Prop :=
  φ ∈ maximalAtlas 𝓘(ℂ) ω X ∧ ∀ z ∈ φ.target, ωf.coeff φ z = 1

@[simp]
theorem isFlatChart_iff {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (ωf : OneForm X) (φ : OpenPartialHomeomorph X ℂ) :
    isFlatChart ωf φ ↔ φ ∈ maximalAtlas 𝓘(ℂ) ω X ∧ ∀ z ∈ φ.target, ωf.coeff φ z = 1 := Iff.rfl

/-- **Local power normal form at zeros of a holomorphic `1`-form.** Near any point `x₀ : X` where a
holomorphic `1`-form `ωf` has finite order `(k : ℕ)`, there exists a centered holomorphic chart
`φ ∈ maximalAtlas 𝓘(ℂ) ω X` (`φ x₀ = 0`) in which `ωf.coeff φ w = (k + 1) * w ^ k` (representing a
conical point of total angle `2 * (k + 1) * π`). -/
theorem exists_centered_chart_oneForm_pow {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {ωf : OneForm X} (hω : ∀ x, ωf.HolomorphicAt x)
    {x₀ : X} {k : ℕ} (hord : ωf.order x₀ = (k : ℤ)) :
    ∃ φ : OpenPartialHomeomorph X ℂ, φ ∈ maximalAtlas 𝓘(ℂ) ω X ∧
      x₀ ∈ φ.source ∧ φ x₀ = 0 ∧ ∀ w ∈ φ.target, ωf.coeff φ w = ((k + 1 : ℕ) : ℂ) * w ^ k := by
  let c := chartAt ℂ x₀
  have hc_src : x₀ ∈ c.source := mem_chart_source ℂ x₀
  have hc_ω : c ∈ maximalAtlas 𝓘(ℂ) ω X := IsManifold.chart_mem_maximalAtlas x₀
  have hc_1 : c ∈ maximalAtlas 𝓘(ℂ) 1 X :=
    IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω) hc_ω
  let z₀ := c x₀
  have hf_an : AnalyticAt ℂ (ωf.coeff c) z₀ :=
    (OneForm.holomorphicAt_iff_of_mem_maximalAtlas hc_1 hc_src).mp (hω x₀)
  have hord_c : _root_.meromorphicOrderAt (ωf.coeff c) z₀ = (k : ℤ) := by
    rw [← OneForm.order_def ωf x₀, hord]
  have ha_ord : analyticOrderAt (ωf.coeff c) z₀ = (k : ℕ) := by
    have hm := hf_an.meromorphicOrderAt_eq
    rw [hord_c] at hm
    cases ho : analyticOrderAt (ωf.coeff c) z₀ with
    | top => simp [ho] at hm
    | coe n =>
      rw [ho] at hm
      simp only [ENat.map_natCast, Nat.cast_inj, WithTop.coe_inj] at hm
      simp [hm]
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    (Filter.inter_mem (c.open_target.mem_nhds (c.map_source hc_src)) hf_an.eventually_analyticAt)
  have hf_diff : DifferentiableOn ℂ (ωf.coeff c) (ball z₀ r) := fun z hz ↦
    (hr hz).2.differentiableAt.differentiableWithinAt
  obtain ⟨F, hF_deriv⟩ := hf_diff.isExactOn_ball
  have hF_diff : DifferentiableOn ℂ F (ball z₀ r) := fun z hz ↦
    (hF_deriv z hz).differentiableAt.differentiableWithinAt
  have hF_an : AnalyticOnNhd ℂ F (ball z₀ r) := hF_diff.analyticOnNhd isOpen_ball
  have hF_at : AnalyticAt ℂ F z₀ := hF_an z₀ (mem_ball_self hr_pos)
  have hF_sub : AnalyticAt ℂ (fun z ↦ F z - F z₀) z₀ := hF_at.fun_sub analyticAt_const
  have hF_ord : analyticOrderAt (fun z ↦ F z - F z₀) z₀ = k + 1 := by
    have hderiv_sub : deriv (fun z ↦ F z - F z₀) =ᶠ[𝓝 z₀] ωf.coeff c := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos)] with z hz
      exact ((hF_deriv z hz).sub_const (F z₀)).deriv
    have hsub_zero : (fun z ↦ F z - F z₀) z₀ = 0 := sub_self (F z₀)
    have hne_top : analyticOrderAt (fun z ↦ F z - F z₀) z₀ ≠ ⊤ := by
      intro htop
      have hzero : (fun z ↦ F z - F z₀) =ᶠ[𝓝 z₀] 0 := analyticOrderAt_eq_top.mp htop
      have hdzero : deriv (fun z ↦ F z - F z₀) =ᶠ[𝓝 z₀] 0 := by
        filter_upwards [Filter.EventuallyEq.eventuallyEq_nhds hzero] with z hz
        simpa using Filter.EventuallyEq.deriv_eq hz
      have hfzero : ωf.coeff c =ᶠ[𝓝 z₀] 0 := hderiv_sub.symm.trans hdzero
      rw [analyticOrderAt_congr hfzero, analyticOrderAt_zero] at ha_ord
      exact ENat.natCast_ne_top k ha_ord.symm
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_top
    have hm_pos : 0 < m := by
      by_contra hm0
      push Not at hm0
      have hm_zero : m = 0 := Nat.le_zero.mp hm0
      rw [hm_zero] at hm
      exact (hF_sub.analyticOrderAt_eq_zero.mp hm.symm) hsub_zero
    obtain ⟨h, hh_an, hh_nz, hFh⟩ := hF_sub.analyticOrderAt_eq_natCast.mp hm.symm
    have hFh_eq : (fun z ↦ F z - F z₀) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ m • h z := hFh
    have hdFh : deriv (fun z ↦ F z - F z₀) =ᶠ[𝓝 z₀]
        fun z ↦ (m : ℂ) * (z - z₀) ^ (m - 1) * h z + (z - z₀) ^ m * deriv h z := by
      have hev_hd : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ h z := hh_an.eventually_analyticAt
      filter_upwards [Filter.EventuallyEq.eventuallyEq_nhds hFh_eq, hev_hd] with z hz hhz
      rw [Filter.EventuallyEq.deriv_eq hz]
      have hd1 : HasDerivAt ((fun w : ℂ ↦ w - z₀) ^ m) ((m : ℂ) * (z - z₀) ^ (m - 1)) z := by
        simpa using ((hasDerivAt_id' z).sub_const z₀).pow m
      change deriv (((fun w : ℂ ↦ w - z₀) ^ m) * h) z =
        (m : ℂ) * (z - z₀) ^ (m - 1) * h z + (z - z₀) ^ m * deriv h z
      simpa [mul_assoc] using (hd1.mul hhz.differentiableAt.hasDerivAt).deriv
    have hfactor : ωf.coeff c =ᶠ[𝓝 z₀]
        fun z ↦ (z - z₀) ^ (m - 1) • ((m : ℂ) * h z + (z - z₀) * deriv h z) := by
      filter_upwards [hderiv_sub.symm, hdFh] with z hz1 hz2
      rw [hz1, hz2, smul_eq_mul]
      cases m with
      | zero => exact absurd rfl hm_pos.ne'
      | succ m' => simp [pow_succ]; ring
    have h_ord_rhs : analyticOrderAt (ωf.coeff c) z₀ = (m - 1 : ℕ) := by
      refine (hf_an.analyticOrderAt_eq_natCast).mpr ⟨_, ?_, ?_, hfactor⟩
      · exact (analyticAt_const.mul hh_an).add
          ((analyticAt_id.sub analyticAt_const).mul hh_an.deriv)
      · simp [Nat.cast_ne_zero.mpr hm_pos.ne', hh_nz]
    rw [ha_ord] at h_ord_rhs
    have hmk : k = m - 1 := Nat.cast_injective h_ord_rhs
    have hmk' : m = k + 1 := by omega
    rw [← hm, hmk']
    simp
  obtain ⟨a, hz₀_a, ha0, ha_sub, ha_an, ha_symm_an, hpow⟩ :=
    hF_at.exists_openPartialHomeomorph_sub_eq_pow (Nat.succ_pos k) hF_ord
      (isOpen_ball.mem_nhds (mem_ball_self hr_pos))
  let φ := c.trans a
  have hφ_ω : φ ∈ maximalAtlas 𝓘(ℂ) ω X := by
    refine φ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact ha_an.contDiffOn_of_completeSpace.contMDiffOn.comp
        ((contMDiffOn_of_mem_maximalAtlas hc_ω).mono inter_subset_left) inter_subset_right
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hc_ω).comp
        (ha_symm_an.contDiffOn_of_completeSpace.contMDiffOn.mono inter_subset_left)
          inter_subset_right
  have hφ_1 : φ ∈ maximalAtlas 𝓘(ℂ) 1 X :=
    IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω) hφ_ω
  refine ⟨φ, hφ_ω, ⟨hc_src, hz₀_a⟩, ?_, fun w hw ↦ ?_⟩
  · simp [φ, z₀, ha0]
  · let x := φ.symm w
    have hx_src : x ∈ φ.source := φ.map_target hw
    have hw_eq : φ x = w := φ.right_inv hw
    have ha_cx : a (c x) = w := by simpa [φ] using hw_eq
    have hball_cx : c x ∈ ball z₀ r := ha_sub hx_src.2
    have hda : DifferentiableAt ℂ a (c x) := (ha_an (c x) hx_src.2).differentiableAt
    have hd_pow : deriv (fun z ↦ F z - F z₀) (c x) =
        ((k + 1 : ℕ) : ℂ) * a (c x) ^ k * deriv a (c x) := by
      have hev_p : (fun z ↦ F z - F z₀) =ᶠ[𝓝 (c x)] ((a : ℂ → ℂ) ^ (k + 1)) := by
        filter_upwards [a.open_source.mem_nhds hx_src.2] with z hz
        exact hpow z hz
      rw [hev_p.deriv_eq]
      simpa [Nat.add_sub_cancel] using (hda.hasDerivAt.pow (k + 1)).deriv
    have hd_F : deriv (fun z ↦ F z - F z₀) (c x) = ωf.coeff c (c x) :=
      ((hF_deriv (c x) hball_cx).sub_const (F z₀)).deriv
    have hev_comp : (φ ∘ c.symm) =ᶠ[𝓝 (c x)] a := by
      filter_upwards [c.open_target.mem_nhds (c.map_source hx_src.1)] with u huc
      simp [φ, c.right_inv huc]
    have hd_comp : deriv (φ ∘ c.symm) (c x) = deriv a (c x) := hev_comp.deriv_eq
    have hda_nz : deriv a (c x) ≠ 0 := by
      have hwa : w ∈ a.target := hw.1
      have hrinv : (a ∘ a.symm) =ᶠ[𝓝 w] id := a.eventually_right_inverse hwa
      have hds := (ha_symm_an w hwa).differentiableAt
      have hchain := deriv_comp w (by simpa [a.right_inv hwa] using
        (ha_an (a.symm w) (a.map_target hwa)).differentiableAt) hds
      rw [hrinv.deriv_eq, deriv_id] at hchain
      have hcx : a.symm w = c x := (c.right_inv hw.2).symm
      rw [hcx] at hchain
      exact left_ne_zero_of_mul_eq_one hchain.symm
    have htr := OneForm.coeff_eq_coeff_mul_deriv ωf hφ_1 hc_1 hx_src hx_src.1
    rw [hd_comp, ← hd_F, hd_pow, hw_eq, ha_cx] at htr
    exact mul_right_cancel₀ hda_nz htr.symm

/-- Existence of a flat holomorphic chart `ωf = dφ` around any regular point
`x₀ ∉ oneFormZeroSet ωf`. -/
theorem exists_isFlatChart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {ωf : OneForm X}
    (hω : ∀ x, ωf.HolomorphicAt x) {x₀ : X} (hx₀ : x₀ ∉ oneFormZeroSet ωf) :
    ∃ φ : OpenPartialHomeomorph X ℂ, isFlatChart ωf φ ∧ x₀ ∈ φ.source := by
  let e := chartAt ℂ x₀
  have he_src : x₀ ∈ e.source := mem_chart_source ℂ x₀
  have he_1 : e ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas x₀
  have hf_an : AnalyticAt ℂ (ωf.coeff e) (e x₀) :=
    (OneForm.holomorphicAt_iff_of_mem_maximalAtlas he_1 he_src).mp (hω x₀)
  have hf_ne0 : ωf.coeff e (e x₀) ≠ 0 := fun h0 ↦ by
    have hcoeff := (OneForm.coeff_eq_iff ωf he_1 he_src).mp h0
    rw [zero_smul] at hcoeff
    exact hx₀ hcoeff.symm
  have hord0 : ωf.order x₀ = ((0 : ℕ) : ℤ) := by
    rw [OneForm.order_def ωf x₀, hf_an.meromorphicOrderAt_eq,
      hf_an.analyticOrderAt_eq_zero.mpr hf_ne0]
    rfl
  obtain ⟨φ, hφ_ω, hxφ, -, hcoeff⟩ := exists_centered_chart_oneForm_pow hω hord0
  exact ⟨φ, ⟨hφ_ω, fun w hw ↦ by simpa using hcoeff w hw⟩, hxφ⟩

/-- Transition map `φ₁.symm ≫ₕ φ₂` between any two flat charts of `ωf` lies in
`translationGroupoid` (locally `w ↦ w + c`). -/
theorem flatChart_symm_trans_mem_translationGroupoid {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {ωf : OneForm X}
    {φ₁ φ₂ : OpenPartialHomeomorph X ℂ} (hφ₁ : isFlatChart ωf φ₁) (hφ₂ : isFlatChart ωf φ₂) :
    φ₁.symm ≫ₕ φ₂ ∈ translationGroupoid := by
  have hφ₁_1 : φ₁ ∈ maximalAtlas 𝓘(ℂ) 1 X :=
    IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω) hφ₁.1
  have hφ₂_1 : φ₂ ∈ maximalAtlas 𝓘(ℂ) 1 X :=
    IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω) hφ₂.1
  rw [mem_translationGroupoid_iff]
  intro z₀ hz₀
  have hopen := (φ₁.symm ≫ₕ φ₂).open_source
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  refine ⟨φ₂ (φ₁.symm z₀) - z₀, ?_⟩
  have hconst : ∀ w ∈ ball z₀ r, φ₂ (φ₁.symm w) - w = φ₂ (φ₁.symm z₀) - z₀ := by
    have hdiff : DifferentiableOn ℂ (fun w ↦ φ₂ (φ₁.symm w) - w) (ball z₀ r) := by
      intro w hw
      have hmem := hball hw
      have hx₁ : φ₁.symm w ∈ φ₁.source := φ₁.map_target hmem.1
      have hx₂ : φ₁.symm w ∈ φ₂.source := hmem.2
      have han := TauCeti.analyticAt_symm_trans hφ₁_1 hφ₂_1 hx₁ hx₂
      rw [φ₁.right_inv hmem.1] at han
      exact (han.differentiableAt.sub differentiableAt_id).differentiableWithinAt
    intro w hw
    exact (convex_ball z₀ r).is_const_of_fderivWithin_eq_zero hdiff (fun u hu ↦ by
      have hmem := hball hu
      have hx₁ : φ₁.symm u ∈ φ₁.source := φ₁.map_target hmem.1
      have hx₂ : φ₁.symm u ∈ φ₂.source := hmem.2
      have htr := OneForm.coeff_eq_coeff_mul_deriv ωf hφ₂_1 hφ₁_1 hx₂ hx₁
      rw [φ₁.right_inv hmem.1, hφ₁.2 u hmem.1, hφ₂.2 _ (φ₂.map_source hx₂), one_mul] at htr
      have han := TauCeti.analyticAt_symm_trans hφ₁_1 hφ₂_1 hx₁ hx₂
      rw [φ₁.right_inv hmem.1] at han
      have hdf : HasDerivAt (fun v ↦ φ₂ (φ₁.symm v) - v) 0 u := by
        have h1 : HasDerivAt (fun v ↦ φ₂ (φ₁.symm v)) 1 u :=
          htr ▸ han.differentiableAt.hasDerivAt
        have h2 : HasDerivAt (fun v ↦ φ₂ (φ₁.symm v) - v) (1 - 1) u :=
          HasDerivAt.sub h1 (hasDerivAt_id' u)
        simpa using h2
      rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hu) hdf.differentiableAt,
        hdf.hasFDerivAt.fderiv]
      simp)
      hw (mem_ball_self hr_pos)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos)] with w hw
  have heq := hconst w hw
  change φ₂ (φ₁.symm w) = w + (φ₂ (φ₁.symm z₀) - z₀)
  linear_combination heq

/-! ### 3. Constructive Corner Cycles, Surface Models, and Completion Singularities -/

/-- Cyclic fan of `n + 1` interior polygonal corners glued along edges by planar translations,
recorded by ray lifts `rayAngle : Fin (n + 2) → ℝ` (`rayAngle (i + 1) - rayAngle i = angle i > 0`)
whose final outgoing ray agrees modulo `2π` with the initial incoming ray. -/
structure PolygonCornerCycle (n : ℕ) where
  /-- Lifted ray angles in `ℝ` around the glued vertex cycle. -/
  rayAngle : Fin (n + 2) → ℝ
  /-- Each interior polygonal sector has strictly positive angle. -/
  sector_pos : ∀ i : Fin (n + 1), 0 < rayAngle i.succ - rayAngle i.castSucc
  /-- Translation edge gluings preserve ray direction modulo `2π` upon closing the cycle. -/
  holonomy_int : ∃ k : ℤ, rayAngle (Fin.last (n + 1)) - rayAngle 0 = (k : ℝ) * (2 * Real.pi)

namespace PolygonCornerCycle

/-- Interior angle of the `i`-th polygonal corner in `C`. -/
def sectorAngle {n : ℕ} (C : PolygonCornerCycle n) (i : Fin (n + 1)) : ℝ :=
  C.rayAngle i.succ - C.rayAngle i.castSucc

private theorem sum_fin_succ_sub :
    ∀ (m : ℕ) (f : Fin (m + 1) → ℝ),
      (∑ i : Fin m, (f i.succ - f i.castSucc)) = f (Fin.last m) - f 0
  | 0, f => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_succ_sub m (fun j ↦ f j.castSucc)
    simp only [Fin.castSucc_zero] at ih
    have hsum : (∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc)) =
        f (Fin.last m).castSucc - f 0 := by
      simpa only [show ∀ i : Fin m, i.succ.castSucc = i.castSucc.succ from fun _ ↦ rfl] using ih
    rw [hsum, Fin.succ_last]
    ring

/-- **Constructive conical angle quantization**: the total angle around any finite-valence vertex
in a translation polygon gluing equals `2 * m * π` for a positive integer `m ≥ 1`. -/
theorem sum_sectorAngle_eq_two_pi_mul {n : ℕ} (C : PolygonCornerCycle n) :
    ∃ m : ℕ, 1 ≤ m ∧ (∑ i : Fin (n + 1), C.sectorAngle i) = 2 * (m : ℝ) * Real.pi := by
  have htel : (∑ i : Fin (n + 1), C.sectorAngle i) =
      C.rayAngle (Fin.last (n + 1)) - C.rayAngle 0 :=
    sum_fin_succ_sub (n + 1) C.rayAngle
  have hpos : 0 < ∑ i : Fin (n + 1), C.sectorAngle i :=
    Finset.sum_pos (fun i _ ↦ C.sector_pos i) Finset.univ_nonempty
  obtain ⟨k, hk⟩ := C.holonomy_int
  rw [htel, hk] at hpos
  have hk_pos : 0 < (k : ℝ) := pos_of_mul_pos_left hpos (by positivity)
  have hk_int : 1 ≤ k := Int.add_one_le_iff.mpr (Int.cast_pos.mp hk_pos)
  refine ⟨k.toNat, ?_, ?_⟩
  · omega
  · have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [htel, hk, hcast]
    ring

end PolygonCornerCycle

/-- Analytic translation surface `(X, ωf)`: a connected Hausdorff second-countable Riemann surface
equipped with a nonzero everywhere-holomorphic `1`-form. -/
structure AnalyticTranslationSurface where
  /-- Underlying Riemann surface carrier. -/
  Carrier : Type*
  [instTop : TopologicalSpace Carrier]
  [instT2 : T2Space Carrier]
  [instSecondCountable : SecondCountableTopology Carrier]
  [instCharted : ChartedSpace ℂ Carrier]
  [instManifold : IsManifold 𝓘(ℂ) ω Carrier]
  [instConnected : ConnectedSpace Carrier]
  /-- Nonzero holomorphic `1`-form defining the flat structure. -/
  form : OneForm Carrier
  holomorphic : ∀ x : Carrier, form.HolomorphicAt x
  form_ne_zero : form ≠ 0

attribute [instance] AnalyticTranslationSurface.instTop AnalyticTranslationSurface.instT2
  AnalyticTranslationSurface.instSecondCountable AnalyticTranslationSurface.instCharted
  AnalyticTranslationSurface.instManifold AnalyticTranslationSurface.instConnected

/-- Analytic half-translation surface `(X, q)`: a connected Hausdorff second-countable Riemann
surface equipped with a nonzero meromorphic quadratic differential with at most simple poles. -/
structure AnalyticHalfTranslationSurface where
  /-- Underlying Riemann surface carrier. -/
  Carrier : Type*
  [instTop : TopologicalSpace Carrier]
  [instT2 : T2Space Carrier]
  [instSecondCountable : SecondCountableTopology Carrier]
  [instCharted : ChartedSpace ℂ Carrier]
  [instManifold : IsManifold 𝓘(ℂ) ω Carrier]
  [instConnected : ConnectedSpace Carrier]
  /-- Nonzero meromorphic quadratic differential with `order ≥ -1` everywhere. -/
  qdiff : QuadraticDifferential Carrier
  meromorphic : ∀ x : Carrier, qdiff.MeromorphicAt x
  poles_at_most_simple : ∀ x : Carrier, (-1 : WithTop ℤ) ≤ qdiff.order x
  qdiff_ne_zero : qdiff ≠ 0

attribute [instance] AnalyticHalfTranslationSurface.instTop AnalyticHalfTranslationSurface.instT2
  AnalyticHalfTranslationSurface.instSecondCountable AnalyticHalfTranslationSurface.instCharted
  AnalyticHalfTranslationSurface.instManifold AnalyticHalfTranslationSurface.instConnected

/-- Squaring `ω` turns every `AnalyticTranslationSurface` into an `AnalyticHalfTranslationSurface`
with doubled vanishing orders (`order (ω.sq) x = 2 • order ω x ≥ 0`). -/
def AnalyticTranslationSurface.toHalfTranslation (S : AnalyticTranslationSurface) :
    AnalyticHalfTranslationSurface where
  Carrier := S.Carrier
  qdiff := S.form.sq
  meromorphic x := QuadraticDifferential.meromorphicAt_sq (S.holomorphic x).meromorphicAt
  poles_at_most_simple x := by
    rw [QuadraticDifferential.order_sq (S.holomorphic x).meromorphicAt]
    have h0 : (0 : WithTop ℤ) ≤ S.form.order x := (S.holomorphic x).order_nonneg
    exact le_trans (by decide : (-1 : WithTop ℤ) ≤ 0) (nsmul_nonneg h0 2)
  qdiff_ne_zero hsq := by
    have hex : ∃ x₀ : S.Carrier, x₀ ∉ oneFormZeroSet S.form := by
      by_contra! hall; exact S.form_ne_zero (funext hall)
    obtain ⟨x₀, hx₀⟩ := hex
    obtain ⟨φ, hφ, hxφ⟩ := exists_isFlatChart S.holomorphic hx₀
    have h1 := hφ.2 (φ x₀) (φ.map_source hxφ)
    have hsq_c : S.form.sq.coeff φ (φ x₀) = (S.form.coeff φ (φ x₀)) ^ 2 :=
      congrFun (QuadraticDifferential.coeff_sq S.form φ) (φ x₀)
    rw [h1, one_pow] at hsq_c
    rw [hsq, QuadraticDifferential.coeff_zero, Pi.zero_apply] at hsq_c
    exact zero_ne_one hsq_c

/-- Metric completion of a connected Hausdorff smooth flat locus `M`. -/
abbrev FlatCompletion (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [HasGroupoid M halfTranslationGroupoid] [PreconnectedSpace M] : Type _ :=
  let _ : MetricSpace M := flatMetricSpace M
  UniformSpace.Completion M

/-- Frontier `M̂ \ M` of added completion points in `FlatCompletion M`. -/
def flatCompletionFrontier (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [HasGroupoid M halfTranslationGroupoid] [PreconnectedSpace M] :
    Set (FlatCompletion M) :=
  let _ : MetricSpace M := flatMetricSpace M
  (Set.range (UniformSpace.Completion.coe' : M → UniformSpace.Completion M))ᶜ

/-- Local singularity model in a metric completion: regular (`coneMult = 1`), conical of angle
`coneMult * π` (`coneMult ≥ 2`), infinite-angle (`infiniteAngle`), or wild (`wild`). -/
inductive FlatSingularityKind where
  | regular
  | conical (halfTurns : ℕ)
  | infiniteAngle
  | wild
  deriving DecidableEq, Repr

/-- Tame flat completion predicate: every completion point has a punctured neighborhood isometric
to a finite-angle cone (`regular` or `conical`), with zero infinite-angle or wild singularities. -/
def IsTameSingularityAssignment {α : Type*} (classify : α → FlatSingularityKind) : Prop :=
  ∀ p : α, classify p = .regular ∨ ∃ m : ℕ, 2 ≤ m ∧ classify p = .conical m

/-- Wild flat surface predicate (`¬ IsTameSingularityAssignment`), holding iff at least one
completion point is an infinite-angle or wild singularity (or degenerate `< 2` half-turn). -/
def IsWildSingularityAssignment {α : Type*} (classify : α → FlatSingularityKind) : Prop :=
  ¬ IsTameSingularityAssignment classify

theorem isWild_of_infiniteAngle_or_wild {α : Type*} {classify : α → FlatSingularityKind} {p : α}
    (hp : classify p = .infiniteAngle ∨ classify p = .wild) :
    IsWildSingularityAssignment classify := by
  intro htame
  rcases htame p with hreg | ⟨m, _, hcon⟩
  · rcases hp with hinf | hwild
    · rw [hreg] at hinf; cases hinf
    · rw [hreg] at hwild; cases hwild
  · rcases hp with hinf | hwild
    · rw [hcon] at hinf; cases hinf
    · rw [hcon] at hwild; cases hwild

end Dynamics
