/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.ChernWeilDegree.Comparison
public import PaperLib.Geometry.Complex.KahlerPotential
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerAlgebra
public import PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.BumpFunction
import PaperLib.Geometry.Complex.ChernWeilDegree.Existence
import PaperLib.Geometry.Symplectic.Cohomology
import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
import TauCeti.Geometry.Symplectic.Manifold.Volume

/-!
# First Chern Form Variation and Metric-Independence of Chern–Weil Degree and Slope

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module proves the
global cohomological and integral invariance theorems for the first Chern `(1, 1)`-form and the
Chern–Weil degree and Mumford–Takemoto slope of finite-rank holomorphic vector bundles:

1. **First Chern form variation formula**
   (`firstChernForm_sub_eq_neg_inv_two_pi_smul_realIDelDelBar` and complexified variants
   `firstChernForm_sub_mapCoeff_ofReal_eq_delBar_del`,
   `firstChernForm_sub_mapCoeff_ofReal_eq_delBar_mextDeriv`):
   for any two smooth Hermitian metrics `h₀, h₁` on a finite-rank holomorphic vector bundle `V → M`,
   `ι_ℂ (c₁(V, h₁) - c₁(V, h₀)) = (i / 2π) ∂̄ ∂ log det H = (i / 2π) ∂̄ d log det H` and
   `c₁(V, h₁) - c₁(V, h₀) = -(2π)⁻¹ dd^c_ℝ (log det H) = d (-(2π)⁻¹ d^c_{1/2} (log det H))`,
   so `[c₁(V, h₁)] = [c₁(V, h₀)] ∈ H²_dR(M; ℝ)`.
2. **Kähler trace agreement** (`kahlerFormTrace`,
   `inv_two_pi_mul_re_trace_kahlerCurvatureEnd_chernConnection_eq`,
   `kahlerBundleDegree_chernConnection_eq_integral_kahlerFormTrace`):
   `(2π)⁻¹ Re tr_ℂ(i Λ_σ F_{∇_h}) = tr_σ(c₁(V, h))` pointwise and upon integration over any
   compact Kähler manifold `(M, σ)`.
3. **Metric-independence of Chern–Weil degree and slope** (`kahlerBundleDegree_chernConnection_eq`,
   `kahlerBundleSlope_chernConnection_eq`, `exists_hermitianMetric_and_intrinsic_degree_slope`):
   expressing `m! · tr_σ(α) dV_σ = α ∧ σ^m` and applying boundaryless Stokes' theorem to exact
   difference forms `(c₁(V, h₁) - c₁(V, h₀)) ∧ σ^m = d(β ∧ σ^m)`.
4. **Conformal rescaling and Gaussian line-bundle examples**
   (`firstChernForm_conformalRescale_sub`, `firstChernForm_flatTrivialLineBundleMetric`,
   `realIDelDelBar_complexPlaneNormSq`,
   `firstChernForm_gaussianTrivialLineBundleMetric_via_conformal`).

## References

- S. Kobayashi, *Differential Geometry of Complex Vector Bundles*, Princeton University Press,
  1987, Chapter I & Chapter III.
- P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978 / 1994, Chapter 1.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Finset MeasureTheory Module
open Set TauCeti TopologicalSpace VectorField _root_.HermitianManifold
open scoped Bundle ComplexConjugate ComplexOrder ContDiff InnerProductSpace Manifold
open scoped RealInnerProductSpace TauCeti.ComplexManifold Topology

open SmoothAlmostComplexStructure

namespace PaperLib.HermitianManifold

/-! ### 1. First Chern Form Variation Formula -/

section FirstChernVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

private theorem mextDerivₗ_one_congr_of_nhds_eq
    {η₁ η₂ : SmoothForm 𝓘(ℝ, E) M ℂ 1} {x₀ : M}
    (hEq : ∀ᶠ y in 𝓝 x₀, ∀ v : TangentSpace 𝓘(ℝ, E) y, η₁.1 y ![v] = η₂.1 y ![v]) :
    (mextDerivₗ 𝓘(ℝ, E) 1 η₁).1 x₀ = (mextDerivₗ 𝓘(ℝ, E) 1 η₂).1 x₀ := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  ext v; rw [show v = ![v 0, v 1] from by ext i; fin_cases i <;> rfl]
  obtain ⟨X, hX, hXx⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ (v 0)
  obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ (v 1)
  have hY_ev : (fun y ↦ η₁.1 y ![Y y]) =ᶠ[𝓝 x₀] fun y ↦ η₂.1 y ![Y y] := by
    filter_upwards [hEq] with y hy; exact hy (Y y)
  have hX_ev : (fun y ↦ η₁.1 y ![X y]) =ᶠ[𝓝 x₀] fun y ↦ η₂.1 y ![X y] := by
    filter_upwards [hEq] with y hy; exact hy (X y)
  rw [← hXx, ← hYx, mextDerivₗ_apply, mextDerivₗ_apply,
    SmoothForm.mextDeriv_apply_one (φ := η₁)
      (hX.mdifferentiable (by simp) x₀) (hY.mdifferentiable (by simp) x₀),
    SmoothForm.mextDeriv_apply_one (φ := η₂)
      (hX.mdifferentiable (by simp) x₀) (hY.mdifferentiable (by simp) x₀),
    hY_ev.mvfderiv_eq, hX_ev.mvfderiv_eq, hEq.self_of_nhds (mlieBracket 𝓘(ℝ, E) X Y x₀)]

private theorem delBar_del_congr_of_nhds_eq
    {φ₁ φ₂ : SmoothForm 𝓘(ℝ, E) M ℂ 0} {x₀ : M}
    (hEq : ∀ᶠ y in 𝓝 x₀, φ₁.1 y 0 = φ₂.1 y 0) :
    ((ofComplexManifold E M).delBar ((ofComplexManifold E M).del φ₁)).1 x₀ =
      ((ofComplexManifold E M).delBar ((ofComplexManifold E M).del φ₂)).1 x₀ := by
  have hdel_ev : ∀ᶠ y in 𝓝 x₀, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      ((ofComplexManifold E M).del φ₁).1 y ![v] =
        ((ofComplexManifold E M).del φ₂).1 y ![v] := by
    obtain ⟨W, hW_sub, hW_open, hx₀W⟩ := eventually_nhds_iff.mp hEq
    filter_upwards [hW_open.mem_nhds hx₀W] with y hy v
    have hy_ev : (fun z ↦ φ₁.1 z 0) =ᶠ[𝓝 y] fun z ↦ φ₂.1 z 0 :=
      Filter.eventually_of_mem (hW_open.mem_nhds hy) fun z hz ↦ hW_sub z hz
    rw [SmoothAlmostComplexStructure.del_apply_apply, SmoothAlmostComplexStructure.del_apply_apply,
      hy_ev.mvfderiv_eq]
  have heq_mext := mextDerivₗ_one_congr_of_nhds_eq hdel_ev
  have hd (φ : SmoothForm 𝓘(ℝ, E) M ℂ 0) :
      mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).del φ) =
        (ofComplexManifold E M).delBar ((ofComplexManifold E M).del φ) := by
    rw [SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_ofComplexManifold,
      SmoothAlmostComplexStructure.del_del_ofComplexManifold, zero_add]
  rw [← hd φ₁, ← hd φ₂]; exact heq_mext

/-- **First Chern form variation formula (complexified `∂̄ ∂` form)**: for any two smooth
Hermitian metrics `h₀, h₁` on `V → M`,
`ι_ℂ (c₁(V, h₁) - c₁(V, h₀)) = (i / 2π) • ∂̄ ∂ (log det H)`. -/
theorem firstChernForm_sub_mapCoeff_ofReal_eq_delBar_del
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w) :
    SmoothForm.mapCoeff Complex.ofRealCLM
        (firstChernForm E F V h₁ hI₁ - firstChernForm E F V h₀ hI₀) =
      (Complex.I / (2 * Real.pi)) •
        (ofComplexManifold E M).delBar ((ofComplexManifold E M).del
          (SmoothForm.mapCoeff Complex.ofRealCLM
            (SmoothForm.ofFunction (F := ℝ) (logDetMetricComparison h₀ hI₀ h₁ hI₁)))) := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  ext x₀ v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  let e := trivializationAt F V x₀; let b := Module.finBasis ℂ F; let frame := e.localFrame b
  let U := e.baseSet; have hu : IsOpen U := e.open_baseSet
  have hx₀ : x₀ ∈ U := mem_baseSet_trivializationAt F V x₀
  have hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U :=
    e.isLocalFrameOn_localFrame_baseSet 𝓘(ℂ, E) ∞ b
  obtain ⟨χb, -, hχsupp⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x₀).mem_iff.mp
    (hu.mem_nhds hx₀)
  let χ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨χb, χb.contMDiff⟩
  let W := interior {y : M | (χb : M → ℝ) y = 1} ∩ U
  have hW : IsOpen W := isOpen_interior.inter hu
  have hx₀W : x₀ ∈ W := ⟨mem_interior_iff_mem_nhds.mpr χb.eventuallyEq_one, hx₀⟩
  have hWU : W ⊆ U := Set.inter_subset_right
  have hχW : ∀ y ∈ W, χ y = 1 := fun y hy ↦ interior_subset hy.1
  let φ₁ : SmoothForm 𝓘(ℝ, E) M ℂ 0 := SmoothForm.mapCoeff Complex.ofRealCLM
    (SmoothForm.ofFunction (F := ℝ) (cutoffLogDetGram h₁ hI₁ hu hframe χ hχsupp))
  let φ₀ : SmoothForm 𝓘(ℝ, E) M ℂ 0 := SmoothForm.mapCoeff Complex.ofRealCLM
    (SmoothForm.ofFunction (F := ℝ) (cutoffLogDetGram h₀ hI₀ hu hframe χ hχsupp))
  let φ : SmoothForm 𝓘(ℝ, E) M ℂ 0 := SmoothForm.mapCoeff Complex.ofRealCLM
    (SmoothForm.ofFunction (F := ℝ) (logDetMetricComparison h₀ hI₀ h₁ hI₁))
  have hEq : ∀ᶠ y in 𝓝 x₀, (φ₁ - φ₀).1 y 0 = φ.1 y 0 := by
    filter_upwards [hW.mem_nhds hx₀W] with y hy
    have hdet₀ : 0 < (holomorphicFrameGramMatrix h₀ hI₀ frame y).det.re :=
      (Complex.lt_def.mp (posDef_holomorphicFrameGramMatrix h₀ hI₀ hframe (hWU hy)).det_pos).1
    have hdet₁ : 0 < (holomorphicFrameGramMatrix h₁ hI₁ frame y).det.re :=
      (Complex.lt_def.mp (posDef_holomorphicFrameGramMatrix h₁ hI₁ hframe (hWU hy)).det_pos).1
    dsimp only [φ₁, φ₀, φ]
    rw [Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
      SmoothForm.coe_mapCoeff, SmoothForm.coe_mapCoeff, SmoothForm.coe_mapCoeff,
      RoughForm.mapCoeff_apply, RoughForm.mapCoeff_apply, RoughForm.mapCoeff_apply,
      SmoothForm.coe_ofFunction, SmoothForm.coe_ofFunction, SmoothForm.coe_ofFunction,
      RoughForm.ofFunction_apply, RoughForm.ofFunction_apply, RoughForm.ofFunction_apply,
      Complex.ofRealCLM_apply,
      cutoffLogDetGram_apply_of_mem h₁ hI₁ hu hframe χ hχsupp (hWU hy),
      cutoffLogDetGram_apply_of_mem h₀ hI₀ hu hframe χ hχsupp (hWU hy),
      hχW y hy, one_mul, one_mul, logDetMetricComparison_apply,
      detMetricComparison_eq_div_holomorphicFrameGramMatrix h₀ hI₀ h₁ hI₁ hframe (hWU hy),
      Real.log_div hdet₁.ne' hdet₀.ne', Complex.ofRealCLM_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_sub]
  have hcong := delBar_del_congr_of_nhds_eq hEq
  rw [map_sub, map_sub] at hcong
  have hcong_ev : ((ofComplexManifold E M).delBar ((ofComplexManifold E M).del φ₁) -
      (ofComplexManifold E M).delBar ((ofComplexManifold E M).del φ₀)).1 x₀ ![v 0, v 1] =
      ((ofComplexManifold E M).delBar ((ofComplexManifold E M).del φ)).1 x₀ ![v 0, v 1] :=
    congrArg (fun η ↦ η ![v 0, v 1]) hcong
  change ((ofComplexManifold E M).delBar ((ofComplexManifold E M).del φ₁)).1 x₀ ![v 0, v 1] -
      ((ofComplexManifold E M).delBar ((ofComplexManifold E M).del φ₀)).1 x₀ ![v 0, v 1] =
      ((ofComplexManifold E M).delBar ((ofComplexManifold E M).del φ)).1 x₀ ![v 0, v 1]
    at hcong_ev
  have hlhs : (SmoothForm.mapCoeff Complex.ofRealCLM
      (firstChernForm E F V h₁ hI₁ - firstChernForm E F V h₀ hI₀)).1 x₀ ![v 0, v 1] =
      (Complex.I / (2 * Real.pi)) *
        (LinearMap.trace ℂ (V x₀) (chernCurvatureOp E F V h₁ hI₁ x₀ (v 0) (v 1)) -
          LinearMap.trace ℂ (V x₀) (chernCurvatureOp E F V h₀ hI₀ x₀ (v 0) (v 1))) := by
    simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Submodule.coe_sub,
      Pi.sub_apply, ContinuousAlternatingMap.sub_apply, Complex.ofRealCLM_apply,
      ← SmoothBundleForm.eval₂_apply, Complex.ofReal_sub,
      ← I_div_two_pi_mul_trace_chernCurvatureOp, mul_sub]
  rw [hlhs,
    trace_chernCurvatureOp_eq_delBar_del_cutoffLogDetGram h₁ hI₁ hu hframe χ hχsupp hW hx₀W hWU
      hχW (v 0) (v 1),
    trace_chernCurvatureOp_eq_delBar_del_cutoffLogDetGram h₀ hI₀ hu hframe χ hχsupp hW hx₀W hWU
      hχW (v 0) (v 1)]
  change _ * (_ - _) = _
  rw [hcong_ev]
  simp only [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]; rfl

/-- **First Chern form variation formula (complexified `∂̄ d` form)**:
`ι_ℂ (c₁(V, h₁) - c₁(V, h₀)) = (i / 2π) • ∂̄ d (log det H)`. -/
theorem firstChernForm_sub_mapCoeff_ofReal_eq_delBar_mextDeriv
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w) :
    SmoothForm.mapCoeff Complex.ofRealCLM
        (firstChernForm E F V h₁ hI₁ - firstChernForm E F V h₀ hI₀) =
      (Complex.I / (2 * Real.pi)) •
        (ofComplexManifold E M).delBar (mextDerivₗ 𝓘(ℝ, E) 0
          (SmoothForm.mapCoeff Complex.ofRealCLM
            (SmoothForm.ofFunction (F := ℝ) (logDetMetricComparison h₀ hI₀ h₁ hI₁)))) := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  let φ := SmoothForm.mapCoeff Complex.ofRealCLM
    (SmoothForm.ofFunction (F := ℝ) (logDetMetricComparison h₀ hI₀ h₁ hI₁))
  rw [firstChernForm_sub_mapCoeff_ofReal_eq_delBar_del h₀ hI₀ h₁ hI₁]
  congr 1
  rw [SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_ofComplexManifold φ, map_add,
    SmoothAlmostComplexStructure.delBar_delBar_ofComplexManifold φ, add_zero]

/-- **First Chern form variation formula (`dd^c_ℝ` form)**:
`c₁(V, h₁) - c₁(V, h₀) = -(2π)⁻¹ • realIDelDelBar E (logDetMetricComparison h₀ hI₀ h₁ hI₁)`. -/
theorem firstChernForm_sub_eq_neg_inv_two_pi_smul_realIDelDelBar
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w) :
    firstChernForm E F V h₁ hI₁ - firstChernForm E F V h₀ hI₀ =
      -((2 * Real.pi)⁻¹) • realIDelDelBar E (logDetMetricComparison h₀ hI₀ h₁ hI₁) := by
  let φ := SmoothForm.mapCoeff Complex.ofRealCLM
    (SmoothForm.ofFunction (F := ℝ) (logDetMetricComparison h₀ hI₀ h₁ hI₁))
  have hc : SmoothForm.mapCoeff Complex.ofRealCLM
      (firstChernForm E F V h₁ hI₁ - firstChernForm E F V h₀ hI₀) =
      SmoothForm.mapCoeff Complex.ofRealCLM
        (-((2 * Real.pi)⁻¹) • realIDelDelBar E (logDetMetricComparison h₀ hI₀ h₁ hI₁)) := by
    rw [firstChernForm_sub_mapCoeff_ofReal_eq_delBar_del h₀ hI₀ h₁ hI₁,
      SmoothAlmostComplexStructure.delBar_del_ofComplexManifold φ,
      map_smul, TauCeti.mapCoeff_ofReal_realIDelDelBar]
    ext x v
    simp only [SmoothForm.smul_toRoughForm, Submodule.coe_neg, Pi.smul_apply,
      Pi.neg_apply, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  ext x v
  have hx := congrArg (fun η : SmoothForm 𝓘(ℝ, E) M ℂ 2 ↦ η.1 x v) hc
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply] at hx
  exact Complex.ofReal_injective hx

/-- **First Chern form variation formula (explicit `d`-primitive)**:
`c₁(V, h₁) - c₁(V, h₀) = d (-(2π)⁻¹ • realHalfDC E (logDetMetricComparison h₀ hI₀ h₁ hI₁))`. -/
theorem firstChernForm_sub_eq_mextDeriv_neg_inv_two_pi_smul_realHalfDC
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w) :
    firstChernForm E F V h₁ hI₁ - firstChernForm E F V h₀ hI₀ =
      mextDerivₗ 𝓘(ℝ, E) 1
        (-((2 * Real.pi)⁻¹) • realHalfDC E (logDetMetricComparison h₀ hI₀ h₁ hI₁)) := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  rw [firstChernForm_sub_eq_neg_inv_two_pi_smul_realIDelDelBar h₀ hI₀ h₁ hI₁,
    realIDelDelBar_def, map_smul]

/-- The difference `c₁(V, h₁) - c₁(V, h₀)` of first Chern forms of any two smooth Hermitian metrics
is `d`-exact on `M`. -/
theorem firstChernForm_sub_mem_exactForms
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w) :
    firstChernForm E F V h₁ hI₁ - firstChernForm E F V h₀ hI₀ ∈ exactForms 𝓘(ℝ, E) M 2 := by
  rw [firstChernForm_sub_eq_neg_inv_two_pi_smul_realIDelDelBar h₀ hI₀ h₁ hI₁]
  exact Submodule.smul_mem _ _ (realIDelDelBar_mem_exactForms _)

/-- The degree-2 de Rham cohomology class `[c₁(V, h)] ∈ H²_dR(M; ℝ)` is independent of the choice
of smooth Hermitian metric `h` on `V`. -/
theorem deRhamCohomology_mk_firstChernForm_eq
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w) :
    let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
    deRhamCohomology.mk 𝓘(ℝ, E) 2
        ⟨firstChernForm E F V h₁ hI₁, (mem_closedForms 𝓘(ℝ, E) _).mpr
          ((firstChernForm E F V h₁ hI₁).isClosed_def.mp (isClosed_firstChernForm E F V h₁ hI₁))⟩ =
      deRhamCohomology.mk 𝓘(ℝ, E) 2
        ⟨firstChernForm E F V h₀ hI₀, (mem_closedForms 𝓘(ℝ, E) _).mpr
          ((firstChernForm E F V h₀ hI₀).isClosed_def.mp
            (isClosed_firstChernForm E F V h₀ hI₀))⟩ := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
  rw [← sub_eq_zero, ← map_sub, deRhamCohomology.mk_eq_zero_iff]
  exact firstChernForm_sub_mem_exactForms h₀ hI₀ h₁ hI₁

end FirstChernVariation

/-! ### 2. Kähler Trace of Two-Forms and Curvature Trace Agreement -/

section KahlerTraceAgreement

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private def twistedBilinForm (α : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E) x) :=
  LinearMap.mk₂ ℝ (fun u v ↦ α.eval₂ x u (ofComplexManifold E M x v))
    (fun _ _ _ ↦ SmoothBundleForm.eval₂_add_left α x _ _ _)
    (fun _ _ _ ↦ SmoothBundleForm.eval₂_smul_left α x _ _ _)
    (fun u v₁ v₂ ↦ by dsimp only; rw [map_add, SmoothBundleForm.eval₂_add_right])
    (fun c u v ↦ by dsimp only; rw [map_smul, SmoothBundleForm.eval₂_smul_right])

/-- The pointwise **Kähler trace** `tr_σ(α)(x) = (1/2) tr_{g_σ}((u, v) ↦ α_x(u, J_M v))` of a
smooth real `2`-form `α` with respect to a Kähler form `σ` on `M`. -/
def kahlerFormTrace {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  (2⁻¹ : ℝ) * TauCeti.bilinFormTrace (twistedBilinForm α x)

/-- Evaluation of `kahlerFormTrace` in any real `g_σ`-orthonormal basis of `T_x M`. -/
theorem kahlerFormTrace_eq_sum_orthonormal {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    kahlerFormTrace hσ α x =
      (2⁻¹ : ℝ) * ∑ j : ι, α.eval₂ x (b j) (ofComplexManifold E M x (b j)) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  dsimp only [kahlerFormTrace]
  rw [TauCeti.bilinFormTrace_eq_sum (twistedBilinForm α x) b]; rfl

/-- Evaluation of `kahlerFormTrace` in any `g_σ`-unitary `ℂ`-orthonormal basis of
`(T_x M, g_σ, J_M)`: `tr_σ(α)(x) = ∑ k, α_x(e_k, J_M e_k)`. -/
theorem kahlerFormTrace_eq_sum_complex_orthonormal {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (α : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) {ι : Type*} [Fintype ι]
    (e : let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
      let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
      OrthonormalBasis ι ℂ (TangentSpace 𝓘(ℝ, E) x)) :
    kahlerFormTrace hσ α x =
      ∑ k : ι, α.eval₂ x (e k) (ofComplexManifold E M x (e k)) := by
  classical
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  let v : ι × Fin 2 → TangentSpace 𝓘(ℝ, E) x := fun p ↦
    match p.2 with
    | 0 => e p.1
    | 1 => Complex.I • e p.1
  have horth_c := orthonormal_iff_ite.mp e.orthonormal
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, a⟩ ⟨j, b⟩
    have hre (u w : TangentSpace 𝓘(ℝ, E) x) :
        inner ℝ u w = (inner ℂ u w).re :=
      (kahlerTangentInnerProductSpace_re_inner hσ x u w).symm
    rw [hre]
    fin_cases a <;> fin_cases b
    · dsimp only [v]
      rw [horth_c i j]
      by_cases hij : i = j <;> simp [hij]
    · dsimp only [v]
      rw [inner_smul_right, horth_c i j]
      by_cases hij : i = j <;> simp [hij]
    · dsimp only [v]
      rw [inner_smul_left, horth_c i j]
      by_cases hij : i = j <;> simp [hij]
    · dsimp only [v]
      rw [inner_smul_left, inner_smul_right, horth_c i j]
      by_cases hij : i = j <;> simp [hij]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro w _
    have hrepr : w = ∑ i : ι, (inner ℂ (e i) w) • e i := (e.sum_repr' w).symm
    rw [hrepr]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    let c : ℂ := inner ℂ (e i) w
    have hdecomp : c • e i = c.re • v (i, 0) + c.im • v (i, 1) := by
      dsimp only [v]
      have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
      calc c • e i = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • e i := by rw [← hc]
        _ = (c.re : ℂ) • e i + ((c.im : ℂ) * Complex.I) • e i := add_smul _ _ _
        _ = c.re • e i + c.im • (Complex.I • e i) := by
          rw [← algebraMap_smul ℂ c.re (e i), Complex.coe_algebraMap, mul_smul,
            ← algebraMap_smul ℂ c.im (Complex.I • e i), Complex.coe_algebraMap]
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, 0), rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, 1), rfl⟩))
  let b : OrthonormalBasis (ι × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    OrthonormalBasis.mk hon hsp
  have hb (p : ι × Fin 2) : b p = v p := OrthonormalBasis.coe_mk hon hsp ▸ rfl
  rw [kahlerFormTrace_eq_sum_orthonormal hσ α x b, Fintype.sum_prod_type]
  simp only [hb, Fin.sum_univ_two]
  have hterm (k : ι) :
      α.eval₂ x (v (k, 0)) (ofComplexManifold E M x (v (k, 0))) +
        α.eval₂ x (v (k, 1)) (ofComplexManifold E M x (v (k, 1))) =
      2 * α.eval₂ x (e k) (ofComplexManifold E M x (e k)) := by
    dsimp only [v]
    have hI : Complex.I • e k = ofComplexManifold E M x (e k) :=
      kahlerTangentInnerProductSpace_I_smul hσ x (e k)
    rw [hI]; dsimp only
    rw [show ((ofComplexManifold E M).toEndomorphism x)
        (((ofComplexManifold E M).toEndomorphism x) (e k)) = -(e k) from
      SmoothAlmostComplexStructure.apply_apply (ofComplexManifold E M) x (e k),
      SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_swap, two_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

private lemma kahlerFormTrace_eq_sum_std {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
    let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσ x
    kahlerFormTrace hσ α x =
      ∑ k, α.eval₂ x (stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x) k)
        (ofComplexManifold E M x (stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x) k)) := by
  intro _ _ _
  exact kahlerFormTrace_eq_sum_complex_orthonormal hσ α x
    (stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x))

/-- Additivity of `kahlerFormTrace` in the two-form `α`. -/
theorem kahlerFormTrace_add {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (α β : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    kahlerFormTrace hσ (α + β) x = kahlerFormTrace hσ α x + kahlerFormTrace hσ β x := by
  rw [kahlerFormTrace_eq_sum_std hσ (α + β) x, kahlerFormTrace_eq_sum_std hσ α x,
    kahlerFormTrace_eq_sum_std hσ β x, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ SmoothBundleForm.eval₂_add α β x _ _

/-- Negation equivariance of `kahlerFormTrace`. -/
theorem kahlerFormTrace_neg {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    kahlerFormTrace hσ (-α) x = -kahlerFormTrace hσ α x := by
  rw [kahlerFormTrace_eq_sum_std hσ (-α) x, kahlerFormTrace_eq_sum_std hσ α x,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ SmoothBundleForm.eval₂_neg α x _ _

/-- Subtraction equivariance of `kahlerFormTrace`. -/
theorem kahlerFormTrace_sub {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (α β : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    kahlerFormTrace hσ (α - β) x = kahlerFormTrace hσ α x - kahlerFormTrace hσ β x := by
  rw [sub_eq_add_neg, kahlerFormTrace_add, kahlerFormTrace_neg, sub_eq_add_neg]

/-- Real scalar linearity of `kahlerFormTrace`. -/
theorem kahlerFormTrace_smul {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (c : ℝ) (α : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    kahlerFormTrace hσ (c • α) x = c * kahlerFormTrace hσ α x := by
  rw [kahlerFormTrace_eq_sum_std hσ (c • α) x, kahlerFormTrace_eq_sum_std hσ α x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, SmoothForm.smul_toRoughForm,
    Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

section BundleCurvatureTrace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

/-- **Pointwise curvature trace agreement**:
`(2π)⁻¹ Re tr_ℂ(i Λ_σ F_{∇_h}(x)) = tr_σ(c₁(V, h))(x)`. -/
theorem inv_two_pi_mul_re_trace_kahlerCurvatureEnd_chernConnection_eq
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) :
    let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
    (2 * Real.pi)⁻¹ * (LinearMap.trace ℂ (V x)
      (kahlerCurvatureEnd hσ (chernConnection E F V h hI) x)).re =
      kahlerFormTrace hσ (firstChernForm E F V h hI) x := by
  intro _
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσ x
  let e := stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)
  rw [kahlerCurvatureEnd_def, LinearMap.kahlerContraction_def, map_sum, Complex.re_sum,
    Finset.mul_sum, kahlerFormTrace_eq_sum_complex_orthonormal hσ (firstChernForm E F V h hI) x e]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcurv (v : TangentSpace 𝓘(ℝ, E) x) :
      curvatureComplexOp (chernConnection E F V h hI) x (e k) v =
        chernCurvatureOp E F V h hI x (e k) v := by
    ext w
    rw [curvatureComplexOp_apply_of_isComplexConnection
      (isComplexConnection_chernConnection E F V h hI) x (e k) v w,
      chernCurvatureOp_apply]
  dsimp only [e] at hcurv ⊢
  rw [hcurv _, LinearMap.map_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, zero_sub, firstChernForm_eval₂]
  simp only [one_mul, mul_neg, neg_mul]
  rfl

/-- **Integrated Chern–Weil degree formula** on a compact Kähler manifold `(M, σ)`:
`deg_σ(V, ∇_h) = ∫_M tr_σ(c₁(V, h)) dV_σ`. -/
theorem kahlerBundleDegree_chernConnection_eq_integral_kahlerFormTrace [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
    have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    kahlerBundleDegree hσ (chernConnection E F V h hI) =
      ∫ x : WithMetric hσ.toContMDiffRiemannianMetric,
        kahlerFormTrace hσ (firstChernForm E F V h hI) x.ofWithMetric
        ∂(riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)) := by
  intro _ _
  rw [kahlerBundleDegree_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact inv_two_pi_mul_re_trace_kahlerCurvatureEnd_chernConnection_eq hσ h hI x.ofWithMetric

end BundleCurvatureTrace

end KahlerTraceAgreement

/-! ### 3. Wedge-Product Comparison, Stokes Vanishing, and Metric-Independence -/

section MetricIndependence

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private lemma adapted_orthonormalBasis_of_isKahler {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) {m : ℕ} (hm : Module.finrank ℂ E = m + 1) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    ∃ b : OrthonormalBasis (Fin (m + 1) × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x),
      (∀ i, b (i, 1) = ofComplexManifold E M x (b (i, 0))) ∧
      IsDiagTwoForm b.toBasis (σ.1 x) (fun _ ↦ 1) ∧
      (b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm (m + 1) 2)))).toBasis.orientation =
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hm))).orientationAt
          x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E; let J := ofComplexManifold E M
  have hnR : Module.finrank ℝ E = 2 * (m + 1) :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hm)
  have hinner (u v : TangentSpace 𝓘(ℝ, E) x) : inner ℝ u v = σ.eval₂ x u (J x v) :=
    hσ.toContMDiffRiemannianMetric_inner x u v
  have hJ_iso (u v : TangentSpace 𝓘(ℝ, E) x) : inner ℝ (J x u) (J x v) = inner ℝ u v := by
    rw [hinner, hinner]; exact SmoothTwoForm.invariant_iff.mp hσ.invariant x u (J x v)
  have hJ_norm (v : TangentSpace 𝓘(ℝ, E) x) : ‖(J.almostComplexStructureAt x) v‖ = ‖v‖ := by
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    have hsq : ‖J x v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hJ_iso]
    nlinarith [norm_nonneg (J x v), norm_nonneg v]
  obtain ⟨b0, hbJ⟩ :=
    (J.almostComplexStructureAt x).exists_adapted_orthonormalBasis hJ_norm (m + 1) hnR
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hbJ
  let eIdx : Fin (m + 1) × Fin 2 ≃ Fin (2 * (m + 1)) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm (m + 1) 2))
  let b := b0.reindex eIdx.symm
  have heIdx0 (k : Fin (m + 1)) : eIdx (k, 0) = ⟨2 * k.val, by omega⟩ := by ext; simp [eIdx]
  have heIdx1 (k : Fin (m + 1)) : eIdx (k, 1) = ⟨2 * k.val + 1, by omega⟩ := by
    ext; simp [eIdx]; omega
  have hb_pair (k : Fin (m + 1)) : b (k, 1) = J x (b (k, 0)) := by
    simp only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    change b0 (eIdx (k, 1)) = J x (b0 (eIdx (k, 0))); rw [heIdx1, heIdx0]; exact hbJ k
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have hσ00 (i j : Fin (m + 1)) : σ.1 x ![b (i, 0), b (j, 0)] = 0 := by
    have hJ : -(J x (b (j, 1))) = b (j, 0) := by rw [hb_pair, J.apply_apply, _root_.neg_neg]
    have h1 : σ.1 x ![b (i, 0), b (j, 0)] = -σ.1 x ![b (i, 0), J x (b (j, 1))] := by
      rw [← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply, ← hJ]
      exact SmoothBundleForm.eval₂_neg_right σ x _ _
    rw [h1, ← SmoothBundleForm.eval₂_apply, ← hinner, horth (i, 0) (j, 1)]; simp
  have hσdiag : IsDiagTwoForm b.toBasis (σ.1 x) (fun _ ↦ 1) := by
    refine ⟨hσ00, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simp only [OrthonormalBasis.coe_toBasis]; rw [hb_pair i, hb_pair j,
        ← SmoothBundleForm.eval₂_apply,
        SmoothTwoForm.invariant_iff.mp hσ.invariant x (b (i, 0)) (b (j, 0)),
        SmoothBundleForm.eval₂_apply]; exact hσ00 i j
    · simp only [OrthonormalBasis.coe_toBasis]
      rw [hb_pair j, ← SmoothBundleForm.eval₂_apply, ← hinner, horth (i, 0) (j, 0)]; simp
  have hcoe : (b0.toBasis : Fin (2 * (m + 1)) → TangentSpace 𝓘(ℝ, E) x) = interleave b := by
    funext r; simp only [OrthonormalBasis.coe_toBasis, interleave_apply, b,
      OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    exact congrArg b0 (eIdx.apply_symm_apply r).symm
  have hor : (b.reindex eIdx).toBasis.orientation = ((complexManifoldOrientation E M).reindex
      (finCongr (congrArg (2 * ·) hm))).orientationAt x := by
    rw [show (b.reindex eIdx).toBasis = b0.toBasis by ext r; simp [b],
      ← hσ.tames.volumeOrientation_eq_complexManifoldOrientation hm,
      hσ.tames.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR b0.toBasis,
      hcoe, SmoothTwoForm.volumeForm_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      wedgePow_apply_interleave_of_isDiag b hσdiag]
    simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  exact ⟨b, hb_pair, hσdiag, hor⟩

/-- **Pointwise top-form ratio of `α ∧ σ^m` on a Kähler `(m + 1)`-manifold**:
`(α ∧ σ^m) / dV_σ = m! * tr_σ(α)` with respect to the complex orientation of `M`. -/
theorem topFormRatio_wedge_wedgePow_eq_factorial_mul_kahlerFormTrace
    {m : ℕ} (hm : Module.finrank ℂ E = m + 1)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    topFormRatio ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hm)))
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * m = 2 * (m + 1))
          (SmoothForm.wedge α (σ.wedgePow m))).1 x =
      (m.factorial : ℝ) * kahlerFormTrace hσ α x := by
  intro _ _
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hm))
  obtain ⟨b, hbJ, hσdiag, hor⟩ := adapted_orthonormalBasis_of_isKahler hσ hm x
  set bInt := b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm (m + 1) 2)))
  have hcoe : (bInt : Fin (2 * (m + 1)) → TangentSpace 𝓘(ℝ, E) x) = interleave b := by
    funext r; simp only [bInt, OrthonormalBasis.coe_reindex, Function.comp_apply,
      Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, interleave_apply]
  rw [topFormRatio_eq_apply_of_orthonormal o _ x bInt hor, hcoe, SmoothForm.cast_apply,
    SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    SmoothForm.wedgePow_apply, ← OrthonormalBasis.coe_toBasis,
    pairedWedge_wedgePow_apply_interleave_of_isDiag b.toBasis (α.1 x) hσdiag]
  simp only [Finset.prod_const_one, mul_one, OrthonormalBasis.coe_toBasis]
  rw [kahlerFormTrace_eq_sum_orthonormal hσ α x b, Fintype.sum_prod_type]
  have hpair (i : Fin (m + 1)) :
      α.1 x ![b (i, 0), b (i, 1)] = (2⁻¹ : ℝ) * ∑ j : Fin 2,
        α.eval₂ x (b (i, j)) (ofComplexManifold E M x (b (i, j))) := by
    rw [Fin.sum_univ_two, hbJ i, SmoothAlmostComplexStructure.apply_apply,
      SmoothBundleForm.eval₂_neg_right,
      SmoothBundleForm.eval₂_swap (v := (ofComplexManifold E M).toEndomorphism x (b (i, 0))),
      _root_.neg_neg, ← two_mul, SmoothBundleForm.eval₂_apply]
    ring
  simp_rw [hpair, ← Finset.mul_sum]

private lemma kahlerFormTrace_eq_zero_of_finrank_zero {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (hn : Module.finrank ℂ E = 0) (α : SmoothTwoForm 𝓘(ℝ, E) M) :
    kahlerFormTrace hσ α = fun _ ↦ 0 := by
  funext x
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσ x
  let e := stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)
  rw [kahlerFormTrace_eq_sum_complex_orthonormal hσ α x e]
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hdimR : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 0 := by
    rw [LinearEquiv.finrank_eq ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).linearEquivAt
      ℝ x (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x)),
      _root_.finrank_real_of_complex E, hn, mul_zero]
  have _ : Subsingleton (TangentSpace 𝓘(ℝ, E) x) := Module.finrank_zero_iff.mp hdimR
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [Subsingleton.elim (e k) 0, SmoothBundleForm.eval₂_zero_left]

/-- Continuity of `kahlerFormTrace hσ α : M → ℝ` on any Kähler manifold `(M, σ)`. -/
theorem continuous_kahlerFormTrace {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) : Continuous (kahlerFormTrace hσ α) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  cases hn : Module.finrank ℂ E with
  | zero => rw [kahlerFormTrace_eq_zero_of_finrank_zero hσ hn α]; exact continuous_const
  | succ m =>
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    let Ω : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1)) :=
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * m = 2 * (m + 1)) (SmoothForm.wedge α (σ.wedgePow m))
    have hcont : Continuous (topFormRatio
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))) Ω.1) :=
      continuous_topFormRatio _ (Ω.isSmoothForm.of_le bot_le)
    have hEq : kahlerFormTrace hσ α =
        fun x ↦ (m.factorial : ℝ)⁻¹ * topFormRatio
          ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))) Ω.1 x := by
      funext x
      rw [topFormRatio_wedge_wedgePow_eq_factorial_mul_kahlerFormTrace hn hσ α x,
        inv_mul_cancel_left₀ hm_ne]
    rw [hEq]; exact continuous_const.mul hcont

/-- **Stokes vanishing of Kähler trace of exact `2`-forms**: on a compact Kähler manifold
`(M, σ)`, `∫_M tr_σ(α) dV_σ = 0` for every `d`-exact smooth real `2`-form `α`. -/
theorem integral_kahlerFormTrace_eq_zero_of_isExact [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {α : SmoothTwoForm 𝓘(ℝ, E) M} (hα : α ∈ exactForms 𝓘(ℝ, E) M 2) :
    have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    ∫ x : WithMetric hσ.toContMDiffRiemannianMetric,
      kahlerFormTrace hσ α x.ofWithMetric
      ∂(riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)) = 0 := by
  intro _
  set gσ := hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨gσ.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContinuousRiemannianBundle gσ
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have hmap : Measure.map WithMetric.ofWithMetric
      (riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)) =
      riemannianVolume 𝓘(ℝ, E) M :=
    (WithMetric.measurePreserving_ofWithMetric hσ.toContMDiffRiemannianMetric).map_eq
  have hvol_eq :
      (∫ x : WithMetric hσ.toContMDiffRiemannianMetric,
          kahlerFormTrace hσ α x.ofWithMetric
          ∂(riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric))) =
        ∫ y : M, kahlerFormTrace hσ α y ∂(riemannianVolume 𝓘(ℝ, E) M) := by
    rw [← hmap, MeasureTheory.integral_map WithMetric.continuous_ofWithMetric.aemeasurable
      (continuous_kahlerFormTrace hσ α).aestronglyMeasurable]
  rw [hvol_eq]
  cases hn : Module.finrank ℂ E with
  | zero => simp [kahlerFormTrace_eq_zero_of_finrank_zero hσ hn α]
  | succ m =>
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 0 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
    let Ω : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1)) :=
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * m = 2 * (m + 1)) (SmoothForm.wedge α (σ.wedgePow m))
    have hmul : (m.factorial : ℝ) * ∫ x : M, kahlerFormTrace hσ α x ∂riemannianVolume 𝓘(ℝ, E) M =
        integralTopForm o Ω.1 := by
      rw [integralTopForm_eq_integral_topFormRatio o (Ω.isSmoothForm.of_le bot_le),
        ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      exact (topFormRatio_wedge_wedgePow_eq_factorial_mul_kahlerFormTrace hn hσ α x).symm
    have hexact_Ω : Ω ∈ exactForms 𝓘(ℝ, E) M (2 * (m + 1)) := by
      let _ : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
      have hσm : σ.wedgePow m ∈ closedForms 𝓘(ℝ, E) M (2 * m) :=
        SmoothForm.wedgePow_mem_closedForms ((mem_closedForms 𝓘(ℝ, E) _).mpr
          (σ.isClosed_def.mp hσ.isClosed)) m
      have hcast : ∀ {a b : ℕ} (h : a = b) {η : SmoothForm 𝓘(ℝ, E) M ℝ a},
          η ∈ exactForms 𝓘(ℝ, E) M a →
          LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h η ∈
            exactForms 𝓘(ℝ, E) M b := fun h _ hη ↦ by subst h; exact hη
      exact hcast _ (SmoothForm.wedge_mem_exactForms_of_left_mem hα hσm)
    have hstokes : integralTopForm o Ω.1 = 0 :=
      TauCeti.integralTopForm_eq_zero_of_mem_exactForms (by omega) o hexact_Ω
    rw [hstokes] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hm_ne

section BundleDegreeInvariance

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

/-- **Metric-independence of Chern–Weil `σ`-degree**: on a compact Kähler manifold `(M, σ)`, for any
two smooth Hermitian metrics `h₀, h₁` on `V → M`, `deg_σ(V, ∇₁) = deg_σ(V, ∇₀)`. -/
theorem kahlerBundleDegree_chernConnection_eq [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w) :
    let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
    kahlerBundleDegree hσ (chernConnection E F V h₁ hI₁) =
      kahlerBundleDegree hσ (chernConnection E F V h₀ hI₀) := by
  intro _
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hint_fn (α : SmoothTwoForm 𝓘(ℝ, E) M) :
      Integrable (fun x : WithMetric hσ.toContMDiffRiemannianMetric ↦
          kahlerFormTrace hσ α x.ofWithMetric)
        (riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)) := by
    have hcont : Continuous (fun x : WithMetric hσ.toContMDiffRiemannianMetric ↦
        kahlerFormTrace hσ α x.ofWithMetric) :=
      (continuous_kahlerFormTrace hσ α).comp WithMetric.continuous_ofWithMetric
    have _ : CompactSpace (WithMetric hσ.toContMDiffRiemannianMetric) :=
      (WithMetric.homeomorph hσ.toContMDiffRiemannianMetric).symm.compactSpace
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [kahlerBundleDegree_chernConnection_eq_integral_kahlerFormTrace hσ h₁ hI₁,
    kahlerBundleDegree_chernConnection_eq_integral_kahlerFormTrace hσ h₀ hI₀, ← sub_eq_zero]
  rw [← MeasureTheory.integral_sub (hint_fn _) (hint_fn _)]
  simp_rw [← kahlerFormTrace_sub hσ]
  exact integral_kahlerFormTrace_eq_zero_of_isExact hσ
    (firstChernForm_sub_mem_exactForms h₀ hI₀ h₁ hI₁)

/-- **Metric-independence of Mumford–Takemoto `σ`-slope**: on a compact Kähler manifold `(M, σ)`,
for any two smooth Hermitian metrics `h₀, h₁` on `V → M`, `μ_σ(V, ∇₁) = μ_σ(V, ∇₀)`. -/
theorem kahlerBundleSlope_chernConnection_eq [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w) :
    let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
    kahlerBundleSlope hσ (chernConnection E F V h₁ hI₁) =
      kahlerBundleSlope hσ (chernConnection E F V h₀ hI₀) := by
  intro _
  simp only [kahlerBundleSlope_def, kahlerBundleDegree_chernConnection_eq hσ h₀ hI₀ h₁ hI₁]

/-- **Intrinsic Chern–Weil degree and Mumford–Takemoto slope on compact Kähler manifolds**:
every finite-rank holomorphic vector bundle `V → M` over a compact Hausdorff Kähler manifold
`(M, σ)` admits a smooth Hermitian metric, and all smooth Hermitian metrics yield the same
Chern–Weil `σ`-degree and slope. -/
theorem exists_hermitianMetric_and_intrinsic_degree_slope [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
    ∃ (d μ : ℝ) (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
      (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w),
      d = kahlerBundleDegree hσ (chernConnection E F V h hI) ∧
      μ = kahlerBundleSlope hσ (chernConnection E F V h hI) ∧
      ∀ (h' : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
        (hI' : ∀ x (u w : V x), h'.inner x (Complex.I • u) (Complex.I • w) = h'.inner x u w),
        kahlerBundleDegree hσ (chernConnection E F V h' hI') = d ∧
        kahlerBundleSlope hσ (chernConnection E F V h' hI') = μ := by
  intro _
  obtain ⟨h, hI⟩ := exists_hermitianMetric_of_paracompact (E := E) (M := M) (F := F) (V := V)
  refine ⟨kahlerBundleDegree hσ (chernConnection E F V h hI),
    kahlerBundleSlope hσ (chernConnection E F V h hI), h, hI, rfl, rfl, fun h' hI' ↦ ?_⟩
  exact ⟨kahlerBundleDegree_chernConnection_eq hσ h hI h' hI',
    kahlerBundleSlope_chernConnection_eq hσ h hI h' hI'⟩

end BundleDegreeInvariance

end MetricIndependence

/-! ### 4. Conformal Rescaling and Flat vs. Gaussian Line-Bundle Examples -/

section ConformalAndGaussianExamples

section ConformalRescale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

/-- Conformal rescaling `h₁ = e^{-φ} h₀` of a smooth Hermitian metric `(h₀, hI₀)` by
`φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯`. -/
def conformalRescaleHermitianMetric
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V :=
  h₀.rescale (fun x ↦ Real.exp (-φ x))
    (Real.contDiff_exp.contMDiff.comp φ.contMDiff.neg) (fun _ ↦ Real.exp_pos _)

omit [FiniteDimensional ℂ E] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ F]
  [∀ (x : M), IsScalarTower ℝ ℂ (V x)] [∀ (x : M), IsTopologicalAddGroup (V x)]
  [∀ (x : M), ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
/-- `i`-invariance is preserved by conformal rescaling `h₁ = e^{-φ} h₀`. -/
theorem conformalRescaleHermitianMetric_I_invariant
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∀ x (u w : V x),
      (conformalRescaleHermitianMetric h₀ φ).inner x (Complex.I • u) (Complex.I • w) =
        (conformalRescaleHermitianMetric h₀ φ).inner x u w := by
  intro x u w
  simp only [conformalRescaleHermitianMetric, ContMDiffRiemannianMetric.rescale_inner, hI₀]

omit [FiniteDimensional ℂ E] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
/-- For conformal rescaling `h₁ = e^{-φ} h₀`, the metric comparison endomorphism is
`H_x = e^{-φ(x)} • id`. -/
theorem metricComparisonEnd_conformalRescale
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    metricComparisonEnd h₀ hI₀ (conformalRescaleHermitianMetric h₀ φ)
        (conformalRescaleHermitianMetric_I_invariant h₀ hI₀ φ) x =
      (Real.exp (-φ x) : ℂ) • ContinuousLinearMap.id ℂ (V x) := by
  ext u
  symm
  refine eq_metricComparisonEnd_of_inner_eq h₀ hI₀ _ _ x
    (fun w ↦ (Real.exp (-φ x) : ℂ) • w) (fun v w ↦ ?_) u
  rw [show (Real.exp (-φ x) : ℂ) • v = Real.exp (-φ x) • v from by
    rw [← algebraMap_smul ℂ (Real.exp (-φ x)) v, Complex.coe_algebraMap],
    h₀.symm, map_smul, smul_eq_mul]
  simp only [conformalRescaleHermitianMetric, ContMDiffRiemannianMetric.rescale_inner, h₀.symm]

omit [FiniteDimensional ℂ E] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
/-- For conformal rescaling `h₁ = e^{-φ} h₀` on a rank-`r` bundle,
`det H_x = e^{-r φ(x)}`. -/
theorem detMetricComparison_conformalRescale
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    detMetricComparison h₀ hI₀ (conformalRescaleHermitianMetric h₀ φ)
        (conformalRescaleHermitianMetric_I_invariant h₀ hI₀ φ) x =
      Real.exp (-(Module.finrank ℂ F : ℝ) * φ x) := by
  have _ : FiniteDimensional ℂ (V x) := VectorBundle.finiteDimensional ℂ F V x
  have hfr : Module.finrank ℂ (V x) = Module.finrank ℂ F :=
    ((trivializationAt F V x).linearEquivAt ℂ x
      (mem_baseSet_trivializationAt F V x)).finrank_eq
  apply Complex.ofReal_injective
  rw [coe_detMetricComparison, metricComparisonEnd_conformalRescale h₀ hI₀ φ x]
  change LinearMap.det ((Real.exp (-φ x) : ℂ) • (LinearMap.id : V x →ₗ[ℂ] V x)) =
    ((Real.exp (-(Module.finrank ℂ F : ℝ) * φ x) : ℝ) : ℂ)
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, hfr, ← Complex.ofReal_pow,
    ← Real.exp_nat_mul]
  ring_nf

omit [FiniteDimensional ℂ E] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- For conformal rescaling `h₁ = e^{-φ} h₀` on a rank-`r` bundle, `log det H = -r • φ`. -/
theorem logDetMetricComparison_conformalRescale
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    logDetMetricComparison h₀ hI₀ (conformalRescaleHermitianMetric h₀ φ)
        (conformalRescaleHermitianMetric_I_invariant h₀ hI₀ φ) =
      -(Module.finrank ℂ F : ℝ) • φ := by
  ext x
  rw [logDetMetricComparison_apply, detMetricComparison_conformalRescale h₀ hI₀ φ x,
    Real.log_exp]
  simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, neg_mul]

/-- **Conformal rescaling formula for the first Chern form**:
`c₁(V, e^{-φ} h₀) - c₁(V, h₀) = (r / (2π)) • dd^c_ℝ φ`. -/
theorem firstChernForm_conformalRescale_sub
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    firstChernForm E F V (conformalRescaleHermitianMetric h₀ φ)
        (conformalRescaleHermitianMetric_I_invariant h₀ hI₀ φ) -
      firstChernForm E F V h₀ hI₀ =
      ((Module.finrank ℂ F : ℝ) / (2 * Real.pi)) • realIDelDelBar E φ := by
  rw [firstChernForm_sub_eq_neg_inv_two_pi_smul_realIDelDelBar h₀ hI₀ _ _,
    logDetMetricComparison_conformalRescale h₀ hI₀ φ, map_smul, smul_smul]
  congr 1; ring

end ConformalRescale

section FlatVsGaussian

/-- The flat Euclidean Hermitian metric `h₀(z)(u, w) = Re(ū w)` on the trivial holomorphic line
bundle `Bundle.Trivial ℂ ℂ → ℂ`. -/
def flatTrivialLineBundleMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (Bundle.Trivial ℂ ℂ) where
  inner _ := innerSL ℝ
  symm _ u v := by rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
  pos _ _ hv := by rw [innerSL_apply_apply]; exact real_inner_self_pos.mpr hv
  isVonNBounded _ := by
    have hset : {v : ℂ | ((innerSL ℝ) v) v < 1} = Metric.ball 0 1 := by
      ext v
      simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, sq_lt_one_iff_abs_lt_one, abs_norm]
    rw [hset]; exact NormedSpace.isVonNBounded_ball ℝ ℂ 1
  contMDiff x := by
    rw [contMDiffAt_section_iff]
    convert! contMDiffAt_const (c := innerSL (𝕜 := ℝ) (E := ℂ))
    ext v w
    simp [hom_trivializationAt_apply, inCoordinates]

/-- `i`-invariance of `flatTrivialLineBundleMetric`. -/
theorem flatTrivialLineBundleMetric_I_invariant (z u w : ℂ) :
    flatTrivialLineBundleMetric.inner z (Complex.I • u) (Complex.I • w) =
      flatTrivialLineBundleMetric.inner z u w := by
  change inner ℝ (Complex.I * u) (Complex.I * w) = inner ℝ u w
  simp only [Complex.inner, map_mul, Complex.conj_I, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

/-- The flat Euclidean Hermitian metric on `Bundle.Trivial ℂ ℂ → ℂ` has vanishing first Chern
form: `c₁(Bundle.Trivial ℂ ℂ, h₀) = 0`. -/
theorem firstChernForm_flatTrivialLineBundleMetric :
    firstChernForm ℂ ℂ (Bundle.Trivial ℂ ℂ) flatTrivialLineBundleMetric
        flatTrivialLineBundleMetric_I_invariant = 0 := by
  let frame : Fin 1 → Π y : ℂ, Bundle.Trivial ℂ ℂ y := fun _ _ ↦ (1 : ℂ)
  have hframe_cont : ContMDiffOn 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ∞
      (T% (fun _ : ℂ ↦ (1 : ℂ))) Set.univ := fun y _ ↦
    (contMDiffWithinAt_section_iff (IB := 𝓘(ℂ, ℂ))).2 (contMDiffWithinAt_const (c := (1 : ℂ)))
  have hframe : IsLocalFrameOn 𝓘(ℂ, ℂ) ℂ ∞ frame Set.univ :=
    IsLocalFrameOn.of_finrank_eq_one (Module.finrank_self ℂ) hframe_cont fun _ _ ↦ one_ne_zero
  let χ : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯ := ContMDiffMap.const 1
  have hsupp : tsupport (χ : ℂ → ℝ) ⊆ Set.univ := Set.subset_univ _
  have hgram (y : ℂ) :
      holomorphicFrameGramMatrix flatTrivialLineBundleMetric
        flatTrivialLineBundleMetric_I_invariant frame y 0 0 = 1 := by
    rw [holomorphicFrameGramMatrix_apply, hermitianInner_apply]
    dsimp only [frame]
    change (inner ℝ (1 : ℂ) 1 : ℂ) + Complex.I * (inner ℝ (Complex.I • (1 : ℂ)) 1 : ℂ) = 1
    simp [Complex.inner]
  have hcutoff0 : cutoffLogDetGram flatTrivialLineBundleMetric
      flatTrivialLineBundleMetric_I_invariant isOpen_univ hframe χ hsupp = 0 := by
    ext y
    rw [cutoffLogDetGram_apply_of_mem flatTrivialLineBundleMetric
      flatTrivialLineBundleMetric_I_invariant isOpen_univ hframe χ hsupp (Set.mem_univ y)]
    have hdet : (holomorphicFrameGramMatrix flatTrivialLineBundleMetric
        flatTrivialLineBundleMetric_I_invariant frame y).det = 1 := by
      rw [Matrix.det_fin_one, hgram y]
    rw [hdet, Complex.one_re, Real.log_one, mul_zero]; rfl
  have hzero_f : SmoothForm.mapCoeff Complex.ofRealCLM
      (SmoothForm.ofFunction (F := ℝ) (0 : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯)) = 0 := by
    ext y v; simp
  ext z v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, ← SmoothBundleForm.eval₂_apply, firstChernForm_eval₂,
    trace_chernCurvatureOp_eq_delBar_del_cutoffLogDetGram flatTrivialLineBundleMetric
      flatTrivialLineBundleMetric_I_invariant isOpen_univ hframe χ hsupp isOpen_univ
      (Set.mem_univ z) Set.Subset.rfl (fun _ _ ↦ rfl) (v 0) (v 1),
    hcutoff0, hzero_f, map_zero, map_zero]
  simp

/-- Smooth squared Euclidean norm `z ↦ |z|² = z.re * z.re + z.im * z.im` on `ℂ`. -/
def complexPlaneNormSq : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯ := -complexPlaneNegNormSq

/-- Pointwise evaluation of `complexPlaneNormSq`. -/
@[simp, grind =]
theorem complexPlaneNormSq_apply (z : ℂ) :
    complexPlaneNormSq z = z.re * z.re + z.im * z.im := by
  simp only [complexPlaneNormSq, ContMDiffMap.coe_neg, Pi.neg_apply, complexPlaneNegNormSq_apply,
    _root_.neg_neg]

/-- `realHalfDC ℂ complexPlaneNormSq` evaluates to `x dy - y dx` pointwise on `ℂ`. -/
theorem realHalfDC_complexPlaneNormSq (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    (realHalfDC ℂ complexPlaneNormSq).1 z ![v] =
      z.re * (NormedSpace.fromTangentSpace z v).im -
        z.im * (NormedSpace.fromTangentSpace z v).re := by
  have hd_norm : HasFDerivAt (fun w : ℂ ↦ w.re * w.re + w.im * w.im)
      ((z.re • Complex.reCLM + z.re • Complex.reCLM) +
        (z.im • Complex.imCLM + z.im • Complex.imCLM)) z :=
    ((Complex.reCLM.hasFDerivAt (x := z)).fun_mul (Complex.reCLM.hasFDerivAt (x := z))).add
      ((Complex.imCLM.hasFDerivAt (x := z)).fun_mul (Complex.imCLM.hasFDerivAt (x := z)))
  have hmv (a : TangentSpace 𝓘(ℝ, ℂ) z) :
      mvfderiv 𝓘(ℝ, ℂ) complexPlaneNormSq z a =
        2 * (z.re * (NormedSpace.fromTangentSpace z a).re +
          z.im * (NormedSpace.fromTangentSpace z a).im) := by
    have hfn : (complexPlaneNormSq : ℂ → ℝ) = fun w ↦ w.re * w.re + w.im * w.im :=
      funext complexPlaneNormSq_apply
    rw [hfn, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      hd_norm.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  have hJv : NormedSpace.fromTangentSpace z (ofComplexManifold ℂ ℂ z v) =
      Complex.I * NormedSpace.fromTangentSpace z v :=
    (NormedSpace.fromTangentSpace_apply z _).trans
      ((ofComplexManifold_apply (E := ℂ) (M := ℂ) z v).trans
        (congrArg (Complex.I * ·) (NormedSpace.fromTangentSpace_apply z v).symm))
  rw [realHalfDC_apply, hmv, hJv, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- On `ℂ`, `dd^c_ℝ(|z|²) = 2 dx ∧ dy`. -/
theorem realIDelDelBar_complexPlaneNormSq :
    realIDelDelBar ℂ complexPlaneNormSq = (2 : ℝ) • complexPlaneKahlerForm := by
  ext z v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, coe_realIDelDelBar]
  conv_rhs => rw [← SmoothBundleForm.eval₂_apply, complexPlaneKahlerForm_eval₂]
  let u₀ : ℂ := NormedSpace.fromTangentSpace z (v 0)
  let v₀ : ℂ := NormedSpace.fromTangentSpace z (v 1)
  let X : Π y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y := fun _ ↦ u₀
  let Y : Π y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y := fun _ ↦ v₀
  have hX : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (T% X) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hY : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (T% Y) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hXx : X z = v 0 := (NormedSpace.fromTangentSpace_apply z (v 0)).symm
  have hYx : Y z = v 1 := (NormedSpace.fromTangentSpace_apply z (v 1)).symm
  have hbrack : mlieBracket 𝓘(ℝ, ℂ) X Y z = 0 := VectorField.mlieBracket_const_model_space u₀ v₀ z
  rw [← hXx, ← hYx,
    SmoothForm.mextDeriv_apply_one (hX.mdifferentiable (by simp) z)
      (hY.mdifferentiable (by simp) z),
    hbrack, ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 1) rfl, sub_zero]
  have hfX : (fun y ↦ (realHalfDC ℂ complexPlaneNormSq).1 y ![X y]) =
      fun y ↦ y.re * u₀.im - y.im * u₀.re := funext fun y ↦ by
    rw [realHalfDC_complexPlaneNormSq]; rfl
  have hfY : (fun y ↦ (realHalfDC ℂ complexPlaneNormSq).1 y ![Y y]) =
      fun y ↦ y.re * v₀.im - y.im * v₀.re := funext fun y ↦ by
    rw [realHalfDC_complexPlaneNormSq]; rfl
  have hlin (c : ℂ) : HasFDerivAt (fun y : ℂ ↦ y.re * c.im - y.im * c.re)
      (c.im • Complex.reCLM - c.re • Complex.imCLM) z := by
    have h1 : HasFDerivAt (fun y : ℂ ↦ c.im * y.re) (c.im • Complex.reCLM) z :=
      Complex.reCLM.hasFDerivAt.const_smul c.im
    have h2 : HasFDerivAt (fun y : ℂ ↦ c.re * y.im) (c.re • Complex.imCLM) z :=
      Complex.imCLM.hasFDerivAt.const_smul c.re
    convert h1.sub h2 using 1; ext y; simp [mul_comm]
  rw [hfX, hfY, mvfderiv_eq_fderiv, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, (hlin u₀).fderiv, (hlin v₀).fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
  change (v₀.im * u₀.re - v₀.re * u₀.im) - (u₀.im * v₀.re - u₀.re * v₀.im) =
    2 * (u₀.re * v₀.im - u₀.im * v₀.re)
  ring

private lemma firstChernForm_congr
    {h₀ h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (Bundle.Trivial ℂ ℂ)} (hh : h₀ = h₁)
    (hI₀ : ∀ x (u w : Bundle.Trivial ℂ ℂ x),
      h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (hI₁ : ∀ x (u w : Bundle.Trivial ℂ ℂ x),
      h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w) :
    firstChernForm ℂ ℂ (Bundle.Trivial ℂ ℂ) h₀ hI₀ =
      firstChernForm ℂ ℂ (Bundle.Trivial ℂ ℂ) h₁ hI₁ := by
  subst hh; rfl

/-- Comparison derivation of `firstChernForm` of `gaussianTrivialLineBundleMetric` via
conformal rescaling from `flatTrivialLineBundleMetric` (`c₁(V, e^{-|z|²} h₀) = π⁻¹ dx ∧ dy`). -/
theorem firstChernForm_gaussianTrivialLineBundleMetric_via_conformal :
    firstChernForm ℂ ℂ (Bundle.Trivial ℂ ℂ) gaussianTrivialLineBundleMetric
        gaussianTrivialLineBundleMetric_I_invariant =
      Real.pi⁻¹ • complexPlaneKahlerForm := by
  have heq : gaussianTrivialLineBundleMetric =
      conformalRescaleHermitianMetric flatTrivialLineBundleMetric complexPlaneNormSq := by
    ext z u v
    simp only [gaussianTrivialLineBundleMetric_inner, conformalRescaleHermitianMetric,
      ContMDiffRiemannianMetric.rescale_inner, flatTrivialLineBundleMetric, gaussianWeight_apply,
      complexPlaneNormSq_apply]
    rw [innerSL_apply_apply]
  have hsub := firstChernForm_congr heq.symm
    (conformalRescaleHermitianMetric_I_invariant flatTrivialLineBundleMetric
      flatTrivialLineBundleMetric_I_invariant complexPlaneNormSq)
    gaussianTrivialLineBundleMetric_I_invariant
  have hdiff := firstChernForm_conformalRescale_sub flatTrivialLineBundleMetric
    flatTrivialLineBundleMetric_I_invariant complexPlaneNormSq
  rw [hsub, firstChernForm_flatTrivialLineBundleMetric, sub_zero, Module.finrank_self,
    Nat.cast_one, realIDelDelBar_complexPlaneNormSq, smul_smul] at hdiff
  rw [hdiff]; congr 1; field_simp [Real.pi_ne_zero]

end FlatVsGaussian

end ConformalAndGaussianExamples

end PaperLib.HermitianManifold
