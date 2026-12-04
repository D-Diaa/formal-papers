/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Real.DiniDeriv
public import PaperLib.Geometry.BrakkeFlow.SphereEntropy
public import PaperLib.Geometry.GeometricFlow.MeanCurvatureFlows
public import PaperLib.Geometry.GeometricFlowsMinMax.HawkingMass
public import PaperLib.Geometry.GeometricFlow.WeakIMCF
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.MeasureTheory.Geometric.VarifoldExcess
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

/-!
# Huisken Gaussian Area, Brakke Flows, Level-Set MCF, and Inverse Mean Curvature Flow

Weak geometric curvature flows and monotonicity formulas under standard Lean axioms:

1. **Huisken's backward heat kernel and Gaussian area**: `CurvatureFlows.huiskenBackwardKernel`,
   `CurvatureFlows.huiskenGaussianArea`, parabolic dilation invariance, exact equivalence with
   `MeasureTheory.gaussianAreaFunctional` / `MeasureTheory.gaussianAreaENNReal`, and
   Colding–Minicozzi entropy monotonicity from Huisken monotonicity.
2. **Weak Brakke flow and level-set MCF**: `CurvatureFlows.IsC2NonnegCompactlySupportedOn`,
   `CurvatureFlows.IsBrakkeFlowOn`, static stationary varifolds, time translation, test-function
   mass monotonicity, `CurvatureFlows.euclideanDivergence`, `CurvatureFlows.IsLevelSetMCFAt`, and
   `CurvatureFlows.IsLevelSetMCFOn`.
3. **Smooth and weak inverse mean curvature flow (IMCF) and witnesses**:
   `CurvatureFlows.IsSmoothIMCFFlowOn`, `CurvatureFlows.imcf_area_growth_eq`,
   `CurvatureFlows.imcf_hawkingMass_monotoneOn`, flat-plane Brakke flow witness, shrinking-sphere
   level-set MCF witness, expanding round sphere IMCF witness, and exact frontier/area bridge to
   `TauCeti.Manifold.euclideanExpandingIMCF`.

## Main declarations

* `CurvatureFlows.huiskenBackwardKernel`, `CurvatureFlows.huiskenBackwardKernel_parabolicDil`,
  `CurvatureFlows.huiskenGaussianArea`,
  `CurvatureFlows.huiskenGaussianArea_eq_gaussianAreaFunctional`,
  `CurvatureFlows.ofReal_huiskenGaussianArea_eq_gaussianAreaENNReal`,
  `CurvatureFlows.ofReal_huiskenGaussianArea_le_coldingMinicozziEntropy`,
  `CurvatureFlows.antitoneOn_coldingMinicozziEntropy_of_huisken_monotone`.
* `CurvatureFlows.IsC2NonnegCompactlySupportedOn`, `CurvatureFlows.IsBrakkeFlowOn`,
  `CurvatureFlows.isBrakkeFlowOn_const_of_isStationaryVarifoldOn`,
  `CurvatureFlows.IsBrakkeFlowOn.timeTranslate`,
  `CurvatureFlows.IsBrakkeFlowOn.antitoneOn_integral_of_nonpos`,
  `CurvatureFlows.isBrakkeFlowOn_flatPlaneVarifold`.
* `CurvatureFlows.euclideanDivergence`, `CurvatureFlows.IsLevelSetMCFAt`,
  `CurvatureFlows.IsLevelSetMCFOn`, `CurvatureFlows.isLevelSetMCFOn_norm_sq_add`.
* `CurvatureFlows.IsSmoothIMCFFlowOn`, `CurvatureFlows.imcf_area_growth_eq`,
  `CurvatureFlows.imcf_hawkingMass_monotoneOn`, `CurvatureFlows.isSmoothIMCFFlowOn_expandingSphere`,
  `CurvatureFlows.expandingSphere_imcf_weak_bridge`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function MeasureTheory Metric Module Set
  TauCeti TauCeti.Manifold
open PaperLib.Geometry.Riemannian
open PaperLib.Geometry.GeometricFlow
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace PaperLib.CurvatureFlows

private lemma starProjection_orth_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K₁ K₂ : Submodule ℝ E} (h : K₁ = K₂) (v : E) :
    K₁ᗮ.starProjection v = K₂ᗮ.starProjection v := by subst h; rfl

private lemma injective_mfderiv_of_inner {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    {f : M₁ → M₂} {x : M₁}
    (hi : ∀ u v : TangentSpace I₁ x,
      inner ℝ (mfderiv I₁ I₂ f x u) (mfderiv I₁ I₂ f x v) = inner ℝ u v) :
    Function.Injective (mfderiv I₁ I₂ f x) := fun u v huv ↦ by
  have h0 : inner ℝ (u - v) (u - v) = 0 := by rw [← hi, map_sub, huv, sub_self, inner_zero_left]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

private lemma injective_mfderiv_iff_mvfderiv {E_N H_N N E : Type*}
    [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [TopologicalSpace H_N]
    {I_N : ModelWithCorners ℝ E_N H_N} [TopologicalSpace N] [ChartedSpace H_N N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : N → E} {x : N} :
    Function.Injective (mfderiv I_N 𝓘(ℝ, E) f x) ↔ Function.Injective (mvfderiv I_N f x) :=
  ⟨fun h ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).injective.comp h,
    fun h _ _ huv ↦ h (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)) huv)⟩

private lemma mvfderiv_smul_add {E_N H_N N E : Type*}
    [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [TopologicalSpace H_N]
    {I_N : ModelWithCorners ℝ E_N H_N} [TopologicalSpace N] [ChartedSpace H_N N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : N → E} {x : N}
    (hf : MDifferentiableAt I_N 𝓘(ℝ, E) f x) (c : ℝ) (b : E) :
    mvfderiv I_N (fun y ↦ c • f y + b) x = c • mvfderiv I_N f x := by
  have haff : HasFDerivAt (fun z : E ↦ c • z + b) (c • ContinuousLinearMap.id ℝ E) (f x) :=
    ((hasFDerivAt_id (f x)).const_smul c).add_const b
  ext v; exact DFunLike.congr_fun (haff.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv v

private lemma injective_mvfderiv_smul_add {E_N H_N N E : Type*}
    [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [TopologicalSpace H_N]
    {I_N : ModelWithCorners ℝ E_N H_N} [TopologicalSpace N] [ChartedSpace H_N N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : N → E} {x : N}
    (hf : MDifferentiableAt I_N 𝓘(ℝ, E) f x) (hinj : Function.Injective (mvfderiv I_N f x))
    {c : ℝ} (hc : c ≠ 0) (b : E) :
    Function.Injective (mvfderiv I_N (fun y ↦ c • f y + b) x) := fun u v huv ↦ by
  rw [mvfderiv_smul_add hf c b] at huv; exact hinj (smul_right_injective E hc huv)

private lemma range_mvfderiv_smul_add {E_N H_N N E : Type*}
    [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [TopologicalSpace H_N]
    {I_N : ModelWithCorners ℝ E_N H_N} [TopologicalSpace N] [ChartedSpace H_N N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : N → E} {x : N}
    (hf : MDifferentiableAt I_N 𝓘(ℝ, E) f x) {c : ℝ} (hc : c ≠ 0) (b : E) :
    LinearMap.range (mvfderiv I_N (fun y ↦ c • f y + b) x).toLinearMap =
      LinearMap.range (mvfderiv I_N f x).toLinearMap := by
  ext w
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, mvfderiv_smul_add hf c b, smul_apply]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨c • u, by rw [map_smul, hu]⟩,
    fun ⟨u, hu⟩ ↦ ⟨c⁻¹ • u, by rw [map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hu]⟩⟩

/-! ### 1. Huisken Backward Heat Kernel and Gaussian Area -/

section HuiskenBrakkeLevelSet

variable {E : Type*} [NormedAddCommGroup E]

/-- **Huisken's `k`-dimensional backward heat kernel** centered at `(x₀, t₀)`. -/
def huiskenBackwardKernel (k : ℕ) (x₀ : E) (t₀ t : ℝ) (x : E) : ℝ :=
  (4 * Real.pi * (t₀ - t)) ^ (-(k : ℝ) / 2) * Real.exp (-‖x - x₀‖ ^ 2 / (4 * (t₀ - t)))

theorem huiskenBackwardKernel_def (k : ℕ) (x₀ : E) (t₀ t : ℝ) :
    huiskenBackwardKernel k x₀ t₀ t =
      fun x ↦ (4 * Real.pi * (t₀ - t)) ^ (-(k : ℝ) / 2) *
        Real.exp (-‖x - x₀‖ ^ 2 / (4 * (t₀ - t))) := by rfl

@[simp, grind =]
theorem huiskenBackwardKernel_apply (k : ℕ) (x₀ : E) (t₀ t : ℝ) (x : E) :
    huiskenBackwardKernel k x₀ t₀ t x =
      (4 * Real.pi * (t₀ - t)) ^ (-(k : ℝ) / 2) *
        Real.exp (-‖x - x₀‖ ^ 2 / (4 * (t₀ - t))) := by rfl

/-- Exact bridge between `huiskenBackwardKernel` and `MeasureTheory.gaussianVarifoldWeight`. -/
theorem huiskenBackwardKernel_eq_mul_gaussianVarifoldWeight (k : ℕ) (x₀ : E) (t₀ t : ℝ) (x : E) :
    huiskenBackwardKernel k x₀ t₀ t x =
      (4 * Real.pi * (t₀ - t)) ^ (-(k : ℝ) / 2) * gaussianVarifoldWeight x₀ (t₀ - t) x := by rfl

/-- Positivity of `huiskenBackwardKernel` for `t < t₀`. -/
theorem huiskenBackwardKernel_pos (k : ℕ) (x₀ : E) {t₀ t : ℝ} (ht : t < t₀) (x : E) :
    0 < huiskenBackwardKernel k x₀ t₀ t x := by
  have hdt : 0 < t₀ - t := sub_pos.mpr ht
  rw [huiskenBackwardKernel_apply]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- **Parabolic scaling invariance of `huiskenBackwardKernel`**. -/
theorem huiskenBackwardKernel_parabolicDil [NormedSpace ℝ E] (k : ℕ) (x₀ : E) {t₀ t lam : ℝ}
    (ht : t < t₀) (hlam : 0 < lam) (x : E) :
    lam ^ k * huiskenBackwardKernel k (lam • x₀) (lam ^ 2 * t₀) (lam ^ 2 * t) (lam • x) =
      huiskenBackwardKernel k x₀ t₀ t x := by
  have hdt : 0 < t₀ - t := sub_pos.mpr ht
  have h4pi : 0 < 4 * Real.pi * (t₀ - t) := by positivity
  rw [huiskenBackwardKernel_apply, huiskenBackwardKernel_apply]
  have hexp : -‖lam • x - lam • x₀‖ ^ 2 / (4 * (lam ^ 2 * t₀ - lam ^ 2 * t)) =
      -‖x - x₀‖ ^ 2 / (4 * (t₀ - t)) := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hlam, mul_pow,
      show lam ^ 2 * t₀ - lam ^ 2 * t = lam ^ 2 * (t₀ - t) by ring]
    have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'; field_simp
  have hpow : lam ^ k * (4 * Real.pi * (lam ^ 2 * t₀ - lam ^ 2 * t)) ^ (-(k : ℝ) / 2) =
      (4 * Real.pi * (t₀ - t)) ^ (-(k : ℝ) / 2) := by
    have hfac : 4 * Real.pi * (lam ^ 2 * t₀ - lam ^ 2 * t) =
        lam ^ 2 * (4 * Real.pi * (t₀ - t)) := by ring
    rw [hfac, Real.mul_rpow (sq_nonneg lam) h4pi.le, ← Real.rpow_natCast lam 2,
      ← Real.rpow_mul hlam.le, show ((2 : ℕ) : ℝ) * (-(k : ℝ) / 2) = -(k : ℝ) by norm_num; ring,
      ← mul_assoc, ← Real.rpow_natCast lam k, ← Real.rpow_add hlam, add_neg_cancel,
      Real.rpow_zero, one_mul]
  rw [hexp, ← mul_assoc, hpow]

variable [InnerProductSpace ℝ E]

/-- **Huisken's Gaussian `k`-area** of a `k`-varifold `V` against the backward heat kernel. -/
def huiskenGaussianArea [FiniteDimensional ℝ E] [MeasurableSpace E]
    (k : ℕ) (x₀ : E) (t₀ t : ℝ) (V : Measure (E × (E →L[ℝ] E))) : ℝ :=
  ∫ x, huiskenBackwardKernel k x₀ t₀ t x ∂varifoldWeight k V

theorem huiskenGaussianArea_def [FiniteDimensional ℝ E] [MeasurableSpace E]
    (k : ℕ) (x₀ : E) (t₀ t : ℝ) (V : Measure (E × (E →L[ℝ] E))) :
    huiskenGaussianArea k x₀ t₀ t V =
      ∫ x, huiskenBackwardKernel k x₀ t₀ t x ∂varifoldWeight k V := by rfl

/-- Exact equivalence of `huiskenGaussianArea` with `MeasureTheory.gaussianAreaFunctional`. -/
theorem huiskenGaussianArea_eq_gaussianAreaFunctional [FiniteDimensional ℝ E] [MeasurableSpace E]
    (k : ℕ) (x₀ : E) (t₀ t : ℝ) (V : Measure (E × (E →L[ℝ] E))) :
    huiskenGaussianArea k x₀ t₀ t V = gaussianAreaFunctional k x₀ (t₀ - t) V := by
  rw [huiskenGaussianArea_def, gaussianAreaFunctional_def, ← integral_const_mul]; rfl

/-- Exact `ENNReal` bridge between `huiskenGaussianArea` and `MeasureTheory.gaussianAreaENNReal`. -/
theorem ofReal_huiskenGaussianArea_eq_gaussianAreaENNReal [FiniteDimensional ℝ E]
    [MeasurableSpace E] (k : ℕ) (x₀ : E) {t₀ t : ℝ} (ht : t < t₀)
    {V : Measure (E × (E →L[ℝ] E))}
    (hint : Integrable (gaussianVarifoldWeight x₀ (t₀ - t)) (varifoldWeight k V)) :
    ENNReal.ofReal (huiskenGaussianArea k x₀ t₀ t V) = gaussianAreaENNReal k x₀ (t₀ - t) V := by
  rw [huiskenGaussianArea_eq_gaussianAreaFunctional,
    gaussianAreaENNReal_eq_ofReal_gaussianAreaFunctional (sub_pos.mpr ht) hint]

/-- Every Huisken Gaussian area at `t < t₀` is bounded above by Colding–Minicozzi entropy. -/
theorem ofReal_huiskenGaussianArea_le_coldingMinicozziEntropy [FiniteDimensional ℝ E]
    [MeasurableSpace E] (k : ℕ) (x₀ : E) {t₀ t : ℝ} (ht : t < t₀)
    {V : Measure (E × (E →L[ℝ] E))}
    (hint : Integrable (gaussianVarifoldWeight x₀ (t₀ - t)) (varifoldWeight k V)) :
    ENNReal.ofReal (huiskenGaussianArea k x₀ t₀ t V) ≤ coldingMinicozziEntropy k V := by
  rw [ofReal_huiskenGaussianArea_eq_gaussianAreaENNReal k x₀ ht hint]
  exact gaussianAreaENNReal_le_coldingMinicozziEntropy (sub_pos.mpr ht) V

/-- **Colding–Minicozzi entropy monotonicity from Huisken monotonicity**. -/
theorem antitoneOn_coldingMinicozziEntropy_of_huisken_monotone [FiniteDimensional ℝ E]
    [MeasurableSpace E] {k : ℕ} {s : Set ℝ} {V : ℝ → Measure (E × (E →L[ℝ] E))}
    (hmono : ∀ (x₀ : E) (t₀ : ℝ), ∀ t₁ ∈ s, ∀ t₂ ∈ s, t₁ ≤ t₂ → t₂ < t₀ →
      gaussianAreaENNReal k x₀ (t₀ - t₂) (V t₂) ≤ gaussianAreaENNReal k x₀ (t₀ - t₁) (V t₁)) :
    AntitoneOn (fun t ↦ coldingMinicozziEntropy k (V t)) s := by
  intro t₁ ht₁ t₂ ht₂ hle; dsimp only
  rw [coldingMinicozziEntropy_def, measureEntropy_def]
  refine iSup_le fun x₀ ↦ iSup_le fun σ ↦ iSup_le fun hσ ↦ ?_
  rw [← gaussianAreaENNReal_def,
    show gaussianAreaENNReal k x₀ σ (V t₂) = gaussianAreaENNReal k x₀ ((t₂ + σ) - t₂) (V t₂) by
      rw [add_sub_cancel_left]]
  exact (hmono x₀ (t₂ + σ) t₁ ht₁ t₂ ht₂ hle (lt_add_of_pos_right t₂ hσ)).trans
    (gaussianAreaENNReal_le_coldingMinicozziEntropy (by linarith) (V t₁))

/-! ### 2. Weak Brakke Flow and Level-Set MCF -/

/-- A nonnegative `C^2` scalar test function compactly supported inside an open set `Ω ⊆ E`. -/
def IsC2NonnegCompactlySupportedOn (Ω : Set E) (φ : E → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ (∀ x : E, 0 ≤ φ x) ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

@[grind =]
theorem isC2NonnegCompactlySupportedOn_iff {Ω : Set E} {φ : E → ℝ} :
    IsC2NonnegCompactlySupportedOn Ω φ ↔
      ContDiff ℝ 2 φ ∧ (∀ x : E, 0 ≤ φ x) ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω := Iff.rfl

/-- **Weak Brakke flow** of `k`-varifolds on `Ω ⊆ E` and `s ⊆ ℝ` satisfying Brakke's upper right
Dini-derivative inequality `D̄_t ∫ φ d‖V_t‖ ≤ ∫ (-φ |H_t|² + ⟨∇φ, H_t⟩) d‖V_t‖`, with explicit
`‖V_t‖`-integrability of the Brakke right-hand side integrand. -/
def IsBrakkeFlowOn [FiniteDimensional ℝ E] [MeasurableSpace E] (k : ℕ) (Ω : Set E)
    (V : ℝ → Measure (E × (E →L[ℝ] E))) (H : ℝ → E → E) (s : Set ℝ) : Prop :=
  (∀ t ∈ s, IsVarifoldOn k Ω (V t)) ∧
    (∀ t ∈ s, HasGeneralizedMeanCurvatureOn k Ω (V t) (H t)) ∧
    ∀ t ∈ s, ∀ φ : E → ℝ, IsC2NonnegCompactlySupportedOn Ω φ →
      Integrable (fun x ↦ -φ x * ‖H t x‖ ^ 2 + inner ℝ (gradient φ x) (H t x))
        (varifoldWeight k (V t)) ∧
      Real.upperRightDini (fun τ ↦ ∫ x, φ x ∂varifoldWeight k (V τ)) t ≤
        ((∫ x, (-φ x * ‖H t x‖ ^ 2 + inner ℝ (gradient φ x) (H t x))
          ∂varifoldWeight k (V t) : ℝ) : EReal)

@[grind =]
theorem isBrakkeFlowOn_iff [FiniteDimensional ℝ E] [MeasurableSpace E] {k : ℕ} {Ω : Set E}
    {V : ℝ → Measure (E × (E →L[ℝ] E))} {H : ℝ → E → E} {s : Set ℝ} :
    IsBrakkeFlowOn k Ω V H s ↔
      (∀ t ∈ s, IsVarifoldOn k Ω (V t)) ∧
        (∀ t ∈ s, HasGeneralizedMeanCurvatureOn k Ω (V t) (H t)) ∧
        ∀ t ∈ s, ∀ φ : E → ℝ, IsC2NonnegCompactlySupportedOn Ω φ →
          Integrable (fun x ↦ -φ x * ‖H t x‖ ^ 2 + inner ℝ (gradient φ x) (H t x))
            (varifoldWeight k (V t)) ∧
          Real.upperRightDini (fun τ ↦ ∫ x, φ x ∂varifoldWeight k (V τ)) t ≤
            ((∫ x, (-φ x * ‖H t x‖ ^ 2 + inner ℝ (gradient φ x) (H t x))
              ∂varifoldWeight k (V t) : ℝ) : EReal) := Iff.rfl

/-- Restricting the time domain preserves `IsBrakkeFlowOn`. -/
theorem IsBrakkeFlowOn.mono [FiniteDimensional ℝ E] [MeasurableSpace E] {k : ℕ} {Ω : Set E}
    {V : ℝ → Measure (E × (E →L[ℝ] E))} {H : ℝ → E → E} {s s' : Set ℝ}
    (hV : IsBrakkeFlowOn k Ω V H s) (hsub : s' ⊆ s) : IsBrakkeFlowOn k Ω V H s' :=
  ⟨fun t ht ↦ hV.1 t (hsub ht), fun t ht ↦ hV.2.1 t (hsub ht), fun t ht ↦ hV.2.2 t (hsub ht)⟩

/-- **Static stationary varifolds are constant Brakke flows** with `H = 0`. -/
theorem isBrakkeFlowOn_const_of_isStationaryVarifoldOn [FiniteDimensional ℝ E] [MeasurableSpace E]
    {k : ℕ} {Ω : Set E} {V₀ : Measure (E × (E →L[ℝ] E))}
    (hV₀ : IsStationaryVarifoldOn k Ω V₀) (s : Set ℝ) :
    IsBrakkeFlowOn k Ω (fun _ ↦ V₀) (fun _ _ ↦ 0) s :=
  ⟨fun _ _ ↦ (isStationaryVarifoldOn_iff.mp hV₀).1,
    fun _ _ ↦ hasGeneralizedMeanCurvatureOn_zero_iff.mpr hV₀,
    fun t _ _ _ ↦ by
      refine ⟨by simp, ?_⟩
      simp only [norm_zero, zero_pow two_ne_zero, mul_zero, inner_zero_right, add_zero,
        integral_zero, EReal.coe_zero]
      rw [Real.upperRightDini_const]⟩

/-- **Time translation invariance of Brakke flows.** -/
theorem IsBrakkeFlowOn.timeTranslate [FiniteDimensional ℝ E] [MeasurableSpace E] {k : ℕ}
    {Ω : Set E} {V : ℝ → Measure (E × (E →L[ℝ] E))} {H : ℝ → E → E} {s : Set ℝ}
    (hV : IsBrakkeFlowOn k Ω V H s) (t₀ : ℝ) :
    IsBrakkeFlowOn k Ω (fun t ↦ V (t + t₀)) (fun t ↦ H (t + t₀)) ((· + t₀) ⁻¹' s) :=
  ⟨fun t ht ↦ hV.1 (t + t₀) ht, fun t ht ↦ hV.2.1 (t + t₀) ht, fun t ht φ hφ ↦ by
    refine ⟨(hV.2.2 (t + t₀) ht φ hφ).1, ?_⟩
    let g : ℝ → ℝ := fun τ ↦ ∫ x, φ x ∂varifoldWeight k (V τ)
    have hshift : Real.upperRightDini (fun τ ↦ g (τ + t₀)) t = Real.upperRightDini g (t + t₀) := by
      rw [Real.upperRightDini_def, Real.upperRightDini_def]
      have hmap : Filter.map (· + t₀) (𝓝[>] t) = 𝓝[>] (t + t₀) := by simp [add_comm]
      have hfun : (fun y ↦ ((slope (fun τ ↦ g (τ + t₀)) t y : ℝ) : EReal)) =
          (fun z ↦ ((slope g (t + t₀) z : ℝ) : EReal)) ∘ (· + t₀) := funext fun y ↦ by
        simp only [Function.comp_apply, slope_def_field]; congr 2; ring
      rw [hfun, Filter.limsup_comp, hmap]
    exact hshift.le.trans (hV.2.2 (t + t₀) ht φ hφ).2⟩

/-- **Mass monotonicity along a Brakke flow for test functions with nonpositive RHS.** -/
theorem IsBrakkeFlowOn.antitoneOn_integral_of_nonpos [FiniteDimensional ℝ E] [MeasurableSpace E]
    {k : ℕ} {Ω : Set E} {V : ℝ → Measure (E × (E →L[ℝ] E))} {H : ℝ → E → E} {s : Set ℝ}
    (hV : IsBrakkeFlowOn k Ω V H s) (hs : Convex ℝ s) {φ : E → ℝ}
    (hφ : IsC2NonnegCompactlySupportedOn Ω φ)
    (hcont : ContinuousOn (fun τ ↦ ∫ x, φ x ∂varifoldWeight k (V τ)) s)
    (hnonpos : ∀ t ∈ s,
      ∫ x, (-φ x * ‖H t x‖ ^ 2 + inner ℝ (gradient φ x) (H t x)) ∂varifoldWeight k (V t) ≤ 0) :
    AntitoneOn (fun τ ↦ ∫ x, φ x ∂varifoldWeight k (V τ)) s := by
  refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable hs hcont Set.countable_empty
    fun t ht ↦ ?_
  have h3 : ((∫ x, (-φ x * ‖H t x‖ ^ 2 + inner ℝ (gradient φ x) (H t x))
      ∂varifoldWeight k (V t) : ℝ) : EReal) ≤ 0 := by exact_mod_cast hnonpos t ht.1
  exact (Real.lowerRightDini_le_upperRightDini _ t).trans ((hV.2.2 t ht.1 φ hφ).2.trans h3)

/-- **Flat `k`-plane varifold is a constant Brakke flow on all of `E` and `ℝ`.** -/
theorem isBrakkeFlowOn_flatPlaneVarifold [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (W : Submodule ℝ E) (hW : finrank ℝ W = k) :
    IsBrakkeFlowOn k Set.univ (fun _ ↦ flatPlaneVarifold k W) (fun _ _ ↦ 0) Set.univ :=
  isBrakkeFlowOn_const_of_isStationaryVarifoldOn
    (isStationaryVarifoldOn_flatPlaneVarifold W hW) Set.univ

/-- Coordinate-free Euclidean divergence `div X(x) = tr(DX(x))`. -/
def euclideanDivergence [FiniteDimensional ℝ E] (X : E → E) (x : E) : ℝ :=
  tangentialDivergence (ContinuousLinearMap.id ℝ E) X x

theorem euclideanDivergence_def [FiniteDimensional ℝ E] (X : E → E) :
    euclideanDivergence X = fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap := by
  funext x; rw [euclideanDivergence, tangentialDivergence_def, ContinuousLinearMap.id_comp]

@[simp, grind =]
theorem euclideanDivergence_apply [FiniteDimensional ℝ E] (X : E → E) (x : E) :
    euclideanDivergence X x = LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap := by
  rw [euclideanDivergence, tangentialDivergence_def, ContinuousLinearMap.id_comp]

theorem euclideanDivergence_eq_tangentialDivergence [FiniteDimensional ℝ E] (X : E → E) (x : E) :
    euclideanDivergence X x = tangentialDivergence (ContinuousLinearMap.id ℝ E) X x := by rfl

/-- **Pointwise smooth level-set MCF equation**: `∇u ≠ 0`, the unit normal field `∇u / |∇u|` is
Fréchet differentiable at `x`, and `∂_t u = |∇u| div(∇u / |∇u|)`. -/
def IsLevelSetMCFAt [FiniteDimensional ℝ E] (u : ℝ → E → ℝ) (t : ℝ) (x : E) : Prop :=
  gradient (u t) x ≠ 0 ∧
    DifferentiableAt ℝ (fun y ↦ ‖gradient (u t) y‖⁻¹ • gradient (u t) y) x ∧
    HasDerivAt (fun τ ↦ u τ x)
      (‖gradient (u t) x‖ *
        euclideanDivergence (fun y ↦ ‖gradient (u t) y‖⁻¹ • gradient (u t) y) x) t

@[grind =]
theorem isLevelSetMCFAt_iff [FiniteDimensional ℝ E] {u : ℝ → E → ℝ} {t : ℝ} {x : E} :
    IsLevelSetMCFAt u t x ↔
      gradient (u t) x ≠ 0 ∧
        DifferentiableAt ℝ (fun y ↦ ‖gradient (u t) y‖⁻¹ • gradient (u t) y) x ∧
        HasDerivAt (fun τ ↦ u τ x)
          (‖gradient (u t) x‖ *
            euclideanDivergence (fun y ↦ ‖gradient (u t) y‖⁻¹ • gradient (u t) y) x) t := Iff.rfl

/-- **Level-set MCF on `s × Ω`**: `IsLevelSetMCFAt u t x` for all `t ∈ s`, `x ∈ Ω`. -/
def IsLevelSetMCFOn [FiniteDimensional ℝ E] (u : ℝ → E → ℝ) (s : Set ℝ) (Ω : Set E) : Prop :=
  ∀ t ∈ s, ∀ x ∈ Ω, IsLevelSetMCFAt u t x

@[grind =]
theorem isLevelSetMCFOn_iff [FiniteDimensional ℝ E] {u : ℝ → E → ℝ} {s : Set ℝ} {Ω : Set E} :
    IsLevelSetMCFOn u s Ω ↔ ∀ t ∈ s, ∀ x ∈ Ω, IsLevelSetMCFAt u t x := Iff.rfl

theorem IsLevelSetMCFOn.mono [FiniteDimensional ℝ E] {u : ℝ → E → ℝ} {s s' : Set ℝ} {Ω Ω' : Set E}
    (hu : IsLevelSetMCFOn u s Ω) (hs : s' ⊆ s) (hΩ : Ω' ⊆ Ω) :
    IsLevelSetMCFOn u s' Ω' := fun t ht x hx ↦ hu t (hs ht) x (hΩ hx)

/-- **Shrinking-sphere level-set MCF witness**: `u(t, x) = ‖x‖² + 2 (dim E - 1) t` on
`ℝ × (E \ {0})`. -/
theorem isLevelSetMCFOn_norm_sq_add [FiniteDimensional ℝ E] :
    IsLevelSetMCFOn (fun (t : ℝ) (x : E) ↦ ‖x‖ ^ 2 + 2 * ((finrank ℝ E : ℝ) - 1) * t)
      Set.univ {x : E | x ≠ 0} := by
  intro t _ x hx
  have hgrad_all (y : E) :
      gradient (fun z : E ↦ ‖z‖ ^ 2 + 2 * ((finrank ℝ E : ℝ) - 1) * t) y = (2 : ℝ) • y := by
    have hfd : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2 + 2 * ((finrank ℝ E : ℝ) - 1) * t)
        ((InnerProductSpace.toDual ℝ E) ((2 : ℝ) • y)) y :=
      (((hasFDerivAt_id y).norm_sq).add_const (2 * ((finrank ℝ E : ℝ) - 1) * t)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    simpa using hfd.hasGradientAt.gradient
  rw [isLevelSetMCFAt_iff, hgrad_all x]
  refine ⟨smul_ne_zero two_ne_zero hx, ?_⟩
  have hnorm_x : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hunit_eq : (fun y : E ↦
      ‖gradient (fun z : E ↦ ‖z‖ ^ 2 + 2 * ((finrank ℝ E : ℝ) - 1) * t) y‖⁻¹ •
        gradient (fun z : E ↦ ‖z‖ ^ 2 + 2 * ((finrank ℝ E : ℝ) - 1) * t) y) =
      fun y : E ↦ ‖y‖⁻¹ • y := by
    ext y; rw [hgrad_all y, norm_smul, Real.norm_ofNat, smul_smul]
    by_cases hy : y = 0
    · simp [hy]
    · congr 1; field_simp
  rw [hunit_eq]
  have hfderiv_unit : HasFDerivAt (fun y : E ↦ ‖y‖⁻¹ • y)
      (‖x‖⁻¹ • ContinuousLinearMap.id ℝ E - ((‖x‖ ^ 3)⁻¹ • (innerSL ℝ x)).smulRight x) x := by
    have hnsq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
      ((hasFDerivAt_id x).norm_sq).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp [nsmul_eq_mul])
    have hn : HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
      convert (Real.hasDerivAt_sqrt (sq_pos_of_pos hnorm_x).ne').comp_hasFDerivAt x hnsq using 1
      · ext y; exact (Real.sqrt_sq (norm_nonneg y)).symm
      · ext v; simp [Real.sqrt_sq hnorm_x.le]; field_simp
    have hinv : HasFDerivAt (fun y : E ↦ ‖y‖⁻¹) (-(‖x‖ ^ 2)⁻¹ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
      (hasDerivAt_inv hnorm_x.ne').comp_hasFDerivAt x hn
    refine (hinv.smul (hasFDerivAt_id x)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, id_eq]
    rw [sub_eq_add_neg, ← neg_smul]; congr 1; ring_nf
  refine ⟨hfderiv_unit.differentiableAt, ?_⟩
  have hdiv : euclideanDivergence (fun y : E ↦ ‖y‖⁻¹ • y) x = ((finrank ℝ E : ℝ) - 1) / ‖x‖ := by
    rw [euclideanDivergence_apply, hfderiv_unit.fderiv]
    have hlin : (‖x‖⁻¹ • ContinuousLinearMap.id ℝ E -
        ((‖x‖ ^ 3)⁻¹ • innerSL ℝ x).smulRight x).toLinearMap =
        ‖x‖⁻¹ • LinearMap.id - (‖x‖ ^ 3)⁻¹ • ((innerSL ℝ x).toLinearMap.smulRight x) := by
      ext v; simp [smul_smul]
    rw [hlin, map_sub, map_smul, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight]
    change ‖x‖⁻¹ * (finrank ℝ E : ℝ) - (‖x‖ ^ 3)⁻¹ * inner ℝ x x = _
    rw [real_inner_self_eq_norm_sq]; field_simp
  rw [hdiv, norm_smul, Real.norm_ofNat,
    show 2 * ‖x‖ * (((finrank ℝ E : ℝ) - 1) / ‖x‖) = 2 * ((finrank ℝ E : ℝ) - 1) by field_simp]
  exact (((hasDerivAt_id t).const_mul (2 * ((finrank ℝ E : ℝ) - 1))).const_add
    (‖x‖ ^ 2)).congr_deriv (mul_one _)

end HuiskenBrakkeLevelSet

/-! ### 3. Smooth and Weak Inverse Mean Curvature Flow (IMCF) -/

section InverseMeanCurvatureFlow

variable {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Smooth inverse mean curvature flow (IMCF)** on `s ⊆ ℝ`: `H_{F(t)} ≠ 0` and
`∂_t F(t, x) = -(‖H_{F(t)}(x)‖²)⁻¹ • H_{F(t)}(x)` (equivalently `(1 / H) ν`). -/
def IsSmoothIMCFFlowOn (F : ℝ → N → E) (s : Set ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ).prod I_N) 𝓘(ℝ, E) ∞ (Function.uncurry F) (s ×ˢ Set.univ) ∧
    (∀ t ∈ s, ∀ x : N, Function.Injective (mvfderiv I_N (F t) x)) ∧
    (∀ t ∈ s, ∀ x : N, euclideanMeanCurvature I_N (F t) x ≠ 0) ∧
    ∀ t ∈ s, ∀ x : N,
      HasDerivAt (fun τ ↦ F τ x)
        (-(‖euclideanMeanCurvature I_N (F t) x‖ ^ 2)⁻¹ •
          euclideanMeanCurvature I_N (F t) x) t

variable {I_N}

@[grind =]
theorem isSmoothIMCFFlowOn_iff {F : ℝ → N → E} {s : Set ℝ} :
    IsSmoothIMCFFlowOn I_N F s ↔
      ContMDiffOn (𝓘(ℝ).prod I_N) 𝓘(ℝ, E) ∞ (Function.uncurry F) (s ×ˢ Set.univ) ∧
        (∀ t ∈ s, ∀ x : N, Function.Injective (mvfderiv I_N (F t) x)) ∧
        (∀ t ∈ s, ∀ x : N, euclideanMeanCurvature I_N (F t) x ≠ 0) ∧
        ∀ t ∈ s, ∀ x : N,
          HasDerivAt (fun τ ↦ F τ x)
            (-(‖euclideanMeanCurvature I_N (F t) x‖ ^ 2)⁻¹ •
              euclideanMeanCurvature I_N (F t) x) t := Iff.rfl

/-- Restricting the time domain preserves `IsSmoothIMCFFlowOn`. -/
theorem IsSmoothIMCFFlowOn.mono {F : ℝ → N → E} {s s' : Set ℝ}
    (hF : IsSmoothIMCFFlowOn I_N F s) (hsub : s' ⊆ s) : IsSmoothIMCFFlowOn I_N F s' :=
  ⟨hF.1.mono (Set.prod_mono hsub Subset.rfl), fun t ht ↦ hF.2.1 t (hsub ht),
    fun t ht ↦ hF.2.2.1 t (hsub ht), fun t ht ↦ hF.2.2.2 t (hsub ht)⟩

/-- **Exponential area growth bridge for IMCF**, bridging to `TauCeti.imcf_area_eq_mul_exp`. -/
theorem imcf_area_growth_eq {A : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA_cont : ContinuousOn A (Set.Icc a b))
    (hA_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt A (A t) t) :
    ∀ t ∈ Set.Icc a b, A t = A a * Real.exp (t - a) :=
  TauCeti.imcf_area_eq_mul_exp hab hA_cont hA_deriv

/-- **Geroch / Hawking mass monotonicity bridge for IMCF**, bridging to
`TauCeti.monotoneOn_hawkingMassFormula_of_imcf`. -/
theorem imcf_hawkingMass_monotoneOn {A I_curv : ℝ → ℝ} {a b : ℝ}
    (hA_pos : ∀ t ∈ Set.Icc a b, 0 < A t) (hA_cont : ContinuousOn A (Set.Icc a b))
    (hI_cont : ContinuousOn I_curv (Set.Icc a b))
    (hA_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt A (A t) t)
    (hgeroch : ∀ t ∈ Set.Ioo a b,
      ∃ I', HasDerivAt I_curv I' t ∧ I' ≤ 8 * Real.pi - 1 / 2 * I_curv t) :
    MonotoneOn (fun t ↦ TauCeti.hawkingMassFormula (A t) (I_curv t)) (Set.Icc a b) :=
  TauCeti.monotoneOn_hawkingMassFormula_of_imcf hA_pos hA_cont hI_cont hA_deriv hgeroch

private lemma isIsometricImmersion_sphere_coe {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [Fact (finrank ℝ F = n + 1)] :
    IsIsometricImmersion (𝓡 n) 𝓘(ℝ, F) ∞ ((↑) : Metric.sphere (0 : F) 1 → F) :=
  (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).mpr
    ⟨contMDiff_coe_sphere, fun q v w ↦ (inner_tangentSpace_sphere (E := F) (n := n) q v w).symm⟩

private lemma injective_mvfderiv_sphere_smul {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [Fact (finrank ℝ F = n + 1)] {r : ℝ} (hr : r ≠ 0) (p : Metric.sphere (0 : F) 1) :
    Function.Injective (mvfderiv (𝓡 n) (fun q : Metric.sphere (0 : F) 1 ↦ r • (q : F)) p) := by
  have hiso := isIsometricImmersion_sphere_coe (n := n) (F := F)
  simpa using injective_mvfderiv_smul_add (hiso.contMDiff.mdifferentiable (by simp) p)
    (injective_mfderiv_iff_mvfderiv.mp (injective_mfderiv_of_inner (hiso.inner_mfderiv p))) hr 0

/-- **Positive witness (Expanding round sphere under smooth IMCF)**: `F(t, p) = R₀ e^{t / n} • p`
solves smooth IMCF globally on `ℝ`. -/
theorem isSmoothIMCFFlowOn_expandingSphere {n : ℕ} (hn : 1 ≤ n)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [Fact (finrank ℝ F = n + 1)] {R₀ : ℝ} (hR₀ : 0 < R₀) :
    IsSmoothIMCFFlowOn (𝓡 n)
      (fun (t : ℝ) (p : Metric.sphere (0 : F) 1) ↦ (R₀ * Real.exp (t / (n : ℝ))) • (p : F))
      Set.univ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrad_sm : ContMDiff (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun q : ℝ × Metric.sphere (0 : F) 1 ↦ R₀ * Real.exp (q.1 / (n : ℝ))) :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.div_const (n : ℝ)))).contMDiff.comp
      contMDiff_fst
  refine ⟨(hrad_sm.smul (contMDiff_coe_sphere.comp contMDiff_snd)).contMDiffOn,
    fun t _ p ↦ injective_mvfderiv_sphere_smul (mul_pos hR₀ (Real.exp_pos _)).ne' p,
    fun t _ p ↦ ?_, fun t _ p ↦ ?_⟩
  · have hr : 0 < R₀ * Real.exp (t / (n : ℝ)) := mul_pos hR₀ (Real.exp_pos _)
    rw [euclideanMeanCurvature_sphere_radius hr p]
    refine smul_ne_zero (neg_ne_zero.mpr (div_pos hn_pos hr).ne') fun hp0 ↦ ?_
    have h1 : ‖(p : F)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    rw [hp0, norm_zero] at h1; exact zero_ne_one h1
  · have hr : 0 < R₀ * Real.exp (t / (n : ℝ)) := mul_pos hR₀ (Real.exp_pos _)
    rw [euclideanMeanCurvature_sphere_radius hr p, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos hn_pos hr), mem_sphere_zero_iff_norm.mp p.2, mul_one, smul_smul,
      show -((↑n / (R₀ * Real.exp (t / ↑n))) ^ 2)⁻¹ * -((↑n : ℝ) / (R₀ * Real.exp (t / ↑n))) =
        R₀ * (Real.exp (t / (n : ℝ)) * (n : ℝ)⁻¹) by field_simp]
    have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (τ / (n : ℝ)))
        (Real.exp (t / (n : ℝ)) * (n : ℝ)⁻¹) t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id t).div_const (n : ℝ)).exp
    exact (h1.const_mul R₀).smul_const (p : F)

/-- **Bridge between smooth expanding-sphere IMCF and weak IMCF (`euclideanExpandingIMCF`)** in
`ℝ³`: exact frontier match and exponential area `4 π r₀² e^t` for all `t ≥ 0`. -/
theorem expandingSphere_imcf_weak_bridge {r₀ : ℝ} (hr₀ : 0 < r₀) :
    let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]⟩
    IsSmoothIMCFFlowOn (𝓡 2)
      (fun (t : ℝ) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
        (r₀ * Real.exp (t / 2)) • (p : EuclideanSpace ℝ (Fin 3))) Set.univ ∧
    ∀ t : ℝ, 0 ≤ t →
      Set.range (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          (r₀ * Real.exp (t / 2)) • (p : EuclideanSpace ℝ (Fin 3))) =
        frontier {x : EuclideanSpace ℝ (Fin 3) | euclideanExpandingIMCF r₀ x < t} ∧
      (let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
          (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
        ⟨⟨_, (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).contMDiff.continuous,
          fun _ _ _ ↦ rfl⟩⟩;
        riemannianSurfaceArea 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
          (Set.range fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            (r₀ * Real.exp (t / 2)) • (p : EuclideanSpace ℝ (Fin 3))) =
          4 * Real.pi * r₀ ^ 2 * Real.exp t) := by
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]⟩
  have hflow : IsSmoothIMCFFlowOn (𝓡 2)
      (fun (t : ℝ) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
        (r₀ * Real.exp (t / 2)) • (p : EuclideanSpace ℝ (Fin 3))) Set.univ := by
    simpa using isSmoothIMCFFlowOn_expandingSphere (n := 2) (by decide)
      (F := EuclideanSpace ℝ (Fin 3)) hr₀
  refine ⟨hflow, fun t ht ↦ ?_⟩
  have hw := (euclideanExpandingIMCF_properties hr₀).2.1 t ht
  have hr : 0 < r₀ * Real.exp (t / 2) := mul_pos hr₀ (Real.exp_pos _)
  have hrange : Set.range (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (r₀ * Real.exp (t / 2)) • (p : EuclideanSpace ℝ (Fin 3))) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (r₀ * Real.exp (t / 2)) := by
    ext x; simp only [Set.mem_range, mem_sphere_zero_iff_norm]
    refine ⟨fun ⟨p, hp⟩ ↦ by
        rw [← hp, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp p.2,
          mul_one],
      fun hx ↦ ⟨⟨(r₀ * Real.exp (t / 2))⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
          hx, inv_mul_cancel₀ hr.ne']⟩, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩⟩
  exact ⟨hrange.trans hw.2.1.symm, by simpa only [hrange] using hw.2.2.1⟩

end InverseMeanCurvatureFlow

end PaperLib.CurvatureFlows
