/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Covering.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Basic
public import TauCeti.Geometry.Manifold.Instances.UniversalCover
public import TauCeti.Geometry.Manifold.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry
public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Lorentzian.LipschitzCausal

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.Circle
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Prod
import PaperLib.Geometry.GeometricFlow.CircleRicciFlow
import PaperLib.Geometry.Lorentzian.CausalPushUp
import PaperLib.Geometry.Lorentzian.CauchyGlobalHyperbolic
import PaperLib.Geometry.Lorentzian.GerochTime
import PaperLib.Geometry.Lorentzian.LocalConeChart
import PaperLib.Geometry.Lorentzian.ProductSpacetime
import PaperLib.Geometry.Lorentzian.TimeFunction
import PaperLib.Topology.Covering.Permanence

/-!
# Pullback Lorentzian Spacetimes, Covering Maps, and the Chernov--Rudyak Universal Cover Theorem

Pullback of smooth nondegenerate metrics and time orientations along smooth local diffeomorphisms,
covering-map permanence for second countability and inextendible causal curves, the Chernov--Rudyak
universal cover theorem for globally hyperbolic spacetimes, and non-vacuity and sharpness witnesses
on the Einstein static cylinder and the negated round circle. Every result is proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.LorentzianSpacetime.pullbackMetric`,
  `PaperLib.LorentzianSpacetime.pullbackTimeOrientation`,
  `PaperLib.LorentzianSpacetime.isLocalIsometry_pullbackMetric`,
  `PaperLib.LorentzianSpacetime.isLorentzianMetric_pullbackMetric`,
  `PaperLib.LorentzianSpacetime.isFutureCausalCurveOn_localSheetLift`,
  `PaperLib.LorentzianSpacetime.isLipFutureCausalCurveOn_localSheetLift`.
* `PaperLib.LorentzianSpacetime.not_tendsto_atTop_of_isCoveringMap`,
  `PaperLib.LorentzianSpacetime.IsInextendibleFutureCausalCurve.comp_coveringMap`,
  `PaperLib.LorentzianSpacetime.IsInextendibleLipFutureCausalCurve.comp_coveringMap`,
  `PaperLib.LorentzianSpacetime.IsCoveringMap.countable_preimage_singleton_of_connected`,
  `PaperLib.LorentzianSpacetime.IsCoveringMap.secondCountableTopology_of_connected`.
* `PaperLib.LorentzianSpacetime.IsCauchySurface.preimage_coveringMap`,
  `PaperLib.LorentzianSpacetime.IsLipCauchySurface.preimage_coveringMap`,
  `PaperLib.LorentzianSpacetime.lipCausalLe_iff_causalLe_of_isCompact_causalSegment`,
  `PaperLib.LorentzianSpacetime.isGloballyHyperbolic_pullback_of_coveringMap`,
  `PaperLib.LorentzianSpacetime.chernovRudyak_universalCover`,
  `PaperLib.LorentzianSpacetime.chernovRudyak_canonicalUniversalCover`.
* `PaperLib.LorentzianSpacetime.einsteinCylinderMetric`,
  `PaperLib.LorentzianSpacetime.einsteinCylinderTimeOrientation`,
  `PaperLib.LorentzianSpacetime.einsteinCylinder_isGloballyHyperbolic_and_slice_isCauchySurface`,
  `PaperLib.LorentzianSpacetime.einsteinCylinder_pullback_isMinkowski_and_globallyHyperbolic`,
  `PaperLib.LorentzianSpacetime.negatedCircleMetric`,
  `PaperLib.LorentzianSpacetime.negatedCircleTimeOrientation`,
  `PaperLib.LorentzianSpacetime.negatedCircle_not_causal_and_pullback_isGloballyHyperbolic`.

## References

* V. Chernov and Yu. B. Rudyak, *Linking and causality in globally hyperbolic space-times*,
  Comm. Math. Phys. 279 (2008), 309--354, Theorem 11.5 (DOI: 10.1007/s00220-008-0438-z).
* B. O'Neill, *Semi-Riemannian Geometry: With Applications to Relativity*, Academic Press, 1983.
* J. K. Beem, P. E. Ehrlich, and K. L. Easley, *Global Lorentzian Geometry*, 2nd ed., CRC Press,
  1996.
-/

public section

noncomputable section

open Bundle Filter Function Lorentzian Manifold MeasureTheory Metric Set TauCeti TauCeti.Manifold
  Topology
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

namespace PaperLib.LorentzianSpacetime

/-! ### 1. Pullback Metrics and Time Orientations Along Local Diffeomorphisms -/

section PullbackLocalDiffeomorph

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

/-- Pullback of a smooth symmetric nondegenerate bilinear metric `g` along a `C^∞` local
diffeomorphism `ρ : M₁ → M₂`. -/
def pullbackMetric (g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂))
    {ρ : M₁ → M₂} (hρ : IsLocalDiffeomorph I₁ I₂ ∞ ρ) :
    ContMDiffNondegenerateMetric (I := I₁) (M := M₁) where
  toContMDiffSection :=
    { toFun := fun x ↦
        (ContinuousLinearMap.precomp ℝ (mfderiv I₁ I₂ ρ x)).comp
          ((g (ρ x)).comp (mfderiv I₁ I₂ ρ x))
      contMDiff_toFun := fun x₀ ↦ by
        have _ : IsManifold I₁ 1 M₁ := IsManifold.of_le (n := ∞) (by simp)
        have _ : IsManifold I₂ 1 M₂ := IsManifold.of_le (n := ∞) (by simp)
        exact Bundle.contMDiffAt_bilinearForm_pullback (n := ∞)
          (g.toContMDiffSection.contMDiff (ρ x₀))
          (by simpa using (hρ x₀).contMDiffAt) }
  symm x := ⟨fun v w ↦ g.apply_comm (ρ x) (mfderiv I₁ I₂ ρ x v) (mfderiv I₁ I₂ ρ x w)⟩
  nondegenerate x := by
    let e := hρ.mfderivToContinuousLinearEquiv (by simp) x
    have he := hρ.mfderivToContinuousLinearEquiv_coe (by simp) x
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · apply e.injective; rw [map_zero]
      refine (g.nondegenerate (ρ x)).1 (e v) fun w ↦ ?_
      have hw := hv (e.symm w)
      change g (ρ x) (mfderiv I₁ I₂ ρ x v) (mfderiv I₁ I₂ ρ x (e.symm w)) = 0 at hw
      rw [← he] at hw; change g (ρ x) (e v) (e (e.symm w)) = 0 at hw
      rwa [e.apply_symm_apply] at hw
    · apply e.injective; rw [map_zero]
      refine (g.nondegenerate (ρ x)).2 (e v) fun w ↦ ?_
      have hw := hv (e.symm w)
      change g (ρ x) (mfderiv I₁ I₂ ρ x (e.symm w)) (mfderiv I₁ I₂ ρ x v) = 0 at hw
      rw [← he] at hw; change g (ρ x) (e (e.symm w)) (e v) = 0 at hw
      rwa [e.apply_symm_apply] at hw

/-- Pointwise evaluation formula for `pullbackMetric g hρ`. -/
@[simp]
theorem pullbackMetric_apply (g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂))
    {ρ : M₁ → M₂} (hρ : IsLocalDiffeomorph I₁ I₂ ∞ ρ) (x : M₁) (u v : TangentSpace I₁ x) :
    pullbackMetric g hρ x u v = g (ρ x) (mfderiv I₁ I₂ ρ x u) (mfderiv I₁ I₂ ρ x v) := by rfl

/-- `ρ` is a pseudo-Riemannian local isometry from `pullbackMetric g hρ` to `g`. -/
theorem isLocalIsometry_pullbackMetric (g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂))
    {ρ : M₁ → M₂} (hρ : IsLocalDiffeomorph I₁ I₂ ∞ ρ) :
    (pullbackMetric g hρ).IsLocalIsometry g ρ :=
  ⟨hρ.contMDiff, fun x ↦ (hρ x).isInvertible_mfderiv (by simp), fun _ _ _ ↦ rfl⟩

/-- Pullback of a time orientation `τ` along a `C^∞` local diffeomorphism `ρ : M₁ → M₂`. -/
def pullbackTimeOrientation {g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    (τ : TimeOrientation g) {ρ : M₁ → M₂} (hρ : IsLocalDiffeomorph I₁ I₂ ∞ ρ) :
    TimeOrientation (pullbackMetric g hρ) where
  timeField :=
    { toFun := fun x ↦ (hρ.mfderivToContinuousLinearEquiv (by simp) x).symm (τ (ρ x))
      contMDiff_toFun := fun x₀ ↦ by
        let hloc := hρ x₀
        let s := hloc.localInverse
        have hloc_tan : ContMDiffAt I₂.tangent I₁.tangent ∞
            (tangentMap I₂ I₁ s) ⟨ρ x₀, τ (ρ x₀)⟩ :=
          hloc.contMDiffAt_localInverse.contMDiffAt_tangentMap (m := ∞) (by simp)
        have hcomp : ContMDiffAt I₁ I₁.tangent ∞
            (fun x : M₁ ↦ tangentMap I₂ I₁ s (TotalSpace.mk' E₂ (ρ x) (τ (ρ x)))) x₀ :=
          hloc_tan.comp x₀ (τ.timeField.contMDiff.comp hρ.contMDiff).contMDiffAt
        refine hcomp.congr_of_eventuallyEq ?_
        have hmem : ρ ⁻¹' s.source ∩ s.target ∈ 𝓝 x₀ := Filter.inter_mem
          (hρ.contMDiff.continuous.continuousAt.preimage_mem_nhds
            (s.open_source.mem_nhds hloc.localInverse_mem_source))
          (s.open_target.mem_nhds hloc.localInverse_mem_target)
        filter_upwards [hmem] with x hx
        have hsx : s (ρ x) = x := hloc.localInverse_left_inv hx.2
        have hcomp_deriv :
            mfderiv I₁ I₂ ρ x (mfderiv I₂ I₁ s (ρ x) (τ (ρ x))) = τ (ρ x) := by
          have hs_diff : MDifferentiableAt I₂ I₁ s (ρ x) :=
            (hloc.contMDiffOn_localInverse.contMDiffAt
              (s.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp)
          have hρ_diff : MDifferentiableAt I₁ I₂ ρ (s (ρ x)) := by
            rw [hsx]; exact (hρ x).mdifferentiableAt (by simp)
          have hid : ρ ∘ s =ᶠ[𝓝 (ρ x)] id :=
            Filter.eventuallyEq_of_mem (s.open_source.mem_nhds hx.1)
              hloc.localInverse_eqOn_right
          have hc := mfderiv_comp (ρ x) hρ_diff hs_diff
          rw [hid.mfderiv_eq, mfderiv_id, hsx] at hc
          exact (DFunLike.congr_fun hc (τ (ρ x))).symm
        let ex := hρ.mfderivToContinuousLinearEquiv (by simp) x
        have heq_vec :
            (ex.symm (τ (ρ x)) : TangentSpace I₁ x) = mfderiv I₂ I₁ s (ρ x) (τ (ρ x)) := by
          apply ex.injective
          have hcoe := hρ.mfderivToContinuousLinearEquiv_coe (by simp) x
          change (ex : TangentSpace I₁ x →L[ℝ] TangentSpace I₂ (ρ x)) (ex.symm (τ (ρ x))) =
            (ex : TangentSpace I₁ x →L[ℝ] TangentSpace I₂ (ρ x)) (mfderiv I₂ I₁ s (ρ x) (τ (ρ x)))
          rw [hcoe, ← DFunLike.congr_fun hcoe (ex.symm (τ (ρ x)))]
          exact (ex.apply_symm_apply _).trans hcomp_deriv.symm
        refine TotalSpace.ext hsx.symm ?_
        change HEq (ex.symm (τ (ρ x))) (tangentMap I₂ I₁ s ⟨ρ x, τ (ρ x)⟩).2
        rw [heq_vec]; simp only [tangentMap]; rfl }
  timelike x := by
    have hex : mfderiv I₁ I₂ ρ x
        ((hρ.mfderivToContinuousLinearEquiv (by simp) x).symm (τ (ρ x))) = τ (ρ x) := by
      rw [← hρ.mfderivToContinuousLinearEquiv_coe (by simp) x]
      exact (hρ.mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply _
    change g (ρ x)
      (mfderiv I₁ I₂ ρ x ((hρ.mfderivToContinuousLinearEquiv (by simp) x).symm (τ (ρ x))))
      (mfderiv I₁ I₂ ρ x ((hρ.mfderivToContinuousLinearEquiv (by simp) x).symm (τ (ρ x)))) < 0
    rw [hex]; exact τ.timelike (ρ x)

/-- Pushing forward `pullbackTimeOrientation τ hρ x` under `mfderiv I₁ I₂ ρ x` recovers `τ (ρ x)`.
-/
@[simp]
theorem mfderiv_pullbackTimeOrientation {g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    (τ : TimeOrientation g) {ρ : M₁ → M₂} (hρ : IsLocalDiffeomorph I₁ I₂ ∞ ρ) (x : M₁) :
    mfderiv I₁ I₂ ρ x (pullbackTimeOrientation τ hρ x) = τ (ρ x) := by
  rw [← hρ.mfderivToContinuousLinearEquiv_coe (by simp) x]
  exact (hρ.mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply _

/-- Pulling back a Lorentzian metric of signature `(n, 1)` along a `C^∞` local diffeomorphism
preserves signature `(n, 1)`. -/
theorem isLorentzianMetric_pullbackMetric
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)} {n : ℕ}
    (hg : IsLorentzianMetric n g) {ρ : M₁ → M₂} (hρ : IsLocalDiffeomorph I₁ I₂ ∞ ρ) :
    IsLorentzianMetric n (pullbackMetric g hρ) := by
  rw [isLorentzianMetric_iff] at hg ⊢; intro x
  let L : TangentSpace I₁ x ≃ₗ[ℝ] TangentSpace I₂ (ρ x) :=
    (hρ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  let e : ((pullbackMetric g hρ x).toBilinForm.toQuadraticMap).IsometryEquiv
      ((g (ρ x)).toBilinForm.toQuadraticMap) :=
    { toLinearEquiv := L
      map_app' := fun v ↦ by
        rw [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
          LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
          pullbackMetric_apply, ← hρ.mfderivToContinuousLinearEquiv_coe (by simp) x]
        rfl }
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      ← ContMDiffNondegenerateMetric.signature_fst, hg (ρ x)]
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      ← ContMDiffNondegenerateMetric.signature_snd, hg (ρ x)]

/-- A tangent vector `v : TangentSpace I₁ x` is future-pointing causal for `pullbackTimeOrientation`
iff `mfderiv I₁ I₂ ρ x v` is future-pointing causal for `τ`. -/
theorem isFutureCausalVector_pullbackTimeOrientation_iff
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    (τ : TimeOrientation g) {ρ : M₁ → M₂} (hρ : IsLocalDiffeomorph I₁ I₂ ∞ ρ)
    (x : M₁) (v : TangentSpace I₁ x) :
    IsFutureCausalVector (pullbackTimeOrientation τ hρ) x v ↔
      IsFutureCausalVector τ (ρ x) (mfderiv I₁ I₂ ρ x v) := by
  simp only [isFutureCausalVector_iff, pullbackMetric_apply, mfderiv_pullbackTimeOrientation]

/-- A tangent vector `v : TangentSpace I₁ x` is future-pointing timelike for
`pullbackTimeOrientation` iff `mfderiv I₁ I₂ ρ x v` is future-pointing timelike for `τ`. -/
theorem isFutureTimelikeVector_pullbackTimeOrientation_iff
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    (τ : TimeOrientation g) {ρ : M₁ → M₂} (hρ : IsLocalDiffeomorph I₁ I₂ ∞ ρ)
    (x : M₁) (v : TangentSpace I₁ x) :
    IsFutureTimelikeVector (pullbackTimeOrientation τ hρ) x v ↔
      IsFutureTimelikeVector τ (ρ x) (mfderiv I₁ I₂ ρ x v) := by
  simp only [isFutureTimelikeVector_iff, pullbackMetric_apply, mfderiv_pullbackTimeOrientation]

/-- Forward projection of piecewise-smooth future-pointing causal curves along a `C^∞` local
diffeomorphism. -/
theorem IsFutureCausalCurveOn.comp_localDiffeomorph
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    {τ : TimeOrientation g} {ρ : M₁ → M₂} (hρ : IsLocalDiffeomorph I₁ I₂ ∞ ρ)
    {γ : ℝ → M₁} {a b : ℝ} (hγ : IsFutureCausalCurveOn (pullbackTimeOrientation τ hρ) γ a b) :
    IsFutureCausalCurveOn τ (ρ ∘ γ) a b := by
  refine hγ.induction_on (P := fun u v ↦ IsFutureCausalCurveOn τ (ρ ∘ γ) u v) ?_
    (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
  intro u v huv hsm hvel
  refine .of_contMDiffOn huv (hρ.contMDiff.comp_contMDiffOn hsm) fun t ht ↦ ?_
  rw [curveVelocityWithin_map (hρ.mdifferentiable (by simp) (γ t))
    (uniqueDiffOn_Icc huv t ht) (hsm.mdifferentiableOn (by simp) t ht)]
  exact (isFutureCausalVector_pullbackTimeOrientation_iff τ hρ (γ t) _).mp (hvel t ht)

/-- Forward monotonicity of the piecewise-smooth causal preorder along a `C^∞` local
diffeomorphism. -/
theorem causalLe_comp_of_localDiffeomorph
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    {τ : TimeOrientation g} {ρ : M₁ → M₂} (hρ : IsLocalDiffeomorph I₁ I₂ ∞ ρ)
    {x y : M₁} (hxy : CausalLe (pullbackTimeOrientation τ hρ) x y) :
    CausalLe τ (ρ x) (ρ y) := by
  rcases (causalLe_iff _ x y).mp hxy with rfl | ⟨γ, a, b, hγ, rfl, rfl⟩
  · exact .refl τ (ρ x)
  · exact (causalLe_iff _ _ _).mpr
      (Or.inr ⟨ρ ∘ γ, a, b, IsFutureCausalCurveOn.comp_localDiffeomorph hρ hγ, rfl, rfl⟩)

omit [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂] in
private theorem isLocalLipschitzCurveOn_comp_contMDiffOn [I₁.Boundaryless]
    {f : M₁ → M₂} {U : Set M₁} {γ : ℝ → M₁} {a b : ℝ}
    (hf : ContMDiffOn I₁ I₂ 1 f U) (hU : IsOpen U) (hγ_U : MapsTo γ (Icc a b) U)
    (hγ : IsLocalLipschitzCurveOn I₁ γ (Icc a b)) :
    IsLocalLipschitzCurveOn I₂ (f ∘ γ) (Icc a b) := by
  rw [isLocalLipschitzCurveOn_iff] at hγ ⊢
  refine ⟨hf.continuousOn.comp hγ.1 hγ_U, fun t₀ ht₀ ↦ ?_⟩
  obtain ⟨u₁, C₁, (hu₁ : u₁ ∈ 𝓝[Icc a b] t₀), hmaps₁, hlip₁⟩ := hγ.2 t₀ ht₀
  let e₁ := extChartAt I₁ (γ t₀)
  let e₂ := extChartAt I₂ (f (γ t₀))
  have hcd_loc : ContDiffAt ℝ 1 (e₂ ∘ f ∘ e₁.symm) (e₁ (γ t₀)) := by
    have hm1 : ContMDiffAt 𝓘(ℝ, E₁) I₁ 1 e₁.symm (e₁ (γ t₀)) :=
      (contMDiffWithinAt_extChartAt_symm_target_self (I := I₁) (n := 1) (γ t₀)).contMDiffAt
        (extChartAt_target_mem_nhds (I := I₁) (γ t₀))
    have hleft : e₁.symm (e₁ (γ t₀)) = γ t₀ := e₁.left_inv (mem_extChartAt_source (γ t₀))
    have hm2 : ContMDiffAt I₁ I₂ 1 f (e₁.symm (e₁ (γ t₀))) := by
      rw [hleft]; exact hf.contMDiffAt (hU.mem_nhds (hγ_U ht₀))
    have hm3 : ContMDiffAt I₂ 𝓘(ℝ, E₂) 1 e₂ (f (e₁.symm (e₁ (γ t₀)))) := by
      rw [hleft]; exact contMDiffAt_extChartAt
    exact contMDiffAt_iff_contDiffAt.mp (hm3.comp (e₁ (γ t₀)) (hm2.comp (e₁ (γ t₀)) hm1))
  obtain ⟨C₂, V, hV, hlip₂⟩ := hcd_loc.exists_lipschitzOnWith
  have hcont_at : ContinuousWithinAt (e₁ ∘ γ) (Icc a b) t₀ :=
    (continuousAt_extChartAt (I := I₁) (γ t₀)).comp_continuousWithinAt (hγ.1 t₀ ht₀)
  have hu_e₁ : (e₁ ∘ γ) ⁻¹' V ∈ 𝓝[Icc a b] t₀ :=
    hcont_at.preimage_mem_nhdsWithin (by simpa [Function.comp_apply] using hV)
  have hu_e₂ : (f ∘ γ) ⁻¹' e₂.source ∈ 𝓝[Icc a b] t₀ :=
    ((hf.continuousOn.continuousWithinAt (hγ_U ht₀)).comp
      (hγ.1 t₀ ht₀) hγ_U).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (I := I₂) (f (γ t₀))).mem_nhds
        (mem_extChartAt_source (f (γ t₀))))
  refine ⟨u₁ ∩ ((e₁ ∘ γ) ⁻¹' V) ∩ ((f ∘ γ) ⁻¹' e₂.source), C₂ * C₁,
    Filter.inter_mem (Filter.inter_mem hu₁ hu_e₁) hu_e₂, fun _ ht ↦ ht.2, ?_⟩
  have heq : Set.EqOn (e₂ ∘ f ∘ γ) ((e₂ ∘ f ∘ e₁.symm) ∘ (e₁ ∘ γ))
      (u₁ ∩ ((e₁ ∘ γ) ⁻¹' V) ∩ ((f ∘ γ) ⁻¹' e₂.source)) := fun t ht ↦ by
    simp only [Function.comp_apply, e₁.left_inv (hmaps₁ ht.1.1)]
  have hs_sub : u₁ ∩ ((e₁ ∘ γ) ⁻¹' V) ∩ ((f ∘ γ) ⁻¹' e₂.source) ⊆ u₁ := fun _ ht ↦ ht.1.1
  have hs_maps : MapsTo (e₁ ∘ γ) (u₁ ∩ ((e₁ ∘ γ) ⁻¹' V) ∩ ((f ∘ γ) ⁻¹' e₂.source)) V :=
    fun _ ht ↦ ht.1.2
  intro t ht t' ht'
  have h1 : (e₂ ∘ f ∘ γ) t = (e₂ ∘ f ∘ e₁.symm) ((e₁ ∘ γ) t) := heq ht
  have h2 : (e₂ ∘ f ∘ γ) t' = (e₂ ∘ f ∘ e₁.symm) ((e₁ ∘ γ) t') := heq ht'
  dsimp only [Function.comp_apply, e₁, e₂] at h1 h2 ⊢
  rw [h1, h2]; exact hlip₂.comp (hlip₁.mono hs_sub) hs_maps ht ht'

private theorem ae_mem_Ioo_Icc (a b : ℝ) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc a b)), t ∈ Ioo a b := by
  have hs : (Icc a b \ Ioo a b) ⊆ {a, b} := fun t ⟨ht1, ht2⟩ ↦ by
    simp only [mem_Icc, mem_Ioo, not_and, not_lt] at ht1 ht2
    rcases eq_or_lt_of_le ht1.1 with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (le_antisymm ht1.2 (ht2 hlt))
  rw [ae_iff, Measure.restrict_apply₀ (by measurability)]
  exact measure_mono_null (fun t ⟨h1, h2⟩ ↦ hs ⟨h2, h1⟩)
    (measure_mono_null subset_rfl (Set.Countable.measure_zero (by simp) _))

/-- Forward projection of locally Lipschitz future-pointing causal curves along a `C^∞` local
diffeomorphism when the domain model with corners is boundaryless. -/
theorem IsLipFutureCausalCurveOn.comp_localDiffeomorph [I₁.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    {τ : TimeOrientation g} {ρ : M₁ → M₂} (hρ : IsLocalDiffeomorph I₁ I₂ ∞ ρ)
    {γ : ℝ → M₁} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn (pullbackTimeOrientation τ hρ) γ a b) :
    IsLipFutureCausalCurveOn τ (ρ ∘ γ) a b := by
  rw [isLipFutureCausalCurveOn_iff] at hγ ⊢
  refine ⟨hγ.1, isLocalLipschitzCurveOn_comp_contMDiffOn
    (hρ.contMDiff.of_le (by simp)).contMDiffOn isOpen_univ (mapsTo_univ _ _) hγ.2.1, ?_⟩
  filter_upwards [hγ.2.2, ae_mem_Ioo_Icc a b] with t ⟨ht_md, ht_v⟩ _
  have hρ_md : MDifferentiableAt I₁ I₂ ρ (γ t) := (hρ (γ t)).mdifferentiableAt (by simp)
  refine ⟨hρ_md.comp t ht_md, ?_⟩
  have hvel_eq : curveVelocity I₂ (ρ ∘ γ) t = mfderiv I₁ I₂ ρ (γ t) (curveVelocity I₁ γ t) := by
    simpa only [curveVelocityWithin_univ] using
      curveVelocityWithin_map hρ_md uniqueDiffWithinAt_univ ht_md.mdifferentiableWithinAt
  rw [hvel_eq]; exact (isFutureCausalVector_pullbackTimeOrientation_iff τ hρ (γ t) _).mp ht_v

/-- Forward monotonicity of the locally Lipschitz causal preorder along a `C^∞` local
diffeomorphism with boundaryless domain model. -/
theorem lipCausalLe_comp_of_localDiffeomorph [I₁.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    {τ : TimeOrientation g} {ρ : M₁ → M₂} (hρ : IsLocalDiffeomorph I₁ I₂ ∞ ρ)
    {x y : M₁} (hxy : LipCausalLe (pullbackTimeOrientation τ hρ) x y) :
    LipCausalLe τ (ρ x) (ρ y) := by
  rcases (lipCausalLe_iff _ x y).mp hxy with rfl | ⟨γ, a, b, hγ, rfl, rfl⟩
  · exact .refl τ (ρ x)
  · exact (lipCausalLe_iff _ _ _).mpr
      (Or.inr ⟨ρ ∘ γ, a, b, IsLipFutureCausalCurveOn.comp_localDiffeomorph hρ hγ, rfl, rfl⟩)

omit [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂] in
/-- A continuous local right inverse `σ : M₂ → M₁` on an open set `U ⊆ M₂` of a `C^∞` local
diffeomorphism `ρ : M₁ → M₂` is `C^∞` on `U`, and its differential satisfies
`dρ_{σ y}(dσ_y(v)) = v` on `U`. -/
theorem contMDiffOn_localSheetInverse
    {ρ : M₁ → M₂} (hρ : IsLocalDiffeomorph I₁ I₂ ∞ ρ)
    {U : Set M₂} (hU : IsOpen U) {σ : M₂ → M₁}
    (hleft : ∀ y ∈ U, ρ (σ y) = y) (hcont : ContinuousOn σ U) :
    ContMDiffOn I₂ I₁ ∞ σ U ∧
      ∀ y ∈ U, ∀ v : TangentSpace I₂ y,
        HEq (mfderiv I₁ I₂ ρ (σ y) (mfderiv I₂ I₁ σ y v)) v := by
  have hsm : ContMDiffOn I₂ I₁ ∞ σ U := by
    intro y₀ hy₀
    have hloc := hρ (σ y₀)
    let s := hloc.localInverse
    have hρ_y₀ : ρ (σ y₀) = y₀ := hleft y₀ hy₀
    have hy₀_s : y₀ ∈ s.source := hρ_y₀ ▸ hloc.localInverse_mem_source
    have hpre₁ : σ ⁻¹' s.target ∈ 𝓝[U] y₀ :=
      (hcont y₀ hy₀).preimage_mem_nhdsWithin (s.open_target.mem_nhds hloc.localInverse_mem_target)
    have hU_mem : U ∈ 𝓝[U] y₀ := self_mem_nhdsWithin
    have heq : σ =ᶠ[𝓝[U] y₀] s := by
      filter_upwards [hpre₁, hU_mem] with y hy₁ hyU
      have hρσ : ρ (σ y) = y := hleft y hyU
      have hsσ : s (ρ (σ y)) = σ y := hloc.localInverse_left_inv hy₁
      rw [hρσ] at hsσ; exact hsσ.symm
    have hy₀_pt : σ y₀ = s y₀ := by
      simpa [s, hρ_y₀] using (hloc.localInverse_left_inv hloc.localInverse_mem_target).symm
    exact ((hloc.contMDiffOn_localInverse y₀ hy₀_s).mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds (s.open_source.mem_nhds hy₀_s))).congr_of_eventuallyEq heq hy₀_pt
  refine ⟨hsm, fun y hy v ↦ ?_⟩
  have hid : ρ ∘ σ =ᶠ[𝓝 y] id := Filter.eventuallyEq_of_mem (hU.mem_nhds hy) hleft
  have hσ_diff : MDifferentiableAt I₂ I₁ σ y :=
    (hsm.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hρ_diff : MDifferentiableAt I₁ I₂ ρ (σ y) := (hρ (σ y)).mdifferentiableAt (by simp)
  have hc : mfderiv I₂ I₂ (ρ ∘ σ) y = (mfderiv I₁ I₂ ρ (σ y)).comp (mfderiv I₂ I₁ σ y) :=
    mfderiv_comp y hρ_diff hσ_diff
  have hid_d : mfderiv I₂ I₂ (ρ ∘ σ) y = mfderiv I₂ I₂ id y := hid.mfderiv_eq
  rw [mfderiv_id] at hid_d
  have hfn := DFunLike.congr_fun (hc.symm.trans hid_d) v
  exact heq_of_eq hfn

private theorem isFutureCausalVector_congr_base
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    {τ : TimeOrientation g} {y y' : M₂} (hy : y = y')
    {v : TangentSpace I₂ y} {v' : TangentSpace I₂ y'} (hv : HEq v v') :
    IsFutureCausalVector τ y v ↔ IsFutureCausalVector τ y' v' := by
  subst hy; rw [eq_of_heq hv]

/-- Lifting a piecewise-smooth future-pointing causal curve whose image lies in an open set
`U ⊆ M₂` along a continuous local right inverse `σ : M₂ → M₁` on `U`. -/
theorem isFutureCausalCurveOn_localSheetLift
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    {τ : TimeOrientation g} {ρ : M₁ → M₂} (hρ : IsLocalDiffeomorph I₁ I₂ ∞ ρ)
    {U : Set M₂} (hU : IsOpen U) {σ : M₂ → M₁}
    (hleft : ∀ y ∈ U, ρ (σ y) = y) (hcont : ContinuousOn σ U)
    {γ : ℝ → M₂} {γtilde : ℝ → M₁} {a b : ℝ}
    (hγ : IsFutureCausalCurveOn τ γ a b) (hγ_U : MapsTo γ (Icc a b) U)
    (hEq : EqOn γtilde (σ ∘ γ) (Icc a b)) :
    IsFutureCausalCurveOn (pullbackTimeOrientation τ hρ) γtilde a b := by
  obtain ⟨hσ_sm, hσ_deriv⟩ := contMDiffOn_localSheetInverse hρ hU hleft hcont
  have hin : ∀ u v, Icc u v ⊆ Icc a b → IsFutureCausalCurveOn τ γ u v →
      IsFutureCausalCurveOn (pullbackTimeOrientation τ hρ) (σ ∘ γ) u v := by
    intro u v huv hsub
    refine hsub.induction_on
      (P := fun s t ↦ Icc s t ⊆ Icc a b →
        IsFutureCausalCurveOn (pullbackTimeOrientation τ hρ) (σ ∘ γ) s t)
      ?_ (fun s t r hst htr ih₁ ih₂ hsr ↦
        (ih₁ (Subset.trans (Icc_subset_Icc_right htr.le) hsr)).trans
          (ih₂ (Subset.trans (Icc_subset_Icc_left hst.le) hsr))) huv
    intro s t hst hsm_γ hvel hst_sub
    have hmaps_st : MapsTo γ (Icc s t) U := hγ_U.mono_left hst_sub
    refine .of_contMDiffOn hst (hσ_sm.comp hsm_γ hmaps_st) fun r hr ↦ ?_
    rw [isFutureCausalVector_pullbackTimeOrientation_iff]
    have hγ_r : γ r ∈ U := hmaps_st hr
    have hvel_eq : curveVelocityWithin I₁ (σ ∘ γ) (Icc s t) r =
        mfderiv I₂ I₁ σ (γ r) (curveVelocityWithin I₂ γ (Icc s t) r) :=
      curveVelocityWithin_map
        ((hσ_sm.contMDiffAt (hU.mem_nhds hγ_r)).mdifferentiableAt (by simp))
        (uniqueDiffOn_Icc hst r hr) (hsm_γ.mdifferentiableOn (by simp) r hr)
    rw [Function.comp_apply, hvel_eq]
    exact (isFutureCausalVector_congr_base (hleft (γ r) hγ_r)
      (hσ_deriv (γ r) hγ_r _)).mpr (hvel r hr)
  exact (hin a b Subset.rfl hγ).congr hEq

/-- Lifting a locally Lipschitz future-pointing causal curve whose image lies in an open set
`U ⊆ M₂` along a continuous local right inverse `σ : M₂ → M₁` on `U` when `I₂` is boundaryless. -/
theorem isLipFutureCausalCurveOn_localSheetLift [I₂.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    {τ : TimeOrientation g} {ρ : M₁ → M₂} (hρ : IsLocalDiffeomorph I₁ I₂ ∞ ρ)
    {U : Set M₂} (hU : IsOpen U) {σ : M₂ → M₁}
    (hleft : ∀ y ∈ U, ρ (σ y) = y) (hcont : ContinuousOn σ U)
    {γ : ℝ → M₂} {γtilde : ℝ → M₁} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn τ γ a b) (hγ_U : MapsTo γ (Icc a b) U)
    (hEq : EqOn γtilde (σ ∘ γ) (Icc a b)) :
    IsLipFutureCausalCurveOn (pullbackTimeOrientation τ hρ) γtilde a b := by
  obtain ⟨hσ_sm, hσ_deriv⟩ := contMDiffOn_localSheetInverse hρ hU hleft hcont
  rw [isLipFutureCausalCurveOn_iff] at hγ
  have hlip_σγ : IsLocalLipschitzCurveOn I₁ (σ ∘ γ) (Icc a b) :=
    isLocalLipschitzCurveOn_comp_contMDiffOn (hσ_sm.of_le (by simp)) hU hγ_U hγ.2.1
  have hcurve_σγ : IsLipFutureCausalCurveOn (pullbackTimeOrientation τ hρ) (σ ∘ γ) a b := by
    rw [isLipFutureCausalCurveOn_iff]
    refine ⟨hγ.1, hlip_σγ, ?_⟩
    filter_upwards [hγ.2.2, ae_mem_Ioo_Icc a b] with t ⟨ht_md, ht_v⟩ ht_oo
    have ht_cc : t ∈ Icc a b := Ioo_subset_Icc_self ht_oo
    have hγ_t : γ t ∈ U := hγ_U ht_cc
    have hσ_md : MDifferentiableAt I₂ I₁ σ (γ t) :=
      (hσ_sm.contMDiffAt (hU.mem_nhds hγ_t)).mdifferentiableAt (by simp)
    refine ⟨hσ_md.comp t ht_md, ?_⟩
    rw [isFutureCausalVector_pullbackTimeOrientation_iff]
    have hvel_eq : curveVelocity I₁ (σ ∘ γ) t = mfderiv I₂ I₁ σ (γ t) (curveVelocity I₂ γ t) := by
      simpa only [curveVelocityWithin_univ] using
        curveVelocityWithin_map hσ_md uniqueDiffWithinAt_univ ht_md.mdifferentiableWithinAt
    rw [Function.comp_apply, hvel_eq]
    exact (isFutureCausalVector_congr_base (hleft (γ t) hγ_t)
      (hσ_deriv (γ t) hγ_t _)).mpr ht_v
  exact hcurve_σγ.congr hEq

end PullbackLocalDiffeomorph

/-! ### 2. Covering-Map Permanence: Inextendible Curves and Second Countability -/

section CoveringPermanence

/-- Along a topological covering map `ρ : M₁ → M₂`, a continuous curve `γtilde : ℝ → M₁` whose
projection `ρ ∘ γtilde` converges at `+∞` itself converges at `+∞`. -/
theorem not_tendsto_atTop_of_isCoveringMap {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [TopologicalSpace M₂]
    {ρ : M₁ → M₂} (hρ : IsCoveringMap ρ) {γtilde : ℝ → M₁}
    (hγ_cont : Continuous γtilde)
    (hno : ¬ ∃ p : M₁, Tendsto γtilde atTop (𝓝 p)) :
    ¬ ∃ q : M₂, Tendsto (ρ ∘ γtilde) atTop (𝓝 q) := by
  rintro ⟨q, hq⟩
  obtain ⟨hdisc, U, hqU, hU, hρU, H, hH⟩ := hρ q
  have hmem : ∀ᶠ t in atTop, (ρ ∘ γtilde) t ∈ U := hq (hU.mem_nhds hqU)
  rw [eventually_atTop] at hmem; obtain ⟨t₀, ht₀⟩ := hmem
  let c : Ici t₀ → ρ ⁻¹' {q} := fun t ↦ (H ⟨γtilde t.1, ht₀ t.1 t.2⟩).2
  have hc_cont : Continuous c :=
    continuous_snd.comp (H.continuous.comp
      ((hγ_cont.comp continuous_subtype_val).subtype_mk fun t ↦ ht₀ t.1 t.2))
  let _ : DiscreteTopology (ρ ⁻¹' {q}) := hdisc
  have hpre_Ici : PreconnectedSpace (Ici t₀) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  have hc_val : ∀ t : Ici t₀, c t = c ⟨t₀, le_rfl⟩ := by
    let s : Set (Ici t₀) := c ⁻¹' {c ⟨t₀, le_rfl⟩}
    have hs_clopen : IsClopen s :=
      ⟨(isClosed_discrete {c ⟨t₀, le_rfl⟩}).preimage hc_cont,
        (isOpen_discrete {c ⟨t₀, le_rfl⟩}).preimage hc_cont⟩
    have hs_univ : s = univ := hs_clopen.eq_univ ⟨⟨t₀, le_rfl⟩, rfl⟩
    intro t; exact mem_singleton_iff.mp (by simpa [s] using (hs_univ.symm ▸ mem_univ t : t ∈ s))
  let α : ρ ⁻¹' {q} := c ⟨t₀, le_rfl⟩
  let ψ : U → M₁ := fun u ↦ (H.symm (u, α)).1
  have hψ_cont : Continuous ψ := continuous_subtype_val.comp
    (H.symm.continuous.comp (continuous_id.prodMk continuous_const))
  refine hno ⟨ψ ⟨q, hqU⟩, ?_⟩
  rw [_root_.tendsto_nhds]; intro V hV hψV
  have hU_pre : ψ ⁻¹' V ∈ 𝓝 ⟨q, hqU⟩ := hψ_cont.continuousAt.preimage_mem_nhds (hV.mem_nhds hψV)
  rw [mem_nhds_subtype] at hU_pre; obtain ⟨W, hW_nhds, hWV⟩ := hU_pre
  filter_upwards [hq hW_nhds, eventually_ge_atTop t₀] with t htW ht₀'
  have hγt_eq : γtilde t = ψ ⟨ρ (γtilde t), ht₀ t ht₀'⟩ := by
    have hpair : H ⟨γtilde t, ht₀ t ht₀'⟩ = (⟨ρ (γtilde t), ht₀ t ht₀'⟩, α) :=
      Prod.ext (Subtype.ext (hH ⟨γtilde t, ht₀ t ht₀'⟩)) (hc_val ⟨t, ht₀'⟩)
    simpa [ψ] using congrArg (fun z ↦ (H.symm z).1) hpair
  change γtilde t ∈ V; rw [hγt_eq]; exact hWV htW

/-- Along a topological covering map `ρ : M₁ → M₂`, a continuous curve `γtilde : ℝ → M₁` whose
projection `ρ ∘ γtilde` converges at `-∞` itself converges at `-∞`. -/
theorem not_tendsto_atBot_of_isCoveringMap {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [TopologicalSpace M₂]
    {ρ : M₁ → M₂} (hρ : IsCoveringMap ρ) {γtilde : ℝ → M₁}
    (hγ_cont : Continuous γtilde)
    (hno : ¬ ∃ q : M₁, Tendsto γtilde atBot (𝓝 q)) :
    ¬ ∃ q : M₂, Tendsto (ρ ∘ γtilde) atBot (𝓝 q) := by
  have hrev_cont : Continuous (fun t : ℝ ↦ γtilde (-t)) := hγ_cont.comp continuous_neg
  have hrev_no : ¬ ∃ p : M₁, Tendsto (fun t : ℝ ↦ γtilde (-t)) atTop (𝓝 p) := by
    rintro ⟨p, hp⟩
    exact hno ⟨p, by simpa only [Function.comp_def, neg_neg] using hp.comp tendsto_neg_atBot_atTop⟩
  rintro ⟨q, hq⟩
  refine not_tendsto_atTop_of_isCoveringMap hρ hrev_cont hrev_no ⟨q, ?_⟩
  simpa only [Function.comp_def] using hq.comp tendsto_neg_atTop_atBot

section InextendibleCovering

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

private theorem continuous_of_forall_continuousOn_Icc {M : Type*} [TopologicalSpace M]
    {γ : ℝ → M} (h : ∀ a b : ℝ, a < b → ContinuousOn γ (Icc a b)) :
    Continuous γ := by
  rw [continuous_iff_continuousAt]; intro t
  exact (h (t - 1) (t + 1) (by linarith)).continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Projection of inextendible piecewise-smooth future-pointing causal curves along a covering
smooth local diffeomorphism. -/
theorem IsInextendibleFutureCausalCurve.comp_coveringMap
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)} {τ : TimeOrientation g}
    {ρ : M₁ → M₂} (hρ_cov : IsCoveringMap ρ) (hρ_loc : IsLocalDiffeomorph I₁ I₂ ∞ ρ)
    {γtilde : ℝ → M₁}
    (hγ : IsInextendibleFutureCausalCurve (pullbackTimeOrientation τ hρ_loc) γtilde) :
    IsInextendibleFutureCausalCurve τ (ρ ∘ γtilde) := by
  rw [isInextendibleFutureCausalCurve_iff] at hγ ⊢
  have hcont : Continuous γtilde :=
    continuous_of_forall_continuousOn_Icc fun a b hab ↦ (hγ.1 a b hab).continuousOn
  refine ⟨fun a b hab ↦ IsFutureCausalCurveOn.comp_localDiffeomorph hρ_loc (hγ.1 a b hab),
    not_tendsto_atTop_of_isCoveringMap hρ_cov hcont hγ.2.1,
    not_tendsto_atBot_of_isCoveringMap hρ_cov hcont hγ.2.2⟩

/-- Projection of inextendible locally Lipschitz future-pointing causal curves along a covering
smooth local diffeomorphism when the domain model with corners is boundaryless. -/
theorem IsInextendibleLipFutureCausalCurve.comp_coveringMap [I₁.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)} {τ : TimeOrientation g}
    {ρ : M₁ → M₂} (hρ_cov : IsCoveringMap ρ) (hρ_loc : IsLocalDiffeomorph I₁ I₂ ∞ ρ)
    {γtilde : ℝ → M₁}
    (hγ : IsInextendibleLipFutureCausalCurve (pullbackTimeOrientation τ hρ_loc) γtilde) :
    IsInextendibleLipFutureCausalCurve τ (ρ ∘ γtilde) := by
  rw [isInextendibleLipFutureCausalCurve_iff] at hγ ⊢
  have hcont : Continuous γtilde :=
    continuous_of_forall_continuousOn_Icc fun a b hab ↦ (hγ.1 a b hab).continuousOn
  refine ⟨fun a b hab ↦ IsLipFutureCausalCurveOn.comp_localDiffeomorph hρ_loc (hγ.1 a b hab),
    not_tendsto_atTop_of_isCoveringMap hρ_cov hcont hγ.2.1,
    not_tendsto_atBot_of_isCoveringMap hρ_cov hcont hγ.2.2⟩

end InextendibleCovering

/-- Every fiber `ρ ⁻¹' {x}` of a topological covering map `ρ : M₁ → M₂` from a connected space
`M₁` onto a second-countable space `M₂` is countable. -/
theorem IsCoveringMap.countable_preimage_singleton_of_connected
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂]
    [SecondCountableTopology M₂] [ConnectedSpace M₁]
    {ρ : M₁ → M₂} (hρ : IsCoveringMap ρ) (x : M₂) :
    Countable (ρ ⁻¹' {x}) := by
  obtain ⟨ℬ, hℬ_cnt, _, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis M₂
  let isGood (B : Set M₂) : Prop :=
    B ∈ ℬ ∧ IsOpen B ∧ ∃ y : M₂,
      DiscreteTopology (ρ ⁻¹' {y}) ∧
      ∃ H : ρ ⁻¹' B ≃ₜ B × (ρ ⁻¹' {y}), ∀ z, (H z).1.1 = ρ z
  let ℐ := {B : Set M₂ // isGood B}
  have hℐ_cnt : Countable ℐ := by
    have hinj : Function.Injective (fun B : ℐ ↦ (⟨B.1, B.2.1⟩ : ℬ)) := fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : ℬ → Set M₂) h)
    have _ : Countable ℬ := hℬ_cnt.to_subtype
    exact hinj.countable
  have hcover : ∀ y : M₂, ∃ B : ℐ, y ∈ B.1 := by
    intro y
    obtain ⟨hdisc, U, hyU, hU, _, H, hH⟩ := hρ y
    obtain ⟨B, hB_mem, hyB, hBU⟩ := hℬ_basis.isOpen_iff.mp hU y hyU
    have hB_open : IsOpen B := hℬ_basis.isOpen hB_mem
    have hB_symm (b : B × (ρ ⁻¹' {y})) : ρ (H.symm (⟨b.1.1, hBU b.1.2⟩, b.2)).1 ∈ B := by
      have h1 := hH (H.symm (⟨b.1.1, hBU b.1.2⟩, b.2))
      rw [H.apply_symm_apply] at h1; rw [← h1]; exact b.1.2
    let H_B : ρ ⁻¹' B ≃ₜ B × (ρ ⁻¹' {y}) :=
      { toFun := fun z ↦ (⟨ρ z.1, z.2⟩, (H ⟨z.1, hBU z.2⟩).2)
        invFun := fun b ↦ ⟨(H.symm (⟨b.1.1, hBU b.1.2⟩, b.2)).1, hB_symm b⟩
        left_inv := fun z ↦ Subtype.ext <| by
          have hpair : (⟨ρ z.1, hBU z.2⟩, (H ⟨z.1, hBU z.2⟩).2) = H ⟨z.1, hBU z.2⟩ :=
            Prod.ext (Subtype.ext (hH ⟨z.1, hBU z.2⟩).symm) rfl
          exact (congrArg (fun w ↦ (H.symm w).1) hpair).trans (congrArg Subtype.val (H.left_inv _))
        right_inv := fun b ↦ Prod.ext (Subtype.ext <| by
          have h1 := hH (H.symm (⟨b.1.1, hBU b.1.2⟩, b.2))
          rw [H.apply_symm_apply] at h1; exact h1.symm) (by
          change (H ⟨(H.symm (⟨b.1.1, hBU b.1.2⟩, b.2)).1, _⟩).2 = b.2
          have hsub : (⟨(H.symm (⟨b.1.1, hBU b.1.2⟩, b.2)).1, hBU (hB_symm b)⟩ : ρ ⁻¹' U) =
              H.symm (⟨b.1.1, hBU b.1.2⟩, b.2) := by ext; rfl
          rw [hsub, H.apply_symm_apply])
        continuous_toFun := ((hρ.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp (H.continuous.comp (continuous_subtype_val.subtype_mk _)))
        continuous_invFun := Continuous.subtype_mk
          (continuous_subtype_val.comp (H.symm.continuous.comp
            (((continuous_subtype_val.comp continuous_fst).subtype_mk fun b ↦ hBU b.1.2).prodMk
              continuous_snd))) hB_symm }
    exact ⟨⟨B, hB_mem, hB_open, y, hdisc, H_B, fun _ ↦ rfl⟩, hyB⟩
  obtain ⟨base, hbase⟩ := Classical.axiomOfChoice fun B : ℐ ↦ B.2.2.2
  have disc (B : ℐ) : DiscreteTopology (ρ ⁻¹' {base B}) := (hbase B).1
  obtain ⟨equiv, hequiv⟩ := Classical.axiomOfChoice fun B : ℐ ↦ (hbase B).2
  let P := Σ B : ℐ, ρ ⁻¹' {base B}
  let sheet (p : P) : Set M₁ :=
    {z : M₁ | ∃ hz : ρ z ∈ p.1.1, (equiv p.1 ⟨z, hz⟩).2 = p.2}
  have hopen_sheet (p : P) : IsOpen (sheet p) := by
    let _ := disc p.1
    have hpre : IsOpen (ρ ⁻¹' p.1.1) := p.1.2.2.1.preimage hρ.continuous
    have hsub : IsOpen {z : ρ ⁻¹' p.1.1 | (equiv p.1 z).2 = p.2} :=
      (isOpen_discrete {p.2}).preimage (continuous_snd.comp (equiv p.1).continuous)
    have himg : sheet p = Subtype.val '' {z : ρ ⁻¹' p.1.1 | (equiv p.1 z).2 = p.2} := by
      ext z; constructor
      · rintro ⟨hz, h⟩; exact ⟨⟨z, hz⟩, h, rfl⟩
      · rintro ⟨w, h, rfl⟩; exact ⟨w.2, h⟩
    rw [himg]; exact hpre.isOpenMap_subtype_val _ hsub
  have hsep_sheet (p : P) : TopologicalSpace.SeparableSpace (sheet p) := by
    have heS_symm (b : p.1.1) : ρ ((equiv p.1).symm (b, p.2)).1 ∈ p.1.1 := by
      have h1 := hequiv p.1 ((equiv p.1).symm (b, p.2))
      rw [(equiv p.1).apply_symm_apply] at h1; rw [← h1]; exact b.2
    let eS : sheet p ≃ₜ p.1.1 :=
      { toFun := fun z ↦ ⟨ρ z.1, z.2.choose⟩
        invFun := fun b ↦ ⟨((equiv p.1).symm (b, p.2)).1,
          heS_symm b, congrArg Prod.snd ((equiv p.1).apply_symm_apply (b, p.2))⟩
        left_inv := fun z ↦ Subtype.ext <| by
          have hz := z.2.choose
          have hpair : (equiv p.1 ⟨z.1, hz⟩) = (⟨ρ z.1, hz⟩, p.2) :=
            Prod.ext (Subtype.ext (hequiv p.1 ⟨z.1, hz⟩)) z.2.choose_spec
          simpa using (congrArg (fun w ↦ ((equiv p.1).symm w).1) hpair).symm
        right_inv := fun b ↦ Subtype.ext <| by
          have h1 := hequiv p.1 ((equiv p.1).symm (b, p.2))
          rw [(equiv p.1).apply_symm_apply] at h1; exact h1.symm
        continuous_toFun := (hρ.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp
          ((equiv p.1).symm.continuous.comp (continuous_id.prodMk continuous_const)))
          fun b ↦ ⟨heS_symm b, congrArg Prod.snd ((equiv p.1).apply_symm_apply (b, p.2))⟩ }
    have _ : SecondCountableTopology p.1.1 := inferInstance
    have _ : SecondCountableTopology (sheet p) := eS.isEmbedding.secondCountableTopology
    exact TopologicalSpace.SecondCountableTopology.to_separableSpace
  have hmeet_cnt (p : P) (B' : ℐ) :
      {j : ρ ⁻¹' {base B'} | (sheet p ∩ sheet ⟨B', j⟩).Nonempty}.Countable := by
    let _ := hsep_sheet p
    let s : ρ ⁻¹' {base B'} → Set (sheet p) := fun j ↦ Subtype.val ⁻¹' sheet ⟨B', j⟩
    have hdisj : {j : ρ ⁻¹' {base B'} | (sheet p ∩ sheet ⟨B', j⟩).Nonempty}.PairwiseDisjoint s := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro z hz₁ hz₂
      have heq : (equiv B' ⟨z.1, hz₁.1⟩).2 = (equiv B' ⟨z.1, hz₂.1⟩).2 := rfl
      exact hne (hz₁.2.symm.trans (heq.trans hz₂.2))
    refine hdisj.countable_of_isOpen
      (fun j _ ↦ (hopen_sheet ⟨B', j⟩).preimage continuous_subtype_val)
      fun j ⟨z, hzp, hzB'⟩ ↦ ⟨⟨z, hzp⟩, hzB'⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M₁)
  obtain ⟨B₀, hx₀B₀⟩ := hcover (ρ x₀)
  let p₀ : P := ⟨B₀, (equiv B₀ ⟨x₀, hx₀B₀⟩).2⟩
  let R : ℕ → Set P :=
    Nat.rec {p₀} fun _ Rm ↦ {q : P | ∃ p ∈ Rm, (sheet p ∩ sheet q).Nonempty}
  have hR_cnt : ∀ m : ℕ, (R m).Countable := by
    intro m; induction m with
    | zero => exact countable_singleton p₀
    | succ m ihm =>
      have hsub : R (m + 1) =
          ⋃ p ∈ R m, ⋃ B' : ℐ,
            Sigma.mk B' '' {j : ρ ⁻¹' {base B'} | (sheet p ∩ sheet ⟨B', j⟩).Nonempty} := by
        ext ⟨B', j⟩
        simp only [R, mem_ofPred_eq, mem_iUnion, mem_image, exists_prop]
        refine ⟨fun ⟨p, hp, hne⟩ ↦ ⟨p, hp, B', j, hne, rfl⟩, fun ⟨p, hp, B'', j', hne, hmk⟩ ↦ ?_⟩
        cases hmk; exact ⟨p, hp, hne⟩
      rw [hsub]; exact ihm.biUnion fun p _ ↦ countable_iUnion fun B' ↦ (hmeet_cnt p B').image _
  let R_all : Set P := ⋃ m : ℕ, R m
  have hR_all_cnt : R_all.Countable := countable_iUnion hR_cnt
  let W : Set M₁ := ⋃ p ∈ R_all, sheet p
  have hW_open : IsOpen W := isOpen_biUnion fun p _ ↦ hopen_sheet p
  have hW_closed : IsClosed W := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨B, hyB⟩ := hcover (ρ y)
    let q : P := ⟨B, (equiv B ⟨y, hyB⟩).2⟩
    refine Filter.mem_of_superset ((hopen_sheet q).mem_nhds ⟨hyB, rfl⟩) fun z hzq hzW ↦ ?_
    rw [mem_iUnion₂] at hzW; obtain ⟨p, hp_all, hzp⟩ := hzW
    rw [mem_iUnion] at hp_all; obtain ⟨m, hpm⟩ := hp_all
    exact hy (mem_biUnion (mem_iUnion.mpr ⟨m + 1, ⟨p, hpm, z, hzp, hzq⟩⟩) ⟨hyB, rfl⟩)
  have hW_univ : W = univ :=
    IsClopen.eq_univ ⟨hW_closed, hW_open⟩ ⟨x₀, mem_biUnion (mem_iUnion.mpr ⟨0, rfl⟩) ⟨hx₀B₀, rfl⟩⟩
  obtain ⟨Bx, hxBx⟩ := hcover x
  have hmemBx (z : ρ ⁻¹' {x}) : ρ z.1 ∈ Bx.1 := (mem_singleton_iff.mp z.2).symm ▸ hxBx
  let φ : ρ ⁻¹' {x} → R_all := fun z ↦
    ⟨⟨Bx, (equiv Bx ⟨z.1, hmemBx z⟩).2⟩, by
      have hzW : z.1 ∈ W := hW_univ ▸ mem_univ z.1
      rw [mem_iUnion₂] at hzW; obtain ⟨p, hp_all, hzp⟩ := hzW
      rw [mem_iUnion] at hp_all; obtain ⟨m, hpm⟩ := hp_all
      exact mem_iUnion.mpr ⟨m + 1, p, hpm, z.1, hzp, ⟨hmemBx z, rfl⟩⟩⟩
  have hφ_inj : Function.Injective φ := by
    intro z₁ z₂ h
    have hp' : (equiv Bx ⟨z₁.1, hmemBx z₁⟩).2 = (equiv Bx ⟨z₂.1, hmemBx z₂⟩).2 :=
      eq_of_heq (Sigma.ext_iff.mp (congrArg Subtype.val h)).2
    have hfst : (equiv Bx ⟨z₁.1, hmemBx z₁⟩).1 = (equiv Bx ⟨z₂.1, hmemBx z₂⟩).1 :=
      Subtype.ext <| by rw [hequiv Bx, hequiv Bx, z₁.2, z₂.2]
    exact Subtype.ext <| congrArg (Subtype.val : ρ ⁻¹' Bx.1 → M₁)
      ((equiv Bx).injective (Prod.ext hfst hp'))
  have _ : Countable R_all := hR_all_cnt.to_subtype
  exact hφ_inj.countable

/-- Every connected topological covering space over a second-countable base is second-countable. -/
theorem IsCoveringMap.secondCountableTopology_of_connected
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂]
    [SecondCountableTopology M₂] [ConnectedSpace M₁]
    {ρ : M₁ → M₂} (hρ : IsCoveringMap ρ) :
    SecondCountableTopology M₁ :=
  hρ.secondCountableTopology (IsCoveringMap.countable_preimage_singleton_of_connected hρ)

end CoveringPermanence

/-! ### 3. The Chernov--Rudyak Universal Cover Theorem -/

section ChernovRudyak

section CauchyPreimage

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

/-- The preimage of any Cauchy surface along a covering smooth local diffeomorphism is a Cauchy
surface for the pullback spacetime. -/
theorem IsCauchySurface.preimage_coveringMap
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)} {τ : TimeOrientation g}
    {ρ : M₁ → M₂} (hρ_cov : IsCoveringMap ρ) (hρ_loc : IsLocalDiffeomorph I₁ I₂ ∞ ρ)
    {S : Set M₂} (hS : IsCauchySurface τ S) :
    IsCauchySurface (pullbackTimeOrientation τ hρ_loc) (ρ ⁻¹' S) := by
  rw [isCauchySurface_iff] at hS ⊢
  intro γtilde hγtilde
  simpa only [mem_preimage, Function.comp_apply] using
    hS (ρ ∘ γtilde) (IsInextendibleFutureCausalCurve.comp_coveringMap hρ_cov hρ_loc hγtilde)

/-- The preimage of any Lipschitz Cauchy surface along a covering smooth local diffeomorphism with
boundaryless domain model is a Lipschitz Cauchy surface for the pullback spacetime. -/
theorem IsLipCauchySurface.preimage_coveringMap [I₁.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)} {τ : TimeOrientation g}
    {ρ : M₁ → M₂} (hρ_cov : IsCoveringMap ρ) (hρ_loc : IsLocalDiffeomorph I₁ I₂ ∞ ρ)
    {S : Set M₂} (hS : IsLipCauchySurface τ S) :
    IsLipCauchySurface (pullbackTimeOrientation τ hρ_loc) (ρ ⁻¹' S) := by
  rw [isLipCauchySurface_iff] at hS ⊢
  intro γtilde hγtilde
  simpa only [mem_preimage, Function.comp_apply] using
    hS (ρ ∘ γtilde) (IsInextendibleLipFutureCausalCurve.comp_coveringMap hρ_cov hρ_loc hγtilde)

end CauchyPreimage

section CoveringGlobalHyperbolicity

section BaseIff

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- In a Hausdorff boundaryless Lorentzian manifold with compact causal diamonds `causalSegment τ`,
the locally Lipschitz causal relation agrees with the piecewise-smooth causal relation. -/
theorem lipCausalLe_iff_causalLe_of_isCompact_causalSegment [T2Space X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} (hcomp : ∀ u v : X, IsCompact (causalSegment τ u v))
    (x y : X) :
    LipCausalLe τ x y ↔ CausalLe τ x y := by
  refine ⟨fun hxy ↦ ?_, CausalLe.lipCausalLe⟩
  have hclosed : IsClosed {z : X | CausalLe τ z y} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨p_seq, hp, -, -⟩ := exists_chronoLt_past_seq hg τ z
    let U : Set X := {w : X | ChronoLt τ (p_seq 0) w} \ causalSegment τ (p_seq 0) y
    have hU_open : IsOpen U :=
      (isOpen_chronoFuture hg τ (p_seq 0)).sdiff (hcomp (p_seq 0) y).isClosed
    have hz_U : z ∈ U := ⟨hp 0, fun hmem ↦ hz ((mem_causalSegment_iff _ _ _ _).mp hmem).2⟩
    refine Filter.mem_of_superset (hU_open.mem_nhds hz_U) fun w hw hle ↦ hw.2 ?_
    exact (mem_causalSegment_iff _ _ _ _).mpr ⟨hw.1.causalLe, hle⟩
  obtain ⟨q_seq, hq_ch, -, hq_tend⟩ := exists_chronoLt_past_seq hg τ x
  exact hclosed.mem_of_tendsto hq_tend
    (Eventually.of_forall fun m ↦ ((hq_ch m).trans_lipCausalLe hg hxy).causalLe)

end BaseIff

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H₂ X] [IsManifold I₂ ∞ X]

/-- Connected covering pullbacks of globally hyperbolic spacetimes are Lipschitz globally
hyperbolic. -/
theorem isLipGloballyHyperbolic_pullback_of_coveringMap
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [ConnectedSpace M₁] [T2Space X] [SecondCountableTopology X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := X)} {τ : TimeOrientation g}
    (hgh : IsGloballyHyperbolic n g τ)
    {ρ : M₁ → X} (hρ_cov : IsCoveringMap ρ) (hρ_loc : IsLocalDiffeomorph I₁ I₂ ∞ ρ) :
    IsLipGloballyHyperbolic n (pullbackMetric g hρ_loc) (pullbackTimeOrientation τ hρ_loc) := by
  have _ : T2Space M₁ := hρ_cov.t2Space
  have _ : SecondCountableTopology M₁ := IsCoveringMap.secondCountableTopology_of_connected hρ_cov
  have hgh_lip : IsLipGloballyHyperbolic n g τ :=
    isLipGloballyHyperbolic_of_isGloballyHyperbolic hgh
  have hbase_causal : IsLipCausalSpacetime τ := ((isLipGloballyHyperbolic_iff _ _ _).mp hgh_lip).2.1
  obtain ⟨τ₀, hτ₀⟩ := exists_isCauchyTimeFunction_of_isLipGloballyHyperbolic hgh_lip
  let τtilde := pullbackTimeOrientation τ hρ_loc
  let τ₀_tilde : M₁ → ℝ := τ₀ ∘ ρ
  have htf : IsTimeFunction τtilde τ₀_tilde := by
    rw [isTimeFunction_iff]
    refine ⟨hτ₀.isTimeFunction.continuous.comp hρ_cov.continuous, fun p q hpq hne ↦ ?_⟩
    rcases (lipCausalLe_iff _ p q).mp hpq with rfl | ⟨γ, a, b, hγ, rfl, rfl⟩
    · exact absurd rfl hne
    · have hρ_ne : ρ (γ a) ≠ ρ (γ b) := by
        intro heq
        have hconst : ∀ s ∈ Icc a b, ρ (γ s) = ρ (γ a) := by
          intro s hs
          have hp_s : LipCausalLe τ (ρ (γ a)) (ρ (γ s)) := by
            rcases eq_or_lt_of_le hs.1 with rfl | has
            · exact .refl τ _
            · exact lipCausalLe_comp_of_localDiffeomorph hρ_loc
                ((lipCausalLe_iff _ _ _).mpr (Or.inr ⟨γ, a, s, hγ.mono le_rfl has hs.2, rfl, rfl⟩))
          have hs_q : LipCausalLe τ (ρ (γ s)) (ρ (γ b)) := by
            rcases eq_or_lt_of_le hs.2 with rfl | hsb
            · exact .refl τ _
            · exact lipCausalLe_comp_of_localDiffeomorph hρ_loc
                ((lipCausalLe_iff _ _ _).mpr (Or.inr ⟨γ, s, b, hγ.mono hs.1 hsb le_rfl, rfl, rfl⟩))
          exact (isLipCausalSpacetime_iff τ).mp hbase_causal (ρ (γ s)) (ρ (γ a)) (heq ▸ hs_q) hp_s
        have hγ_eq : γ a = γ b := hρ_cov.constOn_of_comp isPreconnected_Icc hγ.continuousOn
          (fun s hs s' hs' ↦ (hconst s hs).trans (hconst s' hs').symm)
          (left_mem_Icc.mpr hγ.lt.le) (right_mem_Icc.mpr hγ.lt.le)
        exact hne hγ_eq
      exact hτ₀.isTimeFunction.lt_of_lipCausalLe_ne
        (lipCausalLe_comp_of_localDiffeomorph hρ_loc hpq) hρ_ne
  have hct : IsCauchyTimeFunction τtilde τ₀_tilde :=
    (isCauchyTimeFunction_iff _ _).mpr
      ⟨htf, fun s ↦ IsLipCauchySurface.preimage_coveringMap hρ_cov hρ_loc
        (((isCauchyTimeFunction_iff _ _).mp hτ₀).2 s)⟩
  exact isLipGloballyHyperbolic_of_isCauchyTimeFunction
    (isLorentzianMetric_pullbackMetric ((isGloballyHyperbolic_iff _ _ _).mp hgh).1 hρ_loc) hct

/-- **Global hyperbolicity of connected covering spacetimes**: if `(X, g, τ)` is a globally
hyperbolic smooth Lorentzian spacetime on a Hausdorff second-countable boundaryless manifold and
`ρ : M₁ → X` is a covering smooth local diffeomorphism from a connected boundaryless smooth
manifold `M₁`, then `(M₁, ρ^* g, ρ^* τ)` is globally hyperbolic of signature `(n, 1)`. -/
theorem isGloballyHyperbolic_pullback_of_coveringMap
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [ConnectedSpace M₁] [T2Space X] [SecondCountableTopology X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := X)} {τ : TimeOrientation g}
    (hgh : IsGloballyHyperbolic n g τ)
    {ρ : M₁ → X} (hρ_cov : IsCoveringMap ρ) (hρ_loc : IsLocalDiffeomorph I₁ I₂ ∞ ρ) :
    IsGloballyHyperbolic n (pullbackMetric g hρ_loc) (pullbackTimeOrientation τ hρ_loc) := by
  let gtilde := pullbackMetric g hρ_loc
  let τtilde := pullbackTimeOrientation τ hρ_loc
  have hgh_lip : IsLipGloballyHyperbolic n gtilde τtilde :=
    isLipGloballyHyperbolic_pullback_of_coveringMap hgh hρ_cov hρ_loc
  have hbase_lip : IsLipGloballyHyperbolic n g τ :=
    isLipGloballyHyperbolic_of_isGloballyHyperbolic hgh
  obtain ⟨hlor, _, hcomp⟩ := (isGloballyHyperbolic_iff _ _ _).mp hgh
  obtain ⟨hlor_lip, hcausal_lip, hcomp_lip⟩ := (isLipGloballyHyperbolic_iff _ _ _).mp hgh_lip
  have heq : ∀ x y : M₁, LipCausalLe τtilde x y ↔ CausalLe τtilde x y := by
    intro x y
    refine ⟨fun hxy ↦ ?_, CausalLe.lipCausalLe⟩
    rcases (lipCausalLe_iff _ x y).mp hxy with rfl | ⟨γtilde, a, b, hγ, rfl, rfl⟩
    · exact .refl τtilde _
    · have hab : a < b := hγ.lt
      have hex_cover : ∀ s : Icc a b,
          ∃ (U : Set X) (Vtilde : Set M₁) (p q : X) (σ : X → M₁) (B : Set ℝ),
            IsOpen U ∧ IsOpen B ∧ s.1 ∈ B ∧
            MapsTo σ U Vtilde ∧ (∀ z ∈ U, ρ (σ z) = z) ∧ ContinuousOn σ U ∧
            (∀ u ∈ Vtilde, ∀ v ∈ Vtilde, ρ u = ρ v → u = v) ∧
            (∀ z, ChronoLt τ p z → ChronoLt τ z q → z ∈ U) ∧
            (∀ t ∈ B ∩ Icc a b,
              γtilde t ∈ Vtilde ∧ ChronoLt τ p (ρ (γtilde t)) ∧ ChronoLt τ (ρ (γtilde t)) q) := by
        intro s
        classical
        obtain ⟨hdisc, U, hsU, hU, hρU, H, hH⟩ := hρ_cov (ρ (γtilde s.1))
        obtain ⟨p, q, hp, hq, hseg⟩ :=
          exists_small_lipCausalSegment hbase_lip (ρ (γtilde s.1)) (hU.mem_nhds hsU)
        let α := (H ⟨γtilde s.1, hsU⟩).2
        let Vtilde : Set M₁ := {z : M₁ | ∃ hz : ρ z ∈ U, (H ⟨z, hz⟩).2 = α}
        have hVtilde_open : IsOpen Vtilde := by
          let _ := hdisc
          have hsub : IsOpen {z : ρ ⁻¹' U | (H z).2 = α} :=
            (isOpen_discrete {α}).preimage (continuous_snd.comp H.continuous)
          have himg : Vtilde = Subtype.val '' {z : ρ ⁻¹' U | (H z).2 = α} := by
            ext z
            exact ⟨fun ⟨hz, h⟩ ↦ ⟨⟨z, hz⟩, h, rfl⟩, fun ⟨⟨_, hw⟩, h, hweq⟩ ↦ hweq ▸ ⟨hw, h⟩⟩
          rw [himg]; exact hρU.isOpenMap_subtype_val _ hsub
        let σ : X → M₁ := fun z ↦ if hz : z ∈ U then (H.symm (⟨z, hz⟩, α)).1 else γtilde s.1
        have hleft : ∀ z ∈ U, ρ (σ z) = z := fun z hz ↦ by
          have hσz : σ z = (H.symm (⟨z, hz⟩, α)).1 := dite_eq_left hz
          rw [hσz]; have := (hH (H.symm (⟨z, hz⟩, α))).symm
          rw [H.apply_symm_apply] at this; exact this
        have hmaps : MapsTo σ U Vtilde := fun z hz ↦ by
          have hρσ : ρ (σ z) = z := hleft z hz
          have hz_pre : ρ (σ z) ∈ U := by rw [hρσ]; exact hz
          have hσz : σ z = (H.symm (⟨z, hz⟩, α)).1 := dite_eq_left hz
          refine ⟨hz_pre, ?_⟩
          have hpair : (⟨σ z, hz_pre⟩ : ρ ⁻¹' U) = H.symm (⟨z, hz⟩, α) := Subtype.ext hσz
          rw [hpair, H.apply_symm_apply]
        have hcont : ContinuousOn σ U := by
          have hcont_sub : Continuous (fun z : U ↦ (H.symm (z, α)).1) :=
            continuous_subtype_val.comp
              (H.symm.continuous.comp (continuous_id.prodMk continuous_const))
          have hσz (z : U) : σ z.1 = (H.symm (z, α)).1 := dite_eq_left z.2
          rw [continuousOn_iff_continuous_domRestrict]
          exact hcont_sub.congr fun z ↦ (hσz z).symm
        have hinj : ∀ u ∈ Vtilde, ∀ v ∈ Vtilde, ρ u = ρ v → u = v := by
          rintro u ⟨huU, huα⟩ v ⟨hvU, hvα⟩ huv
          have hpair : H ⟨u, huU⟩ = H ⟨v, hvU⟩ :=
            Prod.ext (Subtype.ext (by rw [hH, hH, huv])) (huα.trans hvα.symm)
          exact congrArg Subtype.val (H.injective hpair)
        let W : Set X := {z : X | ChronoLt τ p z ∧ ChronoLt τ z q}
        have hW_open : IsOpen W :=
          (isOpen_chronoFuture hlor τ p).inter (isOpen_chronoPast hlor τ q)
        let Otilde : Set M₁ := Vtilde ∩ ρ ⁻¹' W
        have hOtilde_open : IsOpen Otilde := hVtilde_open.inter (hW_open.preimage hρ_cov.continuous)
        have hs_Otilde : γtilde s.1 ∈ Otilde := ⟨⟨hsU, rfl⟩, hp, hq⟩
        obtain ⟨B, hB_open, hsB, hB_sub⟩ :=
          continuousOn_iff.mp hγ.continuousOn s.1 s.2 Otilde hOtilde_open hs_Otilde
        refine ⟨U, Vtilde, p, q, σ, B, hU, hB_open, hsB, hmaps, hleft, hcont, hinj,
          fun z hpz hzq ↦ hseg ((mem_lipCausalSegment_iff _ _ _ _).mpr
            ⟨hpz.causalLe.lipCausalLe, hzq.causalLe.lipCausalLe⟩),
          fun t ⟨htB, htIcc⟩ ↦ ⟨(hB_sub ⟨htB, htIcc⟩).1, (hB_sub ⟨htB, htIcc⟩).2.1,
            (hB_sub ⟨htB, htIcc⟩).2.2⟩⟩
      choose U Vtilde p q σ B hU_open hB_open hsB hmaps hleft hcont hinj hW_U hB_mem using
        hex_cover
      obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
        (fun s ↦ hB_open s) (fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, hsB ⟨t, ht⟩⟩)
      obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hstep_lt : (b - a) / ((m : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ hm1_pos]; have := (div_lt_iff₀ hδ_pos).mp hm; linarith
      let pt (i : ℕ) : ℝ := a + (i : ℝ) * ((b - a) / ((m : ℝ) + 1))
      have hpt_mono : ∀ i : ℕ, pt i < pt (i + 1) := fun i ↦ by
        simp only [pt, Nat.cast_add, Nat.cast_one]
        have hstep_pos : 0 < (b - a) / ((m : ℝ) + 1) := div_pos (sub_pos.mpr hab) hm1_pos; linarith
      have hpt_mem : ∀ i ≤ m + 1, pt i ∈ Icc a b := fun i hi ↦ by
        have hhi : (i : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hi
        have hstep_nonneg : 0 ≤ (b - a) / ((m : ℝ) + 1) :=
          div_nonneg (sub_pos.mpr hab).le hm1_pos.le
        refine ⟨?_, ?_⟩
        · simp only [pt]; nlinarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg i]
        · simp only [pt]
          calc a + (i : ℝ) * ((b - a) / ((m : ℝ) + 1))
              ≤ a + ((m : ℝ) + 1) * ((b - a) / ((m : ℝ) + 1)) := by gcongr
            _ = b := by field_simp [hm1_pos.ne']; ring
      have hstep_causal : ∀ i ≤ m, CausalLe τtilde (γtilde (pt i)) (γtilde (pt (i + 1))) := by
        intro i hi
        have hpi_Icc := hpt_mem i (by omega)
        have hpi1_Icc := hpt_mem (i + 1) (by omega)
        obtain ⟨s, hs⟩ := hleb (pt i) hpi_Icc
        have hIcc_B : Icc (pt i) (pt (i + 1)) ⊆ B s := fun t ht ↦ hs <| by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          calc t - pt i ≤ pt (i + 1) - pt i := sub_le_sub_right ht.2 (pt i)
            _ = (b - a) / ((m : ℝ) + 1) := by simp only [pt, Nat.cast_add, Nat.cast_one]; ring
            _ < δ := hstep_lt
        have hi_mem := hB_mem s (pt i) ⟨hIcc_B (left_mem_Icc.mpr (hpt_mono i).le), hpi_Icc⟩
        have hi1_mem := hB_mem s (pt (i + 1)) ⟨hIcc_B (right_mem_Icc.mpr (hpt_mono i).le), hpi1_Icc⟩
        have hγ_sub : IsLipFutureCausalCurveOn τtilde γtilde (pt i) (pt (i + 1)) :=
          hγ.mono hpi_Icc.1 (hpt_mono i) hpi1_Icc.2
        have hbase_lip_le : LipCausalLe τ (ρ (γtilde (pt i))) (ρ (γtilde (pt (i + 1)))) :=
          lipCausalLe_comp_of_localDiffeomorph hρ_loc
            ((lipCausalLe_iff _ _ _).mpr (Or.inr ⟨γtilde, pt i, pt (i + 1), hγ_sub, rfl, rfl⟩))
        have hbase_le : CausalLe τ (ρ (γtilde (pt i))) (ρ (γtilde (pt (i + 1)))) :=
          (lipCausalLe_iff_causalLe_of_isCompact_causalSegment hlor hcomp _ _).mp
            hbase_lip_le
        rcases (causalLe_iff _ _ _).mp hbase_le with hsame | ⟨α, c, d, hα, hαc, hαd⟩
        · rw [hinj s _ hi_mem.1 _ hi1_mem.1 hsame]; exact .refl τtilde _
        · have hα_U : MapsTo α (Icc c d) (U s) := fun r hr ↦ by
            have hcr : LipCausalLe τ (ρ (γtilde (pt i))) (α r) := by
              rcases eq_or_lt_of_le hr.1 with rfl | hlt
              · rw [hαc]; exact .refl τ _
              · exact ((causalLe_iff _ _ _).mpr
                  (Or.inr ⟨α, c, r, hα.mono le_rfl hlt hr.2, hαc, rfl⟩)).lipCausalLe
            have hrd : LipCausalLe τ (α r) (ρ (γtilde (pt (i + 1)))) := by
              rcases eq_or_lt_of_le hr.2 with rfl | hlt
              · rw [hαd]; exact .refl τ _
              · exact ((causalLe_iff _ _ _).mpr
                  (Or.inr ⟨α, r, d, hα.mono hr.1 hlt le_rfl, rfl, hαd⟩)).lipCausalLe
            exact hW_U s (α r) (hi_mem.2.1.trans_lipCausalLe hlor hcr)
              (Lorentzian.LipCausalLe.trans_chronoLt hlor hrd hi1_mem.2.2)
          have hlift := isFutureCausalCurveOn_localSheetLift hρ_loc (hU_open s)
            (hleft s) (hcont s) hα hα_U (fun _ _ ↦ rfl)
          have hstart : σ s (α c) = γtilde (pt i) := by
            have hmemU : α c ∈ U s := hα_U (left_mem_Icc.mpr hα.lt.le)
            refine hinj s _ (hmaps s hmemU) _ hi_mem.1 ?_; rw [hleft s _ hmemU, hαc]
          have hend : σ s (α d) = γtilde (pt (i + 1)) := by
            have hmemU : α d ∈ U s := hα_U (right_mem_Icc.mpr hα.lt.le)
            refine hinj s _ (hmaps s hmemU) _ hi1_mem.1 ?_; rw [hleft s _ hmemU, hαd]
          exact (causalLe_iff _ _ _).mpr (Or.inr ⟨σ s ∘ α, c, d, hlift, hstart, hend⟩)
      have hchain : ∀ k ≤ m + 1, CausalLe τtilde (γtilde (pt 0)) (γtilde (pt k)) := fun k _ ↦ by
        induction k with
        | zero => exact .refl τtilde _
        | succ k ihk => exact (ihk (by omega)).trans (hstep_causal k (by omega))
      have hpt0 : pt 0 = a := by simp [pt]
      have hptm1 : pt (m + 1) = b := by
        simp only [pt, Nat.cast_add, Nat.cast_one]; field_simp [hm1_pos.ne']; ring
      simpa only [hpt0, hptm1] using hchain (m + 1) le_rfl
  have hseg_eq : ∀ x y : M₁, causalSegment τtilde x y = lipCausalSegment τtilde x y := fun x y ↦ by
    ext z; simp only [mem_causalSegment_iff, mem_lipCausalSegment_iff, heq]
  rw [isGloballyHyperbolic_iff]
  refine ⟨hlor_lip, hcausal_lip.isCausalSpacetime, fun x y ↦ ?_⟩
  rw [hseg_eq]; exact hcomp_lip x y

/-- **Chernov--Rudyak Universal Cover Theorem (general universal covering map)**: pulling back a
Hausdorff second-countable boundaryless globally hyperbolic Lorentzian spacetime `(X, g, τ)` along
a covering smooth local diffeomorphism from a simply connected boundaryless smooth manifold `M₁`
yields a connected, simply connected, Hausdorff, second-countable, boundaryless globally hyperbolic
Lorentzian spacetime in which every Cauchy surface preimage is a Cauchy surface. -/
theorem chernovRudyak_universalCover
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [SimplyConnectedSpace M₁] [T2Space X] [SecondCountableTopology X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := X)} {τ : TimeOrientation g}
    (hgh : IsGloballyHyperbolic n g τ)
    {ρ : M₁ → X} (hρ_cov : IsCoveringMap ρ) (hρ_loc : IsLocalDiffeomorph I₁ I₂ ∞ ρ) :
    ConnectedSpace M₁ ∧ SimplyConnectedSpace M₁ ∧ T2Space M₁ ∧ SecondCountableTopology M₁ ∧
      BoundarylessManifold I₁ M₁ ∧
      IsGloballyHyperbolic n (pullbackMetric g hρ_loc) (pullbackTimeOrientation τ hρ_loc) ∧
      (∀ S : Set X, IsCauchySurface τ S →
        IsCauchySurface (pullbackTimeOrientation τ hρ_loc) (ρ ⁻¹' S)) ∧
      (∀ S : Set X, IsLipCauchySurface τ S →
        IsLipCauchySurface (pullbackTimeOrientation τ hρ_loc) (ρ ⁻¹' S)) := by
  have _ : ConnectedSpace M₁ := PathConnectedSpace.connectedSpace
  have _ : T2Space M₁ := hρ_cov.t2Space
  have _ : SecondCountableTopology M₁ := IsCoveringMap.secondCountableTopology_of_connected hρ_cov
  have _ : BoundarylessManifold I₁ M₁ := inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    isGloballyHyperbolic_pullback_of_coveringMap hgh hρ_cov hρ_loc,
    fun _ hS ↦ IsCauchySurface.preimage_coveringMap hρ_cov hρ_loc hS,
    fun _ hS ↦ IsLipCauchySurface.preimage_coveringMap hρ_cov hρ_loc hS⟩

/-- **Chernov--Rudyak Universal Cover Theorem (canonical universal cover construction)**: for any
basepoint `x₀ : X` of a connected Hausdorff second-countable boundaryless globally hyperbolic
Lorentzian spacetime `(X, g, τ)`, the canonical universal cover `TauCeti.UniversalCover x₀` with its
pulled-back smooth structure, pullback metric, and pullback time orientation is a connected, simply
connected, Hausdorff, second-countable, boundaryless globally hyperbolic Lorentzian spacetime with
surjective universal covering projection in which every Cauchy surface preimage is a Cauchy surface.
-/
theorem chernovRudyak_canonicalUniversalCover
    [ConnectedSpace X] [T2Space X] [SecondCountableTopology X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := X)} {τ : TimeOrientation g}
    (hgh : IsGloballyHyperbolic n g τ) (x₀ : X) :
    let _ : LocallyPathConnectedSpace X := I₂.locallyPathConnectedSpace_of_chartedSpace X
    let _ : SemilocallySimplyConnectedSpace X := I₂.semilocallySimplyConnectedSpace X
    let ρ : TauCeti.UniversalCover x₀ → X := TauCeti.UniversalCover.proj
    let hρ_loc : IsLocalDiffeomorph I₂ I₂ ∞ ρ :=
      TauCeti.UniversalCover.isLocalDiffeomorph_proj (I := I₂) (n := ∞) x₀
    IsCoveringMap ρ ∧
      Function.Surjective ρ ∧
      ConnectedSpace (TauCeti.UniversalCover x₀) ∧
      SimplyConnectedSpace (TauCeti.UniversalCover x₀) ∧
      T2Space (TauCeti.UniversalCover x₀) ∧
      SecondCountableTopology (TauCeti.UniversalCover x₀) ∧
      BoundarylessManifold I₂ (TauCeti.UniversalCover x₀) ∧
      IsGloballyHyperbolic n (pullbackMetric g hρ_loc) (pullbackTimeOrientation τ hρ_loc) ∧
      (∀ S : Set X, IsCauchySurface τ S →
        IsCauchySurface (pullbackTimeOrientation τ hρ_loc) (ρ ⁻¹' S)) ∧
      (∀ S : Set X, IsLipCauchySurface τ S →
        IsLipCauchySurface (pullbackTimeOrientation τ hρ_loc) (ρ ⁻¹' S)) := by
  intro _ _
  let _ : PathConnectedSpace X := I₂.pathConnectedSpace X
  have hcov : IsCoveringMap (TauCeti.UniversalCover.proj (x₀ := x₀)) :=
    TauCeti.UniversalCover.isCoveringMap x₀
  have hsurj : Function.Surjective (TauCeti.UniversalCover.proj (x₀ := x₀)) := fun y ↦
    Set.mem_range.mp
      (by rw [TauCeti.UniversalCover.range_proj]; exact PathConnectedSpace.joined x₀ y)
  have _ : SimplyConnectedSpace (TauCeti.UniversalCover x₀) := inferInstance
  exact ⟨hcov, hsurj, chernovRudyak_universalCover hgh hcov
    (TauCeti.UniversalCover.isLocalDiffeomorph_proj (I := I₂) (n := ∞) x₀)⟩

end CoveringGlobalHyperbolicity

end ChernovRudyak

/-! ### 4. Non-Vacuity Witness and Converse Sharpness -/

section Witnesses

attribute [local instance] finrank_real_complex_fact'

/-- The **Einstein static cylinder metric** `g_{S¹} ⊕ (-dt²)` on `Circle × ℝ`. -/
def einsteinCylinderMetric :
    ContMDiffNondegenerateMetric (I := (𝓡 1).prod 𝓘(ℝ, ℝ)) (M := Circle × ℝ) :=
  lorentzProdMetric PaperLib.Geometry.GeometricFlow.circleUnitMetric

/-- The canonical future time orientation `∂_t = (0, 1)` on the Einstein static cylinder
`Circle × ℝ`. -/
def einsteinCylinderTimeOrientation : TimeOrientation einsteinCylinderMetric :=
  lorentzProdTimeOrientation PaperLib.Geometry.GeometricFlow.circleUnitMetric

/-- The Einstein static cylinder `(Circle × ℝ, g_{S¹} ⊕ (-dt²), ∂_t)` is a globally hyperbolic
Lorentzian `(1, 1)` spacetime, and the zero-time circle slice `Circle × {0}` is a Cauchy surface.
-/
theorem einsteinCylinder_isGloballyHyperbolic_and_slice_isCauchySurface :
    IsGloballyHyperbolic 1 einsteinCylinderMetric einsteinCylinderTimeOrientation ∧
      IsCauchySurface einsteinCylinderTimeOrientation (range fun z : Circle ↦ (z, (0 : ℝ))) := by
  let g_S1 := PaperLib.Geometry.GeometricFlow.circleUnitMetric
  have hcomp :
      let _ : MetricSpace (WithMetric g_S1) :=
        MetricSpace.ofRiemannianMetric (𝓡 1) (WithMetric g_S1)
      CompleteSpace (WithMetric g_S1) := by
    let _ : MetricSpace (WithMetric g_S1) :=
      MetricSpace.ofRiemannianMetric (𝓡 1) (WithMetric g_S1)
    let _ : CompactSpace (WithMetric g_S1) := (WithMetric.homeomorph g_S1).symm.compactSpace
    exact inferInstance
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hgh : IsGloballyHyperbolic 1 (lorentzProdMetric g_S1) (lorentzProdTimeOrientation g_S1) := by
    simpa only [hrank] using isGloballyHyperbolic_lorentzProd g_S1 hcomp
  exact ⟨hgh, isCauchySurface_lorentzProd_slice g_S1 hcomp 0⟩

private theorem isLocalDiffeomorph_circleExp :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp := fun t₀ ↦
  TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv (s := univ)
    (contMDiff_circleExp (m := ∞)).contMDiffOn
    isOpen_univ (mem_univ t₀) BoundarylessManifold.isInteriorPoint (by simp)
    (TauCeti.injective_mfderiv_circleExp t₀) (by simp [Module.finrank_self])

private theorem circleUnitMetric_inner_curveVelocity_circleExp (θ : ℝ) :
    PaperLib.Geometry.GeometricFlow.circleUnitMetric.inner (Circle.exp θ)
      (curveVelocity (𝓡 1) Circle.exp θ) (curveVelocity (𝓡 1) Circle.exp θ) = 1 := by
  rw [PaperLib.Geometry.GeometricFlow.circleUnitMetric_inner]
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (Circle.exp θ) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1)).mdifferentiableAt one_ne_zero
  have hv : curveVelocity 𝓘(ℝ, ℂ) ((fun z : Circle ↦ (z : ℂ)) ∘ Circle.exp) θ =
      mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (Circle.exp θ)
        (curveVelocity (𝓡 1) Circle.exp θ) := by
    simpa only [curveVelocityWithin_univ] using
      curveVelocityWithin_map hc uniqueDiffWithinAt_univ
        (((contMDiff_circleExp (m := ∞)).mdifferentiable (by simp) θ).mdifferentiableWithinAt)
  have hd : HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp
  have hfun : ((fun z : Circle ↦ (z : ℂ)) ∘ Circle.exp) =
      fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I) := by
    ext r; simp [Circle.coe_exp]
  have hderiv : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (Circle.exp θ)
      (curveVelocity (𝓡 1) Circle.exp θ) = Complex.exp ((θ : ℂ) * Complex.I) * Complex.I := by
    rw [← hv, curveVelocity_eq_deriv, hfun, hd.deriv]
  have hnorm : inner ℝ (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_I, one_pow]
  rw [hderiv]; exact hnorm

private theorem mfderiv_circleExp_apply (θ v : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ v = v • curveVelocity (𝓡 1) Circle.exp θ := by
  have hv : (v : TangentSpace 𝓘(ℝ, ℝ) θ) = v • (1 : TangentSpace 𝓘(ℝ, ℝ) θ) := by
    change v = v * 1; simp
  calc mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ v
      = mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ (v • (1 : TangentSpace 𝓘(ℝ, ℝ) θ)) := congrArg _ hv
    _ = v • curveVelocity (𝓡 1) Circle.exp θ := by rw [map_smul, curveVelocity_apply]; rfl

private theorem circleUnitMetric_inner_mfderiv_circleExp (θ v w : ℝ) :
    PaperLib.Geometry.GeometricFlow.circleUnitMetric.inner (Circle.exp θ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ v)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ w) = v * w := by
  rw [mfderiv_circleExp_apply, mfderiv_circleExp_apply, map_smul, map_smul, smul_apply,
    smul_eq_mul, smul_eq_mul, circleUnitMetric_inner_curveVelocity_circleExp θ]; ring

private theorem curveVelocity_circleExp_translate (t : ℝ) :
    curveVelocity (𝓡 1) (fun s : ℝ ↦ Circle.exp t * Circle.exp s) 0 =
      curveVelocity (𝓡 1) Circle.exp t := by
  have hfun : (fun s : ℝ ↦ Circle.exp t * Circle.exp s) = Circle.exp ∘ (fun s : ℝ ↦ s + t) := by
    ext s; simp only [Function.comp_apply, Circle.exp_add, mul_comm]
  rw [hfun]
  have hcomp := curveVelocity_comp (I := 𝓡 1) (γ := Circle.exp) (φ := fun s : ℝ ↦ s + t)
    (c := (1 : ℝ)) (t := (0 : ℝ)) ((hasDerivAt_id (0 : ℝ)).add_const t)
    ((contMDiff_circleExp (m := ∞)).mdifferentiable (by simp) (0 + t))
  rw [zero_add, one_smul] at hcomp; exact hcomp

/-- Pulling back the Einstein static cylinder along the universal covering map
`ρ(θ, t) = (Circle.exp θ, t)` produces the standard `2`-dimensional Minkowski metric `dx² - dt²`
and time orientation `∂_t = (0, 1)` on `ℝ × ℝ`, which is globally hyperbolic with Cauchy surface
`ρ⁻¹(Circle × {0}) = ℝ × {0}`. -/
theorem einsteinCylinder_pullback_isMinkowski_and_globallyHyperbolic :
    ∃ hρ_loc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map Circle.exp (id : ℝ → ℝ)),
      IsCoveringMap (Prod.map Circle.exp (id : ℝ → ℝ)) ∧
        SimplyConnectedSpace (ℝ × ℝ) ∧
        (∀ (p : ℝ × ℝ) (v w : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p),
          pullbackMetric einsteinCylinderMetric hρ_loc p v w = v.1 * w.1 - v.2 * w.2) ∧
        (∀ p : ℝ × ℝ,
          pullbackTimeOrientation einsteinCylinderTimeOrientation hρ_loc p =
            ((0 : ℝ), (1 : ℝ))) ∧
        IsGloballyHyperbolic 1 (pullbackMetric einsteinCylinderMetric hρ_loc)
          (pullbackTimeOrientation einsteinCylinderTimeOrientation hρ_loc) ∧
        IsCauchySurface (pullbackTimeOrientation einsteinCylinderTimeOrientation hρ_loc)
          (Prod.map Circle.exp (id : ℝ → ℝ) ⁻¹' range (fun z : Circle ↦ (z, (0 : ℝ)))) ∧
        Prod.map Circle.exp (id : ℝ → ℝ) ⁻¹' range (fun z : Circle ↦ (z, (0 : ℝ))) =
          range (fun x : ℝ ↦ (x, (0 : ℝ))) := by
  let ρ : ℝ × ℝ → Circle × ℝ := Prod.map Circle.exp id
  have hρ_cov : IsCoveringMap ρ :=
    Circle.isCoveringMap_exp.prodMap (Homeomorph.refl ℝ).isCoveringMap
  have hρ_loc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ ρ :=
    isLocalDiffeomorph_circleExp.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  have hexp_diff : ∀ θ : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ := fun θ ↦
    (contMDiff_circleExp (m := ∞)).mdifferentiable (by simp) θ
  have hg_eq : ∀ (p : ℝ × ℝ) (v w : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p),
      pullbackMetric einsteinCylinderMetric hρ_loc p v w = v.1 * w.1 - v.2 * w.2 := by
    intro p v w
    rw [pullbackMetric_apply]
    change lorentzProdMetric PaperLib.Geometry.GeometricFlow.circleUnitMetric (Circle.exp p.1, p.2)
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ρ p v)
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ρ p w) = v.1 * w.1 - v.2 * w.2
    rw [lorentzProdMetric_apply]
    have hmf (u : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p) :
        tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓘(ℝ, ℝ)) (Circle.exp p.1, p.2)
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ρ p u) =
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p.1 u.1, u.2) := by
      have h : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ρ p =
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p.1).prodMap
            (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) p.2)) := by
        rw [mfderiv_prodMap (hexp_diff p.1) mdifferentiableAt_id, mfderiv_id]
      rw [tangentSpaceProdEquiv_apply]; exact DFunLike.congr_fun h u
    have h1 (u) := congrArg Prod.fst (hmf u)
    have h2 (u : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p) :
        NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓘(ℝ, ℝ))
          (Circle.exp p.1, p.2)
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ρ p u)).2 = u.2 := by
      rw [congrArg Prod.snd (hmf u)]; exact NormedSpace.fromTangentSpace_apply p.2 u.2
    dsimp only at *
    rw [h1 v, h1 w, h2 v, h2 w, circleUnitMetric_inner_mfderiv_circleExp p.1]
  have hτ_eq : ∀ p : ℝ × ℝ,
      pullbackTimeOrientation einsteinCylinderTimeOrientation hρ_loc p = ((0 : ℝ), (1 : ℝ)) := by
    intro p
    let he := hρ_loc.mfderivToContinuousLinearEquiv (by simp) p
    apply he.injective
    have hcoe := hρ_loc.mfderivToContinuousLinearEquiv_coe (by simp) p
    change (he.toContinuousLinearMap : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p →L[ℝ] _)
        (pullbackTimeOrientation einsteinCylinderTimeOrientation hρ_loc p) =
      (he.toContinuousLinearMap : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p →L[ℝ] _) ((0 : ℝ), (1 : ℝ))
    rw [hcoe, mfderiv_pullbackTimeOrientation, mfderiv_prodMap (hexp_diff p.1) mdifferentiableAt_id,
      mfderiv_id]
    apply (tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓘(ℝ, ℝ)) (ρ p)).injective
    change tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓘(ℝ, ℝ)) (Circle.exp p.1, p.2)
        (lorentzProdTimeOrientation PaperLib.Geometry.GeometricFlow.circleUnitMetric
          (Circle.exp p.1, p.2)) = _
    rw [tangentSpaceProdEquiv_lorentzProdTimeOrientation, tangentSpaceProdEquiv_apply]
    refine Prod.ext ?_ ((NormedSpace.fromTangentSpace p.2).injective ?_)
    · change (0 : TangentSpace (𝓡 1) (Circle.exp p.1)) = mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p.1 0
      simp
    · change 1 = NormedSpace.fromTangentSpace p.2 (1 : TangentSpace 𝓘(ℝ, ℝ) p.2)
      exact (NormedSpace.fromTangentSpace_apply p.2 1).symm
  obtain ⟨hgh_cyl, hslice_cyl⟩ := einsteinCylinder_isGloballyHyperbolic_and_slice_isCauchySurface
  obtain ⟨_, _, _, _, _, hgh_pb, hcauchy_pb, _⟩ :=
    chernovRudyak_universalCover hgh_cyl hρ_cov hρ_loc
  have hpre_eq :
      ρ ⁻¹' range (fun z : Circle ↦ (z, (0 : ℝ))) = range (fun x : ℝ ↦ (x, (0 : ℝ))) := by
    ext ⟨x, t⟩
    simp only [ρ, mem_preimage, mem_range, Prod.map_apply, id_eq, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, ht⟩ ↦ ⟨x, rfl, ht⟩, fun ⟨_, _, ht⟩ ↦ ⟨Circle.exp x, rfl, ht⟩⟩
  exact ⟨hρ_loc, hρ_cov, inferInstance, hg_eq, hτ_eq, hgh_pb, hcauchy_pb _ hslice_cyl, hpre_eq⟩

/-- The **negated round circle metric** `-g_{S¹}` on `Circle`. -/
def negatedCircleMetric : ContMDiffNondegenerateMetric (I := 𝓡 1) (M := Circle) :=
  let gPosND := PaperLib.Geometry.GeometricFlow.circleUnitMetric.toNondegenerateMetric
  { toContMDiffSection := -gPosND.toContMDiffSection
    symm := fun x ↦ ⟨fun v w ↦ by
      change -(gPosND x v w) = -(gPosND x w v); rw [gPosND.apply_comm]⟩
    nondegenerate := fun x ↦ by
      constructor <;>
      · intro v hv; by_contra hv0
        have h := hv v; change -(gPosND x v v) = 0 at h
        have hpos : 0 < PaperLib.Geometry.GeometricFlow.circleUnitMetric.inner x v v :=
          PaperLib.Geometry.GeometricFlow.circleUnitMetric.pos x v hv0
        have h0 : gPosND x v v = 0 := neg_eq_zero.mp h
        simp only [gPosND, Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at h0
        exact hpos.ne' h0 }

/-- The canonical counter-clockwise unit angular velocity **time orientation** `∂_θ` on
`(Circle, negatedCircleMetric)`. -/
def negatedCircleTimeOrientation : TimeOrientation negatedCircleMetric where
  timeField :=
    let V : Π z : Circle, TangentSpace (𝓡 1) z := fun z ↦
      curveVelocity (𝓡 1) (fun t : ℝ ↦ z * Circle.exp t) 0
    ⟨V, fun z₀ ↦ by
      obtain ⟨t₀, rfl⟩ := Circle.exp_surjective z₀
      have hloc := isLocalDiffeomorph_circleExp t₀
      have hlift : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1).tangent ∞ (curveVelocityLift (𝓡 1) Circle.exp) := by
        rw [← contMDiffOn_univ, ← curveVelocityLiftWithin_univ]
        exact (contMDiff_circleExp (m := ∞)).contMDiffOn.contMDiffOn_curveVelocityLiftWithin
          (m := (∞ : ℕ∞ω)) (by simp) uniqueMDiffOn_univ
      have hcomp : ContMDiffAt (𝓡 1) (𝓡 1).tangent ∞
          (curveVelocityLift (𝓡 1) Circle.exp ∘ hloc.localInverse) (Circle.exp t₀) :=
        (hlift (hloc.localInverse (Circle.exp t₀))).comp (Circle.exp t₀)
          hloc.contMDiffAt_localInverse
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source] with z hz
      have hzeq : Circle.exp (hloc.localInverse z) = z := hloc.localInverse_right_inv hz
      set t := hloc.localInverse z
      refine TotalSpace.ext ?_ ?_
      · change z = (curveVelocityLift (𝓡 1) Circle.exp t).proj
        rw [curveVelocityLift_proj, hzeq]
      · change HEq (V z) (curveVelocityLift (𝓡 1) Circle.exp t).2
        rw [curveVelocityLift_snd]
        have hcast : ∀ (w : Circle) (hw : Circle.exp t = w),
            HEq (V w) (curveVelocity (𝓡 1) Circle.exp t) := by
          rintro _ rfl; exact heq_of_eq (curveVelocity_circleExp_translate t)
        exact hcast z hzeq⟩
  timelike := fun z ↦ by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    simp only [negatedCircleMetric, ContMDiffSection.coe_neg, Pi.neg_apply, neg_apply,
      Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    change -(PaperLib.Geometry.GeometricFlow.circleUnitMetric.inner (Circle.exp t)
      (curveVelocity (𝓡 1) (fun s : ℝ ↦ Circle.exp t * Circle.exp s) 0)
      (curveVelocity (𝓡 1) (fun s : ℝ ↦ Circle.exp t * Circle.exp s) 0)) < 0
    rw [curveVelocity_circleExp_translate t, circleUnitMetric_inner_curveVelocity_circleExp t]
    norm_num

/-- **Sharpness witness**: `(Circle, -g_{S¹}, ∂_θ)` is a Lorentzian `(0, 1)` spacetime that is
neither causal nor globally hyperbolic, whereas its universal covering pullback along `Circle.exp`
is `(ℝ, -dt², ∂_t)`, which is globally hyperbolic of signature `(0, 1)`. -/
theorem negatedCircle_not_causal_and_pullback_isGloballyHyperbolic :
    ∃ hρ_loc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp,
      IsLorentzianMetric 0 negatedCircleMetric ∧
        ¬ IsCausalSpacetime negatedCircleTimeOrientation ∧
        ¬ IsGloballyHyperbolic 0 negatedCircleMetric negatedCircleTimeOrientation ∧
        IsCoveringMap Circle.exp ∧
        SimplyConnectedSpace ℝ ∧
        (∀ (t : ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ) t),
          pullbackMetric negatedCircleMetric hρ_loc t v w =
            -(NormedSpace.fromTangentSpace t v * NormedSpace.fromTangentSpace t w)) ∧
        (∀ t : ℝ, pullbackTimeOrientation negatedCircleTimeOrientation hρ_loc t =
          (NormedSpace.fromTangentSpace t).symm 1) ∧
        IsGloballyHyperbolic 0 (pullbackMetric negatedCircleMetric hρ_loc)
          (pullbackTimeOrientation negatedCircleTimeOrientation hρ_loc) := by
  let g_S1 := PaperLib.Geometry.GeometricFlow.circleUnitMetric
  let gPosND := g_S1.toNondegenerateMetric
  have hlor : IsLorentzianMetric 0 negatedCircleMetric := by
    rw [isLorentzianMetric_iff]; intro z
    have hQ : (negatedCircleMetric z).toBilinForm.toQuadraticMap =
        -(gPosND z).toBilinForm.toQuadraticMap := by ext v; rfl
    have hpd : (gPosND z).toBilinForm.toQuadraticMap.PosDef := fun v hv ↦ by
      change 0 < gPosND z v v
      simpa only [gPosND, Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using
        g_S1.pos z v hv
    have hneg0 : sigNeg (gPosND z).toBilinForm.toQuadraticMap = 0 :=
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpd).1
    have hnd0 : (gPosND z).toBilinForm.toQuadraticMap.Nondegenerate :=
      QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
        ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpd).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hnd0
    have hrank : Module.finrank ℝ (TangentSpace (𝓡 1) z) = 1 := finrank_euclideanSpace_fin
    rw [hneg0, hrank] at hsum
    have hpos1 : sigPos (gPosND z).toBilinForm.toQuadraticMap = 1 := by omega
    exact Prod.ext
      (by rw [ContMDiffNondegenerateMetric.signature_fst, hQ, sigPos_neg, hneg0])
      (by rw [ContMDiffNondegenerateMetric.signature_snd, hQ, sigNeg_neg, hpos1])
  have hV_eq : ∀ t : ℝ,
      negatedCircleTimeOrientation (Circle.exp t) = curveVelocity (𝓡 1) Circle.exp t := fun t ↦
    curveVelocity_circleExp_translate t
  have hnot_causal : ¬ IsCausalSpacetime negatedCircleTimeOrientation := by
    rw [isCausalSpacetime_iff_no_closed_futureCausalCurve]; push Not
    refine ⟨Circle.exp, 0, 2 * Real.pi, ?_, by simp [Circle.exp_zero, Circle.exp_two_pi]⟩
    refine IsFutureTimelikeCurve.isFutureCausalCurveOn
      ((isFutureTimelikeCurve_iff _ _).mpr ⟨contMDiff_circleExp (m := ∞), fun t ↦ ?_⟩)
      (by positivity)
    rw [← hV_eq t]; exact negatedCircleTimeOrientation.isFutureTimelikeVector_self (Circle.exp t)
  have hρ_loc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp := isLocalDiffeomorph_circleExp
  let g' := pullbackMetric negatedCircleMetric hρ_loc
  let τ' := pullbackTimeOrientation negatedCircleTimeOrientation hρ_loc
  have hg'_eq : ∀ (t : ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ) t),
      g' t v w = -(NormedSpace.fromTangentSpace t v * NormedSpace.fromTangentSpace t w) := by
    intro t v w; rw [pullbackMetric_apply]
    simp only [negatedCircleMetric, ContMDiffSection.coe_neg, Pi.neg_apply, neg_apply,
      Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    have hfrom (u : TangentSpace 𝓘(ℝ, ℝ) t) : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t u =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (NormedSpace.fromTangentSpace t u) := by
      simp [NormedSpace.fromTangentSpace_apply]
    rw [hfrom v, hfrom w, circleUnitMetric_inner_mfderiv_circleExp t]
  have hτ'_eq : ∀ t : ℝ, τ' t = (NormedSpace.fromTangentSpace t).symm 1 := fun t ↦ by
    let he := hρ_loc.mfderivToContinuousLinearEquiv (by simp) t
    apply he.injective
    have hcoe := hρ_loc.mfderivToContinuousLinearEquiv_coe (by simp) t
    change (he.toContinuousLinearMap : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ]
        TangentSpace (𝓡 1) (Circle.exp t)) (τ' t) =
      (he.toContinuousLinearMap : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ]
        TangentSpace (𝓡 1) (Circle.exp t)) ((NormedSpace.fromTangentSpace t).symm 1)
    rw [hcoe, mfderiv_pullbackTimeOrientation, hV_eq t, curveVelocity_apply]; rfl
  have hvec_iff : ∀ (t : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) t),
      IsFutureCausalVector τ' t v ↔ (0 : ℝ) < NormedSpace.fromTangentSpace t v := fun t v ↦ by
    rw [isFutureCausalVector_iff, hg'_eq, hτ'_eq, hg'_eq]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨fun ⟨_, h2⟩ ↦ by linarith, fun hv ↦ ⟨by nlinarith, by linarith⟩⟩
  have hcausal_iff : ∀ x y : ℝ, CausalLe τ' x y ↔ x ≤ y := fun x y ↦ by
    constructor
    · intro hxy
      rcases (causalLe_iff _ x y).mp hxy with rfl | ⟨γ, a, b, hγ, rfl, rfl⟩
      · exact le_rfl
      · have hinc : ∀ u v : ℝ, IsFutureCausalCurveOn τ' γ u v → γ u < γ v := by
          intro u v huv
          refine huv.induction_on (P := fun s t ↦ γ s < γ t) ?_
            (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
          intro s t hst hsm hvel
          have hdiff : DifferentiableOn ℝ γ (Icc s t) :=
            (contMDiffOn_iff_contDiffOn.mp hsm).differentiableOn (by simp)
          have hd_pos : ∀ r ∈ interior (Icc s t), 0 < deriv γ r := fun r hr ↦ by
            rw [interior_Icc] at hr
            have hd_r : DifferentiableAt ℝ γ r :=
              (hdiff r (Ioo_subset_Icc_self hr)).differentiableAt (Icc_mem_nhds hr.1 hr.2)
            have hvel_r := (hvec_iff (γ r) _).mp (hvel r (Ioo_subset_Icc_self hr))
            rw [NormedSpace.fromTangentSpace_apply, curveVelocityWithin_eq_derivWithin,
              hd_r.hasDerivAt.hasDerivWithinAt.derivWithin
              (uniqueDiffOn_Icc hst r (Ioo_subset_Icc_self hr))] at hvel_r
            exact hvel_r
          exact strictMonoOn_of_deriv_pos (convex_Icc s t) hsm.continuousOn hd_pos
            (left_mem_Icc.mpr hst.le) (right_mem_Icc.mpr hst.le) hst
        exact (hinc a b hγ).le
    · intro hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact .refl τ' x
      · let γ : ℝ → ℝ := fun s ↦ (1 - s) * x + s * y
        have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ γ (Icc 0 1) :=
          (((contDiff_const.sub contDiff_id).mul contDiff_const).add
            (contDiff_id.mul contDiff_const)).contMDiff.contMDiffOn
        have hγ : IsFutureCausalCurveOn τ' γ 0 1 := by
          refine .of_contMDiffOn zero_lt_one hsm fun r hr ↦ ?_
          rw [hvec_iff, NormedSpace.fromTangentSpace_apply, curveVelocityWithin_eq_derivWithin]
          have hd : HasDerivAt γ (y - x) r :=
            ((((hasDerivAt_id r).const_sub 1).mul_const x).add
              ((hasDerivAt_id r).mul_const y)).congr_deriv (by ring)
          rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)]; linarith
        exact (causalLe_iff _ _ _).mpr (Or.inr ⟨γ, 0, 1, hγ, by simp [γ], by simp [γ]⟩)
  have hgh' : IsGloballyHyperbolic 0 g' τ' := by
    refine (isGloballyHyperbolic_iff 0 g' τ').mpr
      ⟨isLorentzianMetric_pullbackMetric hlor hρ_loc,
        (isCausalSpacetime_iff τ').mpr fun x y hxy hyx ↦
          le_antisymm ((hcausal_iff x y).mp hxy) ((hcausal_iff y x).mp hyx),
        fun x y ↦ ?_⟩
    have hseg : causalSegment τ' x y = Icc x y := by
      ext z; simp only [mem_causalSegment_iff, mem_Icc, hcausal_iff]
    rw [hseg]; exact isCompact_Icc
  exact ⟨hρ_loc, hlor, hnot_causal,
    fun hgh ↦ hnot_causal ((isGloballyHyperbolic_iff 0 _ _).mp hgh).2.1,
    Circle.isCoveringMap_exp, inferInstance, hg'_eq, hτ'_eq, hgh'⟩

end Witnesses

end PaperLib.LorentzianSpacetime
