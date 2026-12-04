/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.Flow.Diffeomorph
public import TauCeti.Geometry.Manifold.Flow.NormedSpace
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Flow Scaling, Diffeomorphism Pushforward, and Parameter-Equivariant Flow Conjugation

This module develops smooth vector-field flow calculus on boundaryless real manifolds with complete
model spaces under standard Lean axioms, extending `TauCeti.Geometry.Manifold.Flow.*`,
`TauCeti.Geometry.Manifold.IntegralCurve.*`, and `TauCeti.Geometry.Manifold.VectorField.*`:
rescaling and time-reversal, completeness via smooth one-parameter diffeomorphism groups, initial
velocity and stationary points, diffeomorphism pushforward
`PaperLib.LieIntegration.diffeomorphPushforward` and Lie-bracket naturality, Lie derivatives along
flows, parameter-equivariant flow conjugation (`∂_s X_s = [X_s, W]`), commuting complete flows
(`[V, W] = 0`), and planar benchmarks on `ℝ × ℝ`.

## Main declarations

* Rescaling and reversal: `isCompleteVectorField_zero`, `globalFlow_zero_field`,
  `isCompleteVectorField_smul`, `globalFlow_smul`, `globalFlow_smul_one`,
  `isCompleteVectorField_neg`, `globalFlow_neg_field`.
* Velocity, fixed points, and groups: `mfderiv_globalFlow_zero_apply_one`,
  `hasDerivAt_comp_globalFlow_zero`, `forall_flowOf_eq_self_iff`,
  `isCompleteVectorField_iff_exists_diffeomorphGroup`, `eq_globalFlow_of_oneParameterGroup`.
* Pushforward and Lie-bracket naturality: `diffeomorphPushforward`,
  `contMDiff_diffeomorphPushforward`, `diffeomorphPushforward_mlieBracket`.
* Flow Lie derivatives: `hasDerivAt_mpullback_vectorField_globalFlowDiffeomorph`,
  `hasDerivAt_diffeomorphPushforward_globalFlowDiffeomorph`,
  `hasDerivAt_mpullback_vectorField_globalFlowDiffeomorph_family`.
* Parameter-equivariant flow conjugation:
  `mpullback_globalFlowDiffeomorph_eq_of_hasDerivAt_mlieBracket`,
  `diffeomorphPushforward_globalFlowDiffeomorph_eq_of_hasDerivAt_mlieBracket`,
  `isCompleteVectorField_of_hasDerivAt_mlieBracket`, `globalFlow_conj_of_hasDerivAt_mlieBracket`,
  `globalFlow_semiconj_of_hasDerivAt_mlieBracket`.
* Commuting flows and planar benchmarks: `globalFlow_comm_of_mlieBracket_eq_zero`,
  `globalFlow_comm_iff_mlieBracket_eq_zero`, `planarRotation_dilation_globalFlow_comm`,
  `planarShear_scaling_globalFlow_not_comm`, `planarShear_expFamily_globalFlow_conj`.

All declarations live in `PaperLib.LieIntegration`.

## References

* R. S. Palais, Mem. Amer. Math. Soc. **22** (1957), doi:10.1090/memo/0022.
* V. I. Arnold, Ann. Inst. Fourier **16** (1966), 319–361, doi:10.5802/aif.233.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2012,
  doi:10.1007/978-1-4419-9982-5.
* R. Abraham and J. E. Marsden, *Foundations of Mechanics*, 2nd ed., AMS Chelsea, 2008,
  doi:10.1090/chel/364.
-/

public section

noncomputable section

open Asymptotics Bundle Filter Function Manifold Set
open scoped ContDiff Manifold Topology

namespace PaperLib.LieIntegration

open TauCeti

section CompletenessClosure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
/-- The zero vector field on any charted space is complete. -/
theorem isCompleteVectorField_zero :
    IsCompleteVectorField (0 : (x : M) → TangentSpace I x) :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦
    ⟨fun _ ↦ x, rfl, isMIntegralCurve_const rfl⟩
section BasicManifold
variable [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
/-- Scalar multiples of complete `C¹` vector fields are complete. -/
theorem isCompleteVectorField_smul {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (T% v)) (hc : IsCompleteVectorField v) (a : ℝ) :
    IsCompleteVectorField (a • v) := by
  refine isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦ ?_
  obtain ⟨γ, hγ0, hγ⟩ := hc.exists_isMIntegralCurve hv x
  exact ⟨γ ∘ (· * a), by simp [hγ0], hγ.comp_mul a⟩
/-- Negating a complete `C¹` vector field preserves completeness. -/
theorem isCompleteVectorField_neg {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (T% v)) (hc : IsCompleteVectorField v) :
    IsCompleteVectorField (-v) := by
  rw [← neg_one_smul ℝ v]; exact isCompleteVectorField_smul hv hc (-1)
end BasicManifold
end CompletenessClosure

/-! ### Zero Field, Scalar Rescaling, One-Parameter Groups, and Initial Velocity -/

section ScalingAndVelocity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
section BasicManifold
variable [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
/-- Every maximal integral curve of the zero vector field is constant. -/
theorem maximalIntegralCurve_zero_field (x : M) (t : ℝ) :
    maximalIntegralCurve (0 : (y : M) → TangentSpace I y) x t = x :=
  (isMIntegralCurve_const (v := (0 : (y : M) → TangentSpace I y)) rfl).maximalIntegralCurve_eq
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)) t
/-- The maximal flow of the zero vector field fixes every point at every time. -/
theorem flowOf_zero_field (t : ℝ) (x : M) :
    flowOf (0 : (y : M) → TangentSpace I y) t x = x := by
  simp [maximalIntegralCurve_zero_field]
/-- Flowing along `a • v` for time `t` equals flowing along `v` for time `t * a`. -/
theorem flowOf_smul {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (T% v)) (hc : IsCompleteVectorField v) (a t : ℝ) (x : M) :
    flowOf (a • v) t x = flowOf v (t * a) x := by
  obtain ⟨γ, hγ0, hγ⟩ := hc.exists_isMIntegralCurve hv x
  have h1 := flowOf_eq_of_isMIntegralCurve (ContMDiff.const_smul_section hv) (hγ.comp_mul a) t
  have h2 := flowOf_eq_of_isMIntegralCurve hv hγ (t * a)
  simp only [Function.comp_apply, zero_mul, hγ0] at h1 h2
  exact h1.trans h2.symm
/-- Flowing along `-v` for time `t` equals flowing along `v` for time `-t`. -/
theorem flowOf_neg_field {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (T% v)) (hc : IsCompleteVectorField v) (t : ℝ) (x : M) :
    flowOf (-v) t x = flowOf v (-t) x := by
  rw [show -v = (-1 : ℝ) • v from (neg_one_smul ℝ v).symm, flowOf_smul hv hc (-1) t x, mul_neg_one]
end BasicManifold

/-- If `α : ℝ → M → M` satisfies `α (s + t) x = α s (α t x)` and has velocity `v y` at `0` through
every point `y`, then each orbit `t ↦ α t x` is a global integral curve of `v`. -/
theorem isMIntegralCurve_of_oneParameterGroup {v : (x : M) → TangentSpace I x} {α : ℝ → M → M}
    (hadd : ∀ s t x, α (s + t) x = α s (α t x))
    (hvel : ∀ y, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ α s y) 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v y)))
    (x : M) :
    IsMIntegralCurve (fun t ↦ α t x) v := by
  intro t
  let g : ℝ → ℝ := fun s ↦ s - t
  have hg0 : g t = 0 := sub_self t
  have hsub : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t (ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id t).sub_const t)
  have h0 : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ α s (α t x)) (g t)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v (α t x))) :=
    hg0.symm ▸ hvel (α t x)
  have hcomp := h0.comp t hsub
  have hfun : (fun s : ℝ ↦ α s (α t x)) ∘ g = fun s ↦ α s x := by
    funext s; simp only [Function.comp_apply, g, ← hadd (s - t) t x, sub_add_cancel]
  rw [hfun] at hcomp
  exact hcomp.congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

section CompleteModel

variable [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]

/-- The global flow of the zero vector field is the identity at all times. -/
theorem globalFlow_zero_field
    (hv : ContMDiff I I.tangent 1 (T% (0 : (y : M) → TangentSpace I y)) :=
      Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _))
    (hc : IsCompleteVectorField (0 : (y : M) → TangentSpace I y) := isCompleteVectorField_zero)
    (t : ℝ) (x : M) :
    globalFlow (0 : (y : M) → TangentSpace I y) hv hc t x = x := by
  rw [← flowOf_eq_globalFlow, flowOf_zero_field]

/-- Rescaling `v` by `a : ℝ` rescales the time parameter of its global flow to `t * a`. -/
theorem globalFlow_smul {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (T% v)) (hc : IsCompleteVectorField v) (a t : ℝ) (x : M) :
    globalFlow (a • v) (ContMDiff.const_smul_section hv)
        (isCompleteVectorField_smul hv hc a) t x =
      globalFlow v hv hc (t * a) x := by
  rw [← flowOf_eq_globalFlow, ← flowOf_eq_globalFlow, flowOf_smul hv hc]

/-- Evaluating the global flow of `t • v` at unit time `1` gives the time-`t` global flow of `v`. -/
theorem globalFlow_smul_one {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (T% v)) (hc : IsCompleteVectorField v) (t : ℝ) (x : M) :
    globalFlow (t • v) (ContMDiff.const_smul_section hv)
        (isCompleteVectorField_smul hv hc t) 1 x =
      globalFlow v hv hc t x := by rw [globalFlow_smul hv hc t 1 x, one_mul]

/-- The global flow of `-v` at time `t` agrees with the global flow of `v` at time `-t`. -/
theorem globalFlow_neg_field {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (T% v)) (hc : IsCompleteVectorField v) (t : ℝ) (x : M) :
    globalFlow (-v) (ContMDiff.neg_section hv) (isCompleteVectorField_neg hv hc) t x =
      globalFlow v hv hc (-t) x := by
  rw [← flowOf_eq_globalFlow, ← flowOf_eq_globalFlow, flowOf_neg_field hv hc]

/-- Every global-flow trajectory has manifold derivative `1 ↦ v (globalFlow v hv hc t x)` at `t`. -/
theorem hasMFDerivAt_globalFlow {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (T% v)) (hc : IsCompleteVectorField v) (t : ℝ) (x : M) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ globalFlow v hv hc s x) t
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v (globalFlow v hv hc t x))) :=
  isMIntegralCurve_globalFlow hv hc x t

/-- At `t = 0`, the trajectory `t ↦ globalFlow v hv hc t x` has manifold derivative `1 ↦ v x`. -/
theorem hasMFDerivAt_globalFlow_zero {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (T% v)) (hc : IsCompleteVectorField v) (x : M) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t ↦ globalFlow v hv hc t x) 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v x)) := by
  have h := hasMFDerivAt_globalFlow hv hc 0 x; rwa [Flow.map_zero_apply] at h

/-- Evaluating `mfderiv` of `t ↦ globalFlow v hv hc t x` at `0` on `1 : ℝ` recovers `v x`. -/
theorem mfderiv_globalFlow_zero_apply_one {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (T% v)) (hc : IsCompleteVectorField v) (x : M) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ globalFlow v hv hc t x) 0 (1 : ℝ) = v x := by
  rw [← flowOf_eq_globalFlow hv hc, mfderiv_flowOf_trajectory_zero_apply hv x 1, one_smul]

/-- Directional derivative of `f : M → F` along a global flow trajectory at time `t`. -/
theorem hasDerivAt_comp_globalFlow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : (x : M) → TangentSpace I x} (hv : ContMDiff I I.tangent 1 (T% v))
    (hc : IsCompleteVectorField v) {f : M → F} {t : ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f (globalFlow v hv hc t x)) :
    HasDerivAt (fun s ↦ f (globalFlow v hv hc s x))
      (mvfderiv I f (globalFlow v hv hc t x) (v (globalFlow v hv hc t x))) t :=
  Manifold.hasDerivAt_comp_curve hf (hasMFDerivAt_globalFlow hv hc t x)

/-- Initial directional derivative of `f : M → F` along the global flow at `t = 0`. -/
theorem hasDerivAt_comp_globalFlow_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : (x : M) → TangentSpace I x} (hv : ContMDiff I I.tangent 1 (T% v))
    (hc : IsCompleteVectorField v) {f : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) :
    HasDerivAt (fun t ↦ f (globalFlow v hv hc t x)) (mvfderiv I f x (v x)) 0 := by
  have hf0 : MDifferentiableAt I 𝓘(ℝ, F) f (globalFlow v hv hc 0 x) := by rwa [Flow.map_zero_apply]
  have h := Manifold.hasDerivAt_comp_curve hf0 (hasMFDerivAt_globalFlow hv hc 0 x)
  change HasDerivAt (fun t ↦ f (globalFlow v hv hc t x))
    ((fun y ↦ mvfderiv I f y (v y)) (globalFlow v hv hc 0 x)) 0 at h
  rwa [Flow.map_zero_apply] at h

/-- Stationary-point criterion for `flowOf` of a `C¹` vector field (requiring no completeness of
`v`): `x` is fixed at all times if and only if `v x = 0`. -/
theorem forall_flowOf_eq_self_iff {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (T% v)) (x : M) :
    (∀ t : ℝ, flowOf v t x = x) ↔ v x = 0 := by
  constructor
  · intro h
    have hopen : {t | (t, x) ∈ flowDomain v} ∈ 𝓝 (0 : ℝ) :=
      ((isOpen_flowDomain hv).preimage (continuous_id.prodMk continuous_const)).mem_nhds
        (mem_flowDomain_zero hv x)
    have hγ := ((isMIntegralCurveOn_flowOf hv x).isMIntegralCurveAt hopen).hasMFDerivAt
    change HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t ↦ flowOf v t x) 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v ((fun t ↦ flowOf v t x) 0))) at hγ
    rw [funext h] at hγ
    exact (Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
      hγ.hasMFDerivWithinAt uniqueDiffWithinAt_univ).symm.trans
      (Manifold.curveVelocityWithin_const x)
  · intro h t
    exact flowOf_eq_of_isMIntegralCurve hv (isMIntegralCurve_const h) t

/-- Uniqueness of one-parameter groups generating a `C¹` vector field `v`: any family
`α : ℝ → M → M` with `α 0 x = x`, `α (s + t) x = α s (α t x)`, and initial velocity `v` at `0`
makes `v` complete and agrees everywhere with `globalFlow v`. -/
theorem eq_globalFlow_of_oneParameterGroup {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (T% v)) {α : ℝ → M → M}
    (h0 : ∀ x, α 0 x = x) (hadd : ∀ s t x, α (s + t) x = α s (α t x))
    (hvel : ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t ↦ α t x) 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v x))) :
    ∃ hc : IsCompleteVectorField v, ∀ t x, α t x = globalFlow v hv hc t x := by
  have hγ : ∀ x, IsMIntegralCurve (fun t ↦ α t x) v :=
    isMIntegralCurve_of_oneParameterGroup hadd hvel
  have hc : IsCompleteVectorField v :=
    isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦ ⟨fun t ↦ α t x, h0 x, hγ x⟩
  refine ⟨hc, fun t x ↦ ?_⟩
  have heq := globalFlow_eq_of_isMIntegralCurve hv hc (hγ x) t
  rw [h0 x] at heq
  exact heq.symm

end CompleteModel

section SmoothOneParameterGroup

variable [CompleteSpace E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **Completeness via smooth one-parameter diffeomorphism groups.** A smooth vector field `v` on
a boundaryless smooth manifold is complete if and only if there exists a family
`α : ℝ → M ≃ₘ⟮I, I⟯ M` of smooth diffeomorphisms, jointly smooth on `ℝ × M`, satisfying
`α 0 = Diffeomorph.refl I M ∞`, `α (s + t) x = α s (α t x)`, and initial velocity `v x` at `t = 0`.
When such `α` exists, `eq_globalFlow_of_oneParameterGroup` identifies `α t x` with `globalFlow v`.
-/
theorem isCompleteVectorField_iff_exists_diffeomorphGroup
    {v : (x : M) → TangentSpace I x} (hv : CMDiff ∞ (T% v)) :
    IsCompleteVectorField v ↔
      ∃ α : ℝ → M ≃ₘ⟮I, I⟯ M,
        CMDiff ∞ (fun p : ℝ × M ↦ α p.1 p.2) ∧
        α 0 = Diffeomorph.refl I M ∞ ∧
        (∀ s t x, α (s + t) x = α s (α t x)) ∧
        ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t ↦ α t x) 0
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v x)) := by
  have h1_le : (1 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
  have : IsManifold I 1 M := .of_le (n := ∞) h1_le
  have hv1 : ContMDiff I I.tangent 1 (T% v) := hv.of_le h1_le
  constructor
  · intro hc
    refine ⟨globalFlowDiffeomorph hc (n := (⊤ : ℕ∞)) le_top hv, ?_, ?_, ?_, ?_⟩
    · simpa only [globalFlowDiffeomorph_apply] using
        contMDiff_globalFlow_uncurry hc (n := (⊤ : ℕ∞)) le_top hv
    · ext x; simp [globalFlowDiffeomorph_apply]
    · intro s t x; simp only [globalFlowDiffeomorph_apply, Flow.map_add]
    · intro x
      have hfun : (fun t ↦ globalFlowDiffeomorph hc (n := (⊤ : ℕ∞)) le_top hv t x) =
          fun t ↦ globalFlow v hv1 hc t x := by
        funext t; simp only [globalFlowDiffeomorph_apply, globalFlow_apply]
      rw [hfun]
      exact hasMFDerivAt_globalFlow_zero hv1 hc x
  · rintro ⟨α, -, hα0, hαadd, hαvel⟩
    exact (eq_globalFlow_of_oneParameterGroup hv1
      (fun x ↦ by simpa using congrArg (fun φ : M ≃ₘ⟮I, I⟯ M ↦ φ x) hα0) hαadd hαvel).1

end SmoothOneParameterGroup

end ScalingAndVelocity

/-! ### Diffeomorphism Pushforward of Vector Fields -/

section DiffeomorphPushforward

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  {n : ℕ∞ω}

/-- Pushforward `(ψ_* V) y := dψ_{ψ⁻¹ y} (V (ψ⁻¹ y))` of a vector field `V` along a `C^n`
diffeomorphism `ψ : M ≃ₘ^n⟮I, I'⟯ M'`. For `n ≠ 0` (in particular `n = ∞`), this coincides with
`VectorField.mpullback I' I ψ.symm V`. -/
def diffeomorphPushforward (ψ : M ≃ₘ^n⟮I, I'⟯ M')
    (V : (x : M) → TangentSpace I x) (y : M') : TangentSpace I' y :=
  mfderiv I I' ψ (ψ.symm y) (V (ψ.symm y))

/-- Explicit unfolding formula for `diffeomorphPushforward`. -/
theorem diffeomorphPushforward_def (ψ : M ≃ₘ^n⟮I, I'⟯ M')
    (V : (x : M) → TangentSpace I x) (y : M') :
    diffeomorphPushforward ψ V y = mfderiv I I' ψ (ψ.symm y) (V (ψ.symm y)) := by
  rfl

/-- At `ψ x`, the pushforward `(ψ_* V) (ψ x)` is `mfderiv I I' ψ x (V x)`: thus `V` and
`diffeomorphPushforward ψ V` are `ψ`-related everywhere. -/
theorem diffeomorphPushforward_apply_apply (ψ : M ≃ₘ^n⟮I, I'⟯ M')
    (V : (x : M) → TangentSpace I x) (x : M) :
    diffeomorphPushforward ψ V (ψ x) = mfderiv I I' ψ x (V x) := by
  change (fun z ↦ (mfderiv I I' ψ z (V z) : E')) (ψ.symm (ψ x)) = _
  rw [ψ.symm_apply_apply]

/-- For a diffeomorphism of nonzero regularity (`[NeZero n]`, in particular `n = ∞`), the
diffeomorphism pushforward along `ψ` coincides with `VectorField.mpullback` along `ψ.symm`. -/
theorem diffeomorphPushforward_eq_mpullback [NeZero n] (ψ : M ≃ₘ^n⟮I, I'⟯ M')
    (V : (x : M) → TangentSpace I x) :
    diffeomorphPushforward ψ V = VectorField.mpullback I' I ψ.symm V := by
  have hn : n ≠ 0 := NeZero.ne n
  funext y
  let A : E' →L[𝕜] E := mfderiv I' I ψ.symm y
  let B : E →L[𝕜] E' := mfderiv I I' ψ (ψ.symm y)
  have hinv : A.inverse = B := by
    refine ContinuousLinearMap.inverse_eq ?_ ?_
    · ext w
      have h := ψ.mfderiv_symm_apply_mfderiv_apply hn (ψ.symm y) w
      change (fun z ↦ (mfderiv I' I ψ.symm z (B w) : E)) (ψ (ψ.symm y)) = w at h
      rwa [ψ.apply_symm_apply] at h
    · ext w
      have h := ψ.mfderiv_apply_mfderiv_symm_apply hn (ψ.symm y)
        (show TangentSpace I' (ψ (ψ.symm y)) from w)
      change (fun z ↦ (B (mfderiv I' I ψ.symm z w) : E')) (ψ (ψ.symm y)) = w at h
      rwa [ψ.apply_symm_apply] at h
  change B (V (ψ.symm y)) = A.inverse (V (ψ.symm y))
  rw [hinv]

/-- Pushforward along the identity diffeomorphism is the identity on vector fields. -/
@[simp, grind =]
theorem diffeomorphPushforward_refl (V : (x : M) → TangentSpace I x) :
    diffeomorphPushforward (Diffeomorph.refl I M n) V = V := by
  funext x
  simp only [diffeomorphPushforward_def, Diffeomorph.coe_refl, mfderiv_id, id_eq]
  rfl
/-- Pushforward is covariant under composition (`Diffeomorph.trans`):
`(φ ∘ ψ)_* V = φ_* (ψ_* V)`. -/
@[simp, grind =]
theorem diffeomorphPushforward_trans [NeZero n] (ψ : M ≃ₘ^n⟮I, I'⟯ M') (φ : M' ≃ₘ^n⟮I', I''⟯ M'')
    (V : (x : M) → TangentSpace I x) :
    diffeomorphPushforward (ψ.trans φ) V =
      diffeomorphPushforward φ (diffeomorphPushforward ψ V) := by
  have hn : n ≠ 0 := NeZero.ne n
  funext z
  change @Eq E'' (mfderiv I I'' (φ ∘ ψ) (ψ.symm (φ.symm z)) (V (ψ.symm (φ.symm z))))
    (mfderiv I' I'' φ (φ.symm z) (mfderiv I I' ψ (ψ.symm (φ.symm z)) (V (ψ.symm (φ.symm z)))))
  have hcomp := mfderiv_comp_apply (ψ.symm (φ.symm z))
    (φ.mdifferentiable hn (ψ (ψ.symm (φ.symm z)))) (ψ.mdifferentiable hn (ψ.symm (φ.symm z)))
    (V (ψ.symm (φ.symm z)))
  change @Eq E'' (mfderiv I I'' (φ ∘ ψ) (ψ.symm (φ.symm z)) (V (ψ.symm (φ.symm z))))
    ((fun w ↦ (mfderiv I' I'' φ w (mfderiv I I' ψ (ψ.symm (φ.symm z)) (V (ψ.symm (φ.symm z)))) :
      E'')) (ψ (ψ.symm (φ.symm z)))) at hcomp
  rwa [ψ.apply_symm_apply] at hcomp
/-- Pushing forward by `ψ` and then by `ψ.symm` returns the original vector field at `x`. -/
@[simp, grind =]
theorem diffeomorphPushforward_symm_apply [NeZero n] (ψ : M ≃ₘ^n⟮I, I'⟯ M')
    (V : (x : M) → TangentSpace I x) (x : M) :
    diffeomorphPushforward ψ.symm (diffeomorphPushforward ψ V) x = V x := by
  rw [← diffeomorphPushforward_trans ψ ψ.symm V, Diffeomorph.self_trans_symm,
    diffeomorphPushforward_refl]
/-- Pushforward of the zero vector field is zero. -/
@[simp, grind =]
theorem diffeomorphPushforward_zero (ψ : M ≃ₘ^n⟮I, I'⟯ M') :
    diffeomorphPushforward ψ (0 : (x : M) → TangentSpace I x) = 0 := by
  funext y; simp only [diffeomorphPushforward_def, Pi.zero_apply, map_zero]; rfl
/-- Pushforward distributes over vector-field addition. -/
@[simp, grind =]
theorem diffeomorphPushforward_add (ψ : M ≃ₘ^n⟮I, I'⟯ M') (V W : (x : M) → TangentSpace I x) :
    diffeomorphPushforward ψ (V + W) = diffeomorphPushforward ψ V + diffeomorphPushforward ψ W := by
  funext y; simp only [diffeomorphPushforward_def, Pi.add_apply, map_add]; rfl
/-- Pushforward commutes with constant scalar multiplication. -/
@[simp, grind =]
theorem diffeomorphPushforward_const_smul (ψ : M ≃ₘ^n⟮I, I'⟯ M') (c : 𝕜)
    (V : (x : M) → TangentSpace I x) :
    diffeomorphPushforward ψ (c • V) = c • diffeomorphPushforward ψ V := by
  funext y; simp only [diffeomorphPushforward_def, Pi.smul_apply, map_smul]; rfl
/-- Pushforward commutes with vector-field negation. -/
@[simp, grind =]
theorem diffeomorphPushforward_neg (ψ : M ≃ₘ^n⟮I, I'⟯ M') (V : (x : M) → TangentSpace I x) :
    diffeomorphPushforward ψ (-V) = -diffeomorphPushforward ψ V := by
  funext y; simp only [diffeomorphPushforward_def, Pi.neg_apply, map_neg]; rfl

/-- Smoothness of `diffeomorphPushforward`: if `ψ` is a `C^n` diffeomorphism with `m + 1 ≤ n` and
`V` is a `C^m` vector field, then `diffeomorphPushforward ψ V` is `C^m`. -/
theorem contMDiff_diffeomorphPushforward [CompleteSpace E'] [IsManifold I 1 M] [IsManifold I' 1 M']
    {m : ℕ∞ω} (ψ : M ≃ₘ^n⟮I, I'⟯ M') {V : (x : M) → TangentSpace I x}
    (hV : CMDiff m (T% V)) (hmn : m + 1 ≤ n) :
    CMDiff m (T% (diffeomorphPushforward ψ V)) := by
  have hn : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp) hmn)
  have : NeZero n := ⟨hn⟩
  rw [diffeomorphPushforward_eq_mpullback]
  exact hV.mpullback_vectorField ψ.symm.contMDiff (fun y ↦ ψ.symm.isInvertible_mfderiv hn) hmn

/-- **Naturality of the Lie bracket under diffeomorphism pushforward**: a sufficiently smooth
diffeomorphism `ψ` (`minSmoothness 𝕜 2 ≤ n`, in particular `n = ∞`) satisfies
`ψ_* [V, W] = [ψ_* V, ψ_* W]` at every point where `V` and `W` are differentiable. -/
theorem diffeomorphPushforward_mlieBracket [CompleteSpace E']
    [IsManifold I (minSmoothness 𝕜 2) M] [IsManifold I' (minSmoothness 𝕜 2) M']
    (ψ : M ≃ₘ^n⟮I, I'⟯ M') {V W : (x : M) → TangentSpace I x} {y : M'}
    (hV : MDiffAt (T% V) (ψ.symm y)) (hW : MDiffAt (T% W) (ψ.symm y))
    (hn : minSmoothness 𝕜 2 ≤ n) :
    diffeomorphPushforward ψ (VectorField.mlieBracket I V W) y =
      VectorField.mlieBracket I' (diffeomorphPushforward ψ V) (diffeomorphPushforward ψ W) y := by
  have hn0 : n ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℕ∞ω) < 2) (le_minSmoothness.trans hn))
  have : NeZero n := ⟨hn0⟩
  rw [diffeomorphPushforward_eq_mpullback, diffeomorphPushforward_eq_mpullback,
    diffeomorphPushforward_eq_mpullback]
  exact VectorField.mpullback_mlieBracket hV hW (ψ.symm.contMDiff y) hn

/-- Smooth specialization of `diffeomorphPushforward_mlieBracket` (`n = ∞`) over an `RCLike`
field (such as `ℝ`). -/
@[simp]
theorem diffeomorphPushforward_mlieBracket_smooth [IsRCLikeNormedField 𝕜] [CompleteSpace E']
    [IsManifold I ∞ M] [IsManifold I' ∞ M']
    (ψ : M ≃ₘ⟮I, I'⟯ M') {V W : (x : M) → TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W)) :
    diffeomorphPushforward ψ (VectorField.mlieBracket I V W) =
      VectorField.mlieBracket I' (diffeomorphPushforward ψ V) (diffeomorphPushforward ψ W) := by
  have h2 : minSmoothness 𝕜 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have : IsManifold I (minSmoothness 𝕜 2) M := .of_le (n := ∞) h2
  have : IsManifold I' (minSmoothness 𝕜 2) M' := .of_le (n := ∞) h2
  funext y
  exact diffeomorphPushforward_mlieBracket ψ (hV.mdifferentiable (by simp) _)
    (hW.mdifferentiable (by simp) _) h2

end DiffeomorphPushforward

section FlowInvarianceOfGenerator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]

/-- Every time-`t` diffeomorphism of a complete `C^n` vector field `W` pushes `W` forward to
itself. -/
@[simp]
theorem diffeomorphPushforward_globalFlowDiffeomorph_self {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    {W : (x : M) → TangentSpace I x} (hW : ContMDiff I I.tangent n (T% W))
    (hc : IsCompleteVectorField W) (t : ℝ) :
    diffeomorphPushforward (globalFlowDiffeomorph hc hn hW t) W = W := by
  have hW1 : ContMDiff I I.tangent 1 (T% W) := hW.of_le (by exact_mod_cast hn)
  funext x
  rw [diffeomorphPushforward_def, coe_globalFlowDiffeomorph]
  have h := mfderiv_globalFlow_apply_self hW1 hc t ((globalFlowDiffeomorph hc hn hW t).symm x)
  have hpt : globalFlow W hW1 hc t ((globalFlowDiffeomorph hc hn hW t).symm x) = x := by
    rw [← globalFlowDiffeomorph_apply hc hn hW t, Diffeomorph.apply_symm_apply]
  exact h.trans (congrArg (fun z ↦ (W z : E)) hpt)

end FlowInvarianceOfGenerator

/-! ### Lie Derivatives of Vector Fields Along Maximal and Global Flows -/

section FlowLieDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem clm_comp_hasDerivAt
    {F₁ F₂ : Type*} [AddCommGroup F₁] [TopologicalSpace F₁] [Module ℝ F₁] [ContinuousSMul ℝ F₁]
    [AddCommGroup F₂] [TopologicalSpace F₂] [Module ℝ F₂] [ContinuousSMul ℝ F₂]
    (L : F₁ →L[ℝ] F₂) {f : ℝ → F₁} {f' : F₁} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ L (f s)) (L f') t := by
  rw [HasDerivAt, hasDerivAtFilter_iff_hasFDerivAtFilter] at hf ⊢
  refine .of_isLittleOTVS <| (calc
    (fun p : ℝ × ℝ ↦ L (f p.1 - f p.2 - (ContinuousLinearMap.toSpanSingleton ℝ f') (p.1 - p.2)))
      =O[ℝ; 𝓝 t ×ˢ pure t]
        fun p ↦ f p.1 - f p.2 - (ContinuousLinearMap.toSpanSingleton ℝ f') (p.1 - p.2) :=
      L.isBigOTVS_comp
    _ =o[ℝ; 𝓝 t ×ˢ pure t] fun p ↦ p.1 - p.2 := hf.isLittleOTVS).congr_left fun p ↦ by
      simp [map_sub, map_smul]

private theorem hasDerivAt_tangentSpace_iff {x : M} {f : ℝ → TangentSpace I x}
    {f' : TangentSpace I x} {t : ℝ} :
    HasDerivAt f f' t ↔
      HasDerivAt (fun s ↦ tangentSpaceCastModel I x (f s)) (tangentSpaceCastModel I x f') t :=
  ⟨clm_comp_hasDerivAt (tangentSpaceCastModel I x).toContinuousLinearMap, fun h ↦ by
    simpa using clm_comp_hasDerivAt (tangentSpaceCastModel I x).symm.toContinuousLinearMap h⟩

private theorem hasDerivAt_tangentSpace_deriv {x : M} {f : ℝ → TangentSpace I x}
    {f' : TangentSpace I x} {t : ℝ} (hf : HasDerivAt f f' t) :
    deriv f t = f' := by
  rw [deriv, hf.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]

private theorem hasDerivAt_tangentSpace_const {x : M} (t : ℝ) (v : TangentSpace I x) :
    HasDerivAt (fun _ : ℝ ↦ v) 0 t := by
  rw [hasDerivAt_tangentSpace_iff, map_zero]
  exact hasDerivAt_const t (tangentSpaceCastModel I x v)

private theorem deriv_tangentSpace_const {x : M} (t : ℝ) (v : TangentSpace I x) :
    deriv (fun _ : ℝ ↦ v) t = 0 :=
  hasDerivAt_tangentSpace_deriv (hasDerivAt_tangentSpace_const t v)

variable [BoundarylessManifold I M]

private theorem range_mem_nhds_extChartAt_self (y : M) :
    range I ∈ 𝓝 (extChartAt I y y) :=
  range_mem_nhds_isInteriorPoint (BoundarylessManifold.isInteriorPoint (I := I) (x := y))

private theorem extChartAt_target_mem_nhds_self (y : M) :
    (extChartAt I y).target ∈ 𝓝 (extChartAt I y y) :=
  mem_nhds_iff.mpr ⟨interior (extChartAt I y).target, interior_subset, isOpen_interior,
    I.isInteriorPoint_iff.mp (BoundarylessManifold.isInteriorPoint (I := I) (x := y))⟩

variable [CompleteSpace E] [IsManifold I 2 M]

/-- Master local chart calculation on a boundaryless Banach manifold: if `ψ : ℝ → M → M` is jointly
`C²` at `(t, y)`, equals the identity near `y` at time `t`, and moves points near `y` with velocity
`W`, then `u ↦ VectorField.mpullback I I (ψ u) (X u) y` has derivative
`deriv (fun u ↦ X u y) t + VectorField.mlieBracket I W (X t) y` at `u = t`. -/
private theorem hasDerivAt_mpullback_vectorField_of_eq_id {ψ : ℝ → M → M}
    {W : (x : M) → TangentSpace I x} {X : ℝ → (x : M) → TangentSpace I x} {t : ℝ} {y : M}
    (hid : ∀ᶠ x in 𝓝 y, ψ t x = x)
    (hsmooth : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 2 (uncurry ψ) (t, y))
    (hvel : ∀ᶠ x in 𝓝 y,
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ ψ u x) t
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (W (ψ t x))))
    (hX : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I.tangent
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (t, y)) :
    HasDerivAt (fun u ↦ VectorField.mpullback I I (ψ u) (X u) y)
      (deriv (fun u ↦ X u y) t + VectorField.mlieBracket I W (X t) y) t := by
  have : IsManifold I 1 M := .of_le one_le_two
  have hrange : range I ∈ 𝓝 (extChartAt I y y) := range_mem_nhds_extChartAt_self y
  have htarget : (extChartAt I y).target ∈ 𝓝 (extChartAt I y y) :=
    extChartAt_target_mem_nhds_self y
  have hsymm_smooth : ContMDiffAt 𝓘(ℝ, E) I 2 (extChartAt I y).symm (extChartAt I y y) :=
    (contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := 2) y).contMDiffAt hrange
  have hsymm_cont : ContinuousAt (extChartAt I y).symm (extChartAt I y y) :=
    hsymm_smooth.continuousAt
  let G : ℝ × E → E := fun p ↦ extChartAt I y (ψ p.1 ((extChartAt I y).symm p.2))
  have hGsmooth : ContDiffAt ℝ 2 G (t, extChartAt I y y) := by
    have hpair : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) 2
        (fun p : ℝ × E ↦ (p.1, (extChartAt I y).symm p.2)) (t, extChartAt I y y) :=
      contMDiffAt_fst.prodMk (hsymm_smooth.comp (t, extChartAt I y y) contMDiffAt_snd)
    have hcomp := (contMDiffAt_extChartAt (I := I) (n := 2) (x := y)).comp_of_eq
      (hsmooth.comp_of_eq hpair (Prod.ext rfl (extChartAt_to_inv y))) (by
        simp only [Function.comp_apply, uncurry_apply_pair, extChartAt_to_inv]
        exact hid.self_of_nhds)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at hcomp
  have hGt_nhds : (fun z ↦ G (t, z)) =ᶠ[𝓝 (extChartAt I y y)] id := by
    have hid' : ∀ᶠ z in 𝓝 (extChartAt I y y),
        ψ t ((extChartAt I y).symm z) = (extChartAt I y).symm z :=
      hsymm_cont.tendsto.eventually (p := fun x ↦ ψ t x = x) (by rwa [extChartAt_to_inv])
    filter_upwards [htarget, hid'] with z hz hzid
    simp only [G, hzid, id_eq]; exact (extChartAt I y).right_inv hz
  have hGt : G (t, extChartAt I y y) = extChartAt I y y := hGt_nhds.self_of_nhds
  let wc : E → E := VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I y).symm W (range I)
  let xc : ℝ × E → E :=
    fun p ↦ VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I y).symm (X p.1) (range I) p.2
  have hvel' : ∀ᶠ z in 𝓝 (extChartAt I y y), HasDerivAt (fun u ↦ G (u, z)) (wc z) t := by
    have hnear : ∀ᶠ z in 𝓝 (extChartAt I y y),
        HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ ψ u ((extChartAt I y).symm z)) t
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (W (ψ t ((extChartAt I y).symm z)))) ∧
        ψ t ((extChartAt I y).symm z) = (extChartAt I y).symm z :=
      hsymm_cont.tendsto.eventually
        (p := fun x ↦ HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ ψ u x) t
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (W (ψ t x))) ∧ ψ t x = x)
        (by rw [extChartAt_to_inv]; exact hvel.and hid)
    filter_upwards [htarget, hnear] with z hz ⟨hzv, hzid⟩
    have hsrc : ψ t ((extChartAt I y).symm z) ∈ (extChartAt I y).source :=
      hzid.symm ▸ (extChartAt I y).map_target hz
    refine (hzv.hasDerivAt_extChartAt_comp hsrc).congr_deriv ?_
    change _ = VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I y).symm W (range I) z
    conv_rhs => rw [← (extChartAt I y).right_inv hz, ← hzid]
    rw [VectorField.mpullbackWithin_extChartAt_symm_apply W hsrc]; rfl
  have hA : HasDerivAt (fun u ↦ fderiv ℝ (fun z ↦ G (u, z)) (extChartAt I y y))
      (fderiv ℝ wc (extChartAt I y y)) t :=
    ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt
      (by simpa only [minSmoothness_of_isRCLikeNormedField] using hGsmooth) hvel'
  have hAt : fderiv ℝ (fun z ↦ G (t, z)) (extChartAt I y y) = ContinuousLinearMap.id ℝ E := by
    rw [hGt_nhds.fderiv_eq, fderiv_id]
  have hAt_inv : (fderiv ℝ (fun z ↦ G (t, z)) (extChartAt I y y)).IsInvertible := by
    rw [hAt]; exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E)
  have hxc_diff : DifferentiableAt ℝ xc (t, extChartAt I y y) := by
    have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I y).symm (extChartAt I y y) :=
      (hsymm_smooth.of_le one_le_two).mdifferentiableAt one_ne_zero
    have hpair_md : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I)
        (fun p : ℝ × E ↦ (p.1, (extChartAt I y).symm p.2)) (t, extChartAt I y y) :=
      mdifferentiableAt_fst.prodMk (hsymm_md.comp (t, extChartAt I y y) mdifferentiableAt_snd)
    let F_tot : ℝ × E → TangentBundle I M :=
      fun p ↦ ⟨(extChartAt I y).symm p.2, X p.1 ((extChartAt I y).symm p.2)⟩
    have hX_comp : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I.tangent F_tot
        (t, extChartAt I y y) := by
      have hpt : ((t, (extChartAt I y).symm (extChartAt I y y)) : ℝ × M) = (t, y) :=
        Prod.ext rfl (extChartAt_to_inv y)
      exact (hpt ▸ hX).comp (t, extChartAt I y y) hpair_md
    rw [mdifferentiableAt_totalSpace] at hX_comp
    have htriv := hX_comp.2
    have hbase : (F_tot (t, extChartAt I y y)).proj = y := extChartAt_to_inv y
    rw [hbase, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
      mdifferentiableAt_iff_differentiableAt] at htriv
    refine htriv.congr_of_eventuallyEq ?_
    filter_upwards [prod_mem_nhds univ_mem htarget] with p hp
    have h1 := VectorField.mpullbackWithin_extChartAt_symm_apply (X p.1)
      ((extChartAt I y).map_target hp.2)
    rw [(extChartAt I y).right_inv hp.2] at h1; exact h1
  have hb : HasDerivAt (fun u ↦ xc (u, G (u, extChartAt I y y)))
      (tangentSpaceCastModel I y (deriv (fun u ↦ X u y) t) +
        fderiv ℝ (fun z ↦ xc (t, z)) (extChartAt I y y) (wc (extChartAt I y y))) t := by
    have hchain := TauCeti.hasDerivAt_comp_prodMk (F := xc)
      (γ := fun u ↦ G (u, extChartAt I y y)) (by rwa [hGt]) hvel'.self_of_nhds
    have htime : timeFDeriv xc t (extChartAt I y y) =
        tangentSpaceCastModel I y (deriv (fun u ↦ X u y) t) := by
      have hp := hasDerivAt_parameterCurve hxc_diff
      have hself : (fun s ↦ xc (s, extChartAt I y y)) =
          fun s ↦ tangentSpaceCastModel I y (X s y) := by
        funext s
        rw [show xc (s, extChartAt I y y) = _ from
          VectorField.mpullbackWithin_extChartAt_symm_self (X s) y]; rfl
      rw [hself] at hp
      have hp_ts : HasDerivAt (fun s ↦ X s y)
          ((tangentSpaceCastModel I y).symm (timeFDeriv xc t (extChartAt I y y))) t := by
        rw [hasDerivAt_tangentSpace_iff, ContinuousLinearEquiv.apply_symm_apply]; exact hp
      rw [hasDerivAt_tangentSpace_deriv hp_ts, ContinuousLinearEquiv.apply_symm_apply]
    have hspat : spatialFDeriv (𝕜 := ℝ) xc (extChartAt I y y) t =
        fderiv ℝ (fun z ↦ xc (t, z)) (extChartAt I y y) := (fderiv_timeSlice hxc_diff).symm
    rwa [hGt, htime, hspat] at hchain
  have hprod := hA.clm_inverse_apply_of_completeSpace hAt_inv hb
  have hev_pull :
      (fun u ↦ tangentSpaceCastModel I y (VectorField.mpullback I I (ψ u) (X u) y)) =ᶠ[𝓝 t]
        fun u ↦ (fderiv ℝ (fun z ↦ G (u, z)) (extChartAt I y y)).inverse
          (xc (u, G (u, extChartAt I y y))) := by
    have hψ_near := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hsmooth.of_le one_le_two)
    have hu_md : ∀ᶠ u in 𝓝 t, MDifferentiableAt I I (ψ u) y := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hψ_near]
        with u hu
      exact (hu.comp_of_eq (contMDiffAt_const.prodMk contMDiffAt_id) rfl).mdifferentiableAt
        one_ne_zero
    have hu_src : ∀ᶠ u in 𝓝 t, ψ u y ∈ (extChartAt I y).source := by
      have hcont_u : ContinuousAt (fun u ↦ ψ u y) t :=
        (hsmooth.comp_of_eq (contMDiffAt_id.prodMk contMDiffAt_const) rfl).continuousAt
      exact hcont_u.preimage_mem_nhds (hid.self_of_nhds.symm ▸ extChartAt_source_mem_nhds y)
    filter_upwards [hu_md, hu_src] with u hu hsrc
    let Tc : E →L[ℝ] E := tangentCoordChange I (ψ u y) y (ψ u y)
    let Tc' : E →L[ℝ] E := tangentCoordChange I y (ψ u y) (ψ u y)
    let Du : E →L[ℝ] E := (tangentSpaceCastModel I (ψ u y)).toContinuousLinearMap.comp
      ((mfderiv I I (ψ u) y).comp (tangentSpaceCastModel I y).symm.toContinuousLinearMap)
    have hTc_left : Tc'.comp Tc = ContinuousLinearMap.id ℝ E := by
      ext v; exact (tangentCoordChange_comp
        ⟨⟨mem_extChartAt_source (ψ u y), hsrc⟩, mem_extChartAt_source (ψ u y)⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source (ψ u y)))
    have hTc_right : Tc.comp Tc' = ContinuousLinearMap.id ℝ E := by
      ext v; exact (tangentCoordChange_comp
        ⟨⟨hsrc, mem_extChartAt_source (ψ u y)⟩, hsrc⟩).trans (tangentCoordChange_self hsrc)
    have hTc_inv : Tc.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse hTc_right hTc_left
    have hTc_inv_eq : Tc.inverse = Tc' := ContinuousLinearMap.inverse_eq hTc_right hTc_left
    have hfderiv_G : fderiv ℝ (fun z ↦ G (u, z)) (extChartAt I y y) = Tc.comp Du := by
      have hfw := hu.continuousAt.fderivWithin_extChartAt_comp_extChartAt_symm (I := I) (I' := I)
        (mem_extChartAt_source y) hsrc
      rw [fderivWithin_of_mem_nhds hrange] at hfw
      refine hfw.trans (ContinuousLinearMap.ext fun v ↦ ?_)
      change Tc ((mfderiv I I (ψ u) y : E →L[ℝ] E) (tangentCoordChange I y y y v)) = (Tc.comp Du) v
      rw [tangentCoordChange_self (mem_extChartAt_source y)]
      rfl
    have hGu : G (u, extChartAt I y y) = extChartAt I y (ψ u y) := by
      simp only [G, extChartAt_to_inv]
    have hxc_eq : xc (u, extChartAt I y (ψ u y)) =
        Tc (tangentSpaceCastModel I (ψ u y) (X u (ψ u y))) := by
      change VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I y).symm (X u) (range I)
          (extChartAt I y (ψ u y)) = _
      rw [VectorField.mpullbackWithin_extChartAt_symm_apply (X u) hsrc]; rfl
    rw [hfderiv_G, hGu, hxc_eq, hTc_inv.inverse_comp_apply_of_left, hTc_inv_eq,
      show Tc' (Tc (tangentSpaceCastModel I (ψ u y) (X u (ψ u y)))) =
        tangentSpaceCastModel I (ψ u y) (X u (ψ u y)) from DFunLike.congr_fun hTc_left _]
    simp only [Du, ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearMap.inverse_comp_equiv,
      ContinuousLinearEquiv.symm_symm, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      VectorField.mpullback_apply]
  rw [hasDerivAt_tangentSpace_iff, map_add]
  refine (hprod.congr_of_eventuallyEq hev_pull).congr_deriv ?_
  rw [hAt, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, hGt]
  have hbr : fderiv ℝ (fun z ↦ xc (t, z)) (extChartAt I y y) (wc (extChartAt I y y)) -
      fderiv ℝ wc (extChartAt I y y) (xc (t, extChartAt I y y)) =
      tangentSpaceCastModel I y (VectorField.mlieBracket I W (X t) y) := by
    have hset : (extChartAt I y).symm ⁻¹' univ ∩ range I ∈ 𝓝 (extChartAt I y y) := by
      simpa only [preimage_univ, univ_inter] using hrange
    rw [← fderivWithin_of_mem_nhds hset, ← fderivWithin_of_mem_nhds hset]
    have h3 := VectorField.lieBracketWithin_mpullbackWithin_extChartAt_symm W (X t) univ y
    rw [VectorField.mlieBracketWithin_univ] at h3; exact h3
  rw [add_sub_assoc, hbr]

section MaximalFlow

variable [T2Space M]

private theorem hasDerivAt_mpullback_vectorField_flowOf_family_zero
    {W : (x : M) → TangentSpace I x} {X : ℝ → (x : M) → TangentSpace I x} {y : M}
    (hW : ContMDiff I I.tangent 2 (T% W))
    (hX : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I.tangent
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (0, y)) :
    HasDerivAt (fun s ↦ VectorField.mpullback I I (flowOf W s) (X s) y)
      (deriv (fun s ↦ X s y) 0 + VectorField.mlieBracket I W (X 0) y) 0 := by
  have : IsManifold I 1 M := .of_le one_le_two
  have hW1 : ContMDiff I I.tangent 1 (T% W) := hW.of_le one_le_two
  refine hasDerivAt_mpullback_vectorField_of_eq_id (ψ := flowOf W) (W := W) (X := X)
    (Eventually.of_forall (flowOf_zero W))
    ((contMDiffOn_flowOf (n := 2) one_le_two hW).contMDiffAt
      ((isOpen_flowDomain hW1).mem_nhds (mem_flowDomain_zero hW1 y)))
    (Eventually.of_forall fun z ↦ ?_) hX
  have hopen : {s | (s, z) ∈ flowDomain W} ∈ 𝓝 (0 : ℝ) :=
    ((isOpen_flowDomain hW1).preimage (continuous_id.prodMk continuous_const)).mem_nhds
      (mem_flowDomain_zero hW1 z)
  exact ((isMIntegralCurveOn_flowOf hW1 z).isMIntegralCurveAt hopen).hasMFDerivAt

private theorem isInvertible_mfderiv_flowOf {W : (x : M) → TangentSpace I x}
    (hW : ContMDiff I I.tangent 1 (T% W)) {s₀ : ℝ} {x : M} (hs₀ : (s₀, x) ∈ flowDomain W) :
    (mfderiv I I (flowOf W s₀) x).IsInvertible := by
  have : IsManifold I 1 M := .of_le one_le_two
  have hD := isOpen_flowDomain hW
  let y := flowOf W s₀ x
  have hneg : (-s₀, y) ∈ flowDomain W := neg_mem_flowDomain_flowOf hW hs₀
  have hφ_pos : MDifferentiableAt I I (flowOf W s₀) x :=
    (contMDiffAt_flowOf_comp le_rfl hW contMDiffAt_const contMDiffAt_id hs₀).mdifferentiableAt
      one_ne_zero
  have hφ_neg : MDifferentiableAt I I (flowOf W (-s₀)) y :=
    (contMDiffAt_flowOf_comp le_rfl hW contMDiffAt_const contMDiffAt_id hneg).mdifferentiableAt
      one_ne_zero
  have hev_left : (flowOf W (-s₀) ∘ flowOf W s₀) =ᶠ[𝓝 x] id := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually_mem
      (hD.mem_nhds hs₀)] with z hz
    exact flowOf_neg_flowOf hW hz
  have hev_right : (flowOf W s₀ ∘ flowOf W (-s₀)) =ᶠ[𝓝 y] id := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually_mem
      (hD.mem_nhds hneg)] with z hz
    simp only [Function.comp_apply, id_eq]
    have hz' := flowOf_neg_flowOf hW hz; rwa [neg_neg] at hz'
  let A : E →L[ℝ] E := mfderiv I I (flowOf W s₀) x
  let B : E →L[ℝ] E := mfderiv I I (flowOf W (-s₀)) y
  refine ContinuousLinearMap.IsInvertible.of_inverse (f := A) (g := B) ?_ ?_
  · have hxy : flowOf W (-s₀) y = x := flowOf_neg_flowOf hW hs₀
    have hcomp := mfderiv_comp y (hxy.symm ▸ hφ_pos) hφ_neg
    rw [hev_right.mfderiv_eq, mfderiv_id] at hcomp
    change ContinuousLinearMap.id ℝ E =
      ((fun z ↦ (mfderiv I I (flowOf W s₀) z : E →L[ℝ] E)) (flowOf W (-s₀) y)).comp B at hcomp
    rw [hxy] at hcomp; exact hcomp.symm
  · have hcomp := mfderiv_comp x hφ_neg hφ_pos
    rw [hev_left.mfderiv_eq, mfderiv_id] at hcomp; exact hcomp.symm

/-- **Time-dependent pullback derivative along a maximal flow.** If `(s₀, x) ∈ flowDomain W` for a
`C²` vector field `W` and `X` is jointly differentiable at `(s₀, flowOf W s₀ x)`, then
`s ↦ VectorField.mpullback I I (flowOf W s) (X s) x` has derivative
`VectorField.mpullback I I (flowOf W s₀) (fun y ↦ deriv (fun s ↦ X s y) s₀ + [W, X s₀] y) x`
at `s = s₀`. -/
theorem hasDerivAt_mpullback_vectorField_flowOf_family
    {W : (x : M) → TangentSpace I x} {X : ℝ → (x : M) → TangentSpace I x} {s₀ : ℝ} {x : M}
    (hW : ContMDiff I I.tangent 2 (T% W)) (hs₀ : (s₀, x) ∈ flowDomain W)
    (hX : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I.tangent
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (s₀, flowOf W s₀ x)) :
    HasDerivAt (fun s ↦ VectorField.mpullback I I (flowOf W s) (X s) x)
      (VectorField.mpullback I I (flowOf W s₀)
        (fun y ↦ deriv (fun s ↦ X s y) s₀ + VectorField.mlieBracket I W (X s₀) y) x) s₀ := by
  have : IsManifold I 1 M := .of_le one_le_two
  have hW1 : ContMDiff I I.tangent 1 (T% W) := hW.of_le one_le_two
  let y := flowOf W s₀ x
  let X' : ℝ → (z : M) → TangentSpace I z := fun h z ↦ X (h + s₀) z
  have hX' : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I.tangent
      (fun p : ℝ × M ↦ (⟨p.2, X' p.1 p.2⟩ : TangentBundle I M)) (0, y) := by
    have hshift : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I)
        (fun p : ℝ × M ↦ (p.1 + s₀, p.2)) (0, y) :=
      ((contMDiffAt_fst.add contMDiffAt_const).prodMk contMDiffAt_snd).mdifferentiableAt one_ne_zero
    have hpt : ((0 + s₀, y) : ℝ × M) = (s₀, y) := Prod.ext (zero_add s₀) rfl
    exact (hpt ▸ hX).comp (0, y) hshift
  have h0 : HasDerivAt
      (fun h ↦ tangentSpaceCastModel I y (VectorField.mpullback I I (flowOf W h) (X' h) y))
      (tangentSpaceCastModel I y (deriv (fun h ↦ X' h y) 0 + VectorField.mlieBracket I W (X' 0) y))
      (s₀ - s₀) := by
    simpa only [sub_self] using
      hasDerivAt_tangentSpace_iff.mp (hasDerivAt_mpullback_vectorField_flowOf_family_zero hW hX')
  have h0_shift := h0.comp_sub_const s₀ s₀
  let L : TangentSpace I y →L[ℝ] TangentSpace I x := (mfderiv I I (flowOf W s₀) x).inverse
  have hL := clm_comp_hasDerivAt L (hasDerivAt_tangentSpace_iff.mpr h0_shift)
  rw [hasDerivAt_tangentSpace_iff] at hL ⊢
  have hD := isOpen_flowDomain hW1
  have hφ_s₀ : ContMDiffAt I I 2 (flowOf W s₀) x :=
    contMDiffAt_flowOf_comp (n := 2) one_le_two hW contMDiffAt_const contMDiffAt_id hs₀
  have hev_dom : ∀ᶠ p in 𝓝 ((0 : ℝ), x),
      (s₀, p.2) ∈ flowDomain W ∧ (p.1, flowOf W s₀ p.2) ∈ flowDomain W :=
    ((continuous_const.prodMk continuous_snd).continuousAt.eventually_mem (hD.mem_nhds hs₀)).and
      ((continuousAt_fst.prodMk (hφ_s₀.continuousAt.comp continuousAt_snd)).eventually_mem
        (hD.mem_nhds (mem_flowDomain_zero hW1 y)))
  rw [nhds_prod_eq] at hev_dom
  have hsub_tendsto : Tendsto (fun s ↦ s - s₀) (𝓝 s₀) (𝓝 0) := by
    simpa using (continuous_sub_right s₀).tendsto s₀
  have hev_eq : (fun s ↦ tangentSpaceCastModel I x (VectorField.mpullback I I (flowOf W s) (X s) x))
      =ᶠ[𝓝 s₀] fun s ↦ tangentSpaceCastModel I x
        (L (VectorField.mpullback I I (flowOf W (s - s₀)) (X' (s - s₀)) y)) := by
    have hinv_s₀ : (mfderiv I I (flowOf W s₀) x).IsInvertible :=
      isInvertible_mfderiv_flowOf hW1 hs₀
    filter_upwards [hsub_tendsto.eventually hev_dom.curry] with s hs
    have hcomp_nhds : flowOf W s =ᶠ[𝓝 x] flowOf W (s - s₀) ∘ flowOf W s₀ := by
      filter_upwards [hs] with z hz
      have hadd := (flowOf_add hW1 hz.1 hz.2).2
      rw [add_sub_cancel] at hadd; exact hadd.symm
    have hφ_diff : MDifferentiableAt I I (flowOf W (s - s₀)) y :=
      (contMDiffAt_flowOf_comp le_rfl hW1 contMDiffAt_const contMDiffAt_id hs.self_of_nhds.2)
        |>.mdifferentiableAt one_ne_zero
    have hpull := VectorField.mpullbackWithin_comp_of_right (I := I) (I' := I) (I'' := I)
      (g := flowOf W (s - s₀)) (f := flowOf W s₀) (V := X s) (s := univ) (t := univ)
      (x₀ := x) hφ_diff.mdifferentiableWithinAt (mapsTo_univ _ _) (uniqueMDiffWithinAt_univ I)
      (by simpa only [mfderivWithin_univ] using hinv_s₀)
    simp only [VectorField.mpullbackWithin_univ] at hpull
    have hcongr : tangentSpaceCastModel I x (VectorField.mpullback I I (flowOf W s) (X s) x) =
        tangentSpaceCastModel I x
          (VectorField.mpullback I I (flowOf W (s - s₀) ∘ flowOf W s₀) (X s) x) := by
      have hmfd := hcomp_nhds.mfderiv_eq (I := I) (I' := I)
      have hmfd_E : (mfderiv I I (flowOf W s) x : E →L[ℝ] E) =
          mfderiv I I (flowOf W (s - s₀) ∘ flowOf W s₀) x := by
        ext v; exact DFunLike.congr_fun hmfd v
      change (mfderiv I I (flowOf W s) x : E →L[ℝ] E).inverse
          (tangentSpaceCastModel I (flowOf W s x) (X s (flowOf W s x))) =
        (mfderiv I I (flowOf W (s - s₀) ∘ flowOf W s₀) x : E →L[ℝ] E).inverse
          (tangentSpaceCastModel I ((flowOf W (s - s₀) ∘ flowOf W s₀) x)
            (X s ((flowOf W (s - s₀) ∘ flowOf W s₀) x)))
      rw [hmfd_E]
      exact congrArg (fun p : M ↦
        (mfderiv I I (flowOf W (s - s₀) ∘ flowOf W s₀) x : E →L[ℝ] E).inverse
          (tangentSpaceCastModel I p (X s p))) hcomp_nhds.self_of_nhds
    have hX'_eq : X' (s - s₀) = X s := by funext z; simp [X', sub_add_cancel]
    rw [hcongr, hpull, hX'_eq]; rfl
  refine (hL.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  have hX'0 : X' 0 = X s₀ := by funext z; simp [X']
  have hderiv_shift : deriv (fun h ↦ X' h y) 0 = deriv (fun s ↦ X s y) s₀ := by
    have hslice : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun s : ℝ ↦ (s, y)) s₀ :=
      ((contMDiffAt_id (I := 𝓘(ℝ, ℝ))).prodMk contMDiffAt_const).mdifferentiableAt one_ne_zero
    have hsec : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
        (fun s : ℝ ↦ (⟨y, X s y⟩ : TangentBundle I M)) s₀ :=
      MDifferentiableAt.comp (f := fun s : ℝ ↦ (s, y)) s₀ hX hslice
    have htriv : DifferentiableAt ℝ (fun s : ℝ ↦ tangentSpaceCastModel I y (X s y)) s₀ := by
      have h2 := ((mdifferentiableAt_totalSpace _ _).mp hsec).2
      rw [mdifferentiableAt_iff_differentiableAt] at h2
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      change tangentSpaceCastModel I y (X s y) =
        (trivializationAt E (TangentSpace I) y ⟨y, X s y⟩).2
      rw [TangentBundle.trivializationAt_apply]
      change tangentSpaceCastModel I y (X s y) =
        tangentCoordChange I y y y (tangentSpaceCastModel I y (X s y))
      rw [tangentCoordChange_self (mem_extChartAt_source y)]
    have hd : DifferentiableAt ℝ (fun s ↦ X s y) s₀ :=
      (((tangentSpaceCastModel I y).symm.toContinuousLinearMap.hasFDerivAt.comp s₀
        htriv.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
          simp)).differentiableAt
    have hf : HasFDerivAt (fun h ↦ X' h y) (fderiv ℝ (fun s ↦ X s y) s₀) 0 := by
      have hd' := hd.hasFDerivAt
      rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_iff_isLittleOTVS, nhdsWithin_univ,
        ← map_add_right_nhds_zero s₀, isLittleOTVS_map (𝕜 := ℝ)] at hd'
      rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_iff_isLittleOTVS, nhdsWithin_univ]
      simpa [X', Function.comp_def] using hd'
    rw [deriv, deriv, hf.fderiv]
  rw [hX'0, hderiv_shift]; rfl

/-- **Autonomous pullback derivative along a maximal flow**:
`d/ds|_{s=s₀} ((flowOf W s)^* V) x = ((flowOf W s₀)^* [W, V]) x`. -/
theorem hasDerivAt_mpullback_vectorField_flowOf
    {W V : (x : M) → TangentSpace I x} {s₀ : ℝ} {x : M}
    (hW : ContMDiff I I.tangent 2 (T% W)) (hs₀ : (s₀, x) ∈ flowDomain W)
    (hV : MDiffAt (T% V) (flowOf W s₀ x)) :
    HasDerivAt (fun s ↦ VectorField.mpullback I I (flowOf W s) V x)
      (VectorField.mpullback I I (flowOf W s₀) (VectorField.mlieBracket I W V) x) s₀ := by
  have : IsManifold I 1 M := .of_le one_le_two
  have h := hasDerivAt_mpullback_vectorField_flowOf_family (X := fun _ ↦ V) hW hs₀
    (hV.comp (s₀, flowOf W s₀ x) mdifferentiableAt_snd)
  have h0 : (fun y ↦ deriv (fun _ : ℝ ↦ V y) s₀ + VectorField.mlieBracket I W V y) =
      VectorField.mlieBracket I W V := by funext y; rw [deriv_tangentSpace_const, zero_add]
  rwa [h0] at h

/-- **Autonomous pullback derivative along a global flow**: for a complete `C²` vector field `W`,
`d/ds|_{s=s₀} ((globalFlow W ... s)^* V) x = ((globalFlow W ... s₀)^* [W, V]) x`. -/
theorem hasDerivAt_mpullback_vectorField_globalFlow
    {W V : (x : M) → TangentSpace I x}
    (hW : ContMDiff I I.tangent 2 (T% W)) (hc : IsCompleteVectorField W) (s₀ : ℝ) (x : M)
    (hV : MDiffAt (T% V) (globalFlow W (hW.of_le one_le_two) hc s₀ x)) :
    HasDerivAt
      (fun s ↦ VectorField.mpullback I I (globalFlow W (hW.of_le one_le_two) hc s) V x)
      (VectorField.mpullback I I (globalFlow W (hW.of_le one_le_two) hc s₀)
        (VectorField.mlieBracket I W V) x) s₀ := by
  have : IsManifold I 1 M := .of_le one_le_two
  simp only [← flowOf_eq_globalFlow (hW.of_le one_le_two) hc] at hV ⊢
  exact hasDerivAt_mpullback_vectorField_flowOf hW (hc.mem_flowDomain s₀ x) hV

end MaximalFlow
end FlowLieDerivative

/-! ### Smooth Global-Flow Pullback, Pushforward, and Parameter-Equivariant Conjugation -/

section SmoothFlowConjugation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

private theorem le_infty_one : (1 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)

private theorem le_infty_two : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
private instance instNeZeroInfty : NeZero (∞ : ℕ∞ω) := ⟨by simp⟩

/-- **Flow pullback derivative (Lie derivative identity)** for smooth vector fields `V, W` with
`W` complete: `d/ds|_{s=s₀} ((Φ_s)^* V) x = ((Φ_{s₀})^* [W, V]) x`. -/
theorem hasDerivAt_mpullback_vectorField_globalFlowDiffeomorph
    {V W : (x : M) → TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W))
    (hcW : IsCompleteVectorField W) (s₀ : ℝ) (x : M) :
    HasDerivAt (fun s : ℝ ↦ VectorField.mpullback I I
        (globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW s) V x)
      (VectorField.mpullback I I (globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW s₀)
        (VectorField.mlieBracket I W V) x) s₀ := by
  have : IsManifold I 2 M := .of_le (n := ∞) le_infty_two
  have : IsManifold I 1 M := .of_le (n := ∞) le_infty_one
  simp only [coe_globalFlowDiffeomorph]
  exact hasDerivAt_mpullback_vectorField_globalFlow (hW.of_le le_infty_two)
    hcW s₀ x (hV.mdifferentiable (by simp) _)

/-- At `s₀ = 0`, `d/ds|_{s=0} ((Φ_s)^* V) x = VectorField.mlieBracket I W V x`. -/
theorem hasDerivAt_mpullback_vectorField_globalFlowDiffeomorph_zero
    {V W : (x : M) → TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W))
    (hcW : IsCompleteVectorField W) (x : M) :
    HasDerivAt (fun s : ℝ ↦ VectorField.mpullback I I
        (globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW s) V x)
      (VectorField.mlieBracket I W V x) 0 := by
  have h := hasDerivAt_mpullback_vectorField_globalFlowDiffeomorph hV hW hcW 0 x
  have h0 : ⇑(globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW 0) = id := by
    funext z; simp [globalFlowDiffeomorph_apply]
  rwa [h0, VectorField.mpullback_id] at h

/-- **Flow pushforward (conjugation) derivative**: for smooth `V, W` with `W` complete,
`d/ds|_{s=s₀} ((Φ_s)_* V) x = [(Φ_{s₀})_* V, W] x`. -/
theorem hasDerivAt_diffeomorphPushforward_globalFlowDiffeomorph
    {V W : (x : M) → TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W))
    (hcW : IsCompleteVectorField W) (s₀ : ℝ) (x : M) :
    HasDerivAt (fun s : ℝ ↦ diffeomorphPushforward
        (globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW s) V x)
      (VectorField.mlieBracket I
        (diffeomorphPushforward (globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW s₀) V)
        W x) s₀ := by
  have : IsManifold I 1 M := .of_le (n := ∞) le_infty_one
  let Φ : ℝ → M ≃ₘ⟮I, I⟯ M := globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW
  have hsymm_eq : ∀ s : ℝ, ⇑(Φ s).symm = ⇑(Φ (-s)) := fun s ↦ by funext z; simp [Φ]
  have hfun : (fun s : ℝ ↦ diffeomorphPushforward (Φ s) V x) =
      fun s : ℝ ↦ VectorField.mpullback I I (Φ (-s)) V x := by
    funext s; rw [diffeomorphPushforward_eq_mpullback (Φ s) V, hsymm_eq s]
  rw [hfun, hasDerivAt_tangentSpace_iff]
  have hpull := hasDerivAt_tangentSpace_iff.mp
    (hasDerivAt_mpullback_vectorField_globalFlowDiffeomorph hV hW hcW (-s₀) x)
  refine (hpull.scomp s₀ (hasDerivAt_neg s₀)).congr_deriv ?_
  have hswap : -VectorField.mlieBracket I W V = VectorField.mlieBracket I V W := by
    funext z; exact (VectorField.mlieBracket_swap_apply (V := V) (W := W)).symm
  rw [neg_one_smul, ← map_neg, ← VectorField.mpullback_neg_apply, hswap, ← hsymm_eq s₀]
  congr 1
  rw [show VectorField.mpullback I I (Φ s₀).symm (VectorField.mlieBracket I V W) x =
    diffeomorphPushforward (Φ s₀) (VectorField.mlieBracket I V W) x by
      rw [diffeomorphPushforward_eq_mpullback],
    diffeomorphPushforward_mlieBracket_smooth (Φ s₀) hV hW,
    diffeomorphPushforward_globalFlowDiffeomorph_self (n := (⊤ : ℕ∞)) le_top hW hcW s₀]

/-- At `s₀ = 0`, `d/ds|_{s=0} ((Φ_s)_* V) x = +VectorField.mlieBracket I V W x`. -/
theorem hasDerivAt_diffeomorphPushforward_globalFlowDiffeomorph_zero
    {V W : (x : M) → TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W))
    (hcW : IsCompleteVectorField W) (x : M) :
    HasDerivAt (fun s : ℝ ↦ diffeomorphPushforward
        (globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW s) V x)
      (VectorField.mlieBracket I V W x) 0 := by
  have : IsManifold I 1 M := .of_le (n := ∞) le_infty_one
  have h := hasDerivAt_diffeomorphPushforward_globalFlowDiffeomorph hV hW hcW 0 x
  have h0 : globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW 0 = Diffeomorph.refl I M ∞ := by
    ext z; simp [globalFlowDiffeomorph_apply]
  rwa [h0, diffeomorphPushforward_refl] at h

/-- **Time-dependent flow pullback product rule**:
`d/ds|_{s=s₀} ((Φ_s)^* (X s)) x = ((Φ_{s₀})^* (∂_s X|_{s₀} + [W, X s₀])) x`. -/
theorem hasDerivAt_mpullback_vectorField_globalFlowDiffeomorph_family
    {X : ℝ → (x : M) → TangentSpace I x} {W : (x : M) → TangentSpace I x}
    (hX : CMDiff ∞ (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hW : CMDiff ∞ (T% W)) (hcW : IsCompleteVectorField W) (s₀ : ℝ) (x : M) :
    HasDerivAt (fun s : ℝ ↦ VectorField.mpullback I I
        (globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW s) (X s) x)
      (VectorField.mpullback I I (globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW s₀)
        (fun y ↦ deriv (fun s ↦ X s y) s₀ + VectorField.mlieBracket I W (X s₀) y) x) s₀ := by
  have : IsManifold I 2 M := .of_le (n := ∞) le_infty_two
  have : IsManifold I 1 M := .of_le (n := ∞) le_infty_one
  simp only [coe_globalFlowDiffeomorph, ← flowOf_eq_globalFlow (hW.of_le le_infty_one) hcW]
  exact hasDerivAt_mpullback_vectorField_flowOf_family (hW.of_le le_infty_two)
    (hcW.mem_flowDomain s₀ x) (hX.mdifferentiable (by simp) _)

/-! #### Parameter-Equivariant Flow Conjugation -/

/-- **Parameter-equivariant pullback invariance**: if `∂_s (X s y) = [X s, W] y` for all `s, y` and
`W` is complete, then `(Φ_s)^* (X s) = X 0` for all `s : ℝ`. -/
theorem mpullback_globalFlowDiffeomorph_eq_of_hasDerivAt_mlieBracket
    {X : ℝ → (x : M) → TangentSpace I x} {W : (x : M) → TangentSpace I x}
    (hX : CMDiff ∞ (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hW : CMDiff ∞ (T% W)) (hcW : IsCompleteVectorField W)
    (hODE : ∀ s y, HasDerivAt (fun τ ↦ X τ y) (VectorField.mlieBracket I (X s) W y) s)
    (s : ℝ) (x : M) :
    VectorField.mpullback I I
      (globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW s) (X s) x = X 0 x := by
  have : IsManifold I 1 M := .of_le (n := ∞) le_infty_one
  let Φ : ℝ → M ≃ₘ⟮I, I⟯ M := globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW
  have hzero_deriv : ∀ τ : ℝ, HasDerivAt
      (fun u : ℝ ↦ tangentSpaceCastModel I x (VectorField.mpullback I I (Φ u) (X u) x)) 0 τ := by
    intro τ
    have hd := hasDerivAt_mpullback_vectorField_globalFlowDiffeomorph_family hX hW hcW τ x
    have hcancel : (fun y ↦ deriv (fun u ↦ X u y) τ + VectorField.mlieBracket I W (X τ) y) = 0 := by
      funext y
      rw [hasDerivAt_tangentSpace_deriv (hODE τ y),
        VectorField.mlieBracket_swap_apply (V := X τ) (W := W), neg_add_cancel, Pi.zero_apply]
    rw [hcancel, VectorField.mpullback_zero, Pi.zero_apply, hasDerivAt_tangentSpace_iff,
      map_zero] at hd
    exact hd
  have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hzero_deriv τ).differentiableAt)
    (fun τ ↦ (hzero_deriv τ).deriv) s 0
  have hΦ0 : ⇑(Φ 0) = id := by funext z; simp [Φ, globalFlowDiffeomorph_apply]
  apply (tangentSpaceCastModel I x).injective
  rwa [hΦ0, VectorField.mpullback_id] at hconst

/-- **Parameter-equivariant pushforward identity**: if `∂_s (X s y) = [X s, W] y` everywhere, then
`Φ_s` pushes `X 0` forward to `X s`. -/
theorem diffeomorphPushforward_globalFlowDiffeomorph_eq_of_hasDerivAt_mlieBracket
    {X : ℝ → (x : M) → TangentSpace I x} {W : (x : M) → TangentSpace I x}
    (hX : CMDiff ∞ (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hW : CMDiff ∞ (T% W)) (hcW : IsCompleteVectorField W)
    (hODE : ∀ s y, HasDerivAt (fun τ ↦ X τ y) (VectorField.mlieBracket I (X s) W y) s)
    (s : ℝ) (x : M) :
    diffeomorphPushforward (globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW s) (X 0) x =
      X s x := by
  have : IsManifold I 1 M := .of_le (n := ∞) le_infty_one
  let Φ := globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW s
  have hp := mpullback_globalFlowDiffeomorph_eq_of_hasDerivAt_mlieBracket hX hW hcW hODE s
    (Φ.symm x)
  apply (tangentSpaceCastModel I x).injective
  rw [diffeomorphPushforward_def, ← hp, Diffeomorph.mfderiv_apply_mpullback Φ (by simp)]
  exact congrArg (fun z ↦ tangentSpaceCastModel I z (X s z)) (Φ.apply_symm_apply x)

/-- Differential intertwining form: `Φ_s` relates `X 0` to `X s`. -/
theorem mfderiv_globalFlowDiffeomorph_apply_of_hasDerivAt_mlieBracket
    {X : ℝ → (x : M) → TangentSpace I x} {W : (x : M) → TangentSpace I x}
    (hX : CMDiff ∞ (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hW : CMDiff ∞ (T% W)) (hcW : IsCompleteVectorField W)
    (hODE : ∀ s y, HasDerivAt (fun τ ↦ X τ y) (VectorField.mlieBracket I (X s) W y) s)
    (s : ℝ) (x : M) :
    mfderiv I I (globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW s) x (X 0 x) =
      X s (globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW s x) := by
  have : IsManifold I 1 M := .of_le (n := ∞) le_infty_one
  let Φ := globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW s
  rw [← diffeomorphPushforward_apply_apply Φ (X 0) x]
  exact diffeomorphPushforward_globalFlowDiffeomorph_eq_of_hasDerivAt_mlieBracket hX hW hcW hODE s
    (Φ x)

/-- **Completeness transfer along a parameter-equivariant family**: if `∂_s (X s y) = [X s, W] y`
and `W` is complete, then completeness of `X 0` implies completeness of `X s` for every `s : ℝ`. -/
theorem isCompleteVectorField_of_hasDerivAt_mlieBracket
    {X : ℝ → (x : M) → TangentSpace I x} {W : (x : M) → TangentSpace I x}
    (hX : CMDiff ∞ (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hW : CMDiff ∞ (T% W)) (hcW : IsCompleteVectorField W)
    (hODE : ∀ s y, HasDerivAt (fun τ ↦ X τ y) (VectorField.mlieBracket I (X s) W y) s)
    (hX0 : IsCompleteVectorField (X 0)) (s : ℝ) :
    IsCompleteVectorField (X s) := by
  have : IsManifold I 1 M := .of_le (n := ∞) le_infty_one
  let Φ := globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW s
  exact (Φ.mdifferentiable (by simp)).isCompleteVectorField_of_surjective Φ.surjective
    (mfderiv_globalFlowDiffeomorph_apply_of_hasDerivAt_mlieBracket hX hW hcW hODE s) hX0

/-- Maximal-flow semiconjugacy for a parameter-equivariant family (requiring no completeness of
`X 0`): `Φ_W(s) (flowOf (X 0) t x) = flowOf (X s) t (Φ_W(s) x)`. -/
theorem flowOf_semiconj_globalFlow_of_hasDerivAt_mlieBracket
    {X : ℝ → (x : M) → TangentSpace I x} {W : (x : M) → TangentSpace I x}
    (hX : CMDiff ∞ (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hW : CMDiff ∞ (T% W)) (hcW : IsCompleteVectorField W)
    (hODE : ∀ s y, HasDerivAt (fun τ ↦ X τ y) (VectorField.mlieBracket I (X s) W y) s)
    (s t : ℝ) (x : M) :
    globalFlow W (hW.of_le (by exact_mod_cast le_top)) hcW s (flowOf (X 0) t x) =
      flowOf (X s) t (globalFlow W (hW.of_le (by exact_mod_cast le_top)) hcW s x) := by
  have : IsManifold I 1 M := .of_le (n := ∞) le_infty_one
  let Φ := globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW s
  have hXs_c1 : CMDiff 1 (T% (X s)) :=
    (hX.comp ((contMDiff_const (n := ∞)).prodMk contMDiff_id)).of_le le_infty_one
  simpa only [Φ, globalFlowDiffeomorph_apply] using Φ.apply_flowOf (by simp) hXs_c1
    (mfderiv_globalFlowDiffeomorph_apply_of_hasDerivAt_mlieBracket hX hW hcW hODE s) t x

/-- **Parameter-Equivariant Flow Conjugation Formula**: if `X` solves `∂_s (X s y) = [X s, W] y`
for complete `W` and `X 0` is complete, then `Φ_W(s) (Φ_{X 0}(t) (Φ_W(-s) x)) = Φ_{X s}(t) x`. -/
theorem globalFlow_conj_of_hasDerivAt_mlieBracket
    {X : ℝ → (x : M) → TangentSpace I x} {W : (x : M) → TangentSpace I x}
    (hX : CMDiff ∞ (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hW : CMDiff ∞ (T% W)) (hcW : IsCompleteVectorField W)
    (hODE : ∀ s y, HasDerivAt (fun τ ↦ X τ y) (VectorField.mlieBracket I (X s) W y) s)
    (hX0 : IsCompleteVectorField (X 0)) (s t : ℝ) (x : M) :
    globalFlow W (hW.of_le (by exact_mod_cast le_top)) hcW s
        (globalFlow (X 0)
          ((hX.comp ((contMDiff_const (n := ∞)).prodMk contMDiff_id)).of_le
            (by exact_mod_cast le_top)) hX0 t
          (globalFlow W (hW.of_le (by exact_mod_cast le_top)) hcW (-s) x)) =
      globalFlow (X s)
        ((hX.comp ((contMDiff_const (n := ∞)).prodMk contMDiff_id)).of_le
          (by exact_mod_cast le_top))
        (isCompleteVectorField_of_hasDerivAt_mlieBracket hX hW hcW hODE hX0 s) t x := by
  have : IsManifold I 1 M := .of_le (n := ∞) le_infty_one
  rw [← flowOf_eq_globalFlow _ hX0, ← flowOf_eq_globalFlow _
    (isCompleteVectorField_of_hasDerivAt_mlieBracket hX hW hcW hODE hX0 s),
    flowOf_semiconj_globalFlow_of_hasDerivAt_mlieBracket hX hW hcW hODE s t,
    ← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]

/-- Semiconjugacy form of the **Parameter-Equivariant Flow Conjugation Formula**:
`Φ_W(s) (Φ_{X 0}(t) x) = Φ_{X s}(t) (Φ_W(s) x)` for all `s, t : ℝ` and `x : M`. -/
theorem globalFlow_semiconj_of_hasDerivAt_mlieBracket
    {X : ℝ → (x : M) → TangentSpace I x} {W : (x : M) → TangentSpace I x}
    (hX : CMDiff ∞ (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hW : CMDiff ∞ (T% W)) (hcW : IsCompleteVectorField W)
    (hODE : ∀ s y, HasDerivAt (fun τ ↦ X τ y) (VectorField.mlieBracket I (X s) W y) s)
    (hX0 : IsCompleteVectorField (X 0)) (s t : ℝ) (x : M) :
    globalFlow W (hW.of_le (by exact_mod_cast le_top)) hcW s
        (globalFlow (X 0)
          ((hX.comp ((contMDiff_const (n := ∞)).prodMk contMDiff_id)).of_le
            (by exact_mod_cast le_top)) hX0 t x) =
      globalFlow (X s)
        ((hX.comp ((contMDiff_const (n := ∞)).prodMk contMDiff_id)).of_le
          (by exact_mod_cast le_top))
        (isCompleteVectorField_of_hasDerivAt_mlieBracket hX hW hcW hODE hX0 s) t
        (globalFlow W (hW.of_le (by exact_mod_cast le_top)) hcW s x) := by
  have : IsManifold I 1 M := .of_le (n := ∞) le_infty_one
  rw [← flowOf_eq_globalFlow _ hX0, ← flowOf_eq_globalFlow _
    (isCompleteVectorField_of_hasDerivAt_mlieBracket hX hW hcW hODE hX0 s)]
  exact flowOf_semiconj_globalFlow_of_hasDerivAt_mlieBracket hX hW hcW hODE s t x

/-! #### Commuting Complete Vector Fields -/

/-- If `[V, W] = 0` everywhere, every time-`s` global-flow diffeomorphism of `W` pulls `V` back to
itself. -/
theorem mpullback_globalFlowDiffeomorph_eq_self_of_mlieBracket_eq_zero
    {V W : (x : M) → TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W))
    (hcW : IsCompleteVectorField W)
    (hcomm : ∀ x, VectorField.mlieBracket I V W x = 0) (s : ℝ) (x : M) :
    VectorField.mpullback I I
      (globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW s) V x = V x :=
  mpullback_globalFlowDiffeomorph_eq_of_hasDerivAt_mlieBracket (X := fun _ ↦ V)
    (hV.comp contMDiff_snd) hW hcW
    (fun τ y ↦ by rw [hcomm y]; exact hasDerivAt_tangentSpace_const τ (V y)) s x

/-- If `[V, W] = 0` everywhere, every time-`s` global-flow diffeomorphism of `W` pushes `V` forward
to itself. -/
theorem diffeomorphPushforward_globalFlowDiffeomorph_eq_self_of_mlieBracket_eq_zero
    {V W : (x : M) → TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W))
    (hcW : IsCompleteVectorField W)
    (hcomm : ∀ x, VectorField.mlieBracket I V W x = 0) (s : ℝ) (x : M) :
    diffeomorphPushforward (globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW s) V x = V x :=
  diffeomorphPushforward_globalFlowDiffeomorph_eq_of_hasDerivAt_mlieBracket (X := fun _ ↦ V)
    (hV.comp contMDiff_snd) hW hcW
    (fun τ y ↦ by rw [hcomm y]; exact hasDerivAt_tangentSpace_const τ (V y)) s x

/-- **Commuting complete vector fields have commuting global flows**: if `[V, W] = 0` everywhere,
then `Φ_W(s) (Φ_V(t) x) = Φ_V(t) (Φ_W(s) x)` for all `s, t : ℝ` and `x : M`. -/
theorem globalFlow_comm_of_mlieBracket_eq_zero
    {V W : (x : M) → TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W))
    (hcV : IsCompleteVectorField V) (hcW : IsCompleteVectorField W)
    (hcomm : ∀ x, VectorField.mlieBracket I V W x = 0) (s t : ℝ) (x : M) :
    globalFlow W (hW.of_le (by exact_mod_cast le_top)) hcW s
        (globalFlow V (hV.of_le (by exact_mod_cast le_top)) hcV t x) =
      globalFlow V (hV.of_le (by exact_mod_cast le_top)) hcV t
        (globalFlow W (hW.of_le (by exact_mod_cast le_top)) hcW s x) :=
  globalFlow_semiconj_of_hasDerivAt_mlieBracket (X := fun _ ↦ V) (hV.comp contMDiff_snd)
    hW hcW (fun τ y ↦ by rw [hcomm y]; exact hasDerivAt_tangentSpace_const τ (V y)) hcV s t x

/-- **Equivalence between vanishing Lie bracket and commuting global flows** of complete smooth
vector fields. -/
theorem globalFlow_comm_iff_mlieBracket_eq_zero
    {V W : (x : M) → TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W))
    (hcV : IsCompleteVectorField V) (hcW : IsCompleteVectorField W) :
    (∀ s t x,
        globalFlow W (hW.of_le (by exact_mod_cast le_top)) hcW s
            (globalFlow V (hV.of_le (by exact_mod_cast le_top)) hcV t x) =
          globalFlow V (hV.of_le (by exact_mod_cast le_top)) hcV t
            (globalFlow W (hW.of_le (by exact_mod_cast le_top)) hcW s x)) ↔
      ∀ x, VectorField.mlieBracket I V W x = 0 := by
  have : IsManifold I 1 M := .of_le (n := ∞) le_infty_one
  have hV1 : ContMDiff I I.tangent 1 (T% V) := hV.of_le le_infty_one
  refine ⟨fun hcomm x ↦ ?_, fun hbr s t x ↦
    globalFlow_comm_of_mlieBracket_eq_zero hV hW hcV hcW hbr s t x⟩
  let Φ : ℝ → M ≃ₘ⟮I, I⟯ M := globalFlowDiffeomorph hcW (n := (⊤ : ℕ∞)) le_top hW
  have hpush : ∀ s : ℝ,
      tangentSpaceCastModel I x (diffeomorphPushforward (Φ s) V x) =
        tangentSpaceCastModel I x (V x) := by
    intro s
    let y := (Φ s).symm x
    have h0_flow : globalFlow V hV1 hcV 0 y = y := Flow.map_zero_apply _ y
    have hΦ_md : HasMFDerivAt I I (Φ s) (globalFlow V hV1 hcV 0 y)
        (mfderiv I I (Φ s) (globalFlow V hV1 hcV 0 y)) :=
      ((Φ s).mdifferentiable (by simp) _).hasMFDerivAt
    have h1 := hΦ_md.comp 0 (hasMFDerivAt_globalFlow_zero hV1 hcV y)
    have hfun : (⇑(Φ s) ∘ fun t ↦ globalFlow V hV1 hcV t y) = fun t ↦ globalFlow V hV1 hcV t x := by
      funext t
      simp only [Function.comp_apply, Φ, globalFlowDiffeomorph_apply]
      rw [hcomm s t y, ← globalFlowDiffeomorph_apply hcW (n := (⊤ : ℕ∞)) le_top hW s y]
      exact congrArg (globalFlow V hV1 hcV t) ((Φ s).apply_symm_apply x)
    rw [hfun] at h1
    have h2 := hasMFDerivAt_globalFlow_zero hV1 hcV x
    have heq' := congrArg (tangentSpaceCastModel I (globalFlow V hV1 hcV 0 x))
      (DFunLike.congr_fun (h1.mfderiv.symm.trans h2.mfderiv) (1 : ℝ))
    change ((fun z ↦ (mfderiv I I (Φ s) z : E →L[ℝ] E)) (globalFlow V hV1 hcV 0 y))
        (((1 : ℝ →L[ℝ] ℝ) 1) • tangentSpaceCastModel I y (V y)) =
      ((1 : ℝ →L[ℝ] ℝ) 1) • tangentSpaceCastModel I x (V x) at heq'
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, one_smul, one_smul, h0_flow]
      at heq'
    exact heq'
  have hd1 := hasDerivAt_tangentSpace_iff.mp
    (hasDerivAt_diffeomorphPushforward_globalFlowDiffeomorph_zero hV hW hcW x)
  have hd2 : HasDerivAt
      (fun s : ℝ ↦ tangentSpaceCastModel I x (diffeomorphPushforward (Φ s) V x)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (tangentSpaceCastModel I x (V x))).congr_of_eventuallyEq
      (Eventually.of_forall hpush)
  apply (tangentSpaceCastModel I x).injective
  rw [map_zero]
  exact hd1.unique hd2

end SmoothFlowConjugation

/-! ### Concrete Benchmarks and Sharpness Witnesses on `ℝ × ℝ` -/

section PlanarBenchmarks

/-- Planar radial dilation vector field `(x, y) ↦ (x, y)` on `ℝ × ℝ`. -/
@[expose] def planarDilationField (p : ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := p

/-- Smoothness of `planarDilationField`. -/
theorem contMDiff_planarDilationField (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ)).tangent n
      (fun p : ℝ × ℝ ↦ (⟨p, planarDilationField p⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
  contMDiff_vectorSpace_iff_contDiff.mpr contDiff_id

/-- Completeness of `planarDilationField` on `ℝ × ℝ`. -/
theorem isCompleteVectorField_planarDilationField :
    IsCompleteVectorField (I := 𝓘(ℝ, ℝ × ℝ)) planarDilationField :=
  (isCompleteVectorField_iff_exists_isMIntegralCurve (contMDiff_planarDilationField 1)).mpr
    fun p ↦ ⟨fun t ↦ Real.exp t • p, by simp,
      fun t ↦ ((Real.hasDerivAt_exp t).smul_const p).hasFDerivAt.hasMFDerivAt⟩

/-- **Benchmark 1 (Commuting non-constant complete vector fields on `ℝ × ℝ`)**: unit planar
rotation `(x, y) ↦ (-y, x)` and planar radial dilation `(x, y) ↦ (x, y)` have vanishing manifold
Lie bracket everywhere, so their global flows commute for all times `s, t : ℝ` and points
`p : ℝ × ℝ`. -/
theorem planarRotation_dilation_globalFlow_comm (s t : ℝ) (p : ℝ × ℝ) :
    let rot : (q : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) q := fun q ↦ (-(1 * q.2), 1 * q.1)
    globalFlow (I := 𝓘(ℝ, ℝ × ℝ)) planarDilationField (contMDiff_planarDilationField 1)
        isCompleteVectorField_planarDilationField s
        (globalFlow (I := 𝓘(ℝ, ℝ × ℝ)) rot (contMDiff_planarRotation 1 1)
          (isCompleteVectorField_planarRotation 1) t p) =
      globalFlow (I := 𝓘(ℝ, ℝ × ℝ)) rot (contMDiff_planarRotation 1 1)
        (isCompleteVectorField_planarRotation 1) t
        (globalFlow (I := 𝓘(ℝ, ℝ × ℝ)) planarDilationField (contMDiff_planarDilationField 1)
          isCompleteVectorField_planarDilationField s p) := by
  intro rot
  refine globalFlow_comm_of_mlieBracket_eq_zero (I := 𝓘(ℝ, ℝ × ℝ))
    (contMDiff_planarRotation 1 ∞) (contMDiff_planarDilationField ∞)
    (isCompleteVectorField_planarRotation 1) isCompleteVectorField_planarDilationField ?_ s t p
  intro q
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-(ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let rotV : (z : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) z := fun z ↦ (-(1 * z.2), 1 * z.1)
  have hrot_eq : rotV = fun z ↦ A z := by
    funext z
    change @Eq (ℝ × ℝ) (-(1 * z.2), 1 * z.1) (A z)
    simp [A]
  have hdil_eq : planarDilationField = fun z ↦ ContinuousLinearMap.id ℝ (ℝ × ℝ) z := rfl
  change VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) rotV planarDilationField q = 0
  rw [hrot_eq, hdil_eq,
    VectorField.mlieBracket_continuousLinearMap_model_space A (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q]
  change @Eq (ℝ × ℝ) _ 0
  simp

/-- Planar vertical shear vector field `x ∂_y`, i.e. `(x, y) ↦ (0, x)` on `ℝ × ℝ`. -/
@[expose] def planarShearField (p : ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := (0, p.1)

/-- Planar vertical scaling vector field `y ∂_y`, i.e. `(x, y) ↦ (0, y)` on `ℝ × ℝ`. -/
@[expose] def planarVerticalScalingField (p : ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := (0, p.2)

/-- Smoothness of `planarShearField`. -/
theorem contMDiff_planarShearField (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ)).tangent n
      (fun p : ℝ × ℝ ↦ (⟨p, planarShearField p⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
  contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_const.prodMk contDiff_fst)

/-- Smoothness of `planarVerticalScalingField`. -/
theorem contMDiff_planarVerticalScalingField (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ)).tangent n
      (fun p : ℝ × ℝ ↦ (⟨p, planarVerticalScalingField p⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
  contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_const.prodMk contDiff_snd)

private theorem isMIntegralCurve_planarShearField (p : ℝ × ℝ) :
    IsMIntegralCurve (I := 𝓘(ℝ, ℝ × ℝ)) (fun t : ℝ ↦ (p.1, p.2 + t * p.1)) planarShearField :=
  fun t ↦ ((hasDerivAt_const t p.1).prodMk
    (by simpa only [one_mul, zero_add] using
      ((hasDerivAt_id' t).mul_const p.1).const_add p.2)).hasFDerivAt.hasMFDerivAt

private theorem isMIntegralCurve_planarVerticalScalingField (p : ℝ × ℝ) :
    IsMIntegralCurve (I := 𝓘(ℝ, ℝ × ℝ)) (fun s : ℝ ↦ (p.1, Real.exp s * p.2))
      planarVerticalScalingField :=
  fun s ↦ ((hasDerivAt_const s p.1).prodMk
    ((Real.hasDerivAt_exp s).mul_const p.2)).hasFDerivAt.hasMFDerivAt

/-- Completeness of `planarShearField`. -/
theorem isCompleteVectorField_planarShearField :
    IsCompleteVectorField (I := 𝓘(ℝ, ℝ × ℝ)) planarShearField :=
  (isCompleteVectorField_iff_exists_isMIntegralCurve (contMDiff_planarShearField 1)).mpr
    fun p ↦ ⟨fun t ↦ (p.1, p.2 + t * p.1), by simp, isMIntegralCurve_planarShearField p⟩

/-- Completeness of `planarVerticalScalingField`. -/
theorem isCompleteVectorField_planarVerticalScalingField :
    IsCompleteVectorField (I := 𝓘(ℝ, ℝ × ℝ)) planarVerticalScalingField :=
  (isCompleteVectorField_iff_exists_isMIntegralCurve (contMDiff_planarVerticalScalingField 1)).mpr
    fun p ↦ ⟨fun s ↦ (p.1, Real.exp s * p.2), by simp,
      isMIntegralCurve_planarVerticalScalingField p⟩

/-- Exact formula for the maximal flow of `planarShearField`. -/
theorem flowOf_planarShearField (t : ℝ) (p : ℝ × ℝ) :
    flowOf (I := 𝓘(ℝ, ℝ × ℝ)) planarShearField t p = (p.1, p.2 + t * p.1) := by
  simpa only [zero_mul, add_zero, Prod.mk.eta] using
    flowOf_eq_of_isMIntegralCurve (contMDiff_planarShearField 1)
      (isMIntegralCurve_planarShearField p) t

/-- Exact formula for the maximal flow of `planarVerticalScalingField`. -/
theorem flowOf_planarVerticalScalingField (s : ℝ) (p : ℝ × ℝ) :
    flowOf (I := 𝓘(ℝ, ℝ × ℝ)) planarVerticalScalingField s p = (p.1, Real.exp s * p.2) := by
  simpa only [Real.exp_zero, one_mul, Prod.mk.eta] using
    flowOf_eq_of_isMIntegralCurve (contMDiff_planarVerticalScalingField 1)
      (isMIntegralCurve_planarVerticalScalingField p) s

/-- Exact Lie bracket `[x ∂_y, y ∂_y] = x ∂_y` on `ℝ × ℝ`. -/
theorem mlieBracket_planarShear_planarVerticalScaling (p : ℝ × ℝ) :
    VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) planarShearField planarVerticalScalingField p =
      planarShearField p := by
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  rw [show planarShearField = fun q ↦ A q from rfl,
    show planarVerticalScalingField = fun q ↦ B q from rfl,
    VectorField.mlieBracket_continuousLinearMap_model_space A B p]
  change B (A p) - A (B p) = (0, p.1)
  simp [A, B]

/-- **Benchmark 2 (Hypothesis-sharpness witness on `ℝ × ℝ`)**: the complete smooth vector fields
`planarShearField` (`x ∂_y`) and `planarVerticalScalingField` (`y ∂_y`) have nonzero Lie bracket
and their global flows do **not** commute (`Φ_W(1) (Φ_V(1) (1, 0)) = (1, e) ≠ (1, 1)`). -/
theorem planarShear_scaling_globalFlow_not_comm :
    VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) planarShearField planarVerticalScalingField (1, 0) ≠ 0 ∧
      globalFlow (I := 𝓘(ℝ, ℝ × ℝ)) planarVerticalScalingField
          (contMDiff_planarVerticalScalingField 1) isCompleteVectorField_planarVerticalScalingField
          1 (globalFlow (I := 𝓘(ℝ, ℝ × ℝ)) planarShearField (contMDiff_planarShearField 1)
            isCompleteVectorField_planarShearField 1 (1, 0)) ≠
        globalFlow (I := 𝓘(ℝ, ℝ × ℝ)) planarShearField (contMDiff_planarShearField 1)
          isCompleteVectorField_planarShearField 1
          (globalFlow (I := 𝓘(ℝ, ℝ × ℝ)) planarVerticalScalingField
            (contMDiff_planarVerticalScalingField 1)
            isCompleteVectorField_planarVerticalScalingField 1 (1, 0)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [mlieBracket_planarShear_planarVerticalScaling] at h
    exact one_ne_zero (congrArg Prod.snd h)
  · simp only [← flowOf_eq_globalFlow, flowOf_planarShearField, flowOf_planarVerticalScalingField,
      zero_add, mul_one, mul_zero] at h
    have hexp1 : Real.exp 1 = 1 := congrArg Prod.snd h
    have hgt : 1 + 1 < Real.exp 1 := Real.add_one_lt_exp one_ne_zero
    linarith

/-- **Benchmark 3 (Non-commuting parameter-equivariant conjugation witness on `ℝ × ℝ`)**: the
exponentially scaled shear family `X s := exp s • planarShearField` satisfies
`∂_s (X s p) = [X s, planarVerticalScalingField] p`, and conjugating the shear flow by the
vertical-scaling flow yields `(p.1, p.2 + t * (exp s * p.1))`. -/
theorem planarShear_expFamily_globalFlow_conj (s t : ℝ) (p : ℝ × ℝ) :
    let X : ℝ → (q : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) q :=
      fun τ q ↦ Real.exp τ • planarShearField q
    (∀ τ q, HasDerivAt (fun u ↦ X u q)
      (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) (X τ) planarVerticalScalingField q) τ) ∧
    globalFlow (I := 𝓘(ℝ, ℝ × ℝ)) planarVerticalScalingField
        (contMDiff_planarVerticalScalingField 1) isCompleteVectorField_planarVerticalScalingField s
        (globalFlow (I := 𝓘(ℝ, ℝ × ℝ)) planarShearField (contMDiff_planarShearField 1)
          isCompleteVectorField_planarShearField t
          (globalFlow (I := 𝓘(ℝ, ℝ × ℝ)) planarVerticalScalingField
            (contMDiff_planarVerticalScalingField 1)
            isCompleteVectorField_planarVerticalScalingField (-s) p)) =
      (p.1, p.2 + t * (Real.exp s * p.1)) := by
  intro X
  have hX_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ × ℝ)).tangent ∞
      (fun q : ℝ × (ℝ × ℝ) ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) := by
    intro q₀
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_snd, ?_⟩
    have hfun : (fun q : ℝ × (ℝ × ℝ) ↦
        (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) q₀.2
          (⟨q.2, X q.1 q.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))).2) =
        fun q : ℝ × (ℝ × ℝ) ↦ Real.exp q.1 • ((0 : ℝ), q.2.1) := by
      funext q; simp only [trivializationAt_model_space_apply]; rfl
    rw [hfun, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt]
    exact ((Real.contDiff_exp.comp contDiff_fst).smul
      (contDiff_const.prodMk contDiff_snd.fst)).contDiffAt
  have hODE : ∀ τ q, HasDerivAt (fun u ↦ X u q)
      (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) (X τ) planarVerticalScalingField q) τ := by
    intro τ q
    let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
    let B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hbr : VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) (X τ) planarVerticalScalingField q =
        Real.exp τ • planarShearField q := by
      rw [show X τ = fun z ↦ (Real.exp τ • A) z from rfl,
        show planarVerticalScalingField = fun z ↦ B z from rfl,
        VectorField.mlieBracket_continuousLinearMap_model_space (Real.exp τ • A) B q]
      change @Eq (ℝ × ℝ) (B ((Real.exp τ • A) q) - (Real.exp τ • A) (B q))
        (Real.exp τ • ((0 : ℝ), q.1))
      simp [A, B]
    rw [hbr]
    change HasDerivAt (F := ℝ × ℝ) (fun u ↦ Real.exp u • ((0 : ℝ), q.1))
      (Real.exp τ • ((0 : ℝ), q.1)) τ
    exact (Real.hasDerivAt_exp τ).smul_const ((0 : ℝ), q.1)
  refine ⟨hODE, ?_⟩
  have hX0 : X 0 = planarShearField := by funext q; simp [X]
  have hcX0 : IsCompleteVectorField (I := 𝓘(ℝ, ℝ × ℝ)) (X 0) :=
    hX0.symm ▸ isCompleteVectorField_planarShearField
  have hconj := globalFlow_conj_of_hasDerivAt_mlieBracket (I := 𝓘(ℝ, ℝ × ℝ)) hX_smooth
    (contMDiff_planarVerticalScalingField ∞) isCompleteVectorField_planarVerticalScalingField
    hODE hcX0 s t p
  have hLHS : globalFlow (I := 𝓘(ℝ, ℝ × ℝ)) (X 0)
      ((hX_smooth.comp ((contMDiff_const (n := ∞)).prodMk contMDiff_id)).of_le
        (by exact_mod_cast le_top)) hcX0 t =
      globalFlow (I := 𝓘(ℝ, ℝ × ℝ)) planarShearField (contMDiff_planarShearField 1)
        isCompleteVectorField_planarShearField t := by
    funext z; simp only [globalFlow_apply, hX0]
  rw [hLHS] at hconj
  rw [hconj, ← flowOf_eq_globalFlow, show X s = Real.exp s • planarShearField from rfl,
    flowOf_smul (contMDiff_planarShearField 1) isCompleteVectorField_planarShearField,
    flowOf_planarShearField]
  ring_nf

end PlanarBenchmarks
end PaperLib.LieIntegration
