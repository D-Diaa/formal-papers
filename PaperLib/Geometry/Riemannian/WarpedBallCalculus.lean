/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.WarpedClosedBall

import PaperLib.Geometry.Riemannian.BoundaryGreenSobolev
import PaperLib.Geometry.Riemannian.IsometryLaplacian
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Conformal Weight, Radial Derivative, and GHW Calculus on Smooth Warped Balls

This module under standard Lean axioms develops the radial and conformal-weight calculus on the
smooth radially
warped closed balls `WarpedClosedBall n hρ` constructed in
`PaperLib.Geometry.Riemannian.WarpedClosedBall`:

1. **Polar preimages, origin approximation, and radial differential operators away from `0`**:
   Constructs polar preimages under `warpedBallPolarMap`, nonzero sequences tending to
   `warpedClosedBallOrigin`, and transfers radial gradients, Hessians, and Laplace--Beltrami
   operators away from the pole.
2. **Global smooth radial derivative `σ(x) = ρ'(r(x))` and closed conformal weight
   `w(x) = ∫_{r(x)}^R ρ(t) dt`**:
   Expresses both functions through the smooth even-variable factor `hρ.phi` evaluated at
   `R² ‖x‖²` so that `warpedRadialDeriv` and `warpedConformalWeight` are `C^∞` everywhere on
   `WarpedClosedBall n hρ` (including `x = 0`). Proves `0 ≤ w`, `w ≤ (R - r) ρ(R)`,
   `w = 0 ↔ x ∈ ∂M`, global gradient formulas `∇w = -ρ(r) ∂_r` (`= -ρ(R) ν` on `∂M`) and
   `∇σ = ρ''(r) ∂_r`, global closed-conformal Hessian and Laplace--Beltrami identities
   `Hess w = -σ g` and `Δw = -(n + 1) σ` everywhere on `WarpedClosedBall n hρ`, and the global
   zero-boundary divergence identity for `(σ - ρ'(R)) • X`.
3. **Distance-to-boundary GHW weight `w̃(x) = (R - r) - (R - r)² / 2`**:
   Computes the exact boundary gradient and Hessian of `warpedGHWWeight` away from the origin and
   proves `Hess w̃(X, X) ≤ -‖X‖²` under `ρ'' ≤ 0` and `1 ≤ ρ'(R) / ρ(R)`.

## Main declarations

* `TauCeti.Manifold.exists_warpedBallPolarMap_preimage`,
  `TauCeti.Manifold.exists_tendsto_origin_ne_zero`,
  `TauCeti.Manifold.contMDiffAt_warpedClosedBallRadius_of_ne_zero`.
* `TauCeti.Manifold.warpedRadialDeriv`, `TauCeti.Manifold.warpedConformalWeight`,
  `TauCeti.Manifold.contMDiff_warpedRadialDeriv`,
  `TauCeti.Manifold.contMDiff_warpedConformalWeight`,
  `TauCeti.Manifold.mgradient_warpedConformalWeight`,
  `TauCeti.Manifold.mgradient_warpedConformalWeight_boundary`,
  `TauCeti.Manifold.hessian_warpedConformalWeight`,
  `TauCeti.Manifold.laplaceBeltrami_warpedConformalWeight`,
  `TauCeti.Manifold.divergence_warpedRadialDeriv_sub_smul`,
  `TauCeti.Manifold.integral_inner_mgradient_warpedRadialDeriv_eq`.
* `TauCeti.Manifold.warpedGHWWeight`, `TauCeti.Manifold.hessian_warpedGHWWeight_of_ne_zero`,
  `TauCeti.Manifold.hessian_warpedGHWWeight_le_neg_norm_sq`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

local notation "ESp " n:arg => EuclideanSpace ℝ (Fin (n + 1))

/-- Concrete `C¹`-manifold instance on `WarpedClosedBall n hρ` descended from `C^∞`. -/
instance instIsManifoldOneWarpedClosedBall (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    IsManifold (𝓡∂ (n + 1)) 1 (WarpedClosedBall n hρ) :=
  IsManifold.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)

/-- Concrete `C²`-manifold instance on `WarpedClosedBall n hρ` descended from `C^∞`. -/
instance instIsManifoldTwoWarpedClosedBall (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    IsManifold (𝓡∂ (n + 1)) 2 (WarpedClosedBall n hρ) :=
  IsManifold.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)

/-- Concrete `C^(1 + 1)`-manifold instance on `WarpedClosedBall n hρ` descended from `C^∞`. -/
instance instIsManifoldOneAddOneWarpedClosedBall (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    IsManifold (𝓡∂ (n + 1)) (1 + 1) (WarpedClosedBall n hρ) :=
  IsManifold.of_le (show (1 + 1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)

/-- Concrete `C¹` Riemannian bundle instance on `WarpedClosedBall n hρ` descended from `C^∞`. -/
instance instIsContMDiffRiemannianBundleOneWarpedClosedBall (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (ESp n)
      (fun z : WarpedClosedBall n hρ ↦ TangentSpace (𝓡∂ (n + 1)) z) :=
  IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)

/-- Concrete `C²` Riemannian bundle instance on `WarpedClosedBall n hρ` descended from `C^∞`. -/
instance instIsContMDiffRiemannianBundleTwoWarpedClosedBall (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 2 (ESp n)
      (fun z : WarpedClosedBall n hρ ↦ TangentSpace (𝓡∂ (n + 1)) z) :=
  IsContMDiffRiemannianBundle.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)

/-! ### Section 1: Polar Preimages and Origin Approximation -/

section PolarPreimages

private lemma polar_unit_mvfderiv_alg {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) {y : E} {θ : F} {dr R r : ℝ}
    (hdr : dr = 1) (hy : y = 0) :
    (dr / R) • θ + (r / R) • L y = (1 / R) • θ := by
  rw [hdr, hy, map_zero, smul_zero, add_zero]

private lemma warped_inner_u_zero_alg {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {x₁ y₁ u : E₁} {x₂ y₂ : E₂} {c iv : ℝ}
    (h1 : y₁ = u) (h2 : y₂ = 0) (heq : iv = inner ℝ x₁ y₁ + c * inner ℝ x₂ y₂) :
    inner ℝ x₁ u = iv := by
  rw [heq, h1, h2, inner_zero_right, mul_zero, add_zero]

private lemma eq_smul_of_finrank_one_inner {E₁ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] (h1d : Module.finrank ℝ E₁ = 1)
    {u x : E₁} (hu : ‖u‖ = 1) {r : ℝ} (hr : inner ℝ x u = r) :
    x = r • u := by
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' u hu0).mp h1d x
  rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hr
  rw [← hc, hr]

private lemma inner_smul_unit_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) {x y : E} {a b : ℝ} (hx : x = a • u) (hy : y = b • u) :
    inner ℝ x y = a * b := by
  rw [hx, hy, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu, one_pow, mul_one]

/-- Polar preimage and unit radial tangent lift on `[a, R] ×_ρ S^n` for any nonzero point with
`a ≤ warpedClosedBallRadius n hρ x`. -/
theorem exists_warpedBallPolarMap_preimage {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    {hρ : IsSmoothWarpedBallProfile R ρ} {x : WarpedClosedBall n hρ}
    (hx0 : warpedClosedBallVal n hρ x ≠ 0) {a : ℝ} (ha : 0 < a) [Fact (a < R)]
    (har : a ≤ warpedClosedBallRadius n hρ x) :
    ∃ p : WithMetric (warpedIntervalSphereMetric a R n ρ hρ.contDiff (hρ.rho_pos_on_Icc ha)),
      warpedBallPolarMap a ha n hρ p = x ∧
      flatIccCoord a R p.ofWithMetric.1 = warpedClosedBallRadius n hρ x ∧
      ∃ u : TangentSpace (𝓡∂ 1) p.ofWithMetric.1,
        ‖u‖ = 1 ∧
        NormedSpace.fromTangentSpace (flatIccCoord a R p.ofWithMetric.1)
          (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a R) p.ofWithMetric.1 u) = 1 ∧
        mfderiv ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) (warpedBallPolarMap a ha n hρ) p
          ((warpedTangentEquiv p).symm (u, 0)) =
            warpedClosedBallRadialUnit n hρ (warpedBallPolarMap a ha n hρ p) := by
  let r := warpedClosedBallRadius n hρ x
  have hxnorm : ‖warpedClosedBallVal n hρ x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  let θ : Metric.sphere (0 : ESp n) 1 :=
    ⟨‖warpedClosedBallVal n hρ x‖⁻¹ • warpedClosedBallVal n hρ x, by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hxnorm]⟩
  let p : WithMetric (warpedIntervalSphereMetric a R n ρ hρ.contDiff (hρ.rho_pos_on_Icc ha)) :=
    WithMetric.toWithMetric _ (flatIccClamp (a := a) (b := R) r, θ)
  have hcoord : flatIccCoord a R p.ofWithMetric.1 = r :=
    flatIccCoord_flatIccClamp ⟨har, warpedClosedBallRadius_le hρ x⟩
  have hp_eq : warpedBallPolarMap a ha n hρ p = x := by
    apply warpedClosedBallVal_injective n hρ
    rw [warpedClosedBallVal_warpedBallPolarMap, hcoord]
    dsimp only [p, θ]
    rw [smul_smul]
    have hsc : r / R * ‖warpedClosedBallVal n hρ x‖⁻¹ = 1 := by
      dsimp only [r]; rw [warpedClosedBallRadius_def]
      field_simp [hρ.radius_pos.ne', hxnorm]
    rw [hsc, one_smul]
  let u : TangentSpace (𝓡∂ 1) p.ofWithMetric.1 :=
    (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a R) p.ofWithMetric.1).inverse
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (flatIccCoord a R p.ofWithMetric.1)).symm 1)
  have hinv := (isLocalRiemannianIsometry_flatIccCoord (a := a) (b := R)).isInvertible_mfderiv
    p.ofWithMetric.1
  have hu_apply : NormedSpace.fromTangentSpace (flatIccCoord a R p.ofWithMetric.1)
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a R) p.ofWithMetric.1 u) = 1 := by
    dsimp only [u]
    rw [hinv.self_apply_inverse, ContinuousLinearEquiv.apply_symm_apply]
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,
        ← (isLocalRiemannianIsometry_flatIccCoord (a := a) (b := R)).inner_mfderiv
          p.ofWithMetric.1 u u,
        inner_tangentSpace_vectorSpace, hu_apply]
      norm_num
    nlinarith [norm_nonneg u]
  refine ⟨p, hp_eq, hcoord, u, hu_norm, hu_apply, ?_⟩
  have hsymm := (warpedTangentEquiv p).apply_symm_apply (u, 0)
  have hdr1 : NormedSpace.fromTangentSpace (flatIccCoord a R p.ofWithMetric.1)
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a R) p.ofWithMetric.1
        (warpedTangentEquiv p ((warpedTangentEquiv p).symm (u, 0))).1) = 1 :=
    (congrArg (fun z ↦ NormedSpace.fromTangentSpace (flatIccCoord a R p.ofWithMetric.1)
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a R) p.ofWithMetric.1 z))
      (congrArg Prod.fst hsymm)).trans hu_apply
  have hmv' : mvfderiv (𝓡∂ (n + 1)) (warpedClosedBallVal n hρ) (warpedBallPolarMap a ha n hρ p)
      (mfderiv ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) (warpedBallPolarMap a ha n hρ) p
        ((warpedTangentEquiv p).symm (u, 0))) = (1 / R) • (p.ofWithMetric.2 : ESp n) :=
    (mvfderiv_warpedClosedBallVal_warpedBallPolarMap a ha n hρ p _).trans
      (polar_unit_mvfderiv_alg
        (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : ESp n) 1 → ESp n) p.ofWithMetric.2).toLinearMap
        hdr1 (congrArg Prod.snd hsymm))
  apply injective_mvfderiv_warpedClosedBallVal n hρ (warpedBallPolarMap a ha n hρ p)
  refine hmv'.trans ?_
  rw [hp_eq, mvfderiv_warpedClosedBallVal_warpedClosedBallRadialUnit]
  dsimp only [p, θ]
  rw [smul_smul, one_div]

/-- Sequence of nonzero points in `WarpedClosedBall n hρ` converging to `warpedClosedBallOrigin`. -/
theorem exists_tendsto_origin_ne_zero (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    ∃ y : ℕ → WarpedClosedBall n hρ,
      (∀ k, warpedClosedBallVal n hρ (y k) ≠ 0) ∧
      Tendsto y atTop (𝓝 (warpedClosedBallOrigin n hρ)) := by
  let e₀ : ESp n := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let z : ℕ → closedBall (0 : ESp n) 1 := fun k ↦
    ⟨((k : ℝ) + 2)⁻¹ • e₀, by
      rw [mem_closedBall_zero_iff, norm_smul, he₀, mul_one,
        Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  let y : ℕ → WarpedClosedBall n hρ := fun k ↦
    WithMetric.toWithMetric (warpedClosedBallMetric n hρ) (z k)
  refine ⟨y, fun k hk ↦ ?_, ?_⟩
  · have hnorm := congrArg norm hk
    rw [warpedClosedBallVal_toWithMetric] at hnorm
    dsimp only [z] at hnorm
    rw [norm_smul, he₀, mul_one, norm_zero,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))] at hnorm
    exact (inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 2)).ne' hnorm
  · have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have hlimE : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹ • e₀) atTop (𝓝 (0 : ESp n)) := by
      simpa only [Function.comp_def, zero_smul] using h0.smul_const e₀
    have hlimZ : Tendsto z atTop (𝓝 ⟨0, Metric.mem_closedBall_self zero_le_one⟩) :=
      tendsto_subtype_rng.mpr hlimE
    rw [warpedClosedBallOrigin_def]
    exact (WithMetric.continuous_toWithMetric.tendsto _).comp hlimZ

/-- First-factor component of a polar tangent vector equals its radial inner product along `u`. -/
theorem inner_polar_fst_eq_radial {a : ℝ} {ha : 0 < a} {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    {hρ : IsSmoothWarpedBallProfile R ρ} [Fact (a < R)]
    (p : WithMetric (warpedIntervalSphereMetric a R n ρ hρ.contDiff (hρ.rho_pos_on_Icc ha)))
    (u : TangentSpace (𝓡∂ 1) p.ofWithMetric.1) (hu_norm : ‖u‖ = 1)
    (hu_eq : mfderiv ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) (warpedBallPolarMap a ha n hρ) p
      ((warpedTangentEquiv p).symm (u, 0)) =
        warpedClosedBallRadialUnit n hρ (warpedBallPolarMap a ha n hρ p))
    (V : TangentSpace ((𝓡∂ 1).prod (𝓡 n)) p) :
    (warpedTangentEquiv p V).1 =
      inner ℝ (mfderiv ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) (warpedBallPolarMap a ha n hρ) p V)
        (warpedClosedBallRadialUnit n hρ (warpedBallPolarMap a ha n hρ p)) • u := by
  have hiso := isLocalRiemannianIsometry_warpedBallPolarMap a ha n hρ
  have hsymm := (warpedTangentEquiv p).apply_symm_apply (u, 0)
  have hiso_u : inner ℝ (warpedTangentEquiv p V).1 u =
      inner ℝ (mfderiv ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) (warpedBallPolarMap a ha n hρ) p V)
        (warpedClosedBallRadialUnit n hρ (warpedBallPolarMap a ha n hρ p)) :=
    warped_inner_u_zero_alg (congrArg Prod.fst hsymm) (congrArg Prod.snd hsymm)
      ((congrArg (inner ℝ _) hu_eq.symm).trans
        ((hiso.inner_mfderiv p V _).trans (inner_warpedIntervalSphere_eq p V _)))
  have h1d : Module.finrank ℝ (TangentSpace (𝓡∂ 1) p.ofWithMetric.1) = 1 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  exact eq_smul_of_finrank_one_inner h1d hu_norm hiso_u

end PolarPreimages

/-! ### Section 2: Global Smooth Radial Derivative `σ` and Closed Conformal Weight `w` -/

section ConformalWeightAndDivergence

/-- Away from the origin, `warpedClosedBallRadius n hρ` is `C^∞` at `x`. -/
theorem contMDiffAt_warpedClosedBallRadius_of_ne_zero {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    (hx0 : warpedClosedBallVal n hρ x ≠ 0) :
    ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (warpedClosedBallRadius n hρ) x := by
  have heq : warpedClosedBallRadius n hρ =
      fun y ↦ R * Real.sqrt (‖warpedClosedBallVal n hρ y‖ ^ 2) :=
    funext fun y ↦ by rw [warpedClosedBallRadius_def, Real.sqrt_sq (norm_nonneg _)]
  rw [heq]
  have hpos : (0 : ℝ) < ‖warpedClosedBallVal n hρ x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  have hsq : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun y ↦ ‖warpedClosedBallVal n hρ y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).contMDiff.comp (contMDiff_warpedClosedBallVal n hρ)
  exact contMDiffAt_const.mul ((Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp x (hsq x))

private lemma radial_comp_warpedBallPolarMap_eq {a : ℝ} (ha : 0 < a) {n : ℕ} {R : ℝ}
    {ρ : ℝ → ℝ} (hρ : IsSmoothWarpedBallProfile R ρ) [Fact (a < R)] {g : ℝ → ℝ}
    {f : WarpedClosedBall n hρ → ℝ}
    (hf_eq : ∀ y, warpedClosedBallVal n hρ y ≠ 0 → f y = g (warpedClosedBallRadius n hρ y)) :
    f ∘ warpedBallPolarMap a ha n hρ =
      fun q ↦ g (flatIccCoord a R q.ofWithMetric.1) := by
  funext q
  have hq_pos : 0 < warpedClosedBallRadius n hρ (warpedBallPolarMap a ha n hρ q) := by
    rw [warpedClosedBallRadius_warpedBallPolarMap, flatIccCoord_def]
    exact lt_of_lt_of_le ha q.ofWithMetric.1.ofWithMetric.property.1
  have hq_ne : warpedClosedBallVal n hρ (warpedBallPolarMap a ha n hρ q) ≠ 0 := by
    intro h0
    rw [warpedClosedBallVal_eq_zero_iff.mp h0, warpedClosedBallRadius_origin] at hq_pos
    exact lt_irrefl 0 hq_pos
  rw [Function.comp_apply, hf_eq _ hq_ne, warpedClosedBallRadius_warpedBallPolarMap]

/-- Riemannian gradient of a radial function `f(y) = g(r(y))` away from the origin. -/
theorem mgradient_radial_warpedClosedBall_of_ne_zero {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {f : WarpedClosedBall n hρ → ℝ} {x : WarpedClosedBall n hρ}
    (hx0 : warpedClosedBallVal n hρ x ≠ 0) (hf_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) f x)
    (hf_eq : ∀ y, warpedClosedBallVal n hρ y ≠ 0 → f y = g (warpedClosedBallRadius n hρ y)) :
    mgradient (𝓡∂ (n + 1)) f x =
      deriv g (warpedClosedBallRadius n hρ x) • warpedClosedBallRadialUnit n hρ x := by
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = warpedClosedBallRadius n hρ x / 2 := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; exact half_pos (warpedClosedBallRadius_pos_of_ne_zero hx0)
  have : Fact (a < R) := ⟨by rw [ha_def]; linarith [warpedClosedBallRadius_le hρ x]⟩
  obtain ⟨p, hp_eq, _, u, hu_norm, hu_apply, hu_eq⟩ :=
    exists_warpedBallPolarMap_preimage hx0 ha (by rw [ha_def]; linarith)
  clear ha_def
  subst hp_eq
  have hiso := isLocalRiemannianIsometry_warpedBallPolarMap a ha n hρ
  rw [← hiso.mfderiv_mgradient_comp hf_md, radial_comp_warpedBallPolarMap_eq ha hρ hf_eq]
  have hm := mgradient_radial_warpedIntervalSphere p (hg _)
  have h1d : Module.finrank ℝ (TangentSpace (𝓡∂ 1) p.ofWithMetric.1) = 1 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' u hu0).mp h1d
    (mgradient (𝓡∂ 1) (g ∘ flatIccCoord a R) p.ofWithMetric.1)
  have hc_eq : c = deriv g (flatIccCoord a R p.ofWithMetric.1) := by
    have hiso_c := isLocalRiemannianIsometry_flatIccCoord (a := a) (b := R)
    have hi := hiso_c.inner_mfderiv p.ofWithMetric.1
      (mgradient (𝓡∂ 1) (g ∘ flatIccCoord a R) p.ofWithMetric.1) u
    rw [hiso_c.mfderiv_mgradient_comp (hg _).mdifferentiableAt] at hi
    have hRHS : inner ℝ (mgradient (𝓡∂ 1) (g ∘ flatIccCoord a R) p.ofWithMetric.1) u = c := by
      rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    have hu_symm : mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a R) p.ofWithMetric.1 u =
        (NormedSpace.fromTangentSpace (flatIccCoord a R p.ofWithMetric.1)).symm 1 := by
      apply (NormedSpace.fromTangentSpace (flatIccCoord a R p.ofWithMetric.1)).injective
      rw [hu_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [hRHS, hu_symm, inner_mgradient, mvfderiv_eq_fderiv_apply,
      NormedSpace.fromTangentSpace_symm_apply, fderiv_apply_one_eq_deriv] at hi
    exact hi.symm
  have hgrad_p : mgradient ((𝓡∂ 1).prod (𝓡 n))
      (fun q : WithMetric (warpedIntervalSphereMetric a R n ρ hρ.contDiff (hρ.rho_pos_on_Icc ha)) ↦
        g (flatIccCoord a R q.ofWithMetric.1)) p =
      deriv g (flatIccCoord a R p.ofWithMetric.1) • (warpedTangentEquiv p).symm (u, 0) := by
    apply (warpedTangentEquiv p).injective
    rw [hm, map_smul, ContinuousLinearEquiv.apply_symm_apply, ← hc, hc_eq]
    exact Prod.ext rfl (smul_zero _).symm
  rw [hgrad_p, map_smul, hu_eq, warpedClosedBallRadius_warpedBallPolarMap]

private lemma hessian_radial_alg {g ρ : ℝ → ℝ} {r₀ r₁ iv0 iv1 iv2 vr wr : ℝ} (hr : r₁ = r₀)
    (hρ : ρ r₀ ≠ 0) (h1 : iv1 = vr * wr) (hVW : iv0 = iv1 + ρ r₀ ^ 2 * iv2) :
    deriv (deriv g) r₀ * iv1 + ρ r₀ * deriv ρ r₀ * deriv g r₀ * iv2 =
      deriv (deriv g) r₁ * vr * wr +
        (deriv ρ r₁ / ρ r₁) * deriv g r₁ * (iv0 - vr * wr) := by
  subst hr; subst h1
  field_simp [hρ]
  linear_combination -deriv ρ r₁ * deriv g r₁ * hVW

/-- Riemannian Hessian of a radial function `f(y) = g(r(y))` away from the origin. -/
theorem hessian_radial_warpedClosedBall_of_ne_zero {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {f : WarpedClosedBall n hρ → ℝ} {x : WarpedClosedBall n hρ}
    (hx0 : warpedClosedBallVal n hρ x ≠ 0) (hf_md : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 f x)
    (hf_eq : ∀ y, warpedClosedBallVal n hρ y ≠ 0 → f y = g (warpedClosedBallRadius n hρ y))
    (X Y : TangentSpace (𝓡∂ (n + 1)) x) :
    hessian (𝓡∂ (n + 1)) f x X Y =
      deriv (deriv g) (warpedClosedBallRadius n hρ x) *
          inner ℝ X (warpedClosedBallRadialUnit n hρ x) *
          inner ℝ Y (warpedClosedBallRadialUnit n hρ x) +
        (deriv ρ (warpedClosedBallRadius n hρ x) / ρ (warpedClosedBallRadius n hρ x)) *
          deriv g (warpedClosedBallRadius n hρ x) *
          (inner ℝ X Y -
            inner ℝ X (warpedClosedBallRadialUnit n hρ x) *
              inner ℝ Y (warpedClosedBallRadialUnit n hρ x)) := by
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = warpedClosedBallRadius n hρ x / 2 := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; exact half_pos (warpedClosedBallRadius_pos_of_ne_zero hx0)
  have : Fact (a < R) := ⟨by rw [ha_def]; linarith [warpedClosedBallRadius_le hρ x]⟩
  obtain ⟨p, hp_eq, _, u, hu_norm, _, hu_eq⟩ :=
    exists_warpedBallPolarMap_preimage hx0 ha (by rw [ha_def]; linarith)
  clear ha_def
  subst hp_eq
  let _ : IsContMDiffRiemannianBundle ((𝓡∂ 1).prod (𝓡 n)) 1
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n))
    (fun q : WithMetric (warpedIntervalSphereMetric a R n ρ hρ.contDiff (hρ.rho_pos_on_Icc ha)) ↦
      TangentSpace ((𝓡∂ 1).prod (𝓡 n)) q) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have hiso := isLocalRiemannianIsometry_warpedBallPolarMap a ha n hρ
  obtain ⟨V, rfl⟩ := hiso.mfderiv_surjective p X
  obtain ⟨W, rfl⟩ := hiso.mfderiv_surjective p Y
  have hV1 := inner_polar_fst_eq_radial p u hu_norm hu_eq V
  have hW1 := inner_polar_fst_eq_radial p u hu_norm hu_eq W
  have h1 := inner_smul_unit_eq hu_norm hV1 hW1
  have hVW := (hiso.inner_mfderiv p V W).trans (inner_warpedIntervalSphere_eq p V W)
  have hρ_ne : ρ (flatIccCoord a R p.ofWithMetric.1) ≠ 0 := by
    rw [flatIccCoord_def]
    exact (hρ.rho_pos_on_Icc ha _ p.ofWithMetric.1.ofWithMetric.property).ne'
  refine (hiso.hessian_comp hf_md V W).symm.trans ?_
  refine (congrFun (congrFun
    (congrArg (fun φ ↦ hessian ((𝓡∂ 1).prod (𝓡 n)) φ p)
      (radial_comp_warpedBallPolarMap_eq ha hρ hf_eq)) V) W).trans ?_
  exact (hessian_radial_warpedIntervalSphere hg p V W).trans
    (hessian_radial_alg (warpedClosedBallRadius_warpedBallPolarMap p) hρ_ne h1 hVW)

/-- Laplace--Beltrami operator of a radial function `f(y) = g(r(y))` away from the origin. -/
theorem laplaceBeltrami_radial_warpedClosedBall_of_ne_zero {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {f : WarpedClosedBall n hρ → ℝ} {x : WarpedClosedBall n hρ}
    (hx0 : warpedClosedBallVal n hρ x ≠ 0) (hf_md : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 f x)
    (hf_eq : ∀ y, warpedClosedBallVal n hρ y ≠ 0 → f y = g (warpedClosedBallRadius n hρ y)) :
    laplaceBeltrami (𝓡∂ (n + 1)) f x =
      deriv (deriv g) (warpedClosedBallRadius n hρ x) +
        (n : ℝ) * (deriv ρ (warpedClosedBallRadius n hρ x) / ρ (warpedClosedBallRadius n hρ x)) *
          deriv g (warpedClosedBallRadius n hρ x) := by
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = warpedClosedBallRadius n hρ x / 2 := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; exact half_pos (warpedClosedBallRadius_pos_of_ne_zero hx0)
  have : Fact (a < R) := ⟨by rw [ha_def]; linarith [warpedClosedBallRadius_le hρ x]⟩
  obtain ⟨p, hp_eq, _, _, _, _, _⟩ :=
    exists_warpedBallPolarMap_preimage hx0 ha (by rw [ha_def]; linarith)
  clear ha_def
  subst hp_eq
  let _ : IsContMDiffRiemannianBundle ((𝓡∂ 1).prod (𝓡 n)) 1
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n))
    (fun q : WithMetric (warpedIntervalSphereMetric a R n ρ hρ.contDiff (hρ.rho_pos_on_Icc ha)) ↦
      TangentSpace ((𝓡∂ 1).prod (𝓡 n)) q) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have hiso := isLocalRiemannianIsometry_warpedBallPolarMap a ha n hρ
  rw [← hiso.laplaceBeltrami_comp hf_md, radial_comp_warpedBallPolarMap_eq ha hρ hf_eq,
    laplaceBeltrami_radial hg p, warpedClosedBallRadius_warpedBallPolarMap]

/-- **Global smooth radial derivative** `σ(x) = ρ'(r(x))` on `WarpedClosedBall n hρ`, defined via
the even-variable identity `ρ'(r) = φ(r²) + 2 r² φ'(r²)` so that it is `C^∞` across the origin. -/
def warpedRadialDeriv (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ} (hρ : IsSmoothWarpedBallProfile R ρ)
    (x : WarpedClosedBall n hρ) : ℝ :=
  let s := R ^ 2 * ‖warpedClosedBallVal n hρ x‖ ^ 2
  hρ.phi s + 2 * s * deriv hρ.phi s

/-- Definitional unfolding of `warpedRadialDeriv n hρ x`. -/
theorem warpedRadialDeriv_def (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    warpedRadialDeriv n hρ x =
      let s := R ^ 2 * ‖warpedClosedBallVal n hρ x‖ ^ 2
      hρ.phi s + 2 * s * deriv hρ.phi s := by
  rw [warpedRadialDeriv]

/-- Pointwise identification `warpedRadialDeriv n hρ x = deriv ρ (warpedClosedBallRadius n hρ x)`
at every point of `WarpedClosedBall n hρ` (including `x = 0` and `∂M`). -/
@[simp]
theorem warpedRadialDeriv_eq_deriv (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    warpedRadialDeriv n hρ x = deriv ρ (warpedClosedBallRadius n hρ x) := by
  rw [warpedRadialDeriv_def, hρ.deriv_eq, warpedClosedBallRadius_def]
  ring_nf

/-- At the origin, `warpedRadialDeriv` equals `1`. -/
theorem warpedRadialDeriv_origin (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    warpedRadialDeriv n hρ (warpedClosedBallOrigin n hρ) = 1 := by
  rw [warpedRadialDeriv_eq_deriv, warpedClosedBallRadius_origin, hρ.deriv_rho_zero]

/-- On `∂(WarpedClosedBall n hρ)`, `warpedRadialDeriv` equals the constant `deriv ρ R`. -/
theorem warpedRadialDeriv_of_mem_boundary {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) :
    warpedRadialDeriv n hρ x = deriv ρ R := by
  rw [warpedRadialDeriv_eq_deriv, (warpedClosedBallRadius_eq_iff_mem_boundary hρ x).mpr hx]

/-- `warpedRadialDeriv n hρ` is `C^∞` everywhere on `WarpedClosedBall n hρ`, including `x = 0`. -/
theorem contMDiff_warpedRadialDeriv (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (warpedRadialDeriv n hρ) := by
  have hs : ContDiff ℝ ∞ (fun y : ESp n ↦ R ^ 2 * ‖y‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hd : ContDiff ℝ ∞ (deriv hρ.phi) := (contDiff_infty_iff_deriv.mp hρ.contDiff_phi).2
  have hF : ContDiff ℝ ∞
      (fun y : ESp n ↦ hρ.phi (R ^ 2 * ‖y‖ ^ 2) + 2 * (R ^ 2 * ‖y‖ ^ 2) *
        deriv hρ.phi (R ^ 2 * ‖y‖ ^ 2)) :=
    (hρ.contDiff_phi.comp hs).add ((contDiff_const.mul hs).mul (hd.comp hs))
  exact hF.contMDiff.comp (contMDiff_warpedClosedBallVal n hρ)

/-- Global Riemannian gradient of `warpedRadialDeriv`: `∇σ(x) = ρ''(r(x)) • ∂_r` everywhere on
`WarpedClosedBall n hρ` (including `x = 0`, where both sides vanish). -/
theorem mgradient_warpedRadialDeriv (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    mgradient (𝓡∂ (n + 1)) (warpedRadialDeriv n hρ) x =
      deriv (deriv ρ) (warpedClosedBallRadius n hρ x) • warpedClosedBallRadialUnit n hρ x := by
  have hd1 : Differentiable ℝ (deriv ρ) :=
    (contDiff_infty_iff_deriv.mp hρ.contDiff).2.differentiable (by simp)
  have hne : ∀ y, warpedClosedBallVal n hρ y ≠ 0 →
      mgradient (𝓡∂ (n + 1)) (warpedRadialDeriv n hρ) y =
        deriv (deriv ρ) (warpedClosedBallRadius n hρ y) • warpedClosedBallRadialUnit n hρ y :=
    fun y hy0 ↦ mgradient_radial_warpedClosedBall_of_ne_zero hρ hd1 hy0
      ((contMDiff_warpedRadialDeriv n hρ y).mdifferentiableAt (by simp))
      fun z _ ↦ warpedRadialDeriv_eq_deriv n hρ z
  rcases eq_or_ne (warpedClosedBallVal n hρ x) 0 with hx0 | hx0
  · rw [warpedClosedBallVal_eq_zero_iff.mp hx0]
    rw [warpedClosedBallRadialUnit_origin, smul_zero]
    obtain ⟨y, hy_ne, hy_lim⟩ := exists_tendsto_origin_ne_zero n hρ
    have hgrad_cont : Continuous (fun z ↦ ‖mgradient (𝓡∂ (n + 1)) (warpedRadialDeriv n hρ) z‖) := by
      have hg : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
          (T% (mgradient (𝓡∂ (n + 1)) (warpedRadialDeriv n hρ))) :=
        contMDiff_mgradient (by simpa using contMDiff_warpedRadialDeriv n hρ)
      have hsq : Continuous
          (fun z ↦ inner ℝ (mgradient (𝓡∂ (n + 1)) (warpedRadialDeriv n hρ) z)
            (mgradient (𝓡∂ (n + 1)) (warpedRadialDeriv n hρ) z)) :=
        (ContMDiff.inner_bundle (IB := 𝓡∂ (n + 1)) (F := ESp n)
          (E := fun z : WarpedClosedBall n hρ ↦ TangentSpace (𝓡∂ (n + 1)) z)
          (b := id) hg hg).continuous
      have heq_n : (fun z ↦ ‖mgradient (𝓡∂ (n + 1)) (warpedRadialDeriv n hρ) z‖) =
          fun z ↦ Real.sqrt (inner ℝ (mgradient (𝓡∂ (n + 1)) (warpedRadialDeriv n hρ) z)
            (mgradient (𝓡∂ (n + 1)) (warpedRadialDeriv n hρ) z)) :=
        funext fun z ↦ norm_eq_sqrt_real_inner _
      rw [heq_n]; exact Real.continuous_sqrt.comp hsq
    have hdd0 : deriv (deriv ρ) 0 = 0 := by
      have h0 := hρ.iteratedDeriv_two_mul_zero 1
      rwa [Nat.mul_one, iteratedDeriv_succ, iteratedDeriv_one] at h0
    have hrad_cont : Continuous (warpedClosedBallRadius n hρ) := by
      rw [show warpedClosedBallRadius n hρ = fun z ↦ R * ‖warpedClosedBallVal n hρ z‖ from
        funext (warpedClosedBallRadius_def n hρ)]
      exact continuous_const.mul
        (continuous_norm.comp (contMDiff_warpedClosedBallVal n hρ (k := ∞)).continuous)
    have hdd_cont : Continuous (deriv (deriv ρ)) :=
      (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hρ.contDiff).2).2.continuous
    have hlim0 : Tendsto (fun k ↦ ‖mgradient (𝓡∂ (n + 1)) (warpedRadialDeriv n hρ) (y k)‖)
        atTop (𝓝 0) := by
      have heq_k : (fun k ↦ ‖mgradient (𝓡∂ (n + 1)) (warpedRadialDeriv n hρ) (y k)‖) =
          fun k ↦ |deriv (deriv ρ) (warpedClosedBallRadius n hρ (y k))| := by
        funext k
        rw [hne (y k) (hy_ne k), norm_smul, norm_warpedClosedBallRadialUnit hρ (hy_ne k),
          mul_one, Real.norm_eq_abs]
      rw [heq_k, ← abs_zero, ← hdd0, ← warpedClosedBallRadius_origin n hρ]
      exact (continuous_abs.comp (hdd_cont.comp hrad_cont) |>.tendsto _).comp hy_lim
    exact norm_eq_zero.mp
      (tendsto_nhds_unique ((hgrad_cont.tendsto _).comp hy_lim) hlim0)
  · exact hne x hx0

/-- **Global smooth closed conformal weight** `w(x) = ∫_{r(x)}^R ρ(t) dt`, defined via the
even-variable integral `(1 / 2) * ∫ u in (R² ‖x‖²)..(R²), φ(u)` so that it is `C^∞` across `x = 0`.
-/
def warpedConformalWeight (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ} (hρ : IsSmoothWarpedBallProfile R ρ)
    (x : WarpedClosedBall n hρ) : ℝ :=
  (1 / 2 : ℝ) * ∫ u in (R ^ 2 * ‖warpedClosedBallVal n hρ x‖ ^ 2)..(R ^ 2), hρ.phi u

/-- Definitional unfolding of `warpedConformalWeight n hρ x`. -/
theorem warpedConformalWeight_def (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    warpedConformalWeight n hρ x =
      (1 / 2 : ℝ) * ∫ u in (R ^ 2 * ‖warpedClosedBallVal n hρ x‖ ^ 2)..(R ^ 2), hρ.phi u := by
  rw [warpedConformalWeight]

private lemma half_integral_phi_sq_eq {R : ℝ} {ρ : ℝ → ℝ} (hρ : IsSmoothWarpedBallProfile R ρ)
    (r : ℝ) :
    (1 / 2 : ℝ) * (∫ u in (r ^ 2)..(R ^ 2), hρ.phi u) = ∫ t in r..R, ρ t := by
  let G : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, hρ.phi u
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (hρ.phi s) s := fun s ↦
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hρ.contDiff_phi.continuous.intervalIntegrable (μ := volume) 0 s)
      (hρ.contDiff_phi.continuous.stronglyMeasurableAtFilter volume (𝓝 s))
      hρ.contDiff_phi.continuous.continuousAt).hasDerivAt
  have hd : ∀ t ∈ uIcc r R, HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * G (x ^ 2)) (ρ t) t := by
    intro t _
    have hc := (hG_deriv (t ^ 2)).comp t (hasDerivAt_pow 2 t)
    have hm := hc.const_mul (1 / 2 : ℝ)
    change HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * G (x ^ 2)) _ t at hm
    convert hm using 1
    rw [hρ.eq_mul_phi t]; norm_num; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hρ.contDiff.continuous.intervalIntegrable (μ := volume) r R)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hρ.contDiff_phi.continuous.intervalIntegrable (μ := volume) 0 (r ^ 2))
    (hρ.contDiff_phi.continuous.intervalIntegrable (μ := volume) (r ^ 2) (R ^ 2))
  dsimp only [G] at hftc
  linarith

/-- Identification `warpedConformalWeight n hρ x = ∫ t in (warpedClosedBallRadius n hρ x)..R, ρ t`
at every point of `WarpedClosedBall n hρ`. -/
theorem warpedConformalWeight_eq_integral (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    warpedConformalWeight n hρ x = ∫ t in (warpedClosedBallRadius n hρ x)..R, ρ t := by
  rw [warpedConformalWeight_def, ← half_integral_phi_sq_eq hρ, warpedClosedBallRadius_def]
  ring_nf

/-- `warpedConformalWeight n hρ` is `C^∞` everywhere on `WarpedClosedBall n hρ`, including `x = 0`.
-/
theorem contMDiff_warpedConformalWeight (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (warpedConformalWeight n hρ) := by
  let H : ℝ → ℝ := fun s ↦ s * ∫ θ in (0 : ℝ)..1, hρ.phi (θ * s)
  have hH_cd : ContDiff ℝ ∞ H :=
    contDiff_id.mul
      ((hρ.contDiff_phi.comp (contDiff_snd.mul contDiff_fst)).parametric_intervalIntegral)
  have hH_eq : ∀ s : ℝ, ∫ u in (0 : ℝ)..s, hρ.phi u = H s := fun s ↦ by
    let F : ℝ → ℝ := fun θ ↦ ∫ u in (0 : ℝ)..(θ * s), hρ.phi u
    have hF : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt F (hρ.phi (θ * s) * s) θ := fun θ _ ↦ by
      have h1 := (intervalIntegral.integral_hasStrictDerivAt_right
        (hρ.contDiff_phi.continuous.intervalIntegrable (μ := volume) 0 (θ * s))
        (hρ.contDiff_phi.continuous.stronglyMeasurableAtFilter volume (𝓝 (θ * s)))
        hρ.contDiff_phi.continuous.continuousAt).hasDerivAt
      have hmul := (hasDerivAt_id θ).mul_const s
      have hcomp := h1.comp θ hmul
      change HasDerivAt F _ θ at hcomp
      convert hcomp using 1
      ring
    have hint : IntervalIntegrable (fun θ : ℝ ↦ hρ.phi (θ * s) * s) volume 0 1 :=
      ((hρ.contDiff_phi.continuous.comp
        (continuous_id.mul continuous_const)).mul continuous_const).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
    simp only [F, one_mul, zero_mul, intervalIntegral.integral_same, sub_zero] at hftc
    rw [← hftc, intervalIntegral.integral_mul_const, mul_comm]
  have hw_eq : warpedConformalWeight n hρ = fun x ↦
      (1 / 2 : ℝ) * ((∫ u in (0 : ℝ)..(R ^ 2), hρ.phi u) -
        H (R ^ 2 * ‖warpedClosedBallVal n hρ x‖ ^ 2)) := by
    funext x
    rw [warpedConformalWeight_def, ← hH_eq]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hρ.contDiff_phi.continuous.intervalIntegrable (μ := volume) 0
        (R ^ 2 * ‖warpedClosedBallVal n hρ x‖ ^ 2))
      (hρ.contDiff_phi.continuous.intervalIntegrable (μ := volume)
        (R ^ 2 * ‖warpedClosedBallVal n hρ x‖ ^ 2) (R ^ 2))
    linarith
  rw [hw_eq]
  have hs : ContDiff ℝ ∞ (fun y : ESp n ↦ R ^ 2 * ‖y‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  exact ((contDiff_const.mul (contDiff_const.sub (hH_cd.comp hs))).contMDiff).comp
    (contMDiff_warpedClosedBallVal n hρ)

/-- Nonnegativity `0 ≤ warpedConformalWeight n hρ x` everywhere on `WarpedClosedBall n hρ`. -/
theorem warpedConformalWeight_nonneg {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    0 ≤ warpedConformalWeight n hρ x := by
  rw [warpedConformalWeight_eq_integral]
  exact intervalIntegral.integral_nonneg (warpedClosedBallRadius_le hρ x) fun t ht ↦
    hρ.rho_nonneg_of_nonneg ⟨(warpedClosedBallRadius_nonneg hρ x).trans ht.1, ht.2⟩

/-- Upper bound `w(x) ≤ (R - r(x)) * ρ(R)` whenever `ρ ≤ ρ(R)` on `[0, R]`. -/
theorem warpedConformalWeight_le_mul_boundary {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (hle : ∀ r ∈ Icc 0 R, ρ r ≤ ρ R)
    (x : WarpedClosedBall n hρ) :
    warpedConformalWeight n hρ x ≤ (R - warpedClosedBallRadius n hρ x) * ρ R := by
  rw [warpedConformalWeight_eq_integral]
  have hmono := intervalIntegral.integral_mono_on (warpedClosedBallRadius_le hρ x)
    (hρ.contDiff.continuous.intervalIntegrable (μ := volume) _ _)
    (continuous_const.intervalIntegrable (μ := volume) _ _)
    fun t ht ↦ hle t ⟨(warpedClosedBallRadius_nonneg hρ x).trans ht.1, ht.2⟩
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using hmono

/-- Boundary vanishing `warpedConformalWeight n hρ x = 0` for `x ∈ ∂M`. -/
@[simp]
theorem warpedConformalWeight_of_mem_boundary {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) :
    warpedConformalWeight n hρ x = 0 := by
  rw [warpedConformalWeight_eq_integral,
    (warpedClosedBallRadius_eq_iff_mem_boundary hρ x).mpr hx, intervalIntegral.integral_same]

/-- `warpedConformalWeight n hρ x = 0` if and only if `x` lies on the manifold boundary `∂M`. -/
theorem warpedConformalWeight_eq_zero_iff_mem_boundary {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    warpedConformalWeight n hρ x = 0 ↔
      x ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) := by
  refine ⟨fun hw ↦ ?_, warpedConformalWeight_of_mem_boundary hρ⟩
  by_contra hnb
  have hlt : ‖warpedClosedBallVal n hρ x‖ < 1 :=
    lt_of_le_of_ne (norm_warpedClosedBallVal_le hρ x)
      (mt (mem_boundary_warpedClosedBall_iff hρ x).mpr hnb)
  have hs_lt : R ^ 2 * ‖warpedClosedBallVal n hρ x‖ ^ 2 < R ^ 2 := by
    have hsq : ‖warpedClosedBallVal n hρ x‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg (warpedClosedBallVal n hρ x)]
    nlinarith [sq_pos_of_pos hρ.radius_pos]
  have hs0 : 0 ≤ R ^ 2 * ‖warpedClosedBallVal n hρ x‖ ^ 2 :=
    mul_nonneg (sq_nonneg R) (sq_nonneg _)
  have hpos : 0 < ∫ u in (R ^ 2 * ‖warpedClosedBallVal n hρ x‖ ^ 2)..(R ^ 2), hρ.phi u :=
    intervalIntegral.integral_pos hs_lt hρ.contDiff_phi.continuous.continuousOn
      (fun u hu ↦ (hρ.phi_pos ⟨le_trans hs0 hu.1.le, hu.2⟩).le)
      ⟨R ^ 2, ⟨hs_lt.le, le_rfl⟩, hρ.phi_pos ⟨sq_nonneg R, le_rfl⟩⟩
  rw [warpedConformalWeight_def] at hw
  linarith

private lemma radialWeightProfile_deriv {R : ℝ} {ρ : ℝ → ℝ} (hρ : IsSmoothWarpedBallProfile R ρ) :
    let g : ℝ → ℝ := fun r ↦ ∫ t in r..R, ρ t
    ContDiff ℝ 2 g ∧ (∀ r, deriv g r = -ρ r) ∧ (∀ r, deriv (deriv g) r = -deriv ρ r) := by
  intro g
  have hg_eq : g = fun r ↦ (∫ t in (0 : ℝ)..R, ρ t) - ∫ t in (0 : ℝ)..r, ρ t := by
    funext r
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hρ.contDiff.continuous.intervalIntegrable (μ := volume) 0 r)
      (hρ.contDiff.continuous.intervalIntegrable (μ := volume) r R)
    dsimp only [g]; linarith
  have hhd : ∀ r, HasDerivAt g (-ρ r) r := fun r ↦ by
    rw [hg_eq]
    have h1 := (intervalIntegral.integral_hasStrictDerivAt_right
      (hρ.contDiff.continuous.intervalIntegrable (μ := volume) 0 r)
      (hρ.contDiff.continuous.stronglyMeasurableAtFilter volume (𝓝 r))
      hρ.contDiff.continuous.continuousAt).hasDerivAt
    convert (hasDerivAt_const r (∫ t in (0 : ℝ)..R, ρ t)).sub h1 using 1
    ring
  have hd1 : deriv g = -ρ := funext fun r ↦ (hhd r).deriv
  have hg_cd : ContDiff ℝ 2 g := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨fun r ↦ (hhd r).differentiableAt, by simp, hd1 ▸ (hρ.contDiff.of_le (by simp)).neg⟩
  refine ⟨hg_cd, fun r ↦ (hhd r).deriv, fun r ↦ ?_⟩
  rw [hd1, deriv.neg]

/-- Global Riemannian gradient of `warpedConformalWeight`:
`∇w(x) = -ρ(r(x)) • ∂_r` at every point of `WarpedClosedBall n hρ` (including `x = 0`). -/
theorem mgradient_warpedConformalWeight (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    mgradient (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) x =
      -ρ (warpedClosedBallRadius n hρ x) • warpedClosedBallRadialUnit n hρ x := by
  obtain ⟨hg_cd, hgd1, _⟩ := radialWeightProfile_deriv hρ
  have hne : ∀ y, warpedClosedBallVal n hρ y ≠ 0 →
      mgradient (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) y =
        -ρ (warpedClosedBallRadius n hρ y) • warpedClosedBallRadialUnit n hρ y := by
    intro y hy0
    rw [mgradient_radial_warpedClosedBall_of_ne_zero hρ (hg_cd.differentiable two_ne_zero) hy0
      ((contMDiff_warpedConformalWeight n hρ y).mdifferentiableAt (by simp))
      (fun z _ ↦ warpedConformalWeight_eq_integral n hρ z), hgd1, neg_smul]
  rcases eq_or_ne (warpedClosedBallVal n hρ x) 0 with hx0 | hx0
  · rw [warpedClosedBallVal_eq_zero_iff.mp hx0, warpedClosedBallRadialUnit_origin, smul_zero]
    obtain ⟨y, hy_ne, hy_lim⟩ := exists_tendsto_origin_ne_zero n hρ
    have hgrad_cont :
        Continuous (fun z ↦ ‖mgradient (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) z‖) := by
      have hg : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
          (T% (mgradient (𝓡∂ (n + 1)) (warpedConformalWeight n hρ))) :=
        contMDiff_mgradient (by simpa using contMDiff_warpedConformalWeight n hρ)
      have hsq : Continuous
          (fun z ↦ inner ℝ (mgradient (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) z)
            (mgradient (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) z)) :=
        (ContMDiff.inner_bundle (IB := 𝓡∂ (n + 1)) (F := ESp n)
          (E := fun z : WarpedClosedBall n hρ ↦ TangentSpace (𝓡∂ (n + 1)) z)
          (b := id) hg hg).continuous
      have heq_n : (fun z ↦ ‖mgradient (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) z‖) =
          fun z ↦ Real.sqrt (inner ℝ (mgradient (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) z)
            (mgradient (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) z)) :=
        funext fun z ↦ norm_eq_sqrt_real_inner _
      rw [heq_n]; exact Real.continuous_sqrt.comp hsq
    have hrad_cont : Continuous (warpedClosedBallRadius n hρ) := by
      rw [show warpedClosedBallRadius n hρ = fun z ↦ R * ‖warpedClosedBallVal n hρ z‖ from
        funext (warpedClosedBallRadius_def n hρ)]
      exact continuous_const.mul
        (continuous_norm.comp (contMDiff_warpedClosedBallVal n hρ (k := ∞)).continuous)
    have hlim0 : Tendsto (fun k ↦ ‖mgradient (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) (y k)‖)
        atTop (𝓝 0) := by
      have heq_k : (fun k ↦ ‖mgradient (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) (y k)‖) =
          fun k ↦ |ρ (warpedClosedBallRadius n hρ (y k))| := by
        funext k
        rw [hne (y k) (hy_ne k), norm_smul,
          norm_warpedClosedBallRadialUnit hρ (hy_ne k), mul_one, Real.norm_eq_abs, abs_neg]
      rw [heq_k, ← abs_zero, ← hρ.rho_zero, ← warpedClosedBallRadius_origin n hρ]
      exact (continuous_abs.comp (hρ.contDiff.continuous.comp hrad_cont) |>.tendsto _).comp hy_lim
    exact norm_eq_zero.mp
      (tendsto_nhds_unique ((hgrad_cont.tendsto _).comp hy_lim) hlim0)
  · exact hne x hx0

/-- On `∂(WarpedClosedBall n hρ)`, `∇w(x) = -ρ(R) • unitOutwardNormal hx`. -/
theorem mgradient_warpedConformalWeight_boundary {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) :
    mgradient (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) x =
      -ρ R • unitOutwardNormal hx := by
  rw [mgradient_warpedConformalWeight,
    (warpedClosedBallRadius_eq_iff_mem_boundary hρ x).mpr hx,
    warpedClosedBallRadialUnit_eq_unitOutwardNormal hρ hx]

/-- **Global closed-conformal Hessian identity**:
`hessian (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) x X Y = -warpedRadialDeriv n hρ x * ⟪X, Y⟫`
at every point `x : WarpedClosedBall n hρ` (including `x = 0` and `∂M`). -/
theorem hessian_warpedConformalWeight (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ)
    (X Y : TangentSpace (𝓡∂ (n + 1)) x) :
    hessian (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) x X Y =
      -warpedRadialDeriv n hρ x * inner ℝ X Y := by
  obtain ⟨hg_cd, hgd1, hgd2⟩ := radialWeightProfile_deriv hρ
  have hne : ∀ (y : WarpedClosedBall n hρ), warpedClosedBallVal n hρ y ≠ 0 →
      ∀ (U V : TangentSpace (𝓡∂ (n + 1)) y),
        hessian (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) y U V =
          -warpedRadialDeriv n hρ y * inner ℝ U V := by
    intro y hy0 U V
    rw [hessian_radial_warpedClosedBall_of_ne_zero hρ hg_cd hy0
      ((contMDiff_warpedConformalWeight n hρ y).of_le (by simp))
      (fun z _ ↦ warpedConformalWeight_eq_integral n hρ z) U V,
      hgd1, hgd2, warpedRadialDeriv_eq_deriv]
    have hρ_ne : ρ (warpedClosedBallRadius n hρ y) ≠ 0 :=
      (hρ.rho_pos_of_pos ⟨warpedClosedBallRadius_pos_of_ne_zero hy0,
        warpedClosedBallRadius_le hρ y⟩).ne'
    field_simp [hρ_ne]; ring
  rcases eq_or_ne (warpedClosedBallVal n hρ x) 0 with hx0 | hx0
  · obtain rfl := warpedClosedBallVal_eq_zero_iff.mp hx0
    obtain ⟨P, hP, hP0⟩ := exists_contMDiff_section_eq (𝓡∂ (n + 1)) (ESp n) ∞
      (V := TangentSpace (𝓡∂ (n + 1))) X
    obtain ⟨Q, hQ, hQ0⟩ := exists_contMDiff_section_eq (𝓡∂ (n + 1)) (ESp n) ∞
      (V := TangentSpace (𝓡∂ (n + 1))) Y
    obtain ⟨y, hy_ne, hy_lim⟩ := exists_tendsto_origin_ne_zero n hρ
    have hL : ContinuousAt
        (fun z ↦ hessian (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) z (P z) (Q z))
        (warpedClosedBallOrigin n hρ) :=
      (contMDiffAt_hessian_pair (n := 0) (m := ∞) (k := ∞) (by simp) (by simp) isOpen_univ
        ((contMDiff_warpedConformalWeight n hρ).of_le (by simp)).contMDiffOn (γ := id)
        (mem_univ _) (hP.of_le (by simp)).contMDiffAt
        (hQ.of_le (by simp)).contMDiffAt).continuousAt
    have hR_cont : Continuous
        (fun z ↦ -warpedRadialDeriv n hρ z * inner ℝ (P z) (Q z)) :=
      (contMDiff_warpedRadialDeriv n hρ).continuous.neg.mul
        (ContMDiff.inner_bundle (IB := 𝓡∂ (n + 1)) (F := ESp n)
          (E := fun z : WarpedClosedBall n hρ ↦ TangentSpace (𝓡∂ (n + 1)) z)
          (b := id) hP hQ).continuous
    have hlim := tendsto_nhds_unique (hL.tendsto.comp hy_lim)
      (((hR_cont.tendsto _).comp hy_lim).congr fun k ↦
        (hne (y k) (hy_ne k) (P (y k)) (Q (y k))).symm)
    rwa [hP0, hQ0] at hlim
  · exact hne x hx0 X Y

/-- **Global Laplace--Beltrami identity for `warpedConformalWeight`**:
`laplaceBeltrami (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) x = -(n + 1) * warpedRadialDeriv n hρ x`
everywhere on `WarpedClosedBall n hρ` (including `x = 0` and `∂M`). -/
theorem laplaceBeltrami_warpedConformalWeight (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    laplaceBeltrami (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) x =
      -((n : ℝ) + 1) * warpedRadialDeriv n hρ x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡∂ (n + 1)) x)
  rw [laplaceBeltrami_eq_sum_hessian (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) x b]
  have hterm : ∀ i, hessian (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) x (b i) (b i) =
      -warpedRadialDeriv n hρ x := fun i ↦ by
    rw [hessian_warpedConformalWeight n hρ x (b i) (b i), b.inner_eq_one, mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  ring

/-- Trace-free conformal Hessian identity `Hess w = (Δw / (n + 1)) g` everywhere on
`WarpedClosedBall n hρ`. -/
theorem hessian_warpedConformalWeight_eq_div_laplaceBeltrami (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ)
    (X Y : TangentSpace (𝓡∂ (n + 1)) x) :
    hessian (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) x X Y =
      (laplaceBeltrami (𝓡∂ (n + 1)) (warpedConformalWeight n hρ) x / ((n : ℝ) + 1)) *
        inner ℝ X Y := by
  rw [hessian_warpedConformalWeight, laplaceBeltrami_warpedConformalWeight]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn1]

/-- Pointwise Leibniz divergence identity for `(warpedRadialDeriv n hρ - deriv ρ R) • X`. -/
theorem divergence_warpedRadialDeriv_sub_smul {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ)
    {X : (x : WarpedClosedBall n hρ) → TangentSpace (𝓡∂ (n + 1)) x}
    {x : WarpedClosedBall n hρ}
    (hX : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent (T% X) x) :
    divergence (𝓡∂ (n + 1)) ((fun y ↦ warpedRadialDeriv n hρ y - deriv ρ R) • X) x =
      inner ℝ (mgradient (𝓡∂ (n + 1)) (warpedRadialDeriv n hρ) x) (X x) +
        (warpedRadialDeriv n hρ x - deriv ρ R) * divergence (𝓡∂ (n + 1)) X x := by
  have hσ_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) (warpedRadialDeriv n hρ) x :=
    (contMDiff_warpedRadialDeriv n hρ x).mdifferentiableAt (by simp)
  rw [divergence_smul_function (𝓡∂ (n + 1))
      (fun y ↦ warpedRadialDeriv n hρ y - deriv ρ R) X x
      (hσ_md.sub mdifferentiableAt_const) hX]
  have hsub : mvfderiv (𝓡∂ (n + 1)) (fun y ↦ warpedRadialDeriv n hρ y - deriv ρ R) x (X x) =
      inner ℝ (mgradient (𝓡∂ (n + 1)) (warpedRadialDeriv n hρ) x) (X x) := by
    change mvfderiv (𝓡∂ (n + 1)) (warpedRadialDeriv n hρ - fun _ ↦ deriv ρ R) x (X x) = _
    rw [mvfderiv_sub hσ_md mdifferentiableAt_const, sub_apply, mvfderiv_const, zero_apply,
      sub_zero, inner_mgradient]
  rw [hsub, add_comm]

/-- Boundary vanishing of `(warpedRadialDeriv n hρ - deriv ρ R) • X` on `∂M`. -/
theorem warpedRadialDeriv_sub_smul_eq_zero_of_mem_boundary {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ)
    (X : (x : WarpedClosedBall n hρ) → TangentSpace (𝓡∂ (n + 1)) x)
    {x : WarpedClosedBall n hρ}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) :
    ((fun y ↦ warpedRadialDeriv n hρ y - deriv ρ R) • X) x = 0 := by
  change (warpedRadialDeriv n hρ x - deriv ρ R) • X x = 0
  rw [warpedRadialDeriv_of_mem_boundary hρ hx, sub_self, zero_smul]

/-- **Global zero-boundary radial-derivative integration-by-parts identity**: for any `C¹` vector
field `X` on `WarpedClosedBall n hρ`,
`∫ ⟪∇σ, X⟫ dV = -∫ (σ - ρ'(R)) div X dV`, with zero boundary term and zero pole singularity. -/
theorem integral_inner_mgradient_warpedRadialDeriv_eq {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ)
    {X : (x : WarpedClosedBall n hρ) → TangentSpace (𝓡∂ (n + 1)) x}
    (hX : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% X)) :
    ∫ x, inner ℝ (mgradient (𝓡∂ (n + 1)) (warpedRadialDeriv n hρ) x) (X x)
        ∂riemannianVolume (𝓡∂ (n + 1)) (WarpedClosedBall n hρ) =
      -∫ x, (warpedRadialDeriv n hρ x - deriv ρ R) * divergence (𝓡∂ (n + 1)) X x
        ∂riemannianVolume (𝓡∂ (n + 1)) (WarpedClosedBall n hρ) := by
  let φ : WarpedClosedBall n hρ → ℝ := fun y ↦ warpedRadialDeriv n hρ y - deriv ρ R
  have hφ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 φ :=
    ((contMDiff_warpedRadialDeriv n hρ).sub contMDiff_const).of_le (by simp)
  have hY : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% (φ • X)) := hφ.smul_section hX
  have hdiv0 := integral_divergence_eq_zero_of_eq_zero_boundary hY
    fun x hx ↦ warpedRadialDeriv_sub_smul_eq_zero_of_mem_boundary hρ X hx
  have hpt : (fun x ↦ divergence (𝓡∂ (n + 1)) (φ • X) x) =
      fun x ↦ inner ℝ (mgradient (𝓡∂ (n + 1)) (warpedRadialDeriv n hρ) x) (X x) +
        (warpedRadialDeriv n hρ x - deriv ρ R) * divergence (𝓡∂ (n + 1)) X x :=
    funext fun x ↦ divergence_warpedRadialDeriv_sub_smul hρ ((hX x).mdifferentiableAt one_ne_zero)
  have hgradσ : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1
      (T% (mgradient (𝓡∂ (n + 1)) (warpedRadialDeriv n hρ))) :=
    contMDiff_mgradient (n := 1) ((contMDiff_warpedRadialDeriv n hρ).of_le (by simp))
  have hint1 : Integrable
      (fun x ↦ inner ℝ (mgradient (𝓡∂ (n + 1)) (warpedRadialDeriv n hρ) x) (X x))
      (riemannianVolume (𝓡∂ (n + 1)) (WarpedClosedBall n hρ)) :=
    (ContMDiff.inner_bundle (IB := 𝓡∂ (n + 1)) (F := ESp n)
      (E := fun z : WarpedClosedBall n hρ ↦ TangentSpace (𝓡∂ (n + 1)) z)
      (b := id) hgradσ hX).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdivX_cont : Continuous (divergence (𝓡∂ (n + 1)) X) :=
    (contMDiff_divergence (I := 𝓡∂ (n + 1)) (n := 0) (m := 2) (k := 1)
      (by norm_num) (by norm_num) (by simpa using hX)).continuous
  have hint2 : Integrable
      (fun x ↦ (warpedRadialDeriv n hρ x - deriv ρ R) * divergence (𝓡∂ (n + 1)) X x)
      (riemannianVolume (𝓡∂ (n + 1)) (WarpedClosedBall n hρ)) :=
    (hφ.continuous.mul hdivX_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hpt, integral_add hint1 hint2] at hdiv0
  linarith

end ConformalWeightAndDivergence

/-! ### Section 3: Distance-to-Boundary GHW Weight `w̃(x) = (R - r(x)) - (R - r(x))² / 2` -/

section GHWWeight

/-- Distance-to-boundary GHW weight `w̃(x) = (R - r(x)) - (R - r(x)) ^ 2 / 2` on
`WarpedClosedBall n hρ`. -/
def warpedGHWWeight (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ} (hρ : IsSmoothWarpedBallProfile R ρ)
    (x : WarpedClosedBall n hρ) : ℝ :=
  (R - warpedClosedBallRadius n hρ x) - (R - warpedClosedBallRadius n hρ x) ^ 2 / 2

/-- Definitional unfolding of `warpedGHWWeight n hρ x`. -/
theorem warpedGHWWeight_def (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    warpedGHWWeight n hρ x =
      (R - warpedClosedBallRadius n hρ x) - (R - warpedClosedBallRadius n hρ x) ^ 2 / 2 := by
  rw [warpedGHWWeight]

/-- Boundary vanishing `warpedGHWWeight n hρ x = 0` for `x ∈ ∂M`. -/
@[simp]
theorem warpedGHWWeight_of_mem_boundary {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) :
    warpedGHWWeight n hρ x = 0 := by
  rw [warpedGHWWeight_def, (warpedClosedBallRadius_eq_iff_mem_boundary hρ x).mpr hx]
  ring

/-- Away from the origin, `warpedGHWWeight n hρ` is `C^∞` at `x`. -/
theorem contMDiffAt_warpedGHWWeight_of_ne_zero {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    (hx0 : warpedClosedBallVal n hρ x ≠ 0) :
    ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (warpedGHWWeight n hρ) x := by
  have hg : ContDiff ℝ ∞ (fun r : ℝ ↦ (R - r) - (R - r) ^ 2 / 2) :=
    (contDiff_const.sub contDiff_id).sub (((contDiff_const.sub contDiff_id).pow 2).div_const 2)
  exact hg.contMDiff.contMDiffAt.comp x (contMDiffAt_warpedClosedBallRadius_of_ne_zero hρ hx0)

private lemma ghwProfile_deriv (R : ℝ) :
    let g : ℝ → ℝ := fun r ↦ (R - r) - (R - r) ^ 2 / 2
    ContDiff ℝ 2 g ∧ (∀ r, deriv g r = -(1 + r - R)) ∧ (∀ r, deriv (deriv g) r = -1) := by
  intro g
  have hg_cd : ContDiff ℝ 2 g :=
    (contDiff_const.sub contDiff_id).sub
      (((contDiff_const.sub contDiff_id).pow 2).div_const 2)
  have hgd : ∀ r, deriv g r = -(1 + r - R) := fun r ↦ by
    have h1 : HasDerivAt (fun t ↦ R - t) (0 - 1) r :=
      (hasDerivAt_const r R).sub (hasDerivAt_id r)
    have h2 : HasDerivAt g ((0 - 1) - ((2 : ℕ) * (R - r) ^ (2 - 1) * (0 - 1)) / 2) r :=
      h1.sub ((h1.pow 2).div_const 2)
    rw [h2.deriv]; norm_num; ring
  have hd1 : deriv g = fun r ↦ -(1 + r - R) := funext hgd
  refine ⟨hg_cd, hgd, fun r ↦ ?_⟩
  rw [hd1]
  have hd2 : HasDerivAt (fun t : ℝ ↦ -(1 + t - R)) (-(0 + 1 - 0)) r :=
    (((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_id r)).sub
      (hasDerivAt_const r R)).neg
  rw [hd2.deriv]; ring

/-- On `∂(WarpedClosedBall n hρ)`, `mgradient (warpedGHWWeight n hρ) x = -unitOutwardNormal hx`. -/
theorem mgradient_warpedGHWWeight_boundary {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) :
    mgradient (𝓡∂ (n + 1)) (warpedGHWWeight n hρ) x = -unitOutwardNormal hx := by
  have hx0 : warpedClosedBallVal n hρ x ≠ 0 := by
    intro h0
    have := (mem_boundary_warpedClosedBall_iff hρ x).mp hx
    rw [h0, norm_zero] at this; norm_num at this
  obtain ⟨hg_cd, hgd1, _⟩ := ghwProfile_deriv R
  rw [mgradient_radial_warpedClosedBall_of_ne_zero hρ (hg_cd.differentiable two_ne_zero) hx0
      ((contMDiffAt_warpedGHWWeight_of_ne_zero hρ hx0).mdifferentiableAt (by simp))
      (fun y _ ↦ warpedGHWWeight_def n hρ y),
    hgd1, (warpedClosedBallRadius_eq_iff_mem_boundary hρ x).mpr hx,
    warpedClosedBallRadialUnit_eq_unitOutwardNormal hρ hx]
  simp

/-- Exact Hessian formula for `warpedGHWWeight` away from the origin. -/
theorem hessian_warpedGHWWeight_of_ne_zero {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    (hx0 : warpedClosedBallVal n hρ x ≠ 0) (X Y : TangentSpace (𝓡∂ (n + 1)) x) :
    hessian (𝓡∂ (n + 1)) (warpedGHWWeight n hρ) x X Y =
      -inner ℝ X (warpedClosedBallRadialUnit n hρ x) *
          inner ℝ Y (warpedClosedBallRadialUnit n hρ x) -
        (deriv ρ (warpedClosedBallRadius n hρ x) / ρ (warpedClosedBallRadius n hρ x)) *
          (1 + warpedClosedBallRadius n hρ x - R) *
          (inner ℝ X Y -
            inner ℝ X (warpedClosedBallRadialUnit n hρ x) *
              inner ℝ Y (warpedClosedBallRadialUnit n hρ x)) := by
  obtain ⟨hg_cd, hgd1, hgd2⟩ := ghwProfile_deriv R
  rw [hessian_radial_warpedClosedBall_of_ne_zero hρ hg_cd hx0
    ((contMDiffAt_warpedGHWWeight_of_ne_zero hρ hx0).of_le (by simp))
    (fun y _ ↦ warpedGHWWeight_def n hρ y) X Y, hgd2, hgd1]
  ring

/-- **GHW strict-concavity Hessian bound** on `WarpedClosedBall n hρ \ {0}`: under `ρ'' ≤ 0` on
`(0, R]` and `1 ≤ ρ'(R) / ρ(R)`, `hessian w̃ x X X ≤ -‖X‖²` for all `x ≠ 0` and `X ∈ T_x M`. -/
theorem hessian_warpedGHWWeight_le_neg_norm_sq {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ)
    (hconc : ∀ r ∈ Ioc 0 R, deriv (deriv ρ) r ≤ 0) (hbdry : 1 ≤ deriv ρ R / ρ R)
    {x : WarpedClosedBall n hρ} (hx0 : warpedClosedBallVal n hρ x ≠ 0)
    (X : TangentSpace (𝓡∂ (n + 1)) x) :
    hessian (𝓡∂ (n + 1)) (warpedGHWWeight n hρ) x X X ≤ -‖X‖ ^ 2 := by
  rw [hessian_warpedGHWWeight_of_ne_zero hρ hx0 X X, real_inner_self_eq_norm_sq]
  let r := warpedClosedBallRadius n hρ x
  have hr_mem : r ∈ Ioc 0 R :=
    ⟨warpedClosedBallRadius_pos_of_ne_zero hx0, warpedClosedBallRadius_le hρ x⟩
  have hden : 0 < 1 + r - R := by linarith [hr_mem.1, hρ.radius_le_one hconc hbdry]
  have hriccati := hρ.deriv_div_rho_ge_inv_sub hconc hbdry hr_mem
  have hprod : 1 ≤ (deriv ρ r / ρ r) * (1 + r - R) := by
    have hm := mul_le_mul_of_nonneg_right hriccati hden.le
    rwa [one_div_mul_cancel hden.ne'] at hm
  have hcs : inner ℝ X (warpedClosedBallRadialUnit n hρ x) ^ 2 ≤ ‖X‖ ^ 2 := by
    have h := real_inner_mul_inner_self_le X (warpedClosedBallRadialUnit n hρ x)
    rw [← sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      norm_warpedClosedBallRadialUnit hρ hx0, one_pow, mul_one] at h
    exact h
  nlinarith [mul_le_mul_of_nonneg_right hprod (sub_nonneg.mpr hcs)]

end GHWWeight

end TauCeti.Manifold

end
