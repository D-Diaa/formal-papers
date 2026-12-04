/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BoundaryMetric

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.Boundary.Derivative
import TauCeti.Geometry.Manifold.Boundary.Model
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# Pointwise Boundary Regularity for Riemannian `p`-Laplace Functions

This module establishes pointwise boundary regularity properties for functions on smooth Riemannian
manifolds with boundary modeled on `EuclideanHalfSpace (n + 1)`:

1. **Homogeneous Neumann boundary condition from even reflection**
   (`PaperLib.Analysis.NonlinearPotentialPDE.inner_mgradient_unitOutwardNormal_eq_zero_of_even`):
   if `v` agrees on a straightened half-ball near a boundary point `p₀ ∈ ∂M` with a function `vRef`
   that is differentiable at `0` and even under reflection across `{z 0 = 0}`, then the outward
   normal derivative of `v` at `p₀` vanishes.
2. **Continuity of the classical `p`-Laplace–Beltrami operator at non-critical `C²` points**
   (`PaperLib.Analysis.NonlinearPotentialPDE.continuousAt_pLaplaceBeltrami_of_contMDiffOn_two`):
   if `v` is `C²` on an open neighborhood `U` of `p₀` and `mgradient (𝓡∂ (n + 1)) v p₀ ≠ 0`, then
   `pLaplaceBeltrami (𝓡∂ (n + 1)) p v` is continuous at `p₀`.
3. **Boundary extension of pointwise `p`-Laplace equations**
   (`PaperLib.Analysis.NonlinearPotentialPDE.pLaplaceBeltrami_eq_of_boundary_contMDiffOn_two`):
   if `v` is `C²` on an open neighborhood `U` of `p₀` with `mgradient (𝓡∂ (n + 1)) v p₀ ≠ 0`,
   `f : M → ℝ` is continuous at `p₀`, and `pLaplaceBeltrami (𝓡∂ (n + 1)) p v x = f x` holds at
   every interior non-critical point `x ∈ U`, then the identity extends to `p₀` by continuity along
   interior chart rays.

## Main results

* `PaperLib.Analysis.NonlinearPotentialPDE.inner_mgradient_unitOutwardNormal_eq_zero_of_even`
* `PaperLib.Analysis.NonlinearPotentialPDE.continuousAt_pLaplaceBeltrami_of_contMDiffOn_two`
* `PaperLib.Analysis.NonlinearPotentialPDE.pLaplaceBeltrami_eq_of_boundary_contMDiffOn_two`

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001. DOI: `10.1007/978-3-642-61798-0`.
* G. M. Lieberman, *Boundary regularity for solutions of degenerate elliptic equations*,
  Nonlinear Anal. **12** (1988), 1203–1219. DOI: `10.1016/0362-546x(88)90053-3`.
* P. Lindqvist, *Notes on the Stationary p-Laplace Equation*, Springer, 2019.
  DOI: `10.1007/978-3-030-14501-9`.
* P. Tolksdorf, *Regularity for a more general class of quasilinear elliptic equations*,
  J. Differential Equations **51** (1984), 126–150. DOI: `10.1016/0022-0396(84)90105-0`.
-/

noncomputable section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Manifold

namespace PaperLib.Analysis.NonlinearPotentialPDE

open TauCeti.Manifold

section BoundaryPointwise

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

local instance instContRiem_BoundaryPointwise :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡∂ (n + 1)) (n := ∞) (F := EuclideanSpace ℝ (Fin (n + 1)))
    (V := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)

local instance instManifoldTwo_BoundaryPointwise : IsManifold (𝓡∂ (n + 1)) 2 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldOneAddOne_BoundaryPointwise : IsManifold (𝓡∂ (n + 1)) (1 + 1) M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContMDiffRiemOne_BoundaryPointwise :
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- **Homogeneous Neumann boundary condition from even straightened reflection**: if `v` agrees on
the straightened half-ball with an even `C¹` function `vRef` across `{z 0 = 0}`, then the outward
normal derivative of `v` at `p₀ ∈ ∂M` vanishes. -/
public theorem inner_mgradient_unitOutwardNormal_eq_zero_of_even {p₀ : M}
    (hp₀ : p₀ ∈ (𝓡∂ (n + 1)).boundary M)
    {H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))}
    {R : ℝ} (hR : 0 < R)
    (hH_src : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ⊆ H.source)
    (hH_0 : H 0 = extChartAt (𝓡∂ (n + 1)) p₀ p₀)
    (hH_zero : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, (H z) 0 = z 0)
    (hHsymm_cd : ContDiffOn ℝ 1 H.symm (H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R))
    (heig0 : fderiv ℝ H.symm (H 0) (chartMetricOp (n := n) (M := M) p₀ (H 0)
        (EuclideanSpace.single 0 1)) =
      ⟪chartMetricOp (n := n) (M := M) p₀ (H 0) (EuclideanSpace.single 0 1),
        EuclideanSpace.single 0 1⟫_ℝ • EuclideanSpace.single 0 1)
    {v : M → ℝ} {vRef : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hvRef_diff : DifferentiableAt ℝ vRef 0)
    (hvRef_even : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      vRef (reflectHalfSpaceCLM z) = vRef z)
    (hv_eq : ∀ z ∈ {z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0} ∩
        ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      v ((extChartAt (𝓡∂ (n + 1)) p₀).symm (H z)) = vRef z) :
    inner ℝ (mgradient (𝓡∂ (n + 1)) v p₀) (unitOutwardNormal hp₀) = 0 := by
  let φ := extChartAt (𝓡∂ (n + 1)) p₀
  let T := trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) p₀
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) 1
  have hRe₀ : reflectHalfSpaceCLM e₀ = -e₀ := by
    ext j; by_cases hj : j = 0 <;> simp [e₀, hj]
  have hdf_e₀ : fderiv ℝ vRef 0 e₀ = 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ vRef (t • e₀)) (fderiv ℝ vRef 0 e₀) 0 := by
      have hf : HasFDerivAt vRef (fderiv ℝ vRef 0) ((0 : ℝ) • e₀) := by
        rw [zero_smul]; exact hvRef_diff.hasFDerivAt
      have hd := hf.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).smul_const e₀)
      rw [one_smul] at hd
      exact hd
    have h2 : HasDerivAt (fun t : ℝ ↦ vRef ((-t) • e₀)) (-(fderiv ℝ vRef 0 e₀)) 0 := by
      have hf : HasFDerivAt vRef (fderiv ℝ vRef 0) ((-(0 : ℝ)) • e₀) := by
        rw [neg_zero, zero_smul]; exact hvRef_diff.hasFDerivAt
      have hd := hf.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).neg.smul_const e₀)
      rw [neg_smul, one_smul, map_neg] at hd
      exact hd
    have hev : (fun t : ℝ ↦ vRef ((-t) • e₀)) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ vRef (t • e₀) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with t ht
      have hnorm_te : ‖t • e₀‖ < R := by
        rw [norm_smul, Real.norm_eq_abs, show ‖e₀‖ = 1 by simp [e₀], mul_one]
        exact mem_ball_zero_iff.mp ht
      have hR_te : reflectHalfSpaceCLM (t • e₀) = (-t) • e₀ := by
        rw [map_smul, hRe₀, smul_neg, neg_smul]
      rw [← hR_te]; exact hvRef_even (t • e₀) (mem_ball_zero_iff.mpr hnorm_te)
    have heq := (h2.congr_of_eventuallyEq hev.symm).unique h1
    linarith
  let w₀ : TangentSpace (𝓡∂ (n + 1)) p₀ :=
    -(T.symmL ℝ p₀ (chartMetricOp (n := n) (M := M) p₀ (φ p₀) e₀))
  have hp₀_src : p₀ ∈ φ.source := mem_extChartAt_source p₀
  have hp₀_base : p₀ ∈ T.baseSet := by
    simpa only [T, φ, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := 𝓡∂ (n + 1))]
      using hp₀_src
  have hw₀_inner : ∀ u : TangentSpace (𝓡∂ (n + 1)) p₀,
      inner ℝ w₀ u = -((fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z) u) 0 := fun u ↦ by
    have hG_eq : chartMetricOp (n := n) (M := M) p₀ (φ p₀)
        (chartCovec (n := n) (M := M) p₀ p₀ u) =
        (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z) u := by
      have hsym := symmL_chartMetricOp_chartCovec p₀ hp₀_src u
      have happ := congrArg (T.continuousLinearMapAt ℝ p₀) hsym
      rw [T.continuousLinearMapAt_symmL hp₀_base] at happ
      have htriv := congrArg (fun L : TangentSpace (𝓡∂ (n + 1)) p₀ →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)) ↦ L u)
        (TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡∂ (n + 1)) (x := p₀)
          (mem_chart_source (EuclideanHalfSpace (n + 1)) p₀))
      rw [happ, htriv, mfderiv_extChartAt_self]
      rfl
    dsimp only [w₀]
    rw [inner_neg_left, real_inner_comm, ← inner_chartCovec_eq]
    have hsym : ⟪chartCovec (n := n) (M := M) p₀ p₀ u,
        chartMetricOp (n := n) (M := M) p₀ (φ p₀) e₀⟫_ℝ =
        ⟪chartMetricOp (n := n) (M := M) p₀ (φ p₀) (chartCovec (n := n) (M := M) p₀ p₀ u),
          e₀⟫_ℝ :=
      (chartMetricOp_isSymmetric (n := n) (M := M) p₀ (φ p₀) _ _).symm
    rw [hsym, hG_eq]
    let uE : EuclideanSpace ℝ (Fin (n + 1)) := u
    have h1 : ⟪uE, e₀⟫_ℝ = uE 0 := by simp [e₀, EuclideanSpace.inner_single_right]
    change -(⟪uE, e₀⟫_ℝ) = -(uE 0)
    rw [h1]
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    let e0t : TangentSpace (𝓡∂ (n + 1)) p₀ := e₀
    have h := hw₀_inner e0t
    rw [h0, inner_zero_left] at h
    have he0 : ((fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z) e0t) 0 = 1 := by simp [e0t, e₀]
    linarith
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  let ν₀ : TangentSpace (𝓡∂ (n + 1)) p₀ := ‖w₀‖⁻¹ • w₀
  have hν₀_eq : ν₀ = unitOutwardNormal hp₀ := by
    refine eq_unitOutwardNormal_of_isUnitOutwardNormal hp₀
      ((isUnitOutwardNormal_iff hp₀ ν₀).mpr ⟨?_, ?_, ?_⟩)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw₀_pos),
        inv_mul_cancel₀ hw₀_pos.ne']
    · have hw_out : TauCeti.IsOutwardPointing p₀ w₀ := by
        rw [TauCeti.isOutwardPointing_iff]
        refine ⟨hp₀, ?_⟩
        change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ p₀)
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) φ p₀ w₀)) 0 < 0
        rw [mfderiv_extChartAt_self]
        have hsq : -((fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z) w₀) 0 = ‖w₀‖ ^ 2 := by
          rw [← hw₀_inner w₀, real_inner_self_eq_norm_sq]
        have hpos2 : 0 < ‖w₀‖ ^ 2 := sq_pos_of_pos hw₀_pos
        change ((fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z) w₀) 0 < 0
        linarith
      exact hw_out.smul_pos (inv_pos.mpr hw₀_pos)
    · intro u
      rw [real_inner_smul_left, hw₀_inner]
      have hmf := DFunLike.congr_fun
        (TauCeti.mfderiv_subtypeVal_boundary (M := M) (⟨p₀, hp₀⟩ : (𝓡∂ (n + 1)).boundary M)) u
      change ‖w₀‖⁻¹ * -((fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z) _) 0 = 0
      rw [hmf]
      let uE : EuclideanSpace ℝ (Fin n) := u
      change ‖w₀‖⁻¹ * -(TauCeti.euclideanHalfSpaceBoundaryParam n uE 0) = 0
      rw [TauCeti.euclideanHalfSpaceBoundaryParam_apply_zero, neg_zero, mul_zero]
  have hH_open_R : IsOpen (H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R) :=
    H.isOpen_image_of_subset_source isOpen_ball hH_src
  have hU_nhds : φ.source ∩ φ ⁻¹' (H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R) ∈ 𝓝 p₀ :=
    (isOpen_extChartAt_preimage' p₀ hH_open_R).mem_nhds
      ⟨hp₀_src, ⟨0, mem_ball_self hR, hH_0⟩⟩
  have hv_ev : v =ᶠ[𝓝 p₀] (vRef ∘ H.symm) ∘ φ := by
    filter_upwards [hU_nhds] with x hx
    obtain ⟨z, hzB, hzEq⟩ := hx.2
    have hx0 : 0 ≤ (φ x) 0 := by
      have hmem : φ x ∈ range (𝓡∂ (n + 1)) := extChartAt_target_subset_range p₀ (φ.map_source hx.1)
      rwa [range_modelWithCornersEuclideanHalfSpace (n + 1)] at hmem
    have hz0 : 0 ≤ z 0 := by rw [← hH_zero z hzB, hzEq]; exact hx0
    have hHz_eq : φ.symm (H z) = x := by rw [hzEq, φ.left_inv hx.1]
    have hHsymm_eq : H.symm (φ x) = z := by rw [← hzEq, H.left_inv (hH_src hzB)]
    change v x = vRef (H.symm (φ x))
    rw [hHsymm_eq, ← hHz_eq]
    exact hv_eq z ⟨hz0, hzB⟩
  have hHsymm_d0 : DifferentiableAt ℝ H.symm (H 0) :=
    (hHsymm_cd.differentiableOn one_ne_zero (H 0) ⟨0, mem_ball_self hR, rfl⟩).differentiableAt
      (hH_open_R.mem_nhds ⟨0, mem_ball_self hR, rfl⟩)
  have hcomp_fd : HasFDerivAt (vRef ∘ H.symm)
      ((fderiv ℝ vRef 0).comp (fderiv ℝ H.symm (H 0))) (φ p₀) := by
    rw [← hH_0]
    have h1 : HasFDerivAt vRef (fderiv ℝ vRef 0) (H.symm (H 0)) := by
      rw [H.left_inv (hH_src (mem_ball_self hR))]; exact hvRef_diff.hasFDerivAt
    exact h1.comp (H 0) hHsymm_d0.hasFDerivAt
  have hcov := chartCovec_mgradient_eq_gradient p₀ hp₀_src hcomp_fd.differentiableAt hv_ev
  rw [← hν₀_eq]
  dsimp only [ν₀, w₀]
  rw [real_inner_smul_right, inner_neg_right, ← inner_chartCovec_eq, hcov]
  have hgr_eq : ⟪∇ (vRef ∘ H.symm) (φ p₀), chartMetricOp (n := n) (M := M) p₀ (φ p₀) e₀⟫_ℝ =
      fderiv ℝ (vRef ∘ H.symm) (φ p₀) (chartMetricOp (n := n) (M := M) p₀ (φ p₀) e₀) := by
    have h1 := (hasGradientAt_iff_hasFDerivAt.mp hcomp_fd.differentiableAt.hasGradientAt).fderiv
    rw [h1, InnerProductSpace.toDual_apply_apply]
  rw [hgr_eq, hcomp_fd.fderiv, ContinuousLinearMap.comp_apply, ← hH_0, heig0, map_smul,
    smul_eq_mul, hdf_e₀, mul_zero, neg_zero, mul_zero]

private lemma continuousAt_norm_mgradient_of_contMDiffOn_two {p₀ : M} {U : Set M}
    (hU : IsOpen U) (hp₀U : p₀ ∈ U) {v : M → ℝ}
    (hv : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v U) :
    ContinuousAt (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) v x‖) p₀ := by
  have hg_cd1 : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) x (mgradient (𝓡∂ (n + 1)) v x))
      p₀ :=
    contMDiffAt_mgradient (I := 𝓡∂ (n + 1)) (n := 1)
      (by simpa only [one_add_one_eq_two] using hv.contMDiffAt (hU.mem_nhds hp₀U))
  have hg_cd0 : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 0
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) x (mgradient (𝓡∂ (n + 1)) v x))
      p₀ :=
    hg_cd1.of_le (by simp)
  have hsq := (ContMDiffAt.inner_bundle (IB := 𝓡∂ (n + 1)) (n := 0)
    (F := EuclideanSpace ℝ (Fin (n + 1)))
    (E := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) hg_cd0 hg_cd0).continuousAt
  refine (Real.continuous_sqrt.continuousAt.comp hsq).congr (Eventually.of_forall fun x ↦ ?_)
  change Real.sqrt (inner ℝ (mgradient (𝓡∂ (n + 1)) v x) (mgradient (𝓡∂ (n + 1)) v x)) = _
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **Continuity of `pLaplaceBeltrami` at a non-critical `C²` point**: if `v` is `C²` on an open
neighborhood `U` of `p₀` and `mgradient (𝓡∂ (n + 1)) v p₀ ≠ 0`, then
`pLaplaceBeltrami (𝓡∂ (n + 1)) p v` is continuous at `p₀`. -/
public theorem continuousAt_pLaplaceBeltrami_of_contMDiffOn_two {p : ℝ} {p₀ : M}
    {U : Set M} (hU : IsOpen U) (hp₀U : p₀ ∈ U) {v : M → ℝ}
    (hv : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v U) (hg : mgradient (𝓡∂ (n + 1)) v p₀ ≠ 0) :
    ContinuousAt (pLaplaceBeltrami (𝓡∂ (n + 1)) p v) p₀ := by
  have hg_cd1 : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) x (mgradient (𝓡∂ (n + 1)) v x))
      p₀ :=
    contMDiffAt_mgradient (I := 𝓡∂ (n + 1)) (n := 1)
      (by simpa only [one_add_one_eq_two] using hv.contMDiffAt (hU.mem_nhds hp₀U))
  have hg_cd0 : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 0
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) x (mgradient (𝓡∂ (n + 1)) v x))
      p₀ :=
    hg_cd1.of_le (by simp)
  have hnorm_cont : ContinuousAt (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) v x‖) p₀ :=
    continuousAt_norm_mgradient_of_contMDiffOn_two hU hp₀U hv
  have hhess_gg_cont : ContinuousAt
      (fun x ↦ hessian (𝓡∂ (n + 1)) v x (mgradient (𝓡∂ (n + 1)) v x) (mgradient (𝓡∂ (n + 1)) v x))
      p₀ :=
    (contMDiffAt_hessian_pair (I := 𝓡∂ (n + 1)) (J := 𝓡∂ (n + 1)) (n := 0) (m := ∞) (k := ∞)
      (by simp) (by simp) hU (by simpa only [zero_add] using hv) (γ := id) hp₀U hg_cd0
      hg_cd0).continuousAt
  obtain ⟨O, hO_cd, hO_orth⟩ := exists_smooth_orthonormal_frame (n := n) (M := M) p₀
  have hlap_cont : ContinuousAt (laplaceBeltrami (𝓡∂ (n + 1)) v) p₀ := by
    have hhi : ∀ i : Fin (n + 1),
        ContinuousAt (fun x ↦ hessian (𝓡∂ (n + 1)) v x (O i x) (O i x)) p₀ := fun i ↦ by
      have hOi : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 0
          (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) x (O i x)) p₀ :=
        ((hO_cd i).of_le (by simp)).contMDiffAt
          ((isOpen_extChartAt_source p₀).mem_nhds (mem_extChartAt_source p₀))
      exact (contMDiffAt_hessian_pair (I := 𝓡∂ (n + 1)) (J := 𝓡∂ (n + 1)) (n := 0) (m := ∞)
        (k := ∞) (by simp) (by simp) hU (by simpa only [zero_add] using hv) (γ := id) hp₀U
        hOi hOi).continuousAt
    have hsum_cont : ∀ s : Finset (Fin (n + 1)),
        ContinuousAt (fun x ↦ ∑ i ∈ s, hessian (𝓡∂ (n + 1)) v x (O i x) (O i x)) p₀ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using continuousAt_const
      | insert a s ha ih =>
        exact ((hhi a).add ih).congr
          (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply, Finset.sum_insert ha])
    refine (hsum_cont Finset.univ).congr ?_
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡∂ (n + 1)) p₀).mem_nhds
      (mem_extChartAt_source (I := 𝓡∂ (n + 1)) p₀)] with x hx
    have hOn : Orthonormal ℝ (fun i : Fin (n + 1) ↦ O i x) := orthonormal_iff_ite.mpr (hO_orth x hx)
    have hcard : Fintype.card (Fin (n + 1)) = Module.finrank ℝ (TangentSpace (𝓡∂ (n + 1)) x) := by
      rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
    let b0 := basisOfOrthonormalOfCardEqFinrank hOn hcard
    have hb0 : ⇑b0 = fun i ↦ O i x := coe_basisOfOrthonormalOfCardEqFinrank hOn hcard
    let b : OrthonormalBasis (Fin (n + 1)) ℝ (TangentSpace (𝓡∂ (n + 1)) x) :=
      b0.toOrthonormalBasis (by rwa [hb0])
    rw [laplaceBeltrami_eq_sum_hessian (𝓡∂ (n + 1)) v x b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : b i = O i x := by
      change b.toBasis i = O i x
      rw [Module.Basis.toBasis_toOrthonormalBasis, hb0]
    rw [hbi]
  have hgn_ne : ‖mgradient (𝓡∂ (n + 1)) v p₀‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  refine ((hnorm_cont.rpow_const (p := p - 2) (Or.inl hgn_ne)).mul
    (hlap_cont.add ((continuousAt_const (y := p - 2)).mul
      (hhess_gg_cont.div (hnorm_cont.pow 2) (pow_ne_zero 2 hgn_ne))))).congr
    (Eventually.of_forall fun x ↦ (pLaplaceBeltrami_def (𝓡∂ (n + 1)) p v x).symm)

/-- **Boundary extension of pointwise `p`-Laplace equations**: if `v` is `C²` on an open
neighborhood `U` of `p₀` with `mgradient (𝓡∂ (n + 1)) v p₀ ≠ 0`, `f : M → ℝ` is continuous at
`p₀`, and `pLaplaceBeltrami (𝓡∂ (n + 1)) p v x = f x` holds at every interior non-critical point
`x ∈ U`, then `pLaplaceBeltrami (𝓡∂ (n + 1)) p v p₀ = f p₀`. -/
public theorem pLaplaceBeltrami_eq_of_boundary_contMDiffOn_two {p : ℝ} {p₀ : M}
    {U : Set M} (hU : IsOpen U) (hp₀U : p₀ ∈ U) {v : M → ℝ} {f : M → ℝ}
    (hv : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v U) (hg : mgradient (𝓡∂ (n + 1)) v p₀ ≠ 0)
    (hf : ContinuousAt f p₀)
    (hint_eq : ∀ x ∈ U, x ∉ (𝓡∂ (n + 1)).boundary M → mgradient (𝓡∂ (n + 1)) v x ≠ 0 →
      pLaplaceBeltrami (𝓡∂ (n + 1)) p v x = f x) :
    pLaplaceBeltrami (𝓡∂ (n + 1)) p v p₀ = f p₀ := by
  let φ := extChartAt (𝓡∂ (n + 1)) p₀
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) 1
  have hnorm_cont : ContinuousAt (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) v x‖) p₀ :=
    continuousAt_norm_mgradient_of_contMDiffOn_two hU hp₀U hv
  have hpL_cont : ContinuousAt (pLaplaceBeltrami (𝓡∂ (n + 1)) p v) p₀ :=
    continuousAt_pLaplaceBeltrami_of_contMDiffOn_two hU hp₀U hv hg
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := exists_halfBall_subset_extChartAt_target (n := n) (M := M) p₀
  let yk : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦ φ p₀ + (r₀ / (2 * ((k : ℝ) + 1))) • e₀
  let xk : ℕ → M := fun k ↦ φ.symm (yk k)
  have hyk_tgt : ∀ k, yk k ∈ φ.target := fun k ↦ by
    have ht_pos : 0 < r₀ / (2 * ((k : ℝ) + 1)) := by positivity
    have ht_lt : r₀ / (2 * ((k : ℝ) + 1)) < r₀ := by
      rw [div_lt_iff₀ (by positivity)]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    have hp0_0 : 0 ≤ (φ p₀) 0 := by
      have hmem : φ p₀ ∈ range (𝓡∂ (n + 1)) :=
        extChartAt_target_subset_range p₀ (φ.map_source (mem_extChartAt_source p₀))
      rwa [range_modelWithCornersEuclideanHalfSpace (n + 1)] at hmem
    refine hr₀_sub ⟨?_, ?_⟩
    · change 0 ≤ (yk k) 0
      dsimp only [yk]
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, show e₀ 0 = 1 by simp [e₀], mul_one]
      linarith
    · rw [mem_ball_iff_norm, show yk k - φ p₀ = (r₀ / (2 * ((k : ℝ) + 1))) • e₀ by simp [yk],
        norm_smul, Real.norm_of_nonneg ht_pos.le, show ‖e₀‖ = 1 by simp [e₀], mul_one]
      exact ht_lt
  have hxk_int : ∀ k, xk k ∉ (𝓡∂ (n + 1)).boundary M := fun k ↦ by
    have hxs : xk k ∈ φ.source := φ.map_target (hyk_tgt k)
    rw [← extChartAt_apply_zero_iff_mem_boundary p₀ hxs]
    change (φ (φ.symm (yk k))) 0 ≠ 0
    rw [φ.right_inv (hyk_tgt k)]
    dsimp only [yk]
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, show e₀ 0 = 1 by simp [e₀], mul_one]
    have hp0_0 : 0 ≤ (φ p₀) 0 := by
      have hmem : φ p₀ ∈ range (𝓡∂ (n + 1)) :=
        extChartAt_target_subset_range p₀ (φ.map_source (mem_extChartAt_source p₀))
      rwa [range_modelWithCornersEuclideanHalfSpace (n + 1)] at hmem
    have ht_pos : 0 < r₀ / (2 * ((k : ℝ) + 1)) := by positivity
    linarith
  have hyk_lim : Tendsto yk atTop (𝓝[φ.target] (φ p₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within yk ?_
      (Eventually.of_forall hyk_tgt)
    have ht_lim : Tendsto (fun k : ℕ ↦ r₀ / (2 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (r₀ / 2) * (1 / ((k : ℝ) + 1))) atTop (𝓝 ((r₀ / 2) * 0)) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r₀ / 2)
      rw [mul_zero] at h1
      exact h1.congr fun k ↦ by rw [div_mul_div_comm, mul_one]
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (ht_lim.smul_const e₀)
  have hxk_lim : Tendsto xk atTop (𝓝 p₀) := by
    have hcont : ContinuousWithinAt φ.symm φ.target (φ p₀) :=
      (continuousOn_extChartAt_symm p₀) (φ p₀) (mem_extChartAt_target p₀)
    have h1 := hcont.tendsto.comp hyk_lim
    rwa [φ.left_inv (mem_extChartAt_source p₀)] at h1
  have hgn_pos : 0 < ‖mgradient (𝓡∂ (n + 1)) v p₀‖ := norm_pos_iff.mpr hg
  have hev_eq : ∀ᶠ k in atTop,
      pLaplaceBeltrami (𝓡∂ (n + 1)) p v (xk k) = f (xk k) := by
    filter_upwards [hxk_lim.eventually (hU.mem_nhds hp₀U),
      (hnorm_cont.tendsto.comp hxk_lim).eventually (isOpen_Ioi.mem_nhds hgn_pos)] with k hkU hkn
    exact hint_eq (xk k) hkU (hxk_int k) (norm_pos_iff.mp hkn)
  exact tendsto_nhds_unique (hpL_cont.tendsto.comp hxk_lim)
    ((hf.tendsto.comp hxk_lim).congr' (hev_eq.mono fun _ h ↦ h.symm))

end BoundaryPointwise

end PaperLib.Analysis.NonlinearPotentialPDE
