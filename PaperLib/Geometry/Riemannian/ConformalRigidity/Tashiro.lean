/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ConformalPFunction
public import TauCeti.Geometry.Manifold.Riemannian.Convex
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic

/-!
# Global Tashiro Umbilic Hessian and Closed-Conformal Euclidean Rigidity

Proves Tashiro's global Euclidean rigidity theorem for complete boundaryless smooth Riemannian
manifolds admitting a smooth function with strictly positive constant umbilic Hessian
`Hess v = 2 α g` (`α > 0`), deduces constancy of the Laplace–Beltrami operator and global Euclidean
isometry for closed-conformal-gradient functions (`|∇²v - (Δv / n) g|² = 0`) with vanishing radial
Ricci curvature `Ric(∇v, ∇v) = 0` in dimension `n ≥ 3`, and establishes concrete positive and
sharpness benchmark witnesses.

## Main declarations

* `TauCeti.Manifold.exists_riemannianIsometry_euclideanSpace_of_hessian_eq_smul_inner`:
  **global Tashiro Euclidean rigidity** — on a complete nonempty boundaryless smooth Riemannian
  `n`-manifold (`1 ≤ n`), if `Hess v = 2 α g` with `α > 0`, there exist a critical point `o'`
  (`∇v(o') = 0`) and a global smooth Riemannian isometry `Φ : M ≃ ℝⁿ` with `Φ o' = 0`,
  `dist o' x = ‖Φ x‖`, and `v x = α * dist o' x ^ 2 + v o'`.
* `TauCeti.Manifold.mgradient_laplaceBeltrami_eq_zero_of_isClosedConformalGradient`,
  `laplaceBeltrami_eq_const_of_isClosedConformalGradient_of_ricci_mgradient_eq_zero`,
  `TauCeti.Manifold.exists_riemannianIsometry_euclideanSpace_of_tracelessHessianSqNorm_eq_zero`:
  **closed-conformal + vanishing radial Ricci rigidity** in dimension `n ≥ 3`.
* `TauCeti.Manifold.hessian_norm_sub_sq_add_one_euclideanSpace`,
  `TauCeti.Manifold.hessian_coord_zero_and_mgradient_ne_zero_euclideanSpace`,
  `TauCeti.Manifold.hessian_const_eq_zero_not_isometric_euclideanSpace_sphere`,
  `TauCeti.Manifold.hessian_norm_sq_add_one_not_isometric_openUnitBall`:
  positive Euclidean witness `v(x) = ‖x - x₀‖² + 1` and hypothesis-sharpness counterexamples when
  `α = 0` or metric completeness is omitted on the open unit ball.
-/

public section
noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module
  PaperLib.Geometry.Riemannian Set TopologicalSpace
open scoped ContDiff EuclideanSpace InnerProductSpace Manifold RealInnerProductSpace TauCeti
  Topology

namespace TauCeti.Manifold

/-! ### 1. Global Tashiro Umbilic Hessian Euclidean Rigidity -/

section ModelCast

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private def toModel {x : M} (u : TangentSpace I x) : E := u

private theorem toModel_injective {x : M} :
    Function.Injective (toModel (I := I) (x := x)) := fun _ _ h ↦ h

private theorem toModel_mk_snd {p₁ p₂ : M}
    {u₁ : TangentSpace I p₁} {u₂ : TangentSpace I p₂}
    (h : TotalSpace.mk' E p₁ u₁ = TotalSpace.mk' E p₂ u₂) :
    toModel u₁ = toModel u₂ := by
  cases h; rfl

private theorem heq_of_toModel_eq {p₁ p₂ : M}
    {u₁ : TangentSpace I p₁} {u₂ : TangentSpace I p₂}
    (hp : p₁ = p₂) (hu : toModel u₁ = toModel u₂) : HEq u₁ u₂ := by
  subst hp; exact heq_of_eq hu

end ModelCast

section TashiroRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section PointwiseConnectionHelper

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem leviCivitaConnection_mgradient_eq_smul {v : M → ℝ} {c : ℝ}
    (hH : ∀ (x : M) (X Y : TangentSpace I x), hessian I v x X Y = c * inner ℝ X Y)
    (x : M) (X : TangentSpace I x) :
    leviCivitaConnection I M (mgradient I v) x X = c • X := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  apply ext_inner_right ℝ
  intro Y
  rw [← hessian_def, hH x X Y, real_inner_smul_left]

private theorem curvatureTensor_mgradient_eq_zero_of_hessian_eq_smul_inner [T2Space M]
    {n : ℕ} (hdim : Module.finrank ℝ E = n) (hn : 1 ≤ n)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) {α : ℝ}
    (hH : ∀ (x : M) (X Y : TangentSpace I x), hessian I v x X Y = 2 * α * inner ℝ X Y)
    (x : M) (X Y : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x X Y (mgradient I v x) = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hN_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := by
    rw [hdim]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hΔ : laplaceBeltrami I v = fun _ ↦ (Module.finrank ℝ E : ℝ) * (2 * α) :=
    funext fun y ↦ laplaceBeltrami_eq_finrank_mul_of_hessian_eq_mul_inner (hH y)
  have hw : IsClosedConformalGradient I v := by
    rw [isClosedConformalGradient_def]
    refine ⟨hv, fun y U V ↦ ?_⟩
    rw [hH y U V, hΔ, mul_div_cancel_left₀ (2 * α) hN_ne]
  rw [riemannCurvature_mgradient_of_isClosedConformalGradient hw x X Y, hΔ, mgradient_const]
  simp

private theorem mgradient_add_affine_smul_velocity_eq_zero [I.Boundaryless]
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) {c a b : ℝ}
    (hH : ∀ (x : M) (X Y : TangentSpace I x), hessian I v x X Y = c * inner ℝ X Y)
    (hb : b = -c) {γ : ℝ → M} (hγ : IsGeodesicCurve I γ)
    (h0 : mgradient I v (γ 0) + (a + b * 0) • curveVelocity I γ 0 = 0) (t : ℝ) :
    mgradient I v (γ t) + (a + b * t) • curveVelocity I γ t = 0 := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let cov := leviCivitaConnection I M
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := hγ.contMDiff_infty
  have hGv : CMDiff ∞ (T% (mgradient I v)) := contMDiff_mgradient hv
  let W : ∀ r : ℝ, TangentSpace I (γ r) :=
    fun r ↦ mgradient I v (γ r) + (a + b * r) • curveVelocity I γ r
  have hW_coord (s : ℝ) : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ s)) s := by
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := (hγ_sm s).mdifferentiableAt (by simp)
    have h1 := differentiableAt_sectionCoord γ (fun r ↦ mgradient I v (γ r))
      (((hGv (γ s)).mdifferentiableAt (by simp)).comp s hγ_md)
      (mem_baseSet_trivializationAt E (TangentSpace I) (γ s))
    have h2 := differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := γ)
      (hγ_sm.of_le (by simp)).contMDiffOn isOpen_univ (mem_univ s)
    rw [show sectionCoord ℝ (F := E) γ W (γ s) =
        fun r ↦ sectionCoord ℝ (F := E) γ (fun u ↦ mgradient I v (γ u)) (γ s) r +
          (a + b * r) • sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ s) r from
      funext fun r ↦ by simp [W, sectionCoord_apply, map_add, map_smul]]
    exact h1.add (((differentiableAt_id.const_mul b).const_add a).smul h2)
  have hW_par (s : ℝ) : alongCurve cov γ W s = 0 := by
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := (hγ_sm s).mdifferentiableAt (by simp)
    have hGv_md : MDiffAt (T% (mgradient I v)) (γ s) := (hGv (γ s)).mdifferentiableAt (by simp)
    have hcoord_grad := differentiableAt_sectionCoord γ (fun r ↦ mgradient I v (γ r))
      (hGv_md.comp s hγ_md) (mem_baseSet_trivializationAt E (TangentSpace I) (γ s))
    have hcoord_vel := differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := γ)
      (hγ_sm.of_le (by simp)).contMDiffOn isOpen_univ (mem_univ s)
    have haff_hd : HasDerivAt (fun r : ℝ ↦ a + b * r) b s := by
      simpa using ((hasDerivAt_id s).const_mul b).const_add a
    have hcoord_smul : DifferentiableAt ℝ
        (sectionCoord ℝ (F := E) γ (fun r ↦ (a + b * r) • curveVelocity I γ r) (γ s)) s := by
      rw [sectionCoord_fun_smul]; exact haff_hd.differentiableAt.smul hcoord_vel
    have hpull : alongCurve cov γ (fun r ↦ mgradient I v (γ r)) s =
        cov (mgradient I v) (γ s) (curveVelocity I γ s) := by
      simpa only [alongCurveWithin_univ, curveVelocityWithin_univ] using
        alongCurveWithin_pullback_curveVelocityWithin cov γ (mgradient I v)
          (uniqueDiffOn_univ s (mem_univ s)) hγ_md.mdifferentiableWithinAt hGv_md
    have hacc : alongCurve cov γ (curveVelocity I γ) s = 0 := by
      rw [← acceleration_def]; exact (isGeodesicCurve_iff.mp hγ).2 s
    rw [alongCurve_add cov γ _ _ hcoord_grad hcoord_smul, hpull,
      leviCivitaConnection_mgradient_eq_smul hH (γ s) (curveVelocity I γ s),
      alongCurve_smul cov γ (curveVelocity I γ) (fun r : ℝ ↦ a + b * r)
        haff_hd.differentiableAt hcoord_vel,
      haff_hd.deriv, hacc, smul_zero, add_zero, hb, neg_smul, add_neg_cancel]
  exact (isMetricCompatible_leviCivitaConnection I).eq_of_alongCurve_eq_zero isPreconnected_univ
    (fun s _ ↦ (hγ_sm s).mdifferentiableAt (by simp)) (fun s _ ↦ hW_coord s)
    (fun s _ ↦ by
      rw [show sectionCoord ℝ (F := E) γ (fun _ ↦ 0) (γ s) = fun _ ↦ (0 : E) from
        funext fun _ ↦ by simp [sectionCoord_apply]]
      exact differentiableAt_const 0)
    (fun s _ ↦ hW_par s) (fun s _ ↦ alongCurve_zero cov γ s) (mem_univ 0) (mem_univ t) h0

end PointwiseConnectionHelper

section GeodesicODEHelpers

variable [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private theorem isGeodesicCurve_exp_smul (p : M) (w : TangentSpace I p) :
    IsGeodesicCurve I (fun t : ℝ ↦ riemannianExp I M p (t • w)) := by
  have hexp : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace (I := I) p
  have hJ : geodesicInterval I M p w = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hexp, preimage_univ]
  rw [← isGeodesicCurveOn_univ]
  exact ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) p w).isGeodesicCurveOn.congr
    fun t _ ↦ riemannianExp_smul p w t) |> fun h ↦ by rwa [hJ] at h

private theorem exists_mgradient_eq_zero_of_hessian_eq_smul_inner [Nonempty M]
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) {α : ℝ} (hα : 0 < α)
    (hH : ∀ (x : M) (X Y : TangentSpace I x), hessian I v x X Y = 2 * α * inner ℝ X Y) :
    ∃ o' : M, mgradient I v o' = 0 := by
  obtain ⟨p⟩ := ‹Nonempty M›
  have h2α : 2 * α ≠ 0 := by positivity
  let w₀ : TangentSpace I p := -(2 * α)⁻¹ • mgradient I v p
  let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • w₀)
  have hW0 : mgradient I v (γ 0) + (2 * α + -(2 * α) * 0) • curveVelocity I γ 0 = 0 := by
    apply toModel_injective
    have h1 : toModel (mgradient I v (γ 0)) = toModel (mgradient I v p) :=
      congrArg (fun x ↦ toModel (mgradient I v x)) (by simp [γ] : γ 0 = p)
    have h2 : toModel (curveVelocity I γ 0) = -(2 * α)⁻¹ • toModel (mgradient I v p) :=
      curveVelocity_riemannianExp_smul_zero p w₀
    change toModel (mgradient I v (γ 0)) +
        (2 * α + -(2 * α) * 0) • toModel (curveVelocity I γ 0) = (0 : E)
    rw [h1, h2, mul_zero, add_zero, smul_smul, mul_neg, mul_inv_cancel₀ h2α, neg_one_smul,
      add_neg_cancel]
  have h1 := mgradient_add_affine_smul_velocity_eq_zero hv hH rfl (isGeodesicCurve_exp_smul p w₀)
    hW0 1
  exact ⟨γ 1, by rwa [mul_one, add_neg_cancel, zero_smul, add_zero] at h1⟩

private theorem mgradient_riemannianExp_smul_eq
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) {α : ℝ}
    (hH : ∀ (x : M) (X Y : TangentSpace I x), hessian I v x X Y = 2 * α * inner ℝ X Y)
    {o' : M} (ho' : mgradient I v o' = 0) (w : TangentSpace I o') (t : ℝ) :
    mgradient I v (riemannianExp I M o' (t • w)) =
      (2 * α * t) • curveVelocity I (fun s : ℝ ↦ riemannianExp I M o' (s • w)) t := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M o' (s • w)
  have hW0 : mgradient I v (γ 0) + (0 + -(2 * α) * 0) • curveVelocity I γ 0 = 0 := by
    apply toModel_injective
    have h1 : toModel (mgradient I v (γ 0)) = toModel (mgradient I v o') :=
      congrArg (fun x ↦ toModel (mgradient I v x)) (by simp [γ] : γ 0 = o')
    change toModel (mgradient I v (γ 0)) +
        (0 + -(2 * α) * 0) • toModel (curveVelocity I γ 0) = (0 : E)
    rw [h1, ho', mul_zero, add_zero, zero_smul, add_zero]; rfl
  have hWt := mgradient_add_affine_smul_velocity_eq_zero hv hH rfl (isGeodesicCurve_exp_smul o' w)
    hW0 t
  rwa [zero_add, neg_mul, neg_smul, add_neg_eq_zero] at hWt

private theorem apply_riemannianExp_eq_add_norm_sq
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) {α : ℝ}
    (hH : ∀ (x : M) (X Y : TangentSpace I x), hessian I v x X Y = 2 * α * inner ℝ X Y)
    {o' : M} (ho' : mgradient I v o' = 0) (w : TangentSpace I o') :
    v (riemannianExp I M o' w) = α * ‖w‖ ^ 2 + v o' := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M o' (s • w)
  have hγ : IsGeodesicCurve I γ := isGeodesicCurve_exp_smul o' w
  have hγ_univ : IsGeodesicCurveOn I γ univ := isGeodesicCurveOn_univ.mpr hγ
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := hγ.contMDiff_infty
  have hnorm_vel : ∀ t : ℝ, ‖curveVelocity I γ t‖ = ‖w‖ := fun t ↦ by
    have h1 := hγ_univ.norm_curveVelocityWithin_eq isPreconnected_univ (mem_univ t) (mem_univ 0)
    rw [curveVelocityWithin_univ] at h1
    have hcast : ∀ (q : M) (hq : q = o') (u : TangentSpace I q),
        toModel u = toModel w → ‖u‖ = ‖w‖ := by
      rintro q rfl u hu
      exact congrArg norm (toModel_injective hu)
    exact h1.trans (hcast (γ 0) (by simp [γ]) (curveVelocity I γ 0)
      (curveVelocity_riemannianExp_smul_zero o' w))
  let g : ℝ → ℝ := fun t ↦ v (γ t) - (α * ‖w‖ ^ 2 * t ^ 2 + v o')
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have hvt : MDifferentiableAt I 𝓘(ℝ) v (γ t) := (hv (γ t)).mdifferentiableAt (by simp)
    have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := (hγ_sm t).mdifferentiableAt (by simp)
    have hd1 : HasDerivAt (fun s : ℝ ↦ v (γ s)) (mvfderiv I v (γ t) (curveVelocity I γ t)) t := by
      rw [← hasDerivWithinAt_univ]
      exact hasDerivWithinAt_comp_curve hvt
        (hasMFDerivWithinAt_curveVelocityWithin hγt.mdifferentiableWithinAt |>.congr_mfderiv
          (by rw [curveVelocityWithin_univ]))
    have hval : mvfderiv I v (γ t) (curveVelocity I γ t) = 2 * α * t * ‖w‖ ^ 2 := by
      rw [← inner_mgradient, mgradient_riemannianExp_smul_eq hv hH ho' w t,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm_vel t]
    have hd1' : HasDerivAt (fun s : ℝ ↦ v (γ s)) (2 * α * t * ‖w‖ ^ 2) t := hd1.congr_deriv hval
    have hd2 : HasDerivAt (fun s : ℝ ↦ α * ‖w‖ ^ 2 * s ^ 2 + v o')
        (2 * α * t * ‖w‖ ^ 2) t :=
      (((hasDerivAt_pow 2 t).const_mul (α * ‖w‖ ^ 2)).add_const (v o')).congr_deriv (by ring)
    exact (hd1'.sub hd2).congr_deriv (sub_self _)
  have hg_const : g 1 = g 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
      (fun t ↦ (hg_deriv t).deriv) 1 0
  have hγ0 : γ 0 = o' := by simp [γ]
  have hγ1 : γ 1 = riemannianExp I M o' w := by simp [γ]
  dsimp only [g] at hg_const
  rw [hγ1, hγ0] at hg_const
  linarith

private theorem inner_mfderiv_riemannianExp_eq_of_hessian_eq_smul_inner
    {n : ℕ} (hdim : Module.finrank ℝ E = n) (hn : 1 ≤ n)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) {α : ℝ} (hα : 0 < α)
    (hH : ∀ (x : M) (X Y : TangentSpace I x), hessian I v x X Y = 2 * α * inner ℝ X Y)
    {o' : M} (ho' : mgradient I v o' = 0) (w z₁ z₂ : TangentSpace I o') :
    ⟪mfderiv 𝓘(ℝ, TangentSpace I o') I (riemannianExp I M o') w z₁,
      mfderiv 𝓘(ℝ, TangentSpace I o') I (riemannianExp I M o') w z₂⟫_ℝ = ⟪z₁, z₂⟫_ℝ := by
  have hexp : expDomain I M o' = univ := expDomain_eq_univ_of_completeSpace (I := I) o'
  have hJ_int : geodesicInterval I M o' w = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hexp, preimage_univ]
  let γ : ℝ → M := fun t ↦ riemannianExp I M o' (t • w)
  let J (z : TangentSpace I o') (t : ℝ) : TangentSpace I (γ t) :=
    mfderiv 𝓘(ℝ, TangentSpace I o') I (riemannianExp I M o') (t • w) (t • z)
  let D (z : TangentSpace I o') (t : ℝ) : TangentSpace I (γ t) :=
    alongCurveWithin (leviCivitaConnection I M) γ (J z) univ t
  have hJac (z : TangentSpace I o') : IsJacobiFieldOn I γ (J z) univ := by
    have h0 := isJacobiFieldOn_mfderiv_riemannianExp o' w z
    rwa [hJ_int] at h0
  have hJ0 (z : TangentSpace I o') : J z 0 = 0 := by
    dsimp only [J]
    rw [zero_smul ℝ z]
    exact (mfderiv 𝓘(ℝ, TangentSpace I o') I (riemannianExp I M o') ((0 : ℝ) • w)).map_zero
  have hD_par (z : TangentSpace I o') (t : ℝ) :
      alongCurveWithin (leviCivitaConnection I M) γ (D z) univ t = 0 := by
    rw [(hJac z).alongCurveWithin_alongCurveWithin_eq (mem_univ t), curveVelocityWithin_univ]
    rcases eq_or_ne t 0 with rfl | ht
    · rw [hJ0 z, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, neg_zero]
    · have h2αt : 2 * α * t ≠ 0 := mul_ne_zero (by positivity) ht
      have hvel : curveVelocity I γ t = (2 * α * t)⁻¹ • mgradient I v (γ t) := by
        rw [mgradient_riemannianExp_smul_eq hv hH ho' w t, inv_smul_smul₀ h2αt]
      rw [hvel, map_smul,
        curvatureTensor_mgradient_eq_zero_of_hessian_eq_smul_inner hdim hn hv hH (γ t),
        smul_zero, neg_zero]
  have hD0 (z : TangentSpace I o') : (D z 0 : TangentSpace I (γ 0)) = z := by
    have h0 := alongCurveWithin_mfderiv_riemannianExp_zero o' w z
    rwa [hJ_int] at h0
  have hJ_eq_D (z : TangentSpace I o') : J z 1 = D z 1 := by
    let W : ∀ t : ℝ, TangentSpace I (γ t) := fun t ↦ J z t - t • D z t
    have hid_diff (t : ℝ) : DifferentiableWithinAt ℝ id univ t := differentiableWithinAt_id
    have hsmul_coord (t : ℝ) : DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := E) γ (fun r ↦ id r • D z r) (γ t)) univ t := by
      rw [sectionCoord_fun_smul]
      exact (hid_diff t).smul
        ((hJac z).differentiableWithinAt_sectionCoord_alongCurveWithin (mem_univ t))
    have hW_coord (t : ℝ) :
        DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) univ t := by
      rw [show sectionCoord ℝ (F := E) γ W (γ t) =
          fun r ↦ sectionCoord ℝ (F := E) γ (J z) (γ t) r -
            sectionCoord ℝ (F := E) γ (fun s ↦ id s • D z s) (γ t) r from
        funext fun r ↦ by simp [W, sectionCoord_apply, map_sub]]
      exact ((hJac z).differentiableWithinAt_sectionCoord (mem_univ t)).sub (hsmul_coord t)
    have hW_par (t : ℝ) : alongCurveWithin (leviCivitaConnection I M) γ W univ t = 0 := by
      rw [show W = fun r ↦ J z r - id r • D z r from rfl,
        alongCurveWithin_sub _ γ (J z) (fun r ↦ id r • D z r) univ
          ((hJac z).differentiableWithinAt_sectionCoord (mem_univ t)) (hsmul_coord t),
        alongCurveWithin_smul _ γ (D z) id univ (hid_diff t)
          ((hJac z).differentiableWithinAt_sectionCoord_alongCurveWithin (mem_univ t)),
        (hasDerivWithinAt_id t univ).derivWithin (uniqueDiffOn_univ t (mem_univ t)),
        hD_par z t, smul_zero, add_zero, one_smul]
      exact sub_self (D z t)
    have hW0 : W 0 = 0 := by
      dsimp only [W]
      rw [hJ0 z, zero_smul, sub_zero]
    have hW1 : W 1 = 0 :=
      (isMetricCompatible_leviCivitaConnection I).eq_of_alongCurveWithin_eq_zero
        isPreconnected_univ (hJac z).isGeodesicCurveOn.mdifferentiableOn
        (fun t _ ↦ hW_coord t)
        (fun t _ ↦ by
          rw [show sectionCoord ℝ (F := E) γ (fun _ ↦ 0) (γ t) = fun _ ↦ (0 : E) from
            funext fun _ ↦ by simp [sectionCoord_apply]]
          exact differentiableWithinAt_const 0)
        (fun t _ ↦ hW_par t)
        (fun t _ ↦ alongCurveWithin_zero (leviCivitaConnection I M) γ univ t)
        (mem_univ 0) (mem_univ 1) hW0
    dsimp only [W] at hW1
    rwa [one_smul, sub_eq_zero] at hW1
  have hinner : ⟪D z₁ 1, D z₂ 1⟫_ℝ = ⟪D z₁ 0, D z₂ 0⟫_ℝ :=
    (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
      isPreconnected_univ (hJac z₁).isGeodesicCurveOn.mdifferentiableOn
      (fun t _ ↦ (hJac z₁).differentiableWithinAt_sectionCoord_alongCurveWithin (mem_univ t))
      (fun t _ ↦ (hJac z₂).differentiableWithinAt_sectionCoord_alongCurveWithin (mem_univ t))
      (fun t _ ↦ hD_par z₁ t) (fun t _ ↦ hD_par z₂ t) (mem_univ 1) (mem_univ 0)
  have hcast_in : ∀ (p q : M) (hpq : p = q) (u₁ u₂ : TangentSpace I p)
      (v₁ v₂ : TangentSpace I q),
      toModel u₁ = toModel v₁ → toModel u₂ = toModel v₂ → ⟪u₁, u₂⟫_ℝ = ⟪v₁, v₂⟫_ℝ := by
    rintro p _ rfl u₁ u₂ v₁ v₂ h₁ h₂
    rw [toModel_injective h₁, toModel_injective h₂]
  have hlhs : ⟪D z₁ 1, D z₂ 1⟫_ℝ =
      ⟪mfderiv 𝓘(ℝ, TangentSpace I o') I (riemannianExp I M o') w z₁,
        mfderiv 𝓘(ℝ, TangentSpace I o') I (riemannianExp I M o') w z₂⟫_ℝ := by
    rw [← hJ_eq_D z₁, ← hJ_eq_D z₂]
    refine hcast_in (γ 1) (riemannianExp I M o' w) (by simp [γ]) (J z₁ 1) (J z₂ 1) _ _ ?_ ?_
    · dsimp only [J]; rw [one_smul, one_smul]; rfl
    · dsimp only [J]; rw [one_smul, one_smul]; rfl
  have hrhs : ⟪D z₁ 0, D z₂ 0⟫_ℝ = ⟪z₁, z₂⟫_ℝ :=
    hcast_in (γ 0) o' (by simp [γ]) (D z₁ 0) (D z₂ 0) z₁ z₂ (hD0 z₁) (hD0 z₂)
  exact hlhs.symm.trans (hinner.trans hrhs)

private theorem injective_riemannianExp_of_hessian_eq_smul_inner
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) {α : ℝ} (hα : 0 < α)
    (hH : ∀ (x : M) (X Y : TangentSpace I x), hessian I v x X Y = 2 * α * inner ℝ X Y)
    {o' : M} (ho' : mgradient I v o' = 0) :
    Function.Injective (riemannianExp I M o') := by
  intro w₁ w₂ hw_eq
  have h2α : 2 * α ≠ 0 := by positivity
  let γ₁ : ℝ → M := fun t ↦ riemannianExp I M o' (t • w₁)
  let γ₂ : ℝ → M := fun t ↦ riemannianExp I M o' (t • w₂)
  have hγ₁ : IsGeodesicCurve I γ₁ := isGeodesicCurve_exp_smul o' w₁
  have hγ₂ : IsGeodesicCurve I γ₂ := isGeodesicCurve_exp_smul o' w₂
  let φ : ℝ → ℝ := fun s ↦ (-1 : ℝ) * s + 1
  have hφ_hd (s : ℝ) : HasDerivAt φ (-1) s :=
    ((hasDerivAt_const_mul (-1 : ℝ)).add_const 1)
  let σ₁ : ℝ → M := γ₁ ∘ φ
  let σ₂ : ℝ → M := γ₂ ∘ φ
  have hσ₁ : IsGeodesicCurveOn I σ₁ univ :=
    isGeodesicCurveOn_univ.mpr (hγ₁.comp_affine (-1) 1)
  have hσ₂ : IsGeodesicCurveOn I σ₂ univ :=
    isGeodesicCurveOn_univ.mpr (hγ₂.comp_affine (-1) 1)
  have hvel_init (w : TangentSpace I o') :
      TotalSpace.mk' E (((fun t ↦ riemannianExp I M o' (t • w)) ∘ φ) 0)
        (curveVelocity I ((fun t ↦ riemannianExp I M o' (t • w)) ∘ φ) 0) =
      TotalSpace.mk' E (riemannianExp I M o' w)
        (-(2 * α)⁻¹ • mgradient I v (riemannianExp I M o' w)) := by
    let γw : ℝ → M := fun t ↦ riemannianExp I M o' (t • w)
    have hγw_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γw (φ 0) :=
      ((isGeodesicCurve_exp_smul o' w).contMDiff_infty (φ 0)).mdifferentiableAt (by simp)
    have hcomp_v := curveVelocity_comp (hφ_hd 0) hγw_md
    have hφ0 : φ 0 = 1 := by simp [φ]
    have hγw1 : γw 1 = riemannianExp I M o' w := by simp [γw]
    have hvel1 : curveVelocity I γw 1 = (2 * α)⁻¹ • mgradient I v (γw 1) := by
      rw [mgradient_riemannianExp_smul_eq hv hH ho' w 1, mul_one, inv_smul_smul₀ h2α]
    have hbase : (γw ∘ φ) 0 = riemannianExp I M o' w := by simp [γw, φ]
    refine TotalSpace.ext hbase (heq_of_toModel_eq hbase ?_)
    have h1 : toModel (curveVelocity I (γw ∘ φ) 0) = -toModel (curveVelocity I γw (φ 0)) := by
      rw [hcomp_v, neg_one_smul]; rfl
    have h2 : toModel (curveVelocity I γw (φ 0)) =
        (2 * α)⁻¹ • toModel (mgradient I v (riemannianExp I M o' w)) := by
      rw [hφ0, hvel1]
      exact congrArg (fun x ↦ (2 * α)⁻¹ • toModel (mgradient I v x)) hγw1
    rw [h1, h2]
    exact (neg_smul (2 * α)⁻¹ (toModel (mgradient I v (riemannianExp I M o' w)))).symm
  have hinit_eq : curveVelocityLiftWithin I σ₁ univ 0 = curveVelocityLiftWithin I σ₂ univ 0 := by
    rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
      curveVelocityWithin_univ, curveVelocityWithin_univ]
    have h1 := hvel_init w₁
    have h2 := hvel_init w₂
    change TotalSpace.mk' E (σ₁ 0) (curveVelocity I σ₁ 0) = _ at h1
    change TotalSpace.mk' E (σ₂ 0) (curveVelocity I σ₂ 0) = _ at h2
    rw [h1, h2, hw_eq]
  have heq1 := hσ₁.curveVelocityLiftWithin_eqOn hσ₂ isPreconnected_univ (mem_univ 0) hinit_eq
    (mem_univ 1)
  rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
    curveVelocityWithin_univ, curveVelocityWithin_univ] at heq1
  have hsnd : toModel (curveVelocity I σ₁ 1) = toModel (curveVelocity I σ₂ 1) :=
    toModel_mk_snd heq1
  have hvel_end (w : TangentSpace I o') :
      toModel (curveVelocity I ((fun t ↦ riemannianExp I M o' (t • w)) ∘ φ) 1) = -toModel w := by
    let γw : ℝ → M := fun t ↦ riemannianExp I M o' (t • w)
    have hγw_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γw (φ 1) :=
      ((isGeodesicCurve_exp_smul o' w).contMDiff_infty (φ 1)).mdifferentiableAt (by simp)
    have hcomp_v := curveVelocity_comp (hφ_hd 1) hγw_md
    have hφ1 : φ 1 = 0 := by simp [φ]
    have h1 : toModel (curveVelocity I (γw ∘ φ) 1) = -toModel (curveVelocity I γw (φ 1)) := by
      rw [hcomp_v, neg_one_smul]; rfl
    rw [h1, hφ1]
    exact congrArg Neg.neg (curveVelocity_riemannianExp_smul_zero o' w)
  change toModel (curveVelocity I ((fun t ↦ riemannianExp I M o' (t • w₁)) ∘ φ) 1) =
    toModel (curveVelocity I ((fun t ↦ riemannianExp I M o' (t • w₂)) ∘ φ) 1) at hsnd
  rw [hvel_end w₁, hvel_end w₂, neg_inj] at hsnd
  exact toModel_injective hsnd

end GeodesicODEHelpers

/-- **Global Tashiro Umbilic Hessian Euclidean Rigidity.**
On a complete nonempty boundaryless smooth Riemannian `n`-manifold `(M, g)` (`1 ≤ n`), if a smooth
function `v : M → ℝ` satisfies `Hess v(X, Y) = 2 α ⟪X, Y⟫` everywhere for a positive constant
`α > 0`, then there exist a critical point `o' : M` (`∇v(o') = 0`) and a global smooth Riemannian
isometry `Φ : M ≃ EuclideanSpace ℝ (Fin n)` such that `Φ o' = 0`, `dist o' x = ‖Φ x‖` for all
`x : M`, and `v x = α * dist o' x ^ 2 + v o'` for all `x : M`. -/
theorem exists_riemannianIsometry_euclideanSpace_of_hessian_eq_smul_inner
    [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [Nonempty M]
    {n : ℕ} (hdim : Module.finrank ℝ E = n) (hn : 1 ≤ n)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) {α : ℝ} (hα : 0 < α)
    (hH : ∀ (x : M) (X Y : TangentSpace I x), hessian I v x X Y = 2 * α * inner ℝ X Y) :
    ∃ (o' : M) (Φ : TauCeti.RiemannianIsometry I (𝓡 n) M (EuclideanSpace ℝ (Fin n))),
      mgradient I v o' = 0 ∧
      Φ o' = 0 ∧
      (∀ x : M, dist o' x = ‖Φ x‖) ∧
      (∀ x : M, v x = α * dist o' x ^ 2 + v o') := by
  obtain ⟨o', ho'⟩ := exists_mgradient_eq_zero_of_hessian_eq_smul_inner hv hα hH
  have hexp_univ : expDomain I M o' = univ := expDomain_eq_univ_of_completeSpace (I := I) o'
  have hfin_ts : Module.finrank ℝ (TangentSpace I o') = n := hdim
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace I o' :=
    ((stdOrthonormalBasis ℝ (TangentSpace I o')).reindex (finCongr hfin_ts)).repr.symm
  let φL : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I o' :=
    L.toContinuousLinearEquiv.toContinuousLinearMap
  let ψ : EuclideanSpace ℝ (Fin n) → M := fun y ↦ riemannianExp I M o' (φL y)
  have hexp_sm : ContMDiff 𝓘(ℝ, TangentSpace I o') I ∞ (riemannianExp I M o') := by
    have h := contMDiffOn_riemannianExp (I := I) (M := M) o'
    rwa [hexp_univ, contMDiffOn_univ] at h
  have hψ_sm : ContMDiff (𝓡 n) I ∞ ψ := hexp_sm.comp φL.contMDiff
  have hψ_mfderiv (y : EuclideanSpace ℝ (Fin n)) (u : TangentSpace (𝓡 n) y) :
      mfderiv (𝓡 n) I ψ y u =
        mfderiv 𝓘(ℝ, TangentSpace I o') I (riemannianExp I M o') (L y)
          (L (NormedSpace.fromTangentSpace y u)) := by
    have hd1 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, TangentSpace I o') φL y :=
      (φL.contMDiff (n := ∞)).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, TangentSpace I o') I (riemannianExp I M o') (φL y) :=
      (hexp_sm (φL y)).mdifferentiableAt (by simp)
    have hL_d : mfderiv (𝓡 n) 𝓘(ℝ, TangentSpace I o') φL y u =
        L (NormedSpace.fromTangentSpace y u) := by
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]; rfl
    exact (mfderiv_comp_apply y hd2 hd1 u).trans
      (congrArg (mfderiv 𝓘(ℝ, TangentSpace I o') I (riemannianExp I M o') (L y)) hL_d)
  have hψ_inner (y : EuclideanSpace ℝ (Fin n)) (u₁ u₂ : TangentSpace (𝓡 n) y) :
      inner ℝ (mfderiv (𝓡 n) I ψ y u₁) (mfderiv (𝓡 n) I ψ y u₂) = inner ℝ u₁ u₂ := by
    let z₁ : TangentSpace I o' := L (NormedSpace.fromTangentSpace y u₁)
    let z₂ : TangentSpace I o' := L (NormedSpace.fromTangentSpace y u₂)
    rw [hψ_mfderiv y u₁, hψ_mfderiv y u₂]
    change ⟪mfderiv 𝓘(ℝ, TangentSpace I o') I (riemannianExp I M o') (L y) z₁,
        mfderiv 𝓘(ℝ, TangentSpace I o') I (riemannianExp I M o') (L y) z₂⟫_ℝ =
      inner ℝ u₁ u₂
    rw [inner_mfderiv_riemannianExp_eq_of_hessian_eq_smul_inner hdim hn hv hα hH ho' (L y) z₁ z₂]
    dsimp only [z₁, z₂]
    rw [L.inner_map_map, ← inner_tangentSpace_vectorSpace]
  have hψ_loc : IsLocalDiffeomorph (𝓡 n) I ∞ ψ := fun y ↦ by
    have hinj : Function.Injective (mfderiv (𝓡 n) I ψ y) :=
      (injective_iff_map_eq_zero (mfderiv (𝓡 n) I ψ y)).2 fun u hu ↦ by
        have h0 : inner ℝ (mfderiv (𝓡 n) I ψ y u) (mfderiv (𝓡 n) I ψ y u) = 0 := by
          rw [hu, inner_zero_left]
        rw [hψ_inner y u u, inner_self_eq_zero] at h0
        exact h0
    exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hψ_sm.contMDiffOn isOpen_univ
      (mem_univ y) BoundarylessManifold.isInteriorPoint (by simp) hinj
      (by rw [finrank_euclideanSpace_fin, hdim])
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨(injective_riemannianExp_of_hessian_eq_smul_inner hv hα hH ho').comp L.injective,
      fun x ↦ ?_⟩
    obtain ⟨w, hw, -⟩ := exists_riemannianExp_eq_and_norm_eq_dist (I := I) hexp_univ x
    exact ⟨L.symm w, by dsimp only [ψ, φL]; simp [hw]⟩
  let Ψ : TauCeti.RiemannianIsometry (𝓡 n) I (EuclideanSpace ℝ (Fin n)) M :=
    { toDiffeomorph := hψ_loc.diffeomorphOfBijective hψ_bij
      inner_mfderiv' := fun y u₁ u₂ ↦ by
        rw [IsLocalDiffeomorph.coe_diffeomorphOfBijective]
        exact hψ_inner y u₁ u₂ }
  have hΨ_coe : ∀ y : EuclideanSpace ℝ (Fin n), Ψ y = riemannianExp I M o' (L y) := fun y ↦ by
    rw [← RiemannianIsometry.coe_toDiffeomorph]
    exact congrFun (IsLocalDiffeomorph.coe_diffeomorphOfBijective hψ_loc hψ_bij) y
  let Φ : TauCeti.RiemannianIsometry I (𝓡 n) M (EuclideanSpace ℝ (Fin n)) := Ψ.symm
  have hΨ0 : Ψ 0 = o' := by
    rw [hΨ_coe 0, map_zero, riemannianExp_zero]
  have hΦo : Φ o' = 0 := by
    rw [← hΨ0]
    exact Ψ.symm_apply_apply 0
  have hdist : ∀ x : M, dist o' x = ‖Φ x‖ := fun x ↦ by
    rw [← (IsometryClass.isometry Φ).dist_eq o' x, hΦo, dist_zero_left]
  refine ⟨o', Φ, ho', hΦo, hdist, fun x ↦ ?_⟩
  have hx : x = riemannianExp I M o' (L (Φ x)) := by
    rw [← hΨ_coe (Φ x)]
    exact (Ψ.apply_symm_apply x).symm
  rw [hdist x, ← L.norm_map (Φ x), ← apply_riemannianExp_eq_add_norm_sq hv hH ho' (L (Φ x)), ← hx]

end TashiroRigidity

/-! ### 2. Closed-Conformal Gradient + Vanishing Radial Ricci Rigidity -/

section ClosedConformalRicciRigidity

section PointwiseGradientVanishing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma isClosed_setOf_mgradient_eq_zero
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    IsClosed {x : M | mgradient I f x = 0} := by
  let _ : IsManifold I (0 + 1) M := IsManifold.of_le (n := 2) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have h1 : Continuous (fun x : M ↦ TotalSpace.mk' E x (mgradient I f x)) :=
    (contMDiff_mgradient (n := 0) (hf.of_le (by simp))).continuous
  have h0 : Continuous (fun x : M ↦ TotalSpace.mk' E x (0 : TangentSpace I x)) :=
    Bundle.Trivialization.continuous_zeroSection ℝ
  have hcl : IsClosed {x : M |
      TotalSpace.mk' E x (mgradient I f x) = TotalSpace.mk' E x (0 : TangentSpace I x)} :=
    isClosed_eq h1 h0
  convert hcl using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h ↦ by rw [h], fun h ↦ eq_of_heq (TotalSpace.mk.inj h).2⟩

omit [T2Space M] in
private lemma mgradient_laplaceBeltrami_eq_zero_of_mem_interior_mgradient_eq_zero
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) 2 v)
    {x : M} (hx : x ∈ interior {y : M | mgradient I v y = 0}) :
    mgradient I (laplaceBeltrami I v) x = 0 := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hmg_mdiff : MDiff (T% (mgradient I v)) :=
    (contMDiff_mgradient (n := 1) hv).mdifferentiable one_ne_zero
  have hzero_mdiff : MDiff (T% (fun z : M ↦ (0 : TangentSpace I z))) :=
    (Bundle.contMDiff_zeroSection (IB := I) (F := E) (E := fun z : M ↦ TangentSpace I z)
      (n := 1)).mdifferentiable one_ne_zero
  have hev_lap : laplaceBeltrami I v =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [eventually_eventually_nhds.mpr (mem_interior_iff_mem_nhds.mp hx)] with y hy
    have hcov :=
      (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv
        |>.congr_of_eventuallyEq (hmg_mdiff y) (hzero_mdiff y) univ_mem hy
    have hcov0 : leviCivitaConnection I M (fun z : M ↦ (0 : TangentSpace I z)) y = 0 := by
      have h0 :=
        (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv.add
          (hzero_mdiff y) (hzero_mdiff y)
      have hsum0 : ((fun z : M ↦ (0 : TangentSpace I z)) + fun z : M ↦ (0 : TangentSpace I z)) =
          fun z : M ↦ (0 : TangentSpace I z) := funext fun _ ↦ add_zero 0
      rw [hsum0] at h0
      simpa using h0
    have hH : ∀ X Y : TangentSpace I y, hessian I v y X Y = 0 * inner ℝ X Y := fun X Y ↦ by
      rw [hessian_def, hcov, hcov0]
      simp
    exact (laplaceBeltrami_eq_finrank_mul_of_hessian_eq_mul_inner hH).trans (mul_zero _)
  refine mgradient_eq_zero_iff.mpr ((Filter.EventuallyEq.mfderiv_eq hev_lap).trans ?_)
  rw [mfderiv_const]
  rfl

/-- **Pointwise vanishing of `∇(Δv)` for a closed-conformal gradient with zero radial Ricci
curvature.** On a smooth Hausdorff `n`-dimensional Riemannian manifold (`3 ≤ n`), if `v : M → ℝ`
has a closed conformal gradient and satisfies `Ric(∇v, ∇v) = 0` everywhere, then `∇(Δv) = 0`
everywhere on `M`. -/
theorem mgradient_laplaceBeltrami_eq_zero_of_isClosedConformalGradient
    (hdim : 3 ≤ Module.finrank ℝ E) {v : M → ℝ} (hw : IsClosedConformalGradient I v)
    (hRic_rad : ∀ x : M, (leviCivitaConnection I M).ricciTensor x (mgradient I v x)
      (mgradient I v x) = 0)
    (x : M) :
    mgradient I (laplaceBeltrami I v) x = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hreg : ∀ z : M, mgradient I v z ≠ 0 → mgradient I (laplaceBeltrami I v) z = 0 := by
    intro z hgv
    have hN3 : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    have hN0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by linarith
    have hcoeff_ne : -(((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) ≠ 0 := by
      rw [neg_ne_zero, div_ne_zero_iff]
      exact ⟨by linarith, hN0⟩
    have hric := ricciTensor_mgradient_of_isClosedConformalGradient hw z (mgradient I v z)
    rw [hRic_rad z] at hric
    have horth : inner ℝ (mgradient I (laplaceBeltrami I v) z) (mgradient I v z) = 0 :=
      (mul_eq_zero.mp hric.symm).resolve_left hcoeff_ne
    have horth' : inner ℝ (mgradient I v z) (mgradient I (laplaceBeltrami I v) z) = 0 := by
      rw [real_inner_comm]
      exact horth
    have hskew : inner ℝ ((leviCivitaConnection I M).curvatureTensor z
        (mgradient I (laplaceBeltrami I v) z) (mgradient I v z) (mgradient I v z))
        (mgradient I v z) = 0 := by
      have hneg := (isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg z
        (mgradient I (laplaceBeltrami I v) z) (mgradient I v z) (mgradient I v z)
        (mgradient I v z)
      have hcomm : inner ℝ (mgradient I v z) ((leviCivitaConnection I M).curvatureTensor z
            (mgradient I (laplaceBeltrami I v) z) (mgradient I v z) (mgradient I v z)) =
          inner ℝ ((leviCivitaConnection I M).curvatureTensor z
            (mgradient I (laplaceBeltrami I v) z) (mgradient I v z) (mgradient I v z))
            (mgradient I v z) := real_inner_comm _ _
      linarith
    rw [riemannCurvature_mgradient_of_isClosedConformalGradient hw z
      (mgradient I (laplaceBeltrami I v) z) (mgradient I v z),
      real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      horth', zero_mul, sub_zero, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at hskew
    have hgv_sq_ne : ‖mgradient I v z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hgv)
    have hprod0 : 1 / (Module.finrank ℝ E : ℝ) * ‖mgradient I (laplaceBeltrami I v) z‖ ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith : (1 / (Module.finrank ℝ E : ℝ) *
        ‖mgradient I (laplaceBeltrami I v) z‖ ^ 2) * ‖mgradient I v z‖ ^ 2 = 0)).resolve_right
        hgv_sq_ne
    have hsq0 : ‖mgradient I (laplaceBeltrami I v) z‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left (one_div_ne_zero hN0)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  let U : Set M := {z : M | mgradient I v z ≠ 0}
  let C : Set M := {z : M | mgradient I v z = 0}
  have hdense : Dense (U ∪ interior C) := by
    rw [dense_iff_inter_open]
    intro W hW hWne
    by_cases hWU : (W ∩ U).Nonempty
    · exact hWU.mono (inter_subset_inter_right W subset_union_left)
    · rw [Set.not_nonempty_iff_eq_empty] at hWU
      have hWC : W ⊆ C := fun y hy ↦ by_contra fun hyU ↦
        Set.eq_empty_iff_forall_notMem.mp hWU y ⟨hy, hyU⟩
      obtain ⟨w, hw⟩ := hWne
      exact ⟨w, hw, Or.inr (interior_maximal hWC hW hw)⟩
  have hΔ_sm : ContMDiff I 𝓘(ℝ) 2 (laplaceBeltrami I v) :=
    (contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl le_rfl hw.contMDiff).of_le
      (by simp)
  have hcl : IsClosed {z : M | mgradient I (laplaceBeltrami I v) z = 0} :=
    isClosed_setOf_mgradient_eq_zero hΔ_sm
  have hsub : U ∪ interior C ⊆ {z : M | mgradient I (laplaceBeltrami I v) z = 0} := by
    rintro z (hzU | hzC)
    · exact hreg z hzU
    · exact mgradient_laplaceBeltrami_eq_zero_of_mem_interior_mgradient_eq_zero
        (hw.contMDiff.of_le (by simp)) hzC
  have huniv : ({z : M | mgradient I (laplaceBeltrami I v) z = 0} : Set M) = univ :=
    eq_univ_of_forall fun z ↦
      (hcl.closure_subset_iff.mpr hsub) (hdense.closure_eq ▸ mem_univ z)
  exact (Set.ext_iff.mp huniv x).mpr (mem_univ x)

end PointwiseGradientVanishing

section PreconnectedHelper

private theorem preconnectedSpace_of_isRiemannianManifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] : PreconnectedSpace M := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  refine ⟨?_⟩
  by_cases hne : (univ : Set M).Nonempty
  · obtain ⟨x₀, -⟩ := hne
    have hcomp : connectedComponent x₀ = univ := eq_univ_of_forall fun y ↦
      (riemannianEDist_lt_top_iff_mem_connectedComponent I).mp
        (by rw [← IsRiemannianManifold.out (I := I) x₀ y]; exact edist_lt_top x₀ y)
    rw [← hcomp]
    exact isPreconnected_connectedComponent
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty

end PreconnectedHelper

section ConstancyAndRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Constancy of `Δv` for a closed-conformal gradient with vanishing radial Ricci curvature.**
On a smooth Riemannian manifold `(M, g)` of dimension `3 ≤ Module.finrank ℝ E` equipped with its
Riemannian distance, if `v : M → ℝ` has a closed conformal gradient and satisfies
`Ric(∇v, ∇v) = 0` everywhere, then `Δv` is constant across `M`. -/
theorem laplaceBeltrami_eq_const_of_isClosedConformalGradient_of_ricci_mgradient_eq_zero
    (hdim : 3 ≤ Module.finrank ℝ E) {v : M → ℝ} (hw : IsClosedConformalGradient I v)
    (hRic_rad : ∀ x : M, (leviCivitaConnection I M).ricciTensor x (mgradient I v x)
      (mgradient I v x) = 0)
    (x y : M) :
    laplaceBeltrami I v x = laplaceBeltrami I v y := by
  let _ : PreconnectedSpace M := preconnectedSpace_of_isRiemannianManifold I
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hΔ_sm := contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl le_rfl hw.contMDiff
  have hmf0 : ∀ z : M, mfderiv I 𝓘(ℝ) (laplaceBeltrami I v) z = 0 := fun z ↦
    mgradient_eq_zero_iff.mp
      (mgradient_laplaceBeltrami_eq_zero_of_isClosedConformalGradient hdim hw hRic_rad z)
  exact (hΔ_sm.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hmf0 x y

/-- **Global Euclidean rigidity for traceless-Hessian functions with vanishing radial Ricci
curvature.** On a complete nonempty boundaryless smooth Riemannian `n`-manifold (`3 ≤ n`), if a
smooth function `v : M → ℝ` has identically vanishing traceless Hessian
(`tracelessHessianSqNorm I v = 0`), vanishing radial Ricci curvature `Ric(∇v, ∇v) = 0`, and
positive Laplacian at one point `∃ x₀, 0 < Δv(x₀)`, then `Δv = 2 n α` for a constant `α > 0`
and `(M, g)` is globally smoothly isometric to `EuclideanSpace ℝ (Fin n)` with
`v x = α * dist o' x ^ 2 + v o'`. -/
theorem exists_riemannianIsometry_euclideanSpace_of_tracelessHessianSqNorm_eq_zero
    [I.Boundaryless] [CompleteSpace M] [Nonempty M]
    {n : ℕ} (hdim : Module.finrank ℝ E = n) (hn : 3 ≤ n)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (htrace : ∀ x : M, tracelessHessianSqNorm I v x = 0)
    (hRic_rad : ∀ x : M, (leviCivitaConnection I M).ricciTensor x (mgradient I v x)
      (mgradient I v x) = 0)
    (hpos : ∃ x₀ : M, 0 < laplaceBeltrami I v x₀) :
    ∃ (α : ℝ) (o' : M) (Φ : TauCeti.RiemannianIsometry I (𝓡 n) M (EuclideanSpace ℝ (Fin n))),
      0 < α ∧
      mgradient I v o' = 0 ∧
      Φ o' = 0 ∧
      (∀ x : M, dist o' x = ‖Φ x‖) ∧
      (∀ x : M, laplaceBeltrami I v x = 2 * (n : ℝ) * α) ∧
      (∀ x : M, v x = α * dist o' x ^ 2 + v o') := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hw : IsClosedConformalGradient I v :=
    (isClosedConformalGradient_iff_tracelessHessianSqNorm I v).mpr ⟨hv, htrace⟩
  have hconst := laplaceBeltrami_eq_const_of_isClosedConformalGradient_of_ricci_mgradient_eq_zero
    (hdim ▸ hn) hw hRic_rad
  obtain ⟨x₀, hx₀⟩ := hpos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := laplaceBeltrami I v x₀ / (2 * (n : ℝ))
  have hα_pos : 0 < α := div_pos hx₀ (by positivity)
  have hΔ_eq : ∀ x : M, laplaceBeltrami I v x = 2 * (n : ℝ) * α := fun x ↦ by
    rw [hconst x x₀]
    dsimp only [α]
    field_simp [hn_pos.ne']
  have hH : ∀ (x : M) (X Y : TangentSpace I x), hessian I v x X Y = 2 * α * inner ℝ X Y :=
    fun x X Y ↦ by
      rw [hw.hessian_eq x X Y, hΔ_eq x, hdim]
      field_simp [hn_pos.ne']
  obtain ⟨o', Φ, ho', hΦo, hdist, hv_eq⟩ :=
    exists_riemannianIsometry_euclideanSpace_of_hessian_eq_smul_inner hdim (by omega) hv hα_pos hH
  exact ⟨α, o', Φ, hα_pos, ho', hΦo, hdist, hΔ_eq, hv_eq⟩

end ConstancyAndRigidity

end ClosedConformalRicciRigidity

/-! ### 3. Concrete Benchmark Witnesses and Sharpness Counterexamples -/

section Witnesses

private theorem mgradient_norm_sub_sq_add_one_euclideanSpace {n : ℕ}
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    mgradient (𝓡 n) (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2 + 1) x =
      (tangentSpaceCastModel (𝓡 n) x).symm ((2 : ℝ) • (x - x₀)) := by
  apply (tangentSpaceCastModel (𝓡 n) x).injective
  apply ext_inner_right ℝ
  intro w
  have hnsq := ((hasFDerivAt_id x).sub_const x₀).norm_sq
  have h1 := inner_mgradient_model_space
    (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2 + 1) x w
  rw [fderiv_add_const (1 : ℝ)] at h1
  change inner ℝ (mgradient (𝓡 n) (fun y ↦ ‖y - x₀‖ ^ 2 + 1) x)
    ((tangentSpaceCastModel (𝓡 n) x).symm w) = fderiv ℝ (fun y ↦ ‖id y - x₀‖ ^ 2) x w at h1
  rw [hnsq.fderiv] at h1
  have hid : inner ℝ (tangentSpaceCastModel (𝓡 n) x
        (mgradient (𝓡 n) (fun y ↦ ‖y - x₀‖ ^ 2 + 1) x)) w =
      inner ℝ (mgradient (𝓡 n) (fun y ↦ ‖y - x₀‖ ^ 2 + 1) x)
        ((tangentSpaceCastModel (𝓡 n) x).symm w) := rfl
  rw [ContinuousLinearEquiv.apply_symm_apply, hid, h1, real_inner_smul_left]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, id_eq]

/-- **Positive Tashiro & closed-conformal benchmark witness on `EuclideanSpace ℝ (Fin n)`.**
For any `1 ≤ n` and center `x₀ : EuclideanSpace ℝ (Fin n)`, the quadratic potential
`v(x) = ‖x - x₀‖ ^ 2 + 1` is smooth, satisfies `Hess v = 2 * 1 * g` (`α = 1 > 0`), has closed
conformal gradient (`tracelessHessianSqNorm = 0`), has constant Laplacian `Δv = 2 n > 0`, and has
unique critical point at `x₀`. -/
theorem hessian_norm_sub_sq_add_one_euclideanSpace {n : ℕ} (hn : 1 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖ ^ 2 + 1) ∧
    (∀ (x : EuclideanSpace ℝ (Fin n)) (X Y : TangentSpace (𝓡 n) x),
      hessian (𝓡 n) (fun y ↦ ‖y - x₀‖ ^ 2 + 1) x X Y = 2 * (1 : ℝ) * inner ℝ X Y) ∧
    IsClosedConformalGradient (𝓡 n) (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖ ^ 2 + 1) ∧
    (∀ x : EuclideanSpace ℝ (Fin n),
      tracelessHessianSqNorm (𝓡 n) (fun y ↦ ‖y - x₀‖ ^ 2 + 1) x = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin n),
      laplaceBeltrami (𝓡 n) (fun y ↦ ‖y - x₀‖ ^ 2 + 1) x = 2 * (n : ℝ) ∧
      0 < laplaceBeltrami (𝓡 n) (fun y ↦ ‖y - x₀‖ ^ 2 + 1) x) ∧
    mgradient (𝓡 n) (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2 + 1) x₀ = 0 := by
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hsm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖ ^ 2 + 1) :=
    contMDiff_iff_contDiff.mpr (((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const)
  have hH : ∀ (x : EuclideanSpace ℝ (Fin n)) (X Y : TangentSpace (𝓡 n) x),
      hessian (𝓡 n) (fun y ↦ ‖y - x₀‖ ^ 2 + 1) x X Y = 2 * (1 : ℝ) * inner ℝ X Y := by
    intro x X Y
    have hgrad : mgradient (𝓡 n) (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2 + 1) =
        fun y ↦ (tangentSpaceCastModel (𝓡 n) y).symm ((2 : ℝ) • (y - x₀)) :=
      funext (mgradient_norm_sub_sq_add_one_euclideanSpace x₀)
    have hcov : leviCivitaConnection (𝓡 n) (EuclideanSpace ℝ (Fin n))
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          (tangentSpaceCastModel (𝓡 n) y).symm ((2 : ℝ) • (y - x₀))) x X = (2 : ℝ) • X := by
      apply (tangentSpaceCastModel (𝓡 n) x).injective
      have hd : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin n) ↦
            (tangentSpaceCastModel (𝓡 n) y).symm ((2 : ℝ) • (y - x₀)))
          ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
        ((hasFDerivAt_id x).sub_const x₀).const_smul (2 : ℝ)
      conv_lhs => rw [((tangentSpaceCastModel (𝓡 n) x).symm_apply_apply X).symm]
      rw [leviCivitaConnection_eq_fderiv_model_space hd.differentiableAt, hd.fderiv]
      simp
    rw [hessian_def, hgrad, hcov, real_inner_smul_left, mul_one]
  have hw : IsClosedConformalGradient (𝓡 n)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖ ^ 2 + 1) :=
    (isClosedConformalGradient_iff_exists_hessian_eq_mul_inner (𝓡 n) _).mpr
      ⟨hsm, fun _ ↦ 2, fun x X Y ↦ by simpa using hH x X Y⟩
  have htrace : ∀ x : EuclideanSpace ℝ (Fin n),
      tracelessHessianSqNorm (𝓡 n) (fun y ↦ ‖y - x₀‖ ^ 2 + 1) x = 0 :=
    ((isClosedConformalGradient_iff_tracelessHessianSqNorm (𝓡 n) _).mp hw).2
  have hΔ : ∀ x : EuclideanSpace ℝ (Fin n),
      laplaceBeltrami (𝓡 n) (fun y ↦ ‖y - x₀‖ ^ 2 + 1) x = 2 * (n : ℝ) := fun x ↦ by
    have h1 := laplaceBeltrami_eq_finrank_mul_of_hessian_eq_mul_inner (hH x)
    rw [finrank_euclideanSpace_fin] at h1
    linarith
  have hpos_n : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  refine ⟨hsm, hH, hw, htrace, fun x ↦ ⟨hΔ x, by rw [hΔ x]; exact hpos_n⟩, ?_⟩
  rw [mgradient_norm_sub_sq_add_one_euclideanSpace, sub_self, smul_zero, map_zero]

/-- **Sharpness of `0 < α` (critical-point failure at `α = 0`).**
On `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`), the linear coordinate function `v(x) = x ⟨0, _⟩` is
smooth and satisfies `Hess v = 2 * 0 * g`, yet `∇v` vanishes nowhere on `EuclideanSpace ℝ (Fin n)`.
-/
theorem hessian_coord_zero_and_mgradient_ne_zero_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    let i₀ : Fin n := ⟨0, by omega⟩
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i₀) ∧
    (∀ (x : EuclideanSpace ℝ (Fin n)) (X Y : TangentSpace (𝓡 n) x),
      hessian (𝓡 n) (fun y ↦ y i₀) x X Y = 2 * (0 : ℝ) * inner ℝ X Y) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), mgradient (𝓡 n) (fun y ↦ y i₀) x ≠ 0) := by
  intro i₀
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have hsm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i₀) :=
    contMDiff_iff_contDiff.mpr L.contDiff
  have hgrad : mgradient (𝓡 n) (fun y : EuclideanSpace ℝ (Fin n) ↦ y i₀) =
      fun y ↦ (tangentSpaceCastModel (𝓡 n) y).symm e₀ := funext fun y ↦ by
    apply (tangentSpaceCastModel (𝓡 n) y).injective
    apply ext_inner_right ℝ
    intro w
    have h1 := inner_mgradient_model_space L y w
    rw [(L.hasFDerivAt (x := y)).fderiv] at h1
    have hid : inner ℝ (tangentSpaceCastModel (𝓡 n) y (mgradient (𝓡 n) L y)) w =
        inner ℝ (mgradient (𝓡 n) L y) ((tangentSpaceCastModel (𝓡 n) y).symm w) := rfl
    change inner ℝ (tangentSpaceCastModel (𝓡 n) y (mgradient (𝓡 n) L y)) w = _
    rw [ContinuousLinearEquiv.apply_symm_apply, hid, h1, EuclideanSpace.inner_single_left]
    simp [L]
  refine ⟨hsm, fun x X Y ↦ ?_, fun x h0 ↦ ?_⟩
  · have hcov : leviCivitaConnection (𝓡 n) (EuclideanSpace ℝ (Fin n))
        (fun y : EuclideanSpace ℝ (Fin n) ↦ (tangentSpaceCastModel (𝓡 n) y).symm e₀) x X = 0 := by
      apply (tangentSpaceCastModel (𝓡 n) x).injective
      have hd : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin n) ↦ (tangentSpaceCastModel (𝓡 n) y).symm e₀)
          (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x := hasFDerivAt_const e₀ x
      conv_lhs => rw [((tangentSpaceCastModel (𝓡 n) x).symm_apply_apply X).symm]
      rw [leviCivitaConnection_eq_fderiv_model_space hd.differentiableAt, hd.fderiv]
      simp
    rw [hessian_def, hgrad, hcov, inner_zero_left, mul_zero, zero_mul]
  · rw [hgrad] at h0
    have he0 : e₀ = 0 := (tangentSpaceCastModel (𝓡 n) x).symm.map_eq_zero_iff.mp h0
    have h1 : (e₀ : EuclideanSpace ℝ (Fin n)) i₀ = 0 := by rw [he0]; simp
    simp [e₀] at h1

/-- **Sharpness of `0 < α` (non-Euclidean manifold at `α = 0` despite completeness and critical
points).** On the round unit `n`-sphere (`1 ≤ n`), the constant function `v(x) = 1` is smooth and
satisfies `Hess v = 2 * 0 * g` and `∇v = 0` everywhere, yet `Sⁿ` admits no smooth Riemannian
isometry onto `EuclideanSpace ℝ (Fin n)`. -/
theorem hessian_const_eq_zero_not_isometric_euclideanSpace_sphere {n : ℕ} (hn : 1 ≤ n) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞
      (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ (1 : ℝ)) ∧
    (∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (X Y : TangentSpace (𝓡 n) x),
      hessian (𝓡 n) (fun _ ↦ (1 : ℝ)) x X Y = 2 * (0 : ℝ) * inner ℝ X Y) ∧
    (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      mgradient (𝓡 n) (fun _ ↦ (1 : ℝ)) x = 0) ∧
    ¬ Nonempty (TauCeti.RiemannianIsometry (𝓡 n) (𝓡 n)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (EuclideanSpace ℝ (Fin n))) := by
  intro _
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  refine ⟨contMDiff_const, fun x X Y ↦ by simp [hessian_def], fun x ↦ by simp, ?_⟩
  rintro ⟨Φ⟩
  have hcomp_range : IsCompact (Set.range (Φ : _ → EuclideanSpace ℝ (Fin n))) :=
    isCompact_range Φ.toDiffeomorph.continuous
  rw [(EquivLike.surjective Φ).range_eq] at hcomp_range
  let _ : CompactSpace (EuclideanSpace ℝ (Fin n)) := ⟨hcomp_range⟩
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ ?_⟩⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h
    simp at h1
  exact not_compactSpace_iff.mpr inferInstance ‹CompactSpace (EuclideanSpace ℝ (Fin n))›

/-- **Sharpness of `[CompleteSpace M]` on the open unit ball `B(0, 1) ⊂ ℝⁿ` (`1 ≤ n`).**
Equipped with the restricted Euclidean metric (`IsRiemannianManifold`), the open unit ball
`U = B(0, 1)` is incomplete, admits the smooth potential `v(x) = ‖x‖ ^ 2 + 1` satisfying
`Hess v = 2 * 1 * g` (`α = 1 > 0`) everywhere and `∇v(0) = 0` at its center, yet admits no global
smooth Riemannian isometry onto `EuclideanSpace ℝ (Fin n)`. -/
theorem hessian_norm_sq_add_one_not_isometric_openUnitBall {n : ℕ} (hn : 1 ≤ n) :
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let _ : IsRiemannianManifold (𝓡 n) U :=
      TopologicalSpace.Opens.isRiemannianManifold_of_convex U (convex_ball 0 1)
    let v : U → ℝ := fun x ↦ ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 + 1
    ¬ CompleteSpace U ∧
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v ∧
    (∀ (x : U) (X Y : TangentSpace (𝓡 n) x),
      hessian (𝓡 n) v x X Y = 2 * (1 : ℝ) * inner ℝ X Y) ∧
    mgradient (𝓡 n) v ⟨0, by simp [U]⟩ = 0 ∧
    ¬ Nonempty (TauCeti.RiemannianIsometry (𝓡 n) (𝓡 n) U (EuclideanSpace ℝ (Fin n))) := by
  intro U _ v
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun x : U ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hnot_comp : ¬ CompleteSpace U := by
    intro hcomp
    let _ := hcomp
    have huniv : IsComplete (univ : Set U) := completeSpace_iff_isComplete_univ.mp inferInstance
    have himg := Subtype.isComplete_iff.mp huniv
    rw [image_univ, Subtype.range_coe_subtype] at himg
    have hclosed : IsClosed (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := himg.isClosed
    have hcl : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 = Metric.ball 0 1 := by
      rw [← closure_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero, hclosed.closure_eq]
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he₀ : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp [e₀]
    rw [hcl] at he₀
    simp [e₀] at he₀
  have hloc : TauCeti.IsLocalRiemannianIsometry (𝓡 n) (𝓡 n)
      (Subtype.val : U → EuclideanSpace ℝ (Fin n)) :=
    { contMDiff := contMDiff_subtype_val
      isInvertible_mfderiv := fun x ↦
        ⟨tangentSpaceOpenEquiv (I := 𝓡 n) x, (mfderiv_subtype_val x).symm⟩
      inner_mfderiv := fun x X Y ↦ by rw [mfderiv_subtype_val, inner_tangentSpace_open]; rfl }
  obtain ⟨hv_amb_sm, hH_amb, -, -, -, hmg0_amb⟩ :=
    hessian_norm_sub_sq_add_one_euclideanSpace hn (0 : EuclideanSpace ℝ (Fin n))
  simp only [sub_zero] at hv_amb_sm hH_amb hmg0_amb
  have hv_eq : v = (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 + 1) ∘ Subtype.val := rfl
  have hv_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v := hv_amb_sm.comp contMDiff_subtype_val
  refine ⟨hnot_comp, hv_sm, fun x X Y ↦ ?_, ?_, ?_⟩
  · rw [hv_eq, hloc.hessian_comp ((hv_amb_sm.of_le (by simp)) x.1) X Y,
      hH_amb x.1, hloc.inner_mfderiv]
  · apply hloc.mfderiv_injective ⟨0, by simp [U]⟩
    rw [map_zero, hv_eq,
      hloc.mfderiv_mgradient_comp ((hv_amb_sm (0 : EuclideanSpace ℝ (Fin n))).mdifferentiableAt
        (by simp)),
      hmg0_amb]
  · rintro ⟨Φ⟩
    exact hnot_comp ((Φ : U ≃ᵢ EuclideanSpace ℝ (Fin n)).completeSpace_iff.mpr inferInstance)

end Witnesses

end TauCeti.Manifold

end
