/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.RadialSewing
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic
import TauCeti.Geometry.Manifold.Riemannian.Section

/-!
# Second-Order Normal-Coordinate Vanishing and C¹ Radial Metric Sewing

This module completes Riemannian metric sewing on finite-dimensional smooth boundaryless
Hausdorff Riemannian manifolds:

1. **Second-order vanishing in normal coordinates**: Under `MatchesRadiallyOnBall I p U gStar R`,
   `normalCoordMetricDiff` is smooth on `ball 0 R`, vanishes to first order at `0`, and satisfies
   quadratic/linear bounds on every compact sub-ball `closedBall 0 r` (`r < R`).
2. **The C¹ Metric Sewing Theorem**: Blending `g` and `gStar` via a smooth radial cutoff on
   `exp_p '' ball 0 (2 * δ)` yields global smooth metrics `sewMetric h δ` agreeing with `gStar`
   on `exp_p '' ball 0 δ`, with `g` outside `exp_p '' ball 0 (2 * δ)`, and converging as
   `δ → 0⁺` to `g` in the chart `C¹` topology.
3. **Normal-coordinate pullback matching**: Pulling back a target metric `g'` via
   `exp_q ∘ L ∘ log_p` (for `L : T_p M ≃ₗᵢ[ℝ] T_q M'`) produces a local metric satisfying
   `MatchesRadiallyOnBall` and an explicit Riemannian isometry onto a neighborhood of `q`.

## Main declarations

* `RiemannianGeometry.normalCoordMetricDiff`,
  `RiemannianGeometry.contDiffOn_normalCoordMetricDiff`,
  `RiemannianGeometry.normalCoordMetricDiff_zero`,
  `RiemannianGeometry.fderiv_normalCoordMetricDiff_zero`,
  `RiemannianGeometry.exists_secondOrder_bound_normalCoordMetricDiff`
* `RiemannianGeometry.sewMetric`, `RiemannianGeometry.sewMetric_eq_gStar_on_ball`,
  `RiemannianGeometry.sewMetric_eq_ambient_outside`, `RiemannianGeometry.tendsto_sewMetric_chartC1`,
  `RiemannianGeometry.exists_sewing_metric_chartC1`
* `RiemannianGeometry.exists_matchesRadiallyOnBall_pullback_normalCoords`

## References

* L. Mouillé, *Local symmetry rank bound for positive intermediate Ricci curvatures*,
  Geom. Dedicata 216, 23 (2022), Section 4 (Theorem 4.1 and Lemma 4.3).
-/

public section

open CovariantDerivative Filter Function Manifold Set TopologicalSpace TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section
namespace RiemannianGeometry

/-! ### 1. Second-Order Vanishing in Normal Coordinates -/

private lemma exists_secondOrder_bound_ball {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : V → W} {R r : ℝ} (hcd : ContDiffOn ℝ ∞ F (Metric.ball 0 R))
    (h0 : F 0 = 0) (hf0 : fderiv ℝ F 0 = 0) (hr0 : 0 < r) (hrR : r < R) :
    ∃ C > 0, ∀ v ∈ Metric.closedBall (0 : V) r,
      ‖F v‖ ≤ C * ‖v‖ ^ 2 ∧ ‖fderiv ℝ F v‖ ≤ C * ‖v‖ := by
  have hDF_cd := hcd.fderiv_of_isOpen Metric.isOpen_ball (m := ∞) (by simp)
  have hD2F_cont := hDF_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
  have hcl_sub : Metric.closedBall (0 : V) r ⊆ Metric.ball 0 R := Metric.closedBall_subset_ball hrR
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : V) r).exists_bound_of_continuousOn
    (hD2F_cont.mono hcl_sub)
  refine ⟨max C₀ 1, lt_of_lt_of_le one_pos (le_max_right C₀ 1), fun z hz ↦ ?_⟩
  have hD2F_bound : ∀ y ∈ Metric.closedBall (0 : V) r, ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ max C₀ 1 :=
    fun y hy ↦ (hC₀ y hy).trans (le_max_left C₀ 1)
  have hDF_bound : ∀ w ∈ Metric.closedBall (0 : V) r, ‖fderiv ℝ F w‖ ≤ max C₀ 1 * ‖w‖ := by
    intro w hw
    have hdiff : ∀ y ∈ Metric.closedBall (0 : V) r, DifferentiableAt ℝ (fderiv ℝ F) y := fun y hy ↦
      (hDF_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hcl_sub hy))).differentiableAt (by simp)
    simpa only [hf0, sub_zero] using
      (convex_closedBall (0 : V) r).norm_image_sub_le_of_norm_fderiv_le
        hdiff hD2F_bound (Metric.mem_closedBall_self hr0.le) hw
  have hsub_z : Metric.closedBall (0 : V) ‖z‖ ⊆ Metric.closedBall (0 : V) r :=
    Metric.closedBall_subset_closedBall (mem_closedBall_zero_iff.mp hz)
  have hdiffF : ∀ y ∈ Metric.closedBall (0 : V) ‖z‖, DifferentiableAt ℝ F y := fun y hy ↦
    (hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (hcl_sub (hsub_z hy)))).differentiableAt (by simp)
  refine ⟨?_, hDF_bound z hz⟩
  have hb := (convex_closedBall (0 : V) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
    (C := max C₀ 1 * ‖z‖) hdiffF (fun y hy ↦ (hDF_bound y (hsub_z hy)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) (by positivity)))
    (Metric.mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.mpr le_rfl)
  simpa only [h0, sub_zero, sq, mul_assoc] using hb

section SecondOrderVanishing
open scoped Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem contDiffOn_riemannianExpPullbackMetric_expDomain
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N]
    [Bundle.RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)] (q : N) :
    ContDiffOn ℝ ∞ (riemannianExpPullbackMetric I N q) (expDomain I N q) := by
  intro v hv
  refine (contMDiffAt_iff_contDiffAt.mp
    (contMDiffAt_clm_apply.2 fun w ↦ contMDiffAt_clm_apply.2 fun z ↦ ?_)).contDiffWithinAt
  rw [funext fun u ↦ riemannianExpPullbackMetric_apply q u w z]
  exact contMDiffAt_iff_contDiffAt.mpr
    (((contMDiffOn_riemannianExp (I := I) q).contDiffOn_inner_mfderiv (m := ∞) (by simp)
      (isOpen_expDomain q) w z).contDiffAt ((isOpen_expDomain q).mem_nhds hv))

private theorem mfderiv_riemannianExp_withMetric_eq {p : M} {U : Opens M}
    {gStar : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {v : TangentSpace I p}
    (hv : v ∈ Metric.ball (0 : TangentSpace I p) R) (w : TangentSpace I p) :
    mfderiv 𝓘(ℝ, TangentSpace I h.pStar) I (riemannianExp I (WithMetric gStar) h.pStar)
        (h.tangentToWithMetric v) (h.tangentToWithMetric w) =
      cast (congrArg (TangentSpace I) (h.riemannianExp_withMetric_eq hv).2.symm)
        (mfderiv I I (WithMetric.toWithMetric gStar) ⟨riemannianExp I M p v, h.mem_opens hv⟩
          ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, h.mem_opens hv⟩).symm
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w))) := by
  have : T2Space (WithMetric gStar) := (WithMetric.homeomorph gStar).isEmbedding.t2Space
  have hvStar : h.tangentToWithMetric v ∈ Metric.ball (0 : TangentSpace I h.pStar) R := by
    rw [mem_ball_zero_iff, h.tangentToWithMetric.norm_map]; exact mem_ball_zero_iff.mp hv
  have hsub_dom : Metric.ball (0 : TangentSpace I h.pStar) R ⊆
      expDomain I (WithMetric gStar) h.pStar := fun z hz ↦ by
    have hzM : h.tangentToWithMetric.symm z ∈ Metric.ball (0 : TangentSpace I p) R := by
      rw [mem_ball_zero_iff, h.tangentToWithMetric.symm.norm_map]; exact mem_ball_zero_iff.mp hz
    simpa only [LinearIsometryEquiv.apply_symm_apply] using (h.riemannianExp_withMetric_eq hzM).1
  have hev : Subtype.val ∘ WithMetric.ofWithMetric ∘
      riemannianExp I (WithMetric gStar) h.pStar =ᶠ[𝓝 (h.tangentToWithMetric v)]
      riemannianExp I M p ∘ h.tangentToWithMetric.symm := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hvStar] with z hz
    have hzM : h.tangentToWithMetric.symm z ∈ Metric.ball (0 : TangentSpace I p) R := by
      rw [mem_ball_zero_iff, h.tangentToWithMetric.symm.norm_map]; exact mem_ball_zero_iff.mp hz
    have heq := (h.riemannianExp_withMetric_eq hzM).2
    simp only [LinearIsometryEquiv.apply_symm_apply] at heq; simp [heq]
  have hmd_exp : MDifferentiableAt 𝓘(ℝ, TangentSpace I h.pStar) I
      (riemannianExp I (WithMetric gStar) h.pStar) (h.tangentToWithMetric v) :=
    (contMDiffAt_riemannianExp (hsub_dom hvStar)).mdifferentiableAt (by simp)
  have hmd_proj : MDifferentiableAt I I (Subtype.val ∘ WithMetric.ofWithMetric)
      (riemannianExp I (WithMetric gStar) h.pStar (h.tangentToWithMetric v)) :=
    ((contMDiff_subtype_val (n := ∞)).comp
      (WithMetric.contMDiff_ofWithMetric (k := ∞))).mdifferentiableAt (by simp)
  have h1 := DFunLike.congr_fun
    ((mfderiv_comp (h.tangentToWithMetric v) hmd_proj hmd_exp).symm.trans hev.mfderiv_eq)
    (h.tangentToWithMetric w)
  have hmd_expM : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v :=
    (contMDiffAt_riemannianExp (h.isNormalDomain.subset_expDomain hv)).mdifferentiableAt (by simp)
  have hmd_L : MDifferentiableAt 𝓘(ℝ, TangentSpace I h.pStar) 𝓘(ℝ, TangentSpace I p)
      h.tangentToWithMetric.symm (h.tangentToWithMetric v) :=
    h.tangentToWithMetric.symm.toContinuousLinearMap.contMDiff.mdifferentiableAt (n := ∞) (by simp)
  have hmd_expM' : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
      (h.tangentToWithMetric.symm (h.tangentToWithMetric v)) := by
    convert hmd_expM; exact h.tangentToWithMetric.symm_apply_apply v
  have hcomp_R := mfderiv_comp_apply (I := 𝓘(ℝ, TangentSpace I h.pStar))
    (I' := 𝓘(ℝ, TangentSpace I p)) (I'' := I)
    (f := h.tangentToWithMetric.symm) (g := riemannianExp I M p)
    (h.tangentToWithMetric v) hmd_expM' hmd_L (h.tangentToWithMetric w)
  have hL_apply : mfderiv 𝓘(ℝ, TangentSpace I h.pStar) 𝓘(ℝ, TangentSpace I p)
      h.tangentToWithMetric.symm (h.tangentToWithMetric v) (h.tangentToWithMetric w) = w := by
    have hlin : mfderiv 𝓘(ℝ, TangentSpace I h.pStar) 𝓘(ℝ, TangentSpace I p)
        (⇑h.tangentToWithMetric.symm) (h.tangentToWithMetric v) =
        h.tangentToWithMetric.symm.toContinuousLinearMap :=
      h.tangentToWithMetric.symm.toContinuousLinearMap.hasMFDerivAt.mfderiv
    rw [hlin]; exact h.tangentToWithMetric.symm_apply_apply w
  have h1' : mfderiv I I (Subtype.val ∘ WithMetric.ofWithMetric)
      (riemannianExp I (WithMetric gStar) h.pStar (h.tangentToWithMetric v))
      (mfderiv 𝓘(ℝ, TangentSpace I h.pStar) I (riemannianExp I (WithMetric gStar) h.pStar)
        (h.tangentToWithMetric v) (h.tangentToWithMetric w)) =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w := by
    have h1'' := h1.trans hcomp_R
    rw [hL_apply, LinearIsometryEquiv.symm_apply_apply] at h1''; exact h1''
  rw [mfderiv_comp_apply _ ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp))
    ((WithMetric.contMDiff_ofWithMetric (k := ∞) _).mdifferentiableAt (by simp)),
    mfderiv_subtype_val] at h1'
  have hcast_eq : ∀ {x y : WithMetric gStar} (hxy : x = y) (a : TangentSpace I x)
      (b : TangentSpace I y),
      mfderiv I I WithMetric.ofWithMetric x a = mfderiv I I WithMetric.ofWithMetric y b →
      cast (congrArg (TangentSpace I) hxy) a = b := by
    rintro x _ rfl a b hab; simp only [cast_eq]
    have h2 := congrArg (mfderiv I I (WithMetric.toWithMetric gStar) x.ofWithMetric) hab
    rwa [WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric,
      WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric] at h2
  symm; refine hcast_eq (h.riemannianExp_withMetric_eq hv).2.symm _ _ ?_
  rw [WithMetric.mfderiv_toWithMetric_apply]
  let y := riemannianExp I (WithMetric gStar) h.pStar (h.tangentToWithMetric v)
  have heq_y : y = WithMetric.toWithMetric gStar ⟨riemannianExp I M p v, h.mem_opens hv⟩ :=
    (h.riemannianExp_withMetric_eq hv).2
  change _ = mfderiv I I WithMetric.ofWithMetric y
    (mfderiv 𝓘(ℝ, TangentSpace I h.pStar) I (riemannianExp I (WithMetric gStar) h.pStar)
      (h.tangentToWithMetric v) (h.tangentToWithMetric w))
  have h2 : mfderiv I I WithMetric.ofWithMetric y
      (mfderiv 𝓘(ℝ, TangentSpace I h.pStar) I (riemannianExp I (WithMetric gStar) h.pStar)
        (h.tangentToWithMetric v) (h.tangentToWithMetric w)) =
      (tangentSpaceOpenEquiv (I := I) y.ofWithMetric).symm
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) :=
    (tangentSpaceOpenEquiv (I := I) y.ofWithMetric).eq_symm_apply.mpr h1'
  rw [heq_y, WithMetric.ofWithMetric_toWithMetric] at h2
  clear_value y; subst heq_y
  exact (WithMetric.mfderiv_ofWithMetric_apply _ _).trans h2.symm

/-- Difference between the exponential pullback metrics of `g` and `gStar` in normal coordinates
at `p`. -/
def normalCoordMetricDiff {p : M} {U : Opens M}
    {gStar : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) (v : TangentSpace I p) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  riemannianExpPullbackMetric I M p v -
    (riemannianExpPullbackMetric I (WithMetric gStar) h.pStar
      (h.tangentToWithMetric v)).bilinearComp
      h.tangentToWithMetric.toContinuousLinearMap h.tangentToWithMetric.toContinuousLinearMap

theorem normalCoordMetricDiff_apply {p : M} {U : Opens M}
    {gStar : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {v : TangentSpace I p}
    (hv : v ∈ Metric.ball (0 : TangentSpace I p) R) (w z : TangentSpace I p) :
    normalCoordMetricDiff h v w z =
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v z) -
        gStar.inner ⟨riemannianExp I M p v, h.mem_opens hv⟩
          ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, h.mem_opens hv⟩).symm
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w))
          ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, h.mem_opens hv⟩).symm
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v z)) := by
  have : T2Space (WithMetric gStar) := (WithMetric.homeomorph gStar).isEmbedding.t2Space
  change riemannianExpPullbackMetric I M p v w z -
    (riemannianExpPullbackMetric I (WithMetric gStar) h.pStar (h.tangentToWithMetric v))
      (h.tangentToWithMetric w) (h.tangentToWithMetric z) = _
  simp only [riemannianExpPullbackMetric_apply]
  congr 1
  rw [mfderiv_riemannianExp_withMetric_eq h hv w, mfderiv_riemannianExp_withMetric_eq h hv z]
  have hfinal : ∀ (y : WithMetric gStar)
      (hy : y = WithMetric.toWithMetric gStar ⟨riemannianExp I M p v, h.mem_opens hv⟩),
      inner ℝ
        (cast (congrArg (TangentSpace I) hy.symm)
          (mfderiv I I (WithMetric.toWithMetric gStar) ⟨riemannianExp I M p v, h.mem_opens hv⟩
            ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, h.mem_opens hv⟩).symm
              (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w))))
        (cast (congrArg (TangentSpace I) hy.symm)
          (mfderiv I I (WithMetric.toWithMetric gStar) ⟨riemannianExp I M p v, h.mem_opens hv⟩
            ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, h.mem_opens hv⟩).symm
              (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v z)))) =
      gStar.inner ⟨riemannianExp I M p v, h.mem_opens hv⟩
        ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, h.mem_opens hv⟩).symm
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w))
        ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, h.mem_opens hv⟩).symm
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v z)) := by
    rintro _ rfl; simp only [cast_eq, WithMetric.inner_def]
    rw [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
  exact hfinal _ (h.riemannianExp_withMetric_eq hv).2

private def pullbackBilinIso {p : M} {U : Opens M}
    {gStar : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) :
    (TangentSpace I h.pStar →L[ℝ] TangentSpace I h.pStar →L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) := by
  let L : TangentSpace I p →L[ℝ] TangentSpace I h.pStar :=
    h.tangentToWithMetric.toContinuousLinearMap
  have hL_norm : ∀ v : TangentSpace I p, ‖L v‖ = ‖v‖ := fun v ↦ h.tangentToWithMetric.norm_map v
  exact LinearMap.mkContinuous
    { toFun := fun B ↦ B.bilinearComp L L
      map_add' := fun _ _ ↦ by ext a b; simp [ContinuousLinearMap.bilinearComp_apply]
      map_smul' := fun _ _ ↦ by ext a b; simp [ContinuousLinearMap.bilinearComp_apply] }
    1 fun B ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [ContinuousLinearMap.bilinearComp_apply]
        exact (B.le_opNorm₂ (L a) (L b)).trans_eq (by rw [hL_norm a, hL_norm b, one_mul])

theorem contDiffOn_normalCoordMetricDiff {p : M} {U : Opens M}
    {gStar : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) :
    ContDiffOn ℝ ∞ (normalCoordMetricDiff h) (Metric.ball (0 : TangentSpace I p) R) := by
  have : T2Space (WithMetric gStar) := (WithMetric.homeomorph gStar).isEmbedding.t2Space
  have h1 := (contDiffOn_riemannianExpPullbackMetric_expDomain p).mono
    h.isNormalDomain.subset_expDomain
  have h2_raw := (contDiffOn_riemannianExpPullbackMetric_expDomain h.pStar).mono
    h.isNormalDomain_withMetric.subset_expDomain
  have hcomp : ContDiffOn ℝ ∞
      (fun v ↦ riemannianExpPullbackMetric I (WithMetric gStar) h.pStar (h.tangentToWithMetric v))
      (Metric.ball (0 : TangentSpace I p) R) :=
    h2_raw.comp h.tangentToWithMetric.toContinuousLinearMap.contDiff.contDiffOn fun v hv ↦ by
      rw [mem_ball_zero_iff, h.tangentToWithMetric.norm_map]; exact mem_ball_zero_iff.mp hv
  change ContDiffOn ℝ ∞ (fun v ↦ riemannianExpPullbackMetric I M p v - pullbackBilinIso h
    (riemannianExpPullbackMetric I (WithMetric gStar) h.pStar (h.tangentToWithMetric v)))
    (Metric.ball 0 R)
  exact h1.sub ((pullbackBilinIso h).contDiff.comp_contDiffOn hcomp)

@[simp]
theorem normalCoordMetricDiff_zero {p : M} {U : Opens M}
    {gStar : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) :
    normalCoordMetricDiff h 0 = 0 := by
  have : T2Space (WithMetric gStar) := (WithMetric.homeomorph gStar).isEmbedding.t2Space
  ext w z
  simp only [normalCoordMetricDiff, sub_apply, riemannianExpPullbackMetric_zero, map_zero,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply ℝ, zero_apply]
  change inner ℝ w z - inner ℝ (h.tangentToWithMetric w) (h.tangentToWithMetric z) = 0
  rw [h.tangentToWithMetric.inner_map_map, sub_self]

@[simp]
theorem fderiv_normalCoordMetricDiff_zero {p : M} {U : Opens M}
    {gStar : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) :
    fderiv ℝ (normalCoordMetricDiff h) 0 = 0 := by
  have : T2Space (WithMetric gStar) := (WithMetric.homeomorph gStar).isEmbedding.t2Space
  have hf₁ : HasFDerivAt (riemannianExpPullbackMetric I M p) (0 : TangentSpace I p →L[ℝ] _) 0 := by
    rw [← fderiv_riemannianExpPullbackMetric_zero (I := I) p]
    exact ((contDiffAt_riemannianExpPullbackMetric (I := I) p).differentiableAt
      (by simp)).hasFDerivAt
  have hf₂ : HasFDerivAt (fun v ↦ (riemannianExpPullbackMetric I (WithMetric gStar) h.pStar
        (h.tangentToWithMetric v)).bilinearComp h.tangentToWithMetric.toContinuousLinearMap
        h.tangentToWithMetric.toContinuousLinearMap) (0 : TangentSpace I p →L[ℝ] _) 0 := by
    have h1 : HasFDerivAt (riemannianExpPullbackMetric I (WithMetric gStar) h.pStar)
        (0 : TangentSpace I h.pStar →L[ℝ] _) (h.tangentToWithMetric 0) := by
      rw [map_zero, ← fderiv_riemannianExpPullbackMetric_zero (I := I) h.pStar]
      exact ((contDiffAt_riemannianExpPullbackMetric (I := I) h.pStar).differentiableAt
        (by simp)).hasFDerivAt
    have h2 := h1.comp 0 h.tangentToWithMetric.toContinuousLinearMap.hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h2
    have h3 := (pullbackBilinIso h).hasFDerivAt.comp 0 h2
    rw [ContinuousLinearMap.comp_zero] at h3; exact h3
  exact (hf₁.sub hf₂).fderiv.trans (sub_self 0)

/-- **Second-order vanishing estimate in normal coordinates.** On any compact ball
`Metric.closedBall 0 r` with `0 < r < R`, `normalCoordMetricDiff` is `O(‖v‖²)` and its
differential is `O(‖v‖)`. -/
theorem exists_secondOrder_bound_normalCoordMetricDiff {p : M} {U : Opens M}
    {gStar : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) :
    ∀ {r : ℝ}, 0 < r → r < R →
      ∃ C > 0, ∀ v ∈ Metric.closedBall (0 : TangentSpace I p) r,
        ‖normalCoordMetricDiff h v‖ ≤ C * ‖v‖ ^ 2 ∧
          ‖fderiv ℝ (normalCoordMetricDiff h) v‖ ≤ C * ‖v‖ :=
  fun hr0 hrR ↦ exists_secondOrder_bound_ball (contDiffOn_normalCoordMetricDiff h)
    (normalCoordMetricDiff_zero h) (fderiv_normalCoordMetricDiff_zero h) hr0 hrR

end SecondOrderVanishing

/-! ### 2. The C¹ Metric Sewing Theorem -/

section SewingTheorem
open Bundle

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private def radialBumpStep (s : ℝ) : ℝ := 1 - Real.smoothTransition ((s - 1) / 2)

private theorem contDiff_radialBumpStep : ContDiff ℝ ∞ radialBumpStep :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem radialBumpStep_nonneg (s : ℝ) : 0 ≤ radialBumpStep s :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

private theorem radialBumpStep_le_one (s : ℝ) : radialBumpStep s ≤ 1 :=
  sub_le_self 1 (Real.smoothTransition.nonneg _)

private theorem radialBumpStep_eq_one_of_le_one {s : ℝ} (hs : s ≤ 1) : radialBumpStep s = 1 := by
  rw [radialBumpStep, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private theorem radialBumpStep_eq_zero_of_three_le {s : ℝ} (hs : 3 ≤ s) : radialBumpStep s = 0 := by
  rw [radialBumpStep, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private theorem exists_bound_deriv_radialBumpStep :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s : ℝ, ‖deriv radialBumpStep s‖ ≤ L := by
  obtain ⟨L₀, hL₀⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  refine ⟨max (L₀ / 2) 0, le_max_right _ _, fun s ↦ ?_⟩
  have h1 : HasDerivAt (fun x : ℝ ↦ (x - 1) / 2) (1 / 2) s := by
    simpa using ((hasDerivAt_id s).sub_const 1).div_const 2
  have hd : HasDerivAt radialBumpStep
      (-(deriv Real.smoothTransition ((s - 1) / 2) * (1 / 2))) s :=
    h1.smoothTransition.const_sub 1
  rw [hd.deriv, norm_neg, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact (mul_le_mul_of_nonneg_right (hL₀ _) (by norm_num)).trans
    ((div_eq_mul_one_div L₀ 2).symm.trans_le (le_max_left _ _))

variable (I) in
private def radialSewCutoff (p : M) (R δ : ℝ) (x : M) : ℝ := by
  classical
  exact if hx : 0 < δ ∧ 2 * δ < R ∧ x ∈ riemannianExp I M p '' Metric.ball 0 (2 * δ) then
    radialBumpStep (‖riemannianLog I M p (Metric.ball 0 R) x‖ ^ 2 / δ ^ 2)
  else 0

omit [I.Boundaryless] [T2Space M] in
variable (I) in
private theorem radialSewCutoff_nonneg (p : M) (R δ : ℝ) (x : M) :
    0 ≤ radialSewCutoff I p R δ x := by
  classical dsimp [radialSewCutoff]; split_ifs
  · exact radialBumpStep_nonneg _
  · exact le_rfl

omit [I.Boundaryless] [T2Space M] in
variable (I) in
private theorem radialSewCutoff_le_one (p : M) (R δ : ℝ) (x : M) :
    radialSewCutoff I p R δ x ≤ 1 := by
  classical dsimp [radialSewCutoff]; split_ifs
  · exact radialBumpStep_le_one _
  · exact zero_le_one

omit [I.Boundaryless] [T2Space M] in
private theorem radialSewCutoff_eq_one_of_mem_closedBall {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {δ : ℝ} (hδ : 0 < δ) (hδR : 2 * δ < R) {x : M}
    (hx : x ∈ riemannianExp I M p '' Metric.closedBall (0 : TangentSpace I p) δ) :
    radialSewCutoff I p R δ x = 1 := by
  classical
  obtain ⟨v, hv, rfl⟩ := hx
  have hv_ball2 : v ∈ Metric.ball (0 : TangentSpace I p) (2 * δ) := by
    rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hv]
  have hvR := Metric.ball_subset_ball hδR.le hv_ball2
  have hlog_v : riemannianLog I M p (Metric.ball 0 R) (riemannianExp I M p v) = v :=
    h.isNormalDomain.injOn (riemannianLog_mem (mem_image_of_mem _ hvR)) hvR
      (riemannianExp_riemannianLog (mem_image_of_mem _ hvR))
  rw [radialSewCutoff, dite_eq_left ⟨hδ, hδR, mem_image_of_mem _ hv_ball2⟩, hlog_v]
  apply radialBumpStep_eq_one_of_le_one; rw [div_le_one (pow_pos hδ 2)]
  exact sq_le_sq' (by linarith [norm_nonneg v, mem_closedBall_zero_iff.mp hv])
    (mem_closedBall_zero_iff.mp hv)

omit [I.Boundaryless] [T2Space M] in
private theorem radialSewCutoff_eq_zero_of_notMem_sqrt3 {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {δ : ℝ} (hδ : 0 < δ) (hδR : 2 * δ < R) {x : M}
    (hx : x ∉ riemannianExp I M p '' Metric.closedBall (0 : TangentSpace I p) (Real.sqrt 3 * δ)) :
    radialSewCutoff I p R δ x = 0 := by
  classical
  dsimp [radialSewCutoff]; split_ifs with hmem
  · obtain ⟨v, hv, rfl⟩ := hmem.2.2
    have hvR := Metric.ball_subset_ball hδR.le hv
    have hlog_v : riemannianLog I M p (Metric.ball 0 R) (riemannianExp I M p v) = v :=
      h.isNormalDomain.injOn (riemannianLog_mem (mem_image_of_mem _ hvR)) hvR
        (riemannianExp_riemannianLog (mem_image_of_mem _ hvR))
    rw [hlog_v]
    apply radialBumpStep_eq_zero_of_three_le; rw [le_div_iff₀ (pow_pos hδ 2)]
    have hgt : Real.sqrt 3 * δ ≤ ‖v‖ := not_lt.mp fun hlt ↦
      hx ⟨v, mem_closedBall_zero_iff.mpr hlt.le, rfl⟩
    calc 3 * δ ^ 2 = (Real.sqrt 3 * δ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
      _ ≤ ‖v‖ ^ 2 := by gcongr
  · rfl

private theorem isClosed_riemannianExp_closedBall_sqrt3 {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {δ : ℝ} (hδ : 0 < δ) (hδR : 2 * δ < R) :
    IsClosed (riemannianExp I M p '' Metric.closedBall (0 : TangentSpace I p) (Real.sqrt 3 * δ)) ∧
      riemannianExp I M p '' Metric.closedBall (0 : TangentSpace I p) (Real.sqrt 3 * δ) ⊆
        riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) (2 * δ) := by
  have hsqrt3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsub_ball : Metric.closedBall (0 : TangentSpace I p) (Real.sqrt 3 * δ) ⊆
      Metric.ball (0 : TangentSpace I p) (2 * δ) := Metric.closedBall_subset_ball (by nlinarith)
  have hcomp : IsCompact (riemannianExp I M p ''
      Metric.closedBall (0 : TangentSpace I p) (Real.sqrt 3 * δ)) :=
    isCompact_riemannianExp_image_closedBall p
      (hsub_ball.trans ((Metric.ball_subset_ball hδR.le).trans h.isNormalDomain.subset_expDomain))
  exact ⟨hcomp.isClosed, image_mono hsub_ball⟩

private theorem contMDiff_radialSewCutoff {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) (δ : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ (radialSewCutoff I p R δ) := by
  by_cases hcond : 0 < δ ∧ 2 * δ < R
  · rcases hcond with ⟨hδ, hδR⟩
    have hV1 : IsOpen (riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) (2 * δ)) :=
      (h.isNormalDomain.ball (Metric.ball_subset_ball hδR.le) (by positivity)).isOpen_image
    have hcl := isClosed_riemannianExp_closedBall_sqrt3 h hδ hδR
    intro x₀
    by_cases hx₁ : x₀ ∈ riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) (2 * δ)
    · have hlog : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) ∞
          (riemannianLog I M p (Metric.ball 0 R)) x₀ :=
        h.isNormalDomain.contMDiffOn_riemannianLog.contMDiffAt
          (h.isNormalDomain.isOpen_image.mem_nhds (image_mono (Metric.ball_subset_ball hδR.le) hx₁))
      have hnormsq : ContMDiffAt I 𝓘(ℝ) ∞
          (fun x ↦ radialBumpStep (‖riemannianLog I M p (Metric.ball 0 R) x‖ ^ 2 / δ ^ 2)) x₀ := by
        have hcomp : ContMDiffAt I 𝓘(ℝ) ∞
            (fun x ↦ inner ℝ (riemannianLog I M p (Metric.ball 0 R) x)
              (riemannianLog I M p (Metric.ball 0 R) x) / δ ^ 2) x₀ :=
          (contDiff_id.div_const (δ ^ 2)).contMDiff.contMDiffAt.comp x₀
            ((contDiff_id.inner ℝ contDiff_id).contMDiff.contMDiffAt.comp x₀ hlog)
        have hcomp2 : ContMDiffAt I 𝓘(ℝ) ∞
            (fun x ↦ ‖riemannianLog I M p (Metric.ball 0 R) x‖ ^ 2 / δ ^ 2) x₀ := by
          simpa only [real_inner_self_eq_norm_sq] using hcomp
        exact contDiff_radialBumpStep.contMDiff.contMDiffAt.comp x₀ hcomp2
      refine hnormsq.congr_of_eventuallyEq ?_
      filter_upwards [hV1.mem_nhds hx₁] with x hx
      classical dsimp [radialSewCutoff]; rw [ite_eq_left ⟨hδ, hδR, hx⟩]
    · have hx₂ : x₀ ∈ (riemannianExp I M p ''
          Metric.closedBall (0 : TangentSpace I p) (Real.sqrt 3 * δ))ᶜ := fun hc ↦ hx₁ (hcl.2 hc)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hcl.1.isOpen_compl.mem_nhds hx₂] with x hx
      exact radialSewCutoff_eq_zero_of_notMem_sqrt3 h hδ hδR hx
  · have hzero : radialSewCutoff I p R δ = fun _ ↦ 0 := funext fun x ↦ by
      classical dsimp [radialSewCutoff]; exact dite_eq_right fun hc ↦ hcond ⟨hc.1, hc.2.1⟩
    rw [hzero]; exact contMDiff_const

private def toOpensAux {p : M} (U : Opens M) (hp : p ∈ U) (x : M) : U := by
  classical
  exact if hx : x ∈ U then ⟨x, hx⟩ else ⟨p, hp⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiffAt_toOpensAux {p : M} {U : Opens M} (hp : p ∈ U) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ContMDiffAt I I ∞ (toOpensAux U hp) x₀ ∧
      mfderiv I I (toOpensAux U hp) x₀ =
        (tangentSpaceOpenEquiv (I := I) ⟨x₀, hx₀⟩).symm.toContinuousLinearMap := by
  have hev : Subtype.val ∘ toOpensAux U hp =ᶠ[𝓝 x₀] id := by
    filter_upwards [U.isOpen.mem_nhds hx₀] with x (hx : x ∈ U)
    classical change (if h : x ∈ U then (⟨x, h⟩ : U) else ⟨p, hp⟩).1 = x; rw [dite_eq_left hx]
  have hU : ContMDiffAt I I ∞ (toOpensAux U hp) x₀ :=
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1
      (contMDiffAt_id.congr_of_eventuallyEq hev)
  have hcomp := (mfderiv_comp x₀
    ((contMDiff_subtype_val (n := ∞) (toOpensAux U hp x₀)).mdifferentiableAt (by simp))
    (hU.mdifferentiableAt (by simp))).symm.trans (hev.mfderiv_eq.trans (mfderiv_id (I := I)))
  have hto : toOpensAux U hp x₀ = ⟨x₀, hx₀⟩ := by
    classical dsimp [toOpensAux]; exact dite_eq_left hx₀
  refine ⟨hU, ContinuousLinearMap.ext fun v ↦ ?_⟩
  have h1 := DFunLike.congr_fun hcomp v
  change mfderiv I I Subtype.val (toOpensAux U hp x₀) (mfderiv I I (toOpensAux U hp) x₀ v) =
    (tangentSpaceCast I x₀ ((Subtype.val ∘ toOpensAux U hp) x₀)) v at h1
  rw [mfderiv_subtype_val] at h1
  have hcast : ∀ (q : U), q = ⟨x₀, hx₀⟩ →
      (tangentSpaceOpenEquiv (I := I) q) (mfderiv I I (toOpensAux U hp) x₀ v) =
        (tangentSpaceCast I x₀ (q : M)) v →
      (tangentSpaceOpenEquiv (I := I) ⟨x₀, hx₀⟩) (mfderiv I I (toOpensAux U hp) x₀ v) = v := by
    rintro _ rfl hq; exact hq
  apply (tangentSpaceOpenEquiv (I := I) ⟨x₀, hx₀⟩).injective
  exact (hcast (toOpensAux U hp x₀) hto h1).trans
    ((tangentSpaceOpenEquiv (I := I) ⟨x₀, hx₀⟩).apply_symm_apply v).symm

private def sewBilinearSection {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) (δ : ℝ) :
    BilinearSection I E (fun x : M ↦ TangentSpace I x) ℝ ∞ := by
  classical
  let g₀ := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let bFun : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := fun x ↦
    if hx : 0 < δ ∧ 2 * δ < R ∧ x ∈ riemannianExp I M p '' Metric.ball 0 (2 * δ) then
      let hxU : x ∈ U := h.image_subset (Set.image_mono (Metric.ball_subset_ball hx.2.1.le) hx.2.2)
      let gStarAt : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
        (gStar.inner ⟨x, hxU⟩).bilinearComp
          (tangentSpaceOpenEquiv (I := I) ⟨x, hxU⟩).symm.toContinuousLinearMap
          (tangentSpaceOpenEquiv (I := I) ⟨x, hxU⟩).symm.toContinuousLinearMap
      (1 - radialSewCutoff I p R δ x) • g₀.inner x + radialSewCutoff I p R δ x • gStarAt
    else g₀.inner x
  refine ⟨bFun, ?_⟩
  by_cases hcond : 0 < δ ∧ 2 * δ < R
  · rcases hcond with ⟨hδ, hδR⟩
    have hV1 : IsOpen (riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) (2 * δ)) :=
      (h.isNormalDomain.ball (Metric.ball_subset_ball hδR.le) (by positivity)).isOpen_image
    have hcl := isClosed_riemannianExp_closedBall_sqrt3 h hδ hδR
    intro x₀
    by_cases hx₁ : x₀ ∈ riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) (2 * δ)
    · have hx₀U : x₀ ∈ U := h.image_subset (Set.image_mono (Metric.ball_subset_ball hδR.le) hx₁)
      have hfU := (contMDiffAt_toOpensAux (I := I) h.self_mem_opens hx₀U).1
      have hpull := gStar.contMDiffAt_pullback hfU
      have hphi := contMDiff_radialSewCutoff h δ x₀
      have hcomb := (((contMDiffAt_const (c := (1 : ℝ))).sub hphi).smul_section
        (g₀.contMDiff x₀)).add_section (hphi.smul_section hpull)
      refine hcomb.congr_of_eventuallyEq ?_
      filter_upwards [hV1.mem_nhds hx₁] with x hx
      have hxU : x ∈ U := h.image_subset (Set.image_mono (Metric.ball_subset_ball hδR.le) hx)
      have hmfd := (contMDiffAt_toOpensAux (I := I) h.self_mem_opens hxU).2
      have hfUx : toOpensAux U h.self_mem_opens x = ⟨x, hxU⟩ := by
        dsimp [toOpensAux]; exact dite_eq_left hxU
      refine congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x) ?_
      dsimp only [bFun]; rw [dite_eq_left ⟨hδ, hδR, hx⟩]; ext v w
      simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.bilinearComp_apply]
      congr 1; congr 1
      have hpre : ((ContinuousLinearMap.precomp ℝ
          (mfderiv I I (toOpensAux U h.self_mem_opens) x)).comp
          ((gStar.inner (toOpensAux U h.self_mem_opens x)).comp
            (mfderiv I I (toOpensAux U h.self_mem_opens) x))) v w =
          gStar.inner (toOpensAux U h.self_mem_opens x)
            ((tangentSpaceOpenEquiv (I := I) ⟨x, hxU⟩).symm v)
            ((tangentSpaceOpenEquiv (I := I) ⟨x, hxU⟩).symm w) := by
        simp only [ContinuousLinearMap.comp_apply, hmfd]; rfl
      refine Eq.trans ?_ hpre.symm
      generalize hq : toOpensAux U h.self_mem_opens x = q
      rw [hfUx] at hq; subst hq; rfl
    · have hx₂ : x₀ ∈ (riemannianExp I M p ''
          Metric.closedBall (0 : TangentSpace I p) (Real.sqrt 3 * δ))ᶜ := fun hc ↦ hx₁ (hcl.2 hc)
      refine (g₀.contMDiff x₀).congr_of_eventuallyEq ?_
      filter_upwards [hcl.1.isOpen_compl.mem_nhds hx₂] with x hx
      refine congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x) ?_
      dsimp only [bFun]; split_ifs with hmem
      · rw [radialSewCutoff_eq_zero_of_notMem_sqrt3 h hδ hδR hx]
        simp only [sub_zero, one_smul, zero_smul, add_zero]
      · rfl
  · have heq : bFun = g₀.inner := funext fun x ↦ by
      dsimp only [bFun]; exact dite_eq_right fun hc ↦ hcond ⟨hc.1, hc.2.1⟩
    rw [heq]; exact g₀.contMDiff

/-- The smoothly sewn global Riemannian metric `sewMetric h δ`, equal to `gStar` on
`exp_p '' ball 0 δ` and equal to the ambient metric outside `exp_p '' ball 0 (2 * δ)`
(for `0 < δ` with `2 * δ < R`). -/
def sewMetric {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) (δ : ℝ) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) := by
  classical
  let g₀ := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hb_mem : sewBilinearSection h δ ∈
      positiveDefiniteBilinearSections I ∞ E (fun x : M ↦ TangentSpace I x) := by
    rw [mem_positiveDefiniteBilinearSections]
    refine ⟨(mem_symmetricBilinearSections _).2 fun x v w ↦ ?_, fun x v hv ↦ ?_⟩
    · simp only [sewBilinearSection, ContMDiffSection.coeFn_mk]; split_ifs with hmem
      · simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.bilinearComp_apply]
        rw [g₀.symm x v w, gStar.symm _ _ _]
      · exact g₀.symm x v w
    · simp only [sewBilinearSection, ContMDiffSection.coeFn_mk]; split_ifs with hmem
      · have h0 : 0 ≤ radialSewCutoff I p R δ x := radialSewCutoff_nonneg I p R δ x
        have h1 : radialSewCutoff I p R δ x ≤ 1 := radialSewCutoff_le_one I p R δ x
        have hg₀_pos : 0 < g₀.inner x v v := g₀.pos x v hv
        let hxU : x ∈ U :=
          h.image_subset (Set.image_mono (Metric.ball_subset_ball hmem.2.1.le) hmem.2.2)
        let e := (tangentSpaceOpenEquiv (I := I) ⟨x, hxU⟩).symm
        have hgStar_pos : 0 < gStar.inner ⟨x, hxU⟩ (e v) (e v) :=
          gStar.pos ⟨x, hxU⟩ (e v) ((map_ne_zero_iff e e.injective).mpr hv)
        simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.bilinearComp_apply]
        rcases h0.eq_or_lt with h0' | h0'
        · rw [← h0', sub_zero, one_mul, zero_mul, add_zero]; exact hg₀_pos
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h1) hg₀_pos.le)
            (mul_pos h0' hgStar_pos)
      · exact g₀.pos x v hv
  exact ContMDiffRiemannianMetric.ofPositiveDefiniteSection (sewBilinearSection h δ) hb_mem

/-- On `exp_p '' Metric.ball 0 δ`, `sewMetric h δ` agrees identically with `gStar`. -/
theorem sewMetric_eq_gStar_on_ball {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {δ : ℝ} (hδ : 0 < δ) (hδR : 2 * δ < R)
    {x : M} (hx : x ∈ riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) δ)
    (hxU : x ∈ U) (v w : TangentSpace I x) :
    (sewMetric h δ).inner x v w =
      gStar.inner ⟨x, hxU⟩ ((tangentSpaceOpenEquiv (I := I) ⟨x, hxU⟩).symm v)
        ((tangentSpaceOpenEquiv (I := I) ⟨x, hxU⟩).symm w) := by
  classical
  have hx2 : x ∈ riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) (2 * δ) :=
    image_mono (Metric.ball_subset_ball (by linarith)) hx
  have hcut : radialSewCutoff I p R δ x = 1 :=
    radialSewCutoff_eq_one_of_mem_closedBall h hδ hδR (image_mono Metric.ball_subset_closedBall hx)
  simp only [sewMetric, sewBilinearSection,
    ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner, ContMDiffSection.coeFn_mk]
  rw [dite_eq_left ⟨hδ, hδR, hx2⟩, hcut]; simp

/-- Outside `exp_p '' Metric.ball 0 (2 * δ)`, `sewMetric h δ` agrees with the ambient metric. -/
theorem sewMetric_eq_ambient_outside {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {δ : ℝ}
    {x : M} (hx : x ∉ riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) (2 * δ))
    (v w : TangentSpace I x) :
    (sewMetric h δ).inner x v w = inner ℝ v w := by
  classical
  have hnot : ¬(0 < δ ∧ 2 * δ < R ∧
      x ∈ riemannianExp I M p '' Metric.ball 0 (2 * δ)) := fun hc ↦ hx hc.2.2
  simp only [sewMetric, sewBilinearSection,
    ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner, ContMDiffSection.coeFn_mk]
  rw [dite_eq_right hnot, ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

private theorem sewMetric_inner_of_mem_ball2 {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {δ : ℝ} (hδ : 0 < δ) (hδR : 2 * δ < R)
    {x : M} (hx : x ∈ riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) (2 * δ))
    (hxU : x ∈ U) (v w : TangentSpace I x) :
    (sewMetric h δ).inner x v w =
      (1 - radialBumpStep (‖riemannianLog I M p (Metric.ball 0 R) x‖ ^ 2 / δ ^ 2)) *
          inner ℝ v w +
        radialBumpStep (‖riemannianLog I M p (Metric.ball 0 R) x‖ ^ 2 / δ ^ 2) *
          gStar.inner ⟨x, hxU⟩ ((tangentSpaceOpenEquiv (I := I) ⟨x, hxU⟩).symm v)
            ((tangentSpaceOpenEquiv (I := I) ⟨x, hxU⟩).symm w) := by
  classical
  have hcond : 0 < δ ∧ 2 * δ < R ∧ x ∈ riemannianExp I M p '' Metric.ball 0 (2 * δ) :=
    ⟨hδ, hδR, hx⟩
  simp only [sewMetric, sewBilinearSection,
    ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner, ContMDiffSection.coeFn_mk]
  rw [dite_eq_left hcond]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.bilinearComp_apply,
    radialSewCutoff, dite_eq_left hcond,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

end SewingTheorem

section BilinCompDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma opNorm_bilinearComp_le (B : F →L[ℝ] F →L[ℝ] ℝ) (L₁ L₂ : E →L[ℝ] F) :
    ‖B.bilinearComp L₁ L₂‖ ≤ ‖B‖ * ‖L₁‖ * ‖L₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
  calc ‖B (L₁ a) (L₂ b)‖ ≤ ‖B‖ * ‖L₁ a‖ * ‖L₂ b‖ := B.le_opNorm₂ (L₁ a) (L₂ b)
    _ ≤ ‖B‖ * (‖L₁‖ * ‖a‖) * (‖L₂‖ * ‖b‖) := by
        gcongr
        · exact L₁.le_opNorm a
        · exact L₂.le_opNorm b
    _ = ‖B‖ * ‖L₁‖ * ‖L₂‖ * ‖a‖ * ‖b‖ := by ring

private theorem differentiableAt_and_norm_fderiv_bilinearComp_self
    {B : E → (F →L[ℝ] F →L[ℝ] ℝ)} {L : E → (E →L[ℝ] F)} {z : E}
    (hB : DifferentiableAt ℝ B z) (hL : DifferentiableAt ℝ L z) :
    DifferentiableAt ℝ (fun y ↦ (B y).bilinearComp (L y) (L y)) z ∧
      ‖fderiv ℝ (fun y ↦ (B y).bilinearComp (L y) (L y)) z‖ ≤
        ‖fderiv ℝ B z‖ * ‖L z‖ ^ 2 + 2 * ‖B z‖ * ‖L z‖ * ‖fderiv ℝ L z‖ := by
  set B₀ := B z; set B' := fderiv ℝ B z; set L₀ := L z; set L' := fderiv ℝ L z
  let Φ₁ : (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) := LinearMap.mkContinuous
    { toFun := fun X ↦ X.bilinearComp L₀ L₀
      map_add' := fun _ _ ↦ by ext a b; simp [ContinuousLinearMap.bilinearComp_apply]
      map_smul' := fun _ _ ↦ by ext a b; simp [ContinuousLinearMap.bilinearComp_apply] }
    (‖L₀‖ ^ 2) fun X ↦ (opNorm_bilinearComp_le X L₀ L₀).trans_eq (by ring)
  let Φ₂ : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) := LinearMap.mkContinuous
    { toFun := fun M ↦ B₀.bilinearComp M L₀
      map_add' := fun _ _ ↦ by ext a b; simp [ContinuousLinearMap.bilinearComp_apply]
      map_smul' := fun _ _ ↦ by ext a b; simp [ContinuousLinearMap.bilinearComp_apply] }
    (‖B₀‖ * ‖L₀‖) fun M ↦ (opNorm_bilinearComp_le B₀ M L₀).trans_eq (by ring)
  let Φ₃ : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) := LinearMap.mkContinuous
    { toFun := fun M ↦ B₀.bilinearComp L₀ M
      map_add' := fun _ _ ↦ by ext a b; simp [ContinuousLinearMap.bilinearComp_apply]
      map_smul' := fun _ _ ↦ by ext a b; simp [ContinuousLinearMap.bilinearComp_apply] }
    (‖B₀‖ * ‖L₀‖) fun M ↦ (opNorm_bilinearComp_le B₀ L₀ M).trans_eq (by ring)
  let D := Φ₁.comp B' + Φ₂.comp L' + Φ₃.comp L'
  have hD_norm : ‖D‖ ≤ ‖B'‖ * ‖L₀‖ ^ 2 + 2 * ‖B₀‖ * ‖L₀‖ * ‖L'‖ := by
    have h1 : ‖Φ₁.comp B'‖ ≤ ‖L₀‖ ^ 2 * ‖B'‖ := (ContinuousLinearMap.opNorm_comp_le Φ₁ B').trans
      (mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg _))
    have h2 : ‖Φ₂.comp L'‖ ≤ ‖B₀‖ * ‖L₀‖ * ‖L'‖ := (ContinuousLinearMap.opNorm_comp_le Φ₂ L').trans
      (mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg _))
    have h3 : ‖Φ₃.comp L'‖ ≤ ‖B₀‖ * ‖L₀‖ * ‖L'‖ := (ContinuousLinearMap.opNorm_comp_le Φ₃ L').trans
      (mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg _))
    calc ‖Φ₁.comp B' + Φ₂.comp L' + Φ₃.comp L'‖
        ≤ ‖Φ₁.comp B' + Φ₂.comp L'‖ + ‖Φ₃.comp L'‖ :=
          ContinuousLinearMap.opNorm_add_le (Φ₁.comp B' + Φ₂.comp L') (Φ₃.comp L')
      _ ≤ ‖Φ₁.comp B'‖ + ‖Φ₂.comp L'‖ + ‖Φ₃.comp L'‖ :=
          add_le_add (ContinuousLinearMap.opNorm_add_le (Φ₁.comp B') (Φ₂.comp L')) le_rfl
      _ ≤ ‖L₀‖ ^ 2 * ‖B'‖ + ‖B₀‖ * ‖L₀‖ * ‖L'‖ + ‖B₀‖ * ‖L₀‖ * ‖L'‖ :=
          add_le_add (add_le_add h1 h2) h3
      _ = ‖B'‖ * ‖L₀‖ ^ 2 + 2 * ‖B₀‖ * ‖L₀‖ * ‖L'‖ := by ring
  have hD : HasFDerivAt (fun y ↦ (B y).bilinearComp (L y) (L y)) D z := by
    rw [hasFDerivAt_iff_tendsto]
    have hrem : ∀ y : E,
        (B y).bilinearComp (L y) (L y) - B₀.bilinearComp L₀ L₀ - D (y - z) =
        (B y - B z - B' (y - z)).bilinearComp L₀ L₀ +
          B₀.bilinearComp (L y - L z - L' (y - z)) L₀ +
          B₀.bilinearComp L₀ (L y - L z - L' (y - z)) +
          (B y - B z).bilinearComp (L y) (L y - L z) +
          (B y - B z).bilinearComp (L y - L z) L₀ +
          B₀.bilinearComp (L y - L z) (L y - L z) := by
      intro y; ext a b
      simp only [D, Φ₁, Φ₂, Φ₃, add_apply, ContinuousLinearMap.comp_apply,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, sub_apply,
        ContinuousLinearMap.bilinearComp_apply, map_sub]; abel
    have hB_le : ∀ y : E, ‖y - z‖⁻¹ * ‖B y - B z‖ ≤
        ‖y - z‖⁻¹ * ‖B y - B z - B' (y - z)‖ + ‖B'‖ := by
      intro y
      have h1 : ‖B y - B z‖ ≤ ‖B y - B z - B' (y - z)‖ + ‖B'‖ * ‖y - z‖ :=
        (norm_le_insert' (B y - B z) (B' (y - z))).trans
          ((add_comm _ _).trans_le (add_le_add_right (B'.le_opNorm _) _))
      calc ‖y - z‖⁻¹ * ‖B y - B z‖
          ≤ ‖y - z‖⁻¹ * (‖B y - B z - B' (y - z)‖ + ‖B'‖ * ‖y - z‖) := by gcongr
        _ = ‖y - z‖⁻¹ * ‖B y - B z - B' (y - z)‖ + ‖B'‖ * (‖y - z‖⁻¹ * ‖y - z‖) := by ring
        _ ≤ ‖y - z‖⁻¹ * ‖B y - B z - B' (y - z)‖ + ‖B'‖ * 1 := by
            gcongr; by_cases h0 : ‖y - z‖ = 0 <;> simp [h0]
        _ = ‖y - z‖⁻¹ * ‖B y - B z - B' (y - z)‖ + ‖B'‖ := by ring
    have hL_le : ∀ y : E, ‖y - z‖⁻¹ * ‖L y - L z‖ ≤
        ‖y - z‖⁻¹ * ‖L y - L z - L' (y - z)‖ + ‖L'‖ := by
      intro y
      have h1 : ‖L y - L z‖ ≤ ‖L y - L z - L' (y - z)‖ + ‖L'‖ * ‖y - z‖ :=
        (norm_le_insert' (L y - L z) (L' (y - z))).trans
          ((add_comm _ _).trans_le (add_le_add_right (L'.le_opNorm _) _))
      calc ‖y - z‖⁻¹ * ‖L y - L z‖
          ≤ ‖y - z‖⁻¹ * (‖L y - L z - L' (y - z)‖ + ‖L'‖ * ‖y - z‖) := by gcongr
        _ = ‖y - z‖⁻¹ * ‖L y - L z - L' (y - z)‖ + ‖L'‖ * (‖y - z‖⁻¹ * ‖y - z‖) := by ring
        _ ≤ ‖y - z‖⁻¹ * ‖L y - L z - L' (y - z)‖ + ‖L'‖ * 1 := by
            gcongr; by_cases h0 : ‖y - z‖ = 0 <;> simp [h0]
        _ = ‖y - z‖⁻¹ * ‖L y - L z - L' (y - z)‖ + ‖L'‖ := by ring
    have hB_t := hasFDerivAt_iff_tendsto.mp hB.hasFDerivAt
    have hL_t := hasFDerivAt_iff_tendsto.mp hL.hasFDerivAt
    have hL_c : Tendsto (fun y ↦ ‖L y - L z‖) (𝓝 z) (𝓝 0) := by
      simpa using (hL.continuousAt.tendsto.sub (tendsto_const_nhds (x := L z))).norm
    have hL_n : Tendsto (fun y ↦ ‖L y‖) (𝓝 z) (𝓝 ‖L₀‖) := hL.continuousAt.tendsto.norm
    have hB_r := hB_t.add (tendsto_const_nhds (x := ‖B'‖))
    have hL_r := hL_t.add (tendsto_const_nhds (x := ‖L'‖))
    let gBound : E → ℝ := fun y ↦
      (‖y - z‖⁻¹ * ‖B y - B z - B' (y - z)‖) * ‖L₀‖ ^ 2 +
        ‖B₀‖ * (‖y - z‖⁻¹ * ‖L y - L z - L' (y - z)‖) * ‖L₀‖ +
        ‖B₀‖ * ‖L₀‖ * (‖y - z‖⁻¹ * ‖L y - L z - L' (y - z)‖) +
        (‖y - z‖⁻¹ * ‖B y - B z - B' (y - z)‖ + ‖B'‖) * ‖L y‖ * ‖L y - L z‖ +
        (‖y - z‖⁻¹ * ‖B y - B z - B' (y - z)‖ + ‖B'‖) * ‖L y - L z‖ * ‖L₀‖ +
        ‖B₀‖ * (‖y - z‖⁻¹ * ‖L y - L z - L' (y - z)‖ + ‖L'‖) * ‖L y - L z‖
    refine squeeze_zero (g := gBound) (fun _ ↦ by positivity) (fun y ↦ ?_) ?_
    · rw [hrem y]
      have htri : ‖(B y - B z - B' (y - z)).bilinearComp L₀ L₀ +
            B₀.bilinearComp (L y - L z - L' (y - z)) L₀ +
            B₀.bilinearComp L₀ (L y - L z - L' (y - z)) +
            (B y - B z).bilinearComp (L y) (L y - L z) +
            (B y - B z).bilinearComp (L y - L z) L₀ +
            B₀.bilinearComp (L y - L z) (L y - L z)‖ ≤
          ‖B y - B z - B' (y - z)‖ * ‖L₀‖ ^ 2 + ‖B₀‖ * ‖L y - L z - L' (y - z)‖ * ‖L₀‖ +
            ‖B₀‖ * ‖L₀‖ * ‖L y - L z - L' (y - z)‖ + ‖B y - B z‖ * ‖L y‖ * ‖L y - L z‖ +
            ‖B y - B z‖ * ‖L y - L z‖ * ‖L₀‖ + ‖B₀‖ * ‖L y - L z‖ * ‖L y - L z‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add ((opNorm_bilinearComp_le _ _ _).trans_eq (by ring))
              (opNorm_bilinearComp_le _ _ _))) (opNorm_bilinearComp_le _ _ _)))
            (opNorm_bilinearComp_le _ _ _))) (opNorm_bilinearComp_le _ _ _)))
          (opNorm_bilinearComp_le _ _ _))
      have hBr := hB_le y; have hLr := hL_le y
      calc ‖y - z‖⁻¹ * ‖(B y - B z - B' (y - z)).bilinearComp L₀ L₀ +
              B₀.bilinearComp (L y - L z - L' (y - z)) L₀ +
              B₀.bilinearComp L₀ (L y - L z - L' (y - z)) +
              (B y - B z).bilinearComp (L y) (L y - L z) +
              (B y - B z).bilinearComp (L y - L z) L₀ +
              B₀.bilinearComp (L y - L z) (L y - L z)‖
          ≤ ‖y - z‖⁻¹ * (‖B y - B z - B' (y - z)‖ * ‖L₀‖ ^ 2 +
              ‖B₀‖ * ‖L y - L z - L' (y - z)‖ * ‖L₀‖ +
              ‖B₀‖ * ‖L₀‖ * ‖L y - L z - L' (y - z)‖ +
              ‖B y - B z‖ * ‖L y‖ * ‖L y - L z‖ +
              ‖B y - B z‖ * ‖L y - L z‖ * ‖L₀‖ +
              ‖B₀‖ * ‖L y - L z‖ * ‖L y - L z‖) := by gcongr
        _ = (‖y - z‖⁻¹ * ‖B y - B z - B' (y - z)‖) * ‖L₀‖ ^ 2 +
              ‖B₀‖ * (‖y - z‖⁻¹ * ‖L y - L z - L' (y - z)‖) * ‖L₀‖ +
              ‖B₀‖ * ‖L₀‖ * (‖y - z‖⁻¹ * ‖L y - L z - L' (y - z)‖) +
              (‖y - z‖⁻¹ * ‖B y - B z‖) * ‖L y‖ * ‖L y - L z‖ +
              (‖y - z‖⁻¹ * ‖B y - B z‖) * ‖L y - L z‖ * ‖L₀‖ +
              ‖B₀‖ * (‖y - z‖⁻¹ * ‖L y - L z‖) * ‖L y - L z‖ := by ring
        _ ≤ gBound y := by dsimp only [gBound]; gcongr
    · simpa only [gBound, zero_mul, mul_zero, add_zero] using
        (((((hB_t.mul_const _).add ((tendsto_const_nhds.mul hL_t).mul_const _)).add
          (tendsto_const_nhds.mul hL_t)).add ((hB_r.mul hL_n).mul hL_c)).add
          ((hB_r.mul hL_c).mul_const _)).add ((tendsto_const_nhds.mul hL_r).mul hL_c)
  exact ⟨hD.differentiableAt, hD.fderiv ▸ hD_norm⟩

end BilinCompDeriv

section SewingConvergence
open Bundle

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **C¹ Metric Sewing Theorem (convergence).** As `δ → 0⁺`, `sewMetric h δ` converges to the
ambient metric `g₀` in the chart `C¹` topology `chartCkTopology 1`. -/
theorem tendsto_sewMetric_chartC1 {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) :
    let _ := Bundle.ContMDiffRiemannianMetric.chartCkTopology (I := I) (M := M) 1
    Tendsto (sewMetric h) (𝓝[>] 0)
      (𝓝 (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x))) := by
  let _ := Bundle.ContMDiffRiemannianMetric.chartCkTopology (I := I) (M := M) 1
  rw [Bundle.ContMDiffRiemannianMetric.tendsto_chartCk_iff]
  intro x₀ m hm K hKt hK
  let g₀ := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hm1 : m = 0 ∨ m = 1 := by
    have : m ≤ 1 := by exact_mod_cast hm
    omega
  have h34 : 0 < 3 * R / 4 := div_pos (mul_pos (by norm_num) h.pos) (by norm_num)
  have h34_lt : 3 * R / 4 < R := (div_lt_iff₀ (by norm_num)).mpr (by linarith only [h.pos])
  have h12_lt : R / 2 < R := half_lt_self h.pos
  have h12_34 : R / 2 < 3 * R / 4 :=
    (div_lt_div_iff₀ (by norm_num) (by norm_num)).mpr (by linarith only [h.pos])
  let V : Set E := (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹'
    (riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) (3 * R / 4))
  have hV_open : IsOpen V :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
      (h.isNormalDomain.ball (Metric.ball_subset_ball h34_lt.le) h34).isOpen_image
  let B₀ : Set M := riemannianExp I M p '' Metric.closedBall (0 : TangentSpace I p) (R / 2)
  have hB₀_comp : IsCompact B₀ := isCompact_riemannianExp_image_closedBall p
    ((Metric.closedBall_subset_ball h12_lt).trans h.isNormalDomain.subset_expDomain)
  let K_B : Set E := K ∩ (extChartAt I x₀).symm ⁻¹' B₀
  have hKB_sub : K_B ⊆ V := fun z hz ↦ by
    refine ⟨hKt hz.1, ?_⟩
    obtain ⟨v, hv, heqv⟩ := hz.2
    exact ⟨v, Metric.closedBall_subset_ball h12_34 hv, heqv⟩
  have hKB_comp : IsCompact K_B :=
    IsCompact.of_isClosed_subset hK
      (((continuousOn_extChartAt_symm x₀).mono hKt).preimage_isClosed_of_isClosed
        hK.isClosed hB₀_comp.isClosed) inter_subset_left
  let τ : E → TangentSpace I p := fun z ↦
    riemannianLog I M p (Metric.ball (0 : TangentSpace I p) R) ((extChartAt I x₀).symm z)
  have hτ_cd : ContDiffOn ℝ ∞ τ V := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine h.isNormalDomain.contMDiffOn_riemannianLog.comp (n := ∞)
      ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left) ?_
    intro z hz; exact image_mono (Metric.ball_subset_ball h34_lt.le) hz.2
  have hDτ_cont : ContinuousOn (fderiv ℝ τ) V :=
    (hτ_cd.fderiv_of_isOpen hV_open (m := ∞) (by simp)).continuousOn
  have hD2τ_cont : ContinuousOn (fderiv ℝ (fderiv ℝ τ)) V :=
    (hτ_cd.fderiv_of_isOpen hV_open (m := ∞) (by simp)).continuousOn_fderiv_of_isOpen
      hV_open (by decide)
  obtain ⟨M₁₀, hM₁₀⟩ := hKB_comp.exists_bound_of_continuousOn (hDτ_cont.mono hKB_sub)
  obtain ⟨M₂₀, hM₂₀⟩ := hKB_comp.exists_bound_of_continuousOn (hD2τ_cont.mono hKB_sub)
  let M₁ : ℝ := max M₁₀ 1
  let M₂ : ℝ := max M₂₀ 0
  have hM₁ : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM₂ : 0 ≤ M₂ := le_max_right _ _
  obtain ⟨C, hC, hsec_bound⟩ := exists_secondOrder_bound_normalCoordMetricDiff h
    (half_pos h.pos) (half_lt_self h.pos)
  obtain ⟨Lψ, hLψ, hLψ_bound⟩ := exists_bound_deriv_radialBumpStep
  obtain ⟨D, hD_eq⟩ : ∃ D : E → (E →L[ℝ] E →L[ℝ] ℝ),
      D = fun z ↦ -((normalCoordMetricDiff h (τ z)).bilinearComp (fderiv ℝ τ z) (fderiv ℝ τ z)) :=
    ⟨_, rfl⟩
  have hformula : ∀ {δ : ℝ} (hδ : 0 < δ) (hδR : 2 * δ < R) {z : E} (hz : z ∈ V),
      (sewMetric h δ).toNondegenerateMetric.chartMetric x₀ z -
        g₀.toNondegenerateMetric.chartMetric x₀ z =
        radialBumpStep (‖τ z‖ ^ 2 / δ ^ 2) • D z := by
    intro δ hδ hδR z hz
    have hz_img : (extChartAt I x₀).symm z ∈
        riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) R :=
      image_mono (Metric.ball_subset_ball h34_lt.le) hz.2
    have hτz_ball : τ z ∈ Metric.ball (0 : TangentSpace I p) R := riemannianLog_mem hz_img
    have hexp_τz : riemannianExp I M p (τ z) = (extChartAt I x₀).symm z :=
      riemannianExp_riemannianLog hz_img
    have hsymm_eq : ∀ u : E,
        (trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) u =
          mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (τ z) (fderiv ℝ τ z u) := by
      intro u
      have hbase : (extChartAt I x₀).symm z ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
        simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I] using
          (extChartAt I x₀).map_target hz.1
      rw [← Trivialization.symmL_apply (R := ℝ) _ hbase,
        TangentBundle.symmL_trivializationAt (by simpa only [TangentBundle.trivializationAt_baseSet]
          using hbase),
        (extChartAt I x₀).right_inv hz.1, I.range_eq_univ, mfderivWithin_univ]
      have hev : (extChartAt I x₀).symm =ᶠ[𝓝 z] riemannianExp I M p ∘ τ :=
        Filter.eventually_of_mem (hV_open.mem_nhds hz) fun y hy ↦
          (riemannianExp_riemannianLog (image_mono (Metric.ball_subset_ball h34_lt.le) hy.2)).symm
      have hd_τ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I p) τ z :=
        ((hτ_cd.contDiffAt (hV_open.mem_nhds hz)).differentiableAt (by decide)).mdifferentiableAt
      have hd_exp : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (τ z) :=
        (contMDiffAt_riemannianExp (h.isNormalDomain.subset_expDomain hτz_ball)).mdifferentiableAt
          (by decide)
      have h1 := DFunLike.congr_fun (hev.mfderiv_eq.trans (mfderiv_comp z hd_exp hd_τ)) u
      change mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm z u =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (τ z)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I p) τ z u) at h1
      have hτ_mfd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I p) τ z u = fderiv ℝ τ z u := by
        rw [mfderiv_eq_fderiv]; rfl
      rwa [hτ_mfd] at h1
    by_cases h2δ : ‖τ z‖ < 2 * δ
    · have hzt : z ∈ (extChartAt I x₀).target := hz.1
      have hy2 : (extChartAt I x₀).symm z ∈
          riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) (2 * δ) :=
        ⟨τ z, mem_ball_zero_iff.mpr h2δ, hexp_τz⟩
      have hzU : (extChartAt I x₀).symm z ∈ U := hexp_τz ▸ h.mem_opens hτz_ball
      ext u w; simp only [sub_apply]
      rw [(sewMetric h δ).toNondegenerateMetric.chartMetric_apply hzt,
        g₀.toNondegenerateMetric.chartMetric_apply hzt,
        ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
        ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
        sewMetric_inner_of_mem_ball2 h hδ hδR hy2 hzU]
      dsimp only [g₀]
      rw [ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
      simp only [hD_eq, smul_apply, smul_eq_mul, neg_apply,
        ContinuousLinearMap.bilinearComp_apply, hsymm_eq, normalCoordMetricDiff_apply h hτz_ball]
      rw [show (⟨(extChartAt I x₀).symm z, hzU⟩ : U) =
          ⟨riemannianExp I M p (τ z), h.mem_opens hτz_ball⟩ from Subtype.ext hexp_τz.symm]
      revert hexp_τz; generalize (extChartAt I x₀).symm z = q; rintro rfl
      have h_in : ∀ (v₁ v₂ : TangentSpace I (riemannianExp I M p (τ z))),
          ⟪v₁, v₂⟫_ℝ = (RiemannianBundle.g (E := fun y : M ↦ TangentSpace I y)).inner
            (riemannianExp I M p (τ z)) v₁ v₂ := fun _ _ ↦ rfl
      have hlog_τz : riemannianLog I M p (Metric.ball 0 R) (riemannianExp I M p (τ z)) = τ z :=
        h.isNormalDomain.injOn (riemannianLog_mem (mem_image_of_mem _ hτz_ball)) hτz_ball
          (riemannianExp_riemannianLog (mem_image_of_mem _ hτz_ball))
      rw [h_in, hlog_τz]; ring
    · have hnot : (extChartAt I x₀).symm z ∉
          riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) (2 * δ) := by
        rintro ⟨v, hv2, hveq⟩
        have hv_eq : v = τ z := h.isNormalDomain.injOn
          (Metric.ball_subset_ball hδR.le hv2) hτz_ball (hveq.trans hexp_τz.symm)
        rw [hv_eq] at hv2; exact h2δ (mem_ball_zero_iff.mp hv2)
      have h3 : 3 ≤ ‖τ z‖ ^ 2 / δ ^ 2 := by
        rw [le_div_iff₀ (pow_pos hδ 2)]
        have hle : 2 * δ ≤ ‖τ z‖ := not_lt.mp h2δ
        calc 3 * δ ^ 2 ≤ 4 * δ ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg δ)
          _ = (2 * δ) ^ 2 := by ring
          _ ≤ ‖τ z‖ ^ 2 := sq_le_sq' (by linarith only [hle, hδ, norm_nonneg (τ z)]) hle
      rw [radialBumpStep_eq_zero_of_three_le h3, zero_smul]
      ext u w; simp only [sub_apply]
      rw [(sewMetric h δ).toNondegenerateMetric.chartMetric_apply hz.1,
        g₀.toNondegenerateMetric.chartMetric_apply hz.1]
      simp only [g₀, ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
        sewMetric_eq_ambient_outside h hnot,
        ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner, zero_apply]
      exact sub_self (inner ℝ _ _)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  let K₁ : ℝ := 4 * C * M₁ ^ 2
  let K₂ : ℝ := (16 * Lψ * C * M₁ ^ 3 + 2 * C * M₁ ^ 3) + 8 * C * M₁ * M₂ * (R / 4)
  let δ₀ : ℝ := min (R / 4) (min (Real.sqrt (ε / max K₁ 1)) (ε / max K₂ 1))
  have hK1_pos : 0 < max K₁ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK2_pos : 0 < max K₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hδ₀ : 0 < δ₀ := lt_min (div_pos h.pos (by norm_num))
    (lt_min (Real.sqrt_pos.mpr (div_pos hε hK1_pos)) (div_pos hε hK2_pos))
  filter_upwards [(Ioo_mem_nhdsGT hδ₀ : Ioo (0 : ℝ) δ₀ ∈ 𝓝[>] (0 : ℝ))] with δ hδ z hzK
  have hδpos : 0 < δ := hδ.1; have hδlt : δ < R / 4 := hδ.2.trans_le (min_le_left _ _)
  have h4δ : δ * 4 < R := (lt_div_iff₀ (by norm_num)).mp hδlt
  have hδR : 2 * δ < R := by linarith only [h4δ, hδpos]
  have hcl := isClosed_riemannianExp_closedBall_sqrt3 h hδpos hδR
  have hsqrt3_le : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsqrt3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  by_cases hz_ball : (extChartAt I x₀).symm z ∈
      riemannianExp I M p '' Metric.closedBall (0 : TangentSpace I p) (Real.sqrt 3 * δ)
  · obtain ⟨v, hv, heqv⟩ := hz_ball
    have hz_KB : z ∈ K_B := ⟨hzK, v, Metric.closedBall_subset_closedBall
      ((mul_le_mul_of_nonneg_right hsqrt3_le hδpos.le).trans (by linarith only [h4δ, hδpos])) hv,
      heqv⟩
    have hzV : z ∈ V := hKB_sub hz_KB
    have hvR : v ∈ Metric.ball (0 : TangentSpace I p) R :=
      Metric.closedBall_subset_ball (lt_trans (mul_lt_mul_of_pos_right hsqrt3_lt hδpos) hδR) hv
    have hτv : τ z = v := by
      dsimp only [τ]; rw [← heqv]
      exact h.isNormalDomain.injOn (riemannianLog_mem (mem_image_of_mem _ hvR)) hvR
        (riemannianExp_riemannianLog (mem_image_of_mem _ hvR))
    have hτz_le : ‖τ z‖ ≤ Real.sqrt 3 * δ := hτv ▸ mem_closedBall_zero_iff.mp hv
    have hτz_le2 : ‖τ z‖ ≤ 2 * δ := hτz_le.trans (mul_le_mul_of_nonneg_right hsqrt3_le hδpos.le)
    obtain ⟨hN_diff, hN_fderiv⟩ := hsec_bound (τ z) (mem_closedBall_zero_iff.mpr
      ((le_div_iff₀ (by norm_num)).mpr (by linarith only [hτz_le2, h4δ])))
    have hDτz : ‖fderiv ℝ τ z‖ ≤ M₁ := (hM₁₀ z hz_KB).trans (le_max_left _ _)
    have hD2τz : ‖fderiv ℝ (fderiv ℝ τ) z‖ ≤ M₂ := (hM₂₀ z hz_KB).trans (le_max_left _ _)
    have hDz_norm : ‖D z‖ ≤ 4 * C * M₁ ^ 2 * δ ^ 2 := by
      rw [hD_eq, norm_neg]
      have hle : ‖(normalCoordMetricDiff h (τ z)).bilinearComp (fderiv ℝ τ z) (fderiv ℝ τ z)‖ ≤
          ‖normalCoordMetricDiff h (τ z)‖ * ‖fderiv ℝ τ z‖ * ‖fderiv ℝ τ z‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ by
            rw [ContinuousLinearMap.bilinearComp_apply]
            exact ((normalCoordMetricDiff h (τ z)).le_opNorm₂ _ _).trans
              ((mul_le_mul (mul_le_mul_of_nonneg_left ((fderiv ℝ τ z).le_opNorm a) (norm_nonneg _))
                ((fderiv ℝ τ z).le_opNorm b) (norm_nonneg _) (by positivity)).trans_eq (by ring))
      refine hle.trans ((mul_le_mul (mul_le_mul hN_diff hDτz (norm_nonneg _) (by positivity))
        hDτz (norm_nonneg _) (by positivity)).trans ?_)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hτz_le2 2) hC.le) hM₁.le) hM₁.le).trans_eq (by ring)
    have hev_diff : (sewMetric h δ).toNondegenerateMetric.chartMetric x₀ -
        g₀.toNondegenerateMetric.chartMetric x₀ =ᶠ[𝓝 z]
        fun y ↦ radialBumpStep (‖τ y‖ ^ 2 / δ ^ 2) • D y :=
      Filter.eventually_of_mem (hV_open.mem_nhds hzV) fun y hy ↦ hformula hδpos hδR hy
    have hcd_sew := contDiffAt_infty.mp
      (((sewMetric h δ).toNondegenerateMetric.contDiffOn_chartMetric x₀).contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (hKt hzK))) m
    have hcd_g0 := contDiffAt_infty.mp ((g₀.toNondegenerateMetric.contDiffOn_chartMetric
      x₀).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (hKt hzK))) m
    rw [dist_comm, dist_eq_norm, ← iteratedFDeriv_sub_apply hcd_sew hcd_g0,
      (hev_diff.iteratedFDeriv ℝ m).self_of_nhds]
    rcases hm1 with rfl | rfl
    · rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_of_nonneg (radialBumpStep_nonneg _)]
      calc radialBumpStep (‖τ z‖ ^ 2 / δ ^ 2) * ‖D z‖
          ≤ 1 * (4 * C * M₁ ^ 2 * δ ^ 2) := mul_le_mul (radialBumpStep_le_one _) hDz_norm
            (norm_nonneg _) zero_le_one
        _ = K₁ * δ ^ 2 := by ring
        _ ≤ max K₁ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg δ)
        _ < ε := by
          have hδ1 : δ < Real.sqrt (ε / max K₁ 1) :=
            hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          rw [← Real.sqrt_sq hδpos.le] at hδ1
          exact (lt_div_iff₀' hK1_pos).mp ((Real.sqrt_lt_sqrt_iff (sq_nonneg δ)).mp hδ1)
    · rw [norm_iteratedFDeriv_one]
      obtain ⟨u, hu_eq⟩ : ∃ u : E → ℝ, u = fun y ↦ radialBumpStep (‖τ y‖ ^ 2 / δ ^ 2) := ⟨_, rfl⟩
      have hτ_at : ContDiffAt ℝ ∞ τ z := hτ_cd.contDiffAt (hV_open.mem_nhds hzV)
      have hsq_at : HasFDerivAt (fun y ↦ ‖τ y‖ ^ 2 / δ ^ 2)
          ((2 / δ ^ 2) • ((innerSL ℝ (τ z)).comp (fderiv ℝ τ z))) z := by
        have h1 : HasFDerivAt (fun y ↦ ‖τ y‖ ^ 2)
            ((2 : ℝ) • ((innerSL ℝ (τ z)).comp (fderiv ℝ τ z))) z := by
          have hs := (hasStrictFDerivAt_norm_sq (τ z)).hasFDerivAt.comp z
            ((hτ_at.differentiableAt (by decide)).hasFDerivAt)
          refine hs.congr_fderiv (ContinuousLinearMap.ext fun a ↦ ?_); simp [smul_eq_mul]
        simpa [smul_smul, div_eq_mul_inv, mul_comm] using h1.mul_const (δ ^ 2)⁻¹
      have hu_at : HasFDerivAt u (deriv radialBumpStep (‖τ z‖ ^ 2 / δ ^ 2) •
          ((2 / δ ^ 2) • ((innerSL ℝ (τ z)).comp (fderiv ℝ τ z)))) z :=
        hu_eq ▸ ((contDiff_radialBumpStep.differentiable (by decide) _).hasDerivAt).comp_hasFDerivAt
          z hsq_at
      have hcomp_inner : ‖(innerSL ℝ (τ z)).comp (fderiv ℝ τ z)‖ ≤ (2 * δ) * M₁ :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by
          simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
          calc ‖inner ℝ (τ z) (fderiv ℝ τ z y)‖ ≤ ‖τ z‖ * ‖fderiv ℝ τ z y‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ ‖τ z‖ * (‖fderiv ℝ τ z‖ * ‖y‖) :=
                mul_le_mul_of_nonneg_left ((fderiv ℝ τ z).le_opNorm y) (norm_nonneg _)
            _ ≤ (2 * δ) * (M₁ * ‖y‖) := mul_le_mul hτz_le2
                (mul_le_mul_of_nonneg_right hDτz (norm_nonneg y)) (by positivity) (by positivity)
            _ = 2 * δ * M₁ * ‖y‖ := by ring
      have hu_bound : ‖fderiv ℝ u z‖ ≤ 4 * Lψ * M₁ / δ := by
        rw [hu_at.fderiv, norm_smul, norm_smul,
          Real.norm_of_nonneg (div_nonneg zero_le_two (sq_nonneg δ))]
        calc ‖deriv radialBumpStep (‖τ z‖ ^ 2 / δ ^ 2)‖ *
              ((2 / δ ^ 2) * ‖(innerSL ℝ (τ z)).comp (fderiv ℝ τ z)‖)
            ≤ Lψ * ((2 / δ ^ 2) * ((2 * δ) * M₁)) := mul_le_mul (hLψ_bound _)
              (mul_le_mul_of_nonneg_left hcomp_inner (div_nonneg zero_le_two (sq_nonneg δ)))
              (by positivity) hLψ
          _ = (4 * Lψ * M₁ / δ) * (δ / δ) := by ring
          _ = 4 * Lψ * M₁ / δ := by rw [div_self hδpos.ne', mul_one]
      have hF_cdAt : ContDiffAt ℝ ∞ (normalCoordMetricDiff h) (τ z) :=
        (contDiffOn_normalCoordMetricDiff h).contDiffAt (Metric.isOpen_ball.mem_nhds
          (mem_ball_zero_iff.mpr (by linarith only [hτz_le2, hδR])))
      have hF_diff : DifferentiableAt ℝ (fun y ↦ normalCoordMetricDiff h (τ y)) z :=
        (hF_cdAt.differentiableAt (by decide)).comp z (hτ_at.differentiableAt (by decide))
      have hDτ_diff : DifferentiableAt ℝ (fderiv ℝ τ) z :=
        ((hτ_cd.fderiv_of_isOpen hV_open (m := ∞) (by simp)).contDiffAt
          (hV_open.mem_nhds hzV)).differentiableAt (by decide)
      obtain ⟨hBilin_diff, hBilin_bound⟩ :=
        differentiableAt_and_norm_fderiv_bilinearComp_self hF_diff hDτ_diff
      have hFB_norm : ‖normalCoordMetricDiff h (τ z)‖ ≤ 4 * C * δ ^ 2 :=
        hN_diff.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          hτz_le2 2) hC.le).trans_eq (by ring))
      have hDFB_norm : ‖fderiv ℝ (fun y ↦ normalCoordMetricDiff h (τ y)) z‖ ≤ 2 * C * M₁ * δ := by
        change ‖fderiv ℝ (normalCoordMetricDiff h ∘ τ) z‖ ≤ 2 * C * M₁ * δ
        rw [fderiv_comp z (hF_cdAt.differentiableAt (by decide))
          (hτ_at.differentiableAt (by decide))]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul hN_fderiv hDτz (norm_nonneg _) (by positivity)).trans
            ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτz_le2 hC.le) hM₁.le).trans_eq
              (by ring)))
      have hDz_fderiv : ‖fderiv ℝ D z‖ ≤ 2 * C * M₁ ^ 3 * δ + 8 * C * M₁ * M₂ * δ ^ 2 := by
        have hD_fun : D = -fun y ↦ (normalCoordMetricDiff h (τ y)).bilinearComp
            (fderiv ℝ τ y) (fderiv ℝ τ y) := hD_eq
        rw [hD_fun, hBilin_diff.hasFDerivAt.neg.fderiv, norm_neg]
        exact hBilin_bound.trans (add_le_add ((mul_le_mul hDFB_norm (pow_le_pow_left₀
            (norm_nonneg _) hDτz 2) (sq_nonneg _) (by positivity)).trans_eq (by ring))
          ((mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hFB_norm zero_le_two) hDτz
            (norm_nonneg _) (by positivity)) hD2τz (norm_nonneg _) (by positivity)).trans_eq
            (by ring)))
      have hu_le1 : ‖u z‖ ≤ 1 := by
        rw [hu_eq, Real.norm_of_nonneg (radialBumpStep_nonneg _)]; exact radialBumpStep_le_one _
      rw [show (fun y ↦ radialBumpStep (‖τ y‖ ^ 2 / δ ^ 2) • D y) = fun y ↦ u y • D y from
        funext fun y ↦ by rw [hu_eq]]
      change ‖fderiv ℝ (u • D) z‖ < ε
      rw [fderiv_smul hu_at.differentiableAt (hD_eq ▸ hBilin_diff.neg)]
      calc ‖u z • fderiv ℝ D z + (fderiv ℝ u z).smulRight (D z)‖
          ≤ ‖u z • fderiv ℝ D z‖ + ‖(fderiv ℝ u z).smulRight (D z)‖ := norm_add_le _ _
        _ ≤ ‖u z‖ * ‖fderiv ℝ D z‖ + ‖fderiv ℝ u z‖ * ‖D z‖ := by
            rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
        _ ≤ 1 * (2 * C * M₁ ^ 3 * δ + 8 * C * M₁ * M₂ * δ ^ 2) +
              (4 * Lψ * M₁ / δ) * (4 * C * M₁ ^ 2 * δ ^ 2) :=
            add_le_add (mul_le_mul hu_le1 hDz_fderiv (norm_nonneg _) zero_le_one)
              (mul_le_mul hu_bound hDz_norm (norm_nonneg _) (div_nonneg (by positivity) hδpos.le))
        _ = ((16 * Lψ * C * M₁ ^ 3 + 2 * C * M₁ ^ 3) + 8 * C * M₁ * M₂ * δ) * δ := by
            have : (4 * Lψ * M₁ / δ) * (4 * C * M₁ ^ 2 * δ ^ 2) =
                (16 * Lψ * C * M₁ ^ 3 * δ) * (δ / δ) := by ring
            rw [this, div_self hδpos.ne', mul_one]; ring
        _ ≤ K₂ * δ := mul_le_mul_of_nonneg_right
            (add_le_add_right (mul_le_mul_of_nonneg_left hδlt.le (by positivity)) _) hδpos.le
        _ ≤ max K₂ 1 * δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδpos.le
        _ < ε := (lt_div_iff₀' hK2_pos).mp
            (hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  · have hcont_symm : ContinuousAt (extChartAt I x₀).symm z :=
      (continuousOn_extChartAt_symm x₀).continuousAt
        ((isOpen_extChartAt_target x₀).mem_nhds (hKt hzK))
    have hev_eq : (sewMetric h δ).toNondegenerateMetric.chartMetric x₀ =ᶠ[𝓝 z]
        g₀.toNondegenerateMetric.chartMetric x₀ := by
      filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds (hKt hzK),
        hcont_symm.eventually (hcl.1.isOpen_compl.mem_nhds hz_ball)] with y hy hycomp
      ext u w
      rw [(sewMetric h δ).toNondegenerateMetric.chartMetric_apply hy,
        g₀.toNondegenerateMetric.chartMetric_apply hy]
      simp only [g₀, ContMDiffRiemannianMetric.toNondegenerateMetric_apply, sewMetric,
        sewBilinearSection, ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner,
        ContMDiffSection.coeFn_mk]
      split_ifs with hmem
      · rw [radialSewCutoff_eq_zero_of_notMem_sqrt3 h hδpos hδR hycomp]
        simp only [sub_zero, one_smul, zero_smul, add_zero,
          ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
      · rfl
    rw [dist_comm, dist_eq_norm, (hev_eq.iteratedFDeriv ℝ m).self_of_nhds, sub_self, norm_zero]
    exact hε

/-- **Existence form of the C¹ Metric Sewing Theorem.** For every `chartCkTopology 1`-neighborhood
`W` of the ambient metric `g₀`, there exist `δ ∈ Ioo 0 (R / 2)` and a smooth global metric `gTilde`
in `W` agreeing with `gStar` on `exp_p '' ball 0 δ` and with `g₀` outside
`exp_p '' ball 0 (2 * δ)`. -/
theorem exists_sewing_metric_chartC1 {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R)
    {W : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))}
    (hW : let _ := Bundle.ContMDiffRiemannianMetric.chartCkTopology (I := I) (M := M) 1
      W ∈ 𝓝 (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x))) :
    ∃ δ ∈ Ioo (0 : ℝ) (R / 2),
      ∃ gTilde : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
        gTilde ∈ W ∧
        (∀ x ∈ riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) δ,
          ∀ (hxU : x ∈ U) (v w : TangentSpace I x),
            gTilde.inner x v w =
              gStar.inner ⟨x, hxU⟩ ((tangentSpaceOpenEquiv (I := I) ⟨x, hxU⟩).symm v)
                ((tangentSpaceOpenEquiv (I := I) ⟨x, hxU⟩).symm w)) ∧
        (∀ x ∉ riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) (2 * δ),
          ∀ v w : TangentSpace I x, gTilde.inner x v w = inner ℝ v w) := by
  have hev := (tendsto_sewMetric_chartC1 h).eventually hW
  obtain ⟨δ, hδW, hδIoo⟩ :=
    (hev.and (Ioo_mem_nhdsGT (half_pos h.pos) : Ioo (0 : ℝ) (R / 2) ∈ 𝓝[>] (0 : ℝ))).exists
  have h2δ : 2 * δ < R := by
    linarith only [half_lt_self h.pos, (lt_div_iff₀ (by norm_num)).mp hδIoo.2]
  exact ⟨δ, hδIoo, sewMetric h δ, hδW,
    fun x hx hxU v w ↦ sewMetric_eq_gStar_on_ball h hδIoo.1 h2δ hx hxU v w,
    fun x hx v w ↦ sewMetric_eq_ambient_outside h hx v w⟩
end SewingConvergence

/-! ### 2. Normal-Coordinate Pullback Matching Lemma -/

section PullbackMatching
open Bundle

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private def expToOpensLocal (p : M) (U : Opens M) (hp : p ∈ U) (v : TangentSpace I p) : U := by
  classical
  exact if hv : riemannianExp I M p v ∈ U then ⟨riemannianExp I M p v, hv⟩ else ⟨p, hp⟩

/-- **Normal-coordinate pullback matching.** Given smooth finite-dimensional boundaryless Hausdorff
Riemannian manifolds `(M, g)` and `(M', g')`, points `p : M` and `q : M'`, and a linear isometry
`L : T_p M ≃ₗᵢ[ℝ] T_q M'`, pulling back `g'` via `exp_q ∘ L ∘ log_p` produces `R > 0`, an open
neighborhood `U` of `p`, a smooth metric `gStar` on `U` matching `g` radially on `ball 0 R`, and a
Riemannian isometry `F : WithMetric gStar ≃ₘ V` onto an open neighborhood `V` of `q` in `M'`
sending `p` to `q` with differential `L`. -/
theorem exists_matchesRadiallyOnBall_pullback_normalCoords
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [FiniteDimensional ℝ E'] [I'.Boundaryless] [T2Space M'] [IsManifold I' ∞ M']
    [RiemannianBundle (fun y : M' ↦ TangentSpace I' y)]
    [IsContMDiffRiemannianBundle I' ∞ E' (fun y : M' ↦ TangentSpace I' y)]
    (p : M) (q : M') (L : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace I' q) :
    ∃ (R : ℝ) (U : Opens M)
      (gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x))
      (V : Opens M') (hp : p ∈ U) (hq : q ∈ V),
      let _ := instRiemannianBundleOpen (I := I') V
      ∃ F : RiemannianIsometry I I' (WithMetric gStar) V,
        0 < R ∧ MatchesRadiallyOnBall I p U gStar R ∧
        F (WithMetric.toWithMetric gStar ⟨p, hp⟩) = ⟨q, hq⟩ ∧
        (∀ v : TangentSpace I p,
          tangentSpaceOpenEquiv (I := I') ⟨q, hq⟩
            (mfderiv I I' F (WithMetric.toWithMetric gStar ⟨p, hp⟩)
              (mfderiv I I (WithMetric.toWithMetric gStar) ⟨p, hp⟩
                ((tangentSpaceOpenEquiv (I := I) ⟨p, hp⟩).symm v))) = L v) ∧
        IsLocalRiemannianIsometry I I' ((Subtype.val : V → M') ∘ F) := by
  obtain ⟨R₁, hR₁, hN₁⟩ := exists_isNormalDomain_ball (I := I) p
  obtain ⟨R₂, hR₂, hN₂⟩ := exists_isNormalDomain_ball (I := I') q
  let R : ℝ := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  have hNR₁ := hN₁.ball (Metric.ball_subset_ball (min_le_left _ _)) hR
  have hNR₂ := hN₂.ball (Metric.ball_subset_ball (min_le_right _ _)) hR
  let U : Opens M := ⟨riemannianExp I M p '' Metric.ball 0 R, hNR₁.isOpen_image⟩
  let V : Opens M' := ⟨riemannianExp I' M' q '' Metric.ball 0 R, hNR₂.isOpen_image⟩
  have hp : p ∈ U := hNR₁.self_mem_image; have hq : q ∈ V := hNR₂.self_mem_image
  have hlog_exp₁ : ∀ {v : TangentSpace I p}, v ∈ Metric.ball 0 R →
      riemannianLog I M p (Metric.ball 0 R) (riemannianExp I M p v) = v := fun hv ↦
    hNR₁.injOn (riemannianLog_mem (mem_image_of_mem _ hv)) hv
      (riemannianExp_riemannianLog (mem_image_of_mem _ hv))
  have hlog_exp₂ : ∀ {v : TangentSpace I' q}, v ∈ Metric.ball 0 R →
      riemannianLog I' M' q (Metric.ball 0 R) (riemannianExp I' M' q v) = v := fun hv ↦
    hNR₂.injOn (riemannianLog_mem (mem_image_of_mem _ hv)) hv
      (riemannianExp_riemannianLog (mem_image_of_mem _ hv))
  have hmem_to : ∀ x : U,
      L (riemannianLog I M p (Metric.ball 0 R) x.1) ∈ Metric.ball (0 : TangentSpace I' q) R :=
    fun x ↦ by
      rw [mem_ball_zero_iff, L.norm_map]; exact mem_ball_zero_iff.mp (riemannianLog_mem x.2)
  have hmem_inv : ∀ y : V,
      L.symm (riemannianLog I' M' q (Metric.ball 0 R) y.1) ∈ Metric.ball (0 : TangentSpace I p) R :=
    fun y ↦ by
      rw [mem_ball_zero_iff, L.symm.norm_map]; exact mem_ball_zero_iff.mp (riemannianLog_mem y.2)
  let Φ : U ≃ₘ^∞⟮I, I'⟯ V :=
    { toFun := fun x ↦ ⟨riemannianExp I' M' q (L (riemannianLog I M p (Metric.ball 0 R) x.1)),
        ⟨_, hmem_to x, rfl⟩⟩
      invFun := fun y ↦ ⟨riemannianExp I M p (L.symm (riemannianLog I' M' q (Metric.ball 0 R) y.1)),
        ⟨_, hmem_inv y, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext <| by
        change riemannianExp I M p (L.symm (riemannianLog I' M' q (Metric.ball 0 R)
          (riemannianExp I' M' q (L (riemannianLog I M p (Metric.ball 0 R) x.1))))) = x.1
        rw [hlog_exp₂ (hmem_to x), L.symm_apply_apply, riemannianExp_riemannianLog x.2]
      right_inv := fun y ↦ Subtype.ext <| by
        change riemannianExp I' M' q (L (riemannianLog I M p (Metric.ball 0 R)
          (riemannianExp I M p (L.symm (riemannianLog I' M' q (Metric.ball 0 R) y.1))))) = y.1
        rw [hlog_exp₁ (hmem_inv y), L.apply_symm_apply, riemannianExp_riemannianLog y.2]
      contMDiff_toFun := by
        have hinner : ContMDiff I 𝓘(ℝ, TangentSpace I' q) ∞
            (fun x : U ↦ L (riemannianLog I M p (Metric.ball 0 R) x.1)) :=
          L.toContinuousLinearMap.contMDiff.comp
            (hNR₁.contMDiffOn_riemannianLog.comp_contMDiff contMDiff_subtype_val fun x ↦ x.2)
        have hval : ContMDiff I I' ∞ (fun x : U ↦
            riemannianExp I' M' q (L (riemannianLog I M p (Metric.ball 0 R) x.1))) :=
          contMDiffOn_univ.mp ((contMDiffOn_riemannianExp q).comp hinner.contMDiffOn fun x _ ↦
            hNR₂.subset_expDomain (hmem_to x))
        exact fun x ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1 (hval x)
      contMDiff_invFun := by
        have hinner : ContMDiff I' 𝓘(ℝ, TangentSpace I p) ∞
            (fun y : V ↦ L.symm (riemannianLog I' M' q (Metric.ball 0 R) y.1)) :=
          L.symm.toContinuousLinearMap.contMDiff.comp
            (hNR₂.contMDiffOn_riemannianLog.comp_contMDiff contMDiff_subtype_val fun y ↦ y.2)
        have hval : ContMDiff I' I ∞ (fun y : V ↦
            riemannianExp I M p (L.symm (riemannianLog I' M' q (Metric.ball 0 R) y.1))) :=
          contMDiffOn_univ.mp ((contMDiffOn_riemannianExp p).comp hinner.contMDiffOn fun y _ ↦
            hNR₁.subset_expDomain (hmem_inv y))
        exact fun y ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1 (hval y) }
  let g'_V := contMDiffRiemannianMetricOpen (I := I') (n := ∞) V
  let gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x) :=
    g'_V.pullback Φ (Φ.contMDiff.of_le (by simp))
      fun _ ↦ (Φ.isInvertible_mfderiv (by simp)).injective
  let _ : RiemannianBundle (fun y : V ↦ TangentSpace I' y) :=
    instRiemannianBundleOpen (I := I') V
  let F_diffeo : WithMetric gStar ≃ₘ^∞⟮I, I'⟯ V := (WithMetric.diffeomorph gStar ∞).trans Φ
  let F : RiemannianIsometry I I' (WithMetric gStar) V :=
    { toDiffeomorph := F_diffeo
      inner_mfderiv' := fun x v w ↦ by
        have hcomp := mfderiv_comp x (Φ.contMDiff.mdifferentiableAt (by simp))
          ((WithMetric.contMDiff_ofWithMetric (k := ∞)).mdifferentiableAt (by simp))
        have heq : ⇑F_diffeo = Φ ∘ WithMetric.ofWithMetric := funext fun z ↦ by simp [F_diffeo]
        rw [heq, hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          inner_tangentSpace_open, WithMetric.inner_def,
          ← contMDiffRiemannianMetricOpen_inner (I := I') (n := ∞) V (Φ x.ofWithMetric)
            (mfderiv I I' Φ x.ofWithMetric (mfderiv I I WithMetric.ofWithMetric x v))
            (mfderiv I I' Φ x.ofWithMetric (mfderiv I I WithMetric.ofWithMetric x w))]
        exact (ContMDiffRiemannianMetric.pullback_inner
          (contMDiffRiemannianMetricOpen (I := I') (n := ∞) V) Φ (Φ.contMDiff.of_le (by simp))
          (fun _ ↦ (Φ.isInvertible_mfderiv (by simp)).injective) x.ofWithMetric
          (mfderiv I I WithMetric.ofWithMetric x v)
          (mfderiv I I WithMetric.ofWithMetric x w)).symm }
  let ψ_U : TangentSpace I p → U := expToOpensLocal p U hp
  have hψ_U_mem : ∀ {v : TangentSpace I p} (hv : v ∈ Metric.ball (0 : TangentSpace I p) R)
      (hmem : riemannianExp I M p v ∈ U), ψ_U v = ⟨riemannianExp I M p v, hmem⟩ :=
    fun _ hmem ↦ by dsimp [ψ_U, expToOpensLocal]; exact dite_eq_left hmem
  have hψ_U_cd : ContMDiffOn 𝓘(ℝ, TangentSpace I p) I ∞ ψ_U
      (Metric.ball (0 : TangentSpace I p) R) := by
    have hval : ContMDiffOn 𝓘(ℝ, TangentSpace I p) I ∞ (Subtype.val ∘ ψ_U)
        (Metric.ball (0 : TangentSpace I p) R) :=
      ((contMDiffOn_riemannianExp p).mono hNR₁.subset_expDomain).congr
        fun v hv ↦ by simp [hψ_U_mem hv ⟨v, hv, rfl⟩]
    intro v hv; exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1 (hval v hv)
  have hcomp_exp : ∀ {v : TangentSpace I p} (hv : v ∈ Metric.ball (0 : TangentSpace I p) R),
      Subtype.val ∘ Φ ∘ ψ_U =ᶠ[𝓝 v] riemannianExp I' M' q ∘ L := by
    intro v hv; filter_upwards [Metric.isOpen_ball.mem_nhds hv] with y hy
    change (Φ (ψ_U y)).1 = riemannianExp I' M' q (L y); rw [hψ_U_mem hy ⟨y, hy, rfl⟩]
    change riemannianExp I' M' q
      (L (riemannianLog I M p (Metric.ball 0 R) (riemannianExp I M p y))) = _
    rw [hlog_exp₁ hy]
  have hmfderiv_ψ_U : ∀ {v : TangentSpace I p} (hv : v ∈ Metric.ball (0 : TangentSpace I p) R)
      (hmem : riemannianExp I M p v ∈ U) (w : TangentSpace I p),
      HEq (mfderiv 𝓘(ℝ, TangentSpace I p) I ψ_U v w)
        ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, hmem⟩).symm
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w)) := by
    intro v hv hmem w
    have hev_val : Subtype.val ∘ ψ_U =ᶠ[𝓝 v] riemannianExp I M p :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hv) fun y hy ↦ by
        simp [hψ_U_mem hy ⟨y, hy, rfl⟩]
    have h1 := DFunLike.congr_fun
      ((mfderiv_comp v ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        ((hψ_U_cd.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt
          (by simp))).symm.trans hev_val.mfderiv_eq) w
    change mfderiv I I Subtype.val (ψ_U v) (mfderiv 𝓘(ℝ, TangentSpace I p) I ψ_U v w) =
      (tangentSpaceCast I (riemannianExp I M p v) ((Subtype.val ∘ ψ_U) v))
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) at h1
    rw [mfderiv_subtype_val] at h1
    have hcast : ∀ (q : U), q = ⟨riemannianExp I M p v, hmem⟩ →
        (tangentSpaceOpenEquiv (I := I) q) (mfderiv 𝓘(ℝ, TangentSpace I p) I ψ_U v w) =
          (tangentSpaceCast I (riemannianExp I M p v) (q : M))
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) →
        (tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, hmem⟩)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I ψ_U v w) =
          mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w := by rintro _ rfl hq; exact hq
    apply heq_of_eq; apply (tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, hmem⟩).injective
    exact (hcast (ψ_U v) (hψ_U_mem hv hmem) h1).trans
      ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, hmem⟩).apply_symm_apply _).symm
  have hmfderiv_Φ_ψ_U : ∀ {v : TangentSpace I p} (hv : v ∈ Metric.ball (0 : TangentSpace I p) R)
      (w : TangentSpace I p),
      tangentSpaceOpenEquiv (I := I') (Φ (ψ_U v))
        (mfderiv I I' Φ (ψ_U v) (mfderiv 𝓘(ℝ, TangentSpace I p) I ψ_U v w)) =
        mfderiv 𝓘(ℝ, TangentSpace I' q) I' (riemannianExp I' M' q) (L v) (L w) := by
    intro v hv w
    have hψ_at := (hψ_U_cd.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp)
    have hΦ_at : MDifferentiableAt I I' Φ (ψ_U v) := Φ.contMDiff.mdifferentiableAt (by simp)
    have hLv : L v ∈ Metric.ball (0 : TangentSpace I' q) R := by
      rw [mem_ball_zero_iff, L.norm_map]; exact mem_ball_zero_iff.mp hv
    have hexp'_at :
        MDifferentiableAt 𝓘(ℝ, TangentSpace I' q) I' (riemannianExp I' M' q) (L v) :=
      (contMDiffAt_riemannianExp (I := I') (hNR₂.subset_expDomain hLv)).mdifferentiableAt
        (n := ∞) (by decide)
    have hL_md : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace I' q) L v :=
      L.toContinuousLinearMap.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by decide)
    have hL_mfderiv :
        mfderiv 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace I' q) L v = L.toContinuousLinearMap :=
      L.toContinuousLinearMap.hasMFDerivAt.mfderiv
    have h1 := DFunLike.congr_fun
      ((hcomp_exp hv).mfderiv_eq (I := 𝓘(ℝ, TangentSpace I p)) (I' := I')) w
    rw [mfderiv_comp v ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hΦ_at.comp v hψ_at), mfderiv_comp v hΦ_at hψ_at, mfderiv_comp v hexp'_at hL_md,
      hL_mfderiv] at h1
    simp only [mfderiv_subtype_val] at h1; exact h1
  have hlog_self : riemannianLog I M p (Metric.ball 0 R) p = 0 :=
    hNR₁.injOn (riemannianLog_mem hNR₁.self_mem_image) (Metric.mem_ball_self hR)
      ((riemannianExp_riemannianLog hNR₁.self_mem_image).trans (riemannianExp_zero p).symm)
  have hF_mdiff : ∀ x : WithMetric gStar, MDifferentiableAt I I' (F : WithMetric gStar → V) x :=
    fun x ↦ F_diffeo.contMDiff.mdifferentiableAt (by simp)
  have hF_comp : (F : WithMetric gStar → V) ∘ WithMetric.toWithMetric gStar = Φ := funext fun z ↦ by
    change Φ ((WithMetric.diffeomorph gStar ∞) (WithMetric.toWithMetric gStar z)) = Φ z; simp
  refine ⟨R, U, gStar, V, hp, hq, F, hR,
    (matchesRadiallyOnBall_iff p U gStar R).mpr ⟨hR, hNR₁, Subset.rfl, fun v hv hmem w ↦ ?_⟩,
    ?_, ?_, ?_⟩
  · have hψv : ψ_U v = ⟨riemannianExp I M p v, hmem⟩ := hψ_U_mem hv hmem
    have hpull := ContMDiffRiemannianMetric.pullback_inner g'_V Φ (Φ.contMDiff.of_le (by simp))
      (fun _ ↦ (Φ.isInvertible_mfderiv (by simp)).injective) (ψ_U v)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I ψ_U v v) (mfderiv 𝓘(ℝ, TangentSpace I p) I ψ_U v w)
    have hcast : ∀ (q₁ q₂ : U) (hq : q₁ = q₂) (a₁ b₁ : TangentSpace I q₁)
        (a₂ b₂ : TangentSpace I q₂), HEq a₁ a₂ → HEq b₁ b₂ →
        gStar.inner q₁ a₁ b₁ = gStar.inner q₂ a₂ b₂ := by
      rintro q₁ q₂ rfl a₁ b₁ a₂ b₂ ha hb
      rcases heq_iff_eq.mp ha with rfl; rcases heq_iff_eq.mp hb with rfl; rfl
    rw [← hcast (ψ_U v) ⟨riemannianExp I M p v, hmem⟩ hψv _ _ _ _
      (hmfderiv_ψ_U hv hmem v) (hmfderiv_ψ_U hv hmem w), hpull]
    simp only [g'_V, contMDiffRiemannianMetricOpen_inner, hmfderiv_Φ_ψ_U hv]
    have hLv : L v ∈ Metric.ball (0 : TangentSpace I' q) R := by
      rw [mem_ball_zero_iff, L.norm_map]; exact mem_ball_zero_iff.mp hv
    have hΦψ : (Φ (ψ_U v) : M') = riemannianExp I' M' q (L v) := by
      rw [hψv]; change riemannianExp I' M' q
        (L (riemannianLog I M p (Metric.ball 0 R) (riemannianExp I M p v))) = _; rw [hlog_exp₁ hv]
    let y : M' := (Φ (ψ_U v) : M'); have hy : y = riemannianExp I' M' q (L v) := hΦψ
    change (RiemannianBundle.g (E := fun z : M' ↦ TangentSpace I' z)).inner y _ _ = _
    clear_value y; subst hy
    exact (inner_mfderiv_riemannianExp_radial (hNR₂.subset_expDomain hLv)).trans
      (L.inner_map_map v w)
  · rw [← Function.comp_apply (f := (F : WithMetric gStar → V)), hF_comp]; apply Subtype.ext
    change riemannianExp I' M' q (L (riemannianLog I M p (Metric.ball 0 R) p)) = q
    rw [hlog_self, map_zero, riemannianExp_zero]
  · intro v
    have h0 := Metric.mem_ball_self (x := (0 : TangentSpace I p)) hR
    have hmem0 : riemannianExp I M p 0 ∈ U := by simpa only [riemannianExp_zero] using hp
    have hq0_eq : (⟨riemannianExp I M p 0, hmem0⟩ : U) = ⟨p, hp⟩ := by
      ext; exact riemannianExp_zero p
    have hψ0 : ψ_U 0 = ⟨p, hp⟩ := (hψ_U_mem h0 hmem0).trans hq0_eq
    have hΦp : Φ ⟨p, hp⟩ = ⟨q, hq⟩ := Subtype.ext <| by
      change riemannianExp I' M' q (L (riemannianLog I M p (Metric.ball 0 R) p)) = q
      rw [hlog_self, map_zero, riemannianExp_zero]
    have hcomp_F := mfderiv_comp_apply (I := I) (I' := I) (I'' := I') (x := (⟨p, hp⟩ : U))
      (hF_mdiff _) ((WithMetric.contMDiff_toWithMetric (k := ∞)).mdifferentiableAt (by simp))
      ((tangentSpaceOpenEquiv (I := I) ⟨p, hp⟩).symm v)
    rw [hF_comp] at hcomp_F; rw [← hcomp_F]
    have hΦ0 := hmfderiv_Φ_ψ_U h0 v
    rw [map_zero, mfderiv_riemannianExp_apply_zero (I := I') q (L v)] at hΦ0
    have hheq0 := hmfderiv_ψ_U h0 hmem0 v
    rw [mfderiv_riemannianExp_apply_zero (I := I) p v] at hheq0
    have key_all : ∀ (q₁ q₂ : U) (hq₁ : ψ_U 0 = q₁) (hq₂ : q₂ = q₁) (q₃ : V)
        (hq₃ : Φ (ψ_U 0) = q₃),
        HEq (mfderiv 𝓘(ℝ, TangentSpace I p) I ψ_U 0 v)
          ((tangentSpaceOpenEquiv (I := I) q₂).symm v) →
        tangentSpaceOpenEquiv (I := I') q₃
          (mfderiv I I' Φ q₁ ((tangentSpaceOpenEquiv (I := I) q₁).symm v)) = L v := by
      rintro q₁ _ rfl rfl q₃ rfl hheq_ψ; rw [eq_of_heq hheq_ψ] at hΦ0; exact hΦ0
    exact key_all ⟨p, hp⟩ _ hψ0 hq0_eq ⟨q, hq⟩ (by rw [hψ0, hΦp]) hheq0
  · have hcomp_val : ∀ x : WithMetric gStar,
        mfderiv I I' (Subtype.val ∘ (F : WithMetric gStar → V)) x =
          (tangentSpaceOpenEquiv (I := I') (F x)).toContinuousLinearMap.comp
            (mfderiv I I' (F : WithMetric gStar → V) x) := fun x ↦ by
      rw [mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hF_mdiff x), mfderiv_subtype_val]
    refine ⟨(contMDiff_subtype_val (n := ∞)).comp F_diffeo.contMDiff, fun x ↦ ?_, fun x v w ↦ ?_⟩
    · rw [hcomp_val]; exact ContinuousLinearMap.IsInvertible.comp
        ⟨tangentSpaceOpenEquiv (I := I') (F x), rfl⟩ (F_diffeo.isInvertible_mfderiv (by simp))
    · rw [hcomp_val, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      exact (inner_tangentSpace_open V (F x) (mfderiv I I' F x v) (mfderiv I I' F x w)).symm.trans
        (F.inner_mfderiv x v w)
end PullbackMatching
end RiemannianGeometry
end
