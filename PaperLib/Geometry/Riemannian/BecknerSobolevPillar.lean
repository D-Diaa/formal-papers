/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ClosedBallBoundary
public import PaperLib.Geometry.Riemannian.WangConjecture

import PaperLib.Analysis.PDE.BallRobinRegularity
import PaperLib.Analysis.Sobolev.SubcriticalTrace.BallRobinBootstrap
import PaperLib.Geometry.Riemannian.PlanarObataPohozaev
import PaperLib.Geometry.Riemannian.PlanarPFunction
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity

/-!
# Beckner Trace Sobolev Pillar, Two-Dimensional Uniqueness, and Corollaries

Pillar and uniqueness module for the two analytic results underlying Beckner's trace Sobolev
inequality on the flat closed unit ball:

1. **Two-dimensional uniqueness under standard Lean axioms**:
   - `guo_hang_wang_ball_twoDim_uniqueness`: Guo–Hang–Wang (2021) two-dimensional uniqueness on
     `FlatClosedBall 1` (`1 < q`, `0 < lam ≤ 1 / (q - 1)`), proved under standard Lean axioms by
     combining the moderate-exponent (`1 < q ≤ 9`) planar Pohozaev–Obata divergence identity and
     the large-exponent (`2 ≤ q`) planar subharmonic `P`-function maximum principle.
   - `guo_hang_wang_ball_twoDim_eq_const_rpow`: exact constant value `u ≡ lam ^ (1 / (q - 1))`.
2. **Subcritical ball trace Sobolev minimizer and two-dimensional Beckner inequality**:
   - `subcritical_ball_trace_sobolev_minimizer`: Lions (1985) / Gilbarg–Trudinger (1983)
     existence and `C^∞` positive regularity of a minimizer achieving `ballTraceSobolevInf m q lam`
     for `1 ≤ m`, `0 < lam`, and trace-subcritical `q` (`1 < q`, and `q < (m + 1) / (m - 1)`
     when `2 ≤ m`).
   - `ballTraceSobolevInf_eq_mul_roundSphereVolume_twoDim`
   - `beckner_trace_inequality_twoDim`
3. **Additional base-case and sharpness witnesses under standard Lean axioms**:
   - `ballTraceSobolevQuotient_const_rpow`
   - `not_exists_isPositiveHarmonicNonlinearNeumann_of_lam_nonpos` (sharpness of `0 < lam`)
   - `not_const_critical_bubble_sharpness` (sharpness of `q < (m + 1) / (m - 1)` at
     `lam = 1 / (q - 1)`)

## Main declarations

* `TauCeti.Manifold.guo_hang_wang_ball_twoDim_uniqueness`
* `TauCeti.Manifold.subcritical_ball_trace_sobolev_minimizer`
* `TauCeti.Manifold.guo_hang_wang_ball_twoDim_eq_const_rpow`
* `TauCeti.Manifold.ballTraceSobolevInf_eq_mul_roundSphereVolume_twoDim`
* `TauCeti.Manifold.beckner_trace_inequality_twoDim`
* `TauCeti.Manifold.ballTraceSobolevQuotient_const_rpow`
* `TauCeti.Manifold.not_exists_isPositiveHarmonicNonlinearNeumann_of_lam_nonpos`
* `TauCeti.Manifold.not_const_critical_bubble_sharpness`
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function MeasureTheory Metric Module
  PaperLib.Geometry.Riemannian Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Manifold NNReal
  RealInnerProductSpace

namespace TauCeti.Manifold

/-! ### 1. Two-Dimensional Uniqueness and Subcritical Minimizer Pillar -/

section SubcriticalMinimizerHelpers

private lemma isFiniteMeasure_restrict_unitBallOpen (m : ℕ) :
    IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict
      (PaperLib.Sobolev.unitBallOpen m : Set _)) :=
  ⟨by rw [Measure.restrict_apply_univ, PaperLib.Sobolev.coe_unitBallOpen]
      exact measure_ball_lt_top⟩

private lemma norm_mgradient_comp_flatClosedBallVal {m : ℕ}
    {F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {x : FlatClosedBall m}
    (hF : ContDiffAt ℝ 1 F (flatClosedBallVal m x)) :
    ‖mgradient (𝓡∂ (m + 1)) (F ∘ flatClosedBallVal m) x‖ =
      ‖∇ F (flatClosedBallVal m x)‖ := by
  let _ : IsManifold (𝓡∂ (m + 1)) 1 (FlatClosedBall m) :=
    IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  rw [(isLocalRiemannianIsometry_flatClosedBallVal m).norm_mgradient_comp
    ((contMDiffAt_iff_contDiffAt.mpr hF).mdifferentiableAt one_ne_zero)]
  exact norm_mgradient_eq_norm_gradient_of_eq rfl F (flatClosedBallVal m x)

private lemma inner_mgradient_unitOutwardNormal_comp_flatClosedBallVal {m : ℕ}
    {F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {x : FlatClosedBall m}
    (hx : x ∈ (𝓡∂ (m + 1)).boundary (FlatClosedBall m))
    (hF : ContDiffAt ℝ 1 F (flatClosedBallVal m x)) :
    inner ℝ (mgradient (𝓡∂ (m + 1)) (F ∘ flatClosedBallVal m) x) (unitOutwardNormal hx) =
      ⟪∇ F (flatClosedBallVal m x), flatClosedBallVal m x⟫_ℝ := by
  let _ : IsManifold (𝓡∂ (m + 1)) 1 (FlatClosedBall m) :=
    IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have hiso := isLocalRiemannianIsometry_flatClosedBallVal m
  have hmg : NormedSpace.fromTangentSpace (flatClosedBallVal m x)
      (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) F (flatClosedBallVal m x)) =
      ∇ F (flatClosedBallVal m x) := by
    rw [mgradient_eq_gradient_of_eq rfl]; rfl
  rw [← hiso.inner_mfderiv x,
    hiso.mfderiv_mgradient_comp
      ((contMDiffAt_iff_contDiffAt.mpr hF).mdifferentiableAt one_ne_zero),
    inner_tangentSpace_vectorSpace,
    fromTangentSpace_mfderiv_flatClosedBallVal_unitOutwardNormal hx, hmg]

private lemma isPositiveHarmonicNonlinearNeumann_comp_flatClosedBallVal {m : ℕ} {q lam : ℝ}
    {F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hF_smooth : ContDiff ℝ (∞ : ℕ∞ω) F)
    (hF_pos : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, 0 < F y)
    (hF_lap : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, Δ F y = 0)
    (hF_robin : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ⟪∇ F z, (z : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ + lam * F z = (F z) ^ q) :
    IsPositiveHarmonicNonlinearNeumann m (FlatClosedBall m) q lam
      (F ∘ flatClosedBallVal m) := by
  rw [isPositiveHarmonicNonlinearNeumann_iff]
  refine ⟨contMDiff_comp_flatClosedBallVal hF_smooth,
    fun x ↦ hF_pos _ (mem_closedBall_zero_iff.mpr (norm_flatClosedBallVal_le m x)),
    fun x ↦ (laplaceBeltrami_comp_flatClosedBallVal
      ((hF_smooth.of_le (by simp)).contDiffAt)).trans
      (hF_lap _ (mem_closedBall_zero_iff.mpr (norm_flatClosedBallVal_le m x))),
    fun x hx ↦ ?_⟩
  have hz : flatClosedBallVal m x ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    mem_sphere_zero_iff_norm.mpr ((mem_boundary_flatClosedBall_iff m x).mp hx)
  rw [inner_mgradient_unitOutwardNormal_comp_flatClosedBallVal hx
    ((hF_smooth.of_le (by simp)).contDiffAt)]
  exact hF_robin ⟨flatClosedBallVal m x, hz⟩

private lemma quotient_integrals_comp_flatClosedBallVal {m : ℕ} (q : ℝ)
    {F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hF : ContDiff ℝ (∞ : ℕ∞ω) F) :
    (∫ x : FlatClosedBall m, ‖mgradient (𝓡∂ (m + 1)) (F ∘ flatClosedBallVal m) x‖ ^ 2
        ∂TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m) =
      ∫ y in (PaperLib.Sobolev.unitBallOpen m : Set _), ‖∇ F y‖ ^ 2 ∂volume) ∧
    (∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), ((F ∘ flatClosedBallVal m) y.1) ^ 2
        ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) =
      ∫ z, (F z) ^ 2 ∂PaperLib.Sobolev.ballSurfMeas m) ∧
    (∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)),
        |(F ∘ flatClosedBallVal m) y.1| ^ (q + 1)
        ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) =
      ∫ z, |F z| ^ (q + 1) ∂PaperLib.Sobolev.ballSurfMeas m) := by
  have h1 : ∫ x : FlatClosedBall m, ‖mgradient (𝓡∂ (m + 1)) (F ∘ flatClosedBallVal m) x‖ ^ 2
        ∂TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m) =
      ∫ y in (PaperLib.Sobolev.unitBallOpen m : Set _), ‖∇ F y‖ ^ 2 ∂volume := by
    have hpt : ∀ x : FlatClosedBall m,
        ‖mgradient (𝓡∂ (m + 1)) (F ∘ flatClosedBallVal m) x‖ ^ 2 =
          ‖∇ F (flatClosedBallVal m x)‖ ^ 2 := fun x ↦ by
      rw [norm_mgradient_comp_flatClosedBallVal ((hF.of_le (by simp)).contDiffAt)]
    simp_rw [hpt]
    rw [integral_comp_flatClosedBallVal m (fun y ↦ ‖∇ F y‖ ^ 2),
      PaperLib.Sobolev.coe_unitBallOpen]
  have h2 : ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)),
        (F (flatClosedBallVal m y.1)) ^ 2
        ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) =
      ∫ z, (F z) ^ 2 ∂PaperLib.Sobolev.ballSurfMeas m := by
    rw [integral_boundary_flatClosedBall_eq_setIntegral_sphere m (fun z ↦ (F z) ^ 2),
      PaperLib.Sobolev.ballSurfMeas_eq_restrict_sphere]
  have h3 : ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)),
        |F (flatClosedBallVal m y.1)| ^ (q + 1)
        ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) =
      ∫ z, |F z| ^ (q + 1) ∂PaperLib.Sobolev.ballSurfMeas m := by
    rw [integral_boundary_flatClosedBall_eq_setIntegral_sphere m (fun z ↦ |F z| ^ (q + 1)),
      PaperLib.Sobolev.ballSurfMeas_eq_restrict_sphere]
  exact ⟨h1, h2, h3⟩

private def radialClampVec (m : ℕ) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (max ‖y‖ 1)⁻¹ • y

private lemma norm_radialClampVec_le (m : ℕ) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖radialClampVec m y‖ ≤ 1 := by
  have hm_pos : 0 < max ‖y‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [radialClampVec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
  exact (inv_mul_le_iff₀ hm_pos).mpr (by rw [mul_one]; exact le_max_left _ _)

private lemma radialClampVec_of_norm_le {m : ℕ} {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : ‖y‖ ≤ 1) : radialClampVec m y = y := by
  rw [radialClampVec, max_eq_right hy, inv_one, one_smul]

private lemma continuous_radialClampVec (m : ℕ) : Continuous (radialClampVec m) :=
  ((continuous_norm.max continuous_const).inv₀
    fun y ↦ (lt_of_lt_of_le zero_lt_one (le_max_right ‖y‖ 1)).ne').smul continuous_id

private def radialClamp (m : ℕ) (y : EuclideanSpace ℝ (Fin (m + 1))) : FlatClosedBall m :=
  WithMetric.toWithMetric (flatClosedBallMetric m)
    ⟨radialClampVec m y, mem_closedBall_zero_iff.mpr (norm_radialClampVec_le m y)⟩

private lemma continuous_radialClamp (m : ℕ) : Continuous (radialClamp m) :=
  (WithMetric.contMDiff_toWithMetric (g := flatClosedBallMetric m) (k := 0)).continuous.comp
    ((continuous_radialClampVec m).subtype_mk _)

private lemma flatClosedBallVal_radialClamp_of_norm_le {m : ℕ}
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : ‖y‖ ≤ 1) :
    flatClosedBallVal m (radialClamp m y) = y := by
  rw [radialClamp, flatClosedBallVal_toWithMetric]
  exact radialClampVec_of_norm_le hy

private lemma radialClamp_flatClosedBallVal (m : ℕ) (x : FlatClosedBall m) :
    radialClamp m (flatClosedBallVal m x) = x :=
  flatClosedBallVal_injective m
    (flatClosedBallVal_radialClamp_of_norm_le (norm_flatClosedBallVal_le m x))

private lemma contMDiffAt_radialClamp {m : ℕ} {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : ‖y‖ < 1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡∂ (m + 1)) (∞ : ℕ∞ω)
      (radialClamp m) y := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let g₀ : EuclideanSpace ℝ (Fin (m + 1)) →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    fun z ↦ ⟨radialClampVec m z, mem_closedBall_zero_iff.mpr (norm_radialClampVec_le m z)⟩
  have hsub : (Subtype.val ∘ g₀) =ᶠ[𝓝 y] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with z hz
    exact radialClampVec_of_norm_le (mem_ball_zero_iff.mp hz).le
  exact (WithMetric.contMDiff_toWithMetric (g := flatClosedBallMetric m)
    (k := (∞ : ℕ∞ω))).contMDiffAt.comp y
    ((TauCeti.contMDiffAt_iff_comp_subtypeVal_closedBall (n := m + 1)).mpr
      (contMDiffAt_id.congr_of_eventuallyEq hsub))

private lemma exists_radialClamp_extension {m : ℕ} {w : FlatClosedBall m → ℝ}
    (hw : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) (∞ : ℕ∞ω) w) :
    ∃ W : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      Continuous W ∧
      ContDiffOn ℝ 1 W (PaperLib.Sobolev.unitBallOpen m : Set _) ∧
      MemLp W 2 ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict
        (PaperLib.Sobolev.unitBallOpen m : Set _)) ∧
      MemLp (∇ W) 2 ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict
        (PaperLib.Sobolev.unitBallOpen m : Set _)) ∧
      (∫ y in (PaperLib.Sobolev.unitBallOpen m : Set _), ‖∇ W y‖ ^ 2 ∂volume =
        ∫ x : FlatClosedBall m, ‖mgradient (𝓡∂ (m + 1)) w x‖ ^ 2
          ∂TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m)) ∧
      (∫ z, (W z) ^ 2 ∂PaperLib.Sobolev.ballSurfMeas m =
        ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), (w y.1) ^ 2
          ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m))) ∧
      (∀ p : ℝ, ∫ z, |W z| ^ p ∂PaperLib.Sobolev.ballSurfMeas m =
        ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), |w y.1| ^ p
          ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m))) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have _ := isFiniteMeasure_restrict_unitBallOpen m
  let _ : IsManifold (𝓡∂ (m + 1)) 1 (FlatClosedBall m) :=
    IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsManifold (𝓡∂ (m + 1)) ((0 : ℕ∞ω) + 1) (FlatClosedBall m) :=
    IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (m + 1)) 0 E
      (fun y : FlatClosedBall m ↦ TangentSpace (𝓡∂ (m + 1)) y) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let W : E → ℝ := w ∘ radialClamp m
  have hW_cont : Continuous W := hw.continuous.comp (continuous_radialClamp m)
  have hW_comp : W ∘ flatClosedBallVal m = w :=
    funext fun x ↦ congrArg w (radialClamp_flatClosedBallVal m x)
  have hW_cdAt : ∀ y ∈ Metric.ball (0 : E) 1, ContDiffAt ℝ (∞ : ℕ∞ω) W y := fun y hy ↦
    contMDiffAt_iff_contDiffAt.mp
      (hw.contMDiffAt.comp y (contMDiffAt_radialClamp (mem_ball_zero_iff.mp hy)))
  have hW_cd1 : ContDiffOn ℝ 1 W (Metric.ball (0 : E) 1) :=
    fun y hy ↦ ((hW_cdAt y hy).of_le (by simp)).contDiffWithinAt
  have hW_cdOn : ContDiffOn ℝ 1 W (PaperLib.Sobolev.unitBallOpen m : Set E) := by
    rw [PaperLib.Sobolev.coe_unitBallOpen]; exact hW_cd1
  obtain ⟨M_w, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuous.continuousOn
  have hW_memLp : MemLp W 2
      ((volume : Measure E).restrict (PaperLib.Sobolev.unitBallOpen m : Set E)) :=
    MemLp.of_bound hW_cont.aestronglyMeasurable M_w
      (ae_of_all _ fun y ↦ hMw (radialClamp m y) (mem_univ _))
  have hgrad_pt : ∀ y ∈ Metric.ball (0 : E) 1,
      ‖∇ W y‖ = ‖mgradient (𝓡∂ (m + 1)) w (radialClamp m y)‖ := fun y hy ↦ by
    have hval : flatClosedBallVal m (radialClamp m y) = y :=
      flatClosedBallVal_radialClamp_of_norm_le (mem_ball_zero_iff.mp hy).le
    have hcd : ContDiffAt ℝ 1 W (flatClosedBallVal m (radialClamp m y)) :=
      hval.symm ▸ (hW_cdAt y hy).of_le (by simp)
    have hm := norm_mgradient_comp_flatClosedBallVal hcd
    rw [hW_comp, hval] at hm
    exact hm.symm
  have hnsq_cont : Continuous (fun x : FlatClosedBall m ↦ ‖mgradient (𝓡∂ (m + 1)) w x‖ ^ 2) :=
    (contMDiff_norm_sq_mgradient (I := 𝓡∂ (m + 1)) (n := 0) (hw.of_le (by simp))).continuous
  have hnorm_mg_eq : (fun x : FlatClosedBall m ↦ ‖mgradient (𝓡∂ (m + 1)) w x‖) =
      Real.sqrt ∘ fun x ↦ ‖mgradient (𝓡∂ (m + 1)) w x‖ ^ 2 :=
    funext fun x ↦ (Real.sqrt_sq (norm_nonneg _)).symm
  have hnorm_mg_cont : Continuous (fun x : FlatClosedBall m ↦ ‖mgradient (𝓡∂ (m + 1)) w x‖) :=
    hnorm_mg_eq ▸ Real.continuous_sqrt.comp hnsq_cont
  obtain ⟨M_g, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn hnorm_mg_cont.continuousOn
  have hgrad_contOn : ContinuousOn (∇ W) (Metric.ball (0 : E) 1) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hW_cd1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl)
  have hgrad_meas : AEStronglyMeasurable (∇ W)
      ((volume : Measure E).restrict (PaperLib.Sobolev.unitBallOpen m : Set E)) := by
    rw [PaperLib.Sobolev.coe_unitBallOpen]
    exact hgrad_contOn.aestronglyMeasurable Metric.isOpen_ball.measurableSet
  have hgrad_memLp : MemLp (∇ W) 2
      ((volume : Measure E).restrict (PaperLib.Sobolev.unitBallOpen m : Set E)) :=
    MemLp.of_bound hgrad_meas M_g
      ((ae_restrict_iff' (PaperLib.Sobolev.unitBallOpen m).isOpen.measurableSet).mpr
        (ae_of_all _ fun y hy ↦ by
          rw [PaperLib.Sobolev.coe_unitBallOpen] at hy
          rw [hgrad_pt y hy]
          exact (le_abs_self _).trans
            (Real.norm_eq_abs _ ▸ hMg (radialClamp m y) (mem_univ _))))
  have hae_int : ∀ᵐ x ∂TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m),
      flatClosedBallVal m x ∈ Metric.ball (0 : E) 1 := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_)
      (riemannianVolume_boundary_eq_zero (n := m) (M := FlatClosedBall m))
    rw [mem_boundary_flatClosedBall_iff]
    exact le_antisymm (norm_flatClosedBallVal_le m x)
      (not_lt.mp fun hlt ↦ hx (mem_ball_zero_iff.mpr hlt))
  have hint_grad : ∫ y in (PaperLib.Sobolev.unitBallOpen m : Set E), ‖∇ W y‖ ^ 2 ∂volume =
      ∫ x : FlatClosedBall m, ‖mgradient (𝓡∂ (m + 1)) w x‖ ^ 2
        ∂TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m) := by
    rw [PaperLib.Sobolev.coe_unitBallOpen,
      ← integral_comp_flatClosedBallVal m (fun y ↦ ‖∇ W y‖ ^ 2)]
    refine integral_congr_ae (hae_int.mono fun x hx ↦ ?_)
    have hm := norm_mgradient_comp_flatClosedBallVal ((hW_cdAt _ hx).of_le (by simp))
    rw [hW_comp] at hm
    dsimp only; rw [hm]
  have hint_bd2 : ∫ z, (W z) ^ 2 ∂PaperLib.Sobolev.ballSurfMeas m =
      ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), (w y.1) ^ 2
        ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) := by
    rw [PaperLib.Sobolev.ballSurfMeas_eq_restrict_sphere,
      ← integral_boundary_flatClosedBall_eq_setIntegral_sphere m (fun z ↦ (W z) ^ 2)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦
      congrArg (fun t : ℝ ↦ t ^ 2) (congrFun hW_comp y.1))
  have hint_bdp : ∀ p : ℝ, ∫ z, |W z| ^ p ∂PaperLib.Sobolev.ballSurfMeas m =
      ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), |w y.1| ^ p
        ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) :=
    fun p ↦ by
      rw [PaperLib.Sobolev.ballSurfMeas_eq_restrict_sphere,
        ← integral_boundary_flatClosedBall_eq_setIntegral_sphere m (fun z ↦ |W z| ^ p)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦
        congrArg (fun t : ℝ ↦ |t| ^ p) (congrFun hW_comp y.1))
  exact ⟨W, hW_cont, hW_cdOn, hW_memLp, hgrad_memLp, hint_grad, hint_bd2, hint_bdp⟩

private lemma norm_l2_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    change ⟪f x, f x⟫_ℝ = (f x) ^ 2
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

private lemma rpow_two_div_eq_sq {N I p : ℝ} (hN : 0 ≤ N) (hp : 0 < p) (h : N ^ p = I) :
    N ^ 2 = I ^ (2 / p) := by
  rw [← h, ← Real.rpow_mul hN, show p * (2 / p) = (2 : ℝ) by field_simp [hp.ne'], Real.rpow_two]

private lemma ne_zero_of_rpow_eq_pos {N I p : ℝ} (hp : 0 < p) (h : N ^ p = I) (hI : 0 < I) :
    N ≠ 0 := by
  intro h0
  rw [h0, Real.zero_rpow hp.ne'] at h
  exact hI.ne h

private lemma rpow_minimizer_quotient_eq {S q : ℝ} (hS : 0 < S) (hq1 : 1 < q) :
    S ^ ((q + 1) / (q - 1)) / (S ^ ((q + 1) / (q - 1))) ^ (2 / (q + 1)) = S := by
  have hq_sub : q - 1 ≠ 0 := (sub_pos.mpr hq1).ne'
  have hq_add : q + 1 ≠ 0 := by linarith
  rw [← Real.rpow_mul hS.le, ← Real.rpow_sub hS]
  have hexp : (q + 1) / (q - 1) - (q + 1) / (q - 1) * (2 / (q + 1)) = 1 := by
    field_simp [hq_sub, hq_add]; ring
  rw [hexp, Real.rpow_one]

private lemma ballRobin_quotient_of_w1p {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (lam : ℝ)
    [Fact (1 ≤ ENNReal.ofReal (q + 1))] (hq1 : 1 < q)
    (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) (hp_pos : 0 < q + 1)
    {W : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hW_cont : Continuous W)
    {w_W : TauCeti.W1p volume (PaperLib.Sobolev.unitBallOpen m) 2}
    (hval : TauCeti.W1p.value w_W =ᵐ[(volume : Measure _).restrict
      (PaperLib.Sobolev.unitBallOpen m : Set _)] W)
    (hgrad : TauCeti.W1p.gradient w_W =ᵐ[(volume : Measure _).restrict
      (PaperLib.Sobolev.unitBallOpen m : Set _)] ∇ W) :
    PaperLib.Sobolev.ballRobinForm m lam w_W w_W =
      (∫ y in (PaperLib.Sobolev.unitBallOpen m : Set _), ‖∇ W y‖ ^ 2 ∂volume) +
        lam * (∫ z, (W z) ^ 2 ∂PaperLib.Sobolev.ballSurfMeas m) ∧
    ‖PaperLib.Sobolev.ballSubcriticalTraceL hm hq1 hq2 w_W‖ ^ 2 =
      (∫ z, |W z| ^ (q + 1) ∂PaperLib.Sobolev.ballSurfMeas m) ^ (2 / (q + 1)) ∧
    ‖PaperLib.Sobolev.ballSubcriticalTraceL hm hq1 hq2 w_W‖ ^ (q + 1) =
      ∫ z, |W z| ^ (q + 1) ∂PaperLib.Sobolev.ballSurfMeas m := by
  have hg_sq : ‖TauCeti.W1p.gradient w_W‖ ^ 2 =
      ∫ y in (PaperLib.Sobolev.unitBallOpen m : Set _), ‖∇ W y‖ ^ 2 ∂volume :=
    (TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w_W).symm.trans
      (integral_congr_ae (hgrad.mono fun _ hy ↦ congrArg (fun v ↦ ‖v‖ ^ 2) hy))
  have htr2 := PaperLib.Sobolev.ballTraceL2_ae_eq_of_continuousOn hW_cont.continuousOn hval
  have ht2_sq : ‖PaperLib.Sobolev.ballTraceL2 m w_W‖ ^ 2 =
      ∫ z, (W z) ^ 2 ∂PaperLib.Sobolev.ballSurfMeas m :=
    (norm_l2_sq_eq_integral (PaperLib.Sobolev.ballTraceL2 m w_W)).trans
      (integral_congr_ae (htr2.mono fun _ hz ↦ congrArg (fun t : ℝ ↦ t ^ 2) hz))
  have hform : PaperLib.Sobolev.ballRobinForm m lam w_W w_W =
      (∫ y in (PaperLib.Sobolev.unitBallOpen m : Set _), ‖∇ W y‖ ^ 2 ∂volume) +
        lam * (∫ z, (W z) ^ 2 ∂PaperLib.Sobolev.ballSurfMeas m) :=
    (PaperLib.Sobolev.ballRobinForm_self m lam w_W).trans
      (congrArg₂ (· + ·) hg_sq (congrArg (lam * ·) ht2_sq))
  have htr_q := PaperLib.Sobolev.ballSubcriticalTraceL_ae_eq_of_continuousOn hm hq1 hq2
    hW_cont.continuousOn hval
  have hnorm_p : ‖PaperLib.Sobolev.ballSubcriticalTraceL hm hq1 hq2 w_W‖ ^ (q + 1) =
      ∫ z, |W z| ^ (q + 1) ∂PaperLib.Sobolev.ballSurfMeas m :=
    (PaperLib.Sobolev.norm_lp_rpow_eq_integral_ofReal hp_pos
      (PaperLib.Sobolev.ballSubcriticalTraceL hm hq1 hq2 w_W)).trans
      (integral_congr_ae (htr_q.mono fun _ hz ↦ congrArg (fun t : ℝ ↦ |t| ^ (q + 1)) hz))
  exact ⟨hform, rpow_two_div_eq_sq (norm_nonneg _) hp_pos hnorm_p, hnorm_p⟩

private lemma ballWeakTraceInf_le_ballTraceSobolevQuotient {m : ℕ} (hm : 1 ≤ m) {q lam : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (q + 1))] (hq1 : 1 < q)
    (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) (hp_pos : 0 < q + 1)
    (hmin_all : ∀ w_W : TauCeti.W1p volume (PaperLib.Sobolev.unitBallOpen m) 2,
      PaperLib.Sobolev.ballSubcriticalTraceL hm hq1 hq2 w_W ≠ 0 →
      PaperLib.Sobolev.ballWeakTraceInf hm hq1 hq2 lam ≤
        PaperLib.Sobolev.ballRobinForm m lam w_W w_W /
          ‖PaperLib.Sobolev.ballSubcriticalTraceL hm hq1 hq2 w_W‖ ^ 2)
    {w : FlatClosedBall m → ℝ} (hw : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) (∞ : ℕ∞ω) w)
    (hw_pos : 0 < ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), |w y.1| ^ (q + 1)
      ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m))) :
    PaperLib.Sobolev.ballWeakTraceInf hm hq1 hq2 lam ≤
      ballTraceSobolevQuotient m q lam w := by
  refine Exists.elim (exists_radialClamp_extension hw) fun W hW ↦ ?_
  refine Exists.elim (TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    hW.2.1 hW.2.2.1 hW.2.2.2.1) fun w_W hw_W ↦ ?_
  have hq_eq := ballRobin_quotient_of_w1p hm lam hq1 hq2 hp_pos hW.1 hw_W.1 hw_W.2
  have hI_eq : ∫ z, |W z| ^ (q + 1) ∂PaperLib.Sobolev.ballSurfMeas m =
      ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), |w y.1| ^ (q + 1)
        ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) :=
    hW.2.2.2.2.2.2 (q + 1)
  have hN_ne : ‖PaperLib.Sobolev.ballSubcriticalTraceL hm hq1 hq2 w_W‖ ≠ 0 :=
    ne_zero_of_rpow_eq_pos hp_pos (hq_eq.2.2.trans hI_eq) hw_pos
  have htr_ne : PaperLib.Sobolev.ballSubcriticalTraceL hm hq1 hq2 w_W ≠ 0 :=
    fun h0 ↦ hN_ne ((congrArg norm h0).trans norm_zero)
  have hnum_eq : PaperLib.Sobolev.ballRobinForm m lam w_W w_W =
      (∫ x : FlatClosedBall m, ‖mgradient (𝓡∂ (m + 1)) w x‖ ^ 2
          ∂TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m)) +
        lam * ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), (w y.1) ^ 2
          ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) :=
    hq_eq.1.trans (congrArg₂ (· + ·) hW.2.2.2.2.1 (congrArg (lam * ·) hW.2.2.2.2.2.1))
  have hden_eq : ‖PaperLib.Sobolev.ballSubcriticalTraceL hm hq1 hq2 w_W‖ ^ 2 =
      (∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), |w y.1| ^ (q + 1)
        ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m))) ^
          (2 / (q + 1)) :=
    hq_eq.2.1.trans (congrArg (fun t : ℝ ↦ t ^ (2 / (q + 1))) hI_eq)
  exact (hmin_all w_W htr_ne).trans_eq
    ((congrArg₂ (· / ·) hnum_eq hden_eq).trans (ballTraceSobolevQuotient_def m q lam w).symm)

end SubcriticalMinimizerHelpers

section SubcriticalMinimizerPillar

/-- **Guo–Hang–Wang Two-Dimensional Ball Uniqueness Theorem**
(Q. Guo, F. Hang, and X. Wang 2021, *Liouville type theorems on manifolds with nonnegative
curvature and strictly convex boundary*, Math. Res. Lett. 28 (5), 1419–1439):
for `1 < q` and `0 < lam ≤ 1 / (q - 1)`, every smooth positive harmonic function `u` on the closed
unit 2-disk `FlatClosedBall 1` solving `⟪∇u, ν⟫ + lam * u = u ^ q` on `∂(FlatClosedBall 1)` is
constant. -/
theorem guo_hang_wang_ball_twoDim_uniqueness
    {q lam : ℝ} (hq : 1 < q) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (q - 1))
    {u : FlatClosedBall 1 → ℝ}
    (hu : IsPositiveHarmonicNonlinearNeumann 1 (FlatClosedBall 1) q lam u) :
    ∃ c : ℝ, ∀ x : FlatClosedBall 1, u x = c := by
  by_cases hq2 : q ≤ 2
  · exact eq_const_of_isPositiveHarmonicNonlinearNeumann_flatClosedBall_one_of_le_nine hq
      (hq2.trans (by norm_num)) hlam_pos hlam_le hu
  · exact eq_const_of_isPositiveHarmonicNonlinearNeumann_flatClosedBall_one_of_two_le
      (le_of_not_ge hq2) hlam_pos hlam_le hu

/-- **Subcritical Ball Trace Sobolev Minimizer Existence and Smooth Positivity Theorem**
(P.-L. Lions 1985, *The concentration-compactness principle in the calculus of variations. The limit
case. II*, Rev. Mat. Iberoamericana 1 (2), 45–121; D. Gilbarg & N. S. Trudinger 1983, *Elliptic
Partial Differential Equations of Second Order*, 2nd ed., Springer):
for `1 ≤ m`, `0 < lam`, and trace-subcritical `q` (`1 < q`, and `q < (m + 1) / (m - 1)` when
`2 ≤ m`), there exists a smooth positive harmonic function `u` on `FlatClosedBall m` satisfying
`⟪∇u, ν⟫ + lam * u = u ^ q` on `∂(FlatClosedBall m)` and achieving `ballTraceSobolevInf m q lam`. -/
theorem subcritical_ball_trace_sobolev_minimizer
    {m : ℕ} (hm : 1 ≤ m) {q lam : ℝ} (hq1 : 1 < q)
    (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) (hlam : 0 < lam) :
    ∃ u : FlatClosedBall m → ℝ,
      IsPositiveHarmonicNonlinearNeumann m (FlatClosedBall m) q lam u ∧
        ballTraceSobolevQuotient m q lam u = ballTraceSobolevInf m q lam := by
  let _ : Fact (1 ≤ ENNReal.ofReal (q + 1)) := PaperLib.Sobolev.fact_one_le_ofReal_add_one hq1
  have hp_pos : 0 < q + 1 := by linarith
  have hmin := PaperLib.Sobolev.exists_nonneg_ballRobin_minimizer hm hq1 hq2 hlam
  have hS_pos := hmin.1
  refine Exists.elim hmin.2 fun u₁ hu₁ ↦ ?_
  have hel_l2 : ∀ φ : TauCeti.W1p volume (PaperLib.Sobolev.unitBallOpen m) 2,
      PaperLib.Sobolev.ballRobinForm m lam u₁ φ =
        ∫ y, (PaperLib.Sobolev.ballTraceL2 m u₁ y) ^ q *
          (PaperLib.Sobolev.ballTraceL2 m φ y) ∂PaperLib.Sobolev.ballSurfMeas m := fun φ ↦
    (hu₁.2.2.2.2.2 φ).trans (integral_congr_ae
      ((PaperLib.Sobolev.ballSubcriticalTraceL_ae_eq_ballTraceL2 hm hq1 hq2 φ).mono fun _ hy ↦
        congrArg ((PaperLib.Sobolev.ballTraceL2 m u₁ _) ^ q * ·) hy))
  refine Exists.elim
    (PaperLib.Sobolev.exists_ae_le_ballRobin_minimizer_trace hm hq1 hq2 hlam hu₁.2.1 hel_l2)
    fun K_star hK ↦ ?_
  have hf_pos : 0 < ∫ y, (PaperLib.Sobolev.ballTraceL2 m u₁ y) ^ (q + 1)
      ∂PaperLib.Sobolev.ballSurfMeas m :=
    (Real.rpow_pos_of_pos hS_pos ((q + 1) / (q - 1))).trans_eq hu₁.2.2.1.symm
  refine Exists.elim
    (PaperLib.PDE.exists_smooth_harmonic_robin_of_weak_solution hm hq1 hlam hK.1 hu₁.2.1 hK.2
      hf_pos hel_l2)
    fun F hF ↦ ?_
  let u : FlatClosedBall m → ℝ := F ∘ flatClosedBallVal m
  have hu_pde : IsPositiveHarmonicNonlinearNeumann m (FlatClosedBall m) q lam u :=
    isPositiveHarmonicNonlinearNeumann_comp_flatClosedBallVal hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1
  have hq_u₁ := ballRobin_quotient_of_w1p hm lam hq1 hq2 hp_pos hF.1.continuous
    hF.2.2.2.2.1 hF.2.2.2.2.2.1
  have hint_F := quotient_integrals_comp_flatClosedBallVal q hF.1
  have habs_F_int : ∫ z, |F z| ^ (q + 1) ∂PaperLib.Sobolev.ballSurfMeas m =
      (PaperLib.Sobolev.ballWeakTraceInf hm hq1 hq2 lam) ^ ((q + 1) / (q - 1)) :=
    (integral_congr_ae (hu₁.2.1.mp (hF.2.2.2.2.2.2.mono fun z hz hnn ↦
      congrArg (fun t : ℝ ↦ t ^ (q + 1)) ((congrArg abs hz.symm).trans (abs_of_nonneg hnn))))
      ).trans hu₁.2.2.1
  have hu_bd_eq : ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), |u y.1| ^ (q + 1)
        ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) =
      (PaperLib.Sobolev.ballWeakTraceInf hm hq1 hq2 lam) ^ ((q + 1) / (q - 1)) :=
    hint_F.2.2.trans habs_F_int
  have hu_bd_pos : 0 < ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), |u y.1| ^ (q + 1)
      ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) :=
    (Real.rpow_pos_of_pos hS_pos ((q + 1) / (q - 1))).trans_eq hu_bd_eq.symm
  have hu_num_eq :
      (∫ x : FlatClosedBall m, ‖mgradient (𝓡∂ (m + 1)) u x‖ ^ 2
          ∂TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m) +
        lam * ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), (u y.1) ^ 2
          ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m))) =
      (PaperLib.Sobolev.ballWeakTraceInf hm hq1 hq2 lam) ^ ((q + 1) / (q - 1)) :=
    (congrArg₂ (· + ·) hint_F.1 (congrArg (lam * ·) hint_F.2.1)).trans
      (hq_u₁.1.symm.trans hu₁.2.2.2.1)
  have hu_quot_eq : ballTraceSobolevQuotient m q lam u =
      PaperLib.Sobolev.ballWeakTraceInf hm hq1 hq2 lam :=
    (ballTraceSobolevQuotient_def m q lam u).trans
      ((congrArg₂ (· / ·) hu_num_eq
        (congrArg (fun t : ℝ ↦ t ^ (2 / (q + 1))) hu_bd_eq)).trans
        (rpow_minimizer_quotient_eq hS_pos hq1))
  have hinf_le : ballTraceSobolevInf m q lam ≤ ballTraceSobolevQuotient m q lam u :=
    ballTraceSobolevInf_le m q hlam.le (contMDiff_comp_flatClosedBallVal hF.1) hu_bd_pos
  have hle_inf : PaperLib.Sobolev.ballWeakTraceInf hm hq1 hq2 lam ≤
      ballTraceSobolevInf m q lam :=
    le_csInf ⟨ballTraceSobolevQuotient m q lam u, u, contMDiff_comp_flatClosedBallVal hF.1,
      hu_bd_pos, rfl⟩ fun _ ⟨w, hw, hw_pos, hr⟩ ↦
        hr ▸ ballWeakTraceInf_le_ballTraceSobolevQuotient hm hq1 hq2 hp_pos hu₁.2.2.2.2.1
          hw hw_pos
  exact ⟨u, hu_pde, le_antisymm (hu_quot_eq.trans_le hle_inf) hinf_le⟩

end SubcriticalMinimizerPillar

/-! ### 2. Constant Evaluation and Two-Dimensional Beckner Inequality -/

section TwoDimBecknerCorollaries

/-- In dimension `n = 2` (`FlatClosedBall 1`), any positive solution `u` with `1 < q` and
`0 < lam ≤ 1 / (q - 1)` equals the constant `lam ^ (1 / (q - 1))`. -/
theorem guo_hang_wang_ball_twoDim_eq_const_rpow
    {q lam : ℝ} (hq : 1 < q) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (q - 1))
    {u : FlatClosedBall 1 → ℝ}
    (hu : IsPositiveHarmonicNonlinearNeumann 1 (FlatClosedBall 1) q lam u) (x : FlatClosedBall 1) :
    u x = lam ^ (1 / (q - 1)) := by
  obtain ⟨c, hc⟩ := guo_hang_wang_ball_twoDim_uniqueness hq hlam_pos hlam_le hu
  obtain ⟨y₀, hy₀⟩ := boundary_flatClosedBall_nonempty 1
  rw [isPositiveHarmonicNonlinearNeumann_iff] at hu
  rcases hu with ⟨_, hpos_all, _, hbd_all⟩
  have hpos := hpos_all y₀
  have hbd := hbd_all y₀ hy₀
  have hgrad0 : mgradient (𝓡∂ (1 + 1)) u y₀ = 0 := by
    have heq : u = fun _ ↦ c := funext hc
    rw [heq]
    exact ext_inner_right ℝ fun v ↦ by
      rw [inner_mgradient, mvfderiv_const, zero_apply, inner_zero_left]
  rw [hgrad0, inner_zero_left, zero_add, hc y₀] at hbd
  rw [hc y₀] at hpos
  have hc_pow : c ^ (q - 1) = lam := by
    have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
    have h1 : c ^ q = c * c ^ (q - 1) := by
      rw [← Real.rpow_one_add' hpos.le (by linarith)]; congr 1; ring
    have hc_ne : c ≠ 0 := hpos.ne'
    nlinarith [hbd, h1]
  have hc_eq : c = lam ^ (1 / (q - 1)) := by
    have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
    rw [← hc_pow, ← Real.rpow_mul hpos.le, mul_one_div_cancel hq1_ne, Real.rpow_one]
  rw [hc x, hc_eq]

/-- Exact evaluation of `ballTraceSobolevInf 1 q lam` in dimension `n = 2` for `1 < q` and
`0 < lam ≤ 1 / (q - 1)`. -/
theorem ballTraceSobolevInf_eq_mul_roundSphereVolume_twoDim
    {q lam : ℝ} (hq : 1 < q) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / (q - 1)) :
    ballTraceSobolevInf 1 q lam = lam * (TauCeti.roundSphereVolume 1) ^ ((q - 1) / (q + 1)) := by
  obtain ⟨u, hu, hu_min⟩ :=
    subcritical_ball_trace_sobolev_minimizer (m := 1) le_rfl hq (fun h ↦ by omega) hlam_pos
  have hu_const : u = fun _ ↦ lam ^ (1 / (q - 1)) :=
    funext (guo_hang_wang_ball_twoDim_eq_const_rpow hq hlam_pos hlam_le hu)
  have hc_ne : lam ^ (1 / (q - 1)) ≠ 0 := (Real.rpow_pos_of_pos hlam_pos _).ne'
  rw [← hu_min, hu_const, ballTraceSobolevQuotient_const 1 (by linarith) lam hc_ne]

/-- **Two-dimensional Beckner trace Sobolev inequality on `FlatClosedBall 1`**:
for every `1 < q` and `u ∈ C^∞(FlatClosedBall 1)`,
`|S^1|^{(q-1)/(q+1)} (∫_{S^1} |u|^{q+1})^{2/(q+1)} ≤ (q - 1) ∫_{B^2} ‖∇u‖² + ∫_{S^1} u²`. -/
theorem beckner_trace_inequality_twoDim {q : ℝ} (hq : 1 < q) {u : FlatClosedBall 1 → ℝ}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ u) :
    (TauCeti.roundSphereVolume 1) ^ ((q - 1) / (q + 1)) *
        (∫ y : ↥((𝓡∂ 2).boundary (FlatClosedBall 1)), |u y.1| ^ (q + 1)
          ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ 2).boundary (FlatClosedBall 1))) ^
            (2 / (q + 1)) ≤
      (q - 1) * ∫ x : FlatClosedBall 1, ‖mgradient (𝓡∂ 2) u x‖ ^ 2
          ∂TauCeti.riemannianVolume (𝓡∂ 2) (FlatClosedBall 1) +
        ∫ y : ↥((𝓡∂ 2).boundary (FlatClosedBall 1)), (u y.1) ^ 2
          ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ 2).boundary (FlatClosedBall 1)) := by
  let lam := 1 / (q - 1)
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hlam_pos : 0 < lam := one_div_pos.mpr hq1
  set I_bd := ∫ y : ↥((𝓡∂ 2).boundary (FlatClosedBall 1)), |u y.1| ^ (q + 1)
    ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ 2).boundary (FlatClosedBall 1))
  have hI_nonneg : 0 ≤ I_bd := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rcases eq_or_lt_of_le hI_nonneg with hI0 | hI_pos
  · rw [← hI0, Real.zero_rpow (by positivity), mul_zero]
    exact add_nonneg (mul_nonneg hq1.le (integral_nonneg fun _ ↦ sq_nonneg _))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hinf := ballTraceSobolevInf_le 1 q hlam_pos.le hu hI_pos
    rw [ballTraceSobolevInf_eq_mul_roundSphereVolume_twoDim hq hlam_pos le_rfl,
      ballTraceSobolevQuotient_def] at hinf
    change lam * (TauCeti.roundSphereVolume 1) ^ ((q - 1) / (q + 1)) ≤
      (∫ x : FlatClosedBall 1, ‖mgradient (𝓡∂ 2) u x‖ ^ 2
          ∂TauCeti.riemannianVolume (𝓡∂ 2) (FlatClosedBall 1) +
        lam * ∫ y : ↥((𝓡∂ 2).boundary (FlatClosedBall 1)), (u y.1) ^ 2
          ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ 2).boundary (FlatClosedBall 1))) /
        I_bd ^ (2 / (q + 1)) at hinf
    have hden_pos : 0 < I_bd ^ (2 / (q + 1)) := Real.rpow_pos_of_pos hI_pos _
    have hmul := (le_div_iff₀ hden_pos).mp hinf
    have hmul' := mul_le_mul_of_nonneg_left hmul hq1.le
    have hcancel : (q - 1) * lam = 1 := by simp only [lam]; field_simp [hq1.ne']
    calc (TauCeti.roundSphereVolume 1) ^ ((q - 1) / (q + 1)) * I_bd ^ (2 / (q + 1))
        = (q - 1) * (lam * (TauCeti.roundSphereVolume 1) ^ ((q - 1) / (q + 1)) *
            I_bd ^ (2 / (q + 1))) := by
          rw [← mul_assoc, ← mul_assoc, hcancel, one_mul]
      _ ≤ (q - 1) * (∫ x : FlatClosedBall 1, ‖mgradient (𝓡∂ 2) u x‖ ^ 2
              ∂TauCeti.riemannianVolume (𝓡∂ 2) (FlatClosedBall 1) +
            lam * ∫ y : ↥((𝓡∂ 2).boundary (FlatClosedBall 1)), (u y.1) ^ 2
              ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ 2).boundary (FlatClosedBall 1))) := hmul'
      _ = (q - 1) * ∫ x : FlatClosedBall 1, ‖mgradient (𝓡∂ 2) u x‖ ^ 2
              ∂TauCeti.riemannianVolume (𝓡∂ 2) (FlatClosedBall 1) +
            ∫ y : ↥((𝓡∂ 2).boundary (FlatClosedBall 1)), (u y.1) ^ 2
              ∂TauCeti.riemannianVolume (𝓡 1) ↥((𝓡∂ 2).boundary (FlatClosedBall 1)) := by
          rw [mul_add, ← mul_assoc, hcancel, one_mul]

end TwoDimBecknerCorollaries

/-! ### 3. Unmarked Base-Case and Sharpness Witnesses (under standard Lean axioms) -/

section StandardAxiomWitnesses

/-- **Base-case witness (under standard Lean axioms)**: for any `m : ℕ`, `1 < q`, and `0 < lam`,
the constant solution `u ≡ lam ^ (1 / (q - 1))` achieves
`ballTraceSobolevQuotient m q lam = lam * (TauCeti.roundSphereVolume m) ^ ((q - 1) / (q + 1))`. -/
theorem ballTraceSobolevQuotient_const_rpow (m : ℕ) {q lam : ℝ} (hq : 1 < q) (hlam : 0 < lam) :
    ballTraceSobolevQuotient m q lam (fun _ ↦ lam ^ (1 / (q - 1))) =
      lam * (TauCeti.roundSphereVolume m) ^ ((q - 1) / (q + 1)) :=
  ballTraceSobolevQuotient_const m (by linarith) lam (Real.rpow_pos_of_pos hlam _).ne'

/-- **Sharpness of `0 < lam` (under standard Lean axioms)**: for every `m : ℕ`, `q : ℝ`, and
`lam ≤ 0`, there is no positive harmonic solution of `⟪∇u, ν⟫ + lam * u = u ^ q` on
`FlatClosedBall m`. -/
theorem not_exists_isPositiveHarmonicNonlinearNeumann_of_lam_nonpos (m : ℕ) (q : ℝ) {lam : ℝ}
    (hlam : lam ≤ 0) :
    ¬ ∃ u : FlatClosedBall m → ℝ,
      IsPositiveHarmonicNonlinearNeumann m (FlatClosedBall m) q lam u := by
  rintro ⟨u, hu⟩
  rw [isPositiveHarmonicNonlinearNeumann_iff] at hu
  rcases hu with ⟨hu_cd, hu_pos, hu_harm, hu_bd⟩
  have hdiv := integral_laplaceBeltrami_eq_boundary (hu_cd.of_le (by simp))
  simp only [hu_harm, integral_zero] at hdiv
  let f : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) → ℝ := fun y ↦
    inner ℝ (mgradient (𝓡∂ (m + 1)) u y.1) (unitOutwardNormal y.2)
  have hf_eq : ∀ y, f y = (u y.1) ^ q - lam * u y.1 := fun y ↦ by
    dsimp only [f]; linarith [hu_bd y.1 y.2]
  have hf_pos : ∀ y, 0 < f y := fun y ↦ by
    rw [hf_eq y]
    have h1 : 0 < (u y.1) ^ q := Real.rpow_pos_of_pos (hu_pos y.1) _
    have h2 : 0 ≤ -lam * u y.1 := mul_nonneg (neg_nonneg.mpr hlam) (hu_pos y.1).le
    linarith
  have hf_cont : Continuous f := by
    have : f = fun y ↦ (u y.1) ^ q - lam * u y.1 := funext hf_eq
    rw [this]
    have hu_bd_cont : Continuous (fun y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) ↦ u y.1) :=
      hu_cd.continuous.comp continuous_subtype_val
    exact (hu_bd_cont.rpow_const fun y ↦ Or.inl (hu_pos y.1).ne').sub
      (continuous_const.mul hu_bd_cont)
  have hf_zero := eq_zero_of_integral_eq_zero_of_nonneg_of_compactSpace hf_cont
    (fun y ↦ (hf_pos y).le) hdiv.symm
  obtain ⟨x₀, hx₀⟩ := boundary_flatClosedBall_nonempty m
  exact (hf_pos ⟨x₀, hx₀⟩).ne' (hf_zero ⟨x₀, hx₀⟩)

/-- **Sharpness of subcriticality `q < (m + 1) / (m - 1)` (under standard Lean axioms)**:
for `2 ≤ m`, at the critical parameters `q = (m + 1) / (m - 1)` and `lam = (m - 1) / 2`, there
exists a nonconstant positive harmonic solution on `FlatClosedBall m`. -/
theorem not_const_critical_bubble_sharpness {m : ℕ} (hm : 2 ≤ m) :
    ∃ u : FlatClosedBall m → ℝ,
      IsPositiveHarmonicNonlinearNeumann m (FlatClosedBall m)
        ((m + 1 : ℝ) / (m - 1 : ℝ)) ((m - 1 : ℝ) / 2) u ∧
      ¬ ∃ c : ℝ, ∀ x : FlatClosedBall m, u x = c :=
  exists_not_const_isPositiveHarmonicNonlinearNeumann_flatClosedBall hm

end StandardAxiomWitnesses

end TauCeti.Manifold

end
