/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ComparisonFactor
public import PaperLib.Geometry.Riemannian.HessianComparison
public import Mathlib.Analysis.Normed.Module.Connected
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import PaperLib.Geometry.Riemannian.HyperbolicToponogov
import PaperLib.Geometry.Riemannian.SpaceForm
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

/-!
# Riemannian Trigonometric Comparison Inequalities

This module proves the Riemannian logarithm symmetry formula
`RiemannianComparison.riemannianLog_symm_eq_neg_smul_mgradient` together with both upper and
lower Riemannian trigonometric comparison inequalities (TCIs) directly on canonical `TauCeti`
normal-ball carriers (`TauCeti.Manifold.IsNormalDomain`, `riemannianLog`, `riemannianExp`), as well
as flat Euclidean equality and spherical sharpness witnesses.

## Main declarations

* `RiemannianComparison.riemannianLog_symm_eq_neg_smul_mgradient`:
  geodesic reversal on normal balls identifying `log_q p = -(dist p q • mgradient I (dist p) q)`
  (without completeness).
* `RiemannianComparison.dist_sq_le_xiUpper_of_riemannianLog`,
  `RiemannianComparison.dist_sq_le_xiUpper_of_diam`:
  upper TCI for sectional curvature `≥ κ` via Toponogov's hinge theorem and
  `RiemannianComparison.sq_arcosh_le_xiUpper_mul_sq`.
* `RiemannianComparison.xiLower_mul_dist_sq_le_dist_sq_of_riemannianLog`,
  `RiemannianComparison.xiLower_mul_dist_sq_le_dist_sq_of_diam`:
  lower TCI for sectional curvature `≤ κ` along a geodesic segment inside a normal ball
  `Metric.ball p D` (`0 < κ → D < π / √κ`) via Hessian comparison (without completeness).
* `RiemannianComparison.riemannianLog_hinge_sq_eq_euclideanSpace`:
  flat law-of-cosines equality witness on `EuclideanSpace ℝ (Fin 2)`.
* `RiemannianComparison.not_xiLower_side_hinge_sphere`:
  spherical witness on the round unit 2-sphere `S^2` (`b = c = π/4`, `A = π/2`, `a = π/3`)
  showing that `xiLower κ (dist q z)` cannot replace the domain bound `xiLower κ D`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold Metric Module Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace RiemannianComparison

/-! ### 1. Logarithm symmetry along a minimizing radial geodesic -/

section LogSymmetry

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [IsRiemannianManifold I M] in
private theorem exists_Ioo_subset_geodesicInterval_unit {p : M} {v : TangentSpace I p}
    (hv1 : (1 : ℝ) ∈ geodesicInterval I M p v) :
    ∃ a b : ℝ, a < 0 ∧ 1 < b ∧ Ioo a b ⊆ geodesicInterval I M p v := by
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.mp isOpen_geodesicInterval 0
    (zero_mem_geodesicInterval (I := I) (M := M))
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_geodesicInterval 1 hv1
  refine ⟨-(ε₀ / 2), 1 + ε₁ / 2, by linarith, by linarith, fun t ht ↦ ?_⟩
  have ha : -(ε₀ / 2) ∈ geodesicInterval I M p v := hball₀ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε₀)]
    linarith)
  have hb : 1 + ε₁ / 2 ∈ geodesicInterval I M p v := hball₁ (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε₁)]
    linarith)
  exact ordConnected_geodesicInterval.out ha hb (Ioo_subset_Icc_self ht)

/-- **Geodesic reversal on normal balls.** If `q ∈ Metric.ball p r` and `p ∈ Metric.ball q r'`
inside normal domains at `p` and `q`, then `log_q p = -(dist p q • grad(dist p)(q))`.
No completeness assumption is required. -/
theorem riemannianLog_symm_eq_neg_smul_mgradient {p q : M} {r r' : ℝ}
    (hUp : IsNormalDomain I M p (Metric.ball 0 r))
    (hUq : IsNormalDomain I M q (Metric.ball 0 r'))
    (hq : q ∈ Metric.ball p r) (hp : p ∈ Metric.ball q r') :
    riemannianLog I M q (Metric.ball 0 r') p = -(dist p q • mgradient I (dist p) q) := by
  rcases eq_or_ne p q with rfl | hne
  · simp [hUq.riemannianLog_self]
  set w : TangentSpace I p := riemannianLog I M p (Metric.ball 0 r) q
  set vq : TangentSpace I q := riemannianLog I M q (Metric.ball 0 r') p
  have hq_img := mem_image_riemannianExp_ball_of_mem_ball hUp hq
  have hp_img := mem_image_riemannianExp_ball_of_mem_ball hUq hp
  have hw_mem : w ∈ Metric.ball (0 : TangentSpace I p) r := riemannianLog_mem hq_img
  have hvq_mem : vq ∈ Metric.ball (0 : TangentSpace I q) r' := riemannianLog_mem hp_img
  have hw_norm : ‖w‖ = dist p q := norm_riemannianLog_eq_dist hUp hq
  have hvq_norm : ‖vq‖ = dist q p := norm_riemannianLog_eq_dist hUq hp
  have hw_exp : riemannianExp I M p w = q := riemannianExp_riemannianLog hq_img
  have hvq_exp : riemannianExp I M q vq = p := riemannianExp_riemannianLog hp_img
  have hs_pos : 0 < dist p q := dist_pos.mpr hne
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw_norm; exact hs_pos.ne hw_norm
  have hv1 : (1 : ℝ) ∈ geodesicInterval I M p w :=
    mem_expDomain_iff.1 (hUp.subset_expDomain hw_mem)
  obtain ⟨a, b, ha0, hb1, hsub_int⟩ := exists_Ioo_subset_geodesicInterval_unit hv1
  let σ : ℝ → M := maximalGeodesic I M p w ∘ fun t : ℝ ↦ (-1 : ℝ) * t + 1
  have hmaps : MapsTo (fun t : ℝ ↦ (-1 : ℝ) * t + 1) (Ioo (1 - b) (1 - a)) (Ioo a b) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hγ_geo : IsGeodesicCurveOn I (maximalGeodesic I M p w) (Ioo a b) :=
    (isGeodesicCurveOnFrom_maximalGeodesic p w).isGeodesicCurveOn.mono
      (uniqueDiffOn_Ioo a b) hsub_int
  have hσ_geo : IsGeodesicCurveOn I σ (Ioo (1 - b) (1 - a)) :=
    hγ_geo.comp_affine (-1) 1 (uniqueDiffOn_Ioo (1 - b) (1 - a)) hmaps
  have h0_mem : (0 : ℝ) ∈ Ioo (1 - b) (1 - a) := ⟨by linarith, by linarith⟩
  have h1_mem : (1 : ℝ) ∈ Ioo (1 - b) (1 - a) := ⟨by linarith, by linarith⟩
  have hσ_eq : σ = fun t : ℝ ↦ riemannianExp I M p (w + t • (-w)) := funext fun t ↦ by
    dsimp only [σ]
    rw [Function.comp_apply, ← riemannianExp_smul p w ((-1 : ℝ) * t + 1)]
    congr 1
    module
  have hvel_σ0 : curveVelocity I σ 0 =
      -(dist p q • mgradient I (dist p) (riemannianExp I M p w)) := by
    rw [hσ_eq, curveVelocity_riemannianExp_add_smul
        (by simpa only [zero_smul, add_zero] using hUp.subset_expDomain hw_mem)]
    have htr0 : ∀ (z : TangentSpace I p) (hz : z = w),
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z (-w) =
          mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w (-w) := by
      intro z hz; subst hz; rfl
    rw [htr0 _ (by simp only [zero_smul, add_zero])]
    have hneg : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w (-w) =
        -(mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w w) :=
      ContinuousLinearMap.map_neg _ (w : TangentSpace 𝓘(ℝ, TangentSpace I p) w)
    rw [hneg]
    have hmg := mgradient_dist_riemannianExp hUp hw_mem hw_ne
    have hfac : (w : TangentSpace 𝓘(ℝ, TangentSpace I p) w) =
        dist p q • ((‖w‖⁻¹ • w : TangentSpace I p) :
          TangentSpace 𝓘(ℝ, TangentSpace I p) w) := by
      rw [← hw_norm, smul_inv_smul₀ (norm_ne_zero_iff.mpr hw_ne)]
    calc -(mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w w)
        = -(mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w
            (dist p q • ((‖w‖⁻¹ • w : TangentSpace I p) :
              TangentSpace 𝓘(ℝ, TangentSpace I p) w))) := by rw [← hfac]
      _ = -(dist p q • mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w (‖w‖⁻¹ • w)) :=
          congrArg Neg.neg ((mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w).map_smul
            (dist p q) ((‖w‖⁻¹ • w : TangentSpace I p) :
              TangentSpace 𝓘(ℝ, TangentSpace I p) w))
      _ = -(dist p q • mgradient I (dist p) (riemannianExp I M p w)) := by rw [← hmg]
  let u₀ : TangentSpace I q := -(dist p q • mgradient I (dist p) q)
  have hσ0 : σ 0 = q := by
    dsimp only [σ]
    rw [Function.comp_apply, mul_zero, zero_add, ← riemannianExp_def, hw_exp]
  have hσ1 : σ 1 = p := by
    dsimp only [σ]
    rw [Function.comp_apply, mul_one, neg_add_cancel, maximalGeodesic_zero]
  have hvel_init :
      TotalSpace.mk' E (σ 0) (curveVelocityWithin I σ (Ioo (1 - b) (1 - a)) 0) =
        TotalSpace.mk' E q u₀ := by
    rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0_mem), hvel_σ0]
    have htr : ∀ (x y : M) (hx : x = q) (hy : y = q),
        TotalSpace.mk' E x (-(dist p q • mgradient I (dist p) y)) =
          TotalSpace.mk' E q (-(dist p q • mgradient I (dist p) q)) := by
      intro x y hx hy; subst hx; subst hy; rfl
    exact htr (σ 0) (riemannianExp I M p w) hσ0 hw_exp
  have hσ_from : IsGeodesicCurveOnFrom I σ (Ioo (1 - b) (1 - a)) q u₀ :=
    ⟨hσ_geo, h0_mem, hvel_init⟩
  have hmax_eq : EqOn (maximalGeodesic I M q u₀) σ (Ioo (1 - b) (1 - a)) :=
    hσ_from.eqOn_maximalGeodesic
  have hexp_u0 : riemannianExp I M q u₀ = riemannianExp I M q vq := by
    rw [riemannianExp_def, hmax_eq h1_mem, hσ1, hvq_exp]
  have hu0_norm : ‖u₀‖ = dist q p := by
    have hmg1 : ‖mgradient I (dist p) q‖ = 1 :=
      norm_mgradient_dist_eq_one hUp hq hne.symm
    dsimp only [u₀]
    rw [norm_neg, norm_smul, Real.norm_of_nonneg dist_nonneg, hmg1, mul_one, dist_comm]
  have hu0_mem : u₀ ∈ Metric.ball (0 : TangentSpace I q) r' := by
    rw [mem_ball_zero_iff, hu0_norm, ← hvq_norm]
    exact mem_ball_zero_iff.mp hvq_mem
  exact (hUq.injOn hu0_mem hvq_mem hexp_u0).symm

end LogSymmetry

/-! ### 2. Upper trigonometric comparison inequality (`K ≥ κ`) -/

section UpperTCI

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Upper trigonometric comparison inequality (`K ≥ κ`, exact side factor).** On a complete
boundaryless smooth Riemannian manifold with sectional curvature `≥ κ` everywhere, for a normal
ball `Metric.ball q r` and `p, z ∈ Metric.ball q r`,
`dist p z ^ 2 ≤ xiUpper κ (dist q z) * dist q p ^ 2 + dist q z ^ 2 - 2 * ⟪log_q p, log_q z⟫`. -/
theorem dist_sq_le_xiUpper_of_riemannianLog {κ r : ℝ}
    (hK : ∀ (y : M) (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      κ ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂)
    {p q z : M} (hUq : IsNormalDomain I M q (Metric.ball 0 r))
    (hp : p ∈ Metric.ball q r) (hz : z ∈ Metric.ball q r) :
    dist p z ^ 2 ≤
      xiUpper κ (dist q z) * dist q p ^ 2 + dist q z ^ 2 -
        2 * inner ℝ (riemannianLog I M q (Metric.ball 0 r) p)
          (riemannianLog I M q (Metric.ball 0 r) z) := by
  rcases eq_or_ne p q with rfl | hpq
  · simp [hUq.riemannianLog_self]
  rcases eq_or_ne z q with rfl | hzq
  · simp [hUq.riemannianLog_self, dist_comm]
  set vp := riemannianLog I M q (Metric.ball 0 r) p
  set vz := riemannianLog I M q (Metric.ball 0 r) z
  have hp_img := mem_image_riemannianExp_ball_of_mem_ball hUq hp
  have hz_img := mem_image_riemannianExp_ball_of_mem_ball hUq hz
  have hvp_norm : ‖vp‖ = dist q p := norm_riemannianLog_eq_dist hUq hp
  have hvz_norm : ‖vz‖ = dist q z := norm_riemannianLog_eq_dist hUq hz
  have hvp_exp : riemannianExp I M q vp = p := riemannianExp_riemannianLog hp_img
  have hvz_exp : riemannianExp I M q vz = z := riemannianExp_riemannianLog hz_img
  set a : ℝ := dist q p
  set b : ℝ := dist q z
  have ha : 0 < a := dist_pos.mpr hpq.symm
  have hb : 0 < b := dist_pos.mpr hzq.symm
  set u : TangentSpace I q := a⁻¹ • vp
  set v : TangentSpace I q := b⁻¹ • vz
  have hu : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha, hvp_norm,
      inv_mul_cancel₀ ha.ne']
  have hv : ‖v‖ = 1 := by
    dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hb, hvz_norm,
      inv_mul_cancel₀ hb.ne']
  have hau : riemannianExp I M q (a • u) = p := by
    dsimp only [u]; rw [smul_inv_smul₀ ha.ne', hvp_exp]
  have hbv : riemannianExp I M q (b • v) = z := by
    dsimp only [v]; rw [smul_inv_smul₀ hb.ne', hvz_exp]
  have hmin_a : dist q (riemannianExp I M q (a • u)) = a := by rw [hau]
  have hmin_b : dist q (riemannianExp I M q (b • v)) = b := by rw [hbv]
  have hinner_eq : inner ℝ vp vz = a * b * inner ℝ u v := by
    rw [show vp = a • u by dsimp only [u]; rw [smul_inv_smul₀ ha.ne'],
      show vz = b • v by dsimp only [v]; rw [smul_inv_smul₀ hb.ne'],
      real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hinner_eq]
  rcases le_or_gt 0 κ with hκ | hκ
  · rw [xiUpper_of_nonneg hκ, one_mul]
    have htop := toponogov_hinge_sq_le_riemannianExp
      (fun y w₁ w₂ hli ↦ hκ.trans (hK y w₁ w₂ hli)) hu hv ha.le hb.le hmin_a hmin_b
    rw [hau, hbv] at htop
    linarith [htop]
  · set α : ℝ := Real.sqrt (-κ)
    have hα : 0 < α := Real.sqrt_pos.mpr (neg_pos.mpr hκ)
    have htop := toponogov_hinge_cosh_le_riemannianExp hκ hK hu hv ha.le hb.le hmin_a hmin_b
    rw [hau, hbv] at htop
    have hθ : inner ℝ u v ≤ 1 := by
      calc inner ℝ u v ≤ |inner ℝ u v| := le_abs_self _
        _ ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
        _ = 1 := by rw [hu, hv, mul_one]
    have hsq := sq_arcosh_le_xiUpper_mul_sq
      (mul_nonneg hα.le dist_nonneg) (mul_nonneg hα.le ha.le) (mul_pos hα hb) hθ htop
    have hxi : α * b * (Real.cosh (α * b) / Real.sinh (α * b)) = xiUpper κ b := by
      rw [xiUpper_of_neg hκ hb.ne', TauCeti.curvatureCotangent_of_neg hκ]
      dsimp only [α]; ring
    rw [hxi] at hsq
    have hα2 : 0 < α ^ 2 := pow_pos hα 2
    have halg : α ^ 2 * dist p z ^ 2 ≤
        α ^ 2 * (xiUpper κ b * a ^ 2 + b ^ 2 - 2 * (a * b * inner ℝ u v)) := by
      linarith [show (α * dist p z) ^ 2 = α ^ 2 * dist p z ^ 2 by ring,
        show xiUpper κ b * (α * a) ^ 2 + (α * b) ^ 2 - 2 * (α * a) * (α * b) * inner ℝ u v =
          α ^ 2 * (xiUpper κ b * a ^ 2 + b ^ 2 - 2 * (a * b * inner ℝ u v)) by ring]
    exact (mul_le_mul_iff_right₀ hα2).mp halg

/-- **Upper trigonometric comparison inequality (`K ≥ κ`, diameter form).** Under the hypotheses of
`dist_sq_le_xiUpper_of_riemannianLog`, if `dist q z ≤ D`, then
`dist p z ^ 2 ≤ xiUpper κ D * dist q p ^ 2 + dist q z ^ 2 - 2 * ⟪log_q p, log_q z⟫`. -/
theorem dist_sq_le_xiUpper_of_diam {κ r D : ℝ}
    (hK : ∀ (y : M) (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      κ ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂)
    {p q z : M} (hUq : IsNormalDomain I M q (Metric.ball 0 r))
    (hp : p ∈ Metric.ball q r) (hz : z ∈ Metric.ball q r) (hD : dist q z ≤ D) :
    dist p z ^ 2 ≤
      xiUpper κ D * dist q p ^ 2 + dist q z ^ 2 -
        2 * inner ℝ (riemannianLog I M q (Metric.ball 0 r) p)
          (riemannianLog I M q (Metric.ball 0 r) z) := by
  have h1 := dist_sq_le_xiUpper_of_riemannianLog hK hUq hp hz
  have hxi : xiUpper κ (dist q z) ≤ xiUpper κ D := xiUpper_le_of_le dist_nonneg hD
  nlinarith [sq_nonneg (dist q p)]

end UpperTCI

/-! ### 3. Lower trigonometric comparison inequality (`K ≤ κ`) -/

section LowerTCI

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private theorem hessian_eq_of_eventuallyEq {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x)
    (hfg : f =ᶠ[𝓝 x] g) (v w : TangentSpace I x) :
    hessian I f x v w = hessian I g x v w := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hGf : MDiffAt (T% (mgradient I f)) x :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt
      one_ne_zero
  have hGg : MDiffAt (T% (mgradient I g)) x :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hg)).mdifferentiableAt
      one_ne_zero
  have hgrad_ev : mgradient I f =ᶠ[𝓝 x] mgradient I g := by
    filter_upwards [hfg.eventuallyEq_nhds] with y hy
    refine @ext_inner_right ℝ (TangentSpace I y) _ _ _ _ _ fun u ↦ ?_
    rw [inner_mgradient, inner_mgradient, hy.mvfderiv_eq]
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hGf hGg Filter.univ_mem hgrad_ev
  rw [hessian_def, hessian_def, hcov]

/-- **Lower trigonometric comparison inequality (`K ≤ κ`).** Let `Metric.ball 0 D` be a normal
domain at `p` (`0 < κ → D < π / √κ`), let `Metric.ball 0 r` be a normal domain at `q` containing
`p` and `z`, assume sectional curvatures are bounded above by `κ` on `Metric.ball p D`, and
suppose the radial geodesic segment `t ↦ exp_q (t • log_q z)` (`t ∈ [0, 1]`) stays inside
`Metric.ball p D`. Then
`dist p q ^ 2 + xiLower κ D * dist q z ^ 2 - 2 * ⟪log_q p, log_q z⟫ ≤ dist p z ^ 2`.
No completeness assumption is required. -/
theorem xiLower_mul_dist_sq_le_dist_sq_of_riemannianLog {κ r D : ℝ}
    {p q z : M} (hUp : IsNormalDomain I M p (Metric.ball 0 D))
    (hUq : IsNormalDomain I M q (Metric.ball 0 r))
    (hpq : p ∈ Metric.ball q r) (hzq : z ∈ Metric.ball q r)
    (hdom : 0 < κ → D < Real.pi / Real.sqrt κ)
    (hK : ∀ y ∈ Metric.ball p D, ∀ (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂ ≤ κ)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      riemannianExp I M q (t • riemannianLog I M q (Metric.ball 0 r) z) ∈ Metric.ball p D) :
    dist p q ^ 2 + xiLower κ D * dist q z ^ 2 -
        2 * inner ℝ (riemannianLog I M q (Metric.ball 0 r) p)
          (riemannianLog I M q (Metric.ball 0 r) z) ≤
      dist p z ^ 2 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hD_pos : 0 < D := by simpa only [mem_ball_zero_iff, norm_zero] using hUp.zero_mem
  set v : TangentSpace I q := riemannianLog I M q (Metric.ball 0 r) z
  have hz_img := mem_image_riemannianExp_ball_of_mem_ball hUq hzq
  have hv_mem : v ∈ Metric.ball (0 : TangentSpace I q) r := riemannianLog_mem hz_img
  have hv_norm : ‖v‖ = dist q z := norm_riemannianLog_eq_dist hUq hzq
  have hv_exp : riemannianExp I M q v = z := riemannianExp_riemannianLog hz_img
  let γ : ℝ → M := maximalGeodesic I M q v
  have hγ_exp : ∀ t : ℝ, γ t = riemannianExp I M q (t • v) := fun t ↦
    (riemannianExp_smul q v t).symm
  have hγ_int : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ geodesicInterval I M q v := fun t ht ↦
    hUq.mem_geodesicInterval hv_mem ht.1 ht.2
  have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball p D := fun t ht ↦ by
    rw [hγ_exp t]; exact hseg t ht
  have hγ0 : γ 0 = q := maximalGeodesic_zero q v
  have hγ1 : γ 1 = z := by rw [hγ_exp 1, one_smul, hv_exp]
  let Ψ : M → ℝ := fun y ↦ ‖riemannianLog I M p (Metric.ball 0 D) y‖ ^ 2
  have hΨ_smooth : ContMDiffOn I 𝓘(ℝ) ∞ Ψ (Metric.ball p D) := by
    have hlog := hUp.contMDiffOn_riemannianLog.mono
      fun y hy ↦ mem_image_riemannianExp_ball_of_mem_ball hUp hy
    exact (contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn hlog
  have hΨ_eq : ∀ y ∈ Metric.ball p D, Ψ y = dist p y ^ 2 := fun y hy ↦ by
    dsimp only [Ψ]; rw [norm_riemannianLog_eq_dist hUp hy]
  let Φ : ℝ → ℝ := Ψ ∘ γ
  have hΦ_c2 : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 Φ t := fun t ht ↦ by
    have hΨt : ContMDiffAt I 𝓘(ℝ) 2 Ψ (γ t) :=
      ((hΨ_smooth.contMDiffAt (Metric.isOpen_ball.mem_nhds (hγ_ball t ht))).of_le (by simp))
    have hγt : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t :=
      (((isGeodesicCurveOnFrom_maximalGeodesic q v).isGeodesicCurveOn.contMDiffOn.contMDiffAt
        (isOpen_geodesicInterval.mem_nhds (hγ_int t ht))).of_le (by simp))
    exact contMDiffAt_iff_contDiffAt.mp (hΨt.comp t hγt)
  have hΦ_cont : ContinuousOn Φ (Icc (0 : ℝ) 1) := fun t ht ↦
    (hΦ_c2 t ht).continuousAt.continuousWithinAt
  have hΦ'_cont : ContinuousOn (deriv Φ) (Icc (0 : ℝ) 1) := fun t ht ↦ by
    obtain ⟨u, hu, hcu⟩ := (hΦ_c2 t ht).contDiffOn le_rfl (by simp)
    obtain ⟨s, hsu, hs_open, hts⟩ := _root_.mem_nhds_iff.mp hu
    have hd_on : ContDiffOn ℝ 1 (deriv Φ) s := (hcu.mono hsu).deriv_of_isOpen hs_open (by norm_num)
    exact ((hd_on.continuousOn.continuousAt (hs_open.mem_nhds hts))).continuousWithinAt
  have hΦ'_zero : deriv Φ 0 = -2 * inner ℝ (riemannianLog I M q (Metric.ball 0 r) p) v := by
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hΨq : MDifferentiableAt I 𝓘(ℝ) Ψ q :=
      ((hΨ_smooth.contMDiffAt (Metric.isOpen_ball.mem_nhds (hγ0 ▸ hγ_ball 0 h0_mem))).of_le
        (by simp)).mdifferentiableAt two_ne_zero
    have hγmf := (isGeodesicCurveOnFrom_maximalGeodesic q v).hasMFDerivAt_zero
      (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)
    have hder : HasDerivAt Φ (mvfderiv I Ψ q v) 0 := by
      have hΨ_max : MDifferentiableAt I 𝓘(ℝ) Ψ (maximalGeodesic I M q v 0) :=
        (maximalGeodesic_zero q v).symm ▸ hΨq
      have hdc := hasDerivAt_comp_curve hΨ_max hγmf
      have htr : ∀ (x : M) (hx : x = q),
          mvfderiv I Ψ x v = mvfderiv I Ψ q v := by
        intro x hx; subst hx; rfl
      rwa [htr (maximalGeodesic I M q v 0) (maximalGeodesic_zero q v)] at hdc
    rw [hder.deriv, ← inner_mgradient]
    have hgrad_eq : mgradient I Ψ q = -((2 : ℝ) • riemannianLog I M q (Metric.ball 0 r) p) := by
      rcases eq_or_ne q p with rfl | hne
      · rw [hUq.riemannianLog_self, smul_zero, neg_zero, mgradient_eq_zero_iff]
        ext w
        have hlog : MDifferentiableAt I 𝓘(ℝ, TangentSpace I q)
            (riemannianLog I M q (Metric.ball 0 D)) q :=
          hUp.mdifferentiableAt_riemannianLog hUp.self_mem_image
        simpa only [Ψ, Function.comp_def, fderiv_norm_sq_apply, hUp.riemannianLog_self,
          map_zero, smul_zero, zero_apply] using
          mvfderiv_comp_apply_of_differentiableAt (φ := fun x : TangentSpace I q ↦ ‖x‖ ^ 2)
            ((contDiff_norm_sq ℝ (n := 2)).differentiable two_ne_zero).differentiableAt hlog w
      · have hq_ball : q ∈ Metric.ball p D := hγ0 ▸ hγ_ball 0 h0_mem
        have hev : Ψ =ᶠ[𝓝 q] fun y ↦ dist p y ^ 2 := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hq_ball] with y hy
          exact hΨ_eq y hy
        have hgrad_hev : mgradient I Ψ q = mgradient I (fun y ↦ dist p y ^ 2) q := by
          refine ext_inner_right ℝ fun w ↦ ?_
          rw [inner_mgradient, inner_mgradient, hev.mvfderiv_eq]
        have hdist_md : MDifferentiableAt I 𝓘(ℝ) (dist p) q :=
          (contMDiffAt_dist_of_mem_ball_ne hUp hq_ball hne).mdifferentiableAt (by simp)
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * dist p q) (dist p q) := by
          simpa using hasDerivAt_pow 2 (dist p q)
        rw [hgrad_hev, show (fun y : M ↦ dist p y ^ 2) = (fun t : ℝ ↦ t ^ 2) ∘ dist p from rfl,
          mgradient_comp_hasDerivAt hsq hdist_md,
          riemannianLog_symm_eq_neg_smul_mgradient hUp hUq hq_ball hpq]
        module
    rw [hgrad_eq, inner_neg_left, real_inner_smul_left]
    ring
  have hΦ''_ge : ∀ t ∈ Ioo (0 : ℝ) 1,
      2 * xiLower κ D * dist q z ^ 2 ≤ deriv (deriv Φ) t := fun t ht ↦ by
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have ht_int : t ∈ geodesicInterval I M q v := hγ_int t ht_icc
    have hy_ball : γ t ∈ Metric.ball p D := hγ_ball t ht_icc
    obtain ⟨δ, hδ, hδ_int⟩ := Metric.isOpen_iff.mp isOpen_geodesicInterval t ht_int
    have hδ_maps : Ioo (t - δ) (t + δ) ⊆ geodesicInterval I M q v := fun s hs ↦ by
      apply hδ_int
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hγ_loc : IsGeodesicCurveOn I γ (Ioo (t - δ) (t + δ)) :=
      (isGeodesicCurveOnFrom_maximalGeodesic q v).isGeodesicCurveOn.mono
        (uniqueDiffOn_Ioo _ _) hδ_maps
    have ht_loc : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
    have hη_from := hγ_loc.isGeodesicCurveOnFrom_comp_add_const ht_loc
    have h0_nhds : Ioo ((t - δ) - t) ((t + δ) - t) ∈ 𝓝 (0 : ℝ) :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    have hΨ_c2 : ContMDiffAt I 𝓘(ℝ) 2 Ψ (γ t) :=
      (hΨ_smooth.contMDiffAt (Metric.isOpen_ball.mem_nhds hy_ball)).of_le (by simp)
    have h0 : (γ ∘ fun u : ℝ ↦ u + t) 0 = γ t := by simp
    have hη_hd := hasDerivAt_deriv_comp_geodesicOn_eq_hessian hΨ_c2 h0_nhds
      hη_from.isGeodesicCurveOn h0
    have hcomp_deriv : deriv (Ψ ∘ (γ ∘ fun u : ℝ ↦ u + t)) =
        fun u : ℝ ↦ deriv Φ (u + t) := by
      funext u
      change deriv (fun s : ℝ ↦ Φ (s + t)) u = deriv Φ (u + t)
      exact deriv_comp_add_const Φ t u
    rw [hcomp_deriv] at hη_hd
    have hshift_hd : HasDerivAt (deriv Φ)
        (hessian I Ψ (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) t := by
      have hvel_η :
          (h0 ▸ curveVelocity I (γ ∘ fun u : ℝ ↦ u + t) 0) = curveVelocity I γ t := by
        have hinit := hη_from.initial_eq
        rw [curveVelocityWithin_of_mem_nhds h0_nhds] at hinit
        have htr : ∀ (x y : M) (hx : x = y) (u : TangentSpace I x) (v : TangentSpace I y),
            TotalSpace.mk' E x u = TotalSpace.mk' E y v → (hx ▸ u) = v := by
          intro x y hx u v h; subst hx; cases h; rfl
        exact htr _ _ h0 _ _ hinit
      have hη_hd' : HasDerivAt (fun u ↦ deriv Φ (u + t))
          (hessian I Ψ (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) (t - t) :=
        (sub_self t).symm ▸ (hvel_η ▸ hη_hd)
      exact (hη_hd'.comp_sub_const t t).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [sub_add_cancel])
    rw [hshift_hd.deriv]
    set w : TangentSpace I (γ t) := curveVelocity I γ t
    have hw_norm : ‖w‖ = dist q z := by
      dsimp only [w]
      rw [← curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds ht_int),
        norm_curveVelocityWithin_maximalGeodesic ht_int, hv_norm]
    rcases eq_or_ne (γ t) p with hy_eq | hy_ne
    · have hhess_self : hessian I Ψ (γ t) w w = 2 * ‖w‖ ^ 2 := by
        have htr : ∀ (x : M) (hx : x = p) (ξ : TangentSpace I x),
            hessian I Ψ x ξ ξ = 2 * ‖ξ‖ ^ 2 := by
          intro x hx ξ; subst hx
          have hlog_c2 : ContMDiffAt I 𝓘(ℝ, TangentSpace I x) 2
              (riemannianLog I M x (Metric.ball 0 D)) x :=
            (hUp.contMDiffOn_riemannianLog.contMDiffAt
              (hUp.isOpen_image.mem_nhds hUp.self_mem_image)).of_le (by simp)
          have hmvf : mvfderiv I (riemannianLog I M x (Metric.ball 0 D)) x ξ = ξ := by
            have hcomp := DFunLike.congr_fun
              (hUp.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hUp.zero_mem) ξ
            change (mfderiv I 𝓘(ℝ, TangentSpace I x) (riemannianLog I M x (Metric.ball 0 D))
                (riemannianExp I M x 0))
                ((mfderiv 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x) 0) ξ) = ξ at hcomp
            have htr0 : ∀ (y : M) (hy : y = x),
                (mfderiv I 𝓘(ℝ, TangentSpace I x) (riemannianLog I M x (Metric.ball 0 D)) y)
                  (mfderiv 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x) 0 ξ) = ξ →
                mvfderiv I (riemannianLog I M x (Metric.ball 0 D)) x ξ = ξ := by
              intro y hy h; subst hy
              rw [mfderiv_riemannianExp_apply_zero _ ξ] at h; exact h
            exact htr0 (riemannianExp I M x 0) (riemannianExp_zero x) hcomp
          rw [show Ψ = fun q' ↦ ‖riemannianLog I M x (Metric.ball 0 D) q'‖ ^ 2 from rfl,
            hessian_norm_sq_comp_of_eq_zero hlog_c2 hUp.riemannianLog_self ξ ξ, hmvf,
            real_inner_self_eq_norm_sq]
        exact htr (γ t) hy_eq w
      rw [hhess_self, hw_norm]
      have hxi1 := xiLower_le_one hD_pos.le hdom
      nlinarith [sq_nonneg (dist q z)]
    · have hdist_c2 : ContMDiffAt I 𝓘(ℝ) 2 (dist p) (γ t) :=
        (contMDiffAt_dist_of_mem_ball_ne hUp hy_ball hy_ne).of_le (by simp)
      have hev : Ψ =ᶠ[𝓝 (γ t)] fun y ↦ dist p y ^ 2 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with y hy
        exact hΨ_eq y hy
      rw [hessian_eq_of_eventuallyEq hΨ_c2 (hdist_c2.pow 2) hev w w,
        hessian_sq hdist_c2 w w, ← inner_mgradient]
      set s : ℝ := dist p (γ t)
      have hs_pos : 0 < s := dist_pos.mpr hy_ne.symm
      have hs_lt : s < D := by simpa only [s, dist_comm] using Metric.mem_ball.mp hy_ball
      have hdom_y : 0 < κ → s < Real.pi / Real.sqrt κ := fun hκ ↦ hs_lt.trans (hdom hκ)
      have hK_y : let v₀ := riemannianLog I M p (Metric.ball 0 D) (γ t)
          let u₀ := ‖v₀‖⁻¹ • v₀
          ∀ τ ∈ Ioo (0 : ℝ) s,
            ∀ w₁ : TangentSpace I (riemannianExp I M p (τ • u₀)),
              LinearIndependent ℝ
                ![w₁, curveVelocity I (fun r' : ℝ ↦ riemannianExp I M p (r' • u₀)) τ] →
              (leviCivitaConnection I M).sectionalCurvature
                (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M p (τ • u₀)) w₁
                (curveVelocity I (fun r' : ℝ ↦ riemannianExp I M p (r' • u₀)) τ) ≤ κ := by
        intro v₀ u₀ τ hτ w₁ hli
        have himg := mem_image_riemannianExp_ball_of_mem_ball hUp hy_ball
        have hv0_norm : ‖v₀‖ = s := norm_riemannianLog_eq_dist hUp hy_ball
        have hu0_norm : ‖u₀‖ = 1 := by
          dsimp only [u₀]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, hv0_norm, inv_mul_cancel₀ hs_pos.ne']
        have hmem_τ : τ • u₀ ∈ Metric.ball (0 : TangentSpace I p) D := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hτ.1, hu0_norm, mul_one]
          exact hτ.2.trans hs_lt
        have hpt_ball : riemannianExp I M p (τ • u₀) ∈ Metric.ball p D := by
          rw [Metric.mem_ball, dist_comm, hUp.dist_riemannianExp_eq_of_mem_ball Subset.rfl hmem_τ]
          exact mem_ball_zero_iff.mp hmem_τ
        exact hK _ hpt_ball w₁ _ hli
      have hcomp := hessian_dist_ge_curvatureCotangent_sub_sq hUp hy_ball hy_ne hdom_y hK_y w
      have hmul := mul_le_mul_of_nonneg_left hcomp (mul_nonneg zero_le_two hs_pos.le)
      have hinner_le : inner ℝ (mgradient I (dist p) (γ t)) w ^ 2 ≤ ‖w‖ ^ 2 := by
        have hcs : |inner ℝ (mgradient I (dist p) (γ t)) w| ≤
            ‖mgradient I (dist p) (γ t)‖ * ‖w‖ := abs_real_inner_le_norm _ _
        rw [norm_mgradient_dist_eq_one hUp hy_ball hy_ne, one_mul] at hcs
        nlinarith [sq_abs (inner ℝ (mgradient I (dist p) (γ t)) w),
          abs_nonneg (inner ℝ (mgradient I (dist p) (γ t)) w)]
      rw [hw_norm] at hmul hinner_le
      rcases le_or_gt κ 0 with hκ | hκ
      · have hcot_ge : 1 ≤ s * TauCeti.curvatureCotangent κ s := by
          rcases eq_or_lt_of_le hκ with rfl | hκ_neg
          · rw [TauCeti.curvatureCotangent_zero_left, mul_inv_cancel₀ hs_pos.ne']
          · have h1 := one_le_xiUpper (κ := κ) hs_pos.le
            rwa [xiUpper_of_neg hκ_neg hs_pos.ne'] at h1
        rw [xiLower_of_nonpos hκ]
        nlinarith [hmul, hcot_ge, hinner_le]
      · have hcot_eq : s * TauCeti.curvatureCotangent κ s = xiLower κ s :=
          (xiLower_of_pos hκ hs_pos.ne').symm
        have hxi_ge : xiLower κ D ≤ xiLower κ s := xiLower_le_of_le hs_pos.le hs_lt.le hdom
        have hxi_le1 : xiLower κ s ≤ 1 := xiLower_le_one hs_pos.le hdom_y
        nlinarith [hmul, hcot_eq, hxi_ge, hxi_le1, sq_nonneg (dist q z),
          sq_nonneg (inner ℝ (mgradient I (dist p) (γ t)) w)]
  let F1 : ℝ → ℝ := fun t ↦
    deriv Φ t - (-2 * inner ℝ (riemannianLog I M q (Metric.ball 0 r) p) v +
      2 * xiLower κ D * dist q z ^ 2 * t)
  let F : ℝ → ℝ := fun t ↦
    Φ t - (dist p q ^ 2 - 2 * inner ℝ (riemannianLog I M q (Metric.ball 0 r) p) v * t +
      xiLower κ D * dist q z ^ 2 * t ^ 2)
  have hdiff_dΦ : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv Φ) t := fun t ht ↦ by
    obtain ⟨u, hu, hcu⟩ := (hΦ_c2 t (Ioo_subset_Icc_self ht)).contDiffOn le_rfl (by simp)
    obtain ⟨s, hsu, hs_open, hts⟩ := _root_.mem_nhds_iff.mp hu
    have hd_on : ContDiffOn ℝ 1 (deriv Φ) s := (hcu.mono hsu).deriv_of_isOpen hs_open (by norm_num)
    exact (hd_on.differentiableOn one_ne_zero).differentiableAt (hs_open.mem_nhds hts)
  have hF1_mono : MonotoneOn F1 (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (hΦ'_cont.sub (Continuous.continuousOn (by fun_prop))) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact ((hdiff_dΦ t ht).sub (by fun_prop)).differentiableWithinAt
    · rw [interior_Icc] at ht
      have hd : HasDerivAt F1
          (deriv (deriv Φ) t - (0 + 2 * xiLower κ D * dist q z ^ 2 * 1)) t :=
        (hasDerivAt_deriv_iff.mpr (hdiff_dΦ t ht)).sub
          ((hasDerivAt_const t (-2 * inner ℝ (riemannianLog I M q (Metric.ball 0 r) p) v)).add
            ((hasDerivAt_id' t).const_mul (2 * xiLower κ D * dist q z ^ 2)))
      rw [hd.deriv]
      linarith [hΦ''_ge t ht]
  have hF1_zero : F1 0 = 0 := by simp [F1, hΦ'_zero]
  have hF1_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ F1 t := fun t ht ↦
    hF1_zero ▸ hF1_mono ⟨le_rfl, zero_le_one⟩ ht ht.1
  have hF_mono : MonotoneOn F (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (hΦ_cont.sub (Continuous.continuousOn (by fun_prop))) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact (((hΦ_c2 t (Ioo_subset_Icc_self ht)).differentiableAt (by simp)).sub
        (by fun_prop)).differentiableWithinAt
    · rw [interior_Icc] at ht
      have hΦ_d : HasDerivAt Φ (deriv Φ t) t :=
        ((hΦ_c2 t (Ioo_subset_Icc_self ht)).differentiableAt (by simp)).hasDerivAt
      have hpoly_d : HasDerivAt (fun s : ℝ ↦
          dist p q ^ 2 - 2 * inner ℝ (riemannianLog I M q (Metric.ball 0 r) p) v * s +
            xiLower κ D * dist q z ^ 2 * s ^ 2)
          (-2 * inner ℝ (riemannianLog I M q (Metric.ball 0 r) p) v +
            2 * xiLower κ D * dist q z ^ 2 * t) t := by
        have h1 := ((hasDerivAt_const t (dist p q ^ 2)).sub
          ((hasDerivAt_id' t).const_mul
            (2 * inner ℝ (riemannianLog I M q (Metric.ball 0 r) p) v))).add
          ((hasDerivAt_pow 2 t).const_mul (xiLower κ D * dist q z ^ 2))
        refine h1.congr_deriv ?_; ring
      dsimp only [F]
      rw [(hΦ_d.fun_sub hpoly_d).deriv]
      exact hF1_nn t (Ioo_subset_Icc_self ht)
  have hF_zero : F 0 = 0 := by
    dsimp only [F, Φ]
    rw [Function.comp_apply, hγ0, hΨ_eq q (hγ0 ▸ hγ_ball 0 ⟨le_rfl, zero_le_one⟩)]
    ring
  have hF1 := hF_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [hF_zero] at hF1
  dsimp only [F, Φ, v] at hF1
  rw [Function.comp_apply, hγ1, hΨ_eq z (hγ1 ▸ hγ_ball 1 ⟨zero_le_one, le_rfl⟩)] at hF1
  simp only [mul_one, one_pow] at hF1
  have hF1' := sub_nonneg.mp hF1
  change dist p q ^ 2 - 2 * inner ℝ (riemannianLog I M q (Metric.ball 0 r) p)
      (riemannianLog I M q (Metric.ball 0 r) z) + xiLower κ D * dist q z ^ 2 ≤ dist p z ^ 2 at hF1'
  linarith [hF1']

/-- **Lower trigonometric comparison inequality (`K ≤ κ`, domain diameter form).** If the
radial geodesic segment `t ↦ exp_q (t • log_q z)` (`t ∈ [0, 1]`) stays inside a normal ball
`Metric.ball p D₀` with `D₀ ≤ D` (`0 < κ → D < π / √κ`), then the lower comparison inequality holds
with factor `xiLower κ D`. -/
theorem xiLower_mul_dist_sq_le_dist_sq_of_diam {κ r D₀ D : ℝ}
    {p q z : M} (hUp : IsNormalDomain I M p (Metric.ball 0 D₀))
    (hUq : IsNormalDomain I M q (Metric.ball 0 r))
    (hpq : p ∈ Metric.ball q r) (hzq : z ∈ Metric.ball q r)
    (hD₀D : D₀ ≤ D) (hdom : 0 < κ → D < Real.pi / Real.sqrt κ)
    (hK : ∀ y ∈ Metric.ball p D₀, ∀ (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂ ≤ κ)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      riemannianExp I M q (t • riemannianLog I M q (Metric.ball 0 r) z) ∈ Metric.ball p D₀) :
    dist p q ^ 2 + xiLower κ D * dist q z ^ 2 -
        2 * inner ℝ (riemannianLog I M q (Metric.ball 0 r) p)
          (riemannianLog I M q (Metric.ball 0 r) z) ≤
      dist p z ^ 2 := by
  have hD₀_pos : 0 < D₀ := by simpa only [mem_ball_zero_iff, norm_zero] using hUp.zero_mem
  have h1 := xiLower_mul_dist_sq_le_dist_sq_of_riemannianLog hUp hUq hpq hzq
    (fun hκ ↦ hD₀D.trans_lt (hdom hκ)) hK hseg
  have hxi : xiLower κ D ≤ xiLower κ D₀ := xiLower_le_of_le hD₀_pos.le hD₀D hdom
  nlinarith [sq_nonneg (dist q z)]

end LowerTCI

/-! ### 4. Flat Euclidean equality and spherical sharpness witnesses -/

section Witnesses

/-- **Flat Euclidean equality witness for trigonometric comparison.** On
`EuclideanSpace ℝ (Fin 2)` (`κ = 0`), every hinge attains exact equality in the law of cosines. -/
theorem riemannianLog_hinge_sq_eq_euclideanSpace
    {p q z : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hp : p ∈ Metric.ball q r) (hz : z ∈ Metric.ball q r) :
    dist p z ^ 2 =
      dist q p ^ 2 + dist q z ^ 2 -
        2 * inner ℝ
          (Manifold.riemannianLog 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) q
            (Metric.ball 0 r) p)
          (Manifold.riemannianLog 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) q
            (Metric.ball 0 r) z) := by
  have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.mp hp)
  have hUq := isNormalDomain_ball_model_space (F := EuclideanSpace ℝ (Fin 2)) q hr
  set vp := Manifold.riemannianLog 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2)) q (Metric.ball 0 r) p
  set vz := Manifold.riemannianLog 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2)) q (Metric.ball 0 r) z
  have hp_img := mem_image_riemannianExp_ball_of_mem_ball hUq hp
  have hz_img := mem_image_riemannianExp_ball_of_mem_ball hUq hz
  have hvp_exp : Manifold.riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) q vp = p := riemannianExp_riemannianLog hp_img
  have hvz_exp : Manifold.riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) q vz = z := riemannianExp_riemannianLog hz_img
  have hvp_norm : ‖vp‖ = dist q p := norm_riemannianLog_eq_dist hUq hp
  have hvz_norm : ‖vz‖ = dist q z := norm_riemannianLog_eq_dist hUq hz
  have h1 := riemannianExp_hinge_sq_eq_euclideanSpace q vp vz 1 1
  simp only [one_smul, one_pow, one_mul, mul_one, hvp_exp, hvz_exp] at h1
  rw [hvp_norm, hvz_norm] at h1
  exact h1

private def sphereWithMetricRiemannianIsometry
    (hFact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1)) :
    let _ := hFact
    let g₀ := (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE (m := ∞)
      le_top
    RiemannianIsometry (𝓡 2) (𝓡 2) (TauCeti.WithMetric g₀)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  let _ := hFact
  let g₀ := (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE (m := ∞)
    le_top
  { toDiffeomorph := TauCeti.WithMetric.diffeomorph g₀ ∞
    inner_mfderiv' := fun x v w ↦ by
      rw [show ⇑(TauCeti.WithMetric.diffeomorph g₀ ∞) = TauCeti.WithMetric.ofWithMetric from
        TauCeti.WithMetric.coe_diffeomorph ∞, TauCeti.WithMetric.inner_def]
      change ((TauCeti.sphereRoundMetric
          (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).toRiemannianMetric).inner
          x.ofWithMetric _ _ = _
      rw [← ContMDiffRiemannianMetric.toRiemannianMetric_ofLE
        (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) (m := ∞) le_top]
      rfl }

private theorem sphereNormalBall_of_isom
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
    {M₁ : Type*} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
    [RiemannianBundle (fun y : N₁ ↦ TangentSpace I₁ y)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun y : N₁ ↦ TangentSpace I₁ y)]
    (Φ : RiemannianIsometry I₁ I₁ M₁ N₁) {p : M₁} {r : ℝ}
    (hU : Manifold.IsNormalDomain I₁ N₁ (Φ p) (Metric.ball 0 r)) :
    Manifold.IsNormalDomain I₁ M₁ p (Metric.ball 0 r) := by
  have hr : 0 < r := by simpa only [mem_ball_zero_iff, norm_zero] using hU.zero_mem
  have hmaps : MapsTo (mfderiv I₁ I₁ Φ p) (Metric.ball (0 : TangentSpace I₁ p) r)
      (Metric.ball (0 : TangentSpace I₁ (Φ p)) r) := fun w hw ↦ by
    rw [mem_ball_zero_iff, Φ.norm_mfderiv]
    exact mem_ball_zero_iff.mp hw
  have hld : IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I₁ p) I₁ ∞
      (Manifold.riemannianExp I₁ M₁ p) (Metric.ball 0 r) := fun ⟨w, hw⟩ ↦ by
    let dΦ := Φ.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) p
    have hdΦ : ∀ ξ, dΦ ξ = mfderiv I₁ I₁ Φ p ξ := fun ξ ↦
      DFunLike.congr_fun (Φ.toDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)) ξ
    have hcomp : Manifold.riemannianExp I₁ M₁ p =
        Φ.symm ∘ (Manifold.riemannianExp I₁ N₁ (Φ p) ∘ dΦ) := funext fun ξ ↦ by
      simp only [Function.comp_apply, hdΦ, Φ.riemannianExp_mfderiv, Φ.symm_apply_apply]
    have h1 := dΦ.toDiffeomorph.isLocalDiffeomorph w
    rw [ContinuousLinearEquiv.coe_toDiffeomorph] at h1
    have h2 := hU.isLocalDiffeomorphOn ⟨dΦ w, by rw [hdΦ]; exact hmaps hw⟩
    have h3 := Φ.symm.toDiffeomorph.isLocalDiffeomorph
      (Manifold.riemannianExp I₁ N₁ (Φ p) (dΦ w))
    rw [hcomp]
    exact IsLocalDiffeomorphAt.comp I₁ M₁ (IsLocalDiffeomorphAt.comp I₁ N₁ h1 h2) h3
  exact ⟨Metric.isOpen_ball, Metric.mem_ball_self hr,
    (convex_ball (0 : TangentSpace I₁ p) r).starConvex (Metric.mem_ball_self hr),
    fun w hw ↦ Φ.mfderiv_mem_expDomain_iff.mp (hU.subset_expDomain (hmaps hw)),
    fun w₁ hw₁ w₂ hw₂ heq ↦ Φ.mfderiv_injective p
      (hU.injOn (hmaps hw₁) (hmaps hw₂) (by
        rw [Φ.riemannianExp_mfderiv, Φ.riemannianExp_mfderiv, heq])),
    hld⟩

private theorem sphereExp_symm_eq
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
    {M₁ : Type*} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
    [RiemannianBundle (fun y : N₁ ↦ TangentSpace I₁ y)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun y : N₁ ↦ TangentSpace I₁ y)]
    (Φ : RiemannianIsometry I₁ I₁ M₁ N₁) {x : M₁} {x₀ : N₁} (hx : Φ x = x₀)
    (w₀ : TangentSpace I₁ x₀) :
    let dΦx := Φ.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x
    Manifold.riemannianExp I₁ M₁ x (dΦx.symm (hx ▸ w₀)) =
      Φ.symm (Manifold.riemannianExp I₁ N₁ x₀ w₀) ∧
    ‖dΦx.symm (hx ▸ w₀)‖ = ‖w₀‖ := by
  intro dΦx
  have hdΦx_coe : ∀ ξ, dΦx ξ = mfderiv I₁ I₁ Φ x ξ := fun ξ ↦
    DFunLike.congr_fun (Φ.toDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)) ξ
  refine ⟨?_, ?_⟩
  · have htr : ∀ (y : N₁) (hy : y = x₀) (η : TangentSpace I₁ y),
        HEq η w₀ → Φ.symm (Manifold.riemannianExp I₁ N₁ y η) =
          Φ.symm (Manifold.riemannianExp I₁ N₁ x₀ w₀) := by
      intro y hy η h; subst hy; cases h; rfl
    rw [← Φ.symm_apply_apply (Manifold.riemannianExp I₁ M₁ x _), ← Φ.riemannianExp_mfderiv,
      ← hdΦx_coe, ContinuousLinearEquiv.apply_symm_apply]
    exact htr (Φ x) hx _ (by
      have : ∀ (y z : N₁) (hyz : y = z) (ξ : TangentSpace I₁ z),
          HEq (hyz ▸ ξ : TangentSpace I₁ y) ξ := by intro y z hyz ξ; subst hyz; rfl
      exact this (Φ x) x₀ hx w₀)
  · have h1 : ‖mfderiv I₁ I₁ Φ x (dΦx.symm (hx ▸ w₀))‖ = ‖dΦx.symm (hx ▸ w₀)‖ :=
      Φ.norm_mfderiv x _
    rw [← hdΦx_coe, ContinuousLinearEquiv.apply_symm_apply] at h1
    have htr : ∀ (y : N₁) (hy : y = x₀),
        ‖(hy ▸ w₀ : TangentSpace I₁ y)‖ = ‖w₀‖ := by intro y hy; subst hy; rfl
    rw [← h1, htr _ hx]

private theorem not_xiLower_side_hinge_of_isom
    (hFact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1))
    {M : Type} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsRiemannianManifold (𝓡 2) M]
    (Φ : let _ := hFact
      RiemannianIsometry (𝓡 2) (𝓡 2) M (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ (p q z : M) (r : ℝ),
      IsNormalDomain (𝓡 2) M q (Metric.ball 0 r) ∧
      p ∈ Metric.ball q r ∧ z ∈ Metric.ball q r ∧
      (∀ (y : M) (w₁ w₂ : TangentSpace (𝓡 2) y), LinearIndependent ℝ ![w₁, w₂] →
        (leviCivitaConnection (𝓡 2) M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection (𝓡 2)) y w₁ w₂ = 1) ∧
      dist q p = Real.pi / 4 ∧ dist q z = Real.pi / 4 ∧ dist p z = Real.pi / 3 ∧
      inner ℝ (riemannianLog (𝓡 2) M q (Metric.ball 0 r) p)
        (riemannianLog (𝓡 2) M q (Metric.ball 0 r) z) = 0 ∧
      ¬ (xiLower 1 (dist q z) * dist q p ^ 2 + dist q z ^ 2 -
          2 * inner ℝ (riemannianLog (𝓡 2) M q (Metric.ball 0 r) p)
            (riemannianLog (𝓡 2) M q (Metric.ball 0 r) z) ≤ dist p z ^ 2) := by
  let _ := hFact
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he₀ : e₀ ∈ S := by simp [S, e₀]
  have he₁ : e₁ ∈ S := by simp [S, e₁]
  have he₂ : e₂ ∈ S := by simp [S, e₂]
  let q₀ : S := ⟨e₀, he₀⟩
  have h10 : inner ℝ e₀ e₁ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have h20 : inner ℝ e₀ e₂ = 0 := by simp [e₀, e₂, EuclideanSpace.inner_single_left]
  have h12 : inner ℝ e₁ e₂ = 0 := by simp [e₁, e₂, EuclideanSpace.inner_single_left]
  let p₀ : S := TauCeti.sphereGreatCircle q₀ ⟨e₁, he₁⟩ h10 (Real.pi / 4)
  let z₀ : S := TauCeti.sphereGreatCircle q₀ ⟨e₂, he₂⟩ h20 (Real.pi / 4)
  let p : M := Φ.symm p₀
  let q : M := Φ.symm q₀
  let z : M := Φ.symm z₀
  have hr : (0 : ℝ) < Real.pi / 2 := div_pos Real.pi_pos zero_lt_two
  have hrpi : Real.pi / 2 ≤ Real.pi := half_le_self Real.pi_pos.le
  have hUqS : Manifold.IsNormalDomain (𝓡 2) S q₀ (Metric.ball 0 (Real.pi / 2)) :=
    TauCeti.isNormalDomain_ball_unitSphere q₀ hr hrpi
  have hUpS : Manifold.IsNormalDomain (𝓡 2) S p₀ (Metric.ball 0 (Real.pi / 2)) :=
    TauCeti.isNormalDomain_ball_unitSphere p₀ hr hrpi
  have hΦq : Φ q = q₀ := Φ.apply_symm_apply q₀
  have hΦp : Φ p = p₀ := Φ.apply_symm_apply p₀
  have hUq : Manifold.IsNormalDomain (𝓡 2) M q (Metric.ball 0 (Real.pi / 2)) :=
    sphereNormalBall_of_isom Φ (hΦq ▸ hUqS)
  have hUp : Manifold.IsNormalDomain (𝓡 2) M p (Metric.ball 0 (Real.pi / 2)) :=
    sphereNormalBall_of_isom Φ (hΦp ▸ hUpS)
  let u₁ : TangentSpace (𝓡 2) q₀ := (TauCeti.sphereTangentEquiv q₀).symm
    ⟨e₁, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h10⟩
  let u₂ : TangentSpace (𝓡 2) q₀ := (TauCeti.sphereTangentEquiv q₀).symm
    ⟨e₂, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h20⟩
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]; simp [e₁]
  have hu₂_norm : ‖u₂‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]; simp [e₂]
  have hu₁_coe : mvfderiv (𝓡 2) ((↑) : S → EuclideanSpace ℝ (Fin 3)) q₀ u₁ = e₁ := by
    have h := TauCeti.coe_sphereTangentEquiv_apply q₀ u₁
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact (mvfderiv_apply_eq_mfderiv_apply _ q₀ u₁).trans h.symm
  have hu₂_coe : mvfderiv (𝓡 2) ((↑) : S → EuclideanSpace ℝ (Fin 3)) q₀ u₂ = e₂ := by
    have h := TauCeti.coe_sphereTangentEquiv_apply q₀ u₂
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact (mvfderiv_apply_eq_mfderiv_apply _ q₀ u₂).trans h.symm
  have hu12_inner : inner ℝ u₁ u₂ = 0 := by
    rw [TauCeti.inner_tangentSpace_sphere, hu₁_coe, hu₂_coe, h12]
  let v₁S : TangentSpace (𝓡 2) q₀ := (Real.pi / 4) • u₁
  let v₂S : TangentSpace (𝓡 2) q₀ := (Real.pi / 4) • u₂
  have hv₁S_norm : ‖v₁S‖ = Real.pi / 4 := by
    dsimp only [v₁S]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hu₁_norm, mul_one]
  have hv₂S_norm : ‖v₂S‖ = Real.pi / 4 := by
    dsimp only [v₂S]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hu₂_norm, mul_one]
  have hexp_v₁S : Manifold.riemannianExp (𝓡 2) S q₀ v₁S = p₀ := by
    dsimp only [v₁S]
    rw [TauCeti.riemannianExp_smul_eq_sphereGreatCircle
      q₀ ⟨e₁, he₁⟩ h10 u₁ hu₁_coe (Real.pi / 4)]
  have hexp_v₂S : Manifold.riemannianExp (𝓡 2) S q₀ v₂S = z₀ := by
    dsimp only [v₂S]
    rw [TauCeti.riemannianExp_smul_eq_sphereGreatCircle
      q₀ ⟨e₂, he₂⟩ h20 u₂ hu₂_coe (Real.pi / 4)]
  let dΦq := Φ.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) q
  have hdΦq_coe : ∀ ξ, dΦq ξ = mfderiv (𝓡 2) (𝓡 2) Φ q ξ := fun ξ ↦
    DFunLike.congr_fun (Φ.toDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)) ξ
  let v₁ : TangentSpace (𝓡 2) q := dΦq.symm (hΦq ▸ v₁S)
  let v₂ : TangentSpace (𝓡 2) q := dΦq.symm (hΦq ▸ v₂S)
  obtain ⟨hexp_1', hv₁_norm'⟩ := sphereExp_symm_eq Φ hΦq v₁S
  obtain ⟨hexp_2', hv₂_norm'⟩ := sphereExp_symm_eq Φ hΦq v₂S
  have hexp_v₁ : Manifold.riemannianExp (𝓡 2) M q v₁ = p := hexp_1'.trans (by rw [hexp_v₁S])
  have hexp_v₂ : Manifold.riemannianExp (𝓡 2) M q v₂ = z := hexp_2'.trans (by rw [hexp_v₂S])
  have hv₁_norm : ‖v₁‖ = Real.pi / 4 := hv₁_norm'.trans hv₁S_norm
  have hv₂_norm : ‖v₂‖ = Real.pi / 4 := hv₂_norm'.trans hv₂S_norm
  have hv₁_mem : v₁ ∈ Metric.ball (0 : TangentSpace (𝓡 2) q) (Real.pi / 2) := by
    rw [mem_ball_zero_iff, hv₁_norm]; linarith [Real.pi_pos]
  have hv₂_mem : v₂ ∈ Metric.ball (0 : TangentSpace (𝓡 2) q) (Real.pi / 2) := by
    rw [mem_ball_zero_iff, hv₂_norm]; linarith [Real.pi_pos]
  have hd_qp : dist q p = Real.pi / 4 := by
    rw [← hexp_v₁, hUq.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv₁_mem, hv₁_norm]
  have hd_qz : dist q z = Real.pi / 4 := by
    rw [← hexp_v₂, hUq.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv₂_mem, hv₂_norm]
  have hp_ball : p ∈ Metric.ball q (Real.pi / 2) := by
    rw [Metric.mem_ball, dist_comm, hd_qp]; linarith [Real.pi_pos]
  have hz_ball : z ∈ Metric.ball q (Real.pi / 2) := by
    rw [Metric.mem_ball, dist_comm, hd_qz]; linarith [Real.pi_pos]
  have hlog_p : Manifold.riemannianLog (𝓡 2) M q (Metric.ball 0 (Real.pi / 2)) p = v₁ := by
    rw [← hexp_v₁, hUq.riemannianLog_riemannianExp hv₁_mem]
  have hlog_z : Manifold.riemannianLog (𝓡 2) M q (Metric.ball 0 (Real.pi / 2)) z = v₂ := by
    rw [← hexp_v₂, hUq.riemannianLog_riemannianExp hv₂_mem]
  have hinner_log : inner ℝ
      (Manifold.riemannianLog (𝓡 2) M q (Metric.ball 0 (Real.pi / 2)) p)
      (Manifold.riemannianLog (𝓡 2) M q (Metric.ball 0 (Real.pi / 2)) z) = 0 := by
    rw [hlog_p, hlog_z, ← Φ.inner_mfderiv q v₁ v₂, ← hdΦq_coe, ← hdΦq_coe,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    have htr : ∀ (x : S) (hx : x = q₀),
        inner ℝ (hx ▸ v₁S : TangentSpace (𝓡 2) x) (hx ▸ v₂S : TangentSpace (𝓡 2) x) =
          inner ℝ v₁S v₂S := by
      intro x hx; subst hx; rfl
    rw [htr _ hΦq]
    dsimp only [v₁S, v₂S]
    rw [real_inner_smul_left, real_inner_smul_right, hu12_inner, mul_zero, mul_zero]
  let w₃ : EuclideanSpace ℝ (Fin 3) := (2 / Real.sqrt 3) • ((z₀ : EuclideanSpace ℝ (Fin 3)) -
    (1 / 2 : ℝ) • (p₀ : EuclideanSpace ℝ (Fin 3)))
  have hpz_inner_E : inner ℝ (p₀ : EuclideanSpace ℝ (Fin 3)) (z₀ : EuclideanSpace ℝ (Fin 3)) =
      1 / 2 := by
    have hp_val : (p₀ : EuclideanSpace ℝ (Fin 3)) =
        Real.cos (Real.pi / 4) • e₀ + Real.sin (Real.pi / 4) • e₁ := by
      dsimp only [p₀]; rw [TauCeti.coe_sphereGreatCircle]
    have hz_val : (z₀ : EuclideanSpace ℝ (Fin 3)) =
        Real.cos (Real.pi / 4) • e₀ + Real.sin (Real.pi / 4) • e₂ := by
      dsimp only [z₀]; rw [TauCeti.coe_sphereGreatCircle]
    rw [hp_val, hz_val, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    have he00 : inner ℝ e₀ e₀ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp he₀, one_pow]
    have h01 : inner ℝ e₁ e₀ = 0 := by rw [real_inner_comm, h10]
    rw [he00, h01, h20, h12, Real.cos_pi_div_four]
    ring_nf; norm_num
  have hp0_norm : ‖(p₀ : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp p₀.2
  have hz0_norm : ‖(z₀ : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp z₀.2
  have hpw_inner : inner ℝ (p₀ : EuclideanSpace ℝ (Fin 3)) w₃ = 0 := by
    dsimp only [w₃]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hp0_norm, hpz_inner_E]
    ring
  have hw₃_mem : w₃ ∈ S := by
    rw [mem_sphere_zero_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    dsimp only [w₃]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
      Real.sq_sqrt (by norm_num), norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg (by norm_num),
      mul_pow, hp0_norm, hz0_norm, real_inner_smul_right,
      real_inner_comm (p₀ : EuclideanSpace ℝ (Fin 3)) (z₀ : EuclideanSpace ℝ (Fin 3)),
      hpz_inner_E]
    norm_num
  let u₃ : TangentSpace (𝓡 2) p₀ := (TauCeti.sphereTangentEquiv p₀).symm
    ⟨w₃, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hpw_inner⟩
  have hu₃_norm : ‖u₃‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp hw₃_mem
  have hu₃_coe : mvfderiv (𝓡 2) ((↑) : S → EuclideanSpace ℝ (Fin 3)) p₀ u₃ = w₃ := by
    have h := TauCeti.coe_sphereTangentEquiv_apply p₀ u₃
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact (mvfderiv_apply_eq_mfderiv_apply _ p₀ u₃).trans h.symm
  let v₃S : TangentSpace (𝓡 2) p₀ := (Real.pi / 3) • u₃
  have hv₃S_norm : ‖v₃S‖ = Real.pi / 3 := by
    dsimp only [v₃S]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hu₃_norm, mul_one]
  have hexp_v₃S : Manifold.riemannianExp (𝓡 2) S p₀ v₃S = z₀ := by
    dsimp only [v₃S]
    rw [TauCeti.riemannianExp_smul_eq_sphereGreatCircle p₀ ⟨w₃, hw₃_mem⟩ hpw_inner u₃ hu₃_coe]
    ext1
    rw [TauCeti.coe_sphereGreatCircle, Real.cos_pi_div_three, Real.sin_pi_div_three]
    dsimp only [w₃]
    rw [smul_smul, show (Real.sqrt 3 / 2) * (2 / Real.sqrt 3) = 1 from by field_simp, one_smul]
    abel
  let dΦp := Φ.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) p
  let v₃ : TangentSpace (𝓡 2) p := dΦp.symm (hΦp ▸ v₃S)
  obtain ⟨hexp_3', hv₃_norm'⟩ := sphereExp_symm_eq Φ hΦp v₃S
  have hexp_v₃ : Manifold.riemannianExp (𝓡 2) M p v₃ = z := hexp_3'.trans (by rw [hexp_v₃S])
  have hv₃_norm : ‖v₃‖ = Real.pi / 3 := hv₃_norm'.trans hv₃S_norm
  have hv₃_mem : v₃ ∈ Metric.ball (0 : TangentSpace (𝓡 2) p) (Real.pi / 2) := by
    rw [mem_ball_zero_iff, hv₃_norm]; linarith [Real.pi_pos]
  have hd_pz : dist p z = Real.pi / 3 := by
    rw [← hexp_v₃, hUp.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv₃_mem, hv₃_norm]
  have hconst : (leviCivitaConnection (𝓡 2) M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 2)) 1 :=
    (Φ.hasConstantSectionalCurvature_iff 1).1
      (TauCeti.hasConstantSectionalCurvature_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  have hcurv : ∀ (y : M) (w₁ w₂ : TangentSpace (𝓡 2) y), LinearIndependent ℝ ![w₁, w₂] →
      (leviCivitaConnection (𝓡 2) M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡 2)) y w₁ w₂ = 1 := fun y w₁ w₂ hli ↦
    (hconst.hasSectionalCurvatureAt y).sectionalCurvature_eq w₁ w₂ hli
  refine ⟨p, q, z, Real.pi / 2, hUq, hp_ball, hz_ball, hcurv, hd_qp, hd_qz, hd_pz, hinner_log,
    fun hle ↦ ?_⟩
  rw [hd_qp, hd_qz, hd_pz, hinner_log, mul_zero, sub_zero] at hle
  have hcot : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity)]
  have hxi : xiLower 1 (Real.pi / 4) = Real.pi / 4 := by
    rw [xiLower_of_pos one_pos (by positivity), TauCeti.curvatureCotangent_of_pos one_pos,
      Real.sqrt_one, one_mul, one_mul, hcot, mul_one]
  rw [hxi] at hle
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpow : Real.pi / 4 * (Real.pi / 4) ^ 2 + (Real.pi / 4) ^ 2 - (Real.pi / 3) ^ 2 =
      Real.pi ^ 2 * (Real.pi / 64 - 7 / 144) := by ring
  have hpos : 0 < Real.pi ^ 2 * (Real.pi / 64 - 7 / 144) :=
    mul_pos (sq_pos_of_pos Real.pi_pos) (by linarith)
  linarith [hle, hpow, hpos]

/-- **Spherical sharpness witness showing `xiLower κ (dist q z)` fails.** On the round unit
2-sphere `S^2` (`K ≡ 1`), taking a right spherical triangle with legs `dist q p = dist q z = π / 4`
and angle `π / 2` gives hypotenuse `dist p z = π / 3` and
`xiLower 1 (dist q z) * dist q p ^ 2 + dist q z ^ 2 > dist p z ^ 2`. -/
theorem not_xiLower_side_hinge_sphere :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M)
      (_ : IsManifold (𝓡 2) ∞ M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x))
      (_ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : M ↦ TangentSpace (𝓡 2) x))
      (_ : IsRiemannianManifold (𝓡 2) M)
      (p q z : M) (r : ℝ),
      IsNormalDomain (𝓡 2) M q (Metric.ball 0 r) ∧
      p ∈ Metric.ball q r ∧ z ∈ Metric.ball q r ∧
      (∀ (y : M) (w₁ w₂ : TangentSpace (𝓡 2) y), LinearIndependent ℝ ![w₁, w₂] →
        (leviCivitaConnection (𝓡 2) M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection (𝓡 2)) y w₁ w₂ = 1) ∧
      dist q p = Real.pi / 4 ∧ dist q z = Real.pi / 4 ∧ dist p z = Real.pi / 3 ∧
      inner ℝ (riemannianLog (𝓡 2) M q (Metric.ball 0 r) p)
        (riemannianLog (𝓡 2) M q (Metric.ball 0 r) z) = 0 ∧
      ¬ (xiLower 1 (dist q z) * dist q p ^ 2 + dist q z ^ 2 -
          2 * inner ℝ (riemannianLog (𝓡 2) M q (Metric.ball 0 r) p)
            (riemannianLog (𝓡 2) M q (Metric.ball 0 r) z) ≤ dist p z ^ 2) := by
  let hFact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let g₀ := (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE (m := ∞)
    le_top
  let M := TauCeti.WithMetric g₀
  have _ : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPathConnected_sphere
      (E := EuclideanSpace ℝ (Fin 3))
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      0 zero_le_one).isConnected.isPreconnected
  have _ : PreconnectedSpace M :=
    DenseRange.preconnectedSpace (TauCeti.WithMetric.homeomorph g₀).symm.surjective.denseRange
      (TauCeti.WithMetric.homeomorph g₀).symm.continuous
  have _ : T3Space M := (TauCeti.WithMetric.homeomorph g₀).isEmbedding.t3Space
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) M
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    not_xiLower_side_hinge_of_isom hFact (sphereWithMetricRiemannianIsometry hFact)⟩

end Witnesses

end RiemannianComparison

end
