/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.HolomorphicAlgebra
public import PaperLib.MeasureTheory.Integral.ComplexSphereSlice
public import Mathlib.MeasureTheory.Integral.CircleAverage

import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import PaperLib.Analysis.UnconditionalBasisRigidity.HardyMaximal
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Hardy Spaces on the Complex Euclidean Unit Ball

Develops several-complex-variables Hardy space theory on
`Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1` and its boundary sphere
`Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1` equipped with
`MeasureTheory.complexSphereMeasure d`:

1. Multivariate Schwarz lemma (`Complex.norm_le_norm_of_mapsTo_unitBall`) and uniform multivariate
   polynomial approximation of radial dilations
   (`Complex.exists_mvPolynomial_approx_radialDilation_unitBall`).
2. Subharmonic monotonicity of circle averages and spherical $L^p$-means
   (`Complex.circleAverage_norm_rpow_mono_of_pos`,
   `Complex.integral_complexSphereMeasure_norm_rpow_mono`,
   `Complex.norm_rpow_zero_le_integral_complexSphereMeasure`) together with the zero-free
   spherical log-mean identity (`Complex.integral_complexSphereMeasure_log_norm_rpow_eq`).
3. Unit-ball Hardy spaces `Complex.IsInBallHardy` and `Complex.ballHardyNorm`, admissible Korányi
   approach regions `Complex.koranyiRegion`, Korányi convergence `Complex.HasKoranyiLimitAt`, and
   boundary values `Complex.koranyiBoundaryValue`.
4. Radial Fatou theorem for $H^\infty(\mathbb{B}^d)$
   (`Complex.IsInBallHardy.ae_tendsto_radial_koranyiBoundaryValue`,
   `Complex.IsInBallHardy.aestronglyMeasurable_koranyiBoundaryValue`,
   `Complex.IsInBallHardy.ae_norm_koranyiBoundaryValue_le_ballHardyNorm_top`) and Rudin's radial
   boundary non-attainment theorem for holomorphic maps into the open unit disc
   (`Complex.ae_radialLimit_ne_one_of_mapsTo_unitBall`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ComplexConjugate ComplexInnerProductSpace

namespace Complex

open _root_.HardyMaximal (unitCircle norm_unitCircle continuous_unitCircle
  le_planarPoissonIntegral_of_subharmonicOn circleAverage_eq_intervalIntegral_unit
  continuous_intervalIntegral_of_continuous integral_poissonKernel_pole_angle)
open MvPolynomial (circlePhaseSphereHomeomorph coe_circlePhaseSphereHomeomorph_apply)

private noncomputable abbrev BSpace (d : ℕ) := EuclideanSpace ℂ (Fin d)

private noncomputable abbrev BSphere (d : ℕ) := Metric.sphere (0 : BSpace d) 1

private lemma smul_sphere_mem_ball {d : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ζ : BSphere d) :
    (r : ℂ) • ζ.1 ∈ ball 0 1 := by
  rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0,
    mem_sphere_zero_iff_norm.mp ζ.2, mul_one]; exact hr1

private lemma csmul_sphere_mem_ball {d : ℕ} {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (ζ : BSphere d) :
    w • ζ.1 ∈ ball 0 1 := by
  rw [mem_ball_zero_iff] at hw ⊢
  rw [norm_smul, mem_sphere_zero_iff_norm.mp ζ.2, mul_one]; exact hw

private lemma bsphere_int {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (μ : Measure (BSphere d)) [IsFiniteMeasure μ] {f : BSphere d → E} (hf : Continuous f) :
    Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- **Multivariate Schwarz Lemma on the Euclidean Unit Ball**: any holomorphic function on the
open unit ball sending `0` to `0` and bounded in norm by `1` satisfies `‖G z‖ ≤ ‖z‖`. -/
theorem norm_le_norm_of_mapsTo_unitBall {d : ℕ} {G : EuclideanSpace ℂ (Fin d) → ℂ}
    (hG : DifferentiableOn ℂ G (Metric.ball 0 1)) (h0 : G 0 = 0)
    (hmap : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1, ‖G z‖ ≤ 1)
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ Metric.ball 0 1) : ‖G z‖ ≤ ‖z‖ :=
  norm_le_norm_of_mapsTo_ball hG (fun w hw ↦ mem_closedBall_zero_iff.mpr (hmap w hw)) h0
    (mem_ball_zero_iff.mp hz)

/-- **Uniform Polynomial Approximation of Radial Dilations**: if `H` is holomorphic on the open
Euclidean unit ball and `r ∈ Ioo (0 : ℝ) 1`, then `z ↦ H ((r : ℂ) • z)` can be approximated
uniformly on `Metric.closedBall (0 : EuclideanSpace ℂ (Fin d)) 1` by multivariate polynomials. -/
theorem exists_mvPolynomial_approx_radialDilation_unitBall {d : ℕ}
    {H : EuclideanSpace ℂ (Fin d) → ℂ} (hH : DifferentiableOn ℂ H (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : MvPolynomial (Fin d) ℂ, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin d)) 1,
      ‖MvPolynomial.eval (fun j ↦ z j) q - H ((r : ℂ) • z)‖ < ε := by
  let e : (Fin d → ℂ) →L[ℂ] BSpace d :=
    (EuclideanSpace.equiv (Fin d) ℂ).symm.toContinuousLinearMap
  have hsub_cb : closure (euclideanBall (0 : Fin d → ℂ) 1) ⊆ {u | ‖e u‖ ≤ 1} := closure_minimal
    (fun u hu ↦ by
      rw [euclideanBall_def] at hu; dsimp at hu
      have hsq : ‖e u‖ ^ 2 < 1 := by rw [EuclideanSpace.norm_sq_eq]; simpa [e] using hu
      exact (by nlinarith [norm_nonneg (e u)] : ‖e u‖ ≤ 1))
    (isClosed_le e.continuous.norm continuous_const)
  let φ : (Fin d → ℂ) → BSpace d := fun u ↦ (r : ℂ) • e u
  have hφ_diff : Differentiable ℂ φ := e.differentiable.const_smul (r : ℂ)
  have hmaps_cl : MapsTo φ (closure (euclideanBall (0 : Fin d → ℂ) 1)) (ball 0 1) := fun u hu ↦ by
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact (mul_le_of_le_one_right hr.1.le (hsub_cb hu)).trans_lt hr.2
  have hgc : ContinuousOn (H ∘ φ) (closure (euclideanBall (0 : Fin d → ℂ) 1)) :=
    hH.continuousOn.comp hφ_diff.continuous.continuousOn hmaps_cl
  let hGb := isBounded_euclideanBall (0 : Fin d → ℂ) 1
  obtain ⟨C, hC⟩ := hGb.isCompact_closure.exists_bound_of_continuousOn hgc
  let F : DomainAlg (euclideanBall (0 : Fin d → ℂ) 1) :=
    DomainAlg.of _ hgc (hH.comp hφ_diff.differentiableOn (hmaps_cl.mono_left subset_closure)) hC
  obtain ⟨q, hq⟩ := denseRange_iff.mp (denseRange_mvPolynomial_domainAlg_euclideanBall d) F ε hε
  refine ⟨q, fun w hw ↦ ?_⟩; let z : Fin d → ℂ := fun j ↦ w j
  have hez : e z = w := by ext j; simp [e, z]
  have hz_cl : z ∈ closure (euclideanBall (0 : Fin d → ℂ) 1) := by
    have hlim : Tendsto (fun s : ℝ ↦ (s : ℂ) • z) (𝓝[<] (1 : ℝ)) (𝓝 z) := by
      simpa only [ofReal_one, one_smul] using ((continuous_ofReal.continuousAt
        (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).smul_const z
    refine mem_closure_of_tendsto hlim ?_; filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    have hw1 : ‖w‖ ^ 2 ≤ 1 := by have := mem_closedBall_zero_iff.mp hw; nlinarith [norm_nonneg w]
    rw [euclideanBall_def]; dsimp
    simp only [sub_zero, one_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le,
      mul_pow, ← Finset.mul_sum, show ∑ j : Fin d, ‖z j‖ ^ 2 = ‖w‖ ^ 2 from
        (EuclideanSpace.norm_sq_eq w).symm]
    exact (mul_le_of_le_one_right (sq_nonneg s) hw1).trans_lt (by nlinarith [hs.1, hs.2])
  have haev (p : MvPolynomial (Fin d) ℂ) :
      (MvPolynomial.aeval (DomainAlg.coord hGb) p).1 ⟨z, hz_cl⟩ = MvPolynomial.eval z p := by
    induction p using MvPolynomial.induction_on with
    | C _ => simp [Algebra.algebraMap_eq_smul_one]
    | add _ _ hp₁ hp₂ => simp [hp₁, hp₂]
    | mul_X _ j hp => simp [hp, DomainAlg.coord_apply]
  rw [← haev q, show H ((r : ℂ) • w) = F.1 ⟨z, hz_cl⟩ by simp [F, φ, hez]]
  exact (BoundedContinuousFunction.norm_coe_le_norm
    (MvPolynomial.aeval (DomainAlg.coord hGb) q - F).1 ⟨z, hz_cl⟩).trans_lt
    (by rwa [dist_eq_norm, norm_sub_rev] at hq)

private lemma subharmonicOn_norm_rpow {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {p : ℝ} (hp : 0 < p) :
    TauCeti.SubharmonicOn (fun z ↦ ‖f z‖ ^ p) U where
  continuousOn := (hf.continuousOn.norm).rpow_const fun _ _ ↦ Or.inr hp.le
  frequently_le_setAverage x hx := by
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    by_cases hx0 : f x = 0
    · refine (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun r _ ↦ ?_)).frequently
      rw [hx0, norm_zero, Real.zero_rpow hp.ne', setAverage_eq]
      exact smul_nonneg (inv_nonneg.mpr measureReal_nonneg)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hx)
        ((hf.continuousOn.continuousAt (hU.mem_nhds hx)).eventually_ne hx0))
      let v : ℂ → ℝ := fun z ↦ Real.log ‖f z‖
      have hv : InnerProductSpace.HarmonicOnNhd v (ball x δ) := fun z hz ↦
        (hf.analyticOnNhd hU z (hball hz).1).harmonicAt_log_norm (hball hz).2
      refine (Filter.Eventually.mono (Ioo_mem_nhdsGT (half_pos hδ)) fun r hr ↦ ?_).frequently
      have hsub : closedBall x r ⊆ ball x δ := closedBall_subset_ball (by linarith [hr.2])
      have hv_cont : ContinuousOn v (closedBall x r) := ContinuousOn.log
        (hf.continuousOn.mono fun z hz ↦ (hball (hsub hz)).1).norm
        fun z hz ↦ norm_ne_zero_iff.mpr (hball (hsub hz)).2
      have hjens := (convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ p)).map_set_average_le
        (Real.continuous_exp.comp (continuous_const.mul continuous_id')).continuousOn
        isClosed_univ (measure_ball_pos volume x hr.1).ne' measure_ball_lt_top.ne
        (Eventually.of_forall fun _ ↦ mem_univ _) ((hv_cont.integrableOn_compact
          (isCompact_closedBall x r)).mono_set ball_subset_closedBall)
        ((((Real.continuous_exp.comp (continuous_const.mul continuous_id')).comp_continuousOn
          hv_cont).integrableOn_compact (isCompact_closedBall x r)).mono_set
          ball_subset_closedBall)
      rw [(hv.mono hsub).setAverage_ball_eq hr.1] at hjens
      have hexp_eq (z : ℂ) (hz : z ∈ ball x δ) : Real.exp (p * v z) = ‖f z‖ ^ p := by
        dsimp [v]; rw [mul_comm, ← Real.rpow_def_of_pos (norm_pos_iff.mpr (hball hz).2)]
      rw [← hexp_eq x (mem_ball_self hδ)]
      exact hjens.trans_eq (setAverage_congr_fun measurableSet_ball (Eventually.of_forall
        fun y hy ↦ hexp_eq y (ball_subset_closedBall.trans hsub hy)))

/-- For any `f : ℂ → ℂ` holomorphic on `Metric.ball 0 R`, `0 < p`, and `0 ≤ r₁ ≤ r₂ < R`, the
circle averages of `‖f ·‖ ^ p` are monotone in the radius. -/
theorem circleAverage_norm_rpow_mono_of_pos {f : ℂ → ℂ} {R p r₁ r₂ : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hp : 0 < p) (hr₁ : 0 ≤ r₁)
    (hr12 : r₁ ≤ r₂) (hr₂ : r₂ < R) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r₁ ≤
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r₂ := by
  rcases hr12.eq_or_lt with rfl | hlt; · exact le_rfl
  have hr₂_pos : 0 < r₂ := lt_of_le_of_lt hr₁ hlt
  set r := r₁ / r₂; have hr0 : 0 ≤ r := div_nonneg hr₁ hr₂_pos.le
  have hr1 : r < 1 := (div_lt_one hr₂_pos).mpr hlt
  have hRr : 1 < R / r₂ := (one_lt_div hr₂_pos).mpr hr₂
  let G : ℂ → ℂ := fun w ↦ f ((r₂ : ℂ) * w); let u : ℂ → ℝ := fun w ↦ ‖G w‖ ^ p
  have hGd : DifferentiableOn ℂ G (ball 0 (R / r₂)) :=
    hf.comp (differentiable_id.const_mul (r₂ : ℂ)).differentiableOn fun w hw ↦ by
      rw [mem_ball_zero_iff] at hw ⊢; rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr₂_pos.le]; exact (lt_div_iff₀' hr₂_pos).mp hw
  have hu_sub : TauCeti.SubharmonicOn u (ball 0 1) :=
    subharmonicOn_norm_rpow isOpen_ball (hGd.mono (ball_subset_ball hRr.le)) hp
  have hu_cont : ContinuousOn u (closedBall 0 1) :=
    ((hGd.continuousOn.mono (closedBall_subset_ball hRr)).norm).rpow_const fun _ _ ↦ Or.inr hp.le
  have hK_cont : Continuous fun q : ℝ × ℝ ↦
      poissonKernel 0 ((r : ℂ) * unitCircle q.1) (unitCircle q.2) * u (unitCircle q.2) := by
    have hK : Continuous fun q : ℝ × ℝ ↦
        poissonKernel 0 ((r : ℂ) * unitCircle q.1) (unitCircle q.2) := by
      have hrew : (fun q : ℝ × ℝ ↦ poissonKernel 0 ((r : ℂ) * unitCircle q.1) (unitCircle q.2)) =
          fun q ↦ (1 - r ^ 2) / ‖unitCircle q.2 - (r : ℂ) * unitCircle q.1‖ ^ 2 := by
        ext q; rw [poissonKernel_def]; simp [norm_unitCircle, abs_of_nonneg hr0]
      rw [hrew]; refine Continuous.div continuous_const
        (((continuous_unitCircle.comp continuous_snd).sub
          (continuous_const.mul (continuous_unitCircle.comp continuous_fst))).norm.pow 2)
        fun q h0 ↦ ?_
      have h1 := congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)))
      simp only [norm_unitCircle, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        mul_one] at h1
      linarith
    exact hK.mul (hu_cont.comp_continuous (continuous_unitCircle.comp continuous_snd)
      fun q ↦ by simp [norm_unitCircle])
  have hle_pt (θ : ℝ) : u ((r : ℂ) * unitCircle θ) ≤
      ∫ φ in (0 : ℝ)..1, poissonKernel 0 ((r : ℂ) * unitCircle θ) (unitCircle φ) *
        u (unitCircle φ) := by
    have hm := le_planarPoissonIntegral_of_subharmonicOn hu_sub hu_cont ((r : ℂ) * unitCircle θ)
      (by simp [norm_unitCircle, abs_of_nonneg hr0, hr1])
    rwa [TauCeti.planarPoissonIntegral_def, circleAverage_eq_intervalIntegral_unit] at hm
  have hint_le : ∫ θ in (0 : ℝ)..1, u ((r : ℂ) * unitCircle θ) ≤
      ∫ φ in (0 : ℝ)..1, u (unitCircle φ) := calc
    _ ≤ ∫ θ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..1, poissonKernel 0 ((r : ℂ) * unitCircle θ)
          (unitCircle φ) * u (unitCircle φ) :=
        intervalIntegral.integral_mono_on zero_le_one ((hu_cont.comp_continuous
          (continuous_const.mul continuous_unitCircle) fun θ ↦ by
            simp only [mem_closedBall_zero_iff, Pi.mul_apply, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr0, norm_unitCircle, mul_one]
            exact hr1.le).intervalIntegrable _ _)
          ((continuous_intervalIntegral_of_continuous zero_le_one hK_cont).intervalIntegrable _ _)
          fun θ _ ↦ hle_pt θ
    _ = ∫ φ in (0 : ℝ)..1, (∫ θ in (0 : ℝ)..1, poissonKernel 0 ((r : ℂ) * unitCircle θ)
          (unitCircle φ)) * u (unitCircle φ) := by
        simp_rw [intervalIntegral.integral_of_le zero_le_one]; rw [integral_integral_swap (by
          rw [Measure.prod_restrict]; exact (hK_cont.continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set
              (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))]
        refine setIntegral_congr_fun measurableSet_Ioc fun φ _ ↦ ?_; rw [← integral_mul_const]
    _ = ∫ φ in (0 : ℝ)..1, u (unitCircle φ) := by
        simp_rw [integral_poissonKernel_pole_angle hr0 hr1, one_mul]
  have hca_scale (ρ : ℝ) : Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ =
      ∫ θ in (0 : ℝ)..1, ‖f ((ρ : ℂ) * unitCircle θ)‖ ^ p := by
    rw [← circleAverage_eq_intervalIntegral_unit (fun z ↦ ‖f ((ρ : ℂ) * z)‖ ^ p)]
    simp [Real.circleAverage_def, circleMap_zero]
  have hu_r (θ : ℝ) : u ((r : ℂ) * unitCircle θ) = ‖f ((r₁ : ℂ) * unitCircle θ)‖ ^ p := by
    dsimp [u, G, r]; congr 2; rw [← mul_assoc]; congr 1
    push_cast; field_simp [ofReal_ne_zero.mpr hr₂_pos.ne']
  rw [hca_scale r₁, hca_scale r₂]; simp_rw [← hu_r]; exact hint_le

private lemma smul_circlePhaseSphereHomeomorph_eq_circleMap {d : ℕ} (r θ : ℝ) (ζ : BSphere d) :
    (r : ℂ) • (circlePhaseSphereHomeomorph d θ ζ).1 = circleMap 0 r θ • ζ.1 := by
  simp [circleMap_zero, smul_smul]

/-- **Subharmonic Monotonicity of Spherical $L^p$-Means**: for any holomorphic `g` on the open
Euclidean unit ball, `0 < p`, and `0 ≤ r₁ ≤ r₂ < 1`, the `complexSphereMeasure d` integral of
`ζ ↦ ‖g (r • ζ)‖ ^ p` is nondecreasing in `r`. -/
theorem integral_complexSphereMeasure_norm_rpow_mono {d : ℕ}
    {g : EuclideanSpace ℂ (Fin d) → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {p r₁ r₂ : ℝ} (hp : 0 < p) (hr₁ : 0 ≤ r₁) (hr12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    ∫ ζ, ‖g ((r₁ : ℂ) • ζ.1)‖ ^ p ∂(complexSphereMeasure d) ≤
      ∫ ζ, ‖g ((r₂ : ℂ) • ζ.1)‖ ^ p ∂(complexSphereMeasure d) := by
  have hc (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
      Continuous (fun ζ : BSphere d ↦ ‖g ((ρ : ℂ) • ζ.1)‖ ^ p) :=
    ((hg.continuousOn.comp_continuous (by fun_prop)
      (smul_sphere_mem_ball hρ0 hρ1)).norm).rpow_const fun _ ↦ Or.inr hp.le
  rw [integral_complexSphereMeasure_eq_integral_slice d (bsphere_int _ (hc r₁ hr₁ (hr12.trans_lt
      hr₂))),
    integral_complexSphereMeasure_eq_integral_slice d
      (bsphere_int _ (hc r₂ (hr₁.trans hr12) hr₂))]
  have hsl_eq (ρ : ℝ) (ζ : BSphere d) :
      (2 * Real.pi)⁻¹ • (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖g ((ρ : ℂ) • (circlePhaseSphereHomeomorph d θ ζ).1)‖ ^ p) =
      Real.circleAverage (fun w : ℂ ↦ ‖g (w • ζ.1)‖ ^ p) 0 ρ := by
    simp_rw [smul_circlePhaseSphereHomeomorph_eq_circleMap, Real.circleAverage_def]
  have hint_sl (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
      Integrable (fun ζ : BSphere d ↦ Real.circleAverage (fun w : ℂ ↦ ‖g (w • ζ.1)‖ ^ p) 0 ρ)
        (complexSphereMeasure d) := by
    simp_rw [← hsl_eq ρ]
    let F : BSphere d → ℝ → ℝ := fun ζ θ ↦
      ‖g ((ρ : ℂ) • (circlePhaseSphereHomeomorph d θ ζ).1)‖ ^ p
    have hc' : Continuous (Function.uncurry F) := (hc ρ hρ0 hρ1).comp (Continuous.subtype_mk
      ((show Continuous fun q : BSphere d × ℝ ↦ exp ((q.2 : ℂ) * I) • (q.1 : BSpace d) by
        fun_prop).congr fun q ↦ (coe_circlePhaseSphereHomeomorph_apply q.2 q.1).symm) _)
    exact bsphere_int _ ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hc' 0 (2 * Real.pi)).const_smul ((2 * Real.pi)⁻¹))
  have h1 := hsl_eq r₁; have h2 := hsl_eq r₂; simp_rw [h1, h2]
  refine integral_mono (hint_sl r₁ hr₁ (hr12.trans_lt hr₂)) (hint_sl r₂ (hr₁.trans hr12) hr₂)
    fun ζ ↦ circleAverage_norm_rpow_mono_of_pos
      (hg.comp (differentiable_id.smul_const ζ.1).differentiableOn
        fun _ hw ↦ csmul_sphere_mem_ball hw ζ) hp hr₁ hr12 hr₂

/-- For `[NeZero d]`, `0 < p`, and `0 ≤ r < 1`, any holomorphic function `g` on the open Euclidean
unit ball satisfies `‖g 0‖ ^ p ≤ ∫ ζ, ‖g (r • ζ)‖ ^ p ∂(complexSphereMeasure d)`. -/
theorem norm_rpow_zero_le_integral_complexSphereMeasure {d : ℕ} [NeZero d]
    {g : EuclideanSpace ℂ (Fin d) → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {p r : ℝ} (hp : 0 < p) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖g 0‖ ^ p ≤ ∫ ζ, ‖g ((r : ℂ) • ζ.1)‖ ^ p ∂(complexSphereMeasure d) := by
  simpa [integral_const] using integral_complexSphereMeasure_norm_rpow_mono hg hp le_rfl hr0 hr1

/-- **Zero-Free Spherical Log-Mean Identity**: if `g` is holomorphic and nonvanishing on the open
Euclidean unit ball (`NeZero d`), then for `0 ≤ r < 1` and any `p : ℝ`,
`Real.log (‖g 0‖ ^ p) = ∫ ζ, Real.log (‖g (r • ζ)‖ ^ p) ∂(complexSphereMeasure d)`. -/
theorem integral_complexSphereMeasure_log_norm_rpow_eq {d : ℕ} [NeZero d]
    {g : EuclideanSpace ℂ (Fin d) → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hne : ∀ z ∈ Metric.ball 0 1, g z ≠ 0) (p : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.log (‖g 0‖ ^ p) = ∫ ζ, Real.log (‖g ((r : ℂ) • ζ.1)‖ ^ p) ∂(complexSphereMeasure d) := by
  have hr_mem := smul_sphere_mem_ball (d := d) hr0 hr1
  have hlog (ζ : BSphere d) :
      Real.log (‖g ((r : ℂ) • ζ.1)‖ ^ p) = p * Real.log ‖g ((r : ℂ) • ζ.1)‖ :=
    Real.log_rpow (norm_pos_iff.mpr (hne _ (hr_mem ζ))) _
  rw [integral_congr_ae (Eventually.of_forall hlog), integral_const_mul,
    Real.log_rpow (norm_pos_iff.mpr (hne 0 (mem_ball_self zero_lt_one)))]; congr 1
  have hcont : Continuous fun ζ : BSphere d ↦ Real.log ‖g ((r : ℂ) • ζ.1)‖ :=
    Continuous.log ((hg.continuousOn.comp_continuous (by fun_prop) hr_mem).norm)
      fun ζ ↦ norm_ne_zero_iff.mpr (hne _ (hr_mem ζ))
  rw [integral_complexSphereMeasure_eq_integral_slice d (bsphere_int _ hcont)]
  have hsl (ζ : BSphere d) : (2 * Real.pi)⁻¹ • (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖g ((r : ℂ) • (circlePhaseSphereHomeomorph d θ ζ).1)‖) = Real.log ‖g 0‖ := by
    simp_rw [smul_circlePhaseSphereHomeomorph_eq_circleMap]
    change Real.circleAverage (fun w : ℂ ↦ Real.log ‖g (w • ζ.1)‖) 0 r = _
    have han : AnalyticOnNhd ℂ (fun w : ℂ ↦ g (w • ζ.1)) (ball 0 1) :=
      (hg.comp (differentiable_id.smul_const ζ.1).differentiableOn
        fun _ hw ↦ csmul_sphere_mem_ball hw ζ).analyticOnNhd isOpen_ball
    have hcb : closedBall (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 :=
      closedBall_subset_ball (by rw [abs_of_nonneg hr0]; exact hr1)
    simpa using (han.mono hcb).circleAverage_log_norm_of_ne_zero
      fun _ hw ↦ hne _ (csmul_sphere_mem_ball (hcb hw) ζ)
  rw [integral_congr_ae (Eventually.of_forall hsl), integral_const, probReal_univ, one_smul]

/-- Predicate expressing that `f : EuclideanSpace ℂ (Fin d) → ℂ` belongs to the unit-ball Hardy
space $H^p(\mathbb{B}^d)$ (`p : ℝ≥0∞`). -/
def IsInBallHardy (d : ℕ) (p : ℝ≥0∞) (f : EuclideanSpace ℂ (Fin d) → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧
    if p = ⊤ then ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1, ‖f z‖ ≤ C
    else ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ ζ, ‖f ((r : ℂ) • ζ.1)‖ ^ p.toReal ∂(complexSphereMeasure d) ≤ M

/-- Explicit formula for `Complex.IsInBallHardy`. -/
lemma isInBallHardy_def (d : ℕ) (p : ℝ≥0∞) (f : EuclideanSpace ℂ (Fin d) → ℂ) :
    IsInBallHardy d p f = (DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      if p = ⊤ then ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1, ‖f z‖ ≤ C
      else ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ioo (0 : ℝ) 1,
        ∫ ζ, ‖f ((r : ℂ) • ζ.1)‖ ^ p.toReal ∂(complexSphereMeasure d) ≤ M) := by
  rw [IsInBallHardy]

@[simp, grind =] lemma isInBallHardy_top_iff {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ} :
    IsInBallHardy d ⊤ f ↔ DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1, ‖f z‖ ≤ C := by
  simp [IsInBallHardy]

lemma isInBallHardy_of_ne_top_iff {d : ℕ} {p : ℝ≥0∞} (hp : p ≠ ⊤)
    {f : EuclideanSpace ℂ (Fin d) → ℂ} : IsInBallHardy d p f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ioo (0 : ℝ) 1,
        ∫ ζ, ‖f ((r : ℂ) • ζ.1)‖ ^ p.toReal ∂(complexSphereMeasure d) ≤ M := by
  simp [IsInBallHardy, hp]

/-- Every element of `Complex.HInftyAlg (Metric.ball 0 1)` extends by zero to `IsInBallHardy d ⊤`.
-/
lemma HInftyAlg.isInBallHardy_top {d : ℕ}
    (F : HInftyAlg (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1)) :
    IsInBallHardy d ⊤ (bcfZeroExtendOn (Metric.ball 0 1) F.1) :=
  isInBallHardy_top_iff.mpr
    ⟨F.2, ‖F.1‖, norm_nonneg F.1, fun z _ ↦ norm_bcfZeroExtendOn_le _ F.1 z⟩

/-- Canonical bundling of an `IsInBallHardy d ⊤` function into `Complex.HInftyAlg`. -/
noncomputable def IsInBallHardy.toHInftyAlg {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hf : IsInBallHardy d ⊤ f) : HInftyAlg (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :=
  HInftyAlg.of _ (isInBallHardy_top_iff.mp hf).1 (isInBallHardy_top_iff.mp hf).2.choose_spec.2

@[simp, grind =] lemma IsInBallHardy.toHInftyAlg_apply {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hf : IsInBallHardy d ⊤ f) (z : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    (hf.toHInftyAlg).1 z = f z.1 := by
  rw [IsInBallHardy.toHInftyAlg, HInftyAlg.of_apply]

/-- The Hardy-space norm (or quasinorm for `0 < p < 1`) on the Euclidean unit ball. -/
noncomputable def ballHardyNorm (d : ℕ) (p : ℝ≥0∞) (f : EuclideanSpace ℂ (Fin d) → ℂ) : ℝ :=
  if p = ⊤ then sSup ((fun z ↦ ‖f z‖) '' Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1)
  else (⨆ r ∈ Ioo (0 : ℝ) 1,
    ∫ ζ, ‖f ((r : ℂ) • ζ.1)‖ ^ p.toReal ∂(complexSphereMeasure d)) ^ (1 / p.toReal)

/-- Explicit formula for `Complex.ballHardyNorm`. -/
lemma ballHardyNorm_def (d : ℕ) (p : ℝ≥0∞) (f : EuclideanSpace ℂ (Fin d) → ℂ) :
    ballHardyNorm d p f =
      if p = ⊤ then sSup ((fun z ↦ ‖f z‖) '' Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1)
      else (⨆ r ∈ Ioo (0 : ℝ) 1,
        ∫ ζ, ‖f ((r : ℂ) • ζ.1)‖ ^ p.toReal ∂(complexSphereMeasure d)) ^ (1 / p.toReal) := by
  rw [ballHardyNorm]

@[simp, grind =] lemma ballHardyNorm_top (d : ℕ) (f : EuclideanSpace ℂ (Fin d) → ℂ) :
    ballHardyNorm d ⊤ f =
      sSup ((fun z ↦ ‖f z‖) '' Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) := by
  simp [ballHardyNorm]

lemma ballHardyNorm_of_ne_top (d : ℕ) {p : ℝ≥0∞} (hp : p ≠ ⊤) (f : EuclideanSpace ℂ (Fin d) → ℂ) :
    ballHardyNorm d p f = (⨆ r ∈ Ioo (0 : ℝ) 1,
      ∫ ζ, ‖f ((r : ℂ) • ζ.1)‖ ^ p.toReal ∂(complexSphereMeasure d)) ^ (1 / p.toReal) := by
  simp [ballHardyNorm, hp]

/-- Pointwise supremum bound `‖f z‖ ≤ ballHardyNorm d ⊤ f` on `Metric.ball 0 1`. -/
theorem IsInBallHardy.norm_le_ballHardyNorm_top {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hf : IsInBallHardy d ⊤ f) {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ Metric.ball 0 1) :
    ‖f z‖ ≤ ballHardyNorm d ⊤ f := by
  obtain ⟨_, C, _, hC⟩ := isInBallHardy_top_iff.mp hf; rw [ballHardyNorm_top]
  exact le_csSup ⟨C, by rintro _ ⟨w, hw, rfl⟩; exact hC w hw⟩ ⟨z, hz, rfl⟩

/-- The Korányi admissible approach region
$D_\alpha(\zeta) = \{z \in \mathbb{B}^d : |1 - \langle \zeta, z \rangle| < \frac{\alpha}{2}
(1 - \|z\|^2)\}$ at $\zeta \in \partial\mathbb{B}^d$. -/
def koranyiRegion {d : ℕ} (α : ℝ)
    (ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) : Set (EuclideanSpace ℂ (Fin d)) :=
  {z ∈ Metric.ball 0 1 | ‖1 - inner ℂ ζ.1 z‖ < (α / 2) * (1 - ‖z‖ ^ 2)}

/-- Explicit formula for `Complex.koranyiRegion`. -/
lemma koranyiRegion_def {d : ℕ} (α : ℝ) (ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    koranyiRegion α ζ = {z ∈ Metric.ball 0 1 |
      ‖1 - inner ℂ ζ.1 z‖ < (α / 2) * (1 - ‖z‖ ^ 2)} := by
  rw [koranyiRegion]

@[simp, grind =] lemma mem_koranyiRegion_iff {d : ℕ} {α : ℝ}
    {ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1} {z : EuclideanSpace ℂ (Fin d)} :
    z ∈ koranyiRegion α ζ ↔
      z ∈ Metric.ball 0 1 ∧ ‖1 - inner ℂ ζ.1 z‖ < (α / 2) * (1 - ‖z‖ ^ 2) := by
  rw [koranyiRegion]; rfl

/-- Admissible (Korányi) boundary convergence of `f` to `L` at `ζ ∈ ∂𝔹^d` across all apertures
`1 < α`. -/
def HasKoranyiLimitAt {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) (L : ℂ) : Prop :=
  ∀ α : ℝ, 1 < α → Tendsto f (𝓟 (koranyiRegion α ζ) ⊓ 𝓝 ζ.1) (𝓝 L)

/-- Explicit formula for `Complex.HasKoranyiLimitAt`. -/
lemma hasKoranyiLimitAt_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) (L : ℂ) : HasKoranyiLimitAt f ζ L =
      ∀ α : ℝ, 1 < α → Tendsto f (𝓟 (koranyiRegion α ζ) ⊓ 𝓝 ζ.1) (𝓝 L) := by
  rw [HasKoranyiLimitAt]

@[simp, grind =] lemma hasKoranyiLimitAt_iff {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1} {L : ℂ} : HasKoranyiLimitAt f ζ L ↔
      ∀ α : ℝ, 1 < α → Tendsto f (𝓟 (koranyiRegion α ζ) ⊓ 𝓝 ζ.1) (𝓝 L) := by
  rw [HasKoranyiLimitAt]

/-- Admissible Korányi convergence at `ζ` implies radial boundary convergence as `r → 1⁻`. -/
theorem HasKoranyiLimitAt.tendsto_radial {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1} {L : ℂ} (h : HasKoranyiLimitAt f ζ L) :
    Tendsto (fun r : ℝ ↦ f ((r : ℂ) • ζ.1)) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  have hlim : Tendsto (fun r : ℝ ↦ (r : ℂ) • ζ.1) (𝓝[<] (1 : ℝ)) (𝓝 ζ.1) := by
    simpa only [ofReal_one, one_smul] using ((continuous_ofReal.continuousAt
      (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).smul_const ζ.1
  refine (hasKoranyiLimitAt_iff.mp h 2 one_lt_two).comp
    (tendsto_inf.mpr ⟨tendsto_principal.mpr ?_, hlim⟩)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hz1 : ‖ζ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ζ.2
  have hnr : ‖(r : ℂ) • ζ.1‖ = r := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hz1, mul_one]
  rw [mem_koranyiRegion_iff]; refine ⟨mem_ball_zero_iff.mpr (hnr.trans_lt hr.2), ?_⟩
  have hiz : inner ℂ ζ.1 ((r : ℂ) • ζ.1) = (r : ℂ) := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hz1]; norm_num
  rw [hiz, show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hr.2.le), hnr]; nlinarith [hr.1, hr.2]

/-- Radial / Korányi boundary value `f^*(ζ) = lim_{r → 1⁻} f(r • ζ)` on `∂𝔹^d`. -/
noncomputable def koranyiBoundaryValue {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) : ℂ :=
  limUnder (𝓝[<] (1 : ℝ)) (fun r : ℝ ↦ f ((r : ℂ) • ζ.1))

/-- Explicit formula for `Complex.koranyiBoundaryValue`. -/
lemma koranyiBoundaryValue_def {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ)
    (ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    koranyiBoundaryValue f ζ = limUnder (𝓝[<] (1 : ℝ)) (fun r : ℝ ↦ f ((r : ℂ) • ζ.1)) := by
  rw [koranyiBoundaryValue]

/-- If `f ((r : ℂ) • ζ)` converges radially to `L` as `r → 1⁻`, then
`koranyiBoundaryValue f ζ = L`. -/
lemma koranyiBoundaryValue_eq_of_tendsto_radial {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1} {L : ℂ}
    (h : Tendsto (fun r : ℝ ↦ f ((r : ℂ) • ζ.1)) (𝓝[<] (1 : ℝ)) (𝓝 L)) :
    koranyiBoundaryValue f ζ = L := by
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
  rw [koranyiBoundaryValue_def]; exact h.limUnder_eq

/-- If `f` has Korányi limit `L` at `ζ`, then `koranyiBoundaryValue f ζ = L`. -/
lemma HasKoranyiLimitAt.koranyiBoundaryValue_eq {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1} {L : ℂ} (h : HasKoranyiLimitAt f ζ L) :
    koranyiBoundaryValue f ζ = L := koranyiBoundaryValue_eq_of_tendsto_radial h.tendsto_radial

private lemma ae_Ioc_two_pi_of_ae_unitAddCircle (P : UnitAddCircle → Prop)
    (hP : ∀ᵐ t : UnitAddCircle ∂volume, P t) :
    volume {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) |
      ¬ P (((2 * Real.pi)⁻¹ * θ : ℝ) : UnitAddCircle)} = 0 := by
  let N := toMeasurable volume {t | ¬ P t}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hP
  have hqm : MeasurableSet ((QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' N) :=
    hNm.preimage QuotientAddGroup.continuous_mk.measurable
  have hIoc0 :
      volume (((QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' N) ∩ Ioc (0 : ℝ) 1) = 0 := by
    have hmp : MeasurePreserving (QuotientAddGroup.mk : ℝ → UnitAddCircle)
        (volume.restrict (Ioc (0 : ℝ) 1)) volume := by
      simpa using UnitAddCircle.measurePreserving_mk 0
    rw [← Measure.restrict_apply hqm, hmp.measure_preimage hNm.nullMeasurableSet, hN0]
  have hsc0 : volume ((fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * θ) ⁻¹'
      (((QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' N) ∩ Ioc (0 : ℝ) 1)) = 0 := by
    rw [Real.volume_preimage_mul_left (inv_ne_zero Real.two_pi_pos.ne'), hIoc0, mul_zero]
  refine measure_mono_null ?_ hsc0
  refine fun θ hθ ↦ ⟨subset_toMeasurable _ _ hθ.2,
    mul_pos (inv_pos.mpr Real.two_pi_pos) hθ.1.1, ?_⟩
  change (2 * Real.pi)⁻¹ * θ ≤ 1; rw [inv_mul_eq_div, div_le_one Real.two_pi_pos]; exact hθ.1.2

private def radialCauchySet {d : ℕ} (f : BSpace d → ℂ) : Set (BSphere d) :=
  ⋂ m : ℕ, ⋃ k : ℕ, ⋂ (q₁ : {q : ℚ // (q : ℝ) ∈ Ioo (1 - 1 / ((k : ℝ) + 1)) 1})
    (q₂ : {q : ℚ // (q : ℝ) ∈ Ioo (1 - 1 / ((k : ℝ) + 1)) 1}),
    {ζ | ‖f (((q₁.1 : ℝ) : ℂ) • ζ.1) - f (((q₂.1 : ℝ) : ℂ) • ζ.1)‖ ≤ 1 / ((m : ℝ) + 1)}

private lemma measurableSet_radialCauchySet {d : ℕ} {f : BSpace d → ℂ}
    (hf : ContinuousOn f (ball 0 1)) : MeasurableSet (radialCauchySet f) := by
  refine MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun k ↦
    MeasurableSet.iInter fun q₁ ↦ MeasurableSet.iInter fun q₂ ↦ ?_
  have hk : 0 ≤ 1 - 1 / ((k : ℝ) + 1) :=
    sub_nonneg.mpr ((div_le_one (by positivity : (0 : ℝ) < k + 1)).mpr (by linarith))
  have hc (q : {q : ℚ // (q : ℝ) ∈ Ioo (1 - 1 / ((k : ℝ) + 1)) 1}) :
      Continuous (fun ζ : BSphere d ↦ f (((q.1 : ℝ) : ℂ) • ζ.1)) :=
    hf.comp_continuous (by fun_prop) (smul_sphere_mem_ball (hk.trans q.2.1.le) q.2.2)
  exact (isClosed_le ((hc q₁).sub (hc q₂)).norm continuous_const).measurableSet

private lemma mem_radialCauchySet_iff_exists_tendsto {d : ℕ} {f : BSpace d → ℂ}
    (hf : ContinuousOn f (ball 0 1)) (ζ : BSphere d) :
    ζ ∈ radialCauchySet f ↔
      ∃ L : ℂ, Tendsto (fun r : ℝ ↦ f ((r : ℂ) • ζ.1)) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
  constructor
  · intro hζ; rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩; obtain ⟨m, hm⟩ := exists_nat_gt (3 / ε)
    have hm_lt : 3 / ((m : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < m + 1)]
      exact ((div_lt_iff₀ hε).mp (hm.trans (lt_add_one (m : ℝ)))).trans_eq (mul_comm _ _)
    obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp hζ m)
    have hk0 : 0 ≤ 1 - 1 / ((k : ℝ) + 1) :=
      sub_nonneg.mpr ((div_le_one (by positivity : (0 : ℝ) < k + 1)).mpr (by linarith))
    let J : Set ℝ := Ioo (1 - 1 / ((k : ℝ) + 1)) 1
    refine ⟨(fun r : ℝ ↦ f ((r : ℂ) • ζ.1)) '' J, image_mem_map
      (Ioo_mem_nhdsLT (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])), ?_⟩
    rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
    have hclose (r : ℝ) (hr : r ∈ J) : ∃ q : {q : ℚ // (q : ℝ) ∈ J},
        ‖f ((r : ℂ) • ζ.1) - f (((q.1 : ℝ) : ℂ) • ζ.1)‖ < 1 / ((m : ℝ) + 1) := by
      have hcr : ContinuousAt (fun s : ℝ ↦ f ((s : ℂ) • ζ.1)) r :=
        ContinuousAt.comp (hf.continuousAt (isOpen_ball.mem_nhds
          (smul_sphere_mem_ball (hk0.trans hr.1.le) hr.2 ζ))) (by fun_prop)
      obtain ⟨U, hUs, hUo, hrU⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem
        (isOpen_Ioo.mem_nhds hr) (Metric.tendsto_nhds.mp hcr (1 / ((m : ℝ) + 1)) (by positivity)))
      obtain ⟨q, hqU⟩ := Rat.denseRange_cast.exists_mem_open hUo ⟨r, hrU⟩
      obtain ⟨hqJ, hqd⟩ := hUs hqU
      rw [mem_ofPred_eq, dist_eq_norm, norm_sub_rev] at hqd; exact ⟨⟨q, hqJ⟩, hqd⟩
    obtain ⟨q₁, hq₁⟩ := hclose r₁ hr₁; obtain ⟨q₂, hq₂⟩ := hclose r₂ hr₂
    have hmid : ‖f (((q₁.1 : ℝ) : ℂ) • ζ.1) - f (((q₂.1 : ℝ) : ℂ) • ζ.1)‖ ≤ 1 / ((m : ℝ) + 1) :=
      mem_iInter.mp (mem_iInter.mp hk q₁) q₂
    have ht1 := norm_sub_le_norm_sub_add_norm_sub (f ((r₁ : ℂ) • ζ.1))
      (f (((q₁.1 : ℝ) : ℂ) • ζ.1)) (f ((r₂ : ℂ) • ζ.1))
    have ht2 := norm_sub_le_norm_sub_add_norm_sub (f (((q₁.1 : ℝ) : ℂ) • ζ.1))
      (f (((q₂.1 : ℝ) : ℂ) • ζ.1)) (f ((r₂ : ℂ) • ζ.1))
    rw [norm_sub_rev (f (((q₂.1 : ℝ) : ℂ) • ζ.1)) (f ((r₂ : ℂ) • ζ.1))] at ht2; rw [dist_eq_norm]
    have h3 : (1 : ℝ) / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) =
        3 / ((m : ℝ) + 1) := by ring
    exact (ht1.trans (add_le_add_right ht2 _)).trans_lt (by linarith [hq₁, hq₂, hmid, hm_lt, h3])
  · rintro ⟨L, hL⟩; refine mem_iInter.mpr fun m ↦ ?_
    obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL (1 / (2 * ((m : ℝ) + 1)))
      (by positivity)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine mem_iUnion.mpr ⟨k, mem_iInter.mpr fun q₁ ↦ mem_iInter.mpr fun q₂ ↦ ?_⟩
    have hd (q : {q : ℚ // (q : ℝ) ∈ Ioo (1 - 1 / ((k : ℝ) + 1)) 1}) :
        ‖f (((q.1 : ℝ) : ℂ) • ζ.1) - L‖ < 1 / (2 * ((m : ℝ) + 1)) := by
      simpa [dist_eq_norm] using hδ_lim q.2.2 (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr q.2.2)]; linarith [q.2.1])
    have htri := norm_sub_le_norm_sub_add_norm_sub (f (((q₁.1 : ℝ) : ℂ) • ζ.1)) L
      (f (((q₂.1 : ℝ) : ℂ) • ζ.1))
    rw [norm_sub_rev L (f (((q₂.1 : ℝ) : ℂ) • ζ.1))] at htri
    have hhalf : (1 : ℝ) / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) :=
      by field_simp; ring
    exact htri.trans (by linarith [hd q₁, hd q₂, hhalf])

private lemma bcfZeroExtend_slice_eventuallyEq {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g) (θ : ℝ) :
    (fun r : ℝ ↦ bcfZeroExtend (toHInftyBanachAlg hg).1
      ((r : ℂ) * (AddCircle.toCircle (((2 * Real.pi)⁻¹ * θ : ℝ) : UnitAddCircle) : ℂ)))
      =ᶠ[𝓝[<] (1 : ℝ)] fun r : ℝ ↦ g ((r : ℂ) * exp ((θ : ℂ) * I)) := by
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hw : (r : ℂ) * exp ((θ : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
      norm_exp_ofReal_mul_I, mul_one]; exact hr.2
  rw [AddCircle.toCircle_apply_mk,
    show 2 * Real.pi / 1 * ((2 * Real.pi)⁻¹ * θ) = θ by field_simp [Real.two_pi_pos.ne'],
    Circle.coe_exp, bcfZeroExtend_of_mem _ hw, coe_toHInftyBanachAlg_apply]

/-- **Radial Fatou Theorem on the Euclidean Unit Ball**: every bounded holomorphic function
`f` (`IsInBallHardy d ⊤ f`) converges radially to `koranyiBoundaryValue f ζ` at
`complexSphereMeasure d`-almost every `ζ ∈ ∂𝔹^d`. -/
theorem IsInBallHardy.ae_tendsto_radial_koranyiBoundaryValue {d : ℕ}
    {f : EuclideanSpace ℂ (Fin d) → ℂ} (hf : IsInBallHardy d ⊤ f) :
    ∀ᵐ ζ ∂(complexSphereMeasure d),
      Tendsto (fun r : ℝ ↦ f ((r : ℂ) • ζ.1)) (𝓝[<] (1 : ℝ)) (𝓝 (koranyiBoundaryValue f ζ)) := by
  obtain ⟨hfd, C, hC0, hC⟩ := isInBallHardy_top_iff.mp hf
  have hnull : complexSphereMeasure d (radialCauchySet f)ᶜ = 0 := by
    rw [complexSphereMeasure_eq_zero_iff_ae_slice_eq_zero d
      (measurableSet_radialCauchySet hfd.continuousOn).compl]
    refine Eventually.of_forall fun ζ ↦ ?_
    have hg : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (fun w : ℂ ↦ f (w • ζ.1)) :=
      isBoundedHolomorphicOn_iff.mpr
        ⟨hfd.comp (differentiable_id.smul_const ζ.1).differentiableOn
          fun _ hw ↦ csmul_sphere_mem_ball hw ζ,
          C, hC0, fun _ hw ↦ hC _ (csmul_sphere_mem_ball hw ζ)⟩
    have hae := ae_Ioc_two_pi_of_ae_unitAddCircle
      (fun t ↦ ∃ L : ℂ, HasRadialBoundaryLimitAt (toHInftyBanachAlg hg) t L)
      (fatouRadialLimitProperty (toHInftyBanachAlg hg))
    refine measure_mono_null (fun θ hθ ↦ ?_) hae; refine ⟨hθ.1, fun ⟨L, hL⟩ ↦ hθ.2 ?_⟩
    rw [mem_radialCauchySet_iff_exists_tendsto hfd.continuousOn]
    exact ⟨L, ((hasRadialBoundaryLimitAt_iff.mp hL).congr'
      (bcfZeroExtend_slice_eventuallyEq hg θ)).congr fun r ↦ by simp [smul_smul]⟩
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ζ hζ
  obtain ⟨L, hL⟩ :=
    (mem_radialCauchySet_iff_exists_tendsto hfd.continuousOn ζ).mp (by simpa using hζ)
  rwa [koranyiBoundaryValue_eq_of_tendsto_radial hL]

private noncomputable def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_mem_Ioo (n : ℕ) : radialSeq n ∈ Ioo (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  exact ⟨sub_pos.mpr ((div_lt_one hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])),
    sub_lt_self 1 (by positivity)⟩

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by dsimp [Function.comp_def]; push_cast; ring_nf
    rw [← sub_zero (1 : ℝ)]; exact tendsto_const_nhds.sub h0,
    Eventually.of_forall fun n ↦ (radialSeq_mem_Ioo n).2⟩

/-- For any `f` in `IsInBallHardy d ⊤`, `koranyiBoundaryValue f` is `AEStronglyMeasurable` with
respect to `complexSphereMeasure d`. -/
theorem IsInBallHardy.aestronglyMeasurable_koranyiBoundaryValue {d : ℕ}
    {f : EuclideanSpace ℂ (Fin d) → ℂ} (hf : IsInBallHardy d ⊤ f) :
    AEStronglyMeasurable (koranyiBoundaryValue f) (complexSphereMeasure d) :=
  aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦
    ((isInBallHardy_top_iff.mp hf).1.continuousOn.comp_continuous (by fun_prop)
      (smul_sphere_mem_ball (radialSeq_mem_Ioo n).1.le
        (radialSeq_mem_Ioo n).2)).aestronglyMeasurable)
    (hf.ae_tendsto_radial_koranyiBoundaryValue.mono fun _ hζ ↦ hζ.comp tendsto_radialSeq)

/-- Essential boundary norm bound `‖koranyiBoundaryValue f ζ‖ ≤ ballHardyNorm d ⊤ f` for
`complexSphereMeasure d`-almost every `ζ`. -/
theorem IsInBallHardy.ae_norm_koranyiBoundaryValue_le_ballHardyNorm_top {d : ℕ}
    {f : EuclideanSpace ℂ (Fin d) → ℂ} (hf : IsInBallHardy d ⊤ f) :
    ∀ᵐ ζ ∂(complexSphereMeasure d), ‖koranyiBoundaryValue f ζ‖ ≤ ballHardyNorm d ⊤ f := by
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
  refine hf.ae_tendsto_radial_koranyiBoundaryValue.mono fun ζ hζ ↦ le_of_tendsto hζ.norm ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact hf.norm_le_ballHardyNorm_top (smul_sphere_mem_ball hr.1.le hr.2 ζ)

/-- **Rudin's Radial Boundary Non-Attainment Theorem**: if `G : EuclideanSpace ℂ (Fin d) → ℂ` is
holomorphic on `Metric.ball 0 1` and maps `Metric.ball 0 1` strictly into the open unit disc
(`‖G z‖ < 1`), then at `complexSphereMeasure d`-almost every `ζ ∈ ∂𝔹^d`, `G` converges radially
to `koranyiBoundaryValue G ζ` and `koranyiBoundaryValue G ζ ≠ 1`. -/
theorem ae_radialLimit_ne_one_of_mapsTo_unitBall {d : ℕ}
    {G : EuclideanSpace ℂ (Fin d) → ℂ} (hG : DifferentiableOn ℂ G (Metric.ball 0 1))
    (hmap : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1, ‖G z‖ < 1) :
    ∀ᵐ ζ ∂(complexSphereMeasure d),
      Tendsto (fun r : ℝ ↦ G ((r : ℂ) • ζ.1)) (𝓝[<] (1 : ℝ)) (𝓝 (koranyiBoundaryValue G ζ)) ∧
        koranyiBoundaryValue G ζ ≠ 1 := by
  have hGH : IsInBallHardy d ⊤ G :=
    isInBallHardy_top_iff.mpr ⟨hG, 1, zero_le_one, fun z hz ↦ (hmap z hz).le⟩
  let S₁ : Set (BSphere d) := ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n : {n : ℕ // N ≤ n},
    {ζ | ‖G ((radialSeq n.1 : ℂ) • ζ.1) - 1‖ ≤ 1 / ((m : ℝ) + 1)}
  have hS₁_meas : MeasurableSet S₁ :=
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun n ↦
      (isClosed_le (((hG.continuousOn.comp_continuous (by fun_prop)
        (smul_sphere_mem_ball (radialSeq_mem_Ioo n.1).1.le (radialSeq_mem_Ioo n.1).2)).sub
          continuous_const).norm) continuous_const).measurableSet
  have hS₁_iff (ζ : BSphere d) {L : ℂ}
      (hL : Tendsto (fun r : ℝ ↦ G ((r : ℂ) • ζ.1)) (𝓝[<] (1 : ℝ)) (𝓝 L)) : ζ ∈ S₁ ↔ L = 1 := by
    constructor
    · intro hζ; have hseq := ((hL.comp tendsto_radialSeq).sub_const 1).norm
      have hle_m (m : ℕ) : ‖L - 1‖ ≤ 1 / ((m : ℝ) + 1) := by
        obtain ⟨N, hN⟩ := mem_iUnion.mp (mem_iInter.mp hζ m)
        exact le_of_tendsto hseq (eventually_atTop.mpr ⟨N, fun n hn ↦ mem_iInter.mp hN ⟨n, hn⟩⟩)
      have hle0 : ‖L - 1‖ ≤ 0 := by
        by_contra hlt; push Not at hlt; obtain ⟨m, hm⟩ := exists_nat_one_div_lt hlt
        linarith [hle_m m]
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
    · intro hL1; refine mem_iInter.mpr fun m ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hL1 ▸ hL.comp tendsto_radialSeq)
        (1 / ((m : ℝ) + 1)) (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))
      refine mem_iUnion.mpr ⟨N, mem_iInter.mpr fun n ↦ ?_⟩
      exact (show ‖G ((radialSeq n.1 : ℂ) • ζ.1) - 1‖ < 1 / ((m : ℝ) + 1)
        by simpa [dist_eq_norm] using hN n.1 n.2).le
  have hS₁_null : complexSphereMeasure d S₁ = 0 := by
    rw [complexSphereMeasure_eq_zero_iff_ae_slice_eq_zero d hS₁_meas]
    refine Eventually.of_forall fun ζ ↦ ?_; let g : ℂ → ℂ := fun w ↦ 1 - G (w • ζ.1)
    have hg_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g := isBoundedHolomorphicOn_iff.mpr
      ⟨(differentiableOn_const 1).sub (hG.comp (differentiable_id.smul_const ζ.1).differentiableOn
        fun _ hw ↦ csmul_sphere_mem_ball hw ζ), 2, by norm_num, fun w hw ↦ (norm_sub_le 1 _).trans
        (by have hw1 := (hmap _ (csmul_sphere_mem_ball hw ζ)).le; rw [norm_one]; linarith)⟩
    let gB := toHInftyBanachAlg hg_bh
    have hgB_ne : gB ≠ 0 := fun h0 ↦ by
      have hz0 : g 0 = 0 := by
        simpa [gB, coe_toHInftyBanachAlg_apply] using congrArg
          (fun u : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ u.1 ⟨0, mem_ball_self zero_lt_one⟩) h0
      have hlt1 : ‖G 0‖ < 1 := hmap 0 (mem_ball_self zero_lt_one)
      have hG0 : G 0 = 1 := (sub_eq_zero.mp (by simpa [g] using hz0)).symm
      rw [hG0, norm_one] at hlt1; exact lt_irrefl _ hlt1
    obtain ⟨C, v, hC_in, hv_out, hfac⟩ := exists_inner_outer_mul_eq hgB_ne
    have hae_nz : ∀ᵐ t : UnitAddCircle ∂volume,
        ∃ L : ℂ, HasRadialBoundaryLimitAt gB t L ∧ L ≠ 0 := by
      filter_upwards [hC_in.2, hv_out.2.1, hv_out.2.2.1] with t ⟨L₁, hL₁, hn₁⟩ ⟨L₂, hL₂⟩ hv_nz
      exact ⟨L₁ * L₂, hfac ▸ hL₁.mul hL₂, mul_ne_zero (norm_ne_zero_iff.mp (hn₁ ▸ one_ne_zero))
        (by rwa [← hL₂.radialBoundaryValue_eq])⟩
    have hae := ae_Ioc_two_pi_of_ae_unitAddCircle
      (fun t ↦ ∃ L : ℂ, HasRadialBoundaryLimitAt gB t L ∧ L ≠ 0) hae_nz
    refine measure_mono_null (fun θ hθ ↦ ?_) hae; refine ⟨hθ.1, fun ⟨L, hL, hL_nz⟩ ↦ ?_⟩
    have hgt : Tendsto (fun r : ℝ ↦ 1 - G ((r : ℂ) •
        (circlePhaseSphereHomeomorph d θ ζ).1)) (𝓝[<] (1 : ℝ)) (𝓝 L) :=
      ((hasRadialBoundaryLimitAt_iff.mp hL).congr'
        (bcfZeroExtend_slice_eventuallyEq hg_bh θ)).congr fun r ↦ by simp [g, smul_smul]
    have hGt : Tendsto (fun r : ℝ ↦ G ((r : ℂ) •
        (circlePhaseSphereHomeomorph d θ ζ).1)) (𝓝[<] (1 : ℝ)) (𝓝 (1 - L)) :=
      (tendsto_const_nhds.sub hgt).congr fun r ↦ by ring
    exact hL_nz (by linear_combination -((hS₁_iff _ hGt).mp hθ.2))
  filter_upwards [hGH.ae_tendsto_radial_koranyiBoundaryValue,
    compl_mem_ae_iff.mpr hS₁_null] with ζ hrad hnS₁
  exact ⟨hrad, fun h1 ↦ hnS₁ ((hS₁_iff ζ hrad).mpr h1)⟩

end Complex
