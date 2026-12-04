module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Dorronsoro's Scalar $L^2$ Affine Approximation Theorem on $\mathbb{R}^d$

This module proves Dorronsoro's quantitative scalar $L^2$ affine-approximation square-function
theorem for compactly supported Lipschitz functions on $\mathbb{R}^d$ using smooth dyadic
mollification and Plancherel's theorem.

## Main declarations

* `MeasureTheory.dorronsoroBump`, `MeasureTheory.dorronsoroKernel`,
  `MeasureTheory.dorronsoroMollifyScalar`, `MeasureTheory.dorronsoroMollify`: smooth radial
  unit-mass mollifiers at dyadic scales and mollified approximations of scalar/vector Lipschitz
  maps.
* `MeasureTheory.dorronsoro_fourier_energy_le`: Fatou-based $L^2$ Fourier gradient-energy bound
  for compactly supported Lipschitz functions without invoking weak derivatives.
* `MeasureTheory.dorronsoro_scalar_tsum_le`: scalar Dorronsoro $L^2$ affine-approximation
  square-function bound.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure Convolution FourierTransform
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace FourierTransform Pointwise

namespace MeasureTheory

/-! ### 1. Smooth radial dyadic mollifier and Lipschitz gradient bound -/

section Mollifier

/-- Standard smooth compactly supported radial bump on $\mathbb{R}^d$ with inner radius $1/2$
and outer radius $1$. -/
noncomputable def dorronsoroRawBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Unit-mass smooth radial mollifier $\Phi_d \in C^\infty_c(\mathbb{R}^d)$ supported in
$\overline{B}(0, 1)$, nonnegative, even, and integrating to $1$. -/
noncomputable def dorronsoroBump (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (dorronsoroRawBump d).normed volume z

/-- Dyadically rescaled smooth radial mollifier $\Phi_{d, k}(z) := 2^{-kd} \Phi_d(2^{-k} z)$. -/
noncomputable def dorronsoroKernel (d : ℕ) (k : ℤ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((2 : ℝ) ^ (-k)) ^ d * dorronsoroBump d ((2 : ℝ) ^ (-k) • z)

/-- Dyadically mollified scalar function $(\Phi_{d, k} * f)(u)$. -/
noncomputable def dorronsoroMollifyScalar (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℤ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, dorronsoroKernel d k (u - y) * f y

/-- Dyadically mollified vector map $(\Phi_{d, k} * g)(u) : \mathbb{R}^d \to \mathbb{R}^N$. -/
noncomputable def dorronsoroMollify {d N : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) (k : ℤ)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin N) :=
  ∫ y, dorronsoroKernel d k (u - y) • g y

theorem dorronsoroBump_nonneg (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ dorronsoroBump d z :=
  (dorronsoroRawBump d).nonneg_normed z

theorem dorronsoroBump_contDiff (d : ℕ) : ContDiff ℝ ∞ (dorronsoroBump d) :=
  (dorronsoroRawBump d).contDiff_normed

theorem dorronsoroBump_hasCompactSupport (d : ℕ) : HasCompactSupport (dorronsoroBump d) :=
  (dorronsoroRawBump d).hasCompactSupport_normed

theorem dorronsoroBump_tsupport_subset (d : ℕ) :
    tsupport (dorronsoroBump d) ⊆ Metric.closedBall 0 1 := by
  change tsupport ((dorronsoroRawBump d).normed volume) ⊆ Metric.closedBall 0 1
  rw [(dorronsoroRawBump d).tsupport_normed_eq]
  rfl

@[simp] theorem integral_dorronsoroBump (d : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d), dorronsoroBump d z = 1 :=
  (dorronsoroRawBump d).integral_normed

theorem dorronsoroBump_neg (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    dorronsoroBump d (-z) = dorronsoroBump d z :=
  (dorronsoroRawBump d).normed_neg z

theorem dorronsoroKernel_nonneg (d : ℕ) (k : ℤ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ dorronsoroKernel d k z :=
  mul_nonneg (by positivity) (dorronsoroBump_nonneg d _)

theorem dorronsoroKernel_contDiff (d : ℕ) (k : ℤ) : ContDiff ℝ ∞ (dorronsoroKernel d k) :=
  contDiff_const.mul ((dorronsoroBump_contDiff d).comp (contDiff_const_smul ((2 : ℝ) ^ (-k))))

theorem dorronsoroKernel_tsupport_subset (d : ℕ) (k : ℤ) :
    tsupport (dorronsoroKernel d k) ⊆ Metric.closedBall 0 ((2 : ℝ) ^ k) := by
  refine closure_minimal (fun z hz ↦ ?_) Metric.isClosed_closedBall
  rw [Function.mem_support, dorronsoroKernel] at hz
  have hmem : (2 : ℝ) ^ (-k) • z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    dorronsoroBump_tsupport_subset d
      (subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hz)))
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (by positivity)] at hmem
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖z‖ = (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k) * ‖z‖) := by
        rw [← mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, one_mul]
    _ ≤ (2 : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left hmem (by positivity)
    _ = (2 : ℝ) ^ k := mul_one _

theorem dorronsoroKernel_hasCompactSupport (d : ℕ) (k : ℤ) :
    HasCompactSupport (dorronsoroKernel d k) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ((2 : ℝ) ^ k))
    ((subset_tsupport _).trans (dorronsoroKernel_tsupport_subset d k))

theorem dorronsoroKernel_integrable (d : ℕ) (k : ℤ) :
    Integrable (dorronsoroKernel d k) :=
  (dorronsoroKernel_contDiff d k).continuous.integrable_of_hasCompactSupport
    (dorronsoroKernel_hasCompactSupport d k)

theorem integral_dorronsoroKernel (d : ℕ) (k : ℤ) :
    ∫ z : EuclideanSpace ℝ (Fin d), dorronsoroKernel d k z = 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-k) := zpow_pos two_pos (-k)
  simp only [dorronsoroKernel, integral_const_mul]
  rw [Measure.integral_comp_smul volume (dorronsoroBump d) ((2 : ℝ) ^ (-k)),
    finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hpos d)),
    integral_dorronsoroBump d, mul_one, mul_inv_cancel₀ (pow_pos hpos d).ne']

theorem dorronsoroMollifyScalar_eq_sub {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℤ)
    (u : EuclideanSpace ℝ (Fin d)) :
    dorronsoroMollifyScalar d f k u = ∫ z, dorronsoroKernel d k z * f (u - z) := by
  unfold dorronsoroMollifyScalar
  simpa [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun y ↦ dorronsoroKernel d k (u - y) * f y) volume u).symm

theorem dorronsoroMollify_eq_sub {d N : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) (k : ℤ)
    (u : EuclideanSpace ℝ (Fin d)) :
    dorronsoroMollify g k u = ∫ z, dorronsoroKernel d k z • g (u - z) := by
  unfold dorronsoroMollify
  simpa [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun y ↦ dorronsoroKernel d k (u - y) • g y) volume u).symm

theorem lipschitzWith_dorronsoroMollify {d N : ℕ} {M : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hg : LipschitzWith M g) (k : ℤ) :
    LipschitzWith M (dorronsoroMollify g k) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dorronsoroMollify_eq_sub, dorronsoroMollify_eq_sub]
  have hint : ∀ w : EuclideanSpace ℝ (Fin d),
      Integrable (fun z ↦ dorronsoroKernel d k z • g (w - z)) := fun w ↦ by
    have hcont : Continuous fun z ↦ dorronsoroKernel d k z • g (w - z) :=
      (dorronsoroKernel_contDiff d k).continuous.smul
        (hg.continuous.comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport
      ((dorronsoroKernel_hasCompactSupport d k).smul_right)
  rw [← integral_sub (hint u) (hint v)]
  have hsub :
      (fun z ↦ dorronsoroKernel d k z • g (u - z) - dorronsoroKernel d k z • g (v - z)) =
      fun z ↦ dorronsoroKernel d k z • (g (u - z) - g (v - z)) := by
    ext z; rw [smul_sub]
  rw [hsub]
  calc ‖∫ z, dorronsoroKernel d k z • (g (u - z) - g (v - z))‖
      ≤ ∫ z, ‖dorronsoroKernel d k z • (g (u - z) - g (v - z))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z, dorronsoroKernel d k z * ((M : ℝ) * dist u v) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((dorronsoroKernel_integrable d k).mul_const _) (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (dorronsoroKernel_nonneg d k z)]
        refine mul_le_mul_of_nonneg_left ?_ (dorronsoroKernel_nonneg d k z)
        simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hg.dist_le_mul (u - z) (v - z)
    _ = (∫ z, dorronsoroKernel d k z) * ((M : ℝ) * dist u v) := integral_mul_const _ _
    _ = (M : ℝ) * dist u v := by rw [integral_dorronsoroKernel d k, one_mul]

/-- Fréchet differentiability and explicit integral formula for the derivative of
`dorronsoroMollifyScalar d f k` when `f` is continuous (in particular Lipschitz). -/
theorem hasFDerivAt_dorronsoroMollifyScalar {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (k : ℤ)
    (u : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (dorronsoroMollifyScalar d f k)
      (∫ y, (f y) • fderiv ℝ (dorronsoroKernel d k) (u - y)) u := by
  let K : EuclideanSpace ℝ (Fin d) → ℝ := dorronsoroKernel d k
  have hKc : ContDiff ℝ ∞ K := dorronsoroKernel_contDiff d k
  have hK1 : ContDiff ℝ 1 K := hKc.of_le (by simp)
  have hKsupp : tsupport K ⊆ Metric.closedBall 0 ((2 : ℝ) ^ k) :=
    dorronsoroKernel_tsupport_subset d k
  let s : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball u 1
  have hs_mem : s ∈ 𝓝 u := Metric.ball_mem_nhds u zero_lt_one
  let R : ℝ := (2 : ℝ) ^ k + 2
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall u R
  have hB_cpt : IsCompact B := isCompact_closedBall u R
  obtain ⟨Cf, hCf⟩ := hB_cpt.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨Cd, hCd⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
      ((2 : ℝ) ^ k)).exists_bound_of_continuousOn
      (hK1.continuous_fderiv one_ne_zero).continuousOn
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator (fun _ ↦ max Cd 0 * max Cf 0)
  have hbound_int : Integrable bound :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  have hsub_B : ∀ w ∈ s, ∀ y, w - y ∈ tsupport K → y ∈ B := fun w hw y hy ↦ by
    have h1 : ‖w - u‖ < 1 := by simpa [s, dist_eq_norm] using Metric.mem_ball.mp hw
    have h2 : ‖w - y‖ ≤ (2 : ℝ) ^ k := by
      simpa [dist_zero_right] using Metric.mem_closedBall.mp (hKsupp hy)
    rw [Metric.mem_closedBall, dist_eq_norm]
    have htri : ‖y - u‖ ≤ ‖y - w‖ + ‖w - u‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y - w) (w - u)
    rw [norm_sub_rev y w] at htri
    linarith [show (0 : ℝ) < 1 from zero_lt_one]
  have hF_meas : ∀ᶠ w in 𝓝 u, AEStronglyMeasurable (fun y ↦ K (w - y) * f y) volume :=
    Filter.Eventually.of_forall fun w ↦
      ((hKc.continuous.comp (continuous_const.sub continuous_id)).mul hf).aestronglyMeasurable
  have hF_int : Integrable (fun y ↦ K (u - y) * f y) := by
    have hcont : Continuous (fun y ↦ K (u - y) * f y) :=
      (hKc.continuous.comp (continuous_const.sub continuous_id)).mul hf
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hB_cpt fun y hy ↦ ?_)
    exact hsub_B u (Metric.mem_ball_self zero_lt_one) y
      (subset_tsupport K (Function.mem_support.mpr (left_ne_zero_of_mul hy)))
  have hF'_meas : AEStronglyMeasurable
      (fun y ↦ (f y) • fderiv ℝ K (u - y)) volume :=
    (hf.smul ((hK1.continuous_fderiv one_ne_zero).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hdiff : ∀ᵐ y, ∀ w ∈ s,
      HasFDerivAt (fun w' ↦ K (w' - y) * f y) ((f y) • fderiv ℝ K (w - y)) w := by
    refine ae_of_all _ fun y w _ ↦ ?_
    have h1 : HasFDerivAt (fun w' ↦ K (w' - y)) (fderiv ℝ K (w - y)) w := by
      have hc := (hK1.differentiable one_ne_zero (w - y)).hasFDerivAt.comp w
        ((hasFDerivAt_id w).sub_const y)
      simpa [Function.comp_def] using hc
    simpa [mul_comm] using h1.mul_const (f y)
  have hdom : ∀ᵐ y, ∀ w ∈ s, ‖(f y) • fderiv ℝ K (w - y)‖ ≤ bound y := by
    refine ae_of_all _ fun y w hw ↦ ?_
    by_cases hyK : w - y ∈ tsupport K
    · have hyB : y ∈ B := hsub_B w hw y hyK
      simp only [bound, Set.indicator_of_mem hyB]
      rw [norm_smul]
      have h1 : ‖fderiv ℝ K (w - y)‖ ≤ max Cd 0 :=
        (hCd (w - y) (hKsupp hyK)).trans (le_max_left _ _)
      have h2 : ‖f y‖ ≤ max Cf 0 := (hCf y hyB).trans (le_max_left _ _)
      calc ‖f y‖ * ‖fderiv ℝ K (w - y)‖
          ≤ max Cf 0 * max Cd 0 := mul_le_mul h2 h1 (norm_nonneg _) (le_max_right _ _)
        _ = max Cd 0 * max Cf 0 := mul_comm _ _
    · have hzero : fderiv ℝ K (w - y) = 0 := by
        have hopen : (tsupport K)ᶜ ∈ 𝓝 (w - y) :=
          (isClosed_tsupport K).isOpen_compl.mem_nhds hyK
        have heq : K =ᶠ[𝓝 (w - y)] (fun _ ↦ (0 : ℝ)) :=
          Filter.mem_of_superset hopen fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
        simpa using heq.fderiv_eq
      rw [hzero, smul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (le_max_right _ _) (le_max_right _ _)) y
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs_mem hF_meas hF_int hF'_meas
    hdom hbound_int hdiff

theorem fderiv_dorronsoroMollifyScalar_apply {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (k : ℤ)
    (u h : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (dorronsoroMollifyScalar d f k) u h =
      ∫ y, (fderiv ℝ (dorronsoroKernel d k) (u - y) h) * f y := by
  rw [(hasFDerivAt_dorronsoroMollifyScalar hf k u).fderiv]
  let evalH : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ h
  have hint : Integrable (fun y ↦ (f y) • fderiv ℝ (dorronsoroKernel d k) (u - y)) := by
    have hK1 : ContDiff ℝ 1 (dorronsoroKernel d k) :=
      (dorronsoroKernel_contDiff d k).of_le (by simp)
    have hcont : Continuous (fun y ↦ (f y) • fderiv ℝ (dorronsoroKernel d k) (u - y)) :=
      hf.smul ((hK1.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id))
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall u ((2 : ℝ) ^ k + 1)) fun y hy ↦ ?_)
    rw [Function.mem_support] at hy
    have hyK : u - y ∈ tsupport (dorronsoroKernel d k) := by
      by_contra hnot
      have heq : dorronsoroKernel d k =ᶠ[𝓝 (u - y)] (fun _ ↦ (0 : ℝ)) :=
        Filter.mem_of_superset ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
          fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
      exact hy (by simp [heq.fderiv_eq])
    have hle : ‖u - y‖ ≤ (2 : ℝ) ^ k := by
      simpa [dist_zero_right] using
        Metric.mem_closedBall.mp (dorronsoroKernel_tsupport_subset d k hyK)
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; linarith
  have := evalH.integral_comp_comm hint
  simpa [evalH, mul_comm] using this.symm

theorem hasFDerivAt_dorronsoroMollify {d N : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)} (hg : Continuous g) (k : ℤ)
    (u : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (dorronsoroMollify g k) u ∧
      ∀ (i : Fin N) (h : EuclideanSpace ℝ (Fin d)),
        (fderiv ℝ (dorronsoroMollify g k) u h) i =
          fderiv ℝ (dorronsoroMollifyScalar d (fun y ↦ g y i) k) u h := by
  have hcoord : ∀ i : Fin N, ∀ w : EuclideanSpace ℝ (Fin d),
      (dorronsoroMollify g k w) i = dorronsoroMollifyScalar d (fun y ↦ g y i) k w := by
    intro i w
    have hint : Integrable (fun y ↦ dorronsoroKernel d k (w - y) • g y) := by
      have hcont : Continuous (fun y ↦ dorronsoroKernel d k (w - y) • g y) :=
        ((dorronsoroKernel_contDiff d k).continuous.comp
          (continuous_const.sub continuous_id)).smul hg
      refine hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall w ((2 : ℝ) ^ k + 1)) fun y hy ↦ ?_)
      rw [Function.mem_support] at hy
      have hyK : w - y ∈ tsupport (dorronsoroKernel d k) :=
        subset_tsupport _ (Function.mem_support.mpr fun h0 ↦ hy (by simp [h0]))
      have hle : ‖w - y‖ ≤ (2 : ℝ) ^ k := by
        simpa [dist_zero_right] using
          Metric.mem_closedBall.mp (dorronsoroKernel_tsupport_subset d k hyK)
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; linarith
    have heval :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).integral_comp_comm hint
    simpa [dorronsoroMollify, dorronsoroMollifyScalar] using heval.symm
  have hdiff_coord : ∀ i : Fin N,
      DifferentiableAt ℝ (fun w ↦ (dorronsoroMollify g k w) i) u := fun i ↦ by
    have heq : (fun w ↦ (dorronsoroMollify g k w) i) =
        dorronsoroMollifyScalar d (fun y ↦ g y i) k := funext (hcoord i)
    rw [heq]
    exact (hasFDerivAt_dorronsoroMollifyScalar
      ((EuclideanSpace.proj i).continuous.comp hg) k u).differentiableAt
  have hdiff : DifferentiableAt ℝ (dorronsoroMollify g k) u := by
    have hpi : DifferentiableAt ℝ (fun w ↦ WithLp.ofLp (dorronsoroMollify g k w)) u :=
      differentiableAt_pi.mpr hdiff_coord
    exact (EuclideanSpace.equiv (Fin N) ℝ).symm.differentiableAt.comp u hpi
  refine ⟨hdiff, fun i h ↦ ?_⟩
  have hcomp :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp u
      hdiff.hasFDerivAt).fderiv
  have heq :
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) ∘ dorronsoroMollify g k =
      dorronsoroMollifyScalar d (fun y ↦ g y i) k := funext (hcoord i)
  rw [heq] at hcomp
  simpa using congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L h) hcomp.symm

theorem norm_fderiv_dorronsoroMollify_le {d N : ℕ} {M : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)} (hg : LipschitzWith M g)
    (k : ℤ) (u : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (dorronsoroMollify g k) u‖ ≤ (M : ℝ) :=
  norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_dorronsoroMollify hg k)

end Mollifier

/-! ### 2. Fatou Fourier gradient-energy bound for compactly supported Lipschitz functions -/

section FourierEnergy

private lemma fourier_translate {d : ℕ} (fc : EuclideanSpace ℝ (Fin d) → ℂ)
    (h ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun u ↦ fc (u + h)) ξ = (𝐞 ⟪h, ξ⟫ : ℂ) * 𝓕 fc ξ := by
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul]
  rw [← integral_const_mul]
  have hsub := integral_add_right_eq_self (μ := volume)
    (fun u : EuclideanSpace ℝ (Fin d) ↦ (𝐞 (-⟪u, ξ⟫) : ℂ) * fc (u + h)) (-h)
  rw [← hsub]
  congr 1; ext u
  rw [neg_add_cancel_right, inner_add_left, inner_neg_left, neg_add, neg_neg,
    Real.fourierChar.map_add_eq_mul, Circle.coe_mul]
  ring

private lemma eLpNorm_sq_eq_lintegral {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ^ (2 : ℝ) =
      ∫⁻ u, ‖f u‖ₑ ^ (2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]

private lemma lintegral_enorm_fourier_sq_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ (2 : ℝ) = ∫⁻ u, ‖f u‖ₑ ^ (2 : ℝ) := by
  rw [← eLpNorm_sq_eq_lintegral hf1.continuous_fourier.aestronglyMeasurable,
    ← eLpNorm_sq_eq_lintegral hf1.aestronglyMeasurable, hf1.eLpNorm_fourier_two_eq hf2]

/-- **Fatou gradient-energy bound.** For every compactly supported $M$-Lipschitz function
$f : \mathbb{R}^d \to \mathbb{R}$,
$\int_{\mathbb{R}^d} \|\xi\|^2 |\widehat{f}(\xi)|^2 \, d\xi \le
\frac{2 d}{(2\pi)^2} M^2 |\mathrm{supp}(f)|$. -/
theorem dorronsoro_fourier_energy_le {d : ℕ} {M : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_lip : LipschitzWith M f)
    (hf_cpt : HasCompactSupport f) :
    ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖ξ‖ ^ 2 * ‖𝓕 (fun u ↦ (f u : ℂ)) ξ‖ ^ 2) ≤
      ENNReal.ofReal ((2 * d : ℝ) / (2 * Real.pi) ^ 2 * (M : ℝ) ^ 2) * volume (tsupport f) := by
  let fc : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦ (f u : ℂ)
  have hfc_cont : Continuous fc := Complex.continuous_ofReal.comp hf_lip.continuous
  have hfc_cpt : HasCompactSupport fc := hf_cpt.comp_left Complex.ofReal_zero
  have hfc_int : Integrable fc := hfc_cont.integrable_of_hasCompactSupport hfc_cpt
  have hfc_L2 : MemLp fc 2 := hfc_cont.memLp_of_hasCompactSupport hfc_cpt
  have hcoord : ∀ j : Fin d,
      ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((2 * Real.pi * ξ j) ^ 2 * ‖𝓕 fc ξ‖ ^ 2) ≤
        ENNReal.ofReal (2 * (M : ℝ) ^ 2) * volume (tsupport f) := by
    intro j
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
    have hej_norm : ‖ej‖ = 1 := by simp [ej]
    let seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun n ξ ↦
      ENNReal.ofReal
        ((((n : ℝ) + 1) * ‖(𝐞 (((n : ℝ) + 1)⁻¹ * ξ j) : ℂ) - 1‖) ^ 2 *
          ‖𝓕 fc ξ‖ ^ 2)
    have hmeas : ∀ n, Measurable (seq n) := fun n ↦ by
      refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
      · refine (Continuous.measurable ?_).pow_const 2
        refine continuous_const.mul (continuous_norm.comp ?_)
        exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_const.mul (EuclideanSpace.proj j).continuous))).sub continuous_const
      · exact (continuous_norm.comp hfc_int.continuous_fourier).measurable.pow_const 2
    have hliminf : ∀ ξ : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((2 * Real.pi * ξ j) ^ 2 * ‖𝓕 fc ξ‖ ^ 2) ≤
          Filter.liminf (fun n ↦ seq n ξ) atTop := by
      intro ξ
      have htend_t :
          Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
          Filter.Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
      have hderiv : HasDerivAt (fun t : ℝ ↦ (𝐞 (t * ξ j) : ℂ))
          (2 * Real.pi * Complex.I * (ξ j : ℂ)) 0 := by
        have hfun : (fun t : ℝ ↦ (𝐞 (t * ξ j) : ℂ)) =
            fun t : ℝ ↦ Complex.exp ((2 * Real.pi * (t * ξ j) : ℝ) * Complex.I) := by
          ext t; simp [Real.fourierChar_apply]
        rw [hfun]
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * (t * ξ j)) (2 * Real.pi * ξ j) 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).mul_const (ξ j)).const_mul (2 * Real.pi)
          simpa [mul_assoc] using this
        have hlin :
            HasDerivAt (fun t : ℝ ↦ ((2 * Real.pi * (t * ξ j) : ℝ) : ℂ) * Complex.I)
              (((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) 0 :=
          h1.ofReal_comp.mul_const Complex.I
        convert hlin.cexp using 1
        simp only [zero_mul, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul,
          Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).comp htend_t
      have hnorm_tend : Tendsto (fun n : ℕ ↦
          ((n : ℝ) + 1) * ‖(𝐞 (((n : ℝ) + 1)⁻¹ * ξ j) : ℂ) - 1‖) atTop
          (𝓝 (|2 * Real.pi * ξ j|)) := by
        have hnorm_s := hslope.norm
        have heq_f : (fun n : ℕ ↦ ‖(((n : ℝ) + 1)⁻¹)⁻¹ •
            ((𝐞 ((0 + ((n : ℝ) + 1)⁻¹) * ξ j) : ℂ) - (𝐞 (0 * ξ j) : ℂ))‖) =
            fun n : ℕ ↦
              ((n : ℝ) + 1) * ‖(𝐞 (((n : ℝ) + 1)⁻¹ * ξ j) : ℂ) - 1‖ := by
          ext n
          rw [inv_inv, zero_add, zero_mul, Real.fourierChar.map_zero_eq_one,
            Circle.coe_one, norm_smul, Real.norm_of_nonneg (by positivity)]
        change Tendsto (fun n : ℕ ↦ ‖(((n : ℝ) + 1)⁻¹)⁻¹ •
          ((𝐞 ((0 + ((n : ℝ) + 1)⁻¹) * ξ j) : ℂ) - (𝐞 (0 * ξ j) : ℂ))‖) atTop
          (𝓝 ‖2 * Real.pi * Complex.I * (ξ j : ℂ)‖) at hnorm_s
        rw [heq_f] at hnorm_s
        have hnorm_lim : ‖(2 * Real.pi * Complex.I * (ξ j : ℂ))‖ = |2 * Real.pi * ξ j| := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos]
        rwa [hnorm_lim] at hnorm_s
      have hsq_tend : Tendsto (fun n ↦ seq n ξ) atTop
          (𝓝 (ENNReal.ofReal ((2 * Real.pi * ξ j) ^ 2 * ‖𝓕 fc ξ‖ ^ 2))) := by
        have hreal : Tendsto (fun n : ℕ ↦
            (((n : ℝ) + 1) * ‖(𝐞 (((n : ℝ) + 1)⁻¹ * ξ j) : ℂ) - 1‖) ^ 2 *
              ‖𝓕 fc ξ‖ ^ 2)
            atTop (𝓝 ((2 * Real.pi * ξ j) ^ 2 * ‖𝓕 fc ξ‖ ^ 2)) := by
          have h := (hnorm_tend.pow 2).mul_const (‖𝓕 fc ξ‖ ^ 2)
          rwa [sq_abs] at h
        exact ENNReal.tendsto_ofReal hreal
      exact hsq_tend.liminf_eq.symm.le
    have hstep : ∀ n : ℕ, ∫⁻ ξ, seq n ξ ≤
        ENNReal.ofReal (2 * (M : ℝ) ^ 2) * volume (tsupport f) := by
      intro n
      let t : ℝ := ((n : ℝ) + 1)⁻¹
      have ht_pos : 0 < t := inv_pos.mpr (by positivity)
      let h : EuclideanSpace ℝ (Fin d) := t • ej
      have hh_norm : ‖h‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hej_norm, mul_one]
      let D : EuclideanSpace ℝ (Fin d) → ℂ :=
        fun u ↦ (((n : ℝ) + 1 : ℝ) : ℂ) * (fc (u + h) - fc u)
      have hD_cont : Continuous D :=
        continuous_const.mul ((hfc_cont.comp (continuous_id.add continuous_const)).sub hfc_cont)
      have hD_cpt : HasCompactSupport D :=
        ((hfc_cpt.comp_homeomorph (Homeomorph.addRight h)).sub hfc_cpt).mul_left
      have hD_int : Integrable D := hD_cont.integrable_of_hasCompactSupport hD_cpt
      have hD_L2 : MemLp D 2 := hD_cont.memLp_of_hasCompactSupport hD_cpt
      have hFD : ∀ ξ, 𝓕 D ξ =
          (((n : ℝ) + 1 : ℝ) : ℂ) * ((𝐞 (t * ξ j) : ℂ) - 1) * 𝓕 fc ξ := by
        intro ξ
        have h1 : 𝓕 D ξ = (((n : ℝ) + 1 : ℝ) : ℂ) *
            (𝓕 (fun u ↦ fc (u + h)) ξ - 𝓕 fc ξ) := by
          have hD_smul : D = (((n : ℝ) + 1 : ℝ) : ℂ) • (fun u ↦ fc (u + h) - fc u) := rfl
          rw [hD_smul, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul]
          congr 1
          have htr_int : Integrable (fun u ↦ fc (u + h)) := hfc_int.comp_add_right h
          simp only [Real.fourier_eq, smul_sub]
          rw [integral_sub]
          · refine htr_int.norm.mono' ?_ (ae_of_all _ fun u ↦ by simp)
            exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
              (continuous_neg.comp (continuous_id.inner continuous_const)))).mul
              (hfc_cont.comp (continuous_id.add continuous_const))).aestronglyMeasurable
          · refine hfc_int.norm.mono' ?_ (ae_of_all _ fun u ↦ by simp)
            exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
              (continuous_neg.comp (continuous_id.inner continuous_const)))).mul
              hfc_cont).aestronglyMeasurable
        rw [h1, fourier_translate fc h ξ]
        have hinner : ⟪h, ξ⟫ = t * ξ j := by
          simp [h, ej, inner_smul_left, EuclideanSpace.inner_single_left]
        rw [hinner]
        ring
      have hseq_eq : ∀ ξ, seq n ξ = ‖𝓕 D ξ‖ₑ ^ (2 : ℝ) := fun ξ ↦ by
        rw [hFD ξ, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two,
          norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
        dsimp only [seq, t]
        congr 1; ring
      calc ∫⁻ ξ, seq n ξ
          = ∫⁻ ξ, ‖𝓕 D ξ‖ₑ ^ (2 : ℝ) := lintegral_congr hseq_eq
        _ = ∫⁻ u, ‖D u‖ₑ ^ (2 : ℝ) := lintegral_enorm_fourier_sq_eq hD_int hD_L2
        _ ≤ ∫⁻ u, ((tsupport f ∪ (Homeomorph.addRight h ⁻¹' tsupport f)).indicator
              (fun _ ↦ ENNReal.ofReal ((M : ℝ) ^ 2)) u) := by
            refine lintegral_mono fun u ↦ ?_
            by_cases hu : u ∈ tsupport f ∪ (Homeomorph.addRight h ⁻¹' tsupport f)
            · rw [Set.indicator_of_mem hu]
              have hDu : ‖D u‖ ≤ (M : ℝ) := by
                simp only [D, fc, norm_mul, Complex.norm_real, ← Complex.ofReal_sub,
                  Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
                have hlip := hf_lip.dist_le_mul (u + h) u
                rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, hh_norm] at hlip
                have hmul : ((n : ℝ) + 1) * t = 1 := mul_inv_cancel₀ (by positivity)
                calc ((n : ℝ) + 1) * |f (u + h) - f u|
                    ≤ ((n : ℝ) + 1) * ((M : ℝ) * t) :=
                      mul_le_mul_of_nonneg_left hlip (by positivity)
                  _ = (M : ℝ) * (((n : ℝ) + 1) * t) := by ring
                  _ = (M : ℝ) := by rw [hmul, mul_one]
              rw [← ofReal_norm,
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hDu 2)
            · have h1 : u ∉ tsupport f := fun hmem ↦ hu (Or.inl hmem)
              have h2 : u + h ∉ tsupport f := fun hmem ↦ hu (Or.inr hmem)
              have hf1 : f u = 0 := image_eq_zero_of_notMem_tsupport h1
              have hf2 : f (u + h) = 0 := image_eq_zero_of_notMem_tsupport h2
              simp [D, fc, hf1, hf2]
        _ = ENNReal.ofReal ((M : ℝ) ^ 2) *
              volume (tsupport f ∪ (Homeomorph.addRight h ⁻¹' tsupport f)) := by
            rw [lintegral_indicator ((isClosed_tsupport f).measurableSet.union
              ((isClosed_tsupport f).preimage (Homeomorph.addRight h).continuous).measurableSet),
              setLIntegral_const]
        _ ≤ ENNReal.ofReal ((M : ℝ) ^ 2) * (volume (tsupport f) + volume (tsupport f)) := by
            refine mul_le_mul_right ?_ _
            calc volume (tsupport f ∪ (Homeomorph.addRight h ⁻¹' tsupport f))
                ≤ volume (tsupport f) + volume (Homeomorph.addRight h ⁻¹' tsupport f) :=
                  measure_union_le _ _
              _ = volume (tsupport f) + volume (tsupport f) := by
                  congr 1
                  exact measure_preimage_add_right volume h (tsupport f)
        _ = ENNReal.ofReal (2 * (M : ℝ) ^ 2) * volume (tsupport f) := by
            rw [← two_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
            ring
    calc ∫⁻ ξ, ENNReal.ofReal ((2 * Real.pi * ξ j) ^ 2 * ‖𝓕 fc ξ‖ ^ 2)
        ≤ ∫⁻ ξ, Filter.liminf (fun n ↦ seq n ξ) atTop := lintegral_mono hliminf
      _ ≤ Filter.liminf (fun n ↦ ∫⁻ ξ, seq n ξ) atTop :=
          lintegral_liminf_le hmeas
      _ ≤ ENNReal.ofReal (2 * (M : ℝ) ^ 2) * volume (tsupport f) :=
          Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hstep).frequently
  have hsum : ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 fc ξ‖ ^ 2)) ≤
      ENNReal.ofReal ((2 * d : ℝ) * (M : ℝ) ^ 2) * volume (tsupport f) := by
    have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 fc ξ‖ ^ 2)) =
          ∑ j : Fin d, ENNReal.ofReal ((2 * Real.pi * ξ j) ^ 2 * ‖𝓕 fc ξ‖ ^ 2) := by
      intro ξ
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by positivity)]
      congr 1
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, mul_pow, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hpt]
    have hm_j : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        Measurable fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal ((2 * Real.pi * ξ j) ^ 2 * ‖𝓕 fc ξ‖ ^ 2) := fun j _ ↦
      ENNReal.measurable_ofReal.comp
        ((((continuous_const.mul (EuclideanSpace.proj j).continuous).pow 2).mul
          ((continuous_norm.comp hfc_int.continuous_fourier).pow 2)).measurable)
    rw [lintegral_finsetSum Finset.univ hm_j]
    calc ∑ j : Fin d, ∫⁻ ξ, ENNReal.ofReal ((2 * Real.pi * ξ j) ^ 2 * ‖𝓕 fc ξ‖ ^ 2)
        ≤ ∑ _j : Fin d, ENNReal.ofReal (2 * (M : ℝ) ^ 2) * volume (tsupport f) :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = ENNReal.ofReal ((2 * d : ℝ) * (M : ℝ) ^ 2) * volume (tsupport f) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
          congr 1; ring
  have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  have hscale : ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * ‖𝓕 fc ξ‖ ^ 2) =
      ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
        ∫⁻ ξ, ENNReal.ofReal ((2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 fc ξ‖ ^ 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ξ ↦ ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr h2pi_pos.le), ← mul_assoc,
      inv_mul_cancel₀ h2pi_pos.ne', one_mul]
  rw [hscale]
  calc ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
        ∫⁻ ξ, ENNReal.ofReal ((2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 fc ξ‖ ^ 2))
      ≤ ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
          (ENNReal.ofReal ((2 * d : ℝ) * (M : ℝ) ^ 2) * volume (tsupport f)) :=
        mul_le_mul_right hsum _
    _ = ENNReal.ofReal ((2 * d : ℝ) / (2 * Real.pi) ^ 2 * (M : ℝ) ^ 2) *
          volume (tsupport f) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h2pi_pos.le)]
        congr 2; ring

end FourierEnergy

/-! ### 3. Scalar Dorronsoro $L^2$ affine-approximation theorem -/

section DorronsoroMain

private lemma fourier_dorronsoroBump_zero (d : ℕ) :
    𝓕 (fun z : EuclideanSpace ℝ (Fin d) ↦ (dorronsoroBump d z : ℂ)) 0 = 1 := by
  rw [Real.fourier_eq]
  simp only [inner_zero_right, neg_zero, Real.fourierChar.map_zero_eq_one, one_smul]
  rw [integral_complex_ofReal, integral_dorronsoroBump d, Complex.ofReal_one]

private lemma exists_dorronsoro_symbol_bounds (d : ℕ) :
    ∃ (B₁ B₂ : ℝ), 0 < B₁ ∧ 0 < B₂ ∧
      (∀ ζ : EuclideanSpace ℝ (Fin d),
        ‖𝓕 (fun z ↦ (dorronsoroBump d z : ℂ)) ζ - 1‖ ≤ B₁ * ‖ζ‖) ∧
      (∀ ζ : EuclideanSpace ℝ (Fin d),
        ‖ζ‖ * ‖𝓕 (fun z ↦ (dorronsoroBump d z : ℂ)) ζ‖ ≤ B₂) := by
  let Φc : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ (dorronsoroBump d z : ℂ)
  have hΦ_smooth : ContDiff ℝ ∞ Φc :=
    Complex.ofRealCLM.contDiff.comp (dorronsoroBump_contDiff d)
  have hΦ_cpt : HasCompactSupport Φc :=
    (dorronsoroBump_hasCompactSupport d).comp_left Complex.ofReal_zero
  have hΦ_int : Integrable Φc := hΦ_smooth.continuous.integrable_of_hasCompactSupport hΦ_cpt
  have hΦ_xint : Integrable (fun z ↦ ‖z‖ * ‖Φc z‖) :=
    (continuous_norm.mul
      (continuous_norm.comp hΦ_smooth.continuous)).integrable_of_hasCompactSupport
      hΦ_cpt.norm.mul_left
  have hΦ'_int : Integrable (fderiv ℝ Φc) :=
    ((hΦ_smooth.of_le (by simp)).continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
      (hΦ_cpt.fderiv ℝ)
  let B₁ : ℝ := 2 * Real.pi * (∫ z, ‖z‖ * ‖Φc z‖) + 1
  have hB₁_pos : 0 < B₁ := by
    have : 0 ≤ ∫ z, ‖z‖ * ‖Φc z‖ :=
      integral_nonneg fun z ↦ mul_nonneg (norm_nonneg z) (norm_nonneg _)
    positivity
  have hbound₁ : ∀ ζ : EuclideanSpace ℝ (Fin d),
      ‖𝓕 Φc ζ - 1‖ ≤ B₁ * ‖ζ‖ := by
    have hfd_le : ∀ w : EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (𝓕 Φc) w‖ ≤ B₁ := fun w ↦ by
      have hhf := Real.hasFDerivAt_fourier hΦ_int hΦ_xint w
      rw [hhf.fderiv]
      calc ‖𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ) Φc) w‖
          ≤ ∫ z, ‖VectorFourier.fourierSMulRight (innerSL ℝ) Φc z‖ :=
            Real.norm_fourier_le_integral_norm _ w
        _ ≤ ∫ z, (2 * Real.pi * 1 * ‖z‖ * ‖Φc z‖) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) ?_
              (ae_of_all _ fun z ↦ ?_)
            · simpa [mul_assoc, mul_one] using hΦ_xint.const_mul (2 * Real.pi)
            · have hle := VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) Φc z
              have hinner_le : ‖(innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
                  EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ ≤ 1 := by
                refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
                refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
                simpa [one_mul] using abs_real_inner_le_norm x y
              calc ‖VectorFourier.fourierSMulRight (innerSL ℝ) Φc z‖
                  ≤ 2 * Real.pi * ‖(innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
                      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ * ‖z‖ * ‖Φc z‖ := hle
                _ ≤ 2 * Real.pi * 1 * ‖z‖ * ‖Φc z‖ := by gcongr
        _ = 2 * Real.pi * ∫ z, ‖z‖ * ‖Φc z‖ := by
            simp only [mul_one, mul_assoc, integral_const_mul]
        _ ≤ B₁ := by dsimp [B₁]; linarith
    intro ζ
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun w _ ↦ (Real.hasFDerivAt_fourier hΦ_int hΦ_xint w).differentiableAt)
      (fun w _ ↦ hfd_le w) convex_univ (Set.mem_univ 0) (Set.mem_univ ζ)
    rw [sub_zero, show 𝓕 Φc 0 = 1 from fourier_dorronsoroBump_zero d] at hmv
    exact hmv
  let B₂ : ℝ := (2 * Real.pi)⁻¹ * (∫ z, ‖fderiv ℝ Φc z‖) + 1
  have hB₂_pos : 0 < B₂ := by
    have : 0 ≤ ∫ z, ‖fderiv ℝ Φc z‖ := integral_nonneg fun z ↦ norm_nonneg _
    positivity
  have hbound₂ : ∀ ζ : EuclideanSpace ℝ (Fin d), ‖ζ‖ * ‖𝓕 Φc ζ‖ ≤ B₂ := by
    intro ζ
    by_cases hζ : ζ = 0
    · subst hζ; simp [hB₂_pos.le]
    · have hff := congrFun
        (Real.fourier_fderiv hΦ_int (hΦ_smooth.differentiable (by simp)) hΦ'_int) ζ
      have hnorm_rhs : ‖VectorFourier.fourierSMulRight (-innerSL ℝ) (𝓕 Φc) ζ‖ =
          2 * Real.pi * ‖ζ‖ * ‖𝓕 Φc ζ‖ := by
        rw [VectorFourier.norm_fourierSMulRight]
        have hinner_norm : ‖(-innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
            EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ζ‖ = ‖ζ‖ := by
          rw [_root_.neg_apply, norm_neg]
          refine le_antisymm ?_ ?_
          · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ζ) fun y ↦ ?_
            simpa using abs_real_inner_le_norm ζ y
          · have h1 := ContinuousLinearMap.le_opNorm (innerSL ℝ ζ) ζ
            simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs] at h1
            rw [abs_of_nonneg (sq_nonneg ‖ζ‖), sq] at h1
            exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hζ)
        rw [hinner_norm]
      have hle : 2 * Real.pi * ‖ζ‖ * ‖𝓕 Φc ζ‖ ≤ ∫ z, ‖fderiv ℝ Φc z‖ := by
        rw [← hnorm_rhs, ← hff]
        exact Real.norm_fourier_le_integral_norm (fderiv ℝ Φc) ζ
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      calc ‖ζ‖ * ‖𝓕 Φc ζ‖
          = (2 * Real.pi)⁻¹ * (2 * Real.pi * ‖ζ‖ * ‖𝓕 Φc ζ‖) := by field_simp
        _ ≤ (2 * Real.pi)⁻¹ * (∫ z, ‖fderiv ℝ Φc z‖) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h2pi.le)
        _ ≤ B₂ := by dsimp [B₂]; linarith
  exact ⟨B₁, B₂, hB₁_pos, hB₂_pos, hbound₁, hbound₂⟩

private lemma fourier_dorronsoroKernel {d : ℕ} (k : ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun z ↦ (dorronsoroKernel d k z : ℂ)) ξ =
      𝓕 (fun z ↦ (dorronsoroBump d z : ℂ)) ((2 : ℝ) ^ k • ξ) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-k) := zpow_pos two_pos (-k)
  let Φc : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ (dorronsoroBump d z : ℂ)
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ (dorronsoroKernel d k z : ℂ)) =
      (((2 : ℝ) ^ (-k)) ^ d : ℂ) • (fun z ↦ Φc ((2 : ℝ) ^ (-k) • z)) := by
    ext z; simp [dorronsoroKernel, Φc]
  rw [hfun, Real.fourier_const_smul, Pi.smul_apply,
    TauCeti.fourier_comp_smul Φc ((2 : ℝ) ^ (-k)) ξ,
    finrank_euclideanSpace_fin, abs_of_pos (pow_pos hpos d), smul_eq_mul,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_zpow, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos hpos d).ne',
    Complex.ofReal_one, one_mul, ← zpow_neg, neg_neg]

private lemma norm_exp_I_sub_one_sub_I_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤ θ ^ 2 / 2 := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I
  have hlin : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := fun t ↦ by
    simpa using (hasDerivAt_id t).ofReal_comp.mul_const Complex.I
  have hg_diff : ∀ t : ℝ,
      HasDerivAt g (Complex.I * (Complex.exp ((t : ℂ) * Complex.I) - 1)) t := fun t ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t :=
      (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t (hlin t)
    have h3 := (h2.sub (hasDerivAt_const t (1 : ℂ))).sub (hlin t)
    convert h3 using 1; ring
  have hgnorm : ∀ t : ℝ,
      ‖Complex.I * (Complex.exp ((t : ℂ) * Complex.I) - 1)‖ ≤ |t| := fun t ↦ by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hde : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * Complex.I))
        (Complex.exp ((s : ℂ) * Complex.I) * Complex.I) s := fun s ↦
      (Complex.hasDerivAt_exp ((s : ℂ) * Complex.I)).comp s (hlin s)
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
      (fun s _ ↦ (hde s).differentiableAt)
      (fun s _ ↦ by
        rw [(hde s).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
      convex_univ (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    simpa [Real.norm_eq_abs] using hmv
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ Complex.I * (Complex.exp ((s : ℂ) * Complex.I) - 1)) volume 0 θ :=
    (continuous_const.mul ((Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const)).intervalIntegrable 0 θ
  have hftc :
      ∫ s in (0 : ℝ)..θ, Complex.I * (Complex.exp ((s : ℂ) * Complex.I) - 1) = g θ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_diff s) hint]
    simp [g]
  change ‖g θ‖ ≤ θ ^ 2 / 2
  rw [← hftc]
  calc ‖∫ s in (0 : ℝ)..θ, Complex.I * (Complex.exp ((s : ℂ) * Complex.I) - 1)‖
      ≤ |∫ s in (0 : ℝ)..θ, ‖Complex.I * (Complex.exp ((s : ℂ) * Complex.I) - 1)‖| :=
        intervalIntegral.norm_integral_le_abs_integral_norm
    _ ≤ |∫ s in (0 : ℝ)..θ, abs s| := by
        rcases le_total 0 θ with h0θ | hθ0
        · rw [abs_of_nonneg (intervalIntegral.integral_nonneg h0θ fun _ _ ↦ norm_nonneg _),
            abs_of_nonneg (intervalIntegral.integral_nonneg h0θ fun _ _ ↦ abs_nonneg _)]
          exact intervalIntegral.integral_mono_on h0θ hint.norm
            (continuous_abs.intervalIntegrable 0 θ) fun s _ ↦ hgnorm s
        · rw [intervalIntegral.integral_symm θ 0, abs_neg,
            intervalIntegral.integral_symm θ 0, abs_neg,
            abs_of_nonneg (intervalIntegral.integral_nonneg hθ0 fun _ _ ↦ norm_nonneg _),
            abs_of_nonneg (intervalIntegral.integral_nonneg hθ0 fun _ _ ↦ abs_nonneg _)]
          exact intervalIntegral.integral_mono_on hθ0 hint.symm.norm
            (continuous_abs.intervalIntegrable θ 0) fun s _ ↦ hgnorm s
    _ = θ ^ 2 / 2 := by
        rcases le_total 0 θ with h0θ | hθ0
        · have heq : ∫ s in (0 : ℝ)..θ, abs s = ∫ s in (0 : ℝ)..θ, s :=
            intervalIntegral.integral_congr fun s hs ↦
              abs_of_nonneg (by rw [Set.uIcc_of_le h0θ] at hs; exact hs.1)
          rw [heq, integral_id, zero_pow two_ne_zero, sub_zero, abs_of_nonneg (by positivity)]
        · have heq : ∫ s in (0 : ℝ)..θ, abs s = -(∫ s in θ..(0 : ℝ), -s) := by
            rw [intervalIntegral.integral_symm]
            congr 1
            exact intervalIntegral.integral_congr fun s hs ↦
              abs_of_nonpos (by rw [Set.uIcc_of_le hθ0] at hs; exact hs.2)
          rw [heq, abs_neg, intervalIntegral.integral_neg, integral_id,
            zero_pow two_ne_zero, zero_sub, neg_div, neg_neg, abs_of_nonneg (by positivity)]

private lemma tsum_dorronsoro_multiplier_le {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C_m : ℝ, 0 < C_m ∧
      ∀ ⦃z ξ : EuclideanSpace ℝ (Fin d)⦄, z ∈ Metric.ball 0 ρ → ξ ≠ 0 →
        (∑' k : ℤ, ENNReal.ofReal
          (‖((𝐞 ⟪(2 : ℝ) ^ k • z, ξ⟫ : ℂ) - 1 -
            2 * Real.pi * Complex.I * (⟪(2 : ℝ) ^ k • z, ξ⟫ : ℂ) *
              𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ((2 : ℝ) ^ k • ξ)) /
            ((2 : ℝ) ^ k : ℂ)‖ ^ 2)) ≤
        ENNReal.ofReal (C_m * ‖ξ‖ ^ 2) := by
  obtain ⟨B₁, B₂, hB₁_pos, hB₂_pos, hB₁, hB₂⟩ := exists_dorronsoro_symbol_bounds d
  let A₁ : ℝ := 2 * Real.pi ^ 2 * ρ ^ 2 + 2 * Real.pi * ρ * B₁
  let A₂ : ℝ := 2 + 2 * Real.pi * ρ * B₂
  let C_m : ℝ := 2 * (A₁ ^ 2 + A₂ ^ 2) + 1
  have hA₁_pos : 0 < A₁ := by positivity
  have hA₂_pos : 0 < A₂ := by positivity
  have hCm_pos : 0 < C_m := by positivity
  refine ⟨C_m, hCm_pos, fun z ξ hz hξ ↦ ?_⟩
  have hz_le : ‖z‖ ≤ ρ :=
    (by simpa [dist_zero_right] using Metric.mem_ball.mp hz : ‖z‖ < ρ).le
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hmu_small : ∀ ζ : EuclideanSpace ℝ (Fin d), ‖ζ‖ ≤ 1 →
      ‖(𝐞 ⟪z, ζ⟫ : ℂ) - 1 -
        2 * Real.pi * Complex.I * (⟪z, ζ⟫ : ℂ) *
          𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ζ‖ ≤ A₁ * ‖ζ‖ ^ 2 := by
    intro ζ _
    have hexp :
        ‖(𝐞 ⟪z, ζ⟫ : ℂ) - 1 - 2 * Real.pi * Complex.I * (⟪z, ζ⟫ : ℂ)‖ ≤
          2 * Real.pi ^ 2 * ρ ^ 2 * ‖ζ‖ ^ 2 := by
      let θ : ℝ := 2 * Real.pi * ⟪z, ζ⟫
      have he_eq : (𝐞 ⟪z, ζ⟫ : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Real.fourierChar_apply]
      have hsub_eq : (𝐞 ⟪z, ζ⟫ : ℂ) - 1 - 2 * Real.pi * Complex.I * (⟪z, ζ⟫ : ℂ) =
          Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I := by
        rw [he_eq]; dsimp [θ]; push_cast; ring
      rw [hsub_eq]
      have hθ_le : |θ| ≤ 2 * Real.pi * ρ * ‖ζ‖ := by
        dsimp [θ]
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        calc 2 * Real.pi * |⟪z, ζ⟫|
            ≤ 2 * Real.pi * (‖z‖ * ‖ζ‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z ζ) (by positivity)
          _ ≤ 2 * Real.pi * (ρ * ‖ζ‖) := by gcongr
          _ = 2 * Real.pi * ρ * ‖ζ‖ := by ring
      calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖
          ≤ θ ^ 2 / 2 := norm_exp_I_sub_one_sub_I_le θ
        _ = |θ| ^ 2 / 2 := by rw [sq_abs]
        _ ≤ (2 * Real.pi * ρ * ‖ζ‖) ^ 2 / 2 :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hθ_le 2) (by norm_num)
        _ = 2 * Real.pi ^ 2 * ρ ^ 2 * ‖ζ‖ ^ 2 := by ring
    have hsplit : (𝐞 ⟪z, ζ⟫ : ℂ) - 1 -
        2 * Real.pi * Complex.I * (⟪z, ζ⟫ : ℂ) *
          𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ζ =
        ((𝐞 ⟪z, ζ⟫ : ℂ) - 1 - 2 * Real.pi * Complex.I * (⟪z, ζ⟫ : ℂ)) -
        2 * Real.pi * Complex.I * (⟪z, ζ⟫ : ℂ) *
          (𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ζ - 1) := by ring
    rw [hsplit]
    calc _ ≤ ‖(𝐞 ⟪z, ζ⟫ : ℂ) - 1 - 2 * Real.pi * Complex.I * (⟪z, ζ⟫ : ℂ)‖ +
            ‖2 * Real.pi * Complex.I * (⟪z, ζ⟫ : ℂ) *
              (𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ζ - 1)‖ := norm_sub_le _ _
      _ ≤ 2 * Real.pi ^ 2 * ρ ^ 2 * ‖ζ‖ ^ 2 + 2 * Real.pi * ρ * B₁ * ‖ζ‖ ^ 2 := by
          refine add_le_add hexp ?_
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos, Real.norm_eq_abs]
          have h1 : |⟪z, ζ⟫| ≤ ρ * ‖ζ‖ :=
            (abs_real_inner_le_norm z ζ).trans (mul_le_mul_of_nonneg_right hz_le (norm_nonneg _))
          have h2 := hB₁ ζ
          calc 2 * Real.pi * |⟪z, ζ⟫| *
                ‖𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ζ - 1‖
              ≤ 2 * Real.pi * (ρ * ‖ζ‖) * (B₁ * ‖ζ‖) := by gcongr
            _ = 2 * Real.pi * ρ * B₁ * ‖ζ‖ ^ 2 := by ring
      _ = A₁ * ‖ζ‖ ^ 2 := by dsimp [A₁]; ring
  have hmu_large : ∀ ζ : EuclideanSpace ℝ (Fin d),
      ‖(𝐞 ⟪z, ζ⟫ : ℂ) - 1 -
        2 * Real.pi * Complex.I * (⟪z, ζ⟫ : ℂ) *
          𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ζ‖ ≤ A₂ := by
    intro ζ
    calc _ ≤ ‖(𝐞 ⟪z, ζ⟫ : ℂ) - 1‖ +
            ‖2 * Real.pi * Complex.I * (⟪z, ζ⟫ : ℂ) *
              𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ζ‖ := norm_sub_le _ _
      _ ≤ (‖(𝐞 ⟪z, ζ⟫ : ℂ)‖ + ‖(1 : ℂ)‖) + 2 * Real.pi * ρ * B₂ := by
          refine add_le_add (norm_sub_le _ _) ?_
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos, Real.norm_eq_abs]
          have h1 : |⟪z, ζ⟫| ≤ ρ * ‖ζ‖ :=
            (abs_real_inner_le_norm z ζ).trans (mul_le_mul_of_nonneg_right hz_le (norm_nonneg _))
          calc 2 * Real.pi * |⟪z, ζ⟫| *
                ‖𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ζ‖
              ≤ 2 * Real.pi * (ρ * ‖ζ‖) *
                  ‖𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ζ‖ := by gcongr
            _ = 2 * Real.pi * ρ *
                  (‖ζ‖ * ‖𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ζ‖) := by ring
            _ ≤ 2 * Real.pi * ρ * B₂ := by gcongr; exact hB₂ ζ
      _ = A₂ := by
          rw [Circle.norm_coe, norm_one]; dsimp [A₂]; ring
  let k₀ : ℤ := -Int.floor (Real.logb 2 ‖ξ‖)
  have hlog : (Int.floor (Real.logb 2 ‖ξ‖) : ℝ) ≤ Real.logb 2 ‖ξ‖ ∧
      Real.logb 2 ‖ξ‖ < (Int.floor (Real.logb 2 ‖ξ‖) : ℝ) + 1 :=
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have h2log : (2 : ℝ) ^ Real.logb 2 ‖ξ‖ = ‖ξ‖ :=
    Real.rpow_logb two_pos (by norm_num) hξ_pos
  have h2k₀_lo : 1 ≤ (2 : ℝ) ^ k₀ * ‖ξ‖ := by
    have h1 : (2 : ℝ) ^ (Int.floor (Real.logb 2 ‖ξ‖) : ℤ) ≤ ‖ξ‖ := by
      calc (2 : ℝ) ^ (Int.floor (Real.logb 2 ‖ξ‖) : ℤ)
          = (2 : ℝ) ^ ((Int.floor (Real.logb 2 ‖ξ‖) : ℤ) : ℝ) :=
            (Real.rpow_intCast _ _).symm
        _ ≤ (2 : ℝ) ^ Real.logb 2 ‖ξ‖ :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog.1
        _ = ‖ξ‖ := h2log
    calc (1 : ℝ) = (2 : ℝ) ^ k₀ * (2 : ℝ) ^ (Int.floor (Real.logb 2 ‖ξ‖) : ℤ) := by
          dsimp [k₀]; rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
      _ ≤ (2 : ℝ) ^ k₀ * ‖ξ‖ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h2k₀_hi : (2 : ℝ) ^ k₀ * ‖ξ‖ < 2 := by
    have h1 : ‖ξ‖ < (2 : ℝ) ^ ((Int.floor (Real.logb 2 ‖ξ‖) : ℤ) + 1) := by
      calc ‖ξ‖ = (2 : ℝ) ^ Real.logb 2 ‖ξ‖ := h2log.symm
        _ < (2 : ℝ) ^ (((Int.floor (Real.logb 2 ‖ξ‖) : ℤ) + 1 : ℤ) : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by exact_mod_cast hlog.2)
        _ = (2 : ℝ) ^ ((Int.floor (Real.logb 2 ‖ξ‖) : ℤ) + 1) := Real.rpow_intCast _ _
    calc (2 : ℝ) ^ k₀ * ‖ξ‖
        < (2 : ℝ) ^ k₀ * (2 : ℝ) ^ ((Int.floor (Real.logb 2 ‖ξ‖) : ℤ) + 1) :=
          mul_lt_mul_of_pos_left h1 (by positivity)
      _ = 2 := by
          have hexp : k₀ + (Int.floor (Real.logb 2 ‖ξ‖) + 1) = 1 := by dsimp [k₀]; ring
          rw [← zpow_add₀ two_ne_zero, hexp, zpow_one]
  let F : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal
    (‖((𝐞 ⟪(2 : ℝ) ^ k • z, ξ⟫ : ℂ) - 1 -
      2 * Real.pi * Complex.I * (⟪(2 : ℝ) ^ k • z, ξ⟫ : ℂ) *
        𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ((2 : ℝ) ^ k • ξ)) /
      ((2 : ℝ) ^ k : ℂ)‖ ^ 2)
  have hshift : ∑' k : ℤ, F k = ∑' j : ℤ, F (k₀ + j) :=
    ((Equiv.addLeft k₀).tsum_eq F).symm
  rw [hshift, tsum_of_nat_of_neg_add_one CompleteLattice.summable CompleteLattice.summable]
  have hpos_part : (∑' n : ℕ, F (k₀ + (n : ℤ))) ≤
      ENNReal.ofReal ((4 / 3 : ℝ) * A₂ ^ 2 * ‖ξ‖ ^ 2) := by
    have hterm : ∀ n : ℕ, F (k₀ + (n : ℤ)) ≤
        ENNReal.ofReal (A₂ ^ 2 * ‖ξ‖ ^ 2) * (ENNReal.ofReal (1 / 4 : ℝ)) ^ n := by
      intro n
      have hk_pos : (0 : ℝ) < (2 : ℝ) ^ (k₀ + (n : ℤ)) := by positivity
      have hnum := hmu_large ((2 : ℝ) ^ (k₀ + (n : ℤ)) • ξ)
      have hinner_eq : ⟪(2 : ℝ) ^ (k₀ + (n : ℤ)) • z, ξ⟫ =
          ⟪z, (2 : ℝ) ^ (k₀ + (n : ℤ)) • ξ⟫ := by
        rw [real_inner_smul_left, real_inner_smul_right]
      have hdiv_le : ‖((𝐞 ⟪(2 : ℝ) ^ (k₀ + (n : ℤ)) • z, ξ⟫ : ℂ) - 1 -
          2 * Real.pi * Complex.I * (⟪(2 : ℝ) ^ (k₀ + (n : ℤ)) • z, ξ⟫ : ℂ) *
            𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ((2 : ℝ) ^ (k₀ + (n : ℤ)) • ξ)) /
          ((2 : ℝ) ^ (k₀ + (n : ℤ)) : ℂ)‖ ≤ A₂ * ‖ξ‖ * (1 / 2 : ℝ) ^ n := by
        rw [norm_div, ← Complex.ofReal_ofNat, ← Complex.ofReal_zpow, Complex.norm_real,
          Real.norm_of_nonneg hk_pos.le, hinner_eq]
        have h1 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (k₀ + (n : ℤ)) * ‖ξ‖ := by
          rw [zpow_add₀ two_ne_zero, zpow_natCast]
          calc (2 : ℝ) ^ n = 1 * (2 : ℝ) ^ n := (one_mul _).symm
            _ ≤ ((2 : ℝ) ^ k₀ * ‖ξ‖) * (2 : ℝ) ^ n :=
                mul_le_mul_of_nonneg_right h2k₀_lo (by positivity)
            _ = (2 : ℝ) ^ k₀ * (2 : ℝ) ^ n * ‖ξ‖ := by ring
        have hinv : ((2 : ℝ) ^ (k₀ + (n : ℤ)))⁻¹ ≤ ‖ξ‖ * (1 / 2 : ℝ) ^ n := by
          rw [one_div, inv_pow]
          have h2 : (1 : ℝ) / (2 : ℝ) ^ (k₀ + (n : ℤ)) ≤ ‖ξ‖ / (2 : ℝ) ^ n := by
            rw [div_le_div_iff₀ hk_pos (by positivity)]
            linarith
          simpa [one_div, div_eq_mul_inv] using h2
        calc ‖_‖ / (2 : ℝ) ^ (k₀ + (n : ℤ))
            ≤ A₂ / (2 : ℝ) ^ (k₀ + (n : ℤ)) := div_le_div_of_nonneg_right hnum hk_pos.le
          _ = A₂ * ((2 : ℝ) ^ (k₀ + (n : ℤ)))⁻¹ := div_eq_mul_inv _ _
          _ ≤ A₂ * (‖ξ‖ * (1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hinv hA₂_pos.le
          _ = A₂ * ‖ξ‖ * (1 / 2 : ℝ) ^ n := by ring
      have hsq : ‖((𝐞 ⟪(2 : ℝ) ^ (k₀ + (n : ℤ)) • z, ξ⟫ : ℂ) - 1 -
          2 * Real.pi * Complex.I * (⟪(2 : ℝ) ^ (k₀ + (n : ℤ)) • z, ξ⟫ : ℂ) *
            𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ((2 : ℝ) ^ (k₀ + (n : ℤ)) • ξ)) /
          ((2 : ℝ) ^ (k₀ + (n : ℤ)) : ℂ)‖ ^ 2 ≤
          (A₂ ^ 2 * ‖ξ‖ ^ 2) * (1 / 4 : ℝ) ^ n := by
        calc _ ≤ (A₂ * ‖ξ‖ * (1 / 2 : ℝ) ^ n) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hdiv_le 2
          _ = (A₂ ^ 2 * ‖ξ‖ ^ 2) * ((1 / 2 : ℝ) ^ 2) ^ n := by
              rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
          _ = (A₂ ^ 2 * ‖ξ‖ ^ 2) * (1 / 4 : ℝ) ^ n := by norm_num
      dsimp only [F]
      rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hsq
    refine (tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  have hneg_part : (∑' n : ℕ, F (k₀ + -((n : ℤ) + 1))) ≤
      ENNReal.ofReal ((4 / 3 : ℝ) * A₁ ^ 2 * ‖ξ‖ ^ 2) := by
    have hterm : ∀ n : ℕ, F (k₀ + -((n : ℤ) + 1)) ≤
        ENNReal.ofReal (A₁ ^ 2 * ‖ξ‖ ^ 2) * (ENNReal.ofReal (1 / 4 : ℝ)) ^ n := by
      intro n
      let k : ℤ := k₀ + -((n : ℤ) + 1)
      have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hnorm_ζ : ‖(2 : ℝ) ^ k • ξ‖ ≤ (1 / 2 : ℝ) ^ n := by
        rw [norm_smul, Real.norm_of_nonneg hk_pos.le]
        have hk_eq : (2 : ℝ) ^ k = (2 : ℝ) ^ k₀ * ((2 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ n) := by
          dsimp only [k]
          rw [zpow_add₀ two_ne_zero]
          congr 1
          rw [zpow_neg, zpow_add₀ two_ne_zero, zpow_natCast, zpow_one, mul_inv, one_div,
            inv_pow, mul_comm]
        rw [hk_eq]
        calc (2 : ℝ) ^ k₀ * ((2 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ n) * ‖ξ‖
            = ((2 : ℝ) ^ k₀ * ‖ξ‖) * (2 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ n := by ring
          _ ≤ 2 * (2 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ n := by
              gcongr
          _ = (1 / 2 : ℝ) ^ n := by norm_num
      have hζ_le1 : ‖(2 : ℝ) ^ k • ξ‖ ≤ 1 :=
        hnorm_ζ.trans (pow_le_one₀ (by norm_num) (by norm_num))
      have hnum := hmu_small ((2 : ℝ) ^ k • ξ) hζ_le1
      have hinner_eq : ⟪(2 : ℝ) ^ k • z, ξ⟫ = ⟪z, (2 : ℝ) ^ k • ξ⟫ := by
        rw [real_inner_smul_left, real_inner_smul_right]
      have hdiv_le : ‖((𝐞 ⟪(2 : ℝ) ^ k • z, ξ⟫ : ℂ) - 1 -
          2 * Real.pi * Complex.I * (⟪(2 : ℝ) ^ k • z, ξ⟫ : ℂ) *
            𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ((2 : ℝ) ^ k • ξ)) /
          ((2 : ℝ) ^ k : ℂ)‖ ≤ A₁ * ‖ξ‖ * (1 / 2 : ℝ) ^ n := by
        rw [norm_div, ← Complex.ofReal_ofNat, ← Complex.ofReal_zpow, Complex.norm_real,
          Real.norm_of_nonneg hk_pos.le, hinner_eq]
        calc ‖_‖ / (2 : ℝ) ^ k
            ≤ (A₁ * ‖(2 : ℝ) ^ k • ξ‖ ^ 2) / (2 : ℝ) ^ k :=
              div_le_div_of_nonneg_right hnum hk_pos.le
          _ = A₁ * ‖ξ‖ * ‖(2 : ℝ) ^ k • ξ‖ := by
              rw [norm_smul, Real.norm_of_nonneg hk_pos.le]
              field_simp [hk_pos.ne']
          _ ≤ A₁ * ‖ξ‖ * (1 / 2 : ℝ) ^ n := by gcongr
      have hsq : ‖((𝐞 ⟪(2 : ℝ) ^ k • z, ξ⟫ : ℂ) - 1 -
          2 * Real.pi * Complex.I * (⟪(2 : ℝ) ^ k • z, ξ⟫ : ℂ) *
            𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ((2 : ℝ) ^ k • ξ)) /
          ((2 : ℝ) ^ k : ℂ)‖ ^ 2 ≤ (A₁ ^ 2 * ‖ξ‖ ^ 2) * (1 / 4 : ℝ) ^ n := by
        calc _ ≤ (A₁ * ‖ξ‖ * (1 / 2 : ℝ) ^ n) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hdiv_le 2
          _ = (A₁ ^ 2 * ‖ξ‖ ^ 2) * ((1 / 2 : ℝ) ^ 2) ^ n := by
              rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
          _ = (A₁ ^ 2 * ‖ξ‖ ^ 2) * (1 / 4 : ℝ) ^ n := by norm_num
      dsimp only [F]
      rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hsq
    refine (tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  calc (∑' n : ℕ, F (k₀ + (n : ℤ))) + ∑' n : ℕ, F (k₀ + -((n : ℤ) + 1))
      ≤ ENNReal.ofReal ((4 / 3 : ℝ) * A₂ ^ 2 * ‖ξ‖ ^ 2) +
          ENNReal.ofReal ((4 / 3 : ℝ) * A₁ ^ 2 * ‖ξ‖ ^ 2) := add_le_add hpos_part hneg_part
    _ = ENNReal.ofReal (((4 / 3 : ℝ) * (A₁ ^ 2 + A₂ ^ 2)) * ‖ξ‖ ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (C_m * ‖ξ‖ ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : (4 / 3 : ℝ) * (A₁ ^ 2 + A₂ ^ 2) ≤ C_m := by
          dsimp [C_m]; nlinarith
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Continuity of the Fréchet derivative of `dorronsoroMollifyScalar d f k` when `f` is
continuous. -/
theorem continuous_fderiv_dorronsoroMollifyScalar {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (k : ℤ) :
    Continuous (fderiv ℝ (dorronsoroMollifyScalar d f k)) := by
  have hfun : fderiv ℝ (dorronsoroMollifyScalar d f k) =
      fun u ↦ ∫ y, (f y) • fderiv ℝ (dorronsoroKernel d k) (u - y) :=
    funext fun u ↦ (hasFDerivAt_dorronsoroMollifyScalar hf k u).fderiv
  rw [hfun]
  have hK1 : ContDiff ℝ 1 (dorronsoroKernel d k) :=
    (dorronsoroKernel_contDiff d k).of_le (by simp)
  have hconv : (fun u ↦ ∫ y, (f y) • fderiv ℝ (dorronsoroKernel d k) (u - y)) =
      (fderiv ℝ (dorronsoroKernel d k)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip] f := by
    refine funext fun u ↦ ?_
    rw [convolution_def]
    have hsub := integral_sub_left_eq_self
      (fun y ↦ (f (u - y)) • fderiv ℝ (dorronsoroKernel d k) y) volume u
    simpa [sub_sub_cancel] using hsub
  rw [hconv]
  exact ((dorronsoroKernel_hasCompactSupport d k).fderiv ℝ).continuous_convolution_left _
    (hK1.continuous_fderiv one_ne_zero) hf.locallyIntegrable

private noncomputable def dorronsoroMult (d : ℕ) (k : ℤ)
    (z ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖((𝐞 ⟪(2 : ℝ) ^ k • z, ξ⟫ : ℂ) - 1 -
      2 * Real.pi * Complex.I * (⟪(2 : ℝ) ^ k • z, ξ⟫ : ℂ) *
        𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ((2 : ℝ) ^ k • ξ)) /
    ((2 : ℝ) ^ k : ℂ)‖ ^ 2

private lemma dorronsoro_plancherel_step {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_cpt : HasCompactSupport f) (k : ℤ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ u : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (((f (u + (2 : ℝ) ^ k • z) - f u -
          fderiv ℝ (dorronsoroMollifyScalar d f k) u ((2 : ℝ) ^ k • z)) /
            (2 : ℝ) ^ k) ^ 2) =
    ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (dorronsoroMult d k z ξ * ‖𝓕 (fun u ↦ (f u : ℂ)) ξ‖ ^ 2) := by
  let fc : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦ (f u : ℂ)
  have hfc_cont : Continuous fc := Complex.continuous_ofReal.comp hf_cont
  have hfc_cpt : HasCompactSupport fc := hf_cpt.comp_left Complex.ofReal_zero
  have hfc_int : Integrable fc := hfc_cont.integrable_of_hasCompactSupport hfc_cpt
  let h : EuclideanSpace ℝ (Fin d) := (2 : ℝ) ^ k • z
  let K : EuclideanSpace ℝ (Fin d) → ℝ := dorronsoroKernel d k
  have hKc : ContDiff ℝ ∞ K := dorronsoroKernel_contDiff d k
  have hK1 : ContDiff ℝ 1 K := hKc.of_le (by simp)
  have hKcpt : HasCompactSupport K := dorronsoroKernel_hasCompactSupport d k
  let Khc : EuclideanSpace ℝ (Fin d) → ℂ := fun w ↦ (fderiv ℝ K w h : ℂ)
  have hKhc_cont : Continuous Khc :=
    Complex.continuous_ofReal.comp
      ((ContinuousLinearMap.apply ℝ ℝ h).continuous.comp (hK1.continuous_fderiv one_ne_zero))
  have hKhc_cpt : HasCompactSupport Khc := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ((2 : ℝ) ^ k))
      fun w hw ↦ dorronsoroKernel_tsupport_subset d k ?_
    by_contra hnot
    have heq : K =ᶠ[𝓝 w] (fun _ ↦ (0 : ℝ)) :=
      Filter.mem_of_superset ((isClosed_tsupport K).isOpen_compl.mem_nhds hnot)
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    exact hw (by simp [Khc, heq.fderiv_eq])
  have hKhc_int : Integrable Khc := hKhc_cont.integrable_of_hasCompactSupport hKhc_cpt
  have hconv_eq : ∀ u : EuclideanSpace ℝ (Fin d),
      (fderiv ℝ (dorronsoroMollifyScalar d f k) u h : ℂ) =
        (Khc ⋆[ContinuousLinearMap.mul ℂ ℂ] fc) u := fun u ↦ by
    rw [fderiv_dorronsoroMollifyScalar_apply hf_cont k u h, convolution_def,
      ← integral_complex_ofReal]
    have hsub := integral_sub_left_eq_self (fun y ↦ Khc y * fc (u - y)) volume u
    simp only [ContinuousLinearMap.mul_apply']
    have hcomm : (fun y ↦ ((fderiv ℝ K (u - y) h * f y : ℝ) : ℂ)) =
        fun y ↦ Khc (u - y) * fc y := by
      ext y; simp [Khc, fc]
    rw [hcomm]
    simpa [sub_sub_cancel] using hsub
  let G : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦
    ((2 : ℝ) ^ k : ℂ)⁻¹ *
      (fc (u + h) - fc u - (Khc ⋆[ContinuousLinearMap.mul ℂ ℂ] fc) u)
  have hconv_cont : Continuous (Khc ⋆[ContinuousLinearMap.mul ℂ ℂ] fc) :=
    hKhc_cpt.continuous_convolution_left (ContinuousLinearMap.mul ℂ ℂ) hKhc_cont
      hfc_cont.locallyIntegrable
  have hconv_cpt : HasCompactSupport (Khc ⋆[ContinuousLinearMap.mul ℂ ℂ] fc) :=
    hKhc_cpt.convolution (ContinuousLinearMap.mul ℂ ℂ) hfc_cpt
  have hG_cont : Continuous G :=
    continuous_const.mul
      (((hfc_cont.comp (continuous_id.add continuous_const)).sub hfc_cont).sub hconv_cont)
  have hG_cpt : HasCompactSupport G :=
    (((hfc_cpt.comp_homeomorph (Homeomorph.addRight h)).sub hfc_cpt).sub hconv_cpt).mul_left
  have hG_int : Integrable G := hG_cont.integrable_of_hasCompactSupport hG_cpt
  have hG_L2 : MemLp G 2 := hG_cont.memLp_of_hasCompactSupport hG_cpt
  have hFKhc : ∀ ξ : EuclideanSpace ℝ (Fin d),
      𝓕 Khc ξ = 2 * Real.pi * Complex.I * (⟪h, ξ⟫ : ℂ) *
        𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ((2 : ℝ) ^ k • ξ) := by
    intro ξ
    let Kc : EuclideanSpace ℝ (Fin d) → ℂ := fun w ↦ (K w : ℂ)
    have hKc_int : Integrable Kc :=
      (Complex.continuous_ofReal.comp hKc.continuous).integrable_of_hasCompactSupport
        (hKcpt.comp_left Complex.ofReal_zero)
    have hKc_diff : Differentiable ℝ Kc := Complex.ofRealCLM.differentiable.comp
      (hKc.differentiable (by simp))
    have hKc'_int : Integrable (fderiv ℝ Kc) :=
      ((Complex.ofRealCLM.contDiff.comp hKc).of_le (by simp) |>.continuous_fderiv
        one_ne_zero).integrable_of_hasCompactSupport
          ((hKcpt.comp_left Complex.ofReal_zero).fderiv ℝ)
    have hKhc_eq : Khc = fun w ↦ fderiv ℝ Kc w h := by
      ext w
      have hd := (Complex.ofRealCLM.hasFDerivAt.comp w
        (hK1.differentiable one_ne_zero w).hasFDerivAt).fderiv
      have hcomp : Complex.ofRealCLM ∘ K = Kc := rfl
      rw [hcomp] at hd
      simpa [Khc] using congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ ↦ L h) hd.symm
    have heval_comm : 𝓕 (fun w ↦ fderiv ℝ Kc w h) ξ = (𝓕 (fderiv ℝ Kc) ξ) h := by
      simp only [Real.fourier_eq]
      let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) →L[ℝ] ℂ :=
        ContinuousLinearMap.apply ℝ ℂ h
      have hint_ev : Integrable (fun w ↦ 𝐞 (-⟪w, ξ⟫) • fderiv ℝ Kc w) := by
        refine hKc'_int.norm.mono' ?_ (ae_of_all _ fun w ↦ by simp)
        exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_neg.comp (continuous_id.inner continuous_const)))).smul
          ((Complex.ofRealCLM.contDiff.comp hKc).of_le (by simp) |>.continuous_fderiv
            one_ne_zero)).aestronglyMeasurable
      have hev := ev.integral_comp_comm hint_ev
      have hpt_ev : (fun w ↦ ev (𝐞 (-⟪w, ξ⟫) • fderiv ℝ Kc w)) =
          fun w ↦ 𝐞 (-⟪w, ξ⟫) • fderiv ℝ Kc w h := by
        ext w; simp [ev, Circle.smul_def]
      rw [← hpt_ev]
      exact hev
    rw [hKhc_eq, heval_comm, congrFun (Real.fourier_fderiv hKc_int hKc_diff hKc'_int) ξ,
      VectorFourier.fourierSMulRight_apply]
    simp only [_root_.neg_apply, neg_smul, Complex.real_smul, smul_eq_mul]
    rw [innerSL_apply_apply, real_inner_comm,
      show 𝓕 Kc ξ = 𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ((2 : ℝ) ^ k • ξ) from
        fourier_dorronsoroKernel k ξ]
    ring
  have hFG : ∀ ξ : EuclideanSpace ℝ (Fin d),
      𝓕 G ξ = (((𝐞 ⟪h, ξ⟫ : ℂ) - 1 -
          2 * Real.pi * Complex.I * (⟪h, ξ⟫ : ℂ) *
            𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ((2 : ℝ) ^ k • ξ)) /
          ((2 : ℝ) ^ k : ℂ)) * 𝓕 fc ξ := by
    intro ξ
    have hconv_int : Integrable (Khc ⋆[ContinuousLinearMap.mul ℂ ℂ] fc) :=
      hconv_cont.integrable_of_hasCompactSupport hconv_cpt
    have htr_int : Integrable (fun u ↦ fc (u + h)) := hfc_int.comp_add_right h
    have hsub_int : Integrable (fun u ↦ fc (u + h) - fc u) := htr_int.sub hfc_int
    have hfourier_sub : ∀ {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℂ},
        Integrable g₁ → Integrable g₂ →
        𝓕 (fun u ↦ g₁ u - g₂ u) ξ = 𝓕 g₁ ξ - 𝓕 g₂ ξ := by
      intro g₁ g₂ hg₁ hg₂
      simp only [Real.fourier_eq, smul_sub]
      have hf_int : ∀ {g : EuclideanSpace ℝ (Fin d) → ℂ}, Integrable g →
          Integrable (fun u ↦ 𝐞 (-⟪u, ξ⟫) • g u) := fun {g} hg ↦
        hg.norm.mono' (((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_neg.comp
            (continuous_id.inner continuous_const)))).aestronglyMeasurable).smul
          hg.aestronglyMeasurable) (ae_of_all _ fun u ↦ by simp)
      exact integral_sub (hf_int hg₁) (hf_int hg₂)
    have hG_smul : G = ((2 : ℝ) ^ k : ℂ)⁻¹ •
        (fun u ↦ fc (u + h) - fc u - (Khc ⋆[ContinuousLinearMap.mul ℂ ℂ] fc) u) := rfl
    rw [hG_smul, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
      hfourier_sub hsub_int hconv_int, hfourier_sub htr_int hfc_int,
      fourier_translate fc h ξ, Real.fourier_mul_convolution_eq hKhc_int hfc_int, hFKhc ξ]
    ring
  have hlhs_eq : ∀ u, ENNReal.ofReal (((f (u + h) - f u -
      fderiv ℝ (dorronsoroMollifyScalar d f k) u h) / (2 : ℝ) ^ k) ^ 2) =
      ‖G u‖ₑ ^ (2 : ℝ) := fun u ↦ by
    have hGu : G u = (((f (u + h) - f u -
        fderiv ℝ (dorronsoroMollifyScalar d f k) u h) / (2 : ℝ) ^ k : ℝ) : ℂ) := by
      dsimp only [G]; rw [← hconv_eq u]; dsimp only [fc]; push_cast; ring
    rw [hGu, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrhs_eq : ∀ ξ,
      ENNReal.ofReal (dorronsoroMult d k z ξ * ‖𝓕 (fun u ↦ (f u : ℂ)) ξ‖ ^ 2) =
      ‖𝓕 G ξ‖ₑ ^ (2 : ℝ) := fun ξ ↦ by
    rw [hFG ξ, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two, norm_mul, mul_pow]; rfl
  rw [lintegral_congr hlhs_eq, lintegral_congr hrhs_eq]
  exact (lintegral_enorm_fourier_sq_eq hG_int hG_L2).symm

private lemma dorronsoro_ball_change_step {d : ℕ} {ρ : ℝ} (k : ℤ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hφ_meas : Measurable φ) :
    ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k), φ h =
    ⨍⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ, φ ((2 : ℝ) ^ k • z) := by
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hball_eq : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k) =
      (2 : ℝ) ^ k • Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ := by
    ext h
    simp only [Metric.mem_ball, dist_zero_right, Set.mem_smul_set]
    refine ⟨fun hh ↦ ⟨(2 : ℝ) ^ (-k) • h, ?_, ?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (2 : ℝ) ^ (-k) * ‖h‖ < (2 : ℝ) ^ (-k) * (ρ * (2 : ℝ) ^ k) :=
            mul_lt_mul_of_pos_left hh (by positivity)
        _ = ρ * ((2 : ℝ) ^ (-k) * (2 : ℝ) ^ k) := by ring
        _ = ρ := by rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, mul_one]
    · rw [smul_smul, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, one_smul]
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hk_pos.le, mul_comm]
      exact mul_lt_mul_of_pos_right hz hk_pos
  have hvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k)) =
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ) := by
    rw [hball_eq, Measure.addHaar_smul_of_nonneg volume hk_pos.le, finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow hk_pos.le]
  have hlint :
      ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k), φ h =
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) *
        ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ, φ ((2 : ℝ) ^ k • z) := by
    let smulF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ (2 : ℝ) ^ k • z
    have hmap : Measure.map smulF volume =
        ENNReal.ofReal ((((2 : ℝ) ^ k) ^ d)⁻¹) •
          (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      have h := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (r := (2 : ℝ) ^ k) hk_pos.ne'
      rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hk_pos d))] at h
      exact h
    have hpre : smulF ⁻¹' Metric.ball 0 (ρ * (2 : ℝ) ^ k) = Metric.ball 0 ρ := by
      ext z
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, smulF, norm_smul,
        Real.norm_of_nonneg hk_pos.le]
      rw [mul_comm, mul_lt_mul_iff_left₀ hk_pos]
    have hsmul_meas : Measurable smulF := (continuous_const_smul ((2 : ℝ) ^ k)).measurable
    have h1 : ∫⁻ z in Metric.ball 0 ρ, φ (smulF z) =
        ∫⁻ h in Metric.ball 0 (ρ * (2 : ℝ) ^ k), φ h ∂(Measure.map smulF volume) := by
      rw [setLIntegral_map measurableSet_ball hφ_meas hsmul_meas, hpre]
    rw [hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul] at h1
    have hmul_inv :
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) * ENNReal.ofReal ((((2 : ℝ) ^ k) ^ d)⁻¹) = 1 := by
      rw [← ENNReal.ofReal_mul (pow_pos hk_pos d).le, mul_inv_cancel₀ (pow_pos hk_pos d).ne',
        ENNReal.ofReal_one]
    calc ∫⁻ h in Metric.ball 0 (ρ * (2 : ℝ) ^ k), φ h
        = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) *
            (ENNReal.ofReal ((((2 : ℝ) ^ k) ^ d)⁻¹) *
              ∫⁻ h in Metric.ball 0 (ρ * (2 : ℝ) ^ k), φ h) := by
          rw [← mul_assoc, hmul_inv, one_mul]
      _ = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) *
            ∫⁻ z in Metric.ball 0 ρ, φ ((2 : ℝ) ^ k • z) := by rw [← h1]
  rw [setLAverage_eq, setLAverage_eq, hlint, hvol]
  exact ENNReal.mul_div_mul_left _ _
    (ENNReal.ofReal_pos.mpr (pow_pos hk_pos d)).ne' ENNReal.ofReal_ne_top

private lemma dorronsoro_swap_k_step {d : ℕ} {ρ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_cpt : HasCompactSupport f) (k : ℤ) :
    (∫⁻ u, ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
      ENNReal.ofReal (((f (u + h) - f u -
          fderiv ℝ (dorronsoroMollifyScalar d f k) u h) / (2 : ℝ) ^ k) ^ 2)) =
    ⨍⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
      ∫⁻ ξ, ENNReal.ofReal
        (dorronsoroMult d k z ξ * ‖𝓕 (fun u ↦ (f u : ℂ)) ξ‖ ^ 2) := by
  have hball_change : ∀ u : EuclideanSpace ℝ (Fin d),
      ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
        ENNReal.ofReal (((f (u + h) - f u -
            fderiv ℝ (dorronsoroMollifyScalar d f k) u h) / (2 : ℝ) ^ k) ^ 2) =
      ⨍⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
        ENNReal.ofReal (((f (u + (2 : ℝ) ^ k • z) - f u -
            fderiv ℝ (dorronsoroMollifyScalar d f k) u ((2 : ℝ) ^ k • z)) /
              (2 : ℝ) ^ k) ^ 2) := fun u ↦
    dorronsoro_ball_change_step k <|
      ENNReal.measurable_ofReal.comp (Continuous.measurable <|
        ((((hf_cont.comp (continuous_const.add continuous_id)).sub
          continuous_const).sub
            (fderiv ℝ (dorronsoroMollifyScalar d f k) u).continuous).div_const _).pow 2)
  have hmeas_uz :
      Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (((f (p.1 + (2 : ℝ) ^ k • p.2) - f p.1 -
            fderiv ℝ (dorronsoroMollifyScalar d f k) p.1 ((2 : ℝ) ^ k • p.2)) /
              (2 : ℝ) ^ k) ^ 2) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.pow_const (Measurable.div_const ?_ _) 2)
    have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f (p.1 + (2 : ℝ) ^ k • p.2) - f p.1 :=
      (hf_cont.comp
        (continuous_fst.add ((continuous_const : Continuous fun _ ↦ (2 : ℝ) ^ k).smul
          continuous_snd))).sub (hf_cont.comp continuous_fst)
    have hm2 : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (dorronsoroMollifyScalar d f k) p.1 ((2 : ℝ) ^ k • p.2) := by
      have hfd_cont := continuous_fderiv_dorronsoroMollifyScalar hf_cont k
      exact ((isBoundedBilinearMap_apply (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin d)) (F := ℝ)).continuous.comp
        ((hfd_cont.comp continuous_fst).prodMk
          ((continuous_const : Continuous fun _ ↦ (2 : ℝ) ^ k).smul continuous_snd))).measurable
    exact hc1.measurable.sub hm2
  rw [lintegral_congr hball_change, setLAverage_eq, div_eq_mul_inv]
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u z ↦
    ENNReal.ofReal (((f (u + (2 : ℝ) ^ k • z) - f u -
        fderiv ℝ (dorronsoroMollifyScalar d f k) u ((2 : ℝ) ^ k • z)) / (2 : ℝ) ^ k) ^ 2)
  have hml : Measurable fun u ↦
      ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ, g u z :=
    Measurable.lintegral_prod_right' hmeas_uz
  rw [lintegral_congr fun u ↦ by rw [setLAverage_eq, div_eq_mul_inv]]
  change (∫⁻ u, (∫⁻ z in Metric.ball 0 ρ, g u z) * (volume (Metric.ball 0 ρ))⁻¹) = _
  rw [lintegral_mul_const _ hml, lintegral_lintegral_swap hmeas_uz.aemeasurable]
  congr 1
  exact setLIntegral_congr_fun measurableSet_ball fun z _ ↦
    dorronsoro_plancherel_step hf_cont hf_cpt k z

private lemma measurable_dorronsoroMult {d : ℕ} (k : ℤ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      dorronsoroMult d k p.1 p.2 := by
  have hΦ_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ (dorronsoroBump d w : ℂ)) :=
    (Complex.continuous_ofReal.comp
      (dorronsoroBump_contDiff d).continuous).integrable_of_hasCompactSupport
      ((dorronsoroBump_hasCompactSupport d).comp_left Complex.ofReal_zero)
  refine Continuous.measurable ?_
  have hinner : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪(2 : ℝ) ^ k • p.1, p.2⟫ :=
    ((continuous_const : Continuous fun _ ↦ (2 : ℝ) ^ k).smul continuous_fst).inner
      continuous_snd
  have hnum : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (𝐞 ⟪(2 : ℝ) ^ k • p.1, p.2⟫ : ℂ) - 1 -
        2 * Real.pi * Complex.I * (⟪(2 : ℝ) ^ k • p.1, p.2⟫ : ℂ) *
          𝓕 (fun w ↦ (dorronsoroBump d w : ℂ)) ((2 : ℝ) ^ k • p.2) :=
    ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp hinner)).sub
      continuous_const).sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp hinner)).mul
        (hΦ_int.continuous_fourier.comp
          ((continuous_const : Continuous fun _ ↦ (2 : ℝ) ^ k).smul continuous_snd)))
  exact (continuous_norm.comp (hnum.div_const _)).pow 2

private lemma dorronsoro_tsum_fourier_bound {d : ℕ} (hd : 1 ≤ d) {ρ C_m : ℝ}
    (hρ : 0 < ρ) (hCm_pos : 0 < C_m)
    (m : ℤ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : EuclideanSpace ℝ (Fin d) → ℝ)
    (hm_nonneg : ∀ k z ξ, 0 ≤ m k z ξ)
    (hm_meas : ∀ k, Measurable
      fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (m k p.1 p.2 * a p.2))
    (hCm : ∀ ⦃z ξ : EuclideanSpace ℝ (Fin d)⦄, z ∈ Metric.ball 0 ρ → ξ ≠ 0 →
      (∑' k : ℤ, ENNReal.ofReal (m k z ξ)) ≤ ENNReal.ofReal (C_m * ‖ξ‖ ^ 2)) :
    (∑' k : ℤ, ⨍⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
      ∫⁻ ξ, ENNReal.ofReal (m k z ξ * a ξ)) ≤
      ENNReal.ofReal C_m * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * a ξ) := by
  have hvol_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ) :=
    Metric.measure_ball_pos volume 0 hρ
  have hvol_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ) < ⊤ :=
    measure_ball_lt_top
  have hzero_null : volume ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    have heq : ({0} : Set (EuclideanSpace ℝ (Fin d))) =
        (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
          Set.univ.pi (fun _ : Fin d ↦ ({0} : Set ℝ)) := by
      ext u
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_univ_pi]
      exact ⟨fun h j ↦ by simp [h], fun h ↦ PiLp.ext fun j ↦ by simpa using h j⟩
    rw [heq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 0).nullMeasurableSet,
      volume_pi, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) (measure_singleton 0)
  have hGm' : ∀ k, Measurable (fun z ↦ ∫⁻ ξ, ENNReal.ofReal (m k z ξ * a ξ)) := fun k ↦
    Measurable.lintegral_prod_right' (hm_meas k)
  have hGm'' : ∀ z k, Measurable (fun ξ ↦ ENNReal.ofReal (m k z ξ * a ξ)) := fun z k ↦
    (hm_meas k).comp (measurable_const.prodMk measurable_id)
  calc (∑' k : ℤ, ⨍⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
          ∫⁻ ξ, ENNReal.ofReal (m k z ξ * a ξ))
      = ⨍⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
          ∫⁻ ξ, ∑' k : ℤ, ENNReal.ofReal (m k z ξ * a ξ) := by
        rw [tsum_congr fun k ↦ by rw [setLAverage_eq, div_eq_mul_inv],
          setLAverage_eq, div_eq_mul_inv, ENNReal.tsum_mul_right]
        congr 1
        rw [← lintegral_tsum fun k ↦ (hGm' k).aemeasurable]
        exact setLIntegral_congr_fun measurableSet_ball fun z _ ↦
          (lintegral_tsum fun k ↦ (hGm'' z k).aemeasurable).symm
    _ ≤ ⨍⁻ _z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
          ENNReal.ofReal C_m * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * a ξ) := by
        rw [setLAverage_eq, setLAverage_eq]
        refine ENNReal.div_le_div_right ?_ _
        refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun z hz ↦ ?_)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr hzero_null] with ξ hξ
        have hξ_ne : ξ ≠ 0 := fun h0 ↦ hξ (Set.mem_singleton_iff.mpr h0)
        have hmul_out :
            (∑' k : ℤ, ENNReal.ofReal (m k z ξ * a ξ)) =
            (∑' k : ℤ, ENNReal.ofReal (m k z ξ)) * ENNReal.ofReal (a ξ) := by
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun k ↦ ENNReal.ofReal_mul (hm_nonneg k z ξ)
        rw [hmul_out]
        calc _ ≤ ENNReal.ofReal (C_m * ‖ξ‖ ^ 2) * ENNReal.ofReal (a ξ) :=
              mul_le_mul_left (hCm hz hξ_ne) _
          _ = ENNReal.ofReal C_m * ENNReal.ofReal (‖ξ‖ ^ 2 * a ξ) := by
              rw [ENNReal.ofReal_mul hCm_pos.le, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    _ = ENNReal.ofReal C_m * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * a ξ) :=
        setLAverage_const hvol_pos.ne' hvol_lt_top.ne _

/-- **Scalar Dorronsoro $L^2$ affine-approximation theorem.** For $d \ge 1$ and $\rho > 0$,
there exists $C_D(d, \rho) > 0$ such that every compactly supported $M$-Lipschitz function
$f : \mathbb{R}^d \to \mathbb{R}$ satisfies
$\sum_{k \in \mathbb{Z}} \int_{\mathbb{R}^d} \fint_{B(0, \rho 2^k)}
\left(\frac{f(u + h) - f(u) - D(\Phi_{d,k} * f)(u) h}{2^k}\right)^2 dh \, du
\le C_D M^2 |\mathrm{supp}(f)|$. -/
theorem dorronsoro_scalar_tsum_le {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C_D : ℝ, 0 < C_D ∧
      ∀ ⦃M : ℝ≥0⦄ ⦃f : EuclideanSpace ℝ (Fin d) → ℝ⦄,
        LipschitzWith M f → HasCompactSupport f →
        (∑' k : ℤ, ∫⁻ u : EuclideanSpace ℝ (Fin d),
          ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
            ENNReal.ofReal
              (((f (u + h) - f u -
                  fderiv ℝ (dorronsoroMollifyScalar d f k) u h) / (2 : ℝ) ^ k) ^ 2)) ≤
          ENNReal.ofReal (C_D * (M : ℝ) ^ 2) * volume (tsupport f) := by
  obtain ⟨C_m, hCm_pos, hCm⟩ := tsum_dorronsoro_multiplier_le (d := d) hρ
  let C_D : ℝ := C_m * ((2 * d : ℝ) / (2 * Real.pi) ^ 2)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hCD_pos : 0 < C_D := by positivity
  refine ⟨C_D, hCD_pos, fun M f hf_lip hf_cpt ↦ ?_⟩
  have hfc_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ (f u : ℂ)) :=
    (Complex.continuous_ofReal.comp hf_lip.continuous).integrable_of_hasCompactSupport
      (hf_cpt.comp_left Complex.ofReal_zero)
  have ha_meas : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖𝓕 (fun u ↦ (f u : ℂ)) ξ‖ ^ 2) :=
    ((continuous_norm.comp hfc_int.continuous_fourier).pow 2).measurable
  have h1 := dorronsoro_tsum_fourier_bound hd hρ hCm_pos
    (dorronsoroMult d) (fun ξ ↦ ‖𝓕 (fun u ↦ (f u : ℂ)) ξ‖ ^ 2)
    (fun _ _ _ ↦ sq_nonneg _)
    (fun k ↦ ENNReal.measurable_ofReal.comp
      ((measurable_dorronsoroMult k).mul (ha_meas.comp measurable_snd)))
    hCm
  have hswap : (∑' k : ℤ, ∫⁻ u : EuclideanSpace ℝ (Fin d),
      ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
        ENNReal.ofReal (((f (u + h) - f u -
            fderiv ℝ (dorronsoroMollifyScalar d f k) u h) / (2 : ℝ) ^ k) ^ 2)) =
      ∑' k : ℤ, ⨍⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
        ∫⁻ ξ, ENNReal.ofReal
          (dorronsoroMult d k z ξ * ‖𝓕 (fun u ↦ (f u : ℂ)) ξ‖ ^ 2) :=
    tsum_congr fun k ↦ dorronsoro_swap_k_step hf_lip.continuous hf_cpt k
  calc _ = _ := hswap
    _ ≤ ENNReal.ofReal C_m *
          ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * ‖𝓕 (fun u ↦ (f u : ℂ)) ξ‖ ^ 2) := h1
    _ ≤ ENNReal.ofReal C_m *
          (ENNReal.ofReal ((2 * d : ℝ) / (2 * Real.pi) ^ 2 * (M : ℝ) ^ 2) *
            volume (tsupport f)) :=
        mul_le_mul_right (dorronsoro_fourier_energy_le hf_lip hf_cpt) _
    _ = ENNReal.ofReal (C_D * (M : ℝ) ^ 2) * volume (tsupport f) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hCm_pos.le]
        congr 2; dsimp [C_D]; ring

end DorronsoroMain

end MeasureTheory
