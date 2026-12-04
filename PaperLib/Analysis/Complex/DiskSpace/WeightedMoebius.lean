/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import TauCeti.Analysis.Complex.Poisson.Integral

import PaperLib.Analysis.CoronaCauchyBeltrami.WolffGreen
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison

/-!
# Subharmonic Mean Value, Weighted Möbius Invariance, and Boundary Decay on Weighted Bergman Spaces

Develops the subharmonic mean-value theory, weighted Möbius invariance, and uniform boundary decay
for weighted Bergman spaces $A_\beta^p(\mathbb{D})$ across all exponents $0 < p < \infty$ and
weights $\beta > -1$ on `Metric.ball (0 : ℂ) 1`:

## Main declarations

* `Complex.norm_rpow_le_planarPoissonIntegral`, `Complex.norm_rpow_le_circleAverage`,
  `Complex.norm_apply_zero_rpow_le_weightedDiskAreaMeasure`: subharmonic Poisson and spherical
  mean-value inequalities for $|f|^p$ across all $0 < p < \infty$, and weighted Bergman origin bound
  $|f(0)|^p \le (\beta + 1) \int_{\mathbb{D}} |f|^p\,\mathrm{d}A_\beta$ for all $\beta > -1$.
* `Complex.weightedMoebiusTransform`, `Complex.weightedMoebiusTransform_apply`,
  `Complex.weightedMoebiusTransform_apply_zero`,
  `Complex.differentiableOn_weightedMoebiusTransform`,
  `Complex.weightedMoebiusTransform_norm_rpow_mul_weight_eq`,
  `Complex.memLp_weightedMoebiusTransform_iff`,
  `Complex.integral_norm_rpow_weightedMoebiusTransform`,
  `Complex.exists_kernel_of_weightedMoebiusTransform_eq_const`: weighted Möbius involution
  $(T_a^{p,\beta} f)(z) = f(\psi_a(z)) (1 - |a|^2)^{(\beta+2)/p} (1 + \bar a z)^{-2(\beta+2)/p}$
  preserving holomorphicity, $u(z) = |f(z)|^p (1 - |z|^2)^{\beta+2}$, and $L^r(\mathrm{d}A_\gamma)$
  whenever $r(\beta+2) = p(\gamma+2)$.
* `Complex.norm_rpow_mul_weight_tendsto_zero`, `Complex.isCompact_superlevel_norm_rpow_mul_weight`,
  `Complex.exists_isMaxOn_norm_rpow_mul_weight`: uniform boundary decay
  $(1 - |z|^2)^{\beta+2} |f(z)|^p \to 0$ as $|z| \to 1^-$ for $f \in A_\beta^p(\mathbb{D})$
  ($0 < p$, $-1 < \beta$), compactness of positive superlevel sets, and existence of a global
  maximizer.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Complex

/-! ### 1. General `p > 0` Subharmonic Mean-Value Inequality -/

section SubharmonicMeanValue

/-- **Subharmonic Poisson majorization for `‖f‖ ^ p`** (`0 < p`): if `f` is holomorphic on
`Metric.ball c R'` with `0 < R < R'`, then for all `z ∈ Metric.ball c R`,
`‖f z‖ ^ p ≤ TauCeti.planarPoissonIntegral (fun ζ ↦ ‖f ζ‖ ^ p) c R z`. -/
theorem norm_rpow_le_planarPoissonIntegral {f : ℂ → ℂ} {c z : ℂ} {p R R' : ℝ}
    (hp : 0 < p) (hR0 : 0 < R) (hRR' : R < R')
    (hf : DifferentiableOn ℂ f (ball c R')) (hz : z ∈ ball c R) :
    ‖f z‖ ^ p ≤ TauCeti.planarPoissonIntegral (fun ζ ↦ ‖f ζ‖ ^ p) c R z := by
  have hcl : closedBall c R ⊆ ball c R' := closedBall_subset_ball hRR'
  have hsph : sphere c |R| ⊆ ball c R' := by
    rw [abs_of_pos hR0]
    exact sphere_subset_closedBall.trans hcl
  have hf_cont_sph : ContinuousOn (fun ζ ↦ ‖f ζ‖ ^ 2) (sphere c |R|) :=
    ((hf.continuousOn.mono hsph).norm).pow 2
  have hsph_comp : IsCompact (sphere c |R|) := isCompact_sphere c |R|
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ ∈ sphere c |R|, ‖f ζ‖ ^ 2 ≤ M := by
    by_cases hne : (sphere c |R|).Nonempty
    · obtain ⟨ζ₀, _, hmax⟩ := hsph_comp.exists_isMaxOn hne hf_cont_sph
      exact ⟨‖f ζ₀‖ ^ 2, sq_nonneg _, fun ζ hζ ↦ hmax hζ⟩
    · exact ⟨0, le_rfl, fun ζ hζ ↦ absurd ⟨ζ, hζ⟩ hne⟩
  obtain ⟨M, hM0, hM⟩ := hM_ex
  have huc : UniformContinuousOn (fun t : ℝ ↦ t ^ (p / 2)) (Icc 0 (M + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity))
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨η, hη0, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
  let ε : ℝ := Real.sqrt (min 1 (η / 2))
  have hε0 : 0 < ε := Real.sqrt_pos.mpr (lt_min zero_lt_one (half_pos hη0))
  have hε_sq : ε ^ 2 = min 1 (η / 2) := Real.sq_sqrt (le_min zero_le_one (half_pos hη0).le)
  have hε_le1 : ε ^ 2 ≤ 1 := hε_sq.symm ▸ min_le_left _ _
  have hε_ltη : ε ^ 2 < η := hε_sq.symm ▸ (min_le_right _ _).trans_lt (half_lt_self hη0)
  classical
  let u : ℂ → ℝ := fun w ↦ (‖f w‖ ^ 2 + ε ^ 2) ^ (p / 2)
  let P_ext : ℂ → ℝ := fun w ↦
    if w ∈ ball c R then TauCeti.planarPoissonIntegral u c R w else u w
  have hu_cd : ContDiffOn ℝ 2 u (ball c R') :=
    contDiffOn_norm_sq_add_rpow isOpen_ball hf hε0.ne' (p / 2)
  have hu_cont : ContinuousOn u (closedBall c R) := hu_cd.continuousOn.mono hcl
  have hu_sph : ContinuousOn u (sphere c |R|) := hu_cd.continuousOn.mono hsph
  have hP_harm : HarmonicOnNhd (TauCeti.planarPoissonIntegral u c R) (ball c R) :=
    (TauCeti.harmonicOnNhd_planarPoissonIntegral hu_sph.circleIntegrable').mono
      (Set.disjoint_right.mp (by simpa [abs_of_pos hR0] using sphere_disjoint_ball))
  have hP_cont : ContinuousOn P_ext (closedBall c R) := by
    intro w hw
    by_cases hwb : w ∈ ball c R
    · have heq : P_ext =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral u c R := by
        filter_upwards [isOpen_ball.mem_nhds hwb] with y hy
        simp only [P_ext, hy, ↓reduceIte]
      exact ((hP_harm w hwb).1.continuousAt.congr heq.symm).continuousWithinAt
    · have hws : w ∈ sphere c |R| := by
        rw [abs_of_pos hR0, mem_sphere_iff_norm]
        rw [mem_closedBall, dist_eq_norm] at hw
        rw [mem_ball, dist_eq_norm, not_lt] at hwb
        exact le_antisymm hw hwb
      have hPw : P_ext w = u w := by simp only [P_ext, hwb, ↓reduceIte]
      have hlim_ball : Tendsto P_ext (nhdsWithin w (ball c R)) (𝓝 (u w)) := by
        have h0 := TauCeti.tendsto_planarPoissonIntegral hu_sph hws
        rw [abs_of_pos hR0] at h0
        refine h0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp only [P_ext, hy, ↓reduceIte]
      have hlim_sph : Tendsto P_ext (nhdsWithin w (sphere c R)) (𝓝 (u w)) := by
        have hu_ws : Tendsto u (nhdsWithin w (sphere c R)) (𝓝 (u w)) :=
          (hu_sph w hws).mono_left (by simp [abs_of_pos hR0])
        refine hu_ws.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hnot : y ∉ ball c R := by
          simp [mem_ball, mem_sphere.mp hy]
        simp only [P_ext, hnot, ↓reduceIte]
      have hunion : closedBall c R = ball c R ∪ sphere c R := by
        ext y
        simp only [mem_closedBall, mem_union, mem_ball, mem_sphere]
        exact le_iff_lt_or_eq
      rw [ContinuousWithinAt, hPw, hunion, nhdsWithin_union, tendsto_sup]
      exact ⟨hlim_ball, hlim_sph⟩
  have hint_eq : interior (closedBall c R) = ball c R := interior_closedBall c hR0.ne'
  have hfront_eq : frontier (closedBall c R) = sphere c R := frontier_closedBall c hR0.ne'
  have hcomp := TauCeti.le_of_laplacian_le_of_le_frontier
    (isCompact_closedBall c R) hu_cont hP_cont
    (fun w hw ↦ hu_cd.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hRR'.le (hint_eq ▸ hw))))
    (fun w hw ↦ by
      have hwb : w ∈ ball c R := hint_eq ▸ hw
      have heq : P_ext =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral u c R := by
        filter_upwards [isOpen_ball.mem_nhds hwb] with y hy
        simp only [P_ext, hy, ↓reduceIte]
      exact (hP_harm w hwb).1.congr_of_eventuallyEq heq)
    (fun w hw ↦ by
      have hwb : w ∈ ball c R := hint_eq ▸ hw
      have heq : P_ext =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral u c R := by
        filter_upwards [isOpen_ball.mem_nhds hwb] with y hy
        simp only [P_ext, hy, ↓reduceIte]
      have hΔP : Δ P_ext w = 0 := by
        have hh : HarmonicAt P_ext w := (harmonicAt_congr_nhds heq).mpr (hP_harm w hwb)
        simpa using hh.2.self_of_nhds
      rw [hΔP, laplacian_norm_sq_add_rpow isOpen_ball hf hε0.ne' (p / 2)
        (ball_subset_ball hRR'.le hwb)]
      positivity)
    (fun w hw ↦ by
      have hnot : w ∉ ball c R := by
        simp [mem_ball, mem_sphere.mp (hfront_eq ▸ hw)]
      simp only [P_ext, hnot, ↓reduceIte, le_rfl])
    (ball_subset_closedBall hz)
  simp only [P_ext, hz, ↓reduceIte] at hcomp
  have hleft : ‖f z‖ ^ p ≤ u z := by
    have hsq : ‖f z‖ ^ 2 ≤ ‖f z‖ ^ 2 + ε ^ 2 := le_add_of_nonneg_right (sq_nonneg ε)
    have h1 : ‖f z‖ ^ p = (‖f z‖ ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_natCast ‖f z‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    rw [h1]
    exact Real.rpow_le_rpow (sq_nonneg _) hsq (by positivity)
  have hright : ∀ ζ ∈ sphere c |R|, u ζ ≤ ‖f ζ‖ ^ p + δ := fun ζ hζ ↦ by
    have hx_mem : ‖f ζ‖ ^ 2 ∈ Icc 0 (M + 1) := ⟨sq_nonneg _, (hM ζ hζ).trans (by linarith)⟩
    have hy_mem : ‖f ζ‖ ^ 2 + ε ^ 2 ∈ Icc 0 (M + 1) :=
      ⟨by positivity, by linarith [hM ζ hζ, hε_le1]⟩
    have hdist : dist (‖f ζ‖ ^ 2 + ε ^ 2) (‖f ζ‖ ^ 2) < η := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (sq_nonneg _)]
      exact hε_ltη
    have hsub := hη_uc _ hy_mem _ hx_mem hdist
    rw [Real.dist_eq] at hsub
    have h1 : ‖f ζ‖ ^ p = (‖f ζ‖ ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_natCast ‖f ζ‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    rw [h1]
    linarith [(le_abs_self _).trans hsub.le]
  have hf_rpow_ci : CircleIntegrable (fun ζ ↦ ‖f ζ‖ ^ p) c R :=
    (((hf.continuousOn.mono hsph).norm).rpow_const fun _ _ ↦ Or.inr hp.le).circleIntegrable'
  have hz' : z ∈ ball c |R| := by rwa [abs_of_pos hR0]
  have hP_mono := TauCeti.planarPoissonIntegral_mono hu_sph.circleIntegrable'
    (hf_rpow_ci.add (continuousOn_const.circleIntegrable')) hz' hright
  have hP_add := TauCeti.planarPoissonIntegral_add hf_rpow_ci
    (g₂ := fun _ ↦ δ) (continuousOn_const.circleIntegrable')
    (Set.disjoint_right.mp sphere_disjoint_ball hz')
  have hP_const := TauCeti.planarPoissonIntegral_const (c := c) (R := R) hz' δ
  have hsum_eq : TauCeti.planarPoissonIntegral ((fun ζ ↦ ‖f ζ‖ ^ p) + fun _ ↦ δ) c R z =
      TauCeti.planarPoissonIntegral (fun ζ ↦ ‖f ζ‖ ^ p) c R z + δ := by
    rw [hP_add, hP_const]
  exact (hleft.trans hcomp).trans (hP_mono.trans_eq hsum_eq)

/-- **Spherical mean-value inequality for `‖f‖ ^ p`** (`0 < p`): if `f` is holomorphic on
`Metric.ball c R'` with `0 < R < R'`, then
`‖f c‖ ^ p ≤ Real.circleAverage (fun ζ ↦ ‖f ζ‖ ^ p) c R`. -/
theorem norm_rpow_le_circleAverage {f : ℂ → ℂ} {c : ℂ} {p R R' : ℝ}
    (hp : 0 < p) (hR0 : 0 < R) (hRR' : R < R') (hf : DifferentiableOn ℂ f (ball c R')) :
    ‖f c‖ ^ p ≤ Real.circleAverage (fun ζ ↦ ‖f ζ‖ ^ p) c R := by
  have h := norm_rpow_le_planarPoissonIntegral hp hR0 hRR' hf (mem_ball_self hR0)
  rw [TauCeti.planarPoissonIntegral_def] at h
  have hcongr : Real.circleAverage (poissonKernel c c • fun ζ ↦ ‖f ζ‖ ^ p) c R =
      Real.circleAverage (fun ζ ↦ ‖f ζ‖ ^ p) c R := by
    refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
    have hpk : poissonKernel c c ζ = 1 := by
      rw [poissonKernel_def, sub_self, norm_zero, zero_pow two_ne_zero, sub_zero, sub_zero]
      have hne : ‖ζ - c‖ ≠ 0 := by
        rw [mem_sphere_iff_norm.mp hζ, abs_ne_zero]
        exact hR0.ne'
      exact div_self (pow_ne_zero 2 hne)
    change poissonKernel c c ζ * ‖f ζ‖ ^ p = ‖f ζ‖ ^ p
    rw [hpk, one_mul]
  rwa [hcongr] at h

/-- **Origin weighted Bergman evaluation bound for all `0 < p` and `-1 < β`**:
`‖f 0‖ ^ p ≤ (β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β`. -/
theorem norm_apply_zero_rpow_le_weightedDiskAreaMeasure {p β : ℝ} (hp : 0 < p) (hβ : -1 < β)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hint : Integrable (fun z ↦ ‖f z‖ ^ p) (weightedDiskAreaMeasure β)) :
    ‖f 0‖ ^ p ≤ (β + 1) * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β := by
  let _ : Fact (-1 < β) := ⟨hβ⟩
  have hβ1 : 0 < β + 1 := by linarith
  have hconst_int : Integrable (fun _ : ℂ ↦ ‖f 0‖ ^ p) (weightedDiskAreaMeasure β) :=
    integrable_const _
  have hint_const : ∫ _z, ‖f 0‖ ^ p ∂weightedDiskAreaMeasure β = (β + 1)⁻¹ * ‖f 0‖ ^ p := by
    rw [integral_const, weightedDiskAreaMeasure_real_univ, one_div, smul_eq_mul]
  have hint_mono : (β + 1)⁻¹ * ‖f 0‖ ^ p ≤ ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure β := by
    rw [← hint_const,
      integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real hconst_int,
      integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real hint]
    refine setIntegral_mono_on (integrableOn_radial_circleAverage_weighted hconst_int)
      (integrableOn_radial_circleAverage_weighted hint) measurableSet_Ioo fun r ⟨hr0, hr1⟩ ↦ ?_
    rw [Real.circleAverage_const]
    exact mul_le_mul_of_nonneg_left (norm_rpow_le_circleAverage hp hr0 hr1 hf)
      (mul_nonneg (by linarith) (Real.rpow_nonneg (by nlinarith) _))
  have hmul := mul_le_mul_of_nonneg_left hint_mono hβ1.le
  rwa [← mul_assoc, mul_inv_cancel₀ hβ1.ne', one_mul] at hmul

end SubharmonicMeanValue

/-! ### 2. Weighted Möbius Transformation -/

section WeightedMoebius

private lemma one_add_conj_mul_mem_slitPlane {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : z ∈ ball (0 : ℂ) 1) : 1 + (starRingEnd ℂ) a * z ∈ slitPlane := by
  refine Or.inl ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hprod : ‖(starRingEnd ℂ) a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg z]
  have hre : -((starRingEnd ℂ) a * z).re ≤ ‖(starRingEnd ℂ) a * z‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  simp only [add_re, one_re]
  linarith

private lemma one_sub_norm_moebius_add_sq {a z : ℂ} (hden : 1 + (starRingEnd ℂ) a * z ≠ 0) :
    1 - ‖(z + a) / (1 + (starRingEnd ℂ) a * z)‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 + (starRingEnd ℂ) a * z‖ ^ 2 := by
  have hden_pos : 0 < ‖1 + (starRingEnd ℂ) a * z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  rw [norm_div, div_pow, one_sub_div hden_pos.ne']
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.one_im,
    Complex.mul_im]
  ring

/-- Weighted Möbius transformation for parameters `(p, β)` and basepoint `a ∈ ℂ`:
`(T_a^{p,β} f)(z) =
  f((z + a)/(1 + conj a * z)) * (1 - |a|^2)^((β + 2)/p) * (1 + conj a * z)^(-2(β + 2)/p)`. -/
def weightedMoebiusTransform (p β : ℝ) (a : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f ((z + a) / (1 + (starRingEnd ℂ) a * z)) *
    (((1 - ‖a‖ ^ 2) ^ ((β + 2) / p) : ℝ) : ℂ) *
    (1 + (starRingEnd ℂ) a * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ)

/-- Definitional expansion of `Complex.weightedMoebiusTransform`. -/
theorem weightedMoebiusTransform_apply (p β : ℝ) (a : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    weightedMoebiusTransform p β a f z =
      f ((z + a) / (1 + (starRingEnd ℂ) a * z)) *
        (((1 - ‖a‖ ^ 2) ^ ((β + 2) / p) : ℝ) : ℂ) *
        (1 + (starRingEnd ℂ) a * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ) := by
  rfl

/-- Evaluation of `Complex.weightedMoebiusTransform` at the origin `z = 0`. -/
@[simp]
theorem weightedMoebiusTransform_apply_zero (p β : ℝ) (a : ℂ) (f : ℂ → ℂ) :
    weightedMoebiusTransform p β a f 0 =
      f a * (((1 - ‖a‖ ^ 2) ^ ((β + 2) / p) : ℝ) : ℂ) := by
  simp [weightedMoebiusTransform_apply]

/-- Holomorphicity of `Complex.weightedMoebiusTransform` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_weightedMoebiusTransform {p β : ℝ} {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (weightedMoebiusTransform p β a f) (ball (0 : ℂ) 1) := by
  have ha_lt : ‖(-a)‖ < 1 := by simpa using mem_ball_zero_iff.mp ha
  have hψ_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (z + a) / (1 + (starRingEnd ℂ) a * z))
      (ball (0 : ℂ) 1) := by
    simpa [sub_neg_eq_add, map_neg, neg_mul] using
      TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hψ_maps : MapsTo (fun z : ℂ ↦ (z + a) / (1 + (starRingEnd ℂ) a * z))
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    simpa [sub_neg_eq_add, map_neg, neg_mul] using
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  intro z hz
  have h1 : DifferentiableWithinAt ℂ
      (fun w ↦ f ((w + a) / (1 + (starRingEnd ℂ) a * w)) *
        (((1 - ‖a‖ ^ 2) ^ ((β + 2) / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) z :=
    (hf.comp hψ_diff hψ_maps z hz).mul (differentiableWithinAt_const _)
  have h2 : DifferentiableAt ℂ
      (fun w ↦ (1 + (starRingEnd ℂ) a * w) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ)) z :=
    ((differentiableAt_const 1).add ((differentiableAt_const _).mul differentiableAt_id)).cpow_const
      (one_add_conj_mul_mem_slitPlane (mem_ball_zero_iff.mp ha) hz)
  exact h1.mul h2.differentiableWithinAt

private lemma weightedMoebiusTransform_norm_rpow_eq {p β r γ : ℝ} (hp : 0 < p)
    (hrel : r * (β + 2) = p * (γ + 2)) {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) (f : ℂ → ℂ) :
    (1 - ‖z‖ ^ 2) ^ γ * ‖weightedMoebiusTransform p β a f z‖ ^ r =
      (1 - ‖(z + a) / (1 + (starRingEnd ℂ) a * z)‖ ^ 2) ^ γ *
        ‖f ((z + a) / (1 + (starRingEnd ℂ) a * z))‖ ^ r *
        ‖deriv (fun w : ℂ ↦ (w + a) / (1 + (starRingEnd ℂ) a * w)) z‖ ^ 2 := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hden : 1 + (starRingEnd ℂ) a * z ≠ 0 :=
    slitPlane_ne_zero (one_add_conj_mul_mem_slitPlane ha_lt hz)
  have hden_pos : 0 < ‖1 + (starRingEnd ℂ) a * z‖ := norm_pos_iff.mpr hden
  have hden_sq : 0 < ‖1 + (starRingEnd ℂ) a * z‖ ^ 2 := sq_pos_of_pos hden_pos
  have hψ_1sq : 1 - ‖(z + a) / (1 + (starRingEnd ℂ) a * z)‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 + (starRingEnd ℂ) a * z‖ ^ 2 :=
    one_sub_norm_moebius_add_sq hden
  have hψ_deriv : ‖deriv (fun w : ℂ ↦ (w + a) / (1 + (starRingEnd ℂ) a * w)) z‖ =
      (1 - ‖a‖ ^ 2) / ‖1 + (starRingEnd ℂ) a * z‖ ^ 2 := by
    have hd := TauCeti.hasDerivAt_unitDiscMoebiusFormula (-a) z (by simpa using hden)
    have hfun : (fun w : ℂ ↦ (w - -a) / (1 - (starRingEnd ℂ) (-a) * w)) =
        fun w : ℂ ↦ (w + a) / (1 + (starRingEnd ℂ) a * w) := by
      ext w; simp [sub_neg_eq_add, map_neg, neg_mul]
    rw [hfun] at hd
    rw [hd.deriv, norm_div, norm_pow]
    have haa : (starRingEnd ℂ) (-a) * (-a) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      simp [Complex.conj_mul']
    have hnum : ‖1 - (starRingEnd ℂ) (-a) * -a‖ = 1 - ‖a‖ ^ 2 := by
      rw [haa, show (1 : ℂ) - ((‖a‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg h1a.le]
    have hden_eq : ‖1 - (starRingEnd ℂ) (-a) * z‖ = ‖1 + (starRingEnd ℂ) a * z‖ := by
      simp [map_neg, neg_mul, sub_neg_eq_add]
    rw [hnum, hden_eq]
  have hr_ratio : r * (β + 2) / p = γ + 2 := by
    rw [hrel, mul_div_cancel_left₀ _ hp.ne']
  have h1w : ‖weightedMoebiusTransform p β a f z‖ ^ r =
      ‖f ((z + a) / (1 + (starRingEnd ℂ) a * z))‖ ^ r * (1 - ‖a‖ ^ 2) ^ (γ + 2) *
        ‖1 + (starRingEnd ℂ) a * z‖ ^ (-(2 * (γ + 2))) := by
    have hcpow : ‖(1 + (starRingEnd ℂ) a * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ)‖ =
        ‖1 + (starRingEnd ℂ) a * z‖ ^ (-(2 * (β + 2) / p)) := by
      rw [Complex.norm_cpow_of_ne_zero hden]; simp
    have h1c : 0 ≤ (1 - ‖a‖ ^ 2) ^ ((β + 2) / p) := Real.rpow_nonneg h1a.le _
    rw [weightedMoebiusTransform_apply, norm_mul, norm_mul, Complex.norm_of_nonneg h1c, hcpow,
      Real.mul_rpow (mul_nonneg (norm_nonneg _) h1c) (Real.rpow_nonneg hden_pos.le _),
      Real.mul_rpow (norm_nonneg _) h1c, ← Real.rpow_mul h1a.le, ← Real.rpow_mul hden_pos.le]
    congr 2
    · congr 1; rw [← hr_ratio]; ring
    · rw [← hr_ratio]; ring
  have hden_split : ‖1 + (starRingEnd ℂ) a * z‖ ^ (-(2 * (γ + 2))) =
      ((‖1 + (starRingEnd ℂ) a * z‖ ^ 2) ^ γ * (‖1 + (starRingEnd ℂ) a * z‖ ^ 2) ^ 2)⁻¹ := by
    have h2 : (‖1 + (starRingEnd ℂ) a * z‖ ^ 2) ^ γ = ‖1 + (starRingEnd ℂ) a * z‖ ^ (2 * γ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hden_pos.le]; norm_num
    have h4 : ((‖1 + (starRingEnd ℂ) a * z‖ ^ 2) ^ 2 : ℝ) =
        ‖1 + (starRingEnd ℂ) a * z‖ ^ (4 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hden_pos.le]; norm_num
    rw [h2, h4, ← Real.rpow_add hden_pos, ← Real.rpow_neg hden_pos.le]
    congr 1; ring
  have ha_split : (1 - ‖a‖ ^ 2) ^ (γ + 2) = (1 - ‖a‖ ^ 2) ^ γ * (1 - ‖a‖ ^ 2) ^ 2 := by
    rw [Real.rpow_add h1a, Real.rpow_two]
  rw [h1w, hψ_1sq, hψ_deriv, Real.div_rpow (mul_nonneg h1a.le h1z.le) hden_sq.le,
    Real.mul_rpow h1a.le h1z.le, div_pow, ha_split, hden_split]
  have hdγ : (‖1 + (starRingEnd ℂ) a * z‖ ^ 2) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hden_sq _).ne'
  have haγ : (1 - ‖a‖ ^ 2) ^ γ ≠ 0 := (Real.rpow_pos_of_pos h1a _).ne'
  field_simp [hdγ, hden_sq.ne', haγ]

/-- **Pointwise weighted-density invariance** of `Complex.weightedMoebiusTransform`:
whenever `r * (β + 2) = p * (γ + 2)`,
`‖T_a^{p,β} f z‖ ^ r * (1 - ‖z‖ ^ 2) ^ (γ + 2) =
  ‖f (ψ_a z)‖ ^ r * (1 - ‖ψ_a z‖ ^ 2) ^ (γ + 2)`. -/
theorem weightedMoebiusTransform_norm_rpow_mul_weight_eq {p β r γ : ℝ} (hp : 0 < p)
    (hrel : r * (β + 2) = p * (γ + 2)) {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) (f : ℂ → ℂ) :
    ‖weightedMoebiusTransform p β a f z‖ ^ r * (1 - ‖z‖ ^ 2) ^ (γ + 2) =
      ‖f ((z + a) / (1 + (starRingEnd ℂ) a * z))‖ ^ r *
        (1 - ‖(z + a) / (1 + (starRingEnd ℂ) a * z)‖ ^ 2) ^ (γ + 2) := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hden : 1 + (starRingEnd ℂ) a * z ≠ 0 :=
    slitPlane_ne_zero (one_add_conj_mul_mem_slitPlane ha_lt hz)
  have hψ_lt : ‖(z + a) / (1 + (starRingEnd ℂ) a * z)‖ < 1 := by
    have hm : (z + a) / (1 + (starRingEnd ℂ) a * z) ∈ ball (0 : ℂ) 1 := by
      simpa [sub_neg_eq_add, map_neg, neg_mul] using
        TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (a := -a)
          (by simpa using ha_lt) hz
    exact mem_ball_zero_iff.mp hm
  have h1ψ : 0 < 1 - ‖(z + a) / (1 + (starRingEnd ℂ) a * z)‖ ^ 2 := by
    nlinarith [norm_nonneg ((z + a) / (1 + (starRingEnd ℂ) a * z))]
  have hψ_deriv : ‖deriv (fun w : ℂ ↦ (w + a) / (1 + (starRingEnd ℂ) a * w)) z‖ =
      (1 - ‖a‖ ^ 2) / ‖1 + (starRingEnd ℂ) a * z‖ ^ 2 := by
    have hd := TauCeti.hasDerivAt_unitDiscMoebiusFormula (-a) z (by simpa using hden)
    have hfun : (fun w : ℂ ↦ (w - -a) / (1 - (starRingEnd ℂ) (-a) * w)) =
        fun w : ℂ ↦ (w + a) / (1 + (starRingEnd ℂ) a * w) := by
      ext w; simp [sub_neg_eq_add, map_neg, neg_mul]
    rw [hfun] at hd
    rw [hd.deriv, norm_div, norm_pow]
    have haa : (starRingEnd ℂ) (-a) * (-a) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      simp [Complex.conj_mul']
    have hnum : ‖1 - (starRingEnd ℂ) (-a) * -a‖ = 1 - ‖a‖ ^ 2 := by
      rw [haa, show (1 : ℂ) - ((‖a‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg h1a.le]
    have hden_eq : ‖1 - (starRingEnd ℂ) (-a) * z‖ = ‖1 + (starRingEnd ℂ) a * z‖ := by
      simp [map_neg, neg_mul, sub_neg_eq_add]
    rw [hnum, hden_eq]
  have hdz : (1 - ‖z‖ ^ 2) * ‖deriv (fun w : ℂ ↦ (w + a) / (1 + (starRingEnd ℂ) a * w)) z‖ =
      1 - ‖(z + a) / (1 + (starRingEnd ℂ) a * z)‖ ^ 2 := by
    rw [hψ_deriv, one_sub_norm_moebius_add_sq hden]
    ring
  have hkey := weightedMoebiusTransform_norm_rpow_eq hp hrel ha hz f
  calc ‖weightedMoebiusTransform p β a f z‖ ^ r * (1 - ‖z‖ ^ 2) ^ (γ + 2)
      = ((1 - ‖z‖ ^ 2) ^ γ * ‖weightedMoebiusTransform p β a f z‖ ^ r) * (1 - ‖z‖ ^ 2) ^ 2 := by
        rw [Real.rpow_add h1z, Real.rpow_two]; ring
    _ = (1 - ‖(z + a) / (1 + (starRingEnd ℂ) a * z)‖ ^ 2) ^ γ *
          ‖f ((z + a) / (1 + (starRingEnd ℂ) a * z))‖ ^ r *
          ((1 - ‖z‖ ^ 2) * ‖deriv (fun w : ℂ ↦ (w + a) / (1 + (starRingEnd ℂ) a * w)) z‖) ^ 2 := by
        rw [hkey]; ring
    _ = ‖f ((z + a) / (1 + (starRingEnd ℂ) a * z))‖ ^ r *
          (1 - ‖(z + a) / (1 + (starRingEnd ℂ) a * z)‖ ^ 2) ^ (γ + 2) := by
        rw [hdz, Real.rpow_add h1ψ, Real.rpow_two]; ring

private lemma weightedMoebius_bijOn {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    BijOn (fun z : ℂ ↦ (z + a) / (1 + (starRingEnd ℂ) a * z))
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have ha_lt : ‖(-a)‖ < 1 := by simpa using mem_ball_zero_iff.mp ha
  have hmaps : MapsTo (fun z : ℂ ↦ (z + a) / (1 + (starRingEnd ℂ) a * z))
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    simpa [sub_neg_eq_add, map_neg, neg_mul] using
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hlinv : LeftInvOn (fun w : ℂ ↦ (w - a) / (1 - (starRingEnd ℂ) a * w))
      (fun z : ℂ ↦ (z + a) / (1 + (starRingEnd ℂ) a * z)) (ball (0 : ℂ) 1) := by
    simpa [sub_neg_eq_add, map_neg, neg_mul, neg_neg] using
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  refine ⟨hmaps, hlinv.injOn, fun w hw ↦ ⟨(w - a) / (1 - (starRingEnd ℂ) a * w), ?_, ?_⟩⟩
  · exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp ha) hw
  · simpa [sub_neg_eq_add, map_neg, neg_mul, neg_neg] using
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one
        (a := a) (mem_ball_zero_iff.mp ha) hw

/-- Invariance of `MemLp _ (ENNReal.ofReal r) (weightedDiskAreaMeasure γ)` under
`Complex.weightedMoebiusTransform p β a` whenever `0 < p`, `0 < r`, `-1 < β`, `-1 < γ`, and
`r * (β + 2) = p * (γ + 2)`. -/
theorem memLp_weightedMoebiusTransform_iff {p β r γ : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hβ : -1 < β) (hγ : -1 < γ) (hrel : r * (β + 2) = p * (γ + 2)) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    MemLp (weightedMoebiusTransform p β a f) (ENNReal.ofReal r) (weightedDiskAreaMeasure γ) ↔
      MemLp f (ENNReal.ofReal r) (weightedDiskAreaMeasure γ) := by
  let _ : Fact (-1 < β) := ⟨hβ⟩
  let _ : Fact (-1 < γ) := ⟨hγ⟩
  let ψ : ℂ → ℂ := fun z ↦ (z + a) / (1 + (starRingEnd ℂ) a * z)
  have ha_lt : ‖(-a)‖ < 1 := by simpa using mem_ball_zero_iff.mp ha
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) := by
    simpa [ψ, sub_neg_eq_add, map_neg, neg_mul] using
      TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hψ_bij := weightedMoebius_bijOn ha
  have hψ_at : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ ψ z :=
    fun z hz ↦ hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hr_toReal : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr.le
  have htf_diff := differentiableOn_weightedMoebiusTransform (p := p) (β := β) ha hf
  have h_iff_int : ∀ {g : ℂ → ℂ}, DifferentiableOn ℂ g (ball (0 : ℂ) 1) →
      (MemLp g (ENNReal.ofReal r) (weightedDiskAreaMeasure γ) ↔
        Integrable (fun z ↦ ‖g z‖ ^ r) (weightedDiskAreaMeasure γ)) := fun {g} hg ↦ by
    have hm : AEStronglyMeasurable g (weightedDiskAreaMeasure γ) :=
      aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn hg.continuousOn
    refine ⟨fun h ↦ by
        simpa [hr_toReal] using h.integrable_norm_rpow hr_ne ENNReal.ofReal_ne_top, ?_⟩
    intro h
    have h1 : eLpNorm (fun z ↦ ‖g z‖ ^ r) 1 (weightedDiskAreaMeasure γ) < ⊤ :=
      (memLp_one_iff_integrable.mpr h).eLpNorm_lt_top
    have he := eLpNorm_norm_rpow g hm hr (p := 1) (μ := weightedDiskAreaMeasure γ)
    rw [one_mul] at he
    rw [he] at h1
    change eLpNorm g (ENNReal.ofReal r) (weightedDiskAreaMeasure γ) < ∞
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hr] at h1
    exact lt_irrefl ⊤ h1
  rw [h_iff_int htf_diff, h_iff_int hf,
    integrable_weightedDiskAreaMeasure_iff, integrable_weightedDiskAreaMeasure_iff]
  have hsmul_tf :
      Integrable (fun z ↦ ((1 - ‖z‖ ^ 2) ^ γ) • ‖weightedMoebiusTransform p β a f z‖ ^ r)
        diskAreaMeasure ↔
      Integrable (fun z ↦ ((1 - ‖ψ z‖ ^ 2) ^ γ * ‖f (ψ z)‖ ^ r) * ‖deriv ψ z‖ ^ 2)
        diskAreaMeasure := by
    refine integrable_congr (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    dsimp only
    rw [smul_eq_mul, weightedMoebiusTransform_norm_rpow_eq hp hrel ha hz f]
  have hsmul_f :
      Integrable (fun u ↦ ((1 - ‖u‖ ^ 2) ^ γ) • ‖f u‖ ^ r) diskAreaMeasure ↔
      Integrable (fun u ↦ (1 - ‖u‖ ^ 2) ^ γ * ‖f u‖ ^ r) diskAreaMeasure :=
    integrable_congr (Eventually.of_forall fun _ ↦ smul_eq_mul _ _)
  rw [hsmul_tf, hsmul_f, integrable_diskAreaMeasure_iff, integrable_diskAreaMeasure_iff]
  constructor
  · intro hint
    have hint_im := (TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
      hψ_at isOpen_ball.measurableSet hψ_bij.injOn
      (fun u ↦ (1 - ‖u‖ ^ 2) ^ γ * ‖f u‖ ^ r)).mpr
      (hint.congr (Eventually.of_forall fun z ↦ by dsimp only; rw [smul_eq_mul, mul_comm]))
    rwa [hψ_bij.image_eq] at hint_im
  · intro hint
    have hint' := hint
    rw [← hψ_bij.image_eq] at hint'
    have h2 := (TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
      hψ_at isOpen_ball.measurableSet hψ_bij.injOn
      (fun u ↦ (1 - ‖u‖ ^ 2) ^ γ * ‖f u‖ ^ r)).mp hint'
    exact h2.congr (Eventually.of_forall fun z ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

/-- Integral preservation of `Complex.weightedMoebiusTransform p β a` with respect to
`Complex.weightedDiskAreaMeasure γ` whenever `0 < p` and `r * (β + 2) = p * (γ + 2)`. -/
theorem integral_norm_rpow_weightedMoebiusTransform {p β r γ : ℝ} (hp : 0 < p)
    (hrel : r * (β + 2) = p * (γ + 2)) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (f : ℂ → ℂ) :
    ∫ z, ‖weightedMoebiusTransform p β a f z‖ ^ r ∂weightedDiskAreaMeasure γ =
      ∫ z, ‖f z‖ ^ r ∂weightedDiskAreaMeasure γ := by
  let ψ : ℂ → ℂ := fun z ↦ (z + a) / (1 + (starRingEnd ℂ) a * z)
  have ha_lt : ‖(-a)‖ < 1 := by simpa using mem_ball_zero_iff.mp ha
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) := by
    simpa [ψ, sub_neg_eq_add, map_neg, neg_mul] using
      TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hψ_bij := weightedMoebius_bijOn ha
  have hψ_at : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ ψ z :=
    fun z hz ↦ hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  rw [integral_weightedDiskAreaMeasure_eq, integral_weightedDiskAreaMeasure_eq]
  have hcongr :
      ∫ z, ((1 - ‖z‖ ^ 2) ^ γ) • ‖weightedMoebiusTransform p β a f z‖ ^ r ∂diskAreaMeasure =
        ∫ z, ((1 - ‖ψ z‖ ^ 2) ^ γ * ‖f (ψ z)‖ ^ r) * ‖deriv ψ z‖ ^ 2 ∂diskAreaMeasure :=
    integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
      dsimp only
      rw [smul_eq_mul, weightedMoebiusTransform_norm_rpow_eq hp hrel ha hz f])
  rw [hcongr, integral_diskAreaMeasure_eq, integral_diskAreaMeasure_eq]
  have himg := TauCeti.integral_image_eq_integral_norm_deriv_sq_smul hψ_at isOpen_ball.measurableSet
    hψ_bij.injOn (fun u ↦ (1 - ‖u‖ ^ 2) ^ γ * ‖f u‖ ^ r)
  rw [hψ_bij.image_eq] at himg
  congr 1
  have hswap :
      ∫ z in ball (0 : ℂ) 1, (1 - ‖ψ z‖ ^ 2) ^ γ * ‖f (ψ z)‖ ^ r * ‖deriv ψ z‖ ^ 2 =
        ∫ z in ball (0 : ℂ) 1, ‖deriv ψ z‖ ^ 2 • ((1 - ‖ψ z‖ ^ 2) ^ γ * ‖f (ψ z)‖ ^ r) :=
    setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ by rw [smul_eq_mul, mul_comm]
  rw [hswap, ← himg]
  exact setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ by rw [smul_eq_mul]

private lemma cpow_ofReal_div_of_re_pos {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : 0 < w.re) (s : ℂ) :
    ((r : ℂ) / w) ^ s = (r : ℂ) ^ s * w ^ (-s) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hw_ne : w ≠ 0 := by intro h; rw [h, zero_re] at hw; exact lt_irrefl 0 hw
  have hdiv_ne : (r : ℂ) / w ≠ 0 := div_ne_zero hr_ne hw_ne
  rw [Complex.cpow_def_of_ne_zero hdiv_ne, Complex.cpow_def_of_ne_zero hr_ne,
    Complex.cpow_def_of_ne_zero hw_ne, ← Complex.exp_add]
  congr 1
  have hw_inv_re : 0 < (w⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hw (Complex.normSq_pos.mpr hw_ne)
  have harg_sum : (r : ℂ).arg + (w⁻¹).arg ∈ Set.Ioc (-π) π := by
    have h0 : (r : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hr.le
    have hlt : |(w⁻¹).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_inv_re)
    rw [h0, zero_add]
    exact ⟨by linarith [abs_lt.mp hlt, Real.pi_pos], by linarith [abs_lt.mp hlt, Real.pi_pos]⟩
  have hw_arg_ne : w.arg ≠ π := by
    have hlt : |w.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
    linarith [abs_lt.mp hlt, Real.pi_pos]
  have hlog : Complex.log ((r : ℂ) / w) = Complex.log (r : ℂ) - Complex.log w := by
    rw [div_eq_mul_inv, Complex.log_mul hr_ne (inv_ne_zero hw_ne) harg_sum,
      Complex.log_inv w hw_arg_ne, sub_eq_add_neg]
  rw [hlog]
  ring

/-- **Reproducing-kernel inversion**: if `weightedMoebiusTransform p β a f` takes a constant value
`c₀` everywhere on `Metric.ball (0 : ℂ) 1`, then `f z = c * (1 - conj a * z) ^ (-2(β + 2)/p)` for
all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem exists_kernel_of_weightedMoebiusTransform_eq_const {p β : ℝ} {a c₀ : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) {f : ℂ → ℂ}
    (hconst : ∀ w ∈ ball (0 : ℂ) 1, weightedMoebiusTransform p β a f w = c₀) :
    ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1,
      f z = c * (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ) := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  let c : ℂ := c₀ *
    (((1 - ‖a‖ ^ 2) ^ (-((β + 2) / p)) : ℝ) : ℂ) *
    ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ ((2 * (β + 2) / p : ℝ) : ℂ)
  refine ⟨c, fun z hz ↦ ?_⟩
  let w : ℂ := (z - a) / (1 - (starRingEnd ℂ) a * z)
  have hw_mem : w ∈ ball (0 : ℂ) 1 :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt hz
  have hinv : (w + a) / (1 + (starRingEnd ℂ) a * w) = z := by
    simpa [w, sub_neg_eq_add, map_neg, neg_mul, neg_neg] using
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := a) ha_lt hz
  have hden_z_re : 0 < (1 - (starRingEnd ℂ) a * z).re := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hprod : ‖(starRingEnd ℂ) a * z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg a, norm_nonneg z]
    have hre := Complex.re_le_norm ((starRingEnd ℂ) a * z)
    simp only [sub_re, one_re]; linarith
  have hden_z_ne : 1 - (starRingEnd ℂ) a * z ≠ 0 := by
    intro h; rw [h, zero_re] at hden_z_re; exact lt_irrefl 0 hden_z_re
  have hden_w_eq :
      1 + (starRingEnd ℂ) a * w = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - (starRingEnd ℂ) a * z) := by
    dsimp only [w]
    have haa : (starRingEnd ℂ) a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by simp [Complex.conj_mul']
    rw [eq_div_iff hden_z_ne]
    calc (1 + (starRingEnd ℂ) a * ((z - a) / (1 - (starRingEnd ℂ) a * z))) *
          (1 - (starRingEnd ℂ) a * z)
        = (1 - (starRingEnd ℂ) a * z) + (starRingEnd ℂ) a * (z - a) := by
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden_z_ne, one_mul]
      _ = 1 - (starRingEnd ℂ) a * a := by ring
      _ = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by rw [haa]; push_cast; ring
  have hc_w := hconst w hw_mem
  rw [weightedMoebiusTransform_apply, hinv] at hc_w
  have hcpow_pos : ((((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - (starRingEnd ℂ) a * z)) ^
      ((-(2 * (β + 2) / p) : ℝ) : ℂ)) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ) *
        (1 - (starRingEnd ℂ) a * z) ^ ((2 * (β + 2) / p : ℝ) : ℂ) := by
    simpa [Complex.ofReal_neg] using
      cpow_ofReal_div_of_re_pos h1a hden_z_re ((-(2 * (β + 2) / p) : ℝ) : ℂ)
  rw [hden_w_eq, hcpow_pos] at hc_w
  have hpow1 : (((1 - ‖a‖ ^ 2) ^ ((β + 2) / p) : ℝ) : ℂ) *
      (((1 - ‖a‖ ^ 2) ^ (-((β + 2) / p)) : ℝ) : ℂ) = 1 := by
    norm_cast
    rw [← Real.rpow_add h1a, add_neg_cancel, Real.rpow_zero]
  have hpow2 : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ) *
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ ((2 * (β + 2) / p : ℝ) : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr h1a.ne')]
    simp
  have hpow3 : (1 - (starRingEnd ℂ) a * z) ^ ((2 * (β + 2) / p : ℝ) : ℂ) *
      (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ hden_z_ne]
    simp
  calc f z
      = f z * ((((1 - ‖a‖ ^ 2) ^ ((β + 2) / p) : ℝ) : ℂ) *
          (((1 - ‖a‖ ^ 2) ^ (-((β + 2) / p)) : ℝ) : ℂ)) *
        ((((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ) *
          ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ ((2 * (β + 2) / p : ℝ) : ℂ)) *
        ((1 - (starRingEnd ℂ) a * z) ^ ((2 * (β + 2) / p : ℝ) : ℂ) *
          (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ))) := by
        rw [hpow1, hpow2, hpow3, mul_one, mul_one, mul_one]
    _ = (f z * (((1 - ‖a‖ ^ 2) ^ ((β + 2) / p) : ℝ) : ℂ) *
          (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ) *
            (1 - (starRingEnd ℂ) a * z) ^ ((2 * (β + 2) / p : ℝ) : ℂ))) *
        (((1 - ‖a‖ ^ 2) ^ (-((β + 2) / p)) : ℝ) : ℂ) *
        ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ ((2 * (β + 2) / p : ℝ) : ℂ) *
        (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ) := by ring
    _ = c * (1 - (starRingEnd ℂ) a * z) ^ ((-(2 * (β + 2) / p) : ℝ) : ℂ) := by
        dsimp only [c]
        rw [← hc_w]

end WeightedMoebius

/-! ### 3. Boundary Decay and Global Maximum -/

section BoundaryDecay

private lemma setIntegral_ball_half_eq_integral_circleAverage {β : ℝ} (hβ : -1 < β)
    {g : ℂ → ℝ} (hg : Integrable g (weightedDiskAreaMeasure β)) :
    ∫ z in ball (0 : ℂ) (1 / 2), g z ∂weightedDiskAreaMeasure β =
      ∫ r in Ioo (0 : ℝ) (1 / 2), 2 * r * (1 - r ^ 2) ^ β * Real.circleAverage g 0 r := by
  let _ : Fact (-1 < β) := ⟨hβ⟩
  rw [← integral_indicator isOpen_ball.measurableSet, integral_weightedDiskAreaMeasure_eq]
  have hcongr :
      ∫ z, ((1 - ‖z‖ ^ 2) ^ β) • (ball (0 : ℂ) (1 / 2)).indicator g z ∂diskAreaMeasure =
        ∫ z in ball (0 : ℂ) (1 / 2), (1 - ‖z‖ ^ 2) ^ β * g z ∂diskAreaMeasure := by
    rw [← integral_indicator isOpen_ball.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ ball (0 : ℂ) (1 / 2)
    · rw [indicator_of_mem hz, indicator_of_mem hz, smul_eq_mul]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, smul_zero]
  rw [hcongr]
  have hint_prod : Integrable (fun z ↦ (1 - ‖z‖ ^ 2) ^ β * g z) diskAreaMeasure := by
    simpa [smul_eq_mul] using integrable_weightedDiskAreaMeasure_iff.mp hg
  have hint_ball :
      IntegrableOn (fun z ↦ (1 - ‖z‖ ^ 2) ^ β * g z) (ball (0 : ℂ) (1 / 2)) volume :=
    (integrable_diskAreaMeasure_iff.mp hint_prod).mono_set (ball_subset_ball (by norm_num))
  rw [setIntegral_diskAreaMeasure_eq isOpen_ball.measurableSet,
    inter_eq_left.mpr (ball_subset_ball (by norm_num)), smul_eq_mul,
    Complex.setIntegral_ball_eq_integral_circleAverage hint_ball, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r ⟨hr0, _⟩ ↦ ?_
  have havg : Real.circleAverage (fun z ↦ (1 - ‖z‖ ^ 2) ^ β * g z) 0 r =
      (1 - r ^ 2) ^ β * Real.circleAverage g 0 r := by
    rw [← smul_eq_mul, ← Real.circleAverage_smul]
    refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
    have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hw
    simp [hwn, smul_eq_mul]
  rw [havg, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

private lemma norm_apply_zero_rpow_mul_le_ball_half {p β : ℝ} (hp : 0 < p) (hβ : -1 < β)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hint : Integrable (fun z ↦ ‖g z‖ ^ p) (weightedDiskAreaMeasure β)) :
    (1 - (1 - (1 / 2 : ℝ) ^ 2) ^ (β + 1)) * ‖g 0‖ ^ p ≤
      (β + 1) * ∫ z in ball (0 : ℂ) (1 / 2), ‖g z‖ ^ p ∂weightedDiskAreaMeasure β := by
  let _ : Fact (-1 < β) := ⟨hβ⟩
  have hβ1 : 0 < β + 1 := by linarith
  have hlhs_eq :
      ∫ r in Ioo (0 : ℝ) (1 / 2), 2 * r * (1 - r ^ 2) ^ β * ‖g 0‖ ^ p =
        (1 - (1 - (1 / 2 : ℝ) ^ 2) ^ (β + 1)) / (β + 1) * ‖g 0‖ ^ p := by
    rw [integral_mul_const, setIntegral_Ioo_two_mul_r_mul_one_sub_sq_rpow hβ (by norm_num)
      (by norm_num)]
  have hint_g : IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ β *
      Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r) (Ioo (0 : ℝ) (1 / 2)) volume :=
    (integrableOn_radial_circleAverage_weighted hint).mono_set (Ioo_subset_Ioo_right (by norm_num))
  have hint_c : IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ β * ‖g 0‖ ^ p)
      (Ioo (0 : ℝ) (1 / 2)) volume := by
    have hc : IntegrableOn (fun r : ℝ ↦
        2 * r * (1 - r ^ 2) ^ β * Real.circleAverage (fun _ : ℂ ↦ ‖g 0‖ ^ p) 0 r)
        (Ioo (0 : ℝ) (1 / 2)) volume :=
      (integrableOn_radial_circleAverage_weighted
        (integrable_const (‖g 0‖ ^ p) :
          Integrable (fun _ : ℂ ↦ ‖g 0‖ ^ p) (weightedDiskAreaMeasure β))).mono_set
        (Ioo_subset_Ioo_right (by norm_num : (1 / 2 : ℝ) ≤ 1))
    simpa [Real.circleAverage_const] using hc
  have hmono : (1 - (1 - (1 / 2 : ℝ) ^ 2) ^ (β + 1)) / (β + 1) * ‖g 0‖ ^ p ≤
      ∫ z in ball (0 : ℂ) (1 / 2), ‖g z‖ ^ p ∂weightedDiskAreaMeasure β := by
    rw [← hlhs_eq, setIntegral_ball_half_eq_integral_circleAverage hβ hint]
    refine setIntegral_mono_on hint_c hint_g measurableSet_Ioo fun r ⟨hr0, hr_half⟩ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (norm_rpow_le_circleAverage hp hr0 (hr_half.trans (by norm_num)) hg)
      (mul_nonneg (by linarith) (Real.rpow_nonneg (by nlinarith) _))
  have hmul := mul_le_mul_of_nonneg_left hmono hβ1.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hβ1.ne'] at hmul

/-- **Uniform boundary decay** for $f \in A_\beta^p(\mathbb{D})$ ($0 < p$, $\beta > -1$):
for every $\varepsilon > 0$ there exists $r \in (0, 1)$ such that
`‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2) < ε` whenever `z ∈ ball (0 : ℂ) 1` and `r ≤ ‖z‖`. -/
theorem norm_rpow_mul_weight_tendsto_zero {p β : ℝ} (hp : 0 < p) (hβ : -1 < β)
    {f : ℂ → ℂ} (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_lp : MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure β)) :
    ∀ ε : ℝ, 0 < ε → ∃ r ∈ Ioo (0 : ℝ) 1,
      ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2) < ε := by
  let _ : Fact (-1 < β) := ⟨hβ⟩
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hint_f : Integrable (fun z ↦ ‖f z‖ ^ p) (weightedDiskAreaMeasure β) := by
    simpa [ENNReal.toReal_ofReal hp.le] using hf_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
  let c₀ : ℝ := 1 - (1 - (1 / 2 : ℝ) ^ 2) ^ (β + 1)
  have hc₀ : 0 < c₀ := by
    dsimp only [c₀]
    rw [sub_pos]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hβ1 : 0 < β + 1 := by linarith
  intro ε hε
  let seq : ℕ → ℂ → ℝ := fun n u ↦
    ((ball (0 : ℂ) 1 \ ball (0 : ℂ) (1 - 1 / ((n : ℝ) + 2))).indicator
      fun u ↦ ‖f u‖ ^ p) u
  have hseq_meas : ∀ n : ℕ, AEStronglyMeasurable (seq n) (weightedDiskAreaMeasure β) := fun n ↦
    hint_f.aestronglyMeasurable.indicator
      (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
  have hseq_bound : ∀ n : ℕ, ∀ᵐ u ∂weightedDiskAreaMeasure β, ‖seq n u‖ ≤ ‖f u‖ ^ p :=
    fun n ↦ Eventually.of_forall fun u ↦ by
      dsimp only [seq]
      by_cases hu : u ∈ ball (0 : ℂ) 1 \ ball (0 : ℂ) (1 - 1 / ((n : ℝ) + 2))
      · rw [indicator_of_mem hu, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      · rw [indicator_of_notMem hu, norm_zero]
        exact Real.rpow_nonneg (norm_nonneg _) _
  have hseq_lim : ∀ᵐ u ∂weightedDiskAreaMeasure β, Tendsto (fun n ↦ seq n u) atTop (𝓝 0) := by
    filter_upwards [ae_norm_lt_one_weightedDiskAreaMeasure β] with u hu1
    have h0 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
      have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hdiv
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp h0).1 ‖u‖ hu1)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hum : u ∈ ball (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) := mem_ball_zero_iff.mpr (hN n hn)
    have hnot : u ∉ ball (0 : ℂ) 1 \ ball (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) := fun h ↦ h.2 hum
    exact indicator_of_notMem hnot _
  have htend : Tendsto (fun n ↦ ∫ u, seq n u ∂weightedDiskAreaMeasure β) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun u ↦ ‖f u‖ ^ p) hseq_meas hint_f
      hseq_bound hseq_lim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp htend).2 (c₀ * ε / (β + 1)) (by positivity))
  let R : ℝ := 1 - 1 / ((N : ℝ) + 2)
  have hR_lt1 : R < 1 := by
    have : 0 < (1 : ℝ) / ((N : ℝ) + 2) := by positivity
    linarith
  have hR_pos : 0 < R := by
    have : (1 : ℝ) / ((N : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  let r : ℝ := Real.sqrt (max (1 / 2) (1 - (1 - R ^ 2) / 4))
  have hr_sq_pos : 0 < max (1 / 2 : ℝ) (1 - (1 - R ^ 2) / 4) := lt_max_of_lt_left (by norm_num)
  have hr_sq_lt1 : max (1 / 2 : ℝ) (1 - (1 - R ^ 2) / 4) < 1 := by
    refine max_lt (by norm_num) ?_
    have : 0 < 1 - R ^ 2 := by nlinarith
    linarith
  have hr_mem : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hr_sq_pos, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hr_sq_lt1)⟩
  refine ⟨r, hr_mem, fun z hz hrz ↦ ?_⟩
  let g : ℂ → ℂ := weightedMoebiusTransform p β z f
  have hg_holo : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    differentiableOn_weightedMoebiusTransform hz hf_holo
  have hg_mem : MemLp g (ENNReal.ofReal p) (weightedDiskAreaMeasure β) :=
    (memLp_weightedMoebiusTransform_iff hp hp hβ hβ rfl hz hf_holo).mpr hf_lp
  have hg_int : Integrable (fun w ↦ ‖g w‖ ^ p) (weightedDiskAreaMeasure β) := by
    simpa [ENNReal.toReal_ofReal hp.le] using
      hg_mem.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
  have h0_bound := norm_apply_zero_rpow_mul_le_ball_half hp hβ hg_holo hg_int
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hg0_eq : ‖g 0‖ ^ p = ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2) := by
    dsimp only [g]
    rw [weightedMoebiusTransform_apply_zero, norm_mul,
      Complex.norm_of_nonneg (Real.rpow_nonneg h1z.le _),
      Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg h1z.le _), ← Real.rpow_mul h1z.le,
      div_mul_cancel₀ (β + 2) hp.ne']
  rw [hg0_eq] at h0_bound
  let ψ : ℂ → ℂ := fun w ↦ (w + z) / (1 + (starRingEnd ℂ) z * w)
  have hψ_bij := weightedMoebius_bijOn hz
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) := by
    simpa [ψ, sub_neg_eq_add, map_neg, neg_mul] using
      TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -z)
        (by simpa using hz_lt)
  have hψ_at : ∀ w ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ ψ w :=
    fun w hw ↦ hψ_diff.differentiableAt (isOpen_ball.mem_nhds hw)
  have hz_sq_ge : 1 - (1 - R ^ 2) / 4 ≤ ‖z‖ ^ 2 := by
    have h1 : r ^ 2 ≤ ‖z‖ ^ 2 := sq_le_sq₀ hr_mem.1.le (norm_nonneg z) |>.mpr hrz
    have h2 : r ^ 2 = max (1 / 2) (1 - (1 - R ^ 2) / 4) := Real.sq_sqrt hr_sq_pos.le
    exact (le_max_right _ _).trans (h2 ▸ h1)
  have hmaps_annulus : ∀ w ∈ ball (0 : ℂ) (1 / 2), ψ w ∈ ball (0 : ℂ) 1 \ ball (0 : ℂ) R := by
    intro w hw
    have hw_half : ‖w‖ < 1 / 2 := mem_ball_zero_iff.mp hw
    have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hw
    refine ⟨hψ_bij.1 hw1, ?_⟩
    rw [mem_ball_zero_iff, not_lt]
    have hden : 1 + (starRingEnd ℂ) z * w ≠ 0 :=
      slitPlane_ne_zero (one_add_conj_mul_mem_slitPlane hz_lt hw1)
    have hden_ge : 1 / 2 ≤ ‖1 + (starRingEnd ℂ) z * w‖ := by
      have h1 : ‖(1 : ℂ)‖ - ‖(starRingEnd ℂ) z * w‖ ≤ ‖1 + (starRingEnd ℂ) z * w‖ := by
        simpa [sub_eq_add_neg] using norm_sub_norm_le (1 : ℂ) (-((starRingEnd ℂ) z * w))
      have h2 : ‖(starRingEnd ℂ) z * w‖ < 1 / 2 := by
        rw [norm_mul, Complex.norm_conj]
        nlinarith [norm_nonneg z, norm_nonneg w]
      simp only [norm_one] at h1
      linarith
    have h1ψ : 1 - ‖ψ w‖ ^ 2 ≤ 4 * (1 - ‖z‖ ^ 2) := by
      dsimp only [ψ]
      rw [one_sub_norm_moebius_add_sq hden, div_le_iff₀ (sq_pos_of_pos (by linarith))]
      have hw_sq_le : 1 - ‖w‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖w‖]
      have hden_sq_ge : 1 / 4 ≤ ‖1 + (starRingEnd ℂ) z * w‖ ^ 2 := by nlinarith
      nlinarith
    have hψ_sq_ge : R ^ 2 ≤ ‖ψ w‖ ^ 2 := by linarith
    exact (sq_le_sq₀ hR_pos.le (norm_nonneg _)).mp hψ_sq_ge
  let A : Set ℂ := ball (0 : ℂ) (1 / 2)
  let B : Set ℂ := ball (0 : ℂ) 1 \ ball (0 : ℂ) R
  have hleft_eq :
      ∫ w in A, ‖g w‖ ^ p ∂weightedDiskAreaMeasure β =
        π⁻¹ * ∫ w in ball (0 : ℂ) 1,
          A.indicator (fun w ↦ (1 - ‖w‖ ^ 2) ^ β * ‖g w‖ ^ p) w := by
    rw [← integral_indicator isOpen_ball.measurableSet, integral_weightedDiskAreaMeasure_eq,
      integral_diskAreaMeasure_eq, smul_eq_mul]
    congr 1
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun w hw ↦ ?_
    by_cases hwA : w ∈ A
    · rw [indicator_of_mem hwA, indicator_of_mem hwA, smul_eq_mul]
    · rw [indicator_of_notMem hwA, indicator_of_notMem hwA, smul_zero]
  have hright_eq :
      ∫ u, seq N u ∂weightedDiskAreaMeasure β =
        π⁻¹ * ∫ u in ball (0 : ℂ) 1,
          B.indicator (fun u ↦ (1 - ‖u‖ ^ 2) ^ β * ‖f u‖ ^ p) u := by
    rw [integral_weightedDiskAreaMeasure_eq, integral_diskAreaMeasure_eq, smul_eq_mul]
    congr 1
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun u hu ↦ ?_
    dsimp only [seq, B, R]
    rw [one_div]
    by_cases huB : u ∈ ball (0 : ℂ) 1 \ ball (0 : ℂ) (1 - ((N : ℝ) + 2)⁻¹)
    · rw [indicator_of_mem huB, indicator_of_mem huB, smul_eq_mul]
    · rw [indicator_of_notMem huB, indicator_of_notMem huB, smul_zero]
  have hint_seq_rhs :
      IntegrableOn (B.indicator fun u ↦ (1 - ‖u‖ ^ 2) ^ β * ‖f u‖ ^ p) (ball (0 : ℂ) 1) volume := by
    have hi := ((integrable_weightedDiskAreaMeasure_iff.mp hint_f).congr
      (Eventually.of_forall fun _ ↦ smul_eq_mul _ _))
    exact (integrable_diskAreaMeasure_iff.mp hi).indicator
      (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
  have hint_g_ball :
      IntegrableOn (A.indicator fun w ↦ (1 - ‖w‖ ^ 2) ^ β * ‖g w‖ ^ p) (ball (0 : ℂ) 1) volume := by
    have hi := ((integrable_weightedDiskAreaMeasure_iff.mp hg_int).congr
      (Eventually.of_forall fun _ ↦ smul_eq_mul _ _))
    exact (integrable_diskAreaMeasure_iff.mp hi).indicator isOpen_ball.measurableSet
  have hint_B_img :
      IntegrableOn (fun w ↦ B.indicator (fun u ↦ (1 - ‖u‖ ^ 2) ^ β * ‖f u‖ ^ p) (ψ w) *
        ‖deriv ψ w‖ ^ 2) (ball (0 : ℂ) 1) volume := by
    have hi := (TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul hψ_at
      isOpen_ball.measurableSet hψ_bij.injOn
      (B.indicator fun u ↦ (1 - ‖u‖ ^ 2) ^ β * ‖f u‖ ^ p)).mp
      (hψ_bij.image_eq.symm ▸ hint_seq_rhs)
    exact hi.congr (Eventually.of_forall fun w ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  have hle_pt : ∀ w ∈ ball (0 : ℂ) 1,
      A.indicator (fun w ↦ (1 - ‖w‖ ^ 2) ^ β * ‖g w‖ ^ p) w ≤
        B.indicator (fun u ↦ (1 - ‖u‖ ^ 2) ^ β * ‖f u‖ ^ p) (ψ w) * ‖deriv ψ w‖ ^ 2 := by
    intro w hw
    by_cases hwA : w ∈ A
    · rw [indicator_of_mem hwA, indicator_of_mem (hmaps_annulus w hwA)]
      exact (weightedMoebiusTransform_norm_rpow_eq hp rfl hz hw f).le
    · rw [indicator_of_notMem hwA]
      refine mul_nonneg (indicator_nonneg (fun u hu ↦ mul_nonneg (Real.rpow_nonneg ?_ _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (ψ w)) (sq_nonneg _)
      have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu.1
      nlinarith [norm_nonneg u]
  have hset_le :
      ∫ w in A, ‖g w‖ ^ p ∂weightedDiskAreaMeasure β ≤
        ∫ u, seq N u ∂weightedDiskAreaMeasure β := by
    rw [hleft_eq, hright_eq]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr Real.pi_pos).le
    have h1 := setIntegral_mono_on hint_g_ball hint_B_img isOpen_ball.measurableSet hle_pt
    have h2 := TauCeti.integral_image_eq_integral_norm_deriv_sq_smul hψ_at isOpen_ball.measurableSet
      hψ_bij.injOn (B.indicator fun u ↦ (1 - ‖u‖ ^ 2) ^ β * ‖f u‖ ^ p)
    rw [hψ_bij.image_eq] at h2
    have hswap :
        ∫ w in ball (0 : ℂ) 1, B.indicator (fun u ↦ (1 - ‖u‖ ^ 2) ^ β * ‖f u‖ ^ p) (ψ w) *
          ‖deriv ψ w‖ ^ 2 =
          ∫ w in ball (0 : ℂ) 1, ‖deriv ψ w‖ ^ 2 •
            B.indicator (fun u ↦ (1 - ‖u‖ ^ 2) ^ β * ‖f u‖ ^ p) (ψ w) :=
      setIntegral_congr_fun isOpen_ball.measurableSet fun w _ ↦ by rw [smul_eq_mul, mul_comm]
    exact h1.trans_eq (hswap.trans h2.symm)
  have hseq_lt : ∫ u, seq N u ∂weightedDiskAreaMeasure β < c₀ * ε / (β + 1) :=
    hN N le_rfl
  have hfin_lt : c₀ * (‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)) < c₀ * ε := by
    calc c₀ * (‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2))
        ≤ (β + 1) * ∫ w in A, ‖g w‖ ^ p ∂weightedDiskAreaMeasure β := h0_bound
      _ ≤ (β + 1) * ∫ u, seq N u ∂weightedDiskAreaMeasure β :=
          mul_le_mul_of_nonneg_left hset_le hβ1.le
      _ < (β + 1) * (c₀ * ε / (β + 1)) := mul_lt_mul_of_pos_left hseq_lt hβ1
      _ = c₀ * ε := mul_div_cancel₀ _ hβ1.ne'
  exact lt_of_mul_lt_mul_left hfin_lt hc₀.le

/-- Compactness of positive superlevel sets
`{z ∈ ball 0 1 | δ ≤ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)}` for `f ∈ A_β^p(𝔻)`
(`0 < p`, `-1 < β`, `0 < δ`). -/
theorem isCompact_superlevel_norm_rpow_mul_weight {p β δ : ℝ} (hp : 0 < p) (hβ : -1 < β)
    (hδ : 0 < δ) {f : ℂ → ℂ} (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_lp : MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure β)) :
    IsCompact {z ∈ ball (0 : ℂ) 1 | δ ≤ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)} := by
  obtain ⟨r, ⟨_, hr1⟩, hr_dec⟩ := norm_rpow_mul_weight_tendsto_zero hp hβ hf_holo hf_lp δ hδ
  have heq : {z ∈ ball (0 : ℂ) 1 | δ ≤ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)} =
      {z ∈ closedBall (0 : ℂ) r | δ ≤ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)} := by
    ext z
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hzB, hzd⟩
      refine ⟨?_, hzd⟩
      by_contra hnr
      rw [mem_closedBall_zero_iff, not_le] at hnr
      exact (hr_dec z hzB hnr.le).not_ge hzd
    · rintro ⟨hzR, hzd⟩
      exact ⟨closedBall_subset_ball hr1 hzR, hzd⟩
  rw [heq]
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2))
      (closedBall (0 : ℂ) r) :=
    ((hf_holo.continuousOn.mono (closedBall_subset_ball hr1)).norm.rpow_const
      fun _ _ ↦ Or.inr hp.le).mul
      ((continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const
        fun z hz ↦ Or.inl (show 0 < 1 - ‖z‖ ^ 2 by
          have : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
          nlinarith [norm_nonneg z]).ne')
  exact (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici)
    fun _ hz ↦ hz.1

/-- **Existence of global maximizer** of `z ↦ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)` on
`Metric.ball (0 : ℂ) 1` for every `f ∈ A_β^p(𝔻)` (`0 < p`, `-1 < β`). -/
theorem exists_isMaxOn_norm_rpow_mul_weight {p β : ℝ} (hp : 0 < p) (hβ : -1 < β)
    {f : ℂ → ℂ} (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_lp : MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure β)) :
    ∃ z₀ ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
      ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2) ≤ ‖f z₀‖ ^ p * (1 - ‖z₀‖ ^ 2) ^ (β + 2) := by
  by_cases hzero : ∀ z ∈ ball (0 : ℂ) 1, f z = 0
  · refine ⟨0, mem_ball_self zero_lt_one, fun z hz ↦ ?_⟩
    simp [hzero z hz, hzero 0 (mem_ball_self zero_lt_one), Real.zero_rpow hp.ne']
  · push Not at hzero
    obtain ⟨w, hwB, hfw⟩ := hzero
    have hw_pos : 0 < ‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (β + 2) :=
      mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hfw) _)
        (Real.rpow_pos_of_pos (by nlinarith [mem_ball_zero_iff.mp hwB, norm_nonneg w]) _)
    let S : Set ℂ := {z ∈ ball (0 : ℂ) 1 | ‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (β + 2) ≤
      ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)}
    have hS_comp : IsCompact S :=
      isCompact_superlevel_norm_rpow_mul_weight hp hβ hw_pos hf_holo hf_lp
    have hS_ne : S.Nonempty := ⟨w, hwB, le_rfl⟩
    have hS_sub : S ⊆ ball (0 : ℂ) 1 := fun _ hz ↦ hz.1
    have hcont : ContinuousOn (fun z : ℂ ↦ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2)) S :=
      ((hf_holo.continuousOn.mono hS_sub).norm.rpow_const fun _ _ ↦ Or.inr hp.le).mul
        ((continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const
          fun z hz ↦ Or.inl (show 0 < 1 - ‖z‖ ^ 2 by
            have : ‖z‖ < 1 := mem_ball_zero_iff.mp (hS_sub hz)
            nlinarith [norm_nonneg z]).ne')
    obtain ⟨z₀, hz₀S, hmax⟩ := hS_comp.exists_isMaxOn hS_ne hcont
    refine ⟨z₀, hS_sub hz₀S, fun z hz ↦ ?_⟩
    by_cases hzS : z ∈ S
    · exact hmax hzS
    · have hlt : ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (β + 2) <
          ‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (β + 2) := by
        by_contra hge
        rw [not_lt] at hge
        exact hzS ⟨hz, hge⟩
      have hwS : w ∈ S := ⟨hwB, le_rfl⟩
      exact hlt.le.trans (hmax hwS)

end BoundaryDecay

end Complex
