/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.Conformal.Montel.Basic
public import TauCeti.Analysis.Complex.Conformal.Hurwitz
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.MeasureTheory.Integral.Circle.LIntegral

/-!
# Koebe Growth and Omitted-Value Bounds for Univalent Functions

This file establishes self-contained quantitative distortion, omitted-value, and local boundedness
bounds for injective holomorphic functions on the open unit disc `Metric.ball (0 : ℂ) 1`:

1. **Weak Area Bound** (`norm_deriv_zero_le_three_of_inv_add_injOn`): for `G z = z⁻¹ + h z`
   injective on the punctured unit disc with `h` holomorphic on the unit disc and `h 0 = 0`,
   `‖deriv h 0‖ ≤ 3`.
2. **Weak Bieberbach Bound** (`norm_deriv_deriv_zero_le_twelve_of_injOn`): for normalized
   univalent `f` on the unit disc (`f 0 = 0`, `deriv f 0 = 1`), `‖deriv (deriv f) 0‖ ≤ 12`.
3. **Koebe `1/12` Omitted-Value Bound** (`norm_deriv_zero_le_twelve_mul_dist_omitted`): if `f` is
   univalent on the unit disc and omits `w`, then `‖deriv f 0‖ ≤ 12 * ‖w - f 0‖`.
4. **Koebe Growth Bound** (`norm_deriv_le_koebe_growth`, `norm_sub_le_koebe_growth`): for any
   univalent `f` on the unit disc and `z ∈ ball 0 1`,
   `‖deriv f z‖ ≤ ‖deriv f 0‖ / (1 - ‖z‖) ^ 14` and
   `‖f z - f 0‖ ≤ ‖deriv f 0‖ * ‖z‖ / (1 - ‖z‖) ^ 14`.
5. **Univalent Local Boundedness** (`isLocallyBoundedOn_ball_of_injOn_omits`): a family of
   univalent maps on the unit disc with bounded values at `0` and omitting a bounded sequence of
   values is locally bounded on `ball 0 1`, ready for `TauCeti.montel`.
-/

public section

namespace Dynamics

open Complex Filter Metric MeasureTheory Set Topology
open scoped ENNReal Real ComplexConjugate

/-! ### Section 1: Weak Area Bound -/

/-- On a circle of radius `ρ > 0`, the squared norm of `-z⁻¹ ^ 2 + b₁ + z * q z` differs from
`ρ⁻¹ ^ 4 + ‖b₁‖ ^ 2 + ‖z * q z‖ ^ 2` by `2 * Re (z * F z)` for an explicit holomorphic `F`. -/
private lemma norm_sq_laurent_deriv_ge {b₁ : ℂ} {q : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {z : ℂ} (hz : ‖z‖ = ρ) :
    ρ⁻¹ ^ 4 + ‖b₁‖ ^ 2 +
      2 * (z * (-(b₁ / (ρ : ℂ) ^ 4) * z - (1 / (ρ : ℂ) ^ 4) * z ^ 2 * q z +
        conj b₁ * q z)).re ≤
      ‖-z⁻¹ ^ 2 + b₁ + z * q z‖ ^ 2 := by
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    linarith
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hmul_conj : conj z * z = ((ρ : ℂ) ^ 2) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    push_cast
    ring
  have hconj_z : conj z = (ρ : ℂ) ^ 2 / z := eq_div_of_mul_eq hz0 hmul_conj
  have hconj_inv_sq : conj (-z⁻¹ ^ 2) = -z ^ 2 / (ρ : ℂ) ^ 4 := by
    rw [map_neg, map_pow, map_inv₀, hconj_z]
    field_simp [hz0, hρc]
  set a : ℂ := -z⁻¹ ^ 2
  set c : ℂ := z * q z
  have hnorm_a : ‖a‖ ^ 2 = ρ⁻¹ ^ 4 := by
    simp only [a, norm_neg, norm_pow, norm_inv, hz]
    ring
  have hexp : ‖a + b₁ + c‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b₁‖ ^ 2 + ‖c‖ ^ 2 + 2 * (conj a * b₁ + conj a * c + conj b₁ * c).re := by
    have hns : ∀ u : ℂ, ‖u‖ ^ 2 = (u * conj u).re := fun u => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hconj_re : ∀ u v : ℂ, (u * conj v + v * conj u).re = 2 * (conj u * v).re := by
      intro u v
      have h1 : (u * conj v).re = (conj u * v).re := by
        rw [← Complex.conj_re (u * conj v)]
        simp [map_mul, mul_comm]
      rw [Complex.add_re, h1, mul_comm v (conj u)]
      ring
    rw [hns (a + b₁ + c), hns a, hns b₁, hns c]
    have halg : (a + b₁ + c) * conj (a + b₁ + c) =
        a * conj a + b₁ * conj b₁ + c * conj c +
          (a * conj b₁ + b₁ * conj a) + (a * conj c + c * conj a) +
          (b₁ * conj c + c * conj b₁) := by
      simp only [map_add]
      ring
    rw [halg]
    simp only [Complex.add_re, hconj_re]
    ring
  have hcross : conj a * b₁ + conj a * c + conj b₁ * c =
      z * (-(b₁ / (ρ : ℂ) ^ 4) * z - (1 / (ρ : ℂ) ^ 4) * z ^ 2 * q z + conj b₁ * q z) := by
    simp only [c, hconj_inv_sq]
    field_simp [hρc]
    ring
  rw [hexp, hnorm_a, hcross]
  linarith [sq_nonneg ‖c‖]

/-- Cauchy's integral theorem kills the angular integral of `z * F z` around `C(0, ρ)`. -/
private lemma intervalIntegral_circleMap_mul_eq_zero {F : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : DifferentiableOn ℂ F (closedBall (0 : ℂ) ρ)) :
    ∫ θ in (0 : ℝ)..2 * π, circleMap 0 ρ θ * F (circleMap 0 ρ θ) = 0 := by
  have hdiff : DiffContOnCl ℂ F (ball (0 : ℂ) ρ) :=
    ⟨hF.mono ball_subset_closedBall, hF.continuousOn.mono closure_ball_subset_closedBall⟩
  have hcauchy : (∮ z in C(0, ρ), F z) = 0 := hdiff.circleIntegral_eq_zero hρ.le
  rw [circleIntegral] at hcauchy
  have hcongr : ∀ θ : ℝ, deriv (circleMap 0 ρ) θ • F (circleMap 0 ρ θ) =
      Complex.I * (circleMap 0 ρ θ * F (circleMap 0 ρ θ)) := by
    intro θ
    rw [deriv_circleMap, smul_eq_mul]
    ring
  simp_rw [hcongr, intervalIntegral.integral_const_mul] at hcauchy
  exact mul_left_cancel₀ Complex.I_ne_zero (by simpa using hcauchy)

/-- On every circle `|z| = ρ ∈ (0, 1)`, the angular `L²` integral of `G'` is at least
`2π (ρ⁻⁴ + ‖b₁‖²)`. -/
private lemma circleLIntegral_norm_deriv_sq_ge {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ENNReal.ofReal (2 * π * (ρ⁻¹ ^ 3 + ‖deriv h 0‖ ^ 2 * ρ)) ≤
      TauCeti.circleLIntegral (fun z => ‖deriv (fun w => w⁻¹ + h w) z‖ₑ ^ 2) 0 ρ := by
  set b₁ : ℂ := deriv h 0
  set q : ℂ → ℂ := dslope (deriv h) 0
  have hh' : DifferentiableOn ℂ (deriv h) (ball (0 : ℂ) 1) := hh.deriv isOpen_ball
  have hq : DifferentiableOn ℂ q (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hh'
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball hρ1
  set F : ℂ → ℂ := fun z =>
    -(b₁ / (ρ : ℂ) ^ 4) * z - (1 / (ρ : ℂ) ^ 4) * z ^ 2 * q z + conj b₁ * q z
  have hF : DifferentiableOn ℂ F (closedBall (0 : ℂ) ρ) := by
    have hq' : DifferentiableOn ℂ q (closedBall (0 : ℂ) ρ) := hq.mono hsub
    exact (((differentiableOn_const _).mul differentiableOn_id).sub
      (((differentiableOn_const _).mul (differentiableOn_id.pow 2)).mul hq')).add
      ((differentiableOn_const _).mul hq')
  have hderivG : ∀ z ∈ sphere (0 : ℂ) ρ,
      deriv (fun w => w⁻¹ + h w) z = -z⁻¹ ^ 2 + b₁ + z * q z := by
    intro z hz
    have hz_norm : ‖z‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hz
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz_norm
      linarith
    have hzb : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hz_norm]
      exact hρ1
    have hdh : DifferentiableAt ℂ h z := (hh z hzb).differentiableAt (isOpen_ball.mem_nhds hzb)
    have h1 : HasDerivAt (fun w : ℂ => w⁻¹ + h w) (-z⁻¹ ^ 2 + deriv h z) z := by
      have hinv : HasDerivAt (fun w : ℂ => w⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz0
      rw [← inv_pow] at hinv
      exact hinv.add hdh.hasDerivAt
    have h2 : deriv h z = b₁ + z * q z := by
      have hds := sub_smul_dslope (deriv h) 0 z
      rw [sub_zero, smul_eq_mul] at hds
      dsimp only [b₁, q]
      linear_combination -hds
    rw [h1.deriv, h2]
    ring
  have hcont_c : Continuous (circleMap (0 : ℂ) ρ) := continuous_circleMap 0 ρ
  have hcont_G : Continuous fun θ : ℝ => ‖deriv (fun w => w⁻¹ + h w) (circleMap 0 ρ θ)‖ ^ 2 := by
    have hcont_rhs : Continuous fun θ : ℝ =>
        ‖-(circleMap 0 ρ θ)⁻¹ ^ 2 + b₁ + circleMap 0 ρ θ * q (circleMap 0 ρ θ)‖ ^ 2 := by
      have hne : ∀ θ : ℝ, circleMap 0 ρ θ ≠ 0 := fun θ h0 => by
        have := congrArg norm h0
        simp [norm_circleMap_zero, abs_of_pos hρ0, hρ0.ne'] at this
      have hqc : Continuous fun θ : ℝ => q (circleMap 0 ρ θ) :=
        hq.continuousOn.comp_continuous hcont_c fun θ => by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ0]
          exact hρ1
      exact (((hcont_c.inv₀ hne).pow 2).neg.add continuous_const |>.add
        (hcont_c.mul hqc)).norm.pow 2
    refine hcont_rhs.congr fun θ => ?_
    rw [hderivG _ (circleMap_mem_sphere 0 hρ0.le θ)]
  have hcont_cross : Continuous fun θ : ℝ =>
      2 * (circleMap 0 ρ θ * F (circleMap 0 ρ θ)).re := by
    have hFc : Continuous fun θ : ℝ => F (circleMap 0 ρ θ) :=
      hF.continuousOn.comp_continuous hcont_c fun θ =>
        sphere_subset_closedBall (circleMap_mem_sphere 0 hρ0.le θ)
    exact continuous_const.mul (Complex.continuous_re.comp (hcont_c.mul hFc))
  have hint_zero : ∫ θ in (0 : ℝ)..2 * π, (circleMap 0 ρ θ * F (circleMap 0 ρ θ)).re = 0 := by
    have hFc : Continuous fun θ : ℝ => circleMap 0 ρ θ * F (circleMap 0 ρ θ) :=
      hcont_c.mul (hF.continuousOn.comp_continuous hcont_c fun θ =>
        sphere_subset_closedBall (circleMap_mem_sphere 0 hρ0.le θ))
    have hre := Complex.reCLM.intervalIntegral_comp_comm
      (hFc.intervalIntegrable (μ := volume) 0 (2 * π))
    simp only [Complex.reCLM_apply] at hre
    rw [hre, intervalIntegral_circleMap_mul_eq_zero hρ0 hF, Complex.zero_re]
  have hint_le : 2 * π * (ρ⁻¹ ^ 4 + ‖b₁‖ ^ 2) ≤
      ∫ θ in (0 : ℝ)..2 * π, ‖deriv (fun w => w⁻¹ + h w) (circleMap 0 ρ θ)‖ ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
      (f := fun θ : ℝ => ρ⁻¹ ^ 4 + ‖b₁‖ ^ 2 + 2 * (circleMap 0 ρ θ * F (circleMap 0 ρ θ)).re)
      (g := fun θ : ℝ => ‖deriv (fun w => w⁻¹ + h w) (circleMap 0 ρ θ)‖ ^ 2)
      ((continuous_const.add hcont_cross).intervalIntegrable (μ := volume) 0 (2 * π))
      (hcont_G.intervalIntegrable (μ := volume) 0 (2 * π))
      fun θ _ => by
        rw [hderivG _ (circleMap_mem_sphere 0 hρ0.le θ)]
        exact norm_sq_laurent_deriv_ge hρ0 (by
          rw [norm_circleMap_zero, abs_of_pos hρ0])
    have hlhs : ∫ θ in (0 : ℝ)..2 * π,
        (ρ⁻¹ ^ 4 + ‖b₁‖ ^ 2 + 2 * (circleMap 0 ρ θ * F (circleMap 0 ρ θ)).re) =
        2 * π * (ρ⁻¹ ^ 4 + ‖b₁‖ ^ 2) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (hcont_cross.intervalIntegrable 0 (2 * π)),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_zero]
      simp [mul_comm]
    linarith
  rw [TauCeti.circleLIntegral_eq_lintegral_Ioc _ 0 ρ 0, zero_add]
  have hofReal : ENNReal.ofReal (∫ θ in (0 : ℝ)..2 * π,
      ‖deriv (fun w => w⁻¹ + h w) (circleMap 0 ρ θ)‖ ^ 2) =
      ∫⁻ θ in Ioc (0 : ℝ) (2 * π), ‖deriv (fun w => w⁻¹ + h w) (circleMap 0 ρ θ)‖ₑ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (hcont_G.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_of_all _ fun _ => sq_nonneg _)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← hofReal, ← ENNReal.ofReal_mul hρ0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmul : ρ * (2 * π * (ρ⁻¹ ^ 4 + ‖b₁‖ ^ 2)) = 2 * π * (ρ⁻¹ ^ 3 + ‖b₁‖ ^ 2 * ρ) := by
    field_simp [hρ0.ne']
  nlinarith

/-- If `G z = z⁻¹ + h z` is holomorphic on `ball 0 1 \ {0}` with `h` holomorphic on `ball 0 1`
and `‖h z‖ ≤ C * ‖z‖` on `closedBall 0 r`, then every `w` with `r⁻¹ + C * r < ‖w‖` lies in
`G '' (ball 0 r \ {0})`. -/
private lemma exists_mem_ball_punct_inv_add_eq {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {r C : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hC : ∀ z ∈ closedBall (0 : ℂ) r, ‖h z‖ ≤ C * ‖z‖) {w : ℂ} (hw : r⁻¹ + C * r < ‖w‖) :
    ∃ z₀ ∈ ball (0 : ℂ) r \ {(0 : ℂ)}, z₀⁻¹ + h z₀ = w := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
  have hf1 : AnalyticOnNhd ℂ (fun z : ℂ => -w * z) (closedBall 0 r) :=
    analyticOnNhd_const.mul analyticOnNhd_id
  have hf2 : AnalyticOnNhd ℂ (fun z : ℂ => (1 : ℂ) + z * h z) (closedBall 0 r) :=
    analyticOnNhd_const.add (analyticOnNhd_id.mul ((hh.analyticOnNhd isOpen_ball).mono hsub))
  have hs : ∀ z ∈ sphere (0 : ℂ) r, ‖(1 : ℂ) + z * h z‖ < ‖-w * z‖ := by
    intro z hz
    have hzn : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz
    have h1 : ‖(1 : ℂ) + z * h z‖ ≤ 1 + r * (C * r) := by
      calc ‖(1 : ℂ) + z * h z‖ ≤ ‖(1 : ℂ)‖ + ‖z * h z‖ := norm_add_le _ _
        _ = 1 + ‖z‖ * ‖h z‖ := by rw [norm_one, norm_mul]
        _ ≤ 1 + r * (C * r) := by
          rw [hzn]
          gcongr
          simpa [hzn] using hC z (sphere_subset_closedBall hz)
    have h2 : 1 + r * (C * r) = r * (r⁻¹ + C * r) := by
      field_simp [hr0.ne']
    have h3 : ‖-w * z‖ = r * ‖w‖ := by
      rw [norm_mul, norm_neg, hzn, mul_comm]
    rw [h3]
    linarith [mul_lt_mul_of_pos_left hw hr0]
  have hzero : ∃ z ∈ ball (0 : ℂ) r, -w * z = 0 := ⟨0, mem_ball_self hr0, by simp⟩
  obtain ⟨z₀, hz₀, heq⟩ := (TauCeti.rouche_add_exists_eq_zero_iff hf1 hf2 hs).mp hzero
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0
    rw [h0] at heq
    norm_num at heq
  refine ⟨z₀, ⟨hz₀, hz₀_ne⟩, ?_⟩
  have hmul : z₀ * (z₀⁻¹ + h z₀) = z₀ * w := by
    rw [mul_add, mul_inv_cancel₀ hz₀_ne]
    linear_combination heq
  exact mul_left_cancel₀ hz₀_ne hmul

/-- **Weak Area Bound**: if `h` is holomorphic on `ball 0 1` with `h 0 = 0` and
`z ↦ z⁻¹ + h z` is injective on `ball 0 1 \ {0}`, then `‖deriv h 0‖ ≤ 3`. -/
theorem norm_deriv_zero_le_three_of_inv_add_injOn {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (hh0 : h 0 = 0)
    (hinj : InjOn (fun z => z⁻¹ + h z) (ball (0 : ℂ) 1 \ {0})) :
    ‖deriv h 0‖ ≤ 3 := by
  set b₁ : ℂ := deriv h 0
  set G : ℂ → ℂ := fun z => z⁻¹ + h z
  have hquad : ‖b₁‖ ^ 2 - 1 ≤ 2 * ‖b₁‖ := by
    by_contra hlt
    push Not at hlt
    set δ : ℝ := (‖b₁‖ ^ 2 - 1 - 2 * ‖b₁‖) / 7
    have hδ : 0 < δ := by
      dsimp [δ]
      linarith
    set ε : ℝ := min δ 1
    have hε : 0 < ε := lt_min hδ one_pos
    have hε_le : ε ≤ δ := min_le_left _ _
    set C : ℝ := ‖b₁‖ + ε
    have hCpos : 0 < C := by positivity
    have hds_cont : ContinuousAt (dslope h 0) 0 :=
      continuousAt_dslope_same.mpr ((hh 0 (mem_ball_self one_pos)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos)))
    have hds_lt : ‖dslope h 0 0‖ < C := by
      rw [dslope_same]
      dsimp [b₁, C]
      linarith
    obtain ⟨r₀, hr₀, hr₀_bound⟩ := Metric.eventually_nhds_iff.mp
      (hds_cont.norm.eventually (gt_mem_nhds hds_lt))
    set r : ℝ := min (min (r₀ / 2) (1 / 2))
      (min (Real.sqrt (ε / (C ^ 2 + 1))) (Real.sqrt (ε / (‖b₁‖ ^ 2 + 1))))
    have hr0 : 0 < r := by
      refine lt_min (lt_min (half_pos hr₀) (by norm_num)) (lt_min ?_ ?_)
      · exact Real.sqrt_pos.mpr (div_pos hε (by positivity))
      · exact Real.sqrt_pos.mpr (div_pos hε (by positivity))
    have hr_half : r ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hr1 : r < 1 := by linarith
    have hr_r0 : r < r₀ :=
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr₀)
    have hC_sq : C ^ 2 * r ^ 2 ≤ ε := by
      have hrle : r ≤ Real.sqrt (ε / (C ^ 2 + 1)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hsq : r ^ 2 ≤ ε / (C ^ 2 + 1) := by
        calc r ^ 2 ≤ (Real.sqrt (ε / (C ^ 2 + 1))) ^ 2 := by nlinarith
          _ = ε / (C ^ 2 + 1) := Real.sq_sqrt (div_nonneg hε.le (by positivity))
      have h1 : C ^ 2 * r ^ 2 ≤ C ^ 2 * (ε / (C ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg C)
      have h2 : C ^ 2 * (ε / (C ^ 2 + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < C ^ 2 + 1)]
        nlinarith
      exact h1.trans h2
    have hb_r_sq : ‖b₁‖ ^ 2 * r ^ 2 ≤ ε := by
      have hrle : r ≤ Real.sqrt (ε / (‖b₁‖ ^ 2 + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hsq : r ^ 2 ≤ ε / (‖b₁‖ ^ 2 + 1) := by
        calc r ^ 2 ≤ (Real.sqrt (ε / (‖b₁‖ ^ 2 + 1))) ^ 2 := by nlinarith
          _ = ε / (‖b₁‖ ^ 2 + 1) := Real.sq_sqrt (div_nonneg hε.le (by positivity))
      have h1 : ‖b₁‖ ^ 2 * r ^ 2 ≤ ‖b₁‖ ^ 2 * (ε / (‖b₁‖ ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      have h2 : ‖b₁‖ ^ 2 * (ε / (‖b₁‖ ^ 2 + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < ‖b₁‖ ^ 2 + 1)]
        nlinarith
      exact h1.trans h2
    have hbound_r : ∀ z ∈ closedBall (0 : ℂ) r, ‖h z‖ ≤ C * ‖z‖ := by
      intro z hz
      have hzr : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
      have hzd : dist z 0 < r₀ := by
        rw [dist_zero_right]
        exact lt_of_le_of_lt hzr hr_r0
      have hslope : ‖dslope h 0 z‖ ≤ C := (hr₀_bound hzd).le
      have heq : h z = z * dslope h 0 z := by
        have := sub_smul_dslope h 0 z
        rw [sub_zero, hh0, sub_zero, smul_eq_mul] at this
        exact this.symm
      rw [heq, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hslope (norm_nonneg z)
    set R : ℝ := max (3 / 4) (1 - min (ε / (4 * (‖b₁‖ ^ 2 + 1))) (ε / 8))
    have hR_ge : 3 / 4 ≤ R := le_max_left _ _
    have hR0 : 0 < R := by linarith
    have hrR : r < R := by linarith
    have hR1 : R < 1 := by
      refine max_lt (by norm_num) ?_
      have : 0 < min (ε / (4 * (‖b₁‖ ^ 2 + 1))) (ε / 8) :=
        lt_min (div_pos hε (by positivity)) (by linarith)
      linarith
    have h1_sub_R : 1 - R ≤ min (ε / (4 * (‖b₁‖ ^ 2 + 1))) (ε / 8) := by
      have : 1 - min (ε / (4 * (‖b₁‖ ^ 2 + 1))) (ε / 8) ≤ R := le_max_right _ _
      linarith
    have hR_inv : R⁻¹ ^ 2 ≤ 1 + ε := by
      have h1 : 1 - R ≤ ε / 8 := h1_sub_R.trans (min_le_right _ _)
      have h3 : (1 + ε) * R ^ 2 ≥ 1 := by
        have hRsq : 1 / 2 ≤ R ^ 2 := by nlinarith
        nlinarith
      rw [inv_pow]
      exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
    have hb_R : ‖b₁‖ ^ 2 * (1 - R ^ 2) ≤ ε := by
      have h1 : 1 - R ≤ ε / (4 * (‖b₁‖ ^ 2 + 1)) := h1_sub_R.trans (min_le_left _ _)
      have h2 : 1 - R ^ 2 ≤ 2 * (1 - R) := by nlinarith
      have h3 : ‖b₁‖ ^ 2 * (1 - R ^ 2) ≤ ‖b₁‖ ^ 2 * (2 * (ε / (4 * (‖b₁‖ ^ 2 + 1)))) :=
        mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (sq_nonneg _)
      have h4 : ‖b₁‖ ^ 2 * (2 * (ε / (4 * (‖b₁‖ ^ 2 + 1)))) ≤ ε := by
        have hpos : (0 : ℝ) < 4 * (‖b₁‖ ^ 2 + 1) := by positivity
        rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hpos]
        nlinarith
      exact h3.trans h4
    set A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}
    have hA_open : IsOpen A :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hA_sub : A ⊆ ball (0 : ℂ) 1 \ {0} := by
      intro z hz
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]
        exact hz.2.trans hR1
      · intro h0
        rw [mem_singleton_iff] at h0
        subst h0
        have : r < ‖(0 : ℂ)‖ := hz.1
        rw [norm_zero] at this
        linarith
    have hG_img : G '' A ⊆ closedBall (0 : ℂ) (r⁻¹ + C * r) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff]
      by_contra hgt
      push Not at hgt
      obtain ⟨z₀, hz₀, hz₀_eq⟩ := exists_mem_ball_punct_inv_add_eq hh hr0 hr1 hbound_r hgt
      have hz₀_sub : z₀ ∈ ball (0 : ℂ) 1 \ {0} :=
        ⟨ball_subset_ball hr1.le hz₀.1, hz₀.2⟩
      have heq : z₀ = z := hinj hz₀_sub (hA_sub hz) hz₀_eq
      rw [heq] at hz₀
      linarith [mem_ball_zero_iff.mp hz₀.1, hz.1]
    have hvol_le : volume (G '' A) ≤ ENNReal.ofReal (π * (r⁻¹ + C * r) ^ 2) := by
      calc volume (G '' A) ≤ volume (closedBall (0 : ℂ) (r⁻¹ + C * r)) := measure_mono hG_img
        _ = ENNReal.ofReal (π * (r⁻¹ + C * r) ^ 2) := by
          rw [Complex.volume_closedBall, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ π),
            ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ r⁻¹ + C * r), mul_comm]
          simp [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    have hG_diff : ∀ z ∈ A, DifferentiableAt ℂ G z := by
      intro z hz
      have hzb := hA_sub hz
      exact (differentiableAt_inv hzb.2).add
        ((hh z hzb.1).differentiableAt (isOpen_ball.mem_nhds hzb.1))
    have harea : volume (G '' A) = ∫⁻ z in A, ‖deriv G z‖ₑ ^ 2 :=
      TauCeti.volume_image_eq_lintegral_enorm_deriv_sq hG_diff
        hA_open.measurableSet.nullMeasurableSet (hinj.mono hA_sub)
    set g : ℂ → ℝ≥0∞ := A.indicator (fun z => ‖deriv G z‖ₑ ^ 2)
    have hg_meas : Measurable g :=
      ((measurable_deriv G).eNorm.pow_const 2).indicator hA_open.measurableSet
    have hpolar : ∫⁻ ρ in Ioo r R,
        ENNReal.ofReal (2 * π * (ρ⁻¹ ^ 3 + ‖b₁‖ ^ 2 * ρ)) ≤ volume (G '' A) := by
      calc ∫⁻ ρ in Ioo r R, ENNReal.ofReal (2 * π * (ρ⁻¹ ^ 3 + ‖b₁‖ ^ 2 * ρ))
          ≤ ∫⁻ ρ in Ioo r R, TauCeti.circleLIntegral g 0 ρ := by
            refine setLIntegral_mono' measurableSet_Ioo fun ρ hρ => ?_
            have hcongr : TauCeti.circleLIntegral g 0 ρ =
                TauCeti.circleLIntegral (fun z => ‖deriv G z‖ₑ ^ 2) 0 ρ := by
              refine TauCeti.circleLIntegral_congr 0 ρ fun _ z hz => ?_
              have hzn : ‖z‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hz
              have hzA : z ∈ A := ⟨by rw [hzn]; exact hρ.1, by rw [hzn]; exact hρ.2⟩
              simp [g, hzA]
            rw [hcongr]
            exact circleLIntegral_norm_deriv_sq_ge hh (hr0.trans hρ.1) (hρ.2.trans hR1)
        _ ≤ ∫⁻ ρ in Ioi (0 : ℝ), TauCeti.circleLIntegral g 0 ρ :=
            lintegral_mono_set (fun ρ hρ => hr0.trans hρ.1)
        _ = ∫⁻ z, g z := TauCeti.lintegral_circleLIntegral_eq_lintegral hg_meas 0
        _ = ∫⁻ z in A, ‖deriv G z‖ₑ ^ 2 := lintegral_indicator hA_open.measurableSet _
        _ = volume (G '' A) := harea.symm
    set F_rad : ℝ → ℝ := fun ρ => π * (-(ρ⁻¹ ^ 2) + ‖b₁‖ ^ 2 * ρ ^ 2)
    have hF_deriv : ∀ ρ ∈ uIcc r R,
        HasDerivAt F_rad (2 * π * (ρ⁻¹ ^ 3 + ‖b₁‖ ^ 2 * ρ)) ρ := by
      intro ρ hρ
      rw [Set.uIcc_of_le hrR.le] at hρ
      have hρ0 : ρ ≠ 0 := (hr0.trans_le hρ.1).ne'
      have h1 : HasDerivAt (fun x : ℝ => -(x⁻¹ ^ 2)) (2 * ρ⁻¹ ^ 3) ρ := by
        have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(ρ ^ 2)⁻¹) ρ := hasDerivAt_inv hρ0
        have hsq := (hinv.fun_pow 2).neg
        convert hsq using 1
        norm_num
        field_simp [hρ0]
      have h2 : HasDerivAt (fun x : ℝ => ‖b₁‖ ^ 2 * x ^ 2) (‖b₁‖ ^ 2 * (2 * ρ)) ρ := by
        simpa using (hasDerivAt_pow 2 ρ).const_mul (‖b₁‖ ^ 2)
      convert (h1.add h2).const_mul π using 1
      ring
    have hrad_cont : ContinuousOn (fun ρ : ℝ => 2 * π * (ρ⁻¹ ^ 3 + ‖b₁‖ ^ 2 * ρ)) (Icc r R) := by
      refine continuousOn_const.mul (ContinuousOn.add ?_ (continuousOn_const.mul continuousOn_id))
      exact (continuousOn_inv₀.mono fun ρ (hρ : ρ ∈ Icc r R) => (hr0.trans_le hρ.1).ne').pow 3
    have hrad_int : ∫ ρ in r..R, 2 * π * (ρ⁻¹ ^ 3 + ‖b₁‖ ^ 2 * ρ) =
        π * (r⁻¹ ^ 2 - R⁻¹ ^ 2 + ‖b₁‖ ^ 2 * (R ^ 2 - r ^ 2)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
        (hrad_cont.intervalIntegrable_of_Icc hrR.le)]
      dsimp [F_rad]
      ring
    have hlhs_eq : ∫⁻ ρ in Ioo r R, ENNReal.ofReal (2 * π * (ρ⁻¹ ^ 3 + ‖b₁‖ ^ 2 * ρ)) =
        ENNReal.ofReal (π * (r⁻¹ ^ 2 - R⁻¹ ^ 2 + ‖b₁‖ ^ 2 * (R ^ 2 - r ^ 2))) := by
      rw [← hrad_int, intervalIntegral.integral_of_le hrR.le,
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          (hrad_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun ρ hρ => by
            have hρ0 : 0 < ρ := hr0.trans hρ.1
            positivity),
        setLIntegral_congr Ioo_ae_eq_Ioc]
    have hreal_le : π * (r⁻¹ ^ 2 - R⁻¹ ^ 2 + ‖b₁‖ ^ 2 * (R ^ 2 - r ^ 2)) ≤
        π * (r⁻¹ + C * r) ^ 2 := by
      have hle := hpolar.trans hvol_le
      rw [hlhs_eq] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    have hineq : r⁻¹ ^ 2 - R⁻¹ ^ 2 + ‖b₁‖ ^ 2 * (R ^ 2 - r ^ 2) ≤ (r⁻¹ + C * r) ^ 2 :=
      le_of_mul_le_mul_left hreal_le Real.pi_pos
    have hsq_exp : (r⁻¹ + C * r) ^ 2 = r⁻¹ ^ 2 + 2 * C + C ^ 2 * r ^ 2 := by
      field_simp [hr0.ne']
      ring
    rw [hsq_exp] at hineq
    have hsplit : ‖b₁‖ ^ 2 * (R ^ 2 - r ^ 2) =
        ‖b₁‖ ^ 2 - ‖b₁‖ ^ 2 * (1 - R ^ 2) - ‖b₁‖ ^ 2 * r ^ 2 := by ring
    have hCdef : C = ‖b₁‖ + ε := rfl
    have hfinal : ‖b₁‖ ^ 2 - 1 ≤ 2 * ‖b₁‖ + 6 * ε := by
      linarith only [hineq, hsplit, hR_inv, hb_R, hb_r_sq, hC_sq, hCdef]
    have h7δ : ‖b₁‖ ^ 2 - 1 - 2 * ‖b₁‖ = 7 * δ := by
      dsimp [δ]
      ring
    linarith only [hfinal, h7δ, hε_le, hδ]
  nlinarith only [hquad, norm_nonneg b₁]

/-! ### Section 2: Weak Bieberbach and Koebe `1/12` Bounds -/

/-- **Weak Bieberbach Bound**: if `f` is holomorphic and injective on `ball 0 1` with `f 0 = 0`
and `deriv f 0 = 1`, then `‖deriv (deriv f) 0‖ ≤ 12`. -/
theorem norm_deriv_deriv_zero_le_twelve_of_injOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hinj : InjOn f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1) :
    ‖deriv (deriv f) 0‖ ≤ 12 := by
  set g : ℂ → ℂ := dslope f 0
  have hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf
  have hg0 : g 0 = 1 := by simp [g, dslope_same, hf'0]
  have hfg : ∀ z, f z = z * g z := fun z => by
    have := sub_smul_dslope f 0 z
    rw [sub_zero, hf0, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hderiv_fg : ∀ z ∈ ball (0 : ℂ) 1, deriv f z = g z + z * deriv g z := by
    intro z hz
    have hgz : DifferentiableAt ℂ g z := (hg z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have h1 : HasDerivAt (fun w => w * g w) (1 * g z + z * deriv g z) z :=
      (hasDerivAt_id z).mul hgz.hasDerivAt
    rw [one_mul] at h1
    have h2 : HasDerivAt f (g z + z * deriv g z) z := h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall hfg)
    exact h2.deriv
  have hf''0 : deriv (deriv f) 0 = 2 * deriv g 0 := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hg0_at : DifferentiableAt ℂ g 0 := (hg 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)
    have hg'0_at : DifferentiableAt ℂ (deriv g) 0 :=
      ((hg.deriv isOpen_ball) 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)
    have hsum : HasDerivAt (fun z => g z + z * deriv g z)
        (deriv g 0 + (1 * deriv g 0 + 0 * deriv (deriv g) 0)) 0 :=
      hg0_at.hasDerivAt.add ((hasDerivAt_id 0).mul hg'0_at.hasDerivAt)
    have hcongr : deriv f =ᶠ[𝓝 0] fun z => g z + z * deriv g z :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0) fun z hz => hderiv_fg z hz
    rw [(hsum.congr_of_eventuallyEq hcongr).deriv]
    ring
  have hg_ne : (0 : ℂ) ∉ g '' ball (0 : ℂ) 1 := by
    rintro ⟨z, hz, hgz⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hg0] at hgz
      exact one_ne_zero hgz
    · have hfz0 : f z = 0 := by rw [hfg z, hgz, mul_zero]
      exact hz0 (hinj hz (mem_ball_self one_pos) (hfz0.trans hf0.symm))
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      Convex.contractibleSpace (convex_ball (0 : ℂ) 1) ⟨0, mem_ball_self one_pos⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨u₀, hu₀_diff, hu₀_sq⟩ :=
    TauCeti.exists_differentiableOn_pow_eq hsc isOpen_ball hg hg_ne two_ne_zero
  have hu₀0_sq : u₀ 0 ^ 2 = 1 := by
    have hsq0 := hu₀_sq (mem_ball_self one_pos)
    dsimp only at hsq0
    rw [hsq0, hg0]
  set u : ℂ → ℂ := if u₀ 0 = 1 then u₀ else fun z => -u₀ z
  have hu_diff : DifferentiableOn ℂ u (ball (0 : ℂ) 1) := by
    by_cases h1 : u₀ 0 = 1
    · simpa [u, h1] using hu₀_diff
    · simpa [u, h1] using hu₀_diff.neg
  have hu_sq : ∀ z ∈ ball (0 : ℂ) 1, u z ^ 2 = g z := by
    intro z hz
    by_cases h1 : u₀ 0 = 1
    · simpa [u, h1] using hu₀_sq hz
    · simpa [u, h1] using hu₀_sq hz
  have hu0 : u 0 = 1 := by
    by_cases h1 : u₀ 0 = 1
    · simp [u, h1]
    · have hm : u₀ 0 = -1 := (sq_eq_one_iff.mp hu₀0_sq).resolve_left h1
      have hu_neg : u 0 = -u₀ 0 := by simp [u, h1]
      rw [hu_neg, hm]
      norm_num
  have hu_ne : ∀ z ∈ ball (0 : ℂ) 1, u z ≠ 0 := by
    intro z hz huz
    have : g z = 0 := by rw [← hu_sq z hz, huz]; norm_num
    exact hg_ne ⟨z, hz, this⟩
  have hdu0 : deriv g 0 = 2 * deriv u 0 := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hu0_at : DifferentiableAt ℂ u 0 :=
      (hu_diff 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)
    have hpow : HasDerivAt (fun z => u z ^ 2) (2 * u 0 * deriv u 0) 0 := by
      simpa using hu0_at.hasDerivAt.fun_pow 2
    have hcongr : g =ᶠ[𝓝 0] fun z => u z ^ 2 :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0) fun z hz => (hu_sq z hz).symm
    rw [(hpow.congr_of_eventuallyEq hcongr).deriv, hu0]
    ring
  set h : ℂ → ℂ := fun z => -z * dslope u 0 (z ^ 2) / u (z ^ 2)
  have hsq_maps : MapsTo (fun z : ℂ => z ^ 2) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_pow]
    nlinarith [norm_nonneg z]
  have hdu_diff : DifferentiableOn ℂ (dslope u 0) (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hu_diff
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := by
    refine (differentiableOn_id.neg.mul
      (hdu_diff.comp (differentiableOn_id.pow 2) hsq_maps)).div
      (hu_diff.comp (differentiableOn_id.pow 2) hsq_maps) fun z hz => hu_ne _ (hsq_maps hz)
  have hh0 : h 0 = 0 := by simp [h]
  have hinv_eq : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, z⁻¹ + h z = (z * u (z ^ 2))⁻¹ := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    have huz : u (z ^ 2) ≠ 0 := hu_ne _ (hsq_maps hz.1)
    have hds : z ^ 2 * dslope u 0 (z ^ 2) = u (z ^ 2) - 1 := by
      have := sub_smul_dslope u 0 (z ^ 2)
      rw [sub_zero, hu0, smul_eq_mul] at this
      exact this
    dsimp [h]
    have h1 : z * u (z ^ 2) * (z⁻¹ + -z * dslope u 0 (z ^ 2) / u (z ^ 2)) = 1 := by
      calc z * u (z ^ 2) * (z⁻¹ + -z * dslope u 0 (z ^ 2) / u (z ^ 2))
          = u (z ^ 2) - z ^ 2 * dslope u 0 (z ^ 2) := by field_simp [hz0, huz]; ring
        _ = u (z ^ 2) - (u (z ^ 2) - 1) := by rw [hds]
        _ = 1 := by ring
    exact eq_inv_of_mul_eq_one_right h1
  have hinjG : InjOn (fun z => z⁻¹ + h z) (ball (0 : ℂ) 1 \ {0}) := by
    intro z₁ hz₁ z₂ hz₂ heq
    dsimp only at heq
    rw [hinv_eq z₁ hz₁, hinv_eq z₂ hz₂] at heq
    have hmul : z₁ * u (z₁ ^ 2) = z₂ * u (z₂ ^ 2) := inv_injective heq
    have hsq_eq : f (z₁ ^ 2) = f (z₂ ^ 2) := by
      rw [hfg (z₁ ^ 2), hfg (z₂ ^ 2), ← hu_sq _ (hsq_maps hz₁.1), ← hu_sq _ (hsq_maps hz₂.1)]
      calc z₁ ^ 2 * u (z₁ ^ 2) ^ 2 = (z₁ * u (z₁ ^ 2)) ^ 2 := by ring
        _ = (z₂ * u (z₂ ^ 2)) ^ 2 := by rw [hmul]
        _ = z₂ ^ 2 * u (z₂ ^ 2) ^ 2 := by ring
    have hzsq : z₁ ^ 2 = z₂ ^ 2 := hinj (hsq_maps hz₁.1) (hsq_maps hz₂.1) hsq_eq
    rw [hzsq] at hmul
    exact mul_right_cancel₀ (hu_ne _ (hsq_maps hz₂.1)) hmul
  have hh'0 : deriv h 0 = -deriv u 0 := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hcomp_d : DifferentiableAt ℂ (fun z : ℂ => dslope u 0 (z ^ 2) / u (z ^ 2)) 0 := by
      have hsq_d : DifferentiableAt ℂ (fun z : ℂ => z ^ 2) (0 : ℂ) :=
        (differentiableAt_id (𝕜 := ℂ)).pow 2
      have hdu0_at : DifferentiableAt ℂ (dslope u 0) ((0 : ℂ) ^ 2) := by
        simpa using (hdu_diff 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)
      have hu0_at : DifferentiableAt ℂ u ((0 : ℂ) ^ 2) := by
        simpa using (hu_diff 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)
      have hd1 : DifferentiableAt ℂ (fun z : ℂ => dslope u 0 (z ^ 2)) (0 : ℂ) :=
        DifferentiableAt.comp (g := dslope u 0) (f := fun z : ℂ => z ^ 2) (0 : ℂ) hdu0_at hsq_d
      have hd2 : DifferentiableAt ℂ (fun z : ℂ => u (z ^ 2)) (0 : ℂ) :=
        DifferentiableAt.comp (g := u) (f := fun z : ℂ => z ^ 2) (0 : ℂ) hu0_at hsq_d
      exact hd1.div hd2 (by simp [hu0])
    have hmul_d : HasDerivAt (fun z => (-z) * (dslope u 0 (z ^ 2) / u (z ^ 2)))
        ((-1) * (dslope u 0 ((0 : ℂ) ^ 2) / u ((0 : ℂ) ^ 2)) +
          (-0) * deriv (fun z => dslope u 0 (z ^ 2) / u (z ^ 2)) 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).neg.mul hcomp_d.hasDerivAt
    have hcongr : h = fun z => (-z) * (dslope u 0 (z ^ 2) / u (z ^ 2)) := by
      funext z
      dsimp [h]
      ring
    rw [hcongr, hmul_d.deriv]
    simp [dslope_same, hu0]
  have hle3 : ‖deriv h 0‖ ≤ 3 := norm_deriv_zero_le_three_of_inv_add_injOn hh_diff hh0 hinjG
  rw [hh'0, norm_neg] at hle3
  rw [hf''0, hdu0, ← mul_assoc, norm_mul]
  have h4 : ‖(2 : ℂ) * 2‖ = 4 := by norm_num
  rw [h4]
  linarith

/-- **Koebe `1/12` Omitted-Value Bound**: if `f` is holomorphic and injective on `ball 0 1` and
omits `w`, then `‖deriv f 0‖ ≤ 12 * ‖w - f 0‖`. -/
theorem norm_deriv_zero_le_twelve_mul_dist_omitted {f : ℂ → ℂ} {w : ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hinj : InjOn f (ball (0 : ℂ) 1))
    (homit : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ w) :
    ‖deriv f 0‖ ≤ 12 * ‖w - f 0‖ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd0 : deriv f 0 ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hinj h0
  set d : ℂ := deriv f 0
  set F : ℂ → ℂ := fun z => (f z - f 0) / d
  set W : ℂ := (w - f 0) / d
  have hW_ne : W ≠ 0 := div_ne_zero (sub_ne_zero.mpr (homit 0 h0).symm) hd0
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
    (hf.sub_const _).div_const _
  have hF_inj : InjOn F (ball (0 : ℂ) 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    dsimp only [F] at heq
    rw [div_eq_div_iff hd0 hd0, mul_left_inj' hd0] at heq
    exact hinj hz₁ hz₂ (sub_left_injective heq)
  have hF0 : F 0 = 0 := by simp [F]
  have hF'0 : deriv F 0 = 1 := by
    have hf0_at : DifferentiableAt ℂ f 0 := (hf 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)
    have hd : HasDerivAt F (deriv f 0 / d) 0 := (hf0_at.hasDerivAt.sub_const _).div_const _
    rw [hd.deriv]
    exact div_self hd0
  have hF_omit : ∀ z ∈ ball (0 : ℂ) 1, F z ≠ W := by
    intro z hz heq
    dsimp only [F, W] at heq
    rw [div_eq_div_iff hd0 hd0, mul_left_inj' hd0] at heq
    exact homit z hz (sub_left_injective heq)
  have hF'' : ‖deriv (deriv F) 0‖ ≤ 12 :=
    norm_deriv_deriv_zero_le_twelve_of_injOn hF_diff hF_inj hF0 hF'0
  set H : ℂ → ℂ := fun z => F z / (1 - F z / W)
  have hden : ∀ z ∈ ball (0 : ℂ) 1, 1 - F z / W ≠ 0 := by
    intro z hz h0'
    have : F z / W = 1 := (sub_eq_zero.mp h0').symm
    exact hF_omit z hz ((div_eq_one_iff_eq hW_ne).mp this)
  have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) 1) :=
    hF_diff.div ((differentiableOn_const 1).sub (hF_diff.div_const W)) hden
  have hH_inj : InjOn H (ball (0 : ℂ) 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 := hden z₁ hz₁
    have h2 := hden z₂ hz₂
    dsimp [H] at heq
    rw [div_eq_div_iff h1 h2] at heq
    have hFeq : F z₁ = F z₂ := by
      have : F z₁ - F z₂ = 0 := by
        linear_combination heq
      exact sub_eq_zero.mp this
    exact hF_inj hz₁ hz₂ hFeq
  have hH0 : H 0 = 0 := by simp [H, hF0]
  have hH'0 : deriv H 0 = 1 := by
    have hF0_at : DifferentiableAt ℂ F 0 :=
      (hF_diff 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)
    have hden_d : HasDerivAt (fun z => 1 - F z / W) (-(deriv F 0 / W)) 0 := by
      simpa using (hF0_at.hasDerivAt.div_const W).const_sub (1 : ℂ)
    have hHd : HasDerivAt H
        ((deriv F 0 * (1 - F 0 / W) - F 0 * -(deriv F 0 / W)) / (1 - F 0 / W) ^ 2) 0 :=
      hF0_at.hasDerivAt.fun_div hden_d (hden 0 h0)
    rw [hHd.deriv, hF0, hF'0]
    simp
  have hH''_eq : deriv (deriv H) 0 = deriv (deriv F) 0 + 2 / W := by
    have hprod : ∀ z ∈ ball (0 : ℂ) 1, H z * (1 - F z / W) = F z := fun z hz =>
      div_mul_cancel₀ _ (hden z hz)
    have hfirst : ∀ z ∈ ball (0 : ℂ) 1,
        deriv H z * (1 - F z / W) + H z * (-(deriv F z / W)) = deriv F z := by
      intro z hz
      have hHz : DifferentiableAt ℂ H z := (hH_diff z hz).differentiableAt (isOpen_ball.mem_nhds hz)
      have hFz : DifferentiableAt ℂ F z := (hF_diff z hz).differentiableAt (isOpen_ball.mem_nhds hz)
      have h1 : HasDerivAt (fun ζ => H ζ * (1 - F ζ / W))
          (deriv H z * (1 - F z / W) + H z * -(deriv F z / W)) z :=
        hHz.hasDerivAt.fun_mul (by simpa using (hFz.hasDerivAt.div_const W).const_sub (1 : ℂ))
      have hcongr : (fun ζ => H ζ * (1 - F ζ / W)) =ᶠ[𝓝 z] F :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun ζ hζ => hprod ζ hζ
      exact (h1.congr_of_eventuallyEq hcongr.symm).unique hFz.hasDerivAt
    have hHz0 : DifferentiableAt ℂ H 0 := (hH_diff 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)
    have hFz0 : DifferentiableAt ℂ F 0 := (hF_diff 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)
    have hH'z0 : DifferentiableAt ℂ (deriv H) 0 :=
      ((hH_diff.deriv isOpen_ball) 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)
    have hF'z0 : DifferentiableAt ℂ (deriv F) 0 :=
      ((hF_diff.deriv isOpen_ball) 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)
    have hsecond : HasDerivAt (fun z => deriv H z * (1 - F z / W) + H z * -(deriv F z / W))
        ((deriv (deriv H) 0 * (1 - F 0 / W) + deriv H 0 * -(deriv F 0 / W)) +
          (deriv H 0 * -(deriv F 0 / W) + H 0 * -(deriv (deriv F) 0 / W))) 0 :=
      (hH'z0.hasDerivAt.fun_mul
        (by simpa using (hFz0.hasDerivAt.div_const W).const_sub (1 : ℂ))).fun_add
      (hHz0.hasDerivAt.fun_mul (hF'z0.hasDerivAt.div_const W).fun_neg)
    have hcongr2 : (fun z => deriv H z * (1 - F z / W) + H z * -(deriv F z / W)) =ᶠ[𝓝 0]
        deriv F := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0) fun z hz => hfirst z hz
    have heq2 := (hsecond.congr_of_eventuallyEq hcongr2.symm).unique hF'z0.hasDerivAt
    rw [hH0, hF0, hH'0, hF'0] at heq2
    linear_combination heq2
  have hH'' : ‖deriv (deriv H) 0‖ ≤ 12 :=
    norm_deriv_deriv_zero_le_twelve_of_injOn hH_diff hH_inj hH0 hH'0
  have h2W : ‖(2 : ℂ) / W‖ ≤ 24 := by
    have hsub : (2 : ℂ) / W = deriv (deriv H) 0 - deriv (deriv F) 0 := by
      linear_combination -hH''_eq
    calc ‖(2 : ℂ) / W‖ = ‖deriv (deriv H) 0 - deriv (deriv F) 0‖ := by rw [hsub]
      _ ≤ ‖deriv (deriv H) 0‖ + ‖deriv (deriv F) 0‖ := norm_sub_le _ _
      _ ≤ 12 + 12 := add_le_add hH'' hF''
      _ = 24 := by norm_num
  have hW_norm : ‖(2 : ℂ) / W‖ = 2 * ‖d‖ / ‖w - f 0‖ := by
    dsimp [W]
    rw [norm_div, norm_div]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2, div_div_eq_mul_div]
  rw [hW_norm, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (homit 0 h0).symm))] at h2W
  linarith

/-! ### Section 3: Koebe Growth Bounds and Univalent Local Boundedness -/

/-- Pre-Schwarzian bound for any univalent function on `ball 0 1`:
`‖deriv (deriv f) z / deriv f z‖ ≤ 14 / (1 - ‖z‖)`. -/
private lemma norm_preSchwarzian_le_fourteen_div {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hinj : InjOn f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (deriv f) z / deriv f z‖ ≤ 14 / (1 - ‖z‖) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hneg_lt : ‖-z‖ < 1 := by simpa using hz_lt
  have hfdz : deriv f z ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hinj hz
  set m : ℂ → ℂ := fun ζ => (ζ - (-z)) / (1 - conj (-z) * ζ)
  have hm_maps : MapsTo m (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg_lt
  have hm_diff : DifferentiableOn ℂ m (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_lt
  have hm_inj : InjOn m (ball (0 : ℂ) 1) :=
    (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_lt).injOn
  have hm0 : m 0 = z := by simp [m]
  have hden_ne : ∀ ζ ∈ ball (0 : ℂ) 1, 1 + conj z * ζ ≠ 0 := fun ζ hζ => by
    have h1 := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hζ).le hneg_lt
    simpa [map_neg, sub_neg_eq_add] using h1
  set s : ℂ := 1 - conj z * z
  have hs_real : s = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [s]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hs_ne : s ≠ 0 := by
    rw [hs_real]
    exact Complex.ofReal_ne_zero.mpr (by nlinarith [norm_nonneg z])
  have hm_deriv : ∀ ζ ∈ ball (0 : ℂ) 1, deriv m ζ = s / (1 + conj z * ζ) ^ 2 := by
    intro ζ hζ
    have h1 := TauCeti.hasDerivAt_unitDiscMoebiusFormula (-z) ζ (by
      simpa [map_neg, sub_neg_eq_add] using hden_ne ζ hζ)
    simpa [m, s, map_neg, sub_neg_eq_add] using h1.deriv
  have hm'0 : deriv m 0 = s := by
    rw [hm_deriv 0 (mem_ball_self one_pos)]
    simp
  have hm''0 : deriv (deriv m) 0 = -2 * conj z * s := by
    have hcongr : deriv m =ᶠ[𝓝 0] fun ζ => s / (1 + conj z * ζ) ^ 2 :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
        fun ζ hζ => hm_deriv ζ hζ
    have hlin : HasDerivAt (fun ζ => 1 + conj z * ζ) (conj z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (conj z)).const_add 1
    have hsq : HasDerivAt (fun ζ => (1 + conj z * ζ) ^ 2) (2 * (1 + conj z * 0) ^ 1 * conj z) 0 :=
      hlin.fun_pow 2
    have hinv : HasDerivAt (fun ζ => s / (1 + conj z * ζ) ^ 2)
        ((0 * (1 + conj z * 0) ^ 2 - s * (2 * (1 + conj z * 0) ^ 1 * conj z)) /
          ((1 + conj z * 0) ^ 2) ^ 2) 0 :=
      (hasDerivAt_const (0 : ℂ) s).fun_div hsq (by norm_num)
    rw [(hinv.congr_of_eventuallyEq hcongr).deriv]
    ring
  set F : ℂ → ℂ := fun ζ => (f (m ζ) - f z) / (deriv f z * s)
  have hds_ne : deriv f z * s ≠ 0 := mul_ne_zero hfdz hs_ne
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
    ((hf.comp hm_diff hm_maps).sub_const _).div_const _
  have hF_inj : InjOn F (ball (0 : ℂ) 1) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    dsimp only [F] at heq
    rw [div_eq_div_iff hds_ne hds_ne, mul_left_inj' hds_ne] at heq
    exact hm_inj hζ₁ hζ₂ (hinj (hm_maps hζ₁) (hm_maps hζ₂) (sub_left_injective heq))
  have hF0 : F 0 = 0 := by simp [F, hm0]
  have hF_deriv : ∀ ζ ∈ ball (0 : ℂ) 1,
      deriv F ζ = deriv f (m ζ) * deriv m ζ / (deriv f z * s) := by
    intro ζ hζ
    have hfm : DifferentiableAt ℂ f (m ζ) :=
      (hf _ (hm_maps hζ)).differentiableAt (isOpen_ball.mem_nhds (hm_maps hζ))
    have hmz : DifferentiableAt ℂ m ζ := (hm_diff ζ hζ).differentiableAt (isOpen_ball.mem_nhds hζ)
    exact (((hfm.hasDerivAt.comp ζ hmz.hasDerivAt).sub_const _).div_const _).deriv
  have hF'0 : deriv F 0 = 1 := by
    rw [hF_deriv 0 (mem_ball_self one_pos), hm0, hm'0]
    exact div_self hds_ne
  have hF''0 : deriv (deriv F) 0 = (deriv (deriv f) z / deriv f z) * s - 2 * conj z := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hcongr : deriv F =ᶠ[𝓝 0] fun ζ => deriv f (m ζ) * deriv m ζ / (deriv f z * s) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0) fun ζ hζ => hF_deriv ζ hζ
    have hf'_at : DifferentiableAt ℂ (deriv f) (m 0) :=
      ((hf.deriv isOpen_ball) (m 0) (hm_maps h0)).differentiableAt
        (isOpen_ball.mem_nhds (hm_maps h0))
    have hm_at : DifferentiableAt ℂ m 0 := (hm_diff 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)
    have hm'_at : DifferentiableAt ℂ (deriv m) 0 :=
      ((hm_diff.deriv isOpen_ball) 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)
    have hcomp : HasDerivAt (fun ζ => deriv f (m ζ) * deriv m ζ / (deriv f z * s))
        (((deriv (deriv f) (m 0) * deriv m 0) * deriv m 0 +
          deriv f (m 0) * deriv (deriv m) 0) / (deriv f z * s)) 0 :=
      ((hf'_at.hasDerivAt.comp 0 hm_at.hasDerivAt).fun_mul hm'_at.hasDerivAt).div_const _
    rw [(hcomp.congr_of_eventuallyEq hcongr).deriv, hm0, hm'0, hm''0]
    field_simp [hfdz, hs_ne]
    ring
  have h12 : ‖deriv (deriv F) 0‖ ≤ 12 :=
    norm_deriv_deriv_zero_le_twelve_of_injOn hF_diff hF_inj hF0 hF'0
  rw [hF''0] at h12
  have htri : ‖(deriv (deriv f) z / deriv f z) * s‖ ≤ 12 + 2 * ‖z‖ := by
    calc ‖(deriv (deriv f) z / deriv f z) * s‖
        = ‖((deriv (deriv f) z / deriv f z) * s - 2 * conj z) + 2 * conj z‖ := by ring_nf
      _ ≤ ‖(deriv (deriv f) z / deriv f z) * s - 2 * conj z‖ + ‖2 * conj z‖ := norm_add_le _ _
      _ ≤ 12 + 2 * ‖z‖ := by
        rw [norm_mul, Complex.norm_conj]
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2]
        linarith
  have hs_norm : ‖s‖ = 1 - ‖z‖ ^ 2 := by
    rw [hs_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith [norm_nonneg z])]
  rw [norm_mul, hs_norm] at htri
  have hpos1 : 0 < 1 - ‖z‖ := by linarith
  have hpos2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hle1 : ‖deriv (deriv f) z / deriv f z‖ ≤ (12 + 2 * ‖z‖) / (1 - ‖z‖ ^ 2) :=
    (le_div_iff₀ hpos2).mpr htri
  have hle2 : (12 + 2 * ‖z‖) / (1 - ‖z‖ ^ 2) ≤ 14 / (1 - ‖z‖) := by
    rw [div_le_div_iff₀ hpos2 hpos1]
    nlinarith [norm_nonneg z]
  exact hle1.trans hle2

/-- **Koebe Growth Bound (derivative form)**: if `f` is holomorphic and injective on `ball 0 1`,
then `‖deriv f z‖ ≤ ‖deriv f 0‖ / (1 - ‖z‖) ^ 14` for every `z ∈ ball 0 1`. -/
theorem norm_deriv_le_koebe_growth {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hinj : InjOn f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv f z‖ ≤ ‖deriv f 0‖ / (1 - ‖z‖) ^ 14 := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set u : ℝ → ℂ := fun t => deriv f ((t : ℂ) * z)
  set ψ : ℝ → ℝ := fun t => Complex.normSq (u t) * (1 - t * ‖z‖) ^ 28
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    intro t ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [norm_nonneg z, ht.2]
  have hderiv_ψ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ
        ((2 * (conj (u t) * (deriv (deriv f) ((t : ℂ) * z) * z)).re) * (1 - t * ‖z‖) ^ 28 -
          Complex.normSq (u t) * (28 * (1 - t * ‖z‖) ^ 27 * ‖z‖)) t := by
    intro t ht
    have htz : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := hmem t ht
    have hf'_at : DifferentiableAt ℂ (deriv f) ((t : ℂ) * z) :=
      ((hf.deriv isOpen_ball) _ htz).differentiableAt (isOpen_ball.mem_nhds htz)
    have hline : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
    have hu : HasDerivAt u (deriv (deriv f) ((t : ℂ) * z) * z) t := by
      have hfd := (hf'_at.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp t hline.hasFDerivAt
      simpa [u, Function.comp_def, mul_comm] using hfd.hasDerivAt
    have hns : HasDerivAt (fun s : ℝ => Complex.normSq (u s))
        (2 * (conj (u t) * (deriv (deriv f) ((t : ℂ) * z) * z)).re) t := by
      have hre : HasDerivAt (fun s : ℝ => (u s).re)
          (deriv (deriv f) ((t : ℂ) * z) * z).re t := by
        simpa [Function.comp_def] using (Complex.reCLM.hasFDerivAt.comp t hu.hasFDerivAt).hasDerivAt
      have him : HasDerivAt (fun s : ℝ => (u s).im)
          (deriv (deriv f) ((t : ℂ) * z) * z).im t := by
        simpa [Function.comp_def] using (Complex.imCLM.hasFDerivAt.comp t hu.hasFDerivAt).hasDerivAt
      have hsq : HasDerivAt (fun s : ℝ => (u s).re * (u s).re + (u s).im * (u s).im)
          ((deriv (deriv f) ((t : ℂ) * z) * z).re * (u t).re +
            (u t).re * (deriv (deriv f) ((t : ℂ) * z) * z).re +
            ((deriv (deriv f) ((t : ℂ) * z) * z).im * (u t).im +
            (u t).im * (deriv (deriv f) ((t : ℂ) * z) * z).im)) t :=
        (hre.fun_mul hre).fun_add (him.fun_mul him)
      convert hsq using 1
      · ext s
        simp [Complex.normSq_apply]
      · simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
    have hpow : HasDerivAt (fun s : ℝ => (1 - s * ‖z‖) ^ 28)
        (-(28 * (1 - t * ‖z‖) ^ 27 * ‖z‖)) t := by
      have hlin : HasDerivAt (fun s : ℝ => 1 - s * ‖z‖) (-‖z‖) t := by
        simpa using ((hasDerivAt_id t).mul_const ‖z‖).const_sub (1 : ℝ)
      convert hlin.fun_pow 28 using 1
      ring
    convert hns.fun_mul hpow using 1
    ring
  have hanti : AntitoneOn ψ (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht => (hderiv_ψ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv_ψ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have htI : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hderiv_ψ t htI).deriv]
    have htz : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := hmem t htI
    have hpre := norm_preSchwarzian_le_fourteen_div hf hinj htz
    have htz_norm : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htI.1]
    rw [htz_norm] at hpre
    have hu_ne : u t ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hinj htz
    have h1t : 0 < 1 - t * ‖z‖ := by nlinarith [norm_nonneg z, htI.1, htI.2]
    have hre_le : (conj (u t) * (deriv (deriv f) ((t : ℂ) * z) * z)).re ≤
        ‖u t‖ ^ 2 * (14 / (1 - t * ‖z‖)) * ‖z‖ := by
      calc (conj (u t) * (deriv (deriv f) ((t : ℂ) * z) * z)).re
          ≤ ‖conj (u t) * (deriv (deriv f) ((t : ℂ) * z) * z)‖ := Complex.re_le_norm _
        _ = ‖u t‖ * (‖deriv (deriv f) ((t : ℂ) * z)‖ * ‖z‖) := by
          rw [norm_mul, norm_mul, Complex.norm_conj]
        _ = ‖u t‖ ^ 2 * ‖deriv (deriv f) ((t : ℂ) * z) / u t‖ * ‖z‖ := by
          rw [norm_div]
          field_simp [norm_ne_zero_iff.mpr hu_ne]
        _ ≤ ‖u t‖ ^ 2 * (14 / (1 - t * ‖z‖)) * ‖z‖ := by
          gcongr
    have hns_eq : Complex.normSq (u t) = ‖u t‖ ^ 2 := Complex.normSq_eq_norm_sq (u t)
    rw [hns_eq]
    have hstep : 2 * (conj (u t) * (deriv (deriv f) ((t : ℂ) * z) * z)).re * (1 - t * ‖z‖) ^ 28 ≤
        ‖u t‖ ^ 2 * (28 * (1 - t * ‖z‖) ^ 27 * ‖z‖) := by
      have hpow_eq : (1 - t * ‖z‖) ^ 28 = (1 - t * ‖z‖) * (1 - t * ‖z‖) ^ 27 := by ring
      have h1 : 2 * (conj (u t) * (deriv (deriv f) ((t : ℂ) * z) * z)).re * (1 - t * ‖z‖) ^ 28 ≤
          2 * (‖u t‖ ^ 2 * (14 / (1 - t * ‖z‖)) * ‖z‖) * (1 - t * ‖z‖) ^ 28 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre_le (by norm_num)) (by positivity)
      have h2 : 2 * (‖u t‖ ^ 2 * (14 / (1 - t * ‖z‖)) * ‖z‖) * (1 - t * ‖z‖) ^ 28 =
          ‖u t‖ ^ 2 * (28 * (1 - t * ‖z‖) ^ 27 * ‖z‖) := by
        rw [hpow_eq]
        field_simp [h1t.ne']
        ring
      linarith
    linarith
  have hle : ψ 1 ≤ ψ 0 := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp only [ψ, u, Complex.normSq_eq_norm_sq, Complex.ofReal_one, one_mul, Complex.ofReal_zero,
    zero_mul, sub_zero, one_pow, mul_one] at hle
  have hpos : 0 < (1 - ‖z‖) ^ 14 := pow_pos (by linarith) 14
  have hsq : (‖deriv f z‖ * (1 - ‖z‖) ^ 14) ^ 2 ≤ ‖deriv f 0‖ ^ 2 := by
    calc (‖deriv f z‖ * (1 - ‖z‖) ^ 14) ^ 2 = ‖deriv f z‖ ^ 2 * (1 - ‖z‖) ^ 28 := by ring
      _ ≤ ‖deriv f 0‖ ^ 2 := hle
  have hlin : ‖deriv f z‖ * (1 - ‖z‖) ^ 14 ≤ ‖deriv f 0‖ := by
    nlinarith [norm_nonneg (deriv f z), norm_nonneg (deriv f 0)]
  exact (le_div_iff₀ hpos).mpr hlin

/-- **Koebe Growth Bound (value form)**: if `f` is holomorphic and injective on `ball 0 1`, then
`‖f z - f 0‖ ≤ ‖deriv f 0‖ * ‖z‖ / (1 - ‖z‖) ^ 14` for every `z ∈ ball 0 1`. -/
theorem norm_sub_le_koebe_growth {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hinj : InjOn f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z - f 0‖ ≤ ‖deriv f 0‖ * ‖z‖ / (1 - ‖z‖) ^ 14 := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set r : ℝ := ‖z‖
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hz_lt
  have hbound : ∀ w ∈ closedBall (0 : ℂ) r, ‖deriv f w‖ ≤ ‖deriv f 0‖ / (1 - r) ^ 14 := by
    intro w hw
    have hwr : ‖w‖ ≤ r := mem_closedBall_zero_iff.mp hw
    have h1 := norm_deriv_le_koebe_growth hf hinj (hsub hw)
    have h2 : (1 - r) ^ 14 ≤ (1 - ‖w‖) ^ 14 := pow_le_pow_left₀ (by linarith) (by linarith) 14
    exact h1.trans (div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos (by linarith) 14) h2)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (hf w (hsub hw)).differentiableAt (isOpen_ball.mem_nhds (hsub hw)))
    hbound (convex_closedBall (0 : ℂ) r) (mem_closedBall_self (norm_nonneg z))
    (mem_closedBall_zero_iff.mpr le_rfl)
  simpa [sub_zero, r, mul_div_assoc', div_mul_eq_mul_div] using hmvt

/-- **Univalent local boundedness on the unit disc**: any sequence of injective holomorphic maps
on `ball 0 1` whose values at `0` are bounded and which omit a bounded sequence of values is
locally bounded on `ball 0 1`. -/
theorem isLocallyBoundedOn_ball_of_injOn_omits {F : ℕ → ℂ → ℂ} {w : ℕ → ℂ}
    (hF : ∀ k, DifferentiableOn ℂ (F k) (ball (0 : ℂ) 1))
    (hinj : ∀ k, InjOn (F k) (ball (0 : ℂ) 1))
    (homit : ∀ k, ∀ z ∈ ball (0 : ℂ) 1, F k z ≠ w k)
    {M : ℝ} (hF0 : ∀ k, ‖F k 0‖ ≤ M) (hw : ∀ k, ‖w k‖ ≤ M) :
    TauCeti.IsLocallyBoundedOn F (ball (0 : ℂ) 1) := by
  rw [TauCeti.isLocallyBoundedOn_def]
  intro K hKsub hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ _ h => h.elim⟩
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  set r : ℝ := ‖z₀‖
  have hr1 : r < 1 := mem_ball_zero_iff.mp (hKsub hz₀)
  have hM0 : 0 ≤ M := (norm_nonneg (F 0 0)).trans (hF0 0)
  refine ⟨M + 24 * M / (1 - r) ^ 14, fun k z hz => ?_⟩
  have hzr : ‖z‖ ≤ r := hmax hz
  have hdk : ‖deriv (F k) 0‖ ≤ 24 * M := by
    calc ‖deriv (F k) 0‖ ≤ 12 * ‖w k - F k 0‖ :=
          norm_deriv_zero_le_twelve_mul_dist_omitted (hF k) (hinj k) (homit k)
      _ ≤ 12 * (‖w k‖ + ‖F k 0‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ 12 * (M + M) := by gcongr; exacts [hw k, hF0 k]
      _ = 24 * M := by ring
  have hsub := norm_sub_le_koebe_growth (hF k) (hinj k) (hKsub hz)
  have h1 : ‖deriv (F k) 0‖ * ‖z‖ / (1 - ‖z‖) ^ 14 ≤ 24 * M / (1 - r) ^ 14 := by
    have hnum : ‖deriv (F k) 0‖ * ‖z‖ ≤ 24 * M := by
      have hzle1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp (hKsub hz)).le
      nlinarith [norm_nonneg (deriv (F k) 0), norm_nonneg z]
    have hden : (1 - r) ^ 14 ≤ (1 - ‖z‖) ^ 14 := pow_le_pow_left₀ (by linarith) (by linarith) 14
    exact (div_le_div_of_nonneg_right hnum (pow_nonneg (by linarith) 14)).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) 14) hden)
  calc ‖F k z‖ = ‖F k 0 + (F k z - F k 0)‖ := by ring_nf
    _ ≤ ‖F k 0‖ + ‖F k z - F k 0‖ := norm_add_le _ _
    _ ≤ M + 24 * M / (1 - r) ^ 14 := add_le_add (hF0 k) (hsub.trans h1)

end Dynamics
