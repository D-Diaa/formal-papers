module

public import PaperLib.Probability.LogSobolev.Tensorization
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Entropy

/-!
# General Lipschitz Pushforward and Independent-Sum Tensorization for Log-Sobolev Inequalities

This module removes the `ContDiff ℝ ∞` smoothness restriction from
`MeasureTheory.Measure.LogSobolevInequality.map_of_contDiff_lipschitzWith` on finite-dimensional
real normed spaces and establishes additive convolution closure under `LogSobolevInequality`:

1. **General Lipschitz pushforward covariance (`LogSobolevInequality.map_of_lipschitzWith`)**:
   combining smooth Lipschitz uniform approximation
   (`LipschitzWith.exists_contDiff_lipschitzWith_dist_lt`) on compactly supported smooth test
   functions with smooth expanding bump cutoffs (`ContDiffBump`) and smooth odd saturation
   (`smoothSat`), every `L`-Lipschitz map `φ : E → F` between finite-dimensional real Borel
   normed spaces pushes a probability measure satisfying `LogSobolevInequality μ C` (`0 ≤ C`)
   forward to `(μ.map φ).LogSobolevInequality ((L : ℝ) ^ 2 * C)`.
2. **Optimal constant inequality (`logSobolevConstant_map_le_of_lipschitzWith`)**:
   `logSobolevConstant (μ.map φ) ≤ (L : ℝ≥0∞) ^ 2 * logSobolevConstant μ`, including the
   degenerate `L = 0` point-mass case.
3. **Additive convolution and independent sums**: rescaled Hilbert product tensorization
   (`LogSobolevInequality.map_add_prod`) shows that `(μ.prod ν).map (fun p ↦ p.1 + p.2)`
   satisfies `LogSobolevInequality (C₁ + C₂)` on separable real Hilbert spaces, with immediate
   `ProbabilityTheory.IndepFun` specialization `ProbabilityTheory.IndepFun.logSobolevInequality_add`
   and optimal-constant subadditivity `logSobolevConstant_map_add_prod_le`.
4. **Folded standard Gaussian distribution**: `(ProbabilityTheory.gaussianReal 0 1).map abs`
   satisfies `LogSobolevInequality 1`.

## Main declarations

* `MeasureTheory.Measure.LogSobolevInequality.map_of_lipschitzWith`,
  `MeasureTheory.Measure.logSobolevConstant_map_le_of_lipschitzWith`.
* `MeasureTheory.Measure.LogSobolevInequality.map_add_prod`,
  `ProbabilityTheory.IndepFun.logSobolevInequality_add`,
  `MeasureTheory.Measure.logSobolevConstant_map_add_prod_le`.
* `MeasureTheory.Measure.logSobolevInequality_map_abs_gaussianReal`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal Topology

namespace MeasureTheory.Measure

section SmoothApproxAndTruncation

private lemma tendsto_entropy_of_dominated {F : Type*} [MeasurableSpace F] {ν : Measure F}
    {g : ℕ → F → ℝ} {f b₁ b₂ : F → ℝ} (hm : ∀ n, AEStronglyMeasurable (g n) ν)
    (hb₁ : Integrable b₁ ν) (hb₂ : Integrable b₂ ν)
    (h1 : ∀ n, ∀ᵐ x ∂ν, ‖g n x‖ ≤ b₁ x)
    (h2 : ∀ n, ∀ᵐ x ∂ν, ‖g n x * Real.log (g n x)‖ ≤ b₂ x)
    (ht : ∀ᵐ x ∂ν, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ ν.entropy (g n)) atTop (𝓝 (ν.entropy f)) := by
  simp_rw [Measure.entropy_def]
  exact (tendsto_integral_of_dominated_convergence b₂
      (fun n ↦ continuous_mul_log.comp_aestronglyMeasurable (hm n)) hb₂ h2
      (ht.mono fun _ hx ↦ continuous_mul_log.continuousAt.tendsto.comp hx)).sub
    (continuous_mul_log.continuousAt.tendsto.comp
      (tendsto_integral_of_dominated_convergence b₁ hm hb₁ h1 ht))

private def satBump (u : ℝ) : ℝ :=
  Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u)

private lemma satBump_apply (u : ℝ) :
    satBump u = Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u) := rfl

private lemma contDiff_satBump : ContDiff ℝ ∞ satBump :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma satBump_nonneg (u : ℝ) : 0 ≤ satBump u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma satBump_le_one (u : ℝ) : satBump u ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma satBump_even (u : ℝ) : satBump (-u) = satBump u := by
  rw [satBump_apply, satBump_apply, sub_neg_eq_add, show 2 + -u = 2 - u by ring, mul_comm]

private lemma satBump_eq_one_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) : satBump u = 1 := by
  have hle : -1 ≤ u ∧ u ≤ 1 := abs_le.mp hu
  simp [satBump_apply, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - u),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 + u)]

private def smoothSat (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, satBump u

private lemma smoothSat_apply (t : ℝ) : smoothSat t = ∫ u in (0 : ℝ)..t, satBump u := rfl

private lemma hasDerivAt_smoothSat (t : ℝ) : HasDerivAt smoothSat (satBump t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (contDiff_satBump.continuous.intervalIntegrable 0 t)
    (contDiff_satBump.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_satBump.continuous.continuousAt

private lemma contDiff_smoothSat : ContDiff ℝ ∞ smoothSat :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_smoothSat t).differentiableAt,
    by simpa [funext fun t ↦ (hasDerivAt_smoothSat t).deriv] using contDiff_satBump⟩

private lemma smoothSat_odd (t : ℝ) : smoothSat (-t) = -smoothSat t := by
  rw [smoothSat_apply, smoothSat_apply]
  have hcomp := intervalIntegral.integral_comp_neg (f := satBump) (a := (0 : ℝ)) (b := -t)
  simp only [neg_zero, neg_neg, satBump_even] at hcomp
  rw [hcomp, intervalIntegral.integral_symm]

private lemma smoothSat_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ smoothSat t :=
  intervalIntegral.integral_nonneg ht fun u _ ↦ satBump_nonneg u

private lemma smoothSat_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : smoothSat t ≤ t := by
  calc smoothSat t = ∫ u in (0 : ℝ)..t, satBump u := rfl
    _ ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht
          (contDiff_satBump.continuous.intervalIntegrable (μ := volume) 0 t)
          intervalIntegrable_const fun u _ ↦ satBump_le_one u
    _ = t := by simp

private lemma smoothSat_le_two_of_nonneg {t : ℝ} (ht : 0 ≤ t) : smoothSat t ≤ 2 := by
  rcases le_or_gt t 2 with ht2 | ht2
  · exact (smoothSat_le_self_of_nonneg ht).trans ht2
  · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (contDiff_satBump.continuous.intervalIntegrable (μ := volume) 0 2)
      (contDiff_satBump.continuous.intervalIntegrable (μ := volume) 2 t)).symm
    have hzero : ∫ u in (2 : ℝ)..t, satBump u = 0 := by
      rw [intervalIntegral.integral_of_le ht2.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        simp [satBump, Real.smoothTransition.zero_of_nonpos (by linarith [hu.1] : 2 - u ≤ 0)]
    calc smoothSat t = (∫ u in (0 : ℝ)..2, satBump u) + ∫ u in (2 : ℝ)..t, satBump u :=
          hsplit
      _ = smoothSat 2 := by rw [hzero, add_zero]; rfl
      _ ≤ 2 := smoothSat_le_self_of_nonneg zero_le_two

private lemma abs_smoothSat_le_abs (t : ℝ) : |smoothSat t| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (smoothSat_nonneg_of_nonneg ht), abs_of_nonneg ht]
    exact smoothSat_le_self_of_nonneg ht
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    rw [show smoothSat t = -smoothSat (-t) by rw [smoothSat_odd, neg_neg], abs_neg,
      abs_of_nonneg (smoothSat_nonneg_of_nonneg hnt), abs_of_nonpos ht]
    exact smoothSat_le_self_of_nonneg hnt

private lemma abs_smoothSat_le_two (t : ℝ) : |smoothSat t| ≤ 2 := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (smoothSat_nonneg_of_nonneg ht)]
    exact smoothSat_le_two_of_nonneg ht
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    rw [show smoothSat t = -smoothSat (-t) by rw [smoothSat_odd, neg_neg], abs_neg,
      abs_of_nonneg (smoothSat_nonneg_of_nonneg hnt)]
    exact smoothSat_le_two_of_nonneg hnt

private lemma smoothSat_eq_self_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : smoothSat t = t := by
  rw [smoothSat_apply, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
  · simp
  · intro u hu
    have habsu : |u| ≤ 1 := by
      rcases le_total 0 t with ht0 | ht0
      · rw [uIcc_of_le ht0] at hu
        exact abs_le.mpr ⟨by linarith [hu.1], hu.2.trans (abs_le.mp ht).2⟩
      · rw [uIcc_of_ge ht0] at hu
        exact abs_le.mpr ⟨(abs_le.mp ht).1.trans hu.1, by linarith [hu.2]⟩
    exact satBump_eq_one_of_abs_le_one habsu

private def truncSat {F : Type*} (f : F → ℝ) (n : ℕ) (x : F) : ℝ :=
  ((n : ℝ) + 1) * smoothSat (f x / ((n : ℝ) + 1))

private lemma contDiff_truncSat {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ ∞ (truncSat f n) :=
  contDiff_const.mul (contDiff_smoothSat.comp (hf.div_const ((n : ℝ) + 1)))

private lemma abs_truncSat_le_mul {F : Type*} (f : F → ℝ) (n : ℕ) (x : F) :
    |truncSat f n x| ≤ 2 * ((n : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  dsimp only [truncSat]
  rw [abs_mul, abs_of_pos hn_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_smoothSat_le_two _) hn_pos.le

private lemma abs_truncSat_le_abs {F : Type*} (f : F → ℝ) (n : ℕ) (x : F) :
    |truncSat f n x| ≤ |f x| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  dsimp only [truncSat]
  rw [abs_mul, abs_of_pos hn_pos]
  calc ((n : ℝ) + 1) * |smoothSat (f x / ((n : ℝ) + 1))|
      ≤ ((n : ℝ) + 1) * |f x / ((n : ℝ) + 1)| :=
        mul_le_mul_of_nonneg_left (abs_smoothSat_le_abs _) hn_pos.le
    _ = |f x| := by rw [abs_div, abs_of_pos hn_pos, mul_div_cancel₀ _ hn_pos.ne']

private lemma norm_fderiv_truncSat_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : F) :
    ‖fderiv ℝ (truncSat f n) x‖ ≤ ‖fderiv ℝ f x‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let α : F → ℝ := (((n : ℝ) + 1)⁻¹ : ℝ) • f
  have hfd_at : DifferentiableAt ℝ f x := (hf.differentiable (by simp)).differentiableAt
  have hα_diff : DifferentiableAt ℝ α x := hfd_at.const_smul (((n : ℝ) + 1)⁻¹ : ℝ)
  have hd1 : DifferentiableAt ℝ (smoothSat ∘ α) x :=
    (contDiff_smoothSat.differentiable (by simp)).differentiableAt.comp x hα_diff
  have heq : truncSat f n = ((n : ℝ) + 1) • (smoothSat ∘ α) := by
    ext y; simp [truncSat, α, div_eq_inv_mul]
  have hsat_fderiv : fderiv ℝ smoothSat (α x) =
      satBump (α x) • ContinuousLinearMap.id ℝ ℝ := by
    rw [(hasDerivAt_smoothSat (α x)).hasFDerivAt.fderiv]
    exact ContinuousLinearMap.ext_ring (by simp)
  rw [heq, fderiv_const_smul hd1, fderiv_comp x
      ((contDiff_smoothSat.differentiable (by simp)).differentiableAt) hα_diff,
    hsat_fderiv, show α = (((n : ℝ) + 1)⁻¹ : ℝ) • f from rfl, fderiv_const_smul hfd_at,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg hn_pos.le, Real.norm_of_nonneg (satBump_nonneg _),
    Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hcancel : ((n : ℝ) + 1) * (satBump ((((n : ℝ) + 1)⁻¹ • f) x) *
      (((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ f x‖)) =
      satBump ((((n : ℝ) + 1)⁻¹ • f) x) * ‖fderiv ℝ f x‖ := by
    field_simp [hn_pos.ne']
  rw [hcancel]
  exact (mul_le_mul_of_nonneg_right (satBump_le_one _) (norm_nonneg _)).trans_eq (one_mul _)

private lemma abs_mul_log_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |a * Real.log a| ≤ |b * Real.log b| + 1 := by
  rcases le_or_gt a 1 with ha1 | ha1
  · have habs : |a * Real.log a| ≤ 1 := abs_le.mpr
      ⟨by linarith [Real.self_sub_one_le_mul_log ha],
        (mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos ha ha1)).trans zero_le_one⟩
    linarith [abs_nonneg (b * Real.log b)]
  · rw [abs_of_nonneg (mul_nonneg ha (Real.log_nonneg ha1.le)),
      abs_of_nonneg (mul_nonneg (ha.trans hab) (Real.log_nonneg (ha1.trans_le hab).le))]
    have hmono := mul_le_mul hab (Real.log_le_log (zero_lt_one.trans ha1) hab)
      (Real.log_nonneg ha1.le) (ha.trans hab)
    linarith

end SmoothApproxAndTruncation

section LipschitzPushforward

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

private lemma entropy_sq_le_map_of_hasCompactSupport {μ : Measure E} [IsProbabilityMeasure μ]
    {C : ℝ} (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C)
    {φ : E → F} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    {u : F → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    (μ.map φ).entropy (fun y ↦ u y ^ 2) ≤
      2 * ((L : ℝ) ^ 2 * C) * ∫ y, ‖fderiv ℝ u y‖ ^ 2 ∂(μ.map φ) := by
  obtain ⟨M, hM⟩ := huc.exists_bound_of_continuous hu.continuous
  obtain ⟨M₁, hM₁⟩ := (huc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hu.continuous_fderiv (by simp))
  have hM' (y : F) : |u y| ≤ M := by simpa [Real.norm_eq_abs] using hM y
  have hε (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose gn hgns hgnL hgnφ using fun n ↦ hφ.exists_contDiff_lipschitzWith_dist_lt (hε n)
  have hstep (n : ℕ) :
      μ.entropy (fun x ↦ u (gn n x) ^ 2) ≤
        2 * ((L : ℝ) ^ 2 * C) * ∫ x, ‖fderiv ℝ u (gn n x)‖ ^ 2 ∂μ := by
    have hgn_lsi := hLSI.map_of_contDiff_lipschitzWith hC (hgns n) (hgnL n)
    have hgn_m : Measurable (gn n) := (hgns n).continuous.measurable
    have hu_df : MemLp (fun y ↦ ‖fderiv ℝ u y‖) 2 (μ.map (gn n)) :=
      MemLp.of_bound (hu.continuous_fderiv (by simp)).norm.aestronglyMeasurable M₁
        (.of_forall fun y ↦ by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM₁ y)
    have hu_sq : Integrable (fun y ↦ u y ^ 2) (μ.map (gn n)) :=
      Integrable.of_bound (hu.continuous.pow 2).aestronglyMeasurable (M ^ 2)
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM' y) 2)
    have hu_sqlog : Integrable (fun y ↦ u y ^ 2 * Real.log (u y ^ 2)) (μ.map (gn n)) := by
      obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M ^ 2)).exists_bound_of_continuousOn
        continuous_mul_log.continuousOn
      exact Integrable.of_bound
        (continuous_mul_log.comp_aestronglyMeasurable
          (hu.continuous.pow 2).aestronglyMeasurable) K
        (.of_forall fun y ↦ hK _ ⟨sq_nonneg _, by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM' y) 2⟩)
    have happly := hgn_lsi.apply u hu hu_df hu_sq hu_sqlog
    rw [Measure.entropy_map_of_aestronglyMeasurable hgn_m.aemeasurable
        hu_sq.aestronglyMeasurable hu_sqlog.aestronglyMeasurable] at happly
    rw [integral_map hgn_m.aemeasurable hu_df.integrable_sq.aestronglyMeasurable] at happly
    exact happly
  have hgn_tend (x : E) : Tendsto (fun n ↦ gn n x) atTop (𝓝 (φ x)) := by
    apply tendsto_iff_dist_tendsto_zero.2
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hgnφ n x).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M ^ 2)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  have hlim_ent : Tendsto (fun n ↦ μ.entropy (fun x ↦ u (gn n x) ^ 2)) atTop
      (𝓝 (μ.entropy (fun x ↦ u (φ x) ^ 2))) :=
    tendsto_entropy_of_dominated
      (fun n ↦ ((hu.continuous.comp (hgns n).continuous).pow 2).aestronglyMeasurable)
      (integrable_const (M ^ 2)) (integrable_const K)
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM' _) 2)
      (fun n ↦ .of_forall fun x ↦ hK _ ⟨sq_nonneg _, by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM' _) 2⟩)
      (.of_forall fun x ↦ ((hu.continuous.tendsto _).comp (hgn_tend x)).pow 2)
  have hlim_en : Tendsto (fun n ↦ ∫ x, ‖fderiv ℝ u (gn n x)‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖fderiv ℝ u (φ x)‖ ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M₁ ^ 2)
      (fun n ↦ (((hu.continuous_fderiv (by simp)).comp
        (hgns n).continuous).norm.pow 2).aestronglyMeasurable)
      (integrable_const (M₁ ^ 2))
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hM₁ _) 2)
      (.of_forall fun x ↦
        (((hu.continuous_fderiv (by simp)).norm.tendsto _).comp (hgn_tend x)).pow 2)
  have hle := le_of_tendsto_of_tendsto' hlim_ent
    (hlim_en.const_mul (2 * ((L : ℝ) ^ 2 * C))) hstep
  have hφm : Measurable φ := hφ.continuous.measurable
  have hu_sq_φ : Integrable (fun y ↦ u y ^ 2) (μ.map φ) :=
    Integrable.of_bound (hu.continuous.pow 2).aestronglyMeasurable (M ^ 2)
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM' y) 2)
  have hu_sqlog_φ : Integrable (fun y ↦ u y ^ 2 * Real.log (u y ^ 2)) (μ.map φ) :=
    Integrable.of_bound
      (continuous_mul_log.comp_aestronglyMeasurable (hu.continuous.pow 2).aestronglyMeasurable) K
      (.of_forall fun y ↦ hK _ ⟨sq_nonneg _, by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM' y) 2⟩)
  have hu_df_φ : AEStronglyMeasurable (fun y ↦ ‖fderiv ℝ u y‖ ^ 2) (μ.map φ) :=
    ((hu.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable
  rw [Measure.entropy_map_of_aestronglyMeasurable hφm.aemeasurable
      hu_sq_φ.aestronglyMeasurable hu_sqlog_φ.aestronglyMeasurable,
    integral_map hφm.aemeasurable hu_df_φ]
  exact hle

private lemma entropy_sq_le_map_of_bdd {μ : Measure E} [IsProbabilityMeasure μ]
    {C : ℝ} (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C)
    {φ : E → F} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    {g : F → ℝ} (hg : ContDiff ℝ ∞ g) {M : ℝ} (hM : ∀ y, |g y| ≤ M)
    (hdg : MemLp (fun y ↦ ‖fderiv ℝ g y‖) 2 (μ.map φ)) :
    (μ.map φ).entropy (fun y ↦ g y ^ 2) ≤
      2 * ((L : ℝ) ^ 2 * C) * ∫ y, ‖fderiv ℝ g y‖ ^ 2 ∂(μ.map φ) := by
  let χ : ContDiffBump (0 : F) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχc : ContDiff ℝ ∞ (χ : F → ℝ) := χ.contDiff
  obtain ⟨D, hD⟩ := (χ.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hχc.continuous_fderiv (by simp))
  let u : ℕ → F → ℝ := fun n y ↦ χ (((n : ℝ) + 1)⁻¹ • y) * g y
  have hu_smooth (n : ℕ) : ContDiff ℝ ∞ (u n) :=
    (hχc.comp (contDiff_const.smul contDiff_id)).mul hg
  have hu_cs (n : ℕ) : HasCompactSupport (u n) :=
    (χ.hasCompactSupport.comp_smul (by positivity : ((n : ℝ) + 1)⁻¹ ≠ 0)).mul_right
  have hu_bdd (n : ℕ) (y : F) : |u n y| ≤ M := by
    rw [abs_mul, abs_of_nonneg (χ.nonneg' _)]
    exact (mul_le_mul χ.le_one (hM y) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hu_tend (y : F) : Tendsto (fun n ↦ u n y) atTop (𝓝 (g y)) := by
    refine tendsto_const_nhds.congr' ?_
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • y) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const y
    filter_upwards [ht.eventually (Metric.closedBall_mem_nhds (0 : F) one_pos)] with n hn
    simp [u, χ.one_of_mem_closedBall hn]
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M ^ 2)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  have hlim_ent : Tendsto (fun n ↦ (μ.map φ).entropy (fun y ↦ u n y ^ 2)) atTop
      (𝓝 ((μ.map φ).entropy (fun y ↦ g y ^ 2))) :=
    tendsto_entropy_of_dominated
      (fun n ↦ ((hu_smooth n).continuous.pow 2).aestronglyMeasurable)
      (integrable_const (M ^ 2)) (integrable_const K)
      (fun n ↦ .of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd n y) 2)
      (fun n ↦ .of_forall fun y ↦ hK _ ⟨sq_nonneg _, by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd n y) 2⟩)
      (.of_forall fun y ↦ (hu_tend y).pow 2)
  have hdu_bound (n : ℕ) (y : F) :
      ‖fderiv ℝ (u n) y‖ ≤ D * M + ‖fderiv ℝ g y‖ := by
    have hsc : HasFDerivAt (fun z : F ↦ ((n : ℝ) + 1)⁻¹ • z)
        (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ F) y :=
      (hasFDerivAt_id y).const_smul (((n : ℝ) + 1)⁻¹)
    have hχfd : HasFDerivAt (fun z : F ↦ χ (((n : ℝ) + 1)⁻¹ • z))
        ((fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • y)).comp
          (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ F)) y :=
      (hχc.differentiable (by simp) _).hasFDerivAt.comp y hsc
    have hfd_eq : fderiv ℝ (u n) y =
        ((χ (((n : ℝ) + 1)⁻¹ • y)) • fderiv ℝ g y) +
          (g y • ((fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • y)).comp
            (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ F))) :=
      (hχfd.mul (hg.differentiable (by simp) y).hasFDerivAt).fderiv
    have hinv : |((n : ℝ) + 1)⁻¹| ≤ 1 := by
      rw [abs_of_pos (by positivity), inv_le_one₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have ht1 : ‖χ (((n : ℝ) + 1)⁻¹ • y) • fderiv ℝ g y‖ ≤ ‖fderiv ℝ g y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ.nonneg' _)]
      exact (mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg _)).trans_eq (one_mul _)
    have ht2 : ‖g y • ((fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • y)).comp
        (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ F))‖ ≤ D * M := by
      rw [norm_smul, Real.norm_eq_abs]
      have hcomp_le :
          ‖(fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • y)).comp
            (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ F)‖ ≤ D := by
        calc ‖(fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • y)).comp
                (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ F)‖
            ≤ ‖fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • y)‖ *
                ‖((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ F‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ D * 1 := mul_le_mul (hD _)
              (by rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul_of_nonneg_right hinv
                (norm_nonneg _)).trans (mul_le_of_le_one_right zero_le_one
                  ContinuousLinearMap.norm_id_le))
              (norm_nonneg _) ((norm_nonneg _).trans (hD 0))
          _ = D := mul_one D
      calc |g y| * ‖(fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • y)).comp
              (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ F)‖
          ≤ M * D := mul_le_mul (hM y) hcomp_le (norm_nonneg _) ((abs_nonneg _).trans (hM 0))
        _ = D * M := mul_comm M D
    rw [hfd_eq, add_comm]
    exact (norm_add_le _ _).trans (add_le_add ht2 ht1)
  have hdu_tend (y : F) :
      Tendsto (fun n ↦ ‖fderiv ℝ (u n) y‖ ^ 2) atTop (𝓝 (‖fderiv ℝ g y‖ ^ 2)) := by
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • y) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const y
    refine Tendsto.pow (Tendsto.norm (tendsto_const_nhds.congr' ?_)) 2
    filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : F) one_pos)] with n hn
    have hnbd : u n =ᶠ[𝓝 y] g := by
      have hpre : ((fun z : F ↦ ((n : ℝ) + 1)⁻¹ • z) ⁻¹' Metric.ball (0 : F) 1) ∈ 𝓝 y :=
        (continuous_const_smul (((n : ℝ) + 1)⁻¹)).continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds hn)
      filter_upwards [hpre] with z hz
      simp [u, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
    exact (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hnbd).symm
  have hlim_en : Tendsto (fun n ↦ ∫ y, ‖fderiv ℝ (u n) y‖ ^ 2 ∂(μ.map φ)) atTop
      (𝓝 (∫ y, ‖fderiv ℝ g y‖ ^ 2 ∂(μ.map φ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ 2 * (D * M) ^ 2 + 2 * ‖fderiv ℝ g y‖ ^ 2)
      (fun n ↦ (((hu_smooth n).continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable)
      ((integrable_const _).add (hdg.integrable_sq.const_mul 2))
      (fun n ↦ .of_forall fun y ↦ ?_) (.of_forall hdu_tend)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hdu_bound n y) 2
    nlinarith [sq_nonneg (D * M - ‖fderiv ℝ g y‖)]
  exact le_of_tendsto_of_tendsto' hlim_ent
    (hlim_en.const_mul (2 * ((L : ℝ) ^ 2 * C)))
    fun n ↦ entropy_sq_le_map_of_hasCompactSupport hLSI hC hφ (hu_smooth n) (hu_cs n)

/-- **General Lipschitz pushforward covariance for logarithmic Sobolev inequalities**: pushing a
probability measure `μ` satisfying `LogSobolevInequality μ C` (`0 ≤ C`) forward along any
`L`-Lipschitz map `φ : E → F` between finite-dimensional real Borel normed spaces yields
`LogSobolevInequality (μ.map φ) ((L : ℝ) ^ 2 * C)`. -/
theorem LogSobolevInequality.map_of_lipschitzWith {μ : Measure E} [IsProbabilityMeasure μ]
    {C : ℝ} (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C)
    {φ : E → F} {L : ℝ≥0} (hφ : LipschitzWith L φ) :
    (μ.map φ).LogSobolevInequality ((L : ℝ) ^ 2 * C) := by
  rw [LogSobolevInequality_def]
  intro f hf hdf hf2 hf2log
  let g : ℕ → F → ℝ := fun n y ↦ truncSat f n y
  have hg_smooth (n : ℕ) : ContDiff ℝ ∞ (g n) := contDiff_truncSat hf n
  have hg_bdd (n : ℕ) (y : F) : |g n y| ≤ 2 * ((n : ℝ) + 1) := abs_truncSat_le_mul f n y
  have hg_abs_le (n : ℕ) (y : F) : |g n y| ≤ |f y| := abs_truncSat_le_abs f n y
  have hgn_tend (y : F) : Tendsto (fun n ↦ g n y) atTop (𝓝 (f y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|f y|⌉₊] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have habs : |f y / ((n : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos hnpos, div_le_one hnpos]
      linarith [(Nat.le_ceil |f y|).trans (Nat.cast_le.mpr hn)]
    dsimp only [g, truncSat]
    rw [smoothSat_eq_self_of_abs_le_one habs, mul_div_cancel₀ _ hnpos.ne']
  have hstep (n : ℕ) :
      (μ.map φ).entropy (fun y ↦ g n y ^ 2) ≤
        2 * ((L : ℝ) ^ 2 * C) * ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂(μ.map φ) := by
    have hdg_n : MemLp (fun y ↦ ‖fderiv ℝ (g n) y‖) 2 (μ.map φ) :=
      hdf.mono' ((hg_smooth n).continuous_fderiv (by simp)).norm.aestronglyMeasurable
        (.of_forall fun y ↦ by
          simpa only [Real.norm_of_nonneg (norm_nonneg _)] using norm_fderiv_truncSat_le hf n y)
    calc (μ.map φ).entropy (fun y ↦ g n y ^ 2)
          ≤ 2 * ((L : ℝ) ^ 2 * C) * ∫ y, ‖fderiv ℝ (g n) y‖ ^ 2 ∂(μ.map φ) :=
            entropy_sq_le_map_of_bdd hLSI hC hφ (hg_smooth n) (hg_bdd n) hdg_n
      _ ≤ 2 * ((L : ℝ) ^ 2 * C) * ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂(μ.map φ) :=
            mul_le_mul_of_nonneg_left
              (integral_mono hdg_n.integrable_sq hdf.integrable_sq fun y ↦
                pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_truncSat_le hf n y) 2)
              (by positivity)
  have hlim_ent : Tendsto (fun n ↦ (μ.map φ).entropy (fun y ↦ g n y ^ 2)) atTop
      (𝓝 ((μ.map φ).entropy (fun y ↦ f y ^ 2))) :=
    tendsto_entropy_of_dominated
      (fun n ↦ ((hg_smooth n).continuous.pow 2).aestronglyMeasurable) hf2
      (hf2log.abs.add (integrable_const 1))
      (fun n ↦ .of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (f y)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_abs_le n y) 2)
      (fun n ↦ .of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        exact abs_mul_log_le_of_le (sq_nonneg _) (by
          rw [← sq_abs, ← sq_abs (f y)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg_abs_le n y) 2))
      (.of_forall fun y ↦ (hgn_tend y).pow 2)
  exact le_of_tendsto hlim_ent (.of_forall hstep)

/-- **Optimal logarithmic Sobolev constant under Lipschitz pushforward**: for every `L`-Lipschitz
map `φ : E → F` between finite-dimensional real Borel normed spaces and every probability measure
`μ` on `E`, `logSobolevConstant (μ.map φ) ≤ (L : ℝ≥0∞) ^ 2 * logSobolevConstant μ`. -/
theorem logSobolevConstant_map_le_of_lipschitzWith (μ : Measure E) [IsProbabilityMeasure μ]
    {φ : E → F} {L : ℝ≥0} (hφ : LipschitzWith L φ) :
    logSobolevConstant (μ.map φ) ≤ (L : ℝ≥0∞) ^ 2 * logSobolevConstant μ := by
  rcases eq_or_ne L 0 with rfl | hL
  · have : Nonempty E := Measure.nonempty_of_neZero μ
    obtain ⟨x₀⟩ := this
    have hconst : φ = fun _ ↦ φ x₀ := funext fun x ↦ by
      have h0 : dist (φ x) (φ x₀) ≤ 0 := by
        simpa using hφ.dist_le_mul x x₀
      exact dist_le_zero.mp h0
    rw [hconst, Measure.map_const, measure_univ, one_smul, logSobolevConstant_dirac]
    simp
  · by_cases htop : logSobolevConstant μ = ⊤
    · have hL2 : ((L : ℝ≥0∞) ^ 2) ≠ 0 := pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr hL)
      rw [htop, ENNReal.mul_top hL2]
      exact le_top
    · let c : ℝ≥0 := (logSobolevConstant μ).toNNReal
      have hc : (c : ℝ≥0∞) = logSobolevConstant μ := ENNReal.coe_toNNReal htop
      have hμ_lsi : μ.LogSobolevInequality c := logSobolevConstant_le_iff.mp hc.symm.le
      have hmap := (hμ_lsi.map_of_lipschitzWith c.coe_nonneg hφ).logSobolevConstant_le
        (C := L ^ 2 * c)
      simpa only [ENNReal.coe_mul, ENNReal.coe_pow, hc] using hmap

end LipschitzPushforward

section AdditiveConvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Additive convolution of logarithmic Sobolev inequalities**: if `μ` and `ν` are probability
measures on a separable real Hilbert space `E` satisfying `LogSobolevInequality` with nonnegative
constants `C₁` and `C₂`, then `(μ.prod ν).map (fun p : E × E ↦ p.1 + p.2)` satisfies
`LogSobolevInequality` with constant `C₁ + C₂`. -/
theorem LogSobolevInequality.map_add_prod {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {C₁ C₂ : ℝ} (hμ : μ.LogSobolevInequality C₁) (hC₁ : 0 ≤ C₁)
    (hν : ν.LogSobolevInequality C₂) (hC₂ : 0 ≤ C₂) :
    ((μ.prod ν).map (fun p : E × E ↦ p.1 + p.2)).LogSobolevInequality (C₁ + C₂) := by
  have hc_pos : ∀ ε : ℝ, 0 < ε →
      ((μ.prod ν).map (fun p : E × E ↦ p.1 + p.2)).LogSobolevInequality (C₁ + C₂ + 2 * ε) := by
    intro ε hε
    let D₁ : ℝ := C₁ + ε
    let D₂ : ℝ := C₂ + ε
    have hD₁ : 0 < D₁ := by positivity
    have hD₂ : 0 < D₂ := by positivity
    let a₁ : ℝ := √D₁
    let a₂ : ℝ := √D₂
    have ha₁ : 0 < a₁ := Real.sqrt_pos.mpr hD₁
    have ha₂ : 0 < a₂ := Real.sqrt_pos.mpr hD₂
    let μ₀ : Measure E := μ.map (fun x : E ↦ a₁⁻¹ • x)
    let ν₀ : Measure E := ν.map (fun x : E ↦ a₂⁻¹ • x)
    have hμ₀_prob : IsProbabilityMeasure μ₀ :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_const_smul _).aemeasurable).mpr inferInstance
    have hν₀_prob : IsProbabilityMeasure ν₀ :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_const_smul _).aemeasurable).mpr inferInstance
    have hμ₀_lsi : μ₀.LogSobolevInequality 1 := by
      have hs := (hμ.mono (by linarith : C₁ ≤ D₁)).map_smul (a := a₁⁻¹)
      have hconst : (a₁⁻¹) ^ 2 * D₁ = 1 := by
        rw [inv_pow, Real.sq_sqrt hD₁.le, inv_mul_cancel₀ hD₁.ne']
      rwa [hconst] at hs
    have hν₀_lsi : ν₀.LogSobolevInequality 1 := by
      have hs := (hν.mono (by linarith : C₂ ≤ D₂)).map_smul (a := a₂⁻¹)
      have hconst : (a₂⁻¹) ^ 2 * D₂ = 1 := by
        rw [inv_pow, Real.sq_sqrt hD₂.le, inv_mul_cancel₀ hD₂.ne']
      rwa [hconst] at hs
    let ρ : Fin 2 → Measure E := ![μ₀, ν₀]
    have hρ_prob : ∀ i, IsProbabilityMeasure (ρ i) := fun i ↦ by fin_cases i <;> assumption
    have hpi_lsi : ((Measure.pi ρ).map (WithLp.toLp 2)).LogSobolevInequality (1 : ℝ≥0) :=
      LogSobolevInequality.piLp ρ 1 fun i ↦ by fin_cases i <;> assumption
    let T : PiLp 2 (fun _ : Fin 2 ↦ E) →L[ℝ] E :=
      a₁ • (PiLp.proj 2 (fun _ : Fin 2 ↦ E) 0) + a₂ • (PiLp.proj 2 (fun _ : Fin 2 ↦ E) 1)
    have hT_norm : ‖T‖ ≤ √(D₁ + D₂) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun z ↦ ?_
      have hle1 : ‖T z‖ ≤ a₁ * ‖z 0‖ + a₂ * ‖z 1‖ := by
        calc ‖T z‖ = ‖a₁ • z 0 + a₂ • z 1‖ := by simp [T]
          _ ≤ ‖a₁ • z 0‖ + ‖a₂ • z 1‖ := norm_add_le _ _
          _ = a₁ * ‖z 0‖ + a₂ * ‖z 1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha₁.le, Real.norm_of_nonneg ha₂.le]
      have ha_sq : a₁ ^ 2 + a₂ ^ 2 = D₁ + D₂ := by
        rw [Real.sq_sqrt hD₁.le, Real.sq_sqrt hD₂.le]
      have hz_sq : ‖z‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
        simpa [Fin.sum_univ_two] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ E) z
      have hsq : (a₁ * ‖z 0‖ + a₂ * ‖z 1‖) ^ 2 ≤ (D₁ + D₂) * ‖z‖ ^ 2 := by
        rw [← ha_sq, hz_sq]
        nlinarith [sq_nonneg (a₁ * ‖z 1‖ - a₂ * ‖z 0‖)]
      have hmul : (a₁ * ‖z 0‖ + a₂ * ‖z 1‖) ^ 2 ≤ (√(D₁ + D₂) * ‖z‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hsq
      exact hle1.trans (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hmul)
    have hT_lsi := hpi_lsi.map_continuousLinearMap zero_le_one T
    have hT_const : ‖T‖ ^ 2 * 1 ≤ C₁ + C₂ + 2 * ε := by
      have hle2 : ‖T‖ ^ 2 ≤ (√(D₁ + D₂)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hT_norm 2
      rw [Real.sq_sqrt (by positivity)] at hle2
      linarith
    have hmap_eq : (((Measure.pi ρ).map (WithLp.toLp 2)).map T) =
        (μ.prod ν).map (fun p : E × E ↦ p.1 + p.2) := by
      have hmp : MeasurePreserving (fun x : Fin 2 → E ↦ (x 0, x 1)) (Measure.pi ρ)
          (μ₀.prod ν₀) := by
        simpa [ρ] using measurePreserving_piFinTwo (fun i ↦ ρ i)
      have hprod : μ₀.prod ν₀ =
          (μ.prod ν).map (fun p : E × E ↦ (a₁⁻¹ • p.1, a₂⁻¹ • p.2)) := by
        dsimp only [μ₀, ν₀]
        exact Measure.map_prod_map μ ν (measurable_const_smul _) (measurable_const_smul _)
      rw [Measure.map_map T.continuous.measurable (WithLp.measurable_toLp 2 _)]
      have hcomp1 : (T ∘ (WithLp.toLp 2 : (Fin 2 → E) → PiLp 2 (fun _ : Fin 2 ↦ E))) =
          (fun p : E × E ↦ a₁ • p.1 + a₂ • p.2) ∘ (fun x : Fin 2 → E ↦ (x 0, x 1)) := by
        ext x; simp [T]
      rw [hcomp1, ← Measure.map_map (by fun_prop) (by fun_prop), hmp.map_eq, hprod,
        Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      ext p
      simp [smul_smul, mul_inv_cancel₀ ha₁.ne', mul_inv_cancel₀ ha₂.ne']
    rw [hmap_eq] at hT_lsi
    exact hT_lsi.mono hT_const
  let c : ℝ≥0 := ⟨C₁ + C₂, add_nonneg hC₁ hC₂⟩
  have hconst_le : logSobolevConstant ((μ.prod ν).map (fun p : E × E ↦ p.1 + p.2)) ≤
      (c : ℝ≥0∞) := by
    rw [logSobolevConstant_le_iff]
    exact (LogSobolevInequality_def _ _).mpr fun f hf hdf hf2 hf2log ↦ by
      have hbound (n : ℕ) :
          ((μ.prod ν).map (fun p : E × E ↦ p.1 + p.2)).entropy (fun x ↦ f x ^ 2) ≤
            2 * (C₁ + C₂ + 2 * (1 / ((n : ℝ) + 1))) *
              ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂((μ.prod ν).map (fun p : E × E ↦ p.1 + p.2)) :=
        (hc_pos _ (by positivity)).apply f hf hdf hf2 hf2log
      have htend : Tendsto (fun n : ℕ ↦ 2 * (C₁ + C₂ + 2 * (1 / ((n : ℝ) + 1))) *
          ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂((μ.prod ν).map (fun p : E × E ↦ p.1 + p.2)))
          atTop (𝓝 (2 * (C₁ + C₂) *
            ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂((μ.prod ν).map (fun p : E × E ↦ p.1 + p.2)))) := by
        simpa using ((((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).const_add
          (C₁ + C₂)).const_mul 2).mul_const
          (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂((μ.prod ν).map (fun p : E × E ↦ p.1 + p.2)))
      exact show _ ≤ 2 * (c : ℝ) * _ from
        (ge_of_tendsto' htend hbound).trans_eq (by dsimp only [c]; norm_cast)
  exact logSobolevConstant_le_iff.mp hconst_le

/-- **Optimal logarithmic Sobolev constant under additive convolution**: on a separable real
Hilbert space `E`, `logSobolevConstant ((μ.prod ν).map (fun p ↦ p.1 + p.2)) ≤
logSobolevConstant μ + logSobolevConstant ν`. -/
theorem logSobolevConstant_map_add_prod_le (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    logSobolevConstant ((μ.prod ν).map (fun p : E × E ↦ p.1 + p.2)) ≤
      logSobolevConstant μ + logSobolevConstant ν := by
  by_cases hμ : logSobolevConstant μ = ⊤
  · simp [hμ]
  by_cases hν : logSobolevConstant ν = ⊤
  · simp [hν]
  let c₁ : ℝ≥0 := (logSobolevConstant μ).toNNReal
  let c₂ : ℝ≥0 := (logSobolevConstant ν).toNNReal
  have hc₁ : (c₁ : ℝ≥0∞) = logSobolevConstant μ := ENNReal.coe_toNNReal hμ
  have hc₂ : (c₂ : ℝ≥0∞) = logSobolevConstant ν := ENNReal.coe_toNNReal hν
  have hμ_lsi : μ.LogSobolevInequality c₁ := logSobolevConstant_le_iff.mp hc₁.symm.le
  have hν_lsi : ν.LogSobolevInequality c₂ := logSobolevConstant_le_iff.mp hc₂.symm.le
  have hadd := (hμ_lsi.map_add_prod c₁.coe_nonneg hν_lsi c₂.coe_nonneg).logSobolevConstant_le
    (C := c₁ + c₂)
  rw [ENNReal.coe_add, hc₁, hc₂] at hadd
  exact hadd

end AdditiveConvolution

end MeasureTheory.Measure

namespace ProbabilityTheory

/-- **Independent sum of logarithmic Sobolev random vectors**: if `X` and `Y` are independent
random vectors valued in a separable real Hilbert space `E` whose laws satisfy
`LogSobolevInequality` with nonnegative constants `C₁` and `C₂`, then the law of `X + Y`
satisfies `LogSobolevInequality` with constant `C₁ + C₂`. -/
theorem IndepFun.logSobolevInequality_add {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X Y : Ω → E} (hXY : IndepFun X Y P) (hXm : AEMeasurable X P) (hYm : AEMeasurable Y P)
    {C₁ C₂ : ℝ} (hX : (P.map X).LogSobolevInequality C₁) (hC₁ : 0 ≤ C₁)
    (hY : (P.map Y).LogSobolevInequality C₂) (hC₂ : 0 ≤ C₂) :
    (P.map (fun w ↦ X w + Y w)).LogSobolevInequality (C₁ + C₂) := by
  have hprod : P.map (fun w ↦ (X w, Y w)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXm hYm).mp hXY
  have hcomp : P.map (fun w ↦ X w + Y w) =
      ((P.map X).prod (P.map Y)).map (fun p : E × E ↦ p.1 + p.2) := by
    rw [← hprod, AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable (hXm.prodMk hYm)]
    rfl
  rw [hcomp]
  exact hX.map_add_prod hC₁ hY hC₂

end ProbabilityTheory

namespace MeasureTheory.Measure

/-- **Folded standard Gaussian distribution**: pushing `gaussianReal 0 1` forward along `abs`
(which is `1`-Lipschitz and fails differentiability at `0`) preserves `LogSobolevInequality 1`. -/
theorem logSobolevInequality_map_abs_gaussianReal :
    ((ProbabilityTheory.gaussianReal 0 1).map (abs : ℝ → ℝ)).LogSobolevInequality 1 := by
  have hLip : LipschitzWith 1 (abs : ℝ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le x y
  simpa only [NNReal.coe_one, one_pow, one_mul] using
    (ProbabilityTheory.logSobolevInequality_gaussianReal_zero_one).map_of_lipschitzWith
      zero_le_one hLip

end MeasureTheory.Measure
