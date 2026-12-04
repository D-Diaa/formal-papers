module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Integral.Entropy

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Compact-Support Reduction and Hubbard–Stratonovich Gaussian Convolution

This module provides two foundational building blocks for Gaussian-convolution logarithmic Sobolev
inequalities on finite-dimensional Euclidean spaces under standard Lean axioms:

1. **Compact-support `C¹` reduction**
   (`MeasureTheory.Measure.entropy_sq_le_of_compactSupport_contDiff1`):
   smooth radial truncation reduces Euclidean `C¹` logarithmic Sobolev inequalities on
   `EuclideanSpace ℝ (Fin d)` to compactly supported `C¹` test functions via dominated convergence.
2. **Matrix Loewner bounds and Hubbard–Stratonovich Gaussian convolution identity**
   (`MeasureTheory.Measure.exp_neg_half_quadForm_eq_const_mul_integral`): for any real symmetric
   matrix `A` satisfying `α₀ • 1 ≤ A ≤ (τSq + β₀)⁻¹ • 1` (`α₀, τSq, β₀ > 0`), the shifted inverse
   `B := A⁻¹ - τSq • 1` is Hermitian positive definite with `β₀ • 1 ≤ B`, and
   `exp (-(1 / 2) * θᵀ A θ)` factors as a positive constant multiple of
   `∫ exp (-(1 / (2 * τSq)) * ‖θ - φ‖ ^ 2 - (1 / 2) * φᵀ B⁻¹ φ) dφ`.

## Main declarations

* `MeasureTheory.Measure.entropy_sq_le_of_compactSupport_contDiff1`: compact-support `C¹` reduction.
* `Matrix.IsHermitian.isHermitian_inv_sub_smul_one`,
  `Matrix.IsHermitian.smul_one_le_inv_sub_smul_one`,
  `Matrix.IsHermitian.posDef_inv_sub_smul_one`,
  `Matrix.IsHermitian.posDef_inv_inv_sub_smul_one`: Loewner and positive-definiteness bounds for
  `A⁻¹ - τSq • 1`.
* `MeasureTheory.Measure.exp_neg_half_quadForm_eq_const_mul_integral`: Hubbard–Stratonovich
  Gaussian convolution identity.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal InnerProductSpace Matrix MatrixOrder NNReal Topology

/-! ### Part 1: Compact-support `C¹` reduction for Euclidean `C¹` LSI -/

namespace MeasureTheory.Measure

section CompactSupportReduction

private def smoothRadialProfile (t : ℝ) : ℝ :=
  Real.smoothTransition ((4 - t) / 3)

private lemma contDiff_smoothRadialProfile : ContDiff ℝ ∞ smoothRadialProfile := by
  rw [show smoothRadialProfile = fun t ↦ Real.smoothTransition ((4 - t) / 3) from rfl]
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

private lemma smoothRadialProfile_nonneg (t : ℝ) : 0 ≤ smoothRadialProfile t :=
  Real.smoothTransition.nonneg _

private lemma smoothRadialProfile_le_one (t : ℝ) : smoothRadialProfile t ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma smoothRadialProfile_eq_one {t : ℝ} (ht : t ≤ 1) :
    smoothRadialProfile t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma smoothRadialProfile_eq_zero {t : ℝ} (ht : 4 ≤ t) :
    smoothRadialProfile t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma exists_abs_deriv_smoothRadialProfile_le :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ t : ℝ, |deriv smoothRadialProfile t| ≤ M₀ := by
  have hcont : Continuous (deriv smoothRadialProfile) :=
    contDiff_smoothRadialProfile.continuous_deriv (by simp)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 5)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hM₀_nn : 0 ≤ M₀ :=
    (norm_nonneg (deriv smoothRadialProfile 0)).trans (hM₀ 0 ⟨le_rfl, by norm_num⟩)
  refine ⟨M₀, hM₀_nn, fun t ↦ ?_⟩
  rcases lt_or_ge t 1 with ht1 | ht1
  · have hev : smoothRadialProfile =ᶠ[nhds t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht1] with u hu
      exact smoothRadialProfile_eq_one hu.le
    rw [hev.deriv_eq, deriv_const', abs_zero]
    exact hM₀_nn
  · rcases le_or_gt t 4 with ht4 | ht4
    · simpa [Real.norm_eq_abs] using hM₀ t ⟨by linarith, by linarith⟩
    · have hev : smoothRadialProfile =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht4] with u hu
        exact smoothRadialProfile_eq_zero hu.le
      rw [hev.deriv_eq, deriv_const', abs_zero]
      exact hM₀_nn

private def radialCutoff {d : ℕ} (R : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  smoothRadialProfile (‖θ‖ ^ 2 / R ^ 2)

private lemma contDiff_radialCutoff {d : ℕ} (R : ℝ) :
    ContDiff ℝ ∞ (radialCutoff (d := d) R) := by
  rw [show radialCutoff (d := d) R = fun θ ↦ smoothRadialProfile (‖θ‖ ^ 2 / R ^ 2) from rfl]
  exact contDiff_smoothRadialProfile.comp ((contDiff_norm_sq ℝ).div_const _)

private lemma radialCutoff_nonneg {d : ℕ} (R : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ radialCutoff R θ :=
  smoothRadialProfile_nonneg _

private lemma radialCutoff_le_one {d : ℕ} (R : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    radialCutoff R θ ≤ 1 :=
  smoothRadialProfile_le_one _

private lemma radialCutoff_eq_zero_of_le_norm {d : ℕ} {R : ℝ} (hR : 0 < R)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : 2 * R ≤ ‖θ‖) :
    radialCutoff R θ = 0 := by
  refine smoothRadialProfile_eq_zero ?_
  rw [le_div_iff₀ (sq_pos_of_pos hR)]
  nlinarith

private lemma norm_fderiv_radialCutoff_le {d : ℕ} {M₀ R : ℝ}
    (hM₀ : ∀ t : ℝ, |deriv smoothRadialProfile t| ≤ M₀) (hR : 0 < R)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (radialCutoff R) θ‖ ≤ (4 * M₀) / R := by
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
  rcases lt_or_ge (2 * R) ‖θ‖ with hlt | hle
  · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | 2 * R < ‖y‖} :=
      isOpen_Ioi.preimage continuous_norm
    have hev : radialCutoff R =ᶠ[nhds θ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hlt] with y hy
      exact radialCutoff_eq_zero_of_le_norm hR hy.le
    rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) θ).fderiv, norm_zero]
    positivity
  · have hnorm_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
        (2 • innerSL ℝ θ) θ := (hasFDerivAt_id θ).norm_sq
    have hdiv_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / R ^ 2)
        ((R ^ 2)⁻¹ • (2 • innerSL ℝ θ)) θ := by
      simpa only [div_eq_inv_mul] using hnorm_fd.const_mul (R ^ 2)⁻¹
    have hprof_hd : HasDerivAt smoothRadialProfile
        (deriv smoothRadialProfile (‖θ‖ ^ 2 / R ^ 2)) (‖θ‖ ^ 2 / R ^ 2) :=
      (contDiff_smoothRadialProfile.differentiable (by simp) _).hasDerivAt
    have htot := hprof_hd.comp_hasFDerivAt θ hdiv_fd
    change ‖fderiv ℝ (smoothRadialProfile ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / R ^ 2) θ‖ ≤
      (4 * M₀) / R
    rw [htot.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]
    have hinner : |⟪θ, v⟫_ℝ| ≤ ‖θ‖ * ‖v‖ := abs_real_inner_le_norm θ v
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos (sq_pos_of_pos hR),
      abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    calc |deriv smoothRadialProfile (‖θ‖ ^ 2 / R ^ 2)| * ((R ^ 2)⁻¹ * (2 * |⟪θ, v⟫_ℝ|))
        ≤ M₀ * ((R ^ 2)⁻¹ * (2 * (‖θ‖ * ‖v‖))) := by
          gcongr
          exact hM₀ _
      _ ≤ M₀ * ((R ^ 2)⁻¹ * (2 * ((2 * R) * ‖v‖))) := by
          gcongr
      _ = ((4 * M₀) / R) * ‖v‖ := by
          field_simp [hR.ne']
          ring

private lemma abs_sq_mul_log_sq_le {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : 0 ≤ u) :
    |t * u * Real.log (t * u)| ≤ 1 + |u * Real.log u| := by
  set v : ℝ := t * u
  have hv0 : 0 ≤ v := mul_nonneg ht0 hu
  have hvu : v ≤ u := mul_le_of_le_one_left hu ht1
  rcases le_or_gt v 1 with hv1 | hv1
  · have habs : |v * Real.log v| ≤ 1 := by
      rcases eq_or_lt_of_le hv0 with hv0' | hv_pos
      · simp [← hv0']
      · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hv_pos)
        rw [Real.log_inv] at hlog
        have hmul : v * (-Real.log v) ≤ v * (v⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left hlog hv_pos.le
        rw [mul_sub, mul_inv_cancel₀ hv_pos.ne', mul_one] at hmul
        rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hv_pos.le
          (Real.log_nonpos hv_pos.le hv1))]
        linarith
    linarith [abs_nonneg (u * Real.log u)]
  · have hu1 : 1 < u := hv1.trans_le hvu
    have hlog_le : Real.log v ≤ Real.log u := Real.log_le_log (by linarith) hvu
    have hlog_nn : 0 ≤ Real.log v := Real.log_nonneg hv1.le
    rw [abs_of_nonneg (mul_nonneg hv0 hlog_nn),
      abs_of_nonneg (mul_nonneg hu (Real.log_nonneg hu1.le))]
    nlinarith

/-- **Compact-support `C¹` reduction for Euclidean `C¹` logarithmic Sobolev inequalities**: if a
finite measure `μ` on `EuclideanSpace ℝ (Fin d)` satisfies
`μ.entropy (fun x ↦ f x ^ 2) ≤ C_LSI * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ` for every compactly
supported `C¹` function `f`, then the same inequality holds for every `C¹` function `f` for which
`f ^ 2`, `f ^ 2 * log (f ^ 2)`, and `‖fderiv ℝ f ·‖ ^ 2` are `μ`-integrable. -/
theorem entropy_sq_le_of_compactSupport_contDiff1 {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {C_LSI : ℝ}
    (hcs : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      μ.entropy (fun x ↦ f x ^ 2) ≤ C_LSI * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    (hdf : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) μ) :
    μ.entropy (fun x ↦ f x ^ 2) ≤ C_LSI * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  obtain ⟨M₀, _, hM₀⟩ := exists_abs_deriv_smoothRadialProfile_le
  let χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n θ ↦ radialCutoff ((n : ℝ) + 1) θ
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n θ ↦ χ n θ * f θ
  have hχ_c1 (n : ℕ) : ContDiff ℝ 1 (χ n) :=
    (contDiff_radialCutoff ((n : ℝ) + 1)).of_le (by simp)
  have hg_c1 (n : ℕ) : ContDiff ℝ 1 (g n) := (hχ_c1 n).mul hf
  have hg_cs (n : ℕ) : HasCompactSupport (g n) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * ((n : ℝ) + 1)))
      fun θ hθ ↦ ?_
    by_contra hmem
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hmem
    have hzero : χ n θ = 0 := radialCutoff_eq_zero_of_le_norm (by positivity) hmem.le
    exact hθ (by simp [g, hzero])
  have hstep (n : ℕ) :
      μ.entropy (fun θ ↦ g n θ ^ 2) ≤ C_LSI * ∫ θ, ‖fderiv ℝ (g n) θ‖ ^ 2 ∂μ :=
    hcs (g n) (hg_c1 n) (hg_cs n)
  have hχ_tendsto (θ : EuclideanSpace ℝ (Fin d)) :
      Tendsto (fun n : ℕ ↦ χ n θ) atTop (𝓝 1) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖θ‖
    refine tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ici_mem_atTop N) fun n hn ↦ ?_)
    refine (smoothRadialProfile_eq_one ?_).symm
    have hR : ‖θ‖ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    rw [div_le_one (by positivity)]
    nlinarith [norm_nonneg θ]
  have hDCT_sq : Tendsto (fun n ↦ ∫ θ, g n θ ^ 2 ∂μ) atTop (𝓝 (∫ θ, f θ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun θ ↦ f θ ^ 2)
      (fun n ↦ ((hg_c1 n).continuous.pow 2).aestronglyMeasurable) hf2
      (fun n ↦ .of_forall fun θ ↦ ?_) (.of_forall fun θ ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (by nlinarith [radialCutoff_nonneg ((n : ℝ) + 1) θ, radialCutoff_le_one ((n : ℝ) + 1) θ])
    · simpa only [g, one_mul] using ((hχ_tendsto θ).mul_const (f θ)).pow 2
  have hDCT_ent :
      Tendsto (fun n ↦ ∫ θ, g n θ ^ 2 * Real.log (g n θ ^ 2) ∂μ) atTop
        (𝓝 (∫ θ, f θ ^ 2 * Real.log (f θ ^ 2) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun θ ↦ 1 + |f θ ^ 2 * Real.log (f θ ^ 2)|)
      (fun n ↦ (Real.continuous_mul_log.comp
        ((hg_c1 n).continuous.pow 2)).aestronglyMeasurable)
      ((integrable_const 1).add hf2log.abs)
      (fun n ↦ .of_forall fun θ ↦ ?_) (.of_forall fun θ ↦ ?_)
    · rw [Real.norm_eq_abs, show g n θ ^ 2 = χ n θ ^ 2 * f θ ^ 2 by dsimp only [g]; ring]
      exact abs_sq_mul_log_sq_le (sq_nonneg _)
        (by nlinarith [radialCutoff_nonneg ((n : ℝ) + 1) θ, radialCutoff_le_one ((n : ℝ) + 1) θ])
        (sq_nonneg _)
    · simpa only [g, Function.comp_def, one_mul] using
        (Real.continuous_mul_log.continuousAt.tendsto).comp (((hχ_tendsto θ).mul_const (f θ)).pow 2)
  have hLHS :
      Tendsto (fun n ↦ μ.entropy (fun θ ↦ g n θ ^ 2)) atTop
        (𝓝 (μ.entropy (fun θ ↦ f θ ^ 2))) := by
    simp_rw [Measure.entropy_def]
    exact hDCT_ent.sub ((Real.continuous_mul_log.continuousAt.tendsto).comp hDCT_sq)
  have hg_fderiv (n : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (g n) θ = χ n θ • fderiv ℝ f θ + f θ • fderiv ℝ (χ n) θ := by
    have h1 := ((hχ_c1 n).differentiable one_ne_zero θ).hasFDerivAt
    have h2 := (hf.differentiable one_ne_zero θ).hasFDerivAt
    exact (h1.mul h2).fderiv
  have hDCT_grad :
      Tendsto (fun n ↦ ∫ θ, ‖fderiv ℝ (g n) θ‖ ^ 2 ∂μ) atTop
        (𝓝 (∫ θ, ‖fderiv ℝ f θ‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun θ ↦ 2 * ‖fderiv ℝ f θ‖ ^ 2 + 2 * (4 * M₀) ^ 2 * f θ ^ 2)
      (fun n ↦ ((hg_c1 n).continuous_fderiv one_ne_zero).norm.pow 2 |>.aestronglyMeasurable)
      ((hdf.const_mul 2).add (hf2.const_mul (2 * (4 * M₀) ^ 2)))
      (fun n ↦ .of_forall fun θ ↦ ?_) (.of_forall fun θ ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), hg_fderiv n θ]
      have htri : ‖χ n θ • fderiv ℝ f θ + f θ • fderiv ℝ (χ n) θ‖ ≤
          ‖fderiv ℝ f θ‖ + (4 * M₀) * |f θ| := by
        calc ‖χ n θ • fderiv ℝ f θ + f θ • fderiv ℝ (χ n) θ‖
            ≤ ‖χ n θ • fderiv ℝ f θ‖ + ‖f θ • fderiv ℝ (χ n) θ‖ := norm_add_le _ _
          _ = |χ n θ| * ‖fderiv ℝ f θ‖ + |f θ| * ‖fderiv ℝ (χ n) θ‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ 1 * ‖fderiv ℝ f θ‖ + |f θ| * ((4 * M₀) / ((n : ℝ) + 1)) := by
              gcongr
              · rw [abs_of_nonneg (radialCutoff_nonneg _ _)]
                exact radialCutoff_le_one _ _
              · exact norm_fderiv_radialCutoff_le hM₀ (by positivity) θ
          _ ≤ 1 * ‖fderiv ℝ f θ‖ + |f θ| * (4 * M₀) := by
              gcongr
              exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          _ = ‖fderiv ℝ f θ‖ + (4 * M₀) * |f θ| := by ring
      have hsq : (‖fderiv ℝ f θ‖ + (4 * M₀) * |f θ|) ^ 2 ≤
          2 * ‖fderiv ℝ f θ‖ ^ 2 + 2 * (4 * M₀) ^ 2 * f θ ^ 2 := by
        have h0 : 0 ≤ (‖fderiv ℝ f θ‖ - (4 * M₀) * |f θ|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (f θ)]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖θ‖
      refine tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ici_mem_atTop N) fun n hn ↦ ?_)
      have hR : ‖θ‖ < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | ‖y‖ < (n : ℝ) + 1} :=
        isOpen_Iio.preimage continuous_norm
      have hev : g n =ᶠ[nhds θ] f := by
        filter_upwards [hopen.mem_nhds hR] with y hy
        have hdiv1 : ‖y‖ ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith [norm_nonneg y]
        simp [g, χ, radialCutoff, smoothRadialProfile_eq_one hdiv1]
      rw [hev.fderiv_eq]
  exact le_of_tendsto_of_tendsto hLHS (hDCT_grad.const_mul C_LSI) (.of_forall hstep)

end CompactSupportReduction

end MeasureTheory.Measure

/-! ### Part 2: Matrix Loewner bounds and Hubbard–Stratonovich Gaussian convolution -/

section SpectralAndHubbardStratonovich

private def conjOrth {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (μ : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  U * Matrix.diagonal μ * Uᵀ

private lemma isHermitian_conjOrth {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (μ : Fin d → ℝ) :
    (conjOrth U μ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, conjOrth,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma mul_conjOrth {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ} (hU : Uᵀ * U = 1)
    (μ ν : Fin d → ℝ) :
    conjOrth U μ * conjOrth U ν = conjOrth U (fun i ↦ μ i * ν i) := by
  calc (U * Matrix.diagonal μ * Uᵀ) * (U * Matrix.diagonal ν * Uᵀ)
      = U * Matrix.diagonal μ * (Uᵀ * U) * Matrix.diagonal ν * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal μ * Matrix.diagonal ν) * Uᵀ := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = conjOrth U (fun i ↦ μ i * ν i) := by
          rw [Matrix.diagonal_mul_diagonal, conjOrth]

private lemma conjOrth_one {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ} (hU : U * Uᵀ = 1) :
    conjOrth U (fun _ ↦ (1 : ℝ)) = 1 := by
  simp [conjOrth, hU]

private lemma conjOrth_sub {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (μ ν : Fin d → ℝ) :
    conjOrth U (fun i ↦ μ i - ν i) = conjOrth U μ - conjOrth U ν := by
  dsimp only [conjOrth]
  rw [← Matrix.diagonal_sub, Matrix.mul_sub, Matrix.sub_mul]

private lemma conjOrth_smul {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (μ : Fin d → ℝ) :
    conjOrth U (fun i ↦ c * μ i) = c • conjOrth U μ := by
  ext i j
  simp only [conjOrth, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma inv_conjOrth {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ} (hU1 : Uᵀ * U = 1)
    (hU2 : U * Uᵀ = 1) {μ : Fin d → ℝ} (hμ : ∀ i, μ i ≠ 0) :
    (conjOrth U μ)⁻¹ = conjOrth U (fun i ↦ (μ i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [mul_conjOrth hU1]
  simp_rw [mul_inv_cancel₀ (hμ _)]
  exact conjOrth_one hU2

private lemma dotProduct_conjOrth_mulVec {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (μ : Fin d → ℝ)
    (v : Fin d → ℝ) :
    v ⬝ᵥ (conjOrth U μ *ᵥ v) = ∑ i : Fin d, μ i * ((Uᵀ *ᵥ v) i) ^ 2 := by
  calc v ⬝ᵥ ((U * Matrix.diagonal μ * Uᵀ) *ᵥ v)
      = v ⬝ᵥ (U *ᵥ (Matrix.diagonal μ *ᵥ (Uᵀ *ᵥ v))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (v ᵥ* U) ⬝ᵥ (Matrix.diagonal μ *ᵥ (Uᵀ *ᵥ v)) :=
          Matrix.dotProduct_mulVec v U _
    _ = (Uᵀ *ᵥ v) ⬝ᵥ (Matrix.diagonal μ *ᵥ (Uᵀ *ᵥ v)) := by
          rw [← Matrix.mulVec_transpose]
    _ = ∑ i : Fin d, (Uᵀ *ᵥ v) i * (μ i * (Uᵀ *ᵥ v) i) := by
          simp [dotProduct, Matrix.mulVec_diagonal]
    _ = ∑ i : Fin d, μ i * ((Uᵀ *ᵥ v) i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by ring

private lemma posSemidef_conjOrth {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) {μ : Fin d → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) : (conjOrth U μ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_conjOrth U μ, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_conjOrth_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ i) (sq_nonneg _)

private lemma posDef_conjOrth {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ} (hU2 : U * Uᵀ = 1)
    {μ : Fin d → ℝ} (hμ : ∀ i, 0 < μ i) : (conjOrth U μ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_conjOrth U μ, fun v hv ↦ ?_⟩
  rw [star_trivial, dotProduct_conjOrth_mulVec]
  have huv : Uᵀ *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    calc v = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (U * Uᵀ) *ᵥ v := by rw [hU2]
      _ = U *ᵥ (Uᵀ *ᵥ v) := (Matrix.mulVec_mulVec v U Uᵀ).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp huv
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hμ j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos (hμ i) (sq_pos_of_ne_zero hi)⟩

private lemma eigenvectorUnitary_transpose_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma eigenvectorUnitary_mul_transpose {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma eq_conjOrth_eigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    A = conjOrth (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) hA.eigenvalues := by
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa [conjOrth, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id] using hspec

private lemma inv_sub_smul_one_eq_conjOrth {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {τSq : ℝ} (hlam : ∀ i : Fin d, hA.eigenvalues i ≠ 0) :
    A⁻¹ - τSq • (1 : Matrix (Fin d) (Fin d) ℝ) =
      conjOrth (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
        (fun i ↦ (hA.eigenvalues i)⁻¹ - τSq) := by
  have hU1 := eigenvectorUnitary_transpose_mul hA
  have hU2 := eigenvectorUnitary_mul_transpose hA
  conv_lhs => rw [eq_conjOrth_eigenvalues hA]
  rw [inv_conjOrth hU1 hU2 hlam, ← conjOrth_one hU2, ← conjOrth_smul, ← conjOrth_sub]
  simp only [mul_one]

private lemma repr_eigenvectorBasis_apply_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    hA.eigenvectorBasis.repr x i =
      ((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ x.ofLp) i := by
  rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    ← hA.eigenvectorUnitary_mulVec i, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp

private lemma eigenvalues_mem_Icc_of_loewner {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {lo hi : ℝ}
    (hA_lo : lo • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hA_hi : A ≤ hi • (1 : Matrix (Fin d) (Fin d) ℝ)) (i : Fin d) :
    hA.eigenvalues i ∈ Icc lo hi := by
  set U : Matrix (Fin d) (Fin d) ℝ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU1 : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul hA
  let v : Fin d → ℝ := U *ᵥ Pi.single i 1
  have huv : Uᵀ *ᵥ v = Pi.single i 1 := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
  have hvA : v ⬝ᵥ (A *ᵥ v) = hA.eigenvalues i := by
    conv_lhs => rw [eq_conjOrth_eigenvalues hA]
    rw [dotProduct_conjOrth_mulVec, huv, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hvv : v ⬝ᵥ v = 1 := by
    calc v ⬝ᵥ v = v ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ v) := by rw [Matrix.one_mulVec]
      _ = v ⬝ᵥ (conjOrth U (fun _ ↦ (1 : ℝ)) *ᵥ v) := by
            rw [conjOrth_one (eigenvectorUnitary_mul_transpose hA)]
      _ = ∑ j : Fin d, (1 : ℝ) * ((Uᵀ *ᵥ v) j) ^ 2 := dotProduct_conjOrth_mulVec U _ v
      _ = 1 := by
            rw [huv, Finset.sum_eq_single i]
            · simp
            · intro j _ hj
              simp [Pi.single_eq_of_ne hj]
            · intro hi
              exact (hi (Finset.mem_univ i)).elim
  have hpsd_lo := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hA_lo)).2 v
  have hpsd_hi := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hA_hi)).2 v
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hvA, hvv, mul_one] at hpsd_lo hpsd_hi
  exact ⟨by linarith, by linarith⟩

end SpectralAndHubbardStratonovich

namespace Matrix.IsHermitian

section LoewnerResolvent

/-- For a real symmetric matrix `A` satisfying `α₀ • 1 ≤ A ≤ (τSq + β₀)⁻¹ • 1`
(`α₀, τSq, β₀ > 0`), the shifted inverse `A⁻¹ - τSq • 1` is Hermitian. -/
theorem isHermitian_inv_sub_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {α₀ τSq β₀ : ℝ} (hα₀ : 0 < α₀) (_hτ : 0 < τSq) (_hβ₀ : 0 < β₀)
    (hA_lo : α₀ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hA_hi : A ≤ (τSq + β₀)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    (A⁻¹ - τSq • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
  have hlam (i : Fin d) : hA.eigenvalues i ≠ 0 :=
    (hα₀.trans_le (eigenvalues_mem_Icc_of_loewner hA hA_lo hA_hi i).1).ne'
  rw [inv_sub_smul_one_eq_conjOrth hA hlam]
  exact isHermitian_conjOrth _ _

/-- For a real symmetric matrix `A` satisfying `α₀ • 1 ≤ A ≤ (τSq + β₀)⁻¹ • 1`
(`α₀, τSq, β₀ > 0`), `β₀ • 1 ≤ A⁻¹ - τSq • 1`. -/
theorem smul_one_le_inv_sub_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {α₀ τSq β₀ : ℝ} (hα₀ : 0 < α₀) (hτ : 0 < τSq) (hβ₀ : 0 < β₀)
    (hA_lo : α₀ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hA_hi : A ≤ (τSq + β₀)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    β₀ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A⁻¹ - τSq • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  set U : Matrix (Fin d) (Fin d) ℝ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU2 : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hA
  have hmem (i : Fin d) := eigenvalues_mem_Icc_of_loewner hA hA_lo hA_hi i
  have hlam (i : Fin d) : hA.eigenvalues i ≠ 0 := (hα₀.trans_le (hmem i).1).ne'
  have hdiff : (A⁻¹ - τSq • (1 : Matrix (Fin d) (Fin d) ℝ)) -
      β₀ • (1 : Matrix (Fin d) (Fin d) ℝ) =
      conjOrth U (fun i ↦ (hA.eigenvalues i)⁻¹ - τSq - β₀) := by
    rw [inv_sub_smul_one_eq_conjOrth hA hlam, ← conjOrth_one hU2, ← conjOrth_smul, ← conjOrth_sub]
    dsimp only [U]
    simp only [mul_one]
  rw [Matrix.le_iff, hdiff]
  refine posSemidef_conjOrth U fun i ↦ ?_
  have hpos : 0 < hA.eigenvalues i := hα₀.trans_le (hmem i).1
  have hinv : τSq + β₀ ≤ (hA.eigenvalues i)⁻¹ :=
    (le_inv_comm₀ hpos (by positivity)).mp (hmem i).2
  linarith

/-- For a real symmetric matrix `A` satisfying `α₀ • 1 ≤ A ≤ (τSq + β₀)⁻¹ • 1`
(`α₀, τSq, β₀ > 0`), `A⁻¹ - τSq • 1` is positive definite. -/
theorem posDef_inv_sub_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {α₀ τSq β₀ : ℝ} (hα₀ : 0 < α₀) (hτ : 0 < τSq) (hβ₀ : 0 < β₀)
    (hA_lo : α₀ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hA_hi : A ≤ (τSq + β₀)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    (A⁻¹ - τSq • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  set U : Matrix (Fin d) (Fin d) ℝ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU2 : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hA
  have hmem (i : Fin d) := eigenvalues_mem_Icc_of_loewner hA hA_lo hA_hi i
  have hlam (i : Fin d) : hA.eigenvalues i ≠ 0 := (hα₀.trans_le (hmem i).1).ne'
  rw [inv_sub_smul_one_eq_conjOrth hA hlam]
  refine posDef_conjOrth hU2 fun i ↦ ?_
  have hpos : 0 < hA.eigenvalues i := hα₀.trans_le (hmem i).1
  have hinv : τSq + β₀ ≤ (hA.eigenvalues i)⁻¹ :=
    (le_inv_comm₀ hpos (by positivity)).mp (hmem i).2
  linarith

/-- For a real symmetric matrix `A` satisfying `α₀ • 1 ≤ A ≤ (τSq + β₀)⁻¹ • 1`
(`α₀, τSq, β₀ > 0`), `(A⁻¹ - τSq • 1)⁻¹` is positive definite. -/
theorem posDef_inv_inv_sub_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {α₀ τSq β₀ : ℝ} (hα₀ : 0 < α₀) (hτ : 0 < τSq) (hβ₀ : 0 < β₀)
    (hA_lo : α₀ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hA_hi : A ≤ (τSq + β₀)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    (A⁻¹ - τSq • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.PosDef := by
  set U : Matrix (Fin d) (Fin d) ℝ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU1 : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul hA
  have hU2 : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hA
  have hmem (i : Fin d) := eigenvalues_mem_Icc_of_loewner hA hA_lo hA_hi i
  have hlam (i : Fin d) : hA.eigenvalues i ≠ 0 := (hα₀.trans_le (hmem i).1).ne'
  have hb_pos (i : Fin d) : 0 < (hA.eigenvalues i)⁻¹ - τSq := by
    have hpos : 0 < hA.eigenvalues i := hα₀.trans_le (hmem i).1
    have hinv : τSq + β₀ ≤ (hA.eigenvalues i)⁻¹ :=
      (le_inv_comm₀ hpos (by positivity)).mp (hmem i).2
    linarith
  rw [inv_sub_smul_one_eq_conjOrth hA hlam, inv_conjOrth hU1 hU2 fun i ↦ (hb_pos i).ne']
  exact posDef_conjOrth hU2 fun i ↦ inv_pos.mpr (hb_pos i)

end LoewnerResolvent

end Matrix.IsHermitian

namespace MeasureTheory.Measure

section HubbardStratonovich

private lemma integral_exp_neg_quad_conv_1d {u τSq b : ℝ} (hτ : 0 < τSq) (hb : 0 < b) :
    ∫ v : ℝ, Real.exp (-(1 / (2 * τSq)) * (u - v) ^ 2 - (1 / 2) * b⁻¹ * v ^ 2) =
      √(Real.pi / ((b + τSq) / (2 * τSq * b))) *
        Real.exp (-(1 / 2) * (b + τSq)⁻¹ * u ^ 2) := by
  have hbt : b + τSq ≠ 0 := by positivity
  set a : ℝ := (b + τSq) / (2 * τSq * b)
  set m : ℝ := (b / (b + τSq)) * u
  have hexp (v : ℝ) :
      Real.exp (-(1 / (2 * τSq)) * (u - v) ^ 2 - (1 / 2) * b⁻¹ * v ^ 2) =
        Real.exp (-(1 / 2) * (b + τSq)⁻¹ * u ^ 2) * Real.exp (-a * (v - m) ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [a, m]
    field_simp [hτ.ne', hb.ne', hbt]
    ring
  simp_rw [hexp, integral_const_mul]
  rw [integral_sub_right_eq_self (fun v : ℝ ↦ Real.exp (-a * v ^ 2)) m, integral_gaussian,
    mul_comm]

/-- **Hubbard–Stratonovich Gaussian convolution identity**: for any real symmetric matrix `A`
satisfying `α₀ • 1 ≤ A ≤ (τSq + β₀)⁻¹ • 1` (`α₀, τSq, β₀ > 0`), with `B := A⁻¹ - τSq • 1`,
there exists a positive constant `c > 0` such that for every `θ : EuclideanSpace ℝ (Fin d)`,
`exp (-(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp)) =`
`c * ∫ φ, exp (-(1 / (2 * τSq)) * ‖θ - φ‖ ^ 2 - (1 / 2) * (φ.ofLp ⬝ᵥ B⁻¹ *ᵥ φ.ofLp))`. -/
theorem exp_neg_half_quadForm_eq_const_mul_integral {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {α₀ τSq β₀ : ℝ} (hα₀ : 0 < α₀) (hτ : 0 < τSq) (hβ₀ : 0 < β₀)
    (hA_lo : α₀ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hA_hi : A ≤ (τSq + β₀)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ : EuclideanSpace ℝ (Fin d),
      Real.exp (-(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp)) =
        c * ∫ φ : EuclideanSpace ℝ (Fin d),
          Real.exp (-(1 / (2 * τSq)) * ‖θ - φ‖ ^ 2 -
            (1 / 2) * (φ.ofLp ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ.ofLp)) := by
  set U : Matrix (Fin d) (Fin d) ℝ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU1 : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul hA
  have hU2 : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hA
  have hmem (i : Fin d) := eigenvalues_mem_Icc_of_loewner hA hA_lo hA_hi i
  have hlam_pos (i : Fin d) : 0 < hA.eigenvalues i := hα₀.trans_le (hmem i).1
  let b : Fin d → ℝ := fun i ↦ (hA.eigenvalues i)⁻¹ - τSq
  have hb_pos (i : Fin d) : 0 < b i := by
    have hinv : τSq + β₀ ≤ (hA.eigenvalues i)⁻¹ :=
      (le_inv_comm₀ (hlam_pos i) (by positivity)).mp (hmem i).2
    linarith
  have hBinv_eq : (A⁻¹ - τSq • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      conjOrth U (fun i ↦ (b i)⁻¹) := by
    rw [inv_sub_smul_one_eq_conjOrth hA fun i ↦ (hlam_pos i).ne']
    exact inv_conjOrth hU1 hU2 fun i ↦ (hb_pos i).ne'
  let a : Fin d → ℝ := fun i ↦ (b i + τSq) / (2 * τSq * b i)
  have ha_pos (i : Fin d) : 0 < a i := by
    have hb_i := hb_pos i
    positivity
  let C₀ : ℝ := ∏ i : Fin d, √(Real.pi / a i)
  have hC₀_pos : 0 < C₀ :=
    Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (div_pos Real.pi_pos (ha_pos i))
  refine ⟨C₀⁻¹, inv_pos.mpr hC₀_pos, fun θ ↦ ?_⟩
  let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    hA.eigenvectorBasis.repr
  have hθ_qf : θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp = ∑ i : Fin d, hA.eigenvalues i * (e θ i) ^ 2 := by
    conv_lhs => rw [eq_conjOrth_eigenvalues hA]
    rw [dotProduct_conjOrth_mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [repr_eigenvectorBasis_apply_eq hA θ i]
  have hφ_qf (φ : EuclideanSpace ℝ (Fin d)) :
      φ.ofLp ⬝ᵥ (A⁻¹ - τSq • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ φ.ofLp =
        ∑ i : Fin d, (b i)⁻¹ * (e φ i) ^ 2 := by
    rw [hBinv_eq, dotProduct_conjOrth_mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [repr_eigenvectorBasis_apply_eq hA φ i]
  have hnorm_diff (φ : EuclideanSpace ℝ (Fin d)) :
      ‖θ - φ‖ ^ 2 = ∑ i : Fin d, (e θ i - e φ i) ^ 2 := by
    rw [← e.norm_map (θ - φ), map_sub, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hint_eq :
      (∫ φ : EuclideanSpace ℝ (Fin d),
        Real.exp (-(1 / (2 * τSq)) * ‖θ - φ‖ ^ 2 -
          (1 / 2) * (φ.ofLp ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ.ofLp))) =
        C₀ * Real.exp (-(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp)) := by
    have hstep1 :
        (∫ φ : EuclideanSpace ℝ (Fin d),
          Real.exp (-(1 / (2 * τSq)) * ‖θ - φ‖ ^ 2 -
            (1 / 2) * (φ.ofLp ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ φ.ofLp))) =
          ∫ y : EuclideanSpace ℝ (Fin d),
            ∏ i : Fin d, Real.exp (-(1 / (2 * τSq)) * (e θ i - y i) ^ 2 -
              (1 / 2) * (b i)⁻¹ * (y i) ^ 2) := by
      rw [← e.symm.measurePreserving.integral_comp' (f := e.symm.toMeasurableEquiv)]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have hey : e (e.symm y) = y := e.apply_symm_apply y
      change Real.exp (-(1 / (2 * τSq)) * ‖θ - e.symm y‖ ^ 2 -
          (1 / 2) * ((e.symm y).ofLp ⬝ᵥ (A⁻¹ - τSq • 1)⁻¹ *ᵥ (e.symm y).ofLp)) = _
      rw [hnorm_diff (e.symm y), hφ_qf (e.symm y), hey, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      ring
    have hstep2 :
        (∫ y : EuclideanSpace ℝ (Fin d),
          ∏ i : Fin d, Real.exp (-(1 / (2 * τSq)) * (e θ i - y i) ^ 2 -
            (1 / 2) * (b i)⁻¹ * (y i) ^ 2)) =
          ∏ i : Fin d, ∫ v : ℝ,
            Real.exp (-(1 / (2 * τSq)) * (e θ i - v) ^ 2 - (1 / 2) * (b i)⁻¹ * v ^ 2) := by
      rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp'
        (f := MeasurableEquiv.toLp 2 (Fin d → ℝ))]
      simp only [MeasurableEquiv.coe_toLp, PiLp.toLp_apply]
      rw [MeasureTheory.volume_pi]
      exact MeasureTheory.integral_fintype_prod_eq_prod
        (fun i v ↦ Real.exp (-(1 / (2 * τSq)) * (e θ i - v) ^ 2 - (1 / 2) * (b i)⁻¹ * v ^ 2))
    rw [hstep1, hstep2]
    have hprod :
        (∏ i : Fin d, ∫ v : ℝ,
          Real.exp (-(1 / (2 * τSq)) * (e θ i - v) ^ 2 - (1 / 2) * (b i)⁻¹ * v ^ 2)) =
          ∏ i : Fin d,
            (√(Real.pi / a i) * Real.exp (-(1 / 2) * hA.eigenvalues i * (e θ i) ^ 2)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [integral_exp_neg_quad_conv_1d hτ (hb_pos i)]
      have hbi : (b i + τSq)⁻¹ = hA.eigenvalues i := by
        dsimp only [b]
        rw [sub_add_cancel, inv_inv]
      rw [hbi]
    rw [hprod, Finset.prod_mul_distrib, ← Real.exp_sum, hθ_qf, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hint_eq, ← mul_assoc, inv_mul_cancel₀ hC₀_pos.ne', one_mul]

end HubbardStratonovich

end MeasureTheory.Measure
