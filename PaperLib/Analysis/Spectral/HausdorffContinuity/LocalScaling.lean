module

public import PaperLib.Analysis.Spectral.HausdorffContinuity.Basic
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

import PaperLib.Analysis.UnboundedOperator.BorelCalculus

/-!
# Pointwise Scaling Exponents, Local Laplace Asymptotics, and Semigroup Concentration

This module develops pointwise lower and upper scaling exponents `d_μ^-(x)` and `d_μ^+(x)` of a
Borel measure `μ` on `ℝ`, the two-sided local Laplace functional
`L_μ(x, t) = ∫ y, exp (-2 t |x - y|) ∂μ`, the Aloisio–Carvalho–de Oliveira Laplace scaling
identities and `G_δ` level-set criteria, contractive semigroup range decay `‖e^{t A} (A ψ)‖ ≤
‖ψ‖ / (t e)` for nonpositive self-adjoint operators, and arbitrarily slow boundary spectral
concentration at `0 ∈ σ(A)`.

## Main declarations

- Pointwise scaling exponents (`PaperLib.MeasureTheory.Measure`): `lowerScalingExponent`,
  `upperScalingExponent`, `lowerScalingExponent_le_upperScalingExponent`,
  `lowerScalingExponent_eq_top_of_ball_eq_zero`, `upperScalingExponent_eq_top_of_ball_eq_zero`,
  `lowerScalingExponent_zero_measure`, `upperScalingExponent_zero_measure`,
  `lowerScalingExponent_eq_of_forall_ball_ne_zero`,
  `upperScalingExponent_eq_of_forall_ball_ne_zero`, `lowerScalingExponent_nonneg`,
  `lowerScalingExponent_congr_eventually_smul`, `upperScalingExponent_congr_eventually_smul`,
  `IsUniformHolder.le_lowerScalingExponent`.
- Local Laplace functional and scaling characterizations (`PaperLib.MeasureTheory.Measure`,
  `PaperLib.ProjValMeasure`): `localLaplace`, `localLaplace_pos`, `continuous_localLaplace_left`,
  `exp_neg_two_mul_measure_ball_le_localLaplace`, `localLaplace_le_measure_ball_add_exp`,
  `liminf_ennreal_log_localLaplace_div_log`, `limsup_ennreal_log_localLaplace_div_log`,
  `liminf_log_localLaplace_div_log`, `limsup_log_localLaplace_div_log`,
  `upperScalingExponent_eq_top_iff_forall`, `lowerScalingExponent_eq_zero_iff_forall`,
  `localLaplaceSymbol`,
  `PaperLib.ProjValMeasure.localLaplace_diag_eq_re_inner_integral`,
  `PaperLib.ProjValMeasure.continuous_localLaplace_diag`.
- Nonpositive self-adjoint semigroups, boundary spectral concentration, and witnesses
  (`PaperLib.ProjValMeasure`, `PaperLib.LinearPMap`, `PaperLib.MeasureTheory.Measure`):
  `PaperLib.ProjValMeasure.exists_diag_ball_ge_of_proj_Ioi_eq_zero`,
  `PaperLib.LinearPMap.realSpectralPVM_proj_Ioi_eq_zero_of_neg_isNonnegative`,
  `PaperLib.LinearPMap.expNonposSymbol`, `PaperLib.LinearPMap.negSemigroup`,
  `PaperLib.LinearPMap.norm_sq_negSemigroup_eq_localLaplace_zero`,
  `PaperLib.LinearPMap.norm_negSemigroup_apply_le`,
  `PaperLib.LinearPMap.two_le_lowerScalingExponent_zero_of_mem_range`,
  `PaperLib.LinearPMap.exists_diag_ball_ge_of_neg_isNonnegative`,
  `lowerScalingExponent_dirac_self`, `upperScalingExponent_dirac_self`,
  `lowerScalingExponent_dirac_of_ne`, `upperScalingExponent_dirac_of_ne`,
  `lowerScalingExponent_volume_restrict_Icc`, `upperScalingExponent_volume_restrict_Icc`.
-/

public section

noncomputable section

open MeasureTheory Metric Filter Set Topology
open scoped InnerProductSpace ENNReal NNReal

/-! ### 1. Pointwise lower and upper scaling exponents -/

namespace PaperLib.MeasureTheory.Measure

open _root_.MeasureTheory
open _root_.MeasureTheory.Measure

/-- The pointwise lower scaling exponent `d_μ^-(x)` of a Borel measure `μ` on `ℝ` at `x : ℝ`,
valued in `EReal` via the extended logarithm `ENNReal.log`. -/
def lowerScalingExponent (μ : Measure ℝ) (x : ℝ) : EReal :=
  Filter.liminf
    (fun ε : ℝ ↦ (((Real.log ε)⁻¹ : ℝ) : EReal) * ENNReal.log (μ (Metric.ball x ε)))
    (𝓝[>] 0)

/-- Definitional formula for `PaperLib.MeasureTheory.Measure.lowerScalingExponent`. -/
theorem lowerScalingExponent_def (μ : Measure ℝ) (x : ℝ) :
    lowerScalingExponent μ x =
      Filter.liminf
        (fun ε : ℝ ↦ (((Real.log ε)⁻¹ : ℝ) : EReal) * ENNReal.log (μ (Metric.ball x ε)))
        (𝓝[>] 0) := (rfl)

/-- The pointwise upper scaling exponent `d_μ^+(x)` of a Borel measure `μ` on `ℝ` at `x : ℝ`,
valued in `EReal` via the extended logarithm `ENNReal.log`. -/
def upperScalingExponent (μ : Measure ℝ) (x : ℝ) : EReal :=
  Filter.limsup
    (fun ε : ℝ ↦ (((Real.log ε)⁻¹ : ℝ) : EReal) * ENNReal.log (μ (Metric.ball x ε)))
    (𝓝[>] 0)

/-- Definitional formula for `PaperLib.MeasureTheory.Measure.upperScalingExponent`. -/
theorem upperScalingExponent_def (μ : Measure ℝ) (x : ℝ) :
    upperScalingExponent μ x =
      Filter.limsup
        (fun ε : ℝ ↦ (((Real.log ε)⁻¹ : ℝ) : EReal) * ENNReal.log (μ (Metric.ball x ε)))
        (𝓝[>] 0) := (rfl)

/-- For every Borel measure `μ` on `ℝ` and `x : ℝ`, `d_μ^-(x) ≤ d_μ^+(x)`. -/
theorem lowerScalingExponent_le_upperScalingExponent (μ : Measure ℝ) (x : ℝ) :
    lowerScalingExponent μ x ≤ upperScalingExponent μ x :=
  liminf_le_limsup

private lemma ennreal_log_ofReal_of_pos {u : ℝ} (hu : 0 < u) :
    ENNReal.log (ENNReal.ofReal u) = (Real.log u : EReal) := by
  rw [ENNReal.log_ofReal, ite_eq_right_iff.2 fun h ↦ absurd hu (not_lt.2 h)]

private lemma scalingQuotient_eq_top_eventually {μ : Measure ℝ} {x r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : μ (Metric.ball x r₀) = 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (((Real.log ε)⁻¹ : ℝ) : EReal) * ENNReal.log (μ (Metric.ball x ε)) = ⊤ := by
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀ zero_lt_one)] with ε hε
  have h0 : μ (Metric.ball x ε) = 0 :=
    measure_mono_null (Metric.ball_subset_ball (lt_of_lt_of_le hε.2 (min_le_left _ _)).le) hball
  have hneg : (Real.log ε)⁻¹ < 0 :=
    inv_lt_zero.2 (Real.log_neg hε.1 (lt_of_lt_of_le hε.2 (min_le_right _ _)))
  rw [h0, ENNReal.log_zero, EReal.coe_mul_bot_of_neg hneg]

/-- If `μ (Metric.ball x r₀) = 0` for some `r₀ > 0`, then `μ.lowerScalingExponent x = ⊤`. -/
theorem lowerScalingExponent_eq_top_of_ball_eq_zero {μ : Measure ℝ} {x r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : μ (Metric.ball x r₀) = 0) :
    lowerScalingExponent μ x = ⊤ := by
  rw [lowerScalingExponent_def, liminf_congr (scalingQuotient_eq_top_eventually hr₀ hball)]
  exact liminf_const ⊤

/-- If `μ (Metric.ball x r₀) = 0` for some `r₀ > 0`, then `μ.upperScalingExponent x = ⊤`. -/
theorem upperScalingExponent_eq_top_of_ball_eq_zero {μ : Measure ℝ} {x r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : μ (Metric.ball x r₀) = 0) :
    upperScalingExponent μ x = ⊤ :=
  top_unique ((lowerScalingExponent_eq_top_of_ball_eq_zero hr₀ hball).symm.trans_le
    (lowerScalingExponent_le_upperScalingExponent μ x))

@[simp, grind =] theorem lowerScalingExponent_zero_measure (x : ℝ) :
    lowerScalingExponent (0 : Measure ℝ) x = ⊤ :=
  lowerScalingExponent_eq_top_of_ball_eq_zero zero_lt_one rfl

@[simp, grind =] theorem upperScalingExponent_zero_measure (x : ℝ) :
    upperScalingExponent (0 : Measure ℝ) x = ⊤ :=
  upperScalingExponent_eq_top_of_ball_eq_zero zero_lt_one rfl

private lemma scalingQuotient_eq_real_of_ne_zero {μ : Measure ℝ} {x ε : ℝ}
    (h0 : μ (Metric.ball x ε) ≠ 0) (htop : μ (Metric.ball x ε) ≠ ⊤) :
    (((Real.log ε)⁻¹ : ℝ) : EReal) * ENNReal.log (μ (Metric.ball x ε)) =
      ((Real.log ((μ (Metric.ball x ε)).toReal) / Real.log ε : ℝ) : EReal) := by
  have hlog : ENNReal.log (μ (Metric.ball x ε)) =
      (Real.log ((μ (Metric.ball x ε)).toReal) : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal htop]
    exact ennreal_log_ofReal_of_pos (ENNReal.toReal_pos h0 htop)
  rw [hlog, ← EReal.coe_mul, div_eq_inv_mul]

/-- When `μ` is finite and `μ (Metric.ball x ε) ≠ 0` for all `ε > 0`, `μ.lowerScalingExponent x`
coincides with the classical real-logarithm `liminf`. -/
theorem lowerScalingExponent_eq_of_forall_ball_ne_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    {x : ℝ} (hne : ∀ ε > 0, μ (Metric.ball x ε) ≠ 0) :
    lowerScalingExponent μ x =
      Filter.liminf
        (fun ε : ℝ ↦ ((Real.log ((μ (Metric.ball x ε)).toReal) / Real.log ε : ℝ) : EReal))
        (𝓝[>] 0) := by
  rw [lowerScalingExponent_def]
  refine liminf_congr ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact scalingQuotient_eq_real_of_ne_zero (hne ε hε) (measure_ne_top μ _)

/-- When `μ` is finite and `μ (Metric.ball x ε) ≠ 0` for all `ε > 0`, `μ.upperScalingExponent x`
coincides with the classical real-logarithm `limsup`. -/
theorem upperScalingExponent_eq_of_forall_ball_ne_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    {x : ℝ} (hne : ∀ ε > 0, μ (Metric.ball x ε) ≠ 0) :
    upperScalingExponent μ x =
      Filter.limsup
        (fun ε : ℝ ↦ ((Real.log ((μ (Metric.ball x ε)).toReal) / Real.log ε : ℝ) : EReal))
        (𝓝[>] 0) := by
  rw [upperScalingExponent_def]
  refine limsup_congr ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact scalingQuotient_eq_real_of_ne_zero (hne ε hε) (measure_ne_top μ _)

private lemma tendsto_const_div_log_nhdsGT_zero (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ ((c / Real.log ε : ℝ) : EReal)) (𝓝[>] 0) (𝓝 0) := by
  rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.tendsto_coe]
  exact tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero

/-- For any finite Borel measure `μ` on `ℝ` and `x : ℝ`, `0 ≤ μ.lowerScalingExponent x`. -/
theorem lowerScalingExponent_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    0 ≤ lowerScalingExponent μ x := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  · have huniv_pos : 0 < (μ Set.univ).toReal :=
      ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hμ) (measure_ne_top μ _)
    rw [lowerScalingExponent_def, ← (tendsto_const_div_log_nhdsGT_zero
      (Real.log ((μ Set.univ).toReal))).liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rcases eq_or_ne (μ (Metric.ball x ε)) 0 with h0 | hne
    · have hneg : (Real.log ε)⁻¹ < 0 := inv_lt_zero.2 (Real.log_neg hε.1 hε.2)
      rw [h0, ENNReal.log_zero, EReal.coe_mul_bot_of_neg hneg]; exact le_top
    · rw [scalingQuotient_eq_real_of_ne_zero hne (measure_ne_top μ _), EReal.coe_le_coe_iff]
      have hle : (μ (Metric.ball x ε)).toReal ≤ (μ Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))
      have hlog_le := Real.log_le_log (ENNReal.toReal_pos hne (measure_ne_top μ _)) hle
      exact div_le_div_of_nonpos_of_le (Real.log_neg hε.1 hε.2).le hlog_le

private lemma scalingQuotient_smul_add_eventually {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {x c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, μ (Metric.ball x ε) = ENNReal.ofReal c * ν (Metric.ball x ε)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (((Real.log ε)⁻¹ : ℝ) : EReal) * ENNReal.log (μ (Metric.ball x ε)) =
        ((Real.log c / Real.log ε : ℝ) : EReal) +
          (((Real.log ε)⁻¹ : ℝ) : EReal) * ENNReal.log (ν (Metric.ball x ε)) := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  filter_upwards [h, Ioo_mem_nhdsGT zero_lt_one] with ε hε hIoo
  have hneg : (Real.log ε)⁻¹ < 0 := inv_lt_zero.2 (Real.log_neg hIoo.1 hIoo.2)
  rcases eq_or_ne (ν (Metric.ball x ε)) 0 with hν0 | hνne
  · rw [hε, hν0, mul_zero, ENNReal.log_zero, EReal.coe_mul_bot_of_neg hneg,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  · have hμne : μ (Metric.ball x ε) ≠ 0 := by rw [hε]; exact mul_ne_zero hc0 hνne
    rw [scalingQuotient_eq_real_of_ne_zero hμne (measure_ne_top μ _),
      scalingQuotient_eq_real_of_ne_zero hνne (measure_ne_top ν _), ← EReal.coe_add]
    congr 1
    have htoReal : (μ (Metric.ball x ε)).toReal = c * (ν (Metric.ball x ε)).toReal := by
      rw [hε, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
    rw [htoReal, Real.log_mul hc.ne' (ENNReal.toReal_pos hνne (measure_ne_top ν _)).ne', add_div]

/-- If `μ` and `ν` agree up to a positive constant factor on all sufficiently small balls around
`x`, then `μ.lowerScalingExponent x = ν.lowerScalingExponent x`. -/
theorem lowerScalingExponent_congr_eventually_smul {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {x c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, μ (Metric.ball x ε) = ENNReal.ofReal c * ν (Metric.ball x ε)) :
    lowerScalingExponent μ x = lowerScalingExponent ν x := by
  rw [lowerScalingExponent_def, liminf_congr (scalingQuotient_smul_add_eventually hc h),
    lowerScalingExponent_def]
  have ht0 := tendsto_const_div_log_nhdsGT_zero (Real.log c)
  refine le_antisymm
    ((EReal.liminf_add_le (Or.inl (by rw [ht0.limsup_eq]; exact EReal.zero_ne_bot))
      (Or.inl (by rw [ht0.limsup_eq]; exact EReal.zero_ne_top))).trans_eq
      (by rw [ht0.limsup_eq, zero_add])) ?_
  have hle := @EReal.le_liminf_add ℝ (𝓝[>] 0)
    (fun ε ↦ ((Real.log c / Real.log ε : ℝ) : EReal))
    (fun ε ↦ (((Real.log ε)⁻¹ : ℝ) : EReal) * ENNReal.log (ν (Metric.ball x ε)))
  rwa [ht0.liminf_eq, zero_add] at hle

/-- If `μ` and `ν` agree up to a positive constant factor on all sufficiently small balls around
`x`, then `μ.upperScalingExponent x = ν.upperScalingExponent x`. -/
theorem upperScalingExponent_congr_eventually_smul {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {x c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, μ (Metric.ball x ε) = ENNReal.ofReal c * ν (Metric.ball x ε)) :
    upperScalingExponent μ x = upperScalingExponent ν x := by
  rw [upperScalingExponent_def, limsup_congr (scalingQuotient_smul_add_eventually hc h),
    upperScalingExponent_def]
  have ht0 := tendsto_const_div_log_nhdsGT_zero (Real.log c)
  refine le_antisymm
    ((EReal.limsup_add_le (Or.inl (by rw [ht0.limsup_eq]; exact EReal.zero_ne_bot))
      (Or.inl (by rw [ht0.limsup_eq]; exact EReal.zero_ne_top))).trans_eq
      (by rw [ht0.limsup_eq, zero_add])) ?_
  have hle := @EReal.le_limsup_add ℝ (𝓝[>] 0)
    (fun ε ↦ (((Real.log ε)⁻¹ : ℝ) : EReal) * ENNReal.log (ν (Metric.ball x ε)))
    (fun ε ↦ ((Real.log c / Real.log ε : ℝ) : EReal))
  rwa [ht0.liminf_eq, add_zero, add_comm] at hle

/-- If `μ` is uniformly `α`-Hölder continuous, then `(α : EReal) ≤ μ.lowerScalingExponent x` for
every `x : ℝ`. -/
theorem IsUniformHolder.le_lowerScalingExponent {α : ℝ} {μ : Measure ℝ}
    (hμ : IsUniformHolder α μ) (x : ℝ) : (α : EReal) ≤ lowerScalingExponent μ x := by
  rw [isUniformHolder_iff] at hμ
  obtain ⟨C, hC, hholder⟩ := hμ
  have htend : Tendsto
      (fun ε : ℝ ↦ ((α + Real.log (C * (2 : ℝ) ^ α) / Real.log ε : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (α : EReal)) := by
    rw [EReal.tendsto_coe]
    simpa [add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero)
  rw [lowerScalingExponent_def, ← htend.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  have hε1 : ε < 1 := by linarith [hε.2]
  have hvol : volume.real (Metric.ball x ε) = 2 * ε := by
    rw [Measure.real_def, Real.ball_eq_Ioo, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [hε.1])]
    ring
  obtain ⟨htop, hlt⟩ := hholder (Metric.ball x ε)
    (Real.ball_eq_Ioo x ε ▸ ordConnected_Ioo)
    (by rw [hvol]; linarith [hε.1]) (by rw [hvol]; linarith [hε.2])
  rcases eq_or_ne (μ (Metric.ball x ε)) 0 with h0 | hne
  · have hneg : (Real.log ε)⁻¹ < 0 := inv_lt_zero.2 (Real.log_neg hε.1 hε1)
    rw [h0, ENNReal.log_zero, EReal.coe_mul_bot_of_neg hneg]; exact le_top
  · rw [scalingQuotient_eq_real_of_ne_zero hne htop, EReal.coe_le_coe_iff]
    rw [hvol, Real.mul_rpow (by norm_num) hε.1.le, ← mul_assoc] at hlt
    have hlog_le := (Real.log_lt_log (ENNReal.toReal_pos hne htop) hlt).le
    rw [Real.log_mul (mul_pos hC (Real.rpow_pos_of_pos zero_lt_two α)).ne'
      (Real.rpow_pos_of_pos hε.1 α).ne', Real.log_rpow hε.1] at hlog_le
    have hlog_neg : Real.log ε < 0 := Real.log_neg hε.1 hε1
    have hdiv := div_le_div_of_nonpos_of_le hlog_neg.le hlog_le
    rwa [add_div, mul_div_assoc, div_self hlog_neg.ne, mul_one, add_comm] at hdiv

/-! ### 2. Two-sided local Laplace functional and scaling characterizations -/

/-- The two-sided local Laplace functional `L_μ(x, t) = ∫ y, exp (-2 t |x - y|) ∂μ`. -/
def localLaplace (μ : Measure ℝ) (x t : ℝ) : ℝ := ∫ y : ℝ, Real.exp (-2 * t * |x - y|) ∂μ

/-- Definitional formula for `PaperLib.MeasureTheory.Measure.localLaplace`. -/
theorem localLaplace_def (μ : Measure ℝ) (x t : ℝ) :
    localLaplace μ x t = ∫ y : ℝ, Real.exp (-2 * t * |x - y|) ∂μ := (rfl)

@[simp, grind =] theorem localLaplace_zero_measure (x t : ℝ) :
    localLaplace (0 : Measure ℝ) x t = 0 := by simp [localLaplace_def]

/-- For every Borel measure `μ` on `ℝ` and `x, t : ℝ`, `0 ≤ μ.localLaplace x t`. -/
theorem localLaplace_nonneg (μ : Measure ℝ) (x t : ℝ) : 0 ≤ localLaplace μ x t :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

private lemma integrable_exp_neg_two_abs (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : Integrable (fun y : ℝ ↦ Real.exp (-2 * t * |x - y|)) μ :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop) <| Eventually.of_forall fun y ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [abs_nonneg (x - y)]

/-- For finite `μ` and `0 ≤ t`, `μ.localLaplace x t ≤ (μ Set.univ).toReal`. -/
theorem localLaplace_le_univ (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    localLaplace μ x t ≤ (μ Set.univ).toReal :=
  (integral_mono (integrable_exp_neg_two_abs μ x ht) (integrable_const 1) fun y ↦
    Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (x - y)])).trans_eq (by simp [Measure.real_def])

/-- For a nonzero finite Borel measure `μ` on `ℝ` and `0 ≤ t`, `0 < μ.localLaplace x t`. -/
theorem localLaplace_pos {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0) (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : 0 < localLaplace μ x t := by
  rw [localLaplace_def, integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_neg_two_abs μ x ht)]
  have hsupp : Function.support (fun y : ℝ ↦ Real.exp (-2 * t * |x - y|)) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ (Real.exp_pos _).ne'
  rw [hsupp, pos_iff_ne_zero]; exact Measure.measure_univ_ne_zero.2 hμ

/-- For a finite Borel measure `μ` on `ℝ` and `0 ≤ t`, `x ↦ μ.localLaplace x t` is continuous. -/
theorem continuous_localLaplace_left (μ : Measure ℝ) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    Continuous fun x : ℝ ↦ localLaplace μ x t := by
  refine continuous_of_dominated
    (fun x ↦
      (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-2 * t * |x - y|)).aestronglyMeasurable)
    (fun x ↦ Eventually.of_forall fun y ↦ ?_) (integrable_const (1 : ℝ))
    (Eventually.of_forall fun _ ↦ by fun_prop)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  nlinarith [abs_nonneg (x - y)]

/-- Elementary lower bound `exp (-2) * (μ (Metric.ball x t⁻¹)).toReal ≤ μ.localLaplace x t` for
`t > 0`. -/
theorem exp_neg_two_mul_measure_ball_le_localLaplace (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ)
    {t : ℝ} (ht : 0 < t) :
    Real.exp (-2) * (μ (Metric.ball x t⁻¹)).toReal ≤ localLaplace μ x t := by
  have hsub : ∫ y in Metric.ball x t⁻¹, Real.exp (-2) ∂μ ≤
      ∫ y in Metric.ball x t⁻¹, Real.exp (-2 * t * |x - y|) ∂μ := by
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ _))
      (integrable_exp_neg_two_abs μ x ht.le).integrableOn measurableSet_ball fun y hy ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hy
    have hmul : t * |x - y| < 1 := by
      simpa [mul_inv_cancel₀ ht.ne'] using mul_lt_mul_of_pos_left hy ht
    exact Real.exp_le_exp.2 (by linarith)
  calc Real.exp (-2) * (μ (Metric.ball x t⁻¹)).toReal
      = ∫ _ in Metric.ball x t⁻¹, Real.exp (-2) ∂μ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    _ ≤ ∫ y in Metric.ball x t⁻¹, Real.exp (-2 * t * |x - y|) ∂μ := hsub
    _ ≤ localLaplace μ x t := setIntegral_le_integral (integrable_exp_neg_two_abs μ x ht.le)
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)

/-- Elementary upper bound
`μ.localLaplace x t ≤ (μ (Metric.ball x r)).toReal + exp (-2 t r) * (μ Set.univ).toReal` for
`0 ≤ t` and `r : ℝ`. -/
theorem localLaplace_le_measure_ball_add_exp (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (r : ℝ) :
    localLaplace μ x t ≤
      (μ (Metric.ball x r)).toReal + Real.exp (-2 * t * r) * (μ Set.univ).toReal := by
  have hint := integrable_exp_neg_two_abs μ x ht
  have h1 : ∫ y in Metric.ball x r, Real.exp (-2 * t * |x - y|) ∂μ ≤
      (μ (Metric.ball x r)).toReal :=
    (setIntegral_mono_on hint.integrableOn (integrableOn_const (measure_ne_top μ _))
      measurableSet_ball fun y _ ↦ Real.exp_le_one_iff.2
        (by nlinarith [abs_nonneg (x - y)])).trans_eq (by simp [Measure.real_def])
  have h2 : ∫ y in (Metric.ball x r)ᶜ, Real.exp (-2 * t * |x - y|) ∂μ ≤
      Real.exp (-2 * t * r) * (μ Set.univ).toReal := by
    calc ∫ y in (Metric.ball x r)ᶜ, Real.exp (-2 * t * |x - y|) ∂μ
        ≤ ∫ _ in (Metric.ball x r)ᶜ, Real.exp (-2 * t * r) ∂μ := by
          refine setIntegral_mono_on hint.integrableOn (integrableOn_const (measure_ne_top μ _))
            measurableSet_ball.compl fun y hy ↦ ?_
          have hge : r ≤ |x - y| := by simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hy
          exact Real.exp_le_exp.2 (by nlinarith)
      _ = Real.exp (-2 * t * r) * (μ (Metric.ball x r)ᶜ).toReal := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      _ ≤ Real.exp (-2 * t * r) * (μ Set.univ).toReal :=
          mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _)))
            (Real.exp_pos _).le
  rw [localLaplace_def, ← integral_add_compl measurableSet_ball hint]
  exact add_le_add h1 h2

private lemma tendsto_const_div_log_atTop' (c : ℝ) :
    Tendsto (fun t : ℝ ↦ ((c / Real.log t : ℝ) : EReal)) atTop (𝓝 0) := by
  rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.tendsto_coe]
  exact tendsto_const_nhds.div_atTop Real.tendsto_log_atTop

private lemma tendsto_one_div_nat_add (k : ℕ) :
    Tendsto (fun n : ℕ ↦ 1 / ((n + k : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat k)
  exact h.congr fun n ↦ by simp [Function.comp_apply, one_div]

private lemma tendsto_log_div_rpow_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.log t / t ^ c) atTop (𝓝 0) := by
  have hdom : Tendsto (fun t : ℝ ↦ (2 / c) * t ^ (-(c / 2))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop (half_pos hc)).const_mul (2 / c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
    exact div_nonneg (Real.log_pos ht1).le (Real.rpow_pos_of_pos (zero_lt_one.trans ht1) _).le
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlog_le : (c / 2) * Real.log t ≤ t ^ (c / 2) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 (c / 2))
      rw [Real.log_rpow ht0] at h1; linarith
    have hlog_t : Real.log t ≤ (2 / c) * t ^ (c / 2) := by
      have hm := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 2 / c)
      field_simp [hc.ne'] at hm ⊢; linarith
    calc Real.log t / t ^ c
        ≤ ((2 / c) * t ^ (c / 2)) / t ^ c :=
          div_le_div_of_nonneg_right hlog_t (Real.rpow_pos_of_pos ht0 c).le
      _ = (2 / c) * t ^ (-(c / 2)) := by rw [mul_div_assoc, ← Real.rpow_sub ht0]; congr 2; ring

private lemma filter_map_inv_atTop_eq_nhdsGT_zero' :
    Filter.map (fun t : ℝ ↦ t⁻¹) atTop = 𝓝[>] (0 : ℝ) := by
  ext s; rw [mem_map, Metric.mem_nhdsWithin_iff]
  constructor
  · rintro hs
    obtain ⟨M, hM⟩ := mem_atTop_sets.1 hs
    refine ⟨(max M 1)⁻¹, inv_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_right M 1)), fun ε hε ↦ ?_⟩
    have hε_lt : ε < (max M 1)⁻¹ := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε.2] using hε.1
    have hinv_gt : max M 1 < ε⁻¹ := by simpa [inv_inv] using inv_strictAnti₀ hε.2 hε_lt
    simpa [inv_inv] using hM ε⁻¹ ((le_max_left M 1).trans hinv_gt.le)
  · rintro ⟨δ, hδ, hs⟩
    filter_upwards [eventually_gt_atTop δ⁻¹] with t ht
    apply hs; refine ⟨?_, inv_pos.2 ((inv_pos.2 hδ).trans ht)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (inv_pos.2 ((inv_pos.2 hδ).trans ht))]
    simpa [inv_inv] using inv_strictAnti₀ (inv_pos.2 hδ) ht

private lemma tendsto_log_localLaplace_bot_of_ball_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {w r₀ : ℝ} (hr₀ : 0 < r₀) (hball : μ (Metric.ball w r₀) = 0) :
    Tendsto (fun t : ℝ ↦ ((Real.log (localLaplace μ w t) / Real.log t : ℝ) : EReal))
      atTop (𝓝 ⊥) := by
  have huniv : 0 < (μ Set.univ).toReal :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hμ) (measure_ne_top μ _)
  rw [EReal.tendsto_nhds_bot_iff_real]; intro x
  have hev1 : ∀ᶠ t : ℝ in atTop, Real.log ((μ Set.univ).toReal) / Real.log t < 1 :=
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).eventually (gt_mem_nhds zero_lt_one)
  have hlog_t : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using tendsto_log_div_rpow_atTop zero_lt_one
  have hev2 : ∀ᶠ t : ℝ in atTop, Real.log t / t < 2 * r₀ / (|x| + 2) :=
    hlog_t.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev1, hev2, eventually_gt_atTop (1 : ℝ)] with t ht_u ht_r ht1
  rw [EReal.coe_lt_coe_iff]
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog_pos : 0 < Real.log t := Real.log_pos ht1
  have hle := localLaplace_le_measure_ball_add_exp μ w ht0.le r₀
  rw [hball, ENNReal.toReal_zero, zero_add] at hle
  have hlog := Real.log_le_log (localLaplace_pos hμ w ht0.le) hle
  rw [Real.log_mul (Real.exp_pos _).ne' huniv.ne', Real.log_exp] at hlog
  have hdiv : Real.log (localLaplace μ w t) / Real.log t ≤
      (-2 * t * r₀) / Real.log t + Real.log ((μ Set.univ).toReal) / Real.log t :=
    (div_le_div_of_nonneg_right hlog hlog_pos.le).trans_eq (add_div _ _ _)
  have hmul := (div_lt_div_iff₀ ht0 (by positivity)).1 ht_r
  have hneg_lt : (-2 * t * r₀) / Real.log t < -(|x| + 2) :=
    (div_lt_iff₀ hlog_pos).2 (by linarith)
  linarith [neg_abs_le x]

/-- **Laplace lower scaling identity (real logarithm)**: for a nonzero finite Borel measure `μ` on
`ℝ` and `w : ℝ`, `liminf_{t → ∞} (log L_μ(w, t) / log t) = -d_μ^+(w)`. -/
theorem liminf_log_localLaplace_div_log {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0) (w : ℝ) :
    Filter.liminf (fun t : ℝ ↦ ((Real.log (localLaplace μ w t) / Real.log t : ℝ) : EReal))
      Filter.atTop = -upperScalingExponent μ w := by
  by_cases hzero : ∃ r₀ > 0, μ (Metric.ball w r₀) = 0
  · obtain ⟨r₀, hr₀, hball⟩ := hzero
    rw [upperScalingExponent_eq_top_of_ball_eq_zero hr₀ hball, EReal.neg_top]
    exact (tendsto_log_localLaplace_bot_of_ball_eq_zero hμ hr₀ hball).liminf_eq
  · push Not at hzero
    let g : ℝ → EReal := fun ε ↦
      ((Real.log ((μ (Metric.ball w ε)).toReal) / Real.log ε : ℝ) : EReal)
    have hup : upperScalingExponent μ w = Filter.limsup g (𝓝[>] 0) :=
      upperScalingExponent_eq_of_forall_ball_ne_zero hzero
    have hlower : -upperScalingExponent μ w ≤ Filter.liminf
        (fun t : ℝ ↦ ((Real.log (localLaplace μ w t) / Real.log t : ℝ) : EReal)) atTop := by
      rw [hup, ← filter_map_inv_atTop_eq_nhdsGT_zero', ← Filter.limsup_comp, ← EReal.liminf_neg]
      have hinv : Filter.liminf (-(g ∘ fun t : ℝ ↦ t⁻¹)) atTop =
          Filter.liminf (fun t : ℝ ↦
            ((Real.log ((μ (Metric.ball w t⁻¹)).toReal) / Real.log t : ℝ) : EReal)) atTop := by
        refine liminf_congr ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with t _
        dsimp only [Pi.neg_apply, Function.comp_apply, g]
        rw [← EReal.coe_neg, Real.log_inv, div_neg, neg_neg]
      rw [hinv]
      have hadd := @EReal.le_liminf_add ℝ atTop
        (fun t : ℝ ↦ (((-2 : ℝ) / Real.log t : ℝ) : EReal))
        (fun t : ℝ ↦ ((Real.log ((μ (Metric.ball w t⁻¹)).toReal) / Real.log t : ℝ) : EReal))
      rw [(tendsto_const_div_log_atTop' (-2)).liminf_eq, zero_add] at hadd
      refine hadd.trans (liminf_le_liminf ?_)
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hb_pos : 0 < (μ (Metric.ball w t⁻¹)).toReal :=
        ENNReal.toReal_pos (hzero t⁻¹ (inv_pos.2 ht0)) (measure_ne_top μ _)
      have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hb_pos)
        (exp_neg_two_mul_measure_ball_le_localLaplace μ w ht0)
      rw [Real.log_mul (Real.exp_pos _).ne' hb_pos.ne', Real.log_exp] at hlog
      dsimp only [Pi.add_apply]; rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← add_div]
      exact div_le_div_of_nonneg_right hlog (Real.log_pos ht1).le
    refine le_antisymm ?_ hlower
    have hle_zero : Filter.liminf
        (fun t : ℝ ↦ ((Real.log (localLaplace μ w t) / Real.log t : ℝ) : EReal)) atTop ≤ 0 := by
      rw [← (tendsto_const_div_log_atTop' (Real.log ((μ Set.univ).toReal))).liminf_eq]
      refine liminf_le_liminf ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
      have ht0 : 0 < t := zero_lt_one.trans ht1
      rw [EReal.coe_le_coe_iff]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (localLaplace_pos hμ w ht0.le) (localLaplace_le_univ μ w ht0.le))
        (Real.log_pos ht1).le
    rcases ((lowerScalingExponent_nonneg μ w).trans
        (lowerScalingExponent_le_upperScalingExponent μ w)).eq_or_lt with hd0 | _
    · rw [← hd0, neg_zero]; exact hle_zero
    · rw [EReal.le_neg]
      refine le_of_forall_lt_imp_le_of_dense fun z hz ↦ ?_
      rcases le_or_gt z 0 with hz_nonpos | hz_pos
      · exact hz_nonpos.trans (EReal.neg_nonneg.2 hle_zero)
      · lift z to ℝ using ⟨hz.ne_top, (EReal.bot_lt_zero.trans hz_pos).ne'⟩
        have γ_pos : 0 < z := EReal.coe_pos.1 hz_pos
        suffices ∀ n : ℕ, Filter.liminf
            (fun t : ℝ ↦ ((Real.log (localLaplace μ w t) / Real.log t : ℝ) : EReal)) atTop ≤
            ((-(z / (1 + 1 / ((n + 1 : ℕ) : ℝ))) + 1 / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) by
          have hlim : Tendsto (fun n : ℕ ↦
              ((-(z / (1 + 1 / ((n + 1 : ℕ) : ℝ))) + 1 / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal))
              atTop (𝓝 ((-z : ℝ) : EReal)) := by
            rw [EReal.tendsto_coe]
            have hinv := tendsto_one_div_nat_add 1
            have hden : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
              simpa [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
            simpa [div_one, add_zero] using
              (((tendsto_const_nhds (x := z)).div hden one_ne_zero).neg).add hinv
          exact EReal.le_neg_of_le_neg (ge_of_tendsto' hlim this)
        intro n
        let δ : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
        let β : ℝ := 1 + δ
        have hδ0 : 0 < δ := by dsimp only [δ]; positivity
        have hβ1 : 1 < β := by dsimp only [β]; linarith
        have hβ0 : 0 < β := zero_lt_one.trans hβ1
        have hfreq_g : ∃ᶠ ε : ℝ in 𝓝[>] 0, (z : EReal) < g ε :=
          frequently_lt_of_lt_limsup (by isBoundedDefault) (hup ▸ hz)
        have hinv_top : Tendsto (fun ε : ℝ ↦ ε⁻¹) (𝓝[>] (0 : ℝ)) atTop := by
          rw [Tendsto, ← filter_map_inv_atTop_eq_nhdsGT_zero', Filter.map_map]; simp
        have ht_top : Tendsto (fun ε : ℝ ↦ ε ^ (-β)) (𝓝[>] (0 : ℝ)) atTop := by
          refine ((tendsto_rpow_atTop hβ0).comp hinv_top).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε hε
          dsimp only [Function.comp_apply]; rw [Real.inv_rpow hε.le, Real.rpow_neg hε.le]
        have hev_exp : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), Real.exp (-2 * ε ^ (-β) * ε) ≤ ε ^ z := by
          have hev := ((tendsto_log_div_rpow_atTop (sub_pos.2 hβ1)).comp hinv_top).eventually
            (gt_mem_nhds (by positivity : 0 < 2 / z))
          filter_upwards [hev, Ioo_mem_nhdsGT zero_lt_one] with ε hε hIoo
          dsimp only [Function.comp_apply] at hε
          have hε0 : 0 < ε := hIoo.1
          have hlt := (div_lt_iff₀ (Real.rpow_pos_of_pos (inv_pos.2 hε0) _)).1 hε
          have hprod : (ε⁻¹) ^ (β - 1) = ε ^ (-β) * ε := by
            rw [Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le,
              show -(β - 1) = -β + 1 by ring, Real.rpow_add hε0, Real.rpow_one]
          rw [Real.log_inv, hprod] at hlt
          have hineq : -2 * ε ^ (-β) * ε ≤ z * Real.log ε := by
            have hm := mul_lt_mul_of_pos_left hlt γ_pos
            field_simp [γ_pos.ne'] at hm; linarith
          exact (Real.exp_le_exp.2 hineq).trans_eq (by rw [mul_comm, ← Real.rpow_def_of_pos hε0])
        let K : ℝ := 1 + (μ Set.univ).toReal
        have hK_pos : 0 < K := by dsimp only [K]; positivity
        have hfreq_eps : ∃ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
            1 < ε ^ (-β) ∧ localLaplace μ w (ε ^ (-β)) ≤ K * (ε ^ (-β)) ^ (-(z / β)) := by
          refine (hfreq_g.and_eventually (hev_exp.and
              ((ht_top.eventually_gt_atTop 1).and (Ioo_mem_nhdsGT zero_lt_one)))).mono
            fun ε ⟨hgε, hexpε, ht1, hIoo⟩ ↦ ⟨ht1, ?_⟩
          have hε0 : 0 < ε := hIoo.1
          rw [EReal.coe_lt_coe_iff] at hgε
          have hlog_le := (lt_div_iff_of_neg (Real.log_neg hε0 hIoo.2)).1 hgε
          have hball_le : (μ (Metric.ball w ε)).toReal ≤ ε ^ z := by
            rw [Real.rpow_def_of_pos hε0, mul_comm]
            exact (Real.exp_log (ENNReal.toReal_pos (hzero ε hε0)
              (measure_ne_top μ _))).symm.trans_le (Real.exp_le_exp.2 hlog_le.le)
          have hrpow_eq : ε ^ z = (ε ^ (-β)) ^ (-(z / β)) := by
            rw [← Real.rpow_mul hε0.le, show -β * -(z / β) = z by field_simp [hβ0.ne']]
          calc localLaplace μ w (ε ^ (-β))
              ≤ (μ (Metric.ball w ε)).toReal +
                  Real.exp (-2 * ε ^ (-β) * ε) * (μ Set.univ).toReal :=
                localLaplace_le_measure_ball_add_exp μ w (zero_lt_one.trans ht1).le ε
            _ ≤ ε ^ z + ε ^ z * (μ Set.univ).toReal := by gcongr
            _ = K * (ε ^ (-β)) ^ (-(z / β)) := by rw [hrpow_eq]; dsimp only [K]; ring
        have hfreq_t : ∃ᶠ t : ℝ in atTop, 1 < t ∧ localLaplace μ w t ≤ K * t ^ (-(z / β)) :=
          fun hev ↦ hfreq_eps (ht_top.eventually hev)
        have hev_K : ∀ᶠ t : ℝ in atTop, Real.log K / Real.log t < δ :=
          (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).eventually (gt_mem_nhds hδ0)
        refine liminf_le_of_frequently_le' <| (hfreq_t.and_eventually hev_K).mono
          fun t ⟨⟨ht1, hLt⟩, hKt⟩ ↦ ?_
        rw [EReal.coe_le_coe_iff]; have ht0 : 0 < t := zero_lt_one.trans ht1
        have hlog := Real.log_le_log (localLaplace_pos hμ w ht0.le) hLt
        rw [Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos ht0 _).ne', Real.log_rpow ht0] at hlog
        have hdiv := (div_le_div_of_nonneg_right hlog (Real.log_pos ht1).le).trans_eq
          (by rw [add_div, mul_div_assoc, div_self (Real.log_pos ht1).ne', mul_one])
        dsimp only [β, δ] at hdiv hKt ⊢; linarith

/-- **Laplace upper scaling identity (real logarithm)**: for a nonzero finite Borel measure `μ` on
`ℝ` and `w : ℝ`, `limsup_{t → ∞} (log L_μ(w, t) / log t) = -d_μ^-(w)`. -/
theorem limsup_log_localLaplace_div_log {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0) (w : ℝ) :
    Filter.limsup (fun t : ℝ ↦ ((Real.log (localLaplace μ w t) / Real.log t : ℝ) : EReal))
      Filter.atTop = -lowerScalingExponent μ w := by
  by_cases hzero : ∃ r₀ > 0, μ (Metric.ball w r₀) = 0
  · obtain ⟨r₀, hr₀, hball⟩ := hzero
    rw [lowerScalingExponent_eq_top_of_ball_eq_zero hr₀ hball, EReal.neg_top]
    exact (tendsto_log_localLaplace_bot_of_ball_eq_zero hμ hr₀ hball).limsup_eq
  · push Not at hzero
    let g : ℝ → EReal := fun ε ↦
      ((Real.log ((μ (Metric.ball w ε)).toReal) / Real.log ε : ℝ) : EReal)
    have hlow : lowerScalingExponent μ w = Filter.liminf g (𝓝[>] 0) :=
      lowerScalingExponent_eq_of_forall_ball_ne_zero hzero
    have hlower : -lowerScalingExponent μ w ≤ Filter.limsup
        (fun t : ℝ ↦ ((Real.log (localLaplace μ w t) / Real.log t : ℝ) : EReal)) atTop := by
      rw [hlow, ← filter_map_inv_atTop_eq_nhdsGT_zero', ← Filter.liminf_comp, ← EReal.limsup_neg]
      have hinv : Filter.limsup (-(g ∘ fun t : ℝ ↦ t⁻¹)) atTop =
          Filter.limsup (fun t : ℝ ↦
            ((Real.log ((μ (Metric.ball w t⁻¹)).toReal) / Real.log t : ℝ) : EReal)) atTop := by
        refine limsup_congr ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with t _
        dsimp only [Pi.neg_apply, Function.comp_apply, g]
        rw [← EReal.coe_neg, Real.log_inv, div_neg, neg_neg]
      rw [hinv]
      have hadd := @EReal.le_limsup_add ℝ atTop
        (fun t : ℝ ↦ ((Real.log ((μ (Metric.ball w t⁻¹)).toReal) / Real.log t : ℝ) : EReal))
        (fun t : ℝ ↦ (((-2 : ℝ) / Real.log t : ℝ) : EReal))
      rw [(tendsto_const_div_log_atTop' (-2)).liminf_eq, add_zero] at hadd
      refine hadd.trans (limsup_le_limsup ?_)
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hb_pos : 0 < (μ (Metric.ball w t⁻¹)).toReal :=
        ENNReal.toReal_pos (hzero t⁻¹ (inv_pos.2 ht0)) (measure_ne_top μ _)
      have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hb_pos)
        (exp_neg_two_mul_measure_ball_le_localLaplace μ w ht0)
      rw [Real.log_mul (Real.exp_pos _).ne' hb_pos.ne', Real.log_exp] at hlog
      dsimp only [Pi.add_apply]; rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← add_div, add_comm]
      exact div_le_div_of_nonneg_right hlog (Real.log_pos ht1).le
    refine le_antisymm ?_ hlower
    have hle_zero : Filter.limsup
        (fun t : ℝ ↦ ((Real.log (localLaplace μ w t) / Real.log t : ℝ) : EReal)) atTop ≤ 0 := by
      rw [← (tendsto_const_div_log_atTop' (Real.log ((μ Set.univ).toReal))).limsup_eq]
      refine limsup_le_limsup ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
      have ht0 : 0 < t := zero_lt_one.trans ht1; rw [EReal.coe_le_coe_iff]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (localLaplace_pos hμ w ht0.le) (localLaplace_le_univ μ w ht0.le))
        (Real.log_pos ht1).le
    rcases (lowerScalingExponent_nonneg μ w).eq_or_lt with hd0 | _
    · rw [← hd0, neg_zero]; exact hle_zero
    · rw [EReal.le_neg]; refine le_of_forall_lt_imp_le_of_dense fun z hz ↦ ?_
      rcases le_or_gt z 0 with hz_nonpos | hz_pos
      · exact hz_nonpos.trans (EReal.neg_nonneg.2 hle_zero)
      · lift z to ℝ using ⟨hz.ne_top, (EReal.bot_lt_zero.trans hz_pos).ne'⟩
        have γ_pos : 0 < z := EReal.coe_pos.1 hz_pos
        suffices ∀ n : ℕ, Filter.limsup
            (fun t : ℝ ↦ ((Real.log (localLaplace μ w t) / Real.log t : ℝ) : EReal)) atTop ≤
            ((-(1 - 1 / ((n + 2 : ℕ) : ℝ)) * z : ℝ) : EReal) by
          have hlim : Tendsto (fun n : ℕ ↦ ((-(1 - 1 / ((n + 2 : ℕ) : ℝ)) * z : ℝ) : EReal))
              atTop (𝓝 ((-z : ℝ) : EReal)) := by
            rw [EReal.tendsto_coe]
            have h1 : Tendsto (fun n : ℕ ↦ -(1 - 1 / ((n + 2 : ℕ) : ℝ))) atTop (𝓝 (-1)) := by
              simpa [sub_zero] using
                ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_nat_add 2)).neg
            simpa [neg_one_mul] using h1.mul (tendsto_const_nhds (x := z))
          exact EReal.le_neg_of_le_neg (ge_of_tendsto' hlim this)
        intro n; let β : ℝ := 1 - 1 / ((n + 2 : ℕ) : ℝ)
        have hβ0 : 0 < β := by
          dsimp only [β]
          have hgt : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
          linarith [(div_lt_one (zero_lt_one.trans hgt)).2 hgt]
        have hβ1 : β < 1 := by
          dsimp only [β]; linarith [show (0 : ℝ) < 1 / (n + 2 : ℕ) by positivity]
        have hev_g : ∀ᶠ ε : ℝ in 𝓝[>] 0, (z : EReal) < g ε :=
          Filter.eventually_lt_of_lt_liminf (hlow ▸ hz) (by isBoundedDefault)
        have hev_ball : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (μ (Metric.ball w ε)).toReal ≤ ε ^ z := by
          filter_upwards [hev_g, Ioo_mem_nhdsGT zero_lt_one] with ε hgε hIoo
          rw [EReal.coe_lt_coe_iff] at hgε
          have hlog_le := (lt_div_iff_of_neg (Real.log_neg hIoo.1 hIoo.2)).1 hgε
          rw [Real.rpow_def_of_pos hIoo.1, mul_comm]
          exact (Real.exp_log (ENNReal.toReal_pos (hzero ε hIoo.1)
            (measure_ne_top μ _))).symm.trans_le (Real.exp_le_exp.2 hlog_le.le)
        have hr_nhds : Tendsto (fun t : ℝ ↦ t ^ (-β)) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.2 ⟨tendsto_rpow_neg_atTop hβ0,
            (eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ Real.rpow_pos_of_pos ht _⟩
        have hev_exp : ∀ᶠ t : ℝ in atTop, Real.exp (-2 * t * t ^ (-β)) ≤ t ^ (-β * z) := by
          filter_upwards [(tendsto_log_div_rpow_atTop (sub_pos.2 hβ1)).eventually
            (gt_mem_nhds (by positivity : 0 < 2 / (β * z))),
            eventually_gt_atTop (1 : ℝ)] with t ht ht1
          have ht0 : 0 < t := zero_lt_one.trans ht1
          have hlt := (div_lt_iff₀ (Real.rpow_pos_of_pos ht0 _)).1 ht
          have hprod : t ^ (1 - β) = t * t ^ (-β) := by
            rw [show 1 - β = 1 + -β by ring, Real.rpow_add ht0, Real.rpow_one]
          rw [hprod] at hlt
          have hineq : -2 * t * t ^ (-β) ≤ -β * z * Real.log t := by
            have hm := mul_lt_mul_of_pos_left hlt (mul_pos hβ0 γ_pos)
            field_simp [(mul_pos hβ0 γ_pos).ne'] at hm; linarith
          exact (Real.exp_le_exp.2 hineq).trans_eq (by rw [mul_comm, ← Real.rpow_def_of_pos ht0])
        let K : ℝ := 1 + (μ Set.univ).toReal
        have hK_pos : 0 < K := by dsimp only [K]; positivity
        have hdom_lim : Tendsto (fun t : ℝ ↦ ((Real.log K / Real.log t + (-β * z) : ℝ) : EReal))
            atTop (𝓝 ((-β * z : ℝ) : EReal)) := by
          rw [EReal.tendsto_coe]
          simpa [zero_add] using
            (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
        rw [← hdom_lim.limsup_eq]; refine limsup_le_limsup ?_
        filter_upwards [hr_nhds.eventually hev_ball, hev_exp, eventually_gt_atTop (1 : ℝ)]
          with t hbt hexp ht1
        have ht0 : 0 < t := zero_lt_one.trans ht1
        have hball_t : (μ (Metric.ball w (t ^ (-β)))).toReal ≤ t ^ (-β * z) := by
          simpa [← Real.rpow_mul ht0.le] using hbt
        have hLt : localLaplace μ w t ≤ K * t ^ (-β * z) := by
          calc localLaplace μ w t
              ≤ (μ (Metric.ball w (t ^ (-β)))).toReal +
                  Real.exp (-2 * t * t ^ (-β)) * (μ Set.univ).toReal :=
                localLaplace_le_measure_ball_add_exp μ w ht0.le (t ^ (-β))
            _ ≤ t ^ (-β * z) + t ^ (-β * z) * (μ Set.univ).toReal := by gcongr
            _ = K * t ^ (-β * z) := by dsimp only [K]; ring
        have hlog := Real.log_le_log (localLaplace_pos hμ w ht0.le) hLt
        rw [Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos ht0 _).ne', Real.log_rpow ht0] at hlog
        rw [EReal.coe_le_coe_iff]
        exact (div_le_div_of_nonneg_right hlog (Real.log_pos ht1).le).trans_eq
          (by rw [add_div, mul_div_assoc, div_self (Real.log_pos ht1).ne', mul_one])

/-- **Laplace lower scaling identity (extended logarithm)**: for any finite Borel measure `μ` on `ℝ`
(including `μ = 0`) and `w : ℝ`,
`liminf_{t → ∞} ((log t)⁻¹ * ENNReal.log (ENNReal.ofReal (L_μ(w, t)))) = -d_μ^+(w)`. -/
theorem liminf_ennreal_log_localLaplace_div_log (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℝ) :
    Filter.liminf
      (fun t : ℝ ↦ (((Real.log t)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (localLaplace μ w t)))
      Filter.atTop = -upperScalingExponent μ w := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [upperScalingExponent_zero_measure, EReal.neg_top]
    refine (liminf_congr ?_).trans (liminf_const ⊥)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
    rw [localLaplace_zero_measure, ENNReal.ofReal_zero, ENNReal.log_zero,
      EReal.coe_mul_bot_of_pos (inv_pos.2 (Real.log_pos ht1))]
  · rw [← liminf_log_localLaplace_div_log hμ w]; refine liminf_congr ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
    rw [ennreal_log_ofReal_of_pos (localLaplace_pos hμ w (zero_lt_one.trans ht1).le),
      ← EReal.coe_mul, div_eq_inv_mul]

/-- **Laplace upper scaling identity (extended logarithm)**: for any finite Borel measure `μ` on `ℝ`
(including `μ = 0`) and `w : ℝ`,
`limsup_{t → ∞} ((log t)⁻¹ * ENNReal.log (ENNReal.ofReal (L_μ(w, t)))) = -d_μ^-(w)`. -/
theorem limsup_ennreal_log_localLaplace_div_log (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℝ) :
    Filter.limsup
      (fun t : ℝ ↦ (((Real.log t)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (localLaplace μ w t)))
      Filter.atTop = -lowerScalingExponent μ w := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [lowerScalingExponent_zero_measure, EReal.neg_top]
    refine (limsup_congr ?_).trans (limsup_const ⊥)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
    rw [localLaplace_zero_measure, ENNReal.ofReal_zero, ENNReal.log_zero,
      EReal.coe_mul_bot_of_pos (inv_pos.2 (Real.log_pos ht1))]
  · rw [← limsup_log_localLaplace_div_log hμ w]; refine limsup_congr ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
    rw [ennreal_log_ofReal_of_pos (localLaplace_pos hμ w (zero_lt_one.trans ht1).le),
      ← EReal.coe_mul, div_eq_inv_mul]

/-- **`G_δ` criterion for `d_μ^+(w) = ⊤`**: for any finite Borel measure `μ` on `ℝ` and `w : ℝ`,
`μ.upperScalingExponent w = ⊤` iff for all `l, n, k ≥ 1` there exists `t ≥ k` with
`t ^ l * μ.localLaplace w t < 1 / n`. -/
theorem upperScalingExponent_eq_top_iff_forall (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℝ) :
    upperScalingExponent μ w = ⊤ ↔
      ∀ l n k : ℕ, 1 ≤ l → 1 ≤ n → 1 ≤ k →
        ∃ t : ℝ, (k : ℝ) ≤ t ∧ t ^ (l : ℝ) * localLaplace μ w t < 1 / (n : ℝ) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp only [upperScalingExponent_zero_measure, localLaplace_zero_measure, mul_zero, true_iff]
    exact fun _ n k _ hn _ ↦ ⟨k, le_rfl, by positivity⟩
  · constructor
    · intro htop l n k _ hn _
      have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
      have hbot : Filter.liminf
          (fun t : ℝ ↦ ((Real.log (localLaplace μ w t) / Real.log t : ℝ) : EReal)) atTop <
          ((-((l : ℝ) + 1) : ℝ) : EReal) := by
        rw [liminf_log_localLaplace_div_log hμ w, htop, EReal.neg_top]; exact EReal.bot_lt_coe _
      have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hbot
      have hev_inv : ∀ᶠ t : ℝ in atTop, t ^ (-1 : ℝ) < 1 / (n : ℝ) :=
        (tendsto_rpow_neg_atTop zero_lt_one).eventually (gt_mem_nhds (by positivity))
      obtain ⟨t, hlt, hinv, ht_ge⟩ := (hfreq.and_eventually
        (hev_inv.and (eventually_ge_atTop (max (k : ℝ) 2)))).exists
      have ht1 : 1 < t := by linarith [le_max_right (k : ℝ) 2]
      have ht0 : 0 < t := zero_lt_one.trans ht1
      rw [EReal.coe_lt_coe_iff] at hlt; have hlog := (div_lt_iff₀ (Real.log_pos ht1)).1 hlt
      have hL_lt : localLaplace μ w t < t ^ (-((l : ℝ) + 1)) := by
        rw [Real.rpow_def_of_pos ht0, mul_comm]
        exact (Real.exp_log (localLaplace_pos hμ w ht0.le)).symm.trans_lt (Real.exp_lt_exp.2 hlog)
      refine ⟨t, (le_max_left (k : ℝ) 2).trans ht_ge, ?_⟩
      calc t ^ (l : ℝ) * localLaplace μ w t
          < t ^ (l : ℝ) * t ^ (-((l : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hL_lt (Real.rpow_pos_of_pos ht0 _)
        _ = t ^ (-1 : ℝ) := by rw [← Real.rpow_add ht0]; congr 1; ring
        _ < 1 / (n : ℝ) := hinv
    · intro h
      have hlim_bot : Filter.liminf
          (fun t : ℝ ↦ ((Real.log (localLaplace μ w t) / Real.log t : ℝ) : EReal)) atTop = ⊥ := by
        rw [eq_bot_iff]
        suffices ∀ l : ℕ, 1 ≤ l → Filter.liminf
            (fun t : ℝ ↦ ((Real.log (localLaplace μ w t) / Real.log t : ℝ) : EReal)) atTop ≤
            ((-(l : ℝ) : ℝ) : EReal) by
          have htend : Tendsto (fun n : ℕ ↦ ((-((n + 1 : ℕ) : ℝ) : ℝ) : EReal)) atTop (𝓝 ⊥) := by
            rw [EReal.tendsto_nhds_bot_iff_real]; intro x
            refine Filter.eventually_atTop.2 ⟨⌈-x⌉₊, fun n hn ↦ EReal.coe_lt_coe_iff.2 ?_⟩
            have hnx : -x ≤ (n : ℝ) := (Nat.le_ceil (-x)).trans (by exact_mod_cast hn)
            linarith [Nat.cast_add_one (R := ℝ) n]
          exact ge_of_tendsto' htend fun n ↦ this (n + 1) (Nat.succ_pos n)
        intro l hl; refine liminf_le_of_frequently_le' (Filter.frequently_atTop.2 fun M ↦ ?_)
        let k : ℕ := max 2 ⌈M⌉₊
        obtain ⟨t, htk, hlt⟩ := h l 1 k hl le_rfl (le_trans (by norm_num) (le_max_left 2 ⌈M⌉₊))
        have ht2 : (2 : ℝ) ≤ t := (by exact_mod_cast le_max_left 2 ⌈M⌉₊ : (2 : ℝ) ≤ k).trans htk
        have ht1 : 1 < t := by linarith
        have ht0 : 0 < t := zero_lt_one.trans ht1
        have hceil_k : (⌈M⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 2 ⌈M⌉₊
        refine ⟨t, (Nat.le_ceil M).trans (hceil_k.trans htk), EReal.coe_le_coe_iff.2 ?_⟩
        have hlt1 : t ^ (l : ℝ) * localLaplace μ w t < 1 := by simpa using hlt
        have hlog := Real.log_neg (mul_pos (Real.rpow_pos_of_pos ht0 _)
          (localLaplace_pos hμ w ht0.le)) hlt1
        rw [Real.log_mul (Real.rpow_pos_of_pos ht0 _).ne' (localLaplace_pos hμ w ht0.le).ne',
          Real.log_rpow ht0] at hlog
        exact (div_le_iff₀ (Real.log_pos ht1)).2 (by linarith)
      rw [liminf_log_localLaplace_div_log hμ w] at hlim_bot
      exact EReal.neg_eq_bot_iff.1 hlim_bot

/-- **`G_δ` criterion for `d_μ^-(w) = 0`**: for any finite Borel measure `μ` on `ℝ` and `w : ℝ`,
`μ.lowerScalingExponent w = 0` iff for all `l, n, k ≥ 1` there exists `t ≥ k` with
`n < t ^ (1 / l) * μ.localLaplace w t`. -/
theorem lowerScalingExponent_eq_zero_iff_forall (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℝ) :
    lowerScalingExponent μ w = 0 ↔
      ∀ l n k : ℕ, 1 ≤ l → 1 ≤ n → 1 ≤ k →
        ∃ t : ℝ, (k : ℝ) ≤ t ∧ (n : ℝ) < t ^ (1 / (l : ℝ)) * localLaplace μ w t := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp only [lowerScalingExponent_zero_measure, EReal.top_ne_zero, localLaplace_zero_measure,
      mul_zero, false_iff, not_forall]
    exact ⟨1, 1, 1, le_rfl, le_rfl, le_rfl, fun ⟨_, _, h⟩ ↦ by norm_num at h⟩
  · constructor
    · intro h0 l n k hl _ _
      have hl_pos : 0 < (l : ℝ) := by exact_mod_cast hl
      let δ : ℝ := 1 / (2 * (l : ℝ))
      have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
      have hgt : ((-δ : ℝ) : EReal) < Filter.limsup
          (fun t : ℝ ↦ ((Real.log (localLaplace μ w t) / Real.log t : ℝ) : EReal)) atTop := by
        rw [limsup_log_localLaplace_div_log hμ w, h0, neg_zero]
        exact EReal.coe_neg'.2 (neg_lt_zero.2 hδ_pos)
      have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault) hgt
      have hev_large : ∀ᶠ t : ℝ in atTop, (n : ℝ) < t ^ δ :=
        (tendsto_rpow_atTop hδ_pos).eventually_gt_atTop (n : ℝ)
      obtain ⟨t, hlt, htn, ht_ge⟩ := (hfreq.and_eventually
        (hev_large.and (eventually_ge_atTop (max (k : ℝ) 2)))).exists
      have ht1 : 1 < t := by linarith [le_max_right (k : ℝ) 2]
      have ht0 : 0 < t := zero_lt_one.trans ht1
      rw [EReal.coe_lt_coe_iff] at hlt; have hlog := (lt_div_iff₀ (Real.log_pos ht1)).1 hlt
      have hL_gt : t ^ (-δ) < localLaplace μ w t := by
        rw [Real.rpow_def_of_pos ht0, mul_comm]
        exact (Real.exp_lt_exp.2 hlog).trans_eq (Real.exp_log (localLaplace_pos hμ w ht0.le))
      refine ⟨t, (le_max_left (k : ℝ) 2).trans ht_ge, htn.trans ?_⟩
      have hexp : 1 / (l : ℝ) + -δ = δ := by dsimp only [δ]; field_simp [hl_pos.ne']; ring
      calc t ^ δ = t ^ (1 / (l : ℝ)) * t ^ (-δ) := by rw [← Real.rpow_add ht0, hexp]
        _ < t ^ (1 / (l : ℝ)) * localLaplace μ w t :=
            mul_lt_mul_of_pos_left hL_gt (Real.rpow_pos_of_pos ht0 _)
    · intro h; refine le_antisymm ?_ (lowerScalingExponent_nonneg μ w)
      suffices ∀ l : ℕ, 1 ≤ l → lowerScalingExponent μ w ≤ ((1 / (l : ℝ) : ℝ) : EReal) by
        have htend : Tendsto (fun m : ℕ ↦ ((1 / ((m + 1 : ℕ) : ℝ) : ℝ) : EReal)) atTop (𝓝 0) := by
          rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.tendsto_coe]
          exact tendsto_one_div_nat_add 1
        exact ge_of_tendsto' htend fun m ↦ this (m + 1) (Nat.succ_pos m)
      intro l hl
      have hle_ls : ((-(1 / (l : ℝ)) : ℝ) : EReal) ≤ Filter.limsup
          (fun t : ℝ ↦ ((Real.log (localLaplace μ w t) / Real.log t : ℝ) : EReal)) atTop := by
        refine le_limsup_of_frequently_le (Filter.frequently_atTop.2 fun M ↦ ?_)
        let k : ℕ := max 2 ⌈M⌉₊
        obtain ⟨t, htk, hgt⟩ := h l 1 k hl le_rfl (le_trans (by norm_num) (le_max_left 2 ⌈M⌉₊))
        have ht2 : (2 : ℝ) ≤ t := (by exact_mod_cast le_max_left 2 ⌈M⌉₊ : (2 : ℝ) ≤ k).trans htk
        have ht1 : 1 < t := by linarith
        have ht0 : 0 < t := zero_lt_one.trans ht1
        have hceil_k : (⌈M⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 2 ⌈M⌉₊
        refine ⟨t, (Nat.le_ceil M).trans (hceil_k.trans htk), EReal.coe_le_coe_iff.2 ?_⟩
        rw [Nat.cast_one] at hgt; have hlog := Real.log_pos hgt
        rw [Real.log_mul (Real.rpow_pos_of_pos ht0 _).ne' (localLaplace_pos hμ w ht0.le).ne',
          Real.log_rpow ht0] at hlog
        exact (le_div_iff₀ (Real.log_pos ht1)).2 (by linarith)
      rw [limsup_log_localLaplace_div_log hμ w, EReal.coe_neg] at hle_ls
      exact EReal.neg_le_neg_iff.1 hle_ls

/-- Bounded Borel symbol `y ↦ (exp (-2 t |x - y|) : ℂ)` for `0 ≤ t`. -/
def localLaplaceSymbol (x t : ℝ) (ht : 0 ≤ t) : TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction (fun y : ℝ ↦ (Real.exp (-2 * t * |x - y|) : ℂ))
    (by fun_prop)
    ⟨1, zero_le_one, fun y ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [abs_nonneg (x - y)]⟩

/-- Definitional formula for `PaperLib.MeasureTheory.Measure.localLaplaceSymbol`. -/
theorem localLaplaceSymbol_def (x t : ℝ) (ht : 0 ≤ t) :
    (localLaplaceSymbol x t ht : ℝ → ℂ) = fun y : ℝ ↦ (Real.exp (-2 * t * |x - y|) : ℂ) :=
  funext fun _ ↦ TauCeti.BoundedBorelFunction.ofFunction_apply ..

@[simp, grind =] theorem localLaplaceSymbol_apply (x t : ℝ) (ht : 0 ≤ t) (y : ℝ) :
    localLaplaceSymbol x t ht y = (Real.exp (-2 * t * |x - y|) : ℂ) :=
  TauCeti.BoundedBorelFunction.ofFunction_apply ..

end PaperLib.MeasureTheory.Measure

/-! ### 3. PVM Laplace continuity, negative self-adjoint semigroups, and boundary concentration -/

namespace PaperLib.ProjValMeasure

open TauCeti
open TauCeti.ProjValMeasure
open PaperLib.MeasureTheory.Measure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Spectral inner-product representation of `(P.diag ψ).localLaplace x t` for `0 ≤ t`. -/
theorem localLaplace_diag_eq_re_inner_integral (P : ProjValMeasure ℝ H) (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ψ : H) :
    localLaplace (P.diag ψ) x t =
      RCLike.re ⟪ψ, P.integral (localLaplaceSymbol x t ht) ψ⟫_ℂ := by
  have hint : Integrable (fun y : ℝ ↦ Real.exp (-2 * t * |x - y|)) (P.diag ψ) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) <| Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [abs_nonneg (x - y)]
  have h := P.integral_diag_eq_inner_integral (localLaplaceSymbol x t ht) ψ
  simp only [localLaplaceSymbol_apply] at h
  have h2 := (Complex.ofRealCLM.integral_comp_comm hint).symm.trans h
  have hre := congrArg Complex.re h2
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_re, RCLike.re_to_complex,
    localLaplace_def] at hre ⊢
  exact hre

/-- For any PVM `P` on `ℝ`, `x : ℝ`, and `0 ≤ t`, `ψ ↦ (P.diag ψ).localLaplace x t` is continuous
on `H`. -/
theorem continuous_localLaplace_diag (P : ProjValMeasure ℝ H) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous fun ψ : H ↦ localLaplace (P.diag ψ) x t := by
  simp_rw [localLaplace_diag_eq_re_inner_integral P x ht]; fun_prop

private lemma proj_Ioo_neg_zero_ne_zero (P : ProjValMeasure ℝ H)
    (hIoi : P.proj (Ioi 0) measurableSet_Ioi = 0)
    (h0 : P.proj ({0} : Set ℝ) (measurableSet_singleton 0) = 0)
    (hball : ∀ r > 0, P.proj (Metric.ball 0 r) measurableSet_ball ≠ 0) {r : ℝ} (hr : 0 < r) :
    P.proj (Ioo (-r) 0) measurableSet_Ioo ≠ 0 := by
  intro hneg
  obtain ⟨ξ, hξ⟩ : ∃ ξ : H, P.proj (Metric.ball 0 r) measurableSet_ball ξ ≠ 0 := by
    by_contra h; push Not at h; exact hball r hr (ContinuousLinearMap.ext h)
  have hsub : Metric.ball (0 : ℝ) r ⊆ Ioo (-r) 0 ∪ ({0} ∪ Ioi 0) := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]; intro y hy
    rcases lt_trichotomy y 0 with hy0 | rfl | hy0
    · exact Or.inl ⟨hy.1, hy0⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hy0)
  have h1 : (P.diag ξ) (Ioo (-r) 0) = 0 := by
    rw [P.diag_apply_eq_zero_iff measurableSet_Ioo, hneg, _root_.zero_apply]
  have h2 : (P.diag ξ) {0} = 0 := by
    rw [P.diag_apply_eq_zero_iff (measurableSet_singleton 0), h0, _root_.zero_apply]
  have h3 : (P.diag ξ) (Ioi 0) = 0 := by
    rw [P.diag_apply_eq_zero_iff measurableSet_Ioi, hIoi, _root_.zero_apply]
  have hnull : (P.diag ξ) (Metric.ball 0 r) = 0 := nonpos_iff_eq_zero.1 (calc
    (P.diag ξ) (Metric.ball 0 r) ≤ (P.diag ξ) (Ioo (-r) 0 ∪ ({0} ∪ Ioi 0)) := measure_mono hsub
    _ ≤ (P.diag ξ) (Ioo (-r) 0) + (P.diag ξ) ({0} ∪ Ioi 0) := measure_union_le _ _
    _ ≤ (P.diag ξ) (Ioo (-r) 0) + ((P.diag ξ) {0} + (P.diag ξ) (Ioi 0)) := by
        gcongr; exact measure_union_le _ _
    _ = 0 := by simp [h1, h2, h3])
  exact hξ ((P.diag_apply_eq_zero_iff measurableSet_ball ξ).1 hnull)

private lemma exists_proj_Ioo_neg_ne_zero (P : ProjValMeasure ℝ H)
    (hIoo : ∀ r > 0, P.proj (Ioo (-r) 0) measurableSet_Ioo ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ a ∈ Ioo 0 r, P.proj (Ioo (-r) (-a)) measurableSet_Ioo ≠ 0 := by
  by_contra hall; push Not at hall
  obtain ⟨ξ, hξ⟩ : ∃ ξ : H, P.proj (Ioo (-r) 0) measurableSet_Ioo ξ ≠ 0 := by
    by_contra h; push Not at h; exact hIoo r hr (ContinuousLinearMap.ext h)
  have hdiag_ne : (P.diag ξ) (Ioo (-r) 0) ≠ 0 :=
    mt (P.diag_apply_eq_zero_iff measurableSet_Ioo ξ).1 hξ
  have hcov : Ioo (-r) 0 = ⋃ n : ℕ, Ioo (-r) (-(r / ((n + 2 : ℕ) : ℝ))) := by
    ext y; simp only [mem_Ioo, mem_iUnion]; constructor
    · rintro ⟨hyr, hy0⟩
      have hpos : 0 < -y := neg_pos.2 hy0
      obtain ⟨n, hn⟩ := exists_nat_gt (r / (-y))
      have hn2 : r / (-y) < ((n + 2 : ℕ) : ℝ) := hn.trans (by exact_mod_cast (by omega : n < n + 2))
      have hdiv : r / ((n + 2 : ℕ) : ℝ) < -y :=
        (div_lt_iff₀ (by positivity)).2 (((div_lt_iff₀ hpos).1 hn2).trans_eq (mul_comm _ _))
      exact ⟨n, hyr, by linarith⟩
    · rintro ⟨n, hyr, hyn⟩; exact ⟨hyr, hyn.trans (neg_lt_zero.2 (by positivity))⟩
  have hnull : (P.diag ξ) (Ioo (-r) 0) = 0 := by
    rw [hcov, measure_iUnion_null_iff]; intro n
    have ha_mem : r / ((n + 2 : ℕ) : ℝ) ∈ Ioo 0 r :=
      ⟨by positivity, div_lt_self hr (by exact_mod_cast (by omega : 1 < n + 2))⟩
    rw [P.diag_apply_eq_zero_iff measurableSet_Ioo, hall _ ha_mem, _root_.zero_apply]
  exact hdiag_ne hnull

/-- **Boundary spectral concentration for PVMs**:
if `P((0, ∞)) = 0` and `P(B(0, r)) ≠ 0` for every `r > 0`, then for every `α : ℝ → ℝ` with
`α(t) → +∞` as `t → +∞`, there exist `η ≠ 0` and `t_j → +∞` such that `1 < t_j`, `0 < α(t_j)`, and
`1 / α(t_j) ≤ ((P.diag η) (Metric.ball 0 (1 / t_j))).toReal` for all `j : ℕ`. -/
theorem exists_diag_ball_ge_of_proj_Ioi_eq_zero (P : ProjValMeasure ℝ H)
    (hIoi : P.proj (Ioi 0) measurableSet_Ioi = 0)
    (hball : ∀ r > 0, P.proj (Metric.ball 0 r) measurableSet_ball ≠ 0) {α : ℝ → ℝ}
    (hα : Tendsto α atTop atTop) :
    ∃ η : H, η ≠ 0 ∧ ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      ∀ j : ℕ, 1 < t j ∧ 0 < α (t j) ∧
        1 / α (t j) ≤ ((P.diag η) (Metric.ball 0 (1 / t j))).toReal := by
  by_cases h0 : P.proj ({0} : Set ℝ) (measurableSet_singleton 0) = 0
  · have hIoo : ∀ r > 0, P.proj (Ioo (-r) 0) measurableSet_Ioo ≠ 0 :=
      fun r hr ↦ proj_Ioo_neg_zero_ne_zero P hIoi h0 hball hr
    have hstep (B : ℝ) (m : ℕ) : ∃ T : ℝ, max B 1 < T ∧ (4 : ℝ) ^ (m + 1) ≤ α T := by
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (hα.eventually_ge_atTop ((4 : ℝ) ^ (m + 1)))
      exact ⟨max (max B 1 + 1) M, lt_of_lt_of_le (by linarith) (le_max_left _ _),
        hM _ (le_max_right _ _)⟩
    let stepPair : ℝ × ℝ → ℕ → ℝ × ℝ := fun prev j ↦
      let T := Classical.choose (hstep (max ((j + 2 : ℕ) : ℝ) (2 / prev.2)) (j + 1))
      let hT : 0 < 1 / T := one_div_pos.2 (zero_lt_one.trans ((le_max_right _ 1).trans_lt
        (Classical.choose_spec (hstep (max ((j + 2 : ℕ) : ℝ) (2 / prev.2)) (j + 1))).1))
      (T, Classical.choose (exists_proj_Ioo_neg_ne_zero P hIoo hT))
    let T₀ := Classical.choose (hstep 1 0)
    have hT₀_spec := Classical.choose_spec (hstep 1 0)
    have hT₀_gt1 : 1 < T₀ := (le_max_right 1 1).trans_lt hT₀_spec.1
    have hT₀_inv : 0 < 1 / T₀ := one_div_pos.2 (zero_lt_one.trans hT₀_gt1)
    let a₀ := Classical.choose (exists_proj_Ioo_neg_ne_zero P hIoo hT₀_inv)
    let seq : ℕ → ℝ × ℝ := fun j ↦ Nat.rec (T₀, a₀) (fun k prev ↦ stepPair prev k) j
    let t : ℕ → ℝ := fun j ↦ (seq j).1
    let a : ℕ → ℝ := fun j ↦ (seq j).2
    have hprops : ∀ j : ℕ, 1 < t j ∧ (4 : ℝ) ^ (j + 1) ≤ α (t j) ∧
        a j ∈ Ioo 0 (1 / t j) ∧ P.proj (Ioo (-(1 / t j)) (-a j)) measurableSet_Ioo ≠ 0 := by
      intro j; induction j with
      | zero =>
        exact ⟨hT₀_gt1, hT₀_spec.2,
          (Classical.choose_spec (exists_proj_Ioo_neg_ne_zero P hIoo hT₀_inv)).1,
          (Classical.choose_spec (exists_proj_Ioo_neg_ne_zero P hIoo hT₀_inv)).2⟩
      | succ k _ =>
        dsimp only [t, a, seq, stepPair]
        set B := max ((k + 2 : ℕ) : ℝ) (2 / (seq k).2)
        have hTk := Classical.choose_spec (hstep B (k + 1))
        have hTk1 : 1 < Classical.choose (hstep B (k + 1)) := (le_max_right B 1).trans_lt hTk.1
        have hak := Classical.choose_spec (exists_proj_Ioo_neg_ne_zero P hIoo
          (one_div_pos.2 (zero_lt_one.trans hTk1)))
        exact ⟨hTk1, hTk.2, hak.1, hak.2⟩
    have hnext : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) < t (k + 1) ∧ 1 / t (k + 1) < a k := by
      intro k; dsimp only [t, a, seq, stepPair]
      set B := max ((k + 2 : ℕ) : ℝ) (2 / (seq k).2)
      have hTk := (Classical.choose_spec (hstep B (k + 1))).1
      have hBk : B < Classical.choose (hstep B (k + 1)) := (le_max_left B 1).trans_lt hTk
      refine ⟨(le_max_left _ _).trans_lt hBk, ?_⟩
      have h2a : 2 / (seq k).2 < Classical.choose (hstep B (k + 1)) :=
        (le_max_right _ _).trans_lt hBk
      rw [div_lt_iff₀ (zero_lt_one.trans ((le_max_right B 1).trans_lt hTk))]
      linarith [(div_lt_iff₀ (hprops k).2.2.1.1).1 h2a]
    have ht_mono : StrictMono (fun j : ℕ ↦ -a j) :=
      strictMono_nat_of_lt_succ fun k ↦ by linarith [(hnext k).2, (hprops (k + 1)).2.2.1.2]
    let I : ℕ → Set ℝ := fun j ↦ Ioo (-(1 / t j)) (-a j)
    have hdisj : Pairwise fun j k : ℕ ↦ Disjoint (I j) (I k) := by
      have hord : ∀ ⦃j k : ℕ⦄, j < k → Disjoint (I j) (I k) := by
        intro j k hjk; rw [Set.disjoint_left]; intro x hxj hxk
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = j + 1 + m := ⟨k - (j + 1), by omega⟩
        have hstep_j : -a j < -(1 / t (j + 1)) := neg_lt_neg (hnext j).2
        have hsub : -(1 / t (j + 1)) ≤ -(1 / t (j + 1 + m)) := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp
          · have hle1 : -a (j + 1) ≤ -a (j + m) := ht_mono.monotone (by omega : j + 1 ≤ j + m)
            have hlt1 : -(1 / t (j + 1)) < -a (j + 1) := neg_lt_neg (hprops (j + 1)).2.2.1.2
            have hlt2 : -a (j + m) < -(1 / t (j + 1 + m)) := by
              simpa [Nat.add_assoc, Nat.add_comm 1 m] using neg_lt_neg (hnext (j + m)).2
            linarith
        linarith [hxj.2, hxk.1]
      intro j k hjk; rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact hord hlt
      · exact (hord hgt).symm
    have hex_unit (j : ℕ) : ∃ e : H, ‖e‖ = 1 ∧ P.proj (I j) measurableSet_Ioo e = e := by
      obtain ⟨v, hv⟩ : ∃ v : H, P.proj (I j) measurableSet_Ioo v ≠ 0 := by
        by_contra h; push Not at h; exact (hprops j).2.2.2 (ContinuousLinearMap.ext h)
      let w := P.proj (I j) measurableSet_Ioo v
      refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, ?_, ?_⟩
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
      · dsimp only [w]; rw [map_smul]; congr 1
        have hidem := DFunLike.congr_fun
          (P.proj_inter (I j) (I j) measurableSet_Ioo measurableSet_Ioo).symm v
        simp only [Set.inter_self, mul_apply_eq_comp] at hidem; exact hidem.symm
    let e : ℕ → H := fun j ↦ Classical.choose (hex_unit j)
    have he_norm (j : ℕ) : ‖e j‖ = 1 := (Classical.choose_spec (hex_unit j)).1
    have he_proj (j : ℕ) : P.proj (I j) measurableSet_Ioo (e j) = e j :=
      (Classical.choose_spec (hex_unit j)).2
    have he_orth {j k : ℕ} (hjk : j ≠ k) : P.proj (I j) measurableSet_Ioo (e k) = 0 := by
      rw [← he_proj k]
      have h0_mul := DFunLike.congr_fun
        (P.proj_mul_eq_zero_of_disjoint measurableSet_Ioo measurableSet_Ioo (hdisj hjk)) (e k)
      simp only [mul_apply_eq_comp, _root_.zero_apply] at h0_mul; exact h0_mul
    let term : ℕ → H := fun k ↦ (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) • e k
    have hsumm : Summable term := Summable.of_norm <|
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity)
        (by norm_num)).mul_left (1 / 2 : ℝ)).congr fun k ↦ by
        dsimp only [term]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), he_norm, mul_one,
          pow_succ']
    let η : H := ∑' k : ℕ, term k
    have hproj_η (j : ℕ) : P.proj (I j) measurableSet_Ioo η = term j := by
      dsimp only [η]
      rw [(P.proj (I j) measurableSet_Ioo).map_tsum hsumm, tsum_eq_single j]
      · dsimp only [term]; rw [map_smul, he_proj]
      · intro k hkj; dsimp only [term]; rw [map_smul, he_orth hkj.symm, smul_zero]
    have hnorm_proj (j : ℕ) : ‖P.proj (I j) measurableSet_Ioo η‖ = (1 / 2 : ℝ) ^ (j + 1) := by
      rw [hproj_η j]; dsimp only [term]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), he_norm, mul_one]
    have hη_ne : η ≠ 0 := fun hη0 ↦ by
      have h0_norm := hnorm_proj 0; rw [hη0, map_zero, norm_zero] at h0_norm; norm_num at h0_norm
    have ht_top : Tendsto t atTop atTop := by
      refine tendsto_atTop.2 fun M ↦ Filter.eventually_atTop.2 ⟨⌈M⌉₊ + 1, fun j hj ↦ ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
      have h2 : (⌈M⌉₊ : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈M⌉₊ ≤ k + 2)
      exact ((Nat.le_ceil M).trans h2).trans (hnext k).1.le
    refine ⟨η, hη_ne, t, ht_top, fun j ↦ ⟨(hprops j).1,
      lt_of_lt_of_le (by positivity) (hprops j).2.1, ?_⟩⟩
    have hsub : I j ⊆ Metric.ball 0 (1 / t j) := by
      rw [Real.ball_eq_Ioo, zero_sub, zero_add]
      have ht_inv : 0 < 1 / t j := one_div_pos.2 (zero_lt_one.trans (hprops j).1)
      exact Ioo_subset_Ioo_right (by linarith [(hprops j).2.2.1.1])
    calc 1 / α (t j)
        ≤ 1 / (4 : ℝ) ^ (j + 1) := one_div_le_one_div_of_le (by positivity) (hprops j).2.1
      _ = ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 := by
          rw [← one_div_pow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, mul_comm,
            pow_mul]
      _ = ‖P.proj (I j) measurableSet_Ioo η‖ ^ 2 := by rw [hnorm_proj j]
      _ = ((P.diag η) (I j)).toReal := P.norm_sq_proj_apply (I j) measurableSet_Ioo η
      _ ≤ ((P.diag η) (Metric.ball 0 (1 / t j))).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  · obtain ⟨v, hv⟩ : ∃ v : H, P.proj ({0} : Set ℝ) (measurableSet_singleton 0) v ≠ 0 := by
      by_contra h; push Not at h; exact h0 (ContinuousLinearMap.ext h)
    let w := P.proj ({0} : Set ℝ) (measurableSet_singleton 0) v
    let η : H := ((‖w‖⁻¹ : ℝ) : ℂ) • w
    have hη_proj : P.proj ({0} : Set ℝ) (measurableSet_singleton 0) η = η := by
      dsimp only [η, w]; rw [map_smul]; congr 1
      have hidem := DFunLike.congr_fun
        (P.proj_inter {0} {0} (measurableSet_singleton 0) (measurableSet_singleton 0)).symm v
      simp only [Set.inter_self, mul_apply_eq_comp] at hidem; exact hidem.symm
    have hη_norm : ‖η‖ = 1 := by
      dsimp only [η]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (hα.eventually_ge_atTop 1)
    let t : ℕ → ℝ := fun j ↦ max M 2 + (j : ℝ)
    refine ⟨η, norm_ne_zero_iff.1 (by rw [hη_norm]; exact one_ne_zero), t,
      tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop, fun j ↦ ?_⟩
    have ht1 : 1 < t j := by dsimp only [t]; linarith [le_max_right M 2, Nat.cast_nonneg (α := ℝ) j]
    have hα1 : 1 ≤ α (t j) :=
      hM (t j) (by dsimp only [t]; linarith [le_max_left M 2, Nat.cast_nonneg (α := ℝ) j])
    refine ⟨ht1, zero_lt_one.trans_le hα1, ?_⟩
    have h0_mem : ({0} : Set ℝ) ⊆ Metric.ball 0 (1 / t j) :=
      Set.singleton_subset_iff.2 (Metric.mem_ball_self (by positivity))
    calc 1 / α (t j) ≤ 1 := (div_le_one (zero_lt_one.trans_le hα1)).2 hα1
      _ = ‖P.proj ({0} : Set ℝ) (measurableSet_singleton 0) η‖ ^ 2 := by
          rw [hη_proj, hη_norm, one_pow]
      _ = ((P.diag η) {0}).toReal := P.norm_sq_proj_apply {0} (measurableSet_singleton 0) η
      _ ≤ ((P.diag η) (Metric.ball 0 (1 / t j))).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h0_mem)

end PaperLib.ProjValMeasure

namespace PaperLib.LinearPMap

open TauCeti (BoundedBorelFunction ProjValMeasure)
open PaperLib.ProjValMeasure PaperLib.MeasureTheory.Measure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `A` is self-adjoint and nonpositive (`(-A).IsNonnegative`), then `(A.realSpectralPVM hA)`
vanishes on `(0, ∞)`. -/
theorem realSpectralPVM_proj_Ioi_eq_zero_of_neg_isNonnegative {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hneg : (-A).IsNonnegative) :
    (A.realSpectralPVM hA).proj (Ioi 0) measurableSet_Ioi = 0 := by
  let P := A.realSpectralPVM hA
  have hIcc {a b : ℝ} (ha : 0 < a) (_ : a ≤ b) : P.proj (Icc a b) measurableSet_Icc = 0 := by
    ext ξ
    let u : H := P.proj (Icc a b) measurableSet_Icc ξ
    have hu_dom : u ∈ A.domain := by
      rw [A.mem_domain_iff_integrable_sq_realSpectralPVM hA, P.diag_proj measurableSet_Icc ξ]
      refine (integrable_const (b ^ 2)).mono' (continuous_pow 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg y)]; exact pow_le_pow_left₀ (ha.le.trans hy.1) hy.2 2
    have hre_nonpos : RCLike.re ⟪u, A ⟨u, hu_dom⟩⟫_ℂ ≤ 0 := by
      have h0 := hneg.re_inner_nonneg ⟨u, hu_dom⟩
      rw [_root_.LinearPMap.neg_apply, inner_neg_right, RCLike.re_to_complex, Complex.neg_re] at h0
      rw [RCLike.re_to_complex]; linarith
    have hint_id : Integrable (fun y : ℝ ↦ y) (P.diag u) := by
      rw [P.diag_proj measurableSet_Icc ξ]
      refine (integrable_const b).mono' continuous_id.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_of_nonneg (ha.le.trans hy.1)]; exact hy.2
    have hinner : RCLike.re ⟪u, A ⟨u, hu_dom⟩⟫_ℂ = ∫ y : ℝ, y ∂(P.diag u) := by
      have h := (A.inner_self_apply_eq_integral_realSpectralPVM hA ⟨u, hu_dom⟩).trans
        (Complex.ofRealCLM.integral_comp_comm hint_id)
      have hre := congrArg Complex.re h
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_re, RCLike.re_to_complex] at hre ⊢
      exact hre
    have hae_a : ∀ᵐ y : ℝ ∂(P.diag u), a ≤ y := by
      rw [P.diag_proj measurableSet_Icc ξ]
      exact (ae_restrict_mem measurableSet_Icc).mono fun _ hy ↦ hy.1
    have hlow : a * ‖u‖ ^ 2 ≤ ∫ y : ℝ, y ∂(P.diag u) := by
      calc a * ‖u‖ ^ 2 = ∫ _ : ℝ, a ∂(P.diag u) := by
            rw [integral_const, smul_eq_mul, P.diag_real_univ u, mul_comm]
        _ ≤ ∫ y : ℝ, y ∂(P.diag u) := integral_mono_ae (integrable_const a) hint_id hae_a
    have hu0 : ‖u‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hu0 (sq_nonneg ‖u‖)))
  ext ξ; rw [_root_.zero_apply, ← P.diag_apply_eq_zero_iff measurableSet_Ioi]
  have hcov : Ioi (0 : ℝ) = ⋃ n : ℕ, Icc (1 / ((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) := by
    ext y; simp only [mem_Ioi, mem_iUnion, mem_Icc]; constructor
    · intro hy; obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / y) y)
      refine ⟨n, ?_, ((le_max_right _ _).trans_lt
        (hn.trans (by exact_mod_cast Nat.lt_succ_self n))).le⟩
      have hgt : 1 / y < ((n + 1 : ℕ) : ℝ) :=
        (le_max_left _ _).trans_lt (hn.trans (by exact_mod_cast Nat.lt_succ_self n))
      exact (div_le_iff₀ (by positivity)).2 (((div_lt_iff₀ hy).1 hgt).le.trans_eq (mul_comm _ _))
    · rintro ⟨n, h1, _⟩; exact lt_of_lt_of_le (by positivity) h1
  rw [hcov, measure_iUnion_null_iff]; intro n
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hab : 1 / ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
    ((div_le_one (zero_lt_one.trans_le h1)).2 h1).trans h1
  rw [P.diag_apply_eq_zero_iff measurableSet_Icc, hIcc (by positivity) hab, _root_.zero_apply]

/-- Bounded Borel symbol `y ↦ (exp (t * min y 0) : ℂ)` for `0 ≤ t`. -/
def expNonposSymbol (t : ℝ) (ht : 0 ≤ t) : TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction (fun y : ℝ ↦ (Real.exp (t * min y 0) : ℂ)) (by fun_prop)
    ⟨1, zero_le_one, fun y ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos ht (min_le_right y 0)⟩

/-- Definitional formula for `PaperLib.LinearPMap.expNonposSymbol`. -/
theorem expNonposSymbol_def (t : ℝ) (ht : 0 ≤ t) :
    (expNonposSymbol t ht : ℝ → ℂ) = fun y : ℝ ↦ (Real.exp (t * min y 0) : ℂ) :=
  funext fun _ ↦ TauCeti.BoundedBorelFunction.ofFunction_apply ..

@[simp, grind =] theorem expNonposSymbol_apply (t : ℝ) (ht : 0 ≤ t) (y : ℝ) :
    expNonposSymbol t ht y = (Real.exp (t * min y 0) : ℂ) :=
  TauCeti.BoundedBorelFunction.ofFunction_apply ..

/-- Contractive self-adjoint semigroup `e^{t A} = ∫ exp (t * min(λ, 0)) dP^A(λ)` (`0 ≤ t`) of a
self-adjoint operator `A`. -/
def negSemigroup (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) (ht : 0 ≤ t) : H →L[ℂ] H :=
  (A.realSpectralPVM hA).integral (expNonposSymbol t ht)

/-- Definitional formula for `PaperLib.LinearPMap.negSemigroup`. -/
theorem negSemigroup_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) (ht : 0 ≤ t) :
    negSemigroup A hA t ht =
      (A.realSpectralPVM hA).integral (expNonposSymbol t ht) := (rfl)

private lemma ae_nonpos_diag_realSpectralPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hneg : (-A).IsNonnegative) (f : H) :
    ∀ᵐ y : ℝ ∂((A.realSpectralPVM hA).diag f), y ≤ 0 := by
  have hnull : ((A.realSpectralPVM hA).diag f) (Ioi 0) = 0 := by
    rw [(A.realSpectralPVM hA).diag_apply_eq_zero_iff measurableSet_Ioi,
      realSpectralPVM_proj_Ioi_eq_zero_of_neg_isNonnegative hA hneg, _root_.zero_apply]
  rw [ae_iff]; convert hnull using 2; ext y; simp

/-- For nonpositive self-adjoint `A` and `0 ≤ t`, `‖e^{t A} f‖² = L_{μ_f^A}(0, t)`. -/
theorem norm_sq_negSemigroup_eq_localLaplace_zero {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hneg : (-A).IsNonnegative) (f : H) {t : ℝ} (ht : 0 ≤ t) :
    ‖negSemigroup A hA t ht f‖ ^ 2 = localLaplace ((A.realSpectralPVM hA).diag f) 0 t := by
  rw [negSemigroup_def, (A.realSpectralPVM hA).norm_sq_integral_apply, localLaplace_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonpos_diag_realSpectralPVM hA hneg f] with y hy
  rw [expNonposSymbol_apply, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, min_eq_left hy, ← Real.exp_nat_mul, Nat.cast_ofNat,
    zero_sub, abs_neg, abs_of_nonpos hy]
  congr 1; ring

/-- **Algebraic semigroup decay on `dom A`**: for nonpositive self-adjoint `A`, `ψ ∈ dom A`, and
`0 < t`, `‖e^{t A} (A ψ)‖ ≤ ‖(ψ : H)‖ / (t * exp 1)`. -/
theorem norm_negSemigroup_apply_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hneg : (-A).IsNonnegative) (ψ : A.domain) {t : ℝ} (ht : 0 < t) :
    ‖negSemigroup A hA t ht.le (A ψ)‖ ≤ ‖(ψ : H)‖ / (t * Real.exp 1) := by
  let P := A.realSpectralPVM hA
  obtain ⟨hdom, happ⟩ :=
    _root_.LinearPMap.ext_iff.1 (A.realSpectralPVM_borelCalculus_ofReal_eq_self hA)
  have hψ' : (ψ : H) ∈ (P.borelCalculus (fun y : ℝ ↦ (y : ℂ))
      Complex.continuous_ofReal.measurable).domain := hdom.symm ▸ ψ.2
  have hAψ : A ψ = P.borelCalculus (fun y : ℝ ↦ (y : ℂ))
      Complex.continuous_ofReal.measurable ⟨(ψ : H), hψ'⟩ := (@happ (ψ : H) hψ' ψ.2).symm
  have hdiag : P.diag (A ψ) = (P.diag (ψ : H)).withDensity (fun y : ℝ ↦ ‖(y : ℂ)‖ₑ ^ 2) := by
    rw [hAψ, P.diag_borelCalculus_apply]
  have hpt (y : ℝ) (hy : y ≤ 0) :
      y ^ 2 * (Real.exp (t * min y 0)) ^ 2 ≤ (1 / (t * Real.exp 1)) ^ 2 := by
    rw [min_eq_left hy]
    have hexp_bound : ((-y) * Real.exp (t * y)) * t ≤ Real.exp (-1) := by
      have h1 : -t * y ≤ Real.exp (-t * y - 1) := by
        simpa [sub_add_cancel] using Real.add_one_le_exp (-t * y - 1)
      calc ((-y) * Real.exp (t * y)) * t = (-t * y) * Real.exp (t * y) := by ring
        _ ≤ Real.exp (-t * y - 1) * Real.exp (t * y) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
    have hy_bound : (-y) * Real.exp (t * y) ≤ 1 / (t * Real.exp 1) := by
      have hdiv := (le_div_iff₀ ht).2 hexp_bound
      rw [Real.exp_neg] at hdiv; exact hdiv.trans_eq (by field_simp [(Real.exp_pos 1).ne', ht.ne'])
    calc y ^ 2 * (Real.exp (t * y)) ^ 2 = ((-y) * Real.exp (t * y)) ^ 2 := by ring
      _ ≤ (1 / (t * Real.exp 1)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (neg_nonneg.2 hy) (Real.exp_pos _).le) hy_bound 2
  have hsq_le : ‖negSemigroup A hA t ht.le (A ψ)‖ ^ 2 ≤ (‖(ψ : H)‖ / (t * Real.exp 1)) ^ 2 := by
    rw [negSemigroup_def, P.norm_sq_integral_apply, hdiag,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Eventually.of_forall fun _ ↦ by simp)]
    have heq_int : ∫ y : ℝ, (‖(y : ℂ)‖ₑ ^ 2).toReal • ‖expNonposSymbol t ht.le y‖ ^ 2
        ∂(P.diag (ψ : H)) =
        ∫ y : ℝ, y ^ 2 * (Real.exp (t * min y 0)) ^ 2 ∂(P.diag (ψ : H)) := by
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
      rw [smul_eq_mul, ENNReal.toReal_pow, toReal_eNorm, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, expNonposSymbol_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hint : Integrable (fun y : ℝ ↦ y ^ 2 * (Real.exp (t * min y 0)) ^ 2) (P.diag (ψ : H)) := by
      refine ((A.mem_domain_iff_integrable_sq_realSpectralPVM hA (ψ : H)).1 ψ.2).mono'
        (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (sq_nonneg y)
        (pow_le_one₀ (Real.exp_pos _).le
          (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ht.le (min_le_right y 0))))
    rw [heq_int]
    calc ∫ y : ℝ, y ^ 2 * (Real.exp (t * min y 0)) ^ 2 ∂(P.diag (ψ : H))
        ≤ ∫ _ : ℝ, (1 / (t * Real.exp 1)) ^ 2 ∂(P.diag (ψ : H)) :=
          integral_mono_ae hint (integrable_const _)
            ((ae_nonpos_diag_realSpectralPVM hA hneg (ψ : H)).mono hpt)
      _ = (‖(ψ : H)‖ / (t * Real.exp 1)) ^ 2 := by
          rw [integral_const, smul_eq_mul, P.diag_real_univ (ψ : H)]; ring
  have habs := sq_le_sq.1 hsq_le
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs

/-- **Pointwise scaling lower bound on `ran A`**: for nonpositive self-adjoint `A` and every
`f = A ψ` (`ψ : dom A`), `2 ≤ ((A.realSpectralPVM hA).diag (A ψ)).lowerScalingExponent 0`. -/
theorem two_le_lowerScalingExponent_zero_of_mem_range {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hneg : (-A).IsNonnegative) (ψ : A.domain) :
    (2 : EReal) ≤ lowerScalingExponent ((A.realSpectralPVM hA).diag (A ψ)) 0 := by
  let μ := (A.realSpectralPVM hA).diag (A ψ)
  rcases eq_or_ne μ 0 with hμ0 | hμ
  · change (2 : EReal) ≤ lowerScalingExponent μ 0
    rw [hμ0, lowerScalingExponent_zero_measure]; exact le_top
  · have hψ_ne : (ψ : H) ≠ 0 := fun h0 ↦ hμ <| by
      have hψ0 : ψ = 0 := Subtype.ext h0
      dsimp only [μ]; rw [hψ0, _root_.LinearPMap.map_zero]
      exact Measure.ext fun s hs ↦ by
        simp only [FunLike.coe_zero, Pi.zero_apply]
        rw [(A.realSpectralPVM hA).diag_apply_eq_zero_iff hs 0, _root_.map_zero]
    let C : ℝ := (‖(ψ : H)‖ / Real.exp 1) ^ 2
    have hC_pos : 0 < C := by
      have : 0 < ‖(ψ : H)‖ := norm_pos_iff.2 hψ_ne
      dsimp only [C]; positivity
    have hdom_lim : Tendsto (fun t : ℝ ↦ ((Real.log C / Real.log t + (-2) : ℝ) : EReal))
        atTop (𝓝 ((-2 : ℝ) : EReal)) := by
      rw [EReal.tendsto_coe]
      simpa [zero_add] using
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
    have hlimsup_le : Filter.limsup
        (fun t : ℝ ↦ ((Real.log (localLaplace μ 0 t) / Real.log t : ℝ) : EReal)) atTop ≤
        ((-2 : ℝ) : EReal) := by
      rw [← hdom_lim.limsup_eq]; refine limsup_le_limsup ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hLt : localLaplace μ 0 t ≤ C * t ^ (-2 : ℝ) := by
        rw [← norm_sq_negSemigroup_eq_localLaplace_zero hA hneg (A ψ) ht0.le]
        refine (pow_le_pow_left₀ (norm_nonneg _)
          (norm_negSemigroup_apply_le hA hneg ψ ht0) 2).trans_eq ?_
        dsimp only [C]; rw [Real.rpow_neg ht0.le, Real.rpow_two]
        field_simp [ht0.ne', (Real.exp_pos 1).ne']
      have hlog := Real.log_le_log (localLaplace_pos hμ 0 ht0.le) hLt
      rw [Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos ht0 _).ne', Real.log_rpow ht0] at hlog
      rw [EReal.coe_le_coe_iff]
      exact (div_le_div_of_nonneg_right hlog (Real.log_pos ht1).le).trans_eq
        (by rw [add_div, mul_div_assoc, div_self (Real.log_pos ht1).ne', mul_one])
    rw [limsup_log_localLaplace_div_log hμ 0] at hlimsup_le
    exact EReal.neg_le_neg_iff.1 hlimsup_le

/-- **Boundary spectral concentration for nonpositive self-adjoint operators**:
if `A` is self-adjoint, `(-A).IsNonnegative`, and `(0 : ℂ) ∈ A.spectrum`, then for every
`α : ℝ → ℝ` with `α(t) → +∞` as `t → +∞`, there exist `η ≠ 0` and `t_j → +∞` such that `1 < t_j`,
`0 < α(t_j)`, and `1 / α(t_j) ≤ (((A.realSpectralPVM hA).diag η) (Metric.ball 0 (1 / t_j))).toReal`
for all `j : ℕ`. -/
theorem exists_diag_ball_ge_of_neg_isNonnegative {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hneg : (-A).IsNonnegative) (h0 : (0 : ℂ) ∈ A.spectrum) {α : ℝ → ℝ}
    (hα : Tendsto α atTop atTop) :
    ∃ η : H, η ≠ 0 ∧ ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      ∀ j : ℕ, 1 < t j ∧ 0 < α (t j) ∧
        1 / α (t j) ≤ (((A.realSpectralPVM hA).diag η) (Metric.ball 0 (1 / t j))).toReal := by
  refine exists_diag_ball_ge_of_proj_Ioi_eq_zero (A.realSpectralPVM hA)
    (realSpectralPVM_proj_Ioi_eq_zero_of_neg_isNonnegative hA hneg)
    (fun r hr ↦ A.realSpectralPVM_proj_ne_zero_of_isOpen hA Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self hr, by simpa using h0⟩)
    hα

end PaperLib.LinearPMap

/-! ### 4. Point-mass and Lebesgue scaling witnesses -/

namespace PaperLib.MeasureTheory.Measure

open _root_.MeasureTheory
open _root_.MeasureTheory.Measure

/-- At `x₀ : ℝ`, the Dirac measure `Measure.dirac x₀` has `lowerScalingExponent x₀ = 0`. -/
theorem lowerScalingExponent_dirac_self (x₀ : ℝ) :
    lowerScalingExponent (Measure.dirac x₀) x₀ = 0 := by
  rw [lowerScalingExponent_def]
  refine (liminf_congr ?_).trans (liminf_const 0)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Measure.dirac_apply' x₀ measurableSet_ball,
    Set.indicator_of_mem (Metric.mem_ball_self hε), Pi.one_apply, ENNReal.log_one, mul_zero]

/-- At `x₀ : ℝ`, the Dirac measure `Measure.dirac x₀` has `upperScalingExponent x₀ = 0`. -/
theorem upperScalingExponent_dirac_self (x₀ : ℝ) :
    upperScalingExponent (Measure.dirac x₀) x₀ = 0 := by
  rw [upperScalingExponent_def]
  refine (limsup_congr ?_).trans (limsup_const 0)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Measure.dirac_apply' x₀ measurableSet_ball,
    Set.indicator_of_mem (Metric.mem_ball_self hε), Pi.one_apply, ENNReal.log_one, mul_zero]

/-- At any `x ≠ x₀`, `Measure.dirac x₀` has `lowerScalingExponent x = ⊤`. -/
theorem lowerScalingExponent_dirac_of_ne {x₀ x : ℝ} (hne : x ≠ x₀) :
    lowerScalingExponent (Measure.dirac x₀) x = ⊤ := by
  have hr₀ : 0 < |x - x₀| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hne))
  refine lowerScalingExponent_eq_top_of_ball_eq_zero hr₀ ?_
  rw [Measure.dirac_apply' x₀ measurableSet_ball, Set.indicator_of_notMem]
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
  linarith

/-- At any `x ≠ x₀`, `Measure.dirac x₀` has `upperScalingExponent x = ⊤`. -/
theorem upperScalingExponent_dirac_of_ne {x₀ x : ℝ} (hne : x ≠ x₀) :
    upperScalingExponent (Measure.dirac x₀) x = ⊤ :=
  top_unique ((lowerScalingExponent_dirac_of_ne hne).symm.trans_le
    (lowerScalingExponent_le_upperScalingExponent (Measure.dirac x₀) x))

private lemma tendsto_scalingQuotient_volume_restrict_Icc {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto
      (fun ε : ℝ ↦ (((Real.log ε)⁻¹ : ℝ) : EReal) *
        ENNReal.log ((volume.restrict (Icc (0 : ℝ) 1)) (Metric.ball x ε)))
      (𝓝[>] 0) (𝓝 1) := by
  have hδ : 0 < min x (1 - x) := lt_min hx.1 (sub_pos.2 hx.2)
  have htend : Tendsto
      (fun ε : ℝ ↦ ((Real.log 2 / Real.log ε + 1 : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 1) := by
    rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.tendsto_coe]
    simpa [zero_add] using
      (tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero).add tendsto_const_nhds
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ zero_lt_one)] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hε_δ : ε < min x (1 - x) := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hsub : Metric.ball x ε ⊆ Icc 0 1 := by
    rw [Real.ball_eq_Ioo]
    exact fun y hy ↦ ⟨by linarith [hy.1, lt_of_lt_of_le hε_δ (min_le_left _ _)],
      by linarith [hy.2, lt_of_lt_of_le hε_δ (min_le_right _ _)]⟩
  have hmeas : (volume.restrict (Icc (0 : ℝ) 1)) (Metric.ball x ε) = ENNReal.ofReal (2 * ε) := by
    rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.2 hsub, Real.ball_eq_Ioo,
      Real.volume_Ioo]
    congr 1; ring
  rw [hmeas, ennreal_log_ofReal_of_pos (by positivity), ← EReal.coe_mul,
    Real.log_mul two_ne_zero hε_pos.ne']
  congr 1
  have hlog_ne : Real.log ε ≠ 0 := (Real.log_neg hε_pos hε1).ne
  field_simp [hlog_ne]

/-- At every interior point `x ∈ (0, 1)`, Lebesgue measure restricted to `[0, 1]` has
`lowerScalingExponent x = 1`. -/
theorem lowerScalingExponent_volume_restrict_Icc {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    lowerScalingExponent (volume.restrict (Icc (0 : ℝ) 1)) x = 1 :=
  (tendsto_scalingQuotient_volume_restrict_Icc hx).liminf_eq

/-- At every interior point `x ∈ (0, 1)`, Lebesgue measure restricted to `[0, 1]` has
`upperScalingExponent x = 1`. -/
theorem upperScalingExponent_volume_restrict_Icc {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    upperScalingExponent (volume.restrict (Icc (0 : ℝ) 1)) x = 1 :=
  (tendsto_scalingQuotient_volume_restrict_Icc hx).limsup_eq

end PaperLib.MeasureTheory.Measure

end

end
