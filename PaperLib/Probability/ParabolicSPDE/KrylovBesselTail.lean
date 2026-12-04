module

public import PaperLib.Probability.ParabolicSPDE.KrylovKernelBounds

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.Semigroup

/-!
# Exact Tail Integration-by-Parts and Convolution Bounds for `besselInvTest`

Proves that outside `closedBall x (1 / 2)` (containing `tsupport φ`), `|besselInvTest β φ z|`
is bounded by `C * ∫_{s > 1} s^(-β/2 - 1) e^(-s) (K_s ⋆ |φ|) z ds`, yielding both
`|besselInvTest β φ z| ≤ C * (G_β ⋆ |φ|) z` and the global convolution domination
`∫ z, |besselInvTest β φ z| * G_β (z - y) ≤ C * ∫ z in ball x 1, G_β (z - y)`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set TauCeti Topology
open scoped Convolution ENNReal InnerProductSpace Laplacian NNReal

namespace ProbabilityTheory

namespace KrylovBessel

/-! ### Exact tail integration-by-parts and convolution domination for `besselInvTest` -/

section BesselInvTail

/-- Exact antiderivative evaluation: for `a > 0` and `w > 1`,
`∫ s in Ioo 1 w, s ^ (-a - 1) * (w - s) ^ (a - 1) = (1 / (a * w)) * (w - 1) ^ a`. -/
theorem integral_Ioo_rpow_neg_sub_one_mul_sub_rpow {a w : ℝ} (ha : 0 < a) (hw : 1 < w) :
    ∫ s in Ioo (1 : ℝ) w, s ^ (-a - 1) * (w - s) ^ (a - 1) = (1 / (a * w)) * (w - 1) ^ a := by
  have hw0 : 0 < w := lt_trans zero_lt_one hw
  let F : ℝ → ℝ := fun s ↦ -(1 / (a * w)) * ((w - s) / s) ^ a
  have hF_cont : ContinuousOn F (Icc 1 w) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun s hs ↦ ?_)
    · exact (continuousOn_const.sub continuousOn_id).div continuousOn_id fun s hs ↦
        ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1)
    · exact Or.inr ha.le
  have hF_deriv : ∀ s ∈ Ioo (1 : ℝ) w,
      HasDerivAt F (s ^ (-a - 1) * (w - s) ^ (a - 1)) s := fun s ⟨hs1, hsw⟩ ↦ by
    have hs0 : 0 < s := lt_trans zero_lt_one hs1
    have hws : 0 < w - s := sub_pos.mpr hsw
    have hq : HasDerivAt (fun u : ℝ ↦ (w - u) / u) (-w / s ^ 2) s := by
      have h1 := ((hasDerivAt_const s w).sub (hasDerivAt_id s)).div (hasDerivAt_id s) hs0.ne'
      refine h1.congr_deriv ?_; dsimp only [Pi.sub_apply, id_eq]; field_simp [hs0.ne']; ring
    have hrp := hq.rpow_const (p := a) (Or.inl (div_pos hws hs0).ne')
    refine (hrp.const_mul (-(1 / (a * w)))).congr_deriv ?_
    rw [div_rpow hws.le hs0.le]
    have hpow : (s ^ (a - 1))⁻¹ * (s ^ 2)⁻¹ = s ^ (-a - 1) := by
      rw [← rpow_neg hs0.le, ← rpow_natCast s 2, ← rpow_neg hs0.le, ← rpow_add hs0]
      congr 1; push_cast; ring
    calc -(1 / (a * w)) * (-w / s ^ 2 * a * ((w - s) ^ (a - 1) / s ^ (a - 1)))
        = (a * w / (a * w)) * ((s ^ (a - 1))⁻¹ * (s ^ 2)⁻¹) * (w - s) ^ (a - 1) := by ring
      _ = s ^ (-a - 1) * (w - s) ^ (a - 1) := by
          rw [div_self (mul_pos ha hw0).ne', one_mul, hpow]
  have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ (-a - 1) * (w - s) ^ (a - 1)) volume 1 w := by
    have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (a - 1)) volume 0 (w - 1) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 : IntervalIntegrable (fun s : ℝ ↦ (w - s) ^ (a - 1)) volume 1 w := by
      have hc := h1.comp_sub_left w
      simpa only [sub_zero, sub_sub_cancel] using hc.symm
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hw.le] at h2 ⊢
    have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (-a - 1) * (w - s) ^ (a - 1)) (Ioo 1 w) :=
      ((continuousOn_id (s := Ioo 1 w)).rpow_const fun s hs ↦
        Or.inl (ne_of_gt (lt_trans zero_lt_one hs.1))).mul
      (((continuousOn_const.sub continuousOn_id : ContinuousOn _ (Ioo 1 w))).rpow_const
        fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne')
    refine h2.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s ⟨hs1, hsw⟩ ↦ ?_)
    have hs0 : 0 < s := lt_trans zero_lt_one hs1
    have hws : 0 < w - s := sub_pos.mpr hsw
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : s ^ (-a - 1) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hs1.le (by linarith)
    exact mul_le_of_le_one_left (by positivity) hle
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hw.le hF_cont hF_deriv hint
  rw [intervalIntegral.integral_of_le hw.le, integral_Ioc_eq_integral_Ioo] at hftc
  rw [hftc]
  simp only [F, sub_self, zero_div, zero_rpow ha.ne', mul_zero, div_one, neg_mul]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Exact tail IBP representation of `besselInvTest β φ`**: if `β ∈ (0, 2)`, `φ ∈ C²` has
`tsupport φ ⊆ closedBall x (1 / 2)`, and `1 ≤ ‖z - x‖`, then
`besselInvTest β φ z = -(β / (2 * Γ(1 - β / 2))) * ∫_{t > 0} t ^ (-β/2 - 1) e^{-t} (K_t ⋆ φ) z`. -/
theorem besselInvTest_eq_tail_integral {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) {x : E} {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hsupp : tsupport φ ⊆ closedBall x (1 / 2)) {z : E}
    (hz : 1 ≤ ‖z - x‖) :
    besselInvTest β φ z = -(β / (2 * Real.Gamma (1 - β / 2))) *
      ∫ t in Ioi (0 : ℝ), t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ φ) z := by
  have h2β : 0 < 2 - β := sub_pos.mpr hβ₂
  have hc : HasCompactSupport φ :=
    (isCompact_closedBall x (1 / 2)).of_isClosed_subset isClosed_closure hsupp
  obtain ⟨M₁, hM₁⟩ := hφ.continuous.bounded_above_of_compact_support hc
  obtain ⟨M₂, hM₂⟩ := hφ.continuous_laplacian.bounded_above_of_compact_support hc.laplacian
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg (φ x)).trans (hM₁ x)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg (Δ φ x)).trans (hM₂ x)
  have hmeas_g : AEStronglyMeasurable (fun y : E ↦ φ y - Δ φ y) volume :=
    (hφ.continuous.sub hφ.continuous_laplacian).aestronglyMeasurable
  have hbd_g : ∀ y : E, |φ y - Δ φ y| ≤ M₁ + M₂ := fun y ↦
    (abs_sub _ _).trans (add_le_add (hM₁ y) (hM₂ y))
  have hsub_eq : besselInvTest β φ z = (Real.Gamma (1 - β / 2))⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (-β / 2) * exp (-t) *
        ((heatKernel t ⋆ φ) z - (heatKernel t ⋆ Δ φ) z) := by
    rw [besselInvTest_def, besselPotentialOp_eq_subordination h2β hmeas_g hbd_g z]
    rw [show (2 - β) / 2 = 1 - β / 2 by ring, show (1 - β / 2) - 1 = -β / 2 by ring]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht' : 0 < t := ht
    have hi1 : Integrable (fun y : E ↦ heatKernel t y * φ (z - y)) volume :=
      (integrable_heatKernel ht').smul_of_top_left (memLp_top_of_bound
        (hφ.continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume z))
        M₁ (.of_forall fun _ ↦ hM₁ _))
    have hi2 : Integrable (fun y : E ↦ heatKernel t y * Δ φ (z - y)) volume :=
      (integrable_heatKernel ht').smul_of_top_left (memLp_top_of_bound
        (hφ.continuous_laplacian.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume z))
        M₂ (.of_forall fun _ ↦ hM₂ _))
    congr 1
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_sub]
    exact integral_sub hi1 hi2
  -- Exponential small-time decay of `|(heatKernel t ⋆ φ) z|` since `dist z (tsupport φ) ≥ 1 / 2`.
  let V : ℝ := (volume (closedBall x (1 / 2))).toReal
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hKφ_small : ∀ t : ℝ, 0 < t →
      |(heatKernel t ⋆ φ) z| ≤
        M₁ * V * (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-1 / (16 * t)) :=
    fun t ht ↦ by
    rw [convolution_lsmul_swap]
    have hsupp_zero : ∀ y : E, y ∉ closedBall x (1 / 2) →
        heatKernel t (z - y) * φ y = 0 := fun y hy ↦ by
      have hφ0 : φ y = 0 := by
        by_contra hne
        exact hy (hsupp (subset_tsupport φ hne))
      simp [hφ0]
    have heq_set : ∫ y : E, heatKernel t (z - y) * φ y =
        ∫ y in closedBall x (1 / 2), heatKernel t (z - y) * φ y := by
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hy : y ∈ closedBall x (1 / 2)
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, hsupp_zero y hy]
    simp only [smul_eq_mul]
    rw [heq_set]
    calc |∫ y in closedBall x (1 / 2), heatKernel t (z - y) * φ y|
        ≤ ∫ y in closedBall x (1 / 2), |heatKernel t (z - y) * φ y| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun y : E ↦ heatKernel t (z - y) * φ y)
      _ ≤ ∫ _ in closedBall x (1 / 2),
            M₁ * (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-1 / (16 * t)) := by
          refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_closedBall_lt_top.ne))
            measurableSet_closedBall fun y hy ↦ ?_
          · exact ((((contDiff_heatKernel (k := 0) t).continuous.comp
              (continuous_const.sub continuous_id)).mul
              hφ.continuous).abs.continuousOn).integrableOn_compact
              (isCompact_closedBall x (1 / 2))
          · rw [abs_mul, abs_of_pos (heatKernel_pos ht _), heatKernel_apply]
            have hyx : ‖y - x‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hy
            have hzy : 1 / 2 ≤ ‖z - y‖ := by
              have htri : ‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖ := by
                simpa only [sub_add_sub_cancel] using norm_add_le (z - y) (y - x)
              linarith
            have hsq : (1 / 4 : ℝ) ≤ ‖z - y‖ ^ 2 := by
              have : (1 / 2 : ℝ) ^ 2 ≤ ‖z - y‖ ^ 2 := sq_le_sq' (by linarith) hzy
              linarith
            have hexp : exp (-‖z - y‖ ^ 2 / (4 * t)) ≤ exp (-1 / (16 * t)) := by
              refine exp_le_exp.mpr ?_
              have hdiv : (1 / 4 : ℝ) / (4 * t) ≤ ‖z - y‖ ^ 2 / (4 * t) :=
                div_le_div_of_nonneg_right hsq (by positivity)
              have : (1 / 4 : ℝ) / (4 * t) = 1 / (16 * t) := by ring
              rw [neg_div, neg_div]; linarith
            have hKbd : (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
                exp (-‖z - y‖ ^ 2 / (4 * t)) ≤
                (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-1 / (16 * t)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
            calc (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
                  exp (-‖z - y‖ ^ 2 / (4 * t)) * |φ y|
                ≤ (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-1 / (16 * t)) * M₁ :=
                  mul_le_mul hKbd (hM₁ y) (abs_nonneg _) (by positivity)
              _ = M₁ * (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-1 / (16 * t)) := by
                  ring
      _ = M₁ * V * (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-1 / (16 * t)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]; simp only [V]; ring
  let G : ℝ → ℝ := fun t ↦ if t = 0 then 0 else t ^ (-β / 2) * exp (-t) * (heatKernel t ⋆ φ) z
  let g1 : ℝ → ℝ := fun t ↦ -(β / 2) * t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ φ) z
  let g2 : ℝ → ℝ := fun t ↦
    t ^ (-β / 2) * exp (-t) * ((heatKernel t ⋆ φ) z - (heatKernel t ⋆ Δ φ) z)
  have hG_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt G (g1 t - g2 t) t := fun t ht ↦ by
    have ht' : 0 < t := ht
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (-β / 2)) ((-β / 2) * t ^ (-β / 2 - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (p := -β / 2) (Or.inl ht'.ne')
    have h2 : HasDerivAt (fun s : ℝ ↦ exp (-s)) (-exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have h3 := hasDerivAt_heatKernel_convolution_of_hasCompactSupport hφ hc ht' z
    have hprod : HasDerivAt (fun s : ℝ ↦ s ^ (-β / 2) * exp (-s) * (heatKernel s ⋆ φ) z)
        (g1 t - g2 t) t :=
      ((h1.mul h2).mul h3).congr_deriv (by simp only [g1, g2, Pi.mul_apply]; ring)
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht'] with s hs
    simp [G, hs.ne']
  have hG_cont0 : ContinuousWithinAt G (Ici 0) 0 := by
    obtain ⟨M₀, hM₀0, hM₀⟩ :=
      exists_rpow_mul_exp_neg_div_le (-β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1)
        (by norm_num : (0 : ℝ) < 1 / 16)
    let C₀ : ℝ := M₁ * V * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * M₀
    have hlim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa using ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds).const_mul C₀)
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      simp only [G, ht0.ne', ↓reduceIte, Real.norm_eq_abs, abs_mul,
        abs_of_pos (rpow_pos_of_pos ht0 _), abs_of_pos (exp_pos _)]
      have he1 : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have hbd := hKφ_small t ht0
      rw [mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht0.le] at hbd
      have hd := hM₀ t ⟨ht0, ht1.le⟩
      have hpow : t ^ (-β / 2) * t ^ (-(Module.finrank ℝ E : ℝ) / 2) =
          t ^ (-β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1) * t := by
        conv_rhs => arg 2; rw [← rpow_one t]
        rw [← rpow_add ht0, ← rpow_add ht0]; congr 1; ring
      have hstep : t ^ (-β / 2) * exp (-t) * |(heatKernel t ⋆ φ) z| ≤
          t ^ (-β / 2) * 1 * (M₁ * V * ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            t ^ (-(Module.finrank ℝ E : ℝ) / 2)) * exp (-1 / (16 * t))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left he1 (by positivity)) hbd (abs_nonneg _)
          (by positivity)
      calc t ^ (-β / 2) * exp (-t) * |(heatKernel t ⋆ φ) z|
          ≤ M₁ * V * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            ((t ^ (-β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1) * exp (-(1 / 16 : ℝ) / t)) * t) := by
              refine hstep.trans_eq ?_
              have hneg16 : -(1 / 16 : ℝ) / t = -1 / (16 * t) := by ring
              rw [hneg16]
              calc t ^ (-β / 2) * 1 * (M₁ * V * ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
                      t ^ (-(Module.finrank ℝ E : ℝ) / 2)) * exp (-1 / (16 * t)))
                  = M₁ * V * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
                    ((t ^ (-β / 2) * t ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
                      exp (-1 / (16 * t))) := by ring
                _ = M₁ * V * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
                    ((t ^ (-β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1) * exp (-1 / (16 * t))) *
                      t) := by rw [hpow]; ring
        _ ≤ C₀ * t := by
            simp only [C₀]
            have h1 := mul_le_mul_of_nonneg_right hd ht0.le
            have h2 := mul_le_mul_of_nonneg_left h1
              (by positivity : 0 ≤ M₁ * V * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2))
            linarith
    have hIci : Ici (0 : ℝ) = insert 0 (Ioi 0) := by ext y; simp [le_iff_eq_or_lt, eq_comm]
    have hG0 : G 0 = 0 := ite_eq_left rfl
    rw [ContinuousWithinAt, hG0, hIci, nhdsWithin_insert]
    exact tendsto_sup.mpr ⟨tendsto_pure_left.mpr fun s hs ↦ by rw [hG0]; exact mem_of_mem_nhds hs,
      hlim⟩
  have hG_top : Tendsto G atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_exp_neg_atTop_nhds_zero.const_mul M₁))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    simp only [G, ht0.ne', ↓reduceIte, Real.norm_eq_abs, abs_mul,
      abs_of_pos (rpow_pos_of_pos ht0 _), abs_of_pos (exp_pos _)]
    have hpow : t ^ (-β / 2) ≤ 1 := rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
    calc t ^ (-β / 2) * exp (-t) * |(heatKernel t ⋆ φ) z|
        ≤ 1 * exp (-t) * M₁ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpow (exp_pos _).le)
            (norm_heatKernel_convolution_le ht0 (.of_forall hM₁) z) (abs_nonneg _) (by positivity)
      _ = M₁ * exp (-t) := by ring
  have hg1_int : IntegrableOn g1 (Ioi 0) volume := by
    have hcont : ContinuousOn g1 (Ioi 0) := by
      refine ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
        Or.inl (ne_of_gt ht))).mul (continuous_exp.comp continuous_neg).continuousOn).mul ?_
      intro t ht
      exact (hasDerivAt_heatKernel_convolution_of_hasCompactSupport
        hφ hc ht z).continuousAt.continuousWithinAt
    have hsm : IntegrableOn g1 (Ioc 0 1) volume := by
      obtain ⟨M₀, _, hM₀⟩ :=
        exists_rpow_mul_exp_neg_div_le (-β / 2 - 1 - (Module.finrank ℝ E : ℝ) / 2)
          (by norm_num : (0 : ℝ) < 1 / 16)
      let C₀ : ℝ := (β / 2) * M₁ * V * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * M₀
      refine (integrableOn_const (C := C₀) (hs := measure_Ioc_lt_top.ne)).mono'
        ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      simp only [g1, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (half_pos hβ₀),
        abs_of_pos (rpow_pos_of_pos ht0 _), abs_of_pos (exp_pos _)]
      have he1 : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have hbd := hKφ_small t ht0
      rw [mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht0.le] at hbd
      have hd := hM₀ t ht
      have hpow : t ^ (-β / 2 - 1) * t ^ (-(Module.finrank ℝ E : ℝ) / 2) =
          t ^ (-β / 2 - 1 - (Module.finrank ℝ E : ℝ) / 2) := by
        rw [← rpow_add ht0]; congr 1; ring
      have hneg16 : -(1 / 16 : ℝ) / t = -1 / (16 * t) := by ring
      calc β / 2 * t ^ (-β / 2 - 1) * exp (-t) * |(heatKernel t ⋆ φ) z|
          ≤ β / 2 * t ^ (-β / 2 - 1) * 1 * (M₁ * V * ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              t ^ (-(Module.finrank ℝ E : ℝ) / 2)) * exp (-1 / (16 * t))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left he1 (by positivity)) hbd (abs_nonneg _)
              (by positivity)
        _ = (β / 2) * M₁ * V * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            (t ^ (-β / 2 - 1 - (Module.finrank ℝ E : ℝ) / 2) * exp (-(1 / 16 : ℝ) / t)) := by
            rw [hneg16, ← hpow]; ring
        _ ≤ C₀ := by
            simp only [C₀]
            exact mul_le_mul_of_nonneg_left hd (by positivity)
    have hlg : IntegrableOn g1 (Ioi 1) volume := by
      have hdom : IntegrableOn (fun t : ℝ ↦ (β / 2 * M₁) * exp (-t)) (Ioi 1) volume :=
        (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1 |>.congr_fun
          (fun t _ ↦ by simp) measurableSet_Ioi).const_mul _
      refine hdom.mono' ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 ≤ t := le_of_lt ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      simp only [g1, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (half_pos hβ₀),
        abs_of_pos (rpow_pos_of_pos ht0 _), abs_of_pos (exp_pos _)]
      have hpow : t ^ (-β / 2 - 1) ≤ 1 := rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
      calc β / 2 * t ^ (-β / 2 - 1) * exp (-t) * |(heatKernel t ⋆ φ) z|
          ≤ β / 2 * 1 * exp (-t) * M₁ :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (half_pos hβ₀).le) (exp_pos _).le)
              (norm_heatKernel_convolution_le ht0 (.of_forall hM₁) z) (abs_nonneg _) (by positivity)
        _ = β / 2 * M₁ * exp (-t) := by ring
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hsm.union hlg
  have hg2_int : IntegrableOn g2 (Ioi 0) volume := by
    have hcont : ContinuousOn g2 (Ioi 0) := by
      refine ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ne_of_gt ht)).mul
        (continuous_exp.comp continuous_neg).continuousOn).mul (ContinuousOn.sub ?_ ?_)
      · intro t ht
        exact (hasDerivAt_heatKernel_convolution_of_hasCompactSupport
          hφ hc ht z).continuousAt.continuousWithinAt
      · intro t ht
        exact (hasDerivAt_heatKernel_convolution ht
          (.of_forall hM₂) z).continuousAt.continuousWithinAt
    have hdom : IntegrableOn (fun t : ℝ ↦ (M₁ + M₂) * (t ^ (-β / 2) * exp (-t))) (Ioi 0) volume :=
      ((Real.GammaIntegral_convergent (half_pos h2β)).congr_fun
        (fun t _ ↦ by rw [mul_comm]; congr 2; ring) measurableSet_Ioi).const_mul (M₁ + M₂)
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    simp only [g2, Real.norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos ht0 _),
      abs_of_pos (exp_pos _)]
    calc t ^ (-β / 2) * exp (-t) * |(heatKernel t ⋆ φ) z - (heatKernel t ⋆ Δ φ) z|
        ≤ t ^ (-β / 2) * exp (-t) * (M₁ + M₂) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
            (norm_heatKernel_convolution_le ht0 (.of_forall hM₁) z)
            (norm_heatKernel_convolution_le ht0 (.of_forall hM₂) z))) (by positivity)
      _ = (M₁ + M₂) * (t ^ (-β / 2) * exp (-t)) := by ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hG_cont0 hG_deriv (hg1_int.sub hg2_int) hG_top
  simp only [G, ↓reduceIte, sub_zero] at hftc
  rw [integral_sub hg1_int hg2_int] at hftc
  have hg2_eq : ∫ t in Ioi (0 : ℝ), g2 t = ∫ t in Ioi (0 : ℝ), g1 t := by linarith
  have hg1_eq : ∫ t in Ioi (0 : ℝ), g1 t =
      -(β / 2) * ∫ t in Ioi (0 : ℝ), t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ φ) z := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp only [g1]; ring
  rw [hsub_eq]
  change (Real.Gamma (1 - β / 2))⁻¹ * (∫ t in Ioi (0 : ℝ), g2 t) = _
  rw [hg2_eq, hg1_eq]
  ring

/-- Pointwise tail bound on `|besselInvTest β φ z|` for `‖z - x‖ ≥ 1` by the `s > 1` subordinate
integral of `|φ|`. -/
theorem exists_abs_besselInvTest_tail_bound {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) {x : E}
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : tsupport φ ⊆ closedBall x (1 / 2)) :
    ∃ C ≥ 0, ∀ z : E, 1 ≤ ‖z - x‖ →
      |besselInvTest β φ z| ≤ C *
        ∫ s in Ioi (1 : ℝ), s ^ (-β / 2 - 1) * exp (-s) *
          (heatKernel s ⋆ (fun y ↦ |φ y|)) z := by
  have h2β : 0 < 2 - β := sub_pos.mpr hβ₂
  have hc : HasCompactSupport φ :=
    (isCompact_closedBall x (1 / 2)).of_isClosed_subset isClosed_closure hsupp
  obtain ⟨M₁, hM₁⟩ := hφ.continuous.bounded_above_of_compact_support hc
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg (φ x)).trans (hM₁ x)
  have hγ : 0 < Real.Gamma (1 - β / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨M₀, hM₀0, hM₀⟩ :=
    exists_rpow_mul_exp_neg_div_le (-β / 2 - 1 - (Module.finrank ℝ E : ℝ) / 2)
      (by norm_num : (0 : ℝ) < 1 / 32)
  let A₀ : ℝ := max M₀ (2 ^ (β / 2 + 1 + (Module.finrank ℝ E : ℝ) / 2))
  have hA₀0 : 0 ≤ A₀ := le_trans hM₀0 (le_max_left _ _)
  let A₁ : ℝ := 2 ^ ((Module.finrank ℝ E : ℝ) / 2) * 2 ^ (β / 2 + 1) * exp 2
  have hA₁0 : 0 ≤ A₁ := by positivity
  let C : ℝ := (β / (2 * Real.Gamma (1 - β / 2))) * (A₀ * A₁ + 1)
  refine ⟨C, by positivity, fun z hz ↦ ?_⟩
  rw [besselInvTest_eq_tail_integral hβ₀ hβ₂ hφ hsupp hz, abs_mul, abs_neg,
    abs_of_pos (by positivity : 0 < β / (2 * Real.Gamma (1 - β / 2)))]
  -- Bound `|(K_t ⋆ φ) z| ≤ (K_t ⋆ |φ|) z` and bound the `t ∈ (0, 1]` piece by `A₀ * (K_1 ⋆ |φ|) z`.
  have hK_le_K1 : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y ∈ closedBall x (1 / 2),
      t ^ (-β / 2 - 1) * exp (-t) * heatKernel t (z - y) ≤ A₀ * heatKernel 1 (z - y) := by
    intro t ⟨ht0, ht1⟩ y hy
    have hyx : ‖y - x‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hy
    have hzy : 1 / 2 ≤ ‖z - y‖ := by
      have htri : ‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (z - y) (y - x)
      linarith
    have hsq : (1 / 4 : ℝ) ≤ ‖z - y‖ ^ 2 := by
      have : (1 / 2 : ℝ) ^ 2 ≤ ‖z - y‖ ^ 2 := sq_le_sq' (by linarith) hzy
      linarith
    have he1 : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    rw [heatKernel_apply, heatKernel_apply,
      mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht0.le]
    simp only [mul_one]
    have hpow : t ^ (-β / 2 - 1) * t ^ (-(Module.finrank ℝ E : ℝ) / 2) =
        t ^ (-β / 2 - 1 - (Module.finrank ℝ E : ℝ) / 2) := by
      rw [← rpow_add ht0]; congr 1; ring
    by_cases ht_half : t ≤ 1 / 2
    · have hexp_split : -‖z - y‖ ^ 2 / (4 * t) ≤ -(1 / 32 : ℝ) / t + (-‖z - y‖ ^ 2 / 4) := by
        have hdiff : ‖z - y‖ ^ 2 / (4 * t) - ‖z - y‖ ^ 2 / 4 =
            ‖z - y‖ ^ 2 * (1 - t) / (4 * t) := by field_simp [ht0.ne']
        have hnum : (1 / 8 : ℝ) ≤ ‖z - y‖ ^ 2 * (1 - t) := by nlinarith
        have hdiv : (1 / 32 : ℝ) / t ≤ ‖z - y‖ ^ 2 * (1 - t) / (4 * t) := by
          rw [div_le_div_iff₀ ht0 (by positivity)]; nlinarith
        rw [neg_div, neg_div, neg_div]; linarith
      have hM := hM₀ t ⟨ht0, ht1⟩
      calc t ^ (-β / 2 - 1) * exp (-t) *
            ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * t ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              exp (-‖z - y‖ ^ 2 / (4 * t)))
          ≤ t ^ (-β / 2 - 1) * 1 *
            ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * t ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              exp (-(1 / 32 : ℝ) / t + (-‖z - y‖ ^ 2 / 4))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left he1 (by positivity))
              (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp_split) (by positivity))
              (by positivity) (by positivity)
        _ = (t ^ (-β / 2 - 1 - (Module.finrank ℝ E : ℝ) / 2) * exp (-(1 / 32 : ℝ) / t)) *
            ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖z - y‖ ^ 2 / 4)) := by
            rw [exp_add, ← hpow]; ring
        _ ≤ A₀ * ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖z - y‖ ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_right (hM.trans (le_max_left _ _)) (by positivity)
    · push Not at ht_half
      have hexp_le : exp (-‖z - y‖ ^ 2 / (4 * t)) ≤ exp (-‖z - y‖ ^ 2 / 4) := by
        refine exp_le_exp.mpr ?_
        have : ‖z - y‖ ^ 2 / 4 ≤ ‖z - y‖ ^ 2 / (4 * t) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        rw [neg_div, neg_div]; linarith
      have hpow_le : t ^ (-β / 2 - 1 - (Module.finrank ℝ E : ℝ) / 2) ≤
          2 ^ (β / 2 + 1 + (Module.finrank ℝ E : ℝ) / 2) := by
        have h1 : t ^ (-β / 2 - 1 - (Module.finrank ℝ E : ℝ) / 2) ≤
            (1 / 2 : ℝ) ^ (-β / 2 - 1 - (Module.finrank ℝ E : ℝ) / 2) :=
          rpow_le_rpow_of_nonpos (by norm_num) ht_half.le
            (by have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _; linarith)
        refine h1.trans_eq ?_
        rw [one_div, inv_rpow (by norm_num), ← rpow_neg (by norm_num)]
        congr 1; ring
      calc t ^ (-β / 2 - 1) * exp (-t) *
            ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * t ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              exp (-‖z - y‖ ^ 2 / (4 * t)))
          ≤ t ^ (-β / 2 - 1) * 1 *
            ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * t ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              exp (-‖z - y‖ ^ 2 / 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left he1 (by positivity))
              (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity) (by positivity)
        _ = t ^ (-β / 2 - 1 - (Module.finrank ℝ E : ℝ) / 2) *
            ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖z - y‖ ^ 2 / 4)) := by
            rw [← hpow]; ring
        _ ≤ A₀ * ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖z - y‖ ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_right (hpow_le.trans (le_max_right _ _)) (by positivity)
  have hK1_le_Ks : ∀ s ∈ Ioc (1 : ℝ) 2, ∀ w : E,
      heatKernel 1 w ≤ A₁ * (s ^ (-β / 2 - 1) * exp (-s) * heatKernel s w) := by
    intro s ⟨hs1, hs2⟩ w
    have hs0 : 0 < s := lt_trans zero_lt_one hs1
    rw [heatKernel_apply, heatKernel_apply,
      mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) hs0.le]
    simp only [mul_one]
    have hpow_d : 1 ≤ (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        s ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
      have h1 : s ^ (-(Module.finrank ℝ E : ℝ) / 2) ≥
          (2 : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
        rpow_le_rpow_of_nonpos hs0 hs2
          (by have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _; linarith)
      have h2 : (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          (2 : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 2) = 1 := by
        rw [← rpow_add two_pos,
          show (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 by ring, rpow_zero]
      calc (1 : ℝ) = (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
              (2 : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 2) := h2.symm
        _ ≤ (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
              s ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hpow_b : 1 ≤ (2 : ℝ) ^ (β / 2 + 1) * s ^ (-β / 2 - 1) := by
      have h1 : (2 : ℝ) ^ (-β / 2 - 1) ≤ s ^ (-β / 2 - 1) :=
        rpow_le_rpow_of_nonpos hs0 hs2 (by linarith)
      have h2 : (2 : ℝ) ^ (β / 2 + 1) * (2 : ℝ) ^ (-β / 2 - 1) = 1 := by
        rw [← rpow_add two_pos, show (β / 2 + 1) + (-β / 2 - 1) = 0 by ring, rpow_zero]
      calc (1 : ℝ) = (2 : ℝ) ^ (β / 2 + 1) * (2 : ℝ) ^ (-β / 2 - 1) := h2.symm
        _ ≤ (2 : ℝ) ^ (β / 2 + 1) * s ^ (-β / 2 - 1) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hexp_s : 1 ≤ exp 2 * exp (-s) := by
      rw [← exp_add]; exact one_le_exp (by linarith)
    have hexp_w : exp (-‖w‖ ^ 2 / 4) ≤ exp (-‖w‖ ^ 2 / (4 * s)) := by
      refine exp_le_exp.mpr ?_
      have : ‖w‖ ^ 2 / (4 * s) ≤ ‖w‖ ^ 2 / 4 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
      rw [neg_div, neg_div]; linarith
    have hmul3 : (1 : ℝ) ≤ (2 ^ ((Module.finrank ℝ E : ℝ) / 2) *
        s ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        (2 ^ (β / 2 + 1) * s ^ (-β / 2 - 1)) * (exp 2 * exp (-s)) := by
      have h12 := mul_le_mul hpow_d hpow_b zero_le_one (by positivity)
      rw [one_mul] at h12
      simpa using mul_le_mul h12 hexp_s zero_le_one (by positivity)
    calc (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖w‖ ^ 2 / 4)
        ≤ (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖w‖ ^ 2 / (4 * s)) :=
          mul_le_mul_of_nonneg_left hexp_w (by positivity)
      _ = 1 * ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖w‖ ^ 2 / (4 * s))) := by
          rw [one_mul]
      _ ≤ ((2 ^ ((Module.finrank ℝ E : ℝ) / 2) * s ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
            (2 ^ (β / 2 + 1) * s ^ (-β / 2 - 1)) * (exp 2 * exp (-s))) *
            ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖w‖ ^ 2 / (4 * s))) :=
          mul_le_mul_of_nonneg_right hmul3 (by positivity)
      _ = A₁ * (s ^ (-β / 2 - 1) * exp (-s) *
            ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * s ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              exp (-‖w‖ ^ 2 / (4 * s)))) := by simp only [A₁]; ring
  -- Pointwise convolution bounds:
  have hconv_abs : ∀ t : ℝ, 0 < t → |(heatKernel t ⋆ φ) z| ≤
      (heatKernel t ⋆ (fun y ↦ |φ y|)) z := fun t ht ↦ by
    rw [convolution_lsmul_swap, convolution_lsmul_swap]
    simp only [smul_eq_mul]
    calc |∫ y : E, heatKernel t (z - y) * φ y|
        ≤ ∫ y : E, |heatKernel t (z - y) * φ y| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun y : E ↦ heatKernel t (z - y) * φ y)
      _ = ∫ y : E, heatKernel t (z - y) * |φ y| := by
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only; rw [abs_mul, abs_of_pos (heatKernel_pos ht _)]
  have hconv_small : ∀ t ∈ Ioc (0 : ℝ) 1,
      t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ (fun y ↦ |φ y|)) z ≤
        A₀ * (heatKernel 1 ⋆ (fun y ↦ |φ y|)) z := fun t ht ↦ by
    rw [convolution_lsmul_swap, convolution_lsmul_swap]
    simp only [smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul]
    have hi_lhs : Integrable (fun y : E ↦
        t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t (z - y) * |φ y|)) volume :=
      ((((integrable_heatKernel ht.1).comp_sub_left z).const_mul M₁).mono'
        ((((contDiff_heatKernel (k := 0) t).continuous.comp
          (continuous_const.sub continuous_id)).mul hφ.continuous.abs).aestronglyMeasurable)
        (.of_forall fun y ↦ by
          dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
          rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos ht.1 _).le (abs_nonneg _)),
            mul_comm M₁]
          exact mul_le_mul_of_nonneg_left (hM₁ y) (heatKernel_pos ht.1 _).le)).const_mul _
    have hi_rhs : Integrable (fun y : E ↦ A₀ * (heatKernel 1 (z - y) * |φ y|)) volume :=
      ((((integrable_heatKernel zero_lt_one).comp_sub_left z).const_mul M₁).mono'
        ((((contDiff_heatKernel (k := 0) 1).continuous.comp
          (continuous_const.sub continuous_id)).mul hφ.continuous.abs).aestronglyMeasurable)
        (.of_forall fun y ↦ by
          dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
          rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos zero_lt_one _).le (abs_nonneg _)),
            mul_comm M₁]
          exact mul_le_mul_of_nonneg_left (hM₁ y) (heatKernel_pos zero_lt_one _).le)).const_mul _
    refine integral_mono hi_lhs hi_rhs fun y ↦ ?_
    by_cases hy : y ∈ closedBall x (1 / 2)
    · calc t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t (z - y) * |φ y|)
          = (t ^ (-β / 2 - 1) * exp (-t) * heatKernel t (z - y)) * |φ y| := by ring
        _ ≤ (A₀ * heatKernel 1 (z - y)) * |φ y| :=
            mul_le_mul_of_nonneg_right (hK_le_K1 t ht y hy) (abs_nonneg _)
        _ = A₀ * (heatKernel 1 (z - y) * |φ y|) := by ring
    · have hφ0 : φ y = 0 := by by_contra hne; exact hy (hsupp (subset_tsupport φ hne))
      simp [hφ0]
  have hconv_K1 : ∀ s ∈ Ioc (1 : ℝ) 2,
      (heatKernel 1 ⋆ (fun y ↦ |φ y|)) z ≤
        A₁ * (s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z) := fun s hs ↦ by
    have hs0 : 0 < s := lt_trans zero_lt_one hs.1
    rw [convolution_lsmul_swap, convolution_lsmul_swap]
    simp only [smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul]
    have hi_lhs : Integrable (fun y : E ↦ heatKernel 1 (z - y) * |φ y|) volume :=
      (((integrable_heatKernel zero_lt_one).comp_sub_left z).const_mul M₁).mono'
        ((((contDiff_heatKernel (k := 0) 1).continuous.comp
          (continuous_const.sub continuous_id)).mul hφ.continuous.abs).aestronglyMeasurable)
        (.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos zero_lt_one _).le (abs_nonneg _)),
            mul_comm M₁]
          exact mul_le_mul_of_nonneg_left (hM₁ y) (heatKernel_pos zero_lt_one _).le)
    have hi_rhs : Integrable (fun y : E ↦
        A₁ * (s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s (z - y) * |φ y|))) volume :=
      (((((integrable_heatKernel hs0).comp_sub_left z).const_mul M₁).mono'
        ((((contDiff_heatKernel (k := 0) s).continuous.comp
          (continuous_const.sub continuous_id)).mul hφ.continuous.abs).aestronglyMeasurable)
        (.of_forall fun y ↦ by
          dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
          rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos hs0 _).le (abs_nonneg _)),
            mul_comm M₁]
          exact mul_le_mul_of_nonneg_left (hM₁ y)
            (heatKernel_pos hs0 _).le)).const_mul _).const_mul _
    refine integral_mono hi_lhs hi_rhs fun y ↦ ?_
    calc heatKernel 1 (z - y) * |φ y|
        ≤ (A₁ * (s ^ (-β / 2 - 1) * exp (-s) * heatKernel s (z - y))) * |φ y| :=
          mul_le_mul_of_nonneg_right (hK1_le_Ks s hs (z - y)) (abs_nonneg _)
      _ = A₁ * (s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s (z - y) * |φ y|)) := by ring
  -- Integrability of `s ↦ s^(-β/2 - 1) * exp(-s) * (K_s ⋆ |φ|) z` on `(1, ∞)` and `(0, 1]`:
  have hsm_conv : StronglyMeasurable
      (fun q : ℝ × E ↦ (heatKernel q.1 ⋆ (fun y ↦ |φ y|)) q.2) :=
    stronglyMeasurable_heatKernel_convolution hφ.continuous.abs
  have hm_abs : Measurable (fun t : ℝ ↦
      t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ (fun y ↦ |φ y|)) z) :=
    ((measurable_id.pow_const _).mul (continuous_exp.measurable.comp measurable_neg)).mul
      (hsm_conv.measurable.comp (measurable_id.prodMk measurable_const))
  have hi_Ioi1 : IntegrableOn (fun s : ℝ ↦
      s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z) (Ioi 1) volume := by
    have hdom : IntegrableOn (fun s : ℝ ↦ M₁ * exp (-s)) (Ioi 1) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1 |>.congr_fun
        (fun s _ ↦ by simp) measurableSet_Ioi).const_mul M₁
    refine hdom.mono' hm_abs.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono
      fun s hs ↦ ?_)
    have hs1 : 1 ≤ s := le_of_lt hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    have hnn : 0 ≤ (heatKernel s ⋆ (fun y ↦ |φ y|)) z := by
      rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
      exact integral_nonneg fun y ↦ mul_nonneg (heatKernel_pos hs0 _).le (abs_nonneg _)
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow : s ^ (-β / 2 - 1) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
    have hKbd : (heatKernel s ⋆ (fun y ↦ |φ y|)) z ≤ M₁ := by
      have hb := norm_heatKernel_convolution_le (g := fun y ↦ |φ y|) hs0
        (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hM₁ y) z
      rw [Real.norm_eq_abs] at hb
      exact (le_abs_self _).trans hb
    calc s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z
        ≤ 1 * exp (-s) * M₁ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpow (exp_pos _).le) hKbd hnn (by positivity)
      _ = M₁ * exp (-s) := by ring
  have hi_Ioc : IntegrableOn (fun t : ℝ ↦
      t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ (fun y ↦ |φ y|)) z) (Ioc 0 1) volume := by
    refine (integrableOn_const (C := A₀ * (heatKernel 1 ⋆ (fun y ↦ |φ y|)) z)
      (hs := measure_Ioc_lt_top.ne)).mono' hm_abs.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    have hnn : 0 ≤ (heatKernel t ⋆ (fun y ↦ |φ y|)) z := by
      rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
      exact integral_nonneg fun y ↦ mul_nonneg (heatKernel_pos ht.1 _).le (abs_nonneg _)
    rw [Real.norm_of_nonneg (by have ht0 := ht.1; positivity)]
    exact hconv_small t ht
  have hi_tot : IntegrableOn (fun t : ℝ ↦
      t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ (fun y ↦ |φ y|)) z) (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hi_Ioc.union hi_Ioi1
  have hK1_le_int : (heatKernel 1 ⋆ (fun y ↦ |φ y|)) z ≤ A₁ *
      ∫ s in Ioi (1 : ℝ), s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z := by
    have hconst : ∫ _ in Ioc (1 : ℝ) 2, (heatKernel 1 ⋆ (fun y ↦ |φ y|)) z =
        (heatKernel 1 ⋆ (fun y ↦ |φ y|)) z := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]; norm_num
    rw [← hconst]
    have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((hi_Ioi1.mono_set Ioc_subset_Ioi_self).const_mul A₁) measurableSet_Ioc hconv_K1
    rw [integral_const_mul] at h1
    have h2 : ∫ s in Ioc (1 : ℝ) 2,
        s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z ≤
        ∫ s in Ioi (1 : ℝ),
          s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z :=
      setIntegral_mono_set hi_Ioi1 ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ by
        have hs0 : 0 < s := lt_trans zero_lt_one hs
        have hnn : 0 ≤ (heatKernel s ⋆ (fun y ↦ |φ y|)) z := by
          rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
          exact integral_nonneg fun y ↦ mul_nonneg (heatKernel_pos hs0 _).le (abs_nonneg _)
        positivity) (Eventually.of_forall Ioc_subset_Ioi_self)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hA₁0)
  have hpart_small : ∫ t in Ioc (0 : ℝ) 1,
      t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ (fun y ↦ |φ y|)) z ≤
      A₀ * A₁ * ∫ s in Ioi (1 : ℝ),
        s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z := by
    have h1 := setIntegral_mono_on hi_Ioc (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc hconv_small
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc] at h1
    norm_num at h1
    calc ∫ t in Ioc (0 : ℝ) 1,
          t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ (fun y ↦ |φ y|)) z
        ≤ A₀ * (heatKernel 1 ⋆ (fun y ↦ |φ y|)) z := h1
      _ ≤ A₀ * (A₁ * ∫ s in Ioi (1 : ℝ),
            s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z) :=
          mul_le_mul_of_nonneg_left hK1_le_int hA₀0
      _ = A₀ * A₁ * ∫ s in Ioi (1 : ℝ),
            s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z := by ring
  have habs_int : |∫ t in Ioi (0 : ℝ), t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ φ) z| ≤
      (A₀ * A₁ + 1) * ∫ s in Ioi (1 : ℝ),
        s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z := by
    have hle1 : |∫ t in Ioi (0 : ℝ), t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ φ) z| ≤
        ∫ t in Ioi (0 : ℝ), |t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ φ) z| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun t : ℝ ↦ t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ φ) z)
    have hle2 : ∫ t in Ioi (0 : ℝ), |t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ φ) z| ≤
        ∫ t in Ioi (0 : ℝ), t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ (fun y ↦ |φ y|)) z := by
      refine setIntegral_mono_of_nonneg (fun _ _ ↦ abs_nonneg _) (fun t ht ↦ ?_) hi_tot
      have ht0 : 0 < t := ht
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hconv_abs t ht0) (by positivity)
    have hsplit : ∫ t in Ioi (0 : ℝ),
        t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ (fun y ↦ |φ y|)) z =
        (∫ t in Ioc (0 : ℝ) 1,
          t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ (fun y ↦ |φ y|)) z) +
        ∫ s in Ioi (1 : ℝ),
          s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi_Ioc hi_Ioi1]
    calc |∫ t in Ioi (0 : ℝ), t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ φ) z|
        ≤ (∫ t in Ioc (0 : ℝ) 1,
            t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ (fun y ↦ |φ y|)) z) +
          ∫ s in Ioi (1 : ℝ),
            s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z :=
          (hle1.trans hle2).trans_eq hsplit
      _ ≤ (A₀ * A₁ + 1) * ∫ s in Ioi (1 : ℝ),
            s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z := by
          linarith
  calc β / (2 * Real.Gamma (1 - β / 2)) *
        |∫ t in Ioi (0 : ℝ), t ^ (-β / 2 - 1) * exp (-t) * (heatKernel t ⋆ φ) z|
      ≤ β / (2 * Real.Gamma (1 - β / 2)) *
        ((A₀ * A₁ + 1) * ∫ s in Ioi (1 : ℝ),
          s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z) :=
        mul_le_mul_of_nonneg_left habs_int (by positivity)
    _ = C * ∫ s in Ioi (1 : ℝ),
          s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z := by
        simp only [C]; ring

/-- Pointwise tail domination: for `‖z - x‖ ≥ 1`,
`|besselInvTest β φ z| ≤ C * besselPotentialOp β (fun y ↦ |φ y|) z`. -/
theorem exists_abs_besselInvTest_le_besselPotential_abs {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    {x : E} {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : tsupport φ ⊆ closedBall x (1 / 2)) :
    ∃ C ≥ 0, ∀ z : E, 1 ≤ ‖z - x‖ →
      |besselInvTest β φ z| ≤ C * besselPotentialOp β (fun y ↦ |φ y|) z := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_besselInvTest_tail_bound hβ₀ hβ₂ hφ hsupp
  have hc : HasCompactSupport φ :=
    (isCompact_closedBall x (1 / 2)).of_isClosed_subset isClosed_closure hsupp
  obtain ⟨M₁, hM₁⟩ := hφ.continuous.bounded_above_of_compact_support hc
  have hγ : 0 < Real.Gamma (β / 2) := Real.Gamma_pos_of_pos (half_pos hβ₀)
  refine ⟨C₁ * Real.Gamma (β / 2), by positivity, fun z hz ↦ ?_⟩
  have hsub := besselPotentialOp_eq_subordination hβ₀ hφ.continuous.abs.aestronglyMeasurable
    (fun y ↦ by simpa using hM₁ y) z
  have hsm : StronglyMeasurable (fun q : ℝ × E ↦ (heatKernel q.1 ⋆ (fun y ↦ |φ y|)) q.2) :=
    stronglyMeasurable_heatKernel_convolution hφ.continuous.abs
  have hi_all : IntegrableOn (fun s : ℝ ↦
      s ^ (β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z) (Ioi 0) volume := by
    have hdom : IntegrableOn (fun s : ℝ ↦ M₁ * (s ^ (β / 2 - 1) * exp (-s))) (Ioi 0) volume :=
      ((Real.GammaIntegral_convergent (half_pos hβ₀)).congr_fun
        (fun s _ ↦ mul_comm _ _) measurableSet_Ioi).const_mul M₁
    have hm : Measurable (fun s : ℝ ↦
        s ^ (β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z) :=
      ((measurable_id.pow_const _).mul (continuous_exp.measurable.comp measurable_neg)).mul
        (hsm.measurable.comp (measurable_id.prodMk measurable_const))
    refine hdom.mono' hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono
      fun s hs ↦ ?_)
    have hs0 : 0 < s := hs
    have hnn : 0 ≤ (heatKernel s ⋆ (fun y ↦ |φ y|)) z := by
      rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
      exact integral_nonneg fun y ↦ mul_nonneg (heatKernel_pos hs0 _).le (abs_nonneg _)
    rw [Real.norm_of_nonneg (by positivity)]
    have hKbd : (heatKernel s ⋆ (fun y ↦ |φ y|)) z ≤ M₁ := by
      have hb := norm_heatKernel_convolution_le (g := fun y ↦ |φ y|) hs0
        (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hM₁ y) z
      rw [Real.norm_eq_abs] at hb
      exact (le_abs_self _).trans hb
    calc s ^ (β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z
        ≤ s ^ (β / 2 - 1) * exp (-s) * M₁ := mul_le_mul_of_nonneg_left hKbd (by positivity)
      _ = M₁ * (s ^ (β / 2 - 1) * exp (-s)) := by ring
  have hle_int : ∫ s in Ioi (1 : ℝ),
        s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z ≤
      ∫ s in Ioi (0 : ℝ),
        s ^ (β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z := by
    have h1 : ∫ s in Ioi (1 : ℝ),
          s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z ≤
        ∫ s in Ioi (1 : ℝ),
          s ^ (β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z := by
      refine setIntegral_mono_of_nonneg (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        (hi_all.mono_set (Ioi_subset_Ioi zero_le_one))
      · have hs0 : 0 < s := lt_trans zero_lt_one hs
        have hnn : 0 ≤ (heatKernel s ⋆ (fun y ↦ |φ y|)) z := by
          rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
          exact integral_nonneg fun y ↦ mul_nonneg (heatKernel_pos hs0 _).le (abs_nonneg _)
        positivity
      · have hs1 : 1 ≤ s := le_of_lt hs
        have hs0 : 0 < s := lt_trans zero_lt_one hs
        have hnn : 0 ≤ (heatKernel s ⋆ (fun y ↦ |φ y|)) z := by
          rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
          exact integral_nonneg fun y ↦ mul_nonneg (heatKernel_pos hs0 _).le (abs_nonneg _)
        have hpow : s ^ (-β / 2 - 1) ≤ s ^ (β / 2 - 1) :=
          rpow_le_rpow_of_exponent_le hs1 (by linarith)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (exp_pos _).le) hnn
    have h2 : ∫ s in Ioi (1 : ℝ),
          s ^ (β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z ≤
        ∫ s in Ioi (0 : ℝ),
          s ^ (β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z :=
      setIntegral_mono_set hi_all ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ by
        have hs0 : 0 < s := hs
        have hnn : 0 ≤ (heatKernel s ⋆ (fun y ↦ |φ y|)) z := by
          rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
          exact integral_nonneg fun y ↦ mul_nonneg (heatKernel_pos hs0 _).le (abs_nonneg _)
        positivity) (Eventually.of_forall (Ioi_subset_Ioi zero_le_one))
    exact h1.trans h2
  calc |besselInvTest β φ z|
      ≤ C₁ * ∫ s in Ioi (1 : ℝ),
          s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z := hC₁ z hz
    _ ≤ C₁ * ∫ s in Ioi (0 : ℝ),
          s ^ (β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun y ↦ |φ y|)) z :=
        mul_le_mul_of_nonneg_left hle_int hC₁0
    _ = C₁ * Real.Gamma (β / 2) * besselPotentialOp β (fun y ↦ |φ y|) z := by
        rw [hsub]; field_simp [hγ.ne']

/-- **Global convolution domination of `|besselInvTest β φ| ⋆ G_β`**: for `β ∈ (0, 2)` and `C²` test
`φ` supported in `closedBall x (1 / 2)`, there exists `C ≥ 0` such that for EVERY `y : E`,
`∫ z, |besselInvTest β φ z| * G_β (z - y) ≤ C * ∫ z in ball x 1, G_β (z - y)`. -/
theorem exists_integral_abs_besselInvTest_mul_besselKernel_le {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    {x : E} {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : tsupport φ ⊆ closedBall x (1 / 2)) :
    ∃ C ≥ 0, ∀ y : E,
      ∫ z : E, |besselInvTest β φ z| * besselKernel β (z - y) ≤
        C * ∫ z in ball x 1, besselKernel β (z - y) := by
  have h2β : 0 < 2 - β := sub_pos.mpr hβ₂
  have hc : HasCompactSupport φ :=
    (isCompact_closedBall x (1 / 2)).of_isClosed_subset isClosed_closure hsupp
  obtain ⟨M₁, hM₁⟩ := hφ.continuous.bounded_above_of_compact_support hc
  obtain ⟨M₂, hM₂⟩ := hφ.continuous_laplacian.bounded_above_of_compact_support hc.laplacian
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg (φ x)).trans (hM₁ x)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg (Δ φ x)).trans (hM₂ x)
  have hψ_bd : ∀ z : E, |besselInvTest β φ z| ≤ M₁ + M₂ := fun z ↦
    abs_besselInvTest_le hβ₂ (fun y ↦ (abs_sub _ _).trans (add_le_add (hM₁ y) (hM₂ y))) z
  obtain ⟨C_tail, hC_tail0, htail⟩ := exists_abs_besselInvTest_tail_bound hβ₀ hβ₂ hφ hsupp
  let C : ℝ := (M₁ + M₂) + C_tail * (2 / β) * M₁
  refine ⟨C, by positivity, fun y ↦ ?_⟩
  have hint_tot :
      Integrable (fun z : E ↦ |besselInvTest β φ z| * besselKernel β (z - y)) volume := by
    refine (((integrable_besselKernel hβ₀).comp_sub_right y).const_mul (M₁ + M₂)).mono'
      ((integrable_besselInvTest hβ₂ hφ hc).abs.aestronglyMeasurable.mul
        ((integrable_besselKernel hβ₀).aestronglyMeasurable.comp_quasiMeasurePreserving
          (measurePreserving_sub_right volume y).quasiMeasurePreserving))
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (besselKernel_nonneg hβ₀ _))]
    exact mul_le_mul_of_nonneg_right (hψ_bd z) (besselKernel_nonneg hβ₀ _)
  have hsplit : ∫ z : E, |besselInvTest β φ z| * besselKernel β (z - y) =
      (∫ z in ball x 1, |besselInvTest β φ z| * besselKernel β (z - y)) +
      ∫ z in (ball x 1)ᶜ, |besselInvTest β φ z| * besselKernel β (z - y) := by
    rw [← integral_add_compl measurableSet_ball hint_tot]
  have hball_le : ∫ z in ball x 1, |besselInvTest β φ z| * besselKernel β (z - y) ≤
      (M₁ + M₂) * ∫ z in ball x 1, besselKernel β (z - y) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_tot.integrableOn
      ((((integrable_besselKernel hβ₀).comp_sub_right y).const_mul (M₁ + M₂)).integrableOn)
      measurableSet_ball fun z _ ↦ mul_le_mul_of_nonneg_right (hψ_bd z) (besselKernel_nonneg hβ₀ _)
  -- Estimate the exterior piece via Tonelli + heat semigroup + exact antiderivative on `(1, w)`.
  have hcompl_le : ∫ z in (ball x 1)ᶜ, |besselInvTest β φ z| * besselKernel β (z - y) ≤
      C_tail * (2 / β) * M₁ * ∫ z in ball x 1, besselKernel β (z - y) := by
    have hγ : 0 < Real.Gamma (β / 2) := Real.Gamma_pos_of_pos (half_pos hβ₀)
    have hKmeas : Measurable (fun q : ℝ × E ↦ heatKernel q.1 q.2) := by
      have heq : (fun q : ℝ × E ↦ heatKernel q.1 q.2) = fun q ↦
          (4 * π * q.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖q.2‖ ^ 2 / (4 * q.1)) :=
        funext fun q ↦ heatKernel_apply q.1 q.2
      rw [heq]; fun_prop
    have hsm_conv : StronglyMeasurable
        (fun q : ℝ × E ↦ (heatKernel q.1 ⋆ (fun w ↦ |φ w|)) q.2) :=
      stronglyMeasurable_heatKernel_convolution hφ.continuous.abs
    have hae_G := (measurePreserving_sub_right (volume : Measure E) y).quasiMeasurePreserving.ae
      (ae_ofReal_besselKernel_eq_lintegral (E := E) hβ₀)
    -- Step 1: bound the lintegral over `(ball x 1)ᶜ` by the 3-fold lintegral in `(z, s, u)`.
    have hpt_en : ∀ᵐ z : E ∂(volume.restrict (ball x 1)ᶜ),
        ENNReal.ofReal (|besselInvTest β φ z| * besselKernel β (z - y)) ≤
          ENNReal.ofReal (C_tail * (Real.Gamma (β / 2))⁻¹) *
            ∫⁻ s in Ioi (1 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
              ENNReal.ofReal (s ^ (-β / 2 - 1) * u ^ (β / 2 - 1) * exp (-(s + u)) *
                ((heatKernel s ⋆ (fun w ↦ |φ w|)) z * heatKernel u (z - y))) := by
      have hae_r : ∀ᵐ z : E ∂(volume.restrict (ball x 1)ᶜ),
          ENNReal.ofReal (besselKernel β (z - y)) =
            ENNReal.ofReal (Real.Gamma (β / 2))⁻¹ *
              ∫⁻ u in Ioi (0 : ℝ),
                ENNReal.ofReal (u ^ (β / 2 - 1) * exp (-u) * heatKernel u (z - y)) :=
        ae_restrict_of_ae hae_G
      filter_upwards [ae_restrict_mem measurableSet_ball.compl, hae_r] with z hz_mem hzG
      have hz1 : 1 ≤ ‖z - x‖ := by
        simpa [mem_compl_iff, mem_ball, dist_eq_norm] using hz_mem
      have htb := htail z hz1
      have hi_s : IntegrableOn (fun s : ℝ ↦
          s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun w ↦ |φ w|)) z) (Ioi 1) volume := by
        have hdom : IntegrableOn (fun s : ℝ ↦ M₁ * exp (-s)) (Ioi 1) volume :=
          (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1 |>.congr_fun
            (fun s _ ↦ by simp) measurableSet_Ioi).const_mul M₁
        have hm : Measurable (fun s : ℝ ↦
            s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun w ↦ |φ w|)) z) :=
          ((measurable_id.pow_const _).mul (continuous_exp.measurable.comp measurable_neg)).mul
            (hsm_conv.measurable.comp (measurable_id.prodMk measurable_const))
        refine hdom.mono' hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono
          fun s hs ↦ ?_)
        have hs1 : 1 ≤ s := le_of_lt hs
        have hs0 : 0 < s := lt_trans zero_lt_one hs
        have hnn : 0 ≤ (heatKernel s ⋆ (fun w ↦ |φ w|)) z := by
          rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
          exact integral_nonneg fun w ↦ mul_nonneg (heatKernel_pos hs0 _).le (abs_nonneg _)
        rw [Real.norm_of_nonneg (by positivity)]
        have hpow : s ^ (-β / 2 - 1) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
        have hKbd : (heatKernel s ⋆ (fun w ↦ |φ w|)) z ≤ M₁ := by
          have hb := norm_heatKernel_convolution_le (g := fun w ↦ |φ w|) hs0
            (.of_forall fun w ↦ by simpa [Real.norm_eq_abs] using hM₁ w) z
          rw [Real.norm_eq_abs] at hb
          exact (le_abs_self _).trans hb
        calc s ^ (-β / 2 - 1) * exp (-s) * (heatKernel s ⋆ (fun w ↦ |φ w|)) z
            ≤ 1 * exp (-s) * M₁ :=
              mul_le_mul (mul_le_mul_of_nonneg_right hpow (exp_pos _).le) hKbd hnn (by positivity)
          _ = M₁ * exp (-s) := by ring
      have hψ_en : ENNReal.ofReal |besselInvTest β φ z| ≤ ENNReal.ofReal C_tail *
          ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (s ^ (-β / 2 - 1) * exp (-s) *
            (heatKernel s ⋆ (fun w ↦ |φ w|)) z) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi_s ((ae_restrict_mem measurableSet_Ioi).mono
          fun s hs ↦ by
            have hs0 : 0 < s := lt_trans zero_lt_one hs
            have hnn : 0 ≤ (heatKernel s ⋆ (fun w ↦ |φ w|)) z := by
              rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
              exact integral_nonneg fun w ↦ mul_nonneg (heatKernel_pos hs0 _).le (abs_nonneg _)
            positivity), ← ENNReal.ofReal_mul hC_tail0]
        exact ENNReal.ofReal_le_ofReal htb
      have hG_fin : (∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal (u ^ (β / 2 - 1) * exp (-u) * heatKernel u (z - y))) ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hγ)).ne'] at hzG
        exact ENNReal.ofReal_ne_top hzG
      rw [ENNReal.ofReal_mul (abs_nonneg _), hzG, ENNReal.ofReal_mul hC_tail0]
      calc ENNReal.ofReal |besselInvTest β φ z| *
            (ENNReal.ofReal (Real.Gamma (β / 2))⁻¹ *
              ∫⁻ u in Ioi (0 : ℝ),
                ENNReal.ofReal (u ^ (β / 2 - 1) * exp (-u) * heatKernel u (z - y)))
          ≤ (ENNReal.ofReal C_tail *
              ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (s ^ (-β / 2 - 1) * exp (-s) *
                (heatKernel s ⋆ (fun w ↦ |φ w|)) z)) *
            (ENNReal.ofReal (Real.Gamma (β / 2))⁻¹ *
              ∫⁻ u in Ioi (0 : ℝ),
                ENNReal.ofReal (u ^ (β / 2 - 1) * exp (-u) * heatKernel u (z - y))) :=
            mul_le_mul_of_nonneg_right hψ_en zero_le
        _ = ENNReal.ofReal C_tail * ENNReal.ofReal (Real.Gamma (β / 2))⁻¹ *
            ((∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (s ^ (-β / 2 - 1) * exp (-s) *
                (heatKernel s ⋆ (fun w ↦ |φ w|)) z)) *
              (∫⁻ u in Ioi (0 : ℝ),
                ENNReal.ofReal (u ^ (β / 2 - 1) * exp (-u) * heatKernel u (z - y)))) := by ring
        _ = ENNReal.ofReal C_tail * ENNReal.ofReal (Real.Gamma (β / 2))⁻¹ *
            ∫⁻ s in Ioi (1 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
              ENNReal.ofReal (s ^ (-β / 2 - 1) * u ^ (β / 2 - 1) * exp (-(s + u)) *
                ((heatKernel s ⋆ (fun w ↦ |φ w|)) z * heatKernel u (z - y))) := by
            congr 1
            rw [← lintegral_mul_const' _ _ hG_fin]
            refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
            have hs0 : 0 < s := lt_trans zero_lt_one hs
            have hnn : 0 ≤ (heatKernel s ⋆ (fun w ↦ |φ w|)) z := by
              rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
              exact integral_nonneg fun w ↦ mul_nonneg (heatKernel_pos hs0 _).le (abs_nonneg _)
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [neg_add, exp_add]; ring
    -- Step 2: swap integrals to integrate over `z : E` using `K_u ⋆ (K_s ⋆ |φ|) = K_{s+u} ⋆ |φ|`.
    have hm3 : Measurable (fun p : (E × ℝ) × ℝ ↦
        ENNReal.ofReal (p.1.2 ^ (-β / 2 - 1) * p.2 ^ (β / 2 - 1) * exp (-(p.1.2 + p.2)) *
          ((heatKernel p.1.2 ⋆ (fun w ↦ |φ w|)) p.1.1 * heatKernel p.2 (p.1.1 - y)))) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have h1 : Measurable (fun p : (E × ℝ) × ℝ ↦
          p.1.2 ^ (-β / 2 - 1) * p.2 ^ (β / 2 - 1) * exp (-(p.1.2 + p.2))) :=
        (((measurable_snd.comp measurable_fst).pow_const _).mul (measurable_snd.pow_const _)).mul
          (continuous_exp.measurable.comp
            ((measurable_snd.comp measurable_fst).add measurable_snd).neg)
      have h2 : Measurable (fun p : (E × ℝ) × ℝ ↦
          (heatKernel p.1.2 ⋆ (fun w ↦ |φ w|)) p.1.1 * heatKernel p.2 (p.1.1 - y)) :=
        (hsm_conv.measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))).mul
          (hKmeas.comp (measurable_snd.prodMk
            ((measurable_fst.comp measurable_fst).sub measurable_const)))
      exact h1.mul h2
    have hm_zs : Measurable (fun q : E × ℝ ↦
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (q.2 ^ (-β / 2 - 1) * u ^ (β / 2 - 1) *
          exp (-(q.2 + u)) * ((heatKernel q.2 ⋆ (fun w ↦ |φ w|)) q.1 *
            heatKernel u (q.1 - y)))) := hm3.lintegral_prod_right'
    have hm_zu : ∀ s : ℝ, Measurable (fun p : E × ℝ ↦
        ENNReal.ofReal (s ^ (-β / 2 - 1) * p.2 ^ (β / 2 - 1) * exp (-(s + p.2)) *
          ((heatKernel s ⋆ (fun w ↦ |φ w|)) p.1 * heatKernel p.2 (p.1 - y)))) := fun s ↦
      hm3.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    have hz_eval : ∀ s ∈ Ioi (1 : ℝ), ∀ u ∈ Ioi (0 : ℝ),
        ∫⁻ z : E, ENNReal.ofReal (s ^ (-β / 2 - 1) * u ^ (β / 2 - 1) * exp (-(s + u)) *
          ((heatKernel s ⋆ (fun w ↦ |φ w|)) z * heatKernel u (z - y))) =
        ENNReal.ofReal (s ^ (-β / 2 - 1) * u ^ (β / 2 - 1) * exp (-(s + u)) *
          (heatKernel (s + u) ⋆ (fun w ↦ |φ w|)) y) := fun s hs u hu ↦ by
      have hs0 : 0 < s := lt_trans zero_lt_one hs
      have hu0 : 0 < u := hu
      have hcoeff : 0 ≤ s ^ (-β / 2 - 1) * u ^ (β / 2 - 1) * exp (-(s + u)) := by positivity
      simp_rw [ENNReal.ofReal_mul hcoeff]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hsemi : ∫ z : E, (heatKernel s ⋆ (fun w ↦ |φ w|)) z * heatKernel u (z - y) =
          (heatKernel (s + u) ⋆ (fun w ↦ |φ w|)) y := by
        have h : (heatKernel (u + s) ⋆ (fun w ↦ |φ w|)) y =
            (heatKernel u ⋆ (heatKernel s ⋆ (fun w ↦ |φ w|))) y := by
          rw [← heatKernel_convolution_heatKernel hu0 hs0]
          let lsmulR := ContinuousLinearMap.lsmul ℝ (E := ℝ) ℝ
          exact congrFun (convolution_assoc_of_integrable_of_ae_norm_le
            lsmulR lsmulR lsmulR lsmulR mul_assoc
            (integrable_heatKernel hu0) (integrable_heatKernel hs0)
            hφ.continuous.abs.aestronglyMeasurable
            (.of_forall fun w ↦ by simpa [Real.norm_eq_abs] using hM₁ w)) y
        rw [add_comm u s] at h
        rw [h, convolution_def]
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        rw [← integral_sub_left_eq_self
          (fun z : E ↦ heatKernel u z * (heatKernel s ⋆ (fun w ↦ |φ w|)) (y - z)) volume y]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        rw [sub_sub_cancel, show y - z = -(z - y) by abel, heatKernel_neg, mul_comm]
      have hi_z : Integrable (fun z : E ↦
          (heatKernel s ⋆ (fun w ↦ |φ w|)) z * heatKernel u (z - y)) volume := by
        refine (((integrable_heatKernel hu0).comp_sub_right y).const_mul M₁).mono'
          (((hsm_conv.comp_measurable
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
            (((contDiff_heatKernel (k := 0) u).continuous.comp
              (continuous_id.sub continuous_const)).aestronglyMeasurable))
          (.of_forall fun z ↦ ?_)
        have hnn : 0 ≤ (heatKernel s ⋆ (fun w ↦ |φ w|)) z := by
          rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
          exact integral_nonneg fun w ↦ mul_nonneg (heatKernel_pos hs0 _).le (abs_nonneg _)
        rw [Real.norm_of_nonneg (mul_nonneg hnn (heatKernel_pos hu0 _).le)]
        have hKbd : (heatKernel s ⋆ (fun w ↦ |φ w|)) z ≤ M₁ := by
          have hb := norm_heatKernel_convolution_le (g := fun w ↦ |φ w|) hs0
            (.of_forall fun w ↦ by simpa [Real.norm_eq_abs] using hM₁ w) z
          rw [Real.norm_eq_abs] at hb
          exact (le_abs_self _).trans hb
        exact mul_le_mul_of_nonneg_right hKbd (heatKernel_pos hu0 _).le
      rw [← ofReal_integral_eq_lintegral_ofReal hi_z (.of_forall fun z ↦ by
        have hnn : 0 ≤ (heatKernel s ⋆ (fun w ↦ |φ w|)) z := by
          rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
          exact integral_nonneg fun w ↦ mul_nonneg (heatKernel_pos hs0 _).le (abs_nonneg _)
        exact mul_nonneg hnn (heatKernel_pos hu0 _).le), hsemi]
    -- Step 3: change variables `w = s + u` (`w > 1`, `s ∈ (1, w)`) and apply exact antiderivative.
    have hshift : ∫⁻ s in Ioi (1 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ (-β / 2 - 1) * u ^ (β / 2 - 1) * exp (-(s + u)) *
            (heatKernel (s + u) ⋆ (fun w ↦ |φ w|)) y) ≤
        ENNReal.ofReal (2 / β) * ∫⁻ w in Ioi (0 : ℝ),
          ENNReal.ofReal (w ^ (β / 2 - 1) * exp (-w) *
            (heatKernel w ⋆ (fun v ↦ |φ v|)) y) := by
      let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
        if p.1 < p.2 then
          ENNReal.ofReal (p.1 ^ (-β / 2 - 1) * (p.2 - p.1) ^ (β / 2 - 1) * exp (-p.2) *
            (heatKernel p.2 ⋆ (fun v ↦ |φ v|)) y)
        else 0
      have hF : Measurable F := by
        refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
        refine ENNReal.measurable_ofReal.comp ?_
        exact (((measurable_fst.pow_const _).mul
          ((measurable_snd.sub measurable_fst).pow_const _)).mul
          (continuous_exp.measurable.comp measurable_snd.neg)).mul
          (hsm_conv.measurable.comp (measurable_snd.prodMk measurable_const))
      have h1 : ∀ s ∈ Ioi (1 : ℝ),
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-β / 2 - 1) * u ^ (β / 2 - 1) *
            exp (-(s + u)) * (heatKernel (s + u) ⋆ (fun v ↦ |φ v|)) y) =
          ∫⁻ w in Ioi (1 : ℝ), F (s, w) := fun s hs ↦ by
        have hs1 : 1 < s := hs
        have hsub : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-β / 2 - 1) * u ^ (β / 2 - 1) *
              exp (-(s + u)) * (heatKernel (s + u) ⋆ (fun v ↦ |φ v|)) y) =
            ∫⁻ w in Ioi s, ENNReal.ofReal (s ^ (-β / 2 - 1) * (w - s) ^ (β / 2 - 1) *
              exp (-w) * (heatKernel w ⋆ (fun v ↦ |φ v|)) y) := by
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
          conv_rhs => rw [← lintegral_add_right_eq_self _ s]
          refine lintegral_congr fun u ↦ ?_
          by_cases hu : 0 < u
          · have hus : s < u + s := by linarith
            rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu),
              Set.indicator_of_mem (Set.mem_Ioi.mpr hus), add_sub_cancel_right, add_comm u s]
          · have hus : ¬ s < u + s := by linarith
            simp [hu, hus]
        rw [hsub, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun w ↦ ?_
        by_cases hsw : s < w
        · have hw1 : 1 < w := lt_trans hs1 hsw
          simp [F, hsw, hw1]
        · simp [F, hsw, Set.indicator_apply]
      rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_lintegral_swap hF.aemeasurable]
      have hinner_w : ∀ w ∈ Ioi (1 : ℝ),
          ∫⁻ s in Ioi (1 : ℝ), F (s, w) ≤
          ENNReal.ofReal (2 / β) *
            ENNReal.ofReal (w ^ (β / 2 - 1) * exp (-w) *
              (heatKernel w ⋆ (fun v ↦ |φ v|)) y) := fun w hw ↦ by
        have hw1 : 1 < w := hw
        have hw0 : 0 < w := lt_trans zero_lt_one hw1
        have hIoo : ∫⁻ s in Ioi (1 : ℝ), F (s, w) =
            ∫⁻ s in Ioo (1 : ℝ) w,
              ENNReal.ofReal (s ^ (-β / 2 - 1) * (w - s) ^ (β / 2 - 1) * exp (-w) *
                (heatKernel w ⋆ (fun v ↦ |φ v|)) y) := by
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun s ↦ ?_
          by_cases hsw : 1 < s ∧ s < w
          · simp [F, hsw.1, hsw.2]
          · by_cases hs1 : 1 < s
            · have hnot : ¬ s < w := fun h ↦ hsw ⟨hs1, h⟩
              simp [F, hs1, hnot]
            · simp [hs1]
        rw [hIoo]
        have hnn_conv : 0 ≤ (heatKernel w ⋆ (fun v ↦ |φ v|)) y := by
          rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
          exact integral_nonneg fun v ↦ mul_nonneg (heatKernel_pos hw0 _).le (abs_nonneg _)
        have hcw : 0 ≤ exp (-w) * (heatKernel w ⋆ (fun v ↦ |φ v|)) y := by positivity
        have hfac : ∀ s ∈ Ioo (1 : ℝ) w,
            ENNReal.ofReal (s ^ (-β / 2 - 1) * (w - s) ^ (β / 2 - 1) * exp (-w) *
              (heatKernel w ⋆ (fun v ↦ |φ v|)) y) =
            ENNReal.ofReal (exp (-w) * (heatKernel w ⋆ (fun v ↦ |φ v|)) y) *
              ENNReal.ofReal (s ^ (-β / 2 - 1) * (w - s) ^ (β / 2 - 1)) := fun s _ ↦ by
          rw [← ENNReal.ofReal_mul hcw]; congr 1; ring
        rw [setLIntegral_congr_fun measurableSet_Ioo hfac,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hi_s : IntegrableOn (fun s : ℝ ↦ s ^ (-β / 2 - 1) * (w - s) ^ (β / 2 - 1))
            (Ioo 1 w) volume := by
          have h1' : IntervalIntegrable (fun u : ℝ ↦ u ^ (β / 2 - 1)) volume 0 (w - 1) :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          have h2' : IntervalIntegrable (fun s : ℝ ↦ (w - s) ^ (β / 2 - 1)) volume 1 w := by
            simpa only [sub_zero, sub_sub_cancel] using (h1'.comp_sub_left w).symm
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hw1.le] at h2'
          have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (-β / 2 - 1) * (w - s) ^ (β / 2 - 1))
              (Ioo 1 w) :=
            ((continuousOn_id (s := Ioo 1 w)).rpow_const fun s hs ↦
              Or.inl (ne_of_gt (lt_trans zero_lt_one hs.1))).mul
            (((continuousOn_const.sub continuousOn_id : ContinuousOn _ (Ioo 1 w))).rpow_const
              fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne')
          refine h2'.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
            ((ae_restrict_mem measurableSet_Ioo).mono fun s ⟨hs1, hsw⟩ ↦ ?_)
          have hs0 : 0 < s := lt_trans zero_lt_one hs1
          have hws : 0 < w - s := sub_pos.mpr hsw
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_left (by positivity)
            (rpow_le_one_of_one_le_of_nonpos hs1.le (by linarith))
        have hneg : (-β / 2 - 1 : ℝ) = -(β / 2) - 1 := by ring
        rw [← ofReal_integral_eq_lintegral_ofReal hi_s ((ae_restrict_mem measurableSet_Ioo).mono
          fun s ⟨hs1, hsw⟩ ↦ by
            have hs0 : 0 < s := lt_trans zero_lt_one hs1
            have hws : 0 < w - s := sub_pos.mpr hsw; positivity)]
        simp_rw [hneg]
        rw [integral_Ioo_rpow_neg_sub_one_mul_sub_rpow (half_pos hβ₀) hw1,
          ← ENNReal.ofReal_mul hcw, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hw1_le : (w - 1) ^ (β / 2) ≤ w ^ (β / 2) :=
          rpow_le_rpow (sub_nonneg.mpr hw1.le) (by linarith) (half_pos hβ₀).le
        have hpow_w : w⁻¹ * w ^ (β / 2) = w ^ (β / 2 - 1) := by
          rw [← rpow_neg_one w, ← rpow_add hw0]; congr 1; ring
        have hratio : 1 / (β / 2 * w) * (w - 1) ^ (β / 2) ≤ (2 / β) * w ^ (β / 2 - 1) := by
          calc 1 / (β / 2 * w) * (w - 1) ^ (β / 2)
              = (2 / β) * (w⁻¹ * (w - 1) ^ (β / 2)) := by field_simp [hβ₀.ne', hw0.ne']
            _ ≤ (2 / β) * (w⁻¹ * w ^ (β / 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw1_le (inv_nonneg.mpr hw0.le))
                  (by positivity)
            _ = (2 / β) * w ^ (β / 2 - 1) := by rw [hpow_w]
        calc exp (-w) * (heatKernel w ⋆ (fun v ↦ |φ v|)) y * (1 / (β / 2 * w) * (w - 1) ^ (β / 2))
            ≤ exp (-w) * (heatKernel w ⋆ (fun v ↦ |φ v|)) y * ((2 / β) * w ^ (β / 2 - 1)) :=
              mul_le_mul_of_nonneg_left hratio hcw
          _ = 2 / β * (w ^ (β / 2 - 1) * exp (-w) * (heatKernel w ⋆ (fun v ↦ |φ v|)) y) := by
              ring
      calc ∫⁻ w in Ioi (1 : ℝ), ∫⁻ s in Ioi (1 : ℝ), F (s, w)
          ≤ ∫⁻ w in Ioi (1 : ℝ), ENNReal.ofReal (2 / β) *
              ENNReal.ofReal (w ^ (β / 2 - 1) * exp (-w) *
                (heatKernel w ⋆ (fun v ↦ |φ v|)) y) :=
            setLIntegral_mono' measurableSet_Ioi hinner_w
        _ = ENNReal.ofReal (2 / β) * ∫⁻ w in Ioi (1 : ℝ),
              ENNReal.ofReal (w ^ (β / 2 - 1) * exp (-w) *
                (heatKernel w ⋆ (fun v ↦ |φ v|)) y) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (2 / β) * ∫⁻ w in Ioi (0 : ℝ),
              ENNReal.ofReal (w ^ (β / 2 - 1) * exp (-w) *
                (heatKernel w ⋆ (fun v ↦ |φ v|)) y) :=
            mul_le_mul_of_nonneg_left (lintegral_mono_set (Ioi_subset_Ioi zero_le_one)) zero_le
    -- Step 4: identify the final integral with `besselPotentialOp β |φ| y ≤ M₁ ∫_{ball x 1} G_β`.
    have hpot_le : ENNReal.ofReal (Real.Gamma (β / 2))⁻¹ *
        ∫⁻ w in Ioi (0 : ℝ),
          ENNReal.ofReal (w ^ (β / 2 - 1) * exp (-w) * (heatKernel w ⋆ (fun v ↦ |φ v|)) y) ≤
        ENNReal.ofReal (M₁ * ∫ z in ball x 1, besselKernel β (z - y)) := by
      have hi_w : IntegrableOn (fun w : ℝ ↦
          w ^ (β / 2 - 1) * exp (-w) * (heatKernel w ⋆ (fun v ↦ |φ v|)) y) (Ioi 0) volume := by
        have hdom : IntegrableOn (fun w : ℝ ↦ M₁ * (w ^ (β / 2 - 1) * exp (-w))) (Ioi 0) volume :=
          ((Real.GammaIntegral_convergent (half_pos hβ₀)).congr_fun
            (fun w _ ↦ mul_comm _ _) measurableSet_Ioi).const_mul M₁
        have hm : Measurable (fun w : ℝ ↦
            w ^ (β / 2 - 1) * exp (-w) * (heatKernel w ⋆ (fun v ↦ |φ v|)) y) :=
          ((measurable_id.pow_const _).mul (continuous_exp.measurable.comp measurable_neg)).mul
            (hsm_conv.measurable.comp (measurable_id.prodMk measurable_const))
        refine hdom.mono' hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono
          fun w hw ↦ ?_)
        have hw0 : 0 < w := hw
        have hnn : 0 ≤ (heatKernel w ⋆ (fun v ↦ |φ v|)) y := by
          rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
          exact integral_nonneg fun v ↦ mul_nonneg (heatKernel_pos hw0 _).le (abs_nonneg _)
        rw [Real.norm_of_nonneg (by positivity)]
        have hKbd : (heatKernel w ⋆ (fun v ↦ |φ v|)) y ≤ M₁ := by
          have hb := norm_heatKernel_convolution_le (g := fun v ↦ |φ v|) hw0
            (.of_forall fun v ↦ by simpa [Real.norm_eq_abs] using hM₁ v) y
          rw [Real.norm_eq_abs] at hb
          exact (le_abs_self _).trans hb
        calc w ^ (β / 2 - 1) * exp (-w) * (heatKernel w ⋆ (fun v ↦ |φ v|)) y
            ≤ w ^ (β / 2 - 1) * exp (-w) * M₁ := mul_le_mul_of_nonneg_left hKbd (by positivity)
          _ = M₁ * (w ^ (β / 2 - 1) * exp (-w)) := by ring
      rw [← ofReal_integral_eq_lintegral_ofReal hi_w ((ae_restrict_mem measurableSet_Ioi).mono
        fun w hw ↦ by
          have hw0 : 0 < w := hw
          have hnn : 0 ≤ (heatKernel w ⋆ (fun v ↦ |φ v|)) y := by
            rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
            exact integral_nonneg fun v ↦ mul_nonneg (heatKernel_pos hw0 _).le (abs_nonneg _)
          positivity),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hγ.le),
        ← besselPotentialOp_eq_subordination hβ₀ hφ.continuous.abs.aestronglyMeasurable
          (fun v ↦ by simpa using hM₁ v) y]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [besselPotentialOp_def]
      have hball_sub : closedBall x (1 / 2) ⊆ ball x 1 := closedBall_subset_ball (by norm_num)
      have heq_b : ∫ z : E, besselKernel β (y - z) * |φ z| =
          ∫ z in ball x 1, besselKernel β (z - y) * |φ z| := by
        rw [← integral_indicator measurableSet_ball]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        by_cases hz : z ∈ ball x 1
        · rw [Set.indicator_of_mem hz, show y - z = -(z - y) by abel, besselKernel_neg]
        · have hφ0 : φ z = 0 := by
            by_contra hne
            exact hz (hball_sub (hsupp (subset_tsupport φ hne)))
          rw [Set.indicator_of_notMem hz, hφ0, abs_zero, mul_zero]
      rw [heq_b, ← integral_const_mul]
      refine setIntegral_mono_on ?_
        ((((integrable_besselKernel hβ₀).comp_sub_right y).const_mul M₁).integrableOn)
        measurableSet_ball fun z _ ↦ ?_
      · refine (((integrable_besselKernel hβ₀).comp_sub_right y).const_mul M₁).integrableOn.mono'
          (((integrable_besselKernel hβ₀).aestronglyMeasurable.comp_quasiMeasurePreserving
            (measurePreserving_sub_right volume y).quasiMeasurePreserving).mul
            hφ.continuous.abs.aestronglyMeasurable).restrict
          (.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (besselKernel_nonneg hβ₀ _) (abs_nonneg _)),
          mul_comm M₁]
        exact mul_le_mul_of_nonneg_left (hM₁ z) (besselKernel_nonneg hβ₀ _)
      · rw [mul_comm M₁]
        exact mul_le_mul_of_nonneg_left (hM₁ z) (besselKernel_nonneg hβ₀ _)
    -- Combine Steps 1–4:
    have htot_en : ∫⁻ z in (ball x 1)ᶜ,
        ENNReal.ofReal (|besselInvTest β φ z| * besselKernel β (z - y)) ≤
        ENNReal.ofReal (C_tail * (2 / β) * M₁ * ∫ z in ball x 1, besselKernel β (z - y)) := by
      calc ∫⁻ z in (ball x 1)ᶜ,
              ENNReal.ofReal (|besselInvTest β φ z| * besselKernel β (z - y))
          ≤ ∫⁻ z in (ball x 1)ᶜ, ENNReal.ofReal (C_tail * (Real.Gamma (β / 2))⁻¹) *
              ∫⁻ s in Ioi (1 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
                ENNReal.ofReal (s ^ (-β / 2 - 1) * u ^ (β / 2 - 1) * exp (-(s + u)) *
                  ((heatKernel s ⋆ (fun w ↦ |φ w|)) z * heatKernel u (z - y))) :=
            lintegral_mono_ae hpt_en
        _ = ENNReal.ofReal (C_tail * (Real.Gamma (β / 2))⁻¹) *
              ∫⁻ z in (ball x 1)ᶜ, ∫⁻ s in Ioi (1 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
                ENNReal.ofReal (s ^ (-β / 2 - 1) * u ^ (β / 2 - 1) * exp (-(s + u)) *
                  ((heatKernel s ⋆ (fun w ↦ |φ w|)) z * heatKernel u (z - y))) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (C_tail * (Real.Gamma (β / 2))⁻¹) *
              ∫⁻ z : E, ∫⁻ s in Ioi (1 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
                ENNReal.ofReal (s ^ (-β / 2 - 1) * u ^ (β / 2 - 1) * exp (-(s + u)) *
                  ((heatKernel s ⋆ (fun w ↦ |φ w|)) z * heatKernel u (z - y))) :=
            mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
        _ = ENNReal.ofReal (C_tail * (Real.Gamma (β / 2))⁻¹) *
              ∫⁻ s in Ioi (1 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
                ENNReal.ofReal (s ^ (-β / 2 - 1) * u ^ (β / 2 - 1) * exp (-(s + u)) *
                  (heatKernel (s + u) ⋆ (fun w ↦ |φ w|)) y) := by
            congr 1
            rw [lintegral_lintegral_swap hm_zs.aemeasurable]
            refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
            rw [lintegral_lintegral_swap (hm_zu s).aemeasurable]
            exact setLIntegral_congr_fun measurableSet_Ioi (hz_eval s hs)
        _ ≤ ENNReal.ofReal (C_tail * (Real.Gamma (β / 2))⁻¹) *
              (ENNReal.ofReal (2 / β) * ∫⁻ w in Ioi (0 : ℝ),
                ENNReal.ofReal (w ^ (β / 2 - 1) * exp (-w) *
                  (heatKernel w ⋆ (fun v ↦ |φ v|)) y)) :=
            mul_le_mul_of_nonneg_left hshift zero_le
        _ = ENNReal.ofReal (C_tail * (2 / β)) *
              (ENNReal.ofReal (Real.Gamma (β / 2))⁻¹ * ∫⁻ w in Ioi (0 : ℝ),
                ENNReal.ofReal (w ^ (β / 2 - 1) * exp (-w) *
                  (heatKernel w ⋆ (fun v ↦ |φ v|)) y)) := by
            rw [ENNReal.ofReal_mul hC_tail0, ENNReal.ofReal_mul hC_tail0]; ring
        _ ≤ ENNReal.ofReal (C_tail * (2 / β)) *
              ENNReal.ofReal (M₁ * ∫ z in ball x 1, besselKernel β (z - y)) :=
            mul_le_mul_of_nonneg_left hpot_le zero_le
        _ = ENNReal.ofReal (C_tail * (2 / β) * M₁ * ∫ z in ball x 1, besselKernel β (z - y)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_tot.integrableOn (.of_forall fun z ↦
      mul_nonneg (abs_nonneg _) (besselKernel_nonneg hβ₀ _))] at htot_en
    have hnn_rhs : 0 ≤ C_tail * (2 / β) * M₁ * ∫ z in ball x 1, besselKernel β (z - y) :=
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball fun _ _ ↦
        besselKernel_nonneg hβ₀ _)
    exact (ENNReal.ofReal_le_ofReal_iff hnn_rhs).mp htot_en
  rw [hsplit]
  calc (∫ z in ball x 1, |besselInvTest β φ z| * besselKernel β (z - y)) +
        ∫ z in (ball x 1)ᶜ, |besselInvTest β φ z| * besselKernel β (z - y)
      ≤ (M₁ + M₂) * (∫ z in ball x 1, besselKernel β (z - y)) +
        C_tail * (2 / β) * M₁ * ∫ z in ball x 1, besselKernel β (z - y) :=
        add_le_add hball_le hcompl_le
    _ = C * ∫ z in ball x 1, besselKernel β (z - y) := by simp only [C]; ring

end BesselInvTail

end KrylovBessel

end ProbabilityTheory
