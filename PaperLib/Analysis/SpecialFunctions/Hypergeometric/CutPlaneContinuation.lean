module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Cut-Plane Analytic Continuation of Gauss's Hypergeometric Function `₂F₁`

This module constructs the canonical analytic continuation of Gauss's ordinary hypergeometric
function `₂F₁(a, b; c; z)` from the open unit disk `‖z‖ < 1` to the slit complex plane
`{z : ℂ | 1 - z ∈ Complex.slitPlane}` (`ℂ \ [1, ∞)`) via Euler's Beta integral, together with its
real-variable specialization on `(-∞, 1)`:

1. **Complex cut-plane Euler continuation (`Complex.eulerHypergeometric`)**:
   definition via `Γ(c) / (Γ(b) * Γ(c - b)) * ∫ t in Ioo 0 1, t^(b - 1) * (1 - t)^(c - b - 1) *
   (1 - t * z)^(-a)`, origin evaluation `Complex.eulerHypergeometric_zero`, coincidence with
   `ordinaryHypergeometric` on `Metric.ball 0 1`
   (`Complex.eulerHypergeometric_eq_ordinaryHypergeometric`),
   complex differentiability on `{z : ℂ | 1 - z ∈ Complex.slitPlane}`
   (`Complex.differentiableOn_eulerHypergeometric`), upper-parameter symmetry on the cut plane
   (`Complex.eulerHypergeometric_symm`), and identity-theorem uniqueness
   (`Complex.eq_eulerHypergeometric_of_analyticOnNhd`).
2. **Real cut-plane hypergeometric function (`Real.hypergeometric2F1`)**:
   real-valued continuation on `(-∞, 1)`, coincidence with `ordinaryHypergeometric` on `|x| < 1`
   (`Real.hypergeometric2F1_eq_ordinaryHypergeometric`), real Euler Beta integral
   (`Real.hypergeometric2F1_eq_euler_integral`), upper-parameter symmetry
   (`Real.hypergeometric2F1_symm`), left boundary limit at `1⁻`
   (`Real.tendsto_hypergeometric2F1_one_left`), and nontrivial evaluation and boundary sharpness
   witnesses (`x = -1`).

## Main declarations

* `Complex.eulerHypergeometric`, `Complex.eulerHypergeometric_def`,
  `Complex.eulerHypergeometric_zero`, `Complex.eulerHypergeometric_eq_ordinaryHypergeometric`,
  `Complex.differentiableOn_eulerHypergeometric`, `Complex.eulerHypergeometric_symm`,
  `Complex.eq_eulerHypergeometric_of_analyticOnNhd`.
* `Real.hypergeometric2F1`, `Real.hypergeometric2F1_def`,
  `Real.hypergeometric2F1_eq_ordinaryHypergeometric`,
  `Real.hypergeometric2F1_eq_euler_integral`, `Real.hypergeometric2F1_symm`,
  `Real.tendsto_hypergeometric2F1_one_left`,
  `Real.hypergeometric2F1_one_one_two_neg_one`,
  `Real.tendsto_hypergeometric2F1_one_one_three_one_left`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

namespace Complex

section Helpers

private lemma one_sub_ofReal_mul_mem_slitPlane {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) : 1 - (t : ℂ) * z ∈ slitPlane := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hsplit : 1 - (t : ℂ) * z = ((1 - t : ℝ) : ℂ) + (t : ℂ) * (1 - z) := by push_cast; ring
  rw [mem_slitPlane_iff] at hz
  rw [hsplit, mem_slitPlane_iff]
  rcases hz with hre | him
  · left
    simp only [add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero]
    nlinarith
  · right
    simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add]
    exact mul_ne_zero ht0.ne' him

private lemma one_sub_ofReal_mul_mem_slitPlane_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {z : ℂ} (hz : 1 - z ∈ slitPlane) : 1 - (t : ℂ) * z ∈ slitPlane := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp [mem_slitPlane_iff]
  · rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · simpa using hz
    · exact one_sub_ofReal_mul_mem_slitPlane ht0' ht1' hz

private lemma hasDerivAt_eulerKernel (a : ℂ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    HasDerivAt (fun w : ℂ ↦ (1 - (t : ℂ) * w) ^ (-a))
      ((t : ℂ) * a * (1 - (t : ℂ) * z) ^ (-a - 1)) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - (t : ℂ) * w) (-(t : ℂ)) z := by
    simpa using ((hasDerivAt_id z).const_mul (t : ℂ)).const_sub (1 : ℂ)
  have hslit := one_sub_ofReal_mul_mem_slitPlane ht0 ht1 hz
  refine (hlin.cpow_const hslit).congr_deriv ?_
  ring

private lemma isOpen_slitCut : IsOpen {z : ℂ | 1 - z ∈ slitPlane} :=
  isOpen_slitPlane.preimage (continuous_const.sub continuous_id)

private lemma isPreconnected_slitCut : IsPreconnected {z : ℂ | 1 - z ∈ slitPlane} := by
  intro U V hU hV hsub ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
  have h0 : (0 : ℂ) ∈ {z : ℂ | 1 - z ∈ slitPlane} := by simp [mem_slitPlane_iff]
  have hseg : ∀ z ∈ {w : ℂ | 1 - w ∈ slitPlane},
      IsPreconnected ((fun t : ℝ ↦ (t : ℂ) * z) '' Icc (0 : ℝ) 1) := fun z _ ↦
    isPreconnected_Icc.image _ (continuous_ofReal.mul continuous_const).continuousOn
  have hseg_sub : ∀ z ∈ {w : ℂ | 1 - w ∈ slitPlane},
      ((fun t : ℝ ↦ (t : ℂ) * z) '' Icc (0 : ℝ) 1) ⊆ {w : ℂ | 1 - w ∈ slitPlane} := by
    rintro z hz _ ⟨t, ht, rfl⟩
    exact one_sub_ofReal_mul_mem_slitPlane_of_mem_Icc ht.1 ht.2 hz
  rcases hsub h0 with h0U | h0V
  · obtain ⟨w, hw_seg, hwU, hwV⟩ := hseg y hy U V hU hV ((hseg_sub y hy).trans hsub)
      ⟨0, ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩, h0U⟩
      ⟨y, ⟨1, right_mem_Icc.mpr zero_le_one, by simp⟩, hyV⟩
    exact ⟨w, hseg_sub y hy hw_seg, hwU, hwV⟩
  · obtain ⟨w, hw_seg, hwU, hwV⟩ := hseg x hx U V hU hV ((hseg_sub x hx).trans hsub)
      ⟨x, ⟨1, right_mem_Icc.mpr zero_le_one, by simp⟩, hxU⟩
      ⟨0, ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩, h0V⟩
    exact ⟨w, hseg_sub x hx hw_seg, hwU, hwV⟩

private lemma exists_closedBall_bounds_eulerKernel (a : ℂ) {z₀ : ℂ}
    (hz₀ : 1 - z₀ ∈ slitPlane) :
    ∃ r > 0, Metric.closedBall z₀ r ⊆ {z : ℂ | 1 - z ∈ slitPlane} ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall z₀ r, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(t : ℂ) * a * (1 - (t : ℂ) * z) ^ (-a - 1)‖ ≤ M := by
  obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_slitCut z₀ hz₀
  set r' := r / 2
  have hr'0 : 0 < r' := half_pos hr0
  have hr'_sub : Metric.closedBall z₀ r' ⊆ {z : ℂ | 1 - z ∈ slitPlane} :=
    (Metric.closedBall_subset_ball (half_lt_self hr0)).trans hr_sub
  let K : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z₀ r'
  have hK_cpct : IsCompact K := isCompact_Icc.prod (isCompact_closedBall z₀ r')
  have hK_ne : K.Nonempty := ⟨(0, z₀), left_mem_Icc.mpr zero_le_one,
    Metric.mem_closedBall_self hr'0.le⟩
  let g : ℝ × ℂ → ℝ := fun p ↦ ‖(p.1 : ℂ) * a * (1 - (p.1 : ℂ) * p.2) ^ (-a - 1)‖
  have hg_cont : ContinuousOn g K := by
    refine ContinuousOn.norm (ContinuousOn.mul ?_ ?_)
    · exact ((continuous_ofReal.comp continuous_fst).mul continuous_const).continuousOn
    · refine ContinuousOn.cpow ?_ continuousOn_const ?_
      · exact (continuous_const.sub
          ((continuous_ofReal.comp continuous_fst).mul continuous_snd)).continuousOn
      · intro p hp
        exact one_sub_ofReal_mul_mem_slitPlane_of_mem_Icc hp.1.1 hp.1.2 (hr'_sub hp.2)
  obtain ⟨p₀, _, hp₀⟩ := hK_cpct.exists_isMaxOn hK_ne hg_cont
  refine ⟨r', hr'0, hr'_sub, g p₀, norm_nonneg _, fun z hz t ht ↦ ?_⟩
  exact hp₀ (Set.mk_mem_prod ht hz)

private lemma integrableOn_betaWeight_Ioo {b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re) :
    IntegrableOn (fun t : ℝ ↦ ‖(t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1)‖)
      (Ioo (0 : ℝ) 1) volume := by
  have hint := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hb hcb
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hint
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1,
    norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2)]
  simp

private lemma differentiableOn_eulerIntegral {a b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ t in Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a))
      {z : ℂ | 1 - z ∈ slitPlane} := by
  intro z₀ hz₀
  obtain ⟨r, hr0, hr_sub, M, hM0, hM⟩ := exists_closedBall_bounds_eulerKernel a hz₀
  let F : ℂ → ℝ → ℂ := fun z t ↦
    (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a)
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) *
      ((t : ℂ) * a * (1 - (t : ℂ) * z) ^ (-a - 1))
  let bound : ℝ → ℝ := fun t ↦
    ‖(t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1)‖ * M
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    filter_upwards [Metric.closedBall_mem_nhds z₀ hr0] with z hz
    have hcont : ContinuousOn (F z) (Ioo (0 : ℝ) 1) := by
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.mul ?_ ?_
        · refine ContinuousOn.cpow continuous_ofReal.continuousOn continuousOn_const ?_
          intro t ht; exact ofReal_mem_slitPlane.mpr ht.1
        · refine ContinuousOn.cpow
            (continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
            continuousOn_const ?_
          intro t ht; exact ofReal_mem_slitPlane.mpr (sub_pos.mpr ht.2)
      · refine ContinuousOn.cpow
          (continuousOn_const.sub (continuous_ofReal.continuousOn.mul continuousOn_const))
          continuousOn_const ?_
        intro t ht
        exact one_sub_ofReal_mul_mem_slitPlane ht.1 ht.2 (hr_sub hz)
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hF_int : Integrable (F z₀) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hM1 : Integrable (fun t : ℝ ↦
        ‖(t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1)‖ *
          ‖(1 - (t : ℂ) * z₀) ^ (-a)‖) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      let K0 : Set ℝ := Icc (0 : ℝ) 1
      let g0 : ℝ → ℝ := fun t ↦ ‖(1 - (t : ℂ) * z₀) ^ (-a)‖
      have hg0_cont : ContinuousOn g0 K0 := by
        refine ContinuousOn.norm (ContinuousOn.cpow ?_ continuousOn_const ?_)
        · exact (continuousOn_const.sub
            (continuous_ofReal.continuousOn.mul continuousOn_const))
        · intro t ht
          exact one_sub_ofReal_mul_mem_slitPlane_of_mem_Icc ht.1 ht.2 hz₀
      obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ hg0_cont
      refine ((integrableOn_betaWeight_Ioo hb hcb).mul_const (g0 t₀)).mono'
        (((integrableOn_betaWeight_Ioo hb hcb).aestronglyMeasurable).mul
          ((hg0_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (ht₀ (Ioo_subset_Icc_self ht)) (norm_nonneg _)
    refine Integrable.mono' hM1 (hF_meas.self_of_nhds) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
      dsimp only [F]; rw [norm_mul]
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hcont : ContinuousOn (F' z₀) (Ioo (0 : ℝ) 1) := by
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.mul ?_ ?_
        · refine ContinuousOn.cpow continuous_ofReal.continuousOn continuousOn_const ?_
          intro t ht; exact ofReal_mem_slitPlane.mpr ht.1
        · refine ContinuousOn.cpow
            (continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
            continuousOn_const ?_
          intro t ht; exact ofReal_mem_slitPlane.mpr (sub_pos.mpr ht.2)
      · refine ContinuousOn.mul
          (continuous_ofReal.continuousOn.mul continuousOn_const)
          (ContinuousOn.cpow
            (continuousOn_const.sub (continuous_ofReal.continuousOn.mul continuousOn_const))
            continuousOn_const ?_)
        intro t ht
        exact one_sub_ofReal_mul_mem_slitPlane ht.1 ht.2 hz₀
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∀ z ∈ Metric.ball z₀ r, ‖F' z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z hz
    dsimp only [F', bound]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (hM z (Metric.ball_subset_closedBall hz) t (Ioo_subset_Icc_self ht)) (norm_nonneg _)
  have bound_integrable : Integrable bound (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (integrableOn_betaWeight_Ioo hb hcb).mul_const M
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∀ z ∈ Metric.ball z₀ r, HasDerivAt (fun w ↦ F w t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z hz
    dsimp only [F, F']
    exact (hasDerivAt_eulerKernel a ht.1 ht.2
      (hr_sub (Metric.ball_subset_closedBall hz))).const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr0)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2.differentiableAt
    |>.differentiableWithinAt

end Helpers

/-! ### 1. Complex Cut-Plane Euler Analytic Continuation -/

section ComplexCutPlane

/-- Euler Beta integral analytic continuation of Gauss's ordinary hypergeometric function
`₂F₁(a, b; c; z)` on the cut complex plane `{z : ℂ | 1 - z ∈ Complex.slitPlane}` (`ℂ \ [1, ∞)`):
`Γ(c) / (Γ(b) * Γ(c - b)) *`
`∫ t in Ioo 0 1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - t * z) ^ (-a)`. -/
def eulerHypergeometric (a b c z : ℂ) : ℂ :=
  Gamma c / (Gamma b * Gamma (c - b)) *
    ∫ t in Ioo (0 : ℝ) 1,
      (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a)

/-- Definitional unfolding of `Complex.eulerHypergeometric`. -/
theorem eulerHypergeometric_def (a b c z : ℂ) :
    eulerHypergeometric a b c z =
      Gamma c / (Gamma b * Gamma (c - b)) *
        ∫ t in Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a) :=
  rfl

/-- Coincidence with the power series `ordinaryHypergeometric a b c z` on the open unit disk
`‖z‖ < 1` when `0 < b.re` and `0 < (c - b).re`. -/
theorem eulerHypergeometric_eq_ordinaryHypergeometric {a b c z : ℂ} (hz : ‖z‖ < 1)
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) :
    eulerHypergeometric a b c z = ordinaryHypergeometric a b c z :=
  (ordinaryHypergeometric_eq_gamma_mul_betaIntegral hz hb hcb).symm

/-- Origin evaluation `Complex.eulerHypergeometric a b c 0 = 1` when `0 < b.re` and
`0 < (c - b).re`. -/
theorem eulerHypergeometric_zero (a : ℂ) {b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re) :
    eulerHypergeometric a b c 0 = 1 := by
  rw [eulerHypergeometric_eq_ordinaryHypergeometric (by simp) hb hcb,
    ordinaryHypergeometric_zero]

/-- **Holomorphy on the cut plane**: when `0 < b.re` and `0 < (c - b).re`,
`Complex.eulerHypergeometric a b c` is complex-differentiable throughout
`{z : ℂ | 1 - z ∈ Complex.slitPlane}` (`ℂ \ [1, ∞)`). -/
theorem differentiableOn_eulerHypergeometric (a : ℂ) {b c : ℂ} (hb : 0 < b.re)
    (hcb : 0 < (c - b).re) :
    DifferentiableOn ℂ (eulerHypergeometric a b c) {z : ℂ | 1 - z ∈ slitPlane} :=
  (differentiableOn_eulerIntegral hb hcb).const_mul _

/-- **Identity-theorem uniqueness on connected cut-plane domains**: if `U` is a connected open
subset of `{z : ℂ | 1 - z ∈ Complex.slitPlane}` containing `0`, and `F : ℂ → ℂ` is analytic on
`U` and coincides with `ordinaryHypergeometric a b c` near `0`, then `F` agrees with
`Complex.eulerHypergeometric a b c` throughout `U`. -/
theorem eq_eulerHypergeometric_of_analyticOnNhd {a b c : ℂ} (hb : 0 < b.re)
    (hcb : 0 < (c - b).re) {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (hU_sub : U ⊆ {z : ℂ | 1 - z ∈ slitPlane}) (h0 : (0 : ℂ) ∈ U) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F U) (hF0 : F =ᶠ[𝓝 0] ordinaryHypergeometric a b c) :
    EqOn F (eulerHypergeometric a b c) U := by
  have hE_ana : AnalyticOnNhd ℂ (eulerHypergeometric a b c) U :=
    ((differentiableOn_eulerHypergeometric a hb hcb).mono hU_sub).analyticOnNhd hU_open
  have heq0 : F =ᶠ[𝓝 0] eulerHypergeometric a b c := by
    filter_upwards [hF0, Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz hball
    rw [Metric.mem_ball, dist_zero_right] at hball
    rw [hz, eulerHypergeometric_eq_ordinaryHypergeometric hball hb hcb]
  exact hF.eqOn_of_preconnected_of_frequently_eq hE_ana hU_conn h0
    (heq0.filter_mono nhdsWithin_le_nhds).frequently

/-- **Upper-parameter symmetry on the cut plane**: when `0 < a.re < c.re` and `0 < b.re < c.re`,
`Complex.eulerHypergeometric a b c z = Complex.eulerHypergeometric b a c z` for all `z` with
`1 - z ∈ Complex.slitPlane`. -/
theorem eulerHypergeometric_symm {a b c z : ℂ} (ha : 0 < a.re) (hac : 0 < (c - a).re)
    (hb : 0 < b.re) (hbc : 0 < (c - b).re) (hz : 1 - z ∈ slitPlane) :
    eulerHypergeometric a b c z = eulerHypergeometric b a c z := by
  have heq0 : eulerHypergeometric b a c =ᶠ[𝓝 0] ordinaryHypergeometric a b c := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [eulerHypergeometric_eq_ordinaryHypergeometric hw ha hac, ordinaryHypergeometric_symm]
  exact (eq_eulerHypergeometric_of_analyticOnNhd hb hbc isOpen_slitCut isPreconnected_slitCut
    Subset.rfl (by simp [mem_slitPlane_iff])
    ((differentiableOn_eulerHypergeometric b ha hac).analyticOnNhd isOpen_slitCut) heq0 hz).symm

end ComplexCutPlane

end Complex

namespace Real

/-! ### 2. Real Cut-Plane Hypergeometric Function on `(-∞, 1)` -/

section RealCutPlane

/-- Real-valued analytic continuation of Gauss's ordinary hypergeometric function
`₂F₁(a, b; c; x)` to `x < 1` via `Complex.eulerHypergeometric`. -/
def hypergeometric2F1 (a b c x : ℝ) : ℝ :=
  (Complex.eulerHypergeometric a b c x).re

/-- Definitional unfolding of `Real.hypergeometric2F1`. -/
theorem hypergeometric2F1_def (a b c x : ℝ) :
    hypergeometric2F1 a b c x = (Complex.eulerHypergeometric a b c x).re :=
  rfl

/-- Coincidence with the power series `ordinaryHypergeometric a b c x` on `|x| < 1` when
`0 < b < c`. -/
theorem hypergeometric2F1_eq_ordinaryHypergeometric {a b c x : ℝ} (hx : |x| < 1)
    (hb : 0 < b) (hbc : b < c) :
    hypergeometric2F1 a b c x = ordinaryHypergeometric a b c x := by
  have hzc : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  have hcb' : 0 < ((c : ℂ) - (b : ℂ)).re := by simpa using sub_pos.mpr hbc
  have h := Complex.eulerHypergeometric_eq_ordinaryHypergeometric (a := (a : ℂ)) hzc hb' hcb'
  have hcast : ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) =
      ((ordinaryHypergeometric a b c x : ℝ) : ℂ) := by
    simp only [ordinaryHypergeometric, FormalMultilinearSeries.sum,
      ordinaryHypergeometricSeries_apply_eq', smul_eq_mul, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    have hpoch : ∀ y : ℝ, Polynomial.eval (y : ℂ) (ascPochhammer ℂ n) =
        ((Polynomial.eval y (ascPochhammer ℝ n) : ℝ) : ℂ) := by
      intro y
      induction n with
      | zero => simp
      | succ n ih => simp [ascPochhammer_succ_right, ih]
    rw [hpoch a, hpoch b, hpoch c]
    push_cast
    ring
  rw [hypergeometric2F1_def, h, hcast, Complex.ofReal_re]

/-- **Real Euler Beta integral representation on `(-∞, 1)`**: for `x < 1`,
`Real.hypergeometric2F1 a b c x =`
`Γ(c) / (Γ(b) * Γ(c - b)) * ∫ t in 0..1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)`.
-/
theorem hypergeometric2F1_eq_euler_integral (a b c : ℝ) {x : ℝ} (hx : x < 1) :
    hypergeometric2F1 a b c x =
      Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) *
        ∫ t in (0 : ℝ)..1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a) := by
  rw [hypergeometric2F1_def, Complex.eulerHypergeometric_def,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hcongr : EqOn
      (fun t : ℝ ↦ (t : ℂ) ^ ((b : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ ((c : ℂ) - (b : ℂ) - 1) *
        (1 - (t : ℂ) * (x : ℂ)) ^ (-(a : ℂ)))
      (fun t : ℝ ↦ ((t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a) : ℝ) : ℂ))
      (Ioo (0 : ℝ) 1) := by
    intro t ht
    dsimp only
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1xt : 0 < 1 - x * t := by nlinarith [ht.1, ht.2]
    have h1 : (t : ℂ) ^ ((b : ℂ) - 1) = ((t ^ (b - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht.1.le]; push_cast; rfl
    have h2 : ((1 - t : ℝ) : ℂ) ^ ((c : ℂ) - (b : ℂ) - 1) =
        (((1 - t) ^ (c - b - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow h1t.le]; push_cast; rfl
    have h3 : (1 - (t : ℂ) * (x : ℂ)) ^ (-(a : ℂ)) = (((1 - x * t) ^ (-a) : ℝ) : ℂ) := by
      have heq : (1 : ℂ) - (t : ℂ) * (x : ℂ) = ((1 - x * t : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.ofReal_cpow h1xt.le]; push_cast; rfl
    rw [h1, h2, h3]; push_cast; rfl
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_complex_ofReal]
  have hΓ : (Complex.Gamma (c : ℂ) / (Complex.Gamma (b : ℂ) * Complex.Gamma ((c : ℂ) - (b : ℂ)))) =
      ((Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) : ℝ) : ℂ) := by
    rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_sub, Complex.Gamma_ofReal]
    push_cast; rfl
  rw [hΓ, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Upper-parameter symmetry on `(-∞, 1)`**: for `0 < a < c`, `0 < b < c`, and `x < 1`,
`Real.hypergeometric2F1 a b c x = Real.hypergeometric2F1 b a c x`. -/
theorem hypergeometric2F1_symm {a b c x : ℝ} (ha : 0 < a) (hac : a < c) (hb : 0 < b) (hbc : b < c)
    (hx : x < 1) :
    hypergeometric2F1 a b c x = hypergeometric2F1 b a c x := by
  have hz : (1 : ℂ) - (x : ℂ) ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr hx)
  rw [hypergeometric2F1_def, hypergeometric2F1_def,
    Complex.eulerHypergeometric_symm (by simpa using ha) (by simpa using sub_pos.mpr hac)
      (by simpa using hb) (by simpa using sub_pos.mpr hbc) hz]

/-- **Left boundary limit of `Real.hypergeometric2F1` at `x = 1`**: when `0 < b < c` and
`0 < c - a - b`, `Real.hypergeometric2F1 a b c x` tends to
`Γ(c) * Γ(c - a - b) / (Γ(c - a) * Γ(c - b))` as `x → 1⁻`. -/
theorem tendsto_hypergeometric2F1_one_left {a b c : ℝ} (hb : 0 < b) (hbc : b < c)
    (hcab : 0 < c - a - b) :
    Tendsto (hypergeometric2F1 a b c) (𝓝[<] 1)
      (𝓝 (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)))) := by
  have hc : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by linarith [hb.trans hbc, Nat.cast_nonneg (α := ℝ) n]
  refine (tendsto_ordinaryHypergeometric_one_left hc hcab).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  have hx' : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  exact (hypergeometric2F1_eq_ordinaryHypergeometric hx' hb hbc).symm

/-- **Cut-plane evaluation witness at `x = -1` (outside the open unit disk)**:
`Real.hypergeometric2F1 1 1 2 (-1) = Real.log 2`. -/
theorem hypergeometric2F1_one_one_two_neg_one :
    hypergeometric2F1 1 1 2 (-1) = Real.log 2 := by
  rw [hypergeometric2F1_eq_euler_integral 1 1 2 (by norm_num)]
  have hG : Real.Gamma 2 / (Real.Gamma 1 * Real.Gamma (2 - 1)) = 1 := by
    norm_num [Real.Gamma_two, Real.Gamma_one]
  rw [hG, one_mul]
  have heq : EqOn
      (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((2 : ℝ) - 1 - 1) * (1 - (-1) * t) ^ (-(1 : ℝ)))
      (fun t : ℝ ↦ (t + 1)⁻¹) (Ioc (0 : ℝ) 1) := by
    intro t ht
    dsimp only
    have hpos : 0 < t + 1 := by linarith [ht.1]
    have h211 : (2 : ℝ) - 1 - 1 = 0 := by norm_num
    simp only [sub_self, h211, Real.rpow_zero, one_mul, neg_mul, sub_neg_eq_add, Real.rpow_neg_one,
      add_comm]
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc heq,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) ((t + 1)⁻¹) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hpos : 0 < t + 1 := by linarith [ht.1]
    simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).log hpos.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Continuous.continuousOn (by fun_prop)).inv₀ fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht; linarith [ht.1]).intervalIntegrable]
  norm_num

/-- **Boundary sharpness witness at `x → 1⁻`**:
`Real.hypergeometric2F1 1 1 3 x` tends to `2` as `x → 1⁻` (whereas at `c = 2`, `c - a - b = 0`
diverges logarithmically). -/
theorem tendsto_hypergeometric2F1_one_one_three_one_left :
    Tendsto (hypergeometric2F1 1 1 3) (𝓝[<] 1) (𝓝 2) := by
  have h := tendsto_hypergeometric2F1_one_left (a := 1) (b := 1) (c := 3)
    zero_lt_one (by norm_num) (by norm_num)
  have hval : Real.Gamma 3 * Real.Gamma (3 - 1 - 1) / (Real.Gamma (3 - 1) * Real.Gamma (3 - 1)) =
      2 := by
    norm_num [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one, Real.Gamma_two, Real.Gamma_one]
  rwa [hval] at h

end RealCutPlane

end Real
