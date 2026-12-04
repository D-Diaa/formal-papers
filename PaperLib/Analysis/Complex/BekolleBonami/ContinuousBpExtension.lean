module

public import PaperLib.Analysis.Complex.BekolleBonami.ContinuousB1Extension
public import PaperLib.Analysis.Complex.BekolleBonami.DyadicExtension

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Continuous $B_{p,\Omega}$ Extension Characterization via Rotated Dyadic Grids

This module proves the geometric-mean averaging theorem for rotated dyadic $B_p$ weights
(`PaperLib.Analysis.Complex.BekolleBonami.isBekolleBonamiBp_and_hasBddHypOscOn_geomAvgWeight`)
and the full continuous extension characterizations for restricted Békollé–Bonami $B_{p,\Omega}$
($1 < p < \infty$) and unified $B_{p,\Omega}$ ($1 \le p < \infty$) weights of bounded hyperbolic
oscillation on arbitrary unions $\Omega \subseteq \mathbb{D}$ of Carleson $1/2$-top halves
(`PaperLib.Analysis.Complex.BekolleBonami.isBekolleBonamiBp_extension`,
`PaperLib.Analysis.Complex.BekolleBonami.isBekolleBonamiBp_extension_iff`,
`PaperLib.Analysis.Complex.BekolleBonami.isBekolleBonami_extension_iff`).

## Main declarations

* `PaperLib.Analysis.Complex.BekolleBonami.isBekolleBonamiBp_and_hasBddHypOscOn_geomAvgWeight`,
  `PaperLib.Analysis.Complex.BekolleBonami.isBekolleBonamiBp_geomAvgWeight`:
  geometric-mean averaging of measurable families of rotated dyadic $B_p$ weights (`1 < p`) with
  uniform dyadic $B_p$ and oscillation bounds.
* `PaperLib.Analysis.Complex.BekolleBonami.isDyadicBekolleBonamiBp_denseDyadicRestrict_rpow`:
  uniform dyadic $B_{p,\mathcal{D}(\alpha),\Omega_\alpha}$ bound with constant `18 ^ p * B` for
  `(denseDyadicRestrict Ω w α) ^ q`.
* `PaperLib.Analysis.Complex.BekolleBonami.isBekolleBonamiBp_extension`,
  `PaperLib.Analysis.Complex.BekolleBonami.isBekolleBonamiBp_extension_iff`:
  constructive forward extension and full characterization for restricted continuous
  $B_{p,\Omega}$ weights (`1 < p`).
* `PaperLib.Analysis.Complex.BekolleBonami.isBekolleBonami_extension_iff`:
  unified characterization for restricted continuous $B_{p,\Omega}$ weights (`1 ≤ p`).
* `PaperLib.Analysis.Complex.BekolleBonami.not_isBekolleBonami_extension_exp_inv_sq`:
  negative non-tautology witness on `ball 0 1`.
-/

public section

namespace PaperLib.Analysis.Complex.BekolleBonami

open _root_.Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise Real

/-! ### 1. Logarithmic Minkowski `lintegral` helper and geometric-mean $B_p$ averaging -/

private lemma integral_pos_of_pos {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf_pos : ∀ x, 0 < f x) (hf_int : Integrable f μ) :
    0 < ∫ x, f x ∂μ := by
  have hsupp : Function.support f = Set.univ := Set.eq_univ_of_forall fun x ↦ (hf_pos x).ne'
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hf_pos x).le) hf_int, hsupp, measure_univ]
  exact zero_lt_one

private lemma mul_rpow_sub_one_eq_rpow {x : ℝ≥0∞} (hx0 : x ≠ 0) (hxtop : x ≠ ∞)
    {p : ℝ} : x * x ^ (p - 1) = x ^ p := by
  conv_lhs => lhs; rw [← ENNReal.rpow_one x]
  rw [← ENNReal.rpow_add _ _ hx0 hxtop, show (1 : ℝ) + (p - 1) = p by ring]

private lemma mul_rpow_prod_le {A₁ A₂ B₁ B₂ a₁ a₂ K₁ K₂ : ℝ≥0∞} {p : ℝ}
    (hp1 : 0 ≤ p - 1) (h1 : A₁ ≤ a₁ * B₁) (h2 : A₂ ≤ a₂ * B₂)
    (ha : a₁ * a₂ ^ (p - 1) ≤ K₁) (hb : B₁ * B₂ ^ (p - 1) ≤ K₂) :
    A₁ * A₂ ^ (p - 1) ≤ K₁ * K₂ :=
  calc A₁ * A₂ ^ (p - 1)
      ≤ (a₁ * B₁) * (a₂ * B₂) ^ (p - 1) := mul_le_mul' h1 (ENNReal.rpow_le_rpow h2 hp1)
    _ = (a₁ * a₂ ^ (p - 1)) * (B₁ * B₂ ^ (p - 1)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp1]; ac_rfl
    _ ≤ K₁ * K₂ := mul_le_mul' ha hb

private lemma lintegral_ofReal_exp_integral_log_le {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] (μ₁ : Measure X₁) (μ₂ : Measure X₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {f : X₁ × X₂ → ℝ}
    (hf_meas : Measurable f) (hf_pos : ∀ p, 0 < f p)
    (hf_int₁ : ∀ x₂, Integrable (fun x₁ ↦ f (x₁, x₂)) μ₁)
    (hlog_int₂ : ∀ᵐ x₁ ∂μ₁, Integrable (fun x₂ ↦ Real.log (f (x₁, x₂))) μ₂)
    (hlog_g_int : Integrable (fun x₂ ↦ Real.log (∫ x₁, f (x₁, x₂) ∂μ₁)) μ₂) :
    ∫⁻ x₁,
        ENNReal.ofReal (Real.exp (∫ x₂, Real.log (f (x₁, x₂)) ∂μ₂)) ∂μ₁ ≤
      ENNReal.ofReal
        (Real.exp (∫ x₂, Real.log (∫ x₁, f (x₁, x₂) ∂μ₁) ∂μ₂)) := by
  let g : X₂ → ℝ := fun x₂ ↦ ∫ x₁, f (x₁, x₂) ∂μ₁
  have hg_meas : Measurable g := hf_meas.stronglyMeasurable.integral_prod_left'.measurable
  have hg_pos : ∀ x₂, 0 < g x₂ := fun x₂ ↦
    integral_pos_of_pos (fun x₁ ↦ hf_pos (x₁, x₂)) (hf_int₁ x₂)
  let h : X₁ × X₂ → ℝ := fun p ↦ f p / g p.2
  have hh_meas : Measurable h := hf_meas.div (hg_meas.comp measurable_snd)
  have hh_ofReal : Measurable (fun p : X₁ × X₂ ↦ ENNReal.ofReal (h p)) :=
    ENNReal.measurable_ofReal.comp hh_meas
  have hh_pos : ∀ p, 0 < h p := fun p ↦ div_pos (hf_pos p) (hg_pos p.2)
  have hlint_x₁ : ∀ x₂,
      ∫⁻ x₁, ENNReal.ofReal (h (x₁, x₂)) ∂μ₁ = 1 := fun x₂ ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hf_int₁ x₂).div_const (g x₂))
      (Eventually.of_forall fun x₁ ↦ (hh_pos (x₁, x₂)).le)]
    change ENNReal.ofReal (∫ x₁, f (x₁, x₂) / g x₂ ∂μ₁) = 1
    rw [integral_div, show ∫ x₁, f (x₁, x₂) ∂μ₁ = g x₂ from rfl,
      div_self (hg_pos x₂).ne', ENNReal.ofReal_one]
  have htonelli :
      ∫⁻ x₁, ∫⁻ x₂, ENNReal.ofReal (h (x₁, x₂)) ∂μ₂ ∂μ₁ = 1 := by
    rw [lintegral_lintegral_swap hh_ofReal.aemeasurable]; simp [hlint_x₁]
  have hae_fin :
      ∀ᵐ x₁ ∂μ₁, ∫⁻ x₂, ENNReal.ofReal (h (x₁, x₂)) ∂μ₂ < ∞ :=
    ae_lt_top (Measurable.lintegral_prod_right' hh_ofReal)
      (htonelli ▸ ENNReal.one_ne_top)
  have hpt : ∀ᵐ x₁ ∂μ₁,
      ENNReal.ofReal (Real.exp (∫ x₂, Real.log (f (x₁, x₂)) ∂μ₂)) ≤
        ENNReal.ofReal (Real.exp (∫ x₂, Real.log (g x₂) ∂μ₂)) *
          ∫⁻ x₂, ENNReal.ofReal (h (x₁, x₂)) ∂μ₂ := by
    filter_upwards [hae_fin, hlog_int₂] with x₁ hx₁_fin hx₁_log
    have hh_int₂ : Integrable (fun x₂ ↦ h (x₁, x₂)) μ₂ :=
      ⟨(hh_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal
          (Eventually.of_forall fun x₂ ↦ (hh_pos (x₁, x₂)).le)).mpr hx₁_fin⟩
    have hlog_split : (fun x₂ ↦ Real.log (h (x₁, x₂))) =
        fun x₂ ↦ Real.log (f (x₁, x₂)) - Real.log (g x₂) :=
      funext fun x₂ ↦ Real.log_div (hf_pos (x₁, x₂)).ne' (hg_pos x₂).ne'
    have hlog_h_int₂ : Integrable (fun x₂ ↦ Real.log (h (x₁, x₂))) μ₂ := by
      rw [hlog_split]; exact hx₁_log.sub hlog_g_int
    have hjensen := convexOn_exp.map_integral_le Real.continuousOn_exp isClosed_univ
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) hlog_h_int₂
      (by simpa [Function.comp_def, Real.exp_log (hh_pos (x₁, _))] using hh_int₂)
    have hsub_eq : ∫ x₂, Real.log (f (x₁, x₂)) ∂μ₂ =
        ∫ x₂, Real.log (h (x₁, x₂)) ∂μ₂ + ∫ x₂, Real.log (g x₂) ∂μ₂ := by
      rw [← integral_add hlog_h_int₂ hlog_g_int]
      exact integral_congr_ae (Eventually.of_forall fun x₂ ↦ by
        have := congrFun hlog_split x₂; dsimp only at this ⊢; linarith)
    have hle : Real.exp (∫ x₂, Real.log (f (x₁, x₂)) ∂μ₂) ≤
        Real.exp (∫ x₂, Real.log (g x₂) ∂μ₂) * ∫ x₂, h (x₁, x₂) ∂μ₂ := by
      rw [hsub_eq, Real.exp_add, mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Function.comp_def, Real.exp_log (hh_pos (x₁, _))] using hjensen)
        (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hh_int₂
        (Eventually.of_forall fun x₂ ↦ (hh_pos (x₁, x₂)).le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal hle
  calc ∫⁻ x₁,
          ENNReal.ofReal (Real.exp (∫ x₂, Real.log (f (x₁, x₂)) ∂μ₂)) ∂μ₁
      ≤ ∫⁻ x₁, ENNReal.ofReal (Real.exp (∫ x₂, Real.log (g x₂) ∂μ₂)) *
          ∫⁻ x₂, ENNReal.ofReal (h (x₁, x₂)) ∂μ₂ ∂μ₁ := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (Real.exp (∫ x₂, Real.log (g x₂) ∂μ₂)) := by
        rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' hh_ofReal),
          htonelli, mul_one]

private lemma ae_Ico_restrict_Icc :
    ∀ᵐ α ∂volume.restrict (Icc (0 : ℝ) 1), α ∈ Ico (0 : ℝ) 1 := by
  rw [ae_restrict_iff' measurableSet_Icc]
  refine (show ∀ᵐ α ∂volume, α ≠ (1 : ℝ) by rw [ae_iff]; simp).mono
    fun α hα1 ⟨h0, h1⟩ ↦ ⟨h0, lt_of_le_of_ne h1 hα1⟩

private lemma lintegral_ball_pos_of_ae_pos {f : ℂ → ℝ≥0∞} (hf : Measurable f)
    (hpos : ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1), 0 < f z) :
    0 < ∫⁻ z in ball (0 : ℂ) 1, f z ∂diskArea := by
  by_contra! h0; rw [nonpos_iff_eq_zero] at h0
  have hae0 := (lintegral_eq_zero_iff hf).mp
    (diskArea_restrict_ball ▸ h0 : ∫⁻ z, f z ∂diskArea.restrict (ball (0 : ℂ) 1) = 0)
  have hfalse : ∀ᵐ z ∂diskArea, False := by
    filter_upwards [diskArea_restrict_ball ▸ hpos, diskArea_restrict_ball ▸ hae0] with
      z hz_pos hz0 using hz_pos.ne' hz0
  rw [ae_iff] at hfalse; simp only [not_false_eq_true, ofPred_true] at hfalse
  rw [← diskArea_restrict_ball, Measure.restrict_apply_univ, diskArea_ball] at hfalse
  exact one_ne_zero hfalse

private lemma integrable_log_add_const {μ : Measure ℝ} [IsFiniteMeasure μ]
    {Y : ℝ → ℝ} (hYm : Measurable Y) (hYp : ∀ α, 0 < Y α)
    (hYi : Integrable (fun α ↦ Real.log (Y α)) μ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun α ↦ Real.log (Y α + ε)) μ := by
  refine Integrable.mono' ((integrable_const (Real.log 2 + |Real.log ε|)).add hYi.abs)
    (Real.measurable_log.comp (hYm.add measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun α ↦ ?_)
  have hlo : -(|Real.log (Y α)| + |Real.log ε|) ≤ Real.log (Y α + ε) := by
    rcases le_total (Y α) ε with h | h
    · linarith [Real.log_le_log (hYp α) (by linarith : Y α ≤ Y α + ε),
        neg_le_abs (Real.log (Y α)), abs_nonneg (Real.log ε)]
    · linarith [Real.log_le_log hε (by linarith : ε ≤ Y α + ε),
        neg_le_abs (Real.log ε), abs_nonneg (Real.log (Y α))]
  have hhi : Real.log (Y α + ε) ≤ Real.log 2 + |Real.log (Y α)| + |Real.log ε| := by
    have hlog := Real.log_le_log (add_pos (hYp α) hε) (by
      rcases le_total (Y α) ε with h | h <;> simp [h] <;>
        linarith : Y α + ε ≤ 2 * max (Y α) ε)
    rw [Real.log_mul two_ne_zero (lt_max_of_lt_left (hYp α)).ne'] at hlog
    rcases max_choice (Y α) ε with hm | hm <;> rw [hm] at hlog <;>
      linarith [le_abs_self (Real.log (Y α)), le_abs_self (Real.log ε),
        abs_nonneg (Real.log (Y α)), abs_nonneg (Real.log ε)]
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  rw [abs_le]; constructor <;> linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

private lemma integrableOn_log_of_dyadicOsc {L : ℝ} {W : ℝ → ℂ → ℝ≥0∞}
    (hW_meas : Measurable (Function.uncurry W))
    (hosc : ∀ α ∈ Ico (0 : ℝ) 1, HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) L (W α))
    (hlog0 : IntegrableOn (fun α ↦ Real.log (W α 0).toReal) (Icc (0 : ℝ) 1) volume)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    IntegrableOn (fun α ↦ Real.log (W α z).toReal) (Icc (0 : ℝ) 1) volume := by
  refine Integrable.mono'
    (hlog0.abs.add (integrableOn_const (C := L * (1 + (dyadicGen z : ℝ))) (hs := by simp)))
    (Real.measurable_log.comp (ENNReal.measurable_toReal.comp
      hW_meas.of_uncurry_right)).aestronglyMeasurable (ae_Ico_restrict_Icc.mono fun α hα ↦ ?_)
  have hbd := (hosc α hα).2.2 z ⟨hz, hz⟩ 0 ⟨mem_ball_self one_pos, mem_ball_self one_pos⟩
  rw [dyadicHyperbolicDist_zero_right] at hbd; rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  linarith [abs_sub_abs_le_abs_sub (Real.log (W α z).toReal) (Real.log (W α 0).toReal)]

private lemma measurable_geomAvgWeight {W : ℝ → ℂ → ℝ≥0∞}
    (hW_meas : Measurable (Function.uncurry W)) : Measurable (geomAvgWeight W) := by
  classical
  have hg : Measurable (fun z ↦ ∫ α in Icc (0 : ℝ) 1, Real.log (W α z).toReal) :=
    (StronglyMeasurable.integral_prod_left (μ := volume.restrict (Icc (0 : ℝ) 1))
      (f := fun α z ↦ Real.log (W α z).toReal)
      (Real.measurable_log.comp (ENNReal.measurable_toReal.comp hW_meas)).stronglyMeasurable
      ).measurable
  rw [show geomAvgWeight W = fun z ↦ if z ∈ ball (0 : ℂ) 1 then
      ENNReal.ofReal (Real.exp (∫ α in Icc (0 : ℝ) 1, Real.log (W α z).toReal)) else 1 by
    ext z; by_cases hz : z ∈ ball (0 : ℂ) 1 <;>
      simp [geomAvgWeight_of_mem_ball, geomAvgWeight_of_notMem_ball, hz]]
  exact Measurable.ite isOpen_ball.measurableSet
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hg)) measurable_const

private noncomputable def carlesonAvgFn
    (V : ℝ → ℂ → ℝ≥0∞) (q : ℂ × ℝ) : ℝ := by
  classical
  exact if q.1 ∈ ball (0 : ℂ) 1 ∧ q.2 ∈ Ico (0 : ℝ) 1 then (V q.2 q.1).toReal else 1

private lemma carlesonAvg_props (a : ℝ) {len L_V : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1)
    (hLV0 : 0 ≤ L_V) {V : ℝ → ℂ → ℝ≥0∞} (hV_meas : Measurable (Function.uncurry V))
    (hV_osc : ∀ α ∈ Ico (0 : ℝ) 1, HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) L_V (V α))
    (hV_int : ∀ α ∈ Ico (0 : ℝ) 1, ∫⁻ z in ball (0 : ℂ) 1, V α z ∂diskArea < ∞) :
    let S := carlesonSquare a len
    let μ₁ : Measure ℂ := (diskArea S)⁻¹ • diskArea.restrict S
    let f := carlesonAvgFn V
    let X : ℝ → ℝ := fun α ↦ ∫ z, f (z, α) ∂μ₁
    Measurable f ∧ (∀ q, 0 < f q) ∧ (∀ α, Integrable (fun z ↦ f (z, α)) μ₁) ∧
      Measurable X ∧ (∀ α, 0 < X α) ∧
      (∀ α ∈ Ico (0 : ℝ) 1,
        ENNReal.ofReal (X α) = (diskArea S)⁻¹ * ∫⁻ z in S, V α z ∂diskArea) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ α ∈ Ico (0 : ℝ) 1,
        Real.log c + Real.log (V α 0).toReal ≤ Real.log (X α) := by
  classical
  intro S μ₁ f X
  have hS_pos : 0 < diskArea S := diskArea_carlesonSquare_pos hlen0 hlen1
  have hS_top : diskArea S < ∞ := measure_lt_top diskArea S
  have hprob₁ : IsProbabilityMeasure μ₁ := ⟨by
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hS_pos.ne' hS_top.ne]⟩
  have hV_fin : ∀ α ∈ Ico (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1,
      0 < V α z ∧ V α z < ∞ :=
    fun α hα z hz ↦ (hasDyadicBddHypOscOnWith_iff.mp (hV_osc α hα)).2.1 z ⟨hz, hz⟩
  have hf_meas : Measurable f :=
    Measurable.ite ((isOpen_ball.measurableSet.preimage measurable_fst).inter
      (measurableSet_Ico.preimage measurable_snd))
      (ENNReal.measurable_toReal.comp (hV_meas.comp measurable_swap)) measurable_const
  have hf_pos : ∀ q, 0 < f q := fun q ↦ by
    dsimp [f, carlesonAvgFn]; split_ifs with hq
    · obtain ⟨h0, htop⟩ := hV_fin q.2 hq.2 q.1 hq.1; exact ENNReal.toReal_pos h0.ne' htop.ne
    · exact zero_lt_one
  have hf_int₁ : ∀ α, Integrable (fun z ↦ f (z, α)) μ₁ := fun α ↦ by
    refine ⟨(hf_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z ↦ (hf_pos (z, α)).le)).mpr ?_⟩
    by_cases hα : α ∈ Ico (0 : ℝ) 1
    · refine (lintegral_mono (g := fun z ↦ V α z + 1) fun z ↦ ?_).trans_lt ?_
      · dsimp [f, carlesonAvgFn]; split_ifs with hz
        · rw [ENNReal.ofReal_toReal (hV_fin α hα z hz.1).2.ne]; exact le_self_add (b := 1)
        · rw [ENNReal.ofReal_one]; exact le_add_self
      · rw [lintegral_add_right _ measurable_const, lintegral_const, hprob₁.measure_univ,
          mul_one, lintegral_smul_measure]
        exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hS_pos)
          ((lintegral_mono_set carlesonSquare_subset_ball).trans_lt (hV_int α hα)),
          ENNReal.one_lt_top⟩
    · simp [f, carlesonAvgFn, hα, hprob₁.measure_univ]
  have hX_meas : Measurable X := hf_meas.stronglyMeasurable.integral_prod_left'.measurable
  have hX_pos : ∀ α, 0 < X α :=
    fun α ↦ integral_pos_of_pos (fun z ↦ hf_pos (z, α)) (hf_int₁ α)
  have hae_S : ∀ᵐ z ∂μ₁, z ∈ S :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_carlesonSquare) _
  have hX_eq : ∀ α ∈ Ico (0 : ℝ) 1,
      ENNReal.ofReal (X α) =
        (diskArea S)⁻¹ * ∫⁻ z in S, V α z ∂diskArea := fun α hα ↦ by
    have heq : (fun z ↦ ENNReal.ofReal (f (z, α))) =ᵐ[μ₁] V α :=
      hae_S.mono fun z hzS ↦ by
        have hzb := carlesonSquare_subset_ball hzS
        dsimp [f, carlesonAvgFn]
        rw [ite_eq_left ⟨hzb, hα⟩, ENNReal.ofReal_toReal (hV_fin α hα z hzb).2.ne]
    rw [ofReal_integral_eq_lintegral_ofReal (hf_int₁ α)
        (Eventually.of_forall fun z ↦ (hf_pos (z, α)).le), lintegral_congr_ae heq]
    dsimp [μ₁]; rw [lintegral_smul_measure, smul_eq_mul]
  let T := carlesonTopHalf (1 / 2) a len
  have hT_sub : T ⊆ S := carlesonTopHalf_subset_carlesonSquare
  have hT_pos : 0 < diskArea T := by
    rw [diskArea_carlesonTopHalf (by norm_num) (by norm_num) hlen0.le hlen1, ENNReal.ofReal_pos,
      show len * ((1 - (1 - 1 / 2) * len) ^ 2 - (1 - len) ^ 2) =
        len ^ 2 * (1 - 3 / 4 * len) by ring]
    exact mul_pos (sq_pos_of_pos hlen0) (by linarith)
  have hT_top : diskArea T < ∞ := measure_lt_top diskArea T
  let C_T : ℝ := L_V * (1 + Real.log (2 / len) / Real.log 2)
  let c : ℝ := (diskArea T).toReal / (diskArea S).toReal * Real.exp (-C_T)
  have hc_pos : 0 < c := by
    have := ENNReal.toReal_pos hT_pos.ne' hT_top.ne
    have := ENNReal.toReal_pos hS_pos.ne' hS_top.ne; positivity
  refine ⟨hf_meas, hf_pos, hf_int₁, hX_meas, hX_pos, hX_eq, c, hc_pos, fun α hα ↦ ?_⟩
  obtain ⟨hw0, hwtop⟩ := hV_fin α hα 0 (mem_ball_self one_pos)
  have hC_T_pt : ∀ z ∈ T, |Real.log (V α z).toReal - Real.log (V α 0).toReal| ≤ C_T :=
    fun z hzT ↦ by
      have hzb := carlesonSquare_subset_ball (hT_sub hzT)
      have hgen_le : (dyadicGen z : ℝ) ≤ Real.log (2 / len) / Real.log 2 := by
        have hrad : len / 2 < 1 - ‖z‖ := by
          have := (mem_carlesonTopHalf_iff.mp hzT).2.2.1; linarith
        have hlog := Real.log_lt_log (by positivity) (hrad.trans_le (dyadicGen_radial_spec hzb).2)
        rw [Real.log_pow, Real.log_inv,
          show Real.log (len / 2) = -Real.log (2 / len) by rw [← Real.log_inv, inv_div]] at hlog
        rw [le_div_iff₀ (Real.log_pos (by norm_num))]; linarith
      have hbd := (hV_osc α hα).2.2 z ⟨hzb, hzb⟩ 0
        ⟨mem_ball_self one_pos, mem_ball_self one_pos⟩
      rw [dyadicHyperbolicDist_zero_right] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_left (by linarith) hLV0)
  have havg_lo : ENNReal.ofReal c * V α 0 ≤ ENNReal.ofReal (X α) := by
    rw [hX_eq α hα]
    calc ENNReal.ofReal c * V α 0
        = (diskArea S)⁻¹ * (ENNReal.ofReal (Real.exp (-C_T)) * V α 0 * diskArea T) := by
          dsimp [c]
          rw [ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
            ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hS_pos.ne' hS_top.ne),
            ENNReal.ofReal_toReal hT_top.ne, ENNReal.ofReal_toReal hS_top.ne, div_eq_mul_inv]
          ac_rfl
      _ = (diskArea S)⁻¹ *
            ∫⁻ _ in T, ENNReal.ofReal (Real.exp (-C_T)) * V α 0 ∂diskArea := by
          rw [setLIntegral_const]
      _ ≤ (diskArea S)⁻¹ * ∫⁻ z in T, V α z ∂diskArea :=
          mul_le_mul' le_rfl (setLIntegral_mono_ae' measurableSet_carlesonTopHalf
            (ae_of_all _ fun z hzT ↦ (ennreal_sand_of_abs_log_sub_le
              (hV_fin α hα z (carlesonSquare_subset_ball (hT_sub hzT))).1
              (hV_fin α hα z (carlesonSquare_subset_ball (hT_sub hzT))).2 hw0 hwtop
              (hC_T_pt z hzT)).1))
      _ ≤ (diskArea S)⁻¹ * ∫⁻ z in S, V α z ∂diskArea :=
          mul_le_mul' le_rfl (lintegral_mono_set hT_sub)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top havg_lo
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le,
    ENNReal.toReal_ofReal (hX_pos α).le] at hto
  have hv0 := ENNReal.toReal_pos hw0.ne' hwtop.ne
  exact (Real.log_mul hc_pos.ne' hv0.ne').symm.trans_le (Real.log_le_log (mul_pos hc_pos hv0) hto)

private lemma carleson_geomAvg_le_exp_add {a len : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1)
    {V : ℝ → ℂ → ℝ≥0∞} (hf_meas : Measurable (carlesonAvgFn V))
    (hf_pos : ∀ q, 0 < carlesonAvgFn V q)
    (hf_int₁ : ∀ α, Integrable (fun z ↦ carlesonAvgFn V (z, α))
      ((diskArea (carlesonSquare a len))⁻¹ • diskArea.restrict (carlesonSquare a len)))
    (hV_log : ∀ z ∈ ball (0 : ℂ) 1, IntegrableOn (fun α ↦ Real.log (V α z).toReal)
      (Icc (0 : ℝ) 1) volume)
    (hX_log_int : Integrable (fun α ↦ Real.log (∫ z, carlesonAvgFn V (z, α)
        ∂((diskArea (carlesonSquare a len))⁻¹ • diskArea.restrict (carlesonSquare a len))))
      (volume.restrict (Icc (0 : ℝ) 1)))
    {ε : ℝ} (hε : 0 < ε) :
    let S := carlesonSquare a len
    let μ₁ : Measure ℂ := (diskArea S)⁻¹ • diskArea.restrict S
    let μ₂ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    (diskArea S)⁻¹ * ∫⁻ z in S ∩ ball (0 : ℂ) 1, geomAvgWeight V z ∂diskArea ≤
      ENNReal.ofReal (Real.exp
        (∫ α, Real.log ((∫ z, carlesonAvgFn V (z, α) ∂μ₁) + ε) ∂μ₂)) := by
  intro S μ₁ μ₂
  have hS_pos : 0 < diskArea S := diskArea_carlesonSquare_pos hlen0 hlen1
  have hprob₁ : IsProbabilityMeasure μ₁ :=
    ⟨by rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hS_pos.ne' (measure_lt_top diskArea S).ne]⟩
  have hprob₂ : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hae_S : ∀ᵐ z ∂μ₁, z ∈ S :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_carlesonSquare) _
  let X : ℝ → ℝ := fun α ↦ ∫ z, carlesonAvgFn V (z, α) ∂μ₁
  have hX_meas : Measurable X := hf_meas.stronglyMeasurable.integral_prod_left'.measurable
  have hX_pos : ∀ α, 0 < X α :=
    fun α ↦ integral_pos_of_pos (fun z ↦ hf_pos (z, α)) (hf_int₁ α)
  have hf_log : ∀ z ∈ ball (0 : ℂ) 1,
      Integrable (fun α ↦ Real.log (carlesonAvgFn V (z, α))) μ₂ := fun z hz ↦
    (hV_log z hz).integrable.congr (ae_Ico_restrict_Icc.mono fun α hα ↦ by
      dsimp [carlesonAvgFn]; rw [ite_eq_left ⟨hz, hα⟩])
  let fε : ℂ × ℝ → ℝ := fun q ↦ carlesonAvgFn V q + ε
  have hfε_meas : Measurable fε := hf_meas.add measurable_const
  have hg_eq : ∀ α, (∫ z, fε (z, α) ∂μ₁) = X α + ε := fun α ↦ by
    dsimp [X, fε]; rw [integral_add (hf_int₁ α) (integrable_const _), integral_const,
      Measure.real_def, hprob₁.measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hlog_fε : ∀ z ∈ ball (0 : ℂ) 1,
      Integrable (fun α ↦ Real.log (fε (z, α))) μ₂ := fun z hz ↦
    integrable_log_add_const (hf_meas.comp (measurable_const.prodMk measurable_id))
      (fun α ↦ hf_pos (z, α)) (hf_log z hz) hε
  have hmink := lintegral_ofReal_exp_integral_log_le μ₁ μ₂ hfε_meas
    (fun q ↦ add_pos (hf_pos q) hε) (fun α ↦ (hf_int₁ α).add (integrable_const _))
    (hae_S.mono fun z hzS ↦ hlog_fε z (carlesonSquare_subset_ball hzS))
    (by simpa only [hg_eq] using integrable_log_add_const hX_meas hX_pos hX_log_int hε)
  rw [Set.inter_eq_left.mpr carlesonSquare_subset_ball]
  calc (diskArea S)⁻¹ * ∫⁻ z in S, geomAvgWeight V z ∂diskArea
      = ∫⁻ z, geomAvgWeight V z ∂μ₁ := by
        dsimp [μ₁]; rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ ∫⁻ z, ENNReal.ofReal
          (Real.exp (∫ α, Real.log (fε (z, α)) ∂μ₂)) ∂μ₁ := by
        refine lintegral_mono_ae (hae_S.mono fun z hzS ↦ ?_)
        have hzb := carlesonSquare_subset_ball hzS
        have heq : (fun α ↦ Real.log (V α z).toReal) =ᵐ[μ₂]
            fun α ↦ Real.log (carlesonAvgFn V (z, α)) :=
          ae_Ico_restrict_Icc.mono fun α hα ↦ by
            dsimp [carlesonAvgFn]; rw [ite_eq_left ⟨hzb, hα⟩]
        rw [geomAvgWeight_of_mem_ball V hzb, integral_congr_ae heq]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (integral_mono (hf_log z hzb) (hlog_fε z hzb) fun α ↦
            Real.log_le_log (hf_pos (z, α)) (by dsimp [fε]; linarith)))
    _ ≤ ENNReal.ofReal (Real.exp (∫ α, Real.log (X α + ε) ∂μ₂)) := by
        simpa only [hg_eq] using hmink

private lemma carlesonSquare_geomAvgWeight_prod_le {p K L : ℝ} (hp : 1 < p) (hK : 0 < K)
    (hL0 : 0 ≤ L) {W : ℝ → ℂ → ℝ≥0∞} (hW_meas : Measurable (Function.uncurry W))
    (hBp : ∀ α ∈ Ico (0 : ℝ) 1, IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p (W α) ∧
      dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p (W α) ≤ ENNReal.ofReal K)
    (hosc : ∀ α ∈ Ico (0 : ℝ) 1, HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) L (W α))
    (hint_all : ∀ z ∈ ball (0 : ℂ) 1,
      IntegrableOn (fun α ↦ Real.log (W α z).toReal) (Icc (0 : ℝ) 1) volume)
    (a : ℝ) {len : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1) :
    ((diskArea (carlesonSquare a len))⁻¹ *
        ∫⁻ z in carlesonSquare a len ∩ ball (0 : ℂ) 1, geomAvgWeight W z ∂diskArea) *
      ((diskArea (carlesonSquare a len))⁻¹ *
        ∫⁻ ζ in carlesonSquare a len ∩ ball (0 : ℂ) 1,
          geomAvgWeight W ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≤
      ENNReal.ofReal (2 ^ p * Real.exp (18 * p * Real.log 2) * K) := by
  classical
  let S := carlesonSquare a len
  let μ₁ : Measure ℂ := (diskArea S)⁻¹ • diskArea.restrict S
  let μ₂ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hprob₂ : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hW_fin : ∀ α ∈ Ico (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1,
      0 < W α z ∧ W α z < ∞ :=
    fun α hα z hz ↦ (hasDyadicBddHypOscOnWith_iff.mp (hosc α hα)).2.1 z ⟨hz, hz⟩
  let W' : ℝ → ℂ → ℝ≥0∞ := fun α z ↦ W α z ^ (-1 / (p - 1))
  have hW'_osc : ∀ α ∈ Ico (0 : ℝ) 1,
      HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) (L / (p - 1)) (W' α) := fun α hα ↦ by
    have h := hasDyadicBddHypOscOnWith_rpow (hosc α hα) (-1 / (p - 1))
    rwa [abs_div, abs_neg, abs_one, abs_of_pos hp1, one_div_mul_eq_div] at h
  have hdual_int : ∀ α ∈ Ico (0 : ℝ) 1,
      ∫⁻ z in ball (0 : ℂ) 1, W' α z ∂diskArea < ∞ := fun α hα ↦ by
    have hw_pos : 0 < ∫⁻ z in ball (0 : ℂ) 1, W α z ∂diskArea :=
      lintegral_ball_pos_of_ae_pos hW_meas.of_uncurry_left
        ((ae_restrict_mem isOpen_ball.measurableSet).mono fun z hzb ↦ (hW_fin α hα z hzb).1)
    have hprod_le : (∫⁻ z in ball (0 : ℂ) 1, W α z ∂diskArea) *
        (∫⁻ z in ball (0 : ℂ) 1, W' α z ∂diskArea) ^ (p - 1) ≤ ENNReal.ofReal K := by
      refine le_trans ?_ (hBp α hα).2; rw [dyadicBekolleBonamiChar_def]
      refine le_iSup₂_of_le 0 0 (le_iSup_of_le one_pos ?_)
      rw [dyadicSquare_zero_zero, Set.inter_self, diskArea_ball, inv_one, one_mul, one_mul]
    by_contra! htop; rw [top_le_iff] at htop
    have hinf := hprod_le.trans_lt ENNReal.ofReal_lt_top
    rw [htop, ENNReal.top_rpow_of_pos hp1, ENNReal.mul_top hw_pos.ne'] at hinf
    exact lt_irrefl ∞ hinf
  obtain ⟨hf₁_meas, hf₁_pos, hf₁_int₁, hX₁_meas, hX₁_pos, hX₁_eq,
      c₁, hc₁_pos, hX₁_lo⟩ :=
    carlesonAvg_props a hlen0 hlen1 hL0 hW_meas hosc (fun α hα ↦ (hBp α hα).1.2.2.1)
  obtain ⟨hf₂_meas, hf₂_pos, hf₂_int₁, hX₂_meas, hX₂_pos, hX₂_eq,
      c₂, hc₂_pos, hX₂_lo_raw⟩ :=
    carlesonAvg_props a hlen0 hlen1 (div_nonneg hL0 hp1.le)
      (hW_meas.pow_const _) hW'_osc hdual_int
  let X₁ : ℝ → ℝ := fun α ↦ ∫ z, carlesonAvgFn W (z, α) ∂μ₁
  let X₂ : ℝ → ℝ := fun α ↦ ∫ z, carlesonAvgFn W' (z, α) ∂μ₁
  have hX₂_lo : ∀ α ∈ Ico (0 : ℝ) 1,
      Real.log c₂ - (1 / (p - 1)) * Real.log (W α 0).toReal ≤ Real.log (X₂ α) :=
    fun α hα ↦ by
      obtain ⟨hw0, hwtop⟩ := hW_fin α hα 0 (mem_ball_self one_pos)
      have hlog := hX₂_lo_raw α hα; dsimp only [W'] at hlog
      rw [← ENNReal.toReal_rpow, Real.log_rpow (ENNReal.toReal_pos hw0.ne' hwtop.ne)] at hlog
      conv_lhs at hlog => rw [neg_div, neg_mul, ← sub_eq_add_neg]
      exact hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hlogb_int, hlogb_le⟩ := integral_logb_enclosingDyadicLen_le a hlen0 hlen1
  let H : ℝ → ℝ := fun α ↦ p * Real.log 2 +
    2 * p * Real.log 2 * Real.logb 2 (enclosingDyadicLen α a len / len) + Real.log K
  have hH_int : Integrable H μ₂ :=
    ((integrable_const _).add (hlogb_int.const_mul _)).add (integrable_const _)
  have hprod_ub : ∀ α ∈ Ico (0 : ℝ) 1,
      Real.log (X₁ α) + (p - 1) * Real.log (X₂ α) ≤ H α := fun α hα ↦ by
    let m := enclosingDyadicGen α a len; let j := enclosingDyadicIdx α a len
    let Sd := dyadicSquare α m j
    have hsub_Sd : S ⊆ Sd := carlesonSquare_subset_enclosingDyadicSquare α a hlen1
    have hSd_pos : 0 < diskArea Sd := by
      dsimp [Sd]; rw [dyadicSquare_def]
      exact diskArea_carlesonSquare_pos (by positivity)
        (pow_le_one₀ (by positivity) (by norm_num))
    let R_α : ℝ := 2 * (enclosingDyadicLen α a len / len) ^ 2
    have hR_pos : 0 < R_α := by have := enclosingDyadicLen_pos α a len; positivity
    have hratio : (diskArea S)⁻¹ * diskArea Sd ≤ ENNReal.ofReal R_α := by
      have hS_ge : ENNReal.ofReal (len ^ 2) ≤ diskArea S := by
        rw [diskArea_carlesonSquare hlen0.le hlen1]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg len])
      have hSd_le : diskArea Sd ≤ ENNReal.ofReal (2 * enclosingDyadicLen α a len ^ 2) := by
        dsimp [Sd]; rw [dyadicSquare_def, diskArea_carlesonSquare (by positivity)
          (pow_le_one₀ (by positivity) (by norm_num)), ← enclosingDyadicLen_def]
        exact ENNReal.ofReal_le_ofReal (by
          nlinarith [enclosingDyadicLen_pos α a len, sq_nonneg (enclosingDyadicLen α a len)])
      refine (mul_le_mul' (ENNReal.inv_le_inv.mpr hS_ge) hSd_le).trans_eq ?_
      rw [← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hlen0),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp [R_α]; field_simp [hlen0.ne']
    have havg_sd : ∀ f : ℂ → ℝ≥0∞,
        (diskArea S)⁻¹ * ∫⁻ z in S, f z ∂diskArea ≤
          ENNReal.ofReal R_α *
            ((diskArea Sd)⁻¹ * ∫⁻ z in Sd ∩ ball (0 : ℂ) 1, f z ∂diskArea) := fun f ↦
      calc (diskArea S)⁻¹ * ∫⁻ z in S, f z ∂diskArea
          ≤ (diskArea S)⁻¹ * (diskArea Sd *
              ((diskArea Sd)⁻¹ * ∫⁻ z in Sd ∩ ball (0 : ℂ) 1, f z ∂diskArea)) := by
            rw [← mul_assoc (diskArea Sd),
              ENNReal.mul_inv_cancel hSd_pos.ne' (measure_lt_top _ _).ne, one_mul]
            exact mul_le_mul' le_rfl
              (lintegral_mono_set fun z hz ↦ ⟨hsub_Sd hz, carlesonSquare_subset_ball hz⟩)
        _ = ((diskArea S)⁻¹ * diskArea Sd) *
              ((diskArea Sd)⁻¹ * ∫⁻ z in Sd ∩ ball (0 : ℂ) 1, f z ∂diskArea) := by
            rw [mul_assoc]
        _ ≤ ENNReal.ofReal R_α *
              ((diskArea Sd)⁻¹ * ∫⁻ z in Sd ∩ ball (0 : ℂ) 1, f z ∂diskArea) :=
            mul_le_mul' hratio le_rfl
    have hchar_Sd : ((diskArea Sd)⁻¹ * ∫⁻ z in Sd ∩ ball (0 : ℂ) 1, W α z ∂diskArea) *
        ((diskArea Sd)⁻¹ *
          ∫⁻ ζ in Sd ∩ ball (0 : ℂ) 1, W' α ζ ∂diskArea) ^ (p - 1) ≤
        ENNReal.ofReal K := by
      refine le_trans ?_ (hBp α hα).2; rw [dyadicBekolleBonamiChar_def]
      exact le_iSup₂_of_le m j (le_iSup_of_le (enclosingDyadicIdx_lt_two_pow α a len) le_rfl)
    have hprod_enn : ENNReal.ofReal (X₁ α) * ENNReal.ofReal (X₂ α) ^ (p - 1) ≤
        ENNReal.ofReal (R_α ^ p * K) := by
      rw [hX₁_eq α hα, hX₂_eq α hα]
      refine (mul_rpow_prod_le hp1.le (havg_sd _) (havg_sd _)
        (mul_rpow_sub_one_eq_rpow (ENNReal.ofReal_pos.mpr hR_pos).ne'
          ENNReal.ofReal_ne_top).le hchar_Sd).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_pos hR_pos, ENNReal.ofReal_mul (by positivity)]
    have hX₁_p : 0 < X₁ α := hX₁_pos α; have hX₂_p : 0 < X₂ α := hX₂_pos α
    have hprod_real : X₁ α * X₂ α ^ (p - 1) ≤ R_α ^ p * K := by
      rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity),
        ENNReal.ofReal_mul hX₁_p.le, ← ENNReal.ofReal_rpow_of_pos hX₂_p]
    have hlog := Real.log_le_log (mul_pos hX₁_p (Real.rpow_pos_of_pos hX₂_p _)) hprod_real
    rw [Real.log_mul hX₁_p.ne' (Real.rpow_pos_of_pos hX₂_p _).ne',
      Real.log_rpow hX₂_p, Real.log_mul (Real.rpow_pos_of_pos hR_pos _).ne' hK.ne',
      Real.log_rpow hR_pos, show R_α = 2 * (enclosingDyadicLen α a len / len) ^ 2 from rfl,
      Real.log_mul two_ne_zero
        (sq_pos_of_pos (div_pos (enclosingDyadicLen_pos α a len) hlen0)).ne',
      Real.log_pow, Nat.cast_ofNat,
      show 2 * Real.log (enclosingDyadicLen α a len / len) =
        2 * Real.log 2 * Real.logb 2 (enclosingDyadicLen α a len / len) by
          rw [Real.logb]; field_simp [hlog2.ne']] at hlog
    refine hlog.trans_eq ?_; dsimp [H]; ring
  have hlog0 : Integrable (fun α ↦ Real.log (W α 0).toReal) μ₂ :=
    hint_all 0 (mem_ball_self one_pos)
  let L₁ : ℝ → ℝ := fun α ↦ Real.log c₁ + Real.log (W α 0).toReal
  let L₂ : ℝ → ℝ := fun α ↦ Real.log c₂ - (1 / (p - 1)) * Real.log (W α 0).toReal
  have hL₁_int : Integrable L₁ μ₂ := (integrable_const _).add hlog0
  have hL₂_int : Integrable L₂ μ₂ := (integrable_const _).sub (hlog0.const_mul _)
  have hsand_int : ∀ {X U₁ U₂ : ℝ → ℝ}, Measurable X →
      Integrable U₁ μ₂ → Integrable U₂ μ₂ →
      (∀ α ∈ Ico (0 : ℝ) 1, U₁ α ≤ Real.log (X α) ∧ Real.log (X α) ≤ U₂ α) →
      Integrable (fun α ↦ Real.log (X α)) μ₂ := fun {X U₁ U₂} hXm hU₁ hU₂ hbd ↦
    Integrable.mono' (hU₁.abs.add hU₂.abs) (Real.measurable_log.comp hXm).aestronglyMeasurable
      (ae_Ico_restrict_Icc.mono fun α hα ↦ by
        obtain ⟨hlo, hhi⟩ := hbd α hα; rw [Real.norm_eq_abs, Pi.add_apply]
        exact abs_le.mpr ⟨by linarith [neg_le_abs (U₁ α), abs_nonneg (U₂ α)],
          by linarith [le_abs_self (U₂ α), abs_nonneg (U₁ α)]⟩)
  have hlog_X₁_int : Integrable (fun α ↦ Real.log (X₁ α)) μ₂ :=
    hsand_int hX₁_meas hL₁_int (hH_int.sub (hL₂_int.const_mul (p - 1))) fun α hα ↦
      ⟨hX₁_lo α hα, by
        dsimp only [Pi.sub_apply]
        linarith [mul_le_mul_of_nonneg_left (hX₂_lo α hα) hp1.le, hprod_ub α hα]⟩
  have hlog_X₂_int : Integrable (fun α ↦ Real.log (X₂ α)) μ₂ :=
    hsand_int hX₂_meas hL₂_int ((hH_int.sub hL₁_int).div_const (p - 1)) fun α hα ↦
      ⟨hX₂_lo α hα, by
        dsimp only [Pi.div_apply, Pi.sub_apply]
        rw [le_div_iff₀ hp1, mul_comm]; linarith [hprod_ub α hα, hX₁_lo α hα]⟩
  have hlogW' : ∀ α ∈ Ico (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1,
      Real.log (W' α z).toReal = (-1 / (p - 1)) * Real.log (W α z).toReal :=
    fun α hα z hz ↦ by
      obtain ⟨h0, htop⟩ := hW_fin α hα z hz
      dsimp [W']; rw [← ENNReal.toReal_rpow, Real.log_rpow (ENNReal.toReal_pos h0.ne' htop.ne)]
  have hW'_log : ∀ z ∈ ball (0 : ℂ) 1,
      IntegrableOn (fun α ↦ Real.log (W' α z).toReal) (Icc (0 : ℝ) 1) volume := fun z hz ↦
    ((hint_all z hz).integrable.const_mul _).congr
      (ae_Ico_restrict_Icc.mono fun α hα ↦ (hlogW' α hα z hz).symm)
  have hgeom_W'_eq : ∀ z ∈ ball (0 : ℂ) 1,
      geomAvgWeight W z ^ (-1 / (p - 1)) = geomAvgWeight W' z := fun z hz ↦ by
    rw [geomAvgWeight_of_mem_ball W hz, geomAvgWeight_of_mem_ball W' hz,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      mul_comm _ (-1 / (p - 1)), ← integral_const_mul]
    exact congrArg (ENNReal.ofReal ∘ Real.exp)
      (integral_congr_ae (ae_Ico_restrict_Icc.mono fun α hα ↦ (hlogW' α hα z hz).symm))
  let LHS : ℝ≥0∞ :=
    ((diskArea S)⁻¹ * ∫⁻ z in S ∩ ball (0 : ℂ) 1, geomAvgWeight W z ∂diskArea) *
      ((diskArea S)⁻¹ * ∫⁻ ζ in S ∩ ball (0 : ℂ) 1,
        geomAvgWeight W ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)
  let F_n : ℕ → ℝ → ℝ := fun n α ↦
    Real.log (X₁ α + 1 / ((n : ℝ) + 1)) + (p - 1) * Real.log (X₂ α + 1 / ((n : ℝ) + 1))
  let F_lim : ℝ → ℝ := fun α ↦ Real.log (X₁ α) + (p - 1) * Real.log (X₂ α)
  have hLHS_seq :
      ∀ n : ℕ, LHS ≤ ENNReal.ofReal (Real.exp (∫ α, F_n n α ∂μ₂)) := fun n ↦ by
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hle₁ := carleson_geomAvg_le_exp_add hlen0 hlen1 hf₁_meas hf₁_pos hf₁_int₁
      hint_all hlog_X₁_int hε
    have hle₂ : (diskArea S)⁻¹ *
          ∫⁻ ζ in S ∩ ball (0 : ℂ) 1, geomAvgWeight W ζ ^ (-1 / (p - 1)) ∂diskArea ≤
        ENNReal.ofReal (Real.exp (∫ α, Real.log (X₂ α + 1 / ((n : ℝ) + 1)) ∂μ₂)) := by
      rw [setLIntegral_congr_fun (measurableSet_carlesonSquare.inter isOpen_ball.measurableSet)
        fun ζ hζ ↦ hgeom_W'_eq ζ hζ.2]
      exact carleson_geomAvg_le_exp_add hlen0 hlen1 hf₂_meas hf₂_pos hf₂_int₁
        hW'_log hlog_X₂_int hε
    refine (mul_le_mul' hle₁ (ENNReal.rpow_le_rpow hle₂ hp1.le)).trans_eq ?_
    have hi₁ := integrable_log_add_const hX₁_meas hX₁_pos hlog_X₁_int hε
    have hi₂ :=
      (integrable_log_add_const hX₂_meas hX₂_pos hlog_X₂_int hε).const_mul (p - 1)
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_comm _ (p - 1),
      ← integral_const_mul]
    dsimp only [X₁, X₂] at hi₁ hi₂ ⊢; rw [← integral_add hi₁ hi₂]
  let bound : ℝ → ℝ := fun α ↦ |Real.log (X₁ α)| + |Real.log (X₁ α + 1)| +
    (p - 1) * (|Real.log (X₂ α)| + |Real.log (X₂ α + 1)|)
  have hbound_int : Integrable bound μ₂ :=
    (hlog_X₁_int.abs.add
      (integrable_log_add_const hX₁_meas hX₁_pos hlog_X₁_int one_pos).abs).add
      ((hlog_X₂_int.abs.add (integrable_log_add_const
        hX₂_meas hX₂_pos hlog_X₂_int one_pos).abs).const_mul (p - 1))
  have hF_dom : ∀ n : ℕ, ∀ᵐ α ∂μ₂, ‖F_n n α‖ ≤ bound α := fun n ↦
    Eventually.of_forall fun α ↦ by
      have hmono : ∀ {Y : ℝ → ℝ}, (∀ x, 0 < Y x) →
          |Real.log (Y α + 1 / ((n : ℝ) + 1))| ≤ |Real.log (Y α)| + |Real.log (Y α + 1)| :=
        fun {Y} hYp ↦ by
          have hε_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hε_le1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith) (by positivity)
          have hlo := Real.log_le_log (hYp α) (by linarith : Y α ≤ Y α + 1 / ((n : ℝ) + 1))
          have hhi := Real.log_le_log (add_pos (hYp α) hε_pos)
            (by linarith : Y α + 1 / ((n : ℝ) + 1) ≤ Y α + 1)
          exact abs_le.mpr
            ⟨by linarith [neg_le_abs (Real.log (Y α)), abs_nonneg (Real.log (Y α + 1))],
            by linarith [le_abs_self (Real.log (Y α + 1)), abs_nonneg (Real.log (Y α))]⟩
      rw [Real.norm_eq_abs]
      refine ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hp1])).trans ?_
      have h1 := hmono hX₁_pos; have h2 := hmono hX₂_pos
      dsimp only [bound, X₁, X₂] at h1 h2 ⊢; nlinarith [hp1]
  have htend_int : Tendsto (fun n : ℕ ↦ ∫ α, F_n n α ∂μ₂) atTop
      (𝓝 (∫ α, F_lim α ∂μ₂)) :=
    tendsto_integral_of_dominated_convergence bound
      (fun n ↦ ((Real.measurable_log.comp (hX₁_meas.add measurable_const)).add
        ((Real.measurable_log.comp
          (hX₂_meas.add measurable_const)).const_mul _)).aestronglyMeasurable)
      hbound_int hF_dom (Eventually.of_forall fun α ↦ by
        have ht : ∀ {Y : ℝ → ℝ}, (∀ x, 0 < Y x) → Tendsto
            (fun n : ℕ ↦ Real.log (Y α + 1 / ((n : ℝ) + 1))) atTop
            (𝓝 (Real.log (Y α))) :=
          fun {Y} hYp ↦ (Real.continuousAt_log (hYp α).ne').tendsto.comp <| by
            simpa only [add_zero] using
              (tendsto_const_nhds (x := Y α)).add tendsto_one_div_add_atTop_nhds_zero_nat
        exact (ht hX₁_pos).add (tendsto_const_nhds.mul (ht hX₂_pos)))
  have hLHS_le : LHS ≤ ENNReal.ofReal (Real.exp (∫ α, F_lim α ∂μ₂)) :=
    ge_of_tendsto ((ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp
      htend_int) (Eventually.of_forall hLHS_seq)
  have hint_F_lim :
      ∫ α, F_lim α ∂μ₂ ≤ p * Real.log 2 + 18 * p * Real.log 2 + Real.log K := by
    refine (integral_mono_ae (hlog_X₁_int.add (hlog_X₂_int.const_mul (p - 1))) hH_int
      (ae_Ico_restrict_Icc.mono fun α hα ↦ hprod_ub α hα)).trans ?_
    have hint1 : Integrable (fun α ↦ p * Real.log 2 +
        2 * p * Real.log 2 * Real.logb 2 (enclosingDyadicLen α a len / len)) μ₂ :=
      (integrable_const _).add (hlogb_int.const_mul _)
    dsimp only [H]
    rw [integral_add hint1 (integrable_const _),
      integral_add (integrable_const _) (hlogb_int.const_mul _), integral_const, integral_const,
      Measure.real_def, hprob₂.measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
      smul_eq_mul, one_mul, integral_const_mul]
    nlinarith [mul_le_mul_of_nonneg_left hlogb_le (by positivity : 0 ≤ 2 * p * Real.log 2)]
  refine hLHS_le.trans (ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr hint_F_lim).trans_eq ?_))
  rw [Real.exp_add, Real.exp_add, Real.exp_log hK, mul_comm p (Real.log 2),
    ← Real.rpow_def_of_pos two_pos]

/-- **Geometric-mean averaging of rotated dyadic $B_p$ weights** (`1 < p`): if
`(W α)_{α ∈ [0, 1)}` is jointly measurable with uniform dyadic $B_p$ constant `K` and uniform
dyadic bounded hyperbolic oscillation constant `L`, and `α ↦ log (W α 0).toReal` is integrable
on `[0, 1]`, then `geomAvgWeight W` belongs to `B_p(ball 0 1)` with characteristic at most
`2 ^ p * Real.exp (18 * p * Real.log 2) * K` and satisfies continuous bounded hyperbolic
oscillation on `ball 0 1` with constant `L * (10 + 4 / Real.log 2)`. -/
theorem isBekolleBonamiBp_and_hasBddHypOscOn_geomAvgWeight {p K L : ℝ} (hp : 1 < p)
    (hK : 0 < K) (hL0 : 0 ≤ L) {W : ℝ → ℂ → ℝ≥0∞}
    (hW_meas : Measurable (Function.uncurry W))
    (hBp : ∀ α ∈ Ico (0 : ℝ) 1, IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p (W α) ∧
      dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p (W α) ≤ ENNReal.ofReal K)
    (hosc : ∀ α ∈ Ico (0 : ℝ) 1, HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) L (W α))
    (hlog0 : IntegrableOn (fun α ↦ Real.log (W α 0).toReal) (Icc (0 : ℝ) 1) volume) :
    IsBekolleBonamiBp (ball (0 : ℂ) 1) p (geomAvgWeight W) ∧
      bekolleBonamiChar (ball (0 : ℂ) 1) p (geomAvgWeight W) ≤
        ENNReal.ofReal (2 ^ p * Real.exp (18 * p * Real.log 2) * K) ∧
      HasBddHypOscOnWith (ball (0 : ℂ) 1) (L * (10 + 4 / Real.log 2)) (geomAvgWeight W) := by
  have hint_all : ∀ z ∈ ball (0 : ℂ) 1,
      IntegrableOn (fun α ↦ Real.log (W α z).toReal) (Icc (0 : ℝ) 1) volume :=
    fun z hz ↦ integrableOn_log_of_dyadicOsc hW_meas hosc hlog0 hz
  have hchar_le : bekolleBonamiChar (ball (0 : ℂ) 1) p (geomAvgWeight W) ≤
      ENNReal.ofReal (2 ^ p * Real.exp (18 * p * Real.log 2) * K) := by
    rw [bekolleBonamiChar_def]
    exact iSup₂_le fun a len ↦ iSup₂_le fun hlen0 hlen1 ↦
      carlesonSquare_geomAvgWeight_prod_le hp hK hL0 hW_meas hBp hosc hint_all a hlen0 hlen1
  have hint_ball : ∫⁻ z in ball (0 : ℂ) 1, geomAvgWeight W z ∂diskArea < ∞ := by
    have h01 := carlesonSquare_geomAvgWeight_prod_le hp hK hL0 hW_meas hBp hosc hint_all 0
      one_pos le_rfl
    rw [carlesonSquare_len_one, Set.inter_self, diskArea_ball, inv_one, one_mul, one_mul] at h01
    have hdual_pos : 0 < ∫⁻ z in ball (0 : ℂ) 1,
        geomAvgWeight W z ^ (-1 / (p - 1)) ∂diskArea :=
      lintegral_ball_pos_of_ae_pos ((measurable_geomAvgWeight hW_meas).pow_const _)
        (Eventually.of_forall fun z ↦
          let ⟨hpos, htop⟩ := geomAvgWeight_pos_and_lt_top W z
          ENNReal.rpow_pos hpos htop.ne)
    have hpow_ne0 : (∫⁻ z in ball (0 : ℂ) 1,
        geomAvgWeight W z ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≠ 0 := by
      rw [ne_eq, ENNReal.rpow_eq_zero_iff]
      rintro (⟨h0, _⟩ | ⟨_, hneg⟩); exacts [hdual_pos.ne' h0, by linarith [sub_pos.mpr hp]]
    have hlt := h01.trans_lt ENNReal.ofReal_lt_top
    by_contra! htop; rw [top_le_iff] at htop; rw [htop, ENNReal.top_mul hpow_ne0] at hlt
    exact lt_irrefl ∞ hlt
  refine ⟨⟨hp, Eventually.of_forall fun z ↦ geomAvgWeight_pos_and_lt_top W z,
      hint_ball, hchar_le.trans_lt ENNReal.ofReal_lt_top⟩, hchar_le,
    mul_nonneg hL0 (by positivity), fun z _ ↦ geomAvgWeight_pos_and_lt_top W z,
    fun z hz ζ hζ ↦ ?_⟩
  rw [log_toReal_geomAvgWeight W hz.1, log_toReal_geomAvgWeight W hζ.1]
  have havg := (integral_sub_le_of_dyadicHyperbolicDist
    (f := fun α w ↦ Real.log (W α w).toReal) hL0 hz.1 hζ.1 (hint_all z hz.1)
    (hint_all ζ hζ.1) fun α hα ↦ (hosc α hα).2.2 z hz ζ hζ).2
  simpa only [intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc] using havg

/-- **Geometric-mean averaging of rotated dyadic $B_p$ weights** (`1 < p`): if
`(W α)_{α ∈ [0, 1)}` is jointly measurable with uniform dyadic $B_p$ constant `K` and uniform
dyadic oscillation constant `L`, and `α ↦ log (W α 0).toReal` is integrable on `[0, 1]`, then
`geomAvgWeight W ∈ B_p(ball 0 1)` with `[geomAvgWeight W]_{B_p} ≤ 2^p exp(18 p log 2) K`. -/
theorem isBekolleBonamiBp_geomAvgWeight {p K L : ℝ} (hp : 1 < p) (hK : 0 < K) (hL0 : 0 ≤ L)
    {W : ℝ → ℂ → ℝ≥0∞} (hW_meas : Measurable (Function.uncurry W))
    (hBp : ∀ α ∈ Ico (0 : ℝ) 1, IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p (W α) ∧
      dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p (W α) ≤ ENNReal.ofReal K)
    (hosc : ∀ α ∈ Ico (0 : ℝ) 1, HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) L (W α))
    (hlog0 : IntegrableOn (fun α ↦ Real.log (W α 0).toReal) (Icc (0 : ℝ) 1) volume) :
    IsBekolleBonamiBp (ball (0 : ℂ) 1) p (geomAvgWeight W) ∧
      bekolleBonamiChar (ball (0 : ℂ) 1) p (geomAvgWeight W) ≤
        ENNReal.ofReal (2 ^ p * Real.exp (18 * p * Real.log 2) * K) :=
  let ⟨h1, h2, _⟩ :=
    isBekolleBonamiBp_and_hasBddHypOscOn_geomAvgWeight hp hK hL0 hW_meas hBp hosc hlog0
  ⟨h1, h2⟩

/-! ### 2. Uniform dyadic $B_p$ bound on dense dyadic domains -/

private lemma denseDyadicRestrict_neg_rpow_lintegral_le {Ω : Set ℂ}
    (hΩ : IsUnionOfTopHalves Ω) {r L : ℝ} (hr : 0 < r) {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w (diskArea.restrict Ω))
    (hw_osc : HasBddHypOscOnWith Ω L w) (α : ℝ) {n k : ℕ} (hk : k < 2 ^ n) :
    ∫⁻ z in dyadicSquare α n k ∩ denseDyadicDomain (1 / 18) α Ω,
        denseDyadicRestrict Ω w α z ^ (-r) ∂diskArea ≤
      18 * ∫⁻ u in dyadicSquare α n k ∩ Ω, w u ^ (-r) ∂diskArea := by
  classical
  let S := dyadicSquare α n k
  let G : Set (ℕ × ℕ) :=
    {p ∈ denseDyadicTiles (1 / 18) α Ω | dyadicTopHalf α (1 / 2) p.1 p.2 ⊆ S}
  have hset_eq : S ∩ denseDyadicDomain (1 / 18) α Ω =
      ⋃ p ∈ G, dyadicTopHalf α (1 / 2) p.1 p.2 := by
    ext z; simp only [S, G, mem_inter_iff, mem_denseDyadicDomain_iff, mem_iUnion, mem_sep_iff,
      exists_prop]
    exact ⟨fun ⟨hzS, p, hp, hzp⟩ ↦ ⟨p,
        ⟨hp, dyadicTopHalf_subset_dyadicSquare_of_nonempty hp.1 hk ⟨z, hzp, hzS⟩⟩, hzp⟩,
      fun ⟨p, ⟨hp, hsub⟩, hzp⟩ ↦ ⟨hsub hzp, p, hp, hzp⟩⟩
  have hdisj : G.PairwiseDisjoint (fun p : ℕ × ℕ ↦ dyadicTopHalf α (1 / 2) p.1 p.2) :=
    fun p hp q' hq' hpq ↦ Set.disjoint_left.mpr fun z hzp hzq ↦ by
      obtain ⟨h1, h2⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hp.1.1 hzp
      obtain ⟨h3, h4⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hq'.1.1 hzq
      exact hpq (Prod.ext (h1.trans h3.symm) (h2.trans h4.symm))
  have hmeas_T : ∀ p ∈ G, MeasurableSet (dyadicTopHalf α (1 / 2) p.1 p.2) := fun p _ ↦
    dyadicTopHalf_def α (1 / 2) p.1 p.2 ▸ measurableSet_carlesonTopHalf
  have htile_le : ∀ p ∈ G,
      ∫⁻ z in dyadicTopHalf α (1 / 2) p.1 p.2,
        denseDyadicRestrict Ω w α z ^ (-r) ∂diskArea ≤
      18 * ∫⁻ u in dyadicTopHalf α (1 / 2) p.1 p.2 ∩ Ω, w u ^ (-r) ∂diskArea :=
    fun p hp ↦ by
      let T := dyadicTopHalf α (1 / 2) p.1 p.2
      have hTO_null : NullMeasurableSet (T ∩ Ω) diskArea :=
        (hmeas_T p hp).nullMeasurableSet.inter (IsUnionOfTopHalves.nullMeasurableSet hΩ)
      have hTO_pos := tile_inter_diskArea_pos hp.1
      have hTO_top : diskArea (T ∩ Ω) ≠ ∞ := measure_ne_top _ _
      let A : ℝ≥0∞ := (diskArea (T ∩ Ω))⁻¹ * ∫⁻ u in T ∩ Ω, w u ∂diskArea
      obtain ⟨hA_pos, hA_top⟩ :=
        avg_pos_lt_top_of_osc (IsUnionOfTopHalves.nullMeasurableSet hΩ) hw_osc hp.1
      have hconst : ∫⁻ z in T, denseDyadicRestrict Ω w α z ^ (-r) ∂diskArea =
          A ^ (-r) * diskArea T := by
        rw [← setLIntegral_const T (A ^ (-r))]
        exact lintegral_congr_ae ((ae_restrict_mem (hmeas_T p hp)).mono fun z hz ↦ by
          dsimp only; rw [denseDyadicRestrict_eq_of_mem_tile hp.1 hz])
      have havg_neg : A ^ (-r) ≤
          (diskArea (T ∩ Ω))⁻¹ * ∫⁻ u in T ∩ Ω, w u ^ (-r) ∂diskArea := by
        let μ : Measure ℂ := (diskArea (T ∩ Ω))⁻¹ • diskArea.restrict (T ∩ Ω)
        have hprob : IsProbabilityMeasure μ := ⟨by
          dsimp [μ]; rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
            ENNReal.inv_mul_cancel hTO_pos.ne' hTO_top]⟩
        have hw_res : AEMeasurable w μ :=
          (hw_meas.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)).mono_ac
            Measure.smul_absolutelyContinuous
        have hconj : ((r + 1) / r).HolderConjugate (r + 1) :=
          Real.holderConjugate_iff.mpr
            ⟨(one_lt_div hr).mpr (by linarith), by field_simp [hr.ne']⟩
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
          (hw_res.pow_const (r / (r + 1))) (hw_res.pow_const (-r / (r + 1)))
        have hae_one :
            ∀ᵐ u ∂μ, (1 : ℝ≥0∞) = w u ^ (r / (r + 1)) * w u ^ (-r / (r + 1)) :=
          Measure.ae_smul_measure ((ae_restrict_mem₀ hTO_null).mono fun u ⟨huT, huΩ⟩ ↦ by
            have hub := (dyadicTopHalf_def α (1 / 2) p.1 p.2 ▸
              carlesonTopHalf_subset_carlesonSquare.trans carlesonSquare_subset_ball) huT
            obtain ⟨hwu0, hwutop⟩ := (hasBddHypOscOnWith_iff.mp hw_osc).2.1 u ⟨huΩ, hub⟩
            rw [← ENNReal.rpow_add _ _ hwu0.ne' hwutop.ne,
              show r / (r + 1) + -r / (r + 1) = 0 by ring, ENNReal.rpow_zero]) _
        simp only [Pi.mul_apply, ← ENNReal.rpow_mul] at hhold
        rw [show ∫⁻ u, w u ^ (r / (r + 1)) * w u ^ (-r / (r + 1)) ∂μ = 1 by
            rw [← lintegral_congr_ae hae_one, lintegral_const, hprob.measure_univ, mul_one],
          show r / (r + 1) * ((r + 1) / r) = 1 by field_simp [hr.ne'],
          show -r / (r + 1) * (r + 1) = -r by field_simp] at hhold
        simp_rw [ENNReal.rpow_one] at hhold
        have hpow := (ENNReal.rpow_le_rpow hhold (by positivity : (0 : ℝ) ≤ r + 1)).trans_eq
          (ENNReal.mul_rpow_of_nonneg _ _ (by positivity))
        rw [ENNReal.one_rpow, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show (1 / ((r + 1) / r)) * (r + 1) = r by field_simp,
          one_div_mul_cancel (by positivity : r + 1 ≠ 0), ENNReal.rpow_one] at hpow
        have hmul := mul_le_mul_right hpow (A ^ (-r))
        have hA_eq : A = ∫⁻ u, w u ∂μ := by
          dsimp [A, μ]; rw [lintegral_smul_measure, smul_eq_mul]
        rw [mul_one, ← hA_eq, ← mul_assoc, ENNReal.rpow_neg,
          ENNReal.inv_mul_cancel (ENNReal.rpow_pos hA_pos hA_top.ne).ne'
            (ENNReal.rpow_lt_top_of_nonneg hr.le hA_top.ne).ne,
          one_mul, ← ENNReal.rpow_neg] at hmul
        simpa only [μ, lintegral_smul_measure, smul_eq_mul] using hmul
      have h18 : diskArea T ≤ 18 * diskArea (T ∩ Ω) :=
        le_of_eq_of_le (by
          rw [← mul_assoc, show (18 : ℝ≥0∞) * ENNReal.ofReal (1 / 18) = 1 by
            rw [show (18 : ℝ≥0∞) = ENNReal.ofReal 18 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num)]; norm_num, one_mul])
          (mul_le_mul' le_rfl hp.1.2)
      rw [hconst]
      calc A ^ (-r) * diskArea T
          ≤ ((diskArea (T ∩ Ω))⁻¹ * ∫⁻ u in T ∩ Ω, w u ^ (-r) ∂diskArea) *
              (18 * diskArea (T ∩ Ω)) := mul_le_mul' havg_neg h18
        _ = 18 * ∫⁻ u in T ∩ Ω, w u ^ (-r) ∂diskArea := by
            rw [mul_left_comm _ 18, mul_right_comm (diskArea (T ∩ Ω))⁻¹,
              ENNReal.inv_mul_cancel hTO_pos.ne' hTO_top, one_mul]
  calc ∫⁻ z in S ∩ denseDyadicDomain (1 / 18) α Ω,
        denseDyadicRestrict Ω w α z ^ (-r) ∂diskArea
      = ∑' p : G, ∫⁻ z in dyadicTopHalf α (1 / 2) p.1.1 p.1.2,
          denseDyadicRestrict Ω w α z ^ (-r) ∂diskArea := by
        rw [hset_eq, lintegral_biUnion (Set.to_countable G) hmeas_T hdisj]
    _ ≤ ∑' p : G,
          18 * ∫⁻ u in dyadicTopHalf α (1 / 2) p.1.1 p.1.2 ∩ Ω, w u ^ (-r) ∂diskArea :=
        tsum_le_tsum fun p ↦ htile_le p.1 p.2
    _ = 18 * ∫⁻ u in ⋃ p ∈ G, (dyadicTopHalf α (1 / 2) p.1 p.2 ∩ Ω),
          w u ^ (-r) ∂diskArea := by
        rw [ENNReal.tsum_mul_left, lintegral_biUnion₀ (Set.to_countable G)
          (fun p hp ↦ (hmeas_T p hp).nullMeasurableSet.inter
            (IsUnionOfTopHalves.nullMeasurableSet hΩ))
          (fun p hp q' hq' hpq ↦ ((hdisj hp hq' hpq).mono Set.inter_subset_left
            Set.inter_subset_left).aedisjoint)]
    _ ≤ 18 * ∫⁻ u in S ∩ Ω, w u ^ (-r) ∂diskArea :=
        mul_le_mul' le_rfl (lintegral_mono_set (iUnion₂_subset fun p hp ↦
          Set.inter_subset_inter_left Ω hp.2))

/-- Uniform dyadic $B_{p, \mathcal{D}(\alpha), \Omega_\alpha}$ bound for
`(denseDyadicRestrict Ω w α) ^ q` (`1 < p`, `1 < q`). -/
theorem isDyadicBekolleBonamiBp_denseDyadicRestrict_rpow {Ω : Set ℂ}
    (hΩ : IsUnionOfTopHalves Ω) {p q L B : ℝ} (hp : 1 < p) (hq : 1 < q)
    {w : ℂ → ℝ≥0∞} (hw_meas : AEMeasurable w (diskArea.restrict Ω))
    (hw_osc : HasBddHypOscOnWith Ω L w)
    (hw_Bp : IsBekolleBonamiBp Ω p (fun z ↦ w z ^ q))
    (hB : bekolleBonamiChar Ω p (fun z ↦ w z ^ q) ≤ ENNReal.ofReal B) (α : ℝ) :
    IsDyadicBekolleBonamiBp α (denseDyadicDomain (1 / 18) α Ω) p
        (fun z ↦ denseDyadicRestrict Ω w α z ^ q) ∧
      dyadicBekolleBonamiChar α (denseDyadicDomain (1 / 18) α Ω) p
        (fun z ↦ denseDyadicRestrict Ω w α z ^ q) ≤ ENNReal.ofReal (18 ^ p * B) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; have hq0 : 0 < q := zero_lt_one.trans hq
  have hae_fin : ∀ᵐ z ∂diskArea.restrict (denseDyadicDomain (1 / 18) α Ω),
      0 < denseDyadicRestrict Ω w α z ^ q ∧ denseDyadicRestrict Ω w α z ^ q < ∞ :=
    (ae_restrict_mem
      (isUnionOfDyadicTopHalves_denseDyadicDomain (1 / 18) α Ω).measurableSet).mono
      fun z hzD ↦ by
        obtain ⟨t, ht, hzt⟩ := mem_denseDyadicDomain_iff.mp hzD
        have hfin := avg_pos_lt_top_of_osc (IsUnionOfTopHalves.nullMeasurableSet hΩ) hw_osc ht
        rw [← denseDyadicRestrict_eq_of_mem_tile ht hzt] at hfin
        exact ⟨ENNReal.rpow_pos hfin.1 hfin.2.ne,
          ENNReal.rpow_lt_top_of_nonneg hq0.le hfin.2.ne⟩
  have hint_fin :
      ∫⁻ z in denseDyadicDomain (1 / 18) α Ω, denseDyadicRestrict Ω w α z ^ q ∂diskArea < ∞ :=
    calc ∫⁻ z in denseDyadicDomain (1 / 18) α Ω, denseDyadicRestrict Ω w α z ^ q ∂diskArea
        = ∫⁻ z in dyadicSquare α 0 0 ∩ denseDyadicDomain (1 / 18) α Ω,
            denseDyadicRestrict Ω w α z ^ q ∂diskArea := by
          rw [Set.inter_eq_right.mpr (dyadicSquare_zero_zero α ▸
            (isUnionOfDyadicTopHalves_denseDyadicDomain (1 / 18) α Ω).subset_ball)]
      _ ≤ 18 * ∫⁻ u in dyadicSquare α 0 0 ∩ Ω, w u ^ q ∂diskArea :=
          denseDyadicRestrict_rpow_lintegral_le (IsUnionOfTopHalves.nullMeasurableSet hΩ)
            hq hw_meas α (by norm_num)
      _ ≤ 18 * ∫⁻ u in Ω, w u ^ q ∂diskArea :=
          mul_le_mul' le_rfl (lintegral_mono_set Set.inter_subset_right)
      _ < ∞ := ENNReal.mul_lt_top (by norm_num) (isBekolleBonamiBp_iff.mp hw_Bp).2.2.1
  have hchar_le : dyadicBekolleBonamiChar α (denseDyadicDomain (1 / 18) α Ω) p
      (fun z ↦ denseDyadicRestrict Ω w α z ^ q) ≤ ENNReal.ofReal (18 ^ p * B) := by
    rw [dyadicBekolleBonamiChar_def]; refine iSup₂_le fun n k ↦ iSup_le fun hk ↦ ?_
    let S := dyadicSquare α n k
    have h1 := denseDyadicRestrict_rpow_lintegral_le (IsUnionOfTopHalves.nullMeasurableSet hΩ)
      hq hw_meas α hk
    have h2 : ∫⁻ ζ in S ∩ denseDyadicDomain (1 / 18) α Ω,
        (denseDyadicRestrict Ω w α ζ ^ q) ^ (-1 / (p - 1)) ∂diskArea ≤
        18 * ∫⁻ u in S ∩ Ω, (w u ^ q) ^ (-1 / (p - 1)) ∂diskArea := by
      simp_rw [← ENNReal.rpow_mul, show q * (-1 / (p - 1)) = -(q / (p - 1)) by ring]
      exact denseDyadicRestrict_neg_rpow_lintegral_le hΩ (div_pos hq0 hp1) hw_meas hw_osc α hk
    have hchar_S : ((diskArea S)⁻¹ * ∫⁻ u in S ∩ Ω, w u ^ q ∂diskArea) *
        ((diskArea S)⁻¹ *
          ∫⁻ u in S ∩ Ω, (w u ^ q) ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≤
        ENNReal.ofReal B := by
      refine le_trans ?_ hB; dsimp only [S]; rw [dyadicSquare_def, bekolleBonamiChar_def]
      exact le_iSup₂_of_le (α + (k : ℝ) / (2 : ℝ) ^ n) ((2 : ℝ)⁻¹ ^ n) <|
        le_iSup₂_of_le (by positivity) (pow_le_one₀ (by positivity) (by norm_num)) le_rfl
    have h18_eq : (18 : ℝ≥0∞) * (18 : ℝ≥0∞) ^ (p - 1) = ENNReal.ofReal (18 ^ p) := by
      rw [mul_rpow_sub_one_eq_rpow (by norm_num) (by norm_num),
        show (18 : ℝ≥0∞) = ENNReal.ofReal 18 by norm_num,
        ENNReal.ofReal_rpow_of_pos (by norm_num)]
    refine (mul_rpow_prod_le hp1.le
      (by rw [mul_left_comm 18 (diskArea S)⁻¹]; exact mul_le_mul' le_rfl h1)
      (by rw [mul_left_comm 18 (diskArea S)⁻¹]; exact mul_le_mul' le_rfl h2)
      h18_eq.le hchar_S).trans_eq (ENNReal.ofReal_mul (by positivity)).symm
  exact ⟨⟨hp, hae_fin, hint_fin, hchar_le.trans_lt ENNReal.ofReal_lt_top⟩, hchar_le⟩

/-! ### 3. Main continuous $B_p$ and unified $B_{p,\Omega}$ extension characterizations -/

private lemma dyadicPowerExt_uniform_props {Ω : Set ℂ} (hΩ : IsUnionOfTopHalves Ω)
    (hΩ_ne : Ω.Nonempty) {p q L B : ℝ} (hp : 1 < p) (hq : 1 < q) {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w (diskArea.restrict Ω)) (hw_osc : HasBddHypOscOnWith Ω L w)
    (hw_Bp : IsBekolleBonamiBp Ω p (fun z ↦ w z ^ q))
    (hB : bekolleBonamiChar Ω p (fun z ↦ w z ^ q) ≤ ENNReal.ofReal B) :
    ∃ K_out L_out : ℝ, 0 < K_out ∧ 0 ≤ L_out ∧
      Measurable (fun x : ℝ × ℂ ↦
        dyadicPowerExt x.1 (denseDyadicDomain (1 / 18) x.1 Ω) p q
          (denseDyadicRestrict Ω w x.1) x.2) ∧
      ∀ α : ℝ,
        (∀ z ∈ denseDyadicDomain (1 / 18) α Ω,
          dyadicPowerExt α (denseDyadicDomain (1 / 18) α Ω) p q
              (denseDyadicRestrict Ω w α) z =
            denseDyadicRestrict Ω w α z) ∧
        IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p
          (dyadicPowerExt α (denseDyadicDomain (1 / 18) α Ω) p q
            (denseDyadicRestrict Ω w α)) ∧
        dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p
          (dyadicPowerExt α (denseDyadicDomain (1 / 18) α Ω) p q
            (denseDyadicRestrict Ω w α)) ≤
            ENNReal.ofReal K_out ∧
        HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) L_out
          (dyadicPowerExt α (denseDyadicDomain (1 / 18) α Ω) p q
            (denseDyadicRestrict Ω w α)) := by
  have hdense :=
    measurable_denseDyadicRestrict_prod (IsUnionOfTopHalves.nullMeasurableSet hΩ) hw_osc
  have hW_meas := measurable_dyadicPowerExt_prod (Ω := fun α ↦ denseDyadicDomain (1 / 18) α Ω)
    measurableSet_denseDyadicDomain_prod p q (w := denseDyadicRestrict Ω w) hdense
  let K_out := max 1 (dyadicPowerExtCharBound p q (18 ^ p * B) (7 * L))
  let L_out := dyadicPowerExtOscBound p q (18 ^ p * B) (7 * L)
  have hres : ∀ α : ℝ,
      let W_α :=
        dyadicPowerExt α (denseDyadicDomain (1 / 18) α Ω) p q (denseDyadicRestrict Ω w α)
      (∀ z ∈ denseDyadicDomain (1 / 18) α Ω, W_α z = denseDyadicRestrict Ω w α z) ∧
        IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p W_α ∧
        dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p W_α ≤ ENNReal.ofReal K_out ∧
        HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) L_out W_α := fun α ↦ by
    have hBp_α :=
      isDyadicBekolleBonamiBp_denseDyadicRestrict_rpow hΩ hp hq hw_meas hw_osc hw_Bp hB α
    have h := dyadicPowerExt_extension (isUnionOfDyadicTopHalves_denseDyadicDomain (1 / 18) α Ω)
      (diskArea_denseDyadicDomain_pos hΩ hΩ_ne α) hp hq hdense.of_uncurry_left
      (hasDyadicBddHypOscOnWith_denseDyadicRestrict hΩ hw_osc α) hBp_α.1 hBp_α.2
    exact ⟨h.1, h.2.1, h.2.2.1.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)), h.2.2.2.1⟩
  exact ⟨K_out, L_out, zero_lt_one.trans_le (le_max_left _ _), (hres 0).2.2.2.1, hW_meas, hres⟩

private lemma bp_extension_of_sandwich {W₀ W_ext : ℂ → ℝ≥0∞} {p M : ℝ} (hM : 0 ≤ M)
    (hW₀_Bp : IsBekolleBonamiBp (ball (0 : ℂ) 1) p W₀)
    (hW₀_osc : HasBddHypOscOn (ball (0 : ℂ) 1) W₀)
    (hsand : ∀ z : ℂ, ENNReal.ofReal (Real.exp (-M)) * W₀ z ≤ W_ext z ∧
      W_ext z ≤ ENNReal.ofReal (Real.exp M) * W₀ z) :
    IsBekolleBonamiBp (ball (0 : ℂ) 1) p W_ext ∧ HasBddHypOscOn (ball (0 : ℂ) 1) W_ext := by
  have hp := hW₀_Bp.1; have hp1 : 0 < p - 1 := sub_pos.mpr hp; have hW₀_fin := hW₀_Bp.2.1
  have hsand_fin : ∀ {z}, 0 < W₀ z → W₀ z < ∞ → 0 < W_ext z ∧ W_ext z < ∞ :=
    fun {z} h0 htop ↦
      ⟨(ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' h0.ne').trans_le
        (hsand z).1, (hsand z).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htop)⟩
  have hchar_le : bekolleBonamiChar (ball (0 : ℂ) 1) p W_ext ≤
      ENNReal.ofReal (Real.exp (2 * M)) * bekolleBonamiChar (ball (0 : ℂ) 1) p W₀ := by
    rw [bekolleBonamiChar_def]; refine iSup₂_le fun a len ↦ iSup₂_le fun hlen0 hlen1 ↦ ?_
    let S := carlesonSquare a len
    have h1 : ∫⁻ z in S ∩ ball (0 : ℂ) 1, W_ext z ∂diskArea ≤
        ENNReal.ofReal (Real.exp M) * ∫⁻ z in S ∩ ball (0 : ℂ) 1, W₀ z ∂diskArea :=
      (lintegral_mono fun z ↦ (hsand z).2).trans_eq
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    have h2 : ∫⁻ z in S ∩ ball (0 : ℂ) 1, W_ext z ^ (-1 / (p - 1)) ∂diskArea ≤
        ENNReal.ofReal (Real.exp (M / (p - 1))) *
          ∫⁻ z in S ∩ ball (0 : ℂ) 1, W₀ z ^ (-1 / (p - 1)) ∂diskArea := by
      refine (lintegral_mono_ae ?_).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      filter_upwards [ae_mono (Measure.restrict_mono Set.inter_subset_right le_rfl) hW₀_fin] with
        z ⟨_, htop⟩
      have hpow : W_ext z ^ (-1 / (p - 1)) ≤
          (ENNReal.ofReal (Real.exp (-M)) * W₀ z) ^ (-1 / (p - 1)) := by
        rw [show (-1 : ℝ) / (p - 1) = -(1 / (p - 1)) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (hsand z).1 (by positivity))
      refine hpow.trans_eq ?_
      rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top htop.ne,
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
        show (-M) * (-1 / (p - 1)) = M / (p - 1) by ring]
    have hchar_S : ((diskArea S)⁻¹ * ∫⁻ z in S ∩ ball (0 : ℂ) 1, W₀ z ∂diskArea) *
        ((diskArea S)⁻¹ *
          ∫⁻ ζ in S ∩ ball (0 : ℂ) 1, W₀ ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≤
        bekolleBonamiChar (ball (0 : ℂ) 1) p W₀ := by
      rw [bekolleBonamiChar_def]
      exact le_iSup₂_of_le a len (le_iSup₂_of_le hlen0 hlen1 le_rfl)
    refine mul_rpow_prod_le hp1.le
      (by rw [mul_left_comm _ (diskArea S)⁻¹]; exact mul_le_mul' le_rfl h1)
      (by rw [mul_left_comm _ (diskArea S)⁻¹]; exact mul_le_mul' le_rfl h2) ?_ hchar_S
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, div_mul_cancel₀ _ hp1.ne',
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, show M + M = 2 * M by ring]
  refine ⟨⟨hp, hW₀_fin.mono fun z ⟨h0, htop⟩ ↦ hsand_fin h0 htop,
      ((lintegral_mono fun z ↦ (hsand z).2).trans_eq
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW₀_Bp.2.2.1),
      hchar_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW₀_Bp.2.2.2)⟩, ?_⟩
  obtain ⟨L₀, _, hW₀_pt, hW₀_osc⟩ := hW₀_osc
  refine ⟨L₀ + 2 * M, by linarith, fun z hz ↦ hsand_fin (hW₀_pt z hz).1 (hW₀_pt z hz).2,
    fun z hz ζ hζ ↦ ?_⟩
  have hlog_diff : ∀ u ∈ ball (0 : ℂ) 1,
      |Real.log (W_ext u).toReal - Real.log (W₀ u).toReal| ≤ M := fun u hu ↦
    let ⟨h0, htop⟩ := hW₀_pt u ⟨hu, hu⟩; let ⟨he0, hetop⟩ := hsand_fin h0 htop
    abs_log_sub_le_of_sand he0 hetop h0 htop (hsand u).1 (hsand u).2
  have hz_d := hlog_diff z hz.1; have hζ_d := hlog_diff ζ hζ.1
  rw [abs_sub_comm (Real.log (W_ext ζ).toReal)] at hζ_d
  nlinarith [abs_sub_le (Real.log (W_ext z).toReal) (Real.log (W₀ z).toReal)
      (Real.log (W_ext ζ).toReal),
    abs_sub_le (Real.log (W₀ z).toReal) (Real.log (W₀ ζ).toReal)
      (Real.log (W_ext ζ).toReal),
    hW₀_osc z hz ζ hζ, TauCeti.hyperbolicDist_nonneg z ζ]

/-- **Constructive forward continuous $B_{p,\Omega}$ extension theorem** (`1 < p < ∞`): if `Ω`
is a nonempty union of Carleson `1 / 2`-top halves, `1 < p`, `1 < q`, `w` is
`diskArea.restrict Ω`-a.e.-measurable with bounded hyperbolic oscillation on `Ω`, and
`w ^ q ∈ B_{p,\Omega}`, then there exists a global `diskArea`-a.e.-measurable weight
`W ∈ B_p(ball 0 1)` with bounded hyperbolic oscillation on `ball 0 1` agreeing pointwise with `w`
on `Ω`. -/
theorem isBekolleBonamiBp_extension {Ω : Set ℂ} (hΩ : IsUnionOfTopHalves Ω)
    (hΩ_ne : Ω.Nonempty) {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w (diskArea.restrict Ω)) (hw_osc : HasBddHypOscOn Ω w)
    (hw_Bp : IsBekolleBonamiBp Ω p (fun z ↦ w z ^ q)) :
    ∃ W : ℂ → ℝ≥0∞, AEMeasurable W diskArea ∧
      IsBekolleBonamiBp (ball (0 : ℂ) 1) p W ∧
      HasBddHypOscOn (ball (0 : ℂ) 1) W ∧ ∀ z ∈ Ω, W z = w z := by
  obtain ⟨L, hwL⟩ := hw_osc
  have hL0 : 0 ≤ L := (hasBddHypOscOnWith_iff.mp hwL).1
  set B : ℝ := (bekolleBonamiChar Ω p (fun z ↦ w z ^ q)).toReal
  have hB_le : bekolleBonamiChar Ω p (fun z ↦ w z ^ q) ≤ ENNReal.ofReal B := by
    rw [ENNReal.ofReal_toReal (isBekolleBonamiBp_iff.mp hw_Bp).2.2.2.ne]
  obtain ⟨K_out, L_out, hK_pos, hL_out0, hW_meas, hα_ext⟩ :=
    dyadicPowerExt_uniform_props hΩ hΩ_ne hp hq hw_meas hwL hw_Bp hB_le
  let W : ℝ → ℂ → ℝ≥0∞ := fun α ↦
    dyadicPowerExt α (denseDyadicDomain (1 / 18) α Ω) p q (denseDyadicRestrict Ω w α)
  have hW_uncurry : Measurable (Function.uncurry W) := hW_meas
  have htop_of_mem : ∀ z ∈ Ω, ∃ a len : ℝ, 0 < len ∧ len ≤ 1 ∧
      z ∈ carlesonTopHalf (1 / 2) a len ∧ carlesonTopHalf (1 / 2) a len ⊆ Ω :=
    fun z hzΩ ↦ by
      rcases isUnionOfTopHalves_iff.mp hΩ with ⟨S, hS, hΩ_union⟩
      have hzu : z ∈ ⋃ p ∈ S, carlesonTopHalf (1 / 2) p.1 p.2 := hΩ_union ▸ hzΩ
      simp only [Set.mem_iUnion, exists_prop] at hzu
      obtain ⟨⟨a, len⟩, hpS, hzT⟩ := hzu
      exact ⟨a, len, (hS _ hpS).1, (hS _ hpS).2, hzT, hΩ_union.symm ▸
        Set.subset_biUnion_of_mem (u := fun p ↦ carlesonTopHalf (1 / 2) p.1 p.2) hpS⟩
  have hlog0_int : IntegrableOn (fun α ↦ Real.log (W α 0).toReal) (Icc (0 : ℝ) 1) volume := by
    obtain ⟨ζ₀, hζ₀Ω⟩ := hΩ_ne
    obtain ⟨a₀, len₀, hlen₀0, hlen₀1, hζ₀T, hT₀_sub⟩ := htop_of_mem ζ₀ hζ₀Ω
    have hζ₀b := IsUnionOfTopHalves.subset_ball hΩ hζ₀Ω
    set R₀ : ℝ := 9 + 18 * Real.pi + TauCeti.hyperbolicDist ζ₀ 0
    set C₀_bd : ℝ := |Real.log (w ζ₀).toReal| + L * (1 + 6 + (9 + 18 * Real.pi)) +
      L_out * (1 + 2 * R₀ / Real.log 2 + 2)
    refine Integrable.mono' (integrableOn_const (C := C₀_bd) (hs := by simp))
      (Real.measurable_log.comp (ENNReal.measurable_toReal.comp
        hW_uncurry.of_uncurry_right)).aestronglyMeasurable (ae_of_all _ fun α ↦ ?_)
    obtain ⟨_, _, _, hanc⟩ :=
      exists_finite_topHalf_anchors_hitting_denseDyadicTiles
        (by norm_num : (1 / 18 : ℝ) ≤ 1 / 18) α a₀ hlen₀0 hlen₀1
    obtain ⟨z_α, _, hzαD, hdist⟩ := hanc Ω hT₀_sub
    have hzαb := (isUnionOfDyadicTopHalves_denseDyadicDomain (1 / 18) α Ω).subset_ball hzαD
    have hdz0 : TauCeti.hyperbolicDist z_α 0 ≤ R₀ :=
      (TauCeti.hyperbolicDist_triangle hzαb (mem_ball_self one_pos) hζ₀b).trans
        (add_le_add (hdist ζ₀ hζ₀T) le_rfl)
    have h1_lo : 1 / (2 * Real.exp (2 * R₀)) ≤ 1 - ‖z_α‖ := by
      simpa using one_sub_norm_le_of_hyperbolicDist hzαb (mem_ball_self one_pos) hdz0
    have hgen_le : (dyadicGen z_α : ℝ) ≤ (2 * R₀ + Real.log 2) / Real.log 2 := by
      have hlog := Real.log_le_log (by positivity) (h1_lo.trans (dyadicGen_radial_spec hzαb).2)
      rw [one_div, Real.log_inv, Real.log_mul two_ne_zero (Real.exp_pos _).ne',
        Real.log_exp, Real.log_pow, Real.log_inv] at hlog
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]; linarith
    have hosc_α := (hα_ext α).2.2.2.2.2 0 ⟨mem_ball_self one_pos, mem_ball_self one_pos⟩
      z_α ⟨hzαb, hzαb⟩
    rw [dyadicHyperbolicDist_comm α 0 z_α, dyadicHyperbolicDist_zero_right] at hosc_α
    have hanc_log := denseDyadicRestrict_log_diff_anchor
      hΩ hwL hzαD ⟨hζ₀Ω, hζ₀b⟩ (hdist ζ₀ hζ₀T)
    rw [← (hα_ext α).1 z_α hzαD] at hanc_log
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 1 + (dyadicGen z_α : ℝ) ≤ 1 + 2 * R₀ / Real.log 2 + 2 := by
      rw [show (2 * R₀ + Real.log 2) / Real.log 2 = 2 * R₀ / Real.log 2 + 1 by
        field_simp [hlog2.ne']] at hgen_le; linarith
    have := mul_le_mul_of_nonneg_left h1 hL_out0; rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (Real.log (W α 0).toReal) (Real.log (W α z_α).toReal),
      abs_sub_abs_le_abs_sub (Real.log (W α z_α).toReal) (Real.log (w ζ₀).toReal)]
  set W₀ := geomAvgWeight W
  obtain ⟨hW₀_Bp, _, hW₀_osc⟩ :=
    isBekolleBonamiBp_and_hasBddHypOscOn_geomAvgWeight hp hK_pos hL_out0 hW_uncurry
      (fun α _ ↦ ⟨(hα_ext α).2.1, (hα_ext α).2.2.1⟩) (fun α _ ↦ (hα_ext α).2.2.2) hlog0_int
  set R_anc : ℝ := 9 + 18 * Real.pi
  set M_anc : ℝ := L * (1 + 6 + R_anc) +
    L_out * (1 + Real.logb 2 (4 * Real.exp (4 * (1 + R_anc) + 2 * R_anc)) + 9)
  have hM_anc0 : 0 ≤ M_anc := by
    have : 0 ≤ Real.logb 2 (4 * Real.exp (4 * (1 + R_anc) + 2 * R_anc)) :=
      Real.logb_nonneg (by norm_num) (by
        linarith [Real.one_le_exp
          (by dsimp [R_anc]; positivity : 0 ≤ 4 * (1 + R_anc) + 2 * R_anc)])
    dsimp [M_anc]; positivity
  have hanc_cmp : ∀ z ∈ Ω, |Real.log (W₀ z).toReal - Real.log (w z).toReal| ≤ M_anc :=
    fun z hzΩ ↦ by
      have hzb := IsUnionOfTopHalves.subset_ball hΩ hzΩ
      obtain ⟨a, len, hlen0, hlen1, hzT, hT_sub⟩ := htop_of_mem z hzΩ
      let L_P : ℝ := Real.exp (4 * (1 + R_anc)) * (1 - ‖z‖)
      let len_ball : ℝ := min 1 (2 * L_P); let a_ball : ℝ := argTurn z - len_ball / 2
      have hlen_ball0 : 0 < len_ball :=
        lt_min one_pos (by have := sub_pos.mpr (mem_ball_zero_iff.mp hzb); positivity)
      obtain ⟨hpred_int, hpred_le⟩ :=
        integral_logb_enclosingDyadicLen_le a_ball hlen_ball0 (min_le_left _ _)
      have hlogW_int :=
        integrableOn_log_of_dyadicOsc hW_uncurry (fun α _ ↦ (hα_ext α).2.2.2) hlog0_int hzb
      let C_const : ℝ := L * (1 + 6 + R_anc) +
        L_out * (1 + Real.logb 2 (4 * Real.exp (4 * (1 + R_anc) + 2 * R_anc)))
      have hpt_bd : ∀ α : ℝ, |Real.log (W α z).toReal - Real.log (w z).toReal| ≤
          C_const + L_out * Real.logb 2 (enclosingDyadicLen α a_ball len_ball / len_ball) :=
        fun α ↦ by
          obtain ⟨_, _, _, hanc⟩ :=
            exists_finite_topHalf_anchors_hitting_denseDyadicTiles
              (by norm_num : (1 / 18 : ℝ) ≤ 1 / 18) α a hlen0 hlen1
          obtain ⟨z_α, _, hzαD, hdist⟩ := hanc Ω hT_sub
          have hzαb := (isUnionOfDyadicTopHalves_denseDyadicDomain (1 / 18) α Ω).subset_ball hzαD
          have h1 := (hα_ext α).2.2.2.2.2 z ⟨hzb, hzb⟩ z_α ⟨hzαb, hzαb⟩
          have h2 := denseDyadicRestrict_log_diff_anchor hΩ hwL hzαD ⟨hzΩ, hzb⟩ (hdist z hzT)
          rw [← (hα_ext α).1 z_α hzαD] at h2
          have h3 := dyadicHyperbolicDist_le_logb_enclosing hzb hzαb (by positivity)
            (TauCeti.hyperbolicDist_comm z_α z ▸ hdist z hzT) α
          have htri := (abs_sub_le (Real.log (W α z).toReal) (Real.log (W α z_α).toReal)
            (Real.log (w z).toReal)).trans (add_le_add h1 h2)
          have hmul := mul_le_mul_of_nonneg_left (by
            linarith : 1 + dyadicHyperbolicDist α z z_α ≤
              1 + Real.logb 2 (4 * Real.exp (4 * (1 + R_anc) + 2 * R_anc)) +
                Real.logb 2 (enclosingDyadicLen α a_ball len_ball / len_ball)) hL_out0
          dsimp [C_const]; linarith
      have hlog_eq : Real.log (W₀ z).toReal - Real.log (w z).toReal =
          ∫ α in Icc (0 : ℝ) 1, (Real.log (W α z).toReal - Real.log (w z).toReal) := by
        rw [log_toReal_geomAvgWeight W hzb,
          integral_sub hlogW_int (integrableOn_const (hs := by simp)),
          setIntegral_const, Measure.real_def, Real.volume_Icc]; norm_num
      calc |Real.log (W₀ z).toReal - Real.log (w z).toReal|
          = ‖∫ α in Icc (0 : ℝ) 1,
              (Real.log (W α z).toReal - Real.log (w z).toReal)‖ := by
            rw [hlog_eq, Real.norm_eq_abs]
        _ ≤ ∫ α in Icc (0 : ℝ) 1, |Real.log (W α z).toReal - Real.log (w z).toReal| :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ α in Icc (0 : ℝ) 1, (C_const +
              L_out * Real.logb 2 (enclosingDyadicLen α a_ball len_ball / len_ball)) :=
            integral_mono_ae (hlogW_int.sub (integrableOn_const (hs := by simp))).abs
              ((integrableOn_const (hs := by simp)).add (hpred_int.const_mul _))
              (ae_of_all _ hpt_bd)
        _ ≤ M_anc := by
            rw [integral_add (integrable_const _) (hpred_int.const_mul _),
              setIntegral_const, Measure.real_def, Real.volume_Icc, integral_const_mul]
            norm_num; have := mul_le_mul_of_nonneg_left hpred_le hL_out0
            dsimp [C_const, M_anc]; linarith
  classical
  let W_ext : ℂ → ℝ≥0∞ := fun z ↦ if z ∈ Ω then w z else W₀ z
  have hW_ext_meas : AEMeasurable W_ext diskArea := by
    let Ω₀ := toMeasurable diskArea Ω
    have hΩ₀_meas : MeasurableSet Ω₀ := measurableSet_toMeasurable diskArea Ω
    have hΩ₀_ae : Ω₀ =ᵐ[diskArea] Ω :=
      (IsUnionOfTopHalves.nullMeasurableSet hΩ).toMeasurable_ae_eq
    let W_aux : ℂ → ℝ≥0∞ := fun z ↦ if z ∈ Ω₀ then hw_meas.mk w z else W₀ z
    have haux_meas : Measurable W_aux :=
      Measurable.ite hΩ₀_meas hw_meas.measurable_mk (measurable_geomAvgWeight hW_uncurry)
    have hmk_ae : ∀ᵐ z ∂diskArea, z ∈ Ω₀ → w z = hw_meas.mk w z :=
      (ae_restrict_iff' hΩ₀_meas).mp
        ((Measure.restrict_congr_set hΩ₀_ae).symm ▸ hw_meas.ae_eq_mk)
    refine haux_meas.aemeasurable.congr ?_
    filter_upwards [hΩ₀_ae, hmk_ae] with z hz_set hzw
    by_cases hzΩ₀ : z ∈ Ω₀
    · have hzΩ : z ∈ Ω := hz_set.mp hzΩ₀; simp [W_aux, W_ext, hzΩ₀, hzΩ, hzw hzΩ₀]
    · have hzΩ : z ∉ Ω := by rwa [← hz_set]
      simp [W_aux, W_ext, hzΩ₀, hzΩ]
  have hsand : ∀ z : ℂ, ENNReal.ofReal (Real.exp (-M_anc)) * W₀ z ≤ W_ext z ∧
      W_ext z ≤ ENNReal.ofReal (Real.exp M_anc) * W₀ z := fun z ↦ by
    by_cases hzΩ : z ∈ Ω
    · simp only [W_ext, hzΩ, ↓reduceIte]
      obtain ⟨hw0, hwtop⟩ :=
        (hasBddHypOscOnWith_iff.mp hwL).2.1 z ⟨hzΩ, IsUnionOfTopHalves.subset_ball hΩ hzΩ⟩
      obtain ⟨hW0, hWtop⟩ := geomAvgWeight_pos_and_lt_top W z
      exact ennreal_sand_of_abs_log_sub_le hw0 hwtop hW0 hWtop
        (abs_sub_comm (Real.log (W₀ z).toReal) _ ▸ hanc_cmp z hzΩ)
    · simp only [W_ext, hzΩ, ↓reduceIte]
      exact ⟨mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hM_anc0))),
        le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hM_anc0))⟩
  obtain ⟨hW_ext_Bp, hW_ext_osc⟩ :=
    bp_extension_of_sandwich hM_anc0 hW₀_Bp ⟨_, hW₀_osc⟩ hsand
  exact ⟨W_ext, hW_ext_meas, hW_ext_Bp, hW_ext_osc, fun z hz ↦ by simp [W_ext, hz]⟩

/-- **Continuous $B_{p,\Omega}$ extension characterization** (`1 < p < ∞`, `\label{thm:extBp}`):
for any union `Ω` of Carleson `1 / 2`-top halves and any `diskArea.restrict Ω`-a.e.-measurable
weight `w` of bounded hyperbolic oscillation on `Ω`, there exists `q > 1` with
`w ^ q ∈ B_{p,\Omega}` if and only if `w` agrees `diskArea.restrict Ω`-a.e. with a global
`B_p(ball 0 1)` weight `W` of bounded hyperbolic oscillation. -/
theorem isBekolleBonamiBp_extension_iff {Ω : Set ℂ} (hΩ : IsUnionOfTopHalves Ω)
    {p : ℝ} (hp : 1 < p) {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w (diskArea.restrict Ω)) (hw_osc : HasBddHypOscOn Ω w) :
    (∃ q : ℝ, 1 < q ∧ IsBekolleBonamiBp Ω p (fun z ↦ w z ^ q)) ↔
      ∃ W : ℂ → ℝ≥0∞, AEMeasurable W diskArea ∧
        IsBekolleBonamiBp (ball (0 : ℂ) 1) p W ∧
        HasBddHypOscOn (ball (0 : ℂ) 1) W ∧ W =ᵐ[diskArea.restrict Ω] w := by
  constructor
  · rintro ⟨q, hq, hw_Bp⟩
    by_cases hΩ_ne : Ω.Nonempty
    · obtain ⟨W, hW_meas, hW_Bp, hW_osc, hW_eq⟩ :=
        isBekolleBonamiBp_extension hΩ hΩ_ne hp hq hw_meas hw_osc hw_Bp
      exact ⟨W, hW_meas, hW_Bp, hW_osc,
        (ae_restrict_mem₀ (IsUnionOfTopHalves.nullMeasurableSet hΩ)).mono fun z hz ↦ hW_eq z hz⟩
    · have hΩ_mt : Ω = ∅ := Set.not_nonempty_iff_eq_empty.mp hΩ_ne
      refine ⟨fun _ ↦ 1, aemeasurable_const,
        (isBekolleBonami_of_one_lt_iff hp).mp (isBekolleBonami_const_one (ball 0 1) hp.le),
        hasBddHypOscOn_const_one (ball (0 : ℂ) 1), ?_⟩
      subst hΩ_mt; simp [Filter.EventuallyEq, Filter.eventually_bot]
  · rintro ⟨W, hW_meas, hW_Bp, hW_osc, hw_eq⟩
    obtain ⟨q, hq, hres⟩ := IsBekolleBonami.exists_rpow_restrict_of_ae_eq hW_meas
      ((isBekolleBonami_of_one_lt_iff hp).mpr hW_Bp)
      (hW_osc.hasAEBddHypOscOn isOpen_ball.measurableSet) hw_eq
    exact ⟨q, hq, (isBekolleBonami_of_one_lt_iff hp).mp hres⟩

/-- **Unified continuous $B_{p,\Omega}$ extension characterization** (`1 ≤ p < ∞`,
`\label{theo:main1}`, `\label{thm:continuous-bp-extension}`(i)): for any union `Ω` of Carleson
`1 / 2`-top halves, any `1 ≤ p`, and any `diskArea.restrict Ω`-a.e.-measurable weight `w` of
bounded hyperbolic oscillation on `Ω`, there exists `q > 1` with `w ^ q ∈ B_{p,\Omega}` if
and only if `w` agrees `diskArea.restrict Ω`-a.e. with a global `B_p(ball 0 1)` weight `W` of
bounded hyperbolic oscillation. -/
theorem isBekolleBonami_extension_iff {Ω : Set ℂ} (hΩ : IsUnionOfTopHalves Ω)
    {p : ℝ} (hp : 1 ≤ p) {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w (diskArea.restrict Ω)) (hw_osc : HasBddHypOscOn Ω w) :
    (∃ q : ℝ, 1 < q ∧ IsBekolleBonami Ω p (fun z ↦ w z ^ q)) ↔
      ∃ W : ℂ → ℝ≥0∞, AEMeasurable W diskArea ∧
        IsBekolleBonami (ball (0 : ℂ) 1) p W ∧
        HasBddHypOscOn (ball (0 : ℂ) 1) W ∧ W =ᵐ[diskArea.restrict Ω] w := by
  rcases eq_or_lt_of_le hp with rfl | hplt
  · simpa only [isBekolleBonami_one_iff] using isBekolleBonamiB1_extension_iff hΩ hw_meas hw_osc
  · simpa only [isBekolleBonami_of_one_lt_iff hplt] using
      isBekolleBonamiBp_extension_iff hΩ hplt hw_meas hw_osc

/-! ### 4. Non-vacuity and negative non-tautology witnesses -/

private lemma isUnionOfTopHalves_ball : IsUnionOfTopHalves (ball (0 : ℂ) 1) := by
  rw [isUnionOfTopHalves_iff_exists_centers]
  exact ⟨ball (0 : ℂ) 1, Subset.rfl, le_antisymm (fun z hz ↦ mem_iUnion₂.mpr
    ⟨z, hz, mem_carlesonTopHalf_pointArc hz⟩) (iUnion₂_subset fun _ _ ↦
      carlesonTopHalf_subset_carlesonSquare.trans carlesonSquare_subset_ball)⟩

/-- Positive non-vacuity witness: on the nonempty union of top halves `ball 0 1`, the constant
weight `1` satisfies all hypotheses and both sides of `isBekolleBonami_extension_iff` for every
`1 ≤ p`. -/
private lemma isBekolleBonami_extension_const_one_witness {p : ℝ} (hp : 1 ≤ p) :
    IsUnionOfTopHalves (ball (0 : ℂ) 1) ∧ (ball (0 : ℂ) 1).Nonempty ∧
      AEMeasurable (fun _ : ℂ ↦ (1 : ℝ≥0∞)) (diskArea.restrict (ball (0 : ℂ) 1)) ∧
      HasBddHypOscOn (ball (0 : ℂ) 1) (fun _ ↦ 1) ∧
      (∃ q : ℝ, 1 < q ∧
        IsBekolleBonami (ball (0 : ℂ) 1) p (fun _ ↦ (1 : ℝ≥0∞) ^ q)) ∧
      (∃ W : ℂ → ℝ≥0∞, AEMeasurable W diskArea ∧
        IsBekolleBonami (ball (0 : ℂ) 1) p W ∧
        HasBddHypOscOn (ball (0 : ℂ) 1) W ∧
        W =ᵐ[diskArea.restrict (ball (0 : ℂ) 1)] fun _ ↦ 1) :=
  ⟨isUnionOfTopHalves_ball, ⟨0, mem_ball_self one_pos⟩, aemeasurable_const,
    hasBddHypOscOn_const_one (ball (0 : ℂ) 1),
    ⟨2, one_lt_two, by simpa using isBekolleBonami_const_one (ball (0 : ℂ) 1) hp⟩,
    ⟨fun _ ↦ 1, aemeasurable_const, isBekolleBonami_const_one (ball (0 : ℂ) 1) hp,
      hasBddHypOscOn_const_one (ball (0 : ℂ) 1), EventuallyEq.rfl⟩⟩

private lemma diskArea_ball_of_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    diskArea (ball (0 : ℂ) r) = ENNReal.ofReal (r ^ 2) := by
  rw [diskArea_def, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball,
    Set.inter_eq_left.mpr (ball_subset_ball hr1), _root_.Complex.volume_ball,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, mul_left_comm,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), inv_mul_cancel₀ Real.pi_ne_zero,
    ENNReal.ofReal_one, mul_one, ENNReal.ofReal_pow hr0]

private lemma lintegral_exp_inv_sq_rpow_eq_top {q : ℝ} (hq : 0 < q) :
    ∫⁻ z in ball (0 : ℂ) 1,
        ENNReal.ofReal (Real.exp ((1 - ‖z‖) ^ (-2 : ℤ))) ^ q ∂diskArea = ∞ := by
  let w : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp ((1 - ‖z‖) ^ (-2 : ℤ)))
  by_contra! hne
  obtain ⟨N, hN⟩ := exists_nat_gt (∫⁻ z in ball (0 : ℂ) 1, w z ^ q ∂diskArea).toReal
  obtain ⟨M, hM⟩ := exists_nat_gt ((N : ℝ) / q)
  let δ : ℝ := 1 / ((M : ℝ) + 2)
  have hδ0 : 0 < δ := by positivity
  let E : Set ℂ := ball (0 : ℂ) 1 \ ball (0 : ℂ) (1 - δ)
  have hE_area : ENNReal.ofReal δ ≤ diskArea E := by
    have hδ1 : δ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    rw [measure_sdiff (ball_subset_ball (by linarith)) measurableSet_ball.nullMeasurableSet
        (measure_ne_top _ _), diskArea_ball, diskArea_ball_of_le_one (by linarith) (by linarith),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (by rw [show 1 - (1 - δ) ^ 2 = δ * (2 - δ) by ring]; nlinarith)
  have hpt : ∀ z ∈ E, ENNReal.ofReal (Real.exp (q * ((M : ℝ) + 2) ^ 2)) ≤ w z ^ q :=
    fun z hz ↦ by
      have hsub_pos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz.1)
      have hpow : ((M : ℝ) + 2) ^ 2 ≤ (1 - ‖z‖) ^ (-2 : ℤ) := by
        rw [← show δ ^ (-2 : ℤ) = ((M : ℝ) + 2) ^ 2 by
            dsimp [δ]; rw [zpow_neg, zpow_two]; field_simp,
          zpow_neg, zpow_neg, inv_le_inv₀ (by positivity) (by positivity)]
        exact zpow_le_zpow_left₀ (by norm_num) hsub_pos.le
          (by linarith [not_lt.mp (mem_ball_zero_iff.not.mp hz.2)])
      dsimp [w]; rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm _ q]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow hq.le))
  have hle : (N : ℝ≥0∞) ≤ ∫⁻ z in ball (0 : ℂ) 1, w z ^ q ∂diskArea := calc
    (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := by simp
    _ ≤ ENNReal.ofReal (Real.exp (q * ((M : ℝ) + 2) ^ 2) * δ) := ENNReal.ofReal_le_ofReal (by
          have := (div_lt_iff₀' hq).mp hM
          have hexp := Real.add_one_le_exp (q * ((M : ℝ) + 2) ^ 2)
          exact (show (N : ℝ) ≤ q * ((M : ℝ) + 2) by nlinarith).trans (by
            rw [show q * ((M : ℝ) + 2) = q * ((M : ℝ) + 2) ^ 2 * δ by dsimp [δ]; field_simp]
            exact mul_le_mul_of_nonneg_right (by linarith) hδ0.le))
    _ = ENNReal.ofReal (Real.exp (q * ((M : ℝ) + 2) ^ 2)) * ENNReal.ofReal δ :=
        ENNReal.ofReal_mul (Real.exp_pos _).le
    _ ≤ ENNReal.ofReal (Real.exp (q * ((M : ℝ) + 2) ^ 2)) * diskArea E :=
        mul_le_mul' le_rfl hE_area
    _ = ∫⁻ _ in E, ENNReal.ofReal (Real.exp (q * ((M : ℝ) + 2) ^ 2)) ∂diskArea :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ z in E, w z ^ q ∂diskArea :=
        setLIntegral_mono_ae' (measurableSet_ball.diff measurableSet_ball) (ae_of_all _ hpt)
    _ ≤ ∫⁻ z in ball (0 : ℂ) 1, w z ^ q ∂diskArea := lintegral_mono_set Set.sdiff_subset
  have hto := ENNReal.toReal_mono hne hle; rw [ENNReal.toReal_natCast] at hto; linarith

/-- Negative non-tautology witness: on `ball 0 1`, the super-exponential radial weight
`z ↦ ENNReal.ofReal (Real.exp ((1 - ‖z‖) ^ (-2 : ℤ)))` fails bounded hyperbolic oscillation
and every `q > 0` fails `B_p` integrability, so neither side of
`isBekolleBonami_extension_iff` holds for any `1 ≤ p`. -/
theorem not_isBekolleBonami_extension_exp_inv_sq :
    let w : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp ((1 - ‖z‖) ^ (-2 : ℤ)))
    ¬ HasBddHypOscOn (ball (0 : ℂ) 1) w ∧
      ∀ {p : ℝ}, 1 ≤ p →
        (¬ ∃ q : ℝ, 1 < q ∧ IsBekolleBonami (ball (0 : ℂ) 1) p (fun z ↦ w z ^ q)) ∧
        (¬ ∃ W : ℂ → ℝ≥0∞, IsBekolleBonami (ball (0 : ℂ) 1) p W ∧
          HasBddHypOscOn (ball (0 : ℂ) 1) W ∧
          W =ᵐ[diskArea.restrict (ball (0 : ℂ) 1)] w) := by
  intro w
  have hint_top : ∀ {p q : ℝ}, 1 ≤ p → 0 < q →
      ¬ IsBekolleBonami (ball (0 : ℂ) 1) p (fun z ↦ w z ^ q) := fun {p q} hp hq hB ↦ by
    have hlt : ∫⁻ z in ball (0 : ℂ) 1, w z ^ q ∂diskArea < ∞ := by
      rcases eq_or_lt_of_le hp with rfl | hplt
      · exact (isBekolleBonami_one_iff.mp hB).2.1
      · exact ((isBekolleBonami_of_one_lt_iff hplt).mp hB).2.2.1
    exact hlt.ne (lintegral_exp_inv_sq_rpow_eq_top hq)
  refine ⟨not_hasBddHypOscOn_exp_inv_sq, fun {p} hp ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, hB⟩; exact hint_top hp (zero_lt_one.trans hq) hB
  · rintro ⟨W, hW_B, _, hw_eq⟩
    have hlt : ∫⁻ z in ball (0 : ℂ) 1, W z ∂diskArea < ∞ := by
      rcases eq_or_lt_of_le hp with rfl | hplt
      · exact (isBekolleBonami_one_iff.mp hW_B).2.1
      · exact ((isBekolleBonami_of_one_lt_iff hplt).mp hW_B).2.2.1
    rw [lintegral_congr_ae hw_eq, show w = fun z ↦ w z ^ (1 : ℝ) by ext z; simp] at hlt
    exact hlt.ne (lintegral_exp_inv_sq_rpow_eq_top one_pos)

end PaperLib.Analysis.Complex.BekolleBonami
