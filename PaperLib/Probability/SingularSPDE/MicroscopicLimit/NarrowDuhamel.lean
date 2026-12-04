module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.NarrowNuEnv
public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.NarrowMartingale

import PaperLib.Probability.SingularSPDE.WholeLineSHE.DuhamelCutoff
import PaperLib.Probability.SingularSPDE.WholeLineSHE.DuhamelMollify
import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.NarrowWedgeExistence
import PaperLib.Probability.SingularSPDE.WholeLineSHE.TrotterIntegrand
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshFubini
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMoments
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WholeLineMartingale

/-!
# Narrow-Wedge Mollified Duhamel Identities

Establishes the positive-time mollified Duhamel representation (`duhamel_nw_zero_mollified_of_env`)
and mild-solution mollified identity (`mild_nw_mollified_of_mild`) under $L^1$/$L^2$ envelopes.
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff BoundedContinuousFunction

namespace ProbabilityTheory.MicroscopicLimit

section NarrowDuhamelSection

private lemma sq_setIntegral_Icc_le' {A M : ℝ} (hA : 0 < A) {f : ℝ → ℝ} (hf : Continuous f)
    (hbd : ∫ y in Icc (-A) A, f y ^ 2 ≤ M) :
    (∫ y in Icc (-A) A, f y) ^ 2 ≤ (2 * A) * M := by
  have hintf : IntegrableOn (fun y ↦ f y ^ 2) (Icc (-A) A) :=
    (hf.pow 2).continuousOn.integrableOn_Icc
  have hsq : (∫ y in Icc (-A) A, f y) ^ 2 ≤
      (volume.restrict (Icc (-A) A)).real Set.univ * ∫ y in Icc (-A) A, f y ^ 2 :=
    sq_integral_le_mul_integral_sq hf.aestronglyMeasurable hintf
  have hvol : (volume.restrict (Icc (-A) A)).real Set.univ = 2 * A := by
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), show A - -A = 2 * A by ring]
  rw [hvol] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_left hbd (by linarith))

theorem memLp_lineSpatialPairing_of_exp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → C(ℝ, ℝ)} (hFm : Measurable F) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hFbd : ∀ y : ℝ, MemLp (fun om ↦ F om y) 2 μ ∧ ∫ om, (F om y) ^ 2 ∂μ ≤ M * Real.exp (c * |y|))
    {φ : ℝ → ℝ} (hφc : Continuous φ) (hsupp : HasCompactSupport φ) :
    MemLp (fun om ↦ lineSpatialPairing (F om) φ) 2 μ := by
  obtain ⟨R, hR_pos, hR0⟩ := exists_support_radius hsupp
  obtain ⟨B, hB⟩ := hφc.bounded_above_of_compact_support hsupp
  let B0 : ℝ := max B 0
  let M' : ℝ := M * Real.exp (c * R)
  have hM' : 0 ≤ M' := by dsimp only [M']; positivity
  have hmeas_p : Measurable (fun p : ℝ × Ω ↦ F p.2 p.1 * φ p.1) :=
    ((continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
      ((hFm.comp measurable_snd).prodMk measurable_fst)).mul (hφc.measurable.comp measurable_fst)
  have hpair_eq : ∀ om, lineSpatialPairing (F om) φ = ∫ y in Icc (-R) R, F om y * φ y :=
    fun om ↦ by
      rw [lineSpatialPairing_def, ← integral_indicator measurableSet_Icc]
      congr 1; ext y
      by_cases hy : y ∈ Icc (-R) R
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy, hR0 y (lt_of_not_ge fun h ↦ hy (abs_le.mp h)), mul_zero]
  have hmeas : Measurable (fun om ↦ lineSpatialPairing (F om) φ) := by
    have heq : (fun om ↦ lineSpatialPairing (F om) φ) = fun om ↦ ∫ y,
        ((Icc (-R) R ×ˢ (univ : Set Ω)).indicator
          fun p : ℝ × Ω ↦ F p.2 p.1 * φ p.1) (y, om) := by
      ext om; rw [hpair_eq om, ← integral_indicator measurableSet_Icc]
      congr 1; ext y; by_cases hy : y ∈ Icc (-R) R <;> simp [hy]
    rw [heq]
    exact (hmeas_p.indicator (measurableSet_Icc.prod MeasurableSet.univ)).stronglyMeasurable
      |>.integral_prod_left'.measurable
  have hlint : ∫⁻ om, ENNReal.ofReal ((lineSpatialPairing (F om) φ) ^ 2) ∂μ ≤
      ENNReal.ofReal ((2 * R) ^ 2 * B0 ^ 2 * M') := by
    have hpt : ∀ om, ENNReal.ofReal ((lineSpatialPairing (F om) φ) ^ 2) ≤
        ENNReal.ofReal ((2 * R) * B0 ^ 2) *
          ∫⁻ y in Icc (-R) R, ENNReal.ofReal ((F om y) ^ 2) := fun om ↦ by
      rw [hpair_eq om]
      have hsq1 : (∫ y in Icc (-R) R, F om y * φ y) ^ 2 ≤
          (2 * R) * (B0 ^ 2 * ∫ y in Icc (-R) R, (F om y) ^ 2) :=
        sq_setIntegral_Icc_le' (by linarith : 0 < R) ((F om).continuous.mul hφc) (M :=
          B0 ^ 2 * ∫ y in Icc (-R) R, (F om y) ^ 2) (by
          rw [← integral_const_mul]
          refine setIntegral_mono_on
            (((F om).continuous.mul hφc).pow 2).continuousOn.integrableOn_Icc
            (((F om).continuous.pow 2).continuousOn.integrableOn_Icc.const_mul _)
            measurableSet_Icc fun y _ ↦ ?_
          have hφ_le : |φ y| ≤ B0 := (by simpa [Real.norm_eq_abs] using hB y : |φ y| ≤ B).trans
            (le_max_left _ _)
          have hφ_sq : φ y ^ 2 ≤ B0 ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hφ_le 2
          calc (F om y * φ y) ^ 2 = φ y ^ 2 * (F om y) ^ 2 := by ring
            _ ≤ B0 ^ 2 * (F om y) ^ 2 := mul_le_mul_of_nonneg_right hφ_sq (sq_nonneg _))
      have hint_F : Integrable (fun y ↦ (F om y) ^ 2) (volume.restrict (Icc (-R) R)) :=
        ((F om).continuous.pow 2).continuousOn.integrableOn_Icc
      rw [← ofReal_integral_eq_lintegral_ofReal hint_F (.of_forall fun _ ↦ sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    have hsw : AEMeasurable
        (Function.uncurry fun (om : Ω) (y : ℝ) ↦ ENNReal.ofReal ((F om y) ^ 2))
        (μ.prod (volume.restrict (Icc (-R) R))) :=
      ((((continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
        ((hFm.comp measurable_fst).prodMk measurable_snd)).pow_const 2).ennreal_ofReal).aemeasurable
    calc ∫⁻ om, ENNReal.ofReal ((lineSpatialPairing (F om) φ) ^ 2) ∂μ
        ≤ ∫⁻ om, (ENNReal.ofReal ((2 * R) * B0 ^ 2) *
            ∫⁻ y in Icc (-R) R, ENNReal.ofReal ((F om y) ^ 2)) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal ((2 * R) * B0 ^ 2) *
            ∫⁻ om, (∫⁻ y in Icc (-R) R, ENNReal.ofReal ((F om y) ^ 2)) ∂μ :=
          lintegral_const_mul _ (Measurable.lintegral_prod_left
            (((continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
              ((hFm.comp measurable_snd).prodMk measurable_fst)).pow_const 2 |>.ennreal_ofReal))
      _ = ENNReal.ofReal ((2 * R) * B0 ^ 2) *
            ∫⁻ y in Icc (-R) R, ∫⁻ om, ENNReal.ofReal ((F om y) ^ 2) ∂μ := by
          congr 1; exact lintegral_lintegral_swap hsw
      _ ≤ ENNReal.ofReal ((2 * R) * B0 ^ 2) * ∫⁻ _ in Icc (-R) R, ENNReal.ofReal M' := by
          refine mul_le_mul_of_nonneg_left
            (setLIntegral_mono' (measurableSet_Icc (α := ℝ)) fun y hy ↦ ?_) zero_le
          rw [← ofReal_integral_eq_lintegral_ofReal (hFbd y).1.integrable_sq
            (.of_forall fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal ((hFbd y).2.trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (abs_le.mpr hy) hc)) hM))
      _ = ENNReal.ofReal ((2 * R) ^ 2 * B0 ^ 2 * M') := by
          rw [setLIntegral_const, Real.volume_Icc, show R - -R = 2 * R by ring,
            ← ENNReal.ofReal_mul hM', ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  exact memLp_two_of_lintegral_sq_le hmeas.aestronglyMeasurable
    (hlint.trans_lt ENNReal.ofReal_lt_top)

private lemma duhamel_nw_init_L1_of_env {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T α M₀ κ M₁ : ℝ} (hα : 0 < α) (hM₀ : 0 ≤ M₀) (hκ : 0 ≤ κ) (hM₁ : 0 ≤ M₁)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ_meas : Measurable Z)
    (hZ_pt : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧
      ∫ om, (Z om s y) ^ 2 ∂μ ≤ M₀ * s.1⁻¹ * Real.exp (2 * κ * |y|))
    (hZ_L1 : ∀ (s : Ioc (0 : ℝ) T),
      (∀ y : ℝ, Integrable (fun om ↦ |Z om s y|) μ) ∧
      Integrable (fun y : ℝ ↦ ∫ om, |Z om s y| ∂μ) ∧
      ∫ y : ℝ, ∫ om, |Z om s y| ∂μ ≤ M₁)
    (hZ_trace : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ ↦ if h : t ∈ Ioc (0 : ℝ) T then
          ∫ om, (lineSpatialPairing (Z om ⟨t, h⟩) φ - φ 0) ^ 2 ∂μ else 0) (𝓝[>] 0) (𝓝 0))
    (t : Ioc (0 : ℝ) T) (x δ : ℝ) (hδ : 0 < δ) :
    let aseq : ℕ → ℝ := fun n ↦ t.1 / ((n : ℝ) + 2)
    have ha_pos : ∀ n, 0 < aseq n := fun n ↦ by
      have : 0 < t.1 := t.2.1; dsimp only [aseq]; positivity
    have ha_lt : ∀ n, aseq n < t.1 := fun n ↦ by
      have : 0 < t.1 := t.2.1; dsimp only [aseq]; rw [div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
    Tendsto (fun n ↦ ∫ om,
      |(∫ y, Z om ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.2.2⟩ y *
          lineHeatKernel α (t.1 + δ - aseq n) (x - y)) -
        lineHeatKernel α (t.1 + δ) x| ∂μ) atTop (𝓝 0) := by
  intro aseq ha_pos ha_lt
  have ht_pos : 0 < t.1 := t.2.1
  have ha_tend : Tendsto aseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hbdd_L1 : ∀ (s : Ioc (0 : ℝ) T) {g : ℝ → ℝ} {B : ℝ} (_hB : 0 ≤ B),
      Measurable g → (∀ y, |g y| ≤ B) →
      Integrable (Function.uncurry fun (y : ℝ) (om : Ω) ↦ Z om s y * g y)
        ((volume : Measure ℝ).prod μ) ∧
      ∫ om, |∫ y, Z om s y * g y| ∂μ ≤ B * M₁ := fun s g B hB hgm hgB ↦ by
    have hsL1 := hZ_L1 s
    have hmeas_p : Measurable (Function.uncurry fun (y : ℝ) (om : Ω) ↦ Z om s y * g y) :=
      ((continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
        ((((continuous_eval_const s).measurable.comp hZ_meas).comp measurable_snd).prodMk
          measurable_fst)).mul (hgm.comp measurable_fst)
    have hlint : ∫⁻ q : ℝ × Ω, ENNReal.ofReal ‖Z q.2 s q.1 * g q.1‖
        ∂((volume : Measure ℝ).prod μ) ≤ ENNReal.ofReal (B * M₁) := by
      have hm' : AEMeasurable (fun q : ℝ × Ω ↦ ENNReal.ofReal ‖Z q.2 s q.1 * g q.1‖)
          ((volume : Measure ℝ).prod μ) := hmeas_p.norm.ennreal_ofReal.aemeasurable
      rw [lintegral_prod _ hm']
      have hinner : ∀ y : ℝ, ∫⁻ om, ENNReal.ofReal ‖Z om s y * g y‖ ∂μ ≤
          ENNReal.ofReal (B * ∫ om, |Z om s y| ∂μ) := fun y ↦ by
        have hint_om : Integrable (fun om ↦ |Z om s y| * |g y|) μ := (hsL1.1 y).mul_const |g y|
        have heq : (fun om ↦ ENNReal.ofReal ‖Z om s y * g y‖) =
            fun om ↦ ENNReal.ofReal (|Z om s y| * |g y|) := by
          ext om; rw [Real.norm_eq_abs, abs_mul]
        rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_om (.of_forall fun _ ↦ by positivity),
          integral_mul_const]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (∫ om, |Z om s y| ∂μ) * |g y|
            ≤ (∫ om, |Z om s y| ∂μ) * B :=
              mul_le_mul_of_nonneg_left (hgB y) (integral_nonneg fun _ ↦ abs_nonneg _)
          _ = B * ∫ om, |Z om s y| ∂μ := by ring
      calc ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ‖Z om s y * g y‖ ∂μ
          ≤ ∫⁻ y : ℝ, ENNReal.ofReal (B * ∫ om, |Z om s y| ∂μ) := lintegral_mono hinner
        _ = ENNReal.ofReal (B * ∫ y, ∫ om, |Z om s y| ∂μ) := by
            rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal
              (hsL1.2.1.const_mul B)
              (.of_forall fun y ↦ mul_nonneg hB (integral_nonneg fun _ ↦ abs_nonneg _))]
        _ ≤ ENNReal.ofReal (B * M₁) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsL1.2.2 hB)
    have hint : Integrable (Function.uncurry fun (y : ℝ) (om : Ω) ↦ Z om s y * g y)
        ((volume : Measure ℝ).prod μ) := by
      refine ⟨hmeas_p.aestronglyMeasurable, ?_⟩
      rw [← hasFiniteIntegral_norm_iff,
        hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ norm_nonneg _)]
      exact hlint.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hint, ?_⟩
    calc ∫ om, |∫ y, Z om s y * g y| ∂μ
        ≤ ∫ om, (∫ y, |Z om s y * g y|) ∂μ :=
          integral_mono hint.integral_prod_right.abs hint.abs.integral_prod_right
            fun _ ↦ abs_integral_le_integral_abs
      _ = ∫ y, ∫ om, |Z om s y * g y| ∂μ := (integral_integral_swap hint.abs).symm
      _ ≤ ∫ y, B * ∫ om, |Z om s y| ∂μ := by
          refine integral_mono hint.abs.integral_prod_left (hsL1.2.1.const_mul B) fun y ↦ ?_
          have heq : (fun om ↦ |Z om s y * g y|) = fun om ↦ |Z om s y| * |g y| := by
            ext om; exact abs_mul _ _
          rw [heq, integral_mul_const]
          calc (∫ om, |Z om s y| ∂μ) * |g y|
              ≤ (∫ om, |Z om s y| ∂μ) * B :=
                mul_le_mul_of_nonneg_left (hgB y) (integral_nonneg fun _ ↦ abs_nonneg _)
            _ = B * ∫ om, |Z om s y| ∂μ := by ring
      _ = B * ∫ y, ∫ om, |Z om s y| ∂μ := integral_const_mul _ _
      _ ≤ B * M₁ := mul_le_mul_of_nonneg_left hsL1.2.2 hB
  let pref : ℝ := M₁ * (2 * Real.pi * α * (t.1 + δ)) ^ (-(1 / 2 : ℝ))
  have hexp_tend : Tendsto
      (fun R : ℝ ↦ pref * Real.exp (-((R - |x|) ^ 2) / (2 * α * (t.1 + δ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ (R - |x|) ^ 2 / (2 * α * (t.1 + δ))) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_id.atTop_add tendsto_const_nhds)).atTop_div_const (by positivity)
    have h2 : Tendsto (fun R : ℝ ↦ Real.exp (-((R - |x|) ^ 2) / (2 * α * (t.1 + δ))))
        atTop (𝓝 0) := by
      have := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
      refine this.congr fun R ↦ ?_; dsimp only [Function.comp_apply]; rw [neg_div]
    simpa using h2.const_mul pref
  obtain ⟨R, hR_ge1, hR_ge_x, hR_eps⟩ : ∃ R : ℝ, 1 ≤ R ∧ |x| + 1 ≤ R ∧
      pref * Real.exp (-((R - |x|) ^ 2) / (2 * α * (t.1 + δ))) < ε / 3 := by
    have hev1 : ∀ᶠ R : ℝ in atTop, 1 ≤ R := eventually_ge_atTop 1
    have hev2 : ∀ᶠ R : ℝ in atTop, |x| + 1 ≤ R := eventually_ge_atTop (|x| + 1)
    have hev3 : ∀ᶠ R : ℝ in atTop,
        pref * Real.exp (-((R - |x|) ^ 2) / (2 * α * (t.1 + δ))) < ε / 3 :=
      hexp_tend.eventually (gt_mem_nhds (by positivity))
    exact (hev1.and (hev2.and hev3)).exists
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  let φ : ℝ → ℝ := truncHeatPhi α t.1 δ x R 0
  have hφ_cd : ContDiff ℝ ∞ φ := truncHeatPhi_contDiff_y hα (by positivity)
  have hφ_supp : HasCompactSupport φ := by
    have : φ = fun y ↦ cutoffChi R y * lineHeatKernel α (t.1 + δ) (x - y) := by
      ext y; dsimp only [φ]; rw [truncHeatPhi_def, sub_zero]
    rw [this]; exact (cutoffChi_hasCompactSupport hR_pos).mul_right
  have hφ0 : φ 0 = lineHeatKernel α (t.1 + δ) x := by
    dsimp only [φ]; rw [truncHeatPhi_def, cutoffChi_zero, one_mul, sub_zero, sub_zero]
  obtain ⟨L, hL_nn, hL⟩ := abs_lineHeatKernel_sub_le_of_ge hα hδ
  have hP1_tend : Tendsto (fun n ↦ (L * aseq n) * M₁) atTop (𝓝 0) := by
    simpa using (ha_tend.const_mul L).mul_const M₁
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hP1_tend) (ε / 3) (by positivity)
  have htr := hZ_trace φ hφ_cd hφ_supp
  have ha_within : Tendsto aseq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_tend (.of_forall fun n ↦ ha_pos n)
  have hP3_sq : Tendsto (fun n ↦ ∫ om, (lineSpatialPairing (Z om
      ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.2.2⟩) φ - φ 0) ^ 2 ∂μ) atTop (𝓝 0) := by
    refine (htr.comp ha_within).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [dite_eq_left ⟨ha_pos n, (ha_lt n).le.trans t.2.2⟩]
  have hP3_L1 : Tendsto (fun n ↦ ∫ om, |lineSpatialPairing (Z om
      ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.2.2⟩) φ - φ 0| ∂μ) atTop (𝓝 0) := by
    have hmem : ∀ n, MemLp (fun om : Ω ↦ lineSpatialPairing (Z om
        ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.2.2⟩) φ - φ 0) 2 μ := fun n ↦
      (memLp_lineSpatialPairing_of_exp ((continuous_eval_const _).measurable.comp hZ_meas)
        (by positivity : 0 ≤ M₀ * (aseq n)⁻¹) (by positivity : 0 ≤ 2 * κ)
        (fun y ↦ hZ_pt ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.2.2⟩ y)
        hφ_cd.continuous hφ_supp).sub (memLp_const _)
    exact tendsto_L1_of_tendsto_L2 hmem hP3_sq
  obtain ⟨N3, hN3⟩ := (Metric.tendsto_atTop.mp hP3_L1) (ε / 3) (by positivity)
  obtain ⟨Bφ, hBφ_bd⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_supp
  refine ⟨max N1 N3, fun n hn ↦ ?_⟩
  let sn : Ioc (0 : ℝ) T := ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.2.2⟩
  let g1 : ℝ → ℝ := fun y ↦ lineHeatKernel α (t.1 + δ - aseq n) (x - y) -
    lineHeatKernel α (t.1 + δ) (x - y)
  let g2 : ℝ → ℝ := fun y ↦ lineHeatKernel α (t.1 + δ) (x - y) - φ y
  have hg1_m : Measurable g1 :=
    ((measurable_lineHeatKernel α).comp
      (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
      ((measurable_lineHeatKernel α).comp
        (measurable_const.prodMk (measurable_const.sub measurable_id)))
  have hg1_bd : ∀ y, |g1 y| ≤ L * aseq n := fun y ↦ by
    have h := hL (t.1 + δ - aseq n) (t.1 + δ) (x - y) (x - y) (by linarith [ha_lt n]) (by linarith)
    rw [sub_self, abs_zero, add_zero, show (t.1 + δ - aseq n) - (t.1 + δ) = -aseq n by ring,
      abs_neg, abs_of_pos (ha_pos n)] at h
    exact h
  have hg2_m : Measurable g2 :=
    ((measurable_lineHeatKernel α).comp
      (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
      hφ_cd.continuous.measurable
  let B2 : ℝ := (2 * Real.pi * α * (t.1 + δ)) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-((R - |x|) ^ 2) / (2 * α * (t.1 + δ)))
  have hg2_bd : ∀ y, |g2 y| ≤ B2 := fun y ↦ by
    have heq : g2 y = (1 - cutoffChi R y) * lineHeatKernel α (t.1 + δ) (x - y) := by
      dsimp only [g2, φ]; rw [truncHeatPhi_def, sub_zero]; ring
    rw [heq, abs_mul, abs_of_nonneg (by linarith [cutoffChi_le_one R y]),
      abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
    by_cases hy : |y| ≤ R
    · rw [cutoffChi_eq_one_of_abs_le hR_pos hy, sub_self, zero_mul]; positivity
    · have hgt : R < |y| := not_le.mp hy
      have hxy : R - |x| ≤ |x - y| := by
        have : |y| - |x| ≤ |x - y| := by
          have := abs_sub_abs_le_abs_sub y x; rw [abs_sub_comm] at this; exact this
        linarith
      have hK_le : lineHeatKernel α (t.1 + δ) (x - y) ≤ B2 := by
        rw [lineHeatKernel_of_pos hα (by positivity)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        rw [neg_div, neg_div, neg_le_neg_iff]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [← sq_abs (x - y)]
        exact pow_le_pow_left₀ (by linarith) hxy 2
      calc (1 - cutoffChi R y) * lineHeatKernel α (t.1 + δ) (x - y)
          ≤ 1 * B2 := mul_le_mul (by linarith [cutoffChi_nonneg R y]) hK_le
              (lineHeatKernel_nonneg _ _ _) zero_le_one
        _ = B2 := one_mul _
  have hB1 := hbdd_L1 sn (by positivity) hg1_m hg1_bd
  have hB2 := hbdd_L1 sn (by positivity) hg2_m hg2_bd
  have hBφ := hbdd_L1 sn (le_max_right Bφ 0) hφ_cd.continuous.measurable fun y ↦
    (by simpa [Real.norm_eq_abs] using hBφ_bd y : |φ y| ≤ Bφ).trans (le_max_left _ _)
  have hG_int : Integrable (fun om ↦ ∫ y, Z om sn y *
      lineHeatKernel α (t.1 + δ - aseq n) (x - y)) μ :=
    (integrable_pairing_heatKernel (F := fun om ↦ Z om sn) hα (by linarith [ha_lt n])
      (by positivity) (by positivity) x ((continuous_eval_const sn).measurable.comp hZ_meas)
      (fun y ↦ hZ_pt sn y)).integral_prod_right
  have hae_split : ∀ᵐ om ∂μ,
      |(∫ y, Z om sn y * lineHeatKernel α (t.1 + δ - aseq n) (x - y)) -
        lineHeatKernel α (t.1 + δ) x| ≤
      |∫ y, Z om sn y * g1 y| + |∫ y, Z om sn y * g2 y| +
      |lineSpatialPairing (Z om sn) φ - φ 0| := by
    filter_upwards [hB1.1.prod_left_ae, hB2.1.prod_left_ae, hBφ.1.prod_left_ae] with om h1 h2 h3
    have h1' : Integrable (fun y ↦ Z om sn y * g1 y) := h1
    have h2' : Integrable (fun y ↦ Z om sn y * g2 y) := h2
    have h3' : Integrable (fun y ↦ Z om sn y * φ y) := h3
    have h12 : Integrable (fun y ↦ Z om sn y * g1 y + Z om sn y * g2 y) := h1'.add h2'
    have hsum : (∫ y, Z om sn y * lineHeatKernel α (t.1 + δ - aseq n) (x - y)) -
        lineHeatKernel α (t.1 + δ) x =
        (∫ y, Z om sn y * g1 y) + (∫ y, Z om sn y * g2 y) +
        (lineSpatialPairing (Z om sn) φ - φ 0) := by
      rw [lineSpatialPairing_def, hφ0, ← integral_add h1' h2',
        show (∫ y, (Z om sn y * g1 y + Z om sn y * g2 y)) +
            ((∫ y, Z om sn y * φ y) - lineHeatKernel α (t.1 + δ) x) =
          ((∫ y, (Z om sn y * g1 y + Z om sn y * g2 y)) + ∫ y, Z om sn y * φ y) -
            lineHeatKernel α (t.1 + δ) x by ring,
        ← integral_add h12 h3']
      congr 2 with y; dsimp only [g1, g2]; ring
    rw [hsum]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hI1_int : Integrable (fun om ↦ |∫ y, Z om sn y * g1 y|) μ := hB1.1.integral_prod_right.abs
  have hI2_int : Integrable (fun om ↦ |∫ y, Z om sn y * g2 y|) μ := hB2.1.integral_prod_right.abs
  have hI3_int : Integrable (fun om ↦ |lineSpatialPairing (Z om sn) φ - φ 0|) μ :=
    (hBφ.1.integral_prod_right.sub (integrable_const _)).abs
  have hI12 : Integrable (fun om ↦ |∫ y, Z om sn y * g1 y| + |∫ y, Z om sn y * g2 y|) μ :=
    hI1_int.add hI2_int
  have htot : ∫ om, |(∫ y, Z om sn y * lineHeatKernel α (t.1 + δ - aseq n) (x - y)) -
        lineHeatKernel α (t.1 + δ) x| ∂μ ≤
      (L * aseq n) * M₁ + B2 * M₁ + ∫ om, |lineSpatialPairing (Z om sn) φ - φ 0| ∂μ := by
    calc _ ≤ ∫ om, (|∫ y, Z om sn y * g1 y| + |∫ y, Z om sn y * g2 y| +
            |lineSpatialPairing (Z om sn) φ - φ 0|) ∂μ :=
          integral_mono_ae ((hG_int.sub (integrable_const _)).abs)
            (hI12.add hI3_int) hae_split
      _ = (∫ om, |∫ y, Z om sn y * g1 y| ∂μ) + (∫ om, |∫ y, Z om sn y * g2 y| ∂μ) +
            ∫ om, |lineSpatialPairing (Z om sn) φ - φ 0| ∂μ := by
          rw [integral_add hI12 hI3_int, integral_add hI1_int hI2_int]
      _ ≤ _ := add_le_add (add_le_add hB1.2 hB2.2) le_rfl
  have hlt1 : (L * aseq n) * M₁ < ε / 3 := by
    have h := hN1 n (le_of_max_le_left hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have hlt2 : B2 * M₁ < ε / 3 := by
    have : B2 * M₁ = pref * Real.exp (-((R - |x|) ^ 2) / (2 * α * (t.1 + δ))) := by
      dsimp only [B2, pref]; ring
    rw [this]; exact hR_eps
  have hlt3 : ∫ om, |lineSpatialPairing (Z om sn) φ - φ 0| ∂μ < ε / 3 := by
    have h := hN3 n (le_of_max_le_right hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  linarith

theorem duhamel_nw_zero_mollified_of_env {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T α lam M₀ κ M₁ M₂ : ℝ}
    (hα : 0 < α) (hM₀ : 0 ≤ M₀) (hκ : 0 ≤ κ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ_meas : Measurable Z)
    (hZ_mart : IsPosTimeSheMartingale μ ℱ T α lam Z)
    (hRep : ∀ (a b : ℝ) (ha : 0 < a) (_ : a ≤ b) (hb : b ≤ T) (φ : ℝ → ℝ)
      (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ),
      let H : ℝ × ℝ → Ω → ℝ := fun z om ↦
        if h : z.1 ∈ Ioc a b then lam * Z om ⟨z.1, ha.trans h.1, h.2.trans hb⟩ z.2 * φ z.2 else 0
      IsLinePredictableWalshIntegrand μ ℱ T H ∧ shePosLinearMartingale α a Z φ b =ᵐ[μ] J H)
    (hZ_pt : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧
      ∫ om, (Z om s y) ^ 2 ∂μ ≤ M₀ * s.1⁻¹ * Real.exp (2 * κ * |y|))
    (hZ_L2 : ∀ (s : Ioc (0 : ℝ) T),
      (∀ y : ℝ, Integrable (fun om ↦ (Z om s y) ^ 2) μ) ∧
      Integrable (fun y : ℝ ↦ ∫ om, (Z om s y) ^ 2 ∂μ) ∧
      ∫ y : ℝ, ∫ om, (Z om s y) ^ 2 ∂μ ≤ M₂ / √s.1)
    (hZ_L1 : ∀ (s : Ioc (0 : ℝ) T),
      (∀ y : ℝ, Integrable (fun om ↦ |Z om s y|) μ) ∧
      Integrable (fun y : ℝ ↦ ∫ om, |Z om s y| ∂μ) ∧
      ∫ y : ℝ, ∫ om, |Z om s y| ∂μ ≤ M₁)
    (hZ_trace : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ ↦ if h : t ∈ Ioc (0 : ℝ) T then
          ∫ om, (lineSpatialPairing (Z om ⟨t, h⟩) φ - φ 0) ^ 2 ∂μ else 0) (𝓝[>] 0) (𝓝 0))
    (t : Ioc (0 : ℝ) T) (x δ : ℝ) (hδ : 0 < δ) :
    let Hδ : ℝ × ℝ → Ω → ℝ := fun z om ↦
      if h : z.1 ∈ Ioo 0 t.1 then
        lam * Z om ⟨z.1, h.1, h.2.le.trans t.2.2⟩ z.2 *
          lineHeatKernel α (t.1 + δ - z.1) (x - z.2)
      else 0
    IsLinePredictableWalshIntegrand μ ℱ T Hδ ∧
    Integrable (fun om ↦ ∫ y, Z om t y * lineHeatKernel α δ (x - y)) μ ∧
    (fun om ↦ (∫ y, Z om t y * lineHeatKernel α δ (x - y)) -
      lineHeatKernel α (t.1 + δ) x) =ᵐ[μ] J Hδ := by
  intro Hδ
  let ν := posHalfLineSpaceTimeMeasure
  have ht_pos : 0 < t.1 := t.2.1
  let aseq : ℕ → ℝ := fun n ↦ t.1 / ((n : ℝ) + 2)
  have ha_pos : ∀ n, 0 < aseq n := fun n ↦ by dsimp only [aseq]; positivity
  have ha_lt : ∀ n, aseq n < t.1 := fun n ↦ by
    dsimp only [aseq]; rw [div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
  have ha_tend : Tendsto aseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let Hn : ℕ → ℝ × ℝ → Ω → ℝ := fun n z om ↦
    if h : z.1 ∈ Ioc (aseq n) t.1 then
      lam * Z om ⟨z.1, (ha_pos n).trans h.1, h.2.trans t.2.2⟩ z.2 *
        lineHeatKernel α (t.1 + δ - z.1) (x - z.2)
    else 0
  have hduh : ∀ n, IsLinePredictableWalshIntegrand μ ℱ T (Hn n) ∧
      Integrable (fun om ↦ ∫ y, Z om t y * lineHeatKernel α δ (x - y)) μ ∧
      Integrable (fun om ↦ ∫ y, Z om ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.2.2⟩ y *
        lineHeatKernel α (t.1 + δ - aseq n) (x - y)) μ ∧
      (fun om ↦ (∫ y, Z om t y * lineHeatKernel α δ (x - y)) -
        ∫ y, Z om ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.2.2⟩ y *
          lineHeatKernel α (t.1 + δ - aseq n) (x - y)) =ᵐ[μ] J (Hn n) := fun n ↦
    duhamel_posTime_mollified hα hJ hZ_mart hRep (ha_pos n) (ha_lt n).le t.2.2 hδ
      (by positivity : 0 ≤ M₀ * (aseq n)⁻¹) (by positivity : 0 ≤ 2 * κ) fun s hs _ y ↦ by
        refine ⟨(hZ_pt s y).1, (hZ_pt s y).2.trans ?_⟩
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (inv_anti₀ (ha_pos n) hs) hM₀) (Real.exp_pos _).le
  let K_env : ℝ := lam ^ 2 * (2 * Real.pi * α * δ)⁻¹ * M₂
  have hK_nn : 0 ≤ K_env := by positivity
  have hHδ_meas : Measurable (Function.uncurry Hδ) := by
    let Zs : (ℝ × ℝ) × Ω → ℝ := fun q ↦
      if h : q.1.1 ∈ Ioo 0 t.1 then Z q.2 ⟨q.1.1, h.1, h.2.le.trans t.2.2⟩ q.1.2 else 0
    have hZs_m : Measurable Zs := by
      let ιn : ℕ → ℝ → Ioc (0 : ℝ) T := fun k s ↦
        ⟨max (t.1 / ((k : ℝ) + 2)) (min t.1 s),
          lt_of_lt_of_le (by positivity) (le_max_left _ _),
          max_le (by
            have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            have : t.1 / ((k : ℝ) + 2) ≤ t.1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
            exact this.trans t.2.2) ((min_le_left _ _).trans t.2.2)⟩
      let Zsn : ℕ → (ℝ × ℝ) × Ω → ℝ := fun k q ↦
        if q.1.1 ∈ Ioo (t.1 / ((k : ℝ) + 2)) t.1 then Z q.2 (ιn k q.1.1) q.1.2 else 0
      refine measurable_of_tendsto_metrizable (f := Zsn) (fun k ↦ ?_)
        (tendsto_pi_nhds.mpr fun q ↦ ?_)
      · have hι : Continuous (ιn k) := by fun_prop
        have hval : Measurable (fun q : (ℝ × ℝ) × Ω ↦ Z q.2 (ιn k q.1.1) q.1.2) :=
          (continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
            (((continuous_eval (X := Ioc (0 : ℝ) T) (Y := C(ℝ, ℝ))).measurable.comp
              ((hZ_meas.comp measurable_snd).prodMk
                (hι.measurable.comp (measurable_fst.comp measurable_fst)))).prodMk
              (measurable_snd.comp measurable_fst))
        exact hval.ite (measurableSet_Ioo.preimage (measurable_fst.comp measurable_fst))
          measurable_const
      · dsimp only [Zs, Zsn]
        by_cases hq : q.1.1 ∈ Ioo 0 t.1
        · rw [dite_eq_left hq]
          obtain ⟨N, hN⟩ := exists_nat_gt (t.1 / q.1.1)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
          have hlt : t.1 / ((k : ℝ) + 2) < q.1.1 := by
            rw [div_lt_iff₀ (by positivity)]
            have h1 : t.1 < (N : ℝ) * q.1.1 := (div_lt_iff₀ hq.1).mp hN
            have h2 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            nlinarith [hq.1]
          rw [ite_eq_left ⟨hlt, hq.2⟩]
          congr 2; ext; dsimp only [ιn]; rw [min_eq_right hq.2.le, max_eq_right hlt.le]
        · rw [dite_eq_right hq]
          refine tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ ↦ ?_
          refine ite_eq_right fun hm ↦ hq ⟨lt_trans (by positivity) hm.1, hm.2⟩
    have hK : Measurable (fun q : (ℝ × ℝ) × Ω ↦
        lineHeatKernel α (t.1 + δ - q.1.1) (x - q.1.2)) :=
      (measurable_lineHeatKernel α).comp
        ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
          (measurable_const.sub (measurable_snd.comp measurable_fst)))
    have heq : Function.uncurry Hδ = fun q ↦
        lam * Zs q * lineHeatKernel α (t.1 + δ - q.1.1) (x - q.1.2) := by
      ext q; dsimp only [Function.uncurry, Hδ, Zs]
      by_cases h : q.1.1 ∈ Ioo 0 t.1
      · rw [dite_eq_left h, dite_eq_left h]
      · rw [dite_eq_right h, dite_eq_right h]; simp
    rw [heq]; exact (measurable_const.mul hZs_m).mul hK
  have hG_unif_sq : ∀ (s : ℝ), s ∈ Ioo 0 t.1 → ∀ y : ℝ,
      lineHeatKernel α (t.1 + δ - s) (x - y) ^ 2 ≤ (2 * Real.pi * α * δ)⁻¹ := fun s hs y ↦ by
    have hts_ge : δ ≤ t.1 + δ - s := by linarith [hs.2]
    have hK : lineHeatKernel α (t.1 + δ - s) (x - y) ≤ (2 * Real.pi * α * δ) ^ (-(1 / 2 : ℝ)) :=
      (lineHeatKernel_le hα (by linarith [hs.2] : 0 < t.1 + δ - s) (x - y)).trans
        (Real.rpow_le_rpow_of_nonpos (by positivity)
          (mul_le_mul_of_nonneg_left hts_ge (by positivity)) (by norm_num))
    calc lineHeatKernel α (t.1 + δ - s) (x - y) ^ 2
        ≤ ((2 * Real.pi * α * δ) ^ (-(1 / 2 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _) hK 2
      _ = (2 * Real.pi * α * δ) ^ (-(1 / 2 : ℝ) * (2 : ℕ)) :=
          (Real.rpow_mul_natCast (by positivity) _ 2).symm
      _ = (2 * Real.pi * α * δ)⁻¹ := by
          rw [show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hHδ_lp : MemLp (Function.uncurry Hδ) 2 (ν.prod μ) := by
    have hlint : ∫⁻ q, ENNReal.ofReal ((Hδ q.1 q.2) ^ 2) ∂(ν.prod μ) ≤
        ENNReal.ofReal (∫ s in Ioo 0 t.1, K_env * (√s)⁻¹) := by
      have hm : AEMeasurable (fun q : (ℝ × ℝ) × Ω ↦ ENNReal.ofReal ((Hδ q.1 q.2) ^ 2))
          (ν.prod μ) := (hHδ_meas.pow_const 2).ennreal_ofReal.aemeasurable
      rw [lintegral_prod _ hm]
      dsimp only [ν]
      rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod _ hm.lintegral_prod_right']
      have hsy_bd : ∀ s ∈ Ioi (0 : ℝ), ∀ y : ℝ,
          ∫⁻ om, ENNReal.ofReal ((Hδ (s, y) om) ^ 2) ∂μ ≤
            (Ioo 0 t.1).indicator (fun s ↦
              if hs : s ∈ Ioo 0 t.1 then ENNReal.ofReal (lam ^ 2 * (2 * Real.pi * α * δ)⁻¹ *
                ∫ om, (Z om ⟨s, hs.1, hs.2.le.trans t.2.2⟩ y) ^ 2 ∂μ) else 0) s :=
        fun s _ y ↦ by
          by_cases hs : s ∈ Ioo 0 t.1
          · rw [indicator_of_mem hs, dite_eq_left hs]
            have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans t.2.2⟩
            have hsq : (fun om ↦ (Hδ (s, y) om) ^ 2) = fun om ↦
                (lam ^ 2 * lineHeatKernel α (t.1 + δ - s) (x - y) ^ 2) *
                  (Z om ⟨s, hsIoc⟩ y) ^ 2 := by
              ext om; dsimp only [Hδ]; rw [dite_eq_left hs]; ring
            rw [← ofReal_integral_eq_lintegral_ofReal
              (by rw [hsq]; exact ((hZ_L2 ⟨s, hsIoc⟩).1 y).const_mul _)
              (.of_forall fun _ ↦ sq_nonneg _), hsq, integral_const_mul]
            refine ENNReal.ofReal_le_ofReal ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hG_unif_sq s hs y) (sq_nonneg _))
              (integral_nonneg fun _ ↦ sq_nonneg _)
          · rw [indicator_of_notMem hs]; simp_rw [Hδ, dite_eq_right hs]; simp
      calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((Hδ (s, y) om) ^ 2) ∂μ
          ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, (Ioo 0 t.1).indicator (fun s ↦
              if hs : s ∈ Ioo 0 t.1 then ENNReal.ofReal (lam ^ 2 * (2 * Real.pi * α * δ)⁻¹ *
                ∫ om, (Z om ⟨s, hs.1, hs.2.le.trans t.2.2⟩ y) ^ 2 ∂μ) else 0) s :=
            setLIntegral_mono' measurableSet_Ioi fun s hs ↦ lintegral_mono fun y ↦ hsy_bd s hs y
        _ ≤ ∫⁻ s in Ioo 0 t.1, ENNReal.ofReal (K_env * (√s)⁻¹) := by
            have hinner : ∀ s : ℝ, ∫⁻ y : ℝ, (Ioo 0 t.1).indicator (fun s ↦
                if hs : s ∈ Ioo 0 t.1 then ENNReal.ofReal (lam ^ 2 * (2 * Real.pi * α * δ)⁻¹ *
                  ∫ om, (Z om ⟨s, hs.1, hs.2.le.trans t.2.2⟩ y) ^ 2 ∂μ) else 0) s ≤
                (Ioo 0 t.1).indicator (fun s ↦ ENNReal.ofReal (K_env * (√s)⁻¹)) s := fun s ↦ by
              by_cases hs : s ∈ Ioo 0 t.1
              · simp_rw [indicator_of_mem hs, dite_eq_left hs]
                have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans t.2.2⟩
                have hsL2 := hZ_L2 ⟨s, hsIoc⟩
                rw [← ofReal_integral_eq_lintegral_ofReal (hsL2.2.1.const_mul _)
                  (.of_forall fun _ ↦ by positivity), integral_const_mul]
                refine ENNReal.ofReal_le_ofReal ?_
                calc lam ^ 2 * (2 * Real.pi * α * δ)⁻¹ * ∫ y, ∫ om, (Z om ⟨s, hsIoc⟩ y) ^ 2 ∂μ
                    ≤ lam ^ 2 * (2 * Real.pi * α * δ)⁻¹ * (M₂ / √s) :=
                      mul_le_mul_of_nonneg_left hsL2.2.2 (by positivity)
                  _ = K_env * (√s)⁻¹ := by dsimp only [K_env]; rw [div_eq_mul_inv]; ring
              · simp_rw [indicator_of_notMem hs]; rw [lintegral_zero]
            refine (setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun s _ ↦
              hinner s)).trans ?_
            rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
              inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
        _ = ENNReal.ofReal (∫ s in Ioo 0 t.1, K_env * (√s)⁻¹) :=
            (ofReal_integral_eq_lintegral_ofReal ((integrableOn_inv_sqrt ht_pos.le).const_mul K_env)
              (.of_forall fun _ ↦ by positivity)).symm
    exact memLp_two_of_lintegral_sq_le hHδ_meas.aestronglyMeasurable
      (hlint.trans_lt ENNReal.ofReal_lt_top)
  have hHn_tend : Tendsto (fun n ↦ ∫ q, (Hn n q.1 q.2 - Hδ q.1 q.2) ^ 2 ∂(ν.prod μ))
      atTop (𝓝 0) := by
    have htail_tend : Tendsto (fun n ↦ ∫ s in Ioo 0 t.1,
        (Ioo 0 (aseq n)).indicator (fun s ↦ K_env * (√s)⁻¹) s) atTop (𝓝 0) := by
      have h : Tendsto (fun n ↦ ∫ s in Ioo 0 t.1,
          (Ioo 0 (aseq n)).indicator (fun s ↦ K_env * (√s)⁻¹) s)
          atTop (𝓝 (∫ _ in Ioo 0 t.1, (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence
          (fun s ↦ K_env * (√s)⁻¹) (fun n ↦ ((measurable_const.mul
            (Real.continuous_sqrt.measurable.inv)).indicator
              measurableSet_Ioo).aestronglyMeasurable)
          ((integrableOn_inv_sqrt ht_pos.le).const_mul K_env) (fun n ↦ ?_) ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
          by_cases h : s ∈ Ioo 0 (aseq n)
          · rw [indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          · rw [indicator_of_notMem h, norm_zero]; positivity
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha_tend) s hs.1
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hle : aseq n < s := by
            have := hN n hn
            rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos n)] at this
            exact this
          exact indicator_of_notMem (fun (hm : s ∈ Ioo 0 (aseq n)) ↦ not_le.mpr hle hm.2.le) _
      rwa [integral_zero] at h
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) htail_tend
    have hdiff_lp : MemLp (fun q : (ℝ × ℝ) × Ω ↦ Hn n q.1 q.2 - Hδ q.1 q.2) 2 (ν.prod μ) :=
      (hduh n).1.memLp.sub hHδ_lp
    have hdiff_ae : ∀ᵐ q : (ℝ × ℝ) × Ω ∂(ν.prod μ),
        (Hn n q.1 q.2 - Hδ q.1 q.2) ^ 2 =
          (Ioo 0 (aseq n)).indicator (fun _ ↦ (Hδ q.1 q.2) ^ 2) q.1.1 := by
      have hne_s : ∀ᵐ q : (ℝ × ℝ) × Ω ∂(ν.prod μ), q.1.1 ≠ aseq n := by
        have hqmp : QuasiMeasurePreserving (fun q : (ℝ × ℝ) × Ω ↦ q.1.1)
            (ν.prod μ) volume :=
          (Measure.quasiMeasurePreserving_fst.mono_right
            Measure.restrict_le_self.absolutelyContinuous).comp
              Measure.quasiMeasurePreserving_fst
        have hne : ∀ᵐ s : ℝ ∂volume, s ≠ aseq n := compl_mem_ae_iff.mpr (measure_singleton _)
        exact hqmp.ae hne
      have hne_t : ∀ᵐ q : (ℝ × ℝ) × Ω ∂(ν.prod μ), q.1.1 ≠ t.1 := by
        have hqmp : QuasiMeasurePreserving (fun q : (ℝ × ℝ) × Ω ↦ q.1.1)
            (ν.prod μ) volume :=
          (Measure.quasiMeasurePreserving_fst.mono_right
            Measure.restrict_le_self.absolutelyContinuous).comp
              Measure.quasiMeasurePreserving_fst
        have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t.1 := compl_mem_ae_iff.mpr (measure_singleton _)
        exact hqmp.ae hne
      filter_upwards [hne_s, hne_t] with q hq_ne hqt_ne
      dsimp only [Hn, Hδ]
      by_cases h0 : q.1.1 ∈ Ioo 0 t.1
      · rw [dite_eq_left h0]
        by_cases h1 : aseq n < q.1.1
        · have hmem : q.1.1 ∈ Ioc (aseq n) t.1 := ⟨h1, h0.2.le⟩
          rw [dite_eq_left hmem,
            indicator_of_notMem (fun (hm : q.1.1 ∈ Ioo 0 (aseq n)) ↦ not_lt.mpr hm.2.le h1),
            sub_self, zero_pow two_ne_zero]
        · have hnot : ¬ q.1.1 ∈ Ioc (aseq n) t.1 := fun (hm : q.1.1 ∈ Ioc (aseq n) t.1) ↦ h1 hm.1
          have hlt : q.1.1 < aseq n := lt_of_le_of_ne (not_lt.mp h1) hq_ne
          rw [dite_eq_right hnot, zero_sub, neg_sq,
            indicator_of_mem (⟨h0.1, hlt⟩ : q.1.1 ∈ Ioo 0 (aseq n))]
      · have hnot : ¬ q.1.1 ∈ Ioc (aseq n) t.1 :=
          fun (hm : q.1.1 ∈ Ioc (aseq n) t.1) ↦ h0 ⟨(ha_pos n).trans hm.1,
            lt_of_le_of_ne hm.2 hqt_ne⟩
        have hnot2 : ¬ q.1.1 ∈ Ioo 0 (aseq n) :=
          fun (hm : q.1.1 ∈ Ioo 0 (aseq n)) ↦ h0 ⟨hm.1, hm.2.trans (ha_lt n)⟩
        rw [dite_eq_right h0, dite_eq_right hnot, indicator_of_notMem hnot2, sub_self,
          zero_pow two_ne_zero]
    have hlint : ∫⁻ q, ENNReal.ofReal ((Hn n q.1 q.2 - Hδ q.1 q.2) ^ 2) ∂(ν.prod μ) ≤
        ENNReal.ofReal (∫ s in Ioo 0 t.1,
          (Ioo 0 (aseq n)).indicator (fun s ↦ K_env * (√s)⁻¹) s) := by
      have hcongr : ∫⁻ q, ENNReal.ofReal ((Hn n q.1 q.2 - Hδ q.1 q.2) ^ 2) ∂(ν.prod μ) =
          ∫⁻ q, (Ioo 0 (aseq n)).indicator (fun _ ↦ ENNReal.ofReal ((Hδ q.1 q.2) ^ 2))
            q.1.1 ∂(ν.prod μ) := by
        refine lintegral_congr_ae (hdiff_ae.mono fun q hq ↦ ?_)
        dsimp only
        rw [hq]
        by_cases hs : q.1.1 ∈ Ioo 0 (aseq n)
        · rw [indicator_of_mem hs, indicator_of_mem hs]
        · rw [indicator_of_notMem hs, indicator_of_notMem hs, ENNReal.ofReal_zero]
      rw [hcongr]
      have hm_ind : AEMeasurable (fun q : (ℝ × ℝ) × Ω ↦
          (Ioo 0 (aseq n)).indicator (fun _ ↦ ENNReal.ofReal ((Hδ q.1 q.2) ^ 2)) q.1.1)
          (ν.prod μ) :=
        (((hHδ_meas.pow_const 2).ennreal_ofReal).indicator
          (measurableSet_Ioo.preimage (measurable_fst.comp measurable_fst))).aemeasurable
      rw [lintegral_prod _ hm_ind]
      dsimp only [ν]
      rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod _ hm_ind.lintegral_prod_right']
      have hsy_bd : ∀ s ∈ Ioi (0 : ℝ), ∀ y : ℝ,
          ∫⁻ om, (Ioo 0 (aseq n)).indicator (fun _ ↦ ENNReal.ofReal ((Hδ (s, y) om) ^ 2)) s ∂μ ≤
            (Ioo 0 t.1).indicator (fun s ↦ (Ioo 0 (aseq n)).indicator (fun s ↦
              if hs : s ∈ Ioo 0 t.1 then ENNReal.ofReal (lam ^ 2 * (2 * Real.pi * α * δ)⁻¹ *
                ∫ om, (Z om ⟨s, hs.1, hs.2.le.trans t.2.2⟩ y) ^ 2 ∂μ) else 0) s) s :=
        fun s _ y ↦ by
          by_cases hn_mem : s ∈ Ioo 0 (aseq n)
          · have ht_mem : s ∈ Ioo 0 t.1 := ⟨hn_mem.1, hn_mem.2.trans (ha_lt n)⟩
            have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨ht_mem.1, ht_mem.2.le.trans t.2.2⟩
            rw [indicator_of_mem ht_mem, indicator_of_mem hn_mem, dite_eq_left ht_mem]
            simp_rw [indicator_of_mem hn_mem]
            have hsq : (fun om ↦ (Hδ (s, y) om) ^ 2) = fun om ↦
                (lam ^ 2 * lineHeatKernel α (t.1 + δ - s) (x - y) ^ 2) *
                  (Z om ⟨s, hsIoc⟩ y) ^ 2 := by
              ext om; dsimp only [Hδ]; rw [dite_eq_left ht_mem]; ring
            rw [← ofReal_integral_eq_lintegral_ofReal
              (by rw [hsq]; exact ((hZ_L2 ⟨s, hsIoc⟩).1 y).const_mul _)
              (.of_forall fun _ ↦ sq_nonneg _), hsq, integral_const_mul]
            refine ENNReal.ofReal_le_ofReal ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hG_unif_sq s ht_mem y) (sq_nonneg _))
              (integral_nonneg fun _ ↦ sq_nonneg _)
          · simp_rw [indicator_of_notMem hn_mem]; simp
      calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ,
              ∫⁻ om, (Ioo 0 (aseq n)).indicator
                (fun _ ↦ ENNReal.ofReal ((Hδ (s, y) om) ^ 2)) s ∂μ
          ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ,
              (Ioo 0 t.1).indicator (fun s ↦ (Ioo 0 (aseq n)).indicator (fun s ↦
                if hs : s ∈ Ioo 0 t.1 then ENNReal.ofReal (lam ^ 2 * (2 * Real.pi * α * δ)⁻¹ *
                  ∫ om, (Z om ⟨s, hs.1, hs.2.le.trans t.2.2⟩ y) ^ 2 ∂μ) else 0) s) s :=
            setLIntegral_mono' measurableSet_Ioi fun s hs ↦ lintegral_mono fun y ↦ hsy_bd s hs y
        _ ≤ ∫⁻ s in Ioo 0 t.1,
              ENNReal.ofReal ((Ioo 0 (aseq n)).indicator (fun s ↦ K_env * (√s)⁻¹) s) := by
            have hinner : ∀ s : ℝ, ∫⁻ y : ℝ,
                (Ioo 0 t.1).indicator (fun s ↦ (Ioo 0 (aseq n)).indicator (fun s ↦
                  if hs : s ∈ Ioo 0 t.1 then ENNReal.ofReal (lam ^ 2 * (2 * Real.pi * α * δ)⁻¹ *
                    ∫ om, (Z om ⟨s, hs.1, hs.2.le.trans t.2.2⟩ y) ^ 2 ∂μ) else 0) s) s ≤
                (Ioo 0 t.1).indicator (fun s ↦
                  ENNReal.ofReal ((Ioo 0 (aseq n)).indicator
                    (fun s ↦ K_env * (√s)⁻¹) s)) s := fun s ↦ by
              by_cases ht_mem : s ∈ Ioo 0 t.1
              · rw [indicator_of_mem ht_mem]
                by_cases hn_mem : s ∈ Ioo 0 (aseq n)
                · simp_rw [indicator_of_mem ht_mem, indicator_of_mem hn_mem, dite_eq_left ht_mem]
                  have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨ht_mem.1, ht_mem.2.le.trans t.2.2⟩
                  have hsL2 := hZ_L2 ⟨s, hsIoc⟩
                  rw [← ofReal_integral_eq_lintegral_ofReal (hsL2.2.1.const_mul _)
                    (.of_forall fun _ ↦ by positivity), integral_const_mul]
                  refine ENNReal.ofReal_le_ofReal ?_
                  calc lam ^ 2 * (2 * Real.pi * α * δ)⁻¹ * ∫ y, ∫ om, (Z om ⟨s, hsIoc⟩ y) ^ 2 ∂μ
                      ≤ lam ^ 2 * (2 * Real.pi * α * δ)⁻¹ * (M₂ / √s) :=
                        mul_le_mul_of_nonneg_left hsL2.2.2 (by positivity)
                    _ = K_env * (√s)⁻¹ := by dsimp only [K_env]; rw [div_eq_mul_inv]; ring
                · simp_rw [indicator_of_mem ht_mem, indicator_of_notMem hn_mem]; simp
              · simp_rw [indicator_of_notMem ht_mem]; simp
            refine (setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun s _ ↦
              hinner s)).trans ?_
            rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
              inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
        _ = ENNReal.ofReal (∫ s in Ioo 0 t.1,
              (Ioo 0 (aseq n)).indicator (fun s ↦ K_env * (√s)⁻¹) s) :=
            (ofReal_integral_eq_lintegral_ofReal
              (((integrableOn_inv_sqrt ht_pos.le).const_mul K_env).indicator measurableSet_Ioo)
              (.of_forall fun s ↦ by
                by_cases h : s ∈ Ioo 0 (aseq n)
                · rw [indicator_of_mem h]; positivity
                · simp [indicator_of_notMem h])).symm
    have hof := ofReal_integral_eq_lintegral_ofReal hdiff_lp.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)
    exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioo fun s _ ↦ by
      by_cases h : s ∈ Ioo 0 (aseq n)
      · rw [indicator_of_mem h]; positivity
      · simp [indicator_of_notMem h])).mp (hof.symm ▸ hlint)
  have hHδ_pred : IsLinePredictableWalshIntegrand μ ℱ T Hδ :=
    isLinePredictableWalshIntegrand_of_tendsto_L2 (fun n ↦ (hduh n).1) hHδ_lp hHn_tend
  have hJH_L1 : Tendsto (fun n ↦ ∫ om, |J (Hn n) om - J Hδ om| ∂μ) atTop (𝓝 0) :=
    tendsto_L1_of_tendsto_L2
      (fun n ↦ (hJ.isometry _ (hduh n).1).1.sub (hJ.isometry _ hHδ_pred).1)
      (hJ.tendsto_L2 (fun n ↦ (hduh n).1) hHδ_pred hHn_tend)
  have hinit_L1 := duhamel_nw_init_L1_of_env hα hM₀ hκ hM₁ hZ_meas hZ_pt hZ_L1 hZ_trace t x δ hδ
  have hZt_int : Integrable (fun om ↦ ∫ y, Z om t y * lineHeatKernel α δ (x - y)) μ :=
    (hduh 0).2.1
  refine ⟨hHδ_pred, hZt_int, ?_⟩
  refine ae_eq_of_tendsto_L1 (fun n ↦ (hduh n).2.2.2)
    (fun n ↦ (((hZt_int.sub (hduh n).2.2.1).sub (hZt_int.sub (integrable_const _))).abs))
    (fun n ↦ (((hJ.isometry _ (hduh n).1).1.sub (hJ.isometry _ hHδ_pred).1).integrable
      one_le_two).abs)
    (((hZt_int.sub (integrable_const _)).sub ((hJ.isometry _ hHδ_pred).1.integrable
      one_le_two)).abs) ?_ hJH_L1
  refine hinit_L1.congr fun n ↦ ?_
  refine integral_congr_ae (.of_forall fun om ↦ ?_)
  have heq : (∫ y, Z om t y * lineHeatKernel α δ (x - y)) -
      (∫ y, Z om ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.2.2⟩ y *
        lineHeatKernel α (t.1 + δ - aseq n) (x - y)) -
      ((∫ y, Z om t y * lineHeatKernel α δ (x - y)) - lineHeatKernel α (t.1 + δ) x) =
      -((∫ y, Z om ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.2.2⟩ y *
          lineHeatKernel α (t.1 + δ - aseq n) (x - y)) -
        lineHeatKernel α (t.1 + δ) x) := by ring
  dsimp only; rw [heq, abs_neg]

theorem mild_nw_mollified_of_mild {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z)
    (t : Ioc (0 : ℝ) T) (x δ : ℝ) (hδ : 0 < δ) :
    let Hδ : ℝ × ℝ → Ω → ℝ := fun z om ↦
      if h : z.1 ∈ Ioo 0 t.1 then
        lam * Z om ⟨z.1, h.1, h.2.le.trans t.2.2⟩ z.2 *
          lineHeatKernel α (t.1 + δ - z.1) (x - z.2)
      else 0
    IsLinePredictableWalshIntegrand μ ℱ T Hδ ∧
    Integrable (fun om ↦ ∫ y, Z om t y * lineHeatKernel α δ (x - y)) μ ∧
    (fun om ↦ (∫ y, Z om t y * lineHeatKernel α δ (x - y)) -
      lineHeatKernel α (t.1 + δ) x) =ᵐ[μ] J Hδ := by
  intro Hδ
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  have ht_pos : 0 < t.1 := t.2.1
  rcases hZ.growth with ⟨M, hM, hZ_bd⟩
  have hZ_unif : ∀ y : ℝ, MemLp (fun om ↦ Z om t y) 2 μ ∧
      ∫ om, (Z om t y) ^ 2 ∂μ ≤ (M * (2 * Real.pi * α * t.1)⁻¹) * Real.exp (0 * |y|) := fun y ↦ by
    refine ⟨(hZ_bd t y).1, (hZ_bd t y).2.trans ?_⟩
    rw [zero_mul, Real.exp_zero, mul_one]
    have hK := lineHeatKernel_le hα ht_pos y
    have hK2 : lineHeatKernel α t.1 y ^ 2 ≤ (2 * Real.pi * α * t.1)⁻¹ := by
      calc lineHeatKernel α t.1 y ^ 2
          ≤ ((2 * Real.pi * α * t.1) ^ (-(1 / 2 : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _) hK 2
        _ = (2 * Real.pi * α * t.1) ^ (-(1 / 2 : ℝ) * (2 : ℕ)) :=
            (Real.rpow_mul_natCast (by positivity) _ 2).symm
        _ = (2 * Real.pi * α * t.1)⁻¹ := by
            rw [show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left hK2 hM
  have hZt_prod := integrable_pairing_heatKernel (F := fun om ↦ Z om t) hα hδ
    (by positivity) le_rfl x ((continuous_eval_const t).measurable.comp hZ.measurable) hZ_unif
  have hZt_int : Integrable (fun om ↦ ∫ y, Z om t y * lineHeatKernel α δ (x - y)) μ :=
    hZt_prod.integral_prod_right
  let Rn : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hRn_pos : ∀ n, 0 < Rn n := fun n ↦ by dsimp only [Rn]; positivity
  let ψn : ℕ → ℝ → ℝ := fun n y ↦ cutoffChi (Rn n) y * lineHeatKernel α δ (x - y)
  have hψn_cont : ∀ n, Continuous (ψn n) := fun n ↦
    (cutoffChi_contDiff (Rn n)).continuous.mul (continuous_lineHeatKernel_sub_const hα hδ x)
  have hψn_zero : ∀ n y, 2 * Rn n ≤ |y| → ψn n y = 0 := fun n y hy ↦ by
    dsimp only [ψn]; rw [cutoffChi_eq_zero_of_abs_ge (hRn_pos n) hy, zero_mul]
  let Kn : ℕ → ℝ × ℝ → Ω → ℝ := fun n z om ↦
    if h : z.1 ∈ Ioo 0 t.1 then
      lam * Z om ⟨z.1, h.1, h.2.le.trans t.2.2⟩ z.2 *
        ∫ y : ℝ, ψn n y * lineHeatKernel α (t.1 - z.1) (y - z.2)
    else 0
  have hpred_y : ∀ y : ℝ,
      IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam Z t y) :=
    fun y ↦ (hZ.mild_eq t y).1
  have hcont_y := continuous_lineNarrowWedgeMildIntegrand_toLp (lam := lam) hα hZ.measurable
    ⟨M, hM, hZ_bd⟩ t hpred_y
  have hKn_fub : ∀ n : ℕ, IsLinePredictableWalshIntegrand μ ℱ T (Kn n) ∧
      (fun om ↦ ∫ y : ℝ, ψn n y * (Z om t y - lineHeatKernel α t.1 y)) =ᵐ[μ] J (Kn n) := by
    intro n
    let A : ℝ := 2 * Rn n
    let σ : Measure ℝ := volume.restrict (Icc (-A) A)
    have : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    let H : ℝ → ℝ × ℝ → Ω → ℝ := fun y z om ↦ ψn n y * lineNarrowWedgeMildIntegrand α lam Z t y z om
    let G : ℝ → Ω → ℝ := fun y om ↦ ψn n y * (Z om t y - lineHeatKernel α t.1 y)
    have hH_pred : ∀ y : ℝ, IsLinePredictableWalshIntegrand μ ℱ T (H y) := fun y ↦
      (hpred_y y).smul (ψn n y)
    have hH_meas : AEStronglyMeasurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ H p.1 p.2.1 p.2.2)
        (σ.prod (ν.prod μ)) := by
      let clampPos : ℝ → Ioc (0 : ℝ) T := fun s ↦
        if hs : s ∈ Ioc (0 : ℝ) T then ⟨s, hs⟩ else t
      have hclamp_m : Measurable clampPos := by
        refine (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurable_comp_iff.mp ?_
        have heq : (Subtype.val ∘ clampPos) = fun s ↦ if s ∈ Ioc (0 : ℝ) T then s else t.1 := by
          ext s; dsimp only [Function.comp_apply, clampPos]; split_ifs <;> rfl
        rw [heq]; exact measurable_id.ite measurableSet_Ioc measurable_const
      have hset : MeasurableSet {p : ℝ × ((ℝ × ℝ) × Ω) | 0 < p.2.1.1 ∧ p.2.1.1 < t.1} :=
        (measurableSet_lt measurable_const (measurable_fst.comp (measurable_fst.comp
          measurable_snd)))
          |>.inter (measurableSet_lt (measurable_fst.comp (measurable_fst.comp measurable_snd))
            measurable_const)
      have hK : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦
          lineHeatKernel α (t.1 - p.2.1.1) (p.1 - p.2.1.2)) :=
        (measurable_lineHeatKernel α).comp
          ((measurable_const.sub (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
            (measurable_fst.sub (measurable_snd.comp (measurable_fst.comp measurable_snd))))
      have hZm : Measurable (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ Z p.2.2 (clampPos p.2.1.1) p.2.1.2) :=
        (measurable_eval_Ioc_path hZ.measurable).comp
          (((hclamp_m.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
            (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
            (measurable_snd.comp measurable_snd))
      have heq : (fun p : ℝ × ((ℝ × ℝ) × Ω) ↦ H p.1 p.2.1 p.2.2) = fun p ↦
          if 0 < p.2.1.1 ∧ p.2.1.1 < t.1 then
            ψn n p.1 * (lam * lineHeatKernel α (t.1 - p.2.1.1) (p.1 - p.2.1.2) *
              Z p.2.2 (clampPos p.2.1.1) p.2.1.2) else 0 := by
        ext p; dsimp only [H]; rw [lineNarrowWedgeMildIntegrand_def]
        by_cases h : 0 < p.2.1.1 ∧ p.2.1.1 < t.1
        · rw [dite_eq_left h, ite_eq_left h]
          have hcl : clampPos p.2.1.1 = ⟨p.2.1.1, h.1, h.2.le.trans t.2.2⟩ := by
            dsimp only [clampPos]; exact dite_eq_left ⟨h.1, h.2.le.trans t.2.2⟩
          rw [hcl]
        · rw [dite_eq_right h, ite_eq_right h, mul_zero]
      rw [heq]
      exact ((((hψn_cont n).measurable.comp measurable_fst).mul
        ((measurable_const.mul hK).mul hZm)).ite hset measurable_const).aestronglyMeasurable
    have hG_meas : AEStronglyMeasurable (Function.uncurry G) (σ.prod μ) := by
      have hZ_m : Measurable (fun p : ℝ × Ω ↦ Z p.2 t p.1) :=
        (measurable_eval_Ioc_path hZ.measurable).comp
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      have hK_m : Measurable (fun y : ℝ ↦ lineHeatKernel α t.1 y) :=
        (measurable_lineHeatKernel α).comp (measurable_const.prodMk measurable_id)
      exact (((hψn_cont n).measurable.comp measurable_fst).mul
        (hZ_m.sub (hK_m.comp measurable_fst))).aestronglyMeasurable
    have hG_eq : ∀ y : ℝ, G y =ᵐ[μ] J (H y) := fun y ↦ by
      obtain ⟨hpy, heqy⟩ := hZ.mild_eq t y
      filter_upwards [heqy, hJ.map_smul (ψn n y) _ hpy] with om h1 h2
      dsimp only [G, H]; rw [h1, add_sub_cancel_left]; exact h2.symm
    have hφ_cont : Continuous (fun y : ℝ ↦
        (⟨(hH_pred y).memLp.toLp (Function.uncurry (H y)), (hH_pred y).choose_spec⟩ :
          lineWalshPredictableSubspace μ ℱ T)) := by
      have heq : (fun y : ℝ ↦
          (⟨(hH_pred y).memLp.toLp (Function.uncurry (H y)), (hH_pred y).choose_spec⟩ :
            lineWalshPredictableSubspace μ ℱ T)) =
          fun y ↦ ψn n y • (⟨(hpred_y y).memLp.toLp
            (Function.uncurry (lineNarrowWedgeMildIntegrand α lam Z t y)),
            (hpred_y y).choose_spec⟩ : lineWalshPredictableSubspace μ ℱ T) := by
        ext1 y; apply Subtype.ext; apply Lp.ext
        filter_upwards [(hH_pred y).memLp.coeFn_toLp,
          Lp.coeFn_smul (ψn n y) ((hpred_y y).memLp.toLp _),
          (hpred_y y).memLp.coeFn_toLp] with p h1 h2 h3
        rw [h1, Submodule.coe_smul, h2, Pi.smul_apply, smul_eq_mul, h3]; rfl
      rw [heq]; exact (hψn_cont n).smul hcont_y
    have hφ_int : Integrable (fun y : ℝ ↦
        (⟨(hH_pred y).memLp.toLp (Function.uncurry (H y)), (hH_pred y).choose_spec⟩ :
          lineWalshPredictableSubspace μ ℱ T)) σ :=
      hφ_cont.integrableOn_Icc
    obtain ⟨hint_pred, hint_ae⟩ := walsh_fubini_ae hJ hH_pred hH_meas hG_meas hG_eq hφ_int
    have hkern_ae : Function.uncurry (fun z om ↦ ∫ y, H y z om ∂σ) =ᵐ[ν.prod μ]
        Function.uncurry (Kn n) := by
      filter_upwards with p
      dsimp only [Function.uncurry, H, Kn]
      by_cases h1 : p.1.1 ∈ Ioo 0 t.1
      · have h1' : 0 < p.1.1 ∧ p.1.1 < t.1 := h1
        rw [dite_eq_left h1]
        have hcongr : (fun y : ℝ ↦ ψn n y * lineNarrowWedgeMildIntegrand α lam Z t y p.1 p.2) =
            fun y ↦ (lam * Z p.2 ⟨p.1.1, h1'.1, h1'.2.le.trans t.2.2⟩ p.1.2) *
              (ψn n y * lineHeatKernel α (t.1 - p.1.1) (y - p.1.2)) := by
          ext y; rw [lineNarrowWedgeMildIntegrand_def, dite_eq_left h1',
            show lineHeatKernel α (t.1 - p.1.1) (y - p.1.2) =
              lineHeatKernel α (t.1 - p.1.1) (p.1.2 - y) by rw [← lineHeatKernel_neg, neg_sub]]
          ring
        rw [hcongr, MeasureTheory.integral_const_mul]
        have hind : ∫ y in Icc (-A) A, ψn n y * lineHeatKernel α (t.1 - p.1.1) (y - p.1.2) =
            ∫ y : ℝ, ψn n y * lineHeatKernel α (t.1 - p.1.1) (y - p.1.2) :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
            have hge : A ≤ |y| := by
              rw [mem_Icc, not_and_or, not_le, not_le] at hy
              rcases hy with h | h
              · rw [abs_of_neg (by linarith [show 0 < A by dsimp only [A]; positivity])]; linarith
              · rw [abs_of_pos (by linarith [show 0 < A by dsimp only [A]; positivity])]; linarith
            rw [hψn_zero n y hge, zero_mul]
        rw [hind]
      · have h1' : ¬(0 < p.1.1 ∧ p.1.1 < t.1) := h1
        rw [dite_eq_right h1]
        simp_rw [lineNarrowWedgeMildIntegrand_def, dite_eq_right h1', mul_zero]
        exact integral_zero _ _
    have hpred_out : IsLinePredictableWalshIntegrand μ ℱ T (Kn n) := hint_pred.congr_ae hkern_ae
    refine ⟨hpred_out, ?_⟩
    have hJ_congr := hJ.ae_eq_of_ae_eq hint_pred hpred_out hkern_ae
    filter_upwards [hint_ae, hJ_congr] with om h1 h2
    have hG_om : (∫ y, G y om ∂σ) = ∫ y : ℝ, ψn n y * (Z om t y - lineHeatKernel α t.1 y) := by
      dsimp only [G, σ]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        have hge : A ≤ |y| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hy
          rcases hy with h | h
          · rw [abs_of_neg (by linarith [show 0 < A by dsimp only [A]; positivity])]; linarith
          · rw [abs_of_pos (by linarith [show 0 < A by dsimp only [A]; positivity])]; linarith
        rw [hψn_zero n y hge, zero_mul]
    rw [← hG_om, h1, h2]
  have hHδ_meas : Measurable (Function.uncurry Hδ) := by
    let Zs : (ℝ × ℝ) × Ω → ℝ := fun q ↦
      if h : q.1.1 ∈ Ioo 0 t.1 then Z q.2 ⟨q.1.1, h.1, h.2.le.trans t.2.2⟩ q.1.2 else 0
    have hZs_m : Measurable Zs := by
      let ιn : ℕ → ℝ → Ioc (0 : ℝ) T := fun k s ↦
        ⟨max (t.1 / ((k : ℝ) + 2)) (min t.1 s),
          lt_of_lt_of_le (by positivity) (le_max_left _ _),
          max_le (by
            have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            have : t.1 / ((k : ℝ) + 2) ≤ t.1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
            exact this.trans t.2.2) ((min_le_left _ _).trans t.2.2)⟩
      let Zsn : ℕ → (ℝ × ℝ) × Ω → ℝ := fun k q ↦
        if q.1.1 ∈ Ioo (t.1 / ((k : ℝ) + 2)) t.1 then Z q.2 (ιn k q.1.1) q.1.2 else 0
      refine measurable_of_tendsto_metrizable (f := Zsn) (fun k ↦ ?_)
        (tendsto_pi_nhds.mpr fun q ↦ ?_)
      · have hι : Continuous (ιn k) := by fun_prop
        have hval : Measurable (fun q : (ℝ × ℝ) × Ω ↦ Z q.2 (ιn k q.1.1) q.1.2) :=
          (continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
            (((continuous_eval (X := Ioc (0 : ℝ) T) (Y := C(ℝ, ℝ))).measurable.comp
              ((hZ.measurable.comp measurable_snd).prodMk
                (hι.measurable.comp (measurable_fst.comp measurable_fst)))).prodMk
              (measurable_snd.comp measurable_fst))
        exact hval.ite (measurableSet_Ioo.preimage (measurable_fst.comp measurable_fst))
          measurable_const
      · dsimp only [Zs, Zsn]
        by_cases hq : q.1.1 ∈ Ioo 0 t.1
        · rw [dite_eq_left hq]
          obtain ⟨N, hN⟩ := exists_nat_gt (t.1 / q.1.1)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
          have hlt : t.1 / ((k : ℝ) + 2) < q.1.1 := by
            rw [div_lt_iff₀ (by positivity)]
            have h1 : t.1 < (N : ℝ) * q.1.1 := (div_lt_iff₀ hq.1).mp hN
            have h2 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            nlinarith [hq.1]
          rw [ite_eq_left ⟨hlt, hq.2⟩]
          congr 2; ext; dsimp only [ιn]; rw [min_eq_right hq.2.le, max_eq_right hlt.le]
        · rw [dite_eq_right hq]
          refine tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ ↦ ?_
          refine ite_eq_right fun hm ↦ hq ⟨lt_trans (by positivity) hm.1, hm.2⟩
    have hK : Measurable (fun q : (ℝ × ℝ) × Ω ↦
        lineHeatKernel α (t.1 + δ - q.1.1) (x - q.1.2)) :=
      (measurable_lineHeatKernel α).comp
        ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
          (measurable_const.sub (measurable_snd.comp measurable_fst)))
    have heq : Function.uncurry Hδ = fun q ↦
        lam * Zs q * lineHeatKernel α (t.1 + δ - q.1.1) (x - q.1.2) := by
      ext q; dsimp only [Function.uncurry, Hδ, Zs]
      by_cases h : q.1.1 ∈ Ioo 0 t.1
      · rw [dite_eq_left h, dite_eq_left h]
      · rw [dite_eq_right h, dite_eq_right h]; simp
    rw [heq]; exact (measurable_const.mul hZs_m).mul hK
  let K_nw : ℝ := lam ^ 2 * M * (√(t.1 + δ) / (2 * √(Real.pi * α))) *
    lineHeatKernel α (t.1 + δ) x ^ 2
  have hK_nw_nn : 0 ≤ K_nw := by positivity
  have hdom_s : IntegrableOn (fun s : ℝ ↦ K_nw * (√((t.1 + δ - s) * s))⁻¹) (Ioo 0 t.1) volume := by
    refine ((integrableOn_inv_sqrt ht_pos.le).const_mul (K_nw * (√δ)⁻¹)).mono'
      (measurable_const.mul
        (((continuous_const.sub continuous_id).mul
          continuous_id).sqrt.measurable.inv)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hts : δ ≤ t.1 + δ - s := by linarith [hs.2]
    rw [Real.sqrt_mul (by linarith [hs.2, hδ] : 0 ≤ t.1 + δ - s), mul_inv]
    have hinv : (√(t.1 + δ - s))⁻¹ ≤ (√δ)⁻¹ := inv_anti₀ (by positivity) (Real.sqrt_le_sqrt hts)
    calc K_nw * ((√(t.1 + δ - s))⁻¹ * (√s)⁻¹)
        ≤ K_nw * ((√δ)⁻¹ * (√s)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (by positivity)) hK_nw_nn
      _ = _ := by ring
  have hHδ_lp : MemLp (Function.uncurry Hδ) 2 (ν.prod μ) := by
    have hlint : ∫⁻ q, ENNReal.ofReal ((Hδ q.1 q.2) ^ 2) ∂(ν.prod μ) ≤
        ENNReal.ofReal (∫ s in Ioo 0 t.1, K_nw * (√((t.1 + δ - s) * s))⁻¹) := by
      have hm : AEMeasurable (fun q : (ℝ × ℝ) × Ω ↦ ENNReal.ofReal ((Hδ q.1 q.2) ^ 2))
          (ν.prod μ) := (hHδ_meas.pow_const 2).ennreal_ofReal.aemeasurable
      rw [lintegral_prod _ hm]
      dsimp only [ν]
      rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod _ hm.lintegral_prod_right']
      have hsy_bd : ∀ s ∈ Ioi (0 : ℝ), ∀ y : ℝ,
          ∫⁻ om, ENNReal.ofReal ((Hδ (s, y) om) ^ 2) ∂μ ≤
            (Ioo 0 t.1).indicator (fun s ↦ ENNReal.ofReal (lam ^ 2 * M *
              (lineHeatKernel α (t.1 + δ - s) (x - y) ^ 2 *
                lineHeatKernel α s y ^ 2))) s := fun s _ y ↦ by
        by_cases hs : s ∈ Ioo 0 t.1
        · rw [indicator_of_mem hs]
          have hZs := hZ_bd ⟨s, hs.1, hs.2.le.trans t.2.2⟩ y
          have hsq : (fun om ↦ (Hδ (s, y) om) ^ 2) = fun om ↦
              (lam ^ 2 * lineHeatKernel α (t.1 + δ - s) (x - y) ^ 2) *
                (Z om ⟨s, hs.1, hs.2.le.trans t.2.2⟩ y) ^ 2 := by
            ext om; dsimp only [Hδ]; rw [dite_eq_left hs]; ring
          rw [← ofReal_integral_eq_lintegral_ofReal
            (by rw [hsq]; exact hZs.1.integrable_sq.const_mul _)
            (.of_forall fun _ ↦ sq_nonneg _), hsq, integral_const_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (lam ^ 2 * lineHeatKernel α (t.1 + δ - s) (x - y) ^ 2) *
                ∫ om, (Z om ⟨s, hs.1, hs.2.le.trans t.2.2⟩ y) ^ 2 ∂μ
              ≤ (lam ^ 2 * lineHeatKernel α (t.1 + δ - s) (x - y) ^ 2) *
                  (M * lineHeatKernel α s y ^ 2) :=
                mul_le_mul_of_nonneg_left hZs.2 (by positivity)
            _ = _ := by ring
        · rw [indicator_of_notMem hs]; simp_rw [Hδ, dite_eq_right hs]; simp
      calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((Hδ (s, y) om) ^ 2) ∂μ
          ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, (Ioo 0 t.1).indicator (fun s ↦ ENNReal.ofReal
              (lam ^ 2 * M * (lineHeatKernel α (t.1 + δ - s) (x - y) ^ 2 *
                lineHeatKernel α s y ^ 2))) s :=
            setLIntegral_mono' measurableSet_Ioi fun s hs ↦ lintegral_mono fun y ↦ hsy_bd s hs y
        _ = ∫⁻ s in Ioo 0 t.1, ENNReal.ofReal (K_nw * (√((t.1 + δ - s) * s))⁻¹) := by
            have hinner : ∀ s, ∫⁻ y : ℝ, (Ioo 0 t.1).indicator (fun s ↦ ENNReal.ofReal
                (lam ^ 2 * M * (lineHeatKernel α (t.1 + δ - s) (x - y) ^ 2 *
                  lineHeatKernel α s y ^ 2))) s =
                (Ioo 0 t.1).indicator (fun s ↦
                  ENNReal.ofReal (K_nw * (√((t.1 + δ - s) * s))⁻¹)) s := fun s ↦ by
              by_cases hs : s ∈ Ioo 0 t.1
              · simp_rw [indicator_of_mem hs]
                rw [← ofReal_integral_eq_lintegral_ofReal
                  ((integrable_lineHeatKernel_sq_mul_sq hα hs.1
                    (by linarith [hs.2, hδ]) x).const_mul _)
                  (.of_forall fun _ ↦ by positivity),
                  integral_const_mul,
                  integral_lineHeatKernel_sq_mul_sq hα hs.1 (by linarith [hs.2, hδ]) x]
                congr 1; dsimp only [K_nw]; ring
              · simp_rw [indicator_of_notMem hs]; rw [lintegral_zero]
            simp_rw [hinner]
            rw [lintegral_indicator measurableSet_Ioo,
              Measure.restrict_restrict measurableSet_Ioo,
              inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
        _ = ENNReal.ofReal (∫ s in Ioo 0 t.1, K_nw * (√((t.1 + δ - s) * s))⁻¹) :=
            (ofReal_integral_eq_lintegral_ofReal hdom_s (.of_forall fun _ ↦ by positivity)).symm
    exact memLp_two_of_lintegral_sq_le hHδ_meas.aestronglyMeasurable
      (hlint.trans_lt ENNReal.ofReal_lt_top)
  have hKn_tend : Tendsto (fun n ↦ ∫ q, (Kn n q.1 q.2 - Hδ q.1 q.2) ^ 2 ∂(ν.prod μ))
      atTop (𝓝 0) := by
    have h_dom_conv : ∀ (s : ℝ) (z : ℝ), 0 < s → s < t.1 →
        Integrable (fun y : ℝ ↦ lineHeatKernel α δ (x - y) * lineHeatKernel α (t.1 - s) (y - z)) :=
      fun s z hs hst ↦ by
        refine ((integrable_lineHeatKernel_sub_left hα hδ x).const_mul
          ((2 * Real.pi * α * (t.1 - s)) ^ (-(1 / 2 : ℝ)))).mono' ?_ (.of_forall fun y ↦ ?_)
        · exact ((continuous_lineHeatKernel_sub_const hα hδ x).mul
            ((continuous_lineHeatKernel_sub_const hα (sub_pos.mpr hst) z).congr fun y ↦ by
              rw [← lineHeatKernel_neg, neg_sub])).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (lineHeatKernel_nonneg _ _ _)
            (lineHeatKernel_nonneg _ _ _)), mul_comm]
          exact mul_le_mul_of_nonneg_right
            (lineHeatKernel_le hα (sub_pos.mpr hst) (y - z)) (lineHeatKernel_nonneg _ _ _)
    have h_prop_diff : ∀ n (s : ℝ) (z : ℝ), 0 < s → s < t.1 →
        |(∫ y : ℝ, ψn n y * lineHeatKernel α (t.1 - s) (y - z)) -
          lineHeatKernel α (t.1 + δ - s) (x - z)| ≤
          lineHeatKernel α (t.1 + δ - s) (x - z) := fun n s z hs hst ↦ by
      have hconv := integral_lineHeatKernel_mul_lineHeatKernel hα hδ (sub_pos.mpr hst) x z
      rw [show δ + (t.1 - s) = t.1 + δ - s by ring] at hconv
      have hi1 : Integrable (fun y : ℝ ↦ ψn n y * lineHeatKernel α (t.1 - s) (y - z)) := by
        refine (h_dom_conv s z hs hst).mono' ?_ (.of_forall fun y ↦ ?_)
        · exact ((hψn_cont n).mul ((continuous_lineHeatKernel_sub_const hα
            (sub_pos.mpr hst) z).congr fun y ↦ by
              rw [← lineHeatKernel_neg, neg_sub])).aestronglyMeasurable
        · dsimp only [ψn]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (cutoffChi_nonneg _ _),
            abs_of_nonneg (lineHeatKernel_nonneg _ _ _),
            abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left (lineHeatKernel_nonneg _ _ _) (cutoffChi_le_one _ _))
            (lineHeatKernel_nonneg _ _ _)
      have h0_le : 0 ≤ ∫ y : ℝ, ψn n y * lineHeatKernel α (t.1 - s) (y - z) :=
        integral_nonneg fun y ↦ mul_nonneg
          (mul_nonneg (cutoffChi_nonneg _ _) (lineHeatKernel_nonneg _ _ _))
          (lineHeatKernel_nonneg _ _ _)
      have hle : (∫ y : ℝ, ψn n y * lineHeatKernel α (t.1 - s) (y - z)) ≤
          lineHeatKernel α (t.1 + δ - s) (x - z) := by
        rw [← hconv]
        refine integral_mono hi1 (h_dom_conv s z hs hst) fun y ↦ ?_
        dsimp only [ψn]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (lineHeatKernel_nonneg _ _ _) (cutoffChi_le_one _ _))
          (lineHeatKernel_nonneg _ _ _)
      rw [abs_le]; constructor <;> linarith [lineHeatKernel_nonneg α (t.1 + δ - s) (x - z)]
    have h_prop_tend : ∀ (s : ℝ) (z : ℝ), 0 < s → s < t.1 →
        Tendsto (fun n ↦ ∫ y : ℝ, ψn n y * lineHeatKernel α (t.1 - s) (y - z))
          atTop (𝓝 (lineHeatKernel α (t.1 + δ - s) (x - z))) := fun s z hs hst ↦ by
      have hconv := integral_lineHeatKernel_mul_lineHeatKernel hα hδ (sub_pos.mpr hst) x z
      rw [show δ + (t.1 - s) = t.1 + δ - s by ring] at hconv
      rw [← hconv]
      refine tendsto_integral_of_dominated_convergence
        (fun y ↦ lineHeatKernel α δ (x - y) * lineHeatKernel α (t.1 - s) (y - z))
        (fun n ↦ ((hψn_cont n).mul ((continuous_lineHeatKernel_sub_const hα
          (sub_pos.mpr hst) z).congr fun y ↦ by
            rw [← lineHeatKernel_neg, neg_sub])).aestronglyMeasurable)
        (h_dom_conv s z hs hst) (fun n ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_)
      · dsimp only [ψn]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (cutoffChi_nonneg _ _),
          abs_of_nonneg (lineHeatKernel_nonneg _ _ _),
          abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (lineHeatKernel_nonneg _ _ _) (cutoffChi_le_one _ _))
          (lineHeatKernel_nonneg _ _ _)
      · obtain ⟨N, hN⟩ := exists_nat_gt |y|
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hle : |y| ≤ Rn n := by
          dsimp only [Rn]
          have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        dsimp only [ψn]; rw [cutoffChi_eq_one_of_abs_le (hRn_pos n) hle, one_mul]
    have h0 : Tendsto (fun n ↦ ∫ q, (Kn n q.1 q.2 - Hδ q.1 q.2) ^ 2 ∂(ν.prod μ))
        atTop (𝓝 (∫ _ : (ℝ × ℝ) × Ω, (0 : ℝ) ∂(ν.prod μ))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun q : (ℝ × ℝ) × Ω ↦ (Hδ q.1 q.2) ^ 2)
        (fun n ↦ ((hKn_fub n).1.memLp.aestronglyMeasurable.sub
          hHδ_lp.aestronglyMeasurable).pow 2)
        hHδ_lp.integrable_sq (fun n ↦ .of_forall fun q ↦ ?_) (.of_forall fun q ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Kn, Hδ]
        by_cases hq : q.1.1 ∈ Ioo 0 t.1
        · rw [dite_eq_left hq, dite_eq_left hq, ← mul_sub, mul_pow]
          have hK : (lam * Z q.2 ⟨q.1.1, hq.1, hq.2.le.trans t.2.2⟩ q.1.2 *
              lineHeatKernel α (t.1 + δ - q.1.1) (x - q.1.2)) ^ 2 =
              (lam * Z q.2 ⟨q.1.1, hq.1, hq.2.le.trans t.2.2⟩ q.1.2) ^ 2 *
                lineHeatKernel α (t.1 + δ - q.1.1) (x - q.1.2) ^ 2 := by ring
          rw [hK]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h_prop_diff n q.1.1 q.1.2 hq.1 hq.2) 2
        · rw [dite_eq_right hq, dite_eq_right hq, sub_self]
      · dsimp only [Kn, Hδ]
        by_cases hq : q.1.1 ∈ Ioo 0 t.1
        · simp only [hq, ↓reduceDIte]
          have htend := ((h_prop_tend q.1.1 q.1.2 hq.1 hq.2).sub
            (tendsto_const_nhds (x := lineHeatKernel α (t.1 + δ - q.1.1) (x - q.1.2)))).const_mul
              (lam * Z q.2 ⟨q.1.1, hq.1, hq.2.le.trans t.2.2⟩ q.1.2)
          simpa [mul_sub] using htend.pow 2
        · simp only [hq, ↓reduceDIte, sub_self, zero_pow two_ne_zero]
          exact tendsto_const_nhds
    rwa [integral_zero] at h0
  have hHδ_pred : IsLinePredictableWalshIntegrand μ ℱ T Hδ :=
    isLinePredictableWalshIntegrand_of_tendsto_L2 (fun n ↦ (hKn_fub n).1) hHδ_lp hKn_tend
  have hJH_L1 : Tendsto (fun n ↦ ∫ om, |J (Kn n) om - J Hδ om| ∂μ) atTop (𝓝 0) :=
    tendsto_L1_of_tendsto_L2
      (fun n ↦ (hJ.isometry _ (hKn_fub n).1).1.sub (hJ.isometry _ hHδ_pred).1)
      (hJ.tendsto_L2 (fun n ↦ (hKn_fub n).1) hHδ_pred hKn_tend)
  have hLHS_int : ∀ n : ℕ, Integrable (fun om ↦
      ∫ y : ℝ, ψn n y * (Z om t y - lineHeatKernel α t.1 y)) μ := fun n ↦
    ((hJ.isometry _ (hKn_fub n).1).1.integrable one_le_two).congr (hKn_fub n).2.symm
  have h_dom_t : Integrable (fun y : ℝ ↦ lineHeatKernel α δ (x - y) * lineHeatKernel α t.1 y) := by
    refine ((integrable_lineHeatKernel_sub_left hα hδ x).const_mul
      ((2 * Real.pi * α * t.1) ^ (-(1 / 2 : ℝ)))).mono' ?_ (.of_forall fun y ↦ ?_)
    · exact ((continuous_lineHeatKernel_sub_const hα hδ x).mul
        ((continuous_lineHeatKernel_sub_const hα ht_pos 0).congr fun y ↦
          by simp)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (lineHeatKernel_nonneg _ _ _)
        (lineHeatKernel_nonneg _ _ _)), mul_comm]
      exact mul_le_mul_of_nonneg_right (lineHeatKernel_le hα ht_pos y) (lineHeatKernel_nonneg _ _ _)
  have hLHS_L1 : Tendsto (fun n ↦ ∫ om,
      |(∫ y : ℝ, ψn n y * (Z om t y - lineHeatKernel α t.1 y)) -
        ((∫ y : ℝ, Z om t y * lineHeatKernel α δ (x - y)) - lineHeatKernel α (t.1 + δ) x)| ∂μ)
      atTop (𝓝 0) := by
    have hgt_tend : Tendsto (fun n ↦ ∫ y : ℝ,
        (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) * lineHeatKernel α t.1 y)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ ∫ y : ℝ,
          (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) * lineHeatKernel α t.1 y)
          atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence
          (fun y ↦ lineHeatKernel α δ (x - y) * lineHeatKernel α t.1 y)
          (fun n ↦ (((continuous_const.sub (cutoffChi_contDiff (Rn n)).continuous).mul
            (continuous_lineHeatKernel_sub_const hα hδ x)).mul
            ((continuous_lineHeatKernel_sub_const hα ht_pos 0).congr fun y ↦ by
              simp)).aestronglyMeasurable)
          h_dom_t (fun n ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_)
        · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by linarith [cutoffChi_le_one (Rn n) y])
            (lineHeatKernel_nonneg _ _ _)) (lineHeatKernel_nonneg _ _ _))]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left (lineHeatKernel_nonneg _ _ _)
              (by linarith [cutoffChi_nonneg (Rn n) y]))
            (lineHeatKernel_nonneg _ _ _)
        · obtain ⟨N, hN⟩ := exists_nat_gt |y|
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hle : |y| ≤ Rn n := by
            dsimp only [Rn]
            have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          rw [cutoffChi_eq_one_of_abs_le (hRn_pos n) hle, sub_self, zero_mul, zero_mul]
      rwa [integral_zero] at h0
    have hcs_nw : ∀ y : ℝ, ∫ om, |Z om t y| ∂μ ≤ √M * lineHeatKernel α t.1 y := fun y ↦ by
      have hle := (integral_abs_le_sqrt_integral_sq (hZ_bd t y).1).trans
        (Real.sqrt_le_sqrt (hZ_bd t y).2)
      rwa [Real.sqrt_mul hM, Real.sqrt_sq (lineHeatKernel_nonneg _ _ _)] at hle
    have h_env : Tendsto (fun n ↦ (√M + 1) * ∫ y : ℝ,
        (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) * lineHeatKernel α t.1 y)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hgt_tend.const_mul (√M + 1)
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) h_env
    have hconv_t : ∫ y : ℝ, lineHeatKernel α δ (x - y) * lineHeatKernel α t.1 y =
        lineHeatKernel α (t.1 + δ) x := by
      have h := integral_lineHeatKernel_mul_lineHeatKernel hα hδ ht_pos x 0
      simpa only [sub_zero, add_comm δ t.1] using h
    have hi_tail : Integrable (Function.uncurry fun (y : ℝ) (om : Ω) ↦
        (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) * |Z om t y|)
        ((volume : Measure ℝ).prod μ) := by
      refine hZt_prod.abs.mono' ?_ (.of_forall fun p ↦ ?_)
      · refine (((((continuous_const.sub (cutoffChi_contDiff (Rn n)).continuous).measurable.comp
          measurable_fst).mul ((measurable_lineHeatKernel α).comp
            (measurable_const.prodMk (measurable_const.sub measurable_fst)))).mul
          (continuous_abs.measurable.comp ((continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
            ((((continuous_eval_const t).measurable.comp hZ.measurable).comp measurable_snd).prodMk
              measurable_fst))))).aestronglyMeasurable
      · dsimp only [Function.uncurry]
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (cutoffChi_le_one (Rn n)
          p.1))
          (lineHeatKernel_nonneg _ _ _)) (abs_nonneg _)),
          abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _),
          mul_comm |Z p.2 t p.1|]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (lineHeatKernel_nonneg _ _ _)
            (by linarith [cutoffChi_nonneg (Rn n) p.1]))
          (abs_nonneg _)
    have hae_om : ∀ᵐ om ∂μ,
        |(∫ y : ℝ, ψn n y * (Z om t y - lineHeatKernel α t.1 y)) -
          ((∫ y : ℝ, Z om t y * lineHeatKernel α δ (x - y)) - lineHeatKernel α (t.1 + δ) x)| ≤
        (∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) * |Z om t y|) +
          ∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) *
            lineHeatKernel α t.1 y := by
      filter_upwards [hZt_prod.prod_left_ae, hi_tail.prod_left_ae] with om h1 h2
      have h3 : Integrable (fun y : ℝ ↦
          (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) * lineHeatKernel α t.1 y) :=
        h_dom_t.mono' (((((continuous_const.sub (cutoffChi_contDiff (Rn n)).continuous).mul
          (continuous_lineHeatKernel_sub_const hα hδ x)).mul
          ((continuous_lineHeatKernel_sub_const hα ht_pos 0).congr fun y ↦ by
            simp)).aestronglyMeasurable))
          (.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg
              (sub_nonneg.mpr (cutoffChi_le_one (Rn n) y))
              (lineHeatKernel_nonneg _ _ _)) (lineHeatKernel_nonneg _ _ _))]
            exact mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_left (lineHeatKernel_nonneg _ _ _)
                (by linarith [cutoffChi_nonneg (Rn n) y]))
              (lineHeatKernel_nonneg _ _ _))
      have h_Ztail : Integrable (fun y : ℝ ↦
          (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) * Z om t y) := by
        refine h2.mono' (((((continuous_const.sub (cutoffChi_contDiff (Rn n)).continuous).mul
          (continuous_lineHeatKernel_sub_const hα hδ x)).mul
          (Z om t).continuous).aestronglyMeasurable))
          (.of_forall fun y ↦ by
            dsimp only [Function.uncurry]
            rw [Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg (sub_nonneg.mpr (cutoffChi_le_one (Rn n) y)),
              abs_of_nonneg (lineHeatKernel_nonneg _ _ _)])
      have h_ψZ : Integrable (fun y : ℝ ↦ ψn n y * Z om t y) := (h1.sub h_Ztail).congr
        (.of_forall fun y ↦ by simp only [Pi.sub_apply, Function.uncurry]; dsimp only [ψn]; ring)
      have h_ψG : Integrable (fun y : ℝ ↦ ψn n y * lineHeatKernel α t.1 y) :=
        (h_dom_t.sub h3).congr (.of_forall fun y ↦
          by simp only [Pi.sub_apply]; dsimp only [ψn]; ring)
      have heq_om : (∫ y : ℝ, ψn n y * (Z om t y - lineHeatKernel α t.1 y)) -
          ((∫ y : ℝ, Z om t y * lineHeatKernel α δ (x - y)) - lineHeatKernel α (t.1 + δ) x) =
          (∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) *
            lineHeatKernel α t.1 y) -
          ∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) * Z om t y := by
        have hsub1 : (∫ y : ℝ, ψn n y * (Z om t y - lineHeatKernel α t.1 y)) =
            (∫ y : ℝ, ψn n y * Z om t y) - ∫ y : ℝ, ψn n y * lineHeatKernel α t.1 y := by
          rw [← integral_sub h_ψZ h_ψG]; congr 2 with y; ring
        have he1 : (∫ y : ℝ, lineHeatKernel α δ (x - y) * lineHeatKernel α t.1 y) -
            (∫ y : ℝ, ψn n y * lineHeatKernel α t.1 y) =
            ∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) *
              lineHeatKernel α t.1 y := by
          rw [← integral_sub h_dom_t h_ψG]; congr 2 with y; dsimp only [ψn]; ring
        have he2 : (∫ y : ℝ, Z om t y * lineHeatKernel α δ (x - y)) -
            (∫ y : ℝ, ψn n y * Z om t y) =
            ∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) * Z om t y := by
          have h1' : Integrable (fun y : ℝ ↦ Z om t y * lineHeatKernel α δ (x - y)) := h1
          rw [← integral_sub h1' h_ψZ]; congr 2 with y; dsimp only [ψn]; ring
        rw [hsub1, ← hconv_t]
        linarith [he1, he2]
      rw [heq_om]
      calc |(∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) *
              lineHeatKernel α t.1 y) -
            ∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) * Z om t y|
          ≤ |∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) *
              lineHeatKernel α t.1 y| +
            |∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) * Z om t y| :=
            abs_sub _ _
        _ ≤ (∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) *
              lineHeatKernel α t.1 y) +
            ∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) * |Z om t y| := by
            rw [abs_of_nonneg (integral_nonneg fun y ↦ mul_nonneg (mul_nonneg
              (by linarith [cutoffChi_le_one (Rn n) y]) (lineHeatKernel_nonneg _ _ _))
              (lineHeatKernel_nonneg _ _ _))]
            refine add_le_add le_rfl (abs_integral_le_integral_abs.trans_eq ?_)
            congr 1; ext y
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [cutoffChi_le_one (Rn n) y]),
              abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
        _ = _ := add_comm _ _
    have h_dom_om : Integrable (fun om ↦
        (∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) * |Z om t y|) +
          ∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) *
            lineHeatKernel α t.1 y) μ :=
      hi_tail.integral_prod_right.add (integrable_const _)
    have h_dom_tail : Integrable (fun y : ℝ ↦
        (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) * lineHeatKernel α t.1 y) := by
      have hψG_int : Integrable (fun y : ℝ ↦ ψn n y * lineHeatKernel α t.1 y) :=
        h_dom_t.mono'
          ((((cutoffChi_contDiff (Rn n)).continuous.mul
            (continuous_lineHeatKernel_sub_const hα hδ x)).mul
              ((continuous_lineHeatKernel_sub_const hα ht_pos 0).congr
                fun y ↦ by simp)).aestronglyMeasurable)
          (.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (cutoffChi_nonneg _ _)
              (lineHeatKernel_nonneg _ _ _)) (lineHeatKernel_nonneg _ _ _))]
            calc ψn n y * lineHeatKernel α t.1 y
                = cutoffChi (Rn n) y * (lineHeatKernel α δ (x - y) * lineHeatKernel α t.1 y) := by
                  dsimp only [ψn]; ring
              _ ≤ 1 * (lineHeatKernel α δ (x - y) * lineHeatKernel α t.1 y) :=
                  mul_le_mul_of_nonneg_right (cutoffChi_le_one _ _)
                    (mul_nonneg (lineHeatKernel_nonneg _ _ _) (lineHeatKernel_nonneg _ _ _))
              _ = _ := one_mul _)
      exact (h_dom_t.sub hψG_int).congr (.of_forall fun y ↦ by
        simp only [Pi.sub_apply]; dsimp only [ψn]; ring)
    have hi_tail_om : Integrable (fun om ↦ ∫ y : ℝ,
        (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) * |Z om t y|) μ :=
      hi_tail.integral_prod_right
    calc ∫ om, |(∫ y : ℝ, ψn n y * (Z om t y - lineHeatKernel α t.1 y)) -
          ((∫ y : ℝ, Z om t y * lineHeatKernel α δ (x - y)) - lineHeatKernel α (t.1 + δ) x)| ∂μ
        ≤ ∫ om, ((∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) * |Z om t y|) +
            ∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) *
              lineHeatKernel α t.1 y) ∂μ :=
          integral_mono_ae (((hLHS_int n).sub (hZt_int.sub (integrable_const _))).abs) h_dom_om
            hae_om
      _ = (∫ om, (∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) *
            |Z om t y|) ∂μ) +
            ∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) *
              lineHeatKernel α t.1 y := by
          rw [integral_add hi_tail_om (integrable_const _), integral_const,
            probReal_univ, one_smul]
      _ = (∫ y : ℝ, (∫ om, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) *
            |Z om t y| ∂μ)) +
            ∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) *
              lineHeatKernel α t.1 y := by
          rw [(integral_integral_swap hi_tail).symm]
      _ ≤ (√M * ∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) *
              lineHeatKernel α t.1 y) +
            ∫ y : ℝ, (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) *
              lineHeatKernel α t.1 y := by
          refine add_le_add ?_ le_rfl
          rw [← integral_const_mul]
          refine integral_mono hi_tail.integral_prod_left (h_dom_tail.const_mul (√M)) fun y ↦ ?_
          rw [integral_const_mul]
          calc (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) * ∫ om, |Z om t y| ∂μ
              ≤ (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) *
                  (√M * lineHeatKernel α t.1 y) :=
                mul_le_mul_of_nonneg_left (hcs_nw y)
                  (mul_nonneg (by linarith [cutoffChi_le_one (Rn n) y])
                    (lineHeatKernel_nonneg _ _ _))
            _ = _ := by ring
      _ = (√M + 1) * ∫ y : ℝ,
            (1 - cutoffChi (Rn n) y) * lineHeatKernel α δ (x - y) * lineHeatKernel α t.1 y := by
          ring
  refine ⟨hHδ_pred, hZt_int, ae_eq_of_tendsto_L1 (fun n ↦ (hKn_fub n).2)
    (fun n ↦ ((hLHS_int n).sub (hZt_int.sub (integrable_const _))).abs)
    (fun n ↦ (((hJ.isometry _ (hKn_fub n).1).1.sub (hJ.isometry _ hHδ_pred).1).integrable
      one_le_two).abs)
    (((hZt_int.sub (integrable_const _)).sub ((hJ.isometry _ hHδ_pred).1.integrable
      one_le_two)).abs) hLHS_L1 hJH_L1⟩


end NarrowDuhamelSection

/-- `duhamelDriftTerm` reverses sign under negation of the drift field. -/
@[simp] lemma duhamelDriftTerm_neg (α a τ : ℝ) (x : ℤ) (d : ℝ → ℤ → ℝ) :
    duhamelDriftTerm α a τ x (-d) = -duhamelDriftTerm α a τ x d := by
  simp only [duhamelDriftTerm_def, Pi.neg_apply, mul_neg, tsum_neg,
    intervalIntegral.integral_neg]

end ProbabilityTheory.MicroscopicLimit
