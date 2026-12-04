module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
public import PaperLib.Analysis.HarmonicAnalysis.WeightedOscillation.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.Average

/-!
# Essential-Infimum Bounds, $A_p$/$A_1$ Ball Scaling, and $\mathrm{BMO}(w)$ Tail Integrability

Develops quantitative essential-infimum and oscillation bounds (`enorm_sub_essInf_le_essSup`,
`measure_mul_essInf_div_withDensity_le_one`,
`rpow_withDensity_rpow_one_sub_div_le_inv_essInf_of_set`), $A_p$ and $A_1$ ball-scaling estimates on
additive Haar measures (`withDensity_ball_scale_le`), concentric dyadic-ball mean-oscillation drift
(`setLAverage_enorm_sub_setAverage_two_pow_le`), and polynomial tail integrability for
$f \in \mathrm{BMO}(w)$ with $w \in A_1$ (`integrable_tail_of_memWeightedBMO`).
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section EssInfAndScaling

variable {X : Type*} [MeasurableSpace X]

private lemma ereal_essInf_ne_top_of_ne_zero (f : X → ℝ) {ν : Measure X} (hν : ν ≠ 0) :
    essInf (fun y ↦ (f y : EReal)) ν ≠ ⊤ := fun htop ↦
  let _ : NeBot (ae ν) := ae_neBot.2 hν
  let ⟨y, hy⟩ := (htop ▸ ae_essInf_le : ∀ᵐ y ∂ν, (⊤ : EReal) ≤ (f y : EReal)).exists
  (EReal.coe_lt_top (f y)).not_ge hy

private lemma exists_coe_of_ereal_ne {x : EReal} (htop : x ≠ ⊤) (hbot : x ≠ ⊥) :
    ∃ r : ℝ, x = (r : EReal) := by lift x to ℝ using ⟨htop, hbot⟩; exact ⟨x, rfl⟩

private lemma div_eq_div_mul_div_enn {a b c : ℝ≥0∞} (hb0 : b ≠ 0) (hbtop : b ≠ ∞) :
    a / c = (b / c) * (a / b) := by
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    mul_assoc _ b, ← mul_assoc b, ENNReal.mul_inv_cancel hb0 hbtop, one_mul]

/-- Essential-infimum oscillation bound for real functions. -/
theorem enorm_sub_essInf_le_essSup (f : X → ℝ) (ν : Measure X) :
    ∀ᵐ x ∂ν, ‖f x - (essInf (fun y ↦ (f y : EReal)) ν).toReal‖ₑ ≤
      2 * essSup (fun y ↦ ‖f y‖ₑ) ν := by
  rcases eq_or_ne ν 0 with rfl | hν; · simp
  let M := essSup (fun y ↦ ‖f y‖ₑ) ν
  rcases eq_or_ne M ∞ with hM | hM; · exact .of_forall fun _ ↦ by simp [M, hM]
  have hreal : ∀ᵐ y ∂ν, |f y| ≤ M.toReal :=
    (ENNReal.ae_le_essSup (fun y ↦ ‖f y‖ₑ) (μ := ν)).mono fun y hy ↦ by
      change ‖f y‖ₑ ≤ M at hy
      rwa [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hM,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hy
  have hlo : ((-M.toReal : ℝ) : EReal) ≤ essInf (fun y ↦ (f y : EReal)) ν :=
    le_essInf_of_ae_le _ (hreal.mono fun _ hy ↦ EReal.coe_le_coe (neg_le_of_abs_le hy))
  obtain ⟨m₀, hm_eq⟩ := exists_coe_of_ereal_ne (ereal_essInf_ne_top_of_ne_zero f hν)
    (fun h ↦ by simp [h] at hlo)
  have hm_ae : ∀ᵐ y ∂ν, m₀ ≤ f y :=
    Eventually.mono ae_essInf_le fun _ hy ↦ EReal.coe_le_coe_iff.mp (hm_eq ▸ hy)
  filter_upwards [hreal, hm_ae] with x hx hmx
  rw [hm_eq, EReal.toReal_coe, Real.eNorm_eq_ofReal (sub_nonneg.mpr hmx)]
  calc ENNReal.ofReal (f x - m₀)
    _ ≤ ENNReal.ofReal (2 * M.toReal) := ENNReal.ofReal_le_ofReal
        (by linarith [EReal.coe_le_coe_iff.mp (hm_eq ▸ hlo), (abs_le.mp hx).2])
    _ = 2 * M := by simp [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal hM]

/-- Essential-infimum bound for `ℝ≥0∞`-valued functions. -/
theorem enorm_sub_essInf_le_essSup_ennreal (F : X → ℝ≥0∞) (ν : Measure X) :
    ∀ᵐ x ∂ν, F x - essInf F ν ≤ essSup F ν :=
  (ENNReal.ae_le_essSup F).mono fun _ hx ↦ tsub_le_self.trans hx

/-- Essential-infimum bound for norm deviations `‖f x - c‖ₑ` in any normed group. -/
theorem enorm_sub_essInf_le_essSup_enorm_sub {F : Type*} [NormedAddCommGroup F] (f : X → F) (c : F)
    (ν : Measure X) :
    ∀ᵐ x ∂ν, ‖f x - c‖ₑ - essInf (fun y ↦ ‖f y - c‖ₑ) ν ≤ essSup (fun y ↦ ‖f y - c‖ₑ) ν :=
  enorm_sub_essInf_le_essSup_ennreal (fun y ↦ ‖f y - c‖ₑ) ν

/-- Measure times essential infimum divided by weighted measure is at most `1`. -/
theorem measure_mul_essInf_div_withDensity_le_one (μ : Measure X) (w : X → ℝ≥0∞) {S : Set X}
    (hS : MeasurableSet S) : (μ S * essInf w (μ.restrict S)) / (μ.withDensity w) S ≤ 1 := by
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul, withDensity_apply _ hS, mul_comm, ← setLIntegral_const]
  exact lintegral_mono_ae ae_essInf_le

/-- Ball form of the essential-infimum bound against weighted measure. -/
theorem volume_ball_mul_essInf_div_withDensity_le_one {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (w : E → ℝ≥0∞)
    (c : E) (r : ℝ) :
    (μ (ball c r) * essInf w (μ.restrict (ball c r))) / (μ.withDensity w) (ball c r) ≤ 1 :=
  measure_mul_essInf_div_withDensity_le_one μ w measurableSet_ball

/-- Dual $L^p(w^{1-p})$-to-$w$-measure ratio bound by `(essInf_S w)⁻¹` on any measurable set. -/
theorem rpow_withDensity_rpow_one_sub_div_le_inv_essInf_of_set {μ : Measure X}
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞)
    {p : ℝ} (hp : 1 ≤ p) {S : Set X} (hS : MeasurableSet S)
    (hν_pos : 0 < (μ.withDensity w) S) (hν_top : (μ.withDensity w) S < ∞) :
    ((μ.withDensity (fun x ↦ w x ^ (1 - p))) S / (μ.withDensity w) S) ^ (1 / p) ≤
      (essInf w (μ.restrict S))⁻¹ := by
  have hmul : essInf w (μ.restrict S) * μ S ≤ (μ.withDensity w) S := by
    rw [withDensity_apply _ hS, ← setLIntegral_const]; exact lintegral_mono_ae ae_essInf_le
  rcases eq_or_lt_of_le hp with rfl | hp1
  · rw [show (fun x ↦ w x ^ (1 - (1 : ℝ))) = 1 from by ext; simp, withDensity_one, div_one,
      ENNReal.rpow_one]
    rcases eq_or_ne (essInf w (μ.restrict S)) 0 with h0 | h0; · simp [h0]
    rcases eq_or_ne (essInf w (μ.restrict S)) ∞ with htop | htop
    · rcases eq_or_ne (μ S) 0 with hS0 | hS0; · simp [hS0]
      · rw [htop, ENNReal.top_mul hS0] at hmul; exact absurd hmul (not_le_of_gt hν_top)
    · rw [ENNReal.div_le_iff hν_pos.ne' hν_top.ne, ← ENNReal.div_eq_inv_mul,
        ENNReal.le_div_iff_mul_le (.inl h0) (.inl htop), mul_comm]; exact hmul
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hpt : ∀ᵐ x ∂μ.restrict S, w x ^ (1 - p) ≤ essInf w (μ.restrict S) ^ (-p) * w x := by
    filter_upwards [ae_restrict_of_ae hw_pos,
      ae_essInf_le (f := w) (μ := μ.restrict S)] with x ⟨hx0, hxtop⟩ hxinf
    rw [show (1 : ℝ) - p = -p + 1 by ring, ENNReal.rpow_add _ _ hx0.ne' hxtop.ne, ENNReal.rpow_one]
    refine mul_le_mul_left ?_ (w x)
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hxinf hp_pos.le)
  have hν_le : (μ.withDensity (fun x ↦ w x ^ (1 - p))) S ≤
      essInf w (μ.restrict S) ^ (-p) * (μ.withDensity w) S := by
    rw [withDensity_apply _ hS, withDensity_apply _ hS, ← lintegral_const_mul'' _ hw.restrict]
    exact lintegral_mono_ae hpt
  calc ((μ.withDensity (fun x ↦ w x ^ (1 - p))) S / (μ.withDensity w) S) ^ (1 / p)
    _ ≤ (essInf w (μ.restrict S) ^ (-p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow ((ENNReal.div_le_iff hν_pos.ne' hν_top.ne).mpr hν_le) (by positivity)
    _ = (essInf w (μ.restrict S))⁻¹ := by
        rw [← ENNReal.rpow_mul, neg_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_neg_one]

section AddHaarBalls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem IsMuckenhouptOne.one_le_muckenhouptOneConst_addHaar {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptOne μ w) : 1 ≤ muckenhouptOneConst μ w := by
  have hw2 := hw.isMuckenhouptWeight one_lt_two
  have hB0 : 0 < μ (ball (0 : E) 1) := measure_ball_pos μ 0 one_pos
  have hwB0 := hw2.withDensity_ball_pos hB0
  have hwBt := hw2.withDensity_ball_lt_top one_lt_two one_pos (measure_ball_lt_top (x := (0 : E)))
  have hAt : muckenhouptOneConst μ w ≠ ∞ :=
    (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2.ne
  have havg_ae : ∀ᵐ y ∂μ.restrict (ball (0 : E) 1),
      ⨍⁻ z in ball (0 : E) 1, w z ∂μ ≤ muckenhouptOneConst μ w * w y := by
    filter_upwards [ae_restrict_of_ae (ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul
      hw.2.1), ae_restrict_mem measurableSet_ball] with y hy hyB
    have hle : ⨍⁻ z in ball (0 : E) 1, w z ∂μ ≤ TauCeti.uncenteredMaximalFunction μ w y := by
      simpa only [eNorm_eq_self] using TauCeti.setLAverage_le_uncenteredMaximalFunction μ w hyB
    exact hle.trans hy
  have hint : (μ.withDensity w) (ball (0 : E) 1) ≤
      muckenhouptOneConst μ w * (μ.withDensity w) (ball (0 : E) 1) := by
    calc (μ.withDensity w) (ball (0 : E) 1)
      _ = ∫⁻ _ in ball (0 : E) 1, ⨍⁻ z in ball (0 : E) 1, w z ∂μ ∂μ := by
          rw [withDensity_apply _ measurableSet_ball,
            ← measure_mul_setLAverage _ measure_ball_lt_top.ne, mul_comm, setLIntegral_const]
      _ ≤ ∫⁻ y in ball (0 : E) 1, muckenhouptOneConst μ w * w y ∂μ :=
          lintegral_mono_ae havg_ae
      _ = muckenhouptOneConst μ w * (μ.withDensity w) (ball (0 : E) 1) := by
          rw [lintegral_const_mul' _ _ hAt, withDensity_apply _ measurableSet_ball]
  exact (ENNReal.mul_le_mul_iff_left hwB0.ne' hwBt.ne).mp (by simpa using hint)

theorem IsMuckenhouptOne.setLAverage_le_muckenhouptOneConst_mul_essInf_addHaar {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptOne μ w) (c : E) (r : ℝ) :
    ⨍⁻ y in ball c r, w y ∂μ ≤ muckenhouptOneConst μ w * essInf w (μ.restrict (ball c r)) := by
  have hA0 := (zero_lt_one.trans_le hw.one_le_muckenhouptOneConst_addHaar).ne'
  have hAt := (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2.ne
  have hess : (⨍⁻ z in ball c r, w z ∂μ) / muckenhouptOneConst μ w ≤
      essInf w (μ.restrict (ball c r)) := le_essInf_of_ae_le _ <| by
    filter_upwards [ae_restrict_of_ae (ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul
      hw.2.1), ae_restrict_mem measurableSet_ball] with y hy hyB
    have hle : ⨍⁻ z in ball c r, w z ∂μ ≤ TauCeti.uncenteredMaximalFunction μ w y := by
      simpa only [eNorm_eq_self] using TauCeti.setLAverage_le_uncenteredMaximalFunction μ w hyB
    exact ENNReal.div_le_of_le_mul' (hle.trans hy)
  exact (ENNReal.mul_div_cancel hA0 hAt).symm.trans_le (mul_le_mul_right hess _)

theorem IsMuckenhouptOne.essInf_ball_pos_addHaar {w : E → ℝ≥0∞} (hw : IsMuckenhouptOne μ w)
    (c : E) {r : ℝ} (hr : 0 < r) : 0 < essInf w (μ.restrict (ball c r)) := by
  have hwB0 := (hw.isMuckenhouptWeight one_lt_two).withDensity_ball_pos (measure_ball_pos μ c hr)
  have havg0 : 0 < ⨍⁻ y in ball c r, w y ∂μ := by
    rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
    exact ENNReal.div_pos hwB0.ne' measure_ball_lt_top.ne
  have hle := hw.setLAverage_le_muckenhouptOneConst_mul_essInf_addHaar c r
  by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0; rw [h0, mul_zero] at hle
  exact havg0.not_ge hle

theorem IsMuckenhouptOne.essInf_ball_lt_top_addHaar {w : E → ℝ≥0∞} (hw : IsMuckenhouptOne μ w)
    (c : E) {r : ℝ} (hr : 0 < r) : essInf w (μ.restrict (ball c r)) < ∞ := by
  have hB0 : 0 < μ (ball c r) := measure_ball_pos μ c hr
  have hwBt := (hw.isMuckenhouptWeight one_lt_two).withDensity_ball_lt_top one_lt_two hr
    (measure_ball_lt_top (x := c))
  have hle : essInf w (μ.restrict (ball c r)) * μ (ball c r) ≤ (μ.withDensity w) (ball c r) := by
    rw [withDensity_apply _ measurableSet_ball, ← setLIntegral_const]
    exact lintegral_mono_ae ae_essInf_le
  exact ((ENNReal.le_div_iff_mul_le (.inl hB0.ne') (.inl measure_ball_lt_top.ne)).mpr
    hle).trans_lt (ENNReal.div_lt_top hwBt.ne hB0.ne')

/-- **Quantitative $A_p$ ball scaling** (`1 < p`, `t ≥ 1`, `r > 0`). -/
theorem IsMuckenhouptWeight.withDensity_ball_scale_le {p : ℝ} (hp : 1 < p) {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) (c : E) {t r : ℝ} (ht : 1 ≤ t) (hr : 0 < r) :
    (μ.withDensity w) (ball c (t * r)) ≤
      ENNReal.ofReal (t ^ (p * finrank ℝ E)) * muckenhouptConst μ p w *
        (μ.withDensity w) (ball c r) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hB0 : 0 < μ (ball c r) := measure_ball_pos μ c hr
  have hconc := hw.rpow_div_measure_mul_withDensity_ball_le hp (mul_pos ht0 hr)
    (measure_ball_pos μ c (mul_pos ht0 hr)) measure_ball_lt_top.ne measurableSet_ball
    (ball_subset_ball (le_mul_of_one_le_left hr.le ht))
  have htn : (0 : ℝ≥0∞) < ENNReal.ofReal (t ^ finrank ℝ E) :=
    ENNReal.ofReal_pos.mpr (pow_pos ht0 _)
  have hdiv : μ (ball c r) / μ (ball c (t * r)) = (ENNReal.ofReal (t ^ finrank ℝ E))⁻¹ := by
    rw [μ.addHaar_ball_mul_of_pos c ht0 r, ← Measure.addHaar_ball_center μ c,
      ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inl htn.ne') (.inl ENNReal.ofReal_ne_top),
      mul_assoc, ENNReal.inv_mul_cancel hB0.ne' measure_ball_lt_top.ne, mul_one]
  have hpow : ENNReal.ofReal (t ^ (p * finrank ℝ E)) *
      (μ (ball c r) / μ (ball c (t * r))) ^ p = 1 := by
    rw [hdiv, ENNReal.inv_rpow, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg ht0.le _) hp0.le,
      ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, mul_comm (finrank ℝ E : ℝ) p]
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht0 _)).ne'
      ENNReal.ofReal_ne_top
  calc (μ.withDensity w) (ball c (t * r))
    _ = ENNReal.ofReal (t ^ (p * finrank ℝ E)) *
          ((μ (ball c r) / μ (ball c (t * r))) ^ p * (μ.withDensity w) (ball c (t * r))) := by
        rw [← mul_assoc, hpow, one_mul]
    _ ≤ ENNReal.ofReal (t ^ (p * finrank ℝ E)) * muckenhouptConst μ p w *
          (μ.withDensity w) (ball c r) := by
        rw [mul_assoc]; exact mul_le_mul_right hconc _

/-- **Sharp $A_1$ ball scaling** (`t ≥ 1`, `r > 0`). -/
theorem IsMuckenhouptOne.withDensity_ball_scale_le {w : E → ℝ≥0∞} (hw : IsMuckenhouptOne μ w)
    (c : E) {t r : ℝ} (ht : 1 ≤ t) (hr : 0 < r) :
    (μ.withDensity w) (ball c (t * r)) ≤
      ENNReal.ofReal (t ^ finrank ℝ E) * muckenhouptOneConst μ w *
        (μ.withDensity w) (ball c r) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hess : essInf w (μ.restrict (ball c (t * r))) ≤ essInf w (μ.restrict (ball c r)) :=
    essInf_antitone_measure (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono (ball_subset_ball (le_mul_of_one_le_left hr.le ht)) le_rfl))
  have hmul : essInf w (μ.restrict (ball c r)) * μ (ball c r) ≤ (μ.withDensity w) (ball c r) := by
    rw [withDensity_apply _ measurableSet_ball, ← setLIntegral_const]
    exact lintegral_mono_ae ae_essInf_le
  conv_lhs => rw [withDensity_apply _ measurableSet_ball,
    ← measure_mul_setLAverage _ measure_ball_lt_top.ne,
    μ.addHaar_ball_mul_of_pos c ht0 r, ← Measure.addHaar_ball_center μ c]
  calc ENNReal.ofReal (t ^ finrank ℝ E) * μ (ball c r) * ⨍⁻ y in ball c (t * r), w y ∂μ
    _ ≤ ENNReal.ofReal (t ^ finrank ℝ E) * μ (ball c r) *
          (muckenhouptOneConst μ w * essInf w (μ.restrict (ball c (t * r)))) := by
        gcongr; exact hw.setLAverage_le_muckenhouptOneConst_mul_essInf_addHaar c (t * r)
    _ = ENNReal.ofReal (t ^ finrank ℝ E) * muckenhouptOneConst μ w *
          (essInf w (μ.restrict (ball c (t * r))) * μ (ball c r)) := by ring
    _ ≤ ENNReal.ofReal (t ^ finrank ℝ E) * muckenhouptOneConst μ w *
          (μ.withDensity w) (ball c r) := by gcongr; exact (mul_le_mul_left hess _).trans hmul

/-- **Mean oscillation via $A_1$-weighted BMO** on a single ball. -/
theorem IsMuckenhouptOne.setLAverage_enorm_sub_setAverage_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {w : E → ℝ≥0∞} (hw : IsMuckenhouptOne μ w) (f : E → F) (c : E) (r : ℝ) :
    ⨍⁻ x in ball c r, ‖f x - ⨍ z in ball c r, f z ∂μ‖ₑ ∂μ ≤
      muckenhouptOneConst μ w * essInf w (μ.restrict (ball c r)) * weightedBMOSeminorm w f μ := by
  rcases le_or_gt r 0 with hr | hr; · simp [ball_eq_empty.2 hr]
  have hw2 := hw.isMuckenhouptWeight one_lt_two
  have hν0 := hw2.withDensity_ball_pos (measure_ball_pos μ c hr)
  have hνt := hw2.withDensity_ball_lt_top one_lt_two hr (measure_ball_lt_top (x := c))
  have hb := ball_le_weightedBMOSeminorm w f μ c r
  rw [withDensity_apply _ measurableSet_ball] at hb
  rw [setLAverage_eq, div_eq_div_mul_div_enn hν0.ne' hνt.ne,
    withDensity_apply _ measurableSet_ball, ← setLAverage_eq]
  exact mul_le_mul (hw.setLAverage_le_muckenhouptOneConst_mul_essInf_addHaar c r) hb zero_le zero_le

/-- **Concentric dyadic-ball mean-oscillation growth** for `w ∈ A_1(μ)`. -/
theorem IsMuckenhouptOne.setLAverage_enorm_sub_setAverage_two_pow_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptOne μ w) {f : E → F}
    (hf : AEStronglyMeasurable f μ) (c : E) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ⨍⁻ x in ball c (2 ^ k * r), ‖f x - ⨍ z in ball c r, f z ∂μ‖ₑ ∂μ ≤
      (1 + k * 2 ^ finrank ℝ E) * muckenhouptOneConst μ w *
        essInf w (μ.restrict (ball c r)) * weightedBMOSeminorm w f μ := by
  let n := finrank ℝ E; let A := muckenhouptOneConst μ w
  let m₀ := essInf w (μ.restrict (ball c r)); let M := weightedBMOSeminorm w f μ
  have hess_mono : ∀ m : ℕ, essInf w (μ.restrict (ball c (2 ^ m * r))) ≤ m₀ := fun m ↦
    essInf_antitone_measure (Measure.absolutelyContinuous_of_le (Measure.restrict_mono
      (ball_subset_ball (le_mul_of_one_le_left hr.le (one_le_pow₀ one_le_two))) le_rfl))
  have h0m : ∀ m : ℕ,
      ⨍⁻ x in ball c (2 ^ m * r), ‖f x - ⨍ z in ball c (2 ^ m * r), f z ∂μ‖ₑ ∂μ ≤
        A * m₀ * M := fun m ↦
    (hw.setLAverage_enorm_sub_setAverage_le f c (2 ^ m * r)).trans
      (mul_le_mul_left (mul_le_mul_right (hess_mono m) A) M)
  have hstep : ∀ j : ℕ,
      ‖(⨍ z in ball c (2 ^ j * r), f z ∂μ) - ⨍ z in ball c (2 ^ (j + 1) * r), f z ∂μ‖ₑ ≤
        2 ^ n * (A * m₀ * M) := fun j ↦ by
    have hsub : ball c (2 ^ j * r) ⊆ ball c (2 ^ (j + 1) * r) := ball_subset_ball
      (by rw [pow_succ', mul_assoc]; exact le_mul_of_one_le_left (by positivity) one_le_two)
    have h0 : μ (ball c (2 ^ j * r)) ≠ 0 := (measure_ball_pos μ c (by positivity)).ne'
    refine (TauCeti.enorm_setAverage_sub_le_of_subset hsub h0 measure_ball_lt_top.ne
      hf.restrict _).trans ?_
    rw [show (2 : ℝ) ^ (j + 1) * r = 2 * (2 ^ j * r) by ring,
      μ.addHaar_ball_mul_of_pos c two_pos, ← Measure.addHaar_ball_center μ c,
      ENNReal.ofReal_pow zero_le_two, ENNReal.mul_div_cancel_right h0 measure_ball_lt_top.ne]
    norm_num
    rw [show 2 * (2 ^ j * r) = 2 ^ (j + 1) * r by ring]
    exact mul_le_mul_right (h0m (j + 1)) _
  have hind : ∀ m : ℕ,
      ‖(⨍ z in ball c (2 ^ m * r), f z ∂μ) - ⨍ z in ball c r, f z ∂μ‖ₑ ≤
        m * 2 ^ n * (A * m₀ * M) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      calc ‖(⨍ z in ball c (2 ^ (m + 1) * r), f z ∂μ) - ⨍ z in ball c r, f z ∂μ‖ₑ
        _ ≤ ‖(⨍ z in ball c (2 ^ m * r), f z ∂μ) - ⨍ z in ball c (2 ^ (m + 1) * r), f z ∂μ‖ₑ +
              ‖(⨍ z in ball c (2 ^ m * r), f z ∂μ) - ⨍ z in ball c r, f z ∂μ‖ₑ := by
            rw [eNorm_sub_rev (⨍ z in ball c (2 ^ m * r), f z ∂μ)
              (⨍ z in ball c (2 ^ (m + 1) * r), f z ∂μ)]
            exact (eNorm_add_le _ _).trans_eq' (congrArg eNorm (sub_add_sub_cancel _ _ _))
        _ ≤ 2 ^ n * (A * m₀ * M) + (m : ℝ≥0∞) * 2 ^ n * (A * m₀ * M) :=
            add_le_add (hstep m) ih
        _ = ((m + 1 : ℕ) : ℝ≥0∞) * 2 ^ n * (A * m₀ * M) := by push_cast; ring
  have hk0 : μ (ball c (2 ^ k * r)) ≠ 0 := (measure_ball_pos μ c (by positivity)).ne'
  have htri : ⨍⁻ x in ball c (2 ^ k * r), ‖f x - ⨍ z in ball c r, f z ∂μ‖ₑ ∂μ ≤
      ⨍⁻ x in ball c (2 ^ k * r), ‖f x - ⨍ z in ball c (2 ^ k * r), f z ∂μ‖ₑ ∂μ +
        ‖(⨍ z in ball c (2 ^ k * r), f z ∂μ) - ⨍ z in ball c r, f z ∂μ‖ₑ := by
    have hm := setLAverage_mono_ae (μ := μ) (s := ball c (2 ^ k * r)) (.of_forall fun x ↦
      (eNorm_add_le _ _).trans_eq' (congrArg eNorm (sub_add_sub_cancel
        (f x) (⨍ z in ball c (2 ^ k * r), f z ∂μ) (⨍ z in ball c r, f z ∂μ))))
    simp only [setLAverage_eq] at hm
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, ENNReal.add_div,
      ENNReal.mul_div_cancel_right hk0 measure_ball_lt_top.ne] at hm
    simpa only [← setLAverage_eq] using hm
  exact htri.trans ((add_le_add (h0m k) (hind k)).trans_eq (by dsimp only [A, m₀, M, n]; ring))

/-- **Polynomial tail integrability** for functions in $A_1$-weighted $\mathrm{BMO}(w)$. -/
theorem IsMuckenhouptOne.integrable_tail_of_memWeightedBMO {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {w : E → ℝ≥0∞} (hw : IsMuckenhouptOne μ w) {f : E → F}
    (hf : MemWeightedBMO w f μ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + δ)) * ‖f y‖) μ := by
  let n := finrank ℝ E
  refine ⟨((Continuous.rpow_const (continuous_const.add continuous_norm) fun _ ↦
    Or.inl (by positivity : (0 : ℝ) < 1 + ‖_‖).ne').measurable.aemeasurable.mul
    hf.locallyIntegrable.aestronglyMeasurable.norm.aemeasurable).aestronglyMeasurable, ?_⟩
  let S : ℕ → Set E := fun k ↦ ball (0 : E) (2 ^ (k + 1)) \ ball (0 : E) (2 ^ k)
  have hcover : (univ : Set E) = ball (0 : E) 1 ∪ ⋃ k : ℕ, S k := by
    ext y
    simp only [mem_univ, true_iff, mem_union, mem_ball_zero_iff, mem_iUnion, Set.mem_sdiff, S]
    by_cases hy : ‖y‖ < 1; · exact Or.inl hy
    · classical
      have hex := pow_unbounded_of_one_lt ‖y‖ one_lt_two
      have hm0 : 0 < Nat.find hex := by
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0
        exact hy (by simpa [h0] using Nat.find_spec hex)
      refine Or.inr ⟨Nat.find hex - 1, ?_, Nat.find_min hex (Nat.sub_lt hm0 zero_lt_one)⟩
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]; exact Nat.find_spec hex
  let f₀ := ⨍ z in ball (0 : E) 1, f z ∂μ
  let C₀ := muckenhouptOneConst μ w * essInf w (μ.restrict (ball (0 : E) 1)) *
    weightedBMOSeminorm w f μ
  have hC₀t : C₀ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2
    (hw.essInf_ball_lt_top_addHaar 0 one_pos)) hf.seminorm_lt_top
  have hB1 : ∫⁻ y in ball (0 : E) 1, ‖(1 + ‖y‖) ^ (-((n : ℝ) + δ)) * ‖f y‖‖ₑ ∂μ < ∞ := by
    have hle : ∀ y : E, ‖(1 + ‖y‖) ^ (-((n : ℝ) + δ)) * ‖f y‖‖ₑ ≤ ‖f y‖ₑ := fun y ↦ by
      rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)),
        ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), ofReal_norm (f y)]
      exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)))
    exact ((lintegral_mono hle).trans (lintegral_mono_set ball_subset_closedBall)).trans_lt
      (hf.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 1)).2
  let K := 2 ^ n * μ (ball (0 : E) 1) * (C₀ + ‖f₀‖ₑ + C₀ * 2 ^ n)
  have hKt : K < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by finiteness) measure_ball_lt_top)
    (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hC₀t, eNorm_lt_top⟩,
      ENNReal.mul_lt_top hC₀t (by finiteness)⟩)
  have hhs : ∀ k : ℕ, ∫⁻ y in S k, ‖(1 + ‖y‖) ^ (-((n : ℝ) + δ)) * ‖f y‖‖ₑ ∂μ ≤
      K * ENNReal.ofReal (((k : ℝ) + 1) * (2 ^ (-δ)) ^ k) := fun k ↦ by
    let ck := ENNReal.ofReal ((2 ^ (-((n : ℝ) + δ))) ^ k)
    have hk_bd : ∀ y ∈ S k,
        ‖(1 + ‖y‖) ^ (-((n : ℝ) + δ)) * ‖f y‖‖ₑ ≤ ck * (‖f y - f₀‖ₑ + ‖f₀‖ₑ) := fun y hy ↦ by
      have hy_lo : (2 : ℝ) ^ k ≤ ‖y‖ := by simpa [S, Set.mem_sdiff, mem_ball_zero_iff] using hy.2
      have hpow : (1 + ‖y‖) ^ (-((n : ℝ) + δ)) ≤ (2 ^ (-((n : ℝ) + δ))) ^ k :=
        (Real.rpow_le_rpow_of_nonpos (x := (2 : ℝ) ^ k) (y := 1 + ‖y‖) (z := -((n : ℝ) + δ))
          (by positivity) (by linarith) (by linarith)).trans_eq
          (by rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ),
            Real.rpow_mul zero_le_two, Real.rpow_natCast])
      rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)),
        ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), ofReal_norm (f y)]
      exact mul_le_mul (ENNReal.ofReal_le_ofReal hpow) ((eNorm_add_le (f y - f₀) f₀).trans_eq'
        (by rw [sub_add_cancel])) zero_le zero_le
    have hvol : μ (ball (0 : E) (2 ^ (k + 1) * 1)) = (2 ^ n) ^ (k + 1) * μ (ball (0 : E) 1) := by
      rw [μ.addHaar_ball_mul_of_pos 0 (by positivity) 1, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow zero_le_two, pow_right_comm]; dsimp only [n]; simp
    have hdrift : ⨍⁻ y in ball (0 : E) (2 ^ (k + 1) * 1), (‖f y - f₀‖ₑ + ‖f₀‖ₑ) ∂μ ≤
        (1 + ((k : ℝ≥0∞) + 1) * 2 ^ n) * C₀ + ‖f₀‖ₑ := by
      have h0 : μ (ball (0 : E) (2 ^ (k + 1) * 1)) ≠ 0 :=
        (measure_ball_pos μ 0 (by positivity)).ne'
      rw [setLAverage_eq, lintegral_add_right _ measurable_const, setLIntegral_const,
        ENNReal.add_div, ENNReal.mul_div_cancel_right h0 measure_ball_lt_top.ne, ← setLAverage_eq]
      have h2p := hw.setLAverage_enorm_sub_setAverage_two_pow_le
        hf.locallyIntegrable.aestronglyMeasurable 0 one_pos (k + 1)
      push_cast at h2p; dsimp only [C₀, n]; simp only [mul_assoc] at h2p ⊢
      exact add_le_add_left h2p _
    have hscale : ck * (2 ^ n) ^ (k + 1) = 2 ^ n * ENNReal.ofReal ((2 ^ (-δ)) ^ k) := by
      have h2n : (2 : ℝ≥0∞) ^ n = ENNReal.ofReal ((2 : ℝ) ^ n) := by simp
      dsimp [ck]; rw [h2n, ← ENNReal.ofReal_pow (pow_nonneg zero_le_two _),
        ← ENNReal.ofReal_mul (pow_nonneg (Real.rpow_nonneg zero_le_two _) _),
        ← ENNReal.ofReal_mul (pow_nonneg zero_le_two _)]
      congr 1; simp only [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add two_pos]; congr 1; push_cast; ring
    have hkle : (1 + ((k : ℝ≥0∞) + 1) * 2 ^ n) * C₀ + ‖f₀‖ₑ ≤
        (C₀ + ‖f₀‖ₑ + C₀ * 2 ^ n) * ENNReal.ofReal ((k : ℝ) + 1) := by
      rw [← show (k : ℝ≥0∞) + 1 = ENNReal.ofReal ((k : ℝ) + 1) by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]]
      calc (1 + ((k : ℝ≥0∞) + 1) * 2 ^ n) * C₀ + ‖f₀‖ₑ
        _ = (C₀ + ‖f₀‖ₑ) + ((k : ℝ≥0∞) + 1) * (C₀ * 2 ^ n) := by ring
        _ ≤ ((k : ℝ≥0∞) + 1) * (C₀ + ‖f₀‖ₑ) + ((k : ℝ≥0∞) + 1) * (C₀ * 2 ^ n) := by
            gcongr; exact le_mul_of_one_le_left zero_le le_add_self
        _ = (C₀ + ‖f₀‖ₑ + C₀ * 2 ^ n) * ((k : ℝ≥0∞) + 1) := by ring
    calc ∫⁻ y in S k, ‖(1 + ‖y‖) ^ (-((n : ℝ) + δ)) * ‖f y‖‖ₑ ∂μ
      _ ≤ ∫⁻ y in ball (0 : E) (2 ^ (k + 1) * 1), ck * (‖f y - f₀‖ₑ + ‖f₀‖ₑ) ∂μ :=
          (lintegral_mono_ae ((ae_restrict_mem (measurableSet_ball.diff
            measurableSet_ball)).mono hk_bd)).trans
            (lintegral_mono_set fun _ hy ↦ by simpa using hy.1)
      _ = ck * (μ (ball (0 : E) (2 ^ (k + 1) * 1)) *
            ⨍⁻ y in ball (0 : E) (2 ^ (k + 1) * 1), (‖f y - f₀‖ₑ + ‖f₀‖ₑ) ∂μ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            measure_mul_setLAverage _ measure_ball_lt_top.ne]
      _ ≤ ck * ((2 ^ n) ^ (k + 1) * μ (ball (0 : E) 1) *
            ((1 + ((k : ℝ≥0∞) + 1) * 2 ^ n) * C₀ + ‖f₀‖ₑ)) := by rw [hvol]; gcongr
      _ = 2 ^ n * μ (ball (0 : E) 1) * ((1 + ((k : ℝ≥0∞) + 1) * 2 ^ n) * C₀ + ‖f₀‖ₑ) *
            ENNReal.ofReal ((2 ^ (-δ)) ^ k) := by rw [← mul_assoc ck, ← mul_assoc ck, hscale]; ring
      _ ≤ K * ENNReal.ofReal (((k : ℝ) + 1) * (2 ^ (-δ)) ^ k) := by
          rw [ENNReal.ofReal_mul (by positivity)]
          calc _ ≤ 2 ^ n * μ (ball (0 : E) 1) * ((C₀ + ‖f₀‖ₑ + C₀ * 2 ^ n) *
                ENNReal.ofReal ((k : ℝ) + 1)) * ENNReal.ofReal ((2 ^ (-δ)) ^ k) := by gcongr
            _ = _ := by dsimp [K]; ring
  have htsum : ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 1) * (2 ^ (-δ)) ^ k) < ∞ := by
    have hq0 : 0 ≤ (2 : ℝ) ^ (-δ) := by positivity
    have hqt : (2 : ℝ) ^ (-δ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ)
    have h1 : Summable (fun k : ℕ ↦ (k : ℝ) * ((2 : ℝ) ^ (-δ)) ^ k) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := (2 : ℝ) ^ (-δ))
        (by simpa [Real.norm_of_nonneg hq0] using hqt)
    have hsum : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * ((2 : ℝ) ^ (-δ)) ^ k) :=
      (h1.add (summable_geometric_of_lt_one hq0 hqt)).congr fun k ↦ by ring
    exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp
      (hsum.congr fun k ↦ (Real.coe_toNNReal _ (by positivity)).symm)))
  rw [hasFiniteIntegral_iff_eNorm, ← setLIntegral_univ, hcover]
  calc ∫⁻ y in ball (0 : E) 1 ∪ ⋃ k : ℕ, S k, ‖(1 + ‖y‖) ^ (-((n : ℝ) + δ)) * ‖f y‖‖ₑ ∂μ
    _ ≤ ∫⁻ y in ball (0 : E) 1, ‖(1 + ‖y‖) ^ (-((n : ℝ) + δ)) * ‖f y‖‖ₑ ∂μ +
          K * ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 1) * (2 ^ (-δ)) ^ k) := by
        rw [← ENNReal.tsum_mul_left]
        exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl
          ((lintegral_iUnion_le S _).trans (tsum_le_tsum hhs)))
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hB1, ENNReal.mul_lt_top hKt htsum⟩

end AddHaarBalls

end EssInfAndScaling

end MeasureTheory

end
