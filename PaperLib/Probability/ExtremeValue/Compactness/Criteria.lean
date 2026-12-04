module

public import PaperLib.Probability.ExtremeValue.Compactness.Basic
public import PaperLib.Probability.Cdf.SurvivalInverse

import PaperLib.Probability.ExtremeValue.VonMises
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Dirac

/-!
# De Haan–Resnick Integral-Survival Criterion for Stochastic Compactness

De Haan and Resnick's (1984) Theorem 4 sufficient criterion for stochastic compactness of sample
maxima (`isStochasticallyCompactAlong_of_integral_survivalFun_ratio_bounds` and
`isStochasticallyCompact_of_integral_survivalFun_ratio_bounds`), proved via right-derivative
differential comparison bounds for tail-power integrals and Prokhorov weak sequential compactness in
`ProbabilityMeasure ℝ`.

## Main declarations

* `ProbabilityTheory.isStochasticallyCompactAlong_of_integral_survivalFun_ratio_bounds`:
  stochastic compactness along explicit generalized-survival quantiles `b k` and tail-integral
  scales `a k` when `0 < liminf R_δ` and `limsup R_δ < 1`.
* `ProbabilityTheory.isStochasticallyCompact_of_integral_survivalFun_ratio_bounds`:
  existential form asserting `IsStochasticallyCompact μ`.
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### De Haan–Resnick (1984) Theorem 4: Integral-Survival Criterion -/

section DeHaanResnickTheorem4

private lemma integrableOn_survivalFun_rpow_Ioi_of_zero {μ : Measure ℝ} {p : ℝ} (hp : 0 < p)
    (hint : IntegrableOn (fun y ↦ survivalFun μ y ^ p) (Ioi 0)) (x : ℝ) :
    IntegrableOn (fun y ↦ survivalFun μ y ^ p) (Ioi x) := by
  rcases le_or_gt 0 x with hx0 | hx0
  · exact hint.mono_set (Ioi_subset_Ioi hx0)
  · have hIoc : IntegrableOn (fun y ↦ survivalFun μ y ^ p) (Ioc x 0) :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
        ((measurable_survivalFun μ).pow_const p).aestronglyMeasurable (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (rpow_nonneg (survivalFun_nonneg μ y) p)]
          exact rpow_le_one (survivalFun_nonneg μ y) (survivalFun_le_one μ y) hp.le)
    rw [← Ioc_union_Ioi_eq_Ioi hx0.le]; exact hIoc.union hint

private lemma integrableOn_survivalFun_rpow_succ_Ioi {μ : Measure ℝ} {p : ℝ}
    (hint : IntegrableOn (fun y ↦ survivalFun μ y ^ p) (Ioi 0)) (x : ℝ) (hp : 0 < p) :
    IntegrableOn (fun y ↦ survivalFun μ y ^ (p + 1)) (Ioi x) := by
  refine (integrableOn_survivalFun_rpow_Ioi_of_zero hp hint x).mono'
    ((measurable_survivalFun μ).pow_const (p + 1)).aestronglyMeasurable ?_
  filter_upwards with y; have hS_nn := survivalFun_nonneg μ y
  rw [Real.norm_of_nonneg (rpow_nonneg hS_nn (p + 1)), rpow_add_one' hS_nn (by linarith)]
  exact mul_le_of_le_one_right (rpow_nonneg hS_nn p) (survivalFun_le_one μ y)

private lemma setIntegral_survivalFun_rpow_pos {μ : Measure ℝ} (htop : rightEndpoint μ = ⊤)
    {p : ℝ} (hp : 0 < p) (hint : IntegrableOn (fun y ↦ survivalFun μ y ^ p) (Ioi 0)) (x : ℝ) :
    0 < ∫ y in Ioi x, survivalFun μ y ^ p := by
  have hx := integrableOn_survivalFun_rpow_Ioi_of_zero hp hint x
  have hc_pos : 0 < survivalFun μ (x + 1) ^ p := rpow_pos_of_pos
    (survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop (x + 1))) p
  have hmono_Ioc : ∫ _ in Ioc x (x + 1), survivalFun μ (x + 1) ^ p ≤
      ∫ y in Ioc x (x + 1), survivalFun μ y ^ p :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hx.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      fun _ hy ↦ rpow_le_rpow (survivalFun_nonneg μ _) (antitone_survivalFun μ hy.2) hp.le
  have hconst_eq : ∫ _ in Ioc x (x + 1), survivalFun μ (x + 1) ^ p = survivalFun μ (x + 1) ^ p := by
    simp [Real.volume_real_Ioc_of_le (by linarith : x ≤ x + 1)]
  have hIoc_le_Ioi : ∫ y in Ioc x (x + 1), survivalFun μ y ^ p ≤
      ∫ y in Ioi x, survivalFun μ y ^ p :=
    setIntegral_mono_set hx (ae_of_all _ fun y ↦ rpow_nonneg (survivalFun_nonneg μ y) p)
      (Eventually.of_forall fun _ hy ↦ Ioc_subset_Ioi_self hy)
  linarith

private lemma continuous_setIntegral_survivalFun_rpow {μ : Measure ℝ} {p : ℝ} (hp : 0 < p)
    (hint : IntegrableOn (fun y ↦ survivalFun μ y ^ p) (Ioi 0)) :
    Continuous (fun x ↦ ∫ y in Ioi x, survivalFun μ y ^ p) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε / 2, half_pos hε, fun {x} hx ↦ ?_⟩
  have hdiff (a b : ℝ) (hab : a ≤ b) :
      0 ≤ (∫ y in Ioi a, survivalFun μ y ^ p) - ∫ y in Ioi b, survivalFun μ y ^ p ∧
        (∫ y in Ioi a, survivalFun μ y ^ p) - ∫ y in Ioi b, survivalFun μ y ^ p ≤ b - a := by
    have ha := integrableOn_survivalFun_rpow_Ioi_of_zero hp hint a
    rw [intervalIntegral.integral_Ioi_sub_Ioi ha hab, intervalIntegral.integral_of_le hab]
    refine ⟨setIntegral_nonneg measurableSet_Ioc fun y _ ↦ rpow_nonneg (survivalFun_nonneg μ y) p,
      (setIntegral_mono_on (ha.mono_set Ioc_subset_Ioi_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))) measurableSet_Ioc
        fun y _ ↦ rpow_le_one (survivalFun_nonneg μ y) (survivalFun_le_one μ y) hp.le).trans_eq
        ?_⟩; simp [Real.volume_real_Ioc_of_le hab]
  rw [Real.dist_eq] at hx ⊢; rcases le_total x x₀ with hle | hge
  · obtain ⟨h0, hle'⟩ := hdiff x x₀ hle
    have hx' : x₀ - x < ε / 2 := by
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hx
    rw [abs_of_nonneg h0]; linarith
  · obtain ⟨h0, hle'⟩ := hdiff x₀ x hge
    have hx' : x - x₀ < ε / 2 := by rwa [abs_of_nonneg (sub_nonneg.mpr hge)] at hx
    rw [abs_sub_comm, abs_of_nonneg h0]; linarith

private lemma hasDerivWithinAt_Ioi_setIntegral_survivalFun_rpow {μ : Measure ℝ} {p : ℝ} (hp : 0 < p)
    (hint : IntegrableOn (fun y ↦ survivalFun μ y ^ p) (Ioi 0)) (t : ℝ) :
    HasDerivWithinAt (fun x ↦ ∫ y in Ioi x, survivalFun μ y ^ p)
      (-(survivalFun μ t ^ p)) (Ioi t) t := by
  have hsub (x : ℝ) (hx : t ≤ x) :
      (∫ y in Ioi x, survivalFun μ y ^ p) - ∫ y in Ioi t, survivalFun μ y ^ p =
        -(∫ y in t..x, survivalFun μ y ^ p) := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi
      (integrableOn_survivalFun_rpow_Ioi_of_zero hp hint t) hx, neg_sub]
  rw [hasDerivWithinAt_iff_tendsto_slope, slope_fun_def_field]
  have h_tend_rc : Tendsto (fun x ↦ survivalFun μ x ^ p) (𝓝[>] t) (𝓝 (survivalFun μ t ^ p)) :=
    ((rightContinuous_survivalFun μ t).rpow_const (Or.inr hp.le)).mono_left
      (nhdsWithin_mono t Ioi_subset_Ici_self)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (h_tend_rc.eventually (Metric.ball_mem_nhds (survivalFun μ t ^ p) hε))
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun {x} ⟨hx_ball, hx_Ioi⟩ ↦ ?_⟩
  have htx : t < x := hx_Ioi.1
  change dist (((∫ y in Ioi x, survivalFun μ y ^ p) - ∫ y in Ioi t, survivalFun μ y ^ p) / (x - t))
    (-(survivalFun μ t ^ p)) < ε
  rw [Real.dist_eq, hsub x htx.le, neg_div, sub_neg_eq_add]
  have hmeas_int : IntegrableOn (fun y ↦ survivalFun μ y ^ p) (Ioc t x) :=
    (integrableOn_survivalFun_rpow_Ioi_of_zero hp hint t).mono_set
      (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi le_rfl))
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ survivalFun μ t ^ p) (Ioc t x) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hx_bd : |survivalFun μ x ^ p - survivalFun μ t ^ p| < ε := by
    simpa [Real.dist_eq] using hball ⟨hx_ball, htx⟩
  have h_int_eq : -((∫ y in t..x, survivalFun μ y ^ p) / (x - t)) + survivalFun μ t ^ p =
      -((∫ y in Ioc t x, (survivalFun μ y ^ p - survivalFun μ t ^ p)) / (x - t)) := by
    rw [intervalIntegral.integral_of_le htx.le, integral_sub hmeas_int hconst_int]
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
      Real.volume_real_Ioc_of_le htx.le, smul_eq_mul]; field_simp [(sub_pos.mpr htx).ne']; ring
  rw [h_int_eq, abs_neg, abs_div, abs_of_pos (sub_pos.mpr htx), div_lt_iff₀ (sub_pos.mpr htx)]
  have h_abs_le : |∫ y in Ioc t x, (survivalFun μ y ^ p - survivalFun μ t ^ p)| ≤
      ∫ y in Ioc t x, |survivalFun μ y ^ p - survivalFun μ t ^ p| := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun y ↦ survivalFun μ y ^ p - survivalFun μ t ^ p)
  have h_int_abs_le : ∫ y in Ioc t x, |survivalFun μ y ^ p - survivalFun μ t ^ p| ≤
      ∫ y in Ioc t x, |survivalFun μ x ^ p - survivalFun μ t ^ p| := by
    refine setIntegral_mono_on (hmeas_int.sub hconst_int).norm
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun y hy ↦ ?_
    have h1 := rpow_le_rpow (survivalFun_nonneg μ _) (antitone_survivalFun μ hy.2) hp.le
    have h2 := rpow_le_rpow (survivalFun_nonneg μ _) (antitone_survivalFun μ hy.1.le) hp.le
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have h_const_abs : ∫ y in Ioc t x, |survivalFun μ x ^ p - survivalFun μ t ^ p| =
      (x - t) * |survivalFun μ x ^ p - survivalFun μ t ^ p| := by
    simp [Real.volume_real_Ioc_of_le htx.le]
  have hmul : (x - t) * |survivalFun μ x ^ p - survivalFun μ t ^ p| < ε * (x - t) := by
    rw [mul_comm]; exact mul_lt_mul_of_pos_right hx_bd (sub_pos.mpr htx)
  linarith

private lemma setIntegral_rpow_succ_le_survivalFun_mul {μ : Measure ℝ} {δ : ℝ} (hδ : 1 < δ)
    (hint : IntegrableOn (fun y ↦ survivalFun μ y ^ (δ - 1)) (Ioi 0)) (x : ℝ) :
    ∫ y in Ioi x, survivalFun μ y ^ δ ≤
      survivalFun μ x * ∫ y in Ioi x, survivalFun μ y ^ (δ - 1) := by
  have hint_d : IntegrableOn (fun y ↦ survivalFun μ y ^ δ) (Ioi x) := by
    have heq : (fun y ↦ survivalFun μ y ^ δ) = fun y ↦ survivalFun μ y ^ ((δ - 1) + 1) := by
      ext y; ring_nf
    rw [heq]; exact integrableOn_survivalFun_rpow_succ_Ioi hint x (sub_pos.mpr hδ)
  rw [← integral_const_mul]
  refine setIntegral_mono_on hint_d
    ((integrableOn_survivalFun_rpow_Ioi_of_zero (sub_pos.mpr hδ) hint x).const_mul _)
    measurableSet_Ioi fun y hy ↦ ?_
  have hS_nn := survivalFun_nonneg μ y
  have hpow : survivalFun μ y ^ δ = survivalFun μ y * survivalFun μ y ^ (δ - 1) := by
    calc survivalFun μ y ^ δ = survivalFun μ y ^ ((δ - 1) + 1) := by congr 1; ring
      _ = survivalFun μ y ^ (δ - 1) * survivalFun μ y := rpow_add_one' hS_nn (by linarith)
      _ = survivalFun μ y * survivalFun μ y ^ (δ - 1) := mul_comm _ _
  rw [hpow]
  exact mul_le_mul_of_nonneg_right (antitone_survivalFun μ (mem_Ioi.mp hy).le)
    (rpow_nonneg hS_nn (δ - 1))

private lemma monotoneOn_of_hasDerivWithinAt_Ioi_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ t ∈ Ioo a b, HasDerivWithinAt f (f' t) (Ioi t) t)
    (hf' : ∀ t ∈ Ioo a b, 0 ≤ f' t) : f a ≤ f b := by
  have hle := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := fun t ↦ -f t)
    (g' := fun t ↦ -f' t) (φ := fun _ ↦ (0 : ℝ)) hab hcont.neg
    (fun t ht ↦ (hderiv t ht).neg) (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (fun t ht ↦ neg_nonpos.mpr (hf' t ht))
  simp only [intervalIntegral.integral_zero] at hle; linarith

private lemma survival_rpow_integral_ratio_bounds {μ : Measure ℝ} (htop : rightEndpoint μ = ⊤)
    {δ : ℝ} (hδ : 1 < δ) (hint : IntegrableOn (fun y ↦ survivalFun μ y ^ (δ - 1)) (Ioi 0))
    {x₀ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hbound : ∀ t ≥ x₀,
      let I := fun x ↦ ∫ y in Ioi x, survivalFun μ y ^ (δ - 1)
      let J := fun x ↦ ∫ y in Ioi x, survivalFun μ y ^ δ
      ε < J t / (survivalFun μ t * I t) ∧ J t / (survivalFun μ t * I t) < 1 - ε) :
    let I := fun x ↦ ∫ y in Ioi x, survivalFun μ y ^ (δ - 1)
    let cε := ε / (1 - ε); let Cε := (1 - ε) / ε
    ∀ ⦃x y : ℝ⦄, x₀ ≤ x → x ≤ y →
      cε * (I y / I x) ^ Cε ≤ survivalFun μ y / survivalFun μ x ∧
      survivalFun μ y / survivalFun μ x ≤ Cε * (I y / I x) ^ cε := by
  intro I cε Cε x y hx₀ hxy; have hδ1 : 0 < δ - 1 := sub_pos.mpr hδ
  let J : ℝ → ℝ := fun x ↦ ∫ y in Ioi x, survivalFun μ y ^ δ
  have hint_d : IntegrableOn (fun y ↦ survivalFun μ y ^ δ) (Ioi 0) := by
    have heq : (fun y ↦ survivalFun μ y ^ δ) = fun y ↦ survivalFun μ y ^ ((δ - 1) + 1) := by
      ext z; ring_nf
    rw [heq]; exact integrableOn_survivalFun_rpow_succ_Ioi hint 0 hδ1
  have hS_pos (t : ℝ) : 0 < survivalFun μ t :=
    survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop t)
  have hI_pos (t : ℝ) : 0 < I t := setIntegral_survivalFun_rpow_pos htop hδ1 hint t
  have hJ_pos (t : ℝ) : 0 < J t := setIntegral_survivalFun_rpow_pos htop (by linarith) hint_d t
  have hI_cont := continuous_setIntegral_survivalFun_rpow hδ1 hint
  have hJ_cont := continuous_setIntegral_survivalFun_rpow (by linarith) hint_d
  have h_log_I (t : ℝ) : HasDerivWithinAt (fun u ↦ log (I u))
      (-(survivalFun μ t ^ (δ - 1) / I t)) (Ioi t) t :=
    ((hasDerivWithinAt_Ioi_setIntegral_survivalFun_rpow hδ1 hint t).log
      (hI_pos t).ne').congr_deriv (by ring)
  have h_log_J (t : ℝ) : HasDerivWithinAt (fun u ↦ log (J u))
      (-(survivalFun μ t ^ δ / J t)) (Ioi t) t :=
    ((hasDerivWithinAt_Ioi_setIntegral_survivalFun_rpow (by linarith) hint_d t).log
      (hJ_pos t).ne').congr_deriv (by ring)
  have hpow_S (t : ℝ) : survivalFun μ t ^ δ = survivalFun μ t * survivalFun μ t ^ (δ - 1) := by
    calc survivalFun μ t ^ δ = survivalFun μ t ^ ((δ - 1) + 1) := by congr 1; ring
      _ = survivalFun μ t ^ (δ - 1) * survivalFun μ t := rpow_add_one' (hS_pos t).le (by linarith)
      _ = survivalFun μ t * survivalFun μ t ^ (δ - 1) := mul_comm _ _
  have hh1_le : log (J x) - (1 / ε) * log (I x) ≤ log (J y) - (1 / ε) * log (I y) := by
    refine monotoneOn_of_hasDerivWithinAt_Ioi_nonneg hxy
      ((hJ_cont.continuousOn.log (fun t _ ↦ (hJ_pos t).ne')).sub
        (continuousOn_const.mul (hI_cont.continuousOn.log (fun t _ ↦ (hI_pos t).ne'))))
      (fun t _ ↦ (h_log_J t).sub ((h_log_I t).const_mul (1 / ε))) fun t ht ↦ ?_
    have hJ_gt := (lt_div_iff₀ (mul_pos (hS_pos t) (hI_pos t))).mp (hbound t (hx₀.trans ht.1.le)).1
    have h_eq : survivalFun μ t * survivalFun μ t ^ (δ - 1) =
        (1 / ε) * (survivalFun μ t ^ (δ - 1) / I t) * (ε * (survivalFun μ t * I t)) := by
      field_simp [hε0.ne', (hI_pos t).ne']
    have h1 : survivalFun μ t ^ δ / J t < (1 / ε) * (survivalFun μ t ^ (δ - 1) / I t) := by
      rw [hpow_S t, div_lt_iff₀ (hJ_pos t), h_eq]
      exact mul_lt_mul_of_pos_left hJ_gt (mul_pos (one_div_pos.mpr hε0)
        (div_pos (rpow_pos_of_pos (hS_pos t) (δ - 1)) (hI_pos t)))
    linarith
  have hh2_le : (1 / (1 - ε)) * log (I x) - log (J x) ≤
      (1 / (1 - ε)) * log (I y) - log (J y) := by
    refine monotoneOn_of_hasDerivWithinAt_Ioi_nonneg hxy
      ((continuousOn_const.mul (hI_cont.continuousOn.log (fun t _ ↦ (hI_pos t).ne'))).sub
        (hJ_cont.continuousOn.log (fun t _ ↦ (hJ_pos t).ne')))
      (fun t _ ↦ ((h_log_I t).const_mul (1 / (1 - ε))).sub (h_log_J t)) fun t ht ↦ ?_
    have hJ_lt := (div_lt_iff₀ (mul_pos (hS_pos t) (hI_pos t))).mp (hbound t (hx₀.trans ht.1.le)).2
    have h_eq : (1 / (1 - ε)) * (survivalFun μ t ^ (δ - 1) / I t) *
        ((1 - ε) * (survivalFun μ t * I t)) = survivalFun μ t * survivalFun μ t ^ (δ - 1) := by
      field_simp [(by linarith : 1 - ε ≠ 0), (hI_pos t).ne']
    have h1 : (1 / (1 - ε)) * (survivalFun μ t ^ (δ - 1) / I t) < survivalFun μ t ^ δ / J t := by
      rw [hpow_S t, lt_div_iff₀ (hJ_pos t), ← h_eq]
      exact mul_lt_mul_of_pos_left hJ_lt (mul_pos (one_div_pos.mpr (by linarith))
        (div_pos (rpow_pos_of_pos (hS_pos t) (δ - 1)) (hI_pos t)))
    linarith
  have hI_rat := div_pos (hI_pos y) (hI_pos x); have hJ_rat := div_pos (hJ_pos y) (hJ_pos x)
  have hJ_lo : (I y / I x) ^ (1 / ε) ≤ J y / J x := by
    rw [rpow_def_of_pos hI_rat, log_div (hI_pos y).ne' (hI_pos x).ne',
      ← exp_log hJ_rat, exp_le_exp, log_div (hJ_pos y).ne' (hJ_pos x).ne']; linarith
  have hJ_hi : J y / J x ≤ (I y / I x) ^ (1 / (1 - ε)) := by
    rw [rpow_def_of_pos hI_rat, log_div (hI_pos y).ne' (hI_pos x).ne',
      ← exp_log hJ_rat, exp_le_exp, log_div (hJ_pos y).ne' (hJ_pos x).ne']; linarith
  obtain ⟨hx_lo, hx_hi⟩ := hbound x hx₀; obtain ⟨hy_lo, hy_hi⟩ := hbound y (hx₀.trans hxy)
  have hJ_rat_lo : cε * (survivalFun μ y / survivalFun μ x) * (I y / I x) ≤ J y / J x := by
    have hnum : ε * (survivalFun μ y * I y) ≤ J y :=
      ((lt_div_iff₀ (mul_pos (hS_pos y) (hI_pos y))).mp hy_lo).le
    have hden : J x ≤ (1 - ε) * (survivalFun μ x * I x) :=
      ((div_lt_iff₀ (mul_pos (hS_pos x) (hI_pos x))).mp hx_hi).le
    refine le_of_eq_of_le ?_ (div_le_div₀ (hJ_pos y).le hnum (hJ_pos x) hden)
    dsimp only [cε]; field_simp [(by linarith : 1 - ε ≠ 0), (hS_pos x).ne', (hI_pos x).ne']
  have hJ_rat_hi : J y / J x ≤ Cε * (survivalFun μ y / survivalFun μ x) * (I y / I x) := by
    have hnum : J y ≤ (1 - ε) * (survivalFun μ y * I y) :=
      ((div_lt_iff₀ (mul_pos (hS_pos y) (hI_pos y))).mp hy_hi).le
    have hden : ε * (survivalFun μ x * I x) ≤ J x :=
      ((lt_div_iff₀ (mul_pos (hS_pos x) (hI_pos x))).mp hx_lo).le
    refine le_of_le_of_eq (div_le_div₀ (mul_nonneg (by linarith)
      (mul_nonneg (hS_pos y).le (hI_pos y).le)) hnum
      (mul_pos hε0 (mul_pos (hS_pos x) (hI_pos x))) hden) ?_
    dsimp only [Cε]; field_simp [hε0.ne', (hS_pos x).ne', (hI_pos x).ne']
  have hcC : cε * Cε = 1 := by
    dsimp only [cε, Cε]; field_simp [hε0.ne', (by linarith : 1 - ε ≠ 0)]
  refine ⟨?_, ?_⟩
  · have h1 : (I y / I x) ^ Cε * (I y / I x) ≤
        Cε * (survivalFun μ y / survivalFun μ x) * (I y / I x) := by
      have hpow_C : (I y / I x) ^ (1 / ε) = (I y / I x) ^ Cε * (I y / I x) := by
        rw [← rpow_add_one hI_rat.ne']; congr 1; dsimp only [Cε]; field_simp [hε0.ne']; ring
      rw [← hpow_C]; exact hJ_lo.trans hJ_rat_hi
    calc cε * (I y / I x) ^ Cε ≤ cε * (Cε * (survivalFun μ y / survivalFun μ x)) :=
          mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right h1 hI_rat)
            (div_pos hε0 (by linarith)).le
      _ = survivalFun μ y / survivalFun μ x := by rw [← mul_assoc, hcC, one_mul]
  · have h1 : cε * (survivalFun μ y / survivalFun μ x) * (I y / I x) ≤
        (I y / I x) ^ cε * (I y / I x) := by
      have hpow_c : (I y / I x) ^ (1 / (1 - ε)) = (I y / I x) ^ cε * (I y / I x) := by
        rw [← rpow_add_one hI_rat.ne']; congr 1; dsimp only [cε]
        field_simp [(by linarith : 1 - ε ≠ 0)]; ring
      rw [← hpow_c]; exact hJ_rat_lo.trans hJ_hi
    calc survivalFun μ y / survivalFun μ x = Cε * (cε * (survivalFun μ y / survivalFun μ x)) := by
          rw [← mul_assoc, mul_comm Cε cε, hcC, one_mul]
      _ ≤ Cε * (I y / I x) ^ cε := mul_le_mul_of_nonneg_left
          (le_of_mul_le_mul_right h1 hI_rat) (div_pos (by linarith) hε0).le

private lemma rpow_div_integral_monotone_bound {μ : Measure ℝ} {p α k : ℝ} (hp : 0 < p)
    (hint : IntegrableOn (fun y ↦ survivalFun μ y ^ p) (Ioi 0))
    (hI_pos : ∀ t, 0 < ∫ y in Ioi t, survivalFun μ y ^ p) (hI_cont : Continuous fun t ↦
      ∫ y in Ioi t, survivalFun μ y ^ p) {z x y : ℝ} (hxy : x ≤ y)
    (h_deriv : ∀ t ∈ Ioo x y, k ≤ α * ((∫ u in Ioi t, survivalFun μ u ^ p) /
      (∫ u in Ioi z, survivalFun μ u ^ p)) ^ (α - 1) *
      (survivalFun μ t ^ p / ∫ u in Ioi z, survivalFun μ u ^ p)) :
    k * (y - x) ≤ (∫ u in Ioi x, survivalFun μ u ^ p) ^ α /
      (∫ u in Ioi z, survivalFun μ u ^ p) ^ α -
      (∫ u in Ioi y, survivalFun μ u ^ p) ^ α / (∫ u in Ioi z, survivalFun μ u ^ p) ^ α := by
  let I := fun t ↦ ∫ u in Ioi t, survivalFun μ u ^ p
  let φ : ℝ → ℝ := fun t ↦ I t / I z
  have hφ_pos (t : ℝ) : 0 < φ t := div_pos (hI_pos t) (hI_pos z)
  have hφ_deriv (t : ℝ) : HasDerivWithinAt φ (-(survivalFun μ t ^ p / I z)) (Ioi t) t :=
    ((hasDerivWithinAt_Ioi_setIntegral_survivalFun_rpow hp hint t).div_const (I z)).congr_deriv
      (by ring)
  let f : ℝ → ℝ := fun t ↦ -(φ t ^ α) - k * (t - x)
  have hf_deriv (t : ℝ) : HasDerivWithinAt f
      (α * φ t ^ (α - 1) * (survivalFun μ t ^ p / I z) - k) (Ioi t) t := by
    have hd1 : HasDerivWithinAt (fun u ↦ -(φ u ^ α))
        (α * φ t ^ (α - 1) * (survivalFun μ t ^ p / I z)) (Ioi t) t :=
      (((hφ_deriv t).rpow_const (p := α) (Or.inl (hφ_pos t).ne')).neg).congr_deriv (by ring)
    have hd2 : HasDerivWithinAt (fun u ↦ k * (u - x)) k (Ioi t) t :=
      (((hasDerivWithinAt_id t (Ioi t)).sub_const x).const_mul k).congr_deriv (mul_one k)
    exact hd1.sub hd2
  have hf_le : f x ≤ f y := monotoneOn_of_hasDerivWithinAt_Ioi_nonneg hxy
    (((hI_cont.div_const _).continuousOn.rpow_const fun t _ ↦ Or.inl (hφ_pos t).ne').neg.sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
    (fun t _ ↦ hf_deriv t) (fun t ht ↦ sub_nonneg.mpr (h_deriv t ht))
  change -(I x / I z) ^ α - k * (x - x) ≤ -(I y / I z) ^ α - k * (y - x) at hf_le
  rw [sub_self, mul_zero, sub_zero, div_rpow (hI_pos x).le (hI_pos z).le,
    div_rpow (hI_pos y).le (hI_pos z).le] at hf_le
  linarith

private lemma survival_rpow_integral_step_bounds {μ : Measure ℝ} (htop : rightEndpoint μ = ⊤)
    {δ : ℝ} (hδ : 1 < δ) (hint : IntegrableOn (fun y ↦ survivalFun μ y ^ (δ - 1)) (Ioi 0))
    {x₀ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hbound : ∀ t ≥ x₀,
      let I := fun x ↦ ∫ y in Ioi x, survivalFun μ y ^ (δ - 1)
      let J := fun x ↦ ∫ y in Ioi x, survivalFun μ y ^ δ
      ε < J t / (survivalFun μ t * I t) ∧ J t / (survivalFun μ t * I t) < 1 - ε) :
    let I := fun x ↦ ∫ y in Ioi x, survivalFun μ y ^ (δ - 1)
    let aFun := fun x ↦ I x / survivalFun μ x ^ (δ - 1)
    let cε := ε / (1 - ε); let Cε := (1 - ε) / ε
    let γp := Cε * (δ - 1) - 1; let γm := 1 - cε * (δ - 1)
    0 < γp → 0 < γm → ∀ ⦃x y : ℝ⦄, x₀ ≤ x → x ≤ y →
      I y / I x ≤ (1 + γp * cε ^ (δ - 1) * ((y - x) / aFun x)) ^ (-1 / γp) ∧
      1 - γm * Cε ^ (δ - 1) * ((y - x) / aFun x) ≤ (I y / I x) ^ γm ∧
      1 + γm * Cε ^ (-(δ - 1)) * ((y - x) / aFun y) ≤ (I x / I y) ^ γm := by
  intro I aFun cε Cε γp γm hγp hγm x y hx₀ hxy; have hδ1 : 0 < δ - 1 := sub_pos.mpr hδ
  have hS_pos (t : ℝ) : 0 < survivalFun μ t :=
    survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop t)
  have hI_pos (t : ℝ) : 0 < I t := setIntegral_survivalFun_rpow_pos htop hδ1 hint t
  have hI_cont := continuous_setIntegral_survivalFun_rpow hδ1 hint
  have hc_pos : 0 < cε := div_pos hε0 (by linarith)
  have hC_pos : 0 < Cε := div_pos (by linarith) hε0
  have hrat := survival_rpow_integral_ratio_bounds htop hδ hint hε0 hε1 hbound
  have hpow_eq (u v : ℝ) :
      (survivalFun μ u / survivalFun μ v) ^ (δ - 1) / aFun v = survivalFun μ u ^ (δ - 1) / I v := by
    rw [div_rpow (hS_pos u).le (hS_pos v).le]; dsimp only [aFun]
    field_simp [(hS_pos v).ne', (hI_pos v).ne', (rpow_pos_of_pos (hS_pos v) (δ - 1)).ne']
  have h_upper : I y / I x ≤ (1 + γp * cε ^ (δ - 1) * ((y - x) / aFun x)) ^ (-1 / γp) := by
    let φ : ℝ → ℝ := fun t ↦ I t / I x
    have hφ_pos (t : ℝ) : 0 < φ t := div_pos (hI_pos t) (hI_pos x)
    have hφ_deriv (t : ℝ) : HasDerivWithinAt φ (-(survivalFun μ t ^ (δ - 1) / I x)) (Ioi t) t :=
      ((hasDerivWithinAt_Ioi_setIntegral_survivalFun_rpow hδ1 hint t).div_const (I x)).congr_deriv
        (by ring)
    let k0 : ℝ := γp * cε ^ (δ - 1) / aFun x
    let f : ℝ → ℝ := fun t ↦ φ t ^ (-γp) - k0 * (t - x)
    have hf_deriv (t : ℝ) : HasDerivWithinAt f
        (γp * φ t ^ (-γp - 1) * (survivalFun μ t ^ (δ - 1) / I x) - k0) (Ioi t) t := by
      have hd1 : HasDerivWithinAt (fun u ↦ φ u ^ (-γp))
          (γp * φ t ^ (-γp - 1) * (survivalFun μ t ^ (δ - 1) / I x)) (Ioi t) t :=
        ((hφ_deriv t).rpow_const (p := -γp) (Or.inl (hφ_pos t).ne')).congr_deriv (by ring)
      have hd2 : HasDerivWithinAt (fun u ↦ k0 * (u - x)) k0 (Ioi t) t :=
        (((hasDerivWithinAt_id t (Ioi t)).sub_const x).const_mul k0).congr_deriv (mul_one k0)
      exact hd1.sub hd2
    have hf_le : f x ≤ f y := monotoneOn_of_hasDerivWithinAt_Ioi_nonneg hxy
      (((hI_cont.div_const _).continuousOn.rpow_const fun t _ ↦ Or.inl (hφ_pos t).ne').sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
      (fun t _ ↦ hf_deriv t) fun t ht ↦ ?_
    · change (I x / I x) ^ (-γp) - (γp * cε ^ (δ - 1) / aFun x) * (x - x) ≤
        (I y / I x) ^ (-γp) - (γp * cε ^ (δ - 1) / aFun x) * (y - x) at hf_le
      rw [div_self (hI_pos x).ne', one_rpow, sub_self, mul_zero, sub_zero] at hf_le
      have hmono : 1 + γp * cε ^ (δ - 1) * ((y - x) / aFun x) ≤ (I y / I x) ^ (-γp) := by
        have heq : (γp * cε ^ (δ - 1) / aFun x) * (y - x) =
            γp * cε ^ (δ - 1) * ((y - x) / aFun x) := by ring
        linarith
      have ha_pos : 0 < aFun x := div_pos (hI_pos x) (rpow_pos_of_pos (hS_pos x) (δ - 1))
      have hbase_pos : 0 < 1 + γp * cε ^ (δ - 1) * ((y - x) / aFun x) := by
        have hnn : 0 ≤ γp * cε ^ (δ - 1) * ((y - x) / aFun x) :=
          mul_nonneg (mul_nonneg hγp.le (rpow_nonneg hc_pos.le _))
            (div_nonneg (sub_nonneg.mpr hxy) ha_pos.le)
        linarith
      have hexp_np : -1 / γp ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hγp.le
      have hrpow := rpow_le_rpow_of_nonpos hbase_pos hmono hexp_np
      have hexp1 : (-γp) * (-1 / γp) = 1 := by field_simp [hγp.ne']
      rwa [← rpow_mul (div_nonneg (hI_pos y).le (hI_pos x).le), hexp1, rpow_one] at hrpow
    · have hS_pow : cε ^ (δ - 1) * φ t ^ (Cε * (δ - 1)) ≤
          (survivalFun μ t / survivalFun μ x) ^ (δ - 1) := by
        have h1 := rpow_le_rpow (mul_nonneg hc_pos.le (rpow_nonneg (hφ_pos t).le Cε))
          (hrat hx₀ ht.1.le).1 hδ1.le
        rwa [mul_rpow hc_pos.le (rpow_nonneg (hφ_pos t).le Cε), ← rpow_mul (hφ_pos t).le] at h1
      have hmul_eq : φ t ^ (-γp - 1) * φ t ^ (Cε * (δ - 1)) = 1 := by
        rw [show -γp - 1 = -(Cε * (δ - 1)) by dsimp only [γp]; ring,
          ← rpow_add (hφ_pos t), neg_add_cancel, rpow_zero]
      have ha_pos : 0 < aFun x := div_pos (hI_pos x) (rpow_pos_of_pos (hS_pos x) (δ - 1))
      have hterm : cε ^ (δ - 1) / aFun x ≤
          φ t ^ (-γp - 1) * (survivalFun μ t ^ (δ - 1) / I x) := by
        calc cε ^ (δ - 1) / aFun x = 1 * (cε ^ (δ - 1) / aFun x) := (one_mul _).symm
          _ = (φ t ^ (-γp - 1) * φ t ^ (Cε * (δ - 1))) * (cε ^ (δ - 1) / aFun x) := by rw [hmul_eq]
          _ = φ t ^ (-γp - 1) * ((cε ^ (δ - 1) * φ t ^ (Cε * (δ - 1))) / aFun x) := by ring
          _ ≤ φ t ^ (-γp - 1) * ((survivalFun μ t / survivalFun μ x) ^ (δ - 1) / aFun x) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hS_pow ha_pos.le)
              (rpow_nonneg (hφ_pos t).le _)
          _ = φ t ^ (-γp - 1) * (survivalFun μ t ^ (δ - 1) / I x) := by rw [hpow_eq t x]
      have hm := mul_le_mul_of_nonneg_left hterm hγp.le
      dsimp only [k0]
      linarith [show γp * cε ^ (δ - 1) / aFun x = γp * (cε ^ (δ - 1) / aFun x) by ring,
        show γp * φ t ^ (-γp - 1) * (survivalFun μ t ^ (δ - 1) / I x) =
          γp * (φ t ^ (-γp - 1) * (survivalFun μ t ^ (δ - 1) / I x)) by ring]
  have h_lower_x : 1 - γm * Cε ^ (δ - 1) * ((y - x) / aFun x) ≤ (I y / I x) ^ γm := by
    let φ : ℝ → ℝ := fun t ↦ I t / I x
    have hφ_pos (t : ℝ) : 0 < φ t := div_pos (hI_pos t) (hI_pos x)
    have hφ_deriv (t : ℝ) : HasDerivWithinAt φ (-(survivalFun μ t ^ (δ - 1) / I x)) (Ioi t) t :=
      ((hasDerivWithinAt_Ioi_setIntegral_survivalFun_rpow hδ1 hint t).div_const (I x)).congr_deriv
        (by ring)
    let k0 : ℝ := γm * Cε ^ (δ - 1) / aFun x
    let f : ℝ → ℝ := fun t ↦ φ t ^ γm + k0 * (t - x)
    have hf_deriv (t : ℝ) : HasDerivWithinAt f
        (k0 - γm * φ t ^ (γm - 1) * (survivalFun μ t ^ (δ - 1) / I x)) (Ioi t) t := by
      have hd1 : HasDerivWithinAt (fun u ↦ φ u ^ γm)
          (-(γm * φ t ^ (γm - 1) * (survivalFun μ t ^ (δ - 1) / I x))) (Ioi t) t :=
        ((hφ_deriv t).rpow_const (p := γm) (Or.inl (hφ_pos t).ne')).congr_deriv (by ring)
      have hd2 : HasDerivWithinAt (fun u ↦ k0 * (u - x)) k0 (Ioi t) t :=
        (((hasDerivWithinAt_id t (Ioi t)).sub_const x).const_mul k0).congr_deriv (mul_one k0)
      exact (hd1.add hd2).congr_deriv (by ring)
    have hf_le : f x ≤ f y := monotoneOn_of_hasDerivWithinAt_Ioi_nonneg hxy
      (((hI_cont.div_const _).continuousOn.rpow_const fun t _ ↦ Or.inl (hφ_pos t).ne').add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
      (fun t _ ↦ hf_deriv t) fun t ht ↦ ?_
    · change (I x / I x) ^ γm + (γm * Cε ^ (δ - 1) / aFun x) * (x - x) ≤
        (I y / I x) ^ γm + (γm * Cε ^ (δ - 1) / aFun x) * (y - x) at hf_le
      rw [div_self (hI_pos x).ne', one_rpow, sub_self, mul_zero, add_zero] at hf_le
      linarith [show (γm * Cε ^ (δ - 1) / aFun x) * (y - x) =
        γm * Cε ^ (δ - 1) * ((y - x) / aFun x) by ring]
    · have hS_pow : (survivalFun μ t / survivalFun μ x) ^ (δ - 1) ≤
          Cε ^ (δ - 1) * φ t ^ (cε * (δ - 1)) := by
        have h1 := rpow_le_rpow (div_nonneg (hS_pos t).le (hS_pos x).le) (hrat hx₀ ht.1.le).2 hδ1.le
        rwa [mul_rpow hC_pos.le (rpow_nonneg (hφ_pos t).le cε), ← rpow_mul (hφ_pos t).le] at h1
      have hmul_eq : φ t ^ (γm - 1) * φ t ^ (cε * (δ - 1)) = 1 := by
        rw [show γm - 1 = -(cε * (δ - 1)) by dsimp only [γm]; ring,
          ← rpow_add (hφ_pos t), neg_add_cancel, rpow_zero]
      have ha_pos : 0 < aFun x := div_pos (hI_pos x) (rpow_pos_of_pos (hS_pos x) (δ - 1))
      have hterm : φ t ^ (γm - 1) * (survivalFun μ t ^ (δ - 1) / I x) ≤
          Cε ^ (δ - 1) / aFun x := by
        have h_eq1 : φ t ^ (γm - 1) * (survivalFun μ t ^ (δ - 1) / I x) =
            φ t ^ (γm - 1) * ((survivalFun μ t / survivalFun μ x) ^ (δ - 1) / aFun x) := by
          rw [hpow_eq t x]
        calc φ t ^ (γm - 1) * (survivalFun μ t ^ (δ - 1) / I x)
            = φ t ^ (γm - 1) * ((survivalFun μ t / survivalFun μ x) ^ (δ - 1) / aFun x) := h_eq1
          _ ≤ φ t ^ (γm - 1) * ((Cε ^ (δ - 1) * φ t ^ (cε * (δ - 1))) / aFun x) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hS_pow ha_pos.le)
              (rpow_nonneg (hφ_pos t).le _)
          _ = (φ t ^ (γm - 1) * φ t ^ (cε * (δ - 1))) * (Cε ^ (δ - 1) / aFun x) := by ring
          _ = Cε ^ (δ - 1) / aFun x := by rw [hmul_eq, one_mul]
      have hm := mul_le_mul_of_nonneg_left hterm hγm.le
      dsimp only [k0]
      linarith [show γm * Cε ^ (δ - 1) / aFun x = γm * (Cε ^ (δ - 1) / aFun x) by ring,
        show γm * φ t ^ (γm - 1) * (survivalFun μ t ^ (δ - 1) / I x) =
          γm * (φ t ^ (γm - 1) * (survivalFun μ t ^ (δ - 1) / I x)) by ring]
  have h_lower_y : 1 + γm * Cε ^ (-(δ - 1)) * ((y - x) / aFun y) ≤ (I x / I y) ^ γm := by
    have hbd := rpow_div_integral_monotone_bound hδ1 hint hI_pos hI_cont (z := y) (α := γm)
      (k := γm * Cε ^ (-(δ - 1)) / aFun y) hxy fun t ht ↦ ?_
    · rw [div_self (rpow_pos_of_pos (hI_pos y) γm).ne', ← div_rpow (hI_pos x).le (hI_pos y).le]
        at hbd
      have heq : (γm * Cε ^ (-(δ - 1)) / aFun y) * (y - x) =
          γm * Cε ^ (-(δ - 1)) * ((y - x) / aFun y) := by ring
      rw [heq] at hbd; linarith
    · have hS_t := (hrat (hx₀.trans ht.1.le) ht.2.le).2
      have hS_t' : Cε⁻¹ * (I t / I y) ^ cε ≤ survivalFun μ t / survivalFun μ y := by
        have hI_inv : (I y / I t) ^ cε = ((I t / I y) ^ cε)⁻¹ := by
          rw [← inv_div (I t) (I y), inv_rpow (div_nonneg (hI_pos t).le (hI_pos y).le)]
        have hS_t1 : survivalFun μ y / survivalFun μ t ≤ Cε * ((I t / I y) ^ cε)⁻¹ := by
          dsimp only [I, Cε, cε] at hS_t hI_inv ⊢; rwa [hI_inv] at hS_t
        have h2 := inv_anti₀ (div_pos (hS_pos y) (hS_pos t)) hS_t1
        rwa [inv_div, mul_inv, inv_inv] at h2
      have hS_pow : Cε ^ (-(δ - 1)) * (I t / I y) ^ (cε * (δ - 1)) ≤
          (survivalFun μ t / survivalFun μ y) ^ (δ - 1) := by
        have h1 := rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hC_pos.le) (rpow_nonneg (div_nonneg
          (hI_pos t).le (hI_pos y).le) cε)) hS_t' hδ1.le
        rwa [mul_rpow (inv_nonneg.mpr hC_pos.le) (rpow_nonneg (div_nonneg (hI_pos t).le
          (hI_pos y).le) cε), inv_rpow hC_pos.le, ← rpow_neg hC_pos.le,
          ← rpow_mul (div_nonneg (hI_pos t).le (hI_pos y).le)] at h1
      have hmul_eq : (I t / I y) ^ (γm - 1) * (I t / I y) ^ (cε * (δ - 1)) = 1 := by
        rw [show γm - 1 = -(cε * (δ - 1)) by dsimp only [γm]; ring,
          ← rpow_add (div_pos (hI_pos t) (hI_pos y)), neg_add_cancel, rpow_zero]
      have ha_pos : 0 < aFun y := div_pos (hI_pos y) (rpow_pos_of_pos (hS_pos y) (δ - 1))
      have hterm : Cε ^ (-(δ - 1)) / aFun y ≤
          (I t / I y) ^ (γm - 1) * (survivalFun μ t ^ (δ - 1) / I y) := by
        calc Cε ^ (-(δ - 1)) / aFun y = 1 * (Cε ^ (-(δ - 1)) / aFun y) := (one_mul _).symm
          _ = ((I t / I y) ^ (γm - 1) * (I t / I y) ^ (cε * (δ - 1))) *
              (Cε ^ (-(δ - 1)) / aFun y) := by rw [hmul_eq]
          _ = (I t / I y) ^ (γm - 1) *
              ((Cε ^ (-(δ - 1)) * (I t / I y) ^ (cε * (δ - 1))) / aFun y) := by ring
          _ ≤ (I t / I y) ^ (γm - 1) * ((survivalFun μ t / survivalFun μ y) ^ (δ - 1) / aFun y) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hS_pow ha_pos.le)
              (rpow_nonneg (div_nonneg (hI_pos t).le (hI_pos y).le) _)
          _ = (I t / I y) ^ (γm - 1) * (survivalFun μ t ^ (δ - 1) / I y) := by rw [hpow_eq t y]
      have hm := mul_le_mul_of_nonneg_left hterm hγm.le
      change γm * Cε ^ (-(δ - 1)) / aFun y ≤
        γm * (I t / I y) ^ (γm - 1) * (survivalFun μ t ^ (δ - 1) / I y)
      linarith [show γm * Cε ^ (-(δ - 1)) / aFun y = γm * (Cε ^ (-(δ - 1)) / aFun y) by ring,
        show γm * (I t / I y) ^ (γm - 1) * (survivalFun μ t ^ (δ - 1) / I y) =
          γm * ((I t / I y) ^ (γm - 1) * (survivalFun μ t ^ (δ - 1) / I y)) by ring]
  exact ⟨h_upper, h_lower_x, h_lower_y⟩

private lemma continuousAt_cdf_dirac {c x : ℝ} (hne : x ≠ c) :
    ContinuousAt (cdf (Measure.dirac c)) x := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun y hy ↦ ?_)
    rw [cdf_dirac, ite_eq_right (not_le.mpr hy)]
  · refine (continuousAt_const (y := (1 : ℝ))).congr
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ ?_)
    rw [cdf_dirac, ite_eq_left (le_of_lt hy)]

private lemma isStochasticallyCompactAlong_of_tight_and_nondegenerate_bounds {μ : Measure ℝ}
    [hμ : IsProbabilityMeasure μ] {a b : ℕ → ℝ} (ha : ∀ k ≥ 1, 0 < a k)
    (htight : ∀ η : ℝ, 0 < η → ∃ w : ℝ, 0 < w ∧ ∀ᶠ k : ℕ in atTop,
      cdf μ (b k + a k * (-w)) ^ k + (1 - cdf μ (b k + a k * w) ^ k) ≤ η)
    (hc0 : ∃ c₀ > 0, ∀ᶠ k : ℕ in atTop, c₀ ≤ cdf μ (b k) ^ k)
    (hc1 : ∃ c₁ < 1, ∀ᶠ k : ℕ in atTop, cdf μ (b k) ^ k ≤ c₁)
    (hz : ∃ z₀ > 0, ∃ c₂ < 1, ∀ᶠ k : ℕ in atTop, cdf μ (b k + a k * z₀) ^ k ≤ c₂) :
    IsStochasticallyCompactAlong μ a b := by
  rw [isStochasticallyCompactAlong_iff_probMeasure ha]; intro ns hpos hns
  let ρ : ℕ → ProbabilityMeasure ℝ := fun k ↦
    normalizedBlockMaxProbMeasure μ (k + 1) (Nat.succ_pos k) (a (k + 1)) (b (k + 1))
  let S : Set (ProbabilityMeasure ℝ) := Set.range ρ
  have hS_tight : IsTightMeasureSet {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ S} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    obtain ⟨w, hw_pos, hw_ev⟩ := htight ε.toReal (ENNReal.toReal_pos hε.ne' hε_top)
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hw_ev
    have hfin_each (n : ℕ) : ∃ Kn : Set ℝ, IsCompact Kn ∧ (ρ n : Measure ℝ) Knᶜ ≤ ε := by
      obtain ⟨Kn, hKn_comp, hKn_le⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton (μ := (ρ n : Measure ℝ))) ε hε
      exact ⟨Kn, hKn_comp, hKn_le _ rfl⟩
    choose Kn hKn_comp hKn_le using hfin_each
    let K : Set ℝ := Icc (-w) w ∪ ⋃ n ∈ Finset.range K₀, Kn n
    refine ⟨K, isCompact_Icc.union ((Finset.finite_toSet _).isCompact_biUnion fun n _ ↦ hKn_comp n),
      ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; by_cases hk : k + 1 < K₀
    · have hsub : Kn k ⊆ K := fun x hx ↦ Or.inr (mem_iUnion₂.mpr
        ⟨k, Finset.mem_range.mpr (Nat.lt_of_succ_lt hk), hx⟩)
      exact (measure_mono (compl_subset_compl.mpr hsub)).trans (hKn_le k)
    · have hcompl_sub : Kᶜ ⊆ Iio (-w) ∪ Ioi w := fun x hx ↦ by
        have hx_not : x ∉ Icc (-w) w := fun hx' ↦ hx (subset_union_left hx')
        rcases lt_or_ge x (-w) with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (lt_of_not_ge fun h2 ↦ hx_not ⟨h1, h2⟩)
      have h1 : (ρ k : Measure ℝ) (Iio (-w)) ≤
          ENNReal.ofReal (cdf μ (b (k + 1) + a (k + 1) * (-w)) ^ (k + 1)) := by
        refine (measure_mono (Iio_subset_Iic_self (a := -w))).trans_eq ?_
        dsimp only [ρ]
        rw [coe_normalizedBlockMaxProbMeasure,
          ← cdf_normalizedBlockMaxMeasure μ (Nat.succ_pos k) (ha (k + 1) (Nat.succ_pos k))
            (b (k + 1)) (-w), cdf_eq_real, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have h2 : (ρ k : Measure ℝ) (Ioi w) ≤
          ENNReal.ofReal (1 - cdf μ (b (k + 1) + a (k + 1) * w) ^ (k + 1)) := by
        have h_eq : (1 : ℝ≥0∞) - (ρ k : Measure ℝ) (Iic w) =
            ENNReal.ofReal (1 - cdf (ρ k : Measure ℝ) w) := by
          rw [cdf_eq_real, ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one,
            measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        rw [show Ioi w = (Iic w)ᶜ by ext x; simp, prob_compl_eq_one_sub measurableSet_Iic, h_eq]
        dsimp only [ρ]
        rw [coe_normalizedBlockMaxProbMeasure,
          cdf_normalizedBlockMaxMeasure μ (Nat.succ_pos k) (ha (k + 1) (Nat.succ_pos k))
            (b (k + 1)) w]
      calc (ρ k : Measure ℝ) Kᶜ ≤ (ρ k : Measure ℝ) (Iio (-w) ∪ Ioi w) := measure_mono hcompl_sub
        _ ≤ (ρ k : Measure ℝ) (Iio (-w)) + (ρ k : Measure ℝ) (Ioi w) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (cdf μ (b (k + 1) + a (k + 1) * (-w)) ^ (k + 1)) +
            ENNReal.ofReal (1 - cdf μ (b (k + 1) + a (k + 1) * w) ^ (k + 1)) := add_le_add h1 h2
        _ = ENNReal.ofReal (cdf μ (b (k + 1) + a (k + 1) * (-w)) ^ (k + 1) +
            (1 - cdf μ (b (k + 1) + a (k + 1) * w) ^ (k + 1))) :=
          (ENNReal.ofReal_add (pow_nonneg (cdf_nonneg μ _) _)
            (sub_nonneg.mpr (pow_le_one₀ (cdf_nonneg μ _) (cdf_le_one μ _)))).symm
        _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (hK₀ (k + 1) (not_lt.mp hk))
        _ = ε := ENNReal.ofReal_toReal hε_top
  obtain ⟨νP, _, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet hS_tight).isSeqCompact
    (fun j ↦ subset_closure ⟨ns j - 1, rfl⟩)
  have hlim' : Tendsto (fun j ↦ normalizedBlockMaxProbMeasure μ (ns (φ j)) (hpos (φ j))
      (a (ns (φ j))) (b (ns (φ j)))) atTop (𝓝 νP) :=
    hlim.congr fun j ↦ ProbabilityMeasure.toMeasure_injective <| by
      dsimp only [Function.comp_apply, ρ]
      rw [coe_normalizedBlockMaxProbMeasure, coe_normalizedBlockMaxProbMeasure,
        Nat.sub_add_cancel (hpos (φ j))]
  have hnd : IsNonDegenerateLaw (νP : Measure ℝ) := by
    refine isNonDegenerateLaw_iff.mpr ⟨inferInstance, fun c hc ↦ ?_⟩
    have hns_φ : StrictMono (ns ∘ φ) := hns.comp hφ
    have hcdf_eq (j : ℕ) (x : ℝ) :
        cdf (normalizedBlockMaxProbMeasure μ (ns (φ j)) (hpos (φ j)) (a (ns (φ j)))
          (b (ns (φ j))) : Measure ℝ) x = cdf μ (b (ns (φ j)) + a (ns (φ j)) * x) ^ ns (φ j) := by
      rw [coe_normalizedBlockMaxProbMeasure]
      exact cdf_normalizedBlockMaxMeasure μ (hpos (φ j)) (ha (ns (φ j)) (hpos (φ j)))
        (b (ns (φ j))) x
    rcases lt_trichotomy 0 c with hc_pos | rfl | hc_neg
    · obtain ⟨c₀, hc₀_pos, hc₀_ev⟩ := hc0
      have hcont0 : ContinuousAt (cdf (νP : Measure ℝ)) 0 := by
        rw [hc]; exact continuousAt_cdf_dirac hc_pos.ne
      have h0_lim := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hlim' hcont0
      rw [hc, cdf_dirac, ite_eq_right (not_le.mpr hc_pos)] at h0_lim
      have hge := ge_of_tendsto h0_lim ((hns_φ.tendsto_atTop.eventually hc₀_ev).mono fun j hj ↦ by
        rw [hcdf_eq j 0, mul_zero, add_zero]; exact hj)
      linarith
    · obtain ⟨z₀, hz₀_pos, c₂, hc₂_lt, hc₂_ev⟩ := hz
      have hcontz : ContinuousAt (cdf (νP : Measure ℝ)) z₀ := by
        rw [hc]; exact continuousAt_cdf_dirac hz₀_pos.ne'
      have hz_lim := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hlim' hcontz
      rw [hc, cdf_dirac, ite_eq_left hz₀_pos.le] at hz_lim
      have hle := le_of_tendsto hz_lim ((hns_φ.tendsto_atTop.eventually hc₂_ev).mono fun j hj ↦ by
        rw [hcdf_eq j z₀]; exact hj)
      linarith
    · obtain ⟨c₁, hc₁_lt, hc₁_ev⟩ := hc1
      have hcont0 : ContinuousAt (cdf (νP : Measure ℝ)) 0 := by
        rw [hc]; exact continuousAt_cdf_dirac hc_neg.ne'
      have h0_lim := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hlim' hcont0
      rw [hc, cdf_dirac, ite_eq_left hc_neg.le] at h0_lim
      have hle := le_of_tendsto h0_lim ((hns_φ.tendsto_atTop.eventually hc₁_ev).mono fun j hj ↦ by
        rw [hcdf_eq j 0, mul_zero, add_zero]; exact hj)
      linarith
  exact ⟨φ, νP, hφ, hnd, hlim'⟩

/-- **De Haan–Resnick (1984) Theorem 4** (along explicit generalized-quantile centering and
integral-survival scaling): if `μ` is a probability measure on `ℝ` with `rightEndpoint μ = ⊤`,
`δ > 1`, `y ↦ survivalFun μ y ^ (δ - 1)` is integrable on `(0, ∞)`, and the integral ratio
`R_δ(x) = (∫_{(x, ∞)} S_μ^δ) / (S_μ(x) ∫_{(x, ∞)} S_μ^{δ-1})` satisfies
`0 < liminf_{x → ∞} R_δ(x)` and `limsup_{x → ∞} R_δ(x) < 1`, then `μ` is stochastically compact
along `b_k = genInvSurvival (survivalFun μ) (1 / k)` and
`a_k = (∫_{(b_k, ∞)} S_μ^{δ-1}) / S_μ(b_k)^{δ-1}`. -/
theorem isStochasticallyCompactAlong_of_integral_survivalFun_ratio_bounds (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (htop : rightEndpoint μ = ⊤) {δ : ℝ} (hδ : 1 < δ)
    (hint : IntegrableOn (fun y ↦ survivalFun μ y ^ (δ - 1)) (Ioi 0))
    (hinf : 0 < liminf (fun x : ℝ ↦ (∫ y in Ioi x, survivalFun μ y ^ δ) /
      (survivalFun μ x * ∫ y in Ioi x, survivalFun μ y ^ (δ - 1))) atTop)
    (hsup : limsup (fun x : ℝ ↦ (∫ y in Ioi x, survivalFun μ y ^ δ) /
      (survivalFun μ x * ∫ y in Ioi x, survivalFun μ y ^ (δ - 1))) atTop < 1) :
    let b : ℕ → ℝ := fun k ↦ genInvSurvival (survivalFun μ) ((k : ℝ)⁻¹)
    let a : ℕ → ℝ := fun k ↦
      (∫ y in Ioi (b k), survivalFun μ y ^ (δ - 1)) / survivalFun μ (b k) ^ (δ - 1)
    IsStochasticallyCompactAlong μ a b := by
  intro b a; have hδ1 : 0 < δ - 1 := sub_pos.mpr hδ
  have hS_pos (t : ℝ) : 0 < survivalFun μ t :=
    survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop t)
  let I : ℝ → ℝ := fun x ↦ ∫ y in Ioi x, survivalFun μ y ^ (δ - 1)
  let J : ℝ → ℝ := fun x ↦ ∫ y in Ioi x, survivalFun μ y ^ δ
  let R : ℝ → ℝ := fun x ↦ J x / (survivalFun μ x * I x)
  have hI_pos (t : ℝ) : 0 < I t := setIntegral_survivalFun_rpow_pos htop hδ1 hint t
  have hR_pos (t : ℝ) : 0 < R t := by
    have hint_d : IntegrableOn (fun y ↦ survivalFun μ y ^ δ) (Ioi 0) := by
      have heq : (fun y ↦ survivalFun μ y ^ δ) = fun y ↦ survivalFun μ y ^ ((δ - 1) + 1) := by
        ext z; ring_nf
      rw [heq]; exact integrableOn_survivalFun_rpow_succ_Ioi hint 0 hδ1
    exact div_pos (setIntegral_survivalFun_rpow_pos htop (by linarith) hint_d t)
      (mul_pos (hS_pos t) (hI_pos t))
  have ha_pos (k : ℕ) : 0 < a k := div_pos (hI_pos (b k)) (rpow_pos_of_pos (hS_pos (b k)) (δ - 1))
  let l_inf : ℝ := liminf R atTop; let l_sup : ℝ := limsup R atTop
  let ε : ℝ := min (min l_inf (1 - l_sup)) (min (1 / (2 * δ - 1)) ((δ - 1) / (δ + 1))) / 2
  have hε_pos : 0 < ε := by
    have h1 : 0 < 1 - l_sup := sub_pos.mpr hsup
    have h2 : 0 < 1 / (2 * δ - 1) := one_div_pos.mpr (by linarith)
    have h3 : 0 < (δ - 1) / (δ + 1) := div_pos hδ1 (by linarith)
    have h4 : 0 < l_inf := hinf; dsimp only [ε]; positivity
  have hε_lt_half : ε < 1 / 2 := by
    have h1 : (δ - 1) / (δ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h2 : min (min l_inf (1 - l_sup)) (min (1 / (2 * δ - 1)) ((δ - 1) / (δ + 1))) ≤
        (δ - 1) / (δ + 1) := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [ε]; linarith
  have hc_small : (ε / (1 - ε)) * (δ - 1) ≤ 1 / 2 := by
    have hε_le : ε ≤ (1 / (2 * δ - 1)) / 2 := by
      have hle : min (min l_inf (1 - l_sup)) (min (1 / (2 * δ - 1)) ((δ - 1) / (δ + 1))) ≤
          1 / (2 * δ - 1) := (min_le_right _ _).trans (min_le_left _ _)
      dsimp only [ε]; linarith
    have hmul := mul_le_mul_of_nonneg_right hε_le (by linarith : 0 ≤ 2 * δ - 1)
    rw [show (1 / (2 * δ - 1)) / 2 * (2 * δ - 1) = 1 / 2 by
      field_simp [(by linarith : 2 * δ - 1 ≠ 0)]] at hmul
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]; linarith
  have hC_big : 2 ≤ ((1 - ε) / ε) * (δ - 1) := by
    have hε_le : ε ≤ ((δ - 1) / (δ + 1)) / 2 := by
      have hle : min (min l_inf (1 - l_sup)) (min (1 / (2 * δ - 1)) ((δ - 1) / (δ + 1))) ≤
          (δ - 1) / (δ + 1) := (min_le_right _ _).trans (min_le_right _ _)
      dsimp only [ε]; linarith
    have hmul := mul_le_mul_of_nonneg_right hε_le (by linarith : 0 ≤ δ + 1)
    rw [show ((δ - 1) / (δ + 1)) / 2 * (δ + 1) = (δ - 1) / 2 by
      field_simp [(by linarith : δ + 1 ≠ 0)]] at hmul
    rw [div_mul_eq_mul_div, le_div_iff₀ hε_pos]; linarith
  have hε_inf : ε < liminf R atTop := by
    have h1 : min (min l_inf (1 - l_sup)) (min (1 / (2 * δ - 1)) ((δ - 1) / (δ + 1))) ≤ l_inf :=
      (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [ε, l_inf] at *; linarith
  have hε_sup : limsup R atTop < 1 - ε := by
    have h1 : min (min l_inf (1 - l_sup)) (min (1 / (2 * δ - 1)) ((δ - 1) / (δ + 1))) ≤ 1 - l_sup :=
      (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [ε, l_sup] at *; linarith
  have hbdd_lo : atTop.IsBoundedUnder (· ≥ ·) R := isBoundedUnder_of ⟨0, fun t ↦ (hR_pos t).le⟩
  have hbdd_hi : atTop.IsBoundedUnder (· ≤ ·) R := isBoundedUnder_of ⟨1, fun t ↦
    (div_le_one (mul_pos (hS_pos t) (hI_pos t))).mpr
      (setIntegral_rpow_succ_le_survivalFun_mul hδ hint t)⟩
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    ((eventually_lt_of_lt_liminf hε_inf hbdd_lo).and (eventually_lt_of_limsup_lt hε_sup hbdd_hi))
  let cε : ℝ := ε / (1 - ε); let Cε : ℝ := (1 - ε) / ε
  let γp : ℝ := Cε * (δ - 1) - 1; let γm : ℝ := 1 - cε * (δ - 1)
  have hcε_pos : 0 < cε := div_pos hε_pos (by linarith)
  have hCε_pos : 0 < Cε := div_pos (by linarith) hε_pos
  have hγp_pos : 0 < γp := by dsimp only [γp, Cε]; linarith
  have hγm_pos : 0 < γm := by dsimp only [γm, cε]; linarith
  have h_isCdf : IsCdf (fun s ↦ 1 - survivalFun μ s) := by
    have heq : (fun s ↦ 1 - survivalFun μ s) = cdf μ := funext fun s ↦ by
      rw [survivalFun_def, sub_sub_cancel]
    rw [heq]; exact isCdf_cdf μ
  have hb_atTop : Tendsto b atTop atTop := by
    refine tendsto_atTop.mpr fun M ↦ ?_; obtain ⟨N, hN⟩ := exists_nat_gt (1 / survivalFun μ M)
    filter_upwards [eventually_ge_atTop (max N 2)] with k hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (le_max_right N 2).trans hk
    have hk_pos : (0 : ℝ) < k := by linarith
    have hkinv_lt : (k : ℝ)⁻¹ < survivalFun μ M := by
      have h1 : 1 / survivalFun μ M < (k : ℝ) :=
        lt_of_lt_of_le hN (by exact_mod_cast (le_max_left N 2).trans hk)
      rw [inv_eq_one_div, div_lt_iff₀ hk_pos]; linarith [(div_lt_iff₀ (hS_pos M)).mp h1]
    have hkinv_lt1 : (k : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact ((lt_genInvSurvival_iff h_isCdf (inv_pos.mpr hk_pos) hkinv_lt1).mpr hkinv_lt).le
  have h_kS_bounds : ∀ᶠ k : ℕ in atTop,
      cε ≤ (k : ℝ) * survivalFun μ (b k) ∧ (k : ℝ) * survivalFun μ (b k) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 2, hb_atTop.eventually (eventually_gt_atTop x₀)]
      with k hk2 hbk_gt
    have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hk_pos : (0 : ℝ) < k := by linarith
    have hkinv_gt0 : 0 < (k : ℝ)⁻¹ := inv_pos.mpr hk_pos
    have hkinv_lt1 : (k : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    refine ⟨?_, (mul_le_mul_of_nonneg_left (apply_genInvSurvival_le h_isCdf hkinv_gt0)
      hk_pos.le).trans_eq (mul_inv_cancel₀ hk_pos.ne')⟩
    have hI_cont := continuous_setIntegral_survivalFun_rpow hδ1 hint
    have h_tend : Tendsto (fun η : ℝ ↦ cε * (k : ℝ)⁻¹ * (I (b k) / I (b k - η)) ^ Cε)
        (𝓝[>] 0) (𝓝 (cε * (k : ℝ)⁻¹ * (I (b k) / I (b k)) ^ Cε)) := by
      refine Tendsto.const_mul _ (Tendsto.rpow_const
        (Tendsto.const_mul _ (Tendsto.inv₀ ?_ (hI_pos (b k)).ne'))
        (Or.inl (by simp [(hI_pos (b k)).ne'])))
      have hsub : Tendsto (fun η : ℝ ↦ b k - η) (𝓝[>] 0) (𝓝 (b k - 0)) :=
        ((tendsto_const_nhds (x := b k)).sub tendsto_id).mono_left nhdsWithin_le_nhds
      rw [sub_zero] at hsub
      exact hI_cont.continuousAt.tendsto.comp hsub
    rw [div_self (hI_pos (b k)).ne', one_rpow, mul_one] at h_tend
    have h_ev : ∀ᶠ η in 𝓝[>] 0,
        cε * (k : ℝ)⁻¹ * (I (b k) / I (b k - η)) ^ Cε ≤ survivalFun μ (b k) := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hbk_gt)] with η ⟨_, _⟩
      have h_lt : b k - η < b k := by linarith
      have h_S_gt := (lt_genInvSurvival_iff h_isCdf hkinv_gt0 hkinv_lt1).mp h_lt
      have h_rat := (survival_rpow_integral_ratio_bounds htop hδ hint hε_pos hε_lt_half hx₀
        (by linarith : x₀ ≤ b k - η) h_lt.le).1
      have h_pow_nn : 0 ≤ (I (b k) / I (b k - η)) ^ Cε :=
        rpow_nonneg (div_nonneg (hI_pos _).le (hI_pos _).le) Cε
      calc cε * (k : ℝ)⁻¹ * (I (b k) / I (b k - η)) ^ Cε
            ≤ cε * survivalFun μ (b k - η) * (I (b k) / I (b k - η)) ^ Cε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_S_gt.le hcε_pos.le) h_pow_nn
        _ = cε * (I (b k) / I (b k - η)) ^ Cε * survivalFun μ (b k - η) := by ring
        _ ≤ survivalFun μ (b k) := (le_div_iff₀ (hS_pos (b k - η))).mp h_rat
    have h_le := le_of_tendsto h_tend h_ev
    have hm := mul_le_mul_of_nonneg_left h_le hk_pos.le
    rwa [← mul_assoc, mul_comm (k : ℝ) cε, mul_assoc, mul_inv_cancel₀ hk_pos.ne', mul_one] at hm
  have hcdf_le_exp (z : ℝ) (k : ℕ) : cdf μ z ^ k ≤ exp (-((k : ℝ) * survivalFun μ z)) := by
    have h1 : cdf μ z ≤ exp (-survivalFun μ z) := by
      rw [survivalFun_def]; linarith [add_one_le_exp (-(1 - cdf μ z))]
    calc cdf μ z ^ k ≤ (exp (-survivalFun μ z)) ^ k := pow_le_pow_left₀ (cdf_nonneg μ _) h1 k
      _ = exp (-((k : ℝ) * survivalFun μ z)) := by rw [← exp_nat_mul]; congr 1; ring
  have htight : ∀ η : ℝ, 0 < η → ∃ w : ℝ, 0 < w ∧ ∀ᶠ k : ℕ in atTop,
      cdf μ (b k + a k * (-w)) ^ k + (1 - cdf μ (b k + a k * w) ^ k) ≤ η := by
    intro η hη
    have hlim_hi : Tendsto (fun w : ℝ ↦ Cε * (1 + γp * cε ^ (δ - 1) * w) ^ (-cε / γp))
        atTop (𝓝 0) := by
      have hlin : Tendsto (fun w : ℝ ↦ 1 + γp * cε ^ (δ - 1) * w) atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop
          (mul_pos hγp_pos (rpow_pos_of_pos hcε_pos (δ - 1))))
      simpa [neg_div] using ((tendsto_rpow_neg_atTop (div_pos hcε_pos hγp_pos)).comp hlin
        |>.const_mul Cε)
    have hlim_lo : Tendsto (fun w : ℝ ↦
        exp (-(cε * Cε⁻¹ * (1 + γm * Cε ^ (-(δ - 1)) * w) ^ (cε / γm)))) atTop (𝓝 0) := by
      have hlin : Tendsto (fun w : ℝ ↦ 1 + γm * Cε ^ (-(δ - 1)) * w) atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop
          (mul_pos hγm_pos (rpow_pos_of_pos hCε_pos (-(δ - 1)))))
      exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (((tendsto_rpow_atTop (div_pos hcε_pos hγm_pos)).comp hlin).const_mul_atTop
          (mul_pos hcε_pos (inv_pos.mpr hCε_pos))))
    obtain ⟨w, hw_pos, hw_hi, hw_lo⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((hlim_hi.eventually (Iic_mem_nhds (half_pos hη))).and
        (hlim_lo.eventually (Iic_mem_nhds (half_pos hη))))).exists
    refine ⟨w, hw_pos, ?_⟩
    have hev_K1 : ∀ᶠ k : ℕ in atTop, exp (-(k : ℝ) * survivalFun μ x₀) ≤ η / 2 :=
      (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (hS_pos x₀)))).eventually
        (Iic_mem_nhds (half_pos hη)) |>.mono fun k hk ↦ by simpa [neg_mul] using hk
    filter_upwards [eventually_ge_atTop 1, hb_atTop.eventually (eventually_ge_atTop x₀),
      h_kS_bounds, hev_K1] with k _ hbk_x0 ⟨hkS_lo, hkS_hi⟩ hk_exp
    have h_cdf_hi : 1 - cdf μ (b k + a k * w) ^ k ≤ η / 2 := by
      have h1_sub : 1 - cdf μ (b k + a k * w) ^ k ≤ (k : ℝ) * survivalFun μ (b k + a k * w) := by
        rw [← sub_sub_cancel 1 (cdf μ (b k + a k * w)), ← survivalFun_def]
        have hbern := one_add_mul_le_pow (a := -survivalFun μ (b k + a k * w))
          (by linarith [survivalFun_le_one μ (b k + a k * w)]) k
        rw [show 1 + -survivalFun μ (b k + a k * w) = 1 - survivalFun μ (b k + a k * w) by ring]
          at hbern
        linarith
      have hle_w : b k ≤ b k + a k * w :=
        le_add_of_nonneg_right (mul_nonneg (ha_pos k).le hw_pos.le)
      have hstep1 := (survival_rpow_integral_step_bounds htop hδ hint hε_pos hε_lt_half hx₀ hγp_pos
        hγm_pos hbk_x0 hle_w).1
      have hrat_hi := (survival_rpow_integral_ratio_bounds htop hδ hint hε_pos hε_lt_half hx₀
        hbk_x0 hle_w).2
      have hbase_pos : 0 < 1 + γp * cε ^ (δ - 1) * w := by positivity
      have hstep1' : I (b k + a k * w) / I (b k) ≤ (1 + γp * cε ^ (δ - 1) * w) ^ (-1 / γp) := by
        have h_div_eq : (b k + a k * w - b k) / a k = w := by
          rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (ha_pos k).ne']
        change I (b k + a k * w) / I (b k) ≤
          (1 + γp * cε ^ (δ - 1) * ((b k + a k * w - b k) / a k)) ^ (-1 / γp) at hstep1
        rwa [h_div_eq] at hstep1
      have hrpow_le := rpow_le_rpow (div_nonneg (hI_pos _).le (hI_pos _).le) hstep1' hcε_pos.le
      rw [← rpow_mul hbase_pos.le, show (-1 / γp) * cε = -cε / γp by ring] at hrpow_le
      have hkS_prod : (k : ℝ) * survivalFun μ (b k + a k * w) =
          ((k : ℝ) * survivalFun μ (b k)) *
            (survivalFun μ (b k + a k * w) / survivalFun μ (b k)) := by
        field_simp [(hS_pos (b k)).ne']
      calc 1 - cdf μ (b k + a k * w) ^ k ≤ (k : ℝ) * survivalFun μ (b k + a k * w) := h1_sub
        _ = ((k : ℝ) * survivalFun μ (b k)) *
            (survivalFun μ (b k + a k * w) / survivalFun μ (b k)) := hkS_prod
        _ ≤ 1 * (Cε * (1 + γp * cε ^ (δ - 1) * w) ^ (-cε / γp)) :=
          mul_le_mul hkS_hi (hrat_hi.trans (mul_le_mul_of_nonneg_left hrpow_le hCε_pos.le))
            (div_nonneg (survivalFun_nonneg μ _) (hS_pos _).le) zero_le_one
        _ ≤ η / 2 := by rw [one_mul]; exact hw_hi
    have h_cdf_lo : cdf μ (b k + a k * (-w)) ^ k ≤ η / 2 := by
      rcases le_or_gt x₀ (b k + a k * (-w)) with hx_le | hx_gt
      · have h_sub_le : b k + a k * (-w) ≤ b k := by nlinarith [ha_pos k, hw_pos]
        have h_rat_hi := (survival_rpow_integral_ratio_bounds htop hδ hint hε_pos hε_lt_half hx₀
          hx_le h_sub_le).2
        have hS_rat_flip : Cε⁻¹ * (I (b k + a k * (-w)) / I (b k)) ^ cε ≤
            survivalFun μ (b k + a k * (-w)) / survivalFun μ (b k) := by
          have hI_inv : (I (b k) / I (b k + a k * (-w))) ^ cε =
              ((I (b k + a k * (-w)) / I (b k)) ^ cε)⁻¹ := by
            rw [← inv_div (I (b k + a k * (-w))) (I (b k)),
              inv_rpow (div_nonneg (hI_pos _).le (hI_pos _).le)]
          have h_rat_hi' : survivalFun μ (b k) / survivalFun μ (b k + a k * (-w)) ≤
              Cε * ((I (b k + a k * (-w)) / I (b k)) ^ cε)⁻¹ := by
            dsimp only [I, Cε, cε] at h_rat_hi hI_inv ⊢
            rwa [hI_inv] at h_rat_hi
          have h_inv_le := inv_anti₀ (div_pos (hS_pos (b k)) (hS_pos (b k + a k * (-w)))) h_rat_hi'
          rwa [inv_div, mul_inv, inv_inv] at h_inv_le
        have hstep3 := (survival_rpow_integral_step_bounds htop hδ hint hε_pos hε_lt_half hx₀
          hγp_pos hγm_pos hx_le h_sub_le).2.2
        have hstep3_simp : 1 + γm * Cε ^ (-(δ - 1)) * w ≤
            (I (b k + a k * (-w)) / I (b k)) ^ γm := by
          have h_div_eq : (b k - (b k + a k * (-w))) / a k = w := by
            rw [show b k - (b k + a k * (-w)) = a k * w by ring,
              mul_div_cancel_left₀ _ (ha_pos k).ne']
          change 1 + γm * Cε ^ (-(δ - 1)) * ((b k - (b k + a k * (-w))) / a k) ≤
            (I (b k + a k * (-w)) / I (b k)) ^ γm at hstep3
          rwa [h_div_eq] at hstep3
        have hbase_pos : 0 < 1 + γm * Cε ^ (-(δ - 1)) * w := by positivity
        have hI_pow_lo : (1 + γm * Cε ^ (-(δ - 1)) * w) ^ (cε / γm) ≤
            (I (b k + a k * (-w)) / I (b k)) ^ cε := by
          have hr := rpow_le_rpow hbase_pos.le hstep3_simp (div_nonneg hcε_pos.le hγm_pos.le)
          rwa [← rpow_mul (div_nonneg (hI_pos _).le (hI_pos _).le),
            show γm * (cε / γm) = cε by field_simp [hγm_pos.ne']] at hr
        have hkS_prod : (k : ℝ) * survivalFun μ (b k + a k * (-w)) =
            ((k : ℝ) * survivalFun μ (b k)) *
              (survivalFun μ (b k + a k * (-w)) / survivalFun μ (b k)) := by
          field_simp [(hS_pos (b k)).ne']
        have hkS_lo_w : cε * Cε⁻¹ * (1 + γm * Cε ^ (-(δ - 1)) * w) ^ (cε / γm) ≤
            (k : ℝ) * survivalFun μ (b k + a k * (-w)) := by
          rw [hkS_prod]
          calc cε * Cε⁻¹ * (1 + γm * Cε ^ (-(δ - 1)) * w) ^ (cε / γm)
                = cε * (Cε⁻¹ * (1 + γm * Cε ^ (-(δ - 1)) * w) ^ (cε / γm)) := mul_assoc _ _ _
            _ ≤ cε * (Cε⁻¹ * (I (b k + a k * (-w)) / I (b k)) ^ cε) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI_pow_lo
                (inv_nonneg.mpr hCε_pos.le)) hcε_pos.le
            _ ≤ ((k : ℝ) * survivalFun μ (b k)) *
                (survivalFun μ (b k + a k * (-w)) / survivalFun μ (b k)) :=
              mul_le_mul hkS_lo hS_rat_flip (mul_nonneg (inv_nonneg.mpr hCε_pos.le)
                (rpow_nonneg (div_nonneg (hI_pos _).le (hI_pos _).le) cε))
                (mul_nonneg (Nat.cast_nonneg k) (hS_pos (b k)).le)
        exact (hcdf_le_exp _ k).trans ((exp_le_exp.mpr (neg_le_neg hkS_lo_w)).trans hw_lo)
      · have h_mul_ge := mul_le_mul_of_nonneg_left (antitone_survivalFun μ hx_gt.le)
          (Nat.cast_nonneg k)
        exact (hcdf_le_exp _ k).trans ((exp_le_exp.mpr (neg_le_neg h_mul_ge)).trans
          (by simpa [neg_mul] using hk_exp))
    linarith
  have hc0 : ∃ c₀ > 0, ∀ᶠ k : ℕ in atTop, c₀ ≤ cdf μ (b k) ^ k := by
    refine ⟨exp (-1) / 2, by positivity, ?_⟩
    have hpow_lim : Tendsto (fun k : ℕ ↦ (1 - (k : ℝ)⁻¹) ^ k) atTop (𝓝 (exp (-1))) := by
      refine (tendsto_pow_exp_neg_iff_tendsto_mul_one_sub (p := fun k : ℕ ↦ 1 - (k : ℝ)⁻¹)
        ((eventually_ge_atTop (1 : ℕ)).mono fun k hk ↦ ?_)).mpr ?_
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        exact ⟨by linarith [inv_le_one_of_one_le₀ hk1],
          by linarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ k)]⟩
      · refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun k hk ↦ ?_)
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        dsimp only; rw [sub_sub_cancel, mul_inv_cancel₀ hk_pos.ne']
    filter_upwards [eventually_ge_atTop 2,
      hpow_lim.eventually (Ioi_mem_nhds (half_lt_self (exp_pos (-1))))] with k hk2 hlim_k
    have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hS_le := apply_genInvSurvival_le h_isCdf (inv_pos.mpr (by linarith : (0 : ℝ) < k))
    rw [survivalFun_def] at hS_le
    exact hlim_k.le.trans (pow_le_pow_left₀ (by
      linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ k)]) (by linarith) k)
  have hc1 : ∃ c₁ < 1, ∀ᶠ k : ℕ in atTop, cdf μ (b k) ^ k ≤ c₁ := by
    refine ⟨exp (-cε), exp_lt_one_iff.mpr (neg_neg_of_pos hcε_pos), ?_⟩
    filter_upwards [h_kS_bounds] with k ⟨hkS_lo, _⟩
    exact (hcdf_le_exp _ k).trans (exp_le_exp.mpr (neg_le_neg hkS_lo))
  have hz : ∃ z₀ > 0, ∃ c₂ < 1, ∀ᶠ k : ℕ in atTop, cdf μ (b k + a k * z₀) ^ k ≤ c₂ := by
    let z₀ : ℝ := 1 / (2 * γm * Cε ^ (δ - 1))
    let κ : ℝ := cε ^ 2 * (1 / 2 : ℝ) ^ (Cε / γm)
    refine ⟨z₀, by dsimp only [z₀]; positivity, exp (-κ),
      exp_lt_one_iff.mpr (neg_neg_of_pos (by dsimp only [κ]; positivity)), ?_⟩
    filter_upwards [hb_atTop.eventually (eventually_ge_atTop x₀), h_kS_bounds] with k hbk_x0
      ⟨hkS_lo, _⟩
    have h_le : b k ≤ b k + a k * z₀ :=
      le_add_of_nonneg_right (mul_nonneg (ha_pos k).le (by dsimp only [z₀]; positivity))
    have hstep2 := (survival_rpow_integral_step_bounds htop hδ hint hε_pos hε_lt_half hx₀ hγp_pos
      hγm_pos hbk_x0 h_le).2.1
    have hrat_lo := (survival_rpow_integral_ratio_bounds htop hδ hint hε_pos hε_lt_half hx₀
      hbk_x0 h_le).1
    have hstep2_simp : (1 / 2 : ℝ) ≤ (I (b k + a k * z₀) / I (b k)) ^ γm := by
      have h_eq : γm * Cε ^ (δ - 1) * ((b k + a k * z₀ - b k) / a k) = 1 / 2 := by
        dsimp only [z₀]; field_simp [(ha_pos k).ne', hγm_pos.ne',
          (rpow_pos_of_pos hCε_pos (δ - 1)).ne']; ring
      change 1 - γm * Cε ^ (δ - 1) * ((b k + a k * z₀ - b k) / a k) ≤
        (I (b k + a k * z₀) / I (b k)) ^ γm at hstep2
      rw [h_eq] at hstep2; linarith
    have hI_pow : (1 / 2 : ℝ) ^ (Cε / γm) ≤ (I (b k + a k * z₀) / I (b k)) ^ Cε := by
      have hr := rpow_le_rpow (by norm_num) hstep2_simp (div_nonneg hCε_pos.le hγm_pos.le)
      rwa [← rpow_mul (div_nonneg (hI_pos _).le (hI_pos _).le),
        show γm * (Cε / γm) = Cε by field_simp [hγm_pos.ne']] at hr
    have hkS_z0 : κ ≤ (k : ℝ) * survivalFun μ (b k + a k * z₀) := by
      have hkS_prod : (k : ℝ) * survivalFun μ (b k + a k * z₀) =
          ((k : ℝ) * survivalFun μ (b k)) *
            (survivalFun μ (b k + a k * z₀) / survivalFun μ (b k)) := by
        field_simp [(hS_pos (b k)).ne']
      rw [hkS_prod]
      calc κ = cε * (cε * (1 / 2 : ℝ) ^ (Cε / γm)) := by dsimp only [κ]; ring
        _ ≤ cε * (cε * (I (b k + a k * z₀) / I (b k)) ^ Cε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI_pow hcε_pos.le) hcε_pos.le
        _ ≤ ((k : ℝ) * survivalFun μ (b k)) *
            (survivalFun μ (b k + a k * z₀) / survivalFun μ (b k)) :=
          mul_le_mul hkS_lo hrat_lo (mul_nonneg hcε_pos.le (rpow_nonneg (div_nonneg (hI_pos _).le
            (hI_pos _).le) Cε)) (mul_nonneg (Nat.cast_nonneg k) (hS_pos (b k)).le)
    exact (hcdf_le_exp _ k).trans (exp_le_exp.mpr (neg_le_neg hkS_z0))
  exact isStochasticallyCompactAlong_of_tight_and_nondegenerate_bounds
    (fun k _ ↦ ha_pos k) htight hc0 hc1 hz

/-- **De Haan–Resnick (1984) Theorem 4**: if `μ` is a Borel probability measure on `ℝ` with
`rightEndpoint μ = ⊤`, `δ > 1`, `y ↦ survivalFun μ y ^ (δ - 1)` is integrable on `(0, ∞)`, and
`0 < liminf R_δ` and `limsup R_δ < 1`, then `μ` is stochastically compact. -/
theorem isStochasticallyCompact_of_integral_survivalFun_ratio_bounds (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (htop : rightEndpoint μ = ⊤) {δ : ℝ} (hδ : 1 < δ)
    (hint : IntegrableOn (fun y ↦ survivalFun μ y ^ (δ - 1)) (Ioi 0))
    (hinf : 0 < liminf (fun x : ℝ ↦ (∫ y in Ioi x, survivalFun μ y ^ δ) /
      (survivalFun μ x * ∫ y in Ioi x, survivalFun μ y ^ (δ - 1))) atTop)
    (hsup : limsup (fun x : ℝ ↦ (∫ y in Ioi x, survivalFun μ y ^ δ) /
      (survivalFun μ x * ∫ y in Ioi x, survivalFun μ y ^ (δ - 1))) atTop < 1) :
    IsStochasticallyCompact μ :=
  (isStochasticallyCompactAlong_of_integral_survivalFun_ratio_bounds μ htop hδ hint hinf
    hsup).isStochasticallyCompact

end DeHaanResnickTheorem4

end ProbabilityTheory
