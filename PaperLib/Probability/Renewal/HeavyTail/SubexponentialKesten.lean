module

public import PaperLib.Probability.Renewal.HeavyTail.SubexponentialKernel

import PaperLib.Analysis.Asymptotics.Karamata
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Subexponentiality from Regular Variation, Tail Equivalence, and Kesten's Bound

This module establishes that regularly varying probability densities of index $-\kappa$
($\kappa > 1$) belong to $\mathcal{S}_d$, that $f^{\ast n}(t) \sim n f(t)$ for every
$f \in \mathcal{S}_d$ and $n \ge 1$, and Kesten's uniform exponential bound
$f^{\ast n}(t) \le C (1 + \varepsilon)^n f(t)$ for bounded subexponential densities.

## Main declarations

- `ProbabilityTheory.isLongTailedDensity_of_isRegularlyVarying`,
  `ProbabilityTheory.IsProbDensityIoi.isSubexponentialDensity_of_isRegularlyVarying`.
- `ProbabilityTheory.IsSubexponentialDensity.isEquivalent_posDensityConvPow`.
- `ProbabilityTheory.IsSubexponentialDensity.exists_kesten_bound_of_bdd`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics ENNReal

namespace ProbabilityTheory

private lemma indicator_Ioo_sub_eq {α : Type*} [Zero α] (h : ℝ → α) (a b t s : ℝ) :
    (Ioo (t - b) (t - a)).indicator h (t - s) = (Ioo a b).indicator (fun x ↦ h (t - x)) s := by
  by_cases hs : s ∈ Ioo a b
  · rw [indicator_of_mem (s := Ioo (t - b) (t - a)) ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      indicator_of_mem (s := Ioo a b) hs]
  · rw [indicator_of_notMem (s := Ioo (t - b) (t - a))
      (fun h' ↦ hs ⟨by linarith [h'.2], by linarith [h'.1]⟩),
      indicator_of_notMem (s := Ioo a b) hs]

private lemma setIntegral_Ioo_sub (h : ℝ → ℝ) (a b t : ℝ) :
    ∫ s in Ioo a b, h (t - s) = ∫ u in Ioo (t - b) (t - a), h u := by
  simp only [← integral_indicator measurableSet_Ioo]
  rw [← integral_sub_left_eq_self (fun u ↦ (Ioo (t - b) (t - a)).indicator h u) volume t]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ (indicator_Ioo_sub_eq h a b t s).symm)

private lemma integrableOn_Ioo_sub {h : ℝ → ℝ} {a b t : ℝ}
    (hh : IntegrableOn h (Ioo (t - b) (t - a)) volume) :
    IntegrableOn (fun s ↦ h (t - s)) (Ioo a b) volume := by
  rw [← integrable_indicator_iff measurableSet_Ioo]
  have heq : (Ioo a b).indicator (fun s ↦ h (t - s)) =
      fun s ↦ (Ioo (t - b) (t - a)).indicator h (t - s) :=
    funext fun s ↦ (indicator_Ioo_sub_eq h a b t s).symm
  rw [heq]
  exact ((integrable_indicator_iff measurableSet_Ioo).mpr hh).comp_sub_left t

private lemma setIntegral_Ioo_split {h : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b < c)
    (hint : IntegrableOn h (Ioo a c) volume) :
    ∫ s in Ioo a c, h s = (∫ s in Ioo a b, h s) + ∫ s in Ioo b c, h s := by
  have h1 : IntegrableOn h (Ioc a b) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hint.mono_set (Ioo_subset_Ioo_right hbc.le)
  have hdisj : Disjoint (Ioc a b) (Ioo b c) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx.2 hy.1
  rw [← Ioc_union_Ioo_eq_Ioo hab hbc, setIntegral_union hdisj measurableSet_Ioo h1
    (hint.mono_set (Ioo_subset_Ioo_left hab)), integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_Ioo_of_nonneg_bound {g : ℝ → ℝ} {a b C : ℝ}
    (hg_meas : Measurable g) (hg0 : ∀ s ∈ Ioo a b, 0 ≤ g s) (hC : ∀ s ∈ Ioo a b, g s ≤ C) :
    IntegrableOn g (Ioo a b) volume := by
  refine (integrableOn_const (C := C) (hs := measure_Ioo_lt_top.ne)).mono'
    hg_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (hg0 s hs)]; exact hC s hs


private lemma IsLongTailedDensity.exists_pos_inf_and_bdd_Icc {f : ℝ → ℝ}
    (hf : IsLongTailedDensity f) (hmeas : Measurable f) :
    ∃ T₁ > 0, (∀ u ≥ T₁, 0 < f u) ∧
      ∀ T₂ ≥ T₁, ∃ δ > 0, ∃ B > 0, ∀ u ∈ Icc T₁ T₂, δ ≤ f u ∧ f u ≤ B := by
  have hK := hf.isSlowlyVarying_comp_log.hasKaramataRepresentation (hmeas.comp Real.measurable_log)
  rw [Asymptotics.hasKaramataRepresentation_iff] at hK
  rcases hK with ⟨c, ε, x₀, c₀, hrep_all⟩
  rw [Asymptotics.isKaramataRepresentation_iff] at hrep_all
  rcases hrep_all with ⟨hx₀, hc₀, hc_lim, _, ⟨M, hM⟩, _, hrep⟩
  obtain ⟨X_c, hX_c⟩ := eventually_atTop.mp
    (hc_lim.eventually (Ioo_mem_nhds (half_lt_self hc₀) (lt_add_of_pos_right c₀ hc₀)))
  let x₁ : ℝ := max (Real.exp 1) (max x₀ X_c)
  have hx₁_ge_x₀ : x₀ ≤ x₁ := (le_max_left _ _).trans (le_max_right _ _)
  let T₁ : ℝ := Real.log x₁
  have hT₁_pos : 0 < T₁ := by
    have hlog := Real.log_le_log (Real.exp_pos 1) (le_max_left _ _ : Real.exp 1 ≤ x₁)
    rw [Real.log_exp] at hlog; linarith
  have hexp_T₁ : Real.exp T₁ = x₁ := Real.exp_log ((Real.exp_pos 1).trans_le (le_max_left _ _))
  have hpos_T₁ : ∀ u ≥ T₁, 0 < f u := fun u hu ↦ by
    have hx_ge : x₁ ≤ Real.exp u := hexp_T₁ ▸ Real.exp_le_exp.mpr hu
    have hcx := (hX_c (Real.exp u) (((le_max_right _ _).trans (le_max_right _ _)).trans hx_ge)).1
    have hfu := hrep (Real.exp u) (hx₁_ge_x₀.trans hx_ge)
    rw [Real.log_exp] at hfu; rw [hfu]
    exact mul_pos ((half_pos hc₀).trans hcx) (Real.exp_pos _)
  refine ⟨T₁, hT₁_pos, hpos_T₁, fun T₂ _ ↦ ?_⟩
  let K : ℝ := (max M 0 / x₀) * (Real.exp T₂ - x₀)
  refine ⟨(c₀ / 2) * Real.exp (-K), mul_pos (half_pos hc₀) (Real.exp_pos _),
    (2 * c₀) * Real.exp K, mul_pos (mul_pos two_pos hc₀) (Real.exp_pos _), fun u hu ↦ ?_⟩
  have hx_x₁ : x₁ ≤ Real.exp u := hexp_T₁ ▸ Real.exp_le_exp.mpr hu.1
  have hx_x₀ : x₀ ≤ Real.exp u := hx₁_ge_x₀.trans hx_x₁
  have hcx := hX_c (Real.exp u) (((le_max_right _ _).trans (le_max_right _ _)).trans hx_x₁)
  have hint_le : |∫ v in x₀..Real.exp u, ε v / v| ≤ K := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀) (b := Real.exp u)
      (C := max M 0 / x₀) (f := fun v ↦ ε v / v) fun v hv ↦ by
        rw [uIoc_of_le hx_x₀] at hv
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (hx₀.trans hv.1)]
        exact div_le_div₀ (le_max_right M 0)
          ((hM (mem_image_of_mem _ hv.1.le)).trans (le_max_left M 0)) hx₀ hv.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx_x₀)] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Real.exp_le_exp.mpr hu.2) x₀) (div_nonneg (le_max_right M 0) hx₀.le))
  have hfu := hrep (Real.exp u) hx_x₀
  rw [Real.log_exp] at hfu; rw [hfu]
  exact ⟨mul_le_mul hcx.1.le (Real.exp_le_exp.mpr (neg_le_of_abs_le hint_le))
      (Real.exp_nonneg _) ((half_pos hc₀).trans hcx.1).le,
    mul_le_mul (by linarith [hcx.2]) (Real.exp_le_exp.mpr (le_of_abs_le hint_le))
      (Real.exp_nonneg _) (mul_pos two_pos hc₀).le⟩


/-! ### 3. Regular Variation Implies $\mathcal{S}_d$ and $n$-Fold Convolution Asymptotics -/

/-- Every Borel measurable regularly varying function at $+\infty$ is long-tailed. -/
theorem isLongTailedDensity_of_isRegularlyVarying {f : ℝ → ℝ} {ρ : ℝ}
    (hrv : Asymptotics.IsRegularlyVarying f ρ) (hmeas : Measurable f) :
    IsLongTailedDensity f := by
  refine isLongTailedDensity_iff.mpr ⟨hrv.eventually_pos, fun s ↦ ?_⟩
  have h_uct := hrv.tendstoUniformlyOn_div hmeas (by norm_num : (0 : ℝ) < 1 / 2) (b := 3 / 2)
  have hc_lim : Tendsto (fun t : ℝ ↦ (1 + s / t) ^ ρ) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + s / t) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h1
    simpa only [Real.one_rpow] using h1.rpow_const (p := ρ) (Or.inl one_ne_zero)
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_gt_atTop (max 1 (2 * |s|)),
    Metric.tendstoUniformlyOn_iff.mp h_uct (ε / 2) (half_pos hε),
    (Metric.tendsto_nhds.mp hc_lim) (ε / 2) (half_pos hε)] with t ht h_u h_c
  have ht_pos : 0 < t := zero_lt_one.trans ((le_max_left _ _).trans_lt ht)
  have hst : |s| / t < 1 / 2 :=
    (div_lt_iff₀ ht_pos).mpr (by linarith [(le_max_right 1 (2 * |s|)).trans_lt ht])
  have hc_mem : 1 + s / t ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    have habs : |s / t| < 1 / 2 := by rwa [abs_div, abs_of_pos ht_pos]
    exact ⟨by linarith [neg_lt_of_abs_lt habs], by linarith [lt_of_abs_lt habs]⟩
  have hu_step := h_u (1 + s / t) hc_mem
  rw [show (1 + s / t) * t = t + s by field_simp [ht_pos.ne']] at hu_step
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add (by rwa [dist_comm]) h_c).trans_eq (add_halves ε))

/-- Any probability density on $(0, \infty)$ regularly varying of index $-\kappa$ ($\kappa > 1$)
is subexponential ($f \in \mathcal{S}_d$). -/
theorem IsProbDensityIoi.isSubexponentialDensity_of_isRegularlyVarying {f : ℝ → ℝ} {κ : ℝ}
    (hf : IsProbDensityIoi f) (hκ : 1 < κ) (hrv : Asymptotics.IsRegularlyVarying f (-κ)) :
    IsSubexponentialDensity f := by
  rcases isProbDensityIoi_iff.mp hf with ⟨hf_meas, hf0, hf_int, hf_one⟩
  have hlt : IsLongTailedDensity f := isLongTailedDensity_of_isRegularlyVarying hrv hf_meas
  refine isSubexponentialDensity_iff.mpr ⟨hf, hlt, ?_⟩
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have h_uct := hrv.tendstoUniformlyOn_div hf_meas (by norm_num : (0 : ℝ) < 1 / 2) (b := 1)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h_uct 1 zero_lt_one)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hrv.eventually_pos
  let B : ℝ := (1 / 2 : ℝ) ^ (-κ) + 1
  have h_pt_B : ∀ {t s : ℝ}, max 1 (max T₀ T₁) ≤ t → s ∈ Ioo 0 (t / 2) →
      f (t - s) / f t ≤ B := fun {t s} ht hs ↦ by
    have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
    have hc : (t - s) / t ∈ Icc (1 / 2 : ℝ) 1 :=
      ⟨(le_div_iff₀ ht0).mpr (by linarith [hs.2]), (div_le_one ht0).mpr (by linarith [hs.1])⟩
    have hc_pos : 0 < (t - s) / t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hc.1
    have hd := hT₀ t (((le_max_left _ _).trans (le_max_right _ _)).trans ht) ((t - s) / t) hc
    rw [div_mul_cancel₀ _ ht0.ne', dist_comm, Real.dist_eq] at hd
    have hc_rpow : ((t - s) / t) ^ (-κ) ≤ (1 / 2 : ℝ) ^ (-κ) := by
      rw [Real.rpow_neg hc_pos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) κ)
        (Real.rpow_le_rpow (by norm_num) hc.1 hκ_pos.le)
    dsimp only [B]; linarith [le_of_abs_le hd.le]
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun t s ↦ (Ioo 0 (t / 2)).indicator (fun s ↦ (f (t - s) / f t) * f s) s
  have hF_meas : ∀ᶠ t in atTop, AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall fun t ↦
      ((((hf_meas.comp (measurable_const.sub measurable_id)).div_const (f t)).mul
        hf_meas).indicator measurableSet_Ioo).aestronglyMeasurable
  have hF_le : ∀ᶠ t in atTop, ∀ᵐ s ∂μ, ‖F t s‖ ≤ B * f s := by
    filter_upwards [eventually_ge_atTop (max 1 (max T₀ T₁))] with t ht
    have hft : 0 < f t := hT₁ t (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    dsimp only [F]
    by_cases hmem : s ∈ Ioo 0 (t / 2)
    · rw [indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg
        (hf0 _ (sub_pos.mpr (hmem.2.trans (half_lt_self (zero_lt_one.trans_le
          ((le_max_left _ _).trans ht)))))) hft.le) (hf0 s hs))]
      exact mul_le_mul_of_nonneg_right (h_pt_B ht hmem) (hf0 s hs)
    · rw [indicator_of_notMem hmem, norm_zero]
      exact mul_nonneg (by dsimp only [B]; positivity) (hf0 s hs)
  have hF_lim : ∀ᵐ s ∂μ, Tendsto (fun t ↦ F t s) atTop (𝓝 (f s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hshift := ((isLongTailedDensity_iff.mp hlt).2 (-s)).mul_const (f s)
    rw [one_mul] at hshift
    refine hshift.congr' ?_
    filter_upwards [eventually_gt_atTop (2 * s)] with t ht
    dsimp only [F]
    rw [indicator_of_mem (s := Ioo 0 (t / 2)) ⟨hs, by linarith [mem_Ioi.mp hs]⟩, sub_eq_add_neg]
  have h_dct := tendsto_integral_filter_of_dominated_convergence _ hF_meas hF_le
    (hf_int.const_mul B) hF_lim
  rw [show ∫ s, f s ∂μ = 1 from hf_one] at h_dct
  refine Asymptotics.isEquivalent_of_tendsto_one (h_dct.congr' ?_)
  filter_upwards [eventually_ge_atTop (max 1 (max T₀ T₁))] with t ht
  have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have hft : 0 < f t := hT₁ t (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
  have hint_half : IntegrableOn (fun s ↦ f (t - s) * f s) (Ioo 0 (t / 2)) volume := by
    refine ((hf_int.mono_set Ioo_subset_Ioi_self).const_mul (B * f t)).mono'
      ((hf_meas.comp (measurable_const.sub measurable_id)).mul hf_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 _ (by linarith [hs.2])) (hf0 s hs.1))]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hft).mp (h_pt_B ht hs)) (hf0 s hs.1)
  have hint_upper : IntegrableOn (fun s ↦ f (t - s) * f s) (Ioo (t / 2) t) volume :=
    (integrableOn_Ioo_sub (h := fun u ↦ f u * f (t - u)) (a := t / 2) (b := t) (t := t)
      (by rw [sub_self, show t - t / 2 = t / 2 by ring]
          exact hint_half.congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioo)).congr_fun
      (fun _ _ ↦ by dsimp only; rw [sub_sub_cancel]) measurableSet_Ioo
  have hsymm : ∫ s in Ioo (t / 2) t, f (t - s) * f s = ∫ s in Ioo 0 (t / 2), f (t - s) * f s := by
    have hrefl := setIntegral_Ioo_sub (fun u ↦ f u * f (t - u)) (t / 2) t t
    rw [sub_self, show t - t / 2 = t / 2 by ring] at hrefl
    exact (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [sub_sub_cancel]).trans
      (hrefl.trans (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _))
  have hint_all : IntegrableOn (fun s ↦ f (t - s) * f s) (Ioo 0 t) volume := by
    rw [← Ioc_union_Ioo_eq_Ioo (half_pos ht0).le (half_lt_self ht0)]
    have h1 : IntegrableOn (fun s ↦ f (t - s) * f s) (Ioc 0 (t / 2)) volume := by
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact hint_half
    exact integrableOn_union.mpr ⟨h1, hint_upper⟩
  have hsplit : posDensityConv f f t = 2 * ∫ s in Ioo 0 (t / 2), f (t - s) * f s := by
    rw [posDensityConv_apply, setIntegral_Ioo_split (half_pos ht0).le (half_lt_self ht0) hint_all,
      hsymm, two_mul]
  change ∫ s in Ioi (0 : ℝ), F t s = posDensityConv f f t / (2 * f t)
  dsimp only [F]
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self, hsplit,
    show ∫ s in Ioo 0 (t / 2), f (t - s) / f t * f s =
      (∫ s in Ioo 0 (t / 2), f (t - s) * f s) / f t by
        rw [← integral_div]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring]
  field_simp [hft.ne']

private lemma integrableOn_conv_of_tail_bdd {f g : ℝ → ℝ} {T₀ t : ℝ} (hT₀ : 0 < T₀)
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hf0 : ∀ s > 0, 0 ≤ f s)
    (hg0 : ∀ s > 0, 0 ≤ g s) (hf_int : IntegrableOn f (Ioi 0) volume)
    (hg_int : IntegrableOn g (Ioi 0) volume)
    (hf_bdd : ∃ Bf > 0, ∀ u ∈ Icc T₀ t, f u ≤ Bf)
    (hg_bdd : ∃ Bg > 0, ∀ u ∈ Icc T₀ t, g u ≤ Bg) (ht : 2 * T₀ < t) :
    IntegrableOn (fun s ↦ g (t - s) * f s) (Ioo 0 t) volume := by
  obtain ⟨Bf, _, hBf⟩ := hf_bdd; obtain ⟨Bg, _, hBg⟩ := hg_bdd
  have ht0 : 0 < t := by linarith
  rw [← Ioc_union_Ioo_eq_Ioo (half_pos ht0).le (half_lt_self ht0)]
  refine integrableOn_union.mpr ⟨?_, ?_⟩
  · refine ((hf_int.mono_set Ioc_subset_Ioi_self).const_mul Bg).mono'
      ((hg_meas.comp (measurable_const.sub measurable_id)).mul hf_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 _ (by linarith [hs.2])) (hf0 s hs.1))]
    exact mul_le_mul_of_nonneg_right (hBg _ ⟨by linarith [hs.2], by linarith [hs.1]⟩) (hf0 s hs.1)
  · refine ((integrableOn_Ioo_sub (by
        rw [sub_self]; exact hg_int.mono_set Ioo_subset_Ioi_self)).mul_const Bf).mono'
      ((hg_meas.comp (measurable_const.sub measurable_id)).mul hf_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 _ (by linarith [hs.2]))
      (hf0 s (hT₀.trans (by linarith [hs.1]))))]
    exact mul_le_mul_of_nonneg_left (hBf s ⟨by linarith [hs.1], hs.2.le⟩)
      (hg0 _ (by linarith [hs.2]))

private lemma setIntegral_conv_three_split {f g : ℝ → ℝ} {A t : ℝ} (hA : 0 < A) (ht : 2 * A < t)
    (hint : IntegrableOn (fun s ↦ g (t - s) * f s) (Ioo 0 t) volume) :
    posDensityConv g f t = (∫ s in Ioo 0 A, g (t - s) * f s) +
      (∫ s in Ioo A (t - A), g (t - s) * f s) + (∫ u in Ioo 0 A, g u * f (t - u)) := by
  rw [posDensityConv_apply, setIntegral_Ioo_split (b := A) hA.le (by linarith) hint,
    setIntegral_Ioo_split (b := t - A) (by linarith) (by linarith)
      (hint.mono_set (Ioo_subset_Ioo_left hA.le)), ← add_assoc]
  congr 1
  have hrefl := setIntegral_Ioo_sub (fun u ↦ g u * f (t - u)) (t - A) t t
  rw [sub_self, sub_sub_cancel] at hrefl
  exact (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [sub_sub_cancel]).trans hrefl

private lemma tendsto_head_conv_div {f g : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf : IsLongTailedDensity f) (hf_meas : Measurable f)
    (hg_int : IntegrableOn g (Ioo 0 A) volume) :
    Tendsto (fun t ↦ (∫ u in Ioo 0 A, g u * f (t - u)) / f t) atTop (𝓝 (∫ u in Ioo 0 A, g u)) := by
  have h_uct := hf.tendstoUniformlyOn_shift_div hf_meas hA
  rw [Metric.tendsto_nhds]; intro ε hε
  let Ig : ℝ := ∫ u in Ioo 0 A, |g u|
  have hIg_nn : 0 ≤ Ig := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
  let η : ℝ := ε / (Ig + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  filter_upwards [(isLongTailedDensity_iff.mp hf).1,
    Metric.tendstoUniformlyOn_iff.mp h_uct η hη] with t _ h_u
  have hrat_int : IntegrableOn (fun u ↦ g u * (f (t - u) / f t - 1)) (Ioo 0 A) volume := by
    refine (hg_int.norm.mul_const η).mono'
      (hg_int.aestronglyMeasurable.mul
        (((hf_meas.comp (measurable_const.sub measurable_id)).div_const (f t)).sub
          measurable_const).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hd := h_u u ⟨hu.1.le, hu.2.le⟩
    rw [dist_comm, Real.dist_eq] at hd; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hd.le (abs_nonneg _)
  have hint1 : IntegrableOn (fun u ↦ g u * (f (t - u) / f t)) (Ioo 0 A) volume :=
    (hrat_int.add hg_int).congr_fun (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioo
  have h_diff : (∫ u in Ioo 0 A, g u * f (t - u)) / f t - ∫ u in Ioo 0 A, g u =
      ∫ u in Ioo 0 A, g u * (f (t - u) / f t - 1) := by
    rw [show (∫ u in Ioo 0 A, g u * f (t - u)) / f t = ∫ u in Ioo 0 A, g u * (f (t - u) / f t) by
        rw [← integral_div]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring,
      ← integral_sub hint1 hg_int]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  rw [Real.dist_eq, h_diff, ← Real.norm_eq_abs]
  calc ‖∫ u in Ioo 0 A, g u * (f (t - u) / f t - 1)‖
      ≤ ∫ u in Ioo 0 A, ‖g u * (f (t - u) / f t - 1)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioo 0 A, |g u| * η := setIntegral_mono_on hrat_int.norm (hg_int.norm.mul_const η)
        measurableSet_Ioo fun u hu ↦ by
          have hd := h_u u ⟨hu.1.le, hu.2.le⟩
          rw [dist_comm, Real.dist_eq] at hd; rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left hd.le (abs_nonneg _)
    _ = Ig * η := integral_mul_const η _
    _ < (Ig + 1) * η := mul_lt_mul_of_pos_right (by linarith) hη
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma IsSubexponentialDensity.tendsto_middle_integral_div {f : ℝ → ℝ}
    (hf : IsSubexponentialDensity f) {T₁ A : ℝ} (hT₁ : 0 < T₁)
    (hbd_f : ∀ T₂ ≥ T₁, ∃ δ > 0, ∃ B > 0, ∀ u ∈ Icc T₁ T₂, δ ≤ f u ∧ f u ≤ B)
    (hAT₁ : T₁ ≤ A) :
    Tendsto (fun t ↦ (∫ s in Ioo A (t - A), f (t - s) * f s) / f t)
      atTop (𝓝 (2 * ∫ s in Ioi A, f s)) := by
  rcases isSubexponentialDensity_iff.mp hf with ⟨hprob, hlt, heq2⟩
  rcases isProbDensityIoi_iff.mp hprob with ⟨hf_meas, hf0, hf_int, hf_one⟩
  have hA : 0 < A := hT₁.trans_le hAT₁
  have hconv_lim : Tendsto (fun t ↦ posDensityConv f f t / f t) atTop (𝓝 2) := by
    have h1 := (Asymptotics.isEquivalent_iff_tendsto_one
      ((isLongTailedDensity_iff.mp hlt).1.mono fun _ h ↦ (mul_pos two_pos h).ne')).mp heq2
    have h2 := h1.mul_const (2 : ℝ); rw [one_mul] at h2
    exact h2.congr' ((isLongTailedDensity_iff.mp hlt).1.mono fun t hft ↦ by
      dsimp only [Pi.div_apply]; field_simp [hft.ne'])
  have hhead_lim := tendsto_head_conv_div hA.le hlt hf_meas (hf_int.mono_set Ioo_subset_Ioi_self)
  have hsub := hconv_lim.sub (hhead_lim.const_mul 2)
  have htail_eq : 2 - 2 * ∫ u in Ioo 0 A, f u = 2 * ∫ s in Ioi A, f s := by
    have hsum : (∫ u in Ioo 0 A, f u) + ∫ s in Ioi A, f s = 1 := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hf_int.mono_set Ioc_subset_Ioi_self) (hf_int.mono_set (Ioi_subset_Ioi hA.le)),
        Ioc_union_Ioi_eq_Ioi hA.le, hf_one]
    linarith
  rw [htail_eq] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * A), (isLongTailedDensity_iff.mp hlt).1] with t ht _
  obtain ⟨_, _, Bf, hBf_pos, hBf⟩ := hbd_f t (by linarith)
  have hint := integrableOn_conv_of_tail_bdd hT₁ hf_meas hf_meas hf0 hf0 hf_int hf_int
    ⟨Bf, hBf_pos, fun u hu ↦ (hBf u hu).2⟩ ⟨Bf, hBf_pos, fun u hu ↦ (hBf u hu).2⟩ (by linarith)
  have h3 := setIntegral_conv_three_split hA ht hint
  have h_comm : ∫ s in Ioo 0 A, f (t - s) * f s = ∫ u in Ioo 0 A, f u * f (t - u) :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _
  rw [h_comm] at h3; rw [h3]; ring

private lemma tendsto_setIntegral_Ioi_zero {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg0 : ∀ s > 0, 0 ≤ g s) (hg_int : IntegrableOn g (Ioi 0) volume) :
    Tendsto (fun A ↦ ∫ s in Ioi A, g s) atTop (𝓝 0) := by
  have h_ind : Tendsto (fun A ↦ ∫ s, (Ioi A).indicator g s) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ (Ioi 0).indicator g s)
      (Eventually.of_forall fun _ ↦ (hg_meas.indicator measurableSet_Ioi).aestronglyMeasurable)
      ?_ ((integrable_indicator_iff measurableSet_Ioi).mpr hg_int) ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
      refine Eventually.of_forall fun s ↦ ?_
      by_cases hsA : A < s
      · rw [indicator_of_mem (s := Ioi A) hsA, indicator_of_mem (s := Ioi 0) (hA.trans_lt hsA),
          Real.norm_eq_abs, abs_of_nonneg (hg0 s (hA.trans_lt hsA))]
      · rw [indicator_of_notMem (s := Ioi A) hsA, norm_zero]
        exact Set.indicator_nonneg (fun u hu ↦ hg0 u hu) s
    · refine Eventually.of_forall fun s ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop s] with A hA
      exact (indicator_of_notMem (s := Ioi A) (f := g) (not_lt.mpr hA)).symm
  rw [integral_zero] at h_ind
  exact h_ind.congr fun _ ↦ integral_indicator measurableSet_Ioi

private lemma IsSubexponentialDensity.tendsto_posDensityConv_div {f g : ℝ → ℝ} {c : ℝ}
    (hf : IsSubexponentialDensity f) (hg_meas : Measurable g) (hg0 : ∀ t > 0, 0 ≤ g t)
    (hg_int : IntegrableOn g (Ioi 0) volume) (hc : 0 ≤ c)
    (hlim : Tendsto (fun t ↦ g t / f t) atTop (𝓝 c)) :
    Tendsto (fun t ↦ posDensityConv g f t / f t) atTop (𝓝 (c + ∫ s in Ioi 0, g s)) := by
  rcases isSubexponentialDensity_iff.mp hf with ⟨hprob, hlt, _⟩
  rcases isProbDensityIoi_iff.mp hprob with ⟨hf_meas, hf0, hf_int, hf_one⟩
  obtain ⟨T₁, hT₁, hpos_f, hbd_f⟩ := hlt.exists_pos_inf_and_bdd_Icc hf_meas
  rw [Metric.tendsto_nhds]; intro ε hε
  let η : ℝ := min 1 (ε / (10 * (c + 1)))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_le_ε : 10 * (c + 1) * η ≤ ε :=
    (le_div_iff₀' (by positivity)).mp (min_le_right 1 (ε / (10 * (c + 1))))
  obtain ⟨U_g, hU_g⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) η hη)
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp
    (tendsto_setIntegral_Ioi_zero hf_meas hf0 hf_int)) η hη)
  obtain ⟨A₂, hA₂⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp
    (tendsto_setIntegral_Ioi_zero hg_meas hg0 hg_int)) (ε / 4) (div_pos hε (by norm_num)))
  let A : ℝ := max T₁ (max U_g (max A₁ A₂))
  have hAT₁ : T₁ ≤ A := le_max_left _ _
  have hA_pos : 0 < A := hT₁.trans_le hAT₁
  have hg_sand : ∀ u ≥ A, (c - η) * f u ≤ g u ∧ g u ≤ (c + η) * f u := fun u hu ↦ by
    have hfu := hpos_f u (hAT₁.trans hu)
    have hd := hU_g u (((le_max_left _ _).trans (le_max_right T₁ _)).trans hu)
    rw [Real.dist_eq, abs_lt] at hd
    exact ⟨(le_div_iff₀ hfu).mp (by linarith), (div_le_iff₀ hfu).mp (by linarith)⟩
  have hfA_lt : ∫ s in Ioi A, f s < η := by
    have hd := hA₁ A (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right T₁ _))))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg
      (setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hf0 s (hA_pos.trans hs))] at hd
  have hgA_lt : ∫ s in Ioi A, g s < ε / 4 := by
    have hd := hA₂ A (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right T₁ _))))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg
      (setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hg0 s (hA_pos.trans hs))] at hd
  have hf_sum : (∫ u in Ioo 0 A, f u) + ∫ s in Ioi A, f s = 1 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hf_int.mono_set Ioc_subset_Ioi_self) (hf_int.mono_set (Ioi_subset_Ioi hA_pos.le)),
      Ioc_union_Ioi_eq_Ioi hA_pos.le, hf_one]
  have hg_sum : (∫ u in Ioo 0 A, g u) + ∫ s in Ioi A, g s = ∫ s in Ioi 0, g s := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hg_int.mono_set Ioc_subset_Ioi_self) (hg_int.mono_set (Ioi_subset_Ioi hA_pos.le)),
      Ioc_union_Ioi_eq_Ioi hA_pos.le]
  let qf : ℝ → ℝ := fun t ↦ (∫ u in Ioo 0 A, f u * f (t - u)) / f t
  let qg : ℝ → ℝ := fun t ↦ (∫ u in Ioo 0 A, g u * f (t - u)) / f t
  let qm : ℝ → ℝ := fun t ↦ (∫ s in Ioo A (t - A), f (t - s) * f s) / f t
  have h_lim_up : Tendsto (fun t ↦ (c + η) * qf t + (c + 1) * qm t + qg t) atTop
      (𝓝 ((c + η) * (∫ u in Ioo 0 A, f u) + (c + 1) * (2 * ∫ s in Ioi A, f s) +
        ∫ u in Ioo 0 A, g u)) :=
    (((tendsto_head_conv_div hA_pos.le hlt hf_meas (hf_int.mono_set Ioo_subset_Ioi_self)).const_mul
      (c + η)).add ((hf.tendsto_middle_integral_div hT₁ hbd_f hAT₁).const_mul (c + 1))).add
      (tendsto_head_conv_div hA_pos.le hlt hf_meas (hg_int.mono_set Ioo_subset_Ioi_self))
  have h_lim_lo : Tendsto (fun t ↦ (c - η) * qf t + qg t) atTop
      (𝓝 ((c - η) * (∫ u in Ioo 0 A, f u) + ∫ u in Ioo 0 A, g u)) :=
    ((tendsto_head_conv_div hA_pos.le hlt hf_meas (hf_int.mono_set Ioo_subset_Ioi_self)).const_mul
      (c - η)).add
        (tendsto_head_conv_div hA_pos.le hlt hf_meas (hg_int.mono_set Ioo_subset_Ioi_self))
  have hf0A : 0 ≤ ∫ u in Ioo 0 A, f u := setIntegral_nonneg measurableSet_Ioo fun s hs ↦ hf0 s hs.1
  have hfA0 : 0 ≤ ∫ s in Ioi A, f s :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hf0 s (hA_pos.trans hs)
  have hgA0 : 0 ≤ ∫ s in Ioi A, g s :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hg0 s (hA_pos.trans hs)
  filter_upwards [eventually_gt_atTop (2 * A),
    h_lim_up.eventually (gt_mem_nhds (by nlinarith :
      (c + η) * (∫ u in Ioo 0 A, f u) + (c + 1) * (2 * ∫ s in Ioi A, f s) +
        ∫ u in Ioo 0 A, g u < (c + ∫ s in Ioi 0, g s) + ε)),
    h_lim_lo.eventually (lt_mem_nhds (by nlinarith : (c + ∫ s in Ioi 0, g s) - ε <
      (c - η) * (∫ u in Ioo 0 A, f u) + ∫ u in Ioo 0 A, g u))] with t ht h_up h_lo
  have hft : 0 < f t := hpos_f t (by linarith)
  obtain ⟨_, _, Bf, hBf_pos, hBf⟩ := hbd_f t (by linarith)
  have hint_gf : IntegrableOn (fun s ↦ g (t - s) * f s) (Ioo 0 t) volume :=
    integrableOn_conv_of_tail_bdd hA_pos hf_meas hg_meas hf0 hg0 hf_int hg_int
      ⟨Bf, hBf_pos, fun u hu ↦ (hBf u ⟨hAT₁.trans hu.1, hu.2⟩).2⟩
      ⟨(c + 1) * Bf + 1, by positivity, fun u hu ↦ by
        have h1 := (hg_sand u hu.1).2
        have h2 : (c + η) * f u ≤ (c + 1) * f u :=
          mul_le_mul_of_nonneg_right (by linarith) (hpos_f u (hAT₁.trans hu.1)).le
        have h3 := (hBf u ⟨hAT₁.trans hu.1, hu.2⟩).2
        nlinarith⟩ ht
  have hint_ff : IntegrableOn (fun s ↦ f (t - s) * f s) (Ioo 0 t) volume :=
    integrableOn_conv_of_tail_bdd hT₁ hf_meas hf_meas hf0 hf0 hf_int hf_int
      ⟨Bf, hBf_pos, fun u hu ↦ (hBf u hu).2⟩ ⟨Bf, hBf_pos, fun u hu ↦ (hBf u hu).2⟩ (by linarith)
  have hsub_A : Ioo 0 A ⊆ Ioo 0 t := Ioo_subset_Ioo le_rfl (by linarith)
  have hcomm_ff : ∫ s in Ioo 0 A, f (t - s) * f s = ∫ u in Ioo 0 A, f u * f (t - u) :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _
  have h1_lo : (c - η) * qf t ≤ (∫ s in Ioo 0 A, g (t - s) * f s) / f t := by
    dsimp only [qf]; rw [← hcomm_ff, ← mul_div_assoc, ← integral_const_mul]
    exact div_le_div_of_nonneg_right (setIntegral_mono_on ((hint_ff.mono_set hsub_A).const_mul _)
      (hint_gf.mono_set hsub_A) measurableSet_Ioo fun s hs ↦ by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hg_sand _ (by linarith [hs.2])).1
          (hf0 s hs.1)) hft.le
  have h1_up : (∫ s in Ioo 0 A, g (t - s) * f s) / f t ≤ (c + η) * qf t := by
    dsimp only [qf]; rw [← hcomm_ff, ← mul_div_assoc, ← integral_const_mul]
    exact div_le_div_of_nonneg_right (setIntegral_mono_on (hint_gf.mono_set hsub_A)
      ((hint_ff.mono_set hsub_A).const_mul _) measurableSet_Ioo fun s hs ↦ by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hg_sand _ (by linarith [hs.2])).2
          (hf0 s hs.1)) hft.le
  have h2_lo : 0 ≤ (∫ s in Ioo A (t - A), g (t - s) * f s) / f t :=
    div_nonneg (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (hg0 _ (by linarith [hs.2])) (hf0 s (hA_pos.trans hs.1))) hft.le
  have h2_up : (∫ s in Ioo A (t - A), g (t - s) * f s) / f t ≤ (c + 1) * qm t := by
    dsimp only [qm]; rw [← mul_div_assoc, ← integral_const_mul]
    exact div_le_div_of_nonneg_right (setIntegral_mono_on
      (hint_gf.mono_set (Ioo_subset_Ioo hA_pos.le (by linarith)))
      ((hint_ff.mono_set (Ioo_subset_Ioo hA_pos.le (by linarith))).const_mul _) measurableSet_Ioo
      fun s hs ↦ by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((hg_sand _ (by linarith [hs.2])).2.trans
          (mul_le_mul_of_nonneg_right (by linarith) (hpos_f _ (by linarith [hs.2])).le))
          (hf0 s (hA_pos.trans hs.1))) hft.le
  have h3 := setIntegral_conv_three_split hA_pos ht hint_gf
  have hq_eq : posDensityConv g f t / f t =
      (∫ s in Ioo 0 A, g (t - s) * f s) / f t +
        (∫ s in Ioo A (t - A), g (t - s) * f s) / f t + qg t := by
    dsimp only [qg]; rw [h3]; ring
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- For every subexponential probability density $f \in \mathcal{S}_d$ and integer $n \ge 1$,
$f^{\ast n}(t) \sim n f(t)$ as $t \to +\infty$. -/
theorem IsSubexponentialDensity.isEquivalent_posDensityConvPow {f : ℝ → ℝ}
    (hf : IsSubexponentialDensity f) :
    ∀ {n : ℕ}, 1 ≤ n →
      Asymptotics.IsEquivalent atTop (posDensityConvPow f n) (fun t ↦ (n : ℝ) * f t)
  | 0, hn => absurd hn (by omega)
  | 1, _ => by
    simpa only [(posDensityConvPow_def f).2.1, Nat.cast_one, one_mul] using
      Asymptotics.IsEquivalent.refl
  | m + 2, _ => by
    rcases isSubexponentialDensity_iff.mp hf with ⟨hprob, hlt, _⟩
    have hm1 := hf.isEquivalent_posDensityConvPow (Nat.succ_pos m)
    rcases isProbDensityIoi_iff.mp (isProbDensityIoi_posDensityConvPow hprob (Nat.succ_pos m))
      with ⟨hgm, hg0, hgi, hg1⟩
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    have hlim_m1 : Tendsto (fun t ↦ posDensityConvPow f (m + 1) t / f t) atTop
        (𝓝 ((m + 1 : ℕ) : ℝ)) := by
      have h1 := (Asymptotics.isEquivalent_iff_tendsto_one
        ((isLongTailedDensity_iff.mp hlt).1.mono fun _ h ↦ (mul_pos hm1_pos h).ne')).mp hm1
      have h2 := h1.mul_const ((m + 1 : ℕ) : ℝ); rw [one_mul] at h2
      exact h2.congr' ((isLongTailedDensity_iff.mp hlt).1.mono fun t hft ↦ by
        dsimp only [Pi.div_apply, Nat.succ_eq_add_one]; field_simp [hft.ne'])
    have hstep := hf.tendsto_posDensityConv_div hgm hg0 hgi hm1_pos.le hlim_m1
    rw [hg1, show ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) by push_cast; ring] at hstep
    have hm2_pos : (0 : ℝ) < (m + 2 : ℕ) := by exact_mod_cast Nat.succ_pos (m + 1)
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hdiv := hstep.div_const ((m + 2 : ℕ) : ℝ); rw [div_self hm2_pos.ne'] at hdiv
    exact hdiv.congr' ((isLongTailedDensity_iff.mp hlt).1.mono fun t _ ↦ by
      dsimp only [Pi.div_apply, Nat.succ_eq_add_one]; rw [posDensityConvPow_add_two, div_div,
        mul_comm (f t)])

/-! ### 4. Kesten's Uniform Exponential Bound -/

/-- Kesten's uniform bound for bounded subexponential densities: if $f \in \mathcal{S}_d$ is
globally bounded on $(0, \infty)$, then for every $\varepsilon \in (0, 1)$ there exist $C > 0$ and
$t_0 > 0$ such that $f^{\ast n}(t) \le C (1 + \varepsilon)^n f(t)$ for all $n \ge 1$ and
$t \ge t_0$. -/
theorem IsSubexponentialDensity.exists_kesten_bound_of_bdd {f : ℝ → ℝ}
    (hf : IsSubexponentialDensity f) (hbdd : ∃ M, ∀ t > 0, f t ≤ M) {ε : ℝ}
    (hε : ε ∈ Ioo 0 1) :
    ∃ C > 0, ∃ t₀ > 0, ∀ n ≥ 1, ∀ t ≥ t₀,
      posDensityConvPow f n t ≤ C * (1 + ε) ^ n * f t := by
  rcases isSubexponentialDensity_iff.mp hf with ⟨hprob, hlt, _⟩
  rcases isProbDensityIoi_iff.mp hprob with ⟨hf_meas, hf0, hf_int, hf_one⟩
  obtain ⟨M, hM⟩ := hbdd
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := zero_lt_one.trans_le (le_max_right M 1)
  have hf_le_M' : ∀ t > 0, f t ≤ M' := fun t ht ↦ (hM t ht).trans (le_max_left M 1)
  let δ : ℝ := ε / 3
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [hε.1]
  obtain ⟨T₁, hT₁_pos, hpos_T₁, hbd_T₁⟩ := hlt.exists_pos_inf_and_bdd_Icc hf_meas
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp
    (tendsto_setIntegral_Ioi_zero hf_meas hf0 hf_int)) (δ / 4) (div_pos hδ_pos (by norm_num)))
  let A : ℝ := max 1 (max T₁ A₀)
  have hAT₁ : T₁ ≤ A := (le_max_left _ _).trans (le_max_right 1 _)
  have hA_pos : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hfA_lt : 2 * ∫ s in Ioi A, f s < δ / 2 := by
    have hd := hA₀ A ((le_max_right _ _).trans (le_max_right 1 _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hf0 s (hA_pos.trans hs))] at hd
    linarith
  obtain ⟨U_A, hU_A⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (hlt.tendstoUniformlyOn_shift_div hf_meas hA_pos.le) δ hδ_pos)
  obtain ⟨U_mid, hU_mid⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp
    (hf.tendsto_middle_integral_div hT₁_pos hbd_T₁ hAT₁)) (δ / 2) (half_pos hδ_pos))
  let T : ℝ := max (2 * A + 1) (max T₁ (max U_A U_mid))
  have hT_ge_T₁ : T₁ ≤ T := (le_max_left _ _).trans (le_max_right (2 * A + 1) _)
  have hT_pos : 0 < T := hT₁_pos.trans_le hT_ge_T₁
  have h_i : ∀ t ≥ T, ∀ s ∈ Icc 0 A, f (t - s) ≤ (1 + δ) * f t := fun t ht s hs ↦ by
    have hd := hU_A t
      (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ht) s hs
    rw [dist_comm, Real.dist_eq] at hd
    exact (div_le_iff₀ (hpos_T₁ t (hT_ge_T₁.trans ht))).mp (by linarith [le_of_abs_le hd.le])
  have h_ii : ∀ t ≥ T, ∫ s in Ioo A (t - A), f (t - s) * f s ≤ δ * f t := fun t ht ↦ by
    have hd := hU_mid t
      (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ht)
    rw [Real.dist_eq] at hd
    exact (div_le_iff₀ (hpos_T₁ t (hT_ge_T₁.trans ht))).mp
      (by linarith [le_of_abs_le hd.le, hfA_lt])
  obtain ⟨U_T, hU_T⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (hlt.tendstoUniformlyOn_shift_div hf_meas hT_pos.le) 1 zero_lt_one)
  let T₂ : ℝ := max (T + A + 1) U_T
  have h_iii : ∀ t ≥ T₂, ∀ u ∈ Icc 0 T, f (t - u) ≤ 2 * f t := fun t ht u hu ↦ by
    have hd := hU_T t ((le_max_right _ _).trans ht) u hu
    rw [dist_comm, Real.dist_eq] at hd
    exact (div_le_iff₀ (hpos_T₁ t (by linarith [le_max_left (T + A + 1) U_T]))).mp
      (by linarith [le_of_abs_le hd.le])
  obtain ⟨m, hm_pos, _, _, hm_bd⟩ := hbd_T₁ T₂ (by linarith [le_max_left (T + A + 1) U_T])
  let C : ℝ := max 1 (max (M' / m) (2 / δ))
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have h1ε_ge1 : 1 ≤ 1 + ε := by linarith [hε.1]
  refine ⟨C, hC_pos, T, hT_pos, ?_⟩
  have hind : ∀ k : ℕ, ∀ t ≥ T,
      posDensityConvPow f (k + 1) t ≤ C * (1 + ε) ^ (k + 1) * f t := by
    intro k; induction k with
    | zero =>
      intro t ht; rw [posDensityConvPow_one, pow_one]
      exact le_mul_of_one_le_left (hpos_T₁ t (hT_ge_T₁.trans ht)).le
        (one_le_mul_of_one_le_of_one_le (le_max_left _ _) h1ε_ge1)
    | succ k ih =>
      intro t ht
      have hft : 0 < f t := hpos_T₁ t (hT_ge_T₁.trans ht)
      rcases le_or_gt t T₂ with ht_le | ht_gt
      · have h_unif := posDensityConvPow_le_of_bdd hf_meas hf0 hf_int hf_one.le hM'_pos.le
          hf_le_M' (Nat.succ_pos (k + 1)) (hT_pos.trans_le ht)
        have hM'_le : M' ≤ C * f t :=
          ((div_le_iff₀ hm_pos).mp ((le_max_left _ _).trans (le_max_right 1 _))).trans
            (mul_le_mul_of_nonneg_left (hm_bd t ⟨hT_ge_T₁.trans ht, ht_le⟩).1 hC_pos.le)
        exact h_unif.trans (hM'_le.trans (by
          have : 1 ≤ (1 + ε) ^ (k + 2) := one_le_pow₀ h1ε_ge1; nlinarith))
      · let g : ℝ → ℝ := posDensityConvPow f (k + 1)
        rcases isProbDensityIoi_iff.mp (isProbDensityIoi_posDensityConvPow hprob (Nat.succ_pos k))
          with ⟨hg_meas, hg0, hg_int, hg_one⟩
        have hint_all : IntegrableOn (fun s ↦ g (t - s) * f s) (Ioo 0 t) volume := by
          refine ((hf_int.mono_set Ioo_subset_Ioi_self).const_mul M').mono'
            ((hg_meas.comp (measurable_const.sub measurable_id)).mul
              hf_meas).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 _ (sub_pos.mpr hs.2)) (hf0 s hs.1))]
          exact mul_le_mul_of_nonneg_right
            (posDensityConvPow_le_of_bdd hf_meas hf0 hf_int hf_one.le hM'_pos.le hf_le_M'
              (Nat.succ_pos k) (sub_pos.mpr hs.2)) (hf0 s hs.1)
        have hT_2A : 2 * A < T := by
          linarith [le_max_left (2 * A + 1) (max T₁ (max U_A U_mid))]
        have ht_TA : T + A < t := lt_trans (by linarith [le_max_left (T + A + 1) U_T]) ht_gt
        have h_split : posDensityConvPow f (k + 2) t =
            (∫ s in Ioo 0 A, g (t - s) * f s) + (∫ s in Ioo A (t - T), g (t - s) * f s) +
              ∫ s in Ioo (t - T) t, g (t - s) * f s := by
          rw [posDensityConvPow_add_two, posDensityConv_apply,
            setIntegral_Ioo_split (b := A) hA_pos.le (by linarith) hint_all,
            setIntegral_Ioo_split (b := t - T) (by linarith) (by linarith)
              (hint_all.mono_set (Ioo_subset_Ioo_left hA_pos.le)), add_assoc]
        let K₁ : ℝ := C * (1 + ε) ^ (k + 1)
        have hK₁_pos : 0 < K₁ := mul_pos hC_pos (pow_pos (by linarith) _)
        have hI₁ : ∫ s in Ioo 0 A, g (t - s) * f s ≤ K₁ * (1 + δ) * f t := by
          calc ∫ s in Ioo 0 A, g (t - s) * f s
              ≤ ∫ s in Ioo 0 A, (K₁ * (1 + δ) * f t) * f s :=
                setIntegral_mono_on (hint_all.mono_set (Ioo_subset_Ioo le_rfl (by linarith)))
                  ((hf_int.mono_set Ioo_subset_Ioi_self).const_mul _) measurableSet_Ioo
                  fun s hs ↦ by
                    have hg_le := ih (t - s) (by linarith [hs.2])
                    have hf_le := h_i t ht s ⟨hs.1.le, hs.2.le⟩
                    calc g (t - s) * f s ≤ (K₁ * f (t - s)) * f s :=
                          mul_le_mul_of_nonneg_right hg_le (hf0 s hs.1)
                      _ ≤ (K₁ * ((1 + δ) * f t)) * f s :=
                          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf_le hK₁_pos.le)
                            (hf0 s hs.1)
                      _ = (K₁ * (1 + δ) * f t) * f s := by ring
            _ = (K₁ * (1 + δ) * f t) * ∫ s in Ioo 0 A, f s := integral_const_mul _ _
            _ ≤ K₁ * (1 + δ) * f t := mul_le_of_le_one_right (by positivity)
                ((setIntegral_mono_set hf_int (ae_restrict_of_forall_mem measurableSet_Ioi hf0)
                  Ioo_subset_Ioi_self.eventuallySubset).trans_eq hf_one)
        have hI₂ : ∫ s in Ioo A (t - T), g (t - s) * f s ≤ K₁ * δ * f t := by
          obtain ⟨_, _, Bf, hBf_pos, hBf⟩ := hbd_T₁ t (hT_ge_T₁.trans ht)
          have hint_ff : IntegrableOn (fun s ↦ f (t - s) * f s) (Ioo A (t - A)) volume :=
            (integrableOn_conv_of_tail_bdd hT₁_pos hf_meas hf_meas hf0 hf0 hf_int hf_int
              ⟨Bf, hBf_pos, fun u hu ↦ (hBf u hu).2⟩ ⟨Bf, hBf_pos, fun u hu ↦ (hBf u hu).2⟩
              (by linarith)).mono_set (fun s hs ↦ ⟨hA_pos.trans hs.1, hs.2.trans (by linarith)⟩)
          have hsub_mid : Ioo A (t - T) ⊆ Ioo A (t - A) := Ioo_subset_Ioo le_rfl (by linarith)
          calc ∫ s in Ioo A (t - T), g (t - s) * f s
              ≤ ∫ s in Ioo A (t - T), K₁ * (f (t - s) * f s) :=
                setIntegral_mono_on
                  (hint_all.mono_set (fun s hs ↦ ⟨hA_pos.trans hs.1, hs.2.trans (by linarith)⟩))
                  ((hint_ff.mono_set hsub_mid).const_mul K₁) measurableSet_Ioo fun s hs ↦ by
                    rw [← mul_assoc]
                    exact mul_le_mul_of_nonneg_right (ih (t - s) (by linarith [hs.2]))
                      (hf0 s (hA_pos.trans hs.1))
            _ = K₁ * ∫ s in Ioo A (t - T), f (t - s) * f s := integral_const_mul _ _
            _ ≤ K₁ * ∫ s in Ioo A (t - A), f (t - s) * f s := mul_le_mul_of_nonneg_left
                (setIntegral_mono_set hint_ff (ae_restrict_of_forall_mem measurableSet_Ioo
                  fun s hs ↦ mul_nonneg (hf0 _ (by linarith [hs.2])) (hf0 s (hA_pos.trans hs.1)))
                  hsub_mid.eventuallySubset) hK₁_pos.le
            _ ≤ K₁ * δ * f t := by nlinarith [h_ii t ht]
        have hI₃ : ∫ s in Ioo (t - T) t, g (t - s) * f s ≤ K₁ * δ * f t := by
          have hrefl : ∫ s in Ioo (t - T) t, g (t - s) * f s = ∫ u in Ioo 0 T, g u * f (t - u) := by
            have h := setIntegral_Ioo_sub (fun u ↦ g u * f (t - u)) (t - T) t t
            rw [sub_self, sub_sub_cancel] at h
            exact (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [sub_sub_cancel]).trans h
          have hint_gf : IntegrableOn (fun u ↦ g u * f (t - u)) (Ioo 0 T) volume := by
            refine ((hg_int.mono_set Ioo_subset_Ioi_self).mul_const (2 * f t)).mono'
              (hg_meas.mul (hf_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
              ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 u hu.1)
              (hf0 _ (by linarith [hu.2])))]
            exact mul_le_mul_of_nonneg_left (h_iii t ht_gt.le u ⟨hu.1.le, hu.2.le⟩) (hg0 u hu.1)
          have h2_le : 2 ≤ K₁ * δ := by
            have hC_δ : 2 ≤ C * δ :=
              (div_le_iff₀ hδ_pos).mp ((le_max_right _ _).trans (le_max_right 1 _))
            have h1p : 1 ≤ (1 + ε) ^ (k + 1) := one_le_pow₀ h1ε_ge1
            dsimp only [K₁]; nlinarith
          rw [hrefl]
          calc ∫ u in Ioo 0 T, g u * f (t - u)
              ≤ ∫ u in Ioo 0 T, g u * (2 * f t) :=
                setIntegral_mono_on hint_gf
                  ((hg_int.mono_set Ioo_subset_Ioi_self).mul_const _) measurableSet_Ioo fun u hu ↦
                    mul_le_mul_of_nonneg_left (h_iii t ht_gt.le u ⟨hu.1.le, hu.2.le⟩) (hg0 u hu.1)
            _ = (∫ u in Ioo 0 T, g u) * (2 * f t) := integral_mul_const _ _
            _ ≤ 2 * f t := mul_le_of_le_one_left (by positivity)
                ((setIntegral_mono_set hg_int (ae_restrict_of_forall_mem measurableSet_Ioi hg0)
                  Ioo_subset_Ioi_self.eventuallySubset).trans_eq hg_one)
            _ ≤ K₁ * δ * f t := mul_le_mul_of_nonneg_right h2_le hft.le
        rw [h_split]
        calc (∫ s in Ioo 0 A, g (t - s) * f s) + (∫ s in Ioo A (t - T), g (t - s) * f s) +
              ∫ s in Ioo (t - T) t, g (t - s) * f s
            ≤ K₁ * (1 + δ) * f t + K₁ * δ * f t + K₁ * δ * f t :=
              add_le_add (add_le_add hI₁ hI₂) hI₃
          _ = C * (1 + ε) ^ (k + 2) * f t := by dsimp only [K₁, δ]; rw [pow_succ]; ring
  intro n hn t ht
  rcases n with _ | k
  · omega
  · exact hind k t ht


end ProbabilityTheory
