module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Half-Line Monotone Power-Integral, Muckenhoupt–Hardy, and Knopp–Levin Inequalities

This module establishes the one-dimensional weighted integral inequalities on the positive half-line
$(0, \infty)$ supporting continuous Hardy and exponential-mean analysis:

1. **Monotone power-integral chain-rule inequalities**: sharp upper bounds for
   $\int_0^R w(t)\bigl(\int_0^t w(s)\,ds\bigr)^{-\theta}\,dt$ and
   $\int_R^\infty u(t)\bigl(\int_t^\infty u(s)\,ds\bigr)^{-\theta}\,dt$ when $0 < \theta < 1$.
2. **Two-weight Muckenhoupt–Bradley Hardy inequality ($1 < p \le q$)**: characterization of the
   two-weight $L^p(v) \to L^q(u)$ Hardy operator via the one-dimensional Muckenhoupt constant
   `MeasureTheory.muckenhouptConst1D`, with explicit sufficiency, necessity, and best-constant
   bounds.
3. **Exponential-mean Knopp / Levin–Cochran–Lee inequality ($1 \le k$)**: weighted $L^k$ control
   of $\exp\bigl(U^{-1}\int_0^U \log G(V)\,dV\bigr)$ by $\int_0^\infty G(V)\,dV$ with optimal
   constant $e \cdot k^{-1/k}$, together with sharpness and power-weight witnesses.

## Main declarations

- `MeasureTheory.lintegral_Ioo_mul_rpow_neg_le`, `MeasureTheory.lintegral_Ioi_mul_rpow_neg_le`:
  monotone power-integral chain-rule inequalities on $(0, R)$ and $(R, \infty)$ ($0 < \theta < 1$).
- `MeasureTheory.muckenhouptConst1D`, `MeasureTheory.muckenhouptConst1D_def`,
  `MeasureTheory.muckenhouptConst1D_apply`, `MeasureTheory.HoldsTwoWeightHardy1D`,
  `MeasureTheory.holdsTwoWeightHardy1D_iff`, `MeasureTheory.HoldsTwoWeightHardy1D.nonneg`,
  `MeasureTheory.HoldsTwoWeightHardy1D.mono`, `MeasureTheory.bestTwoWeightHardyConst1D`,
  `MeasureTheory.bestTwoWeightHardyConst1D_def`: one-dimensional Muckenhoupt–Bradley constant,
  two-weight Hardy predicate, and best constant.
- `MeasureTheory.holdsTwoWeightHardy1D_of_lt_top`,
  `MeasureTheory.muckenhouptConst1D_le_of_holdsTwoWeightHardy1D`,
  `MeasureTheory.exists_holdsTwoWeightHardy1D_iff`,
  `MeasureTheory.bestTwoWeightHardyConst1D_mem_Icc`: Muckenhoupt–Bradley characterization
  ($1 < p \le q$) and best-constant enclosure.
- `MeasureTheory.lintegral_exp_avg_log_rpow_le`, `MeasureTheory.lintegral_exp_avg_log_le`:
  one-dimensional exponential-mean Knopp / Levin–Cochran–Lee inequality ($1 \le k$ and $k = 1$).
- `MeasureTheory.exists_knopp_counterexample_of_lt_exp_one`,
  `MeasureTheory.muckenhouptConst1D_rpow`, `MeasureTheory.holdsTwoWeightHardy1D_rpow_one`,
  `MeasureTheory.not_exists_holdsTwoWeightHardy1D_const_one`: sharpness and concrete power-weight
  evaluations.
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section Helpers

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_ofReal_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) :=
  ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_inv_nat_add_one

private lemma tendsto_ofReal_inv_nat_rpow_neg {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n : ℕ ↦ (ENNReal.ofReal (((n : ℝ) + 1)⁻¹)) ^ (-θ)) atTop (𝓝 ⊤) := by
  have h2a : Tendsto (fun x : ℝ≥0∞ ↦ x ^ θ) (𝓝 0) (𝓝 0) := by
    simpa [ENNReal.zero_rpow_of_pos hθ] using (ENNReal.continuous_rpow_const (y := θ)).tendsto 0
  have h2b := (ENNReal.inv_zero ▸ tendsto_inv_iff.mpr h2a).comp tendsto_ofReal_inv_nat_add_one
  simpa only [Function.comp_def, ← ENNReal.rpow_neg] using h2b

private lemma ennreal_rpow_le_of_nonpos {θ : ℝ} (hθ0 : θ ≤ 0) {a b : ℝ≥0∞} (hab : a ≤ b) :
    b ^ θ ≤ a ^ θ := by
  have h : (b ^ (-θ))⁻¹ ≤ (a ^ (-θ))⁻¹ :=
    ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab (neg_nonneg.mpr hθ0))
  simpa only [← ENNReal.rpow_neg, neg_neg] using h

private lemma volume_Ioo_pos {x : ℝ} (hx : 0 < x) : 0 < volume (Ioo 0 x) := by
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]; exact hx

private lemma lintegral_mul_rpow_ge_one_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {r : ℝ} (hr : 1 ≤ r) {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ^ r ≤
      (∫⁻ x, f x * g x ^ r ∂μ) * (∫⁻ x, f x ∂μ) ^ (r - 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr_gt
  · simp
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  have hp : 0 ≤ 1 / r := by positivity
  have hq : 0 ≤ (r - 1) / r := div_nonneg (sub_nonneg.mpr hr) hr_pos.le
  have hpq : 1 / r + (r - 1) / r = 1 := by field_simp [hr_pos.ne']; ring
  have h_holder := ENNReal.lintegral_mul_norm_pow_le (hf.mul (hg.pow_const r)) hf hp hq hpq
  have h_id : (fun x ↦ (f * fun y ↦ g y ^ r) x ^ (1 / r) * f x ^ ((r - 1) / r)) =
      fun x ↦ f x * g x := by
    ext x; simp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne',
      ENNReal.rpow_one, mul_assoc, mul_comm (g x), ← mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ hp hq, hpq, ENNReal.rpow_one]
  rw [h_id] at h_holder
  have h_rpow := ENNReal.rpow_le_rpow h_holder hr_pos.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one, div_mul_cancel₀ _ hr_pos.ne'] at h_rpow

private lemma lintegral_Ioi_rpow_of_lt_ennreal {a c : ℝ} (ha : a < -1) (hc : 0 < c) :
    ∫⁻ t in Ioi c, ENNReal.ofReal (t ^ a) = ENNReal.ofReal (-c ^ (a + 1) / (a + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt ha hc),
    integral_Ioi_rpow_of_lt ha hc]
  exact (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ Real.rpow_nonneg (hc.trans ht).le a

private lemma lintegral_Ioo_rpow_of_gt_ennreal {a c : ℝ} (ha : -1 < a) (hc : 0 < c) :
    ∫⁻ t in Ioo 0 c, ENNReal.ofReal (t ^ a) = ENNReal.ofReal (c ^ (a + 1) / (a + 1)) := by
  have hint := (intervalIntegral.integrableOn_Ioo_rpow_iff hc).mpr ha
  rw [← ofReal_integral_eq_lintegral_ofReal hint, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hc.le, integral_rpow (Or.inl ha),
    Real.zero_rpow (by linarith), sub_zero]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ Real.rpow_nonneg ht.1.le a

end Helpers

section PowerIntegralChainRule

private lemma real_integral_cont_mul_rpow_neg_le {θ R ε : ℝ} (hθ1 : θ < 1)
    (hR : 0 < R) (hε : 0 < ε) {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) :
    ∫ t in Ioo 0 R, g t * (ε + ∫ s in (0 : ℝ)..t, g s) ^ (-θ) ≤
      (1 - θ)⁻¹ * (ε + ∫ s in (0 : ℝ)..R, g s) ^ (1 - θ) := by
  let G : ℝ → ℝ := fun t ↦ ε + ∫ s in (0 : ℝ)..t, g s
  have hG_deriv : ∀ t, HasDerivAt G (g t) t := fun t ↦ by
    simpa [G] using (intervalIntegral.integral_hasStrictDerivAt_right
      (hg_cont.intervalIntegrable 0 t) (hg_cont.stronglyMeasurableAtFilter _ _)
      hg_cont.continuousAt).hasDerivAt.const_add ε
  have hG_pos : ∀ t ∈ Icc (0 : ℝ) R, ε ≤ G t := fun t ht ↦ by
    have h_int_nn : 0 ≤ ∫ s in (0 : ℝ)..t, g s :=
      intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hg_nn s
    linarith [show G t = ε + ∫ s in (0 : ℝ)..t, g s from rfl]
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  let F : ℝ → ℝ := fun t ↦ (1 - θ)⁻¹ * (G t) ^ (1 - θ)
  have hF_deriv : ∀ t ∈ Icc (0 : ℝ) R, HasDerivAt F (g t * (G t) ^ (-θ)) t := fun t ht ↦ by
    have hpow := (HasDerivAt.rpow_const (p := 1 - θ) (hG_deriv t)
      (Or.inl (hε.trans_le (hG_pos t ht)).ne')).const_mul (1 - θ)⁻¹
    convert hpow using 1
    rw [show (1 - θ) - 1 = -θ by ring]; field_simp [h1θ_pos.ne']
  have h_cont : ContinuousOn (fun t ↦ g t * (G t) ^ (-θ)) (Icc 0 R) :=
    hg_cont.continuousOn.mul (ContinuousOn.rpow_const
      (fun t _ ↦ (hG_deriv t).continuousAt.continuousWithinAt)
      fun t ht ↦ Or.inl (hε.trans_le (hG_pos t ht)).ne')
  have h_int_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hF_deriv t (by simpa [uIcc_of_le hR.le] using ht))
    (h_cont.intervalIntegrable_of_Icc hR.le)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le, h_int_eq]
  have hF0_nn : 0 ≤ F 0 := by
    dsimp [F, G]; rw [show ε + ∫ s in (0 : ℝ)..(0 : ℝ), g s = ε by simp]; positivity
  exact sub_le_self _ hF0_nn

private lemma lintegral_Ioo_mul_rpow_neg_le_of_pos {θ R ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hR : 0 < R) (hε : 0 < ε) {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    (hw_top : ∫⁻ t in Ioo 0 R, w t ≠ ⊤) :
    ∫⁻ t in Ioo 0 R, w t * (ENNReal.ofReal ε + ∫⁻ s in Ioo 0 t, w s) ^ (-θ) ≤
      ENNReal.ofReal ((1 - θ)⁻¹) * (ENNReal.ofReal ε + ∫⁻ s in Ioo 0 R, w s) ^ (1 - θ) := by
  let wR : ℝ → ℝ := fun t ↦ (w t).toReal
  have hw_ae_top : ∀ᵐ t ∂volume.restrict (Ioo 0 R), w t < ⊤ := ae_lt_top hw hw_top
  have hwR_meas : Measurable wR := hw.ennreal_toReal
  have hwR_int : IntegrableOn wR (Ioo 0 R) volume := by
    refine ⟨hwR_meas.aestronglyMeasurable, lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hw_top)⟩
    refine lintegral_mono fun t ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have h_wr : (volume.restrict (Ioo 0 R)).WeaklyRegular :=
    Measure.WeaklyRegular.restrict_of_measure_ne_top measure_Ioo_lt_top.ne
  have h_approx : ∀ n : ℕ, ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, 0 ≤ g t) ∧
      ∫ t in Ioo 0 R, |g t - wR t| ≤ ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    obtain ⟨h, hh_int, _⟩ := hwR_int.exists_boundedContinuous_integral_sub_le
      (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
    refine ⟨fun t ↦ max 0 (h t), continuous_zero.max h.continuous, fun t ↦ le_max_left 0 _, ?_⟩
    have h_le : ∀ t, |max 0 (h t) - wR t| ≤ ‖wR t - h t‖ := fun t ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm (wR t) (h t)]
      have h_abs := abs_max_sub_max_le_abs (h t) (wR t) 0
      rwa [max_comm _ 0, max_comm (wR t) 0, max_eq_right ENNReal.toReal_nonneg] at h_abs
    exact (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hwR_int.sub (h.continuous.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).norm
      (Eventually.of_forall h_le)).trans hh_int
  choose g hg_cont hg_nn hg_err using h_approx
  let wR' : ℝ → ℝ := (Ioo 0 R).indicator wR
  have hwR'_int : Integrable wR' volume :=
    (integrableOn_iff_integrable_of_support_subset fun t ht ↦ by
      by_contra h; exact ht (indicator_of_notMem h wR)).mp
      (hwR_int.congr_fun (fun t ht ↦ (indicator_of_mem ht wR).symm) measurableSet_Ioo)
  let V : ℝ → ℝ := fun t ↦ ε + ∫ s in (0 : ℝ)..t, wR' s
  have hV_cont : Continuous V := continuous_const.add
    (intervalIntegral.continuous_primitive (fun _ _ ↦ hwR'_int.intervalIntegrable) 0)
  have hV_eq : ∀ t ∈ Icc 0 R, V t = ε + ∫ s in Ioo 0 t, wR s := fun t ht ↦ by
    rw [show V t = ε + ∫ s in (0 : ℝ)..t, wR' s from rfl, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo
      (fun s hs ↦ indicator_of_mem (Ioo_subset_Ioo_right ht.2 hs) wR)
  let G : ℕ → ℝ → ℝ := fun n t ↦ ε + ∫ s in (0 : ℝ)..t, g n s
  have hG_cont : ∀ n, Continuous (G n) := fun n ↦ continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b ↦ (hg_cont n).intervalIntegrable a b) 0)
  have hg_R : ∀ n, IntegrableOn (g n) (Ioo 0 R) volume := fun n ↦
    ((hg_cont n).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have h_G_tendsto_Icc : ∀ t ∈ Icc 0 R, Tendsto (fun n ↦ G n t) atTop (𝓝 (V t)) := fun t ht ↦ by
    rw [hV_eq t ht]
    refine tendsto_const_nhds.add (tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_inv_nat_add_one))
    rw [Real.norm_eq_abs, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      ← integral_sub ((hg_R n).mono_set (Ioo_subset_Ioo_right ht.2))
        (hwR_int.mono_set (Ioo_subset_Ioo_right ht.2))]
    exact abs_integral_le_integral_abs.trans ((setIntegral_mono_set
      ((hg_R n).sub hwR_int).abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Ioo_subset_Ioo_right ht.2).eventuallySubset).trans (hg_err n))
  have hV_ge : ∀ t ∈ Icc 0 R, ε ≤ V t := fun t ht ↦ by
    rw [hV_eq t ht]
    linarith [setIntegral_nonneg (s := Ioo 0 t) measurableSet_Ioo (μ := volume) (f := wR)
      fun _ _ ↦ ENNReal.toReal_nonneg]
  have hG_ge : ∀ n, ∀ t ∈ Ioo 0 R, ε ≤ G n t := fun n t ht ↦ by
    have h_nn : 0 ≤ ∫ s in (0 : ℝ)..t, g n s :=
      intervalIntegral.integral_nonneg ht.1.le fun s _ ↦ hg_nn n s
    dsimp [G]; linarith
  have h_rpow_le_eps : ∀ {y : ℝ}, ε ≤ y → ‖y ^ (-θ)‖ ≤ ε ^ (-θ) := fun {y} hy ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hε.trans_le hy).le _)]
    exact Real.rpow_le_rpow_of_nonpos hε hy (by linarith)
  have h_mul_int : ∀ {f ψ : ℝ → ℝ}, IntegrableOn f (Ioo 0 R) volume →
      Measurable ψ → (∀ᵐ t ∂volume.restrict (Ioo 0 R), ‖ψ t‖ ≤ ε ^ (-θ)) →
      IntegrableOn (fun t ↦ f t * ψ t) (Ioo 0 R) volume := fun hf_int hψ_meas hψ_bdd ↦
    (hf_int.norm.const_mul (ε ^ (-θ))).mono'
      (hf_int.aestronglyMeasurable.mul hψ_meas.aestronglyMeasurable)
      (hψ_bdd.mono fun _ ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm (ε ^ (-θ))]
        exact mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  have h_bdd_G : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo 0 R), ‖(G n t) ^ (-θ)‖ ≤ ε ^ (-θ) := fun n ↦
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ h_rpow_le_eps (hG_ge n _ ht)
  have h_bdd_V : ∀ᵐ t ∂volume.restrict (Ioo 0 R), ‖(V t) ^ (-θ)‖ ≤ ε ^ (-θ) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ h_rpow_le_eps (hV_ge _ ⟨ht.1.le, ht.2.le⟩)
  have h_diff1 : Tendsto (fun n ↦ ∫ t in Ioo 0 R, (g n t - wR t) * (G n t) ^ (-θ))
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    refine squeeze_zero (g := fun n : ℕ ↦ ε ^ (-θ) * ((n : ℝ) + 1)⁻¹)
      (fun _ ↦ abs_nonneg _) (fun n ↦ abs_integral_le_integral_abs.trans ?_)
      (by simpa using (tendsto_const_nhds (x := ε ^ (-θ))).mul tendsto_inv_nat_add_one)
    calc ∫ t in Ioo 0 R, |(g n t - wR t) * (G n t) ^ (-θ)|
        ≤ ∫ t in Ioo 0 R, ε ^ (-θ) * |g n t - wR t| :=
          setIntegral_mono_on (h_mul_int ((hg_R n).sub hwR_int)
            ((hG_cont n).measurable.pow_const (-θ)) (h_bdd_G n)).abs
            (((hg_R n).sub hwR_int).abs.const_mul _) measurableSet_Ioo fun t ht ↦ by
              rw [abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right
                (by simpa [Real.norm_eq_abs] using h_rpow_le_eps (hG_ge n t ht)) (abs_nonneg _)
      _ = ε ^ (-θ) * ∫ t in Ioo 0 R, |g n t - wR t| := integral_const_mul _ _
      _ ≤ ε ^ (-θ) * ((n : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left (hg_err n) (Real.rpow_nonneg hε.le _)
  have h_diff2 : Tendsto (fun n ↦ ∫ t in Ioo 0 R, wR t * ((G n t) ^ (-θ) - (V t) ^ (-θ)))
      atTop (𝓝 0) := by
    have h_dom := tendsto_integral_of_dominated_convergence
      (F := fun n t ↦ wR t * ((G n t) ^ (-θ) - (V t) ^ (-θ)))
      (f := fun _ ↦ (0 : ℝ)) (bound := fun t ↦ 2 * ε ^ (-θ) * wR t)
      (fun n ↦ hwR_meas.aestronglyMeasurable.mul
        (((hG_cont n).measurable.pow_const (-θ)).sub
          (hV_cont.measurable.pow_const (-θ))).aestronglyMeasurable)
      (hwR_int.const_mul (2 * ε ^ (-θ)))
      (fun n ↦ (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm (wR t)]
        refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
        have h1 := h_rpow_le_eps (hG_ge n t ht)
        have h2 := h_rpow_le_eps (hV_ge t ⟨ht.1.le, ht.2.le⟩)
        rw [Real.norm_eq_abs] at h1 h2
        linarith [abs_sub ((G n t) ^ (-θ)) ((V t) ^ (-θ))])
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
        have h_pt : Tendsto (fun n ↦ (G n t) ^ (-θ)) atTop (𝓝 ((V t) ^ (-θ))) :=
          ((Real.continuousAt_rpow_const _ _
            (Or.inl (hε.trans_le (hV_ge t ⟨ht.1.le, ht.2.le⟩)).ne')).tendsto).comp
            (h_G_tendsto_Icc t ⟨ht.1.le, ht.2.le⟩)
        have h_sub : Tendsto (fun n ↦ (G n t) ^ (-θ) - (V t) ^ (-θ)) atTop (𝓝 0) := by
          simpa using h_pt.sub (tendsto_const_nhds (x := (V t) ^ (-θ)))
        simpa using (tendsto_const_nhds (x := wR t)).mul h_sub)
    simpa using h_dom
  have h_int_V_lim : Tendsto (fun n ↦ ∫ t in Ioo 0 R, g n t * (G n t) ^ (-θ)) atTop
      (𝓝 (∫ t in Ioo 0 R, wR t * (V t) ^ (-θ))) := by
    have h_sum := h_diff1.add h_diff2; rw [zero_add] at h_sum
    have h_eq : ∀ n,
        (∫ t in Ioo 0 R, (g n t - wR t) * (G n t) ^ (-θ)) +
        (∫ t in Ioo 0 R, wR t * ((G n t) ^ (-θ) - (V t) ^ (-θ))) =
        (∫ t in Ioo 0 R, g n t * (G n t) ^ (-θ)) - ∫ t in Ioo 0 R, wR t * (V t) ^ (-θ) := fun n ↦ by
      have h1 := h_mul_int (hg_R n) ((hG_cont n).measurable.pow_const (-θ)) (h_bdd_G n)
      have h2 := h_mul_int hwR_int ((hG_cont n).measurable.pow_const (-θ)) (h_bdd_G n)
      have h3 := h_mul_int hwR_int (hV_cont.measurable.pow_const (-θ)) h_bdd_V
      simp only [sub_mul, mul_sub]; rw [integral_sub h1 h2, integral_sub h2 h3]; ring
    simp_rw [h_eq] at h_sum
    exact tendsto_sub_nhds_zero_iff.mp h_sum
  have h_rhs_lim : Tendsto (fun n ↦ (1 - θ)⁻¹ * (G n R) ^ (1 - θ)) atTop
      (𝓝 ((1 - θ)⁻¹ * (V R) ^ (1 - θ))) :=
    tendsto_const_nhds.mul (((Real.continuousAt_rpow_const _ _
      (Or.inl (hε.trans_le (hV_ge R ⟨hR.le, le_rfl⟩)).ne')).tendsto).comp
      (h_G_tendsto_Icc R ⟨hR.le, le_rfl⟩))
  have h_real_le : ∫ t in Ioo 0 R, wR t * (V t) ^ (-θ) ≤ (1 - θ)⁻¹ * (V R) ^ (1 - θ) :=
    le_of_tendsto_of_tendsto h_int_V_lim h_rhs_lim (Eventually.of_forall fun n ↦
      real_integral_cont_mul_rpow_neg_le hθ1 hR hε (hg_cont n) (hg_nn n))
  have h_ennreal_V : ∀ t ∈ Icc 0 R,
      ENNReal.ofReal (V t) = ENNReal.ofReal ε + ∫⁻ s in Ioo 0 t, w s := fun t ht ↦ by
    rw [hV_eq t ht, ENNReal.ofReal_add hε.le
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ ENNReal.toReal_nonneg),
      ofReal_integral_eq_lintegral_ofReal (hwR_int.mono_set (Ioo_subset_Ioo_right ht.2))
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    congr 1
    exact lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right ht.2) hw_ae_top).mono fun _ hs ↦ ENNReal.ofReal_toReal hs.ne)
  calc ∫⁻ t in Ioo 0 R, w t * (ENNReal.ofReal ε + ∫⁻ s in Ioo 0 t, w s) ^ (-θ)
      = ∫⁻ t in Ioo 0 R, ENNReal.ofReal (wR t * (V t) ^ (-θ)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hw_ae_top, ae_restrict_mem measurableSet_Ioo] with t ht_top ht_mem
        rw [← h_ennreal_V t ⟨ht_mem.1.le, ht_mem.2.le⟩,
          ENNReal.ofReal_rpow_of_pos (hε.trans_le (hV_ge t ⟨ht_mem.1.le, ht_mem.2.le⟩)),
          ← ENNReal.ofReal_toReal ht_top.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    _ = ENNReal.ofReal (∫ t in Ioo 0 R, wR t * (V t) ^ (-θ)) := by
        refine (ofReal_integral_eq_lintegral_ofReal
          (h_mul_int hwR_int (hV_cont.measurable.pow_const (-θ)) h_bdd_V) ?_).symm
        exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg (hε.trans_le (hV_ge t ⟨ht.1.le, ht.2.le⟩)).le _)
    _ ≤ ENNReal.ofReal ((1 - θ)⁻¹ * (V R) ^ (1 - θ)) := ENNReal.ofReal_le_ofReal h_real_le
    _ = ENNReal.ofReal ((1 - θ)⁻¹) * (ENNReal.ofReal ε + ∫⁻ s in Ioo 0 R, w s) ^ (1 - θ) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hθ1).le),
          ← ENNReal.ofReal_rpow_of_pos (hε.trans_le (hV_ge R ⟨hR.le, le_rfl⟩)),
          h_ennreal_V R ⟨hR.le, le_rfl⟩]

/-- **1D monotone power-integral chain-rule inequality on $(0, R)$**: for $0 < \theta < 1$,
$0 < R$, and measurable $w : \mathbb{R} \to [0, \infty]$ with $\int_0^R w(t)\,dt < \infty$,
$$\int_0^R w(t)\Bigl(\int_0^t w(s)\,ds\Bigr)^{-\theta}\,dt \le
  (1 - \theta)^{-1}\Bigl(\int_0^R w(s)\,ds\Bigr)^{1 - \theta}.$$ -/
theorem lintegral_Ioo_mul_rpow_neg_le {θ R : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hR : 0 < R)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) (hw_top : ∫⁻ t in Ioo 0 R, w t ≠ ⊤) :
    ∫⁻ t in Ioo 0 R, w t * (∫⁻ s in Ioo 0 t, w s) ^ (-θ) ≤
      ENNReal.ofReal ((1 - θ)⁻¹) * (∫⁻ s in Ioo 0 R, w s) ^ (1 - θ) := by
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_anti : Antitone ε := fun i j hij ↦
    inv_anti₀ (by positivity) (add_le_add (Nat.cast_le.mpr hij) le_rfl)
  let f : ℕ → ℝ → ℝ≥0∞ :=
    fun k t ↦ w t * (ENNReal.ofReal (ε k) + ∫⁻ s in Ioo 0 t, w s) ^ (-θ)
  have h_meas_V : Measurable fun t ↦ ∫⁻ s in Ioo 0 t, w s :=
    Monotone.measurable fun _ _ hab ↦ lintegral_mono_set (Ioo_subset_Ioo_right hab)
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦
    hw.mul ((measurable_const.add h_meas_V).pow_const (-θ))
  have hf_mono : Monotone f := fun i j hij t ↦ mul_le_mul' le_rfl
    (ennreal_rpow_le_of_nonpos (neg_nonpos.mpr hθ0.le)
      (add_le_add (ENNReal.ofReal_le_ofReal (hε_anti hij)) le_rfl))
  have h_sup_eq : ∀ t ∈ Ioo 0 R, ⨆ k, f k t = w t * (∫⁻ s in Ioo 0 t, w s) ^ (-θ) := by
    intro t ht
    by_cases hwt : w t = 0
    · simp [f, hwt]
    let V : ℝ≥0∞ := ∫⁻ s in Ioo 0 t, w s
    have hV_top : V ≠ ⊤ :=
      ne_top_of_le_ne_top hw_top (lintegral_mono_set (Ioo_subset_Ioo_right ht.2.le))
    by_cases hV0 : V = 0
    · have h_f_eq : ∀ k, f k t = w t * (ENNReal.ofReal (ε k)) ^ (-θ) := fun k ↦ by
        simp [f, V, hV0]
      have h_top : ⨆ k, f k t = ⊤ := by
        refine iSup_eq_top.mpr fun b hb ↦ ?_
        by_cases hwt_top : w t = ⊤
        · refine ⟨0, lt_of_lt_of_le hb ?_⟩
          have h_pos_pow : 0 < (ENNReal.ofReal (ε 0)) ^ (-θ) := by
            rw [ENNReal.ofReal_rpow_of_pos (hε_pos 0)]
            exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hε_pos 0) _)
          rw [h_f_eq 0, hwt_top, ENNReal.top_mul h_pos_pow.ne']
        · have hmul_lim : Tendsto (fun k ↦ f k t) atTop (𝓝 ⊤) := by
            simp_rw [h_f_eq]; rw [← ENNReal.mul_top hwt]
            exact ENNReal.Tendsto.const_mul (tendsto_ofReal_inv_nat_rpow_neg hθ0) (Or.inr hwt_top)
          exact (hmul_lim.eventually (Ioi_mem_nhds hb)).exists
      rw [h_top]; simp [V, hV0, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hθ0), ENNReal.mul_top hwt]
    · have h_tend : Tendsto (fun k ↦ f k t) atTop (𝓝 (w t * V ^ (-θ))) := by
        have h1 : Tendsto (fun k ↦ ENNReal.ofReal (ε k) + V) atTop (𝓝 V) := by
          simpa using tendsto_ofReal_inv_nat_add_one.add tendsto_const_nhds
        have h2 : Tendsto (fun x : ℝ≥0∞ ↦ x ^ (-θ)) (𝓝 V) (𝓝 (V ^ (-θ))) := by
          simp_rw [ENNReal.rpow_neg]
          exact tendsto_inv_iff.mpr (ENNReal.continuous_rpow_const.tendsto V)
        exact ENNReal.Tendsto.const_mul (h2.comp h1)
          (Or.inl (by simp [ENNReal.rpow_eq_zero_iff, hV0, hV_top]))
      exact tendsto_nhds_unique (tendsto_atTop_iSup fun i j hij ↦ hf_mono hij t) h_tend
  have h_lhs : ∫⁻ t in Ioo 0 R, w t * (∫⁻ s in Ioo 0 t, w s) ^ (-θ) =
      ⨆ k, ∫⁻ t in Ioo 0 R, f k t := by
    rw [← lintegral_iSup hf_meas hf_mono]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ (h_sup_eq t ht).symm
  have h_rhs_tend : Tendsto (fun k ↦ ENNReal.ofReal ((1 - θ)⁻¹) *
      (ENNReal.ofReal (ε k) + ∫⁻ s in Ioo 0 R, w s) ^ (1 - θ)) atTop
      (𝓝 (ENNReal.ofReal ((1 - θ)⁻¹) * (∫⁻ s in Ioo 0 R, w s) ^ (1 - θ))) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
    exact (ENNReal.continuous_rpow_const.tendsto _).comp
      (by simpa using tendsto_ofReal_inv_nat_add_one.add tendsto_const_nhds)
  rw [h_lhs]
  refine iSup_le fun k ↦ le_of_tendsto_of_tendsto tendsto_const_nhds h_rhs_tend ?_
  filter_upwards [eventually_ge_atTop k] with m hkm
  exact (lintegral_mono fun t ↦ hf_mono hkm t).trans
    (lintegral_Ioo_mul_rpow_neg_le_of_pos hθ0 hθ1 hR (hε_pos m) hw hw_top)

/-- **1D monotone power-integral chain-rule inequality on $(R, \infty)$**: for $0 < \theta < 1$,
$0 < R$, and measurable $u : \mathbb{R} \to [0, \infty]$ with $\int_R^\infty u(s)\,ds < \infty$,
$$\int_R^\infty u(t)\Bigl(\int_t^\infty u(s)\,ds\Bigr)^{-\theta}\,dt \le
  (1 - \theta)^{-1}\Bigl(\int_R^\infty u(s)\,ds\Bigr)^{1 - \theta}.$$ -/
theorem lintegral_Ioi_mul_rpow_neg_le {θ R : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hR : 0 < R)
    {u : ℝ → ℝ≥0∞} (hu : Measurable u) (hu_top : ∫⁻ s in Ioi R, u s ≠ ⊤) :
    ∫⁻ t in Ioi R, u t * (∫⁻ s in Ioi t, u s) ^ (-θ) ≤
      ENNReal.ofReal ((1 - θ)⁻¹) * (∫⁻ s in Ioi R, u s) ^ (1 - θ) := by
  let φ : ℝ → ℝ := fun x ↦ x⁻¹
  let w : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (|-(x ^ 2)⁻¹|) * u (φ x)
  have hw_meas : Measurable w :=
    (ENNReal.continuous_ofReal.measurable.comp
      (continuous_abs.measurable.comp ((continuous_id.pow 2).measurable.inv.neg))).mul
      (hu.comp measurable_inv)
  have h_inv_img : ∀ r > 0, φ '' Ioo 0 r⁻¹ = Ioi r := fun r hr ↦ by
    ext y; simp only [mem_image, mem_Ioo, mem_Ioi, φ]
    exact ⟨fun ⟨_, ⟨hx0, hxr⟩, hx⟩ ↦ hx ▸ lt_inv_of_lt_inv₀ hx0 hxr,
      fun hy ↦ ⟨y⁻¹, ⟨inv_pos.mpr (hr.trans hy), (inv_lt_inv₀ (hr.trans hy) hr).mpr hy⟩,
        inv_inv y⟩⟩
  have h_inv_deriv : ∀ r > 0, ∀ x ∈ Ioo 0 r⁻¹, HasDerivWithinAt φ (-(x ^ 2)⁻¹) (Ioo 0 r⁻¹) x :=
    fun _ _ _ hx ↦ (hasDerivAt_inv hx.1.ne').hasDerivWithinAt
  have h_tail_eq : ∀ r > 0, ∫⁻ s in Ioi r, u s = ∫⁻ x in Ioo 0 r⁻¹, w x := fun r hr ↦
    (h_inv_img r hr) ▸ lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (h_inv_deriv r hr) (fun _ _ _ _ h ↦ inv_inj.mp h) u
  have h_main_eq : ∫⁻ t in Ioi R, u t * (∫⁻ s in Ioi t, u s) ^ (-θ) =
      ∫⁻ x in Ioo 0 R⁻¹, w x * (∫⁻ y in Ioo 0 x, w y) ^ (-θ) := by
    rw [← h_inv_img R hR, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (h_inv_deriv R hR) (fun _ _ _ _ h ↦ inv_inj.mp h) _]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    dsimp only [w]
    rw [mul_assoc, h_tail_eq (φ x) (inv_pos.mpr hx.1), show (φ x)⁻¹ = x from inv_inv x]
  rw [h_main_eq, h_tail_eq R hR]
  exact lintegral_Ioo_mul_rpow_neg_le hθ0 hθ1 (inv_pos.mpr hR) hw_meas
    (by rw [← h_tail_eq R hR]; exact hu_top)

end PowerIntegralChainRule

section TwoWeightHardy1D

/-- One-dimensional two-weight Muckenhoupt–Bradley constant on $(0, \infty)$ for exponents $p, q$:
$$A_{p, q}(u, v) := \sup_{r > 0} \Bigl(\int_r^\infty u(s)\,ds\Bigr)^{1/q}
  \Bigl(\int_0^r v(t)^{1/(1-p)}\,dt\Bigr)^{(p-1)/p}.$$ -/
noncomputable def muckenhouptConst1D (u v : ℝ → ℝ≥0∞) (p q : ℝ) : ℝ≥0∞ :=
  ⨆ r ∈ Ioi (0 : ℝ),
    (∫⁻ s in Ioi r, u s) ^ (1 / q) * (∫⁻ t in Ioo 0 r, v t ^ (1 / (1 - p))) ^ ((p - 1) / p)

/-- Definitional unfolding of `MeasureTheory.muckenhouptConst1D`. -/
theorem muckenhouptConst1D_def : muckenhouptConst1D = fun u v p q ↦
    ⨆ r ∈ Ioi (0 : ℝ),
      (∫⁻ s in Ioi r, u s) ^ (1 / q) * (∫⁻ t in Ioo 0 r, v t ^ (1 / (1 - p))) ^ ((p - 1) / p) :=
  rfl

@[simp]
theorem muckenhouptConst1D_apply (u v : ℝ → ℝ≥0∞) (p q : ℝ) :
    muckenhouptConst1D u v p q = ⨆ r ∈ Ioi (0 : ℝ),
      (∫⁻ s in Ioi r, u s) ^ (1 / q) * (∫⁻ t in Ioo 0 r, v t ^ (1 / (1 - p))) ^ ((p - 1) / p) :=
  rfl

/-- The two-weight 1D Hardy inequality with constant $C \ge 0$ holds for weights $u, v$ and
exponents $p, q$: for every measurable $f : \mathbb{R} \to [0, \infty]$,
$$\Bigl(\int_0^\infty \Bigl(\int_0^x f(t)\,dt\Bigr)^q u(x)\,dx\Bigr)^{1/q} \le
  C \Bigl(\int_0^\infty f(x)^p v(x)\,dx\Bigr)^{1/p}.$$ -/
def HoldsTwoWeightHardy1D (u v : ℝ → ℝ≥0∞) (p q C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ ⦃f : ℝ → ℝ≥0∞⦄, Measurable f →
    (∫⁻ x in Ioi (0 : ℝ), (∫⁻ t in Ioo 0 x, f t) ^ q * u x) ^ (1 / q) ≤
      ENNReal.ofReal C * (∫⁻ x in Ioi (0 : ℝ), f x ^ p * v x) ^ (1 / p)

@[simp, grind =]
theorem holdsTwoWeightHardy1D_iff {u v : ℝ → ℝ≥0∞} {p q C : ℝ} :
    HoldsTwoWeightHardy1D u v p q C ↔ 0 ≤ C ∧ ∀ ⦃f : ℝ → ℝ≥0∞⦄, Measurable f →
      (∫⁻ x in Ioi (0 : ℝ), (∫⁻ t in Ioo 0 x, f t) ^ q * u x) ^ (1 / q) ≤
        ENNReal.ofReal C * (∫⁻ x in Ioi (0 : ℝ), f x ^ p * v x) ^ (1 / p) :=
  Iff.rfl

/-- Any admissible constant in `HoldsTwoWeightHardy1D` is nonnegative. -/
theorem HoldsTwoWeightHardy1D.nonneg {u v : ℝ → ℝ≥0∞} {p q C : ℝ}
    (h : HoldsTwoWeightHardy1D u v p q C) : 0 ≤ C :=
  h.1

/-- Monotonicity of `HoldsTwoWeightHardy1D` in the constant $C$. -/
theorem HoldsTwoWeightHardy1D.mono {u v : ℝ → ℝ≥0∞} {p q C₁ C₂ : ℝ}
    (h : HoldsTwoWeightHardy1D u v p q C₁) (hC : C₁ ≤ C₂) :
    HoldsTwoWeightHardy1D u v p q C₂ :=
  ⟨h.1.trans hC, fun _ hf ↦ (h.2 hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl)⟩

/-- The optimal (smallest) constant $C \ge 0$ for the 1D two-weight Hardy inequality. -/
noncomputable def bestTwoWeightHardyConst1D (u v : ℝ → ℝ≥0∞) (p q : ℝ) : ℝ :=
  sInf {C : ℝ | HoldsTwoWeightHardy1D u v p q C}

/-- Definitional unfolding of `MeasureTheory.bestTwoWeightHardyConst1D`. -/
theorem bestTwoWeightHardyConst1D_def : bestTwoWeightHardyConst1D = fun u v p q ↦
    sInf {C : ℝ | HoldsTwoWeightHardy1D u v p q C} :=
  rfl

private lemma lintegral_Ioo_v_rpow_pos {v : ℝ → ℝ≥0∞} (hv : Measurable v)
    (hv_pos : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 < v t ∧ v t ≠ ⊤)
    {p x : ℝ} (hx : 0 < x) :
    0 < ∫⁻ t in Ioo 0 x, v t ^ (1 / (1 - p)) := by
  by_contra h_not
  have h0 : ∫⁻ t in Ioo 0 x, v t ^ (1 / (1 - p)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h_not)
  have h_false : ∀ᵐ t ∂volume.restrict (Ioo 0 x), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hv_pos,
      (lintegral_eq_zero_iff (hv.pow_const _)).mp h0] with t ht hpow
    exact (ENNReal.rpow_pos ht.1 ht.2).ne' hpow
  have h_vol0 : volume (Ioo 0 x) = 0 := by
    rw [← Measure.restrict_apply_univ (s := Ioo 0 x)]
    exact measure_mono_null (fun _ _ ↦ by simp) (ae_iff.mp h_false)
  exact (volume_Ioo_pos hx).ne' h_vol0

private lemma ae_zero_on_Ioi_of_all_pos {u : ℝ → ℝ≥0∞} (hu : Measurable u)
    (hU0 : ∀ r > 0, ∫⁻ s in Ioi r, u s = 0) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), u s = 0 := by
  have h_union : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioi (((n : ℝ) + 1)⁻¹) := by
    ext s; simp only [mem_Ioi, mem_iUnion]
    exact ⟨fun hs ↦ (exists_nat_one_div_lt hs).imp fun n hn ↦ by simpa [one_div] using hn,
      fun ⟨n, hn⟩ ↦ lt_trans (by positivity) hn⟩
  rw [h_union, ae_restrict_iUnion_iff]
  exact fun n ↦ (lintegral_eq_zero_iff hu).mp (hU0 (((n : ℝ) + 1)⁻¹) (by positivity))

private lemma lintegral_tail_zero_set_eq_zero {u f : ℝ → ℝ≥0∞} {q : ℝ} (hu : Measurable u) :
    ∫⁻ x in Ioi (0 : ℝ) ∩ {x | ∫⁻ s in Ioi x, u s = 0}, (∫⁻ t in Ioo 0 x, f t) ^ q * u x = 0 := by
  let S_zero : Set ℝ := Ioi (0 : ℝ) ∩ {x | ∫⁻ s in Ioi x, u s = 0}
  by_cases hne : S_zero.Nonempty
  · let x₀ : ℝ := sInf S_zero
    have h_bdd : BddBelow S_zero := ⟨0, fun _ hy ↦ hy.1.le⟩
    choose y hy_mem hy_lt using fun n : ℕ ↦
      (csInf_lt_iff h_bdd hne).mp (lt_add_of_pos_right x₀ (by positivity : 0 < ((n : ℝ) + 1)⁻¹))
    have h_union : Ioi x₀ = ⋃ n : ℕ, Ioi (y n) := by
      ext s; simp only [mem_Ioi, mem_iUnion]
      refine ⟨fun hs ↦ ?_, fun ⟨n, hn⟩ ↦ (csInf_le h_bdd (hy_mem n)).trans_lt hn⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hs)
      rw [one_div] at hn; exact ⟨n, lt_trans (hy_lt n) (by linarith)⟩
    have h_ae_Ioi : ∀ᵐ s ∂volume.restrict (Ioi x₀), u s = 0 := by
      rw [h_union, ae_restrict_iUnion_iff]
      exact fun n ↦ (lintegral_eq_zero_iff hu).mp (hy_mem n).2
    have h_ae_Ici : ∀ᵐ s ∂volume.restrict (Ici x₀), u s = 0 := by
      have h_diff : Ici x₀ = {x₀} ∪ Ioi x₀ := by ext s; simp [le_iff_eq_or_lt, eq_comm]
      rw [h_diff, ae_restrict_union_iff]
      exact ⟨by rw [Measure.restrict_eq_zero.mpr Real.volume_singleton]; simp, h_ae_Ioi⟩
    refine lintegral_eq_zero_iff' (((Monotone.measurable fun _ _ hab ↦
      lintegral_mono_set (Ioo_subset_Ioo_right hab)).pow_const q).mul hu).aemeasurable |>.mpr ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (fun _ hy ↦ csInf_le h_bdd hy) h_ae_Ici] with x hx
    simp [hx]
  · change ∫⁻ x in S_zero, (∫⁻ t in Ioo 0 x, f t) ^ q * u x = 0
    rw [not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma holdsTwoWeightHardy1D_inner_bound {u v f : ℝ → ℝ≥0∞} {p q x : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hv : Measurable v) (hf : Measurable f)
    (hv_pos : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 < v t ∧ v t ≠ ⊤)
    (hx_pos : 0 < x)
    (hV_pos : ∀ t > 0, 0 < ∫⁻ s in Ioo 0 t, v s ^ (1 / (1 - p)))
    (hVx_top : ∫⁻ s in Ioo 0 x, v s ^ (1 / (1 - p)) < ⊤)
    (hUx_pos : 0 < ∫⁻ s in Ioi x, u s) (hUx_top : ∫⁻ s in Ioi x, u s < ⊤)
    (h_prod : (∫⁻ s in Ioi x, u s) ^ (1 / q) *
      (∫⁻ s in Ioo 0 x, v s ^ (1 / (1 - p))) ^ ((p - 1) / p) ≤ muckenhouptConst1D u v p q) :
    (∫⁻ t in Ioo 0 x, f t) ^ q ≤
      ENNReal.ofReal (((p / (p - 1)) ^ ((p - 1) / p)) ^ q) *
        (muckenhouptConst1D u v p q) ^ (q * (p - 1) / p) *
        (∫⁻ t in Ioi (0 : ℝ), f t ^ p * v t) ^ (q / p - 1) *
        (∫⁻ t in Ioo 0 x, (f t ^ p * v t) *
          (∫⁻ s in Ioo 0 t, v s ^ (1 / (1 - p))) ^ (q * (p - 1) / p ^ 2)) *
        (∫⁻ s in Ioi x, u s) ^ (-((p - 1) / p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := hp_pos.trans_le hpq
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  let W : ℝ → ℝ≥0∞ := fun t ↦ v t ^ (1 / (1 - p))
  let V : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ s in Ioo 0 t, W s
  let U : ℝ≥0∞ := ∫⁻ s in Ioi x, u s
  let F : ℝ → ℝ≥0∞ := fun t ↦ f t ^ p * v t
  let I : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ), F t
  let A : ℝ≥0∞ := muckenhouptConst1D u v p q
  have hW_meas : Measurable W := hv.pow_const _
  have hV_meas : Measurable V :=
    Monotone.measurable (fun _ _ hab ↦ lintegral_mono_set (Ioo_subset_Ioo_right hab))
  let a : ℝ → ℝ≥0∞ := fun t ↦ f t * v t ^ (1 / p) * V t ^ ((p - 1) / p ^ 2)
  let b : ℝ → ℝ≥0∞ := fun t ↦ W t ^ ((p - 1) / p) * V t ^ (-((p - 1) / p ^ 2))
  have h_ae_ab : ∀ᵐ t ∂volume.restrict (Ioo 0 x), f t = a t * b t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hv_pos,
      ae_restrict_mem measurableSet_Ioo] with t ht_v ht_mem
    have hVt_pos : 0 < V t := hV_pos t ht_mem.1
    have hVt_top : V t ≠ ⊤ :=
      (lt_of_le_of_lt (lintegral_mono_set (Ioo_subset_Ioo_right ht_mem.2.le)) hVx_top).ne
    have hv_cancel : v t ^ (1 / p) * W t ^ ((p - 1) / p) = 1 := by
      dsimp [W]
      rw [← ENNReal.rpow_mul, show 1 / (1 - p) * ((p - 1) / p) = -(1 / p) by
        rw [show 1 - p = -(p - 1) by ring]; field_simp [hp_pos.ne', hp1_pos.ne'],
        ← ENNReal.rpow_add _ _ ht_v.1.ne' ht_v.2, add_neg_cancel, ENNReal.rpow_zero]
    have hV_cancel : V t ^ ((p - 1) / p ^ 2) * V t ^ (-((p - 1) / p ^ 2)) = 1 := by
      rw [← ENNReal.rpow_add _ _ hVt_pos.ne' hVt_top, add_neg_cancel, ENNReal.rpow_zero]
    calc f t = f t * (v t ^ (1 / p) * W t ^ ((p - 1) / p)) *
          (V t ^ ((p - 1) / p ^ 2) * V t ^ (-((p - 1) / p ^ 2))) := by
          rw [hv_cancel, hV_cancel, mul_one, mul_one]
      _ = a t * b t := by dsimp [a, b]; ring
  have hp_conj : p.HolderConjugate (p / (p - 1)) :=
    Real.holderConjugate_iff.mpr ⟨hp, by field_simp [hp_pos.ne', hp1_pos.ne']; ring⟩
  have ha_meas : Measurable a :=
    (hf.mul (hv.pow_const (1 / p))).mul (hV_meas.pow_const ((p - 1) / p ^ 2))
  have hb_meas : Measurable b :=
    (hW_meas.pow_const ((p - 1) / p)).mul (hV_meas.pow_const (-((p - 1) / p ^ 2)))
  have h_holder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo 0 x)) hp_conj
    ha_meas.aemeasurable hb_meas.aemeasurable
  have h_int_eq : ∫⁻ t in Ioo 0 x, f t = ∫⁻ t in Ioo 0 x, (a * b) t := lintegral_congr_ae h_ae_ab
  rw [← h_int_eq] at h_holder
  have ha_pow : ∀ t, a t ^ p = F t * V t ^ ((p - 1) / p) := fun t ↦ by
    dsimp [a, F]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      show (p - 1) / p ^ 2 * p = (p - 1) / p by field_simp [hp_pos.ne']]
  have hb_pow : ∀ t, b t ^ (p / (p - 1)) = W t * V t ^ (-(1 / p)) := fun t ↦ by
    change (W t ^ ((p - 1) / p) * V t ^ (-((p - 1) / p ^ 2))) ^ (p / (p - 1)) =
      W t * V t ^ (-(1 / p))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hp_pos.le hp1_pos.le),
      ← ENNReal.rpow_mul (W t), ← ENNReal.rpow_mul (V t),
      show (p - 1) / p * (p / (p - 1)) = 1 by field_simp [hp_pos.ne', hp1_pos.ne'],
      ENNReal.rpow_one,
      show -((p - 1) / p ^ 2) * (p / (p - 1)) = -(1 / p) by field_simp [hp_pos.ne', hp1_pos.ne']]
  simp_rw [ha_pow, hb_pow] at h_holder
  have h_chain_W := lintegral_Ioo_mul_rpow_neg_le (θ := 1 / p) (by positivity)
    ((div_lt_one hp_pos).mpr hp) hx_pos hW_meas hVx_top.ne
  rw [show (1 - 1 / p)⁻¹ = p / (p - 1) by field_simp [hp_pos.ne', hp1_pos.ne'],
    show 1 - 1 / p = (p - 1) / p by field_simp [hp_pos.ne']] at h_chain_W
  have h_b_bound : (∫⁻ t in Ioo 0 x, W t * V t ^ (-(1 / p))) ^ (1 / (p / (p - 1))) ≤
      ENNReal.ofReal ((p / (p - 1)) ^ ((p - 1) / p)) * V x ^ (((p - 1) / p) ^ 2) := by
    rw [show 1 / (p / (p - 1)) = (p - 1) / p by field_simp [hp_pos.ne', hp1_pos.ne']]
    calc (∫⁻ t in Ioo 0 x, W t * V t ^ (-(1 / p))) ^ ((p - 1) / p)
        ≤ (ENNReal.ofReal (p / (p - 1)) * V x ^ ((p - 1) / p)) ^ ((p - 1) / p) :=
          ENNReal.rpow_le_rpow h_chain_W (by positivity)
      _ = ENNReal.ofReal ((p / (p - 1)) ^ ((p - 1) / p)) * V x ^ (((p - 1) / p) ^ 2) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            ← ENNReal.ofReal_rpow_of_pos (div_pos hp_pos hp1_pos), sq]
  have h_rpow_q := ENNReal.rpow_le_rpow (h_holder.trans (mul_le_mul' le_rfl h_b_bound)) hq_pos.le
  have hr_ge : 1 ≤ q / p := (one_le_div hp_pos).mpr hpq
  have h_ge_one := lintegral_mul_rpow_ge_one_le (volume.restrict (Ioo 0 x)) hr_ge
    (f := F) (g := fun t ↦ V t ^ ((p - 1) / p))
    ((hf.pow_const p).mul hv).aemeasurable (hV_meas.pow_const _).aemeasurable
  have h_pow_V : (fun t ↦ F t * (V t ^ ((p - 1) / p)) ^ (q / p)) =
      fun t ↦ F t * V t ^ (q * (p - 1) / p ^ 2) := by
    ext t; rw [← ENNReal.rpow_mul, show (p - 1) / p * (q / p) = q * (p - 1) / p ^ 2 by ring]
  rw [h_pow_V] at h_ge_one
  have h_ge_one' : (∫⁻ t in Ioo 0 x, F t * V t ^ ((p - 1) / p)) ^ (q / p) ≤
      (∫⁻ t in Ioo 0 x, F t * V t ^ (q * (p - 1) / p ^ 2)) * I ^ (q / p - 1) :=
    h_ge_one.trans (mul_le_mul' le_rfl
      (ENNReal.rpow_le_rpow (lintegral_mono_set Ioo_subset_Ioi_self) (sub_nonneg.mpr hr_ge)))
  have h_Vx_bound : V x ^ ((p - 1) / p) ≤ A * U ^ (-(1 / q)) := by
    have h_mul := mul_le_mul' le_rfl h_prod (a := U ^ (-(1 / q)))
    rwa [← mul_assoc, ← ENNReal.rpow_add _ _ hUx_pos.ne' hUx_top.ne,
      neg_add_cancel, ENNReal.rpow_zero, one_mul, mul_comm (U ^ (-(1 / q)))] at h_mul
  have h_Vx_q : V x ^ (q * ((p - 1) / p) ^ 2) ≤
      A ^ (q * (p - 1) / p) * U ^ (-((p - 1) / p)) := by
    rw [show q * ((p - 1) / p) ^ 2 = (p - 1) / p * (q * (p - 1) / p) by ring, ENNReal.rpow_mul]
    calc (V x ^ ((p - 1) / p)) ^ (q * (p - 1) / p)
        ≤ (A * U ^ (-(1 / q))) ^ (q * (p - 1) / p) :=
          ENNReal.rpow_le_rpow h_Vx_bound (by positivity)
      _ = A ^ (q * (p - 1) / p) * U ^ (-((p - 1) / p)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            show -(1 / q) * (q * (p - 1) / p) = -((p - 1) / p) by field_simp [hq_pos.ne']]
  calc (∫⁻ t in Ioo 0 x, f t) ^ q
      ≤ ((∫⁻ t in Ioo 0 x, F t * V t ^ ((p - 1) / p)) ^ (1 / p) *
          (ENNReal.ofReal ((p / (p - 1)) ^ ((p - 1) / p)) * V x ^ (((p - 1) / p) ^ 2))) ^ q :=
        h_rpow_q
    _ = (∫⁻ t in Ioo 0 x, F t * V t ^ ((p - 1) / p)) ^ (q / p) *
          ENNReal.ofReal (((p / (p - 1)) ^ ((p - 1) / p)) ^ q) *
          V x ^ (q * ((p - 1) / p) ^ 2) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
          ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show 1 / p * q = q / p by ring, mul_comm (((p - 1) / p) ^ 2) q,
          ← ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (div_pos hp_pos hp1_pos) _),
          mul_assoc]
    _ ≤ ((∫⁻ t in Ioo 0 x, F t * V t ^ (q * (p - 1) / p ^ 2)) * I ^ (q / p - 1)) *
          ENNReal.ofReal (((p / (p - 1)) ^ ((p - 1) / p)) ^ q) *
          (A ^ (q * (p - 1) / p) * U ^ (-((p - 1) / p))) :=
        mul_le_mul (mul_le_mul' h_ge_one' le_rfl) h_Vx_q bot_le bot_le
    _ = ENNReal.ofReal (((p / (p - 1)) ^ ((p - 1) / p)) ^ q) *
          A ^ (q * (p - 1) / p) * I ^ (q / p - 1) *
          (∫⁻ t in Ioo 0 x, F t * V t ^ (q * (p - 1) / p ^ 2)) * U ^ (-((p - 1) / p)) := by ring

/-- **Sufficiency of the 1D Muckenhoupt–Bradley condition ($1 < p \le q$)**: if
$0 < v < \infty$ a.e. on $(0, \infty)$ and `muckenhouptConst1D u v p q < ⊤`, then the two-weight
Hardy inequality holds with constant
`A.toReal * (p / (p - 1)) ^ ((p - 1) / p) * p ^ (1 / q)`. -/
theorem holdsTwoWeightHardy1D_of_lt_top {u v : ℝ → ℝ≥0∞} {p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hu : Measurable u) (hv : Measurable v)
    (hv_pos : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 < v t ∧ v t ≠ ⊤)
    (hA : muckenhouptConst1D u v p q < ⊤) :
    HoldsTwoWeightHardy1D u v p q
      ((muckenhouptConst1D u v p q).toReal * (p / (p - 1)) ^ ((p - 1) / p) * p ^ (1 / q)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := hp_pos.trans_le hpq
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  refine ⟨by positivity, fun f hf ↦ ?_⟩
  let A : ℝ≥0∞ := muckenhouptConst1D u v p q
  let W : ℝ → ℝ≥0∞ := fun t ↦ v t ^ (1 / (1 - p))
  let V : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ t in Ioo 0 x, W t
  let U : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ s in Ioi x, u s
  have hV_meas : Measurable V :=
    Monotone.measurable (fun _ _ hab ↦ lintegral_mono_set (Ioo_subset_Ioo_right hab))
  have hU_meas : Measurable U :=
    Antitone.measurable (fun _ _ hab ↦ lintegral_mono_set (Ioi_subset_Ioi hab))
  have hV_pos : ∀ x > 0, 0 < V x := fun x hx ↦ lintegral_Ioo_v_rpow_pos hv hv_pos hx
  have h_prod_le_A : ∀ r > 0, U r ^ (1 / q) * V r ^ ((p - 1) / p) ≤ A := fun r hr ↦ by
    simpa [A, U, V, W] using
      le_iSup₂ (f := fun r (_ : r ∈ Ioi (0 : ℝ)) ↦ U r ^ (1 / q) * V r ^ ((p - 1) / p)) r hr
  have hU_lt_top : ∀ r > 0, U r < ⊤ := fun r hr ↦ by
    by_contra h_not
    have h_top : U r ^ (1 / q) * V r ^ ((p - 1) / p) = ⊤ := by
      rw [top_unique (not_lt.mp h_not), ENNReal.top_rpow_of_pos (by positivity),
        ENNReal.top_mul (ENNReal.rpow_pos_of_nonneg (hV_pos r hr) (by positivity)).ne']
    exact (h_top ▸ h_prod_le_A r hr).not_gt hA
  by_cases hA0 : A = 0
  · have hU0 : ∀ r > 0, U r = 0 := fun r hr ↦ by
      have h_mul0 : U r ^ (1 / q) * V r ^ ((p - 1) / p) = 0 :=
        le_antisymm ((h_prod_le_A r hr).trans (by rw [hA0])) bot_le
      exact (ENNReal.rpow_eq_zero_iff_of_pos (by positivity)).mp
        ((mul_eq_zero.mp h_mul0).resolve_right
          (ENNReal.rpow_pos_of_nonneg (hV_pos r hr) (by positivity)).ne')
    have h_lhs0 : ∫⁻ x in Ioi (0 : ℝ), (∫⁻ t in Ioo 0 x, f t) ^ q * u x = 0 := by
      refine lintegral_eq_zero_iff' (((Monotone.measurable fun _ _ hab ↦
        lintegral_mono_set (Ioo_subset_Ioo_right hab)).pow_const q).mul hu).aemeasurable |>.mpr ?_
      filter_upwards [ae_zero_on_Ioi_of_all_pos hu hU0] with x hx; simp [hx]
    rw [h_lhs0, ENNReal.zero_rpow_of_pos (by positivity)]; exact bot_le
  have hA_pos : 0 < A := pos_iff_ne_zero.mpr hA0
  let F : ℝ → ℝ≥0∞ := fun t ↦ f t ^ p * v t
  let I : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ), F t
  by_cases hI_top : I = ⊤
  · have hA_real_pos : 0 < A.toReal := ENNReal.toReal_pos hA0 hA.ne
    have hC_pos : 0 < A.toReal * (p / (p - 1)) ^ ((p - 1) / p) * p ^ (1 / q) := by positivity
    rw [show ∫⁻ x in Ioi (0 : ℝ), f x ^ p * v x = I from rfl, hI_top,
      ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  let S_pos : Set ℝ := Ioi (0 : ℝ) ∩ {x | 0 < U x}
  let S_zero : Set ℝ := Ioi (0 : ℝ) ∩ {x | U x = 0}
  have hS_pos_meas : MeasurableSet S_pos :=
    measurableSet_Ioi.inter (measurableSet_lt measurable_const hU_meas)
  have hS_zero_meas : MeasurableSet S_zero :=
    measurableSet_Ioi.inter (hU_meas (measurableSet_singleton 0))
  have h_outer_split : ∫⁻ x in Ioi (0 : ℝ), (∫⁻ t in Ioo 0 x, f t) ^ q * u x =
      ∫⁻ x in S_pos, (∫⁻ t in Ioo 0 x, f t) ^ q * u x := by
    have h_part : Ioi (0 : ℝ) = S_pos ∪ S_zero := by
      ext x; simp only [S_pos, S_zero, mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun hx ↦ (eq_or_ne (U x) 0).elim (fun h0 ↦ Or.inr ⟨hx, h0⟩)
          (fun hp ↦ Or.inl ⟨hx, pos_iff_ne_zero.mpr hp⟩),
        fun h ↦ h.elim And.left And.left⟩
    have h_disj : Disjoint S_pos S_zero := disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [S_pos, S_zero, mem_inter_iff, mem_ofPred_eq] at h1 h2
      exact h1.2.ne' h2.2
    rw [h_part, lintegral_union hS_zero_meas h_disj, lintegral_tail_zero_set_eq_zero hu, add_zero]
  have hV_lt_top_of_Spos : ∀ x ∈ S_pos, V x < ⊤ := fun x hx ↦ by
    by_contra h_not
    have h_top : U x ^ (1 / q) * V x ^ ((p - 1) / p) = ⊤ := by
      rw [top_unique (not_lt.mp h_not), ENNReal.top_rpow_of_pos (by positivity),
        ENNReal.mul_top (ENNReal.rpow_pos_of_nonneg hx.2 (by positivity)).ne']
    exact (h_top ▸ h_prod_le_A x hx.1).not_gt hA
  let C_pre : ℝ≥0∞ := ENNReal.ofReal (((p / (p - 1)) ^ ((p - 1) / p)) ^ q) *
    A ^ (q * (p - 1) / p) * I ^ (q / p - 1)
  have h_outer_le : ∫⁻ x in S_pos, (∫⁻ t in Ioo 0 x, f t) ^ q * u x ≤
      C_pre * ∫⁻ x in S_pos,
        (∫⁻ t in Ioo 0 x, F t * V t ^ (q * (p - 1) / p ^ 2)) *
        (u x * U x ^ (-((p - 1) / p))) := by
    have h_mono_F : Measurable fun x ↦ ∫⁻ t in Ioo 0 x, F t * V t ^ (q * (p - 1) / p ^ 2) :=
      Monotone.measurable fun _ _ hab ↦ lintegral_mono_set (Ioo_subset_Ioo_right hab)
    calc ∫⁻ x in S_pos, (∫⁻ t in Ioo 0 x, f t) ^ q * u x
        ≤ ∫⁻ x in S_pos, C_pre * ((∫⁻ t in Ioo 0 x, F t * V t ^ (q * (p - 1) / p ^ 2)) *
            (u x * U x ^ (-((p - 1) / p)))) := by
          refine lintegral_mono_ae ((ae_restrict_mem hS_pos_meas).mono fun x hx ↦ ?_)
          have h_in := holdsTwoWeightHardy1D_inner_bound hp hpq hv hf hv_pos hx.1 hV_pos
            (hV_lt_top_of_Spos x hx) hx.2 (hU_lt_top x hx.1) (h_prod_le_A x hx.1)
          calc (∫⁻ t in Ioo 0 x, f t) ^ q * u x
              ≤ (C_pre * (∫⁻ t in Ioo 0 x, F t * V t ^ (q * (p - 1) / p ^ 2)) *
                  U x ^ (-((p - 1) / p))) * u x := mul_le_mul' h_in le_rfl
            _ = C_pre * ((∫⁻ t in Ioo 0 x, F t * V t ^ (q * (p - 1) / p ^ 2)) *
                  (u x * U x ^ (-((p - 1) / p)))) := by ring
      _ = C_pre * ∫⁻ x in S_pos, (∫⁻ t in Ioo 0 x, F t * V t ^ (q * (p - 1) / p ^ 2)) *
            (u x * U x ^ (-((p - 1) / p))) :=
          lintegral_const_mul _ (h_mono_F.mul (hu.mul (hU_meas.pow_const _)))
  let K : ℝ → ℝ → ℝ≥0∞ := fun x t ↦
    if t < x then (F t * V t ^ (q * (p - 1) / p ^ 2)) * (u x * U x ^ (-((p - 1) / p))) else 0
  have hF_meas : Measurable F := (hf.pow_const p).mul hv
  have hK_meas : Measurable (uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (((hF_meas.mul (hV_meas.pow_const _)).comp measurable_snd).mul
        ((hu.mul (hU_meas.pow_const _)).comp measurable_fst)) measurable_const
  have h_tonelli_lhs : ∫⁻ x in S_pos,
      (∫⁻ t in Ioo 0 x, F t * V t ^ (q * (p - 1) / p ^ 2)) * (u x * U x ^ (-((p - 1) / p))) =
      ∫⁻ x in S_pos, ∫⁻ t in Ioi (0 : ℝ), K x t := by
    refine setLIntegral_congr_fun hS_pos_meas fun x _ ↦ ?_
    have hFV_meas : Measurable fun t ↦ F t * V t ^ (q * (p - 1) / p ^ 2) :=
      hF_meas.mul (hV_meas.pow_const _)
    calc (∫⁻ t in Ioo 0 x, F t * V t ^ (q * (p - 1) / p ^ 2)) * (u x * U x ^ (-((p - 1) / p)))
        = ∫⁻ t in Ioo 0 x,
            F t * V t ^ (q * (p - 1) / p ^ 2) * (u x * U x ^ (-((p - 1) / p))) :=
          (lintegral_mul_const _ hFV_meas).symm
      _ = ∫⁻ t in Ioi (0 : ℝ), K x t := by
          rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun t ↦ ?_
          by_cases ht0 : 0 < t <;> by_cases htx : t < x <;> simp [K, ht0, htx, mem_Ioo, mem_Ioi]
  have h_tonelli_rhs : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in S_pos, K x t ≤
      ∫⁻ t in Ioi (0 : ℝ), (F t * V t ^ (q * (p - 1) / p ^ 2)) *
        ∫⁻ x in Ioi t, u x * U x ^ (-((p - 1) / p)) := by
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ ?_)
    calc ∫⁻ x in S_pos, K x t
        = ∫⁻ x in S_pos ∩ Ioi t,
            (F t * V t ^ (q * (p - 1) / p ^ 2)) * (u x * U x ^ (-((p - 1) / p))) := by
          rw [← lintegral_indicator hS_pos_meas,
            ← lintegral_indicator (hS_pos_meas.inter measurableSet_Ioi)]
          refine lintegral_congr fun x ↦ ?_
          by_cases hxS : x ∈ S_pos <;> by_cases htx : t < x <;>
            simp [K, hxS, htx, mem_Ioi, mem_inter_iff]
      _ ≤ ∫⁻ x in Ioi t, (F t * V t ^ (q * (p - 1) / p ^ 2)) * (u x * U x ^ (-((p - 1) / p))) :=
          lintegral_mono_set inter_subset_right
      _ = (F t * V t ^ (q * (p - 1) / p ^ 2)) * ∫⁻ x in Ioi t, u x * U x ^ (-((p - 1) / p)) :=
          lintegral_const_mul _ (hu.mul (hU_meas.pow_const _))
  have h_inner_Ioi : ∀ t ∈ Ioi (0 : ℝ),
      V t ^ (q * (p - 1) / p ^ 2) * ∫⁻ x in Ioi t, u x * U x ^ (-((p - 1) / p)) ≤
        ENNReal.ofReal p * A ^ (q / p) := fun t ht ↦ by
    have h_chain_u := lintegral_Ioi_mul_rpow_neg_le (θ := (p - 1) / p)
      (div_pos hp1_pos hp_pos) ((div_lt_one hp_pos).mpr (by linarith)) ht hu (hU_lt_top t ht).ne
    rw [show (1 - (p - 1) / p)⁻¹ = p by field_simp [hp_pos.ne']; ring,
      show 1 - (p - 1) / p = 1 / p by field_simp [hp_pos.ne']; ring] at h_chain_u
    have h_A_q : V t ^ (q * (p - 1) / p ^ 2) * U t ^ (1 / p) ≤ A ^ (q / p) := by
      have h_id : V t ^ (q * (p - 1) / p ^ 2) * U t ^ (1 / p) =
          (U t ^ (1 / q) * V t ^ ((p - 1) / p)) ^ (q / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show 1 / q * (q / p) = 1 / p by field_simp [hq_pos.ne'],
          show (p - 1) / p * (q / p) = q * (p - 1) / p ^ 2 by ring, mul_comm]
      exact h_id ▸ ENNReal.rpow_le_rpow (h_prod_le_A t ht) (by positivity)
    calc V t ^ (q * (p - 1) / p ^ 2) * ∫⁻ x in Ioi t, u x * U x ^ (-((p - 1) / p))
        ≤ V t ^ (q * (p - 1) / p ^ 2) * (ENNReal.ofReal p * U t ^ (1 / p)) :=
          mul_le_mul' le_rfl h_chain_u
      _ = ENNReal.ofReal p * (V t ^ (q * (p - 1) / p ^ 2) * U t ^ (1 / p)) := by ring
      _ ≤ ENNReal.ofReal p * A ^ (q / p) := mul_le_mul' le_rfl h_A_q
  have h_time_int : ∫⁻ t in Ioi (0 : ℝ), (F t * V t ^ (q * (p - 1) / p ^ 2)) *
      ∫⁻ x in Ioi t, u x * U x ^ (-((p - 1) / p)) ≤ ENNReal.ofReal p * A ^ (q / p) * I :=
    (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      rw [mul_assoc]; exact mul_le_mul' le_rfl (h_inner_Ioi t ht))).trans_eq
      ((lintegral_mul_const _ hF_meas).trans (mul_comm _ _))
  have h_total_q : ∫⁻ x in Ioi (0 : ℝ), (∫⁻ t in Ioo 0 x, f t) ^ q * u x ≤
      ENNReal.ofReal (((p / (p - 1)) ^ ((p - 1) / p)) ^ q * p) * A ^ q * I ^ (q / p) := by
    calc ∫⁻ x in Ioi (0 : ℝ), (∫⁻ t in Ioo 0 x, f t) ^ q * u x
        = ∫⁻ x in S_pos, (∫⁻ t in Ioo 0 x, f t) ^ q * u x := h_outer_split
      _ ≤ C_pre * ∫⁻ x in S_pos,
            (∫⁻ t in Ioo 0 x, F t * V t ^ (q * (p - 1) / p ^ 2)) *
            (u x * U x ^ (-((p - 1) / p))) := h_outer_le
      _ ≤ C_pre * (ENNReal.ofReal p * A ^ (q / p) * I) := by
          refine mul_le_mul' le_rfl ?_
          rw [h_tonelli_lhs, lintegral_lintegral_swap hK_meas.aemeasurable]
          exact h_tonelli_rhs.trans h_time_int
      _ = ENNReal.ofReal (((p / (p - 1)) ^ ((p - 1) / p)) ^ q * p) * A ^ q * I ^ (q / p) := by
          dsimp [C_pre]
          have hA_exp : A ^ (q * (p - 1) / p) * A ^ (q / p) = A ^ q := by
            rw [← ENNReal.rpow_add _ _ hA_pos.ne' hA.ne]; congr 1; field_simp [hp_pos.ne']; ring
          have hI_exp : I ^ (q / p - 1) * I = I ^ (q / p) := by
            nth_rw 2 [← ENNReal.rpow_one I]
            rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr ((one_le_div hp_pos).mpr hpq))
              zero_le_one, sub_add_cancel]
          rw [ENNReal.ofReal_mul (by positivity)]
          calc ENNReal.ofReal (((p / (p - 1)) ^ ((p - 1) / p)) ^ q) *
                A ^ (q * (p - 1) / p) * I ^ (q / p - 1) * (ENNReal.ofReal p * A ^ (q / p) * I)
              = ENNReal.ofReal (((p / (p - 1)) ^ ((p - 1) / p)) ^ q) * ENNReal.ofReal p *
                  (A ^ (q * (p - 1) / p) * A ^ (q / p)) * (I ^ (q / p - 1) * I) := by ring
            _ = ENNReal.ofReal (((p / (p - 1)) ^ ((p - 1) / p)) ^ q) * ENNReal.ofReal p *
                  A ^ q * I ^ (q / p) := by rw [hA_exp, hI_exp]
  have h_final := ENNReal.rpow_le_rpow h_total_q (by positivity : 0 ≤ 1 / q)
  have hA_ne_top : A ≠ ⊤ := hA.ne
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one,
    show q / p * (1 / q) = 1 / p by field_simp [hq_pos.ne'],
    ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow (by positivity) hp_pos.le,
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
    ← ENNReal.ofReal_toReal hA_ne_top, ← ENNReal.ofReal_mul (by positivity),
    mul_comm ((p / (p - 1)) ^ ((p - 1) / p) * p ^ (1 / q)) A.toReal, ← mul_assoc] at h_final
  simpa [A, I, F] using h_final

/-- **Necessity of the 1D Muckenhoupt–Bradley condition**: if $1 < p$, $0 < q$,
$0 < v < \infty$ a.e. on $(0, \infty)$, and `HoldsTwoWeightHardy1D u v p q C`, then
`muckenhouptConst1D u v p q ≤ ENNReal.ofReal C`. -/
theorem muckenhouptConst1D_le_of_holdsTwoWeightHardy1D {u v : ℝ → ℝ≥0∞} {p q C : ℝ}
    (hp : 1 < p) (hq : 0 < q) (hu : Measurable u) (hv : Measurable v)
    (hv_pos : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 < v t ∧ v t ≠ ⊤)
    (hC : HoldsTwoWeightHardy1D u v p q C) :
    muckenhouptConst1D u v p q ≤ ENNReal.ofReal C := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have h1p_neg : 1 / (1 - p) < 0 := div_neg_of_pos_of_neg one_pos (sub_neg.mpr hp)
  have hpp1_pos : 0 < (p - 1) / p := div_pos hp1_pos hp_pos
  rw [muckenhouptConst1D_apply]
  refine iSup₂_le fun r hr ↦ ?_
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let vn : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ max (v t) (ENNReal.ofReal (ε n))
  let Wn : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ vn n t ^ (1 / (1 - p))
  let Vn : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ t in Ioo 0 r, Wn n t
  have hVn_pos : ∀ n, 0 < Vn n := fun n ↦ lintegral_Ioo_v_rpow_pos (hv.max measurable_const)
    (hv_pos.mono fun _ ht ↦ ⟨lt_of_lt_of_le ht.1 (le_max_left _ _),
      (max_lt (lt_top_iff_ne_top.mpr ht.2) ENNReal.ofReal_lt_top).ne⟩) hr
  have hVn_top : ∀ n, Vn n < ⊤ := fun n ↦ by
    calc Vn n ≤ ∫⁻ _ in Ioo 0 r, (ENNReal.ofReal (ε n)) ^ (1 / (1 - p)) :=
          lintegral_mono fun _ ↦ ennreal_rpow_le_of_nonpos h1p_neg.le (le_max_right _ _)
      _ = (ENNReal.ofReal (ε n)) ^ (1 / (1 - p)) * ENNReal.ofReal r := by simp [Real.volume_Ioo]
      _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_ne_zero
          (ENNReal.ofReal_pos.mpr (by dsimp [ε]; positivity)).ne' ENNReal.ofReal_ne_top))
          ENNReal.ofReal_lt_top
  have h_approx_n : ∀ n, (∫⁻ s in Ioi r, u s) ^ (1 / q) * Vn n ^ ((p - 1) / p) ≤
      ENNReal.ofReal C := fun n ↦ by
    let f : ℝ → ℝ≥0∞ := (Ioo 0 r).indicator (Wn n)
    have hf_meas : Measurable f :=
      ((hv.max measurable_const).pow_const (1 / (1 - p))).indicator measurableSet_Ioo
    have h_hardy := hC.2 hf_meas
    have h_lhs : Vn n * (∫⁻ s in Ioi r, u s) ^ (1 / q) ≤
        (∫⁻ x in Ioi (0 : ℝ), (∫⁻ t in Ioo 0 x, f t) ^ q * u x) ^ (1 / q) := by
      have h_sub : ∫⁻ x in Ioi r, Vn n ^ q * u x ≤
          ∫⁻ x in Ioi (0 : ℝ), (∫⁻ t in Ioo 0 x, f t) ^ q * u x :=
        (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
          mul_le_mul' (ENNReal.rpow_le_rpow ((setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦
            (indicator_of_mem ht (Wn n)).symm).trans_le (lintegral_mono_set
            (Ioo_subset_Ioo_right (mem_Ioi.mp hx).le))) hq.le) le_rfl)).trans
          (lintegral_mono_set (Ioi_subset_Ioi hr.le))
      have h_lhs_eq : Vn n * (∫⁻ s in Ioi r, u s) ^ (1 / q) =
          (∫⁻ x in Ioi r, Vn n ^ q * u x) ^ (1 / q) := by
        rw [lintegral_const_mul _ hu, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
      exact h_lhs_eq ▸ ENNReal.rpow_le_rpow h_sub (by positivity)
    have h_rhs : ∫⁻ x in Ioi (0 : ℝ), f x ^ p * v x ≤ Vn n := by
      calc ∫⁻ x in Ioi (0 : ℝ), f x ^ p * v x
          = ∫⁻ x in Ioo 0 r, Wn n x ^ p * v x := by
            rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
            refine lintegral_congr fun x ↦ ?_
            by_cases hx_r : x ∈ Ioo 0 r
            · simp [f, hx_r, Ioo_subset_Ioi_self hx_r]
            · simp [f, hx_r, ENNReal.zero_rpow_of_pos hp_pos]
        _ ≤ ∫⁻ x in Ioo 0 r, Wn n x ^ p * vn n x := by
            refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun _ _ ↦ ?_)
            exact mul_le_mul' le_rfl (le_max_left _ _)
        _ = Vn n := by
            refine lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
              Ioo_subset_Ioi_self hv_pos).mono fun x hxv ↦ ?_)
            have hvn_pos : vn n x ≠ 0 := (lt_of_lt_of_le hxv.1 (le_max_left _ _)).ne'
            have hvn_top : vn n x ≠ ⊤ :=
              (max_lt (lt_top_iff_ne_top.mpr hxv.2) ENNReal.ofReal_lt_top).ne
            dsimp [Wn]
            rw [← ENNReal.rpow_mul, show 1 / (1 - p) * p = p / (1 - p) by ring]
            conv_lhs => rhs; rw [← ENNReal.rpow_one (vn n x)]
            rw [← ENNReal.rpow_add _ _ hvn_pos hvn_top]
            congr 1; field_simp [show 1 - p ≠ 0 by linarith]; ring
    have h_comb := h_lhs.trans (h_hardy.trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h_rhs (by positivity))))
    nth_rw 1 [show Vn n = Vn n ^ ((p - 1) / p) * Vn n ^ (1 / p) by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hpp1_pos.le (by positivity),
        show (p - 1) / p + 1 / p = 1 by field_simp [hp_pos.ne']; ring, ENNReal.rpow_one]] at h_comb
    rw [mul_assoc, mul_comm (Vn n ^ (1 / p)), ← mul_assoc,
      mul_comm (Vn n ^ ((p - 1) / p))] at h_comb
    exact (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos_of_nonneg (hVn_pos n) (by positivity)).ne'
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hVn_top n).ne)).mp h_comb
  have hWn_mono : Monotone Wn := fun i j hij t ↦
    ennreal_rpow_le_of_nonpos h1p_neg.le (max_le_max_left (v t) (ENNReal.ofReal_le_ofReal
      (inv_anti₀ (by positivity) (add_le_add (Nat.cast_le.mpr hij) le_rfl))))
  have hWn_sup : ∀ t, ⨆ n, Wn n t = v t ^ (1 / (1 - p)) := fun t ↦ by
    refine le_antisymm (iSup_le fun n ↦ ennreal_rpow_le_of_nonpos h1p_neg.le (le_max_left _ _)) ?_
    by_cases hv0 : v t = 0
    · have h_tend : Tendsto (fun n ↦ Wn n t) atTop (𝓝 ⊤) := by
        have h_eq : ∀ n, Wn n t = (ENNReal.ofReal (ε n)) ^ (-(p - 1)⁻¹) := fun n ↦ by
          simp only [Wn, vn, hv0, zero_le, max_eq_right]
          congr 1; rw [one_div, show 1 - p = -(p - 1) by ring, inv_neg]
        simp_rw [h_eq]; exact tendsto_ofReal_inv_nat_rpow_neg (inv_pos.mpr hp1_pos)
      rw [tendsto_nhds_unique (tendsto_atTop_iSup fun i j hij ↦ hWn_mono hij t) h_tend]
      exact le_top
    · by_cases hv_top : v t = ⊤
      · simp [Wn, vn, hv_top]
      · obtain ⟨n, hn⟩ := (tendsto_ofReal_inv_nat_add_one.eventually_le_const
          (pos_iff_ne_zero.mpr hv0)).exists
        refine le_trans ?_ (le_iSup (fun n ↦ Wn n t) n)
        have hvn : vn n t = v t := max_eq_left (by simpa [ε] using hn)
        dsimp [Wn]; rw [hvn]
  have hV_sup : ⨆ n, Vn n = ∫⁻ t in Ioo 0 r, v t ^ (1 / (1 - p)) :=
    (lintegral_iSup (fun n ↦ (hv.max measurable_const).pow_const _) hWn_mono).symm.trans
      (setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ hWn_sup t)
  by_cases hUr0 : (∫⁻ s in Ioi r, u s) ^ (1 / q) = 0
  · rw [hUr0, zero_mul]; exact bot_le
  rw [← hV_sup, ENNReal.iSup_rpow_of_pos hpp1_pos, ENNReal.mul_iSup]
  exact iSup_le fun n ↦ by
    simpa only [← hV_sup, ENNReal.iSup_rpow_of_pos hpp1_pos] using h_approx_n n

/-- **Muckenhoupt–Bradley characterization ($1 < p \le q$)**: a two-weight 1D Hardy inequality
holds for some finite constant $C \ge 0$ if and only if `muckenhouptConst1D u v p q < ⊤`. -/
theorem exists_holdsTwoWeightHardy1D_iff {u v : ℝ → ℝ≥0∞} {p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hu : Measurable u) (hv : Measurable v)
    (hv_pos : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 < v t ∧ v t ≠ ⊤) :
    (∃ C : ℝ, HoldsTwoWeightHardy1D u v p q C) ↔ muckenhouptConst1D u v p q < ⊤ :=
  ⟨fun ⟨_, hC⟩ ↦ (muckenhouptConst1D_le_of_holdsTwoWeightHardy1D hp
      ((zero_lt_one.trans hp).trans_le hpq) hu hv hv_pos hC).trans_lt ENNReal.ofReal_lt_top,
    fun hA ↦ ⟨_, holdsTwoWeightHardy1D_of_lt_top hp hpq hu hv hv_pos hA⟩⟩

/-- **Optimal constant enclosure ($1 < p \le q$)**: when `muckenhouptConst1D u v p q < ⊤`,
the best two-weight Hardy constant lies in
`[A.toReal, A.toReal * (p / (p - 1)) ^ ((p - 1) / p) * p ^ (1 / q)]`. -/
theorem bestTwoWeightHardyConst1D_mem_Icc {u v : ℝ → ℝ≥0∞} {p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hu : Measurable u) (hv : Measurable v)
    (hv_pos : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 < v t ∧ v t ≠ ⊤)
    (hA : muckenhouptConst1D u v p q < ⊤) :
    bestTwoWeightHardyConst1D u v p q ∈
      Icc (muckenhouptConst1D u v p q).toReal
        ((muckenhouptConst1D u v p q).toReal * (p / (p - 1)) ^ ((p - 1) / p) * p ^ (1 / q)) := by
  have hq : 0 < q := (zero_lt_one.trans hp).trans_le hpq
  let S : Set ℝ := {C : ℝ | HoldsTwoWeightHardy1D u v p q C}
  have hS_ne : S.Nonempty := ⟨_, holdsTwoWeightHardy1D_of_lt_top hp hpq hu hv hv_pos hA⟩
  have hS_bdd : ∀ C ∈ S, (muckenhouptConst1D u v p q).toReal ≤ C := fun C hC ↦
    ENNReal.toReal_le_of_le_ofReal hC.1
      (muckenhouptConst1D_le_of_holdsTwoWeightHardy1D hp hq hu hv hv_pos hC)
  exact ⟨le_csInf hS_ne hS_bdd,
    csInf_le ⟨_, hS_bdd⟩ (holdsTwoWeightHardy1D_of_lt_top hp hpq hu hv hv_pos hA)⟩

end TwoWeightHardy1D

section ExpAvgLog

private lemma exp_avg_log_pointwise_le {k U : ℝ} (hk : 1 ≤ k) (hU_pos : 0 < U) {G : ℝ → ℝ}
    (hG_meas : Measurable G) (hG_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < G t)
    (hG_int : IntegrableOn G (Ioi (0 : ℝ)) volume)
    (hG_log : IntegrableOn (fun V ↦ Real.log (G V)) (Ioo 0 U) volume) :
    ENNReal.ofReal ((Real.exp (U⁻¹ * ∫ V in Ioo 0 U, Real.log (G V))) ^ k * U ^ (k - 1)) ≤
      ENNReal.ofReal ((Real.exp 1) ^ k * U ^ (-1 - k)) *
        (∫⁻ V in Ioi (0 : ℝ), ENNReal.ofReal (G V)) ^ (k - 1) *
        ∫⁻ V in Ioo 0 U, ENNReal.ofReal (G V) * ENNReal.ofReal (V ^ k) := by
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  have hVG_int_U : IntegrableOn (fun V ↦ V * G V) (Ioo 0 U) volume := by
    refine ((hG_int.mono_set Ioo_subset_Ioi_self).norm.const_mul U).mono'
      (measurable_id.aestronglyMeasurable.mul hG_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with V hV
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hV.1, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hV.2.le (abs_nonneg _)
  have hlogV_int : IntegrableOn Real.log (Ioo 0 U) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hU_pos.le).mp
      intervalIntegral.intervalIntegrable_log'
  have hlogVG_int : IntegrableOn (fun V ↦ Real.log (V * G V)) (Ioo 0 U) volume :=
    (hlogV_int.add hG_log).congr_fun
      (fun V hV ↦ (Real.log_mul hV.1.ne' (hG_pos V hV.1).ne').symm) measurableSet_Ioo
  have hexp_logVG_int : IntegrableOn (Real.exp ∘ fun V ↦ Real.log (V * G V)) (Ioo 0 U) volume :=
    hVG_int_U.congr_fun (fun V hV ↦ (Real.exp_log (mul_pos hV.1 (hG_pos V hV.1))).symm)
      measurableSet_Ioo
  have h_jensen := convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn
    isClosed_univ (volume_Ioo_pos hU_pos).ne' measure_Ioo_lt_top.ne
    (Eventually.of_forall fun _ ↦ mem_univ _) hlogVG_int hexp_logVG_int
  have h_vol_real : volume.real (Ioo 0 U) = U := by
    rw [Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hU_pos.le]
  have h_avg_log : ⨍ V in Ioo 0 U, Real.log (V * G V) ∂volume =
      Real.log U - 1 + U⁻¹ * ∫ V in Ioo 0 U, Real.log (G V) := by
    rw [setAverage_eq, h_vol_real, smul_eq_mul,
      (setIntegral_congr_fun measurableSet_Ioo fun V hV ↦
        Real.log_mul hV.1.ne' (hG_pos V hV.1).ne').trans (integral_add hlogV_int hG_log),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hU_pos.le, integral_log]
    simp only [Real.log_zero, mul_zero, sub_zero, add_zero]
    rw [mul_add]; congr 1; field_simp [hU_pos.ne']
  have h_avg_exp : ⨍ V in Ioo 0 U, Real.exp (Real.log (V * G V)) ∂volume =
      U⁻¹ * ∫ V in Ioo 0 U, V * G V := by
    rw [setAverage_eq, h_vol_real, smul_eq_mul, setIntegral_congr_fun measurableSet_Ioo
      fun V hV ↦ Real.exp_log (mul_pos hV.1 (hG_pos V hV.1))]
  have h_exp_avg_le : Real.exp (U⁻¹ * ∫ V in Ioo 0 U, Real.log (G V)) ≤
      Real.exp 1 * U⁻¹ * U⁻¹ * ∫ V in Ioo 0 U, V * G V := by
    rw [show U⁻¹ * ∫ V in Ioo 0 U, Real.log (G V) =
        (⨍ V in Ioo 0 U, Real.log (V * G V) ∂volume) + (1 - Real.log U) by rw [h_avg_log]; ring,
      Real.exp_add, Real.exp_sub, Real.exp_log hU_pos, div_eq_mul_inv]
    have h_jensen' : Real.exp (⨍ V in Ioo 0 U, Real.log (V * G V) ∂volume) ≤
        U⁻¹ * ∫ V in Ioo 0 U, V * G V := by simpa [Function.comp_def, h_avg_exp] using h_jensen
    exact (mul_le_mul_of_nonneg_right h_jensen' (by positivity)).trans_eq (by ring)
  have h_int_VG_nn : 0 ≤ ∫ V in Ioo 0 U, V * G V :=
    setIntegral_nonneg measurableSet_Ioo fun V hV ↦ mul_nonneg hV.1.le (hG_pos V hV.1).le
  have h_rpow_k : (Real.exp (U⁻¹ * ∫ V in Ioo 0 U, Real.log (G V))) ^ k * U ^ (k - 1) ≤
      (Real.exp 1) ^ k * U ^ (-1 - k) * (∫ V in Ioo 0 U, V * G V) ^ k := by
    have h_mul := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Real.exp_pos _).le h_exp_avg_le hk_pos.le)
      (Real.rpow_nonneg hU_pos.le (k - 1))
    calc (Real.exp (U⁻¹ * ∫ V in Ioo 0 U, Real.log (G V))) ^ k * U ^ (k - 1)
        ≤ (Real.exp 1 * U⁻¹ * U⁻¹ * ∫ V in Ioo 0 U, V * G V) ^ k * U ^ (k - 1) := h_mul
      _ = (Real.exp 1) ^ k * ((U⁻¹ ^ k * U⁻¹ ^ k) * U ^ (k - 1)) *
            (∫ V in Ioo 0 U, V * G V) ^ k := by
          rw [Real.mul_rpow (by positivity) h_int_VG_nn,
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (Real.exp_pos 1).le (by positivity)]
          ring
      _ = (Real.exp 1) ^ k * U ^ (-1 - k) * (∫ V in Ioo 0 U, V * G V) ^ k := by
          rw [← Real.rpow_neg_one U, ← Real.rpow_mul hU_pos.le, ← Real.rpow_add hU_pos,
            ← Real.rpow_add hU_pos, show (-1 : ℝ) * k + -1 * k + (k - 1) = -1 - k by ring]
  have h_ennreal_VG : ENNReal.ofReal (∫ V in Ioo 0 U, V * G V) =
      ∫⁻ V in Ioo 0 U, ENNReal.ofReal (G V) * ENNReal.ofReal V := by
    rw [ofReal_integral_eq_lintegral_ofReal hVG_int_U
      ((ae_restrict_mem measurableSet_Ioo).mono fun V hV ↦ mul_nonneg hV.1.le (hG_pos V hV.1).le)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun V hV ↦ ?_
    rw [mul_comm V (G V), ENNReal.ofReal_mul (hG_pos V hV.1).le]
  have h_ge_one := lintegral_mul_rpow_ge_one_le (volume.restrict (Ioo 0 U)) hk
    (f := fun V ↦ ENNReal.ofReal (G V)) (g := fun V ↦ ENNReal.ofReal V)
    (ENNReal.continuous_ofReal.measurable.comp hG_meas).aemeasurable
    (ENNReal.continuous_ofReal.measurable.comp measurable_id).aemeasurable
  have h_pow_V : ∫⁻ V in Ioo 0 U, ENNReal.ofReal (G V) * (ENNReal.ofReal V) ^ k =
      ∫⁻ V in Ioo 0 U, ENNReal.ofReal (G V) * ENNReal.ofReal (V ^ k) :=
    setLIntegral_congr_fun measurableSet_Ioo fun V hV ↦ by rw [ENNReal.ofReal_rpow_of_pos hV.1]
  calc ENNReal.ofReal ((Real.exp (U⁻¹ * ∫ V in Ioo 0 U, Real.log (G V))) ^ k * U ^ (k - 1))
      ≤ ENNReal.ofReal ((Real.exp 1) ^ k * U ^ (-1 - k) * (∫ V in Ioo 0 U, V * G V) ^ k) :=
        ENNReal.ofReal_le_ofReal h_rpow_k
    _ = ENNReal.ofReal ((Real.exp 1) ^ k * U ^ (-1 - k)) *
          (∫⁻ V in Ioo 0 U, ENNReal.ofReal (G V) * ENNReal.ofReal V) ^ k := by
        rw [ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg h_int_VG_nn hk_pos.le, h_ennreal_VG]
    _ ≤ ENNReal.ofReal ((Real.exp 1) ^ k * U ^ (-1 - k)) *
          ((∫⁻ V in Ioo 0 U, ENNReal.ofReal (G V) * ENNReal.ofReal (V ^ k)) *
            (∫⁻ V in Ioi (0 : ℝ), ENNReal.ofReal (G V)) ^ (k - 1)) := by
        refine mul_le_mul' le_rfl (h_ge_one.trans ?_)
        rw [h_pow_V]
        exact mul_le_mul' le_rfl
          (ENNReal.rpow_le_rpow (lintegral_mono_set Ioo_subset_Ioi_self) (sub_nonneg.mpr hk))
    _ = ENNReal.ofReal ((Real.exp 1) ^ k * U ^ (-1 - k)) *
          (∫⁻ V in Ioi (0 : ℝ), ENNReal.ofReal (G V)) ^ (k - 1) *
          ∫⁻ V in Ioo 0 U, ENNReal.ofReal (G V) * ENNReal.ofReal (V ^ k) := by ring

/-- **1D exponential-mean Knopp / Levin–Cochran–Lee inequality ($1 \le k$)**: for every
$1 \le k$ and measurable $G : \mathbb{R} \to \mathbb{R}$ strictly positive on $(0, \infty)$ with
$\log G \in L^1_{\mathrm{loc}}((0, \infty))$,
$$\Bigl(\int_0^\infty \exp\Bigl(\frac{1}{U}\int_0^U \log G(V)\,dV\Bigr)^k U^{k - 1}\,dU
  \Bigr)^{1/k} \le e \cdot k^{-1/k} \int_0^\infty G(V)\,dV.$$ -/
theorem lintegral_exp_avg_log_rpow_le {k : ℝ} (hk : 1 ≤ k) {G : ℝ → ℝ}
    (hG_meas : Measurable G) (hG_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < G t)
    (hG_log : ∀ U : ℝ, 0 < U → IntegrableOn (fun V ↦ Real.log (G V)) (Ioo 0 U) volume) :
    (∫⁻ U in Ioi (0 : ℝ),
      ENNReal.ofReal ((Real.exp (U⁻¹ * ∫ V in Ioo 0 U, Real.log (G V))) ^ k *
        U ^ (k - 1))) ^ (1 / k) ≤
      ENNReal.ofReal (Real.exp 1 * k ^ (-(1 / k))) *
        ∫⁻ V in Ioi (0 : ℝ), ENNReal.ofReal (G V) := by
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  let J : ℝ≥0∞ := ∫⁻ V in Ioi (0 : ℝ), ENNReal.ofReal (G V)
  by_cases hJ_top : J = ⊤
  · have h_const_pos : 0 < ENNReal.ofReal (Real.exp 1 * k ^ (-(1 / k))) :=
      ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos hk_pos _))
    rw [show ∫⁻ V in Ioi (0 : ℝ), ENNReal.ofReal (G V) = J from rfl, hJ_top,
      ENNReal.mul_top h_const_pos.ne']
    exact le_top
  have hG_int : IntegrableOn G (Ioi (0 : ℝ)) volume := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    have h_enorm : ∫⁻ V in Ioi (0 : ℝ), ‖G V‖ₑ = J := lintegral_congr_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun V hV ↦ by
        dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (hG_pos V hV)])
    rw [HasFiniteIntegral, h_enorm]
    exact lt_top_iff_ne_top.mpr hJ_top
  let K : ℝ → ℝ → ℝ≥0∞ := fun U V ↦
    if V < U then
      ENNReal.ofReal (U ^ (-1 - k)) * (ENNReal.ofReal (G V) * ENNReal.ofReal (V ^ k))
    else 0
  have hK_meas : Measurable (uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((ENNReal.continuous_ofReal.measurable.comp
        ((measurable_id.pow_const (-1 - k)).comp measurable_fst)).mul
        (((ENNReal.continuous_ofReal.measurable.comp hG_meas).mul
          (ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const k))).comp
          measurable_snd))
      measurable_const
  have h_tonelli_lhs :
      ∫⁻ U in Ioi (0 : ℝ), ENNReal.ofReal (U ^ (-1 - k)) *
          ∫⁻ V in Ioo 0 U, ENNReal.ofReal (G V) * ENNReal.ofReal (V ^ k) =
        ∫⁻ U in Ioi (0 : ℝ), ∫⁻ V in Ioi (0 : ℝ), K U V := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun U _ ↦ ?_
    calc ENNReal.ofReal (U ^ (-1 - k)) *
            ∫⁻ V in Ioo 0 U, ENNReal.ofReal (G V) * ENNReal.ofReal (V ^ k)
        = ∫⁻ V in Ioo 0 U,
            ENNReal.ofReal (U ^ (-1 - k)) * (ENNReal.ofReal (G V) * ENNReal.ofReal (V ^ k)) :=
          (lintegral_const_mul _ ((ENNReal.continuous_ofReal.measurable.comp hG_meas).mul
            (ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const k)))).symm
      _ = ∫⁻ V in Ioi (0 : ℝ), K U V := by
          rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun V ↦ ?_
          by_cases hV0 : 0 < V <;> by_cases hVU : V < U <;> simp [K, hV0, hVU, mem_Ioo, mem_Ioi]
  have h_tonelli_rhs : ∫⁻ V in Ioi (0 : ℝ), ∫⁻ U in Ioi (0 : ℝ), K U V =
      ENNReal.ofReal k⁻¹ * J := by
    have h_inner_V : ∀ V ∈ Ioi (0 : ℝ),
        ∫⁻ U in Ioi (0 : ℝ), K U V = ENNReal.ofReal k⁻¹ * ENNReal.ofReal (G V) := fun V hV ↦ by
      have h_eq_Ioi : ∫⁻ U in Ioi (0 : ℝ), K U V =
          (ENNReal.ofReal (G V) * ENNReal.ofReal (V ^ k)) *
            ∫⁻ U in Ioi V, ENNReal.ofReal (U ^ (-1 - k)) := by
        calc ∫⁻ U in Ioi (0 : ℝ), K U V
            = ∫⁻ U in Ioi V, (ENNReal.ofReal (G V) * ENNReal.ofReal (V ^ k)) *
                ENNReal.ofReal (U ^ (-1 - k)) := by
              rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
              refine lintegral_congr fun U ↦ ?_
              by_cases hVU : V < U
              · simp [K, hVU, hV.trans hVU, mul_comm (ENNReal.ofReal (U ^ (-1 - k)))]
              · simp [K, hVU]
          _ = (ENNReal.ofReal (G V) * ENNReal.ofReal (V ^ k)) *
                ∫⁻ U in Ioi V, ENNReal.ofReal (U ^ (-1 - k)) :=
              lintegral_const_mul _
                (ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const (-1 - k)))
      rw [h_eq_Ioi, lintegral_Ioi_rpow_of_lt_ennreal (by linarith) hV]
      have h_simp : V ^ k * (-(V ^ (-1 - k + 1)) / (-1 - k + 1)) = k⁻¹ := by
        rw [show (-1 - k + 1 : ℝ) = -k by ring, neg_div_neg_eq, div_eq_mul_inv, ← mul_assoc,
          ← Real.rpow_add hV, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hV.le k), h_simp, mul_comm]
    calc ∫⁻ V in Ioi (0 : ℝ), ∫⁻ U in Ioi (0 : ℝ), K U V
        = ∫⁻ V in Ioi (0 : ℝ), ENNReal.ofReal k⁻¹ * ENNReal.ofReal (G V) :=
          setLIntegral_congr_fun measurableSet_Ioi h_inner_V
      _ = ENNReal.ofReal k⁻¹ * J :=
          lintegral_const_mul _ (ENNReal.continuous_ofReal.measurable.comp hG_meas)
  have h_total_k : ∫⁻ U in Ioi (0 : ℝ),
      ENNReal.ofReal ((Real.exp (U⁻¹ * ∫ V in Ioo 0 U, Real.log (G V))) ^ k * U ^ (k - 1)) ≤
      ENNReal.ofReal ((Real.exp 1) ^ k * k⁻¹) * J ^ k := by
    calc ∫⁻ U in Ioi (0 : ℝ),
          ENNReal.ofReal ((Real.exp (U⁻¹ * ∫ V in Ioo 0 U, Real.log (G V))) ^ k * U ^ (k - 1))
        ≤ ∫⁻ U in Ioi (0 : ℝ), (ENNReal.ofReal ((Real.exp 1) ^ k) * J ^ (k - 1)) *
            (ENNReal.ofReal (U ^ (-1 - k)) *
              ∫⁻ V in Ioo 0 U, ENNReal.ofReal (G V) * ENNReal.ofReal (V ^ k)) :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun U hU ↦
            (exp_avg_log_pointwise_le hk hU hG_meas hG_pos hG_int (hG_log U hU)).trans_eq
              (by rw [ENNReal.ofReal_mul (by positivity)]; ring))
      _ = (ENNReal.ofReal ((Real.exp 1) ^ k) * J ^ (k - 1)) * (ENNReal.ofReal k⁻¹ * J) := by
          rw [lintegral_const_mul _ ?_, h_tonelli_lhs,
            lintegral_lintegral_swap hK_meas.aemeasurable, h_tonelli_rhs]
          exact (ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const (-1 - k))).mul
            (Monotone.measurable fun _ _ hab ↦ lintegral_mono_set (Ioo_subset_Ioo_right hab))
      _ = ENNReal.ofReal ((Real.exp 1) ^ k * k⁻¹) * J ^ k := by
          have hJk : J ^ (k - 1) * J = J ^ k := by
            nth_rw 2 [← ENNReal.rpow_one J]
            rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hk) zero_le_one, sub_add_cancel]
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc (ENNReal.ofReal ((Real.exp 1) ^ k)),
            mul_comm (J ^ (k - 1)), mul_assoc, mul_comm J (J ^ (k - 1)), hJk,
            ← mul_assoc (ENNReal.ofReal ((Real.exp 1) ^ k))]
  have h_final := ENNReal.rpow_le_rpow h_total_k (by positivity : 0 ≤ 1 / k)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hk_pos.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos (by positivity),
    Real.mul_rpow (by positivity) (inv_nonneg.mpr hk_pos.le),
    ← Real.rpow_mul (Real.exp_pos 1).le, mul_one_div_cancel hk_pos.ne', Real.rpow_one,
    Real.inv_rpow hk_pos.le, ← Real.rpow_neg hk_pos.le] at h_final

/-- **Classical 1D Knopp inequality ($k = 1$)**: for measurable $G : \mathbb{R} \to \mathbb{R}$
strictly positive on $(0, \infty)$ with $\log G \in L^1_{\mathrm{loc}}((0, \infty))$,
$$\int_0^\infty \exp\Bigl(\frac{1}{U}\int_0^U \log G(V)\,dV\Bigr)\,dU \le
  e \int_0^\infty G(V)\,dV.$$ -/
theorem lintegral_exp_avg_log_le {G : ℝ → ℝ}
    (hG_meas : Measurable G) (hG_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < G t)
    (hG_log : ∀ U : ℝ, 0 < U → IntegrableOn (fun V ↦ Real.log (G V)) (Ioo 0 U) volume) :
    ∫⁻ U in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (U⁻¹ * ∫ V in Ioo 0 U, Real.log (G V))) ≤
      ENNReal.ofReal (Real.exp 1) * ∫⁻ V in Ioi (0 : ℝ), ENNReal.ofReal (G V) := by
  simpa using lintegral_exp_avg_log_rpow_le (k := 1) le_rfl hG_meas hG_pos hG_log

end ExpAvgLog

section Witnesses

/-- **Sharpness of $e$ in Knopp's inequality**: for every $C < e$, there exists a strictly
positive measurable function $G$ with $\log G \in L^1_{\mathrm{loc}}((0, \infty))$ such that
$C \int_0^\infty G(V)\,dV < \int_0^\infty \exp\bigl(U^{-1}\int_0^U \log G(V)\,dV\bigr)\,dU$. -/
theorem exists_knopp_counterexample_of_lt_exp_one {C : ℝ} (hC : C < Real.exp 1) :
    ∃ G : ℝ → ℝ, Measurable G ∧ (∀ t ∈ Ioi (0 : ℝ), 0 < G t) ∧
      (∀ U : ℝ, 0 < U → IntegrableOn (fun V ↦ Real.log (G V)) (Ioo 0 U) volume) ∧
      ENNReal.ofReal C * ∫⁻ V in Ioi (0 : ℝ), ENNReal.ofReal (G V) <
        ∫⁻ U in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (U⁻¹ * ∫ V in Ioo 0 U, Real.log (G V))) := by
  have hC' : max C 0 < Real.exp (1 - 0) / (1 + 0) := by simpa using max_lt hC (Real.exp_pos 1)
  have h_cont : ContinuousAt (fun δ : ℝ ↦ Real.exp (1 - δ) / (1 + δ)) 0 :=
    (Continuous.continuousAt (by fun_prop)).div (Continuous.continuousAt (by fun_prop))
      (by norm_num)
  obtain ⟨δ, hδ_pos, hδ_exp⟩ : ∃ δ > 0, max C 0 < Real.exp (1 - δ) / (1 + δ) := by
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (h_cont.eventually (Ioi_mem_nhds hC'))
    refine ⟨r / 2, half_pos hr_pos, hr ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; linarith
  let G : ℝ → ℝ := fun V ↦ if V < 1 then V ^ (δ - 1) else V ^ (-2 : ℝ)
  have hG_meas : Measurable G :=
    Measurable.ite measurableSet_Iio (measurable_id.pow_const _) (measurable_id.pow_const _)
  have hG_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < G t := fun t ht ↦ by
    dsimp [G]; split_ifs <;> exact Real.rpow_pos_of_pos ht _
  have hG_log : ∀ U : ℝ, 0 < U → IntegrableOn (fun V ↦ Real.log (G V)) (Ioo 0 U) volume := by
    intro U hU
    have hlog_int : IntegrableOn Real.log (Ioo 0 U) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hU.le).mp
        intervalIntegral.intervalIntegrable_log'
    refine (hlog_int.norm.const_mul (|δ - 1| + 2)).mono'
      (Real.measurable_log.comp hG_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with V hV
    simp only [Real.norm_eq_abs, G]
    split_ifs with hV1
    · rw [Real.log_rpow hV.1, abs_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (abs_nonneg _)
    · rw [Real.log_rpow hV.1, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)
  have h_rhs_val : ∫⁻ V in Ioi (0 : ℝ), ENNReal.ofReal (G V) = ENNReal.ofReal ((1 + δ) / δ) := by
    have h_part : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
      ext x; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      exact ⟨fun h ↦ (lt_or_ge x 1).elim (fun h1 ↦ Or.inl ⟨h, h1⟩) Or.inr,
        fun h ↦ h.elim And.left (lt_of_lt_of_le zero_lt_one)⟩
    rw [h_part, lintegral_union measurableSet_Ici
      (disjoint_left.mpr fun _ hx1 hx2 ↦ (mem_Ioo.mp hx1).2.not_ge (mem_Ici.mp hx2))]
    have h1 : ∫⁻ V in Ioo (0 : ℝ) 1, ENNReal.ofReal (G V) = ENNReal.ofReal (1 / δ) := by
      calc ∫⁻ V in Ioo (0 : ℝ) 1, ENNReal.ofReal (G V)
          = ∫⁻ V in Ioo (0 : ℝ) 1, ENNReal.ofReal (V ^ (δ - 1)) :=
            setLIntegral_congr_fun measurableSet_Ioo fun V hV ↦ by simp [G, hV.2]
        _ = ENNReal.ofReal (1 / δ) := by
            rw [lintegral_Ioo_rpow_of_gt_ennreal (by linarith) zero_lt_one]
            simp [sub_add_cancel]
    have h2 : ∫⁻ V in Ici (1 : ℝ), ENNReal.ofReal (G V) = ENNReal.ofReal 1 := by
      calc ∫⁻ V in Ici (1 : ℝ), ENNReal.ofReal (G V)
          = ∫⁻ V in Ioi (1 : ℝ), ENNReal.ofReal (V ^ (-2 : ℝ)) := by
            rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
            exact setLIntegral_congr_fun measurableSet_Ioi fun V hV ↦ by
              simp [G, not_lt.mpr (mem_Ioi.mp hV).le]
        _ = ENNReal.ofReal 1 := by
            rw [lintegral_Ioi_rpow_of_lt_ennreal (a := -2) (by norm_num) zero_lt_one]; norm_num
    rw [h1, h2, ← ENNReal.ofReal_add (by positivity) zero_le_one]
    congr 1; field_simp [hδ_pos.ne']
  have h_lhs_lower : ENNReal.ofReal (Real.exp (1 - δ) / δ) ≤
      ∫⁻ U in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (U⁻¹ * ∫ V in Ioo 0 U, Real.log (G V))) := by
    have h_eq : ∫⁻ U in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (Real.exp (U⁻¹ * ∫ V in Ioo 0 U, Real.log (G V))) =
        ENNReal.ofReal (Real.exp (1 - δ)) *
          ∫⁻ U in Ioo (0 : ℝ) 1, ENNReal.ofReal (U ^ (δ - 1)) := by
      calc ∫⁻ U in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (Real.exp (U⁻¹ * ∫ V in Ioo 0 U, Real.log (G V)))
          = ∫⁻ U in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (Real.exp (1 - δ)) * ENNReal.ofReal (U ^ (δ - 1)) := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun U hU ↦ ?_
            have h_int_eq : ∫ V in Ioo 0 U, Real.log (G V) = ∫ V in Ioo 0 U, (δ - 1) * Real.log V :=
              setIntegral_congr_fun measurableSet_Ioo fun V hV ↦ by
                simp [G, hV.2.trans hU.2, Real.log_rpow hV.1]
            rw [h_int_eq, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le hU.1.le, integral_log]
            simp only [Real.log_zero, mul_zero, sub_zero, add_zero]
            rw [show U⁻¹ * ((δ - 1) * (U * Real.log U - U)) = (1 - δ) + Real.log U * (δ - 1) by
              field_simp [hU.1.ne']; ring, Real.exp_add, ← Real.rpow_def_of_pos hU.1,
              ENNReal.ofReal_mul (Real.exp_pos _).le]
        _ = ENNReal.ofReal (Real.exp (1 - δ)) *
              ∫⁻ U in Ioo (0 : ℝ) 1, ENNReal.ofReal (U ^ (δ - 1)) :=
            lintegral_const_mul _
              (ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const _))
    refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0))
    rw [h_eq, lintegral_Ioo_rpow_of_gt_ennreal (by linarith) zero_lt_one,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, sub_add_cancel, Real.one_rpow, one_div,
      ← div_eq_mul_inv]
  refine ⟨G, hG_meas, hG_pos, hG_log, ?_⟩
  rw [h_rhs_val]
  have hC_lt : ENNReal.ofReal C < ENNReal.ofReal (Real.exp (1 - δ) / (1 + δ)) :=
    (ENNReal.ofReal_lt_ofReal_iff (div_pos (Real.exp_pos _) (by positivity))).mpr
      (lt_of_le_of_lt (le_max_left _ _) hδ_exp)
  have h_pos : 0 < ENNReal.ofReal ((1 + δ) / δ) := ENNReal.ofReal_pos.mpr (by positivity)
  have h_prod : ENNReal.ofReal (Real.exp (1 - δ) / (1 + δ)) * ENNReal.ofReal ((1 + δ) / δ) =
      ENNReal.ofReal (Real.exp (1 - δ) / δ) := by
    rw [← ENNReal.ofReal_mul (div_pos (Real.exp_pos _) (by positivity)).le]
    congr 1; field_simp [show (1 + δ : ℝ) ≠ 0 by linarith]
  exact lt_of_lt_of_le
    ((ENNReal.mul_lt_mul_iff_left h_pos.ne' ENNReal.ofReal_ne_top).mpr hC_lt |>.trans_eq h_prod)
    h_lhs_lower

/-- **Concrete evaluation of `muckenhouptConst1D` for balanced power weights**: when
$1 < p$, $q \ne 0$, $\alpha < -1$, $\beta < p - 1$, and
$\frac{\alpha + 1}{q} + \frac{p - 1 - \beta}{p} = 0$,
$$A_{p, q}\bigl(x^\alpha, x^\beta\bigr) =
  \bigl(-(\alpha + 1)\bigr)^{-1/q} \Bigl(\frac{p - 1}{p - 1 - \beta}\Bigr)^{(p - 1)/p}.$$ -/
theorem muckenhouptConst1D_rpow {p q α β : ℝ} (hp : 1 < p)
    (hα : α < -1) (hβ : β < p - 1) (hbal : (α + 1) / q + (p - 1 - β) / p = 0) :
    muckenhouptConst1D (fun x ↦ ENNReal.ofReal (x ^ α)) (fun x ↦ ENNReal.ofReal (x ^ β)) p q =
      ENNReal.ofReal ((-(α + 1)) ^ (-(1 / q)) * ((p - 1) / (p - 1 - β)) ^ ((p - 1) / p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hα1_pos : 0 < -(α + 1) := by linarith
  have hβp_pos : 0 < p - 1 - β := by linarith
  have h_exp_v : -1 < β / (1 - p) := by rw [lt_div_iff_of_neg (sub_neg.mpr hp)]; linarith
  have h_eval : ∀ r ∈ Ioi (0 : ℝ),
      (∫⁻ s in Ioi r, ENNReal.ofReal (s ^ α)) ^ (1 / q) *
        (∫⁻ t in Ioo 0 r, (ENNReal.ofReal (t ^ β)) ^ (1 / (1 - p))) ^ ((p - 1) / p) =
      ENNReal.ofReal ((-(α + 1)) ^ (-(1 / q)) * ((p - 1) / (p - 1 - β)) ^ ((p - 1) / p)) := by
    intro r hr
    have hr_pos : 0 < r := hr
    have hu_int : ∫⁻ s in Ioi r, ENNReal.ofReal (s ^ α) =
        ENNReal.ofReal (r ^ (α + 1) / (-(α + 1))) := by
      rw [lintegral_Ioi_rpow_of_lt_ennreal hα hr_pos, neg_div, div_neg]
    have hv_int : ∫⁻ t in Ioo 0 r, (ENNReal.ofReal (t ^ β)) ^ (1 / (1 - p)) =
        ENNReal.ofReal (r ^ ((p - 1 - β) / (p - 1)) * ((p - 1) / (p - 1 - β))) := by
      rw [setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
            rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht.1 β),
              ← Real.rpow_mul ht.1.le, mul_one_div],
          lintegral_Ioo_rpow_of_gt_ennreal h_exp_v hr_pos]
      congr 1
      rw [show β / (1 - p) + 1 = (p - 1 - β) / (p - 1) by
        field_simp [show 1 - p ≠ 0 by linarith, hp1_pos.ne']; ring, div_eq_mul_inv, inv_div]
    rw [hu_int, hv_int,
      ENNReal.ofReal_rpow_of_pos (div_pos (Real.rpow_pos_of_pos hr_pos _) hα1_pos),
      ENNReal.ofReal_rpow_of_pos
        (mul_pos (Real.rpow_pos_of_pos hr_pos _) (div_pos hp1_pos hβp_pos)),
      ← ENNReal.ofReal_mul
        (Real.rpow_nonneg (div_pos (Real.rpow_pos_of_pos hr_pos _) hα1_pos).le _)]
    congr 1
    rw [div_eq_mul_inv,
      Real.mul_rpow (Real.rpow_pos_of_pos hr_pos _).le (inv_nonneg.mpr hα1_pos.le),
      Real.mul_rpow (Real.rpow_pos_of_pos hr_pos _).le (div_pos hp1_pos hβp_pos).le,
      ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hr_pos.le, ← Real.rpow_neg_one (-(α + 1)),
      ← Real.rpow_mul hα1_pos.le, neg_one_mul,
      show (p - 1 - β) / (p - 1) * ((p - 1) / p) = (p - 1 - β) / p by
        field_simp [hp1_pos.ne', hp_pos.ne'], mul_one_div]
    calc r ^ ((α + 1) / q) * (-(α + 1)) ^ (-(1 / q)) *
          (r ^ ((p - 1 - β) / p) * ((p - 1) / (p - 1 - β)) ^ ((p - 1) / p))
        = (r ^ ((α + 1) / q) * r ^ ((p - 1 - β) / p)) *
            ((-(α + 1)) ^ (-(1 / q)) * ((p - 1) / (p - 1 - β)) ^ ((p - 1) / p)) := by ring
      _ = (-(α + 1)) ^ (-(1 / q)) * ((p - 1) / (p - 1 - β)) ^ ((p - 1) / p) := by
          rw [← Real.rpow_add hr_pos, hbal, Real.rpow_zero, one_mul]
  rw [muckenhouptConst1D_apply]
  refine le_antisymm (iSup₂_le fun r hr ↦ (h_eval r hr).le)
    ((h_eval 1 zero_lt_one).symm.le.trans ?_)
  exact le_iSup₂ (f := fun r (_ : r ∈ Ioi (0 : ℝ)) ↦
    (∫⁻ s in Ioi r, ENNReal.ofReal (s ^ α)) ^ (1 / q) *
      (∫⁻ t in Ioo 0 r, (ENNReal.ofReal (t ^ β)) ^ (1 / (1 - p))) ^ ((p - 1) / p))
    (1 : ℝ) zero_lt_one

/-- **Classical 1D Hardy inequality with sharp constant $p / (p - 1)$**: specializing
`holdsTwoWeightHardy1D_of_lt_top` and `muckenhouptConst1D_rpow` to $u(x) = x^{-p}$, $v(x) = 1$,
and $q = p$ yields the sharp unweighted Hardy bound $p / (p - 1)$ for every $1 < p$. -/
theorem holdsTwoWeightHardy1D_rpow_one {p : ℝ} (hp : 1 < p) :
    HoldsTwoWeightHardy1D (fun x ↦ ENNReal.ofReal (x ^ (-p))) (fun _ ↦ 1) p p (p / (p - 1)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have h_const : muckenhouptConst1D (fun x ↦ ENNReal.ofReal (x ^ (-p))) (fun _ ↦ 1) p p =
      ENNReal.ofReal ((p - 1) ^ (-(1 / p))) := by
    have h_v1 : (fun x : ℝ ↦ ENNReal.ofReal (x ^ (0 : ℝ))) = fun _ ↦ 1 := by ext x; simp
    have h := muckenhouptConst1D_rpow hp (α := -p) (β := 0) (by linarith) (by linarith)
      (by field_simp [hp_pos.ne']; ring)
    rw [h_v1] at h
    simpa [show -(-p + 1) = p - 1 by ring, show (p - 1 - 0) = p - 1 by ring, div_self hp1_pos.ne']
      using h
  have h_hardy := holdsTwoWeightHardy1D_of_lt_top hp le_rfl
    (show Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ (-p))) from
      ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const (-p)))
    measurable_const (Eventually.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_ne_top⟩)
    (by rw [h_const]; exact ENNReal.ofReal_lt_top)
  have h_eq_const :
      (muckenhouptConst1D (fun x ↦ ENNReal.ofReal (x ^ (-p))) (fun _ ↦ 1) p p).toReal *
        (p / (p - 1)) ^ ((p - 1) / p) * p ^ (1 / p) = p / (p - 1) := by
    rw [h_const, ENNReal.toReal_ofReal (Real.rpow_nonneg hp1_pos.le _),
      Real.div_rpow hp_pos.le hp1_pos.le]
    have h_num : p ^ ((p - 1) / p) * p ^ (1 / p) = p := by
      rw [← Real.rpow_add hp_pos, show (p - 1) / p + 1 / p = 1 by field_simp [hp_pos.ne']; ring,
        Real.rpow_one]
    have h_den : (p - 1) ^ (-(1 / p)) * ((p - 1) ^ ((p - 1) / p))⁻¹ = (p - 1)⁻¹ := by
      rw [Real.rpow_neg hp1_pos.le, ← mul_inv, ← Real.rpow_add hp1_pos,
        show 1 / p + (p - 1) / p = 1 by field_simp [hp_pos.ne']; ring, Real.rpow_one]
    calc (p - 1) ^ (-(1 / p)) * (p ^ ((p - 1) / p) / (p - 1) ^ ((p - 1) / p)) * p ^ (1 / p)
        = (p ^ ((p - 1) / p) * p ^ (1 / p)) *
            ((p - 1) ^ (-(1 / p)) * ((p - 1) ^ ((p - 1) / p))⁻¹) := by
          rw [div_eq_mul_inv (p ^ ((p - 1) / p))]; ring
      _ = p / (p - 1) := by rw [h_num, h_den, div_eq_mul_inv]
  rwa [← h_eq_const]

/-- **Sharpness of Muckenhoupt finiteness**: unit weights $u \equiv 1$, $v \equiv 1$ violate the
1D two-weight Hardy inequality for every finite constant $C$ whenever $1 < p$ and $0 < q$. -/
theorem not_exists_holdsTwoWeightHardy1D_const_one {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    ¬ ∃ C : ℝ, HoldsTwoWeightHardy1D (fun _ ↦ 1) (fun _ ↦ 1) p q C := by
  rintro ⟨C, hC⟩
  have hA_le := muckenhouptConst1D_le_of_holdsTwoWeightHardy1D hp hq measurable_const
    measurable_const (Eventually.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_ne_top⟩) hC
  have h_top : muckenhouptConst1D (fun _ ↦ 1) (fun _ ↦ 1) p q = ⊤ := by
    refine top_unique ?_
    have h_val : (∫⁻ _ in Ioi (1 : ℝ), (1 : ℝ≥0∞)) ^ (1 / q) *
        (∫⁻ _ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) ^ (1 / (1 - p))) ^ ((p - 1) / p) = ⊤ := by
      rw [setLIntegral_const, Real.volume_Ioi, one_mul, ENNReal.one_rpow, setLIntegral_const,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul, ENNReal.one_rpow, mul_one,
        ENNReal.top_rpow_of_pos (by positivity)]
    rw [← h_val, muckenhouptConst1D_apply]
    exact le_iSup₂ (f := fun r (_ : r ∈ Ioi (0 : ℝ)) ↦
      (∫⁻ _ in Ioi r, (1 : ℝ≥0∞)) ^ (1 / q) *
        (∫⁻ _ in Ioo 0 r, (1 : ℝ≥0∞) ^ (1 / (1 - p))) ^ ((p - 1) / p)) (1 : ℝ) zero_lt_one
  exact (h_top ▸ hA_le).not_gt ENNReal.ofReal_lt_top

end Witnesses

end MeasureTheory
