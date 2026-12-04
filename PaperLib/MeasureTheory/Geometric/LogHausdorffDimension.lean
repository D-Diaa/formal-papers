module

public import PaperLib.MeasureTheory.Geometric.GaugeHausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Logarithmic Hausdorff Gauge, Measure, and Dimension

Logarithmic gauge functions $\varphi_t(x) = (\log(1/x))^{-t}$ ($0 < x \le e^{-1}$, extended by
$e\,x$ outside $(0, e^{-1}]$), the associated Carathéodory--Hausdorff measures
$\mathcal{H}^{\varphi_t}$ (`MeasureTheory.logHausdorffMeasure`), and the logarithmic Hausdorff
dimension $\dim_{\mathrm{H}}^{\log}$ (`MeasureTheory.logDimH`) on arbitrary extended metric spaces.

## Main declarations

- `MeasureTheory.logHausdorffGauge`, `MeasureTheory.logHausdorffGauge_def`,
  `MeasureTheory.logHausdorffGauge_zero`, `MeasureTheory.logHausdorffGauge_of_nonpos`,
  `MeasureTheory.logHausdorffGauge_of_pos_le`, `MeasureTheory.logHausdorffGauge_of_gt`,
  `MeasureTheory.logHausdorffGauge_exp_neg_one`, `MeasureTheory.logHausdorffGauge_pos`,
  `MeasureTheory.logHausdorffGauge_nonneg`
- `MeasureTheory.strictMonoOn_logHausdorffGauge_Ici`,
  `MeasureTheory.monotoneOn_logHausdorffGauge_Ici`,
  `MeasureTheory.monotoneOn_logHausdorffGauge`,
  `MeasureTheory.continuousOn_logHausdorffGauge_Ici`,
  `MeasureTheory.isDimensionFunction_logHausdorffGauge`,
  `MeasureTheory.tendsto_logHausdorffGauge_div_zero`,
  `MeasureTheory.tendsto_rpow_div_logHausdorffGauge_zero`
- `MeasureTheory.logHausdorffMeasure`, `MeasureTheory.logHausdorffMeasure_def`,
  `MeasureTheory.logHausdorffMeasure_apply`,
  `MeasureTheory.logHausdorffMeasure_eq_zero_of_lt`,
  `MeasureTheory.logHausdorffMeasure_eq_top_of_lt`,
  `MeasureTheory.gaugeHausdorffMeasure_singleton`,
  `MeasureTheory.logHausdorffMeasure_singleton`
- `MeasureTheory.logDimH`, `MeasureTheory.logDimH_def`,
  `MeasureTheory.logHausdorffMeasure_of_lt_logDimH`,
  `MeasureTheory.logDimH_le_of_logHausdorffMeasure_ne_top`,
  `MeasureTheory.logHausdorffMeasure_of_logDimH_lt`,
  `MeasureTheory.le_logDimH_of_logHausdorffMeasure_ne_zero`,
  `MeasureTheory.eq_logDimH_of_forall_lt_gt`, `MeasureTheory.logDimH_le_iff`
- `MeasureTheory.logDimH_mono`, `MeasureTheory.logDimH_empty`,
  `MeasureTheory.logDimH_singleton`, `Set.Subsingleton.logDimH_zero`,
  `Set.Countable.logDimH_zero`, `MeasureTheory.logDimH_union`,
  `MeasureTheory.logDimH_iUnion`, `MeasureTheory.dimH_eq_zero_of_logDimH_lt_top`
- `Isometry.gaugeHausdorffMeasure_image`, `Isometry.logDimH_image`,
  `MeasureTheory.logDimH_range_natCast_eq_zero`, `MeasureTheory.logDimH_Icc_zero_one_eq_top`
-/

@[expose] public section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Logarithmic Hausdorff Gauge and Asymptotic Comparisons -/

section LogHausdorffGauge

/-- The *logarithmic Hausdorff gauge* $\varphi_t : \mathbb{R} \to \mathbb{R}$ of parameter
$t \in \mathbb{R}$, given by $1 / (\log(1 / x))^t$ on $(0, e^{-1}]$ and extended continuously and
linearly by $e\,x$ outside $(0, e^{-1}]$. -/
noncomputable def logHausdorffGauge (t : ℝ) (x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ Real.exp (-1) then 1 / (Real.log (1 / x)) ^ t else Real.exp 1 * x

/-- Definitional unfolding of `MeasureTheory.logHausdorffGauge`. -/
theorem logHausdorffGauge_def (t x : ℝ) :
    logHausdorffGauge t x =
      if 0 < x ∧ x ≤ Real.exp (-1) then 1 / (Real.log (1 / x)) ^ t else Real.exp 1 * x := rfl

/-- Evaluation of `MeasureTheory.logHausdorffGauge` at $0$. -/
@[simp, grind =]
theorem logHausdorffGauge_zero (t : ℝ) : logHausdorffGauge t 0 = 0 := by
  simp [logHausdorffGauge_def]

/-- For $x \le 0$, `logHausdorffGauge t x` equals $e\,x$. -/
theorem logHausdorffGauge_of_nonpos {t x : ℝ} (hx : x ≤ 0) :
    logHausdorffGauge t x = Real.exp 1 * x := by
  rw [logHausdorffGauge_def, ite_eq_right_iff.mpr fun h ↦ (h.1.not_ge hx).elim]

/-- On $(0, e^{-1}]$, `logHausdorffGauge t x` equals $1 / (\log(1 / x))^t$. -/
theorem logHausdorffGauge_of_pos_le {t x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ Real.exp (-1)) :
    logHausdorffGauge t x = 1 / (Real.log (1 / x)) ^ t := by
  rw [logHausdorffGauge_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨hx₀, hx₁⟩).elim]

/-- For $x > e^{-1}$, `logHausdorffGauge t x` equals $e\,x$. -/
theorem logHausdorffGauge_of_gt {t x : ℝ} (hx : Real.exp (-1) < x) :
    logHausdorffGauge t x = Real.exp 1 * x := by
  rw [logHausdorffGauge_def, ite_eq_right_iff.mpr fun h ↦ (h.2.not_gt hx).elim]

/-- At the transition point $x = e^{-1}$, `logHausdorffGauge t (e^{-1}) = 1`. -/
@[simp, grind =]
theorem logHausdorffGauge_exp_neg_one (t : ℝ) :
    logHausdorffGauge t (Real.exp (-1)) = 1 := by
  rw [logHausdorffGauge_of_pos_le (Real.exp_pos (-1)) le_rfl]
  simp [Real.exp_neg]

/-- On $[e^{-1}, \infty)$, `logHausdorffGauge t x` coincides with $e\,x$. -/
theorem logHausdorffGauge_of_ge {t x : ℝ} (hx : Real.exp (-1) ≤ x) :
    logHausdorffGauge t x = Real.exp 1 * x := by
  rcases hx.eq_or_lt with rfl | hlt
  · rw [logHausdorffGauge_exp_neg_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · exact logHausdorffGauge_of_gt hlt

private lemma one_le_log_one_div_of_pos_le {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ Real.exp (-1)) :
    1 ≤ Real.log (1 / x) := by
  have hexp_le : Real.exp 1 ≤ 1 / x := by
    rw [le_div_iff₀ hx₀]
    calc Real.exp 1 * x ≤ Real.exp 1 * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left hx₁ (Real.exp_pos 1).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_le

private lemma strictMonoOn_logHausdorffGauge_Ioc {t : ℝ} (ht : 0 < t) :
    StrictMonoOn (logHausdorffGauge t) (Set.Ioc 0 (Real.exp (-1))) := by
  intro a ⟨ha₀, ha₁⟩ b ⟨hb₀, hb₁⟩ hab
  rw [logHausdorffGauge_of_pos_le ha₀ ha₁, logHausdorffGauge_of_pos_le hb₀ hb₁]
  have hlog_b_pos : 0 < Real.log (1 / b) :=
    zero_lt_one.trans_le (one_le_log_one_div_of_pos_le hb₀ hb₁)
  have hlog_lt : Real.log (1 / b) < Real.log (1 / a) :=
    Real.log_lt_log (one_div_pos.mpr hb₀) (one_div_lt_one_div_of_lt ha₀ hab)
  have hrpow_lt : (Real.log (1 / b)) ^ t < (Real.log (1 / a)) ^ t :=
    Real.rpow_lt_rpow hlog_b_pos.le hlog_lt ht
  exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hlog_b_pos t) hrpow_lt

/-- For $t > 0$, `logHausdorffGauge t` is strictly monotone on $[0, \infty)$. -/
theorem strictMonoOn_logHausdorffGauge_Ici {t : ℝ} (ht : 0 < t) :
    StrictMonoOn (logHausdorffGauge t) (Set.Ici 0) := by
  intro a (ha : 0 ≤ a) b (_ : 0 ≤ b) hab
  have hb₀ : 0 < b := ha.trans_lt hab
  by_cases hb₁ : b ≤ Real.exp (-1)
  · rcases ha.eq_or_lt with rfl | ha₀
    · rw [logHausdorffGauge_zero, logHausdorffGauge_of_pos_le hb₀ hb₁]
      exact one_div_pos.mpr (Real.rpow_pos_of_pos
        (zero_lt_one.trans_le (one_le_log_one_div_of_pos_le hb₀ hb₁)) t)
    · exact strictMonoOn_logHausdorffGauge_Ioc ht ⟨ha₀, hab.le.trans hb₁⟩ ⟨hb₀, hb₁⟩ hab
  · push Not at hb₁
    have hgb : 1 < logHausdorffGauge t b := by
      rw [logHausdorffGauge_of_gt hb₁]
      calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ < Real.exp 1 * b := mul_lt_mul_of_pos_left hb₁ (Real.exp_pos 1)
    by_cases ha₁ : a ≤ Real.exp (-1)
    · rcases ha.eq_or_lt with rfl | ha₀
      · rw [logHausdorffGauge_zero]; exact zero_lt_one.trans hgb
      · have hga_le : logHausdorffGauge t a ≤ 1 := by
          rcases ha₁.eq_or_lt with rfl | ha_lt
          · rw [logHausdorffGauge_exp_neg_one]
          · rw [← logHausdorffGauge_exp_neg_one t]
            exact (strictMonoOn_logHausdorffGauge_Ioc ht ⟨ha₀, ha_lt.le⟩
              ⟨Real.exp_pos (-1), le_rfl⟩ ha_lt).le
        exact hga_le.trans_lt hgb
    · push Not at ha₁
      rw [logHausdorffGauge_of_gt ha₁, logHausdorffGauge_of_gt hb₁]
      exact mul_lt_mul_of_pos_left hab (Real.exp_pos 1)

/-- For $t > 0$, `logHausdorffGauge t` is monotone on $[0, \infty)$. -/
theorem monotoneOn_logHausdorffGauge_Ici {t : ℝ} (ht : 0 < t) :
    MonotoneOn (logHausdorffGauge t) (Set.Ici 0) :=
  (strictMonoOn_logHausdorffGauge_Ici ht).monotoneOn

/-- For $t > 0$, `logHausdorffGauge t` is monotone on $(0, \infty)$. -/
theorem monotoneOn_logHausdorffGauge {t : ℝ} (ht : 0 < t) :
    MonotoneOn (logHausdorffGauge t) (Set.Ioi 0) :=
  (monotoneOn_logHausdorffGauge_Ici ht).mono Set.Ioi_subset_Ici_self

/-- For $t > 0$ and $x > 0$, `logHausdorffGauge t x` is strictly positive. -/
theorem logHausdorffGauge_pos {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    0 < logHausdorffGauge t x := by
  simpa only [logHausdorffGauge_zero] using
    strictMonoOn_logHausdorffGauge_Ici ht (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.le hx

/-- For $t > 0$ and $x \ge 0$, `logHausdorffGauge t x` is nonnegative. -/
theorem logHausdorffGauge_nonneg {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    0 ≤ logHausdorffGauge t x := by
  simpa only [logHausdorffGauge_zero] using
    monotoneOn_logHausdorffGauge_Ici ht (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx

/-- For $t > 0$, `logHausdorffGauge t x` tends to $0$ as $x \to 0^+$. -/
theorem tendsto_logHausdorffGauge_zero {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (logHausdorffGauge t) (𝓝[>] 0) (𝓝 0) := by
  have hu : Filter.Tendsto (fun x : ℝ ↦ Real.log (1 / x)) (𝓝[>] 0) atTop := by
    simp_rw [one_div]; exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hlog_u : Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log (1 / x)) * (-t)) (𝓝[>] 0) atBot :=
    (Real.tendsto_log_atTop.comp hu).atTop_mul_const_of_neg (neg_lt_zero.mpr ht)
  refine (Real.tendsto_exp_atBot.comp hlog_u).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with x ⟨hx₀, hx₁⟩
  have hlog_pos : 0 < Real.log (1 / x) :=
    zero_lt_one.trans_le (one_le_log_one_div_of_pos_le hx₀ hx₁.le)
  rw [Function.comp_apply, logHausdorffGauge_of_pos_le hx₀ hx₁.le, ← Real.rpow_def_of_pos hlog_pos,
    Real.rpow_neg hlog_pos.le]
  simp only [one_div]

/-- For $t > 0$, `logHausdorffGauge t` is continuous on $[0, \infty)$. -/
theorem continuousOn_logHausdorffGauge_Ici {t : ℝ} (ht : 0 < t) :
    ContinuousOn (logHausdorffGauge t) (Set.Ici 0) := by
  have hIcc : ContinuousOn (logHausdorffGauge t) (Set.Icc 0 (Real.exp (-1))) := by
    intro x ⟨hx₀, hx₁⟩
    rcases hx₀.eq_or_lt with rfl | hx_pos
    · have hc_Ioi : ContinuousWithinAt (logHausdorffGauge t) (Set.Ioi 0) 0 := by
        simpa only [ContinuousWithinAt, logHausdorffGauge_zero] using
          tendsto_logHausdorffGauge_zero ht
      have hins : Set.Icc (0 : ℝ) (Real.exp (-1)) = insert 0 (Set.Ioc 0 (Real.exp (-1))) := by
        ext y; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_Ioc]
        exact ⟨fun ⟨h0, h1⟩ ↦ h0.eq_or_lt.imp Eq.symm (fun h ↦ ⟨h, h1⟩),
          by rintro (rfl | ⟨h0, h1⟩); exacts [⟨le_rfl, (Real.exp_pos (-1)).le⟩, ⟨h0.le, h1⟩]⟩
      rw [hins, continuousWithinAt_insert_self]
      exact hc_Ioi.mono Set.Ioc_subset_Ioi_self
    · have hlog_pos : 0 < Real.log (1 / x) :=
        zero_lt_one.trans_le (one_le_log_one_div_of_pos_le hx_pos hx₁)
      have hcat : ContinuousAt (fun y : ℝ ↦ 1 / (Real.log (1 / y)) ^ t) x := by
        have hc1 : ContinuousAt (fun y : ℝ ↦ 1 / y) x :=
          continuousAt_const.div continuousAt_id hx_pos.ne'
        have hc2 : ContinuousAt (fun y : ℝ ↦ Real.log (1 / y)) x :=
          (Real.continuousAt_log (one_div_pos.mpr hx_pos).ne').comp hc1
        have hc3 : ContinuousAt (fun y : ℝ ↦ (Real.log (1 / y)) ^ t) x :=
          hc2.rpow_const (Or.inl hlog_pos.ne')
        exact continuousAt_const.div hc3 (Real.rpow_pos_of_pos hlog_pos t).ne'
      refine hcat.continuousWithinAt.congr_of_eventuallyEq ?_
        (logHausdorffGauge_of_pos_le hx_pos hx₁)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx_pos), self_mem_nhdsWithin]
        with y hy_pos hy_mem
      exact logHausdorffGauge_of_pos_le hy_pos hy_mem.2
  have hIci : ContinuousOn (logHausdorffGauge t) (Set.Ici (Real.exp (-1))) :=
    ((continuous_const.mul continuous_id).continuousOn).congr fun _ hx ↦ logHausdorffGauge_of_ge hx
  rw [← Set.Icc_union_Ici_eq_Ici (Real.exp_pos (-1)).le]
  exact hIcc.union_of_isClosed hIci isClosed_Icc isClosed_Ici

/-- For every $t > 0$, `logHausdorffGauge t` is a dimension function. -/
theorem isDimensionFunction_logHausdorffGauge {t : ℝ} (ht : 0 < t) :
    IsDimensionFunction (logHausdorffGauge t) :=
  isDimensionFunction_iff.mpr ⟨monotoneOn_logHausdorffGauge ht,
    (continuousOn_logHausdorffGauge_Ici ht).mono Set.Ioi_subset_Ici_self,
    fun _ hx ↦ logHausdorffGauge_pos ht hx, tendsto_logHausdorffGauge_zero ht⟩

/-- For $0 < t_1 < t_2$, the ratio $\varphi_{t_2}(x) / \varphi_{t_1}(x)$ tends to $0$ as
$x \to 0^+$. -/
theorem tendsto_logHausdorffGauge_div_zero {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) :
    Filter.Tendsto (fun x : ℝ ↦ logHausdorffGauge t₂ x / logHausdorffGauge t₁ x)
      (𝓝[>] 0) (𝓝 0) := by
  refine (isDimensionFunction_logHausdorffGauge (sub_pos.mpr ht₁₂)).tendsto_zero.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with x ⟨hx₀, hx₁⟩
  have hlog_pos : 0 < Real.log (1 / x) :=
    zero_lt_one.trans_le (one_le_log_one_div_of_pos_le hx₀ hx₁.le)
  have hmul : logHausdorffGauge t₂ x =
      logHausdorffGauge t₁ x * logHausdorffGauge (t₂ - t₁) x := by
    rw [logHausdorffGauge_of_pos_le hx₀ hx₁.le, logHausdorffGauge_of_pos_le hx₀ hx₁.le,
      logHausdorffGauge_of_pos_le hx₀ hx₁.le, one_div_mul_one_div, ← Real.rpow_add hlog_pos,
      add_sub_cancel]
  exact (eq_div_iff (logHausdorffGauge_pos ht₁ hx₀).ne').mpr (by rw [hmul, mul_comm])

/-- Every positive power $x^{t_2}$ ($t_2 > 0$) vanishes faster than every logarithmic gauge
$\varphi_{t_1}(x)$ ($t_1 > 0$) as $x \to 0^+$. -/
theorem tendsto_rpow_div_logHausdorffGauge_zero {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    Filter.Tendsto (fun x : ℝ ↦ x ^ t₂ / logHausdorffGauge t₁ x) (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := t₂ / (2 * t₁)
  have hc : 0 < c := div_pos ht₂ (mul_pos zero_lt_two ht₁)
  have hup : Filter.Tendsto (fun x : ℝ ↦ c ^ (-t₁) * x ^ (t₂ / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (isDimensionFunction_rpow (half_pos ht₂)).tendsto_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact div_nonneg (Real.rpow_nonneg hx.le t₂) (logHausdorffGauge_pos ht₁ hx).le
  · filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with x ⟨hx₀, hx₁⟩
    have hlog_pos : 0 < Real.log (1 / x) :=
      zero_lt_one.trans_le (one_le_log_one_div_of_pos_le hx₀ hx₁.le)
    have hlog_le : Real.log (1 / x) ≤ c⁻¹ * x ^ (-c) := by
      have h1 : c * Real.log (1 / x) ≤ (1 / x) ^ c := by
        have hrp : 0 ≤ (1 / x) ^ c := Real.rpow_nonneg (one_div_pos.mpr hx₀).le c
        have hlog_rp : Real.log ((1 / x) ^ c) = c * Real.log (1 / x) :=
          Real.log_rpow (one_div_pos.mpr hx₀) c
        exact hlog_rp ▸ Real.log_le_self hrp
      have h2 : (1 / x) ^ c = x ^ (-c) := by
        rw [one_div, Real.inv_rpow hx₀.le, Real.rpow_neg hx₀.le]
      rw [h2] at h1
      calc Real.log (1 / x) = c⁻¹ * (c * Real.log (1 / x)) := by field_simp
        _ ≤ c⁻¹ * x ^ (-c) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
    have hrpow_le : (Real.log (1 / x)) ^ t₁ ≤ c ^ (-t₁) * x ^ (-(t₂ / 2)) := by
      calc (Real.log (1 / x)) ^ t₁
          ≤ (c⁻¹ * x ^ (-c)) ^ t₁ := Real.rpow_le_rpow hlog_pos.le hlog_le ht₁.le
        _ = (c⁻¹) ^ t₁ * (x ^ (-c)) ^ t₁ :=
            Real.mul_rpow (inv_nonneg.mpr hc.le) (Real.rpow_nonneg hx₀.le _)
        _ = c ^ (-t₁) * x ^ (-(t₂ / 2)) := by
            rw [Real.inv_rpow hc.le, Real.rpow_neg hc.le, ← Real.rpow_mul hx₀.le]
            congr 2
            have : -c * t₁ = -(t₂ / 2) := by
              dsimp [c]; field_simp
            exact this
    rw [logHausdorffGauge_of_pos_le hx₀ hx₁.le, one_div, div_inv_eq_mul]
    calc x ^ t₂ * (Real.log (1 / x)) ^ t₁
        ≤ x ^ t₂ * (c ^ (-t₁) * x ^ (-(t₂ / 2))) :=
          mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hx₀.le t₂)
      _ = c ^ (-t₁) * (x ^ t₂ * x ^ (-(t₂ / 2))) := by ring
      _ = c ^ (-t₁) * x ^ (t₂ / 2) := by
          rw [← Real.rpow_add hx₀]; congr 2; ring

end LogHausdorffGauge

/-! ### Logarithmic Hausdorff Measure and Dimension -/

section LogHausdorffMeasure

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The *logarithmic Hausdorff measure* $\mathcal{H}^{\varphi_t}$ of parameter $t \in \mathbb{R}$
on a Borel extended metric space $X$, defined as `gaugeHausdorffMeasure (logHausdorffGauge t)`. -/
noncomputable def logHausdorffMeasure (t : ℝ) : Measure X :=
  gaugeHausdorffMeasure (logHausdorffGauge t)

/-- Definitional unfolding of `MeasureTheory.logHausdorffMeasure`. -/
theorem logHausdorffMeasure_def (t : ℝ) :
    (logHausdorffMeasure t : Measure X) = gaugeHausdorffMeasure (logHausdorffGauge t) := rfl

/-- Explicit Carathéodory covering formula for `MeasureTheory.logHausdorffMeasure`. -/
theorem logHausdorffMeasure_apply (t : ℝ) (s : Set X) :
    logHausdorffMeasure t s =
      ⨆ (r : ℝ≥0∞) (_ : 0 < r),
        ⨅ (u : ℕ → Set X) (_ : s ⊆ ⋃ n, u n) (_ : ∀ n, Metric.ediam (u n) ≤ r),
          ∑' n, ⨆ _ : (u n).Nonempty, gaugeWeight (logHausdorffGauge t) (Metric.ediam (u n)) :=
  gaugeHausdorffMeasure_apply (logHausdorffGauge t) s

/-- If $0 < t_1 < t_2$ and $\mathcal{H}^{\varphi_{t_1}}(s) < \infty$, then
$\mathcal{H}^{\varphi_{t_2}}(s) = 0$. -/
theorem logHausdorffMeasure_eq_zero_of_lt {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht : t₁ < t₂)
    {s : Set X} (hs : logHausdorffMeasure t₁ s < ⊤) :
    logHausdorffMeasure t₂ s = 0 := by
  have hg : ∀ᶠ r in 𝓝[>] 0, 0 < logHausdorffGauge t₁ r := by
    filter_upwards [self_mem_nhdsWithin] with r hr using logHausdorffGauge_pos ht₁ hr
  exact gaugeHausdorffMeasure_eq_zero_of_tendsto_div_zero hg
    (tendsto_logHausdorffGauge_div_zero ht₁ ht) hs

/-- If $0 < t_1 < t_2$ and $\mathcal{H}^{\varphi_{t_2}}(s) \ne 0$, then
$\mathcal{H}^{\varphi_{t_1}}(s) = \infty$. -/
theorem logHausdorffMeasure_eq_top_of_lt {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht : t₁ < t₂)
    {s : Set X} (hs : logHausdorffMeasure t₂ s ≠ 0) :
    logHausdorffMeasure t₁ s = ⊤ := by
  by_contra hne
  exact hs (logHausdorffMeasure_eq_zero_of_lt ht₁ ht (lt_top_iff_ne_top.mpr hne))

/-- Every singleton has gauge Hausdorff measure $0$ for any gauge
$f : \mathbb{R} \to \mathbb{R}$. -/
@[simp]
theorem gaugeHausdorffMeasure_singleton (f : ℝ → ℝ) (x : X) :
    gaugeHausdorffMeasure f ({x} : Set X) = 0 := by
  rw [← nonpos_iff_eq_zero, gaugeHausdorffMeasure_apply]
  refine iSup₂_le fun r _ ↦ iInf₂_le_of_le (fun _ ↦ {x})
    (subset_iUnion (fun _ : ℕ ↦ ({x} : Set X)) 0) <| iInf_le_of_le (fun _ ↦ ?_) ?_
  · simp
  · simp

/-- Every singleton has logarithmic Hausdorff measure $0$. -/
@[simp]
theorem logHausdorffMeasure_singleton (t : ℝ) (x : X) :
    logHausdorffMeasure t ({x} : Set X) = 0 :=
  gaugeHausdorffMeasure_singleton (logHausdorffGauge t) x

end LogHausdorffMeasure

section LogHausdorffDimension

/-- The *logarithmic Hausdorff dimension* $\dim_{\mathrm{H}}^{\log}(s) \in [0, \infty]$ of a subset
$s$ of an extended metric space $X$, defined with respect to the Borel $\sigma$-algebra of $X$ as
$\sup\{t \in \mathbb{R}_{\ge 0} : t > 0 \wedge \mathcal{H}^{\varphi_t}(s) = \infty\}$. -/
@[irreducible] noncomputable def logDimH {X : Type*} [EMetricSpace X] (s : Set X) : ℝ≥0∞ := by
  borelize X
  exact ⨆ (t : ℝ≥0) (_ : 0 < t) (_ : @logHausdorffMeasure X _ _ ⟨rfl⟩ (t : ℝ) s = ⊤), (t : ℝ≥0∞)

section Measurable

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Unfold `MeasureTheory.logDimH` using the ambient Borel measurable space on $X$. -/
theorem logDimH_def (s : Set X) :
    logDimH s = ⨆ (t : ℝ≥0) (_ : 0 < t) (_ : logHausdorffMeasure (t : ℝ) s = ⊤), (t : ℝ≥0∞) := by
  borelize X; rw [logDimH]

/-- If $t > 0$ and $\mathcal{H}^{\varphi_t}(s) = \infty$, then
$t \le \dim_{\mathrm{H}}^{\log}(s)$. -/
theorem le_logDimH_of_logHausdorffMeasure_eq_top {s : Set X} {t : ℝ≥0} (ht : 0 < t)
    (h : logHausdorffMeasure (t : ℝ) s = ⊤) : (t : ℝ≥0∞) ≤ logDimH s := by
  rw [logDimH_def]
  exact le_iSup₂_of_le t ht (le_iSup_of_le h le_rfl)

/-- If $0 < t < \dim_{\mathrm{H}}^{\log}(s)$, then $\mathcal{H}^{\varphi_t}(s) = \infty$. -/
theorem logHausdorffMeasure_of_lt_logDimH {s : Set X} {t : ℝ≥0} (ht : 0 < t)
    (h : (t : ℝ≥0∞) < logDimH s) : logHausdorffMeasure (t : ℝ) s = ⊤ := by
  rw [logDimH_def] at h
  simp only [lt_iSup_iff] at h
  rcases h with ⟨t', ht', hm, htt'⟩
  have htt'_real : (t : ℝ) < (t' : ℝ) := by exact_mod_cast ENNReal.coe_lt_coe.mp htt'
  exact logHausdorffMeasure_eq_top_of_lt (NNReal.coe_pos.mpr ht) htt'_real (by simp [hm])

/-- If $t > 0$ and $\mathcal{H}^{\varphi_t}(s) \ne \infty$, then
$\dim_{\mathrm{H}}^{\log}(s) \le t$. -/
theorem logDimH_le_of_logHausdorffMeasure_ne_top {s : Set X} {t : ℝ≥0} (ht : 0 < t)
    (h : logHausdorffMeasure (t : ℝ) s ≠ ⊤) : logDimH s ≤ t :=
  le_of_not_gt fun hlt ↦ h (logHausdorffMeasure_of_lt_logDimH ht hlt)

/-- If $t > 0$ and $\mathcal{H}^{\varphi_t}(s) \ne 0$, then $t \le \dim_{\mathrm{H}}^{\log}(s)$. -/
theorem le_logDimH_of_logHausdorffMeasure_ne_zero {s : Set X} {t : ℝ≥0} (ht : 0 < t)
    (h : logHausdorffMeasure (t : ℝ) s ≠ 0) : (t : ℝ≥0∞) ≤ logDimH s := by
  let u : ℕ → ℝ≥0 := fun n ↦ t * ((n : ℝ≥0) + 1) / ((n : ℝ≥0) + 2)
  have hu_pos : ∀ n, 0 < u n := fun n ↦
    div_pos (mul_pos ht (by positivity)) (by positivity)
  have hu_lt : ∀ n, (u n : ℝ) < (t : ℝ) := fun n ↦ by
    dsimp [u]
    push_cast
    rw [div_lt_iff₀ (by positivity)]
    have ht_real : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
    linarith
  have hu_le : ∀ n, (u n : ℝ≥0∞) ≤ logDimH s := fun n ↦
    le_logDimH_of_logHausdorffMeasure_eq_top (hu_pos n)
      (logHausdorffMeasure_eq_top_of_lt (NNReal.coe_pos.mpr (hu_pos n)) (hu_lt n) h)
  have htend_real : Filter.Tendsto (fun n : ℕ ↦ (t : ℝ) * (1 - ((n : ℝ) + 2)⁻¹)) atTop
      (𝓝 ((t : ℝ) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  rw [sub_zero, mul_one] at htend_real
  have htend_u : Filter.Tendsto (fun n : ℕ ↦ (u n : ℝ≥0∞)) atTop (𝓝 (t : ℝ≥0∞)) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    refine (ENNReal.tendsto_ofReal htend_real).congr fun n ↦ ?_
    have hsub_nn : (0 : ℝ) ≤ 1 - ((n : ℝ) + 2)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
    rw [ENNReal.ofReal_eq_coe_nnreal (mul_nonneg t.coe_nonneg hsub_nn)]
    congr 1
    ext
    dsimp [u]
    push_cast
    field_simp
    ring
  exact le_of_tendsto htend_u (Eventually.of_forall hu_le)

/-- If $\dim_{\mathrm{H}}^{\log}(s) < t$, then $\mathcal{H}^{\varphi_t}(s) = 0$. -/
theorem logHausdorffMeasure_of_logDimH_lt {s : Set X} {t : ℝ≥0}
    (h : logDimH s < t) : logHausdorffMeasure (t : ℝ) s = 0 := by
  have ht : 0 < t := ENNReal.coe_pos.mp (zero_le.trans_lt h)
  by_contra hne
  exact h.not_ge (le_logDimH_of_logHausdorffMeasure_ne_zero ht hne)

/-- Upper-bound characterization: $\dim_{\mathrm{H}}^{\log}(s) \le d$ if and only if
$\mathcal{H}^{\varphi_t}(s) = 0$ for every $t \in \mathbb{R}_{\ge 0}$ with $d < t$. -/
theorem logDimH_le_iff {s : Set X} {d : ℝ≥0∞} :
    logDimH s ≤ d ↔ ∀ t : ℝ≥0, d < t → logHausdorffMeasure (t : ℝ) s = 0 := by
  refine ⟨fun hle t hdt ↦ logHausdorffMeasure_of_logDimH_lt (hle.trans_lt hdt), fun h ↦ ?_⟩
  by_contra! hlt
  obtain ⟨x, hdx, hx_lt⟩ := exists_between hlt
  have hx_ne_top : x ≠ ⊤ := (hx_lt.trans_le le_top).ne
  let t : ℝ≥0 := x.toNNReal
  have ht_eq : (t : ℝ≥0∞) = x := ENNReal.coe_toNNReal hx_ne_top
  have ht_pos : 0 < t := ENNReal.coe_pos.mp (ht_eq.symm ▸ zero_le.trans_lt hdx)
  have htop : logHausdorffMeasure (t : ℝ) s = ⊤ :=
    logHausdorffMeasure_of_lt_logDimH ht_pos (ht_eq.symm ▸ hx_lt)
  have hzero : logHausdorffMeasure (t : ℝ) s = 0 := h t (ht_eq.symm ▸ hdx)
  exact ENNReal.top_ne_zero (htop.symm.trans hzero)

/-- Uniqueness of the critical logarithmic Hausdorff exponent: if $\mathcal{H}^{\varphi_t}(s) =
\infty$ for all $0 < t < d$ and $\mathcal{H}^{\varphi_t}(s) = 0$ for all $t > d$, then
$\dim_{\mathrm{H}}^{\log}(s) = d$. -/
theorem eq_logDimH_of_forall_lt_gt {s : Set X} {d : ℝ≥0∞}
    (hlt : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < d → logHausdorffMeasure (t : ℝ) s = ⊤)
    (hgt : ∀ t : ℝ≥0, d < (t : ℝ≥0∞) → logHausdorffMeasure (t : ℝ) s = 0) :
    logDimH s = d := by
  refine le_antisymm (logDimH_le_iff.mpr hgt) ?_
  by_contra! hlt_d
  obtain ⟨x, hsx, hxd⟩ := exists_between hlt_d
  have hx_ne_top : x ≠ ⊤ := (hxd.trans_le le_top).ne
  let t : ℝ≥0 := x.toNNReal
  have ht_eq : (t : ℝ≥0∞) = x := ENNReal.coe_toNNReal hx_ne_top
  have ht_pos : 0 < t := ENNReal.coe_pos.mp (ht_eq.symm ▸ zero_le.trans_lt hsx)
  have htop : logHausdorffMeasure (t : ℝ) s = ⊤ := hlt t ht_pos (ht_eq.symm ▸ hxd)
  have hzero : logHausdorffMeasure (t : ℝ) s = 0 :=
    logHausdorffMeasure_of_logDimH_lt (ht_eq.symm ▸ hsx)
  exact ENNReal.top_ne_zero (htop.symm.trans hzero)

end Measurable

variable {X : Type*} [EMetricSpace X]

/-- Monotonicity of logarithmic Hausdorff dimension with respect to set inclusion. -/
@[gcongr, mono]
theorem logDimH_mono {s u : Set X} (h : s ⊆ u) : logDimH s ≤ logDimH u := by
  borelize X
  rw [logDimH_le_iff]
  exact fun t ht ↦ measure_mono_null h (logHausdorffMeasure_of_logDimH_lt ht)

/-- Every countable subset of an extended metric space has logarithmic Hausdorff dimension $0$. -/
theorem _root_.Set.Countable.logDimH_zero {s : Set X} (hs : s.Countable) : logDimH s = 0 := by
  borelize X
  rw [← nonpos_iff_eq_zero, logDimH_le_iff]
  intro t _
  have : NullSingletonClass (logHausdorffMeasure (t : ℝ) : Measure X) :=
    ⟨logHausdorffMeasure_singleton (t : ℝ)⟩
  exact hs.measure_zero _

/-- Every subsingleton subset of an extended metric space has logarithmic Hausdorff dimension
$0$. -/
theorem _root_.Set.Subsingleton.logDimH_zero {s : Set X} (hs : s.Subsingleton) :
    logDimH s = 0 :=
  hs.countable.logDimH_zero

/-- The empty set has logarithmic Hausdorff dimension $0$. -/
@[simp, grind =]
theorem logDimH_empty : logDimH (∅ : Set X) = 0 :=
  subsingleton_empty.logDimH_zero

/-- Every singleton has logarithmic Hausdorff dimension $0$. -/
@[simp, grind =]
theorem logDimH_singleton (x : X) : logDimH ({x} : Set X) = 0 :=
  subsingleton_singleton.logDimH_zero

/-- Countable union stability of logarithmic Hausdorff dimension. -/
@[simp, grind =]
theorem logDimH_iUnion {ι : Sort*} [Countable ι] (s : ι → Set X) :
    logDimH (⋃ i, s i) = ⨆ i, logDimH (s i) := by
  borelize X
  refine le_antisymm ?_ (iSup_le fun i ↦ logDimH_mono (subset_iUnion s i))
  rw [logDimH_le_iff]
  intro t ht
  exact measure_iUnion_null fun i ↦
    logHausdorffMeasure_of_logDimH_lt ((le_iSup (fun j ↦ logDimH (s j)) i).trans_lt ht)

/-- The logarithmic Hausdorff dimension of a binary union equals the maximum of the two
logarithmic Hausdorff dimensions. -/
@[simp, grind =]
theorem logDimH_union (s u : Set X) : logDimH (s ∪ u) = max (logDimH s) (logDimH u) := by
  rw [union_eq_iUnion, logDimH_iUnion, iSup_bool_eq, cond, cond]

/-- Any set of finite logarithmic Hausdorff dimension has classical Hausdorff dimension $0$. -/
theorem dimH_eq_zero_of_logDimH_lt_top {s : Set X} (h : logDimH s < ⊤) : dimH s = 0 := by
  borelize X
  obtain ⟨y, hsy, hy_top⟩ := exists_between h
  let t₁ : ℝ≥0 := y.toNNReal
  have ht₁_eq : (t₁ : ℝ≥0∞) = y := ENNReal.coe_toNNReal hy_top.ne
  have ht₁_pos : 0 < (t₁ : ℝ) :=
    NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (ht₁_eq.symm ▸ zero_le.trans_lt hsy))
  have hm_lt : logHausdorffMeasure (t₁ : ℝ) s < ⊤ := by
    rw [logHausdorffMeasure_of_logDimH_lt (ht₁_eq.symm ▸ hsy)]
    exact ENNReal.zero_lt_top
  have hg_pos : ∀ᶠ r in 𝓝[>] 0, 0 < logHausdorffGauge (t₁ : ℝ) r := by
    filter_upwards [self_mem_nhdsWithin] with r hr using logHausdorffGauge_pos ht₁_pos hr
  by_contra hne
  obtain ⟨x, hx0, hxd⟩ := exists_between (pos_iff_ne_zero.mpr hne)
  have hx_ne_top : x ≠ ⊤ := (hxd.trans_le le_top).ne
  let d : ℝ≥0 := x.toNNReal
  have hd_eq : (d : ℝ≥0∞) = x := ENNReal.coe_toNNReal hx_ne_top
  have hd_pos : 0 < (d : ℝ) :=
    NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (hd_eq.symm ▸ hx0))
  have hμ0 : μH[(d : ℝ)] s = 0 := by
    rw [← gaugeHausdorffMeasure_rpow hd_pos]
    exact gaugeHausdorffMeasure_eq_zero_of_tendsto_div_zero hg_pos
      (tendsto_rpow_div_logHausdorffGauge_zero ht₁_pos hd_pos) hm_lt
  exact (hd_eq ▸ hxd).not_ge
    (dimH_le_of_hausdorffMeasure_ne_top (hμ0.trans_ne ENNReal.zero_ne_top))

end LogHausdorffDimension

/-! ### Isometric Invariance and Benchmark Witnesses -/

section IsometryAndWitnesses

/-- Isometries preserve `MeasureTheory.gaugeHausdorffMeasure` for every gauge $f$ monotone on
$(0, \infty)$. -/
theorem _root_.Isometry.gaugeHausdorffMeasure_image {X Y : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ioi 0)) {g : X → Y} (hg : Isometry g) (s : Set X) :
    gaugeHausdorffMeasure f (g '' s) = gaugeHausdorffMeasure f s := by
  rw [gaugeHausdorffMeasure_apply, gaugeHausdorffMeasure_apply]
  refine le_antisymm (iSup₂_mono fun r _ ↦ ?_) (iSup₂_mono fun r _ ↦ ?_)
  · refine le_iInf₂ fun t hst ↦ le_iInf fun htr ↦ ?_
    have hcov : g '' s ⊆ ⋃ n, g '' t n := (Set.image_mono hst).trans_eq Set.image_iUnion
    have hdiam : ∀ n, Metric.ediam (g '' t n) ≤ r := fun n ↦ (hg.ediam_image (t n)).trans_le (htr n)
    refine iInf₂_le_of_le (fun n ↦ g '' t n) hcov (iInf_le_of_le hdiam ?_)
    refine le_of_eq (congrArg tsum (funext fun n ↦ ?_))
    simp [Set.image_nonempty, hg.ediam_image]
  · refine le_iInf₂ fun u hsu ↦ le_iInf fun hur ↦ ?_
    have hcov : s ⊆ ⋃ n, g ⁻¹' u n := by
      rw [← Set.preimage_iUnion, ← Set.image_subset_iff]; exact hsu
    have hdiam_le : ∀ n, Metric.ediam (g ⁻¹' u n) ≤ Metric.ediam (u n) := fun n ↦ by
      rw [← hg.ediam_image (g ⁻¹' u n)]
      exact Metric.ediam_mono (Set.image_preimage_subset g (u n))
    refine iInf₂_le_of_le (fun n ↦ g ⁻¹' u n) hcov
      (iInf_le_of_le (fun n ↦ (hdiam_le n).trans (hur n)) ?_)
    exact tsum_le_tsum fun n ↦ iSup_le fun ⟨x, hx⟩ ↦
      le_iSup_of_le ⟨g x, hx⟩ (gaugeWeight_mono hf (hdiam_le n))

/-- Isometries preserve logarithmic Hausdorff dimension. -/
theorem _root_.Isometry.logDimH_image {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    {g : X → Y} (hg : Isometry g) (s : Set X) :
    logDimH (g '' s) = logDimH s := by
  borelize X Y
  simp only [logDimH_def]
  congr! 4 with t ht
  rw [logHausdorffMeasure_def, logHausdorffMeasure_def,
    hg.gaugeHausdorffMeasure_image (monotoneOn_logHausdorffGauge (NNReal.coe_pos.mpr ht)) s]

/-- The image of $\mathbb{N}$ in $\mathbb{R}$ has logarithmic Hausdorff dimension $0$. -/
theorem logDimH_range_natCast_eq_zero : logDimH (Set.range (Nat.cast : ℕ → ℝ)) = 0 :=
  (Set.countable_range (Nat.cast : ℕ → ℝ)).logDimH_zero

/-- The closed unit interval $[0, 1] \subseteq \mathbb{R}$ has logarithmic Hausdorff dimension
$\infty$. -/
theorem logDimH_Icc_zero_one_eq_top : logDimH (Set.Icc (0 : ℝ) 1) = ⊤ := by
  by_contra hne
  have hdim0 : dimH (Set.Icc (0 : ℝ) 1) = 0 :=
    dimH_eq_zero_of_logDimH_lt_top (lt_top_iff_ne_top.mpr hne)
  have hne_int : (interior (Set.Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_Icc]; exact Set.nonempty_Ioo.mpr zero_lt_one
  have hdim1 : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior hne_int, Module.finrank_self, Nat.cast_one]
  exact one_ne_zero (hdim1.symm.trans hdim0)

end IsometryAndWitnesses

end MeasureTheory
