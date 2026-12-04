module

public import PaperLib.Probability.Renewal.HeavyTail.Basic

import PaperLib.Analysis.Asymptotics.Tauberian.Abelian
import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood
import PaperLib.Probability.Renewal.IntegratedTail.Laplace
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Moments.ConvolutionPower
import TauCeti.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.Renewal.Lattice.Renewal

/-!
# Feller–Karamata Infinite-Mean Renewal Theorem, Excess Bounds, and Lattice Obstruction

Building on `PaperLib.Probability.Renewal.HeavyTail.Basic`, this module establishes the
Feller–Karamata infinite-mean renewal theorem via the Laplace transform of the renewal measure and
Karamata's Abelian–Tauberian theorems, together with subadditive polynomial excess-time bounds and
the even-lattice Pareto obstruction to unit-window Erickson renewal density asymptotics. All
results are proved under standard Lean axioms.

## Main declarations

- **Feller–Karamata renewal theorem**:
  `MeasureTheory.Measure.integrable_exp_neg_mul_renewalMeasure`,
  `MeasureTheory.Measure.integral_exp_neg_mul_renewalMeasure`,
  `MeasureTheory.Measure.isEquivalent_renewalMeasure_real_Iic_of_regularlyVarying_tail`,
  `MeasureTheory.Measure.isEquivalent_renewalMeasure_real_Iic_nnreal_of_regularlyVarying_tail`.
- **Excess subadditivity & lattice obstruction**:
  `ProbabilityTheory.measureReal_renewalExcess_le_nat_div_rpow`,
  `ProbabilityTheory.measureReal_renewalExcess_le_ceil_div_rpow`,
  `ProbabilityTheory.evenParetoRound`, `ProbabilityTheory.evenParetoRoundNNReal`,
  `ProbabilityTheory.evenParetoMeasure`, `ProbabilityTheory.evenParetoNNRealMeasure`,
  `ProbabilityTheory.evenParetoRenewalFun`,
  `ProbabilityTheory.exists_hasRegularlyVaryingRightTail_evenParetoMeasure`,
  `ProbabilityTheory.evenParetoRenewalFun_two_mul_add_three_halves_sub_eq_zero`,
  `ProbabilityTheory.not_tendsto_evenParetoRenewalFun_unit_window_erickson`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics ENNReal NNReal

namespace MeasureTheory.Measure

/-! ### 1. Feller–Karamata Infinite-Mean Renewal Theorem -/

private lemma integral_exp_neg_mul_convolutionPower (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (s : ℝ) (n : ℕ) :
    ∫ u : ℝ≥0, Real.exp (-s * (u : ℝ)) ∂F.convolutionPower n =
      (∫ u : ℝ≥0, Real.exp (-s * (u : ℝ)) ∂F) ^ n :=
  F.mgf_addMonoidHom_convolutionPower NNReal.toRealHom.toAddMonoidHom
    NNReal.continuous_coe.measurable n (-s)

private lemma integrable_and_integral_exp_neg_mul_renewalMeasure_aux (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : F {0} < 1) {s : ℝ} (hs : 0 < s) :
    Integrable (fun u : ℝ≥0 ↦ Real.exp (-s * (u : ℝ))) F.renewalMeasure ∧
      ∫ u : ℝ≥0, Real.exp (-s * (u : ℝ)) ∂F.renewalMeasure =
        (1 - ∫ u : ℝ≥0, Real.exp (-s * (u : ℝ)) ∂F)⁻¹ := by
  let f : ℝ≥0 → ℝ := fun u ↦ Real.exp (-s * (u : ℝ))
  have hf_meas : Measurable f := (continuous_const.mul NNReal.continuous_coe).rexp.measurable
  let r : ℝ := ∫ u, f u ∂F
  have hr_nn : 0 ≤ r := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hr_lt : r < 1 := TauCeti.mgf_lt_one_of_nonneg_of_neg
    NNReal.continuous_coe.measurable.aemeasurable (ae_of_all _ fun u ↦ u.coe_nonneg)
    (by rw [show {u : ℝ≥0 | 0 < (u : ℝ)} = ({0} : Set ℝ≥0)ᶜ by ext u; simp [pos_iff_ne_zero],
      ne_eq, prob_compl_eq_zero_iff (measurableSet_singleton (0 : ℝ≥0))]; exact hF.ne)
    (neg_lt_zero.mpr hs)
  have h_lint : ∫⁻ u, ENNReal.ofReal (f u) ∂F.renewalMeasure = ENNReal.ofReal ((1 - r)⁻¹) := by
    rw [Measure.renewalMeasure_def, lintegral_sum_measure]
    have hpow (n : ℕ) :
        ∫⁻ u, ENNReal.ofReal (f u) ∂F.convolutionPower n = ENNReal.ofReal (r ^ n) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_exp_mul_of_ge (-s) 0
          (neg_nonpos.mpr hs.le) NNReal.continuous_coe.measurable.aemeasurable
          (ae_of_all _ fun u ↦ u.coe_nonneg)) (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
        integral_exp_neg_mul_convolutionPower F s n]
    simp_rw [hpow]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg hr_nn n)
      (summable_geometric_of_lt_one hr_nn hr_lt), tsum_geometric_of_lt_one hr_nn hr_lt]
  refine ⟨⟨hf_meas.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _), h_lint]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      hf_meas.aestronglyMeasurable, h_lint, ENNReal.toReal_ofReal (inv_nonneg.mpr (by linarith))]

/-- For any probability measure $F$ on $[0, \infty)$ with $F(\{0\}) < 1$ and every rate $s > 0$,
$u \mapsto \mathrm{e}^{-s u}$ is integrable against $F.\mathrm{renewalMeasure}$. -/
theorem integrable_exp_neg_mul_renewalMeasure (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : F {0} < 1) {s : ℝ} (hs : 0 < s) :
    Integrable (fun u : ℝ≥0 ↦ Real.exp (-s * (u : ℝ))) F.renewalMeasure :=
  (integrable_and_integral_exp_neg_mul_renewalMeasure_aux F hF hs).1

/-- Laplace transform of the renewal measure: for any probability measure $F$ on $[0, \infty)$ with
$F(\{0\}) < 1$ and every $s > 0$,
$\int_{[0, \infty)} \mathrm{e}^{-s u}\,\mathrm{d}U(u) =
(1 - \int_{[0, \infty)} \mathrm{e}^{-s u}\,\mathrm{d}F(u))^{-1}$. -/
theorem integral_exp_neg_mul_renewalMeasure (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : F {0} < 1) {s : ℝ} (hs : 0 < s) :
    ∫ u : ℝ≥0, Real.exp (-s * (u : ℝ)) ∂F.renewalMeasure =
      (1 - ∫ u : ℝ≥0, Real.exp (-s * (u : ℝ)) ∂F)⁻¹ :=
  (integrable_and_integral_exp_neg_mul_renewalMeasure_aux F hF hs).2

private lemma one_sub_integral_exp_eq_laplace_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {s : ℝ} (hs : 0 < s) :
    1 - ∫ u : ℝ≥0, Real.exp (-s * (u : ℝ)) ∂F =
      s * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * F.real (Set.Ioi t.toNNReal) := by
  let μ : Measure ℝ := F.map ((↑) : ℝ≥0 → ℝ)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff NNReal.continuous_coe.measurable.aemeasurable).mpr ‹_›
  have h := setIntegral_Ioi_exp_neg_mul_measureReal_Ioi (μ := μ)
    (by rw [Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Iio,
      show ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Iio 0 = ∅ by ext u; simp, measure_empty]) hs
  rw [integral_map NNReal.continuous_coe.measurable.aemeasurable (by fun_prop),
    show ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * μ.real (Set.Ioi t) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * F.real (Set.Ioi t.toNNReal) from
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [map_measureReal_apply NNReal.continuous_coe.measurable measurableSet_Ioi]
        congr 2; ext u; simp [← NNReal.coe_lt_coe, Real.coe_toNNReal t ht.le]] at h
  rw [h, mul_div_cancel₀ _ hs.ne']

private lemma integral_exp_renewalMeasure_eq_laplace_Iic (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : F {0} < 1) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * F.renewalMeasure.real (Set.Iic t.toNNReal))
      (Set.Ioi 0) volume ∧
      ∫ u : ℝ≥0, Real.exp (-s * (u : ℝ)) ∂F.renewalMeasure =
        s * ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-s * t) * F.renewalMeasure.real (Set.Iic t.toNNReal) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let U : Measure ℝ≥0 := F.renewalMeasure
  let g : ℝ → ℝ≥0 → ℝ := fun t u ↦ if (u : ℝ) ≤ t then s * Real.exp (-s * t) else 0
  have hg_meas : AEStronglyMeasurable (Function.uncurry g) (μ.prod U) := by
    rw [show Function.uncurry g =
        {p : ℝ × ℝ≥0 | (p.2 : ℝ) ≤ p.1}.indicator (fun p ↦ s * Real.exp (-s * p.1)) by
      ext ⟨t, u⟩; simp [g, indicator]]
    exact ((by fun_prop : Continuous fun p : ℝ × ℝ≥0 ↦
        s * Real.exp (-s * p.1)).aestronglyMeasurable).indicator
      (isClosed_le (NNReal.continuous_coe.comp continuous_snd) continuous_fst).measurableSet
  have h_row (u : ℝ≥0) : (fun t : ℝ ↦ g t u) =
      (Set.Ici (u : ℝ)).indicator (fun t ↦ s * Real.exp ((-s) * t)) := by
    ext t; by_cases htu : (u : ℝ) ≤ t <;> simp [g, htu, neg_mul]
  have h_inter (u : ℝ≥0) : Set.Ici (u : ℝ) ∩ Set.Ioi (0 : ℝ) =ᵐ[volume] Set.Ioi (u : ℝ) := by
    rcases eq_or_lt_of_le u.coe_nonneg with hu0 | hu_pos
    · rw [← hu0, inter_eq_right.mpr Ioi_subset_Ici_self]
    · rw [inter_eq_left.mpr (Ici_subset_Ioi.mpr hu_pos)]; exact Ioi_ae_eq_Ici.symm
  have h_row_val (u : ℝ≥0) : ∫ t, g t u ∂μ = Real.exp (-s * (u : ℝ)) := by
    change ∫ t in Set.Ioi (0 : ℝ), g t u = Real.exp (-s * (u : ℝ))
    rw [h_row u, setIntegral_indicator measurableSet_Ici, inter_comm,
      setIntegral_congr_set (h_inter u), integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hs) (u : ℝ)]
    field_simp [hs.ne']
  have hg_int : Integrable (Function.uncurry g) (μ.prod U) := by
    refine (integrable_prod_iff' hg_meas).mpr ⟨ae_of_all _ fun u ↦ ?_,
      (F.integrable_exp_neg_mul_renewalMeasure hF hs).norm.congr (ae_of_all _ fun u ↦ ?_)⟩
    · dsimp only [Function.uncurry]
      rw [h_row u, integrable_indicator_iff measurableSet_Ici, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ici, Measure.restrict_congr_set (h_inter u)]
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) (u : ℝ)).const_mul s
    · dsimp only [Function.uncurry]
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← h_row_val u]
      exact integral_congr_ae (ae_of_all _ fun t ↦
        (Real.norm_of_nonneg (by dsimp only [g]; split_ifs <;> positivity)).symm)
  have h_col_val (t : ℝ) (ht : 0 < t) : ∫ u, g t u ∂U =
      s * (Real.exp (-s * t) * U.real (Set.Iic t.toNNReal)) := by
    rw [show (fun u : ℝ≥0 ↦ g t u) =
        (Set.Iic t.toNNReal).indicator (fun _ ↦ s * Real.exp (-s * t)) by
      ext u; simp [g, indicator, ← NNReal.coe_le_coe, Real.coe_toNNReal t ht.le],
      integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul]; ring
  refine ⟨(hg_int.integral_prod_left.const_mul s⁻¹).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_), ?_⟩
  · change s⁻¹ * ∫ u, g t u ∂U = Real.exp (-s * t) * U.real (Set.Iic t.toNNReal)
    rw [h_col_val t ht, inv_mul_cancel_left₀ hs.ne']
  · have hswap := integral_integral_swap hg_int
    rw [integral_congr_ae (ae_of_all _ h_row_val)] at hswap
    rw [← hswap, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi h_col_val

private lemma monotone_primitive_tauberian {U L : ℝ → ℝ} {α C : ℝ}
    (hα : 0 < α) (hC : 0 < C) (hL : Asymptotics.IsSlowlyVarying L)
    (hmono : MonotoneOn U (Set.Ici 0)) (hloc : LocallyIntegrableOn U (Set.Ici 0) volume)
    (hint : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, U t) ~[atTop]
      (fun T ↦ (C / (α + 1)) * T ^ (α + 1) * L T)) :
    U ~[atTop] (fun T ↦ C * T ^ α * L T) := by
  have hα1 : 0 < α + 1 := by linarith
  have hI_lim : Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, U t) / (T ^ (α + 1) * L T))
      atTop (𝓝 (C / (α + 1))) := by
    have hg_ne : ∀ᶠ T : ℝ in atTop, C / (α + 1) * (T ^ (α + 1) * L T) ≠ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_ne_zero] with T hT hLT
      exact mul_ne_zero (div_pos hC hα1).ne'
        (mul_ne_zero (Real.rpow_pos_of_pos hT (α + 1)).ne' hLT)
    have h1 := ((Asymptotics.isEquivalent_iff_tendsto_one hg_ne).mp
      (hint.trans (EventuallyEq.isEquivalent <| Eventually.of_forall fun _ ↦ by ring))).const_mul
      (C / (α + 1))
    rw [mul_one] at h1
    exact h1.congr fun T ↦ by dsimp only [Pi.div_apply]; field_simp [(div_pos hC hα1).ne']
  have h_int (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable U volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((hloc.mono_set (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).integrableOn_isCompact
        isCompact_Icc)
  have h_lim_diff (c : ℝ) (hc0 : 0 < c) (hc1 : c ≠ 1) :
      Tendsto (fun T : ℝ ↦ ((∫ t in (0 : ℝ)..(c * T), U t) - ∫ t in (0 : ℝ)..T, U t) /
          ((c - 1) * T ^ (α + 1) * L T))
        atTop (𝓝 ((C / (α + 1)) * ((c ^ (α + 1) - 1) / (c - 1)))) := by
    have h_diff := ((((hI_lim.comp (tendsto_id.const_mul_atTop hc0)).mul
      (hL.tendsto_div hc0)).mul_const (c ^ (α + 1))).sub hI_lim).div_const (c - 1)
    rw [mul_one, show (C / (α + 1) * c ^ (α + 1) - C / (α + 1)) / (c - 1) =
      (C / (α + 1)) * ((c ^ (α + 1) - 1) / (c - 1)) by ring] at h_diff
    refine h_diff.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_ne_zero,
      (tendsto_id.const_mul_atTop hc0).eventually hL.eventually_ne_zero] with T hT hLT hLcT
    dsimp only [Function.comp_apply, id_eq] at hLcT ⊢
    rw [Real.mul_rpow hc0.le hT.le]
    field_simp [sub_ne_zero.mpr hc1, (Real.rpow_pos_of_pos hT (α + 1)).ne',
      (Real.rpow_pos_of_pos hc0 (α + 1)).ne', hLT, hLcT]
  have h_mono_diff (c T : ℝ) (hc0 : 0 < c) (hT : 0 < T) :
      (c - 1) * T * U T ≤ (∫ t in (0 : ℝ)..(c * T), U t) - ∫ t in (0 : ℝ)..T, U t := by
    rcases le_total c 1 with hc | hc
    · have hle := intervalIntegral.integral_mono_on (by nlinarith : c * T ≤ T)
        (h_int (c * T) T (by positivity) (by nlinarith)) intervalIntegrable_const
        fun _ ht ↦ hmono ((mul_nonneg hc0.le hT.le).trans ht.1) hT.le ht.2
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (h_int 0 (c * T) le_rfl (by positivity)) (h_int (c * T) T (by positivity) (by nlinarith))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
    · have hle := intervalIntegral.integral_mono_on (by nlinarith : T ≤ c * T)
        intervalIntegrable_const (h_int T (c * T) hT.le (by nlinarith))
        fun _ ht ↦ hmono hT.le (hT.le.trans ht.1) ht.1
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (h_int 0 T le_rfl hT.le) (h_int T (c * T) hT.le (by nlinarith))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  have h_cancel (c T : ℝ) (hc1 : c ≠ 1) (hT : 0 < T) (hLT : L T ≠ 0) :
      ((c - 1) * T * U T) / ((c - 1) * T ^ (α + 1) * L T) = U T / (T ^ α * L T) := by
    rw [Real.rpow_add_one hT.ne']
    field_simp [sub_ne_zero.mpr hc1, hT.ne', (Real.rpow_pos_of_pos hT α).ne', hLT]
  have hslope : Tendsto (fun c : ℝ ↦ (C / (α + 1)) * ((c ^ (α + 1) - 1) / (c - 1)))
      (𝓝[≠] 1) (𝓝 C) := by
    have hderiv : HasDerivAt (fun c : ℝ ↦ c ^ (α + 1)) (α + 1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).rpow_const (p := α + 1) (Or.inl one_ne_zero)
    have hs := (hasDerivAt_iff_tendsto_slope.mp hderiv).const_mul (C / (α + 1))
    rw [div_mul_cancel₀ C hα1.ne'] at hs
    exact hs.congr' (eventually_mem_nhdsWithin.mono fun _ _ ↦ by simp [slope_def_field])
  have h_ratio_lim : Tendsto (fun T : ℝ ↦ U T / (T ^ α * L T)) atTop (𝓝 C) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨c, hc01, hc_gt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
        ((hslope.mono_left (nhdsLT_le_nhdsNE 1)).eventually (lt_mem_nhds ha))).exists
      filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos,
        (h_lim_diff c hc01.1 hc01.2.ne).eventually (lt_mem_nhds hc_gt)] with T hT hLT hT_gt
      refine hT_gt.trans_le ?_
      rw [← h_cancel c T hc01.2.ne hT hLT.ne']
      exact div_le_div_of_nonpos_of_le (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc01.2.le) (by positivity)) hLT.le)
        (h_mono_diff c T hc01.1 hT)
    · obtain ⟨c, hc1, hc_lt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT one_lt_two)
        ((hslope.mono_left (nhdsGT_le_nhdsNE 1)).eventually (gt_mem_nhds hb))).exists
      have hc0 : 0 < c := zero_lt_one.trans hc1.1
      filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos,
        (h_lim_diff c hc0 hc1.1.ne').eventually (gt_mem_nhds hc_lt)] with T hT hLT hT_lt
      refine lt_of_le_of_lt ?_ hT_lt
      rw [← h_cancel c T hc1.1.ne' hT hLT.ne']
      exact div_le_div_of_nonneg_right (h_mono_diff c T hc0 hT)
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1.1.le) (by positivity)) hLT.le)
  have h1 : Tendsto (fun T : ℝ ↦ U T / (T ^ α * L T) / C) atTop (𝓝 1) := by
    simpa [div_self hC.ne'] using h_ratio_lim.div_const C
  exact Asymptotics.isEquivalent_of_tendsto_one (h1.congr fun T ↦ by
    dsimp only [Pi.div_apply]; rw [div_div, mul_comm (T ^ α * L T) C, mul_assoc])

/-- **Feller–Karamata Infinite-Mean Renewal Theorem** (real-time formulation): if $F$ is a
probability measure on $[0, \infty)$ with $F(\{0\}) < 1$, $\alpha \in (0, 1)$, $L : \mathbb{R} \to
\mathbb{R}$ is Borel measurable and slowly varying at $+\infty$, and
$F((t, \infty)) \sim t^{-\alpha} L(t)$ as $t \to +\infty$, then
$U([0, t]) \sim (\Gamma(1 + \alpha)\,\Gamma(1 - \alpha))^{-1} t^\alpha / L(t)$ as
$t \to +\infty$. -/
theorem isEquivalent_renewalMeasure_real_Iic_of_regularlyVarying_tail
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : F {0} < 1) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {L : ℝ → ℝ} (hmeas : Measurable L)
    (hL : Asymptotics.IsSlowlyVarying L)
    (htail : (fun t : ℝ ↦ F.real (Set.Ioi t.toNNReal)) ~[atTop] (fun t : ℝ ↦ t ^ (-α) * L t)) :
    (fun t : ℝ ↦ F.renewalMeasure.real (Set.Iic t.toNNReal)) ~[atTop]
      (fun t : ℝ ↦ (Real.Gamma (1 + α) * Real.Gamma (1 - α))⁻¹ * (t ^ α / L t)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have h_one_sub : (fun s : ℝ ↦ 1 - ∫ u : ℝ≥0, Real.exp (-s * (u : ℝ)) ∂F) ~[𝓝[>] 0]
      (fun s : ℝ ↦ Real.Gamma (1 - α) * s ^ α * L s⁻¹) := by
    have h_mul := (Asymptotics.IsEquivalent.refl (u := id) (l := 𝓝[>] (0 : ℝ))).mul
      (hL.isEquivalent_integral_exp_neg_mul hmeas (by linarith [hα.2])
        ((Antitone.locallyIntegrable fun _ _ hxy ↦
          measureReal_mono (Set.Ioi_subset_Ioi (by gcongr))).locallyIntegrableOn _) htail)
    refine (EventuallyEq.isEquivalent (eventually_mem_nhdsWithin.mono fun _ hs ↦
      one_sub_integral_exp_eq_laplace_tail F hs)).trans (h_mul.trans (EventuallyEq.isEquivalent ?_))
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    dsimp only [Pi.mul_apply, id_eq]
    rw [show -α + 1 = 1 - α by ring,
      show s * (Real.Gamma (1 - α) * s ^ (-(1 - α)) * L s⁻¹) =
        Real.Gamma (1 - α) * (s ^ (1 : ℝ) * s ^ (-(1 - α))) * L s⁻¹ by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hs, show (1 : ℝ) + -(1 - α) = α by ring]
  let fU : ℝ → ℝ := fun t ↦ F.renewalMeasure.real (Set.Iic t.toNNReal)
  have hfU_mono : Monotone fU := fun _ y hxy ↦
    measureReal_mono (Set.Iic_subset_Iic.mpr (Real.toNNReal_mono hxy))
      (F.renewalMeasure_Iic_lt_top hF y.toNNReal).ne
  have hfU_loc : LocallyIntegrableOn fU (Set.Ici 0) volume :=
    hfU_mono.locallyIntegrable.locallyIntegrableOn _
  have h_lap_fU : (fun s : ℝ ↦ ∫ t in Set.Ioi 0, Real.exp (-s * t) * fU t) ~[𝓝[>] 0]
      (fun s : ℝ ↦ (Real.Gamma (1 - α))⁻¹ * s ^ (-(α + 1)) * (L s⁻¹)⁻¹) := by
    refine (EventuallyEq.isEquivalent ?_).trans
      ((h_one_sub.inv.mul (Asymptotics.IsEquivalent.refl (u := Inv.inv) (l := 𝓝[>] (0 : ℝ)))).trans
        (EventuallyEq.isEquivalent ?_))
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      dsimp only [fU, Pi.mul_apply, Pi.inv_apply]
      rw [← F.integral_exp_neg_mul_renewalMeasure hF hs,
        (integral_exp_renewalMeasure_eq_laplace_Iic F hF hs).2]; field_simp [hs.ne']
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      dsimp only [Pi.inv_apply, Pi.mul_apply]
      have hs_pow : (s ^ α)⁻¹ * s⁻¹ = s ^ (-(α + 1)) := by
        rw [← Real.rpow_neg hs.le, ← Real.rpow_neg_one, ← Real.rpow_add hs]; congr 1; ring
      rw [mul_inv, mul_inv, mul_right_comm _ (L s⁻¹)⁻¹, mul_assoc (Real.Gamma (1 - α))⁻¹, hs_pow]
  have h_taub := hL.inv.isEquivalent_integral_of_isEquivalent_laplace (by linarith [hα.1])
    (inv_pos.mpr (Real.Gamma_pos_of_pos h1α)) hfU_loc
    (fun _ hs ↦ (integral_exp_renewalMeasure_eq_laplace_Iic F hF hs).1)
    (fun _ _ ↦ measureReal_nonneg) h_lap_fU
  let C : ℝ := (Real.Gamma (1 + α) * Real.Gamma (1 - α))⁻¹
  have h_prim : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, fU t) ~[atTop]
      (fun T ↦ (C / (α + 1)) * T ^ (α + 1) * (L T)⁻¹) :=
    h_taub.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun T ↦ by
      dsimp only [C]; rw [Real.Gamma_add_one (by linarith [hα.1]), add_comm α 1]
      field_simp [(Real.Gamma_pos_of_pos h1α).ne',
        (Real.Gamma_pos_of_pos (by linarith [hα.1] : 0 < 1 + α)).ne',
        (by linarith [hα.1] : α + 1 ≠ 0)]))
  exact (monotone_primitive_tauberian hα.1
    (inv_pos.mpr (mul_pos (Real.Gamma_pos_of_pos (by linarith [hα.1])) (Real.Gamma_pos_of_pos h1α)))
    hL.inv (hfU_mono.monotoneOn _) hfU_loc h_prim).trans
    (EventuallyEq.isEquivalent (Eventually.of_forall fun _ ↦ by
      dsimp only [C]; rw [div_eq_mul_inv, mul_assoc]))

/-- `ℝ≥0` `atTop` specialization of the Feller–Karamata infinite-mean renewal theorem. -/
theorem isEquivalent_renewalMeasure_real_Iic_nnreal_of_regularlyVarying_tail
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : F {0} < 1) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {L : ℝ → ℝ} (hmeas : Measurable L)
    (hL : Asymptotics.IsSlowlyVarying L)
    (htail : (fun t : ℝ ↦ F.real (Set.Ioi t.toNNReal)) ~[atTop] (fun t : ℝ ↦ t ^ (-α) * L t)) :
    (fun t : ℝ≥0 ↦ F.renewalMeasure.real (Set.Iic t)) ~[atTop]
      (fun t : ℝ≥0 ↦ (Real.Gamma (1 + α) * Real.Gamma (1 - α))⁻¹ * ((t : ℝ) ^ α / L (t : ℝ))) := by
  have hreal := F.isEquivalent_renewalMeasure_real_Iic_of_regularlyVarying_tail hF hα hmeas hL htail
  exact (EventuallyEq.isEquivalent (Eventually.of_forall fun t : ℝ≥0 ↦ by
    dsimp only [Function.comp_apply]; rw [Real.toNNReal_coe])).trans
    (hreal.comp_tendsto (NNReal.tendsto_coe_atTop.mpr tendsto_id))

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### 2. Excess-Time Subadditive Polynomial Bounds and Even-Lattice Obstruction -/

private lemma mem_excess_unit_window_of_le_nat {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop)
    {t : ℝ≥0} {m : ℕ} (hm : (TauCeti.Probability.renewalExcess T t ω : ℝ) ≤ (m : ℝ)) :
    ∃ i ∈ Finset.range m,
      (TauCeti.Probability.renewalExcess T (t + (i : ℝ≥0)) ω : ℝ) ≤ 1 := by
  let x : ℝ := (TauCeti.Probability.renewalExcess T t ω : ℝ)
  have hceil_pos : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (by exact_mod_cast TauCeti.Probability.renewalExcess_pos hω t)).ne'
  have hceil_le : ⌈x⌉₊ ≤ m := Nat.ceil_le.mpr hm
  let i : ℕ := ⌈x⌉₊ - 1
  have hi_lt_x : (i : ℝ) < x := by
    by_contra hge; have : ⌈x⌉₊ ≤ ⌈x⌉₊ - 1 := Nat.ceil_le.mpr (not_lt.mp hge); omega
  have hx_le_succ : x ≤ (i : ℝ) + 1 :=
    (Nat.le_ceil x).trans_eq (by exact_mod_cast (show ⌈x⌉₊ = i + 1 by omega))
  refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
  let S : ℕ → ℝ := fun j ↦ (TauCeti.Probability.arrival T j ω : ℝ)
  let k : ℕ := TauCeti.Probability.renewalCountNat T t ω + 1
  have harr_eq : S k = (t : ℝ) + x := by
    dsimp only [S, k, x]; exact_mod_cast (TauCeti.Probability.add_renewalExcess hω t).symm
  by_contra hgt1; push Not at hgt1
  obtain ⟨n, hn_le, hn_gt⟩ :=
    (TauCeti.Probability.lt_renewalExcess_iff hω).mp (by exact_mod_cast hgt1 : (1 : ℝ≥0) < _)
  have hn_le_r : S n ≤ (t : ℝ) + (i : ℝ) := by exact_mod_cast hn_le
  have hn_gt_r : (t : ℝ) + (i : ℝ) + 1 < S (n + 1) := by
    simpa [S, add_assoc] using NNReal.coe_lt_coe.mpr hn_gt
  have hS_mono : Monotone S := fun _ _ hab ↦ by
    exact_mod_cast TauCeti.Probability.monotone_arrival T ω hab
  have hn_lt_k : n < k := by
    by_contra hge; have := hS_mono (not_lt.mp hge); linarith
  have := hS_mono (Nat.succ_le_of_lt hn_lt_k)
  linarith

/-- Integer-window subadditive polynomial excess bound: if measurable i.i.d. waiting times
$(T_n)_{n \ge 0}$ satisfy $\mathbb{P}(T_0 = 0) < 1$ and $\mathbb{P}(E_u \le 1) \le
u^{-(1 - \alpha - \varepsilon)}$ for all $u > t_1$ (with $t_1 \ge 0$ and
$1 - \alpha - \varepsilon \ge 0$), then $\mathbb{P}(E_t \le m) \le m / t^{1 - \alpha - \varepsilon}$
for every $m \in \mathbb{N}$ and $t > t_1$. -/
theorem measureReal_renewalExcess_le_nat_div_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0}
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    {t₁ α ε : ℝ} (ht₁ : 0 ≤ t₁) (hexp : 0 ≤ 1 - α - ε)
    (hunit : ∀ u : ℝ≥0, t₁ < (u : ℝ) →
      P.real {ω | (TauCeti.Probability.renewalExcess T u ω : ℝ) ≤ 1} ≤
        (u : ℝ) ^ (-(1 - α - ε)))
    (m : ℕ) {t : ℝ≥0} (ht : t₁ < (t : ℝ)) :
    P.real {ω | (TauCeti.Probability.renewalExcess T t ω : ℝ) ≤ (m : ℝ)} ≤
      (m : ℝ) / (t : ℝ) ^ (1 - α - ε) := by
  have := hindep.isProbabilityMeasure
  have ht_pos : 0 < (t : ℝ) := ht₁.trans_lt ht
  let A : Set Ω := {ω | (TauCeti.Probability.renewalExcess T t ω : ℝ) ≤ (m : ℝ)}
  let B : ℕ → Set Ω :=
    fun i ↦ {ω | (TauCeti.Probability.renewalExcess T (t + (i : ℝ≥0)) ω : ℝ) ≤ 1}
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ measurableSet_le
    (NNReal.continuous_coe.measurable.comp
      (TauCeti.Probability.measurable_renewalExcess hT (t + (i : ℝ≥0)))) measurable_const
  have hae_sub : A ≤ᵐ[P] ⋃ i ∈ Finset.range m, B i :=
    (TauCeti.Probability.ae_tendsto_arrival_atTop hindep hid hzero).mono fun _ hω hA ↦
      let ⟨_, hi, hBi⟩ := mem_excess_unit_window_of_le_nat hω hA; mem_biUnion hi hBi
  have hPreal_le : P.real A ≤ ∑ i ∈ Finset.range m, P.real (B i) := by
    have hto := ENNReal.toReal_mono
      (ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top P (B i)).ne
      ((measure_mono_ae hae_sub).trans (measure_biUnion_finset_le (Finset.range m) B))
    rwa [ENNReal.toReal_sum fun i _ ↦ (measure_lt_top P (B i)).ne] at hto
  calc P.real A ≤ ∑ i ∈ Finset.range m, P.real (B i) := hPreal_le
    _ ≤ ∑ _i ∈ Finset.range m, ((t : ℝ) ^ (1 - α - ε))⁻¹ := Finset.sum_le_sum fun i _ ↦ by
        have hti : (t : ℝ) ≤ ((t + (i : ℝ≥0) : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_add, NNReal.coe_natCast]; exact le_add_of_nonneg_right (Nat.cast_nonneg i)
        calc P.real (B i) ≤ ((t + (i : ℝ≥0) : ℝ≥0) : ℝ) ^ (-(1 - α - ε)) :=
              hunit (t + (i : ℝ≥0)) (ht.trans_le hti)
          _ = (((t + (i : ℝ≥0) : ℝ≥0) : ℝ) ^ (1 - α - ε))⁻¹ :=
              Real.rpow_neg (ht_pos.trans_le hti).le _
          _ ≤ ((t : ℝ) ^ (1 - α - ε))⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos ht_pos _) (Real.rpow_le_rpow ht_pos.le hti hexp)
    _ = (m : ℝ) / (t : ℝ) ^ (1 - α - ε) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv]

/-- Real-window subadditive polynomial excess bound: under the same hypotheses as
`measureReal_renewalExcess_le_nat_div_rpow`, for every $s \in \mathbb{R}$ and $t > t_1$,
$\mathbb{P}(E_t \le s) \le \lceil s \rceil_+ / t^{1 - \alpha - \varepsilon}$. -/
theorem measureReal_renewalExcess_le_ceil_div_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0}
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    {t₁ α ε : ℝ} (ht₁ : 0 ≤ t₁) (hexp : 0 ≤ 1 - α - ε)
    (hunit : ∀ u : ℝ≥0, t₁ < (u : ℝ) →
      P.real {ω | (TauCeti.Probability.renewalExcess T u ω : ℝ) ≤ 1} ≤
        (u : ℝ) ^ (-(1 - α - ε)))
    (s : ℝ) {t : ℝ≥0} (ht : t₁ < (t : ℝ)) :
    P.real {ω | (TauCeti.Probability.renewalExcess T t ω : ℝ) ≤ s} ≤
      (⌈s⌉₊ : ℝ) / (t : ℝ) ^ (1 - α - ε) := by
  have := hindep.isProbabilityMeasure
  exact (measureReal_mono (s₂ := {ω | (TauCeti.Probability.renewalExcess T t ω : ℝ) ≤ (⌈s⌉₊ : ℝ)})
    fun _ hω ↦ le_trans hω (Nat.le_ceil s)).trans
    (measureReal_renewalExcess_le_nat_div_rpow hT hindep hid hzero ht₁ hexp hunit ⌈s⌉₊ ht)

/-- The even-integer rounding map $\eta(x) = 2 \lfloor \max(x, 1) \rfloor_+$ on $\mathbb{R}$. -/
noncomputable def evenParetoRound (x : ℝ) : ℝ := 2 * (⌊max x 1⌋₊ : ℝ)

/-- Pointwise evaluation of `ProbabilityTheory.evenParetoRound`. -/
@[simp, grind =]
lemma evenParetoRound_apply (x : ℝ) : evenParetoRound x = 2 * (⌊max x 1⌋₊ : ℝ) := (rfl)

/-- `ℝ≥0`-valued even-integer rounding map $x \mapsto 2 \lfloor \max(x, 1) \rfloor_+$. -/
noncomputable def evenParetoRoundNNReal (x : ℝ) : ℝ≥0 := 2 * (⌊max x 1⌋₊ : ℝ≥0)

/-- Pointwise evaluation of `ProbabilityTheory.evenParetoRoundNNReal`. -/
@[simp, grind =]
lemma evenParetoRoundNNReal_apply (x : ℝ) :
    evenParetoRoundNNReal x = 2 * (⌊max x 1⌋₊ : ℝ≥0) := (rfl)

/-- Coercion of `evenParetoRoundNNReal` to `ℝ` coincides with `evenParetoRound`. -/
lemma coe_evenParetoRoundNNReal (x : ℝ) :
    (evenParetoRoundNNReal x : ℝ) = evenParetoRound x := by simp

/-- Pushforward $\mu_{\mathrm{even}, \alpha} = \eta_\# \nu_{1, \alpha}$ of the scale-$1$ Pareto law
on $\mathbb{R}$ under `evenParetoRound`. -/
noncomputable def evenParetoMeasure (α : ℝ) : Measure ℝ := (paretoMeasure 1 α).map evenParetoRound

/-- Definitional expansion of `ProbabilityTheory.evenParetoMeasure`. -/
lemma evenParetoMeasure_def (α : ℝ) :
    evenParetoMeasure α = (paretoMeasure 1 α).map evenParetoRound := (rfl)

/-- Pushforward of the scale-$1$ Pareto law onto $\mathbb{R}_{\ge 0}$ under
`evenParetoRoundNNReal`. -/
noncomputable def evenParetoNNRealMeasure (α : ℝ) : Measure ℝ≥0 :=
  (paretoMeasure 1 α).map evenParetoRoundNNReal

/-- Definitional expansion of `ProbabilityTheory.evenParetoNNRealMeasure`. -/
lemma evenParetoNNRealMeasure_def (α : ℝ) :
    evenParetoNNRealMeasure α = (paretoMeasure 1 α).map evenParetoRoundNNReal := (rfl)

/-- Real-valued renewal function $m_{\mathrm{even}, \alpha}(t)$ of `evenParetoNNRealMeasure α` at
$t \in \mathbb{R}$ (clamped at $0$ via `Real.toNNReal`). -/
noncomputable def evenParetoRenewalFun (α t : ℝ) : ℝ :=
  ((evenParetoNNRealMeasure α).renewalFunction t.toNNReal).toReal

/-- Pointwise evaluation of `ProbabilityTheory.evenParetoRenewalFun`. -/
@[simp, grind =]
lemma evenParetoRenewalFun_apply (α t : ℝ) :
    evenParetoRenewalFun α t =
      ((evenParetoNNRealMeasure α).renewalFunction t.toNNReal).toReal := (rfl)

private lemma measurable_evenParetoRoundNNReal : Measurable evenParetoRoundNNReal := by
  rw [funext evenParetoRoundNNReal_apply]
  exact measurable_const.mul ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0))).comp
    (Nat.measurable_floor.comp (measurable_id.max measurable_const)))

private lemma measurable_evenParetoRound : Measurable evenParetoRound := by
  rw [show evenParetoRound = ((↑) : ℝ≥0 → ℝ) ∘ evenParetoRoundNNReal from
    funext fun x ↦ (coe_evenParetoRoundNNReal x).symm]
  exact NNReal.continuous_coe.measurable.comp measurable_evenParetoRoundNNReal

/-- Coercion pushforward compatibility between `evenParetoNNRealMeasure` and `evenParetoMeasure`. -/
lemma map_coe_evenParetoNNRealMeasure (α : ℝ) :
    (evenParetoNNRealMeasure α).map ((↑) : ℝ≥0 → ℝ) = evenParetoMeasure α := by
  rw [evenParetoNNRealMeasure_def, evenParetoMeasure_def,
    Measure.map_map NNReal.continuous_coe.measurable measurable_evenParetoRoundNNReal]
  rfl

/-- For $\alpha > 0$, the even-integer rounded Pareto law $\mu_{\mathrm{even}, \alpha}$ has a
regularly varying right tail of index $\alpha$ whose slowly varying factor converges to
$2^\alpha$ as $t \to +\infty$. -/
theorem exists_hasRegularlyVaryingRightTail_evenParetoMeasure {α : ℝ} (hα : 0 < α) :
    ∃ L : ℝ → ℝ, (evenParetoMeasure α).HasRegularlyVaryingRightTail α L ∧
      Tendsto L atTop (𝓝 (2 ^ α)) := by
  have hprob_par := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hprob_even : IsProbabilityMeasure (evenParetoMeasure α) := by
    rw [evenParetoMeasure_def]
    exact (Measure.isProbabilityMeasure_map_iff measurable_evenParetoRound.aemeasurable).mpr
      hprob_par
  let L : ℝ → ℝ := fun t ↦ if 0 < t then (evenParetoMeasure α).real (Set.Ioi t) * t ^ α else 2 ^ α
  have hL_lim : Tendsto L atTop (𝓝 (2 ^ α)) := by
    have htail_par (u : ℝ) (hu : 1 ≤ u) : (paretoMeasure 1 α).real (Set.Ioi u) = u ^ (-α) := by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
        TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα u,
        ite_eq_right (not_lt.mpr hu), sub_sub_cancel, one_div, Real.inv_rpow (by linarith),
        ← Real.rpow_neg (by linarith)]
    have hrpow (t a : ℝ) (ht : 0 < t) (ha : 0 < a) : (t * a) ^ (-α) * t ^ α = a ^ (-α) := by
      rw [Real.mul_rpow ht.le ha.le, mul_comm (t ^ (-α)), mul_assoc, ← Real.rpow_add ht,
        neg_add_cancel, Real.rpow_zero, mul_one]
    have hlow : Tendsto (fun t : ℝ ↦ (t / 2 + 1) ^ (-α) * t ^ α) atTop (𝓝 (2 ^ α)) := by
      have hbase : Tendsto (fun t : ℝ ↦ (2⁻¹ + t⁻¹) ^ (-α)) atTop (𝓝 ((2⁻¹ + 0) ^ (-α))) :=
        (tendsto_const_nhds.add tendsto_inv_atTop_zero).rpow_const (Or.inl (by norm_num))
      rw [add_zero, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv] at hbase
      refine hbase.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      dsimp only
      rw [show t / 2 + 1 = t * (2⁻¹ + t⁻¹) by field_simp [ht.ne'], hrpow t _ ht (by positivity)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
      have ht_pos : 0 < t := two_pos.trans_le ht
      dsimp only [L]; rw [ite_eq_left ht_pos]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht_pos.le α)
      rw [← htail_par (t / 2 + 1) (by linarith), evenParetoMeasure_def,
        map_measureReal_apply measurable_evenParetoRound measurableSet_Ioi]
      exact measureReal_mono fun x hx ↦ by
        change t < 2 * (⌊max x 1⌋₊ : ℝ)
        rw [max_eq_left (by linarith [mem_Ioi.mp hx])]
        linarith [mem_Ioi.mp hx, Nat.lt_floor_add_one x]
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
      have ht_pos : 0 < t := two_pos.trans_le ht
      dsimp only [L]; rw [ite_eq_left ht_pos]
      have hmeas_le : (evenParetoMeasure α).real (Set.Ioi t) ≤ (t / 2) ^ (-α) := by
        rw [← htail_par (t / 2) (by linarith), evenParetoMeasure_def,
          map_measureReal_apply measurable_evenParetoRound measurableSet_Ioi]
        exact measureReal_mono fun x hx ↦ by
          have hlt : t / 2 < (⌊max x 1⌋₊ : ℝ) := by linarith [show t < 2 * (⌊max x 1⌋₊ : ℝ) from hx]
          rcases lt_max_iff.mp (hlt.trans_le (Nat.floor_le (le_max_of_le_right zero_le_one))) with
            h | h <;> [exact h; linarith]
      calc (evenParetoMeasure α).real (Set.Ioi t) * t ^ α
          ≤ (t / 2) ^ (-α) * t ^ α :=
            mul_le_mul_of_nonneg_right hmeas_le (Real.rpow_nonneg ht_pos.le α)
        _ = 2 ^ α := by
            rw [div_eq_mul_inv, hrpow t _ ht_pos (by norm_num), Real.inv_rpow two_pos.le,
              Real.rpow_neg two_pos.le, inv_inv]
  refine ⟨L, Measure.hasRegularlyVaryingRightTail_iff.mpr ⟨hprob_even, ?_,
    Asymptotics.IsSlowlyVarying.of_tendsto_nhds (Real.rpow_pos_of_pos two_pos α) hL_lim,
    fun t ht ↦ ?_⟩, hL_lim⟩
  · rw [evenParetoMeasure_def, Measure.map_apply measurable_evenParetoRound measurableSet_Iic,
      show evenParetoRound ⁻¹' Set.Iic 0 = ∅ by
        ext x; simp only [mem_preimage, mem_Iic, evenParetoRound_apply, mem_empty_iff_false,
          iff_false]
        have : (1 : ℝ) ≤ (⌊max x 1⌋₊ : ℝ) := by
          exact_mod_cast (Nat.le_floor_iff (zero_le_one.trans (le_max_right x 1))).mpr (by simp)
        linarith,
      measure_empty]
  · dsimp only [L]
    rw [ite_eq_left ht, mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, mul_one]

private lemma isLatticeSpan_evenParetoNNRealMeasure (α : ℝ) :
    (evenParetoNNRealMeasure α).IsLatticeSpan 2 := by
  refine ⟨two_pos, ?_⟩
  rw [evenParetoNNRealMeasure_def]
  exact (ae_map_iff (p := fun y ↦ y ∈ Set.range fun n : ℕ ↦ (n : ℝ≥0) * 2)
    measurable_evenParetoRoundNNReal.aemeasurable (countable_range _).measurableSet).mpr
    (Eventually.of_forall fun x ↦ ⟨⌊max x 1⌋₊, by rw [evenParetoRoundNNReal_apply, mul_comm]⟩)

/-- For $\alpha > 0$ and every $k \in \mathbb{N}$, the renewal function $m_{\mathrm{even}, \alpha}$
of the even-integer rounded Pareto law has zero increment across the unit interval
$(2k + 1/2, 2k + 3/2]$. -/
theorem evenParetoRenewalFun_two_mul_add_three_halves_sub_eq_zero {α : ℝ} (hα : 0 < α) (k : ℕ) :
    evenParetoRenewalFun α (2 * (k : ℝ) + 3 / 2) -
      evenParetoRenewalFun α (2 * (k : ℝ) + 1 / 2) = 0 := by
  have : IsProbabilityMeasure (evenParetoNNRealMeasure α) := by
    rw [evenParetoNNRealMeasure_def]
    exact (Measure.isProbabilityMeasure_map_iff measurable_evenParetoRoundNNReal.aemeasurable).mpr
      (isProbabilityMeasure_paretoMeasure zero_lt_one hα)
  have hspan := isLatticeSpan_evenParetoNNRealMeasure α
  have hmem (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c < 2) : (2 * (k : ℝ) + c).toNNReal ∈
      Set.Ico ((k : ℝ≥0) * 2) (((k + 1 : ℕ) : ℝ≥0) * 2) := by
    rw [Set.mem_Ico, ← NNReal.coe_le_coe, ← NNReal.coe_lt_coe,
      Real.coe_toNNReal _ (by positivity)]
    push_cast; exact ⟨by linarith, by linarith⟩
  rw [evenParetoRenewalFun_apply, evenParetoRenewalFun_apply,
    hspan.renewalFunction_eq_of_mem_Ico (hmem (3 / 2) (by norm_num) (by norm_num)),
    hspan.renewalFunction_eq_of_mem_Ico (hmem (1 / 2) (by norm_num) (by norm_num)), sub_self]

/-- Lattice obstruction to unit-window Erickson renewal density asymptotics: for every
$\alpha \in (0, 2)$, $(m_{\mathrm{even}, \alpha}(t + 1) - m_{\mathrm{even}, \alpha}(t)) /
(c^*(\alpha) / m_{\mu_{\mathrm{even}, \alpha}}(t))$ does not converge to $1$ as $t \to +\infty$. -/
theorem not_tendsto_evenParetoRenewalFun_unit_window_erickson {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 2) :
    ¬ Tendsto (fun t : ℝ ↦
      (evenParetoRenewalFun α (t + 1) - evenParetoRenewalFun α t) /
        (ericksonRenewalConst α / (evenParetoMeasure α).integratedRightTail t))
      atTop (𝓝 1) := by
  intro hlim
  have hseq_top : Tendsto (fun k : ℕ ↦ 2 * (k : ℝ) + 1 / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [show (2 * (k : ℝ) + 1 / 2) + 1 = 2 * (k : ℝ) + 3 / 2 by ring,
        evenParetoRenewalFun_two_mul_add_three_halves_sub_eq_zero hα.1 k, zero_div])
    (hlim.comp hseq_top)
  norm_num at h01

end ProbabilityTheory
