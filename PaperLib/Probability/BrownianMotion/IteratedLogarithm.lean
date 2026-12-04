module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Probability.BrownianMotion.Basic

import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Khintchine's Law of the Iterated Logarithm for Brownian Motion

This module establishes Khintchine's law of the iterated logarithm (LIL) at infinity for
real-valued Brownian motion `W_t`, both in continuous time (`t → ∞`) and along any positive
arithmetic grid (`n * c` as `n → ∞` for `0 < c`), together with one-sided eventually/frequently
oscillation bounds, sharpness of the `√(2 t log log t)` normalization, and a concrete Wiener-space
witness.

## Main declarations

* `ProbabilityTheory.lilScale`, `ProbabilityTheory.lilScale_def`,
  `ProbabilityTheory.lilScale_apply`, `ProbabilityTheory.lilScale_nonneg`,
  `ProbabilityTheory.lilScale_pos`, `ProbabilityTheory.strictMonoOn_lilScale`,
  `ProbabilityTheory.continuousOn_lilScale`, `ProbabilityTheory.tendsto_lilScale_atTop`,
  `ProbabilityTheory.tendsto_lilScale_mul_div`:
  the iterated-logarithm scale `lilScale t = √(2 t log (log t))` and its regularity, monotonicity,
  divergence, and regular-variation scaling asymptotic.
* `ProbabilityTheory.IsBrownianReal.ae_eventually_lt_mul_lilScale`,
  `ProbabilityTheory.IsBrownianReal.ae_eventually_gt_neg_mul_lilScale`,
  `ProbabilityTheory.IsBrownianReal.ae_frequently_gt_mul_lilScale`,
  `ProbabilityTheory.IsBrownianReal.ae_frequently_lt_neg_mul_lilScale`,
  `ProbabilityTheory.IsBrownianReal.ae_limsup_div_lilScale_eq_one`,
  `ProbabilityTheory.IsBrownianReal.ae_liminf_div_lilScale_eq_neg_one`:
  continuous-time Khintchine LIL at `t → ∞`.
* `ProbabilityTheory.IsBrownianReal.ae_frequently_grid_gt_mul_lilScale`,
  `ProbabilityTheory.IsBrownianReal.ae_frequently_grid_lt_neg_mul_lilScale`,
  `ProbabilityTheory.IsBrownianReal.ae_limsup_grid_div_lilScale_eq_one`,
  `ProbabilityTheory.IsBrownianReal.ae_liminf_grid_div_lilScale_eq_neg_one`:
  discrete arithmetic-grid Khintchine LIL along `n * c` (`0 < c`).
* `ProbabilityTheory.IsBrownianReal.ae_tendsto_div_sqrt_mul_log_atTop_zero`,
  `ProbabilityTheory.IsBrownianReal.ae_limsup_abs_div_sqrt_eq_top`,
  `ProbabilityTheory.exists_gluedWiener_iteratedLogarithm_witness`:
  sharpness of the iterated-logarithm scale and concrete Wiener-space witness under standard Lean
  axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. The Iterated-Logarithm Scale -/

/-- The Khintchine iterated-logarithm scale `√(2 t log (log t))`. -/
def lilScale (t : ℝ) : ℝ :=
  Real.sqrt (2 * t * Real.log (Real.log t))

theorem lilScale_def : lilScale = fun t : ℝ ↦ Real.sqrt (2 * t * Real.log (Real.log t)) := by
  rfl

@[simp, grind =]
theorem lilScale_apply (t : ℝ) : lilScale t = Real.sqrt (2 * t * Real.log (Real.log t)) := by
  rfl

/-- The iterated-logarithm scale is nonnegative everywhere on `ℝ`. -/
theorem lilScale_nonneg (t : ℝ) : 0 ≤ lilScale t := by
  rw [lilScale_apply]
  exact Real.sqrt_nonneg _

/-- For `t > exp 1`, `log t > 1`, `log (log t) > 0`, and `lilScale t > 0`. -/
theorem lilScale_pos {t : ℝ} (ht : Real.exp 1 < t) : 0 < lilScale t := by
  rw [lilScale_apply]
  have ht_pos : 0 < t := (Real.exp_pos 1).trans ht
  have hlog : 1 < Real.log t := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) ht
  have hllog : 0 < Real.log (Real.log t) := Real.log_pos hlog
  exact Real.sqrt_pos.mpr (by positivity)

/-- `lilScale` is strictly increasing on `(exp 1, ∞)`. -/
theorem strictMonoOn_lilScale : StrictMonoOn lilScale (Ioi (Real.exp 1)) := by
  intro s hs t ht hst
  rw [mem_Ioi] at hs ht
  have hs_pos : 0 < s := (Real.exp_pos 1).trans hs
  have ht_pos : 0 < t := (Real.exp_pos 1).trans ht
  have hlogs : 1 < Real.log s := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hs
  have hlogt : 1 < Real.log t := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) ht
  have hllogs_pos : 0 < Real.log (Real.log s) := Real.log_pos hlogs
  have hllog_lt : Real.log (Real.log s) < Real.log (Real.log t) :=
    Real.log_lt_log ( zero_lt_one.trans hlogs ) (Real.log_lt_log hs_pos hst)
  rw [lilScale_apply, lilScale_apply]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have h1 : 2 * s * Real.log (Real.log s) < 2 * t * Real.log (Real.log s) := by
    nlinarith
  have h2 : 2 * t * Real.log (Real.log s) < 2 * t * Real.log (Real.log t) := by
    nlinarith
  exact h1.trans h2

/-- `lilScale` is continuous on `(exp 1, ∞)`. -/
theorem continuousOn_lilScale : ContinuousOn lilScale (Ioi (Real.exp 1)) := by
  rw [lilScale_def]
  refine ContinuousOn.sqrt (ContinuousOn.mul (continuousOn_const.mul continuousOn_id) ?_)
  intro t ht
  rw [mem_Ioi] at ht
  have ht_pos : 0 < t := (Real.exp_pos 1).trans ht
  have hlog : 1 < Real.log t := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) ht
  have h1 : ContinuousAt Real.log t := Real.continuousAt_log ht_pos.ne'
  have h2 : ContinuousAt Real.log (Real.log t) :=
    Real.continuousAt_log (zero_lt_one.trans hlog).ne'
  exact (h2.comp h1).continuousWithinAt

/-- `lilScale t → ∞` as `t → ∞`. -/
theorem tendsto_lilScale_atTop : Tendsto lilScale atTop atTop := by
  rw [lilScale_def]
  have hll : Tendsto (fun t : ℝ ↦ Real.log (Real.log t)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have h2t : Tendsto (fun t : ℝ ↦ 2 * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop two_pos tendsto_id
  exact Real.tendsto_sqrt_atTop.comp (h2t.atTop_mul_atTop₀ hll)

/-- Regular variation of `lilScale` of index `1 / 2`:
`lilScale (c * t) / (√c * lilScale t) → 1` as `t → ∞` for every `c > 0`. -/
theorem tendsto_lilScale_mul_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ lilScale (c * t) / (Real.sqrt c * lilScale t)) atTop (𝓝 1) := by
  have hratio_log : Tendsto (fun t : ℝ ↦ Real.log (c * t) / Real.log t) atTop (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.log c / Real.log t + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
    rw [zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 c⁻¹)] with t ht
    have ht1 : 1 < t := (le_max_left 1 c⁻¹).trans_lt ht
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have hlogt_ne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    rw [Real.log_mul hc.ne' ht_pos.ne', add_div, div_self hlogt_ne]
  have hdiff_llog :
      Tendsto (fun t : ℝ ↦ Real.log (Real.log (c * t)) - Real.log (Real.log t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.log (Real.log (c * t) / Real.log t)) atTop
        (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_log
    rw [Real.log_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 c⁻¹)] with t ht
    have ht1 : 1 < t := (le_max_left 1 c⁻¹).trans_lt ht
    have htc : c⁻¹ < t := (le_max_right 1 c⁻¹).trans_lt ht
    have hct1 : 1 < c * t := by
      rw [inv_lt_iff_one_lt_mul₀ hc] at htc
      linarith
    rw [Real.log_div (Real.log_pos hct1).ne' (Real.log_pos ht1).ne']
  have hratio_llog :
      Tendsto (fun t : ℝ ↦ Real.log (Real.log (c * t)) / Real.log (Real.log t)) atTop (𝓝 1) := by
    have hll : Tendsto (fun t : ℝ ↦ Real.log (Real.log t)) atTop atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have h2 : Tendsto (fun t : ℝ ↦
        (Real.log (Real.log (c * t)) - Real.log (Real.log t)) / Real.log (Real.log t) + 1)
        atTop (𝓝 (0 + 1)) :=
      (hdiff_llog.div_atTop hll).add tendsto_const_nhds
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with t ht
    have hlog : 1 < Real.log t := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) ht
    have hll_ne : Real.log (Real.log t) ≠ 0 := (Real.log_pos hlog).ne'
    rw [sub_div, div_self hll_ne, sub_add_cancel]
  have hsqrt :
      Tendsto (fun t : ℝ ↦ Real.sqrt (Real.log (Real.log (c * t)) / Real.log (Real.log t)))
        atTop (𝓝 1) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hratio_llog
    rwa [Real.sqrt_one] at h
  refine hsqrt.congr' ?_
  filter_upwards [eventually_gt_atTop (max (Real.exp 1) (Real.exp 1 / c))] with t ht
  have ht_exp : Real.exp 1 < t := (le_max_left _ _).trans_lt ht
  have hct_exp : Real.exp 1 < c * t := by
    have h := (le_max_right (Real.exp 1) (Real.exp 1 / c)).trans_lt ht
    rw [div_lt_iff₀ hc] at h
    linarith
  have ht_pos : 0 < t := (Real.exp_pos 1).trans ht_exp
  have hll_pos : 0 < Real.log (Real.log t) := by
    refine Real.log_pos ?_
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) ht_exp
  have hllc_pos : 0 < Real.log (Real.log (c * t)) := by
    refine Real.log_pos ?_
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hct_exp
  rw [lilScale_apply, lilScale_apply, ← Real.sqrt_mul hc.le, ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp [hc.ne', ht_pos.ne', hll_pos.ne']

/-! ### 2. Running-Maximum Reflection Tail and Gaussian Increment Bounds -/

section ReflectionAndGaussianBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private lemma supVal_unitIntervalRestrict_smul {Ω' : Type*} {X : ℝ≥0 → Ω' → ℝ}
    (hX : ∀ ω, Continuous (X · ω)) {T : ℝ≥0} (hT : 0 < T) (ω : Ω') :
    √(T : ℝ) *
      (unitIntervalRestrict (fun t ω' ↦ (√(T : ℝ))⁻¹ * X (T * t) ω')
        (fun ω' ↦ continuous_const.mul ((hX ω').comp (continuous_const.mul continuous_id)))
        ω).supVal = processRunningMax X T ω := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hsq_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  let γ := unitIntervalRestrict (fun t ω' ↦ (√(T : ℝ))⁻¹ * X (T * t) ω')
    (fun ω' ↦ continuous_const.mul ((hX ω').comp (continuous_const.mul continuous_id))) ω
  rw [← ContinuousMap.supVal_smul_of_nonneg γ hsq_pos.le, ContinuousMap.supVal_def,
    processRunningMax_def]
  congr 1
  ext y
  simp only [mem_range, ContinuousMap.smul_apply, smul_eq_mul, unitIntervalRestrict_apply, γ,
    ← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul, mem_image, mem_Icc]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨T * ⟨u.1, u.2.1⟩, ⟨bot_le, ?_⟩, rfl⟩
    calc T * ⟨u.1, u.2.1⟩ ≤ T * 1 :=
          mul_le_mul_of_nonneg_left (show (⟨u.1, u.2.1⟩ : ℝ≥0) ≤ 1 from u.2.2) T.2
      _ = T := mul_one T
  · rintro ⟨s, ⟨_, hsT⟩, rfl⟩
    refine ⟨⟨(s : ℝ) / (T : ℝ), div_nonneg s.2 T.2,
      (div_le_one hT_pos).mpr (NNReal.coe_le_coe.mpr hsT)⟩, ?_⟩
    congr 1
    refine NNReal.eq ?_
    change (T : ℝ) * ((s : ℝ) / (T : ℝ)) = (s : ℝ)
    exact mul_div_cancel₀ _ hT_pos.ne'

private lemma hasLaw_processRunningMax_foldedNormal (hW : IsBrownianReal W P)
    {T : ℝ≥0} (hT : 0 < T) :
    HasLaw (processRunningMax W T) (TauCeti.Probability.foldedNormalMeasure 0 √(T : ℝ)) P := by
  classical
  let W' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if Continuous (W · ω) then W t ω else 0
  have hW'_ae : ∀ t, W t =ᵐ[P] W' t := fun t ↦ hW.cont.mono fun ω hω ↦ by simp [W', hω]
  have hW'_cont : ∀ ω, Continuous (W' · ω) := fun ω ↦ by
    by_cases h : Continuous (W · ω) <;> simp [W', h, continuous_const]
  let U : ℝ≥0 → Ω → ℝ := fun t ω ↦ (√(T : ℝ))⁻¹ * W' (T * t) ω
  have hU_pre : IsPreBrownianReal U P := (hW.toIsPreBrownianReal.congr hW'_ae).smul hT.ne'
  have hU_cont : ∀ ω, Continuous (U · ω) := fun ω ↦
    continuous_const.mul ((hW'_cont ω).comp (continuous_const.mul continuous_id))
  have hU_law : HasLaw (unitIntervalRestrict U hU_cont)
      (stdWienerMeasure : Measure C(unitInterval, ℝ)) P :=
    hasLaw_unitIntervalRestrict_stdWienerMeasure hU_pre hU_cont
  let G : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun t ω ↦ (√(T : ℝ))⁻¹ * gluedWienerProcess (T * t) ω
  have hG_pre : IsPreBrownianReal G stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.smul hT.ne'
  have hG_cont : ∀ ω, Continuous (G · ω) := fun ω ↦
    continuous_const.mul
      ((continuous_gluedWienerProcess ω).comp (continuous_const.mul continuous_id))
  have hG_law : HasLaw (unitIntervalRestrict G hG_cont)
      (stdWienerMeasure : Measure C(unitInterval, ℝ)) stdWienerInfinitePi :=
    hasLaw_unitIntervalRestrict_stdWienerMeasure hG_pre hG_cont
  let hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hglued_law := hfilt.hasLaw_processRunningMax_foldedNormalMeasure
    continuous_gluedWienerProcess gluedWienerProcess_zero hT
  let f : C(unitInterval, ℝ) → ℝ := fun γ ↦ √(T : ℝ) * γ.supVal
  have hf_meas : Measurable f := measurable_const.mul ContinuousMap.measurable_supVal
  have hf_G : f ∘ unitIntervalRestrict G hG_cont = processRunningMax gluedWienerProcess T :=
    funext (supVal_unitIntervalRestrict_smul continuous_gluedWienerProcess hT)
  have hf_W' : f ∘ unitIntervalRestrict U hU_cont = processRunningMax W' T :=
    funext (supVal_unitIntervalRestrict_smul hW'_cont hT)
  have hW_ae_eq : processRunningMax W T =ᵐ[P] f ∘ unitIntervalRestrict U hU_cont := by
    filter_upwards [hW.cont] with ω hω
    rw [hf_W']
    simp [processRunningMax_def, W', hω]
  have hmap : P.map (f ∘ unitIntervalRestrict U hU_cont) =
      TauCeti.Probability.foldedNormalMeasure 0 √(T : ℝ) := by
    rw [← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hU_law.aemeasurable,
      hU_law.map_eq, ← hG_law.map_eq,
      AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hG_law.aemeasurable,
      hf_G, hglued_law.map_eq]
  exact (⟨hf_meas.comp_aemeasurable hU_law.aemeasurable, hmap⟩ : HasLaw _ _ P).congr hW_ae_eq

private lemma measureReal_Ici_gaussianReal_eq_gaussianQ {v : ℝ≥0} (hv : 0 < v) (a : ℝ) :
    (gaussianReal 0 v).real (Ici a) = gaussianQ (a / √(v : ℝ)) := by
  have hv_ne : v ≠ 0 := hv.ne'
  have hsingleton : (gaussianReal 0 v).real {a} = 0 := by
    have h0 : gaussianReal 0 v {a} = 0 := by
      rw [gaussianReal_of_var_ne_zero 0 hv_ne]
      exact MeasureTheory.withDensity_absolutelyContinuous _ _ (measure_singleton a)
    simp [measureReal_def, h0]
  have hunion : Ici a = {a} ∪ Ioi a := by
    ext x
    simp [le_iff_eq_or_lt]
  have hdisj : Disjoint ({a} : Set ℝ) (Ioi a) := disjoint_singleton_left.mpr (lt_irrefl a)
  rw [hunion, measureReal_union hdisj measurableSet_Ioi, hsingleton, zero_add,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv_ne a, zero_sub, neg_div,
    gaussianQ_eq_cdf_neg]

private lemma measureReal_exists_Icc_ge_le_exp (hW : IsBrownianReal W P)
    {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | ∃ t ∈ Icc 0 T, a ≤ W t ω} ≤ Real.exp (-(a / √(T : ℝ)) ^ 2 / 2) := by
  have hM_law := hasLaw_processRunningMax_foldedNormal hW hT
  have hset : {ω | ∃ t ∈ Icc 0 T, a ≤ W t ω} =ᵐ[P] processRunningMax W T ⁻¹' Ici a :=
    hW.cont.mono fun ω hω ↦ ⟨fun ⟨t, ht, hta⟩ ↦
        hta.trans (le_processRunningMax_of_mem_Icc hω ht),
      fun hM ↦ by
        obtain ⟨t, ht, hteq⟩ := exists_mem_Icc_eq_processRunningMax hω T
        exact ⟨t, ht, hteq.symm ▸ hM⟩⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  rw [measureReal_congr hset, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hM_law.aemeasurable measurableSet_Ici, hM_law.map_eq,
    TauCeti.Probability.foldedNormalMeasure_of_scale_pos (Real.sqrt_pos.mpr hT_pos),
    show (√(T : ℝ) ^ 2).toNNReal = T by
      ext; rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sq_sqrt hT_pos.le],
    Measure.map_apply continuous_abs.measurable measurableSet_Ici]
  have hsub : (|·| : ℝ → ℝ) ⁻¹' Ici a ⊆ Ici a ∪ Iic (-a) := fun y hy ↦ by
    rcases le_total 0 y with h0 | h0
    · left; rwa [mem_preimage, mem_Ici, abs_of_nonneg h0] at hy
    · right; rw [mem_preimage, mem_Ici, abs_of_nonpos h0] at hy; exact mem_Iic.mpr (by linarith)
  have hneg_eq : (gaussianReal 0 T).real (Iic (-a)) = (gaussianReal 0 T).real (Ici a) := by
    have hsym : (gaussianReal 0 T).map Neg.neg = gaussianReal 0 T := by
      simpa using gaussianReal_map_neg (μ := 0) (v := T)
    rw [← hsym, map_measureReal_apply measurable_neg measurableSet_Iic, hsym]
    have hpre : Neg.neg ⁻¹' Iic (-a) = Ici a := Set.ext fun y ↦ neg_le_neg_iff
    rw [hpre]
  have hxa : 0 ≤ a / √(T : ℝ) := div_nonneg ha (Real.sqrt_nonneg _)
  calc ((gaussianReal 0 T) ((|·| : ℝ → ℝ) ⁻¹' Ici a)).toReal
      ≤ (gaussianReal 0 T).real (Ici a ∪ Iic (-a)) := measureReal_mono hsub
    _ ≤ (gaussianReal 0 T).real (Ici a) + (gaussianReal 0 T).real (Iic (-a)) :=
        measureReal_union_le _ _
    _ = 2 * gaussianQ (a / √(T : ℝ)) := by
        rw [hneg_eq, measureReal_Ici_gaussianReal_eq_gaussianQ hT, two_mul]
    _ ≤ 2 * ((1 / 2) * Real.exp (-(a / √(T : ℝ)) ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (gaussianQ_le_half_mul_exp_neg_sq_div_two hxa) zero_le_two
    _ = Real.exp (-(a / √(T : ℝ)) ^ 2 / 2) := by ring

end ReflectionAndGaussianBounds

/-! ### 3. Continuous-Time Eventually Bounds (Upper LIL Half) -/

section ContinuousUpperBound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Upper half of Khintchine's LIL (eventual form)**: for every `ε > 0`, almost surely
`W t ω < (1 + ε) * lilScale (t : ℝ)` for all sufficiently large `t : ℝ≥0`. -/
theorem IsBrownianReal.ae_eventually_lt_mul_lilScale (hW : IsBrownianReal W P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ t : ℝ≥0 in atTop, W t ω < (1 + ε) * lilScale (t : ℝ) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let η : ℝ := min ε 1
  have hη_pos : 0 < η := lt_min hε zero_lt_one
  have hη_le_ε : η ≤ ε := min_le_left ε 1
  let q : ℝ := 1 + η / 2
  have hq1 : 1 < q := by dsimp [q]; linarith
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq1
  let p : ℝ := (1 + η / 2) ^ 2 / q
  have hp1 : 1 < p := by
    rw [show p = (1 + η / 2) ^ 2 / q from rfl, one_lt_div hq_pos,
      show q = 1 + η / 2 from rfl]
    nlinarith [sq_pos_of_pos hη_pos]
  let tSeq : ℕ → ℝ≥0 := fun k ↦ ⟨q ^ k, pow_nonneg hq_pos.le k⟩
  let E : ℕ → Set Ω := fun k ↦
    {ω | ∃ t ∈ Icc 0 (tSeq (k + 1)), (1 + η / 2) * lilScale (q ^ k) ≤ W t ω}
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, ∀ k ≥ k₀, Real.exp 1 < q ^ k ∧ 1 < (k : ℝ) * Real.log q := by
    have hpow := (tendsto_pow_atTop_atTop_of_one_lt hq1).eventually_gt_atTop (Real.exp 1)
    have hlin : ∀ᶠ k : ℕ in atTop, 1 < (k : ℝ) * Real.log q :=
      ((Filter.Tendsto.atTop_mul_const hlogq_pos tendsto_natCast_atTop_atTop)).eventually_gt_atTop 1
    exact (hpow.and hlin).exists_forall_of_atTop
  have hbound : ∀ n : ℕ,
      P.real (E (n + k₀)) ≤ (Real.log q) ^ (-p) * (((n + k₀ : ℕ) : ℝ) ^ p)⁻¹ := by
    intro n
    let k := n + k₀
    obtain ⟨hk_exp, hk_log⟩ := hk₀ k (Nat.le_add_left k₀ n)
    have ha_nonneg : 0 ≤ (1 + η / 2) * lilScale (q ^ k) :=
      mul_nonneg (by positivity) (lilScale_nonneg _)
    have hT_pos : 0 < tSeq (k + 1) := by
      rw [← NNReal.coe_pos]
      exact pow_pos hq_pos (k + 1)
    have hexp := measureReal_exists_Icc_ge_le_exp hW hT_pos ha_nonneg
    refine hexp.trans ?_
    have hsq_eq :
        -(((1 + η / 2) * lilScale (q ^ k) / √((tSeq (k + 1) : ℝ))) ^ 2) / 2 =
          -p * Real.log ((k : ℝ) * Real.log q) := by
      have hT_coe : (tSeq (k + 1) : ℝ) = q ^ (k + 1) := rfl
      have hqk_ne : q ^ k ≠ 0 := (pow_pos hq_pos k).ne'
      have hrad_nonneg : 0 ≤ 2 * q ^ k * Real.log (Real.log (q ^ k)) := by
        have hll : 0 < Real.log (Real.log (q ^ k)) := by
          rw [Real.log_pow]
          exact Real.log_pos hk_log
        positivity
      rw [hT_coe, div_pow, Real.sq_sqrt (pow_nonneg hq_pos.le (k + 1)), mul_pow,
        lilScale_apply, Real.sq_sqrt hrad_nonneg, Real.log_pow]
      dsimp [p]
      rw [pow_succ]
      field_simp [hq_pos.ne', hqk_ne]
      ring
    have hrhs_eq :
        Real.exp (-p * Real.log ((k : ℝ) * Real.log q)) =
          (Real.log q) ^ (-p) * (((k : ℝ) ^ p)⁻¹) := by
      have hk_pos : 0 < (k : ℝ) := pos_of_mul_pos_left (zero_lt_one.trans hk_log) hlogq_pos.le
      have hprod_pos : 0 < (k : ℝ) * Real.log q := zero_lt_one.trans hk_log
      rw [mul_comm (-p), Real.exp_mul, Real.exp_log hprod_pos,
        Real.mul_rpow hk_pos.le hlogq_pos.le, mul_comm ((k : ℝ) ^ (-p)), Real.rpow_neg hk_pos.le]
    rw [hsq_eq, hrhs_eq]
  have hsum_shift : Summable (fun n : ℕ ↦ P.real (E (n + k₀))) := by
    have hp_sum : Summable (fun k : ℕ ↦ (((k : ℝ) ^ p)⁻¹)) :=
      Real.summable_nat_rpow_inv.mpr hp1
    have hp_shift : Summable (fun n : ℕ ↦ (((n + k₀ : ℕ) : ℝ) ^ p)⁻¹) :=
      (summable_nat_add_iff k₀).mpr hp_sum
    exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hbound
      (hp_shift.mul_left ((Real.log q) ^ (-p)))
  have hsum : Summable (fun k : ℕ ↦ P.real (E k)) :=
    (summable_nat_add_iff k₀).mp hsum_shift
  have htsum : (∑' k : ℕ, P (E k)) ≠ ∞ :=
    (tsum_measure_ne_top_iff_summable_measureReal E).mpr hsum
  filter_upwards [ae_eventually_notMem htsum] with ω hω
  rw [eventually_atTop] at hω ⊢
  obtain ⟨K₁, hK₁⟩ := hω
  let K := max K₁ k₀
  refine ⟨tSeq K, fun t ht ↦ ?_⟩
  have hK_exp : Real.exp 1 < (tSeq K : ℝ) := (hk₀ K (le_max_right K₁ k₀)).1
  have ht_ge_K : q ^ K ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ht
  have ht_exp : Real.exp 1 < (t : ℝ) := hK_exp.trans_le ht_ge_K
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (t : ℝ) < q ^ (K + m + 1) := by
    obtain ⟨m, hm⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt hq1).eventually_gt_atTop (t : ℝ)).exists
    refine ⟨m, hm.trans_le ?_⟩
    exact pow_le_pow_right₀ hq1.le (by omega)
  classical
  let j : ℕ := Nat.find (⟨m, hm⟩ : ∃ m : ℕ, (t : ℝ) < q ^ (K + m + 1))
  have hj_lt : (t : ℝ) < q ^ (K + j + 1) :=
    Nat.find_spec (⟨m, hm⟩ : ∃ m, (t : ℝ) < q ^ (K + m + 1))
  have hj_ge : q ^ (K + j) ≤ (t : ℝ) := by
    rcases eq_or_ne j 0 with hj0 | hj0
    · simpa [hj0] using ht_ge_K
    · have hprev := Nat.find_min (⟨m, hm⟩ : ∃ m, (t : ℝ) < q ^ (K + m + 1))
        (Nat.sub_lt (Nat.pos_of_ne_zero hj0) zero_lt_one)
      push Not at hprev
      have hidx : K + (j - 1) + 1 = K + j := by omega
      rwa [hidx] at hprev
  have hk_ge_K₁ : K₁ ≤ K + j := (le_max_left K₁ k₀).trans (Nat.le_add_right K j)
  have hnotMem : ω ∉ E (K + j) := hK₁ (K + j) hk_ge_K₁
  have ht_mem : t ∈ Icc 0 (tSeq (K + j + 1)) :=
    ⟨bot_le, NNReal.coe_le_coe.mp hj_lt.le⟩
  have hW_lt : W t ω < (1 + η / 2) * lilScale (q ^ (K + j)) := by
    by_contra hge
    exact hnotMem ⟨t, ht_mem, not_lt.mp hge⟩
  have hqj_exp : Real.exp 1 < q ^ (K + j) :=
    hK_exp.trans_le (pow_le_pow_right₀ hq1.le (Nat.le_add_right K j))
  have hlil_le : lilScale (q ^ (K + j)) ≤ lilScale (t : ℝ) :=
    strictMonoOn_lilScale.monotoneOn hqj_exp ht_exp hj_ge
  have hlil_pos : 0 < lilScale (t : ℝ) := lilScale_pos ht_exp
  calc W t ω < (1 + η / 2) * lilScale (q ^ (K + j)) := hW_lt
    _ ≤ (1 + η / 2) * lilScale (t : ℝ) :=
        mul_le_mul_of_nonneg_left hlil_le (by positivity)
    _ < (1 + ε) * lilScale (t : ℝ) :=
        mul_lt_mul_of_pos_right (by linarith) hlil_pos

/-- **Lower eventual bound from Khintchine's LIL**: for every `ε > 0`, almost surely
`-(1 + ε) * lilScale (t : ℝ) < W t ω` for all sufficiently large `t : ℝ≥0`. -/
theorem IsBrownianReal.ae_eventually_gt_neg_mul_lilScale (hW : IsBrownianReal W P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ t : ℝ≥0 in atTop, -(1 + ε) * lilScale (t : ℝ) < W t ω := by
  filter_upwards [hW.neg.ae_eventually_lt_mul_lilScale hε] with ω hω
  exact hω.mono fun t ht ↦ by
    change -W t ω < (1 + ε) * lilScale (t : ℝ) at ht
    linarith

end ContinuousUpperBound

/-! ### 4. Discrete Arithmetic-Grid Oscillation Bounds (Lower LIL Half) -/

section DiscreteGridLowerBound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private lemma gaussianQ_ge_inv_of_rpow_lt_one {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 1) :
    ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u ≥ u₀, u⁻¹ ≤ gaussianQ (θ * √(2 * Real.log u)) := by
  let α : ℝ := 1 - θ ^ 2
  have hα_pos : 0 < α := by dsimp [α]; nlinarith
  have hlim : Tendsto (fun u : ℝ ↦
      4 * √(Real.pi) * (Real.log u) ^ (1 / 2 : ℝ) / u ^ α) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (half_pos hα_pos)).tendsto_div_nhds_zero
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp h
    rw [Real.sqrt_zero] at hsq
    have hmul := (tendsto_const_nhds (x := 4 * √(Real.pi))).mul
      (hsq.mul ((tendsto_rpow_atTop (show (0 : ℝ) < 3 * α / 4 by positivity)).inv_tendsto_atTop))
    rw [mul_zero, mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with u hu
    have hu_pos : 0 < u := zero_lt_one.trans hu
    have hlog_pos : 0 < Real.log u := Real.log_pos hu
    rw [Function.comp_apply, Real.sqrt_div hlog_pos.le, ← Real.sqrt_eq_rpow]
    have hpow : u ^ α = √(u ^ (α / 2)) * u ^ (3 * α / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu_pos.le, ← Real.rpow_add hu_pos]
      congr 1; ring
    rw [hpow, Pi.inv_apply]
    field_simp [(Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hu_pos _)).ne',
      (Real.rpow_pos_of_pos hu_pos _).ne']
  obtain ⟨u₁, hu₁⟩ :=
    (hlim.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  refine ⟨max u₁ (Real.exp (1 / (2 * θ ^ 2))),
    (lt_of_lt_of_le (lt_add_of_pos_left 1 (by positivity))
      (Real.add_one_le_exp _)).trans_le (le_max_right _ _), fun u hu ↦ ?_⟩
  have hu_ge₁ : u₁ ≤ u := (le_max_left _ _).trans hu
  have hu_exp : Real.exp (1 / (2 * θ ^ 2)) ≤ u := (le_max_right _ _).trans hu
  have hu_pos : 0 < u := (Real.exp_pos _).trans_le hu_exp
  let y : ℝ := θ * √(2 * Real.log u)
  have hy_ge1 : 1 ≤ y ^ 2 := by
    have hlog_ge : 1 / (2 * θ ^ 2) ≤ Real.log u := by
      rw [← Real.log_exp (1 / (2 * θ ^ 2))]
      exact Real.log_le_log (Real.exp_pos _) hu_exp
    have hlog_nonneg : 0 ≤ 2 * Real.log u := by
      have : 0 < 1 / (2 * θ ^ 2) := by positivity
      linarith
    dsimp [y]
    rw [mul_pow, Real.sq_sqrt hlog_nonneg]
    exact (div_le_iff₀ (by positivity : 0 < 2 * θ ^ 2)).mp hlog_ge |>.trans_eq (by ring)
  have hy_pos : 0 < y := mul_pos hθ_pos (Real.sqrt_pos.mpr (by
    by_contra hle
    have h0 : y = 0 := by dsimp [y]; rw [Real.sqrt_eq_zero'.mpr (not_lt.mp hle), mul_zero]
    linarith [show y ^ 2 = 0 by rw [h0]; ring]))
  have hgordon : y / (2 * y ^ 2) * gaussianPDFReal 0 1 y ≤ gaussianQ y := by
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
    refine mul_le_mul_of_nonneg_right ?_ (by
      rw [gaussianPDFReal_def]; positivity)
    exact (div_le_div_of_nonneg_left hy_pos.le (by positivity) (by linarith)).trans
      (div_add_one_lt_millsRatio y).le
  refine le_trans ?_ hgordon
  have hpdf_eq : gaussianPDFReal 0 1 y = (√(2 * Real.pi))⁻¹ * u ^ (-(θ ^ 2)) := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 1
    have hy2 : -y ^ 2 / 2 = -(θ ^ 2) * Real.log u := by
      dsimp [y]
      have hnonneg : 0 ≤ 2 * Real.log u := by
        by_contra hlt
        have : y = 0 := by dsimp [y]; rw [Real.sqrt_eq_zero'.mpr (not_le.mp hlt).le, mul_zero]
        linarith [show y ^ 2 = 0 by rw [this]; ring]
      rw [mul_pow, Real.sq_sqrt hnonneg]; ring
    rw [hy2, Real.rpow_def_of_pos hu_pos]; ring_nf
  rw [hpdf_eq]
  have hlog_pos : 0 < Real.log u := by
    by_contra hle
    have : y = 0 := by
      dsimp [y]
      rw [Real.sqrt_eq_zero'.mpr (by linarith [not_lt.mp hle]), mul_zero]
    linarith [show y ^ 2 = 0 by rw [this]; ring]
  have hbound1 := (hu₁ u hu_ge₁).le
  rw [div_le_one (Real.rpow_pos_of_pos hu_pos α), ← Real.sqrt_eq_rpow] at hbound1
  have hθ_ge : y / (2 * y ^ 2) = (2 * θ * √(2 * Real.log u))⁻¹ := by
    dsimp [y]; field_simp [hy_pos.ne']
  rw [hθ_ge]
  have hden_le : 2 * θ * √(2 * Real.log u) * √(2 * Real.pi) ≤ 4 * √(Real.pi) * √(Real.log u) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
    have hsq2 : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt zero_le_two
    calc 2 * θ * (√2 * √(Real.log u)) * (√2 * √Real.pi)
        = 4 * θ * √Real.pi * √(Real.log u) := by
          linear_combination 2 * θ * √(Real.log u) * √Real.pi * hsq2
      _ ≤ 4 * 1 * √Real.pi * √(Real.log u) := by gcongr
      _ = 4 * √Real.pi * √(Real.log u) := by ring
  have hstep :
      (4 * √Real.pi * √(Real.log u))⁻¹ * u ^ (-(θ ^ 2)) ≤
        (2 * θ * √(2 * Real.log u))⁻¹ * ((√(2 * Real.pi))⁻¹ * u ^ (-(θ ^ 2))) := by
    rw [← mul_assoc, ← mul_inv]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hden_le)
      (Real.rpow_nonneg hu_pos.le _)
  refine le_trans ?_ hstep
  rw [← Real.rpow_neg_one]
  have hadd : u ^ α * u ^ (-1 : ℝ) = u ^ (-(θ ^ 2)) := by
    rw [← Real.rpow_add hu_pos]; congr 1; dsimp [α]; ring
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc u ^ (-1 : ℝ) * (4 * √Real.pi * √(Real.log u))
      ≤ u ^ (-1 : ℝ) * u ^ α := mul_le_mul_of_nonneg_left hbound1 (Real.rpow_nonneg hu_pos.le _)
    _ = u ^ (-(θ ^ 2)) := by rw [mul_comm, hadd]

private lemma not_summable_geometric_increment_tail (hW : IsBrownianReal W P)
    {c : ℝ≥0} (hc : 0 < c) {M : ℕ} (hM2 : 2 ≤ M) {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 1) :
    let gSeq : ℕ → ℝ≥0 := fun k ↦ ((M ^ k : ℕ) : ℝ≥0) * c
    let vSeq : ℕ → ℝ≥0 := fun k ↦ gSeq (k + 1) - gSeq k
    let thr : ℕ → ℝ := fun k ↦
      θ * √(2 * (vSeq k : ℝ) * Real.log (Real.log (gSeq (k + 1) : ℝ)))
    ∀ᵐ ω ∂P, ∃ᶠ k : ℕ in atTop, thr k ≤ W (gSeq (k + 1)) ω - W (gSeq k) ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr hc
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (zero_lt_two.trans_le hM2)
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (one_lt_two.trans_le hM2)
  intro gSeq vSeq thr
  have hgSeq_mono : Monotone gSeq := fun i j hij ↦
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_right (by omega) hij) c.2
  let dX : ℕ → Ω → ℝ := fun k ω ↦ W (gSeq (k + 1)) ω - W (gSeq k) ω
  have hdX_indep : iIndepFun dX P := hW.toIsPreBrownianReal.hasIndepIncrements.nat hgSeq_mono
  have hdX_aemeas : ∀ k, AEMeasurable (dX k) P :=
    fun k ↦ (hW.toIsPreBrownianReal.aemeasurable _).sub (hW.toIsPreBrownianReal.aemeasurable _)
  let dX' : ℕ → Ω → ℝ := fun k ↦ (hdX_aemeas k).mk (dX k)
  have hdX'_meas : ∀ k, Measurable (dX' k) := fun k ↦ (hdX_aemeas k).measurable_mk
  have hdX'_ae : ∀ k, dX k =ᵐ[P] dX' k := fun k ↦ (hdX_aemeas k).ae_eq_mk
  have hdX'_indep : iIndepFun dX' P := hdX_indep.congr hdX'_ae
  have hvSeq_pos : ∀ k, 0 < vSeq k := fun k ↦ by
    dsimp [vSeq, gSeq]
    rw [tsub_pos_iff_lt]
    refine mul_lt_mul_of_pos_right ?_ hc
    exact_mod_cast Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
  have hdX'_law : ∀ k, HasLaw (dX' k) (gaussianReal 0 (vSeq k)) P := fun k ↦ by
    have hsub := hW.toIsPreBrownianReal.hasLaw_sub (gSeq (k + 1)) (gSeq k)
    have hnndist : nndist (gSeq (k + 1)).1 (gSeq k).1 = vSeq k := by
      apply NNReal.eq
      have hle : gSeq k ≤ gSeq (k + 1) := hgSeq_mono (Nat.le_succ k)
      change dist (gSeq (k + 1) : ℝ) (gSeq k : ℝ) = ((gSeq (k + 1) - gSeq k : ℝ≥0) : ℝ)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)),
        NNReal.coe_sub hle]
    rw [hnndist] at hsub
    exact hsub.congr (hdX'_ae k).symm
  let A : ℕ → Set Ω := fun k ↦ dX' k ⁻¹' Ici (thr k)
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ hdX'_meas k measurableSet_Ici
  have hA_pair : Pairwise (fun i j ↦ IndepSet (A i) (A j) P) := fun i j hij ↦
    (indepFun_iff_indepSet_preimage (hdX'_meas i) (hdX'_meas j)).mp
      (hdX'_indep.indepFun hij) _ _ measurableSet_Ici measurableSet_Ici
  obtain ⟨u₀, hu₀_gt1, hu₀_bound⟩ := gaussianQ_ge_inv_of_rpow_lt_one hθ_pos hθ_lt
  have hg_atTop : Tendsto (fun k : ℕ ↦ (gSeq k : ℝ)) atTop atTop :=
    (Filter.Tendsto.atTop_mul_const hc_pos (tendsto_pow_atTop_atTop_of_one_lt hM1)).congr
      fun k ↦ by simp [gSeq]
  have hlog_atTop : Tendsto (fun k : ℕ ↦ Real.log (gSeq (k + 1) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (hg_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨k₁, hk₁⟩ := (hlog_atTop.eventually_ge_atTop u₀).exists_forall_of_atTop
  have hnot_sum : ¬ Summable (fun k : ℕ ↦ P.real (A k)) := by
    intro hsumA
    have hsum_shift : Summable (fun k : ℕ ↦ P.real (A (k + k₁))) :=
      (summable_nat_add_iff k₁).mpr hsumA
    have hlower : ∀ k : ℕ,
        (Real.log (M : ℝ) + |Real.log (c : ℝ)| + 1)⁻¹ * (((k + k₁ + 1 : ℕ) : ℝ)⁻¹) ≤
          P.real (A (k + k₁)) := fun k ↦ by
      let m := k + k₁
      have hu_ge := hk₁ m (Nat.le_add_left k₁ k)
      have hprob : P.real (A m) = gaussianQ (thr m / √(vSeq m : ℝ)) := by
        dsimp [A]
        rw [measureReal_def, ← Measure.map_apply (hdX'_meas m) measurableSet_Ici,
          (hdX'_law m).map_eq, ← measureReal_def,
          measureReal_Ici_gaussianReal_eq_gaussianQ (hvSeq_pos m)]
      have hv_pos : (0 : ℝ) < (vSeq m : ℝ) := NNReal.coe_pos.mpr (hvSeq_pos m)
      have hratio_eq :
          thr m / √(vSeq m : ℝ) = θ * √(2 * Real.log (Real.log (gSeq (m + 1) : ℝ))) := by
        dsimp [thr]
        rw [show 2 * (vSeq m : ℝ) * Real.log (Real.log (gSeq (m + 1) : ℝ)) =
            (vSeq m : ℝ) * (2 * Real.log (Real.log (gSeq (m + 1) : ℝ))) by ring,
          Real.sqrt_mul hv_pos.le]
        field_simp [(Real.sqrt_pos.mpr hv_pos).ne']
      rw [hprob, hratio_eq]
      refine le_trans ?_ (hu₀_bound (Real.log (gSeq (m + 1) : ℝ)) hu_ge)
      have hlog_pos : 0 < Real.log (gSeq (m + 1) : ℝ) := zero_lt_one.trans (hu₀_gt1.trans_le hu_ge)
      have hlog_le :
          Real.log (gSeq (m + 1) : ℝ) ≤
            (Real.log (M : ℝ) + |Real.log (c : ℝ)| + 1) * ((m + 1 : ℕ) : ℝ) := by
        have hg_eq : (gSeq (m + 1) : ℝ) = (M : ℝ) ^ (m + 1) * (c : ℝ) := by simp [gSeq]
        rw [hg_eq, Real.log_mul (pow_pos hM_pos _).ne' hc_pos.ne', Real.log_pow]
        have hm1_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith [le_abs_self (Real.log (c : ℝ)), Real.log_pos hM1, abs_nonneg (Real.log (c : ℝ))]
      rw [← mul_inv]
      exact inv_anti₀ hlog_pos hlog_le
    have hne : 0 < Real.log (M : ℝ) + |Real.log (c : ℝ)| + 1 := by
      linarith [Real.log_pos hM1, abs_nonneg (Real.log (c : ℝ))]
    have hharm_shift : Summable (fun k : ℕ ↦ (((k + (k₁ + 1) : ℕ) : ℝ)⁻¹)) := by
      have h1 := (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hlower hsum_shift).mul_left
        (Real.log (M : ℝ) + |Real.log (c : ℝ)| + 1)
      exact h1.congr fun k ↦ by rw [← mul_assoc, mul_inv_cancel₀ hne.ne', one_mul, Nat.add_assoc]
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff (k₁ + 1)).mp hharm_shift)
  have hBC : P (limsup A atTop) = 1 :=
    measure_limsup_eq_one_of_pairwise_indepSet_of_not_summable hA_meas hA_pair hnot_sum
  have hlimsup_meas : MeasurableSet (limsup A atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun i ↦
      MeasurableSet.iUnion fun _ ↦ hA_meas i
  have hmem : limsup A atTop ∈ ae P := (mem_ae_iff_prob_eq_one hlimsup_meas).mpr hBC
  filter_upwards [hmem, ae_all_iff.mpr hdX'_ae] with ω hω heq
  exact (mem_limsup_iff_frequently_mem.mp hω).mono fun k hk ↦ by
    have h : thr k ≤ dX' k ω := hk
    rwa [← heq k] at h

/-- **Discrete arithmetic-grid Khintchine LIL (frequently upper form)**: for any step size
`c : ℝ≥0` (`0 < c`) and any `ε > 0`, almost surely
`(1 - ε) * lilScale ((n : ℝ) * (c : ℝ)) < W (n * c) ω` for infinitely many `n : ℕ`. -/
theorem IsBrownianReal.ae_frequently_grid_gt_mul_lilScale (hW : IsBrownianReal W P)
    {c : ℝ≥0} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop,
      (1 - ε) * lilScale ((n : ℝ) * (c : ℝ)) < W ((n : ℝ≥0) * c) ω := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr hc
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left ε (1 / 2)
  let θ : ℝ := 1 - δ / 2
  have hθ_pos : 0 < θ := by
    have : δ ≤ 1 / 2 := min_le_right ε (1 / 2)
    dsimp [θ]; linarith
  have hθ_lt : θ < 1 := by dsimp [θ]; linarith
  obtain ⟨M, hM2, hM_gap⟩ :
      ∃ M : ℕ, 2 ≤ M ∧ 1 - δ < √(1 - (M : ℝ)⁻¹) * θ - 4 / √(M : ℝ) := by
    have hinv : Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hsq : Tendsto (fun M : ℕ ↦ √(1 - (M : ℝ)⁻¹)) atTop (𝓝 (√(1 - 0))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.sub hinv)
    have hdiv : Tendsto (fun M : ℕ ↦ 4 / √(M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hlim := (hsq.mul (tendsto_const_nhds (x := θ))).sub hdiv
    have htarget : 1 - δ < √(1 - 0) * θ - 0 := by
      have h1 : √((1 : ℝ) - 0) = 1 := by simp
      rw [h1, one_mul, sub_zero]; dsimp [θ]; linarith
    obtain ⟨M₀, hM₀⟩ := (hlim.eventually (lt_mem_nhds htarget)).exists_forall_of_atTop
    exact ⟨max M₀ 2, le_max_right M₀ 2, hM₀ (max M₀ 2) (le_max_left M₀ 2)⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (zero_lt_two.trans_le hM2)
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (one_lt_two.trans_le hM2)
  let gSeq : ℕ → ℝ≥0 := fun k ↦ ((M ^ k : ℕ) : ℝ≥0) * c
  have hgSeq_mono : Monotone gSeq := fun i j hij ↦
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_right (by omega) hij) c.2
  have hg_atTop : Tendsto (fun k : ℕ ↦ (gSeq k : ℝ)) atTop atTop :=
    (Filter.Tendsto.atTop_mul_const hc_pos (tendsto_pow_atTop_atTop_of_one_lt hM1)).congr
      fun k ↦ by simp [gSeq]
  obtain ⟨k₁, hk₁⟩ :
      ∃ k₁ : ℕ, ∀ k ≥ k₁, Real.exp 1 < (gSeq k : ℝ) ∧
        lilScale (gSeq k : ℝ) / lilScale (gSeq (k + 1) : ℝ) ≤ 2 / √(M : ℝ) := by
    have hscale_lim :
        Tendsto (fun k : ℕ ↦ lilScale (gSeq k : ℝ) / lilScale (gSeq (k + 1) : ℝ))
          atTop (𝓝 (1 / √(M : ℝ))) := by
      have hinv := (((tendsto_const_nhds (x := √(M : ℝ))).mul
        ((tendsto_lilScale_mul_div hM_pos).comp hg_atTop)).inv₀
        (by positivity : √(M : ℝ) * 1 ≠ 0))
      rw [mul_one] at hinv; rw [one_div]
      refine hinv.congr' ?_
      filter_upwards [hg_atTop.eventually_gt_atTop (Real.exp 1)] with k hk
      rw [Function.comp_apply]
      have hg_succ : (gSeq (k + 1) : ℝ) = (M : ℝ) * (gSeq k : ℝ) := by
        simp [gSeq, pow_succ]; ring
      have hsucc_exp : Real.exp 1 < (gSeq (k + 1) : ℝ) := by
        rw [hg_succ]
        exact (by simpa using hk : Real.exp 1 < 1 * (gSeq k : ℝ)).trans
          (mul_lt_mul_of_pos_right hM1 ((Real.exp_pos 1).trans hk))
      rw [hg_succ]
      field_simp [(lilScale_pos hk).ne', (lilScale_pos hsucc_exp).ne',
        (Real.sqrt_pos.mpr hM_pos).ne']
    have htwo : 1 / √(M : ℝ) < 2 / √(M : ℝ) :=
      div_lt_div_of_pos_right one_lt_two (Real.sqrt_pos.mpr hM_pos)
    exact ((hg_atTop.eventually_gt_atTop (Real.exp 1)).and
      (hscale_lim.eventually (gt_mem_nhds htwo) |>.mono fun _ h ↦ h.le)).exists_forall_of_atTop
  filter_upwards [not_summable_geometric_increment_tail hW hc hM2 hθ_pos hθ_lt,
    hW.ae_eventually_gt_neg_mul_lilScale (ε := 1) zero_lt_one] with ω hfreq hlow
  rw [eventually_atTop] at hlow
  obtain ⟨T₀, hT₀⟩ := hlow
  have hg_atTop_nn : Tendsto gSeq atTop atTop := NNReal.tendsto_coe_atTop.mp hg_atTop
  obtain ⟨k₂, hk₂⟩ := (hg_atTop_nn.eventually_ge_atTop T₀).exists_forall_of_atTop
  rw [frequently_atTop] at hfreq ⊢
  intro N
  obtain ⟨k, hk_ge, hdX_ge⟩ := hfreq (max (max k₁ k₂) N)
  have hk_ge₁ : k₁ ≤ k := ((le_max_left k₁ k₂).trans (le_max_left _ N)).trans hk_ge
  have hk_ge₂ : k₂ ≤ k := ((le_max_right k₁ k₂).trans (le_max_left _ N)).trans hk_ge
  refine ⟨M ^ (k + 1), ?_, ?_⟩
  · have : k + 1 ≤ M ^ (k + 1) := (Nat.lt_pow_self (by omega : 1 < M)).le
    have : N ≤ k := (le_max_right _ N).trans hk_ge
    omega
  · change (1 - ε) * lilScale (gSeq (k + 1) : ℝ) < W (gSeq (k + 1)) ω
    have hWk_gt : -2 * lilScale (gSeq k : ℝ) < W (gSeq k) ω := by
      linarith [hT₀ (gSeq k) (hk₂ k hk_ge₂)]
    obtain ⟨hk_exp, hratio_le⟩ := hk₁ k hk_ge₁
    have hsucc_exp : Real.exp 1 < (gSeq (k + 1) : ℝ) :=
      hk_exp.trans_le (NNReal.coe_le_coe.mpr (hgSeq_mono (Nat.le_succ k)))
    have hlil_succ_pos : 0 < lilScale (gSeq (k + 1) : ℝ) := lilScale_pos hsucc_exp
    have hthr_eq :
        θ * √(2 * ((gSeq (k + 1) - gSeq k : ℝ≥0) : ℝ) *
            Real.log (Real.log (gSeq (k + 1) : ℝ))) =
          √(1 - (M : ℝ)⁻¹) * θ * lilScale (gSeq (k + 1) : ℝ) := by
      rw [lilScale_apply]
      have hv_eq : ((gSeq (k + 1) - gSeq k : ℝ≥0) : ℝ) =
          (1 - (M : ℝ)⁻¹) * (gSeq (k + 1) : ℝ) := by
        rw [NNReal.coe_sub (hgSeq_mono (Nat.le_succ k))]
        simp [gSeq, pow_succ]; field_simp [hM_pos.ne']
      rw [hv_eq, show 2 * ((1 - (M : ℝ)⁻¹) * (gSeq (k + 1) : ℝ)) *
          Real.log (Real.log (gSeq (k + 1) : ℝ)) =
          (1 - (M : ℝ)⁻¹) * (2 * (gSeq (k + 1) : ℝ) *
            Real.log (Real.log (gSeq (k + 1) : ℝ))) by ring,
        Real.sqrt_mul (sub_nonneg.mpr (inv_le_one_of_one_le₀ hM1.le))]
      ring
    have hlil_k_le : lilScale (gSeq k : ℝ) ≤ (2 / √(M : ℝ)) * lilScale (gSeq (k + 1) : ℝ) :=
      (div_le_iff₀ hlil_succ_pos).mp hratio_le
    calc (1 - ε) * lilScale (gSeq (k + 1) : ℝ)
        ≤ (1 - δ) * lilScale (gSeq (k + 1) : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hlil_succ_pos.le
      _ < (√(1 - (M : ℝ)⁻¹) * θ - 4 / √(M : ℝ)) * lilScale (gSeq (k + 1) : ℝ) :=
          mul_lt_mul_of_pos_right hM_gap hlil_succ_pos
      _ = θ * √(2 * ((gSeq (k + 1) - gSeq k : ℝ≥0) : ℝ) *
            Real.log (Real.log (gSeq (k + 1) : ℝ))) -
            2 * ((2 / √(M : ℝ)) * lilScale (gSeq (k + 1) : ℝ)) := by
          rw [hthr_eq]; ring
      _ ≤ (W (gSeq (k + 1)) ω - W (gSeq k) ω) - 2 * lilScale (gSeq k : ℝ) := by linarith
      _ < W (gSeq (k + 1)) ω := by linarith

/-- **Discrete arithmetic-grid Khintchine LIL (frequently lower form)**: for any `c : ℝ≥0`
(`0 < c`) and any `ε > 0`, almost surely `W (n * c) ω < -(1 - ε) * lilScale ((n : ℝ) * (c : ℝ))`
for infinitely many `n : ℕ`. -/
theorem IsBrownianReal.ae_frequently_grid_lt_neg_mul_lilScale (hW : IsBrownianReal W P)
    {c : ℝ≥0} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop,
      W ((n : ℝ≥0) * c) ω < -(1 - ε) * lilScale ((n : ℝ) * (c : ℝ)) := by
  filter_upwards [hW.neg.ae_frequently_grid_gt_mul_lilScale hc hε] with ω hω
  exact hω.mono fun n hn ↦ by
    change (1 - ε) * lilScale ((n : ℝ) * (c : ℝ)) < -W ((n : ℝ≥0) * c) ω at hn
    linarith

end DiscreteGridLowerBound

/-! ### 5. Khintchine's Law of the Iterated Logarithm (Continuous & Discrete) -/

section IteratedLogarithmTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private lemma ereal_limsup_eq_one_of_bounds {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hup : ∀ k : ℕ, ∀ᶠ i in l, f i < 1 + 1 / ((k : ℝ) + 1))
    (hlow : ∀ k : ℕ, ∃ᶠ i in l, 1 - 1 / ((k : ℝ) + 1) < f i) :
    Filter.limsup (fun i ↦ (f i : EReal)) l = 1 := by
  refine le_antisymm ?_ ?_
  · rw [Filter.limsup_le_iff]
    intro y hy
    obtain ⟨z, hz1, hzy⟩ := EReal.exists_between_coe_real hy
    have hz_gt1 : 1 < z := by exact_mod_cast hz1
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (z - 1))
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep : 1 + 1 / ((k : ℝ) + 1) < z := by
      have h1 : 1 / (z - 1) < (k : ℝ) + 1 := hk.trans (lt_add_one (k : ℝ))
      have h2 : 1 / ((k : ℝ) + 1) < z - 1 :=
        (div_lt_iff₀ hk_pos).mpr
          (((div_lt_iff₀ (sub_pos.mpr hz_gt1)).mp h1).trans_eq (mul_comm _ _))
      linarith
    exact (hup k).mono fun i hi ↦ (EReal.coe_lt_coe_iff.mpr (hi.trans hstep)).trans hzy
  · rw [Filter.le_limsup_iff]
    intro y hy
    obtain ⟨z, hyz, hz1⟩ := EReal.exists_between_coe_real hy
    have hz_lt1 : z < 1 := by exact_mod_cast hz1
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - z))
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep : z < 1 - 1 / ((k : ℝ) + 1) := by
      have h1 : 1 / (1 - z) < (k : ℝ) + 1 := hk.trans (lt_add_one (k : ℝ))
      have h2 : 1 / ((k : ℝ) + 1) < 1 - z :=
        (div_lt_iff₀ hk_pos).mpr
          (((div_lt_iff₀ (sub_pos.mpr hz_lt1)).mp h1).trans_eq (mul_comm _ _))
      linarith
    exact (hlow k).mono fun i hi ↦ hyz.trans (EReal.coe_lt_coe_iff.mpr (hstep.trans hi))

/-- **Continuous-time Khintchine LIL (frequently upper form)**: for every `ε > 0`, almost surely
`(1 - ε) * lilScale (t : ℝ) < W t ω` for arbitrarily large `t : ℝ≥0`. -/
theorem IsBrownianReal.ae_frequently_gt_mul_lilScale (hW : IsBrownianReal W P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ᶠ t : ℝ≥0 in atTop, (1 - ε) * lilScale (t : ℝ) < W t ω := by
  filter_upwards [hW.ae_frequently_grid_gt_mul_lilScale (c := 1) zero_lt_one hε] with ω hω
  rw [frequently_atTop] at hω ⊢
  intro T
  obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
  obtain ⟨n, hn_ge, hn⟩ := hω N
  refine ⟨(n : ℝ≥0), ?_, ?_⟩
  · exact NNReal.coe_le_coe.mp (hN.trans (by exact_mod_cast hn_ge))
  · simpa using hn

/-- **Continuous-time Khintchine LIL (frequently lower form)**: for every `ε > 0`, almost surely
`W t ω < -(1 - ε) * lilScale (t : ℝ)` for arbitrarily large `t : ℝ≥0`. -/
theorem IsBrownianReal.ae_frequently_lt_neg_mul_lilScale (hW : IsBrownianReal W P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ᶠ t : ℝ≥0 in atTop, W t ω < -(1 - ε) * lilScale (t : ℝ) := by
  filter_upwards [hW.neg.ae_frequently_gt_mul_lilScale hε] with ω hω
  exact hω.mono fun t ht ↦ by
    change (1 - ε) * lilScale (t : ℝ) < -W t ω at ht
    linarith

/-- **Khintchine's Law of the Iterated Logarithm (continuous-time upper limit)**: for any
real-valued Brownian motion `W` under `P`,
`limsup_{t → ∞} W_t / √(2 t log log t) = 1` almost surely. -/
theorem IsBrownianReal.ae_limsup_div_lilScale_eq_one (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P,
      Filter.limsup (fun t : ℝ≥0 ↦ ((W t ω / lilScale (t : ℝ) : ℝ) : EReal)) atTop = 1 := by
  have hae_up : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ t : ℝ≥0 in atTop,
      W t ω / lilScale (t : ℝ) < 1 + 1 / ((k : ℝ) + 1) := by
    rw [ae_all_iff]
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    filter_upwards [hW.ae_eventually_lt_mul_lilScale hk_pos] with ω hω
    filter_upwards [hω, eventually_gt_atTop (⟨Real.exp 1, (Real.exp_pos 1).le⟩ : ℝ≥0)] with t ht hte
    exact (div_lt_iff₀ (lilScale_pos (NNReal.coe_lt_coe.mpr hte))).mpr ht
  have hae_low : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ᶠ t : ℝ≥0 in atTop,
      1 - 1 / ((k : ℝ) + 1) < W t ω / lilScale (t : ℝ) := by
    rw [ae_all_iff]
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    filter_upwards [hW.ae_frequently_gt_mul_lilScale hk_pos] with ω hω
    refine (hω.and_eventually
      (eventually_gt_atTop (⟨Real.exp 1, (Real.exp_pos 1).le⟩ : ℝ≥0))).mono fun t ⟨ht, hte⟩ ↦ ?_
    exact (lt_div_iff₀ (lilScale_pos (NNReal.coe_lt_coe.mpr hte))).mpr ht
  filter_upwards [hae_up, hae_low] with ω hup hlow
  exact ereal_limsup_eq_one_of_bounds hup hlow

/-- **Khintchine's Law of the Iterated Logarithm (continuous-time lower limit)**: for any
real-valued Brownian motion `W` under `P`,
`liminf_{t → ∞} W_t / √(2 t log log t) = -1` almost surely. -/
theorem IsBrownianReal.ae_liminf_div_lilScale_eq_neg_one (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P,
      Filter.liminf (fun t : ℝ≥0 ↦ ((W t ω / lilScale (t : ℝ) : ℝ) : EReal)) atTop = -1 := by
  filter_upwards [hW.neg.ae_limsup_div_lilScale_eq_one] with ω hω
  have hneg :
      (fun t : ℝ≥0 ↦ (((-W) t ω / lilScale (t : ℝ) : ℝ) : EReal)) =
        -(fun t : ℝ≥0 ↦ ((W t ω / lilScale (t : ℝ) : ℝ) : EReal)) := by
    ext t
    change (((-W t ω) / lilScale (t : ℝ) : ℝ) : EReal) =
      -((W t ω / lilScale (t : ℝ) : ℝ) : EReal)
    rw [neg_div, EReal.coe_neg]
  rw [hneg, EReal.limsup_neg] at hω
  exact neg_eq_iff_eq_neg.mp hω

/-- **Khintchine's Law of the Iterated Logarithm along arithmetic grids (upper limit)**: for any
step size `c : ℝ≥0` (`0 < c`),
`limsup_{n → ∞} W_{n c} / √(2 (n c) log log (n c)) = 1` almost surely. -/
theorem IsBrownianReal.ae_limsup_grid_div_lilScale_eq_one (hW : IsBrownianReal W P)
    {c : ℝ≥0} (hc : 0 < c) :
    ∀ᵐ ω ∂P,
      Filter.limsup
        (fun n : ℕ ↦ ((W ((n : ℝ≥0) * c) ω / lilScale ((n : ℝ) * (c : ℝ)) : ℝ) : EReal))
        atTop = 1 := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr hc
  have hgrid_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ≥0) * c) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    exact (Filter.Tendsto.atTop_mul_const hc_pos tendsto_natCast_atTop_atTop).congr
      fun n ↦ by simp
  have hae_up : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      W ((n : ℝ≥0) * c) ω / lilScale ((n : ℝ) * (c : ℝ)) < 1 + 1 / ((k : ℝ) + 1) := by
    rw [ae_all_iff]
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    filter_upwards [hW.ae_eventually_lt_mul_lilScale hk_pos] with ω hω
    have hev := hgrid_atTop.eventually
      (hω.and (eventually_gt_atTop (⟨Real.exp 1, (Real.exp_pos 1).le⟩ : ℝ≥0)))
    exact hev.mono fun n ⟨hn, hne⟩ ↦ by
      have hcoe : (((n : ℝ≥0) * c : ℝ≥0) : ℝ) = (n : ℝ) * (c : ℝ) := NNReal.coe_mul n c
      rw [hcoe] at hn
      have hpos : 0 < lilScale ((n : ℝ) * (c : ℝ)) := by
        rw [← hcoe]
        exact lilScale_pos (NNReal.coe_lt_coe.mpr hne)
      exact (div_lt_iff₀ hpos).mpr hn
  have hae_low : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ᶠ n : ℕ in atTop,
      1 - 1 / ((k : ℝ) + 1) < W ((n : ℝ≥0) * c) ω / lilScale ((n : ℝ) * (c : ℝ)) := by
    rw [ae_all_iff]
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    filter_upwards [hW.ae_frequently_grid_gt_mul_lilScale hc hk_pos] with ω hω
    have hexp_ev : ∀ᶠ n : ℕ in atTop, Real.exp 1 < (n : ℝ) * (c : ℝ) :=
      (Filter.Tendsto.atTop_mul_const hc_pos tendsto_natCast_atTop_atTop).eventually_gt_atTop
        (Real.exp 1)
    exact (hω.and_eventually hexp_ev).mono fun n ⟨hn, hne⟩ ↦
      (lt_div_iff₀ (lilScale_pos hne)).mpr hn
  filter_upwards [hae_up, hae_low] with ω hup hlow
  exact ereal_limsup_eq_one_of_bounds hup hlow

/-- **Khintchine's Law of the Iterated Logarithm along arithmetic grids (lower limit)**: for any
step size `c : ℝ≥0` (`0 < c`),
`liminf_{n → ∞} W_{n c} / √(2 (n c) log log (n c)) = -1` almost surely. -/
theorem IsBrownianReal.ae_liminf_grid_div_lilScale_eq_neg_one (hW : IsBrownianReal W P)
    {c : ℝ≥0} (hc : 0 < c) :
    ∀ᵐ ω ∂P,
      Filter.liminf
        (fun n : ℕ ↦ ((W ((n : ℝ≥0) * c) ω / lilScale ((n : ℝ) * (c : ℝ)) : ℝ) : EReal))
        atTop = -1 := by
  filter_upwards [hW.neg.ae_limsup_grid_div_lilScale_eq_one hc] with ω hω
  have hneg :
      (fun n : ℕ ↦ (((-W) ((n : ℝ≥0) * c) ω / lilScale ((n : ℝ) * (c : ℝ)) : ℝ) : EReal)) =
        -(fun n : ℕ ↦ ((W ((n : ℝ≥0) * c) ω / lilScale ((n : ℝ) * (c : ℝ)) : ℝ) : EReal)) := by
    ext n
    change (((-W ((n : ℝ≥0) * c) ω) / lilScale ((n : ℝ) * (c : ℝ)) : ℝ) : EReal) =
      -((W ((n : ℝ≥0) * c) ω / lilScale ((n : ℝ) * (c : ℝ)) : ℝ) : EReal)
    rw [neg_div, EReal.coe_neg]
  rw [hneg, EReal.limsup_neg] at hω
  exact neg_eq_iff_eq_neg.mp hω

end IteratedLogarithmTheorems

/-! ### 6. Scale Sharpness and Concrete Wiener-Space Witness -/

section SharpnessAndWitness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Upper sharpness of the iterated-logarithm normalization**: replacing `log (log t)` by `log t`
forces `W_t / √(t log t) → 0` almost surely as `t → ∞`. -/
theorem IsBrownianReal.ae_tendsto_div_sqrt_mul_log_atTop_zero (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ W t ω / √((t : ℝ) * Real.log (t : ℝ))) atTop (𝓝 0) := by
  have hratio :
      Tendsto (fun t : ℝ≥0 ↦ lilScale (t : ℝ) / √((t : ℝ) * Real.log (t : ℝ))) atTop (𝓝 0) := by
    have hlog_little :
        Tendsto (fun u : ℝ ↦ Real.log u / u ^ (1 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    have hcomp :
        Tendsto (fun t : ℝ≥0 ↦ √(2 * (Real.log (Real.log (t : ℝ)) / Real.log (t : ℝ))))
          atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ≥0 ↦ Real.log (Real.log (t : ℝ)) / Real.log (t : ℝ))
          atTop (𝓝 0) := by
        have h := hlog_little.comp
          (Real.tendsto_log_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id))
        exact h.congr fun t ↦ by simp [Real.rpow_one]
      have h2 := Real.continuous_sqrt.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (2 : ℝ))).mul h1)
      rwa [mul_zero, Real.sqrt_zero] at h2
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (⟨Real.exp 1, (Real.exp_pos 1).le⟩ : ℝ≥0)] with t ht
    have ht_exp : Real.exp 1 < (t : ℝ) := NNReal.coe_lt_coe.mpr ht
    have ht_pos : 0 < (t : ℝ) := (Real.exp_pos 1).trans ht_exp
    have hlog_gt1 : 1 < Real.log (t : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) ht_exp
    have hll_pos : 0 < Real.log (Real.log (t : ℝ)) := Real.log_pos hlog_gt1
    rw [lilScale_apply, ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [ht_pos.ne', (zero_lt_one.trans hlog_gt1).ne']
  filter_upwards [hW.ae_eventually_lt_mul_lilScale zero_lt_one,
    hW.ae_eventually_gt_neg_mul_lilScale zero_lt_one] with ω hup hlow
  have hzero : Tendsto (fun t : ℝ≥0 ↦ 2 * (lilScale (t : ℝ) / √((t : ℝ) * Real.log (t : ℝ))))
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul hratio
    rwa [mul_zero] at h
  have hzero_neg :
      Tendsto (fun t : ℝ≥0 ↦ -(2 * (lilScale (t : ℝ) / √((t : ℝ) * Real.log (t : ℝ)))))
        atTop (𝓝 0) := by
    have h := hzero.neg
    rwa [neg_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero_neg hzero ?_ ?_
  · filter_upwards [hlow, eventually_gt_atTop (⟨Real.exp 1, (Real.exp_pos 1).le⟩ : ℝ≥0)]
      with t ht hte
    have ht_exp : Real.exp 1 < (t : ℝ) := NNReal.coe_lt_coe.mpr hte
    have ht1 : 1 < (t : ℝ) := (by linarith [Real.add_one_le_exp 1] : (1 : ℝ) < Real.exp 1).trans
      ht_exp
    have hden_pos : 0 < √((t : ℝ) * Real.log (t : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos (zero_lt_one.trans ht1) (Real.log_pos ht1))
    calc -(2 * (lilScale (t : ℝ) / √((t : ℝ) * Real.log (t : ℝ))))
        = (-(1 + 1) * lilScale (t : ℝ)) / √((t : ℝ) * Real.log (t : ℝ)) := by ring
      _ ≤ W t ω / √((t : ℝ) * Real.log (t : ℝ)) :=
          div_le_div_of_nonneg_right ht.le hden_pos.le
  · filter_upwards [hup, eventually_gt_atTop (⟨Real.exp 1, (Real.exp_pos 1).le⟩ : ℝ≥0)]
      with t ht hte
    have ht_exp : Real.exp 1 < (t : ℝ) := NNReal.coe_lt_coe.mpr hte
    have ht1 : 1 < (t : ℝ) := (by linarith [Real.add_one_le_exp 1] : (1 : ℝ) < Real.exp 1).trans
      ht_exp
    have hden_pos : 0 < √((t : ℝ) * Real.log (t : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos (zero_lt_one.trans ht1) (Real.log_pos ht1))
    calc W t ω / √((t : ℝ) * Real.log (t : ℝ))
        ≤ ((1 + 1) * lilScale (t : ℝ)) / √((t : ℝ) * Real.log (t : ℝ)) :=
          div_le_div_of_nonneg_right ht.le hden_pos.le
      _ = 2 * (lilScale (t : ℝ) / √((t : ℝ) * Real.log (t : ℝ))) := by ring

/-- **Lower sharpness of diffusive normalization**: without the `√(2 log log t)` factor,
`limsup_{t → ∞} |W_t| / √t = +∞` almost surely. -/
theorem IsBrownianReal.ae_limsup_abs_div_sqrt_eq_top (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P,
      Filter.limsup (fun t : ℝ≥0 ↦ ((|W t ω| / √(t : ℝ) : ℝ) : EReal)) atTop = ⊤ := by
  filter_upwards [hW.ae_frequently_gt_mul_lilScale (ε := 1 / 2) (by norm_num)] with ω hω
  rw [eq_top_iff, Filter.le_limsup_iff]
  intro y hy
  obtain ⟨M, hyM, _⟩ := EReal.exists_between_coe_real hy
  have hll_atTop : Tendsto (fun t : ℝ≥0 ↦ (1 / 2 : ℝ) * √(2 * Real.log (Real.log (t : ℝ))))
      atTop atTop := by
    have hll := Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id))
    exact Filter.Tendsto.const_mul_atTop (by norm_num)
      (Real.tendsto_sqrt_atTop.comp (Filter.Tendsto.const_mul_atTop two_pos hll))
  have hev := (hll_atTop.eventually_gt_atTop M).and
    (eventually_gt_atTop (⟨Real.exp 1, (Real.exp_pos 1).le⟩ : ℝ≥0))
  refine (hω.and_eventually hev).mono fun t ⟨htW, htM, hte⟩ ↦ hyM.trans ?_
  rw [EReal.coe_lt_coe_iff]
  have ht_pos : 0 < (t : ℝ) := (Real.exp_pos 1).trans (NNReal.coe_lt_coe.mpr hte)
  have hlil_eq :
      (1 - (1 / 2 : ℝ)) * lilScale (t : ℝ) / √(t : ℝ) =
        (1 / 2 : ℝ) * √(2 * Real.log (Real.log (t : ℝ))) := by
    rw [lilScale_apply, show 2 * (t : ℝ) * Real.log (Real.log (t : ℝ)) =
        (t : ℝ) * (2 * Real.log (Real.log (t : ℝ))) by ring,
      Real.sqrt_mul ht_pos.le]
    field_simp [(Real.sqrt_pos.mpr ht_pos).ne']
    ring
  calc M < (1 / 2 : ℝ) * √(2 * Real.log (Real.log (t : ℝ))) := htM
    _ = (1 - (1 / 2 : ℝ)) * lilScale (t : ℝ) / √(t : ℝ) := hlil_eq.symm
    _ < W t ω / √(t : ℝ) := div_lt_div_of_pos_right htW (Real.sqrt_pos.mpr ht_pos)
    _ ≤ |W t ω| / √(t : ℝ) :=
        div_le_div_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)

/-- **Concrete Wiener-space witness for Khintchine's LIL**: the canonical glued Brownian motion
`gluedWienerProcess` on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` satisfies the
continuous-time and unit-grid laws of the iterated logarithm under standard Lean axioms. -/
theorem exists_gluedWiener_iteratedLogarithm_witness :
    IsBrownianReal gluedWienerProcess stdWienerInfinitePi ∧
      (∀ᵐ ω ∂stdWienerInfinitePi,
        Filter.limsup
          (fun t : ℝ≥0 ↦ ((gluedWienerProcess t ω / lilScale (t : ℝ) : ℝ) : EReal))
          atTop = 1) ∧
      (∀ᵐ ω ∂stdWienerInfinitePi,
        Filter.liminf
          (fun t : ℝ≥0 ↦ ((gluedWienerProcess t ω / lilScale (t : ℝ) : ℝ) : EReal))
          atTop = -1) ∧
      (∀ᵐ ω ∂stdWienerInfinitePi,
        Filter.limsup
          (fun n : ℕ ↦ ((gluedWienerProcess (n : ℝ≥0) ω / lilScale (n : ℝ) : ℝ) : EReal))
          atTop = 1) := by
  refine ⟨isBrownianReal_gluedWienerProcess,
    isBrownianReal_gluedWienerProcess.ae_limsup_div_lilScale_eq_one,
    isBrownianReal_gluedWienerProcess.ae_liminf_div_lilScale_eq_neg_one, ?_⟩
  simpa using
    isBrownianReal_gluedWienerProcess.ae_limsup_grid_div_lilScale_eq_one (c := 1) zero_lt_one

end SharpnessAndWitness

end ProbabilityTheory
