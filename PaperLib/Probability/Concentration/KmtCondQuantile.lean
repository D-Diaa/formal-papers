/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.KmtLocalClt

/-!
# Stage 2 Conditional Quantile Map and Sakhanenko–KMT Deviation Bound

For a truncated Gaussian-mixture decomposition `M : GaussianMixtureTruncation ν t₀` and block
size `n`, this module constructs the conditional distribution of the block difference
`D = S_L - S_R` given the sum `S = S_L + S_R` on the smooth event
`gaussianComponentEvent n × gaussianComponentEvent n`, defines the conditional Gaussian quantile
map `stage2CondGaussian M n s d`, proves its exact `N(0, 2n)` conditional law and 2D
disintegration, and establishes the symmetric cumulant Taylor expansions used in `KmtCondDev` to
prove the Sakhanenko–KMT conditional quantile deviation bound.

## Main declarations

* `ProbabilityTheory.stage2JointDensity`, `ProbabilityTheory.stage2ConvDensity`,
  `ProbabilityTheory.stage2CondDensity`, `ProbabilityTheory.stage2CondMeasure`,
  `ProbabilityTheory.stage2CondCdf`, `ProbabilityTheory.stage2CondGaussian`: conditional
  density, CDF, and exact Gaussian quantile transport on
  `gaussianComponentEvent n × gaussianComponentEvent n`.
* `ProbabilityTheory.map_stage2CondGaussian`: exact `gaussianReal 0 (2 * n)` pushforward.
* `ProbabilityTheory.map_sum_stage2CondGaussian_prod`: 2D disintegration of `(S, ξ)` on
  `gaussianComponentEvent n × gaussianComponentEvent n`.
* `ProbabilityTheory.cgf_sym_rate_and_var_approx`: symmetric cumulant rate and variance
  expansions.
-/

@[expose] public section

open Filter MeasureTheory PaperLib.Probability Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open PaperLib.Probability (GaussianMixtureTruncation)

variable {ν : Measure ℝ} {t₀ : ℝ}

/-! ### Conditional density, CDF, and Gaussian quantile transport -/

section Stage2CondDefs

/-- Joint density of `(S_L + S_R, S_L - S_R)` on
`gaussianComponentEvent n × gaussianComponentEvent n`. -/
noncomputable def stage2JointDensity (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s d : ℝ) : ℝ :=
  smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s + d) / 2) *
    smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s - d) / 2) / 2

/-- Marginal density of `S_L + S_R` on
`gaussianComponentEvent n × gaussianComponentEvent n`. -/
noncomputable def stage2ConvDensity (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s : ℝ) : ℝ :=
  ∫ d : ℝ, stage2JointDensity M n s d

/-- Conditional density of `S_L - S_R` given `S_L + S_R = s` on
`gaussianComponentEvent n × gaussianComponentEvent n`. -/
noncomputable def stage2CondDensity (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s d : ℝ) : ℝ :=
  stage2JointDensity M n s d / stage2ConvDensity M n s

/-- Conditional measure of `S_L - S_R` given `S_L + S_R = s`. -/
noncomputable def stage2CondMeasure (M : GaussianMixtureTruncation ν t₀) (n : ℕ)
    (s : ℝ) : Measure ℝ :=
  volume.withDensity (fun d ↦ ENNReal.ofReal (stage2CondDensity M n s d))

/-- Conditional CDF of `S_L - S_R` given `S_L + S_R = s`. -/
noncomputable def stage2CondCdf (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s d : ℝ) : ℝ :=
  ∫ t in Iic d, stage2CondDensity M n s t

/-- Conditional Gaussian quantile map transporting `S_L - S_R | (S_L + S_R = s)` to `N(0, 2n)`. -/
noncomputable def stage2CondGaussian (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s d : ℝ) : ℝ :=
  (gaussianReal 0 (2 * (n : ℝ≥0))).quantile (stage2CondCdf M n s d)

lemma stage2JointDensity_def (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s d : ℝ) :
    stage2JointDensity M n s d =
      smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s + d) / 2) *
        smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s - d) / 2) / 2 := rfl

lemma stage2ConvDensity_def (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s : ℝ) :
    stage2ConvDensity M n s = ∫ d : ℝ, stage2JointDensity M n s d := rfl

lemma stage2CondDensity_def (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s d : ℝ) :
    stage2CondDensity M n s d =
      stage2JointDensity M n s d / stage2ConvDensity M n s := rfl

lemma stage2CondCdf_def (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s d : ℝ) :
    stage2CondCdf M n s d = ∫ t in Iic d, stage2CondDensity M n s t := rfl

lemma stage2CondGaussian_def (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s d : ℝ) :
    stage2CondGaussian M n s d =
      (gaussianReal 0 (2 * (n : ℝ≥0))).quantile (stage2CondCdf M n s d) := rfl

@[simp] lemma stage2JointDensity_neg (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s d : ℝ) :
    stage2JointDensity M n s (-d) = stage2JointDensity M n s d := by
  simp only [stage2JointDensity]
  have h1 : (s + -d) / 2 = (s - d) / 2 := by ring
  have h2 : (s - -d) / 2 = (s + d) / 2 := by ring
  rw [h1, h2, mul_comm]

@[simp] lemma stage2CondDensity_neg (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s d : ℝ) :
    stage2CondDensity M n s (-d) = stage2CondDensity M n s d := by
  simp only [stage2CondDensity, stage2JointDensity_neg]

lemma stage2JointDensity_nonneg (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s d : ℝ) :
    0 ≤ stage2JointDensity M n s d := by
  unfold stage2JointDensity
  refine div_nonneg (mul_nonneg ?_ ?_) (by norm_num)
  · exact smoothMixtureSumDensity_nonneg M.hpS_pos.le M.hpB_pos.le M.μS M.vSNN M.νB n _
  · exact smoothMixtureSumDensity_nonneg M.hpS_pos.le M.hpB_pos.le M.μS M.vSNN M.νB n _

lemma stage2JointDensity_pos (M : GaussianMixtureTruncation ν t₀) {n : ℕ} (hn : 1 ≤ n) (s d : ℝ) :
    0 < stage2JointDensity M n s d := by
  unfold stage2JointDensity
  refine div_pos (mul_pos ?_ ?_) (by norm_num)
  · exact smoothMixtureSumDensity_pos M.hpS_pos M.hpB_pos.le M.μS (vS := M.vSNN)
      M.vSNN_pos M.νB hn _
  · exact smoothMixtureSumDensity_pos M.hpS_pos M.hpB_pos.le M.μS (vS := M.vSNN)
      M.vSNN_pos M.νB hn _

lemma continuous_stage2JointDensity (M : GaussianMixtureTruncation ν t₀) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ stage2JointDensity M n p.1 p.2) := by
  unfold stage2JointDensity
  have hc := continuous_smoothMixtureSumDensity M.pS M.pB M.μS (vS := M.vSNN)
    M.vSNN_pos M.νB n
  exact ((hc.comp ((continuous_fst.add continuous_snd).div_const 2)).mul
    (hc.comp ((continuous_fst.sub continuous_snd).div_const 2))).div_const 2

lemma continuous_stage2JointDensity_right (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s : ℝ) :
    Continuous (fun d : ℝ ↦ stage2JointDensity M n s d) := by
  unfold stage2JointDensity
  have hc := continuous_smoothMixtureSumDensity M.pS M.pB M.μS (vS := M.vSNN)
    M.vSNN_pos M.νB n
  exact ((hc.comp ((continuous_const.add continuous_id).div_const 2)).mul
    (hc.comp ((continuous_const.sub continuous_id).div_const 2))).div_const 2

private lemma integrable_comp_add_div_two {f : ℝ → ℝ} (hf : Integrable f volume) (s : ℝ) :
    Integrable (fun d : ℝ ↦ f ((s + d) / 2)) volume := by
  have h0 : Integrable (fun d : ℝ ↦ f (d + s / 2)) volume := hf.comp_add_right (s / 2)
  have h1 : Integrable (fun d : ℝ ↦ f ((1 / 2 : ℝ) * d + s / 2)) volume :=
    h0.comp_mul_left' (show (1 / 2 : ℝ) ≠ 0 by norm_num)
  refine h1.congr (ae_of_all _ fun d ↦ congrArg f (by ring))

lemma integrable_stage2JointDensity (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s : ℝ) :
    Integrable (fun d : ℝ ↦ stage2JointDensity M n s d) volume := by
  have hcont := continuous_stage2JointDensity_right M n s
  have hbound_int : Integrable
      (fun d : ℝ ↦ (Real.sqrt (2 * Real.pi * M.vS))⁻¹ / 2 *
        smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s + d) / 2)) volume :=
    (integrable_comp_add_div_two
      (integrable_smoothMixtureSumDensity M.hpS_pos.le M.hpB_pos.le M.μS (vS := M.vSNN)
        M.vSNN_pos M.νB n) s).const_mul _
  refine hbound_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun d ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (stage2JointDensity_nonneg M n s d)]
  unfold stage2JointDensity
  have h1 := smoothMixtureSumDensity_le M.hpS_pos.le M.hpB_pos.le M.hp_sum M.μS
    (vS := M.vSNN) M.vSNN_pos M.νB n ((s - d) / 2)
  rw [M.coe_vSNN] at h1
  have h2 := smoothMixtureSumDensity_nonneg M.hpS_pos.le M.hpB_pos.le M.μS M.vSNN M.νB n
    ((s + d) / 2)
  have h3 : smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s + d) / 2) *
        smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s - d) / 2) / 2 ≤
      smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s + d) / 2) *
        (Real.sqrt (2 * Real.pi * M.vS))⁻¹ / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) (by norm_num)
  linarith

lemma stage2ConvDensity_nonneg (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s : ℝ) :
    0 ≤ stage2ConvDensity M n s :=
  integral_nonneg (stage2JointDensity_nonneg M n s)

lemma stage2ConvDensity_pos (M : GaussianMixtureTruncation ν t₀) {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    0 < stage2ConvDensity M n s := by
  unfold stage2ConvDensity
  have hcont := continuous_stage2JointDensity_right M n s
  have hmin : ∃ c > 0, ∀ d ∈ Icc (-1 : ℝ) 1, c ≤ stage2JointDensity M n s d := by
    obtain ⟨x₀, _, hle⟩ := isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.exists_isMinOn
      ⟨(0 : ℝ), by norm_num, by norm_num⟩ hcont.continuousOn
    exact ⟨stage2JointDensity M n s x₀, stage2JointDensity_pos M hn s x₀,
      fun d hd ↦ hle hd⟩
  obtain ⟨c, hc_pos, hle⟩ := hmin
  have hsub : ∫ d in Icc (-1 : ℝ) 1, stage2JointDensity M n s d ≤
      ∫ d : ℝ, stage2JointDensity M n s d :=
    setIntegral_le_integral (integrable_stage2JointDensity M n s)
      (ae_of_all _ (stage2JointDensity_nonneg M n s))
  have hlow : ∫ d in Icc (-1 : ℝ) 1, c ≤
      ∫ d in Icc (-1 : ℝ) 1, stage2JointDensity M n s d :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (integrable_stage2JointDensity M n s).integrableOn measurableSet_Icc hle
  have hconst : ∫ _ in Icc (-1 : ℝ) 1, c = 2 * c := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
    norm_num
  linarith

lemma measurable_stage2ConvDensity (M : GaussianMixtureTruncation ν t₀) (n : ℕ) :
    Measurable (stage2ConvDensity M n) :=
  (continuous_stage2JointDensity M n).stronglyMeasurable.integral_prod_right.measurable

lemma stage2CondDensity_nonneg (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s d : ℝ) :
    0 ≤ stage2CondDensity M n s d :=
  div_nonneg (stage2JointDensity_nonneg M n s d) (stage2ConvDensity_nonneg M n s)

lemma stage2CondDensity_pos (M : GaussianMixtureTruncation ν t₀) {n : ℕ} (hn : 1 ≤ n) (s d : ℝ) :
    0 < stage2CondDensity M n s d :=
  div_pos (stage2JointDensity_pos M hn s d) (stage2ConvDensity_pos M hn s)

lemma continuous_stage2CondDensity (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s : ℝ) :
    Continuous (stage2CondDensity M n s) :=
  (continuous_stage2JointDensity_right M n s).div_const _

lemma measurable_stage2CondDensity (M : GaussianMixtureTruncation ν t₀) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ stage2CondDensity M n p.1 p.2) :=
  (continuous_stage2JointDensity M n).measurable.div
    ((measurable_stage2ConvDensity M n).comp measurable_fst)

lemma integrable_stage2CondDensity (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s : ℝ) :
    Integrable (stage2CondDensity M n s) volume :=
  (integrable_stage2JointDensity M n s).div_const _

lemma integral_stage2CondDensity_eq_one (M : GaussianMixtureTruncation ν t₀) {n : ℕ}
    (hn : 1 ≤ n) (s : ℝ) :
    ∫ d : ℝ, stage2CondDensity M n s d = 1 := by
  unfold stage2CondDensity
  rw [integral_div]
  exact div_self (stage2ConvDensity_pos M hn s).ne'

lemma isProbabilityMeasure_stage2CondMeasure (M : GaussianMixtureTruncation ν t₀) {n : ℕ}
    (hn : 1 ≤ n) (s : ℝ) : IsProbabilityMeasure (stage2CondMeasure M n s) := by
  constructor
  rw [stage2CondMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_stage2CondDensity M n s)
      (ae_of_all _ (stage2CondDensity_nonneg M n s)),
    integral_stage2CondDensity_eq_one M hn s, ENNReal.ofReal_one]

instance nullSingletonClass_stage2CondMeasure (M : GaussianMixtureTruncation ν t₀) (n : ℕ) (s : ℝ) :
    NullSingletonClass (stage2CondMeasure M n s) :=
  ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

lemma cdf_stage2CondMeasure_eq (M : GaussianMixtureTruncation ν t₀) {n : ℕ} (hn : 1 ≤ n) (s d : ℝ) :
    cdf (stage2CondMeasure M n s) d = stage2CondCdf M n s d := by
  let _ : IsProbabilityMeasure (stage2CondMeasure M n s) :=
    isProbabilityMeasure_stage2CondMeasure M hn s
  rw [cdf_eq_real, Measure.real, stage2CondMeasure,
    withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_stage2CondDensity M n s).integrableOn
      (ae_of_all _ (stage2CondDensity_nonneg M n s)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ ↦
      stage2CondDensity_nonneg M n s t)]
  rfl

lemma stage2CondCdf_pos (M : GaussianMixtureTruncation ν t₀) {n : ℕ} (hn : 1 ≤ n) (s d : ℝ) :
    0 < stage2CondCdf M n s d := by
  unfold stage2CondCdf
  have hcont := continuous_stage2CondDensity M n s
  obtain ⟨x₀, _, hle⟩ := (isCompact_Icc (a := d - 1) (b := d)).exists_isMinOn
    ⟨d - 1, by linarith, by linarith⟩ hcont.continuousOn
  have hc_pos : 0 < stage2CondDensity M n s x₀ := stage2CondDensity_pos M hn s x₀
  have hsub : ∫ t in Icc (d - 1) d, stage2CondDensity M n s t ≤
      ∫ t in Iic d, stage2CondDensity M n s t :=
    setIntegral_mono_set (integrable_stage2CondDensity M n s).integrableOn
      (ae_of_all _ (stage2CondDensity_nonneg M n s))
      (Eventually.of_forall fun t ht ↦ ht.2)
  have hlow : ∫ _ in Icc (d - 1) d, stage2CondDensity M n s x₀ ≤
      ∫ t in Icc (d - 1) d, stage2CondDensity M n s t :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (integrable_stage2CondDensity M n s).integrableOn measurableSet_Icc fun t ht ↦ hle ht
  have hconst : ∫ _ in Icc (d - 1) d, stage2CondDensity M n s x₀ =
      stage2CondDensity M n s x₀ := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
    ring_nf; simp
  linarith

lemma stage2CondCdf_neg (M : GaussianMixtureTruncation ν t₀) {n : ℕ} (hn : 1 ≤ n) (s d : ℝ) :
    stage2CondCdf M n s (-d) = 1 - stage2CondCdf M n s d := by
  have hint := integrable_stage2CondDensity M n s
  have h1 : stage2CondCdf M n s (-d) = ∫ t in Ici d, stage2CondDensity M n s t := by
    unfold stage2CondCdf
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← integral_neg_eq_self (fun t : ℝ ↦ (Iic (-d)).indicator (stage2CondDensity M n s) t)]
    congr 1; ext t
    by_cases ht : d ≤ t
    · have ht' : t ∈ Ici d := ht
      have hnt : -t ∈ Iic (-d) := neg_le_neg ht
      rw [Set.indicator_of_mem ht', Set.indicator_of_mem hnt, stage2CondDensity_neg]
    · have ht' : t ∉ Ici d := ht
      have hnt : -t ∉ Iic (-d) := fun h ↦ ht (neg_le_neg_iff.mp h)
      rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem hnt]
  have h2 : ∫ t in Ici d, stage2CondDensity M n s t =
      ∫ t in Ioi d, stage2CondDensity M n s t :=
    setIntegral_congr_set Ioi_ae_eq_Ici.symm
  have h3 : (∫ t in Iic d, stage2CondDensity M n s t) +
      (∫ t in Ioi d, stage2CondDensity M n s t) = 1 := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ,
      integral_stage2CondDensity_eq_one M hn s]
  rw [h1, h2]
  unfold stage2CondCdf
  linarith

lemma stage2CondCdf_lt_one (M : GaussianMixtureTruncation ν t₀) {n : ℕ} (hn : 1 ≤ n) (s d : ℝ) :
    stage2CondCdf M n s d < 1 := by
  have hpos := stage2CondCdf_pos M hn s (-d)
  rw [stage2CondCdf_neg M hn s d] at hpos
  linarith

@[simp] lemma stage2CondCdf_zero (M : GaussianMixtureTruncation ν t₀) {n : ℕ} (hn : 1 ≤ n)
    (s : ℝ) :
    stage2CondCdf M n s 0 = 1 / 2 := by
  have h := stage2CondCdf_neg M hn s 0
  rw [neg_zero] at h
  linarith

lemma stage2CondGaussian_neg (M : GaussianMixtureTruncation ν t₀) {n : ℕ} (hn : 1 ≤ n) (s d : ℝ) :
    stage2CondGaussian M n s (-d) = -stage2CondGaussian M n s d := by
  unfold stage2CondGaussian
  set v : ℝ≥0 := 2 * (n : ℝ≥0)
  have hv : v ≠ 0 := by
    dsimp only [v]
    exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  let _ : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hu0 : 0 < stage2CondCdf M n s d := stage2CondCdf_pos M hn s d
  have hu1 : stage2CondCdf M n s d < 1 := stage2CondCdf_lt_one M hn s d
  set x : ℝ := (gaussianReal 0 v).quantile (stage2CondCdf M n s d)
  have hcdf_x : cdf (gaussianReal 0 v) x = stage2CondCdf M n s d :=
    Measure.cdf_quantile_of_noAtoms (gaussianReal 0 v) hu0 hu1
  have hcdf_neg : cdf (gaussianReal 0 v) (-x) = stage2CondCdf M n s (-d) := by
    rw [cdf_gaussianReal_zero_neg hv x, hcdf_x, stage2CondCdf_neg M hn s d]
  have hmono : StrictMonoOn (cdf (gaussianReal 0 v)) (cdf (gaussianReal 0 v) ⁻¹' Ioo 0 1) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 hv).strictMonoOn _
  exact Measure.quantile_eq_of_cdf_eq (gaussianReal 0 v) hmono hcdf_neg
    ⟨stage2CondCdf_pos M hn s (-d), stage2CondCdf_lt_one M hn s (-d)⟩

private lemma measurable_integral_Iic_param {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℝ × ℝ ↦ ∫ t in Iic p.2, f (p.1, t)) := by
  let S : Set ((ℝ × ℝ) × ℝ) := {q | q.2 ≤ q.1.2}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)
  have hF : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ S.indicator (fun r ↦ f (r.1.1, r.2)) q) :=
    (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator hS
  have hint : Measurable (fun p : ℝ × ℝ ↦
      ∫ t : ℝ, S.indicator (fun r ↦ f (r.1.1, r.2)) (p, t)) :=
    hF.stronglyMeasurable.integral_prod_right.measurable
  have hfun : (fun p : ℝ × ℝ ↦ ∫ t in Iic p.2, f (p.1, t)) =
      fun p : ℝ × ℝ ↦ ∫ t : ℝ, S.indicator (fun r ↦ f (r.1.1, r.2)) (p, t) := by
    ext ⟨s, d⟩
    rw [← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ≤ d
    · have ht1 : t ∈ Iic d := ht
      have ht2 : ((s, d), t) ∈ S := ht
      simp only [Set.indicator_of_mem ht1, Set.indicator_of_mem ht2]
    · have ht1 : t ∉ Iic d := ht
      have ht2 : ((s, d), t) ∉ S := ht
      simp only [Set.indicator_of_notMem ht1, Set.indicator_of_notMem ht2]
  rwa [hfun]

lemma measurable_stage2CondCdf (M : GaussianMixtureTruncation ν t₀) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ stage2CondCdf M n p.1 p.2) :=
  measurable_integral_Iic_param (measurable_stage2CondDensity M n)

lemma measurable_stage2CondGaussian (M : GaussianMixtureTruncation ν t₀) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ stage2CondGaussian M n p.1 p.2) :=
  (Measure.measurable_quantile _).comp (measurable_stage2CondCdf M n)

/-- Exact Gaussian pushforward of the conditional distribution `stage2CondMeasure M n s`. -/
theorem map_stage2CondGaussian (M : GaussianMixtureTruncation ν t₀) {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    (stage2CondMeasure M n s).map (stage2CondGaussian M n s) =
      gaussianReal 0 (2 * (n : ℝ≥0)) := by
  let _ : IsProbabilityMeasure (stage2CondMeasure M n s) :=
    isProbabilityMeasure_stage2CondMeasure M hn s
  have hcdf_eq : stage2CondCdf M n s = cdf (stage2CondMeasure M n s) :=
    funext fun d ↦ (cdf_stage2CondMeasure_eq M hn s d).symm
  have hcdf_meas : Measurable (cdf (stage2CondMeasure M n s)) :=
    (monotone_cdf _).measurable
  change (stage2CondMeasure M n s).map
    ((gaussianReal 0 (2 * (n : ℝ≥0))).quantile ∘ stage2CondCdf M n s) = _
  rw [hcdf_eq, ← Measure.map_map (Measure.measurable_quantile _) hcdf_meas,
    Measure.cdf_map_eq_volume_restrict (stage2CondMeasure M n s),
    ← MeasureTheory.restrict_Ioo_eq_restrict_Icc,
    Measure.map_quantile_volume_Ioo (gaussianReal 0 (2 * (n : ℝ≥0)))]

/-- 2D disintegration of `(S_L + S_R, stage2CondGaussian (S_L + S_R) (S_L - S_R))` on
`gaussianComponentEvent n × gaussianComponentEvent n`: the conditional Gaussian quantile is
exact `N(0, 2n)` and independent of `S_L + S_R`. -/
theorem map_sum_stage2CondGaussian_prod (M : GaussianMixtureTruncation ν t₀) {n : ℕ}
    (hn : 1 ≤ n) :
    let μn := (Measure.pi fun _ : Fin n ↦ M.νPair).restrict (gaussianComponentEvent n)
    (μn.prod μn).map (fun p : (Fin n → ℝ × Bool) × (Fin n → ℝ × Bool) ↦
      let sL := ∑ i, (p.1 i).1
      let sR := ∑ i, (p.2 i).1
      (sL + sR, stage2CondGaussian M n (sL + sR) (sL - sR))) =
      (volume.withDensity fun s ↦ ENNReal.ofReal (stage2ConvDensity M n s)).prod
        (gaussianReal 0 (2 * (n : ℝ≥0))) := by
  intro μn
  let sumFn : (Fin n → ℝ × Bool) → ℝ := fun z ↦ ∑ i, (z i).1
  have hsum_meas : Measurable sumFn :=
    Finset.measurable_sum _ fun i _ ↦ measurable_fst.comp (measurable_pi_apply i)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦
    (q.1 + q.2, stage2CondGaussian M n (q.1 + q.2) (q.1 - q.2))
  have hΦ_meas : Measurable Φ :=
    (measurable_fst.add measurable_snd).prodMk
      ((measurable_stage2CondGaussian M n).comp
        ((measurable_fst.add measurable_snd).prodMk (measurable_fst.sub measurable_snd)))
  have hmap_sum : μn.map sumFn =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n x)) := by
    have hpair : M.νPair = gaussianMixturePairLaw M.pS M.pB M.μS M.vSNN M.νB := by
      rw [M.νPair_eq, M.gS_eq]
      rfl
    simpa only [μn, sumFn, hpair] using
      smoothMixtureSumDensity_eq_density M.hpS_pos.le M.hpB_pos.le M.μS (vS := M.vSNN)
        M.vSNN_pos M.νB n
  have hprod_map : (μn.prod μn).map (Prod.map sumFn sumFn) =
      (volume.withDensity
        (fun x ↦ ENNReal.ofReal (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n x))).prod
        (volume.withDensity
          (fun y ↦ ENNReal.ofReal
            (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n y))) := by
    rw [← Measure.map_prod_map μn μn hsum_meas hsum_meas, hmap_sum]
  change (μn.prod μn).map (Φ ∘ Prod.map sumFn sumFn) = _
  rw [← Measure.map_map hΦ_meas (hsum_meas.prodMap hsum_meas), hprod_map]
  have hdens_meas : Measurable
      (fun x : ℝ ↦ ENNReal.ofReal (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n x)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_smoothMixtureSumDensity M.pS M.pB M.μS (vS := M.vSNN) M.vSNN_pos M.νB n)
  have hconv_meas : Measurable (fun s : ℝ ↦ ENNReal.ofReal (stage2ConvDensity M n s)) :=
    ENNReal.measurable_ofReal.comp (measurable_stage2ConvDensity M n)
  ext A hA
  let indA : ℝ × ℝ → ℝ≥0∞ := A.indicator (fun _ ↦ 1)
  have hindA_meas : Measurable indA := measurable_const.indicator hA
  rw [Measure.map_apply hΦ_meas hA,
    Measure.prod_apply (hΦ_meas hA), Measure.prod_apply hA]
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas
    (measurable_measure_prodMk_left (hΦ_meas hA))]
  simp only [Pi.mul_apply]
  have hLHS :
      ∫⁻ x : ℝ, ENNReal.ofReal (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n x) *
        (volume.withDensity fun y ↦
          ENNReal.ofReal (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n y))
          (Prod.mk x ⁻¹' (Φ ⁻¹' A)) =
      ∫⁻ x : ℝ, ∫⁻ y : ℝ,
        indA (Φ (x, y)) *
          (ENNReal.ofReal (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n x) *
            ENNReal.ofReal (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n y)) := by
    refine lintegral_congr fun x ↦ ?_
    rw [withDensity_apply _ (measurable_prodMk_left (hΦ_meas hA)),
      ← lintegral_indicator (measurable_prodMk_left (hΦ_meas hA)),
      ← lintegral_const_mul _ (hdens_meas.indicator (measurable_prodMk_left (hΦ_meas hA)))]
    refine lintegral_congr fun y ↦ ?_
    by_cases hxy : Φ (x, y) ∈ A
    · have hmem : y ∈ Prod.mk x ⁻¹' (Φ ⁻¹' A) := hxy
      simp [indA, Set.indicator_of_mem hxy, Set.indicator_of_mem hmem]
    · have hmem : y ∉ Prod.mk x ⁻¹' (Φ ⁻¹' A) := hxy
      simp [indA, Set.indicator_of_notMem hxy, Set.indicator_of_notMem hmem]
  rw [hLHS]
  -- Change of variables `(x, y) ↦ (s, d) = (x + y, x - y)` via 1D Fubini.
  have hcov : (∫⁻ x : ℝ, ∫⁻ y : ℝ,
        indA (Φ (x, y)) *
          (ENNReal.ofReal (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n x) *
            ENNReal.ofReal (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n y))) =
      ∫⁻ s : ℝ, ∫⁻ d : ℝ,
        indA (s, stage2CondGaussian M n s d) * ENNReal.ofReal (stage2JointDensity M n s d) := by
    have hshift : ∀ x : ℝ, (∫⁻ y : ℝ,
          indA (Φ (x, y)) *
            (ENNReal.ofReal (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n x) *
              ENNReal.ofReal (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n y))) =
        ∫⁻ s : ℝ,
          indA (s, stage2CondGaussian M n s (2 * x - s)) *
            (ENNReal.ofReal (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n x) *
              ENNReal.ofReal
                (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n (s - x))) :=
      fun x ↦ by
        rw [← lintegral_sub_right_eq_self _ x]
        refine lintegral_congr fun s ↦ ?_
        have h1 : x + (s - x) = s := by ring
        have h2 : x - (s - x) = 2 * x - s := by ring
        simp only [Φ, h1, h2]
    simp_rw [hshift]
    have hmeas_sx : Measurable (fun p : ℝ × ℝ ↦
        indA (p.2, stage2CondGaussian M n p.2 (2 * p.1 - p.2)) *
          (ENNReal.ofReal (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n p.1) *
            ENNReal.ofReal
              (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n (p.2 - p.1)))) :=
      (hindA_meas.comp (measurable_snd.prodMk ((measurable_stage2CondGaussian M n).comp
        (measurable_snd.prodMk ((measurable_const.mul measurable_fst).sub measurable_snd))))).mul
        ((hdens_meas.comp measurable_fst).mul
          (hdens_meas.comp (measurable_snd.sub measurable_fst)))
    rw [lintegral_lintegral_swap hmeas_sx.aemeasurable]
    refine lintegral_congr fun s ↦ ?_
    have hscale : (∫⁻ x : ℝ,
          indA (s, stage2CondGaussian M n s (2 * x - s)) *
            (ENNReal.ofReal (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n x) *
              ENNReal.ofReal
                (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n (s - x)))) =
        ENNReal.ofReal (1 / 2) * ∫⁻ d : ℝ,
          indA (s, stage2CondGaussian M n s d) *
            (ENNReal.ofReal
                (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s + d) / 2)) *
              ENNReal.ofReal
                (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s - d) / 2))) := by
      let g : ℝ → ℝ≥0∞ := fun d ↦
        indA (s, stage2CondGaussian M n s d) *
          (ENNReal.ofReal
              (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s + d) / 2)) *
            ENNReal.ofReal
              (smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s - d) / 2)))
      have hg_meas : Measurable g :=
        (hindA_meas.comp (measurable_const.prodMk
          ((measurable_stage2CondGaussian M n).comp (measurable_const.prodMk measurable_id)))).mul
          ((hdens_meas.comp ((measurable_const.add measurable_id).div_const 2)).mul
            (hdens_meas.comp ((measurable_const.sub measurable_id).div_const 2)))
      have hmul : ∫⁻ x : ℝ, g (2 * x - s) = ENNReal.ofReal (1 / 2) * ∫⁻ d : ℝ, g d := by
        have hmap : Measure.map (fun x : ℝ ↦ (2 : ℝ) * x) volume =
            ENNReal.ofReal |(2 : ℝ)⁻¹| • volume := Real.map_volume_mul_left (by norm_num)
        have h1 :
            ∫⁻ u : ℝ, g (u - s) ∂(Measure.map (fun x : ℝ ↦ (2 : ℝ) * x) volume) =
            ∫⁻ x : ℝ, g (2 * x - s) :=
          lintegral_map (hg_meas.comp (measurable_id.sub measurable_const))
            (measurable_const.mul measurable_id)
        rw [← h1, hmap, lintegral_smul_measure, lintegral_sub_right_eq_self g s]
        congr 2; norm_num
      rw [← hmul]
      refine lintegral_congr fun x ↦ ?_
      have h1 : (s + (2 * x - s)) / 2 = x := by ring
      have h2 : (s - (2 * x - s)) / 2 = s - x := by ring
      simp only [g, h1, h2]
    rw [hscale, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun d ↦ ?_
    rw [stage2JointDensity,
      ← ENNReal.ofReal_mul
        (smoothMixtureSumDensity_nonneg M.hpS_pos.le M.hpB_pos.le M.μS M.vSNN M.νB n _),
      ← mul_assoc, mul_comm (ENNReal.ofReal (1 / 2)) (indA _), mul_assoc,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 2; ring
  rw [hcov]
  rw [lintegral_withDensity_eq_lintegral_mul _ hconv_meas (measurable_measure_prodMk_left hA)]
  simp only [Pi.mul_apply]
  refine lintegral_congr fun s ↦ ?_
  have hcs_pos : 0 < stage2ConvDensity M n s := stage2ConvDensity_pos M hn s
  have hmg : Measurable (stage2CondGaussian M n s) :=
    (measurable_stage2CondGaussian M n).comp (measurable_const.prodMk measurable_id)
  have hinner : (∫⁻ d : ℝ,
        indA (s, stage2CondGaussian M n s d) * ENNReal.ofReal (stage2JointDensity M n s d)) =
      ENNReal.ofReal (stage2ConvDensity M n s) *
        (stage2CondMeasure M n s)
          (stage2CondGaussian M n s ⁻¹' (Prod.mk s ⁻¹' A)) := by
    have hset_meas : MeasurableSet (stage2CondGaussian M n s ⁻¹' (Prod.mk s ⁻¹' A)) :=
      hmg (measurable_prodMk_left hA)
    rw [stage2CondMeasure, withDensity_apply _ hset_meas,
      ← lintegral_indicator hset_meas,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun d ↦ ?_
    by_cases hd : (s, stage2CondGaussian M n s d) ∈ A
    · have hmem : d ∈ stage2CondGaussian M n s ⁻¹' (Prod.mk s ⁻¹' A) := hd
      simp only [indA, Set.indicator_of_mem hd, one_mul, Set.indicator_of_mem hmem,
        stage2CondDensity]
      rw [← ENNReal.ofReal_mul hcs_pos.le, mul_div_cancel₀ _ hcs_pos.ne']
    · have hmem : d ∉ stage2CondGaussian M n s ⁻¹' (Prod.mk s ⁻¹' A) := hd
      simp [indA, Set.indicator_of_notMem hd, Set.indicator_of_notMem hmem]
  rw [hinner, ← Measure.map_apply hmg (measurable_prodMk_left hA),
    map_stage2CondGaussian M hn s]

end Stage2CondDefs

/-! ### Symmetric cumulant expansion and pointwise/Chernoff joint density bounds -/

section CumulantSymTaylor

private lemma nonneg_pow_le_of_deriv {g : ℝ → ℝ} {t C : ℝ} (ht : 0 ≤ t) (k : ℕ)
    (hg0 : g 0 = 0)
    (hdiff : ∀ x ∈ Icc 0 t, DifferentiableAt ℝ g x)
    (hderiv : ∀ x ∈ Icc 0 t, deriv g x ≤ C * x ^ k) :
    g t ≤ C / ((k + 1 : ℕ) : ℝ) * t ^ (k + 1) := by
  let φ : ℝ → ℝ := fun x ↦ g x - C / ((k + 1 : ℕ) : ℝ) * x ^ (k + 1)
  have hmono : AntitoneOn φ (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun x hx ↦ ((hdiff x hx).sub (by fun_prop)).continuousAt.continuousWithinAt)
      (fun x hx ↦ ((hdiff x (interior_subset hx)).sub (by fun_prop)).differentiableWithinAt)
      (fun x hx ↦ ?_)
    have hx' : x ∈ Icc 0 t := interior_subset hx
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have h2 : HasDerivAt (fun y : ℝ ↦ C / ((k + 1 : ℕ) : ℝ) * y ^ (k + 1))
        (C * x ^ k) x := by
      have hp := (hasDerivAt_pow (k + 1) x).const_mul (C / ((k + 1 : ℕ) : ℝ))
      convert hp using 1
      simp only [Nat.add_sub_cancel]
      field_simp [hk]
    rw [((hdiff x hx').hasDerivAt.fun_sub h2).deriv]
    linarith [hderiv x hx']
  have hle := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [φ] at hle
  rw [hg0, zero_pow (Nat.succ_ne_zero k), mul_zero, sub_zero] at hle
  linarith

private lemma abs_le_pow_of_deriv_seg {f : ℝ → ℝ} {δ C : ℝ} (k : ℕ)
    (hf0 : f 0 = 0)
    (hdiff : ∀ x ∈ Icc (min 0 δ) (max 0 δ), DifferentiableAt ℝ f x)
    (hderiv : ∀ x ∈ Icc (min 0 δ) (max 0 δ), |deriv f x| ≤ C * |x| ^ k) :
    |f δ| ≤ C / ((k + 1 : ℕ) : ℝ) * |δ| ^ (k + 1) := by
  rcases le_total 0 δ with hδ | hδ
  · rw [min_eq_left hδ, max_eq_right hδ] at hdiff hderiv
    rw [abs_of_nonneg hδ]
    have hup : f δ ≤ C / ((k + 1 : ℕ) : ℝ) * δ ^ (k + 1) :=
      nonneg_pow_le_of_deriv hδ k hf0 hdiff (fun x hx ↦ by
        have h1 := (abs_le.mp (hderiv x hx)).2
        rwa [abs_of_nonneg hx.1] at h1)
    have hlo : -f δ ≤ C / ((k + 1 : ℕ) : ℝ) * δ ^ (k + 1) :=
      nonneg_pow_le_of_deriv (g := fun y ↦ -f y) hδ k (by simp [hf0])
        (fun x hx ↦ (hdiff x hx).neg)
        (fun x hx ↦ by
          rw [((hdiff x hx).hasDerivAt.fun_neg).deriv]
          have h1 := (abs_le.mp (hderiv x hx)).1
          rw [abs_of_nonneg hx.1] at h1; linarith)
    exact abs_le.mpr ⟨by linarith, hup⟩
  · rw [min_eq_right hδ, max_eq_left hδ] at hdiff hderiv
    have hnd : 0 ≤ -δ := neg_nonneg.mpr hδ
    rw [abs_of_nonpos hδ]
    have hdiff_neg : ∀ x ∈ Icc 0 (-δ),
        DifferentiableAt ℝ (fun y ↦ f (-y)) x := fun x hx ↦
      (hdiff (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x
        (hasDerivAt_neg x).differentiableAt
    have hder_neg : ∀ x ∈ Icc 0 (-δ),
        |deriv (fun y ↦ f (-y)) x| ≤ C * x ^ k := fun x hx ↦ by
      have hd : HasDerivAt (fun y ↦ f (-y)) (deriv f (-x) * (-1)) x :=
        HasDerivAt.comp x (hdiff (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).hasDerivAt
          (hasDerivAt_neg x)
      rw [hd.deriv, mul_neg_one, abs_neg]
      have h1 := hderiv (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rwa [abs_neg, abs_of_nonneg hx.1] at h1
    have hup : f (-(-δ)) ≤ C / ((k + 1 : ℕ) : ℝ) * (-δ) ^ (k + 1) :=
      nonneg_pow_le_of_deriv (g := fun y ↦ f (-y)) hnd k (by simp [hf0]) hdiff_neg
        (fun x hx ↦ (abs_le.mp (hder_neg x hx)).2)
    have hlo : -f (-(-δ)) ≤ C / ((k + 1 : ℕ) : ℝ) * (-δ) ^ (k + 1) :=
      nonneg_pow_le_of_deriv (g := fun y ↦ -f (-y)) hnd k (by simp [hf0])
        (fun x hx ↦ (hdiff_neg x hx).neg)
        (fun x hx ↦ by
          rw [((hdiff_neg x hx).hasDerivAt.fun_neg).deriv]
          linarith [(abs_le.mp (hder_neg x hx)).1])
    rw [neg_neg] at hup hlo
    exact abs_le.mpr ⟨by linarith, hup⟩

private lemma analyticAt_iteratedDeriv {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    ∀ k : ℕ, AnalyticAt ℝ (iteratedDeriv k f) x
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | k + 1 => by
      have ih := analyticAt_iteratedDeriv hf k
      simpa [iteratedDeriv_succ] using ih.deriv

/-- Uniform bounds on the 3rd and 4th derivatives of the cumulant generating function on
`[-h₂, h₂]`. -/
lemma cgf_deriv_bounds {μ : Measure ℝ} (P : KmtTiltParams μ)
    {h₂ : ℝ} (hh₂_le : h₂ ≤ P.h₁) :
    ∃ M₃ M₄ : ℝ, 1 ≤ M₃ ∧ 1 ≤ M₄ ∧
      (∀ h : ℝ, |h| ≤ h₂ → |iteratedDeriv 3 (cgf id μ) h| ≤ M₃) ∧
      (∀ h : ℝ, |h| ≤ h₂ → |iteratedDeriv 4 (cgf id μ) h| ≤ M₄) := by
  have hcont : ∀ k : ℕ,
      ContinuousOn (iteratedDeriv k (cgf id μ)) (Icc (-h₂) h₂) := fun k h hh ↦
    (analyticAt_iteratedDeriv
      (analyticAt_cgf (P.mem_interior h ((abs_le.mpr hh).trans hh₂_le))) k)
      |>.continuousAt.continuousWithinAt
  obtain ⟨B₃, hB₃⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont 3)
  obtain ⟨B₄, hB₄⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont 4)
  refine ⟨max 1 B₃, max 1 B₄, le_max_left _ _, le_max_left _ _,
    fun h hh ↦ ?_, fun h hh ↦ ?_⟩
  · have h1 : |iteratedDeriv 3 (cgf id μ) h| ≤ B₃ := by
      simpa [Real.norm_eq_abs] using hB₃ h (abs_le.mp hh)
    exact h1.trans (le_max_right _ _)
  · have h1 : |iteratedDeriv 4 (cgf id μ) h| ≤ B₄ := by
      simpa [Real.norm_eq_abs] using hB₄ h (abs_le.mp hh)
    exact h1.trans (le_max_right _ _)

/-- Two-sided inversion of `deriv (cgf id μ)` on `|u| ≤ h₂ / 2`. -/
lemma invert_deriv_cgf_two_sided {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmean : ∫ x, x ∂μ = 0) (P : KmtTiltParams μ)
    {h₂ : ℝ} (hh₂_pos : 0 < h₂) (hh₂_le : h₂ ≤ P.h₁)
    {u : ℝ} (hu : |u| ≤ h₂ / 2) :
    ∃ h : ℝ, |h| ≤ h₂ ∧ deriv (cgf id μ) h = u ∧ |h| ≤ 2 * |u| := by
  have hdiff : ∀ x ∈ Icc (-h₂) h₂,
      HasDerivAt (deriv (cgf id μ)) (iteratedDeriv 2 (cgf id μ) x) x := fun x hx ↦ by
    have hda : DifferentiableAt ℝ (deriv (cgf id μ)) x :=
      (analyticAt_cgf (P.mem_interior x ((abs_le.mpr hx).trans hh₂_le))).deriv.differentiableAt
    have heq : deriv (deriv (cgf id μ)) x = iteratedDeriv 2 (cgf id μ) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [← heq]; exact hda.hasDerivAt
  have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet id μ) :=
    P.mem_interior 0 (by simp [P.h₁_pos.le])
  have hμ0 : deriv (cgf id μ) 0 = 0 := by
    rw [deriv_cgf_zero h0_mem]; simpa [id_eq] using hmean
  have hslope : ∀ x ∈ Icc (-h₂) h₂, ∀ y ∈ Icc (-h₂) h₂, x < y →
      (1 / 2) * (y - x) ≤ deriv (cgf id μ) y - deriv (cgf id μ) x := fun x hx y hy hxy ↦ by
    obtain ⟨c, hc, hmc⟩ := exists_deriv_eq_slope (deriv (cgf id μ)) hxy
      (fun t ht ↦
        (hdiff t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hdiff t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩).differentiableAt
          |>.differentiableWithinAt)
    have hc_mem : c ∈ Icc (-h₂) h₂ := ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
    rw [(hdiff c hc_mem).deriv, eq_div_iff (sub_pos.mpr hxy).ne'] at hmc
    have hv := P.var_ge_half c ((abs_le.mpr hc_mem).trans hh₂_le)
    nlinarith [sub_pos.mpr hxy]
  have hlo : deriv (cgf id μ) (-h₂) ≤ -(h₂ / 2) := by
    have h1 := hslope (-h₂) ⟨le_rfl, by linarith⟩ 0
      ⟨by linarith, hh₂_pos.le⟩ (by linarith)
    linarith [hμ0]
  have hhi : h₂ / 2 ≤ deriv (cgf id μ) h₂ := by
    have h1 := hslope 0 ⟨by linarith, hh₂_pos.le⟩ h₂ ⟨by linarith, le_rfl⟩ hh₂_pos
    linarith [hμ0]
  have hcont : ContinuousOn (deriv (cgf id μ)) (Icc (-h₂) h₂) := fun x hx ↦
    (hdiff x hx).continuousAt.continuousWithinAt
  have hu_mem : u ∈ Icc (deriv (cgf id μ) (-h₂)) (deriv (cgf id μ) h₂) :=
    ⟨hlo.trans (abs_le.mp hu).1, (abs_le.mp hu).2.trans hhi⟩
  obtain ⟨h, hhIcc, hμh⟩ := intermediate_value_Icc (by linarith : -h₂ ≤ h₂) hcont hu_mem
  have habs_le : |h| ≤ 2 * |u| := by
    rcases lt_trichotomy h 0 with hlt | rfl | hgt
    · have h1 := hslope h hhIcc 0 ⟨by linarith, hh₂_pos.le⟩ hlt
      rw [hμ0, hμh] at h1
      have hu_neg : u ≤ 0 := by linarith
      rw [abs_of_neg hlt, abs_of_nonpos hu_neg]; linarith
    · simp
    · have h1 := hslope 0 ⟨by linarith, hh₂_pos.le⟩ h hhIcc hgt
      rw [hμ0, hμh] at h1
      have hu_pos : 0 ≤ u := by linarith
      rw [abs_of_pos hgt, abs_of_nonneg hu_pos]; linarith
  exact ⟨h, abs_le.mpr hhIcc, hμh, habs_le⟩

private lemma cgf_taylor_around {μ : Measure ℝ} (P : KmtTiltParams μ)
    {h₂ M₄ : ℝ} (hh₂_le : h₂ ≤ P.h₁)
    (hM₄ : ∀ h : ℝ, |h| ≤ h₂ → |iteratedDeriv 4 (cgf id μ) h| ≤ M₄)
    {h₀ δ : ℝ} (hh₀ : |h₀| ≤ h₂) (hh₁ : |h₀ + δ| ≤ h₂) :
    let Λ := cgf id μ
    let u := deriv Λ h₀
    let a := iteratedDeriv 2 Λ h₀
    let b := iteratedDeriv 3 Λ h₀
    |iteratedDeriv 2 Λ (h₀ + δ) - a - b * δ| ≤ (M₄ / 2) * δ ^ 2 ∧
    |deriv Λ (h₀ + δ) - u - a * δ - (b / 2) * δ ^ 2| ≤ (M₄ / 6) * |δ| ^ 3 ∧
    |Λ (h₀ + δ) - Λ h₀ - u * δ - (a / 2) * δ ^ 2 - (b / 6) * δ ^ 3| ≤
      (M₄ / 24) * δ ^ 4 := by
  intro Λ u a b
  have hseg : ∀ t ∈ Icc (min 0 δ) (max 0 δ), |h₀ + t| ≤ h₂ := fun t ht ↦ by
    have h0' := abs_le.mp hh₀
    have h1' := abs_le.mp hh₁
    rcases le_total 0 δ with hδ | hδ
    · rw [min_eq_left hδ, max_eq_right hδ] at ht
      exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [min_eq_right hδ, max_eq_left hδ] at ht
      exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hda : ∀ k : ℕ, ∀ t ∈ Icc (min 0 δ) (max 0 δ),
      HasDerivAt (fun x ↦ iteratedDeriv k Λ (h₀ + x))
        (iteratedDeriv (k + 1) Λ (h₀ + t)) t :=
    fun k t ht ↦ by
      have han : AnalyticAt ℝ (iteratedDeriv k Λ) (h₀ + t) :=
        analyticAt_iteratedDeriv
          (analyticAt_cgf (P.mem_interior (h₀ + t) ((hseg t ht).trans hh₂_le))) k
      have hd1 : HasDerivAt (iteratedDeriv k Λ)
          (iteratedDeriv (k + 1) Λ (h₀ + t)) (h₀ + t) := by
        rw [iteratedDeriv_succ]; exact han.differentiableAt.hasDerivAt
      have hd2 : HasDerivAt (fun x : ℝ ↦ h₀ + x) 1 t := (hasDerivAt_id t).const_add h₀
      have hcomp := hd1.comp t hd2
      rw [mul_one] at hcomp; exact hcomp
  -- Step 1: 3rd derivative bound `|Λ'''(h₀ + t) - b| ≤ M₄ * |t|`
  have h3 : ∀ t ∈ Icc (min 0 δ) (max 0 δ),
      |iteratedDeriv 3 Λ (h₀ + t) - b| ≤ M₄ * |t| := by
    intro t ht
    have hsub : Icc (min 0 t) (max 0 t) ⊆ Icc (min 0 δ) (max 0 δ) := by
      intro x hx
      rcases le_total 0 δ with hδ | hδ
      · rw [min_eq_left hδ, max_eq_right hδ] at ht ⊢
        rw [min_eq_left ht.1, max_eq_right ht.1] at hx
        exact ⟨hx.1, hx.2.trans ht.2⟩
      · rw [min_eq_right hδ, max_eq_left hδ] at ht ⊢
        rw [min_eq_right ht.2, max_eq_left ht.2] at hx
        exact ⟨ht.1.trans hx.1, hx.2⟩
    have hres := abs_le_pow_of_deriv_seg (f := fun x ↦ iteratedDeriv 3 Λ (h₀ + x) - b)
      (δ := t) (C := M₄) 0 (by simp [b])
      (fun x hx ↦ ((hda 3 x (hsub hx)).sub_const b).differentiableAt)
      (fun x hx ↦ by
        rw [((hda 3 x (hsub hx)).sub_const b).deriv, pow_zero, mul_one]
        exact hM₄ (h₀ + x) (hseg x (hsub hx)))
    simpa using hres
  -- Step 2: 2nd derivative bound `|Λ''(h₀ + t) - a - b * t| ≤ (M₄ / 2) * t ^ 2`
  have h2 : ∀ t ∈ Icc (min 0 δ) (max 0 δ),
      |iteratedDeriv 2 Λ (h₀ + t) - a - b * t| ≤ (M₄ / 2) * t ^ 2 := by
    intro t ht
    have hsub : Icc (min 0 t) (max 0 t) ⊆ Icc (min 0 δ) (max 0 δ) := by
      intro x hx
      rcases le_total 0 δ with hδ | hδ
      · rw [min_eq_left hδ, max_eq_right hδ] at ht ⊢
        rw [min_eq_left ht.1, max_eq_right ht.1] at hx
        exact ⟨hx.1, hx.2.trans ht.2⟩
      · rw [min_eq_right hδ, max_eq_left hδ] at ht ⊢
        rw [min_eq_right ht.2, max_eq_left ht.2] at hx
        exact ⟨ht.1.trans hx.1, hx.2⟩
    have hd2 : ∀ x ∈ Icc (min 0 t) (max 0 t),
        HasDerivAt (fun y ↦ iteratedDeriv 2 Λ (h₀ + y) - a - b * y)
          (iteratedDeriv 3 Λ (h₀ + x) - b) x := fun x hx ↦ by
      have h1 := ((hda 2 x (hsub hx)).sub_const a).fun_sub
        ((hasDerivAt_id x).const_mul b)
      simpa using h1
    have hres := abs_le_pow_of_deriv_seg
      (f := fun y ↦ iteratedDeriv 2 Λ (h₀ + y) - a - b * y)
      (δ := t) (C := M₄) 1 (by simp [a])
      (fun x hx ↦ (hd2 x hx).differentiableAt)
      (fun x hx ↦ by rw [(hd2 x hx).deriv, pow_one]; exact h3 x (hsub hx))
    simpa [sq_abs] using hres
  -- Step 3: 1st derivative bound
  have h1 : ∀ t ∈ Icc (min 0 δ) (max 0 δ),
      |deriv Λ (h₀ + t) - u - a * t - (b / 2) * t ^ 2| ≤ (M₄ / 6) * |t| ^ 3 := by
    intro t ht
    have hsub : Icc (min 0 t) (max 0 t) ⊆ Icc (min 0 δ) (max 0 δ) := by
      intro x hx
      rcases le_total 0 δ with hδ | hδ
      · rw [min_eq_left hδ, max_eq_right hδ] at ht ⊢
        rw [min_eq_left ht.1, max_eq_right ht.1] at hx
        exact ⟨hx.1, hx.2.trans ht.2⟩
      · rw [min_eq_right hδ, max_eq_left hδ] at ht ⊢
        rw [min_eq_right ht.2, max_eq_left ht.2] at hx
        exact ⟨ht.1.trans hx.1, hx.2⟩
    have hd1 : ∀ x ∈ Icc (min 0 t) (max 0 t),
        HasDerivAt (fun y ↦ deriv Λ (h₀ + y) - u - a * y - (b / 2) * y ^ 2)
          (iteratedDeriv 2 Λ (h₀ + x) - a - b * x) x := fun x hx ↦ by
      have ha1 : HasDerivAt (fun y ↦ deriv Λ (h₀ + y)) (iteratedDeriv 2 Λ (h₀ + x)) x := by
        simpa [iteratedDeriv_one] using hda 1 x (hsub hx)
      have hp : HasDerivAt (fun y : ℝ ↦ (b / 2) * y ^ 2) (b * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (b / 2) using 1; ring
      have hc := ((ha1.sub_const u).fun_sub ((hasDerivAt_id x).const_mul a)).fun_sub hp
      simpa [mul_one] using hc
    have hres := abs_le_pow_of_deriv_seg
      (f := fun y ↦ deriv Λ (h₀ + y) - u - a * y - (b / 2) * y ^ 2)
      (δ := t) (C := M₄ / 2) 2 (by simp [u])
      (fun x hx ↦ (hd1 x hx).differentiableAt)
      (fun x hx ↦ by rw [(hd1 x hx).deriv, sq_abs]; exact h2 x (hsub hx))
    have hcast : (M₄ / 2) / ((2 + 1 : ℕ) : ℝ) = M₄ / 6 := by norm_num; ring
    rwa [hcast] at hres
  -- Step 4: 0th derivative bound
  have h0 : |Λ (h₀ + δ) - Λ h₀ - u * δ - (a / 2) * δ ^ 2 - (b / 6) * δ ^ 3| ≤
      (M₄ / 24) * δ ^ 4 := by
    have hd0 : ∀ x ∈ Icc (min 0 δ) (max 0 δ),
        HasDerivAt (fun y ↦ Λ (h₀ + y) - Λ h₀ - u * y - (a / 2) * y ^ 2 - (b / 6) * y ^ 3)
          (deriv Λ (h₀ + x) - u - a * x - (b / 2) * x ^ 2) x := fun x hx ↦ by
      have ha0 : HasDerivAt (fun y ↦ Λ (h₀ + y)) (deriv Λ (h₀ + x)) x := by
        simpa [iteratedDeriv_zero, iteratedDeriv_one] using hda 0 x hx
      have hp2 : HasDerivAt (fun y : ℝ ↦ (a / 2) * y ^ 2) (a * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (a / 2) using 1; ring
      have hp3 : HasDerivAt (fun y : ℝ ↦ (b / 6) * y ^ 3) ((b / 2) * x ^ 2) x := by
        convert (hasDerivAt_pow 3 x).const_mul (b / 6) using 1; ring
      have hc := (((ha0.sub_const (Λ h₀)).fun_sub
        ((hasDerivAt_id x).const_mul u)).fun_sub hp2).fun_sub hp3
      simpa [mul_one] using hc
    have hres := abs_le_pow_of_deriv_seg
      (f := fun y ↦ Λ (h₀ + y) - Λ h₀ - u * y - (a / 2) * y ^ 2 - (b / 6) * y ^ 3)
      (δ := δ) (C := M₄ / 6) 3 (by simp)
      (fun x hx ↦ (hd0 x hx).differentiableAt)
      (fun x hx ↦ by rw [(hd0 x hx).deriv]; exact h1 x hx)
    have hcast : (M₄ / 6) / ((3 + 1 : ℕ) : ℝ) = M₄ / 24 := by norm_num; ring
    have hpow4 : |δ| ^ (3 + 1 : ℕ) = δ ^ 4 := by
      calc |δ| ^ (3 + 1 : ℕ) = (|δ| ^ 2) ^ 2 := by ring
        _ = (δ ^ 2) ^ 2 := by rw [sq_abs]
        _ = δ ^ 4 := by ring
    rwa [hcast, hpow4] at hres
  have hδ_mem : δ ∈ Icc (min 0 δ) (max 0 δ) := ⟨min_le_right 0 δ, le_max_right 0 δ⟩
  exact ⟨h2 δ hδ_mem, h1 δ hδ_mem, h0⟩

private lemma cgf_sym_rate_alg
    {a b dP dM R0P R0M R1P R1M v M₃ M₄ Δ : ℝ}
    (ha_ge : 1 / 2 ≤ a) (ha_le : a ≤ 2) (hb_le : |b| ≤ M₃)
    (hM₃_ge : 1 ≤ M₃) (hM₄_ge : 1 ≤ M₄) (hv1 : |v| ≤ 1)
    (hsqP : dP ^ 2 ≤ 4 * v ^ 2) (hsqM : dM ^ 2 ≤ 4 * v ^ 2)
    (hdm_prod : |dP * dM| ≤ 4 * v ^ 2)
    (hR1P : |R1P| ≤ (4 / 3) * M₄ * |v| ^ 3) (hR1M : |R1M| ≤ (4 / 3) * M₄ * |v| ^ 3)
    (hR0P : |R0P| ≤ (2 / 3) * M₄ * v ^ 4) (hR0M : |R0M| ≤ (2 / 3) * M₄ * v ^ 4)
    (hsum_le : |dP + dM| ≤ (8 * M₃ + 6 * M₄) * v ^ 2)
    (hkey : 2 * a * Δ =
      -(a * b / 3) * (dP + dM) * (dP ^ 2 - dP * dM + dM ^ 2) -
      (b ^ 2 / 4) * (dP ^ 4 + dM ^ 4) -
      b * (dP ^ 2 * R1P + dM ^ 2 * R1M) -
      (R1P ^ 2 + R1M ^ 2) - 2 * a * (R0P + R0M)) :
    |Δ| ≤ (80 * M₃ ^ 2 + 80 * M₃ * M₄ + 40 * M₄ ^ 2) * v ^ 4 := by
  have ha_pos : 0 < a := by linarith
  have hM₃_pos : 0 < M₃ := by linarith
  have hM₄_pos : 0 < M₄ := by linarith
  have hv2_le1 : v ^ 2 ≤ 1 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg v) hv1 2
    rw [sq_abs] at h1; linarith
  have hb2 : b ^ 2 ≤ M₃ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg b) hb_le 2
    rwa [sq_abs] at h1
  have hqP : dP ^ 4 ≤ 16 * v ^ 4 := by
    have h1 := pow_le_pow_left₀ (sq_nonneg dP) hsqP 2; linarith
  have hqM : dM ^ 4 ≤ 16 * v ^ 4 := by
    have h1 := pow_le_pow_left₀ (sq_nonneg dM) hsqM 2; linarith
  have hv5 : |v| ^ 5 ≤ v ^ 4 := by
    have h4 : |v| ^ 4 = v ^ 4 := by
      calc |v| ^ 4 = (|v| ^ 2) ^ 2 := by ring
        _ = (v ^ 2) ^ 2 := by rw [sq_abs]
        _ = v ^ 4 := by ring
    have h5 : |v| ^ 5 = |v| * v ^ 4 := by
      calc |v| ^ 5 = |v| * |v| ^ 4 := by ring
        _ = |v| * v ^ 4 := by rw [h4]
    rw [h5]; nlinarith only [hv1, pow_nonneg (sq_nonneg v) 2]
  have hv6 : |v| ^ 6 ≤ v ^ 4 := by
    have h6 : |v| ^ 6 = v ^ 2 * v ^ 4 := by
      calc |v| ^ 6 = (|v| ^ 2) ^ 3 := by ring
        _ = (v ^ 2) ^ 3 := by rw [sq_abs]
        _ = v ^ 2 * v ^ 4 := by ring
    rw [h6]; nlinarith only [hv2_le1, pow_nonneg (sq_nonneg v) 2]
  have ht1 : |-(a * b / 3) * (dP + dM) * (dP ^ 2 - dP * dM + dM ^ 2)| ≤
      (8 * M₃ * (8 * M₃ + 6 * M₄)) * v ^ 4 := by
    have hquad : |dP ^ 2 - dP * dM + dM ^ 2| ≤ 12 * v ^ 2 := by
      calc |dP ^ 2 - dP * dM + dM ^ 2|
          ≤ |dP ^ 2| + |dP * dM| + |dM ^ 2| := by
            have h1 := abs_add_le (dP ^ 2 - dP * dM) (dM ^ 2)
            have h2 := abs_sub (dP ^ 2) (dP * dM)
            linarith
        _ = dP ^ 2 + |dP * dM| + dM ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg dP), abs_of_nonneg (sq_nonneg dM)]
        _ ≤ 12 * v ^ 2 := by linarith [hsqP, hsqM, hdm_prod]
    rw [abs_mul, abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos ha_pos,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hprod : a * |b| / 3 ≤ (2 / 3) * M₃ := by
      have h1 : a * |b| ≤ 2 * M₃ := mul_le_mul ha_le hb_le (abs_nonneg b) (by norm_num)
      linarith
    calc a * |b| / 3 * |dP + dM| * |dP ^ 2 - dP * dM + dM ^ 2|
        ≤ ((2 / 3) * M₃) * ((8 * M₃ + 6 * M₄) * v ^ 2) * (12 * v ^ 2) := by
          have h12 := mul_le_mul hprod hsum_le (abs_nonneg _) (by positivity)
          exact mul_le_mul h12 hquad (abs_nonneg _) (by positivity)
      _ = 8 * M₃ * (8 * M₃ + 6 * M₄) * v ^ 4 := by ring
  have ht2 : |(b ^ 2 / 4) * (dP ^ 4 + dM ^ 4)| ≤ 8 * M₃ ^ 2 * v ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ b ^ 2 / 4),
      abs_of_nonneg (add_nonneg (by positivity) (by positivity))]
    calc b ^ 2 / 4 * (dP ^ 4 + dM ^ 4)
        ≤ (M₃ ^ 2 / 4) * (32 * v ^ 4) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = 8 * M₃ ^ 2 * v ^ 4 := by ring
  have ht3 : |b * (dP ^ 2 * R1P + dM ^ 2 * R1M)| ≤ 12 * M₃ * M₄ * v ^ 4 := by
    rw [abs_mul]
    have hin : |dP ^ 2 * R1P + dM ^ 2 * R1M| ≤ 12 * M₄ * v ^ 4 := by
      calc |dP ^ 2 * R1P + dM ^ 2 * R1M|
          ≤ |dP ^ 2 * R1P| + |dM ^ 2 * R1M| := abs_add_le _ _
        _ = dP ^ 2 * |R1P| + dM ^ 2 * |R1M| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg dP), abs_of_nonneg (sq_nonneg dM)]
        _ ≤ (4 * v ^ 2) * ((4 / 3) * M₄ * |v| ^ 3) +
              (4 * v ^ 2) * ((4 / 3) * M₄ * |v| ^ 3) := by
            have h1 := mul_le_mul hsqP hR1P (abs_nonneg _) (by positivity)
            have h2 := mul_le_mul hsqM hR1M (abs_nonneg _) (by positivity)
            linarith
        _ = (32 / 3) * M₄ * (v ^ 2 * |v| ^ 3) := by ring
        _ = (32 / 3) * M₄ * |v| ^ 5 := by
            have h5 : v ^ 2 * |v| ^ 3 = |v| ^ 5 := by rw [← sq_abs v]; ring
            rw [h5]
        _ ≤ 12 * M₄ * v ^ 4 := by
            have hv4_nn : 0 ≤ v ^ 4 := by positivity
            nlinarith only [hv5, hM₄_pos, hv4_nn]
    exact (mul_le_mul hb_le hin (abs_nonneg _) hM₃_pos.le).trans (by ring_nf; exact le_rfl)
  have ht4 : |R1P ^ 2 + R1M ^ 2| ≤ 4 * M₄ ^ 2 * v ^ 4 := by
    rw [abs_of_nonneg (add_nonneg (sq_nonneg R1P) (sq_nonneg R1M))]
    have hP2 : R1P ^ 2 ≤ ((4 / 3) * M₄ * |v| ^ 3) ^ 2 := by
      rw [← sq_abs R1P]; exact pow_le_pow_left₀ (abs_nonneg _) hR1P 2
    have hM2 : R1M ^ 2 ≤ ((4 / 3) * M₄ * |v| ^ 3) ^ 2 := by
      rw [← sq_abs R1M]; exact pow_le_pow_left₀ (abs_nonneg _) hR1M 2
    have h6 : ((4 / 3) * M₄ * |v| ^ 3) ^ 2 = (16 / 9) * M₄ ^ 2 * |v| ^ 6 := by ring
    rw [h6] at hP2 hM2
    have hv4_nn : 0 ≤ v ^ 4 := by positivity
    nlinarith only [hP2, hM2, hv6, hM₄_pos, hv4_nn]
  have ht5 : |2 * a * (R0P + R0M)| ≤ 6 * M₄ * v ^ 4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * a)]
    have h0s : |R0P + R0M| ≤ (4 / 3) * M₄ * v ^ 4 :=
      (abs_add_le R0P R0M).trans (by linarith only [hR0P, hR0M])
    have h1 := mul_le_mul (show 2 * a ≤ 4 by linarith) h0s (abs_nonneg _) (by norm_num)
    have hv4_nn : 0 ≤ v ^ 4 := by positivity
    nlinarith only [h1, hM₄_pos, hv4_nn]
  have htotal : 2 * a * |Δ| ≤ (72 * M₃ ^ 2 + 60 * M₃ * M₄ + 10 * M₄ ^ 2) * v ^ 4 := by
    rw [← abs_of_pos (by positivity : 0 < 2 * a), ← abs_mul, hkey]
    have htri : ∀ x1 x2 x3 x4 x5 : ℝ,
        |x1 - x2 - x3 - x4 - x5| ≤ |x1| + |x2| + |x3| + |x4| + |x5| := fun x1 x2 x3 x4 x5 ↦ by
      have h1 := abs_sub (x1 - x2 - x3 - x4) x5
      have h2 := abs_sub (x1 - x2 - x3) x4
      have h3 := abs_sub (x1 - x2) x3
      have h4 := abs_sub x1 x2
      linarith
    have hM4_le : M₄ ≤ M₄ ^ 2 := by nlinarith only [hM₄_ge]
    have hv4_nn : 0 ≤ v ^ 4 := by positivity
    have hsum := htri (-(a * b / 3) * (dP + dM) * (dP ^ 2 - dP * dM + dM ^ 2))
      ((b ^ 2 / 4) * (dP ^ 4 + dM ^ 4)) (b * (dP ^ 2 * R1P + dM ^ 2 * R1M))
      (R1P ^ 2 + R1M ^ 2) (2 * a * (R0P + R0M))
    have h6 : 6 * M₄ * v ^ 4 ≤ 6 * M₄ ^ 2 * v ^ 4 := by nlinarith only [hM4_le, hv4_nn]
    linarith only [hsum, ht1, ht2, ht3, ht4, ht5, h6]
  have h2a_ge : 1 ≤ 2 * a := by linarith
  have hcoeff : 72 * M₃ ^ 2 + 60 * M₃ * M₄ + 10 * M₄ ^ 2 ≤
      80 * M₃ ^ 2 + 80 * M₃ * M₄ + 40 * M₄ ^ 2 := by
    nlinarith only [hM₃_pos, hM₄_pos]
  have hle_rhs : (72 * M₃ ^ 2 + 60 * M₃ * M₄ + 10 * M₄ ^ 2) * v ^ 4 ≤
      (80 * M₃ ^ 2 + 80 * M₃ * M₄ + 40 * M₄ ^ 2) * v ^ 4 * (2 * a) := by
    have h1 := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ v ^ 4)
    have h2 := mul_le_mul_of_nonneg_left h2a_ge
      (by positivity : 0 ≤ (80 * M₃ ^ 2 + 80 * M₃ * M₄ + 40 * M₄ ^ 2) * v ^ 4)
    linarith
  nlinarith only [htotal, hle_rhs, h2a_ge, abs_nonneg Δ]

private lemma cgf_sym_var_alg
    {a b aP aM dP dM R2P R2M v M₃ M₄ : ℝ}
    (ha_ge : 1 / 2 ≤ a) (ha_le : a ≤ 2) (haP_ge : 1 / 2 ≤ aP) (haM_ge : 1 / 2 ≤ aM)
    (hb_le : |b| ≤ M₃) (hM₃_ge : 1 ≤ M₃) (hM₄_ge : 1 ≤ M₄) (hv1 : |v| ≤ 1)
    (hdP_le : |dP| ≤ 2 * |v|) (hdM_le : |dM| ≤ 2 * |v|)
    (hdm_prod : |dP * dM| ≤ 4 * v ^ 2)
    (hR2P : |R2P| ≤ 2 * M₄ * v ^ 2) (hR2M : |R2M| ≤ 2 * M₄ * v ^ 2)
    (hsum_le : |dP + dM| ≤ (8 * M₃ + 6 * M₄) * v ^ 2)
    (hp : aP = a + b * dP + R2P) (hm : aM = a + b * dM + R2M) :
    |a / Real.sqrt (aP * aM) - 1| ≤
      (64 * M₃ ^ 2 + 64 * M₃ * M₄ + 32 * M₄ ^ 2) * v ^ 2 := by
  have ha_pos : 0 < a := by linarith
  have hM₃_pos : 0 < M₃ := by linarith
  have hM₄_pos : 0 < M₄ := by linarith
  have hv2_le1 : v ^ 2 ≤ 1 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg v) hv1 2
    rw [sq_abs] at h1; linarith
  have hb2 : b ^ 2 ≤ M₃ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg b) hb_le 2
    rwa [sq_abs] at h1
  have hprod_ge : 1 / 4 ≤ aP * aM := by nlinarith only [haP_ge, haM_ge]
  have hsq_ge : 1 / 2 ≤ Real.sqrt (aP * aM) := Real.le_sqrt_of_sq_le (by linarith)
  have hsq_pos : 0 < Real.sqrt (aP * aM) := by linarith
  have hdiff_id : aP * aM - a ^ 2 =
      a * b * (dP + dM) + b ^ 2 * (dP * dM) +
      (a + b * dP) * R2M + (a + b * dM) * R2P + R2P * R2M := by
    rw [hp, hm]; ring
  have habP : |a + b * dP| ≤ 2 + 2 * M₃ := by
    calc |a + b * dP| ≤ |a| + |b * dP| := abs_add_le _ _
      _ = a + |b| * |dP| := by rw [abs_of_pos ha_pos, abs_mul]
      _ ≤ 2 + M₃ * (2 * |v|) :=
          add_le_add ha_le (mul_le_mul hb_le hdP_le (abs_nonneg _) hM₃_pos.le)
      _ ≤ 2 + 2 * M₃ := by nlinarith only [hv1, hM₃_pos]
  have habM : |a + b * dM| ≤ 2 + 2 * M₃ := by
    calc |a + b * dM| ≤ |a| + |b * dM| := abs_add_le _ _
      _ = a + |b| * |dM| := by rw [abs_of_pos ha_pos, abs_mul]
      _ ≤ 2 + M₃ * (2 * |v|) :=
          add_le_add ha_le (mul_le_mul hb_le hdM_le (abs_nonneg _) hM₃_pos.le)
      _ ≤ 2 + 2 * M₃ := by nlinarith only [hv1, hM₃_pos]
  have hdiff_le : |aP * aM - a ^ 2| ≤
      (20 * M₃ ^ 2 + 28 * M₃ * M₄ + 12 * M₄ ^ 2) * v ^ 2 := by
    rw [hdiff_id]
    have h1 : |a * b * (dP + dM)| ≤ 2 * M₃ * (8 * M₃ + 6 * M₄) * v ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos ha_pos]
      have hab : a * |b| ≤ 2 * M₃ := mul_le_mul ha_le hb_le (abs_nonneg b) (by norm_num)
      exact (mul_le_mul hab hsum_le (abs_nonneg _) (by positivity)).trans
        (by ring_nf; exact le_rfl)
    have h2 : |b ^ 2 * (dP * dM)| ≤ 4 * M₃ ^ 2 * v ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg b)]
      exact (mul_le_mul hb2 hdm_prod (abs_nonneg _) (by positivity)).trans
        (by ring_nf; exact le_rfl)
    have h3 : |(a + b * dP) * R2M| ≤ (2 + 2 * M₃) * (2 * M₄ * v ^ 2) := by
      rw [abs_mul]; exact mul_le_mul habP hR2M (abs_nonneg _) (by positivity)
    have h4 : |(a + b * dM) * R2P| ≤ (2 + 2 * M₃) * (2 * M₄ * v ^ 2) := by
      rw [abs_mul]; exact mul_le_mul habM hR2P (abs_nonneg _) (by positivity)
    have h5 : |R2P * R2M| ≤ 4 * M₄ ^ 2 * v ^ 2 := by
      rw [abs_mul]
      have h5a := mul_le_mul hR2P hR2M (abs_nonneg _) (by positivity)
      have hv4 : v ^ 2 * v ^ 2 ≤ v ^ 2 := by nlinarith only [hv2_le1, sq_nonneg v]
      nlinarith only [h5a, hv4, hM₄_pos]
    have htri : ∀ x1 x2 x3 x4 x5 : ℝ,
        |x1 + x2 + x3 + x4 + x5| ≤ |x1| + |x2| + |x3| + |x4| + |x5| := fun x1 x2 x3 x4 x5 ↦ by
      have ha1 := abs_add_le (x1 + x2 + x3 + x4) x5
      have ha2 := abs_add_le (x1 + x2 + x3) x4
      have ha3 := abs_add_le (x1 + x2) x3
      have ha4 := abs_add_le x1 x2
      linarith
    have hM4_le : M₄ ≤ M₃ * M₄ := by nlinarith only [hM₃_ge, hM₄_pos]
    have hsum := htri (a * b * (dP + dM)) (b ^ 2 * (dP * dM))
      ((a + b * dP) * R2M) ((a + b * dM) * R2P) (R2P * R2M)
    have h8 : 8 * M₄ * v ^ 2 ≤ 8 * M₃ * M₄ * v ^ 2 := by
      nlinarith only [hM4_le, sq_nonneg v]
    have h4m : 0 ≤ 8 * M₄ ^ 2 * v ^ 2 := by positivity
    linarith only [hsum, h1, h2, h3, h4, h5, h8, h4m]
  have hrat_eq : a / Real.sqrt (aP * aM) - 1 =
      (a ^ 2 - aP * aM) / (Real.sqrt (aP * aM) * (a + Real.sqrt (aP * aM))) := by
    have hsq : Real.sqrt (aP * aM) ^ 2 = aP * aM := Real.sq_sqrt (by linarith)
    have hd : 0 < a + Real.sqrt (aP * aM) := by linarith
    field_simp [hsq_pos.ne', hd.ne']
    nlinarith only [hsq]
  rw [hrat_eq, abs_div, abs_sub_comm]
  have hden_ge : 1 / 2 ≤ |Real.sqrt (aP * aM) * (a + Real.sqrt (aP * aM))| := by
    rw [abs_of_pos (by positivity : 0 < Real.sqrt (aP * aM) * (a + Real.sqrt (aP * aM)))]
    nlinarith only [hsq_ge, ha_ge]
  rw [div_le_iff₀ (by linarith : 0 < |Real.sqrt (aP * aM) * (a + Real.sqrt (aP * aM))|)]
  have h1 : (20 * M₃ ^ 2 + 28 * M₃ * M₄ + 12 * M₄ ^ 2) * v ^ 2 ≤
      (64 * M₃ ^ 2 + 64 * M₃ * M₄ + 32 * M₄ ^ 2) * v ^ 2 * (1 / 2) := by
    have hpos : 0 ≤ (12 * M₃ ^ 2 + 4 * M₃ * M₄ + 4 * M₄ ^ 2) * v ^ 2 := by positivity
    linarith only [hpos]
  have h2 : (64 * M₃ ^ 2 + 64 * M₃ * M₄ + 32 * M₄ ^ 2) * v ^ 2 * (1 / 2) ≤
      (64 * M₃ ^ 2 + 64 * M₃ * M₄ + 32 * M₄ ^ 2) * v ^ 2 *
        |Real.sqrt (aP * aM) * (a + Real.sqrt (aP * aM))| :=
    mul_le_mul_of_nonneg_left hden_ge (by positivity)
  exact hdiff_le.trans (h1.trans h2)

/-- Symmetric fourth-order rate-function expansion and second-order variance prefactor bound
around `h₀`. -/
lemma cgf_sym_rate_and_var_approx {μ : Measure ℝ} (P : KmtTiltParams μ)
    {h₂ M₃ M₄ : ℝ} (hh₂_le : h₂ ≤ P.h₁) (hM₃_ge : 1 ≤ M₃)
    (hM₄_ge : 1 ≤ M₄)
    (hM₃ : ∀ h : ℝ, |h| ≤ h₂ → |iteratedDeriv 3 (cgf id μ) h| ≤ M₃)
    (hM₄ : ∀ h : ℝ, |h| ≤ h₂ → |iteratedDeriv 4 (cgf id μ) h| ≤ M₄)
    {h₀ hP hM u v : ℝ} (hh₀ : |h₀| ≤ h₂) (hhP : |hP| ≤ h₂) (hhM : |hM| ≤ h₂)
    (hu0 : deriv (cgf id μ) h₀ = u) (huP : deriv (cgf id μ) hP = u + v)
    (huM : deriv (cgf id μ) hM = u - v) (hv1 : |v| ≤ 1) :
    let Λ := cgf id μ
    let a := iteratedDeriv 2 Λ h₀
    let I (h : ℝ) := h * deriv Λ h - Λ h
    |I hP + I hM - 2 * I h₀ - v ^ 2 / a| ≤
      (80 * M₃ ^ 2 + 80 * M₃ * M₄ + 40 * M₄ ^ 2) * v ^ 4 ∧
    |a / Real.sqrt (iteratedDeriv 2 Λ hP * iteratedDeriv 2 Λ hM) - 1| ≤
      (64 * M₃ ^ 2 + 64 * M₃ * M₄ + 32 * M₄ ^ 2) * v ^ 2 := by
  intro Λ a I
  set b : ℝ := iteratedDeriv 3 Λ h₀
  set dP : ℝ := hP - h₀
  set dM : ℝ := hM - h₀
  have ha_ge : 1 / 2 ≤ a := P.var_ge_half h₀ (hh₀.trans hh₂_le)
  have ha_le : a ≤ 2 := P.var_le_two h₀ (hh₀.trans hh₂_le)
  have ha_pos : 0 < a := by linarith
  have hb_le : |b| ≤ M₃ := hM₃ h₀ hh₀
  have hM₃_pos : 0 < M₃ := by linarith
  have hM₄_pos : 0 < M₄ := by linarith
  have hd_bound : ∀ h : ℝ, |h| ≤ h₂ →
      |h - h₀| ≤ 2 * |deriv Λ h - deriv Λ h₀| := fun h hh ↦ by
    rcases lt_trichotomy h₀ h with hlt | rfl | hgt
    · have hdiff : ∀ x ∈ Icc h₀ h,
          HasDerivAt (deriv Λ) (iteratedDeriv 2 Λ x) x := fun x hx ↦ by
        have hxh₂ : |x| ≤ h₂ := abs_le.mpr
          ⟨(abs_le.mp hh₀).1.trans hx.1, hx.2.trans (abs_le.mp hh).2⟩
        have hda : DifferentiableAt ℝ (deriv Λ) x :=
          (analyticAt_cgf (P.mem_interior x (hxh₂.trans hh₂_le))).deriv.differentiableAt
        have heq : deriv (deriv Λ) x = iteratedDeriv 2 Λ x := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [← heq]; exact hda.hasDerivAt
      obtain ⟨c, hc, hmc⟩ := exists_deriv_eq_slope (deriv Λ) hlt
        (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hdiff t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
      have hc_mem : c ∈ Icc h₀ h := ⟨hc.1.le, hc.2.le⟩
      have hch₂ : |c| ≤ h₂ := abs_le.mpr
        ⟨(abs_le.mp hh₀).1.trans hc_mem.1, hc_mem.2.trans (abs_le.mp hh).2⟩
      rw [(hdiff c hc_mem).deriv, eq_div_iff (sub_pos.mpr hlt).ne'] at hmc
      have hv := P.var_ge_half c (hch₂.trans hh₂_le)
      have hpos : 0 < h - h₀ := sub_pos.mpr hlt
      have hpos2 : 0 ≤ deriv Λ h - deriv Λ h₀ := by nlinarith
      rw [abs_of_pos hpos, abs_of_nonneg hpos2]; nlinarith
    · simp
    · have hdiff : ∀ x ∈ Icc h h₀,
          HasDerivAt (deriv Λ) (iteratedDeriv 2 Λ x) x := fun x hx ↦ by
        have hxh₂ : |x| ≤ h₂ := abs_le.mpr
          ⟨(abs_le.mp hh).1.trans hx.1, hx.2.trans (abs_le.mp hh₀).2⟩
        have hda : DifferentiableAt ℝ (deriv Λ) x :=
          (analyticAt_cgf (P.mem_interior x (hxh₂.trans hh₂_le))).deriv.differentiableAt
        have heq : deriv (deriv Λ) x = iteratedDeriv 2 Λ x := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [← heq]; exact hda.hasDerivAt
      obtain ⟨c, hc, hmc⟩ := exists_deriv_eq_slope (deriv Λ) hgt
        (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hdiff t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
      have hc_mem : c ∈ Icc h h₀ := ⟨hc.1.le, hc.2.le⟩
      have hch₂ : |c| ≤ h₂ := abs_le.mpr
        ⟨(abs_le.mp hh).1.trans hc_mem.1, hc_mem.2.trans (abs_le.mp hh₀).2⟩
      rw [(hdiff c hc_mem).deriv, eq_div_iff (sub_pos.mpr hgt).ne'] at hmc
      have hv := P.var_ge_half c (hch₂.trans hh₂_le)
      have hpos : 0 < h₀ - h := sub_pos.mpr hgt
      have hneg : h - h₀ < 0 := sub_neg.mpr hgt
      have hneg2 : deriv Λ h - deriv Λ h₀ ≤ 0 := by nlinarith
      rw [abs_of_neg hneg, abs_of_nonpos hneg2]; nlinarith
  have hdP_le : |dP| ≤ 2 * |v| := by
    have h1 := hd_bound hP hhP
    rw [huP, hu0, add_sub_cancel_left] at h1; exact h1
  have hdM_le : |dM| ≤ 2 * |v| := by
    have h1 := hd_bound hM hhM
    rw [huM, hu0, sub_sub_cancel_left, abs_neg] at h1; exact h1
  have htp := cgf_taylor_around P hh₂_le hM₄ (δ := dP) hh₀ (by rwa [add_sub_cancel])
  have htm := cgf_taylor_around P hh₂_le hM₄ (δ := dM) hh₀ (by rwa [add_sub_cancel])
  dsimp only at htp htm
  rw [add_sub_cancel, hu0, huP] at htp
  rw [add_sub_cancel, hu0, huM] at htm
  set R2P : ℝ := iteratedDeriv 2 Λ hP - a - b * dP
  set R1P : ℝ := v - a * dP - (b / 2) * dP ^ 2
  set R0P : ℝ := Λ hP - Λ h₀ - u * dP - (a / 2) * dP ^ 2 - (b / 6) * dP ^ 3
  set R2M : ℝ := iteratedDeriv 2 Λ hM - a - b * dM
  set R1M : ℝ := -v - a * dM - (b / 2) * dM ^ 2
  set R0M : ℝ := Λ hM - Λ h₀ - u * dM - (a / 2) * dM ^ 2 - (b / 6) * dM ^ 3
  have hsqP : dP ^ 2 ≤ 4 * v ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg dP) hdP_le 2
    rw [sq_abs, mul_pow, sq_abs] at h1; linarith
  have hsqM : dM ^ 2 ≤ 4 * v ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg dM) hdM_le 2
    rw [sq_abs, mul_pow, sq_abs] at h1; linarith
  have hqP : dP ^ 4 ≤ 16 * v ^ 4 := by
    have h1 := pow_le_pow_left₀ (sq_nonneg dP) hsqP 2; linarith
  have hqM : dM ^ 4 ≤ 16 * v ^ 4 := by
    have h1 := pow_le_pow_left₀ (sq_nonneg dM) hsqM 2; linarith
  have hdm_prod : |dP * dM| ≤ 4 * v ^ 2 := by
    rw [abs_mul]
    have h1 := mul_le_mul hdP_le hdM_le (abs_nonneg dM) (by positivity)
    have h2 : 2 * |v| * (2 * |v|) = 4 * v ^ 2 := by
      have : |v| * |v| = v ^ 2 := by rw [← sq, sq_abs]
      linarith
    linarith
  have hR2P : |R2P| ≤ 2 * M₄ * v ^ 2 := by
    have h2 : |R2P| ≤ (M₄ / 2) * dP ^ 2 := htp.1
    nlinarith only [hsqP, h2, hM₄_pos]
  have hR2M : |R2M| ≤ 2 * M₄ * v ^ 2 := by
    have h2 : |R2M| ≤ (M₄ / 2) * dM ^ 2 := htm.1
    nlinarith only [hsqM, h2, hM₄_pos]
  have hR1P : |R1P| ≤ (4 / 3) * M₄ * |v| ^ 3 := by
    have h1 : |dP| ^ 3 ≤ 8 * |v| ^ 3 := by
      have := pow_le_pow_left₀ (abs_nonneg dP) hdP_le 3; linarith
    have h2 : |R1P| ≤ (M₄ / 6) * |dP| ^ 3 := by
      have := htp.2.1; convert this using 2; dsimp only [R1P]; ring
    nlinarith only [h1, h2, hM₄_pos]
  have hR1M : |R1M| ≤ (4 / 3) * M₄ * |v| ^ 3 := by
    have h1 : |dM| ^ 3 ≤ 8 * |v| ^ 3 := by
      have := pow_le_pow_left₀ (abs_nonneg dM) hdM_le 3; linarith
    have h2 : |R1M| ≤ (M₄ / 6) * |dM| ^ 3 := by
      have := htm.2.1; convert this using 2; dsimp only [R1M]; ring
    nlinarith only [h1, h2, hM₄_pos]
  have hR0P : |R0P| ≤ (2 / 3) * M₄ * v ^ 4 := by
    have h2 : |R0P| ≤ (M₄ / 24) * dP ^ 4 := htp.2.2
    nlinarith only [hqP, h2, hM₄_pos]
  have hR0M : |R0M| ≤ (2 / 3) * M₄ * v ^ 4 := by
    have h2 : |R0M| ≤ (M₄ / 24) * dM ^ 4 := htm.2.2
    nlinarith only [hqM, h2, hM₄_pos]
  have hsum_le : |dP + dM| ≤ (8 * M₃ + 6 * M₄) * v ^ 2 := by
    have hid : a * (dP + dM) = -((b / 2) * (dP ^ 2 + dM ^ 2) + (R1P + R1M)) := by
      dsimp only [R1P, R1M]; ring
    have hv3 : |v| ^ 3 ≤ v ^ 2 := by
      have : |v| ^ 3 = |v| * |v| ^ 2 := by ring
      rw [this, sq_abs]; nlinarith only [hv1, sq_nonneg v]
    have hmul : a * |dP + dM| ≤ (4 * M₃ + 3 * M₄) * v ^ 2 := by
      rw [← abs_of_pos ha_pos, ← abs_mul, hid, abs_neg]
      calc |(b / 2) * (dP ^ 2 + dM ^ 2) + (R1P + R1M)|
          ≤ |(b / 2) * (dP ^ 2 + dM ^ 2)| + |R1P + R1M| := abs_add_le _ _
        _ ≤ (|b| / 2) * (dP ^ 2 + dM ^ 2) + (|R1P| + |R1M|) := by
            rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg (add_nonneg (sq_nonneg dP) (sq_nonneg dM))]
            exact add_le_add le_rfl (abs_add_le _ _)
        _ ≤ (M₃ / 2) * (8 * v ^ 2) + (8 / 3) * M₄ * v ^ 2 := by
            nlinarith only [hb_le, hsqP, hsqM, hR1P, hR1M, hv3, hM₃_pos, hM₄_pos, sq_nonneg v]
        _ ≤ (4 * M₃ + 3 * M₄) * v ^ 2 := by nlinarith only [hM₄_pos, sq_nonneg v]
    nlinarith only [ha_ge, hmul, abs_nonneg (dP + dM)]
  constructor
  · have hkey : 2 * a * (I hP + I hM - 2 * I h₀ - v ^ 2 / a) =
        -(a * b / 3) * (dP + dM) * (dP ^ 2 - dP * dM + dM ^ 2) -
        (b ^ 2 / 4) * (dP ^ 4 + dM ^ 4) -
        b * (dP ^ 2 * R1P + dM ^ 2 * R1M) -
        (R1P ^ 2 + R1M ^ 2) - 2 * a * (R0P + R0M) := by
      have hv_eq : v = a * dP + (b / 2) * dP ^ 2 + R1P := by dsimp only [R1P]; ring
      have hnv_eq : -v = a * dM + (b / 2) * dM ^ 2 + R1M := by dsimp only [R1M]; ring
      have hLP : Λ hP = Λ h₀ + u * dP + (a / 2) * dP ^ 2 + (b / 6) * dP ^ 3 + R0P := by
        dsimp only [R0P]; ring
      have hLM : Λ hM = Λ h₀ + u * dM + (a / 2) * dM ^ 2 + (b / 6) * dM ^ 3 + R0M := by
        dsimp only [R0M]; ring
      have hhP_eq : hP = h₀ + dP := by dsimp only [dP]; ring
      have hhM_eq : hM = h₀ + dM := by dsimp only [dM]; ring
      have hI_eq : I hP + I hM - 2 * I h₀ = dP * v - dM * v - (Λ hP - Λ h₀ - u * dP) -
          (Λ hM - Λ h₀ - u * dM) := by
        dsimp only [I]; rw [hu0, huP, huM, hhP_eq, hhM_eq]; ring
      rw [hI_eq, hLP, hLM]
      have hdiv : 2 * a * (v ^ 2 / a) = v ^ 2 + (-v) ^ 2 := by
        field_simp [ha_pos.ne']; ring
      have hstep : 2 * a * (dP * v - dM * v -
          (Λ h₀ + u * dP + a / 2 * dP ^ 2 + b / 6 * dP ^ 3 + R0P - Λ h₀ - u * dP) -
          (Λ h₀ + u * dM + a / 2 * dM ^ 2 + b / 6 * dM ^ 3 + R0M - Λ h₀ - u * dM) -
          v ^ 2 / a) =
          2 * a * (dP * v + dM * (-v) - (a / 2 * dP ^ 2 + b / 6 * dP ^ 3 + R0P) -
            (a / 2 * dM ^ 2 + b / 6 * dM ^ 3 + R0M)) - (v ^ 2 + (-v) ^ 2) := by
        rw [← hdiv]; ring
      rw [hstep, hnv_eq, hv_eq]; ring
    exact cgf_sym_rate_alg ha_ge ha_le hb_le hM₃_ge hM₄_ge hv1 hsqP hsqM hdm_prod
      hR1P hR1M hR0P hR0M hsum_le hkey
  · exact cgf_sym_var_alg ha_ge ha_le (P.var_ge_half hP (hhP.trans hh₂_le))
      (P.var_ge_half hM (hhM.trans hh₂_le)) hb_le hM₃_ge hM₄_ge hv1 hdP_le hdM_le
      hdm_prod hR2P hR2M hsum_le (by dsimp only [R2P]; ring) (by dsimp only [R2M]; ring)

/-- Symmetric second-order upper bound for the cumulant generating function around `h₀`. -/
lemma cgf_sym_quad_upper {μ : Measure ℝ} (P : KmtTiltParams μ)
    {h₂ h₀ η : ℝ} (hh₂_le : h₂ ≤ P.h₁) (hη0 : 0 ≤ η)
    (hhP : |h₀ + η| ≤ h₂) (hhM : |h₀ - η| ≤ h₂) :
    cgf id μ (h₀ + η) + cgf id μ (h₀ - η) ≤ 2 * cgf id μ h₀ + 2 * η ^ 2 := by
  let Λ := cgf id μ
  have hseg : ∀ t ∈ Icc (0 : ℝ) η,
      |h₀ + t| ≤ h₂ ∧ |h₀ - t| ≤ h₂ := fun t ht ↦ by
    have hP := abs_le.mp hhP
    have hM := abs_le.mp hhM
    exact ⟨abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩,
      abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩⟩
  have hda : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) η,
      HasDerivAt (fun x ↦ iteratedDeriv k Λ (h₀ + x))
        (iteratedDeriv (k + 1) Λ (h₀ + t)) t ∧
      HasDerivAt (fun x ↦ iteratedDeriv k Λ (h₀ - x))
        (-iteratedDeriv (k + 1) Λ (h₀ - t)) t :=
    fun k t ht ↦ by
      have hp : AnalyticAt ℝ (iteratedDeriv k Λ) (h₀ + t) :=
        analyticAt_iteratedDeriv
          (analyticAt_cgf (P.mem_interior (h₀ + t) ((hseg t ht).1.trans hh₂_le))) k
      have hm : AnalyticAt ℝ (iteratedDeriv k Λ) (h₀ - t) :=
        analyticAt_iteratedDeriv
          (analyticAt_cgf (P.mem_interior (h₀ - t) ((hseg t ht).2.trans hh₂_le))) k
      constructor
      · have h1 : HasDerivAt (iteratedDeriv k Λ)
            (iteratedDeriv (k + 1) Λ (h₀ + t)) (h₀ + t) := by
          rw [iteratedDeriv_succ]; exact hp.differentiableAt.hasDerivAt
        have hcomp := h1.comp t ((hasDerivAt_id t).const_add h₀)
        rw [mul_one] at hcomp; exact hcomp
      · have h1 : HasDerivAt (iteratedDeriv k Λ)
            (iteratedDeriv (k + 1) Λ (h₀ - t)) (h₀ - t) := by
          rw [iteratedDeriv_succ]; exact hm.differentiableAt.hasDerivAt
        have hcomp := h1.comp t ((hasDerivAt_const t h₀).fun_sub (hasDerivAt_id t))
        rw [zero_sub, mul_neg_one] at hcomp; exact hcomp
  have h1 : ∀ t ∈ Icc (0 : ℝ) η,
      deriv Λ (h₀ + t) - deriv Λ (h₀ - t) ≤ 4 * t := fun t ht ↦ by
    have hsub : Icc (0 : ℝ) t ⊆ Icc 0 η := fun x hx ↦ ⟨hx.1, hx.2.trans ht.2⟩
    have hd : ∀ x ∈ Icc (0 : ℝ) t,
        HasDerivAt (fun y ↦ deriv Λ (h₀ + y) - deriv Λ (h₀ - y))
          (iteratedDeriv 2 Λ (h₀ + x) + iteratedDeriv 2 Λ (h₀ - x)) x := fun x hx ↦ by
      have hp : HasDerivAt (fun y ↦ deriv Λ (h₀ + y)) (iteratedDeriv 2 Λ (h₀ + x)) x := by
        simpa [iteratedDeriv_one] using (hda 1 x (hsub hx)).1
      have hm : HasDerivAt (fun y ↦ deriv Λ (h₀ - y)) (-iteratedDeriv 2 Λ (h₀ - x)) x := by
        simpa [iteratedDeriv_one] using (hda 1 x (hsub hx)).2
      simpa [sub_neg_eq_add] using hp.fun_sub hm
    have hres := nonneg_pow_le_of_deriv (g := fun y ↦ deriv Λ (h₀ + y) - deriv Λ (h₀ - y))
      (C := 4) ht.1 0 (by simp)
      (fun x hx ↦ (hd x hx).differentiableAt)
      (fun x hx ↦ by
        rw [(hd x hx).deriv, pow_zero, mul_one]
        have vp := P.var_le_two (h₀ + x) ((hseg x (hsub hx)).1.trans hh₂_le)
        have vm := P.var_le_two (h₀ - x) ((hseg x (hsub hx)).2.trans hh₂_le)
        dsimp only [Λ]; linarith)
    simpa using hres
  have hd0 : ∀ x ∈ Icc (0 : ℝ) η,
      HasDerivAt (fun y ↦ Λ (h₀ + y) + Λ (h₀ - y) - 2 * Λ h₀)
        (deriv Λ (h₀ + x) - deriv Λ (h₀ - x)) x := fun x hx ↦ by
    have hp : HasDerivAt (fun y ↦ Λ (h₀ + y)) (deriv Λ (h₀ + x)) x := by
      simpa [iteratedDeriv_zero, iteratedDeriv_one] using (hda 0 x hx).1
    have hm : HasDerivAt (fun y ↦ Λ (h₀ - y)) (-deriv Λ (h₀ - x)) x := by
      simpa [iteratedDeriv_zero, iteratedDeriv_one] using (hda 0 x hx).2
    simpa [sub_eq_add_neg] using (hp.fun_add hm).sub_const (2 * Λ h₀)
  have hres := nonneg_pow_le_of_deriv (g := fun y ↦ Λ (h₀ + y) + Λ (h₀ - y) - 2 * Λ h₀)
    (C := 4) hη0 1 (by ring_nf)
    (fun x hx ↦ (hd0 x hx).differentiableAt)
    (fun x hx ↦ by rw [(hd0 x hx).deriv, pow_one]; exact h1 x hx)
  norm_num at hres
  linarith

end CumulantSymTaylor

end ProbabilityTheory
