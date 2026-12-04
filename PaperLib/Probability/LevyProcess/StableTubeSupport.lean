module

public import PaperLib.Probability.LevyProcess.AlphaStableProcess

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Open-Tube Support and Target-Hitting Positivity for Strictly `α`-Stable Lévy Processes

This module establishes the small-jump Doob envelope, the large-jump Poisson sawtooth
approximation, and positive open-tube target-hitting probabilities for the canonical strictly
`α`-stable spectrally one-sided Lévy processes (`1 < α < 2`, `c₀ > 0`) constructed in
`PaperLib.Probability.LevyProcess.AlphaStableProcess`. It also provides shared Poisson random
measure and càdlàg tube-measurability infrastructure reused by
`PaperLib.Probability.LevyProcess.StableExitRate`.

## Main declarations

- `isPRM_strictlyAlphaStableLaw`, `integral_id_strictlyAlphaStableLevyMeasure_Ioi`,
  `doob_prmCompBand_sub_Ioc`, `forall_Icc_le_iff_rat_and_right`
- `measurableSet_strictlyAlphaStablePosProcess_tube`,
  `measurableSet_strictlyAlphaStablePosProcess_strip`
- `strictlyAlphaStablePosProcess_tube_target_pos`,
  `strictlyAlphaStablePosProcess_openTube_target_pos`,
  `strictlyAlphaStablePosProcess_openTube_target_pos_unit`,
  `strictlyAlphaStableNegProcess_openTube_target_pos`,
  `strictlyAlphaStableNegProcess_openTube_target_pos_unit`,
  `strictlyAlphaStablePosProcess_strip_pos`
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open TauCeti.Probability (stableLevyMeasure stableLevyDensity IsPoissonRandomMeasure)
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

section MeasurabilityAndPRM

/-- The canonical law `strictlyAlphaStableLaw α c₀` is a Poisson random measure with intensity
`strictlyAlphaStableIntensity α c₀`. -/
theorem isPRM_strictlyAlphaStableLaw (α c₀ : ℝ) :
    IsPoissonRandomMeasure (strictlyAlphaStableLaw α c₀) id
      (strictlyAlphaStableIntensity α c₀) := by
  rw [strictlyAlphaStableLaw_def]
  exact TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun _ ↦ Measure.laplaceFunctional_poissonLaw _

private lemma measurable_restrict_set {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) : Measurable (fun ω : Measure X ↦ ω.restrict s) :=
  Measure.measurable_measure.mpr fun A hA ↦ by
    simpa only [Measure.restrict_apply hA, comp_apply] using Measure.measurable_coe (hA.inter hs)

/-- Doob's maximal tail bound on any subinterval `(a, 2^{-k}]` (`a > 0`) at threshold
`(2^{-k})^{(2 - α) / 4}`. -/
theorem doob_prmCompBand_sub_Ioc {α c₀ a : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (ha : 0 < a) (k : ℕ) (T : ℝ≥0) :
    strictlyAlphaStableLaw α c₀ {μ | ∃ u : ℝ≥0, u ≤ T ∧
        ((2 : ℝ)⁻¹ ^ k) ^ ((2 - α) / 4) <
          |prmCompBand (strictlyAlphaStableLevyMeasure α c₀) (Ioc a ((2 : ℝ)⁻¹ ^ k)) (u : ℝ) μ|} ≤
      ENNReal.ofReal ((T : ℝ) * (c₀ * (2 * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) /
        Real.pi) / (2 - α))) * ((2 : ℝ)⁻¹ ^ ((2 - α) / 2)) ^ k) := by
  let ν := strictlyAlphaStableLevyMeasure α c₀
  have hsub : Ioc a ((2 : ℝ)⁻¹ ^ k) ⊆ Ioc 0 ((2 : ℝ)⁻¹ ^ k) := fun _ hx ↦ ⟨ha.trans hx.1, hx.2⟩
  refine (doob_prmCompBand (ν := ν) (B := Ioc a ((2 : ℝ)⁻¹ ^ k)) measurableSet_Ioc
    (fun _ hx ↦ ha.trans hx.1) (strictlyAlphaStableLevyMeasure_Ioc_lt_top hα1 hα2 ha)
    ((integrableOn_id_strictlyAlphaStableLevyMeasure_Ioi hα1 hα2 ha).mono_set fun _ hx ↦ hx.1)
    ((integrableOn_sq_strictlyAlphaStableLevyMeasure_Ioc hα2).mono_set hsub) T
    (Real.rpow_pos_of_pos (by positivity) _)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hsq : ∫ x in Ioc a ((2 : ℝ)⁻¹ ^ k), x ^ 2 ∂ν ≤
      c₀ * (2 * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi) / (2 - α)) *
        ((2 : ℝ)⁻¹ ^ k) ^ (2 - α) := by
    refine (setIntegral_mono_set
      (integrableOn_sq_strictlyAlphaStableLevyMeasure_Ioc (r := (2 : ℝ)⁻¹ ^ k) hα2)
      (ae_of_all _ fun x ↦ sq_nonneg x) (Eventually.of_forall hsub)).trans_eq ?_
    rw [integral_sq_strictlyAlphaStableLevyMeasure_Ioc hα1 hα2 hc₀.le (by positivity)]; ring
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (NNReal.coe_nonneg T))
    (sq_nonneg _)).trans_eq ?_
  have hden : (((2 : ℝ)⁻¹ ^ k) ^ ((2 - α) / 4)) ^ 2 = ((2 : ℝ)⁻¹ ^ k) ^ ((2 - α) / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]; congr 1; ring
  have hpow : ((2 : ℝ)⁻¹ ^ k) ^ (2 - α) / ((2 : ℝ)⁻¹ ^ k) ^ ((2 - α) / 2) =
      ((2 : ℝ)⁻¹ ^ ((2 - α) / 2)) ^ k := by
    rw [← Real.rpow_sub (by positivity), show (2 - α) - (2 - α) / 2 = (2 - α) / 2 by ring,
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), mul_comm]
  rw [hden, mul_div_assoc, mul_div_assoc, hpow]; ring

/-- On a càdlàg path `x` and continuous boundary curves `f, g` on `[0, T]`, staying inside
`[f s, g s]` for all `s ∈ [0, T]` is equivalent to checking all rationals in `[0, T]` and `T`. -/
theorem forall_Icc_le_iff_rat_and_right {x : ℝ → ℝ}
    (hx : IsCadlag (fun t : ℝ≥0 ↦ x (t : ℝ))) {f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    (∀ s ∈ Icc (0 : ℝ) T, f s ≤ x s ∧ x s ≤ g s) ↔
      (∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) T → f q ≤ x q ∧ x q ≤ g q) ∧
        (f T ≤ x T ∧ x T ≤ g T) := by
  refine ⟨fun h ↦ ⟨fun q hq ↦ h q hq, h T ⟨hT, le_rfl⟩⟩, fun ⟨hrat, hright⟩ s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · exact hright
  · have hcont_x : Tendsto x (𝓝[>] s) (𝓝 (x s)) := by
      have hmax : Tendsto (fun u : ℝ ↦ max u 0) (𝓝[>] s) (𝓝 s) := by
        simpa [max_eq_left hs.1] using
          ((continuous_id.max (continuous_const (y := (0 : ℝ)))).tendsto s).mono_left
            (nhdsWithin_le_nhds (s := Ioi s))
      have hmap : Tendsto (fun u : ℝ ↦ (⟨max u 0, le_max_right _ _⟩ : ℝ≥0))
          (𝓝[>] s) (𝓝[>] (⟨s, hs.1⟩ : ℝ≥0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (NNReal.tendsto_coe.mp hmax)
          (eventually_nhdsWithin_of_forall fun u (hu : s < u) ↦
            NNReal.coe_lt_coe.mp (hu.trans_le (le_max_left _ _)))
      refine ((hx.isRightContinuous ⟨s, hs.1⟩).tendsto.comp hmap).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : s < u)
      change x (max u 0) = x u; rw [max_eq_left (hs.1.trans hu.le)]
    have hnhds : ∀ᶠ u in 𝓝[>] s, u ∈ Icc (0 : ℝ) T :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hlt) fun u hu ↦ ⟨hs.1.trans hu.1.le, hu.2.le⟩
    have hle_of_rat : ∀ ε > 0, f s - ε ≤ x s ∧ x s ≤ g s + ε := fun ε hε ↦ by
      have hev := (hcont_x.eventually (Metric.ball_mem_nhds (x s) (half_pos hε))).and
        ((((hf s hs).tendsto.mono_left (nhdsWithin_le_iff.mpr hnhds) |>.eventually
            (Metric.ball_mem_nhds (f s) (half_pos hε))).and
          ((hg s hs).tendsto.mono_left (nhdsWithin_le_iff.mpr hnhds) |>.eventually
            (Metric.ball_mem_nhds (g s) (half_pos hε)))).and (Ioo_mem_nhdsGT hlt))
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
      obtain ⟨q, hsq, hqlt⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right s hδ) hlt)
      obtain ⟨hxq, ⟨hfq, hgq⟩, -⟩ := hball (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsq)]; linarith [hqlt.trans_le (min_le_left _ _)])
        hsq
      rw [Real.dist_eq] at hxq hfq hgq
      have hqr := hrat q ⟨hs.1.trans hsq.le, (hqlt.trans_le (min_le_right _ _)).le⟩
      constructor <;> linarith [abs_lt.mp hxq, abs_lt.mp hfq, abs_lt.mp hgq]
    exact ⟨le_of_forall_pos_le_add fun ε hε ↦ by linarith [(hle_of_rat ε hε).1],
      le_of_forall_pos_le_add fun ε hε ↦ (hle_of_rat ε hε).2⟩

/-- Measurability of the closed tube event `{∀ s ∈ [0, T], f s ≤ Y s ≤ g s}` for continuous
boundary curves `f, g` on `[0, T]`. -/
theorem measurableSet_strictlyAlphaStablePosProcess_tube (α c₀ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    MeasurableSet {ω | ∀ s ∈ Icc (0 : ℝ) T,
      f s ≤ strictlyAlphaStablePosProcess α c₀ s ω ∧
        strictlyAlphaStablePosProcess α c₀ s ω ≤ g s} := by
  have heq : {ω | ∀ s ∈ Icc (0 : ℝ) T, f s ≤ strictlyAlphaStablePosProcess α c₀ s ω ∧
        strictlyAlphaStablePosProcess α c₀ s ω ≤ g s} =
      {ω | ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) T → f q ≤ strictlyAlphaStablePosProcess α c₀ q ω ∧
        strictlyAlphaStablePosProcess α c₀ q ω ≤ g q} ∩
      {ω | f T ≤ strictlyAlphaStablePosProcess α c₀ T ω ∧
        strictlyAlphaStablePosProcess α c₀ T ω ≤ g T} := by
    ext ω
    exact forall_Icc_le_iff_rat_and_right (x := fun t ↦ strictlyAlphaStablePosProcess α c₀ t ω)
      (isSpectrallyPositivePath_strictlyAlphaStablePosProcess α c₀ ω).1 hT hf hg
  rw [heq]; refine MeasurableSet.inter ?_
    ((measurableSet_le measurable_const (measurable_strictlyAlphaStablePosProcess α c₀ T)).inter
      (measurableSet_le (measurable_strictlyAlphaStablePosProcess α c₀ T) measurable_const))
  simp only [ofPred_forall]
  exact .iInter fun q ↦ .iInter fun _ ↦
    (measurableSet_le measurable_const (measurable_strictlyAlphaStablePosProcess α c₀ q)).inter
      (measurableSet_le (measurable_strictlyAlphaStablePosProcess α c₀ q) measurable_const)

/-- Measurability of the closed shifted strip event `{∀ s ∈ [0, t], |x + Y s| ≤ r}`. -/
theorem measurableSet_strictlyAlphaStablePosProcess_strip (α c₀ x r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet {ω | ∀ s ∈ Icc (0 : ℝ) t,
      |x + strictlyAlphaStablePosProcess α c₀ s ω| ≤ r} := by
  have heq : {ω | ∀ s ∈ Icc (0 : ℝ) t, |x + strictlyAlphaStablePosProcess α c₀ s ω| ≤ r} =
      {ω | ∀ s ∈ Icc (0 : ℝ) t, (-r - x) ≤ strictlyAlphaStablePosProcess α c₀ s ω ∧
        strictlyAlphaStablePosProcess α c₀ s ω ≤ (r - x)} := by
    ext ω; simp only [mem_ofPred_eq, abs_le]
    exact forall₂_congr fun _ _ ↦ ⟨fun h ↦ ⟨by linarith, by linarith⟩,
      fun h ↦ ⟨by linarith, by linarith⟩⟩
  rw [heq]
  exact measurableSet_strictlyAlphaStablePosProcess_tube α c₀ ht continuousOn_const
    continuousOn_const

/-- Exact first-moment integral of `strictlyAlphaStableLevyMeasure α c₀` on `(ε, ∞)` (`ε > 0`). -/
theorem integral_id_strictlyAlphaStableLevyMeasure_Ioi {α c₀ ε : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 ≤ c₀) (hε : 0 < ε) :
    ∫ x in Ioi ε, x ∂strictlyAlphaStableLevyMeasure α c₀ =
      c₀ * (2 * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi)) *
        (ε ^ (1 - α) / (α - 1)) := by
  rw [strictlyAlphaStableLevyMeasure_def, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal hc₀, smul_eq_mul, TauCeti.Probability.stableLevyMeasure_def,
    restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_stableLevyDensity_apply α 1).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : ∫ x in Ioi ε, (ENNReal.ofReal (stableLevyDensity α 1 x)).toReal • x =
      ∫ x in Ioi ε, (2 * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi)) *
        x ^ (-α) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : ε < x) ↦ ?_
    have hxpos : 0 < x := hε.trans hx
    rw [ENNReal.toReal_ofReal (TauCeti.Probability.stableLevyDensity_nonneg α 1 x), smul_eq_mul,
      TauCeti.Probability.stableLevyDensity_of_ne_zero ⟨by linarith, hα2⟩ (by norm_num) hxpos.ne',
      ite_eq_left hxpos, abs_of_pos hxpos, show x ^ (-(α + 1)) = x ^ (-α) * x⁻¹ by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hxpos]; congr 1; ring]
    field_simp [hxpos.ne']; ring
  rw [hcongr, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -α < -1) hε,
    show -α + 1 = 1 - α by ring, show -ε ^ (1 - α) / (1 - α) = ε ^ (1 - α) / (α - 1) by
      rw [show 1 - α = -(α - 1) by ring, div_neg, neg_div, neg_neg]]; ring

private theorem strictlyAlphaStableLevyMeasure_Ioc_pos {α c₀ a b : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (ha : 0 < a) (hab : a < b) :
    0 < strictlyAlphaStableLevyMeasure α c₀ (Ioc a b) := by
  have hadd : strictlyAlphaStableLevyMeasure α c₀ (Ioi a) =
      strictlyAlphaStableLevyMeasure α c₀ (Ioc a b) +
        strictlyAlphaStableLevyMeasure α c₀ (Ioi b) := by
    rw [← measure_union (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc a b) (h2 : _ ∈ Ioi b) ↦
      not_lt_of_ge h1.2 h2) measurableSet_Ioi, Ioc_union_Ioi_eq_Ioi hab.le]
  have hlt : strictlyAlphaStableLevyMeasure α c₀ (Ioi b) <
      strictlyAlphaStableLevyMeasure α c₀ (Ioi a) := by
    simp only [strictlyAlphaStableLevyMeasure_def, smul_apply, smul_eq_mul]
    rw [TauCeti.Probability.stableLevyMeasure_Ioi (β := 1) ⟨by linarith, hα2⟩ (by norm_num) ha,
      TauCeti.Probability.stableLevyMeasure_Ioi (β := 1) ⟨by linarith, hα2⟩ (by norm_num)
        (ha.trans hab), ← ENNReal.ofReal_mul hc₀.le, ← ENNReal.ofReal_mul hc₀.le]
    have := TauCeti.Probability.stableLevyDensity_coefficient_pos ⟨by linarith, hα2⟩
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_left (by positivity) (by positivity)
        (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha.le hab (by linarith)) (by linarith))) hc₀)
  by_contra h0
  rw [nonpos_iff_eq_zero.mp (not_lt.mp h0), zero_add] at hadd; exact hlt.ne hadd.symm

end MeasurabilityAndPRM

section SawtoothLocalization

private theorem strictlyAlphaStablePosProcess_eq_smallJump_add_large {α c₀ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀)
    {ω : Measure (ℝ × ℝ)} (hω : ω ∈ alphaStableGoodSet α c₀) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    strictlyAlphaStablePosProcess α c₀ t ω =
      strictlyAlphaStableSmallJump α c₀ m t ω +
        prmCompBand (strictlyAlphaStableLevyMeasure α c₀) (Ioi ((2 : ℝ)⁻¹ ^ m)) t ω := by
  let ν := strictlyAlphaStableLevyMeasure α c₀
  rw [strictlyAlphaStablePosProcess_def, ite_eq_left ⟨hα1, hα2, hc₀, ht⟩, indicator_of_mem hω,
    prmCompBand_Ioi_pow_eq_sum hα1 hα2 hω ht m, strictlyAlphaStableSmallJump_def,
    strictlyAlphaStableSmallJump_def]
  simp only [zero_add]
  have hs := (summable_prmCompBand_of_good hα2 hω ht).sum_add_tsum_nat_add m
  have hcomm : (∑' k, prmCompBand ν (alphaStableDyadicBand (m + k)) t ω) =
      ∑' k, prmCompBand ν (alphaStableDyadicBand (k + m)) t ω :=
    tsum_congr fun k ↦ by rw [add_comm]
  linarith

private theorem exists_lipschitz_guiding_curve {T u v : ℝ} (hT : 0 < T)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hfg : ∀ s ∈ Icc (0 : ℝ) T, f s < g s) (hf0 : f 0 < 0) (hg0 : 0 < g 0)
    (hfu : f T < u) (huv : u < v) (hvg : v < g T) :
    ∃ (η K : ℝ) (γ : ℝ → ℝ), 0 < η ∧ 0 ≤ K ∧ ContinuousOn γ (Icc 0 T) ∧
      γ 0 = 0 ∧ γ T = (u + v) / 2 ∧
      (∀ s ∈ Icc (0 : ℝ) T, f s + 3 * η ≤ γ s ∧ γ s ≤ g s - 3 * η) ∧
      u + 3 * η ≤ γ T ∧ γ T ≤ v - 3 * η ∧
      ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, |γ t - γ s| ≤ K * |t - s| := by
  let w : ℝ := (u + v) / 2
  let θ₀ : ℝ := -f 0 / (g 0 - f 0)
  let θ₁ : ℝ := (w - f T) / (g T - f T)
  have hθ₀ : 0 < θ₀ ∧ θ₀ < 1 :=
    ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hθ₁ : 0 < θ₁ ∧ θ₁ < 1 :=
    ⟨div_pos (by dsimp [w]; linarith) (by linarith),
      (div_lt_one (by linarith)).mpr (by dsimp [w]; linarith)⟩
  let θ (s : ℝ) : ℝ := (1 - s / T) * θ₀ + (s / T) * θ₁
  let γ₀ (s : ℝ) : ℝ := (1 - θ s) * f s + θ s * g s
  have hθ_cont : Continuous θ := by dsimp [θ]; fun_prop
  have hγ₀_cont : ContinuousOn γ₀ (Icc 0 T) :=
    ((continuous_const.sub hθ_cont).continuousOn.mul hf).add (hθ_cont.continuousOn.mul hg)
  have hγ₀0 : γ₀ 0 = 0 := by
    have : g 0 - f 0 ≠ 0 := by linarith
    dsimp [γ₀, θ, θ₀]; field_simp [this]; ring
  have hγ₀T : γ₀ T = w := by
    have : g T - f T ≠ 0 := by linarith
    dsimp [γ₀, θ, θ₁]; field_simp [hT.ne', this]; ring
  have hγ₀_in : ∀ s ∈ Icc (0 : ℝ) T, f s < γ₀ s ∧ γ₀ s < g s := fun s hs ↦ by
    have ht0 : 0 ≤ s / T := div_nonneg hs.1 hT.le
    have ht1 : s / T ≤ 1 := (div_le_one hT).mpr hs.2
    have hθ_pos : 0 < θ s := lt_of_lt_of_le (lt_min hθ₀.1 hθ₁.1) (by
      dsimp [θ]; nlinarith [min_le_left θ₀ θ₁, min_le_right θ₀ θ₁])
    have hθ_lt : θ s < 1 := lt_of_le_of_lt (by
      dsimp [θ]; nlinarith [le_max_left θ₀ θ₁, le_max_right θ₀ θ₁]) (max_lt hθ₀.2 hθ₁.2)
    have hgap : 0 < g s - f s := sub_pos.mpr (hfg s hs)
    exact ⟨by dsimp [γ₀]; nlinarith, by dsimp [γ₀]; nlinarith⟩
  obtain ⟨s_min, hs_min, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le)
    ((continuous_fst.min continuous_snd).comp_continuousOn
      ((hγ₀_cont.sub hf).prodMk (hg.sub hγ₀_cont)))
  have hm_pos : 0 < min (γ₀ s_min - f s_min) (g s_min - γ₀ s_min) :=
    lt_min (sub_pos.mpr (hγ₀_in s_min hs_min).1) (sub_pos.mpr (hγ₀_in s_min hs_min).2)
  let η : ℝ := min (min (min (γ₀ s_min - f s_min) (g s_min - γ₀ s_min)) (w - u)) (v - w) / 5
  have hη : 0 < η := div_pos (lt_min (lt_min hm_pos (by dsimp [w]; linarith))
    (by dsimp [w]; linarith)) (by norm_num)
  have h5η : 5 * η = min (min (min (γ₀ s_min - f s_min) (g s_min - γ₀ s_min)) (w - u)) (v - w) := by
    dsimp [η]; ring
  have hγ₀_pad : ∀ s ∈ Icc (0 : ℝ) T, f s + 4 * η ≤ γ₀ s ∧ γ₀ s ≤ g s - 4 * η := fun s hs ↦ by
    have h5 : 5 * η ≤ min (γ₀ s - f s) (g s - γ₀ s) :=
      h5η.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (hmin hs))
    exact ⟨by linarith [h5.trans (min_le_left _ _)], by linarith [h5.trans (min_le_right _ _)]⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 T γ₀ hγ₀_cont (η / 4) (by positivity)
  let c : ℝ := (w - (p.eval T - p.eval 0)) / T
  let γ (s : ℝ) : ℝ := p.eval s - p.eval 0 + c * s
  have hγ_deriv (s : ℝ) : HasDerivAt γ (p.derivative.eval s + c) s :=
    ((p.hasDerivAt s).sub_const (p.eval 0)).add
      (by simpa only [mul_one] using (hasDerivAt_id' s).const_mul c)
  obtain ⟨s_max, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
    (continuous_abs.comp (p.derivative.continuous.add (continuous_const (y := c)))).continuousOn
  let K : ℝ := |p.derivative.eval s_max + c|
  have h0_err : |p.eval 0| < η / 4 := by simpa [hγ₀0] using hp 0 ⟨le_rfl, hT.le⟩
  have hT_err : |p.eval T - w| < η / 4 := by simpa [hγ₀T] using hp T ⟨hT.le, le_rfl⟩
  have hγ_near : ∀ s ∈ Icc (0 : ℝ) T, |γ s - γ₀ s| ≤ η := fun s hs ↦ by
    have hs_err := hp s hs
    have hst : 0 ≤ s / T ∧ s / T ≤ 1 := ⟨div_nonneg hs.1 hT.le, (div_le_one hT).mpr hs.2⟩
    have hrew : γ s - γ₀ s = (p.eval s - γ₀ s) - p.eval 0 +
        (s / T) * (w - p.eval T + p.eval 0) := by dsimp [γ, c]; field_simp [hT.ne']; ring
    rw [hrew]
    calc |(p.eval s - γ₀ s) - p.eval 0 + (s / T) * (w - p.eval T + p.eval 0)|
        ≤ |(p.eval s - γ₀ s) - p.eval 0| + |(s / T) * (w - p.eval T + p.eval 0)| := abs_add_le _ _
      _ ≤ (|p.eval s - γ₀ s| + |p.eval 0|) + (s / T) * (|w - p.eval T| + |p.eval 0|) := by
          rw [abs_mul, abs_of_nonneg hst.1]
          exact add_le_add (abs_sub _ _) (mul_le_mul_of_nonneg_left (abs_add_le _ _) hst.1)
      _ ≤ η / 4 + η / 4 + 1 * (η / 4 + η / 4) := by
          rw [abs_sub_comm w (p.eval T)]
          have := mul_le_mul hst.2 (by linarith : |p.eval T - w| + |p.eval 0| ≤ η / 4 + η / 4)
            (by positivity) zero_le_one
          linarith
      _ = η := by ring
  have hγT : γ T = w := by dsimp [γ, c]; field_simp [hT.ne']; ring
  refine ⟨η, K, γ, hη, abs_nonneg _, ((p.continuous.sub continuous_const).add
    (continuous_const.mul continuous_id)).continuousOn, by simp [γ], hγT,
    fun s hs ↦ ⟨by linarith [(hγ₀_pad s hs).1, (abs_le.mp (hγ_near s hs)).1],
      by linarith [(hγ₀_pad s hs).2, (abs_le.mp (hγ_near s hs)).2]⟩,
    by rw [hγT]; linarith [h5η.trans_le ((min_le_left _ _).trans (min_le_right _ _))],
    by rw [hγT]; linarith [h5η.trans_le (min_le_right _ _)],
    fun s hs t ht ↦ by
      simpa [Real.norm_eq_abs] using
        (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x _ ↦ (hγ_deriv x).hasDerivWithinAt) (fun x hx ↦ hmax hx) hs ht⟩

private theorem smallJump_tail_event_prob_ge_half {α c₀ T η : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (hT : 0 < T) (hη : 0 < η) (m₀ : ℕ) :
    ∃ (m : ℕ) (S : Set (Measure (ℝ × ℝ))), m₀ ≤ m ∧ MeasurableSet S ∧
      (1 / 2 : ℝ≥0∞) ≤ strictlyAlphaStableLaw α c₀
        ((fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (Ioi 0 ×ˢ Ioc 0 ((2 : ℝ)⁻¹ ^ m))) ⁻¹' S) ∧
      ∀ ω ∈ alphaStableGoodSet α c₀,
        ω.restrict (Ioi 0 ×ˢ Ioc 0 ((2 : ℝ)⁻¹ ^ m)) ∈ S →
        ∀ t ∈ Icc (0 : ℝ) T, |strictlyAlphaStableSmallJump α c₀ m t ω| ≤ η := by
  let P := strictlyAlphaStableLaw α c₀
  let ν := strictlyAlphaStableLevyMeasure α c₀
  let N : ℕ := ⌈T⌉₊
  have hTN : T ≤ N := Nat.le_ceil T
  let thr (k : ℕ) : ℝ := ((2 : ℝ)⁻¹ ^ k) ^ ((2 - α) / 4)
  have hthr_summ : Summable thr := by
    rw [show thr = fun k : ℕ ↦ ((2 : ℝ)⁻¹ ^ ((2 - α) / 4)) ^ k from funext fun k ↦ by
      dsimp [thr]; rw [← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]]
    exact summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one (by positivity) (by norm_num) (by linarith))
  have htail_tend {f : ℕ → ℝ} (hf : Summable f) :
      Tendsto (fun m : ℕ ↦ ∑' k, f (m + k)) atTop (𝓝 0) := by
    have heq (m : ℕ) : (∑' k, f (m + k)) = (∑' k, f k) - ∑ k ∈ Finset.range m, f k := by
      have hs := hf.sum_add_tsum_nat_add m
      have hc : (∑' k, f (m + k)) = ∑' k, f (k + m) := tsum_congr fun k ↦ by rw [add_comm]
      linarith
    simpa [heq, sub_self] using (tendsto_const_nhds (x := ∑' k, f k)).sub hf.hasSum.tendsto_sum_nat
  let C : ℝ := (N : ℝ) * (c₀ * (2 * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) /
    Real.pi) / (2 - α)))
  have hCnn : 0 ≤ C := by
    have := TauCeti.Probability.stableLevyDensity_coefficient_pos ⟨by linarith, hα2⟩
    dsimp [C]; positivity
  let bnd (k : ℕ) : ℝ := C * ((2 : ℝ)⁻¹ ^ ((2 - α) / 2)) ^ k
  have hbnd_summ : Summable bnd :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one (by positivity) (by norm_num) (by linarith))).mul_left C
  obtain ⟨m, hm₀, hm1, hm2⟩ := ((eventually_ge_atTop m₀).and
    (((htail_tend hthr_summ).eventually (Iic_mem_nhds hη)).and
      ((htail_tend hbnd_summ).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))).exists
  let S : Set (Measure (ℝ × ℝ)) := {μ | ∀ k : ℕ, ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) N →
    |prmCompBand ν (alphaStableDyadicBand (m + k)) q μ| ≤ thr (m + k)}
  have hSm : MeasurableSet S := by
    simp only [S, ofPred_forall]
    exact .iInter fun k ↦ .iInter fun q ↦ .iInter fun _ ↦ measurableSet_le
      (continuous_abs.measurable.comp (measurable_prmCompBand measurableSet_Ioc q)) measurable_const
  have hres_eq (k : ℕ) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
      prmCompBand ν (alphaStableDyadicBand (m + k)) t
        (ω.restrict (Ioi 0 ×ˢ Ioc 0 ((2 : ℝ)⁻¹ ^ m))) =
      prmCompBand ν (alphaStableDyadicBand (m + k)) t ω := by
    by_cases ht : 0 ≤ t
    · rw [prmCompBand_def, prmCompBand_def, ite_eq_left ht, ite_eq_left ht]; congr 3
      rw [alphaStableDyadicBand_def,
        Measure.restrict_restrict (measurableSet_Ioc.prod measurableSet_Ioc), Set.prod_inter_prod,
        inter_eq_left.mpr Ioc_subset_Ioi_self,
        inter_eq_left.mpr (Ioc_subset_Ioc (by positivity)
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_right m k)))]
    · simp [prmCompBand_def, ht]
  have hprob : (1 / 2 : ℝ≥0∞) ≤
      P ((fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (Ioi 0 ×ˢ Ioc 0 ((2 : ℝ)⁻¹ ^ m))) ⁻¹' S) := by
    let E := (fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (Ioi 0 ×ˢ Ioc 0 ((2 : ℝ)⁻¹ ^ m))) ⁻¹' S
    have hEm : MeasurableSet E :=
      hSm.preimage (measurable_restrict_set (measurableSet_Ioi.prod measurableSet_Ioc))
    have hcompl_sub : Eᶜ ⊆ ⋃ k : ℕ, {ω | ∃ t : ℝ≥0, t ≤ (N : ℝ≥0) ∧
        thr (m + k) < |prmCompBand ν (alphaStableDyadicBand (m + k)) (t : ℝ) ω|} := by
      intro ω hω; simp only [E, S, mem_compl_iff, mem_preimage, mem_ofPred_eq, not_forall,
        not_le] at hω
      obtain ⟨k, q, hq, hgt⟩ := hω; rw [hres_eq k q ω] at hgt
      exact mem_iUnion.mpr ⟨k, ⟨(q : ℝ), hq.1⟩, hq.2, hgt⟩
    have hcompl_le : P Eᶜ ≤ ENNReal.ofReal (1 / 2) := by
      refine (measure_mono hcompl_sub).trans ((measure_iUnion_le _).trans ?_)
      have hterm (k : ℕ) : P {ω | ∃ t : ℝ≥0, t ≤ (N : ℝ≥0) ∧
          thr (m + k) < |prmCompBand ν (alphaStableDyadicBand (m + k)) (t : ℝ) ω|} ≤
          ENNReal.ofReal (bnd (m + k)) :=
        doob_prmCompBand_sub_Ioc hα1 hα2 hc₀ (by positivity) (m + k) (N : ℝ≥0)
      refine (tsum_le_tsum hterm).trans ?_
      have htsum := ENNReal.ofReal_tsum_of_nonneg (f := fun k ↦ bnd (m + k))
        (fun _ ↦ by dsimp [bnd]; positivity) (hbnd_summ.comp_injective (add_right_injective m))
      rw [← htsum]
      exact ENNReal.ofReal_le_ofReal hm2
    have h1 : P E + P Eᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hEm.compl, union_compl_self, measure_univ]
    rw [show ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]] at hcompl_le
    by_contra hlt; push Not at hlt
    exact (ENNReal.add_lt_add_of_lt_of_le (by simp) hlt hcompl_le).ne
      (h1.trans (ENNReal.add_halves 1).symm)
  refine ⟨m, S, hm₀, hSm, hprob, fun ω hω hωS t ht ↦ ?_⟩
  have hle_k (k : ℕ) : |prmCompBand ν (alphaStableDyadicBand (m + k)) t ω| ≤ thr (m + k) := by
    have hrat : ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) N →
        |prmCompBand ν (alphaStableDyadicBand (m + k)) q ω| ≤ thr (m + k) := fun q hq ↦ by
      rw [← hres_eq k q ω]; exact hωS k q hq
    rcases eq_or_lt_of_le (ht.2.trans hTN) with htN | htN
    · rw [htN]; simpa using hrat (N : ℚ) ⟨by positivity, by simp⟩
    · by_contra hgt; push Not at hgt
      let tt : ℝ≥0 := ⟨t, ht.1⟩
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        ((prmCompBand_isSpectrallyPositivePath_of_finite (ν := ν) measurableSet_Ioc
          (hω.1 (m + k))).1.isRightContinuous tt)
        (|prmCompBand ν (alphaStableDyadicBand (m + k)) t ω| - thr (m + k)) (sub_pos.mpr hgt)
      obtain ⟨q, hqt, hqlt⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right t hδ) htN)
      have hqN : (q : ℝ) ∈ Icc (0 : ℝ) N :=
        ⟨ht.1.trans hqt.le, (hqlt.trans_le (min_le_right _ _)).le⟩
      let qt : ℝ≥0 := ⟨(q : ℝ), hqN.1⟩
      have hval := hδ_lt (NNReal.coe_lt_coe.mp (show (tt : ℝ) < (qt : ℝ) from hqt)) (by
        rw [NNReal.dist_eq, show (qt : ℝ) = (q : ℝ) from rfl, show (tt : ℝ) = t from rfl,
          abs_of_pos (sub_pos.mpr hqt)]; linarith [hqlt.trans_le (min_le_left _ _)])
      simp only [Real.dist_eq, show (qt : ℝ) = (q : ℝ) from rfl,
        show (tt : ℝ) = t from rfl] at hval
      rw [← alphaStableDyadicBand_def, abs_sub_comm] at hval
      linarith [hrat q hqN, abs_sub_abs_le_abs_sub
        (prmCompBand ν (alphaStableDyadicBand (m + k)) t ω)
        (prmCompBand ν (alphaStableDyadicBand (m + k)) q ω)]
  rw [strictlyAlphaStableSmallJump_def]
  have hsn := (summable_prmCompBand_of_good hα2 hω ht.1).comp_injective (add_right_injective m)
  exact ((norm_tsum_le_tsum_norm hsn.norm).trans (hsn.norm.tsum_le_tsum hle_k
    (hthr_summ.comp_injective (add_right_injective m)))).trans hm1

private theorem largeJump_sawtooth_event_prob_pos {α c₀ T η : ℝ} {m : ℕ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (hT : 0 < T) (hη : 0 < η)
    (hε_le : (2 : ℝ)⁻¹ ^ m ≤ η / 12) {Φ : ℝ → ℝ} (hΦ_cont : ContinuousOn Φ (Icc 0 T))
    (hΦ_mono : StrictMonoOn Φ (Icc 0 T)) (hΦ0 : Φ 0 = 0) (hΦT : η < Φ T) :
    ∃ S : Set (Measure (ℝ × ℝ)), MeasurableSet S ∧
      0 < strictlyAlphaStableLaw α c₀
        ((fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (Ioi 0 ×ˢ Ioi ((2 : ℝ)⁻¹ ^ m))) ⁻¹' S) ∧
      ∀ ω : Measure (ℝ × ℝ), ω.restrict (Ioi 0 ×ˢ Ioi ((2 : ℝ)⁻¹ ^ m)) ∈ S →
        ∀ t ∈ Icc (0 : ℝ) T,
          |(∫⁻ p in Ioc (0 : ℝ) t ×ˢ Ioi ((2 : ℝ)⁻¹ ^ m), ENNReal.ofReal p.2 ∂ω).toReal -
            Φ t| ≤ η := by
  let P := strictlyAlphaStableLaw α c₀
  let Λ := strictlyAlphaStableIntensity α c₀
  let ε : ℝ := (2 : ℝ)⁻¹ ^ m
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hΛ_tot : Λ (Ioc (0 : ℝ) T ×ˢ Ioi ε) < ∞ := by
    dsimp [Λ]; rw [strictlyAlphaStableIntensity_def, Measure.prod_prod,
      Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self,
      Real.volume_Ioc, sub_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (strictlyAlphaStableLevyMeasure_Ioi_lt_top hα1 hα2 hε)
  let N : ℕ := ⌊3 * Φ T / η⌋₊
  have hN_ge3 : 3 ≤ N :=
    Nat.le_floor (by rw [Nat.cast_ofNat]; exact (le_div_iff₀ hη).mpr (by linarith))
  have hN_pos : 0 < N := by omega
  have hN_real : (3 : ℝ) ≤ N := by exact_mod_cast hN_ge3
  let Δ : ℝ := Φ T / (N + 1 : ℝ)
  have hΔ_lt : Δ < η / 3 := by
    dsimp [Δ]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N + 1)]
    have := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one (3 * Φ T / η)); linarith
  have hΔ_ge : η / 4 ≤ Δ := by
    dsimp [Δ]; rw [le_div_iff₀ (by positivity : (0 : ℝ) < N + 1)]
    have := (le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg (by linarith : 0 ≤ 3 * Φ T) hη.le))
    nlinarith
  have hΔ_pos : 0 < Δ := by linarith
  have hex_t (k : Fin N) : ∃ t ∈ Ioo (0 : ℝ) T, Φ t = ((k : ℕ) + 1 : ℝ) * Δ := by
    have hk : ((k : ℕ) + 1 : ℝ) ≤ N := by exact_mod_cast k.isLt
    have hΦT_eq : Φ T = (N + 1 : ℝ) * Δ := by dsimp [Δ]; field_simp
    obtain ⟨t, htIcc, htEq⟩ := intermediate_value_Icc hT.le hΦ_cont
      (show ((k : ℕ) + 1 : ℝ) * Δ ∈ Icc (Φ 0) (Φ T) by
        rw [hΦ0, hΦT_eq]; exact ⟨by positivity, by nlinarith⟩)
    exact ⟨t, ⟨lt_of_le_of_ne htIcc.1 fun h0 ↦ by rw [← h0, hΦ0] at htEq; nlinarith,
      lt_of_le_of_ne htIcc.2 fun h1 ↦ by rw [h1, hΦT_eq] at htEq; nlinarith⟩, htEq⟩
  choose tk htk_mem htk_eq using hex_t
  have htk_mono : StrictMono tk := fun i j hij ↦ by
    by_contra hle; push Not at hle
    have hΦ_le : Φ (tk j) ≤ Φ (tk i) := hle.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      (hΦ_mono ⟨(htk_mem j).1.le, (htk_mem j).2.le⟩ ⟨(htk_mem i).1.le, (htk_mem i).2.le⟩ hlt).le
    rw [htk_eq i, htk_eq j] at hΦ_le
    have : ((i : ℕ) + 1 : ℝ) < (j : ℕ) + 1 := by exact_mod_cast Nat.add_lt_add_right hij 1
    nlinarith
  let k0 : Fin N := ⟨0, hN_pos⟩
  let klast : Fin N := ⟨N - 1, Nat.sub_lt hN_pos one_pos⟩
  let gaps : Finset ℝ := ((Finset.univ.product Finset.univ).filter fun p : Fin N × Fin N ↦
    p.1 < p.2).image fun p ↦ (tk p.2 - tk p.1) / 3
  let δ₂ : ℝ := if hne : gaps.Nonempty then gaps.min' hne else 1
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]; split_ifs with hne
    · obtain ⟨⟨i, j⟩, hij, heq⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hne)
      rw [← heq]; exact div_pos (sub_pos.mpr (htk_mono (Finset.mem_filter.mp hij).2)) (by norm_num)
    · exact one_pos
  let δt : ℝ := min (min (tk k0 / 2) ((T - tk klast) / 2)) δ₂
  have hδt_pos : 0 < δt :=
    lt_min (lt_min (half_pos (htk_mem k0).1) (half_pos (sub_pos.mpr (htk_mem klast).2))) hδ₂_pos
  have hδt_l (k : Fin N) : 0 < tk k - δt := by
    have h1 : tk k0 ≤ tk k := (show k0 ≤ k from Nat.zero_le k.1).eq_or_lt.elim
      (fun h ↦ h ▸ le_rfl) (fun h ↦ (htk_mono h).le)
    have h2 : δt ≤ tk k0 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith [(htk_mem k0).1]
  have hδt_r (k : Fin N) : tk k + δt < T := by
    have h1 : tk k ≤ tk klast := (show k ≤ klast by change k.1 ≤ N - 1; omega).eq_or_lt.elim
      (fun h ↦ h ▸ le_rfl) (fun h ↦ (htk_mono h).le)
    have h2 : δt ≤ (T - tk klast) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [(htk_mem klast).2]
  have hδt_gap {i j : Fin N} (hij : i < j) : tk i + δt < tk j - δt := by
    have hmem : (tk j - tk i) / 3 ∈ gaps := Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
    have hne : gaps.Nonempty := ⟨_, hmem⟩
    have hle : δt ≤ (tk j - tk i) / 3 := (min_le_right _ _).trans
      (by simp only [δ₂, hne, ↓reduceDIte]; exact Finset.min'_le gaps _ hmem)
    linarith [htk_mono hij]
  let δy : ℝ := min (Δ / 4) (η / (8 * N))
  have hδy_pos : 0 < δy := lt_min (by positivity) (by positivity)
  have hε_lt : ε < Δ - δy := by
    have : ε ≤ η / 12 := hε_le
    linarith [min_le_left (Δ / 4) (η / (8 * N))]
  have hNδy : (N : ℝ) * δy ≤ η / 8 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
  let R (k : Fin N) : Set (ℝ × ℝ) := Ioc (tk k - δt) (tk k + δt) ×ˢ Ioc (Δ - δy) (Δ + δy)
  let R₀ : Set (ℝ × ℝ) := (Ioc 0 T ×ˢ Ioi ε) \ ⋃ k : Fin N, R k
  let A : Fin (N + 1) → Set (ℝ × ℝ) := Fin.cases R₀ R
  have hR_meas (k : Fin N) : MeasurableSet (R k) := measurableSet_Ioc.prod measurableSet_Ioc
  have hR_sub (k : Fin N) : R k ⊆ Ioc 0 T ×ˢ Ioi ε := fun ⟨s, y⟩ ⟨hs, hy⟩ ↦
    ⟨⟨by linarith [hδt_l k, hs.1], by linarith [hδt_r k, hs.2]⟩, hε_lt.trans hy.1⟩
  have hR_disj : Pairwise (Disjoint on R) := fun i j hij ↦ by
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    exact Set.disjoint_prod.mpr (Or.inl (disjoint_left.mpr fun s h1 h2 ↦ by
      linarith [hδt_gap hlt, h1.2, h2.1]))
  have hA_meas (i : Fin (N + 1)) : MeasurableSet (A i) := Fin.cases
    ((measurableSet_Ioc.prod measurableSet_Ioi).diff (.iUnion hR_meas)) hR_meas i
  have hA_disj : Pairwise (Disjoint on A) := by
    intro i j hij; revert hij
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
    · exact (hij rfl).elim
    · exact disjoint_left.mpr fun _ h1 h2 ↦ h1.2 (mem_iUnion.mpr ⟨j', h2⟩)
    · exact disjoint_right.mpr fun _ h1 h2 ↦ h1.2 (mem_iUnion.mpr ⟨i', h2⟩)
    · exact hR_disj fun h ↦ hij (congrArg Fin.succ h)
  have hA_sub (i : Fin (N + 1)) : A i ⊆ Ioc 0 T ×ˢ Ioi ε := Fin.cases sdiff_subset hR_sub i
  let S : Set (Measure (ℝ × ℝ)) := {μ | μ R₀ = 0} ∩ ⋂ k : Fin N, {μ | μ (R k) = 1}
  have hSm : MeasurableSet S :=
    (measurableSet_eq_fun (Measure.measurable_coe (hA_meas 0)) measurable_const).inter
      (.iInter fun k ↦ measurableSet_eq_fun (Measure.measurable_coe (hR_meas k)) measurable_const)
  have hres (ω : Measure (ℝ × ℝ)) (i : Fin (N + 1)) :
      (ω.restrict (Ioi 0 ×ˢ Ioi ε)) (A i) = ω (A i) := by
    rw [Measure.restrict_apply (hA_meas i), inter_eq_left.mpr ((hA_sub i).trans
      (Set.prod_mono Ioc_subset_Ioi_self Subset.rfl))]
  have hres0 (ω : Measure (ℝ × ℝ)) : (ω.restrict (Ioi 0 ×ˢ Ioi ε)) R₀ = ω R₀ := hres ω 0
  have hresR (ω : Measure (ℝ × ℝ)) (k : Fin N) :
      (ω.restrict (Ioi 0 ×ˢ Ioi ε)) (R k) = ω (R k) := hres ω k.succ
  have hprob : 0 < P ((fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (Ioi 0 ×ˢ Ioi ε)) ⁻¹' S) := by
    have hset : (fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (Ioi 0 ×ˢ Ioi ε)) ⁻¹' S =
        (fun ω : Measure (ℝ × ℝ) ↦ fun i : Fin (N + 1) ↦ ω (A i)) ⁻¹'
          (Set.univ.pi fun i : Fin (N + 1) ↦ {Fin.cases (0 : ℝ≥0∞) (fun _ ↦ (1 : ℝ≥0∞)) i}) := by
      ext ω; simp only [S, mem_preimage, mem_inter_iff, mem_iInter, mem_ofPred_eq, Set.mem_pi,
        mem_univ, forall_true_left, mem_singleton_iff, hres0, hresR]
      exact ⟨fun ⟨h0, h1⟩ i ↦ Fin.cases h0 h1 i, fun hall ↦ ⟨hall 0, fun k ↦ hall k.succ⟩⟩
    have hlaw := (isPRM_strictlyAlphaStableLaw α c₀).hasLaw_eval_pi hA_meas hA_disj
    dsimp only [id] at hlaw
    rw [hset, ← Measure.map_apply (measurable_pi_iff.mpr fun i ↦ Measure.measurable_coe (hA_meas i))
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _), hlaw.map_eq, Measure.pi_pi]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    have hfin : strictlyAlphaStableIntensity α c₀ (A i) ≠ ∞ :=
      ((measure_mono (hA_sub i)).trans_lt hΛ_tot).ne
    simp only [hfin, ↓reduceIte,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · have h0 : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹'
          {Fin.cases (0 : ℝ≥0∞) (fun _ : Fin N ↦ (1 : ℝ≥0∞)) (0 : Fin (N + 1))} = {0} := by
        ext n; simp
      rw [h0]
      exact (TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff _ 0).mpr (Or.inr rfl)
    · have h1 : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹'
          {Fin.cases (0 : ℝ≥0∞) (fun _ : Fin N ↦ (1 : ℝ≥0∞)) k.succ} = {1} := by ext n; simp
      rw [h1]
      have hΛk_pos : 0 < Λ (R k) := by
        dsimp [Λ]; rw [strictlyAlphaStableIntensity_def, Measure.prod_prod,
          Measure.restrict_apply measurableSet_Ioc,
          inter_eq_left.mpr (fun _ (hs : _ ∈ Ioc _ _) ↦ (hδt_l k).trans hs.1), Real.volume_Ioc]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
          (strictlyAlphaStableLevyMeasure_Ioc_pos hα1 hα2 hc₀ (by linarith) (by linarith)).ne'
      have hfin_k : strictlyAlphaStableIntensity α c₀ (R k) ≠ ∞ :=
        ((measure_mono (hR_sub k)).trans_lt hΛ_tot).ne
      have hnn_ne : (strictlyAlphaStableIntensity α c₀ (R k)).toNNReal ≠ 0 := fun h0 ↦
        hΛk_pos.ne' (by
          have := congrArg ENNReal.ofNNReal h0
          rwa [ENNReal.coe_toNNReal hfin_k] at this)
      exact (TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff _ 1).mpr (Or.inl hnn_ne)
  refine ⟨S, hSm, hprob, fun ω hω t ht ↦ ?_⟩
  have hωR₀ : ω R₀ = 0 := by rw [← hres0 ω]; exact hω.1
  have hωR (k : Fin N) : ω (R k) = 1 := by rw [← hresR ω k]; exact mem_iInter.mp hω.2 k
  let Jt (k : Fin N) : ℝ≥0∞ := ∫⁻ p in (Ioc (0 : ℝ) t ×ˢ Ioi ε) ∩ R k, ENNReal.ofReal p.2 ∂ω
  have hJt_le (k : Fin N) : Jt k ≤ ENNReal.ofReal (Δ + δy) := by
    calc Jt k ≤ ∫⁻ p in R k, ENNReal.ofReal p.2 ∂ω := lintegral_mono_set inter_subset_right
      _ ≤ ∫⁻ _ in R k, ENNReal.ofReal (Δ + δy) ∂ω :=
          setLIntegral_mono_ae measurable_const.aemeasurable
            (ae_of_all _ fun p hp ↦ ENNReal.ofReal_le_ofReal hp.2.2)
      _ = ENNReal.ofReal (Δ + δy) := by rw [setLIntegral_const, hωR k, mul_one]
  have hJt_ne (k : Fin N) : Jt k ≠ ∞ := ((hJt_le k).trans_lt ENNReal.ofReal_lt_top).ne
  have hJt_ge (k : Fin N) (h : tk k + δt ≤ t) : Δ - δy ≤ (Jt k).toReal := by
    have hsub : R k ⊆ (Ioc (0 : ℝ) t ×ˢ Ioi ε) ∩ R k := subset_inter
      (fun p hp ↦ ⟨⟨by linarith [hδt_l k, hp.1.1], hp.1.2.trans h⟩, hε_lt.trans hp.2.1⟩) Subset.rfl
    have hle : ENNReal.ofReal (Δ - δy) ≤ Jt k := by
      calc ENNReal.ofReal (Δ - δy) = ∫⁻ _ in R k, ENNReal.ofReal (Δ - δy) ∂ω := by
            rw [setLIntegral_const, hωR k, mul_one]
        _ ≤ ∫⁻ p in R k, ENNReal.ofReal p.2 ∂ω :=
            setLIntegral_mono_ae (ENNReal.measurable_ofReal.comp measurable_snd).aemeasurable
              (ae_of_all _ fun p (hp : p ∈ R k) ↦ ENNReal.ofReal_le_ofReal hp.2.1.le)
        _ ≤ Jt k := lintegral_mono_set hsub
    exact (ENNReal.toReal_ofReal (by linarith)).symm.trans_le (ENNReal.toReal_mono (hJt_ne k) hle)
  have hJt_zero (k : Fin N) (h : t ≤ tk k - δt) : (Jt k).toReal = 0 := by
    have hempty : (Ioc (0 : ℝ) t ×ˢ Ioi ε) ∩ R k = ∅ := by
      ext ⟨s, y⟩; simp only [mem_inter_iff, mem_prod, mem_Ioc, mem_Ioi, R, mem_empty_iff_false,
        iff_false, not_and]; intro h1 h2; linarith [h1.1.2, h2.1]
    simp [Jt, hempty]
  have hsum_toReal :
      (∫⁻ p in Ioc (0 : ℝ) t ×ˢ Ioi ε, ENNReal.ofReal p.2 ∂ω).toReal =
        ∑ k : Fin N, (Jt k).toReal := by
    have hpart : Ioc (0 : ℝ) t ×ˢ Ioi ε =
        ((Ioc (0 : ℝ) t ×ˢ Ioi ε) ∩ R₀) ∪ ⋃ k : Fin N, ((Ioc (0 : ℝ) t ×ˢ Ioi ε) ∩ R k) := by
      ext p; simp only [mem_union, mem_inter_iff, mem_iUnion, R₀, Set.mem_sdiff]
      exact ⟨fun hp ↦ if h : ∃ k : Fin N, p ∈ R k then Or.inr (let ⟨k, hk⟩ := h; ⟨k, hp, hk⟩)
          else Or.inl ⟨hp, ⟨⟨⟨hp.1.1, hp.1.2.trans ht.2⟩, hp.2⟩, h⟩⟩,
        fun h ↦ h.elim (fun h ↦ h.1) fun ⟨_, hp, _⟩ ↦ hp⟩
    rw [hpart, lintegral_union (.iUnion fun k ↦ (measurableSet_Ioc.prod measurableSet_Ioi).inter
          (hR_meas k)) (disjoint_left.mpr fun p h1 h2 ↦
          let ⟨k, _, hk⟩ := mem_iUnion.mp h2; h1.2.2 (mem_iUnion.mpr ⟨k, hk⟩)),
      setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_right hωR₀), zero_add,
      lintegral_iUnion (fun k ↦ (measurableSet_Ioc.prod measurableSet_Ioi).inter (hR_meas k))
        (fun i j hij ↦ (hR_disj hij).mono inter_subset_right inter_subset_right),
      tsum_fintype, ENNReal.toReal_sum fun k _ ↦ hJt_ne k]
  let L : Finset (Fin N) := Finset.univ.filter fun k ↦ tk k + δt ≤ t
  let U : Finset (Fin N) := Finset.univ.filter fun k ↦ tk k - δt < t
  have hLU : L ⊆ U := fun k hk ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ k, by linarith [(Finset.mem_filter.mp hk).2]⟩
  have hUL_card : U.card ≤ L.card + 1 := by
    have hdiff : (U \ L).card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
      by_contra hne
      have hiU := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      have hiL : t < tk i + δt := not_le.mp fun h ↦
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hjU := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
      have hjL : t < tk j + δt := not_le.mp fun h ↦
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> linarith [hδt_gap ‹_›]
    have := Finset.card_sdiff_add_card_eq_card hLU; omega
  have hsum_lo : (L.card : ℝ) * (Δ - δy) ≤ ∑ k : Fin N, (Jt k).toReal :=
    (show (L.card : ℝ) * (Δ - δy) ≤ ∑ k ∈ L, (Jt k).toReal by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum fun k hk ↦ hJt_ge k (Finset.mem_filter.mp hk).2).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg)
  have hsum_hi : ∑ k : Fin N, (Jt k).toReal ≤ (U.card : ℝ) * (Δ + δy) := by
    rw [(Finset.sum_subset (Finset.subset_univ U) fun k _ hk ↦ hJt_zero k (not_lt.mp fun h ↦
      hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))).symm]
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun k _ ↦
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hJt_le k)).trans_eq
        (ENNReal.toReal_ofReal (by linarith))
  have hΦ_lo : (L.card : ℝ) * Δ ≤ Φ t := by
    by_cases hL0 : L.card = 0
    · rw [hL0, Nat.cast_zero, zero_mul]
      exact ht.1.eq_or_lt.elim (fun h ↦ by rw [← h, hΦ0]) fun hpos ↦
        (hΦ0 ▸ hΦ_mono ⟨le_rfl, hT.le⟩ ht hpos).le
    · have hne : L.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hL0)
      let kmax := L.max' hne
      have hcard_k : L.card ≤ (kmax : ℕ) + 1 := (Finset.card_le_card fun k hk ↦
        Finset.mem_Iic.mpr (Finset.le_max' L k hk)).trans_eq (Fin.card_Iic kmax)
      have hΦ_le := (hΦ_mono ⟨(htk_mem kmax).1.le, (htk_mem kmax).2.le⟩ ht
        (by linarith [(Finset.mem_filter.mp (Finset.max'_mem L hne)).2])).le
      rw [htk_eq kmax] at hΦ_le
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_k) hΔ_pos.le).trans hΦ_le
  have hΦ_hi : Φ t ≤ ((U.card : ℝ) + 1) * Δ := by
    by_cases hUN : U.card = N
    · rw [hUN, ← show Φ T = ((N : ℝ) + 1) * Δ by dsimp [Δ]; field_simp]
      exact ht.2.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hΦ_mono ht ⟨hT.le, le_rfl⟩ hlt).le
    · have hltN : U.card < N := lt_of_le_of_ne (U.card_le_univ.trans_eq (Fintype.card_fin N)) hUN
      let kmin : Fin N := ⟨U.card, hltN⟩
      have hkmin_not : kmin ∉ U := fun hmem ↦ by
        have hsub : Finset.Iic kmin ⊆ U := fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k,
          (Finset.mem_Iic.mp hk).eq_or_lt.elim (fun h ↦ h ▸ (Finset.mem_filter.mp hmem).2)
            fun hlt ↦ by linarith [htk_mono hlt, (Finset.mem_filter.mp hmem).2]⟩
        have := (Fin.card_Iic kmin).symm.trans_le (Finset.card_le_card hsub); simp [kmin] at this
      have htk_gt : t < tk kmin := by
        linarith [not_lt.mp fun h ↦ hkmin_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]
      simpa [kmin, htk_eq kmin] using
        (hΦ_mono ht ⟨(htk_mem kmin).1.le, (htk_mem kmin).2.le⟩ htk_gt).le
  have hU_le : (U.card : ℝ) ≤ N := by exact_mod_cast (U.card_le_univ.trans_eq (Fintype.card_fin N))
  have hL_le : (L.card : ℝ) ≤ N := by exact_mod_cast (L.card_le_univ.trans_eq (Fintype.card_fin N))
  have hUL_real : (U.card : ℝ) ≤ (L.card : ℝ) + 1 := by exact_mod_cast hUL_card
  rw [hsum_toReal]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Strict positivity of staying inside a closed shrunk tube around continuous `f < g` on `[0, T]`
while hitting a shrunk target interval inside `(u, v)` at time `T`. -/
theorem strictlyAlphaStablePosProcess_tube_target_pos {α c₀ T u v : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (hT : 0 < T)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hfg : ∀ s ∈ Icc (0 : ℝ) T, f s < g s) (hf0 : f 0 < 0) (hg0 : 0 < g 0)
    (hfu : f T < u) (huv : u < v) (hvg : v < g T) :
    ∃ η > 0, 0 < strictlyAlphaStableLaw α c₀
      {ω | (∀ s ∈ Icc (0 : ℝ) T, f s + η ≤ strictlyAlphaStablePosProcess α c₀ s ω ∧
          strictlyAlphaStablePosProcess α c₀ s ω ≤ g s - η) ∧
        u + η ≤ strictlyAlphaStablePosProcess α c₀ T ω ∧
        strictlyAlphaStablePosProcess α c₀ T ω ≤ v - η} := by
  let P := strictlyAlphaStableLaw α c₀
  let ν := strictlyAlphaStableLevyMeasure α c₀
  obtain ⟨η, K, γ, hη, _, hγ_cont, hγ0, _, hγ_fg, hγ_u, hγ_v, hγ_lip⟩ :=
    exists_lipschitz_guiding_curve hT hf hg hfg hf0 hg0 hfu huv hvg
  have hdrift_tend : Tendsto (fun m : ℕ ↦ ∫ x in Ioi ((2 : ℝ)⁻¹ ^ m), x ∂ν) atTop atTop := by
    let A : ℝ := c₀ * (2 * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi)) / (α - 1)
    have hA : 0 < A := by
      have := TauCeti.Probability.stableLevyDensity_coefficient_pos ⟨by linarith, hα2⟩
      dsimp [A]; positivity
    rw [show (fun m : ℕ ↦ ∫ x in Ioi ((2 : ℝ)⁻¹ ^ m), x ∂ν) =
        fun m : ℕ ↦ A * ((2 : ℝ) ^ (α - 1)) ^ m from funext fun m ↦ by
      rw [integral_id_strictlyAlphaStableLevyMeasure_Ioi hα1 hα2 hc₀.le (by positivity),
        inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), show (m : ℝ) * -(1 - α) = (α - 1) * m by ring]
      dsimp [A]; ring]
    exact Tendsto.const_mul_atTop hA (tendsto_pow_atTop_atTop_of_one_lt
      (Real.one_lt_rpow one_lt_two (by linarith)))
  let D₀ : ℝ := max (K + 1) ((η - γ T + 1) / T)
  obtain ⟨m₀, hm₀⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < η / 12))).and
    (hdrift_tend.eventually (Ici_mem_atTop D₀))).exists
  obtain ⟨m, S₁, hm_ge, hS₁m, hP₁, hE₁⟩ :=
    smallJump_tail_event_prob_ge_half hα1 hα2 hc₀ hT hη m₀
  have hε_le : (2 : ℝ)⁻¹ ^ m ≤ η / 12 :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) hm_ge).trans hm₀.1
  let d : ℝ := ∫ x in Ioi ((2 : ℝ)⁻¹ ^ m), x ∂ν
  have hd_ge_D₀ : D₀ ≤ d := hm₀.2.trans (setIntegral_mono_set
    (integrableOn_id_strictlyAlphaStableLevyMeasure_Ioi hα1 hα2 (by positivity))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : _ < x) ↦
      (lt_trans (by positivity) hx).le)
    (Eventually.of_forall
      (Ioi_subset_Ioi (pow_le_pow_of_le_one (by positivity) (by norm_num) hm_ge))))
  let Φ (t : ℝ) : ℝ := γ t + d * t
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) :=
    hγ_cont.add (continuous_const.mul continuous_id).continuousOn
  have hΦ_mono : StrictMonoOn Φ (Icc 0 T) := fun s hs t ht hst ↦ by
    have hlip := hγ_lip s hs t ht; rw [abs_of_pos (sub_pos.mpr hst)] at hlip
    dsimp [Φ]; linarith [(abs_le.mp hlip).1,
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hd_ge_D₀) (sub_pos.mpr hst).le]
  have hΦT : η < Φ T := by
    have := (div_le_iff₀ hT).mp ((le_max_right _ _).trans hd_ge_D₀); dsimp [Φ]; linarith
  obtain ⟨S₂, hS₂m, hP₂, hE₂⟩ := largeJump_sawtooth_event_prob_pos hα1 hα2 hc₀ hT hη hε_le
    hΦ_cont hΦ_mono (by simp [Φ, hγ0]) hΦT
  let R₁ : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioc 0 ((2 : ℝ)⁻¹ ^ m)
  let R₂ : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi ((2 : ℝ)⁻¹ ^ m)
  have hdisj : Disjoint R₁ R₂ :=
    Set.disjoint_prod.mpr (Or.inr (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2))
  have hind := (isPRM_strictlyAlphaStableLaw α c₀).indepFun_restrict
    (measurableSet_Ioi.prod measurableSet_Ioc) (measurableSet_Ioi.prod measurableSet_Ioi) hdisj
  let E_int := ((fun ω : Measure (ℝ × ℝ) ↦ ω.restrict R₁) ⁻¹' S₁) ∩
    ((fun ω : Measure (ℝ × ℝ) ↦ ω.restrict R₂) ⁻¹' S₂)
  have hE_pos : 0 < P (E_int ∩ alphaStableGoodSet α c₀) := by
    have hgood : P (E_int ∩ alphaStableGoodSet α c₀) = P E_int := by
      refine measure_congr ?_
      filter_upwards [ae_alphaStableGoodSet hα1 hα2 hc₀] with ω hω
      change (ω ∈ E_int ∧ ω ∈ alphaStableGoodSet α c₀) ↔ (ω ∈ E_int); simp [hω]
    dsimp only [id] at hind
    rw [hgood]
    dsimp only [P, E_int, R₁, R₂]
    rw [indepFun_iff_measure_inter_preimage_eq_mul.mp hind S₁ S₂ hS₁m hS₂m]
    exact ENNReal.mul_pos (lt_of_lt_of_le (by simp) hP₁).ne' hP₂.ne'
  refine ⟨η, hη, hE_pos.trans_le (measure_mono fun ω ⟨⟨h1, h2⟩, hgood⟩ ↦ ?_)⟩
  have hclose (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      |strictlyAlphaStablePosProcess α c₀ t ω - γ t| ≤ 2 * η := by
    rw [strictlyAlphaStablePosProcess_eq_smallJump_add_large hα1 hα2 hc₀ hgood m ht.1,
      prmCompBand_def, ite_eq_left ht.1, show strictlyAlphaStableSmallJump α c₀ m t ω +
        ((∫⁻ p in Ioc (0 : ℝ) t ×ˢ Ioi ((2 : ℝ)⁻¹ ^ m), ENNReal.ofReal p.2 ∂ω).toReal -
          t * ∫ x in Ioi ((2 : ℝ)⁻¹ ^ m), x ∂ν) - γ t =
        strictlyAlphaStableSmallJump α c₀ m t ω +
        ((∫⁻ p in Ioc (0 : ℝ) t ×ˢ Ioi ((2 : ℝ)⁻¹ ^ m), ENNReal.ofReal p.2 ∂ω).toReal - Φ t) by
        dsimp [Φ, d]; ring]
    exact (abs_add_le _ _).trans (by linarith [hE₁ ω hgood h1 t ht, hE₂ ω h2 t ht])
  exact ⟨fun s hs ↦ ⟨by linarith [(hγ_fg s hs).1, (abs_le.mp (hclose s hs)).1],
      by linarith [(hγ_fg s hs).2, (abs_le.mp (hclose s hs)).2]⟩,
    by linarith [hγ_u, (abs_le.mp (hclose T ⟨hT.le, le_rfl⟩)).1],
    by linarith [hγ_v, (abs_le.mp (hclose T ⟨hT.le, le_rfl⟩)).2]⟩

/-- Strict positivity of staying inside an open continuous tube `(f, g)` on `[0, T]` while hitting
an open target interval `(u, v)` at time `T`, for `strictlyAlphaStablePosProcess`. -/
theorem strictlyAlphaStablePosProcess_openTube_target_pos {α c₀ T u v : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (hT : 0 < T)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hfg : ∀ s ∈ Icc (0 : ℝ) T, f s < g s) (hf0 : f 0 < 0) (hg0 : 0 < g 0)
    (hfu : f T < u) (huv : u < v) (hvg : v < g T) :
    0 < strictlyAlphaStableLaw α c₀
      {ω | (∀ s ∈ Icc (0 : ℝ) T, f s < strictlyAlphaStablePosProcess α c₀ s ω ∧
          strictlyAlphaStablePosProcess α c₀ s ω < g s) ∧
        u < strictlyAlphaStablePosProcess α c₀ T ω ∧
        strictlyAlphaStablePosProcess α c₀ T ω < v} := by
  obtain ⟨η, hη, hpos⟩ :=
    strictlyAlphaStablePosProcess_tube_target_pos hα1 hα2 hc₀ hT hf hg hfg hf0 hg0 hfu huv hvg
  exact hpos.trans_le (measure_mono fun ω ⟨h1, h2, h3⟩ ↦
    ⟨fun s hs ↦ ⟨by linarith [(h1 s hs).1], by linarith [(h1 s hs).2]⟩, by linarith, by linarith⟩)

/-- Unit-interval `[0, 1]` specialization of `strictlyAlphaStablePosProcess_openTube_target_pos`. -/
theorem strictlyAlphaStablePosProcess_openTube_target_pos_unit {α c₀ u v : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ s ∈ Icc (0 : ℝ) 1, f s < g s) (hf0 : f 0 < 0) (hg0 : 0 < g 0)
    (hfu : f 1 < u) (huv : u < v) (hvg : v < g 1) :
    0 < strictlyAlphaStableLaw α c₀
      {ω | (∀ s ∈ Icc (0 : ℝ) 1, f s < strictlyAlphaStablePosProcess α c₀ s ω ∧
          strictlyAlphaStablePosProcess α c₀ s ω < g s) ∧
        u < strictlyAlphaStablePosProcess α c₀ 1 ω ∧
        strictlyAlphaStablePosProcess α c₀ 1 ω < v} :=
  strictlyAlphaStablePosProcess_openTube_target_pos hα1 hα2 hc₀ one_pos hf hg hfg hf0 hg0
    hfu huv hvg

/-- Strict positivity of staying inside an open continuous tube `(f, g)` on `[0, T]` while hitting
an open target interval `(u, v)` at time `T`, for `strictlyAlphaStableNegProcess`. -/
theorem strictlyAlphaStableNegProcess_openTube_target_pos {α c₀ T u v : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (hT : 0 < T)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hfg : ∀ s ∈ Icc (0 : ℝ) T, f s < g s) (hf0 : f 0 < 0) (hg0 : 0 < g 0)
    (hfu : f T < u) (huv : u < v) (hvg : v < g T) :
    0 < strictlyAlphaStableLaw α c₀
      {ω | (∀ s ∈ Icc (0 : ℝ) T, f s < strictlyAlphaStableNegProcess α c₀ s ω ∧
          strictlyAlphaStableNegProcess α c₀ s ω < g s) ∧
        u < strictlyAlphaStableNegProcess α c₀ T ω ∧
        strictlyAlphaStableNegProcess α c₀ T ω < v} := by
  have hpos := strictlyAlphaStablePosProcess_openTube_target_pos hα1 hα2 hc₀ hT hg.neg hf.neg
    (fun s hs ↦ neg_lt_neg (hfg s hs)) (neg_lt_zero.mpr hg0) (neg_pos.mpr hf0)
    (neg_lt_neg hvg) (neg_lt_neg huv) (neg_lt_neg hfu)
  refine hpos.trans_le (measure_mono fun ω ⟨h1, h2, h3⟩ ↦ ?_)
  simp only [mem_ofPred_eq, strictlyAlphaStableNegProcess_def]
  exact ⟨fun s hs ↦ ⟨by linarith [(h1 s hs).2, Pi.neg_apply f s],
    by linarith [(h1 s hs).1, Pi.neg_apply g s]⟩, by linarith, by linarith⟩

/-- Unit-interval `[0, 1]` specialization of `strictlyAlphaStableNegProcess_openTube_target_pos`. -/
theorem strictlyAlphaStableNegProcess_openTube_target_pos_unit {α c₀ u v : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfg : ∀ s ∈ Icc (0 : ℝ) 1, f s < g s) (hf0 : f 0 < 0) (hg0 : 0 < g 0)
    (hfu : f 1 < u) (huv : u < v) (hvg : v < g 1) :
    0 < strictlyAlphaStableLaw α c₀
      {ω | (∀ s ∈ Icc (0 : ℝ) 1, f s < strictlyAlphaStableNegProcess α c₀ s ω ∧
          strictlyAlphaStableNegProcess α c₀ s ω < g s) ∧
        u < strictlyAlphaStableNegProcess α c₀ 1 ω ∧
        strictlyAlphaStableNegProcess α c₀ 1 ω < v} :=
  strictlyAlphaStableNegProcess_openTube_target_pos hα1 hα2 hc₀ one_pos hf hg hfg hf0 hg0
    hfu huv hvg

/-- Strict positivity of the strip survival probability `P(∀ s ∈ [0, t], |Y_s| ≤ r)` for every
`r > 0` and `t ≥ 0`. -/
theorem strictlyAlphaStablePosProcess_strip_pos {α c₀ r t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (hr : 0 < r) (ht : 0 ≤ t) :
    0 < strictlyAlphaStableLaw α c₀
      {ω | ∀ s ∈ Icc (0 : ℝ) t, |strictlyAlphaStablePosProcess α c₀ s ω| ≤ r} := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [show {ω | ∀ s ∈ Icc (0 : ℝ) 0, |strictlyAlphaStablePosProcess α c₀ s ω| ≤ r} = univ by
      ext ω; simp [hr.le], measure_univ]
    exact zero_lt_one
  · exact (strictlyAlphaStablePosProcess_openTube_target_pos hα1 hα2 hc₀ htpos
      (f := fun _ ↦ -r) (g := fun _ ↦ r) continuousOn_const continuousOn_const
      (fun _ _ ↦ by linarith) (by linarith) hr (u := -r / 2) (v := r / 2)
      (by linarith) (by linarith) (by linarith)).trans_le
      (measure_mono fun ω ⟨h1, _, _⟩ s hs ↦ abs_le.mpr ⟨(h1 s hs).1.le, (h1 s hs).2.le⟩)

end SawtoothLocalization

end ProbabilityTheory
