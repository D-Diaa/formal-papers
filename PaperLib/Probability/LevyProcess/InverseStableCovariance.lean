module

public import PaperLib.Probability.Distributions.InfinitelyDivisible.ComplexMgf
public import PaperLib.Probability.LevyProcess.InverseStable
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import PaperLib.Analysis.SpecialFunctions.MainardiWrightTransform
import PaperLib.Analysis.SpecialFunctions.MittagLefflerZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Stable.Cdf

/-!
# Inverse `α`-Stable Subordinator Covariance, Asymptotics, and Non-Infinite Divisibility

Establishes the Leonenko--Meerschaert--Schilling--Sikorskii (2014) incomplete-Beta covariance
formula for the canonical inverse `α`-stable subordinator (`0 < α < 1`), its exact second-order
asymptotics and long-time covariance limit `s ^ (2 * α) / Γ(2 * α + 1)`, and non-infinite
divisibility of the positive-time marginal laws `inverseStableMeasure α t` via complex
Mittag--Leffler zeros, all under standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.stableSubDensity_scale`: scaling identity for
  `stableSubDensity (2 * α)`.
* `PaperLib.ProbabilityTheory.stableSubDensity_eq_mul_inverseStableDensity`: pointwise bridge
  between `stableSubDensity (2 * α) u x` and `inverseStableDensity α x u`.
* `PaperLib.ProbabilityTheory.integral_Ioi_stableSubDensity_time`: renewal density identity
  `∫ u in Ioi 0, stableSubDensity (2 * α) u x = x ^ (α - 1) / Real.Gamma α`.
* `PaperLib.ProbabilityTheory.covariance_inverseStableSubordinator`: incomplete-Beta covariance
  formula for `0 < α < 1` and `0 < s ≤ t`.
* `PaperLib.ProbabilityTheory.tendsto_rpow_mul_incompleteBeta_sub_atTop`: second-order
  `t ^ (α - 1)` asymptotic coefficient of the covariance tail.
* `PaperLib.ProbabilityTheory.tendsto_covariance_inverseStableSubordinator_atTop`: long-time
  limit `cov(E_s, E_t) → s ^ (2 * α) / Real.Gamma (2 * α + 1)` as `t → ∞`.
* `PaperLib.ProbabilityTheory.not_isInfinitelyDivisible_inverseStableMeasure`: for `0 < α < 1`
  and `t > 0`, `inverseStableMeasure α t` is not infinitely divisible.
* `PaperLib.ProbabilityTheory.isInfinitelyDivisible_inverseStableMeasure_of_nonpos`: boundary
  witness at `t ≤ 0`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section RenewalDensity

/-- Self-similar time scaling of the one-sided stable subordinator density `stableSubDensity`:
for `0 < α < 1`, `u > 0`, and `x ∈ ℝ`,
`stableSubDensity (2 * α) u x = u ^ (-1 / α) * stableSubDensity (2 * α) 1 (u ^ (-1 / α) * x)`. -/
theorem stableSubDensity_scale {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) (x : ℝ) :
    stableSubDensity (2 * α) u x =
      u ^ (-1 / α) * stableSubDensity (2 * α) 1 (u ^ (-1 / α) * x) := by
  have ⟨h2α0, h2α2⟩ : 0 < 2 * α ∧ 2 * α < 2 := ⟨by linarith, by linarith⟩
  let c : ℝ := u ^ (1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos hu _
  have hcinv : c⁻¹ = u ^ (-1 / α) := by rw [← Real.rpow_neg hu.le, neg_div]
  have _ := isProbabilityMeasure_stableSubMeasure h2α0 h2α2 u
  have _ := isProbabilityMeasure_stableSubMeasure h2α0 h2α2 1
  have hmap := stableSubMeasure_map_scale h2α0 h2α2 hu
  rw [show (2 : ℝ) / (2 * α) = 1 / α by field_simp] at hmap
  have hcdf : ∀ r : ℝ, cdf (stableSubMeasure (2 * α) u) r =
      cdf (stableSubMeasure (2 * α) 1) (c⁻¹ * r) := fun r ↦ by
    rw [cdf_eq_real, cdf_eq_real, ← hmap, Measure.real_def, Measure.real_def,
      Measure.map_apply (by fun_prop) measurableSet_Iic,
      show (fun s : ℝ ↦ c * s) ⁻¹' Iic r = Iic (c⁻¹ * r) by
        ext s; simp only [mem_preimage, mem_Iic]; rw [← le_div_iff₀' hc, div_eq_inv_mul]]
  have hdu : HasDerivAt (cdf (stableSubMeasure (2 * α) u)) (stableSubDensity (2 * α) u x) x := by
    have hd := TauCeti.Probability.hasDerivAt_cdf_stableMeasure (α := α) (β := 1)
      ⟨hα0, by linarith⟩ (by norm_num) (stableSubScale_pos h2α0 h2α2 hu)
      (m := stableSubLoc (2 * α) u) x
    simpa [stableSubMeasure_def, stableSubDensity_def, hu, show (2 * α) / 2 = α by ring] using hd
  have hd1 : HasDerivAt (fun r : ℝ ↦ cdf (stableSubMeasure (2 * α) 1) (c⁻¹ * r))
      (stableSubDensity (2 * α) 1 (c⁻¹ * x) * c⁻¹) x := by
    have hd := TauCeti.Probability.hasDerivAt_cdf_stableMeasure (α := α) (β := 1)
      ⟨hα0, by linarith⟩ (by norm_num) (stableSubScale_pos h2α0 h2α2 one_pos)
      (m := stableSubLoc (2 * α) 1) (c⁻¹ * x)
    have hd' : HasDerivAt (cdf (stableSubMeasure (2 * α) 1))
        (stableSubDensity (2 * α) 1 (c⁻¹ * x)) (c⁻¹ * x) := by
      simpa [stableSubMeasure_def, stableSubDensity_def, show (2 * α) / 2 = α by ring] using hd
    have hdx : HasDerivAt (fun r : ℝ ↦ c⁻¹ * r) c⁻¹ x := by
      simpa using (hasDerivAt_id x).const_mul c⁻¹
    exact hd'.comp x hdx
  rw [funext hcdf] at hdu
  simpa [hcinv, mul_comm] using hdu.unique hd1

/-- Pointwise density bridge between the `α`-stable subordinator density and the inverse
`α`-stable density: for `0 < α < 1`, `u > 0`, and `x > 0`,
`stableSubDensity (2 * α) u x = (α * u / x) * inverseStableDensity α x u`. -/
theorem stableSubDensity_eq_mul_inverseStableDensity {α u x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu : 0 < u) (hx : 0 < x) :
    stableSubDensity (2 * α) u x = (α * u / x) * inverseStableDensity α x u := by
  rw [stableSubDensity_scale hα0 hα1 hu x, inverseStableDensity_of_pos hx hu.le,
    Real.rpow_neg_mul_mWright_eq_stableSubDensity hα0 hα1 hx hu,
    mul_comm (u ^ (-1 / α)) x]
  have hfac : u ^ (-1 / α) = (α * u / x) * ((x / α) * u ^ (-1 - 1 / α)) := by
    rw [sub_eq_add_neg, Real.rpow_add hu, Real.rpow_neg_one, neg_div]
    field_simp [hα0.ne', hu.ne', hx.ne']
  calc u ^ (-1 / α) * stableSubDensity (2 * α) 1 (x * u ^ (-1 / α))
      = (α * u / x) * ((x / α) * u ^ (-1 - 1 / α)) *
          stableSubDensity (2 * α) 1 (x * u ^ (-1 / α)) := by rw [hfac]
    _ = (α * u / x) * ((x / α) * u ^ (-1 - 1 / α) *
          stableSubDensity (2 * α) 1 (x * u ^ (-1 / α))) := by ring

/-- Renewal density identity for the canonical `α`-stable subordinator: for `0 < α < 1` and
`x > 0`, `∫ u in Ioi 0, stableSubDensity (2 * α) u x = x ^ (α - 1) / Real.Gamma α`. -/
theorem integral_Ioi_stableSubDensity_time {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    ∫ u in Ioi (0 : ℝ), stableSubDensity (2 * α) u x = x ^ (α - 1) / Real.Gamma α := by
  have hint_id : Integrable (fun u : ℝ ↦ u) (inverseStableMeasure α x) := by
    simpa using integrable_rpow_inverseStableMeasure hα0 hα1 hx (r := 1) (by linarith)
  rw [inverseStableMeasure_of_pos hx, integrable_withDensity_iff_integrable_smul'
      (measurable_inverseStableDensity α x).ennreal_ofReal (ae_of_all _ fun _ ↦ by simp)]
    at hint_id
  have hint_mul : Integrable (fun u : ℝ ↦ u * inverseStableDensity α x u) volume := by
    refine hint_id.congr (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (inverseStableDensity_nonneg hα0 hα1), mul_comm]
  have hmom := integral_inverseStableMeasure hα0 hα1 hx.le
  rw [inverseStableMeasure_of_pos hx, integral_withDensity_eq_integral_toReal_smul
      (measurable_inverseStableDensity α x).ennreal_ofReal (ae_of_all _ fun _ ↦ by simp)]
    at hmom
  have heq_Ioi : ∫ u in Ioi (0 : ℝ), u * inverseStableDensity α x u =
      x ^ α / Real.Gamma (α + 1) := by
    rw [← hmom, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu
    rcases lt_or_gt_of_ne hu with h | h
    · simp [h.not_gt, inverseStableDensity_of_neg_right h]
    · simp [h, ENNReal.toReal_ofReal (inverseStableDensity_nonneg hα0 hα1), smul_eq_mul,
        mul_comm]
  have hcongr : ∫ u in Ioi (0 : ℝ), stableSubDensity (2 * α) u x =
      ∫ u in Ioi (0 : ℝ), (α / x) * (u * inverseStableDensity α x u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [stableSubDensity_eq_mul_inverseStableDensity hα0 hα1 hu hx]
    ring
  rw [hcongr, integral_const_mul, heq_Ioi, Real.Gamma_add_one hα0.ne',
    Real.rpow_sub_one hx.ne']
  field_simp [hα0.ne', hx.ne', (Real.Gamma_pos_of_pos hα0).ne']

private lemma lintegral_Ioi_stableSubDensity_time {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 < x) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (stableSubDensity (2 * α) u x) =
      ENNReal.ofReal (x ^ (α - 1) / Real.Gamma α) := by
  have hint_id : Integrable (fun u : ℝ ↦ u) (inverseStableMeasure α x) := by
    simpa using integrable_rpow_inverseStableMeasure hα0 hα1 hx (r := 1) (by linarith)
  rw [inverseStableMeasure_of_pos hx, integrable_withDensity_iff_integrable_smul'
      (measurable_inverseStableDensity α x).ennreal_ofReal (ae_of_all _ fun _ ↦ by simp)]
    at hint_id
  have hint_Ioi : IntegrableOn (fun u : ℝ ↦ stableSubDensity (2 * α) u x) (Ioi 0) volume := by
    have hmul : IntegrableOn (fun u : ℝ ↦ (α / x) * (u * inverseStableDensity α x u)) (Ioi 0) :=
      (hint_id.congr (ae_of_all _ fun u ↦ by
        dsimp only
        rw [smul_eq_mul, ENNReal.toReal_ofReal (inverseStableDensity_nonneg hα0 hα1),
          mul_comm])).integrableOn.const_mul (α / x)
    refine hmul.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    rw [stableSubDensity_eq_mul_inverseStableDensity hα0 hα1 hu hx]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioi
      (ae_of_all _ fun _ ↦ stableSubDensity_nonneg _ _ _),
    integral_Ioi_stableSubDensity_time hα0 hα1 hx]

end RenewalDensity

section CovarianceFormula

private lemma inverseStableSubordinator_nonneg (α t : ℝ) (η : Measure (ℝ × ℝ)) :
    0 ≤ inverseStableSubordinator α t η := by
  rw [inverseStableSubordinator_def]
  exact firstHittingInverse_nonneg _ _ _

private lemma ofReal_mul_eq_lintegral_Ioi {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal (a * b) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
        (if u < a ∧ v < b then (1 : ℝ≥0∞) else 0) := by
  have h1 : ∀ c : ℝ, 0 ≤ c →
      ∫⁻ w in Ioi (0 : ℝ), (if w < c then (1 : ℝ≥0∞) else 0) = ENNReal.ofReal c := fun c hc ↦ by
    have heq : (fun w : ℝ ↦ (if w < c then (1 : ℝ≥0∞) else 0)) =
        (Iio c).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext w; by_cases hw : w < c <;> simp [hw]
    rw [heq, setLIntegral_indicator measurableSet_Iio, lintegral_const,
      Measure.restrict_apply_univ, Iio_inter_Ioi, Real.volume_Ioo, sub_zero, one_mul]
  have hfac : ∀ u v : ℝ, (if u < a ∧ v < b then (1 : ℝ≥0∞) else 0) =
      (if u < a then (1 : ℝ≥0∞) else 0) * (if v < b then (1 : ℝ≥0∞) else 0) := by
    intro u v; by_cases hu : u < a <;> by_cases hv : v < b <;> simp [hu, hv]
  have hfin : ∀ c : ℝ, ∀ x : ℝ, (if x < c then (1 : ℝ≥0∞) else 0) ≠ ∞ := fun c x ↦ by
    by_cases h : x < c <;> simp [h]
  simp_rw [hfac]
  conv_rhs =>
    arg 2; ext u
    rw [lintegral_const_mul' _ _ (hfin a u), h1 b hb]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, h1 a ha, ENNReal.ofReal_mul ha]

private lemma ae_lt_inverseStableSubordinator_iff {α r z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : 0 ≤ r) (hz : 0 < z) :
    ∀ᵐ η ∂(((volume.restrict (Ioi (0 : ℝ))).prod (alphaSubLevyMeasure α)).poissonLaw),
      z < inverseStableSubordinator α r η ↔ alphaSubordinator α z η ≤ r := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod (alphaSubLevyMeasure α)).poissonLaw
  have hexp := hasSubordinatorLaplaceExponent_alphaSubordinator hα0 hα1
  have hsub := hexp.isSubordinator
  have ⟨h2α0, h2α2⟩ : 0 < 2 * α ∧ 2 * α < 2 := ⟨by linarith, by linarith⟩
  have hae_ex : ∀ᵐ η ∂P, ∃ u ≥ 0, r < alphaSubordinator α u η := by
    filter_upwards [hexp.ae_tendsto_atTop ⟨1, one_pos, by simp⟩] with η hη
    obtain ⟨R, hR⟩ := (tendsto_atTop_atTop.mp hη) (r + 1)
    exact ⟨max R 0, le_max_right _ _, by linarith [hR (max R 0) (le_max_left _ _)]⟩
  have hDz_ne : ∀ᵐ η ∂P, alphaSubordinator α z η ≠ r := by
    refine ae_iff.mpr ?_
    rw [show {η | ¬alphaSubordinator α z η ≠ r} = alphaSubordinator α z ⁻¹' {r} by ext; simp,
      ← Measure.map_apply (hsub.isLevyProcess.measurable_eval hz.le) (measurableSet_singleton r),
      (hasLaw_alphaSubordinator hα0 hα1 hz.le).map_eq,
      stableSubMeasure_eq_withDensity h2α0 h2α2 hz]
    simp [withDensity_apply _ (measurableSet_singleton r)]
  filter_upwards [hae_ex, hDz_ne] with η hex hne
  constructor
  · intro hlt
    rw [inverseStableSubordinator_def] at hlt
    by_contra! hgt
    exact absurd (firstHittingInverse_le_of_lt hr hz.le hgt) (not_le_of_gt hlt)
  · intro hle
    by_contra! hE
    rw [inverseStableSubordinator_def] at hE
    have hrE := le_apply_firstHittingInverse (hsub.isLevyProcess.isCadlag η) (hsub.monotoneOn η)
      hr hex
    have hED := hsub.monotoneOn η (firstHittingInverse_nonneg _ _ _) hz.le hE
    exact hne (le_antisymm hle (hrE.trans hED))

private lemma measure_alphaSubordinator_le_and_add_le {α s t u w : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hu : 0 < u) (hw : 0 < w) :
    (((volume.restrict (Ioi (0 : ℝ))).prod (alphaSubLevyMeasure α)).poissonLaw)
      {η | alphaSubordinator α u η ≤ s ∧ alphaSubordinator α (u + w) η ≤ t} =
    ∫⁻ x in Ioc (0 : ℝ) s, ENNReal.ofReal (stableSubDensity (2 * α) u x) *
      (((volume.restrict (Ioi (0 : ℝ))).prod (alphaSubLevyMeasure α)).poissonLaw)
        {η | alphaSubordinator α w η ≤ t - x} := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod (alphaSubLevyMeasure α)).poissonLaw
  let D := alphaSubordinator α
  have hsub := isSubordinator_alphaSubordinator hα0 hα1
  have hP := hsub.isLevyProcess.isProbabilityMeasure
  have ⟨h2α0, h2α2⟩ : 0 < 2 * α ∧ 2 * α < 2 := ⟨by linarith, by linarith⟩
  have _ := isProbabilityMeasure_stableSubMeasure h2α0 h2α2 u
  have _ := isProbabilityMeasure_stableSubMeasure h2α0 h2α2 w
  have hDu_meas := hsub.isLevyProcess.measurable_eval hu.le
  have hDuw_meas := hsub.isLevyProcess.measurable_eval (add_pos hu hw).le
  have hDw_meas := hsub.isLevyProcess.measurable_eval hw.le
  have hindep : IndepFun (D u) (fun η ↦ D (u + w) η - D u η) P := by
    have h0_nn : (0 : ℝ≥0) ≤ ⟨u, hu.le⟩ := by change (0 : ℝ) ≤ u; exact hu.le
    have hu_nn : (⟨u, hu.le⟩ : ℝ≥0) ≤ ⟨u + w, (add_pos hu hw).le⟩ := by
      change u ≤ u + w; linarith
    exact hsub.isLevyProcess.hasIndepIncrements.indepFun_eval_sub (r := (0 : ℝ≥0))
      h0_nn hu_nn
      (ae_of_all _ fun η ↦ by simpa using hsub.isLevyProcess.zero_apply η)
  let f : Measure (ℝ × ℝ) → ℝ × ℝ := fun η ↦ (D u η, D (u + w) η - D u η)
  have hf_meas : Measurable f := hDu_meas.prodMk (hDuw_meas.sub hDu_meas)
  have hmap_prod : P.map f = (stableSubMeasure (2 * α) u).prod (stableSubMeasure (2 * α) w) := by
    dsimp only [f]
    have hDu_ae : AEMeasurable (D u) P := hDu_meas.aemeasurable
    have hsub_ae : AEMeasurable (fun η ↦ D (u + w) η - D u η) P :=
      (hDuw_meas.sub hDu_meas).aemeasurable
    rw [hindep.map_prod_eq_prod_map_map hDu_ae hsub_ae,
      (hasLaw_alphaSubordinator hα0 hα1 hu.le).map_eq,
      hsub.isLevyProcess.map_sub_eq hu.le (by linarith : u ≤ u + w),
      show u + w - u = w by ring, (hasLaw_alphaSubordinator hα0 hα1 hw.le).map_eq]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ s ∧ p.1 + p.2 ≤ t}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
  have hpre : {η | D u η ≤ s ∧ D (u + w) η ≤ t} = f ⁻¹' S := by
    ext η; simp [f, S, add_sub_cancel]
  have h_prod : P {η | D u η ≤ s ∧ D (u + w) η ≤ t} =
      ∫⁻ x in Iic s, stableSubMeasure (2 * α) w (Iic (t - x))
        ∂(stableSubMeasure (2 * α) u) := by
    rw [hpre, ← Measure.map_apply hf_meas hS_meas, hmap_prod, Measure.prod_apply hS_meas]
    have hsec : ∀ x : ℝ, stableSubMeasure (2 * α) w (Prod.mk x ⁻¹' S) =
        (Iic s).indicator (fun x ↦ stableSubMeasure (2 * α) w (Iic (t - x))) x := fun x ↦ by
      by_cases hx : x ≤ s
      · rw [Set.indicator_of_mem hx]
        congr 1; ext y; simp only [mem_preimage, S, mem_ofPred_eq, mem_Iic]
        exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨hx, by linarith⟩⟩
      · rw [Set.indicator_of_notMem hx]
        have hem : Prod.mk x ⁻¹' S = ∅ := by
          ext y; simp only [mem_preimage, S, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨hxs, -⟩; exact hx hxs
        simp [hem]
    simp_rw [hsec, lintegral_indicator measurableSet_Iic]
  have h_law_w : ∀ x : ℝ, stableSubMeasure (2 * α) w (Iic (t - x)) = P {η | D w η ≤ t - x} :=
    fun x ↦ by
      rw [← (hasLaw_alphaSubordinator hα0 hα1 hw.le).map_eq,
        Measure.map_apply hDw_meas measurableSet_Iic]; rfl
  have h_meas_g : Measurable (fun x : ℝ ↦ P {η | D w η ≤ t - x}) := by
    have hset : MeasurableSet {q : ℝ × Measure (ℝ × ℝ) | D w q.2 ≤ t - q.1} :=
      measurableSet_le (hDw_meas.comp measurable_snd) (measurable_const.sub measurable_fst)
    have hfn : (fun x : ℝ ↦ P {η | D w η ≤ t - x}) =
        fun x ↦ ∫⁻ η, {q : ℝ × Measure (ℝ × ℝ) | D w q.2 ≤ t - q.1}.indicator 1 (x, η) ∂P := by
      ext x
      rw [← lintegral_indicator_one (measurableSet_le hDw_meas measurable_const)]
      refine lintegral_congr fun η ↦ ?_
      by_cases h : D w η ≤ t - x <;> simp [D, h]
    rw [hfn]
    exact (measurable_const.indicator hset).lintegral_prod_right'
  rw [h_prod]
  simp_rw [h_law_w]
  rw [stableSubMeasure_eq_withDensity h2α0 h2α2 hu,
    setLIntegral_withDensity_eq_setLIntegral_mul _
      (measurable_stableSubDensity (2 * α) u).ennreal_ofReal h_meas_g measurableSet_Iic]
  rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun x ↦ ?_
  dsimp only [P, D]
  by_cases hx0 : 0 < x
  · by_cases hxs : x ≤ s <;> simp [hx0, hxs]
  · have hxs_not : ¬x ∈ Ioc (0 : ℝ) s := fun h ↦ hx0 h.1
    rw [Set.indicator_of_notMem hxs_not]
    by_cases hxs : x ≤ s
    · rw [Set.indicator_of_mem hxs]
      simp only [Pi.mul_apply,
        stableSubDensity_of_nonpos_right h2α0 h2α2 u (not_lt.mp hx0),
        ENNReal.ofReal_zero, zero_mul]
    · rw [Set.indicator_of_notMem hxs]

private lemma lintegral_Ioi_P_le_eq {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 ≤ r) :
    ∫⁻ w in Ioi (0 : ℝ),
      (((volume.restrict (Ioi (0 : ℝ))).prod (alphaSubLevyMeasure α)).poissonLaw)
        {η | alphaSubordinator α w η ≤ r} =
      ENNReal.ofReal (r ^ α / Real.Gamma (α + 1)) := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod (alphaSubLevyMeasure α)).poissonLaw
  let E := inverseStableSubordinator α
  have hP := (isSubordinator_alphaSubordinator hα0 hα1).isLevyProcess.isProbabilityMeasure
  have hEr_meas := measurable_inverseStableSubordinator hα0 hα1 r
  have hcongr : ∫⁻ w in Ioi (0 : ℝ), P {η | alphaSubordinator α w η ≤ r} =
      ∫⁻ w in Ioi (0 : ℝ), P {η | w < E r η} := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    exact measure_congr ((ae_lt_inverseStableSubordinator_iff hα0 hα1 hr hw).mono
      fun _ h ↦ h.symm)
  let A : Set (ℝ × Measure (ℝ × ℝ)) := {q | q.1 < E r q.2}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_fst (hEr_meas.comp measurable_snd)
  have hswap : ∫⁻ w in Ioi (0 : ℝ), P {η | w < E r η} =
      ∫⁻ η, (∫⁻ w in Ioi (0 : ℝ), A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, η)) ∂P := by
    symm
    have hm : Measurable (Function.uncurry fun (η : Measure (ℝ × ℝ)) (w : ℝ) ↦
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, η)) :=
      (measurable_const.indicator hA_meas).comp measurable_swap
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    rw [← lintegral_indicator_one (measurableSet_lt measurable_const hEr_meas)]
    refine lintegral_congr fun η ↦ ?_
    by_cases h : w < E r η <;> simp [A, E, h]
  have hinner : ∀ η, ∫⁻ w in Ioi (0 : ℝ), A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, η) =
      ENNReal.ofReal (E r η) := fun η ↦ by
    have heq : (fun w : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, η)) =
        (Iio (E r η)).indicator (fun _ ↦ 1) := by
      ext w; by_cases h : w < E r η <;> simp [A, h]
    rw [heq, setLIntegral_indicator measurableSet_Iio, lintegral_const,
      Measure.restrict_apply_univ, Iio_inter_Ioi, Real.volume_Ioo, sub_zero, one_mul]
  rw [hcongr, hswap]
  simp_rw [hinner]
  have hint : Integrable (E r) P := by
    have h := (hasSubordinatorLaplaceExponent_alphaSubordinator hα0
      hα1).integrable_rpow_firstHittingInverse ⟨1, one_pos, by simp⟩ r
      (p := 1) (by norm_num : (0 : ℝ) ≤ 1)
    simpa [E, inverseStableSubordinator_def, Real.rpow_one] using h
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun η ↦ inverseStableSubordinator_nonneg α r η),
    (hasLaw_inverseStableSubordinator hα0 hα1 hr).integral_eq,
    integral_inverseStableMeasure hα0 hα1 hr]

private lemma lintegral_Ioi_ofReal_mul_P_gt {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal u *
      (((volume.restrict (Ioi (0 : ℝ))).prod (alphaSubLevyMeasure α)).poissonLaw)
        {η | u < inverseStableSubordinator α s η} =
      ENNReal.ofReal ((Real.Gamma (α + 1))⁻¹ ^ 2 *
        (α * s ^ (2 * α) * ProbabilityTheory.beta α (α + 1))) := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod (alphaSubLevyMeasure α)).poissonLaw
  let E := inverseStableSubordinator α
  have hP := (isSubordinator_alphaSubordinator hα0 hα1).isLevyProcess.isProbabilityMeasure
  have hEs_meas := measurable_inverseStableSubordinator hα0 hα1 s
  let A : Set (ℝ × Measure (ℝ × ℝ)) := {q | q.1 < E s q.2}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_fst (hEs_meas.comp measurable_snd)
  have hF_meas : Measurable (fun q : ℝ × Measure (ℝ × ℝ) ↦
      A.indicator (fun p ↦ ENNReal.ofReal p.1) q) :=
    (measurable_fst.ennreal_ofReal).indicator hA_meas
  have hswap : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal u * P {η | u < E s η} =
      ∫⁻ η, (∫⁻ u in Ioi (0 : ℝ), A.indicator (fun p ↦ ENNReal.ofReal p.1) (u, η)) ∂P := by
    symm
    have hm : Measurable (Function.uncurry fun (η : Measure (ℝ × ℝ)) (u : ℝ) ↦
        A.indicator (fun p ↦ ENNReal.ofReal p.1) (u, η)) :=
      hF_meas.comp measurable_swap
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [← lintegral_indicator_one (measurableSet_lt measurable_const hEs_meas),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun η ↦ ?_
    by_cases h : u < E s η <;> simp [A, E, h]
  have hinner : ∀ η, ∫⁻ u in Ioi (0 : ℝ), A.indicator (fun p ↦ ENNReal.ofReal p.1) (u, η) =
      ENNReal.ofReal ((E s η) ^ 2 / 2) := fun η ↦ by
    have heq : (fun u : ℝ ↦ A.indicator (fun p ↦ ENNReal.ofReal p.1) (u, η)) =
        (Iio (E s η)).indicator ENNReal.ofReal := by
      ext u; by_cases h : u < E s η <;> simp [A, h]
    have hint_id : IntegrableOn (fun u : ℝ ↦ u) (Ioo 0 (E s η)) volume :=
      continuousOn_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [heq, setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal hint_id
        (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hx ↦ hx.1.le),
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le
        (inverseStableSubordinator_nonneg α s η), integral_id]
    dsimp only [E]
    ring_nf
  rw [hswap]
  simp_rw [hinner]
  have hint_sq : Integrable (fun η ↦ (E s η) ^ 2 / 2) P := by
    have h := (hasSubordinatorLaplaceExponent_alphaSubordinator hα0
      hα1).integrable_rpow_firstHittingInverse ⟨1, one_pos, by simp⟩ s (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : Integrable (fun η ↦ (E s η) ^ 2) P := by
      simpa [E, inverseStableSubordinator_def, Real.rpow_two] using h
    exact h2.div_const 2
  have hsq_eq : ∫ η, (E s η) ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂(inverseStableMeasure α s) :=
    (hasLaw_inverseStableSubordinator hα0 hα1 hs.le).integral_comp
      (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ by positivity),
    integral_div, hsq_eq, integral_sq_inverseStableMeasure hα0 hα1 hs.le]
  congr 1
  rw [ProbabilityTheory.beta, Real.Gamma_add_one hα0.ne',
    show α + (α + 1) = 2 * α + 1 by ring]
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Real.Gamma (2 * α + 1) := Real.Gamma_pos_of_pos (by linarith)
  field_simp [hα0.ne', hΓ.ne', hΓ2.ne']

/-- **Leonenko--Meerschaert--Schilling--Sikorskii (2014) covariance formula** for the canonical
inverse `α`-stable subordinator: for `0 < α < 1` and `0 < s ≤ t`,
```
covariance (inverseStableSubordinator α s) (inverseStableSubordinator α t) P_α =
  (Real.Gamma (α + 1))⁻¹ ^ 2 *
    (α * s ^ (2 * α) * ProbabilityTheory.beta α (α + 1) +
      (α * t ^ (2 * α) *
        (ProbabilityTheory.beta α (α + 1) *
          TauCeti.regularizedIncompleteBeta α (α + 1) (s / t)) - (t * s) ^ α))
```
where `P_α = ((volume.restrict (Ioi 0)).prod (alphaSubLevyMeasure α)).poissonLaw`. -/
theorem covariance_inverseStableSubordinator {α s t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs : 0 < s) (hst : s ≤ t) :
    covariance (inverseStableSubordinator α s) (inverseStableSubordinator α t)
        (((volume.restrict (Ioi (0 : ℝ))).prod (alphaSubLevyMeasure α)).poissonLaw) =
      (Real.Gamma (α + 1))⁻¹ ^ 2 *
        (α * s ^ (2 * α) * ProbabilityTheory.beta α (α + 1) +
          (α * t ^ (2 * α) *
            (ProbabilityTheory.beta α (α + 1) *
              TauCeti.regularizedIncompleteBeta α (α + 1) (s / t)) - (t * s) ^ α)) := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod (alphaSubLevyMeasure α)).poissonLaw
  let D := alphaSubordinator α
  let E := inverseStableSubordinator α
  have hexp := hasSubordinatorLaplaceExponent_alphaSubordinator hα0 hα1
  have hsub := hexp.isSubordinator
  have hP := hsub.isLevyProcess.isProbabilityMeasure
  have ht : 0 < t := hs.trans_le hst
  have h2α0 : 0 < 2 * α := by linarith
  have h2α2 : 2 * α < 2 := by linarith
  have hEs_mem : MemLp (E s) 2 P := by
    have h := hexp.memLp_firstHittingInverse ⟨1, one_pos, by simp⟩ s
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simpa [E, inverseStableSubordinator_def] using h
  have hEt_mem : MemLp (E t) 2 P := by
    have h := hexp.memLp_firstHittingInverse ⟨1, one_pos, by simp⟩ t
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simpa [E, inverseStableSubordinator_def] using h
  have hcov := covariance_eq_sub hEs_mem hEt_mem
  have hEs_int : ∫ η, E s η ∂P = s ^ α / Real.Gamma (α + 1) := by
    rw [(hasLaw_inverseStableSubordinator hα0 hα1 hs.le).integral_eq,
      integral_inverseStableMeasure hα0 hα1 hs.le]
  have hEt_int : ∫ η, E t η ∂P = t ^ α / Real.Gamma (α + 1) := by
    rw [(hasLaw_inverseStableSubordinator hα0 hα1 ht.le).integral_eq,
      integral_inverseStableMeasure hα0 hα1 ht.le]
  have hEs_meas := measurable_inverseStableSubordinator hα0 hα1 s
  have hEt_meas := measurable_inverseStableSubordinator hα0 hα1 t
  have h_prod_meas : Measurable (fun p : ℝ × ℝ ↦ P {η | p.1 < E s η ∧ p.2 < E t η}) := by
    let B : Set ((ℝ × ℝ) × Measure (ℝ × ℝ)) := {q | q.1.1 < E s q.2 ∧ q.1.2 < E t q.2}
    have hB : MeasurableSet B :=
      (measurableSet_lt (measurable_fst.comp measurable_fst) (hEs_meas.comp measurable_snd)).inter
        (measurableSet_lt (measurable_snd.comp measurable_fst) (hEt_meas.comp measurable_snd))
    have heq : (fun p : ℝ × ℝ ↦ P {η | p.1 < E s η ∧ p.2 < E t η}) =
        fun p ↦ ∫⁻ η, B.indicator 1 (p, η) ∂P := by
      ext p
      rw [show {η | p.1 < E s η ∧ p.2 < E t η} = {η | p.1 < E s η} ∩ {η | p.2 < E t η} from rfl,
        ← lintegral_indicator_one ((measurableSet_lt measurable_const hEs_meas).inter
          (measurableSet_lt measurable_const hEt_meas))]
      refine lintegral_congr fun η ↦ ?_
      by_cases h : p.1 < E s η ∧ p.2 < E t η <;> simp [B, E, h]
    rw [heq]
    exact (measurable_const.indicator hB).lintegral_prod_right'
  have h_prod_ofReal : ENNReal.ofReal (∫ η, E s η * E t η ∂P) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), P {η | u < E s η ∧ v < E t η} := by
    have hmul_int : Integrable (fun η ↦ E s η * E t η) P := hEs_mem.integrable_mul hEt_mem
    rw [ofReal_integral_eq_lintegral_ofReal hmul_int
      (ae_of_all _ fun η ↦ mul_nonneg (inverseStableSubordinator_nonneg α s η)
        (inverseStableSubordinator_nonneg α t η))]
    have hpt : (fun η ↦ ENNReal.ofReal (E s η * E t η)) = fun η ↦
        ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
          (if u < E s η ∧ v < E t η then (1 : ℝ≥0∞) else 0) :=
      funext fun η ↦ ofReal_mul_eq_lintegral_Ioi
        (inverseStableSubordinator_nonneg α s η) (inverseStableSubordinator_nonneg α t η)
    let C : Set (ℝ × ℝ × Measure (ℝ × ℝ)) := {q | q.1 < E s q.2.2 ∧ q.2.1 < E t q.2.2}
    have hC_meas : MeasurableSet C :=
      (measurableSet_lt measurable_fst (hEs_meas.comp (measurable_snd.comp measurable_snd))).inter
        (measurableSet_lt (measurable_fst.comp measurable_snd)
          (hEt_meas.comp (measurable_snd.comp measurable_snd)))
    have hinner_meas : Measurable (fun p : ℝ × Measure (ℝ × ℝ) ↦
        ∫⁻ v in Ioi (0 : ℝ), C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, v, p.2)) := by
      let C' : Set ((ℝ × Measure (ℝ × ℝ)) × ℝ) :=
        {q | q.1.1 < E s q.1.2 ∧ q.2 < E t q.1.2}
      have hC' : MeasurableSet C' :=
        (measurableSet_lt (measurable_fst.comp measurable_fst)
            (hEs_meas.comp (measurable_snd.comp measurable_fst))).inter
          (measurableSet_lt measurable_snd (hEt_meas.comp (measurable_snd.comp measurable_fst)))
      have heq : (fun p : ℝ × Measure (ℝ × ℝ) ↦
          ∫⁻ v in Ioi (0 : ℝ), C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, v, p.2)) =
          fun p ↦ ∫⁻ v in Ioi (0 : ℝ), C'.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, v) := by
        ext p; refine setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
        by_cases h : p.1 < E s p.2 ∧ v < E t p.2 <;> simp [C, C', h]
      rw [heq]
      exact (measurable_const.indicator hC').lintegral_prod_right'
    rw [hpt]
    simp_rw [show ∀ η u v, (if u < E s η ∧ v < E t η then (1 : ℝ≥0∞) else 0) =
        C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, v, η) by
      intro η u v; by_cases h : u < E s η ∧ v < E t η <;> simp [C, h]]
    have hinner_swap_meas : Measurable (Function.uncurry fun (η : Measure (ℝ × ℝ)) (u : ℝ) ↦
        ∫⁻ v in Ioi (0 : ℝ), C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, v, η)) :=
      hinner_meas.comp measurable_swap
    rw [lintegral_lintegral_swap hinner_swap_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hC_u : Measurable (Function.uncurry fun η v ↦
        C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, v, η)) :=
      (measurable_const.indicator hC_meas).comp (measurable_const.prodMk
        (measurable_snd.prodMk measurable_fst))
    rw [lintegral_lintegral_swap hC_u.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [show {η | u < E s η ∧ v < E t η} = {η | u < E s η} ∩ {η | v < E t η} from rfl,
      ← lintegral_indicator_one ((measurableSet_lt measurable_const hEs_meas).inter
        (measurableSet_lt measurable_const hEt_meas))]
    refine lintegral_congr fun η ↦ ?_
    by_cases h : u < E s η ∧ v < E t η <;> simp [C, E, h]
  have h_split : ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), P {η | u < E s η ∧ v < E t η} =
      (∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioc (0 : ℝ) u, P {η | u < E s η ∧ v < E t η}) +
      (∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi u, P {η | u < E s η ∧ v < E t η}) := by
    have hm1 : Measurable (fun u : ℝ ↦ ∫⁻ v in Ioc (0 : ℝ) u, P {η | u < E s η ∧ v < E t η}) := by
      let S1 : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ p.1}
      have heq : (fun u : ℝ ↦ ∫⁻ v in Ioc (0 : ℝ) u, P {η | u < E s η ∧ v < E t η}) =
          fun u ↦ ∫⁻ v, S1.indicator (fun p ↦ P {η | p.1 < E s η ∧ p.2 < E t η}) (u, v) := by
        ext u; rw [← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun v ↦ ?_
        by_cases h : 0 < v ∧ v ≤ u <;> simp [S1, h]
      rw [heq]
      exact (h_prod_meas.indicator ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))).lintegral_prod_right'
    have hm2 : Measurable (fun u : ℝ ↦ ∫⁻ v in Ioi u, P {η | u < E s η ∧ v < E t η}) := by
      let S2 : Set (ℝ × ℝ) := {p | p.1 < p.2}
      have heq : (fun u : ℝ ↦ ∫⁻ v in Ioi u, P {η | u < E s η ∧ v < E t η}) =
          fun u ↦ ∫⁻ v, S2.indicator (fun p ↦ P {η | p.1 < E s η ∧ p.2 < E t η}) (u, v) := by
        ext u; rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun v ↦ ?_
        by_cases h : u < v <;> simp [S2, h]
      rw [heq]
      exact (h_prod_meas.indicator (measurableSet_lt measurable_fst
        measurable_snd)).lintegral_prod_right'
    rw [← lintegral_add_left hm1]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hunion : Ioc (0 : ℝ) u ∪ Ioi u = Ioi (0 : ℝ) := by
      ext v; simp only [mem_union, mem_Ioc, mem_Ioi]; constructor
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · exact hu.trans h2
      · intro hv; rcases le_or_gt v u with hvu | huv
        · exact Or.inl ⟨hv, hvu⟩
        · exact Or.inr huv
    have hdisj : Disjoint (Ioc (0 : ℝ) u) (Ioi u) :=
      Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h1.2 h2
    rw [← hunion, lintegral_union measurableSet_Ioi hdisj]
  have h_ae_le : ∀ᵐ η ∂P, E s η ≤ E t η := by
    filter_upwards [hexp.ae_tendsto_atTop ⟨1, one_pos, by simp⟩] with η hη
    have hunb : ∀ M : ℝ, ∃ r ≥ 0, M < D r η := fun M ↦ by
      obtain ⟨R, hR⟩ := (tendsto_atTop_atTop.mp hη) (M + 1)
      exact ⟨max R 0, le_max_right _ _, by linarith [hR (max R 0) (le_max_left _ _)]⟩
    dsimp only [E]
    rw [inverseStableSubordinator_def]
    exact firstHittingInverse_mono hunb hs.le ht.le hst
  have h_term1 : (∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioc (0 : ℝ) u, P {η | u < E s η ∧ v < E t η}) =
      ENNReal.ofReal ((Real.Gamma (α + 1))⁻¹ ^ 2 *
        (α * s ^ (2 * α) * ProbabilityTheory.beta α (α + 1))) := by
    have hinner : ∀ u ∈ Ioi (0 : ℝ),
        ∫⁻ v in Ioc (0 : ℝ) u, P {η | u < E s η ∧ v < E t η} =
          ENNReal.ofReal u * P {η | u < E s η} := fun u hu ↦ by
      have hcongr : ∀ v ∈ Ioc (0 : ℝ) u, P {η | u < E s η ∧ v < E t η} = P {η | u < E s η} :=
        fun _ hv ↦ measure_congr <| h_ae_le.mono fun η hη ↦
          ⟨fun h ↦ h.1, fun h ↦ ⟨h, hv.2.trans_lt (h.trans_le hη)⟩⟩
      rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_const,
        Real.volume_Ioc, sub_zero, mul_comm]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      lintegral_Ioi_ofReal_mul_P_gt hα0 hα1 hs]
  have h_term2 : (∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi u, P {η | u < E s η ∧ v < E t η}) =
      ENNReal.ofReal ((Real.Gamma (α + 1))⁻¹ ^ 2 * (α * t ^ (2 * α) *
        (ProbabilityTheory.beta α (α + 1) *
          TauCeti.regularizedIncompleteBeta α (α + 1) (s / t)))) := by
    have hshift : ∀ u ∈ Ioi (0 : ℝ),
        ∫⁻ v in Ioi u, P {η | u < E s η ∧ v < E t η} =
          ∫⁻ w in Ioi (0 : ℝ), P {η | u < E s η ∧ u + w < E t η} := fun u _ ↦ by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_add_left_eq_self _ u,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun w ↦ ?_
      by_cases hw : 0 < w <;> simp [hw]
    have hinner_eq : ∀ u ∈ Ioi (0 : ℝ),
        ∫⁻ w in Ioi (0 : ℝ), P {η | u < E s η ∧ u + w < E t η} =
          ∫⁻ w in Ioi (0 : ℝ), ∫⁻ x in Ioc (0 : ℝ) s,
            ENNReal.ofReal (stableSubDensity (2 * α) u x) *
              P {η | D w η ≤ t - x} := fun u hu ↦ by
      refine setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
      have hcongr :
          P {η | u < E s η ∧ u + w < E t η} = P {η | D u η ≤ s ∧ D (u + w) η ≤ t} :=
        measure_congr <| ((ae_lt_inverseStableSubordinator_iff hα0 hα1 hs.le hu).and
          (ae_lt_inverseStableSubordinator_iff hα0 hα1 ht.le (add_pos hu hw))).mono
          fun η ⟨h1, h2⟩ ↦ and_congr h1 h2
      exact hcongr.trans (measure_alphaSubordinator_le_and_add_le hα0 hα1 hu hw)
    let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦ P {η | D (max p.1 0) η ≤ t - p.2}
    have hG_meas : Measurable G := by
      let B : Set ((ℝ × ℝ) × Measure (ℝ × ℝ)) := {q | D (max q.1.1 0) q.2 ≤ t - q.1.2}
      have hD_unc := hsub.isLevyProcess.measurable_uncurry
      have hB : MeasurableSet B := measurableSet_le
        (hD_unc.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
        (measurable_const.sub (measurable_snd.comp measurable_fst))
      have heq : G = fun p ↦ ∫⁻ η, B.indicator 1 (p, η) ∂P := by
        ext p
        dsimp only [G]
        rw [← lintegral_indicator_one
          (measurableSet_le (hsub.isLevyProcess.measurable_eval (le_max_right p.1 0))
            measurable_const)]
        refine lintegral_congr fun η ↦ ?_
        by_cases h : D (max p.1 0) η ≤ t - p.2 <;> simp [B, D, h]
      rw [heq]
      exact (measurable_const.indicator hB).lintegral_prod_right'
    have hswap1 : ∀ u : ℝ,
        ∫⁻ w in Ioi (0 : ℝ), ∫⁻ x in Ioc (0 : ℝ) s,
          ENNReal.ofReal (stableSubDensity (2 * α) u x) * G (w, x) =
        ∫⁻ x in Ioc (0 : ℝ) s,
          ENNReal.ofReal (stableSubDensity (2 * α) u x) * ∫⁻ w in Ioi (0 : ℝ), G (w, x) := by
      intro u
      have hu_meas : Measurable (Function.uncurry fun w x : ℝ ↦
          ENNReal.ofReal (stableSubDensity (2 * α) u x) * G (w, x)) :=
        ((measurable_stableSubDensity (2 * α) u).comp measurable_snd).ennreal_ofReal.mul hG_meas
      rw [lintegral_lintegral_swap hu_meas.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      have hm_w : Measurable (fun w : ℝ ↦ G (w, x)) :=
        hG_meas.comp (show Measurable (fun w : ℝ ↦ (w, x)) by fun_prop)
      rw [lintegral_const_mul _ hm_w]
    have hmeas_G_int : Measurable (fun x : ℝ ↦ ∫⁻ w in Ioi (0 : ℝ), G (w, x)) :=
      hG_meas.lintegral_prod_left'
    have hswap2 :
        ∫⁻ u in Ioi (0 : ℝ), ∫⁻ x in Ioc (0 : ℝ) s,
          ENNReal.ofReal (stableSubDensity (2 * α) u x) * ∫⁻ w in Ioi (0 : ℝ), G (w, x) =
        ∫⁻ x in Ioc (0 : ℝ) s,
          (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (stableSubDensity (2 * α) u x)) *
            ∫⁻ w in Ioi (0 : ℝ), G (w, x) := by
      have hm : Measurable (Function.uncurry fun u x : ℝ ↦
          ENNReal.ofReal (stableSubDensity (2 * α) u x) * ∫⁻ w in Ioi (0 : ℝ), G (w, x)) :=
        ((measurable_uncurry_stableSubDensity h2α0 h2α2).ennreal_ofReal).mul
          (hmeas_G_int.comp measurable_snd)
      rw [lintegral_lintegral_swap hm.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      have hm_u : Measurable (fun u : ℝ ↦ ENNReal.ofReal (stableSubDensity (2 * α) u x)) :=
        ((measurable_uncurry_stableSubDensity h2α0 h2α2).comp
          (show Measurable (fun u : ℝ ↦ (u, x)) by fun_prop)).ennreal_ofReal
      rw [lintegral_mul_const _ hm_u]
    have hrewrite :
        ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi u, P {η | u < E s η ∧ v < E t η} =
        ∫⁻ x in Ioc (0 : ℝ) s,
          (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (stableSubDensity (2 * α) u x)) *
            ∫⁻ w in Ioi (0 : ℝ), G (w, x) := by
      rw [setLIntegral_congr_fun measurableSet_Ioi hshift,
        setLIntegral_congr_fun measurableSet_Ioi hinner_eq]
      have hG_eq : ∫⁻ u in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ), ∫⁻ x in Ioc (0 : ℝ) s,
          ENNReal.ofReal (stableSubDensity (2 * α) u x) * P {η | D w η ≤ t - x} =
          ∫⁻ u in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ), ∫⁻ x in Ioc (0 : ℝ) s,
            ENNReal.ofReal (stableSubDensity (2 * α) u x) * G (w, x) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦
          setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦
            setLIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
        simp [G, max_eq_left hw.le]
      rw [hG_eq]
      simp_rw [hswap1]
      exact hswap2
    have heval_x : ∀ x ∈ Ioc (0 : ℝ) s,
        (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (stableSubDensity (2 * α) u x)) *
          (∫⁻ w in Ioi (0 : ℝ), G (w, x)) =
        ENNReal.ofReal ((Real.Gamma α * Real.Gamma (α + 1))⁻¹ * (x ^ (α - 1) * (t - x) ^ α)) := by
      intro x hx
      have hG_w : ∫⁻ w in Ioi (0 : ℝ), G (w, x) =
          ∫⁻ w in Ioi (0 : ℝ), P {η | D w η ≤ t - x} :=
        setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by simp [G, max_eq_left hw.le]
      rw [lintegral_Ioi_stableSubDensity_time hα0 hα1 hx.1, hG_w,
        lintegral_Ioi_P_le_eq hα0 hα1 (sub_nonneg.mpr (hx.2.trans hst)),
        ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hx.1.le _)
          (Real.Gamma_pos_of_pos hα0).le)]
      congr 1; ring
    have hst_mem : s / t ∈ Icc (0 : ℝ) 1 :=
      ⟨(div_pos hs ht).le, (div_le_one ht).mpr hst⟩
    have hint_beta : IntervalIntegrable (fun z : ℝ ↦ z ^ (α - 1) * (1 - z) ^ α) volume
        0 (s / t) := by
      simpa only [add_sub_cancel_right] using
        TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hα0 (by linarith : 0 < α + 1)
          ⟨le_rfl, zero_le_one⟩ hst_mem
    have hint_x : IntegrableOn (fun x : ℝ ↦
        (Real.Gamma α * Real.Gamma (α + 1))⁻¹ * (x ^ (α - 1) * (t - x) ^ α))
        (Ioc 0 s) volume := by
      have hsc := (hint_beta.comp_mul_left (c := t⁻¹)).const_mul
        ((Real.Gamma α * Real.Gamma (α + 1))⁻¹ * t ^ (2 * α - 1))
      have hb1 : (0 : ℝ) / t⁻¹ = 0 := zero_div _
      have hb2 : (s / t) / t⁻¹ = s := by field_simp [ht.ne']
      rw [hb1, hb2, intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le] at hsc
      refine hsc.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
      have h1x : 1 - t⁻¹ * x = (t - x) / t := by field_simp [ht.ne']
      dsimp only
      rw [h1x, Real.mul_rpow (inv_pos.mpr ht).le hx.1.le,
        Real.div_rpow (sub_nonneg.mpr (hx.2.trans hst)) ht.le,
        Real.inv_rpow ht.le, div_eq_mul_inv]
      have hpow : t ^ (2 * α - 1) * (t ^ (α - 1))⁻¹ * (t ^ α)⁻¹ = 1 := by
        rw [← Real.rpow_neg ht.le, ← Real.rpow_neg ht.le, ← Real.rpow_add ht,
          ← Real.rpow_add ht, show 2 * α - 1 + -(α - 1) + -α = 0 by ring, Real.rpow_zero]
      linear_combination (Real.Gamma α * Real.Gamma (α + 1))⁻¹ * x ^ (α - 1) * (t - x) ^ α *
        hpow
    have heq_beta : ∫ x in (0 : ℝ)..s, x ^ (α - 1) * (t - x) ^ α =
        t ^ (2 * α) * (ProbabilityTheory.beta α (α + 1) *
          TauCeti.regularizedIncompleteBeta α (α + 1) (s / t)) := by
      have hcov := intervalIntegral.integral_comp_mul_left
        (fun z : ℝ ↦ z ^ (α - 1) * (1 - z) ^ α) (inv_ne_zero ht.ne') (a := 0) (b := s)
      simp only [mul_zero, inv_inv, smul_eq_mul, inv_mul_eq_div] at hcov
      have hpull : ∫ x in (0 : ℝ)..s, x ^ (α - 1) * (t - x) ^ α =
          t ^ (2 * α - 1) * ∫ x in (0 : ℝ)..s, (x / t) ^ (α - 1) * (1 - x / t) ^ α := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le hs.le] at hx
        have h1x : 1 - x / t = (t - x) / t := by field_simp [ht.ne']
        rw [h1x, Real.div_rpow hx.1 ht.le, Real.div_rpow (sub_nonneg.mpr (hx.2.trans hst)) ht.le,
          div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg ht.le, ← Real.rpow_neg ht.le]
        have hpow : t ^ (2 * α - 1) * t ^ (-(α - 1)) * t ^ (-α) = 1 := by
          rw [← Real.rpow_add ht, ← Real.rpow_add ht,
            show 2 * α - 1 + -(α - 1) + -α = 0 by ring, Real.rpow_zero]
        calc x ^ (α - 1) * (t - x) ^ α
            = x ^ (α - 1) * (t - x) ^ α * 1 := (mul_one _).symm
          _ = x ^ (α - 1) * (t - x) ^ α * (t ^ (2 * α - 1) * t ^ (-(α - 1)) * t ^ (-α)) := by
              rw [hpow]
          _ = t ^ (2 * α - 1) * (x ^ (α - 1) * t ^ (-(α - 1)) *
                ((t - x) ^ α * t ^ (-α))) := by ring
      have hreg := TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hα0
        (by linarith : 0 < α + 1) hst_mem
      have hbetapos : 0 < ProbabilityTheory.beta α (α + 1) :=
        ProbabilityTheory.beta_pos hα0 (by linarith)
      have hreg_mul : ProbabilityTheory.beta α (α + 1) *
          TauCeti.regularizedIncompleteBeta α (α + 1) (s / t) =
          ∫ z in (0 : ℝ)..(s / t), z ^ (α - 1) * (1 - z) ^ α := by
        rw [hreg, mul_div_cancel₀ _ hbetapos.ne']; simp only [add_sub_cancel_right]
      rw [hpull, hcov, hreg_mul, ← mul_assoc, ← Real.rpow_add_one ht.ne', sub_add_cancel]
    rw [hrewrite, setLIntegral_congr_fun measurableSet_Ioc heval_x,
      ← ofReal_integral_eq_lintegral_ofReal hint_x (ae_restrict_of_forall_mem measurableSet_Ioc
        fun x hx ↦ mul_nonneg (inv_nonneg.mpr (mul_nonneg (Real.Gamma_pos_of_pos hα0).le
          (Real.Gamma_pos_of_pos (by linarith)).le))
          (mul_nonneg (Real.rpow_nonneg hx.1.le _)
            (Real.rpow_nonneg (sub_nonneg.mpr (hx.2.trans hst)) _))),
      integral_const_mul, ← intervalIntegral.integral_of_le hs.le, heq_beta,
      Real.Gamma_add_one hα0.ne']
    congr 1; field_simp [hα0.ne']
  have h_eq_ofReal : ENNReal.ofReal (∫ η, E s η * E t η ∂P) =
      ENNReal.ofReal ((Real.Gamma (α + 1))⁻¹ ^ 2 *
        (α * s ^ (2 * α) * ProbabilityTheory.beta α (α + 1) +
          α * t ^ (2 * α) * (ProbabilityTheory.beta α (α + 1) *
            TauCeti.regularizedIncompleteBeta α (α + 1) (s / t)))) := by
    rw [h_prod_ofReal, h_split, h_term1, h_term2, ← ENNReal.ofReal_add
      (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hs.le _))
        (ProbabilityTheory.beta_pos hα0 (by linarith)).le))
      (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg ht.le _))
        (mul_nonneg (ProbabilityTheory.beta_pos hα0 (by linarith)).le
          (TauCeti.regularizedIncompleteBeta_nonneg _ _ _))))]
    congr 1; ring
  have h_nn_rhs : 0 ≤ (Real.Gamma (α + 1))⁻¹ ^ 2 *
      (α * s ^ (2 * α) * ProbabilityTheory.beta α (α + 1) +
        α * t ^ (2 * α) * (ProbabilityTheory.beta α (α + 1) *
          TauCeti.regularizedIncompleteBeta α (α + 1) (s / t))) :=
    mul_nonneg (sq_nonneg _) (add_nonneg
      (mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hs.le _))
        (ProbabilityTheory.beta_pos hα0 (by linarith)).le)
      (mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg ht.le _))
        (mul_nonneg (ProbabilityTheory.beta_pos hα0 (by linarith)).le
          (TauCeti.regularizedIncompleteBeta_nonneg _ _ _))))
  have h_prod_eq := (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun η ↦ mul_nonneg (inverseStableSubordinator_nonneg α s η)
      (inverseStableSubordinator_nonneg α t η)) h_nn_rhs).mp h_eq_ofReal
  change covariance (E s) (E t) P = _
  rw [hcov]
  change (∫ η, E s η * E t η ∂P) - (∫ η, E s η ∂P) * (∫ η, E t η ∂P) = _
  rw [h_prod_eq, hEs_int, hEt_int, div_mul_div_comm, ← Real.mul_rpow hs.le ht.le, mul_comm s t]
  ring

end CovarianceFormula

section Asymptotics

private lemma abs_one_sub_rpow_sub_one_add_le {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |(1 - u) ^ α - 1 + α * u| ≤ α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) * u ^ 2 := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp
  let h : ℝ → ℝ := fun x ↦ (1 - x) ^ (α - 1)
  let h' : ℝ → ℝ := fun x ↦ (1 - α) * (1 - x) ^ (α - 2)
  let g : ℝ → ℝ := fun x ↦ (1 - x) ^ α - 1 + α * x
  let g' : ℝ → ℝ := fun x ↦ α * (1 - h x)
  have hh_deriv : ∀ x ∈ Ico (0 : ℝ) (1 / 2), HasDerivAt h (h' x) x := fun x hx ↦ by
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
    refine ((Real.hasDerivAt_rpow_const (Or.inl h1x.ne') (p := α - 1)).comp x hd1).congr_deriv ?_
    rw [show α - 1 - 1 = α - 2 by ring]; dsimp only [h']; ring
  have hg_deriv : ∀ x ∈ Ico (0 : ℝ) (1 / 2), HasDerivAt g (g' x) x := fun x hx ↦ by
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
    have hd_rpow := (Real.hasDerivAt_rpow_const (Or.inl h1x.ne') (p := α)).comp x hd1
    refine (((hd_rpow.sub_const 1).add ((hasDerivAt_id x).const_mul α))).congr_deriv ?_
    dsimp only [g', h]; ring
  have hh_bound : ∀ y ∈ Ioc (0 : ℝ) (1 / 2),
      |h y - 1| ≤ (1 - α) * (1 / 2 : ℝ) ^ (α - 2) * y := fun y hy ↦ by
    have hcont : ContinuousOn h (Icc 0 y) :=
      ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl (by linarith [hx.2, hy.2])
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope h h' hy.1 hcont
      (fun x hx ↦ hh_deriv x ⟨hx.1.le, hx.2.trans_le hy.2⟩)
    have h0 : h 0 = 1 := by simp [h]
    rw [h0, sub_zero, eq_div_iff hy.1.ne'] at hξ_eq
    have hξ_pos : 0 ≤ h' ξ :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith [hξ_mem.2, hy.2]) _)
    have hpow : (1 - ξ) ^ (α - 2) ≤ (1 / 2 : ℝ) ^ (α - 2) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hξ_mem.2, hy.2]) (by linarith)
    calc |h y - 1| = |h' ξ * y| := by rw [hξ_eq]
      _ = h' ξ * y := abs_of_nonneg (mul_nonneg hξ_pos hy.1.le)
      _ ≤ (1 - α) * (1 / 2 : ℝ) ^ (α - 2) * y :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (by linarith)) hy.1.le
  have hg_cont : ContinuousOn g (Icc 0 u) := by
    have hcr : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ α) (Icc 0 u) :=
      ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl (by linarith [hx.2, hu1])
    exact (hcr.sub continuousOn_const).add (continuousOn_const.mul continuousOn_id)
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_hasDerivAt_eq_slope g g' hu_pos hg_cont
    (fun x hx ↦ hg_deriv x ⟨hx.1.le, hx.2.trans_le hu1⟩)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, eq_div_iff hu_pos.ne'] at hη_eq
  have hη_bound := hh_bound η ⟨hη_mem.1, hη_mem.2.le.trans hu1⟩
  calc |g u| = |g' η * u| := by rw [hη_eq]
    _ = α * |h η - 1| * u := by
        dsimp only [g']
        rw [abs_mul, abs_mul, abs_of_pos hα0, abs_of_pos hu_pos, abs_sub_comm]
    _ ≤ α * ((1 - α) * (1 / 2 : ℝ) ^ (α - 2) * η) * u :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hη_bound hα0.le) hu_pos.le
    _ ≤ α * ((1 - α) * (1 / 2 : ℝ) ^ (α - 2) * u) * u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hη_mem.2.le (by positivity)) hα0.le) hu_pos.le
    _ = α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) * u ^ 2 := by ring

/-- Second-order `t ^ (α - 1)` asymptotic coefficient of the covariance tail:
for `0 < α < 1` and `s > 0`,
`t ^ (1 - α) * (α * t ^ (2 * α) * (beta α (α + 1) * regularizedIncompleteBeta α (α + 1) (s / t))`
`- (t * s) ^ α)` converges to `-(α ^ 2 * s ^ (α + 1) / (α + 1))` as `t → ∞`. -/
theorem tendsto_rpow_mul_incompleteBeta_sub_atTop {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs : 0 < s) :
    Tendsto (fun t : ℝ ↦ t ^ (1 - α) * (α * t ^ (2 * α) *
      (ProbabilityTheory.beta α (α + 1) *
        TauCeti.regularizedIncompleteBeta α (α + 1) (s / t)) - (t * s) ^ α))
      atTop (𝓝 (-(α ^ 2 * s ^ (α + 1) / (α + 1)))) := by
  let L : ℝ := -(α ^ 2 * s ^ (α + 1) / (α + 1))
  let C : ℝ := α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2)
  let M : ℝ := α * C * s ^ (α + 2) / (α + 2)
  let rem : ℝ → ℝ := fun t ↦
    t ^ (1 - α) * (α * t ^ (2 * α) * (ProbabilityTheory.beta α (α + 1) *
      TauCeti.regularizedIncompleteBeta α (α + 1) (s / t)) - (t * s) ^ α) - L
  have hC0 : 0 ≤ C := by positivity
  have hM0 : 0 ≤ M := by positivity
  have hrem_bound : ∀ᶠ t : ℝ in atTop, ‖rem t‖ ≤ M * t⁻¹ := by
    refine eventually_atTop.mpr ⟨2 * s, fun t ht_ge ↦ ?_⟩
    have ht : 0 < t := by linarith
    have hst0 : 0 ≤ s / t := (div_pos hs ht).le
    have hst_half : s / t ≤ 1 / 2 := (div_le_iff₀ ht).mpr (by linarith)
    have hst_mem : s / t ∈ Icc (0 : ℝ) 1 := ⟨hst0, hst_half.trans (by norm_num)⟩
    have hreg := TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hα0 (by linarith : 0 < α + 1)
      hst_mem
    have hbetapos : 0 < ProbabilityTheory.beta α (α + 1) :=
      ProbabilityTheory.beta_pos hα0 (by linarith)
    have hbeta_int : ProbabilityTheory.beta α (α + 1) *
        TauCeti.regularizedIncompleteBeta α (α + 1) (s / t) =
        ∫ z in (0 : ℝ)..(s / t), z ^ (α - 1) * (1 - z) ^ α := by
      rw [hreg, mul_div_cancel₀ _ hbetapos.ne']; simp only [add_sub_cancel_right]
    have hint_beta : IntervalIntegrable (fun z : ℝ ↦ z ^ (α - 1) * (1 - z) ^ α) volume
        0 (s / t) := by
      simpa only [add_sub_cancel_right] using
        TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hα0 (by linarith : 0 < α + 1)
          ⟨le_rfl, zero_le_one⟩ hst_mem
    have hint_pow : IntervalIntegrable (fun z : ℝ ↦ z ^ (α - 1)) volume 0 (s / t) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hint_lin : IntervalIntegrable (fun z : ℝ ↦ (-α) * z ^ α) volume 0 (s / t) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (-α)
    have hint_rem_g : IntervalIntegrable (fun z : ℝ ↦ C * z ^ (α + 1)) volume 0 (s / t) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C
    have hpow_int : ∫ z in (0 : ℝ)..(s / t), z ^ (α - 1) = (s / t) ^ α / α := by
      rw [integral_rpow (Or.inl (by linarith)), show α - 1 + 1 = α by ring,
        Real.zero_rpow hα0.ne', sub_zero]
    have hlin_int : ∫ z in (0 : ℝ)..(s / t), (-α) * z ^ α =
        (-α) * ((s / t) ^ (α + 1) / (α + 1)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith)]
      simp
    have hts : (t * s) ^ α = α * t ^ (2 * α) * ((s / t) ^ α / α) := by
      rw [Real.mul_rpow ht.le hs.le, Real.div_rpow hs.le ht.le]
      simp only [div_eq_mul_inv]
      rw [← Real.rpow_neg ht.le]
      have hpow_t : t ^ (2 * α) * t ^ (-α) = t ^ α := by
        rw [← Real.rpow_add ht, show 2 * α + -α = α by ring]
      calc t ^ α * s ^ α
          = t ^ (2 * α) * t ^ (-α) * s ^ α := by rw [hpow_t]
        _ = α * t ^ (2 * α) * (s ^ α * t ^ (-α) * α⁻¹) := by field_simp [hα0.ne']
    have hL_eq : L = t ^ (1 - α) * (α * t ^ (2 * α) *
        ∫ z in (0 : ℝ)..(s / t), (-α) * z ^ α) := by
      rw [hlin_int, Real.div_rpow hs.le ht.le]
      simp only [div_eq_mul_inv]
      rw [← Real.rpow_neg ht.le]
      have hpow_t : t ^ (1 - α) * t ^ (2 * α) * t ^ (-(α + 1)) = 1 := by
        rw [← Real.rpow_add ht, ← Real.rpow_add ht,
          show 1 - α + 2 * α + -(α + 1) = 0 by ring, Real.rpow_zero]
      calc L = -(α ^ 2 * s ^ (α + 1) / (α + 1)) := rfl
        _ = -(α ^ 2 * s ^ (α + 1) / (α + 1)) *
              (t ^ (1 - α) * t ^ (2 * α) * t ^ (-(α + 1))) := by rw [hpow_t, mul_one]
        _ = t ^ (1 - α) * (α * t ^ (2 * α) *
              (-α * (s ^ (α + 1) * t ^ (-(α + 1)) * (α + 1)⁻¹))) := by ring
    have hsplit_fn : ∀ z ∈ uIcc (0 : ℝ) (s / t),
        z ^ (α - 1) * (1 - z) ^ α - z ^ (α - 1) =
          (-α) * z ^ α + z ^ (α - 1) * ((1 - z) ^ α - 1 + α * z) := fun z hz ↦ by
      rw [uIcc_of_le hst0] at hz
      rcases hz.1.eq_or_lt with rfl | hz0
      · simp [Real.zero_rpow hα0.ne']
      · have hzx : z ^ (α - 1) * z = z ^ α := by
          rw [← Real.rpow_add_one hz0.ne', sub_add_cancel]
        linear_combination -α * hzx
    have hrem_expr : rem t = t ^ (1 - α) * (α * t ^ (2 * α) *
        ∫ z in (0 : ℝ)..(s / t), z ^ (α - 1) * ((1 - z) ^ α - 1 + α * z)) := by
      dsimp only [rem]
      rw [hbeta_int, hts, ← hpow_int, ← mul_sub,
        ← intervalIntegral.integral_sub hint_beta hint_pow,
        intervalIntegral.integral_congr hsplit_fn,
        intervalIntegral.integral_add hint_lin ((hint_beta.sub hint_pow).sub hint_lin |>.congr
          fun z hz ↦ by
          have := hsplit_fn z (uIoc_subset_uIcc hz)
          linarith)]
      rw [hL_eq]
      ring
    have hnorm_le : ‖∫ z in (0 : ℝ)..(s / t), z ^ (α - 1) * ((1 - z) ^ α - 1 + α * z)‖ ≤
        ∫ z in (0 : ℝ)..(s / t), C * z ^ (α + 1) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hst0 ?_ hint_rem_g
      refine ae_of_all _ fun z hz ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hz.1.le _)]
      have hle := abs_one_sub_rpow_sub_one_add_le hα0 hα1 hz.1.le (hz.2.trans hst_half)
      calc z ^ (α - 1) * |(1 - z) ^ α - 1 + α * z|
          ≤ z ^ (α - 1) * (C * z ^ 2) :=
            mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hz.1.le _)
        _ = C * z ^ (α + 1) := by
            rw [← Real.rpow_natCast z 2, show ((2 : ℕ) : ℝ) = 2 by norm_num, mul_left_comm,
              ← Real.rpow_add hz.1, show α - 1 + 2 = α + 1 by ring]
    have hg_int : ∫ z in (0 : ℝ)..(s / t), C * z ^ (α + 1) =
        C * ((s / t) ^ (α + 2) / (α + 2)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith)]
      simp [show α + 1 + 1 = α + 2 by ring]
    rw [hrem_expr, norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
      Real.norm_of_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg ht.le _))]
    calc t ^ (1 - α) * (α * t ^ (2 * α) *
          ‖∫ z in (0 : ℝ)..(s / t), z ^ (α - 1) * ((1 - z) ^ α - 1 + α * z)‖)
        ≤ t ^ (1 - α) * (α * t ^ (2 * α) * (C * ((s / t) ^ (α + 2) / (α + 2)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hnorm_le.trans_eq hg_int)
              (mul_nonneg hα0.le (Real.rpow_nonneg ht.le _))) (Real.rpow_nonneg ht.le _)
      _ = M * t⁻¹ := by
          rw [Real.div_rpow hs.le ht.le]
          simp only [div_eq_mul_inv]
          rw [← Real.rpow_neg ht.le]
          have hpow_t : t ^ (1 - α) * t ^ (2 * α) * t ^ (-(α + 2)) = t⁻¹ := by
            rw [← Real.rpow_add ht, ← Real.rpow_add ht,
              show 1 - α + 2 * α + -(α + 2) = -1 by ring, Real.rpow_neg_one]
          calc t ^ (1 - α) * (α * t ^ (2 * α) *
                  (C * (s ^ (α + 2) * t ^ (-(α + 2)) * (α + 2)⁻¹)))
              = (α * C * s ^ (α + 2) / (α + 2)) *
                  (t ^ (1 - α) * t ^ (2 * α) * t ^ (-(α + 2))) := by ring
            _ = M * t⁻¹ := by rw [hpow_t]
  have hrem_zero : Tendsto rem atTop (𝓝 0) :=
    squeeze_zero_norm' hrem_bound (by simpa using tendsto_inv_atTop_zero.const_mul M)
  simpa [rem] using hrem_zero.add_const L

/-- Long-time covariance limit of the canonical inverse `α`-stable subordinator: for
`0 < α < 1` and `s > 0`,
`cov(E_s, E_t) → s ^ (2 * α) / Real.Gamma (2 * α + 1)` as `t → ∞`. -/
theorem tendsto_covariance_inverseStableSubordinator_atTop {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs : 0 < s) :
    Tendsto
      (fun t : ℝ ↦ covariance (inverseStableSubordinator α s) (inverseStableSubordinator α t)
        (((volume.restrict (Ioi (0 : ℝ))).prod (alphaSubLevyMeasure α)).poissonLaw))
      atTop (𝓝 (s ^ (2 * α) / Real.Gamma (2 * α + 1))) := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod (alphaSubLevyMeasure α)).poissonLaw
  let A : ℝ := s ^ (2 * α) / Real.Gamma (2 * α + 1)
  let tail : ℝ → ℝ := fun t ↦ α * t ^ (2 * α) *
    (ProbabilityTheory.beta α (α + 1) * TauCeti.regularizedIncompleteBeta α (α + 1) (s / t)) -
    (t * s) ^ α
  have hA : (Real.Gamma (α + 1))⁻¹ ^ 2 *
      (α * s ^ (2 * α) * ProbabilityTheory.beta α (α + 1)) = A := by
    dsimp only [A]
    rw [ProbabilityTheory.beta, Real.Gamma_add_one hα0.ne',
      show α + (α + 1) = 2 * α + 1 by ring]
    have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hΓ2 : 0 < Real.Gamma (2 * α + 1) := Real.Gamma_pos_of_pos (by linarith)
    field_simp [hα0.ne', hΓ.ne', hΓ2.ne']
  have htail_zero : Tendsto tail atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t ^ (-(1 - α))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have h2 := tendsto_rpow_mul_incompleteBeta_sub_atTop hα0 hα1 hs
    have hprod := h1.mul h2
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    refine eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
    have ht0 : 0 < t := by linarith
    dsimp only [tail]
    rw [← mul_assoc, ← Real.rpow_add ht0, show -(1 - α) + (1 - α) = 0 by ring,
      Real.rpow_zero, one_mul]
  have hlim : Tendsto (fun t : ℝ ↦ A + (Real.Gamma (α + 1))⁻¹ ^ 2 * tail t) atTop (𝓝 A) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := A)).add (htail_zero.const_mul ((Real.Gamma (α + 1))⁻¹ ^ 2))
  refine hlim.congr' ?_
  refine eventually_atTop.mpr ⟨s, fun t hst ↦ ?_⟩
  dsimp only
  rw [covariance_inverseStableSubordinator hα0 hα1 hs hst, mul_add, hA]

end Asymptotics

section NonInfinitelyDivisible

/-- For `0 < α < 1` and `t > 0`, the inverse `α`-stable marginal measure
`inverseStableMeasure α t` is not infinitely divisible, because its complex moment generating
function `z ↦ E_α(z * t ^ α)` has a zero in `ℂ`. -/
theorem not_isInfinitelyDivisible_inverseStableMeasure {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) :
    ¬ IsInfinitelyDivisible (inverseStableMeasure α t) := by
  have hint : ∀ r : ℝ, 0 < r →
      Integrable (fun u : ℝ ↦ Real.exp (r * |u|)) (inverseStableMeasure α t) :=
    fun r _ ↦ integrable_exp_abs_inverseStableMeasure hα0 hα1 r
  obtain ⟨w₀, hw₀⟩ := Complex.exists_mittagLefflerOne_eq_zero_of_pos_lt_one hα0 hα1
  have htα : ((t ^ α : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht α).ne'
  refine not_isInfinitelyDivisible_of_complex_mgf_eq_zero hint ⟨w₀ / ((t ^ α : ℝ) : ℂ), ?_⟩
  rw [integral_cexp_mul_inverseStableMeasure hα0 hα1 ht.le, div_mul_cancel₀ _ htα, hw₀]

/-- Boundary witness at `t ≤ 0`: `inverseStableMeasure α t = Measure.dirac 0` is infinitely
divisible. -/
theorem isInfinitelyDivisible_inverseStableMeasure_of_nonpos {α t : ℝ} (ht : t ≤ 0) :
    IsInfinitelyDivisible (inverseStableMeasure α t) := by
  rw [inverseStableMeasure_of_nonpos ht]
  exact isInfinitelyDivisible_dirac_zero

end NonInfinitelyDivisible

end PaperLib.ProbabilityTheory
