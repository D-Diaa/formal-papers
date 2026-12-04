module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Basic
public import Mathlib.Probability.Distributions.Pareto
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Frechet
import PaperLib.Probability.ExtremeValue.ThresholdExcess
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Gnedenko's Reversed Weibull Theorem, Uniform Specialization, and Separating Witnesses

Regular-variation-at-zero and canonical quantile-gap characterizations of the reversed Weibull
maximum domain of attraction `InMaxDomainOfAttraction μ (reversedWeibullMeasure α)` (`0 < α`),
continuous uniform specialization `uniformMeasure a b`, and separating non-vacuity/non-tautology
witnesses distinguishing the Fréchet and reversed Weibull regimes.

## Main declarations

* `inMaxDomainOfAttraction_reversedWeibullMeasure_iff_generalizedExtremeValueMeasure`,
  `ProbabilityTheory.tfae_inMaxDomainOfAttraction_reversedWeibullMeasure`,
  `ProbabilityTheory.inMaxDomainOfAttraction_reversedWeibullMeasure_iff_isRegularlyVaryingAtZero`,
  `ProbabilityTheory.inMaxDomainOfAttraction_reversedWeibullMeasure_iff_quantile`: Gnedenko's
  three-way TFAE and pairwise characterizations of the reversed Weibull domain of attraction.
* `ProbabilityTheory.survivalFun_uniformMeasure_sub`,
  `ProbabilityTheory.rightEndpoint_uniformMeasure`,
  `ProbabilityTheory.inMaxDomainOfAttractionAlong_uniformMeasure`,
  `ProbabilityTheory.inMaxDomainOfAttraction_uniformMeasure`: survival formula, finite right
  endpoint, and reversed Weibull attraction of continuous uniform laws.
* `ProbabilityTheory.inMaxDomainOfAttraction_paretoMeasure_and_not_reversedWeibullMeasure`,
  `ProbabilityTheory.inMaxDomainOfAttraction_uniformMeasure_and_not_frechetMeasure`: separating
  witnesses distinguishing Fréchet and reversed Weibull domains of attraction.
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability

namespace ProbabilityTheory

/-! ### 1. Gnedenko's Reversed Weibull Domain-of-Attraction Theorem -/

/-- For `0 < α`, `0 < s`, and `m : ℝ`, `InMaxDomainOfAttraction μ (reversedWeibullMeasure α)` is
equivalent to `InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure m s (-α⁻¹))`. -/
theorem inMaxDomainOfAttraction_reversedWeibullMeasure_iff_generalizedExtremeValueMeasure
    (μ : Measure ℝ) {α s : ℝ} (hα : 0 < α) (hs : 0 < s) (m : ℝ) :
    InMaxDomainOfAttraction μ (reversedWeibullMeasure α) ↔
      InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure m s (-α⁻¹)) := by
  rw [reversedWeibullMeasure_of_pos hα,
    inMaxDomainOfAttraction_generalizedExtremeValueMeasure_iff μ (inv_pos.mpr hα) (-1) (-α⁻¹),
    inMaxDomainOfAttraction_generalizedExtremeValueMeasure_iff μ hs m (-α⁻¹)]

private theorem tendsto_pot_scale_finite_endpoint {μ : Measure ℝ} {x₀ α : ℝ} (hα : 0 < α)
    (hx₀ : rightEndpoint μ = (x₀ : EReal)) {σ : ℝ → ℝ} (hσ : ∀ u : ℝ, 0 < σ u)
    (hcocy : Tendsto (fun u ↦ σ (u + σ u * (α / 2)) / σ u) (𝓝[<] x₀) (𝓝 (1 / 2)))
    (hstep : Tendsto (fun u ↦ u + σ u * (α / 2)) (𝓝[<] x₀) (𝓝[<] x₀))
    (hsurv : Tendsto (fun u ↦ survivalFun μ (u + σ u * (α / 2)) / survivalFun μ u) (𝓝[<] x₀)
      (𝓝 ((1 / 2 : ℝ) ^ α))) :
    Tendsto (fun u ↦ (x₀ - u) / σ u) (𝓝[<] x₀) (𝓝 α) := by
  let q_s : ℝ := ((1 / 2 : ℝ) ^ α + 1) / 2
  have hq_gt : (1 / 2 : ℝ) ^ α < q_s := by
    dsimp [q_s]; linarith [Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hα]
  have hq_lt1 : q_s < 1 := by
    dsimp [q_s]; linarith [Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hα]
  have hq_pos : 0 < q_s := (rpow_nonneg (by norm_num) α).trans_lt hq_gt
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨η, hη_pos, hη_le, hη_eps⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ η * (8 * α + 8) ≤ ε :=
    ⟨min (1 / 4) (ε / (8 * α + 8)), lt_min (by norm_num) (by positivity), min_le_left _ _,
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)⟩
  let M_lo : ℝ := (α / 2) / (1 / 2 + η)
  let M_hi : ℝ := (α / 2) / (1 / 2 - η)
  have hM_lo_id : (α / 2) + M_lo * (1 / 2 - η) = M_lo := by
    dsimp [M_lo]; rw [div_mul_eq_mul_div, add_div' _ _ _ (by linarith)]; congr 1; ring
  have hM_hi_id : (α / 2) + M_hi * (1 / 2 + η) = M_hi := by
    dsimp [M_hi]; rw [div_mul_eq_mul_div, add_div' _ _ _ (by linarith)]; congr 1; ring
  obtain ⟨U, hU_open, hx₀U, hU_sub⟩ := mem_nhdsWithin.mp <|
    (hcocy.eventually (Ioo_mem_nhds (by linarith : 1 / 2 - η < 1 / 2)
      (by linarith : 1 / 2 < 1 / 2 + η))).and
    ((hsurv.eventually (Iio_mem_nhds hq_gt)).and (hstep.eventually self_mem_nhdsWithin))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀U
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self x₀ hδ)] with u₀ hu₀
  let seq : ℕ → ℝ := fun k ↦ Nat.rec u₀ (fun _ v ↦ v + σ v * (α / 2)) k
  have hzero_def : seq 0 = u₀ := rfl
  have hstep_def (k : ℕ) : seq (k + 1) = seq k + σ (seq k) * (α / 2) := rfl
  have hseq (k : ℕ) : u₀ ≤ seq k ∧ seq k < x₀ ∧ σ (seq k) ≤ (1 / 2 + η) ^ k * σ u₀ ∧
      u₀ + M_lo * σ u₀ ≤ seq k + M_lo * σ (seq k) ∧
      seq k + M_hi * σ (seq k) ≤ u₀ + M_hi * σ u₀ ∧
      survivalFun μ (seq k) ≤ q_s ^ k * survivalFun μ u₀ := by
    induction k with
    | zero => rw [hzero_def]; exact ⟨le_rfl, hu₀.2, by simp, le_rfl, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨hge0, hlt0, hσ_hi, hlo_inv, hhi_inv, hS_le⟩ := ih
      obtain ⟨⟨hc_lo, hc_hi⟩, hs_lt, hnext_lt⟩ := hU_sub ⟨hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith [hu₀.1]), hlt0⟩
      have hSu := survivalFun_pos_iff_cdf_lt_one.mpr
        ((coe_lt_rightEndpoint_iff μ).mp (hx₀ ▸ EReal.coe_lt_coe_iff.mpr hlt0))
      have h1 := ((lt_div_iff₀ (hσ _)).mp hc_lo).le
      have h2 := ((div_lt_iff₀ (hσ _)).mp hc_hi).le
      have hM_lo_pos : 0 < M_lo := by dsimp [M_lo]; positivity
      have hM_hi_pos : 0 < M_hi := div_pos (half_pos hα) (by linarith)
      rw [hstep_def]
      refine ⟨hge0.trans (le_add_of_nonneg_right (mul_nonneg (hσ _).le (half_pos hα).le)),
        hnext_lt, ?_, ?_, ?_, ?_⟩
      · calc σ (seq k + σ (seq k) * (α / 2)) ≤ (1 / 2 + η) * σ (seq k) := h2
          _ ≤ (1 / 2 + η) * ((1 / 2 + η) ^ k * σ u₀) :=
              mul_le_mul_of_nonneg_left hσ_hi (by linarith)
          _ = (1 / 2 + η) ^ (k + 1) * σ u₀ := by ring
      · have := mul_le_mul_of_nonneg_left h1 hM_lo_pos.le; nlinarith [hM_lo_id]
      · have := mul_le_mul_of_nonneg_left h2 hM_hi_pos.le; nlinarith [hM_hi_id]
      · calc survivalFun μ (seq k + σ (seq k) * (α / 2)) ≤ q_s * survivalFun μ (seq k) :=
            ((div_lt_iff₀ hSu).mp hs_lt).le
          _ ≤ q_s * (q_s ^ k * survivalFun μ u₀) := mul_le_mul_of_nonneg_left hS_le hq_pos.le
          _ = q_s ^ (k + 1) * survivalFun μ u₀ := by ring
  have hseq_mono : Monotone seq := monotone_nat_of_le_succ fun k ↦ by
    rw [hstep_def]; exact le_add_of_nonneg_right (mul_nonneg (hσ _).le (half_pos hα).le)
  have hseq_bdd : BddAbove (range seq) := ⟨x₀, by rintro _ ⟨k, rfl⟩; exact (hseq k).2.1.le⟩
  have hL_eq_x₀ : iSup seq = x₀ := by
    by_contra hne
    have hSL_pos := survivalFun_pos_iff_cdf_lt_one.mpr ((coe_lt_rightEndpoint_iff μ).mp
      (hx₀ ▸ EReal.coe_lt_coe_iff.mpr (lt_of_le_of_ne (ciSup_le fun k ↦ (hseq k).2.1.le) hne)))
    obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1).mul_const
      (survivalFun μ u₀)).eventually (Iio_mem_nhds (by simpa using hSL_pos))).exists
    linarith [antitone_survivalFun μ (le_ciSup hseq_bdd k), (hseq k).2.2.2.2.2]
  have hseq_lim : Tendsto seq atTop (𝓝 x₀) := hL_eq_x₀ ▸ tendsto_atTop_ciSup hseq_mono hseq_bdd
  have hhi_x₀ : x₀ ≤ u₀ + M_hi * σ u₀ := hL_eq_x₀ ▸ ciSup_le fun k ↦ by
    linarith [(hseq k).2.2.2.2.1, mul_pos (div_pos (half_pos hα) (by linarith) : 0 < M_hi)
      (hσ (seq k))]
  have hlo_x₀ : u₀ + M_lo * σ u₀ ≤ x₀ := by
    have h0 : Tendsto (fun k : ℕ ↦ seq k + M_lo * ((1 / 2 + η) ^ k * σ u₀)) atTop (𝓝 (x₀ + 0)) :=
      hseq_lim.add (by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith)
          (by linarith : 1 / 2 + η < 1)).mul_const (σ u₀)).const_mul M_lo)
    rw [add_zero] at h0
    exact ge_of_tendsto h0 (Eventually.of_forall fun k ↦ by
      have hM_lo_pos : 0 < M_lo := by dsimp [M_lo]; positivity
      nlinarith [(hseq k).2.2.1, (hseq k).2.2.2.1])
  have hdiv_lo : M_lo ≤ (x₀ - u₀) / σ u₀ := (le_div_iff₀ (hσ u₀)).mpr (by linarith)
  have hdiv_hi : (x₀ - u₀) / σ u₀ ≤ M_hi := (div_le_iff₀ (hσ u₀)).mpr (by linarith)
  have h1 : α - ε < M_lo := by dsimp [M_lo]; rw [lt_div_iff₀ (by linarith)]; nlinarith
  have h2 : M_hi < α + ε := by dsimp [M_hi]; rw [div_lt_iff₀ (by linarith)]; nlinarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private theorem weibull_doa_to_rv {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α)
    (hdoa : InMaxDomainOfAttraction μ (reversedWeibullMeasure α)) :
    ∃ x₀ : ℝ, rightEndpoint μ = (x₀ : EReal) ∧
      Asymptotics.IsRegularlyVaryingAtZero (fun u ↦ survivalFun μ (x₀ - u)) α := by
  have hdoa0 : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 (-α⁻¹)) :=
    (inMaxDomainOfAttraction_reversedWeibullMeasure_iff_generalizedExtremeValueMeasure μ hα
      zero_lt_one 0).mp hdoa
  have hξ_neg : -α⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hα)
  have hw_half : 0 < 1 + -α⁻¹ * (α / 2) := by
    have : -α⁻¹ * (α / 2) = -1 / 2 := by field_simp [hα.ne']
    linarith
  obtain ⟨σ, hσ, hpt, hunif⟩ := exists_scale_tendsto_survivalFun_of_inMaxDomainOfAttraction hdoa0
  have hcocy :=
    tendsto_scale_div_of_survivalFun_unif hξ_neg.ne hσ hpt hunif (half_pos hα).le hw_half
  rw [show 1 + -α⁻¹ * (α / 2) = 1 / 2 by field_simp [hα.ne']; ring] at hcocy
  have hstep_end :=
    tendsto_add_mul_rightEndpointLeftFilter hξ_neg.ne hσ hpt (half_pos hα).le hw_half
  have hsurv_half := hpt (α / 2) (half_pos hα).le
  rw [one_sub_cdf_generalizedParetoMeasure_eq_rpow hξ_neg.ne (half_pos hα).le hw_half,
    show 1 + -α⁻¹ * (α / 2) = 1 / 2 by field_simp [hα.ne']; ring,
    show -1 / -α⁻¹ = α by field_simp [hα.ne']] at hsurv_half
  have hntop : rightEndpoint μ ≠ ⊤ := by
    intro htop; rw [rightEndpointLeftFilter_of_eq_top htop] at hcocy hsurv_half
    let q_s : ℝ := ((1 / 2 : ℝ) ^ α + 1) / 2
    have hq_s_gt : (1 / 2 : ℝ) ^ α < q_s := by
      dsimp [q_s]; linarith [Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hα]
    have hq_s_lt1 : q_s < 1 := by
      dsimp [q_s]; linarith [Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hα]
    have hq_s_pos : 0 < q_s := lt_of_le_of_lt (rpow_nonneg (by norm_num) α) hq_s_gt
    obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp <|
      (hcocy.eventually (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 3 / 4))).and
      (hsurv_half.eventually (Iio_mem_nhds hq_s_gt))
    let seq : ℕ → ℝ := fun k ↦ Nat.rec U₀ (fun _ v ↦ v + σ v * (α / 2)) k
    have hzero_def : seq 0 = U₀ := rfl
    have hstep_def (k : ℕ) : seq (k + 1) = seq k + σ (seq k) * (α / 2) := rfl
    have hseq (k : ℕ) : U₀ ≤ seq k ∧ seq k + 2 * α * σ (seq k) ≤ U₀ + 2 * α * σ U₀ ∧
        survivalFun μ (seq k) ≤ q_s ^ k * survivalFun μ U₀ := by
      induction k with
      | zero => rw [hzero_def]; simp
      | succ k ih =>
        obtain ⟨hge, hsum_le, hS_le⟩ := ih; obtain ⟨hc_lt, hs_lt⟩ := hU₀ (seq k) hge
        have hSu := survivalFun_pos_iff_cdf_lt_one.mpr
          ((rightEndpoint_eq_top_iff μ).mp htop (seq k))
        have hσ_step := ((div_lt_iff₀ (hσ _)).mp hc_lt).le
        rw [hstep_def]
        refine ⟨hge.trans (le_add_of_nonneg_right (mul_nonneg (hσ _).le (half_pos hα).le)),
          by nlinarith [hα], ?_⟩
        calc survivalFun μ (seq k + σ (seq k) * (α / 2)) ≤ q_s * survivalFun μ (seq k) :=
            ((div_lt_iff₀ hSu).mp hs_lt).le
          _ ≤ q_s * (q_s ^ k * survivalFun μ U₀) := mul_le_mul_of_nonneg_left hS_le hq_s_pos.le
          _ = q_s ^ (k + 1) * survivalFun μ U₀ := by ring
    let M : ℝ := U₀ + 2 * α * σ U₀
    have hSM_pos := survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop M)
    obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hq_s_pos.le hq_s_lt1).mul_const
      (survivalFun μ U₀)).eventually (Iio_mem_nhds (by simpa using hSM_pos))).exists
    linarith [(hseq k).2.2, antitone_survivalFun μ
      (by dsimp [M]; nlinarith [(hseq k).2.1, hσ (seq k), hα] : seq k ≤ M)]
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, rightEndpoint μ = (x₀ : EReal) := by
    have hbot := (bot_lt_rightEndpoint μ).ne'
    cases h : rightEndpoint μ with
    | bot => exact (hbot h).elim
    | coe x₀ => exact ⟨x₀, rfl⟩
    | top => exact (hntop h).elim
  refine ⟨x₀, hx₀, ?_⟩
  rw [rightEndpointLeftFilter_of_eq_coe hx₀] at hcocy hstep_end hsurv_half
  have hσ_scale := tendsto_pot_scale_finite_endpoint hα hx₀ hσ hcocy hstep_end hsurv_half
  have hpos_ev : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < survivalFun μ (x₀ - u) :=
    eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ survivalFun_pos_iff_cdf_lt_one.mpr
      ((coe_lt_rightEndpoint_iff μ).mp (hx₀ ▸ EReal.coe_lt_coe_iff.mpr (by linarith)))
  have hsub_tendsto : Tendsto (fun u : ℝ ↦ x₀ - u) (𝓝[>] 0) (𝓝[<] x₀) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ mem_Iio.mpr (by linarith)⟩
    have h0 := (show Continuous fun u : ℝ ↦ x₀ - u by fun_prop).tendsto 0; rw [sub_zero] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  have hlim_lt1 {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
      Tendsto (fun u ↦ survivalFun μ (x₀ - c * u) / survivalFun μ (x₀ - u))
        (𝓝[>] 0) (𝓝 (c ^ α)) := by
    have hy : 0 < (1 - c) * α := mul_pos (by linarith) hα
    have hwy : 0 < 1 + -α⁻¹ * ((1 - c) * α) :=
      (show 1 + -α⁻¹ * ((1 - c) * α) = c by field_simp [hα.ne']; ring).symm ▸ hc0
    have hg : Tendsto (fun v ↦ (1 - c) * (x₀ - v) / σ v)
        (rightEndpointLeftFilter μ) (𝓝 ((1 - c) * α)) := by
      rw [rightEndpointLeftFilter_of_eq_coe hx₀]
      simpa [mul_div_assoc] using hσ_scale.const_mul (1 - c)
    have hsh := tendsto_survivalFun_div_of_tendsto_div_scale hσ hunif hy hg
    rw [rightEndpointLeftFilter_of_eq_coe hx₀,
      one_sub_cdf_generalizedParetoMeasure_eq_rpow hξ_neg.ne hy.le hwy,
      show 1 + -α⁻¹ * ((1 - c) * α) = c by field_simp [hα.ne']; ring,
      show -1 / -α⁻¹ = α by field_simp [hα.ne']] at hsh
    exact (hsh.comp hsub_tendsto).congr fun u ↦ by dsimp only [Function.comp_apply]; congr 2; ring
  refine Asymptotics.isRegularlyVaryingAtZero_iff.mpr ⟨hpos_ev, fun c hc ↦ ?_⟩
  rcases lt_trichotomy c 1 with hc1 | rfl | hc1
  · exact hlim_lt1 hc hc1
  · rw [one_rpow]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos_ev] with u hu; rw [one_mul, div_self hu.ne']
  · have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc
    have hmul_tendsto : Tendsto (fun u : ℝ ↦ c * u) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_const_mul c).tendsto 0),
         eventually_mem_nhdsWithin.mono fun u hu ↦ mul_pos hc hu⟩
    have hcomp := ((hlim_lt1 hcinv_pos (inv_lt_one_of_one_lt₀ hc1)).comp hmul_tendsto).inv₀
      (rpow_pos_of_pos hcinv_pos α).ne'
    rw [Real.inv_rpow hc.le, inv_inv] at hcomp; refine hcomp.congr' ?_
    filter_upwards [hmul_tendsto.eventually hpos_ev] with u _
    dsimp only [Function.comp_apply]; rw [inv_mul_cancel_left₀ hc.ne', inv_div]

private theorem weibull_rv_to_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ] {x₀ α : ℝ}
    (hα : 0 < α) (hx₀ : rightEndpoint μ = (x₀ : EReal))
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (fun u ↦ survivalFun μ (x₀ - u)) α) :
    (∀ n : ℕ, 1 ≤ n → 0 < (if 2 ≤ n then x₀ - μ.quantile (1 - (n : ℝ)⁻¹) else 1)) ∧
      Tendsto (fun n : ℕ ↦ if 2 ≤ n then x₀ - μ.quantile (1 - (n : ℝ)⁻¹) else 1) atTop (𝓝[>] 0) ∧
      ∀ x : ℝ, Tendsto
        (fun n : ℕ ↦ cdf μ (x₀ + (if 2 ≤ n then x₀ - μ.quantile (1 - (n : ℝ)⁻¹) else 1) * x) ^ n)
        atTop (𝓝 (cdf (reversedWeibullMeasure α) x)) := by
  let γ : ℕ → ℝ := fun n ↦ if 2 ≤ n then x₀ - μ.quantile (1 - (n : ℝ)⁻¹) else 1
  have hS_pos_lt {y : ℝ} (hy : y < x₀) : 0 < survivalFun μ y := survivalFun_pos_iff_cdf_lt_one.mpr
    ((coe_lt_rightEndpoint_iff μ).mp (hx₀ ▸ EReal.coe_lt_coe_iff.mpr hy))
  have hS_zero_nhds : Tendsto (fun u ↦ survivalFun μ (x₀ - u)) (𝓝[>] 0) (𝓝 0) := by
    have hsub : Tendsto (fun u : ℝ ↦ x₀ - u) (𝓝[>] 0) (𝓝[<] x₀) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨?_, eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ mem_Iio.mpr (by linarith)⟩
      have h0 := (show Continuous fun u : ℝ ↦ x₀ - u by fun_prop).tendsto 0; rw [sub_zero] at h0
      exact tendsto_nhdsWithin_of_tendsto_nhds h0
    have hlim_L := (tendsto_survivalFun_nhdsLT μ x₀).comp hsub
    have hL0 : μ.real (Ici x₀) = 0 := by
      by_contra hne
      have hpos : 0 < μ.real (Ici x₀) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
      have hdiv := hlim_L.comp (show Tendsto (fun u : ℝ ↦ (1 / 2 : ℝ) * u) (𝓝[>] 0) (𝓝[>] 0) from
        tendsto_nhdsWithin_iff.mpr
          ⟨tendsto_nhdsWithin_of_tendsto_nhds
            (by simpa using (continuous_const_mul (1 / 2 : ℝ)).tendsto 0),
           eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ mem_Ioi.mpr (by linarith)⟩)
      have hrat1 := hdiv.div hlim_L hpos.ne'; rw [div_self hpos.ne'] at hrat1
      have heq := tendsto_nhds_unique hrat1 (hrv.tendsto_div (by norm_num : (0 : ℝ) < 1 / 2))
      linarith [Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hα]
    rwa [hL0] at hlim_L
  have hγ_pos (n : ℕ) : 0 < γ n := by
    dsimp [γ]; split_ifs with hn2
    · have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hp_mem : 1 - (n : ℝ)⁻¹ ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < n)],
         by linarith [inv_pos.mpr (by linarith : (0 : ℝ) < n)]⟩
      obtain ⟨u, hu_mem, hu_lt⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
        (hS_zero_nhds.eventually (Iio_mem_nhds (by positivity : 0 < (2 * (n : ℝ))⁻¹)))).exists
      have hu_pos : 0 < u := hu_mem
      have hq_le : μ.quantile (1 - (n : ℝ)⁻¹) ≤ x₀ - u :=
        (Measure.quantile_le_iff μ hp_mem.1 hp_mem.2).mpr <| by
          rw [survivalFun_def] at hu_lt
          linarith [inv_anti₀ (by linarith : (0 : ℝ) < n) (by linarith : (n : ℝ) ≤ 2 * n)]
      linarith
    · exact zero_lt_one
  have hγ_zero : Tendsto γ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hγ_pos⟩
    have hE : Tendsto (fun n : ℕ ↦ (μ.quantile (1 - (n : ℝ)⁻¹) : EReal)) atTop (𝓝 (x₀ : EReal)) :=
      hx₀ ▸ tendsto_quantile_one_sub_inv_rightEndpoint μ
    rw [EReal.tendsto_coe] at hE
    have hsub := (tendsto_const_nhds (x := x₀)).sub hE; rw [sub_self] at hsub
    exact hsub.congr' ((eventually_ge_atTop 2).mono fun _ hn ↦ (ite_eq_left hn).symm)
  have hn_surv : Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (x₀ - γ n)) atTop (𝓝 1) := by
    refine tendsto_mul_survivalFun_of_quantile_bounds
      (Eventually.of_forall fun n ↦ hS_pos_lt (by linarith [hγ_pos n]))
      ((eventually_ge_atTop 2).mono fun n hn2 ↦ by dsimp [γ]; rw [ite_eq_left hn2]; ring)
      fun c hc_pos hc1 ↦ ?_
    have hcont : ContinuousAt (fun z : ℝ ↦ z ^ α) 1 := by fun_prop (disch := norm_num)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hcont.eventually
      (Iio_mem_nhds (show (fun z : ℝ ↦ z ^ α) 1 < c⁻¹ by
        dsimp only; rw [one_rpow]; exact (one_lt_inv₀ hc_pos).mpr hc1)))
    let r : ℝ := 1 + δ / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    refine ⟨fun n ↦ x₀ - r * γ n, ?_, ((hrv.tendsto_div hr_pos).comp hγ_zero).eventually
      (Iio_mem_nhds (hball (by
        rw [Metric.mem_ball, Real.dist_eq, show r - 1 = δ / 2 by dsimp [r]; ring,
          abs_of_pos (half_pos hδ)]; linarith)))⟩
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
    have := hγ_pos n; have : γ n = x₀ - μ.quantile (1 - (n : ℝ)⁻¹) := ite_eq_left hn2
    dsimp [r]; nlinarith
  refine ⟨fun n _ ↦ hγ_pos n, hγ_zero, fun x ↦ ?_⟩; rw [cdf_reversedWeibullMeasure hα]
  rcases lt_or_ge x 0 with hx | hx
  · rw [ite_eq_left hx, tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
      (Eventually.of_forall fun _ ↦ ⟨cdf_nonneg μ _, cdf_le_one μ _⟩)]
    have hprod := hn_surv.mul ((hrv.tendsto_div (neg_pos.mpr hx)).comp hγ_zero)
    rw [one_mul] at hprod; refine hprod.congr fun n ↦ ?_
    have hSn_ne := (hS_pos_lt (by linarith [hγ_pos n] : x₀ - γ n < x₀)).ne'
    change (n : ℝ) * survivalFun μ (x₀ - γ n) *
        (survivalFun μ (x₀ - -x * γ n) / survivalFun μ (x₀ - γ n)) =
      (n : ℝ) * (1 - cdf μ (x₀ + γ n * x))
    rw [← survivalFun_def, show x₀ + γ n * x = x₀ - -x * γ n by ring]; field_simp [hSn_ne]
  · rw [ite_eq_right (not_lt.mpr hx)]; refine tendsto_const_nhds.congr fun n ↦ ?_
    have hcdf1 : cdf μ (x₀ + γ n * x) = 1 := (rightEndpoint_le_coe_iff μ).mp
      (hx₀ ▸ EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right (mul_nonneg (hγ_pos n).le hx)))
    change 1 = cdf μ (x₀ + γ n * x) ^ n; rw [hcdf1, one_pow]

/-- **Gnedenko's reversed Weibull domain-of-attraction theorem** (`List.TFAE` form): for any Borel
probability measure `μ` on `ℝ` and index `0 < α`, `InMaxDomainOfAttraction μ
(reversedWeibullMeasure α)`, regular variation at `0⁺` of `u ↦ survivalFun μ (x₀ - u)` of index `α`
at a finite `rightEndpoint μ = (x₀ : EReal)`, and canonical quantile-gap normalization are
equivalent. -/
theorem tfae_inMaxDomainOfAttraction_reversedWeibullMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) : List.TFAE [
      InMaxDomainOfAttraction μ (reversedWeibullMeasure α),
      ∃ x₀ : ℝ, rightEndpoint μ = (x₀ : EReal) ∧
        Asymptotics.IsRegularlyVaryingAtZero (fun u ↦ survivalFun μ (x₀ - u)) α,
      ∃ x₀ : ℝ, rightEndpoint μ = (x₀ : EReal) ∧
        (∀ n : ℕ, 1 ≤ n → 0 < (if 2 ≤ n then x₀ - μ.quantile (1 - (n : ℝ)⁻¹) else 1)) ∧
        Tendsto (fun n : ℕ ↦ if 2 ≤ n then x₀ - μ.quantile (1 - (n : ℝ)⁻¹) else 1) atTop (𝓝[>] 0) ∧
        ∀ x : ℝ, Tendsto (fun n : ℕ ↦ cdf μ
          (x₀ + (if 2 ≤ n then x₀ - μ.quantile (1 - (n : ℝ)⁻¹) else 1) * x) ^ n)
          atTop (𝓝 (cdf (reversedWeibullMeasure α) x)) ] := by
  let _ := isProbabilityMeasure_reversedWeibullMeasure hα
  tfae_have 1 → 2
  | hdoa => weibull_doa_to_rv hα hdoa
  tfae_have 2 → 3
  | ⟨x₀, hx₀, hrv⟩ => ⟨x₀, hx₀, weibull_rv_to_quantile hα hx₀ hrv⟩
  tfae_have 3 → 1
  | ⟨x₀, _, hγ_pos, _, hlim⟩ => inMaxDomainOfAttraction_iff.mpr
      ⟨fun n ↦ if 2 ≤ n then x₀ - μ.quantile (1 - (n : ℝ)⁻¹) else 1, fun _ ↦ x₀,
       inMaxDomainOfAttractionAlong_iff.mpr ⟨inferInstance, inferInstance,
         hγ_pos, fun x _ ↦ hlim x⟩⟩
  tfae_finish

/-- Regular-variation-at-zero characterization of
`InMaxDomainOfAttraction μ (reversedWeibullMeasure α)` (`0 < α`). -/
theorem inMaxDomainOfAttraction_reversedWeibullMeasure_iff_isRegularlyVaryingAtZero
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) :
    InMaxDomainOfAttraction μ (reversedWeibullMeasure α) ↔
      ∃ x₀ : ℝ, rightEndpoint μ = (x₀ : EReal) ∧
        Asymptotics.IsRegularlyVaryingAtZero (fun u ↦ survivalFun μ (x₀ - u)) α :=
  (tfae_inMaxDomainOfAttraction_reversedWeibullMeasure μ hα).out 1 2

/-- Canonical quantile-gap characterization of
`InMaxDomainOfAttraction μ (reversedWeibullMeasure α)` (`0 < α`). -/
theorem inMaxDomainOfAttraction_reversedWeibullMeasure_iff_quantile
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) :
    InMaxDomainOfAttraction μ (reversedWeibullMeasure α) ↔
      ∃ x₀ : ℝ, rightEndpoint μ = (x₀ : EReal) ∧
        (∀ n : ℕ, 1 ≤ n → 0 < (if 2 ≤ n then x₀ - μ.quantile (1 - (n : ℝ)⁻¹) else 1)) ∧
        Tendsto (fun n : ℕ ↦ if 2 ≤ n then x₀ - μ.quantile (1 - (n : ℝ)⁻¹) else 1) atTop (𝓝[>] 0) ∧
        ∀ x : ℝ, Tendsto (fun n : ℕ ↦ cdf μ
          (x₀ + (if 2 ≤ n then x₀ - μ.quantile (1 - (n : ℝ)⁻¹) else 1) * x) ^ n)
          atTop (𝓝 (cdf (reversedWeibullMeasure α) x)) :=
  (tfae_inMaxDomainOfAttraction_reversedWeibullMeasure μ hα).out 1 3

/-! ### 2. Continuous Uniform Specialization -/

/-- Survival function of `uniformMeasure a b` (`a < b`) at `b - u` for `u ∈ Ioo 0 (b - a)`: equals
`u / (b - a)`. -/
theorem survivalFun_uniformMeasure_sub {a b u : ℝ} (hab : a < b) (hu : u ∈ Ioo 0 (b - a)) :
    survivalFun (uniformMeasure a b) (b - u) = u / (b - a) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [survivalFun_def, cdf_uniformMeasure hab, ite_eq_right (by linarith [hu.2]),
    ite_eq_right (by linarith [hu.1])]; field_simp [hba]; ring

/-- For `a < b`, `rightEndpoint (uniformMeasure a b) = (b : EReal)`. -/
theorem rightEndpoint_uniformMeasure {a b : ℝ} (hab : a < b) :
    rightEndpoint (uniformMeasure a b) = (b : EReal) :=
  rightEndpoint_eq_coe_of_cdf
    (by rw [cdf_uniformMeasure hab, ite_eq_right (not_le.mpr hab), ite_eq_left le_rfl])
    fun x hx ↦ by
      rw [cdf_uniformMeasure hab]; split_ifs with hxa hbx
      · exact zero_lt_one
      · exact (hx.not_ge hbx).elim
      · exact (div_lt_one (sub_pos.mpr hab)).mpr (by linarith)

/-- Every continuous uniform law `uniformMeasure a b` (`a < b`) belongs to the maximum domain of
attraction of `reversedWeibullMeasure 1` along `γ n = (b - a) / (n : ℝ)` and `b n = b`. -/
theorem inMaxDomainOfAttractionAlong_uniformMeasure {a b : ℝ} (hab : a < b) :
    InMaxDomainOfAttractionAlong (uniformMeasure a b) (reversedWeibullMeasure 1)
      (fun n : ℕ ↦ (b - a) / (n : ℝ)) (fun _ ↦ b) := by
  let _ := isProbabilityMeasure_uniformMeasure hab
  let _ := isProbabilityMeasure_reversedWeibullMeasure zero_lt_one
  have hba : 0 < b - a := sub_pos.mpr hab
  refine inMaxDomainOfAttractionAlong_iff.mpr ⟨inferInstance, inferInstance,
    fun n hn ↦ div_pos hba (Nat.cast_pos.mpr hn), fun x _ ↦ ?_⟩
  rw [cdf_reversedWeibullMeasure zero_lt_one]; rcases lt_or_ge x 0 with hx | hx
  · rw [ite_eq_left hx, Real.rpow_one, tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
      (Eventually.of_forall fun _ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ⌈-x⌉₊] with n hn
    have hn_gt : -x < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil (-x)) (by exact_mod_cast hn)
    have hnR : (0 : ℝ) < n := (neg_pos.mpr hx).trans hn_gt
    have hu_mem : -((b - a) / (n : ℝ) * x) ∈ Ioo 0 (b - a) :=
      ⟨by nlinarith [div_pos hba hnR],
       (show -((b - a) / (n : ℝ) * x) = (b - a) * (-x / (n : ℝ)) by ring) ▸
         mul_lt_of_lt_one_right hba ((div_lt_one hnR).mpr hn_gt)⟩
    rw [← survivalFun_def, show b + (b - a) / (n : ℝ) * x = b - -((b - a) / (n : ℝ) * x) by ring,
      survivalFun_uniformMeasure_sub hab hu_mem]; field_simp [hba.ne', hnR.ne']
  · rw [ite_eq_right (not_lt.mpr hx)]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n _
    have hge : b ≤ b + (b - a) / (n : ℝ) * x :=
      le_add_of_nonneg_right (mul_nonneg (div_nonneg hba.le (Nat.cast_nonneg n)) hx)
    rw [cdf_uniformMeasure hab, ite_eq_right (not_le.mpr (hab.trans_le hge)), ite_eq_left hge,
      one_pow]

/-- Every continuous uniform law `uniformMeasure a b` (`a < b`) belongs to
`InMaxDomainOfAttraction (uniformMeasure a b) (reversedWeibullMeasure 1)`. -/
theorem inMaxDomainOfAttraction_uniformMeasure {a b : ℝ} (hab : a < b) :
    InMaxDomainOfAttraction (uniformMeasure a b) (reversedWeibullMeasure 1) :=
  inMaxDomainOfAttraction_iff.mpr ⟨_, _, inMaxDomainOfAttractionAlong_uniformMeasure hab⟩

/-! ### 3. Separating Non-Vacuity and Non-Tautology Witnesses -/

/-- Separating witness: for `0 < x₀`, `0 < α`, and `0 < β`, `paretoMeasure x₀ α` lies in the
maximum domain of attraction of `frechetMeasure α` and outside that of `reversedWeibullMeasure β`.
-/
theorem inMaxDomainOfAttraction_paretoMeasure_and_not_reversedWeibullMeasure {x₀ α β : ℝ}
    (hx₀ : 0 < x₀) (hα : 0 < α) (hβ : 0 < β) :
    InMaxDomainOfAttraction (paretoMeasure x₀ α) (frechetMeasure α) ∧
      ¬ InMaxDomainOfAttraction (paretoMeasure x₀ α) (reversedWeibullMeasure β) := by
  let _ := isProbabilityMeasure_paretoMeasure hx₀ hα
  refine ⟨inMaxDomainOfAttraction_paretoMeasure hx₀ hα, fun hweib ↦ ?_⟩
  obtain ⟨c, hc, _⟩ :=
    (inMaxDomainOfAttraction_reversedWeibullMeasure_iff_isRegularlyVaryingAtZero _ hβ).mp hweib
  rw [rightEndpoint_paretoMeasure hx₀ hα] at hc; exact EReal.coe_ne_top c hc.symm

/-- Separating witness: for `a < b` and `0 < α`, `uniformMeasure a b` lies in the maximum domain of
attraction of `reversedWeibullMeasure 1` and outside that of `frechetMeasure α`. -/
theorem inMaxDomainOfAttraction_uniformMeasure_and_not_frechetMeasure {a b α : ℝ} (hab : a < b)
    (hα : 0 < α) :
    InMaxDomainOfAttraction (uniformMeasure a b) (reversedWeibullMeasure 1) ∧
      ¬ InMaxDomainOfAttraction (uniformMeasure a b) (frechetMeasure α) := by
  let _ := isProbabilityMeasure_uniformMeasure hab
  refine ⟨inMaxDomainOfAttraction_uniformMeasure hab, fun hfrech ↦ ?_⟩
  obtain ⟨htop, _⟩ :=
    (inMaxDomainOfAttraction_frechetMeasure_iff_isRegularlyVarying _ hα).mp hfrech
  rw [rightEndpoint_uniformMeasure hab] at htop; exact EReal.coe_ne_top b htop

end ProbabilityTheory
