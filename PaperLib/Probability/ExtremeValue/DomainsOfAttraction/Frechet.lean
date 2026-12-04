module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Basic
public import Mathlib.Probability.Distributions.Pareto

import PaperLib.Probability.ExtremeValue.ThresholdExcess
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Gnedenko's Fréchet Domain-of-Attraction Theorem and Pareto Specialization

Regular-variation and canonical upper-quantile characterizations of the Fréchet maximum domain of
attraction `InMaxDomainOfAttraction μ (frechetMeasure α)` (`0 < α`), together with the explicit
Pareto specialization `paretoMeasure x₀ α`.

## Main declarations

* `ProbabilityTheory.inMaxDomainOfAttraction_frechetMeasure_iff_generalizedExtremeValueMeasure`,
  `ProbabilityTheory.tfae_inMaxDomainOfAttraction_frechetMeasure`,
  `ProbabilityTheory.inMaxDomainOfAttraction_frechetMeasure_iff_isRegularlyVarying`,
  `ProbabilityTheory.inMaxDomainOfAttraction_frechetMeasure_iff_quantile`: Gnedenko's three-way
  TFAE and pairwise characterizations of the Fréchet domain of attraction.
* `ProbabilityTheory.survivalFun_paretoMeasure_of_le`,
  `ProbabilityTheory.rightEndpoint_paretoMeasure`,
  `ProbabilityTheory.inMaxDomainOfAttractionAlong_paretoMeasure`,
  `ProbabilityTheory.inMaxDomainOfAttraction_paretoMeasure`: survival formula, infinite right
  endpoint, and Fréchet attraction of Pareto laws.
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability

namespace ProbabilityTheory

/-! ### 1. Gnedenko's Fréchet Domain-of-Attraction Theorem -/

/-- For `0 < α`, `0 < s`, and `m : ℝ`, `InMaxDomainOfAttraction μ (frechetMeasure α)` is equivalent
to `InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure m s α⁻¹)`. -/
theorem inMaxDomainOfAttraction_frechetMeasure_iff_generalizedExtremeValueMeasure (μ : Measure ℝ)
    {α s : ℝ} (hα : 0 < α) (hs : 0 < s) (m : ℝ) :
    InMaxDomainOfAttraction μ (frechetMeasure α) ↔
      InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure m s α⁻¹) := by
  rw [frechetMeasure_of_pos hα,
    inMaxDomainOfAttraction_generalizedExtremeValueMeasure_iff μ (inv_pos.mpr hα) 1 α⁻¹,
    inMaxDomainOfAttraction_generalizedExtremeValueMeasure_iff μ hs m α⁻¹]

private theorem tendsto_pot_scale_orbit {α r : ℝ} (hα : 0 < α) (hr_pos : 0 < r)
    {σ : ℝ → ℝ} (hσ : ∀ u : ℝ, 0 < σ u)
    (hc_r : Tendsto (fun u ↦ σ (u + σ u * (r * α)) / σ u) atTop (𝓝 (1 + r))) :
    ∃ seq : ℕ → ℝ, (∀ k, 1 ≤ seq k) ∧ (∀ k, seq (k + 1) = seq k + σ (seq k) * (r * α)) ∧
      Tendsto seq atTop atTop ∧ Tendsto (fun k ↦ σ (seq k) / seq k) atTop (𝓝 α⁻¹) := by
  have hξ_pos : 0 < α⁻¹ := inv_pos.mpr hα
  have hrα_pos : 0 < r * α := mul_pos hr_pos hα
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp <| (eventually_ge_atTop (1 : ℝ)).and
    (hc_r.eventually (Ioi_mem_nhds (by linarith : 1 + r / 2 < 1 + r)))
  let seq : ℕ → ℝ := fun k ↦ Nat.rec U₀ (fun _ v ↦ v + σ v * (r * α)) k
  have hstep_def (k : ℕ) : seq (k + 1) = seq k + σ (seq k) * (r * α) := rfl
  have hseq (k : ℕ) : 1 ≤ seq k ∧ U₀ ≤ seq k ∧ (1 + r / 2) ^ k * σ U₀ ≤ σ (seq k) := by
    induction k with
    | zero => exact ⟨(hU₀ U₀ le_rfl).1, le_rfl, by simp [seq]⟩
    | succ k ih =>
      obtain ⟨h1, hge, hlo⟩ := ih; have hc_gt := (hU₀ (seq k) hge).2
      have hstep_nn : 0 ≤ σ (seq k) * (r * α) := mul_nonneg (hσ _).le hrα_pos.le
      rw [hstep_def]; refine ⟨by linarith, by linarith, ?_⟩
      calc (1 + r / 2) ^ (k + 1) * σ U₀ = (1 + r / 2) * ((1 + r / 2) ^ k * σ U₀) := by ring
        _ ≤ (1 + r / 2) * σ (seq k) := mul_le_mul_of_nonneg_left hlo (by linarith)
        _ ≤ σ (seq k + σ (seq k) * (r * α)) := ((lt_div_iff₀ (hσ _)).mp hc_gt).le
  have hσ_top : Tendsto (fun k ↦ σ (seq k)) atTop atTop := tendsto_atTop_mono (fun k ↦ (hseq k).2.2)
    ((tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 1 + r / 2)).atTop_mul_const (hσ U₀))
  have hseq_top : Tendsto seq atTop atTop := (tendsto_add_atTop_iff_nat 2).mp <| tendsto_atTop_mono
    (fun k ↦ by
      dsimp only [Function.comp_apply]; rw [hstep_def (k + 1)]; linarith [(hseq (k + 1)).1])
    ((hσ_top.atTop_mul_const hrα_pos).comp (tendsto_add_atTop_nat 1))
  refine ⟨seq, fun k ↦ (hseq k).1, hstep_def, hseq_top, Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_⟩
  let η : ℝ := r * α * (δ / 2)
  have hη_pos : 0 < η := by positivity
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((hc_r.comp hseq_top).eventually
    (Ioo_mem_nhds (by linarith : 1 + r - η < 1 + r) (by linarith : 1 + r < 1 + r + η)))
  have htel (m : ℕ) : (α⁻¹ - δ / 2) * (seq (K + m) - seq K) ≤ σ (seq (K + m)) - σ (seq K) ∧
      σ (seq (K + m)) - σ (seq K) ≤ (α⁻¹ + δ / 2) * (seq (K + m) - seq K) := by
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨hlo_K, hhi_K⟩ := hK (K + m) (by omega)
      dsimp only [Function.comp_apply] at hlo_K hhi_K; rw [← Nat.add_assoc, hstep_def (K + m)]
      have hlo_s : (α⁻¹ - δ / 2) * (σ (seq (K + m)) * (r * α)) ≤
          σ (seq (K + m) + σ (seq (K + m)) * (r * α)) - σ (seq (K + m)) := by
        have := (lt_div_iff₀ (hσ (seq (K + m)))).mp hlo_K
        linarith [show (1 + r - η) * σ (seq (K + m)) - σ (seq (K + m)) =
          (α⁻¹ - δ / 2) * (σ (seq (K + m)) * (r * α)) by dsimp [η]; field_simp [hα.ne']; ring]
      have hhi_s : σ (seq (K + m) + σ (seq (K + m)) * (r * α)) - σ (seq (K + m)) ≤
          (α⁻¹ + δ / 2) * (σ (seq (K + m)) * (r * α)) := by
        have := (div_lt_iff₀ (hσ (seq (K + m)))).mp hhi_K
        linarith [show (1 + r + η) * σ (seq (K + m)) - σ (seq (K + m)) =
          (α⁻¹ + δ / 2) * (σ (seq (K + m)) * (r * α)) by dsimp [η]; field_simp [hα.ne']; ring]
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  filter_upwards [eventually_ge_atTop K, (tendsto_const_nhds.div_atTop hseq_top).eventually
    (Iio_mem_nhds (half_pos hδ) : _ ∈ 𝓝 ((0 : ℝ) : ℝ))] with k hk
    (herr : (|σ (seq K)| + (α⁻¹ + δ / 2) * seq K) / seq k < δ / 2)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsk_pos : 0 < seq (K + m) := lt_of_lt_of_le zero_lt_one (hseq (K + m)).1
  have hK_pos : 0 < seq K := lt_of_lt_of_le zero_lt_one (hseq K).1
  obtain ⟨h1, h2⟩ := htel m; have herr' := (div_lt_iff₀ hsk_pos).mp herr
  have hdiv1 : α⁻¹ - δ < σ (seq (K + m)) / seq (K + m) := by
    rw [lt_div_iff₀ hsk_pos]
    linarith [neg_abs_le (σ (seq K)), mul_pos hξ_pos hK_pos, mul_pos (half_pos hδ) hK_pos]
  have hdiv2 : σ (seq (K + m)) / seq (K + m) < α⁻¹ + δ := by
    rw [div_lt_iff₀ hsk_pos]
    linarith [le_abs_self (σ (seq K)), mul_pos (by positivity : 0 < α⁻¹ + δ / 2) hK_pos]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private theorem tendsto_pot_scale_div_id {μ : Measure ℝ} {α : ℝ} (hα : 0 < α)
    (htop : rightEndpoint μ = ⊤) {σ : ℝ → ℝ} (hσ : ∀ u : ℝ, 0 < σ u)
    (hpt : ∀ y ≥ 0, Tendsto (fun u ↦ survivalFun μ (u + σ u * y) / survivalFun μ u) atTop
      (𝓝 (1 - cdf (generalizedParetoMeasure 1 α⁻¹) y)))
    (hunif : ∀ ε > 0, ∀ᶠ u in atTop, ∀ y ≥ 0,
      |survivalFun μ (u + σ u * y) / survivalFun μ u -
        (1 - cdf (generalizedParetoMeasure 1 α⁻¹) y)| < ε)
    (horbit : ∀ r > 0, ∃ seq : ℕ → ℝ, (∀ k, 1 ≤ seq k) ∧
      (∀ k, seq (k + 1) = seq k + σ (seq k) * (r * α)) ∧
      Tendsto seq atTop atTop ∧ Tendsto (fun k ↦ σ (seq k) / seq k) atTop (𝓝 α⁻¹)) :
    Tendsto (fun u ↦ σ u / u) atTop (𝓝 α⁻¹) := by
  have hξ_pos : 0 < α⁻¹ := inv_pos.mpr hα
  have hS_pos (t : ℝ) : 0 < survivalFun μ t :=
    survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop t)
  let f_lo : ℝ → ℝ := fun r ↦ (1 - r) / ((1 + 3 * r) * α)
  let f_hi : ℝ → ℝ := fun r ↦ (1 + 6 * r) / ((1 - r) * α)
  have hlo0 : f_lo 0 = α⁻¹ := by dsimp [f_lo]; field_simp [hα.ne']; ring
  have hhi0 : f_hi 0 = α⁻¹ := by dsimp [f_hi]; field_simp [hα.ne']; ring
  have hclo : ContinuousAt f_lo 0 := by dsimp [f_lo]; fun_prop (disch := positivity)
  have hchi : ContinuousAt f_hi 0 := by dsimp [f_hi]; fun_prop (disch := positivity)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp <|
    (hclo.eventually (Ioi_mem_nhds (by rw [hlo0]; linarith : α⁻¹ - ε < f_lo 0))).and
    (hchi.eventually (Iio_mem_nhds (by rw [hhi0]; linarith : f_hi 0 < α⁻¹ + ε)))
  obtain ⟨r, hr_pos, hr_le, hr_δ⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ r < δ :=
    ⟨min (δ / 2) (1 / 4), lt_min (half_pos hδ) (by norm_num), min_le_right _ _,
      (min_le_left _ _).trans_lt (half_lt_self hδ)⟩
  obtain ⟨hflo_gt, hfhi_lt⟩ := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_δ)
  obtain ⟨seq, hseq1, hstep, hseq_top, hrat⟩ := horbit r hr_pos
  let X : ℕ → ℝ := fun k ↦ seq (k + 1) + σ (seq (k + 1)) * α
  have hlim_α := hpt α hα.le
  rw [one_sub_cdf_generalizedParetoMeasure_eq_rpow hξ_pos.ne' hα.le (by positivity),
    inv_mul_cancel₀ hα.ne', show -1 / α⁻¹ = -α by field_simp [hα.ne'],
    show (1 : ℝ) + 1 = 2 by norm_num] at hlim_α
  have hlim_r := hpt (r * α) (mul_pos hr_pos hα).le
  rw [one_sub_cdf_generalizedParetoMeasure_eq_rpow hξ_pos.ne' (mul_pos hr_pos hα).le
      (by positivity),
    show 1 + α⁻¹ * (r * α) = 1 + r by field_simp [hα.ne'],
    show -1 / α⁻¹ = -α by field_simp [hα.ne']] at hlim_r
  have hSX_k : Tendsto (fun k ↦ survivalFun μ (X k) / survivalFun μ (seq k)) atTop
      (𝓝 ((2 + 2 * r) ^ (-α))) := by
    have hp := (hlim_α.comp (hseq_top.comp (tendsto_add_atTop_nat 1))).mul (hlim_r.comp hseq_top)
    rw [← Real.mul_rpow zero_le_two (by positivity), show 2 * (1 + r) = 2 + 2 * r by ring] at hp
    refine hp.congr fun k ↦ ?_
    dsimp only [Function.comp_apply, X]; rw [← hstep k]; field_simp [(hS_pos (seq (k + 1))).ne']
  have hSX_k1 : Tendsto (fun k ↦ survivalFun μ (X k) / survivalFun μ (seq (k + 1))) atTop
      (𝓝 ((2 : ℝ) ^ (-α))) := hlim_α.comp (hseq_top.comp (tendsto_add_atTop_nat 1))
  have hlo_pow : (2 + 3 * r) ^ (-α) < (2 + 2 * r) ^ (-α) :=
    Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (neg_neg_of_pos hα)
  have hhi_pow : (2 : ℝ) ^ (-α) < (2 - r) ^ (-α) :=
    Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) (neg_neg_of_pos hα)
  let d₁ : ℝ := ((2 + 2 * r) ^ (-α) - (2 + 3 * r) ^ (-α)) / 3
  let d₂ : ℝ := ((2 - r) ^ (-α) - (2 : ℝ) ^ (-α)) / 3
  obtain ⟨η_p, hη_p_pos, hη_lo, hη_hi⟩ : ∃ η_p : ℝ, 0 < η_p ∧
      (2 + 3 * r) ^ (-α) + η_p < (2 + 2 * r) ^ (-α) ∧ (2 : ℝ) ^ (-α) < (2 - r) ^ (-α) - η_p :=
    ⟨min d₁ d₂, lt_min (by dsimp [d₁]; linarith) (by dsimp [d₂]; linarith),
      by have := min_le_left d₁ d₂; dsimp [d₁] at this; linarith,
      by have := min_le_right d₁ d₂; dsimp [d₂] at this; linarith⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp <|
    (hSX_k.eventually (Ioi_mem_nhds hη_lo)).and <|
    (hSX_k1.eventually (Iio_mem_nhds hη_hi)).and <|
    (hrat.eventually (Iio_mem_nhds (by nlinarith : α⁻¹ < 2 * α⁻¹))).and
    ((hrat.comp (tendsto_add_atTop_nat 1)).eventually (Ioo_mem_nhds
      (by nlinarith : (1 - r) * α⁻¹ < α⁻¹) (by nlinarith : α⁻¹ < (1 + r) * α⁻¹)))
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp (hunif η_p hη_p_pos)
  obtain ⟨U, hU_k, hU_1⟩ : ∃ U : ℝ, seq K ≤ U ∧ U₁ ≤ U :=
    ⟨max (seq K) U₁, le_max_left _ _, le_max_right _ _⟩
  refine eventually_atTop.mpr ⟨U, fun u hu ↦ ?_⟩
  have hex : ∃ k : ℕ, K ≤ k ∧ u < seq (k + 1) := by
    obtain ⟨k, hk1, hk2⟩ := ((eventually_ge_atTop K).and
      ((hseq_top.comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop u))).exists
    exact ⟨k, hk1, hk2⟩
  classical
  let k : ℕ := Nat.find hex
  have hk_ge : K ≤ k := (Nat.find_spec hex).1
  have hu_lt : u < seq (k + 1) := (Nat.find_spec hex).2
  have hu_ge : seq k ≤ u := by
    rcases eq_or_lt_of_le hk_ge with heq | hgt
    · rw [← heq]; exact hU_k.trans hu
    · by_contra! hlt
      exact Nat.find_min hex (Nat.sub_one_lt_of_lt hgt) ⟨Nat.le_sub_one_of_lt hgt, by
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]⟩
  obtain ⟨hSX_lo, hSX_hi, hrk_hi, hrk1_lo, hrk1_hi⟩ := hK k hk_ge
  have hrk1_lo' : (1 - r) * α⁻¹ < σ (seq (k + 1)) / seq (k + 1) := hrk1_lo
  have hrk1_hi' : σ (seq (k + 1)) / seq (k + 1) < (1 + r) * α⁻¹ := hrk1_hi
  have hu_pos : 0 < u := (lt_of_lt_of_le zero_lt_one (hseq1 k)).trans_le hu_ge
  have hsk_pos : 0 < seq k := lt_of_lt_of_le zero_lt_one (hseq1 k)
  have hsk1_pos : 0 < seq (k + 1) := lt_of_lt_of_le zero_lt_one (hseq1 (k + 1))
  let zu : ℝ := (X k - u) / σ u
  have hXk_gt : u < X k := by dsimp [X]; linarith [mul_pos (hσ (seq (k + 1))) hα]
  have hzu_pos : 0 < zu := div_pos (sub_pos.mpr hXk_gt) (hσ u)
  have hu_zu : u + σ u * zu = X k := by dsimp [zu]; field_simp [(hσ u).ne']; ring
  have hclose := hU₁ u (hU_1.trans hu) zu hzu_pos.le
  rw [hu_zu, one_sub_cdf_generalizedParetoMeasure_eq_rpow hξ_pos.ne' hzu_pos.le (by positivity),
    show -1 / α⁻¹ = -α by field_simp [hα.ne'], abs_lt] at hclose
  have hSu_lo := div_le_div_of_nonneg_left (survivalFun_nonneg μ (X k)) (hS_pos u)
    (antitone_survivalFun μ hu_ge)
  have hSu_hi := div_le_div_of_nonneg_left (survivalFun_nonneg μ (X k)) (hS_pos (seq (k + 1)))
    (antitone_survivalFun μ hu_lt.le)
  have hzu_hi : 1 + α⁻¹ * zu < 2 + 3 * r := by
    by_contra! hge
    linarith [hclose.1, Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith : -α ≤ 0)]
  have hzu_lo : 2 - r < 1 + α⁻¹ * zu := by
    by_contra! hle
    linarith [hclose.2, Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith : -α ≤ 0)]
  have hzu_lt : zu < (1 + 3 * r) * α := by
    have := mul_lt_mul_of_pos_left (by linarith : α⁻¹ * zu < 1 + 3 * r) hα
    rwa [mul_inv_cancel_left₀ hα.ne', mul_comm] at this
  have hzu_gt : (1 - r) * α < zu := by
    have := mul_lt_mul_of_pos_left (by linarith : 1 - r < α⁻¹ * zu) hα
    rwa [mul_inv_cancel_left₀ hα.ne', mul_comm] at this
  have hXk_lo : (1 - r) * u < X k - u := by
    have h1 := mul_lt_mul_of_pos_right ((lt_div_iff₀ hsk1_pos).mp hrk1_lo') hα
    rw [show (1 - r) * α⁻¹ * seq (k + 1) * α = (1 - r) * seq (k + 1) by field_simp [hα.ne']]
      at h1
    dsimp only [X]; linarith [mul_lt_mul_of_pos_left hu_lt (by linarith : 0 < 2 - r)]
  have hXk_hi : X k - u < (1 + 6 * r) * u := by
    have h1 := mul_lt_mul_of_pos_right ((div_lt_iff₀ hsk_pos).mp hrk_hi) (mul_pos hr_pos hα)
    rw [show 2 * α⁻¹ * seq k * (r * α) = 2 * r * seq k by field_simp [hα.ne']] at h1
    have hsk1_le : seq (k + 1) < (1 + 2 * r) * seq k := by rw [hstep]; linarith
    have h2 := mul_lt_mul_of_pos_right ((div_lt_iff₀ hsk1_pos).mp hrk1_hi') hα
    rw [show (1 + r) * α⁻¹ * seq (k + 1) * α = (1 + r) * seq (k + 1) by field_simp [hα.ne']]
      at h2
    have hX_lt : X k < (2 + r) * ((1 + 2 * r) * seq k) := by
      dsimp only [X]; linarith [mul_lt_mul_of_pos_left hsk1_le (by linarith : 0 < 2 + r)]
    have hquad : (2 + r) * (1 + 2 * r) ≤ 2 + 6 * r := by
      have : 2 * r * r ≤ r / 2 := by
        have := mul_le_mul_of_nonneg_left hr_le (mul_nonneg zero_le_two hr_pos.le); linarith
      linarith
    linarith [mul_le_mul_of_nonneg_right hquad hsk_pos.le,
      mul_le_mul_of_nonneg_left hu_ge (by positivity : 0 ≤ 2 + 6 * r)]
  have h1mr_pos : 0 < 1 - r := by linarith
  have hσ_eq : σ u = (X k - u) / zu := by dsimp [zu]; rw [div_div_cancel₀ (sub_pos.mpr hXk_gt).ne']
  have hdiv_lo : f_lo r < σ u / u := by
    rw [hσ_eq, div_div]; dsimp [f_lo]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hzu_lt hu_pos) h1mr_pos
    have h2 : (1 - r) * ((1 + 3 * r) * α * u) < (X k - u) * ((1 + 3 * r) * α) := by
      rw [show (1 - r) * ((1 + 3 * r) * α * u) = ((1 - r) * u) * ((1 + 3 * r) * α) by ring]
      exact mul_lt_mul_of_pos_right hXk_lo (by positivity)
    linarith
  have hdiv_hi : σ u / u < f_hi r := by
    rw [hσ_eq, div_div]; dsimp [f_hi]; rw [div_lt_div_iff₀ (by positivity) (mul_pos h1mr_pos hα)]
    have h1 := mul_lt_mul_of_pos_right hXk_hi (mul_pos h1mr_pos hα)
    have h2 : (1 + 6 * r) * u * ((1 - r) * α) < (1 + 6 * r) * (zu * u) := by
      rw [show (1 + 6 * r) * u * ((1 - r) * α) = (1 + 6 * r) * (((1 - r) * α) * u) by ring]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hzu_gt hu_pos) (by positivity)
    linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private theorem frechet_doa_to_rv {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α)
    (hdoa : InMaxDomainOfAttraction μ (frechetMeasure α)) :
    rightEndpoint μ = ⊤ ∧ Asymptotics.IsRegularlyVarying (survivalFun μ) (-α) := by
  have hdoa0 : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 α⁻¹) :=
    (inMaxDomainOfAttraction_frechetMeasure_iff_generalizedExtremeValueMeasure μ hα
      zero_lt_one 0).mp hdoa
  have hξ_pos : 0 < α⁻¹ := inv_pos.mpr hα
  obtain ⟨σ, hσ, hpt, hunif⟩ := exists_scale_tendsto_survivalFun_of_inMaxDomainOfAttraction hdoa0
  have htop : rightEndpoint μ = ⊤ := by
    by_contra hntop
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, rightEndpoint μ = (x₀ : EReal) := by
      have hbot := (bot_lt_rightEndpoint μ).ne'
      cases h : rightEndpoint μ with
      | bot => exact (hbot h).elim
      | coe x₀ => exact ⟨x₀, rfl⟩
      | top => exact (hntop h).elim
    have hcocy :=
      tendsto_scale_div_of_survivalFun_unif hξ_pos.ne' hσ hpt hunif hα.le (by positivity)
    rw [rightEndpointLeftFilter_of_eq_coe hx₀, inv_mul_cancel₀ hα.ne',
      show (1 : ℝ) + 1 = 2 by norm_num] at hcocy
    have hstep := tendsto_add_mul_rightEndpointLeftFilter hξ_pos.ne' hσ hpt hα.le (by positivity)
    rw [rightEndpointLeftFilter_of_eq_coe hx₀] at hstep
    obtain ⟨U, hU_open, hx₀U, hU_sub⟩ := mem_nhdsWithin.mp <|
      (hcocy.eventually (Ioi_mem_nhds (by norm_num : (3 / 2 : ℝ) < 2))).and
      (hstep.eventually self_mem_nhdsWithin)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀U
    let u₀ : ℝ := x₀ - δ / 2
    let seq : ℕ → ℝ := fun k ↦ Nat.rec u₀ (fun _ v ↦ v + σ v * α) k
    have hzero_def : seq 0 = u₀ := rfl
    have hstep_def (k : ℕ) : seq (k + 1) = seq k + σ (seq k) * α := rfl
    have hseq (k : ℕ) : u₀ ≤ seq k ∧ seq k < x₀ ∧ (3 / 2 : ℝ) ^ k * σ u₀ ≤ σ (seq k) := by
      induction k with
      | zero => rw [hzero_def]; exact ⟨le_rfl, by dsimp only [u₀]; linarith, by simp⟩
      | succ k ih =>
        obtain ⟨hge, hlt, hlo⟩ := ih
        have hmem : seq k ∈ Metric.ball x₀ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
          dsimp only [u₀] at hge; linarith
        obtain ⟨hc_gt, hnext⟩ := hU_sub ⟨hball hmem, hlt⟩; rw [hstep_def]
        refine ⟨hge.trans (le_add_of_nonneg_right (mul_nonneg (hσ _).le hα.le)), hnext, ?_⟩
        calc (3 / 2 : ℝ) ^ (k + 1) * σ u₀ = (3 / 2) * ((3 / 2 : ℝ) ^ k * σ u₀) := by ring
          _ ≤ (3 / 2) * σ (seq k) := mul_le_mul_of_nonneg_left hlo (by norm_num)
          _ ≤ σ (seq k + σ (seq k) * α) := ((lt_div_iff₀ (hσ _)).mp hc_gt).le
    obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 3 / 2)).atTop_mul_const
      (hσ u₀)).eventually (eventually_gt_atTop ((x₀ - u₀) / α))).exists
    have hnext : seq k + σ (seq k) * α < x₀ := hstep_def k ▸ (hseq (k + 1)).2.1
    linarith [(hseq k).1, (div_lt_iff₀ hα).mp (hk.trans_le (hseq k).2.2)]
  have hS_pos (t : ℝ) : 0 < survivalFun μ t :=
    survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop t)
  have horbit (r : ℝ) (hr : 0 < r) := tendsto_pot_scale_orbit hα hr hσ <| by
    have hc := tendsto_scale_div_of_survivalFun_unif hξ_pos.ne' hσ hpt hunif (mul_pos hr hα).le
      (by positivity)
    rwa [rightEndpointLeftFilter_of_eq_top htop,
      show 1 + α⁻¹ * (r * α) = 1 + r by field_simp [hα.ne']] at hc
  have hpt_top := hpt; rw [rightEndpointLeftFilter_of_eq_top htop] at hpt_top
  have hunif_top := hunif; simp_rw [rightEndpointLeftFilter_of_eq_top htop] at hunif_top
  have hscale := tendsto_pot_scale_div_id hα htop hσ hpt_top hunif_top horbit
  have hlim_gt1 {c : ℝ} (hc1 : 1 < c) :
      Tendsto (fun u ↦ survivalFun μ (c * u) / survivalFun μ u) atTop (𝓝 (c ^ (-α))) := by
    have hy : 0 < (c - 1) * α := mul_pos (sub_pos.mpr hc1) hα
    have hg : Tendsto (fun u ↦ (c - 1) * u / σ u)
        (rightEndpointLeftFilter μ) (𝓝 ((c - 1) * α)) := by
      rw [rightEndpointLeftFilter_of_eq_top htop]
      have hinv := (hscale.inv₀ hξ_pos.ne').const_mul (c - 1)
      rw [inv_inv] at hinv; exact hinv.congr fun u ↦ by rw [inv_div, mul_div_assoc]
    have hsh := tendsto_survivalFun_div_of_tendsto_div_scale hσ hunif hy hg
    rw [rightEndpointLeftFilter_of_eq_top htop,
      one_sub_cdf_generalizedParetoMeasure_eq_rpow hξ_pos.ne' hy.le (by positivity),
      show 1 + α⁻¹ * ((c - 1) * α) = c by field_simp [hα.ne']; ring,
      show -1 / α⁻¹ = -α by field_simp [hα.ne']] at hsh
    exact hsh.congr fun u ↦ by congr 2; ring
  refine ⟨htop, Asymptotics.isRegularlyVarying_iff.mpr ⟨Eventually.of_forall hS_pos, fun c hc ↦ ?_⟩⟩
  rcases lt_trichotomy 1 c with hc1 | rfl | hc1
  · exact hlim_gt1 hc1
  · rw [one_rpow]; exact tendsto_const_nhds.congr fun u ↦ by rw [one_mul, div_self (hS_pos u).ne']
  · have hcinv_gt1 : 1 < c⁻¹ := (one_lt_inv₀ hc).mpr hc1
    have hcomp := ((hlim_gt1 hcinv_gt1).comp (tendsto_id.const_mul_atTop hc)).inv₀
      (rpow_pos_of_pos (zero_lt_one.trans hcinv_gt1) _).ne'
    rw [Real.inv_rpow hc.le, inv_inv] at hcomp
    exact hcomp.congr fun u ↦ by
      dsimp only [Function.comp_apply, id_eq]; rw [inv_mul_cancel_left₀ hc.ne', inv_div]

private theorem frechet_rv_to_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 0 < α) (htop : rightEndpoint μ = ⊤)
    (hrv : Asymptotics.IsRegularlyVarying (survivalFun μ) (-α)) :
    Tendsto (fun n : ℕ ↦ μ.quantile (1 - (n : ℝ)⁻¹)) atTop atTop ∧
      ∀ x : ℝ, Tendsto (fun n : ℕ ↦ cdf μ (max (μ.quantile (1 - (n : ℝ)⁻¹)) 1 * x) ^ n) atTop
        (𝓝 (cdf (frechetMeasure α) x)) := by
  let q : ℕ → ℝ := fun n ↦ μ.quantile (1 - (n : ℝ)⁻¹)
  let a : ℕ → ℝ := fun n ↦ max (q n) 1
  have hq_top : Tendsto q atTop atTop := by
    have hE := tendsto_quantile_one_sub_inv_rightEndpoint μ
    rw [htop] at hE; exact EReal.tendsto_coe_nhds_top_iff.mp hE
  have ha_top : Tendsto a atTop atTop := tendsto_atTop_mono (fun n ↦ le_max_left (q n) 1) hq_top
  have ha_eq_q : a =ᶠ[atTop] q :=
    (hq_top.eventually (eventually_ge_atTop (1 : ℝ))).mono fun _ hn ↦ max_eq_left hn
  have hS_pos (t : ℝ) : 0 < survivalFun μ t :=
    survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop t)
  have hn_surv : Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (a n)) atTop (𝓝 1) := by
    refine tendsto_mul_survivalFun_of_quantile_bounds (Eventually.of_forall fun n ↦ hS_pos (a n))
      ha_eq_q fun c hc_pos hc1 ↦ ?_
    have hcont : ContinuousAt (fun z : ℝ ↦ z ^ (-α)) 1 := by fun_prop (disch := norm_num)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hcont.eventually
      (Iio_mem_nhds (show (fun z : ℝ ↦ z ^ (-α)) 1 < c⁻¹ by
        dsimp only; rw [one_rpow]; exact (one_lt_inv₀ hc_pos).mpr hc1)))
    obtain ⟨r, hr_pos, hr_lt1, hr_dist⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 - r < δ :=
      ⟨1 - min (δ / 2) (1 / 2), by linarith [min_le_right (δ / 2) (1 / 2)],
        by linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)],
        by linarith [min_le_left (δ / 2) (1 / 2)]⟩
    refine ⟨fun n ↦ r * a n, ?_, ((hrv.tendsto_div hr_pos).comp ha_top).eventually
      (Iio_mem_nhds (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt1)]; linarith)))⟩
    filter_upwards [ha_eq_q, hq_top.eventually (eventually_gt_atTop (0 : ℝ))] with n haq hq_pos
    rw [haq]; nlinarith
  have hy_pow {y : ℝ} (hy : 0 < y) :
      Tendsto (fun n : ℕ ↦ cdf μ (a n * y) ^ n) atTop (𝓝 (exp (-(y ^ (-α))))) := by
    rw [tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
      (Eventually.of_forall fun _ ↦ ⟨cdf_nonneg μ _, cdf_le_one μ _⟩)]
    have hprod := hn_surv.mul ((hrv.tendsto_div_mul_right hy).comp ha_top); rw [one_mul] at hprod
    refine hprod.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, a, q]
    rw [← survivalFun_def]; field_simp [(hS_pos (max (μ.quantile (1 - (n : ℝ)⁻¹)) 1)).ne']
  refine ⟨hq_top, fun x ↦ ?_⟩
  rw [cdf_frechetMeasure hα]; rcases lt_or_ge 0 x with hx | hx
  · rw [ite_eq_left hx]; exact hy_pow hx
  · rw [ite_eq_right hx.not_gt]
    refine tendsto_order.mpr ⟨fun c hc ↦ Eventually.of_forall fun n ↦
      hc.trans_le (pow_nonneg (cdf_nonneg μ _) n), fun d hd ↦ ?_⟩
    have hlim0 : Tendsto (fun y : ℝ ↦ exp (-(y ^ (-α)))) (𝓝[>] 0) (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hα)))
    obtain ⟨y, hy_pos, hy_lt⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (hlim0.eventually (Iio_mem_nhds hd))).exists
    filter_upwards [(hy_pow hy_pos).eventually (Iio_mem_nhds hy_lt)] with n hn_lt
    have han_pos : 0 < a n := lt_of_lt_of_le zero_lt_one (le_max_right (q n) 1)
    exact (pow_le_pow_left₀ (cdf_nonneg μ _)
      (monotone_cdf μ (mul_le_mul_of_nonneg_left (hx.trans hy_pos.le) han_pos.le)) n).trans_lt hn_lt

/-- **Gnedenko's Fréchet domain-of-attraction theorem** (`List.TFAE` form): for any Borel
probability measure `μ` on `ℝ` and index `0 < α`, `InMaxDomainOfAttraction μ (frechetMeasure α)`,
regular variation of `survivalFun μ` of index `-α` with `rightEndpoint μ = ⊤`, and canonical
quantile normalization `a n = max (μ.quantile (1 - (n : ℝ)⁻¹)) 1` are equivalent. -/
theorem tfae_inMaxDomainOfAttraction_frechetMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) : List.TFAE [
      InMaxDomainOfAttraction μ (frechetMeasure α),
      rightEndpoint μ = ⊤ ∧ Asymptotics.IsRegularlyVarying (survivalFun μ) (-α),
      Tendsto (fun n : ℕ ↦ μ.quantile (1 - (n : ℝ)⁻¹)) atTop atTop ∧
        ∀ x : ℝ, Tendsto (fun n : ℕ ↦ cdf μ (max (μ.quantile (1 - (n : ℝ)⁻¹)) 1 * x) ^ n) atTop
          (𝓝 (cdf (frechetMeasure α) x)) ] := by
  let _ := isProbabilityMeasure_frechetMeasure hα
  tfae_have 1 → 2
  | hdoa => frechet_doa_to_rv hα hdoa
  tfae_have 2 → 3
  | ⟨htop, hrv⟩ => frechet_rv_to_quantile hα htop hrv
  tfae_have 3 → 1
  | ⟨_, hlim⟩ => inMaxDomainOfAttraction_iff.mpr
      ⟨fun n ↦ max (μ.quantile (1 - (n : ℝ)⁻¹)) 1, fun _ ↦ 0,
       inMaxDomainOfAttractionAlong_iff.mpr ⟨inferInstance, inferInstance,
         fun _ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _),
         fun x _ ↦ by simpa only [zero_add] using hlim x⟩⟩
  tfae_finish

/-- Regular-variation characterization of `InMaxDomainOfAttraction μ (frechetMeasure α)` (`0 < α`).
-/
theorem inMaxDomainOfAttraction_frechetMeasure_iff_isRegularlyVarying (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) :
    InMaxDomainOfAttraction μ (frechetMeasure α) ↔
      rightEndpoint μ = ⊤ ∧ Asymptotics.IsRegularlyVarying (survivalFun μ) (-α) :=
  (tfae_inMaxDomainOfAttraction_frechetMeasure μ hα).out 1 2

/-- Canonical quantile characterization of `InMaxDomainOfAttraction μ (frechetMeasure α)` (`0 < α`).
-/
theorem inMaxDomainOfAttraction_frechetMeasure_iff_quantile (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) :
    InMaxDomainOfAttraction μ (frechetMeasure α) ↔
      Tendsto (fun n : ℕ ↦ μ.quantile (1 - (n : ℝ)⁻¹)) atTop atTop ∧
        ∀ x : ℝ, Tendsto (fun n : ℕ ↦ cdf μ (max (μ.quantile (1 - (n : ℝ)⁻¹)) 1 * x) ^ n) atTop
          (𝓝 (cdf (frechetMeasure α) x)) :=
  (tfae_inMaxDomainOfAttraction_frechetMeasure μ hα).out 1 3

/-! ### 2. Pareto Specialization -/

/-- Survival function of `paretoMeasure x₀ α` (`0 < x₀`, `0 < α`) on `[x₀, ∞)`: `(x₀ / x) ^ α`. -/
theorem survivalFun_paretoMeasure_of_le {x₀ α x : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) (hx : x₀ ≤ x) :
    survivalFun (paretoMeasure x₀ α) x = (x₀ / x) ^ α := by
  rw [survivalFun_def, cdf_paretoMeasure_eq hx₀ hα, ite_eq_right (not_lt.mpr hx), sub_sub_cancel]

/-- For `0 < x₀` and `0 < α`, `rightEndpoint (paretoMeasure x₀ α) = ⊤`. -/
theorem rightEndpoint_paretoMeasure {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    rightEndpoint (paretoMeasure x₀ α) = ⊤ := (rightEndpoint_eq_top_iff _).mpr fun x ↦ by
  rw [cdf_paretoMeasure_eq hx₀ hα]; split_ifs with hx
  · exact zero_lt_one
  · linarith [rpow_pos_of_pos (div_pos hx₀ (hx₀.trans_le (not_lt.mp hx))) α]

/-- Every Pareto law `paretoMeasure x₀ α` (`0 < x₀`, `0 < α`) belongs to the maximum domain of
attraction of `frechetMeasure α` along `a n = x₀ * (n : ℝ) ^ α⁻¹` and `b n = 0`. -/
theorem inMaxDomainOfAttractionAlong_paretoMeasure {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    InMaxDomainOfAttractionAlong (paretoMeasure x₀ α) (frechetMeasure α)
      (fun n : ℕ ↦ x₀ * (n : ℝ) ^ α⁻¹) 0 := by
  let _ := isProbabilityMeasure_paretoMeasure hx₀ hα
  let _ := isProbabilityMeasure_frechetMeasure hα
  refine inMaxDomainOfAttractionAlong_iff.mpr ⟨inferInstance, inferInstance,
    fun n hn ↦ mul_pos hx₀ (rpow_pos_of_pos (Nat.cast_pos.mpr hn) _), fun x _ ↦ ?_⟩
  rw [cdf_frechetMeasure hα]; rcases lt_or_ge 0 x with hx | hx
  · rw [ite_eq_left hx, tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
      (Eventually.of_forall fun _ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)]
    have hpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α⁻¹ * x) atTop atTop :=
      ((tendsto_rpow_atTop (inv_pos.mpr hα)).comp tendsto_natCast_atTop_atTop).atTop_mul_const hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      hpow_top.eventually (eventually_ge_atTop (1 : ℝ))] with n hn0 hge1
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have harg_ge : x₀ ≤ x₀ * (n : ℝ) ^ α⁻¹ * x := by
      linarith [mul_le_mul_of_nonneg_left hge1 hx₀.le]
    rw [Pi.zero_apply, zero_add, ← survivalFun_def, survivalFun_paretoMeasure_of_le hx₀ hα harg_ge,
      show x₀ / (x₀ * (n : ℝ) ^ α⁻¹ * x) = ((n : ℝ) ^ α⁻¹)⁻¹ * x⁻¹ by
        field_simp [hx₀.ne', (rpow_pos_of_pos hnR α⁻¹).ne', hx.ne'],
      Real.mul_rpow (inv_nonneg.mpr (rpow_nonneg hnR.le _)) (inv_nonneg.mpr hx.le),
      Real.inv_rpow (rpow_nonneg hnR.le _), ← Real.rpow_mul hnR.le,
      inv_mul_cancel₀ hα.ne', Real.rpow_one, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le,
      ← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul]
  · rw [ite_eq_right hx.not_gt]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn0
    have harg_le : x₀ * (n : ℝ) ^ α⁻¹ * x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx₀.le (rpow_nonneg (Nat.cast_nonneg n) _)) hx
    rw [Pi.zero_apply, zero_add, cdf_paretoMeasure_eq hx₀ hα, ite_eq_left (harg_le.trans_lt hx₀),
      zero_pow hn0.ne']

/-- Every Pareto law `paretoMeasure x₀ α` (`0 < x₀`, `0 < α`) belongs to
`InMaxDomainOfAttraction (paretoMeasure x₀ α) (frechetMeasure α)`. -/
theorem inMaxDomainOfAttraction_paretoMeasure {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    InMaxDomainOfAttraction (paretoMeasure x₀ α) (frechetMeasure α) :=
  inMaxDomainOfAttraction_iff.mpr ⟨_, _, inMaxDomainOfAttractionAlong_paretoMeasure hx₀ hα⟩

end ProbabilityTheory
