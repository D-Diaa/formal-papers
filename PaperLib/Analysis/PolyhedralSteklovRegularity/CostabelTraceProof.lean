/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale

import PaperLib.Analysis.PolyhedralSteklovRegularity.ChartLocalizationEnergy
import PaperLib.Analysis.PolyhedralSteklovRegularity.EpigraphFractionalTrace
import PaperLib.Analysis.PolyhedralSteklovRegularity.FractionalHardyInequality
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Sobolev.LipschitzDomain.Localization
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

/-!
# Costabel–Grisvard Fractional Trace Theorem on Bounded Lipschitz Domains

Completes the proof of `TauCeti.costabel_lipschitz_fractional_trace` for `0 < r < 1/2` on
bounded Lipschitz domains `Ω ⊂ ℝ × E` with `dim E ≥ 1`:

1. **Single-chart boundary Slobodeckij bound**: splits `∂Ω × ∂Ω` into the chart patch `P × P`
   (pushed forward to `E × E` via `map_snd_euclideanHausdorffMeasure_frontier_inter_le` and bounded
   by `EpigraphFractionalTrace.epigraph_fractional_trace_energy_le` and
   `ChartLocalizationEnergy.lipschitzChartLocalizeL_domainH1PlusSEnergy_le`) plus the separated
   cross-terms `P × Pᶜ`, `Pᶜ × P` (controlled by the thickening separation between `tsupport ψ`
   and `Uᶜ`).
2. **Global partition-of-unity assembly**: sums the finitely many chart traces via
   `Set.IsLipschitzDomainWith.exists_lipschitzChart_cutoffs` and Cauchy–Schwarz.
-/

public section
noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

open PaperLib

namespace TauCeti

open PolyhedralSteklovRegularity.ChartLocalizationEnergy
open PolyhedralSteklovRegularity.EpigraphFractionalTrace

section CostabelTraceMain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pushforward bound for a Slobodeckij double integral along a `1`-Lipschitz projection `π`
whose measure pushforward is bounded by `c • volume`. -/
private theorem patch_slobodeckij_pushforward_le
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    {μP : Measure X} {π : X → E} (hπ : Measurable π)
    {c : ℝ≥0∞} (hmap : μP.map π ≤ c • (volume : Measure E))
    (hdist : ∀ x y : X, ‖π x - π y‖ ≤ ‖x - y‖)
    {α : ℝ} (hα : 0 < α) {g₀ : E → ℝ} (hg₀ : Measurable g₀) :
    ∫⁻ x, (∫⁻ y, ENNReal.ofReal ((g₀ (π x) - g₀ (π y)) ^ 2 / ‖x - y‖ ^ α) ∂μP) ∂μP ≤
      c * c * ∫⁻ z₁ : E, (∫⁻ z₂ : E,
        ENNReal.ofReal (|g₀ z₁ - g₀ z₂| ^ 2 / ‖z₁ - z₂‖ ^ α) ∂volume) ∂volume := by
  let H : E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (|g₀ p.1 - g₀ p.2| ^ 2 / ‖p.1 - p.2‖ ^ α)
  have hH_meas : Measurable H := by
    have hnum : Measurable fun p : E × E ↦ |g₀ p.1 - g₀ p.2| ^ 2 :=
      (continuous_abs.measurable.comp
        ((hg₀.comp measurable_fst).sub (hg₀.comp measurable_snd))).pow_const 2
    have hden : Measurable fun p : E × E ↦ ‖p.1 - p.2‖ ^ α :=
      ((measurable_fst.sub measurable_snd).norm).pow_const α
    exact (hnum.div hden).ennreal_ofReal
  have hpt : ∀ x y : X,
      ENNReal.ofReal ((g₀ (π x) - g₀ (π y)) ^ 2 / ‖x - y‖ ^ α) ≤ H (π x, π y) := fun x y ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [sq_abs]
    by_cases heq : π x = π y
    · simp [heq]
    · have hpos : 0 < ‖π x - π y‖ := norm_pos_iff.2 (sub_ne_zero.2 heq)
      exact div_le_div_of_nonneg_left (sq_nonneg _)
        (Real.rpow_pos_of_pos hpos α)
        (Real.rpow_le_rpow hpos.le (hdist x y) hα.le)
  have hinner : ∀ x : X,
      ∫⁻ y, H (π x, π y) ∂μP ≤ c * ∫⁻ z₂ : E, H (π x, z₂) ∂volume := fun x ↦ by
    have hm : Measurable fun z₂ : E ↦ H (π x, z₂) :=
      hH_meas.comp (measurable_const.prodMk measurable_id)
    calc ∫⁻ y, H (π x, π y) ∂μP
        = ∫⁻ z₂, H (π x, z₂) ∂(μP.map π) := (lintegral_map hm hπ).symm
      _ ≤ ∫⁻ z₂, H (π x, z₂) ∂(c • (volume : Measure E)) := lintegral_mono' hmap le_rfl
      _ = c * ∫⁻ z₂, H (π x, z₂) ∂volume := (lintegral_smul_measure _ _).trans (smul_eq_mul _ _)
  calc ∫⁻ x, (∫⁻ y, ENNReal.ofReal ((g₀ (π x) - g₀ (π y)) ^ 2 / ‖x - y‖ ^ α) ∂μP) ∂μP
      ≤ ∫⁻ x, (∫⁻ y, H (π x, π y) ∂μP) ∂μP :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y
    _ ≤ ∫⁻ x, c * (∫⁻ z₂ : E, H (π x, z₂) ∂volume) ∂μP := lintegral_mono hinner
    _ = c * ∫⁻ x, (∫⁻ z₂ : E, H (π x, z₂) ∂volume) ∂μP :=
        lintegral_const_mul _ (hH_meas.lintegral_prod_right'.comp hπ)
    _ = c * ∫⁻ z₁, (∫⁻ z₂ : E, H (z₁, z₂) ∂volume) ∂(μP.map π) := by
        rw [lintegral_map hH_meas.lintegral_prod_right' hπ]
    _ ≤ c * ∫⁻ z₁, (∫⁻ z₂ : E, H (z₁, z₂) ∂volume) ∂(c • (volume : Measure E)) :=
        mul_le_mul_right (lintegral_mono' hmap le_rfl) _
    _ = c * c * ∫⁻ z₁ : E, (∫⁻ z₂ : E, H (z₁, z₂) ∂volume) ∂volume := by
        rw [lintegral_smul_measure, smul_eq_mul, mul_assoc]

/-- Off-diagonal cross-term Slobodeckij bound when `f` vanishes outside `P ∩ K_supp` and `K_supp`
is separated by distance `δ > 0` from `Uᶜ` (which contains `Pᶜ` `μ`-a.e.). -/
private theorem separated_cross_slobodeckij_le
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    {μ : Measure X} (hμ_fin : μ univ < ⊤)
    {P U K_supp : Set X} (hP : MeasurableSet P)
    (hnotU_ae : ∀ᵐ y ∂(μ.restrict Pᶜ), y ∉ U)
    {δ α : ℝ} (hδ_pos : 0 < δ) (hα_pos : 0 < α)
    (hsep : ∀ x ∈ K_supp, ∀ y : X, y ∉ U → δ ≤ ‖x - y‖)
    {f : X → ℝ} (hf_offP : ∀ x ∉ P, f x = 0) (hf_offK : ∀ x ∉ K_supp, f x = 0) :
    (∫⁻ x in P, (∫⁻ y in Pᶜ, ENNReal.ofReal ((f x - f y) ^ 2 / ‖x - y‖ ^ α) ∂μ) ∂μ) +
    (∫⁻ x in Pᶜ, (∫⁻ y in P, ENNReal.ofReal ((f x - f y) ^ 2 / ‖x - y‖ ^ α) ∂μ) ∂μ) +
    (∫⁻ x in Pᶜ, (∫⁻ y in Pᶜ, ENNReal.ofReal ((f x - f y) ^ 2 / ‖x - y‖ ^ α) ∂μ) ∂μ) ≤
      ENNReal.ofReal (2 * δ ^ (-α) * (μ univ).toReal) *
        ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ := by
  let K : X → X → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal ((f x - f y) ^ 2 / ‖x - y‖ ^ α)
  let L2 : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ
  have hcross_pt : ∀ x y : X, y ∉ U →
      ENNReal.ofReal ((f x) ^ 2 / ‖x - y‖ ^ α) ≤
        ENNReal.ofReal (δ ^ (-α)) * ENNReal.ofReal ((f x) ^ 2) := fun x y hyU ↦ by
    by_cases hxs : x ∈ K_supp
    · have hge : δ ≤ ‖x - y‖ := hsep x hxs y hyU
      have hdiv : (f x) ^ 2 / ‖x - y‖ ^ α ≤ δ ^ (-α) * (f x) ^ 2 := by
        rw [Real.rpow_neg hδ_pos.le, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos hδ_pos α)
          (Real.rpow_le_rpow hδ_pos.le hge hα_pos.le)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hδ_pos.le _)]
      exact ENNReal.ofReal_le_ofReal hdiv
    · simp [hf_offK x hxs]
  have hPPc : ∫⁻ x in P, (∫⁻ y in Pᶜ, K x y ∂μ) ∂μ ≤
      (μ univ * ENNReal.ofReal (δ ^ (-α))) * L2 := by
    have hinner : ∀ x : X, ∫⁻ y in Pᶜ, K x y ∂μ ≤
        μ univ * (ENNReal.ofReal (δ ^ (-α)) * ENNReal.ofReal ((f x) ^ 2)) := fun x ↦ by
      calc ∫⁻ y in Pᶜ, K x y ∂μ
          ≤ ∫⁻ _y in Pᶜ, ENNReal.ofReal (δ ^ (-α)) * ENNReal.ofReal ((f x) ^ 2) ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [hnotU_ae, ae_restrict_mem hP.compl] with y hyU hyPc
            simpa only [K, hf_offP y hyPc, sub_zero] using hcross_pt x y hyU
        _ = ENNReal.ofReal (δ ^ (-α)) * ENNReal.ofReal ((f x) ^ 2) * μ Pᶜ := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ μ univ * (ENNReal.ofReal (δ ^ (-α)) * ENNReal.ofReal ((f x) ^ 2)) := by
            rw [mul_comm]
            exact mul_le_mul_left (measure_mono (subset_univ Pᶜ)) _
    calc ∫⁻ x in P, (∫⁻ y in Pᶜ, K x y ∂μ) ∂μ
        ≤ ∫⁻ x in P, μ univ * (ENNReal.ofReal (δ ^ (-α)) * ENNReal.ofReal ((f x) ^ 2)) ∂μ :=
          lintegral_mono hinner
      _ ≤ ∫⁻ x, (μ univ * ENNReal.ofReal (δ ^ (-α))) * ENNReal.ofReal ((f x) ^ 2) ∂μ := by
          refine (setLIntegral_le_lintegral _ _).trans_eq ?_
          exact lintegral_congr fun x ↦ (mul_assoc _ _ _).symm
      _ = (μ univ * ENNReal.ofReal (δ ^ (-α))) * L2 :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top hμ_fin.ne ENNReal.ofReal_ne_top)
  have hPcP : ∫⁻ x in Pᶜ, (∫⁻ y in P, K x y ∂μ) ∂μ ≤
      (μ univ * ENNReal.ofReal (δ ^ (-α))) * L2 := by
    have houter : ∀ᵐ x ∂(μ.restrict Pᶜ),
        ∫⁻ y in P, K x y ∂μ ≤ ENNReal.ofReal (δ ^ (-α)) * L2 := by
      filter_upwards [hnotU_ae, ae_restrict_mem hP.compl] with x hxU hxPc
      calc ∫⁻ y in P, K x y ∂μ
          ≤ ∫⁻ y in P, ENNReal.ofReal (δ ^ (-α)) * ENNReal.ofReal ((f y) ^ 2) ∂μ := by
            refine lintegral_mono fun y ↦ ?_
            have hsym : (f x - f y) ^ 2 / ‖x - y‖ ^ α = (f y) ^ 2 / ‖y - x‖ ^ α := by
              rw [hf_offP x hxPc, zero_sub, neg_sq, norm_sub_rev]
            simpa only [K, hsym] using hcross_pt y x hxU
        _ ≤ ∫⁻ y, ENNReal.ofReal (δ ^ (-α)) * ENNReal.ofReal ((f y) ^ 2) ∂μ :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (δ ^ (-α)) * L2 :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    calc ∫⁻ x in Pᶜ, (∫⁻ y in P, K x y ∂μ) ∂μ
        ≤ ∫⁻ _x in Pᶜ, ENNReal.ofReal (δ ^ (-α)) * L2 ∂μ := lintegral_mono_ae houter
      _ = ENNReal.ofReal (δ ^ (-α)) * L2 * μ Pᶜ := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ (μ univ * ENNReal.ofReal (δ ^ (-α))) * L2 := by
          rw [mul_comm _ (μ Pᶜ), ← mul_assoc]
          exact mul_le_mul_left (mul_le_mul_left (measure_mono (subset_univ Pᶜ)) _) _
  have hPcPc : ∫⁻ x in Pᶜ, (∫⁻ y in Pᶜ, K x y ∂μ) ∂μ = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem hP.compl] with x hxPc
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem hP.compl] with y hyPc
    simp [K, hf_offP x hxPc, hf_offP y hyPc]
  rw [hPcPc, add_zero]
  refine (add_le_add hPPc hPcP).trans_eq ?_
  have hcoeff : μ univ * ENNReal.ofReal (δ ^ (-α)) + μ univ * ENNReal.ofReal (δ ^ (-α)) =
      ENNReal.ofReal (2 * δ ^ (-α) * (μ univ).toReal) := by
    conv_lhs => rw [← two_mul, ← ENNReal.ofReal_toReal hμ_fin.ne]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [h2, ← ENNReal.ofReal_mul (by norm_num),
      show (2 : ℝ) * ((μ univ).toReal * δ ^ (-α)) = 2 * δ ^ (-α) * (μ univ).toReal by ring]
  rw [← add_mul, hcoeff]

/-- **Stage 6a (Single-chart boundary Slobodeckij bound)**: for `0 < r < 1/2` and a single
Lipschitz boundary chart with smooth cutoff `ψ`, the boundary `H^{1/2+r}(∂Ω)` Slobodeckij energy
of the localized frontier trace is controlled by `domainH1PlusSEnergy Ω r w`. -/
private theorem single_chart_boundarySlobodeckijEnergy_le [Nontrivial E]
    {Ω : Opens (WithLp 2 (ℝ × E))} {L L' : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L' e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : W1p volume Ω 2,
        boundarySlobodeckijEnergy (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2 + r)
          (by linarith) (by linarith)
          (W1p.lipschitzChartFrontierTrace (p := 2) ENNReal.ofNat_ne_top h ψ hψ hM hψM hgM hs w) ≤
          ENNReal.ofReal C * domainH1PlusSEnergy Ω r hr0 (by linarith) w := by
  have hr1 : r < 1 := by linarith
  let X := WithLp 2 (ℝ × E)
  let μ : Measure X := frontierSurfaceMeasure (Ω : Set X)
  let U : Set X := e ⁻¹' normalCylinder a b
  let P : Set X := frontier (Ω : Set X) ∩ U
  have hP_meas : MeasurableSet P :=
    measurableSet_frontier_inter_preimage_normalCylinder (Ω : Set X) e a b
  have hU_open : IsOpen U := (isOpen_normalCylinder a b).preimage e.continuous
  have hK : IsCompact (tsupport ψ) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport ψ)
      ((e.antilipschitzWith.isBounded_preimage (isBounded_normalCylinder a b)).subset hs)
  obtain ⟨δ, hδ_pos, hthick⟩ := hK.exists_thickening_subset_open hU_open hs
  have hsep : ∀ x ∈ tsupport ψ, ∀ y : X, y ∉ U → δ ≤ ‖x - y‖ := by
    intro x hx y hyU
    by_contra hlt
    push Not at hlt
    have hy_thick : y ∈ Metric.thickening δ (tsupport ψ) :=
      Metric.mem_thickening_iff.2 ⟨x, hx, by rwa [dist_eq_norm, norm_sub_rev]⟩
    exact hyU (hthick hy_thick)
  let T := W1p.lipschitzChartFrontierTrace (p := 2) ENNReal.ofNat_ne_top h ψ hψ hM hψM hgM hs
  let Tc := W1p.lipschitzChartTrace (p := 2) ENNReal.ofNat_ne_top h ψ hψ hM hψM hgM hs
  let α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * (1 / 2 + r)
  have hα_pos : 0 < α := by
    change 0 < (Module.finrank ℝ E : ℝ) + 2 * (1 / 2 + r)
    have hd : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨C_epi, hC_epi, hEpi⟩ :=
    epigraph_fractional_trace_energy_le (φ := ⟨φ, h.lipschitzWith.continuous⟩)
      h.lipschitzWith hr0 hrhalf
  obtain ⟨C_loc, hC_loc, hLoc⟩ :=
    lipschitzChartLocalizeL_domainH1PlusSEnergy_le hΩ hb h hψ hM hψM hgM hs hr0 hr1
  have hμ_fin : μ univ < ⊤ :=
    (isFiniteMeasure_restrict_frontier_of_isLipschitzDomainWith hΩ hb).measure_univ_lt_top
  let cSurf : ℝ≥0∞ := ((L' + 1 : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E
  let C_surf_sq : ℝ := ((L' + 1 : ℝ) ^ Module.finrank ℝ E) ^ 2
  have hcSurf_sq : cSurf * cSurf = ENNReal.ofReal C_surf_sq := by
    have h1 : cSurf = ENNReal.ofReal ((L' + 1 : ℝ) ^ Module.finrank ℝ E) := by
      simp only [cSurf, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (L' + 1 : ℝ))]
      congr 1
      rw [← ENNReal.ofReal_coe_nnreal]
      push_cast
      rfl
    rw [h1, ← ENNReal.ofReal_mul (by positivity), ← sq]
  let C_cross : ℝ := 2 * δ ^ (-α) * (μ univ).toReal * ‖T‖ ^ 2
  let C_tot : ℝ := C_surf_sq * C_epi * C_loc + C_cross
  have hC_cross_nn : 0 ≤ C_cross := by
    have h1 : 0 ≤ 2 * δ ^ (-α) * (μ univ).toReal :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hδ_pos.le _)) ENNReal.toReal_nonneg
    exact mul_nonneg h1 (sq_nonneg _)
  have hC_tot : 0 ≤ C_tot := add_nonneg (by positivity) hC_cross_nn
  refine ⟨C_tot, hC_tot, fun w ↦ ?_⟩
  -- Build a measurable representative `f` of `T w` supported strictly in `P ∩ tsupport ψ`.
  have hg_aem : AEMeasurable (Tc w : E → ℝ) volume := (Lp.aestronglyMeasurable (Tc w)).aemeasurable
  let g₀ : E → ℝ := hg_aem.mk (Tc w)
  have hg₀_meas : Measurable g₀ := hg_aem.measurable_mk
  have hg₀_ae : (Tc w : E → ℝ) =ᵐ[volume] g₀ := hg_aem.ae_eq_mk
  have hμP_eq : μ.restrict P = (μHE[Module.finrank ℝ E] : Measure X).restrict P :=
    Measure.restrict_restrict_of_subset inter_subset_left
  have hg₀_ae_P : (fun x : X ↦ Tc w (e x).snd) =ᵐ[μ.restrict P] fun x ↦ g₀ (e x).snd := by
    rw [hμP_eq]
    have hnull : (volume : Measure E) {z : E | Tc w z ≠ g₀ z} = 0 := ae_iff.1 hg₀_ae
    have hsmul_ae : (Tc w : E → ℝ) =ᵐ[cSurf • (volume : Measure E)] g₀ := by
      rw [EventuallyEq, ae_iff, smul_apply, smul_eq_mul, hnull, mul_zero]
    have hmap_ae : (Tc w : E → ℝ) =ᵐ[((μHE[Module.finrank ℝ E] : Measure X).restrict P).map
        (fun x ↦ (e x).snd)] g₀ :=
      ae_mono h.map_snd_euclideanHausdorffMeasure_frontier_inter_le hsmul_ae
    exact ae_of_ae_map e.measurable_snd_apply.aemeasurable hmap_ae
  have hT_patch : (T w : X → ℝ) =ᵐ[μ] P.indicator (fun x ↦ g₀ (e x).snd) := by
    have h1 := W1p.lipschitzChartFrontierTrace_ae_eq (p := 2) ENNReal.ofNat_ne_top h hψ hM hψM hgM
      hs w
    have h2 : P.indicator (fun x ↦ Tc w (e x).snd) =ᵐ[μ] P.indicator (fun x ↦ g₀ (e x).snd) :=
      (ae_eq_restrict_iff_indicator_ae_eq hP_meas).1 hg₀_ae_P
    exact h1.trans h2
  have hT_zero_off : ∀ᵐ x ∂μ, x ∉ tsupport ψ → (T w : X → ℝ) x = 0 := by
    have heqT : T w = W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
        (W1p.contDiffSMul ψ hψ hM hψM hgM w) := by
      have h1 := DFunLike.congr_fun
        (W1p.lipschitzChartFrontierTrace_eq_frontierTrace_comp (p := 2) ENNReal.ofNat_ne_top hΩ hb
          h hψ hM hψM hgM hs) w
      simpa only [ContinuousLinearMap.comp_apply, W1p.contDiffSMulL_apply] using h1
    have hsmul := W1p.frontierTrace_contDiffSMul_ae (p := 2) ENNReal.ofNat_ne_top hΩ hb
      hψ hM hψM hgM w
    rw [← heqT] at hsmul
    filter_upwards [hsmul] with x hx hxs
    rw [hx, image_eq_zero_of_notMem_tsupport hxs, zero_mul]
  let f : X → ℝ := (P ∩ tsupport ψ).indicator (fun x ↦ g₀ (e x).snd)
  have hf_ae : (T w : X → ℝ) =ᵐ[μ] f := by
    filter_upwards [hT_patch, hT_zero_off] with x hx1 hx2
    by_cases hxP : x ∈ P
    · by_cases hxs : x ∈ tsupport ψ
      · have hmem : x ∈ P ∩ tsupport ψ := ⟨hxP, hxs⟩
        simp only [f, indicator_of_mem hmem]
        simpa only [indicator_of_mem hxP] using hx1
      · have hnot : x ∉ P ∩ tsupport ψ := fun hmem ↦ hxs hmem.2
        simp only [f, indicator_of_notMem hnot]
        exact hx2 hxs
    · have hnot : x ∉ P ∩ tsupport ψ := fun hmem ↦ hxP hmem.1
      simp only [f, indicator_of_notMem hnot]
      simpa only [indicator_of_notMem hxP] using hx1
  have hf_ae_P : f =ᵐ[μ.restrict P] fun x ↦ g₀ (e x).snd := by
    have h1 := ae_restrict_of_ae (s := P) (hf_ae.symm.trans hT_patch)
    filter_upwards [h1, ae_restrict_mem hP_meas] with x hx hxP
    simpa only [indicator_of_mem hxP] using hx
  have hf_L2 : ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ = ENNReal.ofReal (‖T w‖ ^ 2) := by
    rw [← lintegral_ofReal_norm_sq_lp_eq (T w)]
    refine lintegral_congr_ae ?_
    filter_upwards [hf_ae] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  -- Rewrite boundary energy in terms of `f` and split `μ × μ` across `P` and `Pᶜ`.
  rw [boundarySlobodeckijEnergy_congr_ae hf_ae, boundarySlobodeckijEnergy_def]
  let K : X → X → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal ((f x - f y) ^ 2 / ‖x - y‖ ^ α)
  have hsplit : ∫⁻ x, (∫⁻ y, K x y ∂μ) ∂μ =
      (∫⁻ x in P, (∫⁻ y in P, K x y ∂μ) ∂μ) +
      ((∫⁻ x in P, (∫⁻ y in Pᶜ, K x y ∂μ) ∂μ) +
       (∫⁻ x in Pᶜ, (∫⁻ y in P, K x y ∂μ) ∂μ) +
       (∫⁻ x in Pᶜ, (∫⁻ y in Pᶜ, K x y ∂μ) ∂μ)) := by
    have hinner : ∀ x, ∫⁻ y, K x y ∂μ = (∫⁻ y in P, K x y ∂μ) + ∫⁻ y in Pᶜ, K x y ∂μ :=
      fun x ↦ (lintegral_add_compl (K x) hP_meas).symm
    have hf_meas : Measurable f :=
      (hg₀_meas.comp e.measurable_snd_apply).indicator
        (hP_meas.inter (isClosed_tsupport ψ).measurableSet)
    have hK_meas : Measurable fun p : X × X ↦ K p.1 p.2 := by
      have hnum : Measurable fun p : X × X ↦ (f p.1 - f p.2) ^ 2 :=
        ((hf_meas.comp measurable_fst).sub (hf_meas.comp measurable_snd)).pow_const 2
      have hden : Measurable fun p : X × X ↦ ‖p.1 - p.2‖ ^ α :=
        ((measurable_fst.sub measurable_snd).norm).pow_const α
      exact (hnum.div hden).ennreal_ofReal
    have hfinInst : IsFiniteMeasure μ := isFiniteMeasure_restrict_frontier_of_isLipschitzDomainWith
      hΩ hb
    have hmP : Measurable fun x ↦ ∫⁻ y in P, K x y ∂μ :=
      hK_meas.lintegral_prod_right' (ν := μ.restrict P)
    rw [← lintegral_add_compl _ hP_meas]
    simp_rw [hinner]
    rw [lintegral_add_left hmP, lintegral_add_left hmP]
    ac_rfl
  rw [hsplit]
  -- Term 1: `P × P` via pushforward + epigraph fractional trace + Stage 5.
  have hPP : ∫⁻ x in P, (∫⁻ y in P, K x y ∂μ) ∂μ ≤
      ENNReal.ofReal (C_surf_sq * C_epi * C_loc) *
        domainH1PlusSEnergy Ω r hr0 hr1 w := by
    have heq1 : ∫⁻ x in P, (∫⁻ y in P, K x y ∂μ) ∂μ =
        ∫⁻ x in P, (∫⁻ y in P,
          ENNReal.ofReal ((g₀ (e x).snd - g₀ (e y).snd) ^ 2 / ‖x - y‖ ^ α) ∂μ) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hf_ae_P] with x hx
      refine lintegral_congr_ae ?_
      filter_upwards [hf_ae_P] with y hy
      simp only [K, hx, hy]
    rw [heq1, hμP_eq]
    have hdist : ∀ x y : X, ‖(e x).snd - (e y).snd‖ ≤ ‖x - y‖ := fun x y ↦ by
      have h1 : ‖(e x).snd - (e y).snd‖ = ‖(e x - e y).snd‖ := by simp
      rw [h1]
      exact (WithLp.norm_snd_le (x := e x - e y)).trans_eq
        (by simpa only [dist_eq_norm] using e.isometry.dist_eq x y)
    have hpush := patch_slobodeckij_pushforward_le e.measurable_snd_apply
      h.map_snd_euclideanHausdorffMeasure_frontier_inter_le hdist hα_pos hg₀_meas
    have hcongE : ∫⁻ z₁ : E, (∫⁻ z₂ : E,
          ENNReal.ofReal (|g₀ z₁ - g₀ z₂| ^ 2 / ‖z₁ - z₂‖ ^ α) ∂volume) ∂volume =
        ∫⁻ z₁ : E, (∫⁻ z₂ : E,
          ENNReal.ofReal (|Tc w z₁ - Tc w z₂| ^ 2 / ‖z₁ - z₂‖ ^ α) ∂volume) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [hg₀_ae] with z₁ hz₁
      refine lintegral_congr_ae ?_
      filter_upwards [hg₀_ae] with z₂ hz₂
      rw [hz₁, hz₂]
    have htr : ∫⁻ z₁ : E, (∫⁻ z₂ : E,
          ENNReal.ofReal (|Tc w z₁ - Tc w z₂| ^ 2 / ‖z₁ - z₂‖ ^ α) ∂volume) ∂volume ≤
        ENNReal.ofReal C_epi *
          domainH1PlusSEnergy (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩) r
            hr0 hr1 (W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs w) := by
      simpa only [Tc, W1p.lipschitzChartTrace_apply] using
        hEpi (W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs w)
    calc ∫⁻ x, (∫⁻ y, ENNReal.ofReal ((g₀ (e x).snd - g₀ (e y).snd) ^ 2 / ‖x - y‖ ^ α)
            ∂((μHE[Module.finrank ℝ E] : Measure X).restrict P))
          ∂((μHE[Module.finrank ℝ E] : Measure X).restrict P)
        ≤ cSurf * cSurf *
            ∫⁻ z₁ : E, (∫⁻ z₂ : E,
              ENNReal.ofReal (|g₀ z₁ - g₀ z₂| ^ 2 / ‖z₁ - z₂‖ ^ α) ∂volume) ∂volume := hpush
      _ = ENNReal.ofReal C_surf_sq *
            ∫⁻ z₁ : E, (∫⁻ z₂ : E,
              ENNReal.ofReal (|Tc w z₁ - Tc w z₂| ^ 2 / ‖z₁ - z₂‖ ^ α) ∂volume) ∂volume := by
            rw [hcSurf_sq, hcongE]
      _ ≤ ENNReal.ofReal C_surf_sq *
            (ENNReal.ofReal C_epi *
              (ENNReal.ofReal C_loc * domainH1PlusSEnergy Ω r hr0 hr1 w)) :=
            mul_le_mul_right (htr.trans (mul_le_mul_right (hLoc w) _)) _
      _ = ENNReal.ofReal (C_surf_sq * C_epi * C_loc) *
            domainH1PlusSEnergy Ω r hr0 hr1 w := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
              ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hC_epi)]
  -- Terms 2–4: `P × Pᶜ`, `Pᶜ × P`, and `Pᶜ × Pᶜ` via `separated_cross_slobodeckij_le`.
  have hnotU_ae : ∀ᵐ y ∂(μ.restrict Pᶜ), y ∉ U := by
    have hfr : ∀ᵐ y ∂(μ.restrict Pᶜ), y ∈ frontier (Ω : Set X) :=
      ae_restrict_of_ae (ae_restrict_mem isClosed_frontier.measurableSet)
    filter_upwards [hfr, ae_restrict_mem hP_meas.compl] with y hyF hyPc hyU
    exact hyPc ⟨hyF, hyU⟩
  have hcross :
      (∫⁻ x in P, (∫⁻ y in Pᶜ, K x y ∂μ) ∂μ) +
      (∫⁻ x in Pᶜ, (∫⁻ y in P, K x y ∂μ) ∂μ) +
      (∫⁻ x in Pᶜ, (∫⁻ y in Pᶜ, K x y ∂μ) ∂μ) ≤
        ENNReal.ofReal C_cross * domainH1PlusSEnergy Ω r hr0 hr1 w := by
    have hsep_bound := separated_cross_slobodeckij_le hμ_fin hP_meas hnotU_ae hδ_pos hα_pos hsep
      (f := f)
      (fun x hxP ↦ indicator_of_notMem (show x ∉ P ∩ tsupport ψ from fun hm ↦ hxP hm.1) _)
      (fun x hxs ↦ indicator_of_notMem (show x ∉ P ∩ tsupport ψ from fun hm ↦ hxs hm.2) _)
    have hTw_sq : ENNReal.ofReal (‖T w‖ ^ 2) ≤
        ENNReal.ofReal (‖T‖ ^ 2) * ENNReal.ofReal (‖w‖ ^ 2) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm w) 2
    have hw_le : ENNReal.ofReal (‖w‖ ^ 2) ≤ domainH1PlusSEnergy Ω r hr0 hr1 w := by
      rw [domainH1PlusSEnergy_def]
      exact le_self_add
    calc (∫⁻ x in P, (∫⁻ y in Pᶜ, K x y ∂μ) ∂μ) +
          (∫⁻ x in Pᶜ, (∫⁻ y in P, K x y ∂μ) ∂μ) +
          (∫⁻ x in Pᶜ, (∫⁻ y in Pᶜ, K x y ∂μ) ∂μ)
        ≤ ENNReal.ofReal (2 * δ ^ (-α) * (μ univ).toReal) *
            ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ := hsep_bound
      _ = ENNReal.ofReal (2 * δ ^ (-α) * (μ univ).toReal) * ENNReal.ofReal (‖T w‖ ^ 2) := by
            rw [hf_L2]
      _ ≤ ENNReal.ofReal (2 * δ ^ (-α) * (μ univ).toReal) *
            (ENNReal.ofReal (‖T‖ ^ 2) * ENNReal.ofReal (‖w‖ ^ 2)) :=
            mul_le_mul_right hTw_sq _
      _ = ENNReal.ofReal C_cross * ENNReal.ofReal (‖w‖ ^ 2) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul
              (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hδ_pos.le _))
                ENNReal.toReal_nonneg)]
      _ ≤ ENNReal.ofReal C_cross * domainH1PlusSEnergy Ω r hr0 hr1 w :=
            mul_le_mul_right hw_le _
  refine (add_le_add hPP hcross).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) hC_cross_nn]

/-- Finite-sum Cauchy–Schwarz inequality for a Slobodeckij double integral. -/
private theorem slobodeckij_finsetSum_le
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [SFinite μ]
    {ι : Type*} [Fintype ι] {α : ℝ}
    {fi : ι → X → ℝ} (hfi : ∀ i, Measurable (fi i)) :
    ∫⁻ x, (∫⁻ y, ENNReal.ofReal
        (((∑ i : ι, fi i x) - ∑ i : ι, fi i y) ^ 2 / ‖x - y‖ ^ α) ∂μ) ∂μ ≤
      ENNReal.ofReal (Fintype.card ι : ℝ) *
        ∑ i : ι, ∫⁻ x, (∫⁻ y, ENNReal.ofReal ((fi i x - fi i y) ^ 2 / ‖x - y‖ ^ α) ∂μ) ∂μ := by
  have hpt : ∀ x y : X,
      ENNReal.ofReal (((∑ i : ι, fi i x) - ∑ i : ι, fi i y) ^ 2 / ‖x - y‖ ^ α) ≤
        ENNReal.ofReal (Fintype.card ι : ℝ) *
          ∑ i : ι, ENNReal.ofReal ((fi i x - fi i y) ^ 2 / ‖x - y‖ ^ α) := fun x y ↦ by
    have hsq : ((∑ i : ι, fi i x) - ∑ i : ι, fi i y) ^ 2 ≤
        (Fintype.card ι : ℝ) * ∑ i : ι, (fi i x - fi i y) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      simpa only [Finset.card_univ] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
          (f := fun i : ι ↦ fi i x - fi i y)
    have hdiv : ((∑ i : ι, fi i x) - ∑ i : ι, fi i y) ^ 2 / ‖x - y‖ ^ α ≤
        (Fintype.card ι : ℝ) * ∑ i : ι, ((fi i x - fi i y) ^ 2 / ‖x - y‖ ^ α) := by
      calc ((∑ i : ι, fi i x) - ∑ i : ι, fi i y) ^ 2 / ‖x - y‖ ^ α
          ≤ ((Fintype.card ι : ℝ) * ∑ i : ι, (fi i x - fi i y) ^ 2) / ‖x - y‖ ^ α :=
            div_le_div_of_nonneg_right hsq (Real.rpow_nonneg (norm_nonneg _) _)
        _ = (Fintype.card ι : ℝ) * ((∑ i : ι, (fi i x - fi i y) ^ 2) / ‖x - y‖ ^ α) :=
            mul_div_assoc _ _ _
        _ = (Fintype.card ι : ℝ) * ∑ i : ι, ((fi i x - fi i y) ^ 2 / ‖x - y‖ ^ α) := by
            rw [Finset.sum_div]
    calc ENNReal.ofReal (((∑ i : ι, fi i x) - ∑ i : ι, fi i y) ^ 2 / ‖x - y‖ ^ α)
        ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) *
            ∑ i : ι, ((fi i x - fi i y) ^ 2 / ‖x - y‖ ^ α)) := ENNReal.ofReal_le_ofReal hdiv
      _ = ENNReal.ofReal (Fintype.card ι : ℝ) *
            ∑ i : ι, ENNReal.ofReal ((fi i x - fi i y) ^ 2 / ‖x - y‖ ^ α) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_sum_of_nonneg fun i _ ↦
              div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)]
  have hKi_meas : ∀ i : ι, Measurable fun p : X × X ↦
      ENNReal.ofReal ((fi i p.1 - fi i p.2) ^ 2 / ‖p.1 - p.2‖ ^ α) := fun i ↦ by
    have hnum : Measurable fun p : X × X ↦ (fi i p.1 - fi i p.2) ^ 2 :=
      ((hfi i |>.comp measurable_fst).sub (hfi i |>.comp measurable_snd)).pow_const 2
    have hden : Measurable fun p : X × X ↦ ‖p.1 - p.2‖ ^ α :=
      ((measurable_fst.sub measurable_snd).norm).pow_const α
    exact (hnum.div hden).ennreal_ofReal
  calc ∫⁻ x, (∫⁻ y,
        ENNReal.ofReal (((∑ i : ι, fi i x) - ∑ i : ι, fi i y) ^ 2 / ‖x - y‖ ^ α) ∂μ) ∂μ
      ≤ ∫⁻ x, (∫⁻ y, ENNReal.ofReal (Fintype.card ι : ℝ) *
          ∑ i : ι, ENNReal.ofReal ((fi i x - fi i y) ^ 2 / ‖x - y‖ ^ α) ∂μ) ∂μ :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y
    _ = ENNReal.ofReal (Fintype.card ι : ℝ) *
          ∑ i : ι, ∫⁻ x, (∫⁻ y, ENNReal.ofReal ((fi i x - fi i y) ^ 2 / ‖x - y‖ ^ α) ∂μ) ∂μ := by
        have hinner : ∀ x, ∫⁻ y, ENNReal.ofReal (Fintype.card ι : ℝ) *
              ∑ i : ι, ENNReal.ofReal ((fi i x - fi i y) ^ 2 / ‖x - y‖ ^ α) ∂μ =
            ENNReal.ofReal (Fintype.card ι : ℝ) *
              ∑ i : ι, ∫⁻ y, ENNReal.ofReal ((fi i x - fi i y) ^ 2 / ‖x - y‖ ^ α) ∂μ :=
          fun x ↦ by
            have hKi_y : ∀ i : ι, Measurable fun y : X ↦
                ENNReal.ofReal ((fi i x - fi i y) ^ 2 / ‖x - y‖ ^ α) := fun i ↦
              (hKi_meas i).comp (measurable_const.prodMk measurable_id)
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_finsetSum _ fun i _ ↦ hKi_y i]
        simp_rw [hinner]
        have hKi_x : ∀ i : ι, Measurable fun x : X ↦
            ∫⁻ y : X, ENNReal.ofReal ((fi i x - fi i y) ^ 2 / ‖x - y‖ ^ α) ∂μ := fun i ↦
          (hKi_meas i).lintegral_prod_right'
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum _ fun i _ ↦ hKi_x i]

end CostabelTraceMain

/-- **Proof of Costabel–Grisvard fractional boundary trace continuity** (`0 < r < 1/2`):
for every bounded Lipschitz domain `Ω ⊂ ℝ × E` (`dim E ≥ 1`), the frontier trace operator
maps `H^{1+r}(Ω)` boundedly into `H^{1/2+r}(∂Ω)`. -/
theorem costabel_lipschitz_fractional_trace_proof
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    ∃ Ctr : ℝ, 0 < Ctr ∧
      ∀ w : W1p volume Ω 2,
        MemDomainHsScale Ω r hr0.le (by linarith) w →
          MemBoundaryHsScale (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2 + r)
            (by linarith) (by linarith)
            (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb w) ∧
          boundaryHsScaleNorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2 + r)
            (by linarith) (by linarith)
            (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb w) ≤
              Ctr * domainHsScaleNorm Ω r hr0.le (by linarith) w := by
  let X := WithLp 2 (ℝ × E)
  let μ : Measure X := frontierSurfaceMeasure (Ω : Set X)
  have hfinInst : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict_frontier_of_isLipschitzDomainWith hΩ hb
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, M, hchart, ⟨-, -, hψ₀Ω⟩, hψ_data, hsum⟩ :=
    hΩ.exists_lipschitzChart_cutoffs hb
  choose hψ hM hψM hgM hs using hψ_data
  have hsumF : ∀ x ∈ frontier (Ω : Set X), ∑ i, ψ i x = 1 := fun x hx ↦ by
    have hx₀ : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hxs ↦
      (Ω.isOpen.frontier_eq ▸ hx).2 (hψ₀Ω hxs)
    rw [← hsum x (frontier_subset_closure hx), hx₀, zero_add]
  let Ti := fun i ↦ W1p.lipschitzChartFrontierTrace (p := 2) ENNReal.ofNat_ne_top (hchart i)
    (ψ i) (hψ i) (hM i) (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i)
  have hTeq : ∑ i, Ti i = W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb :=
    W1p.eq_frontierTrace ENNReal.ofNat_ne_top hΩ hb (∑ i, Ti i) fun χ ↦
      W1p.sum_lipschitzChartFrontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hchart hψ hM
        (fun i x _ ↦ hψM i x) (fun i x _ ↦ hgM i x) hs hsumF χ.continuous.continuousOn
        (W1p.value_restrictL_ofTestFunctionₗ_ae le_top χ)
  have hr1 : r < 1 := by linarith
  have hσ0 : 0 < 1 / 2 + r := by linarith
  have hσ1 : 1 / 2 + r < 1 := by linarith
  have hex : ∀ i : t, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : W1p volume Ω 2,
      boundarySlobodeckijEnergy (Ω : Set X) (1 / 2 + r) hσ0 hσ1 (Ti i w) ≤
        ENNReal.ofReal C * domainH1PlusSEnergy Ω r hr0 hr1 w := fun i ↦
    single_chart_boundarySlobodeckijEnergy_le hΩ hb (hchart i) (hψ i) (hM i)
      (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) hr0 hrhalf
  choose Ci hCi_nn hCi using hex
  let C_slob : ℝ := (Fintype.card t : ℝ) * ∑ i : t, Ci i
  have hC_slob_nn : 0 ≤ C_slob :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ hCi_nn i)
  let C_op : ℝ := ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb‖
  have hC_tot_pos : 0 < C_op ^ 2 + C_slob + 1 := by
    have h1 : 0 ≤ C_op ^ 2 := sq_nonneg _
    linarith
  let Ctr : ℝ := Real.sqrt (C_op ^ 2 + C_slob + 1)
  have hCtr_pos : 0 < Ctr := Real.sqrt_pos.2 hC_tot_pos
  refine ⟨Ctr, hCtr_pos, fun w hw ↦ ?_⟩
  let γw := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb w
  -- Step 1: Bound the global boundary Slobodeckij energy via finite Cauchy–Schwarz.
  have h_slob : boundarySlobodeckijEnergy (Ω : Set X) (1 / 2 + r) hσ0 hσ1 γw ≤
      ENNReal.ofReal C_slob * domainH1PlusSEnergy Ω r hr0 hr1 w := by
    let α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * (1 / 2 + r)
    let fi : t → X → ℝ := fun i ↦ (Lp.aestronglyMeasurable (Ti i w)).aemeasurable.mk (Ti i w)
    have hfi_meas : ∀ i : t, Measurable (fi i) := fun i ↦
      (Lp.aestronglyMeasurable (Ti i w)).aemeasurable.measurable_mk
    have hfi_ae : ∀ i : t, (Ti i w : X → ℝ) =ᵐ[μ] fi i := fun i ↦
      (Lp.aestronglyMeasurable (Ti i w)).aemeasurable.ae_eq_mk
    have hγw_ae : (γw : X → ℝ) =ᵐ[μ] fun x ↦ ∑ i : t, fi i x := by
      have hsum_lp : γw = ∑ i : t, Ti i w := by
        simp only [γw, ← hTeq, sum_apply]
      rw [hsum_lp]
      filter_upwards [Lp.coeFn_finsetSum (μ := μ) Finset.univ (fun i : t ↦ Ti i w),
        ae_all_iff.2 hfi_ae] with x hx hi
      rw [hx, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ hi i
    rw [boundarySlobodeckijEnergy_congr_ae hγw_ae, boundarySlobodeckijEnergy_def]
    calc ∫⁻ x, (∫⁻ y,
          ENNReal.ofReal (((∑ i : t, fi i x) - ∑ i : t, fi i y) ^ 2 / ‖x - y‖ ^ α) ∂μ) ∂μ
        ≤ ENNReal.ofReal (Fintype.card t : ℝ) *
            ∑ i : t, boundarySlobodeckijEnergy (Ω : Set X) (1 / 2 + r) hσ0 hσ1 (fi i) := by
          simpa only [boundarySlobodeckijEnergy_def] using
            slobodeckij_finsetSum_le (μ := μ) (α := α) hfi_meas
      _ = ENNReal.ofReal (Fintype.card t : ℝ) *
            ∑ i : t, boundarySlobodeckijEnergy (Ω : Set X) (1 / 2 + r) hσ0 hσ1 (Ti i w) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦
            boundarySlobodeckijEnergy_congr_ae (hfi_ae i).symm
      _ ≤ ENNReal.ofReal (Fintype.card t : ℝ) *
            ∑ i : t, (ENNReal.ofReal (Ci i) * domainH1PlusSEnergy Ω r hr0 hr1 w) :=
          mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ hCi i w) _
      _ = ENNReal.ofReal C_slob * domainH1PlusSEnergy Ω r hr0 hr1 w := by
          rw [← Finset.sum_mul, ← mul_assoc,
            ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hCi_nn i,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  -- Step 2: Deduce `MemBoundaryHsScale` and the `H^{1/2+r}` norm bound.
  have hw_fin : domainH1PlusSEnergy Ω r hr0 hr1 w ≠ ⊤ :=
    (memDomainHsScale_iff_of_pos_of_lt_one hr0 hr1 w).1 hw
  have h_prod_fin : ENNReal.ofReal C_slob * domainH1PlusSEnergy Ω r hr0 hr1 w ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw_fin
  have hmem : MemBoundaryHsScale (Ω : Set X) (1 / 2 + r) hσ0 hσ1 γw := by
    rw [memBoundaryHsScale_iff]
    exact ne_top_of_le_ne_top h_prod_fin h_slob
  refine ⟨hmem, ?_⟩
  rw [boundaryHsScaleNorm_def, domainHsScaleNorm_of_pos_of_lt_one hr0 hr1]
  have hnorm_γ : ‖γw‖ ^ 2 ≤ C_op ^ 2 * (domainH1PlusSEnergy Ω r hr0 hr1 w).toReal := by
    have h1 : ‖γw‖ ≤ C_op * ‖w‖ :=
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb).le_opNorm w
    have h2 : ‖w‖ ≤ Real.sqrt (domainH1PlusSEnergy Ω r hr0 hr1 w).toReal := by
      simpa only [domainHsScaleNorm_of_pos_of_lt_one hr0 hr1] using norm_le_domainHsScaleNorm hw
    have h3 : ‖w‖ ^ 2 ≤ (domainH1PlusSEnergy Ω r hr0 hr1 w).toReal := by
      simpa only [Real.sq_sqrt ENNReal.toReal_nonneg] using
        pow_le_pow_left₀ (norm_nonneg w) h2 2
    calc ‖γw‖ ^ 2 ≤ (C_op * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C_op ^ 2 * ‖w‖ ^ 2 := mul_pow _ _ _
      _ ≤ C_op ^ 2 * (domainH1PlusSEnergy Ω r hr0 hr1 w).toReal :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have hslob_toReal :
      (boundarySlobodeckijEnergy (Ω : Set X) (1 / 2 + r) hσ0 hσ1 γw).toReal ≤
        C_slob * (domainH1PlusSEnergy Ω r hr0 hr1 w).toReal := by
    have h1 := ENNReal.toReal_mono h_prod_fin h_slob
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_slob_nn] at h1
  have hsum_sq :
      ‖γw‖ ^ 2 + (boundarySlobodeckijEnergy (Ω : Set X) (1 / 2 + r) hσ0 hσ1 γw).toReal ≤
        (C_op ^ 2 + C_slob + 1) * (domainH1PlusSEnergy Ω r hr0 hr1 w).toReal := by
    nlinarith [ENNReal.toReal_nonneg (a := domainH1PlusSEnergy Ω r hr0 hr1 w)]
  calc Real.sqrt (‖γw‖ ^ 2 +
        (boundarySlobodeckijEnergy (Ω : Set X) (1 / 2 + r) hσ0 hσ1 γw).toReal)
      ≤ Real.sqrt ((C_op ^ 2 + C_slob + 1) * (domainH1PlusSEnergy Ω r hr0 hr1 w).toReal) :=
        Real.sqrt_le_sqrt hsum_sq
    _ = Ctr * Real.sqrt (domainH1PlusSEnergy Ω r hr0 hr1 w).toReal :=
        Real.sqrt_mul hC_tot_pos.le _

end TauCeti
