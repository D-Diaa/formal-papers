module

public import PaperLib.Probability.ParabolicSPDE.ParabolicKernelLp

import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.PDE.HeatKernel.Semigroup
import TauCeti.MeasureTheory.Function.Lp.Convolution

/-!
# Cauchy Limit of Truncated Parabolic Laplacians and Parabolic Heat Potential

This module provides two key tools for the deterministic parabolic SPDE regularity step:

1. **Cauchy convergence as `ε ↓ 0`** (`cauchySeq_parabolicLapOp`): for `p ≥ 2` and
   `F ∈ Lᵖ(ℝ × ℝ^d)`, the truncated parabolic Laplacian operators `parabolicLapOp d (ε n) T F`
   form a Cauchy sequence in `Lp` whenever `0 < ε n ≤ T` and `ε n → 0`, proved via spatial heat
   smoothing `K_δ ⋆ F`, the semigroup identity `laplacian_heatKernel_convolution_heatKernel`, and
   the uniform `Lᵖ` bound `exists_lintegral_parabolicLapOp_rpow_le`.
2. **Parabolic heat potential `parabolicHeatOp d T`** with kernel `1_{(0, T]}(u) K_u(y)` and its
   Young `Lᵖ` bound `lintegral_parabolicHeatOp_rpow_le` with constant `Tᵖ`.

## Main declarations

* `ProbabilityTheory.cauchySeq_parabolicLapOp`
* `ProbabilityTheory.parabolicHeatKernel`, `ProbabilityTheory.parabolicHeatOp`
* `ProbabilityTheory.eLpNorm_one_parabolicHeatKernel`
* `ProbabilityTheory.eLpNorm_parabolicHeatOp_le`, `ProbabilityTheory.memLp_parabolicHeatOp`
* `ProbabilityTheory.lintegral_parabolicHeatOp_rpow_le`
-/

@[expose] public section

open MeasureTheory Filter Set Topology TauCeti
open scoped Convolution ENNReal NNReal Real Laplacian

namespace ProbabilityTheory

/-! ### Section 1: Spatial heat smoothing and Cauchy convergence of `parabolicLapOp` -/

section ParabolicLapLimit

variable {d : ℕ}

private local instance (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Spatial heat smoothing `F_δ(t, x) = (K_δ ⋆ F(t, ·)) x` on `ℝ × ℝ^d`. -/
private noncomputable def spatialHeatSmooth (d : ℕ) (δ : ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (heatKernel δ ⋆ fun x => F (z.1, x)) z.2

private lemma eLpNorm_one_heatKernel {δ : ℝ} (hδ : 0 < δ) :
    eLpNorm (heatKernel δ : EuclideanSpace ℝ (Fin d) → ℝ) 1 volume = 1 := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [eLpNorm_one_eq_lintegral_eNorm (integrable_heatKernel hδ).aestronglyMeasurable]
  have h1 : ∫⁻ x : E, ‖(heatKernel δ : E → ℝ) x‖ₑ =
      ENNReal.ofReal (∫ x : E, (heatKernel δ : E → ℝ) x) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel hδ)
      (.of_forall fun x => (heatKernel_pos hδ x).le)]
    exact lintegral_congr fun x => by
      rw [← ofReal_norm, Real.norm_of_nonneg (heatKernel_pos hδ x).le]
  rw [h1, integral_heatKernel hδ, ENNReal.ofReal_one]

private lemma enorm_lsmul_le_one :
    ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ₑ ≤ 1 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => by simp [norm_mul])

private lemma aestronglyMeasurable_spatialHeatSmooth {δ : ℝ}
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (spatialHeatSmooth d δ F) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  have hqmp : QuasiMeasurePreserving (fun p : (ℝ × E) × E => (p.1.1, p.1.2 - p.2))
      volume volume :=
    ((MeasurePreserving.id (volume : Measure ℝ)).quasiMeasurePreserving.prodMap
      (quasiMeasurePreserving_sub_of_right_invariant (volume : Measure E) volume)).comp
      volume_preserving_prodAssoc.quasiMeasurePreserving
  have hint_m : AEStronglyMeasurable
      (fun p : (ℝ × E) × E => heatKernel δ p.2 * F (p.1.1, p.1.2 - p.2)) volume :=
    ((contDiff_heatKernel (k := ⊤) δ).continuous.comp continuous_snd).aestronglyMeasurable.mul
      (hF.comp_quasiMeasurePreserving hqmp)
  have heq : spatialHeatSmooth d δ F = fun z : ℝ × E =>
      ∫ y : E, heatKernel δ y * F (z.1, z.2 - y) := by
    ext z; simp [spatialHeatSmooth, convolution_lsmul]; rfl
  rw [heq]
  exact hint_m.integral_prod_right'

private lemma eLpNorm_spatialHeatSmooth_le {δ : ℝ} (hδ : 0 < δ) {p : ℝ} (hp : 1 ≤ p)
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF : MemLp F (ENNReal.ofReal p) volume) :
    eLpNorm (spatialHeatSmooth d δ F) (ENNReal.ofReal p) volume ≤
      eLpNorm F (ENNReal.ofReal p) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  have hp0 : 0 < p := by linarith
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hq0 : q ≠ 0 := by simp [q, hp0]
  have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hqtoReal : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hFm_sec : ∀ᵐ t : ℝ ∂volume, AEStronglyMeasurable (fun x : E => F (t, x)) volume := by
    have h := hF.aestronglyMeasurable
    rw [Measure.volume_eq_prod] at h
    exact h.prodMk_left
  have hS_sec : ∀ᵐ t : ℝ ∂volume,
      ∫⁻ x : E, ‖spatialHeatSmooth d δ F (t, x)‖ₑ ^ p ≤ ∫⁻ x : E, ‖F (t, x)‖ₑ ^ p := by
    filter_upwards [hFm_sec] with t ht
    have hy : eLpNorm (heatKernel δ ⋆ fun x => F (t, x)) q volume ≤
        eLpNorm (fun x => F (t, x)) q volume := by
      refine (MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
        (integrable_heatKernel hδ).aestronglyMeasurable ht hq1).trans ?_
      rw [eLpNorm_one_heatKernel hδ, mul_one]
      exact mul_le_of_le_one_left' enorm_lsmul_le_one
    have hm1 : AEStronglyMeasurable (heatKernel δ ⋆ fun x => F (t, x)) volume :=
      (integrable_heatKernel hδ).aestronglyMeasurable.convolution
        (ContinuousLinearMap.lsmul ℝ ℝ) ht
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hm1,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop ht, hqtoReal] at hy
    have hpow := ENNReal.rpow_le_rpow hy hp0.le
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one, ENNReal.rpow_one] at hpow
    exact hpow
  have hSm := aestronglyMeasurable_spatialHeatSmooth (δ := δ) hF.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hSm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hF.aestronglyMeasurable, hqtoReal]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [Measure.volume_eq_prod, lintegral_prod _ (hSm.eNorm.pow_const p),
    lintegral_prod _ (hF.aestronglyMeasurable.eNorm.pow_const p)]
  exact lintegral_mono_ae hS_sec

private lemma tendsto_eLpNorm_spatialHeatSmooth_sub {p : ℝ} (hp : 1 ≤ p)
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF : MemLp F (ENNReal.ofReal p) volume) :
    Tendsto (fun k : ℕ =>
      eLpNorm (spatialHeatSmooth d (1 / (k + 1 : ℝ)) F - F) (ENNReal.ofReal p) volume)
      atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hp0 : 0 < p := by linarith
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have : Fact (1 ≤ q) := ⟨hq1⟩
  have hq0 : q ≠ 0 := by simp [q, hp0]
  have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hqtoReal : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hS_p : ∀ k : ℕ, MemLp (spatialHeatSmooth d (1 / (k + 1 : ℝ)) F) q volume := fun k =>
    (eLpNorm_spatialHeatSmooth_le (by positivity) hp hF).trans_lt hF.eLpNorm_lt_top
  have hfin_tot : ∫⁻ t : ℝ, ∫⁻ x : E, ‖F (t, x)‖ₑ ^ p < ∞ := by
    rw [← lintegral_prod _ (hF.aestronglyMeasurable.eNorm.pow_const p), ← Measure.volume_eq_prod]
    have h := hF.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hF.aestronglyMeasurable, hqtoReal] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 1 / p)).1 h
  have hFm_sec : ∀ᵐ t : ℝ ∂volume, AEStronglyMeasurable (fun x : E => F (t, x)) volume := by
    have h := hF.aestronglyMeasurable; rw [Measure.volume_eq_prod] at h; exact h.prodMk_left
  have hFp_sec : ∀ᵐ t : ℝ ∂volume, MemLp (fun x : E => F (t, x)) q volume := by
    filter_upwards [ae_lt_top' (hF.aestronglyMeasurable.eNorm.pow_const p).lintegral_prod_right'
      hfin_tot.ne, hFm_sec] with t ht hm
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hm, hqtoReal]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ht.ne
  have hsec_bound : ∀ k : ℕ, ∀ᵐ t : ℝ ∂volume,
      ∫⁻ x : E, ‖spatialHeatSmooth d (1 / (k + 1 : ℝ)) F (t, x) - F (t, x)‖ₑ ^ p ≤
        (2 : ℝ≥0∞) ^ p * ∫⁻ x : E, ‖F (t, x)‖ₑ ^ p := fun k => by
    have hδ : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    filter_upwards [hFm_sec] with t ht
    have hconv_m : AEStronglyMeasurable (heatKernel (1 / (k + 1 : ℝ)) ⋆ fun x => F (t, x))
        volume :=
      (integrable_heatKernel hδ).aestronglyMeasurable.convolution
        (ContinuousLinearMap.lsmul ℝ ℝ) ht
    have hy : eLpNorm (heatKernel (1 / (k + 1 : ℝ)) ⋆ fun x => F (t, x)) q volume ≤
        eLpNorm (fun x => F (t, x)) q volume := by
      refine (MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
        (integrable_heatKernel hδ).aestronglyMeasurable ht hq1).trans ?_
      rw [eLpNorm_one_heatKernel hδ, mul_one]; exact mul_le_of_le_one_left' enorm_lsmul_le_one
    have hsub_le : eLpNorm ((heatKernel (1 / (k + 1 : ℝ)) ⋆ fun x => F (t, x)) -
        fun x => F (t, x)) q volume ≤ 2 * eLpNorm (fun x => F (t, x)) q volume :=
      (eLpNorm_sub_le hq1).trans (by rw [two_mul]; exact add_le_add_left hy _)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop (hconv_m.sub ht),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop ht, hqtoReal] at hsub_le
    have hpow := ENNReal.rpow_le_rpow hsub_le hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
    exact hpow
  have hsec_tendsto : ∀ᵐ t : ℝ ∂volume,
      Tendsto (fun k : ℕ =>
        ∫⁻ x : E, ‖spatialHeatSmooth d (1 / (k + 1 : ℝ)) F (t, x) - F (t, x)‖ₑ ^ p)
        atTop (𝓝 0) := by
    filter_upwards [hFp_sec] with t ht
    have hseq : Tendsto (fun k : ℕ => 1 / (k + 1 : ℝ)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (.of_forall fun k => show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity)
    have ht_lp := (tendsto_convolutionLp_heatKernel hqtop (ht.toLp (fun x => F (t, x)))).comp hseq
    have hdist0 : Tendsto (fun k : ℕ =>
        eLpNorm ((fun x => spatialHeatSmooth d (1 / (k + 1 : ℝ)) F (t, x)) -
          fun x => F (t, x)) q volume)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ =>
          edist (convolutionLp hqtop (heatKernel (1 / (k + 1 : ℝ))) volume
            (ht.toLp (fun x => F (t, x)))) (ht.toLp (fun x => F (t, x)))) atTop (𝓝 0) := by
        have hd := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_iff_dist_tendsto_zero.1 ht_lp)
        simpa only [Function.comp_def, ← edist_dist, ENNReal.ofReal_zero] using hd
      refine h1.congr fun k => ?_
      have hδ : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      rw [Lp.edist_def]
      refine eLpNorm_congr_ae ?_
      filter_upwards [convolutionLp_ae_eq_convolution hqtop (integrable_heatKernel hδ) ht,
        ht.coeFn_toLp] with x hx1 hx2
      change ((convolutionLp hqtop (heatKernel (1 / (k + 1 : ℝ))) volume)
        (ht.toLp (fun x => F (t, x))) : E → ℝ) x - (ht.toLp (fun x => F (t, x)) : E → ℝ) x =
        spatialHeatSmooth d (1 / (k + 1 : ℝ)) F (t, x) - F (t, x)
      rw [hx1, hx2]
      rfl
    have hpow_t : Tendsto (fun k : ℕ =>
        eLpNorm ((fun x => spatialHeatSmooth d (1 / (k + 1 : ℝ)) F (t, x)) -
          fun x => F (t, x)) q volume ^ p)
        atTop (𝓝 0) := by
      have hc := (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp hdist0
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hp0] using hc
    refine hpow_t.congr fun k => ?_
    have hδ : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    have hconv_m : AEStronglyMeasurable
        (fun x => spatialHeatSmooth d (1 / (k + 1 : ℝ)) F (t, x)) volume :=
      (integrable_heatKernel hδ).aestronglyMeasurable.convolution
        (ContinuousLinearMap.lsmul ℝ ℝ) ht.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop (hconv_m.sub ht.aestronglyMeasurable),
      hqtoReal, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rfl
  have hint_t : Tendsto (fun k : ℕ =>
      ∫⁻ z : ℝ × E, ‖(spatialHeatSmooth d (1 / (k + 1 : ℝ)) F - F) z‖ₑ ^ p) atTop (𝓝 0) := by
    have hrew : ∀ k : ℕ,
        ∫⁻ z : ℝ × E, ‖(spatialHeatSmooth d (1 / (k + 1 : ℝ)) F - F) z‖ₑ ^ p =
        ∫⁻ t : ℝ, ∫⁻ x : E, ‖spatialHeatSmooth d (1 / (k + 1 : ℝ)) F (t, x) - F (t, x)‖ₑ ^ p :=
      fun k => by
        rw [Measure.volume_eq_prod,
          lintegral_prod _ (((hS_p k).sub hF).aestronglyMeasurable.eNorm.pow_const p)]
        rfl
    simp_rw [hrew]
    have hdom_fin : ∫⁻ t : ℝ, (2 : ℝ≥0∞) ^ p * (∫⁻ x : E, ‖F (t, x)‖ₑ ^ p) ≠ ∞ := by
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofNat_ne_top)]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofNat_ne_top)
        hfin_tot.ne
    have ht := tendsto_lintegral_of_dominated_convergence'
      (F := fun k t => ∫⁻ x : E, ‖spatialHeatSmooth d (1 / (k + 1 : ℝ)) F (t, x) - F (t, x)‖ₑ ^ p)
      (f := fun _ => (0 : ℝ≥0∞))
      (fun t => (2 : ℝ≥0∞) ^ p * ∫⁻ x : E, ‖F (t, x)‖ₑ ^ p)
      (fun k => (((hS_p k).sub hF).aestronglyMeasurable.eNorm.pow_const p).lintegral_prod_right')
      hsec_bound hdom_fin hsec_tendsto
    simpa using ht
  have heq : ∀ k : ℕ, eLpNorm (spatialHeatSmooth d (1 / (k + 1 : ℝ)) F - F) q volume =
      (∫⁻ z : ℝ × E, ‖(spatialHeatSmooth d (1 / (k + 1 : ℝ)) F - F) z‖ₑ ^ p) ^ (1 / p) :=
    fun k => by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
        ((hS_p k).sub hF).aestronglyMeasurable, hqtoReal]
  simp_rw [heq]
  have hcomp := (ENNReal.continuous_rpow_const (y := 1 / p)).continuousAt.tendsto.comp hint_t
  simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.2 hp0)] using hcomp

private lemma eLpNorm_parabolicLapOp_spatialHeatSmooth_le {a b δ p : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) (hp : 1 ≤ p)
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF1 : Integrable F volume)
    (hFp : MemLp F (ENNReal.ofReal p) volume) :
    eLpNorm (parabolicLapOp d a b (spatialHeatSmooth d δ F)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((b - a) * (lapHeatL1Const d / δ)) * eLpNorm F (ENNReal.ofReal p) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  set M : ℝ × E → ℝ := fun z =>
    if a ≤ z.1 ∧ z.1 ≤ b then Δ (heatKernel (z.1 + δ) : E → ℝ) z.2 else 0
  have hM_meas : Measurable M := by
    have hset : MeasurableSet {z : ℝ × E | a ≤ z.1 ∧ z.1 ≤ b} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)
    have hshift : Measurable (fun z : ℝ × E => (z.1 + δ, z.2)) :=
      (measurable_fst.add measurable_const).prodMk measurable_snd
    have heq : M = {z : ℝ × E | a ≤ z.1 ∧ z.1 ≤ b}.indicator
        (fun z => Δ (heatKernel (z.1 + δ) : E → ℝ) z.2) := by
      ext z; simp [M, Set.indicator]
    rw [heq]
    exact ((measurable_laplacian_heatKernel_uncurry d).comp hshift).indicator hset
  have hM_L1 : eLpNorm M 1 volume ≤ ENNReal.ofReal ((b - a) * (lapHeatL1Const d / δ)) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hM_meas.aestronglyMeasurable, Measure.volume_eq_prod,
      lintegral_prod _ hM_meas.eNorm.aemeasurable]
    have hinner : ∀ u : ℝ, ∫⁻ y : E, ‖M (u, y)‖ₑ ≤
        (Icc a b).indicator (fun _ => ENNReal.ofReal (lapHeatL1Const d / δ)) u := by
      intro u
      by_cases hu : u ∈ Icc a b
      · rw [Set.indicator_of_mem hu]
        have huδ : 0 < u + δ := by linarith [hu.1]
        have h1 : ∫⁻ y : E, ‖M (u, y)‖ₑ =
            ENNReal.ofReal (∫ y : E, |Δ (heatKernel (u + δ) : E → ℝ) y|) := by
          simp_rw [← Real.norm_eq_abs]
          rw [ofReal_integral_eq_lintegral_ofReal (integrable_laplacian_heatKernel huδ).norm
            (.of_forall fun _ => norm_nonneg _)]
          refine lintegral_congr fun y => ?_
          simp only [M, hu.1, hu.2, and_self, ↓reduceIte]
          rw [← ofReal_norm, Real.norm_eq_abs]
        rw [h1]
        exact ENNReal.ofReal_le_ofReal ((integral_abs_laplacian_heatKernel_le huδ).trans
          (div_le_div_of_nonneg_left (lapHeatL1Const_pos d).le hδ (by linarith [hu.1])))
      · rw [Set.indicator_of_notMem hu]
        have h0 : ∀ y : E, M (u, y) = 0 := fun y => by
          simp [M, show ¬ (a ≤ u ∧ u ≤ b) from hu]
        simp [h0]
    calc ∫⁻ u : ℝ, ∫⁻ y : E, ‖M (u, y)‖ₑ
        ≤ ∫⁻ u : ℝ, (Icc a b).indicator (fun _ => ENNReal.ofReal (lapHeatL1Const d / δ)) u :=
          lintegral_mono hinner
      _ = ENNReal.ofReal (lapHeatL1Const d / δ) * volume (Icc a b) :=
          lintegral_indicator_const measurableSet_Icc _
      _ = ENNReal.ofReal ((b - a) * (lapHeatL1Const d / δ)) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by have := lapHeatL1Const_pos d; positivity),
            mul_comm]
  have hM_int : Integrable M volume := by
    rw [← memLp_one_iff_integrable, memLp_iff]
    exact hM_L1.trans_lt ENNReal.ofReal_lt_top
  -- Pointwise a.e. identity `parabolicLapOp d a b (spatialHeatSmooth d δ F) =ᵐ M ⋆ F`.
  have hconv_ae : parabolicLapOp d a b (spatialHeatSmooth d δ F) =ᵐ[volume] M ⋆ F := by
    have hL1 : Integrable (parabolicLapKernel d a b) volume := integrable_parabolicLapKernel ha hab
    have hK1 : Integrable (heatKernel δ : E → ℝ) volume := integrable_heatKernel hδ
    have hprod_int : Integrable (fun q : (ℝ × E) × (ℝ × E) × E =>
        parabolicLapKernel d a b q.2.1 * heatKernel δ q.2.2 *
          F (q.1.1 - q.2.1.1, q.1.2 - q.2.1.2 - q.2.2)) volume := by
      have hbase : Integrable (fun p : ((ℝ × E) × (ℝ × E)) × E =>
          (parabolicLapKernel d a b p.1.2 * F (p.1.1 - p.1.2)) * heatKernel δ p.2) volume := by
        have h1 : Integrable (fun p : (ℝ × E) × (ℝ × E) =>
            parabolicLapKernel d a b p.2 * F (p.1 - p.2)) volume := by
          rw [Measure.volume_eq_prod]
          simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
            (hL1.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hF1)
        rw [Measure.volume_eq_prod]
        exact h1.mul_prod hK1
      have hmap : MeasurePreserving
          (fun q : (ℝ × E) × (ℝ × E) × E =>
            (((q.1.1, q.1.2 - q.2.2), q.2.1), q.2.2)) volume volume := by
        have h_assoc : MeasurePreserving
            (fun q : (ℝ × E) × (ℝ × E) × E => ((q.1, q.2.1), q.2.2)) volume volume :=
          volume_preserving_prodAssoc.symm MeasurableEquiv.prodAssoc
        have h_shear : MeasurePreserving
            (fun p : ((ℝ × E) × (ℝ × E)) × E =>
              (((p.1.1.1, p.1.1.2 - p.2), p.1.2), p.2)) volume volume := by
          have hskew : MeasurePreserving
              (fun p : E × ((ℝ × E) × (ℝ × E)) =>
                (p.1, ((p.2.1.1, p.2.1.2 - p.1), p.2.2)))
              ((volume : Measure E).prod (volume : Measure ((ℝ × E) × (ℝ × E))))
              ((volume : Measure E).prod (volume : Measure ((ℝ × E) × (ℝ × E)))) := by
            refine (MeasurePreserving.id (volume : Measure E)).skew_product
              (g := fun v (q : (ℝ × E) × (ℝ × E)) => ((q.1.1, q.1.2 - v), q.2)) ?_ ?_
            · have hm : Measurable (fun p : E × ((ℝ × E) × (ℝ × E)) =>
                  ((p.2.1.1, p.2.1.2 - p.1), p.2.2)) := by fun_prop
              exact hm
            · refine .of_forall fun v => ?_
              have hsub : MeasurePreserving (fun y : E => y - v) volume volume :=
                measurePreserving_sub_right volume v
              have h1 : MeasurePreserving (fun z : ℝ × E => (z.1, z.2 - v)) volume volume := by
                rw [Measure.volume_eq_prod]
                exact (MeasurePreserving.id (volume : Measure ℝ)).prod hsub
              have h2 : MeasurePreserving (fun q : (ℝ × E) × (ℝ × E) =>
                  ((q.1.1, q.1.2 - v), q.2)) volume volume := by
                rw [Measure.volume_eq_prod]
                exact h1.prod (MeasurePreserving.id (volume : Measure (ℝ × E)))
              exact h2.map_eq
          have hsw1 : MeasurePreserving Prod.swap
              (volume : Measure (((ℝ × E) × (ℝ × E)) × E))
              ((volume : Measure E).prod (volume : Measure ((ℝ × E) × (ℝ × E)))) := by
            rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
          have hsw2 : MeasurePreserving Prod.swap
              ((volume : Measure E).prod (volume : Measure ((ℝ × E) × (ℝ × E))))
              (volume : Measure (((ℝ × E) × (ℝ × E)) × E)) := by
            rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
          exact (hsw2.comp hskew).comp hsw1
        exact h_shear.comp h_assoc
      simpa [Function.comp_def, Prod.sub_def, mul_assoc, mul_comm, mul_left_comm, sub_right_comm]
        using hmap.integrable_comp_of_integrable hbase
    have hMF_ae : ∀ᵐ z : ℝ × E ∂volume,
        Integrable (fun w : ℝ × E => M w * F (z - w)) volume := by
      have hconv_i : Integrable (fun p : (ℝ × E) × (ℝ × E) => M p.2 * F (p.1 - p.2))
          ((volume : Measure (ℝ × E)).prod (volume : Measure (ℝ × E))) := by
        simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
          (hM_int.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hF1)
      exact hconv_i.prod_right_ae
    rw [Measure.volume_eq_prod] at hprod_int
    filter_upwards [hprod_int.prod_right_ae, hMF_ae] with z hz hMF_z
    rw [parabolicLapOp_def, convolution_lsmul, convolution_lsmul]
    have hlhs : ∫ w : ℝ × E, parabolicLapKernel d a b w • spatialHeatSmooth d δ F (z - w) =
        ∫ w : ℝ × E, ∫ v : E,
          parabolicLapKernel d a b w * heatKernel δ v * F (z.1 - w.1, z.2 - w.2 - v) := by
      refine integral_congr_ae (.of_forall fun w => ?_)
      simp only [smul_eq_mul, spatialHeatSmooth, convolution_lsmul, Prod.fst_sub, Prod.snd_sub]
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun v => by ring)
    rw [hlhs]
    rw [Measure.volume_eq_prod] at hz
    rw [← integral_prod _ hz]
    have hz_vol : Integrable (fun y : (ℝ × E) × E =>
        parabolicLapKernel d a b y.1 * heatKernel δ y.2 *
          F (z.1 - y.1.1, z.2 - y.1.2 - y.2)) volume := by
      rw [Measure.volume_eq_prod]; exact hz
    have hz_u : Integrable (fun p : ℝ × E × E =>
        parabolicLapKernel d a b (p.1, p.2.1) * heatKernel δ p.2.2 *
          F (z.1 - p.1, z.2 - p.2.1 - p.2.2)) volume :=
      (volume_preserving_prodAssoc.integrable_comp_emb
        MeasurableEquiv.prodAssoc.measurableEmbedding).1 hz_vol
    have hsplit : ∫ p : (ℝ × E) × E,
        parabolicLapKernel d a b p.1 * heatKernel δ p.2 * F (z.1 - p.1.1, z.2 - p.1.2 - p.2) =
        ∫ u : ℝ, ∫ y : E, M (u, y) * F (z.1 - u, z.2 - y) := by
      have hassoc := volume_preserving_prodAssoc.integral_comp'
        (g := fun p : ℝ × E × E =>
          parabolicLapKernel d a b (p.1, p.2.1) * heatKernel δ p.2.2 *
            F (z.1 - p.1, z.2 - p.2.1 - p.2.2))
      change ∫ p : (ℝ × E) × E,
          (fun p : ℝ × E × E =>
            parabolicLapKernel d a b (p.1, p.2.1) * heatKernel δ p.2.2 *
              F (z.1 - p.1, z.2 - p.2.1 - p.2.2)) (MeasurableEquiv.prodAssoc p) = _
      rw [hassoc]
      rw [Measure.volume_eq_prod] at hz_u ⊢
      rw [integral_prod _ hz_u]
      refine integral_congr_ae (hz_u.prod_right_ae.mono fun u hu => ?_)
      dsimp only at hu ⊢
      rw [Measure.volume_eq_prod] at hu ⊢
      have hshift : Integrable (fun q : E × E =>
          parabolicLapKernel d a b (u, q.1) * heatKernel δ (q.2 - q.1) *
            F (z.1 - u, z.2 - q.2)) ((volume : Measure E).prod (volume : Measure E)) := by
        have hmp := measurePreserving_prod_sub (volume : Measure E) (volume : Measure E)
        refine (hmp.integrable_comp_of_integrable hu).congr (.of_forall fun q => ?_)
        simp only [Function.comp_apply]
        have hsub : z.2 - q.1 - (q.2 - q.1) = z.2 - q.2 := by abel
        rw [hsub]
      rw [integral_prod _ hu]
      have hswap : ∫ x₁ : E, ∫ x₂ : E,
            parabolicLapKernel d a b (u, x₁) * heatKernel δ x₂ *
              F (z.1 - u, z.2 - x₁ - x₂) =
          ∫ x₁ : E, ∫ y : E,
            parabolicLapKernel d a b (u, x₁) * heatKernel δ (y - x₁) *
              F (z.1 - u, z.2 - y) := by
        refine integral_congr_ae (.of_forall fun x₁ => ?_)
        dsimp only
        rw [← integral_sub_right_eq_self _ x₁]
        refine integral_congr_ae (.of_forall fun y => ?_)
        dsimp only
        have hsub : z.2 - x₁ - (y - x₁) = z.2 - y := by abel
        rw [hsub]
      rw [hswap, integral_integral_swap hshift]
      refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only
      rw [integral_mul_const]
      congr 1
      by_cases hu' : a ≤ u ∧ u ≤ b
      · have hu0 : 0 < u := ha.trans_le hu'.1
        simp only [M, hu', and_self, ↓reduceIte]
        have hkeq : (fun x₁ : E => parabolicLapKernel d a b (u, x₁) * heatKernel δ (y - x₁)) =
            fun x₁ : E => Δ (heatKernel u : E → ℝ) x₁ * heatKernel δ (y - x₁) :=
          funext fun x₁ => by rw [parabolicLapKernel_of_mem (z := (u, x₁)) hu']
        rw [hkeq]
        have hsg := congrFun (laplacian_heatKernel_convolution_heatKernel (d := d) hu0 hδ) y
        simpa [convolution_lsmul] using hsg
      · simp only [M, hu', ↓reduceIte]
        have hkeq : (fun x₁ : E => parabolicLapKernel d a b (u, x₁) * heatKernel δ (y - x₁)) =
            fun _ : E => (0 : ℝ) :=
          funext fun x₁ => by rw [parabolicLapKernel_of_not_mem (z := (u, x₁)) hu', zero_mul]
        rw [hkeq, integral_zero]
    rw [← Measure.volume_eq_prod, hsplit]
    simp only [smul_eq_mul]
    rw [Measure.volume_eq_prod] at hMF_z ⊢
    exact (integral_prod (fun w : ℝ × E => M w * F (z - w)) hMF_z).symm
  rw [eLpNorm_congr_ae hconv_ae]
  refine (MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
    hM_meas.aestronglyMeasurable hFp.aestronglyMeasurable hq1).trans ?_
  calc ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ₑ * eLpNorm M 1 volume * eLpNorm F q volume
      ≤ eLpNorm M 1 volume * eLpNorm F q volume := by
        gcongr; exact mul_le_of_le_one_left' enorm_lsmul_le_one
    _ ≤ ENNReal.ofReal ((b - a) * (lapHeatL1Const d / δ)) * eLpNorm F q volume := by gcongr

/-- **Cauchy convergence as `ε ↓ 0`**: for `p ≥ 2` and `F ∈ Lᵖ(ℝ × ℝ^d)`, the truncated parabolic
Laplacian operators `parabolicLapOp d (ε n) T F` form a Cauchy sequence in `Lp` whenever
`0 < ε n ≤ T` and `ε n → 0`. -/
theorem cauchySeq_parabolicLapOp (d : ℕ) {p T : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF : MemLp F (ENNReal.ofReal p) volume)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hεT : ∀ n, ε n ≤ T)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    CauchySeq (fun n : ℕ =>
      (memLp_parabolicLapOp (hε n) (hεT n)
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)) hF).toLp
        (parabolicLapOp d (ε n) T F)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hp0 : 0 < p := by linarith
  have hp1_real : 1 ≤ p := by linarith
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1_real
  have hq0 : q ≠ 0 := by simp [q, hp0]
  have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hqtoReal : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  obtain ⟨Cnn, hCpos, hCZ⟩ := exists_lintegral_parabolicLapOp_rpow_le d hp
  set K : ℝ≥0∞ := (Cnn : ℝ≥0∞) ^ (1 / p)
  have hK_ne_top : K ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
  have hCZ_norm : ∀ {a b : ℝ}, 0 < a → a ≤ b → ∀ {G : ℝ × E → ℝ}, MemLp G q volume →
      eLpNorm (parabolicLapOp d a b G) q volume ≤ K * eLpNorm G q volume := by
    intro a b ha hab G hG
    have hbd := hCZ ha hab hG
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
        (memLp_parabolicLapOp ha hab hq1 hG).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hG.aestronglyMeasurable, hqtoReal]
    calc (∫⁻ z, ‖parabolicLapOp d a b G z‖ₑ ^ p) ^ (1 / p)
        ≤ ((Cnn : ℝ≥0∞) * ∫⁻ z, ‖G z‖ₑ ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hbd (by positivity)
      _ = K * (∫⁻ z, ‖G z‖ₑ ^ p) ^ (1 / p) := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
  rw [Metric.cauchySeq_iff]
  intro η hη
  -- Step 1: Truncate `F` to `F_R ∈ L¹ ∩ Lᵖ` with `K * ‖F - F_R‖_p < η / 3`.
  set Fseq : ℕ → ℝ × E → ℝ := fun R => (Metric.ball (0 : ℝ × E) (R : ℝ)).indicator F
  have hFseq_p : ∀ R, MemLp (Fseq R) q volume := fun R =>
    hF.indicator
      (measurableSet_ball : MeasurableSet (Metric.ball (0 : ℝ × E) (R : ℝ))).nullMeasurableSet
  have hFseq_1 : ∀ R, Integrable (Fseq R) volume := fun R => by
    have hfin : volume (Metric.ball (0 : ℝ × E) (R : ℝ)) < ∞ := MeasureTheory.measure_ball_lt_top
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℝ × E) (R : ℝ))) :=
      isFiniteMeasure_restrict.2 hfin.ne
    have hon : IntegrableOn F (Metric.ball (0 : ℝ × E) (R : ℝ)) volume :=
      (hF.restrict _).integrable hq1
    exact (integrable_indicator_iff measurableSet_ball).2 hon
  have hFR_tendsto : Tendsto (fun R : ℕ => eLpNorm (F - Fseq R) q volume) atTop (𝓝 0) := by
    have hle : ∀ R, eLpNorm (F - Fseq R) q volume =
        (∫⁻ z, ‖(F - Fseq R) z‖ₑ ^ p) ^ (1 / p) := fun R => by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
        (hF.sub (hFseq_p R)).aestronglyMeasurable, hqtoReal]
    simp_rw [hle]
    have hdom : ∫⁻ z : ℝ × E, ‖F z‖ₑ ^ p ≠ ∞ := by
      have h := hF.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hF.aestronglyMeasurable, hqtoReal] at h
      exact ((ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 1 / p)).1 h).ne
    have ht := tendsto_lintegral_of_dominated_convergence'
      (F := fun R z => ‖(F - Fseq R) z‖ₑ ^ p) (f := fun _ => (0 : ℝ≥0∞))
      (fun z : ℝ × E => ‖F z‖ₑ ^ p)
      (fun R => (hF.sub (hFseq_p R)).aestronglyMeasurable.eNorm.pow_const p)
      (fun R => .of_forall fun z => by
        by_cases hz : z ∈ Metric.ball (0 : ℝ × E) (R : ℝ)
        · simp [Fseq, Set.indicator_of_mem hz, ENNReal.zero_rpow_of_pos hp0]
        · simp [Fseq, Set.indicator_of_notMem hz])
      hdom
      (.of_forall fun z => by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
        filter_upwards [eventually_ge_atTop N] with R hR
        have hz : z ∈ Metric.ball (0 : ℝ × E) (R : ℝ) := by
          rw [Metric.mem_ball, dist_zero_right]
          exact hN.trans_le (Nat.cast_le.2 hR)
        simp [Fseq, Set.indicator_of_mem hz, ENNReal.zero_rpow_of_pos hp0])
    have hcomp := (ENNReal.continuous_rpow_const (y := 1 / p)).continuousAt.tendsto.comp
      (by simpa using ht : Tendsto (fun R => ∫⁻ z : ℝ × E, ‖(F - Fseq R) z‖ₑ ^ p) atTop (𝓝 0))
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.2 hp0)] using hcomp
  have h1_ev : ∀ᶠ R : ℕ in atTop,
      K * eLpNorm (F - Fseq R) q volume < ENNReal.ofReal (η / 3) := by
    have hmul : Tendsto (fun R => K * eLpNorm (F - Fseq R) q volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hFR_tendsto (.inr hK_ne_top)
    exact hmul.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))
  obtain ⟨R, hR_lt⟩ := h1_ev.exists
  set FR : ℝ × E → ℝ := Fseq R
  have hFR1 : Integrable FR volume := hFseq_1 R
  have hFRp : MemLp FR q volume := hFseq_p R
  -- Step 2: Smooth `FR` spatially by `K_δ` so `K * ‖FR - FR_δ‖_p < η / 3`.
  have h2_ev : ∀ᶠ k : ℕ in atTop,
      K * eLpNorm (spatialHeatSmooth d (1 / (k + 1 : ℝ)) FR - FR) q volume <
        ENNReal.ofReal (η / 3) := by
    have hmul : Tendsto (fun k : ℕ =>
        K * eLpNorm (spatialHeatSmooth d (1 / (k + 1 : ℝ)) FR - FR) q volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (tendsto_eLpNorm_spatialHeatSmooth_sub hp1_real hFRp)
        (.inr hK_ne_top)
    exact hmul.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))
  obtain ⟨k, hk_lt⟩ := h2_ev.exists
  set δ : ℝ := 1 / (k + 1 : ℝ)
  have hδ : 0 < δ := by positivity
  set FRδ : ℝ × E → ℝ := spatialHeatSmooth d δ FR
  have hFRδp : MemLp FRδ q volume := (eLpNorm_spatialHeatSmooth_le hδ hp1_real hFRp).trans_lt
    hFRp.eLpNorm_lt_top
  -- Step 3: Choose `N` so for `m, n ≥ N`, `|ε m - ε n| * (lapHeatL1Const d / δ) * ‖FR‖_p < η / 3`.
  set M_norm : ℝ := (eLpNorm FR q volume).toReal
  have hM_nn : 0 ≤ M_norm := ENNReal.toReal_nonneg
  set α : ℝ := (lapHeatL1Const d / δ) * (M_norm + 1)
  have hα : 0 < α := by have := lapHeatL1Const_pos d; positivity
  have h3_ev : ∀ᶠ n : ℕ in atTop, ε n < (η / 3) / α :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h3_ev
  refine ⟨N, fun m hm n hn => ?_⟩
  have hdist_eq : ∀ {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T),
      b < (η / 3) / α →
      eLpNorm (parabolicLapOp d a T F - parabolicLapOp d b T F) q volume < ENNReal.ofReal η := by
    intro a b ha hab hbT hb_lt
    rw [eLpNorm_congr_ae (show parabolicLapOp d a T F - parabolicLapOp d b T F =ᵐ[volume]
        parabolicLapOp d a b F from parabolicLapOp_sub_eps_ae ha hab hbT hq1 hqtop hF)]
    have hsplit : F = (F - FR) + (FR - FRδ) + FRδ := by
      ext z; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have hadd1 : parabolicLapOp d a b F =ᵐ[volume]
        parabolicLapOp d a b ((F - FR) + (FR - FRδ)) + parabolicLapOp d a b FRδ := by
      conv_lhs => rw [hsplit]
      exact parabolicLapOp_add_ae ha hab hq1 hqtop ((hF.sub hFRp).add (hFRp.sub hFRδp)) hFRδp
    have hadd2 : parabolicLapOp d a b ((F - FR) + (FR - FRδ)) =ᵐ[volume]
        parabolicLapOp d a b (F - FR) + parabolicLapOp d a b (FR - FRδ) :=
      parabolicLapOp_add_ae ha hab hq1 hqtop (hF.sub hFRp) (hFRp.sub hFRδp)
    have htri : eLpNorm (parabolicLapOp d a b F) q volume ≤
        eLpNorm (parabolicLapOp d a b (F - FR)) q volume +
          eLpNorm (parabolicLapOp d a b (FR - FRδ)) q volume +
          eLpNorm (parabolicLapOp d a b FRδ) q volume := by
      rw [eLpNorm_congr_ae hadd1]
      refine (eLpNorm_add_le hq1).trans ?_
      gcongr
      rw [eLpNorm_congr_ae hadd2]
      exact eLpNorm_add_le hq1
    have hterm1 : eLpNorm (parabolicLapOp d a b (F - FR)) q volume < ENNReal.ofReal (η / 3) :=
      (hCZ_norm ha hab (hF.sub hFRp)).trans_lt hR_lt
    have hterm2 : eLpNorm (parabolicLapOp d a b (FR - FRδ)) q volume < ENNReal.ofReal (η / 3) := by
      have hsym : eLpNorm (FR - FRδ) q volume = eLpNorm (FRδ - FR) q volume := by
        rw [← neg_sub FRδ FR, eLpNorm_neg]
      refine (hCZ_norm ha hab (hFRp.sub hFRδp)).trans_lt ?_
      rw [hsym]
      exact hk_lt
    have hterm3 : eLpNorm (parabolicLapOp d a b FRδ) q volume < ENNReal.ofReal (η / 3) := by
      have hba : b - a < (η / 3) / α := by linarith
      refine (eLpNorm_parabolicLapOp_spatialHeatSmooth_le ha hab hδ hp1_real hFR1 hFRp).trans_lt ?_
      have hFR_eq : eLpNorm FR q volume = ENNReal.ofReal M_norm :=
        (ENNReal.ofReal_toReal hFRp.eLpNorm_lt_top.ne).symm
      rw [hFR_eq, ← ENNReal.ofReal_mul (by have := lapHeatL1Const_pos d; positivity)]
      refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 ?_
      have h1 : (b - a) * (lapHeatL1Const d / δ) * M_norm ≤ (b - a) * α := by
        have hba0 : 0 ≤ b - a := sub_nonneg.2 hab
        have hL0 : 0 ≤ lapHeatL1Const d / δ := by have := lapHeatL1Const_pos d; positivity
        nlinarith
      have h2 : (b - a) * α < η / 3 := (lt_div_iff₀ hα).1 hba
      linarith
    calc eLpNorm (parabolicLapOp d a b F) q volume
        ≤ eLpNorm (parabolicLapOp d a b (F - FR)) q volume +
            eLpNorm (parabolicLapOp d a b (FR - FRδ)) q volume +
            eLpNorm (parabolicLapOp d a b FRδ) q volume := htri
      _ < ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) :=
          ENNReal.add_lt_add (ENNReal.add_lt_add hterm1 hterm2) hterm3
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hdist_edist : dist
      ((memLp_parabolicLapOp (hε m) (hεT m) hq1 hF).toLp (parabolicLapOp d (ε m) T F))
      ((memLp_parabolicLapOp (hε n) (hεT n) hq1 hF).toLp (parabolicLapOp d (ε n) T F)) =
      (eLpNorm (parabolicLapOp d (ε m) T F - parabolicLapOp d (ε n) T F) q volume).toReal := by
    rw [dist_edist, Lp.edist_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [(memLp_parabolicLapOp (hε m) (hεT m) hq1 hF).coeFn_toLp,
      (memLp_parabolicLapOp (hε n) (hεT n) hq1 hF).coeFn_toLp] with z hz1 hz2
    simp only [Pi.sub_apply, hz1, hz2]
  rw [hdist_edist]
  have hlt_enn : eLpNorm (parabolicLapOp d (ε m) T F - parabolicLapOp d (ε n) T F) q volume <
      ENNReal.ofReal η := by
    rcases le_total (ε m) (ε n) with hmn | hnm
    · exact hdist_eq (hε m) hmn (hεT n) (hN n hn)
    · rw [← neg_sub (parabolicLapOp d (ε n) T F), eLpNorm_neg]
      exact hdist_eq (hε n) hnm (hεT m) (hN m hm)
  rw [← ENNReal.ofReal_toReal hlt_enn.ne_top] at hlt_enn
  exact (ENNReal.ofReal_lt_ofReal_iff hη).1 hlt_enn

/-- **Existence of the `Lᵖ` limit as `ε ↓ 0`** (without needing a `Fact` instance at call sites):
for `p ≥ 2` and `F ∈ Lᵖ(ℝ × ℝ^d)`, `parabolicLapOp d (ε n) T F` converges in `Lᵖ` to a limit `G`
satisfying the same Calderón–Zygmund `Lᵖ` bound. -/
theorem exists_tendsto_eLpNorm_parabolicLapOp (d : ℕ) {p T : ℝ} (hp : 2 ≤ p)
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF : MemLp F (ENNReal.ofReal p) volume)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hεT : ∀ n, ε n ≤ T)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    ∃ G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp G (ENNReal.ofReal p) volume ∧
      Tendsto (fun n : ℕ =>
        eLpNorm (parabolicLapOp d (ε n) T F - G) (ENNReal.ofReal p) volume)
        atTop (𝓝 0) := by
  have hq1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hq1⟩
  have hcauchy := cauchySeq_parabolicLapOp d hp hF hε hεT hlim
  obtain ⟨gLp, hgLp⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨gLp, Lp.memLp gLp, ?_⟩
  have heq : Tendsto (fun n : ℕ =>
      edist ((memLp_parabolicLapOp (hε n) (hεT n) hq1 hF).toLp (parabolicLapOp d (ε n) T F)) gLp)
      atTop (𝓝 0) := by
    have hd := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_iff_dist_tendsto_zero.1 hgLp)
    simpa only [Function.comp_def, ← edist_dist, ENNReal.ofReal_zero] using hd
  refine heq.congr fun n => ?_
  rw [Lp.edist_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [(memLp_parabolicLapOp (hε n) (hεT n) hq1 hF).coeFn_toLp] with z hz
  simp only [Pi.sub_apply, hz]

end ParabolicLapLimit

/-! ### Section 2: Parabolic heat potential `parabolicHeatOp` and its Young `Lᵖ` bound -/

section ParabolicHeatOp

variable {d : ℕ}

private local instance (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Space-time parabolic heat kernel `1_{(0, T]}(u) K_u(y)`. -/
noncomputable def parabolicHeatKernel (d : ℕ) (T : ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < z.1 ∧ z.1 ≤ T then heatKernel z.1 z.2 else 0

@[simp]
theorem parabolicHeatKernel_of_not_mem {d : ℕ} {T : ℝ} {z : ℝ × EuclideanSpace ℝ (Fin d)}
    (hz : ¬ (0 < z.1 ∧ z.1 ≤ T)) :
    parabolicHeatKernel d T z = 0 := by
  simp [parabolicHeatKernel, hz]

theorem measurable_parabolicHeatKernel (d : ℕ) (T : ℝ) :
    Measurable (parabolicHeatKernel d T) := by
  have hset : MeasurableSet {z : ℝ × EuclideanSpace ℝ (Fin d) | 0 < z.1 ∧ z.1 ≤ T} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have heq : parabolicHeatKernel d T =
      {z : ℝ × EuclideanSpace ℝ (Fin d) | 0 < z.1 ∧ z.1 ≤ T}.indicator
        (fun z => heatKernel z.1 z.2) := by
    ext z; simp [parabolicHeatKernel, Set.indicator]
  rw [heq]
  exact (measurable_heatKernel_uncurry d).indicator hset

private lemma lintegral_enorm_parabolicHeatKernel_eq (T : ℝ) :
    ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), ‖parabolicHeatKernel d T z‖ₑ = ENNReal.ofReal T := by
  rw [Measure.volume_eq_prod,
    lintegral_prod _ (measurable_parabolicHeatKernel d T).eNorm.aemeasurable]
  have hinner : ∀ u : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖parabolicHeatKernel d T (u, y)‖ₑ =
      (Ioc 0 T).indicator (fun _ => (1 : ℝ≥0∞)) u := by
    intro u
    by_cases hu : u ∈ Ioc 0 T
    · rw [Set.indicator_of_mem hu]
      have h1 : ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖parabolicHeatKernel d T (u, y)‖ₑ =
          ENNReal.ofReal (∫ y : EuclideanSpace ℝ (Fin d), heatKernel u y) := by
        rw [ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel hu.1)
          (.of_forall fun y => (heatKernel_pos hu.1 y).le)]
        refine lintegral_congr fun y => ?_
        simp only [parabolicHeatKernel, hu.1, hu.2, and_self, ↓reduceIte]
        rw [← ofReal_norm, Real.norm_of_nonneg (heatKernel_pos hu.1 y).le]
      rw [h1, integral_heatKernel hu.1, ENNReal.ofReal_one]
    · rw [Set.indicator_of_notMem hu]
      have h0 : ∀ y : EuclideanSpace ℝ (Fin d), parabolicHeatKernel d T (u, y) = 0 := fun y => by
        simp [parabolicHeatKernel, show ¬ (0 < u ∧ u ≤ T) from hu]
      simp [h0]
  simp_rw [hinner, lintegral_indicator_const measurableSet_Ioc, one_mul, Real.volume_Ioc, sub_zero]

theorem integrable_parabolicHeatKernel {T : ℝ} (_hT : 0 ≤ T) :
    Integrable (parabolicHeatKernel d T) volume := by
  refine ⟨(measurable_parabolicHeatKernel d T).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_enorm_parabolicHeatKernel_eq]
  exact ENNReal.ofReal_lt_top

theorem eLpNorm_one_parabolicHeatKernel {T : ℝ} (_hT : 0 ≤ T) :
    eLpNorm (parabolicHeatKernel d T) 1 volume = ENNReal.ofReal T := by
  rw [eLpNorm_one_eq_lintegral_eNorm (measurable_parabolicHeatKernel d T).aestronglyMeasurable,
    lintegral_enorm_parabolicHeatKernel_eq]

/-- Parabolic heat potential operator `P_T F = (1_{(0, T]} K) ⋆ F`. -/
noncomputable def parabolicHeatOp (d : ℕ) (T : ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
  parabolicHeatKernel d T ⋆ F

@[simp]
theorem parabolicHeatOp_zero (d : ℕ) (T : ℝ) :
    parabolicHeatOp d T 0 = 0 := by
  ext z
  simp [parabolicHeatOp, convolution_lsmul]

theorem aestronglyMeasurable_parabolicHeatOp {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (parabolicHeatOp d T F) volume :=
  (integrable_parabolicHeatKernel hT).aestronglyMeasurable.convolution
    (ContinuousLinearMap.lsmul ℝ ℝ) hF

theorem eLpNorm_parabolicHeatOp_le {T : ℝ} (hT : 0 ≤ T) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF : AEStronglyMeasurable F volume) :
    eLpNorm (parabolicHeatOp d T F) q volume ≤ ENNReal.ofReal T * eLpNorm F q volume := by
  refine (MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
    (integrable_parabolicHeatKernel hT).aestronglyMeasurable hF hq).trans ?_
  rw [eLpNorm_one_parabolicHeatKernel hT]
  gcongr
  exact mul_le_of_le_one_left' enorm_lsmul_le_one

theorem memLp_parabolicHeatOp {T : ℝ} (hT : 0 ≤ T) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF : MemLp F q volume) :
    MemLp (parabolicHeatOp d T F) q volume :=
  (eLpNorm_parabolicHeatOp_le hT hq hF.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.eLpNorm_lt_top)

/-- Young `Lᵖ` bound for the parabolic heat potential: `∫ |P_T F|ᵖ ≤ Tᵖ ∫ |F|ᵖ`. -/
theorem lintegral_parabolicHeatOp_rpow_le {T p : ℝ} (hT : 0 ≤ T) (hp : 1 ≤ p)
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF : AEStronglyMeasurable F volume) :
    ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), ‖parabolicHeatOp d T F z‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal (T ^ p) * ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), ‖F z‖ₑ ^ p ∂volume := by
  have hp0 : 0 < p := by linarith
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hq0 : q ≠ 0 := by simp [q, hp0]
  have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hqtoReal : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hle := eLpNorm_parabolicHeatOp_le hT hq1 hF
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
      (aestronglyMeasurable_parabolicHeatOp hT hF),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hF, hqtoReal] at hle
  have hpow := ENNReal.rpow_le_rpow hle hp0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hT hp0.le] at hpow
  exact hpow

end ParabolicHeatOp

end ProbabilityTheory
