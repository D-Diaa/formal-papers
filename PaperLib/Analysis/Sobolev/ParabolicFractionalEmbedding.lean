/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.BallFractionalGN
public import Mathlib.MeasureTheory.Function.EssSup

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Parabolic Fractional Sobolev Embeddings on Space-Time Cylinders

This module establishes the parabolic space-time fractional Sobolev embedding on cylinders
`B_ρ(x₀) × (t₁, t₂)` over any finite-dimensional nontrivial real normed space `E` equipped with an
additive Haar measure `μ`.

All results hold under standard Lean axioms uniformly across every spatial dimension
`d = Module.finrank ℝ E ≥ 1`, every fractional order `s > 0`, and every integrability exponent
`1 ≤ p < ∞` — covering the subcritical (`s * p < d`), critical (`s * p = d`), and supercritical
(`s * p > d`) regimes simultaneously. Integrating the spatial fractional Gagliardo--Nirenberg
estimate from `PaperLib.Analysis.Sobolev.BallFractionalGN` over `t ∈ (t₁, t₂)` and factoring out
the essential supremum of the spatial `L²` average yields the parabolic fractional Sobolev embedding
used in De Giorgi--Moser iteration for nonlocal parabolic equations (Strömqvist 2019;
Ding--Zhang--Zhou 2021).

## Main declarations

* `MeasureTheory.exists_parabolic_fractionalSobolev_ball_lintegral`: extended-nonnegative
  parabolic fractional Sobolev inequality on `B_ρ(x₀) × (t₁, t₂)` with the `ℝ≥0∞`-valued `essSup`
  of spatial `L²` averages.
* `MeasureTheory.exists_parabolic_fractionalSobolev_ball_toReal`: real-valued parabolic
  fractional Sobolev inequality guarded by finiteness of the `ℝ≥0∞`-valued `L^∞_t L²_x` essential
  supremum.
* `MeasureTheory.exists_parabolic_fractionalSobolev_ball`: real-valued parabolic fractional
  Sobolev inequality using the real-valued `essSup` of spatial `L²` averages.
* `MeasureTheory.exists_parabolic_fractionalSobolev_ball_linear_witness`: concrete non-vacuity
  witness on `B_1(0) × (0, 1)` in `EuclideanSpace ℝ (Fin 2) × ℝ` confirming joint hypothesis
  satisfiability and strict positivity of all terms.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set
open scoped ENNReal NNReal

/-! ### Section 1: Parabolic Fractional Sobolev Inequality on Space-Time Cylinders -/

section ParabolicFractionalSobolev

private lemma setAverage_nonneg' {α : Type*} [MeasurableSpace α] {μ₀ : Measure α} {s : Set α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ ⨍ x in s, f x ∂μ₀ := by
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg hf)

private lemma lintegral_div_const' {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    (f : α → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ 0) :
    ∫⁻ x, f x / c ∂μ₀ = (∫⁻ x, f x ∂μ₀) / c := by
  simp_rw [ENNReal.div_eq_inv_mul]
  exact lintegral_const_mul' c⁻¹ f (ENNReal.inv_ne_top.mpr hc)

private lemma parabolic_slice_aemeasurable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x₀ : E} {ρ t₁ t₂ s p : ℝ}
    {u : E × ℝ → ℝ}
    (hu : AEMeasurable u
      ((μ.restrict (Metric.ball x₀ ρ)).prod (volume.restrict (Set.Ioo t₁ t₂)))) :
    let B : Set E := Metric.ball x₀ ρ
    let I : Set ℝ := Set.Ioo t₁ t₂
    let d : ℕ := Module.finrank ℝ E
    (∀ᵐ t ∂volume.restrict I, AEMeasurable (fun x ↦ u (x, t)) (μ.restrict B)) ∧
    AEMeasurable
      (fun t ↦ (∫⁻ x in B, ENNReal.ofReal (|u (x, t)| ^ p) ∂μ) / μ B)
      (volume.restrict I) ∧
    AEMeasurable
      (fun t ↦ (∫⁻ x in B, ∫⁻ y in B,
          ENNReal.ofReal (|u (x, t) - u (y, t)| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p)) ∂μ ∂μ) /
        μ B)
      (volume.restrict I) := by
  intro B I d
  have hB_fin : IsFiniteMeasure (μ.restrict B) :=
    ⟨by simpa using Metric.isBounded_ball.measure_lt_top⟩
  have hI_fin : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using measure_Ioo_lt_top⟩
  set u' : E × ℝ → ℝ := hu.mk u
  have hu'_meas : Measurable u' := hu.measurable_mk
  have hu_ae : ∀ᵐ t ∂volume.restrict I, ∀ᵐ x ∂μ.restrict B, u (x, t) = u' (x, t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := volume.restrict I)
        (ν := μ.restrict B)).quasiMeasurePreserving.ae hu.ae_eq_mk)
  have hslice : ∀ᵐ t ∂volume.restrict I, AEMeasurable (fun x ↦ u (x, t)) (μ.restrict B) := by
    filter_upwards [hu_ae] with t ht
    exact ⟨fun x ↦ u' (x, t), hu'_meas.comp (measurable_id.prodMk measurable_const), ht⟩
  have hLp_meas : AEMeasurable
      (fun t ↦ (∫⁻ x in B, ENNReal.ofReal (|u (x, t)| ^ p) ∂μ) / μ B) (volume.restrict I) := by
    have hf : Measurable
        (Function.uncurry fun (x : E) (t : ℝ) ↦ ENNReal.ofReal (|u' (x, t)| ^ p)) := by
      simpa only [Function.uncurry_def, Real.norm_eq_abs] using
        (hu'_meas.norm.pow_const p).ennreal_ofReal
    refine ⟨_, (hf.lintegral_prod_left (μ := μ.restrict B)).div_const (μ B), ?_⟩
    filter_upwards [hu_ae] with t ht
    congr 1; exact lintegral_congr_ae (by filter_upwards [ht] with x hx; simp [hx])
  have hgag_meas : AEMeasurable
      (fun t ↦ (∫⁻ x in B, ∫⁻ y in B,
          ENNReal.ofReal (|u (x, t) - u (y, t)| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p)) ∂μ ∂μ) /
        μ B) (volume.restrict I) := by
    set f₁ : (E × ℝ) → E → ℝ≥0∞ := fun z y ↦
      ENNReal.ofReal (|u' (z.1, z.2) - u' (y, z.2)| ^ p / ‖z.1 - y‖ ^ ((d : ℝ) + s * p))
    have hf₁_meas : Measurable (Function.uncurry f₁) := by
      have h1 : Measurable (fun w : (E × ℝ) × E ↦ u' (w.1.1, w.1.2)) :=
        hu'_meas.comp measurable_fst
      have h2 : Measurable (fun w : (E × ℝ) × E ↦ u' (w.2, w.1.2)) :=
        hu'_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
      have h3 : Measurable (fun w : (E × ℝ) × E ↦ ‖w.1.1 - w.2‖ ^ ((d : ℝ) + s * p)) :=
        (((measurable_fst.comp measurable_fst).sub measurable_snd).norm).pow_const _
      exact (((h1.sub h2).norm.pow_const p).div h3).ennreal_ofReal
    have hg₁ : Measurable (Function.uncurry fun (x : E) (t : ℝ) ↦
        ∫⁻ y in B, f₁ (x, t) y ∂μ) := hf₁_meas.lintegral_prod_right'
    refine ⟨_, (hg₁.lintegral_prod_left (μ := μ.restrict B)).div_const (μ B), ?_⟩
    filter_upwards [hu_ae] with t ht
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [ht] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [ht] with y hy
    simp only [f₁, hx, hy]
  exact ⟨hslice, hLp_meas, hgag_meas⟩

/-- Extended-nonnegative parabolic fractional Sobolev inequality on space-time cylinders
`B_ρ(x₀) × (t₁, t₂)`. Holds uniformly across all `d ≥ 1`, `s > 0`, and `p ≥ 1`, with constant
`C > 0` independent of `x₀`, `ρ`, `t₁`, `t₂`, and `u`. -/
theorem exists_parabolic_fractionalSobolev_ball_lintegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p) :
    ∃ C > (0 : ℝ), ∀ (x₀ : E) (ρ t₁ t₂ : ℝ), 0 < ρ → t₁ < t₂ → ∀ (u : E × ℝ → ℝ),
      AEMeasurable u
        ((μ.restrict (Metric.ball x₀ ρ)).prod (volume.restrict (Set.Ioo t₁ t₂))) →
      ∫⁻ t in Set.Ioo t₁ t₂,
        (∫⁻ x in Metric.ball x₀ ρ,
            ENNReal.ofReal (|u (x, t)| ^ (p * (1 + 2 * s / Module.finrank ℝ E))) ∂μ) /
          μ (Metric.ball x₀ ρ) ∂volume ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (ρ ^ (s * p)) *
            ∫⁻ t in Set.Ioo t₁ t₂,
              (∫⁻ x in Metric.ball x₀ ρ, ∫⁻ y in Metric.ball x₀ ρ,
                  ENNReal.ofReal
                    (|u (x, t) - u (y, t)| ^ p /
                      ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)) ∂μ ∂μ) /
                μ (Metric.ball x₀ ρ) ∂volume +
            ∫⁻ t in Set.Ioo t₁ t₂,
              (∫⁻ x in Metric.ball x₀ ρ, ENNReal.ofReal (|u (x, t)| ^ p) ∂μ) /
                μ (Metric.ball x₀ ρ) ∂volume) *
          (essSup
            (fun t ↦
              (∫⁻ x in Metric.ball x₀ ρ, ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ) /
                μ (Metric.ball x₀ ρ))
            (volume.restrict (Set.Ioo t₁ t₂))) ^ (s * p / Module.finrank ℝ E) := by
  obtain ⟨C, hC, hGN⟩ := exists_ball_fractionalGagliardoNirenberg_lintegral (μ := μ) hs hp
  refine ⟨C, hC, ?_⟩
  intro x₀ ρ t₁ t₂ hρ _ht u hu
  set d : ℕ := Module.finrank ℝ E
  set B : Set E := Metric.ball x₀ ρ
  set I : Set ℝ := Set.Ioo t₁ t₂
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨hslice, hLp_meas, hgag_meas⟩ := parabolic_slice_aemeasurable (s := s) (p := p) hu
  set E_sup : ℝ≥0∞ := essSup
    (fun t ↦ (∫⁻ x in B, ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ) / μ B) (volume.restrict I)
  set F_gag : ℝ → ℝ≥0∞ := fun t ↦
    (∫⁻ x in B, ∫⁻ y in B,
      ENNReal.ofReal (|u (x, t) - u (y, t)| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p)) ∂μ ∂μ) / μ B
  set F_p : ℝ → ℝ≥0∞ := fun t ↦ (∫⁻ x in B, ENNReal.ofReal (|u (x, t)| ^ p) ∂μ) / μ B
  have hsum_meas : AEMeasurable
      (fun t ↦ ENNReal.ofReal (ρ ^ (s * p)) * F_gag t + F_p t) (volume.restrict I) :=
    (hgag_meas.const_mul _).add hLp_meas
  have hpt : ∀ᵐ t ∂volume.restrict I,
      (∫⁻ x in B, ENNReal.ofReal (|u (x, t)| ^ (p * (1 + 2 * s / d))) ∂μ) / μ B ≤
        ENNReal.ofReal C * (ENNReal.ofReal (ρ ^ (s * p)) * F_gag t + F_p t) *
          E_sup ^ (s * p / d) := by
    filter_upwards [hslice, ENNReal.ae_le_essSup (μ := volume.restrict I)
      (fun t ↦ (∫⁻ x in B, ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ) / μ B)] with t htu ht_sup
    exact (hGN x₀ ρ hρ (fun x ↦ u (x, t)) htu).trans (by gcongr)
  calc
    ∫⁻ t in I, (∫⁻ x in B, ENNReal.ofReal (|u (x, t)| ^ (p * (1 + 2 * s / d))) ∂μ) / μ B ∂volume
        ≤ ∫⁻ t in I, ENNReal.ofReal C * (ENNReal.ofReal (ρ ^ (s * p)) * F_gag t + F_p t) *
            E_sup ^ (s * p / d) ∂volume := lintegral_mono_ae hpt
    _ = ENNReal.ofReal C *
          (ENNReal.ofReal (ρ ^ (s * p)) * ∫⁻ t in I, F_gag t ∂volume +
            ∫⁻ t in I, F_p t ∂volume) * E_sup ^ (s * p / d) := by
      rw [lintegral_mul_const'' _ (hsum_meas.const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_right' _ hLp_meas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma ofReal_setIntegral_setAverage_prod_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x₀ : E} {ρ t₁ t₂ : ℝ} (hρ : 0 < ρ)
    {f : E × ℝ → ℝ} (hf_nn : ∀ z, 0 ≤ f z)
    (hf : IntegrableOn f (Metric.ball x₀ ρ ×ˢ Set.Ioo t₁ t₂) (μ.prod volume)) :
    ∫⁻ t in Set.Ioo t₁ t₂,
        (∫⁻ x in Metric.ball x₀ ρ, ENNReal.ofReal (f (x, t)) ∂μ) / μ (Metric.ball x₀ ρ) ∂volume =
      ENNReal.ofReal (∫ t in Set.Ioo t₁ t₂, ⨍ x in Metric.ball x₀ ρ, f (x, t) ∂μ ∂volume) := by
  set B : Set E := Metric.ball x₀ ρ
  set I : Set ℝ := Set.Ioo t₁ t₂
  have hB0 : μ B ≠ 0 := (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hρ)).ne'
  have hB_top : μ B ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hB_real_pos : 0 < μ.real B := ENNReal.toReal_pos hB0 hB_top
  have hB_fin : IsFiniteMeasure (μ.restrict B) :=
    ⟨by simpa using Metric.isBounded_ball.measure_lt_top⟩
  have hI_fin : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using measure_Ioo_lt_top⟩
  have hf_prod : Integrable f ((μ.restrict B).prod (volume.restrict I)) := by
    rwa [Measure.prod_restrict]
  have hreal_eq : ∫ t in I, ⨍ x in B, f (x, t) ∂μ ∂volume =
      (μ.real B)⁻¹ * ∫ z in B ×ˢ I, f z ∂(μ.prod volume) := by
    simp_rw [setAverage_eq, smul_eq_mul, integral_const_mul]
    rw [← integral_prod_symm f hf_prod, Measure.prod_restrict]
  have hlin_eq : ∫⁻ t in I, (∫⁻ x in B, ENNReal.ofReal (f (x, t)) ∂μ) / μ B ∂volume =
      (∫⁻ z in B ×ˢ I, ENNReal.ofReal (f z) ∂(μ.prod volume)) / μ B := by
    rw [lintegral_div_const' _ hB0,
      ← lintegral_prod_symm (fun z ↦ ENNReal.ofReal (f z)) (hf_prod.aemeasurable.ennreal_ofReal),
      Measure.prod_restrict]
  rw [hlin_eq, hreal_eq, ENNReal.ofReal_mul (inv_nonneg.mpr hB_real_pos.le),
    ENNReal.ofReal_inv_of_pos hB_real_pos, Measure.real, ENNReal.ofReal_toReal hB_top,
    ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf_nn), ENNReal.div_eq_inv_mul]

private lemma ofReal_setIntegral_gagliardo_prod_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x₀ : E} {ρ t₁ t₂ : ℝ} (hρ : 0 < ρ)
    {K : (E × E) × ℝ → ℝ} (hK_nn : ∀ z, 0 ≤ K z)
    (hK : IntegrableOn K
      ((Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) ×ˢ Set.Ioo t₁ t₂) ((μ.prod μ).prod volume)) :
    ∫⁻ t in Set.Ioo t₁ t₂,
        (∫⁻ x in Metric.ball x₀ ρ, ∫⁻ y in Metric.ball x₀ ρ,
          ENNReal.ofReal (K ((x, y), t)) ∂μ ∂μ) / μ (Metric.ball x₀ ρ) ∂volume =
      ENNReal.ofReal (∫ t in Set.Ioo t₁ t₂, ∫ x in Metric.ball x₀ ρ, ⨍ y in Metric.ball x₀ ρ,
        K ((x, y), t) ∂μ ∂μ ∂volume) := by
  set B : Set E := Metric.ball x₀ ρ
  set I : Set ℝ := Set.Ioo t₁ t₂
  have hB0 : μ B ≠ 0 := (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hρ)).ne'
  have hB_top : μ B ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hB_real_pos : 0 < μ.real B := ENNReal.toReal_pos hB0 hB_top
  have hB_fin : IsFiniteMeasure (μ.restrict B) :=
    ⟨by simpa using Metric.isBounded_ball.measure_lt_top⟩
  have hI_fin : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using measure_Ioo_lt_top⟩
  have hK_prod : Integrable K (((μ.restrict B).prod (μ.restrict B)).prod (volume.restrict I)) := by
    rwa [Measure.prod_restrict, Measure.prod_restrict]
  have hK_slice : ∀ᵐ t ∂volume.restrict I,
      Integrable (fun z : E × E ↦ K (z, t)) ((μ.restrict B).prod (μ.restrict B)) :=
    hK_prod.prod_left_ae
  have hreal_eq : ∫ t in I, ∫ x in B, ⨍ y in B, K ((x, y), t) ∂μ ∂μ ∂volume =
      (μ.real B)⁻¹ * ∫ z in (B ×ˢ B) ×ˢ I, K z ∂((μ.prod μ).prod volume) := by
    have hcongr : ∫ t in I, ∫ x in B, ⨍ y in B, K ((x, y), t) ∂μ ∂μ ∂volume =
        ∫ t in I, (μ.real B)⁻¹ * ∫ z : E × E, K (z, t) ∂((μ.restrict B).prod (μ.restrict B))
          ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hK_slice] with t ht
      simp_rw [setAverage_eq, smul_eq_mul, integral_const_mul]; rw [integral_prod _ ht]
    rw [hcongr, integral_const_mul, ← integral_prod_symm K hK_prod,
      Measure.prod_restrict, Measure.prod_restrict]
  have hlin_eq : ∫⁻ t in I,
      (∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal (K ((x, y), t)) ∂μ ∂μ) / μ B ∂volume =
      (∫⁻ z in (B ×ˢ B) ×ˢ I, ENNReal.ofReal (K z) ∂((μ.prod μ).prod volume)) / μ B := by
    have hslice_eq : ∫⁻ t in I,
        (∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal (K ((x, y), t)) ∂μ ∂μ) ∂volume =
        ∫⁻ t in I, ∫⁻ z : E × E, ENNReal.ofReal (K (z, t)) ∂((μ.restrict B).prod (μ.restrict B))
          ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [hK_slice] with t ht
      exact (lintegral_prod _ ht.aemeasurable.ennreal_ofReal).symm
    rw [lintegral_div_const' _ hB0, hslice_eq,
      ← lintegral_prod_symm (fun z ↦ ENNReal.ofReal (K z)) (hK_prod.aemeasurable.ennreal_ofReal),
      Measure.prod_restrict, Measure.prod_restrict]
  rw [hlin_eq, hreal_eq, ENNReal.ofReal_mul (inv_nonneg.mpr hB_real_pos.le),
    ENNReal.ofReal_inv_of_pos hB_real_pos, Measure.real, ENNReal.ofReal_toReal hB_top,
    ofReal_integral_eq_lintegral_ofReal hK (ae_of_all _ hK_nn), ENNReal.div_eq_inv_mul]

/-- Real-valued parabolic fractional Sobolev inequality on `B_ρ(x₀) × (t₁, t₂)`, guarded directly
by finiteness of the `ℝ≥0∞`-valued essential supremum of spatial `L²` averages. Returns both
space-time integrability at exponent `p * (1 + 2 * s / d)` and the parabolic estimate. -/
theorem exists_parabolic_fractionalSobolev_ball_toReal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p) :
    ∃ C > (0 : ℝ), ∀ (x₀ : E) (ρ t₁ t₂ : ℝ), 0 < ρ → t₁ < t₂ → ∀ (u : E × ℝ → ℝ),
      AEMeasurable u
        ((μ.restrict (Metric.ball x₀ ρ)).prod (volume.restrict (Set.Ioo t₁ t₂))) →
      IntegrableOn (fun z : E × ℝ ↦ |u z| ^ p)
        (Metric.ball x₀ ρ ×ˢ Set.Ioo t₁ t₂) (μ.prod volume) →
      IntegrableOn
        (fun z : (E × E) × ℝ ↦
          |u (z.1.1, z.2) - u (z.1.2, z.2)| ^ p /
            ‖z.1.1 - z.1.2‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
        ((Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) ×ˢ Set.Ioo t₁ t₂) ((μ.prod μ).prod volume) →
      essSup
        (fun t ↦
          (∫⁻ x in Metric.ball x₀ ρ, ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ) /
            μ (Metric.ball x₀ ρ))
        (volume.restrict (Set.Ioo t₁ t₂)) ≠ ⊤ →
      IntegrableOn
        (fun z : E × ℝ ↦ |u z| ^ (p * (1 + 2 * s / Module.finrank ℝ E)))
        (Metric.ball x₀ ρ ×ˢ Set.Ioo t₁ t₂) (μ.prod volume) ∧
      ∫ t in Set.Ioo t₁ t₂, ⨍ x in Metric.ball x₀ ρ,
          |u (x, t)| ^ (p * (1 + 2 * s / Module.finrank ℝ E)) ∂μ ∂volume ≤
        C * (ρ ^ (s * p) *
            ∫ t in Set.Ioo t₁ t₂, ∫ x in Metric.ball x₀ ρ, ⨍ y in Metric.ball x₀ ρ,
              |u (x, t) - u (y, t)| ^ p /
                ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) ∂μ ∂μ ∂volume +
            ∫ t in Set.Ioo t₁ t₂, ⨍ x in Metric.ball x₀ ρ, |u (x, t)| ^ p ∂μ ∂volume) *
          (essSup
            (fun t ↦
              (∫⁻ x in Metric.ball x₀ ρ, ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ) /
                μ (Metric.ball x₀ ρ))
            (volume.restrict (Set.Ioo t₁ t₂))).toReal ^ (s * p / Module.finrank ℝ E) := by
  obtain ⟨C, hC, hPar⟩ := exists_parabolic_fractionalSobolev_ball_lintegral (μ := μ) hs hp
  refine ⟨C, hC, ?_⟩
  intro x₀ ρ t₁ t₂ hρ ht u hu hup hugag hu2_fin
  set d : ℕ := Module.finrank ℝ E
  set B : Set E := Metric.ball x₀ ρ
  set I : Set ℝ := Set.Ioo t₁ t₂
  set q : ℝ := p * (1 + 2 * s / d)
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hB0 : μ B ≠ 0 := (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hρ)).ne'
  have hB_top : μ B ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  set K : (E × E) × ℝ → ℝ := fun z ↦
    |u (z.1.1, z.2) - u (z.1.2, z.2)| ^ p / ‖z.1.1 - z.1.2‖ ^ ((d : ℝ) + s * p)
  have hK_nn : ∀ z, 0 ≤ K z := fun z ↦
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hp_eq := ofReal_setIntegral_setAverage_prod_eq hρ (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    hup
  have hgag_eq := ofReal_setIntegral_gagliardo_prod_eq hρ hK_nn hugag
  set E_sup : ℝ≥0∞ := essSup
    (fun t ↦ (∫⁻ x in B, ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ) / μ B) (volume.restrict I)
  have hE_eq : essSup
      (fun t ↦ (∫⁻ x in Metric.ball x₀ ρ, ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ) /
        μ (Metric.ball x₀ ρ))
      (volume.restrict (Set.Ioo t₁ t₂)) = ENNReal.ofReal E_sup.toReal :=
    (ENNReal.ofReal_toReal hu2_fin).symm
  have hrhs_nn_gag : 0 ≤ ∫ t in I, ∫ x in B, ⨍ y in B, K ((x, y), t) ∂μ ∂μ ∂volume :=
    integral_nonneg fun t ↦ integral_nonneg fun x ↦ setAverage_nonneg' fun y ↦ hK_nn ((x, y), t)
  have hrhs_nn_p : 0 ≤ ∫ t in I, ⨍ x in B, |u (x, t)| ^ p ∂μ ∂volume :=
    integral_nonneg fun t ↦ setAverage_nonneg' fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  set R : ℝ := C * (ρ ^ (s * p) *
      (∫ t in I, ∫ x in B, ⨍ y in B, K ((x, y), t) ∂μ ∂μ ∂volume) +
      ∫ t in I, ⨍ x in B, |u (x, t)| ^ p ∂μ ∂volume) * E_sup.toReal ^ (s * p / d)
  have hR_nn : 0 ≤ R := mul_nonneg (mul_nonneg hC.le
    (add_nonneg (mul_nonneg (Real.rpow_nonneg hρ.le _) hrhs_nn_gag) hrhs_nn_p))
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hlhs_le : ∫⁻ t in I,
      (∫⁻ x in B, ENNReal.ofReal (|u (x, t)| ^ q) ∂μ) / μ B ∂volume ≤ ENNReal.ofReal R := by
    refine (hPar x₀ ρ t₁ t₂ hρ ht u hu).trans_eq ?_
    rw [hp_eq, hgag_eq, hE_eq,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _),
      ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hρ.le _) hrhs_nn_gag) hrhs_nn_p,
      ← ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_mul (mul_nonneg hC.le
        (add_nonneg (mul_nonneg (Real.rpow_nonneg hρ.le _) hrhs_nn_gag) hrhs_nn_p))]
  have huq_int : IntegrableOn (fun z : E × ℝ ↦ |u z| ^ q) (B ×ˢ I) (μ.prod volume) := by
    have hu_res : AEMeasurable u ((μ.prod volume).restrict (B ×ˢ I)) := by
      rwa [← Measure.prod_restrict]
    have hq_m : AEMeasurable (fun z : E × ℝ ↦ ENNReal.ofReal (|u z| ^ q))
        ((μ.prod volume).restrict (B ×ˢ I)) := by
      simpa only [Real.norm_eq_abs] using (hu_res.norm.pow_const q).ennreal_ofReal
    refine ⟨(hu_res.norm.pow_const q).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show ∫⁻ z in B ×ˢ I, ‖|u z| ^ q‖ₑ ∂(μ.prod volume) =
      ∫⁻ z in B ×ˢ I, ENNReal.ofReal (|u z| ^ q) ∂(μ.prod volume) from
        lintegral_congr fun z ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
      setLIntegral_prod_symm _ hq_m]
    rw [lintegral_div_const' _ hB0,
      ENNReal.div_le_iff_le_mul (Or.inl hB0) (Or.inl hB_top)] at hlhs_le
    exact hlhs_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB_top.lt_top)
  refine ⟨huq_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hR_nn,
    ← ofReal_setIntegral_setAverage_prod_eq hρ (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) huq_int]
  exact hlhs_le

/-- Real-valued parabolic fractional Sobolev inequality on `B_ρ(x₀) × (t₁, t₂)` expressed with the
real-valued `essSup` of spatial `L²` averages. Assumes almost-everywhere `L²(B_ρ(x₀))` slice
integrability and an essential upper bound on `t ↦ ⨍ x in B_ρ(x₀), |u (x, t)| ^ 2 ∂μ`. -/
theorem exists_parabolic_fractionalSobolev_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p) :
    ∃ C > (0 : ℝ), ∀ (x₀ : E) (ρ t₁ t₂ : ℝ), 0 < ρ → t₁ < t₂ → ∀ (u : E × ℝ → ℝ),
      AEMeasurable u
        ((μ.restrict (Metric.ball x₀ ρ)).prod (volume.restrict (Set.Ioo t₁ t₂))) →
      IntegrableOn (fun z : E × ℝ ↦ |u z| ^ p)
        (Metric.ball x₀ ρ ×ˢ Set.Ioo t₁ t₂) (μ.prod volume) →
      IntegrableOn
        (fun z : (E × E) × ℝ ↦
          |u (z.1.1, z.2) - u (z.1.2, z.2)| ^ p /
            ‖z.1.1 - z.1.2‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
        ((Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) ×ˢ Set.Ioo t₁ t₂) ((μ.prod μ).prod volume) →
      (∀ᵐ t ∂volume.restrict (Set.Ioo t₁ t₂),
        IntegrableOn (fun x ↦ |u (x, t)| ^ 2) (Metric.ball x₀ ρ) μ) →
      (∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Set.Ioo t₁ t₂),
        ⨍ x in Metric.ball x₀ ρ, |u (x, t)| ^ 2 ∂μ ≤ M) →
      IntegrableOn
        (fun z : E × ℝ ↦ |u z| ^ (p * (1 + 2 * s / Module.finrank ℝ E)))
        (Metric.ball x₀ ρ ×ˢ Set.Ioo t₁ t₂) (μ.prod volume) ∧
      ∫ t in Set.Ioo t₁ t₂, ⨍ x in Metric.ball x₀ ρ,
          |u (x, t)| ^ (p * (1 + 2 * s / Module.finrank ℝ E)) ∂μ ∂volume ≤
        C * (ρ ^ (s * p) *
            ∫ t in Set.Ioo t₁ t₂, ∫ x in Metric.ball x₀ ρ, ⨍ y in Metric.ball x₀ ρ,
              |u (x, t) - u (y, t)| ^ p /
                ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) ∂μ ∂μ ∂volume +
            ∫ t in Set.Ioo t₁ t₂, ⨍ x in Metric.ball x₀ ρ, |u (x, t)| ^ p ∂μ ∂volume) *
          (essSup (fun t ↦ ⨍ x in Metric.ball x₀ ρ, |u (x, t)| ^ 2 ∂μ)
            (volume.restrict (Set.Ioo t₁ t₂))) ^ (s * p / Module.finrank ℝ E) := by
  obtain ⟨C, hC, hPar⟩ := exists_parabolic_fractionalSobolev_ball_toReal (μ := μ) hs hp
  refine ⟨C, hC, ?_⟩
  intro x₀ ρ t₁ t₂ hρ ht u hu hup hugag hu2_int hu2_bdd
  set B : Set E := Metric.ball x₀ ρ
  set I : Set ℝ := Set.Ioo t₁ t₂
  set F_r : ℝ → ℝ := fun t ↦ ⨍ x in B, |u (x, t)| ^ 2 ∂μ
  set F_e : ℝ → ℝ≥0∞ := fun t ↦ (∫⁻ x in B, ENNReal.ofReal (|u (x, t)| ^ 2) ∂μ) / μ B
  have hFe_eq : ∀ᵐ t ∂volume.restrict I, F_e t = ENNReal.ofReal (F_r t) := by
    filter_upwards [hu2_int] with t ht2
    exact (ofReal_setAverage ht2 (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  obtain ⟨M, hM⟩ := hu2_bdd
  have hFe_le : ∀ᵐ t ∂volume.restrict I, F_e t ≤ ENNReal.ofReal M := by
    filter_upwards [hFe_eq, hM] with t hte htm; rw [hte]; exact ENNReal.ofReal_le_ofReal htm
  have hFe_fin : essSup F_e (volume.restrict I) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (essSup_le_of_ae_le _ hFe_le)
  have htoReal_eq : (essSup F_e (volume.restrict I)).toReal = essSup F_r (volume.restrict I) := by
    have h1 : ∀ᵐ t ∂volume.restrict I, F_e t ≠ ⊤ := by
      filter_upwards [hFe_eq] with t hte; rw [hte]; exact ENNReal.ofReal_ne_top
    have h2 : ∀ᵐ t ∂volume.restrict I, (F_e t).toReal = F_r t := by
      filter_upwards [hFe_eq] with t hte
      rw [hte, ENNReal.toReal_ofReal (setAverage_nonneg' fun _ ↦ sq_nonneg _)]
    have hbdd : IsBoundedUnder (· ≤ ·) (ae (volume.restrict I)) fun t ↦ (F_e t).toReal := by
      refine ⟨M, ?_⟩; simp only [Filter.eventually_map]
      filter_upwards [h2, hM] with t ht1 ht2; rwa [ht1]
    rw [ENNReal.toReal_essSup h1 hbdd, essSup_congr_ae h2]
  have hres := hPar x₀ ρ t₁ t₂ hρ ht u hu hup hugag hFe_fin
  dsimp only [F_r, F_e, B, I] at htoReal_eq
  rwa [htoReal_eq] at hres

end ParabolicFractionalSobolev

/-! ### Section 2: Concrete Non-Vacuity Witness -/

section NonVacuityWitness

private lemma linear_witness_gagliardo_integrable {s p : ℝ} (hs1 : s < 1) (hp : 1 ≤ p) :
    let E := EuclideanSpace ℝ (Fin 2)
    let B : Set E := Metric.ball 0 1
    let I : Set ℝ := Set.Ioo 0 1
    let u : E × ℝ → ℝ := fun z ↦ z.2 * z.1 0
    IntegrableOn
      (fun z : (E × E) × ℝ ↦
        |u (z.1.1, z.2) - u (z.1.2, z.2)| ^ p /
          ‖z.1.1 - z.1.2‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      ((B ×ˢ B) ×ˢ I) ((volume.prod volume).prod volume) := by
  intro E B I u
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hB_top : volume B ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hu_cont : Continuous u :=
    continuous_snd.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_fst)
  set α : ℝ := p * (1 - s) - (Module.finrank ℝ E : ℝ)
  have hα_gt : -(Module.finrank ℝ E : ℝ) < α := by
    have : 0 < p * (1 - s) := mul_pos hp_pos (sub_pos.mpr hs1); linarith
  set K : (E × E) × ℝ → ℝ := fun z ↦
    |u (z.1.1, z.2) - u (z.1.2, z.2)| ^ p /
      ‖z.1.1 - z.1.2‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)
  have hK_meas : Measurable K := by
    have h1 : Measurable (fun z : (E × E) × ℝ ↦ u (z.1.1, z.2)) :=
      hu_cont.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable (fun z : (E × E) × ℝ ↦ u (z.1.2, z.2)) :=
      hu_cont.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have h3 : Measurable (fun z : (E × E) × ℝ ↦
        ‖z.1.1 - z.1.2‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)) :=
      (((measurable_fst.comp measurable_fst).sub
        (measurable_snd.comp measurable_fst)).norm).pow_const _
    exact ((h1.sub h2).norm.pow_const p).div h3
  refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hpt_le : ∀ z ∈ (B ×ˢ B) ×ˢ I, ‖K z‖ₑ ≤ ENNReal.ofReal (‖z.1.1 - z.1.2‖ ^ α) := by
    intro z hz
    rw [Real.eNorm_eq_ofReal (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _))]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hxy : z.1.1 = z.1.2
    · simp [hxy, Real.zero_rpow hp_pos.ne', Real.rpow_nonneg le_rfl]
    · have hnorm_pos : 0 < ‖z.1.1 - z.1.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have ht1 : |z.2| ≤ 1 := by rw [abs_of_pos hz.2.1]; exact hz.2.2.le
      have hdiff : |u (z.1.1, z.2) - u (z.1.2, z.2)| ≤ ‖z.1.1 - z.1.2‖ := by
        have hsub : u (z.1.1, z.2) - u (z.1.2, z.2) = z.2 * (z.1.1 - z.1.2) 0 := by
          change z.2 * z.1.1 0 - z.2 * z.1.2 0 = z.2 * (z.1.1 0 - z.1.2 0); ring
        rw [hsub, abs_mul]
        have hcoord : |(z.1.1 - z.1.2) 0| ≤ ‖z.1.1 - z.1.2‖ := by
          simpa using PiLp.norm_apply_le (z.1.1 - z.1.2) (0 : Fin 2)
        exact (mul_le_mul ht1 hcoord (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hnum : |u (z.1.1, z.2) - u (z.1.2, z.2)| ^ p ≤ ‖z.1.1 - z.1.2‖ ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) hdiff hp_pos.le
      calc
        K z = |u (z.1.1, z.2) - u (z.1.2, z.2)| ^ p /
            ‖z.1.1 - z.1.2‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) := rfl
        _ ≤ ‖z.1.1 - z.1.2‖ ^ p /
            ‖z.1.1 - z.1.2‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) := by gcongr
        _ = ‖z.1.1 - z.1.2‖ ^ α := by
          rw [← Real.rpow_sub hnorm_pos]; congr 1; simp only [α]; ring
  have hbound_fin : ∫⁻ z in (B ×ˢ B) ×ˢ I, ENNReal.ofReal (‖z.1.1 - z.1.2‖ ^ α)
      ∂((volume.prod volume).prod volume) < ⊤ := by
    have hm_α : Measurable (fun z : (E × E) × ℝ ↦ ENNReal.ofReal (‖z.1.1 - z.1.2‖ ^ α)) :=
      ((((measurable_fst.comp measurable_fst).sub
        (measurable_snd.comp measurable_fst)).norm).pow_const α).ennreal_ofReal
    rw [setLIntegral_prod_symm _ hm_α.aemeasurable]
    set M_rad : ℝ := (Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) *
      ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + α) / ((Module.finrank ℝ E : ℝ) + α))
    have hinner : ∀ x ∈ B, ∫⁻ y in B, ENNReal.ofReal (‖x - y‖ ^ α) ∂volume ≤
        ENNReal.ofReal M_rad := fun x hx ↦ by
      have hsub : B ⊆ Metric.ball x 2 := fun y hy ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hx hy ⊢
        have hx' : ‖x‖ < 1 := by simpa using hx
        have hy' : ‖y‖ < 1 := by simpa using hy
        linarith [norm_sub_le y x]
      dsimp only [M_rad]
      rw [← TauCeti.integral_norm_sub_rpow_ball (mu := volume) hα_gt (R := 2) (by norm_num) x,
        ofReal_integral_eq_lintegral_ofReal (TauCeti.integrableOn_norm_sub_rpow_ball hα_gt x)
          (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact lintegral_mono_set hsub
    have hspatial : ∫⁻ z in B ×ˢ B, ENNReal.ofReal (‖z.1 - z.2‖ ^ α) ∂(volume.prod volume) ≤
        ENNReal.ofReal M_rad * volume B := by
      have hm2 : Measurable (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ α)) :=
        (((measurable_fst.sub measurable_snd).norm).pow_const α).ennreal_ofReal
      rw [setLIntegral_prod _ hm2.aemeasurable]
      calc
        ∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal (‖x - y‖ ^ α) ∂volume ∂volume
            ≤ ∫⁻ _ in B, ENNReal.ofReal M_rad ∂volume :=
          setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ hinner)
        _ = ENNReal.ofReal M_rad * volume B := by
          rw [lintegral_const, Measure.restrict_apply_univ]
    calc
      ∫⁻ _ in I, ∫⁻ z in B ×ˢ B, ENNReal.ofReal (‖z.1 - z.2‖ ^ α) ∂(volume.prod volume) ∂volume
          ≤ ∫⁻ _ in I, ENNReal.ofReal M_rad * volume B ∂volume := lintegral_mono fun _ ↦ hspatial
      _ = ENNReal.ofReal M_rad * volume B * volume I := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ < ⊤ := ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB_top.lt_top) measure_Ioo_lt_top
  exact (setLIntegral_mono_ae'
    ((measurableSet_ball.prod measurableSet_ball).prod measurableSet_Ioo)
    (ae_of_all _ hpt_le)).trans_lt hbound_fin

/-- Non-vacuity witness for `exists_parabolic_fractionalSobolev_ball`: on `B_1(0) × (0, 1)` in
`ℝ² × ℝ` with any `0 < s < 1` and `1 ≤ p`, the non-constant space-time function
`u (x, t) = t * x 0` jointly satisfies all hypotheses and produces strictly positive LHS,
Gagliardo energy, and `L^∞_t L²_x` essential supremum. -/
theorem exists_parabolic_fractionalSobolev_ball_linear_witness
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : 1 ≤ p) :
    let E := EuclideanSpace ℝ (Fin 2)
    let B : Set E := Metric.ball 0 1
    let I : Set ℝ := Set.Ioo 0 1
    let u : E × ℝ → ℝ := fun z ↦ z.2 * z.1 0
    ∃ C > (0 : ℝ),
      AEMeasurable u ((volume.restrict B).prod (volume.restrict I)) ∧
      IntegrableOn (fun z : E × ℝ ↦ |u z| ^ p) (B ×ˢ I) (volume.prod volume) ∧
      IntegrableOn
        (fun z : (E × E) × ℝ ↦
          |u (z.1.1, z.2) - u (z.1.2, z.2)| ^ p /
            ‖z.1.1 - z.1.2‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
        ((B ×ˢ B) ×ˢ I) ((volume.prod volume).prod volume) ∧
      (∀ᵐ t ∂volume.restrict I, IntegrableOn (fun x ↦ |u (x, t)| ^ 2) B volume) ∧
      (∃ M : ℝ, ∀ᵐ t ∂volume.restrict I, ⨍ x in B, |u (x, t)| ^ 2 ∂volume ≤ M) ∧
      0 < ∫ t in I, ⨍ x in B,
        |u (x, t)| ^ (p * (1 + 2 * s / Module.finrank ℝ E)) ∂volume ∂volume ∧
      0 < ∫ t in I, ∫ x in B, ⨍ y in B,
        |u (x, t) - u (y, t)| ^ p /
          ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) ∂volume ∂volume ∂volume ∧
      0 < essSup (fun t ↦ ⨍ x in B, |u (x, t)| ^ 2 ∂volume) (volume.restrict I) ∧
      ∫ t in I, ⨍ x in B,
          |u (x, t)| ^ (p * (1 + 2 * s / Module.finrank ℝ E)) ∂volume ∂volume ≤
        C * ((1 : ℝ) ^ (s * p) *
            ∫ t in I, ∫ x in B, ⨍ y in B,
              |u (x, t) - u (y, t)| ^ p /
                ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) ∂volume ∂volume ∂volume +
            ∫ t in I, ⨍ x in B, |u (x, t)| ^ p ∂volume ∂volume) *
          (essSup (fun t ↦ ⨍ x in B, |u (x, t)| ^ 2 ∂volume)
            (volume.restrict I)) ^ (s * p / Module.finrank ℝ E) := by
  intro E B I u
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hd : Module.finrank ℝ E = 2 := by simp [E]
  have hB0 : volume B ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
  have hB_top : volume B ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hB_real_pos : 0 < volume.real B := ENNReal.toReal_pos hB0 hB_top
  have hB_fin : IsFiniteMeasure (volume.restrict B) :=
    ⟨by simpa using Metric.isBounded_ball.measure_lt_top⟩
  have hI_fin : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using measure_Ioo_lt_top⟩
  have hBI_top : (volume.prod volume) (B ×ˢ I) ≠ ⊤ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hB_top measure_Ioo_lt_top.ne
  have hu_cont : Continuous u :=
    continuous_snd.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_fst)
  have hu_meas : AEMeasurable u ((volume.restrict B).prod (volume.restrict I)) :=
    hu_cont.measurable.aemeasurable
  have hu_le_one : ∀ z ∈ B ×ˢ I, |u z| ≤ 1 := fun z hz ↦ by
    have hx : ‖z.1‖ < 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using hz.1
    have hcoord : |z.1 0| ≤ ‖z.1‖ := by simpa using PiLp.norm_apply_le z.1 (0 : Fin 2)
    have ht1 : |z.2| ≤ 1 := by rw [abs_of_pos hz.2.1]; exact hz.2.2.le
    exact (abs_mul z.2 (z.1 0)).trans_le
      ((mul_le_mul ht1 (hcoord.trans hx.le) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hup : IntegrableOn (fun z : E × ℝ ↦ |u z| ^ p) (B ×ˢ I) (volume.prod volume) := by
    refine (integrableOn_const (C := (1 : ℝ)) hBI_top).mono'
      (hu_cont.abs.rpow_const fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable ?_
    refine (ae_restrict_mem (measurableSet_ball.prod measurableSet_Ioo)).mono fun z hz ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_one (abs_nonneg _) (hu_le_one z hz) hp_pos.le
  have hu2_int_of : ∀ t ∈ I, IntegrableOn (fun x ↦ |u (x, t)| ^ 2) B volume := fun t ht ↦ by
    refine (integrableOn_const (C := (1 : ℝ)) hB_top).mono'
      ((hu_cont.comp (continuous_id.prodMk continuous_const)).abs.pow 2).aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hu_le_one (x, t) ⟨hx, ht⟩, abs_nonneg (u (x, t))]
  have hu2_int : ∀ᵐ t ∂volume.restrict I, IntegrableOn (fun x ↦ |u (x, t)| ^ 2) B volume :=
    (ae_restrict_mem measurableSet_Ioo).mono hu2_int_of
  have hu2_bdd : ∃ M : ℝ, ∀ᵐ t ∂volume.restrict I, ⨍ x in B, |u (x, t)| ^ 2 ∂volume ≤ M := by
    refine ⟨1, (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_⟩
    rw [← setAverage_const hB0 hB_top (1 : ℝ), setAverage_eq, setAverage_eq, smul_eq_mul,
      smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (hu2_int_of t ht)
      (integrableOn_const hB_top) measurableSet_ball fun x hx ↦ by
        nlinarith [hu_le_one (x, t) ⟨hx, ht⟩, abs_nonneg (u (x, t))])
      (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have hugag := linear_witness_gagliardo_integrable hs1 hp
  obtain ⟨C, hC, hPar⟩ := exists_parabolic_fractionalSobolev_ball (E := E) (μ := volume) hs0 hp
  have ⟨huq_int, hineq⟩ :=
    hPar 0 1 0 1 zero_lt_one zero_lt_one u hu_meas hup hugag hu2_int hu2_bdd
  -- Strict positivity via small open subballs around `(1/2, 0)` and `(-1/2, 0)`
  set p₁ : E := WithLp.toLp 2 ![1 / 2, (0 : ℝ)]
  set p₂ : E := WithLp.toLp 2 ![-1 / 2, (0 : ℝ)]
  have hp₁_norm : ‖p₁‖ = 1 / 2 := by rw [EuclideanSpace.norm_eq]; simp [p₁, Fin.sum_univ_two]
  have hp₂_norm : ‖p₂‖ = 1 / 2 := by
    rw [show p₂ = -p₁ by ext i; fin_cases i <;> norm_num [E, p₁, p₂, PiLp.neg_apply],
      norm_neg, hp₁_norm]
  set U₁ : Set E := Metric.ball p₁ (1 / 8)
  set U₂ : Set E := Metric.ball p₂ (1 / 8)
  set J : Set ℝ := Set.Ioo (1 / 2) 1
  have hU₁_sub : U₁ ⊆ B := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    have hle : ‖x‖ ≤ ‖x - p₁‖ + ‖p₁‖ := by simpa using norm_add_le (x - p₁) p₁
    simpa only [sub_zero] using show ‖x‖ < 1 by linarith
  have hU₂_sub : U₂ ⊆ B := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    have hle : ‖x‖ ≤ ‖x - p₂‖ + ‖p₂‖ := by simpa using norm_add_le (x - p₂) p₂
    simpa only [sub_zero] using show ‖x‖ < 1 by linarith
  have hJ_sub : J ⊆ I := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hU₁_pos : 0 < volume.real U₁ := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))).ne'
    Metric.isBounded_ball.measure_lt_top.ne
  have hU₂_pos : 0 < volume.real U₂ := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))).ne'
    Metric.isBounded_ball.measure_lt_top.ne
  have hJ_pos : 0 < volume.real J := by rw [Measure.real, Real.volume_Ioo]; norm_num
  have hx₁_ge : ∀ x ∈ U₁, (1 / 4 : ℝ) ≤ x 0 := fun x hx ↦ by
    have h1 : |x 0 - p₁ 0| ≤ ‖x - p₁‖ := by
      simpa [Real.norm_eq_abs, E, PiLp.sub_apply] using PiLp.norm_apply_le (x - p₁) (0 : Fin 2)
    have h2 : ‖x - p₁‖ < 1 / 8 := by simpa [U₁, Metric.mem_ball, dist_eq_norm] using hx
    have hp10 : p₁ 0 = 1 / 2 := by simp [p₁]
    rw [hp10] at h1; linarith [(abs_sub_le_iff.mp (h1.trans h2.le)).2]
  have hx₂_le : ∀ y ∈ U₂, y 0 ≤ -(1 / 4 : ℝ) := fun y hy ↦ by
    have h1 : |y 0 - p₂ 0| ≤ ‖y - p₂‖ := by
      simpa [Real.norm_eq_abs, E, PiLp.sub_apply] using PiLp.norm_apply_le (y - p₂) (0 : Fin 2)
    have h2 : ‖y - p₂‖ < 1 / 8 := by simpa [U₂, Metric.mem_ball, dist_eq_norm] using hy
    have hp20 : p₂ 0 = -1 / 2 := by simp [p₂]
    rw [hp20] at h1; linarith [(abs_sub_le_iff.mp (h1.trans h2.le)).1]
  have hpos_lhs : 0 < ∫ t in I, ⨍ x in B,
      |u (x, t)| ^ (p * (1 + 2 * s / Module.finrank ℝ E)) ∂volume ∂volume := by
    set q : ℝ := p * (1 + 2 * s / Module.finrank ℝ E)
    have hq_pos : 0 < q := by simp only [q, hd]; positivity
    have hprod_eq : ∫ t in I, ⨍ x in B, |u (x, t)| ^ q ∂volume ∂volume =
        (volume.real B)⁻¹ * ∫ z in B ×ˢ I, |u z| ^ q ∂(volume.prod volume) := by
      have h1 : Integrable (fun z : E × ℝ ↦ |u z| ^ q)
          ((volume.restrict B).prod (volume.restrict I)) := by rwa [Measure.prod_restrict]
      simp_rw [setAverage_eq, smul_eq_mul, integral_const_mul]
      rw [← integral_prod_symm _ h1, Measure.prod_restrict]
    rw [hprod_eq]
    refine mul_pos (inv_pos.mpr hB_real_pos) (lt_of_lt_of_le (b := (1 / 8 : ℝ) ^ q *
      (volume.real U₁ * volume.real J)) (by positivity) ?_)
    have hsub_prod : U₁ ×ˢ J ⊆ B ×ˢ I := Set.prod_mono hU₁_sub hJ_sub
    have hUJ_fin : (volume.prod volume) (U₁ ×ˢ J) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top Metric.isBounded_ball.measure_lt_top.ne measure_Ioo_lt_top.ne
    calc
      (1 / 8 : ℝ) ^ q * (volume.real U₁ * volume.real J)
          = ∫ _ in U₁ ×ˢ J, (1 / 8 : ℝ) ^ q ∂(volume.prod volume) := by
        simp only [setIntegral_const, smul_eq_mul, Measure.real, Measure.prod_prod,
          ENNReal.toReal_mul]; ring
      _ ≤ ∫ z in U₁ ×ˢ J, |u z| ^ q ∂(volume.prod volume) := by
        refine setIntegral_mono_on (integrableOn_const hUJ_fin) (huq_int.mono_set hsub_prod)
          (measurableSet_ball.prod measurableSet_Ioo) fun z hz ↦ ?_
        refine Real.rpow_le_rpow (by norm_num) ?_ hq_pos.le
        have h1 := hx₁_ge z.1 hz.1; have h2 := hz.2.1
        rw [abs_of_nonneg (by positivity)]; change 1 / 8 ≤ z.2 * z.1 0; nlinarith
      _ ≤ ∫ z in B ×ˢ I, |u z| ^ q ∂(volume.prod volume) :=
        setIntegral_mono_set huq_int (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hsub_prod.eventuallySubset
  have hpos_gag : 0 < ∫ t in I, ∫ x in B, ⨍ y in B,
      |u (x, t) - u (y, t)| ^ p /
        ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) ∂volume ∂volume ∂volume := by
    set K : (E × E) × ℝ → ℝ := fun z ↦
      |u (z.1.1, z.2) - u (z.1.2, z.2)| ^ p /
        ‖z.1.1 - z.1.2‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)
    have hK_nn : ∀ z, 0 ≤ K z := fun z ↦
      div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hprod_eq : ∫ t in I, ∫ x in B, ⨍ y in B, K ((x, y), t) ∂volume ∂volume ∂volume =
        (volume.real B)⁻¹ * ∫ z in (B ×ˢ B) ×ˢ I, K z ∂((volume.prod volume).prod volume) := by
      have hK_prod : Integrable K
          (((volume.restrict B).prod (volume.restrict B)).prod (volume.restrict I)) := by
        rwa [Measure.prod_restrict, Measure.prod_restrict]
      have hcongr : ∫ t in I, ∫ x in B, ⨍ y in B, K ((x, y), t) ∂volume ∂volume ∂volume =
          ∫ t in I, (volume.real B)⁻¹ *
            ∫ z : E × E, K (z, t) ∂((volume.restrict B).prod (volume.restrict B)) ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hK_prod.prod_left_ae] with t ht
        simp_rw [setAverage_eq, smul_eq_mul, integral_const_mul]; rw [integral_prod _ ht]
      rw [hcongr, integral_const_mul, ← integral_prod_symm K hK_prod,
        Measure.prod_restrict, Measure.prod_restrict]
    rw [hprod_eq]
    set c₀ : ℝ := (1 / 4 : ℝ) ^ p / (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + s * p)
    have hc₀_pos : 0 < c₀ := by positivity
    have hsub3 : (U₁ ×ˢ U₂) ×ˢ J ⊆ (B ×ˢ B) ×ˢ I :=
      Set.prod_mono (Set.prod_mono hU₁_sub hU₂_sub) hJ_sub
    have h3_fin : ((volume.prod volume).prod volume) ((U₁ ×ˢ U₂) ×ˢ J) ≠ ⊤ := by
      rw [Measure.prod_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top Metric.isBounded_ball.measure_lt_top.ne
        Metric.isBounded_ball.measure_lt_top.ne) measure_Ioo_lt_top.ne
    refine mul_pos (inv_pos.mpr hB_real_pos)
      (lt_of_lt_of_le (b := c₀ * (volume.real U₁ * volume.real U₂ * volume.real J))
        (by positivity) ?_)
    calc
      c₀ * (volume.real U₁ * volume.real U₂ * volume.real J)
          = ∫ _ in (U₁ ×ˢ U₂) ×ˢ J, c₀ ∂((volume.prod volume).prod volume) := by
        simp only [setIntegral_const, smul_eq_mul, Measure.real, Measure.prod_prod,
          ENNReal.toReal_mul]; ring
      _ ≤ ∫ z in (U₁ ×ˢ U₂) ×ˢ J, K z ∂((volume.prod volume).prod volume) := by
        refine setIntegral_mono_on (integrableOn_const h3_fin) (hugag.mono_set hsub3)
          ((measurableSet_ball.prod measurableSet_ball).prod measurableSet_Ioo) fun z hz ↦ ?_
        have hx1 := hx₁_ge z.1.1 hz.1.1; have hy2 := hx₂_le z.1.2 hz.1.2; have ht1 := hz.2.1
        have hdiff_ge : 1 / 4 ≤ |u (z.1.1, z.2) - u (z.1.2, z.2)| := by
          have hsub : u (z.1.1, z.2) - u (z.1.2, z.2) = z.2 * (z.1.1 0 - z.1.2 0) := by
            change z.2 * z.1.1 0 - z.2 * z.1.2 0 = z.2 * (z.1.1 0 - z.1.2 0); ring
          rw [hsub, abs_of_nonneg (by nlinarith)]; nlinarith
        have hnorm_le : ‖z.1.1 - z.1.2‖ ≤ 2 := by
          have hxB : ‖z.1.1‖ < 1 := by
            simpa [B, Metric.mem_ball, dist_zero_right] using hU₁_sub hz.1.1
          have hyB : ‖z.1.2‖ < 1 := by
            simpa [B, Metric.mem_ball, dist_zero_right] using hU₂_sub hz.1.2
          linarith [norm_sub_le z.1.1 z.1.2]
        have hnorm_pos : 0 < ‖z.1.1 - z.1.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ by
          have : z.1.1 0 = z.1.2 0 := congrArg (fun w : E ↦ w 0) heq; linarith)
        exact div_le_div₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hdiff_ge hp_pos.le)
          (Real.rpow_pos_of_pos hnorm_pos _)
          (Real.rpow_le_rpow hnorm_pos.le hnorm_le (by rw [hd]; positivity))
      _ ≤ ∫ z in (B ×ˢ B) ×ˢ I, K z ∂((volume.prod volume).prod volume) :=
        setIntegral_mono_set hugag (ae_of_all _ hK_nn) hsub3.eventuallySubset
  have hpos_sup : 0 < essSup (fun t ↦ ⨍ x in B, |u (x, t)| ^ 2 ∂volume) (volume.restrict I) := by
    have hbdd : IsBoundedUnder (· ≤ ·) (ae (volume.restrict I))
        (fun t ↦ ⨍ x in B, |u (x, t)| ^ 2 ∂volume) := hu2_bdd
    have hae_le := ae_le_essSup (μ := volume.restrict I)
      (f := fun t ↦ ⨍ x in B, |u (x, t)| ^ 2 ∂volume) hbdd
    have hJ_meas_pos : 0 < (volume.restrict I) J := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hJ_sub, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    have hfilt : ∀ᵐ t ∂volume.restrict I, t ∈ J →
        (1 / 64 : ℝ) * (volume.real U₁ / volume.real B) ≤
          essSup (fun t ↦ ⨍ x in B, |u (x, t)| ^ 2 ∂volume) (volume.restrict I) := by
      filter_upwards [hae_le, hu2_int] with t ht_le ht_int htJ
      refine le_trans ?_ ht_le
      rw [setAverage_eq, smul_eq_mul]
      have hge : (1 / 64 : ℝ) * volume.real U₁ ≤ ∫ x in B, |u (x, t)| ^ 2 ∂volume := by
        calc
          (1 / 64 : ℝ) * volume.real U₁ = ∫ _ in U₁, (1 / 64 : ℝ) ∂volume := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in U₁, |u (x, t)| ^ 2 ∂volume := by
            refine setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
              (ht_int.mono_set hU₁_sub) measurableSet_ball fun x hx ↦ ?_
            have h1 := hx₁_ge x hx; have h2 := htJ.1
            have habs : 1 / 8 ≤ |u (x, t)| := by
              rw [abs_of_nonneg (by positivity)]; change 1 / 8 ≤ t * x 0; nlinarith
            nlinarith
          _ ≤ ∫ x in B, |u (x, t)| ^ 2 ∂volume :=
            setIntegral_mono_set ht_int (ae_of_all _ fun _ ↦ sq_nonneg _) hU₁_sub.eventuallySubset
      calc
        (1 / 64 : ℝ) * (volume.real U₁ / volume.real B)
            = (volume.real B)⁻¹ * ((1 / 64 : ℝ) * volume.real U₁) := by ring
        _ ≤ (volume.real B)⁻¹ * ∫ x in B, |u (x, t)| ^ 2 ∂volume := by gcongr
    have hex : ∃ t ∈ J, (1 / 64 : ℝ) * (volume.real U₁ / volume.real B) ≤
        essSup (fun t ↦ ⨍ x in B, |u (x, t)| ^ 2 ∂volume) (volume.restrict I) := by
      by_contra hnone; push Not at hnone
      exact hJ_meas_pos.ne' (measure_mono_null (fun t htJ ↦ by
        simp only [Set.mem_ofPred_eq, not_imp]
        exact ⟨htJ, not_le.mpr (hnone t htJ)⟩) (ae_iff.mp hfilt))
    obtain ⟨_, _, hle⟩ := hex
    exact lt_of_lt_of_le (by positivity) hle
  exact ⟨C, hC, hu_meas, hup, hugag, hu2_int, hu2_bdd, hpos_lhs, hpos_gag, hpos_sup, hineq⟩

end NonVacuityWitness

end MeasureTheory
