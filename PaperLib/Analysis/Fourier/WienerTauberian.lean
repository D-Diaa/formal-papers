/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.Inversion

/-!
# Wiener's $L^1(\mathbb{R})$ Tauberian Uniqueness Theorem

This module proves Wiener's $L^1(\mathbb{R})$ Tauberian uniqueness theorem for integrable kernels
$K \in L^1(\mathbb{R}, \mathbb{C})$ with smooth, everywhere nonvanishing Fourier transform
$\mathcal{F} K \in C^\infty(\mathbb{R}, \mathbb{C})$: if $\phi : \mathbb{R} \to \mathbb{C}$ is
essentially bounded and satisfies $\int_{\mathbb{R}} K(u - v)\,\phi(u)\,\mathrm{d}u = 0$ for every
$v \in \mathbb{R}$, then $\phi = 0$ almost everywhere on $\mathbb{R}$.

## Main declarations

* `MeasureTheory.Integrable.ae_eq_zero_of_integral_sub_mul_eq_zero`: Wiener's $L^1(\mathbb{R})$
  Tauberian uniqueness theorem for kernels with smooth, everywhere nonvanishing Fourier transform.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Convolution FourierTransform ContDiff SchwartzMap

namespace MeasureTheory

private noncomputable def unitBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def unitBumpComplex : ℝ → ℂ :=
  fun ξ ↦ ((unitBump ξ : ℝ) : ℂ)

private lemma hasCompactSupport_unitBumpComplex : HasCompactSupport unitBumpComplex :=
  unitBump.hasCompactSupport.comp_left Complex.ofReal_zero

private lemma contDiff_unitBumpComplex : ContDiff ℝ ∞ unitBumpComplex :=
  Complex.ofRealCLM.contDiff.comp unitBump.contDiff

private lemma unitBumpComplex_zero : unitBumpComplex 0 = 1 := by
  have h0 : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 := Metric.mem_closedBall_self zero_le_one
  simp [unitBumpComplex, unitBump.one_of_mem_closedBall h0]

private noncomputable def unitBumpSchwartz : 𝓢(ℝ, ℂ) :=
  hasCompactSupport_unitBumpComplex.toSchwartzMap contDiff_unitBumpComplex

private lemma unitBumpSchwartz_apply (ξ : ℝ) :
    (unitBumpSchwartz : ℝ → ℂ) ξ = unitBumpComplex ξ := rfl

private lemma hasCompactSupport_scaledBumpComplex {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (fun ξ : ℝ ↦ unitBumpComplex (ξ / R)) := by
  simpa [Function.comp_def, div_eq_mul_inv] using
    hasCompactSupport_unitBumpComplex.comp_homeomorph
      (Homeomorph.mulRight₀ R⁻¹ (inv_ne_zero hR.ne'))

private lemma contDiff_scaledBumpComplex (R : ℝ) :
    ContDiff ℝ ∞ (fun ξ : ℝ ↦ unitBumpComplex (ξ / R)) :=
  contDiff_unitBumpComplex.comp (contDiff_id.div_const R)

private noncomputable def scaledBumpSchwartz {R : ℝ} (hR : 0 < R) : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_scaledBumpComplex hR).toSchwartzMap (contDiff_scaledBumpComplex R)

private lemma scaledBumpSchwartz_apply {R : ℝ} (hR : 0 < R) (ξ : ℝ) :
    (scaledBumpSchwartz hR : ℝ → ℂ) ξ = unitBumpComplex (ξ / R) := rfl

private lemma fourierInv_scaledBumpSchwartz_eq {R : ℝ} (hR : 0 < R) (u : ℝ) :
    𝓕⁻ (scaledBumpSchwartz hR : ℝ → ℂ) u =
      (R : ℂ) * 𝓕⁻ (unitBumpSchwartz : ℝ → ℂ) (R * u) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  simp only [RCLike.inner_apply, conj_trivial]
  have hsub := Measure.integral_comp_mul_right
    (fun η : ℝ ↦ Real.fourierChar (R * u * η) • unitBumpComplex η) R⁻¹
  simp only [abs_of_pos hR, inv_inv] at hsub
  calc
    ∫ v : ℝ, Real.fourierChar (u * v) • (scaledBumpSchwartz hR : ℝ → ℂ) v
      = ∫ v : ℝ, Real.fourierChar (R * u * (v * R⁻¹)) • unitBumpComplex (v * R⁻¹) := by
        refine integral_congr_ae (.of_forall fun v ↦ ?_)
        dsimp only
        rw [scaledBumpSchwartz_apply]
        congr 2
        field_simp [hR.ne']
    _ = (R : ℂ) * ∫ η : ℝ, Real.fourierChar (R * u * η) • unitBumpComplex η := by
        rw [hsub, Complex.real_smul]

private lemma integral_fourierInv_unitBumpSchwartz :
    ∫ u : ℝ, 𝓕⁻ (unitBumpSchwartz : ℝ → ℂ) u = 1 := by
  set W₀S : 𝓢(ℝ, ℂ) := 𝓕⁻ unitBumpSchwartz
  have hW₀_coe : (W₀S : ℝ → ℂ) = 𝓕⁻ (unitBumpSchwartz : ℝ → ℂ) :=
    SchwartzMap.fourierInv_coe unitBumpSchwartz
  have h0 := Real.fourier_eq (W₀S : ℝ → ℂ) 0
  have hF_inv : 𝓕 (W₀S : ℝ → ℂ) = (unitBumpSchwartz : ℝ → ℂ) := by
    rw [hW₀_coe]
    refine unitBumpSchwartz.continuous.fourier_fourierInv_eq unitBumpSchwartz.integrable ?_
    rw [← unitBumpSchwartz.fourier_coe]
    exact (𝓕 unitBumpSchwartz).integrable
  simp only [inner_zero_right, neg_zero] at h0
  have hchar0 : ∀ v : ℝ, Real.fourierChar (0 : ℝ) • (W₀S : ℝ → ℂ) v = (W₀S : ℝ → ℂ) v := by
    intro v
    simp
  simp_rw [hchar0] at h0
  rw [← hW₀_coe, ← h0, congr_fun hF_inv 0, unitBumpSchwartz_apply]
  exact unitBumpComplex_zero

private noncomputable def wienerQuotientSchwartz {K : ℝ → ℂ}
    (hK_smooth : ContDiff ℝ ∞ (𝓕 K)) (hK_ne : ∀ ξ : ℝ, 𝓕 K ξ ≠ 0)
    {R : ℝ} (hR : 0 < R) : 𝓢(ℝ, ℂ) :=
  have hsupp : HasCompactSupport (fun ξ : ℝ ↦ unitBumpComplex (ξ / R) / 𝓕 K ξ) := by
    refine (hasCompactSupport_scaledBumpComplex hR).mono' fun ξ hξ ↦ ?_
    rw [Function.mem_support] at hξ
    exact subset_tsupport _ (div_ne_zero_iff.mp hξ).1
  have hsmooth : ContDiff ℝ ∞ (fun ξ : ℝ ↦ unitBumpComplex (ξ / R) / 𝓕 K ξ) := by
    simpa [div_eq_mul_inv] using
      (contDiff_scaledBumpComplex R).mul (hK_smooth.inv hK_ne)
  hsupp.toSchwartzMap hsmooth

private lemma wienerQuotientSchwartz_apply {K : ℝ → ℂ}
    (hK_smooth : ContDiff ℝ ∞ (𝓕 K)) (hK_ne : ∀ ξ : ℝ, 𝓕 K ξ ≠ 0)
    {R : ℝ} (hR : 0 < R) (ξ : ℝ) :
    (wienerQuotientSchwartz hK_smooth hK_ne hR : ℝ → ℂ) ξ =
      (scaledBumpSchwartz hR : ℝ → ℂ) ξ / 𝓕 K ξ := rfl

private lemma convolution_wienerQuotient_eq {K : ℝ → ℂ}
    (hK : Integrable K volume) (hK_smooth : ContDiff ℝ ∞ (𝓕 K))
    (hK_ne : ∀ ξ : ℝ, 𝓕 K ξ ≠ 0) {R : ℝ} (hR : 0 < R) :
    (𝓕⁻ (wienerQuotientSchwartz hK_smooth hK_ne hR : ℝ → ℂ))
      ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K =
      𝓕⁻ (scaledBumpSchwartz hR : ℝ → ℂ) := by
  set ΦS : 𝓢(ℝ, ℂ) := wienerQuotientSchwartz hK_smooth hK_ne hR
  set ψS : 𝓢(ℝ, ℂ) := scaledBumpSchwartz hR
  set GS : 𝓢(ℝ, ℂ) := 𝓕⁻ ΦS
  set WS : 𝓢(ℝ, ℂ) := 𝓕⁻ ψS
  have hGS_coe : (GS : ℝ → ℂ) = 𝓕⁻ (ΦS : ℝ → ℂ) := SchwartzMap.fourierInv_coe ΦS
  have hWS_coe : (WS : ℝ → ℂ) = 𝓕⁻ (ψS : ℝ → ℂ) := SchwartzMap.fourierInv_coe ψS
  rw [← hGS_coe, ← hWS_coe]
  have hG_int : Integrable (GS : ℝ → ℂ) volume := GS.integrable
  have hW_int : Integrable (WS : ℝ → ℂ) volume := WS.integrable
  have hGK_int : Integrable ((GS : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K) volume :=
    (hG_int.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hK).integral_prod_left
  have hG_bdd : BddAbove (range fun x : ℝ ↦ ‖(GS : ℝ → ℂ) x‖) := by
    obtain ⟨C, _, hC⟩ := GS.decay 0 0
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa using hC x
  have hGK_cont : Continuous ((GS : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K) :=
    hG_bdd.continuous_convolution_left_of_integrable (ContinuousLinearMap.mul ℂ ℂ) GS.continuous hK
  have hFG : 𝓕 (GS : ℝ → ℂ) = (ΦS : ℝ → ℂ) := by
    rw [hGS_coe]
    refine ΦS.continuous.fourier_fourierInv_eq ΦS.integrable ?_
    rw [← ΦS.fourier_coe]
    exact (𝓕 ΦS).integrable
  have hFW : 𝓕 (WS : ℝ → ℂ) = (ψS : ℝ → ℂ) := by
    rw [hWS_coe]
    refine ψS.continuous.fourier_fourierInv_eq ψS.integrable ?_
    rw [← ψS.fourier_coe]
    exact (𝓕 ψS).integrable
  have hdiff_zero : ((GS : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K) - (WS : ℝ → ℂ) = 0 := by
    refine Continuous.eq_zero_of_fourier_eq_zero
      (hGK_cont.sub WS.continuous) (hGK_int.sub hW_int) ?_
    ext ξ
    have hF_sub : 𝓕 (((GS : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K) - (WS : ℝ → ℂ)) ξ =
        𝓕 ((GS : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K) ξ - 𝓕 (WS : ℝ → ℂ) ξ := by
      simp only [Real.fourier_real_eq, Pi.sub_apply, smul_sub]
      have h1 : Integrable (fun v : ℝ ↦ Real.fourierChar (-(v * ξ)) •
          ((GS : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K) v) volume := by
        refine hGK_int.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          hGK_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun v ↦ by simp)
      have h2 : Integrable (fun v : ℝ ↦ Real.fourierChar (-(v * ξ)) •
          (WS : ℝ → ℂ) v) volume := by
        refine hW_int.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          hW_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun v ↦ by simp)
      exact integral_sub h1 h2
    rw [hF_sub, Pi.zero_apply, sub_eq_zero, Real.fourier_mul_convolution_eq hG_int hK,
      congr_fun hFG ξ, congr_fun hFW ξ, wienerQuotientSchwartz_apply, div_mul_cancel₀ _ (hK_ne ξ)]
  exact sub_eq_zero.mp hdiff_zero

private lemma integral_convolution_mul_eq_zero {G K ϕ : ℝ → ℂ}
    (hG : Integrable G volume) (hK : Integrable K volume)
    (hϕ_meas : AEStronglyMeasurable ϕ volume)
    (hϕ_bdd : ∃ M : ℝ, ∀ u : ℝ, ‖ϕ u‖ ≤ M)
    (hconv : ∀ v : ℝ, ∫ u : ℝ, K (u - v) * ϕ u = 0) :
    ∫ u : ℝ, (G ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K) u * ϕ u = 0 := by
  obtain ⟨M, hM⟩ := hϕ_bdd
  have hshear : Integrable (Function.uncurry fun u w : ℝ ↦ G w * K (u - w))
      (volume.prod volume) :=
    hG.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hK
  have hprod_int : Integrable (Function.uncurry fun u w : ℝ ↦ G w * K (u - w) * ϕ u)
      (volume.prod volume) := by
    refine (hshear.norm.const_mul (max M 0)).mono'
      (hshear.aestronglyMeasurable.mul hϕ_meas.comp_fst) ?_
    refine Filter.Eventually.of_forall fun ⟨u, w⟩ ↦ ?_
    simp only [Function.uncurry, norm_mul]
    calc
      ‖G w‖ * ‖K (u - w)‖ * ‖ϕ u‖ ≤ ‖G w‖ * ‖K (u - w)‖ * max M 0 :=
        mul_le_mul_of_nonneg_left ((hM u).trans (le_max_left M 0)) (by positivity)
      _ = max M 0 * (‖G w‖ * ‖K (u - w)‖) := by ring
  have hswap := MeasureTheory.integral_integral_swap hprod_int
  calc
    ∫ u : ℝ, (G ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K) u * ϕ u
      = ∫ u : ℝ, (∫ w : ℝ, G w * K (u - w)) * ϕ u := by
        simp [MeasureTheory.convolution_def]
    _ = ∫ u : ℝ, ∫ w : ℝ, G w * K (u - w) * ϕ u := by
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        dsimp only
        rw [← integral_mul_const]
    _ = ∫ w : ℝ, ∫ u : ℝ, G w * K (u - w) * ϕ u := hswap
    _ = ∫ w : ℝ, G w * ∫ u : ℝ, K (u - w) * ϕ u := by
        refine integral_congr_ae (.of_forall fun w ↦ ?_)
        simp_rw [mul_assoc]
        rw [integral_const_mul]
    _ = 0 := by simp [hconv]

private lemma measurePreserving_prod_sub_div (R : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - p.2 / R, p.2))
      (volume.prod volume) (volume.prod volume) := by
  refine ⟨by fun_prop, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
  have hsec : ∀ z : ℝ,
      volume {u : ℝ | (u - z / R, z) ∈ s ×ˢ t} = t.indicator (fun _ ↦ volume s) z := by
    intro z
    by_cases hz : z ∈ t
    · simp only [Set.mem_prod, hz, and_true, Set.indicator_of_mem]
      have hset : {u : ℝ | u - z / R ∈ s} = (fun u : ℝ ↦ u + (-(z / R))) ⁻¹' s := by
        ext u; simp [sub_eq_add_neg]
      rw [hset, measure_preimage_add_right]
    · simp [hz]
  have hswap_meas : MeasurePreserving Prod.swap (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap (α := ℝ) (β := ℝ)
  have h_eq : (volume.prod volume) ((fun p : ℝ × ℝ ↦ (p.1 - p.2 / R, p.2)) ⁻¹' (s ×ˢ t)) =
      ∫⁻ z : ℝ, volume {u : ℝ | (u - z / R, z) ∈ s ×ˢ t} := by
    have hm : MeasurableSet ((fun p : ℝ × ℝ ↦ (p.1 - p.2 / R, p.2)) ⁻¹' (s ×ˢ t)) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2 / R, p.2)) (hs.prod ht)
    rw [← hswap_meas.map_eq, Measure.map_apply (measurable_swap (α := ℝ) (β := ℝ)) hm,
      Measure.prod_apply (μ := volume) (ν := volume)
        (hm.preimage (measurable_swap (α := ℝ) (β := ℝ)))]
    rfl
  rw [h_eq]
  simp_rw [hsec]
  rw [lintegral_indicator ht, setLIntegral_const, mul_comm]

private lemma tendsto_integral_scaledBump_convolution_sub (g : ℝ → ℂ)
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Tendsto (fun n : ℕ ↦
        ∫ u : ℝ, ‖((𝓕⁻ (scaledBumpSchwartz (by positivity : (0 : ℝ) < (n : ℝ) + 1) : ℝ → ℂ))
          ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) u - g u‖)
      atTop (𝓝 0) := by
  set W₀S : 𝓢(ℝ, ℂ) := 𝓕⁻ unitBumpSchwartz
  set W₀ : ℝ → ℂ := (W₀S : ℝ → ℂ)
  have hW₀_eq : W₀ = 𝓕⁻ (unitBumpSchwartz : ℝ → ℂ) :=
    SchwartzMap.fourierInv_coe unitBumpSchwartz
  have hW₀_int : Integrable W₀ volume := W₀S.integrable
  have hW₀_one : ∫ z : ℝ, W₀ z = 1 := by
    rw [hW₀_eq]
    exact integral_fourierInv_unitBumpSchwartz
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  obtain ⟨x₀, hx₀⟩ := hg_cont.norm.exists_forall_ge_of_hasCompactSupport hg_supp.norm
  obtain ⟨B, hB⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := ‖g x₀‖
  have hg_bound : ∀ x : ℝ, ‖g x‖ ≤ M := hx₀
  let I : ℕ → ℝ → ℝ := fun n z ↦
    ∫ u : ℝ, ‖g (u - z / ((n : ℝ) + 1)) - g u‖
  have hdom : ∀ n : ℕ, ∀ z : ℝ, ‖‖W₀ z‖ * I n z‖ ≤ ‖W₀ z‖ * (2 * ∫ u : ℝ, ‖g u‖) := by
    intro n z
    have hI_nonneg : 0 ≤ I n z := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hI_nonneg)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hshift : Integrable (fun u : ℝ ↦ ‖g (u - z / ((n : ℝ) + 1))‖) volume :=
      hg_int.norm.comp_sub_right (z / ((n : ℝ) + 1))
    calc
      I n z ≤ ∫ u : ℝ, (‖g (u - z / ((n : ℝ) + 1))‖ + ‖g u‖) := by
        refine integral_mono ?_ (hshift.add hg_int.norm) fun u ↦ norm_sub_le _ _
        refine (hshift.add hg_int.norm).mono'
          ((hg_cont.comp (continuous_id.sub continuous_const) |>.sub
            hg_cont).norm.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun u ↦ ?_)
        rw [Real.norm_eq_abs, abs_norm, Pi.add_apply]
        exact norm_sub_le _ _
      _ = (∫ u : ℝ, ‖g (u - z / ((n : ℝ) + 1))‖) + ∫ u : ℝ, ‖g u‖ :=
        integral_add hshift hg_int.norm
      _ = 2 * ∫ u : ℝ, ‖g u‖ := by
        rw [integral_sub_right_eq_self (fun u : ℝ ↦ ‖g u‖), two_mul]
  have hpoint : ∀ z : ℝ, Tendsto (fun n : ℕ ↦ ‖W₀ z‖ * I n z) atTop (𝓝 0) := by
    intro z
    rw [← mul_zero ‖W₀ z‖]
    refine Tendsto.const_mul ‖W₀ z‖ ?_
    let K_box : Set ℝ := Metric.closedBall (0 : ℝ) (max B 0 + 1)
    have hK_box : IsCompact K_box := isCompact_closedBall 0 _
    have hbound_fn : Integrable (K_box.indicator (fun _ : ℝ ↦ 2 * M)) volume :=
      (integrableOn_const (hs := hK_box.measure_lt_top.ne) (C := 2 * M)).integrable_indicator
        hK_box.measurableSet
    have hzero_int : (∫ u : ℝ, (0 : ℝ)) = 0 := integral_zero ℝ ℝ
    dsimp only [I]
    rw [← hzero_int]
    refine tendsto_integral_filter_of_dominated_convergence
      (K_box.indicator (fun _ : ℝ ↦ 2 * M)) ?_ ?_ hbound_fn ?_
    · refine Filter.Eventually.of_forall fun n ↦ ?_
      exact (hg_cont.comp (continuous_id.sub continuous_const) |>.sub
        hg_cont).norm.aestronglyMeasurable
    · refine (eventually_ge_atTop (Nat.ceil |z|)).mono fun n hn ↦
        Filter.Eventually.of_forall fun u ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hz_le : |z| ≤ (n : ℝ) + 1 :=
        (Nat.le_ceil |z|).trans (by exact_mod_cast Nat.le_succ_of_le hn)
      have hdiv_le : |z / ((n : ℝ) + 1)| ≤ 1 := by
        rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]
        exact hz_le
      rw [Real.norm_eq_abs, abs_norm]
      by_cases hu : u ∈ K_box
      · rw [Set.indicator_of_mem hu]
        calc
          ‖g (u - z / ((n : ℝ) + 1)) - g u‖ ≤ ‖g (u - z / ((n : ℝ) + 1))‖ + ‖g u‖ :=
            norm_sub_le _ _
          _ ≤ M + M := add_le_add (hg_bound _) (hg_bound _)
          _ = 2 * M := (two_mul M).symm
      · rw [Set.indicator_of_notMem hu]
        simp only [K_box, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hu
        have hu1 : u ∉ tsupport g := fun hmem ↦ by
          have hb := Metric.mem_closedBall.mp (hB hmem)
          rw [dist_zero_right, Real.norm_eq_abs] at hb
          linarith [le_max_left B 0]
        have hu2 : u - z / ((n : ℝ) + 1) ∉ tsupport g := fun hmem ↦ by
          have hb := Metric.mem_closedBall.mp (hB hmem)
          rw [dist_zero_right, Real.norm_eq_abs] at hb
          have habs : |u| ≤ |u - z / ((n : ℝ) + 1)| + |z / ((n : ℝ) + 1)| := by
            simpa using abs_add_le (u - z / ((n : ℝ) + 1)) (z / ((n : ℝ) + 1))
          linarith [le_max_left B 0]
        rw [image_eq_zero_of_notMem_tsupport hu2, image_eq_zero_of_notMem_tsupport hu1,
          sub_zero, norm_zero]
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      have hlim_arg : Tendsto (fun n : ℕ ↦ u - z / ((n : ℝ) + 1)) atTop (𝓝 u) := by
        simpa using (tendsto_const_nhds (x := u)).sub
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hlim_g : Tendsto (fun n : ℕ ↦ g (u - z / ((n : ℝ) + 1)) - g u) atTop (𝓝 (g u - g u)) :=
        (hg_cont.continuousAt.tendsto.comp hlim_arg).sub tendsto_const_nhds
      rw [sub_self] at hlim_g
      simpa using hlim_g.norm
  have hprod_int : ∀ n : ℕ,
      Integrable (Function.uncurry fun u z : ℝ ↦ ‖W₀ z‖ * ‖g (u - z / ((n : ℝ) + 1)) - g u‖)
        (volume.prod volume) := by
    intro n
    have hprod0 : Integrable (Function.uncurry fun u z : ℝ ↦ ‖g u‖ * ‖W₀ z‖) (volume.prod volume) :=
      hg_int.norm.mul_prod hW₀_int.norm
    have hprod1 : Integrable (Function.uncurry fun u z : ℝ ↦ ‖W₀ z‖ * ‖g u‖)
        (volume.prod volume) := by
      simpa [Function.uncurry, mul_comm] using hprod0
    have hprod2 : Integrable (Function.uncurry fun u z : ℝ ↦ ‖W₀ z‖ * ‖g (u - z / ((n : ℝ) + 1))‖)
        (volume.prod volume) := by
      have hmp := measurePreserving_prod_sub_div ((n : ℝ) + 1)
      let e0 : ℝ × ℝ ≃ ℝ × ℝ :=
        { toFun := fun p : ℝ × ℝ ↦ (p.1 - p.2 / ((n : ℝ) + 1), p.2)
          invFun := fun p : ℝ × ℝ ↦ (p.1 + p.2 / ((n : ℝ) + 1), p.2)
          left_inv := fun ⟨u, z⟩ ↦ by simp
          right_inv := fun ⟨u, z⟩ ↦ by simp }
      let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
        { e0 with
          measurable_toFun := by dsimp [e0]; fun_prop
          measurable_invFun := by dsimp [e0]; fun_prop }
      have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod0
      refine hcomp.congr (.of_forall fun ⟨u, z⟩ ↦ ?_)
      simp [Function.uncurry, mul_comm]
    refine (hprod2.add hprod1).mono'
      ((hW₀_int.norm.aestronglyMeasurable.comp_snd).mul
        ((hg_cont.comp (continuous_fst.sub (continuous_snd.div_const _)) |>.sub
          (hg_cont.comp continuous_fst)).norm.aestronglyMeasurable)) ?_
    refine Filter.Eventually.of_forall fun ⟨u, z⟩ ↦ ?_
    simp only [Function.uncurry, Pi.add_apply, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
  have hlim_outer : Tendsto (fun n : ℕ ↦ ∫ z : ℝ, ‖W₀ z‖ * I n z) atTop (𝓝 0) := by
    have h0 : (∫ z : ℝ, (0 : ℝ)) = 0 := integral_zero ℝ ℝ
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z : ℝ ↦ ‖W₀ z‖ * (2 * ∫ u : ℝ, ‖g u‖))
      (Filter.Eventually.of_forall fun n ↦ ?_)
      (Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall (hdom n))
      (hW₀_int.norm.mul_const _)
      (Filter.Eventually.of_forall hpoint)
    simpa [I, integral_const_mul] using (hprod_int n).integral_prod_right.aestronglyMeasurable
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim_outer
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set R : ℝ := (n : ℝ) + 1
  set WRS : 𝓢(ℝ, ℂ) := 𝓕⁻ (scaledBumpSchwartz hn_pos)
  set WR : ℝ → ℂ := (WRS : ℝ → ℂ)
  have hWR_eq : WR = 𝓕⁻ (scaledBumpSchwartz hn_pos : ℝ → ℂ) :=
    SchwartzMap.fourierInv_coe _
  rw [← hWR_eq]
  have hWR_int : Integrable WR volume := WRS.integrable
  have h_pointwise : ∀ u : ℝ,
      ‖(WR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) u - g u‖ ≤
        ∫ z : ℝ, ‖W₀ z‖ * ‖g (u - z / R) - g u‖ := by
    intro u
    have hsub_y : (WR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) u =
        ∫ z : ℝ, W₀ z * g (u - z / R) := by
      have hscale := Measure.integral_comp_mul_left
        (fun z : ℝ ↦ W₀ z * g (u - z / R)) R
      simp only [abs_inv, abs_of_pos hn_pos] at hscale
      calc
        (WR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) u
          = ∫ y : ℝ, (R : ℂ) * W₀ (R * y) * g (u - y) := by
            rw [MeasureTheory.convolution_def]
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            change WR y * g (u - y) = (R : ℂ) * W₀ (R * y) * g (u - y)
            rw [hWR_eq, fourierInv_scaledBumpSchwartz_eq hn_pos y, ← hW₀_eq]
        _ = (R : ℂ) * ∫ y : ℝ, W₀ (R * y) * g (u - y) := by
            simp_rw [mul_assoc]
            rw [integral_const_mul]
        _ = ∫ z : ℝ, W₀ z * g (u - z / R) := by
            have hscale' : (R : ℂ) * ∫ y : ℝ, W₀ (R * y) * g (u - (R * y) / R) =
                ∫ z : ℝ, W₀ z * g (u - z / R) := by
              rw [hscale, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
                mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hn_pos.ne'), one_mul]
            rw [← hscale']
            congr 1
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            dsimp only
            rw [mul_div_cancel_left₀ _ hn_pos.ne']
    have hgu_eq : g u = ∫ z : ℝ, W₀ z * g u := by
      rw [integral_mul_const, hW₀_one, one_mul]
    have hint1 : Integrable (fun z : ℝ ↦ W₀ z * g (u - z / R)) volume := by
      refine (hW₀_int.norm.const_mul M).mono'
        (hW₀_int.aestronglyMeasurable.mul
          (hg_cont.comp (continuous_const.sub (continuous_id.div_const R))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [norm_mul, mul_comm ‖W₀ z‖]
      exact mul_le_mul_of_nonneg_right (hg_bound _) (norm_nonneg _)
    have hint2 : Integrable (fun z : ℝ ↦ W₀ z * g u) volume := hW₀_int.mul_const _
    conv_lhs => rw [hsub_y, hgu_eq]
    rw [← integral_sub hint1 hint2]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [← mul_sub, norm_mul]
  have h_outer_lhs : Integrable (fun u : ℝ ↦
      ‖(WR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) u - g u‖) volume :=
    ((hWR_int.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hg_int).integral_prod_left.sub
      hg_int).norm
  have h_outer_rhs : Integrable (fun u : ℝ ↦
      ∫ z : ℝ, ‖W₀ z‖ * ‖g (u - z / R) - g u‖) volume :=
    (hprod_int n).integral_prod_left
  calc
    ∫ u : ℝ, ‖(WR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) u - g u‖
      ≤ ∫ u : ℝ, ∫ z : ℝ, ‖W₀ z‖ * ‖g (u - z / R) - g u‖ :=
        integral_mono h_outer_lhs h_outer_rhs h_pointwise
    _ = ∫ z : ℝ, ∫ u : ℝ, ‖W₀ z‖ * ‖g (u - z / R) - g u‖ :=
        MeasureTheory.integral_integral_swap (hprod_int n)
    _ = ∫ z : ℝ, ‖W₀ z‖ * I n z := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only [I]
        rw [integral_const_mul]

/-- **Wiener's $L^1(\mathbb{R})$ Tauberian uniqueness theorem.** Let
$K \in L^1(\mathbb{R}, \mathbb{C})$ have smooth, everywhere nonvanishing Fourier transform
($\mathcal{F} K \in C^\infty(\mathbb{R}, \mathbb{C})$ and $\mathcal{F} K(\xi) \ne 0$ for all
$\xi \in \mathbb{R}$). If $\phi : \mathbb{R} \to \mathbb{C}$ is
almost everywhere strongly measurable, uniformly bounded on $\mathbb{R}$, and satisfies
$\int_{\mathbb{R}} K(u - v)\,\phi(u)\,\mathrm{d}u = 0$ for every $v \in \mathbb{R}$, then
$\phi = 0$ almost everywhere on $\mathbb{R}$. -/
theorem Integrable.ae_eq_zero_of_integral_sub_mul_eq_zero {K ϕ : ℝ → ℂ}
    (hK : Integrable K volume) (hK_smooth : ContDiff ℝ ∞ (𝓕 K))
    (hK_ne : ∀ ξ : ℝ, 𝓕 K ξ ≠ 0)
    (hϕ_meas : AEStronglyMeasurable ϕ volume)
    (hϕ_bdd : ∃ M : ℝ, ∀ u : ℝ, ‖ϕ u‖ ≤ M)
    (hconv : ∀ v : ℝ, ∫ u : ℝ, K (u - v) * ϕ u = 0) :
    ϕ =ᵐ[volume] 0 := by
  obtain ⟨M, hM⟩ := hϕ_bdd
  have htest : ∀ g : ℝ → ℂ, Continuous g → HasCompactSupport g → ∫ u : ℝ, g u * ϕ u = 0 := by
    intro g hg_cont hg_supp
    have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
    have hlim := tendsto_integral_scaledBump_convolution_sub g hg_cont hg_supp
    have hzero_n : ∀ n : ℕ,
        ∫ u : ℝ, ((𝓕⁻ (scaledBumpSchwartz (by positivity : (0 : ℝ) < (n : ℝ) + 1) : ℝ → ℂ))
          ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) u * ϕ u = 0 := by
      intro n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      set GS : 𝓢(ℝ, ℂ) := 𝓕⁻ (wienerQuotientSchwartz hK_smooth hK_ne hn_pos)
      set G : ℝ → ℂ := (GS : ℝ → ℂ)
      have hG_eq : G = 𝓕⁻ (wienerQuotientSchwartz hK_smooth hK_ne hn_pos : ℝ → ℂ) :=
        SchwartzMap.fourierInv_coe _
      have hG_int : Integrable G volume := GS.integrable
      obtain ⟨CG, _, hCG⟩ := GS.decay 0 0
      have hG_bound : ∀ t : ℝ, ‖G t‖ ≤ CG := fun t ↦ by simpa using hCG t
      have hGg_int : Integrable (G ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) volume :=
        (hG_int.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hg_int).integral_prod_left
      have hassoc :
          (G ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K =
          (G ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g :=
        by
        ext u
        have hfg_ae :
            ∀ᵐ y ∂volume, ConvolutionExistsAt G g y (ContinuousLinearMap.mul ℂ ℂ) volume :=
          (hG_int.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hg_int).prod_right_ae
        have hgk_norm_int : Integrable ((fun x : ℝ ↦ ‖g x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
            (fun x : ℝ ↦ ‖K x‖)) volume :=
          (hg_int.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
            hK.norm).integral_prod_left
        have hgk_ae : ∀ᵐ x ∂volume, ConvolutionExistsAt (fun x : ℝ ↦ ‖g x‖) (fun x : ℝ ↦ ‖K x‖) x
            (ContinuousLinearMap.mul ℝ ℝ) volume :=
          (hg_int.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hK.norm).prod_right_ae
        have hfgk_u : ConvolutionExistsAt (fun x : ℝ ↦ ‖G x‖)
            ((fun x : ℝ ↦ ‖g x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun x : ℝ ↦ ‖K x‖)) u
            (ContinuousLinearMap.mul ℝ ℝ) volume := by
          refine ((hgk_norm_int.comp_sub_left u).const_mul CG).mono'
            (hG_int.norm.aestronglyMeasurable.mul
              (hgk_norm_int.comp_sub_left u).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun t ↦ ?_)
          have hnonneg : 0 ≤ ((fun x : ℝ ↦ ‖g x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
              (fun x : ℝ ↦ ‖K x‖)) (u - t) :=
            integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
          simp only [ContinuousLinearMap.mul_apply', Real.norm_eq_abs, abs_mul, abs_norm,
            abs_of_nonneg hnonneg]
          exact mul_le_mul_of_nonneg_right (hG_bound t) hnonneg
        have h1 := MeasureTheory.convolution_assoc
          (ContinuousLinearMap.mul ℂ ℂ) (ContinuousLinearMap.mul ℂ ℂ)
          (ContinuousLinearMap.mul ℂ ℂ) (ContinuousLinearMap.mul ℂ ℂ)
          (fun a b c ↦ by simp [mul_assoc])
          hG_int.aestronglyMeasurable hg_int.aestronglyMeasurable hK.aestronglyMeasurable
          hfg_ae hgk_ae hfgk_u
        have h2 := MeasureTheory.convolution_assoc
          (ContinuousLinearMap.mul ℂ ℂ) (ContinuousLinearMap.mul ℂ ℂ)
          (ContinuousLinearMap.mul ℂ ℂ) (ContinuousLinearMap.mul ℂ ℂ)
          (fun a b c ↦ by simp [mul_assoc])
          hG_int.aestronglyMeasurable hK.aestronglyMeasurable hg_int.aestronglyMeasurable
          ((hG_int.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hK).prod_right_ae)
          ((hK.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg_int.norm).prod_right_ae)
          (by
            have hkg_norm_int :
                Integrable ((fun x : ℝ ↦ ‖K x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
                  (fun x : ℝ ↦ ‖g x‖)) volume :=
              (hK.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
                hg_int.norm).integral_prod_left
            refine ((hkg_norm_int.comp_sub_left u).const_mul CG).mono'
              (hG_int.norm.aestronglyMeasurable.mul
                (hkg_norm_int.comp_sub_left u).aestronglyMeasurable)
              (Filter.Eventually.of_forall fun t ↦ ?_)
            have hnonneg : 0 ≤ ((fun x : ℝ ↦ ‖K x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
                (fun x : ℝ ↦ ‖g x‖)) (u - t) :=
              integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
            simp only [ContinuousLinearMap.mul_apply', Real.norm_eq_abs, abs_mul, abs_norm,
              abs_of_nonneg hnonneg]
            exact mul_le_mul_of_nonneg_right (hG_bound t) hnonneg)
        have hsymm_gk : g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K =
            K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g :=
          MeasureTheory.convolution_symm (ContinuousLinearMap.mul ℂ ℂ)
            (ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ mul_comm y x)
        rw [h1, h2, hsymm_gk]
      have hWR_eq : (𝓕⁻ (scaledBumpSchwartz hn_pos : ℝ → ℂ))
          ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g =
          (G ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g)
            ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K := by
        rw [hassoc, hG_eq, convolution_wienerQuotient_eq hK hK_smooth hK_ne hn_pos]
      rw [hWR_eq]
      exact integral_convolution_mul_eq_zero hGg_int hK hϕ_meas ⟨M, hM⟩ hconv
    have h_norm_tendsto : Tendsto (fun _ : ℕ ↦ ‖∫ u : ℝ, g u * ϕ u‖) atTop (𝓝 0) := by
      have hlim_scaled : Tendsto (fun n : ℕ ↦
          max M 0 * ∫ u : ℝ, ‖((𝓕⁻ (scaledBumpSchwartz
            (by positivity : (0 : ℝ) < (n : ℝ) + 1) : ℝ → ℂ))
            ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) u - g u‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using hlim.const_mul (max M 0)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim_scaled
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      set WR : ℝ → ℂ := 𝓕⁻ (scaledBumpSchwartz hn_pos : ℝ → ℂ)
      have hWR_int : Integrable WR volume := by
        have hWR_coe : ((𝓕⁻ (scaledBumpSchwartz hn_pos) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = WR :=
          SchwartzMap.fourierInv_coe _
        rw [← hWR_coe]
        exact (𝓕⁻ (scaledBumpSchwartz hn_pos)).integrable
      have hWRg_int : Integrable (WR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) volume :=
        (hWR_int.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hg_int).integral_prod_left
      have hint_a : Integrable (fun u : ℝ ↦ g u * ϕ u) volume := by
        refine (hg_int.norm.const_mul (max M 0)).mono'
          (hg_int.aestronglyMeasurable.mul hϕ_meas) (Filter.Eventually.of_forall fun u ↦ ?_)
        rw [norm_mul, mul_comm ‖g u‖]
        exact mul_le_mul_of_nonneg_right ((hM u).trans (le_max_left M 0)) (norm_nonneg _)
      have hint_b : Integrable (fun u : ℝ ↦ (WR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) u * ϕ u)
          volume := by
        refine (hWRg_int.norm.const_mul (max M 0)).mono'
          (hWRg_int.aestronglyMeasurable.mul hϕ_meas) (Filter.Eventually.of_forall fun u ↦ ?_)
        rw [norm_mul, mul_comm ‖(WR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) u‖]
        exact mul_le_mul_of_nonneg_right ((hM u).trans (le_max_left M 0)) (norm_nonneg _)
      have hsub_eq : ∫ u : ℝ, g u * ϕ u =
          ∫ u : ℝ, (g u - (WR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) u) * ϕ u := by
        simp_rw [sub_mul]
        rw [integral_sub hint_a hint_b, hzero_n n, sub_zero]
      rw [hsub_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom_int : Integrable (fun u : ℝ ↦
          max M 0 * ‖(WR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) u - g u‖) volume :=
        (hWRg_int.sub hg_int).norm.const_mul _
      calc
        ∫ u : ℝ, ‖(g u - (WR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) u) * ϕ u‖
          ≤ ∫ u : ℝ, max M 0 * ‖(WR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) u - g u‖ := by
            refine integral_mono ((hint_a.sub hint_b).norm.congr (.of_forall fun u ↦ by
              simp [sub_mul])) hdom_int fun u ↦ ?_
            rw [norm_mul, norm_sub_rev,
              mul_comm ‖(WR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) u - g u‖]
            exact mul_le_mul_of_nonneg_right ((hM u).trans (le_max_left M 0)) (norm_nonneg _)
        _ = max M 0 * ∫ u : ℝ, ‖(WR ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) u - g u‖ :=
            integral_const_mul _ _
    exact norm_le_zero_iff.mp
      (le_of_tendsto_of_tendsto' tendsto_const_nhds h_norm_tendsto fun _ ↦ le_rfl)
  have hϕ_loc : LocallyIntegrable ϕ volume := by
    refine locallyIntegrable_iff.mpr fun K_set hK_set ↦ ?_
    refine ((integrableOn_const (hs := hK_set.measure_lt_top.ne) (C := (1 : ℝ))).norm.const_mul
      (max M 0)).mono' hϕ_meas.restrict ?_
    filter_upwards with u
    simp only [Real.norm_eq_abs, abs_one, mul_one]
    exact (hM u).trans (le_max_left M 0)
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hϕ_loc fun g hg_smooth hg_supp ↦ ?_
  have hgc_cont : Continuous (fun u : ℝ ↦ (g u : ℂ)) :=
    Complex.continuous_ofReal.comp hg_smooth.continuous
  have hgc_supp : HasCompactSupport (fun u : ℝ ↦ (g u : ℂ)) :=
    hg_supp.comp_left Complex.ofReal_zero
  simpa [Complex.real_smul] using htest (fun u : ℝ ↦ (g u : ℂ)) hgc_cont hgc_supp

end MeasureTheory
