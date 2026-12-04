/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.WindowedKernel

import TauCeti.Analysis.Fourier.Continuous

/-!
# Weighted L² Off-Diagonal Kernel Estimates for Spectral Multipliers

This file proves the weighted `L²` off-diagonal estimate (Lemma 2.11) for the maximal
heat-multiplier kernels `M_t(x, y)` and `M̃_{t, R}(x, y)` under `(D)`, `(UG)`, `(P_q)`, and
compactly supported Bessel–Sobolev regularity.

## Main results

* `MeasureTheory.scaledHeatKernel_eq_zero_of_measure_ball_eq_top`: vanishing of the kernel when
  the reference ball has infinite measure.
* `MeasureTheory.exists_lintegral_sq_iSup_enorm_weighted_mul_weight_le`: weighted `L²` maximal
  kernel estimate for any smooth weight `w` (`\label{lem:sm-s43}`).
* `MeasureTheory.exists_lintegral_sq_iSup_enorm_heatMultiplierKernel_mul_weight_le`,
  `MeasureTheory.exists_integral_sq_iSup_heatMultiplierKernel_mul_weight_le`: specializations to
  `M_t(x, y)` (`\label{lem:sm-s43}`).
* `MeasureTheory.exists_lintegral_sq_iSup_enorm_tildeMultiplierKernel_mul_weight_le`:
  specialization to `M̃_{t, R}(x, y)`.
-/

public section

noncomputable section

open scoped ENNReal NNReal Real InnerProductSpace ComplexConjugate FourierTransform ContDiff
open MeasureTheory Metric Set Filter Topology Real TemperedDistribution TauCeti
open PaperLib.Spectral PaperLib.MeasureTheory

namespace MeasureTheory

/-- If `μ (ball y (1 / √R)) = ⊤`, then `scaledHeatKernel E P R G t x y = 0` identically. -/
theorem scaledHeatKernel_eq_zero_of_measure_ball_eq_top {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y}
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) {R : ℝ} (hR : 0 < R) (G : BoundedBorelFunction ℝ)
    (t : ℝ) (x y : Y) (htop : μ (ball y (1 / Real.sqrt R)) = ⊤) :
    scaledHeatKernel E P R G t x y = 0 := by
  have hs : 0 < 1 / (2 * R) := by positivity
  have htop_s : μ (ball y (Real.sqrt (1 / (2 * R)))) = ⊤ :=
    (hD.measure_ball_eq_top_iff y y (by positivity) (Real.sqrt_pos.mpr hs)).mp htop
  have hP0 : ∀ u : Y, P (1 / (2 * R)) u y = 0 := fun u ↦ by
    have hle := hUG.2.2 (1 / (2 * R)) hs u y
    rw [htop_s, ENNReal.toReal_top, inv_zero, mul_zero, zero_mul] at hle
    exact abs_nonpos_iff.mp hle
  have hslice0 : kernelSliceLp μ P (1 / (2 * R)) y = 0 := by
    rw [kernelSliceLp_eq_realKernelLp hD hUG hs y (hK.measurable_left hs y)]
    refine Lp.ext ((MemLp.coeFn_toLp _).trans ((Lp.coeFn_zero ℂ 2 μ).mono fun u hu ↦ ?_))
    dsimp only
    rw [hu, Pi.zero_apply, hP0 u, Complex.ofReal_zero]
  rw [scaledHeatKernel_def, hslice0, map_zero, map_zero, inner_zero_right]

private theorem integrable_rescaled_supported {R : ℝ} (hR : 0 < R)
    (m : BoundedBorelFunction ℝ) (hm : ∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) :
    Integrable (fun u : ℝ ↦ m (R * u)) volume := by
  refine Integrable.mono'
    ((integrable_indicator_iff (s := Icc (1 / 2 : ℝ) 2) measurableSet_Icc).mpr
      (integrableOn_const (s := Icc (1 / 2 : ℝ) 2) (C := ‖m‖) (hs := measure_Icc_lt_top.ne)))
    (m.measurable.comp (measurable_const_mul R)).aestronglyMeasurable (.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Icc (1 / 2 : ℝ) 2
  · rw [Set.indicator_of_mem hu]; exact m.norm_coe_le_norm (R * u)
  · rw [Set.indicator_of_notMem hu,
      hm (R * u) fun hmem ↦ hu ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩, norm_zero]

private theorem weightedSymbol_eq_windowed {R : ℝ} (hR : 0 < R) {w : ℝ → ℝ} (hw : Continuous w)
    (m : BoundedBorelFunction ℝ) (hm : ∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) :
    weightedMultiplierSymbol R w hw m =
      windowedSymbol R w hw
        (BoundedBorelFunction.ofFunction (fun u : ℝ ↦ m (R * u))
          (m.measurable.comp (measurable_const_mul R))
          ⟨‖m‖, norm_nonneg _, fun u ↦ m.norm_coe_le_norm (R * u)⟩) := by
  ext lam
  simp only [weightedMultiplierSymbol_apply, windowedSymbol_apply, hR, true_and,
    BoundedBorelFunction.ofFunction_apply]
  by_cases hmem : lam ∈ Icc (R / 2) (2 * R)
  · have hmem4 : lam ∈ Icc (R / 4) (4 * R) := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hu : lam / R ∈ Icc (1 / 2 : ℝ) 2 :=
      ⟨(le_div_iff₀ hR).mpr (by linarith [hmem.1]), (div_le_iff₀ hR).mpr (by linarith [hmem.2])⟩
    simp only [hmem, hmem4, ↓reduceIte, wideDyadicWindow_eq_one_of_mem_Icc hu, mul_one,
      mul_div_cancel₀ _ hR.ne']
  · simp only [hmem, ↓reduceIte, hm (R * (lam / R)) (by rwa [mul_div_cancel₀ _ hR.ne']),
      mul_zero, ite_self]

private theorem realKernelLp_congr {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure Y} {P : ℝ → Y → Y → ℝ} {d C_d C c s₁ s₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (h : s₁ = s₂) (x : Y)
    (h1 : Measurable fun u ↦ P s₁ u x) (h2 : Measurable fun u ↦ P s₂ u x) :
    realKernelLp hD hUG hs₁ x h1 = realKernelLp hD hUG hs₂ x h2 := by
  subst h; rfl

private theorem freq_z_re {R : ℝ} (ξ : ℝ) :
    (((1 : ℂ) - ((2 * π * ξ : ℝ) : ℂ) * Complex.I) * ((R⁻¹ : ℝ) : ℂ)).re = R⁻¹ := by
  simp

private def complexKernelFreq {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure Y} (E : ProjValMeasure ℝ (Lp ℂ 2 μ))
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) {R : ℝ} (hR : 0 < R) (y : Y) (x : Y) (ξ : ℝ) : ℂ :=
  complexKernel E hD hUG hK
    (z := ((1 : ℂ) - ((2 * π * ξ : ℝ) : ℂ) * Complex.I) * ((R⁻¹ : ℝ) : ℂ))
    (by rw [freq_z_re]; exact inv_pos.mpr hR) x y

private theorem complexKernelFreq_eq {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure Y} (E : ProjValMeasure ℝ (Lp ℂ 2 μ))
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) {R : ℝ} (hR : 0 < R) (y : Y) (x : Y) (ξ : ℝ)
    (hz : 0 < (((1 : ℂ) - ((2 * π * ξ : ℝ) : ℂ) * Complex.I) * ((R⁻¹ : ℝ) : ℂ)).re) :
    complexKernel E hD hUG hK hz x y = complexKernelFreq E hD hUG hK hR y x ξ :=
  rfl

private theorem measurable_uncurry_complexKernelFreq {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) {R : ℝ} (hR : 0 < R) (y : Y) :
    Measurable (Function.uncurry (complexKernelFreq E hD hUG hK hR y)) := by
  refine measurable_uncurry_of_measurable_of_continuous (fun ξ ↦ ?_) (fun x ↦ ?_)
  · set z : ℂ := ((1 : ℂ) - ((2 * π * ξ : ℝ) : ℂ) * Complex.I) * ((R⁻¹ : ℝ) : ℂ)
    have hz : 0 < z.re := by rw [freq_z_re]; exact inv_pos.mpr hR
    have hs : 0 < z.re / 2 := half_pos hz
    set T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := semigroupOp E (Complex.I * (z.im : ℂ))
    have heq : (fun x : Y ↦ complexKernelFreq E hD hUG hK hR y x ξ) = fun x : Y ↦
        ⟪kernelSliceLp μ P (z.re / 2) x, T (kernelSliceLp μ P (z.re / 2) y)⟫_ℂ := funext fun x ↦ by
      dsimp only [complexKernelFreq, z, T]
      rw [complexKernel_def,
        kernelSliceLp_eq_realKernelLp hD hUG hs x (hK.measurable_left hs x),
        kernelSliceLp_eq_realKernelLp hD hUG hs y (hK.measurable_left hs y)]
    rw [heq]
    have hF : Measurable (Function.uncurry fun x y' : Y ↦
        ⟪kernelSliceLp μ P (z.re / 2) x, T (kernelSliceLp μ P (z.re / 2) y')⟫_ℂ) :=
      measurable_uncurry_inner_kernelSliceLp hD hUG hK hs T
    exact hF.of_uncurry_right
  · have hsR : 0 < R⁻¹ / 2 := half_pos (inv_pos.mpr hR)
    have heq : (fun ξ : ℝ ↦ complexKernelFreq E hD hUG hK hR y x ξ) = fun ξ : ℝ ↦
        ⟪realKernelLp hD hUG hsR x (hK.measurable_left hsR x),
          semigroupOp E (Complex.I * ((-(2 * π * ξ * R⁻¹) : ℝ) : ℂ))
            (realKernelLp hD hUG hsR y (hK.measurable_left hsR y))⟫_ℂ :=
      funext fun ξ ↦ by
        have him : (((1 : ℂ) - ((2 * π * ξ : ℝ) : ℂ) * Complex.I) * ((R⁻¹ : ℝ) : ℂ)).im =
            -(2 * π * ξ * R⁻¹) := by simp
        have hre : (((1 : ℂ) - ((2 * π * ξ : ℝ) : ℂ) * Complex.I) * ((R⁻¹ : ℝ) : ℂ)).re / 2 =
            R⁻¹ / 2 := by rw [freq_z_re]
        dsimp only [complexKernelFreq]
        rw [complexKernel_def, him]
        congr 1
        · exact realKernelLp_congr hD hUG _ hsR hre x _ _
        · congr 1; exact realKernelLp_congr hD hUG _ hsR hre y _ _
    rw [heq]
    exact continuous_const.inner
      ((continuousOn_semigroupOp_apply E (realKernelLp hD hUG hsR y
        (hK.measurable_left hsR y))).comp_continuous (by fun_prop) (fun ξ ↦ by simp))

/-- Low-frequency exterior-ball `L²` bound on `{|ξ| ≤ Λ_l}` via Davies exponential decay. -/
private theorem weightedL2_shell_low_le {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure Y} [SFinite μ] {E : ProjValMeasure ℝ (Lp ℂ 2 μ)}
    {P : ℝ → Y → Y → ℝ} {d C_d C c κ ε s α C_s c₀ C_H C_exp R : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hR : 0 < R) (hCs : 0 < C_s) (hCH : 0 < C_H)
    (y : Y) (l : ℕ) {H_l : ℝ → ℝ≥0∞} (hHl_meas : Measurable H_l) {B_norm : ℝ≥0∞}
    (hHl_bd : ∫⁻ ξ : ℝ, H_l ξ ≤ ENNReal.ofReal (C_H * (2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s))) * B_norm)
    (hKxy_meas : Measurable (Function.uncurry (complexKernelFreq E hD hUG hK hR y)))
    (hlow_ker : ∀ {ξ : ℝ}, |ξ| ≤ 4 * (2 : ℝ) ^ ((l : ℝ) * (1 + α) / 2) →
      ∫⁻ x in (ball y ((2 : ℝ) ^ ((l : ℝ) * α) / Real.sqrt R))ᶜ,
          ‖complexKernelFreq E hD hUG hK hR y x ξ‖ₑ ^ 2 *
          ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ) ∂μ ≤
        ENNReal.ofReal (C_s * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹ *
          (2 : ℝ) ^ ((l : ℝ) * (α * κ)) * Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1))))))
    (hexp : (2 : ℝ) ^ ((l : ℝ) * (1 - 2 * s + α * κ + ε)) *
      Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1)))) ≤ C_exp) :
    let S_lo : Set ℝ := {ξ : ℝ | |ξ| ≤ 4 * (2 : ℝ) ^ ((l : ℝ) * (1 + α) / 2)}
    ∫⁻ x in (ball y ((2 : ℝ) ^ ((l : ℝ) * α) / Real.sqrt R))ᶜ,
        (∫⁻ ξ in S_lo, H_l ξ * ‖complexKernelFreq E hD hUG hK hR y x ξ‖ₑ) ^ 2 *
          ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ) ∂μ ≤
      ENNReal.ofReal (C_s * C_H ^ 2 * C_exp * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹ *
        (2 : ℝ) ^ (-(l : ℝ) * ε)) * B_norm ^ 2 := by
  intro S_lo
  set Kxy := complexKernelFreq E hD hUG hK hR y
  set B_l : Set Y := ball y ((2 : ℝ) ^ ((l : ℝ) * α) / Real.sqrt R)
  set W : Y → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ)
  set Vinv : ℝ := (μ (ball y (1 / Real.sqrt R))).toReal⁻¹
  have hVinv_nn : 0 ≤ Vinv := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hW_meas : Measurable W := by fun_prop
  have hSlo_meas : MeasurableSet S_lo := measurableSet_le continuous_abs.measurable measurable_const
  have hK_x : ∀ x : Y, Measurable fun ξ : ℝ ↦ ‖Kxy x ξ‖ₑ := fun x ↦
    (hKxy_meas.comp ((measurable_const (a := x)).prodMk measurable_id)).eNorm
  have hK_ξ : ∀ ξ : ℝ, Measurable fun x : Y ↦ ‖Kxy x ξ‖ₑ := fun ξ ↦
    (hKxy_meas.comp (measurable_id.prodMk (measurable_const (a := ξ)))).eNorm
  have hcs : ∀ x : Y, (∫⁻ ξ in S_lo, H_l ξ * ‖Kxy x ξ‖ₑ) ^ 2 ≤
      (∫⁻ ξ : ℝ, H_l ξ) * ∫⁻ ξ in S_lo, H_l ξ * ‖Kxy x ξ‖ₑ ^ 2 := fun x ↦ by
    have hrew : (∫⁻ ξ in S_lo, H_l ξ * ‖Kxy x ξ‖ₑ) =
        ∫⁻ ξ in S_lo, H_l ξ ^ (1 / 2 : ℝ) * (H_l ξ ^ (1 / 2 : ℝ) * ‖Kxy x ξ‖ₑ) :=
      setLIntegral_congr_fun hSlo_meas fun ξ _ ↦ by
        rw [← mul_assoc]; congr 1
        rw [← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num)]; norm_num
    rw [hrew]
    have hm1 : Measurable fun ξ : ℝ ↦ H_l ξ ^ (1 / 2 : ℝ) := hHl_meas.pow_const _
    have hm2 : Measurable fun ξ : ℝ ↦ H_l ξ ^ (1 / 2 : ℝ) * ‖Kxy x ξ‖ₑ := hm1.mul (hK_x x)
    refine (setLIntegral_mul_sq_le hm1.aemeasurable hm2.aemeasurable).trans ?_
    have h1 : (∫⁻ ξ in S_lo, (H_l ξ ^ (1 / 2 : ℝ)) ^ 2) ≤ ∫⁻ ξ : ℝ, H_l ξ := by
      have : (fun ξ ↦ (H_l ξ ^ (1 / 2 : ℝ)) ^ 2) = H_l := funext fun ξ ↦ by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
      rw [this]; exact setLIntegral_le_lintegral _ _
    have h2 : (∫⁻ ξ in S_lo, (H_l ξ ^ (1 / 2 : ℝ) * ‖Kxy x ξ‖ₑ) ^ 2) =
        ∫⁻ ξ in S_lo, H_l ξ * ‖Kxy x ξ‖ₑ ^ 2 :=
      setLIntegral_congr_fun hSlo_meas fun ξ _ ↦ by
        rw [mul_pow, ← ENNReal.rpow_two (H_l ξ ^ _), ← ENNReal.rpow_mul]; norm_num
    rw [h2]; exact mul_le_mul_left h1 _
  have hswap : ∫⁻ x in B_lᶜ, (∫⁻ ξ in S_lo, H_l ξ * ‖Kxy x ξ‖ₑ ^ 2) * W x ∂μ =
      ∫⁻ ξ in S_lo, H_l ξ * (∫⁻ x in B_lᶜ, ‖Kxy x ξ‖ₑ ^ 2 * W x ∂μ) := by
    have hpush : ∀ x : Y, (∫⁻ ξ in S_lo, H_l ξ * ‖Kxy x ξ‖ₑ ^ 2) * W x =
        ∫⁻ ξ in S_lo, H_l ξ * (‖Kxy x ξ‖ₑ ^ 2 * W x) := fun x ↦ by
      have hm : Measurable fun ξ : ℝ ↦ H_l ξ * ‖Kxy x ξ‖ₑ ^ 2 := hHl_meas.mul ((hK_x x).pow_const 2)
      rw [← lintegral_mul_const _ hm]
      exact setLIntegral_congr_fun hSlo_meas fun ξ _ ↦ by ring
    simp_rw [hpush]
    rw [lintegral_lintegral_swap]
    · exact setLIntegral_congr_fun hSlo_meas fun ξ _ ↦
        lintegral_const_mul _ (((hK_ξ ξ).pow_const 2).mul hW_meas)
    · exact ((hHl_meas.comp measurable_snd).mul
        (((hKxy_meas.eNorm).pow_const 2).mul (hW_meas.comp measurable_fst))).aemeasurable
  calc ∫⁻ x in B_lᶜ, (∫⁻ ξ in S_lo, H_l ξ * ‖Kxy x ξ‖ₑ) ^ 2 * W x ∂μ
      ≤ ∫⁻ x in B_lᶜ, ((∫⁻ ξ : ℝ, H_l ξ) * ∫⁻ ξ in S_lo, H_l ξ * ‖Kxy x ξ‖ₑ ^ 2) * W x ∂μ :=
        setLIntegral_mono' measurableSet_ball.compl fun x _ ↦ mul_le_mul_left (hcs x) _
    _ = (∫⁻ ξ : ℝ, H_l ξ) * ∫⁻ x in B_lᶜ, (∫⁻ ξ in S_lo, H_l ξ * ‖Kxy x ξ‖ₑ ^ 2) * W x ∂μ := by
        simp_rw [mul_assoc]
        exact lintegral_const_mul _ ((Measurable.lintegral_prod_right'
          ((hHl_meas.comp measurable_snd).mul ((hKxy_meas.eNorm).pow_const 2))).mul hW_meas)
    _ = (∫⁻ ξ : ℝ, H_l ξ) * ∫⁻ ξ in S_lo, H_l ξ * (∫⁻ x in B_lᶜ, ‖Kxy x ξ‖ₑ ^ 2 * W x ∂μ) := by
        rw [hswap]
    _ ≤ (∫⁻ ξ : ℝ, H_l ξ) * ∫⁻ ξ in S_lo, H_l ξ *
          ENNReal.ofReal (C_s * Vinv * (2 : ℝ) ^ ((l : ℝ) * (α * κ)) *
            Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1))))) :=
        mul_le_mul_right
          (setLIntegral_mono' hSlo_meas fun ξ hξ ↦ mul_le_mul_right (hlow_ker hξ) _) _
    _ ≤ (∫⁻ ξ : ℝ, H_l ξ) * ((∫⁻ ξ : ℝ, H_l ξ) *
          ENNReal.ofReal (C_s * Vinv * (2 : ℝ) ^ ((l : ℝ) * (α * κ)) *
            Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1)))))) := by
        gcongr
        rw [lintegral_mul_const _ hHl_meas]
        exact mul_le_mul_left (setLIntegral_le_lintegral _ _) _
    _ = (∫⁻ ξ : ℝ, H_l ξ) ^ 2 *
          ENNReal.ofReal (C_s * Vinv * (2 : ℝ) ^ ((l : ℝ) * (α * κ)) *
            Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1))))) := by ring
    _ ≤ (ENNReal.ofReal (C_H * (2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s))) * B_norm) ^ 2 *
          ENNReal.ofReal (C_s * Vinv * (2 : ℝ) ^ ((l : ℝ) * (α * κ)) *
            Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1))))) := by gcongr
    _ = ENNReal.ofReal (C_s * C_H ^ 2 * Vinv *
          ((2 : ℝ) ^ ((l : ℝ) * (1 - 2 * s + α * κ + ε)) *
            Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1))))) *
          (2 : ℝ) ^ (-(l : ℝ) * ε)) * B_norm ^ 2 := by
        rw [mul_pow, ← ENNReal.ofReal_pow (by positivity)]
        rw [show ENNReal.ofReal ((C_H * (2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s))) ^ 2) * B_norm ^ 2 *
              ENNReal.ofReal (C_s * Vinv * (2 : ℝ) ^ ((l : ℝ) * (α * κ)) *
                Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1))))) =
            (ENNReal.ofReal ((C_H * (2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s))) ^ 2) *
              ENNReal.ofReal (C_s * Vinv * (2 : ℝ) ^ ((l : ℝ) * (α * κ)) *
                Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1)))))) * B_norm ^ 2 by ring]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hpow : ((2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s))) ^ 2 * (2 : ℝ) ^ ((l : ℝ) * (α * κ)) =
            (2 : ℝ) ^ ((l : ℝ) * (1 - 2 * s + α * κ + ε)) * (2 : ℝ) ^ (-(l : ℝ) * ε) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul two_pos.le,
            ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 1; push_cast; ring
        calc (C_H * (2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s))) ^ 2 *
              (C_s * Vinv * (2 : ℝ) ^ ((l : ℝ) * (α * κ)) *
                Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1)))))
            = C_s * C_H ^ 2 * Vinv *
                (((2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s))) ^ 2 * (2 : ℝ) ^ ((l : ℝ) * (α * κ))) *
                Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1)))) := by ring
          _ = _ := by rw [hpow]; ring
    _ ≤ ENNReal.ofReal (C_s * C_H ^ 2 * C_exp * Vinv * (2 : ℝ) ^ (-(l : ℝ) * ε)) *
          B_norm ^ 2 := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h1 : C_s * C_H ^ 2 * Vinv *
              ((2 : ℝ) ^ ((l : ℝ) * (1 - 2 * s + α * κ + ε)) *
                Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * (α - 1))))) ≤
            C_s * C_H ^ 2 * Vinv * C_exp :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg two_pos.le (-(l : ℝ) * ε))
        linarith

/-- High-frequency exterior-ball `L²` bound on `{|ξ| > Λ_l}` via Schwartz decay of `𝓕 lam_t`. -/
private theorem weightedL2_shell_high_le {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure Y} [SFinite μ] {E : ProjValMeasure ℝ (Lp ℂ 2 μ)}
    {P : ℝ → Y → Y → ℝ} {d C_d C c κ ε s α C_N C_F C_κ R : ℝ} {N : ℕ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hκ : 0 ≤ κ) (hε : 0 < ε) (hα : 1 < α)
    (hs : s = κ / 2 + ε) (hN_ge : κ + 6 ≤ (N : ℝ)) (hCN : 0 < C_N) (hCF : 0 < C_F)
    (hCκ : 0 < C_κ) (hR : 0 < R) (y : Y) (l : ℕ) {H_l : ℝ → ℝ≥0∞} {I_l B_norm : ℝ≥0∞}
    (hIl_bd : I_l ≤ ENNReal.ofReal (C_F * (2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s))) * B_norm)
    (hHl_hi : ∀ ξ : ℝ, 4 * (2 : ℝ) ^ ((l : ℝ) * (1 + α) / 2) < |ξ| →
      H_l ξ ≤ ENNReal.ofReal (C_N * (2 : ℝ) ^ N * (1 + |ξ|) ^ (-(N : ℝ))) * I_l)
    (hKxy_meas : Measurable (Function.uncurry (complexKernelFreq E hD hUG hK hR y)))
    (hhigh_ker : ∀ τ : ℝ,
      ∫⁻ x : Y, ‖complexKernel E hD hUG hK
          (z := ((1 : ℂ) + (τ : ℂ) * Complex.I) * ((R⁻¹ : ℝ) : ℂ))
          (by simp [hR]) x y‖ₑ ^ 2 *
        ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ) ∂μ ≤
        ENNReal.ofReal (C_κ * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹ * (1 + |τ|) ^ κ)) :
    let S_hi : Set ℝ := {ξ : ℝ | 4 * (2 : ℝ) ^ ((l : ℝ) * (1 + α) / 2) < |ξ|}
    ∫⁻ x in (ball y ((2 : ℝ) ^ ((l : ℝ) * α) / Real.sqrt R))ᶜ,
        (∫⁻ ξ in S_hi, H_l ξ * ‖complexKernelFreq E hD hUG hK hR y x ξ‖ₑ) ^ 2 *
          ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ) ∂μ ≤
      ENNReal.ofReal ((C_N * (2 : ℝ) ^ N * C_F) ^ 2 * (2 / ((N : ℝ) - κ - 3)) *
        (C_κ * (2 * π) ^ κ * (2 / ((N : ℝ) + 1))) *
        (μ (ball y (1 / Real.sqrt R))).toReal⁻¹ * (2 : ℝ) ^ (-(l : ℝ) * ε)) * B_norm ^ 2 := by
  intro S_hi
  set Kxy := complexKernelFreq E hD hUG hK hR y
  set Λ_l : ℝ := 4 * (2 : ℝ) ^ ((l : ℝ) * (1 + α) / 2)
  set p₁ : ℝ := (N : ℝ) - κ - 2
  set p₂ : ℝ := (N : ℝ) + κ + 2
  set W : Y → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ)
  set Vinv : ℝ := (μ (ball y (1 / Real.sqrt R))).toReal⁻¹
  have hVinv_nn : 0 ≤ Vinv := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hΛ_pos : 0 < Λ_l := by positivity
  have hp₁_ge : 4 ≤ p₁ := by dsimp [p₁]; linarith
  have hp₁_gt : 1 < p₁ := by linarith
  have hp₂_gt : 1 < (N : ℝ) + 2 := by linarith
  have hW_meas : Measurable W := by fun_prop
  have hShi_meas : MeasurableSet S_hi := measurableSet_lt measurable_const continuous_abs.measurable
  have hK_x : ∀ x : Y, Measurable fun ξ : ℝ ↦ ‖Kxy x ξ‖ₑ := fun x ↦
    (hKxy_meas.comp ((measurable_const (a := x)).prodMk measurable_id)).eNorm
  have hK_ξ : ∀ ξ : ℝ, Measurable fun x : Y ↦ ‖Kxy x ξ‖ₑ := fun ξ ↦
    (hKxy_meas.comp (measurable_id.prodMk (measurable_const (a := ξ)))).eNorm
  have hhigh_pt : ∀ x : Y, (∫⁻ ξ in S_hi, H_l ξ * ‖Kxy x ξ‖ₑ) ^ 2 ≤
      (ENNReal.ofReal (C_N * (2 : ℝ) ^ N) * I_l) ^ 2 *
        (∫⁻ ξ in S_hi, ENNReal.ofReal ((1 + |ξ|) ^ (-p₁))) *
        (∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + |ξ|) ^ (-p₂)) * ‖Kxy x ξ‖ₑ ^ 2) := fun x ↦ by
    have hstep1 : (∫⁻ ξ in S_hi, H_l ξ * ‖Kxy x ξ‖ₑ) ≤
        (ENNReal.ofReal (C_N * (2 : ℝ) ^ N) * I_l) *
          ∫⁻ ξ in S_hi, ENNReal.ofReal ((1 + |ξ|) ^ (-(N : ℝ))) * ‖Kxy x ξ‖ₑ := by
      have hm : Measurable fun ξ : ℝ ↦ ENNReal.ofReal ((1 + |ξ|) ^ (-(N : ℝ))) * ‖Kxy x ξ‖ₑ :=
        (by fun_prop : Measurable fun ξ : ℝ ↦ ENNReal.ofReal ((1 + |ξ|) ^ (-(N : ℝ)))).mul (hK_x x)
      rw [← lintegral_const_mul _ hm]
      refine setLIntegral_mono' hShi_meas fun ξ hξ ↦ ?_
      calc H_l ξ * ‖Kxy x ξ‖ₑ
          ≤ (ENNReal.ofReal (C_N * (2 : ℝ) ^ N * (1 + |ξ|) ^ (-(N : ℝ))) * I_l) * ‖Kxy x ξ‖ₑ :=
            mul_le_mul_left (hHl_hi ξ hξ) _
        _ = (ENNReal.ofReal (C_N * (2 : ℝ) ^ N) * I_l) *
              (ENNReal.ofReal ((1 + |ξ|) ^ (-(N : ℝ))) * ‖Kxy x ξ‖ₑ) := by
            rw [ENNReal.ofReal_mul (by positivity)]; ring
    have hcs : (∫⁻ ξ in S_hi, ENNReal.ofReal ((1 + |ξ|) ^ (-(N : ℝ))) * ‖Kxy x ξ‖ₑ) ^ 2 ≤
        (∫⁻ ξ in S_hi, ENNReal.ofReal ((1 + |ξ|) ^ (-p₁))) *
          (∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + |ξ|) ^ (-p₂)) * ‖Kxy x ξ‖ₑ ^ 2) := by
      have hrew : (∫⁻ ξ in S_hi, ENNReal.ofReal ((1 + |ξ|) ^ (-(N : ℝ))) * ‖Kxy x ξ‖ₑ) =
          ∫⁻ ξ in S_hi, ENNReal.ofReal ((1 + |ξ|) ^ (-p₁ / 2)) *
            (ENNReal.ofReal ((1 + |ξ|) ^ (-p₂ / 2)) * ‖Kxy x ξ‖ₑ) :=
        setLIntegral_congr_fun hShi_meas fun ξ _ ↦ by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity)]
          congr 3; dsimp [p₁, p₂]; ring
      rw [hrew]
      have hm1 : Measurable fun ξ : ℝ ↦ ENNReal.ofReal ((1 + |ξ|) ^ (-p₁ / 2)) := by fun_prop
      have hm2 : Measurable fun ξ : ℝ ↦ ENNReal.ofReal ((1 + |ξ|) ^ (-p₂ / 2)) * ‖Kxy x ξ‖ₑ :=
        (by fun_prop : Measurable fun ξ : ℝ ↦ ENNReal.ofReal ((1 + |ξ|) ^ (-p₂ / 2))).mul (hK_x x)
      refine (setLIntegral_mul_sq_le hm1.aemeasurable hm2.aemeasurable).trans ?_
      have hsq1 : (fun ξ : ℝ ↦ ENNReal.ofReal ((1 + |ξ|) ^ (-p₁ / 2)) ^ 2) =
          fun ξ : ℝ ↦ ENNReal.ofReal ((1 + |ξ|) ^ (-p₁)) := funext fun ξ ↦ by
        rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast ((1 + |ξ|) ^ _) 2,
          ← Real.rpow_mul (by positivity)]
        congr 2; push_cast; ring
      have hsq2 : (fun ξ : ℝ ↦ (ENNReal.ofReal ((1 + |ξ|) ^ (-p₂ / 2)) * ‖Kxy x ξ‖ₑ) ^ 2) =
          fun ξ : ℝ ↦ ENNReal.ofReal ((1 + |ξ|) ^ (-p₂)) * ‖Kxy x ξ‖ₑ ^ 2 := funext fun ξ ↦ by
        rw [mul_pow, ← ENNReal.ofReal_pow (by positivity),
          ← Real.rpow_natCast ((1 + |ξ|) ^ _) 2, ← Real.rpow_mul (by positivity)]
        congr 3; push_cast; ring
      rw [hsq1, hsq2]
      exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    calc (∫⁻ ξ in S_hi, H_l ξ * ‖Kxy x ξ‖ₑ) ^ 2
        ≤ ((ENNReal.ofReal (C_N * (2 : ℝ) ^ N) * I_l) *
            ∫⁻ ξ in S_hi, ENNReal.ofReal ((1 + |ξ|) ^ (-(N : ℝ))) * ‖Kxy x ξ‖ₑ) ^ 2 :=
          pow_le_pow_left' hstep1 2
      _ = (ENNReal.ofReal (C_N * (2 : ℝ) ^ N) * I_l) ^ 2 *
            (∫⁻ ξ in S_hi, ENNReal.ofReal ((1 + |ξ|) ^ (-(N : ℝ))) * ‖Kxy x ξ‖ₑ) ^ 2 :=
          mul_pow _ _ 2
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right hcs _
  have hker_swap : ∫⁻ x : Y,
        (∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + |ξ|) ^ (-p₂)) * ‖Kxy x ξ‖ₑ ^ 2) * W x ∂μ ≤
      ENNReal.ofReal (C_κ * (2 * π) ^ κ * (2 / ((N : ℝ) + 1)) * Vinv) := by
    have hpush : ∀ x : Y,
        (∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + |ξ|) ^ (-p₂)) * ‖Kxy x ξ‖ₑ ^ 2) * W x =
        ∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + |ξ|) ^ (-p₂)) * (‖Kxy x ξ‖ₑ ^ 2 * W x) := fun x ↦ by
      have hm : Measurable fun ξ : ℝ ↦ ENNReal.ofReal ((1 + |ξ|) ^ (-p₂)) * ‖Kxy x ξ‖ₑ ^ 2 :=
        (by fun_prop : Measurable fun ξ : ℝ ↦ ENNReal.ofReal ((1 + |ξ|) ^ (-p₂))).mul
          ((hK_x x).pow_const 2)
      rw [← lintegral_mul_const _ hm]
      exact lintegral_congr fun ξ ↦ by ring
    simp_rw [hpush]
    rw [lintegral_lintegral_swap]
    · have hinner : ∀ ξ : ℝ, ∫⁻ x : Y, ‖Kxy x ξ‖ₑ ^ 2 * W x ∂μ ≤
          ENNReal.ofReal (C_κ * (2 * π) ^ κ * Vinv * (1 + |ξ|) ^ κ) := fun ξ ↦ by
        have h1 := hhigh_ker (-(2 * π * ξ))
        have hz_eq : ((1 : ℂ) + ((-(2 * π * ξ) : ℝ) : ℂ) * Complex.I) * ((R⁻¹ : ℝ) : ℂ) =
            ((1 : ℂ) - ((2 * π * ξ : ℝ) : ℂ) * Complex.I) * ((R⁻¹ : ℝ) : ℂ) := by
          push_cast; ring
        have hK_eq : (fun x : Y ↦ ‖Kxy x ξ‖ₑ ^ 2 * W x) = fun x : Y ↦
            ‖complexKernel E hD hUG hK
              (z := ((1 : ℂ) + ((-(2 * π * ξ) : ℝ) : ℂ) * Complex.I) * ((R⁻¹ : ℝ) : ℂ))
              (by simp [hR]) x y‖ₑ ^ 2 * W x := funext fun x ↦ by
          dsimp [Kxy, complexKernelFreq]; congr 2; simp only [hz_eq]
        rw [hK_eq]
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        have hτ : 1 + |-(2 * π * ξ)| ≤ 2 * π * (1 + |ξ|) := by
          rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
          have : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
          nlinarith [abs_nonneg ξ]
        have hpow : (1 + |-(2 * π * ξ)|) ^ κ ≤ (2 * π) ^ κ * (1 + |ξ|) ^ κ :=
          (Real.rpow_le_rpow (by positivity) hτ hκ).trans
            (le_of_eq (Real.mul_rpow (by positivity) (by positivity)))
        dsimp [Vinv]
        calc C_κ * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹ * (1 + |-(2 * π * ξ)|) ^ κ
            ≤ C_κ * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹ * ((2 * π) ^ κ * (1 + |ξ|) ^ κ) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = C_κ * (2 * π) ^ κ * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹ * (1 + |ξ|) ^ κ := by
              ring
      calc ∫⁻ ξ : ℝ, ∫⁻ x : Y, ENNReal.ofReal ((1 + |ξ|) ^ (-p₂)) * (‖Kxy x ξ‖ₑ ^ 2 * W x) ∂μ
          = ∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + |ξ|) ^ (-p₂)) * ∫⁻ x : Y, ‖Kxy x ξ‖ₑ ^ 2 * W x ∂μ :=
            lintegral_congr fun ξ ↦ lintegral_const_mul _ (((hK_ξ ξ).pow_const 2).mul hW_meas)
        _ ≤ ∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + |ξ|) ^ (-p₂)) *
              ENNReal.ofReal (C_κ * (2 * π) ^ κ * Vinv * (1 + |ξ|) ^ κ) :=
            lintegral_mono fun ξ ↦ mul_le_mul_right (hinner ξ) _
        _ = ∫⁻ ξ : ℝ, ENNReal.ofReal (C_κ * (2 * π) ^ κ * Vinv) *
              ENNReal.ofReal ((1 + |ξ|) ^ (-((N : ℝ) + 2))) :=
            lintegral_congr fun ξ ↦ by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have hr : (1 + |ξ|) ^ (-p₂) * (1 + |ξ|) ^ κ = (1 + |ξ|) ^ (-((N : ℝ) + 2)) := by
                rw [← Real.rpow_add (by positivity)]; congr 1; dsimp [p₂]; ring
              calc (1 + |ξ|) ^ (-p₂) * (C_κ * (2 * π) ^ κ * Vinv * (1 + |ξ|) ^ κ)
                  = C_κ * (2 * π) ^ κ * Vinv * ((1 + |ξ|) ^ (-p₂) * (1 + |ξ|) ^ κ) := by ring
                _ = _ := by rw [hr]
        _ = ENNReal.ofReal (C_κ * (2 * π) ^ κ * Vinv) *
              ∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + |ξ|) ^ (-((N : ℝ) + 2))) :=
            lintegral_const_mul _ (by fun_prop)
        _ ≤ ENNReal.ofReal (C_κ * (2 * π) ^ κ * Vinv) *
              ENNReal.ofReal (2 / (((N : ℝ) + 2) - 1)) :=
            mul_le_mul_right (lintegral_rpow_one_add_abs_neg_le hp₂_gt) _
        _ = ENNReal.ofReal (C_κ * (2 * π) ^ κ * (2 / ((N : ℝ) + 1)) * Vinv) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    · exact ((by fun_prop : Measurable fun p : Y × ℝ ↦
        ENNReal.ofReal ((1 + |p.2|) ^ (-p₂))).mul
          (((hKxy_meas.eNorm).pow_const 2).mul (hW_meas.comp measurable_fst))).aemeasurable
  have hΛ_dec : Λ_l ^ (1 - p₁) ≤ (2 : ℝ) ^ (-3 * (l : ℝ)) := by
    have hΛ_ge : (2 : ℝ) ^ (l : ℝ) ≤ Λ_l := by
      have hexp : (l : ℝ) ≤ (l : ℝ) * (1 + α) / 2 := by
        have : (1 : ℝ) ≤ (1 + α) / 2 := by linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) l]
      have hpow := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
      dsimp [Λ_l]; linarith [Real.rpow_pos_of_pos two_pos ((l : ℝ) * (1 + α) / 2)]
    calc Λ_l ^ (1 - p₁)
        ≤ ((2 : ℝ) ^ (l : ℝ)) ^ (1 - p₁) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hΛ_ge (by linarith)
      _ = (2 : ℝ) ^ ((l : ℝ) * (1 - p₁)) := (Real.rpow_mul two_pos.le _ _).symm
      _ ≤ (2 : ℝ) ^ (-3 * (l : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            (by nlinarith [Nat.cast_nonneg (α := ℝ) l])
  calc ∫⁻ x in (ball y ((2 : ℝ) ^ ((l : ℝ) * α) / Real.sqrt R))ᶜ,
        (∫⁻ ξ in S_hi, H_l ξ * ‖Kxy x ξ‖ₑ) ^ 2 * W x ∂μ
      ≤ ∫⁻ x in (ball y ((2 : ℝ) ^ ((l : ℝ) * α) / Real.sqrt R))ᶜ,
          ((ENNReal.ofReal (C_N * (2 : ℝ) ^ N) * I_l) ^ 2 *
            (∫⁻ ξ in S_hi, ENNReal.ofReal ((1 + |ξ|) ^ (-p₁))) *
            (∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + |ξ|) ^ (-p₂)) * ‖Kxy x ξ‖ₑ ^ 2)) * W x ∂μ :=
        setLIntegral_mono' measurableSet_ball.compl fun x _ ↦ mul_le_mul_left (hhigh_pt x) _
    _ ≤ ∫⁻ x : Y, ((ENNReal.ofReal (C_N * (2 : ℝ) ^ N) * I_l) ^ 2 *
          (∫⁻ ξ in S_hi, ENNReal.ofReal ((1 + |ξ|) ^ (-p₁)))) *
          ((∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + |ξ|) ^ (-p₂)) * ‖Kxy x ξ‖ₑ ^ 2) * W x) ∂μ := by
        simp_rw [mul_assoc]; exact setLIntegral_le_lintegral _ _
    _ = ((ENNReal.ofReal (C_N * (2 : ℝ) ^ N) * I_l) ^ 2 *
          (∫⁻ ξ in S_hi, ENNReal.ofReal ((1 + |ξ|) ^ (-p₁)))) *
          ∫⁻ x : Y, (∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + |ξ|) ^ (-p₂)) * ‖Kxy x ξ‖ₑ ^ 2) * W x ∂μ :=
        lintegral_const_mul _ ((Measurable.lintegral_prod_right'
          ((by fun_prop : Measurable fun p : Y × ℝ ↦
            ENNReal.ofReal ((1 + |p.2|) ^ (-p₂))).mul ((hKxy_meas.eNorm).pow_const 2))).mul
          hW_meas)
    _ ≤ ((ENNReal.ofReal (C_N * (2 : ℝ) ^ N) *
          (ENNReal.ofReal (C_F * (2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s))) * B_norm)) ^ 2 *
          ENNReal.ofReal (2 / (p₁ - 1) * Λ_l ^ (1 - p₁))) *
          ENNReal.ofReal (C_κ * (2 * π) ^ κ * (2 / ((N : ℝ) + 1)) * Vinv) := by
        gcongr
        exact setLIntegral_rpow_one_add_abs_neg_compl_le hp₁_gt hΛ_pos
    _ ≤ ENNReal.ofReal ((C_N * (2 : ℝ) ^ N * C_F) ^ 2 * (2 / ((N : ℝ) - κ - 3)) *
          (C_κ * (2 * π) ^ κ * (2 / ((N : ℝ) + 1))) * Vinv * (2 : ℝ) ^ (-(l : ℝ) * ε)) *
          B_norm ^ 2 := by
        rw [← mul_assoc (ENNReal.ofReal (C_N * (2 : ℝ) ^ N)),
          ← ENNReal.ofReal_mul (by positivity), mul_pow, ← ENNReal.ofReal_pow (by positivity)]
        rw [show ENNReal.ofReal ((C_N * (2 : ℝ) ^ N *
                (C_F * (2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s)))) ^ 2) * B_norm ^ 2 *
              ENNReal.ofReal (2 / (p₁ - 1) * Λ_l ^ (1 - p₁)) *
              ENNReal.ofReal (C_κ * (2 * π) ^ κ * (2 / ((N : ℝ) + 1)) * Vinv) =
            (ENNReal.ofReal ((C_N * (2 : ℝ) ^ N *
                (C_F * (2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s)))) ^ 2) *
              ENNReal.ofReal (2 / (p₁ - 1) * Λ_l ^ (1 - p₁)) *
              ENNReal.ofReal (C_κ * (2 * π) ^ κ * (2 / ((N : ℝ) + 1)) * Vinv)) *
              B_norm ^ 2 by ring]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have hpow : ((2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s))) ^ 2 * Λ_l ^ (1 - p₁) ≤
            (2 : ℝ) ^ (-(l : ℝ) * ε) := by
          calc ((2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s))) ^ 2 * Λ_l ^ (1 - p₁)
              ≤ (2 : ℝ) ^ ((l : ℝ) * (1 - 2 * s)) * (2 : ℝ) ^ (-3 * (l : ℝ)) := by
                rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul two_pos.le]
                have heq : (l : ℝ) * (1 / 2 - s) * (2 : ℕ) = (l : ℝ) * (1 - 2 * s) := by
                  push_cast; ring
                rw [heq]; exact mul_le_mul_of_nonneg_left hΛ_dec (by positivity)
            _ = (2 : ℝ) ^ ((l : ℝ) * (-2 - 2 * s)) := by
                rw [← Real.rpow_add two_pos]; congr 1; ring
            _ ≤ (2 : ℝ) ^ (-(l : ℝ) * ε) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two
                  (by rw [hs]; nlinarith [Nat.cast_nonneg (α := ℝ) l])
        have hp1_eq : p₁ - 1 = (N : ℝ) - κ - 3 := by dsimp [p₁]; ring
        have hNκ_pos : 0 < (N : ℝ) - κ - 3 := by linarith
        rw [hp1_eq]
        calc (C_N * (2 : ℝ) ^ N * (C_F * (2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s)))) ^ 2 *
              (2 / ((N : ℝ) - κ - 3) * Λ_l ^ (1 - p₁)) *
              (C_κ * (2 * π) ^ κ * (2 / ((N : ℝ) + 1)) * Vinv)
            = (C_N * (2 : ℝ) ^ N * C_F) ^ 2 * (2 / ((N : ℝ) - κ - 3)) *
                (C_κ * (2 * π) ^ κ * (2 / ((N : ℝ) + 1))) * Vinv *
                (((2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s))) ^ 2 * Λ_l ^ (1 - p₁)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Weighted Cauchy–Schwarz summation over Littlewood–Paley shells. -/
private theorem weightedL2_sum_shells {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {a W : Y → ℝ≥0∞} {b : ℕ → Y → ℝ≥0∞} {ε C_0 : ℝ} {B : ℝ≥0∞}
    (hε : 0 < ε) (hC0 : 0 ≤ C_0) (hW : Measurable W) (hb : ∀ l : ℕ, Measurable (b l))
    (hae : ∀ᵐ x ∂μ, a x ≤ ∑' l : ℕ, b l x)
    (hshell : ∀ l : ℕ, ∫⁻ x, b l x ^ 2 * W x ∂μ ≤
      ENNReal.ofReal (C_0 * (2 : ℝ) ^ (-(l : ℝ) * ε)) * B ^ 2) :
    ∫⁻ x, a x ^ 2 * W x ∂μ ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-ε / 2))⁻¹ ^ 2 * C_0) * B ^ 2 := by
  have hgeom_lt : (2 : ℝ) ^ (-ε / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hgeom : Summable fun l : ℕ ↦ ((2 : ℝ) ^ (-ε / 2)) ^ l :=
    summable_geometric_of_lt_one (Real.rpow_nonneg two_pos.le _) hgeom_lt
  set S_ε : ℝ := (1 - (2 : ℝ) ^ (-ε / 2))⁻¹
  have hSε : 0 < S_ε := inv_pos.mpr (sub_pos.mpr hgeom_lt)
  have hpt_cs : ∀ x : Y, (∑' l : ℕ, b l x) ^ 2 ≤
      ENNReal.ofReal S_ε *
        ∑' l : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((l : ℝ) * (ε / 2))) * b l x ^ 2 := fun x ↦ by
    have hrew : (∑' l : ℕ, b l x) = ∑' l : ℕ,
        ENNReal.ofReal ((2 : ℝ) ^ (-(l : ℝ) * (ε / 4))) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((l : ℝ) * (ε / 4))) * b l x) :=
      tsum_congr fun l ↦ by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]; simp
    rw [hrew]
    refine (tsum_mul_sq_le_tsum_sq_mul_tsum_sq _ _).trans ?_
    have h1 : (∑' l : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(l : ℝ) * (ε / 4))) ^ 2) =
        ENNReal.ofReal S_ε := by
      have heq : (fun l : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(l : ℝ) * (ε / 4))) ^ 2) =
          fun l : ℕ ↦ ENNReal.ofReal (((2 : ℝ) ^ (-ε / 2)) ^ l) := funext fun l ↦ by
        rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ _) 2,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast ((2 : ℝ) ^ (-ε / 2)) l,
          ← Real.rpow_mul two_pos.le]
        congr 2; push_cast; ring
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun l ↦ by positivity) hgeom,
        tsum_geometric_of_lt_one (Real.rpow_nonneg two_pos.le _) hgeom_lt]
    have h2 : (∑' l : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ ((l : ℝ) * (ε / 4))) * b l x) ^ 2) =
        ∑' l : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((l : ℝ) * (ε / 2))) * b l x ^ 2 :=
      tsum_congr fun l ↦ by
        rw [mul_pow, ← ENNReal.ofReal_pow (by positivity),
          ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul two_pos.le]
        congr 3; push_cast; ring
    rw [h1, h2]
  have hml : ∀ l : ℕ, Measurable fun x : Y ↦
      ENNReal.ofReal ((2 : ℝ) ^ ((l : ℝ) * (ε / 2))) * (b l x ^ 2 * W x) := fun l ↦
    (((hb l).pow_const 2).mul hW).const_mul _
  calc ∫⁻ x, a x ^ 2 * W x ∂μ
      ≤ ∫⁻ x, (∑' l : ℕ, b l x) ^ 2 * W x ∂μ :=
        lintegral_mono_ae (hae.mono fun x hx ↦ mul_le_mul_left (pow_le_pow_left' hx 2) _)
    _ ≤ ∫⁻ x, (ENNReal.ofReal S_ε *
          ∑' l : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((l : ℝ) * (ε / 2))) * b l x ^ 2) * W x ∂μ :=
        lintegral_mono fun x ↦ mul_le_mul_left (hpt_cs x) _
    _ = ENNReal.ofReal S_ε *
          ∫⁻ x, ∑' l : ℕ,
            ENNReal.ofReal ((2 : ℝ) ^ ((l : ℝ) * (ε / 2))) * (b l x ^ 2 * W x) ∂μ := by
        rw [← lintegral_const_mul' (ENNReal.ofReal S_ε) _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x ↦ ?_
        rw [mul_assoc, ← ENNReal.tsum_mul_right]
        congr 1; exact tsum_congr fun l ↦ by ring
    _ = ENNReal.ofReal S_ε *
          ∑' l : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((l : ℝ) * (ε / 2))) * ∫⁻ x, b l x ^ 2 * W x ∂μ := by
        rw [lintegral_tsum fun l ↦ (hml l).aemeasurable]
        congr 1
        refine tsum_congr fun l ↦ ?_
        exact lintegral_const_mul _ (((hb l).pow_const 2).mul hW)
    _ ≤ ENNReal.ofReal S_ε * ∑' l : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((l : ℝ) * (ε / 2))) *
          (ENNReal.ofReal (C_0 * (2 : ℝ) ^ (-(l : ℝ) * ε)) * B ^ 2) := by
        gcongr with l; exact hshell l
    _ = ENNReal.ofReal S_ε *
          (∑' l : ℕ, ENNReal.ofReal (C_0 * ((2 : ℝ) ^ (-ε / 2)) ^ l)) * B ^ 2 := by
        rw [mul_assoc]; congr 1
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun l ↦ ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hpow : (2 : ℝ) ^ ((l : ℝ) * (ε / 2)) * (2 : ℝ) ^ (-(l : ℝ) * ε) =
            ((2 : ℝ) ^ (-ε / 2)) ^ l := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ _) l,
            ← Real.rpow_mul two_pos.le]
          congr 1; ring
        calc (2 : ℝ) ^ ((l : ℝ) * (ε / 2)) * (C_0 * (2 : ℝ) ^ (-(l : ℝ) * ε))
            = C_0 * ((2 : ℝ) ^ ((l : ℝ) * (ε / 2)) * (2 : ℝ) ^ (-(l : ℝ) * ε)) := by ring
          _ = _ := by rw [hpow]
    _ = ENNReal.ofReal (S_ε ^ 2 * C_0) * B ^ 2 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun l ↦ by positivity) (hgeom.mul_left _),
          tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_nonneg two_pos.le _) hgeom_lt,
          ← ENNReal.ofReal_mul hSε.le]
        congr 2; dsimp [S_ε]; ring

/-- For fixed `y : Y`, `x ↦ ⨆ t > 0, ‖scaledHeatKernel E P R G t x y‖ₑ` is measurable. -/
theorem measurable_iSup_enorm_scaledHeatKernel_left
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y}
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) {R : ℝ} (hR : 0 < R) (G : BoundedBorelFunction ℝ) (y : Y) :
    Measurable fun x : Y ↦ ⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G t.1 x y‖ₑ := by
  have hF : Measurable (Function.uncurry fun x y' : Y ↦
      ⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G t.1 x y'‖ₑ) :=
    measurable_iSup_enorm_scaledHeatKernel hD hUG hK hR G
  exact hF.of_uncurry_right

private theorem boundedBorelFunction_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → BoundedBorelFunction ℝ) (x : ℝ) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [BoundedBorelFunction.zero_apply]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, BoundedBorelFunction.add_apply, ih]

/-- Almost-everywhere subadditivity of maximal multiplier kernels across Littlewood–Paley shells. -/
private theorem weightedL2_ae_subadd {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure Y}
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_w s R : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hq1 : 1 ≤ q) (hs_pos : 0 < s) (hR : 0 < R)
    {w : ℝ → ℝ} (hw : Continuous w) (m : BoundedBorelFunction ℝ)
    (hm : ∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0)
    (hfin : besselPotentialNorm q s (fun u : ℝ ↦ m (R * u)) < ⊤) (y : Y)
    (hwin : ∀ (g : BoundedBorelFunction ℝ),
      ∫⁻ x, (⨆ t : Ioi (0 : ℝ),
          ‖scaledHeatKernel E P R (windowedSymbol R w hw g) t.1 x y‖ₑ) ^ 2 ∂μ ≤
        ENNReal.ofReal (C_w * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
          (eLpNorm (g : ℝ → ℂ) q volume) ^ 2) :
    let hf_int := integrable_rescaled_supported hR m hm
    let g_l : ℕ → BoundedBorelFunction ℝ := fun l ↦
      BoundedBorelFunction.ofFunction (lpShell l (fun u ↦ m (R * u)))
        (lpShell_continuous l hf_int).measurable (lpShell_bounded l hf_int)
    ∀ᵐ x ∂μ, (⨆ t : Ioi (0 : ℝ),
        ‖scaledHeatKernel E P R (weightedMultiplierSymbol R w hw m) t.1 x y‖ₑ) ≤
      ∑' l : ℕ, ⨆ t : Ioi (0 : ℝ),
        ‖scaledHeatKernel E P R (windowedSymbol R w hw (g_l l)) t.1 x y‖ₑ := by
  intro hf_int g_l
  set f : ℝ → ℂ := fun u ↦ m (R * u)
  let f_bb : BoundedBorelFunction ℝ :=
    BoundedBorelFunction.ofFunction f (m.measurable.comp (measurable_const_mul R))
      ⟨‖m‖, norm_nonneg _, fun u ↦ m.norm_coe_le_norm (R * u)⟩
  have hG_eq := weightedSymbol_eq_windowed hR hw m hm
  let G_l : ℕ → BoundedBorelFunction ℝ := fun l ↦ windowedSymbol R w hw (g_l l)
  let rem : ℕ → BoundedBorelFunction ℝ := fun M ↦ f_bb - ∑ l ∈ Finset.range M, g_l l
  let rfn : ℕ → Y → ℝ≥0∞ := fun M x ↦ ⨆ t : Ioi (0 : ℝ),
    ‖scaledHeatKernel E P R (windowedSymbol R w hw (rem M)) t.1 x y‖ₑ
  have hr_meas : ∀ M : ℕ, Measurable (rfn M) := fun M ↦
    measurable_iSup_enorm_scaledHeatKernel_left hD hUG hK hR (windowedSymbol R w hw (rem M)) y
  have hr_tend : Tendsto (fun M : ℕ ↦ ∫⁻ x, rfn M x ^ 2 ∂μ) atTop (𝓝 0) := by
    have ht := tendsto_eLpNorm_sum_lpShell_sub hq1 hs_pos hf_int hfin
    have ht2 : Tendsto (fun M : ℕ ↦
        (eLpNorm (fun u : ℝ ↦ f u - ∑ l ∈ Finset.range M, lpShell l f u) q volume) ^ 2)
        atTop (𝓝 0) := by
      simpa only [sq, mul_zero] using ENNReal.Tendsto.mul ht (Or.inr ENNReal.zero_ne_top)
        ht (Or.inr ENNReal.zero_ne_top)
    have ht_rhs : Tendsto (fun M : ℕ ↦
        ENNReal.ofReal (C_w * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
          (eLpNorm (fun u : ℝ ↦ f u - ∑ l ∈ Finset.range M, lpShell l f u) q volume) ^ 2)
        atTop (𝓝 0) := by
      simpa [mul_zero] using ENNReal.Tendsto.const_mul ht2 (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_rhs
      (fun _ ↦ bot_le) (fun M ↦ ?_)
    have hrem_eq : (rem M : ℝ → ℂ) = fun u : ℝ ↦ f u - ∑ l ∈ Finset.range M, lpShell l f u := by
      ext u
      simp only [rem, BoundedBorelFunction.sub_apply, boundedBorelFunction_sum_apply, f_bb, g_l,
        BoundedBorelFunction.ofFunction_apply, f]
    simpa [rfn, hrem_eq] using hwin (rem M)
  have hex_sub : ∀ k : ℕ, ∃ M : ℕ, ∫⁻ x, rfn M x ^ 2 ∂μ ≤ (1 / 2 : ℝ≥0∞) ^ k := fun k ↦ by
    obtain ⟨M, hM⟩ := (ENNReal.tendsto_atTop_zero.mp hr_tend) ((1 / 2 : ℝ≥0∞) ^ k)
      (ENNReal.pow_pos (by simp) k)
    exact ⟨M, hM M le_rfl⟩
  choose subM hsubM using hex_sub
  have hsum_fin : ∫⁻ x, ∑' k : ℕ, rfn (subM k) x ^ 2 ∂μ < ⊤ := by
    rw [lintegral_tsum fun k ↦ ((hr_meas (subM k)).pow_const 2).aemeasurable]
    calc ∑' k : ℕ, ∫⁻ x, rfn (subM k) x ^ 2 ∂μ
        ≤ ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k := tsum_le_tsum hsubM
      _ = (1 - (1 / 2 : ℝ≥0∞))⁻¹ := ENNReal.tsum_geometric _
      _ < ⊤ := by
        rw [ENNReal.inv_lt_top]
        exact tsub_pos_iff_lt.mpr (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k ↦
    ((hr_meas (subM k)).pow_const 2).aemeasurable) hsum_fin.ne] with x hx
  have hpt : ∀ M : ℕ, (⨆ t : Ioi (0 : ℝ),
        ‖scaledHeatKernel E P R (weightedMultiplierSymbol R w hw m) t.1 x y‖ₑ) ≤
      (∑' l : ℕ, ⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R (G_l l) t.1 x y‖ₑ) + rfn M x :=
    fun M ↦ by
      refine iSup_le fun t ↦ ?_
      have hsym_eq : weightedMultiplierSymbol R w hw m =
          (∑ l ∈ Finset.range M, G_l l) + windowedSymbol R w hw (rem M) := by
        rw [hG_eq]; ext lam
        simp only [BoundedBorelFunction.add_apply, boundedBorelFunction_sum_apply,
          windowedSymbol_apply, G_l, rem, BoundedBorelFunction.sub_apply]
        split_ifs
        · rw [← Finset.mul_sum]; ring
        · simp
      have hker_eq : scaledHeatKernel E P R (weightedMultiplierSymbol R w hw m) t.1 x y =
          (∑ l ∈ Finset.range M, scaledHeatKernel E P R (G_l l) t.1 x y) +
            scaledHeatKernel E P R (windowedSymbol R w hw (rem M)) t.1 x y := by
        simp only [scaledHeatKernel_def, hsym_eq, map_add, map_sum, add_apply,
          FunLike.coe_sum, Finset.sum_apply, inner_add_right, inner_sum]
      rw [hker_eq]
      calc ‖(∑ l ∈ Finset.range M, scaledHeatKernel E P R (G_l l) t.1 x y) +
              scaledHeatKernel E P R (windowedSymbol R w hw (rem M)) t.1 x y‖ₑ
          ≤ ‖∑ l ∈ Finset.range M, scaledHeatKernel E P R (G_l l) t.1 x y‖ₑ +
              ‖scaledHeatKernel E P R (windowedSymbol R w hw (rem M)) t.1 x y‖ₑ :=
            eNorm_add_le _ _
        _ ≤ (∑ l ∈ Finset.range M, ‖scaledHeatKernel E P R (G_l l) t.1 x y‖ₑ) + rfn M x :=
            add_le_add (eNorm_sum_le _ _) (le_iSup (fun s : Ioi (0 : ℝ) ↦
              ‖scaledHeatKernel E P R (windowedSymbol R w hw (rem M)) s.1 x y‖ₑ) t)
        _ ≤ (∑ l ∈ Finset.range M, ⨆ s : Ioi (0 : ℝ), ‖scaledHeatKernel E P R (G_l l) s.1 x y‖ₑ) +
              rfn M x :=
            add_le_add_left (Finset.sum_le_sum fun l _ ↦
              le_iSup (fun s : Ioi (0 : ℝ) ↦ ‖scaledHeatKernel E P R (G_l l) s.1 x y‖ₑ) t) _
        _ ≤ (∑' l : ℕ, ⨆ s : Ioi (0 : ℝ), ‖scaledHeatKernel E P R (G_l l) s.1 x y‖ₑ) + rfn M x :=
            add_le_add_left (sum_le_tsum _) _
  have htend0 : Tendsto (fun k : ℕ ↦ rfn (subM k) x) atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun k : ℕ ↦ rfn (subM k) x ^ 2) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
    rw [ENNReal.tendsto_atTop_zero] at hsq0 ⊢
    intro δ hδ
    obtain ⟨K, hK⟩ := hsq0 (δ ^ 2) (ENNReal.pow_pos hδ 2)
    refine ⟨K, fun k hk ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hsq_lt : δ ^ 2 < rfn (subM k) x ^ 2 := by
      simpa [ENNReal.rpow_two] using ENNReal.rpow_lt_rpow hlt (by norm_num : (0 : ℝ) < 2)
    exact not_lt.mpr (hK k hk) hsq_lt
  exact ge_of_tendsto (by simpa [add_zero] using tendsto_const_nhds.add htend0)
    (Eventually.of_forall fun k ↦ hpt (subM k))

/-- Weighted `L²` maximal kernel estimate for an arbitrary smooth weight `w ∈ C^∞(ℝ)`:
under `(D)`, `(UG)`, `(P_q)`, for every `κ ≥ 0` and `ε > 0`,
`∫ (sup_{t > 0} |M_{t, w}(x, y)|)² (1 + √R d(x, y))^κ dμ(x)` is bounded by
`C · V(y, 1/√R)⁻¹ · ‖m(R ·)‖_{W^{q, κ/2 + ε}}²`. -/
theorem exists_lintegral_sq_iSup_enorm_weighted_mul_weight_le
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace.SeparableSpace Y] {μ : Measure Y}
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P κ ε : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hκ : 0 ≤ κ) (hε : 0 < ε) :
    ∃ C_L > 0, ∀ {R : ℝ}, 0 < R → ∀ (m : BoundedBorelFunction ℝ),
      (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) → ∀ y : Y,
        ∫⁻ x, (⨆ t : Ioi (0 : ℝ),
            ‖scaledHeatKernel E P R (weightedMultiplierSymbol R w hw.continuous m) t.1 x y‖ₑ) ^ 2 *
            ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ) ∂μ ≤
          ENNReal.ofReal (C_L * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
            (besselPotentialNorm q (κ / 2 + ε) (fun u : ℝ ↦ m (R * u))) ^ 2 := by
  have hq2 : 2 ≤ q := hP.1
  have hq1 : 1 ≤ q := le_trans one_le_two hq2
  obtain ⟨C_w, hCw, hwin⟩ :=
    exists_lintegral_sq_iSup_enorm_windowed_le hD hUG hK hCK hP hw.continuous
  -- Case `κ = 0`: immediate from windowed L² bound and `L^q ↪ W^{q, ε}`.
  by_cases hκ0 : κ = 0
  · subst hκ0
    obtain ⟨C_e, hCe, hemb⟩ := exists_eLpNorm_le_besselPotentialNorm hq1 hε
    refine ⟨C_w * C_e ^ 2, by positivity, fun {R} hR m hm y ↦ ?_⟩
    set f : ℝ → ℂ := fun u ↦ m (R * u)
    have hf_int : Integrable f volume := integrable_rescaled_supported hR m hm
    let f_bb : BoundedBorelFunction ℝ :=
      BoundedBorelFunction.ofFunction f (m.measurable.comp (measurable_const_mul R))
        ⟨‖m‖, norm_nonneg _, fun u ↦ m.norm_coe_le_norm (R * u)⟩
    have hG_eq := weightedSymbol_eq_windowed hR hw.continuous m hm
    simp only [zero_div, zero_add, Real.rpow_zero, ENNReal.ofReal_one, mul_one, hG_eq]
    calc ∫⁻ x, (⨆ t : Ioi (0 : ℝ),
            ‖scaledHeatKernel E P R (windowedSymbol R w hw.continuous f_bb) t.1 x y‖ₑ) ^ 2 ∂μ
        ≤ ENNReal.ofReal (C_w * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
            (eLpNorm (f_bb : ℝ → ℂ) q volume) ^ 2 := hwin hR f_bb y
      _ ≤ ENNReal.ofReal (C_w * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
            (ENNReal.ofReal C_e * besselPotentialNorm q ε f) ^ 2 := by
          have hfeq : (f_bb : ℝ → ℂ) = f :=
            funext fun u ↦ BoundedBorelFunction.ofFunction_apply _ _ _ u
          rw [hfeq]; gcongr; exact hemb f hf_int
      _ = ENNReal.ofReal (C_w * C_e ^ 2 * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
            (besselPotentialNorm q ε f) ^ 2 := by
          rw [mul_pow, ← mul_assoc, ← ENNReal.ofReal_pow hCe.le,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  -- Main case `κ > 0`: dyadic Littlewood–Paley decomposition + Davies off-ball decay.
  have hκ_pos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκ0)
  set s : ℝ := κ / 2 + ε
  have hs_pos : 0 < s := by positivity
  set α : ℝ := 1 + ε / (κ + 1)
  have hα_gt : 1 < α := by dsimp [α]; linarith [show 0 < ε / (κ + 1) by positivity]
  have hα_exp : α * κ - 2 * s ≤ -ε := by
    have h1 : ε / (κ + 1) * κ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    dsimp [α, s]; linarith
  obtain ⟨C_sh, hCsh, hshell⟩ := exists_eLpNorm_lpShell_le_besselPotentialNorm hq1 s
  obtain ⟨C_F, hCF, hFl_bd⟩ := exists_lintegral_enorm_fourier_lpShell_le hq2 s
  obtain ⟨C_s, hCs, c₀, hc₀, hlow_ker⟩ :=
    lintegral_sq_complexKernel_compl_ball_mul_weight_le hD hUG hK hCK hκ hα_gt
  obtain ⟨C_κ, hCκ, hhigh_ker⟩ := lintegral_sq_complexKernel_mul_weight_le hD hUG hK hCK hκ
  set N : ℕ := ⌈κ⌉₊ + 6
  have hN_ge : κ + 6 ≤ (N : ℝ) := by
    have : κ ≤ (⌈κ⌉₊ : ℝ) := Nat.le_ceil κ
    dsimp [N]; push_cast; linarith
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by linarith
  have hNκ_pos : (0 : ℝ) < (N : ℝ) - κ - 3 := by linarith
  let ψ : ℝ → ℝ := fun u ↦ w u * wideDyadicWindow u
  have hψ_cd : ContDiff ℝ ∞ ψ := hw.mul wideDyadicWindow_contDiff
  have hψ_cs : HasCompactSupport ψ := wideDyadicWindow_hasCompactSupport.mul_left
  have hψ_pos : tsupport ψ ⊆ Ioi 0 :=
    (tsupport_mul_subset_right.trans tsupport_wideDyadicWindow_subset).trans fun u hu ↦ by
      change 0 < u; linarith [hu.1]
  obtain ⟨C_N0, _, hlam_dec⟩ :=
    exists_one_add_abs_pow_mul_norm_fourier_exp_decay_cutoff_le hψ_cd hψ_cs hψ_pos N
  set C_N : ℝ := max C_N0 1
  have hCN : 0 < C_N := by positivity
  set C_H : ℝ := C_N * (2 / ((N : ℝ) - 1)) * C_F
  have hCH : 0 < C_H := by positivity
  obtain ⟨C_exp, hCexp, hexp_bd⟩ :=
    exists_two_rpow_mul_exp_neg_le hc₀ (sub_pos.mpr hα_gt) (1 - 2 * s + α * κ + ε)
  set C_in : ℝ := C_w * (2 : ℝ) ^ κ * C_sh ^ 2
  set C_lo : ℝ := 2 * (C_s * C_H ^ 2 * C_exp)
  set C_hi : ℝ := 2 * ((C_N * (2 : ℝ) ^ N * C_F) ^ 2 * (2 / ((N : ℝ) - κ - 3)) *
      (C_κ * (2 * π) ^ κ * (2 / ((N : ℝ) + 1))))
  set C_shell : ℝ := C_in + C_lo + C_hi
  have hCshell : 0 < C_shell := by positivity
  have hSε : 0 < (1 - (2 : ℝ) ^ (-ε / 2))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)))
  refine ⟨(1 - (2 : ℝ) ^ (-ε / 2))⁻¹ ^ 2 * C_shell, by positivity, fun {R} hR m hm y ↦ ?_⟩
  by_cases hzero : μ (ball y (1 / Real.sqrt R)) = 0
  · have hμ0 : μ univ = 0 := hD.measure_univ_eq_zero_of_ball_eq_zero y (by positivity) hzero
    have hae0 : ∀ᵐ x ∂μ, (⨆ t : Ioi (0 : ℝ),
        ‖scaledHeatKernel E P R (weightedMultiplierSymbol R w hw.continuous m) t.1 x y‖ₑ) ^ 2 *
        ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ) = 0 :=
      ae_iff.mpr (measure_mono_null (subset_univ _) hμ0)
    rw [lintegral_congr_ae hae0, lintegral_zero]; exact bot_le
  by_cases htop : μ (ball y (1 / Real.sqrt R)) = ⊤
  · simp [scaledHeatKernel_eq_zero_of_measure_ball_eq_top hD hUG hK hR _ _ _ y htop]
  have : SigmaFinite μ := hD.sigmaFinite_of_ball_ne_top y (by positivity) htop
  have hV_pos : 0 < (μ (ball y (1 / Real.sqrt R))).toReal := ENNReal.toReal_pos hzero htop
  set Vinv : ℝ := (μ (ball y (1 / Real.sqrt R))).toReal⁻¹
  have hVinv : 0 < Vinv := inv_pos.mpr hV_pos
  set f : ℝ → ℂ := fun u ↦ m (R * u)
  by_cases htop_b : besselPotentialNorm q s f = ⊤
  · rw [htop_b, ENNReal.top_pow (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have hfin : besselPotentialNorm q s f < ⊤ := lt_top_iff_ne_top.mpr htop_b
  have hf_supp : Function.support f ⊆ Icc (1 / 2 : ℝ) 2 := fun u hu ↦ by
    by_contra hnot
    apply Function.mem_support.mp hu
    exact hm (R * u) fun hmem ↦ hnot ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩
  have hf_int : Integrable f volume := integrable_rescaled_supported hR m hm
  let g_l : ℕ → BoundedBorelFunction ℝ := fun l ↦
    BoundedBorelFunction.ofFunction (lpShell l f) (lpShell_continuous l hf_int).measurable
      (lpShell_bounded l hf_int)
  let G_l : ℕ → BoundedBorelFunction ℝ := fun l ↦ windowedSymbol R w hw.continuous (g_l l)
  set W : Y → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ)
  have hW_meas : Measurable W := by fun_prop
  set b : ℕ → Y → ℝ≥0∞ := fun l x ↦ ⨆ t : Ioi (0 : ℝ),
    ‖scaledHeatKernel E P R (G_l l) t.1 x y‖ₑ
  have hb_meas : ∀ l : ℕ, Measurable (b l) := fun l ↦
    measurable_iSup_enorm_scaledHeatKernel_left hD hUG hK hR (G_l l) y
  have hKxy_meas := measurable_uncurry_complexKernelFreq hD hUG hK hR y
  have hae_sub := weightedL2_ae_subadd hD hUG hK hq1 hs_pos hR hw.continuous m hm hfin y
    (fun g ↦ hwin hR g y)
  have hshell_est : ∀ l : ℕ, ∫⁻ x, b l x ^ 2 * W x ∂μ ≤
      ENNReal.ofReal (C_shell * Vinv * (2 : ℝ) ^ (-(l : ℝ) * ε)) *
        (besselPotentialNorm q s f) ^ 2 := fun l ↦ by
    set B_l : Set Y := ball y ((2 : ℝ) ^ ((l : ℝ) * α) / Real.sqrt R)
    have hin : ∫⁻ x in B_l, b l x ^ 2 * W x ∂μ ≤
        ENNReal.ofReal (C_in * Vinv * (2 : ℝ) ^ (-(l : ℝ) * ε)) *
          (besselPotentialNorm q s f) ^ 2 := by
      have hW_in : ∀ x ∈ B_l,
          W x ≤ ENNReal.ofReal ((2 : ℝ) ^ κ * (2 : ℝ) ^ ((l : ℝ) * (α * κ))) := fun x hx ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsrR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
        have h1 : Real.sqrt R * dist x y ≤ (2 : ℝ) ^ ((l : ℝ) * α) := by
          have := (lt_div_iff₀ hsrR).mp hx
          linarith [mul_comm (dist x y) (Real.sqrt R)]
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((l : ℝ) * α) := Real.one_le_rpow one_le_two (by positivity)
        calc (1 + Real.sqrt R * dist x y) ^ κ
            ≤ (2 * (2 : ℝ) ^ ((l : ℝ) * α)) ^ κ :=
              Real.rpow_le_rpow (by positivity) (by linarith) hκ
          _ = (2 : ℝ) ^ κ * (2 : ℝ) ^ ((l : ℝ) * (α * κ)) := by
              rw [Real.mul_rpow two_pos.le (by positivity), ← Real.rpow_mul two_pos.le]
              congr 2; ring
      have hgl_eq : (g_l l : ℝ → ℂ) = lpShell l f := funext fun u ↦
        BoundedBorelFunction.ofFunction_apply _ _ _ u
      calc ∫⁻ x in B_l, b l x ^ 2 * W x ∂μ
          ≤ ∫⁻ x in B_l, b l x ^ 2 *
              ENNReal.ofReal ((2 : ℝ) ^ κ * (2 : ℝ) ^ ((l : ℝ) * (α * κ))) ∂μ :=
            setLIntegral_mono' measurableSet_ball fun x hx ↦ mul_le_mul_right (hW_in x hx) _
        _ ≤ ∫⁻ x, b l x ^ 2 *
              ENNReal.ofReal ((2 : ℝ) ^ κ * (2 : ℝ) ^ ((l : ℝ) * (α * κ))) ∂μ :=
            setLIntegral_le_lintegral _ _
        _ = (∫⁻ x, b l x ^ 2 ∂μ) *
              ENNReal.ofReal ((2 : ℝ) ^ κ * (2 : ℝ) ^ ((l : ℝ) * (α * κ))) :=
            lintegral_mul_const _ ((hb_meas l).pow_const 2)
        _ ≤ (ENNReal.ofReal (C_w * Vinv) * (eLpNorm (lpShell l f) q volume) ^ 2) *
              ENNReal.ofReal ((2 : ℝ) ^ κ * (2 : ℝ) ^ ((l : ℝ) * (α * κ))) := by
            gcongr; simpa [b, G_l, Vinv, hgl_eq] using hwin hR (g_l l) y
        _ ≤ (ENNReal.ofReal (C_w * Vinv) *
              (ENNReal.ofReal (C_sh * (2 : ℝ) ^ (-s * (l : ℝ))) * besselPotentialNorm q s f) ^ 2) *
              ENNReal.ofReal ((2 : ℝ) ^ κ * (2 : ℝ) ^ ((l : ℝ) * (α * κ))) := by
            gcongr; exact hshell l f hf_int
        _ = ENNReal.ofReal (C_in * Vinv * (2 : ℝ) ^ ((l : ℝ) * (α * κ - 2 * s))) *
              (besselPotentialNorm q s f) ^ 2 := by
            rw [mul_pow, ← ENNReal.ofReal_pow (by positivity)]
            rw [show (ENNReal.ofReal (C_w * Vinv) *
                  (ENNReal.ofReal ((C_sh * (2 : ℝ) ^ (-s * (l : ℝ))) ^ 2) *
                    besselPotentialNorm q s f ^ 2)) *
                  ENNReal.ofReal ((2 : ℝ) ^ κ * (2 : ℝ) ^ ((l : ℝ) * (α * κ))) =
                (ENNReal.ofReal (C_w * Vinv) *
                  ENNReal.ofReal ((C_sh * (2 : ℝ) ^ (-s * (l : ℝ))) ^ 2) *
                  ENNReal.ofReal ((2 : ℝ) ^ κ * (2 : ℝ) ^ ((l : ℝ) * (α * κ)))) *
                  besselPotentialNorm q s f ^ 2 by ring]
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            have hpow : ((2 : ℝ) ^ (-s * (l : ℝ))) ^ 2 * (2 : ℝ) ^ ((l : ℝ) * (α * κ)) =
                (2 : ℝ) ^ ((l : ℝ) * (α * κ - 2 * s)) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul two_pos.le,
                ← Real.rpow_add two_pos]
              congr 1; push_cast; ring
            dsimp [C_in]
            calc C_w * Vinv * (C_sh * (2 : ℝ) ^ (-s * (l : ℝ))) ^ 2 *
                  ((2 : ℝ) ^ κ * (2 : ℝ) ^ ((l : ℝ) * (α * κ)))
                = C_w * (2 : ℝ) ^ κ * C_sh ^ 2 * Vinv *
                  (((2 : ℝ) ^ (-s * (l : ℝ))) ^ 2 * (2 : ℝ) ^ ((l : ℝ) * (α * κ))) := by ring
              _ = _ := by rw [hpow]
        _ ≤ ENNReal.ofReal (C_in * Vinv * (2 : ℝ) ^ (-(l : ℝ) * ε)) *
              (besselPotentialNorm q s f) ^ 2 :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le one_le_two
                (by nlinarith [Nat.cast_nonneg (α := ℝ) l])) (by positivity))) _
    obtain ⟨hFl_int, hFl_lint⟩ := hFl_bd l f hf_int hf_supp
    set I_l : ℝ≥0∞ := ∫⁻ η : ℝ, ‖𝓕 (lpShell l f) η‖ₑ
    set H_l : ℝ → ℝ≥0∞ := fun ξ ↦
      ∫⁻ η : ℝ, ENNReal.ofReal (C_N * (1 + |ξ - η|) ^ (-(N : ℝ))) * ‖𝓕 (lpShell l f) η‖ₑ
    have hFl_meas : Measurable fun η : ℝ ↦ ‖𝓕 (lpShell l f) η‖ₑ :=
      (Integrable.continuous_fourier (lpShell_integrable l hf_int)).measurable.eNorm
    have hHl_meas : Measurable H_l := Measurable.lintegral_prod_right' <|
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal (C_N * (1 + |p.1 - p.2|) ^ (-(N : ℝ)))).mul (hFl_meas.comp measurable_snd)
    have hHl_int : ∫⁻ ξ : ℝ, H_l ξ ≤ ENNReal.ofReal (C_N * (2 / ((N : ℝ) - 1))) * I_l := by
      dsimp [H_l]
      rw [lintegral_lintegral_swap ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal (C_N * (1 + |p.1 - p.2|) ^ (-(N : ℝ)))).mul
        (hFl_meas.comp measurable_snd)).aemeasurable]
      have hinner : ∀ η : ℝ, ∫⁻ ξ : ℝ, ENNReal.ofReal (C_N * (1 + |ξ - η|) ^ (-(N : ℝ))) ≤
          ENNReal.ofReal (C_N * (2 / ((N : ℝ) - 1))) := fun η ↦ by
        rw [lintegral_sub_right_eq_self (f := fun u : ℝ ↦
          ENNReal.ofReal (C_N * (1 + |u|) ^ (-(N : ℝ))))]
        simp_rw [ENNReal.ofReal_mul hCN.le]
        rw [lintegral_const_mul _ (by fun_prop)]
        exact mul_le_mul_right (lintegral_rpow_one_add_abs_neg_le hN_gt1) _
      calc ∫⁻ η : ℝ, ∫⁻ ξ : ℝ, ENNReal.ofReal (C_N * (1 + |ξ - η|) ^ (-(N : ℝ))) *
              ‖𝓕 (lpShell l f) η‖ₑ
          = ∫⁻ η : ℝ, (∫⁻ ξ : ℝ, ENNReal.ofReal (C_N * (1 + |ξ - η|) ^ (-(N : ℝ)))) *
              ‖𝓕 (lpShell l f) η‖ₑ :=
            lintegral_congr fun η ↦ lintegral_mul_const _ (by fun_prop)
        _ ≤ ∫⁻ η : ℝ, ENNReal.ofReal (C_N * (2 / ((N : ℝ) - 1))) * ‖𝓕 (lpShell l f) η‖ₑ :=
            lintegral_mono fun η ↦ mul_le_mul_left (hinner η) _
        _ = ENNReal.ofReal (C_N * (2 / ((N : ℝ) - 1))) * I_l :=
            lintegral_const_mul _ hFl_meas
    have hHl_bessel : ∫⁻ ξ : ℝ, H_l ξ ≤
        ENNReal.ofReal (C_H * (2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s))) * besselPotentialNorm q s f := by
      calc ∫⁻ ξ : ℝ, H_l ξ
          ≤ ENNReal.ofReal (C_N * (2 / ((N : ℝ) - 1))) * I_l := hHl_int
        _ ≤ ENNReal.ofReal (C_N * (2 / ((N : ℝ) - 1))) *
              (ENNReal.ofReal (C_F * (2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s))) *
                besselPotentialNorm q s f) := by gcongr
        _ = ENNReal.ofReal (C_H * (2 : ℝ) ^ ((l : ℝ) * (1 / 2 - s))) *
              besselPotentialNorm q s f := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; dsimp [C_H]; ring
    set Kxy := complexKernelFreq E hD hUG hK hR y
    have hbl_le_H : ∀ x : Y, b l x ≤ ∫⁻ ξ : ℝ, H_l ξ * ‖Kxy x ξ‖ₑ := fun x ↦ by
      refine iSup_le fun ⟨t, ht⟩ ↦ ?_
      let lam_t : ℝ → ℂ := fun u ↦ ((Real.exp (-t * R * u) * Real.exp u * ψ u : ℝ) : ℂ)
      let n_t : ℝ → ℂ := fun u ↦ lam_t u * lpShell l f u
      have hlam_cont : Continuous lam_t := by have := hψ_cd.continuous; fun_prop
      have hlam_cs : HasCompactSupport lam_t :=
        (hψ_cs.mul_left (f := fun u : ℝ ↦ Real.exp (-t * R * u) * Real.exp u)).comp_left
          Complex.ofReal_zero
      have hlam_int : Integrable lam_t volume := hlam_cont.integrable_of_hasCompactSupport hlam_cs
      have hn_cont : Continuous n_t := hlam_cont.mul (lpShell_continuous l hf_int)
      have hn_int : Integrable n_t volume :=
        hn_cont.integrable_of_hasCompactSupport hlam_cs.mul_right
      have hFn_bd : ∀ ξ : ℝ, ‖𝓕 n_t ξ‖ₑ ≤ H_l ξ := fun ξ ↦ by
        rw [fourier_mul_eq_integral hlam_int (lpShell_continuous l hf_int)
          (lpShell_integrable l hf_int) hFl_int ξ]
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun η ↦ ?_)
        rw [eNorm_mul]; refine mul_le_mul_left ?_ _
        have hdec := hlam_dec t ht.le R hR.le (ξ - η)
        have hnorm : ‖𝓕 lam_t (ξ - η)‖ ≤ C_N * (1 + |ξ - η|) ^ (-(N : ℝ)) := by
          have h1 : ‖𝓕 lam_t (ξ - η)‖ ≤ C_N / (1 + |ξ - η|) ^ N :=
            (le_div_iff₀' (by positivity)).mpr (hdec.trans (le_max_left _ _))
          rwa [div_eq_mul_inv, ← Real.rpow_natCast (1 + |ξ - η|) N,
            ← Real.rpow_neg (by positivity)] at h1
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hnorm
      have hFn_int : Integrable (𝓕 n_t) volume := by
        refine ⟨(Integrable.continuous_fourier hn_int).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        calc ∫⁻ ξ : ℝ, ‖𝓕 n_t ξ‖ₑ ≤ ∫⁻ ξ : ℝ, H_l ξ := lintegral_mono hFn_bd
          _ ≤ ENNReal.ofReal (C_N * (2 / ((N : ℝ) - 1))) * I_l := hHl_int
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFl_int.2
      have hmatch : ∀ lam : ℝ, 0 ≤ lam →
          ((Real.exp (-t * lam) : ℝ) : ℂ) * G_l l lam = n_t (lam / R) := fun lam _ ↦ by
        simp only [G_l, windowedSymbol_apply, hR, true_and, g_l,
          BoundedBorelFunction.ofFunction_apply, n_t, lam_t, ψ]
        by_cases hmem : lam ∈ Icc (R / 4) (4 * R)
        · simp only [hmem, ↓reduceIte]; rw [← mul_assoc]; congr 1
          rw [← Complex.ofReal_mul]; congr 1
          have h1 : -t * R * (lam / R) = -t * lam := by field_simp [hR.ne']
          rw [h1]; ring
        · simp only [hmem, ↓reduceIte, mul_zero]
          have h0 : wideDyadicWindow (lam / R) = 0 := by
            by_contra hne
            have hm := tsupport_wideDyadicWindow_subset (subset_tsupport _ hne)
            apply hmem
            exact ⟨by linarith [(lt_div_iff₀ hR).mp hm.1], by linarith [(div_lt_iff₀ hR).mp hm.2]⟩
          simp [h0]
      rw [scaledHeatKernel_eq_integral_fourier hD hUG hK hR ht.le (G_l l) n_t
        hn_cont hn_int hFn_int hmatch x y]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ξ ↦ ?_)
      rw [eNorm_mul, complexKernelFreq_eq E hD hUG hK hR y x ξ]
      exact mul_le_mul_left (hFn_bd ξ) _
    set Λ_l : ℝ := 4 * (2 : ℝ) ^ ((l : ℝ) * (1 + α) / 2)
    set S_lo : Set ℝ := {ξ : ℝ | |ξ| ≤ Λ_l}
    set S_hi : Set ℝ := {ξ : ℝ | Λ_l < |ξ|}
    have hHl_hi : ∀ ξ : ℝ, Λ_l < |ξ| →
        H_l ξ ≤ ENNReal.ofReal (C_N * (2 : ℝ) ^ N * (1 + |ξ|) ^ (-(N : ℝ))) * I_l := fun ξ hξ ↦ by
      dsimp [H_l, I_l]
      rw [← lintegral_const_mul _ hFl_meas]
      refine lintegral_mono fun η ↦ ?_
      by_cases hη : (2 : ℝ) ^ (l + 1) ≤ |η|
      · rw [fourier_lpShell_eq_zero_of_le_abs hf_int hη, eNorm_zero, mul_zero, mul_zero]
      · push Not at hη
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h2l : (2 : ℝ) ^ (l + 1) ≤ Λ_l / 2 := by
          have hexp : (l : ℝ) ≤ (l : ℝ) * (1 + α) / 2 := by
            have : (1 : ℝ) ≤ (1 + α) / 2 := by linarith
            nlinarith [Nat.cast_nonneg (α := ℝ) l]
          have hpow := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
          rw [Real.rpow_natCast] at hpow
          dsimp [Λ_l]; rw [pow_succ]; linarith
        have hhalf : (1 + |ξ|) / 2 ≤ 1 + |ξ - η| := by
          have hsub : |ξ| - |η| ≤ |ξ - η| := abs_sub_abs_le_abs_sub ξ η
          linarith
        have hrpow : (1 + |ξ - η|) ^ (-(N : ℝ)) ≤ (2 : ℝ) ^ N * (1 + |ξ|) ^ (-(N : ℝ)) := by
          calc (1 + |ξ - η|) ^ (-(N : ℝ))
              ≤ ((1 + |ξ|) / 2) ^ (-(N : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith)
            _ = (1 + |ξ|) ^ (-(N : ℝ)) / (2 : ℝ) ^ (-(N : ℝ)) :=
                Real.div_rpow (by positivity) two_pos.le _
            _ = (2 : ℝ) ^ N * (1 + |ξ|) ^ (-(N : ℝ)) := by
                rw [Real.rpow_neg two_pos.le, div_inv_eq_mul, Real.rpow_natCast, mul_comm]
        calc C_N * (1 + |ξ - η|) ^ (-(N : ℝ))
            ≤ C_N * ((2 : ℝ) ^ N * (1 + |ξ|) ^ (-(N : ℝ))) :=
              mul_le_mul_of_nonneg_left hrpow hCN.le
          _ = C_N * (2 : ℝ) ^ N * (1 + |ξ|) ^ (-(N : ℝ)) := by ring
    have hlow_int := weightedL2_shell_low_le hD hUG hK hR hCs hCH y l hHl_meas hHl_bessel
      hKxy_meas (fun {ξ} hξ ↦ by
        simpa [complexKernelFreq, mul_assoc] using hlow_ker hR l hξ y) (hexp_bd l)
    have hhigh_int := weightedL2_shell_high_le hD hUG hK hκ hε hα_gt rfl hN_ge hCN hCF hCκ hR y l
      hFl_lint hHl_hi hKxy_meas (fun τ ↦ hhigh_ker hR τ y)
    have hout : ∫⁻ x in B_lᶜ, b l x ^ 2 * W x ∂μ ≤
        ENNReal.ofReal ((C_lo + C_hi) * Vinv * (2 : ℝ) ^ (-(l : ℝ) * ε)) *
          (besselPotentialNorm q s f) ^ 2 := by
      have hbl_split : ∀ x : Y, b l x ^ 2 ≤
          2 * (∫⁻ ξ in S_lo, H_l ξ * ‖Kxy x ξ‖ₑ) ^ 2 +
          2 * (∫⁻ ξ in S_hi, H_l ξ * ‖Kxy x ξ‖ₑ) ^ 2 := fun x ↦ by
        have htri : b l x ≤
            (∫⁻ ξ in S_lo, H_l ξ * ‖Kxy x ξ‖ₑ) + (∫⁻ ξ in S_hi, H_l ξ * ‖Kxy x ξ‖ₑ) := by
          refine (hbl_le_H x).trans ?_
          have huniv : (univ : Set ℝ) = S_lo ∪ S_hi := by
            ext ξ; simp only [mem_univ, mem_union, S_lo, S_hi, mem_ofPred_eq, true_iff]
            exact le_or_gt |ξ| Λ_l
          rw [← setLIntegral_univ, huniv]
          exact lintegral_union_le _ _ _
        refine (pow_le_pow_left' htri 2).trans ?_
        generalize (∫⁻ ξ in S_lo, H_l ξ * ‖Kxy x ξ‖ₑ) = u
        generalize (∫⁻ ξ in S_hi, H_l ξ * ‖Kxy x ξ‖ₑ) = v
        rcases eq_or_ne u ⊤ with rfl | hu
        · simp
        rcases eq_or_ne v ⊤ with rfl | hv
        · simp
        rw [← ENNReal.ofReal_toReal hu, ← ENNReal.ofReal_toReal hv,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (u.toReal - v.toReal)])
      have hlow_meas : Measurable fun x : Y ↦ (∫⁻ ξ in S_lo, H_l ξ * ‖Kxy x ξ‖ₑ) ^ 2 * W x :=
        ((Measurable.lintegral_prod_right'
          ((hHl_meas.comp measurable_snd).mul hKxy_meas.eNorm)).pow_const 2).mul hW_meas
      have hhigh_meas : Measurable fun x : Y ↦ (∫⁻ ξ in S_hi, H_l ξ * ‖Kxy x ξ‖ₑ) ^ 2 * W x :=
        ((Measurable.lintegral_prod_right'
          ((hHl_meas.comp measurable_snd).mul hKxy_meas.eNorm)).pow_const 2).mul hW_meas
      calc ∫⁻ x in B_lᶜ, b l x ^ 2 * W x ∂μ
          ≤ ∫⁻ x in B_lᶜ, (2 * (∫⁻ ξ in S_lo, H_l ξ * ‖Kxy x ξ‖ₑ) ^ 2 * W x +
              2 * (∫⁻ ξ in S_hi, H_l ξ * ‖Kxy x ξ‖ₑ) ^ 2 * W x) ∂μ :=
            setLIntegral_mono' measurableSet_ball.compl fun x _ ↦ by
              rw [← add_mul]; exact mul_le_mul_left (hbl_split x) _
        _ = 2 * (∫⁻ x in B_lᶜ, (∫⁻ ξ in S_lo, H_l ξ * ‖Kxy x ξ‖ₑ) ^ 2 * W x ∂μ) +
            2 * (∫⁻ x in B_lᶜ, (∫⁻ ξ in S_hi, H_l ξ * ‖Kxy x ξ‖ₑ) ^ 2 * W x ∂μ) := by
            rw [lintegral_add_left (by simp_rw [mul_assoc]; exact hlow_meas.const_mul 2)]
            simp_rw [mul_assoc]
            rw [lintegral_const_mul _ hlow_meas, lintegral_const_mul _ hhigh_meas]
        _ ≤ 2 * (ENNReal.ofReal (C_s * C_H ^ 2 * C_exp * Vinv * (2 : ℝ) ^ (-(l : ℝ) * ε)) *
              (besselPotentialNorm q s f) ^ 2) +
            2 * (ENNReal.ofReal ((C_N * (2 : ℝ) ^ N * C_F) ^ 2 * (2 / ((N : ℝ) - κ - 3)) *
              (C_κ * (2 * π) ^ κ * (2 / ((N : ℝ) + 1))) * Vinv * (2 : ℝ) ^ (-(l : ℝ) * ε)) *
              (besselPotentialNorm q s f) ^ 2) := add_le_add (mul_le_mul_right hlow_int 2)
              (mul_le_mul_right hhigh_int 2)
        _ = ENNReal.ofReal ((C_lo + C_hi) * Vinv * (2 : ℝ) ^ (-(l : ℝ) * ε)) *
              (besselPotentialNorm q s f) ^ 2 := by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← mul_assoc, ← mul_assoc,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 2; dsimp [C_lo, C_hi]; ring
    rw [← lintegral_add_compl _ measurableSet_ball]
    calc (∫⁻ x in B_l, b l x ^ 2 * W x ∂μ) + (∫⁻ x in B_lᶜ, b l x ^ 2 * W x ∂μ)
        ≤ ENNReal.ofReal (C_in * Vinv * (2 : ℝ) ^ (-(l : ℝ) * ε)) *
            (besselPotentialNorm q s f) ^ 2 +
          ENNReal.ofReal ((C_lo + C_hi) * Vinv * (2 : ℝ) ^ (-(l : ℝ) * ε)) *
            (besselPotentialNorm q s f) ^ 2 := add_le_add hin hout
      _ = ENNReal.ofReal (C_shell * Vinv * (2 : ℝ) ^ (-(l : ℝ) * ε)) *
            (besselPotentialNorm q s f) ^ 2 := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; dsimp [C_shell]; ring
  simpa only [mul_assoc] using weightedL2_sum_shells hε (by positivity) hW_meas hb_meas
    hae_sub hshell_est

/-- Weighted `L²` maximal kernel estimate for `M_t(x, y)` (`lintegral` form). -/
theorem exists_lintegral_sq_iSup_enorm_heatMultiplierKernel_mul_weight_le
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace.SeparableSpace Y] {μ : Measure Y}
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P κ ε : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hκ : 0 ≤ κ) (hε : 0 < ε) :
    ∃ C_L > 0, ∀ {R : ℝ}, 0 < R → ∀ (m : BoundedBorelFunction ℝ),
      (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) → ∀ y : Y,
        ∫⁻ x, (⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R m t.1 x y‖ₑ) ^ 2 *
            ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ) ∂μ ≤
          ENNReal.ofReal (C_L * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
            (besselPotentialNorm q (κ / 2 + ε) (fun u : ℝ ↦ m (R * u))) ^ 2 := by
  obtain ⟨C_L, hCL, hbound⟩ := exists_lintegral_sq_iSup_enorm_weighted_mul_weight_le
    hD hUG hK hCK hP (w := fun _ ↦ 1) contDiff_const hκ hε
  refine ⟨C_L, hCL, fun {R} hR m hm y ↦ ?_⟩
  have hsym : weightedMultiplierSymbol R (fun _ ↦ 1) continuous_const m =
      multiplierDampSymbol R 1 m := by
    ext lam; simp [weightedMultiplierSymbol_apply, multiplierDampSymbol_apply]
  simpa only [heatMultiplierKernel_eq_scaledHeatKernel, ← hsym] using hbound hR m hm y

/-- Weighted `L²` maximal kernel estimate for `M_t(x, y)` (Bochner `integral` form). -/
theorem exists_integral_sq_iSup_heatMultiplierKernel_mul_weight_le
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace.SeparableSpace Y] {μ : Measure Y}
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P κ ε : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hκ : 0 ≤ κ) (hε : 0 < ε) :
    ∃ C_L > 0, ∀ {R : ℝ}, 0 < R → ∀ (m : BoundedBorelFunction ℝ),
      (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) →
      besselPotentialNorm q (κ / 2 + ε) (fun u : ℝ ↦ m (R * u)) < ⊤ → ∀ y : Y,
        ∫ x, (⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R m t.1 x y‖ₑ).toReal ^ 2 *
            (1 + Real.sqrt R * dist x y) ^ κ ∂μ ≤
          C_L * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹ *
            (besselPotentialNorm q (κ / 2 + ε) (fun u : ℝ ↦ m (R * u))).toReal ^ 2 := by
  obtain ⟨C_L, hCL, hlint⟩ := exists_lintegral_sq_iSup_enorm_heatMultiplierKernel_mul_weight_le
    hD hUG hK hCK hP hκ hε
  refine ⟨C_L, hCL, fun {R} hR m hm hfin y ↦ ?_⟩
  have hbd := hlint hR m hm y
  have hRHS_ne : ENNReal.ofReal (C_L * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
      (besselPotentialNorm q (κ / 2 + ε) (fun u : ℝ ↦ m (R * u))) ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hfin.ne)
  have hmeas_sup : Measurable fun x : Y ↦
      ⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R m t.1 x y‖ₑ :=
    measurable_iSup_enorm_scaledHeatKernel_left hD hUG hK hR (multiplierDampSymbol R 1 m) y
  have hfg_le : ∫⁻ x, ENNReal.ofReal
        ((⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R m t.1 x y‖ₑ).toReal ^ 2 *
          (1 + Real.sqrt R * dist x y) ^ κ) ∂μ ≤
      ∫⁻ x, (⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R m t.1 x y‖ₑ) ^ 2 *
        ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ) ∂μ :=
    lintegral_mono fun x ↦ by
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      exact mul_le_mul_left (pow_le_pow_left' ENNReal.ofReal_toReal_le 2) _
  have hint : Integrable (fun x : Y ↦
      (⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R m t.1 x y‖ₑ).toReal ^ 2 *
        (1 + Real.sqrt R * dist x y) ^ κ) μ := by
    refine ⟨((hmeas_sup.ennreal_toReal.pow_const 2).mul (by fun_prop)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∀ x : Y,
        ‖(⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R m t.1 x y‖ₑ).toReal ^ 2 *
          (1 + Real.sqrt R * dist x y) ^ κ‖ₑ =
        ENNReal.ofReal ((⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R m t.1 x y‖ₑ).toReal ^ 2 *
          (1 + Real.sqrt R * dist x y) ^ κ) := fun x ↦ by
      rw [Real.eNorm_eq_ofReal (by positivity)]
    simp_rw [hnorm]
    exact (hfg_le.trans hbd).trans_lt hRHS_ne.lt_top
  have hnn : 0 ≤ᵐ[μ] fun x : Y ↦
      (⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R m t.1 x y‖ₑ).toReal ^ 2 *
        (1 + Real.sqrt R * dist x y) ^ κ :=
    .of_forall fun x ↦ by positivity
  have hle := ENNReal.toReal_mono hRHS_ne (hfg_le.trans hbd)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ by positivity),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow] at hle
  exact hle

/-- Weighted `L²` maximal kernel estimate for the auxiliary damped kernel `M̃_{t, R}(x, y)`. -/
theorem exists_lintegral_sq_iSup_enorm_tildeMultiplierKernel_mul_weight_le
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace.SeparableSpace Y] {μ : Measure Y}
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P κ ε : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hκ : 0 ≤ κ) (hε : 0 < ε) :
    ∃ C_L > 0, ∀ {R : ℝ}, 0 < R → ∀ (m : BoundedBorelFunction ℝ),
      (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) → ∀ y : Y,
        ∫⁻ x, (⨆ t : Ioi (0 : ℝ), ‖tildeMultiplierKernel E P R m t.1 x y‖ₑ) ^ 2 *
            ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ) ∂μ ≤
          ENNReal.ofReal (C_L * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
            (besselPotentialNorm q (κ / 2 + ε) (fun u : ℝ ↦ m (R * u))) ^ 2 := by
  obtain ⟨C_L, hCL, hbound⟩ := exists_lintegral_sq_iSup_enorm_weighted_mul_weight_le
    hD hUG hK hCK hP (w := Real.exp) Real.contDiff_exp hκ hε
  refine ⟨C_L, hCL, fun {R} hR m hm y ↦ ?_⟩
  have hsym : weightedMultiplierSymbol R Real.exp Real.continuous_exp m =
      multiplierDampSymbol R 2 m := by
    ext lam
    simp only [weightedMultiplierSymbol_apply, multiplierDampSymbol_apply]
    split_ifs
    · rw [← Real.exp_add]; congr 3; ring
    · rfl
  simpa only [tildeMultiplierKernel_eq_scaledHeatKernel, ← hsym] using hbound hR m hm y

end MeasureTheory

end
