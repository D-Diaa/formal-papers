/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.Trace.HalfSpace
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Mollifier Kernel and `C¹` Regularity for Half-Space Lifting

This file defines the compactly supported bump kernel `liftKernel`, its radial dilation derivative
`liftRadialKernel`, the vertical smooth cutoff `liftCutoffBump`, and the half-space mollifier
extension `halfSpaceExt` and cut-off extension `halfSpaceLiftFun`. It proves the two zero-integral
cancellation identities, `C¹` regularity on `TauCeti.normalHalfSpace 0`, and pointwise value and
gradient bounds.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Metric Module Set Filter Topology
open scoped ContDiff ENNReal Gradient

section HalfSpaceKernelDefs

/-- Standard radially symmetric bump function on `E` supported in `ball 0 1`. -/
def liftBump (E : Type*) [NormedAddCommGroup E] :
    ContDiffBump (0 : E) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Normalized smooth probability kernel `ρ` supported in `closedBall 0 1`. -/
def liftKernel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : E → ℝ :=
  (liftBump E).normed (volume : Measure E)

/-- Radial dilation derivative kernel `ψ(y) = -(n * ρ(y) + Dρ(y)(y))`. -/
def liftRadialKernel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (y : E) : ℝ :=
  -((finrank ℝ E : ℝ) * liftKernel E y + fderiv ℝ (liftKernel E) y y)

/-- Vertical smooth cutoff on `ℝ`, equal to `1` on `[-1/2, 1/2]` and `0` outside `(-1, 1)`. -/
@[expose] def liftCutoffBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The scaled kernel `K_t(z) = t⁻ⁿ ρ(t⁻¹ z)`. -/
@[expose] def scaledKernel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (t : ℝ) (z : E) : ℝ :=
  (t ^ finrank ℝ E)⁻¹ * liftKernel E (t⁻¹ • z)

end HalfSpaceKernelDefs

section HalfSpaceKernelSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The half-space mollifier extension `P h (t, x) = ∫ ρ(y) h(x - t y) dy`. -/
@[expose] def halfSpaceExt (h : E → ℝ) (w : WithLp 2 (ℝ × E)) : ℝ :=
  ∫ y : E, liftKernel E y * h (w.snd - w.fst • y) ∂volume

/-- The cut-off half-space extension `u_h(t, x) = χ(t) P h (t, x)`. -/
@[expose] def halfSpaceLiftFun (h : E → ℝ) (w : WithLp 2 (ℝ × E)) : ℝ :=
  liftCutoffBump w.fst * halfSpaceExt h w

/-- Inner radius of `liftCutoffBump` is `1 / 2`. -/
@[simp] theorem liftCutoffBump_rIn : liftCutoffBump.rIn = 1 / 2 := rfl

/-- Outer radius of `liftCutoffBump` is `1`. -/
@[simp] theorem liftCutoffBump_rOut : liftCutoffBump.rOut = 1 := rfl

/-- `liftCutoffBump` equals `1` on `[-1/2, 1/2]`. -/
theorem liftCutoffBump_eq_one_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    liftCutoffBump t = 1 :=
  liftCutoffBump.one_of_mem_closedBall (by simpa using ht)

/-- Pointwise evaluation of `scaledKernel`. -/
theorem scaledKernel_apply (t : ℝ) (z : E) :
    scaledKernel E t z = (t ^ finrank ℝ E)⁻¹ * liftKernel E (t⁻¹ • z) := rfl

/-- Pointwise evaluation of `halfSpaceExt`. -/
theorem halfSpaceExt_apply (h : E → ℝ) (w : WithLp 2 (ℝ × E)) :
    halfSpaceExt h w = ∫ y : E, liftKernel E y * h (w.snd - w.fst • y) ∂volume := rfl

/-- Pointwise evaluation of `halfSpaceLiftFun`. -/
theorem halfSpaceLiftFun_apply (h : E → ℝ) (w : WithLp 2 (ℝ × E)) :
    halfSpaceLiftFun h w = liftCutoffBump w.fst * halfSpaceExt h w := rfl

/-- `halfSpaceExt` of the zero function vanishes identically. -/
@[simp] theorem halfSpaceExt_zero (w : WithLp 2 (ℝ × E)) :
    halfSpaceExt (0 : E → ℝ) w = 0 := by
  simp [halfSpaceExt_apply]

/-- `halfSpaceLiftFun` of the zero function vanishes identically. -/
@[simp] theorem halfSpaceLiftFun_zero (w : WithLp 2 (ℝ × E)) :
    halfSpaceLiftFun (0 : E → ℝ) w = 0 := by
  simp [halfSpaceLiftFun_apply]

/-- Smoothness of `liftKernel`. -/
theorem liftKernel_contDiff : ContDiff ℝ ∞ (liftKernel E) :=
  (liftBump E).contDiff_normed

/-- Nonnegativity of `liftKernel`. -/
theorem liftKernel_nonneg (y : E) : 0 ≤ liftKernel E y :=
  (liftBump E).nonneg_normed y

/-- Total integral of `liftKernel` equals `1`. -/
theorem liftKernel_integral : ∫ y : E, liftKernel E y ∂volume = 1 :=
  (liftBump E).integral_normed

/-- Topological support of `liftKernel` is `closedBall 0 1`. -/
theorem liftKernel_tsupport : tsupport (liftKernel E) = closedBall (0 : E) 1 := by
  simpa [liftKernel, liftBump] using
    (liftBump E).tsupport_normed_eq (μ := (volume : Measure E))

/-- `liftKernel` vanishes outside `closedBall 0 1`. -/
theorem liftKernel_eq_zero_of_one_lt {y : E} (hy : 1 < ‖y‖) : liftKernel E y = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  rw [liftKernel_tsupport, mem_closedBall_zero_iff]
  linarith

/-- The Fréchet derivative of `liftKernel` vanishes outside `closedBall 0 1`. -/
theorem fderiv_liftKernel_eq_zero_of_one_lt {y : E} (hy : 1 < ‖y‖) :
    fderiv ℝ (liftKernel E) y = 0 := by
  have hev : liftKernel E =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    have hopen : IsOpen {z : E | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact liftKernel_eq_zero_of_one_lt hz
  rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)

/-- `liftRadialKernel` vanishes outside `closedBall 0 1`. -/
theorem liftRadialKernel_eq_zero_of_one_lt {y : E} (hy : 1 < ‖y‖) :
    liftRadialKernel E y = 0 := by
  simp [liftRadialKernel, liftKernel_eq_zero_of_one_lt hy,
    fderiv_liftKernel_eq_zero_of_one_lt hy]

/-- Continuity of `liftRadialKernel`. -/
theorem liftRadialKernel_continuous : Continuous (liftRadialKernel E) := by
  unfold liftRadialKernel
  have hd : Continuous (fderiv ℝ (liftKernel E)) :=
    (liftKernel_contDiff (E := E)).continuous_fderiv (by simp)
  have hev : Continuous (fun y : E ↦ fderiv ℝ (liftKernel E) y y) :=
    isBoundedBilinearMap_apply.continuous.comp (hd.prodMk continuous_id)
  exact ((continuous_const.mul (liftKernel_contDiff (E := E)).continuous).add hev).neg

/-- Uniform bounds on `liftKernel`, `fderiv ℝ (liftKernel E)`, and `liftRadialKernel`. -/
theorem liftKernel_exists_bounds :
    ∃ (M_ρ M_dρ M_ψ : ℝ), 0 ≤ M_ρ ∧ 0 ≤ M_dρ ∧ 0 ≤ M_ψ ∧
      (∀ y : E, |liftKernel E y| ≤ M_ρ) ∧
      (∀ y : E, ‖fderiv ℝ (liftKernel E) y‖ ≤ M_dρ) ∧
      (∀ y : E, |liftRadialKernel E y| ≤ M_ψ) := by
  obtain ⟨M_ρ, hM_ρ⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (liftKernel_contDiff (E := E)).continuous.continuousOn
  obtain ⟨M_dρ, hM_dρ⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    ((liftKernel_contDiff (E := E)).continuous_fderiv (by simp)).continuousOn
  set A := max M_ρ 0
  set B := max M_dρ 0
  set C := (finrank ℝ E : ℝ) * A + B
  have hA : 0 ≤ A := le_max_right _ _
  have hB : 0 ≤ B := le_max_right _ _
  have hC : 0 ≤ C := by positivity
  have h1 : ∀ y : E, |liftKernel E y| ≤ A := fun y ↦ by
    by_cases hy : ‖y‖ ≤ 1
    · exact ((Real.norm_eq_abs _).symm.trans_le (hM_ρ y (mem_closedBall_zero_iff.mpr hy))).trans
        (le_max_left _ _)
    · rw [liftKernel_eq_zero_of_one_lt (lt_of_not_ge hy), abs_zero]; exact hA
  have h2 : ∀ y : E, ‖fderiv ℝ (liftKernel E) y‖ ≤ B := fun y ↦ by
    by_cases hy : ‖y‖ ≤ 1
    · exact (hM_dρ y (mem_closedBall_zero_iff.mpr hy)).trans (le_max_left _ _)
    · rw [fderiv_liftKernel_eq_zero_of_one_lt (lt_of_not_ge hy), norm_zero]; exact hB
  have h3 : ∀ y : E, |liftRadialKernel E y| ≤ C := fun y ↦ by
    by_cases hy : ‖y‖ ≤ 1
    · unfold liftRadialKernel
      rw [abs_neg]
      calc
        |(finrank ℝ E : ℝ) * liftKernel E y + fderiv ℝ (liftKernel E) y y|
            ≤ |(finrank ℝ E : ℝ) * liftKernel E y| + |fderiv ℝ (liftKernel E) y y| :=
            abs_add_le _ _
        _ ≤ (finrank ℝ E : ℝ) * A + B * 1 := by
            gcongr
            · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul_of_nonneg_left (h1 y) (Nat.cast_nonneg _)
            · rw [← Real.norm_eq_abs]
              exact ((fderiv ℝ (liftKernel E) y).le_opNorm y).trans
                (mul_le_mul (h2 y) hy (norm_nonneg y) hB)
        _ = C := by ring
    · rw [liftRadialKernel_eq_zero_of_one_lt (lt_of_not_ge hy), abs_zero]; exact hC
  exact ⟨A, B, C, hA, hB, hC, h1, h2, h3⟩

/-- Uniform bound on `deriv liftCutoffBump`. -/
theorem liftCutoff_exists_deriv_bound :
    ∃ M_χ' : ℝ, 0 ≤ M_χ' ∧ ∀ t : ℝ, |deriv (liftCutoffBump : ℝ → ℝ) t| ≤ M_χ' := by
  have hc : Continuous (deriv (liftCutoffBump : ℝ → ℝ)) :=
    (liftCutoffBump.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : |t| ≤ 1
  · have hmem : t ∈ closedBall (0 : ℝ) 1 := by simpa [Real.dist_eq] using ht
    exact ((Real.norm_eq_abs _).symm.trans_le (hM t hmem)).trans (le_max_left _ _)
  · have hev : (liftCutoffBump : ℝ → ℝ) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {s : ℝ | 1 < |s|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds (lt_of_not_ge ht)] with s hs
      exact liftCutoffBump.zero_of_le_dist (by simpa [Real.dist_eq, liftCutoffBump] using hs.le)
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _

/-- `liftCutoffBump` vanishes for `1 ≤ |t|`. -/
theorem liftCutoff_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) :
    liftCutoffBump t = 0 :=
  liftCutoffBump.zero_of_le_dist (by simpa [Real.dist_eq, liftCutoffBump] using ht)

/-- The unit-scale lift kernel is integrable on `E`. -/
theorem liftKernel_integrable :
    Integrable (liftKernel E) (volume : Measure E) :=
  (liftBump E).integrable_normed

/-- The scaled kernel `K_ε` is integrable on `E` for every `ε > 0`. -/
theorem integrable_scaledKernel {ε : ℝ} (hε : 0 < ε) :
    Integrable (scaledKernel E ε) (volume : Measure E) := by
  unfold scaledKernel
  exact ((liftBump E).integrable_normed.comp_smul (inv_ne_zero hε.ne')).const_mul _

/-- Quasi-measure-preservation of nonzero scalar dilation `y ↦ t • y` on `E`. -/
theorem quasiMeasurePreserving_smul_volume {t : ℝ} (ht : t ≠ 0) :
    QuasiMeasurePreserving (fun y : E ↦ t • y)
      (volume : Measure E) (volume : Measure E) := by
  refine ⟨(continuous_const.smul continuous_id).measurable.aemeasurable, ?_⟩
  rw [Measure.map_addHaar_smul _ ht]
  exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _

/-- Local integrability of `y ↦ h (x - t • y)` on `closedBall 0 1` for `h ∈ L²(E)` and `t ≠ 0`. -/
theorem integrableOn_sub_smul_closedBall {h : E → ℝ} (hh : MemLp h 2 (volume : Measure E))
    (x : E) {t : ℝ} (ht : t ≠ 0) :
    IntegrableOn (fun y : E ↦ h (x - t • y)) (closedBall (0 : E) 1) (volume : Measure E) := by
  have _ : IsFiniteMeasure ((volume : Measure E).restrict (closedBall (0 : E) 1)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have h1 : AEStronglyMeasurable (fun z : E ↦ h (x - z)) (volume : Measure E) :=
    hh.aestronglyMeasurable.comp_measurePreserving
      ((volume : Measure E).measurePreserving_sub_left x)
  have hsq : Integrable (fun y : E ↦ h (x - t • y) ^ 2) (volume : Measure E) :=
    (hh.integrable_sq.comp_sub_left x).comp_smul ht
  exact (memLp_two_iff_integrable_sq
    (h1.comp_quasiMeasurePreserving (quasiMeasurePreserving_smul_volume ht)).restrict |>.mpr
    hsq.integrableOn).integrable one_le_two

/-- Elementary Cauchy--Schwarz inequality `(∫_s f)^2 ≤ μ(s) ∫_s f^2` on a finite-measure set. -/
theorem sq_setIntegral_le_mul_setIntegral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : μ s ≠ ⊤) {f : α → ℝ}
    (hf1 : IntegrableOn f s μ) (hf2 : IntegrableOn (fun y ↦ f y ^ 2) s μ) :
    (∫ y in s, f y ∂μ) ^ 2 ≤ (μ s).toReal * ∫ y in s, f y ^ 2 ∂μ := by
  set A := (μ s).toReal
  set B := ∫ y in s, f y ∂μ
  set C := ∫ y in s, f y ^ 2 ∂μ
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hquad (t : ℝ) : 0 ≤ A * t ^ 2 - 2 * t * B + C := by
    have hnonneg : 0 ≤ ∫ y in s, (t - f y) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : IntegrableOn (fun _ : α ↦ t ^ 2) s μ := integrableOn_const hs
    have h2 : IntegrableOn (fun y : α ↦ (2 * t) * f y) s μ := hf1.const_mul (2 * t)
    have h12 : IntegrableOn (fun y : α ↦ t ^ 2 - (2 * t) * f y) s μ := h1.sub h2
    have h3 : (fun y : α ↦ (t - f y) ^ 2) = fun y ↦ (t ^ 2 - (2 * t) * f y) + f y ^ 2 := by
      ext y; ring
    rw [h3, integral_add h12 hf2, integral_sub h1 h2, integral_const,
      integral_const_mul] at hnonneg
    simpa only [Measure.restrict_apply_univ, smul_eq_mul, Measure.real_def, A, B, C,
      mul_comm (μ s).toReal] using hnonneg
  rcases hA.eq_or_lt with hA0 | hApos
  · have hμ0 : μ s = 0 := (ENNReal.toReal_eq_zero_iff (μ s)).mp hA0.symm |>.resolve_right hs
    have hB0 : B = 0 := by simp [B, hμ0]
    simp [hA0.symm, hB0]
  · have hq := hquad (B / A)
    have hsimp : A * (B / A) ^ 2 - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [hsimp] at hq
    have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hq) hApos.le
    rwa [mul_div_cancel₀ _ hApos.ne'] at hmul

/-! ### Zero-Integral Cancellation Identities -/

private theorem integral_fderiv_liftKernel_eq_zero (v : E) :
    ∫ y : E, fderiv ℝ (liftKernel E) y v ∂volume = 0 := by
  obtain ⟨_, M_dρ, _, _, hM_dρ, _, _, hdρ, _⟩ := liftKernel_exists_bounds (E := E)
  let F : ℝ → E → ℝ := fun s y ↦ liftKernel E (y + s • v)
  let F' : ℝ → E → ℝ := fun s y ↦ fderiv ℝ (liftKernel E) (y + s • v) v
  let bound : E → ℝ := (closedBall (0 : E) (1 + ‖v‖)).indicator (fun _ ↦ M_dρ * ‖v‖)
  have hconst (s : ℝ) : ∫ y : E, F s y ∂volume = 1 := by
    change ∫ y : E, liftKernel E (y + s • v) ∂volume = 1
    rw [integral_add_right_eq_self, liftKernel_integral]
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) (volume : Measure E) :=
    Eventually.of_forall fun s ↦
      ((liftKernel_contDiff (E := E)).continuous.comp
        (continuous_id.add continuous_const)).aestronglyMeasurable
  have hF_int : Integrable (F 0) (volume : Measure E) := by
    simpa [F, liftKernel] using (liftBump E).integrable_normed (μ := (volume : Measure E))
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume : Measure E) := by
    have hc : Continuous (F' 0) := by
      simp only [F', zero_smul, add_zero]
      exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        ((liftKernel_contDiff (E := E)).continuous_fderiv (by simp))
    exact hc.aestronglyMeasurable
  have hbound_int : Integrable bound (volume : Measure E) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (measure_closedBall_lt_top.ne))
  have hbound : ∀ᵐ y ∂(volume : Measure E), ∀ s ∈ ball (0 : ℝ) 1, ‖F' s y‖ ≤ bound y := by
    refine ae_of_all _ fun y s hs ↦ ?_
    have hs1 : |s| < 1 := by simpa [Real.dist_eq] using hs
    by_cases hy : ‖y + s • v‖ ≤ 1
    · have hyn : y ∈ closedBall (0 : E) (1 + ‖v‖) := by
        rw [mem_closedBall_zero_iff]
        calc
          ‖y‖ = ‖(y + s • v) - s • v‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖y + s • v‖ + ‖s • v‖ := norm_sub_le _ _
          _ = ‖y + s • v‖ + |s| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ 1 + 1 * ‖v‖ := by gcongr
          _ = 1 + ‖v‖ := by ring
      dsimp only [bound]
      rw [indicator_of_mem hyn]
      exact ((fderiv ℝ (liftKernel E) (y + s • v)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hdρ _) (norm_nonneg v))
    · have h0 : fderiv ℝ (liftKernel E) (y + s • v) = 0 :=
        fderiv_liftKernel_eq_zero_of_one_lt (lt_of_not_ge hy)
      simp only [F', h0, zero_apply, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ mul_nonneg hM_dρ (norm_nonneg v)) y
  have hdiff : ∀ᵐ y ∂(volume : Measure E), ∀ s ∈ ball (0 : ℝ) 1, HasDerivAt (F · y) (F' s y) s := by
    refine ae_of_all _ fun y s _ ↦ ?_
    have hρd : HasFDerivAt (liftKernel E) (fderiv ℝ (liftKernel E) (y + s • v)) (y + s • v) :=
      ((liftKernel_contDiff (E := E)).differentiable (by simp) _).hasFDerivAt
    have hlin : HasDerivAt (fun r : ℝ ↦ y + r • v) v s := by
      simpa using (hasDerivAt_id s).smul_const v |>.const_add y
    exact hρd.comp_hasDerivAt s hlin
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds 0 zero_lt_one)
    hF_meas hF_int hF'_meas hbound hbound_int hdiff).2
  have hfun : (fun s ↦ ∫ y : E, F s y ∂volume) = fun _ ↦ (1 : ℝ) := funext hconst
  rw [hfun] at hderiv
  have h0 := hderiv.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  simpa [F'] using h0

private theorem integral_liftRadialKernel_eq_zero :
    ∫ y : E, liftRadialKernel E y ∂volume = 0 := by
  set n := finrank ℝ E
  obtain ⟨M_ρ, M_dρ, _, hM_ρ, hM_dρ, _, hρ, hdρ, _⟩ := liftKernel_exists_bounds (E := E)
  let F : ℝ → E → ℝ := fun t z ↦ (t ^ n)⁻¹ * liftKernel E (t⁻¹ • z)
  let F' : ℝ → E → ℝ := fun t z ↦
    -((n : ℝ) * t ^ (n - 1) / (t ^ n) ^ 2) * liftKernel E (t⁻¹ • z) +
      (t ^ n)⁻¹ * fderiv ℝ (liftKernel E) (t⁻¹ • z) (-(t ^ 2)⁻¹ • z)
  let s : Set ℝ := Ioo (1 / 2) 2
  have hs : s ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hconst : ∀ t ∈ s, ∫ z : E, F t z ∂volume = 1 := fun t ht ↦ by
    have htpos : 0 < t := lt_trans (by norm_num) ht.1
    change ∫ z : E, (t ^ n)⁻¹ * liftKernel E (t⁻¹ • z) ∂volume = 1
    rw [integral_const_mul, Measure.integral_comp_smul, liftKernel_integral, smul_eq_mul, mul_one,
      inv_pow, inv_inv, abs_of_pos (pow_pos htpos n), inv_mul_cancel₀ (pow_pos htpos n).ne']
  have hF_meas : ∀ᶠ t in 𝓝 (1 : ℝ), AEStronglyMeasurable (F t) (volume : Measure E) :=
    Eventually.of_forall fun t ↦
      (continuous_const.mul ((liftKernel_contDiff (E := E)).continuous.comp
        (continuous_const.smul continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (F 1) (volume : Measure E) := by
    simpa [F, liftKernel] using (liftBump E).integrable_normed (μ := (volume : Measure E))
  have hF'_eq1 : F' 1 = liftRadialKernel E := by
    ext z
    simp [F', liftRadialKernel, n, neg_smul, map_neg]
    ring
  have hF'_meas : AEStronglyMeasurable (F' 1) (volume : Measure E) := by
    rw [hF'_eq1]; exact (liftRadialKernel_continuous (E := E)).aestronglyMeasurable
  set C_b : ℝ := (n : ℝ) * 2 ^ (n + 1) * M_ρ + 2 ^ (n + 2) * M_dρ * 2
  let bound : E → ℝ := (closedBall (0 : E) 2).indicator (fun _ ↦ C_b)
  have hbound_int : Integrable bound (volume : Measure E) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (measure_closedBall_lt_top.ne))
  have hbound : ∀ᵐ z ∂(volume : Measure E), ∀ t ∈ s, ‖F' t z‖ ≤ bound z := by
    refine ae_of_all _ fun z t ht ↦ ?_
    have ht1 : (1 / 2 : ℝ) < t := ht.1
    have ht2 : t < 2 := ht.2
    have htpos : 0 < t := lt_trans (by norm_num) ht1
    have hinv_le : t⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ htpos (by norm_num)]; linarith
    by_cases hz : ‖t⁻¹ • z‖ ≤ 1
    · have hz2 : z ∈ closedBall (0 : E) 2 := by
        rw [mem_closedBall_zero_iff]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos)] at hz
        have hle : ‖z‖ ≤ t := by
          have := mul_le_mul_of_nonneg_left hz htpos.le
          rwa [mul_inv_cancel_left₀ htpos.ne', mul_one] at this
        linarith
      dsimp only [bound]
      rw [indicator_of_mem hz2, Real.norm_eq_abs]
      have hterm1 : |-((n : ℝ) * t ^ (n - 1) / (t ^ n) ^ 2) * liftKernel E (t⁻¹ • z)| ≤
          (n : ℝ) * 2 ^ (n + 1) * M_ρ := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        have hfrac : (n : ℝ) * t ^ (n - 1) / (t ^ n) ^ 2 ≤ (n : ℝ) * 2 ^ (n + 1) := by
          cases n with
          | zero => simp
          | succ m =>
            have heq : ((m + 1 : ℕ) : ℝ) * t ^ (m + 1 - 1) / (t ^ (m + 1)) ^ 2 =
                ((m + 1 : ℕ) : ℝ) * (t⁻¹) ^ (m + 2) := by
              rw [Nat.add_sub_cancel, inv_pow, div_eq_mul_inv, mul_assoc]
              congr 1; field_simp [htpos.ne']; ring
            rw [heq]; gcongr
        exact mul_le_mul hfrac (hρ _) (abs_nonneg _) (by positivity)
      have hterm2 : |(t ^ n)⁻¹ * fderiv ℝ (liftKernel E) (t⁻¹ • z) (-(t ^ 2)⁻¹ • z)| ≤
          2 ^ (n + 2) * M_dρ * 2 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos htpos n)), ← Real.norm_eq_abs]
        have h1 : (t ^ n)⁻¹ ≤ 2 ^ n := by
          rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr htpos.le) hinv_le n
        have h2 : ‖fderiv ℝ (liftKernel E) (t⁻¹ • z) (-(t ^ 2)⁻¹ • z)‖ ≤
            M_dρ * ((t ^ 2)⁻¹ * 2) := by
          refine ((fderiv ℝ (liftKernel E) (t⁻¹ • z)).le_opNorm _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos htpos))]
          exact mul_le_mul (hdρ _)
            (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz2) (by positivity))
            (by positivity) hM_dρ
        have h3 : (t ^ 2)⁻¹ ≤ 2 ^ 2 := by
          rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr htpos.le) hinv_le 2
        have h2' : ‖fderiv ℝ (liftKernel E) (t⁻¹ • z) (-(t ^ 2)⁻¹ • z)‖ ≤ M_dρ * (2 ^ 2 * 2) :=
          h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by positivity)) hM_dρ)
        calc
          (t ^ n)⁻¹ * ‖fderiv ℝ (liftKernel E) (t⁻¹ • z) (-(t ^ 2)⁻¹ • z)‖
              ≤ 2 ^ n * (M_dρ * (2 ^ 2 * 2)) :=
              mul_le_mul h1 h2' (norm_nonneg _) (by positivity)
          _ = 2 ^ (n + 2) * M_dρ * 2 := by ring
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    · have hlt : 1 < ‖t⁻¹ • z‖ := lt_of_not_ge hz
      simp only [F', liftKernel_eq_zero_of_one_lt hlt, fderiv_liftKernel_eq_zero_of_one_lt hlt,
        zero_apply, mul_zero, add_zero, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ by positivity) z
  have hdiff : ∀ᵐ z ∂(volume : Measure E), ∀ t ∈ s, HasDerivAt (F · z) (F' t z) t := by
    refine ae_of_all _ fun z t ht ↦ ?_
    have htne : t ≠ 0 := (lt_trans (by norm_num) ht.1).ne'
    have hpow : HasDerivAt (fun r : ℝ ↦ (r ^ n)⁻¹)
        (-((n : ℝ) * t ^ (n - 1) / (t ^ n) ^ 2)) t := by
      simpa only [neg_div] using (hasDerivAt_pow n t).fun_inv (pow_ne_zero n htne)
    have harg : HasDerivAt (fun r : ℝ ↦ r⁻¹ • z) (-(t ^ 2)⁻¹ • z) t := by
      simpa only [neg_div, one_div] using (hasDerivAt_inv htne).smul_const z
    have hcomp : HasDerivAt (fun r : ℝ ↦ liftKernel E (r⁻¹ • z))
        (fderiv ℝ (liftKernel E) (t⁻¹ • z) (-(t ^ 2)⁻¹ • z)) t :=
      (((liftKernel_contDiff (E := E)).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
        harg
    simpa [F', mul_comm] using hpow.fun_mul hcomp
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    hF_meas hF_int hF'_meas hbound hbound_int hdiff).2
  have hconst_ev : (fun t ↦ ∫ z : E, F t z ∂volume) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem hs hconst
  have h0 := (hderiv.congr_of_eventuallyEq hconst_ev.symm).unique (hasDerivAt_const (1 : ℝ) (1 : ℝ))
  simpa [hF'_eq1] using h0

end HalfSpaceKernelSection

/-! ### `C¹` Regularity and Pointwise Bounds -/

private def scaledKernelFDeriv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (w : WithLp 2 (ℝ × E)) (z : E) : WithLp 2 (ℝ × E) →L[ℝ] ℝ :=
  let u := w.fst⁻¹ • (w.snd - z)
  (w.fst ^ (finrank ℝ E + 1))⁻¹ •
    (liftRadialKernel E u • WithLp.fstL 2 ℝ ℝ E +
      (fderiv ℝ (liftKernel E) u).comp (WithLp.sndL 2 ℝ ℝ E))

section HalfSpaceKernelC1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem scaledKernelFDeriv_apply (w : WithLp 2 (ℝ × E)) (z : E) (v : WithLp 2 (ℝ × E)) :
    scaledKernelFDeriv E w z v =
      (w.fst ^ (finrank ℝ E + 1))⁻¹ *
        (v.fst * liftRadialKernel E (w.fst⁻¹ • (w.snd - z)) +
          fderiv ℝ (liftKernel E) (w.fst⁻¹ • (w.snd - z)) v.snd) := by
  simp only [scaledKernelFDeriv, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, WithLp.fstL_apply, WithLp.sndL_apply, smul_eq_mul]
  ring

private theorem hasFDerivAt_scaledKernel (z : E) {w : WithLp 2 (ℝ × E)} (ht : w.fst ≠ 0) :
    HasFDerivAt (fun w' : WithLp 2 (ℝ × E) ↦ scaledKernel E w'.fst (w'.snd - z))
      (scaledKernelFDeriv E w z) w := by
  set n := finrank ℝ E
  set t := w.fst
  set u := t⁻¹ • (w.snd - z)
  have hfst : HasFDerivAt (fun w' : WithLp 2 (ℝ × E) ↦ w'.fst) (WithLp.fstL 2 ℝ ℝ E) w :=
    (WithLp.fstL 2 ℝ ℝ E).hasFDerivAt
  have hsnd : HasFDerivAt (fun w' : WithLp 2 (ℝ × E) ↦ w'.snd - z) (WithLp.sndL 2 ℝ ℝ E) w :=
    (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt.sub_const z
  have hpow : HasFDerivAt (fun w' : WithLp 2 (ℝ × E) ↦ (w'.fst ^ n)⁻¹)
      ((-((n : ℝ) * t ^ (n - 1) / (t ^ n) ^ 2)) • WithLp.fstL 2 ℝ ℝ E) w := by
    have h1 : HasDerivAt (fun r : ℝ ↦ (r ^ n)⁻¹) (-((n : ℝ) * t ^ (n - 1) / (t ^ n) ^ 2)) t := by
      simpa only [neg_div] using (hasDerivAt_pow n t).fun_inv (pow_ne_zero n ht)
    exact h1.comp_hasFDerivAt (f := fun w' : WithLp 2 (ℝ × E) ↦ w'.fst) w hfst
  have hinv : HasFDerivAt (fun w' : WithLp 2 (ℝ × E) ↦ w'.fst⁻¹)
      ((-(t ^ 2)⁻¹) • WithLp.fstL 2 ℝ ℝ E) w := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r⁻¹) (-(t ^ 2)⁻¹) t := by
      simpa only [neg_div, one_div] using hasDerivAt_inv ht
    exact h1.comp_hasFDerivAt (f := fun w' : WithLp 2 (ℝ × E) ↦ w'.fst) w hfst
  have harg : HasFDerivAt (fun w' : WithLp 2 (ℝ × E) ↦ w'.fst⁻¹ • (w'.snd - z))
      ((WithLp.fstL 2 ℝ ℝ E).smulRight (-(t ^ 2)⁻¹ • (w.snd - z)) +
        t⁻¹ • WithLp.sndL 2 ℝ ℝ E) w := by
    have hm := hinv.smul hsnd
    convert hm using 1
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, WithLp.fstL_apply,
      WithLp.sndL_apply, smul_eq_mul, smul_smul, add_comm, mul_comm, t]
  have hρ : HasFDerivAt (fun w' : WithLp 2 (ℝ × E) ↦ liftKernel E (w'.fst⁻¹ • (w'.snd - z)))
      ((fderiv ℝ (liftKernel E) u).comp
        ((WithLp.fstL 2 ℝ ℝ E).smulRight (-(t ^ 2)⁻¹ • (w.snd - z)) +
          t⁻¹ • WithLp.sndL 2 ℝ ℝ E)) w :=
    (((liftKernel_contDiff (E := E)).differentiable (by simp) u).hasFDerivAt).comp w harg
  have hprod : HasFDerivAt (fun w' : WithLp 2 (ℝ × E) ↦ scaledKernel E w'.fst (w'.snd - z))
      ((w.fst ^ n)⁻¹ • ((fderiv ℝ (liftKernel E) u).comp
          ((WithLp.fstL 2 ℝ ℝ E).smulRight (-(t ^ 2)⁻¹ • (w.snd - z)) +
            t⁻¹ • WithLp.sndL 2 ℝ ℝ E)) +
        liftKernel E (w.fst⁻¹ • (w.snd - z)) •
          ((-((n : ℝ) * t ^ (n - 1) / (t ^ n) ^ 2)) • WithLp.fstL 2 ℝ ℝ E)) w :=
    hpow.fun_mul hρ
  convert hprod using 1
  ext v
  rw [scaledKernelFDeriv_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, WithLp.fstL_apply, WithLp.sndL_apply, smul_eq_mul,
    map_add, map_smul]
  have hcoeff1 : (t ^ (n + 1))⁻¹ * (-(n : ℝ)) = -((n : ℝ) * t ^ (n - 1) / (t ^ n) ^ 2) := by
    cases n with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel]; field_simp [ht]; ring
  have hfu : fderiv ℝ (liftKernel E) u (w.snd - z) = t * fderiv ℝ (liftKernel E) u u := by
    rw [show w.snd - z = t • u by simp [u, smul_smul, mul_inv_cancel₀ ht], map_smul, smul_eq_mul]
  have hsq : -(t ^ 2)⁻¹ * (t * fderiv ℝ (liftKernel E) u u) =
      -t⁻¹ * fderiv ℝ (liftKernel E) u u := by field_simp [ht]
  rw [hfu, hsq]
  unfold liftRadialKernel
  have hcoeff2 : (t ^ (n + 1))⁻¹ = (t ^ n)⁻¹ * t⁻¹ := by rw [pow_succ, mul_inv]
  rw [hcoeff2]
  have hcoeff1' : (t ^ n)⁻¹ * t⁻¹ * (-(n : ℝ)) = -((n : ℝ) * t ^ (n - 1) / (t ^ n) ^ 2) := by
    rw [← hcoeff2]; exact hcoeff1
  calc
    (t ^ n)⁻¹ * t⁻¹ * (v.fst * -((n : ℝ) * liftKernel E u + fderiv ℝ (liftKernel E) u u) +
        fderiv ℝ (liftKernel E) u v.snd)
        = (t ^ n)⁻¹ * t⁻¹ * (-(n : ℝ)) * v.fst * liftKernel E u +
          (t ^ n)⁻¹ * (v.fst * (-t⁻¹ * fderiv ℝ (liftKernel E) u u) +
            t⁻¹ * fderiv ℝ (liftKernel E) u v.snd) := by ring
    _ = -((n : ℝ) * t ^ (n - 1) / (t ^ n) ^ 2) * v.fst * liftKernel E u +
          (t ^ n)⁻¹ * (v.fst * (-t⁻¹ * fderiv ℝ (liftKernel E) u u) +
            t⁻¹ * fderiv ℝ (liftKernel E) u v.snd) := by rw [hcoeff1']
    _ = (t ^ n)⁻¹ * (v.fst * (-t⁻¹ * fderiv ℝ (liftKernel E) u u) +
          t⁻¹ * fderiv ℝ (liftKernel E) u v.snd) +
        liftKernel E u * (-((n : ℝ) * t ^ (n - 1) / (t ^ n) ^ 2) * v.fst) := by ring

private theorem halfSpaceExt_eq_kernel_integral (h : E → ℝ) {w : WithLp 2 (ℝ × E)}
    (ht : 0 < w.fst) :
    halfSpaceExt h w = ∫ z : E, scaledKernel E w.fst (w.snd - z) * h z ∂volume := by
  unfold halfSpaceExt scaledKernel
  have hsub :
      (∫ z : E, ((w.fst ^ finrank ℝ E)⁻¹ * liftKernel E (w.fst⁻¹ • (w.snd - z))) * h z ∂volume) =
      ∫ z : E, ((w.fst ^ finrank ℝ E)⁻¹ * liftKernel E (w.fst⁻¹ • z)) * h (w.snd - z) ∂volume := by
    have h1 := integral_sub_left_eq_self
      (fun z : E ↦ ((w.fst ^ finrank ℝ E)⁻¹ * liftKernel E (w.fst⁻¹ • z)) * h (w.snd - z))
      (volume : Measure E) w.snd
    simpa only [sub_sub_cancel] using h1
  rw [hsub]
  have hcomp := Measure.integral_comp_smul (volume : Measure E)
    (fun z : E ↦ liftKernel E (w.fst⁻¹ • z) * h (w.snd - z)) w.fst
  simp only [inv_smul_smul₀ ht.ne', smul_eq_mul,
    abs_of_pos (inv_pos.mpr (pow_pos ht (finrank ℝ E)))] at hcomp
  rw [hcomp, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ by ring)

private theorem norm_scaledKernelFDeriv_le {M_ψ M_dρ : ℝ}
    (hψ : ∀ y : E, |liftRadialKernel E y| ≤ M_ψ)
    (hdρ : ∀ y : E, ‖fderiv ℝ (liftKernel E) y‖ ≤ M_dρ)
    {w : WithLp 2 (ℝ × E)} (ht : 0 < w.fst) (z : E) :
    ‖scaledKernelFDeriv E w z‖ ≤ (w.fst ^ (finrank ℝ E + 1))⁻¹ * (M_ψ + M_dρ) := by
  have hM : 0 ≤ M_ψ + M_dρ := add_nonneg ((abs_nonneg _).trans (hψ 0))
    ((norm_nonneg _).trans (hdρ 0))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [scaledKernelFDeriv_apply, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr (pow_pos ht _))]
  have h1 : |v.fst * liftRadialKernel E (w.fst⁻¹ • (w.snd - z))| ≤ M_ψ * ‖v‖ := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (hψ _) (by simpa [Real.norm_eq_abs] using WithLp.norm_fst_le (x := v))
      (abs_nonneg _) ((abs_nonneg _).trans (hψ 0))
  have h2 : |fderiv ℝ (liftKernel E) (w.fst⁻¹ • (w.snd - z)) v.snd| ≤ M_dρ * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (liftKernel E) _).le_opNorm _).trans
      (mul_le_mul (hdρ _) (WithLp.norm_snd_le (x := v)) (norm_nonneg _)
        ((norm_nonneg _).trans (hdρ 0)))
  calc
    (w.fst ^ (finrank ℝ E + 1))⁻¹ *
        |v.fst * liftRadialKernel E (w.fst⁻¹ • (w.snd - z)) +
          fderiv ℝ (liftKernel E) (w.fst⁻¹ • (w.snd - z)) v.snd|
        ≤ (w.fst ^ (finrank ℝ E + 1))⁻¹ * (M_ψ * ‖v‖ + M_dρ * ‖v‖) := by
        gcongr; exact (abs_add_le _ _).trans (add_le_add h1 h2)
    _ = (w.fst ^ (finrank ℝ E + 1))⁻¹ * (M_ψ + M_dρ) * ‖v‖ := by ring

private theorem scaledKernelFDeriv_eq_zero_of_one_lt {w : WithLp 2 (ℝ × E)} {z : E}
    (hu : 1 < ‖w.fst⁻¹ • (w.snd - z)‖) :
    scaledKernelFDeriv E w z = 0 := by
  ext v
  simp [scaledKernelFDeriv_apply, liftRadialKernel_eq_zero_of_one_lt hu,
    fderiv_liftKernel_eq_zero_of_one_lt hu]

private theorem integrable_indicator_abs_of_memLp {h : E → ℝ}
    (hh : MemLp h 2 (volume : Measure E)) (x₀ : E) (R : ℝ) :
    Integrable ((closedBall x₀ R).indicator (fun z ↦ |h z|)) (volume : Measure E) := by
  have _ : IsFiniteMeasure ((volume : Measure E).restrict (closedBall x₀ R)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  exact (integrable_indicator_iff measurableSet_closedBall).mpr
    ((hh.restrict (closedBall x₀ R)).integrable one_le_two).norm

private theorem continuous_scaledKernelFDeriv_snd (w : WithLp 2 (ℝ × E)) :
    Continuous (fun z : E ↦ scaledKernelFDeriv E w z) := by
  unfold scaledKernelFDeriv
  have hu : Continuous (fun z : E ↦ w.fst⁻¹ • (w.snd - z)) :=
    continuous_const.smul (continuous_const.sub continuous_id)
  have h1 : Continuous (fun z : E ↦
      liftRadialKernel E (w.fst⁻¹ • (w.snd - z)) • WithLp.fstL 2 ℝ ℝ E) :=
    ((liftRadialKernel_continuous (E := E)).comp hu).smul continuous_const
  have h2 : Continuous (fun z : E ↦
      (fderiv ℝ (liftKernel E) (w.fst⁻¹ • (w.snd - z))).comp (WithLp.sndL 2 ℝ ℝ E)) :=
    (ContinuousLinearMap.compL ℝ (WithLp 2 (ℝ × E)) E ℝ |>.flip (WithLp.sndL 2 ℝ ℝ E))
      |>.continuous.comp
      (((liftKernel_contDiff (E := E)).continuous_fderiv (by simp)).comp hu)
  exact (h1.add h2).const_smul (w.fst ^ (finrank ℝ E + 1))⁻¹

private theorem hasFDerivAt_and_continuousAt_fderiv_halfSpaceExt {h : E → ℝ}
    (hh : MemLp h 2 (volume : Measure E)) {w₀ : WithLp 2 (ℝ × E)}
    (hw₀ : w₀ ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :
    HasFDerivAt (halfSpaceExt h)
      (∫ z : E, h z • scaledKernelFDeriv E w₀ z ∂volume) w₀ ∧
    ContinuousAt (fun w : WithLp 2 (ℝ × E) ↦
      ∫ z : E, h z • scaledKernelFDeriv E w z ∂volume) w₀ := by
  set t₀ := w₀.fst
  have ht₀ : 0 < t₀ := (mem_normalHalfSpace 0 w₀).mp hw₀
  obtain ⟨M_ρ, M_dρ, M_ψ, hM_ρ, hM_dρ, hM_ψ, hρ, hdρ, hψ⟩ := liftKernel_exists_bounds (E := E)
  let s : Set (WithLp 2 (ℝ × E)) :=
    {w | t₀ / 2 < w.fst ∧ w.fst < 2 * t₀ ∧ ‖w.snd - w₀.snd‖ < 1}
  have hcfst : Continuous (fun w : WithLp 2 (ℝ × E) ↦ w.fst) := (WithLp.fstL 2 ℝ ℝ E).continuous
  have hcsnd : Continuous (fun w : WithLp 2 (ℝ × E) ↦ w.snd) := (WithLp.sndL 2 ℝ ℝ E).continuous
  have hs_open : IsOpen s :=
    (isOpen_lt continuous_const hcfst).inter
      ((isOpen_lt hcfst continuous_const).inter
        (isOpen_lt ((hcsnd.sub continuous_const).norm) continuous_const))
  have hs_nhds : s ∈ 𝓝 w₀ := hs_open.mem_nhds ⟨by linarith, by linarith, by simp⟩
  let F : WithLp 2 (ℝ × E) → E → ℝ := fun w z ↦ scaledKernel E w.fst (w.snd - z) * h z
  let F' : WithLp 2 (ℝ × E) → E → (WithLp 2 (ℝ × E) →L[ℝ] ℝ) :=
    fun w z ↦ h z • scaledKernelFDeriv E w z
  set C_b : ℝ := ((t₀ / 2) ^ (finrank ℝ E + 1))⁻¹ * (M_ψ + M_dρ)
  let bound : E → ℝ := fun z ↦ C_b * (closedBall w₀.snd (2 * t₀ + 1)).indicator (fun z ↦ |h z|) z
  have hbound_int : Integrable bound (volume : Measure E) :=
    (integrable_indicator_abs_of_memLp hh w₀.snd (2 * t₀ + 1)).const_mul C_b
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) (volume : Measure E) :=
    Eventually.of_forall fun w ↦
      (continuous_const.mul ((liftKernel_contDiff (E := E)).continuous.comp
        (continuous_const.smul (continuous_const.sub continuous_id)))).aestronglyMeasurable.mul
        hh.aestronglyMeasurable
  have hF_int : Integrable (F w₀) (volume : Measure E) := by
    have hdom := (integrable_indicator_abs_of_memLp hh w₀.snd (2 * t₀ + 1)).const_mul
      ((t₀ ^ finrank ℝ E)⁻¹ * M_ρ)
    refine hdom.mono' (hF_meas.self_of_nhds) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [F, scaledKernel]
    by_cases hz : ‖t₀⁻¹ • (w₀.snd - z)‖ ≤ 1
    · have hzB : z ∈ closedBall w₀.snd (2 * t₀ + 1) := by
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht₀)] at hz
        have h1 : ‖w₀.snd - z‖ ≤ t₀ := by
          have := mul_le_mul_of_nonneg_left hz ht₀.le
          rwa [mul_inv_cancel_left₀ ht₀.ne', mul_one] at this
        linarith
      rw [indicator_of_mem hzB, abs_mul, abs_mul,
        abs_of_pos (inv_pos.mpr (pow_pos ht₀ _))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hρ _) (inv_nonneg.mpr (pow_pos ht₀ _).le)) (abs_nonneg _)
    · rw [show w₀.fst = t₀ from rfl, liftKernel_eq_zero_of_one_lt (lt_of_not_ge hz), mul_zero,
        zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_pos ht₀ _).le) hM_ρ)
        (indicator_nonneg (fun _ _ ↦ abs_nonneg _) z)
  have hF'_meas_all (w : WithLp 2 (ℝ × E)) : AEStronglyMeasurable (F' w) (volume : Measure E) :=
    hh.aestronglyMeasurable.smul (continuous_scaledKernelFDeriv_snd w).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂(volume : Measure E), ∀ w ∈ s, ‖F' w z‖ ≤ bound z := by
    refine ae_of_all _ fun z w hw ↦ ?_
    have hwt : 0 < w.fst := lt_trans (half_pos ht₀) hw.1
    by_cases hu : ‖w.fst⁻¹ • (w.snd - z)‖ ≤ 1
    · have hzB : z ∈ closedBall w₀.snd (2 * t₀ + 1) := by
        rw [mem_closedBall, dist_eq_norm]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwt)] at hu
        have h1 : ‖w.snd - z‖ ≤ w.fst := by
          have := mul_le_mul_of_nonneg_left hu hwt.le
          rwa [mul_inv_cancel_left₀ hwt.ne', mul_one] at this
        calc
          ‖z - w₀.snd‖ = ‖(z - w.snd) + (w.snd - w₀.snd)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖z - w.snd‖ + ‖w.snd - w₀.snd‖ := norm_add_le _ _
          _ = ‖w.snd - z‖ + ‖w.snd - w₀.snd‖ := by rw [norm_sub_rev]
          _ ≤ 2 * t₀ + 1 := by linarith [hw.2.1, hw.2.2]
      rw [show bound z = C_b * |h z| by simp [bound, indicator_of_mem hzB],
        norm_smul, Real.norm_eq_abs, mul_comm |h z|]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine (norm_scaledKernelFDeriv_le hψ hdρ hwt z).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (add_nonneg hM_ψ hM_dρ)
      exact inv_anti₀ (pow_pos (half_pos ht₀) _) (pow_le_pow_left₀ (half_pos ht₀).le hw.1.le _)
    · simp only [F', scaledKernelFDeriv_eq_zero_of_one_lt (lt_of_not_ge hu), smul_zero, norm_zero]
      exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ abs_nonneg _) z)
  have hdiff : ∀ᵐ z ∂(volume : Measure E), ∀ w ∈ s, HasFDerivAt (F · z) (F' w z) w := by
    refine ae_of_all _ fun z w hw ↦ ?_
    simpa [F, F', mul_comm] using
      (hasFDerivAt_scaledKernel z (lt_trans (half_pos ht₀) hw.1).ne').mul_const (h z)
  have hfderiv_int := hasFDerivAt_integral_of_dominated_of_fderiv_le hs_nhds hF_meas hF_int
    (hF'_meas_all w₀) hbound hbound_int hdiff
  have hev : halfSpaceExt h =ᶠ[𝓝 w₀] fun w ↦ ∫ z : E, F w z ∂volume := by
    filter_upwards [hs_nhds] with w hw
    exact halfSpaceExt_eq_kernel_integral h (lt_trans (half_pos ht₀) hw.1)
  have hcont_F' : ∀ᵐ z ∂(volume : Measure E), ContinuousAt (fun w ↦ F' w z) w₀ := by
    refine ae_of_all _ fun z ↦ ?_
    unfold F' scaledKernelFDeriv
    have hfst : ContinuousAt (fun w : WithLp 2 (ℝ × E) ↦ w.fst) w₀ := hcfst.continuousAt
    have hpow_t : ContinuousAt (fun w : WithLp 2 (ℝ × E) ↦ (w.fst ^ (finrank ℝ E + 1))⁻¹) w₀ :=
      (hfst.pow _).inv₀ (pow_ne_zero _ ht₀.ne')
    have hu : ContinuousAt (fun w : WithLp 2 (ℝ × E) ↦ w.fst⁻¹ • (w.snd - z)) w₀ :=
      (hfst.inv₀ ht₀.ne').smul (hcsnd.continuousAt.sub continuousAt_const)
    have h1 : ContinuousAt (fun w : WithLp 2 (ℝ × E) ↦
        liftRadialKernel E (w.fst⁻¹ • (w.snd - z)) • WithLp.fstL 2 ℝ ℝ E) w₀ :=
      ((liftRadialKernel_continuous (E := E)).continuousAt.comp hu).smul continuousAt_const
    have h2 : ContinuousAt (fun w : WithLp 2 (ℝ × E) ↦
        (fderiv ℝ (liftKernel E) (w.fst⁻¹ • (w.snd - z))).comp (WithLp.sndL 2 ℝ ℝ E)) w₀ :=
      ((ContinuousLinearMap.compL ℝ (WithLp 2 (ℝ × E)) E ℝ |>.flip (WithLp.sndL 2 ℝ ℝ E))
        |>.continuous.continuousAt).comp
        (((liftKernel_contDiff (E := E)).continuous_fderiv (by simp)).continuousAt.comp hu)
    exact (hpow_t.fun_smul (h1.fun_add h2)).const_smul (h z)
  refine ⟨hfderiv_int.congr_of_eventuallyEq hev, continuousAt_of_dominated
    (Eventually.of_forall hF'_meas_all) ?_ hbound_int hcont_F'⟩
  filter_upwards [hs_nhds] with w hw
  filter_upwards [hbound] with z hz
  exact hz w hw

/-- `halfSpaceExt h` is `C¹` on `normalHalfSpace 0`. -/
theorem contDiffOn_halfSpaceExt {h : E → ℝ} (hh : MemLp h 2 (volume : Measure E)) :
    ContDiffOn ℝ 1 (halfSpaceExt h) (normalHalfSpace (E := E) 0) := by
  have hopen : IsOpen (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    (normalHalfSpace (E := E) 0).isOpen
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen hopen]
  refine ⟨fun w hw ↦ (hasFDerivAt_and_continuousAt_fderiv_halfSpaceExt hh hw).1
    |>.differentiableAt.differentiableWithinAt, fun h0 ↦ by simp at h0, ?_⟩
  rw [contDiffOn_zero]
  intro w hw
  have hpair := hasFDerivAt_and_continuousAt_fderiv_halfSpaceExt hh hw
  have heq : fderiv ℝ (halfSpaceExt h) =ᶠ[𝓝 w]
      fun w' ↦ ∫ z : E, h z • scaledKernelFDeriv E w' z ∂volume := by
    filter_upwards [hopen.mem_nhds hw] with w' hw'
    exact (hasFDerivAt_and_continuousAt_fderiv_halfSpaceExt hh hw').1.fderiv
  exact (hpair.2.congr heq.symm).continuousWithinAt

/-- `halfSpaceLiftFun h` is `C¹` on `normalHalfSpace 0`. -/
theorem contDiffOn_halfSpaceLiftFun {h : E → ℝ} (hh : MemLp h 2 (volume : Measure E)) :
    ContDiffOn ℝ 1 (halfSpaceLiftFun h) (normalHalfSpace (E := E) 0) :=
  ((((liftCutoffBump.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)).comp
    (WithLp.fstL 2 ℝ ℝ E).contDiff).contDiffOn).mul (contDiffOn_halfSpaceExt hh)

/-- Pointwise gradient bound for `halfSpaceExt h` on `normalHalfSpace 0`. -/
theorem norm_gradient_halfSpaceExt_le {h : E → ℝ} (hh : MemLp h 2 (volume : Measure E))
    {M_ψ M_dρ : ℝ} (hψ : ∀ y : E, |liftRadialKernel E y| ≤ M_ψ)
    (hdρ : ∀ y : E, ‖fderiv ℝ (liftKernel E) y‖ ≤ M_dρ)
    {w : WithLp 2 (ℝ × E)} (ht : 0 < w.fst) :
    ‖∇ (halfSpaceExt h) w‖ ≤
      (M_ψ + M_dρ) * w.fst⁻¹ * ∫ y in closedBall (0 : E) 1, |h (w.snd - w.fst • y) - h w.snd| := by
  have hM : 0 ≤ M_ψ + M_dρ := add_nonneg ((abs_nonneg _).trans (hψ 0))
    ((norm_nonneg _).trans (hdρ 0))
  have hw : w ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    (mem_normalHalfSpace 0 w).mpr ht
  have hfderiv : fderiv ℝ (halfSpaceExt h) w = ∫ z : E, h z • scaledKernelFDeriv E w z ∂volume :=
    (hasFDerivAt_and_continuousAt_fderiv_halfSpaceExt hh hw).1.fderiv
  have hint_F' : Integrable (fun z : E ↦ h z • scaledKernelFDeriv E w z) (volume : Measure E) := by
    have hdom := (integrable_indicator_abs_of_memLp hh w.snd w.fst).const_mul
      ((w.fst ^ (finrank ℝ E + 1))⁻¹ * (M_ψ + M_dρ))
    refine hdom.mono' (hh.aestronglyMeasurable.smul
      (continuous_scaledKernelFDeriv_snd w).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    by_cases hu : ‖w.fst⁻¹ • (w.snd - z)‖ ≤ 1
    · have hzB : z ∈ closedBall w.snd w.fst := by
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)] at hu
        have := mul_le_mul_of_nonneg_left hu ht.le
        rwa [mul_inv_cancel_left₀ ht.ne', mul_one] at this
      rw [indicator_of_mem hzB, norm_smul, Real.norm_eq_abs, mul_comm |h z|]
      exact mul_le_mul_of_nonneg_right (norm_scaledKernelFDeriv_le hψ hdρ ht z) (abs_nonneg _)
    · simp only [scaledKernelFDeriv_eq_zero_of_one_lt (lt_of_not_ge hu), smul_zero, norm_zero]
      exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ abs_nonneg _) z)
  have hgrad_norm : ‖∇ (halfSpaceExt h) w‖ = ‖fderiv ℝ (halfSpaceExt h) w‖ :=
    LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm _
  rw [hgrad_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [hfderiv, ContinuousLinearMap.integral_apply hint_F' v]
  let K_v : E → ℝ := fun y ↦ v.fst * liftRadialKernel E y + fderiv ℝ (liftKernel E) y v.snd
  have hKv_cont : Continuous K_v :=
    (continuous_const.mul (liftRadialKernel_continuous (E := E))).add
      ((ContinuousLinearMap.apply ℝ ℝ v.snd).continuous.comp
        ((liftKernel_contDiff (E := E)).continuous_fderiv (by simp)))
  have hKv_zero : ∀ {y : E}, 1 < ‖y‖ → K_v y = 0 := fun hy ↦ by
    simp [K_v, liftRadialKernel_eq_zero_of_one_lt hy, fderiv_liftKernel_eq_zero_of_one_lt hy]
  have hKv_le : ∀ y : E, |K_v y| ≤ (M_ψ + M_dρ) * ‖v‖ := fun y ↦ by
    have h1 : |v.fst * liftRadialKernel E y| ≤ M_ψ * ‖v‖ := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul (hψ y) (by simpa [Real.norm_eq_abs] using WithLp.norm_fst_le (x := v))
        (abs_nonneg _) ((abs_nonneg _).trans (hψ 0))
    have h2 : |fderiv ℝ (liftKernel E) y v.snd| ≤ M_dρ * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (liftKernel E) y).le_opNorm _).trans
        (mul_le_mul (hdρ y) (WithLp.norm_snd_le (x := v)) (norm_nonneg _)
          ((norm_nonneg _).trans (hdρ 0)))
    calc
      |K_v y| ≤ M_ψ * ‖v‖ + M_dρ * ‖v‖ := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = (M_ψ + M_dρ) * ‖v‖ := by ring
  have hKv_int0 : ∫ y : E, K_v y ∂volume = 0 := by
    have hi1 : Integrable (fun y : E ↦ v.fst * liftRadialKernel E y) (volume : Measure E) :=
      (continuous_const.mul (liftRadialKernel_continuous (E := E))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1) fun y hy ↦
          mem_closedBall_zero_iff.mpr (le_of_not_gt fun hgt ↦ hy (by
            simp [liftRadialKernel_eq_zero_of_one_lt hgt])))
    have hi2 : Integrable (fun y : E ↦ fderiv ℝ (liftKernel E) y v.snd) (volume : Measure E) :=
      ((ContinuousLinearMap.apply ℝ ℝ v.snd).continuous.comp
        ((liftKernel_contDiff (E := E)).continuous_fderiv (by simp)))
        |>.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1)
            fun y hy ↦ mem_closedBall_zero_iff.mpr (le_of_not_gt fun hgt ↦ hy (by
              simp [fderiv_liftKernel_eq_zero_of_one_lt hgt])))
    rw [integral_add hi1 hi2, integral_const_mul, integral_liftRadialKernel_eq_zero,
      integral_fderiv_liftKernel_eq_zero, mul_zero, add_zero]
  have hcov :
      (∫ z : E, (h z • scaledKernelFDeriv E w z) v ∂volume) =
        w.fst⁻¹ * ∫ y : E, K_v y * h (w.snd - w.fst • y) ∂volume := by
    have hpt : (fun z : E ↦ (h z • scaledKernelFDeriv E w z) v) =
        fun z : E ↦ (w.fst ^ (finrank ℝ E + 1))⁻¹ * K_v (w.fst⁻¹ • (w.snd - z)) * h z := by
      ext z
      simp only [smul_apply, smul_eq_mul, scaledKernelFDeriv_apply, K_v]
      ring
    rw [hpt]
    have hsub := integral_sub_left_eq_self
      (fun z : E ↦ (w.fst ^ (finrank ℝ E + 1))⁻¹ * K_v (w.fst⁻¹ • z) * h (w.snd - z))
      (volume : Measure E) w.snd
    simp only [sub_sub_cancel] at hsub
    rw [hsub]
    have hcomp := Measure.integral_comp_smul (volume : Measure E)
      (fun z : E ↦ K_v (w.fst⁻¹ • z) * h (w.snd - z)) w.fst
    simp only [inv_smul_smul₀ ht.ne', smul_eq_mul,
      abs_of_pos (inv_pos.mpr (pow_pos ht (finrank ℝ E)))] at hcomp
    rw [hcomp, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ by rw [pow_succ, mul_inv]; ring)
  have hh_loc := integrableOn_sub_smul_closedBall hh w.snd ht.ne'
  have hint_prod : Integrable (fun y : E ↦ K_v y * h (w.snd - w.fst • y)) (volume : Measure E) := by
    have hdom : Integrable
        ((closedBall (0 : E) 1).indicator (fun y ↦ (M_ψ + M_dρ) * ‖v‖ * |h (w.snd - w.fst • y)|))
        (volume : Measure E) :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (hh_loc.norm.const_mul ((M_ψ + M_dρ) * ‖v‖))
    refine hdom.mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · have h1 : AEStronglyMeasurable (fun z : E ↦ h (w.snd - z)) (volume : Measure E) :=
        hh.aestronglyMeasurable.comp_measurePreserving
          ((volume : Measure E).measurePreserving_sub_left w.snd)
      exact hKv_cont.aestronglyMeasurable.mul
        (h1.comp_quasiMeasurePreserving (quasiMeasurePreserving_smul_volume ht.ne'))
    · rw [Real.norm_eq_abs]
      by_cases hy : ‖y‖ ≤ 1
      · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hy), abs_mul]
        exact mul_le_mul_of_nonneg_right (hKv_le y) (abs_nonneg _)
      · rw [hKv_zero (lt_of_not_ge hy), zero_mul, abs_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) y
  have hint_const : Integrable (fun y : E ↦ K_v y * h w.snd) (volume : Measure E) :=
    (hKv_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1) fun y hy ↦
        mem_closedBall_zero_iff.mpr (le_of_not_gt fun hgt ↦ hy (by simp [hKv_zero hgt])))
  have hsub_int :
      (∫ y : E, K_v y * h (w.snd - w.fst • y) ∂volume) =
        ∫ y in closedBall (0 : E) 1, K_v y * (h (w.snd - w.fst • y) - h w.snd) ∂volume := by
    have h1 : (∫ y : E, K_v y * h (w.snd - w.fst • y) ∂volume) =
        ∫ y : E, K_v y * (h (w.snd - w.fst • y) - h w.snd) ∂volume := by
      have h0 : ∫ y : E, K_v y * h w.snd ∂volume = 0 := by
        rw [integral_mul_const, hKv_int0, zero_mul]
      rw [← sub_zero (∫ y : E, K_v y * h (w.snd - w.fst • y) ∂volume), ← h0,
        ← integral_sub hint_prod hint_const]
      refine integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    rw [h1, ← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : ‖y‖ ≤ 1
    · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hy)]
    · dsimp only
      rw [indicator_of_notMem (by rwa [mem_closedBall_zero_iff]),
        hKv_zero (lt_of_not_ge hy), zero_mul]
  rw [hcov, hsub_int, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ht)]
  have hdiff_int : IntegrableOn (fun y : E ↦ |h (w.snd - w.fst • y) - h w.snd|)
      (closedBall (0 : E) 1) (volume : Measure E) :=
    (hh_loc.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have hle_int :
      |∫ y in closedBall (0 : E) 1, K_v y * (h (w.snd - w.fst • y) - h w.snd) ∂volume| ≤
        (M_ψ + M_dρ) * ‖v‖ * ∫ y in closedBall (0 : E) 1, |h (w.snd - w.fst • y) - h w.snd| := by
    calc
      |∫ y in closedBall (0 : E) 1, K_v y * (h (w.snd - w.fst • y) - h w.snd) ∂volume|
          ≤ ∫ y in closedBall (0 : E) 1, |K_v y * (h (w.snd - w.fst • y) - h w.snd)| ∂volume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y in closedBall (0 : E) 1,
            (M_ψ + M_dρ) * ‖v‖ * |h (w.snd - w.fst • y) - h w.snd| ∂volume := by
          refine setIntegral_mono_on ?_ (hdiff_int.const_mul _) measurableSet_closedBall
            fun y _ ↦ ?_
          · exact ((hint_prod.sub hint_const).congr
              (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; ring)).integrableOn.norm
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hKv_le y) (abs_nonneg _)
      _ = (M_ψ + M_dρ) * ‖v‖ * ∫ y in closedBall (0 : E) 1, |h (w.snd - w.fst • y) - h w.snd| :=
          integral_const_mul _ _
  calc
    w.fst⁻¹ * |∫ y in closedBall (0 : E) 1, K_v y * (h (w.snd - w.fst • y) - h w.snd) ∂volume|
        ≤ w.fst⁻¹ * ((M_ψ + M_dρ) * ‖v‖ *
            ∫ y in closedBall (0 : E) 1, |h (w.snd - w.fst • y) - h w.snd|) :=
        mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr ht.le)
    _ = (M_ψ + M_dρ) * w.fst⁻¹ *
          (∫ y in closedBall (0 : E) 1, |h (w.snd - w.fst • y) - h w.snd|) * ‖v‖ := by ring

/-- Pointwise squared value bound for `halfSpaceExt h`. -/
theorem sq_halfSpaceExt_le {h : E → ℝ} (hh : MemLp h 2 (volume : Measure E))
    {M_ρ : ℝ} (hρ : ∀ y : E, |liftKernel E y| ≤ M_ρ) {w : WithLp 2 (ℝ × E)} (ht : 0 < w.fst) :
    halfSpaceExt h w ^ 2 ≤
      M_ρ ^ 2 * ((volume : Measure E) (closedBall (0 : E) 1)).toReal *
        ∫ y in closedBall (0 : E) 1, h (w.snd - w.fst • y) ^ 2 ∂volume := by
  have hM_ρ : 0 ≤ M_ρ := (abs_nonneg _).trans (hρ 0)
  have hhh_sq : Integrable (fun y : E ↦ h (w.snd - w.fst • y) ^ 2) (volume : Measure E) :=
    (hh.integrable_sq.comp_sub_left w.snd).comp_smul ht.ne'
  have hh_loc := integrableOn_sub_smul_closedBall hh w.snd ht.ne'
  have hcut : halfSpaceExt h w =
      ∫ y in closedBall (0 : E) 1, liftKernel E y * h (w.snd - w.fst • y) ∂volume := by
    unfold halfSpaceExt
    rw [← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : ‖y‖ ≤ 1
    · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hy)]
    · dsimp only
      rw [indicator_of_notMem (by rwa [mem_closedBall_zero_iff]),
        liftKernel_eq_zero_of_one_lt (lt_of_not_ge hy), zero_mul]
  have habs : |halfSpaceExt h w| ≤
      M_ρ * ∫ y in closedBall (0 : E) 1, |h (w.snd - w.fst • y)| ∂volume := by
    rw [hcut, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans ?_
    refine setIntegral_mono_on ?_ (hh_loc.norm.const_mul M_ρ) measurableSet_closedBall fun y _ ↦ ?_
    · refine (hh_loc.norm.const_mul M_ρ).mono'
        (((liftKernel_contDiff (E := E)).continuous.aestronglyMeasurable.restrict.mul
          hh_loc.aestronglyMeasurable).norm) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hρ y) (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hρ y) (abs_nonneg _)
  have hcs := sq_setIntegral_le_mul_setIntegral_sq (μ := (volume : Measure E))
    measure_closedBall_lt_top.ne hh_loc.norm
    (by simpa only [Real.norm_eq_abs, sq_abs] using hhh_sq.integrableOn)
  simp only [Real.norm_eq_abs, sq_abs] at hcs
  calc
    halfSpaceExt h w ^ 2 = |halfSpaceExt h w| ^ 2 := (sq_abs _).symm
    _ ≤ (M_ρ * ∫ y in closedBall (0 : E) 1, |h (w.snd - w.fst • y)| ∂volume) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = M_ρ ^ 2 * (∫ y in closedBall (0 : E) 1, |h (w.snd - w.fst • y)| ∂volume) ^ 2 :=
        mul_pow _ _ 2
    _ ≤ M_ρ ^ 2 * (((volume : Measure E) (closedBall (0 : E) 1)).toReal *
          ∫ y in closedBall (0 : E) 1, h (w.snd - w.fst • y) ^ 2 ∂volume) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg M_ρ)
    _ = M_ρ ^ 2 * ((volume : Measure E) (closedBall (0 : E) 1)).toReal *
          ∫ y in closedBall (0 : E) 1, h (w.snd - w.fst • y) ^ 2 ∂volume := by ring

/-- Pointwise squared gradient bound for `halfSpaceExt h`. -/
theorem sq_norm_gradient_halfSpaceExt_le {h : E → ℝ}
    (hh : MemLp h 2 (volume : Measure E)) {M_ψ M_dρ : ℝ}
    (hψ : ∀ y : E, |liftRadialKernel E y| ≤ M_ψ)
    (hdρ : ∀ y : E, ‖fderiv ℝ (liftKernel E) y‖ ≤ M_dρ)
    {w : WithLp 2 (ℝ × E)} (ht : 0 < w.fst) :
    ‖∇ (halfSpaceExt h) w‖ ^ 2 ≤
      (M_ψ + M_dρ) ^ 2 * ((volume : Measure E) (closedBall (0 : E) 1)).toReal *
        (w.fst ^ 2)⁻¹ *
        ∫ y in closedBall (0 : E) 1, (h (w.snd - w.fst • y) - h w.snd) ^ 2 ∂volume := by
  have hM : 0 ≤ M_ψ + M_dρ := add_nonneg ((abs_nonneg _).trans (hψ 0))
    ((norm_nonneg _).trans (hdρ 0))
  have hhh_sq : Integrable (fun y : E ↦ h (w.snd - w.fst • y) ^ 2) (volume : Measure E) :=
    (hh.integrable_sq.comp_sub_left w.snd).comp_smul ht.ne'
  have hh_loc := integrableOn_sub_smul_closedBall hh w.snd ht.ne'
  have hdiff_sq : IntegrableOn (fun y : E ↦ (h (w.snd - w.fst • y) - h w.snd) ^ 2)
      (closedBall (0 : E) 1) (volume : Measure E) := by
    have hrew : (fun y : E ↦ (h (w.snd - w.fst • y) - h w.snd) ^ 2) =
        fun y ↦ h (w.snd - w.fst • y) ^ 2 - (2 * h w.snd) * h (w.snd - w.fst • y) +
          h w.snd ^ 2 := by
      ext y; ring
    rw [hrew]
    exact (hhh_sq.integrableOn.sub (hh_loc.const_mul _)).add
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hdiff1 : IntegrableOn (fun y : E ↦ |h (w.snd - w.fst • y) - h w.snd|)
      (closedBall (0 : E) 1) (volume : Measure E) :=
    (hh_loc.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have hcs := sq_setIntegral_le_mul_setIntegral_sq (μ := (volume : Measure E))
    measure_closedBall_lt_top.ne hdiff1 (by simpa only [sq_abs] using hdiff_sq)
  simp only [sq_abs] at hcs
  calc
    ‖∇ (halfSpaceExt h) w‖ ^ 2
        ≤ ((M_ψ + M_dρ) * w.fst⁻¹ *
            ∫ y in closedBall (0 : E) 1, |h (w.snd - w.fst • y) - h w.snd|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_halfSpaceExt_le hh hψ hdρ ht) 2
    _ = (M_ψ + M_dρ) ^ 2 * (w.fst ^ 2)⁻¹ *
          (∫ y in closedBall (0 : E) 1, |h (w.snd - w.fst • y) - h w.snd|) ^ 2 := by
        rw [mul_pow, mul_pow, inv_pow]
    _ ≤ (M_ψ + M_dρ) ^ 2 * (w.fst ^ 2)⁻¹ *
          (((volume : Measure E) (closedBall (0 : E) 1)).toReal *
            ∫ y in closedBall (0 : E) 1, (h (w.snd - w.fst • y) - h w.snd) ^ 2 ∂volume) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (M_ψ + M_dρ) ^ 2 * ((volume : Measure E) (closedBall (0 : E) 1)).toReal *
          (w.fst ^ 2)⁻¹ *
          ∫ y in closedBall (0 : E) 1, (h (w.snd - w.fst • y) - h w.snd) ^ 2 ∂volume := by ring

/-- Pointwise gradient bound for the cut-off extension `halfSpaceLiftFun h`. -/
theorem norm_gradient_halfSpaceLiftFun_le {h : E → ℝ}
    (hh : MemLp h 2 (volume : Measure E)) {M_χ' : ℝ}
    (hχ' : ∀ t : ℝ, |deriv (liftCutoffBump : ℝ → ℝ) t| ≤ M_χ')
    {w : WithLp 2 (ℝ × E)} (ht : 0 < w.fst) :
    ‖∇ (halfSpaceLiftFun h) w‖ ≤
      M_χ' * |halfSpaceExt h w| + ‖∇ (halfSpaceExt h) w‖ := by
  have hM_χ' : 0 ≤ M_χ' := (abs_nonneg _).trans (hχ' 0)
  have hw : w ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    (mem_normalHalfSpace 0 w).mpr ht
  have hd_χ : HasFDerivAt (fun w' : WithLp 2 (ℝ × E) ↦ liftCutoffBump w'.fst)
      (deriv (liftCutoffBump : ℝ → ℝ) w.fst • WithLp.fstL 2 ℝ ℝ E) w :=
    ((liftCutoffBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) w.fst).hasDerivAt
      |>.comp_hasFDerivAt w (WithLp.fstL 2 ℝ ℝ E).hasFDerivAt
  have hd_P : HasFDerivAt (halfSpaceExt h) (fderiv ℝ (halfSpaceExt h) w) w :=
    (hasFDerivAt_and_continuousAt_fderiv_halfSpaceExt hh hw).1.differentiableAt.hasFDerivAt
  have hd_u : fderiv ℝ (halfSpaceLiftFun h) w =
      liftCutoffBump w.fst • fderiv ℝ (halfSpaceExt h) w +
        halfSpaceExt h w • (deriv (liftCutoffBump : ℝ → ℝ) w.fst • WithLp.fstL 2 ℝ ℝ E) :=
    (hd_χ.mul hd_P).fderiv
  have hgn1 : ‖∇ (halfSpaceLiftFun h) w‖ = ‖fderiv ℝ (halfSpaceLiftFun h) w‖ :=
    LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm _
  have hgn2 : ‖∇ (halfSpaceExt h) w‖ = ‖fderiv ℝ (halfSpaceExt h) w‖ :=
    LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm _
  rw [hgn1, hgn2, hd_u]
  have hfst_le : ‖WithLp.fstL 2 ℝ ℝ E‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa only [WithLp.fstL_apply, one_mul] using WithLp.norm_fst_le (x := v)
  have hχ_le : |liftCutoffBump w.fst| ≤ 1 := by
    rw [abs_of_nonneg (liftCutoffBump.nonneg' w.fst)]; exact liftCutoffBump.le_one
  calc
    ‖liftCutoffBump w.fst • fderiv ℝ (halfSpaceExt h) w +
        halfSpaceExt h w • (deriv (liftCutoffBump : ℝ → ℝ) w.fst • WithLp.fstL 2 ℝ ℝ E)‖
        ≤ ‖liftCutoffBump w.fst • fderiv ℝ (halfSpaceExt h) w‖ +
          ‖halfSpaceExt h w • (deriv (liftCutoffBump : ℝ → ℝ) w.fst • WithLp.fstL 2 ℝ ℝ E)‖ :=
        norm_add_le _ _
    _ = |liftCutoffBump w.fst| * ‖fderiv ℝ (halfSpaceExt h) w‖ +
          |halfSpaceExt h w| *
            (|deriv (liftCutoffBump : ℝ → ℝ) w.fst| * ‖WithLp.fstL 2 ℝ ℝ E‖) := by
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖fderiv ℝ (halfSpaceExt h) w‖ + |halfSpaceExt h w| * (M_χ' * 1) := by
        gcongr; exact hχ' w.fst
    _ = M_χ' * |halfSpaceExt h w| + ‖fderiv ℝ (halfSpaceExt h) w‖ := by ring

/-- The gradient of `halfSpaceLiftFun h` vanishes for `1 < w.fst`. -/
theorem gradient_halfSpaceLiftFun_eq_zero_of_one_lt {h : E → ℝ}
    {w : WithLp 2 (ℝ × E)} (ht : 1 < w.fst) :
    ∇ (halfSpaceLiftFun h) w = 0 := by
  have hev : halfSpaceLiftFun h =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
    have hopen : IsOpen {w' : WithLp 2 (ℝ × E) | 1 < w'.fst} :=
      isOpen_lt continuous_const (WithLp.fstL 2 ℝ ℝ E).continuous
    filter_upwards [hopen.mem_nhds ht] with w' hw'
    have h1 : 1 ≤ |w'.fst| := le_trans hw'.le (le_abs_self _)
    simp [halfSpaceLiftFun, liftCutoff_eq_zero_of_one_le h1]
  have hf0 : fderiv ℝ (halfSpaceLiftFun h) w = 0 := by
    rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
  simp [gradient, hf0]

end HalfSpaceKernelC1

end TauCeti.PDE
