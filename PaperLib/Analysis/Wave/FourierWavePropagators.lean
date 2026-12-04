/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.FourierBridge

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier Free-Wave Propagators on Real Fractional and Integer Sobolev Spaces

This module constructs the whole-space free-wave Fourier propagators
`(cos(t√(-Δ)), sin(t√(-Δ))/√(-Δ))` on `PaperLib.RealFracSobolev E r` (`r ≥ 0`) over any
finite-dimensional real inner product space `E`, and transfers them via
`HyperbolicWave.wkpToRealFracSobolevCLE` to `TauCeti.Wkp volume ⊤ 2 k` on `ℝ³`:

1. **Scalar Wave Symbols (`cosSymbol`, `sinSymbol`)**:
   proves evenness, uniform bounds `|cosSymbol t ξ| ≤ 1` and `|sinSymbol t ξ| ≤ |t|`,
   time differentiation `d/dt sinSymbol = cosSymbol` and
   `d/dt cosSymbol = -(2π‖ξ‖)² sinSymbol`, and Lipschitz bounds via MVT.
2. **Fractional-Sobolev Propagators (`waveCosOp`, `waveSinOp`)**:
   packages `C(t), S(t) : RealFracSobolev E r →L[ℝ] RealFracSobolev E r`, proves joint
   continuity `(t, u) ↦ (waveCosOp hr t u, waveSinOp hr t u)` and Fréchet time derivatives
   via dominated convergence (`d/dt waveSinOp = waveCosOp` in `H^r`, and
   `d/dt waveCosOp = weakLaplacianRealFrac ∘ waveSinOp` from `H^{r₂}` into `H^{r₁}` whenever
   `r₁ + 2 ≤ r₂`).
3. **`Wkp` Propagators on `ℝ³` (`waveCosWkp`, `waveSinWkp`)**:
   conjugates `waveCosOp`, `waveSinOp` across `wkpToRealFracSobolevCLE`, inheriting joint
   continuity, operator norm bounds, and `Wkp`-valued Fréchet time derivatives.

## Main declarations

* `HyperbolicWave.cosSymbol`
* `HyperbolicWave.sinSymbol`
* `HyperbolicWave.cosSymbol_zero`
* `HyperbolicWave.sinSymbol_zero`
* `HyperbolicWave.waveCosOp`
* `HyperbolicWave.waveSinOp`
* `HyperbolicWave.waveCosOp_zero`
* `HyperbolicWave.waveSinOp_zero`
* `HyperbolicWave.fourierLp_waveCosOp_ae`
* `HyperbolicWave.fourierLp_waveSinOp_ae`
* `HyperbolicWave.norm_waveCosOp_le`
* `HyperbolicWave.norm_waveSinOp_le`
* `HyperbolicWave.continuous_waveCosOp`
* `HyperbolicWave.continuous_waveSinOp`
* `HyperbolicWave.hasDerivAt_waveSinOp`
* `HyperbolicWave.hasDerivAt_realFracInclusion_waveCosOp`
* `HyperbolicWave.waveCosWkp`
* `HyperbolicWave.waveSinWkp`
* `HyperbolicWave.waveCosWkp_zero`
* `HyperbolicWave.waveSinWkp_zero`
* `HyperbolicWave.norm_waveCosWkp_le`
* `HyperbolicWave.norm_waveSinWkp_le`
* `HyperbolicWave.continuous_waveCosWkp`
* `HyperbolicWave.continuous_waveSinWkp`
* `HyperbolicWave.hasDerivAt_waveSinWkp`
* `HyperbolicWave.hasDerivAt_lowerOrderIter_waveCosWkp`

## Source correspondence

* L. C. Evans, *Partial Differential Equations*, 2nd ed. (AMS, 2010), §2.4 & §7.2.
* J. Rauch, *Hyperbolic Partial Differential Equations and Geometric Optics* (AMS, 2012), Ch. 4.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal FourierTransform Real

namespace HyperbolicWave

local instance instFactOneLeTwoFourierWaveProp : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section WaveSymbols

variable {E : Type*} [NormedAddCommGroup E]

/-- Fourier symbol `cos(2π t ‖ξ‖)` of the free-wave cosine propagator `C(t)`. -/
def cosSymbol (t : ℝ) (ξ : E) : ℝ :=
  Real.cos (2 * π * t * ‖ξ‖)

/-- Fourier symbol `t * sinc(2π t ‖ξ‖)` of the free-wave sine propagator `S(t)`. -/
def sinSymbol (t : ℝ) (ξ : E) : ℝ :=
  t * Real.sinc (2 * π * t * ‖ξ‖)

@[simp]
theorem cosSymbol_zero (ξ : E) : cosSymbol 0 ξ = 1 := by
  simp [cosSymbol]

@[simp]
theorem sinSymbol_zero (ξ : E) : sinSymbol 0 ξ = 0 := by
  simp [sinSymbol]

private lemma cosSymbol_neg (t : ℝ) (ξ : E) : cosSymbol t (-ξ) = cosSymbol t ξ := by
  simp [cosSymbol]

private lemma sinSymbol_neg (t : ℝ) (ξ : E) : sinSymbol t (-ξ) = sinSymbol t ξ := by
  simp [sinSymbol]

private lemma abs_cosSymbol_le_one (t : ℝ) (ξ : E) : |cosSymbol t ξ| ≤ 1 :=
  Real.abs_cos_le_one _

private lemma abs_sinSymbol_le (t : ℝ) (ξ : E) : |sinSymbol t ξ| ≤ |t| := by
  rw [sinSymbol, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sinc_le_one _)

private lemma continuous_cosSymbol (t : ℝ) : Continuous (cosSymbol t : E → ℝ) := by
  unfold cosSymbol; fun_prop

private lemma continuous_sinSymbol (t : ℝ) : Continuous (sinSymbol t : E → ℝ) := by
  unfold sinSymbol; fun_prop

private lemma hasDerivAt_sinSymbol (ξ : E) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ sinSymbol τ ξ) (cosSymbol t ξ) t := by
  let om : ℝ := 2 * π * ‖ξ‖
  have hfn : (fun τ : ℝ ↦ sinSymbol τ ξ) = fun τ : ℝ ↦ τ * Real.sinc (τ * om) := by
    ext τ; simp only [sinSymbol, om]; ring_nf
  have hder : cosSymbol t ξ = Real.cos (t * om) := by
    simp only [cosSymbol, om]; ring_nf
  rw [hfn, hder]
  by_cases hom : om = 0
  · rw [hom]
    have hconst : (fun τ : ℝ ↦ τ * Real.sinc (τ * 0)) = id := by funext τ; simp
    rw [hconst, mul_zero, Real.cos_zero]
    exact hasDerivAt_id t
  · have hmul : (fun τ : ℝ ↦ τ * Real.sinc (τ * om)) = fun τ : ℝ ↦ Real.sin (τ * om) / om := by
      ext τ
      by_cases hτ : τ = 0
      · simp [hτ]
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hτ hom)]; field_simp [hτ, hom]
    rw [hmul]
    have hd := ((Real.hasDerivAt_sin (t * om)).comp t
      ((hasDerivAt_id t).mul_const om)).div_const om
    refine hd.congr_deriv ?_
    simp only [one_mul]
    field_simp [hom]

private lemma hasDerivAt_cosSymbol (ξ : E) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ cosSymbol τ ξ) (-((2 * π * ‖ξ‖) ^ 2) * sinSymbol t ξ) t := by
  let om : ℝ := 2 * π * ‖ξ‖
  have hfn : (fun τ : ℝ ↦ cosSymbol τ ξ) = fun τ : ℝ ↦ Real.cos (τ * om) := by
    ext τ; simp only [cosSymbol, om]; ring_nf
  rw [hfn]
  have hd := (Real.hasDerivAt_cos (t * om)).comp t ((hasDerivAt_id t).mul_const om)
  refine hd.congr_deriv ?_
  have hsinc : om * sinSymbol t ξ = Real.sin (t * om) := by
    by_cases hom : om = 0
    · simp [hom]
    · by_cases ht : t = 0
      · simp [sinSymbol, ht]
      · rw [sinSymbol, show 2 * π * t * ‖ξ‖ = t * om by simp only [om]; ring,
          Real.sinc_of_ne_zero (mul_ne_zero ht hom)]
        field_simp [ht, hom]
  calc -Real.sin (t * om) * (1 * om)
      = -(om * Real.sin (t * om)) := by ring
    _ = -(om * (om * sinSymbol t ξ)) := by rw [hsinc]
    _ = -((2 * π * ‖ξ‖) ^ 2) * sinSymbol t ξ := by simp only [om]; ring

private lemma abs_deriv_cosSymbol_le (ξ : E) (t : ℝ) :
    |-((2 * π * ‖ξ‖) ^ 2) * sinSymbol t ξ| ≤ 2 * π * ‖ξ‖ := by
  let om : ℝ := 2 * π * ‖ξ‖
  have hsinc : om * sinSymbol t ξ = Real.sin (t * om) := by
    by_cases hom : om = 0
    · simp [hom]
    · by_cases ht : t = 0
      · simp [sinSymbol, ht]
      · rw [sinSymbol, show 2 * π * t * ‖ξ‖ = t * om by simp only [om]; ring,
          Real.sinc_of_ne_zero (mul_ne_zero ht hom)]
        field_simp [ht, hom]
  have hrew : -((2 * π * ‖ξ‖) ^ 2) * sinSymbol t ξ = -(om * Real.sin (t * om)) := by
    rw [← hsinc]; simp only [om]; ring
  rw [hrew, abs_neg, abs_mul, abs_of_nonneg (by dsimp [om]; positivity)]
  exact mul_le_of_le_one_right (by dsimp [om]; positivity) (Real.abs_sin_le_one _)

private lemma abs_sinSymbol_sub_le (ξ : E) (τ t : ℝ) :
    |sinSymbol τ ξ - sinSymbol t ξ| ≤ |τ - t| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun σ : ℝ ↦ sinSymbol σ ξ) (f' := fun σ : ℝ ↦ cosSymbol σ ξ)
    (fun σ _ ↦ (hasDerivAt_sinSymbol ξ σ).hasDerivWithinAt)
    (fun σ _ ↦ by rw [Real.norm_eq_abs]; exact abs_cosSymbol_le_one σ ξ)
    convex_univ (mem_univ t) (mem_univ τ)
  simpa only [Real.norm_eq_abs, one_mul] using hmvt

private lemma abs_cosSymbol_sub_le (ξ : E) (τ t : ℝ) :
    |cosSymbol τ ξ - cosSymbol t ξ| ≤ (2 * π * ‖ξ‖) * |τ - t| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun σ : ℝ ↦ cosSymbol σ ξ)
    (f' := fun σ : ℝ ↦ -((2 * π * ‖ξ‖) ^ 2) * sinSymbol σ ξ)
    (fun σ _ ↦ (hasDerivAt_cosSymbol ξ σ).hasDerivWithinAt)
    (fun σ _ ↦ by rw [Real.norm_eq_abs]; exact abs_deriv_cosSymbol_le ξ σ)
    convex_univ (mem_univ t) (mem_univ τ)
  simpa only [Real.norm_eq_abs] using hmvt

end WaveSymbols

section FourierPropagators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Free-wave cosine propagator `C(t) = cos(t √(-Δ)) : RealFracSobolev E r →L[ℝ]
RealFracSobolev E r` (`0 ≤ r`). -/
def waveCosOp {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    PaperLib.RealFracSobolev E r →L[ℝ] PaperLib.RealFracSobolev E r :=
  evenMultiplierCLM hr zero_le_one (cosSymbol_neg t) (continuous_cosSymbol t)
    (abs_cosSymbol_le_one t)

/-- Free-wave sine propagator `S(t) = sin(t √(-Δ)) / √(-Δ) : RealFracSobolev E r →L[ℝ]
RealFracSobolev E r` (`0 ≤ r`). -/
def waveSinOp {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    PaperLib.RealFracSobolev E r →L[ℝ] PaperLib.RealFracSobolev E r :=
  evenMultiplierCLM hr (abs_nonneg t) (sinSymbol_neg t) (continuous_sinSymbol t)
    (abs_sinSymbol_le t)

/-- Almost-everywhere Fourier transform of `waveCosOp hr t u`. -/
theorem fourierLp_waveCosOp_ae {r : ℝ} (hr : 0 ≤ r) (t : ℝ)
    (u : PaperLib.RealFracSobolev E r) :
    (waveCosOp hr t u).fourierLp =ᵐ[volume] fun ξ : E ↦ (cosSymbol t ξ : ℝ) • u.fourierLp ξ :=
  fourierLp_evenMultiplierCLM_ae hr zero_le_one (cosSymbol_neg t) (continuous_cosSymbol t)
    (abs_cosSymbol_le_one t) u

/-- Almost-everywhere Fourier transform of `waveSinOp hr t u`. -/
theorem fourierLp_waveSinOp_ae {r : ℝ} (hr : 0 ≤ r) (t : ℝ)
    (u : PaperLib.RealFracSobolev E r) :
    (waveSinOp hr t u).fourierLp =ᵐ[volume] fun ξ : E ↦ (sinSymbol t ξ : ℝ) • u.fourierLp ξ :=
  fourierLp_evenMultiplierCLM_ae hr (abs_nonneg t) (sinSymbol_neg t) (continuous_sinSymbol t)
    (abs_sinSymbol_le t) u

/-- Operator norm bound `‖waveCosOp hr t‖ ≤ 1`. -/
theorem norm_waveCosOp_le {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖waveCosOp (E := E) hr t‖ ≤ 1 :=
  norm_evenMultiplierCLM_le hr zero_le_one (cosSymbol_neg t) (continuous_cosSymbol t)
    (abs_cosSymbol_le_one t)

/-- Operator norm bound `‖waveSinOp hr t‖ ≤ |t|`. -/
theorem norm_waveSinOp_le {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖waveSinOp (E := E) hr t‖ ≤ |t| :=
  norm_evenMultiplierCLM_le hr (abs_nonneg t) (sinSymbol_neg t) (continuous_sinSymbol t)
    (abs_sinSymbol_le t)

@[simp]
theorem waveCosOp_zero {r : ℝ} (hr : 0 ≤ r) (u : PaperLib.RealFracSobolev E r) :
    waveCosOp hr 0 u = u := by
  refine realFracSobolev_ext_fourierLp_ae ?_
  filter_upwards [fourierLp_waveCosOp_ae hr 0 u] with ξ hξ
  rw [hξ, cosSymbol_zero, one_smul]

@[simp]
theorem waveSinOp_zero {r : ℝ} (hr : 0 ≤ r) (u : PaperLib.RealFracSobolev E r) :
    waveSinOp hr 0 u = 0 := by
  refine realFracSobolev_ext_fourierLp_ae ?_
  filter_upwards [fourierLp_waveSinOp_ae hr 0 u,
    Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ h1 h2
  rw [PaperLib.RealFracSobolev.fourierLp_zero, h2, Pi.zero_apply, h1, sinSymbol_zero, zero_smul]

private lemma lp_complex_norm_sq_eq_integral' (g : Lp ℂ 2 (volume : Measure E)) :
    ‖g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
  change Complex.reCLM (∫ x : E, ⟪g x, g x⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp [Complex.reCLM_apply, ← Complex.ofReal_pow])

private lemma tendsto_realFracSobolev_zero_of_fourierLp_ae {r : ℝ} (hr : 0 ≤ r)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (w : ι → PaperLib.RealFracSobolev E r) (g : Lp ℂ 2 (volume : Measure E))
    (m : ι → E → ℝ) (D : E → ℝ)
    (hw : ∀ i, (w i).fourierLp =ᵐ[volume] fun ξ ↦ (m i ξ : ℝ) • g ξ)
    (hm_bd : ∀ i ξ, (m i ξ) ^ 2 ≤ D ξ)
    (hint0 : Integrable (fun ξ : E ↦ D ξ * ‖g ξ‖ ^ 2) volume)
    (hintr : Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * r) * D ξ * ‖g ξ‖ ^ 2) volume)
    (hm_lim : ∀ ξ : E, Tendsto (fun i ↦ m i ξ) l (𝓝 0)) :
    Tendsto w l (𝓝 0) := by
  have h1_meas : ∀ i, AEStronglyMeasurable (fun ξ : E ↦ (m i ξ) ^ 2 * ‖g ξ‖ ^ 2) volume := by
    intro i
    refine ((Lp.memLp (w i).fourierLp).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top).aestronglyMeasurable.congr ?_
    filter_upwards [hw i] with ξ hξ
    rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h2_meas : ∀ i, AEStronglyMeasurable
      (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * r) * (m i ξ) ^ 2 * ‖g ξ‖ ^ 2) volume := by
    intro i
    refine ((Lp.memLp (w i).weightedFourier).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top).aestronglyMeasurable.congr ?_
    filter_upwards [PaperLib.RealFracSobolev.weightedFourier_ae hr (w i), hw i] with ξ h1 h2
    rw [h1, h2, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) r), Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    simp only [Nat.cast_ofNat, mul_comm r 2]
    ring
  have ht1 : Tendsto (fun i ↦ ‖(w i).toLp‖ ^ 2) l (𝓝 0) := by
    have heq : (fun i ↦ ‖(w i).toLp‖ ^ 2) = fun i ↦ ∫ ξ : E, (m i ξ) ^ 2 * ‖g ξ‖ ^ 2 := by
      ext i
      rw [← (w i).norm_fourierLp, lp_complex_norm_sq_eq_integral']
      refine integral_congr_ae ((hw i).mono fun ξ hξ ↦ ?_)
      dsimp only; rw [hξ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [heq]
    have htd := tendsto_integral_filter_of_dominated_convergence
      (fun ξ : E ↦ D ξ * ‖g ξ‖ ^ 2)
      (Eventually.of_forall h1_meas)
      (Eventually.of_forall fun i ↦ Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hm_bd i ξ) (sq_nonneg _))
      hint0
      (Eventually.of_forall fun ξ ↦ by
        simpa only [zero_pow two_ne_zero, zero_mul] using ((hm_lim ξ).pow 2).mul_const _)
    simpa only [integral_zero] using htd
  have ht2 : Tendsto (fun i ↦ (w i).fracSeminormSq) l (𝓝 0) := by
    have heq : (fun i ↦ (w i).fracSeminormSq) =
        fun i ↦ ∫ ξ : E, (2 * π * ‖ξ‖) ^ (2 * r) * (m i ξ) ^ 2 * ‖g ξ‖ ^ 2 := by
      ext i
      rw [PaperLib.RealFracSobolev.fracSeminormSq_eq_integral hr]
      refine integral_congr_ae ((hw i).mono fun ξ hξ ↦ ?_)
      dsimp only
      rw [hξ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [heq]
    have htd := tendsto_integral_filter_of_dominated_convergence
      (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * r) * D ξ * ‖g ξ‖ ^ 2)
      (Eventually.of_forall h2_meas)
      (Eventually.of_forall fun i ↦ Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (sq_nonneg _)) (sq_nonneg _))]
        calc (2 * π * ‖ξ‖) ^ (2 * r) * (m i ξ) ^ 2 * ‖g ξ‖ ^ 2
            = (2 * π * ‖ξ‖) ^ (2 * r) * ((m i ξ) ^ 2 * ‖g ξ‖ ^ 2) := by ring
          _ ≤ (2 * π * ‖ξ‖) ^ (2 * r) * (D ξ * ‖g ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hm_bd i ξ) (sq_nonneg _))
                (Real.rpow_nonneg (by positivity : 0 ≤ 2 * π * ‖ξ‖) (2 * r))
          _ = (2 * π * ‖ξ‖) ^ (2 * r) * D ξ * ‖g ξ‖ ^ 2 := by ring)
      hintr
      (Eventually.of_forall fun ξ ↦ by
        simpa only [zero_pow two_ne_zero, mul_zero, zero_mul] using
          ((tendsto_const_nhds.mul ((hm_lim ξ).pow 2)).mul_const _))
    simpa only [integral_zero] using htd
  have hsq : Tendsto (fun i ↦ ‖w i‖ ^ 2) l (𝓝 0) := by
    have heq : (fun i ↦ ‖w i‖ ^ 2) = fun i ↦ (w i).fracSeminormSq + ‖(w i).toLp‖ ^ 2 := by
      ext i; exact PaperLib.RealFracSobolev.norm_sq_eq (w i)
    rw [heq]
    simpa only [add_zero] using ht2.add ht1
  have hnorm : Tendsto (fun i ↦ ‖w i‖) l (𝓝 0) := by
    have heq : (fun i ↦ ‖w i‖) = fun i ↦ Real.sqrt (‖w i‖ ^ 2) := by
      ext i; exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]
    simpa only [Real.sqrt_zero] using hsq.sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Joint continuity of `(t, u) ↦ waveSinOp hr t u` on `ℝ × RealFracSobolev E r`. -/
theorem continuous_waveSinOp {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun p : ℝ × PaperLib.RealFracSobolev E r ↦ waveSinOp hr p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, u₀⟩
  have hlip : ∀ t : ℝ, ‖waveSinOp hr t u₀ - waveSinOp hr t₀ u₀‖ ≤ |t - t₀| * ‖u₀‖ := fun t ↦ by
    have hdiff : waveSinOp hr t u₀ - waveSinOp hr t₀ u₀ =
        evenMultiplierCLM hr (abs_nonneg (t - t₀))
          (fun ξ ↦ by simp only [Pi.sub_apply, sinSymbol_neg])
          ((continuous_sinSymbol t).sub (continuous_sinSymbol t₀))
          (fun ξ ↦ abs_sinSymbol_sub_le ξ t t₀) u₀ := by
      refine realFracSobolev_ext_fourierLp_ae ?_
      rw [PaperLib.RealFracSobolev.fourierLp_sub]
      filter_upwards [Lp.coeFn_sub (waveSinOp hr t u₀).fourierLp (waveSinOp hr t₀ u₀).fourierLp,
        fourierLp_waveSinOp_ae hr t u₀, fourierLp_waveSinOp_ae hr t₀ u₀,
        fourierLp_evenMultiplierCLM_ae hr (abs_nonneg (t - t₀))
          (fun ξ ↦ by simp only [Pi.sub_apply, sinSymbol_neg])
          ((continuous_sinSymbol t).sub (continuous_sinSymbol t₀))
          (fun ξ ↦ abs_sinSymbol_sub_le ξ t t₀) u₀] with ξ hsub h1 h2 h3
      rw [hsub, Pi.sub_apply, h1, h2, h3, Pi.sub_apply, sub_smul]
    rw [hdiff]
    exact (evenMultiplierCLM hr (abs_nonneg (t - t₀)) _ _ _).le_opNorm u₀ |>.trans
      (mul_le_mul_of_nonneg_right (norm_evenMultiplierCLM_le hr _ _ _ _) (norm_nonneg _))
  have hsplit : ∀ p : ℝ × PaperLib.RealFracSobolev E r,
      ‖waveSinOp hr p.1 p.2 - waveSinOp hr t₀ u₀‖ ≤
        |p.1| * ‖p.2 - u₀‖ + |p.1 - t₀| * ‖u₀‖ := fun p ↦ by
    calc ‖waveSinOp hr p.1 p.2 - waveSinOp hr t₀ u₀‖
        = ‖waveSinOp hr p.1 (p.2 - u₀) + (waveSinOp hr p.1 u₀ - waveSinOp hr t₀ u₀)‖ := by
          rw [map_sub]; abel_nf
      _ ≤ ‖waveSinOp hr p.1 (p.2 - u₀)‖ + ‖waveSinOp hr p.1 u₀ - waveSinOp hr t₀ u₀‖ :=
          norm_add_le _ _
      _ ≤ |p.1| * ‖p.2 - u₀‖ + |p.1 - t₀| * ‖u₀‖ :=
          add_le_add ((waveSinOp hr p.1).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_right (norm_waveSinOp_le hr p.1) (norm_nonneg _)))
            (hlip p.1)
  have hlim : Tendsto (fun p : ℝ × PaperLib.RealFracSobolev E r ↦
      |p.1| * ‖p.2 - u₀‖ + |p.1 - t₀| * ‖u₀‖) (𝓝 (t₀, u₀)) (𝓝 0) := by
    have h1 : Tendsto (fun p : ℝ × PaperLib.RealFracSobolev E r ↦ |p.1| * ‖p.2 - u₀‖)
        (𝓝 (t₀, u₀)) (𝓝 (|t₀| * ‖u₀ - u₀‖)) :=
      (continuous_abs.comp continuous_fst).continuousAt.tendsto.mul
        ((continuous_norm.comp (continuous_snd.sub continuous_const)).continuousAt.tendsto)
    have h2 : Tendsto (fun p : ℝ × PaperLib.RealFracSobolev E r ↦ |p.1 - t₀| * ‖u₀‖)
        (𝓝 (t₀, u₀)) (𝓝 (|t₀ - t₀| * ‖u₀‖)) :=
      ((continuous_abs.comp (continuous_fst.sub continuous_const)).continuousAt.tendsto).mul
        tendsto_const_nhds
    simpa only [sub_self, norm_zero, mul_zero, abs_zero, zero_mul, add_zero] using h1.add h2
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim (fun _ ↦ norm_nonneg _) hsplit)

/-- Joint continuity of `(t, u) ↦ waveCosOp hr t u` on `ℝ × RealFracSobolev E r`. -/
theorem continuous_waveCosOp {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun p : ℝ × PaperLib.RealFracSobolev E r ↦ waveCosOp hr p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, u₀⟩
  have hslice : Tendsto (fun t : ℝ ↦ waveCosOp hr t u₀ - waveCosOp hr t₀ u₀) (𝓝 t₀) (𝓝 0) := by
    have hint0 : Integrable (fun ξ : E ↦ (4 : ℝ) * ‖u₀.fourierLp ξ‖ ^ 2) volume :=
      ((Lp.memLp u₀.fourierLp).integrable_norm_rpow two_ne_zero
        ENNReal.ofNat_ne_top).congr (Eventually.of_forall fun ξ ↦ by
          simp [ENNReal.toReal_ofNat]) |>.const_mul 4
    have hintr : Integrable (fun ξ : E ↦
        (2 * π * ‖ξ‖) ^ (2 * r) * (4 : ℝ) * ‖u₀.fourierLp ξ‖ ^ 2) volume := by
      have hw : Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * r) * ‖u₀.fourierLp ξ‖ ^ 2) volume := by
        refine ((Lp.memLp u₀.weightedFourier).integrable_norm_rpow two_ne_zero
          ENNReal.ofNat_ne_top).congr ?_
        filter_upwards [PaperLib.RealFracSobolev.weightedFourier_ae hr u₀] with ξ hξ
        rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
          Real.norm_of_nonneg (by positivity), mul_pow, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]
        congr 2; ring
      simpa only [mul_assoc, mul_left_comm] using hw.const_mul 4
    refine tendsto_realFracSobolev_zero_of_fourierLp_ae hr
      (fun t ↦ waveCosOp hr t u₀ - waveCosOp hr t₀ u₀) u₀.fourierLp
      (fun t ξ ↦ cosSymbol t ξ - cosSymbol t₀ ξ) (fun _ ↦ 4)
      (fun t ↦ by
        filter_upwards [Lp.coeFn_sub (waveCosOp hr t u₀).fourierLp (waveCosOp hr t₀ u₀).fourierLp,
          fourierLp_waveCosOp_ae hr t u₀, fourierLp_waveCosOp_ae hr t₀ u₀] with ξ hsub h1 h2
        rw [PaperLib.RealFracSobolev.fourierLp_sub, hsub, Pi.sub_apply, h1, h2, sub_smul])
      (fun t ξ ↦ by
        have hbd : |cosSymbol t ξ - cosSymbol t₀ ξ| ≤ 2 :=
          (abs_sub _ _).trans (by linarith [abs_cosSymbol_le_one t ξ, abs_cosSymbol_le_one t₀ ξ])
        exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hbd 2 |>.trans_eq (by
          norm_num)))
      hint0 hintr
      (fun ξ ↦ by
        have hc : Continuous (fun t : ℝ ↦ cosSymbol t ξ) := by unfold cosSymbol; fun_prop
        simpa only [sub_self] using (hc.tendsto t₀).sub (tendsto_const_nhds (x := cosSymbol t₀ ξ)))
  have hsplit : ∀ p : ℝ × PaperLib.RealFracSobolev E r,
      ‖waveCosOp hr p.1 p.2 - waveCosOp hr t₀ u₀‖ ≤
        1 * ‖p.2 - u₀‖ + ‖waveCosOp hr p.1 u₀ - waveCosOp hr t₀ u₀‖ := fun p ↦ by
    calc ‖waveCosOp hr p.1 p.2 - waveCosOp hr t₀ u₀‖
        = ‖waveCosOp hr p.1 (p.2 - u₀) + (waveCosOp hr p.1 u₀ - waveCosOp hr t₀ u₀)‖ := by
          rw [map_sub]; abel_nf
      _ ≤ ‖waveCosOp hr p.1 (p.2 - u₀)‖ + ‖waveCosOp hr p.1 u₀ - waveCosOp hr t₀ u₀‖ :=
          norm_add_le _ _
      _ ≤ 1 * ‖p.2 - u₀‖ + ‖waveCosOp hr p.1 u₀ - waveCosOp hr t₀ u₀‖ :=
          add_le_add ((waveCosOp hr p.1).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_right (norm_waveCosOp_le hr p.1) (norm_nonneg _))) le_rfl
  have hlim : Tendsto (fun p : ℝ × PaperLib.RealFracSobolev E r ↦
      1 * ‖p.2 - u₀‖ + ‖waveCosOp hr p.1 u₀ - waveCosOp hr t₀ u₀‖) (𝓝 (t₀, u₀)) (𝓝 0) := by
    have h1 : Tendsto (fun p : ℝ × PaperLib.RealFracSobolev E r ↦ 1 * ‖p.2 - u₀‖)
        (𝓝 (t₀, u₀)) (𝓝 (1 * ‖u₀ - u₀‖)) :=
      tendsto_const_nhds.mul
        ((continuous_norm.comp (continuous_snd.sub continuous_const)).continuousAt.tendsto)
    have h2 : Tendsto (fun p : ℝ × PaperLib.RealFracSobolev E r ↦
        ‖waveCosOp hr p.1 u₀ - waveCosOp hr t₀ u₀‖) (𝓝 (t₀, u₀)) (𝓝 0) := by
      have hc : Tendsto (fun t : ℝ ↦ ‖waveCosOp hr t u₀ - waveCosOp hr t₀ u₀‖)
          (𝓝 t₀) (𝓝 0) := by
        simpa only [Function.comp_def, norm_zero] using (continuous_norm.tendsto 0).comp hslice
      exact hc.comp (continuous_fst.continuousAt (x := (t₀, u₀))).tendsto
    simpa only [sub_self, norm_zero, mul_zero, add_zero] using h1.add h2
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim (fun _ ↦ norm_nonneg _) hsplit)

/-- Time derivative `d/dt (waveSinOp hr t u) = waveCosOp hr t u` in `RealFracSobolev E r`. -/
theorem hasDerivAt_waveSinOp {r : ℝ} (hr : 0 ≤ r) (u : PaperLib.RealFracSobolev E r)
    (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ waveSinOp hr τ u) (waveCosOp hr t u) t := by
  rw [hasDerivAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff]
  have hint0 : Integrable (fun ξ : E ↦ (4 : ℝ) * ‖u.fourierLp ξ‖ ^ 2) volume :=
    ((Lp.memLp u.fourierLp).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top).congr (Eventually.of_forall fun ξ ↦ by
        simp [ENNReal.toReal_ofNat]) |>.const_mul 4
  have hintr : Integrable (fun ξ : E ↦
      (2 * π * ‖ξ‖) ^ (2 * r) * (4 : ℝ) * ‖u.fourierLp ξ‖ ^ 2) volume := by
    have hw : Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * r) * ‖u.fourierLp ξ‖ ^ 2) volume := by
      refine ((Lp.memLp u.weightedFourier).integrable_norm_rpow two_ne_zero
        ENNReal.ofNat_ne_top).congr ?_
      filter_upwards [PaperLib.RealFracSobolev.weightedFourier_ae hr u] with ξ hξ
      rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg (by positivity),
        mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 2; ring
    simpa only [mul_assoc, mul_left_comm] using hw.const_mul 4
  refine tendsto_realFracSobolev_zero_of_fourierLp_ae hr
    (fun τ ↦ slope (fun σ ↦ waveSinOp hr σ u) t τ - waveCosOp hr t u) u.fourierLp
    (fun τ ξ ↦ slope (fun σ ↦ sinSymbol σ ξ) t τ - cosSymbol t ξ) (fun _ ↦ 4)
    (fun τ ↦ by
      filter_upwards [Lp.coeFn_sub (slope (fun σ ↦ waveSinOp hr σ u) t τ).fourierLp
          (waveCosOp hr t u).fourierLp,
        Lp.coeFn_smul (((τ - t)⁻¹ : ℝ) : ℂ) (waveSinOp hr τ u - waveSinOp hr t u).fourierLp,
        Lp.coeFn_sub (waveSinOp hr τ u).fourierLp (waveSinOp hr t u).fourierLp,
        fourierLp_waveSinOp_ae hr τ u, fourierLp_waveSinOp_ae hr t u,
        fourierLp_waveCosOp_ae hr t u] with ξ hsub hsm hsub2 hs1 hs2 hc
      rw [PaperLib.RealFracSobolev.fourierLp_sub, hsub, Pi.sub_apply, slope, vsub_eq_sub,
        PaperLib.RealFracSobolev.fourierLp_smul, hsm, Pi.smul_apply,
        PaperLib.RealFracSobolev.fourierLp_sub, hsub2, Pi.sub_apply, hs1, hs2, hc]
      simp only [Complex.real_smul, smul_eq_mul, slope, vsub_eq_sub, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_inv]
      ring)
    (fun τ ξ ↦ by
      have hcos_le : |cosSymbol t ξ| ≤ 1 := abs_cosSymbol_le_one t ξ
      have hbd : |slope (fun σ ↦ sinSymbol σ ξ) t τ - cosSymbol t ξ| ≤ 2 := by
        by_cases hne : τ = t
        · rw [hne, slope_same, zero_sub, abs_neg]
          linarith
        · have hs_le : |slope (fun σ ↦ sinSymbol σ ξ) t τ| ≤ 1 := by
            rw [slope_def_field, abs_div]
            exact div_le_one_of_le₀ (abs_sinSymbol_sub_le ξ τ t) (abs_nonneg _)
          exact (abs_sub _ _).trans (by linarith)
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hbd 2 |>.trans_eq (by
        norm_num)))
    hint0 hintr
    (fun ξ ↦ tendsto_sub_nhds_zero_iff.mpr
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sinSymbol ξ t)))

private lemma two_pi_rpow_sq_le_add_one {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ + (2 : ℕ) ≤ r₂)
    (x : ℝ) (hx : 0 ≤ x) :
    x ^ (2 * r₁) * x ^ 2 ≤ x ^ (2 * r₂) + 1 := by
  norm_cast at h
  have heq : x ^ (2 * r₁) * x ^ 2 = x ^ (2 * (r₁ + 1)) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add_of_nonneg hx (by positivity) (by positivity)]
    congr 1; push_cast; ring
  rw [heq]
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (Real.rpow_le_one hx hx1 (by positivity)).trans
      (by linarith [Real.rpow_nonneg hx (2 * r₂)])
  · exact (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : 2 * (r₁ + 1) ≤ 2 * r₂)).trans
      (le_add_of_nonneg_right zero_le_one)

private lemma two_pi_sq_le_add_one {r₂ : ℝ} (h : (2 : ℝ) ≤ r₂) (x : ℝ) (hx : 0 ≤ x) :
    x ^ 2 ≤ x ^ (2 * r₂) + 1 := by
  simpa only [mul_zero, Real.rpow_zero, one_mul] using two_pi_rpow_sq_le_add_one le_rfl
    (by simpa using h : (0 : ℝ) + (2 : ℕ) ≤ r₂) x hx

/-- Time derivative of `waveCosOp hr₂ t u` after inclusion into `RealFracSobolev E r₁` for
`r₁ + 2 ≤ r₂`: equals `weakLaplacianRealFrac hr₁` applied to `waveSinOp hr₂ t u`. -/
theorem hasDerivAt_realFracInclusion_waveCosOp {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (h : r₁ + (2 : ℕ) ≤ r₂) (u : PaperLib.RealFracSobolev E r₂) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ realFracInclusion hr₁ (by norm_num at h; linarith)
        (waveCosOp (by norm_num at h; linarith) τ u))
      (weakLaplacianRealFrac hr₁ (realFracInclusion (by positivity) h
        (waveSinOp (by norm_num at h; linarith) t u))) t := by
  rw [hasDerivAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff]
  have h2r2 : 0 ≤ r₂ := by norm_num at h; linarith
  have h12 : r₁ ≤ r₂ := by norm_num at h; linarith
  have h2_le_r2 : (2 : ℝ) ≤ r₂ := by norm_num at h; linarith
  have h_w : Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * r₂) * ‖u.fourierLp ξ‖ ^ 2) volume := by
    refine ((Lp.memLp u.weightedFourier).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top).congr ?_
    filter_upwards [PaperLib.RealFracSobolev.weightedFourier_ae h2r2 u] with ξ hξ
    rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2; ring
  have h_0 : Integrable (fun ξ : E ↦ ‖u.fourierLp ξ‖ ^ 2) volume := by
    simpa [ENNReal.toReal_ofNat] using
      (Lp.memLp u.fourierLp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have h_dom : Integrable (fun ξ : E ↦
      4 * ((2 * π * ‖ξ‖) ^ (2 * r₂) * ‖u.fourierLp ξ‖ ^ 2 + ‖u.fourierLp ξ‖ ^ 2)) volume :=
    (h_w.add h_0).const_mul 4
  have hintr : Integrable (fun ξ : E ↦
      (2 * π * ‖ξ‖) ^ (2 * r₁) * (4 * (2 * π * ‖ξ‖) ^ 2) * ‖u.fourierLp ξ‖ ^ 2) volume := by
    refine h_dom.mono ?_ (Eventually.of_forall fun ξ ↦ ?_)
    · exact (((continuous_const.mul continuous_norm).rpow_const
        (fun _ ↦ Or.inr (by linarith : 0 ≤ 2 * r₁))).mul
        (continuous_const.mul ((continuous_const.mul continuous_norm).pow 2))
        ).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable u.fourierLp).norm.pow 2)
    · have h2pi : 0 ≤ 2 * π * ‖ξ‖ := by positivity
      have h1 := two_pi_rpow_sq_le_add_one hr₁ h (2 * π * ‖ξ‖) h2pi
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      calc (2 * π * ‖ξ‖) ^ (2 * r₁) * (4 * (2 * π * ‖ξ‖) ^ 2) * ‖u.fourierLp ξ‖ ^ 2
          = 4 * ((2 * π * ‖ξ‖) ^ (2 * r₁) * (2 * π * ‖ξ‖) ^ 2) * ‖u.fourierLp ξ‖ ^ 2 := by ring
        _ ≤ 4 * ((2 * π * ‖ξ‖) ^ (2 * r₂) + 1) * ‖u.fourierLp ξ‖ ^ 2 := by gcongr
        _ = 4 * ((2 * π * ‖ξ‖) ^ (2 * r₂) * ‖u.fourierLp ξ‖ ^ 2 + ‖u.fourierLp ξ‖ ^ 2) := by ring
  have hint0' : Integrable (fun ξ : E ↦ (4 * (2 * π * ‖ξ‖) ^ 2) * ‖u.fourierLp ξ‖ ^ 2) volume := by
    refine h_dom.mono ?_ (Eventually.of_forall fun ξ ↦ ?_)
    · exact (continuous_const.mul
        ((continuous_const.mul continuous_norm).pow 2)).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable u.fourierLp).norm.pow 2)
    · have h2pi : 0 ≤ 2 * π * ‖ξ‖ := by positivity
      have h1 := two_pi_sq_le_add_one h2_le_r2 (2 * π * ‖ξ‖) h2pi
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      calc 4 * (2 * π * ‖ξ‖) ^ 2 * ‖u.fourierLp ξ‖ ^ 2
          ≤ 4 * ((2 * π * ‖ξ‖) ^ (2 * r₂) + 1) * ‖u.fourierLp ξ‖ ^ 2 := by gcongr
        _ = 4 * ((2 * π * ‖ξ‖) ^ (2 * r₂) * ‖u.fourierLp ξ‖ ^ 2 + ‖u.fourierLp ξ‖ ^ 2) := by ring
  let F : ℝ → PaperLib.RealFracSobolev E r₁ :=
    fun τ ↦ realFracInclusion hr₁ h12 (waveCosOp h2r2 τ u)
  let L : PaperLib.RealFracSobolev E r₁ :=
    weakLaplacianRealFrac hr₁ (realFracInclusion (by positivity) h (waveSinOp h2r2 t u))
  refine tendsto_realFracSobolev_zero_of_fourierLp_ae hr₁
    (fun τ ↦ slope F t τ - L) u.fourierLp
    (fun τ ξ ↦ slope (fun σ ↦ cosSymbol σ ξ) t τ - (-((2 * π * ‖ξ‖) ^ 2) * sinSymbol t ξ))
    (fun ξ ↦ 4 * (2 * π * ‖ξ‖) ^ 2)
    (fun τ ↦ by
      filter_upwards [Lp.coeFn_sub (slope F t τ).fourierLp L.fourierLp,
        Lp.coeFn_smul (((τ - t)⁻¹ : ℝ) : ℂ) (F τ - F t).fourierLp,
        Lp.coeFn_sub (F τ).fourierLp (F t).fourierLp,
        fourierLp_waveCosOp_ae h2r2 τ u, fourierLp_waveCosOp_ae h2r2 t u,
        fourierLp_weakLaplacianRealFrac_ae hr₁
          (realFracInclusion (by positivity) h (waveSinOp h2r2 t u)),
        fourierLp_waveSinOp_ae h2r2 t u] with ξ hsub hsm hsub2 hc1 hc2 hlap hs
      have hFτ : (F τ).fourierLp = (waveCosOp h2r2 τ u).fourierLp :=
        fourierLp_realFracInclusion hr₁ h12 _
      have hFt : (F t).fourierLp = (waveCosOp h2r2 t u).fourierLp :=
        fourierLp_realFracInclusion hr₁ h12 _
      have hinc : (realFracInclusion (by positivity) h (waveSinOp h2r2 t u)).fourierLp =
          (waveSinOp h2r2 t u).fourierLp := fourierLp_realFracInclusion (by positivity) h _
      rw [PaperLib.RealFracSobolev.fourierLp_sub, hsub, Pi.sub_apply, slope, vsub_eq_sub,
        PaperLib.RealFracSobolev.fourierLp_smul, hsm, Pi.smul_apply,
        PaperLib.RealFracSobolev.fourierLp_sub, hsub2, Pi.sub_apply, hFτ, hFt, hc1, hc2, hlap,
        hinc, hs]
      simp only [Complex.real_smul, smul_eq_mul, slope, vsub_eq_sub, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_inv]
      ring)
    (fun τ ξ ↦ by
      have h2 : |-((2 * π * ‖ξ‖) ^ 2) * sinSymbol t ξ| ≤ 2 * π * ‖ξ‖ :=
        abs_deriv_cosSymbol_le ξ t
      have hbd : |slope (fun σ ↦ cosSymbol σ ξ) t τ - (-((2 * π * ‖ξ‖) ^ 2) * sinSymbol t ξ)| ≤
          2 * (2 * π * ‖ξ‖) := by
        by_cases hne : τ = t
        · rw [hne, slope_same, zero_sub, abs_neg]
          linarith [show (0 : ℝ) ≤ 2 * π * ‖ξ‖ by positivity]
        · have hs_le : |slope (fun σ ↦ cosSymbol σ ξ) t τ| ≤ 2 * π * ‖ξ‖ := by
            rw [slope_def_field, abs_div]
            exact div_le_of_le_mul₀ (abs_nonneg _) (by positivity) (abs_cosSymbol_sub_le ξ τ t)
          exact (abs_sub _ _).trans (by linarith)
      have hsq : (slope (fun σ ↦ cosSymbol σ ξ) t τ - (-((2 * π * ‖ξ‖) ^ 2) * sinSymbol t ξ)) ^ 2 ≤
          (2 * (2 * π * ‖ξ‖)) ^ 2 :=
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hbd 2)
      exact hsq.trans_eq (by ring))
    hint0' hintr
    (fun ξ ↦ tendsto_sub_nhds_zero_iff.mpr
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_cosSymbol ξ t)))

end FourierPropagators

section WkpPropagators

/-- Free-wave cosine propagator `C(t) : Wkp volume ⊤ 2 k →L[ℝ] Wkp volume ⊤ 2 k`. -/
def waveCosWkp (k : ℕ) (t : ℝ) :
    TauCeti.Wkp (volume : Measure E3) ⊤ 2 k →L[ℝ] TauCeti.Wkp (volume : Measure E3) ⊤ 2 k :=
  (wkpToRealFracSobolevCLE (E := E3) k).symm.toContinuousLinearMap.comp
    ((waveCosOp (E := E3) (Nat.cast_nonneg k) t).comp
      (wkpToRealFracSobolevCLE (E := E3) k).toContinuousLinearMap)

/-- Free-wave sine propagator `S(t) : Wkp volume ⊤ 2 k →L[ℝ] Wkp volume ⊤ 2 k`. -/
def waveSinWkp (k : ℕ) (t : ℝ) :
    TauCeti.Wkp (volume : Measure E3) ⊤ 2 k →L[ℝ] TauCeti.Wkp (volume : Measure E3) ⊤ 2 k :=
  (wkpToRealFracSobolevCLE (E := E3) k).symm.toContinuousLinearMap.comp
    ((waveSinOp (E := E3) (Nat.cast_nonneg k) t).comp
      (wkpToRealFracSobolevCLE (E := E3) k).toContinuousLinearMap)

@[simp]
theorem waveCosWkp_zero (k : ℕ) (v : TauCeti.Wkp (volume : Measure E3) ⊤ 2 k) :
    waveCosWkp k 0 v = v := by
  simp only [waveCosWkp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    waveCosOp_zero, ContinuousLinearEquiv.symm_apply_apply]

@[simp]
theorem waveSinWkp_zero (k : ℕ) (v : TauCeti.Wkp (volume : Measure E3) ⊤ 2 k) :
    waveSinWkp k 0 v = 0 := by
  simp only [waveSinWkp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    waveSinOp_zero, map_zero]

/-- Joint continuity of `(t, v) ↦ waveCosWkp k t v`. -/
theorem continuous_waveCosWkp (k : ℕ) :
    Continuous (fun p : ℝ × TauCeti.Wkp (volume : Measure E3) ⊤ 2 k ↦ waveCosWkp k p.1 p.2) :=
  ((wkpToRealFracSobolevCLE (E := E3) k).symm.continuous).comp
    ((continuous_waveCosOp (E := E3) (Nat.cast_nonneg k)).comp
      (continuous_fst.prodMk
        ((wkpToRealFracSobolevCLE (E := E3) k).continuous.comp continuous_snd)))

/-- Joint continuity of `(t, v) ↦ waveSinWkp k t v`. -/
theorem continuous_waveSinWkp (k : ℕ) :
    Continuous (fun p : ℝ × TauCeti.Wkp (volume : Measure E3) ⊤ 2 k ↦ waveSinWkp k p.1 p.2) :=
  ((wkpToRealFracSobolevCLE (E := E3) k).symm.continuous).comp
    ((continuous_waveSinOp (E := E3) (Nat.cast_nonneg k)).comp
      (continuous_fst.prodMk
        ((wkpToRealFracSobolevCLE (E := E3) k).continuous.comp continuous_snd)))

/-- Operator norm bound for `waveCosWkp k t`. -/
theorem norm_waveCosWkp_le (k : ℕ) (t : ℝ) :
    ‖waveCosWkp k t‖ ≤
      ‖(wkpToRealFracSobolevCLE (E := E3) k).symm.toContinuousLinearMap‖ *
        ‖(wkpToRealFracSobolevCLE (E := E3) k).toContinuousLinearMap‖ := by
  unfold waveCosWkp
  have h1 := ContinuousLinearMap.opNorm_comp_le
    (wkpToRealFracSobolevCLE (E := E3) k).symm.toContinuousLinearMap
    ((waveCosOp (E := E3) (Nat.cast_nonneg k) t).comp
      (wkpToRealFracSobolevCLE (E := E3) k).toContinuousLinearMap)
  have h2 := ContinuousLinearMap.opNorm_comp_le
    (waveCosOp (E := E3) (Nat.cast_nonneg k) t)
    (wkpToRealFracSobolevCLE (E := E3) k).toContinuousLinearMap
  have h3 : ‖waveCosOp (E := E3) (Nat.cast_nonneg k) t‖ ≤ 1 :=
    norm_waveCosOp_le (Nat.cast_nonneg k) t
  calc ‖(wkpToRealFracSobolevCLE (E := E3) k).symm.toContinuousLinearMap.comp
          ((waveCosOp (E := E3) (Nat.cast_nonneg k) t).comp
            (wkpToRealFracSobolevCLE (E := E3) k).toContinuousLinearMap)‖
      ≤ ‖(wkpToRealFracSobolevCLE (E := E3) k).symm.toContinuousLinearMap‖ *
          (1 * ‖(wkpToRealFracSobolevCLE (E := E3) k).toContinuousLinearMap‖) :=
        h1.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))) (norm_nonneg _))
    _ = ‖(wkpToRealFracSobolevCLE (E := E3) k).symm.toContinuousLinearMap‖ *
          ‖(wkpToRealFracSobolevCLE (E := E3) k).toContinuousLinearMap‖ := by ring

/-- Operator norm bound for `waveSinWkp k t`. -/
theorem norm_waveSinWkp_le (k : ℕ) (t : ℝ) :
    ‖waveSinWkp k t‖ ≤
      ‖(wkpToRealFracSobolevCLE (E := E3) k).symm.toContinuousLinearMap‖ *
        ‖(wkpToRealFracSobolevCLE (E := E3) k).toContinuousLinearMap‖ * |t| := by
  unfold waveSinWkp
  have h1 := ContinuousLinearMap.opNorm_comp_le
    (wkpToRealFracSobolevCLE (E := E3) k).symm.toContinuousLinearMap
    ((waveSinOp (E := E3) (Nat.cast_nonneg k) t).comp
      (wkpToRealFracSobolevCLE (E := E3) k).toContinuousLinearMap)
  have h2 := ContinuousLinearMap.opNorm_comp_le
    (waveSinOp (E := E3) (Nat.cast_nonneg k) t)
    (wkpToRealFracSobolevCLE (E := E3) k).toContinuousLinearMap
  have h3 : ‖waveSinOp (E := E3) (Nat.cast_nonneg k) t‖ ≤ |t| :=
    norm_waveSinOp_le (Nat.cast_nonneg k) t
  calc ‖(wkpToRealFracSobolevCLE (E := E3) k).symm.toContinuousLinearMap.comp
          ((waveSinOp (E := E3) (Nat.cast_nonneg k) t).comp
            (wkpToRealFracSobolevCLE (E := E3) k).toContinuousLinearMap)‖
      ≤ ‖(wkpToRealFracSobolevCLE (E := E3) k).symm.toContinuousLinearMap‖ *
          (|t| * ‖(wkpToRealFracSobolevCLE (E := E3) k).toContinuousLinearMap‖) :=
        h1.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))) (norm_nonneg _))
    _ = ‖(wkpToRealFracSobolevCLE (E := E3) k).symm.toContinuousLinearMap‖ *
          ‖(wkpToRealFracSobolevCLE (E := E3) k).toContinuousLinearMap‖ * |t| := by ring

/-- Time derivative `d/dt (waveSinWkp k t v) = waveCosWkp k t v`. -/
theorem hasDerivAt_waveSinWkp (k : ℕ) (v : TauCeti.Wkp (volume : Measure E3) ⊤ 2 k)
    (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ waveSinWkp k τ v) (waveCosWkp k t v) t :=
  (wkpToRealFracSobolevCLE (E := E3) k).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_waveSinOp (E := E3) (Nat.cast_nonneg k)
      (wkpToRealFracSobolevCLE (E := E3) k v) t)

/-- Time derivative of `Wkp.lowerOrderIter (b ≤ a) (waveCosWkp a t v)` for `b + 2 ≤ a`:
equals `wkpLaplacianGeneral hab (waveSinWkp a t v)`. -/
theorem hasDerivAt_lowerOrderIter_waveCosWkp {a b : ℕ} (hab : b + 2 ≤ a)
    (v : TauCeti.Wkp (volume : Measure E3) ⊤ 2 a) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ TauCeti.Wkp.lowerOrderIter (by omega : b ≤ a) (waveCosWkp a τ v))
      (wkpLaplacianGeneral hab (waveSinWkp a t v)) t := by
  have hfn : (fun τ : ℝ ↦ TauCeti.Wkp.lowerOrderIter (by omega : b ≤ a) (waveCosWkp a τ v)) =
      fun τ ↦ (wkpToRealFracSobolevCLE (E := E3) b).symm
        (realFracInclusion (Nat.cast_nonneg b) (Nat.cast_le.mpr (by omega : b ≤ a))
          (waveCosOp (E := E3) (Nat.cast_nonneg a) τ
            (wkpToRealFracSobolevCLE (E := E3) a v))) := by
    funext τ
    rw [← (wkpToRealFracSobolevCLE (E := E3) b).symm_apply_apply
      (TauCeti.Wkp.lowerOrderIter (by omega : b ≤ a) (waveCosWkp a τ v)),
      wkpToRealFracSobolevCLE_lowerOrderIter (by omega : b ≤ a)]
    simp only [waveCosWkp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  have hder : wkpLaplacianGeneral hab (waveSinWkp a t v) =
      (wkpToRealFracSobolevCLE (E := E3) b).symm
        (weakLaplacianRealFrac (Nat.cast_nonneg b)
          (realFracInclusion (by positivity) (by exact_mod_cast hab : (b : ℝ) + (2 : ℕ) ≤ a)
            (waveSinOp (E := E3) (Nat.cast_nonneg a) t
              (wkpToRealFracSobolevCLE (E := E3) a v)))) := by
    rw [← (wkpToRealFracSobolevCLE (E := E3) b).symm_apply_apply
      (wkpLaplacianGeneral hab (waveSinWkp a t v)),
      wkpToRealFracSobolevCLE_wkpLaplacianGeneral]
    simp only [waveSinWkp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [hfn, hder]
  exact (wkpToRealFracSobolevCLE (E := E3) b).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_realFracInclusion_waveCosOp (Nat.cast_nonneg b) (by exact_mod_cast hab)
      (wkpToRealFracSobolevCLE (E := E3) a v) t)

end WkpPropagators

end HyperbolicWave

end
