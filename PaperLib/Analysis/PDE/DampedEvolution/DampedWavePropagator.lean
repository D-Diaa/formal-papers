module

public import PaperLib.Analysis.PDE.DampedEvolution.FractionalGagliardo
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import PaperLib.Analysis.Fourier.HausdorffYoungLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Linear Propagator for Structurally Damped `σ`-Evolution Equations

For a finite-dimensional real inner product space `E`, dissipation order `0 < σ`, and time `0 ≤ t`,
this module constructs the linear position and velocity solution operators for the structurally
damped `σ`-evolution Cauchy problem
`u_{tt} + (-Δ)^σ u + (-Δ)^{σ/2} u_t = 0`, `u(0) = 0`, `u_t(0) = g ∈ Lp ℝ 2 volume`
via Fourier multipliers on `PaperLib.RealFracSobolev E σ`:

* Position symbol `dampedWavePosSymbol E σ t ξ = t * exp(-t(2π‖ξ‖)^σ/2) * sinc(√3/2 * t(2π‖ξ‖)^σ)`.
* Velocity symbol `dampedWaveVelSymbol E σ t ξ = exp(-t(2π‖ξ‖)^σ/2) * (cos(...) - (√3)⁻¹ sin(...))`.

We establish pointwise symbol bounds, exact `L²` Fourier representations, initial conditions at
`t = 0`, strong continuity on `Set.Ici (0 : ℝ)`, and strong `L²` time-differentiability
`HasDerivWithinAt` on `Set.Ici (0 : ℝ)`.

## Main declarations

* `PaperLib.RealFracSobolev.dampedWavePosSymbol`,
  `PaperLib.RealFracSobolev.dampedWavePosSymbol_def`,
  `PaperLib.RealFracSobolev.dampedWavePosSymbol_zero`,
  `PaperLib.RealFracSobolev.dampedWavePosSymbol_neg`:
  position Fourier multiplier symbol and elementary identities.
* `PaperLib.RealFracSobolev.dampedWaveVelSymbol`,
  `PaperLib.RealFracSobolev.dampedWaveVelSymbol_def`,
  `PaperLib.RealFracSobolev.dampedWaveVelSymbol_zero`,
  `PaperLib.RealFracSobolev.dampedWaveVelSymbol_neg`:
  velocity Fourier multiplier symbol and elementary identities.
* `PaperLib.RealFracSobolev.abs_dampedWavePosSymbol_le_exp`,
  `PaperLib.RealFracSobolev.abs_dampedWavePosSymbol_le`,
  `PaperLib.RealFracSobolev.abs_rpow_mul_dampedWavePosSymbol_le_exp`,
  `PaperLib.RealFracSobolev.abs_rpow_mul_dampedWavePosSymbol_le`,
  `PaperLib.RealFracSobolev.abs_dampedWaveVelSymbol_le_exp`,
  `PaperLib.RealFracSobolev.abs_dampedWaveVelSymbol_le`:
  pointwise exponential and uniform frequency bounds for the symbols.
* `PaperLib.RealFracSobolev.dampedWaveProp`, `PaperLib.RealFracSobolev.dampedWavePropDt`:
  continuous real-linear position propagator `Lp ℝ 2 volume →L[ℝ] RealFracSobolev E σ` and
  velocity propagator `Lp ℝ 2 volume →L[ℝ] Lp ℝ 2 volume`.
* `PaperLib.RealFracSobolev.fourierLp_dampedWaveProp`,
  `PaperLib.RealFracSobolev.fourier_fracLaplacianHalf_dampedWaveProp`,
  `PaperLib.RealFracSobolev.fourier_dampedWavePropDt`,
  `PaperLib.RealFracSobolev.dampedWaveProp_zero`,
  `PaperLib.RealFracSobolev.dampedWavePropDt_zero`,
  `PaperLib.RealFracSobolev.continuousOn_dampedWaveProp`,
  `PaperLib.RealFracSobolev.continuousOn_dampedWavePropDt`,
  `PaperLib.RealFracSobolev.hasDerivWithinAt_dampedWaveProp_toLp`:
  Fourier multiplier identities, initial conditions, strong continuity, and time differentiability.
-/

public section

noncomputable section

namespace PaperLib.RealFracSobolev

open Filter _root_.MeasureTheory Metric Set TauCeti
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap Topology

/-! ### Fourier Multiplier Symbols and Pointwise Bounds -/

section Symbols

/-- Position Fourier multiplier symbol for the structurally damped `σ`-evolution equation:
`t * exp(-t * (2π‖ξ‖)^σ / 2) * sinc(√3 / 2 * t * (2π‖ξ‖)^σ)`. -/
def dampedWavePosSymbol (E : Type*) [NormedAddCommGroup E] (σ t : ℝ) (ξ : E) : ℝ :=
  t * Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ σ / 2) *
    Real.sinc (Real.sqrt 3 / 2 * t * (2 * Real.pi * ‖ξ‖) ^ σ)

/-- Definitional formula for `dampedWavePosSymbol`. -/
theorem dampedWavePosSymbol_def (E : Type*) [NormedAddCommGroup E] (σ t : ℝ) (ξ : E) :
    dampedWavePosSymbol E σ t ξ =
      t * Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ σ / 2) *
        Real.sinc (Real.sqrt 3 / 2 * t * (2 * Real.pi * ‖ξ‖) ^ σ) := by
  rfl

/-- At `t = 0`, the position symbol vanishes identically. -/
@[simp]
theorem dampedWavePosSymbol_zero (E : Type*) [NormedAddCommGroup E] (σ : ℝ) (ξ : E) :
    dampedWavePosSymbol E σ 0 ξ = 0 := by
  simp [dampedWavePosSymbol_def]

/-- Evenness in frequency of `dampedWavePosSymbol`. -/
@[simp]
theorem dampedWavePosSymbol_neg (E : Type*) [NormedAddCommGroup E] (σ t : ℝ) (ξ : E) :
    dampedWavePosSymbol E σ t (-ξ) = dampedWavePosSymbol E σ t ξ := by
  simp [dampedWavePosSymbol_def]

/-- Velocity Fourier multiplier symbol for the structurally damped `σ`-evolution equation:
`exp(-t * (2π‖ξ‖)^σ / 2) * (cos(√3 / 2 * t * (2π‖ξ‖)^σ) - (√3)⁻¹ * sin(√3 / 2 * t * (2π‖ξ‖)^σ))`. -/
def dampedWaveVelSymbol (E : Type*) [NormedAddCommGroup E] (σ t : ℝ) (ξ : E) : ℝ :=
  Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ σ / 2) *
    (Real.cos (Real.sqrt 3 / 2 * t * (2 * Real.pi * ‖ξ‖) ^ σ) -
      (Real.sqrt 3)⁻¹ * Real.sin (Real.sqrt 3 / 2 * t * (2 * Real.pi * ‖ξ‖) ^ σ))

/-- Definitional formula for `dampedWaveVelSymbol`. -/
theorem dampedWaveVelSymbol_def (E : Type*) [NormedAddCommGroup E] (σ t : ℝ) (ξ : E) :
    dampedWaveVelSymbol E σ t ξ =
      Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ σ / 2) *
        (Real.cos (Real.sqrt 3 / 2 * t * (2 * Real.pi * ‖ξ‖) ^ σ) -
          (Real.sqrt 3)⁻¹ * Real.sin (Real.sqrt 3 / 2 * t * (2 * Real.pi * ‖ξ‖) ^ σ)) := by
  rfl

/-- At `t = 0`, the velocity symbol equals `1`. -/
@[simp]
theorem dampedWaveVelSymbol_zero (E : Type*) [NormedAddCommGroup E] (σ : ℝ) (ξ : E) :
    dampedWaveVelSymbol E σ 0 ξ = 1 := by
  simp [dampedWaveVelSymbol_def]

/-- Evenness in frequency of `dampedWaveVelSymbol`. -/
@[simp]
theorem dampedWaveVelSymbol_neg (E : Type*) [NormedAddCommGroup E] (σ t : ℝ) (ξ : E) :
    dampedWaveVelSymbol E σ t (-ξ) = dampedWaveVelSymbol E σ t ξ := by
  simp [dampedWaveVelSymbol_def]

/-- Exponential frequency bound for `dampedWavePosSymbol` when `0 ≤ t`. -/
theorem abs_dampedWavePosSymbol_le_exp {E : Type*} [NormedAddCommGroup E]
    {σ t : ℝ} (ht : 0 ≤ t) (ξ : E) :
    |dampedWavePosSymbol E σ t ξ| ≤ t * Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ σ / 2) := by
  rw [dampedWavePosSymbol_def, abs_mul, abs_mul, abs_of_nonneg ht,
    abs_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (mul_nonneg ht (Real.exp_pos _).le) (Real.abs_sinc_le_one _)

/-- Uniform pointwise bound `|dampedWavePosSymbol E σ t ξ| ≤ t` for `0 ≤ t`. -/
theorem abs_dampedWavePosSymbol_le {E : Type*} [NormedAddCommGroup E]
    {σ t : ℝ} (ht : 0 ≤ t) (ξ : E) : |dampedWavePosSymbol E σ t ξ| ≤ t := by
  refine (abs_dampedWavePosSymbol_le_exp ht ξ).trans ?_
  have h1 : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ σ := Real.rpow_nonneg (by positivity) σ
  exact mul_le_of_le_one_right ht (Real.exp_le_one_iff.mpr (by nlinarith))

private lemma rpow_mul_dampedWavePosSymbol_eq {E : Type*} [NormedAddCommGroup E]
    (σ t : ℝ) (ξ : E) :
    (2 * Real.pi * ‖ξ‖) ^ σ * dampedWavePosSymbol E σ t ξ =
      2 / Real.sqrt 3 * Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ σ / 2) *
        Real.sin (Real.sqrt 3 / 2 * t * (2 * Real.pi * ‖ξ‖) ^ σ) := by
  set a : ℝ := (2 * Real.pi * ‖ξ‖) ^ σ
  set y : ℝ := Real.sqrt 3 / 2 * t * a
  have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  by_cases hy : y = 0
  · have hta : t = 0 ∨ a = 0 := by
      rcases mul_eq_zero.mp hy with h1 | ha
      · exact Or.inl ((mul_eq_zero.mp h1).resolve_left (by positivity))
      · exact Or.inr ha
    rcases hta with ht0 | ha0
    · simp [dampedWavePosSymbol_def, a, y, ht0]
    · simp [dampedWavePosSymbol_def, a, y, ha0]
  · rw [dampedWavePosSymbol_def]
    change a * (t * Real.exp (-t * a / 2) * Real.sinc y) =
      2 / Real.sqrt 3 * Real.exp (-t * a / 2) * Real.sin y
    rw [Real.sinc_of_ne_zero hy]
    have ht : t ≠ 0 := fun ht0 ↦ hy (by simp [y, ht0])
    have ha : a ≠ 0 := fun ha0 ↦ hy (by simp [y, ha0])
    dsimp only [y]; field_simp [hsqrt3, ht, ha]

/-- Exponential frequency bound for `(2π‖ξ‖)^σ * dampedWavePosSymbol E σ t ξ`. -/
theorem abs_rpow_mul_dampedWavePosSymbol_le_exp {E : Type*} [NormedAddCommGroup E]
    (σ t : ℝ) (ξ : E) :
    |(2 * Real.pi * ‖ξ‖) ^ σ * dampedWavePosSymbol E σ t ξ| ≤
      2 / Real.sqrt 3 * Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ σ / 2) := by
  rw [rpow_mul_dampedWavePosSymbol_eq, abs_mul, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- Uniform pointwise bound `|(2π‖ξ‖)^σ * dampedWavePosSymbol E σ t ξ| ≤ 2 / √3` for `0 ≤ t`. -/
theorem abs_rpow_mul_dampedWavePosSymbol_le {E : Type*} [NormedAddCommGroup E]
    {σ t : ℝ} (ht : 0 ≤ t) (ξ : E) :
    |(2 * Real.pi * ‖ξ‖) ^ σ * dampedWavePosSymbol E σ t ξ| ≤ 2 / Real.sqrt 3 := by
  refine (abs_rpow_mul_dampedWavePosSymbol_le_exp σ t ξ).trans ?_
  have h1 : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ σ := Real.rpow_nonneg (by positivity) σ
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith))

/-- Exponential frequency bound for `dampedWaveVelSymbol`. -/
theorem abs_dampedWaveVelSymbol_le_exp {E : Type*} [NormedAddCommGroup E]
    (σ t : ℝ) (ξ : E) :
    |dampedWaveVelSymbol E σ t ξ| ≤
      (1 + (Real.sqrt 3)⁻¹) * Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ σ / 2) := by
  set y : ℝ := Real.sqrt 3 / 2 * t * (2 * Real.pi * ‖ξ‖) ^ σ
  have hinv_nn : 0 ≤ (Real.sqrt 3)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [dampedWaveVelSymbol_def, abs_mul, abs_of_nonneg (Real.exp_pos _).le, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  change |Real.cos y - (Real.sqrt 3)⁻¹ * Real.sin y| ≤ 1 + (Real.sqrt 3)⁻¹
  calc |Real.cos y - (Real.sqrt 3)⁻¹ * Real.sin y|
      ≤ |Real.cos y| + |(Real.sqrt 3)⁻¹ * Real.sin y| := abs_sub _ _
    _ = |Real.cos y| + (Real.sqrt 3)⁻¹ * |Real.sin y| := by
        rw [abs_mul, abs_of_nonneg hinv_nn]
    _ ≤ 1 + (Real.sqrt 3)⁻¹ * 1 :=
        add_le_add (Real.abs_cos_le_one y)
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one y) hinv_nn)
    _ = 1 + (Real.sqrt 3)⁻¹ := by ring

/-- Uniform pointwise bound `|dampedWaveVelSymbol E σ t ξ| ≤ 1 + (√3)⁻¹` for `0 ≤ t`. -/
theorem abs_dampedWaveVelSymbol_le {E : Type*} [NormedAddCommGroup E]
    {σ t : ℝ} (ht : 0 ≤ t) (ξ : E) :
    |dampedWaveVelSymbol E σ t ξ| ≤ 1 + (Real.sqrt 3)⁻¹ := by
  refine (abs_dampedWaveVelSymbol_le_exp σ t ξ).trans ?_
  have h1 : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ σ := Real.rpow_nonneg (by positivity) σ
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith))

end Symbols

/-! ### Private Continuity, Time-Derivative, and Real-Even Multiplier Helpers -/

section InternalHelpers

private lemma continuous_dampedWavePosSymbol {E : Type*} [NormedAddCommGroup E]
    {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : Continuous (dampedWavePosSymbol E σ t) := by
  unfold dampedWavePosSymbol
  have : Continuous fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ σ :=
    (continuous_const.mul continuous_norm).rpow_const fun _ ↦ Or.inr hσ.le
  fun_prop

private lemma continuous_dampedWaveVelSymbol {E : Type*} [NormedAddCommGroup E]
    {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : Continuous (dampedWaveVelSymbol E σ t) := by
  unfold dampedWaveVelSymbol
  have : Continuous fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ σ :=
    (continuous_const.mul continuous_norm).rpow_const fun _ ↦ Or.inr hσ.le
  fun_prop

private lemma hasDerivAt_dampedWavePosSymbol {E : Type*} [NormedAddCommGroup E]
    (σ t : ℝ) (ξ : E) :
    HasDerivAt (fun s : ℝ ↦ dampedWavePosSymbol E σ s ξ) (dampedWaveVelSymbol E σ t ξ) t := by
  set a : ℝ := (2 * Real.pi * ‖ξ‖) ^ σ
  by_cases ha : a = 0
  · have hpos : (fun s : ℝ ↦ dampedWavePosSymbol E σ s ξ) = fun s : ℝ ↦ s := by
      ext s; simp [dampedWavePosSymbol_def, a, ha]
    have hvel : dampedWaveVelSymbol E σ t ξ = 1 := by simp [dampedWaveVelSymbol_def, a, ha]
    rw [hpos, hvel]; exact hasDerivAt_id t
  · set b : ℝ := Real.sqrt 3 / 2 * a
    have hb : b ≠ 0 := mul_ne_zero (by positivity) ha
    have hpos : (fun s : ℝ ↦ dampedWavePosSymbol E σ s ξ) =
        fun s : ℝ ↦ b⁻¹ * Real.exp (-s * a / 2) * Real.sin (b * s) := by
      ext s; simp only [dampedWavePosSymbol_def]
      have harg : Real.sqrt 3 / 2 * s * a = b * s := by dsimp only [b]; ring
      change s * Real.exp (-s * a / 2) * Real.sinc (Real.sqrt 3 / 2 * s * a) = _; rw [harg]
      by_cases hs : s = 0
      · subst hs; simp
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hb hs)]; field_simp [hb, hs]
    rw [hpos]
    have hd1 : HasDerivAt (fun s : ℝ ↦ -s * a / 2) (-a / 2) t := by
      simpa using ((hasDerivAt_id t).neg.mul_const a).div_const (2 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ b * s) b t := by simpa using (hasDerivAt_id t).const_mul b
    convert ((hd1.exp.const_mul b⁻¹).mul hd2.sin) using 1
    simp only [dampedWaveVelSymbol_def]
    have harg : Real.sqrt 3 / 2 * t * a = b * t := by dsimp only [b]; ring
    change Real.exp (-t * a / 2) * (Real.cos (Real.sqrt 3 / 2 * t * a) -
      (Real.sqrt 3)⁻¹ * Real.sin (Real.sqrt 3 / 2 * t * a)) = _
    rw [harg]; dsimp only [b]
    field_simp [hb, ha, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']; ring

section RealEvenMultiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem negMeasPres :
    MeasurePreserving (LinearIsometryEquiv.neg ℝ (E := E))
      (volume : Measure E) (volume : Measure E) :=
  (LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving

private def negLp (g : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E) :=
  Lp.compMeasurePreserving (LinearIsometryEquiv.neg ℝ (E := E)) negMeasPres g

private def conjLp (g : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp g

private theorem coeFn_negLp (g : Lp ℂ 2 (volume : Measure E)) :
    (negLp g : E → ℂ) =ᵐ[volume] fun ξ ↦ g (-ξ) :=
  Lp.coeFn_compMeasurePreserving g negMeasPres

private theorem coeFn_conjLp (g : Lp ℂ 2 (volume : Measure E)) :
    (conjLp g : E → ℂ) =ᵐ[volume] fun ξ ↦ star (g ξ) := by
  filter_upwards [(Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp g] with ξ hξ
  simpa [conjLp, Complex.conjCLE_apply] using hξ

private theorem norm_ofReal_compLp {p : ℝ≥0∞} (f : Lp ℝ p (volume : Measure E)) :
    ‖Complex.ofRealCLM.compLp f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx; simp [hx]

private theorem lp_complex_norm_sq_eq_integral (g : Lp ℂ 2 (volume : Measure E)) :
    ‖g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
  change Complex.reCLM (∫ x : E, ⟪g x, g x⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [Complex.reCLM_apply, ← Complex.ofReal_pow]

private theorem integrable_fourier_norm_sq (g : Lp ℝ 2 (volume : Measure E)) :
    Integrable (fun ξ : E ↦
      ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
    (Lp.memLp (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 volume)).integrable_norm_rpow
      two_ne_zero ENNReal.ofNat_ne_top

private theorem negLp_fourier_ofReal (v : Lp ℝ 2 (volume : Measure E)) :
    negLp (𝓕 (Complex.ofRealCLM.compLp v)) = conjLp (𝓕 (Complex.ofRealCLM.compLp v)) := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hofReal : Continuous (Complex.ofRealCLM.compLpL 2 (volume : Measure E)) :=
    (Complex.ofRealCLM.compLpL 2 (volume : Measure E)).continuous
  refine congrFun (hdense.equalizer
    ((Lp.isometry_compMeasurePreserving (p := 2) negMeasPres).continuous.comp
      ((Lp.fourierTransformₗᵢ E ℂ).continuous.comp hofReal))
    (((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E)).continuous.comp
      ((Lp.fourierTransformₗᵢ E ℂ).continuous.comp hofReal))
    (funext fun φ ↦ ?_)) v
  change negLp (𝓕 (Complex.ofRealCLM.compLp (φ.toLp 2))) =
    conjLp (𝓕 (Complex.ofRealCLM.compLp (φ.toLp 2)))
  let φℂ : 𝓢(E, ℂ) := φ.postcompCLM Complex.ofRealCLM
  have hcomp : Complex.ofRealCLM.compLp (φ.toLp 2) = φℂ.toLp 2 := by
    refine Lp.ext ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (φ.toLp 2), φ.coeFn_toLp 2 volume,
      φℂ.coeFn_toLp 2 volume] with x h1 h2 h3; simp [φℂ, h1, h2, h3]
  rw [hcomp, SchwartzMap.toLp_fourier_eq]
  have hpt : ∀ ξ : E, (𝓕 φℂ) (-ξ) = star ((𝓕 φℂ) ξ) := fun ξ ↦ by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
    have hint : Integrable (fun x : E ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • φℂ x) volume :=
      (Real.fourierIntegral_convergent_iff ξ).mpr φℂ.integrable
    change _ = (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∫ x : E, 𝐞 (-⟪x, ξ⟫_ℝ) • φℂ x)
    rw [← (Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Circle.smul_def, smul_eq_mul,
      map_mul, ← Complex.star_def, Circle.star_addChar, inner_neg_right, neg_neg]
    have hreal : star (φℂ x) = φℂ x := by simp [φℂ]
    rw [hreal]
  refine Lp.ext ?_
  filter_upwards [coeFn_negLp ((𝓕 φℂ).toLp 2), coeFn_conjLp ((𝓕 φℂ).toLp 2),
    negMeasPres.quasiMeasurePreserving.ae_eq_comp ((𝓕 φℂ).coeFn_toLp 2 volume),
    (𝓕 φℂ).coeFn_toLp 2 volume] with ξ h1 h2 h3 h4
  have h3' : ((𝓕 φℂ).toLp 2) (-ξ) = (𝓕 φℂ) (-ξ) := h3
  rw [h1, h2, h3', h4, hpt]

private theorem conjLp_fourierInv (g : Lp ℂ 2 (volume : Measure E)) :
    conjLp (𝓕⁻ g) = 𝓕⁻ (conjLp (negLp g)) := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hconj : Continuous (conjLp (E := E)) :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E)).continuous
  refine congrFun (hdense.equalizer (hconj.comp (Lp.fourierTransformₗᵢ E ℂ).symm.continuous)
    ((Lp.fourierTransformₗᵢ E ℂ).symm.continuous.comp
      (hconj.comp (Lp.isometry_compMeasurePreserving (p := 2) negMeasPres).continuous))
    (funext fun φ ↦ ?_)) g
  change conjLp (𝓕⁻ (φ.toLp 2)) = 𝓕⁻ (conjLp (negLp (φ.toLp 2)))
  let ψ : 𝓢(E, ℂ) :=
    (φ.compCLMOfContinuousLinearEquiv ℝ
      (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv).postcompCLM
      (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hψ_lp : conjLp (negLp (φ.toLp 2)) = ψ.toLp 2 := by
    refine Lp.ext ?_
    filter_upwards [coeFn_conjLp (negLp (φ.toLp 2)), coeFn_negLp (φ.toLp 2),
      negMeasPres.quasiMeasurePreserving.ae_eq_comp (φ.coeFn_toLp 2 volume),
      ψ.coeFn_toLp 2 volume] with ξ h1 h2 h3 h4
    have h3' : (φ.toLp 2) (-ξ) = φ (-ξ) := h3; rw [h1, h2, h3', h4]; simp [ψ]
  have hpt : ∀ x : E, star ((𝓕⁻ φ) x) = (𝓕⁻ ψ) x := fun x ↦ by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq]
    have hint : Integrable (fun ξ : E ↦ 𝐞 ⟪ξ, x⟫_ℝ • φ ξ) volume := by
      simpa only [inner_neg_right, neg_neg] using
        (Real.fourierIntegral_convergent_iff (-x)).mpr φ.integrable
    change (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∫ ξ : E, 𝐞 ⟪ξ, x⟫_ℝ • φ ξ) = _
    rw [← (Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint,
      ← negMeasPres.integral_comp (LinearIsometryEquiv.neg ℝ).toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have hneg : (LinearIsometryEquiv.neg ℝ (E := E)) ξ = -ξ := rfl
    simp only [hneg, ψ, SchwartzMap.postcompCLM_apply, Function.comp_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, neg_neg, Complex.conjCLE_apply,
      Circle.smul_def, smul_eq_mul, map_mul, ← Complex.star_def, Circle.star_addChar,
      inner_neg_left]
  rw [hψ_lp, SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourierInv_eq]
  refine Lp.ext ?_
  filter_upwards [coeFn_conjLp ((𝓕⁻ φ).toLp 2), (𝓕⁻ φ).coeFn_toLp 2 volume,
    (𝓕⁻ ψ).coeFn_toLp 2 volume] with x h1 h2 h3; rw [h1, h2, h3, hpt]

private theorem memLp_realMul {m : E → ℝ} (hm_cont : Continuous m) {M : ℝ} (hm_bdd : ∀ ξ, |m ξ| ≤ M)
    (f : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun ξ : E ↦ (m ξ : ℝ) • f ξ) 2 volume := by
  refine ((Lp.memLp f).const_smul (max M 0)).mono
    (hm_cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)) (.of_forall fun ξ ↦ ?_)
  dsimp only [Pi.smul_apply]
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (le_max_right M 0)]
  exact mul_le_mul_of_nonneg_right ((hm_bdd ξ).trans (le_max_left M 0)) (norm_nonneg _)

private theorem ofReal_compLp_add (g₁ g₂ : Lp ℝ 2 (volume : Measure E)) :
    Complex.ofRealCLM.compLp (g₁ + g₂) =
      Complex.ofRealCLM.compLp g₁ + Complex.ofRealCLM.compLp g₂ :=
  (Complex.ofRealCLM.compLpL 2 (volume : Measure E)).map_add g₁ g₂

private theorem ofReal_compLp_sub (g₁ g₂ : Lp ℝ 2 (volume : Measure E)) :
    Complex.ofRealCLM.compLp (g₁ - g₂) =
      Complex.ofRealCLM.compLp g₁ - Complex.ofRealCLM.compLp g₂ :=
  (Complex.ofRealCLM.compLpL 2 (volume : Measure E)).map_sub g₁ g₂

private theorem ofReal_compLp_smul (c : ℝ) (g : Lp ℝ 2 (volume : Measure E)) :
    Complex.ofRealCLM.compLp (c • g) = (c : ℂ) • Complex.ofRealCLM.compLp g :=
  (Complex.ofRealCLM.compLpL 2 (volume : Measure E)).map_smul c g

private lemma realEvenMulLp_bound {m : E → ℝ} (hm_cont : Continuous m)
    {M : ℝ} (hM : 0 ≤ M) (hm_bdd : ∀ ξ, |m ξ| ≤ M)
    (g : Lp ℝ 2 (volume : Measure E)) :
    ‖(Complex.reCLM.compLpL 2 (volume : Measure E))
      (𝓕⁻ ((memLp_realMul hm_cont hm_bdd (𝓕 (Complex.ofRealCLM.compLp g))).toLp _))‖ ≤ M * ‖g‖ := by
  set F := (memLp_realMul hm_cont hm_bdd (𝓕 (Complex.ofRealCLM.compLp g))).toLp _
  have hre : ‖Complex.reCLM.compLp (𝓕⁻ F)‖ ≤ ‖𝓕⁻ F‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [Complex.reCLM.coeFn_compLp (𝓕⁻ F)] with x hx
    rw [hx, Complex.reCLM_apply]; exact Complex.abs_re_le_norm _
  have hF : ‖F‖ ≤ M * ‖g‖ := by
    rw [Lp.norm_def, ← norm_ofReal_compLp g, ← Lp.norm_fourier_eq, Lp.norm_def]
    have hmul : ENNReal.ofReal M *
        eLpNorm (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E))
          2 (volume : Measure E) =
        eLpNorm (M • fun ξ : E ↦
          ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖)
          2 (volume : Measure E) := by
      rw [eLpNorm_const_smul M, Real.eNorm_of_nonneg hM, eLpNorm_norm]
      exact Lp.aestronglyMeasurable _
    have hle : eLpNorm F 2 (volume : Measure E) ≤
        ENNReal.ofReal M *
          eLpNorm (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E))
            2 (volume : Measure E) := by
      rw [hmul, eLpNorm_congr_ae (memLp_realMul hm_cont hm_bdd _).coeFn_toLp]
      refine eLpNorm_mono_ae (memLp_realMul hm_cont hm_bdd _).aestronglyMeasurable
        (.of_forall fun ξ ↦ ?_)
      dsimp only [Pi.smul_apply, smul_eq_mul]
      rw [norm_smul, Real.norm_eq_abs,
        Real.norm_of_nonneg (mul_nonneg hM (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hm_bdd ξ) (norm_nonneg _)
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hto
  exact hre.trans (((Lp.fourierTransformₗᵢ E ℂ).symm.norm_map F).le.trans hF)

private def realEvenMulLp (m : E → ℝ) (hm_cont : Continuous m) (_hm_even : ∀ ξ, m (-ξ) = m ξ)
    {M : ℝ} (hM : 0 ≤ M) (hm_bdd : ∀ ξ, |m ξ| ≤ M) :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (Complex.reCLM.compLpL 2 (volume : Measure E))
        (𝓕⁻ ((memLp_realMul hm_cont hm_bdd (𝓕 (Complex.ofRealCLM.compLp g))).toLp _))
      map_add' := fun g₁ g₂ ↦ by
        have h1 : 𝓕 (Complex.ofRealCLM.compLp (g₁ + g₂)) =
            𝓕 (Complex.ofRealCLM.compLp g₁) + 𝓕 (Complex.ofRealCLM.compLp g₂) := by
          rw [ofReal_compLp_add, FourierTransform.fourier_add]
        have h2 : (memLp_realMul hm_cont hm_bdd (𝓕 (Complex.ofRealCLM.compLp (g₁ + g₂)))).toLp _ =
            (memLp_realMul hm_cont hm_bdd (𝓕 (Complex.ofRealCLM.compLp g₁))).toLp _ +
              (memLp_realMul hm_cont hm_bdd (𝓕 (Complex.ofRealCLM.compLp g₂))).toLp _ := by
          refine Lp.ext ?_
          filter_upwards [(memLp_realMul hm_cont hm_bdd _).coeFn_toLp,
            (memLp_realMul hm_cont hm_bdd _).coeFn_toLp,
            (memLp_realMul hm_cont hm_bdd _).coeFn_toLp,
            Lp.coeFn_add ((memLp_realMul hm_cont hm_bdd _).toLp _)
              ((memLp_realMul hm_cont hm_bdd _).toLp _),
            Lp.coeFn_add (𝓕 (Complex.ofRealCLM.compLp g₁)) (𝓕 (Complex.ofRealCLM.compLp g₂))]
            with ξ ha hb hc hd he
          rw [ha, hd, Pi.add_apply, hb, hc, h1, he, Pi.add_apply, smul_add]
        rw [h2, FourierTransform.fourierInv_add, map_add]
      map_smul' := fun c g ↦ by
        have h1 : 𝓕 (Complex.ofRealCLM.compLp (c • g)) =
            (c : ℂ) • 𝓕 (Complex.ofRealCLM.compLp g) := by
          rw [ofReal_compLp_smul, FourierTransform.fourier_smul]
        have h2 : (memLp_realMul hm_cont hm_bdd (𝓕 (Complex.ofRealCLM.compLp (c • g)))).toLp _ =
            (c : ℂ) • (memLp_realMul hm_cont hm_bdd (𝓕 (Complex.ofRealCLM.compLp g))).toLp _ := by
          refine Lp.ext ?_
          filter_upwards [(memLp_realMul hm_cont hm_bdd _).coeFn_toLp,
            (memLp_realMul hm_cont hm_bdd _).coeFn_toLp,
            Lp.coeFn_smul (c : ℂ) ((memLp_realMul hm_cont hm_bdd _).toLp _),
            Lp.coeFn_smul (c : ℂ) (𝓕 (Complex.ofRealCLM.compLp g))] with ξ ha hb hc hd
          rw [ha, hc, Pi.smul_apply, hb, h1, hd, Pi.smul_apply, smul_comm]
        rw [h2, FourierTransform.fourierInv_smul, Complex.coe_smul, map_smul]; rfl }
    M
    (realEvenMulLp_bound hm_cont hM hm_bdd)

private theorem ofReal_compLp_realEvenMulLp {m : E → ℝ} (hm_cont : Continuous m)
    (hm_even : ∀ ξ, m (-ξ) = m ξ) {M : ℝ} (hM : 0 ≤ M) (hm_bdd : ∀ ξ, |m ξ| ≤ M)
    (g : Lp ℝ 2 (volume : Measure E)) :
    Complex.ofRealCLM.compLp (realEvenMulLp m hm_cont hm_even hM hm_bdd g) =
      𝓕⁻ ((memLp_realMul hm_cont hm_bdd (𝓕 (Complex.ofRealCLM.compLp g))).toLp _) := by
  set F := (memLp_realMul hm_cont hm_bdd (𝓕 (Complex.ofRealCLM.compLp g))).toLp _
  have hsym : negLp F = conjLp F := by
    refine Lp.ext ?_
    filter_upwards [coeFn_negLp F, coeFn_conjLp F,
      negMeasPres.quasiMeasurePreserving.ae_eq_comp
        (memLp_realMul hm_cont hm_bdd (𝓕 (Complex.ofRealCLM.compLp g))).coeFn_toLp,
      (memLp_realMul hm_cont hm_bdd (𝓕 (Complex.ofRealCLM.compLp g))).coeFn_toLp,
      coeFn_negLp (𝓕 (Complex.ofRealCLM.compLp g)),
      coeFn_conjLp (𝓕 (Complex.ofRealCLM.compLp g)),
      Lp.ext_iff.mp (negLp_fourier_ofReal g)] with ξ h1 h2 h3 h4 h5 h6 h7
    have h3' : F (-ξ) = m (-ξ) • (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 volume) (-ξ) := h3
    rw [h1, h3', hm_even ξ, ← h5, h7, h6, h2, h4]
    simp only [Complex.real_smul, Complex.star_def, map_mul, Complex.conj_ofReal]
  have hcc : conjLp (conjLp F) = F := by
    refine Lp.ext ?_
    filter_upwards [coeFn_conjLp (conjLp F), coeFn_conjLp F] with ξ h1 h2; rw [h1, h2, star_star]
  have hinv : conjLp (𝓕⁻ F) = 𝓕⁻ F := by rw [conjLp_fourierInv, hsym, hcc]
  have him : ∀ᵐ x ∂(volume : Measure E), ((𝓕⁻ F : Lp ℂ 2 volume) x).im = 0 := by
    filter_upwards [coeFn_conjLp (𝓕⁻ F), Lp.ext_iff.mp hinv] with x h1 h2
    have h := congrArg Complex.im (by rw [← h1, h2] : star ((𝓕⁻ F : Lp ℂ 2 volume) x) = _)
    rw [Complex.star_def, Complex.conj_im] at h; linarith
  have hval : realEvenMulLp m hm_cont hm_even hM hm_bdd g =
      (Complex.reCLM.compLpL 2 (volume : Measure E)) (𝓕⁻ F) := rfl
  rw [hval]
  refine Lp.ext ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp
      ((Complex.reCLM.compLpL 2 (volume : Measure E)) (𝓕⁻ F)),
    Complex.reCLM.coeFn_compLp (𝓕⁻ F), him] with x h1 h2 h3
  change Complex.ofRealCLM.compLp
    ((Complex.reCLM.compLpL 2 (volume : Measure E)) (𝓕⁻ F)) x = (𝓕⁻ F : Lp ℂ 2 volume) x
  rw [h1, Complex.ofRealCLM_apply]
  change Complex.ofRealCLM (Complex.reCLM.compLp (𝓕⁻ F) x) = (𝓕⁻ F : Lp ℂ 2 volume) x
  rw [h2, Complex.reCLM_apply]; exact Complex.ext rfl h3.symm

private theorem fourier_realEvenMulLp {m : E → ℝ} (hm_cont : Continuous m)
    (hm_even : ∀ ξ, m (-ξ) = m ξ) {M : ℝ} (hM : 0 ≤ M) (hm_bdd : ∀ ξ, |m ξ| ≤ M)
    (g : Lp ℝ 2 (volume : Measure E)) :
    (𝓕 (Complex.ofRealCLM.compLp (realEvenMulLp m hm_cont hm_even hM hm_bdd g)) :
        Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ (m ξ : ℝ) • (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ := by
  rw [ofReal_compLp_realEvenMulLp, FourierTransform.fourier_fourierInv_eq]
  exact (memLp_realMul hm_cont hm_bdd (𝓕 (Complex.ofRealCLM.compLp g))).coeFn_toLp

private theorem norm_realEvenMulLp_le {m : E → ℝ} (hm_cont : Continuous m)
    (hm_even : ∀ ξ, m (-ξ) = m ξ) {M : ℝ} (hM : 0 ≤ M) (hm_bdd : ∀ ξ, |m ξ| ≤ M)
    (g : Lp ℝ 2 (volume : Measure E)) :
    ‖realEvenMulLp m hm_cont hm_even hM hm_bdd g‖ ≤ M * ‖g‖ := by
  refine (ContinuousLinearMap.le_opNorm (realEvenMulLp m hm_cont hm_even hM hm_bdd) g).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg g))
  dsimp only [realEvenMulLp]
  exact LinearMap.mkContinuous_norm_le _ hM (realEvenMulLp_bound hm_cont hM hm_bdd)

private theorem norm_linearComb_realEvenMulLp_sq_eq {m₁ m₂ m₃ : E → ℝ}
    (hm₁ : Continuous m₁) (he₁ : ∀ ξ, m₁ (-ξ) = m₁ ξ) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hb₁ : ∀ ξ, |m₁ ξ| ≤ M₁)
    (hm₂ : Continuous m₂) (he₂ : ∀ ξ, m₂ (-ξ) = m₂ ξ) {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hb₂ : ∀ ξ, |m₂ ξ| ≤ M₂)
    (hm₃ : Continuous m₃) (he₃ : ∀ ξ, m₃ (-ξ) = m₃ ξ) {M₃ : ℝ} (hM₃ : 0 ≤ M₃)
    (hb₃ : ∀ ξ, |m₃ ξ| ≤ M₃)
    (c : ℝ) (g : Lp ℝ 2 (volume : Measure E)) :
    ‖c • (realEvenMulLp m₁ hm₁ he₁ hM₁ hb₁ g - realEvenMulLp m₂ hm₂ he₂ hM₂ hb₂ g) -
        realEvenMulLp m₃ hm₃ he₃ hM₃ hb₃ g‖ ^ 2 =
      ∫ ξ : E, (c * (m₁ ξ - m₂ ξ) - m₃ ξ) ^ 2 *
        ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
  set u := c • (realEvenMulLp m₁ hm₁ he₁ hM₁ hb₁ g - realEvenMulLp m₂ hm₂ he₂ hM₂ hb₂ g) -
    realEvenMulLp m₃ hm₃ he₃ hM₃ hb₃ g
  have hfour : (𝓕 (Complex.ofRealCLM.compLp u) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ (c * (m₁ ξ - m₂ ξ) - m₃ ξ : ℝ) •
        (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ := by
    have hmap : 𝓕 (Complex.ofRealCLM.compLp u) =
        (c : ℂ) • (𝓕 (Complex.ofRealCLM.compLp (realEvenMulLp m₁ hm₁ he₁ hM₁ hb₁ g)) -
          𝓕 (Complex.ofRealCLM.compLp (realEvenMulLp m₂ hm₂ he₂ hM₂ hb₂ g))) -
        𝓕 (Complex.ofRealCLM.compLp (realEvenMulLp m₃ hm₃ he₃ hM₃ hb₃ g)) := by
      dsimp only [u]
      rw [ofReal_compLp_sub, ofReal_compLp_smul, ofReal_compLp_sub,
        sub_eq_add_neg, ← neg_one_smul ℂ,
        FourierTransform.fourier_add, FourierTransform.fourier_smul,
        FourierTransform.fourier_smul, sub_eq_add_neg, ← neg_one_smul ℂ,
        FourierTransform.fourier_add, FourierTransform.fourier_smul]
      simp only [neg_one_smul, ← sub_eq_add_neg]
    rw [hmap]
    filter_upwards [Lp.coeFn_sub
        ((c : ℂ) • (𝓕 (Complex.ofRealCLM.compLp (realEvenMulLp m₁ hm₁ he₁ hM₁ hb₁ g)) -
          𝓕 (Complex.ofRealCLM.compLp (realEvenMulLp m₂ hm₂ he₂ hM₂ hb₂ g))))
        (𝓕 (Complex.ofRealCLM.compLp (realEvenMulLp m₃ hm₃ he₃ hM₃ hb₃ g))),
      Lp.coeFn_smul (c : ℂ)
        (𝓕 (Complex.ofRealCLM.compLp (realEvenMulLp m₁ hm₁ he₁ hM₁ hb₁ g)) -
          𝓕 (Complex.ofRealCLM.compLp (realEvenMulLp m₂ hm₂ he₂ hM₂ hb₂ g))),
      Lp.coeFn_sub (𝓕 (Complex.ofRealCLM.compLp (realEvenMulLp m₁ hm₁ he₁ hM₁ hb₁ g)))
        (𝓕 (Complex.ofRealCLM.compLp (realEvenMulLp m₂ hm₂ he₂ hM₂ hb₂ g))),
      fourier_realEvenMulLp hm₁ he₁ hM₁ hb₁ g, fourier_realEvenMulLp hm₂ he₂ hM₂ hb₂ g,
      fourier_realEvenMulLp hm₃ he₃ hM₃ hb₃ g] with ξ ha hb hc h1 h2 h3
    rw [ha, Pi.sub_apply, hb, Pi.smul_apply, hc, Pi.sub_apply, h1, h2, h3]
    simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]; ring
  rw [← norm_ofReal_compLp u, ← Lp.norm_fourier_eq, lp_complex_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hfour] with ξ hξ; rw [hξ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem norm_sub_realEvenMulLp_sq_eq {m₁ m₂ : E → ℝ}
    (hm₁ : Continuous m₁) (he₁ : ∀ ξ, m₁ (-ξ) = m₁ ξ) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hb₁ : ∀ ξ, |m₁ ξ| ≤ M₁)
    (hm₂ : Continuous m₂) (he₂ : ∀ ξ, m₂ (-ξ) = m₂ ξ) {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hb₂ : ∀ ξ, |m₂ ξ| ≤ M₂)
    (g : Lp ℝ 2 (volume : Measure E)) :
    ‖realEvenMulLp m₁ hm₁ he₁ hM₁ hb₁ g - realEvenMulLp m₂ hm₂ he₂ hM₂ hb₂ g‖ ^ 2 =
      ∫ ξ : E, (m₁ ξ - m₂ ξ) ^ 2 *
        ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
  let zOp := realEvenMulLp (m := fun _ : E ↦ (0 : ℝ)) (M := (0 : ℝ))
    continuous_const (fun _ ↦ rfl) le_rfl (fun _ ↦ by simp)
  have h0 : zOp g = 0 := by
    have hfour : 𝓕 (Complex.ofRealCLM.compLp (zOp g)) = 0 := by
      refine Lp.ext ?_
      filter_upwards [fourier_realEvenMulLp (m := fun _ : E ↦ (0 : ℝ)) (M := (0 : ℝ))
        continuous_const (fun _ ↦ rfl) le_rfl (fun _ ↦ by simp) g,
        Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ h1 h2
      rw [h1, zero_smul, h2, Pi.zero_apply]
    have hn : ‖zOp g‖ = 0 := by
      rw [← norm_ofReal_compLp, ← Lp.norm_fourier_eq, hfour, norm_zero]
    exact norm_eq_zero.mp hn
  have hcomb := norm_linearComb_realEvenMulLp_sq_eq hm₁ he₁ hM₁ hb₁ hm₂ he₂ hM₂ hb₂
    (m₃ := fun _ : E ↦ (0 : ℝ)) (M₃ := (0 : ℝ))
    continuous_const (fun _ ↦ rfl) le_rfl (fun _ ↦ by simp) 1 g
  change ‖1 • (realEvenMulLp m₁ hm₁ he₁ hM₁ hb₁ g - realEvenMulLp m₂ hm₂ he₂ hM₂ hb₂ g) -
      zOp g‖ ^ 2 = _ at hcomb
  rw [one_smul, h0, sub_zero] at hcomb
  simpa using hcomb

private theorem tendsto_integral_sq_mul_fourier {l : Filter ℝ} [l.IsCountablyGenerated]
    {f : ℝ → E → ℝ} (B : ℝ)
    (hB : 0 ≤ B) (hf_cont : ∀ s, Continuous (f s))
    (hf_bdd : ∀ᶠ s in l, ∀ ξ : E, |f s ξ| ≤ B)
    (hf_lim : ∀ ξ : E, Tendsto (fun s ↦ f s ξ) l (𝓝 0))
    (g : Lp ℝ 2 (volume : Measure E)) :
    Tendsto (fun s ↦ ∫ ξ : E, (f s ξ) ^ 2 *
      ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) l (𝓝 0) := by
  have hint := integrable_fourier_norm_sq g
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ B ^ 2 * ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) _‖ ^ 2)
    (.of_forall fun s ↦ ((hf_cont s).pow 2).aestronglyMeasurable.mul hint.aestronglyMeasurable)
    (hf_bdd.mono fun s hs ↦ .of_forall fun ξ ↦ by
      simp only [Pi.mul_apply, Pi.pow_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by rw [abs_of_nonneg hB]; exact hs ξ)) (sq_nonneg _))
    (hint.const_mul _)
    (.of_forall fun ξ ↦ by
      have hsq : Tendsto (fun s ↦ (f s ξ) ^ 2) l (𝓝 0) := by
        simpa [zero_pow (by decide : 2 ≠ 0)] using (hf_lim ξ).pow 2
      simpa using hsq.mul_const
        (‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2))
  simpa using hdom

end RealEvenMultiplier

end InternalHelpers

/-! ### Position and Velocity Propagators -/

section Propagators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Linear position propagator `g ↦ u(t) ∈ RealFracSobolev E σ` (`0 < σ`, `0 ≤ t`) for the
structurally damped `σ`-evolution equation `u_{tt} + (-Δ)^σ u + (-Δ)^{σ/2} u_t = 0`,
`u(0) = 0`, `u_t(0) = g`, defined by `Re 𝓕⁻¹(dampedWavePosSymbol E σ t • 𝓕 g)`. -/
def dampedWaveProp {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t) :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] RealFracSobolev E σ :=
  let P := realEvenMulLp (dampedWavePosSymbol E σ t)
    (continuous_dampedWavePosSymbol hσ t) (dampedWavePosSymbol_neg E σ t) ht
    (abs_dampedWavePosSymbol_le ht)
  have hmem : ∀ g : Lp ℝ 2 (volume : Measure E),
      TemperedDistribution.MemSobolev σ 2
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (P g))) := by
    intro g
    rw [memSobolev_iff_memLp_rpow_smul_fourier hσ.le]
    have hpow_cont : Continuous fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ σ :=
      (continuous_const.mul continuous_norm).rpow_const fun _ ↦ Or.inr hσ.le
    refine ((Lp.memLp (𝓕 (Complex.ofRealCLM.compLp g))).const_smul (2 / Real.sqrt 3)).mono
      (hpow_cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [fourier_realEvenMulLp (continuous_dampedWavePosSymbol hσ t)
      (dampedWavePosSymbol_neg E σ t) ht (abs_dampedWavePosSymbol_le ht) g] with ξ hξ
    dsimp only [Pi.smul_apply]
    rw [hξ, smul_smul, norm_smul, Real.norm_eq_abs, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (abs_rpow_mul_dampedWavePosSymbol_le ht ξ) (norm_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨P g, hmem g⟩
      map_add' := fun g₁ g₂ ↦ RealFracSobolev.ext (map_add P g₁ g₂)
      map_smul' := fun c g ↦ RealFracSobolev.ext (map_smul P c g) }
    (2 / Real.sqrt 3 + t)
    (fun g ↦ by
      have hhalf : ‖fracLaplacianHalf hσ.le ⟨P g, hmem g⟩‖ ≤ (2 / Real.sqrt 3) * ‖g‖ := by
        have hg_eq : ‖g‖ =
            ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E))‖ := by
          rw [Lp.norm_fourier_eq, norm_ofReal_compLp]
        rw [norm_fracLaplacianHalf_eq, hg_eq, Lp.norm_def, Lp.norm_def]
        have hmul : ENNReal.ofReal (2 / Real.sqrt 3) *
            eLpNorm (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E))
              2 (volume : Measure E) =
            eLpNorm ((2 / Real.sqrt 3) • fun ξ : E ↦
              ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖)
              2 (volume : Measure E) := by
          rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity), eLpNorm_norm]
          exact Lp.aestronglyMeasurable _
        have hle : eLpNorm (⟨P g, hmem g⟩ : RealFracSobolev E σ).weightedFourier
            2 (volume : Measure E) ≤
            ENNReal.ofReal (2 / Real.sqrt 3) *
              eLpNorm (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E))
                2 (volume : Measure E) := by
          have hpow_cont : Continuous fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ σ :=
            (continuous_const.mul continuous_norm).rpow_const fun _ ↦ Or.inr hσ.le
          rw [hmul, eLpNorm_congr_ae (weightedFourier_ae hσ.le ⟨P g, hmem g⟩)]
          refine eLpNorm_mono_ae
            (hpow_cont.aestronglyMeasurable.smul
              (Lp.aestronglyMeasurable (⟨P g, hmem g⟩ : RealFracSobolev E σ).fourierLp)) ?_
          filter_upwards [fourier_realEvenMulLp (continuous_dampedWavePosSymbol hσ t)
            (dampedWavePosSymbol_neg E σ t) ht (abs_dampedWavePosSymbol_le ht) g] with ξ hξ
          rw [fourierLp_def]
          change ‖((2 * Real.pi * ‖ξ‖) ^ σ : ℝ) •
              (𝓕 (Complex.ofRealCLM.compLp (P g)) : Lp ℂ 2 volume) ξ‖ ≤ _
          dsimp only [Pi.smul_apply, smul_eq_mul]
          rw [hξ, smul_smul, norm_smul, Real.norm_eq_abs,
            Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right
            (abs_rpow_mul_dampedWavePosSymbol_le ht ξ) (norm_nonneg _)
        have hto := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hle
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hto
      have htoLp : ‖(⟨P g, hmem g⟩ : RealFracSobolev E σ).toLp‖ ≤ t * ‖g‖ :=
        norm_realEvenMulLp_le _ _ ht _ g
      have hsq : ‖(⟨P g, hmem g⟩ : RealFracSobolev E σ)‖ ^ 2 ≤
          ((2 / Real.sqrt 3 + t) * ‖g‖) ^ 2 := by
        rw [norm_sq_eq_fracLaplacianHalf_add_toLp hσ.le]
        have ha := norm_nonneg (fracLaplacianHalf hσ.le ⟨P g, hmem g⟩)
        have hb := norm_nonneg (⟨P g, hmem g⟩ : RealFracSobolev E σ).toLp
        nlinarith [sq_nonneg ((2 / Real.sqrt 3) * ‖g‖), sq_nonneg (t * ‖g‖),
          mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt 3) (norm_nonneg g),
          mul_nonneg ht (norm_nonneg g)]
      exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) (norm_nonneg g)))

/-- Linear velocity propagator `g ↦ u_t(t) ∈ Lp ℝ 2 volume` (`0 < σ`, `0 ≤ t`) for the
structurally damped `σ`-evolution equation `u_{tt} + (-Δ)^σ u + (-Δ)^{σ/2} u_t = 0`,
`u(0) = 0`, `u_t(0) = g`, defined by `Re 𝓕⁻¹(dampedWaveVelSymbol E σ t • 𝓕 g)`. -/
def dampedWavePropDt {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t) :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  realEvenMulLp (dampedWaveVelSymbol E σ t)
    (continuous_dampedWaveVelSymbol hσ t) (dampedWaveVelSymbol_neg E σ t) (by positivity)
    (abs_dampedWaveVelSymbol_le ht)

end Propagators

/-! ### Fourier Identities, Initial Conditions, Continuity, and Time Derivative -/

section EvolutionProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Almost-everywhere `L²` Fourier identity for `dampedWaveProp`:
`(dampedWaveProp hσ ht g).fourierLp ξ = dampedWavePosSymbol E σ t ξ • (𝓕 g) ξ`. -/
theorem fourierLp_dampedWaveProp {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t)
    (g : Lp ℝ 2 (volume : Measure E)) :
    ((dampedWaveProp hσ ht g).fourierLp : E → ℂ) =ᵐ[volume]
      fun ξ ↦ dampedWavePosSymbol E σ t ξ •
        (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ := by
  rw [fourierLp_def]
  exact fourier_realEvenMulLp (continuous_dampedWavePosSymbol hσ t)
    (dampedWavePosSymbol_neg E σ t) ht (abs_dampedWavePosSymbol_le ht) g

/-- Almost-everywhere `L²` Fourier identity for `fracLaplacianHalf hσ.le (dampedWaveProp hσ ht g)`:
`𝓕 ((-Δ)^{σ/2} u(t)) ξ = ((2π‖ξ‖)^σ * dampedWavePosSymbol E σ t ξ) • (𝓕 g) ξ`. -/
theorem fourier_fracLaplacianHalf_dampedWaveProp {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t)
    (g : Lp ℝ 2 (volume : Measure E)) :
    (𝓕 (Complex.ofRealCLM.compLp (fracLaplacianHalf hσ.le (dampedWaveProp hσ ht g))) :
        Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ ((2 * Real.pi * ‖ξ‖) ^ σ * dampedWavePosSymbol E σ t ξ) •
        (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ := by
  rw [fourier_fracLaplacianHalf]
  filter_upwards [weightedFourier_ae hσ.le (dampedWaveProp hσ ht g),
    fourierLp_dampedWaveProp hσ ht g] with ξ h1 h2
  rw [h1, h2, smul_smul]

/-- Almost-everywhere `L²` Fourier identity for `dampedWavePropDt`:
`𝓕 (u_t(t)) ξ = dampedWaveVelSymbol E σ t ξ • (𝓕 g) ξ`. -/
theorem fourier_dampedWavePropDt {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t)
    (g : Lp ℝ 2 (volume : Measure E)) :
    (𝓕 (Complex.ofRealCLM.compLp (dampedWavePropDt hσ ht g)) :
        Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ dampedWaveVelSymbol E σ t ξ •
        (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ :=
  fourier_realEvenMulLp (continuous_dampedWaveVelSymbol hσ t)
    (dampedWaveVelSymbol_neg E σ t) (by positivity) (abs_dampedWaveVelSymbol_le ht) g

/-- Initial displacement condition at `t = 0`: `dampedWaveProp hσ le_rfl g = 0`. -/
@[simp]
theorem dampedWaveProp_zero {σ : ℝ} (hσ : 0 < σ) (g : Lp ℝ 2 (volume : Measure E)) :
    dampedWaveProp hσ le_rfl g = 0 := by
  refine RealFracSobolev.ext (Lp.ext ?_)
  have hfour : (dampedWaveProp hσ le_rfl g).fourierLp = 0 := by
    refine Lp.ext ?_
    filter_upwards [fourierLp_dampedWaveProp hσ le_rfl g,
      Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ h1 h2
    rw [h1, dampedWavePosSymbol_zero, zero_smul, h2, Pi.zero_apply]
  have hnorm : ‖(dampedWaveProp hσ le_rfl g).toLp‖ = 0 := by
    rw [← norm_fourierLp, hfour, norm_zero]
  rw [norm_eq_zero.mp hnorm, toLp_zero]

/-- Initial velocity condition at `t = 0`: `dampedWavePropDt hσ le_rfl g = g`. -/
@[simp]
theorem dampedWavePropDt_zero {σ : ℝ} (hσ : 0 < σ) (g : Lp ℝ 2 (volume : Measure E)) :
    dampedWavePropDt hσ le_rfl g = g := by
  have hfour : 𝓕 (Complex.ofRealCLM.compLp (dampedWavePropDt hσ le_rfl g)) =
      𝓕 (Complex.ofRealCLM.compLp g) := by
    refine Lp.ext ?_
    filter_upwards [fourier_dampedWavePropDt hσ le_rfl g] with ξ h1
    rw [h1, dampedWaveVelSymbol_zero, one_smul]
  have hinj := (Lp.fourierTransformₗᵢ E ℂ).injective hfour
  refine Lp.ext ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (dampedWavePropDt hσ le_rfl g),
    Complex.ofRealCLM.coeFn_compLp g, Lp.ext_iff.mp hinj] with x h1 h2 h3
  simp only [Complex.ofRealCLM_apply] at h1 h2
  have hre := congrArg Complex.re (by rw [← h1, h3, h2] :
    ((dampedWavePropDt hσ le_rfl g x : ℝ) : ℂ) = ((g x : ℝ) : ℂ))
  simpa using hre

/-- Strong continuity of `t ↦ dampedWaveProp hσ ht g` in `RealFracSobolev E σ` on `Set.Ici 0`. -/
theorem continuousOn_dampedWaveProp {σ : ℝ} (hσ : 0 < σ) (g : Lp ℝ 2 (volume : Measure E)) :
    ContinuousOn (fun t : ℝ ↦ if ht : 0 ≤ t then dampedWaveProp hσ ht g else 0)
      (Set.Ici (0 : ℝ)) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have hpow_cont : Continuous fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ σ :=
    (continuous_const.mul continuous_norm).rpow_const fun _ ↦ Or.inr hσ.le
  have hnhds : Set.Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hlim₁ := tendsto_integral_sq_mul_fourier (l := 𝓝[Set.Ici 0] t₀)
    (f := fun t ξ ↦ (2 * Real.pi * ‖ξ‖) ^ σ *
      (dampedWavePosSymbol E σ t ξ - dampedWavePosSymbol E σ t₀ ξ))
    (4 / Real.sqrt 3) (by positivity)
    (fun t ↦ hpow_cont.mul ((continuous_dampedWavePosSymbol hσ t).sub
      (continuous_dampedWavePosSymbol hσ t₀)))
    (eventually_nhdsWithin_iff.mpr (Filter.eventually_of_mem hnhds fun t _ ht_nn ξ ↦ by
      calc |(2 * Real.pi * ‖ξ‖) ^ σ *
              (dampedWavePosSymbol E σ t ξ - dampedWavePosSymbol E σ t₀ ξ)|
          = |(2 * Real.pi * ‖ξ‖) ^ σ * dampedWavePosSymbol E σ t ξ -
              (2 * Real.pi * ‖ξ‖) ^ σ * dampedWavePosSymbol E σ t₀ ξ| := by ring_nf
        _ ≤ 2 / Real.sqrt 3 + 2 / Real.sqrt 3 :=
            (abs_sub _ _).trans (add_le_add (abs_rpow_mul_dampedWavePosSymbol_le ht_nn ξ)
              (abs_rpow_mul_dampedWavePosSymbol_le ht₀ ξ))
        _ = 4 / Real.sqrt 3 := by ring))
    (fun ξ ↦ by
      have hc : Continuous fun t : ℝ ↦ (2 * Real.pi * ‖ξ‖) ^ σ *
          (dampedWavePosSymbol E σ t ξ - dampedWavePosSymbol E σ t₀ ξ) := by
        unfold dampedWavePosSymbol; fun_prop
      have h0 : (2 * Real.pi * ‖ξ‖) ^ σ *
          (dampedWavePosSymbol E σ t₀ ξ - dampedWavePosSymbol E σ t₀ ξ) = 0 := by simp
      rw [← h0]; exact (hc.tendsto t₀).mono_left nhdsWithin_le_nhds) g
  have hlim₂ := tendsto_integral_sq_mul_fourier (l := 𝓝[Set.Ici 0] t₀)
    (f := fun t ξ ↦ dampedWavePosSymbol E σ t ξ - dampedWavePosSymbol E σ t₀ ξ)
    (t₀ + 1 + t₀) (by linarith [show (0 : ℝ) ≤ t₀ from ht₀])
    (fun t ↦ (continuous_dampedWavePosSymbol hσ t).sub (continuous_dampedWavePosSymbol hσ t₀))
    (eventually_nhdsWithin_iff.mpr (Filter.eventually_of_mem hnhds fun t ht ht_nn ξ ↦
      (abs_sub _ _).trans (by
        linarith [abs_dampedWavePosSymbol_le (σ := σ) ht_nn ξ,
          abs_dampedWavePosSymbol_le (σ := σ) ht₀ ξ, ht.2])))
    (fun ξ ↦ by
      have hc : Continuous fun t : ℝ ↦
          dampedWavePosSymbol E σ t ξ - dampedWavePosSymbol E σ t₀ ξ := by
        unfold dampedWavePosSymbol; fun_prop
      have h0 : dampedWavePosSymbol E σ t₀ ξ - dampedWavePosSymbol E σ t₀ ξ = 0 := by simp
      rw [← h0]; exact (hc.tendsto t₀).mono_left nhdsWithin_le_nhds) g
  have hev : ∀ᶠ t in 𝓝[Set.Ici 0] t₀,
      (∫ ξ : E, ((2 * Real.pi * ‖ξ‖) ^ σ *
        (dampedWavePosSymbol E σ t ξ - dampedWavePosSymbol E σ t₀ ξ)) ^ 2 *
        ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) +
      (∫ ξ : E, (dampedWavePosSymbol E σ t ξ - dampedWavePosSymbol E σ t₀ ξ) ^ 2 *
        ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) < ε ^ 2 := by
    have hsum := hlim₁.add hlim₂
    rw [zero_add] at hsum
    exact hsum.eventually (Iio_mem_nhds (sq_pos_of_pos hε))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_prop⟩ := hev
  have ht₀_nn : 0 ≤ t₀ := ht₀
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have ht_nn : 0 ≤ t := ht
  rw [dite_eq_left_of_eq_true (eq_true ht_nn),
    dite_eq_left_of_eq_true (eq_true ht₀_nn), dist_eq_norm]
  have hhalf_eq : ‖fracLaplacianHalf hσ.le
      (dampedWaveProp hσ ht_nn g - dampedWaveProp hσ ht₀_nn g)‖ ^ 2 =
      ∫ ξ : E, ((2 * Real.pi * ‖ξ‖) ^ σ *
        (dampedWavePosSymbol E σ t ξ - dampedWavePosSymbol E σ t₀ ξ)) ^ 2 *
        ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    have hfour_sub :
        (dampedWaveProp hσ ht_nn g - dampedWaveProp hσ ht₀_nn g).fourierLp =
          (dampedWaveProp hσ ht_nn g).fourierLp -
            (dampedWaveProp hσ ht₀_nn g).fourierLp := by
      rw [fourierLp_def, fourierLp_def, fourierLp_def, toLp_sub, ofReal_compLp_sub,
        sub_eq_add_neg, ← neg_one_smul ℂ,
        FourierTransform.fourier_add, FourierTransform.fourier_smul]
      simp only [neg_one_smul, ← sub_eq_add_neg]
    rw [norm_fracLaplacianHalf_eq, lp_complex_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [weightedFourier_ae hσ.le
        (dampedWaveProp hσ ht_nn g - dampedWaveProp hσ ht₀_nn g),
      Lp.coeFn_sub (dampedWaveProp hσ ht_nn g).fourierLp
        (dampedWaveProp hσ ht₀_nn g).fourierLp,
      fourierLp_dampedWaveProp hσ ht_nn g,
      fourierLp_dampedWaveProp hσ ht₀_nn g] with ξ hw hsub_f h1 h2
    rw [hw, hfour_sub, hsub_f, Pi.sub_apply, h1, h2]
    simp only [Complex.real_smul]
    have hsub : (((2 * Real.pi * ‖ξ‖) ^ σ : ℝ) : ℂ) *
          (((dampedWavePosSymbol E σ t ξ : ℝ) : ℂ) *
              (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 volume) ξ -
            ((dampedWavePosSymbol E σ t₀ ξ : ℝ) : ℂ) *
              (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 volume) ξ) =
        ((((2 * Real.pi * ‖ξ‖) ^ σ *
          (dampedWavePosSymbol E σ t ξ - dampedWavePosSymbol E σ t₀ ξ) : ℝ) : ℂ)) *
          (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 volume) ξ := by push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have htoLp_eq : ‖(dampedWaveProp hσ ht_nn g - dampedWaveProp hσ ht₀_nn g).toLp‖ ^ 2 =
      ∫ ξ : E, (dampedWavePosSymbol E σ t ξ - dampedWavePosSymbol E σ t₀ ξ) ^ 2 *
        ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    rw [toLp_sub]
    exact norm_sub_realEvenMulLp_sq_eq
      (continuous_dampedWavePosSymbol hσ t) (dampedWavePosSymbol_neg E σ t) ht_nn
      (abs_dampedWavePosSymbol_le ht_nn)
      (continuous_dampedWavePosSymbol hσ t₀) (dampedWavePosSymbol_neg E σ t₀) ht₀_nn
      (abs_dampedWavePosSymbol_le ht₀_nn) g
  have hsq : ‖dampedWaveProp hσ ht_nn g - dampedWaveProp hσ ht₀_nn g‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_eq_fracLaplacianHalf_add_toLp hσ.le, hhalf_eq, htoLp_eq]
    exact hδ_prop hdist ht
  nlinarith [norm_nonneg (dampedWaveProp hσ ht_nn g - dampedWaveProp hσ ht₀_nn g)]

/-- Strong continuity of `t ↦ dampedWavePropDt hσ ht g` in `Lp ℝ 2 volume` on `Set.Ici 0`. -/
theorem continuousOn_dampedWavePropDt {σ : ℝ} (hσ : 0 < σ) (g : Lp ℝ 2 (volume : Measure E)) :
    ContinuousOn (fun t : ℝ ↦ if ht : 0 ≤ t then dampedWavePropDt hσ ht g else 0)
      (Set.Ici (0 : ℝ)) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have hlim := tendsto_integral_sq_mul_fourier (l := 𝓝[Set.Ici 0] t₀)
    (f := fun t ξ ↦ dampedWaveVelSymbol E σ t ξ - dampedWaveVelSymbol E σ t₀ ξ)
    ((1 + (Real.sqrt 3)⁻¹) + (1 + (Real.sqrt 3)⁻¹)) (by positivity)
    (fun t ↦ (continuous_dampedWaveVelSymbol hσ t).sub (continuous_dampedWaveVelSymbol hσ t₀))
    (eventually_nhdsWithin_iff.mpr (.of_forall fun t ht_nn ξ ↦
      (abs_sub _ _).trans (add_le_add
        (abs_dampedWaveVelSymbol_le (σ := σ) ht_nn ξ)
        (abs_dampedWaveVelSymbol_le (σ := σ) ht₀ ξ))))
    (fun ξ ↦ by
      have hc : Continuous fun t : ℝ ↦
          dampedWaveVelSymbol E σ t ξ - dampedWaveVelSymbol E σ t₀ ξ := by
        unfold dampedWaveVelSymbol; fun_prop
      have h0 : dampedWaveVelSymbol E σ t₀ ξ - dampedWaveVelSymbol E σ t₀ ξ = 0 := by simp
      rw [← h0]; exact (hc.tendsto t₀).mono_left nhdsWithin_le_nhds) g
  have hev := hlim.eventually (Iio_mem_nhds (sq_pos_of_pos hε))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_prop⟩ := hev
  have ht₀_nn : 0 ≤ t₀ := ht₀
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have ht_nn : 0 ≤ t := ht
  rw [dite_eq_left_of_eq_true (eq_true ht_nn),
    dite_eq_left_of_eq_true (eq_true ht₀_nn), dist_eq_norm]
  have hsq : ‖dampedWavePropDt hσ ht_nn g - dampedWavePropDt hσ ht₀_nn g‖ ^ 2 < ε ^ 2 := by
    dsimp only [dampedWavePropDt]
    rw [norm_sub_realEvenMulLp_sq_eq (continuous_dampedWaveVelSymbol hσ t)
      (dampedWaveVelSymbol_neg E σ t) (by positivity) (abs_dampedWaveVelSymbol_le ht_nn)
      (continuous_dampedWaveVelSymbol hσ t₀) (dampedWaveVelSymbol_neg E σ t₀)
      (by positivity) (abs_dampedWaveVelSymbol_le ht₀_nn) g]
    exact hδ_prop hdist ht
  nlinarith [norm_nonneg (dampedWavePropDt hσ ht_nn g - dampedWavePropDt hσ ht₀_nn g)]

/-- Strong `L²` time-differentiability of `dampedWaveProp` on `Set.Ici 0`:
for every `0 ≤ t`, `s ↦ (dampedWaveProp hσ hs g).toLp` has derivative `dampedWavePropDt hσ ht g`
within `Set.Ici 0` at `t`. -/
theorem hasDerivWithinAt_dampedWaveProp_toLp {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t)
    (g : Lp ℝ 2 (volume : Measure E)) :
    HasDerivWithinAt
      (fun s : ℝ ↦ if hs : 0 ≤ s then (dampedWaveProp hσ hs g).toLp else 0)
      (dampedWavePropDt hσ ht g) (Set.Ici (0 : ℝ)) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hlim := tendsto_integral_sq_mul_fourier (l := 𝓝[Set.Ici (0 : ℝ) \ {t}] t)
    (f := fun s ξ ↦ (s - t)⁻¹ * (dampedWavePosSymbol E σ s ξ - dampedWavePosSymbol E σ t ξ) -
      dampedWaveVelSymbol E σ t ξ)
    ((1 + (Real.sqrt 3)⁻¹) + (1 + (Real.sqrt 3)⁻¹)) (by positivity)
    (fun s ↦ (continuous_const.mul ((continuous_dampedWavePosSymbol hσ s).sub
      (continuous_dampedWavePosSymbol hσ t))).sub (continuous_dampedWaveVelSymbol hσ t))
    (eventually_nhdsWithin_iff.mpr (.of_forall fun s hs_mem ξ ↦ by
      obtain ⟨hs_nn, hne⟩ := hs_mem
      have hne' : s ≠ t := hne
      have hslope_ex : ∃ c : ℝ, 0 ≤ c ∧
          (s - t)⁻¹ * (dampedWavePosSymbol E σ s ξ - dampedWavePosSymbol E σ t ξ) =
            dampedWaveVelSymbol E σ c ξ := by
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
            (fun r ↦ dampedWavePosSymbol E σ r ξ) (fun r ↦ dampedWaveVelSymbol E σ r ξ) hlt
            (fun r _ ↦ (hasDerivAt_dampedWavePosSymbol σ r ξ).continuousAt.continuousWithinAt)
            (fun r _ ↦ hasDerivAt_dampedWavePosSymbol σ r ξ)
          refine ⟨c, (show (0 : ℝ) ≤ s from hs_nn).trans hc_mem.1.le, ?_⟩
          rw [hc_eq, div_eq_inv_mul]
          have h1 : (s - t)⁻¹ = -((t - s)⁻¹) := by rw [← neg_sub t s, inv_neg]
          rw [h1]; ring
        · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
            (fun r ↦ dampedWavePosSymbol E σ r ξ) (fun r ↦ dampedWaveVelSymbol E σ r ξ) hgt
            (fun r _ ↦ (hasDerivAt_dampedWavePosSymbol σ r ξ).continuousAt.continuousWithinAt)
            (fun r _ ↦ hasDerivAt_dampedWavePosSymbol σ r ξ)
          refine ⟨c, ht.trans hc_mem.1.le, ?_⟩
          rw [hc_eq, div_eq_inv_mul]
      obtain ⟨c, hc_nn, hslope⟩ := hslope_ex
      rw [hslope]
      exact (abs_sub _ _).trans (add_le_add
        (abs_dampedWaveVelSymbol_le (σ := σ) hc_nn ξ)
        (abs_dampedWaveVelSymbol_le (σ := σ) ht ξ))))
    (fun ξ ↦ by
      have hd : Tendsto
          (fun x : ℝ ↦ x⁻¹ • (dampedWavePosSymbol E σ (t + x) ξ - dampedWavePosSymbol E σ t ξ) -
            dampedWaveVelSymbol E σ t ξ) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_sub_nhds_zero_iff.mpr (hasDerivAt_dampedWavePosSymbol σ t ξ).tendsto_slope_zero
      have hshift : Tendsto (fun s : ℝ ↦ s - t) (𝓝[Set.Ici (0 : ℝ) \ {t}] t) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hsub : Tendsto (fun s : ℝ ↦ s - t) (𝓝 t) (𝓝 (t - t)) :=
            (continuous_id.sub continuous_const).tendsto t
          rw [sub_self] at hsub; exact hsub.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_ne_zero.mpr hs.2
      refine (hd.comp hshift).congr fun s ↦ ?_
      simp only [Function.comp_apply, smul_eq_mul, add_sub_cancel]) g
  filter_upwards [hlim.eventually (Iio_mem_nhds (sq_pos_of_pos hε)), self_mem_nhdsWithin]
    with s hs_int hs_mem
  obtain ⟨hs_nn, _⟩ := hs_mem
  rw [slope_def_module, dite_eq_left_of_eq_true (eq_true (show 0 ≤ s from hs_nn)),
    dite_eq_left_of_eq_true (eq_true ht), dist_eq_norm]
  have hsq : ‖(s - t)⁻¹ • ((dampedWaveProp hσ hs_nn g).toLp - (dampedWaveProp hσ ht g).toLp) -
      dampedWavePropDt hσ ht g‖ ^ 2 < ε ^ 2 := by
    have hcomb := norm_linearComb_realEvenMulLp_sq_eq
      (continuous_dampedWavePosSymbol hσ s) (dampedWavePosSymbol_neg E σ s) hs_nn
      (abs_dampedWavePosSymbol_le hs_nn)
      (continuous_dampedWavePosSymbol hσ t) (dampedWavePosSymbol_neg E σ t) ht
      (abs_dampedWavePosSymbol_le ht)
      (continuous_dampedWaveVelSymbol hσ t) (dampedWaveVelSymbol_neg E σ t) (by positivity)
      (abs_dampedWaveVelSymbol_le ht) (s - t)⁻¹ g
    have heq : ‖(s - t)⁻¹ • ((dampedWaveProp hσ hs_nn g).toLp - (dampedWaveProp hσ ht g).toLp) -
        dampedWavePropDt hσ ht g‖ ^ 2 =
        ∫ ξ : E, ((s - t)⁻¹ * (dampedWavePosSymbol E σ s ξ - dampedWavePosSymbol E σ t ξ) -
          dampedWaveVelSymbol E σ t ξ) ^ 2 *
          ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
      simpa [dampedWaveProp, dampedWavePropDt] using hcomb
    rw [heq]; exact hs_int
  nlinarith [norm_nonneg ((s - t)⁻¹ •
    ((dampedWaveProp hσ hs_nn g).toLp - (dampedWaveProp hσ ht g).toLp) -
    dampedWavePropDt hσ ht g)]

end EvolutionProperties

end PaperLib.RealFracSobolev
