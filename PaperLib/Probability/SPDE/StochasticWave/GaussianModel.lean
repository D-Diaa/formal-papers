module

public import PaperLib.Analysis.PDE.RieszWave.Kernel
public import PaperLib.Analysis.PDE.WaveKirchhoff.Kernel
public import TauCeti.Probability.Distributions.Gaussian.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Gaussian Free-Wave Spatial Variance, Standard Deviation, and Density Regularity

This module formalizes the one-dimensional Gaussian marginal law of the linear 3D stochastic wave
equation with vanishing initial data and constant noise coefficient $\sigma = 1$ driven by a
spatially homogeneous noise whose spectral measure $\mu$ on $\mathbb{R}^3$ satisfies Dalang's
integrability condition `(H_1)` (`PaperLib.MeasureTheory.SatisfiesSpatialDalangCondition μ`):
$$\sigma_t^2(\mu) = \int_0^t \int_{\mathbb{R}^3} |\widehat{G}_s(\xi)|^2\,\mu(d\xi)\,ds,
\qquad p_t(y) = \frac{1}{\sqrt{2\pi}\,\sigma_t}\exp\!\left(-\frac{y^2}{2\sigma_t^2}\right).$$

## Main declarations

* `PaperLib.ProbabilityTheory.gaussianWaveSpatialVar`: instantaneous spectral variance
  `∫ ξ, PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2 ∂μ`, with `_def`/`_apply` API,
  nonnegativity, dominance bound under Dalang's condition, and global continuity in `s`.
* `PaperLib.ProbabilityTheory.gaussianWaveVariance`,
  `PaperLib.ProbabilityTheory.gaussianWaveStdDev`: integrated temporal variance
  `∫ s in 0..t, gaussianWaveSpatialVar μ s` and standard deviation `√(σ_t²)`, with monotonicity
  and Lipschitz bounds on bounded time intervals.
* `PaperLib.ProbabilityTheory.gaussianWaveDensity`: Gaussian density
  `(√(2π) * σ)⁻¹ * exp (-(y ^ 2) / (2 * σ ^ 2))`, `ContDiff ℝ n` smoothness for all `σ : ℝ`,
  exact bridge `gaussianWaveDensity_eq_gaussianPDFReal` to `ProbabilityTheory.gaussianPDFReal`, and
  the sharp uniform derivative/Lipschitz bound `abs_gaussianWaveDensity_sub_le`.
* `PaperLib.ProbabilityTheory.exists_pos_abs_gaussianWaveDensity_time_sub_le`,
  `PaperLib.ProbabilityTheory.exists_gaussianWaveDensity_time_lipschitz_of_dalang`: uniform-in-`y`
  time-Lipschitz continuity of the density on `[t₀, t₁]`.
* `PaperLib.ProbabilityTheory.gaussianWaveSpatialVar_rieszSpectralMeasure_pos`,
  `PaperLib.ProbabilityTheory.gaussianWaveStdDev_rieszSpectralMeasure_pos`,
  `PaperLib.ProbabilityTheory.exists_gaussianWaveDensity_time_lipschitz_rieszSpectralMeasure`:
  strict positivity and uniform time-Lipschitz regularity instantiated on
  `PaperLib.MeasureTheory.rieszSpectralMeasure β` for `0 < β < 2` and `0 < t₀ ≤ t₁`, alongside
  negative witnesses for `volume` and `σ = 0`.

## References

* R. C. Dalang, *Extending the Martingale Measure Stochastic Integral With Applications to
  Spatially Homogeneous S.P.D.E.'s*, Electron. J. Probab. **4** (1999), 1–29,
  DOI `10.1214/ejp.v4-43`.
* R. C. Dalang and M. Sanz-Solé, *Hölder-Sobolev regularity of the solution to the stochastic wave
  equation in dimension three*, Mem. Amer. Math. Soc. **199** (2009), DOI `10.1090/memo/0931`.
* J. B. Walsh, *An introduction to stochastic partial differential equations*, in École d'Été de
  Probabilités de Saint-Flour XIV-1984, Springer, 2006, pp. 265–439, DOI `10.1007/bfb0074920`.
* G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, Cambridge University
  Press, 2014, DOI `10.1017/cbo9781107295513`.
* R. Dalang, D. Khoshnevisan, C. Mueller, D. Nualart, and Y. Xiao, *A Minicourse on Stochastic
  Partial Differential Equations*, Springer, 2008, DOI `10.1007/978-3-540-85994-9`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology ContDiff

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### 1. Definitions and Basic API -/

/-- Instantaneous spatial spectral variance `∫ ξ, waveFundSolFourier s ξ ^ 2 ∂μ` at time lag `s`
for the linear 3D stochastic wave equation with spectral measure `μ`. -/
def gaussianWaveSpatialVar (μ : Measure (EuclideanSpace ℝ (Fin 3))) (s : ℝ) : ℝ :=
  ∫ ξ, PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2 ∂μ

/-- Definitional formula for `PaperLib.ProbabilityTheory.gaussianWaveSpatialVar`. -/
theorem gaussianWaveSpatialVar_def (μ : Measure (EuclideanSpace ℝ (Fin 3))) (s : ℝ) :
    gaussianWaveSpatialVar μ s =
      ∫ ξ, PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2 ∂μ := by rfl

/-- Evaluation lemma for `PaperLib.ProbabilityTheory.gaussianWaveSpatialVar`. -/
@[grind =]
theorem gaussianWaveSpatialVar_apply (μ : Measure (EuclideanSpace ℝ (Fin 3))) (s : ℝ) :
    gaussianWaveSpatialVar μ s =
      ∫ ξ, PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2 ∂μ := by rfl

/-- At `s = 0`, `gaussianWaveSpatialVar μ 0 = 0`. -/
@[simp, grind =]
theorem gaussianWaveSpatialVar_zero (μ : Measure (EuclideanSpace ℝ (Fin 3))) :
    gaussianWaveSpatialVar μ 0 = 0 := by
  simp [gaussianWaveSpatialVar_def]

/-- `gaussianWaveSpatialVar μ s` is nonnegative for every `μ` and `s`. -/
theorem gaussianWaveSpatialVar_nonneg (μ : Measure (EuclideanSpace ℝ (Fin 3))) (s : ℝ) :
    0 ≤ gaussianWaveSpatialVar μ s := by
  rw [gaussianWaveSpatialVar_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- `gaussianWaveSpatialVar μ` is an even function of the lag `s`. -/
@[simp, grind =]
theorem gaussianWaveSpatialVar_neg (μ : Measure (EuclideanSpace ℝ (Fin 3))) (s : ℝ) :
    gaussianWaveSpatialVar μ (-s) = gaussianWaveSpatialVar μ s := by
  simp only [gaussianWaveSpatialVar_def, PaperLib.MeasureTheory.waveFundSolFourier_eq_mul_sinc]
  congr 1
  ext ξ
  simp [Real.sinc_neg, mul_pow]

/-- Integrated temporal variance `σ_t^2 = ∫ s in 0..t, gaussianWaveSpatialVar μ s` for the linear
3D stochastic wave equation with spectral measure `μ`. -/
def gaussianWaveVariance (μ : Measure (EuclideanSpace ℝ (Fin 3))) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, gaussianWaveSpatialVar μ s

/-- Definitional formula for `PaperLib.ProbabilityTheory.gaussianWaveVariance`. -/
theorem gaussianWaveVariance_def (μ : Measure (EuclideanSpace ℝ (Fin 3))) (t : ℝ) :
    gaussianWaveVariance μ t = ∫ s in (0 : ℝ)..t, gaussianWaveSpatialVar μ s := by rfl

/-- Evaluation lemma for `PaperLib.ProbabilityTheory.gaussianWaveVariance`. -/
@[grind =]
theorem gaussianWaveVariance_apply (μ : Measure (EuclideanSpace ℝ (Fin 3))) (t : ℝ) :
    gaussianWaveVariance μ t = ∫ s in (0 : ℝ)..t, gaussianWaveSpatialVar μ s := by rfl

/-- At `t = 0`, `gaussianWaveVariance μ 0 = 0`. -/
@[simp, grind =]
theorem gaussianWaveVariance_zero (μ : Measure (EuclideanSpace ℝ (Fin 3))) :
    gaussianWaveVariance μ 0 = 0 := by
  simp [gaussianWaveVariance_def]

/-- For `0 ≤ t`, `gaussianWaveVariance μ t` is nonnegative. -/
theorem gaussianWaveVariance_nonneg (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gaussianWaveVariance μ t := by
  rw [gaussianWaveVariance_def]
  exact intervalIntegral.integral_nonneg ht fun s _ ↦ gaussianWaveSpatialVar_nonneg μ s

/-- Standard deviation `σ_t = √(gaussianWaveVariance μ t)` of the centered Gaussian solution at
time `t`. -/
def gaussianWaveStdDev (μ : Measure (EuclideanSpace ℝ (Fin 3))) (t : ℝ) : ℝ :=
  Real.sqrt (gaussianWaveVariance μ t)

/-- Definitional formula for `PaperLib.ProbabilityTheory.gaussianWaveStdDev`. -/
theorem gaussianWaveStdDev_def (μ : Measure (EuclideanSpace ℝ (Fin 3))) (t : ℝ) :
    gaussianWaveStdDev μ t = Real.sqrt (gaussianWaveVariance μ t) := by rfl

/-- Evaluation lemma for `PaperLib.ProbabilityTheory.gaussianWaveStdDev`. -/
@[grind =]
theorem gaussianWaveStdDev_apply (μ : Measure (EuclideanSpace ℝ (Fin 3))) (t : ℝ) :
    gaussianWaveStdDev μ t = Real.sqrt (gaussianWaveVariance μ t) := by rfl

/-- At `t = 0`, `gaussianWaveStdDev μ 0 = 0`. -/
@[simp, grind =]
theorem gaussianWaveStdDev_zero (μ : Measure (EuclideanSpace ℝ (Fin 3))) :
    gaussianWaveStdDev μ 0 = 0 := by
  simp [gaussianWaveStdDev_def]

/-- `gaussianWaveStdDev μ t` is always nonnegative. -/
theorem gaussianWaveStdDev_nonneg (μ : Measure (EuclideanSpace ℝ (Fin 3))) (t : ℝ) :
    0 ≤ gaussianWaveStdDev μ t :=
  Real.sqrt_nonneg _

/-- For `0 ≤ t`, `gaussianWaveStdDev μ t ^ 2 = gaussianWaveVariance μ t`. -/
theorem gaussianWaveStdDev_sq (μ : Measure (EuclideanSpace ℝ (Fin 3))) {t : ℝ} (ht : 0 ≤ t) :
    gaussianWaveStdDev μ t ^ 2 = gaussianWaveVariance μ t :=
  Real.sq_sqrt (gaussianWaveVariance_nonneg μ ht)

/-- Centered one-dimensional Gaussian probability density with standard deviation `σ`:
`(Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(y ^ 2) / (2 * σ ^ 2))`. At `σ = 0`, the totalized
denominator makes `gaussianWaveDensity 0 y = 0`. -/
def gaussianWaveDensity (σ y : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(y ^ 2) / (2 * σ ^ 2))

/-- Definitional formula for `PaperLib.ProbabilityTheory.gaussianWaveDensity`. -/
theorem gaussianWaveDensity_def (σ y : ℝ) :
    gaussianWaveDensity σ y =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(y ^ 2) / (2 * σ ^ 2)) := by rfl

/-- Evaluation lemma for `PaperLib.ProbabilityTheory.gaussianWaveDensity`. -/
@[grind =]
theorem gaussianWaveDensity_apply (σ y : ℝ) :
    gaussianWaveDensity σ y =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(y ^ 2) / (2 * σ ^ 2)) := by rfl

/-- At `σ = 0`, `gaussianWaveDensity 0 y = 0`. -/
@[simp, grind =]
theorem gaussianWaveDensity_zero_left (y : ℝ) : gaussianWaveDensity 0 y = 0 := by
  simp [gaussianWaveDensity_def]

/-- For `0 ≤ σ`, `gaussianWaveDensity σ y` is nonnegative. -/
theorem gaussianWaveDensity_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (y : ℝ) :
    0 ≤ gaussianWaveDensity σ y := by
  rw [gaussianWaveDensity_def]
  positivity

/-- For `0 < σ`, `gaussianWaveDensity σ y` is strictly positive. -/
theorem gaussianWaveDensity_pos {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    0 < gaussianWaveDensity σ y := by
  rw [gaussianWaveDensity_def]
  positivity

/-- `gaussianWaveDensity σ` is an even function of `y`. -/
@[simp, grind =]
theorem gaussianWaveDensity_neg (σ y : ℝ) :
    gaussianWaveDensity σ (-y) = gaussianWaveDensity σ y := by
  simp [gaussianWaveDensity_def]

/-- Bridge to Mathlib's `ProbabilityTheory.gaussianPDFReal`: for `0 ≤ σ`,
`gaussianWaveDensity σ y = gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y`. -/
theorem gaussianWaveDensity_eq_gaussianPDFReal {σ : ℝ} (hσ : 0 ≤ σ) (y : ℝ) :
    gaussianWaveDensity σ y = gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y := by
  rcases hσ.eq_or_lt with rfl | _hσpos
  · simp [gaussianPDFReal_zero_var]
  · rw [gaussianWaveDensity_def, gaussianPDFReal_def]
    simp only [sub_zero, Real.coe_toNNReal _ (sq_nonneg σ)]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_sq hσ]

/-- Smoothness of `gaussianWaveDensity σ` in the spatial variable `y` for all `σ : ℝ` and all
differentiability orders `n : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiff_gaussianWaveDensity (n : WithTop ℕ∞) (σ : ℝ) :
    ContDiff ℝ n (gaussianWaveDensity σ) := by
  have hfn : gaussianWaveDensity σ = fun y : ℝ ↦
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp ((-(2 * σ ^ 2)⁻¹) * y ^ 2) := by
    ext y
    rw [gaussianWaveDensity_def]
    congr 2
    ring
  rw [hfn]
  fun_prop

/-! ### 2. Spatial Kernel Domination and Regularity under Dalang's Condition -/

/-- Uniform Dalang domination bound for the squared 3D wave Fourier symbol:
`waveFundSolFourier s ξ ^ 2 ≤ (1 + s ^ 2) * (1 + ‖ξ‖ ^ 2)⁻¹` for all `s : ℝ` and
`ξ : EuclideanSpace ℝ (Fin 3)`. -/
theorem waveFundSolFourier_sq_le_one_add_sq_div (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2 ≤ (1 + s ^ 2) * (1 + ‖ξ‖ ^ 2)⁻¹ := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [PaperLib.MeasureTheory.waveFundSolFourier_zero_freq, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, inv_one, mul_one]
    linarith
  · have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
    have hsq := PaperLib.MeasureTheory.waveFundSolFourier_sq_le s hξ
    have hle1 : PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2 ≤ s ^ 2 :=
      hsq.trans (min_le_left _ _)
    have hle2 : PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2 ≤ (‖ξ‖ ^ 2)⁻¹ := by
      refine (hsq.trans (min_le_right _ _)).trans_eq ?_
      rw [Real.rpow_neg (norm_nonneg ξ), inv_inj]
      norm_cast
    have hmul :
        (1 + ‖ξ‖ ^ 2) * PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2 ≤ 1 + s ^ 2 := by
      have hξ2 : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
      calc
        (1 + ‖ξ‖ ^ 2) * PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2
            = 1 * PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2 +
                ‖ξ‖ ^ 2 * PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2 := by ring
        _ ≤ 1 * s ^ 2 + ‖ξ‖ ^ 2 * (‖ξ‖ ^ 2)⁻¹ :=
          add_le_add (by simpa using hle1) (mul_le_mul_of_nonneg_left hle2 (sq_nonneg _))
        _ = 1 + s ^ 2 := by rw [one_mul, mul_inv_cancel₀ hξ2]; ring
    exact (le_mul_inv_iff₀ hpos).mpr (by simpa [mul_comm] using hmul)

private lemma measurable_waveFundSolFourier_sq (s : ℝ) :
    Measurable fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2 := by
  have hcont : Continuous fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2 := by
    have heq :
        (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
          PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2) =
        fun ξ ↦ (s * Real.sinc (s * ‖ξ‖)) ^ 2 := by
      ext ξ
      rw [PaperLib.MeasureTheory.waveFundSolFourier_eq_mul_sinc]
    rw [heq]
    exact (continuous_const.mul
      (Real.continuous_sinc.comp (continuous_const.mul continuous_norm))).pow 2
  exact hcont.measurable

/-- Under the spatial Dalang condition `(H_1)`, `ξ ↦ waveFundSolFourier s ξ ^ 2` is `μ`-integrable
for every `s : ℝ`. -/
theorem integrable_waveFundSolFourier_sq_of_dalang {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    (hμ : PaperLib.MeasureTheory.SatisfiesSpatialDalangCondition μ) (s : ℝ) :
    Integrable (fun ξ ↦ PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2) μ := by
  rw [PaperLib.MeasureTheory.satisfiesSpatialDalangCondition_iff] at hμ
  refine (hμ.const_mul (1 + s ^ 2)).mono'
    (measurable_waveFundSolFourier_sq s).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact waveFundSolFourier_sq_le_one_add_sq_div s ξ

/-- Under the spatial Dalang condition `(H_1)`,
`gaussianWaveSpatialVar μ s ≤ (1 + s ^ 2) * ∫ ξ, (1 + ‖ξ‖ ^ 2)⁻¹ ∂μ`. -/
theorem gaussianWaveSpatialVar_le_of_dalang {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    (hμ : PaperLib.MeasureTheory.SatisfiesSpatialDalangCondition μ) (s : ℝ) :
    gaussianWaveSpatialVar μ s ≤ (1 + s ^ 2) * ∫ ξ, (1 + ‖ξ‖ ^ 2)⁻¹ ∂μ := by
  have hint := integrable_waveFundSolFourier_sq_of_dalang hμ s
  rw [PaperLib.MeasureTheory.satisfiesSpatialDalangCondition_iff] at hμ
  rw [gaussianWaveSpatialVar_def, ← integral_const_mul]
  exact integral_mono hint (hμ.const_mul (1 + s ^ 2)) (waveFundSolFourier_sq_le_one_add_sq_div s)

/-- Under the spatial Dalang condition `(H_1)`, `s ↦ gaussianWaveSpatialVar μ s` is globally
continuous on `ℝ`. -/
theorem continuous_gaussianWaveSpatialVar_of_dalang {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    (hμ : PaperLib.MeasureTheory.SatisfiesSpatialDalangCondition μ) :
    Continuous (gaussianWaveSpatialVar μ) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  have hμ_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖ξ‖ ^ 2)⁻¹) μ :=
    (PaperLib.MeasureTheory.satisfiesSpatialDalangCondition_iff μ).mp hμ
  have hcont_at : ContinuousWithinAt (gaussianWaveSpatialVar μ) (Metric.ball s₀ 1) s₀ := by
    refine MeasureTheory.continuousOn_of_dominated
      (F := fun s ξ ↦ PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2)
      (bound := fun ξ ↦ (1 + (|s₀| + 1) ^ 2) * (1 + ‖ξ‖ ^ 2)⁻¹) ?_ ?_
      (hμ_int.const_mul _) ?_ s₀ (Metric.mem_ball_self zero_lt_one)
    · exact fun s _ ↦ (measurable_waveFundSolFourier_sq s).aestronglyMeasurable
    · intro s hs
      filter_upwards with ξ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hss₀ : |s| ≤ |s₀| + 1 := by
        have hdist : |s - s₀| < 1 := by simpa [Real.dist_eq] using hs
        linarith [abs_sub_abs_le_abs_sub s s₀]
      have hsq : s ^ 2 ≤ (|s₀| + 1) ^ 2 := by
        rw [← sq_abs s]
        exact pow_le_pow_left₀ (abs_nonneg s) hss₀ 2
      exact (waveFundSolFourier_sq_le_one_add_sq_div s ξ).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · filter_upwards with ξ
      have heq : (fun s : ℝ ↦ PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2) =
          fun s ↦ (s * Real.sinc (s * ‖ξ‖)) ^ 2 := by
        ext s
        rw [PaperLib.MeasureTheory.waveFundSolFourier_eq_mul_sinc]
      rw [heq]
      exact ((continuous_id.mul (Real.continuous_sinc.comp
        (continuous_id.mul continuous_const))).pow 2).continuousOn
  exact hcont_at.continuousAt (Metric.ball_mem_nhds s₀ zero_lt_one)

/-- Under the spatial Dalang condition `(H_1)`, `gaussianWaveSpatialVar μ` is interval integrable
on every compact interval `[a, b]`. -/
theorem intervalIntegrable_gaussianWaveSpatialVar_of_dalang
    {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    (hμ : PaperLib.MeasureTheory.SatisfiesSpatialDalangCondition μ) (a b : ℝ) :
    IntervalIntegrable (gaussianWaveSpatialVar μ) volume a b :=
  (continuous_gaussianWaveSpatialVar_of_dalang hμ).intervalIntegrable a b

/-- Monotonicity of `gaussianWaveVariance μ t` for `t ≤ tbar` under Dalang's condition. -/
theorem gaussianWaveVariance_mono_of_dalang {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    (hμ : PaperLib.MeasureTheory.SatisfiesSpatialDalangCondition μ) {t tbar : ℝ}
    (htt : t ≤ tbar) :
    gaussianWaveVariance μ t ≤ gaussianWaveVariance μ tbar := by
  have hint := intervalIntegrable_gaussianWaveSpatialVar_of_dalang hμ
  rw [gaussianWaveVariance_def, gaussianWaveVariance_def,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t tbar)]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg htt fun s _ ↦ gaussianWaveSpatialVar_nonneg μ s)

/-- Monotonicity of `gaussianWaveStdDev μ t` for `t ≤ tbar` under Dalang's condition. -/
theorem gaussianWaveStdDev_mono_of_dalang {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    (hμ : PaperLib.MeasureTheory.SatisfiesSpatialDalangCondition μ) {t tbar : ℝ}
    (htt : t ≤ tbar) :
    gaussianWaveStdDev μ t ≤ gaussianWaveStdDev μ tbar :=
  Real.sqrt_le_sqrt (gaussianWaveVariance_mono_of_dalang hμ htt)

/-- Lipschitz bound on `gaussianWaveVariance μ` over `[0, t₁]` under Dalang's condition:
`|gaussianWaveVariance μ t - gaussianWaveVariance μ tbar| ≤`
`((1 + t₁ ^ 2) * ∫ ξ, (1 + ‖ξ‖ ^ 2)⁻¹ ∂μ) * |t - tbar|`. -/
theorem abs_gaussianWaveVariance_sub_le_of_dalang {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    (hμ : PaperLib.MeasureTheory.SatisfiesSpatialDalangCondition μ) {t₁ t tbar : ℝ}
    (ht : t ∈ Icc 0 t₁) (htbar : tbar ∈ Icc 0 t₁) :
    |gaussianWaveVariance μ t - gaussianWaveVariance μ tbar| ≤
      ((1 + t₁ ^ 2) * ∫ ξ, (1 + ‖ξ‖ ^ 2)⁻¹ ∂μ) * |t - tbar| := by
  set M := (1 + t₁ ^ 2) * ∫ ξ, (1 + ‖ξ‖ ^ 2)⁻¹ ∂μ
  have hdal_nn : 0 ≤ ∫ ξ : EuclideanSpace ℝ (Fin 3), (1 + ‖ξ‖ ^ 2)⁻¹ ∂μ :=
    integral_nonneg fun _ ↦ by positivity
  have hbound : ∀ s ∈ uIoc tbar t, ‖gaussianWaveSpatialVar μ s‖ ≤ M := by
    intro s hs
    rw [Real.norm_of_nonneg (gaussianWaveSpatialVar_nonneg μ s)]
    have hs_mem : s ∈ Icc 0 t₁ := (uIcc_subset_Icc htbar ht) (uIoc_subset_uIcc hs)
    have hsq : s ^ 2 ≤ t₁ ^ 2 := pow_le_pow_left₀ hs_mem.1 hs_mem.2 2
    exact (gaussianWaveSpatialVar_le_of_dalang hμ s).trans
      (mul_le_mul_of_nonneg_right (by linarith) hdal_nn)
  have hdiff : gaussianWaveVariance μ t - gaussianWaveVariance μ tbar =
      ∫ s in tbar..t, gaussianWaveSpatialVar μ s := by
    rw [gaussianWaveVariance_def, gaussianWaveVariance_def,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_gaussianWaveSpatialVar_of_dalang hμ 0 tbar)
        (intervalIntegrable_gaussianWaveSpatialVar_of_dalang hμ tbar t)]
    ring
  rw [hdiff, ← Real.norm_eq_abs]
  simpa [Real.dist_eq, abs_sub_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- Uniform Lipschitz bound on `gaussianWaveStdDev μ` on any positive-lower-bounded interval
`[t₀, t₁]` under Dalang's condition. -/
theorem abs_gaussianWaveStdDev_sub_le_of_dalang {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    (hμ : PaperLib.MeasureTheory.SatisfiesSpatialDalangCondition μ) {t₀ t₁ t tbar : ℝ}
    (ht₀ : 0 ≤ t₀) (hσ₀ : 0 < gaussianWaveStdDev μ t₀)
    (ht : t ∈ Icc t₀ t₁) (htbar : tbar ∈ Icc t₀ t₁) :
    |gaussianWaveStdDev μ t - gaussianWaveStdDev μ tbar| ≤
      ((1 + t₁ ^ 2) * ∫ ξ, (1 + ‖ξ‖ ^ 2)⁻¹ ∂μ) / (2 * gaussianWaveStdDev μ t₀) *
        |t - tbar| := by
  have ht_pos : gaussianWaveStdDev μ t₀ ≤ gaussianWaveStdDev μ t :=
    gaussianWaveStdDev_mono_of_dalang hμ ht.1
  have htbar_pos : gaussianWaveStdDev μ t₀ ≤ gaussianWaveStdDev μ tbar :=
    gaussianWaveStdDev_mono_of_dalang hμ htbar.1
  have hsum_pos : 2 * gaussianWaveStdDev μ t₀ ≤
      gaussianWaveStdDev μ t + gaussianWaveStdDev μ tbar := by linarith
  have hsum_strict : 0 < gaussianWaveStdDev μ t + gaussianWaveStdDev μ tbar := by linarith
  have hvar : |gaussianWaveVariance μ t - gaussianWaveVariance μ tbar| ≤
      ((1 + t₁ ^ 2) * ∫ ξ, (1 + ‖ξ‖ ^ 2)⁻¹ ∂μ) * |t - tbar| :=
    abs_gaussianWaveVariance_sub_le_of_dalang hμ ⟨ht₀.trans ht.1, ht.2⟩ ⟨ht₀.trans htbar.1, htbar.2⟩
  have hdiff_sq :
      (gaussianWaveStdDev μ t - gaussianWaveStdDev μ tbar) *
          (gaussianWaveStdDev μ t + gaussianWaveStdDev μ tbar) =
        gaussianWaveVariance μ t - gaussianWaveVariance μ tbar := by
    calc
      (gaussianWaveStdDev μ t - gaussianWaveStdDev μ tbar) *
          (gaussianWaveStdDev μ t + gaussianWaveStdDev μ tbar)
          = gaussianWaveStdDev μ t ^ 2 - gaussianWaveStdDev μ tbar ^ 2 := by ring
      _ = gaussianWaveVariance μ t - gaussianWaveVariance μ tbar := by
          rw [gaussianWaveStdDev_sq μ (ht₀.trans ht.1),
            gaussianWaveStdDev_sq μ (ht₀.trans htbar.1)]
  calc
    |gaussianWaveStdDev μ t - gaussianWaveStdDev μ tbar|
        = |gaussianWaveVariance μ t - gaussianWaveVariance μ tbar| /
            (gaussianWaveStdDev μ t + gaussianWaveStdDev μ tbar) := by
          rw [← hdiff_sq, abs_mul, abs_of_pos hsum_strict, mul_div_cancel_right₀ _ hsum_strict.ne']
    _ ≤ ((1 + t₁ ^ 2) * ∫ ξ, (1 + ‖ξ‖ ^ 2)⁻¹ ∂μ) * |t - tbar| /
          (2 * gaussianWaveStdDev μ t₀) :=
        div_le_div₀ (by positivity) hvar (by positivity) hsum_pos
    _ = ((1 + t₁ ^ 2) * ∫ ξ, (1 + ‖ξ‖ ^ 2)⁻¹ ∂μ) / (2 * gaussianWaveStdDev μ t₀) *
          |t - tbar| := by ring

/-! ### 3. Sharp Density Variation and Uniform Time-Lipschitz Bounds -/

private lemma abs_sub_one_mul_exp_neg_half_le_one {u : ℝ} (hu : 0 ≤ u) :
    |u - 1| * Real.exp (-(u / 2)) ≤ 1 := by
  rcases le_total u 1 with hu1 | hu1
  · rw [abs_of_nonpos (sub_nonpos.mpr hu1), neg_sub]
    have : 1 - u ≤ 1 := by linarith
    have h2 : Real.exp (-(u / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-(u / 2))]
  · rw [abs_of_nonneg (sub_nonneg.mpr hu1)]
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexpu : u / 2 ≤ Real.exp (u / 2 - 1) := by
      simpa using Real.add_one_le_exp (u / 2 - 1)
    have hprod : u ≤ Real.exp (u / 2) := by
      calc
        u = 2 * (u / 2) := by ring
        _ ≤ Real.exp 1 * Real.exp (u / 2 - 1) :=
          mul_le_mul hexp1 hexpu (by linarith) (Real.exp_pos 1).le
        _ = Real.exp (u / 2) := by rw [← Real.exp_add]; ring_nf
    calc
      (u - 1) * Real.exp (-(u / 2)) ≤ u * Real.exp (-(u / 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ ≤ Real.exp (u / 2) * Real.exp (-(u / 2)) :=
        mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma hasDerivAt_gaussianWaveDensity_sigma {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    HasDerivAt (fun s ↦ gaussianWaveDensity s y)
      ((Real.sqrt (2 * Real.pi) * σ ^ 2)⁻¹ * ((y / σ) ^ 2 - 1) *
        Real.exp (-((y / σ) ^ 2 / 2))) σ := by
  have hf1 : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (2 * Real.pi) * s)⁻¹)
      (-((Real.sqrt (2 * Real.pi))⁻¹ * σ ^ (-2 : ℤ))) σ := by
    have hinv := (hasDerivAt_id σ).inv hσ.ne'
    have hmul := hinv.const_mul (Real.sqrt (2 * Real.pi))⁻¹
    convert hmul using 1
    · ext s
      simp only [id_eq, Pi.inv_apply, mul_inv_rev, mul_comm]
    · simp only [id_eq, zpow_neg, zpow_two]
      ring
  have hf2_arg : HasDerivAt (fun s : ℝ ↦ -(y ^ 2) / (2 * s ^ 2)) (y ^ 2 / σ ^ 3) σ := by
    have hinv2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-(2 * σ) / (σ ^ 2) ^ 2) σ := by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * σ) σ := by
        simpa using (hasDerivAt_pow 2 σ)
      exact hpow.inv (pow_ne_zero 2 hσ.ne')
    have hmul := hinv2.const_mul (-(y ^ 2) / 2)
    convert hmul using 1
    · ext s; ring
    · field_simp [hσ.ne']
  have hf2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(y ^ 2) / (2 * s ^ 2)))
      (Real.exp (-(y ^ 2) / (2 * σ ^ 2)) * (y ^ 2 / σ ^ 3)) σ :=
    hf2_arg.exp
  have hprod := hf1.mul hf2
  convert hprod using 1
  · ext s; rfl
  · have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have harg : -(y ^ 2) / (2 * σ ^ 2) = -((y / σ) ^ 2 / 2) := by ring
    rw [harg]
    field_simp [hσ.ne', hpi]
    ring

/-- Sharp uniform-in-`y` Lipschitz estimate for `σ ↦ gaussianWaveDensity σ y` on `[σ₀, ∞)` for
any `σ₀ > 0`:
`|gaussianWaveDensity σ₁ y - gaussianWaveDensity σ₂ y| ≤`
`(Real.sqrt (2 * Real.pi) * σ₀ ^ 2)⁻¹ * |σ₁ - σ₂|`. -/
theorem abs_gaussianWaveDensity_sub_le {σ₀ σ₁ σ₂ : ℝ} (hσ₀ : 0 < σ₀)
    (hσ₁ : σ₀ ≤ σ₁) (hσ₂ : σ₀ ≤ σ₂) (y : ℝ) :
    |gaussianWaveDensity σ₁ y - gaussianWaveDensity σ₂ y| ≤
      (Real.sqrt (2 * Real.pi) * σ₀ ^ 2)⁻¹ * |σ₁ - σ₂| := by
  have hderiv : ∀ s ∈ Ici σ₀, HasDerivAt (fun r ↦ gaussianWaveDensity r y)
      ((Real.sqrt (2 * Real.pi) * s ^ 2)⁻¹ * ((y / s) ^ 2 - 1) *
        Real.exp (-((y / s) ^ 2 / 2))) s := fun s hs ↦
    hasDerivAt_gaussianWaveDensity_sigma (hσ₀.trans_le hs) y
  have hbound : ∀ s ∈ Ici σ₀,
      ‖(Real.sqrt (2 * Real.pi) * s ^ 2)⁻¹ * ((y / s) ^ 2 - 1) *
        Real.exp (-((y / s) ^ 2 / 2))‖ ≤ (Real.sqrt (2 * Real.pi) * σ₀ ^ 2)⁻¹ := by
    intro s hs
    have hs_pos : 0 < s := hσ₀.trans_le hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) (sq_pos_of_pos hs_pos))),
      abs_of_pos (Real.exp_pos _), mul_assoc]
    calc
      (Real.sqrt (2 * Real.pi) * s ^ 2)⁻¹ *
          (|(y / s) ^ 2 - 1| * Real.exp (-((y / s) ^ 2 / 2)))
          ≤ (Real.sqrt (2 * Real.pi) * σ₀ ^ 2)⁻¹ * 1 := by
            refine mul_le_mul ?_ (abs_sub_one_mul_exp_neg_half_le_one (sq_nonneg _))
              (by positivity) (by positivity)
            exact inv_anti₀ (by positivity)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ₀.le hs 2) (Real.sqrt_nonneg _))
      _ = (Real.sqrt (2 * Real.pi) * σ₀ ^ 2)⁻¹ := mul_one _
  have hmv := (convex_Ici σ₀).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hbound hσ₂ hσ₁
  simpa [Real.norm_eq_abs] using hmv

/-- General uniform-in-`y` time-Lipschitz regularity for `t ↦ gaussianWaveDensity (σ_t) y` on
`[t₀, t₁]` whenever `0 < gaussianWaveStdDev μ t₀` and Dalang's condition holds. -/
theorem exists_pos_abs_gaussianWaveDensity_time_sub_le
    {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    (hμ : PaperLib.MeasureTheory.SatisfiesSpatialDalangCondition μ) {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (hσ₀ : 0 < gaussianWaveStdDev μ t₀) :
    ∃ C > 0, ∀ t ∈ Icc t₀ t₁, ∀ tbar ∈ Icc t₀ t₁, ∀ y : ℝ,
      |gaussianWaveDensity (gaussianWaveStdDev μ t) y -
          gaussianWaveDensity (gaussianWaveStdDev μ tbar) y| ≤ C * |t - tbar| := by
  set σ₀ := gaussianWaveStdDev μ t₀
  set Lvar := (1 + t₁ ^ 2) * ∫ ξ : EuclideanSpace ℝ (Fin 3), (1 + ‖ξ‖ ^ 2)⁻¹ ∂μ
  set C := (Real.sqrt (2 * Real.pi) * σ₀ ^ 2)⁻¹ * (Lvar / (2 * σ₀)) + 1
  have : 0 ≤ ∫ ξ : EuclideanSpace ℝ (Fin 3), (1 + ‖ξ‖ ^ 2)⁻¹ ∂μ :=
    integral_nonneg fun _ ↦ by positivity
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun t ht tbar htbar y ↦ ?_⟩
  have hσ_t : σ₀ ≤ gaussianWaveStdDev μ t := gaussianWaveStdDev_mono_of_dalang hμ ht.1
  have hσ_tbar : σ₀ ≤ gaussianWaveStdDev μ tbar := gaussianWaveStdDev_mono_of_dalang hμ htbar.1
  calc
    |gaussianWaveDensity (gaussianWaveStdDev μ t) y -
        gaussianWaveDensity (gaussianWaveStdDev μ tbar) y|
        ≤ (Real.sqrt (2 * Real.pi) * σ₀ ^ 2)⁻¹ *
            |gaussianWaveStdDev μ t - gaussianWaveStdDev μ tbar| :=
          abs_gaussianWaveDensity_sub_le hσ₀ hσ_t hσ_tbar y
    _ ≤ (Real.sqrt (2 * Real.pi) * σ₀ ^ 2)⁻¹ * (Lvar / (2 * σ₀) * |t - tbar|) :=
        mul_le_mul_of_nonneg_left
          (abs_gaussianWaveStdDev_sub_le_of_dalang hμ ht₀ hσ₀ ht htbar) (by positivity)
    _ ≤ C * |t - tbar| := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by simp [C]) (abs_nonneg _)

/-- Specialization of `exists_pos_abs_gaussianWaveDensity_time_sub_le` stating uniform-in-`y`
time-Lipschitz continuity on `[t₀, t₁]` under
`PaperLib.MeasureTheory.SatisfiesSpatialDalangCondition μ` and `0 < gaussianWaveStdDev μ t₀` for
`0 < t₀` and any `t₁ : ℝ`. -/
theorem exists_gaussianWaveDensity_time_lipschitz_of_dalang
    {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    (hμ : PaperLib.MeasureTheory.SatisfiesSpatialDalangCondition μ) {t₀ t₁ : ℝ}
    (ht₀ : 0 < t₀) (hσ₀ : 0 < gaussianWaveStdDev μ t₀) :
    ∃ C > 0, ∀ t ∈ Icc t₀ t₁, ∀ tbar ∈ Icc t₀ t₁, ∀ y : ℝ,
      |gaussianWaveDensity (gaussianWaveStdDev μ t) y -
          gaussianWaveDensity (gaussianWaveStdDev μ tbar) y| ≤ C * |t - tbar| :=
  exists_pos_abs_gaussianWaveDensity_time_sub_le hμ ht₀.le hσ₀

/-! ### 4. Instantiation on the 3D Riesz Spectral Measure and Negative Witnesses -/

/-- Strict positivity of `gaussianWaveSpatialVar (rieszSpectralMeasure β) s` for `0 < β < 2` and
`0 < s`. -/
theorem gaussianWaveSpatialVar_rieszSpectralMeasure_pos {β s : ℝ}
    (hβ0 : 0 < β) (hβ2 : β < 2) (hs : 0 < s) :
    0 < gaussianWaveSpatialVar (PaperLib.MeasureTheory.rieszSpectralMeasure β) s := by
  have hdal :=
    PaperLib.MeasureTheory.satisfiesSpatialDalangCondition_rieszSpectralMeasure hβ0 hβ2
  have hint_sq := integrable_waveFundSolFourier_sq_of_dalang hdal s
  let g : ℝ → ℝ := fun ρ ↦ (s * Real.sinc (s * ρ)) ^ 2
  have hrad_eq : gaussianWaveSpatialVar (PaperLib.MeasureTheory.rieszSpectralMeasure β) s =
      ∫ ρ in Set.Ioi (0 : ℝ), PaperLib.MeasureTheory.radialRieszSpectralDensity β ρ * g ρ := by
    rw [gaussianWaveSpatialVar_def]
    have hrewrite :
        (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
          PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2) =
        fun ξ ↦ g ‖ξ‖ := by
      ext ξ
      simp [g, PaperLib.MeasureTheory.waveFundSolFourier_eq_mul_sinc]
    rw [hrewrite, PaperLib.MeasureTheory.integral_norm_comp_rieszSpectralMeasure β g]
  have hint_rad : IntegrableOn
      (fun ρ ↦ PaperLib.MeasureTheory.radialRieszSpectralDensity β ρ * g ρ) (Set.Ioi 0) := by
    rw [← PaperLib.MeasureTheory.integrable_norm_comp_rieszSpectralMeasure_iff]
    simpa [g, PaperLib.MeasureTheory.waveFundSolFourier_eq_mul_sinc] using hint_sq
  have hnn : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      0 ≤ PaperLib.MeasureTheory.radialRieszSpectralDensity β ρ * g ρ := fun ρ hρ ↦ by
    rw [PaperLib.MeasureTheory.radialRieszSpectralDensity_apply]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hρ.le _)) (sq_nonneg _)
  let a : ℝ := Real.pi / (4 * s)
  let b : ℝ := Real.pi / (2 * s)
  have ha_pos : 0 < a := by positivity
  have hab : a < b := by
    dsimp [a, b]
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  have hsub : Ioc a b ⊆ Set.Ioi (0 : ℝ) := fun ρ hρ ↦ ha_pos.trans hρ.1
  have hcont_rad : ContinuousOn
      (fun ρ ↦ PaperLib.MeasureTheory.radialRieszSpectralDensity β ρ * g ρ) (Icc a b) := by
    simp only [PaperLib.MeasureTheory.radialRieszSpectralDensity_apply]
    refine ContinuousOn.mul ?_ ?_
    · refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun ρ hρ ↦ ?_)
      exact Or.inl (ha_pos.trans_le hρ.1).ne'
    · exact ((continuous_const.mul (Real.continuous_sinc.comp
        (continuous_const.mul continuous_id))).pow 2).continuousOn
  have hpos_on : ∀ ρ ∈ Ioo a b,
      0 < PaperLib.MeasureTheory.radialRieszSpectralDensity β ρ * g ρ := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := ha_pos.trans hρ.1
    have hsρ_pos : 0 < s * ρ := mul_pos hs hρ_pos
    have hsρ_lt : s * ρ < Real.pi := by
      have h1 : s * ρ ≤ s * b := mul_le_mul_of_nonneg_left hρ.2.le hs.le
      have h2 : s * b = Real.pi / 2 := by
        dsimp [b]
        field_simp [hs.ne']
      linarith [Real.pi_pos]
    have hsinc_pos : 0 < Real.sinc (s * ρ) := by
      rw [Real.sinc_of_ne_zero hsρ_pos.ne']
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hsρ_pos hsρ_lt) hsρ_pos
    have hg_pos : 0 < g ρ := sq_pos_of_pos (mul_pos hs hsinc_pos)
    rw [PaperLib.MeasureTheory.radialRieszSpectralDensity_apply]
    exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hρ_pos _)) hg_pos
  have hint_sub_pos :
      0 < ∫ ρ in a..b, PaperLib.MeasureTheory.radialRieszSpectralDensity β ρ * g ρ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (hcont_rad.intervalIntegrable_of_Icc hab.le) hpos_on hab
  rw [intervalIntegral.integral_of_le hab.le] at hint_sub_pos
  have hle_tot : ∫ ρ in Ioc a b, PaperLib.MeasureTheory.radialRieszSpectralDensity β ρ * g ρ ≤
      ∫ ρ in Set.Ioi (0 : ℝ), PaperLib.MeasureTheory.radialRieszSpectralDensity β ρ * g ρ :=
    setIntegral_mono_set hint_rad
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnn))
      (Eventually.of_forall fun _ h ↦ hsub h)
  linarith

/-- Strict positivity of `gaussianWaveStdDev (rieszSpectralMeasure β) t₀` for `0 < β < 2` and
`0 < t₀`. -/
theorem gaussianWaveStdDev_rieszSpectralMeasure_pos {β t₀ : ℝ}
    (hβ0 : 0 < β) (hβ2 : β < 2) (ht₀ : 0 < t₀) :
    0 < gaussianWaveStdDev (PaperLib.MeasureTheory.rieszSpectralMeasure β) t₀ := by
  have hdal :=
    PaperLib.MeasureTheory.satisfiesSpatialDalangCondition_rieszSpectralMeasure hβ0 hβ2
  have hcont := continuous_gaussianWaveSpatialVar_of_dalang hdal
  have hint1 : IntervalIntegrable
      (gaussianWaveSpatialVar (PaperLib.MeasureTheory.rieszSpectralMeasure β))
      volume 0 (t₀ / 2) :=
    hcont.intervalIntegrable 0 (t₀ / 2)
  have hint2 : IntervalIntegrable
      (gaussianWaveSpatialVar (PaperLib.MeasureTheory.rieszSpectralMeasure β))
      volume (t₀ / 2) t₀ :=
    hcont.intervalIntegrable (t₀ / 2) t₀
  have h1_nn : 0 ≤ ∫ s in (0 : ℝ)..(t₀ / 2),
      gaussianWaveSpatialVar (PaperLib.MeasureTheory.rieszSpectralMeasure β) s :=
    intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ gaussianWaveSpatialVar_nonneg _ s
  have h2_pos : 0 < ∫ s in (t₀ / 2)..t₀,
      gaussianWaveSpatialVar (PaperLib.MeasureTheory.rieszSpectralMeasure β) s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hint2
      (fun s hs ↦ gaussianWaveSpatialVar_rieszSpectralMeasure_pos hβ0 hβ2 (by linarith [hs.1]))
      (by linarith)
  have hvar_pos :
      0 < gaussianWaveVariance (PaperLib.MeasureTheory.rieszSpectralMeasure β) t₀ := by
    rw [gaussianWaveVariance_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    linarith
  exact Real.sqrt_pos.mpr hvar_pos

/-- Uniform-in-`y` time-Lipschitz regularity of the Gaussian free-wave density for the 3D Riesz
spectral measure `PaperLib.MeasureTheory.rieszSpectralMeasure β` (`0 < β < 2`) on `[t₀, t₁]` for
`0 < t₀` and any `t₁ : ℝ`. -/
theorem exists_gaussianWaveDensity_time_lipschitz_rieszSpectralMeasure {β t₀ t₁ : ℝ}
    (hβ0 : 0 < β) (hβ2 : β < 2) (ht₀ : 0 < t₀) :
    ∃ C > 0, ∀ t ∈ Icc t₀ t₁, ∀ tbar ∈ Icc t₀ t₁, ∀ y : ℝ,
      |gaussianWaveDensity
          (gaussianWaveStdDev (PaperLib.MeasureTheory.rieszSpectralMeasure β) t) y -
        gaussianWaveDensity
          (gaussianWaveStdDev (PaperLib.MeasureTheory.rieszSpectralMeasure β) tbar) y| ≤
        C * |t - tbar| :=
  exists_gaussianWaveDensity_time_lipschitz_of_dalang
    (PaperLib.MeasureTheory.satisfiesSpatialDalangCondition_rieszSpectralMeasure hβ0 hβ2) ht₀
    (gaussianWaveStdDev_rieszSpectralMeasure_pos hβ0 hβ2 ht₀)

/-- Boundary witness at `t = 0`: `gaussianWaveStdDev μ 0 = 0`, so the totalized density evaluates
to `0` everywhere in `y`, explaining the `0 < t₀` guard. -/
theorem gaussianWaveDensity_gaussianWaveStdDev_zero
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (y : ℝ) :
    gaussianWaveDensity (gaussianWaveStdDev μ 0) y = 0 := by
  simp

/-- Negative witness: for unweighted 3D Lebesgue measure `volume` and any `s ≠ 0`, the squared
wave Fourier symbol `ξ ↦ waveFundSolFourier s ξ ^ 2` is not integrable. -/
theorem not_integrable_waveFundSolFourier_sq_volume {s : ℝ} (hs : s ≠ 0) :
    ¬ Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2) volume := by
  intro hint
  have hrewrite : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      PaperLib.MeasureTheory.waveFundSolFourier s ξ ^ 2) =
      fun ξ ↦ (fun ρ : ℝ ↦ (s * Real.sinc (s * ρ)) ^ 2) ‖ξ‖ := by
    ext ξ
    rw [PaperLib.MeasureTheory.waveFundSolFourier_eq_mul_sinc]
  rw [hrewrite, integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (f := fun ρ : ℝ ↦ (s * Real.sinc (s * ρ)) ^ 2)] at hint
  have hrad_eq : Set.EqOn
      (fun ρ : ℝ ↦ ρ ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) •
        (s * Real.sinc (s * ρ)) ^ 2)
      (fun ρ : ℝ ↦ Real.sin (|s| * ρ) ^ 2) (Set.Ioi 0) := by
    intro ρ hρ
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by
      rw [finrank_euclideanSpace_fin]
    have hsρ : s * ρ ≠ 0 := mul_ne_zero hs hρ.ne'
    dsimp only
    rw [hfin, smul_eq_mul, Real.sinc_of_ne_zero hsρ]
    have hsin : Real.sin (s * ρ) ^ 2 = Real.sin (|s| * ρ) ^ 2 := by
      rcases abs_choice s with h | h <;> simp [h, Real.sin_neg]
    rw [← hsin]
    field_simp [hsρ, hρ.ne']
  have hint_sin : IntegrableOn (fun ρ : ℝ ↦ Real.sin (|s| * ρ) ^ 2) (Set.Ioi 0) :=
    hint.congr_fun hrad_eq measurableSet_Ioi
  have hsabs : 0 < |s| := abs_pos.mpr hs
  let J : ℕ → Set ℝ := fun k ↦
    Set.Ioo ((k : ℝ) * (2 * Real.pi / |s|) + Real.pi / (4 * |s|))
      ((k : ℝ) * (2 * Real.pi / |s|) + 3 * Real.pi / (4 * |s|))
  have hJ_meas : ∀ k, MeasurableSet (J k) := fun _ ↦ measurableSet_Ioo
  have hJ_sub : ∀ k, J k ⊆ Set.Ioi (0 : ℝ) := fun k ρ hρ ↦ by
    have hk : 0 ≤ (k : ℝ) * (2 * Real.pi / |s|) := by positivity
    have hpi : 0 < Real.pi / (4 * |s|) := by positivity
    change 0 < ρ
    linarith [hρ.1]
  have hJ_disj : Pairwise (Function.onFun Disjoint J) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (Nat.not_lt.mp hlt) hmn.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro ρ hm hn
    have hm_le : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
    have hstep : 3 * Real.pi / (4 * |s|) ≤ 2 * Real.pi / |s| + Real.pi / (4 * |s|) := by
      have : 0 ≤ 6 * Real.pi / (4 * |s|) := by positivity
      have heq : 2 * Real.pi / |s| + Real.pi / (4 * |s|) - 3 * Real.pi / (4 * |s|) =
          6 * Real.pi / (4 * |s|) := by ring
      linarith
    have hup : (m : ℝ) * (2 * Real.pi / |s|) + 3 * Real.pi / (4 * |s|) ≤
        (n : ℝ) * (2 * Real.pi / |s|) + Real.pi / (4 * |s|) := by
      calc
        (m : ℝ) * (2 * Real.pi / |s|) + 3 * Real.pi / (4 * |s|)
            ≤ (m : ℝ) * (2 * Real.pi / |s|) + (2 * Real.pi / |s| + Real.pi / (4 * |s|)) := by
              linarith
        _ = ((m : ℝ) + 1) * (2 * Real.pi / |s|) + Real.pi / (4 * |s|) := by ring
        _ ≤ (n : ℝ) * (2 * Real.pi / |s|) + Real.pi / (4 * |s|) := by
              gcongr
    linarith [hm.2, hn.1]
  have hsin_lb : ∀ k (ρ : ℝ), ρ ∈ J k → (1 / 2 : ℝ) ≤ Real.sin (|s| * ρ) ^ 2 := by
    intro k ρ hρ
    set θ := |s| * ρ - (k : ℝ) * (2 * Real.pi)
    have hθ_lo : Real.pi / 4 < θ := by
      have h1 : (k : ℝ) * (2 * Real.pi) + Real.pi / 4 < |s| * ρ := by
        have := mul_lt_mul_of_pos_left hρ.1 hsabs
        convert this using 1
        field_simp [hsabs.ne']
      linarith
    have hθ_hi : θ < 3 * Real.pi / 4 := by
      have h1 : |s| * ρ < (k : ℝ) * (2 * Real.pi) + 3 * Real.pi / 4 := by
        have := mul_lt_mul_of_pos_left hρ.2 hsabs
        convert this using 1
        field_simp [hsabs.ne']
      linarith
    have hsin_eq : Real.sin (|s| * ρ) = Real.sin θ := by
      have harg : |s| * ρ = θ + (k : ℕ) * (2 * Real.pi) := by simp [θ]
      rw [harg, Real.sin_add_nat_mul_two_pi]
    rw [hsin_eq]
    have hle_pi2 : Real.sin (Real.pi / 4) ≤ Real.sin θ := by
      rcases le_total θ (Real.pi / 2) with hθ2 | hθ2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ2 hθ_lo.le
      · rw [← Real.sin_pi_sub θ]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith) (by linarith)
    have hsin_pos : 0 ≤ Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four]
      positivity
    calc
      (1 / 2 : ℝ) = Real.sin (Real.pi / 4) ^ 2 := by
        rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]
        norm_num
      _ ≤ Real.sin θ ^ 2 := pow_le_pow_left₀ hsin_pos hle_pi2 2
  let M : ℝ := ∫ ρ in Set.Ioi (0 : ℝ), Real.sin (|s| * ρ) ^ 2
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ((1 / 2 : ℝ) * (Real.pi / (2 * |s|))))
  have hU_sub : (⋃ k ∈ Finset.range N, J k) ⊆ Set.Ioi (0 : ℝ) :=
    Set.iUnion₂_subset fun k _ ↦ hJ_sub k
  have hsum_eq : ∑ k ∈ Finset.range N, ∫ ρ in J k, Real.sin (|s| * ρ) ^ 2 =
      ∫ ρ in (⋃ k ∈ Finset.range N, J k), Real.sin (|s| * ρ) ^ 2 := by
    rw [← MeasureTheory.integral_biUnion_finset (Finset.range N) (fun k _ ↦ hJ_meas k)
      (fun m _ n _ hmn ↦ hJ_disj hmn)
      (fun k _ ↦ hint_sin.mono_set (hJ_sub k))]
  have hsum_lb : (N : ℝ) * ((1 / 2 : ℝ) * (Real.pi / (2 * |s|))) ≤
      ∑ k ∈ Finset.range N, ∫ ρ in J k, Real.sin (|s| * ρ) ^ 2 := by
    have hterm : ∀ k ∈ Finset.range N,
        (1 / 2 : ℝ) * (Real.pi / (2 * |s|)) ≤ ∫ ρ in J k, Real.sin (|s| * ρ) ^ 2 := by
      intro k _
      have hlen : (k : ℝ) * (2 * Real.pi / |s|) + Real.pi / (4 * |s|) ≤
          (k : ℝ) * (2 * Real.pi / |s|) + 3 * Real.pi / (4 * |s|) := by
        have hpos : 0 ≤ Real.pi / (2 * |s|) := by positivity
        have heq : ((k : ℝ) * (2 * Real.pi / |s|) + 3 * Real.pi / (4 * |s|)) -
            ((k : ℝ) * (2 * Real.pi / |s|) + Real.pi / (4 * |s|)) = Real.pi / (2 * |s|) := by
          ring
        linarith
      have hvol : volume.real (J k) = Real.pi / (2 * |s|) := by
        simp only [J, Real.volume_real_Ioo]
        rw [max_eq_left (sub_nonneg.mpr hlen)]
        ring
      calc
        (1 / 2 : ℝ) * (Real.pi / (2 * |s|))
            = ∫ _ in J k, (1 / 2 : ℝ) := by rw [setIntegral_const, smul_eq_mul, hvol, mul_comm]
        _ ≤ ∫ ρ in J k, Real.sin (|s| * ρ) ^ 2 :=
            setIntegral_mono_on (integrableOn_const (hs := by simp [J]))
              (hint_sin.mono_set (hJ_sub k)) (hJ_meas k) (fun ρ hρ ↦ hsin_lb k ρ hρ)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_le_sum hterm
  have hle_M : ∫ ρ in (⋃ k ∈ Finset.range N, J k), Real.sin (|s| * ρ) ^ 2 ≤ M :=
    setIntegral_mono_set hint_sin
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ _ ↦ sq_nonneg _))
      (Eventually.of_forall fun _ h ↦ hU_sub h)
  have hlt : M < (N : ℝ) * ((1 / 2 : ℝ) * (Real.pi / (2 * |s|))) := by
    exact (div_lt_iff₀ (by positivity)).mp hN
  linarith

end PaperLib.ProbabilityTheory
