module

public import PaperLib.Analysis.FourierRestriction.StationaryPhase
public import PaperLib.Analysis.Interpolation.SteinInterpolation
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Analysis.FourierRestriction.SteinTomasConv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Analytic Family of Oscillatory Convolution Kernels for the Stein–Tomas Theorem

This module constructs the analytic family of Gaussian-damped graph oscillatory convolution kernels
and applies Stein complex interpolation (`TauCeti.steinInterpolation_clm_eLpNorm_le_of_expBoundary`)
to prove the exact endpoint and subcritical `TT*` convolution estimates for the Stein–Tomas
(Bak–Seeger) Fourier restriction theorem on `X = WithLp 2 (E × ℝ)`.

For a measurable phase `ϕ : E → ℝ` and integrable amplitude `a : E → ℂ`,
`graphFourierKernel ϕ a x = graphOscillatoryIntegral ϕ a ((2 * π) • x.fst) (2 * π * x.snd)`
is embedded in the analytic family
`steinTomasKernel k ϕ a w x = (1 - 2π i x_N)^{k/2 - (k+2) w / 2} * graphFourierKernel ϕ a x`
with Gaussian-damped regularization `steinTomasDampedKernel k ϕ a ε w x = e^{-ε ‖x‖²} K_w(x)`.
On `Re w = 0`, the decay `‖graphFourierKernel ϕ a x‖ ≤ C₀ (1 + 2π ‖x'‖ + 2π |x_N|)^{-k/2}` yields
a uniform-in-`ε` `L¹ → L^∞` bound with exponential vertical growth; on `Re w = 1`, the Laplace–Gamma
representation and Gaussian convolution smoothing yield a uniform-in-`ε` `L² → L²` bound via
Plancherel. Sending `ε → 0⁺` via Fatou's lemma yields the unregularized `L^p → L^{p'}` convolution
bound for all `1 ≤ p ≤ 2(k + 2)/(k + 4)` with explicit constants depending only on `k`, `C₀`, `A₀`,
and `p`.

## Main declarations

* `Microlocal.steinTomasExponent`, `Microlocal.steinTomasExponent_def`,
  `Microlocal.steinTomasExponent_zero`, `Microlocal.one_le_steinTomasExponent`,
  `Microlocal.one_lt_steinTomasExponent`, `Microlocal.steinTomasExponent_lt_two`,
  `Microlocal.steinTomasExponent_ne_top`
* `Microlocal.graphFourierKernel`, `Microlocal.graphFourierKernel_def`,
  `Microlocal.graphFourierKernel_zero`, `Microlocal.graphFourierKernel_zero_pt`,
  `Microlocal.graphFourierKernel_const_smul`, `Microlocal.continuous_graphFourierKernel`
* `Microlocal.steinTomasKernel`, `Microlocal.steinTomasKernel_def`,
  `Microlocal.steinTomasKernel_zero`, `Microlocal.steinTomasKernel_zero_pt`,
  `Microlocal.steinTomasKernel_const_smul`, `Microlocal.steinTomasKernel_zero_zero`,
  `Microlocal.steinTomasKernel_endpoint`
* `Microlocal.steinTomasDampedKernel`, `Microlocal.steinTomasDampedKernel_def`,
  `Microlocal.steinTomasDampedKernel_zero_eps`, `Microlocal.steinTomasDampedKernel_zero`,
  `Microlocal.steinTomasDampedKernel_zero_pt`, `Microlocal.steinTomasDampedKernel_const_smul`
* `Microlocal.steinTomasEndpointConst`, `Microlocal.steinTomasEndpointConst_zero_left`,
  `Microlocal.steinTomasEndpointConst_zero_right`, `Microlocal.steinTomasEndpointConst_nonneg`,
  `Microlocal.steinTomasEndpointConst_pos`
* `Microlocal.eLpNorm_graphFourierKernel_conv_le_endpoint`
* `Microlocal.exists_eLpNorm_graphFourierKernel_conv_le`
-/

@[expose] public section

namespace Microlocal

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open scoped Convolution ENNReal FourierTransform InnerProductSpace NNReal Real Topology

section SteinTomasAnalyticFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The critical Stein–Tomas exponent `2 * (k + 2) / (k + 4)` in `ℝ≥0∞` for a hypersurface with
`k` nonzero principal curvatures. -/
noncomputable def steinTomasExponent (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (k + 2 : ℝ) / (k + 4 : ℝ))

/-- Definitional expansion of `steinTomasExponent`. -/
theorem steinTomasExponent_def (k : ℕ) :
    steinTomasExponent k = ENNReal.ofReal (2 * (k + 2 : ℝ) / (k + 4 : ℝ)) := rfl

/-- At `k = 0`, the critical Stein–Tomas exponent equals `1`. -/
@[simp]
theorem steinTomasExponent_zero : steinTomasExponent 0 = 1 := by
  rw [steinTomasExponent_def]; norm_num

/-- `1 ≤ steinTomasExponent k` for every `k : ℕ`. -/
theorem one_le_steinTomasExponent (k : ℕ) : 1 ≤ steinTomasExponent k := by
  rw [steinTomasExponent_def, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_le_div (by positivity)]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- `steinTomasExponent k < 2` for every `k : ℕ`. -/
theorem steinTomasExponent_lt_two (k : ℕ) : steinTomasExponent k < 2 := by
  rw [steinTomasExponent_def, ← ENNReal.ofReal_ofNat 2]
  refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ?_
  rw [div_lt_iff₀ (by positivity)]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- `steinTomasExponent k ≠ ∞` for every `k : ℕ`. -/
theorem steinTomasExponent_ne_top (k : ℕ) : steinTomasExponent k ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-- `1 < steinTomasExponent k` whenever `1 ≤ k`. -/
theorem one_lt_steinTomasExponent {k : ℕ} (hk : 1 ≤ k) : 1 < steinTomasExponent k := by
  rw [steinTomasExponent_def, ← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
  rw [one_lt_div (by positivity)]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- Fourier-normalized graph oscillatory convolution kernel on `WithLp 2 (E × ℝ)`:
`graphFourierKernel ϕ a x = ∫ y : E, exp (2π i (⟪x.fst, y⟫ + x.snd * ϕ y)) * a y`. -/
noncomputable def graphFourierKernel (ϕ : E → ℝ) (a : E → ℂ) (x : WithLp 2 (E × ℝ)) : ℂ :=
  graphOscillatoryIntegral ϕ a ((2 * π) • x.fst) (2 * π * x.snd)

/-- Definitional expansion of `graphFourierKernel` as a Bochner integral. -/
theorem graphFourierKernel_def (ϕ : E → ℝ) (a : E → ℂ) (x : WithLp 2 (E × ℝ)) :
    graphFourierKernel ϕ a x =
      ∫ y : E,
        Complex.exp (Complex.I * ((2 * π * (⟪x.fst, y⟫_ℝ + x.snd * ϕ y) : ℝ) : ℂ)) * a y := by
  rw [graphFourierKernel, graphOscillatoryIntegral_def]
  simp only [real_inner_smul_left]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2; push_cast; ring

/-- `graphFourierKernel` vanishes identically when the amplitude is zero. -/
@[simp]
theorem graphFourierKernel_zero (ϕ : E → ℝ) (x : WithLp 2 (E × ℝ)) :
    graphFourierKernel ϕ 0 x = 0 := by
  simp [graphFourierKernel]

/-- Evaluating `graphFourierKernel` at `0` integrates the amplitude. -/
@[simp]
theorem graphFourierKernel_zero_pt (ϕ : E → ℝ) (a : E → ℂ) :
    graphFourierKernel ϕ a 0 = ∫ y : E, a y := by
  simp [graphFourierKernel]

/-- Complex scalar homogeneity of `graphFourierKernel` in the amplitude. -/
@[simp]
theorem graphFourierKernel_const_smul (ϕ : E → ℝ) (c : ℂ) (a : E → ℂ) (x : WithLp 2 (E × ℝ)) :
    graphFourierKernel ϕ (c • a) x = c * graphFourierKernel ϕ a x := by
  simp [graphFourierKernel]

/-- Continuity of `graphFourierKernel ϕ a` for measurable `ϕ` and integrable `a`. -/
theorem continuous_graphFourierKernel {ϕ : E → ℝ} (hϕ : Measurable ϕ) {a : E → ℂ}
    (ha : Integrable a volume) : Continuous (graphFourierKernel ϕ a) := by
  simp_rw [funext (graphFourierKernel_def ϕ a)]
  refine continuous_of_dominated (bound := fun y : E ↦ ‖a y‖) ?_ ?_ ha.norm ?_
  · intro x
    have hph : Measurable (fun y : E ↦ 2 * π * (⟪x.fst, y⟫_ℝ + x.snd * ϕ y)) :=
      measurable_const.mul
        ((continuous_const.inner continuous_id).measurable.add (measurable_const.mul hϕ))
    have hexp : Measurable
        (fun y : E ↦ Complex.exp (Complex.I * ((2 * π * (⟪x.fst, y⟫_ℝ + x.snd * ϕ y) : ℝ) : ℂ))) :=
      Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp hph))
    exact hexp.aestronglyMeasurable.mul ha.aestronglyMeasurable
  · intro x
    filter_upwards with y
    rw [norm_mul, show Complex.I * ((2 * π * (⟪x.fst, y⟫_ℝ + x.snd * ϕ y) : ℝ) : ℂ) =
      ((2 * π * (⟪x.fst, y⟫_ℝ + x.snd * ϕ y) : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  · filter_upwards with y
    have hcont : Continuous (fun x : WithLp 2 (E × ℝ) ↦
        2 * π * (⟪x.fst, y⟫_ℝ + x.snd * ϕ y)) :=
      continuous_const.mul (((WithLp.continuous_fst 2 E ℝ).inner continuous_const).add
        ((WithLp.continuous_snd 2 E ℝ).mul continuous_const))
    exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp hcont))).mul continuous_const

/-- The analytic family of Stein–Tomas convolution kernels on `WithLp 2 (E × ℝ)`:
`steinTomasKernel k ϕ a w x = (1 - 2π i x_N)^{k/2 - ((k+2)/2) w} * graphFourierKernel ϕ a x`. -/
noncomputable def steinTomasKernel (k : ℕ) (ϕ : E → ℝ) (a : E → ℂ) (w : ℂ)
    (x : WithLp 2 (E × ℝ)) : ℂ :=
  (1 - ((2 * π * x.snd : ℝ) : ℂ) * Complex.I) ^
      ((((k : ℝ) / 2 : ℝ) : ℂ) - ((((k + 2 : ℝ) / 2 : ℝ) : ℂ) * w)) *
    graphFourierKernel ϕ a x

/-- Definitional expansion of `steinTomasKernel`. -/
theorem steinTomasKernel_def (k : ℕ) (ϕ : E → ℝ) (a : E → ℂ) (w : ℂ) (x : WithLp 2 (E × ℝ)) :
    steinTomasKernel k ϕ a w x =
      (1 - ((2 * π * x.snd : ℝ) : ℂ) * Complex.I) ^
          ((((k : ℝ) / 2 : ℝ) : ℂ) - ((((k + 2 : ℝ) / 2 : ℝ) : ℂ) * w)) *
        graphFourierKernel ϕ a x := rfl

/-- `steinTomasKernel` vanishes identically when the amplitude is zero. -/
@[simp]
theorem steinTomasKernel_zero (k : ℕ) (ϕ : E → ℝ) (w : ℂ) (x : WithLp 2 (E × ℝ)) :
    steinTomasKernel k ϕ 0 w x = 0 := by
  simp [steinTomasKernel_def]

/-- Evaluating `steinTomasKernel` at `0` integrates the amplitude. -/
@[simp]
theorem steinTomasKernel_zero_pt (k : ℕ) (ϕ : E → ℝ) (a : E → ℂ) (w : ℂ) :
    steinTomasKernel k ϕ a w 0 = ∫ y : E, a y := by
  simp [steinTomasKernel_def]

/-- Complex scalar homogeneity of `steinTomasKernel` in the amplitude. -/
@[simp]
theorem steinTomasKernel_const_smul (k : ℕ) (ϕ : E → ℝ) (c : ℂ) (a : E → ℂ) (w : ℂ)
    (x : WithLp 2 (E × ℝ)) :
    steinTomasKernel k ϕ (c • a) w x = c * steinTomasKernel k ϕ a w x := by
  simp [steinTomasKernel_def]; ring

/-- At `k = 0` and `w = 0`, `steinTomasKernel` reduces to `graphFourierKernel`. -/
@[simp]
theorem steinTomasKernel_zero_zero (ϕ : E → ℝ) (a : E → ℂ) (x : WithLp 2 (E × ℝ)) :
    steinTomasKernel 0 ϕ a 0 x = graphFourierKernel ϕ a x := by
  simp [steinTomasKernel_def]

/-- At the critical interpolation point `w = k / (k + 2)`, `steinTomasKernel` recovers
`graphFourierKernel` identically. -/
theorem steinTomasKernel_endpoint (k : ℕ) (ϕ : E → ℝ) (a : E → ℂ) (x : WithLp 2 (E × ℝ)) :
    steinTomasKernel k ϕ a ((((k : ℝ) / (k + 2 : ℝ) : ℝ) : ℂ)) x = graphFourierKernel ϕ a x := by
  rw [steinTomasKernel_def]
  have hexp : ((((k : ℝ) / 2 : ℝ) : ℂ) -
      ((((k + 2 : ℝ) / 2 : ℝ) : ℂ) * (((k : ℝ) / (k + 2 : ℝ) : ℝ) : ℂ))) = 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_eq_zero]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hk2]; ring
  rw [hexp, Complex.cpow_zero, one_mul]

/-- The critical interpolation parameter `θ = k / (k + 2)` lies in the closed strip `[0, 1]`. -/
private lemma theta_mem_verticalClosedStrip (k : ℕ) :
    ((((k : ℝ) / (k + 2 : ℝ) : ℝ) : ℂ)) ∈ verticalClosedStrip 0 1 := by
  refine ⟨by simp only [Complex.ofReal_re]; positivity, ?_⟩
  simp only [Complex.ofReal_re]
  rw [div_le_one (by positivity)]; linarith

/-- Gaussian-damped regularization of `steinTomasKernel`:
`steinTomasDampedKernel k ϕ a ε w x = exp (-ε ‖x‖^2) * steinTomasKernel k ϕ a w x`. -/
noncomputable def steinTomasDampedKernel (k : ℕ) (ϕ : E → ℝ) (a : E → ℂ) (ε : ℝ) (w : ℂ)
    (x : WithLp 2 (E × ℝ)) : ℂ :=
  ((Real.exp (-ε * ‖x‖ ^ 2) : ℝ) : ℂ) * steinTomasKernel k ϕ a w x

/-- Definitional expansion of `steinTomasDampedKernel`. -/
theorem steinTomasDampedKernel_def (k : ℕ) (ϕ : E → ℝ) (a : E → ℂ) (ε : ℝ) (w : ℂ)
    (x : WithLp 2 (E × ℝ)) :
    steinTomasDampedKernel k ϕ a ε w x =
      ((Real.exp (-ε * ‖x‖ ^ 2) : ℝ) : ℂ) * steinTomasKernel k ϕ a w x := rfl

/-- With zero damping `ε = 0`, `steinTomasDampedKernel` reduces to `steinTomasKernel`. -/
@[simp]
theorem steinTomasDampedKernel_zero_eps (k : ℕ) (ϕ : E → ℝ) (a : E → ℂ) (w : ℂ)
    (x : WithLp 2 (E × ℝ)) :
    steinTomasDampedKernel k ϕ a 0 w x = steinTomasKernel k ϕ a w x := by
  simp [steinTomasDampedKernel_def]

/-- `steinTomasDampedKernel` vanishes identically when the amplitude is zero. -/
@[simp]
theorem steinTomasDampedKernel_zero (k : ℕ) (ϕ : E → ℝ) (ε : ℝ) (w : ℂ)
    (x : WithLp 2 (E × ℝ)) :
    steinTomasDampedKernel k ϕ 0 ε w x = 0 := by
  simp [steinTomasDampedKernel_def]

/-- Evaluating `steinTomasDampedKernel` at `0` integrates the amplitude. -/
@[simp]
theorem steinTomasDampedKernel_zero_pt (k : ℕ) (ϕ : E → ℝ) (a : E → ℂ) (ε : ℝ) (w : ℂ) :
    steinTomasDampedKernel k ϕ a ε w 0 = ∫ y : E, a y := by
  simp [steinTomasDampedKernel_def]

/-- Complex scalar homogeneity of `steinTomasDampedKernel` in the amplitude. -/
@[simp]
theorem steinTomasDampedKernel_const_smul (k : ℕ) (ϕ : E → ℝ) (c : ℂ) (a : E → ℂ) (ε : ℝ) (w : ℂ)
    (x : WithLp 2 (E × ℝ)) :
    steinTomasDampedKernel k ϕ (c • a) ε w x = c * steinTomasDampedKernel k ϕ a ε w x := by
  simp [steinTomasDampedKernel_def]; ring

/-- Uniform pointwise bound on `steinTomasKernel` across the closed strip `0 ≤ Re w ≤ 1`. -/
private lemma norm_steinTomasKernel_le {k : ℕ} {ϕ : E → ℝ} {a : E → ℂ} {C₀ : ℝ}
    (hdecay : ∀ x : WithLp 2 (E × ℝ),
      ‖graphFourierKernel ϕ a x‖ ≤ C₀ * (1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ (-(k : ℝ) / 2))
    {w : ℂ} (hw : w ∈ verticalClosedStrip 0 1) (x : WithLp 2 (E × ℝ)) :
    ‖steinTomasKernel k ϕ a w x‖ ≤ C₀ * Real.exp (π * (k + 2 : ℝ) / 4 * |w.im|) := by
  set ζ : ℂ := ((((k : ℝ) / 2 : ℝ) : ℂ) - ((((k + 2 : ℝ) / 2 : ℝ) : ℂ) * w))
  have hζ_re : ζ.re ≤ (k : ℝ) / 2 := by
    have h0 : 0 ≤ w.re := hw.1
    simp only [ζ, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have hk2 : (0 : ℝ) ≤ (k + 2 : ℝ) / 2 := by positivity
    nlinarith
  have hζ_im : |ζ.im| = ((k + 2 : ℝ) / 2) * |w.im| := by
    simp only [ζ, sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_sub, abs_neg,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k + 2 : ℝ) / 2)]
  have hcpow := norm_one_sub_two_pi_mul_I_cpow_le (a := (k : ℝ) / 2) (by positivity) x.snd hζ_re
  rw [hζ_im, show π / 2 * (((k + 2 : ℝ) / 2) * |w.im|) = π * (k + 2 : ℝ) / 4 * |w.im| by ring]
    at hcpow
  have hfst_nn : 0 ≤ 2 * π * ‖x.fst‖ := by positivity
  have hbase_le : (1 + 2 * π * |x.snd|) ^ ((k : ℝ) / 2) ≤
      (1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ ((k : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hcancel : (1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ ((k : ℝ) / 2) *
      (1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ (-(k : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity : 0 < 1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|),
      show (k : ℝ) / 2 + -(k : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  rw [steinTomasKernel_def, norm_mul]
  calc ‖(1 - ((2 * π * x.snd : ℝ) : ℂ) * Complex.I) ^ ζ‖ * ‖graphFourierKernel ϕ a x‖
      ≤ ((1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ ((k : ℝ) / 2) *
          Real.exp (π * (k + 2 : ℝ) / 4 * |w.im|)) *
        (C₀ * (1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ (-(k : ℝ) / 2)) :=
        mul_le_mul (hcpow.trans (mul_le_mul_of_nonneg_right hbase_le (Real.exp_pos _).le))
          (hdecay x) (norm_nonneg _) (by positivity)
    _ = C₀ * Real.exp (π * (k + 2 : ℝ) / 4 * |w.im|) *
        ((1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ ((k : ℝ) / 2) *
          (1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ (-(k : ℝ) / 2)) := by ring
    _ = C₀ * Real.exp (π * (k + 2 : ℝ) / 4 * |w.im|) := by rw [hcancel, mul_one]

/-- Continuity of `x ↦ steinTomasKernel k ϕ a w x`. -/
private lemma continuous_steinTomasKernel (k : ℕ) {ϕ : E → ℝ} (hϕ : Measurable ϕ) {a : E → ℂ}
    (ha : Integrable a volume) (w : ℂ) : Continuous (steinTomasKernel k ϕ a w) := by
  have hu : Continuous (fun x : WithLp 2 (E × ℝ) ↦
      (1 : ℂ) - ((2 * π * x.snd : ℝ) : ℂ) * Complex.I) :=
    continuous_const.sub ((Complex.continuous_ofReal.comp
      (continuous_const.mul (WithLp.continuous_snd 2 E ℝ))).mul continuous_const)
  have hcpow : Continuous (fun x : WithLp 2 (E × ℝ) ↦
      ((1 : ℂ) - ((2 * π * x.snd : ℝ) : ℂ) * Complex.I) ^
        ((((k : ℝ) / 2 : ℝ) : ℂ) - ((((k + 2 : ℝ) / 2 : ℝ) : ℂ) * w))) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (differentiableAt_id.cpow_const (Or.inl (by simp))).continuousAt.comp hu.continuousAt
  exact hcpow.mul (continuous_graphFourierKernel hϕ ha)

/-- Real Gaussian integrability on any finite-dimensional real inner product space. -/
private lemma integrable_rexp_neg_mul_sq_norm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {b : ℝ} (hb : 0 < b) : Integrable (fun v : V ↦ Real.exp (-b * ‖v‖ ^ 2)) volume := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := V) (b := (b : ℂ)) (by simpa using hb) 0 0
  exact hc.norm.congr (ae_of_all _ fun v ↦ by simp [Complex.norm_exp, ← Complex.ofReal_pow])

/-- Integrability of `steinTomasDampedKernel k ϕ a ε w` on `0 ≤ Re w ≤ 1` when `0 < ε`. -/
private lemma integrable_steinTomasDampedKernel {k : ℕ} {ϕ : E → ℝ} (hϕ : Measurable ϕ)
    {a : E → ℂ} (ha : Integrable a volume) {C₀ : ℝ}
    (hdecay : ∀ x : WithLp 2 (E × ℝ),
      ‖graphFourierKernel ϕ a x‖ ≤ C₀ * (1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ (-(k : ℝ) / 2))
    {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : w ∈ verticalClosedStrip 0 1) :
    Integrable (steinTomasDampedKernel k ϕ a ε w) volume := by
  let M : ℝ := C₀ * Real.exp (π * (k + 2 : ℝ) / 4 * |w.im|)
  refine ((integrable_rexp_neg_mul_sq_norm (V := WithLp 2 (E × ℝ)) hε).const_mul M).mono'
    (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2)))).mul
      (continuous_steinTomasKernel k hϕ ha w)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [steinTomasDampedKernel_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm M]
  exact mul_le_mul_of_nonneg_left (norm_steinTomasKernel_le hdecay hw x) (Real.exp_pos _).le

/-- Explicit `L¹` norm bound for `steinTomasDampedKernel k ϕ a ε w` on `0 ≤ Re w ≤ 1`. -/
private lemma integral_norm_steinTomasDampedKernel_le {k : ℕ} {ϕ : E → ℝ} (hϕ : Measurable ϕ)
    {a : E → ℂ} (ha : Integrable a volume) {C₀ : ℝ}
    (hdecay : ∀ x : WithLp 2 (E × ℝ),
      ‖graphFourierKernel ϕ a x‖ ≤ C₀ * (1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ (-(k : ℝ) / 2))
    {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : w ∈ verticalClosedStrip 0 1) :
    ∫ x : WithLp 2 (E × ℝ), ‖steinTomasDampedKernel k ϕ a ε w x‖ ≤
      C₀ * (π / ε) ^ (Module.finrank ℝ (WithLp 2 (E × ℝ)) / 2 : ℝ) *
        Real.exp (π * (k + 2 : ℝ) / 4 * |w.im|) := by
  let M : ℝ := C₀ * Real.exp (π * (k + 2 : ℝ) / 4 * |w.im|)
  have hle : ∫ x : WithLp 2 (E × ℝ), ‖steinTomasDampedKernel k ϕ a ε w x‖ ≤
      ∫ x : WithLp 2 (E × ℝ), M * Real.exp (-ε * ‖x‖ ^ 2) := by
    refine integral_mono (integrable_steinTomasDampedKernel hϕ ha hdecay hε hw).norm
      ((integrable_rexp_neg_mul_sq_norm hε).const_mul M) fun x ↦ ?_
    rw [steinTomasDampedKernel_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm M]
    exact mul_le_mul_of_nonneg_left (norm_steinTomasKernel_le hdecay hw x) (Real.exp_pos _).le
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hε] at hle
  exact hle.trans_eq (by dsimp [M]; ring)

/-- Right-boundary symbol `m_s` on `WithLp 2 (E × ℝ)` whose inverse Fourier transform equals
`steinTomasKernel k ϕ a (1 + I * t)` with `s = ((k + 2) / 2) * t`. -/
private noncomputable def rightBoundarySymbol (ϕ : E → ℝ) (a : E → ℂ) (s : ℝ)
    (η : WithLp 2 (E × ℝ)) : ℂ :=
  if ϕ η.fst < η.snd then
    (Complex.Gamma (1 + (s : ℂ) * Complex.I))⁻¹ *
      ((η.snd - ϕ η.fst : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I) *
      Complex.exp (-((η.snd - ϕ η.fst : ℝ) : ℂ)) * a η.fst
  else 0

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- Uniform pointwise bound on `rightBoundarySymbol ϕ a s`. -/
private lemma norm_rightBoundarySymbol_le {ϕ : E → ℝ} {a : E → ℂ} {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (haA : ∀ y, ‖a y‖ ≤ A₀) (s : ℝ) (η : WithLp 2 (E × ℝ)) :
    ‖rightBoundarySymbol ϕ a s η‖ ≤ A₀ * Real.exp (π * |s| / 2) := by
  dsimp only [rightBoundarySymbol]
  split_ifs with h
  · have hu : 0 < η.snd - ϕ η.fst := sub_pos.mpr h
    rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hu,
      Complex.norm_exp]
    simp only [mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_self,
      Real.rpow_zero, mul_one, neg_re]
    have hexp1 : Real.exp (-(η.snd - ϕ η.fst)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)
    calc ‖Complex.Gamma (1 + (s : ℂ) * Complex.I)‖⁻¹ * Real.exp (-(η.snd - ϕ η.fst)) * ‖a η.fst‖
        ≤ Real.exp (π * |s| / 2) * 1 * A₀ :=
          mul_le_mul (mul_le_mul (inv_norm_Gamma_one_add_mul_I_le s) hexp1
            (Real.exp_pos _).le (Real.exp_pos _).le) (haA η.fst) (norm_nonneg _) (by positivity)
      _ = A₀ * Real.exp (π * |s| / 2) := by ring
  · rw [norm_zero]; positivity

/-- Integrability of `rightBoundarySymbol ϕ a s` on `WithLp 2 (E × ℝ)`. -/
private lemma integrable_rightBoundarySymbol {ϕ : E → ℝ} (hϕ : Measurable ϕ) {a : E → ℂ}
    (ha : Integrable a volume) (s : ℝ) :
    Integrable (rightBoundarySymbol ϕ a s) volume := by
  rw [← (WithLp.volume_preserving_toLp E ℝ).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (E × ℝ)).measurableEmbedding]
  have hmeas : AEStronglyMeasurable
      (fun p : E × ℝ ↦ rightBoundarySymbol ϕ a s (WithLp.toLp 2 p)) (volume.prod volume) := by
    have hset : MeasurableSet {p : E × ℝ | ϕ p.1 < p.2} :=
      measurableSet_lt (hϕ.comp measurable_fst) measurable_snd
    have hdiff : Measurable (fun p : E × ℝ ↦ p.2 - ϕ p.1) :=
      measurable_snd.sub (hϕ.comp measurable_fst)
    have hpow : Measurable (fun p : E × ℝ ↦
        Complex.exp (((Real.log (p.2 - ϕ p.1) : ℝ) : ℂ) * ((s : ℂ) * Complex.I))) :=
      Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp hdiff)).mul
          measurable_const)
    have hexp : Measurable (fun p : E × ℝ ↦ Complex.exp (-((p.2 - ϕ p.1 : ℝ) : ℂ))) :=
      Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp hdiff).neg)
    have hbody : AEStronglyMeasurable (fun p : E × ℝ ↦
        (Complex.Gamma (1 + (s : ℂ) * Complex.I))⁻¹ *
          Complex.exp (((Real.log (p.2 - ϕ p.1) : ℝ) : ℂ) * ((s : ℂ) * Complex.I)) *
          Complex.exp (-((p.2 - ϕ p.1 : ℝ) : ℂ)) * a p.1) (volume.prod volume) :=
      (((aestronglyMeasurable_const.mul hpow.aestronglyMeasurable).mul
        hexp.aestronglyMeasurable).mul ha.aestronglyMeasurable.comp_fst)
    refine (hbody.restrict.piecewise hset.nullMeasurableSet aestronglyMeasurable_zero).congr
      (ae_of_all _ fun p ↦ ?_)
    by_cases hp : ϕ p.1 < p.2
    · have hu : 0 < p.2 - ϕ p.1 := sub_pos.mpr hp
      simp only [Set.piecewise, rightBoundarySymbol, mem_ofPred_eq, WithLp.toLp_fst,
        WithLp.toLp_snd, hp, ↓reduceIte,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'), Complex.ofReal_log hu.le]
    · simp only [Set.piecewise, rightBoundarySymbol, mem_ofPred_eq, WithLp.toLp_fst,
        WithLp.toLp_snd, hp, ↓reduceIte, Pi.zero_apply]
  change Integrable (fun p : E × ℝ ↦ rightBoundarySymbol ϕ a s (WithLp.toLp 2 p))
    (volume.prod volume)
  rw [integrable_prod_iff hmeas]
  refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
  · have hshift := (measurePreserving_add_left volume (ϕ y)).integrable_comp_emb
      (measurableEmbedding_addLeft (ϕ y))
      (g := fun v : ℝ ↦ rightBoundarySymbol ϕ a s (WithLp.toLp 2 (y, v)))
    rw [← hshift]
    have hbase : Integrable (fun u : ℝ ↦
        (Ioi (0 : ℝ)).indicator (fun u : ℝ ↦
          (Complex.Gamma (1 + (s : ℂ) * Complex.I))⁻¹ *
            ((u : ℂ) ^ ((s : ℂ) * Complex.I)) * Complex.exp (-(u : ℂ)) * a y) u) volume := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      exact IntegrableOn.congr_fun
        (((integrableOn_cexp_neg_mul_cpow_mul_I (w := 1) (by simp) s).const_mul
          (Complex.Gamma (1 + (s : ℂ) * Complex.I))⁻¹).mul_const (a y))
        (fun u _ ↦ by rw [neg_mul, one_mul]; ring) measurableSet_Ioi
    refine hbase.congr (ae_of_all _ fun u ↦ ?_)
    by_cases hu : 0 < u
    · simp [Function.comp_apply, rightBoundarySymbol, lt_add_iff_pos_right, hu]
    · have hnot : ¬ ϕ y < ϕ y + u := by linarith
      simp [Function.comp_apply, rightBoundarySymbol, hnot,
        indicator_of_notMem (show u ∉ Ioi 0 from hu)]
  · refine (ha.norm.const_mul ‖Complex.Gamma (1 + (s : ℂ) * Complex.I)‖⁻¹).congr
      (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← (measurePreserving_add_left volume (ϕ y)).integral_comp
      (measurableEmbedding_addLeft (ϕ y))
      (fun v : ℝ ↦ ‖rightBoundarySymbol ϕ a s (WithLp.toLp 2 (y, v))‖)]
    have heq : (fun u : ℝ ↦ ‖rightBoundarySymbol ϕ a s (WithLp.toLp 2 (y, ϕ y + u))‖) =
        (Ioi (0 : ℝ)).indicator
          (fun u : ℝ ↦ ‖Complex.Gamma (1 + (s : ℂ) * Complex.I)‖⁻¹ * ‖a y‖ * Real.exp (-u)) := by
      ext u
      by_cases hu : 0 < u
      · rw [indicator_of_mem (show u ∈ Ioi 0 from hu)]
        simp only [rightBoundarySymbol, WithLp.toLp_fst, WithLp.toLp_snd, lt_add_iff_pos_right,
          hu, ↓reduceIte, add_sub_cancel_left, norm_mul, norm_inv,
          Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp, mul_re, ofReal_re, ofReal_im,
          I_re, I_im, mul_zero, mul_one, sub_self, Real.rpow_zero, mul_one, neg_re]
        ring
      · have hnot : ¬ ϕ y < ϕ y + u := by linarith
        rw [indicator_of_notMem (show u ∉ Ioi 0 from hu)]
        simp [rightBoundarySymbol, hnot]
    rw [heq, integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_exp_neg_Ioi_zero, mul_one]

/-- Exact right-boundary Fourier representation: for `t : ℝ` and `s = ((k + 2) / 2) * t`,
`steinTomasKernel k ϕ a (1 + I * t) x = 𝓕⁻ (rightBoundarySymbol ϕ a s) x`. -/
private lemma steinTomasKernel_right_eq_fourierInv (k : ℕ) {ϕ : E → ℝ} (hϕ : Measurable ϕ)
    {a : E → ℂ} (ha : Integrable a volume) (t : ℝ) (x : WithLp 2 (E × ℝ)) :
    steinTomasKernel k ϕ a (1 + Complex.I * (t : ℂ)) x =
      𝓕⁻ (rightBoundarySymbol ϕ a (((k + 2 : ℝ) / 2) * t)) x := by
  set s : ℝ := ((k + 2 : ℝ) / 2) * t
  have hms := integrable_rightBoundarySymbol hϕ ha s
  rw [Real.fourierInv_eq', ← (WithLp.volume_preserving_toLp E ℝ).integral_comp
    (MeasurableEquiv.toLp 2 (E × ℝ)).measurableEmbedding]
  have hprod_int : Integrable (fun p : E × ℝ ↦
      Complex.exp (((2 * π * ⟪WithLp.toLp 2 p, x⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        rightBoundarySymbol ϕ a s (WithLp.toLp 2 p)) (volume.prod volume) := by
    have hm1 := (WithLp.volume_preserving_toLp E ℝ).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (E × ℝ)).measurableEmbedding |>.mpr hms
    refine hm1.norm.mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have hc : Continuous (fun p : E × ℝ ↦
          Complex.exp (((2 * π * ⟪WithLp.toLp 2 p, x⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.inner
            continuous_const))).mul continuous_const)
      exact hc.aestronglyMeasurable.smul hm1.aestronglyMeasurable
    · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact le_rfl
  change _ = ∫ p : E × ℝ,
    Complex.exp (((2 * π * ⟪WithLp.toLp 2 p, x⟫_ℝ : ℝ) : ℂ) * Complex.I) •
      rightBoundarySymbol ϕ a s (WithLp.toLp 2 p) ∂(volume.prod volume)
  rw [integral_prod _ hprod_int]
  have hinner_eq : ∀ y : E,
      ∫ v : ℝ, Complex.exp (((2 * π * ⟪WithLp.toLp 2 (y, v), x⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        rightBoundarySymbol ϕ a s (WithLp.toLp 2 (y, v)) =
      (1 - ((2 * π * x.snd : ℝ) : ℂ) * Complex.I) ^ (-(1 + (s : ℂ) * Complex.I)) *
        (Complex.exp (Complex.I * ((2 * π * (⟪x.fst, y⟫_ℝ + x.snd * ϕ y) : ℝ) : ℂ)) * a y) := by
    intro y
    rw [← (measurePreserving_add_left volume (ϕ y)).integral_comp
      (measurableEmbedding_addLeft (ϕ y))]
    set w : ℂ := 1 - ((2 * π * x.snd : ℝ) : ℂ) * Complex.I
    have hG_ne : Complex.Gamma (1 + (s : ℂ) * Complex.I) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp)
    have hind : (fun u : ℝ ↦
        Complex.exp (((2 * π * ⟪WithLp.toLp 2 (y, ϕ y + u), x⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          rightBoundarySymbol ϕ a s (WithLp.toLp 2 (y, ϕ y + u))) =
        (Ioi (0 : ℝ)).indicator (fun u : ℝ ↦
          ((Complex.Gamma (1 + (s : ℂ) * Complex.I))⁻¹ *
            Complex.exp (Complex.I * ((2 * π * (⟪x.fst, y⟫_ℝ + x.snd * ϕ y) : ℝ) : ℂ)) * a y) *
          (Complex.exp (-w * (u : ℂ)) * (u : ℂ) ^ ((s : ℂ) * Complex.I))) := by
      ext u
      by_cases hu : 0 < u
      · rw [indicator_of_mem (show u ∈ Ioi 0 from hu)]
        simp only [rightBoundarySymbol, WithLp.toLp_fst, WithLp.toLp_snd, lt_add_iff_pos_right,
          hu, ↓reduceIte, add_sub_cancel_left, smul_eq_mul, WithLp.prod_inner_apply,
          RCLike.inner_apply, conj_trivial]
        have hexp_split :
            Complex.exp (((2 * π * (⟪y, x.ofLp.1⟫_ℝ + x.ofLp.2 * (ϕ y + u)) : ℝ) : ℂ) *
                Complex.I) * Complex.exp (-(u : ℂ)) =
            Complex.exp (Complex.I * ((2 * π * (⟪x.fst, y⟫_ℝ + x.snd * ϕ y) : ℝ) : ℂ)) *
              Complex.exp (-w * (u : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1; dsimp only [w, WithLp.fst, WithLp.snd]; rw [real_inner_comm y x.ofLp.1]
          push_cast; ring
        linear_combination
          (Complex.Gamma (1 + (s : ℂ) * Complex.I))⁻¹ * (u : ℂ) ^ ((s : ℂ) * Complex.I) *
            a y * hexp_split
      · have hnot : ¬ ϕ y < ϕ y + u := by linarith
        rw [indicator_of_notMem (show u ∉ Ioi 0 from hu)]
        simp [rightBoundarySymbol, hnot]
    rw [hind, integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_cexp_neg_mul_cpow_mul_I (by simp [w] : 0 < w.re) s]
    field_simp [hG_ne]
  simp_rw [hinner_eq]
  rw [integral_const_mul, ← graphFourierKernel_def ϕ a x, steinTomasKernel_def]
  congr 2; dsimp only [s]; push_cast; ring

/-- Uniform-in-`ε` Fourier-side `L^∞` bound on the right boundary `w = 1 + i t` via Gaussian
convolution smoothing. -/
private lemma norm_fourier_steinTomasDampedKernel_right_le {k : ℕ} {ϕ : E → ℝ} (hϕ : Measurable ϕ)
    {a : E → ℂ} (ha : Integrable a volume) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (haA : ∀ y, ‖a y‖ ≤ A₀)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (ξ : WithLp 2 (E × ℝ)) :
    ‖𝓕 (steinTomasDampedKernel k ϕ a ε (1 + Complex.I * (t : ℂ))) ξ‖ ≤
      A₀ * Real.exp (π * (k + 2 : ℝ) / 4 * |t|) := by
  let X := WithLp 2 (E × ℝ)
  set s : ℝ := ((k + 2 : ℝ) / 2) * t
  set m : X → ℂ := rightBoundarySymbol ϕ a s
  have hm_int : Integrable m volume := integrable_rightBoundarySymbol hϕ ha s
  have hgauss_int : Integrable (fun x : X ↦ Real.exp (-ε * ‖x‖ ^ 2)) volume :=
    integrable_rexp_neg_mul_sq_norm hε
  have hf_eq : 𝓕 (steinTomasDampedKernel k ϕ a ε (1 + Complex.I * (t : ℂ))) ξ =
      ∫ η : X, m η * ((π / (ε : ℂ)) ^ (Module.finrank ℝ X / 2 : ℂ) *
        Complex.exp (-(π : ℂ) ^ 2 * (‖η - ξ‖ ^ 2 : ℝ) / (ε : ℂ))) := by
    rw [Real.fourier_eq']
    have hker : ∀ x : X,
        Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          steinTomasDampedKernel k ϕ a ε (1 + Complex.I * (t : ℂ)) x =
        ∫ η : X, m η * Complex.exp (-(ε : ℂ) * ((‖x‖ : ℂ) ^ 2) +
          (2 * (π : ℂ) * Complex.I) * (⟪η - ξ, x⟫_ℝ : ℝ)) := fun x ↦ by
      rw [steinTomasDampedKernel_def, steinTomasKernel_right_eq_fourierInv k hϕ ha t x,
        Real.fourierInv_eq', smul_eq_mul, ← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      dsimp only
      rw [smul_eq_mul, Complex.ofReal_exp]
      have h1 : Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) *
            Complex.exp (((2 * π * ⟪η, x⟫_ℝ : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (-(ε : ℂ) * ((‖x‖ : ℂ) ^ 2) +
            (2 * (π : ℂ) * Complex.I) * (⟪η - ξ, x⟫_ℝ : ℝ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; rw [inner_sub_left, real_inner_comm x ξ]; push_cast; ring
      linear_combination m η * h1
    simp_rw [hker]
    have hprod_int : Integrable (fun p : X × X ↦
        m p.2 * Complex.exp (-(ε : ℂ) * ((‖p.1‖ : ℂ) ^ 2) +
          (2 * (π : ℂ) * Complex.I) * (⟪p.2 - ξ, p.1⟫_ℝ : ℝ))) (volume.prod volume) := by
      refine (hgauss_int.mul_prod hm_int.norm).mono' ?_ (ae_of_all _ fun p ↦ ?_)
      · have hc : Continuous (fun p : X × X ↦
            Complex.exp (-(ε : ℂ) * ((‖p.1‖ : ℂ) ^ 2) +
              (2 * (π : ℂ) * Complex.I) * (⟪p.2 - ξ, p.1⟫_ℝ : ℝ))) :=
          Complex.continuous_exp.comp
            ((continuous_const.mul ((Complex.continuous_ofReal.comp
              (continuous_norm.comp continuous_fst)).pow 2)).add
              (continuous_const.mul (Complex.continuous_ofReal.comp
                ((continuous_snd.sub continuous_const).inner continuous_fst))))
        exact hm_int.aestronglyMeasurable.comp_snd.mul hc.aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp, mul_comm (Real.exp _)]
        have hre : (-(ε : ℂ) * ((‖p.1‖ : ℂ) ^ 2) +
            (2 * (π : ℂ) * Complex.I) * ((⟪p.2 - ξ, p.1⟫_ℝ : ℝ) : ℂ)).re = -ε * ‖p.1‖ ^ 2 := by
          simp [pow_two]
        rw [hre]
    rw [integral_integral_swap hprod_int]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    dsimp only
    rw [integral_const_mul,
      GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := X) (b := (ε : ℂ)) (by simpa using hε)
        (2 * (π : ℂ) * Complex.I) (η - ξ)]
    congr 2; congr 1
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    have hI2 : (2 * (π : ℂ) * Complex.I) ^ 2 = -4 * (π : ℂ) ^ 2 := by
      calc (2 * (π : ℂ) * Complex.I) ^ 2 = 4 * (π : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = -4 * (π : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    rw [hI2]; field_simp [hεC]; push_cast; ring
  rw [hf_eq]
  let G : X → ℝ := fun ζ ↦
    (π / ε) ^ (Module.finrank ℝ X / 2 : ℝ) * Real.exp (-(π ^ 2 / ε) * ‖ζ‖ ^ 2)
  have hG_norm : ∀ η : X,
      ‖(π / (ε : ℂ)) ^ (Module.finrank ℝ X / 2 : ℂ) *
        Complex.exp (-(π : ℂ) ^ 2 * (‖η - ξ‖ ^ 2 : ℝ) / (ε : ℂ))‖ = G (η - ξ) := fun η ↦ by
    rw [norm_mul, ← Complex.ofReal_div,
      Complex.norm_cpow_eq_rpow_re_of_pos (div_pos Real.pi_pos hε), Complex.norm_exp]
    have hre1 : (Module.finrank ℝ X / 2 : ℂ).re = Module.finrank ℝ X / 2 := by simp
    have hre2 : (-(π : ℂ) ^ 2 * ((‖η - ξ‖ ^ 2 : ℝ) : ℂ) / (ε : ℂ)).re =
        -(π ^ 2 / ε) * ‖η - ξ‖ ^ 2 := by
      rw [show -(π : ℂ) ^ 2 * ((‖η - ξ‖ ^ 2 : ℝ) : ℂ) / (ε : ℂ) =
        ((-(π ^ 2 / ε) * ‖η - ξ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [hre1, hre2]
  have hG_int : Integrable (fun η : X ↦ G (η - ξ)) volume :=
    ((integrable_rexp_neg_mul_sq_norm (V := X) (div_pos (sq_pos_of_pos Real.pi_pos) hε)).const_mul
      _).comp_sub_right ξ
  have hG_integral : ∫ η : X, G (η - ξ) = 1 := by
    rw [integral_sub_right_eq_self G ξ]
    dsimp only [G]
    rw [integral_const_mul,
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V := X)
        (div_pos (sq_pos_of_pos Real.pi_pos) hε),
      ← Real.mul_rpow (by positivity) (by positivity),
      show (π / ε) * (π / (π ^ 2 / ε)) = 1 by field_simp [Real.pi_ne_zero, hε.ne'],
      Real.one_rpow]
  have hbound_le : ∫ η : X, ‖m η * ((π / (ε : ℂ)) ^ (Module.finrank ℝ X / 2 : ℂ) *
      Complex.exp (-(π : ℂ) ^ 2 * (‖η - ξ‖ ^ 2 : ℝ) / (ε : ℂ)))‖ ≤
      A₀ * Real.exp (π * |s| / 2) * ∫ η : X, G (η - ξ) := by
    rw [← integral_const_mul]
    have hpt : ∀ η : X, ‖m η * ((π / (ε : ℂ)) ^ (Module.finrank ℝ X / 2 : ℂ) *
        Complex.exp (-(π : ℂ) ^ 2 * (‖η - ξ‖ ^ 2 : ℝ) / (ε : ℂ)))‖ ≤
        A₀ * Real.exp (π * |s| / 2) * G (η - ξ) := fun η ↦ by
      rw [norm_mul, hG_norm]
      exact mul_le_mul_of_nonneg_right (norm_rightBoundarySymbol_le hA₀ haA s η)
        (by dsimp [G]; positivity)
    refine integral_mono ?_ (hG_int.const_mul _) hpt
    refine (hG_int.const_mul (A₀ * Real.exp (π * |s| / 2))).mono' ?_ (ae_of_all _ fun η ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt η)
    have hc : Continuous (fun η : X ↦ (π / (ε : ℂ)) ^ (Module.finrank ℝ X / 2 : ℂ) *
        Complex.exp (-(π : ℂ) ^ 2 * (‖η - ξ‖ ^ 2 : ℝ) / (ε : ℂ))) :=
      continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_id.sub continuous_const).norm.pow 2))).div_const _))
    exact (hm_int.aestronglyMeasurable.mul hc.aestronglyMeasurable).norm
  have hs_abs : π * |s| / 2 = π * (k + 2 : ℝ) / 4 * |t| := by
    dsimp only [s]; rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k + 2 : ℝ) / 2)]; ring
  exact (norm_integral_le_integral_norm _).trans
    (hbound_le.trans_eq (by rw [hG_integral, mul_one, hs_abs]))

/-- Weak continuity and holomorphicity of the damped Stein–Tomas operator family on
`0 ≤ Re w ≤ 1`. -/
private lemma continuousOn_and_differentiableOn_steinTomasDamped {k : ℕ} {ϕ : E → ℝ}
    (hϕ : Measurable ϕ) {a : E → ℂ} (ha : Integrable a volume) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hdecay : ∀ x : WithLp 2 (E × ℝ),
      ‖graphFourierKernel ϕ a x‖ ≤ C₀ * (1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ (-(k : ℝ) / 2))
    {ε : ℝ} (hε : 0 < ε)
    (T : ℂ → Lp ℂ 2 (volume : Measure (WithLp 2 (E × ℝ))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (WithLp 2 (E × ℝ))))
    (hT : ∀ w (hw : w ∈ verticalClosedStrip 0 1),
      T w = convCLM (steinTomasDampedKernel k ϕ a ε w)
        (integrable_steinTomasDampedKernel hϕ ha hdecay hε hw))
    (f g : Lp ℂ 2 (volume : Measure (WithLp 2 (E × ℝ)))) :
    ContinuousOn (fun w ↦ ⟪g, T w f⟫_ℂ) (verticalClosedStrip 0 1) ∧
      DifferentiableOn ℂ (fun w ↦ ⟪g, T w f⟫_ℂ) (verticalStrip 0 1) := by
  set X := WithLp 2 (E × ℝ)
  let corr : X → ℂ := fun t ↦ ∫ x : X, starRingEnd ℂ (g x) * f (x - t)
  have hcorr_bound : ∀ t : X, ‖corr t‖ ≤ ‖g‖ * ‖f‖ := norm_integral_conj_mul_sub_le f g
  have hcorr_meas : AEStronglyMeasurable corr volume := by
    have hmeas : AEStronglyMeasurable
        (fun p : X × X ↦ starRingEnd ℂ (g p.1) * f (p.1 - p.2)) (volume.prod volume) :=
      ((Complex.conjCLE.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable g)).comp_fst).mul
        ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_of_right_invariant volume volume))
    exact (hmeas.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
  have hinner_eq : ∀ w ∈ verticalClosedStrip 0 1,
      ⟪g, T w f⟫_ℂ = ∫ t : X, steinTomasDampedKernel k ϕ a ε w t * corr t := fun w hw ↦ by
    rw [hT w hw]; exact inner_convCLM_eq_integral _ f g
  have hF_meas : ∀ w : ℂ, AEStronglyMeasurable
      (fun t : X ↦ steinTomasDampedKernel k ϕ a ε w t * corr t) volume := fun w ↦
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2)))).mul
      (continuous_steinTomasKernel k hϕ ha w)).aestronglyMeasurable.mul hcorr_meas
  have him_ball : ∀ {w₀ w : ℂ}, ‖w - w₀‖ < 1 → |w.im| ≤ |w₀.im| + 1 := fun {w₀ w} h2 ↦ by
    have h1 : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - w₀)
    have h4 : |w.im| ≤ |w₀.im| + |w.im - w₀.im| := by
      have := abs_add_le w₀.im (w.im - w₀.im); rwa [add_sub_cancel] at this
    linarith
  constructor
  · intro w₀ hw₀
    let B : ℝ := C₀ * Real.exp (π * (k + 2 : ℝ) / 4 * (|w₀.im| + 1)) * (‖g‖ * ‖f‖)
    have hlocal : ContinuousOn (fun w ↦ ∫ t : X, steinTomasDampedKernel k ϕ a ε w t * corr t)
        (verticalClosedStrip 0 1 ∩ ball w₀ 1) := by
      refine continuousOn_of_dominated (bound := fun t : X ↦ B * Real.exp (-ε * ‖t‖ ^ 2))
        (fun w _ ↦ hF_meas w) (fun w hw ↦ ae_of_all _ fun t ↦ ?_)
        ((integrable_rexp_neg_mul_sq_norm hε).const_mul B) (ae_of_all _ fun t ↦ ?_)
      · have him := him_ball (show ‖w - w₀‖ < 1 by simpa [Metric.mem_ball, dist_eq_norm] using hw.2)
        rw [norm_mul, steinTomasDampedKernel_def, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have hker := (norm_steinTomasKernel_le hdecay hw.1 t).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left him (by positivity))) hC₀)
        calc Real.exp (-ε * ‖t‖ ^ 2) * ‖steinTomasKernel k ϕ a w t‖ * ‖corr t‖
            ≤ Real.exp (-ε * ‖t‖ ^ 2) *
                (C₀ * Real.exp (π * (k + 2 : ℝ) / 4 * (|w₀.im| + 1))) * (‖g‖ * ‖f‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hker (Real.exp_pos _).le) (hcorr_bound t)
                (norm_nonneg _) (by positivity)
          _ = B * Real.exp (-ε * ‖t‖ ^ 2) := by dsimp only [B]; ring
      · have hcpow : Continuous (fun w : ℂ ↦
            ((1 : ℂ) - ((2 * π * t.snd : ℝ) : ℂ) * Complex.I) ^
              ((((k : ℝ) / 2 : ℝ) : ℂ) - ((((k + 2 : ℝ) / 2 : ℝ) : ℂ) * w))) :=
          continuous_const.cpow (continuous_const.sub (continuous_const.mul continuous_id))
            (fun _ ↦ Or.inl (by simp))
        exact ((continuous_const.mul (hcpow.mul continuous_const)).mul
          continuous_const).continuousOn
    have h1 : ContinuousWithinAt (fun w ↦ ∫ t : X, steinTomasDampedKernel k ϕ a ε w t * corr t)
        (verticalClosedStrip 0 1) w₀ :=
      (continuousWithinAt_inter (ball_mem_nhds w₀ zero_lt_one)).mp
        (hlocal w₀ ⟨hw₀, mem_ball_self zero_lt_one⟩)
    exact h1.congr (fun w hw ↦ hinner_eq w hw) (hinner_eq w₀ hw₀)
  · intro w₀ hw₀
    have hstrip_open : IsOpen (verticalStrip 0 1) :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    obtain ⟨δ₁, hδ₁, hball_sub⟩ := Metric.isOpen_iff.mp hstrip_open w₀ hw₀
    let δ : ℝ := min δ₁ 1
    have hδ : 0 < δ := lt_min hδ₁ zero_lt_one
    have hball_closed : ball w₀ δ ⊆ verticalClosedStrip 0 1 := fun z hz ↦
      have hzs := ((ball_subset_ball (min_le_left _ _)).trans hball_sub) hz
      ⟨hzs.1.le, hzs.2.le⟩
    let c_exp : ℂ := -((((k + 2 : ℝ) / 2 : ℝ) : ℂ))
    let F : ℂ → X → ℂ := fun w t ↦ steinTomasDampedKernel k ϕ a ε w t * corr t
    let F' : ℂ → X → ℂ := fun w t ↦
      c_exp * Complex.log ((1 : ℂ) - ((2 * π * t.snd : ℝ) : ℂ) * Complex.I) *
        steinTomasDampedKernel k ϕ a ε w t * corr t
    let M₁ : ℝ := ((k + 2 : ℝ) / 2) *
      (C₀ * Real.exp (π * (k + 2 : ℝ) / 4 * (|w₀.im| + 1))) * (‖g‖ * ‖f‖)
    let C_lin : ℝ := (1 + π / 2) + 2 * π * (1 / (2 * Real.sqrt (ε / 2)))
    let bound : X → ℝ := fun t ↦ M₁ * C_lin * Real.exp (-(ε / 2) * ‖t‖ ^ 2)
    have hFw0_int : Integrable (F w₀) volume :=
      ((integrable_steinTomasDampedKernel hϕ ha hdecay hε
          (hball_closed (mem_ball_self hδ))).norm.mul_const (‖g‖ * ‖f‖)).mono' (hF_meas w₀)
        (ae_of_all _ fun t ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hcorr_bound t) (norm_nonneg _))
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := F) (F' := F') (x₀ := w₀) (s := ball w₀ δ) (bound := bound)
      (ball_mem_nhds w₀ hδ) (Eventually.of_forall hF_meas) hFw0_int
      (by
        have hlog_cont : Continuous (fun t : X ↦
            Complex.log ((1 : ℂ) - ((2 * π * t.snd : ℝ) : ℂ) * Complex.I)) :=
          continuous_iff_continuousAt.mpr fun t ↦ by
            have hu_slit : (1 : ℂ) - ((2 * π * t.snd : ℝ) : ℂ) * Complex.I ∈ Complex.slitPlane :=
              Or.inl (by simp)
            exact ContinuousAt.comp (g := Complex.log)
              (f := fun s : X ↦ (1 : ℂ) - ((2 * π * s.snd : ℝ) : ℂ) * Complex.I)
              (Complex.hasStrictDerivAt_log hu_slit).hasDerivAt.continuousAt
              (continuous_const.sub ((Complex.continuous_ofReal.comp
                (continuous_const.mul (WithLp.continuous_snd 2 E ℝ))).mul
                continuous_const)).continuousAt
        exact (((continuous_const.mul hlog_cont).mul
          ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul (continuous_norm.pow 2)))).mul
            (continuous_steinTomasKernel k hϕ ha w₀))).aestronglyMeasurable).mul hcorr_meas)
      (ae_of_all _ fun t w hw ↦ by
        have hw_im := him_ball ((show ‖w - w₀‖ < δ by simpa [Metric.mem_ball, dist_eq_norm]
          using hw).trans_le (min_le_right _ _))
        set u : ℂ := 1 - ((2 * π * t.snd : ℝ) : ℂ) * Complex.I
        have hu_re : u.re = 1 := by simp [u]
        have hu_norm_ge : 1 ≤ ‖u‖ := by
          have h1 := Complex.abs_re_le_norm u; rwa [hu_re, abs_one] at h1
        have ht_snd : |t.snd| ≤ ‖t‖ := by
          have hsq := WithLp.prod_norm_sq_eq_of_L2 t
          rw [Real.norm_eq_abs] at hsq
          nlinarith [sq_abs t.snd, sq_nonneg ‖t.fst‖, norm_nonneg t, abs_nonneg t.snd]
        have h2pi_nonneg : (0 : ℝ) ≤ 2 * π := by positivity
        have hu_norm_le : ‖u‖ ≤ 1 + 2 * π * ‖t‖ := by
          calc ‖u‖ ≤ ‖(1 : ℂ)‖ + ‖((2 * π * t.snd : ℝ) : ℂ) * Complex.I‖ := norm_sub_le _ _
            _ = 1 + 2 * π * |t.snd| := by
                simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
            _ ≤ 1 + 2 * π * ‖t‖ := by linarith [mul_le_mul_of_nonneg_left ht_snd h2pi_nonneg]
        have hlog_le : ‖Complex.log u‖ ≤ (1 + π / 2) + 2 * π * ‖t‖ := by
          have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log u)
          have hre_log : |(Complex.log u).re| ≤ ‖u‖ := by
            rw [Complex.log_re, abs_of_nonneg (Real.log_nonneg hu_norm_ge)]
            exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hu_norm_ge)).trans (by linarith)
          have him_log : |(Complex.log u).im| ≤ π / 2 := by
            rw [Complex.log_im]
            exact (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith [hu_re]))).le
          linarith
        have hlin_exp : ((1 + π / 2) + 2 * π * ‖t‖) * Real.exp (-(ε / 2) * ‖t‖ ^ 2) ≤ C_lin := by
          have he1 : Real.exp (-(ε / 2) * ‖t‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hε, sq_nonneg ‖t‖])
          have hsq_le : ‖t‖ * Real.exp (-(ε / 2) * ‖t‖ ^ 2) ≤ 1 / (2 * Real.sqrt (ε / 2)) := by
            let a : ℝ := Real.sqrt (ε / 2) * ‖t‖
            have ha_sq : a ^ 2 = (ε / 2) * ‖t‖ ^ 2 := by
              dsimp only [a]; rw [mul_pow, Real.sq_sqrt (half_pos hε).le]
            have h2a : 2 * a ≤ Real.exp ((ε / 2) * ‖t‖ ^ 2) := by
              have h1 : 2 * a ≤ a ^ 2 + 1 := by nlinarith [sq_nonneg (a - 1)]
              linarith [Real.add_one_le_exp ((ε / 2) * ‖t‖ ^ 2)]
            have hpos : 0 < 2 * Real.sqrt (ε / 2) := by positivity
            rw [le_div_iff₀ hpos]
            calc ‖t‖ * Real.exp (-(ε / 2) * ‖t‖ ^ 2) * (2 * Real.sqrt (ε / 2))
                = 2 * a * Real.exp (-((ε / 2) * ‖t‖ ^ 2)) := by
                  rw [neg_mul]; dsimp only [a]; ring
              _ ≤ Real.exp ((ε / 2) * ‖t‖ ^ 2) * Real.exp (-((ε / 2) * ‖t‖ ^ 2)) :=
                  mul_le_mul_of_nonneg_right h2a (Real.exp_pos _).le
              _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          dsimp only [C_lin]
          linarith [mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ 1 + π / 2),
            mul_le_mul_of_nonneg_left hsq_le h2pi_nonneg]
        have hker := (norm_steinTomasKernel_le hdecay (hball_closed hw) t).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hw_im (by positivity))) hC₀)
        have hexp_split : Real.exp (-ε * ‖t‖ ^ 2) =
            Real.exp (-(ε / 2) * ‖t‖ ^ 2) * Real.exp (-(ε / 2) * ‖t‖ ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have hc_norm : ‖c_exp‖ = (k + 2 : ℝ) / 2 := by
          simp only [c_exp, norm_neg, Complex.norm_real, Real.norm_of_nonneg
            (by positivity : (0 : ℝ) ≤ (k + 2 : ℝ) / 2)]
        dsimp only [F', bound]
        rw [norm_mul, norm_mul, norm_mul, steinTomasDampedKernel_def, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, hc_norm, hexp_split]
        calc (k + 2 : ℝ) / 2 * ‖Complex.log u‖ *
              (Real.exp (-(ε / 2) * ‖t‖ ^ 2) * Real.exp (-(ε / 2) * ‖t‖ ^ 2) *
                ‖steinTomasKernel k ϕ a w t‖) * ‖corr t‖
            = ((k + 2 : ℝ) / 2 * ‖steinTomasKernel k ϕ a w t‖ * ‖corr t‖) *
                (‖Complex.log u‖ * Real.exp (-(ε / 2) * ‖t‖ ^ 2)) *
                Real.exp (-(ε / 2) * ‖t‖ ^ 2) := by ring
          _ ≤ M₁ * C_lin * Real.exp (-(ε / 2) * ‖t‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity))
                (Real.exp_pos _).le
              · exact mul_le_mul (mul_le_mul_of_nonneg_left hker (by positivity)) (hcorr_bound t)
                  (norm_nonneg _) (by positivity)
              · exact (mul_le_mul_of_nonneg_right hlog_le (Real.exp_pos _).le).trans hlin_exp)
      ((integrable_rexp_neg_mul_sq_norm (half_pos hε)).const_mul (M₁ * C_lin))
      (ae_of_all _ fun t w _ ↦ by
        set u : ℂ := 1 - ((2 * π * t.snd : ℝ) : ℂ) * Complex.I
        have hlin : HasDerivAt (fun ζ : ℂ ↦ ((((k : ℝ) / 2 : ℝ) : ℂ) -
            ((((k + 2 : ℝ) / 2 : ℝ) : ℂ) * ζ))) c_exp w := by
          simpa [c_exp] using ((hasDerivAt_id w).const_mul ((((k + 2 : ℝ) / 2 : ℝ) : ℂ))).const_sub
            ((((k : ℝ) / 2 : ℝ) : ℂ))
        have hcpow := HasDerivAt.const_cpow (c := u) hlin (Or.inl (by
          intro h0; have := congrArg Complex.re h0; simp [u] at this))
        have h1 := ((hcpow.mul_const (graphFourierKernel ϕ a t)).const_mul
          ((Real.exp (-ε * ‖t‖ ^ 2) : ℝ) : ℂ)).mul_const (corr t)
        have heq_d : ((Real.exp (-ε * ‖t‖ ^ 2) : ℝ) : ℂ) *
            (u ^ ((((k : ℝ) / 2 : ℝ) : ℂ) - ((((k + 2 : ℝ) / 2 : ℝ) : ℂ) * w)) *
              Complex.log u * c_exp * graphFourierKernel ϕ a t) * corr t = F' w t := by
          simp only [F', steinTomasDampedKernel, steinTomasKernel, u]; ring
        rwa [heq_d] at h1)
    exact (hderiv.2.differentiableAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (ball_mem_nhds w₀ hδ) fun w hw ↦
        hinner_eq w (hball_closed hw))).differentiableWithinAt

/-- Conjugate exponents interpolate linearly in reciprocal form. -/
private lemma inv_conjExponent_eq_of_inv_eq {s₀ s₁ s : ℝ≥0∞} {θ : ℝ}
    (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁) (hs1 : 1 ≤ s) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) :
    s.conjExponent⁻¹ =
      ENNReal.ofReal (1 - θ) * s₀.conjExponent⁻¹ + ENNReal.ofReal θ * s₁.conjExponent⁻¹ := by
  rw [← (ENNReal.HolderConjugate.conjExponent hs1).one_sub_inv,
    ← (ENNReal.HolderConjugate.conjExponent hs₀).one_sub_inv,
    ← (ENNReal.HolderConjugate.conjExponent hs₁).one_sub_inv]
  refine ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hs1).ne') ?_
  calc 1 = ENNReal.ofReal (1 - θ) * (1 - s₀⁻¹ + s₀⁻¹) + ENNReal.ofReal θ * (1 - s₁⁻¹ + s₁⁻¹) := by
        rw [tsub_add_cancel_of_le (ENNReal.inv_le_one.2 hs₀),
          tsub_add_cancel_of_le (ENNReal.inv_le_one.2 hs₁), mul_one, mul_one,
          ← ENNReal.ofReal_add (by linarith [hθ.2]) hθ.1.le, sub_add_cancel, ENNReal.ofReal_one]
    _ = _ := by rw [hs]; ring

/-- Explicit endpoint Stein–Tomas interpolation constant depending only on `k`, `C₀`, and `A₀`. -/
noncomputable def steinTomasEndpointConst (k : ℕ) (C₀ A₀ : ℝ) : ℝ :=
  let θ : ℝ := (k : ℝ) / (k + 2 : ℝ)
  let c : ℝ := π * (k + 2 : ℝ) / 4
  (C₀ * TauCeti.steinDampFactor θ c) ^ (1 - θ) *
    (A₀ * TauCeti.steinDampFactor (1 - θ) c) ^ θ

/-- `steinTomasEndpointConst` vanishes when `C₀ = 0`. -/
@[simp]
theorem steinTomasEndpointConst_zero_left (k : ℕ) (A₀ : ℝ) :
    steinTomasEndpointConst k 0 A₀ = 0 := by
  dsimp only [steinTomasEndpointConst]
  have hlt : (k : ℝ) / (k + 2 : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rw [zero_mul, Real.zero_rpow (sub_ne_zero.mpr hlt.ne'), zero_mul]

/-- `steinTomasEndpointConst` vanishes when `A₀ = 0` and `1 ≤ k`. -/
@[simp]
theorem steinTomasEndpointConst_zero_right {k : ℕ} (hk : 1 ≤ k) (C₀ : ℝ) :
    steinTomasEndpointConst k C₀ 0 = 0 := by
  dsimp only [steinTomasEndpointConst]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) / (k + 2 : ℝ) ≠ 0 := div_ne_zero (by positivity) (by positivity)
  rw [zero_mul, Real.zero_rpow hk0, mul_zero]

/-- Nonnegativity of `steinTomasEndpointConst` when `0 ≤ C₀` and `0 ≤ A₀`. -/
theorem steinTomasEndpointConst_nonneg (k : ℕ) {C₀ A₀ : ℝ} (hC₀ : 0 ≤ C₀) (hA₀ : 0 ≤ A₀) :
    0 ≤ steinTomasEndpointConst k C₀ A₀ :=
  mul_nonneg
    (Real.rpow_nonneg (mul_nonneg hC₀ (TauCeti.steinDampFactor_pos _ _).le) _)
    (Real.rpow_nonneg (mul_nonneg hA₀ (TauCeti.steinDampFactor_pos _ _).le) _)

/-- Positivity of `steinTomasEndpointConst` when `0 < C₀` and `0 < A₀`. -/
theorem steinTomasEndpointConst_pos (k : ℕ) {C₀ A₀ : ℝ} (hC₀ : 0 < C₀) (hA₀ : 0 < A₀) :
    0 < steinTomasEndpointConst k C₀ A₀ :=
  mul_pos
    (Real.rpow_pos_of_pos (mul_pos hC₀ (TauCeti.steinDampFactor_pos _ _)) _)
    (Real.rpow_pos_of_pos (mul_pos hA₀ (TauCeti.steinDampFactor_pos _ _)) _)

/-- Uniform-in-`ε` damped endpoint `TT*` bound on `L²(WithLp 2 (E × ℝ))` obtained directly from
`TauCeti.steinInterpolation_clm_eLpNorm_le_of_expBoundary`. -/
private lemma eLpNorm_damped_endpoint_le {k : ℕ} (hk : 1 ≤ k) {ϕ : E → ℝ} (hϕ : Measurable ϕ)
    {a : E → ℂ} (ha : Integrable a volume) {C₀ A₀ : ℝ} (hC₀ : 0 ≤ C₀) (hA₀ : 0 ≤ A₀)
    (haA : ∀ y, ‖a y‖ ≤ A₀)
    (hdecay : ∀ x : WithLp 2 (E × ℝ),
      ‖graphFourierKernel ϕ a x‖ ≤ C₀ * (1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ (-(k : ℝ) / 2))
    {ε : ℝ} (hε : 0 < ε) (f : Lp ℂ 2 (volume : Measure (WithLp 2 (E × ℝ)))) :
    eLpNorm (convCLM (steinTomasDampedKernel k ϕ a ε (((k : ℝ) / (k + 2 : ℝ) : ℝ) : ℂ))
      (integrable_steinTomasDampedKernel hϕ ha hdecay hε (theta_mem_verticalClosedStrip k)) f)
      (steinTomasExponent k).conjExponent volume ≤
      ENNReal.ofReal (steinTomasEndpointConst k C₀ A₀) *
        eLpNorm f (steinTomasExponent k) volume := by
  classical
  set X := WithLp 2 (E × ℝ)
  set θ : ℝ := (k : ℝ) / (k + 2 : ℝ)
  set c : ℝ := π * (k + 2 : ℝ) / 4
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hθ_ioo : θ ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by positivity) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
  set p : ℝ≥0∞ := steinTomasExponent k
  set q : ℝ≥0∞ := p.conjExponent
  have hp_pos : (0 : ℝ) < 2 * (k + 2 : ℝ) / (k + 4 : ℝ) := by positivity
  have hp_inv : p⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    have h1 : p⁻¹ = ENNReal.ofReal ((k + 4 : ℝ) / (2 * (k + 2 : ℝ))) := by
      rw [show p = ENNReal.ofReal (2 * (k + 2 : ℝ) / (k + 4 : ℝ)) from rfl,
        ← ENNReal.ofReal_inv_of_pos hp_pos, inv_div]
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos, one_div]
    rw [h1, h2, inv_one, mul_one, ← ENNReal.ofReal_mul (by linarith [hθ_ioo.1]),
      ← ENNReal.ofReal_add (by linarith [hθ_ioo.2]) (by linarith [hθ_ioo.1])]
    congr 1; dsimp only [θ]; field_simp [(by positivity : (0 : ℝ) < k + 2).ne']; ring
  have hq_inv : q⁻¹ = ENNReal.ofReal (1 - θ) * (∞ : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    simpa [q, (ENNReal.HolderConjugate.one_top).conjExponent_eq,
      ENNReal.HolderConjugate.conjExponent_eq (p := 2) (q := 2)] using
      inv_conjExponent_eq_of_inv_eq le_rfl one_le_two (one_le_steinTomasExponent k) hθ_ioo hp_inv
  have hqtop : q ≠ ∞ := by
    rw [← ENNReal.inv_ne_zero, hq_inv, ENNReal.inv_top, mul_zero, zero_add]
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hθ_ioo.1).ne' (by simp)).ne'
  let T : ℂ → Lp ℂ 2 (volume : Measure X) →L[ℂ] Lp ℂ 2 (volume : Measure X) := fun w ↦
    if hw : w ∈ verticalClosedStrip 0 1 then
      convCLM (steinTomasDampedKernel k ϕ a ε w)
        (integrable_steinTomasDampedKernel hϕ ha hdecay hε hw)
    else 0
  have hT_eq : ∀ w (hw : w ∈ verticalClosedStrip 0 1), T w =
      convCLM (steinTomasDampedKernel k ϕ a ε w)
        (integrable_steinTomasDampedKernel hϕ ha hdecay hε hw) := fun w hw ↦ by
    simp only [T, hw, ↓reduceDIte]
  have hstein := TauCeti.steinInterpolation_clm_eLpNorm_le_of_expBoundary T
    le_rfl one_le_two le_top one_le_two hθ_ioo hp_inv hq_inv (steinTomasExponent_ne_top k) hqtop
    hC₀ hA₀
    (fun u v ↦ (continuousOn_and_differentiableOn_steinTomasDamped hϕ ha hC₀ hdecay hε T hT_eq
      u v).1)
    (fun u v ↦ (continuousOn_and_differentiableOn_steinTomasDamped hϕ ha hC₀ hdecay hε T hT_eq
      u v).2)
    ⟨C₀ * (π / ε) ^ (Module.finrank ℝ X / 2 : ℝ), c, by positivity, by positivity, fun z hz ↦ by
      rw [hT_eq z hz]
      exact (norm_convCLM_le_integral_norm _ _).trans
        (integral_norm_steinTomasDampedKernel_le hϕ ha hdecay hε hz)⟩
    (fun t u ↦ by
      have hz : Complex.I * (t : ℂ) ∈ verticalClosedStrip 0 1 := by simp [verticalClosedStrip]
      rw [hT_eq _ hz]
      refine eLpNorm_convCLM_top_le _ (fun x ↦ ?_) u
      rw [steinTomasDampedKernel_def, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp1 : Real.exp (-ε * ‖x‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hε, sq_nonneg ‖x‖])
      simpa [c] using (mul_le_mul hexp1 (norm_steinTomasKernel_le hdecay hz x)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    (fun t u ↦ by
      have hz : 1 + Complex.I * (t : ℂ) ∈ verticalClosedStrip 0 1 := by simp [verticalClosedStrip]
      rw [hT_eq _ hz]
      have hop := norm_convCLM_le_of_fourier_le
        (integrable_steinTomasDampedKernel hϕ ha hdecay hε hz) (by positivity)
        (norm_fourier_steinTomasDampedKernel_right_le hϕ ha hA₀ haA hε t)
      have hnorm :=
        ((convCLM _ _).le_opNorm u).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg u))
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by simpa [Lp.norm_def] using hnorm))
    f
  rwa [hT_eq _ (theta_mem_verticalClosedStrip k)] at hstein

/-- Explicit uniform subcritical `TT*` constant for `1 ≤ p ≤ steinTomasExponent k`, independent of
the phase `ϕ` and amplitude `a`. -/
private noncomputable def steinTomasSubcriticalConst (k : ℕ) (C₀ A₀ : ℝ) (p : ℝ≥0∞) : ℝ :=
  let η : ℝ := (1 - (p⁻¹).toReal) / (1 - ((steinTomasExponent k)⁻¹).toReal)
  max (max (C₀ + 1) (steinTomasEndpointConst k C₀ A₀ + 1))
    ((C₀ * TauCeti.steinDampFactor η 0) ^ (1 - η) *
      (steinTomasEndpointConst k C₀ A₀ * TauCeti.steinDampFactor (1 - η) 0) ^ η + 1)

/-- Positivity of `steinTomasSubcriticalConst`. -/
private lemma steinTomasSubcriticalConst_pos {k : ℕ} {C₀ A₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (p : ℝ≥0∞) : 0 < steinTomasSubcriticalConst k C₀ A₀ p := by
  dsimp only [steinTomasSubcriticalConst]
  exact (by linarith : (0 : ℝ) < C₀ + 1).trans_le ((le_max_left _ _).trans (le_max_left _ _))

/-- Uniform-in-`ε` damped subcritical `TT*` bound for ALL `1 ≤ p ≤ steinTomasExponent k` with the
explicit constant `steinTomasSubcriticalConst k C₀ A₀ p`. -/
private lemma eLpNorm_damped_subcritical_le {k : ℕ} (hk : 1 ≤ k) {ϕ : E → ℝ} (hϕ : Measurable ϕ)
    {a : E → ℂ} (ha : Integrable a volume) {C₀ A₀ : ℝ} (hC₀ : 0 ≤ C₀) (hA₀ : 0 ≤ A₀)
    (haA : ∀ y, ‖a y‖ ≤ A₀)
    (hdecay : ∀ x : WithLp 2 (E × ℝ),
      ‖graphFourierKernel ϕ a x‖ ≤ C₀ * (1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ (-(k : ℝ) / 2))
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpc : p ≤ steinTomasExponent k)
    {ε : ℝ} (hε : 0 < ε) (f : Lp ℂ 2 (volume : Measure (WithLp 2 (E × ℝ)))) :
    eLpNorm (convCLM (steinTomasDampedKernel k ϕ a ε (((k : ℝ) / (k + 2 : ℝ) : ℝ) : ℂ))
      (integrable_steinTomasDampedKernel hϕ ha hdecay hε (theta_mem_verticalClosedStrip k)) f)
      p.conjExponent volume ≤
      ENNReal.ofReal (steinTomasSubcriticalConst k C₀ A₀ p) * eLpNorm f p volume := by
  let X := WithLp 2 (E × ℝ)
  have htop_bd : ∀ u : Lp ℂ 2 (volume : Measure X),
      eLpNorm (convCLM (steinTomasDampedKernel k ϕ a ε (((k : ℝ) / (k + 2 : ℝ) : ℝ) : ℂ))
        (integrable_steinTomasDampedKernel hϕ ha hdecay hε (theta_mem_verticalClosedStrip k)) u)
        ∞ volume ≤ ENNReal.ofReal C₀ * eLpNorm u 1 volume := fun u ↦ by
    refine eLpNorm_convCLM_top_le _ (fun x ↦ ?_) u
    rw [steinTomasDampedKernel_def, steinTomasKernel_endpoint, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp1 : Real.exp (-ε * ‖x‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hε, sq_nonneg ‖x‖])
    have hdec1 : (1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ (-(k : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [show (0 : ℝ) ≤ 2 * π * ‖x.fst‖ by positivity,
          show (0 : ℝ) ≤ 2 * π * |x.snd| by positivity])
        (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    exact (mul_le_mul hexp1 ((hdecay x).trans (mul_le_of_le_one_right hC₀ hdec1))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  by_cases hp1_eq : p = 1
  · subst hp1_eq
    rw [(ENNReal.HolderConjugate.one_top).conjExponent_eq]
    have hconst : C₀ ≤ steinTomasSubcriticalConst k C₀ A₀ 1 :=
      (by linarith : C₀ ≤ C₀ + 1).trans ((le_max_left _ _).trans (le_max_left _ _))
    exact (htop_bd f).trans (by gcongr)
  · by_cases hpc_eq : p = steinTomasExponent k
    · subst hpc_eq
      have hconst : steinTomasEndpointConst k C₀ A₀ ≤
          steinTomasSubcriticalConst k C₀ A₀ (steinTomasExponent k) :=
        (by linarith : steinTomasEndpointConst k C₀ A₀ ≤ steinTomasEndpointConst k C₀ A₀ + 1).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      exact (eLpNorm_damped_endpoint_le hk hϕ ha hC₀ hA₀ haA hdecay hε f).trans (by gcongr)
    · have hp_gt1 : 1 < p := lt_of_le_of_ne hp1 (Ne.symm hp1_eq)
      have hp_lt : p < steinTomasExponent k := lt_of_le_of_ne hpc hpc_eq
      set p_c := steinTomasExponent k
      have hp_ne0 : p ≠ 0 := (zero_lt_one.trans hp_gt1).ne'
      have hp_top : p ≠ ∞ := (hp_lt.trans_le (le_of_lt (steinTomasExponent_lt_two k))).ne_top
      have hpc_ne0 : p_c ≠ 0 := (zero_lt_one.trans_le (one_le_steinTomasExponent k)).ne'
      have h1_lt : (p_c⁻¹).toReal < (p⁻¹).toReal :=
        ENNReal.toReal_strict_mono (ENNReal.inv_ne_top.mpr hp_ne0) (ENNReal.inv_lt_inv.mpr hp_lt)
      have h2_lt : (p⁻¹).toReal < 1 := by
        simpa using ENNReal.toReal_strict_mono (by simp) (ENNReal.inv_lt_inv.mpr hp_gt1)
      let η : ℝ := (1 - (p⁻¹).toReal) / (1 - (p_c⁻¹).toReal)
      have hη : η ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      have hp_inv : p⁻¹ = ENNReal.ofReal (1 - η) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal η * p_c⁻¹ := by
        rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp_ne0),
          ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hpc_ne0), inv_one, mul_one,
          ← ENNReal.ofReal_mul (by linarith [hη.1]),
          ← ENNReal.ofReal_add (by linarith [hη.2]) (mul_nonneg hη.1.le ENNReal.toReal_nonneg)]
        congr 1; dsimp only [η]
        have hne : (1 : ℝ) - (p_c⁻¹).toReal ≠ 0 := by linarith
        field_simp; ring
      have hq_inv : p.conjExponent⁻¹ =
          ENNReal.ofReal (1 - η) * (∞ : ℝ≥0∞)⁻¹ + ENNReal.ofReal η * p_c.conjExponent⁻¹ := by
        simpa [(ENNReal.HolderConjugate.one_top).conjExponent_eq] using
          inv_conjExponent_eq_of_inv_eq le_rfl (one_le_steinTomasExponent k) hp1 hη hp_inv
      have hq_top : p.conjExponent ≠ ∞ := by
        rw [← ENNReal.inv_ne_zero, hq_inv, ENNReal.inv_top, mul_zero, zero_add]
        have hqc_inv_ne0 : p_c.conjExponent⁻¹ ≠ 0 := by
          rw [ENNReal.inv_ne_zero]
          intro htop
          have hc := ENNReal.HolderConjugate.conjExponent (one_le_steinTomasExponent k)
          rw [htop] at hc
          exact (one_lt_steinTomasExponent hk).ne'
            (ENNReal.HolderTriple.unique_of_ne_zero ∞ p_c 1 one_ne_zero)
        exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hη.1).ne' hqc_inv_ne0).ne'
      set M_c : ℝ := steinTomasEndpointConst k C₀ A₀
      let S := convCLM (steinTomasDampedKernel k ϕ a ε (((k : ℝ) / (k + 2 : ℝ) : ℝ) : ℂ))
        (integrable_steinTomasDampedKernel hϕ ha hdecay hε (theta_mem_verticalClosedStrip k))
      have hinterp := TauCeti.steinInterpolation_clm_eLpNorm_le_of_expBoundary (fun _ : ℂ ↦ S)
        le_rfl (one_le_steinTomasExponent k) le_top
        (ENNReal.HolderConjugate.conjExponent (one_le_steinTomasExponent k)).symm.one_le
        hη hp_inv hq_inv hp_top hq_top (c₀ := 0) (c₁ := 0) hC₀
        (steinTomasEndpointConst_nonneg k hC₀ hA₀)
        (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ differentiableOn_const _)
        ⟨‖S‖, 0, norm_nonneg S, le_rfl, fun _ _ ↦ by simp⟩
        (fun _ u ↦ by simpa [S] using htop_bd u)
        (fun _ u ↦ by
          dsimp only [S]
          simpa [M_c] using eLpNorm_damped_endpoint_le hk hϕ ha hC₀ hA₀ haA hdecay hε u)
        f
      have hconst : (C₀ * TauCeti.steinDampFactor η 0) ^ (1 - η) *
            (M_c * TauCeti.steinDampFactor (1 - η) 0) ^ η ≤
          steinTomasSubcriticalConst k C₀ A₀ p := by
        dsimp only [steinTomasSubcriticalConst, η, M_c, p_c]
        exact le_trans (le_add_of_nonneg_right zero_le_one) (le_max_right _ _)
      exact hinterp.trans (by gcongr)

/-- Passing from the Gaussian-damped kernel `ε → 0⁺` to the unregularized convolution
`graphFourierKernel ϕ a ⋆ f` for `f ∈ L¹ ∩ L²`, then by truncation to all `f ∈ L¹`. -/
private lemma eLpNorm_graphFourierKernel_conv_le_of_damped {k : ℕ} {ϕ : E → ℝ} (hϕ : Measurable ϕ)
    {a : E → ℂ} (ha : Integrable a volume) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hdecay : ∀ x : WithLp 2 (E × ℝ),
      ‖graphFourierKernel ϕ a x‖ ≤ C₀ * (1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ (-(k : ℝ) / 2))
    {p : ℝ≥0∞} {M : ℝ}
    (hdamped : ∀ {ε : ℝ} (hε : 0 < ε) (f : Lp ℂ 2 (volume : Measure (WithLp 2 (E × ℝ)))),
      eLpNorm (convCLM (steinTomasDampedKernel k ϕ a ε (((k : ℝ) / (k + 2 : ℝ) : ℝ) : ℂ))
        (integrable_steinTomasDampedKernel hϕ ha hdecay hε (theta_mem_verticalClosedStrip k)) f)
        p.conjExponent volume ≤ ENNReal.ofReal M * eLpNorm f p volume)
    (f : WithLp 2 (E × ℝ) → ℂ) (hf : Integrable f volume) :
    eLpNorm (graphFourierKernel ϕ a ⋆[mul ℂ ℂ] f) p.conjExponent volume ≤
      ENNReal.ofReal M * eLpNorm f p volume := by
  let X := WithLp 2 (E × ℝ)
  set K : X → ℂ := graphFourierKernel ϕ a
  have hK_cont : Continuous K := continuous_graphFourierKernel hϕ ha
  have hK_bd : ∀ x : X, ‖K x‖ ≤ C₀ := fun x ↦
    (hdecay x).trans (mul_le_of_le_one_right hC₀ (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [show (0 : ℝ) ≤ 2 * π * ‖x.fst‖ by positivity,
        show (0 : ℝ) ≤ 2 * π * |x.snd| by positivity])
      (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)))
  -- Step 1: Prove the bound for `g ∈ L¹ ∩ L²` by sending `ε_n = (n + 1)⁻¹ → 0⁺` via Fatou.
  have hL1L2 : ∀ g : X → ℂ, Integrable g volume → MemLp g 2 volume →
      eLpNorm (K ⋆[mul ℂ ℂ] g) p.conjExponent volume ≤ ENNReal.ofReal M * eLpNorm g p volume := by
    intro g hg1 hg2
    set θ : ℝ := (k : ℝ) / (k + 2 : ℝ)
    let εn : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hεn_pos : ∀ n, 0 < εn n := fun n ↦ by dsimp only [εn]; positivity
    let Kn : ℕ → X → ℂ := fun n ↦ steinTomasDampedKernel k ϕ a (εn n) θ
    have hKn_int : ∀ n, Integrable (Kn n) volume := fun n ↦
      integrable_steinTomasDampedKernel hϕ ha hdecay (hεn_pos n)
        (theta_mem_verticalClosedStrip k)
    have hconv_tend : ∀ x : X,
        Tendsto (fun n ↦ (Kn n ⋆[mul ℂ ℂ] g) x) atTop (𝓝 ((K ⋆[mul ℂ ℂ] g) x)) := fun x ↦ by
      refine tendsto_integral_of_dominated_convergence (bound := fun t ↦ C₀ * ‖g (x - t)‖)
        (fun n ↦ (hKn_int n).aestronglyMeasurable.mul
          (hg1.aestronglyMeasurable.comp_measurePreserving
            (Measure.measurePreserving_sub_left volume x)))
        (((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
          (measurableEmbedding_subLeft x) |>.mpr hg1.norm).const_mul C₀)
        (fun n ↦ ae_of_all _ fun t ↦ by
          simp only [mul_apply', Kn, steinTomasDampedKernel_def, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          rw [show steinTomasKernel k ϕ a θ t = K t from steinTomasKernel_endpoint k ϕ a t]
          have hexp1 : Real.exp (-εn n * ‖t‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hεn_pos n, sq_nonneg ‖t‖])
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul hexp1 (hK_bd t) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
            (norm_nonneg _))
        (ae_of_all _ fun t ↦ by
          have h0 : Tendsto (fun n : ℕ ↦ -εn n * ‖t‖ ^ 2) atTop (𝓝 0) := by
            simpa using (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).neg.mul_const (‖t‖ ^ 2)
          have hr : Tendsto (fun n : ℕ ↦ Real.exp (-εn n * ‖t‖ ^ 2)) atTop (𝓝 1) := by
            have h1 := (Real.continuous_exp.tendsto 0).comp h0
            rw [Real.exp_zero] at h1
            exact h1
          have hexp_t : Tendsto (fun n : ℕ ↦ ((Real.exp (-εn n * ‖t‖ ^ 2) : ℝ) : ℂ)) atTop
              (𝓝 1) := by
            have h1 := (Complex.continuous_ofReal.tendsto 1).comp hr
            rw [Complex.ofReal_one] at h1
            exact h1
          have hker_eq : ∀ n, Kn n t * g (x - t) =
              ((Real.exp (-εn n * ‖t‖ ^ 2) : ℝ) : ℂ) * K t * g (x - t) := fun n ↦ by
            simp only [Kn, steinTomasDampedKernel_def,
              show steinTomasKernel k ϕ a θ t = K t from steinTomasKernel_endpoint k ϕ a t]
          simpa [mul_apply', hker_eq] using (hexp_t.mul_const (K t)).mul_const (g (x - t)))
    have hlim_le := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := volume)
      (p := p.conjExponent)
      (fun n ↦ (hKn_int n).aestronglyMeasurable.convolution (mul ℂ ℂ) hg1.aestronglyMeasurable)
      (K ⋆[mul ℂ ℂ] g)
      (hK_cont.aestronglyMeasurable.convolution (mul ℂ ℂ) hg1.aestronglyMeasurable)
      (ae_of_all _ hconv_tend)
    refine hlim_le.trans (liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩ fun b hb ↦ ?_)
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    have hstep := hdamped (hεn_pos n) (hg2.toLp g)
    have hae_eq : (convCLM (Kn n) (hKn_int n) (hg2.toLp g) : X → ℂ) =ᵐ[volume]
        (Kn n ⋆[mul ℂ ℂ] g) := by
      filter_upwards [convCLM_apply_ae (Kn n) (hKn_int n) (hg2.toLp g)] with x hx
      rw [hx, convolution_congr_right_ae hg2.coeFn_toLp x]
    rw [eLpNorm_congr_ae hae_eq, eLpNorm_congr_ae hg2.coeFn_toLp] at hstep
    exact hstep
  -- Step 2: Truncate a measurable representative `f₀ =ᵐ f` by `fn n x = 1_{‖f₀ x‖ ≤ n} f₀ x`.
  let f₀ : X → ℂ := hf.aestronglyMeasurable.mk f
  have hf₀_eq : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_int : Integrable f₀ volume := hf.congr hf₀_eq
  let fn : ℕ → X → ℂ := fun n x ↦ if ‖f₀ x‖ ≤ (n : ℝ) then f₀ x else 0
  have hfn_meas : ∀ n, Measurable (fn n) := fun n ↦
    Measurable.ite (measurableSet_le hf₀_meas.norm measurable_const) hf₀_meas measurable_const
  have hfn_norm_le : ∀ n x, ‖fn n x‖ ≤ ‖f₀ x‖ := fun n x ↦ by
    dsimp only [fn]; split_ifs <;> simp
  have hfn_int : ∀ n, Integrable (fn n) volume := fun n ↦
    hf₀_int.norm.mono' (hfn_meas n).aestronglyMeasurable (ae_of_all _ (hfn_norm_le n))
  have hfn_l2 : ∀ n, MemLp (fn n) 2 volume := fun n ↦ by
    rw [memLp_two_iff_integrable_sq_norm (hfn_meas n).aestronglyMeasurable]
    refine (hf₀_int.norm.const_mul (n : ℝ)).mono'
      ((hfn_meas n).norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    dsimp only [fn]
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    · simp [mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)]
  have hconv_tend : ∀ x : X,
      Tendsto (fun n ↦ (K ⋆[mul ℂ ℂ] fn n) x) atTop (𝓝 ((K ⋆[mul ℂ ℂ] f) x)) := fun x ↦ by
    rw [convolution_congr_right_ae hf₀_eq x]
    refine tendsto_integral_of_dominated_convergence (bound := fun t ↦ C₀ * ‖f₀ (x - t)‖)
      (fun n ↦ hK_cont.aestronglyMeasurable.mul
        ((hfn_meas n).aestronglyMeasurable.comp_measurePreserving
          (Measure.measurePreserving_sub_left volume x)))
      (((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
        (measurableEmbedding_subLeft x) |>.mpr hf₀_int.norm).const_mul C₀)
      (fun n ↦ ae_of_all _ fun t ↦ by
        simp only [mul_apply', norm_mul]
        exact mul_le_mul (hK_bd t) (hfn_norm_le n (x - t)) (norm_nonneg _) hC₀)
      (ae_of_all _ fun t ↦ tendsto_const_nhds.congr' <|
        (eventually_ge_atTop ⌈‖f₀ (x - t)‖⌉₊).mono fun n hn ↦ by
          have hle : ‖f₀ (x - t)‖ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
          simp [mul_apply', fn, hle])
  have hlim_le := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := volume)
    (p := p.conjExponent)
    (fun n ↦ hK_cont.aestronglyMeasurable.convolution (mul ℂ ℂ) (hfn_meas n).aestronglyMeasurable)
    (K ⋆[mul ℂ ℂ] f)
    (hK_cont.aestronglyMeasurable.convolution (mul ℂ ℂ) hf.aestronglyMeasurable)
    (ae_of_all _ hconv_tend)
  refine hlim_le.trans (liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩ fun b hb ↦ ?_)
  obtain ⟨n, hn⟩ := hb.exists
  refine hn.trans ((hL1L2 (fn n) (hfn_int n) (hfn_l2 n)).trans ?_)
  have hle_p : eLpNorm (fn n) p volume ≤ eLpNorm f p volume := by
    rw [eLpNorm_congr_ae hf₀_eq]
    exact eLpNorm_mono (hfn_meas n).aestronglyMeasurable (hfn_norm_le n)
  gcongr

/-- **Endpoint Stein–Tomas `TT*` convolution theorem** for any graph oscillatory kernel
`graphFourierKernel ϕ a` with `O((1 + 2π ‖x'‖ + 2π |x_N|)^{-k/2})` decay (`k ≥ 1`):
for every integrable `f : WithLp 2 (E × ℝ) → ℂ`,
`eLpNorm (graphFourierKernel ϕ a ⋆ f) (steinTomasExponent k).conjExponent ≤
  ENNReal.ofReal (steinTomasEndpointConst k C₀ A₀) * eLpNorm f (steinTomasExponent k)`. -/
theorem eLpNorm_graphFourierKernel_conv_le_endpoint {k : ℕ} (hk : 1 ≤ k) {ϕ : E → ℝ}
    (hϕ : Measurable ϕ) {a : E → ℂ} (ha : Integrable a volume) {C₀ A₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hA₀ : 0 ≤ A₀) (haA : ∀ y, ‖a y‖ ≤ A₀)
    (hdecay : ∀ x : WithLp 2 (E × ℝ),
      ‖graphFourierKernel ϕ a x‖ ≤ C₀ * (1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ (-(k : ℝ) / 2))
    {f : WithLp 2 (E × ℝ) → ℂ} (hf : Integrable f volume) :
    eLpNorm (graphFourierKernel ϕ a ⋆[mul ℂ ℂ] f) (steinTomasExponent k).conjExponent volume ≤
      ENNReal.ofReal (steinTomasEndpointConst k C₀ A₀) *
        eLpNorm f (steinTomasExponent k) volume :=
  eLpNorm_graphFourierKernel_conv_le_of_damped hϕ ha hC₀ hdecay
    (fun hε g ↦ eLpNorm_damped_endpoint_le hk hϕ ha hC₀ hA₀ haA hdecay hε g) f hf

/-- **Full-range Stein–Tomas `TT*` convolution theorem** (`1 ≤ p ≤ 2(k+2)/(k+4)`): for any `k ≥ 1`,
`C₀ ≥ 0`, `A₀ ≥ 0`, and `1 ≤ p ≤ steinTomasExponent k`, there exists `M > 0` (depending only on
`k`, `C₀`, `A₀`, and `p` — completely uniform over all phases `ϕ` and amplitudes `a` with the given
decay and amplitude bounds) such that for every integrable `f : WithLp 2 (E × ℝ) → ℂ`,
`eLpNorm (graphFourierKernel ϕ a ⋆ f) p.conjExponent ≤ ENNReal.ofReal M * eLpNorm f p`. -/
theorem exists_eLpNorm_graphFourierKernel_conv_le {k : ℕ} (hk : 1 ≤ k) {C₀ A₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hA₀ : 0 ≤ A₀) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpc : p ≤ steinTomasExponent k) :
    ∃ M > 0, ∀ {ϕ : E → ℝ} {a : E → ℂ}, Measurable ϕ → Integrable a volume →
      (∀ y, ‖a y‖ ≤ A₀) →
      (∀ x : WithLp 2 (E × ℝ),
        ‖graphFourierKernel ϕ a x‖ ≤
          C₀ * (1 + 2 * π * ‖x.fst‖ + 2 * π * |x.snd|) ^ (-(k : ℝ) / 2)) →
      ∀ {f : WithLp 2 (E × ℝ) → ℂ}, Integrable f volume →
        eLpNorm (graphFourierKernel ϕ a ⋆[mul ℂ ℂ] f) p.conjExponent volume ≤
          ENNReal.ofReal M * eLpNorm f p volume :=
  ⟨steinTomasSubcriticalConst k C₀ A₀ p, steinTomasSubcriticalConst_pos hC₀ p,
    fun {_ _} hϕ ha haA hdecay {f} hf ↦
      eLpNorm_graphFourierKernel_conv_le_of_damped hϕ ha hC₀ hdecay
        (fun hε g ↦ eLpNorm_damped_subcritical_le hk hϕ ha hC₀ hA₀ haA hdecay hp1 hpc hε g) f hf⟩

end SteinTomasAnalyticFamily

end Microlocal
