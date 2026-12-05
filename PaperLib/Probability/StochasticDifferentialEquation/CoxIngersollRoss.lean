module

public import PaperLib.Probability.Diffusion.SquaredBesselCIR.Defs
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic
public import TauCeti.Probability.Moments.ComplexMGF

import PaperLib.MeasureTheory.Group.TranslationOverlap
import PaperLib.Probability.Diffusion.SquaredBesselCIR.Existence
import PaperLib.Probability.Diffusion.SquaredBesselCIR.TimeChange
import PaperLib.Probability.Diffusion.SquaredBesselCIR.Transition
import PaperLib.Probability.Distributions.FourierTotalVariation
import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.Probability.BrownianMotion.UsualFiltration
import TauCeti.Probability.Distributions.Gamma.CharFun
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments
import TauCeti.Probability.Distributions.NoncentralChiSquared.Transforms

/-!
# The Cox–Ingersoll–Ross Stochastic Differential Equation and Transition Kernel

This module formalizes the one-dimensional Cox–Ingersoll–Ross (CIR) square-root diffusion
`dX_t = (b - a X_t) dt + ε √(X_t) dB_t` on `[0, ∞)` as an abbreviation of
`ProbabilityTheory.IsCIRProcess`, together with its scaled noncentral chi-squared Markov transition
kernel, Chapman–Kolmogorov semigroup identity, Gamma stationary law, moment-generating and
characteristic functions, weak/Wasserstein/total-variation ergodicity, unconditional transition
semigroup of `IsCIRSolution` under standard Lean axioms, deterministic and Wiener-space stochastic
witnesses, and strong existence and pathwise uniqueness under standard Lean axioms.

## Main declarations

* Parameters, kernel, and solution predicate: `cirShape`, `cirInfRate`, `cirRate`,
  `cirStationaryMeasure`, `cirTransitionKernel`, `IsCIRSolution` (all in `ProbabilityTheory`).
* Transition-kernel transforms, semigroup, stationarity, and ergodicity (standard Lean axioms):
  `isMarkovKernel_cirTransitionKernel`, `cirTransitionKernel_zero`, `cirTransitionKernel_apply`,
  `integrable_cexp_cirTransitionKernel`, `not_integrable_cexp_cirTransitionKernel`,
  `mgf_id_cirTransitionKernel`, `complexMGF_id_cirTransitionKernel`, `charFun_cirTransitionKernel`,
  `norm_charFun_cirTransitionKernel_le`, `integral_id_cirTransitionKernel`,
  `cirTransitionKernel_bind_cirTransitionKernel`, `cirTransitionKernel_bind_stationary`,
  `antitone_tvDist_cirTransitionKernel_stationary`,
  `tendsto_probabilityMeasure_cirTransitionKernel_stationary`,
  `tendsto_wassersteinEDist_cirTransitionKernel_stationary`,
  `tendsto_tvDist_cirTransitionKernel_stationary`.
* CIR SDE transition semigroup, marginals, ergodicity, and witnesses (standard Lean axioms):
  `isCIRSolution_zero_diffusion`, `isCIRSolution_zero_immigration_zero`,
  `not_isCIRSolution_neg_init`, `not_isCIRSolution_zero_of_pos_immigration`,
  `exists_nontrivial_isCIRSolution_stochastic`,
  `isCIRSolution_map_add_eq_bind_cirTransitionKernel`,
  `hasLaw_isCIRSolution_eval_of_ae_eq_const`, `integrable_cexp_isCIRSolution`,
  `not_integrable_cexp_isCIRSolution`, `cir_complexMGF_eq`, `cir_charFun_eq`, `cir_mgf_eq`,
  `cir_norm_charFun_le`, `cir_integral_id`, `hasLaw_isCIRSolution_stationary`,
  `antitone_tvDist_isCIRSolution_stationary`, `tendsto_tvDist_isCIRSolution_stationary`.
* Strong existence, pathwise uniqueness, and canonical path-space witness (standard Lean axioms):
  `existsUnique_isCIRSolution`, `exists_isCIRSolution_witness`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### 1. CIR parameters, stationary Gamma measure, and noncentral chi-squared kernel -/

section ParametersAndKernel

/-- Stationary Gamma shape parameter `2 * b / ε ^ 2` of the CIR diffusion
`dX_t = (b - a X_t) dt + ε √(X_t) dB_t`. -/
def cirShape (b ε : ℝ) : ℝ := 2 * b / ε ^ 2

theorem cirShape_def (b ε : ℝ) : cirShape b ε = 2 * b / ε ^ 2 := by rfl

/-- Stationary Gamma rate parameter `2 * a / ε ^ 2` of the CIR diffusion. -/
def cirInfRate (a ε : ℝ) : ℝ := 2 * a / ε ^ 2

theorem cirInfRate_def (a ε : ℝ) : cirInfRate a ε = 2 * a / ε ^ 2 := by rfl

/-- Finite-horizon rate scaling `c(t) = (2 * a / ε ^ 2) / (1 - exp (-a * t))` of the CIR
transition law at horizon `t : ℝ≥0`. -/
def cirRate (a ε : ℝ) (t : ℝ≥0) : ℝ := (2 * a / ε ^ 2) / (1 - Real.exp (-a * t))

theorem cirRate_def (a ε : ℝ) (t : ℝ≥0) :
    cirRate a ε t = (2 * a / ε ^ 2) / (1 - Real.exp (-a * t)) := by rfl

private lemma cirShape_pos {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) : 0 < cirShape b ε := by
  rw [cirShape_def]; positivity

private lemma cirInfRate_pos {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : 0 < cirInfRate a ε := by
  rw [cirInfRate_def]; positivity

private lemma cirRate_pos {a ε : ℝ} {t : ℝ≥0} (ha : 0 < a) (hε : 0 < ε) (ht : 0 < t) :
    0 < cirRate a ε t := by
  rw [cirRate_def]
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  exact div_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))

/-- Stationary Gamma distribution `Gamma(2 * b / ε ^ 2, 2 * a / ε ^ 2)` of the CIR
diffusion `dX_t = (b - a X_t) dt + ε √(X_t) dB_t`. -/
def cirStationaryMeasure (a b ε : ℝ) : Measure ℝ :=
  gammaMeasure (cirShape b ε) (cirInfRate a ε)

theorem cirStationaryMeasure_def (a b ε : ℝ) :
    cirStationaryMeasure a b ε = gammaMeasure (cirShape b ε) (cirInfRate a ε) := by rfl

/-- The stationary CIR measure is a probability measure whenever `0 < a`, `0 < b`, `0 < ε`. -/
theorem isProbabilityMeasure_cirStationaryMeasure {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) :
    IsProbabilityMeasure (cirStationaryMeasure a b ε) := by
  rw [cirStationaryMeasure_def]
  exact isProbabilityMeasure_gammaMeasure (cirShape_pos hb hε) (cirInfRate_pos ha hε)

private def cirTransitionKernelPos (a b ε : ℝ) (t : ℝ≥0) : Kernel ℝ ℝ where
  toFun x :=
    (noncentralChiSquaredMeasure (4 * b / ε ^ 2)
      (Real.toNNReal (2 * cirRate a ε t * x * Real.exp (-a * t)))).map
      ((2 * cirRate a ε t)⁻¹ * ·)
  measurable' := by
    refine Measure.measurable_measure.2 fun s hs ↦ ?_
    have hf : Measurable fun y : ℝ ↦ (2 * cirRate a ε t)⁻¹ * y := by fun_prop
    simp_rw [Measure.map_apply hf hs]
    have hnn : Measurable fun x : ℝ ↦
        Real.toNNReal (2 * cirRate a ε t * x * Real.exp (-a * t)) :=
      measurable_real_toNNReal.comp (by fun_prop)
    exact (Measure.measurable_coe (hf hs)).comp
      (measurable_noncentralChiSquaredMeasure.comp (Measurable.prodMk measurable_const hnn))

/-- Markov transition kernel of the CIR diffusion at horizon `t : ℝ≥0`: for positive parameters
`0 < a`, `0 < b`, `0 < ε` and `0 < t`, it maps `x` to the rescaled noncentral chi-squared law
`((2 * cirRate a ε t)⁻¹) · χ²_{4b/ε²}(2 cirRate a ε t · max x 0 · e^{-at})`; otherwise `Kernel.id`.
-/
def cirTransitionKernel (a b ε : ℝ) (t : ℝ≥0) : Kernel ℝ ℝ :=
  if _h : 0 < a ∧ 0 < b ∧ 0 < ε ∧ 0 < t then cirTransitionKernelPos a b ε t else Kernel.id

/-- At positive parameters and horizon `0 < t`, `cirTransitionKernel` is the scaled noncentral
chi-squared pushforward. -/
theorem cirTransitionKernel_apply {a b ε : ℝ} {t : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (ht : 0 < t) (x : ℝ) :
    cirTransitionKernel a b ε t x =
      (noncentralChiSquaredMeasure (4 * b / ε ^ 2)
        (Real.toNNReal (2 * cirRate a ε t * x * Real.exp (-a * t)))).map
        ((2 * cirRate a ε t)⁻¹ * ·) := by
  dsimp only [cirTransitionKernel]; split_ifs with h
  · rfl
  · exact absurd ⟨ha, hb, hε, ht⟩ h

/-- Outside the positive parameter/horizon regime, `cirTransitionKernel` equals `Kernel.id`. -/
theorem cirTransitionKernel_of_not_pos {a b ε : ℝ} {t : ℝ≥0}
    (h : ¬ (0 < a ∧ 0 < b ∧ 0 < ε ∧ 0 < t)) : cirTransitionKernel a b ε t = Kernel.id := by
  dsimp only [cirTransitionKernel]; split_ifs; rfl

/-- At horizon `t = 0`, `cirTransitionKernel` is the identity kernel. -/
theorem cirTransitionKernel_zero_eq_id (a b ε : ℝ) : cirTransitionKernel a b ε 0 = Kernel.id :=
  cirTransitionKernel_of_not_pos (by simp)

/-- At horizon `t = 0`, `cirTransitionKernel a b ε 0 x` is the Dirac mass at `x`. -/
@[simp, grind =]
theorem cirTransitionKernel_zero (a b ε x : ℝ) :
    cirTransitionKernel a b ε 0 x = Measure.dirac x := by
  rw [cirTransitionKernel_zero_eq_id, Kernel.id_apply]

/-- For every parameter choice, `cirTransitionKernel` is a Markov kernel. -/
instance isMarkovKernel_cirTransitionKernel (a b ε : ℝ) (t : ℝ≥0) :
    IsMarkovKernel (cirTransitionKernel a b ε t) := by
  by_cases h : 0 < a ∧ 0 < b ∧ 0 < ε ∧ 0 < t
  · refine ⟨fun x ↦ ?_⟩
    rw [cirTransitionKernel_apply h.1 h.2.1 h.2.2.1 h.2.2.2]
    have hk : 0 ≤ 4 * b / ε ^ 2 := by have hb := h.2.1; have hε := h.2.2.1; positivity
    have hprob := isProbabilityMeasure_noncentralChiSquaredMeasure hk
      (Real.toNNReal (2 * cirRate a ε t * x * Real.exp (-a * t)))
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hprob
  · rw [cirTransitionKernel_of_not_pos h]; infer_instance

private lemma cirTransitionKernel_of_nonpos {a b ε : ℝ} {t : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (ht : 0 < t) {x : ℝ} (hx : x ≤ 0) :
    cirTransitionKernel a b ε t x = cirTransitionKernel a b ε t 0 := by
  rw [cirTransitionKernel_apply ha hb hε ht x, cirTransitionKernel_apply ha hb hε ht 0]
  have hr : 0 < cirRate a ε t := cirRate_pos ha hε ht
  have hnonpos : 2 * cirRate a ε t * x * Real.exp (-a * t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx) (Real.exp_pos _).le
  rw [Real.toNNReal_of_nonpos hnonpos]; simp

end ParametersAndKernel

/-! ### 2. Exponential integrability, MGF, complex MGF, moments, and characteristic function -/

section Transforms

private lemma cexp_mul_norm_eq (z : ℂ) (y : ℝ) :
    ‖Complex.exp (z * (y : ℂ))‖ = Real.exp (z.re * y) := by
  rw [Complex.norm_exp]; simp [Complex.mul_re]

private lemma norm_one_sub_I_mul_div_cpow {r u p : ℝ} (hr : 0 < r) :
    ‖(1 - Complex.I * u / r) ^ (-(2 * p : ℂ))‖ = (1 + u ^ 2 / r ^ 2) ^ (-p) := by
  have heq : (-(2 * p : ℂ)) = ((-(2 * p) : ℝ) : ℂ) := by push_cast; rfl
  rw [heq, Complex.norm_cpow_real]
  have hnorm : ‖1 - Complex.I * (u : ℂ) / (r : ℂ)‖ = (1 + u ^ 2 / r ^ 2) ^ (1 / 2 : ℝ) := by
    have hre : (1 - Complex.I * (u : ℂ) / (r : ℂ)).re = 1 := by simp [Complex.div_re]
    have him : (1 - Complex.I * (u : ℂ) / (r : ℂ)).im = -(u / r) := by
      simp [Complex.div_im]; field_simp
    rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him, Real.sqrt_eq_rpow]
    congr 1; ring
  rw [hnorm, ← Real.rpow_mul (by positivity)]
  congr 1; ring

private lemma re_I_mul_div_sub_I_le_zero {r u : ℝ} (c : ℝ) (hc : 0 ≤ c) :
    (Complex.I * u * c / (r - Complex.I * u)).re = -(u ^ 2 * c) / (r ^ 2 + u ^ 2) ∧
      (Complex.I * u * c / (r - Complex.I * u)).re ≤ 0 := by
  have hnsq : Complex.normSq ((r : ℂ) - Complex.I * (u : ℂ)) = r ^ 2 + u ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  have hre : (Complex.I * (u : ℂ) * (c : ℂ) / ((r : ℂ) - Complex.I * (u : ℂ))).re =
      -(u ^ 2 * c) / (r ^ 2 + u ^ 2) := by
    rw [Complex.div_re, hnsq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero,
      zero_sub]
    ring
  exact ⟨hre, hre ▸ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)⟩

/-- Exponential integrability of `y ↦ exp (z * y)` under `cirTransitionKernel` for
`z.re < cirRate a ε t`. -/
theorem integrable_cexp_cirTransitionKernel {a b ε : ℝ} {t : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (ht : 0 < t) (x : ℝ)
    {z : ℂ} (hz : z.re < cirRate a ε t) :
    Integrable (fun y : ℝ ↦ Complex.exp (z * y)) (cirTransitionKernel a b ε t x) := by
  rw [cirTransitionKernel_apply ha hb hε ht]
  have hr : 0 < cirRate a ε t := cirRate_pos ha hε ht
  set c : ℝ := (2 * cirRate a ε t)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  have hf : Measurable (fun y : ℝ ↦ c * y) := by fun_prop
  rw [integrable_map_measure (by fun_prop) hf.aemeasurable]
  have hz' : z.re * c < 2⁻¹ :=
    (mul_lt_mul_of_pos_right hz hc).trans_eq (by dsimp [c]; field_simp)
  refine (integrable_norm_iff (by fun_prop)).mp ?_
  have hnorm : (fun w : ℝ ↦ ‖((fun y : ℝ ↦ Complex.exp (z * y)) ∘ fun y ↦ c * y) w‖) =
      fun w : ℝ ↦ Real.exp (z.re * c * w) := by ext w; dsimp; rw [cexp_mul_norm_eq]; ring_nf
  rw [hnorm]; exact integrable_exp_mul_noncentralChiSquaredMeasure _ hz'

/-- Failure of exponential integrability at or above the threshold `cirRate a ε t`. -/
theorem not_integrable_cexp_cirTransitionKernel {a b ε : ℝ} {t : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (ht : 0 < t) (x : ℝ)
    {z : ℂ} (hz : cirRate a ε t ≤ z.re) :
    ¬ Integrable (fun y : ℝ ↦ Complex.exp (z * y)) (cirTransitionKernel a b ε t x) := by
  rw [cirTransitionKernel_apply ha hb hε ht]
  have hr : 0 < cirRate a ε t := cirRate_pos ha hε ht
  set c : ℝ := (2 * cirRate a ε t)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  have hf : Measurable (fun y : ℝ ↦ c * y) := by fun_prop
  rw [integrable_map_measure (by fun_prop) hf.aemeasurable]
  intro hi
  have hi_norm := hi.norm
  have hnorm : (fun w : ℝ ↦ ‖((fun y : ℝ ↦ Complex.exp (z * y)) ∘ fun y ↦ c * y) w‖) =
      fun w : ℝ ↦ Real.exp (z.re * c * w) := by ext w; dsimp; rw [cexp_mul_norm_eq]; ring_nf
  rw [hnorm] at hi_norm
  have hz' : 2⁻¹ ≤ z.re * c :=
    (show (2⁻¹ : ℝ) = cirRate a ε t * c by dsimp [c]; field_simp).trans_le
      (mul_le_mul_of_nonneg_right hz hc.le)
  exact not_integrable_exp_mul_noncentralChiSquaredMeasure (by positivity)
    (Or.inl (by positivity)) hz' hi_norm

/-- Exact moment-generating function of the CIR transition kernel for `0 ≤ x` and
`u < cirRate a ε t`. -/
theorem mgf_id_cirTransitionKernel {a b ε : ℝ} {t : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x)
    {u : ℝ} (hu : u < cirRate a ε t) :
    mgf id (cirTransitionKernel a b ε t x) u =
      (1 - u / cirRate a ε t) ^ (-(2 * b / ε ^ 2)) *
        Real.exp (u * cirRate a ε t * x * Real.exp (-a * t) / (cirRate a ε t - u)) := by
  rw [cirTransitionKernel_apply ha hb hε ht]
  set r : ℝ := cirRate a ε t
  have hr : 0 < r := cirRate_pos ha hε ht
  set c : ℝ := (2 * r)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  have hf : Measurable (fun y : ℝ ↦ c * y) := by fun_prop
  have hcu : c * u < 2⁻¹ := (mul_lt_mul_of_pos_left hu hc).trans_eq (by dsimp [c]; field_simp)
  rw [congrFun (mgf_id_map hf.aemeasurable) u, mgf_const_mul c]
  change mgf id _ (c * u) = _
  rw [mgf_id_noncentralChiSquaredMeasure (by positivity) _ hcu,
    Real.coe_toNNReal _ (by positivity)]
  have h1 : 1 - 2 * (c * u) = 1 - u / r := by dsimp [c]; field_simp
  have h2 : -(4 * b / ε ^ 2 / 2) = -(2 * b / ε ^ 2) := by ring
  have h3 : 2 * r * x * Real.exp (-a * t) * (c * u) / (1 - 2 * (c * u)) =
      u * r * x * Real.exp (-a * t) / (r - u) := by
    dsimp [c]; field_simp [hr.ne', (sub_ne_zero.mpr hu.ne')]
  rw [h3, h1, h2]

private def cirComplexMGFFun (a b ε : ℝ) (t : ℝ≥0) (x : ℝ) (z : ℂ) : ℂ :=
  (1 - z / cirRate a ε t) ^ (-(2 * b / ε ^ 2 : ℂ)) *
    Complex.exp (z * cirRate a ε t * x * Real.exp (-a * t) / (cirRate a ε t - z))

private lemma sub_ne_zero_of_re_lt {r : ℝ} {w : ℂ} (h : w.re < r) : (r : ℂ) - w ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith

private lemma analyticOnNhd_cirComplexMGFFun {a b ε : ℝ} {t : ℝ≥0}
    (ha : 0 < a) (hε : 0 < ε) (ht : 0 < t) (x : ℝ) :
    AnalyticOnNhd ℂ (cirComplexMGFFun a b ε t x) {z : ℂ | z.re ∈ Set.Iio (cirRate a ε t)} := by
  set r : ℝ := cirRate a ε t
  have hr : 0 < r := cirRate_pos ha hε ht
  refine (DifferentiableOn.analyticOnNhd ?_ (isOpen_lt Complex.continuous_re continuous_const))
  intro z (hz : z.re < r)
  have h1 : (1 - z / r) ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    simp only [Complex.sub_re, Complex.one_re, Complex.div_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_div, Complex.normSq_ofReal]
    have hzr : z.re / r < 1 := (div_lt_one hr).2 hz
    have hdiv : z.re * r / (r * r) = z.re / r := by field_simp
    linarith
  have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w / r) ^ (-(2 * b / ε ^ 2 : ℂ))) z :=
    ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const (r : ℂ))).cpow_const h1
  have hd2 : DifferentiableAt ℂ
      (fun w : ℂ ↦ Complex.exp (w * r * x * Real.exp (-a * t) / (r - w))) z :=
    ((((((differentiableAt_id.mul_const _).mul_const _).mul_const _)).div
      ((differentiableAt_const (r : ℂ)).sub differentiableAt_id) (sub_ne_zero_of_re_lt hz))).cexp
  exact (hd1.mul hd2).differentiableWithinAt

/-- Exact complex moment-generating function of the CIR transition kernel on the half-plane
`z.re < cirRate a ε t` for `0 ≤ x`. -/
theorem complexMGF_id_cirTransitionKernel {a b ε : ℝ} {t : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x)
    {z : ℂ} (hz : z.re < cirRate a ε t) :
    complexMGF id (cirTransitionKernel a b ε t x) z =
      (1 - z / cirRate a ε t) ^ (-(2 * b / ε ^ 2 : ℂ)) *
        Complex.exp (z * cirRate a ε t * x * Real.exp (-a * t) / (cirRate a ε t - z)) := by
  have hsub : Set.Iio (cirRate a ε t) ⊆ integrableExpSet id (cirTransitionKernel a b ε t x) := by
    intro u hu
    have hi := integrable_cexp_cirTransitionKernel ha hb hε ht x (z := (u : ℂ)) (by simpa using hu)
    have hfun : (fun y : ℝ ↦ ‖Complex.exp ((u : ℂ) * y)‖) =
        fun y : ℝ ↦ Real.exp (u * id y) := by
      ext y; rw [cexp_mul_norm_eq]; simp
    simpa [integrableExpSet, hfun] using hi.norm
  have heq : Set.EqOn (complexMGF id (cirTransitionKernel a b ε t x))
      (cirComplexMGFFun a b ε t x) {z : ℂ | z.re ∈ Set.Iio (cirRate a ε t)} := by
    refine eqOn_complexMGF_of_eqOn_mgf isOpen_Iio (convex_Iio _) hsub
      (analyticOnNhd_cirComplexMGFFun ha hε ht x) fun u hu ↦ ?_
    have hr : 0 < cirRate a ε t := cirRate_pos ha hε ht
    have hbase : 0 ≤ 1 - u / cirRate a ε t := (sub_pos.mpr ((div_lt_one hr).2 hu)).le
    rw [mgf_id_cirTransitionKernel ha hb hε ht hx hu, cirComplexMGFFun]
    push_cast
    rw [Complex.ofReal_cpow hbase]
    push_cast
    rfl
  exact heq hz

/-- Exact characteristic function of the CIR transition kernel for `0 ≤ x` and `0 < t`. -/
theorem charFun_cirTransitionKernel {a b ε : ℝ} {t : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) (u : ℝ) :
    charFun (cirTransitionKernel a b ε t x) u =
      (1 - Complex.I * u / cirRate a ε t) ^ (-(2 * b / ε ^ 2 : ℂ)) *
        Complex.exp
          (Complex.I * u * cirRate a ε t * x * Real.exp (-a * t) /
            (cirRate a ε t - Complex.I * u)) := by
  have hr : 0 < cirRate a ε t := cirRate_pos ha hε ht
  rw [← complexMGF_id_mul_I, complexMGF_id_cirTransitionKernel ha hb hε ht hx (by simpa using hr)]
  simp only [mul_comm (u : ℂ) Complex.I]

/-- Uniform characteristic-function decay bound for the CIR transition kernel across all `x : ℝ`.
-/
theorem norm_charFun_cirTransitionKernel_le {a b ε : ℝ} {t : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (ht : 0 < t) (x u : ℝ) :
    ‖charFun (cirTransitionKernel a b ε t x) u‖ ≤
      (1 + u ^ 2 / cirRate a ε t ^ 2) ^ (-(b / ε ^ 2)) := by
  wlog hx : 0 ≤ x
  · rw [cirTransitionKernel_of_nonpos ha hb hε ht (le_of_not_ge hx)]
    exact this ha hb hε ht 0 u le_rfl
  set r : ℝ := cirRate a ε t
  have hr : 0 < r := cirRate_pos ha hε ht
  rw [charFun_cirTransitionKernel ha hb hε ht hx u, norm_mul]
  have h1 : ‖(1 - Complex.I * u / r) ^ (-(2 * b / ε ^ 2 : ℂ))‖ =
      (1 + u ^ 2 / r ^ 2) ^ (-(b / ε ^ 2)) := by
    have hexp : -(2 * b / ε ^ 2 : ℂ) = -(2 * ((b / ε ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [hexp]
    simpa only [mul_div_assoc'] using
      norm_one_sub_I_mul_div_cpow (r := r) (u := u) (p := b / ε ^ 2) hr
  have h2 : ‖Complex.exp (Complex.I * u * r * x * Real.exp (-a * t) / (r - Complex.I * u))‖ ≤
      1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hmul : (Complex.I * (u : ℂ) * (r : ℂ) * (x : ℂ) * (Real.exp (-a * t) : ℂ) /
        ((r : ℂ) - Complex.I * (u : ℂ))) =
        Complex.I * u * ((r * x * Real.exp (-a * t) : ℝ) : ℂ) / (r - Complex.I * u) := by
      push_cast; ring
    rw [hmul]
    exact (re_I_mul_div_sub_I_le_zero (r * x * Real.exp (-a * t)) (by positivity)).2
  rw [h1]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by positivity) _)

/-- Exact first moment of the CIR transition kernel for `0 ≤ x` and `0 < t`. -/
theorem integral_id_cirTransitionKernel {a b ε : ℝ} {t : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) :
    ∫ y, y ∂(cirTransitionKernel a b ε t x) =
      Real.exp (-a * t) * x + (b / a) * (1 - Real.exp (-a * t)) := by
  rw [cirTransitionKernel_apply ha hb hε ht]
  set r : ℝ := cirRate a ε t
  have hr : 0 < r := cirRate_pos ha hε ht
  have hf : Measurable (fun w : ℝ ↦ (2 * r)⁻¹ * w) := by fun_prop
  rw [integral_map hf.aemeasurable (by fun_prop), integral_const_mul,
    integral_id_noncentralChiSquaredMeasure (by positivity) _, Real.coe_toNNReal _ (by positivity)]
  have h1 : 1 - Real.exp (-(a * t)) ≠ 0 := by
    have ht' : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
    exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne'
  dsimp [r]
  rw [cirRate_def, neg_mul]
  field_simp [ha.ne', hε.ne', h1]
  ring

end Transforms

/-! ### 3. Stationary invariance, weak convergence, Wasserstein, and total-variation ergodicity -/

section StationaryAndErgodic

private lemma charFun_bind_kernel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] (u : ℝ) :
    charFun (μ.bind κ) u = ∫ x, charFun (κ x) u ∂μ := by
  simp_rw [charFun_eq_integral_innerProbChar]
  exact Measure.integral_bind κ.measurable.aemeasurable
    (BoundedContinuousFunction.integrable _ _)

private lemma measurable_charFun_kernel (κ : Kernel ℝ ℝ) (u : ℝ) :
    Measurable fun y ↦ charFun (κ y) u := by
  simp_rw [charFun_eq_integral_innerProbChar]
  exact (StronglyMeasurable.integral_kernel (κ := κ)
    (BoundedContinuousFunction.continuous _).stronglyMeasurable).measurable

private lemma ae_nonneg_cirTransitionKernel {a b ε : ℝ} {s : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (hs : 0 < s) (x : ℝ) :
    ∀ᵐ y ∂(cirTransitionKernel a b ε s x), 0 ≤ y := by
  rw [cirTransitionKernel_apply ha hb hε hs x]
  have hr : 0 < cirRate a ε s := cirRate_pos ha hε hs
  have hf : Measurable (fun w : ℝ ↦ (2 * cirRate a ε s)⁻¹ * w) := by fun_prop
  rw [ae_map_iff hf.aemeasurable measurableSet_Ici]
  exact (ae_nonneg_noncentralChiSquaredMeasure _ _).mono fun w hw ↦ by positivity

/-- Chapman–Kolmogorov semigroup identity for `cirTransitionKernel` at positive parameters
`0 < a`, `0 < b`, `0 < ε`. -/
theorem cirTransitionKernel_bind_cirTransitionKernel {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (s u : ℝ≥0) (x : ℝ) :
    (cirTransitionKernel a b ε s x).bind (cirTransitionKernel a b ε u) =
      cirTransitionKernel a b ε (s + u) x := by
  rcases eq_zero_or_pos s with rfl | hs
  · rw [zero_add, cirTransitionKernel_zero,
      Measure.dirac_bind (cirTransitionKernel a b ε u).measurable]
  rcases eq_zero_or_pos u with rfl | hu
  · rw [add_zero, cirTransitionKernel_zero_eq_id]
    exact Measure.bind_dirac
  have hsu : 0 < s + u := add_pos hs hu
  wlog hx : 0 ≤ x
  · rw [cirTransitionKernel_of_nonpos ha hb hε hs (le_of_not_ge hx),
      cirTransitionKernel_of_nonpos ha hb hε hsu (le_of_not_ge hx)]
    exact this ha hb hε s u 0 hs hu hsu le_rfl
  refine Measure.ext_of_charFun (funext fun v ↦ ?_)
  set r₁ : ℝ := cirRate a ε s
  set r₂ : ℝ := cirRate a ε u
  set r₁₂ : ℝ := cirRate a ε (s + u)
  set E₁ : ℝ := Real.exp (-a * s)
  set E₂ : ℝ := Real.exp (-a * u)
  have hr₁ : 0 < r₁ := cirRate_pos ha hε hs
  have hr₂ : 0 < r₂ := cirRate_pos ha hε hu
  have hr₁₂ : 0 < r₁₂ := cirRate_pos ha hε hsu
  set w : ℂ := Complex.I * v * r₂ * E₂ / (r₂ - Complex.I * v)
  have hw_re : w.re ≤ 0 := by
    have hmul : w = Complex.I * v * ((r₂ * E₂ : ℝ) : ℂ) / (r₂ - Complex.I * v) := by
      dsimp [w]; push_cast; ring
    rw [hmul]; exact (re_I_mul_div_sub_I_le_zero (r₂ * E₂) (by positivity)).2
  rw [charFun_bind_kernel]
  have hcongr :
      (fun y ↦ charFun (cirTransitionKernel a b ε u y) v) =ᵐ[cirTransitionKernel a b ε s x]
      fun y ↦ (1 - Complex.I * v / r₂) ^ (-(2 * b / ε ^ 2 : ℂ)) * Complex.exp (w * y) := by
    filter_upwards [ae_nonneg_cirTransitionKernel ha hb hε hs x] with y hy
    rw [charFun_cirTransitionKernel ha hb hε hu hy v]; congr 2; dsimp [w, r₂, E₂]; ring
  rw [integral_congr_ae hcongr, integral_const_mul,
    show ∫ y, Complex.exp (w * y) ∂(cirTransitionKernel a b ε s x) =
      complexMGF id (cirTransitionKernel a b ε s x) w by simp [complexMGF],
    complexMGF_id_cirTransitionKernel ha hb hε hs hx (lt_of_le_of_lt hw_re hr₁), ← mul_assoc]
  have hA : 0 < (1 - Complex.I * v / r₂).re := by simp [Complex.div_re]
  have hB : 0 < (1 - w / r₁).re := by
    have hre : (1 - w / r₁).re = 1 - w.re / r₁ := by
      simp only [Complex.sub_re, Complex.one_re, Complex.div_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.normSq_ofReal]
      field_simp; ring
    rw [hre]; linarith [div_nonpos_of_nonpos_of_nonneg hw_re hr₁.le]
  rw [← TauCeti.mul_cpow_of_re_pos hA hB]
  have hr_inv : r₂⁻¹ + E₂ * r₁⁻¹ = r₁₂⁻¹ := by
    have hexp_add :
        Real.exp (-a * ((s + u : ℝ≥0) : ℝ)) = Real.exp (-a * s) * Real.exp (-a * u) := by
      push_cast; rw [mul_add, Real.exp_add]
    dsimp [r₁, r₂, r₁₂, E₂]
    rw [cirRate_def, cirRate_def, cirRate_def, hexp_add]
    simp only [neg_mul]
    field_simp [ha.ne', hε.ne']
    ring
  have hr_invC : (r₂ : ℂ)⁻¹ + (E₂ : ℂ) * (r₁ : ℂ)⁻¹ = (r₁₂ : ℂ)⁻¹ := by exact_mod_cast hr_inv
  have hr₁C : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  have hr₂C : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
  have hr₁₂C : (r₁₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁₂.ne'
  have hru₂ : (r₂ : ℂ) - Complex.I * v ≠ 0 := sub_ne_zero_of_re_lt (by simpa using hr₂)
  have hru₁ : (r₁ : ℂ) - w ≠ 0 := sub_ne_zero_of_re_lt (lt_of_le_of_lt hw_re hr₁)
  have hru₁₂ : (r₁₂ : ℂ) - Complex.I * v ≠ 0 := sub_ne_zero_of_re_lt (by simpa using hr₁₂)
  have hprod : (1 - Complex.I * v / r₂) * (1 - w / r₁) = 1 - Complex.I * v / r₁₂ := by
    dsimp [w]
    calc (1 - Complex.I * v / r₂) * (1 - Complex.I * v * r₂ * E₂ / (r₂ - Complex.I * v) / r₁)
        = 1 - Complex.I * v * ((r₂ : ℂ)⁻¹ + (E₂ : ℂ) * (r₁ : ℂ)⁻¹) := by
          field_simp [hr₁C, hr₂C, hru₂]; ring
      _ = 1 - Complex.I * v / r₁₂ := by rw [hr_invC, div_eq_mul_inv]
  have hden_prod : ((r₂ : ℂ) - Complex.I * v) * (r₁ - w) =
      r₁ * r₂ * (r₁₂ - Complex.I * v) / r₁₂ := by
    calc ((r₂ : ℂ) - Complex.I * v) * (r₁ - w)
        = r₁ * r₂ * ((1 - Complex.I * v / r₂) * (1 - w / r₁)) := by field_simp [hr₁C, hr₂C]
      _ = r₁ * r₂ * (1 - Complex.I * v / r₁₂) := by rw [hprod]
      _ = r₁ * r₂ * (r₁₂ - Complex.I * v) / r₁₂ := by field_simp [hr₁₂C]
  have hexp_su : (Real.exp (-a * ((s + u : ℝ≥0) : ℝ)) : ℂ) = (E₁ : ℂ) * E₂ := by
    dsimp [E₁, E₂]; norm_cast; push_cast; rw [mul_add, Real.exp_add]
  rw [hprod, charFun_cirTransitionKernel ha hb hε hsu hx v]
  congr 2; dsimp [w]
  calc Complex.I * v * r₂ * E₂ / (r₂ - Complex.I * v) * r₁ * x * E₁ /
        (r₁ - Complex.I * v * r₂ * E₂ / (r₂ - Complex.I * v))
      = Complex.I * v * r₁ * r₂ * x * (E₁ * E₂) / (((r₂ : ℂ) - Complex.I * v) * (r₁ - w)) := by
        dsimp [w]; field_simp [hru₂, hru₁]
    _ = Complex.I * v * r₁₂ * x * Real.exp (-a * ((s + u : ℝ≥0) : ℝ)) /
          (r₁₂ - Complex.I * v) := by
        rw [hden_prod, hexp_su]; field_simp [hr₁C, hr₂C, hr₁₂C, hru₁₂]

/-- The Gamma distribution `cirStationaryMeasure a b ε` is invariant under the CIR
transition kernel `cirTransitionKernel a b ε s` for every `s : ℝ≥0`. -/
theorem cirTransitionKernel_bind_stationary {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε : 0 < ε) (s : ℝ≥0) :
    (cirStationaryMeasure a b ε).bind (cirTransitionKernel a b ε s) =
      cirStationaryMeasure a b ε := by
  rcases eq_zero_or_pos s with rfl | hs
  · rw [cirTransitionKernel_zero_eq_id]
    change (cirStationaryMeasure a b ε).bind Measure.dirac = _
    exact Measure.bind_dirac
  have hprob : IsProbabilityMeasure (cirStationaryMeasure a b ε) :=
    isProbabilityMeasure_cirStationaryMeasure ha hb hε
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  set μ := cirStationaryMeasure a b ε
  set κ := cirTransitionKernel a b ε s
  set r : ℝ := cirRate a ε s
  set β : ℝ := cirInfRate a ε
  have hr : 0 < r := cirRate_pos ha hε hs
  have hβ : 0 < β := cirInfRate_pos ha hε
  rw [charFun_bind_kernel]
  set w : ℂ := Complex.I * u * r * Real.exp (-a * s) / (r - Complex.I * u)
  have hw_re : w.re ≤ 0 := by
    have hmul : w = Complex.I * u * ((r * Real.exp (-a * s) : ℝ) : ℂ) / (r - Complex.I * u) := by
      dsimp [w]; push_cast; ring
    rw [hmul]
    exact (re_I_mul_div_sub_I_le_zero (r * Real.exp (-a * s)) (by positivity)).2
  have hcongr : (fun x ↦ charFun (κ x) u) =ᵐ[μ]
      fun x ↦ (1 - Complex.I * u / r) ^ (-(2 * b / ε ^ 2 : ℂ)) * Complex.exp (w * x) := by
    filter_upwards [ae_pos_gammaMeasure (cirShape b ε) (cirInfRate a ε)] with x hx
    rw [charFun_cirTransitionKernel ha hb hε hs hx.le u]
    congr 2; dsimp [w]; ring
  rw [integral_congr_ae hcongr, integral_const_mul]
  have hcmgf : ∫ x, Complex.exp (w * x) ∂μ = complexMGF id μ w := by simp [complexMGF]
  rw [hcmgf]
  dsimp only [μ]
  rw [cirStationaryMeasure_def,
    complexMGF_id_gammaMeasure (cirShape_pos hb hε) hβ (lt_of_le_of_lt hw_re hβ)]
  have hshape : (cirShape b ε : ℂ) = (2 * b / ε ^ 2 : ℂ) := by rw [cirShape_def]; push_cast; rfl
  rw [← hshape]
  have hA : 0 < (1 - Complex.I * u / r).re := by simp [Complex.div_re]
  have hB : 0 < (1 - w / β).re := by
    have hre : (1 - w / β).re = 1 - w.re / β := by
      simp only [Complex.sub_re, Complex.one_re, Complex.div_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.normSq_ofReal]
      field_simp; ring
    rw [hre]; linarith [div_nonpos_of_nonpos_of_nonneg hw_re hβ.le]
  rw [← TauCeti.mul_cpow_of_re_pos hA hB]
  have hprod : (1 - Complex.I * u / r) * (1 - w / β) = 1 - Complex.I * u / β := by
    have hrexp : r * Real.exp (-a * s) = r - β := by
      have hs' : (0 : ℝ) < s := NNReal.coe_pos.mpr hs
      have h1 : 1 - Real.exp (-(a * s)) ≠ 0 :=
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne'
      dsimp [r, β]
      rw [cirRate_def, cirInfRate_def, neg_mul]
      field_simp [h1, ha.ne', hε.ne']
      ring
    have hru : (r : ℂ) - Complex.I * u ≠ 0 := sub_ne_zero_of_re_lt (by simpa using hr)
    have hrexpC : (r : ℂ) * (Real.exp (-a * s) : ℂ) = r - β := by exact_mod_cast hrexp
    have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    dsimp [w]
    calc (1 - Complex.I * u / r) *
          (1 - Complex.I * u * r * Real.exp (-a * s) / (r - Complex.I * u) / β)
        = ((r - Complex.I * u) / r) *
            ((β * (r - Complex.I * u) - Complex.I * u * (r * Real.exp (-a * s))) /
              ((r - Complex.I * u) * β)) := by field_simp [hrC, hβC, hru]
      _ = ((r - Complex.I * u) / r) *
            ((β * (r - Complex.I * u) - Complex.I * u * (r - β)) / ((r - Complex.I * u) * β)) := by
          rw [hrexpC]
      _ = 1 - Complex.I * u / β := by field_simp [hrC, hβC, hru]; ring
  rw [hprod, ← charFun_gammaMeasure (cirShape_pos hb hε) hβ u]

private lemma tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ≥0 ↦ Real.exp (-a * t)) atTop (𝓝 0) := by
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hneg : Tendsto (fun t : ℝ≥0 ↦ -a * (t : ℝ)) atTop atBot :=
    tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr ha) hcoe
  exact Real.tendsto_exp_atBot.comp hneg

private lemma tendsto_cirRate_atTop {a ε : ℝ} (ha : 0 < a) :
    Tendsto (cirRate a ε) atTop (𝓝 (cirInfRate a ε)) := by
  have h1 : Tendsto (fun t : ℝ≥0 ↦ 1 - Real.exp (-a * t)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_exp_neg_mul_atTop ha)
  have hdiv := (tendsto_const_nhds (x := 2 * a / ε ^ 2)).div h1 one_ne_zero
  have heq : cirRate a ε = fun t : ℝ≥0 ↦ (2 * a / ε ^ 2) / (1 - Real.exp (-a * t)) :=
    funext (cirRate_def a ε)
  rw [heq, cirInfRate_def]
  simpa only [Pi.div_def, div_one] using hdiv

private lemma tendsto_charFun_cirTransitionKernel_atTop {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (x u : ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ charFun (cirTransitionKernel a b ε t x) u) atTop
      (𝓝 (charFun (cirStationaryMeasure a b ε) u)) := by
  wlog hx : 0 ≤ x
  · have hev : ∀ᶠ t : ℝ≥0 in atTop,
        charFun (cirTransitionKernel a b ε t x) u =
          charFun (cirTransitionKernel a b ε t 0) u := by
      filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
      rw [cirTransitionKernel_of_nonpos ha hb hε ht (le_of_not_ge hx)]
    exact (this ha hb hε 0 u le_rfl).congr' (hev.mono fun _ h ↦ h.symm)
  set β : ℝ := cirInfRate a ε
  have hβ : 0 < β := cirInfRate_pos ha hε
  have hr_lim : Tendsto (fun t : ℝ≥0 ↦ (cirRate a ε t : ℂ)) atTop (𝓝 (β : ℂ)) :=
    (Complex.continuous_ofReal.tendsto β).comp (tendsto_cirRate_atTop ha)
  have hexp_lim : Tendsto (fun t : ℝ≥0 ↦ ((Real.exp (-a * t) : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp (tendsto_exp_neg_mul_atTop ha)
  have hbase_lim : Tendsto (fun t : ℝ≥0 ↦ (1 : ℂ) - Complex.I * u / (cirRate a ε t : ℂ))
      atTop (𝓝 ((1 : ℂ) - Complex.I * u / (β : ℂ))) :=
    tendsto_const_nhds.sub
      (tendsto_const_nhds.div hr_lim (Complex.ofReal_ne_zero.mpr hβ.ne'))
  have hslit : (1 : ℂ) - Complex.I * u / (β : ℂ) ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left; simp [Complex.div_re]
  have hcpow_lim : Tendsto
      (fun t : ℝ≥0 ↦ (1 - Complex.I * u / (cirRate a ε t : ℂ)) ^ (-(2 * b / ε ^ 2 : ℂ)))
      atTop (𝓝 ((1 - Complex.I * u / (β : ℂ)) ^ (-(2 * b / ε ^ 2 : ℂ)))) :=
    (continuousAt_cpow_const hslit).tendsto.comp hbase_lim
  have hden_ne : (β : ℂ) - Complex.I * u ≠ 0 := sub_ne_zero_of_re_lt (by simpa using hβ)
  have harg_lim : Tendsto
      (fun t : ℝ≥0 ↦ Complex.I * u * (cirRate a ε t : ℂ) * x * (Real.exp (-a * t) : ℂ) /
        ((cirRate a ε t : ℂ) - Complex.I * u)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun t : ℝ≥0 ↦
        Complex.I * u * (cirRate a ε t : ℂ) * x * (Real.exp (-a * t) : ℂ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (((tendsto_const_nhds.mul hr_lim).mul_const (x : ℂ)).mul hexp_lim)
    simpa only [Pi.div_def, zero_div] using hnum.div (hr_lim.sub tendsto_const_nhds) hden_ne
  have hcexp_lim : Tendsto
      (fun t : ℝ≥0 ↦ Complex.exp
        (Complex.I * u * cirRate a ε t * x * (Real.exp (-a * t) : ℂ) /
          (cirRate a ε t - Complex.I * u))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.exp_zero] using
      (Complex.continuous_exp.tendsto 0).comp harg_lim
  have hcf_lim := hcpow_lim.mul hcexp_lim
  rw [mul_one] at hcf_lim
  have hst : (1 - Complex.I * u / (β : ℂ)) ^ (-(2 * b / ε ^ 2 : ℂ)) =
      charFun (cirStationaryMeasure a b ε) u := by
    rw [cirStationaryMeasure_def, charFun_gammaMeasure (cirShape_pos hb hε) hβ u, cirShape_def]
    push_cast; rfl
  rw [hst] at hcf_lim
  refine hcf_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  exact (charFun_cirTransitionKernel ha hb hε ht hx u).symm

/-- Weak convergence of the CIR transition kernel `cirTransitionKernel a b ε t x` to
`cirStationaryMeasure a b ε` in `ProbabilityMeasure ℝ` as `t → ∞`. -/
theorem tendsto_probabilityMeasure_cirTransitionKernel_stationary {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (x : ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ (cirTransitionKernel a b ε t x).toProbabilityMeasure)
      atTop (𝓝 (⟨cirStationaryMeasure a b ε,
        isProbabilityMeasure_cirStationaryMeasure ha hb hε⟩ : ProbabilityMeasure ℝ)) := by
  have hprob : IsProbabilityMeasure (cirStationaryMeasure a b ε) :=
    isProbabilityMeasure_cirStationaryMeasure ha hb hε
  refine Filter.tendsto_of_seq_tendsto fun τ hτ ↦ ?_
  refine MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun fun u ↦ ?_
  exact (tendsto_charFun_cirTransitionKernel_atTop ha hb hε x u).comp hτ

private lemma cirTransitionKernel_second_moment {a b ε : ℝ} {t : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun y : ℝ ↦ y ^ 2) (cirTransitionKernel a b ε t x) ∧
      ∫ y, y ^ 2 ∂(cirTransitionKernel a b ε t x) =
        (2 * cirRate a ε t)⁻¹ ^ 2 *
          (2 * (4 * b / ε ^ 2 + 2 * (2 * cirRate a ε t * x * Real.exp (-a * t))) +
            (4 * b / ε ^ 2 + 2 * cirRate a ε t * x * Real.exp (-a * t)) ^ 2) := by
  rw [cirTransitionKernel_apply ha hb hε ht]
  set r : ℝ := cirRate a ε t; set c : ℝ := (2 * r)⁻¹; set k : ℝ := 4 * b / ε ^ 2
  set l : ℝ≥0 := Real.toNNReal (2 * r * x * Real.exp (-a * t))
  set ν := noncentralChiSquaredMeasure k l
  have hr : 0 < r := cirRate_pos ha hε ht
  have hl : (l : ℝ) = 2 * r * x * Real.exp (-a * t) := Real.coe_toNNReal _ (by positivity)
  have hf : Measurable (fun w : ℝ ↦ c * w) := by fun_prop
  have hi2 : Integrable (fun w : ℝ ↦ (c * w) ^ 2) ν := by
    simpa [mul_pow] using (integrable_pow_noncentralChiSquaredMeasure k l 2).const_mul (c ^ 2)
  refine ⟨(integrable_map_measure (by fun_prop) hf.aemeasurable).mpr hi2, ?_⟩
  rw [integral_map hf.aemeasurable (by fun_prop)]
  have hi1 : Integrable (fun w : ℝ ↦ w) ν := integrable_id_noncentralChiSquaredMeasure k l
  have hiw2 : Integrable (fun w : ℝ ↦ w ^ 2) ν := integrable_pow_noncentralChiSquaredMeasure k l 2
  have hprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_noncentralChiSquaredMeasure (by positivity) l
  have hvar : variance id ν = ∫ w, (w - ∫ z, z ∂ν) ^ 2 ∂ν :=
    variance_eq_integral (μ := ν) (X := id) hi1.aemeasurable
  have hlin : ∫ w, (w - ∫ z, z ∂ν) ^ 2 ∂ν = ∫ w, w ^ 2 ∂ν - (∫ w, w ∂ν) ^ 2 := by
    have hsplit : ∀ w : ℝ, (w - ∫ z, z ∂ν) ^ 2 =
        (w ^ 2 - (2 * ∫ z, z ∂ν) * w) + (∫ z, z ∂ν) ^ 2 := fun w ↦ by ring
    have hisub : Integrable (fun w ↦ w ^ 2 - (2 * ∫ z, z ∂ν) * w) ν := hiw2.sub (hi1.const_mul _)
    simp_rw [hsplit]
    rw [integral_add hisub (integrable_const _),
      integral_sub (f := fun w ↦ w ^ 2) (g := fun w ↦ (2 * ∫ z, z ∂ν) * w) hiw2 (hi1.const_mul _),
      integral_const_mul, integral_const]
    simp [probReal_univ]; ring
  have hmul_sq : ∫ w, (c * w) ^ 2 ∂ν = c ^ 2 * ∫ w, w ^ 2 ∂ν := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [hmul_sq, show ∫ w, w ^ 2 ∂ν = variance id ν + (∫ w, w ∂ν) ^ 2 by linarith,
    variance_id_noncentralChiSquaredMeasure (by positivity) l,
    integral_id_noncentralChiSquaredMeasure (by positivity) l, hl]

private lemma tendsto_second_moment_cirTransitionKernel {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (x : ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ y, y ^ 2 ∂(cirTransitionKernel a b ε t x))
      atTop (𝓝 (cirShape b ε * (cirShape b ε + 1) / cirInfRate a ε ^ 2)) := by
  wlog hx : 0 ≤ x
  · refine (this ha hb hε 0 le_rfl).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    rw [cirTransitionKernel_of_nonpos ha hb hε ht (le_of_not_ge hx)]
  have hr_lim := tendsto_cirRate_atTop (ε := ε) ha
  have hl_lim : Tendsto (fun t : ℝ≥0 ↦ 2 * cirRate a ε t * x * Real.exp (-a * t)) atTop (𝓝 0) := by
    simpa using (((hr_lim.const_mul 2).mul_const x).mul (tendsto_exp_neg_mul_atTop ha))
  have hc_lim : Tendsto (fun t : ℝ≥0 ↦ (2 * cirRate a ε t)⁻¹ ^ 2) atTop
      (𝓝 ((2 * cirInfRate a ε)⁻¹ ^ 2)) :=
    ((hr_lim.const_mul 2).inv₀ (by have := cirInfRate_pos ha hε; positivity)).pow 2
  have hp_lim : Tendsto (fun t : ℝ≥0 ↦
      2 * (4 * b / ε ^ 2 + 2 * (2 * cirRate a ε t * x * Real.exp (-a * t))) +
        (4 * b / ε ^ 2 + 2 * cirRate a ε t * x * Real.exp (-a * t)) ^ 2)
      atTop (𝓝 (2 * (4 * b / ε ^ 2 + 2 * 0) + (4 * b / ε ^ 2 + 0) ^ 2)) :=
    ((tendsto_const_nhds.add (hl_lim.const_mul 2)).const_mul 2).add
      ((tendsto_const_nhds.add hl_lim).pow 2)
  have hprod := hc_lim.mul hp_lim
  rw [show (2 * cirInfRate a ε)⁻¹ ^ 2 * (2 * (4 * b / ε ^ 2 + 2 * 0) + (4 * b / ε ^ 2 + 0) ^ 2) =
      cirShape b ε * (cirShape b ε + 1) / cirInfRate a ε ^ 2 by
    rw [cirShape_def, cirInfRate_def]; field_simp [hε.ne', ha.ne']; ring] at hprod
  exact hprod.congr' ((eventually_gt_atTop (0 : ℝ≥0)).mono fun t ht ↦
    (cirTransitionKernel_second_moment ha hb hε ht hx).2.symm)

/-- Convergence of the CIR transition kernel `cirTransitionKernel a b ε t x` to
`cirStationaryMeasure a b ε` in `p`-Wasserstein extended distance for all `p ≤ 2` as `t → ∞`. -/
theorem tendsto_wassersteinEDist_cirTransitionKernel_stationary {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (x : ℝ) {p : ℝ≥0∞} (hp : p ≤ 2) :
    Tendsto (fun t : ℝ≥0 ↦
        wassersteinEDist p (cirTransitionKernel a b ε t x) (cirStationaryMeasure a b ε))
      atTop (𝓝 0) := by
  have h2 : Tendsto (fun t : ℝ≥0 ↦
      wassersteinEDist 2 (cirTransitionKernel a b ε t x) (cirStationaryMeasure a b ε))
      atTop (𝓝 0) := by
    have hprob : IsProbabilityMeasure (cirStationaryMeasure a b ε) :=
      isProbabilityMeasure_cirStationaryMeasure ha hb hε
    have hsq_eq (ν : Measure ℝ) (hν : Integrable (fun y : ℝ ↦ y ^ 2) ν) :
        ∫⁻ y : ℝ, edist (0 : ℝ) y ^ (2 : ℝ≥0∞).toReal ∂ν = ENNReal.ofReal (∫ y, y ^ 2 ∂ν) := by
      have hed : (fun y : ℝ ↦ edist (0 : ℝ) y ^ (2 : ℝ≥0∞).toReal) =
          fun y : ℝ ↦ ENNReal.ofReal (y ^ 2) := by
        ext y
        simp only [ENNReal.toReal_ofNat, edist_dist, dist_zero_left, Real.norm_eq_abs]
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg y) 2, sq_abs]
      rw [hed, ← ofReal_integral_eq_lintegral_ofReal hν (.of_forall fun _ ↦ sq_nonneg _)]
    have hst_int : Integrable (fun y : ℝ ↦ y ^ 2) (cirStationaryMeasure a b ε) := by
      rw [cirStationaryMeasure_def]
      exact integrable_pow_gammaMeasure (cirShape_pos hb hε) (cirInfRate_pos ha hε) 2
    have hst_val : ∫ y, y ^ 2 ∂(cirStationaryMeasure a b ε) =
        cirShape b ε * (cirShape b ε + 1) / cirInfRate a ε ^ 2 := by
      rw [cirStationaryMeasure_def]
      exact integral_sq_gammaMeasure (cirShape_pos hb hε) (cirInfRate_pos ha hε)
    have hst_ne :
        ∫⁻ y : ℝ, edist (0 : ℝ) y ^ (2 : ℝ≥0∞).toReal ∂(cirStationaryMeasure a b ε) ≠ ∞ := by
      rw [hsq_eq _ hst_int]; exact ENNReal.ofReal_ne_top
    have hlim_lintegral : Tendsto (fun t : ℝ≥0 ↦
        ∫⁻ y : ℝ, edist (0 : ℝ) y ^ (2 : ℝ≥0∞).toReal ∂(cirTransitionKernel a b ε t x))
        atTop (𝓝 (∫⁻ y : ℝ,
          edist (0 : ℝ) y ^ (2 : ℝ≥0∞).toReal ∂(cirStationaryMeasure a b ε))) := by
      have hconv : Tendsto
          (fun t : ℝ≥0 ↦ ENNReal.ofReal (∫ y, y ^ 2 ∂(cirTransitionKernel a b ε t x)))
          atTop (𝓝 (ENNReal.ofReal (cirShape b ε * (cirShape b ε + 1) / cirInfRate a ε ^ 2))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp
          (tendsto_second_moment_cirTransitionKernel ha hb hε x)
      rw [hsq_eq _ hst_int, hst_val]
      refine hconv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
      by_cases hx0 : 0 ≤ x
      · exact (hsq_eq _ (cirTransitionKernel_second_moment ha hb hε ht hx0).1).symm
      · have h0 := (cirTransitionKernel_second_moment ha hb hε ht le_rfl).1
        rw [← cirTransitionKernel_of_nonpos ha hb hε ht (le_of_not_ge hx0)] at h0
        exact (hsq_eq _ h0).symm
    exact TauCeti.tendsto_wassersteinEDist_of_tendsto_probabilityMeasure_of_tendsto_lintegral
      (p := 2) (by norm_num) (by norm_num)
      (tendsto_probabilityMeasure_cirTransitionKernel_stationary ha hb hε x) 0 hst_ne
      hlim_lintegral
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (.of_forall fun _ ↦ bot_le)
    (.of_forall fun t ↦ wassersteinEDist_mono_exponent hp _ _)

private lemma one_half_lt_div_sq {b ε : ℝ} (hε : 0 < ε) (hreg : ε < √(2 * b)) :
    1 / 2 < b / ε ^ 2 := by
  have hsq : ε * ε < √(2 * b) * √(2 * b) := mul_self_lt_mul_self hε.le hreg
  have h2b : 0 < 2 * b := by
    by_contra hle
    have : √(2 * b) = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hle)
    linarith
  rw [Real.mul_self_sqrt h2b.le, ← sq] at hsq
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

private lemma integrable_charFun_cirStationaryMeasure {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (hreg : ε < √(2 * b)) :
    Integrable (charFun (cirStationaryMeasure a b ε)) := by
  have hprob : IsProbabilityMeasure (cirStationaryMeasure a b ε) :=
    isProbabilityMeasure_cirStationaryMeasure ha hb hε
  have hβ : 0 < cirInfRate a ε := cirInfRate_pos ha hε
  have hint := TauCeti.integrable_one_add_sq_div_rpow (ν := cirInfRate a ε ^ 2) (s := b / ε ^ 2)
    (sq_pos_of_pos hβ) (one_half_lt_div_sq hε hreg)
  refine hint.mono' continuous_charFun.aestronglyMeasurable (.of_forall fun u ↦ ?_)
  rw [cirStationaryMeasure_def, charFun_gammaMeasure (cirShape_pos hb hε) hβ u]
  have heq : -(cirShape b ε : ℂ) = -(2 * ((b / ε ^ 2 : ℝ) : ℂ)) := by
    rw [cirShape_def]; push_cast; ring
  rw [heq]
  simpa only [mul_div_assoc'] using
    (norm_one_sub_I_mul_div_cpow (r := cirInfRate a ε) (u := u) (p := b / ε ^ 2) hβ).le

private lemma cirRate_le_cirRate_one {a ε : ℝ} {t : ℝ≥0}
    (ha : 0 < a) (hε : 0 < ε) (ht : 1 ≤ t) :
    cirRate a ε t ≤ cirRate a ε 1 := by
  rw [cirRate_def, cirRate_def]
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := ht
  have hexp : Real.exp (-a * t) ≤ Real.exp (-a * 1) := Real.exp_le_exp.mpr (by nlinarith)
  have hden1 : 0 < 1 - Real.exp (-a * (1 : ℝ≥0)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num; exact ha))
  have hden : 1 - Real.exp (-a * (1 : ℝ≥0)) ≤ 1 - Real.exp (-a * t) := by
    simpa using sub_le_sub_left hexp 1
  exact div_le_div_of_nonneg_left (by positivity) hden1 hden

private lemma rpow_cirRate_le_one {a b ε : ℝ} {t : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (ht : 1 ≤ t) (u : ℝ) :
    (1 + u ^ 2 / cirRate a ε t ^ 2) ^ (-(b / ε ^ 2)) ≤
      (1 + u ^ 2 / cirRate a ε 1 ^ 2) ^ (-(b / ε ^ 2)) := by
  have hrt_pos : 0 < cirRate a ε t := cirRate_pos ha hε (zero_lt_one.trans_le ht)
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.mpr (by positivity))
  have hsq_le : cirRate a ε t ^ 2 ≤ cirRate a ε 1 ^ 2 :=
    pow_le_pow_left₀ hrt_pos.le (cirRate_le_cirRate_one ha hε ht) 2
  exact add_le_add_right
    (div_le_div_of_nonneg_left (sq_nonneg u) (sq_pos_of_pos hrt_pos) hsq_le) 1

private lemma norm_charFun_cirTransitionKernel_le_one_env {a b ε : ℝ} {t : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (ht : 1 ≤ t) (x u : ℝ) :
    ‖charFun (cirTransitionKernel a b ε t x) u‖ ≤
      (1 + u ^ 2 / cirRate a ε 1 ^ 2) ^ (-(b / ε ^ 2)) :=
  (norm_charFun_cirTransitionKernel_le ha hb hε (zero_lt_one.trans_le ht) x u).trans
    (rpow_cirRate_le_one ha hb hε ht u)

private lemma integral_charFunDensity_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcf : Integrable (charFun μ)) :
    Integrable μ.charFunDensity ∧ ∫ y, μ.charFunDensity y = 1 := by
  have hden := Measure.eq_withDensity_charFunDensity hcf
  have hnn : ∀ y, 0 ≤ μ.charFunDensity y := Measure.charFunDensity_nonneg
  have hint : Integrable μ.charFunDensity := by
    refine ⟨Measure.continuous_charFunDensity.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hnn)]
    have h1 : (∫⁻ y, ENNReal.ofReal (μ.charFunDensity y)) =
        (volume.withDensity fun y ↦ ENNReal.ofReal (μ.charFunDensity y)) univ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    rw [h1, ← hden, measure_univ]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  have h2 := congrArg ENNReal.toReal (by
    calc ENNReal.ofReal (∫ y, μ.charFunDensity y)
        = ∫⁻ y, ENNReal.ofReal (μ.charFunDensity y) :=
          ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn)
      _ = (volume.withDensity fun y ↦ ENNReal.ofReal (μ.charFunDensity y)) univ := by
          rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
      _ = μ univ := by rw [← hden]
      _ = 1 := measure_univ)
  simpa [ENNReal.toReal_ofReal (integral_nonneg hnn)] using h2

private lemma tendsto_tvDist_of_tendsto_charFun_of_bound {μ : ℕ → Measure ℝ} {ν : Measure ℝ}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    {g : ℝ → ℝ} (hg : Integrable g) (hcf_ν : Integrable (charFun ν))
    (hbound : ∀ n u, ‖charFun (μ n) u‖ ≤ g u)
    (htend : ∀ u, Tendsto (fun n ↦ charFun (μ n) u) atTop (𝓝 (charFun ν u))) :
    Tendsto (fun n ↦ tvDist (μ n) ν) atTop (𝓝 0) := by
  have hcf_μ : ∀ n, Integrable (charFun (μ n)) := fun n ↦
    hg.mono' continuous_charFun.aestronglyMeasurable (.of_forall (hbound n))
  have hlim_pt : ∀ y : ℝ, Tendsto (fun n ↦ (μ n).charFunDensity y) atTop
      (𝓝 (ν.charFunDensity y)) := fun y ↦ by
    simp_rw [Measure.charFunDensity_def]
    refine tendsto_const_nhds.mul ((Complex.reCLM.continuous.tendsto _).comp ?_)
    refine tendsto_integral_of_dominated_convergence g ?_ hg ?_ (.of_forall fun u ↦ ?_)
    · exact fun _ ↦ ((Complex.continuous_exp.comp
        (by fun_prop)).mul continuous_charFun).aestronglyMeasurable
    · exact fun n ↦ .of_forall fun u ↦ (Measure.norm_cexp_mul_charFun ..).trans_le (hbound n u)
    · exact tendsto_const_nhds.mul (htend u)
  refine MeasureTheory.tendsto_tvDist_withDensity_of_tendsto_ae
    (fun n ↦ (integral_charFunDensity_eq_one (hcf_μ n)).1)
    (integral_charFunDensity_eq_one hcf_ν).1
    (fun _ ↦ .of_forall Measure.charFunDensity_nonneg)
    (.of_forall Measure.charFunDensity_nonneg)
    (fun n ↦ Measure.eq_withDensity_charFunDensity (hcf_μ n))
    (Measure.eq_withDensity_charFunDensity hcf_ν)
    (.of_forall hlim_pt) ?_
  simp only [fun n ↦ (integral_charFunDensity_eq_one (hcf_μ n)).2,
    (integral_charFunDensity_eq_one hcf_ν).2]
  exact tendsto_const_nhds

/-- Monotonicity (nonincreasing contraction) of the total-variation distance from
`cirTransitionKernel a b ε t x` to `cirStationaryMeasure a b ε`. -/
theorem antitone_tvDist_cirTransitionKernel_stationary {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (x : ℝ) :
    Antitone fun t : ℝ≥0 ↦ tvDist (cirTransitionKernel a b ε t x) (cirStationaryMeasure a b ε) := by
  intro s t hst
  dsimp only
  have hts : s + (t - s) = t := add_tsub_cancel_of_le hst
  conv_lhs =>
    rw [← hts, ← cirTransitionKernel_bind_cirTransitionKernel ha hb hε s (t - s) x,
      ← cirTransitionKernel_bind_stationary ha hb hε (t - s)]
  exact MeasureTheory.tvDist_bind_le (cirTransitionKernel a b ε (t - s))
    (cirTransitionKernel a b ε s x) (cirStationaryMeasure a b ε)

/-- Total-variation convergence of the CIR transition kernel `cirTransitionKernel a b ε t x`
to `cirStationaryMeasure a b ε` under the Feller regularity threshold `ε < √(2 * b)`. -/
theorem tendsto_tvDist_cirTransitionKernel_stationary {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (hreg : ε < √(2 * b)) (x : ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ tvDist (cirTransitionKernel a b ε t x) (cirStationaryMeasure a b ε))
      atTop (𝓝 0) := by
  refine Filter.tendsto_of_seq_tendsto fun τ hτ ↦ ?_
  set s : ℕ → ℝ≥0 := fun n ↦ max (τ n) 1
  have hs_ge : ∀ n, 1 ≤ s n := fun n ↦ le_max_right _ _
  have hs_top : Tendsto s atTop atTop := tendsto_atTop_mono (fun n ↦ le_max_left _ _) hτ
  have hprob : IsProbabilityMeasure (cirStationaryMeasure a b ε) :=
    isProbabilityMeasure_cirStationaryMeasure ha hb hε
  have hr1 : 0 < cirRate a ε 1 := cirRate_pos ha hε zero_lt_one
  have hg : Integrable (fun u : ℝ ↦ (1 + u ^ 2 / cirRate a ε 1 ^ 2) ^ (-(b / ε ^ 2))) :=
    TauCeti.integrable_one_add_sq_div_rpow (sq_pos_of_pos hr1) (one_half_lt_div_sq hε hreg)
  have hs_lim : Tendsto (fun n ↦ tvDist (cirTransitionKernel a b ε (s n) x)
      (cirStationaryMeasure a b ε)) atTop (𝓝 0) :=
    tendsto_tvDist_of_tendsto_charFun_of_bound hg
      (integrable_charFun_cirStationaryMeasure ha hb hε hreg)
      (fun n u ↦ norm_charFun_cirTransitionKernel_le_one_env ha hb hε (hs_ge n) x u)
      (fun u ↦ (tendsto_charFun_cirTransitionKernel_atTop ha hb hε x u).comp hs_top)
  exact hs_lim.congr'
    (Eventually.mono (hτ (Ici_mem_atTop 1)) fun _ hn ↦ by simp [s, max_eq_left (α := ℝ≥0) hn])

end StationaryAndErgodic

/-! ### 4. CIR SDE solution predicate and standard-axiom witnesses -/

section SolutionAndWitnesses

/-- **Cox–Ingersoll–Ross SDE solution**: `(X, B)` is an `ℱ`-Itô process on `(Ω, ℱ, P)` satisfying
`dX_t = (b - a X_t) dt + ε √(X_t) dB_t` with `P`-almost surely nonnegative trajectories, defined as
the mean-reverting specialization `IsCIRProcess ℱ B P b (-a) ε X`. -/
abbrev IsCIRSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (a b ε : ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  IsCIRProcess ℱ B P b (-a) ε X

/-- Equivalence characterization of `ProbabilityTheory.IsCIRSolution` with drift `b - a * X_t`. -/
theorem isCIRSolution_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {a b ε : ℝ} {X : ℝ≥0 → Ω → ℝ} :
    IsCIRSolution ℱ B P a b ε X ↔
      IsItoProcess ℱ B P X (fun t ω ↦ b - a * X t ω) (fun t ω ↦ ε * Real.sqrt (X t ω)) ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω := by
  rw [IsCIRSolution, isCIRProcess_iff]
  have hd : (fun (t : ℝ≥0) (ω : Ω) ↦ b + -a * X t ω) = fun t ω ↦ b - a * X t ω := by
    ext t ω; ring
  rw [hd]

/-- Underlying continuous Itô-process characterization of a CIR solution. -/
theorem IsCIRSolution.isItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {a b ε : ℝ} {X : ℝ≥0 → Ω → ℝ} (hX : IsCIRSolution ℱ B P a b ε X) :
    IsItoProcess ℱ B P X (fun t ω ↦ b - a * X t ω) (fun t ω ↦ ε * Real.sqrt (X t ω)) :=
  (isCIRSolution_iff.mp hX).1

/-- Almost-sure global pathwise nonnegativity of a CIR solution. -/
theorem IsCIRSolution.ae_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {a b ε : ℝ} {X : ℝ≥0 → Ω → ℝ} (hX : IsCIRSolution ℱ B P a b ε X) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω :=
  (isCIRSolution_iff.mp hX).2

/-- Zero-diffusion deterministic CIR solution `X_t = exp (-a t) x + (b / a) (1 - exp (-a t))`
for `ε = 0`, proved unconditionally under standard Lean axioms. -/
theorem isCIRSolution_zero_diffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hB_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {a b x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    IsCIRSolution ℱ B P a b 0
      (fun t _ ↦ Real.exp (-a * t) * x + (b / a) * (1 - Real.exp (-a * t))) := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (-a * u) * x + (b / a) * (1 - Real.exp (-a * u))
  have hf_cd : ContDiff ℝ 1 f := by dsimp [f]; fun_prop
  have hderiv : ∀ u : ℝ, deriv f u = b - a * f u := fun u ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -a * u) (-a) u := by
      simpa using (hasDerivAt_id u).const_mul (-a)
    have hf_d : HasDerivAt f (Real.exp (-a * u) * -a * x + b / a * (0 - Real.exp (-a * u) * -a))
        u := (hlin.exp.mul_const x).add (((hasDerivAt_const u 1).sub hlin.exp).const_mul (b / a))
    rw [hf_d.deriv]; dsimp [f]; field_simp [ha.ne']; ring
  have hito := IsItoProcess.of_contDiff_time (P := P) hB hB_cont hf_cd
  have hμ : (fun (t : ℝ≥0) (_ : Ω) ↦ deriv f (t : ℝ)) =
      fun (t : ℝ≥0) (_ : Ω) ↦ b - a * f (t : ℝ) := by ext t _; exact hderiv (t : ℝ)
  have hσ : (0 : ℝ≥0 → Ω → ℝ) = fun (t : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) * Real.sqrt (f (t : ℝ)) := by
    ext; simp
  rw [hμ, hσ] at hito
  refine isCIRSolution_iff.mpr ⟨hito, .of_forall fun _ t ↦ ?_⟩
  have hle1 : Real.exp (-a * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) t.coe_nonneg)
  exact add_nonneg (mul_nonneg (Real.exp_pos _).le hx)
    (mul_nonneg (div_nonneg hb ha.le) (sub_nonneg.mpr hle1))

/-- For zero immigration `b = 0`, the identically zero process solves `IsCIRSolution` for all
parameters `a, ε : ℝ` under standard Lean axioms. -/
theorem isCIRSolution_zero_immigration_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hB_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (a ε : ℝ) :
    IsCIRSolution ℱ B P a 0 ε 0 := by
  have hconst := IsItoProcess.const hB hB_cont (stronglyMeasurable_const (b := (0 : ℝ)))
  have hdrift : (fun (t : ℝ≥0) (ω : Ω) ↦ (0 : ℝ) - a * (0 : ℝ≥0 → Ω → ℝ) t ω) = 0 := by ext; simp
  have hdiff : (fun (t : ℝ≥0) (ω : Ω) ↦ ε * Real.sqrt ((0 : ℝ≥0 → Ω → ℝ) t ω)) = 0 := by
    ext; simp
  rw [isCIRSolution_iff, hdrift, hdiff]
  exact ⟨hconst, .of_forall fun _ _ ↦ le_rfl⟩

/-- The constant process `-1` cannot satisfy `IsCIRSolution` on a nontrivial probability space. -/
theorem not_isCIRSolution_neg_init {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (a b ε : ℝ) :
    ¬ IsCIRSolution ℱ B P a b ε (fun _ _ ↦ -1) := by
  intro hX
  obtain ⟨ω, hω⟩ := hX.ae_nonneg.exists
  linarith [hω 0]

/-- When immigration is strictly positive (`0 < b`), the zero process cannot satisfy
`IsCIRSolution`. -/
theorem not_isCIRSolution_zero_of_pos_immigration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    {a b ε : ℝ} (hb : 0 < b) :
    ¬ IsCIRSolution ℱ B P a b ε 0 := by
  intro hX
  have hB := hX.isItoProcess.isFilteredPreBrownian
  have hprob : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hσ0 : (fun (_ : ℝ≥0) (_ : Ω) ↦ ε * Real.sqrt 0) = 0 := by ext; simp
  have hloc := hB.localItoIntegral_zero_indist hX.isItoProcess.ae_continuous_W
  obtain ⟨ω, heq, h0⟩ := (hX.isItoProcess.eq_indist.and hloc).exists
  have h1 := heq 1
  have h01 := h0 1
  simp only [Pi.zero_apply, mul_zero, sub_zero, zero_add] at h1
  rw [hσ0, h01] at h1
  simp only [Pi.zero_apply, add_zero, setIntegral_const, TauCeti.nnvolume_Ioc, tsub_zero,
    ENNReal.coe_one, ENNReal.toReal_one, smul_eq_mul, one_mul, Measure.real_def] at h1
  linarith

/-- Non-degenerate stochastic Wiener-space witness for `IsCIRSolution` at `(a, b, ε) = (1, 1/4, 1)`
under standard Lean axioms. -/
theorem exists_nontrivial_isCIRSolution_stochastic :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (B X : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ B P ∧
      IsCIRSolution ℱ B P 1 (1 / 4) 1 X ∧ ¬ IsCIRSolution ℱ B P 1 0 1 X := by
  obtain ⟨Ω, mΩ, P, hP, _, ℱ, _, B, _, X, hΩ, _, hB, _, hX, _, hX0⟩ :=
    exists_nontrivial_squaredBessel_and_cir_witness
  exact ⟨Ω, mΩ, P, hP, ℱ, B, X, hΩ, hB, hX, hX0⟩

end SolutionAndWitnesses

/-! ### 5. Unconditional transition semigroup, marginals, transforms, and ergodicity -/

section TransitionSemigroupAndCorollaries

private lemma isCIRSolution_init_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {a b ε x : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsCIRSolution ℱ B P a b ε X) (hX0 : X 0 =ᵐ[P] fun _ ↦ x) :
    0 ≤ x := by
  have hprob : IsProbabilityMeasure P :=
    (hX.isItoProcess.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨ω, h1, h2⟩ := (hX.ae_nonneg.and hX0).exists
  linarith [h1 0, h2]

private lemma isCIRSolution_measurable_eval {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {a b ε : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsCIRSolution ℱ B P a b ε X) (t : ℝ≥0) :
    Measurable (X t) :=
  (hX.isItoProcess.stronglyAdapted_X t).measurable.mono (ℱ.le t) le_rfl

private lemma isCIRSolution_aemeasurable_eval {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {a b ε : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsCIRSolution ℱ B P a b ε X) (t : ℝ≥0) :
    AEMeasurable (X t) P :=
  (isCIRSolution_measurable_eval hX t).aemeasurable

/-- **Chapman–Kolmogorov transition law of CIR solutions** under standard Lean axioms: for
`0 < a`, `0 < b`, `0 < ε`, any `IsCIRSolution` satisfies
`P.map (X (t + s)) = (P.map (X t)).bind (cirTransitionKernel a b ε s)` for all `t, s : ℝ≥0`. -/
theorem isCIRSolution_map_add_eq_bind_cirTransitionKernel {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsCIRSolution ℱ B P a b ε X) (t s : ℝ≥0) :
    P.map (X (t + s)) = (P.map (X t)).bind (cirTransitionKernel a b ε s) := by
  have hprob : IsProbabilityMeasure P :=
    (hX.isItoProcess.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  rcases eq_zero_or_pos s with rfl | hs
  · rw [add_zero, cirTransitionKernel_zero_eq_id]
    change P.map (X t) = (P.map (X t)).bind Measure.dirac
    exact Measure.bind_dirac.symm
  have ht_lt : t < t + s := lt_add_of_pos_right t hs
  have hmt := isCIRSolution_measurable_eval hX t
  have hmts := isCIRSolution_measurable_eval hX (t + s)
  have hprob_t : IsProbabilityMeasure (P.map (X t)) :=
    (Measure.isProbabilityMeasure_map_iff hmt.aemeasurable).mpr hprob
  have hprob_ts : IsProbabilityMeasure (P.map (X (t + s))) :=
    (Measure.isProbabilityMeasure_map_iff hmts.aemeasurable).mpr hprob
  have hprob_bind : IsProbabilityMeasure ((P.map (X t)).bind (cirTransitionKernel a b ε s)) :=
    ⟨by rw [Measure.bind_apply .univ (cirTransitionKernel a b ε s).measurable.aemeasurable]
        simp [measure_univ]⟩
  have hnn_ts : ∀ᵐ y ∂(P.map (X (t + s))), 0 ≤ y := by
    rw [ae_map_iff hmts.aemeasurable measurableSet_Ici]
    exact hX.ae_nonneg.mono fun ω hω ↦ hω (t + s)
  have hnn_bind : ∀ᵐ y ∂((P.map (X t)).bind (cirTransitionKernel a b ε s)), 0 ≤ y := by
    have hset : {a : ℝ | ¬ 0 ≤ a} = (Set.Ici (0 : ℝ))ᶜ := by ext; simp
    have hz : ∀ z, cirTransitionKernel a b ε s z (Set.Ici (0 : ℝ))ᶜ = 0 := fun z ↦ by
      rw [← hset]; exact ae_iff.mp (ae_nonneg_cirTransitionKernel ha hb hε hs z)
    rw [ae_iff, hset, Measure.bind_apply measurableSet_Ici.compl
      (cirTransitionKernel a b ε s).measurable.aemeasurable]
    exact lintegral_eq_zero_iff (Measure.measurable_coe measurableSet_Ici.compl |>.comp
      (cirTransitionKernel a b ε s).measurable) |>.mpr (.of_forall hz)
  refine eq_of_integral_exp_neg_mul_eq hnn_ts hnn_bind fun θ hθ ↦ ?_
  set r : ℝ := cirRate a ε s
  have hr : 0 < r := cirRate_pos ha hε hs
  have hdiff : ((t + s : ℝ≥0) : ℝ) - t = (s : ℝ) := by push_cast; ring
  have heta : cirEta (-a) ε (((t + s : ℝ≥0) : ℝ) - t) = 2 * r * Real.exp (-a * s) := by
    rw [hdiff, cirEta_apply, ite_eq_right (neg_ne_zero.mpr ha.ne')]
    dsimp [r]; rw [cirRate_def]; field_simp [ha.ne', hε.ne']; ring
  let Aθ : ℝ := (1 + θ / r) ^ (-(2 * b / ε ^ 2))
  let Bθ : ℝ := θ * r * Real.exp (-a * s) / (r + θ)
  have hAθ_pos : 0 < Aθ := Real.rpow_pos_of_pos (by positivity) _
  have hAθ_le : Aθ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [div_nonneg hθ hr.le]) (neg_nonpos.mpr (by positivity))
  have hBθ_nn : 0 ≤ Bθ := by dsimp [Bθ]; positivity
  have hcond := condExp_exp_neg_mul_isCIRProcess hb.le hε hX ht_lt hθ
  have hint_Z : Integrable (fun ω ↦ Aθ * Real.exp (-Bθ * X t ω)) P :=
    Integrable.of_bound ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).measurable.comp hmt).aestronglyMeasurable 1
      (hX.ae_nonneg.mono fun ω hω ↦ by
        have hexp1 : Real.exp (-Bθ * X t ω) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hBθ_nn) (hω t))
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hAθ_pos, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_right hAθ_le (Real.exp_pos _).le).trans (by simpa using hexp1))
  have hL : ∫ y, Real.exp (-θ * y) ∂(P.map (X (t + s))) = ∫ ω, Aθ * Real.exp (-Bθ * X t ω) ∂P := by
    rw [integral_map hmts.aemeasurable (by fun_prop), ← integral_condExp (ℱ.le t)]
    refine integral_congr_ae (hcond.mono fun ω hω ↦ ?_)
    rw [hω]; dsimp only
    have h1 : 2 * θ * Real.exp (-a * (((t + s : ℝ≥0) : ℝ) - t)) /
        cirEta (-a) ε (((t + s : ℝ≥0) : ℝ) - t) = θ / r := by
      rw [heta, hdiff]; field_simp [hr.ne', (Real.exp_pos (-a * s)).ne']
    have h2 : -(θ * Real.exp (-a * (((t + s : ℝ≥0) : ℝ) - t)) / (1 + θ / r)) = -Bθ := by
      rw [hdiff]; dsimp [Bθ]; field_simp [hr.ne', (by positivity : r + θ ≠ 0)]
    rw [h1, h2]
  have hR : ∫ y, Real.exp (-θ * y) ∂((P.map (X t)).bind (cirTransitionKernel a b ε s)) =
      ∫ ω, Aθ * Real.exp (-Bθ * X t ω) ∂P := by
    have hg_meas : Measurable (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-θ * y))) := by fun_prop
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le) (by fun_prop),
      Measure.lintegral_bind (cirTransitionKernel a b ε s).measurable.aemeasurable
        hg_meas.aemeasurable,
      lintegral_map (hg_meas.lintegral_kernel (κ := cirTransitionKernel a b ε s)) hmt]
    have h_ae : (fun ω ↦ ∫⁻ y, ENNReal.ofReal (Real.exp (-θ * y))
        ∂(cirTransitionKernel a b ε s (X t ω))) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (Aθ * Real.exp (-Bθ * X t ω)) := by
      filter_upwards [hX.ae_nonneg] with ω hω
      have hi_c := integrable_cexp_cirTransitionKernel ha hb hε hs (X t ω) (z := (-θ : ℂ))
        (by simp; linarith)
      have hi_r : Integrable (fun y : ℝ ↦ Real.exp (-θ * y))
          (cirTransitionKernel a b ε s (X t ω)) :=
        hi_c.norm.congr (.of_forall fun y ↦ by dsimp only; rw [cexp_mul_norm_eq]; simp)
      rw [← ofReal_integral_eq_lintegral_ofReal hi_r (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      change ENNReal.ofReal (mgf id (cirTransitionKernel a b ε s (X t ω)) (-θ)) = _
      rw [mgf_id_cirTransitionKernel ha hb hε hs (hω t) (by linarith)]
      congr 1; dsimp [Aθ, Bθ, r]
      have h1 : 1 - -θ / cirRate a ε s = 1 + θ / cirRate a ε s := by ring
      have h2 : -θ * cirRate a ε s * X t ω * Real.exp (-a * s) / (cirRate a ε s - -θ) =
          -(θ * cirRate a ε s * Real.exp (-a * s) / (cirRate a ε s + θ)) * X t ω := by
        field_simp [(by positivity : cirRate a ε s + θ ≠ 0)]; ring
      rw [h1, h2]
    rw [lintegral_congr_ae h_ae,
      ← ofReal_integral_eq_lintegral_ofReal hint_Z (.of_forall fun _ ↦ by positivity),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]
  exact hL.trans hR.symm

/-- Exact marginal law `cirTransitionKernel a b ε t x` of a CIR solution starting a.s. at `x`. -/
theorem hasLaw_isCIRSolution_eval_of_ae_eq_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {a b ε x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) {X : ℝ≥0 → Ω → ℝ} (hX : IsCIRSolution ℱ B P a b ε X)
    (hX0 : X 0 =ᵐ[P] fun _ ↦ x) (t : ℝ≥0) :
    HasLaw (X t) (cirTransitionKernel a b ε t x) P := by
  have hprob : IsProbabilityMeasure P :=
    (hX.isItoProcess.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  have hmap0 : P.map (X 0) = Measure.dirac x := by
    rw [Measure.map_congr hX0, Measure.map_const, measure_univ, one_smul]
  have hadd := isCIRSolution_map_add_eq_bind_cirTransitionKernel ha hb hε hX 0 t
  rw [zero_add, hmap0, Measure.dirac_bind (cirTransitionKernel a b ε t).measurable] at hadd
  exact ⟨isCIRSolution_aemeasurable_eval hX t, hadd⟩

/-- Exponential integrability of `ω ↦ exp (z * X t ω)` for `z.re < cirRate a ε t`. -/
theorem integrable_cexp_isCIRSolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {a b ε x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsCIRSolution ℱ B P a b ε X) (hX0 : X 0 =ᵐ[P] fun _ ↦ x)
    {t : ℝ≥0} (ht : 0 < t) {z : ℂ} (hz : z.re < cirRate a ε t) :
    Integrable (fun ω ↦ Complex.exp (z * X t ω)) P := by
  have hlaw := hasLaw_isCIRSolution_eval_of_ae_eq_const ha hb hε hX hX0 t
  have hi := integrable_cexp_cirTransitionKernel ha hb hε ht x hz
  rw [← hlaw.map_eq] at hi; exact (integrable_map_measure (by fun_prop) hlaw.aemeasurable).mp hi

/-- Failure of exponential integrability of `ω ↦ exp (z * X t ω)` for `cirRate a ε t ≤ z.re`. -/
theorem not_integrable_cexp_isCIRSolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {a b ε x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsCIRSolution ℱ B P a b ε X) (hX0 : X 0 =ᵐ[P] fun _ ↦ x)
    {t : ℝ≥0} (ht : 0 < t) {z : ℂ} (hz : cirRate a ε t ≤ z.re) :
    ¬ Integrable (fun ω ↦ Complex.exp (z * X t ω)) P := by
  have hlaw := hasLaw_isCIRSolution_eval_of_ae_eq_const ha hb hε hX hX0 t
  have hni := not_integrable_cexp_cirTransitionKernel ha hb hε ht x hz
  rw [← hlaw.map_eq] at hni
  exact fun hi ↦ hni ((integrable_map_measure (by fun_prop) hlaw.aemeasurable).mpr hi)

/-- Exact complex MGF of a CIR solution starting a.s. at `x`. -/
theorem cir_complexMGF_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {a b ε x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsCIRSolution ℱ B P a b ε X) (hX0 : X 0 =ᵐ[P] fun _ ↦ x)
    {t : ℝ≥0} (ht : 0 < t) {z : ℂ} (hz : z.re < cirRate a ε t) :
    complexMGF (X t) P z =
      (1 - z / cirRate a ε t) ^ (-(2 * b / ε ^ 2 : ℂ)) *
        Complex.exp (z * cirRate a ε t * x * Real.exp (-a * t) / (cirRate a ε t - z)) := by
  have hlaw := hasLaw_isCIRSolution_eval_of_ae_eq_const ha hb hε hX hX0 t
  rw [← congrFun (complexMGF_id_map hlaw.aemeasurable) z, hlaw.map_eq]
  exact complexMGF_id_cirTransitionKernel ha hb hε ht (isCIRSolution_init_nonneg hX hX0) hz

/-- Exact characteristic function of a CIR solution starting a.s. at `x`. -/
theorem cir_charFun_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {a b ε x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsCIRSolution ℱ B P a b ε X) (hX0 : X 0 =ᵐ[P] fun _ ↦ x)
    {t : ℝ≥0} (ht : 0 < t) (u : ℝ) :
    charFun (P.map (X t)) u =
      (1 - Complex.I * u / cirRate a ε t) ^ (-(2 * b / ε ^ 2 : ℂ)) *
        Complex.exp (Complex.I * u * cirRate a ε t * x * Real.exp (-a * t) /
          (cirRate a ε t - Complex.I * u)) := by
  rw [(hasLaw_isCIRSolution_eval_of_ae_eq_const ha hb hε hX hX0 t).map_eq]
  exact charFun_cirTransitionKernel ha hb hε ht (isCIRSolution_init_nonneg hX hX0) u

/-- Exact real MGF of a CIR solution starting a.s. at `x`. -/
theorem cir_mgf_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {a b ε x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsCIRSolution ℱ B P a b ε X) (hX0 : X 0 =ᵐ[P] fun _ ↦ x)
    {t : ℝ≥0} (ht : 0 < t) {u : ℝ} (hu : u < cirRate a ε t) :
    mgf (X t) P u =
      (1 - u / cirRate a ε t) ^ (-(2 * b / ε ^ 2)) *
        Real.exp (u * cirRate a ε t * x * Real.exp (-a * t) / (cirRate a ε t - u)) := by
  have hlaw := hasLaw_isCIRSolution_eval_of_ae_eq_const ha hb hε hX hX0 t
  rw [← congrFun (mgf_id_map hlaw.aemeasurable) u, hlaw.map_eq]
  exact mgf_id_cirTransitionKernel ha hb hε ht (isCIRSolution_init_nonneg hX hX0) hu

/-- Uniform characteristic-function decay bound for any CIR solution at any time `0 < t`. -/
theorem cir_norm_charFun_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) {X : ℝ≥0 → Ω → ℝ} (hX : IsCIRSolution ℱ B P a b ε X)
    {t : ℝ≥0} (ht : 0 < t) (u : ℝ) :
    ‖charFun (P.map (X t)) u‖ ≤ (1 + u ^ 2 / cirRate a ε t ^ 2) ^ (-(b / ε ^ 2)) := by
  have hprob : IsProbabilityMeasure P :=
    (hX.isItoProcess.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  have hprob0 : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (isCIRSolution_aemeasurable_eval hX 0)).mpr hprob
  have hmap : P.map (X t) = (P.map (X 0)).bind (cirTransitionKernel a b ε t) := by
    simpa only [zero_add] using isCIRSolution_map_add_eq_bind_cirTransitionKernel ha hb hε hX 0 t
  rw [hmap, charFun_bind_kernel]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint_const : Integrable (fun _ : ℝ ↦ (1 + u ^ 2 / cirRate a ε t ^ 2) ^ (-(b / ε ^ 2)))
      (P.map (X 0)) := integrable_const _
  have hint_norm : Integrable (fun y ↦ ‖charFun (cirTransitionKernel a b ε t y) u‖)
      (P.map (X 0)) :=
    hint_const.mono'
      (measurable_charFun_kernel (cirTransitionKernel a b ε t) u).norm.aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_charFun_cirTransitionKernel_le ha hb hε ht y u)
  calc ∫ y, ‖charFun (cirTransitionKernel a b ε t y) u‖ ∂(P.map (X 0))
      ≤ ∫ _, (1 + u ^ 2 / cirRate a ε t ^ 2) ^ (-(b / ε ^ 2)) ∂(P.map (X 0)) :=
        integral_mono hint_norm hint_const
          (fun y ↦ norm_charFun_cirTransitionKernel_le ha hb hε ht y u)
    _ = (1 + u ^ 2 / cirRate a ε t ^ 2) ^ (-(b / ε ^ 2)) := by simp [probReal_univ]

/-- Exact first moment `𝔼[X_t] = e^{-at} x + (b/a)(1 - e^{-at})` of a CIR solution starting a.s.
at `x`. -/
theorem cir_integral_id {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {a b ε x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsCIRSolution ℱ B P a b ε X) (hX0 : X 0 =ᵐ[P] fun _ ↦ x) (t : ℝ≥0) :
    ∫ ω, X t ω ∂P = Real.exp (-a * t) * x + (b / a) * (1 - Real.exp (-a * t)) := by
  have hprob : IsProbabilityMeasure P :=
    (hX.isItoProcess.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  rcases eq_zero_or_pos t with rfl | ht
  · rw [integral_congr_ae hX0, integral_const]; simp [probReal_univ]
  have hlaw := hasLaw_isCIRSolution_eval_of_ae_eq_const ha hb hε hX hX0 t
  have hint_eq : ∫ ω, X t ω ∂P = ∫ y, y ∂(P.map (X t)) :=
    (integral_map hlaw.aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [hint_eq, hlaw.map_eq]
  exact integral_id_cirTransitionKernel ha hb hε ht (isCIRSolution_init_nonneg hX hX0)

/-- Stationarity of the Gamma law `cirStationaryMeasure a b ε` along any CIR solution. -/
theorem hasLaw_isCIRSolution_stationary {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsCIRSolution ℱ B P a b ε X)
    (hX0 : HasLaw (X 0) (cirStationaryMeasure a b ε) P) (t : ℝ≥0) :
    HasLaw (X t) (cirStationaryMeasure a b ε) P := by
  have hmap := isCIRSolution_map_add_eq_bind_cirTransitionKernel ha hb hε hX 0 t
  rw [zero_add, hX0.map_eq, cirTransitionKernel_bind_stationary ha hb hε t] at hmap
  exact ⟨isCIRSolution_aemeasurable_eval hX t, hmap⟩

/-- Monotonicity (nonincreasing contraction) of the total-variation distance from `P.map (X t)` to
the stationary Gamma measure along any CIR solution. -/
theorem antitone_tvDist_isCIRSolution_stationary {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) {X : ℝ≥0 → Ω → ℝ} (hX : IsCIRSolution ℱ B P a b ε X) :
    Antitone fun t : ℝ≥0 ↦ tvDist (P.map (X t)) (cirStationaryMeasure a b ε) := by
  intro s t hst
  dsimp only
  have hts : s + (t - s) = t := add_tsub_cancel_of_le hst
  conv_lhs =>
    rw [← hts, isCIRSolution_map_add_eq_bind_cirTransitionKernel ha hb hε hX s (t - s),
      ← cirTransitionKernel_bind_stationary ha hb hε (t - s)]
  exact MeasureTheory.tvDist_bind_le (cirTransitionKernel a b ε (t - s))
    (P.map (X s)) (cirStationaryMeasure a b ε)

/-- Total-variation convergence of `P.map (X t)` to `cirStationaryMeasure a b ε` for any CIR
solution under the Feller threshold `ε < √(2 * b)`. -/
theorem tendsto_tvDist_isCIRSolution_stationary {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (hreg : ε < √(2 * b))
    {X : ℝ≥0 → Ω → ℝ} (hX : IsCIRSolution ℱ B P a b ε X) :
    Tendsto (fun t : ℝ≥0 ↦ tvDist (P.map (X t)) (cirStationaryMeasure a b ε)) atTop (𝓝 0) := by
  have hprob : IsProbabilityMeasure P :=
    (hX.isItoProcess.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  have hprob0 : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (isCIRSolution_aemeasurable_eval hX 0)).mpr hprob
  refine Filter.tendsto_of_seq_tendsto fun τ hτ ↦ ?_
  set s : ℕ → ℝ≥0 := fun n ↦ max (τ n) 1
  have hs_ge : ∀ n, 1 ≤ s n := fun n ↦ le_max_right _ _
  have hs_top : Tendsto s atTop atTop := tendsto_atTop_mono (fun n ↦ le_max_left _ _) hτ
  have hprob_st : IsProbabilityMeasure (cirStationaryMeasure a b ε) :=
    isProbabilityMeasure_cirStationaryMeasure ha hb hε
  have hr1 : 0 < cirRate a ε 1 := cirRate_pos ha hε zero_lt_one
  have hg : Integrable (fun u : ℝ ↦ (1 + u ^ 2 / cirRate a ε 1 ^ 2) ^ (-(b / ε ^ 2))) :=
    TauCeti.integrable_one_add_sq_div_rpow (sq_pos_of_pos hr1) (one_half_lt_div_sq hε hreg)
  have hprob_sn : ∀ n, IsProbabilityMeasure (P.map (X (s n))) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff (isCIRSolution_aemeasurable_eval hX (s n))).mpr hprob
  have hbound : ∀ n u, ‖charFun (P.map (X (s n))) u‖ ≤
      (1 + u ^ 2 / cirRate a ε 1 ^ 2) ^ (-(b / ε ^ 2)) := fun n u ↦
    (cir_norm_charFun_le ha hb hε hX (zero_lt_one.trans_le (hs_ge n)) u).trans
      (rpow_cirRate_le_one ha hb hε (hs_ge n) u)
  have htend : ∀ u, Tendsto (fun n ↦ charFun (P.map (X (s n))) u) atTop
      (𝓝 (charFun (cirStationaryMeasure a b ε) u)) := by
    intro u
    have hbind_eq : ∀ n, charFun (P.map (X (s n))) u =
        ∫ y, charFun (cirTransitionKernel a b ε (s n) y) u ∂(P.map (X 0)) := by
      intro n
      have hmap : P.map (X (s n)) = (P.map (X 0)).bind (cirTransitionKernel a b ε (s n)) := by
        simpa only [zero_add] using
          isCIRSolution_map_add_eq_bind_cirTransitionKernel ha hb hε hX 0 (s n)
      rw [hmap, charFun_bind_kernel]
    simp_rw [hbind_eq]
    have hlim_const : Tendsto (fun n ↦ ∫ y, charFun (cirTransitionKernel a b ε (s n) y) u
        ∂(P.map (X 0))) atTop
        (𝓝 (∫ _, charFun (cirStationaryMeasure a b ε) u ∂(P.map (X 0)))) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦
          (measurable_charFun_kernel (cirTransitionKernel a b ε (s n)) u).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ .of_forall fun y ↦ norm_charFun_le_one u)
        (.of_forall fun y ↦ (tendsto_charFun_cirTransitionKernel_atTop ha hb hε y u).comp hs_top)
    simpa [probReal_univ] using hlim_const
  have hs_lim := tendsto_tvDist_of_tendsto_charFun_of_bound hg
    (integrable_charFun_cirStationaryMeasure ha hb hε hreg) hbound htend
  exact hs_lim.congr'
    (Eventually.mono (hτ (Ici_mem_atTop 1)) fun _ hn ↦ by simp [s, max_eq_left (α := ℝ≥0) hn])

end TransitionSemigroupAndCorollaries

/-! ### 6. Strong existence and pathwise uniqueness -/

section StrongExistence

/-- **Strong existence and pathwise uniqueness for the CIR SDE** (Fu–Li 2010, Theorem 5.1;
Ikeda–Watanabe 1981, Chapter IV, Theorem 3.2): on any filtered probability space satisfying the
usual conditions (`IsRightContinuous`, `IsComplete P`) carrying an a.s. continuous filtered Brownian
motion `B`, for `0 < a`, `0 ≤ b`, `0 ≤ eps` and any `F 0`-measurable a.s. nonnegative initial value
`xi`, there exists a pathwise-unique strong CIR solution `X` starting at `xi`. -/
theorem existsUnique_isCIRSolution.{u}
    {Omega : Type u} [MeasurableSpace Omega] {P : Measure Omega}
    {F : Filtration ℝ≥0 ‹MeasurableSpace Omega›}
    (hrc : F.IsRightContinuous) (hcomp : F.IsComplete P)
    {B : ℝ≥0 → Omega → ℝ} (hB : IsFilteredPreBrownianReal F B P)
    (hB_cont : ∀ᵐ w ∂P, Continuous (fun t ↦ B t w))
    {a b eps : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (heps : 0 ≤ eps)
    {xi : Omega → ℝ} (hxi_meas : StronglyMeasurable[F 0] xi) (hxi_nonneg : 0 ≤ᵐ[P] xi) :
    ∃ X : ℝ≥0 → Omega → ℝ,
      IsCIRSolution F B P a b eps X ∧ X 0 =ᵐ[P] xi ∧
        ∀ Y : ℝ≥0 → Omega → ℝ, IsCIRSolution F B P a b eps Y → Y 0 =ᵐ[P] xi → X ≡ᵐ[P] Y :=
  (And.intro (⟨hrc, hcomp, ha, heps⟩ : F.IsRightContinuous ∧ F.IsComplete P ∧ 0 < a ∧ 0 ≤ eps)
    (PaperLib.ProbabilityTheory.existsUnique_isCIRProcess hB hB_cont hb hxi_meas hxi_nonneg)).2

/-- Concrete canonical filtered probability space witness for the CIR SDE built on the completed
right-continuous natural filtration of `gluedWienerProcess` over `stdWienerInfinitePi`. -/
theorem exists_isCIRSolution_witness {a b ε x : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (_ : ℱ.IsRightContinuous) (_ : ℱ.IsComplete P)
      (B X : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ B P ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) ∧
        IsCIRSolution ℱ B P a b ε X ∧ X 0 =ᵐ[P] fun _ ↦ x := by
  let Ω₀ := ℕ → C(unitInterval, ℝ); let P₀ : Measure Ω₀ := stdWienerInfinitePi
  let hm : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ₀ := Filtration.natural gluedWienerProcess hm
  let ℱ : @Filtration (NullMeasurableSpace Ω₀ P₀) ℝ≥0 _ inferInstance :=
    (ℱ₀.nullAugment P₀).rightCont
  let B : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ := fun t ω ↦ gluedWienerProcess t ω
  have hprob : IsProbabilityMeasure P₀.completion :=
    ⟨by change (Measure.completion P₀) (univ : Set Ω₀) = 1; rw [Measure.completion_apply]; simp⟩
  have hcomp : ℱ.IsComplete P₀.completion :=
    ⟨fun s hs t ↦ Filtration.le_rightCont _ t _ (Filtration.measurableSet_nullAugment_of_null _ P₀
      t ((Measure.completion_apply P₀ (s : Set Ω₀)).symm.trans hs))⟩
  have hrc : ℱ.IsRightContinuous :=
    (inferInstance : ((ℱ₀.nullAugment P₀).rightCont).IsRightContinuous)
  have hB : @IsFilteredPreBrownianReal (NullMeasurableSpace Ω₀ P₀) inferInstance ℱ B
      P₀.completion :=
    isBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_rightCont_nullAugment_natural hm
  have hB_cont : ∀ᵐ ω ∂P₀.completion, Continuous (fun t ↦ B t ω) :=
    .of_forall fun ω ↦ continuous_gluedWienerProcess ω
  obtain ⟨X, hX, hX0, -⟩ :=
    @existsUnique_isCIRSolution (NullMeasurableSpace Ω₀ P₀) inferInstance P₀.completion ℱ hrc
      hcomp B hB hB_cont a b ε ha hb hε (fun _ ↦ x) stronglyMeasurable_const (.of_forall fun _ ↦ hx)
  have hnt : Nontrivial (NullMeasurableSpace Ω₀ P₀) := by
    let γ₀ : C(unitInterval, ℝ) := ⟨fun _ ↦ 0, continuous_const⟩
    let γ₁ : C(unitInterval, ℝ) := ⟨fun _ ↦ 1, continuous_const⟩
    refine ⟨⟨fun _ ↦ γ₀, fun _ ↦ γ₁, fun h ↦ ?_⟩⟩
    have h01 := congrArg (fun f : Ω₀ ↦ f 0 0) h; norm_num [γ₀, γ₁] at h01
  exact ⟨NullMeasurableSpace Ω₀ P₀, inferInstance, P₀.completion, hprob, ℱ, hrc, hcomp, B, X, hnt,
    hB, hB_cont, hX, hX0⟩

end StrongExistence

end ProbabilityTheory

end
