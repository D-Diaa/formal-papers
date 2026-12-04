module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Statistical QoS Exponents, Log-Moment Generating Function, and Epsilon-Effective Capacity

Foundational theory of statistical quality-of-service (QoS) exponents and finite-blocklength
effective capacity over fading channels:

1. **Statistical Delay-QoS Exponent** (`delayQoSExponent`, `HasDelayQoSExponent`): asymptotic
   exponential decay rate $\theta = \liminf_{q \to \infty} -\frac{\log P(Q > q)}{q}$ of the
   stationary queue-length tail probability and its upper exponential tail bound
   $P(Q > q) \le \exp(-(\theta - \delta) q)$ for large thresholds $q$.
2. **Error-Rate-QoS Exponent** (`errorRateQoSExponent`, `HasErrorRateQoSExponent`):
   blocklength-normalized asymptotic decay rate
   $\vartheta = \liminf_{n \to \infty} -\frac{\log \varepsilon(n)}{n}$ of the decoding error
   probability and its exponential error bound $\varepsilon(n) \le \exp(-n\vartheta)$.
3. **Service Process MGF, Log-MGF, and $\epsilon$-Effective Capacity** (`serviceIntegrand`,
   `serviceMGF`, `serviceLogMGF`, `epsEffectiveCapacity`): the finite-blocklength service
   moment-generating function
   $$M(\theta, \vartheta) = \mathbb{E}\!\left[e^{-n\vartheta} + (1 - e^{-n\vartheta})
   e^{-n\theta R(\vartheta)}\right],$$
   its log-moment generating function $\Lambda(\theta, \vartheta) = \log M(\theta, \vartheta)$,
   and $\epsilon$-effective capacity
   $\mathrm{EC}(\theta, \vartheta) = -\frac{1}{n\theta}\Lambda(\theta, \vartheta)$.
4. **Convexity and Quasi-Concavity Theorems**:
   - Convexity of $\theta \mapsto \Lambda(\theta, \vartheta)$ on $(0, \infty)$ via Hölder's
     inequality (`convexOn_serviceLogMGF_theta`), and antitonicity of
     $\theta \mapsto \mathrm{EC}(\theta, \vartheta)$ on $(0, \infty)$
     (`antitoneOn_epsEffectiveCapacity_theta`).
   - Convexity of $\vartheta \mapsto \Lambda(\theta, \vartheta)$ on $(0, \infty)$ for a fixed
     nonnegative rate process (`convexOn_serviceLogMGF_vartheta_fixedRate`).
   - Second-derivative convexity of the finite-blocklength normal-approximation error kernel
     $\varepsilon \mapsto \varepsilon + (1 - \varepsilon)\exp(\alpha z(\varepsilon) - \beta)$ on
     $(0, 1/2)$ (`secondDeriv_errorKernel_nonneg`, `convexOn_errorKernel`), integral lifting
     (`convexOn_integral_errorKernel`), quasi-convexity of
     $\vartheta \mapsto \Lambda(\theta, \vartheta)$ (`quasiconvexOn_serviceLogMGF_vartheta`), and
     quasi-concavity of $\vartheta \mapsto \mathrm{EC}(\theta, \vartheta)$
     (`quasiconcaveOn_epsEffectiveCapacity_vartheta`).
5. **Canonical Benchmarks**: explicit evaluations and non-vacuity witnesses on exponential queue
   tails, exponential error-rate sequences, deterministic channels, and elementary convex kernels.

## Main declarations

- `PaperLib.InformationTheory.delayQoSExponent`,
  `PaperLib.InformationTheory.HasDelayQoSExponent`,
  `PaperLib.InformationTheory.HasDelayQoSExponent.delayQoSExponent_eq`,
  `PaperLib.InformationTheory.HasDelayQoSExponent.eventually_measureReal_le_exp`.
- `PaperLib.InformationTheory.errorRateQoSExponent`,
  `PaperLib.InformationTheory.HasErrorRateQoSExponent`,
  `PaperLib.InformationTheory.HasErrorRateQoSExponent.errorRateQoSExponent_eq`,
  `PaperLib.InformationTheory.le_exp_neg_mul_of_le_neg_log_div`.
- `PaperLib.InformationTheory.serviceIntegrand`, `PaperLib.InformationTheory.serviceMGF`,
  `PaperLib.InformationTheory.serviceLogMGF`, `PaperLib.InformationTheory.epsEffectiveCapacity`,
  `PaperLib.InformationTheory.serviceMGF_pos`, `PaperLib.InformationTheory.exp_serviceLogMGF`,
  `PaperLib.InformationTheory.epsEffectiveCapacity_eq_neg_div`.
- `PaperLib.InformationTheory.convexOn_serviceLogMGF_theta`,
  `PaperLib.InformationTheory.antitoneOn_epsEffectiveCapacity_theta`,
  `PaperLib.InformationTheory.convexOn_serviceLogMGF_vartheta_fixedRate`.
- `PaperLib.InformationTheory.convexOn_errorKernel_of_deriv_nonpos`,
  `PaperLib.InformationTheory.secondDeriv_errorKernel_nonneg`,
  `PaperLib.InformationTheory.convexOn_errorKernel`,
  `PaperLib.InformationTheory.convexOn_integral_errorKernel`,
  `PaperLib.InformationTheory.quasiconvexOn_serviceLogMGF_vartheta`,
  `PaperLib.InformationTheory.quasiconcaveOn_epsEffectiveCapacity_vartheta`.
-/

public section

noncomputable section

open Filter MeasureTheory Set

namespace PaperLib.InformationTheory

/-! ### Statistical Delay-QoS Exponent -/

section DelayQoSExponent

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Statistical delay-QoS exponent $\theta$ of a queue-length random variable `Q` under measure
`P`, defined as $\liminf_{q \to \infty} -\frac{\log P(Q > q)}{q}$. -/
def delayQoSExponent (P : Measure Ω) (Q : Ω → ℝ) : ℝ :=
  Filter.liminf (fun q : ℝ ↦ -Real.log (P.real {ω | q < Q ω}) / q) Filter.atTop

/-- Predicate asserting that the queue-tail log-asymptotic ratio $-\frac{\log P(Q > q)}{q}$
converges to `θ` as `q → ∞`. -/
def HasDelayQoSExponent (P : Measure Ω) (Q : Ω → ℝ) (θ : ℝ) : Prop :=
  Filter.Tendsto (fun q : ℝ ↦ -Real.log (P.real {ω | q < Q ω}) / q) Filter.atTop (nhds θ)

/-- Definitional unfolding of `delayQoSExponent`. -/
lemma delayQoSExponent_def (P : Measure Ω) (Q : Ω → ℝ) :
    delayQoSExponent P Q =
      Filter.liminf (fun q : ℝ ↦ -Real.log (P.real {ω | q < Q ω}) / q) Filter.atTop := by
  rfl

/-- Characterization of `HasDelayQoSExponent` via `Filter.Tendsto`. -/
theorem hasDelayQoSExponent_iff (P : Measure Ω) (Q : Ω → ℝ) (θ : ℝ) :
    HasDelayQoSExponent P Q θ ↔
      Filter.Tendsto (fun q : ℝ ↦ -Real.log (P.real {ω | q < Q ω}) / q)
        Filter.atTop (nhds θ) := by
  rfl

/-- When the queue-tail log-ratio converges to `θ`, `delayQoSExponent P Q` equals `θ`. -/
theorem HasDelayQoSExponent.delayQoSExponent_eq {P : Measure Ω} {Q : Ω → ℝ} {θ : ℝ}
    (h : HasDelayQoSExponent P Q θ) : delayQoSExponent P Q = θ :=
  h.liminf_eq

/-- Uniqueness of the statistical delay-QoS exponent when the limit exists. -/
theorem HasDelayQoSExponent.unique {P : Measure Ω} {Q : Ω → ℝ} {θ₁ θ₂ : ℝ}
    (h₁ : HasDelayQoSExponent P Q θ₁) (h₂ : HasDelayQoSExponent P Q θ₂) : θ₁ = θ₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Under a probability measure, any existing statistical delay-QoS exponent is nonnegative. -/
theorem HasDelayQoSExponent.nonneg {P : Measure Ω} [IsProbabilityMeasure P] {Q : Ω → ℝ} {θ : ℝ}
    (h : HasDelayQoSExponent P Q θ) : 0 ≤ θ := by
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  have hlog : Real.log (P.real {ω | q < Q ω}) ≤ 0 :=
    Real.log_nonpos measureReal_nonneg measureReal_le_one
  exact div_nonneg (neg_nonneg.mpr hlog) hq.le

/-- Exponential queue-tail upper bound: if `HasDelayQoSExponent P Q θ`, then for every `δ > 0`,
eventually `P.real {ω | q < Q ω} ≤ Real.exp (-(θ - δ) * q)` as `q → ∞`. -/
theorem HasDelayQoSExponent.eventually_measureReal_le_exp {P : Measure Ω} {Q : Ω → ℝ} {θ : ℝ}
    (h : HasDelayQoSExponent P Q θ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℝ in Filter.atTop, P.real {ω | q < Q ω} ≤ Real.exp (-(θ - δ) * q) := by
  have hlt : θ - δ < θ := sub_lt_self θ hδ
  filter_upwards [h.eventually_const_lt hlt, eventually_gt_atTop (0 : ℝ)] with q hq hq_pos
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := P) (s := {ω | q < Q ω})) with hp0 | hp_pos
  · rw [← hp0]
    exact (Real.exp_pos _).le
  · have hmul : (θ - δ) * q ≤ -Real.log (P.real {ω | q < Q ω}) :=
      (le_div_iff₀ hq_pos).mp hq.le
    have hlog : Real.log (P.real {ω | q < Q ω}) ≤ -(θ - δ) * q := by linarith
    simpa [Real.exp_log hp_pos] using Real.exp_le_exp.mpr hlog

end DelayQoSExponent

/-! ### Error-Rate-QoS Exponent -/

section ErrorRateQoSExponent

/-- Error-rate-QoS exponent $\vartheta$ of a blocklength-indexed decoding error probability
sequence `ε : ℕ → ℝ`, defined as $\liminf_{n \to \infty} -\frac{\log \varepsilon(n)}{n}$. -/
def errorRateQoSExponent (ε : ℕ → ℝ) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ -Real.log (ε n) / n) Filter.atTop

/-- Predicate asserting that $-\frac{\log \varepsilon(n)}{n}$ converges to `ϑ` as `n → ∞`. -/
def HasErrorRateQoSExponent (ε : ℕ → ℝ) (ϑ : ℝ) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ -Real.log (ε n) / n) Filter.atTop (nhds ϑ)

/-- Definitional unfolding of `errorRateQoSExponent`. -/
lemma errorRateQoSExponent_def (ε : ℕ → ℝ) :
    errorRateQoSExponent ε =
      Filter.liminf (fun n : ℕ ↦ -Real.log (ε n) / n) Filter.atTop := by
  rfl

/-- Characterization of `HasErrorRateQoSExponent` via `Filter.Tendsto`. -/
theorem hasErrorRateQoSExponent_iff (ε : ℕ → ℝ) (ϑ : ℝ) :
    HasErrorRateQoSExponent ε ϑ ↔
      Filter.Tendsto (fun n : ℕ ↦ -Real.log (ε n) / n) Filter.atTop (nhds ϑ) := by
  rfl

/-- When $-\frac{\log \varepsilon(n)}{n}$ converges to `ϑ`, `errorRateQoSExponent ε` equals `ϑ`. -/
theorem HasErrorRateQoSExponent.errorRateQoSExponent_eq {ε : ℕ → ℝ} {ϑ : ℝ}
    (h : HasErrorRateQoSExponent ε ϑ) : errorRateQoSExponent ε = ϑ :=
  h.liminf_eq

/-- Uniqueness of the error-rate-QoS exponent when the limit exists. -/
theorem HasErrorRateQoSExponent.unique {ε : ℕ → ℝ} {ϑ₁ ϑ₂ : ℝ}
    (h₁ : HasErrorRateQoSExponent ε ϑ₁) (h₂ : HasErrorRateQoSExponent ε ϑ₂) : ϑ₁ = ϑ₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Exponential error-probability upper bound from a lower bound `ϑ ≤ -Real.log ε / n`. -/
theorem le_exp_neg_mul_of_le_neg_log_div {n : ℕ} {ε ϑ : ℝ}
    (h : ϑ ≤ -Real.log ε / n) (hn : 0 < n) (hε : 0 < ε) :
    ε ≤ Real.exp (-(n : ℝ) * ϑ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmul : ϑ * n ≤ -Real.log ε := (le_div_iff₀ hn').mp h
  have hlog : Real.log ε ≤ -(n : ℝ) * ϑ := by linarith
  simpa [Real.exp_log hε] using Real.exp_le_exp.mpr hlog

/-- Asymptotic exponential error-probability upper bound: if `HasErrorRateQoSExponent ε ϑ` and
eventually `0 ≤ ε n`, then for every `δ > 0`, eventually
`ε n ≤ Real.exp (-(n : ℝ) * (ϑ - δ))`. -/
theorem HasErrorRateQoSExponent.eventually_le_exp {ε : ℕ → ℝ} {ϑ : ℝ}
    (h : HasErrorRateQoSExponent ε ϑ) (hε_nonneg : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ ε n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, ε n ≤ Real.exp (-(n : ℝ) * (ϑ - δ)) := by
  have hlt : ϑ - δ < ϑ := sub_lt_self ϑ hδ
  filter_upwards [h.eventually_const_lt hlt, eventually_gt_atTop 0, hε_nonneg]
    with n hn hn_pos hεn
  rcases eq_or_lt_of_le hεn with h0 | hpos
  · rw [← h0]
    exact (Real.exp_pos _).le
  · exact le_exp_neg_mul_of_le_neg_log_div hn.le hn_pos hpos

/-- For probability-valued error sequences (`0 ≤ ε n ≤ 1` eventually), any existing error-rate-QoS
exponent is nonnegative. -/
theorem HasErrorRateQoSExponent.nonneg {ε : ℕ → ℝ} {ϑ : ℝ}
    (h : HasErrorRateQoSExponent ε ϑ)
    (hε : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ ε n ∧ ε n ≤ 1) : 0 ≤ ϑ := by
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_gt_atTop 0, hε] with n hn_pos ⟨h0, h1⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos h0 h1)) hn'.le

end ErrorRateQoSExponent

/-! ### Service Process MGF, Log-MGF, and Epsilon-Effective Capacity -/

section ServiceProcess

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Pointwise moment-generating integrand of the finite-blocklength service process with
blocklength `n`, achievable rate `r`, delay-QoS exponent `θ`, and error-rate-QoS exponent `ϑ`:
$$\exp(-n\vartheta) + (1 - \exp(-n\vartheta))\exp(-n\theta r).$$ -/
def serviceIntegrand (n : ℕ) (r θ ϑ : ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * ϑ) + (1 - Real.exp (-(n : ℝ) * ϑ)) * Real.exp (-(n : ℝ) * θ * r)

/-- Moment-generating function of the finite-blocklength service process with blocklength `n`,
rate kernel `R : Ω → ℝ → ℝ`, delay-QoS exponent `θ`, and error-rate-QoS exponent `ϑ`. -/
def serviceMGF (P : Measure Ω) (n : ℕ) (R : Ω → ℝ → ℝ) (θ ϑ : ℝ) : ℝ :=
  ∫ ω, serviceIntegrand n (R ω ϑ) θ ϑ ∂P

/-- Log-moment generating function $\Lambda(\theta, \vartheta)$ of the finite-blocklength service
process. -/
def serviceLogMGF (P : Measure Ω) (n : ℕ) (R : Ω → ℝ → ℝ) (θ ϑ : ℝ) : ℝ :=
  Real.log (serviceMGF P n R θ ϑ)

/-- $\epsilon$-effective capacity $\mathrm{EC}(\theta, \vartheta) =
-\frac{1}{n\theta}\Lambda(\theta, \vartheta)$ of the finite-blocklength service process. -/
def epsEffectiveCapacity (P : Measure Ω) (n : ℕ) (R : Ω → ℝ → ℝ) (θ ϑ : ℝ) : ℝ :=
  -(1 / ((n : ℝ) * θ)) * serviceLogMGF P n R θ ϑ

/-- Definitional unfolding of `serviceIntegrand`. -/
lemma serviceIntegrand_def (n : ℕ) (r θ ϑ : ℝ) :
    serviceIntegrand n r θ ϑ =
      Real.exp (-(n : ℝ) * ϑ) +
        (1 - Real.exp (-(n : ℝ) * ϑ)) * Real.exp (-(n : ℝ) * θ * r) := by
  rfl

/-- Definitional unfolding of `serviceMGF`. -/
lemma serviceMGF_def (P : Measure Ω) (n : ℕ) (R : Ω → ℝ → ℝ) (θ ϑ : ℝ) :
    serviceMGF P n R θ ϑ = ∫ ω, serviceIntegrand n (R ω ϑ) θ ϑ ∂P := by
  rfl

/-- Definitional unfolding of `serviceLogMGF`. -/
lemma serviceLogMGF_def (P : Measure Ω) (n : ℕ) (R : Ω → ℝ → ℝ) (θ ϑ : ℝ) :
    serviceLogMGF P n R θ ϑ = Real.log (serviceMGF P n R θ ϑ) := by
  rfl

/-- Definitional unfolding of `epsEffectiveCapacity`. -/
lemma epsEffectiveCapacity_def (P : Measure Ω) (n : ℕ) (R : Ω → ℝ → ℝ) (θ ϑ : ℝ) :
    epsEffectiveCapacity P n R θ ϑ =
      -(1 / ((n : ℝ) * θ)) * serviceLogMGF P n R θ ϑ := by
  rfl

/-- Alternative representation of `serviceIntegrand` isolating the `exp(-n * θ * r)` factor:
`exp(-n * θ * r) + (1 - exp(-n * θ * r)) * exp(-n * ϑ)`. -/
lemma serviceIntegrand_eq_swap (n : ℕ) (r θ ϑ : ℝ) :
    serviceIntegrand n r θ ϑ =
      Real.exp (-(n : ℝ) * θ * r) +
        (1 - Real.exp (-(n : ℝ) * θ * r)) * Real.exp (-(n : ℝ) * ϑ) := by
  rw [serviceIntegrand_def]
  ring

/-- For `ϑ ≥ 0`, `serviceIntegrand n r θ ϑ` is strictly positive. -/
theorem serviceIntegrand_pos {n : ℕ} {r θ ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    0 < serviceIntegrand n r θ ϑ := by
  rw [serviceIntegrand_def]
  have h1 : Real.exp (-(n : ℝ) * ϑ) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hϑ)
  have h2 : 0 ≤ (1 - Real.exp (-(n : ℝ) * ϑ)) * Real.exp (-(n : ℝ) * θ * r) :=
    mul_nonneg (sub_nonneg.mpr h1) (Real.exp_pos _).le
  linarith [Real.exp_pos (-(n : ℝ) * ϑ)]

/-- For `ϑ ≥ 0`, `serviceIntegrand n r θ ϑ` is nonnegative. -/
theorem serviceIntegrand_nonneg {n : ℕ} {r θ ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    0 ≤ serviceIntegrand n r θ ϑ :=
  (serviceIntegrand_pos hϑ).le

/-- When `0 ≤ θ`, `0 ≤ ϑ`, and `0 ≤ r`, `serviceIntegrand n r θ ϑ ≤ 1`. -/
theorem serviceIntegrand_le_one {n : ℕ} {r θ ϑ : ℝ} (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hϑ : 0 ≤ ϑ) :
    serviceIntegrand n r θ ϑ ≤ 1 := by
  rw [serviceIntegrand_def]
  have h1 : Real.exp (-(n : ℝ) * ϑ) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hϑ)
  have h2 : Real.exp (-(n : ℝ) * θ * r) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (by
        have : 0 ≤ (n : ℝ) * θ * r := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hθ) hr
        linarith)
  nlinarith [sub_nonneg.mpr h1]

/-- At delay-QoS exponent `θ = 0`, `serviceIntegrand` reduces identically to `1`. -/
@[simp, grind =]
theorem serviceIntegrand_zero_theta (n : ℕ) (r ϑ : ℝ) :
    serviceIntegrand n r 0 ϑ = 1 := by
  simp [serviceIntegrand_def]

/-- At blocklength `n = 0`, `serviceIntegrand` reduces identically to `1`. -/
@[simp, grind =]
theorem serviceIntegrand_zero_blocklength (r θ ϑ : ℝ) :
    serviceIntegrand 0 r θ ϑ = 1 := by
  simp [serviceIntegrand_def]

/-- At error-rate-QoS exponent `ϑ = 0`, `serviceIntegrand` reduces identically to `1`. -/
@[simp, grind =]
theorem serviceIntegrand_zero_vartheta (n : ℕ) (r θ : ℝ) :
    serviceIntegrand n r θ 0 = 1 := by
  simp [serviceIntegrand_def]

/-- At `θ = 0`, `serviceMGF` equals the total measure `P.real Set.univ`. -/
theorem serviceMGF_zero_theta_eq_measureReal_univ (P : Measure Ω) (n : ℕ)
    (R : Ω → ℝ → ℝ) (ϑ : ℝ) :
    serviceMGF P n R 0 ϑ = P.real Set.univ := by
  simp [serviceMGF_def]

/-- Under a probability measure, `serviceMGF P n R 0 ϑ = 1`. -/
@[simp, grind =]
theorem serviceMGF_zero_theta (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (R : Ω → ℝ → ℝ) (ϑ : ℝ) :
    serviceMGF P n R 0 ϑ = 1 := by
  simp [serviceMGF_zero_theta_eq_measureReal_univ]

/-- Under a probability measure, `serviceLogMGF P n R 0 ϑ = 0`. -/
@[simp, grind =]
theorem serviceLogMGF_zero_theta (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (R : Ω → ℝ → ℝ) (ϑ : ℝ) :
    serviceLogMGF P n R 0 ϑ = 0 := by
  simp [serviceLogMGF_def]

/-- At blocklength `n = 0`, `epsEffectiveCapacity` vanishes identically. -/
@[simp, grind =]
theorem epsEffectiveCapacity_zero_blocklength (P : Measure Ω) (R : Ω → ℝ → ℝ) (θ ϑ : ℝ) :
    epsEffectiveCapacity P 0 R θ ϑ = 0 := by
  simp [epsEffectiveCapacity_def]

/-- At delay-QoS exponent `θ = 0`, `epsEffectiveCapacity` vanishes identically. -/
@[simp, grind =]
theorem epsEffectiveCapacity_zero_theta (P : Measure Ω) (n : ℕ) (R : Ω → ℝ → ℝ) (ϑ : ℝ) :
    epsEffectiveCapacity P n R 0 ϑ = 0 := by
  simp [epsEffectiveCapacity_def]

/-- Under a probability measure, `epsEffectiveCapacity` at `ϑ = 0` equals `0`. -/
@[simp, grind =]
theorem epsEffectiveCapacity_zero_vartheta (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (R : Ω → ℝ → ℝ) (θ : ℝ) :
    epsEffectiveCapacity P n R θ 0 = 0 := by
  simp [epsEffectiveCapacity_def, serviceLogMGF_def, serviceMGF_def]

/-- Integrability of `serviceIntegrand` on a finite measure space follows from integrability of
the exponential service factor `ω ↦ Real.exp (-(n : ℝ) * θ * R ω ϑ)`. -/
theorem integrable_serviceIntegrand {P : Measure Ω} [IsFiniteMeasure P] (n : ℕ)
    (R : Ω → ℝ → ℝ) (θ ϑ : ℝ)
    (hint : Integrable (fun ω ↦ Real.exp (-(n : ℝ) * θ * R ω ϑ)) P) :
    Integrable (fun ω ↦ serviceIntegrand n (R ω ϑ) θ ϑ) P :=
  (integrable_const (Real.exp (-(n : ℝ) * ϑ))).add
    (hint.const_mul (1 - Real.exp (-(n : ℝ) * ϑ)))

/-- Expansion of `serviceMGF` under a probability measure as a convex combination of `1` and
`∫ ω, Real.exp (-(n : ℝ) * θ * R ω ϑ) ∂P`. -/
theorem serviceMGF_eq_add_mul {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ)
    (R : Ω → ℝ → ℝ) (θ ϑ : ℝ)
    (hint : Integrable (fun ω ↦ Real.exp (-(n : ℝ) * θ * R ω ϑ)) P) :
    serviceMGF P n R θ ϑ =
      Real.exp (-(n : ℝ) * ϑ) +
        (1 - Real.exp (-(n : ℝ) * ϑ)) * ∫ ω, Real.exp (-(n : ℝ) * θ * R ω ϑ) ∂P := by
  rw [serviceMGF_def]
  simp_rw [serviceIntegrand_def]
  rw [integral_add (integrable_const _) (hint.const_mul _), integral_const, integral_const_mul]
  simp

/-- Total measure of `Set.univ` is strictly positive for any nonzero measure. -/
private lemma measure_univ_pos {P : Measure Ω} [NeZero P] : 0 < P Set.univ :=
  pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp (NeZero.ne P))

/-- Positivity of `serviceMGF` when `P ≠ 0`, `ϑ ≥ 0`, and the integrand is integrable. -/
theorem serviceMGF_pos {P : Measure Ω} [NeZero P] {n : ℕ} {R : Ω → ℝ → ℝ} {θ ϑ : ℝ}
    (hϑ : 0 ≤ ϑ) (hint : Integrable (fun ω ↦ serviceIntegrand n (R ω ϑ) θ ϑ) P) :
    0 < serviceMGF P n R θ ϑ := by
  rw [serviceMGF_def, integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun ω ↦ serviceIntegrand_nonneg hϑ) hint]
  have hsupp : Function.support (fun ω ↦ serviceIntegrand n (R ω ϑ) θ ϑ) = Set.univ := by
    ext ω
    simp [(serviceIntegrand_pos hϑ).ne']
  rw [hsupp]
  exact measure_univ_pos

/-- Exponential identity `Real.exp (serviceLogMGF P n R θ ϑ) = serviceMGF P n R θ ϑ`. -/
theorem exp_serviceLogMGF {P : Measure Ω} [NeZero P] {n : ℕ} {R : Ω → ℝ → ℝ} {θ ϑ : ℝ}
    (hϑ : 0 ≤ ϑ) (hint : Integrable (fun ω ↦ serviceIntegrand n (R ω ϑ) θ ϑ) P) :
    Real.exp (serviceLogMGF P n R θ ϑ) = serviceMGF P n R θ ϑ :=
  Real.exp_log (serviceMGF_pos hϑ hint)

/-- Quotient form of `epsEffectiveCapacity`. -/
theorem epsEffectiveCapacity_eq_neg_div (P : Measure Ω) (n : ℕ) (R : Ω → ℝ → ℝ) (θ ϑ : ℝ) :
    epsEffectiveCapacity P n R θ ϑ = -serviceLogMGF P n R θ ϑ / ((n : ℝ) * θ) := by
  rw [epsEffectiveCapacity_def]
  ring

/-- Under a probability measure, nonnegative rates (`∀ ω, 0 ≤ R ω ϑ`) and `0 ≤ θ, 0 ≤ ϑ` yield
`serviceMGF P n R θ ϑ ≤ 1`. -/
theorem serviceMGF_le_one {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {R : Ω → ℝ → ℝ} {θ ϑ : ℝ} (hR_meas : AEStronglyMeasurable (fun ω ↦ R ω ϑ) P)
    (hR_nonneg : ∀ ω, 0 ≤ R ω ϑ) (hθ : 0 ≤ θ) (hϑ : 0 ≤ ϑ) :
    serviceMGF P n R θ ϑ ≤ 1 := by
  have hint : Integrable (fun ω ↦ serviceIntegrand n (R ω ϑ) θ ϑ) P := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
    · exact ((continuous_const.add (continuous_const.mul
        (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)))).comp_aestronglyMeasurable
        hR_meas)
    · rw [Real.norm_of_nonneg (serviceIntegrand_nonneg hϑ)]
      exact serviceIntegrand_le_one (hR_nonneg ω) hθ hϑ
  calc
    serviceMGF P n R θ ϑ = ∫ ω, serviceIntegrand n (R ω ϑ) θ ϑ ∂P := rfl
    _ ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
      integral_mono hint (integrable_const 1) fun ω ↦
        serviceIntegrand_le_one (hR_nonneg ω) hθ hϑ
    _ = 1 := by simp

/-- Under a probability measure, nonnegative rates (`∀ ω, 0 ≤ R ω ϑ`) and `0 ≤ θ, 0 ≤ ϑ` yield
nonnegative $\epsilon$-effective capacity. -/
theorem epsEffectiveCapacity_nonneg {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {R : Ω → ℝ → ℝ} {θ ϑ : ℝ} (hR_meas : AEStronglyMeasurable (fun ω ↦ R ω ϑ) P)
    (hR_nonneg : ∀ ω, 0 ≤ R ω ϑ) (hθ : 0 ≤ θ) (hϑ : 0 ≤ ϑ) :
    0 ≤ epsEffectiveCapacity P n R θ ϑ := by
  have hint : Integrable (fun ω ↦ serviceIntegrand n (R ω ϑ) θ ϑ) P := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
    · exact ((continuous_const.add (continuous_const.mul
        (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)))).comp_aestronglyMeasurable
        hR_meas)
    · rw [Real.norm_of_nonneg (serviceIntegrand_nonneg hϑ)]
      exact serviceIntegrand_le_one (hR_nonneg ω) hθ hϑ
  have hlog : serviceLogMGF P n R θ ϑ ≤ 0 :=
    Real.log_nonpos (serviceMGF_pos hϑ hint).le (serviceMGF_le_one hR_meas hR_nonneg hθ hϑ)
  rw [epsEffectiveCapacity_def]
  have h1 : -(1 / ((n : ℝ) * θ)) ≤ 0 :=
    neg_nonpos.mpr (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) hθ))
  exact mul_nonneg_of_nonpos_of_nonpos h1 hlog

end ServiceProcess

/-! ### Hölder Convexity Helpers -/

section HolderHelpers

/-- Pointwise weighted Young-Hölder inequality: for `x, y₁, y₂ ≥ 0` and `a, b ≥ 0` with
`a + b = 1`, `x + y₁ ^ a * y₂ ^ b ≤ (x + y₁) ^ a * (x + y₂) ^ b`. -/
private lemma add_mul_rpow_le {x y₁ y₂ a b : ℝ} (hx : 0 ≤ x) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    x + y₁ ^ a * y₂ ^ b ≤ (x + y₁) ^ a * (x + y₂) ^ b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have hxy₁ : 0 ≤ x + y₁ := add_nonneg hx hy₁
  have hxy₂ : 0 ≤ x + y₂ := add_nonneg hx hy₂
  rcases eq_or_lt_of_le hxy₁ with h1_zero | h1_pos
  · have hx0 : x = 0 := by linarith
    have hy10 : y₁ = 0 := by linarith
    simp [hx0, hy10, Real.zero_rpow ha_pos.ne']
  rcases eq_or_lt_of_le hxy₂ with h2_zero | h2_pos
  · have hx0 : x = 0 := by linarith
    have hy20 : y₂ = 0 := by linarith
    simp [hx0, hy20, Real.zero_rpow hb_pos.ne']
  have hx_bound := Real.geom_mean_le_arith_mean2_weighted ha hb
    (div_nonneg hx h1_pos.le) (div_nonneg hx h2_pos.le) hab
  have hy_bound := Real.geom_mean_le_arith_mean2_weighted ha hb
    (div_nonneg hy₁ h1_pos.le) (div_nonneg hy₂ h2_pos.le) hab
  rw [Real.div_rpow hx h1_pos.le, Real.div_rpow hx h2_pos.le] at hx_bound
  rw [Real.div_rpow hy₁ h1_pos.le, Real.div_rpow hy₂ h2_pos.le] at hy_bound
  have hsum :
      x ^ a / (x + y₁) ^ a * (x ^ b / (x + y₂) ^ b) +
        y₁ ^ a / (x + y₁) ^ a * (y₂ ^ b / (x + y₂) ^ b) ≤ 1 := by
    calc
      x ^ a / (x + y₁) ^ a * (x ^ b / (x + y₂) ^ b) +
          y₁ ^ a / (x + y₁) ^ a * (y₂ ^ b / (x + y₂) ^ b)
        ≤ (a * (x / (x + y₁)) + b * (x / (x + y₂))) +
            (a * (y₁ / (x + y₁)) + b * (y₂ / (x + y₂))) := add_le_add hx_bound hy_bound
      _ = a * ((x + y₁) / (x + y₁)) + b * ((x + y₂) / (x + y₂)) := by ring
      _ = a * 1 + b * 1 := by rw [div_self h1_pos.ne', div_self h2_pos.ne']
      _ = 1 := by linarith
  have hpow_x : x ^ a * x ^ b = x := by
    rw [← Real.rpow_add' hx (by linarith), hab, Real.rpow_one]
  have hden_pos : 0 < (x + y₁) ^ a * (x + y₂) ^ b :=
    mul_pos (Real.rpow_pos_of_pos h1_pos a) (Real.rpow_pos_of_pos h2_pos b)
  have hdiv : (x + y₁ ^ a * y₂ ^ b) / ((x + y₁) ^ a * (x + y₂) ^ b) ≤ 1 := by
    have heq :
        (x + y₁ ^ a * y₂ ^ b) / ((x + y₁) ^ a * (x + y₂) ^ b) =
          x ^ a / (x + y₁) ^ a * (x ^ b / (x + y₂) ^ b) +
            y₁ ^ a / (x + y₁) ^ a * (y₂ ^ b / (x + y₂) ^ b) := by
      nth_rw 1 [← hpow_x]
      ring
    rwa [heq]
  exact (div_le_one hden_pos).mp hdiv

/-- Membership in `Lp` for fractional powers `(u ω) ^ a` (`0 < a`) of nonnegative integrable
functions `u`. -/
private lemma memLp_rpow_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : Ω → ℝ} (hu_nonneg : ∀ ω, 0 ≤ u ω) (hu_int : Integrable u P)
    {a : ℝ} (ha : 0 < a) :
    MemLp (fun ω ↦ (u ω) ^ a) (ENNReal.ofReal (1 / a)) P := by
  have hp_pos : 0 < 1 / a := one_div_pos.mpr ha
  have hp_ne_zero : ENNReal.ofReal (1 / a) ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_ne_top : ENNReal.ofReal (1 / a) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable (fun ω ↦ (u ω) ^ a) P :=
    (Real.continuous_rpow_const ha.le).comp_aestronglyMeasurable hu_int.aestronglyMeasurable
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne_zero hp_ne_top hmeas).mpr ?_
  rw [ENNReal.toReal_ofReal hp_pos.le]
  have hcongr : (fun ω ↦ ‖(u ω) ^ a‖ₑ ^ (1 / a)) = fun ω ↦ ‖u ω‖ₑ := by
    ext ω
    have hpow_nonneg : 0 ≤ (u ω) ^ a := Real.rpow_nonneg (hu_nonneg ω) a
    rw [Real.eNorm_of_nonneg hpow_nonneg, Real.eNorm_of_nonneg (hu_nonneg ω),
      ENNReal.ofReal_rpow_of_nonneg hpow_nonneg hp_pos.le,
      ← Real.rpow_mul (hu_nonneg ω), mul_one_div_cancel ha.ne', Real.rpow_one]
  rw [hcongr]
  exact hu_int.2

/-- Hölder's inequality in weighted geometric-mean form for nonnegative integrable functions:
for `0 < a, 0 < b` with `a + b = 1`,
`∫ ω, (u₁ ω) ^ a * (u₂ ω) ^ b ∂P ≤ (∫ ω, u₁ ω ∂P) ^ a * (∫ ω, u₂ ω ∂P) ^ b`. -/
private lemma integral_rpow_mul_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u₁ u₂ : Ω → ℝ} (hu₁_nonneg : ∀ ω, 0 ≤ u₁ ω) (hu₂_nonneg : ∀ ω, 0 ≤ u₂ ω)
    (hu₁_int : Integrable u₁ P) (hu₂_int : Integrable u₂ P)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∫ ω, (u₁ ω) ^ a * (u₂ ω) ^ b ∂P ≤ (∫ ω, u₁ ω ∂P) ^ a * (∫ ω, u₂ ω ∂P) ^ b := by
  have ha_lt : a < 1 := by linarith
  have hpq : (1 / a).HolderConjugate (1 / b) := by
    refine Real.holderConjugate_iff.mpr ⟨(one_lt_one_div ha ha_lt), ?_⟩
    simp [hab]
  have hf := memLp_rpow_of_integrable hu₁_nonneg hu₁_int ha
  have hg := memLp_rpow_of_integrable hu₂_nonneg hu₂_int hb
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hu₁_nonneg ω) a)
    (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hu₂_nonneg ω) b) hf hg
  have hf_pow : (fun ω ↦ ((u₁ ω) ^ a) ^ (1 / a)) = u₁ := by
    ext ω
    rw [← Real.rpow_mul (hu₁_nonneg ω), mul_one_div_cancel ha.ne', Real.rpow_one]
  have hg_pow : (fun ω ↦ ((u₂ ω) ^ b) ^ (1 / b)) = u₂ := by
    ext ω
    rw [← Real.rpow_mul (hu₂_nonneg ω), mul_one_div_cancel hb.ne', Real.rpow_one]
  rw [hf_pow, hg_pow, one_div_one_div, one_div_one_div] at hholder
  exact hholder

/-- Integrability of the weighted geometric mean `(u₁ ω) ^ a * (u₂ ω) ^ b` for nonnegative
integrable functions `u₁, u₂` when `0 < a, 0 < b` and `a + b = 1`. -/
private lemma integrable_rpow_mul_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u₁ u₂ : Ω → ℝ} (hu₁_nonneg : ∀ ω, 0 ≤ u₁ ω) (hu₂_nonneg : ∀ ω, 0 ≤ u₂ ω)
    (hu₁_int : Integrable u₁ P) (hu₂_int : Integrable u₂ P)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    Integrable (fun ω ↦ (u₁ ω) ^ a * (u₂ ω) ^ b) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (u₁ ω) ^ a * (u₂ ω) ^ b) P :=
    ((Real.continuous_rpow_const ha.le).comp_aestronglyMeasurable hu₁_int.aestronglyMeasurable).mul
      ((Real.continuous_rpow_const hb.le).comp_aestronglyMeasurable hu₂_int.aestronglyMeasurable)
  refine Integrable.mono ((hu₁_int.const_mul a).add (hu₂_int.const_mul b)) hmeas ?_
  refine Eventually.of_forall fun ω ↦ ?_
  have hnonneg : 0 ≤ (u₁ ω) ^ a * (u₂ ω) ^ b :=
    mul_nonneg (Real.rpow_nonneg (hu₁_nonneg ω) a) (Real.rpow_nonneg (hu₂_nonneg ω) b)
  have hsum_nonneg : 0 ≤ a * u₁ ω + b * u₂ ω :=
    add_nonneg (mul_nonneg ha.le (hu₁_nonneg ω)) (mul_nonneg hb.le (hu₂_nonneg ω))
  have hle := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le
    (hu₁_nonneg ω) (hu₂_nonneg ω) hab
  simp only [Pi.add_apply, Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hsum_nonneg]
  exact hle

end HolderHelpers

/-! ### Convexity in Delay-QoS Exponent and Fixed-Rate Error-Rate Exponent -/

section ConvexityThetaAndFixedRate

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Convexity of the log-moment generating function `θ ↦ serviceLogMGF P n R θ ϑ` on `[0, ∞)`
for fixed `ϑ ≥ 0`, proved via Hölder's inequality. -/
theorem convexOn_Ici_serviceLogMGF_theta {P : Measure Ω} [IsFiniteMeasure P] (n : ℕ)
    (R : Ω → ℝ → ℝ) {ϑ : ℝ} (hϑ : 0 ≤ ϑ)
    (hint : ∀ θ ≥ 0, Integrable (fun ω ↦ Real.exp (-(n : ℝ) * θ * R ω ϑ)) P) :
    ConvexOn ℝ (Set.Ici 0) (fun θ ↦ serviceLogMGF P n R θ ϑ) := by
  refine ⟨convex_Ici 0, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ ?_⟩
  by_cases hP : P = 0
  · subst hP
    simp [serviceLogMGF_def, serviceMGF_def]
  have : NeZero P := ⟨hP⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have hθ₁₂ : 0 ≤ a * θ₁ + b * θ₂ := add_nonneg (mul_nonneg ha hθ₁) (mul_nonneg hb hθ₂)
  have hi₁ : Integrable (fun ω ↦ serviceIntegrand n (R ω ϑ) θ₁ ϑ) P :=
    integrable_serviceIntegrand n R θ₁ ϑ (hint θ₁ hθ₁)
  have hi₂ : Integrable (fun ω ↦ serviceIntegrand n (R ω ϑ) θ₂ ϑ) P :=
    integrable_serviceIntegrand n R θ₂ ϑ (hint θ₂ hθ₂)
  have hi₁₂ : Integrable (fun ω ↦ serviceIntegrand n (R ω ϑ) (a * θ₁ + b * θ₂) ϑ) P :=
    integrable_serviceIntegrand n R (a * θ₁ + b * θ₂) ϑ (hint (a * θ₁ + b * θ₂) hθ₁₂)
  have hε_pos : 0 < Real.exp (-(n : ℝ) * ϑ) := Real.exp_pos _
  have h1mε_nonneg : 0 ≤ 1 - Real.exp (-(n : ℝ) * ϑ) :=
    sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hϑ))
  have hpw : ∀ ω, serviceIntegrand n (R ω ϑ) (a * θ₁ + b * θ₂) ϑ ≤
      (serviceIntegrand n (R ω ϑ) θ₁ ϑ) ^ a * (serviceIntegrand n (R ω ϑ) θ₂ ϑ) ^ b := by
    intro ω
    rw [serviceIntegrand_def, serviceIntegrand_def, serviceIntegrand_def]
    have hexp_eq :
        (1 - Real.exp (-(n : ℝ) * ϑ)) * Real.exp (-(n : ℝ) * (a * θ₁ + b * θ₂) * R ω ϑ) =
          ((1 - Real.exp (-(n : ℝ) * ϑ)) * Real.exp (-(n : ℝ) * θ₁ * R ω ϑ)) ^ a *
            ((1 - Real.exp (-(n : ℝ) * ϑ)) * Real.exp (-(n : ℝ) * θ₂ * R ω ϑ)) ^ b := by
      rw [Real.mul_rpow h1mε_nonneg (Real.exp_pos _).le,
        Real.mul_rpow h1mε_nonneg (Real.exp_pos _).le,
        ← Real.exp_mul, ← Real.exp_mul]
      calc
        (1 - Real.exp (-(n : ℝ) * ϑ)) * Real.exp (-(n : ℝ) * (a * θ₁ + b * θ₂) * R ω ϑ)
          = (1 - Real.exp (-(n : ℝ) * ϑ)) *
              (Real.exp (-(n : ℝ) * θ₁ * R ω ϑ * a) *
                Real.exp (-(n : ℝ) * θ₂ * R ω ϑ * b)) := by
            rw [← Real.exp_add]
            congr 2
            ring
        _ = ((1 - Real.exp (-(n : ℝ) * ϑ)) ^ a * (1 - Real.exp (-(n : ℝ) * ϑ)) ^ b) *
              (Real.exp (-(n : ℝ) * θ₁ * R ω ϑ * a) *
                Real.exp (-(n : ℝ) * θ₂ * R ω ϑ * b)) := by
            rw [← Real.rpow_add' h1mε_nonneg (by linarith), hab, Real.rpow_one]
        _ = (1 - Real.exp (-(n : ℝ) * ϑ)) ^ a * Real.exp (-(n : ℝ) * θ₁ * R ω ϑ * a) *
              ((1 - Real.exp (-(n : ℝ) * ϑ)) ^ b * Real.exp (-(n : ℝ) * θ₂ * R ω ϑ * b)) := by
            ring
    rw [hexp_eq]
    exact add_mul_rpow_le hε_pos.le
      (mul_nonneg h1mε_nonneg (Real.exp_pos _).le)
      (mul_nonneg h1mε_nonneg (Real.exp_pos _).le) ha hb hab
  have hint_prod := integrable_rpow_mul_rpow
    (fun ω ↦ serviceIntegrand_nonneg hϑ) (fun ω ↦ serviceIntegrand_nonneg hϑ)
    hi₁ hi₂ ha_pos hb_pos hab
  have hmgf_le : serviceMGF P n R (a * θ₁ + b * θ₂) ϑ ≤
      (serviceMGF P n R θ₁ ϑ) ^ a * (serviceMGF P n R θ₂ ϑ) ^ b := by
    calc
      serviceMGF P n R (a * θ₁ + b * θ₂) ϑ
        = ∫ ω, serviceIntegrand n (R ω ϑ) (a * θ₁ + b * θ₂) ϑ ∂P := rfl
      _ ≤ ∫ ω, (serviceIntegrand n (R ω ϑ) θ₁ ϑ) ^ a *
            (serviceIntegrand n (R ω ϑ) θ₂ ϑ) ^ b ∂P := integral_mono hi₁₂ hint_prod hpw
      _ ≤ (serviceMGF P n R θ₁ ϑ) ^ a * (serviceMGF P n R θ₂ ϑ) ^ b :=
        integral_rpow_mul_rpow_le (fun ω ↦ serviceIntegrand_nonneg hϑ)
          (fun ω ↦ serviceIntegrand_nonneg hϑ) hi₁ hi₂ ha_pos hb_pos hab
  have hm₁ : 0 < serviceMGF P n R θ₁ ϑ := serviceMGF_pos hϑ hi₁
  have hm₂ : 0 < serviceMGF P n R θ₂ ϑ := serviceMGF_pos hϑ hi₂
  have hm₁₂ : 0 < serviceMGF P n R (a * θ₁ + b * θ₂) ϑ := serviceMGF_pos hϑ hi₁₂
  calc
    serviceLogMGF P n R (a * θ₁ + b * θ₂) ϑ
      = Real.log (serviceMGF P n R (a * θ₁ + b * θ₂) ϑ) := rfl
    _ ≤ Real.log ((serviceMGF P n R θ₁ ϑ) ^ a * (serviceMGF P n R θ₂ ϑ) ^ b) :=
      Real.log_le_log hm₁₂ hmgf_le
    _ = a * serviceLogMGF P n R θ₁ ϑ + b * serviceLogMGF P n R θ₂ ϑ := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hm₁ a).ne' (Real.rpow_pos_of_pos hm₂ b).ne',
        Real.log_rpow hm₁, Real.log_rpow hm₂]
      rfl

/-- Convexity of the log-moment generating function `θ ↦ serviceLogMGF P n R θ ϑ` on `(0, ∞)`
for fixed `ϑ ≥ 0`, proved via Hölder's inequality. -/
theorem convexOn_serviceLogMGF_theta {P : Measure Ω} [IsFiniteMeasure P] (n : ℕ)
    (R : Ω → ℝ → ℝ) {ϑ : ℝ} (hϑ : 0 ≤ ϑ)
    (hint : ∀ θ > 0, Integrable (fun ω ↦ Real.exp (-(n : ℝ) * θ * R ω ϑ)) P) :
    ConvexOn ℝ (Set.Ioi 0) (fun θ ↦ serviceLogMGF P n R θ ϑ) := by
  refine (convexOn_Ici_serviceLogMGF_theta n R hϑ ?_).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  intro θ hθ
  rcases eq_or_lt_of_le hθ with rfl | hpos
  · simp
  · exact hint θ hpos

/-- Antitonicity of the $\epsilon$-effective capacity `θ ↦ epsEffectiveCapacity P n R θ ϑ` on
`(0, ∞)` for fixed `ϑ ≥ 0` under a probability measure. -/
theorem antitoneOn_epsEffectiveCapacity_theta {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ)
    (R : Ω → ℝ → ℝ) {ϑ : ℝ} (hϑ : 0 ≤ ϑ)
    (hint : ∀ θ > 0, Integrable (fun ω ↦ Real.exp (-(n : ℝ) * θ * R ω ϑ)) P) :
    AntitoneOn (fun θ ↦ epsEffectiveCapacity P n R θ ϑ) (Set.Ioi 0) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun θ ↦ serviceLogMGF P n R θ ϑ) := by
    refine convexOn_Ici_serviceLogMGF_theta n R hϑ fun θ hθ ↦ ?_
    rcases eq_or_lt_of_le hθ with rfl | hpos
    · simp
    · exact hint θ hpos
  have hθ₁_pos : 0 < θ₁ := hθ₁
  have hθ₂_pos : 0 < θ₂ := hθ₂
  set a : ℝ := θ₁ / θ₂
  set b : ℝ := 1 - θ₁ / θ₂
  have ha_nonneg : 0 ≤ a := div_nonneg hθ₁_pos.le hθ₂_pos.le
  have hb_nonneg : 0 ≤ b := sub_nonneg.mpr ((div_le_one hθ₂_pos).mpr hle)
  have hab : a + b = 1 := by ring
  have hcomb : a * θ₂ = θ₁ := div_mul_cancel₀ θ₁ hθ₂_pos.ne'
  have hsec := hconv.2 (mem_Ici.mpr hθ₂_pos.le) (mem_Ici.mpr le_rfl) ha_nonneg hb_nonneg hab
  simp only [smul_eq_mul, serviceLogMGF_zero_theta, mul_zero, add_zero] at hsec
  rw [hcomb] at hsec
  have hdiv : serviceLogMGF P n R θ₁ ϑ / θ₁ ≤ serviceLogMGF P n R θ₂ ϑ / θ₂ := by
    rw [div_le_div_iff₀ hθ₁_pos hθ₂_pos]
    have hmul := mul_le_mul_of_nonneg_right hsec hθ₂_pos.le
    have hsimp : (θ₁ / θ₂ * serviceLogMGF P n R θ₂ ϑ) * θ₂ =
        serviceLogMGF P n R θ₂ ϑ * θ₁ := by
      field_simp [hθ₂_pos.ne']
    linarith
  dsimp only
  rw [epsEffectiveCapacity_eq_neg_div, epsEffectiveCapacity_eq_neg_div]
  have hneg : -serviceLogMGF P n R θ₂ ϑ / θ₂ ≤ -serviceLogMGF P n R θ₁ ϑ / θ₁ := by
    have : -(serviceLogMGF P n R θ₂ ϑ / θ₂) ≤ -(serviceLogMGF P n R θ₁ ϑ / θ₁) :=
      neg_le_neg hdiv
    simpa [neg_div] using this
  have hfinal := div_le_div_of_nonneg_right hneg hn_pos.le
  simpa [div_div, mul_comm] using hfinal

/-- Convexity of the log-moment generating function `ϑ ↦ serviceLogMGF P n (fun ω _ ↦ R₀ ω) θ ϑ`
on `(0, ∞)` for a fixed nonnegative rate random variable `R₀` (`∀ ω, 0 ≤ R₀ ω`) and `θ ≥ 0`,
proved via Hölder's inequality. -/
theorem convexOn_serviceLogMGF_vartheta_fixedRate {P : Measure Ω} [IsFiniteMeasure P] (n : ℕ)
    {θ : ℝ} (hθ : 0 ≤ θ) {R₀ : Ω → ℝ} (hR₀_meas : AEStronglyMeasurable R₀ P)
    (hR₀_nonneg : ∀ ω, 0 ≤ R₀ ω) :
    ConvexOn ℝ (Set.Ioi 0) (fun ϑ ↦ serviceLogMGF P n (fun ω _ ↦ R₀ ω) θ ϑ) := by
  refine ⟨convex_Ioi 0, fun ϑ₁ hϑ₁ ϑ₂ hϑ₂ a b ha hb hab ↦ ?_⟩
  by_cases hP : P = 0
  · subst hP
    simp [serviceLogMGF_def, serviceMGF_def]
  have : NeZero P := ⟨hP⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have hϑ₁_pos : 0 < ϑ₁ := hϑ₁
  have hϑ₂_pos : 0 < ϑ₂ := hϑ₂
  have hϑ₁₂_pos : 0 < a * ϑ₁ + b * ϑ₂ := add_pos (mul_pos ha_pos hϑ₁_pos) (mul_pos hb_pos hϑ₂_pos)
  have hint_fn : ∀ ϑ : ℝ, 0 ≤ ϑ →
      Integrable (fun ω ↦ serviceIntegrand n (R₀ ω) θ ϑ) P := by
    intro ϑ hϑ
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
    · exact ((continuous_const.add (continuous_const.mul
        (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)))).comp_aestronglyMeasurable
        hR₀_meas)
    · rw [Real.norm_of_nonneg (serviceIntegrand_nonneg hϑ)]
      exact serviceIntegrand_le_one (hR₀_nonneg ω) hθ hϑ
  have hi₁ := hint_fn ϑ₁ hϑ₁_pos.le
  have hi₂ := hint_fn ϑ₂ hϑ₂_pos.le
  have hi₁₂ := hint_fn (a * ϑ₁ + b * ϑ₂) hϑ₁₂_pos.le
  have hpw : ∀ ω, serviceIntegrand n (R₀ ω) θ (a * ϑ₁ + b * ϑ₂) ≤
      (serviceIntegrand n (R₀ ω) θ ϑ₁) ^ a * (serviceIntegrand n (R₀ ω) θ ϑ₂) ^ b := by
    intro ω
    rw [serviceIntegrand_eq_swap n (R₀ ω) θ (a * ϑ₁ + b * ϑ₂),
      serviceIntegrand_eq_swap n (R₀ ω) θ ϑ₁,
      serviceIntegrand_eq_swap n (R₀ ω) θ ϑ₂]
    set A : ℝ := Real.exp (-(n : ℝ) * θ * R₀ ω)
    set B : ℝ := 1 - A
    have hA_pos : 0 < A := Real.exp_pos _
    have hB_nonneg : 0 ≤ B := sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr
        (by
          have hprod : 0 ≤ (n : ℝ) * θ * R₀ ω :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hθ) (hR₀_nonneg ω)
          linarith))
    have hexp_eq :
        B * Real.exp (-(n : ℝ) * (a * ϑ₁ + b * ϑ₂)) =
          (B * Real.exp (-(n : ℝ) * ϑ₁)) ^ a * (B * Real.exp (-(n : ℝ) * ϑ₂)) ^ b := by
      rw [Real.mul_rpow hB_nonneg (Real.exp_pos _).le,
        Real.mul_rpow hB_nonneg (Real.exp_pos _).le,
        ← Real.exp_mul, ← Real.exp_mul]
      calc
        B * Real.exp (-(n : ℝ) * (a * ϑ₁ + b * ϑ₂))
          = B * (Real.exp (-(n : ℝ) * ϑ₁ * a) * Real.exp (-(n : ℝ) * ϑ₂ * b)) := by
            rw [← Real.exp_add]
            congr 2
            ring
        _ = (B ^ a * B ^ b) *
              (Real.exp (-(n : ℝ) * ϑ₁ * a) * Real.exp (-(n : ℝ) * ϑ₂ * b)) := by
            rw [← Real.rpow_add' hB_nonneg (by linarith), hab, Real.rpow_one]
        _ = B ^ a * Real.exp (-(n : ℝ) * ϑ₁ * a) * (B ^ b * Real.exp (-(n : ℝ) * ϑ₂ * b)) := by
            ring
    rw [hexp_eq]
    exact add_mul_rpow_le hA_pos.le
      (mul_nonneg hB_nonneg (Real.exp_pos _).le)
      (mul_nonneg hB_nonneg (Real.exp_pos _).le) ha hb hab
  have hint_prod := integrable_rpow_mul_rpow
    (fun ω ↦ serviceIntegrand_nonneg hϑ₁_pos.le)
    (fun ω ↦ serviceIntegrand_nonneg hϑ₂_pos.le) hi₁ hi₂ ha_pos hb_pos hab
  have hmgf_le : serviceMGF P n (fun ω _ ↦ R₀ ω) θ (a * ϑ₁ + b * ϑ₂) ≤
      (serviceMGF P n (fun ω _ ↦ R₀ ω) θ ϑ₁) ^ a *
        (serviceMGF P n (fun ω _ ↦ R₀ ω) θ ϑ₂) ^ b := by
    calc
      serviceMGF P n (fun ω _ ↦ R₀ ω) θ (a * ϑ₁ + b * ϑ₂)
        = ∫ ω, serviceIntegrand n (R₀ ω) θ (a * ϑ₁ + b * ϑ₂) ∂P := rfl
      _ ≤ ∫ ω, (serviceIntegrand n (R₀ ω) θ ϑ₁) ^ a *
            (serviceIntegrand n (R₀ ω) θ ϑ₂) ^ b ∂P := integral_mono hi₁₂ hint_prod hpw
      _ ≤ (serviceMGF P n (fun ω _ ↦ R₀ ω) θ ϑ₁) ^ a *
            (serviceMGF P n (fun ω _ ↦ R₀ ω) θ ϑ₂) ^ b :=
        integral_rpow_mul_rpow_le (fun ω ↦ serviceIntegrand_nonneg hϑ₁_pos.le)
          (fun ω ↦ serviceIntegrand_nonneg hϑ₂_pos.le) hi₁ hi₂ ha_pos hb_pos hab
  have hm₁ := serviceMGF_pos (R := fun ω _ ↦ R₀ ω) hϑ₁_pos.le hi₁
  have hm₂ := serviceMGF_pos (R := fun ω _ ↦ R₀ ω) hϑ₂_pos.le hi₂
  have hm₁₂ := serviceMGF_pos (R := fun ω _ ↦ R₀ ω) hϑ₁₂_pos.le hi₁₂
  calc
    serviceLogMGF P n (fun ω _ ↦ R₀ ω) θ (a * ϑ₁ + b * ϑ₂)
      = Real.log (serviceMGF P n (fun ω _ ↦ R₀ ω) θ (a * ϑ₁ + b * ϑ₂)) := rfl
    _ ≤ Real.log ((serviceMGF P n (fun ω _ ↦ R₀ ω) θ ϑ₁) ^ a *
          (serviceMGF P n (fun ω _ ↦ R₀ ω) θ ϑ₂) ^ b) :=
      Real.log_le_log hm₁₂ hmgf_le
    _ = a * serviceLogMGF P n (fun ω _ ↦ R₀ ω) θ ϑ₁ +
          b * serviceLogMGF P n (fun ω _ ↦ R₀ ω) θ ϑ₂ := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hm₁ a).ne' (Real.rpow_pos_of_pos hm₂ b).ne',
        Real.log_rpow hm₁, Real.log_rpow hm₂]
      rfl

end ConvexityThetaAndFixedRate

/-! ### Second-Derivative Convexity of the Normal-Approximation Error Kernel -/

section ErrorKernelConvexity

/-- First-derivative identity for `ε ↦ ε + (1 - ε) * Real.exp (α * z ε - β)` when `z` has
derivative `z' ε` within `D`. -/
private lemma hasDerivWithinAt_errorKernel {D : Set ℝ} {z z' : ℝ → ℝ} {α β ε : ℝ}
    (hz' : HasDerivWithinAt z (z' ε) D ε) :
    HasDerivWithinAt (fun t ↦ t + (1 - t) * Real.exp (α * z t - β))
      (1 - Real.exp (α * z ε - β) + (1 - ε) * α * z' ε * Real.exp (α * z ε - β)) D ε := by
  have h1 : HasDerivWithinAt (fun t : ℝ ↦ t) 1 D ε := hasDerivWithinAt_id ε D
  have h2 : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) D ε :=
    ((hasDerivWithinAt_const ε D (1 : ℝ)).sub (hasDerivWithinAt_id ε D)).congr_deriv (by norm_num)
  have h3 : HasDerivWithinAt (fun t ↦ α * z t - β) (α * z' ε) D ε := by
    convert ((hasDerivWithinAt_const ε D α).mul hz').sub_const β using 1
    ring
  have h4 : HasDerivWithinAt (fun t ↦ Real.exp (α * z t - β))
      (Real.exp (α * z ε - β) * (α * z' ε)) D ε := h3.exp
  convert h1.add (h2.mul h4) using 1
  ring

/-- Second-derivative identity for the first derivative of the error kernel when `z` has first
derivative `z'` and second derivative `z''` within `D`. -/
private lemma hasDerivWithinAt_errorKernel_deriv {D : Set ℝ} {z z' z'' : ℝ → ℝ} {α β ε : ℝ}
    (hz' : HasDerivWithinAt z (z' ε) D ε) (hz'' : HasDerivWithinAt z' (z'' ε) D ε) :
    HasDerivWithinAt
      (fun t ↦ 1 - Real.exp (α * z t - β) + (1 - t) * α * z' t * Real.exp (α * z t - β))
      (α * Real.exp (α * z ε - β) * (-2 * z' ε + (1 - ε) * (z'' ε + α * (z' ε) ^ 2))) D ε := by
  have hexp_arg : HasDerivWithinAt (fun t ↦ α * z t - β) (α * z' ε) D ε := by
    convert ((hasDerivWithinAt_const ε D α).mul hz').sub_const β using 1
    ring
  have hexp : HasDerivWithinAt (fun t ↦ Real.exp (α * z t - β))
      (Real.exp (α * z ε - β) * (α * z' ε)) D ε := hexp_arg.exp
  have hA : HasDerivWithinAt (fun t ↦ 1 - Real.exp (α * z t - β))
      (-(Real.exp (α * z ε - β) * (α * z' ε))) D ε :=
    ((hasDerivWithinAt_const ε D (1 : ℝ)).sub hexp).congr_deriv (by ring)
  have h1m : HasDerivWithinAt (fun t : ℝ ↦ (1 - t) * α) (-α) D ε := by
    have hsub : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) D ε :=
      ((hasDerivWithinAt_const ε D (1 : ℝ)).sub (hasDerivWithinAt_id ε D)).congr_deriv
        (by norm_num)
    convert hsub.mul_const α using 1
    ring
  have hprod1 : HasDerivWithinAt (fun t ↦ (1 - t) * α * z' t)
      ((-α) * z' ε + (1 - ε) * α * z'' ε) D ε := h1m.mul hz''
  have hB : HasDerivWithinAt (fun t ↦ (1 - t) * α * z' t * Real.exp (α * z t - β))
      (((-α) * z' ε + (1 - ε) * α * z'' ε) * Real.exp (α * z ε - β) +
        (1 - ε) * α * z' ε * (Real.exp (α * z ε - β) * (α * z' ε))) D ε :=
    hprod1.mul hexp
  convert hA.add hB using 1
  ring

/-- General second-derivative convexity theorem for the error-probability kernel on `(0, 1 / 2)`:
for any $C^2$ function `z` on `(0, 1 / 2)` with `z' ≤ 0` and `0 ≤ z''`, and any `α ≥ 0` and
`β : ℝ`, the function `ε ↦ ε + (1 - ε) * Real.exp (α * z ε - β)` is
`ConvexOn ℝ (Set.Ioo 0 (1 / 2))`. -/
theorem convexOn_errorKernel_of_deriv_nonpos {z z' z'' : ℝ → ℝ}
    (hz_cont : ContinuousOn z (Set.Ioo 0 (1 / 2)))
    (hz' : ∀ ε ∈ Set.Ioo 0 (1 / 2), HasDerivWithinAt z (z' ε) (Set.Ioo 0 (1 / 2)) ε)
    (hz'' : ∀ ε ∈ Set.Ioo 0 (1 / 2), HasDerivWithinAt z' (z'' ε) (Set.Ioo 0 (1 / 2)) ε)
    (hz'_nonpos : ∀ ε ∈ Set.Ioo 0 (1 / 2), z' ε ≤ 0)
    (hz''_nonneg : ∀ ε ∈ Set.Ioo 0 (1 / 2), 0 ≤ z'' ε)
    {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    ConvexOn ℝ (Set.Ioo 0 (1 / 2)) (fun ε ↦ ε + (1 - ε) * Real.exp (α * z ε - β)) := by
  set D : Set ℝ := Set.Ioo 0 (1 / 2)
  set f : ℝ → ℝ := fun ε ↦ ε + (1 - ε) * Real.exp (α * z ε - β)
  set f' : ℝ → ℝ := fun ε ↦
    1 - Real.exp (α * z ε - β) + (1 - ε) * α * z' ε * Real.exp (α * z ε - β)
  set f'' : ℝ → ℝ := fun ε ↦
    α * Real.exp (α * z ε - β) * (-2 * z' ε + (1 - ε) * (z'' ε + α * (z' ε) ^ 2))
  have hf_cont : ContinuousOn f D :=
    continuousOn_id.add ((continuousOn_const.sub continuousOn_id).mul
      (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hz_cont).sub continuousOn_const)))
  have hf' : ∀ ε ∈ interior D, HasDerivWithinAt f (f' ε) (interior D) ε := by
    intro ε hε
    rw [isOpen_Ioo.interior_eq] at hε ⊢
    exact hasDerivWithinAt_errorKernel (hz' ε hε)
  have hf'' : ∀ ε ∈ interior D, HasDerivWithinAt f' (f'' ε) (interior D) ε := by
    intro ε hε
    rw [isOpen_Ioo.interior_eq] at hε ⊢
    exact hasDerivWithinAt_errorKernel_deriv (hz' ε hε) (hz'' ε hε)
  have hf''_nonneg : ∀ ε ∈ interior D, 0 ≤ f'' ε := by
    intro ε hε
    rw [isOpen_Ioo.interior_eq] at hε
    have h1mε : 0 ≤ 1 - ε := by linarith [hε.2]
    have hterm1 : 0 ≤ -2 * z' ε := by linarith [hz'_nonpos ε hε]
    have hterm2 : 0 ≤ (1 - ε) * (z'' ε + α * (z' ε) ^ 2) :=
      mul_nonneg h1mε (add_nonneg (hz''_nonneg ε hε) (mul_nonneg hα (sq_nonneg _)))
    exact mul_nonneg (mul_nonneg hα (Real.exp_pos _).le) (add_nonneg hterm1 hterm2)
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo 0 (1 / 2)) hf_cont hf' hf'' hf''_nonneg

/-- Algebraic simplification of the inverse Gaussian PDF derivative:
`-1 / (Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi)) =
-Real.sqrt (2 * Real.pi) * Real.exp (u ^ 2 / 2)`. -/
private lemma neg_inv_gaussianPDF_eq (u : ℝ) :
    -1 / (Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi)) =
      -Real.sqrt (2 * Real.pi) * Real.exp (u ^ 2 / 2) := by
  have hexp : Real.exp (-u ^ 2 / 2) = (Real.exp (u ^ 2 / 2))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  rw [neg_div, one_div, inv_div, hexp, div_inv_eq_mul, neg_mul]

/-- Derivative of the inverse Gaussian PDF map
`u ↦ -Real.sqrt (2 * Real.pi) * Real.exp (u ^ 2 / 2)`. -/
private lemma hasDerivAt_negInvGaussianPDF (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.sqrt (2 * Real.pi) * Real.exp (t ^ 2 / 2))
      (-Real.sqrt (2 * Real.pi) * (Real.exp (u ^ 2 / 2) * u)) u := by
  have harg : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
    convert (hasDerivAt_pow 2 u).div_const 2 using 1
    ring
  exact (harg.exp).const_mul (-Real.sqrt (2 * Real.pi))

/-- Any solution `z` to the inverse Gaussian ODE `z'(ε) = -1 / φ(z(ε))` on `(0, 1 / 2)` with
left-hand limit `0` at `1 / 2` is nonnegative on `(0, 1 / 2)`. -/
theorem nonneg_on_Ioo_of_hasDerivAt_invGaussian {z : ℝ → ℝ}
    (hz : ∀ ε ∈ Set.Ioo 0 (1 / 2),
      HasDerivAt z (-1 / (Real.exp (-z ε ^ 2 / 2) / Real.sqrt (2 * Real.pi))) ε)
    (hz_lim : Filter.Tendsto z (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds 0)) :
    ∀ ε ∈ Set.Ioo 0 (1 / 2), 0 ≤ z ε := by
  have hanti : AntitoneOn z (Set.Ioo 0 (1 / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 (1 / 2))
      (fun ε hε ↦ (hz ε hε).continuousAt.continuousWithinAt)
      (f' := fun ε ↦ -1 / (Real.exp (-z ε ^ 2 / 2) / Real.sqrt (2 * Real.pi)))
      (fun ε hε ↦ ?_) ?_
    · rw [isOpen_Ioo.interior_eq] at hε
      exact (hz ε hε).hasDerivWithinAt
    · intro ε hε
      rw [isOpen_Ioo.interior_eq] at hε
      rw [neg_inv_gaussianPDF_eq]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _))
        (Real.exp_pos _).le
  intro ε hε
  have htend_sub : Filter.Tendsto z (nhdsWithin (1 / 2) (Set.Ioo ε (1 / 2))) (nhds 0) :=
    hz_lim.mono_left (nhdsWithin_mono (1 / 2) fun x hx ↦ hx.2)
  have hle_z : ∀ᶠ x in nhdsWithin (1 / 2) (Set.Ioo ε (1 / 2)), z x ≤ z ε := by
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact hanti hε ⟨lt_trans hε.1 hx.1, hx.2⟩ hx.1.le
  have : Filter.NeBot (nhdsWithin (1 / 2) (Set.Ioo ε (1 / 2))) :=
    mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hε.2.ne ▸ right_mem_Icc.mpr hε.2.le)
  exact le_of_tendsto htend_sub hle_z

/-- Second-derivative identity for any solution `z` to the inverse Gaussian ODE on `(0, 1 / 2)`. -/
private lemma hasDerivWithinAt_negInvGaussianPDF_comp {z : ℝ → ℝ}
    (hz_deriv : ∀ ε ∈ Set.Ioo 0 (1 / 2),
      HasDerivAt z (-1 / (Real.exp (-z ε ^ 2 / 2) / Real.sqrt (2 * Real.pi))) ε)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (1 / 2)) :
    HasDerivWithinAt (fun x ↦ -Real.sqrt (2 * Real.pi) * Real.exp (z x ^ 2 / 2))
      (z t * (-Real.sqrt (2 * Real.pi) * Real.exp (z t ^ 2 / 2)) ^ 2)
      (Set.Ioo 0 (1 / 2)) t := by
  have hz_at : HasDerivAt z (-Real.sqrt (2 * Real.pi) * Real.exp (z t ^ 2 / 2)) t := by
    have h := hz_deriv t ht
    rwa [neg_inv_gaussianPDF_eq] at h
  have hcomp := (hasDerivAt_negInvGaussianPDF (z t)).comp t hz_at
  exact hcomp.hasDerivWithinAt.congr_deriv (by ring)

/-- Nonnegativity of the second derivative `deriv^[2]` of the normal-approximation error kernel
`ε ↦ ε + (1 - ε) * Real.exp (α * z ε - β)` on `(0, 1 / 2)` for `α ≥ 0`. -/
theorem secondDeriv_errorKernel_nonneg {z : ℝ → ℝ}
    (hz_deriv : ∀ ε ∈ Set.Ioo 0 (1 / 2),
      HasDerivAt z (-1 / (Real.exp (-z ε ^ 2 / 2) / Real.sqrt (2 * Real.pi))) ε)
    (hz_nonneg : ∀ ε ∈ Set.Ioo 0 (1 / 2), 0 ≤ z ε)
    {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    ∀ ε ∈ Set.Ioo 0 (1 / 2),
      0 ≤ deriv^[2] (fun t ↦ t + (1 - t) * Real.exp (α * z t - β)) ε := by
  set D : Set ℝ := Set.Ioo 0 (1 / 2)
  set z' : ℝ → ℝ := fun t ↦ -Real.sqrt (2 * Real.pi) * Real.exp (z t ^ 2 / 2)
  set z'' : ℝ → ℝ := fun t ↦ z t * (z' t) ^ 2
  set f : ℝ → ℝ := fun t ↦ t + (1 - t) * Real.exp (α * z t - β)
  set f' : ℝ → ℝ := fun t ↦
    1 - Real.exp (α * z t - β) + (1 - t) * α * z' t * Real.exp (α * z t - β)
  set f'' : ℝ → ℝ := fun t ↦
    α * Real.exp (α * z t - β) * (-2 * z' t + (1 - t) * (z'' t + α * (z' t) ^ 2))
  have hz'_within : ∀ t ∈ D, HasDerivWithinAt z (z' t) D t := fun t ht ↦ by
    have h := hz_deriv t ht
    rw [neg_inv_gaussianPDF_eq] at h
    exact h.hasDerivWithinAt
  have hEqOn : D.EqOn (deriv f) f' :=
    deriv_eqOn isOpen_Ioo fun t ht ↦ hasDerivWithinAt_errorKernel (hz'_within t ht)
  intro ε hε
  have hf''_within : HasDerivWithinAt f' (f'' ε) D ε :=
    hasDerivWithinAt_errorKernel_deriv (hz'_within ε hε)
      (hasDerivWithinAt_negInvGaussianPDF_comp hz_deriv hε)
  have hderiv_f' : HasDerivWithinAt (deriv f) (f'' ε) D ε :=
    hf''_within.congr hEqOn (hEqOn hε)
  have h2_eq : deriv^[2] f ε = f'' ε := by
    change deriv (deriv f) ε = f'' ε
    rw [← derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hε), hderiv_f'.derivWithin
      (isOpen_Ioo.uniqueDiffWithinAt hε)]
  rw [h2_eq]
  have h1mε : 0 ≤ 1 - ε := by linarith [hε.2]
  have hz'_nonpos : z' ε ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  have hz''_nonneg : 0 ≤ z'' ε := mul_nonneg (hz_nonneg ε hε) (sq_nonneg _)
  have hinner : 0 ≤ -2 * z' ε + (1 - ε) * (z'' ε + α * (z' ε) ^ 2) :=
    add_nonneg (by linarith)
      (mul_nonneg h1mε (add_nonneg hz''_nonneg (mul_nonneg hα (sq_nonneg _))))
  exact mul_nonneg (mul_nonneg hα (Real.exp_pos _).le) hinner

/-- Convexity of the finite-blocklength normal-approximation error kernel
`ε ↦ ε + (1 - ε) * Real.exp (α * z ε - β)` on `(0, 1 / 2)` for `α ≥ 0`. -/
theorem convexOn_errorKernel {z : ℝ → ℝ}
    (hz_deriv : ∀ ε ∈ Set.Ioo 0 (1 / 2),
      HasDerivAt z (-1 / (Real.exp (-z ε ^ 2 / 2) / Real.sqrt (2 * Real.pi))) ε)
    (hz_nonneg : ∀ ε ∈ Set.Ioo 0 (1 / 2), 0 ≤ z ε)
    {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    ConvexOn ℝ (Set.Ioo 0 (1 / 2)) (fun ε ↦ ε + (1 - ε) * Real.exp (α * z ε - β)) := by
  set z' : ℝ → ℝ := fun t ↦ -Real.sqrt (2 * Real.pi) * Real.exp (z t ^ 2 / 2)
  set z'' : ℝ → ℝ := fun t ↦ z t * (z' t) ^ 2
  refine convexOn_errorKernel_of_deriv_nonpos (z' := z') (z'' := z'')
    (fun t ht ↦ (hz_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      have h := hz_deriv t ht
      rw [neg_inv_gaussianPDF_eq] at h
      exact h.hasDerivWithinAt)
    (fun t ht ↦ hasDerivWithinAt_negInvGaussianPDF_comp hz_deriv ht)
    (fun _ _ ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _))
      (Real.exp_pos _).le)
    (fun t ht ↦ mul_nonneg (hz_nonneg t ht) (sq_nonneg _)) hα β

/-- Variant of `convexOn_errorKernel` deriving nonnegativity of `z` on `(0, 1 / 2)` from
`Filter.Tendsto z (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds 0)`. -/
theorem convexOn_errorKernel_of_tendsto {z : ℝ → ℝ}
    (hz_deriv : ∀ ε ∈ Set.Ioo 0 (1 / 2),
      HasDerivAt z (-1 / (Real.exp (-z ε ^ 2 / 2) / Real.sqrt (2 * Real.pi))) ε)
    (hz_lim : Filter.Tendsto z (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds 0))
    {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    ConvexOn ℝ (Set.Ioo 0 (1 / 2)) (fun ε ↦ ε + (1 - ε) * Real.exp (α * z ε - β)) :=
  convexOn_errorKernel hz_deriv (nonneg_on_Ioo_of_hasDerivAt_invGaussian hz_deriv hz_lim) hα β

end ErrorKernelConvexity

/-! ### Integral Lifting and Quasi-Concavity in Error-Rate Exponent -/

section QuasiConcavityVartheta

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Lifting pointwise convexity of the error kernel to its Bochner integral
`ε ↦ ∫ ω, ε + (1 - ε) * Real.exp (α ω * z ε - β ω) ∂P` on `(0, 1 / 2)`. -/
theorem convexOn_integral_errorKernel {P : Measure Ω} {α β : Ω → ℝ}
    (hα : ∀ ω, 0 ≤ α ω) {z : ℝ → ℝ}
    (hz_deriv : ∀ ε ∈ Set.Ioo 0 (1 / 2),
      HasDerivAt z (-1 / (Real.exp (-z ε ^ 2 / 2) / Real.sqrt (2 * Real.pi))) ε)
    (hz_nonneg : ∀ ε ∈ Set.Ioo 0 (1 / 2), 0 ≤ z ε)
    (hint : ∀ ε ∈ Set.Ioo 0 (1 / 2),
      Integrable (fun ω ↦ ε + (1 - ε) * Real.exp (α ω * z ε - β ω)) P) :
    ConvexOn ℝ (Set.Ioo 0 (1 / 2))
      (fun ε ↦ ∫ ω, ε + (1 - ε) * Real.exp (α ω * z ε - β ω) ∂P) := by
  refine ⟨convex_Ioo 0 (1 / 2), fun ε₁ hε₁ ε₂ hε₂ a b ha hb hab ↦ ?_⟩
  have hε₁₂ : a * ε₁ + b * ε₂ ∈ Set.Ioo 0 (1 / 2) :=
    convex_Ioo 0 (1 / 2) hε₁ hε₂ ha hb hab
  have hpw : ∀ ω,
      (a * ε₁ + b * ε₂) + (1 - (a * ε₁ + b * ε₂)) * Real.exp (α ω * z (a * ε₁ + b * ε₂) - β ω) ≤
        a * (ε₁ + (1 - ε₁) * Real.exp (α ω * z ε₁ - β ω)) +
          b * (ε₂ + (1 - ε₂) * Real.exp (α ω * z ε₂ - β ω)) :=
    fun ω ↦ (convexOn_errorKernel hz_deriv hz_nonneg (hα ω) (β ω)).2 hε₁ hε₂ ha hb hab
  calc
    ∫ ω, (a * ε₁ + b * ε₂) +
        (1 - (a * ε₁ + b * ε₂)) * Real.exp (α ω * z (a * ε₁ + b * ε₂) - β ω) ∂P
      ≤ ∫ ω, a * (ε₁ + (1 - ε₁) * Real.exp (α ω * z ε₁ - β ω)) +
          b * (ε₂ + (1 - ε₂) * Real.exp (α ω * z ε₂ - β ω)) ∂P :=
        integral_mono (hint _ hε₁₂)
          ((hint _ hε₁).const_mul a |>.add ((hint _ hε₂).const_mul b)) hpw
    _ = (∫ ω, a * (ε₁ + (1 - ε₁) * Real.exp (α ω * z ε₁ - β ω)) ∂P) +
          (∫ ω, b * (ε₂ + (1 - ε₂) * Real.exp (α ω * z ε₂ - β ω)) ∂P) :=
        integral_add ((hint _ hε₁).const_mul a) ((hint _ hε₂).const_mul b)
    _ = a * (∫ ω, ε₁ + (1 - ε₁) * Real.exp (α ω * z ε₁ - β ω) ∂P) +
          b * (∫ ω, ε₂ + (1 - ε₂) * Real.exp (α ω * z ε₂ - β ω) ∂P) := by
        rw [integral_const_mul, integral_const_mul]

/-- Postcomposition of a quasiconvex function with a function monotone on its image. -/
private lemma quasiconvexOn_monotoneOn_comp {s : Set ℝ} {f g : ℝ → ℝ}
    (hg : MonotoneOn g (f '' s)) (hf : QuasiconvexOn ℝ s f) :
    QuasiconvexOn ℝ s (g ∘ f) := by
  intro c x hx y hy a b ha hb hab
  simp only [Function.comp_apply, mem_ofPred_eq] at hx hy ⊢
  rcases le_total (f x) (f y) with hxy | hyx
  · have hconv := hf (f y) ⟨hx.1, hxy⟩ ⟨hy.1, le_rfl⟩ ha hb hab
    simp only [mem_ofPred_eq] at hconv
    exact ⟨hconv.1, le_trans (hg ⟨a * x + b * y, hconv.1, rfl⟩ ⟨y, hy.1, rfl⟩ hconv.2) hy.2⟩
  · have hconv := hf (f x) ⟨hx.1, le_rfl⟩ ⟨hy.1, hyx⟩ ha hb hab
    simp only [mem_ofPred_eq] at hconv
    exact ⟨hconv.1, le_trans (hg ⟨a * x + b * y, hconv.1, rfl⟩ ⟨x, hx.1, rfl⟩ hconv.2) hx.2⟩

/-- Precomposition of a quasiconvex function `f` on `t` with an antitone map `φ` mapping a
convex set `s` into `t`. -/
private lemma quasiconvexOn_comp_antitone {s t : Set ℝ} {φ f : ℝ → ℝ}
    (hs : Convex ℝ s) (hφ : Antitone φ) (hst : ∀ x ∈ s, φ x ∈ t)
    (hf : QuasiconvexOn ℝ t f) :
    QuasiconvexOn ℝ s (f ∘ φ) := by
  intro c x hx y hy a b ha hb hab
  simp only [Function.comp_apply, mem_ofPred_eq] at hx hy ⊢
  refine ⟨hs hx.1 hy.1 ha hb hab, ?_⟩
  have hsub_conv : Convex ℝ {z ∈ t | f z ≤ c} := hf c
  have hmin_le : min x y ≤ a * x + b * y := by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy]
      calc
        x = a * x + b * x := by rw [← add_mul, hab, one_mul]
        _ ≤ a * x + b * y := add_le_add_right (mul_le_mul_of_nonneg_left hxy hb) _
    · rw [min_eq_right hyx]
      calc
        y = a * y + b * y := by rw [← add_mul, hab, one_mul]
        _ ≤ a * x + b * y := add_le_add_left (mul_le_mul_of_nonneg_left hyx ha) _
  have hle_max : a * x + b * y ≤ max x y := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy]
      calc
        a * x + b * y ≤ a * y + b * y := add_le_add_left (mul_le_mul_of_nonneg_left hxy ha) _
        _ = y := by rw [← add_mul, hab, one_mul]
    · rw [max_eq_left hyx]
      calc
        a * x + b * y ≤ a * x + b * x := add_le_add_right (mul_le_mul_of_nonneg_left hyx hb) _
        _ = x := by rw [← add_mul, hab, one_mul]
  have hφ_max_mem : φ (max x y) ∈ {z ∈ t | f z ≤ c} := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy]
      exact ⟨hst y hy.1, hy.2⟩
    · rw [max_eq_left hyx]
      exact ⟨hst x hx.1, hx.2⟩
  have hφ_min_mem : φ (min x y) ∈ {z ∈ t | f z ≤ c} := by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy]
      exact ⟨hst x hx.1, hx.2⟩
    · rw [min_eq_right hyx]
      exact ⟨hst y hy.1, hy.2⟩
  exact (hsub_conv.ordConnected.out hφ_max_mem hφ_min_mem ⟨hφ hle_max, hφ hmin_le⟩).2

/-- Convexity of the high-reliability exponent domain
`{ϑ : ℝ | 0 < ϑ ∧ Real.exp (-(n : ℝ) * ϑ) ∈ Set.Ioo 0 (1 / 2)}`. -/
theorem convex_exp_neg_mul_mem_Ioo (n : ℕ) :
    Convex ℝ {ϑ : ℝ | 0 < ϑ ∧ Real.exp (-(n : ℝ) * ϑ) ∈ Set.Ioo 0 (1 / 2)} := by
  intro ϑ₁ hϑ₁ ϑ₂ hϑ₂ a b ha hb hab
  refine ⟨?_, Real.exp_pos _, ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hϑ₂.1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hϑ₁.1) (mul_nonneg hb hϑ₂.1.le)
  · have hexp_conv : ConvexOn ℝ univ (fun ϑ : ℝ ↦ Real.exp (-(n : ℝ) * ϑ)) := by
      refine ⟨convex_univ, fun x _ y _ a' b' ha' hb' hab' ↦ ?_⟩
      have hlin : -(n : ℝ) * (a' * x + b' * y) =
          a' * (-(n : ℝ) * x) + b' * (-(n : ℝ) * y) := by ring
      simpa [smul_eq_mul, hlin] using convexOn_exp.2 (mem_univ (-(n : ℝ) * x))
        (mem_univ (-(n : ℝ) * y)) ha' hb' hab'
    have hle := hexp_conv.2 (mem_univ ϑ₁) (mem_univ ϑ₂) ha hb hab
    simp only [smul_eq_mul] at hle ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hϑ₂.2.2
    · have h1 : a * Real.exp (-(n : ℝ) * ϑ₁) < a * (1 / 2) :=
        mul_lt_mul_of_pos_left hϑ₁.2.2 ha_pos
      have h2 : b * Real.exp (-(n : ℝ) * ϑ₂) ≤ b * (1 / 2) :=
        mul_le_mul_of_nonneg_left hϑ₂.2.2.le hb
      linarith

/-- Equivalence of integrability for the normal-approximation `serviceIntegrand` and its
exponential factor on `{ϑ : ℝ | 0 < ϑ ∧ Real.exp (-(n : ℝ) * ϑ) ∈ Set.Ioo 0 (1 / 2)}` under a
finite measure. -/
theorem integrable_serviceIntegrand_invGaussian_iff {P : Measure Ω} [IsFiniteMeasure P]
    (n : ℕ) (θ : ℝ) (C V : Ω → ℝ) (z : ℝ → ℝ) {ϑ : ℝ}
    (hϑ : ϑ ∈ {ϑ : ℝ | 0 < ϑ ∧ Real.exp (-(n : ℝ) * ϑ) ∈ Set.Ioo 0 (1 / 2)}) :
    Integrable (fun ω ↦
      serviceIntegrand n (C ω - Real.sqrt (V ω / n) * z (Real.exp (-(n : ℝ) * ϑ))) θ ϑ) P ↔
      Integrable (fun ω ↦
        Real.exp
          (-(n : ℝ) * θ * (C ω - Real.sqrt (V ω / n) * z (Real.exp (-(n : ℝ) * ϑ))))) P := by
  refine ⟨fun hint ↦ ?_, fun hint ↦
    integrable_serviceIntegrand n
      (fun ω ϑ' ↦ C ω - Real.sqrt (V ω / n) * z (Real.exp (-(n : ℝ) * ϑ'))) θ ϑ hint⟩
  have hsub := hint.sub (integrable_const (Real.exp (-(n : ℝ) * ϑ)))
  have h1m_pos : 0 < 1 - Real.exp (-(n : ℝ) * ϑ) := by linarith [hϑ.2.2]
  have hdiv := hsub.const_mul (1 - Real.exp (-(n : ℝ) * ϑ))⁻¹
  refine hdiv.congr (Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.sub_apply, serviceIntegrand_def, add_sub_cancel_left,
    inv_mul_cancel_left₀ h1m_pos.ne']

/-- Quasi-convexity of
`ϑ ↦ serviceLogMGF P n (fun ω ϑ ↦ C ω - Real.sqrt (V ω / n) * z (exp (-n * ϑ))) θ ϑ`
on `{ϑ : ℝ | 0 < ϑ ∧ Real.exp (-(n : ℝ) * ϑ) ∈ Set.Ioo 0 (1 / 2)}` for `θ ≥ 0`. -/
theorem quasiconvexOn_serviceLogMGF_vartheta {P : Measure Ω} [IsFiniteMeasure P]
    (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (C V : Ω → ℝ) {z : ℝ → ℝ}
    (hz_deriv : ∀ ε ∈ Set.Ioo 0 (1 / 2),
      HasDerivAt z (-1 / (Real.exp (-z ε ^ 2 / 2) / Real.sqrt (2 * Real.pi))) ε)
    (hz_nonneg : ∀ ε ∈ Set.Ioo 0 (1 / 2), 0 ≤ z ε)
    (hint : ∀ ϑ ∈ {ϑ : ℝ | 0 < ϑ ∧ Real.exp (-(n : ℝ) * ϑ) ∈ Set.Ioo 0 (1 / 2)},
      Integrable (fun ω ↦
        Real.exp
          (-(n : ℝ) * θ * (C ω - Real.sqrt (V ω / n) * z (Real.exp (-(n : ℝ) * ϑ))))) P) :
    QuasiconvexOn ℝ {ϑ : ℝ | 0 < ϑ ∧ Real.exp (-(n : ℝ) * ϑ) ∈ Set.Ioo 0 (1 / 2)}
      (fun ϑ ↦ serviceLogMGF P n
        (fun ω ϑ ↦ C ω - Real.sqrt (V ω / n) * z (Real.exp (-(n : ℝ) * ϑ))) θ ϑ) := by
  set S : Set ℝ := {ϑ : ℝ | 0 < ϑ ∧ Real.exp (-(n : ℝ) * ϑ) ∈ Set.Ioo 0 (1 / 2)}
  have hS_conv : Convex ℝ S := convex_exp_neg_mul_mem_Ioo n
  rcases eq_or_ne n 0 with rfl | hn
  · intro r x hx
    exfalso
    have hmem : Real.exp (-(0 : ℕ) * x) ∈ Set.Ioo 0 (1 / 2) := hx.1.2
    simp only [CharP.cast_eq_zero, neg_zero, zero_mul, Real.exp_zero, mem_Ioo] at hmem
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  by_cases hP : P = 0
  · subst hP
    have hconst : (fun ϑ ↦ serviceLogMGF (0 : Measure Ω) n
        (fun ω ϑ ↦ C ω - Real.sqrt (V ω / n) * z (Real.exp (-(n : ℝ) * ϑ))) θ ϑ) =
        fun _ ↦ (0 : ℝ) := by
      ext ϑ
      simp [serviceLogMGF_def, serviceMGF_def]
    rw [hconst]
    exact (convexOn_const (0 : ℝ) hS_conv).quasiconvexOn
  have : NeZero P := ⟨hP⟩
  set α : Ω → ℝ := fun ω ↦ (n : ℝ) * θ * Real.sqrt (V ω / n)
  set β : Ω → ℝ := fun ω ↦ (n : ℝ) * θ * C ω
  have hα_nonneg : ∀ ω, 0 ≤ α ω :=
    fun ω ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hθ) (Real.sqrt_nonneg _)
  have hexp_log_div : ∀ ε : ℝ, 0 < ε → Real.exp (-(n : ℝ) * (-Real.log ε / n)) = ε := by
    intro ε hε
    have hmul : -(n : ℝ) * (-Real.log ε / n) = Real.log ε := by
      field_simp [hn_pos.ne']
    rw [hmul, Real.exp_log hε]
  have hint_ker : ∀ ε ∈ Set.Ioo 0 (1 / 2),
      Integrable (fun ω ↦ ε + (1 - ε) * Real.exp (α ω * z ε - β ω)) P := by
    intro ε hε
    set ϑ₀ : ℝ := -Real.log ε / n
    have hlog_neg : Real.log ε < 0 := Real.log_neg hε.1 (by linarith [hε.2])
    have hϑ₀_mem : ϑ₀ ∈ S :=
      ⟨div_pos (neg_pos.mpr hlog_neg) hn_pos, by simpa only [ϑ₀, hexp_log_div ε hε.1] using hε⟩
    have hexp_int : Integrable (fun ω ↦ Real.exp (α ω * z ε - β ω)) P := by
      refine (hint ϑ₀ hϑ₀_mem).congr (Eventually.of_forall fun ω ↦ ?_)
      have harg : -(n : ℝ) * θ * (C ω - Real.sqrt (V ω / n) * z ε) = α ω * z ε - β ω := by
        dsimp only [α, β]
        ring
      dsimp only [ϑ₀]
      rw [hexp_log_div ε hε.1, harg]
    exact (integrable_const ε).add (hexp_int.const_mul (1 - ε))
  set M : ℝ → ℝ := fun ε ↦ ∫ ω, ε + (1 - ε) * Real.exp (α ω * z ε - β ω) ∂P
  have hM_conv : ConvexOn ℝ (Set.Ioo 0 (1 / 2)) M :=
    convexOn_integral_errorKernel hα_nonneg hz_deriv hz_nonneg hint_ker
  have hM_pos : ∀ ε ∈ Set.Ioo 0 (1 / 2), 0 < M ε := by
    intro ε hε
    have h1mε : 0 < 1 - ε := by linarith [hε.2]
    have hpw_pos : ∀ ω, 0 < ε + (1 - ε) * Real.exp (α ω * z ε - β ω) :=
      fun ω ↦ add_pos hε.1 (mul_pos h1mε (Real.exp_pos _))
    rw [integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ (hpw_pos ω).le) (hint_ker ε hε)]
    have hsupp :
        Function.support (fun ω ↦ ε + (1 - ε) * Real.exp (α ω * z ε - β ω)) = Set.univ := by
      ext ω
      simp [(hpw_pos ω).ne']
    rw [hsupp]
    exact measure_univ_pos
  have hlogM_qconv : QuasiconvexOn ℝ (Set.Ioo 0 (1 / 2)) (fun ε ↦ Real.log (M ε)) := by
    refine quasiconvexOn_monotoneOn_comp (g := Real.log) ?_ hM_conv.quasiconvexOn
    intro u hu v hv huv
    rcases hu with ⟨ε₁, hε₁, rfl⟩
    rcases hv with ⟨ε₂, hε₂, rfl⟩
    exact Real.log_le_log (hM_pos ε₁ hε₁) huv
  have hanti : Antitone (fun ϑ : ℝ ↦ Real.exp (-(n : ℝ) * ϑ)) := by
    intro ϑ₁ ϑ₂ hle
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr hn_pos.le))
  have hcomp_qconv := quasiconvexOn_comp_antitone hS_conv hanti (fun _ hϑ ↦ hϑ.2) hlogM_qconv
  have hfun_eq :
      (fun ϑ ↦ serviceLogMGF P n
        (fun ω ϑ ↦ C ω - Real.sqrt (V ω / n) * z (Real.exp (-(n : ℝ) * ϑ))) θ ϑ) =
      (fun ε ↦ Real.log (M ε)) ∘ (fun ϑ : ℝ ↦ Real.exp (-(n : ℝ) * ϑ)) := by
    ext ϑ
    simp only [Function.comp_apply, serviceLogMGF_def, serviceMGF_def, serviceIntegrand_def, M]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have harg : -(n : ℝ) * θ * (C ω - Real.sqrt (V ω / n) * z (Real.exp (-(n : ℝ) * ϑ))) =
        α ω * z (Real.exp (-(n : ℝ) * ϑ)) - β ω := by
      dsimp only [α, β]
      ring
    dsimp only
    rw [harg]
  rw [hfun_eq]
  exact hcomp_qconv

/-- Quasi-concavity of
`ϑ ↦ epsEffectiveCapacity P n (fun ω ϑ ↦ C ω - Real.sqrt (V ω / n) * z (exp (-n * ϑ))) θ ϑ`
on `{ϑ : ℝ | 0 < ϑ ∧ Real.exp (-(n : ℝ) * ϑ) ∈ Set.Ioo 0 (1 / 2)}` for `θ ≥ 0`. -/
theorem quasiconcaveOn_epsEffectiveCapacity_vartheta {P : Measure Ω} [IsFiniteMeasure P]
    (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (C V : Ω → ℝ) {z : ℝ → ℝ}
    (hz_deriv : ∀ ε ∈ Set.Ioo 0 (1 / 2),
      HasDerivAt z (-1 / (Real.exp (-z ε ^ 2 / 2) / Real.sqrt (2 * Real.pi))) ε)
    (hz_nonneg : ∀ ε ∈ Set.Ioo 0 (1 / 2), 0 ≤ z ε)
    (hint : ∀ ϑ ∈ {ϑ : ℝ | 0 < ϑ ∧ Real.exp (-(n : ℝ) * ϑ) ∈ Set.Ioo 0 (1 / 2)},
      Integrable (fun ω ↦
        Real.exp
          (-(n : ℝ) * θ * (C ω - Real.sqrt (V ω / n) * z (Real.exp (-(n : ℝ) * ϑ))))) P) :
    QuasiconcaveOn ℝ {ϑ : ℝ | 0 < ϑ ∧ Real.exp (-(n : ℝ) * ϑ) ∈ Set.Ioo 0 (1 / 2)}
      (fun ϑ ↦ epsEffectiveCapacity P n
        (fun ω ϑ ↦ C ω - Real.sqrt (V ω / n) * z (Real.exp (-(n : ℝ) * ϑ))) θ ϑ) := by
  have hqconv := quasiconvexOn_serviceLogMGF_vartheta n hθ C V hz_deriv hz_nonneg hint
  have hanti : Antitone (fun y : ℝ ↦ -(1 / ((n : ℝ) * θ)) * y) := by
    intro y₁ y₂ hy
    exact mul_le_mul_of_nonpos_left hy
      (neg_nonpos.mpr (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) hθ)))
  exact hqconv.antitone_comp hanti

/-- Variant of `quasiconcaveOn_epsEffectiveCapacity_vartheta` deriving nonnegativity of `z` on
`(0, 1 / 2)` from `Filter.Tendsto z (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds 0)`. -/
theorem quasiconcaveOn_epsEffectiveCapacity_vartheta_of_tendsto {P : Measure Ω} [IsFiniteMeasure P]
    (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (C V : Ω → ℝ) {z : ℝ → ℝ}
    (hz_deriv : ∀ ε ∈ Set.Ioo 0 (1 / 2),
      HasDerivAt z (-1 / (Real.exp (-z ε ^ 2 / 2) / Real.sqrt (2 * Real.pi))) ε)
    (hz_lim : Filter.Tendsto z (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds 0))
    (hint : ∀ ϑ ∈ {ϑ : ℝ | 0 < ϑ ∧ Real.exp (-(n : ℝ) * ϑ) ∈ Set.Ioo 0 (1 / 2)},
      Integrable (fun ω ↦
        Real.exp
          (-(n : ℝ) * θ * (C ω - Real.sqrt (V ω / n) * z (Real.exp (-(n : ℝ) * ϑ))))) P) :
    QuasiconcaveOn ℝ {ϑ : ℝ | 0 < ϑ ∧ Real.exp (-(n : ℝ) * ϑ) ∈ Set.Ioo 0 (1 / 2)}
      (fun ϑ ↦ epsEffectiveCapacity P n
        (fun ω ϑ ↦ C ω - Real.sqrt (V ω / n) * z (Real.exp (-(n : ℝ) * ϑ))) θ ϑ) :=
  quasiconcaveOn_epsEffectiveCapacity_vartheta n hθ C V hz_deriv
    (nonneg_on_Ioo_of_hasDerivAt_invGaussian hz_deriv hz_lim) hint

end QuasiConcavityVartheta

/-! ### Canonical Benchmark Examples and Non-Vacuity Witnesses -/

section Benchmarks

/-- Benchmark: an exponentially decaying error sequence `ε n = Real.exp (-(n : ℝ) * ϑ)` has
error-rate-QoS exponent `ϑ`. -/
theorem hasErrorRateQoSExponent_exp (ϑ : ℝ) :
    HasErrorRateQoSExponent (fun n : ℕ ↦ Real.exp (-(n : ℝ) * ϑ)) ϑ := by
  rw [hasErrorRateQoSExponent_iff]
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.log_exp, neg_mul, neg_neg, mul_div_cancel_left₀ _ hn'.ne']

/-- Benchmark: `errorRateQoSExponent (fun n : ℕ ↦ Real.exp (-(n : ℝ) * ϑ)) = ϑ`. -/
theorem errorRateQoSExponent_exp (ϑ : ℝ) :
    errorRateQoSExponent (fun n : ℕ ↦ Real.exp (-(n : ℝ) * ϑ)) = ϑ :=
  (hasErrorRateQoSExponent_exp ϑ).errorRateQoSExponent_eq

/-- Benchmark: an exponential queue-length distribution `ProbabilityTheory.expMeasure θ` (`θ > 0`)
has statistical delay-QoS exponent `θ`. -/
theorem hasDelayQoSExponent_exponential {θ : ℝ} (hθ : 0 < θ) :
    HasDelayQoSExponent (ProbabilityTheory.expMeasure θ) id θ := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure θ) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hθ
  rw [hasDelayQoSExponent_iff]
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  have hset : {ω : ℝ | q < id ω} = (Set.Iic q)ᶜ := by
    ext ω
    simp
  have hmeas :
      (ProbabilityTheory.expMeasure θ).real {ω : ℝ | q < id ω} = Real.exp (-θ * q) := by
    rw [hset, measureReal_compl measurableSet_Iic, measureReal_def, measure_univ,
      ENNReal.toReal_one, ← ProbabilityTheory.cdf_eq_real,
      ProbabilityTheory.cdf_expMeasure_eq hθ q]
    simp only [hq.le, ↓reduceIte, neg_mul]
    ring
  rw [hmeas, Real.log_exp, neg_mul, neg_neg, mul_div_cancel_right₀ _ hq.ne']

/-- Benchmark: `delayQoSExponent (ProbabilityTheory.expMeasure θ) id = θ` for `θ > 0`. -/
theorem delayQoSExponent_exponential {θ : ℝ} (hθ : 0 < θ) :
    delayQoSExponent (ProbabilityTheory.expMeasure θ) id = θ :=
  (hasDelayQoSExponent_exponential hθ).delayQoSExponent_eq

/-- Benchmark: deterministic constant-rate evaluation of `serviceMGF` under
`Measure.dirac ()`. -/
theorem serviceMGF_dirac (n : ℕ) (c θ ϑ : ℝ) :
    serviceMGF (Measure.dirac ()) n (fun _ _ ↦ c) θ ϑ = serviceIntegrand n c θ ϑ := by
  rw [serviceMGF_def, integral_const]
  simp

/-- Benchmark: deterministic constant-rate evaluation of `serviceLogMGF` under
`Measure.dirac ()`. -/
theorem serviceLogMGF_dirac (n : ℕ) (c θ ϑ : ℝ) :
    serviceLogMGF (Measure.dirac ()) n (fun _ _ ↦ c) θ ϑ =
      Real.log (serviceIntegrand n c θ ϑ) := by
  rw [serviceLogMGF_def, serviceMGF_dirac]

/-- Benchmark: deterministic constant-rate evaluation of `epsEffectiveCapacity` under
`Measure.dirac ()`. -/
theorem epsEffectiveCapacity_dirac (n : ℕ) (c θ ϑ : ℝ) :
    epsEffectiveCapacity (Measure.dirac ()) n (fun _ _ ↦ c) θ ϑ =
      -(1 / ((n : ℝ) * θ)) * Real.log (serviceIntegrand n c θ ϑ) := by
  rw [epsEffectiveCapacity_def, serviceLogMGF_dirac]

/-- Benchmark non-vacuity witness for `convexOn_errorKernel_of_deriv_nonpos`: the explicit smooth
decreasing convex function `z(ε) = 1 / ε - 2` on `(0, 1 / 2)`. -/
theorem convexOn_errorKernel_invSubTwo {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    ConvexOn ℝ (Set.Ioo 0 (1 / 2))
      (fun ε : ℝ ↦ ε + (1 - ε) * Real.exp (α * (1 / ε - 2) - β)) := by
  refine convexOn_errorKernel_of_deriv_nonpos
    (z' := fun ε : ℝ ↦ -1 / ε ^ 2) (z'' := fun ε : ℝ ↦ 2 / ε ^ 3)
    ?_ ?_ ?_ ?_ ?_ hα β
  · exact (continuousOn_const.div continuousOn_id
      fun (ε : ℝ) (hε : ε ∈ Set.Ioo 0 (1 / 2)) ↦ hε.1.ne').sub continuousOn_const
  · intro ε hε
    have h1 : HasDerivWithinAt (fun t : ℝ ↦ t⁻¹ - 2) (-(ε ^ 2)⁻¹) (Set.Ioo 0 (1 / 2)) ε :=
      ((hasDerivAt_inv hε.1.ne').sub_const (2 : ℝ)).hasDerivWithinAt
    convert h1 using 1
    · ext t
      simp [one_div]
    · ring
  · intro ε hε
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * ε) ε := by
      convert hasDerivAt_pow 2 ε using 1
      ring
    convert (hsq.inv (pow_ne_zero 2 hε.1.ne')).neg.hasDerivWithinAt using 1
    · ext t
      simp [neg_div]
    · field_simp [hε.1.ne']
  · intro ε hε
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg ε)
  · intro ε hε
    exact div_nonneg (by norm_num) (pow_nonneg hε.1.le 3)

end Benchmarks

end PaperLib.InformationTheory
