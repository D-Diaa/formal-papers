module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic
public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.Distributions.Stable.Tails

import PaperLib.MeasureTheory.OptimalTransport.OneDimUniqueness
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Stable.Asymptotics
import TauCeti.Probability.Distributions.Stable.CompensatedIntegral
import TauCeti.Probability.Distributions.Stable.Moments
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.Distributions.Stable.SmallJump.Basic
import TauCeti.Probability.Moments.Tail
import TauCeti.Probability.Quantile

/-!
# Stable Characteristic Exponents, Lévy Tails, and Quantile-Coupling Wasserstein Bridges

This module establishes an interoperable bridge between four layers of one-dimensional
$\alpha$-stable distribution theory under standard Lean axioms:

1. **Characteristic-exponent additivity and $S_1$-location stability**: exact scaling additivity
   of `TauCeti.Probability.stableCharacteristicExponent` in symmetric, general skewed
   ($\alpha \neq 1$), $\alpha = 1$, $n$-fold i.i.d., Gaussian ($\alpha = 2$), and Cauchy
   ($\alpha = 1, \beta = 0$) regimes, together with characteristic-function factorization for
   convolutions of `TauCeti.Probability.stableMeasure`.
2. **Lévy measure Pareto tails and scale homogeneity**: exact power-law tail formulas for
   `TauCeti.Probability.stableLevyMeasure` expressed via `TauCeti.Probability.stableTailConstant`,
   one-sided and two-sided real-valued tail identities, density and tail scale homogeneity,
   monotonicity, and boundary asymptotics as $r \to \infty$ and $r \to 0^+$.
3. **Truncated Lévy–Khintchine moments and compensated integrals**: exact integrability and
   closed-form evaluation of $\int \min(1, x^2)\,d\nu_{\alpha,\beta}$, general cutoffs
   $\min(r^q, |x|^q)$ for $\alpha < q$, ball second moments, `lintegral` finiteness, and the
   bridge to compensated Lévy–Khintchine integrability and vanishing small-jump variance.
4. **Affine quantiles, Wasserstein distances, stable sums, and tail transfer**: exact affine
   scaling of `MeasureTheory.Measure.quantile` for `stableMeasure`, closed-form Wasserstein-$p$
   identities at equal location or equal scale, general triangle bounds, quantile-coupling
   Wasserstein formulas for convolutions of stable laws (including the symmetric closed form
   and finite-$W_\alpha$ Lévy tail transfer), and concrete non-vacuity witnesses at
   $\alpha = 3/2, p = 1$ and the Gaussian boundary $\alpha = 2, p = 2$.
-/

noncomputable section

public section

namespace PaperLib.Probability.StableWasserstein

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Real MeasureTheory

open TauCeti.Probability

/-! ## Section 1: Characteristic Exponents, $S_1$-Location Additivity, and Convolution -/

private lemma stableExponent_zero_skew {α : ℝ} (hα : α ≠ 0) (u : ℝ) :
    stableCharacteristicExponent α 0 u = (-|u| ^ α : ℝ) := by
  apply Complex.ext
  · simp [stableCharacteristicExponent_re hα]
  · rw [stableCharacteristicExponent_im_eq_mul]; simp

/-- Exact symmetric scaling additivity of `stableCharacteristicExponent` for `α ∈ (0, 2]`:
adding the characteristic exponents at scales `s₁` and `s₂` yields the exponent at the
`ℓ^α`-combined scale `(s₁^α + s₂^α)^(1/α)`. -/
theorem stableExponent_scaling_additivity {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 2)
    (s₁ s₂ : ℝ≥0) (t : ℝ) :
    let s : ℝ≥0 :=
      ⟨((s₁ : ℝ) ^ α + (s₂ : ℝ) ^ α) ^ (1 / α),
        Real.rpow_nonneg
          (add_nonneg (Real.rpow_nonneg s₁.coe_nonneg α)
            (Real.rpow_nonneg s₂.coe_nonneg α)) _⟩
    stableCharacteristicExponent α 0 ((s₁ : ℝ) * t) +
        stableCharacteristicExponent α 0 ((s₂ : ℝ) * t) =
      stableCharacteristicExponent α 0 ((s : ℝ) * t) := by
  intro s
  have hα0 : α ≠ 0 := hα.1.ne'
  rw [stableExponent_zero_skew hα0, stableExponent_zero_skew hα0,
    stableExponent_zero_skew hα0]
  have hs_nonneg : 0 ≤ (s₁ : ℝ) ^ α + (s₂ : ℝ) ^ α :=
    add_nonneg (Real.rpow_nonneg s₁.coe_nonneg α) (Real.rpow_nonneg s₂.coe_nonneg α)
  have hs_pow : (s : ℝ) ^ α = (s₁ : ℝ) ^ α + (s₂ : ℝ) ^ α := by
    change (((s₁ : ℝ) ^ α + (s₂ : ℝ) ^ α) ^ (1 / α)) ^ α = _
    rw [← Real.rpow_mul hs_nonneg, one_div_mul_cancel hα0, Real.rpow_one]
  have hmul : ∀ c : ℝ≥0, |(c : ℝ) * t| ^ α = (c : ℝ) ^ α * |t| ^ α := fun c ↦ by
    rw [abs_mul, abs_of_nonneg c.coe_nonneg, Real.mul_rpow c.coe_nonneg (abs_nonneg t)]
  rw [hmul s₁, hmul s₂, hmul s, hs_pow]
  push_cast
  ring

/-- General skewed scaling additivity of the full characteristic exponent (including location
drift) for `α ∈ (0, 2]` with `α ≠ 1`, parametrized via the `S₁`-location functional
`stableS1Location`. -/
theorem stableExponent_add_location_additivity_of_ne_one {α : ℝ}
    (hα : α ∈ Ioc (0 : ℝ) 2) (hα1 : α ≠ 1) {β₁ β₂ β : ℝ} {s₁ s₂ s : ℝ≥0}
    {m₁ m₂ m : ℝ} (hs : (s : ℝ) ^ α = (s₁ : ℝ) ^ α + (s₂ : ℝ) ^ α)
    (hskew : β * (s : ℝ) ^ α = β₁ * (s₁ : ℝ) ^ α + β₂ * (s₂ : ℝ) ^ α)
    (hloc : stableS1Location α β s m =
      stableS1Location α β₁ s₁ m₁ + stableS1Location α β₂ s₂ m₂)
    (t : ℝ) :
    (((m₁ * t : ℝ) : ℂ) * Complex.I +
        stableCharacteristicExponent α β₁ ((s₁ : ℝ) * t)) +
      (((m₂ * t : ℝ) : ℂ) * Complex.I +
        stableCharacteristicExponent α β₂ ((s₂ : ℝ) * t)) =
      ((m * t : ℝ) : ℂ) * Complex.I +
        stableCharacteristicExponent α β ((s : ℝ) * t) := by
  have hα0 : α ≠ 0 := hα.1.ne'
  rw [stableCharacteristicExponent_add_location_eq_s1_of_ne_one hα1 hα0,
    stableCharacteristicExponent_add_location_eq_s1_of_ne_one hα1 hα0,
    stableCharacteristicExponent_add_location_eq_s1_of_ne_one hα1 hα0]
  have hmul : ∀ c : ℝ≥0, |(c : ℝ) * t| ^ α = (c : ℝ) ^ α * |t| ^ α := fun c ↦ by
    rw [abs_mul, abs_of_nonneg c.coe_nonneg, Real.mul_rpow c.coe_nonneg (abs_nonneg t)]
  rw [hmul s₁, hmul s₂, hmul s, hloc]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    rw [hs]
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.ofReal_re, Complex.I_im, mul_zero, mul_one, zero_add]
    have hskew' :
        β * t.sign * ((s : ℝ) ^ α * |t| ^ α) * Real.tan (π * α / 2) =
          β₁ * t.sign * ((s₁ : ℝ) ^ α * |t| ^ α) * Real.tan (π * α / 2) +
            β₂ * t.sign * ((s₂ : ℝ) ^ α * |t| ^ α) * Real.tan (π * α / 2) := by
      have := congrArg (fun x ↦ x * (t.sign * |t| ^ α * Real.tan (π * α / 2))) hskew
      linarith
    linarith

/-- Exact `α = 1` scaling additivity of the full characteristic exponent (including location
drift) in `S₁`-location form. -/
theorem stableExponent_add_location_additivity_one {β₁ β₂ β : ℝ}
    {s₁ s₂ s : ℝ≥0} {m₁ m₂ m : ℝ} (hs : (s : ℝ) = (s₁ : ℝ) + (s₂ : ℝ))
    (hskew : β * (s : ℝ) = β₁ * (s₁ : ℝ) + β₂ * (s₂ : ℝ))
    (hloc : stableS1Location 1 β s m =
      stableS1Location 1 β₁ s₁ m₁ + stableS1Location 1 β₂ s₂ m₂)
    (t : ℝ) :
    (((m₁ * t : ℝ) : ℂ) * Complex.I +
        stableCharacteristicExponent 1 β₁ ((s₁ : ℝ) * t)) +
      (((m₂ * t : ℝ) : ℂ) * Complex.I +
        stableCharacteristicExponent 1 β₂ ((s₂ : ℝ) * t)) =
      ((m * t : ℝ) : ℂ) * Complex.I +
        stableCharacteristicExponent 1 β ((s : ℝ) * t) := by
  rw [stableCharacteristicExponent_add_location_eq_s1_one,
    stableCharacteristicExponent_add_location_eq_s1_one,
    stableCharacteristicExponent_add_location_eq_s1_one]
  have hmul : ∀ c : ℝ≥0, |(c : ℝ) * t| = (c : ℝ) * |t| := fun c ↦ by
    rw [abs_mul, abs_of_nonneg c.coe_nonneg]
  rw [hmul s₁, hmul s₂, hmul s, hloc]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero]
    rw [hs]
    ring
  · simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.ofReal_re, Complex.I_im, mul_zero, mul_one, neg_zero,
      zero_add]
    have hskew' :
        2 / π * β * (s : ℝ) * t * Real.log |t| =
          2 / π * β₁ * (s₁ : ℝ) * t * Real.log |t| +
            2 / π * β₂ * (s₂ : ℝ) * t * Real.log |t| := by
      have := congrArg (fun x ↦ 2 / π * x * (t * Real.log |t|)) hskew
      linarith
    linarith

/-- Closed-form equivalence for `S₁`-location additivity when `α ≠ 1`. -/
theorem stableS1Location_add_iff_of_ne_one {α : ℝ} (hα1 : α ≠ 1)
    (β₁ β₂ β : ℝ) (s₁ s₂ s : ℝ≥0) (m₁ m₂ m : ℝ) :
    stableS1Location α β s m =
        stableS1Location α β₁ s₁ m₁ + stableS1Location α β₂ s₂ m₂ ↔
      m = m₁ + m₂ +
        (β * (s : ℝ) - β₁ * (s₁ : ℝ) - β₂ * (s₂ : ℝ)) * Real.tan (π * α / 2) := by
  rw [stableS1Location_of_ne_one hα1, stableS1Location_of_ne_one hα1,
    stableS1Location_of_ne_one hα1]
  constructor <;> intro h <;> linarith

/-- `n`-fold i.i.d. scaling law for the symmetric stable characteristic exponent. -/
theorem stableExponent_nsmul_scaling {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 2)
    (n : ℕ) (s : ℝ≥0) (t : ℝ) :
    (n : ℂ) * stableCharacteristicExponent α 0 ((s : ℝ) * t) =
      stableCharacteristicExponent α 0 (((n : ℝ) ^ (1 / α) * (s : ℝ)) * t) := by
  have hα0 : α ≠ 0 := hα.1.ne'
  rw [stableExponent_zero_skew hα0, stableExponent_zero_skew hα0]
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnr_nonneg : 0 ≤ (n : ℝ) ^ (1 / α) := Real.rpow_nonneg hn_nonneg _
  have habs :
      |((n : ℝ) ^ (1 / α) * (s : ℝ)) * t| ^ α = (n : ℝ) * |(s : ℝ) * t| ^ α := by
    rw [mul_assoc, abs_mul, abs_of_nonneg hnr_nonneg,
      Real.mul_rpow hnr_nonneg (abs_nonneg _), ← Real.rpow_mul hn_nonneg,
      one_div_mul_cancel hα0, Real.rpow_one]
  rw [habs]
  push_cast
  ring

/-- Characteristic-function factorization for the convolution of two stable distributions,
bridging `stableCharacteristicExponent` additivity directly to
`stableMeasure_conv_stableMeasure_of_eq`. -/
theorem charFun_stableMeasure_conv_eq {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 2)
    {β₁ β₂ β : ℝ} (hβ₁ : |β₁| ≤ 1) (hβ₂ : |β₂| ≤ 1) (hβ : |β| ≤ 1)
    {s₁ s₂ s : ℝ≥0} {m₁ m₂ m : ℝ}
    (hs : (s : ℝ) ^ α = (s₁ : ℝ) ^ α + (s₂ : ℝ) ^ α)
    (hskew : β * (s : ℝ) ^ α = β₁ * (s₁ : ℝ) ^ α + β₂ * (s₂ : ℝ) ^ α)
    (hloc : stableS1Location α β s m =
      stableS1Location α β₁ s₁ m₁ + stableS1Location α β₂ s₂ m₂)
    (t : ℝ) :
    charFun (stableMeasure α β₁ s₁ m₁ ∗ stableMeasure α β₂ s₂ m₂) t =
        charFun (stableMeasure α β₁ s₁ m₁) t *
          charFun (stableMeasure α β₂ s₂ m₂) t ∧
      charFun (stableMeasure α β₁ s₁ m₁) t *
          charFun (stableMeasure α β₂ s₂ m₂) t =
        charFun (stableMeasure α β s m) t := by
  have hfac :
      charFun (stableMeasure α β₁ s₁ m₁ ∗ stableMeasure α β₂ s₂ m₂) t =
        charFun (stableMeasure α β₁ s₁ m₁) t *
          charFun (stableMeasure α β₂ s₂ m₂) t :=
    charFun_conv t
  have hconv :
      stableMeasure α β₁ s₁ m₁ ∗ stableMeasure α β₂ s₂ m₂ =
        stableMeasure α β s m :=
    stableMeasure_conv_stableMeasure_of_eq hα hβ₁ hβ₂ hβ hs hskew hloc
  refine ⟨hfac, ?_⟩
  rw [← hfac, hconv]

/-- Gaussian boundary (`α = 2`) scaling additivity of the stable characteristic exponent,
independent of skewness parameters `β₁, β₂, β`. -/
theorem stableExponent_two_scaling_additivity (β₁ β₂ β : ℝ)
    (s₁ s₂ : ℝ≥0) (t : ℝ) :
    stableCharacteristicExponent 2 β₁ ((s₁ : ℝ) * t) +
        stableCharacteristicExponent 2 β₂ ((s₂ : ℝ) * t) =
      stableCharacteristicExponent 2 β
        (Real.sqrt ((s₁ : ℝ) ^ 2 + (s₂ : ℝ) ^ 2) * t) := by
  rw [stableCharacteristicExponent_two, stableCharacteristicExponent_two,
    stableCharacteristicExponent_two]
  have hsq :
      (Real.sqrt ((s₁ : ℝ) ^ 2 + (s₂ : ℝ) ^ 2) * t) ^ 2 =
        ((s₁ : ℝ) ^ 2 + (s₂ : ℝ) ^ 2) * t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  rw [hsq]
  push_cast
  ring

/-- Cauchy boundary (`α = 1, β = 0`) scaling additivity of the stable characteristic exponent. -/
theorem stableExponent_one_zero_scaling_additivity (s₁ s₂ : ℝ≥0) (t : ℝ) :
    stableCharacteristicExponent 1 0 ((s₁ : ℝ) * t) +
        stableCharacteristicExponent 1 0 ((s₂ : ℝ) * t) =
      stableCharacteristicExponent 1 0 (((s₁ : ℝ) + (s₂ : ℝ)) * t) := by
  rw [stableCharacteristicExponent_one_zero, stableCharacteristicExponent_one_zero,
    stableCharacteristicExponent_one_zero, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg s₁.coe_nonneg, abs_of_nonneg s₂.coe_nonneg,
    abs_of_nonneg (add_nonneg s₁.coe_nonneg s₂.coe_nonneg)]
  push_cast
  ring

/-! ## Section 2: Lévy Measure Power-Law Tails and Scale Homogeneity -/

private lemma stableLevyDensity_coeff_eq {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 2) :
    Real.Gamma (1 + α) * Real.sin (π * α / 2) / π = α * stableTailConstant α := by
  rw [stableTailConstant_def, add_comm 1 α, Real.Gamma_add_one hα.1.ne']
  ring

/-- Exact Pareto power-law tail measure of `stableLevyMeasure α β` on `{x | r < |x|}`
expressed directly in terms of `stableTailConstant α`. -/
theorem stableLevyMeasure_tail_rpow {α β r : ℝ} (hα : α ∈ Ioo (0 : ℝ) 2)
    (hβ : |β| ≤ 1) (hr : 0 < r) :
    stableLevyMeasure α β {x : ℝ | r < |x|} =
      ENNReal.ofReal (2 * stableTailConstant α * r ^ (-α)) := by
  rw [stableLevyMeasure_abs_gt hα hβ hr]
  congr 1
  have hα0 : α ≠ 0 := hα.1.ne'
  rw [add_comm 1 α, Real.Gamma_add_one hα0, stableTailConstant_def, Real.rpow_neg hr.le]
  field_simp [hα0]

/-- Real-valued two-sided Pareto tail mass of `stableLevyMeasure α β`. -/
theorem stableLevyMeasure_tail_toReal {α β r : ℝ} (hα : α ∈ Ioo (0 : ℝ) 2)
    (hβ : |β| ≤ 1) (hr : 0 < r) :
    (stableLevyMeasure α β {x : ℝ | r < |x|}).toReal =
      2 * stableTailConstant α * r ^ (-α) := by
  rw [stableLevyMeasure_tail_rpow hα hβ hr, ENNReal.toReal_ofReal]
  exact mul_nonneg (mul_nonneg zero_le_two (stableTailConstant_pos hα).le)
    (Real.rpow_nonneg hr.le _)

/-- Real-valued right Pareto tail mass of `stableLevyMeasure α β` on `(r, ∞)`. -/
theorem stableLevyMeasure_Ioi_toReal {α β r : ℝ} (hα : α ∈ Ioo (0 : ℝ) 2)
    (hβ : |β| ≤ 1) (hr : 0 < r) :
    (stableLevyMeasure α β (Ioi r)).toReal =
      stableTailConstant α * (1 + β) * r ^ (-α) := by
  have h := rpow_mul_toReal_stableLevyMeasure_Ioi hα hβ hr
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  rw [Real.rpow_neg hr.le, eq_mul_inv_iff_mul_eq₀ hrα.ne', mul_comm]
  exact h

/-- Real-valued left Pareto tail mass of `stableLevyMeasure α β` on `(-∞, -r)`. -/
theorem stableLevyMeasure_Iio_toReal {α β r : ℝ} (hα : α ∈ Ioo (0 : ℝ) 2)
    (hβ : |β| ≤ 1) (hr : 0 < r) :
    (stableLevyMeasure α β (Iio (-r))).toReal =
      stableTailConstant α * (1 - β) * r ^ (-α) := by
  have h := rpow_mul_toReal_stableLevyMeasure_Iio hα hβ hr
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  rw [Real.rpow_neg hr.le, eq_mul_inv_iff_mul_eq₀ hrα.ne', mul_comm]
  exact h

/-- Positive scale homogeneity of degree `-(α + 1)` for `stableLevyDensity`. -/
theorem stableLevyDensity_scale_homog {α β c x : ℝ} (hα : α ∈ Ioo (0 : ℝ) 2)
    (hβ : |β| ≤ 1) (hc : 0 < c) :
    stableLevyDensity α β (c * x) =
      c ^ (-(α + 1)) * stableLevyDensity α β x := by
  by_cases hx : x = 0
  · subst hx
    simp [stableLevyDensity_zero]
  · have hcx : c * x ≠ 0 := mul_ne_zero hc.ne' hx
    rw [stableLevyDensity_of_ne_zero hα hβ hcx,
      stableLevyDensity_of_ne_zero hα hβ hx,
      abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg x)]
    simp only [mul_pos_iff_of_pos_left hc]
    ring

/-- Positive scale homogeneity of degree `-α` for the two-sided tail mass of
`stableLevyMeasure α β`. -/
theorem stableLevyMeasure_tail_scale_homog {α β c r : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 2) (hβ : |β| ≤ 1) (hc : 0 < c) (hr : 0 < r) :
    (stableLevyMeasure α β {x : ℝ | c * r < |x|}).toReal =
      c ^ (-α) * (stableLevyMeasure α β {x : ℝ | r < |x|}).toReal := by
  rw [stableLevyMeasure_tail_toReal hα hβ (mul_pos hc hr),
    stableLevyMeasure_tail_toReal hα hβ hr, Real.mul_rpow hc.le hr.le]
  ring

/-- The two-sided tail mass `r ↦ (stableLevyMeasure α β {|x| > r}).toReal` is antitone on
`(0, ∞)`. -/
theorem stableLevyMeasure_tail_antitoneOn {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 2)
    (hβ : |β| ≤ 1) :
    AntitoneOn
      (fun r : ℝ ↦ (stableLevyMeasure α β {x : ℝ | r < |x|}).toReal)
      (Ioi (0 : ℝ)) := by
  intro r₁ hr₁ r₂ hr₂ hle
  dsimp only
  rw [stableLevyMeasure_tail_toReal hα hβ hr₁,
    stableLevyMeasure_tail_toReal hα hβ hr₂]
  have hc : 0 ≤ 2 * stableTailConstant α :=
    mul_nonneg zero_le_two (stableTailConstant_pos hα).le
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hr₁ hle (neg_nonpos.mpr hα.1.le)) hc

/-- The two-sided Lévy tail mass vanishes as the cutoff `r → ∞`. -/
theorem tendsto_stableLevyMeasure_tail_atTop {α β : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 2) (hβ : |β| ≤ 1) :
    Tendsto (fun r : ℝ ↦ (stableLevyMeasure α β {x : ℝ | r < |x|}).toReal)
      atTop (𝓝 0) := by
  have hev :
      (fun r : ℝ ↦ (stableLevyMeasure α β {x : ℝ | r < |x|}).toReal) =ᶠ[atTop]
        fun r : ℝ ↦ 2 * stableTailConstant α * r ^ (-α) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact stableLevyMeasure_tail_toReal hα hβ hr
  rw [tendsto_congr' hev]
  have hpow : Tendsto (fun r : ℝ ↦ r ^ (-α)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hα.1
  simpa using hpow.const_mul (2 * stableTailConstant α)

/-- The real-valued two-sided Lévy tail mass diverges to `∞` as `r → 0⁺`. -/
theorem tendsto_stableLevyMeasure_tail_nhdsGT_zero {α β : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 2) (hβ : |β| ≤ 1) :
    Tendsto (fun r : ℝ ↦ (stableLevyMeasure α β {x : ℝ | r < |x|}).toReal)
      (𝓝[>] 0) atTop := by
  have hev :
      (fun r : ℝ ↦ (stableLevyMeasure α β {x : ℝ | r < |x|}).toReal) =ᶠ[𝓝[>] 0]
        fun r : ℝ ↦ 2 * stableTailConstant α * (r⁻¹) ^ α := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [stableLevyMeasure_tail_toReal hα hβ hr, Real.rpow_neg hr.le,
      Real.inv_rpow hr.le]
  rw [tendsto_congr' hev]
  have hinv : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero
  have hpow : Tendsto (fun r : ℝ ↦ (r⁻¹) ^ α) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop hα.1).comp hinv
  exact hpow.const_mul_atTop (mul_pos zero_lt_two (stableTailConstant_pos hα))

/-- The `ℝ≥0∞`-valued two-sided Lévy tail mass converges topologically to `⊤` as `r → 0⁺`. -/
theorem tendsto_stableLevyMeasure_tail_ennreal_nhdsGT_zero {α β : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 2) (hβ : |β| ≤ 1) :
    Tendsto (fun r : ℝ ↦ stableLevyMeasure α β {x : ℝ | r < |x|})
      (𝓝[>] 0) (𝓝 ⊤) := by
  have hev :
      (fun r : ℝ ↦ stableLevyMeasure α β {x : ℝ | r < |x|}) =ᶠ[𝓝[>] 0]
        fun r : ℝ ↦
          ENNReal.ofReal ((stableLevyMeasure α β {x : ℝ | r < |x|}).toReal) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [ENNReal.ofReal_toReal (stableLevyMeasure_abs_gt_ne_top hr)]
  rw [tendsto_congr' hev]
  exact ENNReal.tendsto_ofReal_atTop.comp
    (tendsto_stableLevyMeasure_tail_nhdsGT_zero hα hβ)

/-! ## Section 3: Truncated Lévy–Khintchine Moments and Compensated Integrals -/

/-- Exact small-jump second moment of `stableLevyMeasure α β` on `Metric.ball 0 r` expressed
via `stableTailConstant α`. -/
theorem stableLevyMeasure_ball_sq_eq {α β r : ℝ} (hα : α ∈ Ioo (0 : ℝ) 2)
    (hβ : |β| ≤ 1) (hr : 0 ≤ r) :
    ∫ x in Metric.ball (0 : ℝ) r, x ^ 2 ∂stableLevyMeasure α β =
      2 * α * stableTailConstant α / (2 - α) * r ^ (2 - α) := by
  rw [integral_sq_stableLevyMeasure_ball hα hβ hr, stableLevyDensity_coeff_eq hα]
  ring

private lemma stableLevyMeasure_abs_eq_zero (α β r : ℝ) :
    stableLevyMeasure α β {x : ℝ | |x| = r} = 0 := by
  have hsub : {x : ℝ | |x| = r} ⊆ ({r} ∪ {-r} : Set ℝ) := by
    intro x hx
    rcases eq_or_eq_neg_of_abs_eq hx with rfl | rfl <;> simp
  refine measure_mono_null hsub ?_
  rw [measure_union_null_iff]
  exact ⟨measure_singleton r, measure_singleton (-r)⟩

/-- Generalized `q`-th truncated moment `min (r^q) (|x|^q)` for `α < q` and `r > 0`:
both Lévy–Khintchine integrability and the exact closed-form integral. -/
theorem stableLevyMeasure_truncMoment_rpow_cutoff {α β q r : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 2) (hβ : |β| ≤ 1) (hq : α < q) (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ min (r ^ q) (|x| ^ q)) (stableLevyMeasure α β) ∧
      ∫ x : ℝ, min (r ^ q) (|x| ^ q) ∂stableLevyMeasure α β =
        2 * q * stableTailConstant α / (q - α) * r ^ (q - α) := by
  set μ := stableLevyMeasure α β
  set f : ℝ → ℝ := fun x ↦ min (r ^ q) (|x| ^ q)
  set B : Set ℝ := Metric.ball (0 : ℝ) r
  set O : Set ℝ := {x : ℝ | r < |x|}
  have hq0 : 0 < q := lt_trans hα.1 hq
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hO_meas : MeasurableSet O := measurableSet_lt measurable_const continuous_abs.measurable
  have hBO_disj : Disjoint B O := by
    rw [Set.disjoint_left]
    intro x hxB hxO
    simp only [B, Metric.mem_ball, Real.dist_eq, sub_zero] at hxB
    exact not_lt.mpr hxB.le hxO
  have hcompl_zero : μ (B ∪ O)ᶜ = 0 := by
    have hsub : (B ∪ O)ᶜ ⊆ {x : ℝ | |x| = r} := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_union, B, O, Metric.mem_ball,
        Real.dist_eq, sub_zero, Set.mem_ofPred_eq, not_or, not_lt] at hx
      exact le_antisymm hx.2 hx.1
    exact measure_mono_null hsub (stableLevyMeasure_abs_eq_zero α β r)
  have hf_B : EqOn f (fun x : ℝ ↦ |x| ^ q) B := by
    intro x hx
    simp only [B, Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    exact min_eq_right (Real.rpow_le_rpow (abs_nonneg x) hx.le hq0.le)
  have hf_O : EqOn f (fun _ : ℝ ↦ r ^ q) O := by
    intro x hx
    exact min_eq_left (Real.rpow_le_rpow hr.le (le_of_lt hx) hq0.le)
  have hint_B : IntegrableOn f B μ :=
    (integrableOn_abs_rpow_stableLevyMeasure hq r).congr_fun hf_B.symm hB_meas
  have hint_O : IntegrableOn f O μ := by
    have hfin : μ O < ⊤ := (stableLevyMeasure_abs_gt_ne_top hr).lt_top
    have hconst : IntegrableOn (fun _ : ℝ ↦ r ^ q) O μ :=
      integrableOn_const (hs := hfin.ne)
    exact hconst.congr_fun hf_O.symm hO_meas
  have hint_union : IntegrableOn f (B ∪ O) μ := hint_B.union hint_O
  have hint_univ : Integrable f μ := by
    rw [← integrableOn_univ]
    have hae : (B ∪ O : Set ℝ) =ᵐ[μ] Set.univ := by
      rw [MeasureTheory.ae_eq_univ]
      exact hcompl_zero
    exact hint_union.congr_set_ae hae.symm
  have hI_B : ∫ x in B, f x ∂μ =
      2 * α * stableTailConstant α / (q - α) * r ^ (q - α) := by
    rw [setIntegral_congr_fun hB_meas hf_B,
      integral_abs_rpow_stableLevyMeasure_ball hα hβ hq hr.le,
      stableLevyDensity_coeff_eq hα]
    ring
  have hI_O : ∫ x in O, f x ∂μ =
      2 * stableTailConstant α * r ^ (q - α) := by
    rw [setIntegral_congr_fun hO_meas hf_O, setIntegral_const, smul_eq_mul,
      Measure.real, stableLevyMeasure_tail_toReal hα hβ hr]
    have hpow : r ^ (-α) * r ^ q = r ^ (q - α) := by
      rw [← Real.rpow_add hr, neg_add_eq_sub]
    calc
      2 * stableTailConstant α * r ^ (-α) * r ^ q =
          2 * stableTailConstant α * (r ^ (-α) * r ^ q) := by ring
      _ = 2 * stableTailConstant α * r ^ (q - α) := by rw [hpow]
  have hI_univ : ∫ x : ℝ, f x ∂μ = ∫ x in B ∪ O, f x ∂μ := by
    rw [← setIntegral_univ]
    symm
    exact setIntegral_congr_set (MeasureTheory.ae_eq_univ.mpr hcompl_zero)
  refine ⟨hint_univ, ?_⟩
  rw [hI_univ, setIntegral_union hBO_disj hO_meas hint_B hint_O, hI_B, hI_O]
  have hqa : q - α ≠ 0 := sub_ne_zero.mpr hq.ne'
  field_simp [hqa]
  ring

/-- Generalized `q`-th truncated moment `min 1 (|x|^q)` for `α < q`. -/
theorem stableLevyMeasure_truncMoment_rpow {α β q : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 2) (hβ : |β| ≤ 1) (hq : α < q) :
    Integrable (fun x : ℝ ↦ min 1 (|x| ^ q)) (stableLevyMeasure α β) ∧
      ∫ x : ℝ, min 1 (|x| ^ q) ∂stableLevyMeasure α β =
        2 * q * stableTailConstant α / (q - α) := by
  simpa using stableLevyMeasure_truncMoment_rpow_cutoff hα hβ hq zero_lt_one

/-- Truncated second moment `min (r^2) (x^2)` with general cutoff `r > 0`:
both Lévy–Khintchine integrability and the exact closed-form integral. -/
theorem stableLevyMeasure_truncSecondMoment_cutoff {α β r : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 2) (hβ : |β| ≤ 1) (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ min (r ^ 2) (x ^ 2)) (stableLevyMeasure α β) ∧
      ∫ x : ℝ, min (r ^ 2) (x ^ 2) ∂stableLevyMeasure α β =
        4 * stableTailConstant α / (2 - α) * r ^ (2 - α) := by
  have h := stableLevyMeasure_truncMoment_rpow_cutoff hα hβ hα.2 hr
  have hfun :
      (fun x : ℝ ↦ min (r ^ (2 : ℝ)) (|x| ^ (2 : ℝ))) =
        fun x : ℝ ↦ min (r ^ 2) (x ^ 2) := by
    ext x
    rw [show r ^ (2 : ℝ) = r ^ (2 : ℕ) from Real.rpow_two r,
      show |x| ^ (2 : ℝ) = |x| ^ (2 : ℕ) from Real.rpow_two |x|, sq_abs]
  rw [hfun] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  ring

/-- Canonical Lévy–Khintchine truncated second moment `min 1 (x^2)` for
`stableLevyMeasure α β`: proves both integrability and the exact closed-form value
`4 * stableTailConstant α / (2 - α)`. -/
theorem stableLevyMeasure_truncSecondMoment {α β : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 2) (hβ : |β| ≤ 1) :
    Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) (stableLevyMeasure α β) ∧
      ∫ x : ℝ, min 1 (x ^ 2) ∂stableLevyMeasure α β =
        4 * stableTailConstant α / (2 - α) := by
  simpa using stableLevyMeasure_truncSecondMoment_cutoff hα hβ zero_lt_one

/-- `lintegral` finiteness of the canonical Lévy–Khintchine weight `min 1 (x^2)`. -/
theorem stableLevyMeasure_lintegral_truncSecondMoment_lt_top {α β : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 2) (hβ : |β| ≤ 1) :
    ∫⁻ x : ℝ, ENNReal.ofReal (min 1 (x ^ 2)) ∂stableLevyMeasure α β < ⊤ := by
  have hint := (stableLevyMeasure_truncSecondMoment hα hβ).1
  have hnonneg : ∀ x : ℝ, 0 ≤ min (1 : ℝ) (x ^ 2) := fun x ↦
    le_min zero_le_one (sq_nonneg x)
  have hcongr :
      (fun x : ℝ ↦ ENNReal.ofReal (min (1 : ℝ) (x ^ 2))) =
        fun x : ℝ ↦ ‖min (1 : ℝ) (x ^ 2)‖ₑ := by
    ext x
    rw [Real.eNorm_eq_ofReal (hnonneg x)]
  rw [hcongr]
  exact hint.2

/-- Bridge between `stableLevyMeasure`, compensated Lévy–Khintchine integrability,
principal-value convergence as `ε → 0`, and vanishing small-jump second moment as `r → 0⁺`. -/
theorem stableLevyMeasure_compensatedIntegral_smallJump {α β : ℝ}
    (t : ℝ) :
    Integrable
        (fun x : ℝ ↦
          Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
            (t * Real.sin x : ℝ) * Complex.I)
        (stableLevyMeasure α β) ∧
      Tendsto
        (fun ε : ℝ ↦
          ∫ x in {x : ℝ | ε < |x|},
            Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
              (t * Real.sin x : ℝ) * Complex.I ∂stableLevyMeasure α β)
        (𝓝 0)
        (𝓝 (∫ x : ℝ,
          Complex.exp ((t * x : ℝ) * Complex.I) - 1 -
            (t * Real.sin x : ℝ) * Complex.I ∂stableLevyMeasure α β)) ∧
      Tendsto
        (fun r : ℝ ↦
          ∫ x in Metric.ball (0 : ℝ) r, x ^ 2 ∂stableLevyMeasure α β)
        (𝓝[≥] 0) (𝓝 0) :=
  ⟨integrable_exp_sub_one_sub_sin_stableLevyMeasure α β t,
    tendsto_integral_exp_sub_one_sub_sin_stableLevyMeasure α β t,
    tendsto_integral_sq_stableLevyMeasure_ball_zero⟩

/-! ## Section 4: Affine Quantiles, Wasserstein Distances, Stable Sums, and Tail Transfer -/

/-- Exact affine quantile transformation for `stableMeasure α β s m`:
for `t ∈ (0, 1)`, the quantile at scale `s` and location `m` equals
`m + s * (stableMeasure α β 1 0).quantile t`. -/
theorem quantile_stableMeasure_eq_affine {α β : ℝ} (hα : α ∈ Ioc (0 : ℝ) 2)
    (hβ : |β| ≤ 1) (s : ℝ≥0) (m : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (stableMeasure α β s m).quantile t =
      m + (s : ℝ) * (stableMeasure α β 1 0).quantile t := by
  by_cases hs : s = 0
  · subst hs
    rw [stableMeasure_zero_scale hα hβ m, Measure.quantile_dirac m ht.1 ht.2.le]
    simp
  · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.coe_nonneg (Ne.symm (NNReal.coe_ne_zero.mpr hs))
    have : IsProbabilityMeasure (stableMeasure α β 1 0) :=
      isProbabilityMeasure_stableMeasure hα hβ 1 0
    have hcdf : ∀ x : ℝ,
        cdf (stableMeasure α β s m) x =
          cdf (stableMeasure α β 1 0) ((x - m) / (s : ℝ)) := fun x ↦ by
      rw [← stableMeasure_one_zero_map_affine (α := α) (β := β) (s := s) (m := m)]
      exact cdf_map_affine_of_pos hspos x
    have hiff : ∀ x : ℝ,
        (stableMeasure α β s m).quantile t ≤ x ↔
          m + (s : ℝ) * (stableMeasure α β 1 0).quantile t ≤ x := fun x ↦ by
      rw [Measure.quantile_le_iff _ ht.1 ht.2, hcdf,
        ← Measure.quantile_le_iff _ ht.1 ht.2, le_div_iff₀ hspos]
      constructor <;> intro h <;> linarith
    exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

private lemma wassersteinEDist_stableMeasure_same_loc_of_integrable
    {α β p : ℝ} (hα : α ∈ Ioc (0 : ℝ) 2) (hβ : |β| ≤ 1) (hp1 : 1 ≤ p)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ p) (stableMeasure α β 1 0))
    (s₁ s₂ : ℝ≥0) (m : ℝ) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (stableMeasure α β s₁ m) (stableMeasure α β s₂ m) < ⊤ ∧
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (stableMeasure α β s₁ m) (stableMeasure α β s₂ m)).toReal ^ p =
        |(s₁ : ℝ) - (s₂ : ℝ)| ^ p *
          ∫ x : ℝ, |x| ^ p ∂stableMeasure α β 1 0 := by
  have : IsProbabilityMeasure (stableMeasure α β s₁ m) :=
    isProbabilityMeasure_stableMeasure hα hβ s₁ m
  have : IsProbabilityMeasure (stableMeasure α β s₂ m) :=
    isProbabilityMeasure_stableMeasure hα hβ s₂ m
  have : IsProbabilityMeasure (stableMeasure α β 1 0) :=
    isProbabilityMeasure_stableMeasure hα hβ 1 0
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  set μ₁ := stableMeasure α β s₁ m
  set μ₂ := stableMeasure α β s₂ m
  set μ₀ := stableMeasure α β 1 0
  have hW_pow :=
    TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
      hp_ge1 μ₁ μ₂
  rw [hp_toReal] at hW_pow
  have hae_sub :
      (fun t : ℝ ↦ ‖μ₁.quantile t - μ₂.quantile t‖ₑ ^ p) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t : ℝ ↦ ‖(s₁ : ℝ) - (s₂ : ℝ)‖ₑ ^ p * ‖μ₀.quantile t‖ₑ ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [quantile_stableMeasure_eq_affine hα hβ s₁ m ht,
      quantile_stableMeasure_eq_affine hα hβ s₂ m ht]
    have hdiff :
        m + (s₁ : ℝ) * μ₀.quantile t - (m + (s₂ : ℝ) * μ₀.quantile t) =
          ((s₁ : ℝ) - (s₂ : ℝ)) * μ₀.quantile t := by ring
    rw [hdiff, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  have hlint_q :
      ∫⁻ t in Ioo (0 : ℝ) 1, ‖μ₀.quantile t‖ₑ ^ p =
        ∫⁻ x : ℝ, ‖x‖ₑ ^ p ∂μ₀ := by
    have hmp := Measure.measurePreserving_quantile μ₀
    have hmeas : Measurable (fun x : ℝ ↦ ‖x‖ₑ ^ p) :=
      (continuous_eNorm.measurable).pow_const p
    simpa [Function.comp_def] using hmp.lintegral_comp hmeas
  have hlint_eq :
      ∫⁻ x : ℝ, ‖x‖ₑ ^ p ∂μ₀ = ENNReal.ofReal (∫ x : ℝ, |x| ^ p ∂μ₀) := by
    have hcongr :
        (fun x : ℝ ↦ ‖x‖ₑ ^ p) = fun x : ℝ ↦ ENNReal.ofReal (|x| ^ p) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) hp0.le]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg x) p)]
  have hW_eq :
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₁ μ₂ ^ p =
        ENNReal.ofReal (|(s₁ : ℝ) - (s₂ : ℝ)| ^ p * ∫ x : ℝ, |x| ^ p ∂μ₀) := by
    rw [hW_pow, lintegral_congr_ae hae_sub,
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top),
      hlint_q, hlint_eq, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) p)]
  have hW_lt_top : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ₁ μ₂ < ⊤ := by
    by_contra htop
    rw [not_lt_top_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hp0] at hW_eq
    exact ENNReal.top_ne_ofReal hW_eq
  refine ⟨hW_lt_top, ?_⟩
  have hint_nn : 0 ≤ ∫ x : ℝ, |x| ^ p ∂μ₀ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) p
  have htoReal := congrArg ENNReal.toReal hW_eq
  rw [← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) hint_nn)]
    at htoReal
  exact htoReal

/-- Exact Wasserstein-`p` distance between two `α`-stable distributions with the same
location `m` and skewness `β` for `1 ≤ p < α ≤ 2`. -/
theorem wassersteinEDist_stableMeasure_same_loc {α β p : ℝ}
    (hα : α ∈ Ioc (1 : ℝ) 2) (hβ : |β| ≤ 1) (hp1 : 1 ≤ p) (hpα : p < α)
    (s₁ s₂ : ℝ≥0) (m : ℝ) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (stableMeasure α β s₁ m) (stableMeasure α β s₂ m) < ⊤ ∧
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (stableMeasure α β s₁ m) (stableMeasure α β s₂ m)).toReal ^ p =
        |(s₁ : ℝ) - (s₂ : ℝ)| ^ p *
          ∫ x : ℝ, |x| ^ p ∂stableMeasure α β 1 0 := by
  have hα02 : α ∈ Ioc (0 : ℝ) 2 := ⟨lt_trans zero_lt_one hα.1, hα.2⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hint : Integrable (fun x : ℝ ↦ |x| ^ p) (stableMeasure α β 1 0) :=
    (integrable_abs_rpow_stableMeasure_iff hα02 hβ hp0).mpr (Or.inr (Or.inr hpα))
  exact wassersteinEDist_stableMeasure_same_loc_of_integrable hα02 hβ hp1 hint s₁ s₂ m

/-- Exact Wasserstein-`p` distance at the Gaussian boundary `α = 2` for any `1 ≤ p`
(including `p = 2`) and equal location `m`. -/
theorem wassersteinEDist_stableMeasure_two_same_loc {β p : ℝ}
    (hβ : |β| ≤ 1) (hp1 : 1 ≤ p) (s₁ s₂ : ℝ≥0) (m : ℝ) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (stableMeasure 2 β s₁ m) (stableMeasure 2 β s₂ m) < ⊤ ∧
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (stableMeasure 2 β s₁ m) (stableMeasure 2 β s₂ m)).toReal ^ p =
        |(s₁ : ℝ) - (s₂ : ℝ)| ^ p *
          ∫ x : ℝ, |x| ^ p ∂stableMeasure 2 β 1 0 := by
  have hα02 : (2 : ℝ) ∈ Ioc (0 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hint : Integrable (fun x : ℝ ↦ |x| ^ p) (stableMeasure 2 β 1 0) :=
    (integrable_abs_rpow_stableMeasure_iff hα02 hβ hp0).mpr (Or.inr (Or.inl rfl))
  exact wassersteinEDist_stableMeasure_same_loc_of_integrable hα02 hβ hp1 hint s₁ s₂ m

/-- Exact Wasserstein-`p` distance between two `α`-stable distributions with the same scale
`s` and skewness `β`, for all `α ∈ (0, 2]` and `1 ≤ p`: it equals the location shift
`|m₁ - m₂|`. -/
theorem wassersteinEDist_stableMeasure_same_scale {α β p : ℝ}
    (hα : α ∈ Ioc (0 : ℝ) 2) (hβ : |β| ≤ 1) (hp1 : 1 ≤ p)
    (s : ℝ≥0) (m₁ m₂ : ℝ) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (stableMeasure α β s m₁) (stableMeasure α β s m₂) =
      ENNReal.ofReal |m₁ - m₂| := by
  have : IsProbabilityMeasure (stableMeasure α β s m₁) :=
    isProbabilityMeasure_stableMeasure hα hβ s m₁
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1
  have hshift :
      stableMeasure α β s m₂ =
        (stableMeasure α β s m₁).map (· + (m₂ - m₁)) := by
    have hmap :=
      stableMeasure_map_affine (α := α) (β := β) (s := s) (m := m₁)
        (a := m₂ - m₁) (b := 1) (Or.inl one_ne_zero)
    have hfun : (fun x : ℝ ↦ (m₂ - m₁) + 1 * x) = fun x : ℝ ↦ x + (m₂ - m₁) := by
      ext x; ring
    rw [hfun] at hmap
    simpa [Real.sign_one, sub_add_cancel] using hmap.symm
  rw [hshift,
    TauCeti.wassersteinEDist_map_add_right_eq_enorm continuous_edist.measurable hp_ge1,
    Real.eNorm_eq_ofReal_abs, abs_sub_comm]

/-- General Wasserstein-`p` triangle bound between two `α`-stable distributions with common
skewness `β` and `1 ≤ p < α ≤ 2`. -/
theorem wassersteinEDist_stableMeasure_le {α β p : ℝ}
    (hα : α ∈ Ioc (1 : ℝ) 2) (hβ : |β| ≤ 1) (hp1 : 1 ≤ p) (hpα : p < α)
    (s₁ s₂ : ℝ≥0) (m₁ m₂ : ℝ) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (stableMeasure α β s₁ m₁) (stableMeasure α β s₂ m₂) < ⊤ ∧
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (stableMeasure α β s₁ m₁) (stableMeasure α β s₂ m₂)).toReal ≤
        |m₁ - m₂| +
          |(s₁ : ℝ) - (s₂ : ℝ)| *
            (∫ x : ℝ, |x| ^ p ∂stableMeasure α β 1 0) ^ (1 / p) := by
  have hα02 : α ∈ Ioc (0 : ℝ) 2 := ⟨lt_trans zero_lt_one hα.1, hα.2⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1
  have htri :=
    TauCeti.wassersteinEDist_triangle continuous_edist.measurable hp_ge1
      (stableMeasure α β s₁ m₁) (stableMeasure α β s₁ m₂)
      (stableMeasure α β s₂ m₂)
  have hscale := wassersteinEDist_stableMeasure_same_scale hα02 hβ hp1 s₁ m₁ m₂
  have hloc := wassersteinEDist_stableMeasure_same_loc hα hβ hp1 hpα s₁ s₂ m₂
  have hlt :
      TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (stableMeasure α β s₁ m₁) (stableMeasure α β s₂ m₂) < ⊤ := by
    calc
      TauCeti.wassersteinEDist (ENNReal.ofReal p)
            (stableMeasure α β s₁ m₁) (stableMeasure α β s₂ m₂) ≤
          ENNReal.ofReal |m₁ - m₂| +
            TauCeti.wassersteinEDist (ENNReal.ofReal p)
              (stableMeasure α β s₁ m₂) (stableMeasure α β s₂ m₂) := by
        simpa [hscale] using htri
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hloc.1⟩
  have hloc_toReal :
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (stableMeasure α β s₁ m₂) (stableMeasure α β s₂ m₂)).toReal =
        |(s₁ : ℝ) - (s₂ : ℝ)| *
          (∫ x : ℝ, |x| ^ p ∂stableMeasure α β 1 0) ^ (1 / p) := by
    have hint_nn : 0 ≤ ∫ x : ℝ, |x| ^ p ∂stableMeasure α β 1 0 :=
      integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) p
    have hpow := congrArg (fun x : ℝ ↦ x ^ (1 / p)) hloc.2
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne',
      Real.rpow_one, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) p) hint_nn,
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne',
      Real.rpow_one] at hpow
    exact hpow
  refine ⟨hlt, ?_⟩
  have htri_real :
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
            (stableMeasure α β s₁ m₁) (stableMeasure α β s₂ m₂)).toReal ≤
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
            (stableMeasure α β s₁ m₁) (stableMeasure α β s₁ m₂) +
          TauCeti.wassersteinEDist (ENNReal.ofReal p)
            (stableMeasure α β s₁ m₂) (stableMeasure α β s₂ m₂)).toReal :=
    ENNReal.toReal_mono
      (ENNReal.add_lt_top.mpr ⟨hscale ▸ ENNReal.ofReal_lt_top, hloc.1⟩).ne htri
  rw [ENNReal.toReal_add (hscale ▸ ENNReal.ofReal_ne_top) hloc.1.ne,
    hscale, ENNReal.toReal_ofReal (abs_nonneg _), hloc_toReal] at htri_real
  exact htri_real

private lemma combinedScale_rpow {α : ℝ} (hα : α ≠ 0) (s₁ s₂ : ℝ≥0) :
    (((s₁ : ℝ) ^ α + (s₂ : ℝ) ^ α) ^ (1 / α)) ^ α = (s₁ : ℝ) ^ α + (s₂ : ℝ) ^ α := by
  have hs_nonneg : 0 ≤ (s₁ : ℝ) ^ α + (s₂ : ℝ) ^ α :=
    add_nonneg (Real.rpow_nonneg s₁.coe_nonneg α) (Real.rpow_nonneg s₂.coe_nonneg α)
  rw [← Real.rpow_mul hs_nonneg, one_div_mul_cancel hα, Real.rpow_one]

private lemma stableMeasure_conv_same_skew_of_rpow {α β : ℝ}
    (hα : α ∈ Ioc (1 : ℝ) 2) (hβ : |β| ≤ 1) {s₁ s₂ sSum : ℝ≥0} (m₁ m₂ : ℝ)
    (hs : (sSum : ℝ) ^ α = (s₁ : ℝ) ^ α + (s₂ : ℝ) ^ α) :
    stableMeasure α β s₁ m₁ ∗ stableMeasure α β s₂ m₂ =
      stableMeasure α β sSum
        (m₁ + m₂ + β * Real.tan (π * α / 2) * ((sSum : ℝ) - (s₁ : ℝ) - (s₂ : ℝ))) := by
  have hα02 : α ∈ Ioc (0 : ℝ) 2 := ⟨lt_trans zero_lt_one hα.1, hα.2⟩
  have hα1 : α ≠ 1 := hα.1.ne'
  have hskew : β * (sSum : ℝ) ^ α = β * (s₁ : ℝ) ^ α + β * (s₂ : ℝ) ^ α := by
    rw [hs]
    ring
  have hloc :
      stableS1Location α β sSum
          (m₁ + m₂ + β * Real.tan (π * α / 2) * ((sSum : ℝ) - (s₁ : ℝ) - (s₂ : ℝ))) =
        stableS1Location α β s₁ m₁ + stableS1Location α β s₂ m₂ := by
    rw [stableS1Location_add_iff_of_ne_one hα1]
    ring
  exact stableMeasure_conv_stableMeasure_of_eq hα02 hβ hβ hβ hs hskew hloc

private lemma quantileCoupling_real_Iic_prod_Iic_aux (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x y : ℝ) :
    (μ.quantileCoupling ν).real (Iic x ×ˢ Iic y) = min (cdf μ x) (cdf ν y) := by
  rw [measureReal_def, Measure.quantileCoupling_Iic_prod_Iic,
    ENNReal.toReal_min (measure_ne_top μ _) (measure_ne_top ν _), cdf_eq_real, cdf_eq_real,
    measureReal_def, measureReal_def]

private lemma memLp_sub_quantileCoupling_aux {r : ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hr : 1 ≤ r)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν < ⊤) :
    MemLp (fun z : ℝ × ℝ ↦ z.1 - z.2) (ENNReal.ofReal r) (μ.quantileCoupling ν) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hp_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hopt : TauCeti.IsOptimalCoupling
      (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (ENNReal.ofReal r).toReal)
      (μ.quantileCoupling ν) μ ν := by
    rw [ENNReal.toReal_ofReal hr0.le]
    exact Measure.isOptimalCoupling_quantileCoupling μ ν hr
  convert (hopt.memLp_sub hp0 hp_top hW.ne).neg using 1
  ext z
  simp

private lemma integrable_abs_sub_rpow_quantileCoupling_aux {r : ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hr : 1 ≤ r)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν < ⊤) :
    Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ r) (μ.quantileCoupling ν) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hp_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmem := memLp_sub_quantileCoupling_aux hr hW
  have hint := hmem.integrable_norm_rpow hp0 hp_top
  rw [ENNReal.toReal_ofReal hr0.le] at hint
  simpa only [Real.norm_eq_abs] using hint

private lemma wassersteinEDist_rpow_eq_integral_quantileCoupling_aux {r : ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hr : 1 ≤ r)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν < ⊤) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν).toReal ^ r =
      ∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂(μ.quantileCoupling ν) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hp_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hopt : TauCeti.IsOptimalCoupling
      (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (ENNReal.ofReal r).toReal)
      (μ.quantileCoupling ν) μ ν := by
    rw [ENNReal.toReal_ofReal hr0.le]
    exact Measure.isOptimalCoupling_quantileCoupling μ ν hr
  have hlint := hopt.lintegral_edist_rpow_eq measurable_edist hp0 hp_top
  rw [ENNReal.toReal_ofReal hr0.le] at hlint
  have hint := integrable_abs_sub_rpow_quantileCoupling_aux hr hW
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun z ↦ Real.rpow_nonneg (abs_nonneg _) r)
  have hlhs : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (|z.1 - z.2| ^ r) ∂(μ.quantileCoupling ν) =
      TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν ^ r := by
    rw [← hlint]
    refine lintegral_congr fun z ↦ ?_
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
  rw [ENNReal.toReal_rpow, ← hlhs, ← hofReal,
    ENNReal.toReal_ofReal (integral_nonneg fun z ↦ Real.rpow_nonneg (abs_nonneg _) r)]

private lemma isProbabilityMeasure_of_wassersteinEDist_lt_top_aux
    {p : ℝ≥0∞} {μ ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hW : TauCeti.wassersteinEDist p μ ν < ⊤) : IsProbabilityMeasure μ := by
  obtain ⟨γ, hγ⟩ := TauCeti.exists_isCoupling_of_wassersteinEDist_ne_top hW.ne
  exact ⟨by rw [hγ.measure_univ_eq, measure_univ]⟩

private lemma integrable_abs_rpow_of_wassersteinEDist_lt_top_aux {r : ℝ} {μ ν : Measure ℝ}
    (hr : 0 < r) (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν < ⊤)
    (hν : Integrable (fun x : ℝ ↦ |x| ^ r) ν) :
    Integrable (fun x : ℝ ↦ |x| ^ r) μ := by
  obtain ⟨γ, hγ, hγ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hW
  have hmem_ν : MemLp id (ENNReal.ofReal r) ν :=
    (TauCeti.memLp_id_ofReal_iff_integrable_abs_rpow hr ν).mpr hν
  have hmem_snd : MemLp (Prod.snd : ℝ × ℝ → ℝ) (ENNReal.ofReal r) γ := by
    rw [← hγ.snd_eq, Measure.snd] at hmem_ν
    exact hmem_ν.comp_of_map measurable_snd.aemeasurable
  have hmem_edist : MemLp (fun z : ℝ × ℝ ↦ edist z.1 z.2) (ENNReal.ofReal r) γ :=
    memLp_iff.mpr hγ_lt
  have hmem_sub : MemLp (fun z : ℝ × ℝ ↦ z.1 - z.2) (ENNReal.ofReal r) γ :=
    (memLp_congr_eNorm (by fun_prop) measurable_edist.aestronglyMeasurable
      (.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])).mpr hmem_edist
  have hmem_fst : MemLp (Prod.fst : ℝ × ℝ → ℝ) (ENNReal.ofReal r) γ := by
    convert hmem_sub.add hmem_snd using 1
    ext z
    simp
  have hmem_μ : MemLp id (ENNReal.ofReal r) μ := by
    rw [← hγ.fst_eq, Measure.fst]
    exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hmem_fst
  exact (TauCeti.memLp_id_ofReal_iff_integrable_abs_rpow hr μ).mp hmem_μ

private lemma integrable_abs_rpow_of_wassersteinEDist_stableMeasure_aux
    {α β q : ℝ} {s : ℝ≥0} {m : ℝ} {μ : Measure ℝ}
    (hα : α ∈ Ioc (1 : ℝ) 2) (hβ : |β| ≤ 1) (hq : q ∈ Ioo (0 : ℝ) α)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal α) μ (stableMeasure α β s m) < ⊤) :
    Integrable (fun x : ℝ ↦ |x| ^ q) μ := by
  have hα0 : α ∈ Ioc (0 : ℝ) 2 := ⟨zero_lt_one.trans hα.1, hα.2⟩
  have _ : IsProbabilityMeasure (stableMeasure α β s m) :=
    isProbabilityMeasure_stableMeasure hα0 hβ s m
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_wassersteinEDist_lt_top_aux hW
  have hWq : TauCeti.wassersteinEDist (ENNReal.ofReal q) μ (stableMeasure α β s m) < ⊤ :=
    (TauCeti.wassersteinEDist_mono_exponent (ENNReal.ofReal_le_ofReal hq.2.le) μ _).trans_lt hW
  have hνq : Integrable (fun x : ℝ ↦ |x| ^ q) (stableMeasure α β s m) :=
    (integrable_abs_rpow_stableMeasure_iff hα0 hβ hq.1).mpr (Or.inr (Or.inr hq.2))
  exact integrable_abs_rpow_of_wassersteinEDist_lt_top_aux hq.1 hWq hνq

private lemma tendsto_rpow_mul_real_Ioi_of_wassersteinEDist_stableMeasure_aux
    {α β : ℝ} {s : ℝ≥0} {m : ℝ} {μ : Measure ℝ}
    (hα : α ∈ Ico (1 : ℝ) 2) (hβ : |β| ≤ 1)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal α) μ (stableMeasure α β s m) < ⊤) :
    Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + β))) := by
  have hα0 : α ∈ Ioo (0 : ℝ) 2 := ⟨zero_lt_one.trans_le hα.1, hα.2⟩
  have _ : IsProbabilityMeasure (stableMeasure α β s m) :=
    isProbabilityMeasure_stableMeasure ⟨hα0.1, hα0.2.le⟩ hβ s m
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_wassersteinEDist_lt_top_aux hW
  let γ := μ.quantileCoupling (stableMeasure α β s m)
  have hγ : TauCeti.IsCoupling γ μ (stableMeasure α β s m) :=
    μ.isCoupling_quantileCoupling (stableMeasure α β s m)
  have hint : Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ α) γ :=
    integrable_abs_sub_rpow_quantileCoupling_aux hα.1 hW
  have hν := tendsto_rpow_mul_stableMeasure_real_Ioi (s := s) (m := m) hα0 hβ
  have hX : Tendsto (fun x : ℝ ↦ x ^ α * γ.real {z : ℝ × ℝ | x < z.2}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + β))) := by
    refine hν.congr fun x ↦ ?_
    congr 1
    rw [← hγ.snd_eq, Measure.snd, map_measureReal_apply measurable_snd measurableSet_Ioi]
    rfl
  have hsum := TauCeti.tendsto_rpow_mul_measureReal_add_gt hα0.1 hX hint
  refine hsum.congr fun x ↦ ?_
  congr 1
  rw [← hγ.fst_eq, Measure.fst, map_measureReal_apply measurable_fst measurableSet_Ioi]
  congr 1
  ext z
  simp [add_sub_cancel]

private lemma tendsto_rpow_mul_real_Iio_neg_of_wassersteinEDist_stableMeasure_aux
    {α β : ℝ} {s : ℝ≥0} {m : ℝ} {μ : Measure ℝ}
    (hα : α ∈ Ico (1 : ℝ) 2) (hβ : |β| ≤ 1)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal α) μ (stableMeasure α β s m) < ⊤) :
    Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Iio (-x))) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - β))) := by
  have hα0 : α ∈ Ioo (0 : ℝ) 2 := ⟨zero_lt_one.trans_le hα.1, hα.2⟩
  have _ : IsProbabilityMeasure (stableMeasure α β s m) :=
    isProbabilityMeasure_stableMeasure ⟨hα0.1, hα0.2.le⟩ hβ s m
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_wassersteinEDist_lt_top_aux hW
  let γ := μ.quantileCoupling (stableMeasure α β s m)
  have hγ : TauCeti.IsCoupling γ μ (stableMeasure α β s m) :=
    μ.isCoupling_quantileCoupling (stableMeasure α β s m)
  have hint : Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ α) γ :=
    integrable_abs_sub_rpow_quantileCoupling_aux hα.1 hW
  have hν := tendsto_rpow_mul_stableMeasure_real_Iio_neg (s := s) (m := m) hα0 hβ
  have hX : Tendsto (fun x : ℝ ↦ x ^ α * γ.real {z : ℝ × ℝ | z.2 < -x}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - β))) := by
    refine hν.congr fun x ↦ ?_
    congr 1
    rw [← hγ.snd_eq, Measure.snd, map_measureReal_apply measurable_snd measurableSet_Iio]
    rfl
  have hsum := TauCeti.tendsto_rpow_mul_measureReal_add_lt_neg hα0.1 hX hint
  refine hsum.congr fun x ↦ ?_
  congr 1
  rw [← hγ.fst_eq, Measure.fst, map_measureReal_apply measurable_fst measurableSet_Iio]
  congr 1
  ext z
  simp [add_sub_cancel]

/-- Main quantile-coupling Wasserstein bridge for convolutions of `α`-stable distributions
(`1 ≤ p < α ≤ 2`): establishes finiteness of `W_p`, exact realization of `W_p^p` as the
quantile-coupling transport integral, and the closed-form location-scale triangle upper bound. -/
theorem stableSum_quantileCoupling_wasserstein {α β p : ℝ}
    (hα : α ∈ Ioc (1 : ℝ) 2) (hβ : |β| ≤ 1) (hp1 : 1 ≤ p) (hpα : p < α)
    (s₁ s₂ s : ℝ≥0) (m₁ m₂ m : ℝ) :
    let sSum : ℝ≥0 := ⟨((s₁ : ℝ) ^ α + (s₂ : ℝ) ^ α) ^ (1 / α),
      Real.rpow_nonneg
        (add_nonneg (Real.rpow_nonneg s₁.coe_nonneg α) (Real.rpow_nonneg s₂.coe_nonneg α)) _⟩
    let mSum : ℝ := m₁ + m₂ + β * Real.tan (π * α / 2) * ((sSum : ℝ) - (s₁ : ℝ) - (s₂ : ℝ))
    let μ : Measure ℝ := stableMeasure α β s₁ m₁ ∗ stableMeasure α β s₂ m₂
    let ν : Measure ℝ := stableMeasure α β s m
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν < ⊤ ∧
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p =
        ∫ z : ℝ × ℝ, |z.1 - z.2| ^ p ∂(μ.quantileCoupling ν) ∧
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ≤
        |mSum - m| +
          |(sSum : ℝ) - (s : ℝ)| *
            (∫ x : ℝ, |x| ^ p ∂stableMeasure α β 1 0) ^ (1 / p) := by
  intro sSum mSum μ ν
  have hα02 : α ∈ Ioc (0 : ℝ) 2 := ⟨lt_trans zero_lt_one hα.1, hα.2⟩
  have hconv : μ = stableMeasure α β sSum mSum :=
    stableMeasure_conv_same_skew_of_rpow hα hβ m₁ m₂ (combinedScale_rpow hα02.1.ne' s₁ s₂)
  have : IsProbabilityMeasure μ := by
    rw [hconv]
    exact isProbabilityMeasure_stableMeasure hα02 hβ sSum mSum
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_stableMeasure hα02 hβ s m
  have hbound :
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν < ⊤ ∧
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ≤
          |mSum - m| +
            |(sSum : ℝ) - (s : ℝ)| *
              (∫ x : ℝ, |x| ^ p ∂stableMeasure α β 1 0) ^ (1 / p) := by
    rw [hconv]
    exact wassersteinEDist_stableMeasure_le hα hβ hp1 hpα sSum s mSum m
  refine ⟨hbound.1, ?_, hbound.2⟩
  exact wassersteinEDist_rpow_eq_integral_quantileCoupling_aux hp1 hbound.1

/-- Exact symmetric closed-form Wasserstein-`p` distance between a convolution of centered
symmetric `α`-stable distributions and a centered symmetric `α`-stable target (`1 ≤ p < α ≤ 2`),
evaluated via the fractional absolute moment Gamma-sine formula. -/
theorem stableSum_quantileCoupling_wasserstein_symm {α p : ℝ}
    (hα : α ∈ Ioc (1 : ℝ) 2) (hp1 : 1 ≤ p) (hpα : p < α) (s₁ s₂ s : ℝ≥0) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (stableMeasure α 0 s₁ 0 ∗ stableMeasure α 0 s₂ 0)
        (stableMeasure α 0 s 0)).toReal ^ p =
      |((s₁ : ℝ) ^ α + (s₂ : ℝ) ^ α) ^ (1 / α) - (s : ℝ)| ^ p *
        ((2 * Real.Gamma p * Real.sin (π * p / 2) / π) *
          Real.Gamma (1 - p / α)) := by
  have hα02 : α ∈ Ioc (0 : ℝ) 2 := ⟨lt_trans zero_lt_one hα.1, hα.2⟩
  have hβ0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  set sSum : ℝ≥0 := ⟨((s₁ : ℝ) ^ α + (s₂ : ℝ) ^ α) ^ (1 / α),
    Real.rpow_nonneg
      (add_nonneg (Real.rpow_nonneg s₁.coe_nonneg α) (Real.rpow_nonneg s₂.coe_nonneg α)) _⟩
  have hconv :
      stableMeasure α 0 s₁ 0 ∗ stableMeasure α 0 s₂ 0 =
        stableMeasure α 0 sSum 0 := by
    simpa [sSum] using
      stableMeasure_conv_same_skew_of_rpow hα hβ0 (sSum := sSum) 0 0
        (combinedScale_rpow hα02.1.ne' s₁ s₂)
  rw [hconv, (wassersteinEDist_stableMeasure_same_loc hα hβ0 hp1 hpα sSum s 0).2]
  have hmom := integral_abs_sub_rpow_stableMeasure hα02 hp0 hpα (1 : ℝ≥0) 0
  simp only [sub_zero, NNReal.coe_one, Real.one_rpow, one_mul] at hmom
  have hp2 : p < 2 := lt_of_lt_of_le hpα hα.2
  have hgamma_fac :
      (2 : ℝ) ^ p * Real.Gamma ((p + 1) / 2) / (Real.sqrt π * Real.Gamma (1 - p / 2)) =
        2 * Real.Gamma p * Real.sin (π * p / 2) / π := by
    have hpi : π ≠ 0 := Real.pi_pos.ne'
    have hsin : Real.sin (π * p / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
    have hGp2 : Real.Gamma (p / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG1p2 : Real.Gamma (1 - p / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hsqrt : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hdup : Real.Gamma (p / 2) * Real.Gamma ((p + 1) / 2) =
        Real.Gamma p * (2 : ℝ) ^ (1 - p) * Real.sqrt π := by
      have h := Real.Gamma_mul_Gamma_add_half (p / 2)
      rwa [show p / 2 + 1 / 2 = (p + 1) / 2 by ring,
        show 2 * (p / 2) = p by ring] at h
    have href : Real.Gamma (p / 2) * Real.Gamma (1 - p / 2) * Real.sin (π * p / 2) = π := by
      have h := Real.Gamma_mul_Gamma_one_sub (p / 2)
      rw [show π * (p / 2) = π * p / 2 by ring] at h
      exact (eq_div_iff hsin).mp h
    have h2pow : (2 : ℝ) ^ p * (2 : ℝ) ^ (1 - p) = 2 := by
      rw [← Real.rpow_add two_pos, show p + (1 - p) = 1 by ring, Real.rpow_one]
    rw [div_eq_div_iff (mul_ne_zero hsqrt hG1p2) hpi]
    apply mul_left_cancel₀ hGp2
    calc
      Real.Gamma (p / 2) * ((2 : ℝ) ^ p * Real.Gamma ((p + 1) / 2) * π)
          = (2 : ℝ) ^ p * (Real.Gamma (p / 2) * Real.Gamma ((p + 1) / 2)) * π := by ring
      _ = (2 : ℝ) ^ p * (Real.Gamma p * (2 : ℝ) ^ (1 - p) * Real.sqrt π) * π := by rw [hdup]
      _ = ((2 : ℝ) ^ p * (2 : ℝ) ^ (1 - p)) * Real.Gamma p * Real.sqrt π * π := by ring
      _ = 2 * Real.Gamma p * Real.sqrt π * π := by rw [h2pow]
      _ = 2 * Real.Gamma p * Real.sqrt π *
            (Real.Gamma (p / 2) * Real.Gamma (1 - p / 2) * Real.sin (π * p / 2)) := by rw [href]
      _ = Real.Gamma (p / 2) *
            (2 * Real.Gamma p * Real.sin (π * p / 2) *
              (Real.sqrt π * Real.Gamma (1 - p / 2))) := by ring
  rw [hmom]
  change |(sSum : ℝ) - (s : ℝ)| ^ p * _ = |(sSum : ℝ) - (s : ℝ)| ^ p * _
  rw [show (2 : ℝ) ^ p * Real.Gamma ((p + 1) / 2) * Real.Gamma (1 - p / α) /
        (Real.sqrt π * Real.Gamma (1 - p / 2)) =
      ((2 : ℝ) ^ p * Real.Gamma ((p + 1) / 2) / (Real.sqrt π * Real.Gamma (1 - p / 2))) *
        Real.Gamma (1 - p / α) by ring,
    hgamma_fac]

/-- Quadrant-mass bridge for the quantile coupling of a stable convolution against a stable
target, connecting `stableMeasure` convolution stability to comonotone sublevel quadrant mass. -/
theorem stableSum_quantileCoupling_Iic_prod_Iic {α β : ℝ}
    (hα : α ∈ Ioc (1 : ℝ) 2) (hβ : |β| ≤ 1) (s₁ s₂ s : ℝ≥0) (m₁ m₂ m x y : ℝ) :
    let sSum : ℝ≥0 := ⟨((s₁ : ℝ) ^ α + (s₂ : ℝ) ^ α) ^ (1 / α),
      Real.rpow_nonneg
        (add_nonneg (Real.rpow_nonneg s₁.coe_nonneg α) (Real.rpow_nonneg s₂.coe_nonneg α)) _⟩
    let mSum : ℝ := m₁ + m₂ + β * Real.tan (π * α / 2) * ((sSum : ℝ) - (s₁ : ℝ) - (s₂ : ℝ))
    ((stableMeasure α β s₁ m₁ ∗ stableMeasure α β s₂ m₂).quantileCoupling
        (stableMeasure α β s m)).real (Iic x ×ˢ Iic y) =
      min (cdf (stableMeasure α β sSum mSum) x) (cdf (stableMeasure α β s m) y) := by
  intro sSum mSum
  have hα02 : α ∈ Ioc (0 : ℝ) 2 := ⟨lt_trans zero_lt_one hα.1, hα.2⟩
  have hconv :
      stableMeasure α β s₁ m₁ ∗ stableMeasure α β s₂ m₂ =
        stableMeasure α β sSum mSum :=
    stableMeasure_conv_same_skew_of_rpow hα hβ m₁ m₂ (combinedScale_rpow hα02.1.ne' s₁ s₂)
  rw [hconv]
  have : IsProbabilityMeasure (stableMeasure α β sSum mSum) :=
    isProbabilityMeasure_stableMeasure hα02 hβ sSum mSum
  have : IsProbabilityMeasure (stableMeasure α β s m) :=
    isProbabilityMeasure_stableMeasure hα02 hβ s m
  exact quantileCoupling_real_Iic_prod_Iic_aux _ _ x y

/-- Fractional moment transfer across finite `W_α` distance to a convolution of stable
distributions. -/
theorem integrable_abs_rpow_of_wassersteinEDist_stableSum_lt_top
    {α β q : ℝ} {s₁ s₂ : ℝ≥0} {m₁ m₂ : ℝ} {μ : Measure ℝ}
    (hα : α ∈ Ioc (1 : ℝ) 2) (hβ : |β| ≤ 1) (hq : q ∈ Ioo (0 : ℝ) α)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal α) μ
      (stableMeasure α β s₁ m₁ ∗ stableMeasure α β s₂ m₂) < ⊤) :
    Integrable (fun x : ℝ ↦ |x| ^ q) μ := by
  set sSum : ℝ≥0 := ⟨((s₁ : ℝ) ^ α + (s₂ : ℝ) ^ α) ^ (1 / α),
    Real.rpow_nonneg
      (add_nonneg (Real.rpow_nonneg s₁.coe_nonneg α) (Real.rpow_nonneg s₂.coe_nonneg α)) _⟩
  rw [stableMeasure_conv_same_skew_of_rpow hα hβ (sSum := sSum) m₁ m₂
    (combinedScale_rpow (lt_trans zero_lt_one hα.1).ne' s₁ s₂)] at hW
  exact integrable_abs_rpow_of_wassersteinEDist_stableMeasure_aux hα hβ hq hW

/-- Tail-transfer bridge matching finite `W_α` couplings with `stableLevyMeasure`:
any measure `μ` at finite `W_α` distance from `stableMeasure α β s m` (`1 < α < 2`) inherits exact
one-sided and two-sided Pareto tail asymptotics coinciding with the scaled unit-cutoff tails of
`stableLevyMeasure α β`. -/
theorem tendsto_rpow_mul_tail_eq_levy_of_wassersteinEDist_stableMeasure_lt_top
    {α β : ℝ} {s : ℝ≥0} {m : ℝ} {μ : Measure ℝ}
    (hα : α ∈ Ioo (1 : ℝ) 2) (hβ : |β| ≤ 1)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal α) μ
      (stableMeasure α β s m) < ⊤) :
    Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop
        (𝓝 ((s : ℝ) ^ α * (stableLevyMeasure α β (Ioi (1 : ℝ))).toReal)) ∧
      Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Iio (-x))) atTop
        (𝓝 ((s : ℝ) ^ α * (stableLevyMeasure α β (Iio (-1 : ℝ))).toReal)) ∧
      Tendsto (fun x : ℝ ↦ x ^ α * μ.real {y : ℝ | x < |y|}) atTop
        (𝓝 ((s : ℝ) ^ α * (stableLevyMeasure α β {y : ℝ | (1 : ℝ) < |y|}).toReal)) := by
  have hα02 : α ∈ Ioo (0 : ℝ) 2 := ⟨lt_trans zero_lt_one hα.1, hα.2⟩
  have hα12 : α ∈ Ico (1 : ℝ) 2 := ⟨hα.1.le, hα.2⟩
  have hIoi :=
    tendsto_rpow_mul_real_Ioi_of_wassersteinEDist_stableMeasure_aux hα12 hβ hW
  have hIio :=
    tendsto_rpow_mul_real_Iio_neg_of_wassersteinEDist_stableMeasure_aux hα12 hβ hW
  have hL_Ioi :
      stableTailConstant α * (s : ℝ) ^ α * (1 + β) =
        (s : ℝ) ^ α * (stableLevyMeasure α β (Ioi (1 : ℝ))).toReal := by
    rw [stableLevyMeasure_Ioi_toReal hα02 hβ zero_lt_one, Real.one_rpow, mul_one]
    ring
  have hL_Iio :
      stableTailConstant α * (s : ℝ) ^ α * (1 - β) =
        (s : ℝ) ^ α * (stableLevyMeasure α β (Iio (-1 : ℝ))).toReal := by
    rw [stableLevyMeasure_Iio_toReal hα02 hβ zero_lt_one, Real.one_rpow, mul_one]
    ring
  have hL_two :
      stableTailConstant α * (s : ℝ) ^ α * (1 + β) +
          stableTailConstant α * (s : ℝ) ^ α * (1 - β) =
        (s : ℝ) ^ α * (stableLevyMeasure α β {y : ℝ | (1 : ℝ) < |y|}).toReal := by
    rw [stableLevyMeasure_tail_toReal hα02 hβ zero_lt_one, Real.one_rpow, mul_one]
    ring
  have : IsProbabilityMeasure (stableMeasure α β s m) :=
    isProbabilityMeasure_stableMeasure ⟨hα02.1, hα.2.le⟩ hβ s m
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_of_wassersteinEDist_lt_top_aux hW
  have htwo_eq :
      (fun x : ℝ ↦ x ^ α * μ.real {y : ℝ | x < |y|}) =ᶠ[atTop]
        fun x : ℝ ↦ x ^ α * μ.real (Ioi x) + x ^ α * μ.real (Iio (-x)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hset : {y : ℝ | x < |y|} = Ioi x ∪ Iio (-x) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio,
        lt_abs, lt_neg]
    have hdisj : Disjoint (Ioi x) (Iio (-x)) := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      linarith [show x < y from hy1, show y < -x from hy2]
    rw [hset, measureReal_union hdisj measurableSet_Iio, mul_add]
  refine ⟨hL_Ioi ▸ hIoi, hL_Iio ▸ hIio, ?_⟩
  rw [tendsto_congr' htwo_eq, ← hL_two]
  exact hIoi.add hIio

/-! ## Section 5: Concrete Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness at `α = 3/2`, `p = 1`, `β = 0`:
the Wasserstein-`1` distance between the self-convolution of the standard symmetric
`3/2`-stable law and itself is strictly positive, finite, and given in closed form by
`((2 : ℝ) ^ (2 / 3 : ℝ) - 1) * ((2 / π) * Real.Gamma (1 / 3))`. -/
theorem stableSum_wasserstein_witness_three_halves :
    TauCeti.wassersteinEDist (ENNReal.ofReal (1 : ℝ))
        (stableMeasure (3 / 2 : ℝ) 0 1 0 ∗ stableMeasure (3 / 2 : ℝ) 0 1 0)
        (stableMeasure (3 / 2 : ℝ) 0 1 0) < ⊤ ∧
      0 < (TauCeti.wassersteinEDist (ENNReal.ofReal (1 : ℝ))
          (stableMeasure (3 / 2 : ℝ) 0 1 0 ∗ stableMeasure (3 / 2 : ℝ) 0 1 0)
          (stableMeasure (3 / 2 : ℝ) 0 1 0)).toReal ∧
      (TauCeti.wassersteinEDist (ENNReal.ofReal (1 : ℝ))
          (stableMeasure (3 / 2 : ℝ) 0 1 0 ∗ stableMeasure (3 / 2 : ℝ) 0 1 0)
          (stableMeasure (3 / 2 : ℝ) 0 1 0)).toReal =
        ((2 : ℝ) ^ (2 / 3 : ℝ) - 1) * ((2 / π) * Real.Gamma (1 / 3 : ℝ)) := by
  have hα : (3 / 2 : ℝ) ∈ Ioc (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hβ : |(0 : ℝ)| ≤ 1 := by norm_num
  have hpα : (1 : ℝ) < 3 / 2 := by norm_num
  have hmain :=
    stableSum_quantileCoupling_wasserstein hα hβ le_rfl hpα 1 1 1 0 0 0
  have hsymm :=
    stableSum_quantileCoupling_wasserstein_symm hα le_rfl hpα 1 1 1
  simp only [Real.rpow_one, NNReal.coe_one, Real.one_rpow,
    Real.Gamma_one, mul_one, Real.sin_pi_div_two] at hsymm
  have h1 : (1 : ℝ) + 1 = 2 := by norm_num
  have h2 : (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 := by norm_num
  have h3 : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  rw [h1, h2, h3, abs_of_pos (sub_pos.mpr h2pow_gt)] at hsymm
  have hpos :
      0 < ((2 : ℝ) ^ (2 / 3 : ℝ) - 1) * ((2 / π) * Real.Gamma (1 / 3 : ℝ)) :=
    mul_pos (sub_pos.mpr h2pow_gt)
      (mul_pos (div_pos zero_lt_two Real.pi_pos) (Real.Gamma_pos_of_pos (by norm_num)))
  exact ⟨hmain.1, hsymm ▸ hpos, hsymm⟩

/-- Concrete Gaussian boundary non-vacuity witness at `α = 2`, `p = 2`, `β = 0`:
for the standard `α = 2` stable law `stableMeasure 2 0 1 0 = gaussianReal 0 2`,
the Wasserstein-`2` distance between its self-convolution and itself is finite, strictly
positive, and satisfies `W_2^2 = (√2 - 1)^2 * 2`. -/
theorem stableSum_wasserstein_witness_gaussian :
    TauCeti.wassersteinEDist (ENNReal.ofReal (2 : ℝ))
        (stableMeasure 2 0 1 0 ∗ stableMeasure 2 0 1 0)
        (stableMeasure 2 0 1 0) < ⊤ ∧
      0 < (TauCeti.wassersteinEDist (ENNReal.ofReal (2 : ℝ))
          (stableMeasure 2 0 1 0 ∗ stableMeasure 2 0 1 0)
          (stableMeasure 2 0 1 0)).toReal ∧
      (TauCeti.wassersteinEDist (ENNReal.ofReal (2 : ℝ))
          (stableMeasure 2 0 1 0 ∗ stableMeasure 2 0 1 0)
          (stableMeasure 2 0 1 0)).toReal ^ (2 : ℝ) =
        (Real.sqrt 2 - 1) ^ (2 : ℝ) * 2 := by
  have hα : (2 : ℝ) ∈ Ioc (1 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have hβ : |(0 : ℝ)| ≤ 1 := by norm_num
  set s₂ : ℝ≥0 :=
    ⟨((1 : ℝ) ^ (2 : ℝ) + (1 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)),
      Real.rpow_nonneg (by norm_num) _⟩
  have hs₂_val : (s₂ : ℝ) = Real.sqrt 2 := by
    change ((1 : ℝ) ^ (2 : ℝ) + (1 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt 2
    rw [Real.one_rpow, show (1 : ℝ) + 1 = 2 by norm_num, Real.sqrt_eq_rpow]
  have hs₂_rpow : (s₂ : ℝ) ^ (2 : ℝ) = ((1 : ℝ≥0) : ℝ) ^ (2 : ℝ) + ((1 : ℝ≥0) : ℝ) ^ (2 : ℝ) := by
    rw [hs₂_val, Real.rpow_two, Real.sq_sqrt (by norm_num)]
    norm_num
  have hconv :
      stableMeasure 2 0 1 0 ∗ stableMeasure 2 0 1 0 = stableMeasure 2 0 s₂ 0 := by
    simpa [s₂] using
      stableMeasure_conv_same_skew_of_rpow hα hβ (sSum := s₂) 0 0 hs₂_rpow
  have hloc :=
    wassersteinEDist_stableMeasure_two_same_loc hβ (by norm_num : (1 : ℝ) ≤ 2) s₂ 1 0
  have hmom : ∫ x : ℝ, |x| ^ (2 : ℝ) ∂stableMeasure 2 0 1 0 = 2 := by
    rw [stableMeasure_two hβ 1 0]
    have hfun : (fun x : ℝ ↦ |x| ^ (2 : ℝ)) = fun x : ℝ ↦ x ^ 2 := by
      ext x
      rw [Real.rpow_two, sq_abs]
    rw [hfun, integral_sq_gaussianReal]
    norm_num
  have hsq :
      (TauCeti.wassersteinEDist (ENNReal.ofReal (2 : ℝ))
          (stableMeasure 2 0 1 0 ∗ stableMeasure 2 0 1 0)
          (stableMeasure 2 0 1 0)).toReal ^ (2 : ℝ) =
        (Real.sqrt 2 - 1) ^ (2 : ℝ) * 2 := by
    rw [hconv, hloc.2, hs₂_val, hmom, NNReal.coe_one]
    have hgt : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    rw [abs_of_pos (sub_pos.mpr hgt)]
  have hpos :
      0 < (TauCeti.wassersteinEDist (ENNReal.ofReal (2 : ℝ))
          (stableMeasure 2 0 1 0 ∗ stableMeasure 2 0 1 0)
          (stableMeasure 2 0 1 0)).toReal := by
    by_contra hle
    have h0 :
        (TauCeti.wassersteinEDist (ENNReal.ofReal (2 : ℝ))
            (stableMeasure 2 0 1 0 ∗ stableMeasure 2 0 1 0)
            (stableMeasure 2 0 1 0)).toReal = 0 :=
      le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
    rw [h0, Real.zero_rpow two_ne_zero] at hsq
    have hgt : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    have hpos_rhs : 0 < (Real.sqrt 2 - 1) ^ (2 : ℝ) * 2 :=
      mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hgt) _) zero_lt_two
    linarith
  exact ⟨hconv ▸ hloc.1, hpos, hsq⟩

end PaperLib.Probability.StableWasserstein

end
