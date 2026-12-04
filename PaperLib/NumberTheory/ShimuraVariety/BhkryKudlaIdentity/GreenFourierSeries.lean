/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge.DivisorCycleModularity
public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.ArchimedeanGreenDecay

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-Analytic Kudla Green Fourier Series, Horizontal Mode Extraction, and Non-Holomorphicity

This module develops the real-analytic archimedean Kudla Green Fourier series
`kudlaGreenFourierSeries a τ = ∑' m : ℕ, a (m + 1) * E₁(4π (m + 1) Im(τ)) * e^{2π i (m + 1) Re(τ)}`
on the upper half-plane `ℍ` and establishes its exact analytic compatibility with the
horizontal Fourier formalism of `DivisorCycleModularity` and the exponential-integral bounds of
`ArchimedeanGreenDecay`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Convergence, continuity, and `1`-periodicity**: For any polynomially bounded coefficient
   sequence `‖a m‖ ≤ C * m ^ r` (`m ≥ 1`), the series converges absolutely at every `τ : ℍ`,
   converges uniformly on every upper half-plane strip `{τ : ℍ | y₀ ≤ τ.im}` (`y₀ > 0`) and locally
   uniformly on `ℍ`, defines a continuous function on `ℍ`, and is strictly `1`-periodic under
   horizontal translation `(n : ℝ) +ᵥ τ` (`n : ℤ`).
2. **Uniform exponential decay at `i∞`**: Norm comparison against `archimedeanGreenTail` yields
   the explicit bound `‖kudlaGreenFourierSeries a τ‖ ≤ (C / (2π)) * exp (-(4π Im(τ))) / Im(τ)` for
   `Im(τ) ≥ (r + 1) * log 2 / (4π)`, giving `O(exp (-(4π Im(τ))) / Im(τ))` decay and
   `IsZeroAtImInfty`.
3. **Exact horizontal Fourier extraction and exponential mode decay**: Term-by-term integration on
   `[0, 1]` against `qParam 1 (u + y i)⁻ᵐ` yields exact orthogonality:
   `horizFourierCoeff 1 (kudlaGreenFourierSeries a) 0 y = 0` and, for every `m ≥ 1` and `y > 0`,
   `horizFourierCoeff 1 (kudlaGreenFourierSeries a) m y = a m * (exp (2π m y) * E₁(4π m y))`.
   The exponential-integral sandwich gives sharp two-sided bounds and `O(exp (-(2π m y)) / y)`
   decay to `0` as `y → ∞` without cutting off at large `y`.
4. **Strict non-holomorphicity and asymptotic separation of holomorphic `q`-coefficients**: Whenever
   `∃ m ≥ 1, a m ≠ 0`, `kudlaGreenFourierSeries a` and `f + kudlaGreenFourierSeries a` (for any
   holomorphic `f`) are strictly non-holomorphic (`¬ MDiff`). For any `1`-periodic holomorphic `f`
   bounded at `i∞`, `horizFourierCoeff 1 (f + kudlaGreenFourierSeries a) m y` extracts
   `(UpperHalfPlane.qExpansion 1 f).coeff m` with explicit `O(exp (-(2π m y)) / y)` remainder.

## Main definitions

* `kudlaGreenFourierSeries`: the real-analytic archimedean Kudla Green Fourier series on `ℍ`.

## Main results

* `summable_norm_kudlaGreenFourierSeries`, `summable_kudlaGreenFourierSeries`,
  `tendstoUniformlyOn_kudlaGreenFourierSeries`, `tendstoLocallyUniformly_kudlaGreenFourierSeries`,
  `continuous_kudlaGreenFourierSeries`: absolute, strip-uniform, and locally uniform convergence
  and continuity on `ℍ`.
* `kudlaGreenFourierSeries_vadd_int`, `kudlaGreenFourierSeries_periodic`: exact `1`-periodicity.
* `norm_kudlaGreenFourierSeries_le_archimedeanGreenTail`,
  `norm_kudlaGreenFourierSeries_le_of_ge`, `isBigO_kudlaGreenFourierSeries_atImInfty`,
  `isZeroAtImInfty_kudlaGreenFourierSeries`, `isBoundedAtImInfty_kudlaGreenFourierSeries`:
  explicit `O(exp (-(4π y)) / y)` decay and vanishing at `i∞`.
* `horizFourierCoeff_kudlaGreenFourierSeries_zero`, `horizFourierCoeff_kudlaGreenFourierSeries`,
  `norm_horizFourierCoeff_kudlaGreenFourierSeries_le`,
  `le_norm_horizFourierCoeff_kudlaGreenFourierSeries`,
  `isBigO_horizFourierCoeff_kudlaGreenFourierSeries`,
  `tendsto_horizFourierCoeff_kudlaGreenFourierSeries_zero`: exact horizontal Fourier extraction and
  exponential decay of positive modes.
* `not_mdiff_kudlaGreenFourierSeries`, `not_mdiff_add_kudlaGreenFourierSeries`: strict
  non-holomorphicity whenever any positive-index archimedean coefficient is nonzero.
* `horizFourierCoeff_add_kudlaGreenFourierSeries`,
  `norm_horizFourierCoeff_add_kudlaGreenFourierSeries_sub_le`,
  `isBigO_horizFourierCoeff_add_kudlaGreenFourierSeries_sub`,
  `tendsto_horizFourierCoeff_add_kudlaGreenFourierSeries`,
  `tendsto_atImInfty_add_kudlaGreenFourierSeries`: asymptotic separation of holomorphic
  `q`-expansion coefficients from the archimedean Green tail.

## References

* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
* J. H. Bruinier and J. Funke, *On two geometric theta lifts*, Duke Math. J. **125** (2004),
  no. 1, 45–90.

## Tags

Kudla Green function, exponential integral, non-holomorphic modular form, Fourier expansion,
upper half-plane, Shimura variety
-/

public noncomputable section

open Asymptotics Filter MeasureTheory UpperHalfPlane
open PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open scoped Manifold Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity

/-! ### 1. Real-Analytic Kudla Green Fourier Series: Convergence, Continuity, and Periodicity -/

section ConvergenceAndPeriodicity

/-- Real-analytic archimedean Kudla Green Fourier series on the upper half-plane `ℍ`:
`∑_{m=1}^{∞} a(m) E₁(4π m Im(τ)) exp(2π i m Re(τ))`. -/
@[expose]
def kudlaGreenFourierSeries (a : ℕ → ℂ) (τ : ℍ) : ℂ :=
  ∑' m : ℕ,
    a (m + 1) * (expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ.re : ℂ))

private lemma archimedeanGreenTail_eq (b : ℕ → ℝ) (y : ℝ) :
    archimedeanGreenTail b y =
      ∑' m : ℕ, b (m + 1) * expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y) :=
  rfl

private lemma horizFourierCoeff_one_eq (f : ℍ → ℂ) (m : ℕ) (y : ℝ) :
    horizFourierCoeff 1 f m y =
      if hy : 0 < y then
        1 / ((1 : ℝ) : ℂ) * ∫ u in (0 : ℝ)..1,
          1 / Function.Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ)) ^ m *
            f ⟨(u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ), by simpa using hy⟩
      else 0 :=
  rfl

private lemma horizFourierCoeff_one_pos (f : ℍ → ℂ) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    horizFourierCoeff 1 f m y =
      1 / ((1 : ℝ) : ℂ) * ∫ u in (0 : ℝ)..1,
        1 / Function.Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ)) ^ m *
          f ⟨(u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ), by simpa using hy⟩ := by
  simp only [horizFourierCoeff_one_eq, hy, ↓reduceDIte]

private lemma horizFourierCoeff_one_nonpos (f : ℍ → ℂ) (m : ℕ) {y : ℝ} (hy : ¬ 0 < y) :
    horizFourierCoeff 1 f m y = 0 := by
  simp only [horizFourierCoeff_one_eq, hy, ↓reduceDIte]

private lemma norm_cexp_two_pi_I_mul_nat_real (n : ℕ) (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)).re = 0 := by
    simp
  rw [hre, Real.exp_zero]

private lemma norm_kudlaGreenFourierTerm (a : ℕ → ℂ) (m : ℕ) (τ : ℍ) :
    ‖a (m + 1) * (expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ.re : ℂ))‖ =
      ‖a (m + 1)‖ * expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im) := by
  have ht : 0 < 4 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by positivity)) τ.im_pos
  rw [norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (expIntegralOne_pos ht).le,
    norm_cexp_two_pi_I_mul_nat_real, mul_one]

private lemma abs_norm_poly_bound {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) :
    ∀ m : ℕ, 1 ≤ m → |(fun n ↦ ‖a n‖) m| ≤ C * (m : ℝ) ^ r := by
  intro m hm
  rw [abs_of_nonneg (norm_nonneg _)]
  exact ha m hm

/-- Vanishing of `kudlaGreenFourierSeries` for the zero sequence. -/
@[simp]
theorem kudlaGreenFourierSeries_zero (τ : ℍ) : kudlaGreenFourierSeries 0 τ = 0 := by
  simp [kudlaGreenFourierSeries]

/-- Complex scaling linearity of `kudlaGreenFourierSeries`. -/
theorem kudlaGreenFourierSeries_smul (c : ℂ) (a : ℕ → ℂ) (τ : ℍ) :
    kudlaGreenFourierSeries (fun m ↦ c * a m) τ = c * kudlaGreenFourierSeries a τ := by
  simp only [kudlaGreenFourierSeries, mul_assoc, tsum_mul_left]

/-- Absolute summability of `kudlaGreenFourierSeries a τ` at every `τ : ℍ` for any polynomially
bounded sequence `a : ℕ → ℂ`. -/
theorem summable_norm_kudlaGreenFourierSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) (τ : ℍ) :
    Summable (fun m : ℕ ↦
      ‖a (m + 1) * (expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ.re : ℂ))‖) := by
  simp_rw [norm_kudlaGreenFourierTerm]
  exact summable_archimedeanGreenTail (abs_norm_poly_bound ha) τ.im_pos

/-- Summability of `kudlaGreenFourierSeries a τ` at every `τ : ℍ` for any polynomially bounded
sequence `a : ℕ → ℂ`. -/
theorem summable_kudlaGreenFourierSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) (τ : ℍ) :
    Summable (fun m : ℕ ↦
      a (m + 1) * (expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ.re : ℂ))) :=
  (summable_norm_kudlaGreenFourierSeries ha τ).of_norm

/-- Uniform convergence of `kudlaGreenFourierSeries a` on every upper half-plane strip
`{τ : ℍ | y₀ ≤ τ.im}` (`y₀ > 0`). -/
theorem tendstoUniformlyOn_kudlaGreenFourierSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    TendstoUniformlyOn
      (fun s : Finset ℕ ↦ fun τ : ℍ ↦
        ∑ m ∈ s,
          a (m + 1) * (expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ.re : ℂ)))
      (kudlaGreenFourierSeries a) atTop {τ : ℍ | y₀ ≤ τ.im} := by
  have hu :
      Summable (fun m : ℕ ↦ ‖a (m + 1)‖ * expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y₀)) :=
    summable_archimedeanGreenTail (abs_norm_poly_bound ha) hy₀
  refine tendstoUniformlyOn_tsum (hu := hu) fun m τ hτ ↦ ?_
  rw [norm_kudlaGreenFourierTerm]
  have hm_pos : (0 : ℝ) < 4 * Real.pi * ((m + 1 : ℕ) : ℝ) := by positivity
  have hle : 4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y₀ ≤ 4 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im :=
    mul_le_mul_of_nonneg_left hτ hm_pos.le
  have he1 :
      expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im) ≤
        expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y₀) :=
    expIntegralOne_strictAntiOn.antitoneOn (mul_pos hm_pos hy₀) (mul_pos hm_pos τ.im_pos) hle
  exact mul_le_mul_of_nonneg_left he1 (norm_nonneg _)

/-- Locally uniform convergence of `kudlaGreenFourierSeries a` on `ℍ`. -/
theorem tendstoLocallyUniformly_kudlaGreenFourierSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) :
    TendstoLocallyUniformly
      (fun s : Finset ℕ ↦ fun τ : ℍ ↦
        ∑ m ∈ s,
          a (m + 1) * (expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ.re : ℂ)))
      (kudlaGreenFourierSeries a) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨_, B, hB, hKsub⟩ := UpperHalfPlane.subset_verticalStrip_of_isCompact hK
  refine (tendstoUniformlyOn_kudlaGreenFourierSeries ha hB).mono ?_
  intro τ hτ
  exact (hKsub hτ).2

/-- Continuity of `kudlaGreenFourierSeries a` on `ℍ` for any polynomially bounded `a : ℕ → ℂ`. -/
theorem continuous_kudlaGreenFourierSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) :
    Continuous (kudlaGreenFourierSeries a) := by
  have hcont_e1 : ContinuousOn expIntegralOne (Set.Ioi 0) :=
    fun t ht ↦ (hasDerivAt_expIntegralOne ht).continuousAt.continuousWithinAt
  have hcont_term : ∀ m : ℕ, Continuous (fun τ : ℍ ↦
      a (m + 1) * (expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ.re : ℂ))) := fun m ↦ by
    have him : Continuous (fun τ : ℍ ↦ τ.im) :=
      Complex.continuous_im.comp UpperHalfPlane.continuous_coe
    have hre : Continuous (fun τ : ℍ ↦ τ.re) :=
      Complex.continuous_re.comp UpperHalfPlane.continuous_coe
    have harg : Continuous (fun τ : ℍ ↦ 4 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im) :=
      continuous_const.mul him
    have he1 : Continuous (fun τ : ℍ ↦ expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im)) :=
      hcont_e1.comp_continuous harg fun τ ↦
        mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by positivity)) τ.im_pos
    have hexp : Continuous (fun τ : ℍ ↦
        Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ.re : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hre))
    exact (continuous_const.mul (Complex.continuous_ofReal.comp he1)).mul hexp
  have hcont_sum : ∀ s : Finset ℕ, Continuous (fun τ : ℍ ↦
      ∑ m ∈ s,
        a (m + 1) * (expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ.re : ℂ))) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert m t hm ih =>
      simp_rw [Finset.sum_insert hm]
      exact (hcont_term m).add ih
  exact (tendstoLocallyUniformly_kudlaGreenFourierSeries ha).continuous
    (Eventually.of_forall hcont_sum).frequently

/-- Exact `1`-periodicity of `kudlaGreenFourierSeries a` under integer horizontal shifts
`(n : ℝ) +ᵥ τ` (`n : ℤ`). -/
theorem kudlaGreenFourierSeries_vadd_int (a : ℕ → ℂ) (n : ℤ) (τ : ℍ) :
    kudlaGreenFourierSeries a ((n : ℝ) +ᵥ τ) = kudlaGreenFourierSeries a τ := by
  unfold kudlaGreenFourierSeries
  refine tsum_congr fun m ↦ ?_
  have him : ((n : ℝ) +ᵥ τ).im = τ.im := by simp
  have hre : ((n : ℝ) +ᵥ τ).re = (n : ℝ) + τ.re := by simp
  rw [him, hre, Complex.ofReal_add, Complex.ofReal_intCast]
  congr 1
  have hsplit :
      2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * ((n : ℂ) + (τ.re : ℂ)) =
        (((m + 1 : ℤ) * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ.re : ℂ) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- `Function.Periodic` formulation of `1`-periodicity on `ℂ` via `UpperHalfPlane.ofComplex`. -/
theorem kudlaGreenFourierSeries_periodic (a : ℕ → ℂ) :
    Function.Periodic (kudlaGreenFourierSeries a ∘ UpperHalfPlane.ofComplex) 1 := fun z ↦ by
  change kudlaGreenFourierSeries a (ofComplex (z + 1)) = kudlaGreenFourierSeries a (ofComplex z)
  by_cases hz : 0 < z.im
  · have hz1 : 0 < (z + 1).im := by simpa using hz
    have hshift :
        ofComplex (z + 1) = ((1 : ℤ) : ℝ) +ᵥ ofComplex z := by
      apply UpperHalfPlane.ext
      rw [ofComplex_apply_of_im_pos hz1, UpperHalfPlane.coe_vadd, ofComplex_apply_of_im_pos hz]
      push_cast
      ring
    rw [hshift]
    exact kudlaGreenFourierSeries_vadd_int a 1 (ofComplex z)
  · rw [ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      ofComplex_apply_of_im_nonpos (show (z + 1).im ≤ 0 by simpa using not_lt.mp hz)]

end ConvergenceAndPeriodicity

/-! ### 2. Uniform Exponential Decay at `i∞` and `IsZeroAtImInfty` -/

section DecayAtImInfty

/-- Pointwise norm comparison against the real archimedean Green tail `archimedeanGreenTail`. -/
theorem norm_kudlaGreenFourierSeries_le_archimedeanGreenTail {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) (τ : ℍ) :
    ‖kudlaGreenFourierSeries a τ‖ ≤ archimedeanGreenTail (fun m ↦ ‖a m‖) τ.im := by
  rw [kudlaGreenFourierSeries, archimedeanGreenTail_eq]
  refine (norm_tsum_le_tsum_norm (summable_norm_kudlaGreenFourierSeries ha τ)).trans_eq ?_
  exact tsum_congr fun m ↦ norm_kudlaGreenFourierTerm a m τ

/-- Explicit uniform exponential decay bound on `ℍ` once `Im(τ) ≥ (r + 1) * log 2 / (4 * π)`. -/
theorem norm_kudlaGreenFourierSeries_le_of_ge {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) {τ : ℍ}
    (hτ : ((r + 1 : ℕ) : ℝ) * Real.log 2 / (4 * Real.pi) ≤ τ.im) :
    ‖kudlaGreenFourierSeries a τ‖ ≤
      (C / (2 * Real.pi)) * (Real.exp (-(4 * Real.pi * τ.im)) / τ.im) := by
  calc
    ‖kudlaGreenFourierSeries a τ‖
        ≤ archimedeanGreenTail (fun m ↦ ‖a m‖) τ.im :=
          norm_kudlaGreenFourierSeries_le_archimedeanGreenTail ha τ
    _ ≤ |archimedeanGreenTail (fun m ↦ ‖a m‖) τ.im| := le_abs_self _
    _ ≤ (C / (2 * Real.pi)) * (Real.exp (-(4 * Real.pi * τ.im)) / τ.im) :=
          abs_archimedeanGreenTail_le_of_ge (abs_norm_poly_bound ha) hτ

/-- Uniform `O(exp (-(4π Im(τ))) / Im(τ))` decay of `kudlaGreenFourierSeries a` at `i∞`. -/
theorem isBigO_kudlaGreenFourierSeries_atImInfty {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) :
    kudlaGreenFourierSeries a =O[atImInfty]
      (fun τ : ℍ ↦ Real.exp (-(4 * Real.pi * τ.im)) / τ.im) := by
  refine IsBigO.of_bound (C / (2 * Real.pi)) ?_
  have hev : ∀ᶠ τ : ℍ in atImInfty,
      ((r + 1 : ℕ) : ℝ) * Real.log 2 / (4 * Real.pi) ≤ τ.im :=
    (Filter.tendsto_comap (f := UpperHalfPlane.im)).eventually
      (eventually_ge_atTop (((r + 1 : ℕ) : ℝ) * Real.log 2 / (4 * Real.pi)))
  filter_upwards [hev] with τ hτ
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) τ.im_pos)]
  exact norm_kudlaGreenFourierSeries_le_of_ge ha hτ

/-- Exponential vanishing `IsZeroAtImInfty` for `kudlaGreenFourierSeries a`. -/
theorem isZeroAtImInfty_kudlaGreenFourierSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) :
    IsZeroAtImInfty (kudlaGreenFourierSeries a) := by
  have hbase : Tendsto (fun y : ℝ ↦ Real.exp (-(4 * Real.pi * y)) / y) atTop (𝓝 0) := by
    have hnum : Tendsto (fun y : ℝ ↦ Real.exp (-(4 * Real.pi * y))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hpos : (0 : ℝ) < 4 * Real.pi := by positivity
      simpa [neg_mul] using tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)
    simpa [div_zero] using hnum.div_atTop tendsto_id
  exact (isBigO_kudlaGreenFourierSeries_atImInfty ha).trans_tendsto
    (hbase.comp (Filter.tendsto_comap (f := UpperHalfPlane.im)))

/-- Boundedness at `i∞` for `kudlaGreenFourierSeries a`. -/
theorem isBoundedAtImInfty_kudlaGreenFourierSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) :
    IsBoundedAtImInfty (kudlaGreenFourierSeries a) :=
  (isZeroAtImInfty_kudlaGreenFourierSeries ha).isBoundedAtImInfty

end DecayAtImInfty

/-! ### 3. Exact Horizontal Fourier Extraction and Exponential Decay of Modes -/

section HorizontalFourierModes

private lemma one_div_qParam_one_pow (m : ℕ) (u y : ℝ) :
    1 / Function.Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ)) ^ m =
      (Real.exp (2 * Real.pi * (m : ℝ) * y) : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) := by
  rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
    one_div, ← Complex.exp_neg, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [UpperHalfPlane.coe_I]
  push_cast
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    -((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) + (y : ℂ) * Complex.I)))
        = -((2 * (Real.pi : ℂ) * (m : ℂ) * (y : ℂ)) * (Complex.I * Complex.I)) -
            2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (u : ℂ) := by ring
    _ = 2 * (Real.pi : ℂ) * (m : ℂ) * (y : ℂ) +
          -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (u : ℂ)) := by rw [hI2]; ring

private lemma integral_cexp_two_pi_I_int (k : ℤ) :
    ∫ u in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (u : ℂ))) u := fun u _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
      have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (u : ℂ)) * c) u := hlin.cexp
      simpa [mul_div_cancel_right₀ _ hc] using hexp.div_const c
    have hint : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (c * (u : ℂ))) volume 0 1 :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hc1 : Complex.exp c = 1 := by
      have heq : c = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [c]
        ring
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    simp [hc1]

private lemma horizFourierCoeff_kudlaGreenFourierSeries_general {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    horizFourierCoeff 1 (kudlaGreenFourierSeries a) m y =
      ∑' n : ℕ,
        a (n + 1) *
          ((Real.exp (2 * Real.pi * (m : ℝ) * y) *
            expIntegralOne (4 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) : ℝ) : ℂ) *
          (if ((n + 1 : ℤ) - (m : ℤ)) = 0 then (1 : ℂ) else 0) := by
  rw [horizFourierCoeff_one_pos _ _ hy, Complex.ofReal_one, div_one, one_mul]
  let g : ℕ → ℝ → ℂ := fun n u ↦
    1 / Function.Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ)) ^ m *
      (a (n + 1) * (expIntegralOne (4 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (u : ℂ)))
  have hpoint : ∀ u : ℝ,
      1 / Function.Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ)) ^ m *
          kudlaGreenFourierSeries a
            ⟨(u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ), by simpa using hy⟩ =
        ∑' n : ℕ, g n u := fun u ↦ by
    have hre : (⟨(u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ), by simpa using hy⟩ : ℍ).re = u := by
      simp
    have him : (⟨(u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ), by simpa using hy⟩ : ℍ).im = y := by
      simp
    unfold kudlaGreenFourierSeries
    simp_rw [hre, him, ← tsum_mul_left]
    rfl
  simp_rw [hpoint, intervalIntegral.integral_of_le zero_le_one]
  have hg_rewrite : ∀ n : ℕ, ∀ u : ℝ,
      g n u =
        a (n + 1) *
          ((Real.exp (2 * Real.pi * (m : ℝ) * y) *
            expIntegralOne (4 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((((n + 1 : ℤ) - (m : ℤ) : ℤ)) : ℂ) * (u : ℂ)) :=
    fun n u ↦ by
      dsimp only [g]
      rw [one_div_qParam_one_pow, Complex.ofReal_mul]
      have hexp :
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (u : ℂ)) =
            Complex.exp
              (2 * Real.pi * Complex.I * ((((n + 1 : ℤ) - (m : ℤ) : ℤ)) : ℂ) * (u : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        (Real.exp (2 * Real.pi * (m : ℝ) * y) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) *
            (a (n + 1) * (expIntegralOne (4 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (u : ℂ)))
            = a (n + 1) *
                ((Real.exp (2 * Real.pi * (m : ℝ) * y) : ℂ) *
                  (expIntegralOne (4 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) : ℂ)) *
                (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) *
                  Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (u : ℂ))) := by ring
        _ = _ := by rw [hexp]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun n ↦ by
      have hcont : Continuous (g n) := by
        rw [show g n = fun u : ℝ ↦
            a (n + 1) *
              ((Real.exp (2 * Real.pi * (m : ℝ) * y) *
                expIntegralOne (4 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) : ℝ) : ℂ) *
              Complex.exp
                (2 * Real.pi * Complex.I * ((((n + 1 : ℤ) - (m : ℤ) : ℤ)) : ℂ) * (u : ℂ)) from
          funext (hg_rewrite n)]
        exact continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      exact hcont.aestronglyMeasurable
  let M : ℕ → ℝ := fun n ↦
    Real.exp (2 * Real.pi * (m : ℝ) * y) *
      (‖a (n + 1)‖ * expIntegralOne (4 * Real.pi * ((n + 1 : ℕ) : ℝ) * y))
  have hM_nn : ∀ n, 0 ≤ M n := fun n ↦ by
    dsimp only [M]
    have ht : 0 < 4 * Real.pi * ((n + 1 : ℕ) : ℝ) * y :=
      mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by positivity)) hy
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (expIntegralOne_pos ht).le)
  have hM_sum : Summable M :=
    (summable_archimedeanGreenTail (abs_norm_poly_bound ha) hy).mul_left _
  have hgnorm : ∀ n u, ‖g n u‖ = M n := fun n u ↦ by
    rw [hg_rewrite n u, norm_mul, norm_mul, Complex.norm_real]
    have ht : 0 < 4 * Real.pi * ((n + 1 : ℕ) : ℝ) * y :=
      mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by positivity)) hy
    have hcexp :
        ‖Complex.exp
          (2 * Real.pi * Complex.I * ((((n + 1 : ℤ) - (m : ℤ) : ℤ)) : ℂ) * (u : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre :
          (2 * Real.pi * Complex.I * ((((n + 1 : ℤ) - (m : ℤ) : ℤ)) : ℂ) * (u : ℂ)).re = 0 := by
        simp
      rw [hre, Real.exp_zero]
    rw [hcexp, mul_one,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (expIntegralOne_pos ht).le)]
    dsimp only [M]
    ring
  have hlint : ∑' n : ℕ, ∫⁻ u in Set.Ioc (0 : ℝ) 1, ‖g n u‖ₑ ≠ ⊤ := by
    have hterm_eq : ∀ n : ℕ,
        ∫⁻ u in Set.Ioc (0 : ℝ) 1, ‖g n u‖ₑ = ENNReal.ofReal (M n) := fun n ↦ by
      have h1 : (fun u : ℝ ↦ ‖g n u‖ₑ) = fun _ ↦ ENNReal.ofReal (M n) := by
        ext u
        rw [← ofReal_norm, hgnorm n u]
      rw [h1, setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg hM_nn hM_sum]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hmeas hlint]
  refine tsum_congr fun n ↦ ?_
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [hg_rewrite n]
  rw [intervalIntegral.integral_const_mul, integral_cexp_two_pi_I_int]

/-- Exact vanishing of the `0`-th horizontal Fourier mode of `kudlaGreenFourierSeries a`. -/
theorem horizFourierCoeff_kudlaGreenFourierSeries_zero {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) (y : ℝ) :
    horizFourierCoeff 1 (kudlaGreenFourierSeries a) 0 y = 0 := by
  by_cases hy : 0 < y
  · rw [horizFourierCoeff_kudlaGreenFourierSeries_general ha 0 hy]
    have h0 : ∀ n : ℕ,
        a (n + 1) *
          ((Real.exp (2 * Real.pi * ((0 : ℕ) : ℝ) * y) *
            expIntegralOne (4 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) : ℝ) : ℂ) *
          (if ((n + 1 : ℤ) - ((0 : ℕ) : ℤ)) = 0 then (1 : ℂ) else 0) = 0 := fun n ↦ by
      have hne : ((n + 1 : ℤ) - ((0 : ℕ) : ℤ)) ≠ 0 := by omega
      simp only [hne, ↓reduceIte, mul_zero]
    simp_rw [h0]
    exact tsum_zero
  · exact horizFourierCoeff_one_nonpos _ _ hy

/-- **Exact Horizontal Fourier Coefficient Extraction**: for every `m ≥ 1` and `y > 0`, the `m`-th
horizontal Fourier coefficient of `kudlaGreenFourierSeries a` is
`a m * (exp (2π m y) * E₁(4π m y))`. -/
theorem horizFourierCoeff_kudlaGreenFourierSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    horizFourierCoeff 1 (kudlaGreenFourierSeries a) m y =
      a m * ((Real.exp (2 * Real.pi * (m : ℝ) * y) *
        expIntegralOne (4 * Real.pi * (m : ℝ) * y) : ℝ) : ℂ) := by
  rw [horizFourierCoeff_kudlaGreenFourierSeries_general ha m hy]
  rw [tsum_eq_single (m - 1)]
  · have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hz : (((m - 1 : ℕ) : ℤ) + 1 - (m : ℤ)) = 0 := by omega
    simp [hm1, hz]
  · intro n hn
    have hne : ((n + 1 : ℤ) - (m : ℤ)) ≠ 0 := by omega
    simp [hne]

/-- Explicit exponential upper bound on the `m`-th horizontal Fourier mode (`m ≥ 1, y > 0`):
`‖horizFourierCoeff 1 (kudlaGreenFourierSeries a) m y‖ ≤ ‖a m‖ * exp (-(2π m y)) / (4π m y)`. -/
theorem norm_horizFourierCoeff_kudlaGreenFourierSeries_le {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    ‖horizFourierCoeff 1 (kudlaGreenFourierSeries a) m y‖ ≤
      ‖a m‖ * Real.exp (-(2 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ht_pos : 0 < 4 * Real.pi * (m : ℝ) * y :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos) hy
  rw [horizFourierCoeff_kudlaGreenFourierSeries ha hm hy, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (expIntegralOne_pos ht_pos).le)]
  have hup := expIntegralOne_le_exp_div ht_pos
  have hfactor :
      Real.exp (2 * Real.pi * (m : ℝ) * y) * expIntegralOne (4 * Real.pi * (m : ℝ) * y) ≤
        Real.exp (-(2 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y) := by
    calc
      Real.exp (2 * Real.pi * (m : ℝ) * y) * expIntegralOne (4 * Real.pi * (m : ℝ) * y)
          ≤ Real.exp (2 * Real.pi * (m : ℝ) * y) *
              (Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y)) :=
            mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le
      _ = (Real.exp (2 * Real.pi * (m : ℝ) * y) * Real.exp (-(4 * Real.pi * (m : ℝ) * y))) /
            (4 * Real.pi * (m : ℝ) * y) := by rw [mul_div_assoc]
      _ = Real.exp (-(2 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y) := by
            rw [← Real.exp_add]
            congr 2
            ring
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hfactor (norm_nonneg _)

/-- Explicit positive lower bound on the `m`-th horizontal Fourier mode (`m ≥ 1, y > 0`):
`‖a m‖ * exp (-(2π m y)) / (4π m y + 1) ≤ ‖horizFourierCoeff 1 (kudlaGreenFourierSeries a) m y‖`. -/
theorem le_norm_horizFourierCoeff_kudlaGreenFourierSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    ‖a m‖ * Real.exp (-(2 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y + 1) ≤
      ‖horizFourierCoeff 1 (kudlaGreenFourierSeries a) m y‖ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ht_pos : 0 < 4 * Real.pi * (m : ℝ) * y :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos) hy
  rw [horizFourierCoeff_kudlaGreenFourierSeries ha hm hy, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (expIntegralOne_pos ht_pos).le)]
  have hlow := exp_div_add_one_le_expIntegralOne ht_pos
  have hfactor :
      Real.exp (-(2 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y + 1) ≤
        Real.exp (2 * Real.pi * (m : ℝ) * y) * expIntegralOne (4 * Real.pi * (m : ℝ) * y) := by
    calc
      Real.exp (-(2 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y + 1)
          = (Real.exp (2 * Real.pi * (m : ℝ) * y) * Real.exp (-(4 * Real.pi * (m : ℝ) * y))) /
              (4 * Real.pi * (m : ℝ) * y + 1) := by
            rw [← Real.exp_add]
            congr 2
            ring
      _ = Real.exp (2 * Real.pi * (m : ℝ) * y) *
            (Real.exp (-(4 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y + 1)) := by
            rw [mul_div_assoc]
      _ ≤ Real.exp (2 * Real.pi * (m : ℝ) * y) * expIntegralOne (4 * Real.pi * (m : ℝ) * y) :=
            mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hfactor (norm_nonneg _)

/-- Asymptotic `O(exp (-(2π m y)) / y)` decay of the `m`-th horizontal Fourier mode as `y → ∞`. -/
theorem isBigO_horizFourierCoeff_kudlaGreenFourierSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) {m : ℕ} (hm : 1 ≤ m) :
    (fun y : ℝ ↦ horizFourierCoeff 1 (kudlaGreenFourierSeries a) m y) =O[atTop]
      (fun y : ℝ ↦ Real.exp (-(2 * Real.pi * (m : ℝ) * y)) / y) := by
  refine IsBigO.of_bound (‖a m‖ / (4 * Real.pi * (m : ℝ))) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hy)]
  calc
    ‖horizFourierCoeff 1 (kudlaGreenFourierSeries a) m y‖
        ≤ ‖a m‖ * Real.exp (-(2 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y) :=
          norm_horizFourierCoeff_kudlaGreenFourierSeries_le ha hm hy
    _ = ‖a m‖ / (4 * Real.pi * (m : ℝ)) *
          (Real.exp (-(2 * Real.pi * (m : ℝ) * y)) / y) := by ring

/-- Vanishing of every positive horizontal Fourier mode of `kudlaGreenFourierSeries a` as `y → ∞`
(matching `NonHolomorphicBhkryForm.archPart_horizFourier_tendsto_zero`). -/
theorem tendsto_horizFourierCoeff_kudlaGreenFourierSeries_zero {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun y : ℝ ↦ horizFourierCoeff 1 (kudlaGreenFourierSeries a) m y) atTop (𝓝 0) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hbase : Tendsto (fun y : ℝ ↦ Real.exp (-(2 * Real.pi * (m : ℝ) * y)) / y) atTop (𝓝 0) := by
    have hnum : Tendsto (fun y : ℝ ↦ Real.exp (-(2 * Real.pi * (m : ℝ) * y))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hpos : (0 : ℝ) < 2 * Real.pi * (m : ℝ) :=
        mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
      simpa [neg_mul] using tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)
    simpa [div_zero] using hnum.div_atTop tendsto_id
  exact (isBigO_horizFourierCoeff_kudlaGreenFourierSeries ha hm).trans_tendsto hbase

end HorizontalFourierModes

/-! ### 4. Strict Non-Holomorphicity and Asymptotic Separation of Holomorphic `q`-Coefficients -/

section NonHolomorphicityAndSeparation

private lemma horizFourierCoeff_one_add {f g : ℍ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (m : ℕ) (y : ℝ) :
    horizFourierCoeff 1 (f + g) m y =
      horizFourierCoeff 1 f m y + horizFourierCoeff 1 g m y := by
  by_cases hy : 0 < y
  · rw [horizFourierCoeff_one_pos _ _ hy, horizFourierCoeff_one_pos _ _ hy,
      horizFourierCoeff_one_pos _ _ hy, ← mul_add]
    congr 1
    simp only [Pi.add_apply, mul_add]
    exact intervalIntegral.integral_add
      ((by fun_prop (disch := simp [Function.Periodic.qParam_ne_zero]) :
        Continuous _).intervalIntegrable 0 1)
      ((by fun_prop (disch := simp [Function.Periodic.qParam_ne_zero]) :
        Continuous _).intervalIntegrable 0 1)
  · rw [horizFourierCoeff_one_nonpos _ _ hy, horizFourierCoeff_one_nonpos _ _ hy,
      horizFourierCoeff_one_nonpos _ _ hy, add_zero]

/-- **Strict Non-Holomorphicity of the Archimedean Kudla Green Series**: if `a` is polynomially
bounded and `∃ m ≥ 1, a m ≠ 0`, then `kudlaGreenFourierSeries a` is strictly non-holomorphic
(`¬ MDiff`). -/
theorem not_mdiff_kudlaGreenFourierSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) (hne : ∃ m ≥ 1, a m ≠ 0) :
    ¬ MDiff (kudlaGreenFourierSeries a) := by
  intro hhol
  obtain ⟨m, hm, ham⟩ := hne
  have hper := kudlaGreenFourierSeries_periodic a
  have hbdd := isBoundedAtImInfty_kudlaGreenFourierSeries ha
  have hconst : ∀ y : ℝ, 0 < y →
      horizFourierCoeff 1 (kudlaGreenFourierSeries a) m y =
        (UpperHalfPlane.qExpansion 1 (kudlaGreenFourierSeries a)).coeff m := fun y hy ↦ by
    rw [horizFourierCoeff_one_pos _ _ hy,
      ← UpperHalfPlane.qExpansion_coeff_eq_intervalIntegral one_pos hper hhol hbdd m hy]
  have htend_const :
      Tendsto (fun y : ℝ ↦ horizFourierCoeff 1 (kudlaGreenFourierSeries a) m y) atTop
        (𝓝 ((UpperHalfPlane.qExpansion 1 (kudlaGreenFourierSeries a)).coeff m)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (hconst y hy).symm
  have hq0 : (UpperHalfPlane.qExpansion 1 (kudlaGreenFourierSeries a)).coeff m = 0 :=
    tendsto_nhds_unique htend_const (tendsto_horizFourierCoeff_kudlaGreenFourierSeries_zero ha hm)
  have hval0 : horizFourierCoeff 1 (kudlaGreenFourierSeries a) m 1 = 0 := by
    rw [hconst 1 zero_lt_one, hq0]
  rw [horizFourierCoeff_kudlaGreenFourierSeries ha hm zero_lt_one] at hval0
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ht_pos : 0 < 4 * Real.pi * (m : ℝ) * 1 :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos) zero_lt_one
  have hfac_ne :
      ((Real.exp (2 * Real.pi * (m : ℝ) * 1) *
        expIntegralOne (4 * Real.pi * (m : ℝ) * 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (Real.exp_pos _) (expIntegralOne_pos ht_pos)).ne'
  exact ham ((mul_eq_zero.mp hval0).resolve_right hfac_ne)

/-- **Strict Non-Holomorphicity Under Holomorphic Perturbation**: adding any holomorphic function
`f : ℍ → ℂ` to a nontrivial polynomially bounded `kudlaGreenFourierSeries a` remains strictly
non-holomorphic (`¬ MDiff`). -/
theorem not_mdiff_add_kudlaGreenFourierSeries {f : ℍ → ℂ} (hf : MDiff f)
    {a : ℕ → ℂ} {C : ℝ} {r : ℕ} (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r)
    (hne : ∃ m ≥ 1, a m ≠ 0) :
    ¬ MDiff (f + kudlaGreenFourierSeries a) := by
  intro hhol
  apply not_mdiff_kudlaGreenFourierSeries ha hne
  have heq : kudlaGreenFourierSeries a = (f + kudlaGreenFourierSeries a) - f := by
    ext τ
    simp
  rw [heq]
  exact hhol.sub hf

/-- **Exact Horizontal Fourier Decomposition**: for any `1`-periodic holomorphic `f` bounded at
`i∞` and polynomially bounded `a`, every positive horizontal Fourier mode (`m ≥ 1, y > 0`) of
`f + kudlaGreenFourierSeries a` splits cleanly into `(qExpansion 1 f).coeff m` plus the exact
archimedean exponential-integral mode. -/
theorem horizFourierCoeff_add_kudlaGreenFourierSeries {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hhol : MDiff f)
    (hbdd : IsBoundedAtImInfty f) {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    horizFourierCoeff 1 (f + kudlaGreenFourierSeries a) m y =
      (UpperHalfPlane.qExpansion 1 f).coeff m +
        a m * ((Real.exp (2 * Real.pi * (m : ℝ) * y) *
          expIntegralOne (4 * Real.pi * (m : ℝ) * y) : ℝ) : ℂ) := by
  rw [horizFourierCoeff_one_add hhol.continuous (continuous_kudlaGreenFourierSeries ha) m y,
    horizFourierCoeff_one_pos f m hy,
    ← UpperHalfPlane.qExpansion_coeff_eq_intervalIntegral one_pos hper hhol hbdd m hy,
    horizFourierCoeff_kudlaGreenFourierSeries ha hm hy]

/-- Explicit exponential remainder bound for extracting `(qExpansion 1 f).coeff m` from
`f + kudlaGreenFourierSeries a` at height `y > 0`. -/
theorem norm_horizFourierCoeff_add_kudlaGreenFourierSeries_sub_le {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hhol : MDiff f)
    (hbdd : IsBoundedAtImInfty f) {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    ‖horizFourierCoeff 1 (f + kudlaGreenFourierSeries a) m y -
        (UpperHalfPlane.qExpansion 1 f).coeff m‖ ≤
      ‖a m‖ * Real.exp (-(2 * Real.pi * (m : ℝ) * y)) / (4 * Real.pi * (m : ℝ) * y) := by
  rw [horizFourierCoeff_add_kudlaGreenFourierSeries hper hhol hbdd ha hm hy, add_sub_cancel_left,
    ← horizFourierCoeff_kudlaGreenFourierSeries ha hm hy]
  exact norm_horizFourierCoeff_kudlaGreenFourierSeries_le ha hm hy

/-- Asymptotic `O(exp (-(2π m y)) / y)` remainder estimate for separating
`(UpperHalfPlane.qExpansion 1 f).coeff m` from `f + kudlaGreenFourierSeries a`. -/
theorem isBigO_horizFourierCoeff_add_kudlaGreenFourierSeries_sub {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hhol : MDiff f)
    (hbdd : IsBoundedAtImInfty f) {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) {m : ℕ} (hm : 1 ≤ m) :
    (fun y : ℝ ↦
        horizFourierCoeff 1 (f + kudlaGreenFourierSeries a) m y -
          (UpperHalfPlane.qExpansion 1 f).coeff m) =O[atTop]
      (fun y : ℝ ↦ Real.exp (-(2 * Real.pi * (m : ℝ) * y)) / y) := by
  refine (isBigO_horizFourierCoeff_kudlaGreenFourierSeries ha hm).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [horizFourierCoeff_add_kudlaGreenFourierSeries hper hhol hbdd ha hm hy, add_sub_cancel_left,
    ← horizFourierCoeff_kudlaGreenFourierSeries ha hm hy]

/-- **Asymptotic Separation of Holomorphic `q`-Coefficients**: for every `m ≥ 1`,
`horizFourierCoeff 1 (f + kudlaGreenFourierSeries a) m y` converges to
`(UpperHalfPlane.qExpansion 1 f).coeff m` as `y → ∞`. -/
theorem tendsto_horizFourierCoeff_add_kudlaGreenFourierSeries {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hhol : MDiff f)
    (hbdd : IsBoundedAtImInfty f) {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun y : ℝ ↦ horizFourierCoeff 1 (f + kudlaGreenFourierSeries a) m y) atTop
      (𝓝 ((UpperHalfPlane.qExpansion 1 f).coeff m)) := by
  have hev : (fun y : ℝ ↦ horizFourierCoeff 1 (f + kudlaGreenFourierSeries a) m y) =ᶠ[atTop]
      fun y : ℝ ↦ (UpperHalfPlane.qExpansion 1 f).coeff m +
        horizFourierCoeff 1 (kudlaGreenFourierSeries a) m y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [horizFourierCoeff_add_kudlaGreenFourierSeries hper hhol hbdd ha hm hy,
      horizFourierCoeff_kudlaGreenFourierSeries ha hm hy]
  refine Tendsto.congr' hev.symm ?_
  simpa only [add_zero] using
    tendsto_const_nhds.add (tendsto_horizFourierCoeff_kudlaGreenFourierSeries_zero ha hm)

/-- Limit at `i∞` of `f + kudlaGreenFourierSeries a` recovers the constant term
`(UpperHalfPlane.qExpansion 1 f).coeff 0`. -/
theorem tendsto_atImInfty_add_kudlaGreenFourierSeries {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hhol : MDiff f)
    (hbdd : IsBoundedAtImInfty f) {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) :
    Tendsto (f + kudlaGreenFourierSeries a) atImInfty
      (𝓝 ((UpperHalfPlane.qExpansion 1 f).coeff 0)) := by
  have hf_tend : Tendsto f atImInfty (𝓝 ((UpperHalfPlane.qExpansion 1 f).coeff 0)) := by
    simpa using tendsto_atImInfty_of_hasSum_qExpansion one_pos
      (hasSum_qExpansion one_pos hper hhol hbdd)
  change Tendsto (fun τ : ℍ ↦ f τ + kudlaGreenFourierSeries a τ) atImInfty
    (𝓝 ((UpperHalfPlane.qExpansion 1 f).coeff 0))
  simpa only [add_zero] using hf_tend.add (isZeroAtImInfty_kudlaGreenFourierSeries ha)

end NonHolomorphicityAndSeparation

end PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity
