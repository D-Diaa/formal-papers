module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.UpgradedBounds
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.MomentVolterra
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.DuhamelMollify
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.PosMartingale

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform-in-`N` Weighted Discrete Heat Kernel Bounds and Narrow-Wedge Volterra Helpers

Uniform-in-`N` exponentially weighted pointwise, `ℓ¹`, and `ℓ²` bounds for the diffusively rescaled
discrete heat kernel `p_{N^2 r}`, together with narrow-wedge `L²` Volterra helper estimates for
the upgraded microscopic heat equation.

## Main results

* `rescaled_discreteHeatKernel_mul_exp_abs_le`: uniform-in-`N` pointwise exponentially weighted
  bound for `N * p_{N^2 r}(w)`.
* `tsum_discreteHeatKernel_mul_exp_abs_rescaled_le` and
  `tsum_discreteHeatKernel_mul_neg_exp_abs_rescaled_le`: uniform-in-`N` `ℓ¹` bounds with positive
  and negative exponential weights.
* `tsum_discreteHeatKernel_sq_mul_exp_abs_rescaled_le` and
  `tsum_discreteHeatKernel_sq_mul_neg_exp_abs_rescaled_le`: uniform-in-`N` `ℓ²` bounds with
  positive and negative exponential weights.
* `narrowWedge_Q_props`: helper properties for the narrow-wedge `L²` Volterra setup under
  `IsUpgradedMicroscopicHeat`.
* `narrowWedge_noise_sum_le`: narrow-wedge `L²` noise-sum bound under `IsUpgradedMicroscopicHeat`.
* `microscopicCovErrorPairing_neg_test`: negation invariance of `microscopicCovErrorPairing` in
  the test function.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.MicroscopicLimit

section UniformWeightedDiscreteHeat

/-- Elementary hyperbolic bound `cosh u - 1 ≤ (u^2 / 2) * cosh u` for all `u : ℝ`. -/
lemma cosh_sub_one_le (u : ℝ) : Real.cosh u - 1 ≤ u ^ 2 / 2 * Real.cosh u := by
  wlog hu : 0 ≤ u
  · have h := this (-u) (by linarith)
    simpa [Real.cosh_neg, neg_sq] using h
  have hsinh : ∀ t ∈ Icc (0 : ℝ) u, Real.sinh t ≤ t * Real.cosh u := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Real.sinh) (f' := Real.cosh)
      (fun x _ ↦ Real.hasDerivAt_sinh x) (Real.continuous_cosh.intervalIntegrable 0 t)
    rw [Real.sinh_zero, sub_zero] at hftc
    have hmono : ∫ x in (0 : ℝ)..t, Real.cosh x ≤ ∫ _ in (0 : ℝ)..t, Real.cosh u :=
      intervalIntegral.integral_mono_on ht.1 (Real.continuous_cosh.intervalIntegrable 0 t)
        intervalIntegrable_const fun x hx ↦
          Real.cosh_le_cosh.mpr
            (by rw [abs_of_nonneg hx.1, abs_of_nonneg hu]; exact hx.2.trans ht.2)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    linarith [hftc, hmono]
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Real.cosh) (f' := Real.sinh)
    (fun x _ ↦ Real.hasDerivAt_cosh x) (Real.continuous_sinh.intervalIntegrable 0 u)
  rw [Real.cosh_zero] at hftc2
  have hmono2 : ∫ t in (0 : ℝ)..u, Real.sinh t ≤ ∫ t in (0 : ℝ)..u, t * Real.cosh u :=
    intervalIntegral.integral_mono_on hu (Real.continuous_sinh.intervalIntegrable 0 u)
      ((continuous_id.mul continuous_const).intervalIntegrable 0 u) hsinh
  have heval : ∫ t in (0 : ℝ)..u, t * Real.cosh u = u ^ 2 / 2 * Real.cosh u := by
    rw [intervalIntegral.integral_mul_const, integral_id, zero_pow two_ne_zero, sub_zero]
  linarith [hftc2, hmono2, heval]

/-- Uniform-in-`N`-friendly exponential-weighted discrete heat kernel bound:
`p_τ(w) * exp(θ w) ≤ 2 * (1 + α τ / 2)^{-1/2} * exp(α (cosh(2 θ) - 1) τ / 2)`. -/
theorem discreteHeatKernel_mul_exp_le {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (θ : ℝ) (w : ℤ) :
    DiscreteHeat.discreteHeatKernel α τ w * Real.exp (θ * (w : ℝ)) ≤
      2 * (1 + α * τ / 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (α * (Real.cosh (2 * θ) - 1) * τ / 2) := by
  have hτ2 : 0 ≤ τ / 2 := by linarith
  have hconv := DiscreteHeat.tsum_discreteHeatKernel_conv hα hτ2 hτ2 w
  rw [add_halves] at hconv
  let C : ℝ := 2 * (1 + α * (τ / 2)) ^ (-(1 / 2 : ℝ))
  let a : ℤ → ℝ := fun z ↦
    DiscreteHeat.discreteHeatKernel α (τ / 2) z * Real.exp (θ * (z : ℝ))
  let b : ℤ → ℝ := fun z ↦
    DiscreteHeat.discreteHeatKernel α (τ / 2) (w - z) * Real.exp (θ * ((w - z : ℤ) : ℝ))
  let f : ℤ → ℝ := fun z ↦
    DiscreteHeat.discreteHeatKernel α (τ / 2) z * Real.exp (2 * θ * (z : ℝ))
  let g : ℤ → ℝ := fun z ↦
    DiscreteHeat.discreteHeatKernel α (τ / 2) (w - z) * Real.exp (2 * θ * ((w - z : ℤ) : ℝ))
  have hf_sum : Summable f := DiscreteHeat.summable_discreteHeatKernel_mul_exp α (τ / 2) (2 * θ)
  have hg_sum : Summable g := (Equiv.subLeft w).summable_iff.mpr hf_sum
  have hf_tsum : ∑' z : ℤ, f z = Real.exp (α * (Real.cosh (2 * θ) - 1) * (τ / 2)) :=
    DiscreteHeat.tsum_discreteHeatKernel_mul_exp hα hτ2 (2 * θ)
  have hg_tsum : ∑' z : ℤ, g z = Real.exp (α * (Real.cosh (2 * θ) - 1) * (τ / 2)) :=
    ((Equiv.subLeft w).tsum_eq f).trans hf_tsum
  have hprod_eq : ∀ z : ℤ,
      a z * b z = (DiscreteHeat.discreteHeatKernel α (τ / 2) (w - z) *
        DiscreteHeat.discreteHeatKernel α (τ / 2) z) * Real.exp (θ * (w : ℝ)) := fun z ↦ by
    dsimp only [a, b]
    push_cast
    calc DiscreteHeat.discreteHeatKernel α (τ / 2) z * Real.exp (θ * (z : ℝ)) *
          (DiscreteHeat.discreteHeatKernel α (τ / 2) (w - z) * Real.exp (θ * ((w : ℝ) - z)))
        = (DiscreteHeat.discreteHeatKernel α (τ / 2) (w - z) *
            DiscreteHeat.discreteHeatKernel α (τ / 2) z) *
          (Real.exp (θ * (z : ℝ)) * Real.exp (θ * ((w : ℝ) - z))) := by ring
      _ = _ := by
          rw [← Real.exp_add, show θ * (z : ℝ) + θ * ((w : ℝ) - z) = θ * (w : ℝ) by ring]
  have hterm_le : ∀ z : ℤ, a z * b z ≤ (C / 2) * (f z + g z) := fun z ↦ by
    have ha2 : a z ^ 2 ≤ C * f z := by
      have hp : DiscreteHeat.discreteHeatKernel α (τ / 2) z ≤ C :=
        DiscreteHeat.discreteHeatKernel_le_nash hα hτ2 z
      have he : a z ^ 2 = DiscreteHeat.discreteHeatKernel α (τ / 2) z * f z := by
        dsimp only [a, f]
        rw [mul_pow, ← Real.exp_nat_mul]
        push_cast; rw [show (2 : ℝ) * (θ * (z : ℝ)) = 2 * θ * (z : ℝ) by ring]
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_right hp (mul_nonneg
        (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le)
    have hb2 : b z ^ 2 ≤ C * g z := by
      have hp : DiscreteHeat.discreteHeatKernel α (τ / 2) (w - z) ≤ C :=
        DiscreteHeat.discreteHeatKernel_le_nash hα hτ2 (w - z)
      have he : b z ^ 2 = DiscreteHeat.discreteHeatKernel α (τ / 2) (w - z) * g z := by
        dsimp only [b, g]
        rw [mul_pow, ← Real.exp_nat_mul]
        push_cast; rw [show (2 : ℝ) * (θ * ((w : ℝ) - z)) = 2 * θ * ((w : ℝ) - z) by ring]
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_right hp (mul_nonneg
        (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le)
    have ham : a z * b z ≤ (a z ^ 2 + b z ^ 2) / 2 := by
      nlinarith [sq_nonneg (a z - b z)]
    linarith
  have hsum_ab : Summable (fun z ↦ a z * b z) :=
    ((DiscreteHeat.summable_discreteHeatKernel_mul α (τ / 2) (τ / 2) w).mul_right
      (Real.exp (θ * (w : ℝ)))).congr (fun z ↦ (hprod_eq z).symm)
  have htsum_eq : ∑' z : ℤ, a z * b z =
      DiscreteHeat.discreteHeatKernel α τ w * Real.exp (θ * (w : ℝ)) := by
    have heq : (fun z ↦ a z * b z) = fun z ↦
        (DiscreteHeat.discreteHeatKernel α (τ / 2) (w - z) *
          DiscreteHeat.discreteHeatKernel α (τ / 2) z) * Real.exp (θ * (w : ℝ)) :=
      funext hprod_eq
    rw [heq, tsum_mul_right, hconv]
  have htsum_le := hsum_ab.tsum_le_tsum hterm_le ((hf_sum.add hg_sum).mul_left (C / 2))
  rw [htsum_eq, tsum_mul_left, hf_sum.tsum_add hg_sum, hf_tsum, hg_tsum] at htsum_le
  refine htsum_le.trans_eq ?_
  dsimp only [C]
  rw [show α * (τ / 2) = α * τ / 2 by ring, show α * (Real.cosh (2 * θ) - 1) * (τ / 2) =
    α * (Real.cosh (2 * θ) - 1) * τ / 2 by ring]
  ring

/-- Absolute-value exponential-weighted discrete heat kernel bound. -/
theorem discreteHeatKernel_mul_exp_abs_le {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ)
    {θ : ℝ} (_hθ : 0 ≤ θ) (w : ℤ) :
    DiscreteHeat.discreteHeatKernel α τ w * Real.exp (θ * |(w : ℝ)|) ≤
      2 * (1 + α * τ / 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (α * (Real.cosh (2 * θ) - 1) * τ / 2) := by
  rcases le_total 0 (w : ℝ) with hw | hw
  · rw [abs_of_nonneg hw]; exact discreteHeatKernel_mul_exp_le hα hτ θ w
  · rw [abs_of_nonpos hw, show θ * -(w : ℝ) = (-θ) * (w : ℝ) by ring]
    have h := discreteHeatKernel_mul_exp_le hα hτ (-θ) w
    rwa [show 2 * (-θ) = -(2 * θ) by ring, Real.cosh_neg] at h

/-- Uniform-in-`N` rescaled exponential-weighted discrete heat kernel bound:
`N * p_{N^2 r}(w) * exp(b |w| / N) ≤ 2 √(2 / α) r^{-1/2} exp(α b^2 cosh(2 b) r)`. -/
theorem rescaled_discreteHeatKernel_mul_exp_abs_le {α r b : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hb : 0 ≤ b) {N : ℕ} (hN : 1 ≤ N) (w : ℤ) :
    (N : ℝ) * DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
        Real.exp (b * |(w : ℝ)| / (N : ℝ)) ≤
      2 * √(2 / α) * (√r)⁻¹ * Real.exp (α * b ^ 2 * Real.cosh (2 * b) * r) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hτ : 0 ≤ (N : ℝ) ^ 2 * r := by positivity
  have hθ : 0 ≤ b / (N : ℝ) := div_nonneg hb hN_pos.le
  have hbase := discreteHeatKernel_mul_exp_abs_le hα hτ hθ w
  rw [show b / (N : ℝ) * |(w : ℝ)| = b * |(w : ℝ)| / (N : ℝ) by ring] at hbase
  have hnash : (N : ℝ) * (1 + α * ((N : ℝ) ^ 2 * r) / 2) ^ (-(1 / 2 : ℝ)) ≤
      √(2 / α) * (√r)⁻¹ := by
    have h1 : α * ((N : ℝ) ^ 2 * r) / 2 ≤ 1 + α * ((N : ℝ) ^ 2 * r) / 2 := by linarith
    have hrpow : (1 + α * ((N : ℝ) ^ 2 * r) / 2) ^ (-(1 / 2 : ℝ)) ≤
        (α * ((N : ℝ) ^ 2 * r) / 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
    have heq : (N : ℝ) * (α * ((N : ℝ) ^ 2 * r) / 2) ^ (-(1 / 2 : ℝ)) = √(2 / α) * (√r)⁻¹ := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        show α * ((N : ℝ) ^ 2 * r) / 2 = (N : ℝ) ^ 2 * (r / (2 / α)) by
          field_simp [hα.ne'],
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN_pos.le,
        Real.sqrt_div hr.le, Real.sqrt_div zero_le_two]
      have hsqN : (N : ℝ) ≠ 0 := hN_pos.ne'
      have hsqr : √r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
      have hsq2 : √2 ≠ 0 := by positivity
      have hsqa : √α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
      field_simp [hsqN, hsqr, hsq2, hsqa]
    calc (N : ℝ) * (1 + α * ((N : ℝ) ^ 2 * r) / 2) ^ (-(1 / 2 : ℝ))
        ≤ (N : ℝ) * (α * ((N : ℝ) ^ 2 * r) / 2) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow hN_pos.le
      _ = √(2 / α) * (√r)⁻¹ := heq
  have hcosh : α * (Real.cosh (2 * (b / (N : ℝ))) - 1) * ((N : ℝ) ^ 2 * r) / 2 ≤
      α * b ^ 2 * Real.cosh (2 * b) * r := by
    have h1 := cosh_sub_one_le (2 * (b / (N : ℝ)))
    have h2 : Real.cosh (2 * (b / (N : ℝ))) ≤ Real.cosh (2 * b) := by
      refine Real.cosh_le_cosh.mpr ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (div_le_self hb hN_ge1) zero_le_two
    have h3 : Real.cosh (2 * (b / (N : ℝ))) - 1 ≤
        2 * b ^ 2 / (N : ℝ) ^ 2 * Real.cosh (2 * b) := by
      calc Real.cosh (2 * (b / (N : ℝ))) - 1
          ≤ (2 * (b / (N : ℝ))) ^ 2 / 2 * Real.cosh (2 * (b / (N : ℝ))) := h1
        _ ≤ (2 * (b / (N : ℝ))) ^ 2 / 2 * Real.cosh (2 * b) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * b ^ 2 / (N : ℝ) ^ 2 * Real.cosh (2 * b) := by ring
    calc α * (Real.cosh (2 * (b / (N : ℝ))) - 1) * ((N : ℝ) ^ 2 * r) / 2
        ≤ α * (2 * b ^ 2 / (N : ℝ) ^ 2 * Real.cosh (2 * b)) * ((N : ℝ) ^ 2 * r) / 2 := by
          gcongr
      _ = α * b ^ 2 * Real.cosh (2 * b) * r := by
          have hsqN : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hN_pos.ne'
          field_simp [hsqN]
  have hmul : (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
        Real.exp (b * |(w : ℝ)| / (N : ℝ))) ≤
      (N : ℝ) * (2 * (1 + α * ((N : ℝ) ^ 2 * r) / 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (α * (Real.cosh (2 * (b / (N : ℝ))) - 1) * ((N : ℝ) ^ 2 * r) / 2)) :=
    mul_le_mul_of_nonneg_left hbase hN_pos.le
  rw [← mul_assoc] at hmul
  refine hmul.trans ?_
  calc (N : ℝ) * (2 * (1 + α * ((N : ℝ) ^ 2 * r) / 2) ^ (-(1 / 2 : ℝ)) *
          Real.exp (α * (Real.cosh (2 * (b / (N : ℝ))) - 1) * ((N : ℝ) ^ 2 * r) / 2))
      = 2 * ((N : ℝ) * (1 + α * ((N : ℝ) ^ 2 * r) / 2) ^ (-(1 / 2 : ℝ))) *
          Real.exp (α * (Real.cosh (2 * (b / (N : ℝ))) - 1) * ((N : ℝ) ^ 2 * r) / 2) := by ring
    _ ≤ 2 * (√(2 / α) * (√r)⁻¹) * Real.exp (α * b ^ 2 * Real.cosh (2 * b) * r) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnash zero_le_two) (Real.exp_le_exp.mpr hcosh)
            (Real.exp_pos _).le (by positivity)
    _ = 2 * √(2 / α) * (√r)⁻¹ * Real.exp (α * b ^ 2 * Real.cosh (2 * b) * r) := by ring

/-- Summability of `y ↦ p_τ(x - y)^2 * exp(b |y|)`. -/
lemma summable_discreteHeatKernel_sq_mul_exp_abs (α τ b : ℝ) (x : ℤ) :
    Summable fun y : ℤ ↦
      DiscreteHeat.discreteHeatKernel α τ (x - y) ^ 2 * Real.exp (b * |(y : ℝ)|) := by
  by_cases hb : 0 ≤ b
  · have hsum_w : Summable fun w : ℤ ↦
        DiscreteHeat.discreteHeatKernel α τ w * Real.exp (b * |(w : ℝ)|) :=
      DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α τ b
    have hsum_y : Summable fun y : ℤ ↦
        DiscreteHeat.discreteHeatKernel α τ (x - y) *
          Real.exp (b * |((x - y : ℤ) : ℝ)|) * Real.exp (b * |(x : ℝ)|) :=
      ((Equiv.subLeft x).summable_iff.mpr hsum_w).mul_right _
    refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (fun y ↦ ?_) hsum_y
    have htri : |(y : ℝ)| ≤ |((x - y : ℤ) : ℝ)| + |(x : ℝ)| := by
      push_cast
      calc |(y : ℝ)| = |(x : ℝ) - ((x : ℝ) - y)| := by ring_nf
        _ ≤ |(x : ℝ)| + |((x : ℝ) - y)| := abs_sub _ _
        _ = |((x : ℝ) - y)| + |(x : ℝ)| := add_comm _ _
    have hexp : Real.exp (b * |(y : ℝ)|) ≤
        Real.exp (b * |((x - y : ℤ) : ℝ)|) * Real.exp (b * |(x : ℝ)|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hker : DiscreteHeat.discreteHeatKernel α τ (x - y) ^ 2 ≤
        DiscreteHeat.discreteHeatKernel α τ (x - y) * 1 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (DiscreteHeat.discreteHeatKernel_le_one _ _ _)
        (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
    calc DiscreteHeat.discreteHeatKernel α τ (x - y) ^ 2 * Real.exp (b * |(y : ℝ)|)
        ≤ (DiscreteHeat.discreteHeatKernel α τ (x - y) * 1) *
            (Real.exp (b * |((x - y : ℤ) : ℝ)|) * Real.exp (b * |(x : ℝ)|)) :=
          mul_le_mul hker hexp (Real.exp_pos _).le
            (mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) zero_le_one)
      _ = _ := by ring
  · have hb' : b ≤ 0 := le_of_not_ge hb
    refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (fun y ↦ ?_)
      ((Equiv.subLeft x).summable_iff.mpr (DiscreteHeat.summable_discreteHeatKernel α τ))
    have hker : DiscreteHeat.discreteHeatKernel α τ (x - y) ^ 2 ≤
        DiscreteHeat.discreteHeatKernel α τ (x - y) * 1 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (DiscreteHeat.discreteHeatKernel_le_one _ _ _)
        (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
    calc DiscreteHeat.discreteHeatKernel α τ (x - y) ^ 2 * Real.exp (b * |(y : ℝ)|)
        ≤ (DiscreteHeat.discreteHeatKernel α τ (x - y) * 1) * 1 :=
          mul_le_mul hker
            (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hb' (abs_nonneg _)))
            (Real.exp_pos _).le
            (mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) zero_le_one)
      _ = DiscreteHeat.discreteHeatKernel α τ (x - y) := by ring

/-- Uniform-in-`N` shifted weighted `ℓ²` bound for the rescaled discrete heat kernel. -/
theorem tsum_discreteHeatKernel_sq_mul_exp_abs_rescaled_le {α r b : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hb : 0 ≤ b) {N : ℕ} (hN : 1 ≤ N) (x : ℤ) :
    (N : ℝ) * (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) ^ 2 *
        Real.exp (b * |(y : ℝ)| / (N : ℝ))) ≤
      2 * √(2 / α) * Real.exp (α * b ^ 2 * Real.cosh (2 * b) * r) *
        (√r)⁻¹ * Real.exp (b * |(x : ℝ)| / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hτ : 0 ≤ (N : ℝ) ^ 2 * r := by positivity
  let M : ℝ := 2 * √(2 / α) * (√r)⁻¹ * Real.exp (α * b ^ 2 * Real.cosh (2 * b) * r)
  have hterm : ∀ y : ℤ,
      (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) ^ 2 *
          Real.exp (b * |(y : ℝ)| / (N : ℝ))) ≤
        (M * Real.exp (b * |(x : ℝ)| / (N : ℝ))) *
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) := fun y ↦ by
    have htri : |(y : ℝ)| ≤ |((x - y : ℤ) : ℝ)| + |(x : ℝ)| := by
      push_cast
      calc |(y : ℝ)| = |(x : ℝ) - ((x : ℝ) - y)| := by ring_nf
        _ ≤ |(x : ℝ)| + |((x : ℝ) - y)| := abs_sub _ _
        _ = |((x : ℝ) - y)| + |(x : ℝ)| := add_comm _ _
    have hexp : Real.exp (b * |(y : ℝ)| / (N : ℝ)) ≤
        Real.exp (b * |((x - y : ℤ) : ℝ)| / (N : ℝ)) * Real.exp (b * |(x : ℝ)| / (N : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [← add_div, ← mul_add]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri hb) hN_pos.le
    have hres := rescaled_discreteHeatKernel_mul_exp_abs_le hα hr hb hN (x - y)
    have hprod_nn : 0 ≤ Real.exp (b * |(x : ℝ)| / (N : ℝ)) *
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) :=
      mul_nonneg (Real.exp_pos _).le (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
    calc (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) ^ 2 *
            Real.exp (b * |(y : ℝ)| / (N : ℝ)))
        ≤ (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) ^ 2 *
            (Real.exp (b * |((x - y : ℤ) : ℝ)| / (N : ℝ)) *
              Real.exp (b * |(x : ℝ)| / (N : ℝ)))) := by
          gcongr
      _ = ((N : ℝ) * DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
            Real.exp (b * |((x - y : ℤ) : ℝ)| / (N : ℝ))) *
            (Real.exp (b * |(x : ℝ)| / (N : ℝ)) *
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) := by rw [sq]; ring
      _ ≤ M * (Real.exp (b * |(x : ℝ)| / (N : ℝ)) *
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) :=
          mul_le_mul_of_nonneg_right hres hprod_nn
      _ = (M * Real.exp (b * |(x : ℝ)| / (N : ℝ))) *
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) := by ring
  have hsum_l : Summable fun y : ℤ ↦
      (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) ^ 2 *
        Real.exp (b * |(y : ℝ)| / (N : ℝ))) := by
    simpa [mul_div_assoc, div_mul_eq_mul_div] using
      (summable_discreteHeatKernel_sq_mul_exp_abs α ((N : ℝ) ^ 2 * r) (b / (N : ℝ)) x).mul_left
        (N : ℝ)
  have hsum_r : Summable fun y : ℤ ↦
      (M * Real.exp (b * |(x : ℝ)| / (N : ℝ))) *
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) :=
    ((Equiv.subLeft x).summable_iff.mpr
      (DiscreteHeat.summable_discreteHeatKernel α ((N : ℝ) ^ 2 * r))).mul_left _
  have htsum := hsum_l.tsum_le_tsum hterm hsum_r
  rw [tsum_mul_left, tsum_mul_left,
    show (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) =
        ∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w from
      (Equiv.subLeft x).tsum_eq (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r)),
    DiscreteHeat.tsum_discreteHeatKernel hα hτ, mul_one] at htsum
  refine htsum.trans_eq ?_
  dsimp only [M]; ring

/-- Uniform-in-`N` `ℓ¹` exponential-weighted bound for the rescaled discrete heat kernel. -/
theorem tsum_discreteHeatKernel_mul_exp_abs_rescaled_le {α r b : ℝ} (hα : 0 < α) (hr : 0 ≤ r)
    (hb : 0 ≤ b) {N : ℕ} (hN : 1 ≤ N) (x : ℤ) :
    (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
        Real.exp (b * |(y : ℝ)| / (N : ℝ))) ≤
      2 * Real.exp (α * b ^ 2 * Real.cosh b * r / 2) *
        Real.exp (b * |(x : ℝ)| / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hτ : 0 ≤ (N : ℝ) ^ 2 * r := mul_nonneg (sq_nonneg _) hr
  have hsum_w : Summable fun w : ℤ ↦
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
        Real.exp (b * |(w : ℝ)| / (N : ℝ)) := by
    simpa [mul_div_assoc, div_mul_eq_mul_div] using
      DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α ((N : ℝ) ^ 2 * r) (b / (N : ℝ))
  have htri_y : ∀ y : ℤ,
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ)) ≤
        Real.exp (b * |(x : ℝ)| / (N : ℝ)) *
          (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
            Real.exp (b * |((x - y : ℤ) : ℝ)| / (N : ℝ))) := fun y ↦ by
    have htri : |(y : ℝ)| ≤ |((x - y : ℤ) : ℝ)| + |(x : ℝ)| := by
      push_cast
      calc |(y : ℝ)| = |(x : ℝ) - ((x : ℝ) - y)| := by ring_nf
        _ ≤ |(x : ℝ)| + |((x : ℝ) - y)| := abs_sub _ _
        _ = |((x : ℝ) - y)| + |(x : ℝ)| := add_comm _ _
    have hexp : Real.exp (b * |(y : ℝ)| / (N : ℝ)) ≤
        Real.exp (b * |(x : ℝ)| / (N : ℝ)) *
          Real.exp (b * |((x - y : ℤ) : ℝ)| / (N : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [← add_div, ← mul_add, add_comm |(x : ℝ)|]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri hb) hN_pos.le
    calc DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ))
        ≤ DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
            (Real.exp (b * |(x : ℝ)| / (N : ℝ)) *
              Real.exp (b * |((x - y : ℤ) : ℝ)| / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
      _ = _ := by ring
  have hsum_l : Summable fun y : ℤ ↦
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
        Real.exp (b * |(y : ℝ)| / (N : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg
        (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le)
      htri_y (((Equiv.subLeft x).summable_iff.mpr hsum_w).mul_left _)
  have htsum := hsum_l.tsum_le_tsum htri_y (((Equiv.subLeft x).summable_iff.mpr hsum_w).mul_left _)
  rw [tsum_mul_left,
    show (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
          Real.exp (b * |((x - y : ℤ) : ℝ)| / (N : ℝ))) =
        ∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
          Real.exp (b * |(w : ℝ)| / (N : ℝ)) from
      (Equiv.subLeft x).tsum_eq (fun w : ℤ ↦
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
          Real.exp (b * |(w : ℝ)| / (N : ℝ)))] at htsum
  have hw_tsum : (∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
      Real.exp (b * |(w : ℝ)| / (N : ℝ))) ≤
      2 * Real.exp (α * b ^ 2 * Real.cosh b * r / 2) := by
    have h1 := DiscreteHeat.tsum_discreteHeatKernel_mul_exp hα hτ (b / (N : ℝ))
    have h2 := DiscreteHeat.tsum_discreteHeatKernel_mul_exp hα hτ (-(b / (N : ℝ)))
    rw [Real.cosh_neg] at h2
    have hle_two : (∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
        Real.exp (b * |(w : ℝ)| / (N : ℝ))) ≤
        (∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
          Real.exp ((b / (N : ℝ)) * (w : ℝ))) +
        (∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
          Real.exp (-(b / (N : ℝ)) * (w : ℝ))) := by
      rw [← (DiscreteHeat.summable_discreteHeatKernel_mul_exp α ((N : ℝ) ^ 2 * r)
        (b / (N : ℝ))).tsum_add
        (DiscreteHeat.summable_discreteHeatKernel_mul_exp α ((N : ℝ) ^ 2 * r) (-(b / (N : ℝ))))]
      refine hsum_w.tsum_le_tsum (fun w ↦ ?_)
        ((DiscreteHeat.summable_discreteHeatKernel_mul_exp _ _ _).add
          (DiscreteHeat.summable_discreteHeatKernel_mul_exp _ _ _))
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
      rcases le_total 0 (w : ℝ) with hw | hw
      · rw [abs_of_nonneg hw, mul_div_right_comm]
        linarith [Real.exp_pos (-(b / (N : ℝ)) * (w : ℝ))]
      · rw [abs_of_nonpos hw, show b * -(w : ℝ) / (N : ℝ) = -(b / (N : ℝ)) * (w : ℝ) by ring]
        linarith [Real.exp_pos (b / (N : ℝ) * (w : ℝ))]
    rw [h1, h2] at hle_two
    have hcosh : α * (Real.cosh (b / (N : ℝ)) - 1) * ((N : ℝ) ^ 2 * r) ≤
        α * b ^ 2 * Real.cosh b * r / 2 := by
      have hc1 := cosh_sub_one_le (b / (N : ℝ))
      have hc2 : Real.cosh (b / (N : ℝ)) ≤ Real.cosh b := by
        refine Real.cosh_le_cosh.mpr ?_
        rw [abs_of_nonneg (div_nonneg hb hN_pos.le), abs_of_nonneg hb]
        exact div_le_self hb hN_ge1
      have hc3 : Real.cosh (b / (N : ℝ)) - 1 ≤ b ^ 2 / (2 * (N : ℝ) ^ 2) * Real.cosh b := by
        calc Real.cosh (b / (N : ℝ)) - 1
            ≤ (b / (N : ℝ)) ^ 2 / 2 * Real.cosh (b / (N : ℝ)) := hc1
          _ ≤ (b / (N : ℝ)) ^ 2 / 2 * Real.cosh b :=
              mul_le_mul_of_nonneg_left hc2 (by positivity)
          _ = b ^ 2 / (2 * (N : ℝ) ^ 2) * Real.cosh b := by ring
      calc α * (Real.cosh (b / (N : ℝ)) - 1) * ((N : ℝ) ^ 2 * r)
          ≤ α * (b ^ 2 / (2 * (N : ℝ) ^ 2) * Real.cosh b) * ((N : ℝ) ^ 2 * r) := by gcongr
        _ = α * b ^ 2 * Real.cosh b * r / 2 := by
            have hsqN : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hN_pos.ne'
            field_simp [hsqN]
    linarith [Real.exp_le_exp.mpr hcosh]
  calc (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
          Real.exp (b * |(y : ℝ)| / (N : ℝ)))
      ≤ Real.exp (b * |(x : ℝ)| / (N : ℝ)) *
          (∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
            Real.exp (b * |(w : ℝ)| / (N : ℝ))) := htsum
    _ ≤ Real.exp (b * |(x : ℝ)| / (N : ℝ)) *
          (2 * Real.exp (α * b ^ 2 * Real.cosh b * r / 2)) :=
        mul_le_mul_of_nonneg_left hw_tsum (Real.exp_pos _).le
    _ = 2 * Real.exp (α * b ^ 2 * Real.cosh b * r / 2) * Real.exp (b * |(x : ℝ)| / (N : ℝ)) := by
        ring

/-- Uniform-in-`N` negative-exponential-weight `ℓ¹` shift bound for the rescaled discrete heat
kernel: `∑' y, exp(-b |y| / N) p_{N^2 r}(y - z) ≤ 2 exp(α b^2 cosh(b) r / 2) exp(-b |z| / N)`. -/
theorem tsum_discreteHeatKernel_mul_neg_exp_abs_rescaled_le {α r b : ℝ} (hα : 0 < α) (hr : 0 ≤ r)
    (hb : 0 ≤ b) {N : ℕ} (hN : 1 ≤ N) (z : ℤ) :
    (∑' y : ℤ, Real.exp (-b * |(y : ℝ)| / (N : ℝ)) *
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (y - z)) ≤
      2 * Real.exp (α * b ^ 2 * Real.cosh b * r / 2) *
        Real.exp (-b * |(z : ℝ)| / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbase := tsum_discreteHeatKernel_mul_exp_abs_rescaled_le hα hr hb hN 0
  rw [Int.cast_zero, abs_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at hbase
  have hterm : ∀ y : ℤ,
      Real.exp (-b * |(y : ℝ)| / (N : ℝ)) *
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (y - z) ≤
        Real.exp (-b * |(z : ℝ)| / (N : ℝ)) *
          (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (y - z)) *
            Real.exp (b * |((y - z : ℤ) : ℝ)| / (N : ℝ))) := fun y ↦ by
    have htri : |(z : ℝ)| ≤ |(y : ℝ)| + |((y - z : ℤ) : ℝ)| := by
      push_cast
      calc |(z : ℝ)| = |(y : ℝ) - ((y : ℝ) - z)| := by ring_nf
        _ ≤ |(y : ℝ)| + |((y : ℝ) - z)| := abs_sub _ _
    have hexp : Real.exp (-b * |(y : ℝ)| / (N : ℝ)) ≤
        Real.exp (-b * |(z : ℝ)| / (N : ℝ)) *
          Real.exp (b * |((y - z : ℤ) : ℝ)| / (N : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hN_pos.le
      nlinarith
    have hsym : DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (y - z) =
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (y - z)) := by
      rw [zero_sub, DiscreteHeat.discreteHeatKernel_neg_space]
    rw [hsym]
    calc Real.exp (-b * |(y : ℝ)| / (N : ℝ)) *
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (y - z))
        ≤ Real.exp (-b * |(z : ℝ)| / (N : ℝ)) * Real.exp (b * |((y - z : ℤ) : ℝ)| / (N : ℝ)) *
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (y - z)) :=
          mul_le_mul_of_nonneg_right hexp (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
      _ = _ := by ring
  have hsum_w : Summable fun w : ℤ ↦
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - w) *
        Real.exp (b * |(w : ℝ)| / (N : ℝ)) := by
    have hw : Summable fun w : ℤ ↦
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
          Real.exp (b * |(w : ℝ)| / (N : ℝ)) := by
      simpa [mul_div_assoc, div_mul_eq_mul_div] using
        DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α ((N : ℝ) ^ 2 * r) (b / (N : ℝ))
    exact hw.congr fun w ↦ by rw [zero_sub, DiscreteHeat.discreteHeatKernel_neg_space]
  have hsum_r : Summable fun y : ℤ ↦
      Real.exp (-b * |(z : ℝ)| / (N : ℝ)) *
        (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (y - z)) *
          Real.exp (b * |((y - z : ℤ) : ℝ)| / (N : ℝ))) :=
    ((Equiv.subRight z).summable_iff.mpr hsum_w).mul_left _
  have hsum_l : Summable fun y : ℤ ↦
      Real.exp (-b * |(y : ℝ)| / (N : ℝ)) *
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (y - z) :=
    Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (Real.exp_pos _).le
      (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)) hterm hsum_r
  have htsum := hsum_l.tsum_le_tsum hterm hsum_r
  rw [tsum_mul_left,
    show (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (y - z)) *
          Real.exp (b * |((y - z : ℤ) : ℝ)| / (N : ℝ))) =
        ∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - w) *
          Real.exp (b * |(w : ℝ)| / (N : ℝ)) from
      (Equiv.subRight z).tsum_eq (fun w : ℤ ↦
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - w) *
          Real.exp (b * |(w : ℝ)| / (N : ℝ)))] at htsum
  exact htsum.trans (mul_le_mul_of_nonneg_left hbase (Real.exp_pos _).le) |>.trans_eq (by ring)

/-- Uniform-in-`N` negative-exponential-weight `ℓ²` shift bound for the rescaled discrete heat
kernel: `N ∑' y, exp(-b |y| / N) p_{N^2 r}(y - z)^2 ≤
2 √(2/α) exp(α b^2 cosh(2b) r) r^{-1/2} exp(-b |z| / N)`. -/
theorem tsum_discreteHeatKernel_sq_mul_neg_exp_abs_rescaled_le {α r b : ℝ} (hα : 0 < α)
    (hr : 0 < r) (hb : 0 ≤ b) {N : ℕ} (hN : 1 ≤ N) (z : ℤ) :
    (N : ℝ) * (∑' y : ℤ, Real.exp (-b * |(y : ℝ)| / (N : ℝ)) *
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (y - z) ^ 2) ≤
      2 * √(2 / α) * Real.exp (α * b ^ 2 * Real.cosh (2 * b) * r) * (√r)⁻¹ *
        Real.exp (-b * |(z : ℝ)| / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbase := tsum_discreteHeatKernel_sq_mul_exp_abs_rescaled_le hα hr hb hN 0
  rw [Int.cast_zero, abs_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at hbase
  have hterm : ∀ y : ℤ,
      (N : ℝ) * (Real.exp (-b * |(y : ℝ)| / (N : ℝ)) *
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (y - z) ^ 2) ≤
        Real.exp (-b * |(z : ℝ)| / (N : ℝ)) *
          ((N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (y - z)) ^ 2 *
            Real.exp (b * |((y - z : ℤ) : ℝ)| / (N : ℝ)))) := fun y ↦ by
    have htri : |(z : ℝ)| ≤ |(y : ℝ)| + |((y - z : ℤ) : ℝ)| := by
      push_cast
      calc |(z : ℝ)| = |(y : ℝ) - ((y : ℝ) - z)| := by ring_nf
        _ ≤ |(y : ℝ)| + |((y : ℝ) - z)| := abs_sub _ _
    have hexp : Real.exp (-b * |(y : ℝ)| / (N : ℝ)) ≤
        Real.exp (-b * |(z : ℝ)| / (N : ℝ)) *
          Real.exp (b * |((y - z : ℤ) : ℝ)| / (N : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hN_pos.le
      nlinarith
    have hsym : DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (y - z) =
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (y - z)) := by
      rw [zero_sub, DiscreteHeat.discreteHeatKernel_neg_space]
    rw [hsym]
    calc (N : ℝ) * (Real.exp (-b * |(y : ℝ)| / (N : ℝ)) *
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (y - z)) ^ 2)
        ≤ (N : ℝ) * (Real.exp (-b * |(z : ℝ)| / (N : ℝ)) *
            Real.exp (b * |((y - z : ℤ) : ℝ)| / (N : ℝ)) *
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (y - z)) ^ 2) := by
          gcongr
      _ = _ := by ring
  have hsum_w : Summable fun w : ℤ ↦
      (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - w) ^ 2 *
        Real.exp (b * |(w : ℝ)| / (N : ℝ))) := by
    simpa [mul_div_assoc, div_mul_eq_mul_div] using
      (summable_discreteHeatKernel_sq_mul_exp_abs α ((N : ℝ) ^ 2 * r) (b / (N : ℝ)) 0).mul_left
        (N : ℝ)
  have hsum_r : Summable fun y : ℤ ↦
      Real.exp (-b * |(z : ℝ)| / (N : ℝ)) *
        ((N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (y - z)) ^ 2 *
          Real.exp (b * |((y - z : ℤ) : ℝ)| / (N : ℝ)))) :=
    ((Equiv.subRight z).summable_iff.mpr hsum_w).mul_left _
  have hsum_l : Summable fun y : ℤ ↦
      (N : ℝ) * (Real.exp (-b * |(y : ℝ)| / (N : ℝ)) *
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (y - z) ^ 2) :=
    Summable.of_nonneg_of_le (fun y ↦ mul_nonneg hN_pos.le (mul_nonneg (Real.exp_pos _).le
      (sq_nonneg _))) hterm hsum_r
  have htsum := hsum_l.tsum_le_tsum hterm hsum_r
  rw [tsum_mul_left, tsum_mul_left,
    show (∑' y : ℤ, (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r)
          (0 - (y - z)) ^ 2 * Real.exp (b * |((y - z : ℤ) : ℝ)| / (N : ℝ)))) =
        ∑' w : ℤ, (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - w) ^ 2 *
          Real.exp (b * |(w : ℝ)| / (N : ℝ))) from
      (Equiv.subRight z).tsum_eq (fun w : ℤ ↦
        (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - w) ^ 2 *
          Real.exp (b * |(w : ℝ)| / (N : ℝ))))] at htsum
  rw [← tsum_mul_left] at hbase
  calc (N : ℝ) * (∑' y : ℤ, Real.exp (-b * |(y : ℝ)| / (N : ℝ)) *
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (y - z) ^ 2)
      ≤ Real.exp (-b * |(z : ℝ)| / (N : ℝ)) *
          (∑' w : ℤ, (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - w) ^ 2 *
            Real.exp (b * |(w : ℝ)| / (N : ℝ)))) := htsum
    _ ≤ Real.exp (-b * |(z : ℝ)| / (N : ℝ)) *
          (2 * √(2 / α) * Real.exp (α * b ^ 2 * Real.cosh (2 * b) * r) * (√r)⁻¹) :=
        mul_le_mul_of_nonneg_left hbase (Real.exp_pos _).le
    _ = 2 * √(2 / α) * Real.exp (α * b ^ 2 * Real.cosh (2 * b) * r) * (√r)⁻¹ *
          Real.exp (-b * |(z : ℝ)| / (N : ℝ)) := by ring

end UniformWeightedDiscreteHeat

section NarrowWedgeVolterraL2

lemma summable_exp_neg_abs_int' {c : ℝ} (hc : 0 < c) :
    Summable fun x : ℤ ↦ Real.exp (-c * |(x : ℝ)|) := by
  have hr : Summable fun n : ℕ ↦ (Real.exp (-c)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hr.congr fun n ↦ ?_, hr.congr fun n ↦ ?_⟩
  · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), ← Real.exp_nat_mul]; ring_nf
  · rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n),
      ← Real.exp_nat_mul]; ring_nf

lemma sq_add_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

lemma sq_intervalIntegral_le_sub_mul_integral_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hf2 : IntervalIntegrable (fun u ↦ f u ^ 2) volume a b) :
    (∫ u in a..b, f u) ^ 2 ≤ (b - a) * ∫ u in a..b, f u ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let L : ℝ := b - a
    have hL : 0 < L := sub_pos.mpr hlt
    let t : ℝ := (∫ u in a..b, f u) / L
    have h_int : IntervalIntegrable (fun u ↦ f u ^ 2 - 2 * t * f u + t ^ 2) volume a b :=
      (hf2.sub (hf.const_mul (2 * t))).add intervalIntegrable_const
    have h_nn : 0 ≤ ∫ u in a..b, (f u ^ 2 - 2 * t * f u + t ^ 2) :=
      intervalIntegral.integral_nonneg hab fun u _ ↦ by
        have hsq : f u ^ 2 - 2 * t * f u + t ^ 2 = (f u - t) ^ 2 := by ring
        rw [hsq]; exact sq_nonneg _
    rw [intervalIntegral.integral_add (hf2.sub (hf.const_mul (2 * t))) intervalIntegrable_const,
      intervalIntegral.integral_sub hf2 (hf.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h_nn
    have htL : t * L = ∫ u in a..b, f u := div_mul_cancel₀ _ hL.ne'
    have hsimp : - (2 * t * ∫ u in a..b, f u) + t ^ 2 * L = -((∫ u in a..b, f u) ^ 2 / L) := by
      dsimp only [t]; field_simp [hL.ne']; ring
    have h_le : (∫ u in a..b, f u) ^ 2 / L ≤ ∫ u in a..b, f u ^ 2 := by linarith
    exact ((div_le_iff₀ hL).mp h_le).trans_eq (mul_comm _ _)

lemma tsum_mul_abs_sq_le_tsum_mul_sq {a b : ℤ → ℝ}
    (ha_nn : ∀ y, 0 ≤ a y) (ha_sum : Summable a) (ha_le : (∑' y : ℤ, a y) ≤ 1)
    (hab : Summable (fun y : ℤ ↦ a y * |b y|))
    (hab2 : Summable (fun y : ℤ ↦ a y * b y ^ 2)) :
    (∑' y : ℤ, a y * |b y|) ^ 2 ≤ ∑' y : ℤ, a y * b y ^ 2 := by
  let S2 : ℝ := ∑' y : ℤ, a y * b y ^ 2
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun y ↦ mul_nonneg (ha_nn y) (sq_nonneg _)
  have hfin : ∀ s : Finset ℤ, ∑ y ∈ s, a y * |b y| ≤ √S2 := fun s ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun y ↦ √(a y)) (fun y ↦ √(a y) * |b y|)
    have h1 : ∑ y ∈ s, √(a y) * (√(a y) * |b y|) = ∑ y ∈ s, a y * |b y| := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (ha_nn y)]
    have h2 : ∑ y ∈ s, √(a y) ^ 2 = ∑ y ∈ s, a y :=
      Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt (ha_nn y)
    have h3 : ∑ y ∈ s, (√(a y) * |b y|) ^ 2 = ∑ y ∈ s, a y * b y ^ 2 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (ha_nn y), sq_abs]
    rw [h1, h2, h3] at hcs
    have h_a_le : ∑ y ∈ s, a y ≤ 1 := (ha_sum.sum_le_tsum s fun y _ ↦ ha_nn y).trans ha_le
    have h_b_le : ∑ y ∈ s, a y * b y ^ 2 ≤ S2 :=
      hab2.sum_le_tsum s fun y _ ↦ mul_nonneg (ha_nn y) (sq_nonneg _)
    have h_a_nn : 0 ≤ ∑ y ∈ s, a y := Finset.sum_nonneg fun y _ ↦ ha_nn y
    have h_b_nn : 0 ≤ ∑ y ∈ s, a y * b y ^ 2 :=
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (ha_nn y) (sq_nonneg _)
    have hsq : (∑ y ∈ s, a y * |b y|) ^ 2 ≤ S2 :=
      hcs.trans (by
        calc (∑ y ∈ s, a y) * ∑ y ∈ s, a y * b y ^ 2
            ≤ 1 * S2 := mul_le_mul h_a_le h_b_le h_b_nn zero_le_one
          _ = S2 := one_mul S2)
    exact Real.le_sqrt_of_sq_le hsq
  have htsum_le : ∑' y : ℤ, a y * |b y| ≤ √S2 :=
    le_of_tendsto hab.hasSum (Eventually.of_forall hfin)
  have htsum_nn : 0 ≤ ∑' y : ℤ, a y * |b y| :=
    tsum_nonneg fun y ↦ mul_nonneg (ha_nn y) (abs_nonneg _)
  calc (∑' y : ℤ, a y * |b y|) ^ 2
      ≤ (√S2) ^ 2 := pow_le_pow_left₀ htsum_nn htsum_le 2
    _ = S2 := Real.sq_sqrt hS2_nn

lemma narrowWedge_Q_props {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [SFinite μ]
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {κ₁ C₁ : ℝ} (_hκ₁ : 0 ≤ κ₁) (hC₁ : 0 ≤ C₁)
    (hZ_int : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2) μ)
    (hZ_bd : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂μ ≤
        C₁ * (s + ((N : ℝ) ^ 2)⁻¹)⁻¹ * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ))) :
    let β : ℝ := 2 * κ₁ + 1
    let Q : ℝ → ℝ := fun s ↦ (N : ℝ)⁻¹ * ∑' x : ℤ,
      Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ
    (∀ s ∈ Icc (0 : ℝ) T, Summable fun x : ℤ ↦
      Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ) ∧
    (∀ s ∈ Icc (0 : ℝ) T, 0 ≤ Q s ∧
      Q s ≤ C₁ * (N : ℝ) * ∑' x : ℤ, Real.exp (-|(x : ℝ)| / (N : ℝ))) ∧
    AEStronglyMeasurable (fun s : ℝ ↦ √s * Q s) (volume.restrict (Ioc 0 T)) := by
  intro β Q
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTN_nn : 0 ≤ (N : ℝ) ^ 2 * T := mul_nonneg (sq_nonneg _) hT.le
  have hsum_exp : Summable fun x : ℤ ↦ Real.exp (-|(x : ℝ)| / (N : ℝ)) :=
    (summable_exp_neg_abs_int' (inv_pos.mpr hN_pos)).congr fun x ↦ by congr 1; ring
  have hsumm : ∀ s ∈ Icc (0 : ℝ) T, Summable fun x : ℤ ↦
      Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ :=
    fun s hs ↦ by
      have hterm : ∀ x : ℤ, Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
          ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ ≤
          (C₁ * (N : ℝ) ^ 2) * Real.exp (-|(x : ℝ)| / (N : ℝ)) := fun x ↦ by
        have hs_inv : (s + ((N : ℝ) ^ 2)⁻¹)⁻¹ ≤ (N : ℝ) ^ 2 := by
          rw [inv_le_iff_one_le_mul₀
            (add_pos_of_nonneg_of_pos hs.1 (inv_pos.mpr (sq_pos_of_pos hN_pos)))]
          have h0 : ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
          nlinarith [hs.1, sq_nonneg (N : ℝ)]
        have hbd_x := hZ_bd s hs x
        simp_rw [sq_abs] at hbd_x
        have hexp : Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
            (C₁ * (s + ((N : ℝ) ^ 2)⁻¹)⁻¹ * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ))) ≤
            (C₁ * (N : ℝ) ^ 2) * Real.exp (-|(x : ℝ)| / (N : ℝ)) := by
          have hexp_eq : Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
              Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)) = Real.exp (-|(x : ℝ)| / (N : ℝ)) := by
            rw [← Real.exp_add]; congr 1; dsimp only [β]; ring
          calc Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
                (C₁ * (s + ((N : ℝ) ^ 2)⁻¹)⁻¹ * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)))
              = (C₁ * (s + ((N : ℝ) ^ 2)⁻¹)⁻¹) * Real.exp (-|(x : ℝ)| / (N : ℝ)) := by
                  rw [← hexp_eq]; ring
            _ ≤ (C₁ * (N : ℝ) ^ 2) * Real.exp (-|(x : ℝ)| / (N : ℝ)) := by
                  gcongr
        exact (mul_le_mul_of_nonneg_left hbd_x (Real.exp_pos _).le).trans hexp
      exact Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (Real.exp_pos _).le
        (integral_nonneg fun _ ↦ sq_nonneg _)) hterm (hsum_exp.mul_left _)
  refine ⟨hsumm, fun s hs ↦ ?_, ?_⟩
  · refine ⟨mul_nonneg (inv_nonneg.mpr hN_pos.le) (tsum_nonneg fun _ ↦
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)), ?_⟩
    have htsum : ∑' x : ℤ, Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
        ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ ≤
        ∑' x : ℤ, (C₁ * (N : ℝ) ^ 2) * Real.exp (-|(x : ℝ)| / (N : ℝ)) := by
      refine (hsumm s hs).tsum_le_tsum (fun x ↦ ?_) (hsum_exp.mul_left _)
      have hs_inv : (s + ((N : ℝ) ^ 2)⁻¹)⁻¹ ≤ (N : ℝ) ^ 2 := by
        rw [inv_le_iff_one_le_mul₀
          (add_pos_of_nonneg_of_pos hs.1 (inv_pos.mpr (sq_pos_of_pos hN_pos)))]
        have h0 : ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
        nlinarith [hs.1, sq_nonneg (N : ℝ)]
      have hbd_x := hZ_bd s hs x
      simp_rw [sq_abs] at hbd_x
      have hexp_eq : Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
          Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ)) = Real.exp (-|(x : ℝ)| / (N : ℝ)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [β]; ring
      calc Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ
          ≤ Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
              (C₁ * (s + ((N : ℝ) ^ 2)⁻¹)⁻¹ * Real.exp (2 * κ₁ * |(x : ℝ)| / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hbd_x (Real.exp_pos _).le
        _ = (C₁ * (s + ((N : ℝ) ^ 2)⁻¹)⁻¹) * Real.exp (-|(x : ℝ)| / (N : ℝ)) := by
            rw [← hexp_eq]; ring
        _ ≤ (C₁ * (N : ℝ) ^ 2) * Real.exp (-|(x : ℝ)| / (N : ℝ)) := by gcongr
    rw [tsum_mul_left] at htsum
    calc Q s
        ≤ (N : ℝ)⁻¹ * (C₁ * (N : ℝ) ^ 2 * ∑' x : ℤ, Real.exp (-|(x : ℝ)| / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left htsum (inv_nonneg.mpr hN_pos.le)
      _ = C₁ * (N : ℝ) * ∑' x : ℤ, Real.exp (-|(x : ℝ)| / (N : ℝ)) := by
          have hne : (N : ℝ) ≠ 0 := hN_pos.ne'
          field_simp [hne]
  · have hjm : ∀ x : ℤ, Measurable (fun p : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) × Ω ↦
        Z' p.1.1 x p.2) := fun x ↦
      jointMeasurable_Z'_of_upgraded hU hTN_nn le_rfl le_rfl x
    have hf_meas : ∀ x : ℤ, Measurable fun s : Icc (0 : ℝ) T ↦
        (∫⁻ om, ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * s.1) x om ^ 2) ∂μ).toReal := fun x ↦ by
      have hmap : Continuous (fun s : Icc (0 : ℝ) T ↦
          (⟨(N : ℝ) ^ 2 * s.1, mul_nonneg (sq_nonneg _) s.2.1,
            mul_le_mul_of_nonneg_left s.2.2 (sq_nonneg _)⟩ : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T))) :=
        Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
      have hm_prod : Measurable (fun p : Icc (0 : ℝ) T × Ω ↦
          ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * p.1.1) x p.2 ^ 2)) :=
        ENNReal.measurable_ofReal.comp
          (((hjm x).comp (hmap.measurable.prodMap measurable_id)).pow_const 2)
      exact hm_prod.lintegral_prod_right'.ennreal_toReal
    let clamp0T : ℝ → Icc (0 : ℝ) T := fun s ↦
      ⟨min T (max 0 s), le_min hT.le (le_max_left 0 s), min_le_left T _⟩
    have hclamp0T : Measurable clamp0T :=
      (((continuous_const (y := T)).min ((continuous_const (y := (0 : ℝ))).max
        continuous_id)).subtype_mk
        (fun s ↦ ⟨le_min hT.le (le_max_left 0 s), min_le_left T _⟩)).measurable
    let Sbox : ℕ → ℝ → ℝ := fun L ↦ (Icc (0 : ℝ) T).indicator fun s ↦
      (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
          (∫⁻ om, ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * (clamp0T s).1) x om ^ 2) ∂μ).toReal
    have hSbox_m : ∀ L : ℕ, Measurable (Sbox L) := fun L ↦
      (measurable_const.mul (Finset.measurable_sum _ fun x _ ↦
        measurable_const.mul ((hf_meas x).comp hclamp0T))).indicator measurableSet_Icc
    have hpt : ∀ s ∈ Ioc (0 : ℝ) T, Tendsto (fun L : ℕ ↦ √s * Sbox L s) atTop (𝓝 (√s * Q s)) :=
      fun s hs ↦ by
        have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
        have hclamp_eq : (clamp0T s).1 = s := by
          simp [clamp0T, max_eq_right hsIcc.1, min_eq_right hsIcc.2]
        have hSbox_eq : ∀ L : ℕ, Sbox L s = (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
            Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) x om ^ 2 ∂μ :=
          fun L ↦ by
            dsimp only [Sbox]
            rw [Set.indicator_of_mem hsIcc, hclamp_eq]
            congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
            congr 1
            have hint := hZ_int s hsIcc x
            simp_rw [sq_abs] at hint
            rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
              ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
        simp_rw [hSbox_eq]
        refine tendsto_const_nhds.mul (tendsto_const_nhds.mul ?_)
        refine (hsumm s hsIcc).hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun t ↦ ?_)
        refine ⟨t.sup Int.natAbs, fun L hL y hy ↦ DiscreteHeat.mem_latticeBox_of_le ?_⟩
        have h1 : y.natAbs ≤ L := (Finset.le_sup hy).trans hL
        have h2 : (|y| : ℤ) = (y.natAbs : ℤ) := Int.abs_eq_natAbs y
        omega
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun L s ↦ √s * Sbox L s)
      (fun L ↦ ((Real.continuous_sqrt.measurable.mul (hSbox_m L)).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hpt s hs

lemma measurable_intervalIntegral_of_jointMeasurable {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {a b : ℝ} (hab : a ≤ b) {f : ℝ → Ω → ℝ}
    (hf_m : Measurable (fun p : Icc a b × Ω ↦ f p.1.1 p.2)) :
    Measurable (fun om ↦ ∫ u in a..b, f u om) := by
  let clamp : Ω × ℝ → Icc a b × Ω := fun p ↦
    (⟨min b (max a p.2), le_min hab (le_max_left a p.2), min_le_left b _⟩, p.1)
  have hclamp : Measurable clamp :=
    ((((continuous_const (y := b)).min ((continuous_const (y := a)).max continuous_id)).subtype_mk
      (fun u ↦ ⟨le_min hab (le_max_left a u), min_le_left b _⟩)).measurable.comp
      measurable_snd).prodMk measurable_fst
  have hg_m : Measurable (fun p : Ω × ℝ ↦ (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) p.2 *
      if p.2 ∈ Icc a b then f p.2 p.1 else 0) := by
    have heq : (fun p : Ω × ℝ ↦ (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) p.2 *
          if p.2 ∈ Icc a b then f p.2 p.1 else 0) =
        fun p : Ω × ℝ ↦ (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) p.2 *
          (univ ×ˢ Icc a b).indicator (fun p ↦ f (clamp p).1.1 (clamp p).2) p := by
      ext ⟨om, u⟩
      by_cases hu : u ∈ Icc a b
      · simp [hu, Set.indicator_of_mem, clamp, max_eq_right hu.1, min_eq_right hu.2]
      · simp [hu, Set.indicator_of_notMem]
    rw [heq]
    exact ((measurable_one.indicator measurableSet_Ioc).comp measurable_snd).mul
      ((hf_m.comp hclamp).indicator (MeasurableSet.univ.prod measurableSet_Icc))
  have heq_int : (fun om ↦ ∫ u in a..b, f u om) = fun om ↦ ∫ u,
      ((Ioc a b).indicator (fun _ ↦ (1 : ℝ)) u * if u ∈ Icc a b then f u om else 0) := by
    ext om
    rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ Ioc a b
    · simp only [Set.indicator_of_mem hu, one_mul, Ioc_subset_Icc_self hu, ↓reduceIte]
    · simp only [Set.indicator_of_notMem hu, zero_mul]
  rw [heq_int]
  exact (hg_m.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

private lemma isCadlag_restrict_Icc {c d a b : ℝ} (hsub : Icc a b ⊆ Icc c d) (f : ℝ → ℝ)
    (hf : IsCadlag (fun t : Icc c d ↦ f t.1)) :
    IsCadlag (fun t : Icc a b ↦ f t.1) := by
  let incl : Icc a b → Icc c d := fun t ↦ ⟨t.1, hsub t.2⟩
  have h_incl : Continuous incl := continuous_subtype_val.subtype_mk _
  exact
    { isRightContinuous := fun u ↦
        (hf.isRightContinuous (incl u)).comp h_incl.continuousWithinAt fun _ hv ↦ hv
      tendsto_nhdsLT := fun u ↦ by
        obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (incl u)
        exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
          ⟨h_incl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun _ hv ↦ hv⟩)⟩ }

private lemma isCadlag_const_mul {a b : ℝ} (c : ℝ) {f : Icc a b → ℝ} (hf : IsCadlag f) :
    IsCadlag (fun t : Icc a b ↦ c * f t) :=
  hf.continuous_comp (continuous_const.mul continuous_id)

private lemma isCadlag_finset_sum {a b : ℝ} {ι : Type*} (S : Finset ι)
    {f : ι → Icc a b → ℝ} (hf : ∀ i ∈ S, IsCadlag (f i)) :
    IsCadlag (fun t : Icc a b ↦ ∑ i ∈ S, f i t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (IsCadlag.const : IsCadlag (fun _ : Icc a b ↦ (0 : ℝ)))
  | @insert i S hi ih =>
    have h1 := hf i (Finset.mem_insert_self i S)
    have h2 := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    convert h1.add h2 using 1
    ext t
    simp [Finset.sum_insert hi]

lemma narrowWedge_noise_sum_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T r β : ℝ} (hα : 0 < α) (hT : 0 < T) (hr : r ∈ Ioc (0 : ℝ) T) (hβ : 0 ≤ β)
    {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCE : 0 ≤ C_E)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (hZ_int : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2) μ)
    (hZ_bd_N : ∃ β₀ < β, ∃ B ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) T, ∀ y : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) y om| ^ 2 ∂μ ≤ B * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ)))
    (hae_duhamel : ∀ᵐ om ∂μ, ∃ Cω : ℝ, 0 ≤ Cω ∧
      (∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
        |microscopicHeatMartingale α Z' D' τ y om| ≤
          Cω * Real.exp ((β / (N : ℝ) + 1) * |(y : ℝ)|)))
    (hQ_aesm : AEStronglyMeasurable (fun s : ℝ ↦ √s * ((N : ℝ)⁻¹ * ∑' y : ℤ,
      Real.exp (-β * |(y : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) y om ^ 2 ∂μ))
      (volume.restrict (Ioc 0 T))) :
    let M' := microscopicHeatMartingale α Z' D'
    let Noise_N : ℤ → Ω → ℝ := fun x om ↦
      (M' ((N : ℝ) ^ 2 * r) x om - M' 0 x om) +
      ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * r), ∑' y : ℤ,
        (α / 2) * DiscreteHeat.discreteLaplacian
          (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r - u)) (x - y) *
          (M' u y om - M' 0 y om)
    let C_cov : ℝ := lam ^ 2 + C_E * (2 * (R : ℝ) + 1)
    let A_noise : ℝ := C_cov * 2 * √(2 / α) * Real.exp (α * β ^ 2 * Real.cosh (2 * β) * T)
    let Q : ℝ → ℝ := fun s ↦ (N : ℝ)⁻¹ * ∑' y : ℤ,
      Real.exp (-β * |(y : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) y om ^ 2 ∂μ
    (∀ x : ℤ, AEMeasurable (Noise_N x) μ) ∧
      ∑' x : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (-β * |(x : ℝ)| / (N : ℝ))) *
          ∫⁻ om, ENNReal.ofReal (|Noise_N x om| ^ 2) ∂μ ≤
        ENNReal.ofReal (A_noise * ∫ s in Ioo (0 : ℝ) r, Q s * (√(r - s))⁻¹) := by
  intro M' Noise_N C_cov A_noise Q
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let τ : ℝ := (N : ℝ) ^ 2 * r
  have hτ_nn : 0 ≤ τ := mul_nonneg (sq_nonneg _) hr.1.le
  have hτ_TN : τ ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)
  let K_x : ℤ → ℝ → ℤ → ℝ := fun x u y ↦ DiscreteHeat.discreteHeatKernel α (τ - u) (x - y)
  let K'_x : ℤ → ℝ → ℤ → ℝ := fun x u y ↦
    -((α / 2) * DiscreteHeat.discreteLaplacian
      (DiscreteHeat.discreteHeatKernel α (τ - u)) (x - y))
  let M_shift : ℝ → ℤ → Ω → ℝ := fun u y om ↦ M' u y om - M' 0 y om
  let W_L : ℤ → ℕ → Ω → ℝ := fun x L om ↦
    DiscreteHeat.pathwiseKernelIntegral 0 τ (DiscreteHeat.latticeBox L)
      (K_x x) (K'_x x) (fun u y ↦ M_shift u y om)
  have h_deriv : ∀ (x y : ℤ) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) τ),
      HasDerivWithinAt (fun s ↦ K_x x s y) (K'_x x u y) (Icc 0 τ) u := fun x y u hu ↦
    DiscreteHeat.hasDerivWithinAt_discreteHeatKernel_sub hα hu (x - y)
  have h_cont : ∀ (x y : ℤ), ContinuousOn (fun u ↦ K'_x x u y) (Icc 0 τ) := fun x y ↦ by
    refine ContinuousOn.neg (ContinuousOn.const_mul ?_ (α / 2))
    refine (((DiscreteHeat.continuous_discreteLaplacian_discreteHeatFourier α
      (x - y)).comp ((continuous_const (y := τ)).sub continuous_id)).continuousOn).congr
        fun u hu ↦ ?_
    simp only [Function.comp_apply, Pi.sub_apply, id_eq]
    rw [show DiscreteHeat.discreteHeatKernel α (τ - u) =
        DiscreteHeat.discreteHeatFourier α (τ - u) from
      funext (DiscreteHeat.discreteHeatKernel_eq_discreteHeatFourier
        hα (sub_nonneg.mpr hu.2))]
  obtain ⟨β₀, hβ₀_lt, B_N, hB_N_nn, hZ_bd_N'⟩ := hZ_bd_N
  have hZ_bd_box : ∀ (S : Finset ℤ),
      (∀ u ∈ Icc (0 : ℝ) τ, ∀ y ∈ S, Integrable (fun om ↦ |Z' u y om| ^ 2) μ) ∧
      ∃ B ≥ (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) τ, ∀ y ∈ S, ∫ om, |Z' u y om| ^ 2 ∂μ ≤ B := by
    intro S
    refine ⟨fun u hu y _ ↦ ?_, ?_⟩
    · have hs : u / (N : ℝ) ^ 2 ∈ Icc (0 : ℝ) T :=
        ⟨div_nonneg hu.1 (sq_nonneg _), (div_le_iff₀ (sq_pos_of_pos hN_pos)).mpr
          (hu.2.trans (hτ_TN.trans_eq (mul_comm _ _)))⟩
      simpa [mul_div_cancel₀ _ (pow_ne_zero 2 hN_ne)] using hZ_int (u / (N : ℝ) ^ 2) hs y
    · rcases S.eq_empty_or_nonempty with rfl | hSne
      · exact ⟨0, le_rfl, fun _ _ y hy ↦ absurd hy (Finset.notMem_empty y)⟩
      · refine ⟨S.sup' hSne (fun y ↦ B_N * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))),
          le_trans (mul_nonneg hB_N_nn (Real.exp_pos _).le)
            (Finset.le_sup' (fun y : ℤ ↦ B_N * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ)))
              hSne.choose_spec),
          fun u hu y hy ↦ ?_⟩
        have hs : u / (N : ℝ) ^ 2 ∈ Icc (0 : ℝ) T :=
          ⟨div_nonneg hu.1 (sq_nonneg _), (div_le_iff₀ (sq_pos_of_pos hN_pos)).mpr
            (hu.2.trans (hτ_TN.trans_eq (mul_comm _ _)))⟩
        have hbd := hZ_bd_N' (u / (N : ℝ) ^ 2) hs y
        rw [mul_div_cancel₀ _ (pow_ne_zero 2 hN_ne)] at hbd
        exact hbd.trans (Finset.le_sup' (fun y : ℤ ↦ B_N * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))) hy)
  have hL2_box : ∀ (x : ℤ) (L : ℕ),
      Integrable (fun om ↦ |W_L x L om| ^ 2) μ ∧
      ∫ om, |W_L x L om| ^ 2 ∂μ ≤
        ∫ om, (∫ u in (0 : ℝ)..τ, C_cov * (N : ℝ)⁻¹ *
          ∑ y ∈ DiscreteHeat.latticeBox L, (K_x x u y * Z' u y om) ^ 2) ∂μ := fun x L ↦
    integral_pathwiseKernelIntegral_sq_le_of_upgraded hN hCE hU hτ_nn le_rfl hτ_TN
      (DiscreteHeat.latticeBox L) (K_x x) (K'_x x)
      (fun y _ u hu ↦ h_deriv x y u hu) (fun y _ ↦ h_cont x y) (hZ_bd_box _)
  have hae_tend : ∀ x : ℤ, ∀ᵐ om ∂μ, Tendsto (fun L ↦ W_L x L om) atTop (𝓝 (Noise_N x om)) :=
    fun x ↦ by
      filter_upwards [hae_duhamel] with om ⟨Cω, hCω, hM_bd⟩
      have hm_cad : ∀ y : ℤ, IsCadlag (fun t : Icc (0 : ℝ) τ ↦ M_shift t.1 y om) := fun y ↦
        (isCadlag_restrict_Icc (Icc_subset_Icc le_rfl hτ_TN) (fun t ↦ M' t y om)
          (hU.M'_cad om y)).sub IsCadlag.const
      have hm_bd : ∀ u ∈ Icc (0 : ℝ) τ, ∀ y : ℤ,
          |M_shift u y om - M_shift 0 y om| ≤
            (2 * Cω) * Real.exp ((β / (N : ℝ) + 1) * |(y : ℝ)|) :=
        fun u hu y ↦ by
          have h1 := hM_bd u ⟨hu.1, hu.2.trans hτ_TN⟩ y
          have h0 := hM_bd 0 ⟨le_rfl, mul_nonneg (sq_nonneg _) hT.le⟩ y
          calc |M_shift u y om - M_shift 0 y om|
              = |M' u y om - M' 0 y om| := by simp [M_shift]
            _ ≤ |M' u y om| + |M' 0 y om| := abs_sub _ _
            _ ≤ Cω * Real.exp ((β / (N : ℝ) + 1) * |(y : ℝ)|) +
                Cω * Real.exp ((β / (N : ℝ) + 1) * |(y : ℝ)|) := add_le_add h1 h0
            _ = _ := by ring
      simpa [W_L, M_shift, Noise_N, K_x, K'_x, τ, sub_self, sub_zero] using
        pathwiseKernelIntegral_tendsto_duhamel_noise hα hτ_nn (by positivity)
          (by positivity : 0 ≤ β / (N : ℝ) + 1) hm_cad hm_bd x
  have hM_jm : ∀ y : ℤ, Measurable (fun p : Icc (0 : ℝ) τ × Ω ↦ M' p.1.1 y p.2) := fun y ↦
    jointMeasurable_of_isCadlag_adapted hτ_nn
      (fun u hu ↦ (hU.M'_sm u ⟨hu.1, hu.2.trans hτ_TN⟩ y).measurable)
      (fun om ↦ isCadlag_restrict_Icc (Icc_subset_Icc le_rfl hτ_TN)
        (fun t ↦ M' t y om) (hU.M'_cad om y))
  have hW_m : ∀ (x : ℤ) (L : ℕ), Measurable (W_L x L) := fun x L ↦ by
    have hsum_eq : W_L x L = fun om ↦ ∑ y ∈ DiscreteHeat.latticeBox L,
        (K_x x τ y * M_shift τ y om - ∫ u in (0 : ℝ)..τ, K'_x x u y * M_shift u y om) := by
      ext om
      dsimp only [W_L]
      rw [DiscreteHeat.pathwiseKernelIntegral_def]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [M_shift]
    rw [hsum_eq]
    refine Finset.measurable_sum _ fun y _ ↦ ?_
    have hm1 : Measurable (fun om ↦ K_x x τ y * M_shift τ y om) :=
      measurable_const.mul (((hU.M'_sm τ ⟨hτ_nn, hτ_TN⟩ y).measurable.mono
        ((ℱ.ambientNullAugmentation μ).rightCont.le τ) le_rfl).sub
        ((hU.M'_sm 0 ⟨le_rfl, mul_nonneg (sq_nonneg _) hT.le⟩ y).measurable.mono
          ((ℱ.ambientNullAugmentation μ).rightCont.le 0) le_rfl))
    have hm2 : Measurable (fun om ↦ ∫ u in (0 : ℝ)..τ, K'_x x u y * M_shift u y om) := by
      refine measurable_intervalIntegral_of_jointMeasurable hτ_nn ?_
      have hK'_m : Measurable (fun p : Icc (0 : ℝ) τ × Ω ↦ K'_x x p.1.1 y) :=
        (continuousOn_iff_continuous_domRestrict.mp (h_cont x y)).measurable.comp measurable_fst
      have hM0_m : Measurable (fun p : Icc (0 : ℝ) τ × Ω ↦ M' 0 y p.2) :=
        ((hU.M'_sm 0 ⟨le_rfl, mul_nonneg (sq_nonneg _) hT.le⟩ y).measurable.mono
          ((ℱ.ambientNullAugmentation μ).rightCont.le 0) le_rfl).comp measurable_snd
      exact hK'_m.mul ((hM_jm y).sub hM0_m)
    exact hm1.sub hm2
  have hNoise_aem : ∀ x : ℤ, AEMeasurable (Noise_N x) μ := fun x ↦
    aemeasurable_of_tendsto_metrizable_ae' (fun L ↦ (hW_m x L).aemeasurable) (hae_tend x)
  refine ⟨hNoise_aem, ?_⟩
  have hC_cov_nn : 0 ≤ C_cov := by dsimp only [C_cov]; positivity
  have hK_jm : ∀ (x y : ℤ), Measurable (fun p : Icc (0 : ℝ) τ × Ω ↦ K_x x p.1.1 y) :=
    fun x y ↦
      (continuousOn_iff_continuous_domRestrict.mp (fun u hu ↦
        (h_deriv x y u hu).continuousWithinAt)).measurable.comp measurable_fst
  have hZ_jm : ∀ y : ℤ, Measurable (fun p : Icc (0 : ℝ) τ × Ω ↦ Z' p.1.1 y p.2) := fun y ↦
    jointMeasurable_Z'_of_upgraded hU hτ_nn le_rfl hτ_TN y
  have hZ_sq_int : ∀ (x : ℤ) (L : ℕ),
      Integrable (fun om ↦ ∫ u in (0 : ℝ)..τ, C_cov * (N : ℝ)⁻¹ *
        ∑ y ∈ DiscreteHeat.latticeBox L, (K_x x u y * Z' u y om) ^ 2) μ := fun x L ↦ by
    let f : ℝ → Ω → ℝ := fun u om ↦
      C_cov * (N : ℝ)⁻¹ * ∑ y ∈ DiscreteHeat.latticeBox L, (K_x x u y * Z' u y om) ^ 2
    have hf_jm : Measurable (fun p : Icc (0 : ℝ) τ × Ω ↦ f p.1.1 p.2) :=
      (Finset.measurable_sum _ fun y _ ↦
        ((hK_jm x y).mul (hZ_jm y)).pow_const 2).const_mul _
    have hf_cad : ∀ om, IsCadlag (fun u : Icc (0 : ℝ) τ ↦ f u.1 om) := fun om ↦ by
      dsimp only [f]
      refine isCadlag_const_mul _ (isCadlag_finset_sum _ fun y _ ↦ ?_)
      have hKc : ContinuousOn (fun u ↦ K_x x u y) (Icc 0 τ) := fun u hu ↦
        (h_deriv x y u hu).continuousWithinAt
      have hc1 : IsCadlag (fun u : Icc (0 : ℝ) τ ↦ K_x x u y) :=
        ⟨fun u ↦ (continuousOn_iff_continuous_domRestrict.mp hKc).continuousAt.continuousWithinAt,
          fun u ↦ ⟨K_x x u.1 y,
            (continuousOn_iff_continuous_domRestrict.mp hKc).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds⟩⟩
      exact (hc1.mul (isCadlag_restrict_Icc (Icc_subset_Icc le_rfl hτ_TN)
        (fun t ↦ Z' t y om) (hU.Z'_cad om y))).continuous_comp (continuous_pow 2)
    have hK_bd : ∀ y ∈ DiscreteHeat.latticeBox L, ∃ Ck ≥ (0 : ℝ),
        ∀ u ∈ Icc (0 : ℝ) τ, |K_x x u y| ≤ Ck := fun y _ ↦ by
      obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
        (fun u hu ↦ (h_deriv x y u hu).continuousWithinAt.abs)
      exact ⟨max M 0, le_max_right _ _, fun u hu ↦ (hM ⟨u, hu, rfl⟩).trans (le_max_left _ _)⟩
    have hZ_bd_box2 := hZ_bd_box (DiscreteHeat.latticeBox L)
    obtain ⟨B_box, hB_box_nn, hB_box⟩ := hZ_bd_box2.2
    have hK_max : ∃ CK ≥ (0 : ℝ), ∀ y ∈ DiscreteHeat.latticeBox L, ∀ u ∈ Icc (0 : ℝ) τ,
        |K_x x u y| ≤ CK := by
      choose Ck hCk0 hCk using hK_bd
      refine ⟨∑ y ∈ (DiscreteHeat.latticeBox L).attach, Ck y.1 y.2,
        Finset.sum_nonneg fun y _ ↦ hCk0 y.1 y.2,
        fun y hy u hu ↦ (hCk y hy u hu).trans ?_⟩
      exact Finset.single_le_sum
        (f := fun z : {z : ℤ // z ∈ DiscreteHeat.latticeBox L} ↦ Ck z.1 z.2)
        (fun z _ ↦ hCk0 z.1 z.2) (Finset.mem_attach _ ⟨y, hy⟩)
    obtain ⟨CK, hCK0, hCK⟩ := hK_max
    have h_term_int : ∀ u ∈ Icc (0 : ℝ) τ, ∀ y ∈ DiscreteHeat.latticeBox L,
        Integrable (fun om ↦ (K_x x u y * Z' u y om) ^ 2) μ := fun u hu y hy ↦ by
      have hmZ : Measurable (fun om ↦ (K_x x u y * Z' u y om) ^ 2) :=
        (((hU.Z'_sm u ⟨hu.1, hu.2.trans hτ_TN⟩ y).measurable.mono
          ((ℱ.ambientNullAugmentation μ).rightCont.le u) le_rfl).const_mul
            (K_x x u y)).pow_const 2
      refine ((hZ_bd_box2.1 u hu y hy).const_mul (CK ^ 2)).mono hmZ.aestronglyMeasurable
        (.of_forall fun om ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg CK) (sq_nonneg _)),
        mul_pow, ← sq_abs (K_x x u y), ← sq_abs (Z' u y om)]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
        rw [abs_of_nonneg hCK0, abs_abs]; exact hCK y hy u hu)) (sq_nonneg _)
    have hm_int := measurable_and_integral_intervalIntegral_abs_pow_le hτ_nn (q := 1) le_rfl
      (f := f) hf_jm hf_cad
      (fun u hu ↦ by
        have heq_f : (fun om ↦ |f u om| ^ 1) = f u := by
          ext om
          rw [pow_one, abs_of_nonneg (mul_nonneg (mul_nonneg hC_cov_nn (inv_nonneg.mpr hN_pos.le))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        rw [heq_f]
        exact (integrable_finsetSum _ fun y hy ↦ h_term_int u hu y hy).const_mul _)
      (hB_nn := by positivity)
      (B := C_cov * (N : ℝ)⁻¹ * (CK ^ 2 * ((DiscreteHeat.latticeBox L).card : ℝ) * B_box))
      (fun u hu ↦ by
        have heq_f : ∀ om, |f u om| ^ 1 = f u om := fun om ↦ by
          rw [pow_one, abs_of_nonneg (mul_nonneg (mul_nonneg hC_cov_nn (inv_nonneg.mpr hN_pos.le))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        simp_rw [heq_f, f, integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC_cov_nn (inv_nonneg.mpr hN_pos.le))
        rw [integral_finsetSum _ fun y hy ↦ h_term_int u hu y hy]
        calc ∑ y ∈ DiscreteHeat.latticeBox L, ∫ om, (K_x x u y * Z' u y om) ^ 2 ∂μ
            ≤ ∑ y ∈ DiscreteHeat.latticeBox L, CK ^ 2 * B_box :=
              Finset.sum_le_sum fun y hy ↦ by
                have heq : (fun om ↦ (K_x x u y * Z' u y om) ^ 2) =
                    fun om ↦ K_x x u y ^ 2 * |Z' u y om| ^ 2 := by
                  ext om; rw [mul_pow, sq_abs]
                rw [heq, integral_const_mul]
                exact mul_le_mul (sq_le_sq.mpr (by rw [abs_of_nonneg hCK0]; exact hCK y hy u hu))
                  (hB_box u hu y hy) (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
          _ = CK ^ 2 * ((DiscreteHeat.latticeBox L).card : ℝ) * B_box := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring)
    refine hm_int.2.1.congr (.of_forall fun om ↦ ?_)
    dsimp only; rw [pow_one]
    exact intervalIntegral.integral_congr_ae (by
      rw [uIoc_of_le hτ_nn]
      exact .of_forall fun u hu ↦ abs_of_nonneg (mul_nonneg
        (mul_nonneg hC_cov_nn (inv_nonneg.mpr hN_pos.le))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  let clamp : ℝ → Icc (0 : ℝ) τ := fun u ↦
    ⟨min τ (max 0 u), le_min hτ_nn (le_max_left 0 u), min_le_left τ _⟩
  have hclamp_m : Measurable clamp :=
    ((continuous_const (y := τ)).min ((continuous_const (y := (0 : ℝ))).max
      continuous_id)).subtype_mk _ |>.measurable
  let F : ℤ → ℤ → ℝ × Ω → ℝ≥0∞ := fun x y p ↦
    if p.1 ∈ Ioo (0 : ℝ) τ then
      ENNReal.ofReal (C_cov * (N : ℝ)⁻¹ * (K_x x (clamp p.1).1 y * Z' (clamp p.1).1 y p.2) ^ 2)
    else 0
  have hF_m : ∀ x y : ℤ, Measurable (F x y) := fun x y ↦ by
    refine Measurable.ite (measurableSet_Ioo.preimage measurable_fst) ?_ measurable_const
    have h1 : Measurable (fun p : ℝ × Ω ↦ K_x x (clamp p.1).1 y) :=
      (hK_jm x y).comp (hclamp_m.prodMap measurable_id)
    have h2 : Measurable (fun p : ℝ × Ω ↦ Z' (clamp p.1).1 y p.2) :=
      (hZ_jm y).comp (hclamp_m.prodMap measurable_id)
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul ((h1.mul h2).pow_const 2))
  have hNoise_le_F : ∀ x : ℤ,
      ∫⁻ om, ENNReal.ofReal (|Noise_N x om| ^ 2) ∂μ ≤
        ∫⁻ om, ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume ∂μ := fun x ↦ by
    have hae_lim : ∀ᵐ om ∂μ, ENNReal.ofReal (|Noise_N x om| ^ 2) =
        liminf (fun L ↦ ENNReal.ofReal (|W_L x L om| ^ 2)) atTop := by
      filter_upwards [hae_tend x] with om hom
      exact (((ENNReal.continuous_ofReal.comp (continuous_pow 2)).comp
        continuous_abs).continuousAt.tendsto.comp hom).liminf_eq.symm
    have hfatou : ∫⁻ om, ENNReal.ofReal (|Noise_N x om| ^ 2) ∂μ ≤
        liminf (fun L ↦ ∫⁻ om, ENNReal.ofReal (|W_L x L om| ^ 2) ∂μ) atTop := by
      rw [lintegral_congr_ae hae_lim]
      exact lintegral_liminf_le' fun L ↦
        (ENNReal.measurable_ofReal.comp
          ((continuous_abs.measurable.comp (hW_m x L)).pow_const 2)).aemeasurable
    refine hfatou.trans (liminf_le_of_frequently_le' (Eventually.of_forall fun L ↦ ?_).frequently)
    have h1 : ∫⁻ om, ENNReal.ofReal (|W_L x L om| ^ 2) ∂μ =
        ENNReal.ofReal (∫ om, |W_L x L om| ^ 2 ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hL2_box x L).1 (.of_forall fun _ ↦ sq_nonneg _)).symm
    have h2 : ENNReal.ofReal (∫ om, |W_L x L om| ^ 2 ∂μ) ≤
        ENNReal.ofReal (∫ om, (∫ u in (0 : ℝ)..τ, C_cov * (N : ℝ)⁻¹ *
          ∑ y ∈ DiscreteHeat.latticeBox L, (K_x x u y * Z' u y om) ^ 2) ∂μ) :=
      ENNReal.ofReal_le_ofReal (hL2_box x L).2
    have h3 : ENNReal.ofReal (∫ om, (∫ u in (0 : ℝ)..τ, C_cov * (N : ℝ)⁻¹ *
          ∑ y ∈ DiscreteHeat.latticeBox L, (K_x x u y * Z' u y om) ^ 2) ∂μ) =
        ∫⁻ om, ENNReal.ofReal (∫ u in (0 : ℝ)..τ, C_cov * (N : ℝ)⁻¹ *
          ∑ y ∈ DiscreteHeat.latticeBox L, (K_x x u y * Z' u y om) ^ 2) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal (hZ_sq_int x L)
        (.of_forall fun om ↦ intervalIntegral.integral_nonneg hτ_nn fun _ _ ↦ by positivity)
    rw [h1]; refine h2.trans (h3.le.trans (lintegral_mono fun om ↦ ?_))
    rw [intervalIntegral.integral_of_le hτ_nn, integral_Ioc_eq_integral_Ioo]
    by_cases hg : IntegrableOn (fun u ↦ C_cov * (N : ℝ)⁻¹ *
        ∑ y ∈ DiscreteHeat.latticeBox L, (K_x x u y * Z' u y om) ^ 2) (Ioo 0 τ) volume
    · rw [ofReal_integral_eq_lintegral_ofReal hg (.of_forall fun _ ↦ by positivity),
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun u ↦ ?_
      by_cases hu : u ∈ Ioo (0 : ℝ) τ
      · simp only [Set.indicator_of_mem hu]
        have hclamp_eq : (clamp u).1 = u := by
          simp [clamp, max_eq_right hu.1.le, min_eq_right hu.2.le]
        have hsum_eq : ENNReal.ofReal (C_cov * (N : ℝ)⁻¹ *
              ∑ y ∈ DiscreteHeat.latticeBox L, (K_x x u y * Z' u y om) ^ 2) =
            ∑ y ∈ DiscreteHeat.latticeBox L,
              ENNReal.ofReal (C_cov * (N : ℝ)⁻¹ * (K_x x u y * Z' u y om) ^ 2) := by
          rw [Finset.mul_sum]
          exact ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity
        rw [hsum_eq]
        refine (CompleteLattice.summable.sum_le_tsum _ (fun _ _ ↦ zero_le)).trans_eq ?_
        have hu' : 0 < u ∧ u < τ := hu
        congr 1; ext y; simp [F, hu', hclamp_eq]
      · simp [Set.indicator_of_notMem hu]
    · rw [integral_undef hg, ENNReal.ofReal_zero]; exact zero_le
  let w : ℤ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (-β * |(x : ℝ)| / (N : ℝ)))
  have hsum1 : ∑' x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (|Noise_N x om| ^ 2) ∂μ ≤
      ∑' x : ℤ, w x * ∫⁻ om, ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume ∂μ :=
    tsum_le_tsum fun x ↦ mul_le_mul_of_nonneg_left (hNoise_le_F x) zero_le
  have hswap : ∑' x : ℤ, w x * ∫⁻ om, ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume ∂μ =
      ∫⁻ u, ∑' y : ℤ, ∑' x : ℤ, w x * ∫⁻ om, F x y (u, om) ∂μ ∂volume := by
    have hm_x : ∀ x : ℤ, Measurable (fun om ↦ ∫⁻ u, w x * ∑' y : ℤ, F x y (u, om) ∂volume) :=
      fun x ↦ ((Measurable.tsum fun y ↦ hF_m x y).const_mul (w x)).lintegral_prod_left'
    have hm_tot : Measurable (fun p : Ω × ℝ ↦ ∑' x : ℤ, w x * ∑' y : ℤ, F x y (p.2, p.1)) :=
      Measurable.tsum fun x ↦
        (Measurable.tsum fun y ↦ (hF_m x y).comp measurable_swap).const_mul (w x)
    calc ∑' x : ℤ, w x * ∫⁻ om, ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume ∂μ
        = ∑' x : ℤ, ∫⁻ om, ∫⁻ u, w x * ∑' y : ℤ, F x y (u, om) ∂volume ∂μ := by
          refine tsum_congr fun x ↦ ?_
          rw [← lintegral_const_mul' (w x) _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun om ↦ ?_
          rw [← lintegral_const_mul' (w x) _ ENNReal.ofReal_ne_top]
      _ = ∫⁻ om, ∑' x : ℤ, ∫⁻ u, w x * ∑' y : ℤ, F x y (u, om) ∂volume ∂μ := by
          rw [← lintegral_tsum fun x ↦ (hm_x x).aemeasurable]
      _ = ∫⁻ om, ∫⁻ u, ∑' x : ℤ, w x * ∑' y : ℤ, F x y (u, om) ∂volume ∂μ := by
          refine lintegral_congr fun om ↦ ?_
          have hm_u : ∀ x : ℤ, Measurable (fun u ↦ w x * ∑' y : ℤ, F x y (u, om)) := fun x ↦
            measurable_const.mul (Measurable.tsum fun y ↦
              (hF_m x y).comp (measurable_id.prodMk measurable_const))
          rw [← lintegral_tsum fun x ↦ (hm_u x).aemeasurable]
      _ = ∫⁻ u, ∫⁻ om, ∑' x : ℤ, w x * ∑' y : ℤ, F x y (u, om) ∂μ ∂volume :=
          lintegral_lintegral_swap hm_tot.aemeasurable
      _ = ∫⁻ u, ∑' y : ℤ, ∑' x : ℤ, w x * ∫⁻ om, F x y (u, om) ∂μ ∂volume := by
          refine lintegral_congr fun u ↦ ?_
          have heq_om : (fun om ↦ ∑' x : ℤ, w x * ∑' y : ℤ, F x y (u, om)) =
              fun om ↦ ∑' y : ℤ, ∑' x : ℤ, w x * F x y (u, om) := by
            ext om
            simp_rw [← ENNReal.tsum_mul_left]
            exact tsum_comm
          have hm_yx : ∀ y x : ℤ, Measurable (fun om ↦ w x * F x y (u, om)) := fun y x ↦
            measurable_const.mul ((hF_m x y).comp (measurable_const.prodMk measurable_id))
          rw [heq_om, lintegral_tsum fun y ↦ (Measurable.tsum fun x ↦ hm_yx y x).aemeasurable]
          refine tsum_congr fun y ↦ ?_
          rw [lintegral_tsum fun x ↦ (hm_yx y x).aemeasurable]
          refine tsum_congr fun x ↦ ?_
          exact lintegral_const_mul' (w x) _ ENNReal.ofReal_ne_top
  have hsum_diff : Summable fun y : ℤ ↦ Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ)) := by
    have hc : 0 < (β - β₀) / (N : ℝ) := div_pos (sub_pos.mpr hβ₀_lt) hN_pos
    simpa [neg_div, mul_div_assoc, neg_mul] using
      (summable_exp_neg_abs_int' hc).congr fun y ↦ by congr 1; ring
  have hQ_summ : ∀ s ∈ Icc (0 : ℝ) T, Summable fun y : ℤ ↦
      Real.exp (-β * |(y : ℝ)| / (N : ℝ)) * ∫ om, Z' ((N : ℝ) ^ 2 * s) y om ^ 2 ∂μ :=
    fun s hs ↦ by
      refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (Real.exp_pos _).le
        (integral_nonneg fun _ ↦ sq_nonneg _)) (fun y ↦ ?_) (hsum_diff.mul_left B_N)
      have hbd := hZ_bd_N' s hs y
      simp_rw [sq_abs] at hbd
      have hexp : Real.exp (-β * |(y : ℝ)| / (N : ℝ)) *
            (B_N * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))) =
          B_N * Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ)) := by
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
      exact (mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le).trans_eq hexp
  have hQ_ub : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ Q s ∧
      Q s ≤ B_N * (N : ℝ)⁻¹ * ∑' y : ℤ, Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ)) :=
    fun s hs ↦ by
      refine ⟨mul_nonneg (inv_nonneg.mpr hN_pos.le) (tsum_nonneg fun _ ↦
        mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)), ?_⟩
      have hts := (hQ_summ s hs).tsum_le_tsum (fun y ↦ by
        have hbd := hZ_bd_N' s hs y
        simp_rw [sq_abs] at hbd
        have hexp : Real.exp (-β * |(y : ℝ)| / (N : ℝ)) *
              (B_N * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))) =
            B_N * Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ)) := by
          rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
        exact (mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le).trans_eq hexp)
        (hsum_diff.mul_left B_N)
      rw [tsum_mul_left] at hts
      exact (mul_le_mul_of_nonneg_left hts (inv_nonneg.mpr hN_pos.le)).trans_eq (by ring)
  have h_u_bd : ∀ u : ℝ,
      ∑' y : ℤ, ∑' x : ℤ, w x * ∫⁻ om, F x y (u, om) ∂μ ≤
        if u ∈ Ioo (0 : ℝ) τ then
          ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ *
            ENNReal.ofReal (A_noise * Q (u / (N : ℝ) ^ 2) * (√(r - u / (N : ℝ) ^ 2))⁻¹)
        else 0 := fun u ↦ by
    by_cases hu : u ∈ Ioo (0 : ℝ) τ
    · simp only [hu, ↓reduceIte]
      have hclamp_eq : (clamp u).1 = u := by
        simp [clamp, max_eq_right hu.1.le, min_eq_right hu.2.le]
      have hu_s : u / (N : ℝ) ^ 2 ∈ Icc (0 : ℝ) T :=
        ⟨div_nonneg hu.1.le (sq_nonneg _), (div_le_iff₀ (sq_pos_of_pos hN_pos)).mpr
          (hu.2.le.trans (hτ_TN.trans_eq (mul_comm _ _)))⟩
      have hr'_pos : 0 < r - u / (N : ℝ) ^ 2 := by
        rw [sub_pos, div_lt_iff₀ (sq_pos_of_pos hN_pos)]
        exact hu.2.trans_eq (mul_comm _ _)
      have hr'_le : r - u / (N : ℝ) ^ 2 ≤ T :=
        (sub_le_self r (div_nonneg hu.1.le (sq_nonneg _))).trans hr.2
      have h_om : ∀ x y : ℤ, ∫⁻ om, F x y (u, om) ∂μ =
          ENNReal.ofReal (C_cov * (N : ℝ)⁻¹ * K_x x u y ^ 2) *
            ENNReal.ofReal (∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) :=
        fun x y ↦ by
          have hint_Z : Integrable (fun om ↦ Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2) μ := by
            have hz := hZ_int (u / (N : ℝ) ^ 2) hu_s y
            simpa [sq_abs] using hz
          have heq_om : (fun om ↦ F x y (u, om)) = fun om ↦
              ENNReal.ofReal (C_cov * (N : ℝ)⁻¹ * K_x x u y ^ 2) *
                ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2) := by
            ext om
            have hu_eq : (N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2) = u :=
              mul_div_cancel₀ _ (pow_ne_zero 2 hN_ne)
            simp only [F, hu, ↓reduceIte, hclamp_eq, hu_eq]
            rw [mul_pow, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
          rw [heq_om, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← ofReal_integral_eq_lintegral_ofReal hint_Z (.of_forall fun _ ↦ sq_nonneg _)]
      have hK_tsum : ∀ y : ℤ, (N : ℝ) * ∑' x : ℤ, Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
            K_x x u y ^ 2 ≤
          2 * √(2 / α) * Real.exp (α * β ^ 2 * Real.cosh (2 * β) * T) *
            (√(r - u / (N : ℝ) ^ 2))⁻¹ * Real.exp (-β * |(y : ℝ)| / (N : ℝ)) := fun y ↦ by
        have hker := tsum_discreteHeatKernel_sq_mul_neg_exp_abs_rescaled_le hα hr'_pos hβ hN y
        have heq_τ : (N : ℝ) ^ 2 * (r - u / (N : ℝ) ^ 2) = τ - u := by
          dsimp only [τ]; field_simp [hN_ne]
        simp_rw [K_x, heq_τ] at hker ⊢
        refine hker.trans ?_
        gcongr
      have hK_summ : ∀ y : ℤ, Summable fun x : ℤ ↦
          Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * K_x x u y ^ 2 := fun y ↦ by
        have hτu : 0 ≤ τ - u := sub_nonneg.mpr hu.2.le
        have hker_sum : Summable fun x : ℤ ↦
            DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) :=
          ((Equiv.subRight y).summable_iff).mpr
            (DiscreteHeat.summable_discreteHeatKernel α (τ - u))
        refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
          (fun x ↦ ?_) hker_sum
        have h1 : Real.exp (-β * |(x : ℝ)| / (N : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (abs_nonneg _)) hN_pos.le)
        have h2 : K_x x u y ^ 2 ≤ K_x x u y := by
          have hk0 := DiscreteHeat.discreteHeatKernel_nonneg α (τ - u) (x - y)
          have hk1 : DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) ≤ 1 := by
            simpa [DiscreteHeat.tsum_discreteHeatKernel hα hτu] using
              (DiscreteHeat.summable_discreteHeatKernel α (τ - u)).le_tsum (x - y)
                fun z _ ↦ DiscreteHeat.discreteHeatKernel_nonneg α (τ - u) z
          nlinarith [hk0, hk1]
        calc Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * K_x x u y ^ 2
            ≤ 1 * K_x x u y := mul_le_mul h1 h2 (sq_nonneg _) zero_le_one
          _ = K_x x u y := one_mul _
      have hx_le : ∀ y : ℤ, ∑' x : ℤ, w x * ∫⁻ om, F x y (u, om) ∂μ ≤
          ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ *
            ENNReal.ofReal (A_noise * (√(r - u / (N : ℝ) ^ 2))⁻¹) *
            ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (-β * |(y : ℝ)| / (N : ℝ)) *
              ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) := fun y ↦ by
        simp_rw [h_om]
        have hrew : ∀ x : ℤ, w x * (ENNReal.ofReal (C_cov * (N : ℝ)⁻¹ * K_x x u y ^ 2) *
              ENNReal.ofReal (∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ)) =
            ENNReal.ofReal (C_cov * ((N : ℝ) ^ 2)⁻¹ * (Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
              K_x x u y ^ 2)) *
              ENNReal.ofReal (∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) :=
          fun x ↦ by
            rw [← mul_assoc]; congr 1
            dsimp only [w]
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
        simp_rw [hrew, ENNReal.tsum_mul_right]
        have hts_x : ∑' x : ℤ, ENNReal.ofReal (C_cov * ((N : ℝ) ^ 2)⁻¹ *
              (Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * K_x x u y ^ 2)) ≤
            ENNReal.ofReal (A_noise * ((N : ℝ) ^ 3)⁻¹ * (√(r - u / (N : ℝ) ^ 2))⁻¹ *
              Real.exp (-β * |(y : ℝ)| / (N : ℝ))) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ by positivity) ((hK_summ y).mul_left _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_left]
          have hk := hK_tsum y
          have hle : C_cov * ((N : ℝ) ^ 2)⁻¹ * ∑' x : ℤ, Real.exp (-β * |(x : ℝ)| / (N : ℝ)) *
              K_x x u y ^ 2 = C_cov * ((N : ℝ) ^ 3)⁻¹ * ((N : ℝ) * ∑' x : ℤ,
                Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * K_x x u y ^ 2) := by
            field_simp [hN_ne]
          rw [hle]
          calc C_cov * ((N : ℝ) ^ 3)⁻¹ * ((N : ℝ) * ∑' x : ℤ,
                  Real.exp (-β * |(x : ℝ)| / (N : ℝ)) * K_x x u y ^ 2)
              ≤ C_cov * ((N : ℝ) ^ 3)⁻¹ *
                  (2 * √(2 / α) * Real.exp (α * β ^ 2 * Real.cosh (2 * β) * T) *
                    (√(r - u / (N : ℝ) ^ 2))⁻¹ * Real.exp (-β * |(y : ℝ)| / (N : ℝ))) := by
                gcongr
            _ = A_noise * ((N : ℝ) ^ 3)⁻¹ * (√(r - u / (N : ℝ) ^ 2))⁻¹ *
                  Real.exp (-β * |(y : ℝ)| / (N : ℝ)) := by
                dsimp only [A_noise]; ring
        refine (mul_le_mul_of_nonneg_right hts_x zero_le).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      refine (tsum_le_tsum hx_le).trans_eq ?_
      rw [ENNReal.tsum_mul_left]
      have hts_y : ∑' y : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (-β * |(y : ℝ)| / (N : ℝ)) *
            ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) =
          ENNReal.ofReal (Q (u / (N : ℝ) ^ 2)) := by
        have heq_y : ∀ y : ℤ, (N : ℝ)⁻¹ * Real.exp (-β * |(y : ℝ)| / (N : ℝ)) *
              ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ =
            (N : ℝ)⁻¹ * (Real.exp (-β * |(y : ℝ)| / (N : ℝ)) *
              ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) := fun y ↦ mul_assoc _ _ _
        simp_rw [heq_y]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ by positivity)
          ((hQ_summ (u / (N : ℝ) ^ 2) hu_s).mul_left _), tsum_mul_left]
      rw [hts_y, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    · simp only [hu, ↓reduceIte]
      have hnot : ¬(0 < u ∧ u < τ) := hu
      have hzero : ∀ (y x : ℤ), ∫⁻ om, F x y (u, om) ∂μ = 0 := fun y x ↦ by
        simp [F, hnot]
      simp [hzero]
  refine hsum1.trans (hswap.le.trans ((lintegral_mono h_u_bd).trans ?_))
  have hQ_aesm_Ioo : AEStronglyMeasurable (fun s ↦ Q s * (√(r - s))⁻¹)
      (volume.restrict (Ioo 0 r)) := by
    have hsub : Ioo (0 : ℝ) r ⊆ Ioc 0 T := fun s hs ↦ ⟨hs.1, hs.2.le.trans hr.2⟩
    have h1 : AEStronglyMeasurable (fun s : ℝ ↦ √s * Q s) (volume.restrict (Ioo 0 r)) :=
      hQ_aesm.mono_set hsub
    have h2 : AEStronglyMeasurable (fun s : ℝ ↦ (√s)⁻¹ * (√s * Q s))
        (volume.restrict (Ioo 0 r)) :=
      (Real.continuous_sqrt.measurable.inv.aestronglyMeasurable).mul h1
    have h3 : AEStronglyMeasurable Q (volume.restrict (Ioo 0 r)) := by
      refine h2.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsq : √s ≠ 0 := (Real.sqrt_pos.mpr hs.1).ne'
      field_simp [hsq]
    exact h3.mul ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).measurable.inv
      |>.aestronglyMeasurable)
  let M_Q_bound : ℝ := B_N * (N : ℝ)⁻¹ * ∑' y : ℤ, Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ))
  have hQ_int : IntegrableOn (fun s ↦ Q s * (√(r - s))⁻¹) (Ioo 0 r) volume := by
    refine ((integrableOn_inv_sqrt_sub hr.1.le).const_mul M_Q_bound).mono' hQ_aesm_Ioo ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans hr.2⟩
    have hQ_bd := hQ_ub s hsIcc
    rw [Real.norm_of_nonneg (mul_nonneg hQ_bd.1 (inv_nonneg.mpr (Real.sqrt_nonneg _)))]
    exact mul_le_mul_of_nonneg_right hQ_bd.2 (inv_nonneg.mpr (Real.sqrt_nonneg _))
  let φ : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) r).indicator fun s ↦
    ENNReal.ofReal (A_noise * (Q s * (√(r - s))⁻¹))
  have hφ_aem : AEMeasurable φ volume := by
    refine (aemeasurable_indicator_iff measurableSet_Ioo).mpr ?_
    exact (hQ_aesm_Ioo.const_mul A_noise).aemeasurable.ennreal_ofReal
  have heq_φ : (fun u : ℝ ↦ if u ∈ Ioo (0 : ℝ) τ then
        ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ *
          ENNReal.ofReal (A_noise * Q (u / (N : ℝ) ^ 2) * (√(r - u / (N : ℝ) ^ 2))⁻¹)
      else 0) = fun u ↦ ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ * φ (u / (N : ℝ) ^ 2) := by
    ext u
    have hmem : u ∈ Ioo (0 : ℝ) τ ↔ u / (N : ℝ) ^ 2 ∈ Ioo (0 : ℝ) r := by
      simp only [mem_Ioo, τ, div_pos_iff_of_pos_right (sq_pos_of_pos hN_pos),
        div_lt_iff₀ (sq_pos_of_pos hN_pos), mul_comm r ((N : ℝ) ^ 2)]
    by_cases hu : u ∈ Ioo (0 : ℝ) τ
    · simp only [hu, ↓reduceIte, φ, Set.indicator_of_mem (hmem.mp hu), mul_assoc]
    · simp only [hu, ↓reduceIte, φ, Set.indicator_of_notMem (hmem.not.mp hu), mul_zero]
  rw [heq_φ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hc_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hsmul : volume = ENNReal.ofReal ((N : ℝ) ^ 2) •
      Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume := by
    simpa [abs_of_pos hc_pos] using (Real.smul_map_volume_mul_left hc_pos.ne').symm
  have hac_div : Measure.map (fun u : ℝ ↦ ((N : ℝ) ^ 2)⁻¹ * u) volume ≪ volume := by
    rw [Real.map_volume_mul_left (inv_ne_zero hc_pos.ne')]
    exact Measure.smul_absolutelyContinuous
  have hm_div : AEMeasurable (fun u ↦ φ (u / (N : ℝ) ^ 2)) volume := by
    have hqmp : MeasureTheory.QuasiMeasurePreserving
        (fun u : ℝ ↦ ((N : ℝ) ^ 2)⁻¹ * u) volume volume :=
      ⟨(measurable_const.mul measurable_id).aemeasurable, hac_div⟩
    convert hφ_aem.comp_quasiMeasurePreserving hqmp using 1
    ext u; simp [div_eq_inv_mul]
  have hmap_aem : AEMeasurable (fun u ↦ φ (u / (N : ℝ) ^ 2))
      (Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume) := by
    have hac_mul : Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume ≪ volume := by
      rw [Real.map_volume_mul_left hc_pos.ne']
      exact Measure.smul_absolutelyContinuous
    exact hm_div.mono_ac hac_mul
  refine le_of_eq ?_
  calc ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ * ∫⁻ u, φ (u / (N : ℝ) ^ 2) ∂volume
      = ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ * ∫⁻ u, φ (u / (N : ℝ) ^ 2) ∂(ENNReal.ofReal ((N : ℝ) ^ 2) •
          Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume) := by rw [← hsmul]
    _ = ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ * (ENNReal.ofReal ((N : ℝ) ^ 2) *
          ∫⁻ u, φ (u / (N : ℝ) ^ 2) ∂(Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume)) := by
        rw [lintegral_smul_measure]; simp only [smul_eq_mul]
    _ = (ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ * ENNReal.ofReal ((N : ℝ) ^ 2)) *
          ∫⁻ s, φ (((N : ℝ) ^ 2 * s) / (N : ℝ) ^ 2) ∂volume := by
        rw [mul_assoc, lintegral_map' hmap_aem (measurable_const.mul measurable_id).aemeasurable]
    _ = ∫⁻ s, φ s ∂volume := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
          ENNReal.ofReal_one, one_mul]
        refine lintegral_congr fun s ↦ ?_
        rw [mul_div_cancel_left₀ _ hc_pos.ne']
    _ = ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (A_noise * (Q s * (√(r - s))⁻¹)) ∂volume :=
        lintegral_indicator measurableSet_Ioo _
    _ = ENNReal.ofReal (A_noise * ∫ s in Ioo (0 : ℝ) r, Q s * (√(r - s))⁻¹) := by
        have hA_nn : 0 ≤ A_noise := by dsimp only [A_noise]; positivity
        rw [← ofReal_integral_eq_lintegral_ofReal (hQ_int.const_mul A_noise) ?_,
          integral_const_mul]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact mul_nonneg hA_nn (mul_nonneg (hQ_ub s ⟨hs.1.le, hs.2.le.trans hr.2⟩).1
          (inv_nonneg.mpr (Real.sqrt_nonneg _)))

end NarrowWedgeVolterraL2

/-- `microscopicCovErrorPairing` is invariant under negation of the test function. -/
@[simp] lemma microscopicCovErrorPairing_neg_test (N : ℕ) (φ : ℝ → ℝ) (e : ℤ → ℤ → ℝ) :
    microscopicCovErrorPairing N (-φ) e = microscopicCovErrorPairing N φ e := by
  simp only [microscopicCovErrorPairing_def, Pi.neg_apply, neg_mul_neg]

end ProbabilityTheory.MicroscopicLimit
