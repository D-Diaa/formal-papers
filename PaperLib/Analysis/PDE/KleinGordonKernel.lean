module

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# One-Dimensional Damped Klein–Gordon Green Kernel and Volterra Reduction

This module develops the real-variable analytical theory of the retarded Green kernel for the
one-dimensional damped Klein–Gordon operator `∂_t^2 + a ∂_t - ∂_x^2 + m^2` on `ℝ × ℝ`, together
with its characteristic coordinate geometry, space-time `L^2` shift regularity, and exact
Volterra–Duhamel reduction to the critically damped wave kernel (`m^2 = a^2 / 4`).

## Main declarations

* `MeasureTheory.besselZeroPowerSeries`: unified order-zero Bessel power series
  `Φ(z) = ∑' k : ℕ, z ^ k / (k !)^2`, smooth on `ℝ` with `z * Φ''(z) + Φ'(z) = Φ(z)`,
  `Φ(-r^2 / 4) = Real.besselJ 0 r`, and `Φ(r^2 / 4) = Real.besselI 0 r`.
* `MeasureTheory.dampedWaveCriticalKernel`: retarded fundamental solution
  `(1 / 2) * exp(-a * t / 2) * 1_{|x| < t}` for critical damping `m^2 = a^2 / 4`.
* `MeasureTheory.dampedKleinGordonKernel`: retarded fundamental solution for general damping `a`
  and mass parameter `m` on `ℝ × ℝ`.
* `MeasureTheory.waveCharCoords`, `MeasureTheory.waveCharCoordsInv`,
  `MeasureTheory.waveCharMeasurableEquiv`, `MeasureTheory.dampedWaveLightCone`:
  orthogonal characteristic coordinates on `ℝ × ℝ`, Lebesgue measure preservation, and backward
  light cones.
* `MeasureTheory.dampedKleinGordonL2ShiftConst`,
  `MeasureTheory.integral_sub_dampedKleinGordonKernel_sq_le`: quantitative space-time `L^2`
  shift regularity with explicit positive constant on compact time horizons `[0, T]`.
* `MeasureTheory.dampedKleinGordonKernel_eq_add_volterra`: exact Volterra–Duhamel identity
  relating `dampedKleinGordonKernel a m` to `dampedWaveCriticalKernel a`.
-/

public section

open scoped ENNReal ContDiff

namespace MeasureTheory

/-! ### Order-zero Bessel power series and differential equation -/

/-- The unified order-zero Bessel and modified-Bessel power series
`Φ(z) = ∑' k : ℕ, z ^ k / (k !)^2` on `ℝ`. -/
noncomputable def besselZeroPowerSeries (z : ℝ) : ℝ :=
  ∑' k : ℕ, z ^ k / ((Nat.factorial k : ℝ) ^ 2)

theorem besselZeroPowerSeries_def :
    besselZeroPowerSeries = fun z : ℝ ↦ ∑' k : ℕ, z ^ k / ((Nat.factorial k : ℝ) ^ 2) := by
  rfl

theorem besselZeroPowerSeries_apply (z : ℝ) :
    besselZeroPowerSeries z = ∑' k : ℕ, z ^ k / ((Nat.factorial k : ℝ) ^ 2) := by
  rfl

private noncomputable def besselZeroAux (n : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, z ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + n) : ℝ))

private lemma besselZeroAux_zero_eq (z : ℝ) : besselZeroAux 0 z = besselZeroPowerSeries z := by
  simp only [besselZeroAux, besselZeroPowerSeries, add_zero, sq]

private lemma norm_besselZeroAux_term_le (n k : ℕ) (z : ℝ) :
    ‖z ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + n) : ℝ))‖ ≤
      |z| ^ k / (Nat.factorial k : ℝ) := by
  rw [Real.norm_eq_abs, abs_div, abs_pow]
  have hk0 : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hkn1 : (1 : ℝ) ≤ (Nat.factorial (k + n) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (k + n))
  rw [abs_of_pos (mul_pos hk0 (by linarith))]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg z) k) hk0
    (le_mul_of_one_le_right hk0.le hkn1)

private lemma hasSum_exp_abs (r : ℝ) :
    HasSum (fun k : ℕ ↦ r ^ k / (Nat.factorial k : ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa [div_eq_inv_mul] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) r

private lemma summable_besselZeroAux_term (n : ℕ) (z : ℝ) :
    Summable (fun k : ℕ ↦ z ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + n) : ℝ))) :=
  Summable.of_norm_bounded (hasSum_exp_abs |z|).summable (norm_besselZeroAux_term_le n · z)

private lemma hasSum_besselZeroAux (n : ℕ) (z : ℝ) :
    HasSum (fun k : ℕ ↦ z ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + n) : ℝ)))
      (besselZeroAux n z) :=
  (summable_besselZeroAux_term n z).hasSum

/-- The series `∑_{k ≥ 0} z^k / (k !)^2` converges to `besselZeroPowerSeries z` for all `z : ℝ`. -/
theorem hasSum_besselZeroPowerSeries (z : ℝ) :
    HasSum (fun k : ℕ ↦ z ^ k / ((Nat.factorial k : ℝ) ^ 2)) (besselZeroPowerSeries z) := by
  simpa only [add_zero, sq, besselZeroAux_zero_eq] using hasSum_besselZeroAux 0 z

private lemma besselZeroAux_at_zero (n : ℕ) : besselZeroAux n 0 = 1 / (Nat.factorial n : ℝ) := by
  rw [besselZeroAux, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

@[simp, grind =]
theorem besselZeroPowerSeries_zero : besselZeroPowerSeries 0 = 1 := by
  rw [← besselZeroAux_zero_eq, besselZeroAux_at_zero]; simp

private lemma abs_besselZeroAux_le_exp (n : ℕ) (z : ℝ) : |besselZeroAux n z| ≤ Real.exp |z| := by
  rw [← Real.norm_eq_abs, besselZeroAux]
  exact (norm_tsum_le_tsum_norm (summable_besselZeroAux_term n z).norm).trans
    ((Summable.tsum_le_tsum (norm_besselZeroAux_term_le n · z)
      (summable_besselZeroAux_term n z).norm (hasSum_exp_abs |z|).summable).trans
      (le_of_eq (hasSum_exp_abs |z|).tsum_eq))

/-- Exponential growth bound `|Φ(z)| ≤ exp |z|` for the order-zero Bessel power series. -/
theorem abs_besselZeroPowerSeries_le_exp (z : ℝ) :
    |besselZeroPowerSeries z| ≤ Real.exp |z| := by
  rw [← besselZeroAux_zero_eq]; exact abs_besselZeroAux_le_exp 0 z

private lemma hasDerivAt_besselZeroAux_term (n k : ℕ) (y : ℝ) :
    HasDerivAt (fun w : ℝ ↦ w ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + n) : ℝ)))
      (match k with
        | 0 => 0
        | m + 1 => y ^ m / ((Nat.factorial m : ℝ) * (Nat.factorial (m + (n + 1)) : ℝ))) y := by
  cases k with
  | zero =>
    simpa using hasDerivAt_const y (1 / ((Nat.factorial 0 : ℝ) * (Nat.factorial n : ℝ)))
  | succ m =>
    have hpow : HasDerivAt (fun w : ℝ ↦ w ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * y ^ m) y := by
      simpa using hasDerivAt_pow (m + 1) y
    refine (hpow.div_const
      ((Nat.factorial (m + 1) : ℝ) * (Nat.factorial (m + 1 + n) : ℝ))).congr_deriv ?_
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, show m + 1 + n = m + (n + 1) by omega]
    push_cast
    field_simp [hm_ne]

private lemma hasDerivAt_besselZeroAux (n : ℕ) (z : ℝ) :
    HasDerivAt (besselZeroAux n) (besselZeroAux (n + 1) z) z := by
  let R : ℝ := |z| + 1
  let g' : ℕ → ℝ → ℝ := fun k y ↦ match k with
    | 0 => 0
    | m + 1 => y ^ m / ((Nat.factorial m : ℝ) * (Nat.factorial (m + (n + 1)) : ℝ))
  let u : ℕ → ℝ := fun k ↦ match k with | 0 => 0 | m + 1 => R ^ m / (Nat.factorial m : ℝ)
  have hu : Summable u := (summable_nat_add_iff 1).mp (hasSum_exp_abs R).summable
  have hg' : ∀ k y, y ∈ Metric.ball (0 : ℝ) R → ‖g' k y‖ ≤ u k := by
    rintro (_ | m) y hy
    · simp [g', u]
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      exact (norm_besselZeroAux_term_le (n + 1) m y).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) hy.le m)
          (Nat.cast_nonneg _))
  have hz_mem : z ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected
    (fun k y _ ↦ hasDerivAt_besselZeroAux_term n k y) hg'
    (Metric.mem_ball_self (by positivity : 0 < R)) (summable_besselZeroAux_term n 0) hz_mem
  have hsum : HasSum (fun k : ℕ ↦ g' k z) (besselZeroAux (n + 1) z) := by
    rw [← hasSum_nat_add_iff' 1]; simpa [g'] using hasSum_besselZeroAux (n + 1) z
  rw [hsum.tsum_eq] at hd
  exact hd

private lemma deriv_besselZeroAux (n : ℕ) : deriv (besselZeroAux n) = besselZeroAux (n + 1) :=
  funext fun z ↦ (hasDerivAt_besselZeroAux n z).deriv

private lemma contDiff_besselZeroAux_nat (m : ℕ) :
    ∀ n : ℕ, ContDiff ℝ (m : ℕ∞ω) (besselZeroAux n) := by
  induction m with
  | zero =>
    intro n
    exact contDiff_zero.mpr
      (Differentiable.continuous fun z ↦ (hasDerivAt_besselZeroAux n z).differentiableAt)
  | succ m ih =>
    intro n
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun z ↦ (hasDerivAt_besselZeroAux n z).differentiableAt, by simp, ?_⟩
    rw [deriv_besselZeroAux]; exact ih (n + 1)

/-- The order-zero Bessel power series `besselZeroPowerSeries` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_besselZeroPowerSeries : ContDiff ℝ (⊤ : ℕ∞) besselZeroPowerSeries := by
  rw [show besselZeroPowerSeries = besselZeroAux 0 from
    funext fun z ↦ (besselZeroAux_zero_eq z).symm]
  exact contDiff_infty.mpr fun m ↦ contDiff_besselZeroAux_nat m 0

/-- Continuity of `besselZeroPowerSeries` on `ℝ`. -/
theorem continuous_besselZeroPowerSeries : Continuous besselZeroPowerSeries :=
  contDiff_besselZeroPowerSeries.continuous

/-- Differentiability of `besselZeroPowerSeries` on `ℝ`. -/
theorem differentiable_besselZeroPowerSeries : Differentiable ℝ besselZeroPowerSeries :=
  contDiff_besselZeroPowerSeries.differentiable (by simp)

private lemma deriv_besselZeroPowerSeries_eq_aux :
    deriv besselZeroPowerSeries = besselZeroAux 1 := by
  rw [show besselZeroPowerSeries = besselZeroAux 0 from
    funext fun z ↦ (besselZeroAux_zero_eq z).symm, deriv_besselZeroAux]

private lemma deriv_deriv_besselZeroPowerSeries_eq_aux :
    deriv (deriv besselZeroPowerSeries) = besselZeroAux 2 := by
  rw [deriv_besselZeroPowerSeries_eq_aux, deriv_besselZeroAux]

/-- Pointwise derivative witness for `besselZeroPowerSeries`. -/
theorem hasDerivAt_besselZeroPowerSeries (z : ℝ) :
    HasDerivAt besselZeroPowerSeries (deriv besselZeroPowerSeries z) z :=
  (differentiable_besselZeroPowerSeries z).hasDerivAt

/-- Pointwise derivative witness for `deriv besselZeroPowerSeries`. -/
theorem hasDerivAt_deriv_besselZeroPowerSeries (z : ℝ) :
    HasDerivAt (deriv besselZeroPowerSeries) (deriv (deriv besselZeroPowerSeries) z) z := by
  rw [deriv_besselZeroPowerSeries_eq_aux, deriv_besselZeroAux]
  exact hasDerivAt_besselZeroAux 1 z

/-- At the origin, `deriv besselZeroPowerSeries 0 = 1`. -/
@[simp, grind =]
theorem deriv_besselZeroPowerSeries_zero : deriv besselZeroPowerSeries 0 = 1 := by
  rw [deriv_besselZeroPowerSeries_eq_aux, besselZeroAux_at_zero]; simp

/-- Exponential bound `|Φ'(z)| ≤ exp |z|` for the derivative of `besselZeroPowerSeries`. -/
theorem abs_deriv_besselZeroPowerSeries_le_exp (z : ℝ) :
    |deriv besselZeroPowerSeries z| ≤ Real.exp |z| := by
  rw [deriv_besselZeroPowerSeries_eq_aux]; exact abs_besselZeroAux_le_exp 1 z

/-- Exact second-order differential equation `z * Φ''(z) + Φ'(z) = Φ(z)` satisfied on all of `ℝ`
by `besselZeroPowerSeries`. -/
theorem besselZeroPowerSeries_ode (z : ℝ) :
    z * deriv (deriv besselZeroPowerSeries) z + deriv besselZeroPowerSeries z =
      besselZeroPowerSeries z := by
  rw [deriv_deriv_besselZeroPowerSeries_eq_aux, deriv_besselZeroPowerSeries_eq_aux]
  have h1 := (hasSum_besselZeroAux 2 z).mul_left z
  have h2 := (hasSum_nat_add_iff' 1).mpr (hasSum_besselZeroAux 1 z)
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, zero_add,
    Nat.factorial_one, mul_one, div_one] at h2
  have hcomb := h1.add h2
  have h3 := (hasSum_nat_add_iff' 1).mpr (hasSum_besselZeroPowerSeries z)
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow,
    div_one] at h3
  have hterm :
      (fun k : ℕ ↦
          z * (z ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 2) : ℝ))) +
            z ^ (k + 1) / ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (k + 1 + 1) : ℝ))) =
        fun k : ℕ ↦ z ^ (k + 1) / ((Nat.factorial (k + 1) : ℝ) ^ 2) := by
    ext k
    have hk_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
    have hf1 : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hf2 :
        (Nat.factorial (k + 2) : ℝ) = ((k : ℝ) + 2) * (((k : ℝ) + 1) * (Nat.factorial k : ℝ)) := by
      rw [show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, hf1]
      push_cast; ring
    rw [show k + 1 + 1 = k + 2 by omega, pow_succ', hf1, hf2]
    field_simp [hk_ne, hk1_ne, hk2_ne]
    ring
  rw [hterm] at hcomb
  linarith [hcomb.unique h3]

/-- Global mean-value Lipschitz bound for `besselZeroPowerSeries` on `ℝ`. -/
theorem abs_besselZeroPowerSeries_sub_le (z₁ z₂ : ℝ) :
    |besselZeroPowerSeries z₁ - besselZeroPowerSeries z₂| ≤
      Real.exp (max |z₁| |z₂|) * |z₁ - z₂| := by
  let B : ℝ := max |z₁| |z₂|
  have hderiv : ∀ w ∈ Metric.closedBall (0 : ℝ) B,
      ‖deriv besselZeroPowerSeries w‖ ≤ Real.exp B := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hw
    rw [Real.norm_eq_abs]
    exact (abs_deriv_besselZeroPowerSeries_le_exp w).trans (Real.exp_le_exp.mpr hw)
  simpa only [Real.norm_eq_abs] using
    (convex_closedBall (0 : ℝ) B).norm_image_sub_le_of_norm_deriv_le
      (fun w _ ↦ differentiable_besselZeroPowerSeries w) hderiv
      (by simp [Metric.mem_closedBall, dist_zero_right, B])
      (by simp [Metric.mem_closedBall, dist_zero_right, B])

/-- First-order deviation bound `|Φ(z) - 1| ≤ |z| * exp |z|` near the origin. -/
theorem abs_besselZeroPowerSeries_sub_one_le (z : ℝ) :
    |besselZeroPowerSeries z - 1| ≤ |z| * Real.exp |z| := by
  have h := abs_besselZeroPowerSeries_sub_le z 0
  simp only [besselZeroPowerSeries_zero, abs_zero, max_eq_left (abs_nonneg z), sub_zero] at h
  linarith

/-- Compatibility with the Bessel function of the first kind `J_0`:
`Φ(-r^2 / 4) = Real.besselJ 0 r` for all `r : ℝ`. -/
theorem besselZeroPowerSeries_neg_sq_div_four (r : ℝ) :
    besselZeroPowerSeries (-(r ^ 2 / 4)) = Real.besselJ 0 r := by
  have hJ := Real.hasSum_besselJ_natCast 0 r
  simp only [Nat.cast_zero, add_zero] at hJ
  refine (hasSum_besselZeroPowerSeries (-(r ^ 2 / 4))).unique (hJ.congr_fun fun j ↦ ?_)
  rw [pow_mul, ← mul_pow, sq]; ring

/-- Compatibility with the modified Bessel function of the first kind `I_0`:
`Φ(r^2 / 4) = Real.besselI 0 r` for all `r : ℝ`. -/
theorem besselZeroPowerSeries_sq_div_four (r : ℝ) :
    besselZeroPowerSeries (r ^ 2 / 4) = Real.besselI 0 r := by
  have hI := Real.hasSum_besselI_natCast 0 r
  simp only [Nat.cast_zero, add_zero] at hI
  refine (hasSum_besselZeroPowerSeries (r ^ 2 / 4)).unique (hI.congr_fun fun j ↦ ?_)
  rw [pow_mul, sq]; ring

/-! ### Critical damped wave kernel and damped Klein–Gordon kernel -/

/-- Retarded Green kernel `(1 / 2) * exp(-a * t / 2) * 1_{|x| < t}` for the critically damped
one-dimensional wave operator `∂_t^2 + a ∂_t - ∂_x^2 + a^2 / 4`. -/
noncomputable def dampedWaveCriticalKernel (a t x : ℝ) : ℝ :=
  if |x| < t then (1 / 2 : ℝ) * Real.exp (-a * t / 2) else 0

theorem dampedWaveCriticalKernel_def :
    dampedWaveCriticalKernel =
      fun a t x : ℝ ↦ if |x| < t then (1 / 2 : ℝ) * Real.exp (-a * t / 2) else 0 := by rfl

theorem dampedWaveCriticalKernel_apply (a t x : ℝ) :
    dampedWaveCriticalKernel a t x =
      if |x| < t then (1 / 2 : ℝ) * Real.exp (-a * t / 2) else 0 := by rfl

theorem dampedWaveCriticalKernel_of_abs_lt (a : ℝ) {t x : ℝ} (h : |x| < t) :
    dampedWaveCriticalKernel a t x = (1 / 2 : ℝ) * Real.exp (-a * t / 2) :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

theorem dampedWaveCriticalKernel_of_le_abs (a : ℝ) {t x : ℝ} (h : t ≤ |x|) :
    dampedWaveCriticalKernel a t x = 0 :=
  ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)

theorem dampedWaveCriticalKernel_of_nonpos (a : ℝ) {t : ℝ} (ht : t ≤ 0) (x : ℝ) :
    dampedWaveCriticalKernel a t x = 0 :=
  dampedWaveCriticalKernel_of_le_abs a (ht.trans (abs_nonneg x))

@[simp, grind =]
theorem dampedWaveCriticalKernel_neg_space (a t x : ℝ) :
    dampedWaveCriticalKernel a t (-x) = dampedWaveCriticalKernel a t x := by
  simp only [dampedWaveCriticalKernel, abs_neg]

/-- Joint Borel measurability of `(t, x) ↦ dampedWaveCriticalKernel a t x` on `ℝ × ℝ`. -/
theorem measurable_dampedWaveCriticalKernel (a : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ dampedWaveCriticalKernel a p.1 p.2) :=
  Measurable.ite
    (measurableSet_lt (continuous_abs.comp continuous_snd).measurable continuous_fst.measurable)
    (Continuous.measurable (by fun_prop)) measurable_const

/-- Retarded Green kernel for the one-dimensional damped Klein–Gordon operator
`∂_t^2 + a ∂_t - ∂_x^2 + m^2` on `ℝ × ℝ`. -/
noncomputable def dampedKleinGordonKernel (a m t x : ℝ) : ℝ :=
  if |x| < t then
    (1 / 2 : ℝ) * Real.exp (-a * t / 2) *
      besselZeroPowerSeries (-((m ^ 2 - a ^ 2 / 4) * (t ^ 2 - x ^ 2)) / 4)
  else 0

theorem dampedKleinGordonKernel_def :
    dampedKleinGordonKernel = fun a m t x : ℝ ↦
      if |x| < t then
        (1 / 2 : ℝ) * Real.exp (-a * t / 2) *
          besselZeroPowerSeries (-((m ^ 2 - a ^ 2 / 4) * (t ^ 2 - x ^ 2)) / 4)
      else 0 := by rfl

theorem dampedKleinGordonKernel_apply (a m t x : ℝ) :
    dampedKleinGordonKernel a m t x =
      if |x| < t then
        (1 / 2 : ℝ) * Real.exp (-a * t / 2) *
          besselZeroPowerSeries (-((m ^ 2 - a ^ 2 / 4) * (t ^ 2 - x ^ 2)) / 4)
      else 0 := by rfl

theorem dampedKleinGordonKernel_of_abs_lt (a m : ℝ) {t x : ℝ} (h : |x| < t) :
    dampedKleinGordonKernel a m t x =
      (1 / 2 : ℝ) * Real.exp (-a * t / 2) *
        besselZeroPowerSeries (-((m ^ 2 - a ^ 2 / 4) * (t ^ 2 - x ^ 2)) / 4) :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

theorem dampedKleinGordonKernel_of_le_abs (a m : ℝ) {t x : ℝ} (h : t ≤ |x|) :
    dampedKleinGordonKernel a m t x = 0 :=
  ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)

theorem dampedKleinGordonKernel_of_nonpos (a m : ℝ) {t : ℝ} (ht : t ≤ 0) (x : ℝ) :
    dampedKleinGordonKernel a m t x = 0 :=
  dampedKleinGordonKernel_of_le_abs a m (ht.trans (abs_nonneg x))

@[simp, grind =]
theorem dampedKleinGordonKernel_neg_space (a m t x : ℝ) :
    dampedKleinGordonKernel a m t (-x) = dampedKleinGordonKernel a m t x := by
  simp only [dampedKleinGordonKernel, abs_neg, neg_sq]

/-- At critical damping `m^2 = a^2 / 4`, `dampedKleinGordonKernel a m` collapses identically to
`dampedWaveCriticalKernel a`. -/
theorem dampedKleinGordonKernel_eq_critical_of_sq_eq {a m : ℝ} (h : m ^ 2 = a ^ 2 / 4)
    (t x : ℝ) :
    dampedKleinGordonKernel a m t x = dampedWaveCriticalKernel a t x := by
  simp only [dampedKleinGordonKernel, dampedWaveCriticalKernel, h, sub_self, zero_mul, neg_zero,
    zero_div, besselZeroPowerSeries_zero, mul_one]

@[simp, grind =]
theorem dampedKleinGordonKernel_zero_zero (t x : ℝ) :
    dampedKleinGordonKernel 0 0 t x = dampedWaveCriticalKernel 0 t x :=
  dampedKleinGordonKernel_eq_critical_of_sq_eq (by norm_num) t x

/-- Joint Borel measurability of `(t, x) ↦ dampedKleinGordonKernel a m t x` on `ℝ × ℝ`. -/
theorem measurable_dampedKleinGordonKernel (a m : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ dampedKleinGordonKernel a m p.1 p.2) := by
  refine Measurable.ite
    (measurableSet_lt (continuous_abs.comp continuous_snd).measurable continuous_fst.measurable)
    ?_ measurable_const
  exact (Continuous.mul (by fun_prop)
    (continuous_besselZeroPowerSeries.comp (by fun_prop))).measurable

/-! ### Characteristic coordinates and light-cone geometry -/

/-- Orthogonal characteristic coordinate map `(t, x) ↦ ((t - x) / √2, (t + x) / √2)` on `ℝ × ℝ`. -/
noncomputable def waveCharCoords (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 - p.2) / √2, (p.1 + p.2) / √2)

/-- Inverse orthogonal characteristic coordinate map
`(q₁, q₂) ↦ ((q₁ + q₂) / √2, (-q₁ + q₂) / √2)` on `ℝ × ℝ`. -/
noncomputable def waveCharCoordsInv (q : ℝ × ℝ) : ℝ × ℝ :=
  ((q.1 + q.2) / √2, (-q.1 + q.2) / √2)

theorem waveCharCoords_def :
    waveCharCoords = fun p : ℝ × ℝ ↦ ((p.1 - p.2) / √2, (p.1 + p.2) / √2) := by rfl

theorem waveCharCoordsInv_def :
    waveCharCoordsInv = fun q : ℝ × ℝ ↦ ((q.1 + q.2) / √2, (-q.1 + q.2) / √2) := by rfl

theorem waveCharCoords_apply (p : ℝ × ℝ) :
    waveCharCoords p = ((p.1 - p.2) / √2, (p.1 + p.2) / √2) := by rfl

theorem waveCharCoordsInv_apply (q : ℝ × ℝ) :
    waveCharCoordsInv q = ((q.1 + q.2) / √2, (-q.1 + q.2) / √2) := by rfl

@[simp, grind =]
theorem waveCharCoords_symm_apply (q : ℝ × ℝ) : waveCharCoords (waveCharCoordsInv q) = q := by
  have h2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  ext <;> simp only [waveCharCoords, waveCharCoordsInv] <;> field_simp [h2] <;> rw [hsq] <;> ring

@[simp, grind =]
theorem waveCharCoordsInv_symm_apply (p : ℝ × ℝ) : waveCharCoordsInv (waveCharCoords p) = p := by
  have h2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  ext <;> simp only [waveCharCoords, waveCharCoordsInv] <;> field_simp [h2] <;> rw [hsq] <;> ring

private lemma continuous_waveCharCoords : Continuous waveCharCoords := by
  unfold waveCharCoords; fun_prop

private lemma continuous_waveCharCoordsInv : Continuous waveCharCoordsInv := by
  unfold waveCharCoordsInv; fun_prop

/-- Characteristic coordinates as a measurable equivalence `(ℝ × ℝ) ≃ᵐ (ℝ × ℝ)`. -/
noncomputable def waveCharMeasurableEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun := waveCharCoords
  invFun := waveCharCoordsInv
  left_inv := waveCharCoordsInv_symm_apply
  right_inv := waveCharCoords_symm_apply
  measurable_toFun := continuous_waveCharCoords.measurable
  measurable_invFun := continuous_waveCharCoordsInv.measurable

@[simp, grind =]
theorem waveCharMeasurableEquiv_apply (p : ℝ × ℝ) :
    waveCharMeasurableEquiv p = waveCharCoords p := by rfl

@[simp, grind =]
theorem waveCharMeasurableEquiv_symm_apply (q : ℝ × ℝ) :
    waveCharMeasurableEquiv.symm q = waveCharCoordsInv q := by rfl

private noncomputable def waveCharLinearMap : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  ((1 / √2 : ℝ) • LinearMap.fst ℝ ℝ ℝ - (1 / √2 : ℝ) • LinearMap.snd ℝ ℝ ℝ).prod
    ((1 / √2 : ℝ) • LinearMap.fst ℝ ℝ ℝ + (1 / √2 : ℝ) • LinearMap.snd ℝ ℝ ℝ)

private noncomputable def waveCharInvLinearMap : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  ((1 / √2 : ℝ) • LinearMap.fst ℝ ℝ ℝ + (1 / √2 : ℝ) • LinearMap.snd ℝ ℝ ℝ).prod
    ((-1 / √2 : ℝ) • LinearMap.fst ℝ ℝ ℝ + (1 / √2 : ℝ) • LinearMap.snd ℝ ℝ ℝ)

private lemma det_waveCharLinearMap : LinearMap.det waveCharLinearMap = 1 := by
  rw [LinearMap.det_finTwoProd]
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have h2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  simp only [waveCharLinearMap, LinearMap.prod_apply, Function.prod, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    smul_eq_mul]
  field_simp [h2]; rw [hsq]; ring

private lemma det_waveCharInvLinearMap : LinearMap.det waveCharInvLinearMap = 1 := by
  rw [LinearMap.det_finTwoProd]
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have h2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  simp only [waveCharInvLinearMap, LinearMap.prod_apply, Function.prod, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
  field_simp [h2]; rw [hsq]; ring

/-- `waveCharCoords` preserves two-dimensional Lebesgue measure on `ℝ × ℝ`. -/
theorem measurePreserving_waveCharCoords :
    MeasurePreserving waveCharCoords (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
  have hcoe : (waveCharLinearMap : (ℝ × ℝ) → (ℝ × ℝ)) = waveCharCoords := by
    ext p <;> simp [waveCharLinearMap, waveCharCoords] <;> ring
  refine ⟨continuous_waveCharCoords.measurable, ?_⟩
  rw [← hcoe, ← Module.Basis.addHaar_finTwoProd,
    Measure.map_linearMap_addHaar_eq_smul_addHaar (Module.Basis.finTwoProd ℝ).addHaar
      (by rw [det_waveCharLinearMap]; exact one_ne_zero), det_waveCharLinearMap]
  simp

/-- `waveCharCoordsInv` preserves two-dimensional Lebesgue measure on `ℝ × ℝ`. -/
theorem measurePreserving_waveCharCoordsInv :
    MeasurePreserving waveCharCoordsInv (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
  have hcoe : (waveCharInvLinearMap : (ℝ × ℝ) → (ℝ × ℝ)) = waveCharCoordsInv := by
    ext q <;> simp [waveCharInvLinearMap, waveCharCoordsInv] <;> ring
  refine ⟨continuous_waveCharCoordsInv.measurable, ?_⟩
  rw [← hcoe, ← Module.Basis.addHaar_finTwoProd,
    Measure.map_linearMap_addHaar_eq_smul_addHaar (Module.Basis.finTwoProd ℝ).addHaar
      (by rw [det_waveCharInvLinearMap]; exact one_ne_zero), det_waveCharInvLinearMap]
  simp

/-- Closed backward light-cone triangle
`Δ(t, x) = {(s, y) ∈ ℝ × ℝ : 0 ≤ s ≤ t ∧ |x - y| ≤ t - s}`. -/
def dampedWaveLightCone (t x : ℝ) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.1 ≤ t ∧ |x - z.2| ≤ t - z.1}

theorem dampedWaveLightCone_def (t x : ℝ) :
    dampedWaveLightCone t x = {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.1 ≤ t ∧ |x - z.2| ≤ t - z.1} := by rfl

@[simp, grind =]
theorem mem_dampedWaveLightCone {t x : ℝ} {z : ℝ × ℝ} :
    z ∈ dampedWaveLightCone t x ↔ 0 ≤ z.1 ∧ z.1 ≤ t ∧ |x - z.2| ≤ t - z.1 := by rfl

/-- Closedness of the backward light cone `dampedWaveLightCone t x`. -/
theorem isClosed_dampedWaveLightCone (t x : ℝ) : IsClosed (dampedWaveLightCone t x) :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le (continuous_abs.comp (continuous_const.sub continuous_snd))
        (continuous_const.sub continuous_fst)))

/-- Borel measurability of `dampedWaveLightCone t x`. -/
theorem measurableSet_dampedWaveLightCone (t x : ℝ) :
    MeasurableSet (dampedWaveLightCone t x) :=
  (isClosed_dampedWaveLightCone t x).measurableSet

/-- Compactness of `dampedWaveLightCone t x` in `ℝ × ℝ`. -/
theorem isCompact_dampedWaveLightCone (t x : ℝ) : IsCompact (dampedWaveLightCone t x) := by
  refine (isCompact_Icc (a := 0) (b := t) |>.prod
    (isCompact_Icc (a := x - t) (b := x + t))).of_isClosed_subset
    (isClosed_dampedWaveLightCone t x) fun z hz ↦ ?_
  rcases mem_dampedWaveLightCone.mp hz with ⟨hz0, hzt, hzx⟩
  rw [abs_le] at hzx
  exact ⟨⟨hz0, hzt⟩, by linarith, by linarith⟩

/-- Causal transitivity of backward light cones: if `p ∈ Δ(t, x)`, then `Δ(p.1, p.2) ⊆ Δ(t, x)`. -/
theorem dampedWaveLightCone_subset_of_mem {t x : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ dampedWaveLightCone t x) :
    dampedWaveLightCone p.1 p.2 ⊆ dampedWaveLightCone t x := by
  intro z hz
  rw [mem_dampedWaveLightCone] at hp hz ⊢
  have htri : |x - z.2| ≤ |x - p.2| + |p.2 - z.2| := by
    simpa [sub_add_sub_cancel] using abs_add_le (x - p.2) (p.2 - z.2)
  exact ⟨hz.1, hz.2.1.trans hp.2.1, by linarith [hp.2.2, hz.2.2]⟩

/-! ### Compact-horizon bounds, spatial `L^p` integrability, and `L^2` shift regularity -/

/-- Uniform bound on `dampedWaveCriticalKernel a t x` over `t ∈ [0, T]`. -/
theorem abs_dampedWaveCriticalKernel_le (a : ℝ) {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (x : ℝ) :
    |dampedWaveCriticalKernel a t x| ≤ (1 / 2 : ℝ) * Real.exp (|a| * T / 2) := by
  by_cases hx : |x| < t
  · rw [dampedWaveCriticalKernel_of_abs_lt a hx, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _)]
    have h1 : -a * t ≤ |a| * t := mul_le_mul_of_nonneg_right (neg_le_abs a) ht0
    have h2 : |a| * t ≤ |a| * T := mul_le_mul_of_nonneg_left htT (abs_nonneg a)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  · rw [dampedWaveCriticalKernel_of_le_abs a (not_lt.mp hx), abs_zero]; positivity

/-- Uniform bound on `dampedKleinGordonKernel a m t x` for `t ∈ [0, T]` and `x ∈ ℝ`. -/
theorem abs_dampedKleinGordonKernel_le (a m : ℝ) {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (x : ℝ) :
    |dampedKleinGordonKernel a m t x| ≤
      (1 / 2 : ℝ) * Real.exp (|a| * T / 2 + |m ^ 2 - a ^ 2 / 4| * T ^ 2 / 4) := by
  by_cases hx : |x| < t
  · rw [dampedKleinGordonKernel_of_abs_lt a m hx, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _)]
    have hexp1 : -a * t / 2 ≤ |a| * T / 2 := by
      have h1 : -a * t ≤ |a| * t := mul_le_mul_of_nonneg_right (neg_le_abs a) ht0
      have h2 : |a| * t ≤ |a| * T := mul_le_mul_of_nonneg_left htT (abs_nonneg a)
      linarith
    have htsq : 0 ≤ t ^ 2 - x ^ 2 := by
      have hsq : x ^ 2 < t ^ 2 := sq_lt_sq.mpr (by simpa [abs_of_nonneg ht0] using hx)
      linarith
    have htsq_le : t ^ 2 - x ^ 2 ≤ T ^ 2 := by
      linarith [pow_le_pow_left₀ ht0 htT 2, sq_nonneg x]
    have harg : |-((m ^ 2 - a ^ 2 / 4) * (t ^ 2 - x ^ 2)) / 4| ≤
        |m ^ 2 - a ^ 2 / 4| * T ^ 2 / 4 := by
      rw [abs_div, abs_neg, abs_mul, abs_of_nonneg htsq, abs_of_pos (by positivity : (0 : ℝ) < 4)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left htsq_le (abs_nonneg _)) (by positivity)
    have hΦ := (abs_besselZeroPowerSeries_le_exp _).trans (Real.exp_le_exp.mpr harg)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp1) (by positivity))
      hΦ (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
  · rw [dampedKleinGordonKernel_of_le_abs a m (not_lt.mp hx), abs_zero]; positivity

/-- Spatial `L^p` membership of `x ↦ dampedWaveCriticalKernel a t x` on `ℝ` for every `p`. -/
theorem memLp_dampedWaveCriticalKernel_space (a t : ℝ) (p : ℝ≥0∞) :
    MemLp (fun x : ℝ ↦ dampedWaveCriticalKernel a t x) p volume := by
  let T₀ : ℝ := max t 0
  let C : ℝ := (1 / 2 : ℝ) * Real.exp (|a| * T₀ / 2)
  have hmeas : Measurable (fun x : ℝ ↦ dampedWaveCriticalKernel a t x) :=
    (measurable_dampedWaveCriticalKernel a).comp (measurable_const.prodMk measurable_id)
  have hind : MemLp ((Set.Ioo (-T₀) T₀).indicator fun _ : ℝ ↦ C) p volume :=
    memLp_indicator_const p measurableSet_Ioo.nullMeasurableSet C (Or.inr measure_Ioo_lt_top.ne)
  refine hind.of_le hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : |x| < t
  · rw [Set.indicator_of_mem (abs_lt.mp (hx.trans_le (le_max_left t 0))), Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < C)]
    exact abs_dampedWaveCriticalKernel_le a ((abs_nonneg x).trans_lt hx).le (le_max_left t 0) x
  · rw [dampedWaveCriticalKernel_of_le_abs a (not_lt.mp hx), norm_zero]; exact norm_nonneg _

/-- Spatial `L^1` integrability of `x ↦ dampedWaveCriticalKernel a t x` on `ℝ`. -/
theorem integrable_dampedWaveCriticalKernel_space (a t : ℝ) :
    Integrable (fun x : ℝ ↦ dampedWaveCriticalKernel a t x) volume :=
  memLp_one_iff_integrable.mp (memLp_dampedWaveCriticalKernel_space a t 1)

/-- Spatial `L^p` membership of `x ↦ dampedKleinGordonKernel a m t x` on `ℝ` for every `p`. -/
theorem memLp_dampedKleinGordonKernel_space (a m t : ℝ) (p : ℝ≥0∞) :
    MemLp (fun x : ℝ ↦ dampedKleinGordonKernel a m t x) p volume := by
  let T₀ : ℝ := max t 0
  let C : ℝ := (1 / 2 : ℝ) * Real.exp (|a| * T₀ / 2 + |m ^ 2 - a ^ 2 / 4| * T₀ ^ 2 / 4)
  have hmeas : Measurable (fun x : ℝ ↦ dampedKleinGordonKernel a m t x) :=
    (measurable_dampedKleinGordonKernel a m).comp (measurable_const.prodMk measurable_id)
  have hind : MemLp ((Set.Ioo (-T₀) T₀).indicator fun _ : ℝ ↦ C) p volume :=
    memLp_indicator_const p measurableSet_Ioo.nullMeasurableSet C (Or.inr measure_Ioo_lt_top.ne)
  refine hind.of_le hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : |x| < t
  · rw [Set.indicator_of_mem (abs_lt.mp (hx.trans_le (le_max_left t 0))), Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < C)]
    exact abs_dampedKleinGordonKernel_le a m ((abs_nonneg x).trans_lt hx).le (le_max_left t 0) x
  · rw [dampedKleinGordonKernel_of_le_abs a m (not_lt.mp hx), norm_zero]; exact norm_nonneg _

/-- Spatial `L^1` integrability of `x ↦ dampedKleinGordonKernel a m t x` on `ℝ`. -/
theorem integrable_dampedKleinGordonKernel_space (a m t : ℝ) :
    Integrable (fun x : ℝ ↦ dampedKleinGordonKernel a m t x) volume :=
  memLp_one_iff_integrable.mp (memLp_dampedKleinGordonKernel_space a m t 1)

/-- Uniform bound on the spatial `L^2` norm squared `∫ x, G_{a,m}(t, x)^2` over `t ∈ [0, T]`. -/
theorem integral_dampedKleinGordonKernel_sq_space_le (a m : ℝ) {T t : ℝ} (ht0 : 0 ≤ t)
    (htT : t ≤ T) :
    ∫ x : ℝ, (dampedKleinGordonKernel a m t x) ^ 2 ≤
      (t / 2) * Real.exp (|a| * T + |m ^ 2 - a ^ 2 / 4| * T ^ 2 / 2) := by
  let M : ℝ := (1 / 2 : ℝ) * Real.exp (|a| * T / 2 + |m ^ 2 - a ^ 2 / 4| * T ^ 2 / 4)
  have hint_lhs : Integrable (fun x : ℝ ↦ (dampedKleinGordonKernel a m t x) ^ 2) volume :=
    (memLp_dampedKleinGordonKernel_space a m t 2).integrable_sq
  have hint_rhs : Integrable ((Set.Ioo (-t) t).indicator fun _ : ℝ ↦ M ^ 2) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const measure_Ioo_lt_top.ne)
  have hle : ∫ x : ℝ, (dampedKleinGordonKernel a m t x) ^ 2 ≤
      ∫ x : ℝ, (Set.Ioo (-t) t).indicator (fun _ : ℝ ↦ M ^ 2) x := by
    refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
    by_cases hx : |x| < t
    · rw [Set.indicator_of_mem (abs_lt.mp hx), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_dampedKleinGordonKernel_le a m ht0 htT x) 2
    · rw [dampedKleinGordonKernel_of_le_abs a m (not_lt.mp hx), sq, zero_mul]
      exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg M) x
  rw [integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith : -t ≤ t), smul_eq_mul] at hle
  refine hle.trans_eq ?_
  dsimp only [M]
  have hexp_sq :
      Real.exp (|a| * T / 2 + |m ^ 2 - a ^ 2 / 4| * T ^ 2 / 4) ^ 2 =
        Real.exp (|a| * T + |m ^ 2 - a ^ 2 / 4| * T ^ 2 / 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [mul_pow, hexp_sq]; ring

private noncomputable def pastKernelSlice (a m t x : ℝ) (z : ℝ × ℝ) : ℝ :=
  if 0 < z.1 ∧ z.1 < t then dampedKleinGordonKernel a m (t - z.1) (x - z.2) else 0

private lemma measurable_pastKernelSlice (a m t x : ℝ) :
    Measurable (pastKernelSlice a m t x) :=
  Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const))
    ((measurable_dampedKleinGordonKernel a m).comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))
    measurable_const

/-- Causal space-time `L^p` membership of the shifted kernel on `ℝ × ℝ`. -/
theorem memLp_dampedKleinGordonKernel_past_volume (a m t x : ℝ) (p : ℝ≥0∞) :
    MemLp
      (fun z : ℝ × ℝ ↦
        if 0 < z.1 ∧ z.1 < t then dampedKleinGordonKernel a m (t - z.1) (x - z.2) else 0)
      p (volume : Measure (ℝ × ℝ)) := by
  let T₀ : ℝ := max t 0
  let M : ℝ := (1 / 2 : ℝ) * Real.exp (|a| * T₀ / 2 + |m ^ 2 - a ^ 2 / 4| * T₀ ^ 2 / 4)
  let B : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) T₀ ×ˢ Set.Ioo (x - T₀) (x + T₀)
  have hB_fin : (volume : Measure (ℝ × ℝ)) B ≠ (⊤ : ℝ≥0∞) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
  have hind : MemLp (B.indicator fun _ : ℝ × ℝ ↦ M) p (volume : Measure (ℝ × ℝ)) :=
    memLp_indicator_const p (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet M
      (Or.inr hB_fin)
  refine hind.of_le (measurable_pastKernelSlice a m t x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hz : 0 < z.1 ∧ z.1 < t ∧ |x - z.2| < t - z.1
  · rcases hz with ⟨hz0, hzt, hzx⟩
    have htT₀ : t ≤ T₀ := le_max_left t 0
    have hbox : z ∈ B := by
      rw [abs_lt] at hzx; exact ⟨⟨hz0, hzt.trans_le htT₀⟩, by linarith, by linarith⟩
    simp only [Set.indicator_of_mem hbox, show 0 < z.1 ∧ z.1 < t from ⟨hz0, hzt⟩,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < M)]
    exact abs_dampedKleinGordonKernel_le a m (by linarith) (by linarith) (x - z.2)
  · have hzero : (if 0 < z.1 ∧ z.1 < t then
        dampedKleinGordonKernel a m (t - z.1) (x - z.2) else 0) = 0 := by
      by_cases h1 : 0 < z.1 ∧ z.1 < t
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h1 hnot]
        exact dampedKleinGordonKernel_of_le_abs a m (not_lt.mp fun hlt ↦ hz ⟨h1.1, h1.2, hlt⟩)
      · exact ite_eq_right_iff.mpr fun hpos ↦ absurd hpos h1
    rw [hzero, norm_zero]; exact norm_nonneg _

/-- Causal space-time `L^p` membership of the shifted kernel on
`((volume.restrict (Ioi 0)).prod volume)`. -/
theorem memLp_dampedKleinGordonKernel_past (a m t x : ℝ) (p : ℝ≥0∞) :
    MemLp
      (fun z : ℝ × ℝ ↦
        if 0 < z.1 ∧ z.1 < t then dampedKleinGordonKernel a m (t - z.1) (x - z.2) else 0)
      p (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) := by
  rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
  exact (memLp_dampedKleinGordonKernel_past_volume a m t x p).restrict _

/-- Explicit positive constant governing the space-time `L^2` shift estimate for
`dampedKleinGordonKernel a m` on `[0, T] × ℝ`. -/
noncomputable def dampedKleinGordonL2ShiftConst (a m T : ℝ) : ℝ :=
  let T₀ := max T 0
  let μ := |m ^ 2 - a ^ 2 / 4|
  let M := (1 / 2 : ℝ) * Real.exp (|a| * T₀ / 2 + μ * T₀ ^ 2 / 4)
  let L := M * (|a| / 2 + μ * T₀ / 2)
  1 + 8 * T₀ * M ^ 2 + 4 * T₀ ^ 2 * M * L

/-- Strict positivity of `dampedKleinGordonL2ShiftConst a m T` for all `a, m, T : ℝ`. -/
theorem dampedKleinGordonL2ShiftConst_pos (a m T : ℝ) :
    0 < dampedKleinGordonL2ShiftConst a m T := by
  dsimp only [dampedKleinGordonL2ShiftConst]
  have : 0 ≤ max T 0 := le_max_right T 0
  positivity

private noncomputable def smoothKernelFactor (a m τ ξ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-a * τ / 2) *
    besselZeroPowerSeries (-((m ^ 2 - a ^ 2 / 4) * (τ ^ 2 - ξ ^ 2)) / 4)

private lemma abs_exp_sub_exp_le {u₁ u₂ B : ℝ} (h₁ : |u₁| ≤ B) (h₂ : |u₂| ≤ B) :
    |Real.exp u₁ - Real.exp u₂| ≤ Real.exp B * |u₁ - u₂| := by
  have hd : ∀ w ∈ Metric.closedBall (0 : ℝ) B, ‖deriv Real.exp w‖ ≤ Real.exp B := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hw
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos w)]
    exact Real.exp_le_exp.mpr ((le_abs_self w).trans hw)
  simpa only [Real.norm_eq_abs] using
    (convex_closedBall (0 : ℝ) B).norm_image_sub_le_of_norm_deriv_le
      (fun w _ ↦ Real.differentiable_exp w) hd
      (by simpa [Metric.mem_closedBall, dist_zero_right] using h₂)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using h₁)

private lemma abs_smoothKernelFactor_sub_le (a m : ℝ) {T τ₁ τ₂ ξ₁ ξ₂ : ℝ}
    (hT : 0 ≤ T) (hτ₁ : 0 ≤ τ₁) (hτ₁T : τ₁ ≤ T) (hξ₁ : |ξ₁| ≤ τ₁)
    (hτ₂ : 0 ≤ τ₂) (hτ₂T : τ₂ ≤ T) (hξ₂ : |ξ₂| ≤ τ₂) :
    let μ := |m ^ 2 - a ^ 2 / 4|
    let M := (1 / 2 : ℝ) * Real.exp (|a| * T / 2 + μ * T ^ 2 / 4)
    |smoothKernelFactor a m τ₁ ξ₁ - smoothKernelFactor a m τ₂ ξ₂| ≤
      M * (|a| / 2 + μ * T / 2) * (|τ₁ - τ₂| + |ξ₁ - ξ₂|) := by
  intro μ M; have _ := hT
  let z₁ : ℝ := -((m ^ 2 - a ^ 2 / 4) * (τ₁ ^ 2 - ξ₁ ^ 2)) / 4
  let z₂ : ℝ := -((m ^ 2 - a ^ 2 / 4) * (τ₂ ^ 2 - ξ₂ ^ 2)) / 4
  have hu : ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ T → |-a * τ / 2| ≤ |a| * T / 2 := fun h0 hle ↦ by
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg h0, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (abs_nonneg a)) (by positivity)
  have hu₁ := hu hτ₁ hτ₁T; have hu₂ := hu hτ₂ hτ₂T
  have hexp_diff : |Real.exp (-a * τ₁ / 2) - Real.exp (-a * τ₂ / 2)| ≤
      Real.exp (|a| * T / 2) * (|a| / 2 * (|τ₁ - τ₂| + |ξ₁ - ξ₂|)) := by
    refine (abs_exp_sub_exp_le hu₁ hu₂).trans ?_
    rw [show -a * τ₁ / 2 - (-a * τ₂ / 2) = (-a / 2) * (τ₁ - τ₂) by ring, abs_mul, abs_div,
      abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (by positivity))
      (Real.exp_nonneg _)
  have hz_bound : ∀ {τ ξ : ℝ}, 0 ≤ τ → τ ≤ T → |ξ| ≤ τ →
      |-((m ^ 2 - a ^ 2 / 4) * (τ ^ 2 - ξ ^ 2)) / 4| ≤ μ * T ^ 2 / 4 :=
    fun {τ ξ} hτ0 hτT hξ ↦ by
      have habs : |ξ| ≤ |τ| := by rwa [abs_of_nonneg hτ0]
      have hsq0 : 0 ≤ τ ^ 2 - ξ ^ 2 := by linarith [sq_le_sq.mpr habs]
      have hsqT : τ ^ 2 - ξ ^ 2 ≤ T ^ 2 := by linarith [pow_le_pow_left₀ hτ0 hτT 2, sq_nonneg ξ]
      rw [abs_div, abs_neg, abs_mul, abs_of_nonneg hsq0, abs_of_pos (by positivity : (0 : ℝ) < 4)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqT (abs_nonneg _)) (by positivity)
  have hz₁_le : |z₁| ≤ μ * T ^ 2 / 4 := hz_bound hτ₁ hτ₁T hξ₁
  have hz₂_le : |z₂| ≤ μ * T ^ 2 / 4 := hz_bound hτ₂ hτ₂T hξ₂
  have hz_diff : |z₁ - z₂| ≤ μ * T / 2 * (|τ₁ - τ₂| + |ξ₁ - ξ₂|) := by
    rw [show z₁ - z₂ = -(m ^ 2 - a ^ 2 / 4) / 4 *
        ((τ₁ + τ₂) * (τ₁ - τ₂) - (ξ₁ + ξ₂) * (ξ₁ - ξ₂)) by dsimp only [z₁, z₂]; ring,
      abs_mul, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4)]
    have hsum_τ : |τ₁ + τ₂| ≤ 2 * T := by rw [abs_of_nonneg (by linarith)]; linarith
    have hsum_ξ : |ξ₁ + ξ₂| ≤ 2 * T :=
      (abs_add_le ξ₁ ξ₂).trans (by linarith [hξ₁.trans hτ₁T, hξ₂.trans hτ₂T])
    have hinner : |(τ₁ + τ₂) * (τ₁ - τ₂) - (ξ₁ + ξ₂) * (ξ₁ - ξ₂)| ≤
        2 * T * (|τ₁ - τ₂| + |ξ₁ - ξ₂|) := by
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
      linarith [mul_le_mul_of_nonneg_right hsum_τ (abs_nonneg (τ₁ - τ₂)),
        mul_le_mul_of_nonneg_right hsum_ξ (abs_nonneg (ξ₁ - ξ₂))]
    exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by ring)
  have hΦ₁ : |besselZeroPowerSeries z₁| ≤ Real.exp (μ * T ^ 2 / 4) :=
    (abs_besselZeroPowerSeries_le_exp z₁).trans (Real.exp_le_exp.mpr hz₁_le)
  have hΦ_diff : |besselZeroPowerSeries z₁ - besselZeroPowerSeries z₂| ≤
      Real.exp (μ * T ^ 2 / 4) * (μ * T / 2 * (|τ₁ - τ₂| + |ξ₁ - ξ₂|)) :=
    (abs_besselZeroPowerSeries_sub_le z₁ z₂).trans
      (mul_le_mul (Real.exp_le_exp.mpr (max_le hz₁_le hz₂_le)) hz_diff (abs_nonneg _)
        (Real.exp_nonneg _))
  have hexp₂ : Real.exp (-a * τ₂ / 2) ≤ Real.exp (|a| * T / 2) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans hu₂)
  rw [show smoothKernelFactor a m τ₁ ξ₁ - smoothKernelFactor a m τ₂ ξ₂ =
      (1 / 2 : ℝ) * ((Real.exp (-a * τ₁ / 2) - Real.exp (-a * τ₂ / 2)) *
        besselZeroPowerSeries z₁ +
        Real.exp (-a * τ₂ / 2) * (besselZeroPowerSeries z₁ - besselZeroPowerSeries z₂))
      by dsimp only [smoothKernelFactor, z₁, z₂]; ring,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have hp1 := mul_le_mul hexp_diff hΦ₁ (abs_nonneg _) (by positivity)
  have hp2 := mul_le_mul hexp₂ hΦ_diff (abs_nonneg _) (Real.exp_nonneg _)
  have htri :
      |(Real.exp (-a * τ₁ / 2) - Real.exp (-a * τ₂ / 2)) * besselZeroPowerSeries z₁ +
          Real.exp (-a * τ₂ / 2) * (besselZeroPowerSeries z₁ - besselZeroPowerSeries z₂)| ≤
        Real.exp (|a| * T / 2) * (|a| / 2 * (|τ₁ - τ₂| + |ξ₁ - ξ₂|)) *
            Real.exp (μ * T ^ 2 / 4) +
          Real.exp (|a| * T / 2) *
            (Real.exp (μ * T ^ 2 / 4) * (μ * T / 2 * (|τ₁ - τ₂| + |ξ₁ - ξ₂|))) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]; exact add_le_add hp1 hp2
  refine (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq ?_
  dsimp only [M]; rw [Real.exp_add]; ring

private def openLightCone (t x : ℝ) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < t ∧ |x - z.2| < t - z.1}

private lemma measurableSet_openLightCone (t x : ℝ) : MeasurableSet (openLightCone t x) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt (continuous_abs.comp (continuous_const.sub continuous_snd)).measurable
        (continuous_const.sub continuous_fst).measurable))

private lemma openLightCone_subset_box {T t : ℝ} (htT : t ≤ T) (x : ℝ) :
    openLightCone t x ⊆ Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (x - T) (x + T) := fun _ ⟨hz0, hzt, hzx⟩ ↦ by
  rw [abs_lt] at hzx; exact ⟨⟨hz0, hzt.trans_le htT⟩, by linarith, by linarith⟩

private lemma volume_openLightCone_lt_top {T t : ℝ} (htT : t ≤ T) (x : ℝ) :
    (volume : Measure (ℝ × ℝ)) (openLightCone t x) < (⊤ : ℝ≥0∞) := by
  refine (measure_mono (openLightCone_subset_box htT x)).trans_lt ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top

private lemma volume_openLightCone_le (T : ℝ) (hT : 0 ≤ T) {t : ℝ} (htT : t ≤ T) (x : ℝ) :
    ((volume : Measure (ℝ × ℝ)) (openLightCone t x)).toReal ≤ 2 * T ^ 2 := by
  have hvol_box : (volume : Measure (ℝ × ℝ)) (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (x - T) (x + T)) =
      ENNReal.ofReal (2 * T ^ 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero,
      show x + T - (x - T) = 2 * T by ring, ← ENNReal.ofReal_mul hT]
    congr 1; ring
  have hle := ENNReal.toReal_mono (by rw [hvol_box]; exact ENNReal.ofReal_ne_top)
    (measure_mono (openLightCone_subset_box htT x))
  rwa [hvol_box, ENNReal.toReal_ofReal (by positivity)] at hle

private lemma volume_Ioo_diff_Ioo_toReal_le (a₁ b₁ a₂ b₂ : ℝ) :
    ((volume : Measure ℝ) (Set.Ioo a₁ b₁ \ Set.Ioo a₂ b₂)).toReal ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have hsub : Set.Ioo a₁ b₁ \ Set.Ioo a₂ b₂ ⊆ Set.Ioc a₁ a₂ ∪ Set.Ico b₂ b₁ :=
    fun y ⟨⟨ha₁, hb₁⟩, hnot⟩ ↦ by
      by_cases hy : y ≤ a₂
      · exact Or.inl ⟨ha₁, hy⟩
      · exact Or.inr ⟨le_of_not_gt fun hlt ↦ hnot ⟨lt_of_not_ge hy, hlt⟩, hb₁⟩
  have hfin2 : (volume : Measure ℝ) (Set.Ioc a₁ a₂) + (volume : Measure ℝ) (Set.Ico b₂ b₁) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_Ioc_lt_top.ne, measure_Ico_lt_top.ne⟩
  have hle := ENNReal.toReal_mono hfin2 ((measure_mono hsub).trans (measure_union_le _ _))
  rw [ENNReal.toReal_add measure_Ioc_lt_top.ne measure_Ico_lt_top.ne, Real.volume_Ioc,
    Real.volume_Ico] at hle
  have hof : ∀ u : ℝ, (ENNReal.ofReal u).toReal ≤ |u| := fun u ↦ by
    by_cases h : 0 ≤ u
    · rw [ENNReal.toReal_ofReal h]; exact le_abs_self u
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge h), ENNReal.toReal_zero]; exact abs_nonneg u
  linarith [hof (a₂ - a₁), abs_sub_comm a₂ a₁, hof (b₁ - b₂)]

private lemma volume_openLightCone_diff_le (T : ℝ) (hT : 0 ≤ T) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (x₁ x₂ : ℝ) :
    ((volume : Measure (ℝ × ℝ)) (openLightCone t₁ x₁ \ openLightCone t₂ x₂)).toReal ≤
      4 * T * (|t₁ - t₂| + |x₁ - x₂|) := by
  let D : Set (ℝ × ℝ) := openLightCone t₁ x₁ \ openLightCone t₂ x₂
  have hD_meas : MeasurableSet D :=
    (measurableSet_openLightCone t₁ x₁).diff (measurableSet_openLightCone t₂ x₂)
  have hD_fin : (volume : Measure (ℝ × ℝ)) D ≠ (⊤ : ℝ≥0∞) :=
    ne_of_lt ((measure_mono Set.sdiff_subset).trans_lt (volume_openLightCone_lt_top ht₁.2 x₁))
  have hInt : Integrable (D.indicator fun _ : ℝ × ℝ ↦ (1 : ℝ)) (volume : Measure (ℝ × ℝ)) :=
    (integrable_indicator_iff hD_meas).mpr (integrableOn_const hD_fin)
  have hInt_prod : Integrable (D.indicator fun _ : ℝ × ℝ ↦ (1 : ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rwa [Measure.volume_eq_prod] at hInt
  have hvol : ((volume : Measure (ℝ × ℝ)) D).toReal =
      ∫ s : ℝ, ∫ y : ℝ, D.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (s, y) := by
    rw [← integral_prod _ hInt_prod, ← Measure.volume_eq_prod, integral_indicator hD_meas,
      setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
  rw [hvol]
  let B_s : ℝ → ℝ := fun s ↦
    (Set.Ioo (0 : ℝ) (min t₁ t₂)).indicator (fun _ ↦ 2 * (|t₁ - t₂| + |x₁ - x₂|)) s +
      (Set.Ico (min t₁ t₂) t₁).indicator (fun _ ↦ 2 * T) s
  have hslice : ∀ s : ℝ, ∫ y : ℝ, D.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (s, y) ≤ B_s s := by
    intro s
    by_cases hs1 : 0 < s ∧ s < t₁
    · have h_ind_eq : (fun y : ℝ ↦ D.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (s, y)) =
          (Prod.mk s ⁻¹' D).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
        ext y; by_cases hy : (s, y) ∈ D <;> simp [hy]
      rw [h_ind_eq, integral_indicator (measurable_prodMk_left hD_meas), setIntegral_const,
        Measure.real_def, smul_eq_mul, mul_one]
      by_cases hs2 : s < t₂
      · have hs_min : s ∈ Set.Ioo (0 : ℝ) (min t₁ t₂) := ⟨hs1.1, lt_min hs1.2 hs2⟩
        have hs_not : s ∉ Set.Ico (min t₁ t₂) t₁ := fun h ↦ not_lt.mpr h.1 hs_min.2
        dsimp only [B_s]; rw [Set.indicator_of_mem hs_min, Set.indicator_of_notMem hs_not, add_zero]
        have hpre : Prod.mk s ⁻¹' D =
            Set.Ioo (x₁ - (t₁ - s)) (x₁ + (t₁ - s)) \
              Set.Ioo (x₂ - (t₂ - s)) (x₂ + (t₂ - s)) := by
          ext y
          simp only [Set.mem_preimage, D, Set.mem_sdiff, openLightCone, Set.mem_ofPred, hs1.1,
            hs1.2, hs2, true_and, Set.mem_Ioo, abs_lt]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩,
              fun ⟨ha, hb⟩ ↦ h2 ⟨by linarith, by linarith⟩⟩,
            fun ⟨⟨ha1, hb1⟩, hnot⟩ ↦ ⟨⟨by linarith, by linarith⟩,
              fun ⟨ha2, hb2⟩ ↦ hnot ⟨by linarith, by linarith⟩⟩⟩
        rw [hpre]
        refine (volume_Ioo_diff_Ioo_toReal_le _ _ _ _).trans ?_
        have hL1 : |(x₁ - (t₁ - s)) - (x₂ - (t₂ - s))| ≤ |t₁ - t₂| + |x₁ - x₂| := by
          rw [show (x₁ - (t₁ - s)) - (x₂ - (t₂ - s)) = (x₁ - x₂) - (t₁ - t₂) by ring]
          linarith [abs_sub (x₁ - x₂) (t₁ - t₂)]
        have hR1 : |(x₁ + (t₁ - s)) - (x₂ + (t₂ - s))| ≤ |t₁ - t₂| + |x₁ - x₂| := by
          rw [show (x₁ + (t₁ - s)) - (x₂ + (t₂ - s)) = (t₁ - t₂) + (x₁ - x₂) by ring]
          exact abs_add_le _ _
        linarith
      · have hs_ge : min t₁ t₂ ≤ s := (min_le_right t₁ t₂).trans (not_lt.mp hs2)
        have hs_not : s ∉ Set.Ioo (0 : ℝ) (min t₁ t₂) := fun h ↦ not_le.mpr h.2 hs_ge
        have hs_mem : s ∈ Set.Ico (min t₁ t₂) t₁ := ⟨hs_ge, hs1.2⟩
        dsimp only [B_s]; rw [Set.indicator_of_notMem hs_not, Set.indicator_of_mem hs_mem, zero_add]
        have hpre_sub : Prod.mk s ⁻¹' D ⊆ Set.Ioo (x₁ - T) (x₁ + T) := fun y hy ↦ by
          have hy1 := abs_lt.mp hy.1.2.2
          exact ⟨by linarith [ht₁.2, hs1.1], by linarith [ht₁.2, hs1.1]⟩
        have hle := ENNReal.toReal_mono measure_Ioo_lt_top.ne (measure_mono (μ := volume) hpre_sub)
        rwa [Real.volume_Ioo, show x₁ + T - (x₁ - T) = 2 * T by ring,
          ENNReal.toReal_ofReal (by positivity)] at hle
    · have hzero : ∀ y : ℝ, D.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (s, y) = 0 := fun y ↦
        Set.indicator_of_notMem (fun h : (s, y) ∈ D ↦ hs1 ⟨h.1.1, h.1.2.1⟩) _
      simp only [hzero, integral_zero]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) s)
        (Set.indicator_nonneg (fun _ _ ↦ by positivity) s)
  have hB1 : Integrable
      ((Set.Ioo (0 : ℝ) (min t₁ t₂)).indicator fun _ : ℝ ↦ 2 * (|t₁ - t₂| + |x₁ - x₂|)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const measure_Ioo_lt_top.ne)
  have hB2 : Integrable ((Set.Ico (min t₁ t₂) t₁).indicator fun _ : ℝ ↦ 2 * T) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)
  have hint_le : ∫ s : ℝ, ∫ y : ℝ, D.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (s, y) ≤
      ∫ s : ℝ, ((Set.Ioo (0 : ℝ) (min t₁ t₂)).indicator (fun _ ↦ 2 * (|t₁ - t₂| + |x₁ - x₂|)) s +
        (Set.Ico (min t₁ t₂) t₁).indicator (fun _ ↦ 2 * T) s) :=
    integral_mono hInt_prod.integral_prod_left (hB1.add hB2) hslice
  rw [integral_add hB1 hB2, integral_indicator measurableSet_Ioo,
    integral_indicator measurableSet_Ico, setIntegral_const, setIntegral_const, Measure.real_def,
    Measure.real_def, Real.volume_Ioo, Real.volume_Ico, sub_zero, smul_eq_mul, smul_eq_mul]
    at hint_le
  have hm1 : (ENNReal.ofReal (min t₁ t₂)).toReal ≤ T := by
    rw [ENNReal.toReal_ofReal (le_min ht₁.1 ht₂.1)]; exact (min_le_left t₁ t₂).trans ht₁.2
  have hm2 : (ENNReal.ofReal (t₁ - min t₁ t₂)).toReal ≤ |t₁ - t₂| + |x₁ - x₂| := by
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_left t₁ t₂))]
    by_cases h : t₁ ≤ t₂
    · rw [min_eq_left h, sub_self]; positivity
    · rw [min_eq_right (le_of_not_ge h)]
      exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  linarith [mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ 2 * (|t₁ - t₂| + |x₁ - x₂|)),
    mul_le_mul_of_nonneg_right hm2 (by positivity : 0 ≤ 2 * T)]

private lemma pastKernelSlice_sub_sq_le_maj (a m : ℝ) {T t₁ t₂ : ℝ} (hT : 0 ≤ T)
    (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (x₁ x₂ : ℝ) (z : ℝ × ℝ) :
    let μ := |m ^ 2 - a ^ 2 / 4|
    let M := (1 / 2 : ℝ) * Real.exp (|a| * T / 2 + μ * T ^ 2 / 4)
    let L := M * (|a| / 2 + μ * T / 2)
    let δ := |t₁ - t₂| + |x₁ - x₂|
    let A₁ := openLightCone t₁ x₁
    let A₂ := openLightCone t₂ x₂
    (pastKernelSlice a m t₁ x₁ z - pastKernelSlice a m t₂ x₂ z) ^ 2 ≤
      (A₁ \ A₂).indicator (fun _ ↦ M ^ 2) z + (A₂ \ A₁).indicator (fun _ ↦ M ^ 2) z +
        (A₁ ∩ A₂).indicator (fun _ ↦ 2 * M * L * δ) z := by
  classical
  intro μ M L δ A₁ A₂
  have hK : ∀ t x, pastKernelSlice a m t x z =
      if z ∈ openLightCone t x then smoothKernelFactor a m (t - z.1) (x - z.2) else 0 := by
    intro t x
    by_cases hz : 0 < z.1 ∧ z.1 < t
    · by_cases hcone : |x - z.2| < t - z.1
      · have hm : z ∈ openLightCone t x := ⟨hz.1, hz.2, hcone⟩
        rw [pastKernelSlice, ite_eq_left_iff.mpr fun hnot ↦ absurd hz hnot,
          ite_eq_left_iff.mpr fun hnot ↦ absurd hm hnot,
          dampedKleinGordonKernel_of_abs_lt a m hcone, smoothKernelFactor]
      · have hm : z ∉ openLightCone t x := fun h ↦ hcone h.2.2
        rw [pastKernelSlice, ite_eq_left_iff.mpr fun hnot ↦ absurd hz hnot,
          ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hm,
          dampedKleinGordonKernel_of_le_abs a m (not_lt.mp hcone)]
    · have hm : z ∉ openLightCone t x := fun h ↦ hz ⟨h.1, h.2.1⟩
      rw [pastKernelSlice, ite_eq_right_iff.mpr fun hpos ↦ absurd hpos hz,
        ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hm]
  have hbd : ∀ {t x : ℝ}, t ≤ T → z ∈ openLightCone t x →
      |smoothKernelFactor a m (t - z.1) (x - z.2)| ≤ M := fun {t x} htT hz ↦ by
    have h := abs_dampedKleinGordonKernel_le a m (T := T) (sub_pos.mpr hz.2.1).le
      (by linarith [hz.1, htT]) (x - z.2)
    rw [dampedKleinGordonKernel_of_abs_lt a m hz.2.2] at h; exact h
  rw [hK t₁ x₁, hK t₂ x₂]
  by_cases hz1 : z ∈ A₁ <;> by_cases hz2 : z ∈ A₂
  · have hd1 : z ∉ A₁ \ A₂ := fun h ↦ h.2 hz2
    have hd2 : z ∉ A₂ \ A₁ := fun h ↦ h.2 hz1
    have hi : z ∈ A₁ ∩ A₂ := ⟨hz1, hz2⟩
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hz1 hnot,
      ite_eq_left_iff.mpr fun hnot ↦ absurd hz2 hnot, Set.indicator_of_notMem hd1,
      Set.indicator_of_notMem hd2, Set.indicator_of_mem hi, add_zero, zero_add, ← sq_abs, sq]
    have hsum : |smoothKernelFactor a m (t₁ - z.1) (x₁ - z.2) -
        smoothKernelFactor a m (t₂ - z.1) (x₂ - z.2)| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hbd ht₁.2 hz1, hbd ht₂.2 hz2])
    have hlip : |smoothKernelFactor a m (t₁ - z.1) (x₁ - z.2) -
        smoothKernelFactor a m (t₂ - z.1) (x₂ - z.2)| ≤ L * δ := by
      have h := abs_smoothKernelFactor_sub_le a m hT (by linarith [hz1.2.1])
        (by linarith [hz1.1, ht₁.2]) hz1.2.2.le (by linarith [hz2.2.1])
        (by linarith [hz2.1, ht₂.2]) hz2.2.2.le
      rwa [show (t₁ - z.1) - (t₂ - z.1) = t₁ - t₂ by ring,
        show (x₁ - z.2) - (x₂ - z.2) = x₁ - x₂ by ring] at h
    exact (mul_le_mul hsum hlip (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · have hd1 : z ∈ A₁ \ A₂ := ⟨hz1, hz2⟩
    have hd2 : z ∉ A₂ \ A₁ := fun h ↦ hz2 h.1
    have hi : z ∉ A₁ ∩ A₂ := fun h ↦ hz2 h.2
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hz1 hnot,
      ite_eq_right_iff.mpr fun hm ↦ absurd hm hz2, sub_zero, Set.indicator_of_mem hd1,
      Set.indicator_of_notMem hd2, Set.indicator_of_notMem hi, add_zero, add_zero, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd ht₁.2 hz1) 2
  · have hd1 : z ∉ A₁ \ A₂ := fun h ↦ hz1 h.1
    have hd2 : z ∈ A₂ \ A₁ := ⟨hz2, hz1⟩
    have hi : z ∉ A₁ ∩ A₂ := fun h ↦ hz1 h.1
    rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hz1,
      ite_eq_left_iff.mpr fun hnot ↦ absurd hz2 hnot, zero_sub, neg_sq,
      Set.indicator_of_notMem hd1, Set.indicator_of_mem hd2, Set.indicator_of_notMem hi,
      zero_add, add_zero, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd ht₂.2 hz2) 2
  · have hd1 : z ∉ A₁ \ A₂ := fun h ↦ hz1 h.1
    have hd2 : z ∉ A₂ \ A₁ := fun h ↦ hz2 h.1
    have hi : z ∉ A₁ ∩ A₂ := fun h ↦ hz1 h.1
    rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hz1,
      ite_eq_right_iff.mpr fun hm ↦ absurd hm hz2, Set.indicator_of_notMem hd1,
      Set.indicator_of_notMem hd2, Set.indicator_of_notMem hi]
    simp

/-- Quantitative space-time `L^2` shift estimate on `ℝ × ℝ` for the retarded damped
Klein–Gordon kernel over any compact horizon `[0, T]`. -/
theorem integral_sub_dampedKleinGordonKernel_sq_volume_le (a m : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (x₁ x₂ : ℝ) :
    ∫ z : ℝ × ℝ,
        ((if 0 < z.1 ∧ z.1 < t₁ then dampedKleinGordonKernel a m (t₁ - z.1) (x₁ - z.2) else 0) -
          (if 0 < z.1 ∧ z.1 < t₂ then
            dampedKleinGordonKernel a m (t₂ - z.1) (x₂ - z.2) else 0)) ^ 2 ≤
      dampedKleinGordonL2ShiftConst a m T * (|t₁ - t₂| + |x₁ - x₂|) := by
  let μ : ℝ := |m ^ 2 - a ^ 2 / 4|
  let M : ℝ := (1 / 2 : ℝ) * Real.exp (|a| * T / 2 + μ * T ^ 2 / 4)
  let L : ℝ := M * (|a| / 2 + μ * T / 2)
  let δ : ℝ := |t₁ - t₂| + |x₁ - x₂|
  let A₁ : Set (ℝ × ℝ) := openLightCone t₁ x₁
  let A₂ : Set (ℝ × ℝ) := openLightCone t₂ x₂
  have hA₁_meas : MeasurableSet A₁ := measurableSet_openLightCone t₁ x₁
  have hA₂_meas : MeasurableSet A₂ := measurableSet_openLightCone t₂ x₂
  have hA₁_lt : (volume : Measure (ℝ × ℝ)) A₁ < ⊤ := volume_openLightCone_lt_top ht₁.2 x₁
  have hA₂_lt : (volume : Measure (ℝ × ℝ)) A₂ < ⊤ := volume_openLightCone_lt_top ht₂.2 x₂
  have hint_g : Integrable (fun z ↦ (pastKernelSlice a m t₁ x₁ z - pastKernelSlice a m t₂ x₂ z) ^ 2)
      (volume : Measure (ℝ × ℝ)) :=
    ((memLp_dampedKleinGordonKernel_past_volume a m t₁ x₁ 2).sub
      (memLp_dampedKleinGordonKernel_past_volume a m t₂ x₂ 2)).integrable_sq
  have hint1 : Integrable ((A₁ \ A₂).indicator fun _ : ℝ × ℝ ↦ M ^ 2) volume :=
    (integrable_indicator_iff (hA₁_meas.diff hA₂_meas)).mpr
      (integrableOn_const (ne_of_lt ((measure_mono Set.sdiff_subset).trans_lt hA₁_lt)))
  have hint2 : Integrable ((A₂ \ A₁).indicator fun _ : ℝ × ℝ ↦ M ^ 2) volume :=
    (integrable_indicator_iff (hA₂_meas.diff hA₁_meas)).mpr
      (integrableOn_const (ne_of_lt ((measure_mono Set.sdiff_subset).trans_lt hA₂_lt)))
  have hint3 : Integrable ((A₁ ∩ A₂).indicator fun _ : ℝ × ℝ ↦ 2 * M * L * δ) volume :=
    (integrable_indicator_iff (hA₁_meas.inter hA₂_meas)).mpr
      (integrableOn_const (ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt hA₁_lt)))
  have hint12 : Integrable
      (fun z ↦ (A₁ \ A₂).indicator (fun _ ↦ M ^ 2) z + (A₂ \ A₁).indicator (fun _ ↦ M ^ 2) z)
      volume := hint1.add hint2
  have hle : ∫ z : ℝ × ℝ, (pastKernelSlice a m t₁ x₁ z - pastKernelSlice a m t₂ x₂ z) ^ 2 ≤
      ∫ z : ℝ × ℝ, ((A₁ \ A₂).indicator (fun _ ↦ M ^ 2) z +
        (A₂ \ A₁).indicator (fun _ ↦ M ^ 2) z + (A₁ ∩ A₂).indicator (fun _ ↦ 2 * M * L * δ) z) :=
    integral_mono hint_g (hint12.add hint3) (pastKernelSlice_sub_sq_le_maj a m hT ht₁ ht₂ x₁ x₂)
  rw [integral_add hint12 hint3, integral_add hint1 hint2,
    integral_indicator (hA₁_meas.diff hA₂_meas), integral_indicator (hA₂_meas.diff hA₁_meas),
    integral_indicator (hA₁_meas.inter hA₂_meas), setIntegral_const, setIntegral_const,
    setIntegral_const, Measure.real_def, Measure.real_def, Measure.real_def, smul_eq_mul,
    smul_eq_mul, smul_eq_mul] at hle
  have hv1 : ((volume : Measure (ℝ × ℝ)) (A₁ \ A₂)).toReal ≤ 4 * T * δ :=
    volume_openLightCone_diff_le T hT ht₁ ht₂ x₁ x₂
  have hv2 : ((volume : Measure (ℝ × ℝ)) (A₂ \ A₁)).toReal ≤ 4 * T * δ := by
    have h := volume_openLightCone_diff_le T hT ht₂ ht₁ x₂ x₁
    rwa [abs_sub_comm t₂ t₁, abs_sub_comm x₂ x₁] at h
  have hv3 : ((volume : Measure (ℝ × ℝ)) (A₁ ∩ A₂)).toReal ≤ 2 * T ^ 2 :=
    (ENNReal.toReal_mono hA₁_lt.ne (measure_mono Set.inter_subset_left)).trans
      (volume_openLightCone_le T hT ht₁.2 x₁)
  have hp1 := mul_le_mul_of_nonneg_right hv1 (sq_nonneg M)
  have hp2 := mul_le_mul_of_nonneg_right hv2 (sq_nonneg M)
  have hp3 := mul_le_mul_of_nonneg_right hv3 (by positivity : 0 ≤ 2 * M * L * δ)
  have hδ : 0 ≤ δ := by positivity
  have hcomb : 4 * T * δ * M ^ 2 + 4 * T * δ * M ^ 2 + 2 * T ^ 2 * (2 * M * L * δ) =
      (8 * T * M ^ 2 + 4 * T ^ 2 * M * L) * δ := by ring
  have hstep : ((volume : Measure (ℝ × ℝ)) (A₁ \ A₂)).toReal * M ^ 2 +
      ((volume : Measure (ℝ × ℝ)) (A₂ \ A₁)).toReal * M ^ 2 +
        ((volume : Measure (ℝ × ℝ)) (A₁ ∩ A₂)).toReal * (2 * M * L * δ) ≤
      (1 + 8 * T * M ^ 2 + 4 * T ^ 2 * M * L) * δ := by linarith
  change ∫ z : ℝ × ℝ, (pastKernelSlice a m t₁ x₁ z - pastKernelSlice a m t₂ x₂ z) ^ 2 ≤ _
  refine hle.trans ?_
  dsimp only [dampedKleinGordonL2ShiftConst]; rw [max_eq_left hT]; exact hstep

/-- Quantitative space-time `L^2` shift estimate on `((volume.restrict (Ioi 0)).prod volume)`. -/
theorem integral_sub_dampedKleinGordonKernel_sq_le (a m : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (x₁ x₂ : ℝ) :
    ∫ z : ℝ × ℝ,
        ((if 0 < z.1 ∧ z.1 < t₁ then dampedKleinGordonKernel a m (t₁ - z.1) (x₁ - z.2) else 0) -
          (if 0 < z.1 ∧ z.1 < t₂ then
            dampedKleinGordonKernel a m (t₂ - z.1) (x₂ - z.2) else 0)) ^ 2
        ∂(((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) ≤
      dampedKleinGordonL2ShiftConst a m T * (|t₁ - t₂| + |x₁ - x₂|) := by
  rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod,
    ← integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
  have heq : ((Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)).indicator fun z : ℝ × ℝ ↦
        (pastKernelSlice a m t₁ x₁ z - pastKernelSlice a m t₂ x₂ z) ^ 2) =
      fun z : ℝ × ℝ ↦ (pastKernelSlice a m t₁ x₁ z - pastKernelSlice a m t₂ x₂ z) ^ 2 := by
    ext z; by_cases hz : 0 < z.1
    · simp [show z ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) from ⟨hz, trivial⟩]
    · simp [show z ∉ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) from fun h ↦ hz h.1,
        pastKernelSlice, hz]
  exact (le_of_eq (congrArg (∫ z, · z) heq)).trans
    (integral_sub_dampedKleinGordonKernel_sq_volume_le a m hT ht₁ ht₂ x₁ x₂)

/-- Iterated integral form of the space-time `L^2` shift estimate on `(0, T) × ℝ`. -/
theorem iteratedIntegral_sub_dampedKleinGordonKernel_sq_le (a m : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (x₁ x₂ : ℝ) :
    ∫ s in Set.Ioo (0 : ℝ) T, ∫ y : ℝ,
        ((if 0 < s ∧ s < t₁ then dampedKleinGordonKernel a m (t₁ - s) (x₁ - y) else 0) -
          (if 0 < s ∧ s < t₂ then dampedKleinGordonKernel a m (t₂ - s) (x₂ - y) else 0)) ^ 2 ≤
      dampedKleinGordonL2ShiftConst a m T * (|t₁ - t₂| + |x₁ - x₂|) := by
  let g : (ℝ × ℝ) → ℝ := fun z ↦ (pastKernelSlice a m t₁ x₁ z - pastKernelSlice a m t₂ x₂ z) ^ 2
  have hint_g : Integrable g (volume : Measure (ℝ × ℝ)) :=
    ((memLp_dampedKleinGordonKernel_past_volume a m t₁ x₁ 2).sub
      (memLp_dampedKleinGordonKernel_past_volume a m t₂ x₂ 2)).integrable_sq
  have hint_rest :
      Integrable g (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) T)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]; exact hint_g.restrict
  change ∫ s in Set.Ioo (0 : ℝ) T, ∫ y : ℝ, g (s, y) ≤ _
  rw [← integral_prod g hint_rest, Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod,
    ← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
  have heq : (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set ℝ)).indicator g = g := by
    ext z; by_cases hz : 0 < z.1 ∧ z.1 < T
    · simp [show z ∈ Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set ℝ) from ⟨hz, trivial⟩]
    · have h1 : ¬(0 < z.1 ∧ z.1 < t₁) := fun h ↦ hz ⟨h.1, h.2.trans_le ht₁.2⟩
      have h2 : ¬(0 < z.1 ∧ z.1 < t₂) := fun h ↦ hz ⟨h.1, h.2.trans_le ht₂.2⟩
      simp [show z ∉ Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set ℝ) from fun h ↦ hz h.1,
        g, pastKernelSlice, h1, h2]
  rw [heq]; exact integral_sub_dampedKleinGordonKernel_sq_volume_le a m hT ht₁ ht₂ x₁ x₂

/-! ### Exact Volterra–Duhamel reduction to critical damping -/

private lemma char_rect_integral_besselZeroPowerSeries (c U V : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ∫ q₁ in Set.Ioo (0 : ℝ) U, ∫ q₂ in Set.Ioo (0 : ℝ) V,
        c * besselZeroPowerSeries (c * q₁ * q₂) =
      besselZeroPowerSeries (c * U * V) - 1 := by
  have hinner : ∀ q₁ : ℝ, ∫ q₂ in Set.Ioo (0 : ℝ) V, c * besselZeroPowerSeries (c * q₁ * q₂) =
      c * V * deriv besselZeroPowerSeries (c * V * q₁) := fun q₁ ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hV]
    let h : ℝ → ℝ := fun q₂ ↦ c * q₂ * deriv besselZeroPowerSeries (c * q₁ * q₂)
    have hderiv : ∀ q₂ ∈ Set.uIcc (0 : ℝ) V,
        HasDerivAt h (c * besselZeroPowerSeries (c * q₁ * q₂)) q₂ := fun q₂ _ ↦ by
      have hd1 : HasDerivAt (fun w : ℝ ↦ c * w) c q₂ := by
        simpa using (hasDerivAt_id q₂).const_mul c
      have hd_arg : HasDerivAt (fun w : ℝ ↦ c * q₁ * w) (c * q₁) q₂ := by
        simpa using (hasDerivAt_id q₂).const_mul (c * q₁)
      have hd2 : HasDerivAt (fun w : ℝ ↦ deriv besselZeroPowerSeries (c * q₁ * w))
          (deriv (deriv besselZeroPowerSeries) (c * q₁ * q₂) * (c * q₁)) q₂ :=
        (hasDerivAt_deriv_besselZeroPowerSeries (c * q₁ * q₂)).comp q₂ hd_arg
      exact (hd1.mul hd2).congr_deriv
        (by linear_combination c * besselZeroPowerSeries_ode (c * q₁ * q₂))
    have hcont : Continuous (fun q₂ : ℝ ↦ c * besselZeroPowerSeries (c * q₁ * q₂)) :=
      continuous_const.mul (continuous_besselZeroPowerSeries.comp (by fun_prop))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 V)]
    simp only [h, mul_zero, zero_mul, sub_zero]
    rw [show c * q₁ * V = c * V * q₁ by ring]
  simp_rw [hinner]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hU]
  have hderiv_outer : ∀ q₁ ∈ Set.uIcc (0 : ℝ) U,
      HasDerivAt (fun w : ℝ ↦ besselZeroPowerSeries (c * V * w))
        (c * V * deriv besselZeroPowerSeries (c * V * q₁)) q₁ := fun q₁ _ ↦ by
    have hd_arg : HasDerivAt (fun w : ℝ ↦ c * V * w) (c * V) q₁ := by
      simpa using (hasDerivAt_id q₁).const_mul (c * V)
    exact ((hasDerivAt_besselZeroPowerSeries (c * V * q₁)).comp q₁ hd_arg).congr_deriv (by ring)
  have hcont_outer : Continuous (fun q₁ : ℝ ↦ c * V * deriv besselZeroPowerSeries (c * V * q₁)) :=
    continuous_const.mul
      ((contDiff_besselZeroPowerSeries.continuous_deriv (by simp)).comp (by fun_prop))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_outer
    (hcont_outer.intervalIntegrable 0 U)]
  simp only [mul_zero, besselZeroPowerSeries_zero]
  rw [show c * V * U = c * U * V by ring]

/-- Joint integrability of the Duhamel convolution integrand
`(s, y) ↦ dampedWaveCriticalKernel a (t - s) (x - y) * dampedKleinGordonKernel a m s y`
on `Set.Ioo 0 t ×ˢ Set.univ`. -/
theorem integrableOn_dampedWaveCritical_mul_dampedKleinGordon (a m t x : ℝ) :
    IntegrableOn
      (fun z : ℝ × ℝ ↦
        dampedWaveCriticalKernel a (t - z.1) (x - z.2) * dampedKleinGordonKernel a m z.1 z.2)
      (Set.Ioo (0 : ℝ) t ×ˢ (Set.univ : Set ℝ)) (volume : Measure (ℝ × ℝ)) := by
  let T₀ : ℝ := max t 0
  let M₁ : ℝ := (1 / 2 : ℝ) * Real.exp (|a| * T₀ / 2)
  let M₂ : ℝ := (1 / 2 : ℝ) * Real.exp (|a| * T₀ / 2 + |m ^ 2 - a ^ 2 / 4| * T₀ ^ 2 / 4)
  let B : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) T₀ ×ˢ Set.Ioo (-T₀) T₀
  have hB_fin : (volume : Measure (ℝ × ℝ)) B ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
  have hmeas : Measurable (fun z : ℝ × ℝ ↦
      dampedWaveCriticalKernel a (t - z.1) (x - z.2) * dampedKleinGordonKernel a m z.1 z.2) :=
    ((measurable_dampedWaveCriticalKernel a).comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))).mul
      (measurable_dampedKleinGordonKernel a m)
  have hind : Integrable (B.indicator fun _ : ℝ × ℝ ↦ M₁ * M₂) (volume : Measure (ℝ × ℝ)) :=
    (integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
      (integrableOn_const hB_fin)
  refine (integrable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ)).mp
    (hind.mono' (hmeas.indicator (measurableSet_Ioo.prod MeasurableSet.univ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_))
  by_cases hz : 0 < z.1 ∧ z.1 < t ∧ |z.2| < z.1
  · rcases hz with ⟨hz0, hzt, hzy⟩
    have htT₀ : t ≤ T₀ := le_max_left t 0
    have hzB : z ∈ B := ⟨⟨hz0, hzt.trans_le htT₀⟩, abs_lt.mp (hzy.trans (hzt.trans_le htT₀))⟩
    rw [Set.indicator_of_mem (⟨⟨hz0, hzt⟩, trivial⟩ : z ∈ Set.Ioo (0 : ℝ) t ×ˢ Set.univ),
      Set.indicator_of_mem hzB, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_dampedWaveCriticalKernel_le a (by linarith) (by linarith) (x - z.2))
      (abs_dampedKleinGordonKernel_le a m hz0.le (hzt.le.trans htT₀) z.2)
      (abs_nonneg _) (by positivity)
  · have hzero : (Set.Ioo (0 : ℝ) t ×ˢ (Set.univ : Set ℝ)).indicator (fun w : ℝ × ℝ ↦
        dampedWaveCriticalKernel a (t - w.1) (x - w.2) *
          dampedKleinGordonKernel a m w.1 w.2) z = 0 := by
      by_cases hS : z ∈ Set.Ioo (0 : ℝ) t ×ˢ (Set.univ : Set ℝ)
      · rw [Set.indicator_of_mem hS,
          dampedKleinGordonKernel_of_le_abs a m (not_lt.mp fun hlt ↦ hz ⟨hS.1.1, hS.1.2, hlt⟩),
          mul_zero]
      · exact Set.indicator_of_notMem hS _
    rw [hzero, norm_zero]; exact Set.indicator_nonneg (fun _ _ ↦ by positivity) z

private lemma waveCharCoordsInv_mem_diamond_iff {t x : ℝ} (q : ℝ × ℝ) :
    (0 < (waveCharCoordsInv q).1 ∧ (waveCharCoordsInv q).1 < t ∧
        |x - (waveCharCoordsInv q).2| < t - (waveCharCoordsInv q).1 ∧
        |(waveCharCoordsInv q).2| < (waveCharCoordsInv q).1) ↔
      q ∈ Set.Ioo (0 : ℝ) ((t - x) / √2) ×ˢ Set.Ioo (0 : ℝ) ((t + x) / √2) := by
  have h2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by positivity)
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hsub : (waveCharCoordsInv q).1 - (waveCharCoordsInv q).2 = √2 * q.1 := by
    change (q.1 + q.2) / √2 - (-q.1 + q.2) / √2 = √2 * q.1
    field_simp [h2_pos.ne']; rw [hsq]; ring
  have hadd : (waveCharCoordsInv q).1 + (waveCharCoordsInv q).2 = √2 * q.2 := by
    change (q.1 + q.2) / √2 + (-q.1 + q.2) / √2 = √2 * q.2
    field_simp [h2_pos.ne']; rw [hsq]; ring
  rw [Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo, abs_lt, abs_lt]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨pos_of_mul_pos_right (by linarith : 0 < √2 * q.1) h2_pos.le,
        (lt_div_iff₀ h2_pos).mpr (by linarith)⟩,
      ⟨pos_of_mul_pos_right (by linarith : 0 < √2 * q.2) h2_pos.le,
        (lt_div_iff₀ h2_pos).mpr (by linarith)⟩⟩
  · rintro ⟨⟨hq1_0, hq1_U⟩, ⟨hq2_0, hq2_V⟩⟩
    rw [lt_div_iff₀ h2_pos] at hq1_U hq2_V
    have hq1_pos := mul_pos h2_pos hq1_0; have hq2_pos := mul_pos h2_pos hq2_0
    exact ⟨by linarith, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Exact Volterra–Duhamel identity reducing the damped Klein–Gordon Green kernel to the
critically damped wave kernel plus its space-time Volterra perturbation. -/
theorem dampedKleinGordonKernel_eq_add_volterra (a m : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    dampedKleinGordonKernel a m t x =
      dampedWaveCriticalKernel a t x +
        (a ^ 2 / 4 - m ^ 2) *
          ∫ s in Set.Ioo (0 : ℝ) t, ∫ y : ℝ,
            dampedWaveCriticalKernel a (t - s) (x - y) * dampedKleinGordonKernel a m s y := by
  have _ := ht
  by_cases hx : |x| < t
  · let μ : ℝ := m ^ 2 - a ^ 2 / 4
    let c : ℝ := -μ / 2
    let U : ℝ := (t - x) / √2
    let V : ℝ := (t + x) / √2
    have h2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by positivity)
    have hx_bounds := abs_lt.mp hx
    have hU_pos : 0 < U := div_pos (by linarith) h2_pos
    have hV_pos : 0 < V := div_pos (by linarith) h2_pos
    have hFubini :
        ∫ s in Set.Ioo (0 : ℝ) t, ∫ y : ℝ,
            dampedWaveCriticalKernel a (t - s) (x - y) * dampedKleinGordonKernel a m s y =
          ∫ z : ℝ × ℝ, (Set.Ioo (0 : ℝ) t ×ˢ (Set.univ : Set ℝ)).indicator (fun w : ℝ × ℝ ↦
            dampedWaveCriticalKernel a (t - w.1) (x - w.2) *
              dampedKleinGordonKernel a m w.1 w.2) z := by
      have hIntProd : Integrable (fun w : ℝ × ℝ ↦
          dampedWaveCriticalKernel a (t - w.1) (x - w.2) * dampedKleinGordonKernel a m w.1 w.2)
          (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) t)).prod volume) := by
        rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
        exact integrableOn_dampedWaveCritical_mul_dampedKleinGordon a m t x
      rw [← integral_prod _ hIntProd, Measure.restrict_prod_eq_prod_univ,
        ← Measure.volume_eq_prod, integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
    have hChange :
        ∫ z : ℝ × ℝ, (Set.Ioo (0 : ℝ) t ×ˢ (Set.univ : Set ℝ)).indicator (fun w : ℝ × ℝ ↦
            dampedWaveCriticalKernel a (t - w.1) (x - w.2) *
              dampedKleinGordonKernel a m w.1 w.2) z =
          ∫ q : ℝ × ℝ, (Set.Ioo (0 : ℝ) U ×ˢ Set.Ioo (0 : ℝ) V).indicator (fun r : ℝ × ℝ ↦
            (1 / 4 : ℝ) * Real.exp (-a * t / 2) * besselZeroPowerSeries (c * r.1 * r.2)) q := by
      rw [← measurePreserving_waveCharCoordsInv.integral_comp
        waveCharMeasurableEquiv.symm.measurableEmbedding]
      congr 1; ext q
      by_cases hq : q ∈ Set.Ioo (0 : ℝ) U ×ˢ Set.Ioo (0 : ℝ) V
      · rcases (waveCharCoordsInv_mem_diamond_iff q).mpr hq with ⟨hs0, hst, hxy, hsy⟩
        have hS : waveCharCoordsInv q ∈ Set.Ioo (0 : ℝ) t ×ˢ (Set.univ : Set ℝ) :=
          ⟨⟨hs0, hst⟩, trivial⟩
        simp only [Set.indicator_of_mem hS, Set.indicator_of_mem hq,
          dampedWaveCriticalKernel_of_abs_lt a hxy, dampedKleinGordonKernel_of_abs_lt a m hsy]
        have hexp : Real.exp (-a * (t - (waveCharCoordsInv q).1) / 2) *
            Real.exp (-a * (waveCharCoordsInv q).1 / 2) = Real.exp (-a * t / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have hquad : (waveCharCoordsInv q).1 ^ 2 - (waveCharCoordsInv q).2 ^ 2 = 2 * q.1 * q.2 := by
          change ((q.1 + q.2) / √2) ^ 2 - ((-q.1 + q.2) / √2) ^ 2 = 2 * q.1 * q.2
          rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
        rw [hquad, show -((m ^ 2 - a ^ 2 / 4) * (2 * q.1 * q.2)) / 4 = c * q.1 * q.2
          by dsimp only [c, μ]; ring]
        linear_combination (1 / 4 : ℝ) * besselZeroPowerSeries (c * q.1 * q.2) * hexp
      · rw [Set.indicator_of_notMem hq]
        by_cases hS : waveCharCoordsInv q ∈ Set.Ioo (0 : ℝ) t ×ˢ (Set.univ : Set ℝ)
        · rw [Set.indicator_of_mem hS]
          by_cases hxy : |x - (waveCharCoordsInv q).2| < t - (waveCharCoordsInv q).1
          · have hsy : (waveCharCoordsInv q).1 ≤ |(waveCharCoordsInv q).2| :=
              not_lt.mp fun hlt ↦
                hq ((waveCharCoordsInv_mem_diamond_iff q).mp ⟨hS.1.1, hS.1.2, hxy, hlt⟩)
            rw [dampedKleinGordonKernel_of_le_abs a m hsy, mul_zero]
          · rw [dampedWaveCriticalKernel_of_le_abs a (not_lt.mp hxy), zero_mul]
        · exact Set.indicator_of_notMem hS _
    have hRect :
        (a ^ 2 / 4 - m ^ 2) *
            ∫ q : ℝ × ℝ, (Set.Ioo (0 : ℝ) U ×ˢ Set.Ioo (0 : ℝ) V).indicator (fun r : ℝ × ℝ ↦
              (1 / 4 : ℝ) * Real.exp (-a * t / 2) * besselZeroPowerSeries (c * r.1 * r.2)) q =
          (1 / 2 : ℝ) * Real.exp (-a * t / 2) * (besselZeroPowerSeries (c * U * V) - 1) := by
      have hcont : Continuous (fun r : ℝ × ℝ ↦
          (1 / 4 : ℝ) * Real.exp (-a * t / 2) * besselZeroPowerSeries (c * r.1 * r.2)) :=
        continuous_const.mul (continuous_besselZeroPowerSeries.comp (by fun_prop))
      have hIntRect : Integrable
          (fun r : ℝ × ℝ ↦
            (1 / 4 : ℝ) * Real.exp (-a * t / 2) * besselZeroPowerSeries (c * r.1 * r.2))
          (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) U)).prod
            ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) V))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
      rw [integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), Measure.volume_eq_prod,
        ← Measure.prod_restrict, integral_prod _ hIntRect,
        ← char_rect_integral_besselZeroPowerSeries c U V hU_pos.le hV_pos.le,
        show a ^ 2 / 4 - m ^ 2 = 2 * c by dsimp only [c, μ]; ring,
        ← integral_const_mul, ← integral_const_mul]
      congr 1; ext q₁; rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext q₂; ring
    have hUV : c * U * V = -((m ^ 2 - a ^ 2 / 4) * (t ^ 2 - x ^ 2)) / 4 := by
      dsimp only [c, μ, U, V]
      have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
      field_simp [h2_pos.ne']; rw [hsq]; ring
    rw [hFubini, hChange, hRect, hUV, dampedKleinGordonKernel_of_abs_lt a m hx,
      dampedWaveCriticalKernel_of_abs_lt a hx]; ring
  · have hle : t ≤ |x| := not_lt.mp hx
    rw [dampedKleinGordonKernel_of_le_abs a m hle, dampedWaveCriticalKernel_of_le_abs a hle,
      zero_add]
    have h_in : ∀ s ∈ Set.Ioo (0 : ℝ) t,
        ∫ y : ℝ, dampedWaveCriticalKernel a (t - s) (x - y) *
          dampedKleinGordonKernel a m s y = 0 := fun s _ ↦ by
      have hfun : ∀ y : ℝ,
          dampedWaveCriticalKernel a (t - s) (x - y) * dampedKleinGordonKernel a m s y = 0 := by
        intro y
        by_cases h1 : |x - y| < t - s
        · have h2 : s ≤ |y| := le_of_not_gt fun hlt ↦ by
            have htri : |x| ≤ |x - y| + |y| := by
              simpa [sub_add_cancel] using abs_add_le (x - y) y
            linarith
          rw [dampedKleinGordonKernel_of_le_abs a m h2, mul_zero]
        · rw [dampedWaveCriticalKernel_of_le_abs a (not_lt.mp h1), zero_mul]
      simp [hfun]
    rw [setIntegral_congr_fun measurableSet_Ioo h_in, integral_zero, mul_zero]

/-- Concrete evaluation at `(a, m, t, x) = (0, 0, 1, 0)`. -/
theorem dampedKleinGordonKernel_zero_zero_one_zero :
    dampedKleinGordonKernel 0 0 1 0 = 1 / 2 := by
  rw [dampedKleinGordonKernel_zero_zero, dampedWaveCriticalKernel_of_abs_lt 0 (by norm_num)]; simp

/-- Non-degeneracy witness: at `(a, m, t, x) = (0, 2, 1, 0)`, the damped Klein–Gordon kernel
differs strictly from the critical wave kernel (`Φ(-1) = J_0(2) < 1`). -/
theorem dampedKleinGordonKernel_zero_two_one_zero_ne_critical :
    dampedKleinGordonKernel 0 2 1 0 ≠ dampedWaveCriticalKernel 0 1 0 := by
  rw [dampedKleinGordonKernel_of_abs_lt 0 2 (by norm_num),
    dampedWaveCriticalKernel_of_abs_lt 0 (by norm_num)]
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [show -((2 ^ 2 - (0 : ℝ) ^ 2 / 4) * (1 ^ 2 - 0 ^ 2)) / 4 = -1 by norm_num]
  have hm1 := (hasSum_nat_add_iff' 2).mpr (hasSum_besselZeroPowerSeries (-1))
  have hp1 := (hasSum_nat_add_iff' 2).mpr (hasSum_besselZeroPowerSeries 1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_pow, div_one] at hm1 hp1
  have hle_sum : besselZeroPowerSeries (-1) - (1 + -1) ≤ besselZeroPowerSeries 1 - (1 + 1) :=
    hasSum_le (fun k ↦ div_le_div_of_nonneg_right
      ((le_abs_self _).trans (by simp)) (sq_nonneg _)) hm1 hp1
  have hexp : besselZeroPowerSeries 1 ≤ Real.exp 1 :=
    (le_abs_self _).trans (by simpa using abs_besselZeroPowerSeries_le_exp 1)
  intro heq; linarith [Real.exp_one_lt_d9]

end MeasureTheory
