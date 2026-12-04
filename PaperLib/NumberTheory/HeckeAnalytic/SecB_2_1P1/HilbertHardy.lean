module

public import PaperLib.Analysis.Complex.HalfPlaneHardy.HardySpace
public import PaperLib.Analysis.UpperHalfSpaceCarleson.Defs
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_2_1P1.HalfPlaneHardy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction

import PaperLib.Analysis.Complex.HalfPlaneHardy.SzegoJensen
import PaperLib.Analysis.UpperHalfSpaceCarleson.QSpaceHardy
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hilbert Hardy Space `H²(ℂ_{<a})`: Boundary Trace, Representations, and Uniqueness

This module develops the Hilbert-space theory of the left half-plane Hardy space `H²(ℂ_{<a})`
(`Complex.LeftHalfPlaneHardySpace a 2`), establishing:

1. **Vertical `L²(ℝ)` slices and exact inner-product identity**:
   For `σ₁ ≤ σ₂ < a`, the vertical slices `sliceLpTwo Φ hσ` satisfy the exact midpoint identity
   `⟪sliceLpTwo Φ hσ₂, sliceLpTwo Φ hσ₁⟫_ℂ = ((‖sliceLpTwo Φ hσm‖ ^ 2 : ℝ) : ℂ)` (where
   `σ_m = (σ₁ + σ₂) / 2`), proved by analytic continuation of a vertical integral on an open strip
   using Cauchy's integral formula and Tonelli's theorem. Consequently, the `L²(ℝ)` slices form a
   Cauchy family as `σ → a⁻`.
2. **Boundary `L²(ℝ)` trace, linear isometry, and `InnerProductSpace`**:
   The boundary limit `boundaryLpTwo Φ : Lp ℂ 2 (volume : Measure ℝ)` and representative
   `boundaryFunTwo Φ` satisfy `‖boundaryLpTwo Φ‖ = ‖Φ‖`, `eLpNorm_boundaryFunTwo_eq`, and induce
   a genuine `InnerProductSpace ℂ (LeftHalfPlaneHardySpace a 2)` structure compatible with the
   existing Banach norm.
3. **Boundary (`a' = a`) Poisson/Cauchy representations and a.e. horizontal limits**:
   Passing `a' → a⁻` yields the boundary Poisson integral and interior/exterior Cauchy integral
   formulas, and Lebesgue-point Poisson convergence gives a.e. horizontal boundary convergence
   `Φ (σ + i y) → boundaryFunTwo Φ y` as `σ → a⁻`.
4. **Cayley pullback and boundary uniqueness**:
   Reflection `s ↦ Φ (a - s)` belongs to `Complex.IsRightHalfPlaneHardy` at abscissa `0`, giving
   the Cayley pullback to `TauCeti.HardySpace` and a.e. boundary nonvanishing / uniqueness on
   positive-measure sets.
5. **Concrete witnesses**:
   Rational functions `s ↦ (s - (a + d))⁻¹` (`d > 0`) in `LeftHalfPlaneHardySpace a 2` with
   exact inner product `2π / (d₁ + d₂)` and norm squared `π / d`.

## Main declarations

* `MeasureTheory.poissonKernel_real_eq_poissonKernelRight`.
* `Complex.LeftHalfPlaneHardySpace.sliceLpTwo`,
  `Complex.LeftHalfPlaneHardySpace.inner_sliceLpTwo_eq_sq`,
  `Complex.LeftHalfPlaneHardySpace.norm_sliceLpTwo_sub_sq_eq`.
* `Complex.LeftHalfPlaneHardySpace.boundaryLpTwo`,
  `Complex.LeftHalfPlaneHardySpace.tendsto_sliceLpTwo_boundaryLpTwo`,
  `Complex.LeftHalfPlaneHardySpace.boundaryFunTwo`,
  `Complex.LeftHalfPlaneHardySpace.norm_boundaryLpTwo_eq`,
  `Complex.LeftHalfPlaneHardySpace.eLpNorm_boundaryFunTwo_eq`,
  `Complex.LeftHalfPlaneHardySpace.integral_norm_sq_boundaryFunTwo_eq`,
  `Complex.LeftHalfPlaneHardySpace.tendsto_eLpNorm_vertical_sub_boundaryFunTwo`,
  `Complex.LeftHalfPlaneHardySpace.boundaryLpTwoIsometry`,
  `Complex.LeftHalfPlaneHardySpace.boundaryLpTwoCLM`,
  `Complex.LeftHalfPlaneHardySpace.instInner`,
  `Complex.LeftHalfPlaneHardySpace.instInnerProductSpace`,
  `Complex.LeftHalfPlaneHardySpace.inner_eq_integral_boundaryFunTwo`,
  `Complex.LeftHalfPlaneHardySpace.inner_eq_lim_vertical`.
* `Complex.LeftHalfPlaneHardySpace.integrable_poissonKernelRight_mul_boundaryFunTwo`,
  `Complex.LeftHalfPlaneHardySpace.eq_integral_poissonKernelRight_boundaryFunTwo`,
  `Complex.LeftHalfPlaneHardySpace.integrable_div_sub_boundaryFunTwo`,
  `Complex.LeftHalfPlaneHardySpace.cauchy_integral_boundaryFunTwo_of_re_lt`,
  `Complex.LeftHalfPlaneHardySpace.cauchy_integral_boundaryFunTwo_of_re_gt`,
  `Complex.LeftHalfPlaneHardySpace.ae_tendsto_boundaryFunTwo`.
* `Complex.LeftHalfPlaneHardySpace.isRightHalfPlaneHardy_flip`,
  `Complex.LeftHalfPlaneHardySpace.exists_hardySpace_pullback_leftHalfPlane`,
  `Complex.LeftHalfPlaneHardySpace.ae_ne_zero_boundaryFunTwo`,
  `Complex.LeftHalfPlaneHardySpace.eq_zero_of_ae_eq_zero_on_pos_measure_boundaryFunTwo`,
  `Complex.LeftHalfPlaneHardySpace.eq_zero_of_eq_zero_on_Ioo_boundaryFunTwo`.
* `Complex.hardyTwoInvSub`, `Complex.inner_hardyTwoInvSub`, `Complex.norm_sq_hardyTwoInvSub`.

## Source correspondence

Standalone reusable Hilbert-space boundary theory for `H²(ℂ_{<a})`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Interval

namespace MeasureTheory

/-- On `E = ℝ`, the Euclidean Poisson kernel `MeasureTheory.poissonKernel` equals
`Real.poissonKernelRight`. -/
theorem poissonKernel_real_eq_poissonKernelRight (D t : ℝ) :
    poissonKernel (E := ℝ) D t = Real.poissonKernelRight D t := by
  rw [poissonKernel_def, Real.poissonKernelRight_apply, Module.finrank_self]
  norm_num
  simp only [Real.rpow_neg_one, div_eq_mul_inv, mul_inv]
  ring

end MeasureTheory

namespace Complex

namespace LeftHalfPlaneHardySpace

/-- Scoped `Fact (1 ≤ (2 : ℝ))` instance for Hardy-space theorems on `H²(ℂ_{<a})`. -/
scoped instance instFactOneLeTwoReal : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩

private lemma ofReal_two_eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num

private lemma nhdsLT_neBot (a : ℝ) : (𝓝[<] a).NeBot := nhdsWithin_Iio_neBot (le_refl a)

/-! ### Part 1: Vertical `L²(ℝ)` Slices and Exact Inner-Product Identity -/

section VerticalSlices

variable {a : ℝ}

/-- The vertical slice `y ↦ Φ (σ + i y)` as an element of `Lp ℂ 2 (volume : Measure ℝ)`
for `σ < a`. -/
def sliceLpTwo (Φ : LeftHalfPlaneHardySpace a 2) {σ : ℝ} (hσ : σ < a) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (by simpa only [ofReal_two_eq] using Φ.memLp_vertical hσ :
    MemLp (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) 2 volume).toLp
    (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I))

/-- Definitional formula for `sliceLpTwo`. -/
theorem sliceLpTwo_def (Φ : LeftHalfPlaneHardySpace a 2) {σ : ℝ} (hσ : σ < a) :
    sliceLpTwo Φ hσ =
      (by simpa only [ofReal_two_eq] using Φ.memLp_vertical hσ :
        MemLp (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) 2 volume).toLp
        (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) := rfl

/-- A.e. equality between the `Lp` representative of `sliceLpTwo Φ hσ` and the pointwise
vertical slice `y ↦ Φ (σ + i y)`. -/
theorem sliceLpTwo_ae_eq (Φ : LeftHalfPlaneHardySpace a 2) {σ : ℝ} (hσ : σ < a) :
    (sliceLpTwo Φ hσ : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I) :=
  MemLp.coeFn_toLp _

/-- Squared `L²` norm of `sliceLpTwo Φ hσ` as the Lebesgue integral of `‖Φ (σ + i y)‖²`. -/
theorem norm_sliceLpTwo_sq_eq (Φ : LeftHalfPlaneHardySpace a 2) {σ : ℝ} (hσ : σ < a) :
    ‖sliceLpTwo Φ hσ‖ ^ 2 = ∫ y : ℝ, ‖Φ ((σ : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae ((sliceLpTwo_ae_eq Φ hσ).mono fun y hy ↦ by dsimp only; rw [hy])

/-- Each vertical `L²` slice norm is bounded by the Hardy norm `‖Φ‖`. -/
theorem norm_sliceLpTwo_le (Φ : LeftHalfPlaneHardySpace a 2) {σ : ℝ} (hσ : σ < a) :
    ‖sliceLpTwo Φ hσ‖ ≤ ‖Φ‖ := by
  rw [Lp.norm_def, norm_eq_toReal]
  refine ENNReal.toReal_mono Φ.enorm_ne_top ?_
  rw [eLpNorm_congr_ae (sliceLpTwo_ae_eq Φ hσ), ← ofReal_two_eq]
  exact eLpNorm_vertical_le_leftHalfPlaneHardyENorm hσ

@[simp] theorem sliceLpTwo_zero {σ : ℝ} (hσ : σ < a) :
    sliceLpTwo (0 : LeftHalfPlaneHardySpace a 2) hσ = 0 :=
  Lp.ext ((sliceLpTwo_ae_eq _ hσ).trans (Lp.coeFn_zero ℂ 2 volume).symm)

@[simp] theorem sliceLpTwo_neg (Φ : LeftHalfPlaneHardySpace a 2) {σ : ℝ} (hσ : σ < a) :
    sliceLpTwo (-Φ) hσ = -sliceLpTwo Φ hσ := by
  refine Lp.ext ((sliceLpTwo_ae_eq (-Φ) hσ).trans ?_)
  filter_upwards [sliceLpTwo_ae_eq Φ hσ, Lp.coeFn_neg (sliceLpTwo Φ hσ)] with y hy hneg
  rw [hneg, Pi.neg_apply, hy]; rfl

@[simp] theorem sliceLpTwo_add (Φ Ψ : LeftHalfPlaneHardySpace a 2) {σ : ℝ} (hσ : σ < a) :
    sliceLpTwo (Φ + Ψ) hσ = sliceLpTwo Φ hσ + sliceLpTwo Ψ hσ := by
  refine Lp.ext ((sliceLpTwo_ae_eq (Φ + Ψ) hσ).trans ?_)
  filter_upwards [sliceLpTwo_ae_eq Φ hσ, sliceLpTwo_ae_eq Ψ hσ,
    Lp.coeFn_add (sliceLpTwo Φ hσ) (sliceLpTwo Ψ hσ)] with y hΦ hΨ hadd
  rw [hadd, Pi.add_apply, hΦ, hΨ]; rfl

@[simp] theorem sliceLpTwo_sub (Φ Ψ : LeftHalfPlaneHardySpace a 2) {σ : ℝ} (hσ : σ < a) :
    sliceLpTwo (Φ - Ψ) hσ = sliceLpTwo Φ hσ - sliceLpTwo Ψ hσ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sliceLpTwo_add, sliceLpTwo_neg]

@[simp] theorem sliceLpTwo_smul (c : ℂ) (Φ : LeftHalfPlaneHardySpace a 2) {σ : ℝ} (hσ : σ < a) :
    sliceLpTwo (c • Φ) hσ = c • sliceLpTwo Φ hσ := by
  refine Lp.ext ((sliceLpTwo_ae_eq (c • Φ) hσ).trans ?_)
  filter_upwards [sliceLpTwo_ae_eq Φ hσ, Lp.coeFn_smul c (sliceLpTwo Φ hσ)] with y hΦ hsmul
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hΦ]; rfl

/-- Integral formula for the `L²(ℝ)` inner product of two vertical slices. -/
theorem inner_sliceLpTwo_eq (Φ Ψ : LeftHalfPlaneHardySpace a 2) {σ₂ σ₁ : ℝ}
    (hσ₂ : σ₂ < a) (hσ₁ : σ₁ < a) :
    ⟪sliceLpTwo Φ hσ₂, sliceLpTwo Ψ hσ₁⟫_ℂ =
      ∫ y : ℝ, starRingEnd ℂ (Φ ((σ₂ : ℂ) + (y : ℂ) * I)) * Ψ ((σ₁ : ℂ) + (y : ℂ) * I) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [sliceLpTwo_ae_eq Φ hσ₂, sliceLpTwo_ae_eq Ψ hσ₁] with y h1 h2
  simp [h1, h2, mul_comm]

/-- Cauchy-Schwarz on `[0, 2π]` scaled by `c / (2π)`. -/
private lemma inv_two_pi_mul_integral_le {φ : ℝ → ℝ} (hφ : Continuous φ) {c : ℝ} (hc : 0 ≤ c) :
    (2 * Real.pi)⁻¹ * (c * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ) ≤
      (c / Real.sqrt (2 * Real.pi)) * Real.sqrt (∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ ^ 2) := by
  set A : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ
  have h0 : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (φ θ - A) ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ φ θ ^ 2) volume 0 (2 * Real.pi) :=
    (hφ.pow 2).intervalIntegrable 0 (2 * Real.pi)
  have h2 : IntervalIntegrable (fun θ : ℝ ↦ -(2 * A) * φ θ) volume 0 (2 * Real.pi) :=
    (continuous_const.mul hφ).intervalIntegrable 0 (2 * Real.pi)
  have hA : ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ = (2 * Real.pi) * A := by
    dsimp only [A]; field_simp [Real.two_pi_pos.ne']
  have hexp : ∫ θ in (0 : ℝ)..(2 * Real.pi), (φ θ - A) ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ ^ 2) - (2 * Real.pi) * A ^ 2 := by
    rw [show (fun θ : ℝ ↦ (φ θ - A) ^ 2) = fun θ ↦ (φ θ ^ 2 + -(2 * A) * φ θ) + A ^ 2 by
        ext θ; ring,
      intervalIntegral.integral_add (h1.add h2) (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, hA]; ring
  have hcs : (∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ) ^ 2 ≤
      (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ ^ 2 := by
    have hA2 : (2 * Real.pi) * A ^ 2 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ ^ 2 := by linarith
    rw [hA, mul_pow]; nlinarith [Real.two_pi_pos]
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt Real.two_pi_pos.le
  have hsr : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  have hA_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ ≤
      Real.sqrt (2 * Real.pi) * Real.sqrt (∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ ^ 2) := by
    rw [← Real.sqrt_mul Real.two_pi_pos.le]; exact Real.le_sqrt_of_sq_le hcs
  calc (2 * Real.pi)⁻¹ * (c * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ)
      ≤ (Real.sqrt (2 * Real.pi) ^ 2)⁻¹ * (c * (Real.sqrt (2 * Real.pi) *
          Real.sqrt (∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ ^ 2))) := by rw [hsq]; gcongr
    _ = (c / Real.sqrt (2 * Real.pi)) * Real.sqrt (∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ ^ 2) := by
          field_simp [hsr]

/-- Circle-integral norm estimate for `((w - z) ^ k)⁻¹ • f w` on `C(c, r)` when
`dist z c ≤ r / 2`. -/
private lemma inv_two_pi_norm_circleIntegral_le {f : ℂ → ℂ} {c z : ℂ} {r : ℝ} (k : ℕ)
    (hr : 0 < r) (hf : ContinuousOn f (sphere c r)) (hz : dist z c ≤ r / 2) :
    (2 * Real.pi)⁻¹ * ‖∮ w in C(c, r), ((w - z) ^ k)⁻¹ • f w‖ ≤
      (((2 / r) ^ k * r) / Real.sqrt (2 * Real.pi)) *
        Real.sqrt (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap c r θ)‖ ^ 2) := by
  have hcont_c : Continuous (fun θ : ℝ ↦ f (circleMap c r θ)) :=
    hf.comp_continuous (continuous_circleMap c r) fun θ ↦ by simp [abs_of_pos hr]
  have hcont_d : Continuous (deriv (circleMap c r)) := by
    rw [show deriv (circleMap c r) = fun θ ↦ circleMap 0 r θ * I from funext (deriv_circleMap c r)]
    fun_prop
  have hd_norm : ∀ θ : ℝ, ‖deriv (circleMap c r) θ‖ = r := fun θ ↦ by
    rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hr]
  have hdist_ge : ∀ θ : ℝ, r / 2 ≤ ‖circleMap c r θ - z‖ := fun θ ↦ by
    have hsp : ‖circleMap c r θ - c‖ = r := by simp [abs_of_pos hr]
    have htri := norm_add_le (circleMap c r θ - z) (z - c)
    rw [show (circleMap c r θ - z) + (z - c) = circleMap c r θ - c by ring, hsp,
      ← dist_eq_norm z c] at htri; linarith
  have hne_cm : ∀ θ : ℝ, circleMap c r θ - z ≠ 0 := fun θ ↦
    norm_pos_iff.mp (lt_of_lt_of_le (half_pos hr) (hdist_ge θ))
  have hcont_int : Continuous (fun θ : ℝ ↦
      deriv (circleMap c r) θ • (((circleMap c r θ - z) ^ k)⁻¹ • f (circleMap c r θ))) :=
    hcont_d.smul (((((continuous_circleMap c r).sub continuous_const).pow k).inv₀
      fun θ ↦ pow_ne_zero k (hne_cm θ)).smul hcont_c)
  have hmono : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (circleMap c r) θ • (((circleMap c r θ - z) ^ k)⁻¹ • f (circleMap c r θ))‖ ≤
      ((2 / r) ^ k * r) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap c r θ)‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hcont_int.intervalIntegrable 0 (2 * Real.pi) |>.norm)
      ((continuous_const.mul hcont_c.norm).intervalIntegrable 0 (2 * Real.pi)) fun θ _ ↦ ?_
    rw [norm_smul, norm_smul, hd_norm θ, norm_inv, norm_pow]
    have hinv : ‖circleMap c r θ - z‖⁻¹ ≤ 2 / r := by
      rw [← one_div, div_le_div_iff₀ (lt_of_lt_of_le (half_pos hr) (hdist_ge θ)) hr]
      linarith [hdist_ge θ]
    have hpow : (‖circleMap c r θ - z‖ ^ k)⁻¹ ≤ (2 / r) ^ k := by
      rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hinv k
    calc r * ((‖circleMap c r θ - z‖ ^ k)⁻¹ * ‖f (circleMap c r θ)‖)
        ≤ r * ((2 / r) ^ k * ‖f (circleMap c r θ)‖) := by gcongr
      _ = ((2 / r) ^ k * r) * ‖f (circleMap c r θ)‖ := by ring
  rw [circleIntegral]
  exact (mul_le_mul_of_nonneg_left
    ((intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans hmono)
    (by positivity)).trans (inv_two_pi_mul_integral_le hcont_c.norm (by positivity))

/-- Cauchy circle bound for `‖f z‖` and `‖deriv f z‖` on `closedBall c (r / 2)` when `f` is
holomorphic on `closedBall c r` (`r > 0`). -/
private lemma norm_and_deriv_le_sqrt_circleIntegral {f : ℂ → ℂ} {c z : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (closedBall c r)) (hz : dist z c ≤ r / 2) :
    ‖f z‖ ≤ (2 / Real.sqrt (2 * Real.pi)) *
        Real.sqrt (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap c r θ)‖ ^ 2) ∧
      ‖deriv f z‖ ≤ (4 / (r * Real.sqrt (2 * Real.pi))) *
        Real.sqrt (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap c r θ)‖ ^ 2) := by
  have hzb : z ∈ ball c r := mem_ball.mpr (hz.trans_lt (half_lt_self hr))
  have hsf := hf.continuousOn.mono sphere_subset_closedBall
  have h2piI_ne : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hnorm_2piI : ‖(2 * Real.pi * I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  constructor
  · have hcf := hf.circleIntegral_sub_inv_smul hzb
    have hfeq : f z = (2 * Real.pi * I : ℂ)⁻¹ * ∮ w in C(c, r), ((w - z) ^ 1)⁻¹ • f w := by
      simp_rw [pow_one]; rw [hcf, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul]
    rw [hfeq, norm_mul, hnorm_2piI]
    simpa [pow_one, div_mul_cancel₀ _ hr.ne'] using inv_two_pi_norm_circleIntegral_le 1 hr hsf hz
  · have hcf := hf.circleIntegral_one_div_sub_pow_smul 1 hzb
    simp only [Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one, one_div] at hcf
    have hfeq : deriv f z = (2 * Real.pi * I : ℂ)⁻¹ *
        ∮ w in C(c, r), ((w - z) ^ 2)⁻¹ • f w := by
      rw [hcf, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul]
    rw [hfeq, norm_mul, hnorm_2piI]
    have hpre : (2 / r) ^ 2 * r / Real.sqrt (2 * Real.pi) = 4 / (r * Real.sqrt (2 * Real.pi)) := by
      field_simp [hr.ne']; ring
    simpa only [hpre] using inv_two_pi_norm_circleIntegral_le 2 hr hsf hz

private lemma mul_cos_le_abs (r θ : ℝ) : r * Real.cos θ ≤ |r| := by
  calc r * Real.cos θ ≤ |r * Real.cos θ| := le_abs_self _
    _ = |r| * |Real.cos θ| := abs_mul _ _
    _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)
    _ = |r| := mul_one _

/-- Tonelli integrability of `y ↦ ∫ θ in 0..2π, ‖Φ (circleMap (c₀ + y * I) r θ)‖ ^ 2`
when `c₀.re + |r| < a`. -/
private lemma integrable_circleIntegral_norm_sq (Φ : LeftHalfPlaneHardySpace a 2)
    {c₀ : ℂ} {r : ℝ} (hca : c₀.re + |r| < a) :
    Integrable (fun y : ℝ ↦
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Φ (circleMap (c₀ + (y : ℂ) * I) r θ)‖ ^ 2) volume := by
  let μθ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have : IsFiniteMeasure μθ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let G : ℝ × ℝ → ℝ := fun q ↦ ‖Φ (circleMap (c₀ + (q.2 : ℂ) * I) r q.1)‖ ^ 2
  have hmem : ∀ q : ℝ × ℝ, circleMap (c₀ + (q.2 : ℂ) * I) r q.1 ∈ leftHalfPlane a := fun q ↦ by
    change (circleMap (c₀ + (q.2 : ℂ) * I) r q.1).re < a
    rw [circleMap, add_re, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
      sub_self, add_zero]
    linarith [mul_cos_le_abs r q.1]
  have hcont : Continuous G := (Φ.continuousOn.comp_continuous (by
    change Continuous fun q : ℝ × ℝ ↦
      (c₀ + (q.2 : ℂ) * I) + (r : ℂ) * Complex.exp ((q.1 : ℂ) * I)
    fun_prop) hmem).norm.pow 2
  have hslice_int : ∀ θ : ℝ, Integrable (fun y : ℝ ↦ G (θ, y)) volume ∧
      ∫ y : ℝ, G (θ, y) ≤ ‖Φ‖ ^ 2 := fun θ ↦ by
    let σθ : ℝ := c₀.re + r * Real.cos θ
    have hσθ : σθ < a := by dsimp only [σθ]; linarith [mul_cos_le_abs r θ]
    let y₀ : ℝ := c₀.im + r * Real.sin θ
    have hrew : ∀ y : ℝ, G (θ, y) = ‖Φ ((σθ : ℂ) + ((y + y₀ : ℝ) : ℂ) * I)‖ ^ 2 := fun y ↦ by
      dsimp only [G]; congr 3; rw [circleMap]
      apply Complex.ext
      · simp [σθ, Complex.exp_mul_I, ← Complex.ofReal_cos]
      · simp [y₀, Complex.exp_mul_I, ← Complex.ofReal_sin]; ring
    have hbase : Integrable (fun u : ℝ ↦ ‖Φ ((σθ : ℂ) + (u : ℂ) * I)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm
        (Φ.continuous_vertical hσθ).aestronglyMeasurable).mp
        (by simpa only [ofReal_two_eq] using Φ.memLp_vertical hσθ)
    refine ⟨(hbase.comp_add_right y₀).congr (.of_forall fun y ↦ (hrew y).symm), ?_⟩
    have heq_int : ∫ y : ℝ, G (θ, y) = ∫ u : ℝ, ‖Φ ((σθ : ℂ) + (u : ℂ) * I)‖ ^ 2 := by
      simp_rw [hrew]
      exact integral_add_right_eq_self (fun u : ℝ ↦ ‖Φ ((σθ : ℂ) + (u : ℂ) * I)‖ ^ 2) y₀
    rw [heq_int, ← Φ.norm_sliceLpTwo_sq_eq hσθ]
    exact pow_le_pow_left₀ (norm_nonneg _) (Φ.norm_sliceLpTwo_le hσθ) 2
  have hprod_int : Integrable G (μθ.prod volume) := by
    rw [integrable_prod_iff hcont.aestronglyMeasurable]
    refine ⟨.of_forall fun θ ↦ (hslice_int θ).1, ?_⟩
    have hGnn : ∀ q : ℝ × ℝ, 0 ≤ G q := fun _ ↦ sq_nonneg _
    have hm : AEStronglyMeasurable (fun θ : ℝ ↦ ∫ y : ℝ, ‖G (θ, y)‖) μθ :=
      (hcont.norm.aestronglyMeasurable (μ := μθ.prod volume)).integral_prod_right'
    refine Integrable.of_bound hm (‖Φ‖ ^ 2) (.of_forall fun θ ↦ ?_)
    simp_rw [Real.norm_of_nonneg (hGnn _),
      Real.norm_of_nonneg (integral_nonneg fun y ↦ hGnn (_, y))]
    exact (hslice_int θ).2
  refine hprod_int.integral_prod_right.congr (.of_forall fun y ↦ ?_)
  dsimp only [G, μθ]; rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]

/-- **Exact midpoint inner-product identity on `H²(ℂ_{<a})`**: for `σ₁ ≤ σ₂ < a` and
`σₘ = (σ₁ + σ₂) / 2`,
`⟪sliceLpTwo Φ hσ₂, sliceLpTwo Φ hσ₁⟫_ℂ = ((‖sliceLpTwo Φ hσₘ‖ ^ 2 : ℝ) : ℂ)`. -/
theorem inner_sliceLpTwo_eq_sq (Φ : LeftHalfPlaneHardySpace a 2) {σ₁ σ₂ : ℝ}
    (hσ₁₂ : σ₁ ≤ σ₂) (hσ₂ : σ₂ < a) :
    ⟪sliceLpTwo Φ hσ₂, sliceLpTwo Φ (hσ₁₂.trans_lt hσ₂)⟫_ℂ =
      ((‖sliceLpTwo Φ (show (σ₁ + σ₂) / 2 < a by linarith)‖ ^ 2 : ℝ) : ℂ) := by
  have hσ₁ : σ₁ < a := hσ₁₂.trans_lt hσ₂
  have hσm : (σ₁ + σ₂) / 2 < a := by linarith
  let Ψ : ℂ → ℂ := fun z ↦ star (Φ (star z))
  have hΨ_diff : DifferentiableOn ℂ Ψ (leftHalfPlane a) := fun z hz ↦
    (differentiableAt_star_conj_iff.mpr (Φ.differentiableOn.differentiableAt
      ((isOpen_leftHalfPlane a).mem_nhds
        (by simpa [mem_leftHalfPlane_iff] using hz)))).differentiableWithinAt
  have hderivΨ : ∀ {z : ℂ}, z ∈ leftHalfPlane a → deriv Ψ z = star (deriv Φ (star z)) :=
    fun {z} hz ↦ by
      have hzs : star z ∈ leftHalfPlane a := by simpa [mem_leftHalfPlane_iff] using hz
      have hd := (Φ.differentiableOn.differentiableAt
        ((isOpen_leftHalfPlane a).mem_nhds hzs)).hasDerivAt.star_conj
      simpa [Ψ, Function.comp_def] using hd.deriv
  have hΨ_cont : ContinuousOn Ψ (leftHalfPlane a) := hΨ_diff.continuousOn
  let S : Set ℂ := {w : ℂ | σ₂ - a < w.re ∧ w.re < a - σ₁}
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hS_conv : Convex ℝ S :=
    (convex_Ioo (σ₂ - a) (a - σ₁)).linear_preimage Complex.reCLM.toLinearMap
  let G : ℂ → ℂ := fun w ↦
    ∫ y : ℝ, Ψ ((σ₂ : ℂ) - w - (y : ℂ) * I) * Φ ((σ₁ : ℂ) + w + (y : ℂ) * I)
  have h_mem_1 : ∀ {w : ℂ}, w ∈ S → ∀ y : ℝ, (σ₁ : ℂ) + w + (y : ℂ) * I ∈ leftHalfPlane a :=
    fun {w} hw y ↦ by change ((σ₁ : ℂ) + w + (y : ℂ) * I).re < a; simp; linarith [hw.2]
  have h_mem_2 : ∀ {w : ℂ}, w ∈ S → ∀ y : ℝ, (σ₂ : ℂ) - w - (y : ℂ) * I ∈ leftHalfPlane a :=
    fun {w} hw y ↦ by change ((σ₂ : ℂ) - w - (y : ℂ) * I).re < a; simp; linarith [hw.1]
  have h_int_w : ∀ {w : ℂ}, w ∈ S →
      Integrable (fun y : ℝ ↦ Ψ ((σ₂ : ℂ) - w - (y : ℂ) * I) *
        Φ ((σ₁ : ℂ) + w + (y : ℂ) * I)) volume := fun {w} hw ↦ by
    have hm₁ : MemLp (fun y : ℝ ↦ Φ (((σ₁ + w.re : ℝ) : ℂ) + (y : ℂ) * I)) 2 volume := by
      simpa only [ofReal_two_eq] using Φ.memLp_vertical (show σ₁ + w.re < a by linarith [hw.2])
    have hm₂ : MemLp (fun y : ℝ ↦ Φ (((σ₂ - w.re : ℝ) : ℂ) + (y : ℂ) * I)) 2 volume := by
      simpa only [ofReal_two_eq] using Φ.memLp_vertical (show σ₂ - w.re < a by linarith [hw.1])
    have h1_memLp : MemLp (fun y : ℝ ↦ Φ ((σ₁ : ℂ) + w + (y : ℂ) * I)) 2 volume := by
      rw [show (fun y : ℝ ↦ Φ ((σ₁ : ℂ) + w + (y : ℂ) * I)) =
          fun y : ℝ ↦ Φ (((σ₁ + w.re : ℝ) : ℂ) + ((y + w.im : ℝ) : ℂ) * I) by
        ext y; congr 1; apply Complex.ext; { simp }; simp; ring]
      exact hm₁.comp_measurePreserving (measurePreserving_add_right volume w.im)
    have h2_memLp : MemLp (fun y : ℝ ↦ Ψ ((σ₂ : ℂ) - w - (y : ℂ) * I)) 2 volume := by
      rw [show (fun y : ℝ ↦ Ψ ((σ₂ : ℂ) - w - (y : ℂ) * I)) =
          fun y : ℝ ↦ star (Φ (((σ₂ - w.re : ℝ) : ℂ) + ((y + w.im : ℝ) : ℂ) * I)) by
        ext y; dsimp only [Ψ]; congr 2; apply Complex.ext; { simp }; simp; ring]
      exact (hm₂.comp_measurePreserving (measurePreserving_add_right volume w.im)).star
    exact h2_memLp.integrable_mul h1_memLp
  have hG_diff : DifferentiableOn ℂ G S := fun w₀ hw₀ ↦ by
    let d : ℝ := min (a - (σ₁ + w₀.re)) (a - (σ₂ - w₀.re))
    have hd : 0 < d := lt_min (by linarith [hw₀.2]) (by linarith [hw₀.1])
    let r : ℝ := d / 2
    let ρ : ℝ := r / 2
    have hr : 0 < r := half_pos hd
    have hρ : 0 < ρ := half_pos hr
    have hr₁ : σ₁ + w₀.re + r < a := by
      dsimp only [r, d]; linarith [min_le_left (a - (σ₁ + w₀.re)) (a - (σ₂ - w₀.re))]
    have hr₂ : σ₂ - w₀.re + r < a := by
      dsimp only [r, d]; linarith [min_le_right (a - (σ₁ + w₀.re)) (a - (σ₂ - w₀.re))]
    have hball_S : ball w₀ ρ ⊆ S := fun w hw ↦ by
      have hre : |w.re - w₀.re| < ρ :=
        (abs_re_le_norm (w - w₀)).trans_lt (by simpa [dist_eq_norm] using hw)
      have hρr : ρ < r := by dsimp [ρ]; linarith
      constructor <;> linarith [(abs_lt.mp hre).1, (abs_lt.mp hre).2]
    let F : ℂ → ℝ → ℂ := fun w y ↦
      Ψ ((σ₂ : ℂ) - w - (y : ℂ) * I) * Φ ((σ₁ : ℂ) + w + (y : ℂ) * I)
    let F' : ℂ → ℝ → ℂ := fun w y ↦
      -(deriv Ψ ((σ₂ : ℂ) - w - (y : ℂ) * I)) * Φ ((σ₁ : ℂ) + w + (y : ℂ) * I) +
        Ψ ((σ₂ : ℂ) - w - (y : ℂ) * I) * deriv Φ ((σ₁ : ℂ) + w + (y : ℂ) * I)
    let H₁ : ℝ → ℝ := fun y ↦ Real.sqrt (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖Φ (circleMap ((σ₁ : ℂ) + w₀ + (y : ℂ) * I) r θ)‖ ^ 2)
    let H₂ : ℝ → ℝ := fun y ↦ Real.sqrt (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖Φ (circleMap ((σ₂ : ℂ) - star w₀ + (y : ℂ) * I) r θ)‖ ^ 2)
    have hH₁_int : Integrable (fun y ↦ H₁ y ^ 2) volume := by
      have hca : ((σ₁ : ℂ) + w₀).re + |r| < a := by
        rw [abs_of_pos hr]; simpa [add_re, ofReal_re] using hr₁
      refine (integrable_circleIntegral_norm_sq Φ hca).congr (.of_forall fun y ↦ ?_)
      dsimp only [H₁]
      rw [Real.sq_sqrt (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _),
        add_assoc]
    have hH₂_int : Integrable (fun y ↦ H₂ y ^ 2) volume := by
      have hca : ((σ₂ : ℂ) - star w₀).re + |r| < a := by
        rw [abs_of_pos hr, sub_re, ofReal_re, Complex.star_def, Complex.conj_re]; exact hr₂
      refine (integrable_circleIntegral_norm_sq Φ hca).congr (.of_forall fun y ↦ ?_)
      dsimp only [H₂]
      rw [Real.sq_sqrt (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)]
    let C₀ : ℝ := 2 / Real.sqrt (2 * Real.pi)
    let C₁ : ℝ := 4 / (r * Real.sqrt (2 * Real.pi))
    let C : ℝ := C₀ * C₁
    let bound : ℝ → ℝ := fun y ↦ C * (H₁ y ^ 2 + H₂ y ^ 2)
    have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) volume :=
      Filter.eventually_of_mem (ball_mem_nhds w₀ hρ) fun w hw ↦
        ((hΨ_cont.comp_continuous (by fun_prop) fun y ↦ h_mem_2 (hball_S hw) y).mul
          (Φ.continuousOn.comp_continuous (by fun_prop)
            fun y ↦ h_mem_1 (hball_S hw) y)).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' w₀) volume := by
      have hdΦ := (Φ.differentiableOn.deriv (isOpen_leftHalfPlane a)).continuousOn
      have hdΨ := (hΨ_diff.deriv (isOpen_leftHalfPlane a)).continuousOn
      exact ((((hdΨ.comp_continuous (by fun_prop) fun y ↦ h_mem_2 hw₀ y).neg.mul
        (Φ.continuousOn.comp_continuous (by fun_prop) fun y ↦ h_mem_1 hw₀ y)).add
        ((hΨ_cont.comp_continuous (by fun_prop) fun y ↦ h_mem_2 hw₀ y).mul
          (hdΦ.comp_continuous (by fun_prop) fun y ↦ h_mem_1 hw₀ y)))).aestronglyMeasurable
    have h_bound : ∀ᵐ y ∂volume, ∀ w ∈ ball w₀ ρ, ‖F' w y‖ ≤ bound y := ae_of_all _ fun y w hw ↦ by
      have hwS : w ∈ S := hball_S hw
      have hcb : ∀ (c : ℂ), c.re + r < a → closedBall c r ⊆ leftHalfPlane a := fun c hca z hz ↦ by
        have hre : z.re - c.re ≤ r := (le_abs_self _).trans <| by
          simpa [sub_re] using (abs_re_le_norm (z - c)).trans (by simpa [dist_eq_norm] using hz)
        change z.re < a; linarith
      have hcb₁ : closedBall ((σ₁ : ℂ) + w₀ + (y : ℂ) * I) r ⊆ leftHalfPlane a := hcb _ <| by
        simpa [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero] using hr₁
      have hcb₂ : closedBall ((σ₂ : ℂ) - star w₀ + (y : ℂ) * I) r ⊆ leftHalfPlane a := hcb _ <| by
        simpa [sub_re, add_re, ofReal_re, Complex.star_def, Complex.conj_re, mul_re, I_re,
          mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] using hr₂
      have hd_ball : dist w w₀ ≤ r / 2 := (mem_ball.mp hw).le
      have hd₁ : dist ((σ₁ : ℂ) + w + (y : ℂ) * I) ((σ₁ : ℂ) + w₀ + (y : ℂ) * I) ≤ r / 2 := by
        simpa [dist_eq_norm, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub] using hd_ball
      have hd₂ : dist (star ((σ₂ : ℂ) - w - (y : ℂ) * I))
          ((σ₂ : ℂ) - star w₀ + (y : ℂ) * I) ≤ r / 2 := by
        rw [dist_eq_norm]
        have hdiff : star ((σ₂ : ℂ) - w - (y : ℂ) * I) - ((σ₂ : ℂ) - star w₀ + (y : ℂ) * I) =
            -(star (w - w₀)) := by apply Complex.ext <;> simp
        rwa [hdiff, norm_neg, norm_star, ← dist_eq_norm]
      obtain ⟨hΦ0, hΦ1⟩ := norm_and_deriv_le_sqrt_circleIntegral hr
        (Φ.differentiableOn.mono hcb₁) hd₁
      obtain ⟨hΨ0', hΨ1'⟩ := norm_and_deriv_le_sqrt_circleIntegral hr
        (Φ.differentiableOn.mono hcb₂) hd₂
      have hΨ0 : ‖Ψ ((σ₂ : ℂ) - w - (y : ℂ) * I)‖ ≤ C₀ * H₂ y := by
        simpa only [Ψ, norm_star] using hΨ0'
      have hΨ1 : ‖deriv Ψ ((σ₂ : ℂ) - w - (y : ℂ) * I)‖ ≤ C₁ * H₂ y := by
        rwa [hderivΨ (h_mem_2 hwS y), norm_star]
      have htri : ‖F' w y‖ ≤
          ‖deriv Ψ ((σ₂ : ℂ) - w - (y : ℂ) * I)‖ * ‖Φ ((σ₁ : ℂ) + w + (y : ℂ) * I)‖ +
            ‖Ψ ((σ₂ : ℂ) - w - (y : ℂ) * I)‖ * ‖deriv Φ ((σ₁ : ℂ) + w + (y : ℂ) * I)‖ := by
        dsimp only [F']; exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_neg, norm_mul])
      have hmul : H₁ y * H₂ y ≤ (H₁ y ^ 2 + H₂ y ^ 2) / 2 := by nlinarith [sq_nonneg (H₁ y - H₂ y)]
      calc ‖F' w y‖
          ≤ (C₁ * H₂ y) * (C₀ * H₁ y) + (C₀ * H₂ y) * (C₁ * H₁ y) :=
            htri.trans (add_le_add (mul_le_mul hΨ1 hΦ0 (norm_nonneg _) (by positivity))
              (mul_le_mul hΨ0 hΦ1 (norm_nonneg _) (by positivity)))
        _ = 2 * C * (H₁ y * H₂ y) := by dsimp only [C]; ring
        _ ≤ 2 * C * ((H₁ y ^ 2 + H₂ y ^ 2) / 2) := mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = bound y := by dsimp only [bound]; ring
    have h_diff : ∀ᵐ y ∂volume, ∀ w ∈ ball w₀ ρ, HasDerivAt (F · y) (F' w y) w :=
      ae_of_all _ fun y w hw ↦ by
        have hwS : w ∈ S := hball_S hw
        have hda₁ : HasDerivAt (fun u : ℂ ↦ (σ₁ : ℂ) + u + (y : ℂ) * I) 1 w :=
          (((hasDerivAt_const w (σ₁ : ℂ)).add (hasDerivAt_id w)).add_const
            ((y : ℂ) * I)).congr_deriv (by ring)
        have hda₂ : HasDerivAt (fun u : ℂ ↦ (σ₂ : ℂ) - u - (y : ℂ) * I) (-1) w :=
          (((hasDerivAt_const w (σ₂ : ℂ)).sub (hasDerivAt_id w)).sub_const
            ((y : ℂ) * I)).congr_deriv (by ring)
        have hΦa := Φ.differentiableOn.differentiableAt
          ((isOpen_leftHalfPlane a).mem_nhds (h_mem_1 hwS y))
        have hΨa := hΨ_diff.differentiableAt ((isOpen_leftHalfPlane a).mem_nhds (h_mem_2 hwS y))
        refine ((hΨa.hasDerivAt.comp w hda₂).mul (hΦa.hasDerivAt.comp w hda₁)).congr_deriv ?_
        dsimp only [F', Function.comp_def]; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w₀ hρ)
      hF_meas (h_int_w hw₀) hF'_meas h_bound ((hH₁_int.add hH₂_int).const_mul C)
      h_diff).2.differentiableAt.differentiableWithinAt
  have hG_anal : AnalyticOnNhd ℂ G S := hG_diff.analyticOnNhd hS_open
  have h0S : (0 : ℂ) ∈ S := by simp [S, hσ₁, hσ₂]
  have h_imag : ∀ v : ℝ, G ((v : ℂ) * I) = G 0 := fun v ↦ by
    have heq : ∀ y : ℝ,
        Ψ ((σ₂ : ℂ) - (v : ℂ) * I - (y : ℂ) * I) * Φ ((σ₁ : ℂ) + (v : ℂ) * I + (y : ℂ) * I) =
          Ψ ((σ₂ : ℂ) - 0 - ((y + v : ℝ) : ℂ) * I) *
            Φ ((σ₁ : ℂ) + 0 + ((y + v : ℝ) : ℂ) * I) := fun y ↦ by
      congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring
    dsimp only [G]; simp_rw [heq]
    exact integral_add_right_eq_self
      (fun u : ℝ ↦ Ψ ((σ₂ : ℂ) - 0 - (u : ℂ) * I) * Φ ((σ₁ : ℂ) + 0 + (u : ℂ) * I)) v
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), G w = G 0 := by
    let seq : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I
    have hlim : Tendsto seq atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (.of_forall fun n ↦
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹).ne')
          I_ne_zero)
      simpa [seq] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
          tendsto_natCast_atTop_atTop))).mul tendsto_const_nhds
    exact hlim.frequently (.of_forall fun n ↦ by simpa [seq] using h_imag ((n : ℝ) + 1)⁻¹)
  have hm_mem : (((σ₂ - σ₁) / 2 : ℝ) : ℂ) ∈ S := by
    simp only [S, Set.mem_ofPred_eq, ofReal_re]; constructor <;> linarith
  have heq_m := (hG_anal.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
    hS_conv.isPreconnected h0S hfreq) hm_mem
  have hG0 : G 0 = ⟪sliceLpTwo Φ hσ₂, sliceLpTwo Φ hσ₁⟫_ℂ := by
    rw [inner_sliceLpTwo_eq]; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [Ψ]; simp only [sub_zero, add_zero]; congr 2; apply Complex.ext <;> simp
  have hGm : G (((σ₂ - σ₁) / 2 : ℝ) : ℂ) = ((‖sliceLpTwo Φ hσm‖ ^ 2 : ℝ) : ℂ) := by
    have hint_real : Integrable (fun y : ℝ ↦
        ‖Φ (((σ₁ + σ₂) / 2 : ℝ) + (y : ℂ) * I)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Φ.continuous_vertical hσm).aestronglyMeasurable).mp
        (by simpa only [ofReal_two_eq] using Φ.memLp_vertical hσm)
    conv_rhs =>
      rw [norm_sliceLpTwo_sq_eq, ← Complex.ofRealCLM_apply,
        ← Complex.ofRealCLM.integral_comp_comm hint_real]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [Ψ, Complex.ofRealCLM_apply]
    have h1 : (σ₂ : ℂ) - (((σ₂ - σ₁) / 2 : ℝ) : ℂ) - (y : ℂ) * I =
        star ((((σ₁ + σ₂) / 2 : ℝ) : ℂ) + (y : ℂ) * I) := by
      apply Complex.ext; { simp; ring }; simp
    have h2 : (σ₁ : ℂ) + (((σ₂ - σ₁) / 2 : ℝ) : ℂ) + (y : ℂ) * I =
        (((σ₁ + σ₂) / 2 : ℝ) : ℂ) + (y : ℂ) * I := by
      apply Complex.ext; { simp; ring }; simp
    rw [h1, h2, star_star]
    simpa only [Complex.ofReal_pow, Complex.star_def] using Complex.conj_mul' _
  rw [← hG0, ← hGm]; exact heq_m.symm

/-- Exact polarization identity for the `L²(ℝ)` norm squared of the difference of two vertical
slices: `‖sliceLpTwo Φ hσ₁ - sliceLpTwo Φ hσ₂‖² = ‖sliceLpTwo Φ hσ₁‖² + ‖sliceLpTwo Φ hσ₂‖² -
2 * ‖sliceLpTwo Φ hσₘ‖²`. -/
theorem norm_sliceLpTwo_sub_sq_eq (Φ : LeftHalfPlaneHardySpace a 2) {σ₁ σ₂ : ℝ}
    (hσ₁₂ : σ₁ ≤ σ₂) (hσ₂ : σ₂ < a) :
    ‖sliceLpTwo Φ (hσ₁₂.trans_lt hσ₂) - sliceLpTwo Φ hσ₂‖ ^ 2 =
      ‖sliceLpTwo Φ (hσ₁₂.trans_lt hσ₂)‖ ^ 2 + ‖sliceLpTwo Φ hσ₂‖ ^ 2 -
        2 * ‖sliceLpTwo Φ (show (σ₁ + σ₂) / 2 < a by linarith)‖ ^ 2 := by
  have hinner := Φ.inner_sliceLpTwo_eq_sq hσ₁₂ hσ₂
  rw [norm_sub_sq (𝕜 := ℂ)]
  have hre : RCLike.re ⟪sliceLpTwo Φ (hσ₁₂.trans_lt hσ₂), sliceLpTwo Φ hσ₂⟫_ℂ =
      ‖sliceLpTwo Φ (show (σ₁ + σ₂) / 2 < a by linarith)‖ ^ 2 := by
    rw [← inner_conj_symm (sliceLpTwo Φ (hσ₁₂.trans_lt hσ₂)) (sliceLpTwo Φ hσ₂),
      RCLike.conj_re, hinner]; exact Complex.ofReal_re _
  rw [hre]; ring

/-- Vertical `L²(ℝ)` slice norms are nondecreasing in the abscissa `σ < a`. -/
theorem norm_sliceLpTwo_mono (Φ : LeftHalfPlaneHardySpace a 2) {σ₁ σ₂ : ℝ}
    (hσ₁₂ : σ₁ ≤ σ₂) (hσ₂ : σ₂ < a) :
    ‖sliceLpTwo Φ (hσ₁₂.trans_lt hσ₂)‖ ≤ ‖sliceLpTwo Φ hσ₂‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  rw [eLpNorm_congr_ae (sliceLpTwo_ae_eq Φ (hσ₁₂.trans_lt hσ₂)),
    eLpNorm_congr_ae (sliceLpTwo_ae_eq Φ hσ₂), ← ofReal_two_eq]
  exact Φ.eLpNorm_vertical_mono hσ₁₂ hσ₂

/-- `‖Φ‖` equals the supremum of vertical slice `L²` norms `‖sliceLpTwo Φ σ.2‖` over `σ < a`. -/
theorem norm_eq_iSup_sliceLpTwo (Φ : LeftHalfPlaneHardySpace a 2) :
    ‖Φ‖ = ⨆ σ : Set.Iio a, ‖sliceLpTwo Φ σ.2‖ := by
  have hbd : BddAbove (Set.range fun σ : Set.Iio a ↦ ‖sliceLpTwo Φ σ.2‖) :=
    ⟨‖Φ‖, fun _ ⟨σ, hσ⟩ ↦ hσ ▸ Φ.norm_sliceLpTwo_le σ.2⟩
  refine le_antisymm ?_ (ciSup_le fun σ ↦ Φ.norm_sliceLpTwo_le σ.2)
  have hsup_nn : 0 ≤ ⨆ σ : Set.Iio a, ‖sliceLpTwo Φ σ.2‖ :=
    le_ciSup_of_le hbd ⟨a - 1, sub_one_lt a⟩ (norm_nonneg _)
  rw [norm_eq_toReal, leftHalfPlaneHardyENorm_def]
  refine ENNReal.toReal_le_of_le_ofReal hsup_nn (iSup_le fun σ ↦ ?_)
  have heq : eLpNorm (fun y : ℝ ↦ Φ ((σ : ℝ) + (y : ℂ) * I)) (ENNReal.ofReal 2) volume =
      ENNReal.ofReal ‖sliceLpTwo Φ σ.2‖ := by
    rw [ofReal_two_eq, ← eLpNorm_congr_ae (sliceLpTwo_ae_eq Φ σ.2), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rw [heq]; exact ENNReal.ofReal_le_ofReal (le_ciSup hbd σ)

/-- The squared vertical slice norm converges to `‖Φ‖ ^ 2` as `σ → a⁻`. -/
theorem tendsto_norm_sliceLpTwo_sq (Φ : LeftHalfPlaneHardySpace a 2) :
    Tendsto (fun σ : ℝ ↦ if hσ : σ < a then ‖Φ.sliceLpTwo hσ‖ ^ 2 else 0)
      (𝓝[<] a) (𝓝 (‖Φ‖ ^ 2)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  by_cases h0 : ‖Φ‖ = 0
  · refine ⟨1, one_pos, fun σ hσ _ ↦ ?_⟩
    have hΦ0 : Φ = 0 := norm_eq_zero.mp h0
    subst hΦ0; simpa [hσ] using hε
  · have hpos : 0 < ‖Φ‖ := lt_of_le_of_ne (norm_nonneg Φ) (Ne.symm h0)
    let δ : ℝ := ‖Φ‖ - Real.sqrt (max (‖Φ‖ ^ 2 - ε / 2) 0)
    have hδ : 0 < δ :=
      sub_pos.mpr ((Real.sqrt_lt' hpos).mpr (max_lt (by linarith) (sq_pos_of_pos hpos)))
    have hsup := Φ.norm_eq_iSup_sliceLpTwo
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : Set.Iio a, ‖Φ‖ - δ < ‖Φ.sliceLpTwo σ₀.2‖ := by
      by_contra h; push Not at h; linarith [ciSup_le h]
    have hσ₀_sq : ‖Φ‖ ^ 2 - ε / 2 < ‖Φ.sliceLpTwo σ₀.2‖ ^ 2 := by
      have hsq := pow_lt_pow_left₀ (show Real.sqrt (max (‖Φ‖ ^ 2 - ε / 2) 0) < ‖Φ.sliceLpTwo σ₀.2‖
        by dsimp only [δ] at hσ₀; linarith) (Real.sqrt_nonneg _) two_ne_zero
      rw [Real.sq_sqrt (le_max_right _ _)] at hsq; exact lt_of_le_of_lt (le_max_left _ _) hsq
    refine ⟨a - σ₀.1, sub_pos.mpr σ₀.2, fun σ hσ hdist ↦ ?_⟩
    have hσ_lt : σ < a := hσ
    have hσ₀_le : σ₀.1 ≤ σ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hσ_lt)] at hdist; linarith
    have hsq_lo : ‖Φ‖ ^ 2 - ε / 2 < ‖Φ.sliceLpTwo hσ_lt‖ ^ 2 := lt_of_lt_of_le hσ₀_sq
      (pow_le_pow_left₀ (norm_nonneg _) (Φ.norm_sliceLpTwo_mono hσ₀_le hσ_lt) 2)
    have hsq_hi : ‖Φ.sliceLpTwo hσ_lt‖ ^ 2 ≤ ‖Φ‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (Φ.norm_sliceLpTwo_le hσ_lt) 2
    simp only [hσ_lt, ↓reduceDIte, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith

/-- The vertical `L²(ℝ)` slices of `Φ ∈ H²(ℂ_{<a})` form a Cauchy family as `σ → a⁻`. -/
theorem cauchy_sliceLpTwo (Φ : LeftHalfPlaneHardySpace a 2) :
    Cauchy (Filter.map (fun σ : ℝ ↦ if hσ : σ < a then Φ.sliceLpTwo hσ else 0) (𝓝[<] a)) := by
  rw [Metric.cauchy_iff]
  refine ⟨(nhdsLT_neBot a).map _, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_lt⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp Φ.tendsto_norm_sliceLpTwo_sq (ε ^ 2 / 4) (by positivity)
  let U : Set ℝ := Set.Ioo (a - δ) a
  have hU_bound : ∀ {σ : ℝ} (hσ : σ ∈ U), ‖Φ‖ ^ 2 - ε ^ 2 / 4 < ‖Φ.sliceLpTwo hσ.2‖ ^ 2 := by
    intro σ hσ
    have h1 := hδ_lt hσ.2 (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hσ.2)]; linarith [hσ.1])
    simp only [hσ.2, ↓reduceDIte, Real.dist_eq, abs_sub_lt_iff] at h1; linarith
  refine ⟨(fun σ : ℝ ↦ if hσ : σ < a then Φ.sliceLpTwo hσ else 0) '' U,
    Filter.image_mem_map (Ioo_mem_nhdsLT (sub_lt_self a hδ)), ?_⟩
  rintro _ ⟨σ₁, hσ₁, rfl⟩ _ ⟨σ₂, hσ₂, rfl⟩
  have hpair : ∀ (x y : ℝ) (hx : x ∈ U) (hy : y ∈ U), x ≤ y →
      dist (Φ.sliceLpTwo hx.2) (Φ.sliceLpTwo hy.2) < ε := fun x y hx hy hxy ↦ by
    have hxm : (x + y) / 2 ∈ U := ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    have hxm_lt : (x + y) / 2 < a := hxm.2
    have hsq : ‖Φ.sliceLpTwo hx.2 - Φ.sliceLpTwo hy.2‖ ^ 2 =
        ‖Φ.sliceLpTwo hx.2‖ ^ 2 + ‖Φ.sliceLpTwo hy.2‖ ^ 2 - 2 * ‖Φ.sliceLpTwo hxm_lt‖ ^ 2 :=
      Φ.norm_sliceLpTwo_sub_sq_eq hxy hy.2
    have hle₁ := pow_le_pow_left₀ (norm_nonneg _) (Φ.norm_sliceLpTwo_le hx.2) 2
    have hle₂ := pow_le_pow_left₀ (norm_nonneg _) (Φ.norm_sliceLpTwo_le hy.2) 2
    have hlo : ‖Φ‖ ^ 2 - ε ^ 2 / 4 < ‖Φ.sliceLpTwo hxm_lt‖ ^ 2 := hU_bound hxm
    rw [dist_eq_norm]
    exact (Real.lt_sqrt_of_sq_lt (by linarith [sq_pos_of_pos hε])).trans_eq (Real.sqrt_sq hε.le)
  simp only [hσ₁.2, hσ₂.2, ↓reduceDIte]
  rcases le_total σ₁ σ₂ with h12 | h21
  · exact hpair σ₁ σ₂ hσ₁ hσ₂ h12
  · rw [dist_comm]; exact hpair σ₂ σ₁ hσ₂ hσ₁ h21

end VerticalSlices

/-! ### Part 2: Boundary `L²(ℝ)` Trace, Linear Isometry, and `InnerProductSpace` -/

section BoundaryTraceAndHilbert

variable {a : ℝ}

/-- The `L²(ℝ)` boundary trace of `Φ ∈ H²(ℂ_{<a})` obtained as the limit of `sliceLpTwo Φ hσ`
as `σ → a⁻`. -/
def boundaryLpTwo (Φ : LeftHalfPlaneHardySpace a 2) : Lp ℂ 2 (volume : Measure ℝ) :=
  Filter.limUnder (𝓝[<] a) (fun σ : ℝ ↦ if hσ : σ < a then Φ.sliceLpTwo hσ else 0)

/-- The vertical `L²(ℝ)` slices converge in `Lp ℂ 2` to `boundaryLpTwo Φ` as `σ → a⁻`. -/
theorem tendsto_sliceLpTwo_boundaryLpTwo (Φ : LeftHalfPlaneHardySpace a 2) :
    Tendsto (fun σ : ℝ ↦ if hσ : σ < a then Φ.sliceLpTwo hσ else 0)
      (𝓝[<] a) (𝓝 (boundaryLpTwo Φ)) :=
  Φ.cauchy_sliceLpTwo.le_nhds_lim

/-- Pointwise `ℝ → ℂ` representative of the boundary `L²(ℝ)` trace `boundaryLpTwo Φ`. -/
def boundaryFunTwo (Φ : LeftHalfPlaneHardySpace a 2) : ℝ → ℂ :=
  ⇑(boundaryLpTwo Φ)

/-- Definitional formula for `boundaryFunTwo`. -/
theorem boundaryFunTwo_def (Φ : LeftHalfPlaneHardySpace a 2) :
    boundaryFunTwo Φ = ⇑(boundaryLpTwo Φ) :=
  rfl

/-- `boundaryFunTwo Φ` belongs to `L²(ℝ)`. -/
theorem memLp_boundaryFunTwo (Φ : LeftHalfPlaneHardySpace a 2) :
    MemLp (boundaryFunTwo Φ) 2 (volume : Measure ℝ) :=
  Lp.memLp (boundaryLpTwo Φ)

/-- `boundaryFunTwo Φ` is almost everywhere strongly measurable with respect to Lebesgue
measure on `ℝ`. -/
theorem aestronglyMeasurable_boundaryFunTwo (Φ : LeftHalfPlaneHardySpace a 2) :
    AEStronglyMeasurable (boundaryFunTwo Φ) (volume : Measure ℝ) :=
  Lp.aestronglyMeasurable (boundaryLpTwo Φ)

/-- `y ↦ ‖boundaryFunTwo Φ y‖ ^ 2` is Lebesgue integrable on `ℝ`. -/
theorem integrable_norm_sq_boundaryFunTwo (Φ : LeftHalfPlaneHardySpace a 2) :
    Integrable (fun y : ℝ ↦ ‖boundaryFunTwo Φ y‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_boundaryFunTwo Φ)).mp
    (memLp_boundaryFunTwo Φ)

/-- Isometric norm identity: `‖boundaryLpTwo Φ‖ = ‖Φ‖`. -/
theorem norm_boundaryLpTwo_eq (Φ : LeftHalfPlaneHardySpace a 2) :
    ‖boundaryLpTwo Φ‖ = ‖Φ‖ := by
  have hnb : (𝓝[<] a).NeBot := nhdsLT_neBot a
  have hlim : Tendsto (fun σ : ℝ ↦ if hσ : σ < a then ‖Φ.sliceLpTwo hσ‖ ^ 2 else 0)
      (𝓝[<] a) (𝓝 (‖boundaryLpTwo Φ‖ ^ 2)) :=
    ((continuous_norm.pow 2).continuousAt.tendsto.comp (tendsto_sliceLpTwo_boundaryLpTwo Φ)).congr
      fun σ ↦ by by_cases hσ : σ < a <;> simp [hσ]
  have hsq : ‖boundaryLpTwo Φ‖ ^ 2 = ‖Φ‖ ^ 2 :=
    tendsto_nhds_unique hlim Φ.tendsto_norm_sliceLpTwo_sq
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq

/-- The `eLpNorm` of `boundaryFunTwo Φ` in `L²(ℝ)` equals `ENNReal.ofReal ‖Φ‖`. -/
theorem eLpNorm_boundaryFunTwo_eq (Φ : LeftHalfPlaneHardySpace a 2) :
    eLpNorm (boundaryFunTwo Φ) 2 volume = ENNReal.ofReal ‖Φ‖ := by
  rw [← Φ.norm_boundaryLpTwo_eq, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]; rfl

/-- Exact Parseval identity: `∫ y : ℝ, ‖boundaryFunTwo Φ y‖ ^ 2 = ‖Φ‖ ^ 2`. -/
theorem integral_norm_sq_boundaryFunTwo_eq (Φ : LeftHalfPlaneHardySpace a 2) :
    ∫ y : ℝ, ‖boundaryFunTwo Φ y‖ ^ 2 = ‖Φ‖ ^ 2 := by
  rw [boundaryFunTwo_def, Lp.integral_norm_sq_eq_norm_sq, norm_boundaryLpTwo_eq]

/-- `L²(ℝ)` convergence of vertical slices to `boundaryFunTwo Φ` in `eLpNorm`. -/
theorem tendsto_eLpNorm_vertical_sub_boundaryFunTwo (Φ : LeftHalfPlaneHardySpace a 2) :
    Tendsto (fun σ : ℝ ↦
        eLpNorm (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I) - boundaryFunTwo Φ y) 2 volume)
      (𝓝[<] a) (𝓝 0) := by
  have hnorm : Tendsto (fun σ : ℝ ↦
      ‖(if hσ : σ < a then Φ.sliceLpTwo hσ else 0) - boundaryLpTwo Φ‖) (𝓝[<] a) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((tendsto_sliceLpTwo_boundaryLpTwo Φ).sub (tendsto_const_nhds (x := boundaryLpTwo Φ))).norm
  have henn : Tendsto (fun σ : ℝ ↦
      ENNReal.ofReal ‖(if hσ : σ < a then Φ.sliceLpTwo hσ else 0) - boundaryLpTwo Φ‖)
      (𝓝[<] a) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
  refine henn.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσa : σ < a := hσ
  simp only [hσa, ↓reduceDIte]
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (Φ.sliceLpTwo hσa) (boundaryLpTwo Φ), sliceLpTwo_ae_eq Φ hσa]
    with y hsub hslice
  rw [hsub, Pi.sub_apply, hslice, boundaryFunTwo_def]

@[simp] theorem boundaryLpTwo_zero :
    boundaryLpTwo (0 : LeftHalfPlaneHardySpace a 2) = 0 :=
  have : (𝓝[<] a).NeBot := nhdsLT_neBot a
  tendsto_nhds_unique (tendsto_sliceLpTwo_boundaryLpTwo _)
    (tendsto_const_nhds.congr fun σ ↦ by by_cases hσ : σ < a <;> simp [hσ])

@[simp] theorem boundaryLpTwo_neg (Φ : LeftHalfPlaneHardySpace a 2) :
    boundaryLpTwo (-Φ) = -boundaryLpTwo Φ :=
  have : (𝓝[<] a).NeBot := nhdsLT_neBot a
  tendsto_nhds_unique (tendsto_sliceLpTwo_boundaryLpTwo (-Φ))
    ((tendsto_sliceLpTwo_boundaryLpTwo Φ).neg.congr fun σ ↦ by by_cases hσ : σ < a <;> simp [hσ])

@[simp] theorem boundaryLpTwo_add (Φ Ψ : LeftHalfPlaneHardySpace a 2) :
    boundaryLpTwo (Φ + Ψ) = boundaryLpTwo Φ + boundaryLpTwo Ψ :=
  have : (𝓝[<] a).NeBot := nhdsLT_neBot a
  tendsto_nhds_unique (tendsto_sliceLpTwo_boundaryLpTwo (Φ + Ψ))
    (((tendsto_sliceLpTwo_boundaryLpTwo Φ).add (tendsto_sliceLpTwo_boundaryLpTwo Ψ)).congr
      fun σ ↦ by by_cases hσ : σ < a <;> simp [hσ])

@[simp] theorem boundaryLpTwo_sub (Φ Ψ : LeftHalfPlaneHardySpace a 2) :
    boundaryLpTwo (Φ - Ψ) = boundaryLpTwo Φ - boundaryLpTwo Ψ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, boundaryLpTwo_add, boundaryLpTwo_neg]

@[simp] theorem boundaryLpTwo_smul (c : ℂ) (Φ : LeftHalfPlaneHardySpace a 2) :
    boundaryLpTwo (c • Φ) = c • boundaryLpTwo Φ :=
  have : (𝓝[<] a).NeBot := nhdsLT_neBot a
  tendsto_nhds_unique (tendsto_sliceLpTwo_boundaryLpTwo (c • Φ))
    (((tendsto_sliceLpTwo_boundaryLpTwo Φ).const_smul c).congr
      fun σ ↦ by by_cases hσ : σ < a <;> simp [hσ])

/-- The boundary trace map `Φ ↦ boundaryLpTwo Φ` as a `ℂ`-linear isometry
`LeftHalfPlaneHardySpace a 2 →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)`. -/
def boundaryLpTwoIsometry (a : ℝ) :
    LeftHalfPlaneHardySpace a 2 →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun := boundaryLpTwo
  map_add' := boundaryLpTwo_add
  map_smul' := boundaryLpTwo_smul
  norm_map' := norm_boundaryLpTwo_eq

/-- The boundary trace map `Φ ↦ boundaryLpTwo Φ` as a continuous `ℂ`-linear map. -/
def boundaryLpTwoCLM (a : ℝ) :
    LeftHalfPlaneHardySpace a 2 →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (boundaryLpTwoIsometry a).toContinuousLinearMap

/-- Boundary `L²(ℝ)` inner product on `LeftHalfPlaneHardySpace a 2`. -/
instance instInner : Inner ℂ (LeftHalfPlaneHardySpace a 2) where
  inner Φ Ψ := ⟪boundaryLpTwo Φ, boundaryLpTwo Ψ⟫_ℂ

/-- Complex Hilbert space structure on `LeftHalfPlaneHardySpace a 2`. -/
instance instInnerProductSpace : InnerProductSpace ℂ (LeftHalfPlaneHardySpace a 2) where
  toNormedSpace := inferInstance
  toInner := inferInstance
  norm_sq_eq_re_inner Φ := by
    change ‖Φ‖ ^ 2 = RCLike.re ⟪boundaryLpTwo Φ, boundaryLpTwo Φ⟫_ℂ
    rw [← norm_boundaryLpTwo_eq Φ, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  conj_inner_symm Φ Ψ := inner_conj_symm (boundaryLpTwo Φ) (boundaryLpTwo Ψ)
  add_left Φ₁ Φ₂ Ψ := by
    change ⟪boundaryLpTwo (Φ₁ + Φ₂), boundaryLpTwo Ψ⟫_ℂ =
      ⟪boundaryLpTwo Φ₁, boundaryLpTwo Ψ⟫_ℂ + ⟪boundaryLpTwo Φ₂, boundaryLpTwo Ψ⟫_ℂ
    rw [boundaryLpTwo_add, inner_add_left]
  smul_left Φ Ψ c := by
    change ⟪boundaryLpTwo (c • Φ), boundaryLpTwo Ψ⟫_ℂ =
      starRingEnd ℂ c * ⟪boundaryLpTwo Φ, boundaryLpTwo Ψ⟫_ℂ
    rw [boundaryLpTwo_smul, inner_smul_left]

/-- Definitional formula for the inner product on `LeftHalfPlaneHardySpace a 2`. -/
theorem inner_def (Φ Ψ : LeftHalfPlaneHardySpace a 2) :
    ⟪Φ, Ψ⟫_ℂ = ⟪boundaryLpTwo Φ, boundaryLpTwo Ψ⟫_ℂ := rfl

/-- Integral representation of the inner product on `LeftHalfPlaneHardySpace a 2` against
boundary traces. -/
theorem inner_eq_integral_boundaryFunTwo (Φ Ψ : LeftHalfPlaneHardySpace a 2) :
    ⟪Φ, Ψ⟫_ℂ = ∫ y : ℝ, starRingEnd ℂ (boundaryFunTwo Φ y) * boundaryFunTwo Ψ y := by
  rw [inner_def, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [boundaryFunTwo_def, mul_comm])

/-- The inner product `⟪Φ, Ψ⟫_ℂ` is the limit of vertical slice inner products as `σ → a⁻`. -/
theorem inner_eq_lim_vertical (Φ Ψ : LeftHalfPlaneHardySpace a 2) :
    Tendsto (fun σ : ℝ ↦ if hσ : σ < a then ⟪Φ.sliceLpTwo hσ, Ψ.sliceLpTwo hσ⟫_ℂ else 0)
      (𝓝[<] a) (𝓝 ⟪Φ, Ψ⟫_ℂ) :=
  ((continuous_inner.tendsto _).comp
    ((tendsto_sliceLpTwo_boundaryLpTwo Φ).prodMk_nhds (tendsto_sliceLpTwo_boundaryLpTwo Ψ))).congr
    fun σ ↦ by by_cases hσ : σ < a <;> simp [hσ]

end BoundaryTraceAndHilbert

/-! ### Part 3: Boundary Poisson and Cauchy Representations and a.e. Horizontal Limits -/

section BoundaryRepresentations

variable {a : ℝ}

/-- General `L²`-dominated passage to the boundary `a' → a⁻` for integrals against vertical
kernels `K a' y`. -/
private lemma tendsto_integral_kernel_mul_boundaryFunTwo (Φ : LeftHalfPlaneHardySpace a 2)
    {U : Set ℝ} (hU : U ∈ 𝓝[<] a) {K : ℝ → ℝ → ℂ} {K₀ : ℝ → ℂ} {M : ℝ → ℝ}
    (hK_cont : ∀ a' ∈ U, Continuous (K a')) (hK₀_cont : Continuous K₀) (hM_cont : Continuous M)
    (hM_int : Integrable (fun y : ℝ ↦ M y ^ 2) volume)
    (hKM : ∀ a' ∈ U, ∀ y : ℝ, ‖K a' y‖ ≤ M y)
    (hK_lim : ∀ y : ℝ, Tendsto (fun a' : ℝ ↦ K a' y) (𝓝[<] a) (𝓝 (K₀ y))) :
    Integrable (fun y : ℝ ↦ K₀ y * boundaryFunTwo Φ y) volume ∧
      Tendsto (fun a' : ℝ ↦ ∫ y : ℝ, K a' y * Φ ((a' : ℂ) + (y : ℂ) * I))
        (𝓝[<] a) (𝓝 (∫ y : ℝ, K₀ y * boundaryFunTwo Φ y)) := by
  have hM_memLp : MemLp M 2 (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm hM_cont.aestronglyMeasurable).mpr <| by
      simpa only [Real.norm_eq_abs, sq_abs] using hM_int
  have hK₀M : ∀ y : ℝ, ‖K₀ y‖ ≤ M y := fun y ↦ by
    have : (𝓝[<] a).NeBot := nhdsLT_neBot a
    exact le_of_tendsto (hK_lim y).norm (Filter.eventually_of_mem hU fun a' ha' ↦ hKM a' ha' y)
  have hK₀_memLp : MemLp K₀ 2 (volume : Measure ℝ) :=
    hM_memLp.mono' hK₀_cont.aestronglyMeasurable (ae_of_all _ hK₀M)
  have hKa'_memLp : ∀ {a' : ℝ}, a' ∈ U → MemLp (K a') 2 (volume : Measure ℝ) := fun ha' ↦
    hM_memLp.mono' (hK_cont _ ha').aestronglyMeasurable (ae_of_all _ (hKM _ ha'))
  have hΦ_memLp : ∀ {a' : ℝ}, a' < a →
      MemLp (fun y : ℝ ↦ Φ ((a' : ℂ) + (y : ℂ) * I)) 2 volume := fun ha' ↦ by
    simpa only [ofReal_two_eq] using Φ.memLp_vertical ha'
  refine ⟨hK₀_memLp.integrable_mul (memLp_boundaryFunTwo Φ), ?_⟩
  have hlim_b : Tendsto (fun a' : ℝ ↦ ∫ y : ℝ, K a' y * boundaryFunTwo Φ y)
      (𝓝[<] a) (𝓝 (∫ y : ℝ, K₀ y * boundaryFunTwo Φ y)) :=
    tendsto_integral_filter_of_dominated_convergence (fun y ↦ M y * ‖boundaryFunTwo Φ y‖)
      (Filter.eventually_of_mem hU fun a' ha' ↦
        (hK_cont a' ha').aestronglyMeasurable.mul (aestronglyMeasurable_boundaryFunTwo Φ))
      (Filter.eventually_of_mem hU fun a' ha' ↦ ae_of_all _ fun y ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hKM a' ha' y) (norm_nonneg _))
      (hM_memLp.integrable_mul (memLp_boundaryFunTwo Φ).norm)
      (ae_of_all _ fun y ↦ (hK_lim y).mul_const _)
  have hlim_diff : Tendsto (fun a' : ℝ ↦
      ∫ y : ℝ, K a' y * (Φ ((a' : ℂ) + (y : ℂ) * I) - boundaryFunTwo Φ y)) (𝓝[<] a) (𝓝 0) := by
    have hprod_lim : Tendsto (fun a' : ℝ ↦
        (eLpNorm M 2 volume).toReal *
          (eLpNorm (fun y : ℝ ↦ Φ ((a' : ℂ) + (y : ℂ) * I) - boundaryFunTwo Φ y) 2 volume).toReal)
        (𝓝[<] a) (𝓝 0) := by
      have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        Φ.tendsto_eLpNorm_vertical_sub_boundaryFunTwo
      simpa only [Function.comp_def, ENNReal.toReal_zero, mul_zero] using
        ht.const_mul (eLpNorm M 2 volume).toReal
    refine squeeze_zero_norm' ?_ hprod_lim
    filter_upwards [hU, self_mem_nhdsWithin] with a' haU ha'
    have hsub_memLp := (hΦ_memLp ha').sub (memLp_boundaryFunTwo Φ)
    have hint_sub : Integrable (fun y : ℝ ↦
        K a' y * (Φ ((a' : ℂ) + (y : ℂ) * I) - boundaryFunTwo Φ y)) volume :=
      ((hKa'_memLp haU).integrable_mul hsub_memLp).congr (ae_of_all _ fun _ ↦ rfl)
    have heLp1 : eLpNorm (fun y : ℝ ↦ K a' y * (Φ ((a' : ℂ) + (y : ℂ) * I) - boundaryFunTwo Φ y))
        1 volume ≤ eLpNorm M 2 volume *
          eLpNorm (fun y : ℝ ↦ Φ ((a' : ℂ) + (y : ℂ) * I) - boundaryFunTwo Φ y) 2 volume :=
      (eLpNorm_smul_le_mul_eLpNorm (μ := volume) (p := 2) (q := 2) (r := 1)
        (hK_cont a' haU).aestronglyMeasurable hsub_memLp.aestronglyMeasurable).trans
        (mul_le_mul_left (eLpNorm_mono_ae_real (hK_cont a' haU).aestronglyMeasurable
          (ae_of_all _ (hKM a' haU))) _)
    have hnorm_le : ‖∫ y : ℝ, K a' y * (Φ ((a' : ℂ) + (y : ℂ) * I) - boundaryFunTwo Φ y)‖ ≤
        (eLpNorm (fun y : ℝ ↦ K a' y * (Φ ((a' : ℂ) + (y : ℂ) * I) - boundaryFunTwo Φ y))
          1 volume).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hint_sub.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm hint_sub.aestronglyMeasurable]
      exact norm_integral_le_integral_norm _
    have hfin : eLpNorm M 2 volume *
        eLpNorm (fun y : ℝ ↦ Φ ((a' : ℂ) + (y : ℂ) * I) - boundaryFunTwo Φ y) 2 volume ≠ ⊤ :=
      ENNReal.mul_ne_top hM_memLp.eLpNorm_lt_top.ne hsub_memLp.eLpNorm_lt_top.ne
    exact hnorm_le.trans ((ENNReal.toReal_mono hfin heLp1).trans_eq ENNReal.toReal_mul)
  refine (by simpa only [zero_add] using hlim_diff.add hlim_b : Tendsto (fun a' : ℝ ↦
      (∫ y : ℝ, K a' y * (Φ ((a' : ℂ) + (y : ℂ) * I) - boundaryFunTwo Φ y)) +
        ∫ y : ℝ, K a' y * boundaryFunTwo Φ y)
      (𝓝[<] a) (𝓝 (∫ y : ℝ, K₀ y * boundaryFunTwo Φ y))).congr' ?_
  filter_upwards [hU, self_mem_nhdsWithin] with a' haU ha'
  have hint_b : Integrable (fun y : ℝ ↦ K a' y * boundaryFunTwo Φ y) volume :=
    ((hKa'_memLp haU).integrable_mul (memLp_boundaryFunTwo Φ)).congr (ae_of_all _ fun _ ↦ rfl)
  have hsub_int : Integrable (fun y : ℝ ↦
      K a' y * (Φ ((a' : ℂ) + (y : ℂ) * I) - boundaryFunTwo Φ y)) volume :=
    (((hKa'_memLp haU).integrable_mul (hΦ_memLp ha')).sub hint_b).congr
      (ae_of_all _ fun y ↦ (mul_sub _ _ _).symm)
  rw [← integral_add hsub_int hint_b]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)

/-- Integrability of the boundary Poisson integrand for `z.re < a`. -/
theorem integrable_poissonKernelRight_mul_boundaryFunTwo (Φ : LeftHalfPlaneHardySpace a 2)
    {z : ℂ} (hz : z.re < a) :
    Integrable (fun y : ℝ ↦
      Real.poissonKernelRight (a - z.re) (z.im - y) • boundaryFunTwo Φ y) volume := by
  let D : ℝ := a - z.re
  have hD : 0 < D := sub_pos.mpr hz
  have hcont : Continuous (fun y : ℝ ↦ Real.poissonKernelRight D (z.im - y)) :=
    (Real.continuous_poissonKernelRight hD.ne').comp (continuous_const.sub continuous_id)
  have hK_memLp : MemLp (fun y : ℝ ↦ (Real.poissonKernelRight D (z.im - y) : ℂ)) 2
      (volume : Measure ℝ) := by
    refine (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.comp hcont).aestronglyMeasurable).mpr ?_
    refine (((Real.integrable_poissonKernelRight hD).comp_sub_left z.im).const_mul
      (Real.pi * D)⁻¹).mono'
      ((Complex.continuous_ofReal.comp hcont).norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have hnn := Real.poissonKernelRight_nonneg hD.le (z.im - y)
    have hle := Real.poissonKernelRight_le_inv_pi_mul hD (z.im - y)
    rw [Real.norm_of_nonneg (sq_nonneg _), Function.comp_apply, Complex.norm_real,
      Real.norm_of_nonneg hnn, sq]
    exact mul_le_mul_of_nonneg_right hle hnn
  exact ((hK_memLp.integrable_mul (memLp_boundaryFunTwo Φ)).congr
    (ae_of_all _ fun y ↦ by dsimp only [Pi.mul_apply]; simp [D, Complex.real_smul]))

/-- **Boundary Poisson integral representation on `H²(ℂ_{<a})`**: for `z.re < a`,
`Φ z = ∫ y : ℝ, Real.poissonKernelRight (a - z.re) (z.im - y) • boundaryFunTwo Φ y`. -/
theorem eq_integral_poissonKernelRight_boundaryFunTwo (Φ : LeftHalfPlaneHardySpace a 2)
    {z : ℂ} (hz : z.re < a) :
    Φ z = ∫ y : ℝ, Real.poissonKernelRight (a - z.re) (z.im - y) • boundaryFunTwo Φ y := by
  have hnb : (𝓝[<] a).NeBot := nhdsLT_neBot a
  let D₀ : ℝ := (a - z.re) / 2
  have hD₀ : 0 < D₀ := half_pos (sub_pos.mpr hz)
  let U : Set ℝ := Set.Ioo ((z.re + a) / 2) a
  have hU : U ∈ 𝓝[<] a := Ioo_mem_nhdsLT (by linarith)
  let K : ℝ → ℝ → ℂ := fun a' y ↦ (Real.poissonKernelRight (a' - z.re) (z.im - y) : ℂ)
  let K₀ : ℝ → ℂ := fun y ↦ (Real.poissonKernelRight (a - z.re) (z.im - y) : ℂ)
  let M : ℝ → ℝ := fun y ↦ 2 * Real.poissonKernelRight D₀ (z.im - y)
  have hK_cont : ∀ a' ∈ U, Continuous (K a') := fun a' ha' ↦
    Complex.continuous_ofReal.comp ((Real.continuous_poissonKernelRight
      (show a' - z.re ≠ 0 by linarith [ha'.1])).comp (continuous_const.sub continuous_id))
  have hK₀_cont : Continuous K₀ :=
    Complex.continuous_ofReal.comp ((Real.continuous_poissonKernelRight (sub_pos.mpr hz).ne').comp
      (continuous_const.sub continuous_id))
  have hM_cont : Continuous M :=
    continuous_const.mul ((Real.continuous_poissonKernelRight hD₀.ne').comp
      (continuous_const.sub continuous_id))
  have hM_int : Integrable (fun y : ℝ ↦ M y ^ 2) volume := by
    refine (((Real.integrable_poissonKernelRight hD₀).comp_sub_left z.im).const_mul
      (4 * (Real.pi * D₀)⁻¹)).mono' (hM_cont.pow 2).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hnn := Real.poissonKernelRight_nonneg hD₀.le (z.im - y)
    have hle := Real.poissonKernelRight_le_inv_pi_mul hD₀ (z.im - y)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [M]
    nlinarith [mul_le_mul_of_nonneg_right hle hnn]
  have hKM : ∀ a' ∈ U, ∀ y : ℝ, ‖K a' y‖ ≤ M y := fun a' ha' y ↦ by
    have hD' : 0 < a' - z.re := by linarith [ha'.1]
    have hD_lo : D₀ < a' - z.re := by dsimp only [D₀]; linarith [ha'.1]
    have hD_hi : a' - z.re < 2 * D₀ := by dsimp only [D₀]; linarith [ha'.2]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.poissonKernelRight_nonneg hD'.le _)]
    dsimp only [M]
    rw [Real.poissonKernelRight_apply, Real.poissonKernelRight_apply, mul_div_assoc']
    refine div_le_div₀ (by positivity) hD_hi.le (by positivity) ?_; gcongr
  have hK_lim : ∀ y : ℝ, Tendsto (fun a' : ℝ ↦ K a' y) (𝓝[<] a) (𝓝 (K₀ y)) := fun y ↦ by
    have hden : Real.pi * ((a - z.re) ^ 2 + (z.im - y) ^ 2) ≠ 0 := by
      have := sub_pos.mpr hz; positivity
    have hg : ContinuousAt (fun t : ℝ ↦ (t - z.re) / (Real.pi * ((t - z.re) ^ 2 + (z.im - y) ^ 2)))
        a :=
      (continuousAt_id.sub continuousAt_const).div
        (continuousAt_const.mul (((continuousAt_id.sub continuousAt_const).pow 2).add
          continuousAt_const)) hden
    simpa only [K, K₀, Function.comp_def, Real.poissonKernelRight_apply] using
      (Complex.continuous_ofReal.continuousAt.comp hg).tendsto.mono_left nhdsWithin_le_nhds
  have hlim := (Φ.tendsto_integral_kernel_mul_boundaryFunTwo hU hK_cont hK₀_cont hM_cont
    hM_int hKM hK_lim).2
  have hconst : Tendsto (fun a' : ℝ ↦ ∫ y : ℝ, K a' y * Φ ((a' : ℂ) + (y : ℂ) * I))
      (𝓝[<] a) (𝓝 (Φ z)) := tendsto_const_nhds.congr' <| by
    filter_upwards [hU] with a' ha'
    simpa only [K, Complex.real_smul] using Φ.eq_integral_poissonKernelRight_of_lt ha'.2
      (by linarith [ha'.1])
  simpa only [K₀, Complex.real_smul] using tendsto_nhds_unique hconst hlim

private lemma integrable_inv_sub_vertical_kernel {δ : ℝ} (hδ : 0 < δ) (y₀ : ℝ) :
    Integrable (fun y : ℝ ↦ (Real.sqrt ((Real.pi / δ) * Real.poissonKernelRight δ (y - y₀))) ^ 2)
      volume :=
  (((Real.integrable_poissonKernelRight hδ).comp_sub_right y₀).const_mul _).congr
    (ae_of_all _ fun y ↦
      (Real.sq_sqrt (mul_nonneg (by positivity) (Real.poissonKernelRight_nonneg hδ.le _))).symm)

private lemma continuous_inv_sub_vertical {a' : ℝ} {z : ℂ} (hz : a' ≠ z.re) :
    Continuous (fun y : ℝ ↦ ((a' : ℂ) + (y : ℂ) * I - z)⁻¹) :=
  ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const).inv₀
    fun _ h0 ↦ hz (by simpa using congrArg Complex.re (sub_eq_zero.mp h0))

private lemma norm_inv_sub_vertical_le_sqrt_poisson {δ : ℝ} (hδ : 0 < δ) {a' : ℝ} {z : ℂ}
    (ha' : δ ≤ |a' - z.re|) (y : ℝ) :
    ‖((a' : ℂ) + (y : ℂ) * I - z)⁻¹‖ ≤
      Real.sqrt ((Real.pi / δ) * Real.poissonKernelRight δ (y - z.im)) := by
  rw [norm_inv]; refine Real.le_sqrt_of_sq_le ?_; rw [inv_pow]
  have hnsq : δ ^ 2 + (y - z.im) ^ 2 ≤ ‖(a' : ℂ) + (y : ℂ) * I - z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, sub_im, add_im, mul_im, zero_add]
    have hsq : δ ^ 2 ≤ (a' - z.re) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hδ.le ha' 2
    nlinarith
  have heq : (Real.pi / δ) * Real.poissonKernelRight δ (y - z.im) =
      (δ ^ 2 + (y - z.im) ^ 2)⁻¹ := by
    rw [Real.poissonKernelRight_apply]; field_simp [Real.pi_ne_zero, hδ.ne']
  rw [heq]; exact inv_anti₀ (by positivity) hnsq

/-- Boundary Cauchy integrand `y ↦ boundaryFunTwo Φ y / (a + i y - z)` is integrable whenever
`z.re ≠ a`. -/
theorem integrable_div_sub_boundaryFunTwo (Φ : LeftHalfPlaneHardySpace a 2)
    {z : ℂ} (hz : z.re ≠ a) :
    Integrable (fun y : ℝ ↦ boundaryFunTwo Φ y / ((a : ℂ) + (y : ℂ) * I - z)) volume := by
  let δ : ℝ := |a - z.re|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hz.symm)
  let M : ℝ → ℝ := fun y ↦ Real.sqrt ((Real.pi / δ) * Real.poissonKernelRight δ (y - z.im))
  have hM_cont : Continuous M :=
    (continuous_const.mul ((Real.continuous_poissonKernelRight hδ.ne').comp
      (continuous_id.sub continuous_const))).sqrt
  have hM_memLp : MemLp M 2 (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm hM_cont.aestronglyMeasurable).mpr <| by
      simpa only [Real.norm_eq_abs, sq_abs] using integrable_inv_sub_vertical_kernel hδ z.im
  have hK₀_memLp : MemLp (fun y : ℝ ↦ ((a : ℂ) + (y : ℂ) * I - z)⁻¹) 2 (volume : Measure ℝ) :=
    hM_memLp.mono' (continuous_inv_sub_vertical hz.symm).aestronglyMeasurable
      (ae_of_all _ (norm_inv_sub_vertical_le_sqrt_poisson hδ le_rfl))
  exact (hK₀_memLp.integrable_mul (memLp_boundaryFunTwo Φ)).congr
    (ae_of_all _ fun y ↦ by dsimp only [Pi.mul_apply]; ring)

private lemma cauchy_integral_boundaryFunTwo_aux (Φ : LeftHalfPlaneHardySpace a 2)
    {z : ℂ} (hz : z.re ≠ a) :
    Tendsto (fun a' : ℝ ↦
        (2 * Real.pi : ℂ)⁻¹ *
          ∫ y : ℝ, Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z))
      (𝓝[<] a)
      (𝓝 ((2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, boundaryFunTwo Φ y / ((a : ℂ) + (y : ℂ) * I - z))) := by
  let δ : ℝ := |a - z.re| / 2
  have hδ : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hz.symm))
  let U : Set ℝ := Set.Ioo (a - δ) a
  have hU : U ∈ 𝓝[<] a := Ioo_mem_nhdsLT (sub_lt_self a hδ)
  have ha'_ge : ∀ a' ∈ U, δ ≤ |a' - z.re| := fun a' ha' ↦ by
    have h1 : |a - a'| < δ := by rw [abs_of_pos (sub_pos.mpr ha'.2)]; linarith [ha'.1]
    have htri := abs_add_le (a' - z.re) (a - a')
    rw [show (a' - z.re) + (a - a') = a - z.re by ring] at htri
    dsimp only [δ] at h1 ⊢; linarith
  let K : ℝ → ℝ → ℂ := fun a' y ↦ ((a' : ℂ) + (y : ℂ) * I - z)⁻¹
  let M : ℝ → ℝ := fun y ↦ Real.sqrt ((Real.pi / δ) * Real.poissonKernelRight δ (y - z.im))
  have hK_cont : ∀ a' ∈ U, Continuous (K a') := fun a' ha' ↦
    continuous_inv_sub_vertical fun hre ↦ by
      have := ha'_ge a' ha'; rw [sub_eq_zero.mpr hre, abs_zero] at this; linarith
  have hM_cont : Continuous M :=
    (continuous_const.mul ((Real.continuous_poissonKernelRight hδ.ne').comp
      (continuous_id.sub continuous_const))).sqrt
  have hK_lim : ∀ y : ℝ,
      Tendsto (fun a' : ℝ ↦ K a' y) (𝓝[<] a) (𝓝 (((a : ℂ) + (y : ℂ) * I - z)⁻¹)) := fun y ↦ by
    have hne : (a : ℂ) + (y : ℂ) * I - z ≠ 0 := fun h0 ↦ by
      have hre : a = z.re := by simpa using congrArg Complex.re (sub_eq_zero.mp h0)
      exact hz hre.symm
    exact (((Complex.continuous_ofReal.continuousAt.add continuousAt_const).sub
      continuousAt_const).inv₀ hne).tendsto.mono_left nhdsWithin_le_nhds
  have hlim := (Φ.tendsto_integral_kernel_mul_boundaryFunTwo hU hK_cont
    (continuous_inv_sub_vertical hz.symm) hM_cont (integrable_inv_sub_vertical_kernel hδ z.im)
    (fun a' ha' y ↦ norm_inv_sub_vertical_le_sqrt_poisson hδ (ha'_ge a' ha') y) hK_lim).2
  simp_rw [K, inv_mul_eq_div] at hlim
  exact hlim.const_mul (2 * Real.pi : ℂ)⁻¹

/-- **Boundary Cauchy integral formula on `H²(ℂ_{<a})`**: for `z.re < a`,
`(2π)⁻¹ ∫ y, boundaryFunTwo Φ y / (a + i y - z) dy = Φ z`. -/
theorem cauchy_integral_boundaryFunTwo_of_re_lt (Φ : LeftHalfPlaneHardySpace a 2)
    {z : ℂ} (hz : z.re < a) :
    (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, boundaryFunTwo Φ y / ((a : ℂ) + (y : ℂ) * I - z) =
      Φ z := by
  have hnb : (𝓝[<] a).NeBot := nhdsLT_neBot a
  have hconst : Tendsto (fun a' : ℝ ↦
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z))
      (𝓝[<] a) (𝓝 (Φ z)) := tendsto_const_nhds.congr' <| by
    filter_upwards [Ioo_mem_nhdsLT hz] with a' ha'
    exact (Φ.cauchy_integral_of_lt_of_re_lt ha'.2 ha'.1).symm
  exact tendsto_nhds_unique (Φ.cauchy_integral_boundaryFunTwo_aux hz.ne) hconst

/-- **Exterior boundary Cauchy vanishing theorem on `H²(ℂ_{<a})`**: for `a < z.re`,
`(2π)⁻¹ ∫ y, boundaryFunTwo Φ y / (a + i y - z) dy = 0`. -/
theorem cauchy_integral_boundaryFunTwo_of_re_gt (Φ : LeftHalfPlaneHardySpace a 2)
    {z : ℂ} (hz : a < z.re) :
    (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, boundaryFunTwo Φ y / ((a : ℂ) + (y : ℂ) * I - z) =
      0 := by
  have hnb : (𝓝[<] a).NeBot := nhdsLT_neBot a
  have hconst : Tendsto (fun a' : ℝ ↦
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z))
      (𝓝[<] a) (𝓝 0) := tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with a' ha'
    exact (Φ.cauchy_integral_of_lt_of_re_gt ha' (lt_trans ha' hz)).symm
  exact tendsto_nhds_unique (Φ.cauchy_integral_boundaryFunTwo_aux hz.ne') hconst

/-- **Almost-everywhere horizontal boundary convergence on `H²(ℂ_{<a})`**: for Lebesgue-almost
every `y : ℝ`, `Φ (σ + i y) → boundaryFunTwo Φ y` as `σ → a⁻`. -/
theorem ae_tendsto_boundaryFunTwo (Φ : LeftHalfPlaneHardySpace a 2) :
    ∀ᵐ y : ℝ ∂volume,
      Tendsto (fun σ : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] a) (𝓝 (boundaryFunTwo Φ y)) := by
  let f_re : ℝ → ℝ := fun y ↦ (boundaryFunTwo Φ y).re
  let f_im : ℝ → ℝ := fun y ↦ (boundaryFunTwo Φ y).im
  have hf_re_memLp : MemLp f_re 2 (volume : Measure ℝ) := Complex.reCLM.comp_memLp (boundaryLpTwo Φ)
  have hf_im_memLp : MemLp f_im 2 (volume : Measure ℝ) := Complex.imCLM.comp_memLp (boundaryLpTwo Φ)
  let w : ℝ → ℝ := fun y ↦ (1 + ‖y‖) ^ (-((Module.finrank ℝ ℝ : ℝ) + 1))
  have hw_cont : Continuous w :=
    (continuous_const.add continuous_norm).rpow_const fun y ↦
      Or.inl (show (0 : ℝ) < 1 + ‖y‖ by positivity).ne'
  have hw_int : Integrable w volume := by
    refine ((Real.integrable_poissonKernelRight zero_lt_one).const_mul Real.pi).mono'
      hw_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hnn : 0 ≤ w y := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg hnn]; dsimp only [w]
    rw [Module.finrank_self, Nat.cast_one, show -((1 : ℝ) + 1) = -2 by ring,
      Real.poissonKernelRight_apply]
    have hpi : Real.pi * (1 / (Real.pi * (1 ^ 2 + y ^ 2))) = (1 + y ^ 2)⁻¹ := by
      field_simp [Real.pi_ne_zero]
    rw [hpi, show (1 + ‖y‖) ^ (-2 : ℝ) = ((1 + |y|) ^ 2)⁻¹ by
      rw [Real.norm_eq_abs, ← Real.rpow_natCast (1 + |y|) 2, ← Real.rpow_neg (by positivity)]
      norm_num]
    exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg y, sq_abs y])
  have hw_memLp : MemLp w 2 (volume : Measure ℝ) := by
    refine (memLp_two_iff_integrable_sq_norm hw_cont.aestronglyMeasurable).mpr ?_
    refine hw_int.mono' (hw_cont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hnn : 0 ≤ w y := Real.rpow_nonneg (by positivity) _
    have hle : w y ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by simp)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hnn, sq]
    exact mul_le_of_le_one_left hnn hle
  have hae_re := ae_tendsto_poissonExtension_of_tail
    (hf_re_memLp.locallyIntegrable (by norm_num)) (hw_memLp.integrable_mul hf_re_memLp.norm)
  have hae_im := ae_tendsto_poissonExtension_of_tail
    (hf_im_memLp.locallyIntegrable (by norm_num)) (hw_memLp.integrable_mul hf_im_memLp.norm)
  have hsub_lim : Tendsto (fun σ : ℝ ↦ a - σ) (𝓝 a) (𝓝 0) := by
    simpa only [sub_self, id_eq] using
      (tendsto_const_nhds (x := a)).sub (tendsto_id : Tendsto id (𝓝 a) (𝓝 a))
  have hcomp_lim : Tendsto (fun σ : ℝ ↦ a - σ) (𝓝[<] a) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hsub_lim.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with σ hσ; exact sub_pos.mpr hσ)
  have hpart : ∀ (L : ℂ →L[ℝ] ℝ) {σ : ℝ}, σ < a → ∀ y : ℝ,
      L (Φ ((σ : ℂ) + (y : ℂ) * I)) =
        poissonExtension (fun t ↦ L (boundaryFunTwo Φ t)) y (a - σ) := fun L {σ} hσ y ↦ by
    have hre_lt : ((σ : ℂ) + (y : ℂ) * I).re < a := by simpa using hσ
    have hpois := Φ.eq_integral_poissonKernelRight_boundaryFunTwo hre_lt
    have hint := Φ.integrable_poissonKernelRight_mul_boundaryFunTwo hre_lt
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add] at hpois hint
    rw [hpois, ← L.integral_comp_comm hint, poissonExtension_def]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only; rw [L.map_smul, smul_eq_mul, poissonKernel_real_eq_poissonKernelRight]
  filter_upwards [hae_re, hae_im] with y hy_re hy_im
  have ht_re : Tendsto (fun σ : ℝ ↦ (Φ ((σ : ℂ) + (y : ℂ) * I)).re) (𝓝[<] a) (𝓝 (f_re y)) :=
    (hy_re.comp hcomp_lim).congr' (by
      filter_upwards [self_mem_nhdsWithin] with σ hσ; exact (hpart Complex.reCLM hσ y).symm)
  have ht_im : Tendsto (fun σ : ℝ ↦ (Φ ((σ : ℂ) + (y : ℂ) * I)).im) (𝓝[<] a) (𝓝 (f_im y)) :=
    (hy_im.comp hcomp_lim).congr' (by
      filter_upwards [self_mem_nhdsWithin] with σ hσ; exact (hpart Complex.imCLM hσ y).symm)
  have ht_c : Tendsto (fun σ : ℝ ↦
        ((Φ ((σ : ℂ) + (y : ℂ) * I)).re : ℂ) + ((Φ ((σ : ℂ) + (y : ℂ) * I)).im : ℂ) * I)
      (𝓝[<] a) (𝓝 ((f_re y : ℂ) + (f_im y : ℂ) * I)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp ht_re).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht_im).mul tendsto_const_nhds)
  simpa only [Complex.re_add_im, f_re, f_im] using ht_c

end BoundaryRepresentations

/-! ### Part 4: Cayley Pullback and Boundary Uniqueness -/

section CayleyPullbackAndUniqueness

variable {a : ℝ}

/-- Reflection `s ↦ Φ (a - s)` belongs to `Complex.IsRightHalfPlaneHardy` at abscissa `0` with
boundary trace `y ↦ boundaryFunTwo Φ (-y)`. -/
theorem isRightHalfPlaneHardy_flip (Φ : LeftHalfPlaneHardySpace a 2) :
    IsRightHalfPlaneHardy (fun s : ℂ ↦ Φ ((a : ℂ) - s))
      (fun y : ℝ ↦ boundaryFunTwo Φ (-y)) 0 := by
  have hI_sq_int : Integrable (fun t : ℝ ↦ ‖boundaryFunTwo Φ (-t)‖ ^ 2) volume :=
    (integrable_norm_sq_boundaryFunTwo Φ).comp_neg
  have hI_sq_eq : ∫ t : ℝ, ‖boundaryFunTwo Φ (-t)‖ ^ 2 = ‖Φ‖ ^ 2 := by
    rw [integral_neg_eq_self (fun t : ℝ ↦ ‖boundaryFunTwo Φ t‖ ^ 2) volume,
      integral_norm_sq_boundaryFunTwo_eq]
  have harg : ∀ ε t : ℝ, (a : ℂ) - (((0 + ε : ℝ) : ℂ) + (t : ℂ) * I) =
      ((a - ε : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := fun _ _ ↦ by push_cast; ring
  have hmemLp_sub : ∀ {ε : ℝ}, 0 < ε →
      MemLp (fun y : ℝ ↦ Φ (((a - ε : ℝ) : ℂ) + (y : ℂ) * I) - boundaryFunTwo Φ y)
        2 volume := fun {ε} hε ↦
    (by simpa only [ofReal_two_eq] using Φ.memLp_vertical (sub_lt_self a hε) :
      MemLp (fun y : ℝ ↦ Φ (((a - ε : ℝ) : ℂ) + (y : ℂ) * I)) 2 volume).sub
      (memLp_boundaryFunTwo Φ)
  rw [isRightHalfPlaneHardy_iff]
  refine ⟨?_, ?_, ?_, ‖Φ‖ ^ 2, sq_nonneg _, ?_, ?_⟩
  · intro s hs
    have hsa : (a : ℂ) - s ∈ leftHalfPlane a := by
      change ((a : ℂ) - s).re < a
      simp only [sub_re, ofReal_re]; linarith [show (0 : ℝ) < s.re from hs]
    exact (Φ.analyticAt hsa).comp (analyticAt_const.sub analyticAt_id)
  · exact (aestronglyMeasurable_boundaryFunTwo Φ).comp_quasiMeasurePreserving
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  · intro x₁ x₂ hx₁₂
    have hsub_lim : Tendsto (fun ε : ℝ ↦ a - ε) (𝓝 0) (𝓝 a) := by
      simpa only [sub_zero, id_eq] using
        (tendsto_const_nhds (x := a)).sub (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
    have hcomp_lim : Tendsto (fun ε : ℝ ↦ a - ε) (𝓝[>] 0) (𝓝[<] a) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hsub_lim.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact sub_lt_self a hε)
    have hsq_lim : Tendsto (fun ε : ℝ ↦
        ∫ y : ℝ, ‖Φ (((a - ε : ℝ) : ℂ) + (y : ℂ) * I) - boundaryFunTwo Φ y‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have h0 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (Φ.tendsto_eLpNorm_vertical_sub_boundaryFunTwo.comp hcomp_lim)
      have hsq : Tendsto (fun ε : ℝ ↦
          ((eLpNorm (fun y : ℝ ↦ Φ (((a - ε : ℝ) : ℂ) + (y : ℂ) * I) - boundaryFunTwo Φ y)
            2 volume).toReal) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow] using h0.pow 2
      refine hsq.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hm := hmemLp_sub hε
      rw [← Lp.norm_toLp _ hm, ← Lp.integral_norm_sq_eq_norm_sq (hm.toLp _)]
      exact integral_congr_ae (hm.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])
    refine squeeze_zero' (.of_forall fun ε ↦
        intervalIntegral.integral_nonneg hx₁₂ fun _ _ ↦ sq_nonneg _) ?_ hsq_lim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hint_diff : Integrable (fun y : ℝ ↦
        ‖Φ (((a - ε : ℝ) : ℂ) + (y : ℂ) * I) - boundaryFunTwo Φ y‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (hmemLp_sub hε).aestronglyMeasurable).mp (hmemLp_sub hε)
    have hchg : ∫ t in x₁..x₂,
        ‖Φ ((a : ℂ) - (((0 + ε : ℝ) : ℂ) + (t : ℂ) * I)) - boundaryFunTwo Φ (-t)‖ ^ 2 =
        ∫ y in (-x₂)..(-x₁), ‖Φ (((a - ε : ℝ) : ℂ) + (y : ℂ) * I) - boundaryFunTwo Φ y‖ ^ 2 := by
      rw [← intervalIntegral.integral_comp_neg
        (fun y : ℝ ↦ ‖Φ (((a - ε : ℝ) : ℂ) + (y : ℂ) * I) - boundaryFunTwo Φ y‖ ^ 2)]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [harg]
    rw [hchg, intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hint_diff (ae_of_all _ fun _ ↦ sq_nonneg _)
  · intro x; refine ⟨hI_sq_int.integrableOn, ?_⟩
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_le_integral hI_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)).trans_eq hI_sq_eq
  · intro ε hε x
    have hσ : a - ε < a := sub_lt_self a hε
    have hint_ε : Integrable (fun y : ℝ ↦ ‖Φ (((a - ε : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Φ.continuous_vertical hσ).aestronglyMeasurable).mp
        (by simpa only [ofReal_two_eq] using Φ.memLp_vertical hσ)
    have hchg : ∫ t in x..(x + 1), ‖Φ ((a : ℂ) - (((0 + ε : ℝ) : ℂ) + (t : ℂ) * I))‖ ^ 2 =
        ∫ y in (-(x + 1))..(-x), ‖Φ (((a - ε : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
      rw [← intervalIntegral.integral_comp_neg
        (fun y : ℝ ↦ ‖Φ (((a - ε : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ 2)]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [harg]
    rw [hchg, intervalIntegral.integral_of_le (by linarith)]
    calc ∫ y in Set.Ioc (-(x + 1)) (-x), ‖Φ (((a - ε : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ 2
        ≤ ∫ y : ℝ, ‖Φ (((a - ε : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ 2 :=
          setIntegral_le_integral hint_ε (ae_of_all _ fun _ ↦ sq_nonneg _)
      _ = ‖Φ.sliceLpTwo hσ‖ ^ 2 := (Φ.norm_sliceLpTwo_sq_eq hσ).symm
      _ ≤ ‖Φ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (Φ.norm_sliceLpTwo_le hσ) 2

/-- **Cayley pullback of `H²(ℂ_{<a})` to `TauCeti.HardySpace`**. -/
theorem exists_hardySpace_pullback_leftHalfPlane (Φ : LeftHalfPlaneHardySpace a 2)
    {D : ℝ} (hD : 0 < D) :
    ∃ h : TauCeti.HardySpace,
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        h.diskFunction z = Φ ((a : ℂ) - rightHalfPlaneCayley 0 D z)) ∧
      ∀ᵐ θ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
        (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
          ((θ / (2 * Real.pi) : ℝ) : UnitAddCircle) =
          boundaryFunTwo Φ (D * Real.tan (θ / 2)) := by
  simpa only [neg_neg, neg_mul] using (isRightHalfPlaneHardy_flip Φ).exists_hardySpace_pullback hD

/-- **Almost-everywhere boundary nonvanishing on `H²(ℂ_{<a})`**: if `Φ ≠ 0`, then
`boundaryFunTwo Φ y ≠ 0` for Lebesgue-almost every `y : ℝ`. -/
theorem ae_ne_zero_boundaryFunTwo {Φ : LeftHalfPlaneHardySpace a 2} (hΦ : Φ ≠ 0) :
    ∀ᵐ y : ℝ ∂volume, boundaryFunTwo Φ y ≠ 0 := by
  have hne : ∃ s₀ : ℂ, 0 < s₀.re ∧ Φ ((a : ℂ) - s₀) ≠ 0 := by
    by_contra h; push Not at h; apply hΦ; ext z hz
    simpa using h ((a : ℂ) - z) (by simp only [sub_re, ofReal_re]; exact sub_pos.mpr hz)
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    ((isRightHalfPlaneHardy_flip Φ).ae_ne_zero hne) |>.mono fun y hy ↦ by simpa using hy

/-- **Boundary uniqueness on sets of positive measure**: if `boundaryFunTwo Φ` vanishes a.e. on
a set `E ⊆ ℝ` with `volume E ≠ 0`, then `Φ = 0`. -/
theorem eq_zero_of_ae_eq_zero_on_pos_measure_boundaryFunTwo (Φ : LeftHalfPlaneHardySpace a 2)
    {E : Set ℝ} (hE : volume E ≠ 0) (hΦE : ∀ᵐ y ∂volume.restrict E, boundaryFunTwo Φ y = 0) :
    Φ = 0 := by
  by_contra hΦ
  have hae : ∀ᵐ y ∂volume.restrict E, boundaryFunTwo Φ y ≠ 0 :=
    ae_restrict_of_ae (ae_ne_zero_boundaryFunTwo hΦ)
  have hbot : ∀ᵐ y ∂volume.restrict E, False := by
    filter_upwards [hΦE, hae] with y h1 h2 using h2 h1
  rw [ae_iff] at hbot
  have hE0 : volume.restrict E Set.univ = 0 := by simpa using hbot
  rw [Measure.restrict_apply_univ] at hE0
  exact hE hE0

/-- **Boundary uniqueness on nonempty open intervals**: if `boundaryFunTwo Φ` vanishes on `(x₁, x₂)`
with `x₁ < x₂`, then `Φ = 0`. -/
theorem eq_zero_of_eq_zero_on_Ioo_boundaryFunTwo (Φ : LeftHalfPlaneHardySpace a 2)
    {x₁ x₂ : ℝ} (hx : x₁ < x₂) (hΦ : ∀ y ∈ Set.Ioo x₁ x₂, boundaryFunTwo Φ y = 0) :
    Φ = 0 := by
  have hE : volume (Set.Ioo x₁ x₂) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hx)).ne'
  exact Φ.eq_zero_of_ae_eq_zero_on_pos_measure_boundaryFunTwo hE
    (ae_restrict_of_forall_mem measurableSet_Ioo hΦ)

end CayleyPullbackAndUniqueness

end LeftHalfPlaneHardySpace

/-! ### Part 5: Concrete Hilbert-Space Witnesses -/

section Witnesses

open scoped LeftHalfPlaneHardySpace

/-- Concrete nonzero element `s ↦ (s - (a + d))⁻¹` of `LeftHalfPlaneHardySpace a 2` for `d > 0`. -/
def hardyTwoInvSub (a d : ℝ) (hd : 0 < d) : LeftHalfPlaneHardySpace a 2 :=
  have hw := isInLeftHalfPlaneHardy_inv_sub (a := a) (p := 2) (w := ((a + d : ℝ) : ℂ))
    (by simpa using hd) one_lt_two
  LeftHalfPlaneHardySpace.mkOfDifferentiableOn (fun s : ℂ ↦ (s - ((a + d : ℝ) : ℂ))⁻¹)
    hw.1 hw.2

/-- Pointwise evaluation of `hardyTwoInvSub` on `leftHalfPlane a`. -/
@[simp] theorem hardyTwoInvSub_apply_of_mem {a d : ℝ} (hd : 0 < d) {s : ℂ}
    (hs : s ∈ leftHalfPlane a) :
    hardyTwoInvSub a d hd s = (s - ((a + d : ℝ) : ℂ))⁻¹ :=
  LeftHalfPlaneHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hs

/-- Vertical slice evaluation of `hardyTwoInvSub` for `σ < a`. -/
theorem hardyTwoInvSub_apply_vertical {a d σ : ℝ} (hd : 0 < d) (hσ : σ < a) (y : ℝ) :
    hardyTwoInvSub a d hd ((σ : ℂ) + (y : ℂ) * I) =
      ((σ : ℂ) + (y : ℂ) * I - ((a + d : ℝ) : ℂ))⁻¹ :=
  hardyTwoInvSub_apply_of_mem hd (by simpa using hσ)

/-- Exact a.e. formula for the `L²(ℝ)` boundary trace of `hardyTwoInvSub a d hd`. -/
theorem boundaryFunTwo_hardyTwoInvSub_ae {a d : ℝ} (hd : 0 < d) :
    LeftHalfPlaneHardySpace.boundaryFunTwo (hardyTwoInvSub a d hd) =ᵐ[volume]
      fun y : ℝ ↦ ((a : ℂ) + (y : ℂ) * I - ((a + d : ℝ) : ℂ))⁻¹ := by
  filter_upwards [(hardyTwoInvSub a d hd).ae_tendsto_boundaryFunTwo] with y hy
  have hne : (a : ℂ) + (y : ℂ) * I - ((a + d : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
    have hre : a = a + d := by simpa using congrArg Complex.re h0
    linarith
  have hc : ContinuousAt (fun σ : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - ((a + d : ℝ) : ℂ))⁻¹) a :=
    ((Complex.continuous_ofReal.continuousAt.add continuousAt_const).sub
      continuousAt_const).inv₀ hne
  have hlim : Tendsto (fun σ : ℝ ↦ hardyTwoInvSub a d hd ((σ : ℂ) + (y : ℂ) * I))
      (𝓝[<] a) (𝓝 (((a : ℂ) + (y : ℂ) * I - ((a + d : ℝ) : ℂ))⁻¹)) :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact (hardyTwoInvSub_apply_vertical hd hσ y).symm)
  have : (𝓝[<] a).NeBot := nhdsWithin_Iio_neBot (le_refl a)
  exact tendsto_nhds_unique hy hlim

/-- Exact Hilbert inner product `⟪hardyTwoInvSub a d₁, hardyTwoInvSub a d₂⟫_ℂ = 2π / (d₁ + d₂)`. -/
theorem inner_hardyTwoInvSub (a : ℝ) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    ⟪hardyTwoInvSub a d₁ hd₁, hardyTwoInvSub a d₂ hd₂⟫_ℂ =
      ((2 * Real.pi / (d₁ + d₂) : ℝ) : ℂ) := by
  rw [LeftHalfPlaneHardySpace.inner_eq_integral_boundaryFunTwo]
  let z : ℂ := ((a - d₁ : ℝ) : ℂ)
  have hz : z.re < a := by simp only [z, ofReal_re]; linarith
  have hcauchy := (hardyTwoInvSub a d₂ hd₂).cauchy_integral_boundaryFunTwo_of_re_lt hz
  have heval : hardyTwoInvSub a d₂ hd₂ z = -(((d₁ + d₂ : ℝ) : ℂ)⁻¹) := by
    rw [hardyTwoInvSub_apply_of_mem hd₂ hz,
      show z - ((a + d₂ : ℝ) : ℂ) = -((d₁ + d₂ : ℝ) : ℂ) by dsimp only [z]; push_cast; ring,
      inv_neg]
  rw [heval] at hcauchy
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hint_eq : ∫ y : ℝ, LeftHalfPlaneHardySpace.boundaryFunTwo (hardyTwoInvSub a d₂ hd₂) y /
      ((a : ℂ) + (y : ℂ) * I - z) = -(2 * Real.pi : ℂ) * ((d₁ + d₂ : ℝ) : ℂ)⁻¹ := by
    rw [← one_mul (∫ y : ℝ, _ / _), ← mul_inv_cancel₀ hpi, mul_assoc, hcauchy]; ring
  have hneg_eq : ∫ y : ℝ,
      starRingEnd ℂ (LeftHalfPlaneHardySpace.boundaryFunTwo (hardyTwoInvSub a d₁ hd₁) y) *
        LeftHalfPlaneHardySpace.boundaryFunTwo (hardyTwoInvSub a d₂ hd₂) y =
      -(∫ y : ℝ, LeftHalfPlaneHardySpace.boundaryFunTwo (hardyTwoInvSub a d₂ hd₂) y /
        ((a : ℂ) + (y : ℂ) * I - z)) := by
    rw [← integral_neg]; refine integral_congr_ae ?_
    filter_upwards [boundaryFunTwo_hardyTwoInvSub_ae (a := a) hd₁] with y hy
    have hconj : starRingEnd ℂ ((a : ℂ) + (y : ℂ) * I - ((a + d₁ : ℝ) : ℂ)) =
        -((a : ℂ) + (y : ℂ) * I - z) := by
      dsimp only [z]; apply Complex.ext <;> simp
    rw [hy, map_inv₀, hconj, inv_neg, div_eq_mul_inv]; ring
  rw [hneg_eq, hint_eq]; push_cast; ring

/-- Exact squared norm `‖hardyTwoInvSub a d hd‖ ^ 2 = π / d`. -/
theorem norm_sq_hardyTwoInvSub (a : ℝ) {d : ℝ} (hd : 0 < d) :
    ‖hardyTwoInvSub a d hd‖ ^ 2 = Real.pi / d := by
  have h1 := norm_sq_eq_re_inner (𝕜 := ℂ) (hardyTwoInvSub a d hd)
  rw [inner_hardyTwoInvSub a hd hd, RCLike.re_to_complex, Complex.ofReal_re] at h1
  rw [h1]; field_simp [hd.ne']; ring

/-- `hardyTwoInvSub a d hd` is nonzero in `LeftHalfPlaneHardySpace a 2`. -/
theorem hardyTwoInvSub_ne_zero (a : ℝ) {d : ℝ} (hd : 0 < d) :
    hardyTwoInvSub a d hd ≠ 0 := by
  intro h0
  have hsq := norm_sq_hardyTwoInvSub a hd
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  linarith [div_pos Real.pi_pos hd]

end Witnesses

end Complex
