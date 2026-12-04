/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ComplexStepCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Complex-Step Ball Smoothing and Spherical Imaginary-Part Gradient Oracles

For a real-valued objective `f : E → ℝ` admitting a holomorphic extension `F : EC → ℂ` on an open
neighborhood `Ω ⊆ EC` along a continuous `ℝ`-linear embedding `ιC : E →L[ℝ] EC`, perturbing `x : E`
in purely imaginary directions `complexLift ιC x (δ • v) = ιC x + I • ιC (δ • v)` eliminates
subtractive cancellation while smoothing `f` over the unit ball. Via the coordinate-free
multivariate Cauchy–Riemann equations and localized unit-ball divergence theorem in
`PaperLib.Optimization.FirstOrder.ComplexStepCalculus`, the exact Fréchet gradient of
`complexBallSmooth ιC δ F` equals the spherical expectation of the single-evaluation imaginary-part
estimator `complexSphereOracle ιC δ F x`.

## Main declarations

* `Optimization.complexSphereOracle`, `Optimization.complexBallSmooth`: single-evaluation spherical
  imaginary-part gradient oracle and complex-step unit-ball smoothing.
* `Optimization.norm_integral_complexSphereOracle_sub_le`,
  `Optimization.integral_norm_complexSphereOracle_sq_le`,
  `Optimization.integral_complexSphereOracle_descent_le`: master expectation-bias, second-moment,
  and canonical step-size `1 / (d * L)` descent bounds.
* `Optimization.hasFDerivAt_complexBallSmooth`,
  `Optimization.tendsto_integral_complexSphereOracle`: Stokes–Cauchy–Riemann gradient unbiasedness
  and vanishing-radius consistency (`δ → 0⁺`).
* `Optimization.complexBallSmooth_sum_sq_eq`, `Optimization.integral_complexSphereOracle_sum_sq_eq`,
  `Optimization.im_complexStep_cube_div`, `Optimization.not_convexOn_re_complexStep_pow_four`,
  `Optimization.not_convexOn_complexBallSmooth_pow_four`: quadratic exactness, cubic `O(δ ^ 2)`
  bias, and quartic loss-of-convexity witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace

namespace Optimization

/-! ### Section 1: Complex-step ball smoothing and spherical imaginary oracle -/

section OracleDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℂ EC]

/-- Single-evaluation spherical imaginary-part gradient oracle
`(finrank ℝ E / δ) • ((F (complexLift ιC x (δ • u))).im • u)`. -/
def complexSphereOracle (ιC : E →L[ℝ] EC) (δ : ℝ) (F : EC → ℂ) (x : E)
    (u : sphere (0 : E) 1) : E :=
  ((finrank ℝ E : ℝ) / δ) • ((F (complexLift ιC x (δ • (u : E)))).im • (u : E))

/-- Defining formula for `Optimization.complexSphereOracle`. -/
theorem complexSphereOracle_def (ιC : E →L[ℝ] EC) (δ : ℝ) (F : EC → ℂ) (x : E)
    (u : sphere (0 : E) 1) : complexSphereOracle ιC δ F x u =
      ((finrank ℝ E : ℝ) / δ) • ((F (complexLift ιC x (δ • (u : E)))).im • (u : E)) := by rfl

@[simp, grind =] theorem complexSphereOracle_zero_radius (ιC : E →L[ℝ] EC) (F : EC → ℂ) (x : E)
    (u : sphere (0 : E) 1) : complexSphereOracle ιC 0 F x u = 0 := by simp [complexSphereOracle]

@[simp, grind =] theorem complexSphereOracle_zero_fun (ιC : E →L[ℝ] EC) (δ : ℝ) (x : E)
    (u : sphere (0 : E) 1) : complexSphereOracle ιC δ 0 x u = 0 := by simp [complexSphereOracle]

/-- Adding a real constant to `F` leaves `complexSphereOracle` unchanged because `(c : ℂ).im = 0`,
eliminating zeroth-order subtractive cancellation. -/
@[simp] theorem complexSphereOracle_add_const_real (ιC : E →L[ℝ] EC) (δ : ℝ) (c : ℝ) (F : EC → ℂ)
    (x : E) (u : sphere (0 : E) 1) :
    complexSphereOracle ιC δ (fun z ↦ F z + (c : ℂ)) x u = complexSphereOracle ιC δ F x u := by
  simp [complexSphereOracle]

/-- On any real constant function `z ↦ (c : ℂ)`, `complexSphereOracle` vanishes identically. -/
@[simp] theorem complexSphereOracle_const_real (ιC : E →L[ℝ] EC) (δ : ℝ) (c : ℝ) (x : E)
    (u : sphere (0 : E) 1) : complexSphereOracle ιC δ (fun _ ↦ (c : ℂ)) x u = 0 := by
  simp [complexSphereOracle]

/-- `complexSphereOracle` commutes with negation of `F`. -/
theorem complexSphereOracle_neg (ιC : E →L[ℝ] EC) (δ : ℝ) (F : EC → ℂ) (x : E)
    (u : sphere (0 : E) 1) :
    complexSphereOracle ιC δ (-F) x u = -complexSphereOracle ιC δ F x u := by
  simp [complexSphereOracle, neg_smul, smul_neg]

end OracleDef

section SmoothingAndBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℂ EC]

private lemma integrable_uniformSphereMeasure_of_continuous {α : Type*} [NormedAddCommGroup α]
    {f : sphere (0 : E) 1 → α} (hf : Continuous f) :
    Integrable f (TauCeti.Probability.uniformSphereMeasure E) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_uniformBallMeasure_of_continuousOn {α : Type*} [NormedAddCommGroup α]
    {f : E → α} (hf : ContinuousOn f (closedBall (0 : E) 1)) :
    Integrable f (TauCeti.Probability.uniformBallMeasure (0 : E) 1) := by
  rw [← Measure.restrict_eq_self_of_ae_mem
    (TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure (0 : E) 1)]
  exact hf.integrableOn_compact (isCompact_closedBall (0 : E) 1)

/-- Complex-step unit-ball smoothing
`x ↦ ∫ v, (F (complexLift ιC x (δ • v))).re ∂uniformBallMeasure 0 1`. -/
def complexBallSmooth (ιC : E →L[ℝ] EC) (δ : ℝ) (F : EC → ℂ) (x : E) : ℝ :=
  ∫ v, (F (complexLift ιC x (δ • v))).re ∂TauCeti.Probability.uniformBallMeasure (0 : E) 1

/-- Defining formula for `Optimization.complexBallSmooth`. -/
theorem complexBallSmooth_def (ιC : E →L[ℝ] EC) (δ : ℝ) (F : EC → ℂ) (x : E) :
    complexBallSmooth ιC δ F x = ∫ v, (F (complexLift ιC x (δ • v))).re
      ∂TauCeti.Probability.uniformBallMeasure (0 : E) 1 := by rfl

@[simp, grind =] theorem complexBallSmooth_zero (ιC : E →L[ℝ] EC) (F : EC → ℂ) (x : E) :
    complexBallSmooth ιC 0 F x = (F (ιC x)).re := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure (c := (0 : E)) zero_le_one
  simp [complexBallSmooth]

@[simp] theorem complexBallSmooth_const (ιC : E →L[ℝ] EC) (δ : ℝ) (c : ℂ) (x : E) :
    complexBallSmooth ιC δ (fun _ ↦ c) x = c.re := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure (c := (0 : E)) zero_le_one
  simp [complexBallSmooth]

@[simp, grind =] theorem complexBallSmooth_zero_fun (ιC : E →L[ℝ] EC) (δ : ℝ) (x : E) :
    complexBallSmooth ιC δ 0 x = 0 := by simp [complexBallSmooth]

/-- `complexBallSmooth` commutes with negation of `F`. -/
theorem complexBallSmooth_neg (ιC : E →L[ℝ] EC) (δ : ℝ) (F : EC → ℂ) (x : E) :
    complexBallSmooth ιC δ (-F) x = -complexBallSmooth ιC δ F x := by
  simp [complexBallSmooth, integral_neg]

/-! ### Section 2: Master pointwise-to-integral oracle bounds -/

/-- **Master expectation-bias bound (`O(B / δ)`):** if `u ↦ (F (complexLift ιC x (δ • u))).im` is
continuous on `sphere 0 1` and uniformly within `B` of `δ * ⟪g, u⟫`, then on any nontrivial `E`
the spherical expectation of `complexSphereOracle` is within `(finrank ℝ E / δ) * B` of `g`. -/
theorem norm_integral_complexSphereOracle_sub_le [Nontrivial E] {ιC : E →L[ℝ] EC} {F : EC → ℂ}
    {x g : E} {δ B : ℝ} (hδ : 0 < δ)
    (hcont : Continuous (fun u : sphere (0 : E) 1 ↦ (F (complexLift ιC x (δ • (u : E)))).im))
    (hB : ∀ u : sphere (0 : E) 1,
      |(F (complexLift ιC x (δ • (u : E)))).im - δ * ⟪g, (u : E)⟫| ≤ B) :
    ‖(∫ u : sphere (0 : E) 1, complexSphereOracle ιC δ F x u
        ∂TauCeti.Probability.uniformSphereMeasure E) - g‖ ≤
      (finrank ℝ E : ℝ) / δ * B := by
  let m := TauCeti.Probability.uniformSphereMeasure E
  set d := (finrank ℝ E : ℝ)
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  let r : sphere (0 : E) 1 → ℝ := fun u ↦
    (F (complexLift ιC x (δ • (u : E)))).im - δ * ⟪g, (u : E)⟫
  have hr_cont : Continuous r :=
    hcont.sub (continuous_const.mul (continuous_const.inner continuous_subtype_val))
  have hdecomp : ∀ u : sphere (0 : E) 1,
      complexSphereOracle ιC δ F x u =
        d • (⟪g, (u : E)⟫ • (u : E)) + (d / δ * r u) • (u : E) := fun u ↦ by
    have hφ : (F (complexLift ιC x (δ • (u : E)))).im = δ * ⟪g, (u : E)⟫ + r u := by
      dsimp [r]; ring
    rw [complexSphereOracle_def, hφ, add_smul, smul_add, smul_smul, smul_smul, ← smul_assoc]
    congr 2
    dsimp only [d]
    rw [smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hδ.ne']
  have hint1 : Integrable (fun u : sphere (0 : E) 1 ↦ d • (⟪g, (u : E)⟫ • (u : E))) m :=
    integrable_uniformSphereMeasure_of_continuous
      (((continuous_const.inner continuous_subtype_val).smul continuous_subtype_val).const_smul d)
  have hint2 : Integrable (fun u : sphere (0 : E) 1 ↦ (d / δ * r u) • (u : E)) m :=
    integrable_uniformSphereMeasure_of_continuous
      ((continuous_const.mul hr_cont).smul continuous_subtype_val)
  have hint_sum : (∫ u : sphere (0 : E) 1, complexSphereOracle ιC δ F x u ∂m) =
      g + ∫ u : sphere (0 : E) 1, (d / δ * r u) • (u : E) ∂m := by
    rw [integral_congr_ae (Eventually.of_forall hdecomp), integral_add hint1 hint2]
    congr 1
    rw [integral_smul]
    exact smul_integral_inner_smul_uniformSphereMeasure g
  rw [hint_sum, add_sub_cancel_left]
  calc ‖∫ u : sphere (0 : E) 1, (d / δ * r u) • (u : E) ∂m‖
      ≤ ∫ u : sphere (0 : E) 1, ‖(d / δ * r u) • (u : E)‖ ∂m := norm_integral_le_integral_norm _
    _ ≤ ∫ _u : sphere (0 : E) 1, d / δ * B ∂m := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (div_nonneg hd_nn hδ.le)]
        exact mul_le_mul_of_nonneg_left (hB u) (div_nonneg hd_nn hδ.le)
    _ = d / δ * B := by simp [probReal_univ]

/-- **Master second-moment bound:** under the uniform pointwise residual bound `B` on `sphere 0 1`,
`∫ u, ‖complexSphereOracle ιC δ F x u‖ ^ 2 ∂uniformSphereMeasure E ≤
  d * ‖g‖ ^ 2 + 2 * d * √d / δ * ‖g‖ * B + d ^ 2 / δ ^ 2 * B ^ 2`. -/
theorem integral_norm_complexSphereOracle_sq_le {ιC : E →L[ℝ] EC} {F : EC → ℂ} {x g : E}
    {δ B : ℝ} (hδ : 0 < δ)
    (hcont : Continuous (fun u : sphere (0 : E) 1 ↦ (F (complexLift ιC x (δ • (u : E)))).im))
    (hB : ∀ u : sphere (0 : E) 1,
      |(F (complexLift ιC x (δ • (u : E)))).im - δ * ⟪g, (u : E)⟫| ≤ B) :
    ∫ u : sphere (0 : E) 1, ‖complexSphereOracle ιC δ F x u‖ ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure E ≤
      (finrank ℝ E : ℝ) * ‖g‖ ^ 2 +
        2 * (finrank ℝ E : ℝ) * Real.sqrt (finrank ℝ E) / δ * ‖g‖ * B +
        (finrank ℝ E : ℝ) ^ 2 / δ ^ 2 * B ^ 2 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hm0 : TauCeti.Probability.uniformSphereMeasure E = 0 := Subsingleton.elim _ _
    simp [hm0, Module.finrank_zero_of_subsingleton]
  let m := TauCeti.Probability.uniformSphereMeasure E
  set d := (finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.2 finrank_pos
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq E zero_le_one
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ⟨v₀, mem_sphere_zero_iff_norm.2 hv₀⟩)
  have hint_lhs : Integrable (fun u : sphere (0 : E) 1 ↦ ‖complexSphereOracle ιC δ F x u‖ ^ 2) m :=
    integrable_uniformSphereMeasure_of_continuous
      (((continuous_const.smul (hcont.smul continuous_subtype_val)).norm).pow 2)
  have hint_sq : Integrable (fun u : sphere (0 : E) 1 ↦ d ^ 2 * ⟪g, (u : E)⟫ ^ 2) m :=
    integrable_uniformSphereMeasure_of_continuous
      (continuous_const.mul ((continuous_const.inner continuous_subtype_val).pow 2))
  have hint_abs : Integrable (fun u : sphere (0 : E) 1 ↦ 2 * d ^ 2 / δ * B * |⟪g, (u : E)⟫|) m :=
    integrable_uniformSphereMeasure_of_continuous
      (continuous_const.mul (continuous_const.inner continuous_subtype_val).abs)
  have hint_12 : Integrable (fun u : sphere (0 : E) 1 ↦
      d ^ 2 * ⟪g, (u : E)⟫ ^ 2 + 2 * d ^ 2 / δ * B * |⟪g, (u : E)⟫|) m := hint_sq.add hint_abs
  have hpt : ∀ u : sphere (0 : E) 1, ‖complexSphereOracle ιC δ F x u‖ ^ 2 ≤
      (d ^ 2 * ⟪g, (u : E)⟫ ^ 2 + 2 * d ^ 2 / δ * B * |⟪g, (u : E)⟫|) + d ^ 2 / δ ^ 2 * B ^ 2 :=
    fun u ↦ by
      set r := (F (complexLift ιC x (δ • (u : E)))).im - δ * ⟪g, (u : E)⟫
      have hφ : (F (complexLift ιC x (δ • (u : E)))).im = δ * ⟪g, (u : E)⟫ + r := by
        dsimp [r]; ring
      rw [complexSphereOracle_def, hφ, norm_smul, norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
      have hcross : ⟪g, (u : E)⟫ * r ≤ |⟪g, (u : E)⟫| * B :=
        (le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left (hB u) (abs_nonneg _)))
      have hrsq : r ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg r) (hB u) 2
      have hexp : (d / δ) ^ 2 * (δ * ⟪g, (u : E)⟫ + r) ^ 2 =
          d ^ 2 * ⟪g, (u : E)⟫ ^ 2 + 2 * d ^ 2 / δ * (⟪g, (u : E)⟫ * r) +
            d ^ 2 / δ ^ 2 * r ^ 2 := by
        have hδ_ne : δ ≠ 0 := hδ.ne'; field_simp; ring
      rw [hexp]
      have hc1 : 0 ≤ 2 * d ^ 2 / δ := by positivity
      have hc2 : 0 ≤ d ^ 2 / δ ^ 2 := by positivity
      nlinarith
  calc ∫ u : sphere (0 : E) 1, ‖complexSphereOracle ιC δ F x u‖ ^ 2 ∂m
      ≤ ∫ u : sphere (0 : E) 1,
          ((d ^ 2 * ⟪g, (u : E)⟫ ^ 2 + 2 * d ^ 2 / δ * B * |⟪g, (u : E)⟫|) +
            d ^ 2 / δ ^ 2 * B ^ 2) ∂m :=
        integral_mono hint_lhs (hint_12.add (integrable_const _)) hpt
    _ = d ^ 2 * (‖g‖ ^ 2 / d) +
          (2 * d ^ 2 / δ * B) * (∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫| ∂m) +
          d ^ 2 / δ ^ 2 * B ^ 2 := by
        rw [integral_add hint_12 (integrable_const _),
          integral_add hint_sq hint_abs, integral_const_mul, integral_const_mul,
          PaperLib.Optimization.integral_inner_sq_uniformSphereMeasure g,
          integral_const, probReal_univ, one_smul]
    _ ≤ d ^ 2 * (‖g‖ ^ 2 / d) + (2 * d ^ 2 / δ * B) * (‖g‖ / Real.sqrt d) +
          d ^ 2 / δ ^ 2 * B ^ 2 := by
        gcongr; exact integral_abs_inner_uniformSphereMeasure_le g
    _ = d * ‖g‖ ^ 2 + 2 * d * Real.sqrt d / δ * ‖g‖ * B + d ^ 2 / δ ^ 2 * B ^ 2 := by
        have hd_ne : d ≠ 0 := hd_pos.ne'
        have hsd_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd_pos).ne'
        have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
        have h1 : d ^ 2 * (‖g‖ ^ 2 / d) = d * ‖g‖ ^ 2 := by field_simp
        have h2 : (2 * d ^ 2 / δ * B) * (‖g‖ / Real.sqrt d) =
            2 * d * Real.sqrt d / δ * ‖g‖ * B := by
          conv_lhs => rw [show d ^ 2 = d * (Real.sqrt d * Real.sqrt d) by rw [hsq]; ring]
          field_simp
        rw [h1, h2]

/-- **Master step-size descent bound (`μ = 1 / (d * L)`):** at the canonical step size
`μ = 1 / (finrank ℝ E * L)`, the linear residual cross-term cancels identically pointwise on
`sphere 0 1`, yielding expected `L`-smooth quadratic progress `-‖g‖ ^ 2 / (2 * d * L) +
B ^ 2 / (2 * δ ^ 2 * L)`. -/
theorem integral_complexSphereOracle_descent_le [Nontrivial E] {ιC : E →L[ℝ] EC} {F : EC → ℂ}
    {x g : E} {δ B L : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hcont : Continuous (fun u : sphere (0 : E) 1 ↦ (F (complexLift ιC x (δ • (u : E)))).im))
    (hB : ∀ u : sphere (0 : E) 1,
      |(F (complexLift ιC x (δ • (u : E)))).im - δ * ⟪g, (u : E)⟫| ≤ B) :
    let μ := 1 / ((finrank ℝ E : ℝ) * L)
    ∫ u : sphere (0 : E) 1,
        (-μ * ⟪g, complexSphereOracle ιC δ F x u⟫ +
          L / 2 * μ ^ 2 * ‖complexSphereOracle ιC δ F x u‖ ^ 2)
        ∂TauCeti.Probability.uniformSphereMeasure E ≤
      -‖g‖ ^ 2 / (2 * (finrank ℝ E : ℝ) * L) + B ^ 2 / (2 * δ ^ 2 * L) := by
  intro μ
  let m := TauCeti.Probability.uniformSphereMeasure E
  set d := (finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.2 finrank_pos
  have hG_cont : Continuous (fun u : sphere (0 : E) 1 ↦ complexSphereOracle ιC δ F x u) :=
    continuous_const.smul (hcont.smul continuous_subtype_val)
  have hint_lhs : Integrable (fun u : sphere (0 : E) 1 ↦
      -μ * ⟪g, complexSphereOracle ιC δ F x u⟫ +
        L / 2 * μ ^ 2 * ‖complexSphereOracle ιC δ F x u‖ ^ 2) m :=
    integrable_uniformSphereMeasure_of_continuous
      ((continuous_const.mul (continuous_const.inner hG_cont)).add
        (continuous_const.mul (hG_cont.norm.pow 2)))
  have hint_rhs1 : Integrable (fun u : sphere (0 : E) 1 ↦ -(1 / (2 * L)) * ⟪g, (u : E)⟫ ^ 2) m :=
    integrable_uniformSphereMeasure_of_continuous
      (continuous_const.mul ((continuous_const.inner continuous_subtype_val).pow 2))
  have hpt : ∀ u : sphere (0 : E) 1,
      -μ * ⟪g, complexSphereOracle ιC δ F x u⟫ +
        L / 2 * μ ^ 2 * ‖complexSphereOracle ιC δ F x u‖ ^ 2 ≤
      -(1 / (2 * L)) * ⟪g, (u : E)⟫ ^ 2 + B ^ 2 / (2 * δ ^ 2 * L) := fun u ↦ by
    set a := ⟪g, (u : E)⟫
    set r := (F (complexLift ιC x (δ • (u : E)))).im - δ * a
    have hφ : (F (complexLift ιC x (δ • (u : E)))).im = δ * a + r := by dsimp [r]; ring
    have hinner : ⟪g, complexSphereOracle ιC δ F x u⟫ = d / δ * (δ * a + r) * a := by
      rw [complexSphereOracle_def, hφ, real_inner_smul_right, real_inner_smul_right]; ring
    have hnorm : ‖complexSphereOracle ιC δ F x u‖ ^ 2 = (d / δ) ^ 2 * (δ * a + r) ^ 2 := by
      rw [complexSphereOracle_def, hφ, norm_smul, norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
    have hid : -μ * (d / δ * (δ * a + r) * a) + L / 2 * μ ^ 2 * ((d / δ) ^ 2 * (δ * a + r) ^ 2) =
        -(1 / (2 * L)) * a ^ 2 + r ^ 2 / (2 * δ ^ 2 * L) := by
      change -(1 / (d * L)) * (d / δ * (δ * a + r) * a) +
          L / 2 * (1 / (d * L)) ^ 2 * ((d / δ) ^ 2 * (δ * a + r) ^ 2) = _
      have hd_ne : d ≠ 0 := hd_pos.ne'
      have hL_ne : L ≠ 0 := hL.ne'
      have hδ_ne : δ ≠ 0 := hδ.ne'
      field_simp; ring
    rw [hinner, hnorm, hid]
    have hrsq : r ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg r) (hB u) 2
    gcongr
  calc ∫ u : sphere (0 : E) 1,
        (-μ * ⟪g, complexSphereOracle ιC δ F x u⟫ +
          L / 2 * μ ^ 2 * ‖complexSphereOracle ιC δ F x u‖ ^ 2) ∂m
      ≤ ∫ u : sphere (0 : E) 1,
          (-(1 / (2 * L)) * ⟪g, (u : E)⟫ ^ 2 + B ^ 2 / (2 * δ ^ 2 * L)) ∂m :=
        integral_mono hint_lhs (hint_rhs1.add (integrable_const _)) hpt
    _ = -(1 / (2 * L)) * (‖g‖ ^ 2 / d) + B ^ 2 / (2 * δ ^ 2 * L) := by
        rw [integral_add hint_rhs1 (integrable_const _), integral_const_mul,
          PaperLib.Optimization.integral_inner_sq_uniformSphereMeasure g,
          integral_const, probReal_univ, one_smul]
    _ = -‖g‖ ^ 2 / (2 * d * L) + B ^ 2 / (2 * δ ^ 2 * L) := by
        have hd_ne : d ≠ 0 := hd_pos.ne'
        have hL_ne : L ≠ 0 := hL.ne'
        field_simp

/-! ### Section 3: Stokes–Cauchy–Riemann gradient unbiasedness and consistency -/

/-- **Stokes–Cauchy–Riemann gradient unbiasedness:** if `F : EC → ℂ` is complex differentiable on
an open neighborhood `Ω ⊆ EC` containing `complexLift ιC x' y` for all `x' ∈ ball x ε` and
`y ∈ ball 0 δbar` with `0 < δ < δbar` and `0 < ε`, then `complexBallSmooth ιC δ F` is Fréchet
differentiable at `x` with gradient equal to the uniform-sphere expectation of
`complexSphereOracle ιC δ F x`. -/
theorem hasFDerivAt_complexBallSmooth [Nontrivial E] (ιC : E →L[ℝ] EC) {Ω : Set EC}
    (hΩ : IsOpen Ω) {F : EC → ℂ} (hF : DifferentiableOn ℂ F Ω) {δ δbar ε : ℝ} (hδ : 0 < δ)
    (hδbar : δ < δbar) (hε : 0 < ε) {x : E}
    (hmem : ∀ x' ∈ ball x ε, ∀ y ∈ ball (0 : E) δbar, complexLift ιC x' y ∈ Ω) :
    HasFDerivAt (complexBallSmooth ιC δ F)
      (innerSL ℝ (∫ u : sphere (0 : E) 1, complexSphereOracle ιC δ F x u
        ∂TauCeti.Probability.uniformSphereMeasure E)) x := by
  let b := stdOrthonormalBasis ℝ E
  let Φ : (Fin (finrank ℝ E) → ℂ) →L[ℂ] EC :=
    ∑ i : Fin (finrank ℝ E), (ContinuousLinearMap.proj i).smulRight (ιC (b i))
  let ψ : E × E → Fin (finrank ℝ E) → ℂ := fun p i ↦
    (⟪b i, p.1⟫ : ℂ) + Complex.I * (⟪b i, p.2⟫ : ℂ)
  have hΦψ : ∀ p : E × E, Φ (ψ p) = complexLift ιC p.1 p.2 := fun p ↦ by
    simp only [Φ, ψ, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    have hsplit : ∀ i : Fin (finrank ℝ E),
        ((⟪b i, p.1⟫ : ℂ) + Complex.I * (⟪b i, p.2⟫ : ℂ)) • ιC (b i) =
          ιC (⟪b i, p.1⟫ • b i) + Complex.I • ιC (⟪b i, p.2⟫ • b i) := fun i ↦ by
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, ιC.map_smul, ιC.map_smul]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← map_sum, ← map_sum, b.sum_repr', b.sum_repr',
      complexLift_def]
  have hψ_smooth : ContDiff ℝ 1 ψ := by
    rw [contDiff_pi]; intro i
    exact (Complex.ofRealCLM.contDiff.comp ((innerSL ℝ (b i)).contDiff.comp contDiff_fst)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((innerSL ℝ (b i)).contDiff.comp contDiff_snd)))
  have hH_smooth : ContDiffOn ℝ 1 (F ∘ Φ) (Φ ⁻¹' Ω) :=
    ((hF.comp Φ.differentiableOn (mapsTo_preimage Φ Ω)).contDiffOn_of_finiteDimensional
      (hΩ.preimage Φ.continuous)).restrict_scalars ℝ
  let U : Set (E × E) := ball x ε ×ˢ ball (0 : E) δbar
  have hU_open : IsOpen U := isOpen_ball.prod isOpen_ball
  have hψ_maps : MapsTo ψ U (Φ ⁻¹' Ω) := fun p hp ↦ by
    rw [mem_preimage, hΦψ p]; exact hmem p.1 hp.1 p.2 hp.2
  let uRe : E × E → ℝ := fun p ↦ (F (complexLift ιC p.1 p.2)).re
  have huRe_smooth : ContDiffOn ℝ 1 uRe U :=
    (Complex.reCLM.contDiff.comp_contDiffOn (hH_smooth.comp hψ_smooth.contDiffOn hψ_maps)).congr
      fun p _ ↦ by dsimp [uRe]; rw [hΦψ p]
  let D₁ : E × E → E →L[ℝ] ℝ := fun p ↦ (fderiv ℝ uRe p).comp (ContinuousLinearMap.inl ℝ E E)
  have hD₁_cont : ContinuousOn D₁ U :=
    (((ContinuousLinearMap.inl ℝ E E).precomp ℝ :
      ((E × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)).continuous.comp_continuousOn
        (huRe_smooth.continuousOn_fderiv_of_isOpen hU_open le_rfl))
  have hD₁_has : ∀ p ∈ U, HasFDerivAt (fun x' ↦ uRe (x', p.2)) (D₁ p) p.1 := fun p hp ↦ by
    have hd : HasFDerivAt uRe (fderiv ℝ uRe p) (p.1, p.2) := by
      simpa only [Prod.mk.eta] using ((huRe_smooth.differentiableOn one_ne_zero).differentiableAt
        (hU_open.mem_nhds hp)).hasFDerivAt
    exact hd.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
  let K : Set (E × E) := closedBall x (ε / 2) ×ˢ closedBall (0 : E) δ
  have hKU : K ⊆ U := prod_mono (closedBall_subset_ball (half_lt_self hε))
    (closedBall_subset_ball hδbar)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x (ε / 2)).prod
    (isCompact_closedBall (0 : E) δ)).exists_bound_of_continuousOn (hD₁_cont.mono hKU)
  set m := TauCeti.Probability.uniformBallMeasure (0 : E) 1
  have hm_ae : ∀ᵐ v ∂m, v ∈ closedBall (0 : E) 1 :=
    TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure (0 : E) 1
  have hmemK : ∀ {x' v : E}, x' ∈ ball x (ε / 2) → v ∈ closedBall (0 : E) 1 →
      (x', δ • v) ∈ K := fun {x' v} hx' hv ↦
    ⟨ball_subset_closedBall hx', by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le (mem_closedBall_zero_iff.1 hv)⟩
  have hD₁_int : Integrable (fun v : E ↦ D₁ (x, δ • v)) m :=
    integrable_uniformBallMeasure_of_continuousOn
      (hD₁_cont.comp (continuous_const.prodMk (continuous_const.smul continuous_id)).continuousOn
        fun v hv ↦ hKU (hmemK (mem_ball_self (half_pos hε)) hv))
  have hparam : HasFDerivAt (complexBallSmooth ιC δ F) (∫ v, D₁ (x, δ • v) ∂m) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball x (ε / 2))
      (F' := fun x' v ↦ D₁ (x', δ • v)) (bound := fun _ ↦ C) (ball_mem_nhds x (half_pos hε))
      ?_ ?_ hD₁_int.aestronglyMeasurable ?_ (integrable_const C) ?_
    · filter_upwards [ball_mem_nhds x (half_pos hε)] with x' hx'
      exact (integrable_uniformBallMeasure_of_continuousOn (huRe_smooth.continuousOn.comp
        (continuous_const.prodMk (continuous_const.smul continuous_id)).continuousOn
          fun v hv ↦ hKU (hmemK hx' hv))).aestronglyMeasurable
    · exact integrable_uniformBallMeasure_of_continuousOn (huRe_smooth.continuousOn.comp
        (continuous_const.prodMk (continuous_const.smul continuous_id)).continuousOn
          fun v hv ↦ hKU (hmemK (mem_ball_self (half_pos hε)) hv))
    · filter_upwards [hm_ae] with v hv x' hx' using hC (x', δ • v) (hmemK hx' hv)
    · filter_upwards [hm_ae] with v hv x' hx' using hD₁_has (x', δ • v) (hKU (hmemK hx' hv))
  refine hparam.congr_fderiv ?_
  let R : ℝ := δbar / δ
  have hR1 : 1 < R := (one_lt_div hδ).2 hδbar
  let hIm : E → ℝ := fun v ↦ (F (complexLift ιC x (δ • v))).im
  let eRiesz := InnerProductSpace.toDual ℝ E
  let gIm : E → E := fun v ↦ δ • eRiesz.symm (D₁ (x, δ • v))
  have hv_memU : ∀ v ∈ ball (0 : E) R, (x, δ • v) ∈ U := fun v hv ↦ by
    refine ⟨mem_ball_self hε, ?_⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hv) hδ).trans_eq
      (mul_div_cancel₀ δbar hδ.ne')
  have hgIm_cont : ContinuousOn gIm (ball (0 : E) R) :=
    continuousOn_const.smul (eRiesz.symm.continuous.comp_continuousOn
      (hD₁_cont.comp (continuous_const.prodMk (continuous_const.smul
        continuous_id)).continuousOn hv_memU))
  have hhIm_deriv : ∀ v ∈ ball (0 : E) R, HasFDerivAt hIm (innerSL ℝ (gIm v)) v := fun v hv ↦ by
    have hpU := hv_memU v hv
    have hF_at := hF.differentiableAt (hΩ.mem_nhds (hmem x hpU.1 (δ • v) hpU.2))
    have hD₁_eq := (hD₁_has (x, δ • v) hpU).unique
      (hasFDerivAt_re_complexLift_left hF_at.hasFDerivAt)
    have hy_im : HasFDerivAt (fun y' ↦ (F (complexLift ιC x y')).im) (D₁ (x, δ • v)) (δ • v) := by
      rw [hD₁_eq]; exact hasFDerivAt_im_complexLift_right hF_at.hasFDerivAt
    refine (hy_im.comp v ((hasFDerivAt_id v).const_smul δ)).congr_fderiv ?_
    have heval : innerSL ℝ (gIm v) = δ • D₁ (x, δ • v) := by
      change eRiesz (δ • eRiesz.symm (D₁ (x, δ • v))) = δ • D₁ (x, δ • v)
      rw [map_smul, eRiesz.apply_symm_apply]
    ext w; simp [heval]
  ext w
  have happly : (∫ v, D₁ (x, δ • v) ∂m) w = ∫ v, D₁ (x, δ • v) w ∂m := by
    simpa using ((ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm hD₁_int).symm
  have hgIm_inner : ∀ v : E, ⟪gIm v, w⟫ = δ * D₁ (x, δ • v) w := fun v ↦ by
    change eRiesz (δ • eRiesz.symm (D₁ (x, δ • v))) w = _
    rw [map_smul, eRiesz.apply_symm_apply, smul_apply, smul_eq_mul]
  have hdiv := integral_ball_inner_grad_eq_toSphere_of_one_lt hR1 hgIm_cont hhIm_deriv w
  simp_rw [hgIm_inner, integral_const_mul] at hdiv
  have hvol_ne : (volume : Measure E).real (ball (0 : E) 1) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne'
      measure_ball_lt_top.ne).ne'
  have hd_pos : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.2 finrank_pos
  have hball_avg : ∫ v, D₁ (x, δ • v) w ∂m =
      ((volume : Measure E).real (ball (0 : E) 1))⁻¹ *
        ∫ v in ball (0 : E) 1, D₁ (x, δ • v) w ∂(volume : Measure E) := by
    rw [show m = TauCeti.Probability.uniformBallMeasure (0 : E) 1 from rfl,
      TauCeti.Probability.uniformBallMeasure_of_ne_zero one_ne_zero, ProbabilityTheory.cond,
      integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, measureReal_def]
  have hdiv' : ∫ v in ball (0 : E) 1, D₁ (x, δ • v) w ∂(volume : Measure E) =
      δ⁻¹ * ∫ u : sphere (0 : E) 1, ⟪(u : E), w⟫ * hIm (u : E) ∂(volume : Measure E).toSphere := by
    rw [← inv_mul_cancel_left₀ hδ.ne' (∫ v in ball (0 : E) 1, D₁ (x, δ • v) w ∂volume), hdiv]
  have htoSphere_univ : (volume : Measure E).toSphere.real univ =
      (finrank ℝ E : ℝ) * (volume : Measure E).real (ball (0 : E) 1) :=
    Measure.toSphere_real_apply_univ (volume : Measure E)
  have hsphere_avg : ∫ u : sphere (0 : E) 1, ⟪(u : E), w⟫ * hIm (u : E)
        ∂TauCeti.Probability.uniformSphereMeasure E =
      ((volume : Measure E).toSphere.real univ)⁻¹ *
        ∫ u : sphere (0 : E) 1, ⟪(u : E), w⟫ * hIm (u : E) ∂(volume : Measure E).toSphere := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure,
      ENNReal.toReal_inv, smul_eq_mul, measureReal_def]
  have hcont_hIm : Continuous (fun u : sphere (0 : E) 1 ↦ hIm (u : E)) := by
    simp_rw [hIm, complexLift_def]
    refine Complex.imCLM.continuous.comp (hF.continuousOn.comp_continuous
      ((ιC.continuous.comp continuous_const).add
        (continuous_const.smul (ιC.continuous.comp
          (continuous_const.smul continuous_subtype_val)))) fun u ↦ ?_)
    rw [ ← complexLift_def]
    refine hmem x (mem_ball_self hε) (δ • (u : E)) ?_
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs,
      abs_of_pos hδ]
    exact hδbar
  have hint_oracle := integrable_uniformSphereMeasure_of_continuous
    (f := fun u : sphere (0 : E) 1 ↦ complexSphereOracle ιC δ F x u)
    (continuous_const.smul (hcont_hIm.smul continuous_subtype_val))
  have horacle_inner : ⟪∫ u : sphere (0 : E) 1, complexSphereOracle ιC δ F x u
        ∂TauCeti.Probability.uniformSphereMeasure E, w⟫ =
      ((finrank ℝ E : ℝ) / δ) *
        ∫ u : sphere (0 : E) 1, ⟪(u : E), w⟫ * hIm (u : E)
          ∂TauCeti.Probability.uniformSphereMeasure E := by
    rw [real_inner_comm, ← integral_inner hint_oracle]
    have hcongr : (∫ u : sphere (0 : E) 1, ⟪w, complexSphereOracle ιC δ F x u⟫
          ∂TauCeti.Probability.uniformSphereMeasure E) =
        ∫ u : sphere (0 : E) 1, ((finrank ℝ E : ℝ) / δ) * (⟪(u : E), w⟫ * hIm (u : E))
          ∂TauCeti.Probability.uniformSphereMeasure E :=
      integral_congr_ae (Eventually.of_forall fun u ↦ by
        dsimp only [complexSphereOracle, hIm]
        rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm w (u : E)]; ring)
    rw [hcongr, integral_const_mul]
  rw [happly, innerSL_apply_apply, horacle_inner, hsphere_avg, htoSphere_univ, hball_avg, hdiv']
  have hd_ne : (finrank ℝ E : ℝ) ≠ 0 := hd_pos.ne'
  have hδ_ne : δ ≠ 0 := hδ.ne'
  field_simp

/-- **Vanishing-radius consistency (`δ → 0⁺`):** if `F` is holomorphic on open `Ω` with
`ιC x ∈ Ω` and restricts to a real function `f` on `ball x ε` (`0 < ε`) having gradient `g` at `x`,
then `∫ u, complexSphereOracle ιC δ F x u ∂uniformSphereMeasure E → g` as `δ → 0⁺`. -/
theorem tendsto_integral_complexSphereOracle [Nontrivial E] (ιC : E →L[ℝ] EC) {Ω : Set EC}
    (hΩ : IsOpen Ω) {F : EC → ℂ} (hF : DifferentiableOn ℂ F Ω) {x g : E} {f : E → ℝ} {ε : ℝ}
    (hxΩ : ιC x ∈ Ω) (hε : 0 < ε) (hreal : ∀ x' ∈ ball x ε, F (ιC x') = (f x' : ℂ))
    (hf : HasFDerivAt f (innerSL ℝ g) x) :
    Tendsto (fun δ : ℝ ↦ ∫ u : sphere (0 : E) 1, complexSphereOracle ιC δ F x u
        ∂TauCeti.Probability.uniformSphereMeasure E) (𝓝[>] 0) (𝓝 g) := by
  have hF_at : DifferentiableAt ℂ F (ιC x) := hF.differentiableAt (hΩ.mem_nhds hxΩ)
  let L : EC →L[ℂ] ℂ := fderiv ℂ F (ιC x)
  have hFL : HasFDerivAt F L (complexLift ιC x 0) := by
    simpa [complexLift_zero_right] using hF_at.hasFDerivAt
  have hre_deriv : HasFDerivAt (fun x' : E ↦ (F (ιC x')).re)
      (Complex.reCLM.comp ((L.restrictScalars ℝ).comp ιC)) x := by
    simpa [complexLift_zero_right] using hasFDerivAt_re_complexLift_left hFL
  have hev_re : (fun x' : E ↦ (F (ιC x')).re) =ᶠ[𝓝 x] f := by
    filter_upwards [ball_mem_nhds x hε] with x' hx' using by simp [hreal x' hx']
  have hL_re : ∀ v : E, (L (ιC v)).re = ⟪g, v⟫ := fun v ↦ by
    simpa using congrArg (fun T : E →L[ℝ] ℝ ↦ T v)
      ((hre_deriv.congr_of_eventuallyEq hev_re.symm).unique hf)
  have hFx_im : (F (ιC x)).im = 0 := by
    simpa using congrArg Complex.im (hreal x (mem_ball_self hε))
  obtain ⟨rΩ, hrΩ_pos, hrΩ_sub⟩ := Metric.isOpen_iff.1 hΩ (ιC x) hxΩ
  rw [Metric.tendsto_nhds]
  intro ε_lim hε_lim
  set d := (finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.2 finrank_pos
  let η : ℝ := ε_lim / (2 * (d * ‖ιC‖ + 1))
  have hη_pos : 0 < η := div_pos hε_lim (by positivity)
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff_ball.1
    ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hF_at.hasFDerivAt).def hη_pos)
  filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min hrΩ_pos hρ_pos) (by positivity : 0 < ‖ιC‖ + 1))]
    with δ ⟨hδ_pos, hδ_lt⟩
  have hδ_bound : δ * ‖ιC‖ < min rΩ ρ := by
    linarith [(lt_div_iff₀ (by positivity : 0 < ‖ιC‖ + 1)).1 hδ_lt, hδ_pos]
  have hcont : Continuous (fun u : sphere (0 : E) 1 ↦
      (F (complexLift ιC x (δ • (u : E)))).im) := by
    simp_rw [complexLift_def]
    refine Complex.imCLM.continuous.comp (hF.continuousOn.comp_continuous
      (continuous_const.add (continuous_const.smul (ιC.continuous.comp
        (continuous_const.smul continuous_subtype_val)))) fun u ↦ hrΩ_sub ?_)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_I,
      one_mul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
    exact (mul_le_mul_of_nonneg_left
      ((ιC.le_opNorm (u : E)).trans (by simp [norm_eq_of_mem_sphere u])) hδ_pos.le).trans_lt
      (hδ_bound.trans_le (min_le_left _ _))
  have hpt : ∀ u : sphere (0 : E) 1,
      |(F (complexLift ιC x (δ • (u : E)))).im - δ * ⟪g, (u : E)⟫| ≤ η * δ * ‖ιC‖ := fun u ↦ by
    let w : EC := Complex.I • ιC (δ • (u : E))
    have hw_norm : ‖w‖ ≤ δ * ‖ιC‖ := by
      rw [norm_smul, Complex.norm_I, one_mul, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos hδ_pos]
      exact mul_le_mul_of_nonneg_left
        ((ιC.le_opNorm (u : E)).trans (by simp [norm_eq_of_mem_sphere u])) hδ_pos.le
    have hw_ball : w ∈ ball (0 : EC) ρ :=
      mem_ball_zero_iff.2 (hw_norm.trans_lt (hδ_bound.trans_le (min_le_right _ _)))
    have hLw_im : (L w).im = δ * ⟪g, (u : E)⟫ := by
      have hlin : L w = Complex.I * ((δ : ℂ) * L (ιC (u : E))) := by
        dsimp only [w]
        rw [L.map_smul Complex.I, ιC.map_smul, ← Complex.coe_smul, L.map_smul, smul_eq_mul,
          smul_eq_mul]
      rw [hlin, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
        Complex.re_ofReal_mul, hL_re]
    have him_eq : (F (ιC x + w) - F (ιC x) - L w).im =
        (F (complexLift ιC x (δ • (u : E)))).im - δ * ⟪g, (u : E)⟫ := by
      rw [Complex.sub_im, Complex.sub_im, hFx_im, sub_zero, hLw_im, complexLift_def]
    calc |(F (complexLift ιC x (δ • (u : E)))).im - δ * ⟪g, (u : E)⟫|
        = |(F (ιC x + w) - F (ιC x) - L w).im| := congrArg abs him_eq.symm
      _ ≤ ‖F (ιC x + w) - F (ιC x) - L w‖ := Complex.abs_im_le_norm _
      _ ≤ η * ‖w‖ := hρ w hw_ball
      _ ≤ η * (δ * ‖ιC‖) := mul_le_mul_of_nonneg_left hw_norm hη_pos.le
      _ = η * δ * ‖ιC‖ := by ring
  have hbias := norm_integral_complexSphereOracle_sub_le hδ_pos hcont hpt
  rw [dist_eq_norm]
  calc ‖(∫ u : sphere (0 : E) 1, complexSphereOracle ιC δ F x u
          ∂TauCeti.Probability.uniformSphereMeasure E) - g‖
      ≤ d / δ * (η * δ * ‖ιC‖) := hbias
    _ = d * ‖ιC‖ * η := by have hδ_ne : δ ≠ 0 := hδ_pos.ne'; field_simp
    _ ≤ (d * ‖ιC‖ + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
    _ = ε_lim / 2 := by
        dsimp only [η]
        field_simp
    _ < ε_lim := half_lt_self hε_lim

end SmoothingAndBounds

/-! ### Section 4: Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Closed-form evaluation of `complexBallSmooth` on `z ↦ ∑ i, (z i) ^ 2`. -/
theorem complexBallSmooth_sum_sq_eq (n : ℕ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    complexBallSmooth (euclideanToComplexPi (Fin n)) δ
      (fun z : Fin n → ℂ ↦ ∑ i : Fin n, (z i) ^ 2) x =
      ‖x‖ ^ 2 - (n : ℝ) * δ ^ 2 / ((n : ℝ) + 2) := by
  let m := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) 1
  have : IsProbabilityMeasure m :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hre : ∀ v : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin n, (complexLift (euclideanToComplexPi (Fin n)) x (δ • v) i) ^ 2).re =
        ‖x‖ ^ 2 - δ ^ 2 * ‖v‖ ^ 2 := fun v ↦ by
    rw [Complex.re_sum]
    have hcoord : ∀ i : Fin n, ((complexLift (euclideanToComplexPi (Fin n)) x (δ • v) i) ^ 2).re =
        (x.ofLp i) ^ 2 - δ ^ 2 * (v.ofLp i) ^ 2 := fun i ↦ by
      simp only [sq, Complex.mul_re, re_complexLift_euclideanToComplexPi,
        im_complexLift_euclideanToComplexPi, PiLp.smul_apply, smul_eq_mul]; ring
    simp_rw [hcoord, Finset.sum_sub_distrib, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs]
  have hsq_int : Integrable (fun v : EuclideanSpace ℝ (Fin n) ↦ δ ^ 2 * ‖v‖ ^ 2) m :=
    integrable_uniformBallMeasure_of_continuousOn
      (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have hmoment : ∫ v : EuclideanSpace ℝ (Fin n), ‖v‖ ^ 2 ∂m = (n : ℝ) / ((n : ℝ) + 2) := by
    simpa [finrank_euclideanSpace, sub_zero, one_pow, mul_one] using
      TauCeti.Probability.integral_norm_sub_sq_uniformBallMeasure
        (0 : EuclideanSpace ℝ (Fin n)) (zero_le_one : (0 : ℝ) ≤ 1)
  rw [complexBallSmooth_def]; simp_rw [hre]
  rw [integral_sub (integrable_const (‖x‖ ^ 2)) hsq_int, integral_const_mul, hmoment,
    integral_const, probReal_univ, one_smul]; ring

/-- **Quadratic exactness witness (`B = 0`):** on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), the
spherical imaginary oracle for `z ↦ ∑ i, (z i) ^ 2` has **identically zero** bias for every `δ > 0`,
recovering the exact gradient `(2 : ℝ) • x`. -/
theorem integral_complexSphereOracle_sum_sq_eq (n : ℕ) [NeZero n] {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        complexSphereOracle (euclideanToComplexPi (Fin n)) δ
          (fun z : Fin n → ℂ ↦ ∑ i : Fin n, (z i) ^ 2) x u
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (2 : ℝ) • x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos
      (by rw [finrank_euclideanSpace, Fintype.card_fin]; exact NeZero.pos n)
  let Q : (Fin n → ℂ) → ℂ := fun z ↦ ∑ i : Fin n, (z i) ^ 2
  have him : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (Q (complexLift (euclideanToComplexPi (Fin n)) x
        (δ • (u : EuclideanSpace ℝ (Fin n))))).im =
      δ * ⟪(2 : ℝ) • x, (u : EuclideanSpace ℝ (Fin n))⟫ := fun u ↦ by
    dsimp only [Q]; rw [Complex.im_sum, real_inner_smul_left]
    have hcoord : ∀ i : Fin n, ((complexLift (euclideanToComplexPi (Fin n)) x
        (δ • (u : EuclideanSpace ℝ (Fin n))) i) ^ 2).im =
        2 * δ * ((u : EuclideanSpace ℝ (Fin n)).ofLp i * x.ofLp i) := fun i ↦ by
      simp only [sq, Complex.mul_im, re_complexLift_euclideanToComplexPi,
        im_complexLift_euclideanToComplexPi, PiLp.smul_apply, smul_eq_mul]; ring
    simp_rw [hcoord, ← Finset.mul_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; ring
  have hcont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (Q (complexLift (euclideanToComplexPi (Fin n)) x
        (δ • (u : EuclideanSpace ℝ (Fin n))))).im) := by
    simp_rw [him]; exact continuous_const.mul (continuous_const.inner continuous_subtype_val)
  have hzero := norm_integral_complexSphereOracle_sub_le
    (ιC := euclideanToComplexPi (Fin n)) (F := Q) (x := x) (g := (2 : ℝ) • x) (B := 0) hδ hcont
    fun u ↦ by rw [him u, sub_self, abs_zero]
  rw [mul_zero] at hzero
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hzero)

/-- **Cubic `O(δ ^ 2)` bias witness (`z ↦ z ^ 3`):** for every `x : ℝ` and `δ ≠ 0`,
`(((x : ℂ) + (δ : ℂ) * I) ^ 3).im / δ = 3 * x ^ 2 - δ ^ 2 ≠ 3 * x ^ 2`. -/
theorem im_complexStep_cube_div (x : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    (((x : ℂ) + (δ : ℂ) * Complex.I) ^ 3).im / δ = 3 * x ^ 2 - δ ^ 2 ∧
      (((x : ℂ) + (δ : ℂ) * Complex.I) ^ 3).im / δ ≠ 3 * x ^ 2 := by
  have him : (((x : ℂ) + (δ : ℂ) * Complex.I) ^ 3).im = δ * (3 * x ^ 2 - δ ^ 2) := by
    simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hdiv : (((x : ℂ) + (δ : ℂ) * Complex.I) ^ 3).im / δ = 3 * x ^ 2 - δ ^ 2 := by
    rw [him, mul_div_cancel_left₀ _ hδ]
  refine ⟨hdiv, fun heq ↦ ?_⟩
  rw [hdiv] at heq; have hpos : 0 < δ ^ 2 := by positivity
  linarith

private lemma re_ofReal_add_mul_I_pow_four (x c : ℝ) :
    (((x : ℂ) + (c : ℂ) * Complex.I) ^ 4).re = x ^ 4 - 6 * c ^ 2 * x ^ 2 + c ^ 4 := by
  simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

/-- **Quartic convexity-loss slice witness (`z ↦ z ^ 4`):** for every `δ ≠ 0` and `v ≠ 0`, the
complex-step real-part slice `x ↦ (((x : ℂ) + (δ * v) * I) ^ 4).re` is **not** convex on `ℝ`. -/
theorem not_convexOn_re_complexStep_pow_four {δ v : ℝ} (hδ : δ ≠ 0) (hv : v ≠ 0) :
    ¬ ConvexOn ℝ univ (fun x : ℝ ↦ (((x : ℂ) + ((δ * v : ℝ) : ℂ) * Complex.I) ^ 4).re) := by
  intro hconv
  set c : ℝ := δ * v
  have _hc_ne : c ≠ 0 := mul_ne_zero hδ hv
  have hc4_pos : 0 < c ^ 4 := by positivity
  have hmid := hconv.2 (mem_univ (-c)) (mem_univ c) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
  simp only [smul_eq_mul, show (1 : ℝ) / 2 * -c + 1 / 2 * c = 0 by ring,
    re_ofReal_add_mul_I_pow_four] at hmid
  linarith

/-- **Quartic convexity-loss ball-smoothing witness (`z ↦ z ^ 4`):** in contrast to real unit-ball
smoothing (`PaperLib.Optimization.convexOn_ballSmooth`), `complexBallSmooth` does **not** preserve
convexity of `x ↦ x ^ 4` on `ℝ` for any `δ ≠ 0`. -/
theorem not_convexOn_complexBallSmooth_pow_four {δ : ℝ} (hδ : δ ≠ 0) :
    ¬ ConvexOn ℝ univ (complexBallSmooth Complex.ofRealCLM δ (fun z : ℂ ↦ z ^ 4)) := by
  intro hconv
  let m := TauCeti.Probability.uniformBallMeasure (0 : ℝ) 1
  have := TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure (c := (0 : ℝ)) zero_le_one
  have hδ4_pos : 0 < δ ^ 4 := by positivity
  have hre : ∀ x v : ℝ, ((complexLift Complex.ofRealCLM x (δ • v)) ^ 4).re =
      x ^ 4 - 6 * δ ^ 2 * x ^ 2 * v ^ 2 + δ ^ 4 * v ^ 4 := fun x v ↦ by
    have hlift : complexLift Complex.ofRealCLM x (δ • v) =
        (x : ℂ) + ((δ * v : ℝ) : ℂ) * Complex.I := by simp [complexLift_def, smul_eq_mul, mul_comm]
    rw [hlift, re_ofReal_add_mul_I_pow_four]; ring
  have hv2 : Integrable (fun v : ℝ ↦ v ^ 2) m :=
    integrable_uniformBallMeasure_of_continuousOn (continuous_id.pow 2).continuousOn
  have hv4 : Integrable (fun v : ℝ ↦ δ ^ 4 * v ^ 4) m :=
    integrable_uniformBallMeasure_of_continuousOn
      (continuous_const.mul (continuous_id.pow 4)).continuousOn
  have hmom2 : ∫ v : ℝ, v ^ 2 ∂m = 1 / 3 := by
    have h := TauCeti.Probability.integral_norm_sub_sq_uniformBallMeasure
      (0 : ℝ) (zero_le_one : (0 : ℝ) ≤ 1)
    norm_num [Module.finrank_self, Real.norm_eq_abs, sq_abs] at h; exact h
  have heval : ∀ x : ℝ, complexBallSmooth Complex.ofRealCLM δ (fun z : ℂ ↦ z ^ 4) x =
      x ^ 4 - 2 * δ ^ 2 * x ^ 2 + ∫ v : ℝ, δ ^ 4 * v ^ 4 ∂m := fun x ↦ by
    rw [complexBallSmooth_def]; simp_rw [hre x]
    have h1 : Integrable (fun v : ℝ ↦ x ^ 4 - 6 * δ ^ 2 * x ^ 2 * v ^ 2) m :=
      (integrable_const (x ^ 4)).sub (hv2.const_mul (6 * δ ^ 2 * x ^ 2))
    rw [integral_add h1 hv4, integral_sub (integrable_const (x ^ 4))
      (hv2.const_mul (6 * δ ^ 2 * x ^ 2)), integral_const_mul, hmom2,
      integral_const, probReal_univ, one_smul]; ring
  have hmid := hconv.2 (mem_univ (-δ)) (mem_univ δ) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
  simp only [smul_eq_mul, show (1 : ℝ) / 2 * -δ + 1 / 2 * δ = 0 by ring, heval] at hmid
  linarith

end Witnesses

end Optimization

end
