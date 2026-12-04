module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Diffusive Spatial Change of Variables

This module defines the scalar diffusive spatial coordinate
$$X(x) = \int_0^x d(z)^{-1/2}\,\mathrm{d}z$$
associated with a continuous strictly positive diffusivity profile $d : \mathbb{R} \to [c_0, m]$,
establishes its regularity, strict monotonicity, linear growth bounds, global bijectivity, and
smooth inverse $X^{-1}$, and constructs the induced componentwise pullback operator
$\mathcal{T}(f)_i(x) = f_i(X_i(x))$ together with its algebraic inverse on vector-valued maps
$\mathbb{R} \to \mathbb{R}^n$.

All theorems are proved under standard Lean axioms.

## Main declarations

- `ConservationLaw.diffusiveCoord`: the scalar diffusive coordinate
  $X(x) = \int_0^x d(z)^{-1/2}\,\mathrm{d}z$.
- `ConservationLaw.hasDerivAt_diffusiveCoord`, `ConservationLaw.deriv_diffusiveCoord`,
  `ConservationLaw.continuous_diffusiveCoord`: fundamental-theorem differentiability and
  continuity of $X$.
- `ConservationLaw.strictMono_diffusiveCoord`, `ConservationLaw.diffusiveCoord_bounds_of_le`,
  `ConservationLaw.tendsto_diffusiveCoord_atTop`, `ConservationLaw.tendsto_diffusiveCoord_atBot`,
  `ConservationLaw.bijective_diffusiveCoord`: strict monotonicity, linear growth bounds,
  asymptotic limits at $\pm\infty$, and global bijectivity of $X$.
- `ConservationLaw.diffusiveCoordInv`, `ConservationLaw.strictMono_diffusiveCoordInv`,
  `ConservationLaw.continuous_diffusiveCoordInv`, `ConservationLaw.hasDerivAt_diffusiveCoordInv`,
  `ConservationLaw.deriv_diffusiveCoordInv_at`: the smooth strictly increasing inverse $X^{-1}$
  and its derivative $(X^{-1})'(X(x)) = d(x)^{1/2}$.
- `ConservationLaw.diffusiveTransform`, `ConservationLaw.diffusiveTransformInv`,
  `ConservationLaw.diffusiveTransformInv_comp_diffusiveTransform`,
  `ConservationLaw.diffusiveTransform_comp_diffusiveTransformInv`: the linear componentwise
  pullback operator $\mathcal{T}$ on $\mathbb{R} \to \mathbb{R}^n$ and its two-sided inverse.
- `ConservationLaw.diffusiveCoord_const`, `ConservationLaw.diffusiveCoordInv_const`,
  `ConservationLaw.exists_nonconstant_diffusiveCoord_bijective`: explicit constant-diffusivity
  formulas and a non-constant smooth witness with diffusivity in $[1, 2]$.
-/

public section

namespace ConservationLaw

open Filter MeasureTheory Set Topology

/-! ### Section 1: Scalar Diffusive Coordinate -/

/-- The scalar diffusive spatial coordinate $X(x) = \int_0^x d(z)^{-1/2}\,\mathrm{d}z$ associated
with a diffusivity function $d : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def diffusiveCoord (d : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..x, (Real.sqrt (d z))⁻¹

/-- Function-level definitional identity for `diffusiveCoord`. -/
theorem diffusiveCoord_def (d : ℝ → ℝ) :
    diffusiveCoord d = fun x ↦ ∫ z in (0 : ℝ)..x, (Real.sqrt (d z))⁻¹ := by
  rfl

/-- Pointwise evaluation formula for `diffusiveCoord`. -/
theorem diffusiveCoord_apply (d : ℝ → ℝ) (x : ℝ) :
    diffusiveCoord d x = ∫ z in (0 : ℝ)..x, (Real.sqrt (d z))⁻¹ := by
  rfl

/-- The diffusive coordinate vanishes at the origin: $X(0) = 0$. -/
@[simp]
theorem diffusiveCoord_zero (d : ℝ → ℝ) : diffusiveCoord d 0 = 0 := by
  rw [diffusiveCoord_apply, intervalIntegral.integral_same]

private theorem sqrt_pos_of_lb {d : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hd_lb : ∀ z, c₀ ≤ d z) (z : ℝ) : 0 < Real.sqrt (d z) :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le hc₀ (hd_lb z))

private theorem continuous_inv_sqrt_diffusivity {d : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) :
    Continuous (fun z ↦ (Real.sqrt (d z))⁻¹) :=
  (Real.continuous_sqrt.comp hd_cont).inv₀ fun z ↦ (sqrt_pos_of_lb hc₀ hd_lb z).ne'

/-- By the fundamental theorem of calculus, the diffusive coordinate $X$ has derivative
$X'(x) = d(x)^{-1/2}$ at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_diffusiveCoord {d : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) (x : ℝ) :
    HasDerivAt (diffusiveCoord d) (Real.sqrt (d x))⁻¹ x := by
  have hcont := continuous_inv_sqrt_diffusivity hc₀ hd_cont hd_lb
  rw [diffusiveCoord_def]
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x))
    hcont.continuousAt

/-- Derivative formula $X'(x) = d(x)^{-1/2}$ for the diffusive coordinate. -/
theorem deriv_diffusiveCoord {d : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) (x : ℝ) :
    deriv (diffusiveCoord d) x = (Real.sqrt (d x))⁻¹ :=
  (hasDerivAt_diffusiveCoord hc₀ hd_cont hd_lb x).deriv

/-- The diffusive coordinate $X$ is everywhere continuous on $\mathbb{R}$. -/
theorem continuous_diffusiveCoord {d : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) :
    Continuous (diffusiveCoord d) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_diffusiveCoord hc₀ hd_cont hd_lb x).continuousAt

/-- Because $X'(x) = d(x)^{-1/2} > 0$ everywhere, the diffusive coordinate $X$ is strictly
increasing on $\mathbb{R}$. -/
theorem strictMono_diffusiveCoord {d : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) :
    StrictMono (diffusiveCoord d) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [deriv_diffusiveCoord hc₀ hd_cont hd_lb x]
  exact inv_pos.mpr (sqrt_pos_of_lb hc₀ hd_lb x)

private theorem inv_sqrt_bounds {d : ℝ → ℝ} {c₀ m : ℝ} (hc₀ : 0 < c₀)
    (hd_lb : ∀ z, c₀ ≤ d z) (hd_ub : ∀ z, d z ≤ m) (z : ℝ) :
    (Real.sqrt m)⁻¹ ≤ (Real.sqrt (d z))⁻¹ ∧ (Real.sqrt (d z))⁻¹ ≤ (Real.sqrt c₀)⁻¹ := by
  have hdz_pos : 0 < Real.sqrt (d z) := sqrt_pos_of_lb hc₀ hd_lb z
  have hc₀_pos : 0 < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
  constructor
  · exact inv_anti₀ hdz_pos (Real.sqrt_le_sqrt (hd_ub z))
  · exact inv_anti₀ hc₀_pos (Real.sqrt_le_sqrt (hd_lb z))

/-- Linear growth bounds for the diffusive coordinate on $[0, \infty)$:
$x / \sqrt{m} \le X(x) \le x / \sqrt{c_0}$. -/
theorem diffusiveCoord_bounds_of_nonneg {d : ℝ → ℝ} {c₀ m : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) (hd_ub : ∀ z, d z ≤ m)
    {x : ℝ} (hx : 0 ≤ x) :
    x / Real.sqrt m ≤ diffusiveCoord d x ∧ diffusiveCoord d x ≤ x / Real.sqrt c₀ := by
  have hcont := continuous_inv_sqrt_diffusivity hc₀ hd_cont hd_lb
  have hint := hcont.intervalIntegrable (μ := volume) 0 x
  rw [diffusiveCoord_apply]
  constructor
  · have hle := intervalIntegral.integral_mono_on (μ := volume) hx
      (intervalIntegrable_const (μ := volume)) hint
      (fun z _ ↦ (inv_sqrt_bounds hc₀ hd_lb hd_ub z).1)
    simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using hle
  · have hle := intervalIntegral.integral_mono_on (μ := volume) hx hint
      (intervalIntegrable_const (μ := volume))
      (fun z _ ↦ (inv_sqrt_bounds hc₀ hd_lb hd_ub z).2)
    simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using hle

/-- Linear growth bounds for the diffusive coordinate on $(-\infty, 0]$:
$x / \sqrt{c_0} \le X(x) \le x / \sqrt{m}$. -/
theorem diffusiveCoord_bounds_of_nonpos {d : ℝ → ℝ} {c₀ m : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) (hd_ub : ∀ z, d z ≤ m)
    {x : ℝ} (hx : x ≤ 0) :
    x / Real.sqrt c₀ ≤ diffusiveCoord d x ∧ diffusiveCoord d x ≤ x / Real.sqrt m := by
  have hcont := continuous_inv_sqrt_diffusivity hc₀ hd_cont hd_lb
  have hint := hcont.intervalIntegrable (μ := volume) x 0
  rw [diffusiveCoord_apply, intervalIntegral.integral_symm x 0]
  constructor
  · have hle := intervalIntegral.integral_mono_on (μ := volume) hx hint
      (intervalIntegrable_const (μ := volume))
      (fun z _ ↦ (inv_sqrt_bounds hc₀ hd_lb hd_ub z).2)
    have hle' : ∫ z in x..(0 : ℝ), (Real.sqrt (d z))⁻¹ ≤ -(x / Real.sqrt c₀) := by
      simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv, neg_mul] using hle
    linarith
  · have hle := intervalIntegral.integral_mono_on (μ := volume) hx
      (intervalIntegrable_const (μ := volume)) hint
      (fun z _ ↦ (inv_sqrt_bounds hc₀ hd_lb hd_ub z).1)
    have hle' : -(x / Real.sqrt m) ≤ ∫ z in x..(0 : ℝ), (Real.sqrt (d z))⁻¹ := by
      simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv, neg_mul] using hle
    linarith

/-- Two-sided linear growth bounds for $X(x)$ across both half-lines $x \ge 0$ and $x \le 0$. -/
theorem diffusiveCoord_bounds_of_le {d : ℝ → ℝ} {c₀ m : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) (hd_ub : ∀ z, d z ≤ m) (x : ℝ) :
    (0 ≤ x → x / Real.sqrt m ≤ diffusiveCoord d x ∧ diffusiveCoord d x ≤ x / Real.sqrt c₀) ∧
    (x ≤ 0 → x / Real.sqrt c₀ ≤ diffusiveCoord d x ∧ diffusiveCoord d x ≤ x / Real.sqrt m) :=
  ⟨fun hx ↦ diffusiveCoord_bounds_of_nonneg hc₀ hd_cont hd_lb hd_ub hx,
   fun hx ↦ diffusiveCoord_bounds_of_nonpos hc₀ hd_cont hd_lb hd_ub hx⟩

/-- As $x \to +\infty$, the diffusive coordinate $X(x) \to +\infty$. -/
theorem tendsto_diffusiveCoord_atTop {d : ℝ → ℝ} {c₀ m : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) (hd_ub : ∀ z, d z ≤ m) :
    Tendsto (diffusiveCoord d) atTop atTop := by
  have hm_pos : 0 < Real.sqrt m :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le hc₀ ((hd_lb 0).trans (hd_ub 0)))
  have hlim : Tendsto (fun x : ℝ ↦ x / Real.sqrt m) atTop atTop :=
    tendsto_id.atTop_div_const hm_pos
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact (diffusiveCoord_bounds_of_nonneg hc₀ hd_cont hd_lb hd_ub hx).1

/-- As $x \to -\infty$, the diffusive coordinate $X(x) \to -\infty$. -/
theorem tendsto_diffusiveCoord_atBot {d : ℝ → ℝ} {c₀ m : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) (hd_ub : ∀ z, d z ≤ m) :
    Tendsto (diffusiveCoord d) atBot atBot := by
  have hm_pos : 0 < Real.sqrt m :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le hc₀ ((hd_lb 0).trans (hd_ub 0)))
  have hlim : Tendsto (fun x : ℝ ↦ x / Real.sqrt m) atBot atBot :=
    tendsto_id.atBot_div_const hm_pos
  refine tendsto_atBot_mono' atBot ?_ hlim
  filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
  exact (diffusiveCoord_bounds_of_nonpos hc₀ hd_cont hd_lb hd_ub hx).2

/-- For a continuous diffusivity $d : \mathbb{R} \to [c_0, m]$ with $c_0 > 0$, the diffusive
coordinate $X : \mathbb{R} \to \mathbb{R}$ is bijective. -/
theorem bijective_diffusiveCoord {d : ℝ → ℝ} {c₀ m : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) (hd_ub : ∀ z, d z ≤ m) :
    Function.Bijective (diffusiveCoord d) := by
  refine ⟨(strictMono_diffusiveCoord hc₀ hd_cont hd_lb).injective, ?_⟩
  exact (continuous_diffusiveCoord hc₀ hd_cont hd_lb).surjective
    (tendsto_diffusiveCoord_atTop hc₀ hd_cont hd_lb hd_ub)
    (tendsto_diffusiveCoord_atBot hc₀ hd_cont hd_lb hd_ub)

/-- The inverse diffusive spatial coordinate $X^{-1} : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def diffusiveCoordInv (d : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFun (diffusiveCoord d)

/-- Definitional identity for `diffusiveCoordInv`. -/
theorem diffusiveCoordInv_def (d : ℝ → ℝ) :
    diffusiveCoordInv d = Function.invFun (diffusiveCoord d) := by
  rfl

/-- Pointwise evaluation formula for `diffusiveCoordInv`. -/
theorem diffusiveCoordInv_apply (d : ℝ → ℝ) (y : ℝ) :
    diffusiveCoordInv d y = Function.invFun (diffusiveCoord d) y := by
  rfl

/-- Left-inverse identity $X^{-1}(X(x)) = x$. -/
theorem diffusiveCoordInv_comp_diffusiveCoord {d : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) (x : ℝ) :
    diffusiveCoordInv d (diffusiveCoord d x) = x := by
  rw [diffusiveCoordInv_def]
  exact Function.leftInverse_invFun (strictMono_diffusiveCoord hc₀ hd_cont hd_lb).injective x

/-- Right-inverse identity $X(X^{-1}(y)) = y$. -/
theorem diffusiveCoord_comp_diffusiveCoordInv {d : ℝ → ℝ} {c₀ m : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) (hd_ub : ∀ z, d z ≤ m) (y : ℝ) :
    diffusiveCoord d (diffusiveCoordInv d y) = y := by
  rw [diffusiveCoordInv_def]
  exact Function.rightInverse_invFun
    (bijective_diffusiveCoord hc₀ hd_cont hd_lb hd_ub).surjective y

/-- The inverse diffusive coordinate vanishes at the origin: $X^{-1}(0) = 0$. -/
theorem diffusiveCoordInv_zero {d : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) :
    diffusiveCoordInv d 0 = 0 := by
  conv_lhs => rw [← diffusiveCoord_zero d]
  exact diffusiveCoordInv_comp_diffusiveCoord hc₀ hd_cont hd_lb 0

/-- The inverse diffusive coordinate $X^{-1}$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_diffusiveCoordInv {d : ℝ → ℝ} {c₀ m : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) (hd_ub : ∀ z, d z ≤ m) :
    StrictMono (diffusiveCoordInv d) := by
  intro y₁ y₂ hy
  by_contra hle
  push Not at hle
  have hmono := (strictMono_diffusiveCoord hc₀ hd_cont hd_lb).monotone hle
  rw [diffusiveCoord_comp_diffusiveCoordInv hc₀ hd_cont hd_lb hd_ub y₂,
      diffusiveCoord_comp_diffusiveCoordInv hc₀ hd_cont hd_lb hd_ub y₁] at hmono
  linarith

/-- The inverse diffusive coordinate $X^{-1}$ is everywhere continuous on $\mathbb{R}$. -/
theorem continuous_diffusiveCoordInv {d : ℝ → ℝ} {c₀ m : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) (hd_ub : ∀ z, d z ≤ m) :
    Continuous (diffusiveCoordInv d) := by
  let e : ℝ ≃o ℝ :=
    StrictMono.orderIsoOfSurjective (diffusiveCoord d)
      (strictMono_diffusiveCoord hc₀ hd_cont hd_lb)
      (bijective_diffusiveCoord hc₀ hd_cont hd_lb hd_ub).surjective
  have hEq : diffusiveCoordInv d = e.symm := by
    ext y
    apply (strictMono_diffusiveCoord hc₀ hd_cont hd_lb).injective
    rw [diffusiveCoord_comp_diffusiveCoordInv hc₀ hd_cont hd_lb hd_ub y]
    exact (e.apply_symm_apply y).symm
  rw [hEq]
  exact e.toHomeomorph.continuous_invFun

/-- By the inverse function theorem, $X^{-1}$ is differentiable at $X(x)$ with derivative
$(X^{-1})'(X(x)) = d(x)^{1/2}$. -/
theorem hasDerivAt_diffusiveCoordInv {d : ℝ → ℝ} {c₀ m : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) (hd_ub : ∀ z, d z ≤ m) (x : ℝ) :
    HasDerivAt (diffusiveCoordInv d) (Real.sqrt (d x)) (diffusiveCoord d x) := by
  have hderiv : HasDerivAt (diffusiveCoord d) (Real.sqrt (d x))⁻¹
      (diffusiveCoordInv d (diffusiveCoord d x)) := by
    rw [diffusiveCoordInv_comp_diffusiveCoord hc₀ hd_cont hd_lb x]
    exact hasDerivAt_diffusiveCoord hc₀ hd_cont hd_lb x
  have hne : (Real.sqrt (d x))⁻¹ ≠ 0 :=
    inv_ne_zero (sqrt_pos_of_lb hc₀ hd_lb x).ne'
  have hcont := (continuous_diffusiveCoordInv hc₀ hd_cont hd_lb hd_ub).continuousAt
    (x := diffusiveCoord d x)
  have hinv : ∀ᶠ y in 𝓝 (diffusiveCoord d x),
      diffusiveCoord d (diffusiveCoordInv d y) = y :=
    Filter.Eventually.of_forall (diffusiveCoord_comp_diffusiveCoordInv hc₀ hd_cont hd_lb hd_ub)
  simpa [inv_inv] using hderiv.of_local_left_inverse hcont hne hinv

/-- Derivative formula $(X^{-1})'(X(x)) = d(x)^{1/2}$ at the image point $X(x)$. -/
theorem deriv_diffusiveCoordInv_at {d : ℝ → ℝ} {c₀ m : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) (hd_ub : ∀ z, d z ≤ m) (x : ℝ) :
    deriv (diffusiveCoordInv d) (diffusiveCoord d x) = Real.sqrt (d x) :=
  (hasDerivAt_diffusiveCoordInv hc₀ hd_cont hd_lb hd_ub x).deriv

/-- Derivative formula $(X^{-1})'(y) = d(X^{-1}(y))^{1/2}$ at an arbitrary point $y \in \mathbb{R}$.
-/
theorem deriv_diffusiveCoordInv {d : ℝ → ℝ} {c₀ m : ℝ} (hc₀ : 0 < c₀)
    (hd_cont : Continuous d) (hd_lb : ∀ z, c₀ ≤ d z) (hd_ub : ∀ z, d z ≤ m) (y : ℝ) :
    deriv (diffusiveCoordInv d) y = Real.sqrt (d (diffusiveCoordInv d y)) := by
  have h := deriv_diffusiveCoordInv_at hc₀ hd_cont hd_lb hd_ub (diffusiveCoordInv d y)
  rwa [diffusiveCoord_comp_diffusiveCoordInv hc₀ hd_cont hd_lb hd_ub y] at h

/-! ### Section 2: Componentwise Diffusive Pullback Operator -/

/-- The componentwise diffusive pullback operator $\mathcal{T}$ acting on vector-valued functions
$f : \mathbb{R} \to \mathbb{R}^n$ by $(\mathcal{T} f)_i(x) = f_i(X_i(x))$. -/
noncomputable def diffusiveTransform {n : ℕ} (d : Fin n → ℝ → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (x : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ f (diffusiveCoord (d i) x) i)

/-- Function-level definitional identity for `diffusiveTransform`. -/
theorem diffusiveTransform_def {n : ℕ} (d : Fin n → ℝ → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) :
    diffusiveTransform d f = fun x ↦ WithLp.toLp 2 (fun i ↦ f (diffusiveCoord (d i) x) i) := by
  rfl

/-- Componentwise evaluation of the diffusive pullback operator $\mathcal{T}$. -/
@[simp]
theorem diffusiveTransform_apply {n : ℕ} (d : Fin n → ℝ → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (x : ℝ) (i : Fin n) :
    diffusiveTransform d f x i = f (diffusiveCoord (d i) x) i := by
  rfl

/-- The diffusive pullback operator maps the zero function to zero. -/
@[simp]
theorem diffusiveTransform_zero {n : ℕ} (d : Fin n → ℝ → ℝ) :
    diffusiveTransform d 0 = 0 := by
  ext x i
  simp

/-- The diffusive pullback operator is additive. -/
@[simp]
theorem diffusiveTransform_add {n : ℕ} (d : Fin n → ℝ → ℝ)
    (f g : ℝ → EuclideanSpace ℝ (Fin n)) :
    diffusiveTransform d (f + g) = diffusiveTransform d f + diffusiveTransform d g := by
  ext x i
  simp

/-- The diffusive pullback operator is homogeneous with respect to scalar multiplication. -/
@[simp]
theorem diffusiveTransform_smul {n : ℕ} (d : Fin n → ℝ → ℝ) (a : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) :
    diffusiveTransform d (a • f) = a • diffusiveTransform d f := by
  ext x i
  simp

/-- The inverse componentwise diffusive pullback operator $\mathcal{T}^{-1}$ acting on
$g : \mathbb{R} \to \mathbb{R}^n$ by $(\mathcal{T}^{-1} g)_i(y) = g_i(X_i^{-1}(y))$. -/
noncomputable def diffusiveTransformInv {n : ℕ} (d : Fin n → ℝ → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin n)) (y : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ g (diffusiveCoordInv (d i) y) i)

/-- Function-level definitional identity for `diffusiveTransformInv`. -/
theorem diffusiveTransformInv_def {n : ℕ} (d : Fin n → ℝ → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin n)) :
    diffusiveTransformInv d g =
      fun y ↦ WithLp.toLp 2 (fun i ↦ g (diffusiveCoordInv (d i) y) i) := by
  rfl

/-- Componentwise evaluation of the inverse diffusive pullback operator $\mathcal{T}^{-1}$. -/
@[simp]
theorem diffusiveTransformInv_apply {n : ℕ} (d : Fin n → ℝ → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin n)) (y : ℝ) (i : Fin n) :
    diffusiveTransformInv d g y i = g (diffusiveCoordInv (d i) y) i := by
  rfl

/-- The inverse diffusive pullback operator maps the zero function to zero. -/
@[simp]
theorem diffusiveTransformInv_zero {n : ℕ} (d : Fin n → ℝ → ℝ) :
    diffusiveTransformInv d 0 = 0 := by
  ext y i
  simp

/-- The inverse diffusive pullback operator is additive. -/
@[simp]
theorem diffusiveTransformInv_add {n : ℕ} (d : Fin n → ℝ → ℝ)
    (g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin n)) :
    diffusiveTransformInv d (g₁ + g₂) =
      diffusiveTransformInv d g₁ + diffusiveTransformInv d g₂ := by
  ext y i
  simp

/-- The inverse diffusive pullback operator is homogeneous with respect to scalar multiplication. -/
@[simp]
theorem diffusiveTransformInv_smul {n : ℕ} (d : Fin n → ℝ → ℝ) (a : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin n)) :
    diffusiveTransformInv d (a • g) = a • diffusiveTransformInv d g := by
  ext y i
  simp

/-- Left-inverse identity $\mathcal{T}^{-1}(\mathcal{T} f) = f$ for uniformly bounded positive
continuous diffusivities. -/
theorem diffusiveTransformInv_comp_diffusiveTransform {n : ℕ} {d : Fin n → ℝ → ℝ} {c₀ m : ℝ}
    (hc₀ : 0 < c₀) (hd_cont : ∀ i, Continuous (d i)) (hd_lb : ∀ i z, c₀ ≤ d i z)
    (hd_ub : ∀ i z, d i z ≤ m) (f : ℝ → EuclideanSpace ℝ (Fin n)) :
    diffusiveTransformInv d (diffusiveTransform d f) = f := by
  ext y i
  simp only [diffusiveTransformInv_apply, diffusiveTransform_apply]
  rw [diffusiveCoord_comp_diffusiveCoordInv hc₀ (hd_cont i) (hd_lb i) (hd_ub i) y]

/-- Right-inverse identity $\mathcal{T}(\mathcal{T}^{-1} g) = g$ for positive continuous
diffusivities bounded below away from zero. -/
theorem diffusiveTransform_comp_diffusiveTransformInv {n : ℕ} {d : Fin n → ℝ → ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hd_cont : ∀ i, Continuous (d i)) (hd_lb : ∀ i z, c₀ ≤ d i z)
    (g : ℝ → EuclideanSpace ℝ (Fin n)) :
    diffusiveTransform d (diffusiveTransformInv d g) = g := by
  ext x i
  simp only [diffusiveTransform_apply, diffusiveTransformInv_apply]
  rw [diffusiveCoordInv_comp_diffusiveCoord hc₀ (hd_cont i) (hd_lb i) x]

/-- Under uniform positive lower and upper bounds on the continuous diffusivities, the
componentwise diffusive pullback operator $\mathcal{T}$ is bijective. -/
theorem bijective_diffusiveTransform {n : ℕ} {d : Fin n → ℝ → ℝ} {c₀ m : ℝ}
    (hc₀ : 0 < c₀) (hd_cont : ∀ i, Continuous (d i)) (hd_lb : ∀ i z, c₀ ≤ d i z)
    (hd_ub : ∀ i z, d i z ≤ m) :
    Function.Bijective (diffusiveTransform d) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨diffusiveTransformInv d,
     diffusiveTransformInv_comp_diffusiveTransform hc₀ hd_cont hd_lb hd_ub,
     diffusiveTransform_comp_diffusiveTransformInv hc₀ hd_cont hd_lb⟩

/-! ### Section 3: Concrete Non-Degenerate Witnesses -/

/-- For a constant diffusivity $d(z) = c$, the diffusive coordinate is linear:
$X(x) = x / \sqrt{c}$. -/
theorem diffusiveCoord_const (c x : ℝ) :
    diffusiveCoord (fun _ ↦ c) x = x / Real.sqrt c := by
  rw [diffusiveCoord_apply, intervalIntegral.integral_const]
  simp [smul_eq_mul, div_eq_mul_inv]

/-- For a constant positive diffusivity $d(z) = c > 0$, the inverse diffusive coordinate is
$X^{-1}(y) = \sqrt{c} \cdot y$. -/
theorem diffusiveCoordInv_const {c : ℝ} (hc : 0 < c) (y : ℝ) :
    diffusiveCoordInv (fun _ ↦ c) y = Real.sqrt c * y := by
  have hsqrt : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hval : diffusiveCoord (fun _ ↦ c) (Real.sqrt c * y) = y := by
    rw [diffusiveCoord_const c, mul_div_cancel_left₀ y hsqrt]
  conv_lhs => rw [← hval]
  exact diffusiveCoordInv_comp_diffusiveCoord hc continuous_const (fun _ ↦ le_rfl)
    (Real.sqrt c * y)

/-- Concrete non-constant smooth witness $d(z) = 1 + (1 + z^2)^{-1} \in [1, 2]$ showing that the
hypotheses of `bijective_diffusiveCoord` are jointly satisfiable by a non-trivial profile. -/
theorem exists_nonconstant_diffusiveCoord_bijective :
    ∃ (d : ℝ → ℝ) (c₀ m : ℝ),
      0 < c₀ ∧ Continuous d ∧ (∀ z, c₀ ≤ d z) ∧ (∀ z, d z ≤ m) ∧
      (∃ z₁ z₂, d z₁ ≠ d z₂) ∧ Function.Bijective (diffusiveCoord d) := by
  let d : ℝ → ℝ := fun z ↦ 1 + (1 + z ^ 2)⁻¹
  have hcont : Continuous d :=
    continuous_const.add
      ((continuous_const.add (continuous_pow 2)).inv₀ fun z ↦ by dsimp; nlinarith [sq_nonneg z])
  have hlb : ∀ z, (1 : ℝ) ≤ d z := fun z ↦ by
    have hpos : 0 < (1 + z ^ 2)⁻¹ := by positivity
    dsimp [d]
    linarith
  have hub : ∀ z, d z ≤ 2 := fun z ↦ by
    have hge : (1 : ℝ) ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg z]
    have hle : (1 + z ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
    dsimp [d]
    linarith
  refine ⟨d, 1, 2, zero_lt_one, hcont, hlb, hub, ?_,
    bijective_diffusiveCoord zero_lt_one hcont hlb hub⟩
  refine ⟨0, 1, ?_⟩
  norm_num [d]

end ConservationLaw
