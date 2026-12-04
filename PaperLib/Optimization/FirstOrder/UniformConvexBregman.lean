module

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gradient Bregman Divergences, Power-Order Uniform Convexity, and Smooth 1D Link Remainders

This module develops smooth gradient-based Bregman divergences on arbitrary real Hilbert spaces,
first-order optimality and power-order uniform convexity on convex sets, and quadratic Taylor
remainder bounds for twice-differentiable convex scalar link functions.

All definitions and theorems are proved under standard Lean axioms without finite-dimensionality
assumptions on the ambient Hilbert space `E`. `Optimization.gradBregmanDiv` specializes
`Optimization.subgradBregmanDiv` from `PaperLib.Optimization.FirstOrder.BregmanIteration`
to Mathlib's Fréchet `gradient`.

## Main declarations

- **Gradient Bregman divergence**: `Optimization.gradBregmanDiv`,
  `Optimization.gradBregmanDiv_def`, `Optimization.gradBregmanDiv_eq_subgradBregmanDiv`,
  `Optimization.gradBregmanDiv_self`, `Optimization.gradBregmanDiv_add_const`,
  `Optimization.gradBregmanDiv_add`, `Optimization.gradBregmanDiv_smul`,
  `Optimization.gradBregmanDiv_nonneg_of_convexOn`, `Optimization.gradient_half_norm_sq`,
  `Optimization.gradBregmanDiv_half_norm_sq`.
- **First-order optimality & power-order uniform convexity**:
  `Optimization.inner_gradient_nonneg_of_isMinOn`,
  `Optimization.gradBregmanDiv_le_sub_of_isMinOn`,
  `Optimization.pow_norm_le_sub_of_gradBregmanDiv_ge`,
  `Optimization.eq_of_isMinOn_of_gradBregmanDiv_ge`,
  `Optimization.existsUnique_isMinOn_of_gradBregmanDiv_ge`,
  `Optimization.gradBregmanDiv_add_ge_of_convexOn`.
- **Smooth convex 1D link remainder bounds**: `Optimization.linkRemainder`,
  `Optimization.linkRemainder_def`, `Optimization.linkRemainder_zero`,
  `Optimization.deriv_linkRemainder`, `Optimization.deriv_linkRemainder_zero`,
  `Optimization.convexOn_linkRemainder`, `Optimization.linkRemainder_nonneg`,
  `Optimization.abs_sub_le_of_abs_deriv_le`,
  `Optimization.abs_deriv_linkRemainder_le_of_Icc`, `Optimization.abs_deriv_linkRemainder_le`,
  `Optimization.linkRemainder_add_le_quadratic_of_Icc`,
  `Optimization.linkRemainder_add_le_quadratic`,
  `Optimization.linkRemainder_le_half_mul_sq_of_Icc`, `Optimization.linkRemainder_le_half_mul_sq`.
-/

open scoped InnerProductSpace Topology

namespace Optimization

public section

section HilbertSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The gradient Bregman divergence of `g : E → ℝ` between `x` and `y`, defined as the
subgradient Bregman divergence evaluated at the Fréchet gradient `gradient g y`. -/
noncomputable def gradBregmanDiv (g : E → ℝ) (x y : E) : ℝ :=
  subgradBregmanDiv g (gradient g y) x y

/-- Unfolding identity for `gradBregmanDiv` in terms of `g` and `gradient g y`. -/
theorem gradBregmanDiv_def (g : E → ℝ) (x y : E) :
    gradBregmanDiv g x y = g x - g y - ⟪gradient g y, x - y⟫_ℝ := by
  simp [gradBregmanDiv, subgradBregmanDiv_def]

/-- Relationship between `gradBregmanDiv` and `subgradBregmanDiv`. -/
theorem gradBregmanDiv_eq_subgradBregmanDiv (g : E → ℝ) (x y : E) :
    gradBregmanDiv g x y = subgradBregmanDiv g (gradient g y) x y := by
  rfl

/-- The gradient Bregman divergence from a point to itself vanishes. -/
@[simp]
theorem gradBregmanDiv_self (g : E → ℝ) (x : E) : gradBregmanDiv g x x = 0 := by
  simp [gradBregmanDiv_eq_subgradBregmanDiv, subgradBregmanDiv_self]

/-- Adding a constant to a function does not change its gradient Bregman divergence. -/
theorem gradBregmanDiv_add_const (g : E → ℝ) (c : ℝ) (x y : E) :
    gradBregmanDiv (fun z ↦ g z + c) x y = gradBregmanDiv g x y := by
  have hgrad : gradient (fun z ↦ g z + c) y = gradient g y := by
    simp [gradient, fderiv_add_const]
  rw [gradBregmanDiv_eq_subgradBregmanDiv, hgrad, subgradBregmanDiv_add_const,
    gradBregmanDiv_eq_subgradBregmanDiv]

/-- Additivity of the gradient Bregman divergence at a common point of differentiability. -/
theorem gradBregmanDiv_add {g₁ g₂ : E → ℝ} {y : E}
    (hg₁ : DifferentiableAt ℝ g₁ y) (hg₂ : DifferentiableAt ℝ g₂ y) (x : E) :
    gradBregmanDiv (fun z ↦ g₁ z + g₂ z) x y =
      gradBregmanDiv g₁ x y + gradBregmanDiv g₂ x y := by
  have hgrad : gradient (fun z ↦ g₁ z + g₂ z) y = gradient g₁ y + gradient g₂ y := by
    have h1 := hasGradientAt_iff_hasFDerivAt.mp hg₁.hasGradientAt
    have h2 := hasGradientAt_iff_hasFDerivAt.mp hg₂.hasGradientAt
    have hsum : HasGradientAt (fun z ↦ g₁ z + g₂ z) (gradient g₁ y + gradient g₂ y) y := by
      rw [hasGradientAt_iff_hasFDerivAt, map_add]
      exact h1.add h2
    exact hsum.gradient
  rw [gradBregmanDiv_eq_subgradBregmanDiv, hgrad, subgradBregmanDiv_add,
    gradBregmanDiv_eq_subgradBregmanDiv, gradBregmanDiv_eq_subgradBregmanDiv]

/-- Scalar homogeneity of the gradient Bregman divergence at a point of differentiability. -/
theorem gradBregmanDiv_smul {g : E → ℝ} {y : E} (c : ℝ)
    (hg : DifferentiableAt ℝ g y) (x : E) :
    gradBregmanDiv (fun z ↦ c * g z) x y = c * gradBregmanDiv g x y := by
  have hgrad : gradient (fun z ↦ c * g z) y = c • gradient g y := by
    have h1 := hasGradientAt_iff_hasFDerivAt.mp hg.hasGradientAt
    have hsmul : HasGradientAt (fun z ↦ c * g z) (c • gradient g y) y := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      exact h1.const_mul c
    exact hsmul.gradient
  rw [gradBregmanDiv_eq_subgradBregmanDiv, hgrad, subgradBregmanDiv_smul,
    gradBregmanDiv_eq_subgradBregmanDiv]

/-- Along a ray `t ↦ y + t • (x - y)`, the right-hand difference quotient of a differentiable
function `g` converges to `⟪gradient g y, x - y⟫_ℝ` as `t → 0⁺`. -/
private theorem tendsto_ray_slope_gradient {g : E → ℝ} {x y : E}
    (hd : DifferentiableAt ℝ g y) :
    Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (g (y + t • (x - y)) - g y))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradient g y, x - y⟫_ℝ) := by
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • (x - y)) (x - y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - y)).const_add y
  have hcomp : HasDerivAt (fun t : ℝ ↦ g (y + t • (x - y))) ⟪gradient g y, x - y⟫_ℝ 0 := by
    have hf : HasFDerivAt g (InnerProductSpace.toDual ℝ E (gradient g y))
        (y + (0 : ℝ) • (x - y)) := by
      simpa using hd.hasGradientAt.hasFDerivAt
    have hc : HasDerivAt (g ∘ fun t : ℝ ↦ y + t • (x - y))
        ((InnerProductSpace.toDual ℝ E (gradient g y)) (x - y)) 0 :=
      hf.comp_hasDerivAt 0 hline
    rw [InnerProductSpace.toDual_apply_apply] at hc
    exact hc
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 (fun t (ht : 0 < t) ↦ ne_of_gt ht)
  simpa [smul_eq_mul] using hslope.mono_left hsub

/-- The gradient Bregman divergence of a function convex on `s` is nonnegative on `s × s` whenever
the second argument is a point of differentiability. -/
theorem gradBregmanDiv_nonneg_of_convexOn {s : Set E} {g : E → ℝ} {x y : E}
    (hg : ConvexOn ℝ s g) (hx : x ∈ s) (hy : y ∈ s) (hd : DifferentiableAt ℝ g y) :
    0 ≤ gradBregmanDiv g x y := by
  have hlim := tendsto_ray_slope_gradient (x := x) hd
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ * (g (y + t • (x - y)) - g y) ≤ g x - g y := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    have hcomb : y + t • (x - y) = (1 - t) • y + t • x := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hconv : g ((1 - t) • y + t • x) ≤ (1 - t) * g y + t * g x := by
      simpa [smul_eq_mul] using hg.2 hy hx ht1 ht0.le (by ring)
    rw [hcomb]
    have hnum : g ((1 - t) • y + t • x) - g y ≤ t * (g x - g y) := by linarith
    calc
      t⁻¹ * (g ((1 - t) • y + t • x) - g y) ≤ t⁻¹ * (t * (g x - g y)) :=
        mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr ht0.le)
      _ = g x - g y := by field_simp [ht0.ne']
  have hle : ⟪gradient g y, x - y⟫_ℝ ≤ g x - g y := le_of_tendsto hlim hev
  rw [gradBregmanDiv_def]
  linarith

/-- The Fréchet gradient of `z ↦ (1 / 2) * ‖z‖ ^ 2` at `x` is `x`. -/
theorem gradient_half_norm_sq (x : E) :
    gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x = x := by
  have hhalf : HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
    rw [hasGradientAt_iff_isLittleO_nhds_zero]
    have hEq : (fun h : E ↦ (1 / 2 : ℝ) * ‖x + h‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪x, h⟫_ℝ) =
        fun h : E ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
      ext h
      rw [norm_add_sq_real]
      ring
    rw [hEq, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : E) (mul_pos (by norm_num : (0 : ℝ) < 2) hc)] with h hh
    rw [mem_ball_zero_iff] at hh
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg h]
  exact hhalf.gradient

/-- The gradient Bregman divergence of `z ↦ (1 / 2) * ‖z‖ ^ 2` is `(1 / 2) * ‖x - y‖ ^ 2`. -/
theorem gradBregmanDiv_half_norm_sq (x y : E) :
    gradBregmanDiv (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x y = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [gradBregmanDiv_eq_subgradBregmanDiv, gradient_half_norm_sq, subgradBregmanDiv_half_norm_sq]

/-- First-order necessary optimality condition on a convex set `s`: at a minimizer `xStar ∈ s`
where `F` is differentiable, `⟪gradient F xStar, x - xStar⟫_ℝ ≥ 0` for every `x ∈ s`. -/
theorem inner_gradient_nonneg_of_isMinOn {s : Set E} {F : E → ℝ} {xStar : E}
    (hs : Convex ℝ s) (hxStar : xStar ∈ s) (hmin : IsMinOn F s xStar)
    (hd : DifferentiableAt ℝ F xStar) {x : E} (hx : x ∈ s) :
    0 ≤ ⟪gradient F xStar, x - xStar⟫_ℝ := by
  have hlim := tendsto_ray_slope_gradient (x := x) hd
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (0 : ℝ) ≤ t⁻¹ * (F (xStar + t • (x - xStar)) - F xStar) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    have hmem : xStar + t • (x - xStar) ∈ s := by
      have hcomb : xStar + t • (x - xStar) = (1 - t) • xStar + t • x := by
        rw [smul_sub, sub_smul, one_smul]
        abel
      rw [hcomb]
      exact hs hxStar hx ht1 ht0.le (by ring)
    have hle : F xStar ≤ F (xStar + t • (x - xStar)) := hmin hmem
    exact mul_nonneg (inv_nonneg.mpr ht0.le) (sub_nonneg.mpr hle)
  exact ge_of_tendsto hlim hev

/-- At a differentiable minimizer `xStar ∈ s` on a convex set `s`, the gradient Bregman divergence
is bounded above by the objective suboptimality `F x - F xStar`. -/
theorem gradBregmanDiv_le_sub_of_isMinOn {s : Set E} {F : E → ℝ} {xStar : E}
    (hs : Convex ℝ s) (hxStar : xStar ∈ s) (hmin : IsMinOn F s xStar)
    (hd : DifferentiableAt ℝ F xStar) {x : E} (hx : x ∈ s) :
    gradBregmanDiv F x xStar ≤ F x - F xStar := by
  have hopt := inner_gradient_nonneg_of_isMinOn hs hxStar hmin hd hx
  rw [gradBregmanDiv_def]
  linarith

/-- Power-order growth around a differentiable minimizer `xStar ∈ s` under a power-order gradient
Bregman lower bound. -/
theorem pow_norm_le_sub_of_gradBregmanDiv_ge {s : Set E} {F : E → ℝ} {xStar : E} {a r : ℝ}
    (hs : Convex ℝ s) (hxStar : xStar ∈ s) (hmin : IsMinOn F s xStar)
    (hd : DifferentiableAt ℝ F xStar)
    (hcurv : ∀ x ∈ s, a * ‖x - xStar‖ ^ r ≤ gradBregmanDiv F x xStar)
    {x : E} (hx : x ∈ s) :
    a * ‖x - xStar‖ ^ r ≤ F x - F xStar :=
  le_trans (hcurv x hx) (gradBregmanDiv_le_sub_of_isMinOn hs hxStar hmin hd hx)

/-- Uniqueness of minimizers on a convex set `s` under a positive power-order gradient Bregman
lower bound at a differentiable minimizer. -/
theorem eq_of_isMinOn_of_gradBregmanDiv_ge {s : Set E} {F : E → ℝ} {x₁ x₂ : E} {a r : ℝ}
    (hs : Convex ℝ s) (ha : 0 < a) (hr : 0 < r)
    (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s) (hmin₁ : IsMinOn F s x₁) (hmin₂ : IsMinOn F s x₂)
    (hd₁ : DifferentiableAt ℝ F x₁)
    (hcurv : ∀ x ∈ s, a * ‖x - x₁‖ ^ r ≤ gradBregmanDiv F x x₁) :
    x₂ = x₁ := by
  have hpow : a * ‖x₂ - x₁‖ ^ r ≤ F x₂ - F x₁ :=
    pow_norm_le_sub_of_gradBregmanDiv_ge hs hx₁ hmin₁ hd₁ hcurv hx₂
  have hsub : F x₂ - F x₁ ≤ 0 := sub_nonpos.mpr (hmin₂ hx₁)
  have hle0 : ‖x₂ - x₁‖ ^ r ≤ 0 := by
    nlinarith [Real.rpow_nonneg (norm_nonneg (x₂ - x₁)) r]
  have heq0 : ‖x₂ - x₁‖ ^ r = 0 :=
    le_antisymm hle0 (Real.rpow_nonneg (norm_nonneg (x₂ - x₁)) r)
  have hnorm0 : ‖x₂ - x₁‖ = 0 :=
    (Real.rpow_eq_zero (norm_nonneg (x₂ - x₁)) hr.ne').mp heq0
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Existence and uniqueness of a minimizer on a nonempty compact convex set `s` for a continuous,
differentiable objective satisfying a uniform power-order gradient Bregman lower bound. -/
theorem existsUnique_isMinOn_of_gradBregmanDiv_ge {s : Set E} {F : E → ℝ} {a r : ℝ}
    (hs_compact : IsCompact s) (hs_nonempty : s.Nonempty) (hs_conv : Convex ℝ s)
    (ha : 0 < a) (hr : 0 < r) (hcont : ContinuousOn F s)
    (hdiff : ∀ x ∈ s, DifferentiableAt ℝ F x)
    (hcurv : ∀ x ∈ s, ∀ y ∈ s, a * ‖x - y‖ ^ r ≤ gradBregmanDiv F x y) :
    ∃! xStar, xStar ∈ s ∧ IsMinOn F s xStar := by
  obtain ⟨xStar, hxStar, hmin⟩ := hs_compact.exists_isMinOn hs_nonempty hcont
  refine ⟨xStar, ⟨hxStar, hmin⟩, ?_⟩
  rintro x ⟨hx, hminx⟩
  exact eq_of_isMinOn_of_gradBregmanDiv_ge hs_conv ha hr hxStar hx hmin hminx
    (hdiff xStar hxStar) (fun z hz ↦ hcurv z hz xStar hxStar)

/-- Adding a differentiable convex function `h` preserves a power-order gradient Bregman lower
bound on `s`. -/
theorem gradBregmanDiv_add_ge_of_convexOn {s : Set E} {g h : E → ℝ} {a r : ℝ}
    (hh : ConvexOn ℝ s h)
    (hg_diff : ∀ x ∈ s, DifferentiableAt ℝ g x)
    (hh_diff : ∀ x ∈ s, DifferentiableAt ℝ h x)
    (hcurv : ∀ x ∈ s, ∀ y ∈ s, a * ‖x - y‖ ^ r ≤ gradBregmanDiv g x y)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    a * ‖x - y‖ ^ r ≤ gradBregmanDiv (fun z ↦ g z + h z) x y := by
  rw [gradBregmanDiv_add (hg_diff y hy) (hh_diff y hy) x]
  have hnonneg := gradBregmanDiv_nonneg_of_convexOn hh hx hy (hh_diff y hy)
  linarith [hcurv x hx y hy]

end HilbertSpace

section LinkRemainder

/-- The first-order Taylor remainder of a scalar link function `φ : ℝ → ℝ` at `0`:
`linkRemainder φ t = φ t - φ 0 - deriv φ 0 * t`. -/
noncomputable def linkRemainder (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  φ t - φ 0 - deriv φ 0 * t

/-- Unfolding identity for `linkRemainder`. -/
theorem linkRemainder_def (φ : ℝ → ℝ) (t : ℝ) :
    linkRemainder φ t = φ t - φ 0 - deriv φ 0 * t := by
  rfl

/-- The link remainder vanishes at `0`. -/
@[simp]
theorem linkRemainder_zero (φ : ℝ → ℝ) : linkRemainder φ 0 = 0 := by
  simp [linkRemainder_def]

/-- Derivative of `linkRemainder φ` at a point of differentiability of `φ`. -/
theorem deriv_linkRemainder {φ : ℝ → ℝ} {t : ℝ} (hd : DifferentiableAt ℝ φ t) :
    deriv (linkRemainder φ) t = deriv φ t - deriv φ 0 := by
  have hlin : HasDerivAt (fun u : ℝ ↦ φ 0 + deriv φ 0 * u) (deriv φ 0) t := by
    simpa using ((hasDerivAt_id t).const_mul (deriv φ 0)).const_add (φ 0)
  have hsub : HasDerivAt (linkRemainder φ) (deriv φ t - deriv φ 0) t := by
    have heq : linkRemainder φ = fun u : ℝ ↦ φ u - (φ 0 + deriv φ 0 * u) := by
      ext u
      rw [linkRemainder_def]
      ring
    rw [heq]
    exact hd.hasDerivAt.sub hlin
  exact hsub.deriv

/-- The derivative of `linkRemainder φ` vanishes at `0` when `φ` is differentiable at `0`. -/
theorem deriv_linkRemainder_zero {φ : ℝ → ℝ} (hd : DifferentiableAt ℝ φ 0) :
    deriv (linkRemainder φ) 0 = 0 := by
  rw [deriv_linkRemainder hd, sub_self]

/-- Subtracting the tangent line at `0` preserves convexity on any set `s ⊆ ℝ`. -/
theorem convexOn_linkRemainder {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ s φ) :
    ConvexOn ℝ s (linkRemainder φ) := by
  refine ⟨hφ.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hconv := hφ.2 hx hy ha hb hab
  simp only [linkRemainder_def, smul_eq_mul] at hconv ⊢
  have hid : a * (φ x - φ 0 - deriv φ 0 * x) + b * (φ y - φ 0 - deriv φ 0 * y) =
      (a * φ x + b * φ y) - (a + b) * φ 0 - deriv φ 0 * (a * x + b * y) := by ring
  rw [hid, hab, one_mul]
  linarith

/-- The link remainder of a function convex on `s` with `0 ∈ s` and differentiable at `0`
is nonnegative on `s`. -/
theorem linkRemainder_nonneg {s : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ s φ) (h0 : (0 : ℝ) ∈ s) (hd0 : DifferentiableAt ℝ φ 0)
    {t : ℝ} (ht : t ∈ s) :
    0 ≤ linkRemainder φ t := by
  have hgrad : gradient φ 0 = deriv φ 0 := hd0.hasDerivAt.hasGradientAt'.gradient
  have hdiv := gradBregmanDiv_nonneg_of_convexOn hφ ht h0 hd0
  rw [gradBregmanDiv_def, hgrad] at hdiv
  simpa [linkRemainder_def, RCLike.inner_apply, mul_comm] using hdiv

/-- Mean-value Lipschitz bound on a closed interval `[a, b]` from a uniform derivative bound. -/
theorem abs_sub_le_of_abs_deriv_le {φ : ℝ → ℝ} {a b L : ℝ}
    (hφ : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ φ x)
    (hL : ∀ x ∈ Set.Icc a b, |deriv φ x| ≤ L)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |φ x - φ y| ≤ L * |x - y| := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
    have hcont : ContinuousOn φ (Set.Icc x y) :=
      fun z hz ↦ (hφ z (hsub hz)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ φ (Set.Ioo x y) :=
      fun z hz ↦ (hφ z (hsub (Set.Ioo_subset_Icc_self hz))).differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ hxy hcont hdiff
    have hpos : 0 < y - x := sub_pos.mpr hxy
    have hEq : φ y - φ x = deriv φ c * (y - x) := by
      have h := congrArg (· * (y - x)) hslope
      field_simp [hpos.ne'] at h
      linarith
    have hcIcc : c ∈ Set.Icc a b := hsub (Set.Ioo_subset_Icc_self hc)
    rw [abs_sub_comm (φ x) (φ y), abs_sub_comm x y, hEq, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (hL c hcIcc) hpos.le
  · simp
  · have hsub : Set.Icc y x ⊆ Set.Icc a b := Set.Icc_subset_Icc hy.1 hx.2
    have hcont : ContinuousOn φ (Set.Icc y x) :=
      fun z hz ↦ (hφ z (hsub hz)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ φ (Set.Ioo y x) :=
      fun z hz ↦ (hφ z (hsub (Set.Ioo_subset_Icc_self hz))).differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ hyx hcont hdiff
    have hpos : 0 < x - y := sub_pos.mpr hyx
    have hEq : φ x - φ y = deriv φ c * (x - y) := by
      have h := congrArg (· * (x - y)) hslope
      field_simp [hpos.ne'] at h
      linarith
    have hcIcc : c ∈ Set.Icc a b := hsub (Set.Ioo_subset_Icc_self hc)
    rw [hEq, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (hL c hcIcc) hpos.le

/-- Linear gradient bound for the link remainder on `[-1, 1]` when `0 ≤ φ'' ≤ H`. -/
theorem abs_deriv_linkRemainder_le {φ : ℝ → ℝ} {H : ℝ}
    (hdiff1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, DifferentiableAt ℝ φ x)
    (hdiff2 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, DifferentiableAt ℝ (deriv φ) x)
    (hH : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ deriv (deriv φ) x ∧ deriv (deriv φ) x ≤ H)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |deriv (linkRemainder φ) t| ≤ H * |t| := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hL : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |deriv (deriv φ) x| ≤ H := fun x hx ↦ by
    rw [abs_of_nonneg (hH x hx).1]
    exact (hH x hx).2
  rw [deriv_linkRemainder (hdiff1 t ht)]
  simpa using abs_sub_le_of_abs_deriv_le hdiff2 hL ht h0

/-- Second-order Taylor upper bound for `linkRemainder φ` around any base point `m ∈ [-1, 1]`
with `m + s ∈ [-1, 1]` when `0 ≤ φ'' ≤ H` on `[-1, 1]`. -/
theorem linkRemainder_add_le_quadratic {φ : ℝ → ℝ} {H : ℝ}
    (hdiff1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, DifferentiableAt ℝ φ x)
    (hdiff2 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, DifferentiableAt ℝ (deriv φ) x)
    (hH : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ deriv (deriv φ) x ∧ deriv (deriv φ) x ≤ H)
    {m s : ℝ} (hm : m ∈ Set.Icc (-1 : ℝ) 1) (hms : m + s ∈ Set.Icc (-1 : ℝ) 1) :
    linkRemainder φ (m + s) ≤
      linkRemainder φ m + deriv (linkRemainder φ) m * s + (H / 2) * s ^ 2 := by
  let g : ℝ → ℝ := fun u ↦
    linkRemainder φ m + deriv (linkRemainder φ) m * (u - m) +
      (H / 2) * (u - m) ^ 2 - linkRemainder φ u
  have hg_deriv : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt g (H * (u - m) - (deriv φ u - deriv φ m)) u := by
    intro u hu
    have h1 : HasDerivAt (fun x : ℝ ↦ linkRemainder φ m + deriv (linkRemainder φ) m * (x - m))
        (deriv (linkRemainder φ) m) u := by
      simpa using (((hasDerivAt_id u).sub_const m).const_mul
        (deriv (linkRemainder φ) m)).const_add (linkRemainder φ m)
    have h2 : HasDerivAt (fun x : ℝ ↦ (H / 2) * (x - m) ^ 2) (H * (u - m)) u := by
      have hsq : HasDerivAt (fun x : ℝ ↦ (x - m) ^ 2) (2 * (u - m) ^ 1 * 1) u :=
        ((hasDerivAt_id u).sub_const m).pow 2
      convert hsq.const_mul (H / 2) using 1
      ring
    have h3 : HasDerivAt (linkRemainder φ) (deriv φ u - deriv φ 0) u := by
      have hlin : HasDerivAt (fun x : ℝ ↦ φ 0 + deriv φ 0 * x) (deriv φ 0) u := by
        simpa using ((hasDerivAt_id u).const_mul (deriv φ 0)).const_add (φ 0)
      have heq : linkRemainder φ = fun x : ℝ ↦ φ x - (φ 0 + deriv φ 0 * x) := by
        ext x
        rw [linkRemainder_def]
        ring
      rw [heq]
      exact (hdiff1 u hu).hasDerivAt.sub hlin
    convert (h1.add h2).sub h3 using 1
    rw [deriv_linkRemainder (hdiff1 m hm)]
    ring
  have hgm : g m = 0 := by simp [g]
  suffices h0le : 0 ≤ g (m + s) by
    dsimp [g] at h0le
    have hms_sub : m + s - m = s := by ring
    rw [hms_sub] at h0le
    linarith
  rcases le_total 0 s with hs0 | hs0
  · have hsub : Set.Icc m (m + s) ⊆ Set.Icc (-1 : ℝ) 1 :=
      Set.Icc_subset_Icc hm.1 hms.2
    have hcont : ContinuousOn g (Set.Icc m (m + s)) :=
      fun u hu ↦ (hg_deriv u (hsub hu)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (interior (Set.Icc m (m + s))) :=
      fun u hu ↦ (hg_deriv u (hsub (interior_subset hu))).differentiableAt.differentiableWithinAt
    have hnonneg : ∀ u ∈ interior (Set.Icc m (m + s)), 0 ≤ deriv g u := by
      intro u hu
      rw [interior_Icc] at hu
      have huIcc : u ∈ Set.Icc (-1 : ℝ) 1 := hsub (Set.Ioo_subset_Icc_self hu)
      rw [(hg_deriv u huIcc).deriv]
      have hsub_mu : Set.Icc m u ⊆ Set.Icc (-1 : ℝ) 1 :=
        Set.Icc_subset_Icc hm.1 huIcc.2
      have hcont' : ContinuousOn (deriv φ) (Set.Icc m u) :=
        fun z hz ↦ (hdiff2 z (hsub_mu hz)).continuousAt.continuousWithinAt
      have hdiff' : DifferentiableOn ℝ (deriv φ) (Set.Ioo m u) :=
        fun z hz ↦ (hdiff2 z (hsub_mu (Set.Ioo_subset_Icc_self hz))).differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (deriv φ) hu.1 hcont' hdiff'
      have hpos : 0 < u - m := sub_pos.mpr hu.1
      have hEq : deriv φ u - deriv φ m = deriv (deriv φ) c * (u - m) := by
        have h := congrArg (· * (u - m)) hslope
        field_simp [hpos.ne'] at h
        linarith
      have hcIcc : c ∈ Set.Icc (-1 : ℝ) 1 := hsub_mu (Set.Ioo_subset_Icc_self hc)
      rw [hEq]
      nlinarith [(hH c hcIcc).2, hpos]
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc m (m + s)) hcont hdiff hnonneg
    have hle := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    linarith
  · have hsub : Set.Icc (m + s) m ⊆ Set.Icc (-1 : ℝ) 1 :=
      Set.Icc_subset_Icc hms.1 hm.2
    have hcont : ContinuousOn g (Set.Icc (m + s) m) :=
      fun u hu ↦ (hg_deriv u (hsub hu)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (interior (Set.Icc (m + s) m)) :=
      fun u hu ↦ (hg_deriv u (hsub (interior_subset hu))).differentiableAt.differentiableWithinAt
    have hnonpos : ∀ u ∈ interior (Set.Icc (m + s) m), deriv g u ≤ 0 := by
      intro u hu
      rw [interior_Icc] at hu
      have huIcc : u ∈ Set.Icc (-1 : ℝ) 1 := hsub (Set.Ioo_subset_Icc_self hu)
      rw [(hg_deriv u huIcc).deriv]
      have hsub_um : Set.Icc u m ⊆ Set.Icc (-1 : ℝ) 1 :=
        Set.Icc_subset_Icc huIcc.1 hm.2
      have hcont' : ContinuousOn (deriv φ) (Set.Icc u m) :=
        fun z hz ↦ (hdiff2 z (hsub_um hz)).continuousAt.continuousWithinAt
      have hdiff' : DifferentiableOn ℝ (deriv φ) (Set.Ioo u m) :=
        fun z hz ↦ (hdiff2 z (hsub_um (Set.Ioo_subset_Icc_self hz))).differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (deriv φ) hu.2 hcont' hdiff'
      have hpos : 0 < m - u := sub_pos.mpr hu.2
      have hEq : deriv φ m - deriv φ u = deriv (deriv φ) c * (m - u) := by
        have h := congrArg (· * (m - u)) hslope
        field_simp [hpos.ne'] at h
        linarith
      have hcIcc : c ∈ Set.Icc (-1 : ℝ) 1 := hsub_um (Set.Ioo_subset_Icc_self hc)
      nlinarith [(hH c hcIcc).2, hpos, hEq]
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (m + s) m) hcont hdiff hnonpos
    have hle := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    linarith

/-- Quadratic upper bound for `linkRemainder φ` on `[-1, 1]` when `0 ≤ φ'' ≤ H`. -/
theorem linkRemainder_le_half_mul_sq {φ : ℝ → ℝ} {H : ℝ}
    (hdiff1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, DifferentiableAt ℝ φ x)
    (hdiff2 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, DifferentiableAt ℝ (deriv φ) x)
    (hH : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ deriv (deriv φ) x ∧ deriv (deriv φ) x ≤ H)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    linkRemainder φ t ≤ (H / 2) * t ^ 2 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := linkRemainder_add_le_quadratic hdiff1 hdiff2 hH h0 (by simpa using ht)
  simpa [linkRemainder_zero, deriv_linkRemainder_zero (hdiff1 0 h0)] using h

end LinkRemainder

section Witnesses

/-- Concrete non-vacuity witness for `gradBregmanDiv_half_norm_sq` and
`existsUnique_isMinOn_of_gradBregmanDiv_ge` on `ℝ` and `[0, 2]`. -/
theorem gradBregmanDiv_half_norm_sq_witness :
    gradBregmanDiv (fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) 3 1 = 2 ∧
      ∃! xStar : ℝ, xStar ∈ Set.Icc (0 : ℝ) 2 ∧
        IsMinOn (fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (Set.Icc (0 : ℝ) 2) xStar := by
  refine ⟨?_, ?_⟩
  · rw [gradBregmanDiv_half_norm_sq]
    norm_num
  · refine existsUnique_isMinOn_of_gradBregmanDiv_ge isCompact_Icc
      ⟨0, by norm_num, by norm_num⟩ (convex_Icc 0 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 2) ?_ ?_ ?_
    · exact (continuous_const.mul (continuous_norm.pow 2)).continuousOn
    · intro x _
      have hderiv : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) x x := by
        have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x ^ 1) x := by
          simpa using hasDerivAt_pow 2 x
        convert hsq.const_mul (1 / 2 : ℝ) using 1
        ring
      have heq : (fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2 := by
        ext z
        simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact hderiv.differentiableAt
    · intro x _ y _
      rw [gradBregmanDiv_half_norm_sq]
      simp

/-- Concrete non-vacuity witness for `linkRemainder`, `abs_deriv_linkRemainder_le`, and
`linkRemainder_le_half_mul_sq` on `φ(t) = (1 - t) ^ 2 / 2` with `H = 1`. -/
theorem linkRemainder_half_one_sub_sq_witness :
    let φ : ℝ → ℝ := fun t ↦ (1 - t) ^ 2 / 2
    (∀ t : ℝ, linkRemainder φ t = t ^ 2 / 2) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, |deriv (linkRemainder φ) t| ≤ 1 * |t|) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, linkRemainder φ t ≤ (1 / 2 : ℝ) * t ^ 2) := by
  intro φ
  have hderiv : ∀ x : ℝ, HasDerivAt φ (x - 1) x := fun x ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2) (2 * (1 - x) ^ 1 * (-1)) x :=
      h1.pow 2
    convert h2.div_const 2 using 1
    ring
  have hderiv_eq : deriv φ = fun x : ℝ ↦ x - 1 := by
    ext x
    exact (hderiv x).deriv
  have hderiv2 : ∀ x : ℝ, HasDerivAt (deriv φ) 1 x := fun x ↦ by
    rw [hderiv_eq]
    simpa using (hasDerivAt_id x).sub_const (1 : ℝ)
  have hdiff1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, DifferentiableAt ℝ φ x :=
    fun x _ ↦ (hderiv x).differentiableAt
  have hdiff2 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, DifferentiableAt ℝ (deriv φ) x :=
    fun x _ ↦ (hderiv2 x).differentiableAt
  have hH : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ deriv (deriv φ) x ∧ deriv (deriv φ) x ≤ 1 := by
    intro x _
    rw [(hderiv2 x).deriv]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro t
    rw [linkRemainder_def, (hderiv 0).deriv]
    dsimp [φ]
    ring
  · intro t ht
    exact abs_deriv_linkRemainder_le hdiff1 hdiff2 hH ht
  · intro t ht
    exact linkRemainder_le_half_mul_sq hdiff1 hdiff2 hH ht

end Witnesses

end

end Optimization
