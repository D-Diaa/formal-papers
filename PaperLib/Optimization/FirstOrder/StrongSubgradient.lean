/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.StronglyConvexAPG
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Strongly Convex Constrained Subgradient Calculus, Proximal-Gradient Descent, and Contraction

Constrained first-order subdifferential calculus for strongly convex functions on real inner
product spaces, constrained nonsmooth Polyak–Łojasiewicz and error-bound inequalities, linear
convergence recurrences from sufficient decrease, domain-restricted proximal-gradient descent,
constrained projected-gradient contraction, and Lipschitz step-norm bounds, proved strictly under
standard Lean axioms.

## Main declarations

- **Strongly convex constrained subdifferential calculus**:
  `Optimization.add_inner_add_half_norm_sub_sq_le_of_mem_subdiffOn`,
  `Optimization.add_inner_add_half_norm_sub_sq_le_of_hasGradientAt`,
  `Optimization.mem_subdiffOn_of_strongConvexOn_of_hasGradientAt`,
  `Optimization.strong_monotonicity_of_mem_subdiffOn`,
  `Optimization.quadratic_growth_of_strongConvexOn_of_isMinOn`,
  `Optimization.sub_le_norm_sq_div_two_mul_of_mem_subdiffOn`,
  `Optimization.norm_sub_minimizer_le_of_mem_subdiffOn`.
- **Linear convergence recurrence**:
  `Optimization.gap_le_inv_one_add_pow_mul`.
- **Domain-restricted proximal-gradient calculus**:
  `Optimization.proxGradStep_domainErealRegularizer_mem`,
  `Optimization.proxGradStep_domainErealRegularizer_sub_mem_subdiffOn`,
  `Optimization.proxGradStep_domainErealRegularizer_sufficient_decrease`.
- **Constrained projected-gradient contraction and Lipschitz step bound**:
  `Optimization.norm_metricProj_gradStep_sub_minimizer_le`,
  `Optimization.norm_metricProj_gradStep_sub_minimizer_le_of_mem_subdiffOn`,
  `Optimization.norm_metricProj_gradStep_sub_minimizer_le_of_strongConvexOn`,
  `Optimization.norm_metricProj_gradStep_sub_self_le_of_lipschitzOn`.
- **Concrete witnesses on `EuclideanSpace ℝ (Fin 2)`**:
  `Optimization.strongSubgradient_closedBall_fin2_witness`,
  `Optimization.not_contraction_metricProj_gradStep_large_step_witness`.
-/

public section

open Set Filter
open scoped InnerProductSpace NNReal Topology

namespace Optimization

/-! ### 1. Strongly convex constrained subdifferential calculus -/

section StrongSubdifferential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Directional right-slope limit for a function with Riesz gradient `gx` at `x`: along any ray
`t ↦ x + t • d`, the difference quotient `(f (x + t • d) - f x) / t` tends to `⟪gx, d⟫_ℝ` as
`t → 0⁺`. -/
private lemma tendsto_slope_of_hasGradientAt [CompleteSpace H] {f : H → ℝ} {gx x d : H}
    (hgrad : HasGradientAt f gx x) :
    Tendsto (fun t : ℝ ↦ (f (x + t • d) - f x) / t) (𝓝[>] 0) (𝓝 ⟪gx, d⟫_ℝ) := by
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪gx, d⟫_ℝ 0 := by
    have h0 : x + (0 : ℝ) • d = x := by simp
    have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ H gx) (x + (0 : ℝ) • d) := by
      simpa [h0] using hgrad.hasFDerivAt
    have hc := hfd.comp_hasDerivAt 0 hγ
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hc
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
    (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ne_of_gt ht))
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [slope_def_field, sub_zero, zero_smul, add_zero]

/-- **Strongly convex constrained subgradient inequality**: if `f` is `μ`-strongly convex on `X`
and `v ∈ subdiffOn X f x` at `x ∈ X`, then for every `y ∈ X`,
`f x + ⟪v, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y`. -/
theorem add_inner_add_half_norm_sub_sq_le_of_mem_subdiffOn
    {X : Set H} {μ : ℝ} {f : H → ℝ} (hf : StrongConvexOn X μ f)
    {x y v : H} (hx : x ∈ X) (hy : y ∈ X) (hv : v ∈ subdiffOn X f x) :
    f x + ⟪v, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have hsub := (mem_subdiffOn_iff hx).mp hv
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ⟪v, y - x⟫_ℝ + (1 - t) * (μ / 2 * ‖y - x‖ ^ 2) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    have hsum : (1 - t) + t = 1 := by ring
    set z : H := (1 - t) • x + t • y
    have hz : z ∈ X := hf.1 hx hy ht1 ht0.le hsum
    have hzx : z - x = t • (y - x) := by dsimp [z]; module
    have hlow : f x + t * ⟪v, y - x⟫_ℝ ≤ f z := by
      have h := hsub z hz
      rwa [hzx, real_inner_smul_right] at h
    have hup : f z ≤ (1 - t) * f x + t * f y - (1 - t) * t * (μ / 2 * ‖y - x‖ ^ 2) := by
      have h := hf.2 hx hy ht1 ht0.le hsum
      simpa only [smul_eq_mul, norm_sub_rev x y] using h
    have hmul : t * (⟪v, y - x⟫_ℝ + (1 - t) * (μ / 2 * ‖y - x‖ ^ 2)) ≤ t * (f y - f x) := by
      linarith
    exact le_of_mul_le_mul_left hmul ht0
  have htend : Tendsto (fun t : ℝ ↦ ⟪v, y - x⟫_ℝ + (1 - t) * (μ / 2 * ‖y - x‖ ^ 2))
      (𝓝[>] 0) (𝓝 (⟪v, y - x⟫_ℝ + (1 - 0) * (μ / 2 * ‖y - x‖ ^ 2))) :=
    ((continuous_const.add
      ((continuous_const.sub continuous_id).mul continuous_const)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hlim : ⟪v, y - x⟫_ℝ + (1 - 0) * (μ / 2 * ‖y - x‖ ^ 2) ≤ f y - f x :=
    le_of_tendsto htend hev
  linarith

/-- **Strongly convex tangent-paraboloid inequality at a differentiable point**: if `f` is
`μ`-strongly convex on `X` and has Riesz gradient `gx` at `x ∈ X`, then for every `y ∈ X`,
`f x + ⟪gx, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y`. -/
theorem add_inner_add_half_norm_sub_sq_le_of_hasGradientAt [CompleteSpace H]
    {X : Set H} {μ : ℝ} {f : H → ℝ} (hf : StrongConvexOn X μ f)
    {x y gx : H} (hx : x ∈ X) (hy : y ∈ X) (hgrad : HasGradientAt f gx x) :
    f x + ⟪gx, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (f (x + t • (y - x)) - f x) / t + (1 - t) * (μ / 2 * ‖y - x‖ ^ 2) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    have hsum : (1 - t) + t = 1 := by ring
    have heq : (1 - t) • x + t • y = x + t • (y - x) := by module
    have hup : f (x + t • (y - x)) ≤
        (1 - t) * f x + t * f y - (1 - t) * t * (μ / 2 * ‖y - x‖ ^ 2) := by
      have h := hf.2 hx hy ht1 ht0.le hsum
      rw [heq] at h
      simpa only [smul_eq_mul, norm_sub_rev x y] using h
    have hdiv : (f (x + t • (y - x)) - f x) / t ≤
        f y - f x - (1 - t) * (μ / 2 * ‖y - x‖ ^ 2) := by
      rw [div_le_iff₀ ht0]; linarith
    linarith
  have h1 := tendsto_slope_of_hasGradientAt (d := y - x) hgrad
  have h2 : Tendsto (fun t : ℝ ↦ (1 - t) * (μ / 2 * ‖y - x‖ ^ 2))
      (𝓝[>] 0) (𝓝 ((1 - 0) * (μ / 2 * ‖y - x‖ ^ 2))) :=
    (((continuous_const.sub continuous_id).mul continuous_const).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hlim := le_of_tendsto (h1.add h2) hev
  linarith

/-- If `f` is `μ`-strongly convex on `X` with `0 ≤ μ` and has Riesz gradient `gx` at `x ∈ X`,
then `gx ∈ subdiffOn X f x`. -/
theorem mem_subdiffOn_of_strongConvexOn_of_hasGradientAt [CompleteSpace H]
    {X : Set H} {μ : ℝ} {f : H → ℝ} (hμ : 0 ≤ μ) (hf : StrongConvexOn X μ f)
    {x gx : H} (hx : x ∈ X) (hgrad : HasGradientAt f gx x) :
    gx ∈ subdiffOn X f x := by
  refine (mem_subdiffOn_iff hx).mpr fun y hy ↦ ?_
  have h := add_inner_add_half_norm_sub_sq_le_of_hasGradientAt hf hx hy hgrad
  have hnonneg : 0 ≤ μ / 2 * ‖y - x‖ ^ 2 := by positivity
  linarith

/-- **Strong monotonicity of the constrained subdifferential**: for `μ`-strongly convex `f` on `X`,
any `v ∈ subdiffOn X f x` and `w ∈ subdiffOn X f y` with `x, y ∈ X` satisfy
`μ * ‖x - y‖ ^ 2 ≤ ⟪v - w, x - y⟫_ℝ`. -/
theorem strong_monotonicity_of_mem_subdiffOn
    {X : Set H} {μ : ℝ} {f : H → ℝ} (hf : StrongConvexOn X μ f)
    {x y v w : H} (hx : x ∈ X) (hy : y ∈ X)
    (hv : v ∈ subdiffOn X f x) (hw : w ∈ subdiffOn X f y) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪v - w, x - y⟫_ℝ := by
  have h1 := add_inner_add_half_norm_sub_sq_le_of_mem_subdiffOn hf hx hy hv
  have h2 := add_inner_add_half_norm_sub_sq_le_of_mem_subdiffOn hf hy hx hw
  rw [norm_sub_rev y x] at h1
  have hinner : ⟪v - w, x - y⟫_ℝ = -⟪v, y - x⟫_ℝ - ⟪w, x - y⟫_ℝ := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right, neg_neg]
  linarith

/-- **Quadratic growth at a constrained minimizer**: if `f` is `μ`-strongly convex on `X` and
`xStar ∈ X` minimizes `f` on `X`, then `μ / 2 * ‖y - xStar‖ ^ 2 ≤ f y - f xStar` for all
`y ∈ X`. -/
theorem quadratic_growth_of_strongConvexOn_of_isMinOn
    {X : Set H} {μ : ℝ} {f : H → ℝ} (hf : StrongConvexOn X μ f)
    {xStar y : H} (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar) (hy : y ∈ X) :
    μ / 2 * ‖y - xStar‖ ^ 2 ≤ f y - f xStar := by
  have h0 : (0 : H) ∈ subdiffOn X f xStar := (isMinOn_iff_zero_mem_subdiffOn hxStar).mp hmin
  have h := add_inner_add_half_norm_sub_sq_le_of_mem_subdiffOn hf hxStar hy h0
  rw [inner_zero_left, add_zero] at h
  linarith

/-- **Constrained nonsmooth Polyak–Łojasiewicz inequality**: if `f` is `μ`-strongly convex on `X`
with `0 < μ` and `v ∈ subdiffOn X f x` at `x ∈ X`, then for every `xStar ∈ X`,
`f x - f xStar ≤ ‖v‖ ^ 2 / (2 * μ)`. -/
theorem sub_le_norm_sq_div_two_mul_of_mem_subdiffOn
    {X : Set H} {μ : ℝ} {f : H → ℝ} (hμ : 0 < μ) (hf : StrongConvexOn X μ f)
    {x xStar v : H} (hx : x ∈ X) (hxStar : xStar ∈ X) (hv : v ∈ subdiffOn X f x) :
    f x - f xStar ≤ ‖v‖ ^ 2 / (2 * μ) := by
  have h1 := add_inner_add_half_norm_sub_sq_le_of_mem_subdiffOn hf hx hxStar hv
  have hcs : -⟪v, xStar - x⟫_ℝ ≤ ‖v‖ * ‖xStar - x‖ := by
    have h := real_inner_le_norm v (x - xStar)
    rwa [show x - xStar = -(xStar - x) by abel, inner_neg_right, norm_neg] at h
  have hgap : f x - f xStar ≤ ‖v‖ * ‖xStar - x‖ - μ / 2 * ‖xStar - x‖ ^ 2 := by linarith
  have hquad : ‖v‖ * ‖xStar - x‖ - μ / 2 * ‖xStar - x‖ ^ 2 ≤ ‖v‖ ^ 2 / (2 * μ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * μ)]
    nlinarith [sq_nonneg (‖v‖ - μ * ‖xStar - x‖)]
  exact hgap.trans hquad

/-- **Subdifferential error bound**: for `μ`-strongly convex `f` on `X`, if `xStar ∈ X`
minimizes `f` on `X` and `v ∈ subdiffOn X f x` at `x ∈ X`, then `μ * ‖x - xStar‖ ≤ ‖v‖`. -/
theorem norm_sub_minimizer_le_of_mem_subdiffOn
    {X : Set H} {μ : ℝ} {f : H → ℝ} (hf : StrongConvexOn X μ f)
    {x xStar v : H} (hx : x ∈ X) (hxStar : xStar ∈ X)
    (hmin : IsMinOn f X xStar) (hv : v ∈ subdiffOn X f x) :
    μ * ‖x - xStar‖ ≤ ‖v‖ := by
  have h0 : (0 : H) ∈ subdiffOn X f xStar := (isMinOn_iff_zero_mem_subdiffOn hxStar).mp hmin
  have hmono := strong_monotonicity_of_mem_subdiffOn hf hx hxStar hv h0
  rw [sub_zero] at hmono
  have hcs : ⟪v, x - xStar⟫_ℝ ≤ ‖v‖ * ‖x - xStar‖ := real_inner_le_norm v (x - xStar)
  rcases eq_or_lt_of_le (norm_nonneg (x - xStar)) with hzero | hpos
  · rw [← hzero, mul_zero]; exact norm_nonneg v
  · have hmul : μ * ‖x - xStar‖ * ‖x - xStar‖ ≤ ‖v‖ * ‖x - xStar‖ := by
      have hsq : ‖x - xStar‖ ^ 2 = ‖x - xStar‖ * ‖x - xStar‖ := sq _
      linarith [hmono, hcs, hsq]
    exact le_of_mul_le_mul_right hmul hpos

end StrongSubdifferential

/-! ### 2. Abstract linear convergence recurrence -/

section LinearRecurrence

/-- **Linear convergence recurrence** from sufficient decrease, subgradient norm control, and a
Polyak–Łojasiewicz upper bound: if `g (k + 1) - g k ≤ -ρ * d (k + 1) ^ 2`,
`0 ≤ s (k + 1) ≤ β * d (k + 1)`, `0 ≤ d (k + 1)`, and
`g (k + 1) - fStar ≤ s (k + 1) ^ 2 / (2 * μ)`, then for every `k : ℕ`,
`g k - fStar ≤ ((1 + 2 * μ * ρ / β ^ 2) ^ k)⁻¹ * (g 0 - fStar)`. -/
theorem gap_le_inv_one_add_pow_mul
    {μ ρ β fStar : ℝ} {g d s : ℕ → ℝ}
    (hμ : 0 < μ) (hρ : 0 < ρ) (hβ : 0 < β)
    (hdec : ∀ k, g (k + 1) - g k ≤ -ρ * d (k + 1) ^ 2)
    (hsub : ∀ k, 0 ≤ s (k + 1) ∧ s (k + 1) ≤ β * d (k + 1))
    (hpl : ∀ k, g (k + 1) - fStar ≤ s (k + 1) ^ 2 / (2 * μ))
    (hd : ∀ k, 0 ≤ d (k + 1)) (k : ℕ) :
    g k - fStar ≤ ((1 + 2 * μ * ρ / β ^ 2) ^ k)⁻¹ * (g 0 - fStar) := by
  set c : ℝ := 1 + 2 * μ * ρ / β ^ 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  induction k with
  | zero => simp
  | succ k ih =>
    have hs_sq : s (k + 1) ^ 2 ≤ β ^ 2 * d (k + 1) ^ 2 := by
      have hprod : s (k + 1) * s (k + 1) ≤ (β * d (k + 1)) * (β * d (k + 1)) :=
        mul_le_mul (hsub k).2 (hsub k).2 (hsub k).1 (mul_nonneg hβ.le (hd k))
      linarith [sq (s (k + 1)), sq β, sq (d (k + 1))]
    have hgap1 : g (k + 1) - fStar ≤ β ^ 2 * d (k + 1) ^ 2 / (2 * μ) :=
      (hpl k).trans (div_le_div_of_nonneg_right hs_sq (by positivity))
    have hrate_pos : 0 < 2 * μ * ρ / β ^ 2 := by positivity
    have hmul : (2 * μ * ρ / β ^ 2) * (g (k + 1) - fStar) ≤ ρ * d (k + 1) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hgap1 hrate_pos.le
      refine h.trans_eq ?_
      have hμ_ne : μ ≠ 0 := hμ.ne'
      have hβ_ne : β ≠ 0 := hβ.ne'
      field_simp
    have hstep_mul : c * (g (k + 1) - fStar) ≤ g k - fStar := by
      have hdec_k := hdec k
      dsimp [c]
      linarith
    have hstep : g (k + 1) - fStar ≤ c⁻¹ * (g k - fStar) := by
      rw [inv_mul_eq_div, le_div_iff₀ hc_pos]
      linarith
    calc
      g (k + 1) - fStar ≤ c⁻¹ * (g k - fStar) := hstep
      _ ≤ c⁻¹ * ((c ^ k)⁻¹ * (g 0 - fStar)) :=
        mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hc_pos.le)
      _ = (c ^ (k + 1))⁻¹ * (g 0 - fStar) := by
        rw [pow_succ, mul_inv, mul_comm (c ^ k)⁻¹ c⁻¹, mul_assoc]

end LinearRecurrence

/-! ### 3. Domain-restricted proximal-gradient calculus -/

section DomainProximalGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every proximal-gradient step for `TauCeti.domainErealRegularizer s X` stays in `X`. -/
theorem proxGradStep_domainErealRegularizer_mem
    {s : H → ℝ} {g : H → H} {X : Set H} {τ : ℝ≥0}
    (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : ConvexOn ℝ X s)
    (hlsc : LowerSemicontinuousOn s X) (hτ : 0 < τ) (x : H) :
    TauCeti.proxGradStep g (TauCeti.domainErealRegularizer s X) τ x ∈ X := by
  have hne_top := TauCeti.apply_proxGradStep_ne_top g
    (TauCeti.isProper_domainErealRegularizer hne)
    (TauCeti.lowerSemicontinuous_domainErealRegularizer hclosed hlsc)
    (TauCeti.convex_epigraph_domainErealRegularizer_iff.mpr hconv) hτ x
  simpa using hne_top

/-- **Constrained subdifferential optimality of the domain-restricted proximal-gradient step**:
`(τ : ℝ)⁻¹ • (x - xPlus) - g x ∈ subdiffOn X s xPlus`. -/
theorem proxGradStep_domainErealRegularizer_sub_mem_subdiffOn
    {s : H → ℝ} {g : H → H} {X : Set H} {τ : ℝ≥0}
    (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : ConvexOn ℝ X s)
    (hlsc : LowerSemicontinuousOn s X) (hτ : 0 < τ) (x : H) :
    let xPlus := TauCeti.proxGradStep g (TauCeti.domainErealRegularizer s X) τ x
    (τ : ℝ)⁻¹ • (x - xPlus) - g x ∈ subdiffOn X s xPlus := by
  intro xPlus
  have hxPlus : xPlus ∈ X :=
    proxGradStep_domainErealRegularizer_mem hne hclosed hconv hlsc hτ x
  have hsub := TauCeti.gradMapping_sub_mem_subdifferential g
    (TauCeti.isProper_domainErealRegularizer hne)
    (TauCeti.lowerSemicontinuous_domainErealRegularizer hclosed hlsc)
    (TauCeti.convex_epigraph_domainErealRegularizer_iff.mpr hconv) hτ x
  rw [TauCeti.gradMapping_of_pos g _ hτ x] at hsub
  exact (mem_subdiffOn_iff hxPlus).mpr
    ((TauCeti.mem_subdifferential_domainErealRegularizer_iff hxPlus).mp hsub)

/-- **Strongly convex composite sufficient decrease** for the domain-restricted proximal-gradient
step: if `s` is `μ`-strongly convex (`0 ≤ μ`) and lower semicontinuous on closed `X`, and `h`
satisfies the quadratic upper bound with slope `g x` and constant `L` at `x ∈ X`, then
`s xPlus + h xPlus ≤ s x + h x - (μ / 2 + 1 / (τ : ℝ) - L / 2) * ‖x - xPlus‖ ^ 2`. -/
theorem proxGradStep_domainErealRegularizer_sufficient_decrease
    {s h : H → ℝ} {g : H → H} {X : Set H} {μ L : ℝ} {τ : ℝ≥0}
    (hclosed : IsClosed X) (hμ : 0 ≤ μ) (hstrong : StrongConvexOn X μ s)
    (hlsc : LowerSemicontinuousOn s X) (hτ : 0 < τ) {x : H} (hx : x ∈ X)
    (hsmooth : ∀ y ∈ X, h y ≤ h x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) :
    let xPlus := TauCeti.proxGradStep g (TauCeti.domainErealRegularizer s X) τ x
    s xPlus + h xPlus ≤ s x + h x - (μ / 2 + 1 / (τ : ℝ) - L / 2) * ‖x - xPlus‖ ^ 2 := by
  intro xPlus
  have hconv : ConvexOn ℝ X s := strongConvexOn_zero.mp (hstrong.mono hμ)
  have hxPlus : xPlus ∈ X :=
    proxGradStep_domainErealRegularizer_mem ⟨x, hx⟩ hclosed hconv hlsc hτ x
  have hv : (τ : ℝ)⁻¹ • (x - xPlus) - g x ∈ subdiffOn X s xPlus :=
    proxGradStep_domainErealRegularizer_sub_mem_subdiffOn ⟨x, hx⟩ hclosed hconv hlsc hτ x
  have hs := add_inner_add_half_norm_sub_sq_le_of_mem_subdiffOn hstrong hxPlus hx hv
  have hinner : ⟪(τ : ℝ)⁻¹ • (x - xPlus) - g x, x - xPlus⟫_ℝ =
      (1 / (τ : ℝ)) * ‖x - xPlus‖ ^ 2 + ⟪g x, xPlus - x⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, one_div,
      show xPlus - x = -(x - xPlus) by abel, inner_neg_right, sub_eq_add_neg]
  rw [hinner] at hs
  have hh := hsmooth xPlus hxPlus
  rw [norm_sub_rev xPlus x] at hh
  linarith

end DomainProximalGradient

/-! ### 4. Constrained projected-gradient contraction and Lipschitz step bound -/

section ProjectedGradientContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Constrained projected-gradient contraction** (pointwise form): on a closed convex set `X`,
if `xStar ∈ X` minimizes `f` over `X`, `f` satisfies the `μ`-strongly convex lower bound from `x`
to `xStar` and the `L`-smooth upper bound at `x` on `X`, and `0 < η` with `η * L ≤ 1`, then
`‖metricProj X (x - η • gx) - xStar‖ ≤ Real.sqrt (1 - η * μ) * ‖x - xStar‖`. -/
theorem norm_metricProj_gradStep_sub_minimizer_le
    {X : Set H} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {μ L η : ℝ} {f : H → ℝ} {gx x xStar : H}
    (hstrong : f x + ⟪gx, xStar - x⟫_ℝ + μ / 2 * ‖xStar - x‖ ^ 2 ≤ f xStar)
    (hsmooth : ∀ y ∈ X, f y ≤ f x + ⟪gx, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hη_pos : 0 < η) (hηL : η * L ≤ 1) :
    ‖metricProj X (x - η • gx) - xStar‖ ≤ Real.sqrt (1 - η * μ) * ‖x - xStar‖ := by
  set xPlus : H := metricProj X (x - η • gx)
  have hne : X.Nonempty := ⟨xStar, hxStar⟩
  have hxPlus : xPlus ∈ X := metricProj_mem hne hclosed hconv (x - η • gx)
  have hvi : ⟪(x - η • gx) - xPlus, xStar - xPlus⟫_ℝ ≤ 0 :=
    inner_sub_metricProj_le_zero hne hclosed hconv (x - η • gx) hxStar
  have hvi' : ⟪x - xPlus, xStar - xPlus⟫_ℝ ≤ η * ⟪gx, xStar - xPlus⟫_ℝ := by
    rw [show (x - η • gx) - xPlus = (x - xPlus) - η • gx by abel,
      inner_sub_left, real_inner_smul_left] at hvi
    linarith
  have hexp : ‖x - xStar‖ ^ 2 =
      ‖x - xPlus‖ ^ 2 + ‖xPlus - xStar‖ ^ 2 - 2 * ⟪x - xPlus, xStar - xPlus⟫_ℝ := by
    have hsplit : x - xStar = (x - xPlus) + (xPlus - xStar) := by abel
    have h := norm_add_sq_real (x - xPlus) (xPlus - xStar)
    rw [← hsplit, show xPlus - xStar = -(xStar - xPlus) by abel, inner_neg_right, norm_neg,
      norm_sub_rev xStar xPlus] at h
    linarith
  have hg_split : ⟪gx, xStar - xPlus⟫_ℝ = ⟪gx, xStar - x⟫_ℝ - ⟪gx, xPlus - x⟫_ℝ := by
    rw [← inner_sub_right, show (xStar - x) - (xPlus - x) = xStar - xPlus by abel]
  have hsm := hsmooth xPlus hxPlus
  have hmin_le : f xStar ≤ f xPlus := isMinOn_iff.mp hmin xPlus hxPlus
  rw [norm_sub_rev xStar x] at hstrong
  rw [norm_sub_rev xPlus x] at hsm
  have hg_bound : ⟪gx, xStar - xPlus⟫_ℝ ≤
      -(μ / 2) * ‖x - xStar‖ ^ 2 + L / 2 * ‖x - xPlus‖ ^ 2 := by
    linarith [hstrong, hsm, hmin_le, hg_split]
  have hsq_le : ‖xPlus - xStar‖ ^ 2 ≤ (1 - η * μ) * ‖x - xStar‖ ^ 2 := by
    have hdrop : 0 ≤ (1 - η * L) * ‖x - xPlus‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith [hexp, hvi', hg_bound, hη_pos, hdrop]
  rcases eq_or_ne x xStar with rfl | hne_x
  · rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hsq_le
    have h0 : ‖xPlus - x‖ = 0 := by nlinarith [sq_nonneg ‖xPlus - x‖, norm_nonneg (xPlus - x)]
    simp [h0]
  · have hpos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_x)
    have hcoef_nonneg : 0 ≤ 1 - η * μ := by
      have h0 : 0 ≤ (1 - η * μ) * ‖x - xStar‖ ^ 2 := (sq_nonneg _).trans hsq_le
      exact nonneg_of_mul_nonneg_left h0 (sq_pos_of_pos hpos)
    calc
      ‖xPlus - xStar‖ = Real.sqrt (‖xPlus - xStar‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((1 - η * μ) * ‖x - xStar‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt (1 - η * μ) * Real.sqrt (‖x - xStar‖ ^ 2) := Real.sqrt_mul hcoef_nonneg _
      _ = Real.sqrt (1 - η * μ) * ‖x - xStar‖ := by rw [Real.sqrt_sq hpos.le]

/-- Constrained projected-gradient contraction for a `μ`-strongly convex function using a
subgradient `gx ∈ subdiffOn X f x`. -/
theorem norm_metricProj_gradStep_sub_minimizer_le_of_mem_subdiffOn
    {X : Set H} (hclosed : IsClosed X) {μ L η : ℝ} {f : H → ℝ} {gx x xStar : H}
    (hf : StrongConvexOn X μ f) (hv : gx ∈ subdiffOn X f x)
    (hsmooth : ∀ y ∈ X, f y ≤ f x + ⟪gx, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (hx : x ∈ X) (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hη_pos : 0 < η) (hηL : η * L ≤ 1) :
    ‖metricProj X (x - η • gx) - xStar‖ ≤ Real.sqrt (1 - η * μ) * ‖x - xStar‖ :=
  norm_metricProj_gradStep_sub_minimizer_le hclosed hf.1
    (add_inner_add_half_norm_sub_sq_le_of_mem_subdiffOn hf hx hxStar hv)
    hsmooth hxStar hmin hη_pos hηL

/-- Constrained projected-gradient contraction for a `μ`-strongly convex function with Riesz
gradient `gx` at `x ∈ X`. -/
theorem norm_metricProj_gradStep_sub_minimizer_le_of_strongConvexOn
    {X : Set H} (hclosed : IsClosed X) {μ L η : ℝ} {f : H → ℝ} {gx x xStar : H}
    (hf : StrongConvexOn X μ f) (hgrad : HasGradientAt f gx x)
    (hsmooth : ∀ y ∈ X, f y ≤ f x + ⟪gx, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (hx : x ∈ X) (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hη_pos : 0 < η) (hηL : η * L ≤ 1) :
    ‖metricProj X (x - η • gx) - xStar‖ ≤ Real.sqrt (1 - η * μ) * ‖x - xStar‖ :=
  norm_metricProj_gradStep_sub_minimizer_le hclosed hf.1
    (add_inner_add_half_norm_sub_sq_le_of_hasGradientAt hf hx hxStar hgrad)
    hsmooth hxStar hmin hη_pos hηL

/-- **Projected-gradient step norm bound from domain Lipschitz continuity**: if `X` is closed and
convex, `f` has Riesz gradient `gx` at `x ∈ X` and is `G`-Lipschitz on `X` (`0 ≤ G`), then for
every `0 < η`, `‖metricProj X (x - η • gx) - x‖ ≤ η * G`. -/
theorem norm_metricProj_gradStep_sub_self_le_of_lipschitzOn
    {X : Set H} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {G η : ℝ} {f : H → ℝ} {gx x : H}
    (hx : x ∈ X) (hgrad : HasGradientAt f gx x) (hG : 0 ≤ G)
    (hlip : ∀ u ∈ X, ∀ v ∈ X, |f u - f v| ≤ G * ‖u - v‖)
    (hη : 0 < η) :
    ‖metricProj X (x - η • gx) - x‖ ≤ η * G := by
  set xPlus : H := metricProj X (x - η • gx)
  have hxPlus : xPlus ∈ X := metricProj_mem ⟨x, hx⟩ hclosed hconv (x - η • gx)
  have hdesc := inner_neg_smul_metricProj_le hclosed hconv hx gx hη
  have hlower : (1 / η) * ‖xPlus - x‖ ^ 2 ≤ -⟪gx, xPlus - x⟫_ℝ := by linarith
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      -((f (x + t • (xPlus - x)) - f x) / t) ≤ G * ‖xPlus - x‖ := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have ht0 : 0 < t := ht.1
    have hz : x + t • (xPlus - x) ∈ X := by
      have hmem := hconv hx hxPlus (by linarith [ht.2] : 0 ≤ 1 - t) ht0.le (by ring)
      rwa [show (1 - t) • x + t • xPlus = x + t • (xPlus - x) by module] at hmem
    have hlip_t := hlip x hx (x + t • (xPlus - x)) hz
    have hnorm_eq : ‖x - (x + t • (xPlus - x))‖ = t * ‖xPlus - x‖ := by
      rw [show x - (x + t • (xPlus - x)) = -(t • (xPlus - x)) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg ht0.le]
    have hdiff : f x - f (x + t • (xPlus - x)) ≤ t * (G * ‖xPlus - x‖) := by
      have hle := (le_abs_self _).trans hlip_t
      rw [hnorm_eq] at hle
      linarith
    rw [← neg_div, neg_sub, div_le_iff₀ ht0]
    linarith
  have htend : Tendsto (fun t : ℝ ↦ -((f (x + t • (xPlus - x)) - f x) / t))
      (𝓝[>] 0) (𝓝 (-⟪gx, xPlus - x⟫_ℝ)) :=
    (tendsto_slope_of_hasGradientAt (d := xPlus - x) hgrad).neg
  have hupper : -⟪gx, xPlus - x⟫_ℝ ≤ G * ‖xPlus - x‖ := le_of_tendsto htend hev
  have hcomb : (1 / η) * ‖xPlus - x‖ ^ 2 ≤ G * ‖xPlus - x‖ := hlower.trans hupper
  rcases eq_or_lt_of_le (norm_nonneg (xPlus - x)) with hzero | hpos
  · rw [← hzero]; exact mul_nonneg hη.le hG
  · have hmul : ((1 / η) * ‖xPlus - x‖) * ‖xPlus - x‖ ≤ G * ‖xPlus - x‖ := by
      rw [mul_assoc, ← sq]; exact hcomb
    have hdiv : (1 / η) * ‖xPlus - x‖ ≤ G := le_of_mul_le_mul_right hmul hpos
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hη] at hdiv
    linarith

end ProjectedGradientContraction

/-! ### 5. Concrete witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- The real absolute value function is not differentiable at `0`. -/
private lemma not_differentiableAt_abs_zero : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
  rintro ⟨c, hc⟩
  have hderiv : HasDerivAt (fun t : ℝ ↦ |t|) (c 1) 0 := by
    simpa [ContinuousLinearMap.smulRight_apply] using hc.hasDerivAt
  have hpos : Tendsto (fun t : ℝ ↦ (|t| - |(0 : ℝ)|) / t) (𝓝[>] 0) (𝓝 (c 1)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ne_of_gt ht))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [slope_def_field, sub_zero]
  have hneg : Tendsto (fun t : ℝ ↦ (|t| - |(0 : ℝ)|) / t) (𝓝[<] 0) (𝓝 (c 1)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 (fun t (ht : t ∈ Iio (0 : ℝ)) ↦ ne_of_lt ht))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [slope_def_field, sub_zero]
  have h1 : Tendsto (fun t : ℝ ↦ (|t| - |(0 : ℝ)|) / t) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
    simp [abs_of_pos ht, div_self ht.ne']
  have hm1 : Tendsto (fun t : ℝ ↦ (|t| - |(0 : ℝ)|) / t) (𝓝[<] 0) (𝓝 (-1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < (0 : ℝ))
    simp [abs_of_neg ht, neg_div, div_self ht.ne]
  have heq1 : c 1 = 1 := tendsto_nhds_unique hpos h1
  have heqm1 : c 1 = -1 := tendsto_nhds_unique hneg hm1
  linarith

/-- **Nonsmooth strongly convex witness on the closed unit ball in `ℝ²`**:
`f z = ‖z‖ + ‖z‖ ^ 2 / 2` is `1`-strongly convex on `Metric.closedBall 0 1`, satisfies
`0 ∈ subdiffOn X f 0`, and fails to be differentiable at `0`. -/
theorem strongSubgradient_closedBall_fin2_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ + ‖z‖ ^ 2 / 2
    StrongConvexOn X 1 f ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ subdiffOn X f 0 ∧
      ¬ DifferentiableAt ℝ f 0 := by
  intro X f
  refine ⟨?_, ?_, ?_⟩
  · rw [strongConvexOn_iff_convex]
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ f z - (1 : ℝ) / 2 * ‖z‖ ^ 2) =
        fun z ↦ ‖z‖ := by
      ext z; dsimp [f]; ring
    rw [hfun]
    exact convexOn_norm (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  · have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X := Metric.mem_closedBall_self zero_le_one
    refine (mem_subdiffOn_iff h0).mpr fun y _ ↦ ?_
    dsimp [f]
    rw [norm_zero, inner_zero_left]
    norm_num
    positivity
  · intro hdiff
    have hquad : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 / 2) 0 := by
      have hsq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 / 2) =
          fun z ↦ (2 : ℝ)⁻¹ • ⟪z, z⟫_ℝ := by
        ext z; rw [real_inner_self_eq_norm_sq, smul_eq_mul]; ring
      rw [hsq]
      exact (differentiableAt_id.inner ℝ differentiableAt_id).const_smul (2 : ℝ)⁻¹
    have hnorm : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) 0 := by
      have hsub : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) =
          fun z ↦ f z - ‖z‖ ^ 2 / 2 := by
        ext z; dsimp [f]; ring
      rw [hsub]
      exact hdiff.sub hquad
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hγ : DifferentiableAt ℝ (fun t : ℝ ↦ t • e₀) 0 :=
      differentiableAt_id.smul_const e₀
    have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
      have hfun : (fun t : ℝ ↦ |t|) = (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) ∘
          (fun t : ℝ ↦ t • e₀) := by
        ext t
        simp [Function.comp_apply, norm_smul, he₀]
      rw [hfun]
      have h0 : (0 : ℝ) • e₀ = 0 := zero_smul ℝ e₀
      exact (h0 ▸ hnorm).comp 0 hγ
    exact not_differentiableAt_abs_zero hcomp

/-- **Large-step non-contraction witness on `ℝ²`**: for the `1`-strongly convex, `1`-smooth
quadratic `f z = ‖z‖ ^ 2 / 2` minimized at `0`, taking step size `η = 3 > 2 / 1` from
`x = e₀` doubles the distance to the minimizer:
`‖metricProj Set.univ (x - 3 • x) - 0‖ = 2 * ‖x - 0‖ > ‖x - 0‖`. -/
theorem not_contraction_metricProj_gradStep_large_step_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    StrongConvexOn Set.univ 1 f ∧
      (∀ z, HasGradientAt f z z) ∧
      (∀ z y, f y ≤ f z + ⟪z, y - z⟫_ℝ + 1 / 2 * ‖y - z‖ ^ 2) ∧
      IsMinOn f Set.univ 0 ∧
      ‖metricProj Set.univ (x - (3 : ℝ) • x) - 0‖ = 2 * ‖x - 0‖ ∧
      ‖x - 0‖ < ‖metricProj Set.univ (x - (3 : ℝ) • x) - 0‖ := by
  intro f x
  have hx_norm : ‖x‖ = 1 := by simp [x]
  have hproj : metricProj Set.univ (x - (3 : ℝ) • x) = (-2 : ℝ) • x := by
    rw [metricProj_eq_self (mem_univ _)]
    module
  have hdist : ‖metricProj Set.univ (x - (3 : ℝ) • x) - 0‖ = 2 * ‖x - 0‖ := by
    rw [hproj, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, hdist, ?_⟩
  · rw [strongConvexOn_iff_convex]
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ f z - (1 : ℝ) / 2 * ‖z‖ ^ 2) =
        fun _ ↦ (0 : ℝ) := by
      ext z; dsimp [f]; ring
    rw [hfun]
    exact convexOn_const 0 convex_univ
  · intro z
    have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2)
        ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) z) z := by
      have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2) = fun w ↦ ⟪w, w⟫_ℝ := by
        ext w; exact (real_inner_self_eq_norm_sq w).symm
      rw [hfun]
      have h := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
      refine h.congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply, real_inner_comm, two_mul]
    have hhalf : HasFDerivAt f
        ((2 : ℝ)⁻¹ • ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) z)) z := by
      have hfun : f = fun w ↦ (2 : ℝ)⁻¹ • ‖w‖ ^ 2 := by
        ext w; dsimp [f]; ring
      rw [hfun]
      exact hsq.const_smul (2 : ℝ)⁻¹
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hhalf.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  · intro z y
    dsimp [f]
    have h := norm_sub_sq_real y z
    rw [real_inner_comm z y] at h
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  · intro y _
    dsimp [f]
    rw [norm_zero]
    norm_num
    positivity
  · rw [hdist, sub_zero, hx_norm]
    norm_num

end Witnesses

end Optimization
