module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Poisson-Squared Kernel and Stechkin Two-Point Inequality

This module proves the derivative-augmented Stechkin inequality for the kernel
$$g_2(a, u, \delta) = \frac{a}{a^2 + u^2} + \delta\frac{a^2 - u^2}{(a^2 + u^2)^2}
  = \mathrm{Re}\!\left(\frac{1}{a + i u} + \frac{\delta}{(a + i u)^2}\right).$$

Using an explicit elementary antiderivative, we establish the Poisson semigroup convolution
identity and differentiate under the integral sign via `(1 - δ ∂/∂δ)` to represent
`g2 (a + δ) u δ` as a positive-kernel convolution of `a / (a^2 + (u - v)^2)` against
`2 δ^3 / (π (δ^2 + v^2)^2)`. Integrating Stechkin's classical two-point inequality
(`σ₁ = (1 + √(1 + 4σ₀^2))/2`, `κ = 1/√5`) against this nonnegative kernel yields
`stechkin_g2_pair`.
-/

@[expose] public section

open Complex Real Filter Metric Set Topology MeasureTheory

namespace Nat.ExplicitPrimeAbundancy

/-- Derivative-augmented Poisson kernel
$g_2(a, u, \delta) = \frac{a}{a^2 + u^2} + \delta\frac{a^2 - u^2}{(a^2 + u^2)^2}
  = \mathrm{Re}\!\left(\frac{1}{a + i u} + \frac{\delta}{(a + i u)^2}\right)$. -/
noncomputable def g2 (a u δ : ℝ) : ℝ :=
  a / (a ^ 2 + u ^ 2) + δ * (a ^ 2 - u ^ 2) / (a ^ 2 + u ^ 2) ^ 2

/-- Definitional expansion of `g2`. -/
theorem g2_def (a u δ : ℝ) :
    g2 a u δ = a / (a ^ 2 + u ^ 2) + δ * (a ^ 2 - u ^ 2) / (a ^ 2 + u ^ 2) ^ 2 := rfl

/-- Evaluation of `g2` at `u = 0` for `a > 0`. -/
theorem g2_zero_eq {a δ : ℝ} (ha : 0 < a) : g2 a 0 δ = 1 / a + δ / a ^ 2 := by
  rw [g2_def]; simp only [sq, zero_mul, add_zero, sub_zero]; field_simp [ha.ne']

/-- Real part representation of `g2`. -/
theorem re_inv_add_delta_inv_sq_eq_g2 {a u δ : ℝ} (ha : 0 < a) :
    (((a : ℂ) + (u : ℂ) * I)⁻¹ + (δ : ℂ) * (((a : ℂ) + (u : ℂ) * I) ^ 2)⁻¹).re =
      g2 a u δ := by
  have _ := ha
  have hnsq : Complex.normSq ((a : ℂ) + (u : ℂ) * I) = a ^ 2 + u ^ 2 := by
    rw [Complex.normSq_apply]; simp [sq]
  have hre1 : (((a : ℂ) + (u : ℂ) * I)⁻¹).re = a / (a ^ 2 + u ^ 2) := by
    rw [Complex.inv_re, hnsq]; simp
  have hsq : ((a : ℂ) + (u : ℂ) * I) ^ 2 =
      ((a ^ 2 - u ^ 2 : ℝ) : ℂ) + ((2 * a * u : ℝ) : ℂ) * I := by
    rw [add_sq, mul_pow, Complex.I_sq]; push_cast; ring
  have hre2 : ((((a : ℂ) + (u : ℂ) * I) ^ 2)⁻¹).re = (a ^ 2 - u ^ 2) / (a ^ 2 + u ^ 2) ^ 2 := by
    rw [Complex.inv_re, map_pow, hnsq, hsq]
    simp [Complex.add_re, Complex.ofReal_re, -Complex.ofReal_pow]
  rw [add_re, hre1, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hre2, g2]
  ring

private lemma stechkin_real_pair {σ₀ β v : ℝ} (hσ₀ : 1 < σ₀) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let σ₁ := (1 + Real.sqrt (1 + 4 * σ₀ ^ 2)) / 2
    let κ := 1 / Real.sqrt 5
    κ * ((σ₁ - β) / ((σ₁ - β) ^ 2 + v ^ 2) +
          (σ₁ - 1 + β) / ((σ₁ - 1 + β) ^ 2 + v ^ 2)) ≤
      (σ₀ - β) / ((σ₀ - β) ^ 2 + v ^ 2) +
        (σ₀ - 1 + β) / ((σ₀ - 1 + β) ^ 2 + v ^ 2) := by
  intro σ₁ κ
  set S : ℝ := Real.sqrt (1 + 4 * σ₀ ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = 1 + 4 * σ₀ ^ 2 := Real.sq_sqrt (by positivity)
  have hσ₁_gt : σ₀ < σ₁ := by
    dsimp [σ₁]
    have hlt : 2 * σ₀ - 1 < S := by
      have : (2 * σ₀ - 1) ^ 2 < S ^ 2 := by rw [hS_sq]; nlinarith
      nlinarith
    linarith
  set x : ℝ := σ₀ - β
  set y : ℝ := σ₀ - 1 + β
  set x₁ : ℝ := σ₁ - β
  set y₁ : ℝ := σ₁ - 1 + β
  have hx : 0 < x := by dsimp [x]; linarith
  have hy : 0 < y := by dsimp [y]; linarith
  have hx₁ : 0 < x₁ := by dsimp [x₁]; linarith
  have hy₁ : 0 < y₁ := by dsimp [y₁]; linarith
  have hsum_id : ∀ a b : ℝ, 0 < a → 0 < b →
      a / (a ^ 2 + v ^ 2) + b / (b ^ 2 + v ^ 2) =
        (a + b) * (a * b + v ^ 2) / ((a ^ 2 + v ^ 2) * (b ^ 2 + v ^ 2)) := by
    intro a b ha hb
    have h1 : a ^ 2 + v ^ 2 ≠ 0 := by positivity
    have h2 : b ^ 2 + v ^ 2 ≠ 0 := by positivity
    field_simp [h1, h2]; ring
  rw [hsum_id x y hx hy, hsum_id x₁ y₁ hx₁ hy₁]
  have hsum_ge : κ * (x₁ + y₁) ≤ x + y := by
    have hxy : x + y = 2 * σ₀ - 1 := by dsimp [x, y]; ring
    have hx₁y₁ : x₁ + y₁ = S := by dsimp [x₁, y₁, σ₁]; ring
    rw [hxy, hx₁y₁]
    dsimp [κ]
    rw [one_div_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : S ^ 2 ≤ ((2 * σ₀ - 1) * Real.sqrt 5) ^ 2 := by
      rw [hS_sq, mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hprod_pos : 0 < (2 * σ₀ - 1) * Real.sqrt 5 := mul_pos (by linarith) h5pos
    nlinarith [hS_pos, hprod_pos]
  have hfrac_ge : (x₁ * y₁ + v ^ 2) / ((x₁ ^ 2 + v ^ 2) * (y₁ ^ 2 + v ^ 2)) ≤
      (x * y + v ^ 2) / ((x ^ 2 + v ^ 2) * (y ^ 2 + v ^ 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod_eq : x₁ * y₁ = σ₀ ^ 2 + β * (1 - β) := by
      have h1 : x₁ * y₁ = σ₁ ^ 2 - σ₁ + β * (1 - β) := by dsimp [x₁, y₁]; ring
      have h2 : 4 * (σ₁ ^ 2 - σ₁) = S ^ 2 - 1 := by dsimp [σ₁]; ring
      rw [hS_sq] at h2
      linarith
    have hxy_eq : x * y = σ₀ ^ 2 - σ₀ + β * (1 - β) := by dsimp [x, y]; ring
    have hdiff_prod : x₁ * y₁ - x * y = σ₀ := by linarith
    have hc_sq : (x - y) ^ 2 = 1 - 4 * β * (1 - β) := by dsimp [x, y]; ring
    have hsq_id : ∀ a b : ℝ, (a ^ 2 + v ^ 2) * (b ^ 2 + v ^ 2) =
        (a * b + v ^ 2) ^ 2 + (a - b) ^ 2 * v ^ 2 := fun a b ↦ by ring
    have hsame_diff : x₁ - y₁ = x - y := by dsimp [x, y, x₁, y₁]; ring
    rw [hsq_id x y, hsq_id x₁ y₁, hsame_diff]
    have hmid : 0 ≤ x₁ * y₁ + x * y - (x - y) ^ 2 := by
      rw [hprod_eq, hxy_eq, hc_sq]
      nlinarith
    have hfac : (x * y + v ^ 2) * ((x₁ * y₁ + v ^ 2) ^ 2 + (x - y) ^ 2 * v ^ 2) -
        (x₁ * y₁ + v ^ 2) * ((x * y + v ^ 2) ^ 2 + (x - y) ^ 2 * v ^ 2) =
        (x₁ * y₁ - x * y) * (v ^ 4 + (x₁ * y₁ + x * y - (x - y) ^ 2) * v ^ 2 +
          x * y * (x₁ * y₁)) := by ring
    have hpos_fac : 0 ≤ (x₁ * y₁ - x * y) * (v ^ 4 + (x₁ * y₁ + x * y - (x - y) ^ 2) * v ^ 2 +
        x * y * (x₁ * y₁)) := by
      have hv4 : 0 ≤ v ^ 4 := by positivity
      have hv2 : 0 ≤ (x₁ * y₁ + x * y - (x - y) ^ 2) * v ^ 2 := mul_nonneg hmid (sq_nonneg v)
      have hxy4 : 0 ≤ x * y * (x₁ * y₁) := by positivity
      nlinarith
    linarith
  calc κ * ((x₁ + y₁) * (x₁ * y₁ + v ^ 2) / ((x₁ ^ 2 + v ^ 2) * (y₁ ^ 2 + v ^ 2)))
      = (κ * (x₁ + y₁)) * ((x₁ * y₁ + v ^ 2) / ((x₁ ^ 2 + v ^ 2) * (y₁ ^ 2 + v ^ 2))) := by ring
    _ ≤ (x + y) * ((x * y + v ^ 2) / ((x ^ 2 + v ^ 2) * (y ^ 2 + v ^ 2))) :=
        mul_le_mul hsum_ge hfrac_ge (by positivity) (by positivity)
    _ = (x + y) * (x * y + v ^ 2) / ((x ^ 2 + v ^ 2) * (y ^ 2 + v ^ 2)) := by ring

private lemma integrable_inv_sq_add {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : ℝ ↦ (c ^ 2 + v ^ 2)⁻¹) := by
  have h1 : Integrable (fun v : ℝ ↦ (1 + (c⁻¹ * v) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')
  have h2 := h1.const_mul (c ^ 2)⁻¹
  refine h2.congr (.of_forall fun v ↦ ?_)
  have hden : c ^ 2 + v ^ 2 ≠ 0 := by positivity
  field_simp [hc.ne', hden]

private lemma integrable_poisson_prod {a δ u : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    Integrable (fun v : ℝ ↦
      (δ / (Real.pi * (δ ^ 2 + v ^ 2))) * (a / (a ^ 2 + (u - v) ^ 2))) := by
  refine ((integrable_inv_sq_add hδ).const_mul (δ / (Real.pi * a))).mono'
    (Continuous.aestronglyMeasurable ?_) (.of_forall fun v ↦ ?_)
  · exact (continuous_const.div (by fun_prop) fun v ↦ by positivity).mul
      (continuous_const.div (by fun_prop) fun v ↦ by positivity)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle : a / (a ^ 2 + (u - v) ^ 2) ≤ 1 / a := by
      rw [div_le_div_iff₀ (by positivity) ha]
      nlinarith [sq_nonneg (u - v)]
    calc (δ / (Real.pi * (δ ^ 2 + v ^ 2))) * (a / (a ^ 2 + (u - v) ^ 2))
        ≤ (δ / (Real.pi * (δ ^ 2 + v ^ 2))) * (1 / a) := by gcongr
      _ = δ / (Real.pi * a) * (δ ^ 2 + v ^ 2)⁻¹ := by
          have : δ ^ 2 + v ^ 2 ≠ 0 := by positivity
          field_simp [Real.pi_pos.ne', ha.ne', this]

private lemma tendsto_div_quad_atTop_one (a δ u : ℝ) :
    Tendsto (fun v : ℝ ↦ (a ^ 2 + (v - u) ^ 2) / (δ ^ 2 + v ^ 2)) atTop (𝓝 1) := by
  have heq : (fun v : ℝ ↦ (a ^ 2 + (v - u) ^ 2) / (δ ^ 2 + v ^ 2)) =ᶠ[atTop]
      fun v : ℝ ↦ (a ^ 2 / v ^ 2 + (1 - u / v) ^ 2) / (δ ^ 2 / v ^ 2 + 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv.ne'
    field_simp [hv.ne', hv2]
  rw [tendsto_congr' heq]
  have hinv : Tendsto (fun v : ℝ ↦ v⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinv2 : Tendsto (fun v : ℝ ↦ (v ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have h1 : Tendsto (fun v : ℝ ↦ a ^ 2 / v ^ 2 + (1 - u / v) ^ 2) atTop
      (𝓝 (a ^ 2 * 0 + (1 - u * 0) ^ 2)) := by
    simp_rw [div_eq_mul_inv]
    exact (hinv2.const_mul (a ^ 2)).add ((tendsto_const_nhds.sub (hinv.const_mul u)).pow 2)
  have h2 : Tendsto (fun v : ℝ ↦ δ ^ 2 / v ^ 2 + 1) atTop (𝓝 (δ ^ 2 * 0 + 1)) := by
    simp_rw [div_eq_mul_inv]
    exact (hinv2.const_mul (δ ^ 2)).add tendsto_const_nhds
  simpa [Pi.div_def] using h1.div h2 (by norm_num)

private lemma tendsto_div_quad_atBot_one (a δ u : ℝ) :
    Tendsto (fun v : ℝ ↦ (a ^ 2 + (v - u) ^ 2) / (δ ^ 2 + v ^ 2)) atBot (𝓝 1) := by
  have h := (tendsto_div_quad_atTop_one a δ (-u)).comp tendsto_neg_atBot_atTop
  refine h.congr fun v ↦ ?_
  dsimp only [Function.comp_apply]
  congr 1 <;> ring

private lemma integral_poisson_conv {a δ u : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∫ v : ℝ, (δ / (Real.pi * (δ ^ 2 + v ^ 2))) * (a / (a ^ 2 + (u - v) ^ 2)) =
      (a + δ) / ((a + δ) ^ 2 + u ^ 2) := by
  have hint := integrable_poisson_prod (u := u) ha hδ
  by_cases hD0 : (a - δ) ^ 2 + u ^ 2 = 0
  · have had : a = δ := by nlinarith [sq_nonneg (a - δ), sq_nonneg u]
    have hu0 : u = 0 := by nlinarith [sq_nonneg (a - δ), sq_nonneg u]
    subst had; subst hu0
    let F : ℝ → ℝ := fun v ↦
      (Real.pi)⁻¹ * (Real.arctan (v / a) / (2 * a) + v / (2 * (a ^ 2 + v ^ 2)))
    have hderiv : ∀ v : ℝ, HasDerivAt F
        ((a / (Real.pi * (a ^ 2 + v ^ 2))) * (a / (a ^ 2 + (0 - v) ^ 2))) v := by
      intro v
      have hden : a ^ 2 + v ^ 2 ≠ 0 := by positivity
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.arctan (x / a) / (2 * a))
          (1 / (2 * (a ^ 2 + v ^ 2))) v := by
        refine (((hasDerivAt_id' v).div_const a).arctan.div_const (2 * a)).congr_deriv ?_
        field_simp [ha.ne', hden]
      have h2 : HasDerivAt (fun x : ℝ ↦ x / (2 * (a ^ 2 + x ^ 2)))
          ((a ^ 2 - v ^ 2) / (2 * (a ^ 2 + v ^ 2) ^ 2)) v := by
        have hnum : HasDerivAt (fun x : ℝ ↦ x) 1 v := hasDerivAt_id' v
        have hd : HasDerivAt (fun x : ℝ ↦ 2 * (a ^ 2 + x ^ 2)) (4 * v) v :=
          (((hasDerivAt_pow 2 v).const_add (a ^ 2)).const_mul 2).congr_deriv (by ring)
        refine (hnum.div hd (by positivity)).congr_deriv ?_
        field_simp [hden]; ring
      refine ((h1.add h2).const_mul (Real.pi)⁻¹).congr_deriv ?_
      field_simp [Real.pi_pos.ne', hden]; ring
    have hdiv_top : Tendsto (fun v : ℝ ↦ v / (2 * (a ^ 2 + v ^ 2))) atTop (𝓝 0) := by
      have heq : (fun v : ℝ ↦ v / (2 * (a ^ 2 + v ^ 2))) =ᶠ[atTop]
          fun v : ℝ ↦ v⁻¹ / (2 * (a ^ 2 * (v ^ 2)⁻¹ + 1)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
        have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv.ne'
        field_simp [hv.ne', hv2]
      rw [tendsto_congr' heq]
      have hden : Tendsto (fun v : ℝ ↦ 2 * (a ^ 2 * (v ^ 2)⁻¹ + 1)) atTop
          (𝓝 (2 * (a ^ 2 * 0 + 1))) :=
        (((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul
          (a ^ 2)).add tendsto_const_nhds).const_mul 2
      simpa [Pi.div_def] using tendsto_inv_atTop_zero.div hden (by norm_num)
    have hdiv_bot : Tendsto (fun v : ℝ ↦ v / (2 * (a ^ 2 + v ^ 2))) atBot (𝓝 0) := by
      have h := (hdiv_top.comp tendsto_neg_atBot_atTop).neg
      simpa [neg_div] using h
    have harc_top : Tendsto (fun v : ℝ ↦ Real.arctan (v / a)) atTop (𝓝 (Real.pi / 2)) :=
      (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const ha)
    have harc_bot : Tendsto (fun v : ℝ ↦ Real.arctan (v / a)) atBot (𝓝 (-(Real.pi / 2))) :=
      (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atBot_div_const ha)
    have htop : Tendsto F atTop (𝓝 ((Real.pi)⁻¹ * ((Real.pi / 2) / (2 * a) + 0))) :=
      ((harc_top.div_const (2 * a)).add hdiv_top).const_mul _
    have hbot : Tendsto F atBot (𝓝 ((Real.pi)⁻¹ * (-(Real.pi / 2) / (2 * a) + 0))) :=
      ((harc_bot.div_const (2 * a)).add hdiv_bot).const_mul _
    rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]
    field_simp [Real.pi_pos.ne', ha.ne']
    ring
  · set P : ℝ := (a + δ) ^ 2 + u ^ 2
    set D : ℝ := (a - δ) ^ 2 + u ^ 2
    have hP : P ≠ 0 := by dsimp [P]; positivity
    have hD : D ≠ 0 := hD0
    let F : ℝ → ℝ := fun v ↦ (Real.pi * P * D)⁻¹ *
      (-(a * δ * u) * Real.log ((a ^ 2 + (v - u) ^ 2) / (δ ^ 2 + v ^ 2)) +
        a * (a ^ 2 - δ ^ 2 + u ^ 2) * Real.arctan (v / δ) +
        δ * (δ ^ 2 - a ^ 2 + u ^ 2) * Real.arctan ((v - u) / a))
    have hderiv : ∀ v : ℝ, HasDerivAt F
        ((δ / (Real.pi * (δ ^ 2 + v ^ 2))) * (a / (a ^ 2 + (u - v) ^ 2))) v := by
      intro v
      have h1pos : 0 < δ ^ 2 + v ^ 2 := by positivity
      have h2pos : 0 < a ^ 2 + (v - u) ^ 2 := by positivity
      have hlog : HasDerivAt (fun x : ℝ ↦ Real.log ((a ^ 2 + (x - u) ^ 2) / (δ ^ 2 + x ^ 2)))
          (2 * (v - u) / (a ^ 2 + (v - u) ^ 2) - 2 * v / (δ ^ 2 + v ^ 2)) v := by
        have hnum : HasDerivAt (fun x : ℝ ↦ a ^ 2 + (x - u) ^ 2) (2 * (v - u)) v :=
          ((((hasDerivAt_id' v).sub_const u).pow 2).const_add (a ^ 2)).congr_deriv (by ring)
        have hden : HasDerivAt (fun x : ℝ ↦ δ ^ 2 + x ^ 2) (2 * v) v :=
          ((hasDerivAt_pow 2 v).const_add (δ ^ 2)).congr_deriv (by ring)
        have hq : HasDerivAt (fun x : ℝ ↦ (a ^ 2 + (x - u) ^ 2) / (δ ^ 2 + x ^ 2))
            ((2 * (v - u) * (δ ^ 2 + v ^ 2) - (a ^ 2 + (v - u) ^ 2) * (2 * v)) /
              (δ ^ 2 + v ^ 2) ^ 2) v :=
          hnum.div hden h1pos.ne'
        refine (hq.log (_root_.div_pos h2pos h1pos).ne').congr_deriv ?_
        field_simp [h1pos.ne', h2pos.ne']
      have harc1 : HasDerivAt (fun x : ℝ ↦ Real.arctan (x / δ)) (δ / (δ ^ 2 + v ^ 2)) v := by
        refine ((hasDerivAt_id' v).div_const δ).arctan.congr_deriv ?_
        field_simp [hδ.ne', h1pos.ne']
      have harc2 : HasDerivAt (fun x : ℝ ↦ Real.arctan ((x - u) / a))
          (a / (a ^ 2 + (v - u) ^ 2)) v := by
        refine (((hasDerivAt_id' v).sub_const u).div_const a).arctan.congr_deriv ?_
        field_simp [ha.ne', h2pos.ne']
      have hcomb := (((hlog.const_mul (-(a * δ * u))).add
        (harc1.const_mul (a * (a ^ 2 - δ ^ 2 + u ^ 2)))).add
        (harc2.const_mul (δ * (δ ^ 2 - a ^ 2 + u ^ 2)))).const_mul (Real.pi * P * D)⁻¹
      refine hcomb.congr_deriv ?_
      have huv : (u - v) ^ 2 = (v - u) ^ 2 := by ring
      rw [huv]
      dsimp [P, D] at hP hD ⊢
      field_simp [Real.pi_pos.ne', h1pos.ne', h2pos.ne', hP, hD]
      ring
    have htop : Tendsto F atTop (𝓝 ((Real.pi * P * D)⁻¹ *
        (-(a * δ * u) * Real.log 1 + a * (a ^ 2 - δ ^ 2 + u ^ 2) * (Real.pi / 2) +
          δ * (δ ^ 2 - a ^ 2 + u ^ 2) * (Real.pi / 2)))) := by
      have hl : Tendsto (fun v : ℝ ↦ Real.log ((a ^ 2 + (v - u) ^ 2) / (δ ^ 2 + v ^ 2)))
          atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_div_quad_atTop_one a δ u)
      have h1 : Tendsto (fun v : ℝ ↦ Real.arctan (v / δ)) atTop (𝓝 (Real.pi / 2)) :=
        (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hδ)
      have h2 : Tendsto (fun v : ℝ ↦ Real.arctan ((v + -u) / a)) atTop (𝓝 (Real.pi / 2)) :=
        (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          ((tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const ha)
      have h2' : Tendsto (fun v : ℝ ↦ Real.arctan ((v - u) / a)) atTop (𝓝 (Real.pi / 2)) := by
        simpa [sub_eq_add_neg] using h2
      exact (((hl.const_mul _).add (h1.const_mul _)).add (h2'.const_mul _)).const_mul _
    have hbot : Tendsto F atBot (𝓝 ((Real.pi * P * D)⁻¹ *
        (-(a * δ * u) * Real.log 1 + a * (a ^ 2 - δ ^ 2 + u ^ 2) * (-(Real.pi / 2)) +
          δ * (δ ^ 2 - a ^ 2 + u ^ 2) * (-(Real.pi / 2))))) := by
      have hl : Tendsto (fun v : ℝ ↦ Real.log ((a ^ 2 + (v - u) ^ 2) / (δ ^ 2 + v ^ 2)))
          atBot (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_div_quad_atBot_one a δ u)
      have h1 : Tendsto (fun v : ℝ ↦ Real.arctan (v / δ)) atBot (𝓝 (-(Real.pi / 2))) :=
        (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atBot_div_const hδ)
      have h2 : Tendsto (fun v : ℝ ↦ Real.arctan ((v + -u) / a)) atBot (𝓝 (-(Real.pi / 2))) :=
        (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
          ((tendsto_id.atBot_add tendsto_const_nhds).atBot_div_const ha)
      have h2' : Tendsto (fun v : ℝ ↦ Real.arctan ((v - u) / a)) atBot (𝓝 (-(Real.pi / 2))) := by
        simpa [sub_eq_add_neg] using h2
      exact (((hl.const_mul _).add (h1.const_mul _)).add (h2'.const_mul _)).const_mul _
    rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop, Real.log_one]
    dsimp [P, D] at hP hD ⊢
    field_simp [Real.pi_pos.ne', hP, hD]
    ring

private lemma g2_eq_integral_poissonSq {a δ u : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    g2 (a + δ) u δ =
      ∫ v : ℝ, (2 * δ ^ 3 / (Real.pi * (δ ^ 2 + v ^ 2) ^ 2)) * (a / (a ^ 2 + (u - v) ^ 2)) := by
  let F : ℝ → ℝ → ℝ := fun x v ↦
    (x / (Real.pi * (x ^ 2 + v ^ 2))) * (a / (a ^ 2 + (u - v) ^ 2))
  let F' : ℝ → ℝ → ℝ := fun x v ↦
    ((v ^ 2 - x ^ 2) / (Real.pi * (x ^ 2 + v ^ 2) ^ 2)) * (a / (a ^ 2 + (u - v) ^ 2))
  let bound : ℝ → ℝ := fun v ↦ (Real.pi * a)⁻¹ * ((δ / 2) ^ 2 + v ^ 2)⁻¹
  have hs_nhds : Set.Ioo (δ / 2) (2 * δ) ∈ 𝓝 δ := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ x in 𝓝 δ, AEStronglyMeasurable (F x) volume := by
    filter_upwards [hs_nhds] with x hx
    exact ((continuous_const.div (by fun_prop) fun v ↦ by
        have : 0 < x := by linarith [hx.1]
        positivity).mul
      (continuous_const.div (by fun_prop) fun v ↦ by positivity)).aestronglyMeasurable
  have hF_int : Integrable (F δ) volume := integrable_poisson_prod ha hδ
  have hF'_meas : AEStronglyMeasurable (F' δ) volume :=
    ((((continuous_pow 2).sub continuous_const).div (by fun_prop) fun v ↦ by positivity).mul
      (continuous_const.div (by fun_prop) fun v ↦ by positivity)).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrable_inv_sq_add (by linarith : 0 < δ / 2)).const_mul _
  have hbound : ∀ᵐ v ∂volume, ∀ x ∈ Set.Ioo (δ / 2) (2 * δ), ‖F' x v‖ ≤ bound v := by
    refine .of_forall fun v x hx ↦ ?_
    have hx_pos : 0 < x := by linarith [hx.1]
    dsimp [F', bound]
    rw [abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < Real.pi * (x ^ 2 + v ^ 2) ^ 2),
      abs_of_pos (by positivity : 0 < a / (a ^ 2 + (u - v) ^ 2))]
    have hnum : |v ^ 2 - x ^ 2| ≤ x ^ 2 + v ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg v]
    have h1 : |v ^ 2 - x ^ 2| / (Real.pi * (x ^ 2 + v ^ 2) ^ 2) ≤
        (Real.pi)⁻¹ * ((δ / 2) ^ 2 + v ^ 2)⁻¹ := by
      have hsq : (δ / 2) ^ 2 + v ^ 2 ≤ x ^ 2 + v ^ 2 := by nlinarith [hx.1]
      calc |v ^ 2 - x ^ 2| / (Real.pi * (x ^ 2 + v ^ 2) ^ 2)
          ≤ (x ^ 2 + v ^ 2) / (Real.pi * (x ^ 2 + v ^ 2) ^ 2) := by gcongr
        _ = (Real.pi)⁻¹ * (x ^ 2 + v ^ 2)⁻¹ := by
            have : x ^ 2 + v ^ 2 ≠ 0 := by positivity
            field_simp [Real.pi_pos.ne', this]
        _ ≤ (Real.pi)⁻¹ * ((δ / 2) ^ 2 + v ^ 2)⁻¹ := by gcongr
    have h2 : a / (a ^ 2 + (u - v) ^ 2) ≤ a⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ ha]
      nlinarith [sq_nonneg (u - v)]
    calc |v ^ 2 - x ^ 2| / (Real.pi * (x ^ 2 + v ^ 2) ^ 2) * (a / (a ^ 2 + (u - v) ^ 2))
        ≤ ((Real.pi)⁻¹ * ((δ / 2) ^ 2 + v ^ 2)⁻¹) * a⁻¹ := by gcongr
      _ = (Real.pi * a)⁻¹ * ((δ / 2) ^ 2 + v ^ 2)⁻¹ := by ring
  have hdiff : ∀ᵐ v ∂volume, ∀ x ∈ Set.Ioo (δ / 2) (2 * δ), HasDerivAt (F · v) (F' x v) x := by
    refine .of_forall fun v x hx ↦ ?_
    have hx_pos : 0 < x := by linarith [hx.1]
    have hden : x ^ 2 + v ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun y : ℝ ↦ y / (Real.pi * (y ^ 2 + v ^ 2)))
        ((v ^ 2 - x ^ 2) / (Real.pi * (x ^ 2 + v ^ 2) ^ 2)) x := by
      have hd : HasDerivAt (fun y : ℝ ↦ Real.pi * (y ^ 2 + v ^ 2)) (Real.pi * (2 * x)) x :=
        (((hasDerivAt_pow 2 x).add_const (v ^ 2)).const_mul Real.pi).congr_deriv (by ring)
      refine ((hasDerivAt_id' x).div hd (by positivity)).congr_deriv ?_
      field_simp [Real.pi_pos.ne', hden]; ring
    exact h1.mul_const _
  obtain ⟨hF'_int, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    hF_meas hF_int hF'_meas hbound hbound_int hdiff
  have heq_nhds : (fun x : ℝ ↦ ∫ v : ℝ, F x v) =ᶠ[𝓝 δ]
      fun x : ℝ ↦ (a + x) / ((a + x) ^ 2 + u ^ 2) := by
    filter_upwards [hs_nhds] with x hx
    exact integral_poisson_conv ha (by linarith [hx.1])
  have hderiv_rhs : HasDerivAt (fun x : ℝ ↦ (a + x) / ((a + x) ^ 2 + u ^ 2))
      ((u ^ 2 - (a + δ) ^ 2) / ((a + δ) ^ 2 + u ^ 2) ^ 2) δ := by
    have hnum : HasDerivAt (fun x : ℝ ↦ a + x) 1 δ := (hasDerivAt_id' δ).const_add a
    have hden : HasDerivAt (fun x : ℝ ↦ (a + x) ^ 2 + u ^ 2) (2 * (a + δ)) δ :=
      ((hnum.pow 2).add_const (u ^ 2)).congr_deriv (by ring)
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    have : (a + δ) ^ 2 + u ^ 2 ≠ 0 := by positivity
    field_simp [this]; ring
  have hderiv_eq : (∫ v : ℝ, F' δ v) = (u ^ 2 - (a + δ) ^ 2) / ((a + δ) ^ 2 + u ^ 2) ^ 2 :=
    (hderiv_int.congr_of_eventuallyEq heq_nhds.symm).unique hderiv_rhs
  have hcomb : (∫ v : ℝ, F δ v) - δ * (∫ v : ℝ, F' δ v) =
      ∫ v : ℝ, (2 * δ ^ 3 / (Real.pi * (δ ^ 2 + v ^ 2) ^ 2)) * (a / (a ^ 2 + (u - v) ^ 2)) := by
    rw [← integral_const_mul, ← integral_sub hF_int (hF'_int.const_mul δ)]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp [F, F']
    have hden : δ ^ 2 + v ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_pos.ne', hden]
    ring
  rw [← hcomb, integral_poisson_conv ha hδ, hderiv_eq, g2]
  ring

private lemma integrable_poissonSq_prod {a δ u : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    Integrable (fun v : ℝ ↦
      (2 * δ ^ 3 / (Real.pi * (δ ^ 2 + v ^ 2) ^ 2)) * (a / (a ^ 2 + (u - v) ^ 2))) := by
  refine ((integrable_inv_sq_add hδ).const_mul (2 * δ / (Real.pi * a))).mono'
    (Continuous.aestronglyMeasurable ?_) (.of_forall fun v ↦ ?_)
  · exact (continuous_const.div (by fun_prop) fun v ↦ by positivity).mul
      (continuous_const.div (by fun_prop) fun v ↦ by positivity)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : δ ^ 2 / (δ ^ 2 + v ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    have h2 : a / (a ^ 2 + (u - v) ^ 2) ≤ 1 / a := by
      rw [div_le_div_iff₀ (by positivity) ha]; nlinarith [sq_nonneg (u - v)]
    have heq : 2 * δ ^ 3 / (Real.pi * (δ ^ 2 + v ^ 2) ^ 2) =
        (2 * δ / Real.pi) * (δ ^ 2 / (δ ^ 2 + v ^ 2)) * (δ ^ 2 + v ^ 2)⁻¹ := by
      have hden : δ ^ 2 + v ^ 2 ≠ 0 := by positivity
      field_simp [Real.pi_pos.ne', hden]
    rw [heq]
    calc (2 * δ / Real.pi) * (δ ^ 2 / (δ ^ 2 + v ^ 2)) * (δ ^ 2 + v ^ 2)⁻¹ *
            (a / (a ^ 2 + (u - v) ^ 2))
        ≤ (2 * δ / Real.pi) * 1 * (δ ^ 2 + v ^ 2)⁻¹ * (1 / a) := by gcongr
      _ = 2 * δ / (Real.pi * a) * (δ ^ 2 + v ^ 2)⁻¹ := by ring

/-- Derivative-augmented Stechkin two-point inequality for symmetric critical-strip pairs
`β` and `1 - β`. -/
theorem stechkin_g2_pair {σ₀ δ β u : ℝ} (hσ₀ : 1 < σ₀) (hδ : 0 < δ)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    let σ₁ := (1 + Real.sqrt (1 + 4 * σ₀ ^ 2)) / 2
    let κ := 1 / Real.sqrt 5
    κ * (g2 (σ₁ + δ - β) u δ + g2 (σ₁ + δ - 1 + β) u δ) ≤
      g2 (σ₀ + δ - β) u δ + g2 (σ₀ + δ - 1 + β) u δ := by
  intro σ₁ κ
  have hσ₁_gt : 1 < σ₁ := by
    dsimp [σ₁]
    have : 1 < Real.sqrt (1 + 4 * σ₀ ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith
    linarith
  have ha1 : 0 < σ₀ - β := by linarith
  have ha2 : 0 < σ₀ - 1 + β := by linarith
  have hb1 : 0 < σ₁ - β := by linarith
  have hb2 : 0 < σ₁ - 1 + β := by linarith
  have hrew : ∀ x : ℝ, x + δ - β = (x - β) + δ ∧ x + δ - 1 + β = (x - 1 + β) + δ :=
    fun x ↦ ⟨by ring, by ring⟩
  rw [(hrew σ₁).1, (hrew σ₁).2, (hrew σ₀).1, (hrew σ₀).2,
    g2_eq_integral_poissonSq hb1 hδ, g2_eq_integral_poissonSq hb2 hδ,
    g2_eq_integral_poissonSq ha1 hδ, g2_eq_integral_poissonSq ha2 hδ,
    ← integral_add (integrable_poissonSq_prod hb1 hδ) (integrable_poissonSq_prod hb2 hδ),
    ← integral_const_mul,
    ← integral_add (integrable_poissonSq_prod ha1 hδ) (integrable_poissonSq_prod ha2 hδ)]
  refine integral_mono (((integrable_poissonSq_prod hb1 hδ).add
    (integrable_poissonSq_prod hb2 hδ)).const_mul κ)
    ((integrable_poissonSq_prod ha1 hδ).add (integrable_poissonSq_prod ha2 hδ)) fun v ↦ ?_
  have hK : 0 ≤ 2 * δ ^ 3 / (Real.pi * (δ ^ 2 + v ^ 2) ^ 2) := by positivity
  have hst := stechkin_real_pair (v := u - v) hσ₀ hβ0 hβ1
  dsimp only at hst
  have hl : κ * (2 * δ ^ 3 / (Real.pi * (δ ^ 2 + v ^ 2) ^ 2) *
          ((σ₁ - β) / ((σ₁ - β) ^ 2 + (u - v) ^ 2)) +
        2 * δ ^ 3 / (Real.pi * (δ ^ 2 + v ^ 2) ^ 2) *
          ((σ₁ - 1 + β) / ((σ₁ - 1 + β) ^ 2 + (u - v) ^ 2))) =
      (2 * δ ^ 3 / (Real.pi * (δ ^ 2 + v ^ 2) ^ 2)) *
        (κ * ((σ₁ - β) / ((σ₁ - β) ^ 2 + (u - v) ^ 2) +
          (σ₁ - 1 + β) / ((σ₁ - 1 + β) ^ 2 + (u - v) ^ 2))) := by ring
  have hr : 2 * δ ^ 3 / (Real.pi * (δ ^ 2 + v ^ 2) ^ 2) *
          ((σ₀ - β) / ((σ₀ - β) ^ 2 + (u - v) ^ 2)) +
        2 * δ ^ 3 / (Real.pi * (δ ^ 2 + v ^ 2) ^ 2) *
          ((σ₀ - 1 + β) / ((σ₀ - 1 + β) ^ 2 + (u - v) ^ 2)) =
      (2 * δ ^ 3 / (Real.pi * (δ ^ 2 + v ^ 2) ^ 2)) *
        ((σ₀ - β) / ((σ₀ - β) ^ 2 + (u - v) ^ 2) +
          (σ₀ - 1 + β) / ((σ₀ - 1 + β) ^ 2 + (u - v) ^ 2)) := by ring
  rw [hl, hr]
  exact mul_le_mul_of_nonneg_left hst hK

end Nat.ExplicitPrimeAbundancy
