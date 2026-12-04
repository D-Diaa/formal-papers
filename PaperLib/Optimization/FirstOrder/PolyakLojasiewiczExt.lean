/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Compression.LayerSmooth
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.Holder

/-!
# The Polyak-Łojasiewicz Inequality and Quadratic Step-Size Descent

Reusable paper-independent theory covering the global Polyak-Łojasiewicz (PŁ) gradient-domination
condition, its connection with strong convexity, the inexact smooth descent step inequality,
quadratic-plus-linear step-size bounds, linear-plus-noise geometric recurrences, Hilbert-space
variance decompositions, and finite-average squared-norm convexity bounds:

- **Global PŁ condition (`Optimization.IsPolyakLojasiewicz`)**: `2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2`
  for all `x : E`, monotonicity in `μ` and `fStar`, critical-point optimality, and strong-convexity
  implication `StrongConvexOn univ τ f → IsPolyakLojasiewicz f g fStar τ`.
- **Inexact smooth descent and step-size algebra**:
  `Optimization.hasLipschitzGrad_inexact_step_le` (for `xNext = x - γ • u`,
  `f xNext ≤ f x - (γ / 2) * ‖g x‖ ^ 2 - (1 / (2 * γ) - L / 2) * ‖xNext - x‖ ^ 2 +
  (γ / 2) * ‖u - g x‖ ^ 2`), `Optimization.quad_plus_linear_le_one`, and
  `Optimization.linear_descent_add_const_le` / `Optimization.linear_descent_const_telescoping`.
- **Variance decompositions and finite-average bounds**:
  `Optimization.integral_norm_sub_sq_eq_add`, `Optimization.condExp_norm_sub_sq_eq_add`,
  `Optimization.norm_sum_sq_le_card_mul_sum_sq`, `Optimization.norm_avg_sq_le_avg_norm_sq`.
- **Witnesses**: `Optimization.isPolyakLojasiewicz_half_norm_sq`,
  `Optimization.not_isPolyakLojasiewicz_half_norm_sq_of_gt`,
  `Optimization.not_isPolyakLojasiewicz_pow_four`.

## Main declarations

* `Optimization.IsPolyakLojasiewicz`, `Optimization.isPolyakLojasiewicz_def`,
  `Optimization.isPolyakLojasiewicz_iff`, `Optimization.IsPolyakLojasiewicz.apply_le`,
  `Optimization.IsPolyakLojasiewicz.mono`, `Optimization.IsPolyakLojasiewicz.mono_inf`,
  `Optimization.IsPolyakLojasiewicz.eq_of_grad_eq_zero`,
  `Optimization.IsPolyakLojasiewicz.of_strongConvexOn`.
* `Optimization.hasLipschitzGrad_inexact_step_le`, `Optimization.quad_plus_linear_le_one`,
  `Optimization.inv_sqrt_add_le_min_inv_sqrt_inv`,
  `Optimization.min_inv_sqrt_inv_le_two_mul_inv_sqrt_add`,
  `Optimization.linear_descent_add_const_le`, `Optimization.linear_descent_const_telescoping`.
* `Optimization.integral_norm_sub_sq_eq_add`, `Optimization.condExp_norm_sub_sq_eq_add`,
  `Optimization.norm_sum_sq_le_card_mul_sum_sq`, `Optimization.norm_avg_sq_le_avg_norm_sq`.
* `Optimization.isPolyakLojasiewicz_half_norm_sq`,
  `Optimization.not_isPolyakLojasiewicz_half_norm_sq_of_gt`,
  `Optimization.not_isPolyakLojasiewicz_pow_four`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace MeasureTheory

namespace Optimization

/-! ### Global Polyak-Łojasiewicz condition -/

section PolyakLojasiewicz

/-- Global Polyak-Łojasiewicz (PŁ) condition: `(f, g)` satisfies the PŁ inequality with parameter
`μ` and target value `fStar` if `2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2` for every `x : E`. -/
@[expose] def IsPolyakLojasiewicz {E : Type*} [SeminormedAddCommGroup E]
    (f : E → ℝ) (g : E → E) (fStar μ : ℝ) : Prop :=
  ∀ x : E, 2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2

/-- Definitional unfolding of `Optimization.IsPolyakLojasiewicz`. -/
theorem isPolyakLojasiewicz_def {E : Type*} [SeminormedAddCommGroup E]
    (f : E → ℝ) (g : E → E) (fStar μ : ℝ) :
    IsPolyakLojasiewicz f g fStar μ = (∀ x : E, 2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2) := rfl

/-- Characterization of `Optimization.IsPolyakLojasiewicz` by the pointwise gradient-domination
inequality. -/
@[simp, grind =]
theorem isPolyakLojasiewicz_iff {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {g : E → E} {fStar μ : ℝ} :
    IsPolyakLojasiewicz f g fStar μ ↔ ∀ x : E, 2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2 := Iff.rfl

/-- Evaluating `Optimization.IsPolyakLojasiewicz` at a point `x : E`. -/
theorem IsPolyakLojasiewicz.apply_le {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {g : E → E} {fStar μ : ℝ}
    (h : IsPolyakLojasiewicz f g fStar μ) (x : E) :
    2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2 := h x

/-- Antitonicity of `Optimization.IsPolyakLojasiewicz` in `μ` when `fStar ≤ f x` everywhere. -/
theorem IsPolyakLojasiewicz.mono {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {g : E → E} {fStar μ μ' : ℝ}
    (h : IsPolyakLojasiewicz f g fStar μ) (hinf : ∀ x : E, fStar ≤ f x) (hμ : μ' ≤ μ) :
    IsPolyakLojasiewicz f g fStar μ' := fun x ↦ by
  have h1 : 2 * μ' * (f x - fStar) ≤ 2 * μ * (f x - fStar) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 (hinf x))
  exact h1.trans (h.apply_le x)

/-- Joint monotonicity of `Optimization.IsPolyakLojasiewicz` in `μ' ≤ μ` and `fStar ≤ fStar'`
when `0 ≤ μ'` and `fStar ≤ f x`. -/
theorem IsPolyakLojasiewicz.mono_inf {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {g : E → E} {fStar fStar' μ μ' : ℝ}
    (h : IsPolyakLojasiewicz f g fStar μ) (hμ' : 0 ≤ μ') (hμ : μ' ≤ μ)
    (hinf : ∀ x : E, fStar ≤ f x) (hf : fStar ≤ fStar') :
    IsPolyakLojasiewicz f g fStar' μ' := fun x ↦ by
  have h1 : 2 * μ' * (f x - fStar') ≤ 2 * μ' * (f x - fStar) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact h1.trans ((h.mono hinf hμ).apply_le x)

/-- At any stationary point `g x = 0`, a positive-parameter PŁ condition forces `f x = fStar`
when `fStar ≤ f x`. -/
theorem IsPolyakLojasiewicz.eq_of_grad_eq_zero {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {g : E → E} {fStar μ : ℝ}
    (h : IsPolyakLojasiewicz f g fStar μ) (hμ : 0 < μ) {x : E}
    (hinf : fStar ≤ f x) (hg : g x = 0) : f x = fStar := by
  have hle := h.apply_le x
  rw [hg, norm_zero, zero_pow two_ne_zero] at hle
  nlinarith

/-- Differentiable `τ`-strong convexity (`0 ≤ τ`) with greatest lower bound `fStar`
(`IsGLB (Set.range f) fStar`) implies the global PŁ condition with parameter `τ`. -/
theorem IsPolyakLojasiewicz.of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {τ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hτ : 0 ≤ τ) (hf : StrongConvexOn univ τ f)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hinf : IsGLB (Set.range f) fStar) :
    IsPolyakLojasiewicz f g fStar τ := by
  intro x
  rcases hτ.eq_or_lt with rfl | hτpos
  · simp [sq_nonneg (‖g x‖)]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε' : 0 < ε / (2 * τ) := by positivity
    have hnotlb : ¬ (fStar + ε / (2 * τ) ∈ lowerBounds (Set.range f)) := by
      intro hmem
      have hle := hinf.2 hmem
      linarith
    simp only [mem_lowerBounds, mem_range, forall_exists_index, forall_apply_eq_imp_iff,
      not_forall, not_le] at hnotlb
    obtain ⟨y, hy⟩ := hnotlb
    have htan := hf.add_inner_add_half_le_of_hasFDerivAt (hd x) y
    have hcomp : 0 ≤ (τ / 2) * ‖(y - x) + τ⁻¹ • g x‖ ^ 2 := by positivity
    have hexpand : ‖(y - x) + τ⁻¹ • g x‖ ^ 2 =
        ‖y - x‖ ^ 2 + 2 * ⟪y - x, τ⁻¹ • g x⟫_ℝ + ‖τ⁻¹ • g x‖ ^ 2 :=
      norm_add_sq_real (y - x) (τ⁻¹ • g x)
    have hinner : 2 * ⟪y - x, τ⁻¹ • g x⟫_ℝ = 2 * τ⁻¹ * ⟪g x, y - x⟫_ℝ := by
      rw [inner_smul_right, real_inner_comm (y - x) (g x)]
      ring
    have hnorm : ‖τ⁻¹ • g x‖ ^ 2 = (τ⁻¹) ^ 2 * ‖g x‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτpos.le), mul_pow]
    have hsq_bound : -(1 / (2 * τ) * ‖g x‖ ^ 2) ≤ ⟪g x, y - x⟫_ℝ + τ / 2 * ‖y - x‖ ^ 2 := by
      rw [hexpand, hinner, hnorm] at hcomp
      have hid : (τ / 2) * (‖y - x‖ ^ 2 + 2 * τ⁻¹ * ⟪g x, y - x⟫_ℝ + (τ⁻¹) ^ 2 * ‖g x‖ ^ 2) =
          ⟪g x, y - x⟫_ℝ + τ / 2 * ‖y - x‖ ^ 2 + 1 / (2 * τ) * ‖g x‖ ^ 2 := by
        field_simp [hτpos.ne']
        ring
      linarith
    have hfx : f x - fStar ≤ 1 / (2 * τ) * ‖g x‖ ^ 2 + ε / (2 * τ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hfx (by positivity : 0 ≤ 2 * τ)
    have hid2 : 2 * τ * (1 / (2 * τ) * ‖g x‖ ^ 2 + ε / (2 * τ)) = ‖g x‖ ^ 2 + ε := by
      field_simp [hτpos.ne']
    linarith

end PolyakLojasiewicz

/-! ### Inexact smooth descent and step-size inequalities -/

section DescentAndStep

/-- **Inexact PAGE descent step**: if `f` has `L`-Lipschitz gradient `g` on a real inner product
space, then for any `x, u : E` and `γ > 0`, `xNext := x - γ • u` satisfies
`f xNext ≤ f x - (γ / 2) * ‖g x‖ ^ 2 - (1 / (2 * γ) - L / 2) * ‖xNext - x‖ ^ 2 +
  (γ / 2) * ‖u - g x‖ ^ 2`. -/
theorem hasLipschitzGrad_inexact_step_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L γ : ℝ} {f : E → ℝ} {g : E → E}
    (hf : TauCeti.HasLipschitzGrad L f g) (hγ : 0 < γ) (x u : E) :
    let xNext : E := x - γ • u
    f xNext ≤ f x - (γ / 2) * ‖g x‖ ^ 2 -
      (1 / (2 * γ) - L / 2) * ‖xNext - x‖ ^ 2 + (γ / 2) * ‖u - g x‖ ^ 2 := by
  dsimp only
  have hsmooth := hf.apply_le_add_inner_add_div_norm_sq x (x - γ • u)
  have hid := inner_add_half_norm_sq_step_eq x u (g x) hγ.ne' L
  dsimp only at hid
  linarith

/-- **Quadratic-plus-linear step-size bound**: if `0 ≤ a`, `0 < b`, and `0 ≤ γ ≤ (√a + b)⁻¹`,
then `a * γ ^ 2 + b * γ ≤ 1`. -/
theorem quad_plus_linear_le_one {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hγ₀ : 0 ≤ γ)
    (hγ : γ ≤ (Real.sqrt a + b)⁻¹) :
    a * γ ^ 2 + b * γ ≤ 1 := by
  have hden : 0 < Real.sqrt a + b := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg a) hb
  have hprod : γ * (Real.sqrt a + b) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hγ hden.le
    simpa [inv_mul_cancel₀ hden.ne'] using hmul
  have hb_le : 0 ≤ 1 - b * γ := by nlinarith [Real.sqrt_nonneg a]
  have hb_le_one : 1 - b * γ ≤ 1 := by nlinarith
  have hsqa : Real.sqrt a * γ ≤ 1 - b * γ := by linarith
  have hsq : (Real.sqrt a * γ) ^ 2 ≤ (1 - b * γ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg a) hγ₀) hsqa 2
  have ha_eq : (Real.sqrt a * γ) ^ 2 = a * γ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ha]
  have hquad : (1 - b * γ) ^ 2 ≤ 1 - b * γ := by nlinarith
  linarith

/-- Lower comparison `(√a + b)⁻¹ ≤ min (Real.sqrt a)⁻¹ b⁻¹` for `0 < a` and `0 < b`. -/
theorem inv_sqrt_add_le_min_inv_sqrt_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt a + b)⁻¹ ≤ min (Real.sqrt a)⁻¹ b⁻¹ := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  refine le_min ?_ ?_
  · exact inv_anti₀ hsa (by linarith)
  · exact inv_anti₀ hb (by linarith)

/-- Upper comparison `min (Real.sqrt a)⁻¹ b⁻¹ ≤ 2 * (√a + b)⁻¹` for `0 < a` and `0 < b`. -/
theorem min_inv_sqrt_inv_le_two_mul_inv_sqrt_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min (Real.sqrt a)⁻¹ b⁻¹ ≤ 2 * (Real.sqrt a + b)⁻¹ := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsum : 0 < Real.sqrt a + b := by linarith
  rcases le_total (Real.sqrt a) b with h | h
  · have hmin : min (Real.sqrt a)⁻¹ b⁻¹ = b⁻¹ := min_eq_right (inv_anti₀ hsa h)
    rw [hmin, le_mul_inv_iff₀ hsum, inv_mul_le_iff₀ hb]
    linarith
  · have hmin : min (Real.sqrt a)⁻¹ b⁻¹ = (Real.sqrt a)⁻¹ := min_eq_left (inv_anti₀ hb h)
    rw [hmin, le_mul_inv_iff₀ hsum, inv_mul_le_iff₀ hsa]
    linarith

/-- Unrolling a linear-plus-noise scalar recurrence `Δ (t + 1) ≤ (1 - α) * Δ t + β` for
`α ≤ 1`: `Δ T ≤ (1 - α) ^ T * Δ 0 + β * ∑ t ∈ Finset.range T, (1 - α) ^ t`. -/
theorem linear_descent_add_const_le {α β : ℝ} (hα₁ : α ≤ 1)
    {Δ : ℕ → ℝ} (hstep : ∀ t : ℕ, Δ (t + 1) ≤ (1 - α) * Δ t + β) (T : ℕ) :
    Δ T ≤ (1 - α) ^ T * Δ 0 + β * ∑ t ∈ Finset.range T, (1 - α) ^ t := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα₁
  induction T with
  | zero => simp
  | succ T ih =>
    have hrec := hstep T
    have hmul := mul_le_mul_of_nonneg_left ih h1α
    rw [Finset.sum_range_succ']
    have hpow0 : (1 - α) ^ 0 = 1 := pow_zero (1 - α)
    have hmul_sum :
        (1 - α) * ∑ t ∈ Finset.range T, (1 - α) ^ t =
          ∑ t ∈ Finset.range T, (1 - α) ^ (t + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [pow_succ']
    have h_eq :
        (1 - α) * ((1 - α) ^ T * Δ 0 + β * ∑ t ∈ Finset.range T, (1 - α) ^ t) + β =
          (1 - α) ^ (T + 1) * Δ 0 +
            β * (∑ k ∈ Finset.range T, (1 - α) ^ (k + 1) + (1 - α) ^ 0) := by
      rw [pow_succ', hpow0, mul_add, ← mul_assoc (1 - α) ((1 - α) ^ T) (Δ 0),
        mul_comm (1 - α) ((1 - α) ^ T), mul_left_comm (1 - α) β, hmul_sum]
      ring
    linarith

/-- Asymptotic geometric bound for `Δ (t + 1) ≤ (1 - α) * Δ t + β` when `0 < α ≤ 1` and
`0 ≤ β`: `Δ T ≤ (1 - α) ^ T * Δ 0 + β / α`. -/
theorem linear_descent_const_telescoping {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hβ : 0 ≤ β) {Δ : ℕ → ℝ} (hstep : ∀ t : ℕ, Δ (t + 1) ≤ (1 - α) * Δ t + β) (T : ℕ) :
    Δ T ≤ (1 - α) ^ T * Δ 0 + β / α := by
  have h1 := linear_descent_add_const_le hα₁ hstep T
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα₁
  have hgeom : (∑ t ∈ Finset.range T, (1 - α) ^ t) * α = 1 - (1 - α) ^ T := by
    have h := geom_sum_mul (1 - α) T
    have hneg : (∑ i ∈ Finset.range T, (1 - α) ^ i) * (1 - α - 1) =
        -((∑ i ∈ Finset.range T, (1 - α) ^ i) * α) := by ring
    rw [hneg] at h
    linarith
  have hsum_le : ∑ t ∈ Finset.range T, (1 - α) ^ t ≤ 1 / α := by
    rw [le_div_iff₀ hα₀, hgeom]
    linarith [pow_nonneg h1α T]
  have hmul := mul_le_mul_of_nonneg_left hsum_le hβ
  have hdiv : β * (1 / α) = β / α := by ring
  linarith

end DescentAndStep

/-! ### Hilbert variance decompositions and finite-average bounds -/

section VarianceAndAverages

/-- **Unconditional Hilbert variance decomposition**: for any `X ∈ L²(ℙ; H)` on a probability space
and any constant `c : H`, `∫ ω, ‖X ω - c‖ ^ 2 ∂ℙ = ∫ ω, ‖X ω - ∫ η, X η ∂ℙ‖ ^ 2 ∂ℙ +
‖(∫ ω, X ω ∂ℙ) - c‖ ^ 2`. -/
theorem integral_norm_sub_sq_eq_add {Ω H : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Ω → H} (hX : MemLp X 2 ℙ) (c : H) :
    ∫ ω, ‖X ω - c‖ ^ 2 ∂ℙ =
      ∫ ω, ‖X ω - ∫ η, X η ∂ℙ‖ ^ 2 ∂ℙ + ‖(∫ ω, X ω ∂ℙ) - c‖ ^ 2 := by
  set m : H := ∫ η, X η ∂ℙ
  have hX_int : Integrable X ℙ := hX.integrable one_le_two
  have hXm_mem : MemLp (fun ω ↦ X ω - m) 2 ℙ := hX.sub (memLp_const m)
  have hXm_int : Integrable (fun ω ↦ X ω - m) ℙ := hX_int.sub (integrable_const m)
  have h_expand : ∀ ω : Ω, ‖X ω - c‖ ^ 2 =
      ‖X ω - m‖ ^ 2 + 2 * ⟪X ω - m, m - c⟫_ℝ + ‖m - c‖ ^ 2 := fun ω ↦ by
    have h := norm_add_sq_real (X ω - m) (m - c)
    rwa [sub_add_sub_cancel] at h
  have hint1 : Integrable (fun ω ↦ ‖X ω - m‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hXm_mem.aestronglyMeasurable).1 hXm_mem
  have hint2 : Integrable (fun ω ↦ 2 * ⟪X ω - m, m - c⟫_ℝ) ℙ :=
    ((hXm_int.inner_const (m - c)).const_mul 2)
  have hint3 : Integrable (fun _ : Ω ↦ ‖m - c‖ ^ 2) ℙ := integrable_const _
  have hinner0 : ∫ ω, ⟪X ω - m, m - c⟫_ℝ ∂ℙ = 0 := by
    have heq : (fun ω ↦ ⟪X ω - m, m - c⟫_ℝ) = fun ω ↦ ⟪m - c, X ω - m⟫_ℝ :=
      funext fun ω ↦ real_inner_comm (m - c) (X ω - m)
    rw [heq, integral_inner hXm_int (m - c), integral_sub hX_int (integrable_const m),
      integral_const, probReal_univ, one_smul, sub_self, inner_zero_right]
  simp_rw [h_expand]
  rw [integral_add (f := fun ω ↦ ‖X ω - m‖ ^ 2 + 2 * ⟪X ω - m, m - c⟫_ℝ)
      (g := fun _ ↦ ‖m - c‖ ^ 2) (hint1.add hint2) hint3,
    integral_add hint1 hint2, integral_const_mul, hinner0, mul_zero, add_zero,
    integral_const, probReal_univ, one_smul]

/-- **Conditional Hilbert variance decomposition**: for `X, C ∈ L²(ℙ; H)` with `C`
`𝒢`-strongly measurable (`𝒢 ≤ mΩ`),
`ℙ[fun ω ↦ ‖X ω - C ω‖ ^ 2 | 𝒢] =ᵐ[ℙ]
  fun ω ↦ ℙ[fun η ↦ ‖X η - ℙ[X | 𝒢] η‖ ^ 2 | 𝒢] ω + ‖ℙ[X | 𝒢] ω - C ω‖ ^ 2`. -/
theorem condExp_norm_sub_sq_eq_add {Ω H : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} (h𝒢 : 𝒢 ≤ mΩ) [IsProbabilityMeasure ℙ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X C : Ω → H} (hX : MemLp X 2 ℙ) (hC_sm : StronglyMeasurable[𝒢] C) (hC : MemLp C 2 ℙ) :
    ℙ[fun ω ↦ ‖X ω - C ω‖ ^ 2 | 𝒢] =ᵐ[ℙ]
      fun ω ↦ ℙ[fun η ↦ ‖X η - ℙ[X | 𝒢] η‖ ^ 2 | 𝒢] ω + ‖ℙ[X | 𝒢] ω - C ω‖ ^ 2 := by
  have hce_mem : MemLp (ℙ[X | 𝒢]) 2 ℙ := hX.condExp one_le_two
  have hce_sm : StronglyMeasurable[𝒢] (ℙ[X | 𝒢]) := stronglyMeasurable_condExp
  have hXm_mem : MemLp (fun ω ↦ X ω - ℙ[X | 𝒢] ω) 2 ℙ := hX.sub hce_mem
  have hmC_mem : MemLp (fun ω ↦ ℙ[X | 𝒢] ω - C ω) 2 ℙ := hce_mem.sub hC
  have hmC_sm : StronglyMeasurable[𝒢] (fun ω ↦ ℙ[X | 𝒢] ω - C ω) := hce_sm.sub hC_sm
  have hint1 : Integrable (fun ω ↦ ‖X ω - ℙ[X | 𝒢] ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hXm_mem.aestronglyMeasurable).1 hXm_mem
  have hint2 : Integrable (fun ω ↦ 2 * ⟪X ω - ℙ[X | 𝒢] ω, ℙ[X | 𝒢] ω - C ω⟫_ℝ) ℙ :=
    (memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hXm_mem hmC_mem)).const_mul 2
  have hint3 : Integrable (fun ω ↦ ‖ℙ[X | 𝒢] ω - C ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hmC_mem.aestronglyMeasurable).1 hmC_mem
  have h_expand : (fun ω ↦ ‖X ω - C ω‖ ^ 2) =
      (fun ω ↦ ‖X ω - ℙ[X | 𝒢] ω‖ ^ 2) +
        (fun ω ↦ 2 * ⟪X ω - ℙ[X | 𝒢] ω, ℙ[X | 𝒢] ω - C ω⟫_ℝ) +
        (fun ω ↦ ‖ℙ[X | 𝒢] ω - C ω‖ ^ 2) := by
    funext ω
    have h := norm_add_sq_real (X ω - ℙ[X | 𝒢] ω) (ℙ[X | 𝒢] ω - C ω)
    rwa [sub_add_sub_cancel] at h
  have hinner_pull :
      ℙ[fun ω ↦ ⟪X ω - ℙ[X | 𝒢] ω, ℙ[X | 𝒢] ω - C ω⟫_ℝ | 𝒢] =ᵐ[ℙ]
        fun ω ↦ ⟪ℙ[fun η ↦ X η - ℙ[X | 𝒢] η | 𝒢] ω, ℙ[X | 𝒢] ω - C ω⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_right (B := innerSL ℝ) hmC_sm
      (memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hXm_mem hmC_mem))
      (hXm_mem.integrable one_le_two)
  have hce_zero : ℙ[fun η ↦ X η - ℙ[X | 𝒢] η | 𝒢] =ᵐ[ℙ] 0 := by
    have hsub := condExp_sub (f := X) (g := ℙ[X | 𝒢])
      (hX.integrable one_le_two) (hce_mem.integrable one_le_two) 𝒢
    have hid : ℙ[ℙ[X | 𝒢] | 𝒢] = ℙ[X | 𝒢] :=
      condExp_of_stronglyMeasurable h𝒢 hce_sm (hce_mem.integrable one_le_two)
    have hpi : (fun η ↦ X η - ℙ[X | 𝒢] η) = X - ℙ[X | 𝒢] := rfl
    rw [hpi]
    filter_upwards [hsub] with ω hω
    simpa [hid] using hω
  have hcross : ℙ[fun ω ↦ 2 * ⟪X ω - ℙ[X | 𝒢] ω, ℙ[X | 𝒢] ω - C ω⟫_ℝ | 𝒢] =ᵐ[ℙ] 0 := by
    have hsm :
        ℙ[fun ω ↦ 2 * ⟪X ω - ℙ[X | 𝒢] ω, ℙ[X | 𝒢] ω - C ω⟫_ℝ | 𝒢] =ᵐ[ℙ]
          (2 : ℝ) • ℙ[fun ω ↦ ⟪X ω - ℙ[X | 𝒢] ω, ℙ[X | 𝒢] ω - C ω⟫_ℝ | 𝒢] :=
      condExp_smul (2 : ℝ) (fun ω ↦ ⟪X ω - ℙ[X | 𝒢] ω, ℙ[X | 𝒢] ω - C ω⟫_ℝ) 𝒢
    filter_upwards [hsm, hinner_pull, hce_zero] with ω h1 h2 h3
    simp [h1, h2, h3]
  have hmC_fix : ℙ[fun ω ↦ ‖ℙ[X | 𝒢] ω - C ω‖ ^ 2 | 𝒢] =
      fun ω ↦ ‖ℙ[X | 𝒢] ω - C ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable h𝒢 (hmC_sm.norm.pow 2) hint3
  rw [h_expand]
  filter_upwards [condExp_add (hint1.add hint2) hint3 𝒢, condExp_add hint1 hint2 𝒢, hcross] with
    ω h1 h2 h3
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, hmC_fix]
  simp

/-- Finite sum squared-norm bound: `‖∑ i ∈ s, u i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖u i‖ ^ 2`. -/
theorem norm_sum_sq_le_card_mul_sum_sq {ι E : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) (u : ι → E) :
    ‖∑ i ∈ s, u i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖u i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, u i‖ ^ 2 ≤ (∑ i ∈ s, ‖u i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s u) 2
  exact htri.trans (sq_sum_le_card_mul_sum_sq)

/-- Finite average squared-norm convexity bound: for nonempty `s : Finset ι`,
`‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, u i‖ ^ 2 ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖u i‖ ^ 2`. -/
theorem norm_avg_sq_le_avg_norm_sq {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} (hs : s.Nonempty) (u : ι → E) :
    ‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, u i‖ ^ 2 ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖u i‖ ^ 2 := by
  have hc_pos : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc_pos.le), mul_pow]
  have h := mul_le_mul_of_nonneg_left (norm_sum_sq_le_card_mul_sum_sq s u)
    (sq_nonneg (s.card : ℝ)⁻¹)
  have hcancel : (s.card : ℝ)⁻¹ ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, ‖u i‖ ^ 2) =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖u i‖ ^ 2 := by
    field_simp [hc_pos.ne']
  linarith

end VarianceAndAverages

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Positive witness: `f x = (1 / 2) * ‖x‖ ^ 2` with gradient `id` satisfies
`IsPolyakLojasiewicz f id 0 1` on every real seminormed additive commutative group. -/
theorem isPolyakLojasiewicz_half_norm_sq {E : Type*} [SeminormedAddCommGroup E] :
    IsPolyakLojasiewicz (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) id 0 1 := fun x ↦ by
  simp

/-- Sharpness witness: on any nontrivial real normed group, `f x = (1 / 2) * ‖x‖ ^ 2`
with gradient `id` fails `IsPolyakLojasiewicz f id 0 μ` whenever `1 < μ`. -/
theorem not_isPolyakLojasiewicz_half_norm_sq_of_gt {E : Type*} [NormedAddCommGroup E]
    [Nontrivial E] {μ : ℝ} (hμ : 1 < μ) :
    ¬ IsPolyakLojasiewicz (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) id 0 μ := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hle := h.apply_le v
  have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  simp only [sub_zero, id_eq] at hle
  nlinarith

/-- Non-PŁ witness: on any nontrivial real inner product space, `f x = ‖x‖ ^ 4` with gradient
`g x = (4 * ‖x‖ ^ 2) • x` fails `IsPolyakLojasiewicz f g 0 μ` for every `μ > 0`. -/
theorem not_isPolyakLojasiewicz_pow_four {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {μ : ℝ} (hμ : 0 < μ) :
    ¬ IsPolyakLojasiewicz (fun x : E ↦ ‖x‖ ^ 4)
      (fun x : E ↦ (4 * ‖x‖ ^ 2) • x) 0 μ := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  let t : ℝ := Real.sqrt (μ / (16 * ‖v‖ ^ 2))
  have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht_sq : t ^ 2 = μ / (16 * ‖v‖ ^ 2) := Real.sq_sqrt (by positivity)
  let x : E := t • v
  have hle := h.apply_le x
  have hx_norm_sq : ‖x‖ ^ 2 = μ / 16 := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, ht_sq]
    field_simp [hv_pos.ne']
  have hx4 : ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
  have hg_sq : ‖(4 * ‖x‖ ^ 2) • x‖ ^ 2 = 16 * (‖x‖ ^ 2) ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    ring
  simp only [sub_zero] at hle
  rw [hx4, hg_sq, hx_norm_sq] at hle
  have hcontra : 2 * μ * (μ / 16) ^ 2 > 16 * (μ / 16) ^ 3 := by
    have hdiff : 2 * μ * (μ / 16) ^ 2 - 16 * (μ / 16) ^ 3 = μ ^ 3 / 256 := by ring
    linarith [show (0 : ℝ) < μ ^ 3 / 256 by positivity]
  linarith

end Witnesses

end Optimization

end
