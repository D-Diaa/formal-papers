/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.BallSmoothing

import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Biased Spherical Zeroth-Order Oracles

Second-moment variance and inner-product bias bounds for two-point spherical zeroth-order gradient
estimators `zerothOrderOracle μ fδ x` driven by an additive `δ`-inexact zeroth-order oracle
`IsDeltaInexactOracle δ f fδ` of an `L`-smooth function `f` on a finite-dimensional real inner
product space `E`.

## Main declarations

* `PaperLib.Optimization.IsDeltaInexactOracle`, `PaperLib.Optimization.isDeltaInexactOracle_def`,
  `PaperLib.Optimization.isDeltaInexactOracle_iff`: bounded-error zeroth-order evaluation predicate
  `∀ x, |fδ x - f x| ≤ δ`, with nonnegativity, symmetry, monotonicity, pointwise sandwich bounds,
  and inhabited / falsifying witnesses.
* `PaperLib.Optimization.integral_inner_sq_uniformSphereMeasure`: isotropic spherical second moment
  `∫ s, ⟪u, s⟫ ^ 2 ∂uniformSphereMeasure E = ‖u‖ ^ 2 / finrank ℝ E`.
* `PaperLib.Optimization.sq_sub_le_of_hasLipschitzGrad_of_isDeltaInexactOracle`: pointwise
  finite-difference square bound for `δ`-inexact evaluations of an `L`-smooth function.
* `PaperLib.Optimization.integrable_zerothOrderOracle`,
  `PaperLib.Optimization.integrable_norm_zerothOrderOracle_sq`: Bochner integrability of
  `zerothOrderOracle μ fδ x` and its squared norm for measurable `fδ`.
* `PaperLib.Optimization.integral_norm_zerothOrderOracle_sq_le`: explicit second-moment bound
  `d ^ 2 * μ ^ 2 * L ^ 2 + 4 * d * ‖g x‖ ^ 2 + 8 * δ ^ 2 * d ^ 2 / μ ^ 2`.
* `PaperLib.Optimization.norm_integral_zerothOrderOracle_sub_ballSmoothGrad_le`,
  `PaperLib.Optimization.neg_integral_inner_zerothOrderOracle_le`: expectation bias norm bound
  `δ * d / μ` and directional inner-product perturbation bound for measurable `δ`-inexact oracles.
-/

public section

noncomputable section

open MeasureTheory Metric Module ProbabilityTheory Set TauCeti
open scoped RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### `δ`-inexact zeroth-order oracle predicate -/

section Predicates

variable {E : Type*}

/-- Additive `δ`-inexact zeroth-order oracle condition `∀ x, |fδ x - f x| ≤ δ`. -/
@[expose] def IsDeltaInexactOracle (δ : ℝ) (f fδ : E → ℝ) : Prop :=
  ∀ x : E, |fδ x - f x| ≤ δ

/-- Defining condition for `PaperLib.Optimization.IsDeltaInexactOracle`. -/
theorem isDeltaInexactOracle_def (δ : ℝ) (f fδ : E → ℝ) :
    IsDeltaInexactOracle δ f fδ = ∀ x : E, |fδ x - f x| ≤ δ := rfl

/-- Characterization of `PaperLib.Optimization.IsDeltaInexactOracle` as the uniform pointwise
error bound `|fδ x - f x| ≤ δ`. -/
@[grind =]
theorem isDeltaInexactOracle_iff {δ : ℝ} {f fδ : E → ℝ} :
    IsDeltaInexactOracle δ f fδ ↔ ∀ x : E, |fδ x - f x| ≤ δ := Iff.rfl

namespace IsDeltaInexactOracle

/-- When `E` is nonempty, any `δ`-inexact oracle satisfies `0 ≤ δ`. -/
theorem nonneg [Nonempty E] {δ : ℝ} {f fδ : E → ℝ} (h : IsDeltaInexactOracle δ f fδ) : 0 ≤ δ :=
  let ⟨x⟩ := ‹Nonempty E›
  (abs_nonneg _).trans (h x)

/-- Symmetry of `IsDeltaInexactOracle`: if `fδ` is `δ`-inexact for `f`, then `f` is `δ`-inexact
for `fδ`. -/
theorem symm {δ : ℝ} {f fδ : E → ℝ} (h : IsDeltaInexactOracle δ f fδ) :
    IsDeltaInexactOracle δ fδ f := fun x ↦ by
  rw [abs_sub_comm]
  exact h x

/-- Triangle inequality for `IsDeltaInexactOracle`: composing a `δ₁`-inexact and a `δ₂`-inexact
oracle yields a `(δ₁ + δ₂)`-inexact oracle. -/
theorem trans {δ₁ δ₂ : ℝ} {f g h : E → ℝ} (h₁ : IsDeltaInexactOracle δ₁ f g)
    (h₂ : IsDeltaInexactOracle δ₂ g h) : IsDeltaInexactOracle (δ₁ + δ₂) f h := fun x ↦ by
  have htri : |h x - f x| ≤ |h x - g x| + |g x - f x| := by
    simpa [sub_add_sub_cancel] using abs_add_le (h x - g x) (g x - f x)
  linarith [h₁ x, h₂ x]

/-- Negating both functions preserves the `δ`-inexact oracle condition. -/
theorem neg {δ : ℝ} {f fδ : E → ℝ} (h : IsDeltaInexactOracle δ f fδ) :
    IsDeltaInexactOracle δ (-f) (-fδ) := fun x ↦ by
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
  exact h x

/-- Monotonicity of `IsDeltaInexactOracle` in `δ ≤ δ'`. -/
theorem mono {δ δ' : ℝ} {f fδ : E → ℝ} (h : IsDeltaInexactOracle δ f fδ) (hle : δ ≤ δ') :
    IsDeltaInexactOracle δ' f fδ := fun x ↦ (h x).trans hle

/-- Pointwise upper bound `fδ x ≤ f x + δ`. -/
theorem le_add {δ : ℝ} {f fδ : E → ℝ} (h : IsDeltaInexactOracle δ f fδ) (x : E) :
    fδ x ≤ f x + δ := by
  linarith [(abs_le.1 (h x)).2]

/-- Pointwise lower bound `f x - δ ≤ fδ x`. -/
theorem sub_le {δ : ℝ} {f fδ : E → ℝ} (h : IsDeltaInexactOracle δ f fδ) (x : E) :
    f x - δ ≤ fδ x := by
  linarith [(abs_le.1 (h x)).1]

end IsDeltaInexactOracle

/-- A `0`-inexact zeroth-order oracle agrees identically with the exact objective. -/
theorem isDeltaInexactOracle_zero_iff {f fδ : E → ℝ} :
    IsDeltaInexactOracle 0 f fδ ↔ fδ = f := by
  simp [isDeltaInexactOracle_iff, funext_iff, sub_eq_zero]

/-- Reflexivity of `IsDeltaInexactOracle` for `0 ≤ δ`. -/
theorem isDeltaInexactOracle_refl (f : E → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsDeltaInexactOracle δ f f := fun x ↦ by simpa using hδ

/-- Tight witness showing `IsDeltaInexactOracle δ f` is inhabited whenever `0 ≤ δ`. -/
theorem exists_isDeltaInexactOracle (f : E → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ fδ : E → ℝ, IsDeltaInexactOracle δ f fδ :=
  ⟨fun x ↦ f x + δ, fun x ↦ by simp [abs_of_nonneg hδ]⟩

/-- Falsifying witness showing `IsDeltaInexactOracle δ f` is nontrivial on any nonempty space. -/
theorem exists_not_isDeltaInexactOracle [Nonempty E] (f : E → ℝ) (δ : ℝ) :
    ∃ fδ : E → ℝ, ¬ IsDeltaInexactOracle δ f fδ := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  refine ⟨fun x ↦ f x + (max δ 0 + 1), fun h ↦ ?_⟩
  have h0 := h x₀
  rw [add_sub_cancel_left, abs_of_pos (by positivity)] at h0
  linarith [le_max_left δ 0]

end Predicates

/-! ### Pointwise square, second-moment, and expectation bias bounds -/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise finite-difference square bound for a `δ`-inexact zeroth-order oracle of an
`L`-smooth function:
`(fδ (x + μ • s) - fδ x) ^ 2 ≤ μ ^ 4 * L ^ 2 * ‖s‖ ^ 4 + 4 * μ ^ 2 * ⟪g x, s⟫ ^ 2 + 8 * δ ^ 2`. -/
theorem sq_sub_le_of_hasLipschitzGrad_of_isDeltaInexactOracle {L μ δ : ℝ} {f fδ : E → ℝ}
    {g : E → E} (hf : HasLipschitzGrad L f g) (hδ : IsDeltaInexactOracle δ f fδ) (x s : E) :
    (fδ (x + μ • s) - fδ x) ^ 2 ≤
      μ ^ 4 * L ^ 2 * ‖s‖ ^ 4 + 4 * μ ^ 2 * ⟪g x, s⟫ ^ 2 + 8 * δ ^ 2 := by
  set r := f (x + μ • s) - f x - ⟪g x, μ • s⟫
  set e := (fδ (x + μ • s) - f (x + μ • s)) - (fδ x - f x)
  have hdecomp : fδ (x + μ • s) - fδ x = (r + ⟪g x, μ • s⟫) + e := by
    dsimp only [r, e]; ring
  have hsq_sum : (fδ (x + μ • s) - fδ x) ^ 2 ≤ 4 * r ^ 2 + 4 * ⟪g x, μ • s⟫ ^ 2 + 2 * e ^ 2 := by
    nlinarith [hdecomp, sq_nonneg ((r + ⟪g x, μ • s⟫) - e), sq_nonneg (r - ⟪g x, μ • s⟫)]
  have hr : |r| ≤ L / 2 * (μ ^ 2 * ‖s‖ ^ 2) := by
    have hs := hf.abs_sub_sub_inner_le x (x + μ • s)
    rwa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hs
  have hr_sq : 4 * r ^ 2 ≤ μ ^ 4 * L ^ 2 * ‖s‖ ^ 4 := by
    have hr2 : r ^ 2 ≤ (L / 2 * (μ ^ 2 * ‖s‖ ^ 2)) ^ 2 := by
      nlinarith [abs_nonneg r, sq_abs r]
    linarith [show 4 * (L / 2 * (μ ^ 2 * ‖s‖ ^ 2)) ^ 2 = μ ^ 4 * L ^ 2 * ‖s‖ ^ 4 by ring]
  have he_abs : |e| ≤ 2 * δ := by
    have htri := abs_sub (fδ (x + μ • s) - f (x + μ • s)) (fδ x - f x)
    linarith [hδ (x + μ • s), hδ x]
  have he_sq : 2 * e ^ 2 ≤ 8 * δ ^ 2 := by
    have he2 : e ^ 2 ≤ (2 * δ) ^ 2 := by nlinarith [abs_nonneg e, sq_abs e]
    linarith
  have hin : 4 * ⟪g x, μ • s⟫ ^ 2 = 4 * μ ^ 2 * ⟪g x, s⟫ ^ 2 := by
    rw [real_inner_smul_right]; ring
  linarith

end Pointwise

section MomentAndBias

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Isotropic spherical second moment `∫ s, ⟪u, s⟫ ^ 2 ∂uniformSphereMeasure E = ‖u‖ ^ 2 / d`. -/
@[simp]
theorem integral_inner_sq_uniformSphereMeasure (u : E) :
    ∫ s : sphere (0 : E) 1, ⟪u, (s : E)⟫ ^ 2 ∂TauCeti.Probability.uniformSphereMeasure E =
      ‖u‖ ^ 2 / (finrank ℝ E : ℝ) := by
  simp only [sq, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
    real_inner_self_eq_norm_sq]

/-- Bochner integrability of a measurable `δ`-inexact spherical estimator `zerothOrderOracle μ fδ x`
with respect to `TauCeti.Probability.uniformSphereMeasure E`. -/
theorem integrable_zerothOrderOracle {L μ δ : ℝ} {f fδ : E → ℝ} {g : E → E}
    (hf : HasLipschitzGrad L f g) (hμ : 0 < μ) (hδ : IsDeltaInexactOracle δ f fδ)
    (hfδ : Measurable fδ) (x : E) :
    Integrable (zerothOrderOracle μ fδ x) (TauCeti.Probability.uniformSphereMeasure E) := by
  set d := (finrank ℝ E : ℝ)
  have hmeas : Measurable (zerothOrderOracle μ fδ x) := by
    have hshift : Measurable fun s : sphere (0 : E) 1 ↦ x + μ • (s : E) := by fun_prop
    rw [show zerothOrderOracle μ fδ x =
        fun s : sphere (0 : E) 1 ↦ (d / μ) • ((fδ (x + μ • (s : E)) - fδ x) • (s : E)) from
      funext (zerothOrderOracle_def μ fδ x)]
    exact (((hfδ.comp hshift).sub measurable_const).smul measurable_subtype_coe).const_smul
      (d / μ)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (d / μ * (‖g x‖ * μ + L / 2 * μ ^ 2 + 2 * δ)) (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [zerothOrderOracle_def, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    norm_eq_of_mem_sphere s, mul_one, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsand := hf.abs_sub_sub_inner_le x (x + μ • (s : E))
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, norm_eq_of_mem_sphere s, mul_one,
    Real.norm_of_nonneg hμ.le] at hsand
  have hin : |μ * ⟪g x, (s : E)⟫| ≤ ‖g x‖ * μ := by
    rw [abs_mul, abs_of_nonneg hμ.le, mul_comm μ]
    have hcs := abs_real_inner_le_norm (g x) (s : E)
    rw [norm_eq_of_mem_sphere s, mul_one] at hcs
    exact mul_le_mul_of_nonneg_right hcs hμ.le
  have htri1 := abs_add_le ((fδ (x + μ • (s : E)) - f (x + μ • (s : E))) - (fδ x - f x))
    ((f (x + μ • (s : E)) - f x - μ * ⟪g x, (s : E)⟫) + μ * ⟪g x, (s : E)⟫)
  have htri2 := abs_add_le (f (x + μ • (s : E)) - f x - μ * ⟪g x, (s : E)⟫)
    (μ * ⟪g x, (s : E)⟫)
  have herr := abs_sub (fδ (x + μ • (s : E)) - f (x + μ • (s : E))) (fδ x - f x)
  have hrew : (fδ (x + μ • (s : E)) - f (x + μ • (s : E))) - (fδ x - f x) +
      ((f (x + μ • (s : E)) - f x - μ * ⟪g x, (s : E)⟫) + μ * ⟪g x, (s : E)⟫) =
      fδ (x + μ • (s : E)) - fδ x := by ring
  rw [hrew] at htri1
  linarith [hδ (x + μ • (s : E)), hδ x]

/-- Bochner integrability of `s ↦ ‖zerothOrderOracle μ fδ x s‖ ^ 2` for measurable `fδ`. -/
theorem integrable_norm_zerothOrderOracle_sq {L μ δ : ℝ} {f fδ : E → ℝ}
    {g : E → E} (hf : HasLipschitzGrad L f g) (hμ : 0 < μ) (hδ : IsDeltaInexactOracle δ f fδ)
    (hfδ : Measurable fδ) (x : E) :
    Integrable (fun s : sphere (0 : E) 1 ↦ ‖zerothOrderOracle μ fδ x s‖ ^ 2)
      (TauCeti.Probability.uniformSphereMeasure E) := by
  set d := (finrank ℝ E : ℝ)
  have hshift : Measurable fun s : sphere (0 : E) 1 ↦ x + μ • (s : E) := by fun_prop
  have ho_meas : Measurable (zerothOrderOracle μ fδ x) := by
    rw [show zerothOrderOracle μ fδ x =
        fun s : sphere (0 : E) 1 ↦ (d / μ) • ((fδ (x + μ • (s : E)) - fδ x) • (s : E)) from
      funext (zerothOrderOracle_def μ fδ x)]
    exact (((hfδ.comp hshift).sub measurable_const).smul measurable_subtype_coe).const_smul
      (d / μ)
  have hmeas : Measurable (fun s : sphere (0 : E) 1 ↦ ‖zerothOrderOracle μ fδ x s‖ ^ 2) :=
    ho_meas.norm.pow_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (d ^ 2 * μ ^ 2 * L ^ 2 + 4 * d ^ 2 * ‖g x‖ ^ 2 + 8 * δ ^ 2 * d ^ 2 / μ ^ 2)
    (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hs1 : ‖(s : E)‖ = 1 := norm_eq_of_mem_sphere s
  have hnorm : ‖zerothOrderOracle μ fδ x s‖ ^ 2 =
      (d ^ 2 / μ ^ 2) * (fδ (x + μ • (s : E)) - fδ x) ^ 2 := by
    rw [zerothOrderOracle_def, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs, hs1, mul_one, mul_pow, sq_abs, div_pow]
  have hsq := sq_sub_le_of_hasLipschitzGrad_of_isDeltaInexactOracle hf hδ x (s : E) (μ := μ)
  rw [hs1, one_pow, mul_one] at hsq
  have hin : ⟪g x, (s : E)⟫ ^ 2 ≤ ‖g x‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm (g x) (s : E)
    rw [hs1, mul_one] at hcs
    nlinarith [abs_nonneg ⟪g x, (s : E)⟫, sq_abs ⟪g x, (s : E)⟫]
  have hsq' : (fδ (x + μ • (s : E)) - fδ x) ^ 2 ≤
      μ ^ 4 * L ^ 2 + 4 * μ ^ 2 * ‖g x‖ ^ 2 + 8 * δ ^ 2 := by
    nlinarith [sq_nonneg μ]
  rw [hnorm]
  refine (mul_le_mul_of_nonneg_left hsq' (by positivity)).trans_eq ?_
  have hμ_ne : μ ≠ 0 := hμ.ne'
  field_simp

/-- **Second-moment bound for the biased spherical estimator** (requiring no measurability of
`fδ`, via Bochner totalization when non-integrable):
`∫ s, ‖zerothOrderOracle μ fδ x s‖ ^ 2 ∂uniformSphereMeasure E ≤
  d ^ 2 * μ ^ 2 * L ^ 2 + 4 * d * ‖g x‖ ^ 2 + 8 * δ ^ 2 * d ^ 2 / μ ^ 2`. -/
theorem integral_norm_zerothOrderOracle_sq_le [Nontrivial E] {L μ δ : ℝ} {f fδ : E → ℝ}
    {g : E → E} (hf : HasLipschitzGrad L f g) (hμ : 0 < μ) (hδ : IsDeltaInexactOracle δ f fδ)
    (x : E) :
    ∫ s : sphere (0 : E) 1, ‖zerothOrderOracle μ fδ x s‖ ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure E ≤
      (finrank ℝ E : ℝ) ^ 2 * μ ^ 2 * L ^ 2 + 4 * (finrank ℝ E : ℝ) * ‖g x‖ ^ 2 +
        8 * δ ^ 2 * (finrank ℝ E : ℝ) ^ 2 / μ ^ 2 := by
  set m := TauCeti.Probability.uniformSphereMeasure E
  set d := (finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.2 finrank_pos
  by_cases hInt : Integrable (fun s : sphere (0 : E) 1 ↦ ‖zerothOrderOracle μ fδ x s‖ ^ 2) m
  swap
  · rw [integral_undef hInt]
    positivity
  let rhs : sphere (0 : E) 1 → ℝ := fun s ↦
    d ^ 2 * μ ^ 2 * L ^ 2 + 4 * d ^ 2 * ⟪g x, (s : E)⟫ ^ 2 + 8 * δ ^ 2 * d ^ 2 / μ ^ 2
  have hRhs_int : Integrable rhs m := by
    have hcont : Continuous rhs :=
      (continuous_const.add (continuous_const.mul
        ((continuous_const.inner continuous_subtype_val).pow 2))).add continuous_const
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ s : sphere (0 : E) 1, ‖zerothOrderOracle μ fδ x s‖ ^ 2 ≤ rhs s := fun s ↦ by
    have hs1 : ‖(s : E)‖ = 1 := norm_eq_of_mem_sphere s
    have hnorm : ‖zerothOrderOracle μ fδ x s‖ ^ 2 =
        (d ^ 2 / μ ^ 2) * (fδ (x + μ • (s : E)) - fδ x) ^ 2 := by
      rw [zerothOrderOracle_def, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_eq_abs, hs1, mul_one, mul_pow, sq_abs, div_pow]
    have hsq := sq_sub_le_of_hasLipschitzGrad_of_isDeltaInexactOracle hf hδ x (s : E) (μ := μ)
    rw [hs1, one_pow, mul_one] at hsq
    rw [hnorm]
    refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
    have hμ_ne : μ ≠ 0 := hμ.ne'
    dsimp only [rhs]
    field_simp
  have hmono := integral_mono hInt hRhs_int hpt
  have hinner_int : Integrable (fun s : sphere (0 : E) 1 ↦ ⟪g x, (s : E)⟫ ^ 2) m :=
    ((continuous_const.inner continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : Integrable (fun s : sphere (0 : E) 1 ↦
      d ^ 2 * μ ^ 2 * L ^ 2 + 4 * d ^ 2 * ⟪g x, (s : E)⟫ ^ 2) m :=
    (integrable_const _).add (hinner_int.const_mul _)
  have hRHS_eval : ∫ s, rhs s ∂m =
      d ^ 2 * μ ^ 2 * L ^ 2 + 4 * d * ‖g x‖ ^ 2 + 8 * δ ^ 2 * d ^ 2 / μ ^ 2 := by
    dsimp only [rhs]
    rw [integral_add h1 (integrable_const _),
      integral_add (integrable_const _) (hinner_int.const_mul _),
      integral_const_mul (4 * d ^ 2), integral_inner_sq_uniformSphereMeasure (g x),
      integral_const, integral_const, probReal_univ, one_smul, one_smul]
    have hd_ne : (finrank ℝ E : ℝ) ≠ 0 := hd_pos.ne'
    dsimp only [d]
    field_simp
  exact hmono.trans_eq hRHS_eval

/-- **Bias norm bound for measurable `δ`-inexact spherical estimators:**
`‖(∫ s, zerothOrderOracle μ fδ x s ∂uniformSphereMeasure E) - ballSmoothGrad μ g x‖ ≤
  δ * finrank ℝ E / μ`. -/
theorem norm_integral_zerothOrderOracle_sub_ballSmoothGrad_le [Nontrivial E] {L μ δ : ℝ}
    {f fδ : E → ℝ} {g : E → E} (hf : HasLipschitzGrad L f g) (hμ : 0 < μ)
    (hδ : IsDeltaInexactOracle δ f fδ) (hfδ : Measurable fδ) (x : E) :
    ‖(∫ s : sphere (0 : E) 1, zerothOrderOracle μ fδ x s
        ∂TauCeti.Probability.uniformSphereMeasure E) - ballSmoothGrad μ g x‖ ≤
      δ * (finrank ℝ E : ℝ) / μ := by
  set m := TauCeti.Probability.uniformSphereMeasure E
  set d := (finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.2 finrank_pos
  have hint_o : Integrable (zerothOrderOracle μ fδ x) m :=
    integrable_zerothOrderOracle hf hμ hδ hfδ x
  have hint_exact : Integrable (zerothOrderOracle μ f x) m := by
    have hcont : Continuous (zerothOrderOracle μ f x) := by
      rw [show zerothOrderOracle μ f x =
          fun s : sphere (0 : E) 1 ↦ (d / μ) • ((f (x + μ • (s : E)) - f x) • (s : E)) from
        funext (zerothOrderOracle_def μ f x)]
      exact continuous_const.smul ((Continuous.sub (hf.continuous.comp
        (continuous_const.add (continuous_const.smul continuous_subtype_val)))
        continuous_const).smul continuous_subtype_val)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hconst_zero : ∫ s : sphere (0 : E) 1,
      ((d / μ) * (fδ x - f x)) • (s : E) ∂m = 0 := by
    rw [integral_smul, TauCeti.Probability.integral_coe_uniformSphereMeasure, smul_zero]
  have hdiff : (∫ s, zerothOrderOracle μ fδ x s ∂m) - ballSmoothGrad μ g x =
      ∫ s, ((d / μ) * (fδ (x + μ • (s : E)) - f (x + μ • (s : E)))) • (s : E) ∂m := by
    rw [← integral_zerothOrderOracle_eq_ballSmoothGrad hf hμ x, ← integral_sub hint_o hint_exact]
    have hint_err : Integrable
        (fun s : sphere (0 : E) 1 ↦
          ((d / μ) * (fδ (x + μ • (s : E)) - f (x + μ • (s : E)))) • (s : E)) m := by
      have hshift : Measurable fun s : sphere (0 : E) 1 ↦ x + μ • (s : E) := by fun_prop
      have hmeas : Measurable (fun s : sphere (0 : E) 1 ↦
          ((d / μ) * (fδ (x + μ • (s : E)) - f (x + μ • (s : E)))) • (s : E)) :=
        (((hfδ.comp hshift).sub (hf.continuous.measurable.comp hshift)).const_mul (d / μ)).smul
          measurable_subtype_coe
      exact Integrable.of_bound hmeas.aestronglyMeasurable (d / μ * δ) (ae_of_all _ fun s ↦ by
        rw [norm_smul, norm_eq_of_mem_sphere s, mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ d / μ)]
        exact mul_le_mul_of_nonneg_left (hδ _) (by positivity))
    have hint_c : Integrable (fun s : sphere (0 : E) 1 ↦ ((d / μ) * (fδ x - f x)) • (s : E)) m :=
      (continuous_const.smul continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub_eq : (fun s : sphere (0 : E) 1 ↦
          zerothOrderOracle μ fδ x s - zerothOrderOracle μ f x s) =
        fun s : sphere (0 : E) 1 ↦
          ((d / μ) * (fδ (x + μ • (s : E)) - f (x + μ • (s : E)))) • (s : E) -
            ((d / μ) * (fδ x - f x)) • (s : E) := by
      ext s
      simp only [zerothOrderOracle_def, smul_smul, ← sub_smul]
      congr 1
      ring
    rw [hsub_eq, integral_sub hint_err hint_c, hconst_zero, sub_zero]
  rw [hdiff]
  calc ‖∫ s : sphere (0 : E) 1,
          ((d / μ) * (fδ (x + μ • (s : E)) - f (x + μ • (s : E)))) • (s : E) ∂m‖
      ≤ ∫ s : sphere (0 : E) 1,
          ‖((d / μ) * (fδ (x + μ • (s : E)) - f (x + μ • (s : E)))) • (s : E)‖ ∂m :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _s : sphere (0 : E) 1, δ * d / μ ∂m := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrable_const _) (ae_of_all _ fun s ↦ ?_)
        dsimp only
        rw [norm_smul, norm_eq_of_mem_sphere s, mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ d / μ)]
        exact (mul_le_mul_of_nonneg_left (hδ _) (by positivity)).trans_eq (by ring)
    _ = δ * d / μ := by simp

/-- **Inner-product perturbation bound for `δ`-inexact spherical estimators:**
`-∫ s, ⟪zerothOrderOracle μ fδ x s, x - y⟫ ∂uniformSphereMeasure E ≤
  -⟪ballSmoothGrad μ g x, x - y⟫ + (δ * finrank ℝ E / μ) * ‖x - y‖`. -/
theorem neg_integral_inner_zerothOrderOracle_le [Nontrivial E] {L μ δ : ℝ} {f fδ : E → ℝ}
    {g : E → E} (hf : HasLipschitzGrad L f g) (hμ : 0 < μ) (hδ : IsDeltaInexactOracle δ f fδ)
    (hfδ : Measurable fδ) (x y : E) :
    -∫ s : sphere (0 : E) 1, ⟪zerothOrderOracle μ fδ x s, x - y⟫
        ∂TauCeti.Probability.uniformSphereMeasure E ≤
      -⟪ballSmoothGrad μ g x, x - y⟫ + (δ * (finrank ℝ E : ℝ) / μ) * ‖x - y‖ := by
  set m := TauCeti.Probability.uniformSphereMeasure E
  have hint_o : Integrable (zerothOrderOracle μ fδ x) m :=
    integrable_zerothOrderOracle hf hμ hδ hfδ x
  have hLHS : ∫ s : sphere (0 : E) 1, ⟪zerothOrderOracle μ fδ x s, x - y⟫ ∂m =
      ⟪∫ s : sphere (0 : E) 1, zerothOrderOracle μ fδ x s ∂m, x - y⟫ := by
    have hcomm : (fun s : sphere (0 : E) 1 ↦ ⟪zerothOrderOracle μ fδ x s, x - y⟫) =
        fun s : sphere (0 : E) 1 ↦ ⟪x - y, zerothOrderOracle μ fδ x s⟫ :=
      funext fun s ↦ real_inner_comm _ _
    rw [hcomm, integral_inner hint_o, real_inner_comm]
  rw [hLHS]
  set ghat := ∫ s : sphere (0 : E) 1, zerothOrderOracle μ fδ x s ∂m
  have hbias := norm_integral_zerothOrderOracle_sub_ballSmoothGrad_le hf hμ hδ hfδ x
  have hcs := (real_inner_le_norm (ballSmoothGrad μ g x - ghat) (x - y)).trans
    (mul_le_mul_of_nonneg_right (by simpa only [norm_sub_rev] using hbias) (norm_nonneg _))
  rw [inner_sub_left] at hcs
  linarith

end MomentAndBias

/-! ### Concrete `[Nontrivial]` and `EuclideanSpace ℝ (Fin 2)` non-vacuity witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- General `[Nontrivial E]` witness simultaneously confirming nontriviality of `HasLipschitzGrad`,
`ballSmooth`, `ballSmoothGrad`, `zerothOrderOracle`, and `IsDeltaInexactOracle`. -/
private theorem exists_nontrivial_zerothOrderOracle_witness [Nontrivial E] :
    ∃ x : E, x ≠ 0 ∧
      HasLipschitzGrad 1 (fun y : E ↦ ‖y‖ ^ 2 / 2) id ∧
      IsDeltaInexactOracle 1 (fun y : E ↦ ‖y‖ ^ 2 / 2) (fun y : E ↦ ‖y‖ ^ 2 / 2 + 1) ∧
      ∫ s : sphere (0 : E) 1, zerothOrderOracle 1 (fun y : E ↦ ‖y‖ ^ 2 / 2) x s
          ∂TauCeti.Probability.uniformSphereMeasure E = x := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨x, hx, hasLipschitzGrad_half_norm_sq, fun y ↦ by norm_num, ?_⟩
  rw [integral_zerothOrderOracle_eq_ballSmoothGrad hasLipschitzGrad_half_norm_sq one_pos x,
    ballSmoothGrad_id]

/-- Concrete numerical witness on `EuclideanSpace ℝ (Fin 2)` evaluating `projClosedBall`,
`ballSmooth`, `ballSmoothGrad`, exact spherical oracle unbiasedness, and the `δ`-inexact oracle
condition. -/
private theorem exists_euclidean_fin2_zeroth_order_witness :
    ∃ (x : EuclideanSpace ℝ (Fin 2)) (f fδ : EuclideanSpace ℝ (Fin 2) → ℝ),
      x ≠ 0 ∧
      HasLipschitzGrad 1 f id ∧
      IsDeltaInexactOracle 1 f fδ ∧
      projClosedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 x = WithLp.toLp 2 ![1, 0] ∧
      ballSmooth 1 f x = 9 / 4 ∧
      ballSmoothGrad 1 id x = x ∧
      ∫ s : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, zerothOrderOracle 1 f x s
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = x := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let fδ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2 + 1
  have hx_norm : ‖x‖ = 2 := by
    have hsq : ‖x‖ ^ 2 = 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [x]
    nlinarith [norm_nonneg x]
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_norm; norm_num at hx_norm
  have hproj : projClosedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 x = WithLp.toLp 2 ![1, 0] := by
    rw [projClosedBall_of_lt_norm_sub (by simp [sub_zero, hx_norm])]
    ext i
    fin_cases i <;> simp [x, sub_zero, hx_norm]
  have hsmooth : ballSmooth 1 f x = 9 / 4 := by
    rw [ballSmooth_half_norm_sq, hx_norm, finrank_euclideanSpace_fin]
    norm_num
  refine ⟨x, f, fδ, hx_ne, hasLipschitzGrad_half_norm_sq, fun y ↦ by simp [f, fδ], hproj,
    hsmooth, ballSmoothGrad_id 1 x, ?_⟩
  rw [integral_zerothOrderOracle_eq_ballSmoothGrad hasLipschitzGrad_half_norm_sq one_pos x,
    ballSmoothGrad_id]

end Witnesses

end PaperLib.Optimization

end
