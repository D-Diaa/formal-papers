/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Minimax.DanskinSmoothness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Stochastic AGDA Potential and Repaired Quadratic-Envelope Duality-Gap Bounds

Pointwise and expected duality-gap bounds controlled by the stochastic alternating gradient descent
ascent (Stoc-AGDA) potential `P(x) - P(x_*) + (1 / 10) * (P(x) - f(x, y))` on real Hilbert
spaces, together with the Stoc-AGDA iteration sequence `Optimization.stocAGDASeq` and concrete
stochastic and sharpness witnesses.

## Main declarations

* `Optimization.stocAGDAPotential`, `Optimization.stocAGDAPotential_def`,
  `Optimization.stocAGDAPotential_apply`, `Optimization.stocAGDAPotential_nonneg`.
* `Optimization.stocAGDASeq`, `Optimization.stocAGDASeq_zero`, `Optimization.stocAGDASeq_succ`.
* `Optimization.saddleGap_le_stocAGDAPotential`, `Optimization.saddleGap_le_stocAGDAPotential_univ`,
  `Optimization.integral_saddleGap_le_of_stocAGDAPotential`,
  `Optimization.integral_saddleGap_le_of_stocAGDAPotential_univ`.
* `Optimization.stocAGDAPotential_quadratic_witness`, `Optimization.stocAGDAPotential_sharpness`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Optimization

/-! ### 1. Stoc-AGDA Potential and Alternating Iteration Sequence -/

section PotentialAndSeq

/-- Pointwise Stoc-AGDA potential
`Φ(x, y) = (sup_{u ∈ Y} f x u - sup_{u ∈ Y} f xStar u) + (1 / 10) * (sup_{u ∈ Y} f x u - f x y)`
measuring primal envelope suboptimality together with dual maximization defect. -/
noncomputable def stocAGDAPotential {E₁ E₂ : Type*} (Y : Set E₂) (f : E₁ → E₂ → ℝ)
    (xStar x : E₁) (y : E₂) : ℝ :=
  (sSup ((f x) '' Y) - sSup ((f xStar) '' Y)) + (1 / 10 : ℝ) * (sSup ((f x) '' Y) - f x y)

/-- Function-level definitional formula for `Optimization.stocAGDAPotential`. -/
theorem stocAGDAPotential_def {E₁ E₂ : Type*} (Y : Set E₂) (f : E₁ → E₂ → ℝ) (xStar : E₁) :
    stocAGDAPotential Y f xStar = fun x y ↦
      (sSup ((f x) '' Y) - sSup ((f xStar) '' Y)) +
        (1 / 10 : ℝ) * (sSup ((f x) '' Y) - f x y) := by
  ext x y; rw [stocAGDAPotential]

/-- Pointwise definitional formula for `Optimization.stocAGDAPotential`. -/
@[simp, grind =]
theorem stocAGDAPotential_apply {E₁ E₂ : Type*} (Y : Set E₂) (f : E₁ → E₂ → ℝ)
    (xStar x : E₁) (y : E₂) :
    stocAGDAPotential Y f xStar x y =
      (sSup ((f x) '' Y) - sSup ((f xStar) '' Y)) +
        (1 / 10 : ℝ) * (sSup ((f x) '' Y) - f x y) := by
  rw [stocAGDAPotential]

/-- Nonnegativity of `stocAGDAPotential Y f xStar x y` when `y ∈ Y`, `f x` is bounded above on
`Y`, and `xStar` globally minimizes `x' ↦ sSup ((f x') '' Y)`. -/
theorem stocAGDAPotential_nonneg {E₁ E₂ : Type*} {Y : Set E₂} {f : E₁ → E₂ → ℝ}
    {xStar x : E₁} {y : E₂} (hy : y ∈ Y) (hbdd : BddAbove ((f x) '' Y))
    (hmin : ∀ x', sSup ((f xStar) '' Y) ≤ sSup ((f x') '' Y)) :
    0 ≤ stocAGDAPotential Y f xStar x y := by
  rw [stocAGDAPotential_apply]
  have h1 : 0 ≤ sSup ((f x) '' Y) - sSup ((f xStar) '' Y) := sub_nonneg.2 (hmin x)
  have h2 : 0 ≤ sSup ((f x) '' Y) - f x y := sub_nonneg.2 (le_csSup hbdd ⟨y, hy, rfl⟩)
  linarith

/-- Unconstrained stochastic alternating gradient descent ascent (Stoc-AGDA) iterate sequence:
starting from `(x₀, y₀)`, step `t` updates `x_{t+1} = x_t - τ₁ t • Gx x_t y_t (ξ (t, 0))` and
`y_{t+1} = y_t + τ₂ t • Gy x_{t+1} y_t (ξ (t, 1))`. -/
def stocAGDASeq {E₁ E₂ Ξ : Type*} [AddGroup E₁] [SMul ℝ E₁] [AddGroup E₂] [SMul ℝ E₂]
    (Gx : E₁ → E₂ → Ξ → E₁) (Gy : E₁ → E₂ → Ξ → E₂)
    (x₀ : E₁) (y₀ : E₂) (τ₁ τ₂ : ℕ → ℝ) (ξ : ℕ × ℕ → Ξ) : ℕ → E₁ × E₂
  | 0 => (x₀, y₀)
  | t + 1 =>
    let prev := stocAGDASeq Gx Gy x₀ y₀ τ₁ τ₂ ξ t
    let xNext := prev.1 - τ₁ t • Gx prev.1 prev.2 (ξ (t, 0))
    let yNext := prev.2 + τ₂ t • Gy xNext prev.2 (ξ (t, 1))
    (xNext, yNext)

/-- Zero-step evaluation of `Optimization.stocAGDASeq`. -/
@[simp, grind =]
theorem stocAGDASeq_zero {E₁ E₂ Ξ : Type*} [AddGroup E₁] [SMul ℝ E₁] [AddGroup E₂] [SMul ℝ E₂]
    (Gx : E₁ → E₂ → Ξ → E₁) (Gy : E₁ → E₂ → Ξ → E₂)
    (x₀ : E₁) (y₀ : E₂) (τ₁ τ₂ : ℕ → ℝ) (ξ : ℕ × ℕ → Ξ) :
    stocAGDASeq Gx Gy x₀ y₀ τ₁ τ₂ ξ 0 = (x₀, y₀) := by
  rw [stocAGDASeq]

/-- Successor-step recurrence of `Optimization.stocAGDASeq`. -/
@[simp, grind =]
theorem stocAGDASeq_succ {E₁ E₂ Ξ : Type*} [AddGroup E₁] [SMul ℝ E₁] [AddGroup E₂] [SMul ℝ E₂]
    (Gx : E₁ → E₂ → Ξ → E₁) (Gy : E₁ → E₂ → Ξ → E₂)
    (x₀ : E₁) (y₀ : E₂) (τ₁ τ₂ : ℕ → ℝ) (ξ : ℕ × ℕ → Ξ) (t : ℕ) :
    stocAGDASeq Gx Gy x₀ y₀ τ₁ τ₂ ξ (t + 1) =
      let prev := stocAGDASeq Gx Gy x₀ y₀ τ₁ τ₂ ξ t
      let xNext := prev.1 - τ₁ t • Gx prev.1 prev.2 (ξ (t, 0))
      let yNext := prev.2 + τ₂ t • Gy xNext prev.2 (ξ (t, 1))
      (xNext, yNext) := by
  rw [stocAGDASeq]

end PotentialAndSeq

/-! ### 2. Repaired Pointwise and Expected Quadratic-Envelope Duality-Gap Bounds -/

section GapBounds

private lemma norm_fst_le_withLp {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (z : WithLp 2 (E₁ × E₂)) : ‖z.fst‖ ≤ ‖z‖ :=
  le_of_sq_le_sq (by linarith [WithLp.prod_norm_sq_eq_of_L2 z, sq_nonneg ‖z.snd‖]) (norm_nonneg z)

private lemma norm_snd_le_withLp {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (z : WithLp 2 (E₁ × E₂)) : ‖z.snd‖ ≤ ‖z‖ :=
  le_of_sq_le_sq (by linarith [WithLp.prod_norm_sq_eq_of_L2 z, sq_nonneg ‖z.fst‖]) (norm_nonneg z)

private lemma norm_withLp_same_fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (x : E₁) (y₁ y₂ : E₂) :
    ‖WithLp.toLp 2 (x, y₁) - WithLp.toLp 2 (x, y₂)‖ = ‖y₁ - y₂‖ := by
  have hsq : ‖WithLp.toLp 2 (x, y₁) - WithLp.toLp 2 (x, y₂)‖ ^ 2 = ‖y₁ - y₂‖ ^ 2 := by
    simpa [sub_self] using
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x, y₁) - WithLp.toLp 2 (x, y₂))
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

private lemma eq_zero_of_innerSL_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : innerSL ℝ v = 0) : v = 0 := by
  have h0 : (innerSL ℝ v) v = 0 := by rw [hv]; rfl
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
  exact h0

/-- **Pointwise Stoc-AGDA distance and duality-gap bound**: under `μ_y`-strong concavity in `y`
on a nonempty closed set `Y`, `ℓ`-Lipschitz joint saddle gradient on `E₁ × Y`, `x`-side
`μ_x`-Polyak–Łojasiewicz dominance on `Y`, a saddle point `(xStar, yStar) ∈ univ × Y` with
`gy xStar yStar = 0`, and `y ∈ Y`, the potential controls both `‖y - yStar‖ ^ 2` with repaired
constant `44 / μ_y` and the duality gap `sSup ((f x) '' Y) - fInf y` with constant
`1 + 22 * (ℓ + ℓ ^ 2 / μ_x) / μ_y`. -/
theorem saddleGap_le_stocAGDAPotential {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {Y : Set E₂} {μ_y ℓ μ_x : ℝ} {fInf : E₂ → ℝ} {f : E₁ → E₂ → ℝ}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {xStar x : E₁} {yStar y : E₂}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hμy : 0 < μ_y) (hℓ : 0 ≤ ℓ) (hμx : 0 < μ_x)
    (hconc : ∀ x', StrongConcaveOn Y μ_y (f x'))
    (hdx : ∀ x' y', HasFDerivAt (fun z ↦ f z y') (innerSL ℝ (gx x' y')) x')
    (hdy : ∀ x', ∀ y' ∈ Y, HasFDerivAt (f x') (innerSL ℝ (gy x' y')) y')
    (hlip : ∀ (x₁ x₂ : E₁), ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
        saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
        ℓ * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖)
    (hxpl : ∀ y' ∈ Y,
      TauCeti.IsPolyakLojasiewicz μ_x (fInf y') (fun x' ↦ f x' y') (fun x' ↦ gx x' y'))
    (hsaddle : IsSaddlePointOn univ Y f xStar yStar) (hyStar : yStar ∈ Y)
    (hgy_star : gy xStar yStar = 0) (hy : y ∈ Y) :
    ‖y - yStar‖ ^ 2 ≤ (44 / μ_y) * stocAGDAPotential Y f xStar x y ∧
      sSup ((f x) '' Y) - fInf y ≤
        (1 + 22 * (ℓ + ℓ ^ 2 / μ_x) / μ_y) * stocAGDAPotential Y f xStar x y := by
  have hcont : ∀ x', ContinuousOn (f x') Y :=
    fun x' y' hy' ↦ (hdy x' y' hy').continuousAt.continuousWithinAt
  let yHat : E₂ := strongConcaveArgmax Y f x
  have hyHat_mem : yHat ∈ Y :=
    strongConcaveArgmax_mem hYne hYcl (hcont x) (hconc x) hμy
  have hyHat_max : IsMaxOn (f x) Y yHat :=
    isMaxOn_strongConcaveArgmax hYne hYcl (hcont x) (hconc x) hμy
  have hP_eq : sSup ((f x) '' Y) = f x yHat :=
    sSup_eq_apply_strongConcaveArgmax hYne hYcl (hcont x) (hconc x) hμy
  have hPstar_eq : sSup ((f xStar) '' Y) = f xStar yStar :=
    sSup_image_eq_of_isMaxOn hyStar fun y' hy' ↦ hsaddle xStar (mem_univ xStar) y' hy'
  have hgrowth1 : (μ_y / 2) * ‖y - yHat‖ ^ 2 ≤ sSup ((f x) '' Y) - f x y := by
    rw [hP_eq]
    exact half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn (hconc x) hyHat_max hyHat_mem hy
  have hgrowth2 : (μ_y / 2) * ‖yHat - yStar‖ ^ 2 ≤
      sSup ((f x) '' Y) - sSup ((f xStar) '' Y) := by
    have hq := half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
      (hconc x) hyHat_max hyHat_mem hyStar
    rw [norm_sub_rev yStar yHat, ← hP_eq] at hq
    have hs_le : f xStar yStar ≤ f x yStar := hsaddle x (mem_univ x) yStar hyStar
    linarith
  have hA_nn : 0 ≤ sSup ((f x) '' Y) - sSup ((f xStar) '' Y) := by
    have h1 : f xStar yStar ≤ f x yStar := hsaddle x (mem_univ x) yStar hyStar
    have h2 : f x yStar ≤ f x yHat := hyHat_max hyStar
    linarith
  have hB_nn : 0 ≤ sSup ((f x) '' Y) - f x y := by
    rw [hP_eq]; exact sub_nonneg.2 (hyHat_max hy)
  have hnorm1 : ‖y - yHat‖ ^ 2 ≤ (2 / μ_y) * (sSup ((f x) '' Y) - f x y) := by
    rw [show (2 / μ_y) * (sSup ((f x) '' Y) - f x y) =
        2 * (sSup ((f x) '' Y) - f x y) / μ_y by ring, le_div_iff₀ hμy]
    linarith
  have hnorm2 : ‖yHat - yStar‖ ^ 2 ≤ (2 / μ_y) * (sSup ((f x) '' Y) - sSup ((f xStar) '' Y)) := by
    rw [show (2 / μ_y) * (sSup ((f x) '' Y) - sSup ((f xStar) '' Y)) =
        2 * (sSup ((f x) '' Y) - sSup ((f xStar) '' Y)) / μ_y by ring, le_div_iff₀ hμy]
    linarith
  have htri : ‖y - yStar‖ ^ 2 ≤ 2 * (‖y - yHat‖ ^ 2 + ‖yHat - yStar‖ ^ 2) := by
    have hle : ‖y - yStar‖ ≤ ‖y - yHat‖ + ‖yHat - yStar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2, sq_nonneg (‖y - yHat‖ - ‖yHat - yStar‖)]
  have hnorm_pot : ‖y - yStar‖ ^ 2 ≤ (44 / μ_y) * stocAGDAPotential Y f xStar x y := by
    rw [stocAGDAPotential_apply]
    have hsum_le : 2 * (‖y - yHat‖ ^ 2 + ‖yHat - yStar‖ ^ 2) ≤
        (4 / μ_y) * (sSup ((f x) '' Y) - f x y) +
          (4 / μ_y) * (sSup ((f x) '' Y) - sSup ((f xStar) '' Y)) := by
      rw [show (4 / μ_y) * (sSup ((f x) '' Y) - f x y) +
          (4 / μ_y) * (sSup ((f x) '' Y) - sSup ((f xStar) '' Y)) =
          2 * ((2 / μ_y) * (sSup ((f x) '' Y) - f x y) +
            (2 / μ_y) * (sSup ((f x) '' Y) - sSup ((f xStar) '' Y))) by ring]
      exact mul_le_mul_of_nonneg_left (add_le_add hnorm1 hnorm2) (by norm_num)
    have hslack : (4 / μ_y) * (sSup ((f x) '' Y) - f x y) +
        (4 / μ_y) * (sSup ((f x) '' Y) - sSup ((f xStar) '' Y)) ≤
        (44 / μ_y) * ((sSup ((f x) '' Y) - sSup ((f xStar) '' Y)) +
          (1 / 10 : ℝ) * (sSup ((f x) '' Y) - f x y)) := by
      have h1 : 0 ≤ (40 / μ_y) * (sSup ((f x) '' Y) - sSup ((f xStar) '' Y)) :=
        mul_nonneg (by positivity) hA_nn
      have h2 : 0 ≤ (2 / (5 * μ_y)) * (sSup ((f x) '' Y) - f x y) :=
        mul_nonneg (by positivity) hB_nn
      have hexp : (44 / μ_y) * ((sSup ((f x) '' Y) - sSup ((f xStar) '' Y)) +
          (1 / 10 : ℝ) * (sSup ((f x) '' Y) - f x y)) =
          ((4 / μ_y) * (sSup ((f x) '' Y) - f x y) +
            (4 / μ_y) * (sSup ((f x) '' Y) - sSup ((f xStar) '' Y))) +
            ((40 / μ_y) * (sSup ((f x) '' Y) - sSup ((f xStar) '' Y)) +
              (2 / (5 * μ_y)) * (sSup ((f x) '' Y) - f x y)) := by ring
      linarith
    exact htri.trans (hsum_le.trans hslack)
  have hgx_star : gx xStar yStar = 0 := by
    have hloc : IsLocalMin (fun x' ↦ f x' yStar) xStar :=
      Eventually.of_forall fun x' ↦ hsaddle x' (mem_univ x') yStar hyStar
    exact eq_zero_of_innerSL_eq_zero (hloc.hasFDerivAt_eq_zero (hdx xStar yStar))
  have hgx_y : ‖gx xStar y‖ ≤ ℓ * ‖y - yStar‖ := by
    have hfst := norm_fst_le_withLp
      (saddleGradOp gx gy (WithLp.toLp 2 (xStar, y)) -
        saddleGradOp gx gy (WithLp.toLp 2 (xStar, yStar)))
    simp only [WithLp.sub_fst, saddleGradOp_fst, WithLp.toLp_fst, WithLp.toLp_snd, hgx_star,
      sub_zero] at hfst
    have hl := hlip xStar xStar y hy yStar hyStar
    rw [norm_withLp_same_fst] at hl
    exact hfst.trans hl
  have hgap_x : f xStar y - fInf y ≤ (ℓ ^ 2 / (2 * μ_x)) * ‖y - yStar‖ ^ 2 := by
    have hpl := (hxpl y hy).two_mul_sub_le_norm_sq xStar
    have hsq : ‖gx xStar y‖ ^ 2 ≤ ℓ ^ 2 * ‖y - yStar‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hgx_y 2).trans_eq (by ring)
    have hmul : 2 * μ_x * (f xStar y - fInf y) ≤ ℓ ^ 2 * ‖y - yStar‖ ^ 2 := hpl.trans hsq
    rw [show (ℓ ^ 2 / (2 * μ_x)) * ‖y - yStar‖ ^ 2 = (ℓ ^ 2 * ‖y - yStar‖ ^ 2) / (2 * μ_x) by ring,
      le_div_iff₀ (by positivity : 0 < 2 * μ_x)]
    linarith
  have hsm_y : PaperLib.Optimization.IsLipschitzGradOn ℓ (f xStar) (gy xStar) Y := by
    refine PaperLib.Optimization.isLipschitzGradOn_iff.2 ⟨hℓ, hdy xStar, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    have hsnd := norm_snd_le_withLp
      (saddleGradOp gx gy (WithLp.toLp 2 (xStar, y₁)) -
        saddleGradOp gx gy (WithLp.toLp 2 (xStar, y₂)))
    simp only [WithLp.sub_snd, saddleGradOp_snd, WithLp.toLp_snd, neg_sub_neg,
      norm_sub_rev] at hsnd
    have hl := hlip xStar xStar y₁ hy₁ y₂ hy₂
    rw [norm_withLp_same_fst] at hl
    exact hsnd.trans hl
  have hgap_y : f xStar yStar - f xStar y ≤ (ℓ / 2) * ‖y - yStar‖ ^ 2 := by
    have hdesc := hsm_y.neg.apply_le_add_inner_add_div_norm_sq (hconc xStar).1 hyStar hy
    simp only [Pi.neg_apply, hgy_star, inner_zero_left, neg_zero, add_zero] at hdesc
    linarith
  have hD_gap : sSup ((f xStar) '' Y) - fInf y ≤ ((ℓ + ℓ ^ 2 / μ_x) / 2) * ‖y - yStar‖ ^ 2 := by
    rw [hPstar_eq]
    have hadd := add_le_add hgap_y hgap_x
    rw [show (ℓ / 2) * ‖y - yStar‖ ^ 2 + (ℓ ^ 2 / (2 * μ_x)) * ‖y - yStar‖ ^ 2 =
        ((ℓ + ℓ ^ 2 / μ_x) / 2) * ‖y - yStar‖ ^ 2 by ring] at hadd
    linarith
  have hA_le_pot : sSup ((f x) '' Y) - sSup ((f xStar) '' Y) ≤ stocAGDAPotential Y f xStar x y := by
    rw [stocAGDAPotential_apply]
    linarith
  have hgap_total : sSup ((f x) '' Y) - fInf y ≤
      (1 + 22 * (ℓ + ℓ ^ 2 / μ_x) / μ_y) * stocAGDAPotential Y f xStar x y := by
    have hcoeff_nn : 0 ≤ (ℓ + ℓ ^ 2 / μ_x) / 2 := by positivity
    have h1 : ((ℓ + ℓ ^ 2 / μ_x) / 2) * ‖y - yStar‖ ^ 2 ≤
        ((ℓ + ℓ ^ 2 / μ_x) / 2) * ((44 / μ_y) * stocAGDAPotential Y f xStar x y) :=
      mul_le_mul_of_nonneg_left hnorm_pot hcoeff_nn
    rw [show (1 + 22 * (ℓ + ℓ ^ 2 / μ_x) / μ_y) * stocAGDAPotential Y f xStar x y =
        stocAGDAPotential Y f xStar x y +
          ((ℓ + ℓ ^ 2 / μ_x) / 2) * ((44 / μ_y) * stocAGDAPotential Y f xStar x y) by ring]
    linarith [hA_le_pot, hD_gap, h1]
  exact ⟨hnorm_pot, hgap_total⟩

/-- Unconstrained (`Y = Set.univ`) specialization of `Optimization.saddleGap_le_stocAGDAPotential`:
the stationarity hypothesis `gy xStar yStar = 0` holds automatically by Fermat's rule on
`Set.univ`. -/
theorem saddleGap_le_stocAGDAPotential_univ {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {μ_y ℓ μ_x : ℝ} {fInf : E₂ → ℝ} {f : E₁ → E₂ → ℝ}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {xStar x : E₁} {yStar y : E₂}
    (hμy : 0 < μ_y) (hℓ : 0 ≤ ℓ) (hμx : 0 < μ_x)
    (hconc : ∀ x', StrongConcaveOn univ μ_y (f x'))
    (hdx : ∀ x' y', HasFDerivAt (fun z ↦ f z y') (innerSL ℝ (gx x' y')) x')
    (hdy : ∀ x' y', HasFDerivAt (f x') (innerSL ℝ (gy x' y')) y')
    (hlip : ∀ (x₁ x₂ : E₁) (y₁ y₂ : E₂),
      ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
        saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
        ℓ * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖)
    (hxpl : ∀ y' : E₂,
      TauCeti.IsPolyakLojasiewicz μ_x (fInf y') (fun x' ↦ f x' y') (fun x' ↦ gx x' y'))
    (hsaddle : IsSaddlePointOn univ univ f xStar yStar) :
    ‖y - yStar‖ ^ 2 ≤ (44 / μ_y) * stocAGDAPotential univ f xStar x y ∧
      sSup ((f x) '' univ) - fInf y ≤
        (1 + 22 * (ℓ + ℓ ^ 2 / μ_x) / μ_y) * stocAGDAPotential univ f xStar x y := by
  have hgy_star : gy xStar yStar = 0 := by
    have hloc : IsLocalMax (f xStar) yStar :=
      Eventually.of_forall fun y' ↦ hsaddle xStar (mem_univ xStar) y' (mem_univ y')
    exact eq_zero_of_innerSL_eq_zero (hloc.hasFDerivAt_eq_zero (hdy xStar yStar))
  exact saddleGap_le_stocAGDAPotential univ_nonempty isClosed_univ hμy hℓ hμx hconc hdx
    (fun x' y' _ ↦ hdy x' y') (fun x₁ x₂ y₁ _ y₂ _ ↦ hlip x₁ x₂ y₁ y₂)
    (fun y' _ ↦ hxpl y') hsaddle (mem_univ yStar) hgy_star (mem_univ y)

/-- **Expected Stoc-AGDA distance and duality-gap bound**: integrating
`Optimization.saddleGap_le_stocAGDAPotential` over `(x ω, y ω)` with `y ω ∈ Y` whenever
`∫ ω, stocAGDAPotential Y f xStar (x ω) (y ω) ∂ℙ ≤ εHat` yields
`∫ ω, ‖y ω - yStar‖ ^ 2 ∂ℙ ≤ (44 / μ_y) * εHat` and
`∫ ω, (sSup ((f (x ω)) '' Y) - fInf (y ω)) ∂ℙ ≤ (1 + 22 * (ℓ + ℓ ^ 2 / μ_x) / μ_y) * εHat`. -/
theorem integral_saddleGap_le_of_stocAGDAPotential {E₁ E₂ Ω : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [MeasurableSpace Ω] {ℙ : Measure Ω}
    {Y : Set E₂} {μ_y ℓ μ_x εHat : ℝ} {fInf : E₂ → ℝ} {f : E₁ → E₂ → ℝ}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {xStar : E₁} {yStar : E₂}
    {x : Ω → E₁} {y : Ω → E₂}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hμy : 0 < μ_y) (hℓ : 0 ≤ ℓ) (hμx : 0 < μ_x)
    (hconc : ∀ x', StrongConcaveOn Y μ_y (f x'))
    (hdx : ∀ x' y', HasFDerivAt (fun z ↦ f z y') (innerSL ℝ (gx x' y')) x')
    (hdy : ∀ x', ∀ y' ∈ Y, HasFDerivAt (f x') (innerSL ℝ (gy x' y')) y')
    (hlip : ∀ (x₁ x₂ : E₁), ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
        saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
        ℓ * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖)
    (hxpl : ∀ y' ∈ Y,
      TauCeti.IsPolyakLojasiewicz μ_x (fInf y') (fun x' ↦ f x' y') (fun x' ↦ gx x' y'))
    (hsaddle : IsSaddlePointOn univ Y f xStar yStar) (hyStar : yStar ∈ Y)
    (hgy_star : gy xStar yStar = 0) (hy_mem : ∀ ω, y ω ∈ Y)
    (hint_pot : Integrable (fun ω ↦ stocAGDAPotential Y f xStar (x ω) (y ω)) ℙ)
    (hint_norm : Integrable (fun ω ↦ ‖y ω - yStar‖ ^ 2) ℙ)
    (hint_gap : Integrable (fun ω ↦ sSup ((f (x ω)) '' Y) - fInf (y ω)) ℙ)
    (hpot : (∫ ω, stocAGDAPotential Y f xStar (x ω) (y ω) ∂ℙ) ≤ εHat) :
    (∫ ω, ‖y ω - yStar‖ ^ 2 ∂ℙ) ≤ (44 / μ_y) * εHat ∧
      (∫ ω, (sSup ((f (x ω)) '' Y) - fInf (y ω)) ∂ℙ) ≤
        (1 + 22 * (ℓ + ℓ ^ 2 / μ_x) / μ_y) * εHat := by
  have hpt : ∀ ω, ‖y ω - yStar‖ ^ 2 ≤ (44 / μ_y) * stocAGDAPotential Y f xStar (x ω) (y ω) ∧
      sSup ((f (x ω)) '' Y) - fInf (y ω) ≤
        (1 + 22 * (ℓ + ℓ ^ 2 / μ_x) / μ_y) * stocAGDAPotential Y f xStar (x ω) (y ω) :=
    fun ω ↦ saddleGap_le_stocAGDAPotential hYne hYcl hμy hℓ hμx hconc hdx hdy hlip hxpl hsaddle
      hyStar hgy_star (hy_mem ω)
  have h1 : (∫ ω, ‖y ω - yStar‖ ^ 2 ∂ℙ) ≤ (44 / μ_y) * εHat := by
    have hm := integral_mono hint_norm (hint_pot.const_mul (44 / μ_y)) fun ω ↦ (hpt ω).1
    rw [integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hpot (by positivity))
  have h2 : (∫ ω, (sSup ((f (x ω)) '' Y) - fInf (y ω)) ∂ℙ) ≤
      (1 + 22 * (ℓ + ℓ ^ 2 / μ_x) / μ_y) * εHat := by
    have hm := integral_mono hint_gap (hint_pot.const_mul (1 + 22 * (ℓ + ℓ ^ 2 / μ_x) / μ_y))
      fun ω ↦ (hpt ω).2
    rw [integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hpot (by positivity))
  exact ⟨h1, h2⟩

/-- Unconstrained (`Y = Set.univ`) specialization of
`Optimization.integral_saddleGap_le_of_stocAGDAPotential`. -/
theorem integral_saddleGap_le_of_stocAGDAPotential_univ {E₁ E₂ Ω : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [MeasurableSpace Ω] {ℙ : Measure Ω}
    {μ_y ℓ μ_x εHat : ℝ} {fInf : E₂ → ℝ} {f : E₁ → E₂ → ℝ}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {xStar : E₁} {yStar : E₂}
    {x : Ω → E₁} {y : Ω → E₂}
    (hμy : 0 < μ_y) (hℓ : 0 ≤ ℓ) (hμx : 0 < μ_x)
    (hconc : ∀ x', StrongConcaveOn univ μ_y (f x'))
    (hdx : ∀ x' y', HasFDerivAt (fun z ↦ f z y') (innerSL ℝ (gx x' y')) x')
    (hdy : ∀ x' y', HasFDerivAt (f x') (innerSL ℝ (gy x' y')) y')
    (hlip : ∀ (x₁ x₂ : E₁) (y₁ y₂ : E₂),
      ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
        saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
        ℓ * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖)
    (hxpl : ∀ y' : E₂,
      TauCeti.IsPolyakLojasiewicz μ_x (fInf y') (fun x' ↦ f x' y') (fun x' ↦ gx x' y'))
    (hsaddle : IsSaddlePointOn univ univ f xStar yStar)
    (hint_pot : Integrable (fun ω ↦ stocAGDAPotential univ f xStar (x ω) (y ω)) ℙ)
    (hint_norm : Integrable (fun ω ↦ ‖y ω - yStar‖ ^ 2) ℙ)
    (hint_gap : Integrable (fun ω ↦ sSup ((f (x ω)) '' univ) - fInf (y ω)) ℙ)
    (hpot : (∫ ω, stocAGDAPotential univ f xStar (x ω) (y ω) ∂ℙ) ≤ εHat) :
    (∫ ω, ‖y ω - yStar‖ ^ 2 ∂ℙ) ≤ (44 / μ_y) * εHat ∧
      (∫ ω, (sSup ((f (x ω)) '' univ) - fInf (y ω)) ∂ℙ) ≤
        (1 + 22 * (ℓ + ℓ ^ 2 / μ_x) / μ_y) * εHat := by
  have hgy_star : gy xStar yStar = 0 := by
    have hloc : IsLocalMax (f xStar) yStar :=
      Eventually.of_forall fun y' ↦ hsaddle xStar (mem_univ xStar) y' (mem_univ y')
    exact eq_zero_of_innerSL_eq_zero (hloc.hasFDerivAt_eq_zero (hdy xStar yStar))
  exact integral_saddleGap_le_of_stocAGDAPotential univ_nonempty isClosed_univ hμy hℓ hμx hconc
    hdx (fun x' y' _ ↦ hdy x' y') (fun x₁ x₂ y₁ _ y₂ _ ↦ hlip x₁ x₂ y₁ y₂)
    (fun y' _ ↦ hxpl y') hsaddle (mem_univ yStar) hgy_star (fun _ ↦ mem_univ _)
    hint_pot hint_norm hint_gap hpot

end GapBounds

/-! ### 3. Unmarked Stochastic Quadratic and Sharpness Witnesses -/

section Witnesses

private lemma hasFDerivAt_innerSL_real {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) :
    HasFDerivAt f (innerSL ℝ d) x :=
  h.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp [innerSL_apply_apply, mul_comm])

/-- Concrete stochastic quadratic witness on `ℝ × ℝ` over the fair coin space `Bool` instantiating
`Optimization.integral_saddleGap_le_of_stocAGDAPotential_univ` with `f(x, y) = x^2/2 + xy - y^2/2`,
`μ_y = 1`, `μ_x = 1`, `ℓ = 2`, and `εHat = 21 / 20`. -/
theorem stocAGDAPotential_quadratic_witness :
    let f : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * x ^ 2 + x * y - (1 / 2 : ℝ) * y ^ 2
    let fInf : ℝ → ℝ := fun y ↦ -(y ^ 2)
    let ℙ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let x : Bool → ℝ := fun b ↦ if b then 1 else -1
    let y : Bool → ℝ := fun b ↦ if b then 2 else 0
    (∫ ω, stocAGDAPotential univ f 0 (x ω) (y ω) ∂ℙ) = 21 / 20 ∧
      (∫ ω, ‖y ω - 0‖ ^ 2 ∂ℙ) ≤ (44 / 1 : ℝ) * (21 / 20) ∧
      (∫ ω, (sSup ((f (x ω)) '' univ) - fInf (y ω)) ∂ℙ) ≤
        (1 + 22 * (2 + 2 ^ 2 / 1 : ℝ) / 1) * (21 / 20) := by
  intro f fInf ℙ x y
  let gx : ℝ → ℝ → ℝ := fun x' y' ↦ x' + y'
  let gy : ℝ → ℝ → ℝ := fun x' y' ↦ x' - y'
  have hconc : ∀ x', StrongConcaveOn univ (1 : ℝ) (f x') := fun x' ↦ by
    rw [strongConcaveOn_iff_convex,
      show (fun y' : ℝ ↦ f x' y' + 1 / (2 : ℝ) * ‖y'‖ ^ 2) = fun y' ↦ (1 / 2 : ℝ) * x' ^ 2 + x' * y'
        by ext y'; simp only [f, Real.norm_eq_abs, sq_abs]; ring]
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    nlinarith [show a * ((1 / 2 : ℝ) * x' ^ 2) + b * ((1 / 2 : ℝ) * x' ^ 2) =
      (a + b) * ((1 / 2 : ℝ) * x' ^ 2) by ring]
  have hdx : ∀ x' y', HasFDerivAt (fun z ↦ f z y') (innerSL ℝ (gx x' y')) x' := fun x' y' ↦ by
    refine hasFDerivAt_innerSL_real ?_
    have hd1 := ((hasDerivAt_pow 2 x').const_mul (1 / 2 : ℝ)).add ((hasDerivAt_id x').mul_const y')
    have hd := hd1.sub_const ((1 / 2 : ℝ) * y' ^ 2)
    refine hd.congr_deriv ?_
    dsimp only [gx]; ring
  have hdy : ∀ x' y', HasFDerivAt (f x') (innerSL ℝ (gy x' y')) y' := fun x' y' ↦ by
    refine hasFDerivAt_innerSL_real ?_
    have hd1 := (hasDerivAt_const y' ((1 / 2 : ℝ) * x' ^ 2)).add
      ((hasDerivAt_id y').const_mul x')
    have hd := hd1.sub ((hasDerivAt_pow 2 y').const_mul (1 / 2 : ℝ))
    refine hd.congr_deriv ?_
    dsimp only [gy]; ring
  have hlip : ∀ (x₁ x₂ y₁ y₂ : ℝ),
      ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
        saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
        2 * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖ := fun x₁ x₂ y₁ y₂ ↦ by
    have hb := norm_saddleGradOp_sub_le_global (gx := gx) (gy := gy)
      (lxx := 1) (lxy := 1) (lyx := 1) (lyy := 1)
      (fun a₁ a₂ b ↦ by
        simp only [gx, one_mul, Real.norm_eq_abs]
        rw [show a₁ + b - (a₂ + b) = a₁ - a₂ by ring])
      (fun a b₁ b₂ ↦ by
        simp only [gx, one_mul, Real.norm_eq_abs]
        rw [show a + b₁ - (a + b₂) = b₁ - b₂ by ring])
      (fun a₁ a₂ b ↦ by
        simp only [gy, one_mul, Real.norm_eq_abs]
        rw [show a₁ - b - (a₂ - b) = a₁ - a₂ by ring])
      (fun a b₁ b₂ ↦ by
        simp only [gy, one_mul, Real.norm_eq_abs]
        rw [show a - b₁ - (a - b₂) = -(b₁ - b₂) by ring, abs_neg])
      (WithLp.toLp 2 (x₁, y₁)) (WithLp.toLp 2 (x₂, y₂))
    rwa [show saddleBlockLipConst 1 1 1 1 = 2 by rw [saddleBlockLipConst_def]; norm_num] at hb
  have hxpl : ∀ y' : ℝ,
      TauCeti.IsPolyakLojasiewicz (1 : ℝ) (fInf y') (fun x' ↦ f x' y') (fun x' ↦ gx x' y') :=
    fun y' ↦ ⟨one_pos, fun x' ↦ by
      have hid : f x' y' - fInf y' = (1 / 2 : ℝ) * (x' + y') ^ 2 := by
        dsimp only [f, fInf]; ring
      refine ⟨by linarith [sq_nonneg (x' + y')], ?_⟩
      dsimp only [gx]
      rw [Real.norm_eq_abs, sq_abs]
      linarith⟩
  have hsaddle : IsSaddlePointOn univ univ f 0 0 := fun x' _ y' _ ↦ by
    dsimp only [f]
    nlinarith [sq_nonneg x', sq_nonneg y']
  have hP_val : ∀ x' : ℝ, sSup ((f x') '' univ) = x' ^ 2 := fun x' ↦ by
    have hmax : IsMaxOn (f x') univ x' := fun y' _ ↦ by
      change (1 / 2 : ℝ) * x' ^ 2 + x' * y' - (1 / 2 : ℝ) * y' ^ 2 ≤
        (1 / 2 : ℝ) * x' ^ 2 + x' * x' - (1 / 2 : ℝ) * x' ^ 2
      nlinarith [sq_nonneg (x' - y')]
    rw [sSup_image_eq_of_isMaxOn (mem_univ x') hmax]
    dsimp only [f]; ring
  have hP_fun : ∀ b : Bool,
      stocAGDAPotential univ f 0 (x b) (y b) = 21 / 20 := fun b ↦ by
    cases b <;>
      · rw [stocAGDAPotential_apply, hP_val, hP_val]
        simp only [x, y, f]
        norm_num
  have hInt : ∀ (φ : Bool → ℝ), Integrable φ ℙ := fun φ ↦
    Integrable.add_measure
      ((integrable_dirac (by simp)).smul_measure (by norm_num))
      ((integrable_dirac (by simp)).smul_measure (by norm_num))
  have hint_const : (∫ ω, stocAGDAPotential univ f 0 (x ω) (y ω) ∂ℙ) = 21 / 20 := by
    have hcongr : (fun ω ↦ stocAGDAPotential univ f 0 (x ω) (y ω)) = fun _ ↦ (21 / 20 : ℝ) :=
      funext hP_fun
    have hμ_univ : ℙ univ = 1 := by
      simp only [ℙ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
      exact ENNReal.inv_two_add_inv_two
    rw [hcongr, integral_const, measureReal_def, hμ_univ]
    simp
  have hbound := integral_saddleGap_le_of_stocAGDAPotential_univ (ℙ := ℙ)
    one_pos (by norm_num : (0 : ℝ) ≤ 2) one_pos hconc hdx hdy hlip hxpl hsaddle
    (hInt _) (hInt _) (hInt _) hint_const.le
  exact ⟨hint_const, hbound.1, hbound.2⟩

/-- **Sharpness of `2 / μ_y` argmax quadratic growth**: on any nontrivial real Hilbert space `E`
and any `μ_y > 0`, `f x y = (1 / 2) * ‖x‖ ^ 2 + ⟪x, y⟫_ℝ - (μ_y / 2) * ‖y‖ ^ 2` attains exact
equality `‖y - strongConcaveArgmax univ f x‖ ^ 2 = (2 / μ_y) * (sSup ((f x) '' univ) - f x y)`,
refuting any strictly smaller constant `c < 2 / μ_y`. -/
theorem stocAGDAPotential_sharpness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {μ_y c : ℝ} (hμy : 0 < μ_y) (hc : c < 2 / μ_y) :
    let f : E → E → ℝ := fun x y ↦
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, y⟫_ℝ - (μ_y / 2) * ‖y‖ ^ 2
    (∀ x y : E,
      ‖y - strongConcaveArgmax univ f x‖ ^ 2 = (2 / μ_y) * (sSup ((f x) '' univ) - f x y)) ∧
      ∃ x y : E, c * (sSup ((f x) '' univ) - f x y) < ‖y - strongConcaveArgmax univ f x‖ ^ 2 := by
  intro f
  have hconc : ∀ x : E, StrongConcaveOn univ μ_y (f x) := fun x ↦ by
    rw [strongConcaveOn_iff_convex,
      show (fun y : E ↦ f x y + μ_y / 2 * ‖y‖ ^ 2) = fun y ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, y⟫_ℝ
        by ext y; dsimp only [f]; ring]
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
    simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
    nlinarith [show a * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖x‖ ^ 2) =
      (a + b) * ((1 / 2 : ℝ) * ‖x‖ ^ 2) by ring]
  have hcont : ∀ x : E, ContinuousOn (f x) univ := fun x ↦ by
    dsimp only [f]; fun_prop
  have hdiff_id : ∀ x y : E,
      f x (μ_y⁻¹ • x) - f x y = (μ_y / 2) * ‖y - μ_y⁻¹ • x‖ ^ 2 := fun x y ↦ by
    dsimp only [f]
    have hsq : ‖y - μ_y⁻¹ • x‖ ^ 2 =
        ‖y‖ ^ 2 - 2 * μ_y⁻¹ * ⟪x, y⟫_ℝ + (μ_y⁻¹) ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2
        hμy.le), real_inner_comm y x]
      ring
    have hself : ⟪x, μ_y⁻¹ • x⟫_ℝ = μ_y⁻¹ * ‖x‖ ^ 2 := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm : ‖μ_y⁻¹ • x‖ ^ 2 = (μ_y⁻¹) ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hμy.le), mul_pow]
    rw [hsq, hself, hnorm]
    field_simp [hμy.ne']
    ring
  have harg : ∀ x : E, strongConcaveArgmax univ f x = μ_y⁻¹ • x := fun x ↦
    strongConcaveArgmax_eq_of_isMaxOn univ_nonempty isClosed_univ (hcont x) (hconc x) hμy
      (mem_univ _) fun y _ ↦ by
        have hnn : 0 ≤ f x (μ_y⁻¹ • x) - f x y := by
          rw [hdiff_id x y]; positivity
        change f x y ≤ f x (μ_y⁻¹ • x)
        linarith
  have heq : ∀ x y : E,
      ‖y - strongConcaveArgmax univ f x‖ ^ 2 = (2 / μ_y) * (sSup ((f x) '' univ) - f x y) :=
    fun x y ↦ by
      rw [sSup_eq_apply_strongConcaveArgmax univ_nonempty isClosed_univ (hcont x) (hconc x) hμy,
        harg x, hdiff_id x y]
      field_simp [hμy.ne']
  refine ⟨heq, 0, Classical.choose (exists_ne (0 : E)), ?_⟩
  set y₀ : E := Classical.choose (exists_ne (0 : E))
  have hy₀_ne : y₀ ≠ 0 := Classical.choose_spec (exists_ne (0 : E))
  have hgap_pos : 0 < sSup ((f 0) '' univ) - f 0 y₀ := by
    rw [sSup_eq_apply_strongConcaveArgmax univ_nonempty isClosed_univ (hcont 0) (hconc 0) hμy,
      harg 0, hdiff_id 0 y₀, smul_zero, sub_zero]
    exact mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.2 hy₀_ne))
  rw [heq 0 y₀]
  exact mul_lt_mul_of_pos_right hc hgap_pos

end Witnesses

end Optimization
