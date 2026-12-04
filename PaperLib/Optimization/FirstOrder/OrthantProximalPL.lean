/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Strong

import PaperLib.Optimization.FirstOrder.ProximalGradient
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Convex.Strong

/-!
# Convex-Set, Polyhedral, Box, and Orthant Proximal-PL Inequalities

Proximal Polyak–Łojasiewicz (PL) theory (Karimi–Nutini–Schmidt 2016) on arbitrary nonempty complete
convex sets `C` in real inner product spaces via `GameTheory.hilbertProjection`, global
Hoffman–PL gradient dominance over convex polyhedra, global linear convergence of projected gradient
descent, and explicit coordinatewise specializations to separable product sets, box constraints,
and the nonpositive orthant:

1. **General convex-set proximal-PL gap (`PaperLib.Optimization.convexPLGap`)**: variational
   definition, completed-square identity, strong quadratic optimality of the proximal-gradient step,
   parameter monotonicity of `convexPLGap`, normalized antitonicity and strict antitonicity of
   `convexPLGap / (2 * μ)`, and subset/face monotonicity.
2. **Projected gradient descent, automatic `μ ≤ L`, Hoffman–PL, and linear convergence**:
   `PaperLib.Optimization.convexPGDStep`, smooth sufficient descent, subset-restriction descent,
   automatic parameter bound `μ ≤ L`, global Hoffman–PL dominance
   `PaperLib.Optimization.exists_convexPL_of_strongConvexOn_comp` for compositions `x ↦ h (D x)`
   of strongly convex potentials with continuous linear maps over arbitrary convex polyhedra, and
   global `(1 - μ / L) ^ k` linear convergence `PaperLib.Optimization.convexPGDIter_sub_le`.
3. **Separable products, box constraints, and the nonpositive orthant**: coordinatewise Hilbert
   projection and gap additivity `PaperLib.Optimization.convexPLGap_coordProduct_eq_sum`, box
   constraints (`PaperLib.Optimization.scalarBoxPLGap`,
   `PaperLib.Optimization.exists_boxPL_of_strongConvexOn_comp`), and nonpositive orthant corollaries
   (`PaperLib.Optimization.nonposOrthant`, `PaperLib.Optimization.projNonposOrthant`,
   `PaperLib.Optimization.negOrthantPLGap`, `PaperLib.Optimization.negOrthantPGDStep`).
4. **Sharpness counterexample**: `PaperLib.Optimization.not_exists_convexPL_quartic_Iic` shows that
   strong convexity `m > 0` in the Hoffman–PL theorem cannot be weakened to mere convexity.
-/

public section

noncomputable section

open Metric Set WithLp
open scoped RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### General proximal-PL gap on complete convex sets -/

section ConvexPLGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Proximal Polyak–Łojasiewicz (PL) gap on a nonempty complete convex set `C` at point `x`,
gradient vector `θ`, and parameter `μ`, totalized to `0` for `μ ≤ 0`. -/
def convexPLGap (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C) (hconv : Convex ℝ C)
    (x θ : E) (μ : ℝ) : ℝ :=
  if μ ≤ 0 then 0
  else
    -(2 * μ) *
      (⟪θ, GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x⟫ +
        μ / 2 * ‖GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x‖ ^ 2)

/-- Definitional unfolding of `PaperLib.Optimization.convexPLGap`. -/
theorem convexPLGap_def (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (x θ : E) (μ : ℝ) :
    convexPLGap C hne hcomp hconv x θ μ =
      if μ ≤ 0 then 0
      else
        -(2 * μ) *
          (⟪θ, GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x⟫ +
            μ / 2 * ‖GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem convexPLGap_of_nonpos (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (x θ : E) {μ : ℝ} (hμ : μ ≤ 0) :
    convexPLGap C hne hcomp hconv x θ μ = 0 := by
  rw [convexPLGap_def, ite_eq_left_iff.mpr fun h ↦ absurd hμ h]

/-- Evaluation formula for `PaperLib.Optimization.convexPLGap` when `0 < μ`. -/
theorem convexPLGap_of_pos (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (x θ : E) {μ : ℝ} (hμ : 0 < μ) :
    convexPLGap C hne hcomp hconv x θ μ =
      -2 * μ *
        (⟪θ, GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x⟫ +
          μ / 2 * ‖GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x‖ ^ 2) := by
  rw [convexPLGap_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hμ)]
  ring

/-- Set-equality congruence for `PaperLib.Optimization.convexPLGap`. -/
theorem convexPLGap_congr {C C' : Set E} (h : C = C') (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (hne' : C'.Nonempty) (hcomp' : IsComplete C') (hconv' : Convex ℝ C')
    (x θ : E) (μ : ℝ) :
    convexPLGap C hne hcomp hconv x θ μ = convexPLGap C' hne' hcomp' hconv' x θ μ := by
  subst h
  rfl

/-- Completed-square representation of `convexPLGap` for `0 < μ`. -/
theorem convexPLGap_eq_sub_sq (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (x θ : E) {μ : ℝ} (hμ : 0 < μ) :
    convexPLGap C hne hcomp hconv x θ μ =
      ‖θ‖ ^ 2 -
        ‖μ • (GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x) + θ‖ ^ 2 := by
  rw [convexPLGap_of_pos C hne hcomp hconv x θ hμ, norm_add_sq_real, norm_smul,
    Real.norm_of_nonneg hμ.le, real_inner_smul_left, real_inner_comm _ θ]
  ring

private lemma half_norm_sub_sq_eq (x θ w : E) {μ : ℝ} (hμ : 0 < μ) :
    μ / 2 * ‖w - (x - μ⁻¹ • θ)‖ ^ 2 - (2 * μ)⁻¹ * ‖θ‖ ^ 2 =
      ⟪θ, w - x⟫ + μ / 2 * ‖w - x‖ ^ 2 := by
  have hdiff : w - (x - μ⁻¹ • θ) = (w - x) + μ⁻¹ • θ := by abel
  rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le),
    real_inner_smul_right, real_inner_comm (w - x) θ]
  have hμ0 : μ ≠ 0 := hμ.ne'
  field_simp
  ring

/-- Strong quadratic optimality of `yStar = Π_C (x - μ⁻¹ • θ)` for the proximal-PL quadratic model
`y ↦ ⟪θ, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2` over `C`. -/
theorem convexPLModel_add_le (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (x θ : E) {y : E} (hy : y ∈ C) {μ : ℝ} (hμ : 0 < μ) :
    ⟪θ, GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x⟫ +
        μ / 2 * ‖GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x‖ ^ 2 +
        μ / 2 * ‖y - GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ)‖ ^ 2 ≤
      ⟪θ, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 := by
  set z : E := x - μ⁻¹ • θ
  set yStar : E := GameTheory.hilbertProjection C hne hcomp hconv z
  have hobt : ⟪z - yStar, y - yStar⟫ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv z hy
  have hsplit : y - z = (y - yStar) + (yStar - z) := by abel
  have hnorm : ‖yStar - z‖ ^ 2 + ‖y - yStar‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real]
    have hinner : 0 ≤ ⟪y - yStar, yStar - z⟫ := by
      have heq : ⟪y - yStar, yStar - z⟫ = -⟪z - yStar, y - yStar⟫ := by
        rw [real_inner_comm, ← inner_neg_left, neg_sub]
      linarith
    linarith
  have hmul : μ / 2 * ‖yStar - z‖ ^ 2 + μ / 2 * ‖y - yStar‖ ^ 2 ≤ μ / 2 * ‖y - z‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ μ / 2)]
  rw [← half_norm_sub_sq_eq x θ yStar hμ, ← half_norm_sub_sq_eq x θ y hμ]
  linarith

/-- For `0 < μ`, `hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ)` minimizes
`y ↦ ⟪θ, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2` over `C`. -/
theorem isMinOn_convexPLModel (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (x θ : E) {μ : ℝ} (hμ : 0 < μ) :
    IsMinOn (fun y : E ↦ ⟪θ, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2) C
      (GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ)) := by
  intro y hy
  have hstrong := convexPLModel_add_le C hne hcomp hconv x θ hy hμ
  have hnn : 0 ≤ μ / 2 * ‖y - GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ)‖ ^ 2 :=
    by positivity
  change ⟪θ, GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x⟫ +
      μ / 2 * ‖GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x‖ ^ 2 ≤
    ⟪θ, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2
  linarith

/-- Variational lower bound for `convexPLGap`: for every `y ∈ C` and `0 < μ`,
`-2 * μ * (⟪θ, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2) ≤ convexPLGap C hne hcomp hconv x θ μ`. -/
theorem le_convexPLGap_of_mem (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (x θ : E) {y : E} (hy : y ∈ C) {μ : ℝ} (hμ : 0 < μ) :
    -2 * μ * (⟪θ, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2) ≤ convexPLGap C hne hcomp hconv x θ μ := by
  rw [convexPLGap_of_pos C hne hcomp hconv x θ hμ]
  have hmin : ⟪θ, GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x⟫ +
        μ / 2 * ‖GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x‖ ^ 2 ≤
      ⟪θ, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 :=
    isMinOn_convexPLModel C hne hcomp hconv x θ hμ hy
  nlinarith

private lemma div_two_mul_convexPLGap_eq (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (x θ : E) {μ : ℝ} (hμ : 0 < μ) :
    convexPLGap C hne hcomp hconv x θ μ / (2 * μ) =
      -(⟪θ, GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x⟫ +
          μ / 2 * ‖GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x‖ ^ 2) := by
  rw [convexPLGap_of_pos C hne hcomp hconv x θ hμ]
  have h2μ : 2 * μ ≠ 0 := by positivity
  rw [show -2 * μ = -(2 * μ) by ring, neg_mul, neg_div, mul_div_cancel_left₀ _ h2μ]

/-- At any feasible point `x ∈ C`, `convexPLGap C hne hcomp hconv x θ μ` is nonnegative. -/
theorem convexPLGap_nonneg {C : Set E} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {x : E} (hx : x ∈ C) (θ : E) (μ : ℝ) :
    0 ≤ convexPLGap C hne hcomp hconv x θ μ := by
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [hμ]
  · simpa using le_convexPLGap_of_mem C hne hcomp hconv x θ hx hμ

/-- Squared projected-step displacement bound: for `x ∈ C` and `0 < μ`,
`μ ^ 2 * ‖yStar - x‖ ^ 2 ≤ convexPLGap C hne hcomp hconv x θ μ`. -/
theorem sq_mul_norm_sub_proj_le_convexPLGap {C : Set E} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {x : E} (hx : x ∈ C) (θ : E) {μ : ℝ} (hμ : 0 < μ) :
    μ ^ 2 * ‖GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x‖ ^ 2 ≤
      convexPLGap C hne hcomp hconv x θ μ := by
  have hstrong := convexPLModel_add_le C hne hcomp hconv x θ hx hμ
  rw [sub_self, inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero,
    zero_add, norm_sub_rev x] at hstrong
  rw [convexPLGap_of_pos C hne hcomp hconv x θ hμ]
  nlinarith

/-- At `x ∈ C` with `0 < μ`, `convexPLGap C hne hcomp hconv x θ μ = 0` iff `x` is a fixed point of
the projected step `x ↦ Π_C (x - μ⁻¹ • θ)`. -/
theorem convexPLGap_eq_zero_iff_proj_eq_self {C : Set E} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {x : E} (hx : x ∈ C) (θ : E) {μ : ℝ} (hμ : 0 < μ) :
    convexPLGap C hne hcomp hconv x θ μ = 0 ↔
      GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) = x := by
  constructor
  · intro h0
    have hsq := sq_mul_norm_sub_proj_le_convexPLGap hne hcomp hconv hx θ hμ
    rw [h0] at hsq
    have hnorm0 : ‖GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x‖ ^ 2 ≤ 0 := by
      nlinarith [sq_pos_of_pos hμ]
    have hnorm : ‖GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x‖ = 0 := by
      nlinarith [norm_nonneg (GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x),
        sq_nonneg ‖GameTheory.hilbertProjection C hne hcomp hconv (x - μ⁻¹ • θ) - x‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · intro hfix
    rw [convexPLGap_of_pos C hne hcomp hconv x θ hμ, hfix, sub_self, inner_zero_right, norm_zero]
    ring

/-- Monotonicity of `convexPLGap` under set inclusion: if `S ⊆ C`, then the `S`-gap is at most
the `C`-gap. -/
theorem convexPLGap_mono_set {S C : Set E} (hneS : S.Nonempty) (hcompS : IsComplete S)
    (hconvS : Convex ℝ S) (hneC : C.Nonempty) (hcompC : IsComplete C) (hconvC : Convex ℝ C)
    (hSC : S ⊆ C) (x θ : E) (μ : ℝ) :
    convexPLGap S hneS hcompS hconvS x θ μ ≤ convexPLGap C hneC hcompC hconvC x θ μ := by
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [hμ]
  · rw [convexPLGap_of_pos S hneS hcompS hconvS x θ hμ]
    exact le_convexPLGap_of_mem C hneC hcompC hconvC x θ
      (hSC (GameTheory.hilbertProjection_mem S hneS hcompS hconvS _)) hμ

/-- **Monotonicity of `convexPLGap` in `μ > 0` (Karimi–Nutini–Schmidt):** for `x ∈ C` and
`0 < μ₁ ≤ μ₂`, `convexPLGap C hne hcomp hconv x θ μ₁ ≤ convexPLGap C hne hcomp hconv x θ μ₂`. -/
theorem convexPLGap_mono {C : Set E} (hne : C.Nonempty) (hcomp : IsComplete C) (hconv : Convex ℝ C)
    {x : E} (hx : x ∈ C) (θ : E) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hle : μ₁ ≤ μ₂) :
    convexPLGap C hne hcomp hconv x θ μ₁ ≤ convexPLGap C hne hcomp hconv x θ μ₂ := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans_le hle
  set y₁ : E := GameTheory.hilbertProjection C hne hcomp hconv (x - μ₁⁻¹ • θ)
  have hy₁ : y₁ ∈ C := GameTheory.hilbertProjection_mem C hne hcomp hconv _
  set t : ℝ := μ₁ / μ₂
  have ht0 : 0 ≤ t := div_nonneg hμ₁.le hμ₂.le
  have ht1 : t ≤ 1 := (div_le_one hμ₂).mpr hle
  set y : E := (1 - t) • x + t • y₁
  have hy : y ∈ C := hconv hx hy₁ (sub_nonneg.mpr ht1) ht0 (by ring)
  have hydiff : y - x = t • (y₁ - x) := by
    dsimp only [y]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hvar := le_convexPLGap_of_mem C hne hcomp hconv x θ hy hμ₂
  have hlhs : -2 * μ₂ * (⟪θ, y - x⟫ + μ₂ / 2 * ‖y - x‖ ^ 2) =
      convexPLGap C hne hcomp hconv x θ μ₁ := by
    rw [convexPLGap_of_pos C hne hcomp hconv x θ hμ₁, hydiff, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht0]
    have hμ₂_ne : μ₂ ≠ 0 := hμ₂.ne'
    dsimp only [t, y₁]
    field_simp
  rwa [hlhs] at hvar

/-- Antitonicity of `convexPLGap C ... x θ μ / (2 * μ)` in `μ > 0`. -/
theorem div_two_mul_convexPLGap_antitone (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (x θ : E) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hle : μ₁ ≤ μ₂) :
    convexPLGap C hne hcomp hconv x θ μ₂ / (2 * μ₂) ≤
      convexPLGap C hne hcomp hconv x θ μ₁ / (2 * μ₁) := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans_le hle
  set y₂ : E := GameTheory.hilbertProjection C hne hcomp hconv (x - μ₂⁻¹ • θ)
  have hy₂ : y₂ ∈ C := GameTheory.hilbertProjection_mem C hne hcomp hconv _
  have hvar := le_convexPLGap_of_mem C hne hcomp hconv x θ hy₂ hμ₁
  have hdiv : -(⟪θ, y₂ - x⟫ + μ₁ / 2 * ‖y₂ - x‖ ^ 2) ≤
      convexPLGap C hne hcomp hconv x θ μ₁ / (2 * μ₁) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * μ₁)]
    linarith
  rw [div_two_mul_convexPLGap_eq C hne hcomp hconv x θ hμ₂]
  have hquad : μ₁ / 2 * ‖y₂ - x‖ ^ 2 ≤ μ₂ / 2 * ‖y₂ - x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  change -(⟪θ, y₂ - x⟫ + μ₂ / 2 * ‖y₂ - x‖ ^ 2) ≤ convexPLGap C hne hcomp hconv x θ μ₁ / (2 * μ₁)
  linarith

/-- Strict antitonicity of `convexPLGap C ... x θ μ / (2 * μ)` when `μ₁ < μ₂` and the gap at
`μ₂` is strictly positive. -/
theorem div_two_mul_convexPLGap_strictAnti (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (x θ : E) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hlt : μ₁ < μ₂)
    (hpos : 0 < convexPLGap C hne hcomp hconv x θ μ₂) :
    convexPLGap C hne hcomp hconv x θ μ₂ / (2 * μ₂) <
      convexPLGap C hne hcomp hconv x θ μ₁ / (2 * μ₁) := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans hlt
  set y₂ : E := GameTheory.hilbertProjection C hne hcomp hconv (x - μ₂⁻¹ • θ)
  have hy₂ : y₂ ∈ C := GameTheory.hilbertProjection_mem C hne hcomp hconv _
  have hy₂_ne : y₂ - x ≠ 0 := by
    intro h0
    rw [convexPLGap_of_pos C hne hcomp hconv x θ hμ₂] at hpos
    change -2 * μ₂ * (⟪θ, y₂ - x⟫ + μ₂ / 2 * ‖y₂ - x‖ ^ 2) > 0 at hpos
    rw [h0, inner_zero_right, norm_zero] at hpos
    norm_num at hpos
  have hvar := le_convexPLGap_of_mem C hne hcomp hconv x θ hy₂ hμ₁
  have hdiv : -(⟪θ, y₂ - x⟫ + μ₁ / 2 * ‖y₂ - x‖ ^ 2) ≤
      convexPLGap C hne hcomp hconv x θ μ₁ / (2 * μ₁) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * μ₁)]
    linarith
  rw [div_two_mul_convexPLGap_eq C hne hcomp hconv x θ hμ₂]
  have hsq_pos : 0 < ‖y₂ - x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy₂_ne)
  have hquad : μ₁ / 2 * ‖y₂ - x‖ ^ 2 < μ₂ / 2 * ‖y₂ - x‖ ^ 2 :=
    mul_lt_mul_of_pos_right (by linarith) hsq_pos
  change -(⟪θ, y₂ - x⟫ + μ₂ / 2 * ‖y₂ - x‖ ^ 2) < convexPLGap C hne hcomp hconv x θ μ₁ / (2 * μ₁)
  linarith

/-- Decreasing the proximal-PL parameter from `μ` to `0 < μ' ≤ μ` enlarges the normalized gap
`(2 * μ')⁻¹ * convexPLGap C hne hcomp hconv x θ μ'`. -/
theorem convexPL_of_le (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C) (hconv : Convex ℝ C)
    (x θ : E) {μ' μ : ℝ} (hμ' : 0 < μ') (hle : μ' ≤ μ) :
    (2 * μ)⁻¹ * convexPLGap C hne hcomp hconv x θ μ ≤
      (2 * μ')⁻¹ * convexPLGap C hne hcomp hconv x θ μ' := by
  simpa [div_eq_inv_mul] using div_two_mul_convexPLGap_antitone C hne hcomp hconv x θ hμ' hle

end ConvexPLGap

/-! ### Projected gradient descent, automatic `μ ≤ L`, Hoffman–PL, and linear convergence -/

section HoffmanPLAndConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Projected-gradient step `x ↦ Π_C (x - η • g x)` onto a nonempty complete convex set `C`. -/
def convexPGDStep (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C) (hconv : Convex ℝ C)
    (g : E → E) (η : ℝ) (x : E) : E :=
  GameTheory.hilbertProjection C hne hcomp hconv (x - η • g x)

/-- Definitional unfolding of `PaperLib.Optimization.convexPGDStep`. -/
theorem convexPGDStep_def (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (g : E → E) (η : ℝ) (x : E) :
    convexPGDStep C hne hcomp hconv g η x =
      GameTheory.hilbertProjection C hne hcomp hconv (x - η • g x) := by
  rfl

/-- Every projected-gradient step `convexPGDStep C hne hcomp hconv g η x` belongs to `C`. -/
theorem convexPGDStep_mem (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (g : E → E) (η : ℝ) (x : E) :
    convexPGDStep C hne hcomp hconv g η x ∈ C :=
  GameTheory.hilbertProjection_mem C hne hcomp hconv _

/-- **Smooth sufficient descent for `convexPGDStep`:** if `f` has `L`-Lipschitz Fréchet gradient
`g` with `0 < L`, then
`f (convexPGDStep C hne hcomp hconv g L⁻¹ x) ≤ f x - (2 * L)⁻¹ * convexPLGap C ... x (g x) L`. -/
theorem convexPGDStep_descent_of_smooth (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {f : E → ℝ} {g : E → E} {L : ℝ} (hL : 0 < L)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) (hg : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (x : E) :
    f (convexPGDStep C hne hcomp hconv g L⁻¹ x) ≤
      f x - (2 * L)⁻¹ * convexPLGap C hne hcomp hconv x (g x) L := by
  set yStar : E := convexPGDStep C hne hcomp hconv g L⁻¹ x
  have hdesc := TauCeti.apply_le_add_inner_add_div_norm_sq hf hg x yStar
  have hgap : convexPLGap C hne hcomp hconv x (g x) L =
      -2 * L * (⟪g x, yStar - x⟫ + L / 2 * ‖yStar - x‖ ^ 2) :=
    convexPLGap_of_pos C hne hcomp hconv x (g x) hL
  have h2L : 2 * L ≠ 0 := by positivity
  have hmul : (2 * L)⁻¹ * convexPLGap C hne hcomp hconv x (g x) L =
      -(⟪g x, yStar - x⟫ + L / 2 * ‖yStar - x‖ ^ 2) := by
    rw [hgap]
    field_simp
  linarith

/-- **Subset / face-restriction descent:** if `S ⊆ S'` with `S` nonempty complete convex and
`xNew` minimizes an `L`-smooth function `f` (`0 < L`) over `S'`, then `xNew` achieves at least the
`S`-restricted projected-gradient decrease. -/
theorem sub_le_of_isMinOn_superset_of_smooth {S S' : Set E} (hne : S.Nonempty)
    (hcomp : IsComplete S) (hconv : Convex ℝ S) (hSS' : S ⊆ S') {f : E → ℝ} {g : E → E} {L : ℝ}
    (hL : 0 < L) (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) {x xNew : E} (hmin : IsMinOn f S' xNew) :
    f xNew ≤ f x - (2 * L)⁻¹ * convexPLGap S hne hcomp hconv x (g x) L :=
  (hmin (hSS' (convexPGDStep_mem S hne hcomp hconv g L⁻¹ x))).trans
    (convexPGDStep_descent_of_smooth S hne hcomp hconv hL hf hg x)

/-- **Automatic parameter comparison `μ ≤ L`:** if `f` is `L`-smooth (`0 < L`), bounded below on
`C` by `fStar`, and satisfies the proximal-PL inequality with parameter `0 < μ` at a point `x` where
`fStar < f x`, then necessarily `μ ≤ L`. -/
theorem le_smooth_of_convexPL (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {f : E → ℝ} {g : E → E} {L μ fStar : ℝ} {x : E} (hL : 0 < L)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) (hg : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hlow : ∀ y ∈ C, fStar ≤ f y) (hlt : fStar < f x) (hμ : 0 < μ)
    (hpl : f x - fStar ≤ (2 * μ)⁻¹ * convexPLGap C hne hcomp hconv x (g x) μ) :
    μ ≤ L := by
  by_contra! hLM
  have hdesc := convexPGDStep_descent_of_smooth C hne hcomp hconv hL hf hg x
  have hstep_low : fStar ≤ f (convexPGDStep C hne hcomp hconv g L⁻¹ x) :=
    hlow _ (convexPGDStep_mem C hne hcomp hconv g L⁻¹ x)
  have hgap_pos : 0 < convexPLGap C hne hcomp hconv x (g x) μ := by
    have hsub : 0 < f x - fStar := sub_pos.mpr hlt
    have hpos_inv : 0 < (2 * μ)⁻¹ := by positivity
    by_contra! hle0
    have : (2 * μ)⁻¹ * convexPLGap C hne hcomp hconv x (g x) μ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos_inv.le hle0
    linarith
  have hstrict := div_two_mul_convexPLGap_strictAnti C hne hcomp hconv x (g x) hL hLM hgap_pos
  simp only [div_eq_inv_mul] at hstrict
  linarith

/-- **Global Hoffman–proximal-PL theorem for strongly convex compositions over convex polyhedra:**
if `P` is a convex polyhedron in a finite-dimensional real inner product space `E`, `h : F → ℝ` is
`m`-strongly convex (`0 < m`) and Fréchet differentiable with gradient `gh`, `D : E →L[ℝ] F` is a
continuous linear map into a finite-dimensional real inner product space `F`, and `xStar ∈ P`
minimizes `x ↦ h (D x)` over `P`, then `f x = h (D x)` with gradient `g x = D.adjoint (gh (D x))`
satisfies `0 ≤ f x - f xStar` and the global `P`-proximal-PL inequality for some `μ > 0`. -/
theorem exists_convexPL_of_strongConvexOn_comp [FiniteDimensional ℝ E] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) (D : E →L[ℝ] F) {h : F → ℝ} {gh : F → F}
    {m : ℝ} (hm : 0 < m) (hstrong : StrongConvexOn univ m h)
    (hderiv : ∀ u, HasFDerivAt h (innerSL ℝ (gh u)) u) {xStar : E} (hxStar : xStar ∈ P)
    (hmin : ∀ y ∈ P, h (D xStar) ≤ h (D y)) :
    ∃ μ > 0, ∀ x ∈ P,
      0 ≤ h (D x) - h (D xStar) ∧
        h (D x) - h (D xStar) ≤
          (2 * μ)⁻¹ * convexPLGap P ⟨xStar, hxStar⟩ hP.isClosed.isComplete hP.convex x
            (D.adjoint (gh (D x))) μ := by
  have hSne : ({z ∈ P | D z = D xStar}).Nonempty := ⟨xStar, hxStar, rfl⟩
  obtain ⟨c, hc_pos, hc⟩ := TauCeti.exists_hoffman_bound_inter_affine hP D (D xStar) hSne
  have hS_poly := TauCeti.isConvexPolyhedron_inter_affine hP D (D xStar)
  refine ⟨m / c ^ 2, div_pos hm (sq_pos_of_pos hc_pos), fun x hx ↦ ⟨sub_nonneg.mpr (hmin x hx), ?_⟩⟩
  set μ := m / c ^ 2
  have hμ_pos : 0 < μ := div_pos hm (sq_pos_of_pos hc_pos)
  let S : Set E := {z ∈ P | D z = D xStar}
  let xHat := GameTheory.hilbertProjection S hSne hS_poly.isClosed.isComplete hS_poly.convex x
  have hxHat_mem : xHat ∈ S :=
    GameTheory.hilbertProjection_mem S hSne hS_poly.isClosed.isComplete hS_poly.convex x
  have hxHat_dist : ‖x - xHat‖ ≤ c * ‖D x - D xStar‖ := hc x hx
  have hdist_sq : ‖xHat - x‖ ^ 2 ≤ c ^ 2 * ‖D xStar - D x‖ ^ 2 := by
    rw [norm_sub_rev xHat x, norm_sub_rev (D xStar) (D x)]
    have hnn : 0 ≤ c * ‖D x - D xStar‖ := mul_nonneg hc_pos.le (norm_nonneg _)
    simpa [mul_pow] using (sq_le_sq₀ (norm_nonneg _) hnn).mpr hxHat_dist
  have hsc := hstrong.add_add_le_of_hasFDerivWithinAt (mem_univ (D x)) (mem_univ (D xStar))
    (hderiv (D x)).hasFDerivWithinAt
  simp only [innerSL_apply_apply] at hsc
  have hinner_eq : ⟪gh (D x), D xStar - D x⟫ = ⟪D.adjoint (gh (D x)), xHat - x⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left, map_sub, hxHat_mem.2]
  have hμ_quad : μ * ‖xHat - x‖ ^ 2 ≤ m * ‖D xStar - D x‖ ^ 2 := by
    have hc2_ne : c ^ 2 ≠ 0 := (sq_pos_of_pos hc_pos).ne'
    calc μ * ‖xHat - x‖ ^ 2
        ≤ (m / c ^ 2) * (c ^ 2 * ‖D xStar - D x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hdist_sq hμ_pos.le
      _ = m * ‖D xStar - D x‖ ^ 2 := by field_simp
  have hsub_le : h (D x) - h (D xStar) ≤
      -(⟪D.adjoint (gh (D x)), xHat - x⟫ + μ / 2 * ‖xHat - x‖ ^ 2) := by
    linarith
  have hvar := le_convexPLGap_of_mem P ⟨xStar, hxStar⟩ hP.isClosed.isComplete hP.convex x
    (D.adjoint (gh (D x))) hxHat_mem.1 hμ_pos
  have h2μ : 0 < 2 * μ := by positivity
  have hvar' : -(⟪D.adjoint (gh (D x)), xHat - x⟫ + μ / 2 * ‖xHat - x‖ ^ 2) ≤
      (2 * μ)⁻¹ * convexPLGap P ⟨xStar, hxStar⟩ hP.isClosed.isComplete hP.convex x
        (D.adjoint (gh (D x))) μ := by
    have hmul := mul_le_mul_of_nonneg_left hvar (inv_nonneg.mpr h2μ.le)
    have hlhs : (2 * μ)⁻¹ * (-2 * μ * (⟪D.adjoint (gh (D x)), xHat - x⟫ +
        μ / 2 * ‖xHat - x‖ ^ 2)) =
        -(⟪D.adjoint (gh (D x)), xHat - x⟫ + μ / 2 * ‖xHat - x‖ ^ 2) := by
      have hne : 2 * μ ≠ 0 := h2μ.ne'
      field_simp
    rwa [hlhs] at hmul
  exact hsub_le.trans hvar'

/-- **Global linear convergence of projected gradient descent under smooth proximal-PL:**
if `f` has `L`-Lipschitz gradient `g` (`0 < L`), is bounded below on a nonempty complete convex set
`C` by `fStar`, and satisfies the global proximal-PL inequality on `C` with parameter `0 < μ`, then
for every `x₀ ∈ C` and `k : ℕ`,
`f ((convexPGDStep C hne hcomp hconv g L⁻¹)^[k] x₀) - fStar ≤ (1 - μ / L) ^ k * (f x₀ - fStar)`. -/
theorem convexPGDIter_sub_le (C : Set E) (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {f : E → ℝ} {g : E → E} {L μ fStar : ℝ} (hL : 0 < L)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) (hg : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hlow : ∀ y ∈ C, fStar ≤ f y) (hμ : 0 < μ)
    (hpl : ∀ x ∈ C, f x - fStar ≤ (2 * μ)⁻¹ * convexPLGap C hne hcomp hconv x (g x) μ)
    {x₀ : E} (hx₀ : x₀ ∈ C) (k : ℕ) :
    f ((convexPGDStep C hne hcomp hconv g L⁻¹)^[k] x₀) - fStar ≤
      (1 - μ / L) ^ k * (f x₀ - fStar) := by
  have hmem_iter : ∀ n : ℕ, (convexPGDStep C hne hcomp hconv g L⁻¹)^[n] x₀ ∈ C := fun n ↦ by
    induction n with
    | zero => exact hx₀
    | succ n _ =>
      rw [Function.iterate_succ_apply']
      exact convexPGDStep_mem C hne hcomp hconv g L⁻¹ _
  rcases (sub_nonneg.mpr (hlow x₀ hx₀)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    have hzero_iter : ∀ n : ℕ,
        f ((convexPGDStep C hne hcomp hconv g L⁻¹)^[n] x₀) - fStar ≤ 0 := fun n ↦ by
      induction n with
      | zero => simp [← h0]
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        set xn := (convexPGDStep C hne hcomp hconv g L⁻¹)^[n] x₀
        have hdesc := convexPGDStep_descent_of_smooth C hne hcomp hconv hL hf hg xn
        have hgap_nn := convexPLGap_nonneg hne hcomp hconv (hmem_iter n) (g xn) L
        have hdrop : 0 ≤ (2 * L)⁻¹ * convexPLGap C hne hcomp hconv xn (g xn) L :=
          mul_nonneg (by positivity) hgap_nn
        linarith
    exact hzero_iter k
  · have hlt₀ : fStar < f x₀ := sub_pos.mp hpos
    have hμL : μ ≤ L := le_smooth_of_convexPL C hne hcomp hconv hL hf hg hlow hlt₀ hμ (hpl x₀ hx₀)
    have h1_nonneg : 0 ≤ 1 - μ / L := sub_nonneg.mpr ((div_le_one hL).mpr hμL)
    have hone_step : ∀ x ∈ C,
        f (convexPGDStep C hne hcomp hconv g L⁻¹ x) - fStar ≤
          (1 - μ / L) * (f x - fStar) := fun x hx ↦ by
      have hdesc := convexPGDStep_descent_of_smooth C hne hcomp hconv hL hf hg x
      have hmono := convexPLGap_mono hne hcomp hconv hx (g x) hμ hμL
      have hpl_x := hpl x hx
      have hmul_pl : 2 * μ * (f x - fStar) ≤ convexPLGap C hne hcomp hconv x (g x) L := by
        have h1 : 2 * μ * (f x - fStar) ≤ convexPLGap C hne hcomp hconv x (g x) μ := by
          have := mul_le_mul_of_nonneg_left hpl_x (by positivity : 0 ≤ 2 * μ)
          have hrhs : (2 * μ) * ((2 * μ)⁻¹ * convexPLGap C hne hcomp hconv x (g x) μ) =
              convexPLGap C hne hcomp hconv x (g x) μ := by
            have h2μ : 2 * μ ≠ 0 := by positivity
            field_simp
          rwa [hrhs] at this
        exact h1.trans hmono
      have hdiv_pl : (μ / L) * (f x - fStar) ≤
          (2 * L)⁻¹ * convexPLGap C hne hcomp hconv x (g x) L := by
        have hmul := mul_le_mul_of_nonneg_left hmul_pl (by positivity : 0 ≤ (2 * L)⁻¹)
        have hlhs : (2 * L)⁻¹ * (2 * μ * (f x - fStar)) = (μ / L) * (f x - fStar) := by
          have hL_ne : L ≠ 0 := hL.ne'
          field_simp
        rwa [hlhs] at hmul
      linarith
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hone_step _ (hmem_iter n)).trans (mul_le_mul_of_nonneg_left ih h1_nonneg)

end HoffmanPLAndConvergence

/-! ### Coordinatewise separable product sets, box constraints, and nonpositive orthant -/

section SeparableProducts

/-- Coordinatewise product `{x : EuclideanSpace ℝ ι | ∀ i, x i ∈ s i}` of scalar sets
`s : ι → Set ℝ`. -/
def coordProduct {ι : Type*} (s : ι → Set ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, x i ∈ s i}

/-- Definitional unfolding of `PaperLib.Optimization.coordProduct`. -/
theorem coordProduct_def {ι : Type*} (s : ι → Set ℝ) :
    coordProduct s = {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ s i} := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.coordProduct`. -/
theorem mem_coordProduct_iff {ι : Type*} {s : ι → Set ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ coordProduct s ↔ ∀ i, x i ∈ s i := by
  rfl

/-- `coordProduct s` is nonempty whenever every factor `s i` is nonempty. -/
theorem coordProduct_nonempty {ι : Type*} {s : ι → Set ℝ} (hs : ∀ i, (s i).Nonempty) :
    (coordProduct s).Nonempty :=
  ⟨WithLp.toLp 2 fun i ↦ (hs i).some, fun i ↦ (hs i).some_mem⟩

/-- `coordProduct s` is closed whenever every factor `s i` is closed. -/
theorem isClosed_coordProduct {ι : Type*} {s : ι → Set ℝ} (hs : ∀ i, IsClosed (s i)) :
    IsClosed (coordProduct s) := by
  have heq : coordProduct s = ⋂ i : ι, {x : EuclideanSpace ℝ ι | x i ∈ s i} := by
    ext x
    simp [coordProduct_def]
  rw [heq]
  exact isClosed_iInter fun i ↦ (hs i).preimage (PiLp.continuous_apply 2 _ i)

/-- `coordProduct s` is convex whenever every factor `s i` is convex. -/
theorem convex_coordProduct {ι : Type*} {s : ι → Set ℝ} (hs : ∀ i, Convex ℝ (s i)) :
    Convex ℝ (coordProduct s) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact hs i (hx i) (hy i) ha hb hab

/-- Hilbert projection onto a separable product `coordProduct s` acts coordinatewise. -/
theorem hilbertProjection_coordProduct_apply {ι : Type*} [Fintype ι] {s : ι → Set ℝ}
    (hs_ne : ∀ i, (s i).Nonempty) (hs_comp : ∀ i, IsComplete (s i))
    (hs_conv : ∀ i, Convex ℝ (s i)) (hne : (coordProduct s).Nonempty)
    (hcomp : IsComplete (coordProduct s)) (hconv : Convex ℝ (coordProduct s))
    (x : EuclideanSpace ℝ ι) (i : ι) :
    GameTheory.hilbertProjection (coordProduct s) hne hcomp hconv x i =
      GameTheory.hilbertProjection (s i) (hs_ne i) (hs_comp i) (hs_conv i) (x i) := by
  let p : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j ↦
    GameTheory.hilbertProjection (s j) (hs_ne j) (hs_comp j) (hs_conv j) (x j)
  have hp_eq : p = GameTheory.hilbertProjection (coordProduct s) hne hcomp hconv x := by
    refine (GameTheory.eq_hilbertProjection_iff hne hcomp hconv).mpr ⟨fun j ↦
      GameTheory.hilbertProjection_mem (s j) (hs_ne j) (hs_comp j) (hs_conv j) (x j), ?_⟩
    intro y hy
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Pi.star_apply, star_trivial]
    have h1 := GameTheory.inner_hilbertProjection_le_zero (hs_ne j) (hs_comp j) (hs_conv j) (x j)
      (hy j)
    simpa only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, p] using h1
  exact congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hp_eq.symm

/-- Additivity of `convexPLGap` over separable product sets `coordProduct s`. -/
theorem convexPLGap_coordProduct_eq_sum {ι : Type*} [Fintype ι] {s : ι → Set ℝ}
    (hs_ne : ∀ i, (s i).Nonempty) (hs_comp : ∀ i, IsComplete (s i))
    (hs_conv : ∀ i, Convex ℝ (s i)) (hne : (coordProduct s).Nonempty)
    (hcomp : IsComplete (coordProduct s)) (hconv : Convex ℝ (coordProduct s))
    (x θ : EuclideanSpace ℝ ι) (μ : ℝ) :
    convexPLGap (coordProduct s) hne hcomp hconv x θ μ =
      ∑ i, convexPLGap (s i) (hs_ne i) (hs_comp i) (hs_conv i) (x i) (θ i) μ := by
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [hμ]
  · rw [convexPLGap_of_pos (coordProduct s) hne hcomp hconv x θ hμ,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.real_norm_sq_eq,
      Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Pi.star_apply, star_trivial,
      hilbertProjection_coordProduct_apply hs_ne hs_comp hs_conv hne hcomp hconv
        (x - μ⁻¹ • θ) i,
      PiLp.smul_apply, smul_eq_mul]
    rw [convexPLGap_of_pos (s i) (hs_ne i) (hs_comp i) (hs_conv i) (x i) (θ i) hμ]
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    ring_nf

end SeparableProducts

section BoxConstraints

/-- On a finite index type `ι`, any box `coordProduct (fun i ↦ Icc (l i) (u i))` is a convex
polyhedron. -/
theorem isConvexPolyhedron_coordProduct_Icc {ι : Type*} [Finite ι] (l u : ι → ℝ) :
    TauCeti.IsConvexPolyhedron (coordProduct fun i ↦ Icc (l i) (u i)) := by
  classical
  have := Fintype.ofFinite ι
  let a : ι ⊕ ι → EuclideanSpace ℝ ι :=
    Sum.elim (fun i ↦ -EuclideanSpace.single i (1 : ℝ)) (fun i ↦ EuclideanSpace.single i (1 : ℝ))
  let b : ι ⊕ ι → ℝ := Sum.elim (fun i ↦ -l i) u
  convert TauCeti.isConvexPolyhedron_halfspaceInter a b using 1
  ext x
  simp only [mem_coordProduct_iff, mem_Icc, mem_ofPred_eq, Sum.forall, a, b, Sum.elim_inl,
    Sum.elim_inr, inner_neg_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul,
    neg_le_neg_iff]
  exact forall_and

/-- Exact closed form for the Hilbert projection onto a nonempty closed interval `Icc l u`. -/
theorem hilbertProjection_Icc_eq {l u : ℝ} (hlu : l ≤ u) (z : ℝ) :
    GameTheory.hilbertProjection (Icc l u) (Set.nonempty_Icc.mpr hlu) isClosed_Icc.isComplete
      (convex_Icc l u) z = max l (min u z) := by
  symm
  refine (GameTheory.eq_hilbertProjection_iff (Set.nonempty_Icc.mpr hlu) isClosed_Icc.isComplete
    (convex_Icc l u)).mpr ⟨⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩, fun y hy ↦ ?_⟩
  rw [mem_Icc] at hy
  change (y - max l (min u z)) * (z - max l (min u z)) ≤ 0
  rcases le_total z u with hzu | huz
  · rw [min_eq_right hzu]
    rcases le_total l z with hlz | hzl
    · rw [max_eq_right hlz, sub_self, mul_zero]
    · rw [max_eq_left hzl]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1) (sub_nonpos.mpr hzl)
  · rw [min_eq_left huz, max_eq_right hlu]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (sub_nonneg.mpr huz)

/-- Coordinatewise Hilbert projection onto a nonempty box `coordProduct (fun i ↦ Icc (l i) (u i))`
equals `i ↦ max (l i) (min (u i) (x i))`. -/
theorem hilbertProjection_coordProduct_Icc_apply {ι : Type*} [Fintype ι] {l u : ι → ℝ}
    (hlu : ∀ i, l i ≤ u i) (hne : (coordProduct fun i ↦ Icc (l i) (u i)).Nonempty)
    (hcomp : IsComplete (coordProduct fun i ↦ Icc (l i) (u i)))
    (hconv : Convex ℝ (coordProduct fun i ↦ Icc (l i) (u i)))
    (x : EuclideanSpace ℝ ι) (i : ι) :
    GameTheory.hilbertProjection (coordProduct fun j ↦ Icc (l j) (u j)) hne hcomp hconv x i =
      max (l i) (min (u i) (x i)) := by
  rw [hilbertProjection_coordProduct_apply (fun j ↦ Set.nonempty_Icc.mpr (hlu j))
    (fun _ ↦ isClosed_Icc.isComplete) (fun j ↦ convex_Icc (l j) (u j)) hne hcomp hconv x i]
  exact hilbertProjection_Icc_eq (hlu i) (x i)

/-- Explicit scalar box-constraint proximal-PL gap on `[l, u]` at point `x`, slope `θ`, and
parameter `μ`, totalized to `0` for `μ ≤ 0`. -/
def scalarBoxPLGap (l u x θ μ : ℝ) : ℝ :=
  if μ ≤ 0 then 0
  else -(2 * μ) * (θ * (max l (min u (x - θ / μ)) - x) +
    μ / 2 * (max l (min u (x - θ / μ)) - x) ^ 2)

/-- Definitional unfolding of `PaperLib.Optimization.scalarBoxPLGap`. -/
theorem scalarBoxPLGap_def (l u x θ μ : ℝ) :
    scalarBoxPLGap l u x θ μ =
      if μ ≤ 0 then 0
      else -(2 * μ) * (θ * (max l (min u (x - θ / μ)) - x) +
        μ / 2 * (max l (min u (x - θ / μ)) - x) ^ 2) := by
  rfl

@[simp, grind =]
theorem scalarBoxPLGap_of_nonpos (l u x θ : ℝ) {μ : ℝ} (hμ : μ ≤ 0) :
    scalarBoxPLGap l u x θ μ = 0 := by
  rw [scalarBoxPLGap_def, ite_eq_left_iff.mpr fun h ↦ absurd hμ h]

/-- Identification of `convexPLGap (Icc l u)` with `scalarBoxPLGap l u` when `l ≤ u`. -/
theorem convexPLGap_Icc_eq_scalarBoxPLGap {l u : ℝ} (hlu : l ≤ u) (x θ μ : ℝ) :
    convexPLGap (Icc l u) (Set.nonempty_Icc.mpr hlu) isClosed_Icc.isComplete (convex_Icc l u)
      x θ μ = scalarBoxPLGap l u x θ μ := by
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [hμ]
  · rw [convexPLGap_of_pos (Icc l u) (Set.nonempty_Icc.mpr hlu) isClosed_Icc.isComplete
      (convex_Icc l u) x θ hμ, scalarBoxPLGap_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hμ)]
    have hproj : GameTheory.hilbertProjection (Icc l u) (Set.nonempty_Icc.mpr hlu)
        isClosed_Icc.isComplete (convex_Icc l u) (x - μ⁻¹ • θ) =
        max l (min u (x - θ / μ)) := by
      rw [hilbertProjection_Icc_eq hlu, smul_eq_mul, inv_mul_eq_div]
    rw [hproj]
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    ring

/-- Explicit coordinate-sum formula for `convexPLGap` on a nonempty box
`coordProduct (fun i ↦ Icc (l i) (u i))`. -/
theorem convexPLGap_coordProduct_Icc_eq_sum {ι : Type*} [Fintype ι] {l u : ι → ℝ}
    (hlu : ∀ i, l i ≤ u i) (hne : (coordProduct fun i ↦ Icc (l i) (u i)).Nonempty)
    (hcomp : IsComplete (coordProduct fun i ↦ Icc (l i) (u i)))
    (hconv : Convex ℝ (coordProduct fun i ↦ Icc (l i) (u i)))
    (x θ : EuclideanSpace ℝ ι) (μ : ℝ) :
    convexPLGap (coordProduct fun i ↦ Icc (l i) (u i)) hne hcomp hconv x θ μ =
      ∑ i, scalarBoxPLGap (l i) (u i) (x i) (θ i) μ := by
  rw [convexPLGap_coordProduct_eq_sum (fun i ↦ Set.nonempty_Icc.mpr (hlu i))
    (fun _ ↦ isClosed_Icc.isComplete) (fun i ↦ convex_Icc (l i) (u i)) hne hcomp hconv x θ μ]
  exact Finset.sum_congr rfl fun i _ ↦ convexPLGap_Icc_eq_scalarBoxPLGap (hlu i) (x i) (θ i) μ

/-- **Global Hoffman–proximal-PL theorem for strongly convex compositions over boxes:**
for a nonempty box `B = coordProduct (fun i ↦ Icc (l i) (u i))`, a continuous linear map
`D : EuclideanSpace ℝ ι →L[ℝ] F`, and an `m`-strongly convex (`0 < m`) differentiable potential
`h : F → ℝ` minimized over `B` at `xStar ∈ B`, there exists `μ > 0` such that `h ∘ D` satisfies the
global box proximal-PL inequality with coordinatewise sum `∑ i, scalarBoxPLGap (l i) (u i) ...`. -/
theorem exists_boxPL_of_strongConvexOn_comp {ι : Type*} [Fintype ι] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {l u : ι → ℝ}
    (hlu : ∀ i, l i ≤ u i) (D : EuclideanSpace ℝ ι →L[ℝ] F) {h : F → ℝ} {gh : F → F} {m : ℝ}
    (hm : 0 < m) (hstrong : StrongConvexOn univ m h)
    (hderiv : ∀ v, HasFDerivAt h (innerSL ℝ (gh v)) v) {xStar : EuclideanSpace ℝ ι}
    (hxStar : xStar ∈ coordProduct fun i ↦ Icc (l i) (u i))
    (hmin : ∀ y ∈ coordProduct (fun i ↦ Icc (l i) (u i)), h (D xStar) ≤ h (D y)) :
    ∃ μ > 0, ∀ x ∈ coordProduct (fun i ↦ Icc (l i) (u i)),
      0 ≤ h (D x) - h (D xStar) ∧
        h (D x) - h (D xStar) ≤
          (2 * μ)⁻¹ * ∑ i, scalarBoxPLGap (l i) (u i) (x i) (D.adjoint (gh (D x)) i) μ := by
  have hP := isConvexPolyhedron_coordProduct_Icc l u
  obtain ⟨μ, hμ, hbound⟩ :=
    exists_convexPL_of_strongConvexOn_comp hP D hm hstrong hderiv hxStar hmin
  refine ⟨μ, hμ, fun x hx ↦ ?_⟩
  rcases hbound x hx with ⟨hnn, hpl⟩
  rw [convexPLGap_coordProduct_Icc_eq_sum hlu ⟨xStar, hxStar⟩ hP.isClosed.isComplete hP.convex]
    at hpl
  exact ⟨hnn, hpl⟩

end BoxConstraints

section NonposOrthant

/-- The nonpositive orthant `{x : EuclideanSpace ℝ ι | ∀ i, x i ≤ 0}`. -/
def nonposOrthant (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, x i ≤ 0}

/-- Definitional unfolding of `PaperLib.Optimization.nonposOrthant`. -/
theorem nonposOrthant_def (ι : Type*) :
    nonposOrthant ι = {x : EuclideanSpace ℝ ι | ∀ i, x i ≤ 0} := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.nonposOrthant`. -/
theorem mem_nonposOrthant_iff {ι : Type*} {x : EuclideanSpace ℝ ι} :
    x ∈ nonposOrthant ι ↔ ∀ i, x i ≤ 0 := by
  rfl

/-- Identification of `nonposOrthant ι` as the separable coordinate product of `Iic (0 : ℝ)`. -/
theorem nonposOrthant_eq_coordProduct (ι : Type*) :
    nonposOrthant ι = coordProduct (fun _ : ι ↦ Iic (0 : ℝ)) := by
  ext x
  simp [nonposOrthant_def, coordProduct_def]

/-- The origin belongs to `nonposOrthant ι`. -/
theorem zero_mem_nonposOrthant (ι : Type*) : (0 : EuclideanSpace ℝ ι) ∈ nonposOrthant ι :=
  fun _ ↦ le_rfl

/-- The nonpositive orthant `nonposOrthant ι` is nonempty. -/
theorem nonposOrthant_nonempty (ι : Type*) : (nonposOrthant ι).Nonempty :=
  ⟨0, zero_mem_nonposOrthant ι⟩

/-- The nonpositive orthant `nonposOrthant ι` is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_nonposOrthant (ι : Type*) : IsClosed (nonposOrthant ι) := by
  rw [nonposOrthant_eq_coordProduct]
  exact isClosed_coordProduct fun _ ↦ isClosed_Iic

/-- The nonpositive orthant `nonposOrthant ι` is convex. -/
theorem convex_nonposOrthant (ι : Type*) : Convex ℝ (nonposOrthant ι) := by
  rw [nonposOrthant_eq_coordProduct]
  exact convex_coordProduct fun _ ↦ convex_Iic 0

/-- On a finite index type `ι`, `nonposOrthant ι` is a convex polyhedron. -/
theorem isConvexPolyhedron_nonposOrthant {ι : Type*} [Finite ι] :
    TauCeti.IsConvexPolyhedron (nonposOrthant ι) := by
  classical
  have := Fintype.ofFinite ι
  convert TauCeti.isConvexPolyhedron_halfspaceInter
    (fun i : ι ↦ EuclideanSpace.single i (1 : ℝ)) (fun _ : ι ↦ (0 : ℝ)) using 1
  ext x
  simp [nonposOrthant_def, EuclideanSpace.inner_single_left]

/-- Coordinatewise Euclidean projection `x ↦ (min 0 (x i))_i` onto `nonposOrthant ι`. -/
def projNonposOrthant {ι : Type*} (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ min 0 (x i)

/-- Definitional unfolding of `PaperLib.Optimization.projNonposOrthant`. -/
theorem projNonposOrthant_def {ι : Type*} (x : EuclideanSpace ℝ ι) :
    projNonposOrthant x = WithLp.toLp 2 (fun i ↦ min 0 (x i)) := by
  rfl

@[simp, grind =]
theorem projNonposOrthant_apply {ι : Type*} (x : EuclideanSpace ℝ ι) (i : ι) :
    projNonposOrthant x i = min 0 (x i) := by
  rfl

/-- For every `x`, `projNonposOrthant x` belongs to `nonposOrthant ι`. -/
theorem projNonposOrthant_mem {ι : Type*} (x : EuclideanSpace ℝ ι) :
    projNonposOrthant x ∈ nonposOrthant ι :=
  fun i ↦ min_le_left 0 (x i)

/-- `projNonposOrthant x = x` if and only if `x ∈ nonposOrthant ι`. -/
theorem projNonposOrthant_eq_self_iff {ι : Type*} {x : EuclideanSpace ℝ ι} :
    projNonposOrthant x = x ↔ x ∈ nonposOrthant ι := by
  refine ⟨fun h ↦ h ▸ projNonposOrthant_mem x, fun hx ↦ ?_⟩
  ext i
  exact min_eq_right (hx i)

@[simp, grind =]
theorem projNonposOrthant_zero (ι : Type*) :
    projNonposOrthant (0 : EuclideanSpace ℝ ι) = 0 :=
  projNonposOrthant_eq_self_iff.mpr (zero_mem_nonposOrthant ι)

/-- Obtuse-angle variational inequality for `projNonposOrthant`: for every `y ∈ nonposOrthant ι`,
`⟪x - projNonposOrthant x, y - projNonposOrthant x⟫ ≤ 0`. -/
theorem inner_sub_projNonposOrthant_le_zero {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ nonposOrthant ι) :
    ⟪x - projNonposOrthant x, y - projNonposOrthant x⟫ ≤ 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Pi.star_apply, star_trivial]
  change (y i - min 0 (x i)) * (x i - min 0 (x i)) ≤ 0
  rcases le_total 0 (x i) with hxi | hxi
  · rw [min_eq_left hxi, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (hy i) hxi
  · rw [min_eq_right hxi, sub_self, mul_zero]

/-- On a finite index type `ι`, `projNonposOrthant` coincides with `GameTheory.hilbertProjection`
onto `nonposOrthant ι`. -/
theorem projNonposOrthant_eq_hilbertProjection {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    projNonposOrthant x =
      GameTheory.hilbertProjection (nonposOrthant ι) (nonposOrthant_nonempty ι)
        (isClosed_nonposOrthant ι).isComplete (convex_nonposOrthant ι) x :=
  (GameTheory.eq_hilbertProjection_iff (nonposOrthant_nonempty ι)
    (isClosed_nonposOrthant ι).isComplete (convex_nonposOrthant ι)).mpr
    ⟨projNonposOrthant_mem x, fun _ hy ↦ inner_sub_projNonposOrthant_le_zero x hy⟩

/-- Exact closed form for the Hilbert projection onto `Iic (0 : ℝ)`. -/
private lemma hilbertProjection_Iic_zero_eq (z : ℝ) :
    GameTheory.hilbertProjection (Iic (0 : ℝ)) (Set.nonempty_Iic) isClosed_Iic.isComplete
      (convex_Iic 0) z = min 0 z := by
  symm
  refine (GameTheory.eq_hilbertProjection_iff Set.nonempty_Iic isClosed_Iic.isComplete
    (convex_Iic 0)).mpr ⟨min_le_left 0 z, fun y hy ↦ ?_⟩
  rw [mem_Iic] at hy
  change (y - min 0 z) * (z - min 0 z) ≤ 0
  rcases le_total 0 z with hz | hz
  · rw [min_eq_left hz, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hy hz
  · rw [min_eq_right hz, sub_self, mul_zero]

/-- Scalar nonpositive-orthant proximal-PL gap at point `x`, slope `θ`, and parameter `μ`,
totalized to `0` for nonpositive `μ ≤ 0`. -/
def scalarNegOrthantPLGap (x θ μ : ℝ) : ℝ :=
  if μ ≤ 0 then 0
  else -(2 * μ) * (θ * (min 0 (x - θ / μ) - x) + μ / 2 * (min 0 (x - θ / μ) - x) ^ 2)

/-- Definitional unfolding of `PaperLib.Optimization.scalarNegOrthantPLGap`. -/
theorem scalarNegOrthantPLGap_def (x θ μ : ℝ) :
    scalarNegOrthantPLGap x θ μ =
      if μ ≤ 0 then 0
      else -(2 * μ) * (θ * (min 0 (x - θ / μ) - x) + μ / 2 * (min 0 (x - θ / μ) - x) ^ 2) := by
  rfl

@[simp, grind =]
theorem scalarNegOrthantPLGap_of_nonpos (x θ : ℝ) {μ : ℝ} (hμ : μ ≤ 0) :
    scalarNegOrthantPLGap x θ μ = 0 := by
  rw [scalarNegOrthantPLGap_def, ite_eq_left_iff.mpr fun h ↦ absurd hμ h]

private lemma scalarNegOrthantPLGap_of_pos (x θ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    scalarNegOrthantPLGap x θ μ =
      -2 * μ * (θ * (min 0 (x - θ / μ) - x) + μ / 2 * (min 0 (x - θ / μ) - x) ^ 2) := by
  rw [scalarNegOrthantPLGap_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hμ)]
  ring

/-- Identification of `convexPLGap (Iic (0 : ℝ))` with `scalarNegOrthantPLGap`. -/
theorem convexPLGap_Iic_zero_eq_scalarNegOrthantPLGap (x θ μ : ℝ) :
    convexPLGap (Iic (0 : ℝ)) Set.nonempty_Iic isClosed_Iic.isComplete (convex_Iic 0) x θ μ =
      scalarNegOrthantPLGap x θ μ := by
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [hμ]
  · rw [convexPLGap_of_pos (Iic (0 : ℝ)) Set.nonempty_Iic isClosed_Iic.isComplete (convex_Iic 0)
      x θ hμ, scalarNegOrthantPLGap_of_pos x θ hμ,
      show x - μ⁻¹ • θ = x - θ / μ by rw [smul_eq_mul, inv_mul_eq_div],
      hilbertProjection_Iic_zero_eq]
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    ring

/-- Completed-square representation of `scalarNegOrthantPLGap` for `0 < μ`. -/
theorem scalarNegOrthantPLGap_eq_sub_sq (x θ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    scalarNegOrthantPLGap x θ μ = θ ^ 2 - (μ * (min 0 (x - θ / μ) - x) + θ) ^ 2 := by
  rw [scalarNegOrthantPLGap_of_pos x θ hμ]
  ring

@[simp, grind =]
theorem scalarNegOrthantPLGap_zero_left (θ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    scalarNegOrthantPLGap 0 θ μ = max θ 0 ^ 2 := by
  rw [scalarNegOrthantPLGap_eq_sub_sq 0 θ hμ, zero_sub, sub_zero]
  rcases le_total θ 0 with hθ | hθ
  · have hdiv : 0 ≤ -(θ / μ) := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hθ hμ.le)
    rw [min_eq_left hdiv, max_eq_right hθ]
    ring
  · have hdiv : -(θ / μ) ≤ 0 := neg_nonpos.mpr (div_nonneg hθ hμ.le)
    rw [min_eq_right hdiv, max_eq_left hθ, mul_neg, mul_div_cancel₀ θ hμ.ne']
    ring

/-- Stationary coordinates (`x ≤ 0`, `θ ≤ 0`, `x * θ = 0`) contribute zero scalar PL gap. -/
theorem scalarNegOrthantPLGap_eq_zero_of_mul_eq_zero {x θ : ℝ} (hx : x ≤ 0) (hθ : θ ≤ 0)
    (hmul : x * θ = 0) (μ : ℝ) :
    scalarNegOrthantPLGap x θ μ = 0 := by
  rcases le_or_gt μ 0 with hμ | hμ
  · exact scalarNegOrthantPLGap_of_nonpos x θ hμ
  · rcases mul_eq_zero.mp hmul with rfl | rfl
    · rw [scalarNegOrthantPLGap_zero_left θ hμ, max_eq_right hθ, zero_pow two_ne_zero]
    · rw [scalarNegOrthantPLGap_eq_sub_sq x 0 hμ, zero_div, sub_zero, min_eq_right hx, sub_self]
      ring

variable {ι : Type*} [Fintype ι]

/-- Vector nonpositive-orthant proximal-PL gap `∑ i, scalarNegOrthantPLGap (x i) (θ i) μ`. -/
def negOrthantPLGap (x θ : EuclideanSpace ℝ ι) (μ : ℝ) : ℝ :=
  ∑ i, scalarNegOrthantPLGap (x i) (θ i) μ

/-- Definitional unfolding of `PaperLib.Optimization.negOrthantPLGap`. -/
theorem negOrthantPLGap_def (x θ : EuclideanSpace ℝ ι) (μ : ℝ) :
    negOrthantPLGap x θ μ = ∑ i, scalarNegOrthantPLGap (x i) (θ i) μ := by
  rfl

@[simp, grind =]
theorem negOrthantPLGap_of_nonpos (x θ : EuclideanSpace ℝ ι) {μ : ℝ} (hμ : μ ≤ 0) :
    negOrthantPLGap x θ μ = 0 := by
  simp [negOrthantPLGap_def, hμ]

/-- Identification of `convexPLGap (nonposOrthant ι)` with `negOrthantPLGap`. -/
theorem convexPLGap_nonposOrthant_eq_negOrthantPLGap (x θ : EuclideanSpace ℝ ι) (μ : ℝ) :
    convexPLGap (nonposOrthant ι) (nonposOrthant_nonempty ι)
      (isClosed_nonposOrthant ι).isComplete (convex_nonposOrthant ι) x θ μ =
      negOrthantPLGap x θ μ := by
  rw [convexPLGap_congr (nonposOrthant_eq_coordProduct ι) (nonposOrthant_nonempty ι)
      (isClosed_nonposOrthant ι).isComplete (convex_nonposOrthant ι)
      (coordProduct_nonempty fun _ ↦ Set.nonempty_Iic)
      (isClosed_coordProduct fun _ ↦ isClosed_Iic).isComplete
      (convex_coordProduct fun _ ↦ convex_Iic 0),
    convexPLGap_coordProduct_eq_sum (fun _ ↦ Set.nonempty_Iic) (fun _ ↦ isClosed_Iic.isComplete)
      (fun _ ↦ convex_Iic 0)]
  exact Finset.sum_congr rfl fun i _ ↦ convexPLGap_Iic_zero_eq_scalarNegOrthantPLGap _ _ _

/-- Variational lower bound for `negOrthantPLGap`: for every `y ∈ nonposOrthant ι` and `0 < μ`,
`-2 * μ * (⟪θ, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2) ≤ negOrthantPLGap x θ μ`. -/
theorem le_negOrthantPLGap_of_mem (x θ : EuclideanSpace ℝ ι) {y : EuclideanSpace ℝ ι} {μ : ℝ}
    (hy : y ∈ nonposOrthant ι) (hμ : 0 < μ) :
    -2 * μ * (⟪θ, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2) ≤ negOrthantPLGap x θ μ := by
  rw [← convexPLGap_nonposOrthant_eq_negOrthantPLGap]
  exact le_convexPLGap_of_mem (nonposOrthant ι) (nonposOrthant_nonempty ι)
    (isClosed_nonposOrthant ι).isComplete (convex_nonposOrthant ι) x θ hy hμ

/-- Projected-step representation of `negOrthantPLGap` for `0 < μ`. -/
theorem negOrthantPLGap_eq_of_proj (x θ : EuclideanSpace ℝ ι) {μ : ℝ} (hμ : 0 < μ) :
    negOrthantPLGap x θ μ =
      -2 * μ * (⟪θ, projNonposOrthant (x - μ⁻¹ • θ) - x⟫ +
        μ / 2 * ‖projNonposOrthant (x - μ⁻¹ • θ) - x‖ ^ 2) := by
  rw [← convexPLGap_nonposOrthant_eq_negOrthantPLGap,
    convexPLGap_of_pos (nonposOrthant ι) (nonposOrthant_nonempty ι)
      (isClosed_nonposOrthant ι).isComplete (convex_nonposOrthant ι) x θ hμ,
    ← projNonposOrthant_eq_hilbertProjection]

/-- Nonnegativity of `negOrthantPLGap x θ μ` for `x ∈ nonposOrthant ι`. -/
theorem negOrthantPLGap_nonneg {x : EuclideanSpace ℝ ι} (hx : x ∈ nonposOrthant ι)
    (θ : EuclideanSpace ℝ ι) (μ : ℝ) :
    0 ≤ negOrthantPLGap x θ μ := by
  rw [← convexPLGap_nonposOrthant_eq_negOrthantPLGap]
  exact convexPLGap_nonneg (nonposOrthant_nonempty ι) (isClosed_nonposOrthant ι).isComplete
    (convex_nonposOrthant ι) hx θ μ

/-- Monotonicity of `negOrthantPLGap x θ μ` in `μ > 0` for `x ∈ nonposOrthant ι`. -/
theorem negOrthantPLGap_mono {x : EuclideanSpace ℝ ι} (hx : x ∈ nonposOrthant ι)
    (θ : EuclideanSpace ℝ ι) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hle : μ₁ ≤ μ₂) :
    negOrthantPLGap x θ μ₁ ≤ negOrthantPLGap x θ μ₂ := by
  simp only [← convexPLGap_nonposOrthant_eq_negOrthantPLGap]
  exact convexPLGap_mono (nonposOrthant_nonempty ι) (isClosed_nonposOrthant ι).isComplete
    (convex_nonposOrthant ι) hx θ hμ₁ hle

/-- Antitonicity of `negOrthantPLGap x θ μ / (2 * μ)` in `μ > 0`. -/
theorem div_two_mul_negOrthantPLGap_antitone (x θ : EuclideanSpace ℝ ι) {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hle : μ₁ ≤ μ₂) :
    negOrthantPLGap x θ μ₂ / (2 * μ₂) ≤ negOrthantPLGap x θ μ₁ / (2 * μ₁) := by
  simp only [← convexPLGap_nonposOrthant_eq_negOrthantPLGap]
  exact div_two_mul_convexPLGap_antitone (nonposOrthant ι) (nonposOrthant_nonempty ι)
    (isClosed_nonposOrthant ι).isComplete (convex_nonposOrthant ι) x θ hμ₁ hle

/-- Strict antitonicity of `negOrthantPLGap x θ μ / (2 * μ)` when `μ₁ < μ₂` and
`0 < negOrthantPLGap x θ μ₂`. -/
theorem div_two_mul_negOrthantPLGap_strictAnti (x θ : EuclideanSpace ℝ ι) {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hlt : μ₁ < μ₂) (hpos : 0 < negOrthantPLGap x θ μ₂) :
    negOrthantPLGap x θ μ₂ / (2 * μ₂) < negOrthantPLGap x θ μ₁ / (2 * μ₁) := by
  simp only [← convexPLGap_nonposOrthant_eq_negOrthantPLGap] at hpos ⊢
  exact div_two_mul_convexPLGap_strictAnti (nonposOrthant ι) (nonposOrthant_nonempty ι)
    (isClosed_nonposOrthant ι).isComplete (convex_nonposOrthant ι) x θ hμ₁ hlt hpos

/-- Projected-gradient step `x ↦ projNonposOrthant (x - η • g x)` on `nonposOrthant ι`. -/
def negOrthantPGDStep {κ : Type*} (g : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (η : ℝ)
    (x : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  projNonposOrthant (x - η • g x)

/-- Definitional unfolding of `PaperLib.Optimization.negOrthantPGDStep`. -/
theorem negOrthantPGDStep_def {κ : Type*} (g : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (η : ℝ)
    (x : EuclideanSpace ℝ κ) :
    negOrthantPGDStep g η x = projNonposOrthant (x - η • g x) := by
  rfl

@[simp, grind =]
theorem negOrthantPGDStep_apply {κ : Type*} (g : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (η : ℝ)
    (x : EuclideanSpace ℝ κ) (i : κ) :
    negOrthantPGDStep g η x i = min 0 (x i - η * g x i) := by
  rfl

/-- Every projected-gradient step `negOrthantPGDStep g η x` belongs to `nonposOrthant κ`. -/
theorem negOrthantPGDStep_mem {κ : Type*} (g : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (η : ℝ)
    (x : EuclideanSpace ℝ κ) :
    negOrthantPGDStep g η x ∈ nonposOrthant κ :=
  projNonposOrthant_mem _

/-- Identification of `negOrthantPGDStep` with `convexPGDStep (nonposOrthant ι)`. -/
theorem negOrthantPGDStep_eq_convexPGDStep (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (η : ℝ) (x : EuclideanSpace ℝ ι) :
    negOrthantPGDStep g η x =
      convexPGDStep (nonposOrthant ι) (nonposOrthant_nonempty ι)
        (isClosed_nonposOrthant ι).isComplete (convex_nonposOrthant ι) g η x :=
  projNonposOrthant_eq_hilbertProjection _

/-- Smooth sufficient descent for `negOrthantPGDStep`. -/
theorem negOrthantPGDStep_descent_of_smooth {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ} (hL : 0 < L)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) (hg : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (x : EuclideanSpace ℝ ι) :
    f (negOrthantPGDStep g L⁻¹ x) ≤ f x - (2 * L)⁻¹ * negOrthantPLGap x (g x) L := by
  rw [negOrthantPGDStep_eq_convexPGDStep, ← convexPLGap_nonposOrthant_eq_negOrthantPLGap]
  exact convexPGDStep_descent_of_smooth (nonposOrthant ι) (nonposOrthant_nonempty ι)
    (isClosed_nonposOrthant ι).isComplete (convex_nonposOrthant ι) hL hf hg x

/-- Automatic parameter comparison `μ ≤ L` for `nonposOrthant`. -/
theorem le_smooth_of_negOrthantPL {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L μ fStar : ℝ} {x : EuclideanSpace ℝ ι}
    (hL : 0 < L) (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (hlow : ∀ y ∈ nonposOrthant ι, fStar ≤ f y)
    (hlt : fStar < f x) (hμ : 0 < μ)
    (hpl : f x - fStar ≤ (2 * μ)⁻¹ * negOrthantPLGap x (g x) μ) :
    μ ≤ L := by
  rw [← convexPLGap_nonposOrthant_eq_negOrthantPLGap] at hpl
  exact le_smooth_of_convexPL (nonposOrthant ι) (nonposOrthant_nonempty ι)
    (isClosed_nonposOrthant ι).isComplete (convex_nonposOrthant ι) hL hf hg hlow hlt hμ hpl

/-- Global Hoffman–proximal-PL theorem for strongly convex compositions over `nonposOrthant`. -/
theorem exists_negOrthantPL_of_strongConvexOn_comp {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (D : EuclideanSpace ℝ ι →L[ℝ] F)
    {h : F → ℝ} {gh : F → F} {m : ℝ} (hm : 0 < m) (hstrong : StrongConvexOn univ m h)
    (hderiv : ∀ u, HasFDerivAt h (innerSL ℝ (gh u)) u) {xStar : EuclideanSpace ℝ ι}
    (hxStar : xStar ∈ nonposOrthant ι)
    (hmin : ∀ y ∈ nonposOrthant ι, h (D xStar) ≤ h (D y)) :
    ∃ μ > 0, ∀ x ∈ nonposOrthant ι,
      0 ≤ h (D x) - h (D xStar) ∧
        h (D x) - h (D xStar) ≤ (2 * μ)⁻¹ * negOrthantPLGap x (D.adjoint (gh (D x))) μ := by
  obtain ⟨μ, hμ, hbound⟩ := exists_convexPL_of_strongConvexOn_comp
    (isConvexPolyhedron_nonposOrthant : TauCeti.IsConvexPolyhedron (nonposOrthant ι))
    D hm hstrong hderiv hxStar hmin
  refine ⟨μ, hμ, fun x hx ↦ ?_⟩
  rcases hbound x hx with ⟨hnn, hpl⟩
  rw [convexPLGap_nonposOrthant_eq_negOrthantPLGap] at hpl
  exact ⟨hnn, hpl⟩

/-- Global linear convergence of `negOrthantPGDStep` under smooth proximal-PL. -/
theorem negOrthantPGDIter_sub_le {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L μ fStar : ℝ} (hL : 0 < L)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) (hg : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hlow : ∀ y ∈ nonposOrthant ι, fStar ≤ f y) (hμ : 0 < μ)
    (hpl : ∀ x ∈ nonposOrthant ι, f x - fStar ≤ (2 * μ)⁻¹ * negOrthantPLGap x (g x) μ)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ nonposOrthant ι) (k : ℕ) :
    f ((negOrthantPGDStep g L⁻¹)^[k] x₀) - fStar ≤ (1 - μ / L) ^ k * (f x₀ - fStar) := by
  have hstep : negOrthantPGDStep g L⁻¹ =
      convexPGDStep (nonposOrthant ι) (nonposOrthant_nonempty ι)
        (isClosed_nonposOrthant ι).isComplete (convex_nonposOrthant ι) g L⁻¹ := by
    ext x i
    exact congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) (negOrthantPGDStep_eq_convexPGDStep g L⁻¹ x)
  rw [hstep]
  refine convexPGDIter_sub_le (nonposOrthant ι) (nonposOrthant_nonempty ι)
    (isClosed_nonposOrthant ι).isComplete (convex_nonposOrthant ι) hL hf hg hlow hμ ?_ hx₀ k
  intro x hx
  rw [convexPLGap_nonposOrthant_eq_negOrthantPLGap]
  exact hpl x hx

end NonposOrthant

/-! ### Sharpness counterexample and private non-vacuity check -/

section SharpnessAndNonVacuity

/-- **Sharpness counterexample (necessity of strong convexity `m > 0`):** on `Set.Iic (0 : ℝ)`,
the smooth convex quartic objective `f x = x ^ 4 / 4` (with gradient `x ^ 3` and constrained minimum
`0` at `0`) violates the proximal-PL inequality for every `μ > 0`. -/
theorem not_exists_convexPL_quartic_Iic :
    let f : ℝ → ℝ := fun x ↦ x ^ 4 / 4
    let g : ℝ → ℝ := fun x ↦ x ^ 3
    (∀ y ∈ Iic (0 : ℝ), f 0 ≤ f y) ∧
      ¬ ∃ μ > 0, ∀ x ∈ Iic (0 : ℝ),
        f x - f 0 ≤ (2 * μ)⁻¹ *
          convexPLGap (Iic (0 : ℝ)) Set.nonempty_Iic isClosed_Iic.isComplete (convex_Iic 0)
            x (g x) μ := by
  intro f g
  refine ⟨fun y _ ↦ ?_, ?_⟩
  · dsimp only [f]
    norm_num
    positivity
  rintro ⟨μ, hμ_pos, hpl⟩
  let t : ℝ := -min 1 (Real.sqrt (μ / 4))
  have ht_neg : t < 0 := neg_lt_zero.mpr (lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity)))
  have ht_abs : -t ≤ Real.sqrt (μ / 4) := by
    dsimp [t]
    rw [neg_neg]
    exact min_le_right _ _
  have ht_sq : t ^ 2 ≤ μ / 4 := by
    have h1 : (-t) ^ 2 ≤ Real.sqrt (μ / 4) ^ 2 :=
      pow_le_pow_left₀ (by linarith) ht_abs 2
    rwa [neg_sq, Real.sq_sqrt (by positivity : 0 ≤ μ / 4)] at h1
  have hgap : convexPLGap (Iic (0 : ℝ)) Set.nonempty_Iic isClosed_Iic.isComplete (convex_Iic 0)
      t (g t) μ = t ^ 6 := by
    rw [convexPLGap_Iic_zero_eq_scalarNegOrthantPLGap,
      scalarNegOrthantPLGap_eq_sub_sq t (g t) hμ_pos]
    have hproj_le : t - g t / μ ≤ 0 := by
      have ht_pos : 0 < -t := neg_pos.mpr ht_neg
      have hmul_le : -(t ^ 3) ≤ -t * μ := by
        have : (-t) * t ^ 2 ≤ (-t) * (μ / 4) := mul_le_mul_of_nonneg_left ht_sq ht_pos.le
        nlinarith
      have hdiv : -(t ^ 3) / μ ≤ -t := (div_le_iff₀ hμ_pos).mpr hmul_le
      rw [neg_div] at hdiv
      dsimp only [g]
      linarith
    rw [min_eq_right hproj_le]
    have hμ0 : μ ≠ 0 := hμ_pos.ne'
    dsimp only [g]
    field_simp
    ring
  have hbound := hpl t ht_neg.le
  simp only [f, zero_pow (by decide : 4 ≠ 0), zero_div, sub_zero, hgap] at hbound
  have ht4_pos : 0 < t ^ 4 := even_iff_two_dvd.mpr ⟨2, rfl⟩ |>.pow_pos ht_neg.ne
  have hmul : μ / 2 * t ^ 4 ≤ t ^ 2 * t ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2 * μ)
    have hrhs : (2 * μ) * ((2 * μ)⁻¹ * t ^ 6) = t ^ 2 * t ^ 4 := by
      have h2μ : 2 * μ ≠ 0 := by positivity
      field_simp
    rw [hrhs] at h1
    linarith
  have ht2_ge : μ / 2 ≤ t ^ 2 := le_of_mul_le_mul_right hmul ht4_pos
  linarith

private example :
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2)
    let h : ℝ → ℝ := fun u ↦ (u - 1) ^ 2 / 2
    let gh : ℝ → ℝ := fun u ↦ u - 1
    ∃ μ > 0, ∀ x ∈ nonposOrthant (Fin 2),
      0 ≤ h (D x) - h (D 0) ∧
        h (D x) - h (D 0) ≤ (2 * μ)⁻¹ * negOrthantPLGap x (D.adjoint (gh (D x))) μ := by
  intro D h gh
  have hstrong : StrongConvexOn univ 1 h := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun u : ℝ ↦ h u - (1 : ℝ) / 2 * ‖u‖ ^ 2) = fun u ↦ -u + 1 / 2 := by
      ext u
      simp only [h, Real.norm_eq_abs, sq_abs]
      ring
    rw [heq]
    refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith
  have hderiv : ∀ u : ℝ, HasFDerivAt h (innerSL ℝ (gh u)) u := fun u ↦ by
    have hd : HasDerivAt h (gh u) u := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 u := (hasDerivAt_id u).sub_const 1
      have h2 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2 / 2) ((2 * (u - 1) ^ 1 * 1) / 2) u :=
        (h1.pow 2).div_const 2
      exact h2.congr_deriv (by simp [gh])
    refine hd.hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    change v • gh u = v * gh u
    exact smul_eq_mul v (gh u)
  have hmin : ∀ y ∈ nonposOrthant (Fin 2), h (D 0) ≤ h (D y) := fun y hy ↦ by
    have hy0 := hy 0
    have hy1 := hy 1
    have hDy : D y ≤ 0 := by
      change y 0 + y 1 ≤ 0
      linarith
    simp only [map_zero, h]
    nlinarith
  exact exists_negOrthantPL_of_strongConvexOn_comp D zero_lt_one hstrong hderiv
    (zero_mem_nonposOrthant (Fin 2)) hmin

end SharpnessAndNonVacuity

end PaperLib.Optimization

end
