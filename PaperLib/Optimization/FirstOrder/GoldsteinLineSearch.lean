/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Armijo–Goldstein Line-Search Conditions and Guarded BFGS Trajectories

One-dimensional theory of the Goldstein and symmetric Armijo–Goldstein line-search conditions for
scalar objectives `φ : ℝ → ℝ`, Intermediate Value Theorem existence on brackets and unbounded rays
(including directional slices on real normed spaces), guarded primal BFGS trajectories preserving
positive definiteness and secant identities across steps, and `Fin 2` positive and sharpness
witnesses. All definitions and results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Optimization.SatisfiesGoldstein`: two-sided Goldstein line-search condition for `φ : ℝ → ℝ` with
  parameters `(c₁, c₂)` at step length `α`.
- `Optimization.SatisfiesArmijoGoldstein`: symmetric Armijo–Goldstein condition
  `SatisfiesGoldstein φ c₁ (1 - c₁) α`.
- `Optimization.bfgsDirection`: primal quasi-Newton search direction `-(B⁻¹ *ᵥ g)`.
- `Optimization.bfgsGuardedStep`: one step of curvature-guarded primal BFGS with guard threshold
  `ε`.
- `Optimization.bfgsGuardedIter`: guarded primal BFGS trajectory starting from `(x₀, 1)`.

## Main results

- **Core API, descent, and monotonicity**: `Optimization.satisfiesGoldstein_def`,
  `Optimization.satisfiesGoldstein_iff`, `Optimization.satisfiesArmijoGoldstein_def`,
  `Optimization.satisfiesArmijoGoldstein_iff`, `Optimization.satisfiesGoldstein_iff_of_hasDerivAt`,
  `Optimization.satisfiesArmijoGoldstein_iff_of_hasDerivAt`,
  `Optimization.satisfiesGoldstein_congr`, `Optimization.satisfiesArmijoGoldstein_congr`,
  `Optimization.SatisfiesGoldstein.le_zero`, `Optimization.SatisfiesGoldstein.lt_zero`,
  `Optimization.SatisfiesArmijoGoldstein.le_zero`, `Optimization.SatisfiesArmijoGoldstein.lt_zero`,
  `Optimization.SatisfiesGoldstein.mono_c₁`, `Optimization.SatisfiesGoldstein.mono_c₂`,
  `Optimization.SatisfiesGoldstein.mono`, `Optimization.SatisfiesArmijoGoldstein.mono`.
- **IVT existence theorems**: `Optimization.exists_satisfiesGoldstein_in_Ioc`,
  `Optimization.exists_satisfiesArmijoGoldstein_in_Ioc`,
  `Optimization.exists_satisfiesGoldstein_of_bddBelow`,
  `Optimization.exists_satisfiesArmijoGoldstein_of_bddBelow`,
  `Optimization.exists_satisfiesGoldstein_of_differentiable_of_bddBelow`,
  `Optimization.exists_satisfiesGoldstein_line_of_bddBelow`,
  `Optimization.exists_satisfiesArmijoGoldstein_line_of_bddBelow`.
- **Guarded primal BFGS invariants**: `Optimization.dotProduct_bfgsDirection_lt_zero`,
  `Optimization.dotProduct_neg_bfgsDirection_gt_zero`, `Optimization.bfgsDirection_ne_zero`,
  `Optimization.posDef_bfgsGuardedStep`, `Optimization.bfgsGuardedStep_secant`,
  `Optimization.bfgsGuardedStep_lt_of_satisfiesArmijo`,
  `Optimization.bfgsGuardedStep_lt_of_satisfiesGoldstein`, `Optimization.posDef_bfgsGuardedIter`,
  `Optimization.bfgsGuardedIter_succ_lt_of_satisfiesArmijo`,
  `Optimization.bfgsGuardedIter_succ_lt_of_satisfiesGoldstein`.
- **Witnesses and sharpness counterexamples**: `Optimization.satisfiesGoldstein_sq_sub_one`,
  `Optimization.satisfiesArmijoGoldstein_sq_sub_one`,
  `Optimization.not_exists_satisfiesGoldstein_neg_id`,
  `Optimization.not_exists_satisfiesArmijoGoldstein_neg_id_half`,
  `Optimization.not_exists_satisfiesGoldstein_sq_sub_one_of_gt`,
  `Optimization.not_exists_satisfiesArmijoGoldstein_sq_sub_one_of_half_lt`,
  `Optimization.not_exists_satisfiesGoldstein_sq`,
  `Optimization.exists_finTwo_bfgsGuardedStep_witness`,
  `Optimization.bfgsDirection_sub_ascent_finTwo_witness`.

## References

- A. A. Goldstein, *On Steepest Descent*, J. Soc. Indust. Appl. Math. Ser. A Control **3** (1965),
  147–151, `doi:10.1137/0303013`.
- L. Armijo, *Minimization of functions having Lipschitz continuous first partial derivatives*,
  Pacific J. Math. **16** (1966), no. 1, 1–3, `doi:10.2140/pjm.1966.16.1`.
- R. Fletcher, *A new approach to variable metric algorithms*, Comput. J. **13** (1970), no. 3,
  317–322, `doi:10.1093/comjnl/13.3.317`.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, New York, 2006,
  `doi:10.1007/978-0-387-40065-5`.
- J. M. Ortega and W. C. Rheinboldt, *Iterative Solution of Nonlinear Equations in Several
  Variables*, SIAM, Philadelphia, PA, 2000, `doi:10.1137/1.9780898719468`.

## Tags

line search, Goldstein condition, Armijo-Goldstein condition, BFGS, quasi-Newton, descent method
-/

public section

open Filter Matrix Set
open scoped Topology

namespace Optimization

section Definitions

/-! ### Core definitions, projections, `HasDerivAt` rewrites, and congruence -/

/-- The Goldstein line-search conditions for `φ : ℝ → ℝ` with parameters `(c₁, c₂)` at step
length `α`: Armijo sufficient decrease `φ α ≤ φ 0 + c₁ * α * deriv φ 0` together with the lower
curvature bound `φ 0 + c₂ * α * deriv φ 0 ≤ φ α`. -/
@[expose] def SatisfiesGoldstein (φ : ℝ → ℝ) (c₁ c₂ α : ℝ) : Prop :=
  SatisfiesArmijo φ c₁ α ∧ φ 0 + c₂ * α * deriv φ 0 ≤ φ α

/-- Definitional unfolding of `Optimization.SatisfiesGoldstein`. -/
theorem satisfiesGoldstein_def (φ : ℝ → ℝ) (c₁ c₂ α : ℝ) :
    SatisfiesGoldstein φ c₁ c₂ α =
      (SatisfiesArmijo φ c₁ α ∧ φ 0 + c₂ * α * deriv φ 0 ≤ φ α) := rfl

@[simp, grind =]
theorem satisfiesGoldstein_iff (φ : ℝ → ℝ) (c₁ c₂ α : ℝ) :
    SatisfiesGoldstein φ c₁ c₂ α ↔
      0 < α ∧ φ α ≤ φ 0 + c₁ * α * deriv φ 0 ∧ φ 0 + c₂ * α * deriv φ 0 ≤ φ α := by
  rw [satisfiesGoldstein_def, satisfiesArmijo_iff, and_assoc]

/-- The symmetric Armijo–Goldstein line-search condition for `φ : ℝ → ℝ` with parameter `c₁` at
step length `α`, i.e. `SatisfiesGoldstein φ c₁ (1 - c₁) α`. -/
@[expose] def SatisfiesArmijoGoldstein (φ : ℝ → ℝ) (c₁ α : ℝ) : Prop :=
  SatisfiesGoldstein φ c₁ (1 - c₁) α

/-- Definitional unfolding of `Optimization.SatisfiesArmijoGoldstein`. -/
theorem satisfiesArmijoGoldstein_def (φ : ℝ → ℝ) (c₁ α : ℝ) :
    SatisfiesArmijoGoldstein φ c₁ α = SatisfiesGoldstein φ c₁ (1 - c₁) α := rfl

@[simp, grind =]
theorem satisfiesArmijoGoldstein_iff (φ : ℝ → ℝ) (c₁ α : ℝ) :
    SatisfiesArmijoGoldstein φ c₁ α ↔
      0 < α ∧ φ α ≤ φ 0 + c₁ * α * deriv φ 0 ∧ φ 0 + (1 - c₁) * α * deriv φ 0 ≤ φ α := by
  rw [satisfiesArmijoGoldstein_def, satisfiesGoldstein_iff]

variable {φ ψ : ℝ → ℝ} {c₁ c₂ α d₀ : ℝ}

/-- Extracting the Armijo condition from `SatisfiesGoldstein`. -/
theorem SatisfiesGoldstein.satisfiesArmijo (h : SatisfiesGoldstein φ c₁ c₂ α) :
    SatisfiesArmijo φ c₁ α := h.1

/-- Positivity of the step length `α` from `SatisfiesGoldstein`. -/
theorem SatisfiesGoldstein.pos (h : SatisfiesGoldstein φ c₁ c₂ α) : 0 < α := h.1.pos

/-- The upper Armijo inequality from `SatisfiesGoldstein`. -/
theorem SatisfiesGoldstein.armijo_le (h : SatisfiesGoldstein φ c₁ c₂ α) :
    φ α ≤ φ 0 + c₁ * α * deriv φ 0 := h.1.le

/-- The lower Goldstein inequality from `SatisfiesGoldstein`. -/
theorem SatisfiesGoldstein.goldstein_le (h : SatisfiesGoldstein φ c₁ c₂ α) :
    φ 0 + c₂ * α * deriv φ 0 ≤ φ α := h.2

/-- Viewing `SatisfiesArmijoGoldstein` as `SatisfiesGoldstein φ c₁ (1 - c₁) α`. -/
theorem SatisfiesArmijoGoldstein.satisfiesGoldstein (h : SatisfiesArmijoGoldstein φ c₁ α) :
    SatisfiesGoldstein φ c₁ (1 - c₁) α := h

/-- Extracting the Armijo condition from `SatisfiesArmijoGoldstein`. -/
theorem SatisfiesArmijoGoldstein.satisfiesArmijo (h : SatisfiesArmijoGoldstein φ c₁ α) :
    SatisfiesArmijo φ c₁ α := h.1

/-- Positivity of the step length `α` from `SatisfiesArmijoGoldstein`. -/
theorem SatisfiesArmijoGoldstein.pos (h : SatisfiesArmijoGoldstein φ c₁ α) : 0 < α := h.1.pos

/-- The upper Armijo inequality from `SatisfiesArmijoGoldstein`. -/
theorem SatisfiesArmijoGoldstein.armijo_le (h : SatisfiesArmijoGoldstein φ c₁ α) :
    φ α ≤ φ 0 + c₁ * α * deriv φ 0 := h.1.le

/-- The lower Goldstein inequality from `SatisfiesArmijoGoldstein`. -/
theorem SatisfiesArmijoGoldstein.goldstein_le (h : SatisfiesArmijoGoldstein φ c₁ α) :
    φ 0 + (1 - c₁) * α * deriv φ 0 ≤ φ α := h.2

/-- Rewriting `SatisfiesGoldstein` using an explicit derivative `HasDerivAt φ d₀ 0`. -/
theorem satisfiesGoldstein_iff_of_hasDerivAt (h0 : HasDerivAt φ d₀ 0) :
    SatisfiesGoldstein φ c₁ c₂ α ↔
      0 < α ∧ φ α ≤ φ 0 + c₁ * α * d₀ ∧ φ 0 + c₂ * α * d₀ ≤ φ α := by
  rw [satisfiesGoldstein_iff, h0.deriv]

/-- Rewriting `SatisfiesArmijoGoldstein` using an explicit derivative `HasDerivAt φ d₀ 0`. -/
theorem satisfiesArmijoGoldstein_iff_of_hasDerivAt (h0 : HasDerivAt φ d₀ 0) :
    SatisfiesArmijoGoldstein φ c₁ α ↔
      0 < α ∧ φ α ≤ φ 0 + c₁ * α * d₀ ∧ φ 0 + (1 - c₁) * α * d₀ ≤ φ α := by
  rw [satisfiesArmijoGoldstein_iff, h0.deriv]

/-- Local congruence for `SatisfiesGoldstein` when `φ` and `ψ` agree near `0` and at `α`. -/
theorem satisfiesGoldstein_congr (h0 : φ =ᶠ[𝓝 0] ψ) (hα : φ α = ψ α) :
    SatisfiesGoldstein φ c₁ c₂ α ↔ SatisfiesGoldstein ψ c₁ c₂ α := by
  rw [satisfiesGoldstein_def, satisfiesGoldstein_def, satisfiesArmijo_congr h0 hα,
    h0.eq_of_nhds, h0.deriv_eq, hα]

/-- Local congruence for `SatisfiesArmijoGoldstein` when `φ` and `ψ` agree near `0` and at `α`. -/
theorem satisfiesArmijoGoldstein_congr (h0 : φ =ᶠ[𝓝 0] ψ) (hα : φ α = ψ α) :
    SatisfiesArmijoGoldstein φ c₁ α ↔ SatisfiesArmijoGoldstein ψ c₁ α :=
  satisfiesGoldstein_congr h0 hα

end Definitions

section MonotonicityAndDescent

/-! ### Descent guarantees and parameter monotonicity -/

variable {φ : ℝ → ℝ} {c₁ c₁' c₂ c₂' α : ℝ}

/-- Nonincreasing objective value `φ α ≤ φ 0` from `SatisfiesGoldstein` when `0 ≤ c₁` and
`deriv φ 0 ≤ 0`. -/
theorem SatisfiesGoldstein.le_zero
    (h : SatisfiesGoldstein φ c₁ c₂ α) (hc₁ : 0 ≤ c₁) (hd : deriv φ 0 ≤ 0) : φ α ≤ φ 0 :=
  h.satisfiesArmijo.le_zero hc₁ hd

/-- Strict objective decrease `φ α < φ 0` from `SatisfiesGoldstein` when `0 < c₁` and
`deriv φ 0 < 0`. -/
theorem SatisfiesGoldstein.lt_zero
    (h : SatisfiesGoldstein φ c₁ c₂ α) (hc₁ : 0 < c₁) (hd : deriv φ 0 < 0) : φ α < φ 0 :=
  h.satisfiesArmijo.lt_zero hc₁ hd

/-- Nonincreasing objective value `φ α ≤ φ 0` from `SatisfiesArmijoGoldstein` when `0 ≤ c₁` and
`deriv φ 0 ≤ 0`. -/
theorem SatisfiesArmijoGoldstein.le_zero
    (h : SatisfiesArmijoGoldstein φ c₁ α) (hc₁ : 0 ≤ c₁) (hd : deriv φ 0 ≤ 0) : φ α ≤ φ 0 :=
  h.satisfiesArmijo.le_zero hc₁ hd

/-- Strict objective decrease `φ α < φ 0` from `SatisfiesArmijoGoldstein` when `0 < c₁` and
`deriv φ 0 < 0`. -/
theorem SatisfiesArmijoGoldstein.lt_zero
    (h : SatisfiesArmijoGoldstein φ c₁ α) (hc₁ : 0 < c₁) (hd : deriv φ 0 < 0) : φ α < φ 0 :=
  h.satisfiesArmijo.lt_zero hc₁ hd

/-- Decreasing `c₁` relaxes `SatisfiesGoldstein` whenever `deriv φ 0 ≤ 0`. -/
theorem SatisfiesGoldstein.mono_c₁
    (h : SatisfiesGoldstein φ c₁ c₂ α) (hd : deriv φ 0 ≤ 0) (hc₁ : c₁' ≤ c₁) :
    SatisfiesGoldstein φ c₁' c₂ α :=
  ⟨h.satisfiesArmijo.mono_c₁ hd hc₁, h.goldstein_le⟩

/-- Increasing `c₂` relaxes `SatisfiesGoldstein` whenever `deriv φ 0 ≤ 0`. -/
theorem SatisfiesGoldstein.mono_c₂
    (h : SatisfiesGoldstein φ c₁ c₂ α) (hd : deriv φ 0 ≤ 0) (hc₂ : c₂ ≤ c₂') :
    SatisfiesGoldstein φ c₁ c₂' α := by
  refine ⟨h.satisfiesArmijo, le_trans ?_ h.goldstein_le⟩
  have hmul := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right hc₂ h.pos.le) hd
  linarith

/-- Joint parameter monotonicity for `SatisfiesGoldstein` when `deriv φ 0 ≤ 0`: decreasing `c₁`
and increasing `c₂` preserves the Goldstein conditions. -/
theorem SatisfiesGoldstein.mono
    (h : SatisfiesGoldstein φ c₁ c₂ α) (hd : deriv φ 0 ≤ 0) (hc₁ : c₁' ≤ c₁) (hc₂ : c₂ ≤ c₂') :
    SatisfiesGoldstein φ c₁' c₂' α :=
  (h.mono_c₁ hd hc₁).mono_c₂ hd hc₂

/-- Decreasing `c₁` relaxes `SatisfiesArmijoGoldstein` whenever `deriv φ 0 ≤ 0`. -/
theorem SatisfiesArmijoGoldstein.mono
    (h : SatisfiesArmijoGoldstein φ c₁ α) (hd : deriv φ 0 ≤ 0) (hc₁ : c₁' ≤ c₁) :
    SatisfiesArmijoGoldstein φ c₁' α :=
  h.satisfiesGoldstein.mono hd hc₁ (by linarith)

end MonotonicityAndDescent

section GoldsteinExistence

/-! ### Intermediate Value Theorem existence theorems -/

variable {φ : ℝ → ℝ} {b c₁ c₂ d₀ : ℝ}

/-- **IVT bounded-interval Goldstein existence theorem**: if `0 < b`, `φ` is continuous on `[0, b]`,
`HasDerivAt φ d₀ 0` with `d₀ < 0`, `c₁ < c₂ < 1`, and the Armijo crossing inequality
`φ 0 + c₁ * b * d₀ ≤ φ b` holds at `b`, then there exists `α ∈ (0, b]` satisfying
`SatisfiesGoldstein φ c₁ c₂ α`. -/
theorem exists_satisfiesGoldstein_in_Ioc
    (hb : 0 < b) (hcont : ContinuousOn φ (Set.Icc 0 b))
    (h0 : HasDerivAt φ d₀ 0) (hd0 : d₀ < 0)
    (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) (hbr : φ 0 + c₁ * b * d₀ ≤ φ b) :
    ∃ α ∈ Set.Ioc 0 b, SatisfiesGoldstein φ c₁ c₂ α := by
  -- Step 1: Normalize secants by `t * d₀` and find `a ∈ (0, b)` where `g a > (c₁ + c₂) / 2`.
  let g : ℝ → ℝ := fun t ↦ (φ t - φ 0) / (t * d₀)
  let m : ℝ := (c₁ + c₂) / 2
  have hm_gt : c₁ < m := by dsimp [m]; linarith
  have hm_lt_c₂ : m < c₂ := by dsimp [m]; linarith
  have hm_lt_one : m < 1 := hm_lt_c₂.trans hc₂
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 1) := by
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (0 + t) - φ 0)) (𝓝[>] 0) (𝓝 d₀) := by
      simpa [slope, smul_eq_mul] using h0.tendsto_slope_zero_right
    have hdiv := hslope.div_const d₀
    rw [div_self hd0.ne] at hdiv
    refine hdiv.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
    simp only [g, zero_add]
    ring
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), m < g t := hlim.eventually (lt_mem_nhds hm_lt_one)
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset] at hev
  rcases hev with ⟨δ, hδ_pos, hδ_sub⟩
  let a : ℝ := min (δ / 2) (b / 2)
  have ha_pos : 0 < a := lt_min (half_pos hδ_pos) (half_pos hb)
  have ha_lt_δ : a < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have ha_lt_b : a < b := (min_le_right _ _).trans_lt (half_lt_self hb)
  have hga : m < g a := hδ_sub ⟨ha_pos, ha_lt_δ⟩
  -- Step 2: Use the Armijo crossing at `b` and IVT on `[a, b]` to obtain `g α = m`.
  have hgb : g b ≤ c₁ := by
    have hbd_neg : b * d₀ < 0 := mul_neg_of_pos_of_neg hb hd0
    rw [show g b = (φ b - φ 0) / (b * d₀) from rfl, div_le_iff_of_neg hbd_neg]
    linarith
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    refine ContinuousOn.div
      ((hcont.mono (Set.Icc_subset_Icc_left ha_pos.le)).sub continuousOn_const)
      (continuousOn_id.mul continuousOn_const) ?_
    intro t ht
    exact mul_ne_zero (ha_pos.trans_le ht.1).ne' hd0.ne
  have hm_mem : m ∈ Set.Icc (g b) (g a) := ⟨hgb.trans hm_gt.le, hga.le⟩
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc' ha_lt_b.le hg_cont hm_mem
  -- Step 3: Unpack `g α = m` into the two-sided Goldstein bounds for `(c₁, c₂)`.
  have hα_pos : 0 < α := ha_pos.trans_le hα_mem.1
  have hαd_neg : α * d₀ < 0 := mul_neg_of_pos_of_neg hα_pos hd0
  have hφα : φ α = φ 0 + m * α * d₀ := by
    have hdiv : (φ α - φ 0) / (α * d₀) = m := hα_eq
    have hmul : φ α - φ 0 = m * (α * d₀) := (div_eq_iff hαd_neg.ne).mp hdiv
    linarith
  refine ⟨α, ⟨hα_pos, hα_mem.2⟩, ?_⟩
  rw [satisfiesGoldstein_iff_of_hasDerivAt h0]
  refine ⟨hα_pos, ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonpos_right hm_gt.le hαd_neg.le
    linarith
  · have hmul := mul_le_mul_of_nonpos_right hm_lt_c₂.le hαd_neg.le
    linarith

/-- **IVT bounded-interval Armijo–Goldstein existence theorem**: specialization of
`exists_satisfiesGoldstein_in_Ioc` to `c₂ = 1 - c₁` for `0 < c₁ < 1 / 2`. -/
theorem exists_satisfiesArmijoGoldstein_in_Ioc
    (hb : 0 < b) (hcont : ContinuousOn φ (Set.Icc 0 b))
    (h0 : HasDerivAt φ d₀ 0) (hd0 : d₀ < 0)
    (hc₁ : 0 < c₁) (hc₁_half : c₁ < 1 / 2) (hbr : φ 0 + c₁ * b * d₀ ≤ φ b) :
    ∃ α ∈ Set.Ioc 0 b, SatisfiesArmijoGoldstein φ c₁ α :=
  exists_satisfiesGoldstein_in_Ioc hb hcont h0 hd0 (by linarith) (by linarith) hbr

/-- **Unbounded-ray Goldstein existence theorem**: if `φ` is continuous on `[0, ∞)`,
differentiable at `0` with `deriv φ 0 < 0`, bounded below on `[0, ∞)`, and `0 < c₁ < c₂ < 1`, then
there exists `α > 0` satisfying `SatisfiesGoldstein φ c₁ c₂ α`. -/
theorem exists_satisfiesGoldstein_of_bddBelow
    (hcont : ContinuousOn φ (Set.Ici 0)) (hdiff0 : DifferentiableAt ℝ φ 0)
    (hd0 : deriv φ 0 < 0) (hbdd : BddBelow (φ '' Set.Ici 0))
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) :
    ∃ α > 0, SatisfiesGoldstein φ c₁ c₂ α := by
  obtain ⟨b, hb, hbr⟩ := exists_armijo_bracket_of_bddBelow hbdd hd0 hc₁
  obtain ⟨α, hα_mem, hgold⟩ := exists_satisfiesGoldstein_in_Ioc
    hb (hcont.mono Set.Icc_subset_Ici_self) hdiff0.hasDerivAt hd0 hc₁₂ hc₂ hbr
  exact ⟨α, hα_mem.1, hgold⟩

/-- **Unbounded-ray Armijo–Goldstein existence theorem**: for `0 < c₁ < 1 / 2`, any function
continuous and bounded below on `[0, ∞)` and differentiable at `0` with `deriv φ 0 < 0` admits
`α > 0` satisfying `SatisfiesArmijoGoldstein φ c₁ α`. -/
theorem exists_satisfiesArmijoGoldstein_of_bddBelow
    (hcont : ContinuousOn φ (Set.Ici 0)) (hdiff0 : DifferentiableAt ℝ φ 0)
    (hd0 : deriv φ 0 < 0) (hbdd : BddBelow (φ '' Set.Ici 0))
    (hc₁ : 0 < c₁) (hc₁_half : c₁ < 1 / 2) :
    ∃ α > 0, SatisfiesArmijoGoldstein φ c₁ α :=
  exists_satisfiesGoldstein_of_bddBelow hcont hdiff0 hd0 hbdd hc₁ (by linarith) (by linarith)

/-- Convenience Goldstein existence corollary for globally differentiable functions on `ℝ`. -/
theorem exists_satisfiesGoldstein_of_differentiable_of_bddBelow
    (hdiff : Differentiable ℝ φ) (hbdd : BddBelow (φ '' Set.Ici 0))
    (hd0 : deriv φ 0 < 0) (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) :
    ∃ α > 0, SatisfiesGoldstein φ c₁ c₂ α :=
  exists_satisfiesGoldstein_of_bddBelow
    hdiff.continuous.continuousOn (hdiff 0) hd0 hbdd hc₁ hc₁₂ hc₂

/-- Goldstein existence along a directional ray `t ↦ f (x + t • p)` for a Fréchet
differentiable objective `f : E → ℝ` on any real normed space `E`. -/
theorem exists_satisfiesGoldstein_line_of_bddBelow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x p : E}
    (hf : Differentiable ℝ f) (hbdd : BddBelow ((fun t : ℝ ↦ f (x + t • p)) '' Set.Ici 0))
    (hdesc : fderiv ℝ f x p < 0) (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) :
    ∃ α > 0, SatisfiesGoldstein (fun t : ℝ ↦ f (x + t • p)) c₁ c₂ α := by
  have hcomp : Differentiable ℝ (fun t : ℝ ↦ f (x + t • p)) :=
    hf.comp ((differentiable_const x).add (differentiable_id.smul_const p))
  have hd0 : HasDerivAt (fun t : ℝ ↦ f (x + t • p)) (fderiv ℝ f x p) 0 := by
    have hray : HasDerivAt (fun t : ℝ ↦ x + t • p) p 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add x
    exact (by simpa using (hf x).hasFDerivAt : HasFDerivAt f (fderiv ℝ f x)
      (x + (0 : ℝ) • p)).comp_hasDerivAt 0 hray
  exact exists_satisfiesGoldstein_of_differentiable_of_bddBelow
    hcomp hbdd (by rwa [hd0.deriv]) hc₁ hc₁₂ hc₂

/-- Armijo–Goldstein existence along a directional ray `t ↦ f (x + t • p)` for a Fréchet
differentiable objective `f : E → ℝ` on any real normed space `E` (`0 < c₁ < 1 / 2`). -/
theorem exists_satisfiesArmijoGoldstein_line_of_bddBelow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x p : E}
    (hf : Differentiable ℝ f) (hbdd : BddBelow ((fun t : ℝ ↦ f (x + t • p)) '' Set.Ici 0))
    (hdesc : fderiv ℝ f x p < 0) (hc₁ : 0 < c₁) (hc₁_half : c₁ < 1 / 2) :
    ∃ α > 0, SatisfiesArmijoGoldstein (fun t : ℝ ↦ f (x + t • p)) c₁ α :=
  exists_satisfiesGoldstein_line_of_bddBelow hf hbdd hdesc hc₁ (by linarith) (by linarith)

end GoldsteinExistence

section GuardedBFGS

/-! ### Guarded primal BFGS search directions, steps, trajectories, and invariants -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Primal quasi-Newton search direction `-(B⁻¹ *ᵥ g)` associated with Hessian approximation
`B : Matrix ι ι ℝ` and gradient `g : ι → ℝ`. -/
@[expose] noncomputable def bfgsDirection (B : Matrix ι ι ℝ) (g : ι → ℝ) : ι → ℝ := -(B⁻¹ *ᵥ g)

/-- Definitional unfolding of `Optimization.bfgsDirection`. -/
theorem bfgsDirection_def (B : Matrix ι ι ℝ) (g : ι → ℝ) :
    bfgsDirection B g = -(B⁻¹ *ᵥ g) := rfl

@[simp, grind =]
theorem bfgsDirection_apply (B : Matrix ι ι ℝ) (g : ι → ℝ) (i : ι) :
    bfgsDirection B g i = -(B⁻¹ *ᵥ g) i := rfl

@[simp, grind =]
theorem bfgsDirection_zero (B : Matrix ι ι ℝ) : bfgsDirection B 0 = 0 := by
  simp [bfgsDirection_def]

@[simp, grind =]
theorem bfgsDirection_one (g : ι → ℝ) : bfgsDirection (1 : Matrix ι ι ℝ) g = -g := by
  simp [bfgsDirection_def]

/-- **Strict descent property** of `bfgsDirection`: if `B.PosDef` and `g ≠ 0`, then
`g ⬝ᵥ bfgsDirection B g < 0`. -/
theorem dotProduct_bfgsDirection_lt_zero
    {B : Matrix ι ι ℝ} {g : ι → ℝ} (hB : B.PosDef) (hg : g ≠ 0) :
    g ⬝ᵥ bfgsDirection B g < 0 := by
  rw [bfgsDirection_def]
  exact dotProduct_neg_inv_mulVec_lt_zero hB hg

/-- **Sign-error ascent property**: subtracting `bfgsDirection B g` moves along
`-bfgsDirection B g`, which has strictly positive pairing `0 < g ⬝ᵥ (-bfgsDirection B g)`
whenever `B.PosDef` and `g ≠ 0`. -/
theorem dotProduct_neg_bfgsDirection_gt_zero
    {B : Matrix ι ι ℝ} {g : ι → ℝ} (hB : B.PosDef) (hg : g ≠ 0) :
    0 < g ⬝ᵥ (-bfgsDirection B g) := by
  rw [dotProduct_neg, neg_pos]
  exact dotProduct_bfgsDirection_lt_zero hB hg

/-- Nonvanishing of `bfgsDirection B g` whenever `B.PosDef` and `g ≠ 0`. -/
theorem bfgsDirection_ne_zero
    {B : Matrix ι ι ℝ} {g : ι → ℝ} (hB : B.PosDef) (hg : g ≠ 0) :
    bfgsDirection B g ≠ 0 := by
  intro h0
  have hlt := dotProduct_bfgsDirection_lt_zero hB hg
  rw [h0, dotProduct_zero] at hlt
  exact lt_irrefl 0 hlt

/-- One step of **curvature-guarded primal BFGS** with guard threshold `ε`:
advances `x' = x + η • d` along `d = bfgsDirection B (grad x)`, forms `s = η • d` and
`y = grad x' - grad x`, and updates `B' = bfgsUpdate B s y` if `ε ≤ y ⬝ᵥ s` and `B' = B`
otherwise. -/
@[expose] noncomputable def bfgsGuardedStep (grad : (ι → ℝ) → (ι → ℝ)) (ε : ℝ) (x : ι → ℝ)
    (B : Matrix ι ι ℝ) (η : ℝ) : (ι → ℝ) × Matrix ι ι ℝ :=
  let d := bfgsDirection B (grad x)
  let x' := x + η • d
  let s := η • d
  let y := grad x' - grad x
  let B' := if ε ≤ y ⬝ᵥ s then bfgsUpdate B s y else B
  (x', B')

/-- Definitional unfolding of `Optimization.bfgsGuardedStep`. -/
theorem bfgsGuardedStep_def (grad : (ι → ℝ) → (ι → ℝ)) (ε : ℝ) (x : ι → ℝ)
    (B : Matrix ι ι ℝ) (η : ℝ) :
    bfgsGuardedStep grad ε x B η =
      (x + η • bfgsDirection B (grad x),
        if ε ≤ (grad (x + η • bfgsDirection B (grad x)) - grad x) ⬝ᵥ
            (η • bfgsDirection B (grad x)) then
          bfgsUpdate B (η • bfgsDirection B (grad x))
            (grad (x + η • bfgsDirection B (grad x)) - grad x)
        else B) := rfl

@[simp, grind =]
theorem bfgsGuardedStep_fst (grad : (ι → ℝ) → (ι → ℝ)) (ε : ℝ) (x : ι → ℝ)
    (B : Matrix ι ι ℝ) (η : ℝ) :
    (bfgsGuardedStep grad ε x B η).1 = x + η • bfgsDirection B (grad x) := rfl

/-- Second component of `Optimization.bfgsGuardedStep`. -/
theorem bfgsGuardedStep_snd (grad : (ι → ℝ) → (ι → ℝ)) (ε : ℝ) (x : ι → ℝ)
    (B : Matrix ι ι ℝ) (η : ℝ) :
    (bfgsGuardedStep grad ε x B η).2 =
      if ε ≤ (grad (x + η • bfgsDirection B (grad x)) - grad x) ⬝ᵥ
          (η • bfgsDirection B (grad x)) then
        bfgsUpdate B (η • bfgsDirection B (grad x))
          (grad (x + η • bfgsDirection B (grad x)) - grad x)
      else B := rfl

/-- When the curvature guard `ε ≤ y ⬝ᵥ s` passes, `bfgsGuardedStep` performs `bfgsUpdate`. -/
theorem bfgsGuardedStep_snd_of_le {grad : (ι → ℝ) → (ι → ℝ)} {ε : ℝ} {x : ι → ℝ}
    {B : Matrix ι ι ℝ} {η : ℝ}
    (hcurv : ε ≤ (grad (x + η • bfgsDirection B (grad x)) - grad x) ⬝ᵥ
      (η • bfgsDirection B (grad x))) :
    (bfgsGuardedStep grad ε x B η).2 =
      bfgsUpdate B (η • bfgsDirection B (grad x))
        (grad (x + η • bfgsDirection B (grad x)) - grad x) := by
  simp only [bfgsGuardedStep_snd, hcurv, ↓reduceIte]

/-- When the curvature guard `y ⬝ᵥ s < ε` fails, `bfgsGuardedStep` keeps `B` unchanged. -/
theorem bfgsGuardedStep_snd_of_lt {grad : (ι → ℝ) → (ι → ℝ)} {ε : ℝ} {x : ι → ℝ}
    {B : Matrix ι ι ℝ} {η : ℝ}
    (hcurv : (grad (x + η • bfgsDirection B (grad x)) - grad x) ⬝ᵥ
      (η • bfgsDirection B (grad x)) < ε) :
    (bfgsGuardedStep grad ε x B η).2 = B := by
  simp only [bfgsGuardedStep_snd, not_le.mpr hcurv, ↓reduceIte]

omit [Fintype ι] [DecidableEq ι] in
private lemma ne_zero_of_pos_dotProduct {v w : ι → ℝ} [Fintype ι] (h : 0 < w ⬝ᵥ v) : v ≠ 0 := by
  intro h0
  rw [h0, dotProduct_zero] at h
  exact lt_irrefl 0 h

/-- **Positive definiteness preservation of guarded BFGS**: for any `0 < ε` and `B.PosDef`, the
updated matrix `(bfgsGuardedStep grad ε x B η).2` is positive definite unconditionally (the guard
`0 < ε ≤ y ⬝ᵥ s` guarantees both `s ≠ 0` and `0 < y ⬝ᵥ s` on the update branch). -/
theorem posDef_bfgsGuardedStep
    {grad : (ι → ℝ) → (ι → ℝ)} {ε : ℝ} {x : ι → ℝ} {B : Matrix ι ι ℝ} {η : ℝ}
    (hε : 0 < ε) (hB : B.PosDef) : (bfgsGuardedStep grad ε x B η).2.PosDef := by
  by_cases hcurv : ε ≤ (grad (x + η • bfgsDirection B (grad x)) - grad x) ⬝ᵥ
      (η • bfgsDirection B (grad x))
  · rw [bfgsGuardedStep_snd_of_le hcurv]
    have hys : 0 < (grad (x + η • bfgsDirection B (grad x)) - grad x) ⬝ᵥ
        (η • bfgsDirection B (grad x)) := hε.trans_le hcurv
    exact posDef_bfgsUpdate hB (ne_zero_of_pos_dotProduct hys) hys
  · rw [bfgsGuardedStep_snd_of_lt (not_le.mp hcurv)]
    exact hB

/-- **Secant equation and determinant positivity** on the accepted branch of `bfgsGuardedStep`:
when `0 < ε`, `B.PosDef`, and `ε ≤ y ⬝ᵥ s`, the updated matrix `B'` satisfies `B' *ᵥ s = y` and
`0 < B'.det`. -/
theorem bfgsGuardedStep_secant
    {grad : (ι → ℝ) → (ι → ℝ)} {ε : ℝ} {x : ι → ℝ} {B : Matrix ι ι ℝ} {η : ℝ}
    (hε : 0 < ε) (hB : B.PosDef)
    (hcurv : ε ≤ (grad (x + η • bfgsDirection B (grad x)) - grad x) ⬝ᵥ
      (η • bfgsDirection B (grad x))) :
    (bfgsGuardedStep grad ε x B η).2 *ᵥ (η • bfgsDirection B (grad x)) =
        grad (x + η • bfgsDirection B (grad x)) - grad x ∧
      0 < (bfgsGuardedStep grad ε x B η).2.det := by
  have hys : 0 < (grad (x + η • bfgsDirection B (grad x)) - grad x) ⬝ᵥ
      (η • bfgsDirection B (grad x)) := hε.trans_le hcurv
  have hs : η • bfgsDirection B (grad x) ≠ 0 := ne_zero_of_pos_dotProduct hys
  have hsBs : (η • bfgsDirection B (grad x)) ⬝ᵥ
      (B *ᵥ (η • bfgsDirection B (grad x))) ≠ 0 := by
    simpa only [star_trivial] using (hB.dotProduct_mulVec_pos hs).ne'
  rw [bfgsGuardedStep_snd_of_le hcurv]
  refine ⟨bfgsUpdate_mulVec hsBs hys.ne', ?_⟩
  rw [det_bfgsUpdate hB hs hys.ne']
  exact mul_pos (div_pos hys (by simpa only [star_trivial] using hB.dotProduct_mulVec_pos hs))
    hB.det_pos

/-- **Single-step Armijo objective decrease** for `bfgsGuardedStep`: if `B.PosDef`, `grad x ≠ 0`,
`0 < c₁`, `f` has directional derivative `grad x ⬝ᵥ bfgsDirection B (grad x)` along the search
ray at `0`, and `η` satisfies Armijo decrease with parameter `c₁`, then
`f (bfgsGuardedStep grad ε x B η).1 < f x`. -/
theorem bfgsGuardedStep_lt_of_satisfiesArmijo
    {f : (ι → ℝ) → ℝ} {grad : (ι → ℝ) → (ι → ℝ)} {ε c₁ : ℝ} {x : ι → ℝ}
    {B : Matrix ι ι ℝ} {η : ℝ}
    (hB : B.PosDef) (hg : grad x ≠ 0) (hc₁ : 0 < c₁)
    (hderiv : HasDerivAt (fun t : ℝ ↦ f (x + t • bfgsDirection B (grad x)))
      (grad x ⬝ᵥ bfgsDirection B (grad x)) 0)
    (harm : SatisfiesArmijo (fun t : ℝ ↦ f (x + t • bfgsDirection B (grad x))) c₁ η) :
    f (bfgsGuardedStep grad ε x B η).1 < f x := by
  have hd0 : deriv (fun t : ℝ ↦ f (x + t • bfgsDirection B (grad x))) 0 < 0 := by
    rw [hderiv.deriv]
    exact dotProduct_bfgsDirection_lt_zero hB hg
  simpa [bfgsGuardedStep_fst] using harm.lt_zero hc₁ hd0

/-- **Single-step Goldstein objective decrease** for `bfgsGuardedStep`. -/
theorem bfgsGuardedStep_lt_of_satisfiesGoldstein
    {f : (ι → ℝ) → ℝ} {grad : (ι → ℝ) → (ι → ℝ)} {ε c₁ c₂ : ℝ} {x : ι → ℝ}
    {B : Matrix ι ι ℝ} {η : ℝ}
    (hB : B.PosDef) (hg : grad x ≠ 0) (hc₁ : 0 < c₁)
    (hderiv : HasDerivAt (fun t : ℝ ↦ f (x + t • bfgsDirection B (grad x)))
      (grad x ⬝ᵥ bfgsDirection B (grad x)) 0)
    (hgold : SatisfiesGoldstein (fun t : ℝ ↦ f (x + t • bfgsDirection B (grad x))) c₁ c₂ η) :
    f (bfgsGuardedStep grad ε x B η).1 < f x :=
  bfgsGuardedStep_lt_of_satisfiesArmijo hB hg hc₁ hderiv hgold.satisfiesArmijo

/-- Trajectory generated by `bfgsGuardedStep` starting from `(x₀, 1)` under a state-dependent
step-size schedule `η : ℕ → (ι → ℝ) → Matrix ι ι ℝ → ℝ`. -/
@[expose] noncomputable def bfgsGuardedIter (grad : (ι → ℝ) → (ι → ℝ)) (ε : ℝ)
    (η : ℕ → (ι → ℝ) → Matrix ι ι ℝ → ℝ) (x₀ : ι → ℝ) : ℕ → (ι → ℝ) × Matrix ι ι ℝ
  | 0 => (x₀, 1)
  | k + 1 =>
      let st := bfgsGuardedIter grad ε η x₀ k
      bfgsGuardedStep grad ε st.1 st.2 (η k st.1 st.2)

/-- Initial state `(x₀, 1)` of `Optimization.bfgsGuardedIter`. -/
@[simp, grind =]
theorem bfgsGuardedIter_zero (grad : (ι → ℝ) → (ι → ℝ)) (ε : ℝ)
    (η : ℕ → (ι → ℝ) → Matrix ι ι ℝ → ℝ) (x₀ : ι → ℝ) :
    bfgsGuardedIter grad ε η x₀ 0 = (x₀, 1) := rfl

/-- One-step recurrence for `Optimization.bfgsGuardedIter`. -/
@[simp, grind =]
theorem bfgsGuardedIter_succ (grad : (ι → ℝ) → (ι → ℝ)) (ε : ℝ)
    (η : ℕ → (ι → ℝ) → Matrix ι ι ℝ → ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    bfgsGuardedIter grad ε η x₀ (k + 1) =
      bfgsGuardedStep grad ε
        (bfgsGuardedIter grad ε η x₀ k).1
        (bfgsGuardedIter grad ε η x₀ k).2
        (η k (bfgsGuardedIter grad ε η x₀ k).1 (bfgsGuardedIter grad ε η x₀ k).2) := rfl

/-- **Trajectory positive-definiteness invariant**: whenever `0 < ε`, the Hessian approximation
`(bfgsGuardedIter grad ε η x₀ k).2` is positive definite for every `k : ℕ`. -/
theorem posDef_bfgsGuardedIter
    {grad : (ι → ℝ) → (ι → ℝ)} {ε : ℝ}
    {η : ℕ → (ι → ℝ) → Matrix ι ι ℝ → ℝ} {x₀ : ι → ℝ}
    (hε : 0 < ε) (k : ℕ) : (bfgsGuardedIter grad ε η x₀ k).2.PosDef := by
  induction k with
  | zero =>
      rw [bfgsGuardedIter_zero]
      exact Matrix.PosDef.one
  | succ k ih =>
      rw [bfgsGuardedIter_succ]
      exact posDef_bfgsGuardedStep hε ih

omit [DecidableEq ι] in
private lemma hasDerivAt_ray_of_fderiv_eq_dotProduct
    {f : (ι → ℝ) → ℝ} {x g d : ι → ℝ}
    (hf : DifferentiableAt ℝ f x) (hfg : ∀ v : ι → ℝ, fderiv ℝ f x v = g ⬝ᵥ v) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • d)) (g ⬝ᵥ d) 0 := by
  have hray : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hcomp := (by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f x)
    (x + (0 : ℝ) • d)).comp_hasDerivAt 0 hray
  rwa [hfg d] at hcomp

/-- **Trajectory strict Armijo descent**: if `0 < ε`, `0 < c₁`, `f` is differentiable at iterate
`x_k` with Euclidean gradient `grad x_k ≠ 0`, and `η k x_k B_k` satisfies Armijo along the
search ray `t ↦ f (x_k + t • bfgsDirection B_k (grad x_k))`, then `f x_{k+1} < f x_k`. -/
theorem bfgsGuardedIter_succ_lt_of_satisfiesArmijo
    {f : (ι → ℝ) → ℝ} {grad : (ι → ℝ) → (ι → ℝ)} {ε c₁ : ℝ}
    {η : ℕ → (ι → ℝ) → Matrix ι ι ℝ → ℝ} {x₀ : ι → ℝ} {k : ℕ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (hf : DifferentiableAt ℝ f (bfgsGuardedIter grad ε η x₀ k).1)
    (hfg : ∀ v : ι → ℝ, fderiv ℝ f (bfgsGuardedIter grad ε η x₀ k).1 v =
      grad (bfgsGuardedIter grad ε η x₀ k).1 ⬝ᵥ v)
    (hg : grad (bfgsGuardedIter grad ε η x₀ k).1 ≠ 0)
    (harm : SatisfiesArmijo
      (fun t : ℝ ↦ f ((bfgsGuardedIter grad ε η x₀ k).1 +
        t • bfgsDirection (bfgsGuardedIter grad ε η x₀ k).2
          (grad (bfgsGuardedIter grad ε η x₀ k).1)))
      c₁ (η k (bfgsGuardedIter grad ε η x₀ k).1 (bfgsGuardedIter grad ε η x₀ k).2)) :
    f (bfgsGuardedIter grad ε η x₀ (k + 1)).1 < f (bfgsGuardedIter grad ε η x₀ k).1 := by
  rw [bfgsGuardedIter_succ]
  exact bfgsGuardedStep_lt_of_satisfiesArmijo (posDef_bfgsGuardedIter hε k) hg hc₁
    (hasDerivAt_ray_of_fderiv_eq_dotProduct hf hfg) harm

/-- **Trajectory strict Goldstein descent**: whenever `η k x_k B_k` satisfies Goldstein along the
search ray with `0 < c₁`, `f x_{k+1} < f x_k`. -/
theorem bfgsGuardedIter_succ_lt_of_satisfiesGoldstein
    {f : (ι → ℝ) → ℝ} {grad : (ι → ℝ) → (ι → ℝ)} {ε c₁ c₂ : ℝ}
    {η : ℕ → (ι → ℝ) → Matrix ι ι ℝ → ℝ} {x₀ : ι → ℝ} {k : ℕ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (hf : DifferentiableAt ℝ f (bfgsGuardedIter grad ε η x₀ k).1)
    (hfg : ∀ v : ι → ℝ, fderiv ℝ f (bfgsGuardedIter grad ε η x₀ k).1 v =
      grad (bfgsGuardedIter grad ε η x₀ k).1 ⬝ᵥ v)
    (hg : grad (bfgsGuardedIter grad ε η x₀ k).1 ≠ 0)
    (hgold : SatisfiesGoldstein
      (fun t : ℝ ↦ f ((bfgsGuardedIter grad ε η x₀ k).1 +
        t • bfgsDirection (bfgsGuardedIter grad ε η x₀ k).2
          (grad (bfgsGuardedIter grad ε η x₀ k).1)))
      c₁ c₂ (η k (bfgsGuardedIter grad ε η x₀ k).1 (bfgsGuardedIter grad ε η x₀ k).2)) :
    f (bfgsGuardedIter grad ε η x₀ (k + 1)).1 < f (bfgsGuardedIter grad ε η x₀ k).1 :=
  bfgsGuardedIter_succ_lt_of_satisfiesArmijo hε hc₁ hf hfg hg hgold.satisfiesArmijo

end GuardedBFGS

section Witnesses

/-! ### Concrete positive witnesses and sharpness counterexamples -/

private lemma hasDerivAt_sq (t : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
  have h := (hasDerivAt_id' t).fun_pow 2
  have hd : ((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1 = 2 * t := by ring
  exact hd ▸ h

private lemma hasDerivAt_sq_sub_one (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2) (2 * (t - 1)) t := by
  have h := ((hasDerivAt_id' t).sub_const 1).fun_pow 2
  have hd : ((2 : ℕ) : ℝ) * (t - 1) ^ (2 - 1) * 1 = 2 * (t - 1) := by ring
  exact hd ▸ h

/-- Positive witness: `α = 1` satisfies `SatisfiesGoldstein` on `φ(t) = (t - 1)^2` for all
`c₁ ≤ 1 / 2` and `1 / 2 ≤ c₂`. -/
theorem satisfiesGoldstein_sq_sub_one {c₁ c₂ : ℝ} (hc₁ : c₁ ≤ 1 / 2) (hc₂ : 1 / 2 ≤ c₂) :
    SatisfiesGoldstein (fun t : ℝ ↦ (t - 1) ^ 2) c₁ c₂ 1 := by
  rw [satisfiesGoldstein_iff_of_hasDerivAt (hasDerivAt_sq_sub_one 0)]
  refine ⟨by norm_num, ?_, ?_⟩ <;> norm_num <;> linarith

/-- Positive witness: `α = 1` satisfies `SatisfiesArmijoGoldstein` on `φ(t) = (t - 1)^2` for all
`c₁ ≤ 1 / 2`. -/
theorem satisfiesArmijoGoldstein_sq_sub_one {c₁ : ℝ} (hc₁ : c₁ ≤ 1 / 2) :
    SatisfiesArmijoGoldstein (fun t : ℝ ↦ (t - 1) ^ 2) c₁ 1 :=
  satisfiesGoldstein_sq_sub_one hc₁ (by linarith)

/-- Negative witness (`BddBelow` sharpness): `φ(t) = -t` admits no Goldstein step whenever
`c₂ < 1`. -/
theorem not_exists_satisfiesGoldstein_neg_id {c₁ c₂ : ℝ} (hc₂ : c₂ < 1) :
    ¬ ∃ α, SatisfiesGoldstein (fun t : ℝ ↦ -t) c₁ c₂ α := by
  rintro ⟨α, hg⟩
  have hd0 : HasDerivAt (fun u : ℝ ↦ -u) (-1) 0 := (hasDerivAt_id 0).neg
  rw [satisfiesGoldstein_iff_of_hasDerivAt hd0] at hg
  nlinarith

/-- Negative witness (`BddBelow` sharpness for symmetric Armijo–Goldstein): at `c₁ = 1 / 2`,
`φ(t) = -t` has no `SatisfiesArmijoGoldstein` step. -/
theorem not_exists_satisfiesArmijoGoldstein_neg_id_half :
    ¬ ∃ α, SatisfiesArmijoGoldstein (fun t : ℝ ↦ -t) (1 / 2) α :=
  not_exists_satisfiesGoldstein_neg_id (by norm_num)

/-- Negative witness (`c₁ < c₂` sharpness): on `φ(t) = (t - 1)^2`, no step satisfies Goldstein
whenever `c₂ < c₁`. -/
theorem not_exists_satisfiesGoldstein_sq_sub_one_of_gt {c₁ c₂ : ℝ} (h : c₂ < c₁) :
    ¬ ∃ α, SatisfiesGoldstein (fun t : ℝ ↦ (t - 1) ^ 2) c₁ c₂ α := by
  rintro ⟨α, hg⟩
  rw [satisfiesGoldstein_iff_of_hasDerivAt (hasDerivAt_sq_sub_one 0)] at hg
  rcases hg with ⟨hα, harm, hlow⟩
  have h1 : α ≤ 2 * (1 - c₁) := by nlinarith
  have h2 : 2 * (1 - c₂) ≤ α := by nlinarith
  linarith

/-- Negative witness (`c₁ < 1 / 2` sharpness): on `φ(t) = (t - 1)^2`, no step satisfies
`SatisfiesArmijoGoldstein` whenever `1 / 2 < c₁`. -/
theorem not_exists_satisfiesArmijoGoldstein_sq_sub_one_of_half_lt {c₁ : ℝ} (h : 1 / 2 < c₁) :
    ¬ ∃ α, SatisfiesArmijoGoldstein (fun t : ℝ ↦ (t - 1) ^ 2) c₁ α :=
  not_exists_satisfiesGoldstein_sq_sub_one_of_gt (by linarith)

/-- Negative witness (non-descent direction): `φ(t) = t^2` has `φ'(0) = 0`, so no `α` satisfies
the Goldstein conditions for any `(c₁, c₂)`. -/
theorem not_exists_satisfiesGoldstein_sq (c₁ c₂ : ℝ) :
    ¬ ∃ α, SatisfiesGoldstein (fun t : ℝ ↦ t ^ 2) c₁ c₂ α := by
  rintro ⟨α, hg⟩
  rw [satisfiesGoldstein_iff_of_hasDerivAt (hasDerivAt_sq 0)] at hg
  rcases hg with ⟨hα, harm, _⟩
  nlinarith

private noncomputable abbrev finTwoQuad (x : Fin 2 → ℝ) : ℝ := (1 / 2 : ℝ) * (x 0 ^ 2 + 2 * x 1 ^ 2)

private abbrev finTwoQuadGrad (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 0, 2 * x 1]

private lemma finTwoQuadGrad_one_one_ne_zero : finTwoQuadGrad ![1, 1] ≠ 0 := by
  intro h0
  have hval := congr_fun h0 0
  simp [finTwoQuadGrad] at hval

private lemma bfgsDirection_finTwoQuad_one_one :
    bfgsDirection (1 : Matrix (Fin 2) (Fin 2) ℝ) (finTwoQuadGrad ![1, 1]) = ![-1, -2] := by
  ext i
  fin_cases i <;> simp [finTwoQuadGrad]

private lemma finTwoQuad_ray_eq (t : ℝ) :
    finTwoQuad (![1, 1] + t • ![-1, -2]) = 3 / 2 - 5 * t + 9 / 2 * t ^ 2 := by
  simp only [finTwoQuad, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  ring

/-- Concrete `Fin 2` one-step guarded BFGS witness on `f(x) = (1/2)(x₀² + 2 x₁²)` starting from
`x₀ = ![1, 1]` and `B₀ = I₂` with guard `ε = 1` and step length `η = 1 / 2`: the Armijo–Goldstein
condition holds at `c₁ = 1 / 4`, the curvature guard `ε ≤ y ⬝ᵥ s` passes (`y ⬝ᵥ s = 9 / 4`), the
updated Hessian `B₁` is positive definite and satisfies `B₁ *ᵥ s = y` and `0 < det B₁`, and `f`
strictly decreases from `3 / 2` to `1 / 8`. -/
theorem exists_finTwo_bfgsGuardedStep_witness :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + 2 * x 1 ^ 2)
    let grad : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0, 2 * x 1]
    let x₀ : Fin 2 → ℝ := ![1, 1]
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let d := bfgsDirection B₀ (grad x₀)
    let st := bfgsGuardedStep grad 1 x₀ B₀ (1 / 2)
    let s := (1 / 2 : ℝ) • d
    let y := grad st.1 - grad x₀
    grad x₀ ≠ 0 ∧
      SatisfiesArmijoGoldstein (fun t : ℝ ↦ f (x₀ + t • d)) (1 / 4) (1 / 2) ∧
      (1 : ℝ) ≤ y ⬝ᵥ s ∧
      st.2.PosDef ∧
      st.2 *ᵥ s = y ∧
      0 < st.2.det ∧
      st.1 = ![1 / 2, 0] ∧
      f st.1 < f x₀ := by
  intro f grad x₀ B₀ d st s y
  have hg₀ : grad x₀ ≠ 0 := finTwoQuadGrad_one_one_ne_zero
  have hB₀ : B₀.PosDef := Matrix.PosDef.one
  have hd_eq : d = ![-1, -2] := bfgsDirection_finTwoQuad_one_one
  have hray_eq : (fun t : ℝ ↦ f (x₀ + t • d)) = fun t : ℝ ↦ 3 / 2 - 5 * t + 9 / 2 * t ^ 2 := by
    ext t
    simpa only [f, x₀, hd_eq] using finTwoQuad_ray_eq t
  have hray_d : HasDerivAt (fun t : ℝ ↦ 3 / 2 - 5 * t + 9 / 2 * t ^ 2) (-5) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) - 5 * t) (-5) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (5 : ℝ)).const_sub (3 / 2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ (9 / 2 : ℝ) * t ^ 2) 0 0 := by
      simpa using (hasDerivAt_sq 0).const_mul (9 / 2 : ℝ)
    simpa using h1.fun_add h2
  have hgold : SatisfiesArmijoGoldstein (fun t : ℝ ↦ f (x₀ + t • d)) (1 / 4) (1 / 2) := by
    rw [hray_eq, satisfiesArmijoGoldstein_iff_of_hasDerivAt hray_d]
    norm_num
  have hx₁ : st.1 = ![1 / 2, 0] := by
    ext i
    rw [bfgsGuardedStep_fst]
    fin_cases i
    · simp only [x₀, d, hd_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      norm_num
    · simp only [x₀, d, hd_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      norm_num
  have hys : y ⬝ᵥ s = 9 / 4 := by
    have hy_eq : y = ![-1 / 2, -2] := by
      ext i
      fin_cases i
      · simp only [y, hx₁, grad, x₀, Pi.sub_apply, Matrix.cons_val_zero]
        norm_num
      · simp only [y, hx₁, grad, x₀, Pi.sub_apply, Matrix.cons_val_one]
        norm_num
    have hs_eq : s = ![-1 / 2, -1] := by
      ext i
      fin_cases i
      · simp only [s, d, hd_eq, Pi.smul_apply, smul_eq_mul]
        norm_num
      · simp only [s, d, hd_eq, Pi.smul_apply, smul_eq_mul]
        norm_num
    rw [hy_eq, hs_eq]
    norm_num [dotProduct, Fin.sum_univ_two]
  have hcurv : (1 : ℝ) ≤ y ⬝ᵥ s := by linarith
  have hcurv' : (1 : ℝ) ≤ (grad (x₀ + (1 / 2 : ℝ) • d) - grad x₀) ⬝ᵥ ((1 / 2 : ℝ) • d) := by
    dsimp only [y, s, st] at hcurv
    rwa [bfgsGuardedStep_fst] at hcurv
  have hsec := bfgsGuardedStep_secant (grad := grad) (ε := 1) (x := x₀) (B := B₀) (η := 1 / 2)
    one_pos hB₀ hcurv'
  have hf_lt : f st.1 < f x₀ := by
    rw [hx₁]
    simp only [f, x₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hg₀, hgold, hcurv, posDef_bfgsGuardedStep one_pos hB₀, ?_, hsec.2, hx₁, hf_lt⟩
  have hsec1 := hsec.1
  rw [← bfgsGuardedStep_fst grad 1 x₀ B₀ (1 / 2)] at hsec1
  exact hsec1

/-- Explicit ascent counterexample showing that subtracting `bfgsDirection` (moving along
`-bfgsDirection`) strictly increases `f(x) = (1/2)(x₀² + 2 x₁²)` from `x₀ = ![1, 1]` for every
`η > 0`, and evaluates to `41 / 8 > 3 / 2` at `η = 1 / 2`. -/
theorem bfgsDirection_sub_ascent_finTwo_witness :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + 2 * x 1 ^ 2)
    let grad : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0, 2 * x 1]
    let x₀ : Fin 2 → ℝ := ![1, 1]
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let d := bfgsDirection B₀ (grad x₀)
    0 < grad x₀ ⬝ᵥ (-d) ∧
      (∀ η : ℝ, 0 < η → f x₀ < f (x₀ - η • d)) ∧
      f (x₀ - (1 / 2 : ℝ) • d) = 41 / 8 := by
  intro f grad x₀ B₀ d
  have hB₀ : B₀.PosDef := Matrix.PosDef.one
  have hg₀ : grad x₀ ≠ 0 := finTwoQuadGrad_one_one_ne_zero
  have hd_eq : d = ![-1, -2] := bfgsDirection_finTwoQuad_one_one
  have hsub : ∀ η : ℝ, f (x₀ - η • d) = 3 / 2 + 5 * η + 9 / 2 * η ^ 2 := by
    intro η
    have hpt : x₀ - η • d = ![1, 1] + (-η) • ![-1, -2] := by
      rw [hd_eq, sub_eq_add_neg, neg_smul]
    have hray := finTwoQuad_ray_eq (-η)
    rw [← hpt] at hray
    change f (x₀ - η • d) = 3 / 2 - 5 * (-η) + 9 / 2 * (-η) ^ 2 at hray
    linarith
  have hfx₀ : f x₀ = 3 / 2 := by
    simp only [f, x₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨dotProduct_neg_bfgsDirection_gt_zero hB₀ hg₀, fun η hη ↦ ?_, ?_⟩
  · rw [hsub η, hfx₀]
    nlinarith [sq_nonneg η]
  · rw [hsub (1 / 2)]
    norm_num

end Witnesses

end Optimization
