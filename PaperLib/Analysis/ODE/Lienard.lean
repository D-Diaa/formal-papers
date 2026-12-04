/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Integration of the Cubic Liénard Equation

Reusable theory for the cubic Liénard / Codazzi-like ordinary differential equation
`α''(x) + 6 α(x) α'(x) + 4 α(x)^3 + c^2 α(x) = 0` (`c : ℝ`) on subsets `I ⊆ ℝ`, together with
complete closed-form classification at `c = 0`:

1. **Solution predicate and symmetries**: `ODE.IsCubicLienardSolOn` in normal form
   `HasDerivAt (deriv α) (-6 * α x * deriv α x - 4 * α x ^ 3 - c ^ 2 * α x) x`, closed under
   restriction, agreement on open sets, parameter sign negation `-c`, reflection `x ↦ -α (-x)`,
   and horizontal translation `x ↦ α (x + x₀)`.
2. **Closed-form `c = 0` solution families**: `ODE.cubicLienardRecip` (`1 / (x + c₁)`),
   `ODE.cubicLienardHalfRecip` (`1 / (2 * (x + c₁))`), and `ODE.cubicLienardRational`
   (`(x + c₁) / ((x + c₁)^2 + c₂)`), with direct first and second derivatives and explicit
   denominator guards.
3. **Complete classification and parameter uniqueness (`c = 0`)**: division-free integrating
   factor `E(x) = exp (2 ∫_{x₀}^x α(t) dt)` satisfying `E'''(x) = 0` on open convex `I`, yielding
   quadratic `E(x) = a₀ x^2 + b₀ x + c₀ > 0` and exact `↔` classification into `0`,
   `cubicLienardRecip`, `cubicLienardHalfRecip`, or `cubicLienardRational` (`c₂ ≠ 0`), plus
   uniqueness of normal parameters and mutual exclusivity of families.
4. **Qualitative regimes and Chiellini / Abel phase invariant**: global boundedness
   (`|α x| ≤ (2 * √c₂)⁻¹`, sharp at `±√c₂`) and unique zero for `c₂ > 0`; sign-definiteness vs.
   zero behavior on the punctured components of `(x + c₁)^2 + c₂ = 0` for `c₂ < 0`; and the exact
   integrating-factor quadratic invariant `(E')^2 - 2 E E'' = const` (equivalently
   `E^2 (α' + α^2) = const`).
5. **Domain-authentic witnesses**: all four `c = 0` families, negative witness `x ↦ 1`, and a
   connectedness sharpness witness on `{0}ᶜ`.

## Main definitions

* `ODE.IsCubicLienardSolOn`, `ODE.isCubicLienardSolOn_def`, `ODE.isCubicLienardSolOn_iff`,
  `ODE.isCubicLienardSolOn_empty`, `ODE.isCubicLienardSolOn_zero`, `ODE.IsCubicLienardSolOn.mono`,
  `ODE.IsCubicLienardSolOn.congr_of_isOpen`, `ODE.isCubicLienardSolOn_neg_param_iff`,
  `ODE.IsCubicLienardSolOn.neg_comp_neg`, `ODE.IsCubicLienardSolOn.comp_add_const`.
* `ODE.cubicLienardRecip`, `ODE.cubicLienardRecip_def`, `ODE.cubicLienardRecip_apply`,
  `ODE.hasDerivAt_cubicLienardRecip`, `ODE.hasDerivAt_deriv_cubicLienardRecip`,
  `ODE.isCubicLienardSolOn_cubicLienardRecip`.
* `ODE.cubicLienardHalfRecip`, `ODE.cubicLienardHalfRecip_def`, `ODE.cubicLienardHalfRecip_apply`,
  `ODE.hasDerivAt_cubicLienardHalfRecip`, `ODE.hasDerivAt_deriv_cubicLienardHalfRecip`,
  `ODE.isCubicLienardSolOn_cubicLienardHalfRecip`.
* `ODE.cubicLienardRational`, `ODE.cubicLienardRational_def`, `ODE.cubicLienardRational_apply`,
  `ODE.cubicLienardRational_zero_right`, `ODE.hasDerivAt_cubicLienardRational`,
  `ODE.hasDerivAt_deriv_cubicLienardRational`, `ODE.isCubicLienardSolOn_cubicLienardRational`,
  `ODE.isCubicLienardSolOn_cubicLienardRational_of_pos`.

## Main results

* `ODE.isCubicLienardSolOn_zero_iff_classified`: complete classification on open convex `I ⊆ ℝ`.
* `ODE.eq_of_eqOn_cubicLienardRecip`, `ODE.eq_of_eqOn_cubicLienardHalfRecip`,
  `ODE.eq_of_eqOn_cubicLienardRational`, `ODE.not_eqOn_zero_of_recip`,
  `ODE.not_eqOn_zero_of_halfRecip`, `ODE.not_eqOn_zero_of_rational`,
  `ODE.not_eqOn_recip_halfRecip`, `ODE.not_eqOn_rational_recip`,
  `ODE.not_eqOn_rational_halfRecip`: uniqueness of normal parameters and mutual exclusivity.
* `ODE.abs_cubicLienardRational_le`, `ODE.abs_cubicLienardRational_at_sqrt`,
  `ODE.cubicLienardRational_eq_zero_iff`, `ODE.cubicLienardRational_pos_of_sq_gt`,
  `ODE.cubicLienardRational_neg_of_sq_gt`, `ODE.hasDerivAt_chiellini_quadratic_invariant`,
  `ODE.hasDerivAt_chiellini_solution_invariant`.
* `ODE.isCubicLienardSolOn_witness_recip`, `ODE.isCubicLienardSolOn_witness_halfRecip`,
  `ODE.isCubicLienardSolOn_witness_rational_pos`, `ODE.isCubicLienardSolOn_witness_rational_neg`,
  `ODE.not_isCubicLienardSolOn_const_one`, `ODE.isCubicLienardSolOn_piecewise_compl_zero`,
  `ODE.not_classified_piecewise_compl_zero`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace ODE

/-! ### 1. Solution Predicate and Symmetries -/

section Predicate

/-- Classical `C²` solution predicate on `I ⊆ ℝ` for the cubic Liénard / Codazzi-like equation
`α''(x) + 6 α(x) α'(x) + 4 α(x)^3 + c^2 α(x) = 0`, written in normal form
`α''(x) = -6 α(x) α'(x) - 4 α(x)^3 - c^2 α(x)`. -/
def IsCubicLienardSolOn (I : Set ℝ) (c : ℝ) (α : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, DifferentiableAt ℝ α x ∧
    HasDerivAt (deriv α) (-6 * α x * deriv α x - 4 * α x ^ 3 - c ^ 2 * α x) x

/-- Explicit defining formula for `ODE.IsCubicLienardSolOn`. -/
theorem isCubicLienardSolOn_def (I : Set ℝ) (c : ℝ) (α : ℝ → ℝ) :
    IsCubicLienardSolOn I c α =
      (∀ x ∈ I, DifferentiableAt ℝ α x ∧
        HasDerivAt (deriv α) (-6 * α x * deriv α x - 4 * α x ^ 3 - c ^ 2 * α x) x) := rfl

@[grind =]
theorem isCubicLienardSolOn_iff {I : Set ℝ} {c : ℝ} {α : ℝ → ℝ} :
    IsCubicLienardSolOn I c α ↔
      ∀ x ∈ I, DifferentiableAt ℝ α x ∧
        HasDerivAt (deriv α) (-6 * α x * deriv α x - 4 * α x ^ 3 - c ^ 2 * α x) x :=
  Iff.rfl

@[simp]
theorem isCubicLienardSolOn_empty (c : ℝ) (α : ℝ → ℝ) : IsCubicLienardSolOn ∅ c α :=
  fun _ hx ↦ hx.elim

@[simp]
theorem isCubicLienardSolOn_zero (I : Set ℝ) (c : ℝ) : IsCubicLienardSolOn I c 0 := fun x _ ↦ by
  have hd : deriv (0 : ℝ → ℝ) = fun _ ↦ 0 := funext fun _ ↦ by simp
  refine ⟨differentiableAt_const (0 : ℝ), ?_⟩
  rw [hd]
  simpa using hasDerivAt_const x (0 : ℝ)

/-- Restriction of a cubic Liénard solution to a subset `J ⊆ I`. -/
theorem IsCubicLienardSolOn.mono {I J : Set ℝ} (hJI : J ⊆ I) {c : ℝ} {α : ℝ → ℝ}
    (hα : IsCubicLienardSolOn I c α) : IsCubicLienardSolOn J c α :=
  fun x hx ↦ hα x (hJI hx)

/-- Two functions agreeing on an open set `I` simultaneously solve the cubic Liénard equation
on `I`. -/
theorem IsCubicLienardSolOn.congr_of_isOpen {I : Set ℝ} (hI : IsOpen I) {c : ℝ}
    {α₁ α₂ : ℝ → ℝ} (hEq : Set.EqOn α₁ α₂ I) (hα : IsCubicLienardSolOn I c α₁) :
    IsCubicLienardSolOn I c α₂ := fun x hx ↦ by
  have hev : α₂ =ᶠ[𝓝 x] α₁ :=
    Filter.mem_of_superset (hI.mem_nhds hx) fun t ht ↦ (hEq ht).symm
  have hev' : deriv α₂ =ᶠ[𝓝 x] deriv α₁ := by
    filter_upwards [hI.mem_nhds hx] with t ht
    exact (show α₂ =ᶠ[𝓝 t] α₁ from
      Filter.mem_of_superset (hI.mem_nhds ht) fun s hs ↦ (hEq hs).symm).deriv_eq
  refine ⟨(hα x hx).1.hasDerivAt.congr_of_eventuallyEq hev |>.differentiableAt, ?_⟩
  rw [← hEq hx, hev.deriv_eq]
  exact (hα x hx).2.congr_of_eventuallyEq hev'

/-- Parameter sign negation leaves `ODE.IsCubicLienardSolOn` invariant. -/
@[simp]
theorem isCubicLienardSolOn_neg_param_iff {I : Set ℝ} {c : ℝ} {α : ℝ → ℝ} :
    IsCubicLienardSolOn I (-c) α ↔ IsCubicLienardSolOn I c α := by
  simp [isCubicLienardSolOn_iff]

/-- Odd-reflection invariance: if `α` solves the cubic Liénard equation on `I`, then
`x ↦ -α (-x)` solves it on `{x | -x ∈ I}`. -/
theorem IsCubicLienardSolOn.neg_comp_neg {I : Set ℝ} {c : ℝ} {α : ℝ → ℝ}
    (hα : IsCubicLienardSolOn I c α) :
    IsCubicLienardSolOn (Neg.neg ⁻¹' I) c (fun x ↦ -α (-x)) := fun x hx ↦ by
  have hnx : -x ∈ I := hx
  have h1 : HasDerivAt (fun s : ℝ ↦ -α (-s)) (deriv α (-x)) x := by
    have hcomp : HasDerivAt (fun s : ℝ ↦ α (-s)) ((-1 : ℝ) • deriv α (-x)) x :=
      ((hα (-x) hnx).1.hasDerivAt.scomp x (hasDerivAt_neg x))
    refine hcomp.neg.congr_deriv ?_
    simp
  have hd : deriv (fun t : ℝ ↦ -α (-t)) = fun s : ℝ ↦ deriv α (-s) := by
    ext s
    rw [deriv.fun_neg, deriv_comp_neg α s, neg_neg]
  refine ⟨h1.differentiableAt, ?_⟩
  have h2 : HasDerivAt (fun s : ℝ ↦ deriv α (-s))
      ((-1 : ℝ) • (-6 * α (-x) * deriv α (-x) - 4 * α (-x) ^ 3 - c ^ 2 * α (-x))) x :=
    (hα (-x) hnx).2.scomp x (hasDerivAt_neg x)
  rw [hd]
  refine h2.congr_deriv ?_
  simp only [smul_eq_mul]
  ring

/-- Horizontal shift invariance: if `α` solves the cubic Liénard equation on `I`, then
`x ↦ α (x + x₀)` solves it on `{x | x + x₀ ∈ I}`. -/
theorem IsCubicLienardSolOn.comp_add_const {I : Set ℝ} {c : ℝ} (x₀ : ℝ) {α : ℝ → ℝ}
    (hα : IsCubicLienardSolOn I c α) :
    IsCubicLienardSolOn ((· + x₀) ⁻¹' I) c (fun x ↦ α (x + x₀)) := fun x hx ↦ by
  have hshift : x + x₀ ∈ I := hx
  have h1 : HasDerivAt (fun s : ℝ ↦ α (s + x₀)) (deriv α (x + x₀)) x :=
    (hα (x + x₀) hshift).1.hasDerivAt.comp_add_const x x₀
  have hd : deriv (fun t : ℝ ↦ α (t + x₀)) = fun s : ℝ ↦ deriv α (s + x₀) :=
    funext fun s ↦ deriv_comp_add_const α x₀ s
  refine ⟨h1.differentiableAt, ?_⟩
  have h2 : HasDerivAt (fun s : ℝ ↦ deriv α (s + x₀))
      (-6 * α (x + x₀) * deriv α (x + x₀) - 4 * α (x + x₀) ^ 3 - c ^ 2 * α (x + x₀)) x :=
    (hα (x + x₀) hshift).2.comp_add_const x x₀
  rw [hd]
  exact h2

end Predicate

/-! ### 2. Closed-Form `c = 0` Solution Families -/

section Families

/-- Special type I closed-form solution `(x + c₁)⁻¹` to the `c = 0` cubic Liénard equation. -/
noncomputable def cubicLienardRecip (c₁ x : ℝ) : ℝ := 1 / (x + c₁)

/-- Explicit defining formula for `ODE.cubicLienardRecip`. -/
theorem cubicLienardRecip_def (c₁ x : ℝ) :
    cubicLienardRecip c₁ x = 1 / (x + c₁) := rfl

@[simp, grind =]
theorem cubicLienardRecip_apply (c₁ x : ℝ) :
    cubicLienardRecip c₁ x = (x + c₁)⁻¹ := one_div (x + c₁)

/-- First derivative of `ODE.cubicLienardRecip c₁` away from `x + c₁ = 0`. -/
theorem hasDerivAt_cubicLienardRecip (c₁ : ℝ) {x : ℝ} (hx : x + c₁ ≠ 0) :
    HasDerivAt (cubicLienardRecip c₁) (-(x + c₁) ^ 2)⁻¹ x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t + c₁) 1 x := (hasDerivAt_id x).add_const c₁
  have hinv : HasDerivAt (fun t : ℝ ↦ (t + c₁)⁻¹) (-1 / (x + c₁) ^ 2) x := hlin.fun_inv hx
  refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · exact cubicLienardRecip_apply c₁ t
  · rw [neg_div, one_div, ← inv_neg]

/-- Second derivative of `ODE.cubicLienardRecip c₁` matching the `c = 0` cubic Liénard normal
form away from `x + c₁ = 0`. -/
theorem hasDerivAt_deriv_cubicLienardRecip (c₁ : ℝ) {x : ℝ} (hx : x + c₁ ≠ 0) :
    HasDerivAt (deriv (cubicLienardRecip c₁))
      (-6 * cubicLienardRecip c₁ x * deriv (cubicLienardRecip c₁) x -
        4 * cubicLienardRecip c₁ x ^ 3) x := by
  have hev : deriv (cubicLienardRecip c₁) =ᶠ[𝓝 x] fun t ↦ -(t + c₁) ^ (-2 : ℤ) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t + c₁) x :=
      (continuous_id.add continuous_const).continuousAt
    filter_upwards [hcont.eventually_ne hx] with t ht
    rw [(hasDerivAt_cubicLienardRecip c₁ ht).deriv, zpow_neg, zpow_two, inv_neg, sq]
  have hlin : HasDerivAt (fun t : ℝ ↦ t + c₁) 1 x := (hasDerivAt_id x).add_const c₁
  have hpow : HasDerivAt (fun t : ℝ ↦ (t + c₁) ^ (-2 : ℤ))
      (((-2 : ℤ) : ℝ) * (x + c₁) ^ (-2 - 1 : ℤ) * 1) x := by
    have hzp := (hasDerivAt_zpow (-2) (x + c₁) (Or.inl hx)).comp x hlin
    simpa [Function.comp_def] using hzp
  have hderiv := hpow.neg.congr_of_eventuallyEq hev
  rw [(hasDerivAt_cubicLienardRecip c₁ hx).deriv, cubicLienardRecip_apply]
  refine hderiv.congr_deriv ?_
  have hz3 : (x + c₁) ^ (-2 - 1 : ℤ) = ((x + c₁) ^ 3)⁻¹ := by
    have h : (-2 - 1 : ℤ) = -(3 : ℤ) := by norm_num
    rw [h, zpow_neg]
    norm_cast
  rw [hz3]
  field_simp [hx]
  ring

/-- `ODE.cubicLienardRecip c₁` solves the `c = 0` cubic Liénard equation on any domain where
`x + c₁ ≠ 0`. -/
theorem isCubicLienardSolOn_cubicLienardRecip {I : Set ℝ} (c₁ : ℝ)
    (hI : ∀ x ∈ I, x + c₁ ≠ 0) :
    IsCubicLienardSolOn I 0 (cubicLienardRecip c₁) := fun x hx ↦ by
  refine ⟨(hasDerivAt_cubicLienardRecip c₁ (hI x hx)).differentiableAt, ?_⟩
  simpa using hasDerivAt_deriv_cubicLienardRecip c₁ (hI x hx)

/-- Special type II closed-form solution `(2 * (x + c₁))⁻¹` to the `c = 0` cubic Liénard
equation. -/
noncomputable def cubicLienardHalfRecip (c₁ x : ℝ) : ℝ := 1 / (2 * (x + c₁))

/-- Explicit defining formula for `ODE.cubicLienardHalfRecip`. -/
theorem cubicLienardHalfRecip_def (c₁ x : ℝ) :
    cubicLienardHalfRecip c₁ x = 1 / (2 * (x + c₁)) := rfl

@[simp, grind =]
theorem cubicLienardHalfRecip_apply (c₁ x : ℝ) :
    cubicLienardHalfRecip c₁ x = (2 * (x + c₁))⁻¹ := one_div (2 * (x + c₁))

/-- First derivative of `ODE.cubicLienardHalfRecip c₁` away from `x + c₁ = 0`. -/
theorem hasDerivAt_cubicLienardHalfRecip (c₁ : ℝ) {x : ℝ} (hx : x + c₁ ≠ 0) :
    HasDerivAt (cubicLienardHalfRecip c₁) (-(2 * (x + c₁) ^ 2))⁻¹ x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (t + c₁)) 2 x := by
    simpa using ((hasDerivAt_id x).add_const c₁).const_mul 2
  have hne : 2 * (x + c₁) ≠ 0 := mul_ne_zero two_ne_zero hx
  have hinv : HasDerivAt (fun t : ℝ ↦ (2 * (t + c₁))⁻¹) (-2 / (2 * (x + c₁)) ^ 2) x :=
    hlin.fun_inv hne
  refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · exact cubicLienardHalfRecip_apply c₁ t
  · field_simp [hx]

/-- Second derivative of `ODE.cubicLienardHalfRecip c₁` matching the `c = 0` cubic Liénard normal
form away from `x + c₁ = 0`. -/
theorem hasDerivAt_deriv_cubicLienardHalfRecip (c₁ : ℝ) {x : ℝ} (hx : x + c₁ ≠ 0) :
    HasDerivAt (deriv (cubicLienardHalfRecip c₁))
      (-6 * cubicLienardHalfRecip c₁ x * deriv (cubicLienardHalfRecip c₁) x -
        4 * cubicLienardHalfRecip c₁ x ^ 3) x := by
  have hev : deriv (cubicLienardHalfRecip c₁) =ᶠ[𝓝 x]
      fun t ↦ (-1 / 2 : ℝ) * (t + c₁) ^ (-2 : ℤ) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t + c₁) x :=
      (continuous_id.add continuous_const).continuousAt
    filter_upwards [hcont.eventually_ne hx] with t ht
    rw [(hasDerivAt_cubicLienardHalfRecip c₁ ht).deriv, zpow_neg, zpow_two, sq]
    field_simp [ht]
  have hlin : HasDerivAt (fun t : ℝ ↦ t + c₁) 1 x := (hasDerivAt_id x).add_const c₁
  have hpow : HasDerivAt (fun t : ℝ ↦ (t + c₁) ^ (-2 : ℤ))
      (((-2 : ℤ) : ℝ) * (x + c₁) ^ (-2 - 1 : ℤ) * 1) x := by
    have hzp := (hasDerivAt_zpow (-2) (x + c₁) (Or.inl hx)).comp x hlin
    simpa [Function.comp_def] using hzp
  have hderiv := (hpow.const_mul (-1 / 2 : ℝ)).congr_of_eventuallyEq hev
  rw [(hasDerivAt_cubicLienardHalfRecip c₁ hx).deriv, cubicLienardHalfRecip_apply]
  refine hderiv.congr_deriv ?_
  have hz3 : (x + c₁) ^ (-2 - 1 : ℤ) = ((x + c₁) ^ 3)⁻¹ := by
    have h : (-2 - 1 : ℤ) = -(3 : ℤ) := by norm_num
    rw [h, zpow_neg]
    norm_cast
  rw [hz3]
  field_simp [hx]
  ring

/-- `ODE.cubicLienardHalfRecip c₁` solves the `c = 0` cubic Liénard equation on any domain where
`x + c₁ ≠ 0`. -/
theorem isCubicLienardSolOn_cubicLienardHalfRecip {I : Set ℝ} (c₁ : ℝ)
    (hI : ∀ x ∈ I, x + c₁ ≠ 0) :
    IsCubicLienardSolOn I 0 (cubicLienardHalfRecip c₁) := fun x hx ↦ by
  refine ⟨(hasDerivAt_cubicLienardHalfRecip c₁ (hI x hx)).differentiableAt, ?_⟩
  simpa using hasDerivAt_deriv_cubicLienardHalfRecip c₁ (hI x hx)

/-- General rational solution family `(x + c₁) / ((x + c₁)^2 + c₂)` to the `c = 0` cubic
Liénard equation (with `c₂ = 0` recovering `ODE.cubicLienardRecip c₁` when `x + c₁ ≠ 0`). -/
noncomputable def cubicLienardRational (c₁ c₂ x : ℝ) : ℝ :=
  (x + c₁) / ((x + c₁) ^ 2 + c₂)

/-- Explicit defining formula for `ODE.cubicLienardRational`. -/
theorem cubicLienardRational_def (c₁ c₂ x : ℝ) :
    cubicLienardRational c₁ c₂ x = (x + c₁) / ((x + c₁) ^ 2 + c₂) := rfl

@[simp, grind =]
theorem cubicLienardRational_apply (c₁ c₂ x : ℝ) :
    cubicLienardRational c₁ c₂ x = (x + c₁) / ((x + c₁) ^ 2 + c₂) := rfl

/-- Specialization of `ODE.cubicLienardRational` at `c₂ = 0` away from `x + c₁ = 0`. -/
theorem cubicLienardRational_zero_right (c₁ : ℝ) {x : ℝ} (hx : x + c₁ ≠ 0) :
    cubicLienardRational c₁ 0 x = cubicLienardRecip c₁ x := by
  simp only [cubicLienardRational_apply, cubicLienardRecip_apply, add_zero, sq]
  field_simp [hx]

/-- First derivative of `ODE.cubicLienardRational c₁ c₂` whenever `(x + c₁)^2 + c₂ ≠ 0`. -/
theorem hasDerivAt_cubicLienardRational (c₁ c₂ : ℝ) {x : ℝ} (hx : (x + c₁) ^ 2 + c₂ ≠ 0) :
    HasDerivAt (cubicLienardRational c₁ c₂)
      ((c₂ - (x + c₁) ^ 2) / ((x + c₁) ^ 2 + c₂) ^ 2) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ t + c₁) 1 x := (hasDerivAt_id x).add_const c₁
  have hden : HasDerivAt (fun t : ℝ ↦ (t + c₁) ^ 2 + c₂) (2 * (x + c₁) ^ 1 * 1) x :=
    ((hnum.fun_pow 2).add_const c₂)
  refine (hnum.fun_div hden hx).congr_deriv ?_
  ring

/-- Second derivative of `ODE.cubicLienardRational c₁ c₂` matching the `c = 0` cubic Liénard
normal form whenever `(x + c₁)^2 + c₂ ≠ 0`. -/
theorem hasDerivAt_deriv_cubicLienardRational (c₁ c₂ : ℝ) {x : ℝ}
    (hx : (x + c₁) ^ 2 + c₂ ≠ 0) :
    HasDerivAt (deriv (cubicLienardRational c₁ c₂))
      (-6 * cubicLienardRational c₁ c₂ x * deriv (cubicLienardRational c₁ c₂) x -
        4 * cubicLienardRational c₁ c₂ x ^ 3) x := by
  have hcont : ContinuousAt (fun t : ℝ ↦ (t + c₁) ^ 2 + c₂) x :=
    (((continuous_id.add continuous_const).pow 2).add continuous_const).continuousAt
  have hev : deriv (cubicLienardRational c₁ c₂) =ᶠ[𝓝 x]
      fun t ↦ (c₂ - (t + c₁) ^ 2) / ((t + c₁) ^ 2 + c₂) ^ 2 := by
    filter_upwards [hcont.eventually_ne hx] with t ht
    exact (hasDerivAt_cubicLienardRational c₁ c₂ ht).deriv
  have hlin : HasDerivAt (fun t : ℝ ↦ t + c₁) 1 x := (hasDerivAt_id x).add_const c₁
  have htop : HasDerivAt (fun t : ℝ ↦ c₂ - (t + c₁) ^ 2) (0 - 2 * (x + c₁) ^ 1 * 1) x :=
    (hasDerivAt_const x c₂).fun_sub (hlin.fun_pow 2)
  have hbot : HasDerivAt (fun t : ℝ ↦ ((t + c₁) ^ 2 + c₂) ^ 2)
      (2 * ((x + c₁) ^ 2 + c₂) ^ 1 * (2 * (x + c₁) ^ 1 * 1)) x :=
    ((hlin.fun_pow 2).add_const c₂).fun_pow 2
  have hquo := (htop.fun_div hbot (pow_ne_zero 2 hx)).congr_of_eventuallyEq hev
  rw [(hasDerivAt_cubicLienardRational c₁ c₂ hx).deriv, cubicLienardRational_apply]
  refine hquo.congr_deriv ?_
  field_simp [hx]
  ring

/-- `ODE.cubicLienardRational c₁ c₂` solves the `c = 0` cubic Liénard equation on any domain where
`(x + c₁)^2 + c₂ ≠ 0`. -/
theorem isCubicLienardSolOn_cubicLienardRational {I : Set ℝ} (c₁ c₂ : ℝ)
    (hI : ∀ x ∈ I, (x + c₁) ^ 2 + c₂ ≠ 0) :
    IsCubicLienardSolOn I 0 (cubicLienardRational c₁ c₂) := fun x hx ↦ by
  refine ⟨(hasDerivAt_cubicLienardRational c₁ c₂ (hI x hx)).differentiableAt, ?_⟩
  simpa using hasDerivAt_deriv_cubicLienardRational c₁ c₂ (hI x hx)

/-- When `c₂ > 0`, `ODE.cubicLienardRational c₁ c₂` is a global `c = 0` cubic Liénard solution on
every subset `I ⊆ ℝ` (in particular on `Set.univ`). -/
theorem isCubicLienardSolOn_cubicLienardRational_of_pos (I : Set ℝ) (c₁ : ℝ) {c₂ : ℝ}
    (hc₂ : 0 < c₂) : IsCubicLienardSolOn I 0 (cubicLienardRational c₁ c₂) :=
  isCubicLienardSolOn_cubicLienardRational c₁ c₂ fun x _ ↦ by positivity

end Families

/-! ### 3. Integrating-Factor Reduction and Complete `c = 0` Classification -/

section Classification

/-- Division-free exponential integrating factor `E(x) = exp (2 * ∫_{x₀}^x α(t) dt)` along a
convex domain `I`. -/
private noncomputable def cubicLienardIntFactor (α : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  Real.exp (2 * ∫ t in x₀..x, α t)

private theorem cubicLienardIntFactor_pos (α : ℝ → ℝ) (x₀ x : ℝ) :
    0 < cubicLienardIntFactor α x₀ x := Real.exp_pos _

private theorem hasDerivAt_cubicLienardIntFactor {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {α : ℝ → ℝ} (hα : IsCubicLienardSolOn I 0 α)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ I) (hx : x ∈ I) :
    HasDerivAt (cubicLienardIntFactor α x₀)
      (2 * α x * cubicLienardIntFactor α x₀ x) x := by
  have hcont : ContinuousOn α I := fun t ht ↦ (hα t ht).1.continuousAt.continuousWithinAt
  have hint : IntervalIntegrable α MeasureTheory.volume x₀ x :=
    (hcont.mono (hI_conv.ordConnected.uIcc_subset hx₀ hx)).intervalIntegrable
  have hmeas := hcont.stronglyMeasurableAtFilter hI_open x hx (μ := MeasureTheory.volume)
  have hftc : HasDerivAt (fun u ↦ ∫ t in x₀..u, α t) (α x) x :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas (hcont.continuousAt (hI_open.mem_nhds hx))
  have hexp : HasDerivAt (fun u ↦ Real.exp (2 * ∫ t in x₀..u, α t))
      (Real.exp (2 * ∫ t in x₀..x, α t) * (2 * α x)) x :=
    (hftc.const_mul 2).exp
  refine hexp.congr_deriv ?_
  dsimp only [cubicLienardIntFactor]
  ring

private theorem hasDerivAt_deriv_cubicLienardIntFactor {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {α : ℝ → ℝ} (hα : IsCubicLienardSolOn I 0 α)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ I) (hx : x ∈ I) :
    HasDerivAt (deriv (cubicLienardIntFactor α x₀))
      (2 * (deriv α x + 2 * α x ^ 2) * cubicLienardIntFactor α x₀ x) x := by
  have hev : deriv (cubicLienardIntFactor α x₀) =ᶠ[𝓝 x]
      fun t ↦ 2 * α t * cubicLienardIntFactor α x₀ t := by
    filter_upwards [hI_open.mem_nhds hx] with t ht
    exact (hasDerivAt_cubicLienardIntFactor hI_open hI_conv hα hx₀ ht).deriv
  have hE := hasDerivAt_cubicLienardIntFactor hI_open hI_conv hα hx₀ hx
  have hprod := (((hα x hx).1.hasDerivAt.const_mul 2).fun_mul hE).congr_of_eventuallyEq hev
  refine hprod.congr_deriv ?_
  ring

private theorem hasDerivAt_third_cubicLienardIntFactor {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {α : ℝ → ℝ} (hα : IsCubicLienardSolOn I 0 α)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ I) (hx : x ∈ I) :
    HasDerivAt (deriv (deriv (cubicLienardIntFactor α x₀))) 0 x := by
  have hev : deriv (deriv (cubicLienardIntFactor α x₀)) =ᶠ[𝓝 x]
      fun t ↦ 2 * (deriv α t + 2 * α t ^ 2) * cubicLienardIntFactor α x₀ t := by
    filter_upwards [hI_open.mem_nhds hx] with t ht
    exact (hasDerivAt_deriv_cubicLienardIntFactor hI_open hI_conv hα hx₀ ht).deriv
  have hode : HasDerivAt (deriv α) (-6 * α x * deriv α x - 4 * α x ^ 3) x := by
    simpa using (hα x hx).2
  have hsq : HasDerivAt (fun t ↦ 2 * α t ^ 2) (2 * (2 * α x ^ 1 * deriv α x)) x :=
    (((hα x hx).1.hasDerivAt.fun_pow 2).const_mul 2)
  have hbr : HasDerivAt (fun t ↦ 2 * (deriv α t + 2 * α t ^ 2))
      (2 * ((-6 * α x * deriv α x - 4 * α x ^ 3) + 2 * (2 * α x ^ 1 * deriv α x))) x :=
    (hode.fun_add hsq).const_mul 2
  have hE := hasDerivAt_cubicLienardIntFactor hI_open hI_conv hα hx₀ hx
  have hprod := (hbr.fun_mul hE).congr_of_eventuallyEq hev
  refine hprod.congr_deriv ?_
  ring

/-- Polynomial quadratic reduction of the `c = 0` integrating factor on open convex `I`:
there exist `a₀ b₀ c₀ : ℝ` such that `E x = a₀ * x^2 + b₀ * x + c₀ > 0` and
`2 * (a₀ * x^2 + b₀ * x + c₀) * α x = 2 * a₀ * x + b₀` for every `x ∈ I`. -/
private theorem exists_quadratic_intFactor {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {α : ℝ → ℝ} (hα : IsCubicLienardSolOn I 0 α)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    ∃ a₀ b₀ c₀ : ℝ, ∀ x ∈ I,
      0 < a₀ * x ^ 2 + b₀ * x + c₀ ∧
      2 * (a₀ * x ^ 2 + b₀ * x + c₀) * α x = 2 * a₀ * x + b₀ := by
  let E := cubicLienardIntFactor α x₀
  have hE3 : ∀ x ∈ I, HasDerivAt (deriv (deriv E)) 0 x := fun x hx ↦
    hasDerivAt_third_cubicLienardIntFactor hI_open hI_conv hα hx₀ hx
  obtain ⟨k₂, hk₂⟩ := hI_open.exists_is_const_of_deriv_eq_zero hI_conv.isPreconnected
    (fun x hx ↦ (hE3 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hE3 x hx).deriv)
  have hE2 : ∀ x ∈ I, HasDerivAt (fun t : ℝ ↦ deriv E t - k₂ * t) 0 x := fun x hx ↦ by
    have hd : HasDerivAt (deriv E) k₂ x := by
      have hdE := (hasDerivAt_deriv_cubicLienardIntFactor hI_open hI_conv hα hx₀ hx)
      have hderiv := hdE.differentiableAt.hasDerivAt
      rwa [hk₂ x hx] at hderiv
    have hl : HasDerivAt (fun t : ℝ ↦ k₂ * t) k₂ x := by
      simpa using (hasDerivAt_id x).const_mul k₂
    simpa [sub_self] using hd.fun_sub hl
  obtain ⟨b₀, hb₀⟩ := hI_open.exists_is_const_of_deriv_eq_zero hI_conv.isPreconnected
    (fun x hx ↦ (hE2 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hE2 x hx).deriv)
  let a₀ : ℝ := k₂ / 2
  have hE1 : ∀ x ∈ I, HasDerivAt (fun t : ℝ ↦ E t - a₀ * t ^ 2 - b₀ * t) 0 x := fun x hx ↦ by
    have hE' : HasDerivAt E (k₂ * x + b₀) x := by
      have hsub : deriv E x - k₂ * x = b₀ := hb₀ x hx
      have hdE := hasDerivAt_cubicLienardIntFactor hI_open hI_conv hα hx₀ hx
      have hderiv := hdE.differentiableAt.hasDerivAt
      have heq : deriv E x = k₂ * x + b₀ := by linarith
      rwa [heq] at hderiv
    have hquad : HasDerivAt (fun t : ℝ ↦ a₀ * t ^ 2 + b₀ * t) (2 * a₀ * x + b₀) x := by
      have hp := ((hasDerivAt_pow 2 x).const_mul a₀).fun_add ((hasDerivAt_id x).const_mul b₀)
      refine hp.congr_deriv ?_
      ring
    have hsub := hE'.fun_sub hquad
    refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t : ℝ ↦ ?_) |>.congr_deriv ?_
    · ring
    · dsimp only [a₀]; ring
  obtain ⟨c₀, hc₀⟩ := hI_open.exists_is_const_of_deriv_eq_zero hI_conv.isPreconnected
    (fun x hx ↦ (hE1 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hE1 x hx).deriv)
  refine ⟨a₀, b₀, c₀, fun x hx ↦ ?_⟩
  have hEx : E x = a₀ * x ^ 2 + b₀ * x + c₀ := by
    have h : E x - a₀ * x ^ 2 - b₀ * x = c₀ := hc₀ x hx
    linarith
  have hE'1 : deriv E x = 2 * a₀ * x + b₀ := by
    have h : deriv E x - k₂ * x = b₀ := hb₀ x hx
    dsimp only [a₀]
    linarith
  have hE'2 : deriv E x = 2 * E x * α x := by
    rw [(hasDerivAt_cubicLienardIntFactor hI_open hI_conv hα hx₀ hx).deriv]
    ring
  refine ⟨hEx ▸ cubicLienardIntFactor_pos α x₀ x, ?_⟩
  rw [← hEx, ← hE'2, hE'1]

/-- **Complete classification** of `c = 0` cubic Liénard solutions on any open convex subset
`I ⊆ ℝ`: `α` solves `α'' + 6 α α' + 4 α^3 = 0` on `I` if and only if `α` agrees on `I` with `0`,
`ODE.cubicLienardRecip c₁` (`x + c₁ ≠ 0` on `I`), `ODE.cubicLienardHalfRecip c₁` (`x + c₁ ≠ 0` on
`I`), or `ODE.cubicLienardRational c₁ c₂` with `c₂ ≠ 0` (`(x + c₁)^2 + c₂ ≠ 0` on `I`). -/
theorem isCubicLienardSolOn_zero_iff_classified {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {α : ℝ → ℝ} :
    IsCubicLienardSolOn I 0 α ↔
      (∀ x ∈ I, α x = 0) ∨
      (∃ c₁ : ℝ, (∀ x ∈ I, x + c₁ ≠ 0) ∧ ∀ x ∈ I, α x = cubicLienardRecip c₁ x) ∨
      (∃ c₁ : ℝ, (∀ x ∈ I, x + c₁ ≠ 0) ∧ ∀ x ∈ I, α x = cubicLienardHalfRecip c₁ x) ∨
      (∃ c₁ c₂ : ℝ, c₂ ≠ 0 ∧ (∀ x ∈ I, (x + c₁) ^ 2 + c₂ ≠ 0) ∧
        ∀ x ∈ I, α x = cubicLienardRational c₁ c₂ x) := by
  constructor
  · intro hα
    rcases I.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact Or.inl fun _ h ↦ h.elim
    obtain ⟨a₀, b₀, c₀, hQ⟩ := exists_quadratic_intFactor hI_open hI_conv hα hx₀
    by_cases ha : a₀ = 0
    · by_cases hb : b₀ = 0
      · refine Or.inl fun x hx ↦ ?_
        obtain ⟨hpos, heq⟩ := hQ x hx
        rw [ha, hb] at hpos heq
        have hcpos : 0 < 2 * (0 * x ^ 2 + 0 * x + c₀) := by linarith
        have hmul : 2 * (0 * x ^ 2 + 0 * x + c₀) * α x = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hcpos.ne'
      · refine Or.inr <| Or.inr <| Or.inl ⟨c₀ / b₀, fun x hx hden ↦ ?_, fun x hx ↦ ?_⟩
        · obtain ⟨hpos, _⟩ := hQ x hx
          have hlin : b₀ * x + c₀ = b₀ * (x + c₀ / b₀) := by field_simp [hb]
          rw [ha, zero_mul, zero_add, hlin, hden, mul_zero] at hpos
          exact lt_irrefl 0 hpos
        · obtain ⟨hpos, heq⟩ := hQ x hx
          rw [cubicLienardHalfRecip_apply]
          rw [ha, zero_mul, zero_add] at hpos heq
          have hne : x + c₀ / b₀ ≠ 0 := fun hden ↦ by
            have hlin : b₀ * x + c₀ = b₀ * (x + c₀ / b₀) := by field_simp [hb]
            rw [hlin, hden, mul_zero] at hpos
            exact lt_irrefl 0 hpos
          have hlin : b₀ * x + c₀ = b₀ * (x + c₀ / b₀) := by field_simp [hb]
          rw [hlin] at heq
          have hmul : 2 * (x + c₀ / b₀) * α x = 1 := by
            have hmul0 : b₀ * (2 * (x + c₀ / b₀) * α x - 1) = 0 := by linarith
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hb)
          exact eq_inv_of_mul_eq_one_right hmul
    · let c₁ : ℝ := b₀ / (2 * a₀)
      let c₂ : ℝ := (4 * a₀ * c₀ - b₀ ^ 2) / (4 * a₀ ^ 2)
      have hquad : ∀ x : ℝ, a₀ * x ^ 2 + b₀ * x + c₀ = a₀ * ((x + c₁) ^ 2 + c₂) := fun x ↦ by
        simp only [c₁, c₂]
        field_simp [ha]
        ring
      have hderiv_lin : ∀ x : ℝ, 2 * a₀ * x + b₀ = 2 * a₀ * (x + c₁) := fun x ↦ by
        simp only [c₁]
        field_simp [ha]
      have hden_ne : ∀ x ∈ I, (x + c₁) ^ 2 + c₂ ≠ 0 := fun x hx hden ↦ by
        obtain ⟨hpos, _⟩ := hQ x hx
        rw [hquad x, hden, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      have hα_rat : ∀ x ∈ I, α x = cubicLienardRational c₁ c₂ x := fun x hx ↦ by
        obtain ⟨hpos, heq⟩ := hQ x hx
        rw [hquad x, hderiv_lin x] at heq
        have hden := hden_ne x hx
        rw [cubicLienardRational_apply, eq_div_iff hden]
        have hmul0 : (2 * a₀) * (α x * ((x + c₁) ^ 2 + c₂) - (x + c₁)) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero two_ne_zero ha))
      by_cases hc₂ : c₂ = 0
      · refine Or.inr <| Or.inl ⟨c₁, fun x hx hzero ↦ ?_, fun x hx ↦ ?_⟩
        · have h := hden_ne x hx
          rw [hc₂, hzero] at h
          norm_num at h
        · have hzero : x + c₁ ≠ 0 := fun hz ↦ by
            have h := hden_ne x hx
            rw [hc₂, hz] at h
            norm_num at h
          rw [hα_rat x hx, hc₂, cubicLienardRational_zero_right c₁ hzero]
      · exact Or.inr <| Or.inr <| Or.inr ⟨c₁, c₂, hc₂, hden_ne, hα_rat⟩
  · rintro (h0 | ⟨c₁, hne, hEq⟩ | ⟨c₁, hne, hEq⟩ | ⟨c₁, c₂, _, hne, hEq⟩)
    · exact (isCubicLienardSolOn_zero I 0).congr_of_isOpen hI_open fun x hx ↦ (h0 x hx).symm
    · exact (isCubicLienardSolOn_cubicLienardRecip c₁ hne).congr_of_isOpen hI_open
        fun x hx ↦ (hEq x hx).symm
    · exact (isCubicLienardSolOn_cubicLienardHalfRecip c₁ hne).congr_of_isOpen hI_open
        fun x hx ↦ (hEq x hx).symm
    · exact (isCubicLienardSolOn_cubicLienardRational c₁ c₂ hne).congr_of_isOpen hI_open
        fun x hx ↦ (hEq x hx).symm

/-- Parameter uniqueness for `ODE.cubicLienardRecip` at any single point where `x₀ + c₁ ≠ 0` and
`x₀ + c₁' ≠ 0`. -/
theorem eq_of_eqOn_cubicLienardRecip {I : Set ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ I) {c₁ c₁' : ℝ}
    (hne : x₀ + c₁ ≠ 0) (hEq : Set.EqOn (cubicLienardRecip c₁) (cubicLienardRecip c₁') I) :
    c₁ = c₁' := by
  have h := hEq hx₀
  rw [cubicLienardRecip_apply, cubicLienardRecip_apply, ← one_div, ← one_div] at h
  have hne' : x₀ + c₁' ≠ 0 := fun hz ↦ by
    rw [hz, div_zero, div_eq_zero_iff] at h
    exact h.elim one_ne_zero hne
  have hmul := (div_eq_div_iff hne hne').mp h
  linarith

/-- Parameter uniqueness for `ODE.cubicLienardHalfRecip` at any single point where
`x₀ + c₁ ≠ 0`. -/
theorem eq_of_eqOn_cubicLienardHalfRecip {I : Set ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ I) {c₁ c₁' : ℝ}
    (hne : x₀ + c₁ ≠ 0)
    (hEq : Set.EqOn (cubicLienardHalfRecip c₁) (cubicLienardHalfRecip c₁') I) :
    c₁ = c₁' := by
  have h := hEq hx₀
  rw [cubicLienardHalfRecip_apply, cubicLienardHalfRecip_apply, ← one_div, ← one_div] at h
  have hd : 2 * (x₀ + c₁) ≠ 0 := mul_ne_zero two_ne_zero hne
  have hd' : 2 * (x₀ + c₁') ≠ 0 := fun hz ↦ by
    rw [hz, div_zero, div_eq_zero_iff] at h
    exact h.elim one_ne_zero hd
  have hmul := (div_eq_div_iff hd hd').mp h
  linarith

/-- An open set containing a point admits at least three pairwise distinct points. -/
private theorem exists_three_points_of_isOpen {I : Set ℝ} (hI : IsOpen I)
    (hIne : I.Nonempty) :
    ∃ x₁ x₂ x₃ : ℝ, x₁ ∈ I ∧ x₂ ∈ I ∧ x₃ ∈ I ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
  obtain ⟨x₁, hx₁⟩ := hIne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI x₁ hx₁
  have hx₂ : x₁ + ε / 3 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith)
  have hx₃ : x₁ + 2 * ε / 3 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith)
  refine ⟨x₁, x₁ + ε / 3, x₁ + 2 * ε / 3, hx₁, hx₂, hx₃, ?_, ?_, ?_⟩ <;> linarith

/-- Parameter uniqueness for `ODE.cubicLienardRational`: if two rational solutions agree on a
nonempty open set `I` (where both denominators never vanish), then `c₁ = c₁'` and `c₂ = c₂'`. -/
theorem eq_of_eqOn_cubicLienardRational {I : Set ℝ} (hI : IsOpen I) (hIne : I.Nonempty)
    {c₁ c₂ c₁' c₂' : ℝ}
    (hne : ∀ x ∈ I, (x + c₁) ^ 2 + c₂ ≠ 0) (hne' : ∀ x ∈ I, (x + c₁') ^ 2 + c₂' ≠ 0)
    (hEq : Set.EqOn (cubicLienardRational c₁ c₂) (cubicLienardRational c₁' c₂') I) :
    c₁ = c₁' ∧ c₂ = c₂' := by
  obtain ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, h12, h13, h23⟩ := exists_three_points_of_isOpen hI hIne
  have hpoly : ∀ x ∈ I, (x + c₁) * ((x + c₁') ^ 2 + c₂') = (x + c₁') * ((x + c₁) ^ 2 + c₂) :=
    fun x hx ↦ by
      have h := hEq hx
      simp only [cubicLienardRational_apply] at h
      exact (div_eq_div_iff (hne x hx) (hne' x hx)).mp h
  let A : ℝ := c₁' - c₁
  let B : ℝ := c₂' - c₂ + c₁' ^ 2 - c₁ ^ 2
  let C : ℝ := c₁ * (c₁' ^ 2 + c₂') - c₁' * (c₁ ^ 2 + c₂)
  have hroot : ∀ x ∈ I, A * x ^ 2 + B * x + C = 0 := fun x hx ↦ by
    have hp := hpoly x hx
    have hdiff : (x + c₁) * ((x + c₁') ^ 2 + c₂') - (x + c₁') * ((x + c₁) ^ 2 + c₂) =
        A * x ^ 2 + B * x + C := by
      dsimp only [A, B, C]
      ring
    rw [← hdiff, hp, sub_self]
  have r1 := hroot x₁ hx₁
  have r2 := hroot x₂ hx₂
  have r3 := hroot x₃ hx₃
  have hlin12 : A * (x₁ + x₂) + B = 0 := by
    have hd12 : (x₁ - x₂) * (A * (x₁ + x₂) + B) = 0 := by linear_combination r1 - r2
    exact (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12)
  have hlin13 : A * (x₁ + x₃) + B = 0 := by
    have hd13 : (x₁ - x₃) * (A * (x₁ + x₃) + B) = 0 := by linear_combination r1 - r3
    exact (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr h13)
  have hA : A = 0 := by
    have hd23 : A * (x₂ - x₃) = 0 := by linear_combination hlin12 - hlin13
    exact (mul_eq_zero.mp hd23).resolve_right (sub_ne_zero.mpr h23)
  have hB : B = 0 := by rw [hA, zero_mul, zero_add] at hlin12; exact hlin12
  have hc1 : c₁ = c₁' := (sub_eq_zero.mp hA).symm
  have hc2 : c₂ = c₂' := by
    dsimp only [B] at hB
    rw [hc1] at hB
    linarith
  exact ⟨hc1, hc2⟩

/-- Mutual exclusivity: `ODE.cubicLienardRecip c₁` cannot vanish on any nonempty domain where its
denominator is nonzero. -/
theorem not_eqOn_zero_of_recip {I : Set ℝ} (hIne : I.Nonempty) (c₁ : ℝ)
    (hne : ∀ x ∈ I, x + c₁ ≠ 0) : ¬ Set.EqOn (cubicLienardRecip c₁) 0 I := by
  intro hEq
  obtain ⟨x₀, hx₀⟩ := hIne
  have h := hEq hx₀
  simp [cubicLienardRecip_apply, hne x₀ hx₀] at h

/-- Mutual exclusivity: `ODE.cubicLienardHalfRecip c₁` cannot vanish on any nonempty domain where
its denominator is nonzero. -/
theorem not_eqOn_zero_of_halfRecip {I : Set ℝ} (hIne : I.Nonempty) (c₁ : ℝ)
    (hne : ∀ x ∈ I, x + c₁ ≠ 0) : ¬ Set.EqOn (cubicLienardHalfRecip c₁) 0 I := by
  intro hEq
  obtain ⟨x₀, hx₀⟩ := hIne
  have h := hEq hx₀
  simp [cubicLienardHalfRecip_apply, hne x₀ hx₀] at h

/-- Mutual exclusivity: `ODE.cubicLienardRational c₁ c₂` cannot vanish on any nonempty open set
where its denominator is nonzero. -/
theorem not_eqOn_zero_of_rational {I : Set ℝ} (hI : IsOpen I) (hIne : I.Nonempty)
    (c₁ c₂ : ℝ) (hne : ∀ x ∈ I, (x + c₁) ^ 2 + c₂ ≠ 0) :
    ¬ Set.EqOn (cubicLienardRational c₁ c₂) 0 I := by
  intro hEq
  obtain ⟨x₁, x₂, _, hx₁, hx₂, _, h12, _, _⟩ := exists_three_points_of_isOpen hI hIne
  have h1 := hEq hx₁
  have h2 := hEq hx₂
  simp only [cubicLienardRational_apply, Pi.zero_apply, div_eq_zero_iff] at h1 h2
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact h12 (by linarith)
    · exact hne x₂ hx₂ h2
  · exact hne x₁ hx₁ h1

/-- Mutual exclusivity: `ODE.cubicLienardRecip c₁` and `ODE.cubicLienardHalfRecip c₁'` cannot
agree on any nonempty open set where their denominators never vanish. -/
theorem not_eqOn_recip_halfRecip {I : Set ℝ} (hI : IsOpen I) (hIne : I.Nonempty) (c₁ c₁' : ℝ)
    (hne : ∀ x ∈ I, x + c₁ ≠ 0) (hne' : ∀ x ∈ I, x + c₁' ≠ 0) :
    ¬ Set.EqOn (cubicLienardRecip c₁) (cubicLienardHalfRecip c₁') I := by
  intro hEq
  obtain ⟨x₁, x₂, _, hx₁, hx₂, _, h12, _, _⟩ := exists_three_points_of_isOpen hI hIne
  have h1 := hEq hx₁
  have h2 := hEq hx₂
  rw [cubicLienardRecip_apply, cubicLienardHalfRecip_apply, ← one_div, ← one_div,
    div_eq_div_iff (hne x₁ hx₁) (mul_ne_zero two_ne_zero (hne' x₁ hx₁))] at h1
  rw [cubicLienardRecip_apply, cubicLienardHalfRecip_apply, ← one_div, ← one_div,
    div_eq_div_iff (hne x₂ hx₂) (mul_ne_zero two_ne_zero (hne' x₂ hx₂))] at h2
  exact h12 (by linarith)

/-- Mutual exclusivity: `ODE.cubicLienardRational c₁ c₂` (`c₂ ≠ 0`) and
`ODE.cubicLienardRecip c₁'` cannot agree on any nonempty open set where their denominators
never vanish. -/
theorem not_eqOn_rational_recip {I : Set ℝ} (hI : IsOpen I) (hIne : I.Nonempty)
    (c₁ c₂ c₁' : ℝ) (hc₂ : c₂ ≠ 0) (hne : ∀ x ∈ I, (x + c₁) ^ 2 + c₂ ≠ 0)
    (hne' : ∀ x ∈ I, x + c₁' ≠ 0) :
    ¬ Set.EqOn (cubicLienardRational c₁ c₂) (cubicLienardRecip c₁') I := by
  intro hEq
  obtain ⟨x₁, x₂, _, hx₁, hx₂, _, h12, _, _⟩ := exists_three_points_of_isOpen hI hIne
  have hrat : ∀ x ∈ I, (x + c₁) * (x + c₁') = (x + c₁) ^ 2 + c₂ := fun x hx ↦ by
    have h := hEq hx
    rw [cubicLienardRational_apply, cubicLienardRecip_apply, ← one_div (x + c₁'),
      div_eq_div_iff (hne x hx) (hne' x hx)] at h
    linarith [h]
  have e1 := hrat x₁ hx₁
  have e2 := hrat x₂ hx₂
  have hdiff : (c₁' - c₁) * (x₁ - x₂) = 0 := by linarith
  have hc : c₁' = c₁ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr h12))
  subst hc
  exact hc₂ (by linarith)

/-- Mutual exclusivity: `ODE.cubicLienardRational c₁ c₂` and `ODE.cubicLienardHalfRecip c₁'`
cannot agree on any nonempty open set where their denominators never vanish (for any `c₂ : ℝ`). -/
theorem not_eqOn_rational_halfRecip {I : Set ℝ} (hI : IsOpen I) (hIne : I.Nonempty)
    (c₁ c₂ c₁' : ℝ) (hne : ∀ x ∈ I, (x + c₁) ^ 2 + c₂ ≠ 0)
    (hne' : ∀ x ∈ I, x + c₁' ≠ 0) :
    ¬ Set.EqOn (cubicLienardRational c₁ c₂) (cubicLienardHalfRecip c₁') I := by
  intro hEq
  obtain ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, h12, h13, h23⟩ := exists_three_points_of_isOpen hI hIne
  have hpoly : ∀ x ∈ I, x ^ 2 + (2 * c₁') * x + (2 * c₁ * c₁' - c₁ ^ 2 - c₂) = 0 :=
    fun x hx ↦ by
      have h := hEq hx
      rw [cubicLienardRational_apply, cubicLienardHalfRecip_apply, ← one_div (2 * (x + c₁'))] at h
      have hd' : 2 * (x + c₁') ≠ 0 := mul_ne_zero two_ne_zero (hne' x hx)
      rw [div_eq_div_iff (hne x hx) hd'] at h
      have hdiff : (x + c₁) * (2 * (x + c₁')) - 1 * ((x + c₁) ^ 2 + c₂) =
          x ^ 2 + (2 * c₁') * x + (2 * c₁ * c₁' - c₁ ^ 2 - c₂) := by ring
      rw [← hdiff, h, sub_self]
  have r1 := hpoly x₁ hx₁
  have r2 := hpoly x₂ hx₂
  have r3 := hpoly x₃ hx₃
  have d12 : (x₁ - x₂) * ((x₁ + x₂) + 2 * c₁') = 0 := by linear_combination r1 - r2
  have d13 : (x₁ - x₃) * ((x₁ + x₃) + 2 * c₁') = 0 := by linear_combination r1 - r3
  have l12 : (x₁ + x₂) + 2 * c₁' = 0 :=
    (mul_eq_zero.mp d12).resolve_left (sub_ne_zero.mpr h12)
  have l13 : (x₁ + x₃) + 2 * c₁' = 0 :=
    (mul_eq_zero.mp d13).resolve_left (sub_ne_zero.mpr h13)
  exact h23 (by linarith)

end Classification

/-! ### 4. Qualitative Regimes and Chiellini / Abel Phase Invariant -/

section Qualitative

/-- Global `c₂ > 0` bound (general type I): `|cubicLienardRational c₁ c₂ x| ≤ (2 * √c₂)⁻¹`
for every `x : ℝ`. -/
theorem abs_cubicLienardRational_le (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂) (x : ℝ) :
    |cubicLienardRational c₁ c₂ x| ≤ (2 * Real.sqrt c₂)⁻¹ := by
  rw [cubicLienardRational_apply, abs_div]
  have hden_pos : 0 < (x + c₁) ^ 2 + c₂ := by positivity
  have hsqrt_pos : 0 < Real.sqrt c₂ := Real.sqrt_pos.mpr hc₂
  have hsq_sqrt : (Real.sqrt c₂) ^ 2 = c₂ := Real.sq_sqrt hc₂.le
  have hamgm : 2 * |x + c₁| * Real.sqrt c₂ ≤ (x + c₁) ^ 2 + c₂ := by
    have h : 0 ≤ (|x + c₁| - Real.sqrt c₂) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs, hsq_sqrt] at h
    linarith
  rw [abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have h1 : |x + c₁| * (2 * Real.sqrt c₂) ≤ (x + c₁) ^ 2 + c₂ := by linarith
  calc
    |x + c₁| = |x + c₁| * (2 * Real.sqrt c₂) * (2 * Real.sqrt c₂)⁻¹ := by
      field_simp [hsqrt_pos.ne']
    _ ≤ ((x + c₁) ^ 2 + c₂) * (2 * Real.sqrt c₂)⁻¹ := by gcongr
    _ = (2 * Real.sqrt c₂)⁻¹ * ((x + c₁) ^ 2 + c₂) := mul_comm _ _

/-- Sharp attainment of `|cubicLienardRational c₁ c₂ x| = (2 * √c₂)⁻¹` at
`x = -c₁ + √c₂` (and similarly at `-c₁ - √c₂`). -/
theorem abs_cubicLienardRational_at_sqrt (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    |cubicLienardRational c₁ c₂ (-c₁ + Real.sqrt c₂)| = (2 * Real.sqrt c₂)⁻¹ := by
  have hsqrt_pos : 0 < Real.sqrt c₂ := Real.sqrt_pos.mpr hc₂
  have hsq : Real.sqrt c₂ ^ 2 = c₂ := Real.sq_sqrt hc₂.le
  rw [cubicLienardRational_apply]
  have hsimp : (-c₁ + Real.sqrt c₂ + c₁) / ((-c₁ + Real.sqrt c₂ + c₁) ^ 2 + c₂) =
      (2 * Real.sqrt c₂)⁻¹ := by
    have hadd : -c₁ + Real.sqrt c₂ + c₁ = Real.sqrt c₂ := by ring
    rw [hadd, hsq]
    field_simp [hsqrt_pos.ne']
    rw [hsq]
    ring
  rw [hsimp, abs_of_pos (inv_pos.mpr (mul_pos two_pos hsqrt_pos))]

/-- Zero characterization of `ODE.cubicLienardRational c₁ c₂ x` whenever `(x + c₁)^2 + c₂ ≠ 0`. -/
theorem cubicLienardRational_eq_zero_iff (c₁ c₂ x : ℝ) (hx : (x + c₁) ^ 2 + c₂ ≠ 0) :
    cubicLienardRational c₁ c₂ x = 0 ↔ x = -c₁ := by
  rw [cubicLienardRational_apply, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact (hx h).elim
  · intro h
    left
    linarith

/-- Type II outer regime sign (`c₂ < 0`, `(x + c₁)^2 > -c₂`, `x + c₁ > 0`): strictly positive. -/
theorem cubicLienardRational_pos_of_sq_gt (c₁ c₂ x : ℝ) (hpos : 0 < x + c₁)
    (hgt : -c₂ < (x + c₁) ^ 2) : 0 < cubicLienardRational c₁ c₂ x := by
  rw [cubicLienardRational_apply]
  exact div_pos hpos (by linarith)

/-- Type II outer regime sign (`c₂ < 0`, `(x + c₁)^2 > -c₂`, `x + c₁ < 0`): strictly negative. -/
theorem cubicLienardRational_neg_of_sq_gt (c₁ c₂ x : ℝ) (hneg : x + c₁ < 0)
    (hgt : -c₂ < (x + c₁) ^ 2) : cubicLienardRational c₁ c₂ x < 0 := by
  rw [cubicLienardRational_apply]
  exact div_neg_of_neg_of_pos hneg (by linarith)

/-- Exact **Chiellini / Abel quadratic invariant** of the integrating factor
`E(t) = exp (2 ∫_{x₀}^t α)`: `(E'(t))^2 - 2 E(t) E''(t)` has derivative `0` along any `c = 0`
cubic Liénard solution on an open convex set `I`. -/
theorem hasDerivAt_chiellini_quadratic_invariant {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {α : ℝ → ℝ} (hα : IsCubicLienardSolOn I 0 α)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ I) (hx : x ∈ I) :
    HasDerivAt
      (fun t : ℝ ↦
        (deriv (fun u : ℝ ↦ Real.exp (2 * ∫ s in x₀..u, α s)) t) ^ 2 -
          2 * Real.exp (2 * ∫ s in x₀..t, α s) *
            deriv (deriv (fun u : ℝ ↦ Real.exp (2 * ∫ s in x₀..u, α s))) t) 0 x := by
  let E := cubicLienardIntFactor α x₀
  have hEdef : (fun u : ℝ ↦ Real.exp (2 * ∫ s in x₀..u, α s)) = E := rfl
  change HasDerivAt (fun t : ℝ ↦ (deriv E t) ^ 2 - 2 * E t * deriv (deriv E) t) 0 x
  have hE1 := hasDerivAt_cubicLienardIntFactor hI_open hI_conv hα hx₀ hx
  have hE2 := hasDerivAt_deriv_cubicLienardIntFactor hI_open hI_conv hα hx₀ hx
  have hE3 := hasDerivAt_third_cubicLienardIntFactor hI_open hI_conv hα hx₀ hx
  have hE2' : HasDerivAt (deriv E) (deriv (deriv E) x) x := hE2.differentiableAt.hasDerivAt
  have hsq : HasDerivAt (fun t : ℝ ↦ (deriv E t) ^ 2)
      (2 * (deriv E x) ^ 1 * deriv (deriv E) x) x :=
    hE2'.fun_pow 2
  have hmul : HasDerivAt (fun t : ℝ ↦ 2 * E t * deriv (deriv E) t)
      ((2 * deriv E x) * deriv (deriv E) x + 2 * E x * 0) x := by
    have h1 := hE1.const_mul 2
    rw [← hE1.deriv] at h1
    exact h1.fun_mul hE3
  have hdiff := hsq.fun_sub hmul
  refine hdiff.congr_deriv ?_
  ring

/-- Expressed directly in terms of `α` and `E(x) = exp (2 ∫_{x₀}^x α)`, the Chiellini / Abel
first integral `E(x)^2 * (α'(x) + α(x)^2)` has derivative `0` on open convex `I`. -/
theorem hasDerivAt_chiellini_solution_invariant {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {α : ℝ → ℝ} (hα : IsCubicLienardSolOn I 0 α)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ I) (hx : x ∈ I) :
    HasDerivAt
      (fun t : ℝ ↦ Real.exp (2 * ∫ s in x₀..t, α s) ^ 2 * (deriv α t + α t ^ 2)) 0 x := by
  let E := cubicLienardIntFactor α x₀
  change HasDerivAt (fun t : ℝ ↦ E t ^ 2 * (deriv α t + α t ^ 2)) 0 x
  have hev : (fun t : ℝ ↦ (-4 : ℝ) * (E t ^ 2 * (deriv α t + α t ^ 2))) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (deriv E t) ^ 2 - 2 * E t * deriv (deriv E) t := by
    filter_upwards [hI_open.mem_nhds hx] with t ht
    rw [(hasDerivAt_cubicLienardIntFactor hI_open hI_conv hα hx₀ ht).deriv,
      (hasDerivAt_deriv_cubicLienardIntFactor hI_open hI_conv hα hx₀ ht).deriv]
    ring
  have hinv := hasDerivAt_chiellini_quadratic_invariant hI_open hI_conv hα hx₀ hx
  change HasDerivAt (fun t : ℝ ↦ (deriv E t) ^ 2 - 2 * E t * deriv (deriv E) t) 0 x at hinv
  simpa using (hinv.congr_of_eventuallyEq hev).const_mul (-4 : ℝ)⁻¹

end Qualitative

/-! ### 5. Domain-Authentic Positive, Negative, and Connectedness Sharpness Witnesses -/

section Witnesses

/-- Positive witness (special type I): `x ↦ 1 / (x + 2)` solves the `c = 0` cubic Liénard
equation on `Set.Ioi (-2)`. -/
theorem isCubicLienardSolOn_witness_recip :
    IsCubicLienardSolOn (Set.Ioi (-2 : ℝ)) 0 (cubicLienardRecip 2) :=
  isCubicLienardSolOn_cubicLienardRecip 2 fun _ hx ↦ by
    have hx' : (-2 : ℝ) < _ := hx
    linarith

/-- Positive witness (special type II): `x ↦ 1 / (2 * (x + 2))` solves the `c = 0` cubic Liénard
equation on `Set.Ioi (-2)`. -/
theorem isCubicLienardSolOn_witness_halfRecip :
    IsCubicLienardSolOn (Set.Ioi (-2 : ℝ)) 0 (cubicLienardHalfRecip 2) :=
  isCubicLienardSolOn_cubicLienardHalfRecip 2 fun _ hx ↦ by
    have hx' : (-2 : ℝ) < _ := hx
    linarith

/-- Positive witness (general type I): `x ↦ x / (x^2 + 1)` solves the `c = 0` cubic Liénard
equation globally on `Set.univ`. -/
theorem isCubicLienardSolOn_witness_rational_pos :
    IsCubicLienardSolOn Set.univ 0 (cubicLienardRational 0 1) :=
  isCubicLienardSolOn_cubicLienardRational_of_pos Set.univ 0 one_pos

/-- Positive witness (general type III): `x ↦ x / (x^2 - 1)` solves the `c = 0` cubic Liénard
equation on `Set.Ioo (-1) 1`. -/
theorem isCubicLienardSolOn_witness_rational_neg :
    IsCubicLienardSolOn (Set.Ioo (-1 : ℝ) 1) 0 (cubicLienardRational 0 (-1)) :=
  isCubicLienardSolOn_cubicLienardRational 0 (-1) fun x hx ↦ by
    have hlt : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    linarith

/-- Negative witness: the nonzero constant function `x ↦ 1` does not solve the `c = 0` cubic
Liénard equation on `Set.univ`. -/
theorem not_isCubicLienardSolOn_const_one :
    ¬ IsCubicLienardSolOn Set.univ 0 (fun _ ↦ 1) := by
  intro hα
  have h0 := (hα 0 (mem_univ 0)).2
  have hd : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  rw [hd] at h0
  have hc : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (0 : ℝ) := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have heq : (0 : ℝ) = -6 * 1 * 0 - 4 * (1 : ℝ) ^ 3 - 0 ^ 2 * 1 := hc.unique h0
  norm_num at heq

/-- Connectedness sharpness witness (part 1): the piecewise function taking `0` for `0 < x` and
`1 / x` for `x < 0` solves the `c = 0` cubic Liénard equation on `{0}ᶜ`. -/
theorem isCubicLienardSolOn_piecewise_compl_zero :
    IsCubicLienardSolOn ({(0 : ℝ)}ᶜ) 0 (fun x ↦ if 0 < x then 0 else cubicLienardRecip 0 x) := by
  intro x hx
  have hx0 : x ≠ 0 := hx
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · have hsol : IsCubicLienardSolOn (Set.Iio (0 : ℝ)) 0
        (fun t ↦ if 0 < t then 0 else cubicLienardRecip 0 t) := by
      refine (isCubicLienardSolOn_cubicLienardRecip (I := Set.Iio (0 : ℝ)) 0
        fun t ht ↦ by have ht0 : t < 0 := ht; linarith).congr_of_isOpen isOpen_Iio fun t ht ↦ ?_
      have hnot : ¬ (0 < t) := not_lt_of_gt ht
      simp [hnot]
    exact hsol x hlt
  · have hsol : IsCubicLienardSolOn (Set.Ioi (0 : ℝ)) 0
        (fun t ↦ if 0 < t then 0 else cubicLienardRecip 0 t) := by
      refine (isCubicLienardSolOn_zero (Set.Ioi (0 : ℝ)) 0).congr_of_isOpen isOpen_Ioi
        fun t ht ↦ ?_
      have hpos : (0 : ℝ) < t := ht
      simp [hpos]
    exact hsol x hgt

/-- Connectedness sharpness witness (part 2): the piecewise solution on `{0}ᶜ` cannot be
represented globally on `{0}ᶜ` by any single closed-form family of
`ODE.isCubicLienardSolOn_zero_iff_classified`, demonstrating sharpness of connectedness of `I`. -/
theorem not_classified_piecewise_compl_zero :
    ¬ ∃ f : ℝ → ℝ,
      ((∀ x ∈ ({(0 : ℝ)}ᶜ : Set ℝ), f x = 0) ∨
       (∃ c₁ : ℝ, ∀ x ∈ ({(0 : ℝ)}ᶜ : Set ℝ), f x = cubicLienardRecip c₁ x) ∨
       (∃ c₁ : ℝ, ∀ x ∈ ({(0 : ℝ)}ᶜ : Set ℝ), f x = cubicLienardHalfRecip c₁ x) ∨
       (∃ c₁ c₂ : ℝ, ∀ x ∈ ({(0 : ℝ)}ᶜ : Set ℝ), f x = cubicLienardRational c₁ c₂ x)) ∧
      ∀ x ∈ ({(0 : ℝ)}ᶜ : Set ℝ),
        (if 0 < x then 0 else cubicLienardRecip 0 x) = f x := by
  rintro ⟨f, hclass, hEq⟩
  have hev : ∀ x : ℝ, 0 < x → f x = 0 := fun x hx ↦ by
    have := (hEq x hx.ne').symm
    simpa [hx] using this
  have hm1 := (hEq (-1) (by simp)).symm
  have hm2 := (hEq (-2) (by simp)).symm
  have hm1_val : f (-1) = -1 := by simpa [show ¬ (0 < (-1 : ℝ)) by norm_num] using hm1
  have hm2_val : f (-2) = -(1 / 2 : ℝ) := by
    have hnot : ¬ (0 < (-2 : ℝ)) := by norm_num
    simpa [hnot, cubicLienardRecip_apply] using hm2
  rcases hclass with h0 | ⟨c₁, hr⟩ | ⟨c₁, hh⟩ | ⟨c₁, c₂, hrat⟩
  · exact absurd (hm1_val.symm.trans (h0 (-1) (by simp))) (by norm_num)
  · have h1 : f 1 = 0 := hev 1 one_pos
    have h1' := hr 1 (by simp)
    rw [h1, cubicLienardRecip_apply, eq_comm, inv_eq_zero] at h1'
    have h2 : f 2 = 0 := hev 2 two_pos
    have h2' := hr 2 (by simp)
    rw [h2, cubicLienardRecip_apply, eq_comm, inv_eq_zero] at h2'
    linarith
  · have h1 : f 1 = 0 := hev 1 one_pos
    have h1' := hh 1 (by simp)
    rw [h1, cubicLienardHalfRecip_apply, eq_comm, inv_eq_zero] at h1'
    have h2 : f 2 = 0 := hev 2 two_pos
    have h2' := hh 2 (by simp)
    rw [h2, cubicLienardHalfRecip_apply, eq_comm, inv_eq_zero] at h2'
    linarith
  · have h1 : f 1 = 0 := hev 1 one_pos
    have h2 : f 2 = 0 := hev 2 two_pos
    have h1' := hrat 1 (by simp)
    have h2' := hrat 2 (by simp)
    have hr1 : 1 + c₁ = 0 ∨ (1 + c₁) ^ 2 + c₂ = 0 := by
      rw [h1, cubicLienardRational_apply, eq_comm, div_eq_zero_iff] at h1'
      exact h1'
    have hr2 : 2 + c₁ = 0 ∨ (2 + c₁) ^ 2 + c₂ = 0 := by
      rw [h2, cubicLienardRational_apply, eq_comm, div_eq_zero_iff] at h2'
      exact h2'
    have hr_m1 := hrat (-1) (by simp)
    have hr_m2 := hrat (-2) (by simp)
    rw [hm1_val, cubicLienardRational_apply] at hr_m1
    rw [hm2_val, cubicLienardRational_apply] at hr_m2
    rcases hr1 with r1 | r1 <;> rcases hr2 with r2 | r2
    · linarith
    · have hc1 : c₁ = -1 := by linarith
      subst hc1
      have hc2 : c₂ = -1 := by linarith
      subst hc2
      norm_num at hr_m1
    · have hc1 : c₁ = -2 := by linarith
      subst hc1
      have hc2 : c₂ = -1 := by linarith
      subst hc2
      norm_num at hr_m2
    · have h3 : f 3 = 0 := hev 3 (by norm_num)
      have h3' := hrat 3 (by simp)
      have hr3 : 3 + c₁ = 0 ∨ (3 + c₁) ^ 2 + c₂ = 0 := by
        rw [h3, cubicLienardRational_apply, eq_comm, div_eq_zero_iff] at h3'
        exact h3'
      rcases hr3 with r3 | r3
      · have hc1 : c₁ = -3 := by linarith
        subst hc1
        linarith
      · linarith

end Witnesses

end ODE
