/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Two-Parameter Dyson Propagators and Low-Order Magnus Expansions in Banach Algebras

This module develops the two-parameter left Dyson propagator and the first three terms of the
Magnus expansion (Magnus 1954; Iserles–Nørsett 1999; Blanes–Casas–Oteo–Ros 2009) for linear
time-dependent differential equations `U'(t, t₀) = A(t) * U(t, t₀)` with `U(t₀, t₀) = 1` in any
complete real Banach algebra `B`:

1. **Two-parameter left Dyson propagator**: `ODE.dysonPropagator A t t₀` solves
   `∂_t U(t, t₀) = A(t) * U(t, t₀)` with `U(t₀, t₀) = 1`, satisfies the Chapman–Kolmogorov
   cocycle law `U(t, s) * U(s, t₀) = U(t, t₀)`, invertibility `U(t₀, t) = U(t, t₀)⁻¹`, explicit
   second-order Dyson and inverse Dyson Taylor expansions at `𝓝 t₀`, and unitarity for
   skew-adjoint paths.
2. **Low-order Magnus cumulants**: `ODE.magnusOne`, `ODE.magnusTwo`, and `ODE.magnusThree`, their
   time-derivative generator formulas (`HasDerivAt`), skew-adjoint preservation (yielding unitary
   exponential approximants at every truncation order), and exact vanishing of `magnusTwo` and
   `magnusThree` together with `U(t, t₀) = exp (magnusOne A t t₀)` in the commuting case.
3. **Exact iterated-integral identities and asymptotic Magnus theorems**: using one-dimensional
   uniqueness of antiderivatives, we establish exact noncommutative algebraic identities relating
   second- and third-order iterated Dyson integrals to `magnusOne`, `magnusTwo`, and
   `magnusThree`, and deduce both third-order (`O(|t - t₀|^3)`) and fourth-order (`O(|t - t₀|^4)`)
   asymptotic Magnus expansions for `dysonPropagator A t t₀` and
   `NormedSpace.log (dysonPropagator A t t₀)` under standard Lean axioms.
4. **Non-degeneracy witness**: an explicit non-autonomous `2 × 2` real matrix path `A(t)` with
   `ODE.magnusTwo A 1 0 ≠ 0`.

## Main declarations

* `ODE.dysonPropagator`, `ODE.magnusOne`, `ODE.magnusTwo`, `ODE.magnusThree` (with `_def` and
  `@[simp]` `_self` evaluation lemmas).
* `ODE.continuous_dysonPropagator`, `ODE.hasDerivAt_dysonPropagator_left`,
  `ODE.hasDerivAt_dysonPropagator_right`, `ODE.eq_dysonPropagator_mul`,
  `ODE.dysonPropagator_mul_dysonPropagator`, `ODE.dysonPropagator_mul_swap`,
  `ODE.isUnit_dysonPropagator`, `ODE.dysonPropagator_swap_eq_dysonSeries_neg`,
  `ODE.dysonPropagator_eq_dysonSeriesLeft_mul_dysonSeries_neg`, `ODE.dysonPropagator_const`,
  `ODE.star_dysonPropagator`, `ODE.dysonPropagator_mem_unitary`.
* `ODE.hasDerivAt_magnusOne`, `ODE.continuous_magnusOne`, `ODE.hasDerivAt_magnusTwo`,
  `ODE.continuous_magnusTwo`, `ODE.hasDerivAt_magnusThree`, `ODE.continuous_magnusThree`.
* `ODE.star_magnusOne`, `ODE.star_magnusTwo`, `ODE.star_magnusThree`,
  `ODE.exp_magnusOne_add_magnusTwo_mem_unitary`,
  `ODE.exp_magnusOne_add_magnusTwo_add_magnusThree_mem_unitary`.
* `ODE.magnusTwo_eq_zero_of_commute`, `ODE.magnusThree_eq_zero_of_commute`,
  `ODE.dysonPropagator_eq_exp_magnusOne_of_commute`.
* `ODE.iterTwo_eq_half_sq_add_magnusTwo`, `ODE.iterThree_eq_magnusThree_add`,
  `ODE.isBigO_dysonPropagator_sub_secondOrder`,
  `ODE.isBigO_dysonPropagator_swap_sub_secondOrder`,
  `ODE.isBigO_dysonPropagator_sub_thirdOrder`.
* `ODE.isBigO_dysonPropagator_sub_exp_magnus_two`,
  `ODE.isBigO_log_dysonPropagator_sub_magnus_two`,
  `ODE.isBigO_dysonPropagator_sub_exp_magnus_three`,
  `ODE.isBigO_log_dysonPropagator_sub_magnus_three`.
* `ODE.magnusWitnessGenFinTwo`, `ODE.magnusTwo_magnusWitnessGenFinTwo_ne_zero`.
-/

public section

noncomputable section

open Asymptotics Filter intervalIntegral MeasureTheory Set
open scoped Interval Topology

namespace ODE

/-! ### 1. Two-Parameter Dyson Propagator and Magnus Cumulant Definitions -/

section Definitions

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- The **two-parameter left Dyson propagator** of a path `A : ℝ → B` from initial time `t₀`
to target time `t`, defined via the shifted left Dyson series
`TauCeti.dysonSeriesLeft (fun s ↦ A (t₀ + s)) (t - t₀)`. When `B` is complete and `A` is
continuous, `t ↦ dysonPropagator A t t₀` solves `U'(t) = A(t) * U(t)` with `U(t₀) = 1`. -/
def dysonPropagator (A : ℝ → B) (t t₀ : ℝ) : B :=
  TauCeti.dysonSeriesLeft (fun s ↦ A (t₀ + s)) (t - t₀)

/-- Unfolded definition of `ODE.dysonPropagator`. -/
theorem dysonPropagator_def (A : ℝ → B) (t t₀ : ℝ) :
    dysonPropagator A t t₀ = TauCeti.dysonSeriesLeft (fun s ↦ A (t₀ + s)) (t - t₀) := by rfl

/-- Evaluating `ODE.dysonPropagator` at coinciding times yields `1`. -/
@[simp]
theorem dysonPropagator_self (A : ℝ → B) (t₀ : ℝ) :
    dysonPropagator A t₀ t₀ = 1 := by
  rw [dysonPropagator_def, sub_self, TauCeti.dysonSeriesLeft_zero]

/-- Anchoring `ODE.dysonPropagator` at initial time `0` recovers `TauCeti.dysonSeriesLeft`. -/
@[simp]
theorem dysonPropagator_zero_right (A : ℝ → B) (t : ℝ) :
    dysonPropagator A t 0 = TauCeti.dysonSeriesLeft A t := by
  simp [dysonPropagator_def]

/-- The **first Magnus cumulant** `Ω₁(t, t₀) = ∫_{t₀}^t A(s) ds`. -/
def magnusOne (A : ℝ → B) (t t₀ : ℝ) : B :=
  ∫ s in t₀..t, A s

/-- Unfolded integral formula for `ODE.magnusOne`. -/
theorem magnusOne_def (A : ℝ → B) (t t₀ : ℝ) :
    magnusOne A t t₀ = ∫ s in t₀..t, A s := by rfl

/-- Evaluating `ODE.magnusOne` at coinciding times yields `0`. -/
@[simp]
theorem magnusOne_self (A : ℝ → B) (t₀ : ℝ) :
    magnusOne A t₀ t₀ = 0 := by
  rw [magnusOne_def, intervalIntegral.integral_same]

/-- The **second Magnus cumulant**
`Ω₂(t, t₀) = (1 / 2) ∫_{t₀}^t ∫_{t₀}^{s₁} [A(s₁), A(s₂)] ds₂ ds₁`. -/
def magnusTwo (A : ℝ → B) (t t₀ : ℝ) : B :=
  (2⁻¹ : ℝ) • ∫ s₁ in t₀..t, ∫ s₂ in t₀..s₁, (A s₁ * A s₂ - A s₂ * A s₁)

/-- Unfolded double-integral formula for `ODE.magnusTwo`. -/
theorem magnusTwo_def (A : ℝ → B) (t t₀ : ℝ) :
    magnusTwo A t t₀ =
      (2⁻¹ : ℝ) • ∫ s₁ in t₀..t, ∫ s₂ in t₀..s₁, (A s₁ * A s₂ - A s₂ * A s₁) := by rfl

/-- Evaluating `ODE.magnusTwo` at coinciding times yields `0`. -/
@[simp]
theorem magnusTwo_self (A : ℝ → B) (t₀ : ℝ) :
    magnusTwo A t₀ t₀ = 0 := by
  rw [magnusTwo_def, intervalIntegral.integral_same, smul_zero]

/-- The **third Magnus cumulant**
`Ω₃(t, t₀) = (1 / 6) ∫_{t₀}^t ∫_{t₀}^{s₁} ∫_{t₀}^{s₂} ([A(s₁), [A(s₂), A(s₃)]] +
[A(s₃), [A(s₂), A(s₁)]]) ds₃ ds₂ ds₁`. -/
def magnusThree (A : ℝ → B) (t t₀ : ℝ) : B :=
  (6⁻¹ : ℝ) • ∫ s₁ in t₀..t, ∫ s₂ in t₀..s₁, ∫ s₃ in t₀..s₂,
    ((A s₁ * (A s₂ * A s₃ - A s₃ * A s₂) - (A s₂ * A s₃ - A s₃ * A s₂) * A s₁) +
      (A s₃ * (A s₂ * A s₁ - A s₁ * A s₂) - (A s₂ * A s₁ - A s₁ * A s₂) * A s₃))

/-- Unfolded triple-integral formula for `ODE.magnusThree`. -/
theorem magnusThree_def (A : ℝ → B) (t t₀ : ℝ) :
    magnusThree A t t₀ =
      (6⁻¹ : ℝ) • ∫ s₁ in t₀..t, ∫ s₂ in t₀..s₁, ∫ s₃ in t₀..s₂,
        ((A s₁ * (A s₂ * A s₃ - A s₃ * A s₂) - (A s₂ * A s₃ - A s₃ * A s₂) * A s₁) +
          (A s₃ * (A s₂ * A s₁ - A s₁ * A s₂) - (A s₂ * A s₁ - A s₁ * A s₂) * A s₃)) := by
  rfl

/-- Evaluating `ODE.magnusThree` at coinciding times yields `0`. -/
@[simp]
theorem magnusThree_self (A : ℝ → B) (t₀ : ℝ) :
    magnusThree A t₀ t₀ = 0 := by
  rw [magnusThree_def, intervalIntegral.integral_same, smul_zero]

/-- For a pairwise commuting path `A`, `magnusTwo A t t₀ = 0` for all `t, t₀ : ℝ`. -/
theorem magnusTwo_eq_zero_of_commute {A : ℝ → B} (hcomm : ∀ s₁ s₂, Commute (A s₁) (A s₂))
    (t t₀ : ℝ) : magnusTwo A t t₀ = 0 := by
  rw [magnusTwo_def]
  have hz : ∀ s₁ s₂, A s₁ * A s₂ - A s₂ * A s₁ = 0 := fun s₁ s₂ ↦ sub_eq_zero.mpr (hcomm s₁ s₂).eq
  simp [hz]

/-- For a pairwise commuting path `A`, `magnusThree A t t₀ = 0` for all `t, t₀ : ℝ`. -/
theorem magnusThree_eq_zero_of_commute {A : ℝ → B} (hcomm : ∀ s₁ s₂, Commute (A s₁) (A s₂))
    (t t₀ : ℝ) : magnusThree A t t₀ = 0 := by
  rw [magnusThree_def]
  have hz : ∀ s₁ s₂, A s₁ * A s₂ - A s₂ * A s₁ = 0 := fun s₁ s₂ ↦ sub_eq_zero.mpr (hcomm s₁ s₂).eq
  simp [hz]

end Definitions

/-! ### 2. Propagator Calculus, Cocycle Law, Invertibility, and Unitarity -/

section PropagatorCalculus

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] {A : ℝ → B}

attribute [local instance] TauCeti.normedAlgebraRatOfReal

omit [CompleteSpace B] in
private lemma eq_of_hasDerivAt_eq_of_eq {F G d : ℝ → B} {t₀ : ℝ}
    (hF : ∀ τ, HasDerivAt F (d τ) τ) (hG : ∀ τ, HasDerivAt G (d τ) τ)
    (h0 : F t₀ = G t₀) (t : ℝ) : F t = G t := by
  have hd : ∀ τ : ℝ, HasDerivAt (fun s ↦ F s - G s) 0 τ := fun τ ↦
    ((hF τ).sub (hG τ)).congr_deriv (sub_self _)
  have hc := is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt)
    (fun τ ↦ (hd τ).deriv) t t₀
  rw [sub_eq_zero.mpr h0] at hc
  exact sub_eq_zero.mp hc

/-- The two-parameter left Dyson propagator of a continuous path is jointly continuous on
`ℝ × ℝ`. -/
theorem continuous_dysonPropagator (hA : Continuous A) :
    Continuous (fun q : ℝ × ℝ ↦ dysonPropagator A q.1 q.2) := by
  have hjoint : Continuous (Function.uncurry fun t₀ s : ℝ ↦ A (t₀ + s)) :=
    hA.comp (continuous_fst.add continuous_snd)
  have hp := TauCeti.continuous_parametric_dysonSeriesLeft hjoint
  exact hp.comp (continuous_snd.prodMk (continuous_fst.sub continuous_snd))

/-- **Forward differential equation.** With initial time `t₀` fixed, `t ↦ dysonPropagator A t t₀`
solves `U'(t) = A(t) * U(t)` everywhere on `ℝ`. -/
theorem hasDerivAt_dysonPropagator_left (hA : Continuous A) (t t₀ : ℝ) :
    HasDerivAt (fun τ ↦ dysonPropagator A τ t₀) (A t * dysonPropagator A t t₀) t := by
  have hshift : Continuous (fun s ↦ A (t₀ + s)) := hA.comp (continuous_const.add continuous_id)
  have hsub : HasDerivAt (fun τ ↦ τ - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  have hd := (TauCeti.hasDerivAt_dysonSeriesLeft hshift (t - t₀)).scomp t hsub
  simpa only [dysonPropagator_def, smul_eq_mul, one_smul, add_sub_cancel, Function.comp_def]
    using hd

/-- **Two-time uniqueness for left linear ODEs.** Every global solution of `Y'(t) = A(t) * Y(t)`
satisfies `Y(t) = dysonPropagator A t t₀ * Y(t₀)` for all `t, t₀ : ℝ`. -/
theorem eq_dysonPropagator_mul (hA : Continuous A) {Y : ℝ → B}
    (hY : ∀ t, HasDerivAt Y (A t * Y t) t) (t t₀ : ℝ) :
    Y t = dysonPropagator A t t₀ * Y t₀ := by
  have hshift : Continuous (fun s ↦ A (t₀ + s)) := hA.comp (continuous_const.add continuous_id)
  have hf : ∀ s, HasDerivAt (fun r ↦ Y (t₀ + r)) (A (t₀ + s) * Y (t₀ + s)) s := fun s ↦ by
    have hadd : HasDerivAt (fun r ↦ t₀ + r) 1 s := (hasDerivAt_id s).const_add t₀
    simpa only [Function.comp_def, one_smul] using (hY (t₀ + s)).scomp s hadd
  have h := TauCeti.eq_dysonSeriesLeft_mul hshift hf (t - t₀)
  simpa only [dysonPropagator_def, add_sub_cancel, add_zero] using h

/-- **Chapman–Kolmogorov cocycle law.** For a continuous path `A`,
`dysonPropagator A t s * dysonPropagator A s t₀ = dysonPropagator A t t₀`. -/
theorem dysonPropagator_mul_dysonPropagator (hA : Continuous A) (t s t₀ : ℝ) :
    dysonPropagator A t s * dysonPropagator A s t₀ = dysonPropagator A t t₀ :=
  (eq_dysonPropagator_mul hA (fun τ ↦ hasDerivAt_dysonPropagator_left hA τ t₀) t s).symm

/-- Reversing the time parameters gives a two-sided multiplicative inverse:
`dysonPropagator A t t₀ * dysonPropagator A t₀ t = 1`. -/
theorem dysonPropagator_mul_swap (hA : Continuous A) (t t₀ : ℝ) :
    dysonPropagator A t t₀ * dysonPropagator A t₀ t = 1 := by
  rw [dysonPropagator_mul_dysonPropagator hA t t₀ t, dysonPropagator_self]

/-- Every value of `ODE.dysonPropagator` for a continuous path is a unit in `B`. -/
theorem isUnit_dysonPropagator (hA : Continuous A) (t t₀ : ℝ) :
    IsUnit (dysonPropagator A t t₀) :=
  ⟨⟨dysonPropagator A t t₀, dysonPropagator A t₀ t,
    dysonPropagator_mul_swap hA t t₀, dysonPropagator_mul_swap hA t₀ t⟩, rfl⟩

/-- The reversed propagator `dysonPropagator A t₀ t` equals the right Dyson series of the negated
shifted path `s ↦ -(A (t₀ + s))` evaluated at `t - t₀`. -/
theorem dysonPropagator_swap_eq_dysonSeries_neg (hA : Continuous A) (t t₀ : ℝ) :
    dysonPropagator A t₀ t = TauCeti.dysonSeries (fun s ↦ -(A (t₀ + s))) (t - t₀) := by
  have hshift : Continuous (fun s ↦ A (t₀ + s)) := hA.comp (continuous_const.add continuous_id)
  have hu : dysonPropagator A t₀ t * dysonPropagator A t t₀ = 1 :=
    dysonPropagator_mul_swap hA t₀ t
  have hw :
      dysonPropagator A t t₀ * TauCeti.dysonSeries (fun s ↦ -(A (t₀ + s))) (t - t₀) = 1 := by
    rw [dysonPropagator_def]
    exact TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hshift (t - t₀)
  rw [← mul_one (dysonPropagator A t₀ t), ← hw, ← mul_assoc, hu, one_mul]

/-- Factorization through time `0`:
`dysonPropagator A t t₀ = TauCeti.dysonSeriesLeft A t * TauCeti.dysonSeries (-A) t₀`. -/
theorem dysonPropagator_eq_dysonSeriesLeft_mul_dysonSeries_neg (hA : Continuous A) (t t₀ : ℝ) :
    dysonPropagator A t t₀ = TauCeti.dysonSeriesLeft A t * TauCeti.dysonSeries (-A) t₀ := by
  have h0 : dysonPropagator A 0 t₀ = TauCeti.dysonSeries (-A) t₀ := by
    have h1 : dysonPropagator A 0 t₀ * TauCeti.dysonSeriesLeft A t₀ = 1 := by
      rw [← dysonPropagator_zero_right A t₀, dysonPropagator_mul_swap hA 0 t₀]
    have h2 : TauCeti.dysonSeriesLeft A t₀ * TauCeti.dysonSeries (-A) t₀ = 1 :=
      TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA t₀
    rw [← mul_one (dysonPropagator A 0 t₀), ← h2, ← mul_assoc, h1, one_mul]
  rw [← dysonPropagator_mul_dysonPropagator hA t 0 t₀, dysonPropagator_zero_right, h0]

/-- **Backward (adjoint) differential equation.** With target time `t` fixed,
`σ ↦ dysonPropagator A t σ` has derivative `-(dysonPropagator A t t₀ * A t₀)` at `t₀`. -/
theorem hasDerivAt_dysonPropagator_right (hA : Continuous A) (t t₀ : ℝ) :
    HasDerivAt (fun σ ↦ dysonPropagator A t σ) (-(dysonPropagator A t t₀ * A t₀)) t₀ := by
  have heq : (fun σ ↦ dysonPropagator A t σ) =
      fun σ ↦ TauCeti.dysonSeriesLeft A t * TauCeti.dysonSeries (-A) σ :=
    funext fun σ ↦ dysonPropagator_eq_dysonSeriesLeft_mul_dysonSeries_neg hA t σ
  rw [heq]
  have hd := (TauCeti.hasDerivAt_dysonSeries hA.neg t₀).const_mul (TauCeti.dysonSeriesLeft A t)
  refine hd.congr_deriv ?_
  rw [Pi.neg_apply, mul_neg, mul_neg, ← mul_assoc,
    ← dysonPropagator_eq_dysonSeriesLeft_mul_dysonSeries_neg hA t t₀]

/-- For a constant generator `a : B`, the two-parameter propagator reduces to
`exp ((t - t₀) • a)`. -/
@[simp]
theorem dysonPropagator_const (a : B) (t t₀ : ℝ) :
    dysonPropagator (fun _ ↦ a) t t₀ = NormedSpace.exp ((t - t₀) • a) := by
  rw [dysonPropagator_def, TauCeti.dysonSeriesLeft_const]

section Unitary

variable [StarRing B] [ContinuousStar B]

/-- For a continuous skew-adjoint path `A`, the star-adjoint of `dysonPropagator A t t₀` equals
the time-reversed propagator `dysonPropagator A t₀ t`. -/
theorem star_dysonPropagator (hA : Continuous A) (hskew : ∀ t, star (A t) = -A t)
    (t t₀ : ℝ) : star (dysonPropagator A t t₀) = dysonPropagator A t₀ t := by
  have : StarModule ℝ B :=
    ⟨fun r x ↦ by simpa using map_real_smul (starAddEquiv : B ≃+ B) continuous_star r x⟩
  have hshift : Continuous (fun s ↦ A (t₀ + s)) := hA.comp (continuous_const.add continuous_id)
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun τ ↦ star (TauCeti.dysonSeriesLeft (fun r ↦ A (t₀ + r)) τ))
        (star (TauCeti.dysonSeriesLeft (fun r ↦ A (t₀ + r)) s) * (-(A (t₀ + s)))) s :=
    fun s ↦ by
      refine (TauCeti.hasDerivAt_dysonSeriesLeft hshift s).star.congr_deriv ?_
      simp [star_mul, hskew]
  have h := TauCeti.eq_mul_dysonSeries hshift.neg hderiv (t - t₀)
  simp only [TauCeti.dysonSeriesLeft_zero, star_one, one_mul] at h
  rw [dysonPropagator_def, dysonPropagator_swap_eq_dysonSeries_neg hA]
  exact h

/-- **Unitarity of skew-adjoint Dyson propagators.** If `A` is continuous and skew-adjoint, then
`dysonPropagator A t t₀ ∈ unitary B` for all `t, t₀ : ℝ`. -/
theorem dysonPropagator_mem_unitary (hA : Continuous A) (hskew : ∀ t, star (A t) = -A t)
    (t t₀ : ℝ) : dysonPropagator A t t₀ ∈ unitary B := by
  rw [Unitary.mem_iff, star_dysonPropagator hA hskew t t₀]
  exact ⟨dysonPropagator_mul_swap hA t₀ t, dysonPropagator_mul_swap hA t t₀⟩

end Unitary

end PropagatorCalculus

/-! ### 3. Magnus Cumulant Derivatives, Structural Invariance, and Commuting Case -/

section CumulantCalculus

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] {A : ℝ → B}

attribute [local instance] TauCeti.normedAlgebraRatOfReal

private lemma mul_intervalIntegral_eq {f : ℝ → B} (hf : Continuous f) (c : B) (a b : ℝ) :
    c * (∫ s in a..b, f s) = ∫ s in a..b, c * f s :=
  ((ContinuousLinearMap.mul ℝ B c).intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm

private lemma intervalIntegral_mul_eq {f : ℝ → B} (hf : Continuous f) (c : B) (a b : ℝ) :
    (∫ s in a..b, f s) * c = ∫ s in a..b, f s * c :=
  (((ContinuousLinearMap.mul ℝ B).flip c).intervalIntegral_comp_comm
    (hf.intervalIntegrable a b)).symm

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
private lemma cont_add {f g : ℝ → B} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun s ↦ f s + g s) := hf.add hg

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
private lemma cont_sub {f g : ℝ → B} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun s ↦ f s - g s) := hf.sub hg

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
private lemma cont_mul {f g : ℝ → B} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun s ↦ f s * g s) := hf.mul hg

omit [CompleteSpace B] in
private lemma intervalIntegral_add_of_cont {f g : ℝ → B} (hf : Continuous f) (hg : Continuous g)
    (a b : ℝ) : (∫ s in a..b, (f s + g s)) = (∫ s in a..b, f s) + (∫ s in a..b, g s) :=
  intervalIntegral.integral_add (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)

omit [CompleteSpace B] in
private lemma intervalIntegral_sub_of_cont {f g : ℝ → B} (hf : Continuous f) (hg : Continuous g)
    (a b : ℝ) : (∫ s in a..b, (f s - g s)) = (∫ s in a..b, f s) - (∫ s in a..b, g s) :=
  intervalIntegral.integral_sub (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)

/-- **Derivative of `ODE.magnusOne`.** For continuous `A`, `t ↦ magnusOne A t t₀` has derivative
`A t` everywhere on `ℝ`. -/
theorem hasDerivAt_magnusOne (hA : Continuous A) (t t₀ : ℝ) :
    HasDerivAt (fun τ ↦ magnusOne A τ t₀) (A t) t := by
  simpa only [magnusOne_def] using (hA.integral_hasStrictDerivAt t₀ t).hasDerivAt

/-- For continuous `A`, `t ↦ magnusOne A t t₀` is continuous on `ℝ`. -/
theorem continuous_magnusOne (hA : Continuous A) (t₀ : ℝ) :
    Continuous (fun τ ↦ magnusOne A τ t₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_magnusOne hA t t₀).continuousAt

private lemma magnusTwo_integrand_eq (hA : Continuous A) (t₀ s₁ : ℝ) :
    (∫ s₂ in t₀..s₁, (A s₁ * A s₂ - A s₂ * A s₁)) =
      A s₁ * magnusOne A s₁ t₀ - magnusOne A s₁ t₀ * A s₁ := by
  rw [intervalIntegral_sub_of_cont (cont_mul continuous_const hA) (cont_mul hA continuous_const),
    ← mul_intervalIntegral_eq hA (A s₁), ← intervalIntegral_mul_eq hA (A s₁), magnusOne_def]

/-- **Single-integral formula for `ODE.magnusTwo`.** For continuous `A`,
`magnusTwo A t t₀ = (2⁻¹ : ℝ) • ∫ s in t₀..t, (A s * magnusOne A s t₀ - magnusOne A s t₀ * A s)`.
-/
theorem magnusTwo_eq_integral_commutator (hA : Continuous A) (t t₀ : ℝ) :
    magnusTwo A t t₀ =
      (2⁻¹ : ℝ) • ∫ s in t₀..t, (A s * magnusOne A s t₀ - magnusOne A s t₀ * A s) := by
  rw [magnusTwo_def]
  congr 1
  exact intervalIntegral.integral_congr fun s₁ _ ↦ magnusTwo_integrand_eq hA t₀ s₁

/-- **Derivative of `ODE.magnusTwo`.** For continuous `A`, `t ↦ magnusTwo A t t₀` has derivative
`(2⁻¹ : ℝ) • ∫ s in t₀..t, (A t * A s - A s * A t)` at `t`. -/
theorem hasDerivAt_magnusTwo (hA : Continuous A) (t t₀ : ℝ) :
    HasDerivAt (fun τ ↦ magnusTwo A τ t₀)
      ((2⁻¹ : ℝ) • ∫ s in t₀..t, (A t * A s - A s * A t)) t := by
  have heq : (fun τ ↦ magnusTwo A τ t₀) =
      fun τ ↦ (2⁻¹ : ℝ) • ∫ s in t₀..τ, (A s * magnusOne A s t₀ - magnusOne A s t₀ * A s) :=
    funext fun τ ↦ magnusTwo_eq_integral_commutator hA τ t₀
  rw [heq, magnusTwo_integrand_eq hA t₀ t]
  have hcont : Continuous (fun s ↦ A s * magnusOne A s t₀ - magnusOne A s t₀ * A s) :=
    (hA.mul (continuous_magnusOne hA t₀)).sub ((continuous_magnusOne hA t₀).mul hA)
  exact (hcont.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_smul (2⁻¹ : ℝ)

/-- Alternative form of the derivative of `ODE.magnusTwo` in terms of `ODE.magnusOne`. -/
theorem hasDerivAt_magnusTwo_eq_commutator (hA : Continuous A) (t t₀ : ℝ) :
    HasDerivAt (fun τ ↦ magnusTwo A τ t₀)
      ((2⁻¹ : ℝ) • (A t * magnusOne A t t₀ - magnusOne A t t₀ * A t)) t := by
  simpa only [magnusTwo_integrand_eq hA t₀ t] using hasDerivAt_magnusTwo hA t t₀

/-- For continuous `A`, `t ↦ magnusTwo A t t₀` is continuous on `ℝ`. -/
theorem continuous_magnusTwo (hA : Continuous A) (t₀ : ℝ) :
    Continuous (fun τ ↦ magnusTwo A τ t₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_magnusTwo hA t t₀).continuousAt

private lemma magnusOne_mul_const_mul_magnusOne (hA : Continuous A) (C : B) (t t₀ : ℝ) :
    magnusOne A t t₀ * C * magnusOne A t t₀ =
      ∫ s in t₀..t, (A s * C * magnusOne A s t₀ + magnusOne A s t₀ * C * A s) := by
  have hL : ∀ τ, HasDerivAt (fun r ↦ magnusOne A r t₀ * C * magnusOne A r t₀)
      (A τ * C * magnusOne A τ t₀ + magnusOne A τ t₀ * C * A τ) τ := fun τ ↦ by
    have hm1 := (hasDerivAt_magnusOne hA τ t₀).mul_const C
    exact (hm1.mul (hasDerivAt_magnusOne hA τ t₀)).congr_deriv (by noncomm_ring)
  have hcont : Continuous (fun s ↦ A s * C * magnusOne A s t₀ + magnusOne A s t₀ * C * A s) :=
    ((hA.mul continuous_const).mul (continuous_magnusOne hA t₀)).add
      (((continuous_magnusOne hA t₀).mul continuous_const).mul hA)
  have hR : ∀ τ, HasDerivAt
      (fun r ↦ ∫ s in t₀..r, (A s * C * magnusOne A s t₀ + magnusOne A s t₀ * C * A s))
      (A τ * C * magnusOne A τ t₀ + magnusOne A τ t₀ * C * A τ) τ := fun τ ↦
    (hcont.integral_hasStrictDerivAt t₀ τ).hasDerivAt
  have h0 : magnusOne A t₀ t₀ * C * magnusOne A t₀ t₀ =
      ∫ s in t₀..t₀, (A s * C * magnusOne A s t₀ + magnusOne A s t₀ * C * A s) := by simp
  exact eq_of_hasDerivAt_eq_of_eq hL hR h0 t

/-- **Exact square-integral identity.** For continuous `A`,
`magnusOne A t t₀ ^ 2 = ∫ s in t₀..t, (A s * magnusOne A s t₀ + magnusOne A s t₀ * A s)`. -/
theorem sq_magnusOne_eq_integral (hA : Continuous A) (t t₀ : ℝ) :
    magnusOne A t t₀ ^ 2 =
      ∫ s in t₀..t, (A s * magnusOne A s t₀ + magnusOne A s t₀ * A s) := by
  simpa only [pow_two, mul_one, one_mul] using magnusOne_mul_const_mul_magnusOne hA 1 t t₀

/-- **Second iterated integral identity.** For continuous `A`,
`∫ s₁ in t₀..t, ∫ s₂ in t₀..s₁, A s₁ * A s₂` equals
`(2⁻¹ : ℝ) • magnusOne A t t₀ ^ 2 + magnusTwo A t t₀`. -/
theorem iterTwo_eq_half_sq_add_magnusTwo (hA : Continuous A) (t t₀ : ℝ) :
    (∫ s₁ in t₀..t, ∫ s₂ in t₀..s₁, A s₁ * A s₂) =
      (2⁻¹ : ℝ) • magnusOne A t t₀ ^ 2 + magnusTwo A t t₀ := by
  have hcongr : (∫ s₁ in t₀..t, ∫ s₂ in t₀..s₁, A s₁ * A s₂) =
      ∫ s₁ in t₀..t, A s₁ * magnusOne A s₁ t₀ := by
    refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
    rw [← mul_intervalIntegral_eq hA (A s₁) t₀ s₁, magnusOne_def]
  have hm1 := continuous_magnusOne hA t₀
  rw [hcongr, sq_magnusOne_eq_integral hA t t₀, magnusTwo_eq_integral_commutator hA t t₀,
    intervalIntegral_add_of_cont (cont_mul hA hm1) (cont_mul hm1 hA),
    intervalIntegral_sub_of_cont (cont_mul hA hm1) (cont_mul hm1 hA), smul_add, smul_sub]
  module

private lemma iterTwo_rev_eq_half_sq_sub_magnusTwo (hA : Continuous A) (t t₀ : ℝ) :
    (∫ s₁ in t₀..t, ∫ s₂ in t₀..s₁, A s₂ * A s₁) =
      (2⁻¹ : ℝ) • magnusOne A t t₀ ^ 2 - magnusTwo A t t₀ := by
  have hcongr : (∫ s₁ in t₀..t, ∫ s₂ in t₀..s₁, A s₂ * A s₁) =
      ∫ s₁ in t₀..t, magnusOne A s₁ t₀ * A s₁ := by
    refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
    rw [← intervalIntegral_mul_eq hA (A s₁) t₀ s₁, magnusOne_def]
  have hm1 := continuous_magnusOne hA t₀
  rw [hcongr, sq_magnusOne_eq_integral hA t t₀, magnusTwo_eq_integral_commutator hA t t₀,
    intervalIntegral_add_of_cont (cont_mul hA hm1) (cont_mul hm1 hA),
    intervalIntegral_sub_of_cont (cont_mul hA hm1) (cont_mul hm1 hA), smul_add, smul_sub]
  module

private def magnusThreeKernel (A : ℝ → B) (t₀ : ℝ) : ℝ → B := fun t ↦
  (3 : ℝ) • (A t * magnusTwo A t t₀ - magnusTwo A t t₀ * A t) +
    (2⁻¹ : ℝ) • (magnusOne A t t₀ ^ 2 * A t) -
    magnusOne A t t₀ * A t * magnusOne A t t₀ +
    (2⁻¹ : ℝ) • (A t * magnusOne A t t₀ ^ 2)

private lemma continuous_magnusThreeKernel (hA : Continuous A) (t₀ : ℝ) :
    Continuous (magnusThreeKernel A t₀) := by
  have heq : magnusThreeKernel A t₀ = fun t ↦
      (3 : ℝ) • (A t * magnusTwo A t t₀ - magnusTwo A t t₀ * A t) +
        (2⁻¹ : ℝ) • (magnusOne A t t₀ ^ 2 * A t) -
        magnusOne A t t₀ * A t * magnusOne A t t₀ +
        (2⁻¹ : ℝ) • (A t * magnusOne A t t₀ ^ 2) := rfl
  rw [heq]
  have hm1 := continuous_magnusOne hA t₀
  have hm2 := continuous_magnusTwo hA t₀
  have hc1 := ((hA.mul hm2).sub (hm2.mul hA)).const_smul (3 : ℝ)
  have hc2 := ((hm1.pow 2).mul hA).const_smul (2⁻¹ : ℝ)
  have hc3 := (hm1.mul hA).mul hm1
  have hc4 := (hA.mul (hm1.pow 2)).const_smul (2⁻¹ : ℝ)
  exact ((hc1.add hc2).sub hc3).add hc4

private lemma magnusThree_inner_eq (hA : Continuous A) (t₀ t s₁ : ℝ) :
    (∫ s₂ in t₀..s₁,
      ((A t * (A s₁ * A s₂ - A s₂ * A s₁) - (A s₁ * A s₂ - A s₂ * A s₁) * A t) +
        (A s₂ * (A s₁ * A t - A t * A s₁) - (A s₁ * A t - A t * A s₁) * A s₂))) =
      A t * (A s₁ * magnusOne A s₁ t₀ - magnusOne A s₁ t₀ * A s₁) -
        (A s₁ * magnusOne A s₁ t₀ - magnusOne A s₁ t₀ * A s₁) * A t +
        (magnusOne A s₁ t₀ * A s₁ * A t - magnusOne A s₁ t₀ * A t * A s₁ -
          A s₁ * A t * magnusOne A s₁ t₀ + A t * A s₁ * magnusOne A s₁ t₀) := by
  have hcomm : Continuous (fun s₂ ↦ A s₁ * A s₂ - A s₂ * A s₁) :=
    cont_sub (cont_mul continuous_const hA) (cont_mul hA continuous_const)
  have ha : Continuous
      (fun s₂ ↦ A t * (A s₁ * A s₂ - A s₂ * A s₁) - (A s₁ * A s₂ - A s₂ * A s₁) * A t) :=
    cont_sub (cont_mul continuous_const hcomm) (cont_mul hcomm continuous_const)
  have hb : Continuous
      (fun s₂ ↦ A s₂ * (A s₁ * A t - A t * A s₁) - (A s₁ * A t - A t * A s₁) * A s₂) :=
    cont_sub (cont_mul hA continuous_const) (cont_mul continuous_const hA)
  rw [intervalIntegral_add_of_cont ha hb,
    intervalIntegral_sub_of_cont
      (cont_mul continuous_const hcomm) (cont_mul hcomm continuous_const),
    ← mul_intervalIntegral_eq hcomm (A t), ← intervalIntegral_mul_eq hcomm (A t),
    magnusTwo_integrand_eq hA t₀ s₁,
    intervalIntegral_sub_of_cont (cont_mul hA continuous_const) (cont_mul continuous_const hA),
    ← intervalIntegral_mul_eq hA (A s₁ * A t - A t * A s₁),
    ← mul_intervalIntegral_eq hA (A s₁ * A t - A t * A s₁), ← magnusOne_def]
  noncomm_ring

private lemma magnusThree_double_integral_eq (hA : Continuous A) (t₀ t : ℝ) :
    (∫ s₁ in t₀..t, ∫ s₂ in t₀..s₁,
      ((A t * (A s₁ * A s₂ - A s₂ * A s₁) - (A s₁ * A s₂ - A s₂ * A s₁) * A t) +
        (A s₂ * (A s₁ * A t - A t * A s₁) - (A s₁ * A t - A t * A s₁) * A s₂))) =
      magnusThreeKernel A t₀ t := by
  have hm1 := continuous_magnusOne hA t₀
  have hc1 : Continuous (fun s₁ ↦ A t * (A s₁ * magnusOne A s₁ t₀ - magnusOne A s₁ t₀ * A s₁) -
      (A s₁ * magnusOne A s₁ t₀ - magnusOne A s₁ t₀ * A s₁) * A t) :=
    cont_sub (cont_mul continuous_const (cont_sub (cont_mul hA hm1) (cont_mul hm1 hA)))
      (cont_mul (cont_sub (cont_mul hA hm1) (cont_mul hm1 hA)) continuous_const)
  have hc2 : Continuous (fun s₁ ↦ magnusOne A s₁ t₀ * A s₁ * A t) :=
    cont_mul (cont_mul hm1 hA) continuous_const
  have hc3 :
      Continuous (fun s₁ ↦ magnusOne A s₁ t₀ * A t * A s₁ + A s₁ * A t * magnusOne A s₁ t₀) :=
    cont_add (cont_mul (cont_mul hm1 continuous_const) hA)
      (cont_mul (cont_mul hA continuous_const) hm1)
  have hc4 : Continuous (fun s₁ ↦ A t * A s₁ * magnusOne A s₁ t₀) :=
    cont_mul (cont_mul continuous_const hA) hm1
  have hrewrite :
      (∫ s₁ in t₀..t, ∫ s₂ in t₀..s₁,
        ((A t * (A s₁ * A s₂ - A s₂ * A s₁) - (A s₁ * A s₂ - A s₂ * A s₁) * A t) +
          (A s₂ * (A s₁ * A t - A t * A s₁) - (A s₁ * A t - A t * A s₁) * A s₂))) =
      ∫ s₁ in t₀..t,
        ((A t * (A s₁ * magnusOne A s₁ t₀ - magnusOne A s₁ t₀ * A s₁) -
            (A s₁ * magnusOne A s₁ t₀ - magnusOne A s₁ t₀ * A s₁) * A t) +
          magnusOne A s₁ t₀ * A s₁ * A t -
          (magnusOne A s₁ t₀ * A t * A s₁ + A s₁ * A t * magnusOne A s₁ t₀) +
          A t * A s₁ * magnusOne A s₁ t₀) := by
    refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
    rw [magnusThree_inner_eq hA t₀ t s₁]
    abel
  rw [hrewrite, intervalIntegral_add_of_cont (cont_sub (cont_add hc1 hc2) hc3) hc4,
    intervalIntegral_sub_of_cont (cont_add hc1 hc2) hc3, intervalIntegral_add_of_cont hc1 hc2]
  have hp1 : (∫ s₁ in t₀..t,
      (A t * (A s₁ * magnusOne A s₁ t₀ - magnusOne A s₁ t₀ * A s₁) -
        (A s₁ * magnusOne A s₁ t₀ - magnusOne A s₁ t₀ * A s₁) * A t)) =
      (2 : ℝ) • (A t * magnusTwo A t t₀ - magnusTwo A t t₀ * A t) := by
    have hdiff : Continuous (fun s₁ ↦ A s₁ * magnusOne A s₁ t₀ - magnusOne A s₁ t₀ * A s₁) :=
      cont_sub (cont_mul hA hm1) (cont_mul hm1 hA)
    rw [intervalIntegral_sub_of_cont
        (cont_mul continuous_const hdiff) (cont_mul hdiff continuous_const),
      ← mul_intervalIntegral_eq hdiff (A t), ← intervalIntegral_mul_eq hdiff (A t),
      magnusTwo_eq_integral_commutator hA t t₀]
    simp only [smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
    norm_num
  have hp2 : (∫ s₁ in t₀..t, magnusOne A s₁ t₀ * A s₁ * A t) =
      ((2⁻¹ : ℝ) • magnusOne A t t₀ ^ 2 - magnusTwo A t t₀) * A t := by
    rw [← intervalIntegral_mul_eq (cont_mul hm1 hA) (A t),
      ← iterTwo_rev_eq_half_sq_sub_magnusTwo hA t t₀]
    refine congrArg (· * A t) (intervalIntegral.integral_congr fun s₁ _ ↦ ?_)
    rw [← intervalIntegral_mul_eq hA (A s₁) t₀ s₁, magnusOne_def]
  have hp3 : (∫ s₁ in t₀..t, (magnusOne A s₁ t₀ * A t * A s₁ + A s₁ * A t * magnusOne A s₁ t₀)) =
      magnusOne A t t₀ * A t * magnusOne A t t₀ := by
    rw [magnusOne_mul_const_mul_magnusOne hA (A t) t t₀]
    refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
    abel
  have hp4 : (∫ s₁ in t₀..t, A t * A s₁ * magnusOne A s₁ t₀) =
      A t * ((2⁻¹ : ℝ) • magnusOne A t t₀ ^ 2 + magnusTwo A t t₀) := by
    have hassoc : (fun s₁ ↦ A t * A s₁ * magnusOne A s₁ t₀) =
        fun s₁ ↦ A t * (A s₁ * magnusOne A s₁ t₀) := funext fun s₁ ↦ mul_assoc _ _ _
    rw [hassoc, ← mul_intervalIntegral_eq (cont_mul hA hm1) (A t),
      ← iterTwo_eq_half_sq_add_magnusTwo hA t t₀]
    refine congrArg (A t * ·) (intervalIntegral.integral_congr fun s₁ _ ↦ ?_)
    rw [← mul_intervalIntegral_eq hA (A s₁) t₀ s₁, magnusOne_def]
  rw [hp1, hp2, hp3, hp4, magnusThreeKernel]
  simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
  module

private lemma magnusThree_eq_integral_kernel (hA : Continuous A) (t t₀ : ℝ) :
    magnusThree A t t₀ = (6⁻¹ : ℝ) • ∫ s₁ in t₀..t, magnusThreeKernel A t₀ s₁ := by
  rw [magnusThree_def]
  congr 1
  exact intervalIntegral.integral_congr fun s₁ _ ↦ magnusThree_double_integral_eq hA t₀ s₁

/-- **Derivative of `ODE.magnusThree`.** For continuous `A`, `t ↦ magnusThree A t t₀` has
derivative `(6⁻¹ : ℝ) ∫_{t₀}^t ∫_{t₀}^{s₁} ([A(t), [A(s₁), A(s₂)]] +
[A(s₂), [A(s₁), A(t)]]) ds₂ ds₁` at `t`. -/
theorem hasDerivAt_magnusThree (hA : Continuous A) (t t₀ : ℝ) :
    HasDerivAt (fun τ ↦ magnusThree A τ t₀)
      ((6⁻¹ : ℝ) • ∫ s₁ in t₀..t, ∫ s₂ in t₀..s₁,
        ((A t * (A s₁ * A s₂ - A s₂ * A s₁) - (A s₁ * A s₂ - A s₂ * A s₁) * A t) +
          (A s₂ * (A s₁ * A t - A t * A s₁) - (A s₁ * A t - A t * A s₁) * A s₂))) t := by
  have heq : (fun τ ↦ magnusThree A τ t₀) =
      fun τ ↦ (6⁻¹ : ℝ) • ∫ s₁ in t₀..τ, magnusThreeKernel A t₀ s₁ :=
    funext fun τ ↦ magnusThree_eq_integral_kernel hA τ t₀
  rw [heq, magnusThree_double_integral_eq hA t₀ t]
  have hderiv := ((continuous_magnusThreeKernel hA t₀).integral_hasStrictDerivAt t₀ t).hasDerivAt
  exact hderiv.const_smul (6⁻¹ : ℝ)

/-- For continuous `A`, `t ↦ magnusThree A t t₀` is continuous on `ℝ`. -/
theorem continuous_magnusThree (hA : Continuous A) (t₀ : ℝ) :
    Continuous (fun τ ↦ magnusThree A τ t₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_magnusThree hA t t₀).continuousAt

section StarAndCommute

section Star

variable [StarRing B] [ContinuousStar B]

private lemma star_intervalIntegral (f : ℝ → B) (hf : Continuous f) (a b : ℝ) :
    star (∫ s in a..b, f s) = ∫ s in a..b, star (f s) := by
  let starCLM : B →L[ℝ] B :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun r x ↦ by
        simpa using map_real_smul (starAddEquiv : B ≃+ B) continuous_star r x
      cont := continuous_star }
  exact (starCLM.intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm

/-- If `A` is continuous and skew-adjoint, then `magnusOne A t t₀` is skew-adjoint. -/
theorem star_magnusOne (hA : Continuous A) (hskew : ∀ t, star (A t) = -A t) (t t₀ : ℝ) :
    star (magnusOne A t t₀) = -magnusOne A t t₀ := by
  rw [magnusOne_def, star_intervalIntegral A hA t₀ t, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ ↦ hskew s

/-- If `A` is continuous and skew-adjoint, then `magnusTwo A t t₀` is skew-adjoint. -/
theorem star_magnusTwo (hA : Continuous A) (hskew : ∀ t, star (A t) = -A t) (t t₀ : ℝ) :
    star (magnusTwo A t t₀) = -magnusTwo A t t₀ := by
  have : StarModule ℝ B :=
    ⟨fun r x ↦ by simpa using map_real_smul (starAddEquiv : B ≃+ B) continuous_star r x⟩
  have hcont : Continuous (fun s ↦ A s * magnusOne A s t₀ - magnusOne A s t₀ * A s) :=
    (hA.mul (continuous_magnusOne hA t₀)).sub ((continuous_magnusOne hA t₀).mul hA)
  rw [magnusTwo_eq_integral_commutator hA t t₀, star_smul, star_trivial,
    star_intervalIntegral _ hcont t₀ t, ← smul_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [star_sub, star_mul, hskew s, star_magnusOne hA hskew s t₀, neg_mul, mul_neg, neg_neg]
  abel

/-- If `A` is continuous and skew-adjoint, then `magnusThree A t t₀` is skew-adjoint. -/
theorem star_magnusThree (hA : Continuous A) (hskew : ∀ t, star (A t) = -A t) (t t₀ : ℝ) :
    star (magnusThree A t t₀) = -magnusThree A t t₀ := by
  have : StarModule ℝ B :=
    ⟨fun r x ↦ by simpa using map_real_smul (starAddEquiv : B ≃+ B) continuous_star r x⟩
  rw [magnusThree_eq_integral_kernel hA t t₀, star_smul, star_trivial,
    star_intervalIntegral _ (continuous_magnusThreeKernel hA t₀) t₀ t, ← smul_neg,
    ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hsA : star (A s) = -A s := hskew s
  have hs1 : star (magnusOne A s t₀) = -magnusOne A s t₀ := star_magnusOne hA hskew s t₀
  have hs2 : star (magnusTwo A s t₀) = -magnusTwo A s t₀ := star_magnusTwo hA hskew s t₀
  have hs1_sq : star (magnusOne A s t₀ ^ 2) = magnusOne A s t₀ ^ 2 := by
    rw [pow_two, star_mul, hs1, neg_mul_neg]
  dsimp only [magnusThreeKernel]
  simp only [star_add, star_sub, star_smul, star_trivial, star_mul, hsA, hs1, hs2,
    hs1_sq, mul_neg, neg_mul, neg_neg, mul_assoc]
  module

/-- Unitarity of the second-order Magnus exponential approximant for a skew-adjoint path. -/
theorem exp_magnusOne_add_magnusTwo_mem_unitary (hA : Continuous A)
    (hskew : ∀ t, star (A t) = -A t) (t t₀ : ℝ) :
    NormedSpace.exp (magnusOne A t t₀ + magnusTwo A t t₀) ∈ unitary B := by
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_add, star_magnusOne hA hskew t t₀,
    star_magnusTwo hA hskew t t₀, neg_add]

/-- Unitarity of the third-order Magnus exponential approximant for a skew-adjoint path. -/
theorem exp_magnusOne_add_magnusTwo_add_magnusThree_mem_unitary (hA : Continuous A)
    (hskew : ∀ t, star (A t) = -A t) (t t₀ : ℝ) :
    NormedSpace.exp (magnusOne A t t₀ + magnusTwo A t t₀ + magnusThree A t t₀) ∈ unitary B := by
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_add, star_add, star_magnusOne hA hskew t t₀,
    star_magnusTwo hA hskew t t₀, star_magnusThree hA hskew t t₀]
  abel

end Star

/-- **Commuting Magnus collapse.** If `A` is continuous and pairwise commuting, then
`dysonPropagator A t t₀ = NormedSpace.exp (magnusOne A t t₀)` identically for all `t, t₀ : ℝ`. -/
theorem dysonPropagator_eq_exp_magnusOne_of_commute (hA : Continuous A)
    (hcomm : ∀ s₁ s₂, Commute (A s₁) (A s₂)) (t t₀ : ℝ) :
    dysonPropagator A t t₀ = NormedSpace.exp (magnusOne A t t₀) := by
  have hcomm_int : ∀ τ, Commute (A τ) (magnusOne A τ t₀) := fun τ ↦ by
    rw [Commute, SemiconjBy, magnusOne_def, mul_intervalIntegral_eq hA (A τ) t₀ τ,
      intervalIntegral_mul_eq hA (A τ) t₀ τ]
    exact intervalIntegral.integral_congr fun s _ ↦ (hcomm τ s).eq
  have hderiv : ∀ τ, HasDerivAt (fun r ↦ NormedSpace.exp (magnusOne A r t₀))
      (A τ * NormedSpace.exp (magnusOne A τ t₀)) τ := fun τ ↦ by
    have hd := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (magnusOne A τ t₀)).comp_hasDerivAt τ
      (hasDerivAt_magnusOne hA τ t₀)
    refine hd.congr_deriv ?_
    rw [TauCeti.expFDeriv_apply_eq_integral]
    have hc : ∀ u : ℝ,
        NormedSpace.exp ((1 - u) • magnusOne A τ t₀) * A τ *
          NormedSpace.exp (u • magnusOne A τ t₀) =
          A τ * NormedSpace.exp (magnusOne A τ t₀) := fun u ↦ by
      have hcu : Commute (A τ) (NormedSpace.exp ((1 - u) • magnusOne A τ t₀)) :=
        ((hcomm_int τ).smul_right (1 - u)).exp_right
      rw [← hcu.eq, mul_assoc, ← NormedSpace.exp_add_smul, sub_add_cancel, one_smul]
    simp_rw [hc]
    simp
  have heq := eq_dysonPropagator_mul hA hderiv t t₀
  simp only [magnusOne_self, NormedSpace.exp_zero, mul_one] at heq
  exact heq.symm

end StarAndCommute

end CumulantCalculus

/-! ### 4. Third-Order Iterated Integral Identity and Dyson Taylor Expansions -/

section IteratedAndDysonTaylor

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] {A : ℝ → B}

/-- **Third iterated integral identity.** For continuous `A`, the triple left Dyson integral
equals `magnusThree + (1/2) (magnusOne * magnusTwo + magnusTwo * magnusOne) + (1/6) magnusOne^3`
identically on `ℝ`. -/
theorem iterThree_eq_magnusThree_add (hA : Continuous A) (t t₀ : ℝ) :
    (∫ s₁ in t₀..t, A s₁ * ∫ s₂ in t₀..s₁, ∫ s₃ in t₀..s₂, A s₂ * A s₃) =
      magnusThree A t t₀ +
        (2⁻¹ : ℝ) • (magnusOne A t t₀ * magnusTwo A t t₀ +
          magnusTwo A t t₀ * magnusOne A t t₀) +
        (6⁻¹ : ℝ) • magnusOne A t t₀ ^ 3 := by
  have hm1 := continuous_magnusOne hA t₀
  have hm2 := continuous_magnusTwo hA t₀
  have hD2_cont : Continuous (fun s₁ ↦ ∫ s₂ in t₀..s₁, ∫ s₃ in t₀..s₂, A s₂ * A s₃) := by
    have heq : (fun s₁ ↦ ∫ s₂ in t₀..s₁, ∫ s₃ in t₀..s₂, A s₂ * A s₃) =
        fun s₁ ↦ (2⁻¹ : ℝ) • magnusOne A s₁ t₀ ^ 2 + magnusTwo A s₁ t₀ :=
      funext fun s₁ ↦ iterTwo_eq_half_sq_add_magnusTwo hA s₁ t₀
    rw [heq]
    exact ((hm1.pow 2).const_smul (2⁻¹ : ℝ)).add hm2
  have hLHS : ∀ τ,
      HasDerivAt (fun r ↦ ∫ s₁ in t₀..r, A s₁ * ∫ s₂ in t₀..s₁, ∫ s₃ in t₀..s₂, A s₂ * A s₃)
        (A τ * ((2⁻¹ : ℝ) • magnusOne A τ t₀ ^ 2 + magnusTwo A τ t₀)) τ := fun τ ↦ by
    rw [← iterTwo_eq_half_sq_add_magnusTwo hA τ t₀]
    exact ((hA.mul hD2_cont).integral_hasStrictDerivAt t₀ τ).hasDerivAt
  have hRHS : ∀ τ,
      HasDerivAt (fun r ↦ magnusThree A r t₀ +
        (2⁻¹ : ℝ) • (magnusOne A r t₀ * magnusTwo A r t₀ +
          magnusTwo A r t₀ * magnusOne A r t₀) +
        (6⁻¹ : ℝ) • magnusOne A r t₀ ^ 3)
        (A τ * ((2⁻¹ : ℝ) • magnusOne A τ t₀ ^ 2 + magnusTwo A τ t₀)) τ := fun τ ↦ by
    have h1 := hasDerivAt_magnusThree hA τ t₀
    have hm1' := hasDerivAt_magnusOne hA τ t₀
    have hm2' := hasDerivAt_magnusTwo_eq_commutator hA τ t₀
    have h12 := ((hm1'.mul hm2').add (hm2'.mul hm1')).const_smul (2⁻¹ : ℝ)
    have hpow3 : HasDerivAt (fun r ↦ magnusOne A r t₀ ^ 3)
        (A τ * (magnusOne A τ t₀ * magnusOne A τ t₀) +
          magnusOne A τ t₀ * (A τ * magnusOne A τ t₀ + magnusOne A τ t₀ * A τ)) τ := by
      have heq3 : (fun r ↦ magnusOne A r t₀ ^ 3) =
          fun r ↦ magnusOne A r t₀ * (magnusOne A r t₀ * magnusOne A r t₀) :=
        funext fun r ↦ pow_three _
      rw [heq3]
      exact hm1'.mul (hm1'.mul hm1')
    refine ((h1.add h12).add (hpow3.const_smul (6⁻¹ : ℝ))).congr_deriv ?_
    rw [magnusThree_double_integral_eq hA t₀ τ, magnusThreeKernel]
    simp only [smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, mul_add, mul_sub, sub_mul,
      pow_two, mul_assoc, smul_smul]
    norm_num
    module
  have heq0 : (∫ s₁ in t₀..t₀, A s₁ * ∫ s₂ in t₀..s₁, ∫ s₃ in t₀..s₂, A s₂ * A s₃) =
      magnusThree A t₀ t₀ +
        (2⁻¹ : ℝ) • (magnusOne A t₀ t₀ * magnusTwo A t₀ t₀ +
          magnusTwo A t₀ t₀ * magnusOne A t₀ t₀) +
        (6⁻¹ : ℝ) • magnusOne A t₀ t₀ ^ 3 := by simp
  exact eq_of_hasDerivAt_eq_of_eq hLHS hRHS heq0 t

private lemma isBigO_dysonSeries_sub_sum_range {p : ℝ → B} (hp : Continuous p) (N : ℕ) :
    (fun t : ℝ ↦ TauCeti.dysonSeries p t - ∑ k ∈ Finset.range N, TauCeti.dysonTerm p k t)
      =O[𝓝 (0 : ℝ)] fun t ↦ |t| ^ N := by
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hp.continuousOn (s := Icc (-1 : ℝ) 1))
  have hC' : ∀ s, |s| ≤ 1 → ‖p s‖ ≤ C := fun s hs ↦ hC s (abs_le.1 hs)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC' 0 (by norm_num))
  refine isBigO_iff.2 ⟨‖(1 : B)‖ * C ^ N * Real.exp C, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
  have ht1 : |t| ≤ 1 := by simpa [Real.dist_eq] using ht
  have hsum : HasSum (fun n ↦ TauCeti.dysonTerm p (n + N) t)
      (TauCeti.dysonSeries p t - ∑ k ∈ Finset.range N, TauCeti.dysonTerm p k t) := by
    have h := TauCeti.hasSum_dysonSeries hp t
    rw [← sub_add_cancel (TauCeti.dysonSeries p t)
      (∑ k ∈ Finset.range N, TauCeti.dysonTerm p k t)] at h
    exact (hasSum_nat_add_iff N).mpr h
  have hbound_sum : HasSum
      (fun n : ℕ ↦ ‖(1 : B)‖ * C ^ N * |t| ^ N * (C ^ n / (n.factorial : ℝ)))
      (‖(1 : B)‖ * C ^ N * Real.exp C * |t| ^ N) := by
    have hexp :=
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) C).mul_left (‖(1 : B)‖ * C ^ N * |t| ^ N)
    rw [Real.exp_eq_exp_ℝ]
    convert hexp using 1
    · ext n
      rw [smul_eq_mul, div_eq_mul_inv]
      ring
    · ring
  have hterm : ∀ n : ℕ, ‖TauCeti.dysonTerm p (n + N) t‖ ≤
      ‖(1 : B)‖ * C ^ N * |t| ^ N * (C ^ n / (n.factorial : ℝ)) := fun n ↦ by
    refine (TauCeti.norm_dysonTerm_le hC' (n + N) ht1).trans ?_
    have hfac : (n.factorial : ℝ) ≤ ((n + N).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right n N)
    have hdiv : ((n + N).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ :=
      inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)) hfac
    have hpow : (C * |t|) ^ n ≤ C ^ n := by
      gcongr
      exact mul_le_of_le_one_right hC0 ht1
    calc ‖(1 : B)‖ * (C * |t|) ^ (n + N) / ((n + N).factorial : ℝ)
        = (‖(1 : B)‖ * (C * |t|) ^ N * (C * |t|) ^ n) * ((n + N).factorial : ℝ)⁻¹ := by
          rw [pow_add, div_eq_mul_inv]; ring
      _ ≤ (‖(1 : B)‖ * (C * |t|) ^ N * C ^ n) * (n.factorial : ℝ)⁻¹ := by
          gcongr
      _ = ‖(1 : B)‖ * C ^ N * |t| ^ N * (C ^ n / (n.factorial : ℝ)) := by
          rw [mul_pow, div_eq_mul_inv]; ring
  have hnorm := tsum_of_norm_bounded hbound_sum hterm
  rw [hsum.tsum_eq] at hnorm
  simpa only [Real.norm_eq_abs, abs_pow, abs_abs] using hnorm

private lemma isBigO_dysonSeriesLeft_sub_sum_range {p : ℝ → B} (hp : Continuous p) (N : ℕ) :
    (fun t : ℝ ↦ TauCeti.dysonSeriesLeft p t -
        ∑ k ∈ Finset.range N,
          MulOpposite.unop (TauCeti.dysonTerm (fun s ↦ MulOpposite.op (p s)) k t))
      =O[𝓝 (0 : ℝ)] fun t ↦ |t| ^ N := by
  have h := (isBigO_dysonSeries_sub_sum_range (MulOpposite.continuous_op.comp hp) N).norm_left
  refine isBigO_norm_left.mp (h.congr_left fun t ↦ ?_)
  have hop :
      MulOpposite.op
          (TauCeti.dysonSeriesLeft p t -
            ∑ k ∈ Finset.range N,
              MulOpposite.unop (TauCeti.dysonTerm (fun s ↦ MulOpposite.op (p s)) k t)) =
        TauCeti.dysonSeries (fun s ↦ MulOpposite.op (p s)) t -
          ∑ k ∈ Finset.range N, TauCeti.dysonTerm (fun s ↦ MulOpposite.op (p s)) k t := by
    change (MulOpposite.opAddEquiv : B ≃+ Bᵐᵒᵖ) _ = _
    simp only [map_sub, map_sum, MulOpposite.opAddEquiv_apply, MulOpposite.op_unop,
      TauCeti.op_dysonSeriesLeft]
  dsimp only [Function.comp_def]
  rw [← hop, MulOpposite.norm_op]

private lemma unop_intervalIntegral (f : ℝ → Bᵐᵒᵖ) (hf : Continuous f) (a b : ℝ) :
    MulOpposite.unop (∫ s in a..b, f s) = ∫ s in a..b, MulOpposite.unop (f s) :=
  ((MulOpposite.opContinuousLinearEquiv ℝ).symm.toContinuousLinearMap.intervalIntegral_comp_comm
    (hf.intervalIntegrable a b)).symm

private lemma unop_dysonTerm_one (hA : Continuous A) (t t₀ : ℝ) :
    MulOpposite.unop (TauCeti.dysonTerm (fun s ↦ MulOpposite.op (A (t₀ + s))) 1 (t - t₀)) =
      magnusOne A t t₀ := by
  have hshift : Continuous (fun s ↦ A (t₀ + s)) := hA.comp (continuous_const.add continuous_id)
  rw [TauCeti.dysonTerm_succ]
  simp_rw [TauCeti.dysonTerm_zero, one_mul]
  rw [unop_intervalIntegral (fun s ↦ MulOpposite.op (A (t₀ + s)))
      (MulOpposite.continuous_op.comp hshift),
    magnusOne_def]
  simp_rw [MulOpposite.unop_op]
  rw [intervalIntegral.integral_comp_add_left A t₀ (a := 0) (b := t - t₀),
    add_zero, add_sub_cancel]

private lemma unop_dysonTerm_two (hA : Continuous A) (t t₀ : ℝ) :
    MulOpposite.unop (TauCeti.dysonTerm (fun s ↦ MulOpposite.op (A (t₀ + s))) 2 (t - t₀)) =
      ∫ s₁ in t₀..t, ∫ s₂ in t₀..s₁, A s₁ * A s₂ := by
  have hshift : Continuous (fun s ↦ A (t₀ + s)) := hA.comp (continuous_const.add continuous_id)
  have ht1 : Continuous (TauCeti.dysonTerm (fun s ↦ MulOpposite.op (A (t₀ + s))) 1) :=
    TauCeti.continuous_dysonTerm (MulOpposite.continuous_op.comp hshift) 1
  rw [TauCeti.dysonTerm_succ,
    unop_intervalIntegral
      (fun s ↦ TauCeti.dysonTerm (fun r ↦ MulOpposite.op (A (t₀ + r))) 1 s *
        MulOpposite.op (A (t₀ + s)))
      (ht1.mul (MulOpposite.continuous_op.comp hshift))]
  simp_rw [MulOpposite.unop_mul, MulOpposite.unop_op]
  have hcongr : (∫ s₁ in (0 : ℝ)..(t - t₀),
      A (t₀ + s₁) *
        MulOpposite.unop (TauCeti.dysonTerm (fun s ↦ MulOpposite.op (A (t₀ + s))) 1 s₁)) =
      ∫ s₁ in (0 : ℝ)..(t - t₀), A (t₀ + s₁) * magnusOne A (t₀ + s₁) t₀ := by
    refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
    have := unop_dysonTerm_one hA (t₀ + s₁) t₀
    simpa only [add_sub_cancel_left] using congrArg (A (t₀ + s₁) * ·) this
  rw [hcongr]
  have hcomp := intervalIntegral.integral_comp_add_left
    (fun r ↦ A r * magnusOne A r t₀) t₀ (a := 0) (b := t - t₀)
  simp only [add_zero, add_sub_cancel] at hcomp
  rw [hcomp]
  refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
  rw [magnusOne_def, mul_intervalIntegral_eq hA (A s₁) t₀ s₁]

private lemma unop_dysonTerm_three (hA : Continuous A) (t t₀ : ℝ) :
    MulOpposite.unop (TauCeti.dysonTerm (fun s ↦ MulOpposite.op (A (t₀ + s))) 3 (t - t₀)) =
      ∫ s₁ in t₀..t, A s₁ * ∫ s₂ in t₀..s₁, ∫ s₃ in t₀..s₂, A s₂ * A s₃ := by
  have hshift : Continuous (fun s ↦ A (t₀ + s)) := hA.comp (continuous_const.add continuous_id)
  have ht2 : Continuous (TauCeti.dysonTerm (fun s ↦ MulOpposite.op (A (t₀ + s))) 2) :=
    TauCeti.continuous_dysonTerm (MulOpposite.continuous_op.comp hshift) 2
  rw [TauCeti.dysonTerm_succ,
    unop_intervalIntegral
      (fun s ↦ TauCeti.dysonTerm (fun r ↦ MulOpposite.op (A (t₀ + r))) 2 s *
        MulOpposite.op (A (t₀ + s)))
      (ht2.mul (MulOpposite.continuous_op.comp hshift))]
  simp_rw [MulOpposite.unop_mul, MulOpposite.unop_op]
  have hcongr : (∫ s₁ in (0 : ℝ)..(t - t₀),
      A (t₀ + s₁) *
        MulOpposite.unop (TauCeti.dysonTerm (fun s ↦ MulOpposite.op (A (t₀ + s))) 2 s₁)) =
      ∫ s₁ in (0 : ℝ)..(t - t₀),
        A (t₀ + s₁) * ∫ s₂ in t₀..(t₀ + s₁), ∫ s₃ in t₀..s₂, A s₂ * A s₃ := by
    refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
    have := unop_dysonTerm_two hA (t₀ + s₁) t₀
    simpa only [add_sub_cancel_left] using congrArg (A (t₀ + s₁) * ·) this
  rw [hcongr]
  have hcomp := intervalIntegral.integral_comp_add_left
    (fun r ↦ A r * ∫ s₂ in t₀..r, ∫ s₃ in t₀..s₂, A s₂ * A s₃) t₀ (a := 0) (b := t - t₀)
  simpa only [add_zero, add_sub_cancel] using hcomp

/-- **Second-order Dyson expansion of the forward propagator.** -/
theorem isBigO_dysonPropagator_sub_secondOrder (hA : Continuous A) (t₀ : ℝ) :
    (fun t : ℝ ↦ dysonPropagator A t t₀ -
        (1 + magnusOne A t t₀ + ∫ s₁ in t₀..t, ∫ s₂ in t₀..s₁, A s₁ * A s₂))
      =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 3 := by
  have hshift : Continuous (fun s ↦ A (t₀ + s)) := hA.comp (continuous_const.add continuous_id)
  have htend : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' t₀ 0 (sub_self t₀)
  refine ((isBigO_dysonSeriesLeft_sub_sum_range hshift 3).comp_tendsto htend).congr'
    (.of_forall fun t ↦ ?_) .rfl
  simp only [Function.comp_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, TauCeti.dysonTerm_zero, MulOpposite.unop_one, dysonPropagator_def,
    unop_dysonTerm_one hA, unop_dysonTerm_two hA]

/-- **Second-order inverse Dyson expansion.** -/
theorem isBigO_dysonPropagator_swap_sub_secondOrder (hA : Continuous A) (t₀ : ℝ) :
    (fun t : ℝ ↦ dysonPropagator A t₀ t -
        (1 - magnusOne A t t₀ + magnusOne A t t₀ ^ 2 -
          ∫ s₁ in t₀..t, ∫ s₂ in t₀..s₁, A s₁ * A s₂))
      =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 3 := by
  have hq : Continuous (fun s ↦ -(A (t₀ + s))) :=
    (hA.comp (continuous_const.add continuous_id)).neg
  have htend : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' t₀ 0 (sub_self t₀)
  refine ((isBigO_dysonSeries_sub_sum_range hq 3).comp_tendsto htend).congr'
    (.of_forall fun t ↦ ?_) .rfl
  dsimp only [Function.comp_apply]
  rw [← dysonPropagator_swap_eq_dysonSeries_neg hA t t₀]
  have ht1 : TauCeti.dysonTerm (fun s ↦ -(A (t₀ + s))) 1 (t - t₀) = -magnusOne A t t₀ := by
    rw [TauCeti.dysonTerm_succ]
    simp_rw [TauCeti.dysonTerm_zero, one_mul, intervalIntegral.integral_neg]
    congr 1
    rw [magnusOne_def, intervalIntegral.integral_comp_add_left A t₀ (a := 0) (b := t - t₀),
      add_zero, add_sub_cancel]
  have ht2 : TauCeti.dysonTerm (fun s ↦ -(A (t₀ + s))) 2 (t - t₀) =
      magnusOne A t t₀ ^ 2 - ∫ s₁ in t₀..t, ∫ s₂ in t₀..s₁, A s₁ * A s₂ := by
    rw [TauCeti.dysonTerm_succ]
    have h1 : ∀ s₁, TauCeti.dysonTerm (fun s ↦ -(A (t₀ + s))) 1 s₁ =
        -magnusOne A (t₀ + s₁) t₀ := fun s₁ ↦ by
      rw [TauCeti.dysonTerm_succ]
      simp_rw [TauCeti.dysonTerm_zero, one_mul, intervalIntegral.integral_neg]
      congr 1
      rw [magnusOne_def, intervalIntegral.integral_comp_add_left A t₀ (a := 0) (b := s₁),
        add_zero]
    have hcongr : (∫ s₁ in (0 : ℝ)..(t - t₀),
        TauCeti.dysonTerm (fun s ↦ -(A (t₀ + s))) 1 s₁ * -(A (t₀ + s₁))) =
        ∫ s₁ in (0 : ℝ)..(t - t₀), magnusOne A (t₀ + s₁) t₀ * A (t₀ + s₁) := by
      refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
      rw [h1 s₁, neg_mul_neg]
    rw [hcongr]
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun r ↦ magnusOne A r t₀ * A r) t₀ (a := 0) (b := t - t₀)
    simp only [add_zero, add_sub_cancel] at hcomp
    rw [hcomp]
    have hrev : (∫ r in t₀..t, magnusOne A r t₀ * A r) =
        ∫ s₁ in t₀..t, ∫ s₂ in t₀..s₁, A s₂ * A s₁ := by
      refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
      rw [magnusOne_def, intervalIntegral_mul_eq hA (A s₁) t₀ s₁]
    rw [hrev, iterTwo_rev_eq_half_sq_sub_magnusTwo hA t t₀,
      iterTwo_eq_half_sq_add_magnusTwo hA t t₀]
    module
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    TauCeti.dysonTerm_zero, ht1, ht2]
  abel

/-- **Third-order Dyson expansion of the forward propagator.** -/
theorem isBigO_dysonPropagator_sub_thirdOrder (hA : Continuous A) (t₀ : ℝ) :
    (fun t : ℝ ↦ dysonPropagator A t t₀ -
        (1 + magnusOne A t t₀ + (∫ s₁ in t₀..t, ∫ s₂ in t₀..s₁, A s₁ * A s₂) +
          ∫ s₁ in t₀..t, A s₁ * ∫ s₂ in t₀..s₁, ∫ s₃ in t₀..s₂, A s₂ * A s₃))
      =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 4 := by
  have hshift : Continuous (fun s ↦ A (t₀ + s)) := hA.comp (continuous_const.add continuous_id)
  have htend : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' t₀ 0 (sub_self t₀)
  refine ((isBigO_dysonSeriesLeft_sub_sum_range hshift 4).comp_tendsto htend).congr'
    (.of_forall fun t ↦ ?_) .rfl
  simp only [Function.comp_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, TauCeti.dysonTerm_zero, MulOpposite.unop_one, dysonPropagator_def,
    unop_dysonTerm_one hA, unop_dysonTerm_two hA, unop_dysonTerm_three hA]

end IteratedAndDysonTaylor

/-! ### 5. Third- and Fourth-Order Magnus Asymptotic Theorems -/

section MagnusAsymptotics

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] {A : ℝ → B}

omit [CompleteSpace B] in
private lemma isBigO_abs_sub_pow_of_le (t₀ : ℝ) (m n : ℕ) (h : n ≤ m) :
    (fun t : ℝ ↦ |t - t₀| ^ m) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ n := by
  have htend : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' t₀ 0 (sub_self t₀)
  simpa only [Function.comp_def, Real.norm_eq_abs] using
    (isBigO_norm_pow_norm_pow_nhds_zero_of_le (E := ℝ) h).comp_tendsto htend

omit [CompleteSpace B] in
private lemma isBigO_abs_sub_pow_two_one (t₀ : ℝ) :
    (fun t : ℝ ↦ |t - t₀| ^ 2) =O[𝓝 t₀] fun t ↦ |t - t₀| :=
  (isBigO_abs_sub_pow_of_le t₀ 2 1 (by norm_num)).congr_right fun _ ↦ pow_one _

omit [CompleteSpace B] in
private lemma uIoc_subset_Icc_of_abs_sub_le {t₀ t R : ℝ} (ht : |t - t₀| ≤ R) {s : ℝ}
    (hs : s ∈ Ι t₀ t) : s ∈ Icc (t₀ - R) (t₀ + R) := by
  have hle : |t₀ - t₀| ≤ R := by simpa using (abs_nonneg (t - t₀)).trans ht
  have ht1 : t₀ - R ≤ t ∧ t ≤ t₀ + R := by
    rcases abs_le.1 ht with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have ht0 : t₀ - R ≤ t₀ ∧ t₀ ≤ t₀ + R := by
    rcases abs_le.1 hle with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  rcases mem_uIcc.1 (uIoc_subset_uIcc hs) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact ⟨by linarith, by linarith⟩

omit [CompleteSpace B] in
private lemma abs_sub_le_of_mem_uIoc {t₀ t s : ℝ} (hs : s ∈ Ι t₀ t) :
    |s - t₀| ≤ |t - t₀| := by
  rcases mem_uIcc.1 (uIoc_subset_uIcc hs) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact abs_le.2 ⟨by linarith [neg_abs_le (t - t₀), abs_nonneg (t - t₀)],
      by linarith [le_abs_self (t - t₀), abs_nonneg (t - t₀)]⟩

omit [CompleteSpace B] in
/-- First-order bound `magnusOne A t t₀ = O(|t - t₀|)` near `t₀`. -/
theorem isBigO_magnusOne (hA : Continuous A) (t₀ : ℝ) :
    (fun t : ℝ ↦ magnusOne A t t₀) =O[𝓝 t₀] fun t ↦ |t - t₀| := by
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hA.continuousOn (s := Icc (t₀ - 1) (t₀ + 1)))
  refine isBigO_iff.2 ⟨max C 0, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds t₀ one_pos] with t ht
  have ht1 : |t - t₀| ≤ 1 := by simpa [Real.dist_eq] using ht
  rw [magnusOne_def, Real.norm_of_nonneg (abs_nonneg _)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
    (hC s (uIoc_subset_Icc_of_abs_sub_le ht1 hs)).trans (le_max_left _ _)

/-- Second-order bound `magnusTwo A t t₀ = O(|t - t₀|^2)` near `t₀`. -/
theorem isBigO_magnusTwo (hA : Continuous A) (t₀ : ℝ) :
    (fun t : ℝ ↦ magnusTwo A t t₀) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 2 := by
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hA.continuousOn (s := Icc (t₀ - 1) (t₀ + 1)))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ ⟨by linarith, by linarith⟩)
  refine isBigO_iff.2 ⟨C ^ 2, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds t₀ one_pos] with t ht
  have ht1 : |t - t₀| ≤ 1 := by simpa [Real.dist_eq] using ht
  rw [magnusTwo_eq_integral_commutator hA t t₀, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num)]
  have hbound : ∀ s ∈ Ι t₀ t,
      ‖A s * magnusOne A s t₀ - magnusOne A s t₀ * A s‖ ≤ 2 * C ^ 2 * |t - t₀| := fun s hs ↦ by
    have hs1 : |s - t₀| ≤ 1 := (abs_sub_le_of_mem_uIoc hs).trans ht1
    have hAs : ‖A s‖ ≤ C := hC s (uIoc_subset_Icc_of_abs_sub_le ht1 hs)
    have hm1s : ‖magnusOne A s t₀‖ ≤ C * |s - t₀| := by
      rw [magnusOne_def]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦
        hC r (uIoc_subset_Icc_of_abs_sub_le hs1 hr)
    have hm1t : ‖magnusOne A s t₀‖ ≤ C * |t - t₀| :=
      hm1s.trans (mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_uIoc hs) hC0)
    calc ‖A s * magnusOne A s t₀ - magnusOne A s t₀ * A s‖
        ≤ ‖A s * magnusOne A s t₀‖ + ‖magnusOne A s t₀ * A s‖ := norm_sub_le _ _
      _ ≤ ‖A s‖ * ‖magnusOne A s t₀‖ + ‖magnusOne A s t₀‖ * ‖A s‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ C * (C * |t - t₀|) + (C * |t - t₀|) * C := by gcongr
      _ = 2 * C ^ 2 * |t - t₀| := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

/-- Third-order bound `magnusThree A t t₀ = O(|t - t₀|^3)` near `t₀`. -/
theorem isBigO_magnusThree (hA : Continuous A) (t₀ : ℝ) :
    (fun t : ℝ ↦ magnusThree A t t₀) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 3 := by
  have hm1' := isBigO_magnusOne hA t₀
  have hm2' := isBigO_magnusTwo hA t₀
  have hA_bdd : A =O[𝓝 t₀] fun _ : ℝ ↦ (1 : ℝ) := hA.continuousAt.tendsto.isBigO_one ℝ
  have hkern : magnusThreeKernel A t₀ =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 2 := by
    have h1 : (fun t ↦ A t * magnusTwo A t t₀) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 2 := by
      simpa using hA_bdd.mul hm2'
    have h2 : (fun t ↦ magnusTwo A t t₀ * A t) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 2 := by
      simpa using hm2'.mul hA_bdd
    have h3 : (fun t ↦ magnusOne A t t₀ ^ 2 * A t) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 2 := by
      simpa using (hm1'.pow 2).mul hA_bdd
    have h4 : (fun t ↦ magnusOne A t t₀ * A t * magnusOne A t t₀) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 2 :=
      ((hm1'.mul hA_bdd).mul hm1').congr_right fun t ↦ by ring
    have h5 : (fun t ↦ A t * magnusOne A t t₀ ^ 2) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 2 := by
      simpa using hA_bdd.mul (hm1'.pow 2)
    change (fun t ↦ (3 : ℝ) • (A t * magnusTwo A t t₀ - magnusTwo A t t₀ * A t) +
        (2⁻¹ : ℝ) • (magnusOne A t t₀ ^ 2 * A t) -
        magnusOne A t t₀ * A t * magnusOne A t t₀ +
        (2⁻¹ : ℝ) • (A t * magnusOne A t t₀ ^ 2)) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 2
    exact ((((h1.sub h2).const_smul_left (3 : ℝ)).add (h3.const_smul_left (2⁻¹ : ℝ))).sub h4).add
      (h5.const_smul_left (2⁻¹ : ℝ))
  obtain ⟨K, hK⟩ := hkern.bound
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hK
  refine isBigO_iff.2 ⟨6⁻¹ * max K 0, ?_⟩
  filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
  rw [magnusThree_eq_integral_kernel hA t t₀, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num)]
  have hbound : ∀ s ∈ Ι t₀ t, ‖magnusThreeKernel A t₀ s‖ ≤ max K 0 * |t - t₀| ^ 2 := fun s hs ↦ by
    have hs_ball : s ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq] at ht ⊢
      exact (abs_sub_le_of_mem_uIoc hs).trans_lt ht
    have hKs : ‖magnusThreeKernel A t₀ s‖ ≤ K * ‖|s - t₀| ^ 2‖ := hball hs_ball
    rw [Real.norm_of_nonneg (sq_nonneg |s - t₀|)] at hKs
    exact (hKs.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
        (abs_sub_le_of_mem_uIoc hs) 2) (le_max_right K 0))
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
  calc 6⁻¹ * ‖∫ s in t₀..t, magnusThreeKernel A t₀ s‖
      ≤ 6⁻¹ * (max K 0 * |t - t₀| ^ 2 * |t - t₀|) := mul_le_mul_of_nonneg_left hint (by norm_num)
    _ = 6⁻¹ * max K 0 * |t - t₀| ^ 3 := by ring

omit [CompleteSpace B] in
private lemma tendsto_abs_sub_zero (t₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ |t - t₀|) (𝓝 t₀) (𝓝 0) :=
  (continuous_abs.comp (continuous_id.sub continuous_const)).tendsto' t₀ 0 (by simp)

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
private lemma isBigO_sq_sub_of_sub {t₀ : ℝ} {f g : ℝ → B} (m : ℕ)
    (hfg : (fun t ↦ f t - g t) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ m)
    (hf : f =O[𝓝 t₀] fun t ↦ |t - t₀|) (hg : g =O[𝓝 t₀] fun t ↦ |t - t₀|) :
    (fun t ↦ f t ^ 2 - g t ^ 2) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ (m + 1) := by
  have h1 : (fun t ↦ (f t - g t) * f t) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ (m + 1) :=
    (hfg.mul hf).congr_right fun t ↦ by ring
  have h2 : (fun t ↦ g t * (f t - g t)) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ (m + 1) :=
    (hg.mul hfg).congr_right fun t ↦ by ring
  refine (h1.add h2).congr_left fun t ↦ ?_
  simp only [pow_two]; noncomm_ring

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
private lemma isBigO_cube_sub_of_sub {t₀ : ℝ} {f g : ℝ → B}
    (hfg : (fun t ↦ f t - g t) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 2)
    (hf : f =O[𝓝 t₀] fun t ↦ |t - t₀|) (hg : g =O[𝓝 t₀] fun t ↦ |t - t₀|) :
    (fun t ↦ f t ^ 3 - g t ^ 3) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 4 := by
  have ha : (fun t ↦ (f t - g t) * f t ^ 2) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 4 :=
    (hfg.mul (hf.pow 2)).congr_right fun t ↦ by ring
  have hb : (fun t ↦ g t * (f t - g t) * f t) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 4 :=
    ((hg.mul hfg).mul hf).congr_right fun t ↦ by ring
  have hc : (fun t ↦ g t ^ 2 * (f t - g t)) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 4 :=
    ((hg.pow 2).mul hfg).congr_right fun t ↦ by ring
  refine ((ha.add hb).add hc).congr_left fun t ↦ ?_
  simp only [pow_three, pow_two]; noncomm_ring

private lemma isBigO_exp_sub_cubic_trunc :
    (fun x : B ↦ NormedSpace.exp x - (1 + x + (2⁻¹ : ℝ) • x ^ 2 + (6⁻¹ : ℝ) • x ^ 3))
      =O[𝓝 (0 : B)] fun x ↦ ‖x‖ ^ 4 := by
  have h := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := B)).isBigO_sub_partialSum_pow 4
  refine h.congr_left fun x ↦ ?_
  simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, NormedSpace.expSeries_apply_eq, Nat.factorial, pow_zero, pow_one]
  norm_num [add_assoc]

private lemma isBigO_log_one_add_sub_cubic_trunc :
    (fun u : B ↦ NormedSpace.log (1 + u) - (u - (2⁻¹ : ℝ) • u ^ 2 + (3⁻¹ : ℝ) • u ^ 3))
      =O[𝓝 (0 : B)] fun u ↦ ‖u‖ ^ 4 := by
  have h :=
    (NormedSpace.log_hasFPowerSeriesOnBall ℝ B).hasFPowerSeriesAt.isBigO_sub_partialSum_pow 4
  refine h.congr_left fun u ↦ ?_
  have hps : (NormedSpace.logSeries ℝ B).partialSum 4 u =
      u - (2⁻¹ : ℝ) • u ^ 2 + (3⁻¹ : ℝ) • u ^ 3 := by
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, NormedSpace.logSeries_apply_eq]
    norm_num [sub_eq_add_neg, add_assoc]
  simp only [hps]

/-- **Third-order Magnus asymptotic theorem.** For continuous `A`,
`dysonPropagator A t t₀ - exp (magnusOne A t t₀ + magnusTwo A t t₀) = O(|t - t₀|^3)` at `𝓝 t₀`. -/
theorem isBigO_dysonPropagator_sub_exp_magnus_two (hA : Continuous A) (t₀ : ℝ) :
    (fun t : ℝ ↦ dysonPropagator A t t₀ -
        NormedSpace.exp (magnusOne A t t₀ + magnusTwo A t t₀))
      =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 3 := by
  have hm1 := isBigO_magnusOne hA t₀
  have hm2 := isBigO_magnusTwo hA t₀
  have hm_sum : (fun t : ℝ ↦ magnusOne A t t₀ + magnusTwo A t t₀) =O[𝓝 t₀] fun t ↦ |t - t₀| :=
    hm1.add (hm2.trans (isBigO_abs_sub_pow_two_one t₀))
  have hexp : (fun t : ℝ ↦ NormedSpace.exp (magnusOne A t t₀ + magnusTwo A t t₀) -
      (1 + (magnusOne A t t₀ + magnusTwo A t t₀) +
        (2⁻¹ : ℝ) • (magnusOne A t t₀ + magnusTwo A t t₀) ^ 2))
      =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 3 :=
    ((NormedSpace.isBigO_exp_sub_quadratic ℝ (A := B)).comp_tendsto
      (hm_sum.trans_tendsto (tendsto_abs_sub_zero t₀))).trans (hm_sum.norm_left.pow 3)
  have hsq : (fun t : ℝ ↦ (2⁻¹ : ℝ) • (magnusOne A t t₀ + magnusTwo A t t₀) ^ 2 -
      (2⁻¹ : ℝ) • magnusOne A t t₀ ^ 2) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 3 := by
    have h12 : (fun t ↦ magnusOne A t t₀ * magnusTwo A t t₀) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 3 :=
      (hm1.mul hm2).congr_right fun t ↦ by ring
    have h21 : (fun t ↦ magnusTwo A t t₀ * magnusOne A t t₀) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 3 :=
      (hm2.mul hm1).congr_right fun t ↦ by ring
    have h22 : (fun t ↦ magnusTwo A t t₀ ^ 2) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 3 :=
      ((hm2.pow 2).congr_right fun t ↦ by ring).trans
        (isBigO_abs_sub_pow_of_le t₀ 4 3 (by norm_num))
    refine (((h12.add h21).add h22).const_smul_left (2⁻¹ : ℝ)).congr_left fun t ↦ ?_
    simp only [Pi.smul_apply, ← smul_sub, pow_two]; congr 1; noncomm_ring
  have hdyson := (isBigO_dysonPropagator_sub_secondOrder hA t₀).congr_left fun t ↦ by
    rw [iterTwo_eq_half_sq_add_magnusTwo hA t t₀]
  exact (hdyson.sub (hexp.add hsq)).congr_left fun t ↦ by abel

/-- **Third-order Magnus logarithm theorem.** For continuous `A`,
`NormedSpace.log (dysonPropagator A t t₀) - (magnusOne A t t₀ + magnusTwo A t t₀) = O(|t - t₀|^3)`
at `𝓝 t₀`. -/
theorem isBigO_log_dysonPropagator_sub_magnus_two (hA : Continuous A) (t₀ : ℝ) :
    (fun t : ℝ ↦ NormedSpace.log (dysonPropagator A t t₀) -
        (magnusOne A t t₀ + magnusTwo A t t₀))
      =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 3 := by
  have hm1 := isBigO_magnusOne hA t₀
  have hm2 := isBigO_magnusTwo hA t₀
  have hdyson := (isBigO_dysonPropagator_sub_secondOrder hA t₀).congr_left fun t ↦ by
    rw [iterTwo_eq_half_sq_add_magnusTwo hA t t₀]
  let u : ℝ → B := fun t ↦ dysonPropagator A t t₀ - 1
  have hu2 : (fun t ↦ u t - (magnusOne A t t₀ + (2⁻¹ : ℝ) • magnusOne A t t₀ ^ 2 +
      magnusTwo A t t₀)) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 3 :=
    hdyson.congr_left fun t ↦ by dsimp only [u]; abel
  have hu_sub_m1 : (fun t ↦ u t - magnusOne A t t₀) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 2 :=
    ((hu2.trans (isBigO_abs_sub_pow_of_le t₀ 3 2 (by norm_num))).add
      (((hm1.pow 2).const_smul_left (2⁻¹ : ℝ)).add hm2)).congr_left fun t ↦ by
        simp only [Pi.smul_apply]; abel
  have hu : u =O[𝓝 t₀] fun t ↦ |t - t₀| :=
    ((hu_sub_m1.trans (isBigO_abs_sub_pow_two_one t₀)).add hm1).congr_left fun t ↦ by abel
  have hlog : (fun t ↦ NormedSpace.log (dysonPropagator A t t₀) -
      (u t - (2⁻¹ : ℝ) • u t ^ 2)) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 3 := by
    have hcomp := (NormedSpace.isBigO_log_one_add_sub_quadratic ℝ B).comp_tendsto
      (hu.trans_tendsto (tendsto_abs_sub_zero t₀))
    refine (hcomp.trans (hu.norm_left.pow 3)).congr_left fun t ↦ ?_
    simp only [Function.comp_def, u, add_sub_cancel]
  have husq := (isBigO_sq_sub_of_sub 2 hu_sub_m1 hu hm1).const_smul_left (2⁻¹ : ℝ)
  refine ((hlog.add hu2).sub husq).congr_left fun t ↦ ?_
  simp only [Pi.smul_apply, smul_sub]; abel

/-- **Fourth-order Magnus asymptotic theorem.** For continuous `A`,
`dysonPropagator A t t₀ - exp (magnusOne A t t₀ + magnusTwo A t t₀ + magnusThree A t t₀) =
  O(|t - t₀|^4)` at `𝓝 t₀`. -/
theorem isBigO_dysonPropagator_sub_exp_magnus_three (hA : Continuous A) (t₀ : ℝ) :
    (fun t : ℝ ↦ dysonPropagator A t t₀ -
        NormedSpace.exp (magnusOne A t t₀ + magnusTwo A t t₀ + magnusThree A t t₀))
      =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 4 := by
  have hm1 := isBigO_magnusOne hA t₀
  have hm2 := isBigO_magnusTwo hA t₀
  have hm3 := isBigO_magnusThree hA t₀
  let x : ℝ → B := fun t ↦ magnusOne A t t₀ + magnusTwo A t t₀ + magnusThree A t t₀
  have hx : x =O[𝓝 t₀] fun t ↦ |t - t₀| :=
    (hm1.add (hm2.trans (isBigO_abs_sub_pow_two_one t₀))).add
      (hm3.trans ((isBigO_abs_sub_pow_of_le t₀ 3 1 (by norm_num)).congr_right fun _ ↦ pow_one _))
  have hx_sub1 : (fun t ↦ x t - magnusOne A t t₀) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 2 :=
    (hm2.add (hm3.trans (isBigO_abs_sub_pow_of_le t₀ 3 2 (by norm_num)))).congr_left
      fun t ↦ by dsimp only [x]; abel
  have hexp : (fun t ↦ NormedSpace.exp (x t) -
      (1 + x t + (2⁻¹ : ℝ) • x t ^ 2 + (6⁻¹ : ℝ) • x t ^ 3))
      =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 4 :=
    (isBigO_exp_sub_cubic_trunc.comp_tendsto
      (hx.trans_tendsto (tendsto_abs_sub_zero t₀))).trans (hx.norm_left.pow 4)
  have hsq : (fun t ↦ (2⁻¹ : ℝ) • x t ^ 2 -
      ((2⁻¹ : ℝ) • magnusOne A t t₀ ^ 2 +
        (2⁻¹ : ℝ) • (magnusOne A t t₀ * magnusTwo A t t₀ +
          magnusTwo A t t₀ * magnusOne A t t₀)))
      =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 4 := by
    have h13 : (fun t ↦ magnusOne A t t₀ * magnusThree A t t₀) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 4 :=
      (hm1.mul hm3).congr_right fun t ↦ by ring
    have h31 : (fun t ↦ magnusThree A t t₀ * magnusOne A t t₀) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 4 :=
      (hm3.mul hm1).congr_right fun t ↦ by ring
    have h22 : (fun t ↦ (magnusTwo A t t₀ + magnusThree A t t₀) ^ 2)
        =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 4 :=
      ((hm2.add (hm3.trans (isBigO_abs_sub_pow_of_le t₀ 3 2 (by norm_num)))).pow 2).congr_right
        fun t ↦ by ring
    refine (((h13.add h31).add h22).const_smul_left (2⁻¹ : ℝ)).congr_left fun t ↦ ?_
    simp only [Pi.smul_apply, x, ← smul_add, ← smul_sub, pow_two]; congr 1; noncomm_ring
  have hcube := (isBigO_cube_sub_of_sub hx_sub1 hx hm1).const_smul_left (6⁻¹ : ℝ)
  have hdyson := (isBigO_dysonPropagator_sub_thirdOrder hA t₀).congr_left fun t ↦ by
    rw [iterTwo_eq_half_sq_add_magnusTwo hA t t₀, iterThree_eq_magnusThree_add hA t t₀]
  refine (hdyson.sub ((hexp.add hsq).add hcube)).congr_left fun t ↦ ?_
  simp only [x, Pi.smul_apply, smul_sub]; abel

/-- **Fourth-order Magnus logarithm theorem.** For continuous `A`,
`NormedSpace.log (dysonPropagator A t t₀) -
  (magnusOne A t t₀ + magnusTwo A t t₀ + magnusThree A t t₀) = O(|t - t₀|^4)` at `𝓝 t₀`. -/
theorem isBigO_log_dysonPropagator_sub_magnus_three (hA : Continuous A) (t₀ : ℝ) :
    (fun t : ℝ ↦ NormedSpace.log (dysonPropagator A t t₀) -
        (magnusOne A t t₀ + magnusTwo A t t₀ + magnusThree A t t₀))
      =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 4 := by
  have hm1 := isBigO_magnusOne hA t₀
  have hm2 := isBigO_magnusTwo hA t₀
  have hm3 := isBigO_magnusThree hA t₀
  let u : ℝ → B := fun t ↦ dysonPropagator A t t₀ - 1
  let d2 : ℝ → B := fun t ↦ (2⁻¹ : ℝ) • magnusOne A t t₀ ^ 2 + magnusTwo A t t₀
  let d3 : ℝ → B := fun t ↦ magnusThree A t t₀ +
    (2⁻¹ : ℝ) • (magnusOne A t t₀ * magnusTwo A t t₀ + magnusTwo A t t₀ * magnusOne A t t₀) +
    (6⁻¹ : ℝ) • magnusOne A t t₀ ^ 3
  have hd2 : d2 =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 2 :=
    ((hm1.pow 2).const_smul_left (2⁻¹ : ℝ)).add hm2
  have hd3 : d3 =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 3 :=
    (hm3.add ((((hm1.mul hm2).congr_right fun t ↦ by ring).add
      ((hm2.mul hm1).congr_right fun t ↦ by ring)).const_smul_left (2⁻¹ : ℝ))).add
      ((hm1.pow 3).const_smul_left (6⁻¹ : ℝ))
  have hu3 : (fun t ↦ u t - (magnusOne A t t₀ + d2 t + d3 t)) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 4 := by
    refine (isBigO_dysonPropagator_sub_thirdOrder hA t₀).congr_left fun t ↦ ?_
    rw [iterTwo_eq_half_sq_add_magnusTwo hA t t₀, iterThree_eq_magnusThree_add hA t t₀]
    dsimp only [u, d2, d3]; abel
  have hu2 : (fun t ↦ u t - (magnusOne A t t₀ + d2 t)) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 3 :=
    ((hu3.trans (isBigO_abs_sub_pow_of_le t₀ 4 3 (by norm_num))).add hd3).congr_left
      fun t ↦ by abel
  have hu1 : (fun t ↦ u t - magnusOne A t t₀) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 2 :=
    ((hu2.trans (isBigO_abs_sub_pow_of_le t₀ 3 2 (by norm_num))).add hd2).congr_left
      fun t ↦ by abel
  have hu : u =O[𝓝 t₀] fun t ↦ |t - t₀| :=
    ((hu1.trans (isBigO_abs_sub_pow_two_one t₀)).add hm1).congr_left fun t ↦ by abel
  have hlog : (fun t ↦ NormedSpace.log (dysonPropagator A t t₀) -
      (u t - (2⁻¹ : ℝ) • u t ^ 2 + (3⁻¹ : ℝ) • u t ^ 3)) =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 4 := by
    have hcomp := isBigO_log_one_add_sub_cubic_trunc.comp_tendsto
      (hu.trans_tendsto (tendsto_abs_sub_zero t₀))
    refine (hcomp.trans (hu.norm_left.pow 4)).congr_left fun t ↦ ?_
    simp only [Function.comp_def, u, add_sub_cancel]
  have husq : (fun t ↦ (2⁻¹ : ℝ) • u t ^ 2 -
      (2⁻¹ : ℝ) • (magnusOne A t t₀ ^ 2 + magnusOne A t t₀ * d2 t + d2 t * magnusOne A t t₀))
      =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 4 := by
    have hd21 : d2 =O[𝓝 t₀] fun t ↦ |t - t₀| := hd2.trans (isBigO_abs_sub_pow_two_one t₀)
    have h1 := isBigO_sq_sub_of_sub 3 hu2 hu (hm1.add hd21)
    have h2 : (fun t ↦ (magnusOne A t t₀ + d2 t) ^ 2 -
        (magnusOne A t t₀ ^ 2 + magnusOne A t t₀ * d2 t + d2 t * magnusOne A t t₀))
        =O[𝓝 t₀] fun t ↦ |t - t₀| ^ 4 :=
      ((hd2.pow 2).congr_right fun t ↦ by ring).congr_left fun t ↦ by
        simp only [pow_two]; noncomm_ring
    refine ((h1.add h2).const_smul_left (2⁻¹ : ℝ)).congr_left fun t ↦ ?_
    simp only [Pi.smul_apply, ← smul_sub]; congr 1; abel
  have hucube := (isBigO_cube_sub_of_sub hu1 hu hm1).const_smul_left (3⁻¹ : ℝ)
  refine (((hlog.add hu3).sub husq).add hucube).congr_left fun t ↦ ?_
  simp only [d2, d3, Pi.smul_apply, smul_sub, mul_add, add_mul, smul_add, smul_mul_assoc,
    mul_smul_comm, smul_smul, pow_three, pow_two, mul_assoc]
  norm_num; module

end MagnusAsymptotics

/-! ### 6. Concrete Non-Autonomous `2 × 2` Matrix Witness -/

section Witness

open scoped Matrix.Norms.Operator

/-- Explicit non-autonomous `2 × 2` upper-triangular path `E₀₀ + t • E₀₁`. -/
def magnusWitnessGenFinTwo (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then t else 0

/-- Unfolded `Matrix.of` formula for `ODE.magnusWitnessGenFinTwo`. -/
theorem magnusWitnessGenFinTwo_def (t : ℝ) :
    magnusWitnessGenFinTwo t =
      Matrix.of (fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (1 : ℝ) else if i = 0 ∧ j = 1 then t else 0) := by rfl

/-- Entrywise evaluation of `ODE.magnusWitnessGenFinTwo`. -/
@[simp]
theorem magnusWitnessGenFinTwo_apply (t : ℝ) (i j : Fin 2) :
    magnusWitnessGenFinTwo t i j =
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then t else 0 := by rfl

/-- Non-degeneracy witness: for `A(t) = magnusWitnessGenFinTwo t`,
`ODE.magnusTwo A 1 0 ≠ 0` (its `(0, 1)` entry equals `-1 / 12`). -/
theorem magnusTwo_magnusWitnessGenFinTwo_ne_zero :
    magnusTwo magnusWitnessGenFinTwo 1 0 ≠ 0 := by
  let E01 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hcomm : ∀ s₁ s₂ : ℝ,
      magnusWitnessGenFinTwo s₁ * magnusWitnessGenFinTwo s₂ -
        magnusWitnessGenFinTwo s₂ * magnusWitnessGenFinTwo s₁ = (s₂ - s₁) • E01 := by
    intro s₁ s₂
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, E01]
  have hinner : ∀ s₁ : ℝ,
      (∫ s₂ in (0 : ℝ)..s₁, (s₂ - s₁) • E01) = (-(s₁ ^ 2 / 2)) • E01 := fun s₁ ↦ by
    have hid : Continuous (fun s₂ : ℝ ↦ s₂) := continuous_id
    rw [intervalIntegral.integral_smul_const,
      intervalIntegral.integral_sub (hid.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      integral_id, intervalIntegral.integral_const]
    congr 1
    simp only [smul_eq_mul]
    ring
  have houter : (∫ s₁ in (0 : ℝ)..1, (-(s₁ ^ 2 / 2)) • E01) = (-(1 / 6 : ℝ)) • E01 := by
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_neg,
      intervalIntegral.integral_div, integral_pow]
    congr 1
    norm_num
  have hval : magnusTwo magnusWitnessGenFinTwo 1 0 = (-(1 / 12 : ℝ)) • E01 := by
    rw [magnusTwo_def]
    simp_rw [hcomm, hinner]
    rw [houter, smul_smul]
    congr 1
    norm_num
  intro hzero
  have h01 := congrFun (congrFun hzero 0) 1
  rw [hval, Matrix.smul_apply, Matrix.zero_apply] at h01
  simp only [E01, Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte, smul_eq_mul, mul_one] at h01
  norm_num at h01

end Witness

end ODE

end
