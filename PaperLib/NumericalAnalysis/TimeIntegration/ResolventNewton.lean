/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Resolvent–Newton Integral Steps for Evolution Equations

Fixed-point equivalence and differentiability theory for shifted resolvent–Newton integral
reformulations of nonlinear evolution initial-value problems `z'(t) = G(z(t))`, `z(0) = z₀` in
real Banach spaces.

## Main definitions

* `PaperLib.NumericalAnalysis.TimeIntegration.newtonIntegralRHS`: the shifted resolvent–Newton
  integral right-hand side `-U(t) + γ • (z₀ + ∫_0^t U(s) ds)`.

## Main results

* `PaperLib.NumericalAnalysis.TimeIntegration.newtonIntegralRHS_zero`,
  `PaperLib.NumericalAnalysis.TimeIntegration.newtonIntegralRHS_add`,
  `PaperLib.NumericalAnalysis.TimeIntegration.newtonIntegralRHS_smul`: evaluation at `0` and
  linearity in `(z₀, U)`.
* `PaperLib.NumericalAnalysis.TimeIntegration.hasDerivAt_newtonIntegralRHS`: derivative `-U'(t) +
  γ • U(t)` under continuity and differentiability of `U`.
* `PaperLib.NumericalAnalysis.TimeIntegration.eq_of_newtonIntegralRHS_fixedPoint`,
  `PaperLib.NumericalAnalysis.TimeIntegration.hasDerivAt_of_newtonIntegralRHS_fixedPoint`,
  `PaperLib.NumericalAnalysis.TimeIntegration.newtonIntegralRHS_fixedPoint_of_hasDerivAt`:
  equivalence between fixed points of the resolvent–Newton integral equation and classical
  solutions of `z'(t) = G(z(t))`, `z(0) = z₀` under standard Lean axioms.

## References

* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd rev. ed., Springer, Berlin, 1996,
  doi:10.1007/978-3-642-05221-7.
* J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., John Wiley &
  Sons, Chichester, 2016, doi:10.1002/9781119121534.
-/

public section

open MeasureTheory

namespace PaperLib.NumericalAnalysis.TimeIntegration

section ResolventNewton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right-hand side `-U(t) + γ • (z₀ + ∫_0^t U(s) ds)` of the shifted resolvent–Newton integral
step. -/
@[expose]
noncomputable def newtonIntegralRHS (γ : ℝ) (z₀ : E) (U : ℝ → E) (t : ℝ) : E :=
  -U t + γ • (z₀ + ∫ s in (0 : ℝ)..t, U s)

@[simp, grind =]
theorem newtonIntegralRHS_zero (γ : ℝ) (z₀ : E) (U : ℝ → E) :
    newtonIntegralRHS γ z₀ U 0 = -U 0 + γ • z₀ := by
  simp [newtonIntegralRHS]

/-- Additivity of `newtonIntegralRHS` in the initial state and velocity curve on `[0, t]`. -/
theorem newtonIntegralRHS_add (γ : ℝ) (z₀ w₀ : E) {U V : ℝ → E} {t : ℝ}
    (hU : IntervalIntegrable U volume 0 t) (hV : IntervalIntegrable V volume 0 t) :
    newtonIntegralRHS γ (z₀ + w₀) (U + V) t =
      newtonIntegralRHS γ z₀ U t + newtonIntegralRHS γ w₀ V t := by
  simp only [newtonIntegralRHS, Pi.add_apply, intervalIntegral.integral_add hU hV]
  abel_nf
  simp only [smul_add]
  abel

/-- Scalar homogeneity of `newtonIntegralRHS` in the initial state and velocity curve. -/
theorem newtonIntegralRHS_smul (γ c : ℝ) (z₀ : E) (U : ℝ → E) (t : ℝ) :
    newtonIntegralRHS γ (c • z₀) (c • U) t = c • newtonIntegralRHS γ z₀ U t := by
  simp only [newtonIntegralRHS, Pi.smul_apply, intervalIntegral.integral_smul, smul_neg,
    smul_add, smul_comm γ c]

/-- Differentiating the resolvent–Newton integral right-hand side yields `-U'(t) + γ • U(t)`. -/
theorem hasDerivAt_newtonIntegralRHS [CompleteSpace E] {γ t : ℝ} {z₀ : E} {U : ℝ → E} {U' : E}
    (hU : Continuous U) (hderiv : HasDerivAt U U' t) :
    HasDerivAt (newtonIntegralRHS γ z₀ U) (-U' + γ • U t) t := by
  change HasDerivAt (fun s ↦ -U s + γ • (z₀ + ∫ u in (0 : ℝ)..s, U u)) (-U' + γ • U t) t
  have hint : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, U u) (U t) t :=
    intervalIntegral.integral_hasDerivAt_right (hU.intervalIntegrable 0 t)
      hU.stronglyMeasurable.stronglyMeasurableAtFilter hU.continuousAt
  have hinner : HasDerivAt (fun s ↦ z₀ + ∫ u in (0 : ℝ)..s, U u) (U t) t := by
    simpa using (hasDerivAt_const t z₀).fun_add hint
  exact hderiv.neg.fun_add (hinner.const_smul γ)

/-- Algebraic fixed-point consistency: if `z` solves `γ • z(t) - G(z(t)) = newtonIntegralRHS` and
satisfies `z(t) = z₀ + ∫_0^t U(s) ds`, then `G(z(t)) = U(t)`. -/
theorem eq_of_newtonIntegralRHS_fixedPoint {γ : ℝ} {z₀ : E} {U z : ℝ → E} {G : E → E}
    (hres : ∀ t, γ • z t - G (z t) = newtonIntegralRHS γ z₀ U t)
    (hfp : ∀ t, z t = z₀ + ∫ s in (0 : ℝ)..t, U s) (t : ℝ) : G (z t) = U t := by
  have h := hres t
  unfold newtonIntegralRHS at h
  rw [← hfp t] at h
  have hneg : -G (z t) = -U t := by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      congrArg (fun v ↦ v - γ • z t) h
  exact neg_inj.mp hneg

/-- Differential fixed-point recovery: a fixed point of the resolvent–Newton integral step with
continuous velocity `U` solves `z'(t) = G(z(t))`, `z(0) = z₀`. -/
theorem hasDerivAt_of_newtonIntegralRHS_fixedPoint [CompleteSpace E]
    {γ : ℝ} {z₀ : E} {U z : ℝ → E} {G : E → E} (hU : Continuous U)
    (hres : ∀ t, γ • z t - G (z t) = newtonIntegralRHS γ z₀ U t)
    (hfp : ∀ t, z t = z₀ + ∫ s in (0 : ℝ)..t, U s) :
    z 0 = z₀ ∧ ∀ t, HasDerivAt z (G (z t)) t := by
  refine ⟨by simp [hfp 0], fun t ↦ ?_⟩
  rw [eq_of_newtonIntegralRHS_fixedPoint hres hfp t, funext hfp]
  have hint : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, U u) (U t) t :=
    intervalIntegral.integral_hasDerivAt_right (hU.intervalIntegrable 0 t)
      hU.stronglyMeasurable.stronglyMeasurableAtFilter hU.continuousAt
  simpa using (hasDerivAt_const t z₀).fun_add hint

/-- Converse fixed-point embedding: any solution of `z'(t) = G(z(t))`, `z(0) = z₀` with
continuous right-hand side `t ↦ G(z(t))` yields a fixed point `U = G ∘ z` of the resolvent–Newton
integral equation. -/
theorem newtonIntegralRHS_fixedPoint_of_hasDerivAt [CompleteSpace E]
    {γ : ℝ} {z₀ : E} {z : ℝ → E} {G : E → E} (h0 : z 0 = z₀)
    (hderiv : ∀ t, HasDerivAt z (G (z t)) t) (hcont : Continuous (fun t ↦ G (z t))) :
    (∀ t, z t = z₀ + ∫ s in (0 : ℝ)..t, G (z s)) ∧
      ∀ t, γ • z t - G (z t) = newtonIntegralRHS γ z₀ (fun s ↦ G (z s)) t := by
  have hfp : ∀ t, z t = z₀ + ∫ s in (0 : ℝ)..t, G (z s) := fun t ↦ by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hderiv s) (hcont.intervalIntegrable 0 t)
    rw [hint, h0]
    abel
  refine ⟨hfp, fun t ↦ ?_⟩
  rw [newtonIntegralRHS, ← hfp t, sub_eq_neg_add]

example :
    (∀ t : ℝ, (2 : ℝ) • Real.exp t - Real.exp t = newtonIntegralRHS 2 (1 : ℝ) Real.exp t) ∧
      (∀ t : ℝ, Real.exp t = 1 + ∫ s in (0 : ℝ)..t, Real.exp s) ∧
      (∀ t : ℝ, HasDerivAt (newtonIntegralRHS 2 (1 : ℝ) Real.exp) (Real.exp t) t) := by
  have hconv := newtonIntegralRHS_fixedPoint_of_hasDerivAt (γ := (2 : ℝ)) (z₀ := (1 : ℝ))
    (z := Real.exp) (G := id) Real.exp_zero Real.hasDerivAt_exp Real.continuous_exp
  refine ⟨hconv.2, hconv.1, fun t ↦ ?_⟩
  convert hasDerivAt_newtonIntegralRHS (γ := (2 : ℝ)) (z₀ := (1 : ℝ))
    Real.continuous_exp (Real.hasDerivAt_exp t) using 1
  rw [smul_eq_mul]
  ring

end ResolventNewton

end PaperLib.NumericalAnalysis.TimeIntegration
