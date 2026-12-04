/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Basic
import TauCeti.Analysis.Calculus.ContDiff.GlueHalfLine

/-!
# Double Antiderivatives, Beta-Weighted Gluing Splines, and Piecewise $C^1$ Panels

This module develops left- and right-anchored iterated antiderivatives on compact intervals,
Beta-weighted `(K + 1)`-fold $C^1$ Hermite gluing splines solving two-point value-and-slope
matching systems, and generic piecewise $C^1$ panel assembly over strictly increasing partitions
`D : Fin (M + 1) → ℝ` (`1 ≤ M`). All definitions and results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `NumericalAnalysis.RadicalHermite.leftDoubleIntegral`,
  `NumericalAnalysis.RadicalHermite.rightDoubleIntegral`: left- and right-anchored double
  antiderivatives on `[a, b]`.
* `NumericalAnalysis.RadicalHermite.gluingKernel`,
  `NumericalAnalysis.RadicalHermite.leftGluingSpline`,
  `NumericalAnalysis.RadicalHermite.rightGluingSpline`: Beta-weighted `(K + 1)`-fold polynomial
  gluing kernel and associated left- and right-anchored gluing splines.
* `NumericalAnalysis.RadicalHermite.leftGluingParams`,
  `NumericalAnalysis.RadicalHermite.rightGluingParams`: explicit `(α, β)` parameter pairs solving
  the two-point value-and-slope Beta-moment system.
* `NumericalAnalysis.RadicalHermite.activePanel`,
  `NumericalAnalysis.RadicalHermite.piecewisePanel`: active subinterval selector and generic
  piecewise panel evaluation over `D : Fin (M + 1) → ℝ`.

## Main results

* `NumericalAnalysis.RadicalHermite.rightDoubleIntegral_eq_leftDoubleIntegral_neg`,
  `NumericalAnalysis.RadicalHermite.hasDerivAt_leftDoubleIntegral`,
  `NumericalAnalysis.RadicalHermite.hasDerivAt_rightDoubleIntegral`,
  `NumericalAnalysis.RadicalHermite.contDiff_two_leftDoubleIntegral`,
  `NumericalAnalysis.RadicalHermite.contDiff_two_rightDoubleIntegral`,
  `NumericalAnalysis.RadicalHermite.leftDoubleIntegral_eq_rightDoubleIntegral_add`,
  `NumericalAnalysis.RadicalHermite.rightDoubleIntegral_eq_leftDoubleIntegral_add`: first and
  second derivative formulas, global $C^2$ regularity for continuous integrands, reflection
  symmetry, and exact affine transformation identities.
* `NumericalAnalysis.RadicalHermite.iteratedDeriv_gluingKernel_left_eq_zero`,
  `NumericalAnalysis.RadicalHermite.iteratedDeriv_gluingKernel_right_eq_zero`,
  `NumericalAnalysis.RadicalHermite.gluingKernel_isBigO_left`,
  `NumericalAnalysis.RadicalHermite.gluingKernel_isBigO_right`: order-`K` derivative vanishing
  and `(K + 1)`-fold endpoint contact estimates for `gluingKernel`.
* `NumericalAnalysis.RadicalHermite.existsUnique_leftGluingParams`,
  `NumericalAnalysis.RadicalHermite.existsUnique_rightGluingParams`: unconditional existence and
  uniqueness of `(α, β)` matching prescribed endpoint value and slope.
* `NumericalAnalysis.RadicalHermite.piecewisePanel_eq_of_Icc`,
  `NumericalAnalysis.RadicalHermite.piecewisePanel_eq_zero_of_le`,
  `NumericalAnalysis.RadicalHermite.piecewisePanel_eq_last_of_ge`,
  `NumericalAnalysis.RadicalHermite.contDiff_one_piecewisePanel`: subinterval restriction formulas
  and global $C^1$ regularity of `piecewisePanel`.

## References

* A. Deaño, D. Huybrechs, and A. Iserles, *Computing Highly Oscillatory Integrals*, Society for
  Industrial and Applied Mathematics (SIAM), Philadelphia, PA, 2017,
  `doi:10.1137/1.9781611975123`.
* L. L. Schumaker, *Spline Functions: Basic Theory*, Cambridge University Press, 2007,
  `doi:10.1017/cbo9780511618994`.
* C. de Boor, *A Practical Guide to Splines*, Springer-Verlag, New York, 1978,
  `doi:10.1007/978-1-4612-6333-3`.
* A. Iserles and S. P. Nørsett, *Efficient quadrature of highly oscillatory integrals using
  derivatives*, Proc. R. Soc. Lond. Ser. A **461** (2005), 1383–1399,
  `doi:10.1098/rspa.2004.1401`.
* A. Erdélyi, *Asymptotic representations of Fourier integrals and the method of stationary phase*,
  J. Soc. Indust. Appl. Math. **3** (1955), 17–27, `doi:10.1137/0103002`.

## Tags

hermite spline, beta kernel, double antiderivative, piecewise regularity, numerical analysis
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Nat

namespace NumericalAnalysis.RadicalHermite

/-! ### 1. Double Antiderivatives on Compact Intervals -/

section DoubleIntegrals

/-- Left-anchored iterated antiderivative `∫ x in a..r, ∫ y in a..x, g y`. -/
@[expose]
noncomputable def leftDoubleIntegral (g : ℝ → ℝ) (a r : ℝ) : ℝ :=
  ∫ x in a..r, ∫ y in a..x, g y

/-- Right-anchored iterated antiderivative `∫ x in r..b, ∫ y in x..b, g y`. -/
@[expose]
noncomputable def rightDoubleIntegral (g : ℝ → ℝ) (b r : ℝ) : ℝ :=
  ∫ x in r..b, ∫ y in x..b, g y

/-- Definition unfolding lemma for `leftDoubleIntegral`. -/
theorem leftDoubleIntegral_def (g : ℝ → ℝ) (a r : ℝ) :
    leftDoubleIntegral g a r = ∫ x in a..r, ∫ y in a..x, g y := rfl

/-- Definition unfolding lemma for `rightDoubleIntegral`. -/
theorem rightDoubleIntegral_def (g : ℝ → ℝ) (b r : ℝ) :
    rightDoubleIntegral g b r = ∫ x in r..b, ∫ y in x..b, g y := rfl

/-- Value of `leftDoubleIntegral g a` at `a`. -/
@[simp, grind =]
theorem leftDoubleIntegral_self (g : ℝ → ℝ) (a : ℝ) :
    leftDoubleIntegral g a a = 0 := by
  simp [leftDoubleIntegral_def]

/-- Value of `rightDoubleIntegral g b` at `b`. -/
@[simp, grind =]
theorem rightDoubleIntegral_self (g : ℝ → ℝ) (b : ℝ) :
    rightDoubleIntegral g b b = 0 := by
  simp [rightDoubleIntegral_def]

/-- Reflection identity
`rightDoubleIntegral g b r = leftDoubleIntegral (fun y ↦ g (-y)) (-b) (-r)`. -/
theorem rightDoubleIntegral_eq_leftDoubleIntegral_neg (g : ℝ → ℝ) (b r : ℝ) :
    rightDoubleIntegral g b r = leftDoubleIntegral (fun y ↦ g (-y)) (-b) (-r) := by
  rw [rightDoubleIntegral_def, leftDoubleIntegral_def]
  have hinner : ∀ x : ℝ, (∫ y in x..b, g y) = ∫ u in (-b)..(-x), g (-u) := fun x ↦ by
    simp
  simp_rw [hinner]
  exact intervalIntegral.integral_comp_neg (a := r) (b := b)
    (fun t : ℝ ↦ ∫ u in (-b)..t, g (-u))

/-- First derivative of `leftDoubleIntegral g a` for continuous `g`. -/
theorem hasDerivAt_leftDoubleIntegral {g : ℝ → ℝ} (hg : Continuous g) (a r : ℝ) :
    HasDerivAt (leftDoubleIntegral g a) (∫ y in a..r, g y) r := by
  have hG : ∀ x : ℝ, HasDerivAt (fun t ↦ ∫ y in a..t, g y) (g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a x)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hG_cont : Continuous (fun t ↦ ∫ y in a..t, g y) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hG x).continuousAt
  change HasDerivAt (fun t ↦ ∫ x in a..t, ∫ y in a..x, g y) (∫ y in a..r, g y) r
  exact intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable a r)
    (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt

/-- Explicit formula for `deriv (leftDoubleIntegral g a) r` when `g` is continuous. -/
theorem deriv_leftDoubleIntegral {g : ℝ → ℝ} (hg : Continuous g) (a r : ℝ) :
    deriv (leftDoubleIntegral g a) r = ∫ y in a..r, g y :=
  (hasDerivAt_leftDoubleIntegral hg a r).deriv

/-- Vanishing of `deriv (leftDoubleIntegral g a)` at `a` when `g` is continuous. -/
@[simp, grind =]
theorem deriv_leftDoubleIntegral_self {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) :
    deriv (leftDoubleIntegral g a) a = 0 := by
  rw [deriv_leftDoubleIntegral hg, intervalIntegral.integral_same]

/-- Second derivative of `leftDoubleIntegral g a` for continuous `g`. -/
theorem hasDerivAt_deriv_leftDoubleIntegral {g : ℝ → ℝ} (hg : Continuous g) (a r : ℝ) :
    HasDerivAt (deriv (leftDoubleIntegral g a)) (g r) r := by
  have hfun : deriv (leftDoubleIntegral g a) = fun x ↦ ∫ y in a..x, g y :=
    funext (deriv_leftDoubleIntegral hg a)
  rw [hfun]
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a r)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

private lemma contDiff_two_of_hasDerivAt {f f' g : ℝ → ℝ}
    (hf : ∀ r : ℝ, HasDerivAt f (f' r) r)
    (hf' : ∀ r : ℝ, HasDerivAt (deriv f) (g r) r)
    (hg : Continuous g) :
    ContDiff ℝ 2 f := by
  rw [show (2 : ℕ∞ω) = ((1 : ℕ∞) : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun r ↦ (hf r).differentiableAt, by simp, ?_⟩
  have h1 : ContDiff ℝ (1 : ℕ∞ω) (deriv f) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun r ↦ (hf' r).differentiableAt, ?_⟩
    have hd2 : deriv (deriv f) = g := funext fun r ↦ (hf' r).deriv
    simpa [hd2] using hg
  exact h1

/-- Global $C^2$ regularity of `leftDoubleIntegral g a` for continuous `g`. -/
@[fun_prop]
theorem contDiff_two_leftDoubleIntegral {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) :
    ContDiff ℝ 2 (leftDoubleIntegral g a) :=
  contDiff_two_of_hasDerivAt (hasDerivAt_leftDoubleIntegral hg a)
    (hasDerivAt_deriv_leftDoubleIntegral hg a) hg

/-- First derivative of `rightDoubleIntegral g b` for continuous `g`. -/
theorem hasDerivAt_rightDoubleIntegral {g : ℝ → ℝ} (hg : Continuous g) (b r : ℝ) :
    HasDerivAt (rightDoubleIntegral g b) (-∫ y in r..b, g y) r := by
  have hfun : rightDoubleIntegral g b = fun t ↦ leftDoubleIntegral (fun y ↦ g (-y)) (-b) (-t) :=
    funext (rightDoubleIntegral_eq_leftDoubleIntegral_neg g b)
  rw [hfun]
  have hg_neg : Continuous (fun y ↦ g (-y)) := hg.comp continuous_neg
  have hcomp := (hasDerivAt_leftDoubleIntegral hg_neg (-b) (-r)).comp r (hasDerivAt_id r).neg
  have hint : (∫ y in (-b)..(-r), g (-y)) = ∫ y in r..b, g y := by
    simp
  refine hcomp.congr_deriv ?_
  rw [hint]
  ring

/-- Explicit formula for `deriv (rightDoubleIntegral g b) r` when `g` is continuous. -/
theorem deriv_rightDoubleIntegral {g : ℝ → ℝ} (hg : Continuous g) (b r : ℝ) :
    deriv (rightDoubleIntegral g b) r = -∫ y in r..b, g y :=
  (hasDerivAt_rightDoubleIntegral hg b r).deriv

/-- Vanishing of `deriv (rightDoubleIntegral g b)` at `b` when `g` is continuous. -/
@[simp, grind =]
theorem deriv_rightDoubleIntegral_self {g : ℝ → ℝ} (hg : Continuous g) (b : ℝ) :
    deriv (rightDoubleIntegral g b) b = 0 := by
  rw [deriv_rightDoubleIntegral hg, intervalIntegral.integral_same, neg_zero]

/-- Second derivative of `rightDoubleIntegral g b` for continuous `g`. -/
theorem hasDerivAt_deriv_rightDoubleIntegral {g : ℝ → ℝ} (hg : Continuous g) (b r : ℝ) :
    HasDerivAt (deriv (rightDoubleIntegral g b)) (g r) r := by
  have hfun : deriv (rightDoubleIntegral g b) =
      fun t ↦ -deriv (leftDoubleIntegral (fun y ↦ g (-y)) (-b)) (-t) := by
    ext t
    have hg_neg : Continuous (fun y ↦ g (-y)) := hg.comp continuous_neg
    rw [deriv_rightDoubleIntegral hg, deriv_leftDoubleIntegral hg_neg]
    have hint : (∫ y in (-b)..(-t), g (-y)) = ∫ y in t..b, g y := by
      simp
    rw [hint]
  rw [hfun]
  have hg_neg : Continuous (fun y ↦ g (-y)) := hg.comp continuous_neg
  have hcomp :=
    ((hasDerivAt_deriv_leftDoubleIntegral hg_neg (-b) (-r)).comp r (hasDerivAt_id r).neg).neg
  refine hcomp.congr_deriv ?_
  simp

/-- Global $C^2$ regularity of `rightDoubleIntegral g b` for continuous `g`. -/
@[fun_prop]
theorem contDiff_two_rightDoubleIntegral {g : ℝ → ℝ} (hg : Continuous g) (b : ℝ) :
    ContDiff ℝ 2 (rightDoubleIntegral g b) :=
  contDiff_two_of_hasDerivAt (hasDerivAt_rightDoubleIntegral hg b)
    (hasDerivAt_deriv_rightDoubleIntegral hg b) hg

/-- Exact affine transformation identity relating `leftDoubleIntegral` on `[a, r]` and
`rightDoubleIntegral` on `[r, b]` for continuous `g`. -/
theorem leftDoubleIntegral_eq_rightDoubleIntegral_add {g : ℝ → ℝ} (hg : Continuous g)
    (a b r A B : ℝ) :
    leftDoubleIntegral g a r + A + B * r =
      rightDoubleIntegral g b r +
        (A + leftDoubleIntegral g a b - b * ∫ y in a..b, g y) +
        (B + ∫ y in a..b, g y) * r := by
  let A' : ℝ := A + leftDoubleIntegral g a b - b * ∫ y in a..b, g y
  let B' : ℝ := B + ∫ y in a..b, g y
  let F : ℝ → ℝ := fun x ↦
    (leftDoubleIntegral g a x + A + B * x) - (rightDoubleIntegral g b x + A' + B' * x)
  have hF : ∀ x : ℝ, HasDerivAt F 0 x := by
    intro x
    have hL : HasDerivAt (fun t ↦ leftDoubleIntegral g a t + A + B * t)
        ((∫ y in a..x, g y) + B) x := by
      refine (((hasDerivAt_leftDoubleIntegral hg a x).add_const A).add
        ((hasDerivAt_id x).const_mul B)).congr_deriv ?_
      ring
    have hR : HasDerivAt (fun t ↦ rightDoubleIntegral g b t + A' + B' * t)
        (-(∫ y in x..b, g y) + B') x := by
      refine (((hasDerivAt_rightDoubleIntegral hg b x).add_const A').add
        ((hasDerivAt_id x).const_mul B')).congr_deriv ?_
      ring
    have hadj : (∫ y in a..x, g y) + (∫ y in x..b, g y) = ∫ y in a..b, g y :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable a x) (hg.intervalIntegrable x b)
    refine (hL.sub hR).congr_deriv ?_
    dsimp [B']
    linarith
  have hconst : F r = F b :=
    is_const_of_deriv_eq_zero (fun x ↦ (hF x).differentiableAt) (fun x ↦ (hF x).deriv) r b
  have hFb : F b = 0 := by
    dsimp [F, A', B']
    rw [rightDoubleIntegral_self]
    ring
  exact sub_eq_zero.mp (hconst.trans hFb)

/-- Reverse affine transformation identity expressing `rightDoubleIntegral` in terms of
`leftDoubleIntegral` for continuous `g`. -/
theorem rightDoubleIntegral_eq_leftDoubleIntegral_add {g : ℝ → ℝ} (hg : Continuous g)
    (a b r A' B' : ℝ) :
    rightDoubleIntegral g b r + A' + B' * r =
      leftDoubleIntegral g a r +
        (A' - leftDoubleIntegral g a b + b * ∫ y in a..b, g y) +
        (B' - ∫ y in a..b, g y) * r := by
  have h := leftDoubleIntegral_eq_rightDoubleIntegral_add hg a b r
    (A' - leftDoubleIntegral g a b + b * ∫ y in a..b, g y) (B' - ∫ y in a..b, g y)
  have hA : (A' - leftDoubleIntegral g a b + b * ∫ y in a..b, g y) +
      leftDoubleIntegral g a b - b * ∫ y in a..b, g y = A' := by ring
  have hB : (B' - ∫ y in a..b, g y) + ∫ y in a..b, g y = B' := by ring
  rw [hA, hB] at h
  exact h.symm

end DoubleIntegrals

/-! ### 2. Beta-Weighted `(K + 1)`-Fold $C^1$ Hermite Gluing Splines -/

section GluingSplines

/-- Beta-weighted polynomial gluing kernel `(y - a)^(K + 1) * (b - y)^(K + 1) * (α + β * y)`. -/
@[expose]
def gluingKernel (K : ℕ) (a b α β y : ℝ) : ℝ :=
  (y - a) ^ (K + 1) * (b - y) ^ (K + 1) * (α + β * y)

/-- Left-matching Beta-weighted gluing spline `rightDoubleIntegral (gluingKernel K a b α β) b r`,
vanishing with its first `K + 2` derivatives at the right endpoint `b`. -/
@[expose]
noncomputable def leftGluingSpline (K : ℕ) (a b α β r : ℝ) : ℝ :=
  rightDoubleIntegral (gluingKernel K a b α β) b r

/-- Right-matching Beta-weighted gluing spline `leftDoubleIntegral (gluingKernel K a b α β) a r`,
vanishing with its first `K + 2` derivatives at the left endpoint `a`. -/
@[expose]
noncomputable def rightGluingSpline (K : ℕ) (a b α β r : ℝ) : ℝ :=
  leftDoubleIntegral (gluingKernel K a b α β) a r

/-- Definition unfolding lemma for `gluingKernel`. -/
theorem gluingKernel_def (K : ℕ) (a b α β y : ℝ) :
    gluingKernel K a b α β y = (y - a) ^ (K + 1) * (b - y) ^ (K + 1) * (α + β * y) := rfl

/-- Definition unfolding lemma for `leftGluingSpline`. -/
theorem leftGluingSpline_def (K : ℕ) (a b α β r : ℝ) :
    leftGluingSpline K a b α β r = rightDoubleIntegral (gluingKernel K a b α β) b r := rfl

/-- Definition unfolding lemma for `rightGluingSpline`. -/
theorem rightGluingSpline_def (K : ℕ) (a b α β r : ℝ) :
    rightGluingSpline K a b α β r = leftDoubleIntegral (gluingKernel K a b α β) a r := rfl

/-- Global continuity of `gluingKernel K a b α β`. -/
@[fun_prop]
theorem continuous_gluingKernel (K : ℕ) (a b α β : ℝ) :
    Continuous (gluingKernel K a b α β) := by
  unfold gluingKernel
  fun_prop

/-- Global smoothness of `gluingKernel K a b α β`. -/
@[fun_prop]
theorem contDiff_gluingKernel (K : ℕ) (a b α β : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (gluingKernel K a b α β) := by
  unfold gluingKernel
  exact (((contDiff_id.sub contDiff_const).pow (K + 1)).mul
    ((contDiff_const.sub contDiff_id).pow (K + 1))).mul
    (contDiff_const.add (contDiff_const.mul contDiff_id))

/-- Reflection identity
`rightGluingSpline K a b α β r = leftGluingSpline K (-b) (-a) α (-β) (-r)`. -/
theorem rightGluingSpline_eq_leftGluingSpline_neg (K : ℕ) (a b α β r : ℝ) :
    rightGluingSpline K a b α β r = leftGluingSpline K (-b) (-a) α (-β) (-r) := by
  rw [rightGluingSpline_def, leftGluingSpline_def, rightDoubleIntegral_eq_leftDoubleIntegral_neg,
    neg_neg, neg_neg]
  congr 1
  ext y
  simp only [gluingKernel_def]
  ring

/-- Vanishing of `leftGluingSpline` at the right endpoint `b`. -/
@[simp, grind =]
theorem leftGluingSpline_right (K : ℕ) (a b α β : ℝ) :
    leftGluingSpline K a b α β b = 0 :=
  rightDoubleIntegral_self _ b

/-- Vanishing of `deriv (leftGluingSpline K a b α β)` at the right endpoint `b`. -/
@[simp, grind =]
theorem deriv_leftGluingSpline_right (K : ℕ) (a b α β : ℝ) :
    deriv (leftGluingSpline K a b α β) b = 0 :=
  deriv_rightDoubleIntegral_self (continuous_gluingKernel K a b α β) b

/-- Vanishing of `rightGluingSpline` at the left endpoint `a`. -/
@[simp, grind =]
theorem rightGluingSpline_left (K : ℕ) (a b α β : ℝ) :
    rightGluingSpline K a b α β a = 0 :=
  leftDoubleIntegral_self _ a

/-- Vanishing of `deriv (rightGluingSpline K a b α β)` at the left endpoint `a`. -/
@[simp, grind =]
theorem deriv_rightGluingSpline_left (K : ℕ) (a b α β : ℝ) :
    deriv (rightGluingSpline K a b α β) a = 0 :=
  deriv_leftDoubleIntegral_self (continuous_gluingKernel K a b α β) a

/-- First derivative of `leftGluingSpline K a b α β`. -/
theorem hasDerivAt_leftGluingSpline (K : ℕ) (a b α β r : ℝ) :
    HasDerivAt (leftGluingSpline K a b α β) (-∫ y in r..b, gluingKernel K a b α β y) r :=
  hasDerivAt_rightDoubleIntegral (continuous_gluingKernel K a b α β) b r

/-- Explicit formula for `deriv (leftGluingSpline K a b α β) r`. -/
theorem deriv_leftGluingSpline (K : ℕ) (a b α β r : ℝ) :
    deriv (leftGluingSpline K a b α β) r = -∫ y in r..b, gluingKernel K a b α β y :=
  deriv_rightDoubleIntegral (continuous_gluingKernel K a b α β) b r

/-- Second derivative of `leftGluingSpline K a b α β`. -/
theorem hasDerivAt_deriv_leftGluingSpline (K : ℕ) (a b α β r : ℝ) :
    HasDerivAt (deriv (leftGluingSpline K a b α β)) (gluingKernel K a b α β r) r :=
  hasDerivAt_deriv_rightDoubleIntegral (continuous_gluingKernel K a b α β) b r

/-- Global $C^2$ regularity of `leftGluingSpline K a b α β`. -/
@[fun_prop]
theorem contDiff_two_leftGluingSpline (K : ℕ) (a b α β : ℝ) :
    ContDiff ℝ 2 (leftGluingSpline K a b α β) :=
  contDiff_two_rightDoubleIntegral (continuous_gluingKernel K a b α β) b

/-- First derivative of `rightGluingSpline K a b α β`. -/
theorem hasDerivAt_rightGluingSpline (K : ℕ) (a b α β r : ℝ) :
    HasDerivAt (rightGluingSpline K a b α β) (∫ y in a..r, gluingKernel K a b α β y) r :=
  hasDerivAt_leftDoubleIntegral (continuous_gluingKernel K a b α β) a r

/-- Explicit formula for `deriv (rightGluingSpline K a b α β) r`. -/
theorem deriv_rightGluingSpline (K : ℕ) (a b α β r : ℝ) :
    deriv (rightGluingSpline K a b α β) r = ∫ y in a..r, gluingKernel K a b α β y :=
  deriv_leftDoubleIntegral (continuous_gluingKernel K a b α β) a r

/-- Second derivative of `rightGluingSpline K a b α β`. -/
theorem hasDerivAt_deriv_rightGluingSpline (K : ℕ) (a b α β r : ℝ) :
    HasDerivAt (deriv (rightGluingSpline K a b α β)) (gluingKernel K a b α β r) r :=
  hasDerivAt_deriv_leftDoubleIntegral (continuous_gluingKernel K a b α β) a r

/-- Global $C^2$ regularity of `rightGluingSpline K a b α β`. -/
@[fun_prop]
theorem contDiff_two_rightGluingSpline (K : ℕ) (a b α β : ℝ) :
    ContDiff ℝ 2 (rightGluingSpline K a b α β) :=
  contDiff_two_leftDoubleIntegral (continuous_gluingKernel K a b α β) a

private lemma iteratedDeriv_succ_succ_of_hasDerivAt_deriv {f g : ℝ → ℝ}
    (hderiv : ∀ x : ℝ, HasDerivAt (deriv f) (g x) x) (m : ℕ) (r : ℝ) :
    iteratedDeriv (m + 2) f r = iteratedDeriv m g r := by
  have hd2 : iteratedDeriv 2 f = g := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, (hderiv x).deriv]
  induction m generalizing r with
  | zero => simp [hd2]
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, iteratedDeriv_succ, funext ih,
      ← iteratedDeriv_succ]

/-- Higher derivatives of `leftGluingSpline K a b α β` of order `m + 2`. -/
theorem iteratedDeriv_succ_succ_leftGluingSpline (K m : ℕ) (a b α β r : ℝ) :
    iteratedDeriv (m + 2) (leftGluingSpline K a b α β) r =
      iteratedDeriv m (gluingKernel K a b α β) r :=
  iteratedDeriv_succ_succ_of_hasDerivAt_deriv (hasDerivAt_deriv_leftGluingSpline K a b α β) m r

/-- Higher derivatives of `rightGluingSpline K a b α β` of order `m + 2`. -/
theorem iteratedDeriv_succ_succ_rightGluingSpline (K m : ℕ) (a b α β r : ℝ) :
    iteratedDeriv (m + 2) (rightGluingSpline K a b α β) r =
      iteratedDeriv m (gluingKernel K a b α β) r :=
  iteratedDeriv_succ_succ_of_hasDerivAt_deriv (hasDerivAt_deriv_rightGluingSpline K a b α β) m r

/-- Left endpoint contact estimate `gluingKernel K a b α β r =O[𝓝 a] (r - a) ^ (K + 1)`. -/
theorem gluingKernel_isBigO_left (K : ℕ) (a b α β : ℝ) :
    (fun r ↦ gluingKernel K a b α β r) =O[𝓝 a] fun r ↦ (r - a) ^ (K + 1) := by
  have hc : Continuous fun r : ℝ ↦ (b - r) ^ (K + 1) * (α + β * r) := by fun_prop
  have hO : (fun r ↦ (r - a) ^ (K + 1) * ((b - r) ^ (K + 1) * (α + β * r))) =O[𝓝 a]
      fun r ↦ (r - a) ^ (K + 1) := by
    simpa using (Asymptotics.isBigO_refl (fun r : ℝ ↦ (r - a) ^ (K + 1)) (𝓝 a)).mul
      (hc.continuousAt.isBigO_one ℝ)
  refine hO.congr' (Eventually.of_forall fun r ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [gluingKernel_def, mul_assoc]

/-- Right endpoint contact estimate `gluingKernel K a b α β r =O[𝓝 b] (b - r) ^ (K + 1)`. -/
theorem gluingKernel_isBigO_right (K : ℕ) (a b α β : ℝ) :
    (fun r ↦ gluingKernel K a b α β r) =O[𝓝 b] fun r ↦ (b - r) ^ (K + 1) := by
  have hc : Continuous fun r : ℝ ↦ (r - a) ^ (K + 1) * (α + β * r) := by fun_prop
  have hO : (fun r ↦ (b - r) ^ (K + 1) * ((r - a) ^ (K + 1) * (α + β * r))) =O[𝓝 b]
      fun r ↦ (b - r) ^ (K + 1) := by
    simpa using (Asymptotics.isBigO_refl (fun r : ℝ ↦ (b - r) ^ (K + 1)) (𝓝 b)).mul
      (hc.continuousAt.isBigO_one ℝ)
  refine hO.congr' (Eventually.of_forall fun r ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [gluingKernel_def]
  ring

private lemma iteratedDeriv_sub_const_pow_eq_zero_of_lt {n m : ℕ} (hm : m < n) (a : ℝ) :
    iteratedDeriv m (fun y : ℝ ↦ (y - a) ^ n) a = 0 := by
  induction m generalizing n with
  | zero =>
    simp [zero_pow (by omega : n ≠ 0)]
  | succ m ih =>
    rcases n with _ | n
    · omega
    · have hderiv : deriv (fun y : ℝ ↦ (y - a) ^ (n + 1)) =
          fun y : ℝ ↦ ((n + 1 : ℕ) : ℝ) * (y - a) ^ n := by
        ext y
        exact (((hasDerivAt_id y).sub_const a).pow (n + 1)).congr_deriv (by simp) |>.deriv
      rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, ih (by omega), mul_zero]

/-- Vanishing of the first `K` derivatives of `gluingKernel K a b α β` at `a`. -/
theorem iteratedDeriv_gluingKernel_left_eq_zero (K : ℕ) {j : ℕ} (hj : j ≤ K) (a b α β : ℝ) :
    iteratedDeriv j (gluingKernel K a b α β) a = 0 := by
  have hmul : gluingKernel K a b α β =
      (fun y : ℝ ↦ (y - a) ^ (K + 1)) * (fun y : ℝ ↦ (b - y) ^ (K + 1) * (α + β * y)) := by
    ext y; rw [gluingKernel_def, Pi.mul_apply, mul_assoc]
  rw [hmul, iteratedDeriv_mul (by fun_prop) (by fun_prop)]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm_range : m < j + 1 := Finset.mem_range.mp hm
  have hm_lt : m < K + 1 := lt_of_lt_of_le hm_range (Nat.succ_le_succ hj)
  rw [iteratedDeriv_sub_const_pow_eq_zero_of_lt hm_lt a, mul_zero, zero_mul]

/-- Vanishing of the first `K` derivatives of `gluingKernel K a b α β` at `b`. -/
theorem iteratedDeriv_gluingKernel_right_eq_zero (K : ℕ) {j : ℕ} (hj : j ≤ K) (a b α β : ℝ) :
    iteratedDeriv j (gluingKernel K a b α β) b = 0 := by
  have hsym : gluingKernel K a b α β = fun y ↦ gluingKernel K (-b) (-a) α (-β) (-y) := by
    ext y; simp only [gluingKernel_def]; ring
  rw [hsym, iteratedDeriv_comp_neg j (gluingKernel K (-b) (-a) α (-β)) b,
    iteratedDeriv_gluingKernel_left_eq_zero K hj (-b) (-a) α (-β), smul_zero]

private lemma integral_unit_beta_pow (m n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ n =
      ((m ! : ℝ) * (n ! : ℝ)) / (((m + n + 1)! : ℝ)) := by
  induction m generalizing n with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add]
    have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ n) 1 (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at hsub
    rw [hsub, integral_pow, Nat.factorial_succ n]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hn1]
  | succ m ih =>
    have hu : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ (m + 1)) ((m + 1 : ℝ) * t ^ m) t := fun t _ ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using (hasDerivAt_pow (m + 1) t)
    have hv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ -((1 - x) ^ (n + 1)) / (n + 1 : ℝ)) ((1 - t) ^ n) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
      have h2 := (hasDerivAt_pow (n + 1) (1 - t)).comp t h1
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      refine ((h2.neg).div_const (n + 1 : ℝ)).congr_deriv ?_
      dsimp [Function.comp_def]
      push_cast
      field_simp [hn1]
    have hint_u : IntervalIntegrable (fun t : ℝ ↦ (m + 1 : ℝ) * t ^ m) volume 0 1 :=
      (by fun_prop : Continuous (fun t : ℝ ↦ (m + 1 : ℝ) * t ^ m)).intervalIntegrable 0 1
    have hint_v : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ n) volume 0 1 :=
      (by fun_prop : Continuous (fun t : ℝ ↦ (1 - t) ^ n)).intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := 1)
      (by fun_prop : Continuous (fun x : ℝ ↦ x ^ (m + 1))).continuousOn
      (by fun_prop : Continuous (fun x : ℝ ↦ -((1 - x) ^ (n + 1)) / (n + 1 : ℝ))).continuousOn
      (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hu)
      (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hv)
      hint_u hint_v
    have hibp' : ∫ t in (0 : ℝ)..1, t ^ (m + 1) * (1 - t) ^ n =
        ((m + 1 : ℝ) / (n + 1 : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (n + 1) := by
      rw [hibp]
      simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero n), neg_zero, zero_div, mul_zero,
        zero_pow (Nat.succ_ne_zero m), sub_zero, zero_sub]
      have hrewrite :
          (fun t : ℝ ↦ ((m + 1 : ℝ) * t ^ m) * (-((1 - t) ^ (n + 1)) / (n + 1 : ℝ))) =
          fun t : ℝ ↦ -(((m + 1 : ℝ) / (n + 1 : ℝ)) * (t ^ m * (1 - t) ^ (n + 1))) := by
        ext t; ring
      rw [hrewrite, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
      ring
    rw [hibp', ih (n + 1), Nat.factorial_succ m, Nat.factorial_succ n,
      show m + (n + 1) + 1 = m + 1 + n + 1 by omega]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hn1]

private lemma integral_sub_pow_mul_sub_pow {a b : ℝ} (hab : a < b) (p q : ℕ) :
    ∫ y in a..b, (y - a) ^ p * (b - y) ^ q =
      (b - a) ^ (p + q + 1) * (((p ! : ℝ) * (q ! : ℝ)) / (((p + q + 1)! : ℝ))) := by
  set Δ : ℝ := b - a
  have hΔ_eq : Δ = b - a := rfl
  have hΔ : 0 < Δ := sub_pos.mpr hab
  have hcomp := intervalIntegral.integral_comp_mul_add
    (fun y : ℝ ↦ (y - a) ^ p * (b - y) ^ q) hΔ.ne' a (a := 0) (b := 1)
  simp only [mul_zero, zero_add, mul_one, show Δ + a = b by rw [hΔ_eq]; ring, smul_eq_mul] at hcomp
  have hint_eq : ∫ t in (0 : ℝ)..1, (Δ * t + a - a) ^ p * (b - (Δ * t + a)) ^ q =
      Δ ^ (p + q) * ∫ t in (0 : ℝ)..1, t ^ p * (1 - t) ^ q := by
    have hpt : ∀ t : ℝ, (Δ * t + a - a) ^ p * (b - (Δ * t + a)) ^ q =
        Δ ^ (p + q) * (t ^ p * (1 - t) ^ q) := fun t ↦ by
      have h1 : Δ * t + a - a = Δ * t := by ring
      have h2 : b - (Δ * t + a) = Δ * (1 - t) := by rw [hΔ_eq]; ring
      rw [h1, h2, mul_pow, mul_pow, pow_add]
      ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]
  rw [hint_eq, integral_unit_beta_pow p q] at hcomp
  have hmul : Δ * (Δ ^ (p + q) * (((p ! : ℝ) * (q ! : ℝ)) / (((p + q + 1)! : ℝ)))) =
      ∫ y in a..b, (y - a) ^ p * (b - y) ^ q := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hΔ.ne', one_mul]
  rw [← hmul, pow_succ']
  ring

private lemma integral_sub_pow_mul_gluingKernel (K m : ℕ) {a b : ℝ} (hab : a < b) (α β : ℝ) :
    ∫ y in a..b, (y - a) ^ m * gluingKernel K a b α β y =
      (α + β * a) * ((b - a) ^ (2 * K + m + 3) *
        ((((K + 1 + m)! : ℝ) * ((K + 1)! : ℝ)) / (((2 * K + m + 3)! : ℝ)))) +
      β * ((b - a) ^ (2 * K + m + 4) *
        ((((K + 2 + m)! : ℝ) * ((K + 1)! : ℝ)) / (((2 * K + m + 4)! : ℝ)))) := by
  have hdecomp : ∀ y : ℝ, (y - a) ^ m * gluingKernel K a b α β y =
      (α + β * a) * ((y - a) ^ (K + 1 + m) * (b - y) ^ (K + 1)) +
        β * ((y - a) ^ (K + 2 + m) * (b - y) ^ (K + 1)) := fun y ↦ by
    rw [gluingKernel_def]
    have h1 : (y - a) ^ (K + 1 + m) = (y - a) ^ m * (y - a) ^ (K + 1) := by
      rw [← pow_add]; congr 1; omega
    have h2 : (y - a) ^ (K + 2 + m) = (y - a) ^ m * (y - a) ^ (K + 1) * (y - a) := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [h1, h2]
    ring
  have hint1 : IntervalIntegrable
      (fun y : ℝ ↦ (α + β * a) * ((y - a) ^ (K + 1 + m) * (b - y) ^ (K + 1))) volume a b :=
    (by fun_prop : Continuous
      (fun y : ℝ ↦ (α + β * a) * ((y - a) ^ (K + 1 + m) * (b - y) ^ (K + 1)))).intervalIntegrable
      a b
  have hint2 : IntervalIntegrable
      (fun y : ℝ ↦ β * ((y - a) ^ (K + 2 + m) * (b - y) ^ (K + 1))) volume a b :=
    (by fun_prop : Continuous
      (fun y : ℝ ↦ β * ((y - a) ^ (K + 2 + m) * (b - y) ^ (K + 1)))).intervalIntegrable a b
  simp_rw [hdecomp]
  rw [intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sub_pow_mul_sub_pow hab (K + 1 + m) (K + 1),
    integral_sub_pow_mul_sub_pow hab (K + 2 + m) (K + 1),
    show (K + 1 + m) + (K + 1) + 1 = 2 * K + m + 3 by omega,
    show (K + 2 + m) + (K + 1) + 1 = 2 * K + m + 4 by omega]

private lemma leftGluingSpline_at_left (K : ℕ) {a b : ℝ} (hab : a < b) (α β : ℝ) :
    leftGluingSpline K a b α β a =
      (((K + 1)! : ℝ) ^ 2 / ((2 * K + 3)! : ℝ)) * (b - a) ^ (2 * K + 4) *
        ((1 / 2 : ℝ) * (α + β * a) +
          (((K : ℝ) + 3) / (2 * (2 * (K : ℝ) + 5))) * (b - a) * β) := by
  rw [leftGluingSpline_def, rightDoubleIntegral_def]
  let g : ℝ → ℝ := gluingKernel K a b α β
  have hg : Continuous g := continuous_gluingKernel K a b α β
  let G : ℝ → ℝ := fun x ↦ ∫ y in x..b, g y
  have hG : ∀ x : ℝ, HasDerivAt G (-g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable x b)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun x ↦ (hG x).continuousAt
  have hu : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt (fun t : ℝ ↦ t - a) 1 x := fun x _ ↦
    (hasDerivAt_id x).sub_const a
  have hv : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt G (-g x) x := fun x _ ↦ hG x
  have h1_int : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume a b := intervalIntegrable_const
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := a) (b := b)
    (by fun_prop : Continuous (fun t : ℝ ↦ t - a)).continuousOn hG_cont.continuousOn
    hu hv h1_int (hg.neg.intervalIntegrable a b)
  have hstep1 : ∫ x in a..b, G x = ∫ x in a..b, (x - a) ^ 1 * g x := by
    have h1 : ∫ x in a..b, (x - a) * (-g x) = -∫ x in a..b, (x - a) * g x := by
      simp_rw [mul_neg, intervalIntegral.integral_neg]
    have hGb : G b = 0 := intervalIntegral.integral_same
    rw [hGb, sub_self, mul_zero, zero_sub, h1] at hibp
    simp only [one_mul, pow_one] at hibp ⊢
    linarith
  change ∫ x in a..b, G x = _
  rw [hstep1, integral_sub_pow_mul_gluingKernel K 1 hab α β]
  have h2K5 : (2 * (K : ℝ) + 5) ≠ 0 := by positivity
  rw [show K + 1 + 1 = K + 2 by omega, show K + 2 + 1 = K + 3 by omega,
    show 2 * K + 1 + 3 = 2 * K + 4 by omega, show 2 * K + 1 + 4 = 2 * K + 5 by omega,
    show 2 * K + 5 = (2 * K + 4) + 1 by omega,
    Nat.factorial_succ (K + 2), Nat.factorial_succ (K + 1),
    Nat.factorial_succ (2 * K + 4), Nat.factorial_succ (2 * K + 3)]
  push_cast
  field_simp [h2K5]
  ring

private lemma deriv_leftGluingSpline_at_left (K : ℕ) {a b : ℝ} (hab : a < b) (α β : ℝ) :
    deriv (leftGluingSpline K a b α β) a =
      -(((K + 1)! : ℝ) ^ 2 / ((2 * K + 3)! : ℝ)) * (b - a) ^ (2 * K + 3) *
        ((α + β * a) + (1 / 2 : ℝ) * (b - a) * β) := by
  rw [deriv_leftGluingSpline]
  have hint := integral_sub_pow_mul_gluingKernel K 0 hab α β
  simp only [pow_zero, one_mul, add_zero] at hint
  rw [hint, Nat.factorial_succ (K + 1), Nat.factorial_succ (2 * K + 3)]
  push_cast
  have h2K4 : (2 * (K : ℝ) + 4) ≠ 0 := by positivity
  field_simp [h2K4]
  ring

/-- Explicit `(α, β)` parameter pair for `leftGluingSpline K a b` matching value `y₀` and
derivative `y₁` at `a`. -/
@[expose]
noncomputable def leftGluingParams (K : ℕ) (a b y₀ y₁ : ℝ) : ℝ × ℝ :=
  let Δ := b - a
  let invB₀ := ((2 * K + 3)! : ℝ) / (((K + 1)! : ℝ) ^ 2)
  let c₁ := 2 * (2 * K + 5) * invB₀ * (2 * y₀ + Δ * y₁) / Δ ^ (2 * K + 5)
  let c₀ := -(2 * (2 * K + 5) * y₀ + (2 * K + 6) * Δ * y₁) * invB₀ / Δ ^ (2 * K + 4)
  (c₀ - c₁ * a, c₁)

/-- Explicit `(α, β)` parameter pair for `rightGluingSpline K a b` matching value `y₀` and
derivative `y₁` at `b`. -/
@[expose]
noncomputable def rightGluingParams (K : ℕ) (a b y₀ y₁ : ℝ) : ℝ × ℝ :=
  let p := leftGluingParams K (-b) (-a) y₀ (-y₁)
  (p.1, -p.2)

/-- Definition unfolding lemma for `leftGluingParams`. -/
theorem leftGluingParams_def (K : ℕ) (a b y₀ y₁ : ℝ) :
    leftGluingParams K a b y₀ y₁ =
      let Δ := b - a
      let invB₀ := ((2 * K + 3)! : ℝ) / (((K + 1)! : ℝ) ^ 2)
      let c₁ := 2 * (2 * K + 5) * invB₀ * (2 * y₀ + Δ * y₁) / Δ ^ (2 * K + 5)
      let c₀ := -(2 * (2 * K + 5) * y₀ + (2 * K + 6) * Δ * y₁) * invB₀ / Δ ^ (2 * K + 4)
      (c₀ - c₁ * a, c₁) := rfl

/-- Definition unfolding lemma for `rightGluingParams`. -/
theorem rightGluingParams_def (K : ℕ) (a b y₀ y₁ : ℝ) :
    rightGluingParams K a b y₀ y₁ =
      let p := leftGluingParams K (-b) (-a) y₀ (-y₁)
      (p.1, -p.2) := rfl

/-- Left endpoint value evaluation for `leftGluingSpline` at `leftGluingParams`. -/
@[simp]
theorem leftGluingSpline_leftGluingParams (K : ℕ) {a b : ℝ} (hab : a < b) (y₀ y₁ : ℝ) :
    leftGluingSpline K a b (leftGluingParams K a b y₀ y₁).1
      (leftGluingParams K a b y₀ y₁).2 a = y₀ := by
  rw [leftGluingSpline_at_left K hab, leftGluingParams_def]
  dsimp only
  set Δ : ℝ := b - a
  have hΔ : Δ ≠ 0 := (sub_pos.mpr hab).ne'
  have hfact : ((K + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2K5 : (2 * (K : ℝ) + 5) ≠ 0 := by positivity
  have hpow : Δ ^ (2 * K + 5) = Δ ^ (2 * K + 4) * Δ := by rw [pow_succ]
  set invB₀ : ℝ := ((2 * K + 3)! : ℝ) / (((K + 1)! : ℝ) ^ 2)
  have hB : (((K + 1)! : ℝ) ^ 2 / ((2 * K + 3)! : ℝ)) * invB₀ = 1 := by
    dsimp [invB₀]; field_simp [hfact]
  calc
    (((K + 1)! : ℝ) ^ 2 / ((2 * K + 3)! : ℝ)) * Δ ^ (2 * K + 4) *
        ((1 / 2 : ℝ) *
            (-(2 * (2 * K + 5) * y₀ + (2 * K + 6) * Δ * y₁) * invB₀ / Δ ^ (2 * K + 4) -
              2 * (2 * K + 5) * invB₀ * (2 * y₀ + Δ * y₁) / Δ ^ (2 * K + 5) * a +
              2 * (2 * K + 5) * invB₀ * (2 * y₀ + Δ * y₁) / Δ ^ (2 * K + 5) * a) +
          (((K : ℝ) + 3) / (2 * (2 * (K : ℝ) + 5))) * Δ *
            (2 * (2 * K + 5) * invB₀ * (2 * y₀ + Δ * y₁) / Δ ^ (2 * K + 5)))
      = ((((K + 1)! : ℝ) ^ 2 / ((2 * K + 3)! : ℝ)) * invB₀) * y₀ := by
        rw [hpow]
        field_simp [hΔ, h2K5]
        ring
    _ = y₀ := by rw [hB, one_mul]

/-- Left endpoint derivative evaluation for `leftGluingSpline` at `leftGluingParams`. -/
@[simp]
theorem deriv_leftGluingSpline_leftGluingParams (K : ℕ) {a b : ℝ} (hab : a < b) (y₀ y₁ : ℝ) :
    deriv (leftGluingSpline K a b (leftGluingParams K a b y₀ y₁).1
      (leftGluingParams K a b y₀ y₁).2) a = y₁ := by
  rw [deriv_leftGluingSpline_at_left K hab, leftGluingParams_def]
  dsimp only
  set Δ : ℝ := b - a
  have hΔ : Δ ≠ 0 := (sub_pos.mpr hab).ne'
  have hfact : ((K + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow1 : Δ ^ (2 * K + 4) = Δ ^ (2 * K + 3) * Δ := by rw [pow_succ]
  have hpow2 : Δ ^ (2 * K + 5) = Δ ^ (2 * K + 3) * Δ ^ 2 := by
    rw [show 2 * K + 5 = (2 * K + 3) + 2 by omega, pow_add]
  set invB₀ : ℝ := ((2 * K + 3)! : ℝ) / (((K + 1)! : ℝ) ^ 2)
  have hB : (((K + 1)! : ℝ) ^ 2 / ((2 * K + 3)! : ℝ)) * invB₀ = 1 := by
    dsimp [invB₀]; field_simp [hfact]
  calc
    -(((K + 1)! : ℝ) ^ 2 / ((2 * K + 3)! : ℝ)) * Δ ^ (2 * K + 3) *
        ((-(2 * (2 * K + 5) * y₀ + (2 * K + 6) * Δ * y₁) * invB₀ / Δ ^ (2 * K + 4) -
            2 * (2 * K + 5) * invB₀ * (2 * y₀ + Δ * y₁) / Δ ^ (2 * K + 5) * a +
          2 * (2 * K + 5) * invB₀ * (2 * y₀ + Δ * y₁) / Δ ^ (2 * K + 5) * a) +
          (1 / 2 : ℝ) * Δ * (2 * (2 * K + 5) * invB₀ * (2 * y₀ + Δ * y₁) / Δ ^ (2 * K + 5)))
      = ((((K + 1)! : ℝ) ^ 2 / ((2 * K + 3)! : ℝ)) * invB₀) * y₁ := by
        rw [hpow1, hpow2]
        field_simp [hΔ]
        ring
    _ = y₁ := by rw [hB, one_mul]

private lemma solve_gluing_linear_system {K : ℕ} {Δ B₀ α β a y₀ y₁ : ℝ}
    (hΔ : 0 < Δ) (hB₀ : 0 < B₀)
    (h0 : B₀ * Δ ^ (2 * K + 4) *
      ((1 / 2 : ℝ) * (α + β * a) +
        (((K : ℝ) + 3) / (2 * (2 * (K : ℝ) + 5))) * Δ * β) = y₀)
    (h1 : -B₀ * Δ ^ (2 * K + 3) * ((α + β * a) + (1 / 2 : ℝ) * Δ * β) = y₁) :
    β = 2 * (2 * K + 5) * B₀⁻¹ * (2 * y₀ + Δ * y₁) / Δ ^ (2 * K + 5) ∧
      α + β * a = -(2 * (2 * K + 5) * y₀ + (2 * K + 6) * Δ * y₁) * B₀⁻¹ / Δ ^ (2 * K + 4) := by
  have h2K5 : (0 : ℝ) < 2 * (K : ℝ) + 5 := by positivity
  have hpow1 : Δ ^ (2 * K + 4) = Δ ^ (2 * K + 3) * Δ := by rw [pow_succ]
  have hpow2 : Δ ^ (2 * K + 5) = Δ ^ (2 * K + 4) * Δ := by rw [pow_succ]
  have hβ_num : B₀ * Δ ^ (2 * K + 5) * β = 2 * (2 * (K : ℝ) + 5) * (2 * y₀ + Δ * y₁) := by
    have h1' : B₀ * Δ ^ (2 * K + 3) * (α + β * a) +
        (1 / 2 : ℝ) * B₀ * Δ ^ (2 * K + 4) * β = -y₁ := by
      rw [hpow1]
      linear_combination -h1
    have h2' : (1 / 2 : ℝ) * B₀ * Δ ^ (2 * K + 4) * (α + β * a) +
        (((K : ℝ) + 3) / (2 * (2 * (K : ℝ) + 5))) * B₀ * Δ ^ (2 * K + 5) * β = y₀ := by
      rw [hpow2]
      linear_combination h0
    have hcomb : B₀ * Δ ^ (2 * K + 5) * β =
        2 * (2 * (K : ℝ) + 5) * (2 * ((1 / 2 : ℝ) * B₀ * Δ ^ (2 * K + 4) * (α + β * a) +
          (((K : ℝ) + 3) / (2 * (2 * (K : ℝ) + 5))) * B₀ * Δ ^ (2 * K + 5) * β) -
          Δ * (B₀ * Δ ^ (2 * K + 3) * (α + β * a) +
            (1 / 2 : ℝ) * B₀ * Δ ^ (2 * K + 4) * β)) := by
      rw [hpow2]
      field_simp [h2K5.ne']
      ring
    rw [hcomb, h2', h1']
    ring
  have hβ : β = 2 * (2 * K + 5) * B₀⁻¹ * (2 * y₀ + Δ * y₁) / Δ ^ (2 * K + 5) := by
    have hBΔ : B₀ * Δ ^ (2 * K + 5) ≠ 0 := by positivity
    apply mul_left_cancel₀ hBΔ
    rw [hβ_num]
    field_simp [hB₀.ne', hΔ.ne']
  refine ⟨hβ, ?_⟩
  have hBΔ : B₀ * Δ ^ (2 * K + 3) ≠ 0 := by positivity
  apply mul_left_cancel₀ hBΔ
  have h1' : B₀ * Δ ^ (2 * K + 3) * (α + β * a) =
      -y₁ - (1 / 2 : ℝ) * B₀ * Δ ^ (2 * K + 4) * β := by
    rw [hpow1]
    linear_combination -h1
  rw [h1', hβ, hpow2]
  field_simp [hB₀.ne', hΔ.ne']
  ring

/-- Uniqueness characterization of `leftGluingParams`. -/
theorem leftGluingParams_eq_of_eq (K : ℕ) {a b : ℝ} (hab : a < b) {α β y₀ y₁ : ℝ}
    (h0 : leftGluingSpline K a b α β a = y₀)
    (h1 : deriv (leftGluingSpline K a b α β) a = y₁) :
    (α, β) = leftGluingParams K a b y₀ y₁ := by
  rw [leftGluingSpline_at_left K hab] at h0
  rw [deriv_leftGluingSpline_at_left K hab] at h1
  set Δ : ℝ := b - a
  have hΔ : 0 < Δ := sub_pos.mpr hab
  set B₀ : ℝ := ((K + 1)! : ℝ) ^ 2 / ((2 * K + 3)! : ℝ)
  have hB₀ : 0 < B₀ := by positivity
  obtain ⟨hβ_eq, hα_eq⟩ := solve_gluing_linear_system hΔ hB₀ h0 h1
  rw [leftGluingParams_def]
  have hinv : B₀⁻¹ = ((2 * K + 3)! : ℝ) / (((K + 1)! : ℝ) ^ 2) := by
    dsimp [B₀]; rw [inv_div]
  ext
  · dsimp only
    rw [← hinv, ← hβ_eq, ← hα_eq]
    ring
  · dsimp only
    rw [← hinv, ← hβ_eq]

/-- Unconditional existence and uniqueness of `(α, β) ∈ ℝ × ℝ` matching `(y₀, y₁)` at `a` for
`leftGluingSpline K a b` when `a < b`. -/
theorem existsUnique_leftGluingParams (K : ℕ) {a b : ℝ} (hab : a < b) (y₀ y₁ : ℝ) :
    ∃! p : ℝ × ℝ, leftGluingSpline K a b p.1 p.2 a = y₀ ∧
      deriv (leftGluingSpline K a b p.1 p.2) a = y₁ :=
  ⟨leftGluingParams K a b y₀ y₁,
    ⟨leftGluingSpline_leftGluingParams K hab y₀ y₁,
      deriv_leftGluingSpline_leftGluingParams K hab y₀ y₁⟩,
    fun _ ⟨h0, h1⟩ ↦ leftGluingParams_eq_of_eq K hab h0 h1⟩

private lemma rightGluingSpline_eq_and_deriv_eq (K : ℕ) (a b α β : ℝ) :
    rightGluingSpline K a b α β b = leftGluingSpline K (-b) (-a) α (-β) (-b) ∧
      deriv (rightGluingSpline K a b α β) b =
        -deriv (leftGluingSpline K (-b) (-a) α (-β)) (-b) := by
  refine ⟨rightGluingSpline_eq_leftGluingSpline_neg K a b α β b, ?_⟩
  have hfun : rightGluingSpline K a b α β =
      fun r ↦ leftGluingSpline K (-b) (-a) α (-β) (-r) :=
    funext (rightGluingSpline_eq_leftGluingSpline_neg K a b α β)
  rw [hfun]
  have hd : HasDerivAt (leftGluingSpline K (-b) (-a) α (-β))
      (deriv (leftGluingSpline K (-b) (-a) α (-β)) (-b)) (-b) :=
    ((contDiff_two_leftGluingSpline K (-b) (-a) α (-β)).differentiable (by decide) (-b)).hasDerivAt
  have hcomp : HasDerivAt (fun r ↦ leftGluingSpline K (-b) (-a) α (-β) (-r))
      (-deriv (leftGluingSpline K (-b) (-a) α (-β)) (-b)) b := by
    have h := hd.comp b (hasDerivAt_id b).neg
    simpa [Function.comp_def, mul_neg_one] using h
  exact hcomp.deriv

/-- Right endpoint value evaluation for `rightGluingSpline` at `rightGluingParams`. -/
@[simp]
theorem rightGluingSpline_rightGluingParams (K : ℕ) {a b : ℝ} (hab : a < b) (y₀ y₁ : ℝ) :
    rightGluingSpline K a b (rightGluingParams K a b y₀ y₁).1
      (rightGluingParams K a b y₀ y₁).2 b = y₀ := by
  rw [rightGluingParams_def]
  dsimp only
  rw [(rightGluingSpline_eq_and_deriv_eq K a b _ _).1, neg_neg]
  exact leftGluingSpline_leftGluingParams K (neg_lt_neg hab) y₀ (-y₁)

/-- Right endpoint derivative evaluation for `rightGluingSpline` at `rightGluingParams`. -/
@[simp]
theorem deriv_rightGluingSpline_rightGluingParams (K : ℕ) {a b : ℝ} (hab : a < b) (y₀ y₁ : ℝ) :
    deriv (rightGluingSpline K a b (rightGluingParams K a b y₀ y₁).1
      (rightGluingParams K a b y₀ y₁).2) b = y₁ := by
  rw [rightGluingParams_def]
  dsimp only
  rw [(rightGluingSpline_eq_and_deriv_eq K a b _ _).2, neg_neg,
    deriv_leftGluingSpline_leftGluingParams K (neg_lt_neg hab) y₀ (-y₁), neg_neg]

/-- Unconditional existence and uniqueness of `(α, β) ∈ ℝ × ℝ` matching `(y₀, y₁)` at `b` for
`rightGluingSpline K a b` when `a < b`. -/
theorem existsUnique_rightGluingParams (K : ℕ) {a b : ℝ} (hab : a < b) (y₀ y₁ : ℝ) :
    ∃! p : ℝ × ℝ, rightGluingSpline K a b p.1 p.2 b = y₀ ∧
      deriv (rightGluingSpline K a b p.1 p.2) b = y₁ := by
  refine ⟨rightGluingParams K a b y₀ y₁,
    ⟨rightGluingSpline_rightGluingParams K hab y₀ y₁,
      deriv_rightGluingSpline_rightGluingParams K hab y₀ y₁⟩,
    fun p ⟨h0, h1⟩ ↦ ?_⟩
  rcases p with ⟨α, β⟩
  have hrel := rightGluingSpline_eq_and_deriv_eq K a b α β
  have h0' : leftGluingSpline K (-b) (-a) α (-β) (-b) = y₀ := hrel.1 ▸ h0
  have h1' : deriv (leftGluingSpline K (-b) (-a) α (-β)) (-b) = -y₁ := by
    linarith [hrel.2, h1]
  have hp := leftGluingParams_eq_of_eq K (neg_lt_neg hab) h0' h1'
  rw [rightGluingParams_def]
  dsimp only
  rw [Prod.ext_iff] at hp ⊢
  exact ⟨hp.1, by linarith [hp.2]⟩

end GluingSplines

/-! ### 3. Global Piecewise $C^1$ Panel Assembly -/

section GlobalSpline

/-- Active subinterval index in `Fin M` for evaluating a piecewise spline at `r : ℝ`
relative to `D : Fin (M + 1) → ℝ` (`1 ≤ M`). -/
@[expose]
noncomputable def activePanel {M : ℕ} (hM : 1 ≤ M) (D : Fin (M + 1) → ℝ) (r : ℝ) : Fin M :=
  let S := Finset.univ.filter fun i : Fin M ↦ r < D i.succ
  if hS : S.Nonempty then S.min' hS else ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩

/-- Definition unfolding lemma for `activePanel`. -/
theorem activePanel_def {M : ℕ} (hM : 1 ≤ M) (D : Fin (M + 1) → ℝ) (r : ℝ) :
    activePanel hM D r =
      let S := Finset.univ.filter fun i : Fin M ↦ r < D i.succ
      if hS : S.Nonempty then S.min' hS else ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ := rfl

private lemma activePanel_eq_of_Ico {M : ℕ} (hM : 1 ≤ M) {D : Fin (M + 1) → ℝ}
    (hD : StrictMono D) {i : Fin M} {r : ℝ} (hr_lt : r < D i.succ)
    (hr_ge : i.1 = 0 ∨ D i.castSucc ≤ r) :
    activePanel hM D r = i := by
  classical
  let S := Finset.univ.filter fun j : Fin M ↦ r < D j.succ
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hr_lt⟩
  have hS : S.Nonempty := ⟨i, hiS⟩
  rw [activePanel_def]
  change (if hS' : S.Nonempty then S.min' hS' else _) = i
  rw [dite_eq_left_of_eq_true (eq_true hS)]
  apply le_antisymm (Finset.min'_le S i hiS)
  by_contra hlt
  push Not at hlt
  have hmin_lt : r < D (S.min' hS).succ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  rcases hr_ge with hi0 | _
  · exact absurd (Fin.lt_def.mp hlt) (by omega)
  · have hsucc_le : (S.min' hS).succ ≤ i.castSucc :=
      Fin.le_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; exact Fin.lt_def.mp hlt)
    linarith [hD.monotone hsucc_le]

private lemma activePanel_eq_last_of_ge {M : ℕ} (hM : 1 ≤ M) {D : Fin (M + 1) → ℝ}
    (hD : StrictMono D) {r : ℝ} (hr : D ⟨M - 1, by omega⟩ ≤ r) :
    activePanel hM D r = ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ := by
  classical
  let S := Finset.univ.filter fun j : Fin M ↦ r < D j.succ
  rw [activePanel_def]
  change (if hS' : S.Nonempty then S.min' hS' else _) = ⟨M - 1, _⟩
  split_ifs with hS
  · have hmin_lt_M : (S.min' hS).1 < M := (S.min' hS).isLt
    apply le_antisymm (Fin.le_def.mpr (by dsimp; omega))
    by_contra hlt
    push Not at hlt
    have hmin_lt : r < D (S.min' hS).succ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hlt_val : (S.min' hS).1 < M - 1 := Fin.lt_def.mp hlt
    have hsucc_le : (S.min' hS).succ ≤ ⟨M - 1, by omega⟩ :=
      Fin.le_def.mpr (by simp only [Fin.val_succ]; omega)
    linarith [hD.monotone hsucc_le]
  · rfl

private noncomputable def glueFnPanels {M : ℕ} (hM : 1 ≤ M) (D : Fin (M + 1) → ℝ)
    (f : Fin M → ℝ → ℝ) : (k : ℕ) → k < M → ℝ → ℝ
  | 0, hk => f ⟨0, hk⟩
  | k + 1, hk => fun r ↦
      if r ≤ D ⟨k + 1, by omega⟩ then glueFnPanels hM D f k (by omega) r
      else f ⟨k + 1, hk⟩ r

/-- Generic piecewise panel evaluation over `D : Fin (M + 1) → ℝ` (`1 ≤ M`). -/
@[expose]
noncomputable def piecewisePanel {M : ℕ} (hM : 1 ≤ M) (D : Fin (M + 1) → ℝ)
    (f : Fin M → ℝ → ℝ) (r : ℝ) : ℝ :=
  f (activePanel hM D r) r

/-- Definition unfolding lemma for `piecewisePanel`. -/
theorem piecewisePanel_def {M : ℕ} (hM : 1 ≤ M) (D : Fin (M + 1) → ℝ)
    (f : Fin M → ℝ → ℝ) (r : ℝ) :
    piecewisePanel hM D f r = f (activePanel hM D r) r := rfl

/-- On subinterval `[D i.castSucc, D i.succ]`, `piecewisePanel` agrees with `f i` whenever
adjacent panels agree at interior nodes. -/
theorem piecewisePanel_eq_of_Icc {M : ℕ} (hM : 1 ≤ M) {D : Fin (M + 1) → ℝ} (hD : StrictMono D)
    (f : Fin M → ℝ → ℝ)
    (hmatch : ∀ (j : ℕ) (hj : j + 1 < M),
      f ⟨j, by omega⟩ (D ⟨j + 1, by omega⟩) = f ⟨j + 1, by omega⟩ (D ⟨j + 1, by omega⟩))
    (i : Fin M) {r : ℝ} (hr : r ∈ Icc (D i.castSucc) (D i.succ)) :
    piecewisePanel hM D f r = f i r := by
  rw [piecewisePanel_def]
  rcases lt_or_eq_of_le hr.2 with hr_lt | rfl
  · rw [activePanel_eq_of_Ico hM hD hr_lt (Or.inr hr.1)]
  · by_cases hi : i.1 + 1 = M
    · have hi_eq : i = ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
      have hge : D ⟨M - 1, by omega⟩ ≤ D i.succ :=
        hD.monotone (Fin.le_def.mpr (by simp [Fin.val_succ]; omega))
      rw [activePanel_eq_last_of_ge hM hD hge, ← hi_eq]
    · let i' : Fin M := ⟨i.1 + 1, by omega⟩
      have hcast : i'.castSucc = i.succ := Fin.ext rfl
      have hr_lt : D i.succ < D i'.succ := hD (Fin.lt_def.mpr (by simp [i']))
      rw [activePanel_eq_of_Ico hM hD hr_lt (Or.inr (le_of_eq (congrArg D hcast).symm))]
      have hi_eq : (⟨i.1, i.isLt⟩ : Fin M) = i := Fin.ext rfl
      have hsucc_eq : i.succ = ⟨i.1 + 1, by omega⟩ := Fin.ext rfl
      have hi'_eq : (⟨i.1 + 1, by omega⟩ : Fin M) = i' := Fin.ext rfl
      rw [← hi_eq, hsucc_eq, ← hi'_eq]
      exact (hmatch i.1 (by omega)).symm

/-- On `(-∞, D 1]`, `piecewisePanel` agrees with panel `0` whenever panel `0` and panel `1`
agree at `D 1`. -/
theorem piecewisePanel_eq_zero_of_le {M : ℕ} (hM : 1 ≤ M) {D : Fin (M + 1) → ℝ} (hD : StrictMono D)
    (f : Fin M → ℝ → ℝ)
    (hmatch : ∀ (j : ℕ) (hj : j + 1 < M),
      f ⟨j, by omega⟩ (D ⟨j + 1, by omega⟩) = f ⟨j + 1, by omega⟩ (D ⟨j + 1, by omega⟩))
    {r : ℝ} (hr : r ≤ D ⟨1, by omega⟩) :
    piecewisePanel hM D f r = f ⟨0, hM⟩ r := by
  rw [piecewisePanel_def]
  let i0 : Fin M := ⟨0, hM⟩
  have h0_succ : i0.succ = ⟨1, by omega⟩ := Fin.ext rfl
  rcases lt_or_eq_of_le hr with hr_lt | rfl
  · rw [activePanel_eq_of_Ico hM hD (i := i0) (h0_succ ▸ hr_lt) (Or.inl rfl)]
  · by_cases hM1 : M = 1
    · subst hM1
      rw [activePanel_eq_last_of_ge (le_refl 1) hD (hD.monotone (by simp))]
    · let i1 : Fin M := ⟨1, by omega⟩
      have hi1_cast : i1.castSucc = ⟨1, by omega⟩ := Fin.ext rfl
      have hr_lt : D ⟨1, by omega⟩ < D i1.succ := hD (Fin.lt_def.mpr (by simp [i1]))
      rw [activePanel_eq_of_Ico hM hD hr_lt (Or.inr (le_of_eq (congrArg D hi1_cast).symm))]
      exact (hmatch 0 (by omega)).symm

/-- On `[D (M - 1), ∞)`, `piecewisePanel` agrees with the final panel `M - 1`. -/
theorem piecewisePanel_eq_last_of_ge {M : ℕ} (hM : 1 ≤ M) {D : Fin (M + 1) → ℝ} (hD : StrictMono D)
    (f : Fin M → ℝ → ℝ) {r : ℝ} (hr : D ⟨M - 1, by omega⟩ ≤ r) :
    piecewisePanel hM D f r = f ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ r := by
  rw [piecewisePanel_def, activePanel_eq_last_of_ge hM hD hr]

private lemma glueFnPanels_eq_right {M : ℕ} (hM : 1 ≤ M) {D : Fin (M + 1) → ℝ}
    (hD : StrictMono D) (f : Fin M → ℝ → ℝ)
    (hmatch : ∀ (j : ℕ) (hj : j + 1 < M),
      f ⟨j, by omega⟩ (D ⟨j + 1, by omega⟩) = f ⟨j + 1, by omega⟩ (D ⟨j + 1, by omega⟩)) :
    ∀ (k : ℕ) (hk : k < M) {r : ℝ}, D ⟨k, by omega⟩ ≤ r →
      glueFnPanels hM D f k hk r = f ⟨k, hk⟩ r
  | 0, _, _, _ => rfl
  | k + 1, _, r, hr => by
    dsimp [glueFnPanels]
    split_ifs with hle
    · obtain rfl : r = D ⟨k + 1, by omega⟩ := le_antisymm hle hr
      rw [glueFnPanels_eq_right hM hD f hmatch k (by omega)
        (hD.monotone (Fin.le_def.mpr (by simp)))]
      exact hmatch k (by omega)
    · rfl

private lemma glueFnPanels_eq_panel {M : ℕ} (hM : 1 ≤ M) {D : Fin (M + 1) → ℝ}
    (hD : StrictMono D) (f : Fin M → ℝ → ℝ)
    (hmatch : ∀ (j : ℕ) (hj : j + 1 < M),
      f ⟨j, by omega⟩ (D ⟨j + 1, by omega⟩) = f ⟨j + 1, by omega⟩ (D ⟨j + 1, by omega⟩)) :
    ∀ (k : ℕ) (hk : k < M) (i : ℕ) (hi : i ≤ k) {r : ℝ},
      (r ∈ Icc (D ⟨i, by omega⟩) (D ⟨i + 1, by omega⟩) ∨
        (i = 0 ∧ r ≤ D ⟨1, by omega⟩)) →
      glueFnPanels hM D f k hk r = f ⟨i, by omega⟩ r
  | 0, _, 0, _, _, _ => rfl
  | k + 1, hk, i, hi, r, hr => by
    rcases eq_or_lt_of_le hi with rfl | hik
    · rcases hr with hr | ⟨h0, _⟩
      · exact glueFnPanels_eq_right hM hD f hmatch (k + 1) hk hr.1
      · omega
    · dsimp [glueFnPanels]
      have hle : r ≤ D ⟨k + 1, by omega⟩ := by
        rcases hr with hr | ⟨rfl, hr⟩
        · exact hr.2.trans (hD.monotone (Fin.le_def.mpr (by dsimp; omega)))
        · exact hr.trans (hD.monotone (Fin.le_def.mpr (by dsimp; omega)))
      split_ifs with h
      · exact glueFnPanels_eq_panel hM hD f hmatch k (by omega) i (by omega) hr
      · exact absurd hle h

private lemma piecewisePanel_eq_glueFnPanels {M : ℕ} (hM : 1 ≤ M) {D : Fin (M + 1) → ℝ}
    (hD : StrictMono D) (f : Fin M → ℝ → ℝ)
    (hmatch : ∀ (j : ℕ) (hj : j + 1 < M),
      f ⟨j, by omega⟩ (D ⟨j + 1, by omega⟩) = f ⟨j + 1, by omega⟩ (D ⟨j + 1, by omega⟩))
    (r : ℝ) :
    piecewisePanel hM D f r = glueFnPanels hM D f (M - 1) (by omega) r := by
  by_cases hr0 : r ≤ D ⟨1, by omega⟩
  · rw [piecewisePanel_eq_zero_of_le hM hD f hmatch hr0,
      glueFnPanels_eq_panel hM hD f hmatch (M - 1) (by omega) 0 (Nat.zero_le _) (Or.inr ⟨rfl, hr0⟩)]
  · by_cases hrM : D ⟨M - 1, by omega⟩ ≤ r
    · rw [piecewisePanel_eq_last_of_ge hM hD f hrM,
        glueFnPanels_eq_right hM hD f hmatch (M - 1) (by omega) hrM]
    · push Not at hr0 hrM
      let S := Finset.univ.filter fun i : Fin M ↦ r < D i.succ
      have hS : S.Nonempty := ⟨⟨M - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le hrM (hD.monotone (Fin.le_def.mpr (by dsimp [Fin.val_succ]; omega)))⟩⟩
      let i := S.min' hS
      have hi_lt : r < D i.succ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      have hi_ge : D i.castSucc ≤ r := by
        by_cases hi0 : i.1 = 0
        · have hi_eq : i.castSucc = 0 := Fin.ext hi0
          have hD01 : D 0 ≤ D ⟨1, by omega⟩ :=
            hD.monotone (Fin.le_def.mpr (by change (0 : ℕ) ≤ 1; omega))
          rw [hi_eq]; linarith
        · let j : Fin M := ⟨i.1 - 1, by omega⟩
          have hj_not : j ∉ S := fun hm ↦ (Finset.min'_le S j hm).not_gt
            (Fin.lt_def.mpr (by dsimp [j]; omega))
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj_not
          have hj_eq : j.succ = i.castSucc := Fin.ext (by
            simp only [Fin.val_succ, Fin.val_castSucc]; dsimp [j]; omega)
          exact hj_eq ▸ hj_not
      have hmem : r ∈ Icc (D i.castSucc) (D i.succ) := ⟨hi_ge, hi_lt.le⟩
      have hsucc : i.succ = ⟨i.1 + 1, by omega⟩ := Fin.ext rfl
      have hcast : i.castSucc = ⟨i.1, by omega⟩ := Fin.ext rfl
      have hi_fin : (⟨i.1, by omega⟩ : Fin M) = i := Fin.ext rfl
      rw [piecewisePanel_eq_of_Icc hM hD f hmatch i hmem,
        glueFnPanels_eq_panel hM hD f hmatch (M - 1) (by omega) i.1 (by omega)
          (Or.inl (hcast ▸ hsucc ▸ hmem)), hi_fin]

private lemma contDiff_if_le_of_iteratedDeriv_eq {n : ℕ} {c : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hmatch : ∀ i ≤ n, iteratedDeriv i f c = iteratedDeriv i g c) :
    ContDiff ℝ n (fun r ↦ if r ≤ c then f r else g r) := by
  have heq : (fun r ↦ if r ≤ c then f r else g r) =
      fun r ↦ (fun u ↦ if 0 ≤ u then g (u + c) else f (u + c)) (r - c) := by
    ext r
    rcases lt_trichotomy r c with hlt | rfl | hgt
    · simp [hlt.le, show ¬(0 ≤ r - c) by linarith]
    · simpa using hmatch 0 (Nat.zero_le n)
    · simp [show ¬(r ≤ c) by linarith, show (0 : ℝ) ≤ r - c by linarith]
  rw [heq]
  refine (ContDiff.if_nonneg (hg.comp (contDiff_id.add contDiff_const))
    (hf.comp (contDiff_id.add contDiff_const)) fun i hi ↦ ?_).comp
    (contDiff_id.sub contDiff_const)
  have h1 := congrFun (iteratedDeriv_comp_add_const i g c) 0
  have h2 := congrFun (iteratedDeriv_comp_add_const i f c) 0
  dsimp only [Function.comp_def, id_eq] at h1 h2 ⊢
  rw [h1, h2, zero_add]
  exact (hmatch i hi).symm

private lemma contDiff_glueFnPanels {M : ℕ} (hM : 1 ≤ M) {D : Fin (M + 1) → ℝ}
    (hD : StrictMono D) (f : Fin M → ℝ → ℝ)
    (hcd : ∀ i : Fin M, ContDiff ℝ 1 (f i)) {n : ℕ} (hn : n ≤ 1)
    (hmatch : ∀ (j : ℕ) (hj : j + 1 < M) (i : ℕ), i ≤ n →
      iteratedDeriv i (f ⟨j, by omega⟩) (D ⟨j + 1, by omega⟩) =
      iteratedDeriv i (f ⟨j + 1, by omega⟩) (D ⟨j + 1, by omega⟩)) :
    ∀ (k : ℕ) (hk : k < M), ContDiff ℝ n (glueFnPanels hM D f k hk)
  | 0, hk => (hcd ⟨0, hk⟩).of_le (by exact_mod_cast hn)
  | k + 1, hk => by
    refine contDiff_if_le_of_iteratedDeriv_eq
      (contDiff_glueFnPanels hM hD f hcd hn hmatch k (by omega))
      ((hcd ⟨k + 1, hk⟩).of_le (by exact_mod_cast hn)) fun i hi ↦ ?_
    have hk_lt : D ⟨k, by omega⟩ < D ⟨k + 1, by omega⟩ := hD (Fin.lt_def.mpr (by simp))
    have hmatch0 : ∀ (j : ℕ) (hj : j + 1 < M),
        f ⟨j, by omega⟩ (D ⟨j + 1, by omega⟩) = f ⟨j + 1, by omega⟩ (D ⟨j + 1, by omega⟩) :=
      fun j hj ↦ by simpa using hmatch j hj 0 (Nat.zero_le n)
    have hev : glueFnPanels hM D f k (by omega) =ᶠ[𝓝 (D ⟨k + 1, by omega⟩)] f ⟨k, by omega⟩ :=
      Filter.eventually_of_mem (eventually_gt_nhds hk_lt) fun _ hz ↦
        glueFnPanels_eq_right hM hD f hmatch0 k (by omega) hz.le
    rw [hev.iteratedDeriv_eq i]
    exact hmatch k hk i hi

/-- Global $C^1$ regularity of `piecewisePanel` when every panel is $C^1$ and adjacent panels
agree in value and first derivative at interior nodes `D (j + 1)`. -/
theorem contDiff_one_piecewisePanel {M : ℕ} (hM : 1 ≤ M) {D : Fin (M + 1) → ℝ} (hD : StrictMono D)
    (f : Fin M → ℝ → ℝ) (hcd : ∀ i : Fin M, ContDiff ℝ 1 (f i))
    (hmatch0 : ∀ (j : ℕ) (hj : j + 1 < M),
      f ⟨j, by omega⟩ (D ⟨j + 1, by omega⟩) = f ⟨j + 1, by omega⟩ (D ⟨j + 1, by omega⟩))
    (hmatch1 : ∀ (j : ℕ) (hj : j + 1 < M),
      deriv (f ⟨j, by omega⟩) (D ⟨j + 1, by omega⟩) =
        deriv (f ⟨j + 1, by omega⟩) (D ⟨j + 1, by omega⟩)) :
    ContDiff ℝ 1 (piecewisePanel hM D f) := by
  rw [show piecewisePanel hM D f = glueFnPanels hM D f (M - 1) (by omega) from
    funext (piecewisePanel_eq_glueFnPanels hM hD f hmatch0)]
  have h1 : ContDiff ℝ (1 : ℕ) (glueFnPanels hM D f (M - 1) (by omega)) := by
    refine contDiff_glueFnPanels hM hD f hcd le_rfl (fun j hj i hi ↦ ?_) (M - 1) (by omega)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · simp only [iteratedDeriv_zero]; exact hmatch0 j hj
    · simp only [iteratedDeriv_one]; exact hmatch1 j hj
  exact_mod_cast h1

end GlobalSpline

end NumericalAnalysis.RadicalHermite
