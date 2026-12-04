module

public import PaperLib.Analysis.PDE.RarefactionWave.ConvexFlux

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Faà di Bruno Formulas and Scale-Invariant Decay for Convex-Flux Rarefaction Waves

This module establishes explicit Faà di Bruno chain-rule formulas, universal scale-invariant
$L^r(\mathbb{R})$ ($1 \le r < \infty$) and $L^\infty(\mathbb{R})$ decay estimates, and canonical
`MeasureTheory.MemLp` memberships for `PaperLib.PDE.smoothConvexRarefaction` up to fourth spatial
order and third mixed space-time order.

## Main declarations

* `PaperLib.PDE.iteratedDeriv_two_smoothConvexRarefaction`,
  `PaperLib.PDE.iteratedDeriv_three_smoothConvexRarefaction`,
  `PaperLib.PDE.iteratedDeriv_four_smoothConvexRarefaction`,
  `PaperLib.PDE.deriv_timeDeriv_smoothConvexRarefaction`,
  `PaperLib.PDE.iteratedDeriv_two_timeDeriv_smoothConvexRarefaction`,
  `PaperLib.PDE.iteratedDeriv_three_timeDeriv_smoothConvexRarefaction`:
  explicit Faà di Bruno chain-rule formulas for $\partial_x^k U^r$ ($2 \le k \le 4$) and
  $\partial_x^k \partial_t U^r$ ($1 \le k \le 3$).
* `PaperLib.PDE.exists_abs_deriv_smoothConvexRarefaction_x_le`,
  `PaperLib.PDE.exists_abs_deriv_smoothConvexRarefaction_t_le`,
  `PaperLib.PDE.exists_abs_iteratedDeriv_two_smoothConvexRarefaction_le`,
  `PaperLib.PDE.exists_abs_iteratedDeriv_three_smoothConvexRarefaction_le`,
  `PaperLib.PDE.exists_abs_iteratedDeriv_four_smoothConvexRarefaction_le`,
  `PaperLib.PDE.exists_abs_deriv_timeDeriv_smoothConvexRarefaction_le`,
  `PaperLib.PDE.exists_abs_iteratedDeriv_two_timeDeriv_smoothConvexRarefaction_le`,
  `PaperLib.PDE.exists_abs_iteratedDeriv_three_timeDeriv_smoothConvexRarefaction_le`:
  universal scale-invariant $L^\infty(\mathbb{R})$ bounds with constants depending only on
  $(f, u_-, u_+)$.
* `PaperLib.PDE.exists_integral_rpow_deriv_smoothConvexRarefaction_x_le`,
  `PaperLib.PDE.exists_integral_rpow_deriv_smoothConvexRarefaction_t_le`,
  `PaperLib.PDE.exists_integral_rpow_iteratedDeriv_two_smoothConvexRarefaction_le`,
  `PaperLib.PDE.exists_integral_rpow_iteratedDeriv_three_smoothConvexRarefaction_le`,
  `PaperLib.PDE.exists_integral_rpow_iteratedDeriv_four_smoothConvexRarefaction_le`,
  `PaperLib.PDE.exists_integral_rpow_deriv_timeDeriv_smoothConvexRarefaction_le`,
  `PaperLib.PDE.exists_integral_rpow_iteratedDeriv_two_timeDeriv_smoothConvexRarefaction_le`,
  `PaperLib.PDE.exists_integral_rpow_iteratedDeriv_three_timeDeriv_smoothConvexRarefaction_le`:
  universal scale-invariant $L^r(\mathbb{R})$ ($1 \le r < \infty$) bounds with constants depending
  only on $(f, u_-, u_+, r)$ (together with `MemLp` and `MemLp ... ⊤` memberships).
-/

open Filter Set Topology MeasureTheory

namespace PaperLib.PDE

public section

/-! ### 1. Higher-order spatial and mixed space-time Faà di Bruno formulas -/

private lemma hasDerivAt_iteratedDeriv_of_contDiff {h : ℝ → ℝ} (hh : ContDiff ℝ 4 h) {k : ℕ}
    (hk : k ≤ 3) (x : ℝ) : HasDerivAt (iteratedDeriv k h) (iteratedDeriv (k + 1) h x) x := by
  rw [iteratedDeriv_succ]
  exact (hh.differentiable_iteratedDeriv k (by norm_cast; omega) x).hasDerivAt

private lemma hasDerivAt_of_contDiff4 {h : ℝ → ℝ} (hh : ContDiff ℝ 4 h) (x : ℝ) :
    HasDerivAt h (deriv h x) x := by
  simpa [iteratedDeriv_zero, iteratedDeriv_one] using
    hasDerivAt_iteratedDeriv_of_contDiff hh (k := 0) (by omega) x

private lemma hasDerivAt_deriv_of_contDiff4 {h : ℝ → ℝ} (hh : ContDiff ℝ 4 h) (x : ℝ) :
    HasDerivAt (deriv h) (iteratedDeriv 2 h x) x := by
  simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_contDiff hh (k := 1) (by omega) x

private lemma comp_deriv2 {g1 g2 h : ℝ → ℝ} (hh : ContDiff ℝ 4 h)
    (hg1 : ∀ x, HasDerivAt g1 (g2 (h x)) (h x)) (x : ℝ) :
    deriv (fun y ↦ g1 (h y) * deriv h y) x =
      g2 (h x) * (deriv h x) ^ 2 + g1 (h x) * iteratedDeriv 2 h x :=
  ((((hg1 x).comp x (hasDerivAt_of_contDiff4 hh x)).mul
    (hasDerivAt_deriv_of_contDiff4 hh x)).congr_deriv
      (by simp only [Function.comp_apply]; ring)).deriv

private lemma comp_deriv3 {g1 g2 g3 h : ℝ → ℝ} (hh : ContDiff ℝ 4 h)
    (hg1 : ∀ x, HasDerivAt g1 (g2 (h x)) (h x)) (hg2 : ∀ x, HasDerivAt g2 (g3 (h x)) (h x))
    (x : ℝ) :
    deriv (fun y ↦ g2 (h y) * (deriv h y) ^ 2 + g1 (h y) * iteratedDeriv 2 h y) x =
      g3 (h x) * (deriv h x) ^ 3 + 3 * g2 (h x) * deriv h x * iteratedDeriv 2 h x +
        g1 (h x) * iteratedDeriv 3 h x :=
  (((((hg2 x).comp x (hasDerivAt_of_contDiff4 hh x)).mul
    ((hasDerivAt_deriv_of_contDiff4 hh x).pow 2)).add
    (((hg1 x).comp x (hasDerivAt_of_contDiff4 hh x)).mul
      (hasDerivAt_iteratedDeriv_of_contDiff hh (k := 2) (by omega) x))).congr_deriv
        (by simp only [Function.comp_apply, Pi.pow_apply]; ring)).deriv

private lemma comp_deriv4 {g1 g2 g3 g4 h : ℝ → ℝ} (hh : ContDiff ℝ 4 h)
    (hg1 : ∀ x, HasDerivAt g1 (g2 (h x)) (h x)) (hg2 : ∀ x, HasDerivAt g2 (g3 (h x)) (h x))
    (hg3 : ∀ x, HasDerivAt g3 (g4 (h x)) (h x)) (x : ℝ) :
    deriv (fun y ↦ g3 (h y) * (deriv h y) ^ 3 + 3 * g2 (h y) * deriv h y * iteratedDeriv 2 h y +
        g1 (h y) * iteratedDeriv 3 h y) x =
      g4 (h x) * (deriv h x) ^ 4 + 6 * g3 (h x) * (deriv h x) ^ 2 * iteratedDeriv 2 h x +
        3 * g2 (h x) * (iteratedDeriv 2 h x) ^ 2 + 4 * g2 (h x) * deriv h x * iteratedDeriv 3 h x +
        g1 (h x) * iteratedDeriv 4 h x :=
  ((((((hg3 x).comp x (hasDerivAt_of_contDiff4 hh x)).mul
    ((hasDerivAt_deriv_of_contDiff4 hh x).pow 3)).add
    (((((hg2 x).comp x (hasDerivAt_of_contDiff4 hh x)).const_mul 3).mul
      (hasDerivAt_deriv_of_contDiff4 hh x)).mul
        (hasDerivAt_iteratedDeriv_of_contDiff hh (k := 2) (by omega) x))).add
    (((hg1 x).comp x (hasDerivAt_of_contDiff4 hh x)).mul
      (hasDerivAt_iteratedDeriv_of_contDiff hh (k := 3) (by omega) x))).congr_deriv
        (by simp only [Function.comp_apply, Pi.pow_apply, Pi.mul_apply]; ring)).deriv

/-- Exact second spatial derivative `∂_x^2 U^r = Ψ''(w) * (∂_x w)^2 + Ψ'(w) * ∂_x^2 w`. -/
theorem iteratedDeriv_two_smoothConvexRarefaction {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t)
    (x : ℝ) :
    iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) x =
      convexFluxSpeedInvDeriv2 f uMinus uPlus
        (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t x) *
        (deriv (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) x) ^ 2 +
      convexFluxSpeedInvDeriv1 f uMinus uPlus
        (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t x) *
        iteratedDeriv 2 (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) x := by
  have hw := hf.deriv_lt_deriv hu
  have hmem := fun y ↦ smoothBurgersRarefaction_mem_Ioo (q := 1) (t := t) (by norm_num) hε hw y
  have hcd : ContDiff ℝ 4 (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) :=
    (contDiff_smoothBurgersRarefaction (q := 1) (by norm_num) hε hw ht).of_le (by simp)
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    funext (deriv_smoothConvexRarefaction_x hf hu hε ht)]
  exact comp_deriv2 hcd (fun y ↦ hasDerivAt_convexFluxSpeedInvDeriv1 hf hu.le (hmem y)) x

/-- Exact third spatial derivative `∂_x^3 U^r`. -/
theorem iteratedDeriv_three_smoothConvexRarefaction {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t)
    (x : ℝ) :
    iteratedDeriv 3 (smoothConvexRarefaction f uMinus uPlus ε t) x =
      convexFluxSpeedInvDeriv3 f uMinus uPlus
        (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t x) *
        (deriv (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) x) ^ 3 +
      3 * convexFluxSpeedInvDeriv2 f uMinus uPlus
        (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t x) *
        deriv (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) x *
        iteratedDeriv 2 (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) x +
      convexFluxSpeedInvDeriv1 f uMinus uPlus
        (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t x) *
        iteratedDeriv 3 (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) x := by
  have hw := hf.deriv_lt_deriv hu
  have hmem := fun y ↦ smoothBurgersRarefaction_mem_Ioo (q := 1) (t := t) (by norm_num) hε hw y
  have hcd : ContDiff ℝ 4 (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) :=
    (contDiff_smoothBurgersRarefaction (q := 1) (by norm_num) hε hw ht).of_le (by simp)
  rw [iteratedDeriv_succ, funext (iteratedDeriv_two_smoothConvexRarefaction hf hu hε ht)]
  exact comp_deriv3 hcd (fun y ↦ hasDerivAt_convexFluxSpeedInvDeriv1 hf hu.le (hmem y))
    (fun y ↦ hasDerivAt_convexFluxSpeedInvDeriv2 hf hu.le (hmem y)) x

/-- Exact fourth spatial derivative `∂_x^4 U^r`. -/
theorem iteratedDeriv_four_smoothConvexRarefaction {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t)
    (x : ℝ) :
    iteratedDeriv 4 (smoothConvexRarefaction f uMinus uPlus ε t) x =
      convexFluxSpeedInvDeriv4 f uMinus uPlus
        (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t x) *
        (deriv (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) x) ^ 4 +
      6 * convexFluxSpeedInvDeriv3 f uMinus uPlus
        (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t x) *
        (deriv (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) x) ^ 2 *
        iteratedDeriv 2 (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) x +
      3 * convexFluxSpeedInvDeriv2 f uMinus uPlus
        (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t x) *
        (iteratedDeriv 2 (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) x) ^ 2 +
      4 * convexFluxSpeedInvDeriv2 f uMinus uPlus
        (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t x) *
        deriv (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) x *
        iteratedDeriv 3 (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) x +
      convexFluxSpeedInvDeriv1 f uMinus uPlus
        (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t x) *
        iteratedDeriv 4 (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) x := by
  have hw := hf.deriv_lt_deriv hu
  have hmem := fun y ↦ smoothBurgersRarefaction_mem_Ioo (q := 1) (t := t) (by norm_num) hε hw y
  have hcd : ContDiff ℝ 4 (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) :=
    (contDiff_smoothBurgersRarefaction (q := 1) (by norm_num) hε hw ht).of_le (by simp)
  rw [iteratedDeriv_succ, funext (iteratedDeriv_three_smoothConvexRarefaction hf hu hε ht)]
  exact comp_deriv4 hcd (fun y ↦ hasDerivAt_convexFluxSpeedInvDeriv1 hf hu.le (hmem y))
    (fun y ↦ hasDerivAt_convexFluxSpeedInvDeriv2 hf hu.le (hmem y))
    (fun y ↦ hasDerivAt_convexFluxSpeedInvDeriv3 hf hu.le (hmem y)) x

/-- Exact mixed derivative `∂_x (∂_t U^r) = -f''(U^r) * (∂_x U^r)^2 - f'(U^r) * ∂_x^2 U^r` for
`t > 0`. -/
theorem deriv_timeDeriv_smoothConvexRarefaction {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 < t)
    (x : ℝ) :
    deriv (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x =
      -iteratedDeriv 2 f (smoothConvexRarefaction f uMinus uPlus ε t x) *
        (deriv (smoothConvexRarefaction f uMinus uPlus ε t) x) ^ 2 -
      deriv f (smoothConvexRarefaction f uMinus uPlus ε t x) *
        iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) x := by
  have hcd := contDiff_smoothConvexRarefaction hf hu hε ht.le
  rw [show (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) =
      fun y ↦ (-deriv f (smoothConvexRarefaction f uMinus uPlus ε t y)) *
        deriv (smoothConvexRarefaction f uMinus uPlus ε t) y from
    funext fun y ↦ (hasDerivAt_smoothConvexRarefaction_t hf hu hε ht y).deriv]
  have h := comp_deriv2 (g1 := fun u ↦ -deriv f u) (g2 := fun u ↦ -iteratedDeriv 2 f u) hcd
    (fun _ ↦ (hf.hasDerivAt_deriv _).neg) x
  linarith

/-- Exact mixed derivative `∂_x^2 (∂_t U^r)` for `t > 0`. -/
theorem iteratedDeriv_two_timeDeriv_smoothConvexRarefaction {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 < t)
    (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x =
      -iteratedDeriv 3 f (smoothConvexRarefaction f uMinus uPlus ε t x) *
        (deriv (smoothConvexRarefaction f uMinus uPlus ε t) x) ^ 3 -
      3 * iteratedDeriv 2 f (smoothConvexRarefaction f uMinus uPlus ε t x) *
        deriv (smoothConvexRarefaction f uMinus uPlus ε t) x *
        iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) x -
      deriv f (smoothConvexRarefaction f uMinus uPlus ε t x) *
        iteratedDeriv 3 (smoothConvexRarefaction f uMinus uPlus ε t) x := by
  have hcd := contDiff_smoothConvexRarefaction hf hu hε ht.le
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) =
      fun y ↦ (-iteratedDeriv 2 f (smoothConvexRarefaction f uMinus uPlus ε t y)) *
        (deriv (smoothConvexRarefaction f uMinus uPlus ε t) y) ^ 2 +
      (-deriv f (smoothConvexRarefaction f uMinus uPlus ε t y)) *
        iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) y from
    funext fun y ↦ by rw [deriv_timeDeriv_smoothConvexRarefaction hf hu hε ht y]; ring]
  have h := comp_deriv3 (g1 := fun u ↦ -deriv f u) (g2 := fun u ↦ -iteratedDeriv 2 f u)
    (g3 := fun u ↦ -iteratedDeriv 3 f u) hcd
    (fun _ ↦ (hf.hasDerivAt_deriv _).neg)
    (fun _ ↦ (hf.hasDerivAt_iteratedDeriv (k := 2) (by omega) _).neg) x
  linarith

/-- Exact third-order mixed derivative `∂_x (∂_x^2 ∂_t U^r) = ∂_x^3 (∂_t U^r)` for `t > 0`. -/
theorem iteratedDeriv_three_timeDeriv_smoothConvexRarefaction {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 < t)
    (x : ℝ) :
    iteratedDeriv 3 (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x =
      -iteratedDeriv 4 f (smoothConvexRarefaction f uMinus uPlus ε t x) *
        (deriv (smoothConvexRarefaction f uMinus uPlus ε t) x) ^ 4 -
      6 * iteratedDeriv 3 f (smoothConvexRarefaction f uMinus uPlus ε t x) *
        (deriv (smoothConvexRarefaction f uMinus uPlus ε t) x) ^ 2 *
        iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) x -
      3 * iteratedDeriv 2 f (smoothConvexRarefaction f uMinus uPlus ε t x) *
        (iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) x) ^ 2 -
      4 * iteratedDeriv 2 f (smoothConvexRarefaction f uMinus uPlus ε t x) *
        deriv (smoothConvexRarefaction f uMinus uPlus ε t) x *
        iteratedDeriv 3 (smoothConvexRarefaction f uMinus uPlus ε t) x -
      deriv f (smoothConvexRarefaction f uMinus uPlus ε t x) *
        iteratedDeriv 4 (smoothConvexRarefaction f uMinus uPlus ε t) x := by
  have hcd := contDiff_smoothConvexRarefaction hf hu hε ht.le
  rw [iteratedDeriv_succ,
    show iteratedDeriv 2 (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) =
      fun y ↦ (-iteratedDeriv 3 f (smoothConvexRarefaction f uMinus uPlus ε t y)) *
        (deriv (smoothConvexRarefaction f uMinus uPlus ε t) y) ^ 3 +
      3 * (-iteratedDeriv 2 f (smoothConvexRarefaction f uMinus uPlus ε t y)) *
        deriv (smoothConvexRarefaction f uMinus uPlus ε t) y *
        iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) y +
      (-deriv f (smoothConvexRarefaction f uMinus uPlus ε t y)) *
        iteratedDeriv 3 (smoothConvexRarefaction f uMinus uPlus ε t) y from
    funext fun y ↦ by rw [iteratedDeriv_two_timeDeriv_smoothConvexRarefaction hf hu hε ht y]; ring]
  have h := comp_deriv4 (g1 := fun u ↦ -deriv f u) (g2 := fun u ↦ -iteratedDeriv 2 f u)
    (g3 := fun u ↦ -iteratedDeriv 3 f u) (g4 := fun u ↦ -iteratedDeriv 4 f u) hcd
    (fun _ ↦ (hf.hasDerivAt_deriv _).neg)
    (fun _ ↦ (hf.hasDerivAt_iteratedDeriv (k := 2) (by omega) _).neg)
    (fun _ ↦ (hf.hasDerivAt_iteratedDeriv (k := 3) (by omega) _).neg) x
  linarith

/-- Continuity of `x ↦ ∂_x^k (∂_t U^r)(t, x)` for `k ≤ 3` and `t > 0`. -/
theorem continuous_iteratedDeriv_timeDeriv_smoothConvexRarefaction {f : ℝ → ℝ}
    {uMinus uPlus ε t : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) (ht : 0 < t) {k : ℕ} (hk : k ≤ 3) :
    Continuous (iteratedDeriv k
      (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t)) := by
  have hU4 := contDiff_smoothConvexRarefaction hf hu hε ht.le
  have hcd : ContDiff ℝ 3
      (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) := by
    rw [show (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) =
        fun y ↦ -deriv f (smoothConvexRarefaction f uMinus uPlus ε t y) *
          deriv (smoothConvexRarefaction f uMinus uPlus ε t) y from
      funext fun y ↦ (hasDerivAt_smoothConvexRarefaction_t hf hu hε ht y).deriv]
    have hf' : ContDiff ℝ 3 (deriv f) :=
      ((contDiff_succ_iff_deriv.mp (hf.contDiff_of_le (by omega : 4 ≤ 5))).2.2)
    have hu' : ContDiff ℝ 3 (deriv (smoothConvexRarefaction f uMinus uPlus ε t)) :=
      (contDiff_succ_iff_deriv.mp hU4).2.2
    exact (hf'.comp (hU4.of_le (by norm_num))).neg.mul hu'
  exact hcd.continuous_iteratedDeriv k (by norm_cast)

/-! ### 2. Algebraic and Hölder composition helpers -/

private lemma rpow_one_add_le_of_le {S a b : ℝ} (hS : 0 ≤ S) (hab : b ≤ a) :
    (1 + S) ^ (-a) ≤ (1 + S) ^ (-b) :=
  Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

private lemma rpow_nat_decay_le {h B ε S γ : ℝ} (m : ℕ) (hB : 0 ≤ B) (hε : 0 < ε) (hS : 0 ≤ S)
    (hγ : γ ≤ (m : ℝ)) (hh : |h| ≤ B * ε * (1 + S) ^ (-1 : ℝ)) :
    |h| ^ m ≤ B ^ m * ε ^ m * (1 + S) ^ (-γ) := by
  calc |h| ^ m ≤ (B * ε * (1 + S) ^ (-1 : ℝ)) ^ m := pow_le_pow_left₀ (abs_nonneg _) hh m
    _ = B ^ m * ε ^ m * ((1 + S) ^ (-1 : ℝ)) ^ m := by ring
    _ = B ^ m * ε ^ m * (1 + S) ^ (-(m : ℝ)) := by
        rw [← Real.rpow_natCast ((1 + S) ^ (-1 : ℝ)) m, ← Real.rpow_mul (by positivity)]; simp
    _ ≤ B ^ m * ε ^ m * (1 + S) ^ (-γ) :=
        mul_le_mul_of_nonneg_left (rpow_one_add_le_of_le hS hγ)
          (mul_nonneg (pow_nonneg hB m) (pow_nonneg hε.le m))

private lemma faa2_abs_bound {h g1 g2 h1 h2 : ℝ} {M B1 B2 ε S : ℝ}
    (hM : 0 ≤ M) (hB1 : 0 ≤ B1) (hε : 0 < ε) (hS : 0 ≤ S)
    (heq : h = g2 * h1 ^ 2 + g1 * h2) (hg1 : |g1| ≤ M) (hg2 : |g2| ≤ M)
    (hh1 : |h1| ≤ B1 * ε * (1 + S) ^ (-1 : ℝ))
    (hh2 : |h2| ≤ B2 * ε ^ 2 * (1 + S) ^ (-(3 / 2 : ℝ))) :
    |h| ≤ (M * B1 ^ 2 + M * B2) * ε ^ 2 * (1 + S) ^ (-(3 / 2 : ℝ)) := by
  have h1sq := rpow_nat_decay_le 2 hB1 hε hS (by norm_num : (3 / 2 : ℝ) ≤ (2 : ℕ)) hh1
  rw [heq]
  have t1 : |g2 * h1 ^ 2| ≤ M * (B1 ^ 2 * ε ^ 2 * (1 + S) ^ (-(3 / 2 : ℝ))) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul hg2 h1sq (by positivity) hM
  have t2 : |g1 * h2| ≤ M * (B2 * ε ^ 2 * (1 + S) ^ (-(3 / 2 : ℝ))) := by
    rw [abs_mul]; exact mul_le_mul hg1 hh2 (abs_nonneg _) hM
  exact (abs_add_le _ _).trans (by linarith)

private lemma mul_decay_le {a b A B ε S α β γ : ℝ} {m n : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hε : 0 < ε) (hS : 0 ≤ S) (hγ : γ ≤ α + β)
    (ha : a ≤ A * ε ^ m * (1 + S) ^ (-α)) (hb : b ≤ B * ε ^ n * (1 + S) ^ (-β)) (hb0 : 0 ≤ b) :
    a * b ≤ A * B * ε ^ (m + n) * (1 + S) ^ (-γ) := by
  calc a * b ≤ (A * ε ^ m * (1 + S) ^ (-α)) * (B * ε ^ n * (1 + S) ^ (-β)) :=
        mul_le_mul ha hb hb0 (by positivity)
    _ = A * B * (ε ^ m * ε ^ n) * ((1 + S) ^ (-α) * (1 + S) ^ (-β)) := by ring
    _ = A * B * ε ^ (m + n) * (1 + S) ^ (-(α + β)) := by
        rw [← pow_add, ← Real.rpow_add (by positivity)]; congr 2; ring
    _ ≤ A * B * ε ^ (m + n) * (1 + S) ^ (-γ) :=
        mul_le_mul_of_nonneg_left (rpow_one_add_le_of_le hS hγ) (by positivity)

private lemma faa3_abs_bound {h g1 g2 g3 h1 h2 h3 : ℝ} {M B1 B2 B3 ε S : ℝ}
    (hM : 0 ≤ M) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hε : 0 < ε) (hS : 0 ≤ S)
    (heq : h = g3 * h1 ^ 3 + 3 * g2 * h1 * h2 + g1 * h3)
    (hg1 : |g1| ≤ M) (hg2 : |g2| ≤ M) (hg3 : |g3| ≤ M)
    (hh1 : |h1| ≤ B1 * ε * (1 + S) ^ (-1 : ℝ))
    (hh2 : |h2| ≤ B2 * ε ^ 2 * (1 + S) ^ (-(3 / 2 : ℝ)))
    (hh3 : |h3| ≤ B3 * ε ^ 3 * (1 + S) ^ (-2 : ℝ)) :
    |h| ≤ (M * B1 ^ 3 + 3 * M * B1 * B2 + M * B3) * ε ^ 3 * (1 + S) ^ (-2 : ℝ) := by
  have h1cub := rpow_nat_decay_le 3 hB1 hε hS (by norm_num : (2 : ℝ) ≤ (3 : ℕ)) hh1
  have h12 := mul_decay_le (m := 1) (n := 2) (α := 1) (β := 3 / 2) (γ := 2) hB1 hB2 hε hS
    (by norm_num) (by simpa using hh1) hh2 (abs_nonneg _)
  rw [heq]
  have t1 : |g3 * h1 ^ 3| ≤ M * (B1 ^ 3 * ε ^ 3 * (1 + S) ^ (-2 : ℝ)) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul hg3 h1cub (by positivity) hM
  have t2 : |3 * g2 * h1 * h2| ≤ (3 * M) * (B1 * B2 * ε ^ 3 * (1 + S) ^ (-2 : ℝ)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hg2 (by norm_num)) h12
      (by positivity) (by positivity)
  have t3 : |g1 * h3| ≤ M * (B3 * ε ^ 3 * (1 + S) ^ (-2 : ℝ)) := by
    rw [abs_mul]; exact mul_le_mul hg1 hh3 (abs_nonneg _) hM
  linarith [abs_add_le (g3 * h1 ^ 3 + 3 * g2 * h1 * h2) (g1 * h3),
    abs_add_le (g3 * h1 ^ 3) (3 * g2 * h1 * h2)]

private lemma faa4_abs_bound {h g1 g2 g3 g4 h1 h2 h3 h4 : ℝ} {M B1 B2 B3 B4 ε S : ℝ}
    (hM : 0 ≤ M) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hB3 : 0 ≤ B3) (hε : 0 < ε) (hS : 0 ≤ S)
    (heq : h = g4 * h1 ^ 4 + 6 * g3 * h1 ^ 2 * h2 + 3 * g2 * h2 ^ 2 + 4 * g2 * h1 * h3 + g1 * h4)
    (hg1 : |g1| ≤ M) (hg2 : |g2| ≤ M) (hg3 : |g3| ≤ M) (hg4 : |g4| ≤ M)
    (hh1 : |h1| ≤ B1 * ε * (1 + S) ^ (-1 : ℝ))
    (hh2 : |h2| ≤ B2 * ε ^ 2 * (1 + S) ^ (-(3 / 2 : ℝ)))
    (hh3 : |h3| ≤ B3 * ε ^ 3 * (1 + S) ^ (-2 : ℝ))
    (hh4 : |h4| ≤ B4 * ε ^ 4 * (1 + S) ^ (-(5 / 2 : ℝ))) :
    |h| ≤ (M * B1 ^ 4 + 6 * M * B1 ^ 2 * B2 + 3 * M * B2 ^ 2 + 4 * M * B1 * B3 + M * B4) *
      ε ^ 4 * (1 + S) ^ (-(5 / 2 : ℝ)) := by
  have h1_4 := rpow_nat_decay_le 4 hB1 hε hS (by norm_num : (5 / 2 : ℝ) ≤ (4 : ℕ)) hh1
  have h12 := rpow_nat_decay_le 2 hB1 hε hS (by norm_num : (2 : ℝ) ≤ (2 : ℕ)) hh1
  have h12_2 := mul_decay_le (m := 2) (n := 2) (α := 2) (β := 3 / 2) (γ := 5 / 2)
    (sq_nonneg B1) hB2 hε hS (by norm_num) h12 hh2 (abs_nonneg _)
  have h2_2 : |h2| ^ 2 ≤ B2 ^ 2 * ε ^ 4 * (1 + S) ^ (-(5 / 2 : ℝ)) := by
    simpa [sq] using mul_decay_le (m := 2) (n := 2) (α := 3 / 2) (β := 3 / 2) (γ := 5 / 2)
      hB2 hB2 hε hS (by norm_num) hh2 hh2 (abs_nonneg _)
  have h1_3 := mul_decay_le (m := 1) (n := 3) (α := 1) (β := 2) (γ := 5 / 2) hB1 hB3 hε hS
    (by norm_num) (by simpa using hh1) hh3 (abs_nonneg _)
  rw [heq]
  have hb1 : |g4 * h1 ^ 4| ≤ M * (B1 ^ 4 * ε ^ 4 * (1 + S) ^ (-(5 / 2 : ℝ))) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul hg4 h1_4 (by positivity) hM
  have hb2 : |6 * g3 * h1 ^ 2 * h2| ≤
      (6 * M) * (B1 ^ 2 * B2 * ε ^ 4 * (1 + S) ^ (-(5 / 2 : ℝ))) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6), mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hg3 (by norm_num)) h12_2
      (by positivity) (by positivity)
  have hb3 : |3 * g2 * h2 ^ 2| ≤ (3 * M) * (B2 ^ 2 * ε ^ 4 * (1 + S) ^ (-(5 / 2 : ℝ))) := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hg2 (by norm_num)) h2_2
      (by positivity) (by positivity)
  have hb4 : |4 * g2 * h1 * h3| ≤ (4 * M) * (B1 * B3 * ε ^ 4 * (1 + S) ^ (-(5 / 2 : ℝ))) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hg2 (by norm_num)) h1_3
      (by positivity) (by positivity)
  have hb5 : |g1 * h4| ≤ M * (B4 * ε ^ 4 * (1 + S) ^ (-(5 / 2 : ℝ))) := by
    rw [abs_mul]; exact mul_le_mul hg1 hh4 (abs_nonneg _) hM
  linarith [abs_add_le (g4 * h1 ^ 4 + 6 * g3 * h1 ^ 2 * h2 + 3 * g2 * h2 ^ 2 + 4 * g2 * h1 * h3)
    (g1 * h4), abs_add_le (g4 * h1 ^ 4 + 6 * g3 * h1 ^ 2 * h2 + 3 * g2 * h2 ^ 2)
    (4 * g2 * h1 * h3), abs_add_le (g4 * h1 ^ 4 + 6 * g3 * h1 ^ 2 * h2) (3 * g2 * h2 ^ 2),
    abs_add_le (g4 * h1 ^ 4) (6 * g3 * h1 ^ 2 * h2)]

private lemma integrable_rpow_of_le_mul {f g : ℝ → ℝ} {C r : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r)
    (hf : Continuous f) (hg : Integrable (fun x ↦ |g x| ^ r)) (hle : ∀ x, |f x| ≤ C * |g x|) :
    Integrable (fun x ↦ |f x| ^ r) ∧ ∫ x : ℝ, |f x| ^ r ≤ C ^ r * ∫ x : ℝ, |g x| ^ r := by
  have hrpos : 0 < r := by linarith
  have hpt : ∀ x, |f x| ^ r ≤ C ^ r * |g x| ^ r := fun x ↦
    (Real.rpow_le_rpow (abs_nonneg _) (hle x) hrpos.le).trans_eq (Real.mul_rpow hC (abs_nonneg _))
  have hint : Integrable (fun x ↦ |f x| ^ r) :=
    (hg.const_mul (C ^ r)).mono'
      (hf.abs.rpow_const fun _ ↦ Or.inr hrpos.le).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt x)
  exact ⟨hint, (integral_mono hint (hg.const_mul _) hpt).trans_eq (integral_const_mul _ _)⟩

private lemma integrable_rpow_pow_le {g : ℝ → ℝ} {r B : ℝ} {m : ℕ}
    (hg : Integrable (fun x ↦ |g x| ^ ((m : ℝ) * r)))
    (hle : ∫ x : ℝ, |g x| ^ ((m : ℝ) * r) ≤ B) :
    Integrable (fun x ↦ |(g x) ^ m| ^ r) ∧ ∫ x : ℝ, |(g x) ^ m| ^ r ≤ B := by
  have heq : (fun x : ℝ ↦ |(g x) ^ m| ^ r) = fun x ↦ |g x| ^ ((m : ℝ) * r) := funext fun x ↦ by
    rw [abs_pow, ← Real.rpow_natCast |g x| m, ← Real.rpow_mul (abs_nonneg _)]
  rw [heq]; exact ⟨hg, hle⟩

private lemma integrable_rpow_mul_bdd {g h : ℝ → ℝ} {B r : ℝ} (hB : 0 ≤ B) (hr : 1 ≤ r)
    (hg : Continuous g) (hh : Continuous h) (hint_h : Integrable (fun x ↦ |h x| ^ r))
    (hbd : ∀ x, |g x| ≤ B) :
    Integrable (fun x ↦ |g x * h x| ^ r) ∧
      ∫ x : ℝ, |g x * h x| ^ r ≤ B ^ r * ∫ x : ℝ, |h x| ^ r :=
  integrable_rpow_of_le_mul hB hr (hg.mul hh) hint_h fun x ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hbd x) (abs_nonneg _)

private lemma sum2_rpow_le {r a1 a2 : ℝ} (hr : 1 ≤ r) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) :
    (a1 + a2) ^ r ≤ (2 : ℝ) ^ r * (a1 ^ r + a2 ^ r) := by
  let m := max a1 a2
  have hm : 0 ≤ m := h2.trans (le_max_right _ _)
  have hm_pow : m ^ r ≤ a1 ^ r + a2 ^ r := by
    have := Real.rpow_nonneg h1 r; have := Real.rpow_nonneg h2 r
    dsimp [m]; rcases max_choice a1 a2 with h | h <;> rw [h] <;> linarith
  exact ((Real.rpow_le_rpow (by linarith)
    (show a1 + a2 ≤ 2 * m by linarith [le_max_left a1 a2, le_max_right a1 a2])
    (by linarith)).trans_eq (Real.mul_rpow (by norm_num) hm)).trans
    (mul_le_mul_of_nonneg_left hm_pow (by positivity))

private lemma sum3_rpow_le {r a1 a2 a3 : ℝ} (hr : 1 ≤ r) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (h3 : 0 ≤ a3) : (a1 + a2 + a3) ^ r ≤ (3 : ℝ) ^ r * (a1 ^ r + a2 ^ r + a3 ^ r) := by
  let m := max (max a1 a2) a3
  have hm : 0 ≤ m := h3.trans (le_max_right _ _)
  have hle : a1 + a2 + a3 ≤ 3 * m := by
    linarith [(le_max_left a1 a2).trans (le_max_left _ a3),
      (le_max_right a1 a2).trans (le_max_left _ a3), le_max_right (max a1 a2) a3]
  have hm_pow : m ^ r ≤ a1 ^ r + a2 ^ r + a3 ^ r := by
    have := Real.rpow_nonneg h1 r; have := Real.rpow_nonneg h2 r; have := Real.rpow_nonneg h3 r
    dsimp [m]; rcases max_choice (max a1 a2) a3 with hA | hA
    · rw [hA]; rcases max_choice a1 a2 with hB | hB <;> rw [hB] <;> linarith
    · rw [hA]; linarith
  exact ((Real.rpow_le_rpow (by linarith) hle (by linarith)).trans_eq
    (Real.mul_rpow (by norm_num) hm)).trans (mul_le_mul_of_nonneg_left hm_pow (by positivity))

private lemma sum5_rpow_le {r a1 a2 a3 a4 a5 : ℝ} (hr : 1 ≤ r)
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) (h5 : 0 ≤ a5) :
    (a1 + a2 + a3 + a4 + a5) ^ r ≤
      (5 : ℝ) ^ r * (a1 ^ r + a2 ^ r + a3 ^ r + a4 ^ r + a5 ^ r) := by
  let m := max (max (max a1 a2) (max a3 a4)) a5
  have hm : 0 ≤ m := h5.trans (le_max_right _ _)
  have hle : a1 + a2 + a3 + a4 + a5 ≤ 5 * m := by
    have b1 : a1 ≤ m := ((le_max_left a1 a2).trans (le_max_left _ _)).trans (le_max_left _ _)
    have b2 : a2 ≤ m := ((le_max_right a1 a2).trans (le_max_left _ _)).trans (le_max_left _ _)
    have b3 : a3 ≤ m := ((le_max_left a3 a4).trans (le_max_right _ _)).trans (le_max_left _ _)
    have b4 : a4 ≤ m := ((le_max_right a3 a4).trans (le_max_right _ _)).trans (le_max_left _ _)
    linarith [le_max_right (max (max a1 a2) (max a3 a4)) a5]
  have hm_pow : m ^ r ≤ a1 ^ r + a2 ^ r + a3 ^ r + a4 ^ r + a5 ^ r := by
    have := Real.rpow_nonneg h1 r; have := Real.rpow_nonneg h2 r; have := Real.rpow_nonneg h3 r
    have := Real.rpow_nonneg h4 r; have := Real.rpow_nonneg h5 r
    dsimp [m]; rcases max_choice (max (max a1 a2) (max a3 a4)) a5 with hA | hA
    · rw [hA]; rcases max_choice (max a1 a2) (max a3 a4) with hB | hB
      · rw [hB]; rcases max_choice a1 a2 with hC | hC <;> rw [hC] <;> linarith
      · rw [hB]; rcases max_choice a3 a4 with hC | hC <;> rw [hC] <;> linarith
    · rw [hA]; linarith
  exact ((Real.rpow_le_rpow (by linarith) hle (by linarith)).trans_eq
    (Real.mul_rpow (by norm_num) hm)).trans (mul_le_mul_of_nonneg_left hm_pow (by positivity))

private lemma integrable_rpow_of_dom {h dom : ℝ → ℝ} {r : ℝ} (hr : 1 ≤ r) (ch : Continuous h)
    (hdom : Integrable dom) (hpt : ∀ x, |h x| ^ r ≤ dom x) :
    Integrable (fun x ↦ |h x| ^ r) ∧ ∫ x, |h x| ^ r ≤ ∫ x, dom x := by
  have hint : Integrable (fun x ↦ |h x| ^ r) :=
    hdom.mono' (ch.abs.rpow_const fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt x)
  exact ⟨hint, integral_mono hint hdom hpt⟩

private lemma rpow_prod_scale_le {c B1 B2 ε S r p a b γ : ℝ} (hc : 0 < c) (hB1 : 0 < B1)
    (hB2 : 0 < B2) (hε : 0 < ε) (hS : 0 ≤ S) (hγ : γ ≤ p * r + b) :
    (c * (B1 * ε ^ p * (1 + S) ^ (-p))) ^ r * (B2 * ε ^ a * (1 + S) ^ (-b)) ≤
      c ^ r * B1 ^ r * B2 * ε ^ (p * r + a) * (1 + S) ^ (-γ) := by
  have h1 : (c * (B1 * ε ^ p * (1 + S) ^ (-p))) ^ r =
      c ^ r * B1 ^ r * ε ^ (p * r) * (1 + S) ^ (-(p * r)) := by
    rw [Real.mul_rpow hc.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hB1.le (by positivity), ← Real.rpow_mul hε.le, ← Real.rpow_mul (by positivity)]
    ring_nf
  calc _ = c ^ r * B1 ^ r * B2 * (ε ^ (p * r) * ε ^ a) *
          ((1 + S) ^ (-(p * r)) * (1 + S) ^ (-b)) := by rw [h1]; ring
    _ = c ^ r * B1 ^ r * B2 * ε ^ (p * r + a) * (1 + S) ^ (-(p * r + b)) := by
        rw [← Real.rpow_add hε, ← Real.rpow_add (by positivity)]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_one_add_le_of_le hS hγ) (by positivity)

private lemma abs_mul_le_mul_abs {g a M : ℝ} (hg : |g| ≤ M) : |g * a| ≤ M * |a| := by
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right hg (abs_nonneg _)

private lemma faa2_Lr_bound {h g1 g2 h1 h2 : ℝ → ℝ} {M B1 B2 ε S r : ℝ}
    (hM : 0 < M) (hB1 : 0 < B1) (hε : 0 < ε) (hS : 0 ≤ S) (hr : 1 ≤ r)
    (ch : Continuous h) (hh1_int : Integrable (fun x ↦ |h1 x| ^ ((2 : ℕ) * r)))
    (hh1_le : ∫ x, |h1 x| ^ ((2 : ℕ) * r) ≤ B1 * ε ^ (2 * r - 1) * (1 + S) ^ (-(2 * r - 1)))
    (hh2_int : Integrable (fun x ↦ |h2 x| ^ r))
    (hh2_le : ∫ x, |h2 x| ^ r ≤ B2 * ε ^ (2 * r - 1) * (1 + S) ^ (-((3 * r - 1) / 2)))
    (heq : ∀ x, h x = g2 x * (h1 x) ^ 2 + g1 x * h2 x)
    (hg1 : ∀ x, |g1 x| ≤ M) (hg2 : ∀ x, |g2 x| ≤ M) :
    Integrable (fun x ↦ |h x| ^ r) ∧
      ∫ x, |h x| ^ r ≤ ((2 : ℝ) ^ r * M ^ r * (B1 + B2)) *
        ε ^ (2 * r - 1) * (1 + S) ^ (-((3 * r - 1) / 2)) := by
  obtain ⟨hp1_int, hp1_le⟩ := integrable_rpow_pow_le (m := 2) hh1_int hh1_le
  have hpt : ∀ x, |h x| ^ r ≤ (2 : ℝ) ^ r * M ^ r * (|h1 x ^ 2| ^ r + |h2 x| ^ r) := fun x ↦ by
    have hbd : |h x| ≤ M * (|h1 x ^ 2| + |h2 x|) := by
      rw [heq x]
      linarith [abs_add_le (g2 x * h1 x ^ 2) (g1 x * h2 x),
        abs_mul_le_mul_abs (a := h1 x ^ 2) (hg2 x), abs_mul_le_mul_abs (a := h2 x) (hg1 x)]
    calc |h x| ^ r ≤ (M * (|h1 x ^ 2| + |h2 x|)) ^ r :=
          Real.rpow_le_rpow (abs_nonneg _) hbd (by linarith)
      _ = M ^ r * (|h1 x ^ 2| + |h2 x|) ^ r := Real.mul_rpow hM.le (by positivity)
      _ ≤ M ^ r * ((2 : ℝ) ^ r * (|h1 x ^ 2| ^ r + |h2 x| ^ r)) :=
          mul_le_mul_of_nonneg_left (sum2_rpow_le hr (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = _ := by ring
  obtain ⟨hint, hle⟩ := integrable_rpow_of_dom hr ch ((hp1_int.add hh2_int).const_mul _) hpt
  have hb1 : ∫ x, |h1 x ^ 2| ^ r ≤ B1 * ε ^ (2 * r - 1) * (1 + S) ^ (-((3 * r - 1) / 2)) :=
    hp1_le.trans (mul_le_mul_of_nonneg_left
      (rpow_one_add_le_of_le hS (by linarith)) (by positivity))
  refine ⟨hint, hle.trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hp1_int hh2_int]
  exact (mul_le_mul_of_nonneg_left (add_le_add hb1 hh2_le) (by positivity)).trans_eq (by ring)

private lemma faa3_Lr_bound {h g1 g2 g3 h1 h2 h3 : ℝ → ℝ} {M B1i B1r B2r B3r ε S r : ℝ}
    (hM : 0 < M) (hB1i : 0 < B1i) (hB1r : 0 < B1r) (hB2r : 0 < B2r)
    (hε : 0 < ε) (hS : 0 ≤ S) (hr : 1 ≤ r)
    (ch : Continuous h) (ch1 : Continuous h1) (ch2 : Continuous h2)
    (hh1_inf : ∀ x, |h1 x| ≤ B1i * ε * (1 + S) ^ (-1 : ℝ))
    (hh1_int : Integrable (fun x ↦ |h1 x| ^ ((3 : ℕ) * r)))
    (hh1_le : ∫ x, |h1 x| ^ ((3 : ℕ) * r) ≤ B1r * ε ^ (3 * r - 1) * (1 + S) ^ (-(3 * r - 1)))
    (hh2_int : Integrable (fun x ↦ |h2 x| ^ r))
    (hh2_le : ∫ x, |h2 x| ^ r ≤ B2r * ε ^ (2 * r - 1) * (1 + S) ^ (-((3 * r - 1) / 2)))
    (hh3_int : Integrable (fun x ↦ |h3 x| ^ r))
    (hh3_le : ∫ x, |h3 x| ^ r ≤ B3r * ε ^ (3 * r - 1) * (1 + S) ^ (-((4 * r - 1) / 2)))
    (heq : ∀ x, h x = g3 x * (h1 x) ^ 3 + 3 * g2 x * h1 x * h2 x + g1 x * h3 x)
    (hg1 : ∀ x, |g1 x| ≤ M) (hg2 : ∀ x, |g2 x| ≤ M) (hg3 : ∀ x, |g3 x| ≤ M) :
    Integrable (fun x ↦ |h x| ^ r) ∧
      ∫ x, |h x| ^ r ≤ ((3 : ℝ) ^ r * M ^ r * (B1r + (3 : ℝ) ^ r * B1i ^ r * B2r + B3r)) *
        ε ^ (3 * r - 1) * (1 + S) ^ (-((4 * r - 1) / 2)) := by
  obtain ⟨hp1_int, hp1_le⟩ := integrable_rpow_pow_le (m := 3) hh1_int hh1_le
  obtain ⟨hm2_int, hm2_le⟩ := integrable_rpow_mul_bdd (g := fun x ↦ 3 * h1 x)
    (B := 3 * (B1i * ε * (1 + S) ^ (-1 : ℝ))) (by positivity) hr
    (continuous_const.mul ch1) ch2 hh2_int fun x ↦ by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      exact mul_le_mul_of_nonneg_left (hh1_inf x) (by norm_num)
  have i12 : Integrable (fun x ↦ |h1 x ^ 3| ^ r + |3 * h1 x * h2 x| ^ r) := hp1_int.add hm2_int
  have hpt : ∀ x, |h x| ^ r ≤ (3 : ℝ) ^ r * M ^ r *
      ((|h1 x ^ 3| ^ r + |3 * h1 x * h2 x| ^ r) + |h3 x| ^ r) := fun x ↦ by
    have hbd : |h x| ≤ M * (|h1 x ^ 3| + |3 * h1 x * h2 x| + |h3 x|) := by
      rw [heq x]
      have t2 : |3 * g2 x * h1 x * h2 x| ≤ M * |3 * h1 x * h2 x| := by
        rw [show 3 * g2 x * h1 x * h2 x = g2 x * (3 * h1 x * h2 x) by ring]
        exact abs_mul_le_mul_abs (hg2 x)
      linarith [abs_add_le (g3 x * h1 x ^ 3 + 3 * g2 x * h1 x * h2 x) (g1 x * h3 x),
        abs_add_le (g3 x * h1 x ^ 3) (3 * g2 x * h1 x * h2 x),
        abs_mul_le_mul_abs (a := h1 x ^ 3) (hg3 x), abs_mul_le_mul_abs (a := h3 x) (hg1 x)]
    calc |h x| ^ r ≤ (M * (|h1 x ^ 3| + |3 * h1 x * h2 x| + |h3 x|)) ^ r :=
          Real.rpow_le_rpow (abs_nonneg _) hbd (by linarith)
      _ = M ^ r * (|h1 x ^ 3| + |3 * h1 x * h2 x| + |h3 x|) ^ r :=
          Real.mul_rpow hM.le (by positivity)
      _ ≤ M ^ r * ((3 : ℝ) ^ r * (|h1 x ^ 3| ^ r + |3 * h1 x * h2 x| ^ r + |h3 x| ^ r)) :=
          mul_le_mul_of_nonneg_left (sum3_rpow_le hr (abs_nonneg _) (abs_nonneg _) (abs_nonneg _))
            (by positivity)
      _ = _ := by ring
  obtain ⟨hint, hle⟩ := integrable_rpow_of_dom hr ch ((i12.add hh3_int).const_mul _) hpt
  have hb1 : ∫ x, |h1 x ^ 3| ^ r ≤ B1r * ε ^ (3 * r - 1) * (1 + S) ^ (-((4 * r - 1) / 2)) :=
    hp1_le.trans (mul_le_mul_of_nonneg_left
      (rpow_one_add_le_of_le hS (by linarith)) (by positivity))
  have hb2 : ∫ x, |3 * h1 x * h2 x| ^ r ≤
      (3 : ℝ) ^ r * B1i ^ r * B2r * ε ^ (3 * r - 1) * (1 + S) ^ (-((4 * r - 1) / 2)) := by
    have hsc := rpow_prod_scale_le (c := 3) (B1 := B1i) (B2 := B2r) (r := r) (p := 1)
      (a := 2 * r - 1) (b := (3 * r - 1) / 2) (γ := (4 * r - 1) / 2)
      (by norm_num) hB1i hB2r hε hS (by linarith)
    rw [Real.rpow_one, show 1 * r + (2 * r - 1) = 3 * r - 1 by ring] at hsc
    exact (hm2_le.trans (mul_le_mul_of_nonneg_left hh2_le (by positivity))).trans hsc
  refine ⟨hint, hle.trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add i12 hh3_int, integral_add hp1_int hm2_int]
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hb1 hb2) hh3_le)
    (by positivity)).trans_eq (by ring)

private lemma faa4_Lr_bound {h g1 g2 g3 g4 h1 h2 h3 h4 : ℝ → ℝ}
    {M B1i B1_4r B2r B2_2r B3r B4r ε S r : ℝ}
    (hM : 0 < M) (hB1i : 0 < B1i) (hB1_4r : 0 < B1_4r) (hB2r : 0 < B2r) (hB2_2r : 0 < B2_2r)
    (hB3r : 0 < B3r) (hε : 0 < ε) (hS : 0 ≤ S) (hr : 1 ≤ r)
    (ch : Continuous h) (ch1 : Continuous h1) (ch2 : Continuous h2) (ch3 : Continuous h3)
    (hh1_inf : ∀ x, |h1 x| ≤ B1i * ε * (1 + S) ^ (-1 : ℝ))
    (hh1_int : Integrable (fun x ↦ |h1 x| ^ ((4 : ℕ) * r)))
    (hh1_le : ∫ x, |h1 x| ^ ((4 : ℕ) * r) ≤ B1_4r * ε ^ (4 * r - 1) * (1 + S) ^ (-(4 * r - 1)))
    (hh2_int : Integrable (fun x ↦ |h2 x| ^ r))
    (hh2_le : ∫ x, |h2 x| ^ r ≤ B2r * ε ^ (2 * r - 1) * (1 + S) ^ (-((3 * r - 1) / 2)))
    (hh2_2int : Integrable (fun x ↦ |h2 x| ^ ((2 : ℕ) * r)))
    (hh2_2le : ∫ x, |h2 x| ^ ((2 : ℕ) * r) ≤
      B2_2r * ε ^ (4 * r - 1) * (1 + S) ^ (-((6 * r - 1) / 2)))
    (hh3_int : Integrable (fun x ↦ |h3 x| ^ r))
    (hh3_le : ∫ x, |h3 x| ^ r ≤ B3r * ε ^ (3 * r - 1) * (1 + S) ^ (-((4 * r - 1) / 2)))
    (hh4_int : Integrable (fun x ↦ |h4 x| ^ r))
    (hh4_le : ∫ x, |h4 x| ^ r ≤ B4r * ε ^ (4 * r - 1) * (1 + S) ^ (-((5 * r - 1) / 2)))
    (heq : ∀ x, h x = g4 x * (h1 x) ^ 4 + 6 * g3 x * (h1 x) ^ 2 * h2 x +
      3 * g2 x * (h2 x) ^ 2 + 4 * g2 x * h1 x * h3 x + g1 x * h4 x)
    (hg1 : ∀ x, |g1 x| ≤ M) (hg2 : ∀ x, |g2 x| ≤ M) (hg3 : ∀ x, |g3 x| ≤ M)
    (hg4 : ∀ x, |g4 x| ≤ M) :
    Integrable (fun x ↦ |h x| ^ r) ∧
      ∫ x, |h x| ^ r ≤ ((5 : ℝ) ^ r * M ^ r * (B1_4r + (6 : ℝ) ^ r * (B1i ^ 2) ^ r * B2r +
        (3 : ℝ) ^ r * B2_2r + (4 : ℝ) ^ r * B1i ^ r * B3r + B4r)) *
        ε ^ (4 * r - 1) * (1 + S) ^ (-((5 * r - 1) / 2)) := by
  obtain ⟨ht1_int, ht1_le⟩ := integrable_rpow_pow_le (m := 4) hh1_int hh1_le
  obtain ⟨ht3_int, ht3_le⟩ := integrable_rpow_pow_le (m := 2) hh2_2int hh2_2le
  have h1sq : ∀ x, |h1 x| ^ 2 ≤ B1i ^ 2 * ε ^ (2 : ℝ) * (1 + S) ^ (-2 : ℝ) := fun x ↦ by
    simpa [Real.rpow_two] using
      rpow_nat_decay_le 2 hB1i.le hε hS (by norm_num : (2 : ℝ) ≤ (2 : ℕ)) (hh1_inf x)
  obtain ⟨hm2_int, hm2_le⟩ := integrable_rpow_mul_bdd (g := fun x ↦ 6 * h1 x ^ 2)
    (B := 6 * (B1i ^ 2 * ε ^ (2 : ℝ) * (1 + S) ^ (-2 : ℝ))) (by positivity) hr
    (continuous_const.mul (ch1.pow 2)) ch2 hh2_int fun x ↦ by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow]
      exact mul_le_mul_of_nonneg_left (h1sq x) (by norm_num)
  obtain ⟨hm3_int, hm3_le⟩ := integrable_rpow_of_le_mul
    (f := fun x ↦ 3 * h2 x ^ 2) (g := fun x ↦ h2 x ^ 2) (C := 3) (by norm_num) hr
    (continuous_const.mul (ch2.pow 2)) ht3_int fun x ↦ by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  obtain ⟨hm4_int, hm4_le⟩ := integrable_rpow_mul_bdd (g := fun x ↦ 4 * h1 x)
    (B := 4 * (B1i * ε * (1 + S) ^ (-1 : ℝ))) (by positivity) hr (continuous_const.mul ch1) ch3
    hh3_int fun x ↦ by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact mul_le_mul_of_nonneg_left (hh1_inf x) (by norm_num)
  have i12 : Integrable (fun x ↦ |h1 x ^ 4| ^ r + |6 * h1 x ^ 2 * h2 x| ^ r) := ht1_int.add hm2_int
  have i123 : Integrable (fun x ↦
      (|h1 x ^ 4| ^ r + |6 * h1 x ^ 2 * h2 x| ^ r) + |3 * h2 x ^ 2| ^ r) := i12.add hm3_int
  have i1234 : Integrable (fun x ↦
      ((|h1 x ^ 4| ^ r + |6 * h1 x ^ 2 * h2 x| ^ r) + |3 * h2 x ^ 2| ^ r) +
        |4 * h1 x * h3 x| ^ r) := i123.add hm4_int
  have hpt : ∀ x, |h x| ^ r ≤ (5 : ℝ) ^ r * M ^ r *
      ((((|h1 x ^ 4| ^ r + |6 * h1 x ^ 2 * h2 x| ^ r) + |3 * h2 x ^ 2| ^ r) +
        |4 * h1 x * h3 x| ^ r) + |h4 x| ^ r) := fun x ↦ by
    have hbd : |h x| ≤ M * (|h1 x ^ 4| + |6 * h1 x ^ 2 * h2 x| + |3 * h2 x ^ 2| +
        |4 * h1 x * h3 x| + |h4 x|) := by
      rw [heq x]
      have t2 : |6 * g3 x * h1 x ^ 2 * h2 x| ≤ M * |6 * h1 x ^ 2 * h2 x| := by
        rw [show 6 * g3 x * h1 x ^ 2 * h2 x = g3 x * (6 * h1 x ^ 2 * h2 x) by ring]
        exact abs_mul_le_mul_abs (hg3 x)
      have t3 : |3 * g2 x * h2 x ^ 2| ≤ M * |3 * h2 x ^ 2| := by
        rw [show 3 * g2 x * h2 x ^ 2 = g2 x * (3 * h2 x ^ 2) by ring]
        exact abs_mul_le_mul_abs (hg2 x)
      have t4 : |4 * g2 x * h1 x * h3 x| ≤ M * |4 * h1 x * h3 x| := by
        rw [show 4 * g2 x * h1 x * h3 x = g2 x * (4 * h1 x * h3 x) by ring]
        exact abs_mul_le_mul_abs (hg2 x)
      linarith [abs_add_le (g4 x * h1 x ^ 4 + 6 * g3 x * h1 x ^ 2 * h2 x +
        3 * g2 x * h2 x ^ 2 + 4 * g2 x * h1 x * h3 x) (g1 x * h4 x),
        abs_add_le (g4 x * h1 x ^ 4 + 6 * g3 x * h1 x ^ 2 * h2 x + 3 * g2 x * h2 x ^ 2)
          (4 * g2 x * h1 x * h3 x),
        abs_add_le (g4 x * h1 x ^ 4 + 6 * g3 x * h1 x ^ 2 * h2 x) (3 * g2 x * h2 x ^ 2),
        abs_add_le (g4 x * h1 x ^ 4) (6 * g3 x * h1 x ^ 2 * h2 x),
        abs_mul_le_mul_abs (a := h1 x ^ 4) (hg4 x), abs_mul_le_mul_abs (a := h4 x) (hg1 x)]
    calc |h x| ^ r ≤ (M * (|h1 x ^ 4| + |6 * h1 x ^ 2 * h2 x| + |3 * h2 x ^ 2| +
          |4 * h1 x * h3 x| + |h4 x|)) ^ r :=
          Real.rpow_le_rpow (abs_nonneg _) hbd (by linarith)
      _ = M ^ r * (|h1 x ^ 4| + |6 * h1 x ^ 2 * h2 x| + |3 * h2 x ^ 2| +
            |4 * h1 x * h3 x| + |h4 x|) ^ r := Real.mul_rpow hM.le (by positivity)
      _ ≤ M ^ r * ((5 : ℝ) ^ r * (|h1 x ^ 4| ^ r + |6 * h1 x ^ 2 * h2 x| ^ r +
            |3 * h2 x ^ 2| ^ r + |4 * h1 x * h3 x| ^ r + |h4 x| ^ r)) :=
          mul_le_mul_of_nonneg_left (sum5_rpow_le hr (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
            (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = _ := by ring
  obtain ⟨hint, hle⟩ := integrable_rpow_of_dom hr ch ((i1234.add hh4_int).const_mul _) hpt
  have hb1 : ∫ x, |h1 x ^ 4| ^ r ≤ B1_4r * ε ^ (4 * r - 1) * (1 + S) ^ (-((5 * r - 1) / 2)) :=
    ht1_le.trans (mul_le_mul_of_nonneg_left
      (rpow_one_add_le_of_le hS (by linarith)) (by positivity))
  have hb2 : ∫ x, |6 * h1 x ^ 2 * h2 x| ^ r ≤
      (6 : ℝ) ^ r * (B1i ^ 2) ^ r * B2r * ε ^ (4 * r - 1) * (1 + S) ^ (-((5 * r - 1) / 2)) := by
    have hsc := rpow_prod_scale_le (c := 6) (B1 := B1i ^ 2) (B2 := B2r) (r := r) (p := 2)
      (a := 2 * r - 1) (b := (3 * r - 1) / 2) (γ := (5 * r - 1) / 2)
      (by norm_num) (sq_pos_of_pos hB1i) hB2r hε hS (by linarith)
    rw [show 2 * r + (2 * r - 1) = 4 * r - 1 by ring] at hsc
    exact (hm2_le.trans (mul_le_mul_of_nonneg_left hh2_le (by positivity))).trans hsc
  have hb3 : ∫ x, |3 * h2 x ^ 2| ^ r ≤
      (3 : ℝ) ^ r * B2_2r * ε ^ (4 * r - 1) * (1 + S) ^ (-((5 * r - 1) / 2)) := by
    have h3 := ht3_le.trans (mul_le_mul_of_nonneg_left
      (rpow_one_add_le_of_le hS (a := (6 * r - 1) / 2) (b := (5 * r - 1) / 2) (by linarith))
      (by positivity))
    exact (hm3_le.trans (mul_le_mul_of_nonneg_left h3 (by positivity))).trans_eq (by ring)
  have hb4 : ∫ x, |4 * h1 x * h3 x| ^ r ≤
      (4 : ℝ) ^ r * B1i ^ r * B3r * ε ^ (4 * r - 1) * (1 + S) ^ (-((5 * r - 1) / 2)) := by
    have hsc := rpow_prod_scale_le (c := 4) (B1 := B1i) (B2 := B3r) (r := r) (p := 1)
      (a := 3 * r - 1) (b := (4 * r - 1) / 2) (γ := (5 * r - 1) / 2)
      (by norm_num) hB1i hB3r hε hS (by linarith)
    rw [Real.rpow_one, show 1 * r + (3 * r - 1) = 4 * r - 1 by ring] at hsc
    exact (hm4_le.trans (mul_le_mul_of_nonneg_left hh3_le (by positivity))).trans hsc
  refine ⟨hint, hle.trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add i1234 hh4_int, integral_add i123 hm4_int,
    integral_add i12 hm3_int, integral_add ht1_int hm2_int]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4) hh4_le)
    (by positivity)).trans_eq (by ring)

private lemma memLp_of_cont_int_rpow {g : ℝ → ℝ} {r : ℝ} (hr : 1 ≤ r) (hc : Continuous g)
    (hint : Integrable (fun x ↦ |g x| ^ r)) : MemLp g (ENNReal.ofReal r) volume := by
  have hrpos : 0 < r := by linarith
  rw [← integrable_norm_rpow_iff hc.aestronglyMeasurable (by simp [hrpos]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hrpos.le]
  simpa only [Real.norm_eq_abs] using hint

private lemma memLp_top_of_cont_abs_le {g : ℝ → ℝ} {B : ℝ} (hc : Continuous g)
    (hbd : ∀ x, |g x| ≤ B) : MemLp g ⊤ volume :=
  memLp_top_of_bound hc.aestronglyMeasurable B
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hbd x)

private lemma integrable_rpow_of_memLp {g : ℝ → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hg : MemLp g (ENNReal.ofReal r) volume) : Integrable (fun x ↦ |g x| ^ r) := by
  have hrpos : 0 < r := by linarith
  have h := (integrable_norm_rpow_iff hg.aestronglyMeasurable (by simp [hrpos])
    ENNReal.ofReal_ne_top).mpr hg
  rw [ENNReal.toReal_ofReal hrpos.le] at h
  simpa only [Real.norm_eq_abs] using h

private lemma burgers_deriv1_Lr_scale {wMinus wPlus ε t : ℝ} (hε : 0 < ε) (hw : wMinus < wPlus)
    (ht : 0 ≤ t) (m : ℕ) (hm : 1 ≤ m) {r : ℝ} (hr : 1 ≤ r) :
    Integrable (fun x ↦ |deriv (smoothBurgersRarefaction 1 ε wMinus wPlus t) x| ^ ((m : ℝ) * r)) ∧
    ∃ B > 0, ∀ {ε' t' : ℝ}, 0 < ε' → 0 ≤ t' →
      ∫ x, |deriv (smoothBurgersRarefaction 1 ε' wMinus wPlus t') x| ^ ((m : ℝ) * r) ≤
        B * ε' ^ ((m : ℝ) * r - 1) *
          (1 + ε' * ((wPlus - wMinus) / 2) * t') ^ (-((m : ℝ) * r - 1)) := by
  have hmr : 1 ≤ (m : ℝ) * r := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  obtain ⟨C1, hC1, hw1⟩ := exists_integral_rpow_deriv_smoothBurgersRarefaction_x_le (q := 1)
    (by norm_num) hmr
  have hlam : 0 < (wPlus - wMinus) / 2 := by linarith
  refine ⟨integrable_rpow_of_memLp hmr
    (memLp_deriv_smoothBurgersRarefaction_x (q := 1) (by norm_num) hε hw ht hmr),
    C1 * ((wPlus - wMinus) / 2) ^ ((m : ℝ) * r), by positivity, fun hε' ht' ↦
      (hw1 hε' hw ht').trans_eq (by ring)⟩

/-! ### 3. Scale-invariant $L^\infty$ decay bounds -/

/-- Universal scale-invariant $L^\infty$ decay bound for `∂_x U^r(t, ·)`. -/
theorem exists_abs_deriv_smoothConvexRarefaction_x_le {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t → ∀ x : ℝ,
      |deriv (smoothConvexRarefaction f uMinus uPlus ε t) x| ≤
        C * ε * (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-1 : ℝ) := by
  have hw := hf.deriv_lt_deriv hu
  have hlam : 0 < (deriv f uPlus - deriv f uMinus) / 2 := by linarith
  obtain ⟨M, hM, hΨ⟩ := exists_abs_convexFluxSpeedInvDeriv_le hf hu.le
  obtain ⟨C1, hC1, hw1⟩ := exists_abs_deriv_smoothBurgersRarefaction_x_le (q := 1) (by norm_num)
  refine ⟨M * C1 * ((deriv f uPlus - deriv f uMinus) / 2), by positivity, fun {ε t} hε ht x ↦ ?_⟩
  rw [deriv_smoothConvexRarefaction_x hf hu hε ht x, abs_mul]
  exact (mul_le_mul (hΨ _).1 (hw1 hε hw ht x) (abs_nonneg _) hM.le).trans_eq (by ring)

/-- Universal scale-invariant $L^\infty$ decay bound for `∂_t U^r(t, ·)` (`t > 0`). -/
theorem exists_abs_deriv_smoothConvexRarefaction_t_le {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 < t → ∀ x : ℝ,
      |deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s x) t| ≤
        C * ε * (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-1 : ℝ) := by
  obtain ⟨M1, hM1, hf1⟩ := hf.exists_abs_iteratedDeriv_le hu.le (k := 1) (by omega)
  obtain ⟨C1, hC1, hu1⟩ := exists_abs_deriv_smoothConvexRarefaction_x_le hf hu
  refine ⟨M1 * C1, by positivity, fun {ε t} hε ht x ↦ ?_⟩
  rw [(hasDerivAt_smoothConvexRarefaction_t hf hu hε ht x).deriv, abs_mul, abs_neg]
  have hmem := smoothConvexRarefaction_mem_Ioo hf hu hε (t := t) x
  have hbd : |deriv f (smoothConvexRarefaction f uMinus uPlus ε t x)| ≤ M1 := by
    simpa only [iteratedDeriv_one] using hf1 _ ⟨hmem.1.le, hmem.2.le⟩
  exact (mul_le_mul hbd (hu1 hε ht.le x) (abs_nonneg _) hM1.le).trans_eq (by ring)

private lemma exists_burgers_Linfty_q1 {wMinus wPlus : ℝ} (hw : wMinus < wPlus) :
    ∃ B1 B2 B3 B4 : ℝ, 0 < B1 ∧ 0 < B2 ∧ 0 < B3 ∧ 0 < B4 ∧ ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t → ∀ x : ℝ,
      |deriv (smoothBurgersRarefaction 1 ε wMinus wPlus t) x| ≤
        B1 * ε * (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-1 : ℝ) ∧
      |iteratedDeriv 2 (smoothBurgersRarefaction 1 ε wMinus wPlus t) x| ≤
        B2 * ε ^ 2 * (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-(3 / 2 : ℝ)) ∧
      |iteratedDeriv 3 (smoothBurgersRarefaction 1 ε wMinus wPlus t) x| ≤
        B3 * ε ^ 3 * (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-2 : ℝ) ∧
      |iteratedDeriv 4 (smoothBurgersRarefaction 1 ε wMinus wPlus t) x| ≤
        B4 * ε ^ 4 * (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-(5 / 2 : ℝ)) := by
  have hlam : 0 < (wPlus - wMinus) / 2 := by linarith
  obtain ⟨C1, hC1, hw1⟩ := exists_abs_deriv_smoothBurgersRarefaction_x_le (q := 1) (by norm_num)
  obtain ⟨C2, hC2, hw2⟩ :=
    exists_abs_iteratedDeriv_two_smoothBurgersRarefaction_le (q := 1) (by norm_num)
  obtain ⟨C3, hC3, hw3⟩ :=
    exists_abs_iteratedDeriv_three_smoothBurgersRarefaction_le (q := 1) (by norm_num)
  obtain ⟨C4, hC4, hw4⟩ :=
    exists_abs_iteratedDeriv_four_smoothBurgersRarefaction_le (q := 1) (by norm_num)
  refine ⟨C1 * ((wPlus - wMinus) / 2), C2 * ((wPlus - wMinus) / 2), C3 * ((wPlus - wMinus) / 2),
    C4 * ((wPlus - wMinus) / 2), by positivity, by positivity, by positivity, by positivity,
    fun {ε t} hε ht x ↦ ⟨(hw1 hε hw ht x).trans_eq (by ring), ?_, ?_, ?_⟩⟩
  · have h := hw2 hε hw ht x
    rw [show -(1 + 1 / (2 * (1 : ℝ))) = -(3 / 2 : ℝ) by norm_num] at h
    exact h.trans_eq (by ring)
  · have h := hw3 hε hw ht x
    rw [show -(1 + 1 / (1 : ℝ)) = (-2 : ℝ) by norm_num] at h
    exact h.trans_eq (by ring)
  · have h := hw4 hε hw ht x
    rw [show -(1 + 3 / (2 * (1 : ℝ))) = -(5 / 2 : ℝ) by norm_num] at h
    exact h.trans_eq (by ring)

/-- Universal scale-invariant $L^\infty$ decay bound for `∂_x^2 U^r(t, ·)`. -/
theorem exists_abs_iteratedDeriv_two_smoothConvexRarefaction_le {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t → ∀ x : ℝ,
      |iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) x| ≤
        C * ε ^ 2 * (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-(3 / 2 : ℝ)) := by
  have hlam : 0 < (deriv f uPlus - deriv f uMinus) / 2 := by linarith [hf.deriv_lt_deriv hu]
  obtain ⟨M, hM, hΨ⟩ := exists_abs_convexFluxSpeedInvDeriv_le hf hu.le
  obtain ⟨B1, B2, _, _, hB1, hB2, _, _, hbw⟩ := exists_burgers_Linfty_q1 (hf.deriv_lt_deriv hu)
  exact ⟨M * B1 ^ 2 + M * B2, by positivity, fun {ε t} hε ht x ↦
    faa2_abs_bound hM.le hB1.le hε (by positivity)
      (iteratedDeriv_two_smoothConvexRarefaction hf hu hε ht x) (hΨ _).1 (hΨ _).2.1
      (hbw hε ht x).1 (hbw hε ht x).2.1⟩

/-- Universal scale-invariant $L^\infty$ decay bound for `∂_x^3 U^r(t, ·)`. -/
theorem exists_abs_iteratedDeriv_three_smoothConvexRarefaction_le {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t → ∀ x : ℝ,
      |iteratedDeriv 3 (smoothConvexRarefaction f uMinus uPlus ε t) x| ≤
        C * ε ^ 3 * (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-2 : ℝ) := by
  have hlam : 0 < (deriv f uPlus - deriv f uMinus) / 2 := by linarith [hf.deriv_lt_deriv hu]
  obtain ⟨M, hM, hΨ⟩ := exists_abs_convexFluxSpeedInvDeriv_le hf hu.le
  obtain ⟨B1, B2, B3, _, hB1, hB2, hB3, _, hbw⟩ := exists_burgers_Linfty_q1 (hf.deriv_lt_deriv hu)
  exact ⟨M * B1 ^ 3 + 3 * M * B1 * B2 + M * B3, by positivity, fun {ε t} hε ht x ↦
    faa3_abs_bound hM.le hB1.le hB2.le hε (by positivity)
      (iteratedDeriv_three_smoothConvexRarefaction hf hu hε ht x) (hΨ _).1 (hΨ _).2.1
      (hΨ _).2.2.1 (hbw hε ht x).1 (hbw hε ht x).2.1 (hbw hε ht x).2.2.1⟩

/-- Universal scale-invariant $L^\infty$ decay bound for `∂_x^4 U^r(t, ·)`. -/
theorem exists_abs_iteratedDeriv_four_smoothConvexRarefaction_le {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t → ∀ x : ℝ,
      |iteratedDeriv 4 (smoothConvexRarefaction f uMinus uPlus ε t) x| ≤
        C * ε ^ 4 * (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-(5 / 2 : ℝ)) := by
  have hlam : 0 < (deriv f uPlus - deriv f uMinus) / 2 := by linarith [hf.deriv_lt_deriv hu]
  obtain ⟨M, hM, hΨ⟩ := exists_abs_convexFluxSpeedInvDeriv_le hf hu.le
  obtain ⟨B1, B2, B3, B4, hB1, hB2, hB3, hB4, hbw⟩ :=
    exists_burgers_Linfty_q1 (hf.deriv_lt_deriv hu)
  exact ⟨M * B1 ^ 4 + 6 * M * B1 ^ 2 * B2 + 3 * M * B2 ^ 2 + 4 * M * B1 * B3 + M * B4,
    by positivity, fun {ε t} hε ht x ↦
      faa4_abs_bound hM.le hB1.le hB2.le hB3.le hε (by positivity)
        (iteratedDeriv_four_smoothConvexRarefaction hf hu hε ht x)
        (hΨ _).1 (hΨ _).2.1 (hΨ _).2.2.1 (hΨ _).2.2.2
        (hbw hε ht x).1 (hbw hε ht x).2.1 (hbw hε ht x).2.2.1 (hbw hε ht x).2.2.2⟩

private lemma exists_abs_flux_derivs_le {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) :
    ∃ M > 0, ∀ {ε t : ℝ}, 0 < ε → ∀ x : ℝ,
      |deriv f (smoothConvexRarefaction f uMinus uPlus ε t x)| ≤ M ∧
      |iteratedDeriv 2 f (smoothConvexRarefaction f uMinus uPlus ε t x)| ≤ M ∧
      |iteratedDeriv 3 f (smoothConvexRarefaction f uMinus uPlus ε t x)| ≤ M ∧
      |iteratedDeriv 4 f (smoothConvexRarefaction f uMinus uPlus ε t x)| ≤ M := by
  obtain ⟨M1, hM1, hf1⟩ := hf.exists_abs_iteratedDeriv_le hu.le (k := 1) (by omega)
  obtain ⟨M2, _, hf2⟩ := hf.exists_abs_iteratedDeriv_le hu.le (k := 2) (by omega)
  obtain ⟨M3, _, hf3⟩ := hf.exists_abs_iteratedDeriv_le hu.le (k := 3) (by omega)
  obtain ⟨M4, _, hf4⟩ := hf.exists_abs_iteratedDeriv_le hu.le (k := 4) (by omega)
  refine ⟨max (max M1 M2) (max M3 M4),
    lt_of_lt_of_le hM1 ((le_max_left _ _).trans (le_max_left _ _)), fun {ε t} hε x ↦ ?_⟩
  have hm := smoothConvexRarefaction_mem_Ioo hf hu hε (t := t) x
  have hIcc : smoothConvexRarefaction f uMinus uPlus ε t x ∈ Icc uMinus uPlus := ⟨hm.1.le, hm.2.le⟩
  refine ⟨?_, (hf2 _ hIcc).trans ((le_max_right _ _).trans (le_max_left _ _)),
    (hf3 _ hIcc).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hf4 _ hIcc).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  simpa only [iteratedDeriv_one] using
    (hf1 _ hIcc).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- Universal scale-invariant $L^\infty$ decay bound for `∂_x (∂_t U^r)(t, ·)` (`t > 0`). -/
theorem exists_abs_deriv_timeDeriv_smoothConvexRarefaction_le {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 < t → ∀ x : ℝ,
      |deriv (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ≤
        C * ε ^ 2 * (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-(3 / 2 : ℝ)) := by
  have hlam : 0 < (deriv f uPlus - deriv f uMinus) / 2 := by linarith [hf.deriv_lt_deriv hu]
  obtain ⟨M, hM, hF⟩ := exists_abs_flux_derivs_le hf hu
  obtain ⟨C1, hC1, hu1⟩ := exists_abs_deriv_smoothConvexRarefaction_x_le hf hu
  obtain ⟨C2, hC2, hu2⟩ := exists_abs_iteratedDeriv_two_smoothConvexRarefaction_le hf hu
  refine ⟨M * C1 ^ 2 + M * C2, by positivity, fun {ε t} hε ht x ↦ ?_⟩
  exact faa2_abs_bound (g1 := -deriv f (smoothConvexRarefaction f uMinus uPlus ε t x))
    (g2 := -iteratedDeriv 2 f (smoothConvexRarefaction f uMinus uPlus ε t x))
    hM.le hC1.le hε (by positivity)
    (by rw [deriv_timeDeriv_smoothConvexRarefaction hf hu hε ht x]; ring)
    (by rw [abs_neg]; exact (hF hε x).1) (by rw [abs_neg]; exact (hF hε x).2.1)
    (hu1 hε ht.le x) (hu2 hε ht.le x)

/-- Universal scale-invariant $L^\infty$ decay bound for `∂_x^2 (∂_t U^r)(t, ·)` (`t > 0`). -/
theorem exists_abs_iteratedDeriv_two_timeDeriv_smoothConvexRarefaction_le {f : ℝ → ℝ}
    {uMinus uPlus : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 < t → ∀ x : ℝ,
      |iteratedDeriv 2 (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ≤
        C * ε ^ 3 * (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-2 : ℝ) := by
  have hlam : 0 < (deriv f uPlus - deriv f uMinus) / 2 := by linarith [hf.deriv_lt_deriv hu]
  obtain ⟨M, hM, hF⟩ := exists_abs_flux_derivs_le hf hu
  obtain ⟨C1, hC1, hu1⟩ := exists_abs_deriv_smoothConvexRarefaction_x_le hf hu
  obtain ⟨C2, hC2, hu2⟩ := exists_abs_iteratedDeriv_two_smoothConvexRarefaction_le hf hu
  obtain ⟨C3, hC3, hu3⟩ := exists_abs_iteratedDeriv_three_smoothConvexRarefaction_le hf hu
  refine ⟨M * C1 ^ 3 + 3 * M * C1 * C2 + M * C3, by positivity, fun {ε t} hε ht x ↦ ?_⟩
  exact faa3_abs_bound (g1 := -deriv f (smoothConvexRarefaction f uMinus uPlus ε t x))
    (g2 := -iteratedDeriv 2 f (smoothConvexRarefaction f uMinus uPlus ε t x))
    (g3 := -iteratedDeriv 3 f (smoothConvexRarefaction f uMinus uPlus ε t x))
    hM.le hC1.le hC2.le hε (by positivity)
    (by rw [iteratedDeriv_two_timeDeriv_smoothConvexRarefaction hf hu hε ht x]; ring)
    (by rw [abs_neg]; exact (hF hε x).1) (by rw [abs_neg]; exact (hF hε x).2.1)
    (by rw [abs_neg]; exact (hF hε x).2.2.1)
    (hu1 hε ht.le x) (hu2 hε ht.le x) (hu3 hε ht.le x)

/-- Universal scale-invariant $L^\infty$ decay bound for `∂_x^3 (∂_t U^r)(t, ·)` (`t > 0`). -/
theorem exists_abs_iteratedDeriv_three_timeDeriv_smoothConvexRarefaction_le {f : ℝ → ℝ}
    {uMinus uPlus : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 < t → ∀ x : ℝ,
      |iteratedDeriv 3 (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ≤
        C * ε ^ 4 * (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-(5 / 2 : ℝ)) := by
  have hlam : 0 < (deriv f uPlus - deriv f uMinus) / 2 := by linarith [hf.deriv_lt_deriv hu]
  obtain ⟨M, hM, hF⟩ := exists_abs_flux_derivs_le hf hu
  obtain ⟨C1, hC1, hu1⟩ := exists_abs_deriv_smoothConvexRarefaction_x_le hf hu
  obtain ⟨C2, hC2, hu2⟩ := exists_abs_iteratedDeriv_two_smoothConvexRarefaction_le hf hu
  obtain ⟨C3, hC3, hu3⟩ := exists_abs_iteratedDeriv_three_smoothConvexRarefaction_le hf hu
  obtain ⟨C4, hC4, hu4⟩ := exists_abs_iteratedDeriv_four_smoothConvexRarefaction_le hf hu
  refine ⟨M * C1 ^ 4 + 6 * M * C1 ^ 2 * C2 + 3 * M * C2 ^ 2 + 4 * M * C1 * C3 + M * C4,
    by positivity, fun {ε t} hε ht x ↦ ?_⟩
  exact faa4_abs_bound (g1 := -deriv f (smoothConvexRarefaction f uMinus uPlus ε t x))
    (g2 := -iteratedDeriv 2 f (smoothConvexRarefaction f uMinus uPlus ε t x))
    (g3 := -iteratedDeriv 3 f (smoothConvexRarefaction f uMinus uPlus ε t x))
    (g4 := -iteratedDeriv 4 f (smoothConvexRarefaction f uMinus uPlus ε t x))
    hM.le hC1.le hC2.le hC3.le hε (by positivity)
    (by rw [iteratedDeriv_three_timeDeriv_smoothConvexRarefaction hf hu hε ht x]; ring)
    (by rw [abs_neg]; exact (hF hε x).1) (by rw [abs_neg]; exact (hF hε x).2.1)
    (by rw [abs_neg]; exact (hF hε x).2.2.1) (by rw [abs_neg]; exact (hF hε x).2.2.2)
    (hu1 hε ht.le x) (hu2 hε ht.le x) (hu3 hε ht.le x) (hu4 hε ht.le x)

/-! ### 4. Scale-invariant $L^r$ ($1 \le r < \infty$) decay bounds and `MemLp` -/

private lemma exists_Lr_deriv_x_spec {f : ℝ → ℝ} {uMinus uPlus r : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      Integrable (fun x : ℝ ↦ |deriv (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r) ∧
      ∫ x : ℝ, |deriv (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r ≤
        C * ε ^ (r - 1) * (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-(r - 1)) := by
  have hw := hf.deriv_lt_deriv hu
  have hlam : 0 < (deriv f uPlus - deriv f uMinus) / 2 := by linarith
  obtain ⟨M, hM, hΨ⟩ := exists_abs_convexFluxSpeedInvDeriv_le hf hu.le
  obtain ⟨C1, hC1, hw1⟩ := exists_integral_rpow_deriv_smoothBurgersRarefaction_x_le (q := 1)
    (by norm_num) hr
  refine ⟨M ^ r * C1 * ((deriv f uPlus - deriv f uMinus) / 2) ^ r, by positivity,
    fun {ε t} hε ht ↦ ?_⟩
  obtain ⟨hint_u, hle_u⟩ := integrable_rpow_of_le_mul hM.le hr
    ((contDiff_smoothConvexRarefaction hf hu hε ht).continuous_deriv (by norm_num))
    (integrable_rpow_of_memLp hr
      (memLp_deriv_smoothBurgersRarefaction_x (q := 1) (by norm_num) hε hw ht hr)) fun x ↦ by
      rw [deriv_smoothConvexRarefaction_x hf hu hε ht x, abs_mul]
      exact mul_le_mul_of_nonneg_right (hΨ _).1 (abs_nonneg _)
  exact ⟨hint_u, (hle_u.trans (mul_le_mul_of_nonneg_left (hw1 hε hw ht) (by positivity))).trans_eq
    (by ring)⟩

/-- Universal scale-invariant $L^r$ ($1 \le r < \infty$) decay bound for `∂_x U^r(t, ·)`. -/
theorem exists_integral_rpow_deriv_smoothConvexRarefaction_x_le {f : ℝ → ℝ} {uMinus uPlus r : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      ∫ x : ℝ, |deriv (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r ≤
        C * ε ^ (r - 1) * (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-(r - 1)) :=
  let ⟨C, hC, h⟩ := exists_Lr_deriv_x_spec hf hu hr; ⟨C, hC, fun hε ht ↦ (h hε ht).2⟩

/-- `MemLp` membership of `∂_x U^r(t, ·)` in $L^r(\mathbb{R})$ for $1 \le r < \infty$. -/
theorem memLp_deriv_smoothConvexRarefaction_x {f : ℝ → ℝ} {uMinus uPlus ε t r : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t)
    (hr : 1 ≤ r) :
    MemLp (deriv (smoothConvexRarefaction f uMinus uPlus ε t)) (ENNReal.ofReal r) volume :=
  let ⟨_, _, h⟩ := exists_Lr_deriv_x_spec hf hu hr
  memLp_of_cont_int_rpow hr
    ((contDiff_smoothConvexRarefaction hf hu hε ht).continuous_deriv (by norm_num)) (h hε ht).1

/-- `MemLp` membership of `∂_x U^r(t, ·)` in $L^\infty(\mathbb{R})$. -/
theorem memLp_top_deriv_smoothConvexRarefaction_x {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t) :
    MemLp (deriv (smoothConvexRarefaction f uMinus uPlus ε t)) ⊤ volume :=
  let ⟨_, _, hbd⟩ := exists_abs_deriv_smoothConvexRarefaction_x_le hf hu
  memLp_top_of_cont_abs_le
    ((contDiff_smoothConvexRarefaction hf hu hε ht).continuous_deriv (by norm_num)) (hbd hε ht)

private lemma exists_Lr_deriv_t_spec {f : ℝ → ℝ} {uMinus uPlus r : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 < t →
      Integrable
        (fun x : ℝ ↦ |deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s x) t| ^ r) ∧
      ∫ x : ℝ, |deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s x) t| ^ r ≤
        C * ε ^ (r - 1) * (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-(r - 1)) := by
  obtain ⟨M, hM, hF⟩ := exists_abs_flux_derivs_le hf hu
  obtain ⟨C1, hC1, hu1⟩ := exists_Lr_deriv_x_spec hf hu hr
  refine ⟨M ^ r * C1, by positivity, fun {ε t} hε ht ↦ ?_⟩
  have hc := continuous_iteratedDeriv_timeDeriv_smoothConvexRarefaction hf hu hε ht (k := 0)
    (by omega)
  rw [iteratedDeriv_zero] at hc
  obtain ⟨hint, hle⟩ := integrable_rpow_of_le_mul hM.le hr hc (hu1 hε ht.le).1 fun x ↦ by
    rw [(hasDerivAt_smoothConvexRarefaction_t hf hu hε ht x).deriv, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right (hF hε x).1 (abs_nonneg _)
  exact ⟨hint, (hle.trans (mul_le_mul_of_nonneg_left (hu1 hε ht.le).2 (by positivity))).trans_eq
    (by ring)⟩

/-- Universal scale-invariant $L^r$ ($1 \le r < \infty$) decay bound for `∂_t U^r(t, ·)`
(`t > 0`). -/
theorem exists_integral_rpow_deriv_smoothConvexRarefaction_t_le {f : ℝ → ℝ} {uMinus uPlus r : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 < t →
      ∫ x : ℝ, |deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s x) t| ^ r ≤
        C * ε ^ (r - 1) * (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-(r - 1)) :=
  let ⟨C, hC, h⟩ := exists_Lr_deriv_t_spec hf hu hr; ⟨C, hC, fun hε ht ↦ (h hε ht).2⟩

/-- `MemLp` membership of `∂_t U^r(t, ·)` (`t > 0`) in $L^r(\mathbb{R})$ for $1 \le r < \infty$. -/
theorem memLp_deriv_smoothConvexRarefaction_t {f : ℝ → ℝ} {uMinus uPlus ε t r : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 < t)
    (hr : 1 ≤ r) :
    MemLp (fun x ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s x) t)
      (ENNReal.ofReal r) volume := by
  obtain ⟨_, _, h⟩ := exists_Lr_deriv_t_spec hf hu hr
  have hc := continuous_iteratedDeriv_timeDeriv_smoothConvexRarefaction hf hu hε ht (k := 0)
    (by omega)
  rw [iteratedDeriv_zero] at hc; exact memLp_of_cont_int_rpow hr hc (h hε ht).1

/-- `MemLp` membership of `∂_t U^r(t, ·)` (`t > 0`) in $L^\infty(\mathbb{R})$. -/
theorem memLp_top_deriv_smoothConvexRarefaction_t {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 < t) :
    MemLp (fun x ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s x) t) ⊤ volume := by
  obtain ⟨_, _, hbd⟩ := exists_abs_deriv_smoothConvexRarefaction_t_le hf hu
  have hc := continuous_iteratedDeriv_timeDeriv_smoothConvexRarefaction hf hu hε ht (k := 0)
    (by omega)
  rw [iteratedDeriv_zero] at hc; exact memLp_top_of_cont_abs_le hc (hbd hε ht)

private lemma burgers_Lr_q1_derivs {wMinus wPlus r : ℝ} (hw : wMinus < wPlus) (hr : 1 ≤ r) :
    ∃ B2 B3 B4 : ℝ, 0 < B2 ∧ 0 < B3 ∧ 0 < B4 ∧ ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      (Integrable (fun x ↦ |iteratedDeriv 2 (smoothBurgersRarefaction 1 ε wMinus wPlus t) x| ^ r) ∧
        ∫ x, |iteratedDeriv 2 (smoothBurgersRarefaction 1 ε wMinus wPlus t) x| ^ r ≤
          B2 * ε ^ (2 * r - 1) *
            (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-((3 * r - 1) / 2))) ∧
      (Integrable (fun x ↦ |iteratedDeriv 3 (smoothBurgersRarefaction 1 ε wMinus wPlus t) x| ^ r) ∧
        ∫ x, |iteratedDeriv 3 (smoothBurgersRarefaction 1 ε wMinus wPlus t) x| ^ r ≤
          B3 * ε ^ (3 * r - 1) *
            (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-((4 * r - 1) / 2))) ∧
      (Integrable (fun x ↦ |iteratedDeriv 4 (smoothBurgersRarefaction 1 ε wMinus wPlus t) x| ^ r) ∧
        ∫ x, |iteratedDeriv 4 (smoothBurgersRarefaction 1 ε wMinus wPlus t) x| ^ r ≤
          B4 * ε ^ (4 * r - 1) *
            (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-((5 * r - 1) / 2))) := by
  let lam := (wPlus - wMinus) / 2
  have hlam : 0 < lam := by dsimp [lam]; linarith
  obtain ⟨C2, hC2, hw2⟩ := exists_integral_rpow_iteratedDeriv_two_smoothBurgersRarefaction_le
    (q := 1) (by norm_num) hr
  obtain ⟨C3, hC3, hw3⟩ := exists_integral_rpow_iteratedDeriv_three_smoothBurgersRarefaction_le
    (q := 1) (by norm_num) hr
  obtain ⟨C4, hC4, hw4⟩ := exists_integral_rpow_iteratedDeriv_four_smoothBurgersRarefaction_le
    (q := 1) (by norm_num) hr
  refine ⟨C2 * lam ^ r, C3 * lam ^ r, C4 * lam ^ r, by positivity, by positivity, by positivity,
    fun {ε t} hε ht ↦ ⟨⟨integrable_rpow_of_memLp hr
      (memLp_iteratedDeriv_two_smoothBurgersRarefaction (q := 1) (by norm_num) hε hw ht hr), ?_⟩,
      ⟨integrable_rpow_of_memLp hr
      (memLp_iteratedDeriv_three_smoothBurgersRarefaction (q := 1) (by norm_num) hε hw ht hr), ?_⟩,
      ⟨integrable_rpow_of_memLp hr
      (memLp_iteratedDeriv_four_smoothBurgersRarefaction (q := 1) (by norm_num) hε hw ht hr), ?_⟩⟩⟩
  · have h := hw2 hε hw ht
    rw [show -(r + (r - 1) / (2 * (1 : ℝ))) = -((3 * r - 1) / 2) by ring] at h
    exact h.trans_eq (by dsimp [lam]; ring)
  · have h := hw3 hε hw ht
    rw [show -(r + (2 * r - 1) / (2 * (1 : ℝ))) = -((4 * r - 1) / 2) by ring] at h
    exact h.trans_eq (by dsimp [lam]; ring)
  · have h := hw4 hε hw ht
    rw [show -(r + (3 * r - 1) / (2 * (1 : ℝ))) = -((5 * r - 1) / 2) by ring] at h
    exact h.trans_eq (by dsimp [lam]; ring)

private lemma exists_Lr_iteratedDeriv_two_spec {f : ℝ → ℝ} {uMinus uPlus r : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      Integrable
        (fun x : ℝ ↦ |iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r) ∧
      ∫ x : ℝ, |iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r ≤
        C * ε ^ (2 * r - 1) *
          (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-((3 * r - 1) / 2)) := by
  have hw := hf.deriv_lt_deriv hu
  have hlam : 0 < (deriv f uPlus - deriv f uMinus) / 2 := by linarith
  obtain ⟨M, hM, hΨ⟩ := exists_abs_convexFluxSpeedInvDeriv_le hf hu.le
  obtain ⟨_, C1, hC1, hw1⟩ := burgers_deriv1_Lr_scale zero_lt_one hw le_rfl 2 (by omega) hr
  obtain ⟨B2, _, _, hB2, _, _, hbw⟩ := burgers_Lr_q1_derivs hw hr
  refine ⟨(2 : ℝ) ^ r * M ^ r * (C1 + B2), by positivity, fun {ε t} hε ht ↦
    faa2_Lr_bound hM hC1 hε (by positivity) hr
      ((contDiff_smoothConvexRarefaction hf hu hε ht).continuous_iteratedDeriv 2 (by norm_num))
      (burgers_deriv1_Lr_scale hε hw ht 2 (by omega) hr).1
      (by simpa [Nat.cast_ofNat] using hw1 hε ht) (hbw hε ht).1.1 (hbw hε ht).1.2
      (iteratedDeriv_two_smoothConvexRarefaction hf hu hε ht)
      (fun _ ↦ (hΨ _).1) (fun _ ↦ (hΨ _).2.1)⟩

/-- Universal scale-invariant $L^r$ ($1 \le r < \infty$) decay bound for `∂_x^2 U^r(t, ·)`. -/
theorem exists_integral_rpow_iteratedDeriv_two_smoothConvexRarefaction_le {f : ℝ → ℝ}
    {uMinus uPlus r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      ∫ x : ℝ, |iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r ≤
        C * ε ^ (2 * r - 1) *
          (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-((3 * r - 1) / 2)) :=
  let ⟨C, hC, h⟩ := exists_Lr_iteratedDeriv_two_spec hf hu hr; ⟨C, hC, fun hε ht ↦ (h hε ht).2⟩

/-- `MemLp` membership of `∂_x^2 U^r(t, ·)` in $L^r(\mathbb{R})$ for $1 \le r < \infty$. -/
theorem memLp_iteratedDeriv_two_smoothConvexRarefaction {f : ℝ → ℝ} {uMinus uPlus ε t r : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t)
    (hr : 1 ≤ r) :
    MemLp (iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t)) (ENNReal.ofReal r)
      volume :=
  let ⟨_, _, h⟩ := exists_Lr_iteratedDeriv_two_spec hf hu hr
  memLp_of_cont_int_rpow hr
    ((contDiff_smoothConvexRarefaction hf hu hε ht).continuous_iteratedDeriv 2 (by norm_num))
    (h hε ht).1

/-- `MemLp` membership of `∂_x^2 U^r(t, ·)` in $L^\infty(\mathbb{R})$. -/
theorem memLp_top_iteratedDeriv_two_smoothConvexRarefaction {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t) :
    MemLp (iteratedDeriv 2 (smoothConvexRarefaction f uMinus uPlus ε t)) ⊤ volume :=
  let ⟨_, _, hbd⟩ := exists_abs_iteratedDeriv_two_smoothConvexRarefaction_le hf hu
  memLp_top_of_cont_abs_le
    ((contDiff_smoothConvexRarefaction hf hu hε ht).continuous_iteratedDeriv 2 (by norm_num))
    (hbd hε ht)

private lemma exists_Lr_iteratedDeriv_three_spec {f : ℝ → ℝ} {uMinus uPlus r : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      Integrable
        (fun x : ℝ ↦ |iteratedDeriv 3 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r) ∧
      ∫ x : ℝ, |iteratedDeriv 3 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r ≤
        C * ε ^ (3 * r - 1) *
          (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-((4 * r - 1) / 2)) := by
  have hw := hf.deriv_lt_deriv hu
  have hlam : 0 < (deriv f uPlus - deriv f uMinus) / 2 := by linarith
  obtain ⟨M, hM, hΨ⟩ := exists_abs_convexFluxSpeedInvDeriv_le hf hu.le
  obtain ⟨B1i, _, _, _, hB1i, _, _, _, hbi⟩ := exists_burgers_Linfty_q1 hw
  obtain ⟨_, C1r, hC1r, hw1r⟩ := burgers_deriv1_Lr_scale zero_lt_one hw le_rfl 3 (by omega) hr
  obtain ⟨B2r, B3r, _, hB2r, hB3r, _, hbw⟩ := burgers_Lr_q1_derivs hw hr
  refine ⟨(3 : ℝ) ^ r * M ^ r * (C1r + (3 : ℝ) ^ r * B1i ^ r * B2r + B3r),
    by positivity, fun {ε t} hε ht ↦ ?_⟩
  have hcd := contDiff_smoothBurgersRarefaction (q := 1) (by norm_num) hε hw ht
  exact faa3_Lr_bound hM hB1i hC1r hB2r hε (by positivity) hr
    ((contDiff_smoothConvexRarefaction hf hu hε ht).continuous_iteratedDeriv 3 (by norm_num))
    (hcd.continuous_deriv (by simp)) (hcd.continuous_iteratedDeriv 2 (by simp))
    (fun x ↦ (hbi hε ht x).1) (burgers_deriv1_Lr_scale hε hw ht 3 (by omega) hr).1
    (by simpa [Nat.cast_ofNat] using hw1r hε ht)
    (hbw hε ht).1.1 (hbw hε ht).1.2 (hbw hε ht).2.1.1 (hbw hε ht).2.1.2
    (iteratedDeriv_three_smoothConvexRarefaction hf hu hε ht)
    (fun _ ↦ (hΨ _).1) (fun _ ↦ (hΨ _).2.1) (fun _ ↦ (hΨ _).2.2.1)

/-- Universal scale-invariant $L^r$ ($1 \le r < \infty$) decay bound for `∂_x^3 U^r(t, ·)`. -/
theorem exists_integral_rpow_iteratedDeriv_three_smoothConvexRarefaction_le {f : ℝ → ℝ}
    {uMinus uPlus r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      ∫ x : ℝ, |iteratedDeriv 3 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r ≤
        C * ε ^ (3 * r - 1) *
          (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-((4 * r - 1) / 2)) :=
  let ⟨C, hC, h⟩ := exists_Lr_iteratedDeriv_three_spec hf hu hr; ⟨C, hC, fun hε ht ↦ (h hε ht).2⟩

/-- `MemLp` membership of `∂_x^3 U^r(t, ·)` in $L^r(\mathbb{R})$ for $1 \le r < \infty$. -/
theorem memLp_iteratedDeriv_three_smoothConvexRarefaction {f : ℝ → ℝ} {uMinus uPlus ε t r : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t)
    (hr : 1 ≤ r) :
    MemLp (iteratedDeriv 3 (smoothConvexRarefaction f uMinus uPlus ε t)) (ENNReal.ofReal r)
      volume :=
  let ⟨_, _, h⟩ := exists_Lr_iteratedDeriv_three_spec hf hu hr
  memLp_of_cont_int_rpow hr
    ((contDiff_smoothConvexRarefaction hf hu hε ht).continuous_iteratedDeriv 3 (by norm_num))
    (h hε ht).1

/-- `MemLp` membership of `∂_x^3 U^r(t, ·)` in $L^\infty(\mathbb{R})$. -/
theorem memLp_top_iteratedDeriv_three_smoothConvexRarefaction {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t) :
    MemLp (iteratedDeriv 3 (smoothConvexRarefaction f uMinus uPlus ε t)) ⊤ volume :=
  let ⟨_, _, hbd⟩ := exists_abs_iteratedDeriv_three_smoothConvexRarefaction_le hf hu
  memLp_top_of_cont_abs_le
    ((contDiff_smoothConvexRarefaction hf hu hε ht).continuous_iteratedDeriv 3 (by norm_num))
    (hbd hε ht)

private lemma exists_Lr_iteratedDeriv_four_spec {f : ℝ → ℝ} {uMinus uPlus r : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      Integrable
        (fun x : ℝ ↦ |iteratedDeriv 4 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r) ∧
      ∫ x : ℝ, |iteratedDeriv 4 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r ≤
        C * ε ^ (4 * r - 1) *
          (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-((5 * r - 1) / 2)) := by
  have hw := hf.deriv_lt_deriv hu
  have hlam : 0 < (deriv f uPlus - deriv f uMinus) / 2 := by linarith
  obtain ⟨M, hM, hΨ⟩ := exists_abs_convexFluxSpeedInvDeriv_le hf hu.le
  obtain ⟨B1i, _, _, _, hB1i, _, _, _, hbi⟩ := exists_burgers_Linfty_q1 hw
  obtain ⟨_, C1r, hC1r, hw1r⟩ := burgers_deriv1_Lr_scale zero_lt_one hw le_rfl 4 (by omega) hr
  obtain ⟨B2r, B3r, B4r, hB2r, hB3r, hB4r, hbw⟩ := burgers_Lr_q1_derivs hw hr
  obtain ⟨B2_2r, _, _, hB2_2r, _, _, hbw2⟩ :=
    burgers_Lr_q1_derivs hw (show 1 ≤ 2 * r by linarith)
  refine ⟨(5 : ℝ) ^ r * M ^ r * (C1r + (6 : ℝ) ^ r * (B1i ^ 2) ^ r * B2r +
    (3 : ℝ) ^ r * B2_2r + (4 : ℝ) ^ r * B1i ^ r * B3r + B4r),
    by positivity, fun {ε t} hε ht ↦ ?_⟩
  have hcd := contDiff_smoothBurgersRarefaction (q := 1) (by norm_num) hε hw ht
  exact faa4_Lr_bound hM hB1i hC1r hB2r hB2_2r hB3r hε (by positivity) hr
    ((contDiff_smoothConvexRarefaction hf hu hε ht).continuous_iteratedDeriv 4 (by norm_num))
    (hcd.continuous_deriv (by simp)) (hcd.continuous_iteratedDeriv 2 (by simp))
    (hcd.continuous_iteratedDeriv 3 (by simp))
    (fun x ↦ (hbi hε ht x).1) (burgers_deriv1_Lr_scale hε hw ht 4 (by omega) hr).1
    (by simpa [Nat.cast_ofNat] using hw1r hε ht)
    (hbw hε ht).1.1 (hbw hε ht).1.2
    (by simpa [Nat.cast_ofNat] using (hbw2 hε ht).1.1)
    (by simpa [Nat.cast_ofNat, show 2 * (2 * r) - 1 = 4 * r - 1 by ring,
      show 3 * (2 * r) - 1 = 6 * r - 1 by ring] using (hbw2 hε ht).1.2)
    (hbw hε ht).2.1.1 (hbw hε ht).2.1.2 (hbw hε ht).2.2.1 (hbw hε ht).2.2.2
    (iteratedDeriv_four_smoothConvexRarefaction hf hu hε ht)
    (fun _ ↦ (hΨ _).1) (fun _ ↦ (hΨ _).2.1) (fun _ ↦ (hΨ _).2.2.1) (fun _ ↦ (hΨ _).2.2.2)

/-- Universal scale-invariant $L^r$ ($1 \le r < \infty$) decay bound for `∂_x^4 U^r(t, ·)`. -/
theorem exists_integral_rpow_iteratedDeriv_four_smoothConvexRarefaction_le {f : ℝ → ℝ}
    {uMinus uPlus r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t →
      ∫ x : ℝ, |iteratedDeriv 4 (smoothConvexRarefaction f uMinus uPlus ε t) x| ^ r ≤
        C * ε ^ (4 * r - 1) *
          (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-((5 * r - 1) / 2)) :=
  let ⟨C, hC, h⟩ := exists_Lr_iteratedDeriv_four_spec hf hu hr; ⟨C, hC, fun hε ht ↦ (h hε ht).2⟩

/-- `MemLp` membership of `∂_x^4 U^r(t, ·)` in $L^r(\mathbb{R})$ for $1 \le r < \infty$. -/
theorem memLp_iteratedDeriv_four_smoothConvexRarefaction {f : ℝ → ℝ} {uMinus uPlus ε t r : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t)
    (hr : 1 ≤ r) :
    MemLp (iteratedDeriv 4 (smoothConvexRarefaction f uMinus uPlus ε t)) (ENNReal.ofReal r)
      volume :=
  let ⟨_, _, h⟩ := exists_Lr_iteratedDeriv_four_spec hf hu hr
  memLp_of_cont_int_rpow hr
    ((contDiff_smoothConvexRarefaction hf hu hε ht).continuous_iteratedDeriv 4 (by norm_num))
    (h hε ht).1

/-- `MemLp` membership of `∂_x^4 U^r(t, ·)` in $L^\infty(\mathbb{R})$. -/
theorem memLp_top_iteratedDeriv_four_smoothConvexRarefaction {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t) :
    MemLp (iteratedDeriv 4 (smoothConvexRarefaction f uMinus uPlus ε t)) ⊤ volume :=
  let ⟨_, _, hbd⟩ := exists_abs_iteratedDeriv_four_smoothConvexRarefaction_le hf hu
  memLp_top_of_cont_abs_le
    ((contDiff_smoothConvexRarefaction hf hu hε ht).continuous_iteratedDeriv 4 (by norm_num))
    (hbd hε ht)

private lemma exists_Lr_deriv_timeDeriv_spec {f : ℝ → ℝ} {uMinus uPlus r : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 < t →
      Integrable (fun x : ℝ ↦
        |deriv (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ^ r) ∧
      ∫ x : ℝ,
        |deriv (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ^ r ≤
        C * ε ^ (2 * r - 1) *
          (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-((3 * r - 1) / 2)) := by
  have hlam : 0 < (deriv f uPlus - deriv f uMinus) / 2 := by linarith [hf.deriv_lt_deriv hu]
  obtain ⟨M, hM, hF⟩ := exists_abs_flux_derivs_le hf hu
  obtain ⟨C1, hC1, hu1⟩ := exists_Lr_deriv_x_spec hf hu (show 1 ≤ 2 * r by linarith)
  obtain ⟨C2, hC2, hu2⟩ := exists_Lr_iteratedDeriv_two_spec hf hu hr
  refine ⟨(2 : ℝ) ^ r * M ^ r * (C1 + C2), by positivity, fun {ε t} hε ht ↦ ?_⟩
  have hc := continuous_iteratedDeriv_timeDeriv_smoothConvexRarefaction hf hu hε ht (k := 1)
    (by omega)
  rw [iteratedDeriv_one] at hc
  exact faa2_Lr_bound
    (g1 := fun x ↦ -deriv f (smoothConvexRarefaction f uMinus uPlus ε t x))
    (g2 := fun x ↦ -iteratedDeriv 2 f (smoothConvexRarefaction f uMinus uPlus ε t x))
    hM hC1 hε (by positivity) hr hc
    (by simpa [Nat.cast_ofNat] using (hu1 hε ht.le).1)
    (by simpa [Nat.cast_ofNat] using (hu1 hε ht.le).2)
    (hu2 hε ht.le).1 (hu2 hε ht.le).2
    (fun x ↦ by rw [deriv_timeDeriv_smoothConvexRarefaction hf hu hε ht x]; ring)
    (fun x ↦ by rw [abs_neg]; exact (hF hε x).1) (fun x ↦ by rw [abs_neg]; exact (hF hε x).2.1)

/-- Universal scale-invariant $L^r$ ($1 \le r < \infty$) decay bound for `∂_x (∂_t U^r)(t, ·)`
(`t > 0`). -/
theorem exists_integral_rpow_deriv_timeDeriv_smoothConvexRarefaction_le {f : ℝ → ℝ}
    {uMinus uPlus r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 < t →
      ∫ x : ℝ,
        |deriv (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ^ r ≤
        C * ε ^ (2 * r - 1) *
          (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-((3 * r - 1) / 2)) :=
  let ⟨C, hC, h⟩ := exists_Lr_deriv_timeDeriv_spec hf hu hr; ⟨C, hC, fun hε ht ↦ (h hε ht).2⟩

/-- `MemLp` membership of `∂_x (∂_t U^r)(t, ·)` (`t > 0`) in $L^r(\mathbb{R})$ for
$1 \le r < \infty$. -/
theorem memLp_deriv_timeDeriv_smoothConvexRarefaction {f : ℝ → ℝ} {uMinus uPlus ε t r : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 < t)
    (hr : 1 ≤ r) :
    MemLp (deriv (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t))
      (ENNReal.ofReal r) volume := by
  obtain ⟨_, _, h⟩ := exists_Lr_deriv_timeDeriv_spec hf hu hr
  have hc := continuous_iteratedDeriv_timeDeriv_smoothConvexRarefaction hf hu hε ht (k := 1)
    (by omega)
  rw [iteratedDeriv_one] at hc; exact memLp_of_cont_int_rpow hr hc (h hε ht).1

/-- `MemLp` membership of `∂_x (∂_t U^r)(t, ·)` (`t > 0`) in $L^\infty(\mathbb{R})$. -/
theorem memLp_top_deriv_timeDeriv_smoothConvexRarefaction {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 < t) :
    MemLp (deriv (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t)) ⊤
      volume := by
  obtain ⟨_, _, hbd⟩ := exists_abs_deriv_timeDeriv_smoothConvexRarefaction_le hf hu
  have hc := continuous_iteratedDeriv_timeDeriv_smoothConvexRarefaction hf hu hε ht (k := 1)
    (by omega)
  rw [iteratedDeriv_one] at hc; exact memLp_top_of_cont_abs_le hc (hbd hε ht)

private lemma exists_Lr_iteratedDeriv_two_timeDeriv_spec {f : ℝ → ℝ} {uMinus uPlus r : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 < t →
      Integrable (fun x : ℝ ↦
        |iteratedDeriv 2
          (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ^ r) ∧
      ∫ x : ℝ,
        |iteratedDeriv 2
          (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ^ r ≤
        C * ε ^ (3 * r - 1) *
          (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-((4 * r - 1) / 2)) := by
  have hlam : 0 < (deriv f uPlus - deriv f uMinus) / 2 := by linarith [hf.deriv_lt_deriv hu]
  obtain ⟨M, hM, hF⟩ := exists_abs_flux_derivs_le hf hu
  obtain ⟨C1i, hC1i, hu1i⟩ := exists_abs_deriv_smoothConvexRarefaction_x_le hf hu
  obtain ⟨C1r, hC1r, hu1r⟩ := exists_Lr_deriv_x_spec hf hu (show 1 ≤ 3 * r by linarith)
  obtain ⟨C2r, hC2r, hu2r⟩ := exists_Lr_iteratedDeriv_two_spec hf hu hr
  obtain ⟨C3r, hC3r, hu3r⟩ := exists_Lr_iteratedDeriv_three_spec hf hu hr
  refine ⟨(3 : ℝ) ^ r * M ^ r * (C1r + (3 : ℝ) ^ r * C1i ^ r * C2r + C3r),
    by positivity, fun {ε t} hε ht ↦ ?_⟩
  have hU := contDiff_smoothConvexRarefaction hf hu hε ht.le
  exact faa3_Lr_bound
    (g1 := fun x ↦ -deriv f (smoothConvexRarefaction f uMinus uPlus ε t x))
    (g2 := fun x ↦ -iteratedDeriv 2 f (smoothConvexRarefaction f uMinus uPlus ε t x))
    (g3 := fun x ↦ -iteratedDeriv 3 f (smoothConvexRarefaction f uMinus uPlus ε t x))
    hM hC1i hC1r hC2r hε (by positivity) hr
    (continuous_iteratedDeriv_timeDeriv_smoothConvexRarefaction hf hu hε ht (k := 2) (by omega))
    (hU.continuous_deriv (by norm_num)) (hU.continuous_iteratedDeriv 2 (by norm_num))
    (hu1i hε ht.le)
    (by simpa [Nat.cast_ofNat] using (hu1r hε ht.le).1)
    (by simpa [Nat.cast_ofNat] using (hu1r hε ht.le).2)
    (hu2r hε ht.le).1 (hu2r hε ht.le).2 (hu3r hε ht.le).1 (hu3r hε ht.le).2
    (fun x ↦ by rw [iteratedDeriv_two_timeDeriv_smoothConvexRarefaction hf hu hε ht x]; ring)
    (fun x ↦ by rw [abs_neg]; exact (hF hε x).1) (fun x ↦ by rw [abs_neg]; exact (hF hε x).2.1)
    (fun x ↦ by rw [abs_neg]; exact (hF hε x).2.2.1)

/-- Universal scale-invariant $L^r$ ($1 \le r < \infty$) decay bound for `∂_x^2 (∂_t U^r)(t, ·)`
(`t > 0`). -/
theorem exists_integral_rpow_iteratedDeriv_two_timeDeriv_smoothConvexRarefaction_le {f : ℝ → ℝ}
    {uMinus uPlus r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 < t →
      ∫ x : ℝ,
        |iteratedDeriv 2
          (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ^ r ≤
        C * ε ^ (3 * r - 1) *
          (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-((4 * r - 1) / 2)) :=
  let ⟨C, hC, h⟩ := exists_Lr_iteratedDeriv_two_timeDeriv_spec hf hu hr
  ⟨C, hC, fun hε ht ↦ (h hε ht).2⟩

/-- `MemLp` membership of `∂_x^2 (∂_t U^r)(t, ·)` (`t > 0`) in $L^r(\mathbb{R})$ for
$1 \le r < \infty$. -/
theorem memLp_iteratedDeriv_two_timeDeriv_smoothConvexRarefaction {f : ℝ → ℝ}
    {uMinus uPlus ε t r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) (ht : 0 < t) (hr : 1 ≤ r) :
    MemLp (iteratedDeriv 2
      (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t))
      (ENNReal.ofReal r) volume :=
  let ⟨_, _, h⟩ := exists_Lr_iteratedDeriv_two_timeDeriv_spec hf hu hr
  memLp_of_cont_int_rpow hr
    (continuous_iteratedDeriv_timeDeriv_smoothConvexRarefaction hf hu hε ht (k := 2) (by omega))
    (h hε ht).1

/-- `MemLp` membership of `∂_x^2 (∂_t U^r)(t, ·)` (`t > 0`) in $L^\infty(\mathbb{R})$. -/
theorem memLp_top_iteratedDeriv_two_timeDeriv_smoothConvexRarefaction {f : ℝ → ℝ}
    {uMinus uPlus ε t : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) (ht : 0 < t) :
    MemLp (iteratedDeriv 2
      (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t)) ⊤ volume :=
  let ⟨_, _, hbd⟩ := exists_abs_iteratedDeriv_two_timeDeriv_smoothConvexRarefaction_le hf hu
  memLp_top_of_cont_abs_le
    (continuous_iteratedDeriv_timeDeriv_smoothConvexRarefaction hf hu hε ht (k := 2) (by omega))
    (hbd hε ht)

private lemma exists_Lr_iteratedDeriv_three_timeDeriv_spec {f : ℝ → ℝ} {uMinus uPlus r : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 < t →
      Integrable (fun x : ℝ ↦
        |iteratedDeriv 3
          (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ^ r) ∧
      ∫ x : ℝ,
        |iteratedDeriv 3
          (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ^ r ≤
        C * ε ^ (4 * r - 1) *
          (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-((5 * r - 1) / 2)) := by
  have hlam : 0 < (deriv f uPlus - deriv f uMinus) / 2 := by linarith [hf.deriv_lt_deriv hu]
  obtain ⟨M, hM, hF⟩ := exists_abs_flux_derivs_le hf hu
  obtain ⟨C1i, hC1i, hu1i⟩ := exists_abs_deriv_smoothConvexRarefaction_x_le hf hu
  obtain ⟨C1r, hC1r, hu1r⟩ := exists_Lr_deriv_x_spec hf hu (show 1 ≤ 4 * r by linarith)
  obtain ⟨C2r, hC2r, hu2r⟩ := exists_Lr_iteratedDeriv_two_spec hf hu hr
  obtain ⟨C2_2r, hC2_2r, hu2_2r⟩ := exists_Lr_iteratedDeriv_two_spec hf hu
    (show 1 ≤ 2 * r by linarith)
  obtain ⟨C3r, hC3r, hu3r⟩ := exists_Lr_iteratedDeriv_three_spec hf hu hr
  obtain ⟨C4r, hC4r, hu4r⟩ := exists_Lr_iteratedDeriv_four_spec hf hu hr
  refine ⟨(5 : ℝ) ^ r * M ^ r * (C1r + (6 : ℝ) ^ r * (C1i ^ 2) ^ r * C2r +
    (3 : ℝ) ^ r * C2_2r + (4 : ℝ) ^ r * C1i ^ r * C3r + C4r),
    by positivity, fun {ε t} hε ht ↦ ?_⟩
  have hU := contDiff_smoothConvexRarefaction hf hu hε ht.le
  exact faa4_Lr_bound
    (g1 := fun x ↦ -deriv f (smoothConvexRarefaction f uMinus uPlus ε t x))
    (g2 := fun x ↦ -iteratedDeriv 2 f (smoothConvexRarefaction f uMinus uPlus ε t x))
    (g3 := fun x ↦ -iteratedDeriv 3 f (smoothConvexRarefaction f uMinus uPlus ε t x))
    (g4 := fun x ↦ -iteratedDeriv 4 f (smoothConvexRarefaction f uMinus uPlus ε t x))
    hM hC1i hC1r hC2r hC2_2r hC3r hε (by positivity) hr
    (continuous_iteratedDeriv_timeDeriv_smoothConvexRarefaction hf hu hε ht (k := 3) (by omega))
    (hU.continuous_deriv (by norm_num)) (hU.continuous_iteratedDeriv 2 (by norm_num))
    (hU.continuous_iteratedDeriv 3 (by norm_num))
    (hu1i hε ht.le)
    (by simpa [Nat.cast_ofNat] using (hu1r hε ht.le).1)
    (by simpa [Nat.cast_ofNat] using (hu1r hε ht.le).2)
    (hu2r hε ht.le).1 (hu2r hε ht.le).2
    (by simpa [Nat.cast_ofNat] using (hu2_2r hε ht.le).1)
    (by simpa [Nat.cast_ofNat, show 2 * (2 * r) - 1 = 4 * r - 1 by ring,
      show 3 * (2 * r) - 1 = 6 * r - 1 by ring] using (hu2_2r hε ht.le).2)
    (hu3r hε ht.le).1 (hu3r hε ht.le).2 (hu4r hε ht.le).1 (hu4r hε ht.le).2
    (fun x ↦ by rw [iteratedDeriv_three_timeDeriv_smoothConvexRarefaction hf hu hε ht x]; ring)
    (fun x ↦ by rw [abs_neg]; exact (hF hε x).1) (fun x ↦ by rw [abs_neg]; exact (hF hε x).2.1)
    (fun x ↦ by rw [abs_neg]; exact (hF hε x).2.2.1)
    (fun x ↦ by rw [abs_neg]; exact (hF hε x).2.2.2)

/-- Universal scale-invariant $L^r$ ($1 \le r < \infty$) decay bound for `∂_x^3 (∂_t U^r)(t, ·)`
(`t > 0`). -/
theorem exists_integral_rpow_iteratedDeriv_three_timeDeriv_smoothConvexRarefaction_le {f : ℝ → ℝ}
    {uMinus uPlus r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε t : ℝ}, 0 < ε → 0 < t →
      ∫ x : ℝ,
        |iteratedDeriv 3
          (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t) x| ^ r ≤
        C * ε ^ (4 * r - 1) *
          (1 + ε * ((deriv f uPlus - deriv f uMinus) / 2) * t) ^ (-((5 * r - 1) / 2)) :=
  let ⟨C, hC, h⟩ := exists_Lr_iteratedDeriv_three_timeDeriv_spec hf hu hr
  ⟨C, hC, fun hε ht ↦ (h hε ht).2⟩

/-- `MemLp` membership of `∂_x^3 (∂_t U^r)(t, ·)` (`t > 0`) in $L^r(\mathbb{R})$ for
$1 \le r < \infty$. -/
theorem memLp_iteratedDeriv_three_timeDeriv_smoothConvexRarefaction {f : ℝ → ℝ}
    {uMinus uPlus ε t r : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) (ht : 0 < t) (hr : 1 ≤ r) :
    MemLp (iteratedDeriv 3
      (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t))
      (ENNReal.ofReal r) volume :=
  let ⟨_, _, h⟩ := exists_Lr_iteratedDeriv_three_timeDeriv_spec hf hu hr
  memLp_of_cont_int_rpow hr
    (continuous_iteratedDeriv_timeDeriv_smoothConvexRarefaction hf hu hε ht (k := 3) (by omega))
    (h hε ht).1

/-- `MemLp` membership of `∂_x^3 (∂_t U^r)(t, ·)` (`t > 0`) in $L^\infty(\mathbb{R})$. -/
theorem memLp_top_iteratedDeriv_three_timeDeriv_smoothConvexRarefaction {f : ℝ → ℝ}
    {uMinus uPlus ε t : ℝ} (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus)
    (hε : 0 < ε) (ht : 0 < t) :
    MemLp (iteratedDeriv 3
      (fun y ↦ deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s y) t)) ⊤ volume :=
  let ⟨_, _, hbd⟩ := exists_abs_iteratedDeriv_three_timeDeriv_smoothConvexRarefaction_le hf hu
  memLp_top_of_cont_abs_le
    (continuous_iteratedDeriv_timeDeriv_smoothConvexRarefaction hf hu hε ht (k := 3) (by omega))
    (hbd hε ht)

end

end PaperLib.PDE
