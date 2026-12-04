module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Logistic Differential Inequality Comparison and Exponential Dichotomy Green Solutions

This module develops two foundational tools in the qualitative theory of ordinary differential
equations:

1. **Logistic differential inequality comparison** (Chen, Li, and Huang, *Nonlinear Anal. Real
   World Appl.* 8 (2007), Lemma 1): asymptotic lower and upper bounds
   $\liminf_{t \to +\infty} x(t) \ge b/a$ and $\limsup_{t \to +\infty} x(t) \le b/a$ for positive
   solutions of the scalar logistic differential inequalities $x'(t) \ge x(t)(b - a x(t))$ and
   $x'(t) \le x(t)(b - a x(t))$ with $a, b > 0$, together with global-on-$\mathbb{R}$ comparison
   bounds $x(t) \ge b/a$ and $x(t) \le b/a$ for entire solutions bounded away from zero or
   bounded above.
2. **Exponential dichotomy Green solutions for nonautonomous linear systems** (Coppel,
   *Dichotomies in Stability Theory*, Springer, 2006): the dichotomy predicate
   `ODE.HasExponentialDichotomy` for $x'(t) = A(t)x(t)$ with fundamental matrix $Y(t)$ and
   projection $P$, the two-sided Green integral `ODE.dichotomyGreenSol`, boundedness and
   differentiability solving $X'(t) = A(t)X(t) + f(t)$ for continuous bounded forcing $f$, and the
   scalar backward Green integral `ODE.scalarBackwardsGreenSol` solving $u'(t) = a(t)u(t) - f(t)$
   with explicit comparison bounds.

## Main declarations

* `ODE.eventually_sub_le_of_deriv_ge_logistic`, `ODE.liminf_ge_div_of_deriv_ge_logistic`:
  eventual lower bound $b/a - \varepsilon \le x(t)$ and $\liminf$ lower bound $b/a \le \liminf x$
  when $x(t)(b - a x(t)) \le x'(t)$.
* `ODE.eventually_le_add_of_deriv_le_logistic`, `ODE.limsup_le_div_of_deriv_le_logistic`:
  eventual upper bound $x(t) \le b/a + \varepsilon$ and $\limsup$ upper bound $\limsup x \le b/a$
  when $x'(t) \le x(t)(b - a x(t))$.
* `ODE.ge_div_of_deriv_ge_logistic_univ`, `ODE.le_div_of_deriv_le_logistic_univ`:
  global-on-$\mathbb{R}$ comparison bounds $b/a \le x(t)$ and $x(t) \le b/a$.
* `ODE.HasExponentialDichotomy`: exponential dichotomy predicate for continuous linear systems.
* `ODE.dichotomyGreenSol`, `ODE.norm_dichotomyGreenSol_le`,
  `ODE.isBounded_range_dichotomyGreenSol`, `ODE.hasDerivAt_dichotomyGreenSol`:
  two-sided Green solution, uniform norm bound, boundedness, and differential equation.
* `ODE.hasExponentialDichotomy_diagonal_two`: two-dimensional diagonal hyperbolic example.
* `ODE.scalarBackwardsGreenSol`, `ODE.hasDerivAt_scalarBackwardsGreenSol`,
  `ODE.scalarBackwardsGreenSol_bounds_of_nonneg`, `ODE.div_le_scalarBackwardsGreenSol`:
  scalar backward Green solution, ODE identity, and upper/lower comparison bounds.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.Operator

namespace ODE

section LogisticComparison

private lemma inv_exp_weight_deriv {x x' : ℝ → ℝ} {a b t : ℝ}
    (hb : 0 < b) (hx_pos : 0 < x t) (hx' : HasDerivAt x (x' t) t) :
    HasDerivAt (fun s ↦ (x s)⁻¹ * Real.exp (b * s) - (a / b) * Real.exp (b * s))
      ((-x' t / (x t) ^ 2 + b * (x t)⁻¹ - a) * Real.exp (b * t)) t := by
  have hinv : HasDerivAt (fun s ↦ (x s)⁻¹) (-x' t / (x t) ^ 2) t := hx'.inv hx_pos.ne'
  have hexp : HasDerivAt (fun s ↦ Real.exp (b * s)) (b * Real.exp (b * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul b).exp
  have hprod : HasDerivAt (fun s ↦ (x s)⁻¹ * Real.exp (b * s))
      (-x' t / (x t) ^ 2 * Real.exp (b * t) + (x t)⁻¹ * (b * Real.exp (b * t))) t :=
    hinv.mul hexp
  have hsub : HasDerivAt (fun s ↦ (x s)⁻¹ * Real.exp (b * s) - (a / b) * Real.exp (b * s))
      ((-x' t / (x t) ^ 2 * Real.exp (b * t) + (x t)⁻¹ * (b * Real.exp (b * t))) -
        (a / b) * (b * Real.exp (b * t))) t :=
    hprod.sub (hexp.const_mul (a / b))
  convert hsub using 1
  field_simp [hb.ne']

private lemma inv_le_exp_bound_of_deriv_ge {a b t₀ : ℝ} {x x' : ℝ → ℝ}
    (hb : 0 < b) (hx_cont : ContinuousOn x (Ici t₀))
    (hx_pos : ∀ t ≥ t₀, 0 < x t) (hx' : ∀ t ≥ t₀, HasDerivAt x (x' t) t)
    (hineq : ∀ t ≥ t₀, x t * (b - a * x t) ≤ x' t) {t : ℝ} (ht : t₀ ≤ t) :
    (x t)⁻¹ ≤ a / b + ((x t₀)⁻¹ - a / b) * Real.exp (-b * (t - t₀)) := by
  let w : ℝ → ℝ := fun s ↦ (x s)⁻¹ * Real.exp (b * s) - (a / b) * Real.exp (b * s)
  have hw_cont : ContinuousOn w (Ici t₀) := by
    refine ((hx_cont.inv₀ fun s hs ↦ (hx_pos s hs).ne').mul ?_).sub ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · exact (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hw_anti : AntitoneOn w (Ici t₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t₀) hw_cont ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      exact (inv_exp_weight_deriv (a := a) hb (hx_pos s hs.le)
        (hx' s hs.le)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hd := inv_exp_weight_deriv (a := a) hb (hx_pos s hs.le) (hx' s hs.le)
      rw [hd.deriv]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      have hxs : 0 < x s := hx_pos s hs.le
      have h1 : x s * (b - a * x s) ≤ x' s := hineq s hs.le
      have h1' : b * (x s)⁻¹ - a ≤ x' s / (x s) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hxs)]
        calc
          (b * (x s)⁻¹ - a) * x s ^ 2 = b * (x s)⁻¹ * x s * x s - a * x s ^ 2 := by ring
          _ = x s * (b - a * x s) := by
            rw [mul_assoc b, inv_mul_cancel₀ hxs.ne']
            ring
          _ ≤ x' s := h1
      have : -(x' s / (x s) ^ 2) + b * (x s)⁻¹ - a ≤ 0 := by linarith
      simpa [neg_div] using this
  have hwt : w t ≤ w t₀ := hw_anti le_rfl ht ht
  have hexp_pos : 0 < Real.exp (-b * t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hwt hexp_pos.le
  dsimp only [w] at hmul
  have hlhs : ((x t)⁻¹ * Real.exp (b * t) - (a / b) * Real.exp (b * t)) * Real.exp (-b * t) =
      (x t)⁻¹ - a / b := by
    calc
      ((x t)⁻¹ * Real.exp (b * t) - (a / b) * Real.exp (b * t)) * Real.exp (-b * t)
          = ((x t)⁻¹ - a / b) * (Real.exp (b * t) * Real.exp (-b * t)) := by ring
      _ = ((x t)⁻¹ - a / b) * Real.exp (b * t + -b * t) := by rw [← Real.exp_add]
      _ = (x t)⁻¹ - a / b := by simp
  have hrhs : ((x t₀)⁻¹ * Real.exp (b * t₀) - (a / b) * Real.exp (b * t₀)) * Real.exp (-b * t) =
      ((x t₀)⁻¹ - a / b) * Real.exp (-b * (t - t₀)) := by
    calc
      ((x t₀)⁻¹ * Real.exp (b * t₀) - (a / b) * Real.exp (b * t₀)) * Real.exp (-b * t)
          = ((x t₀)⁻¹ - a / b) * (Real.exp (b * t₀) * Real.exp (-b * t)) := by ring
      _ = ((x t₀)⁻¹ - a / b) * Real.exp (b * t₀ + -b * t) := by rw [← Real.exp_add]
      _ = ((x t₀)⁻¹ - a / b) * Real.exp (-b * (t - t₀)) := by ring_nf
  rw [hlhs, hrhs] at hmul
  linarith

private lemma exp_bound_le_inv_of_deriv_le {a b t₀ : ℝ} {x x' : ℝ → ℝ}
    (hb : 0 < b) (hx_cont : ContinuousOn x (Ici t₀))
    (hx_pos : ∀ t ≥ t₀, 0 < x t) (hx' : ∀ t ≥ t₀, HasDerivAt x (x' t) t)
    (hineq : ∀ t ≥ t₀, x' t ≤ x t * (b - a * x t)) {t : ℝ} (ht : t₀ ≤ t) :
    a / b + ((x t₀)⁻¹ - a / b) * Real.exp (-b * (t - t₀)) ≤ (x t)⁻¹ := by
  let w : ℝ → ℝ := fun s ↦ (x s)⁻¹ * Real.exp (b * s) - (a / b) * Real.exp (b * s)
  have hw_cont : ContinuousOn w (Ici t₀) := by
    refine ((hx_cont.inv₀ fun s hs ↦ (hx_pos s hs).ne').mul ?_).sub ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · exact (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hw_mono : MonotoneOn w (Ici t₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici t₀) hw_cont ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      exact (inv_exp_weight_deriv (a := a) hb (hx_pos s hs.le)
        (hx' s hs.le)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hd := inv_exp_weight_deriv (a := a) hb (hx_pos s hs.le) (hx' s hs.le)
      rw [hd.deriv]
      refine mul_nonneg ?_ (Real.exp_pos _).le
      have hxs : 0 < x s := hx_pos s hs.le
      have h1 : x' s / (x s) ^ 2 ≤ b * (x s)⁻¹ - a := by
        rw [div_le_iff₀ (sq_pos_of_pos hxs)]
        calc
          x' s ≤ x s * (b - a * x s) := hineq s hs.le
          _ = b * (x s)⁻¹ * x s * x s - a * x s ^ 2 := by
            rw [mul_assoc b, inv_mul_cancel₀ hxs.ne']
            ring
          _ = (b * (x s)⁻¹ - a) * x s ^ 2 := by ring
      have : 0 ≤ -(x' s / (x s) ^ 2) + b * (x s)⁻¹ - a := by linarith
      simpa [neg_div] using this
  have hwt : w t₀ ≤ w t := hw_mono le_rfl ht ht
  have hexp_pos : 0 < Real.exp (-b * t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hwt hexp_pos.le
  dsimp only [w] at hmul
  have hlhs : ((x t₀)⁻¹ * Real.exp (b * t₀) - (a / b) * Real.exp (b * t₀)) * Real.exp (-b * t) =
      ((x t₀)⁻¹ - a / b) * Real.exp (-b * (t - t₀)) := by
    calc
      ((x t₀)⁻¹ * Real.exp (b * t₀) - (a / b) * Real.exp (b * t₀)) * Real.exp (-b * t)
          = ((x t₀)⁻¹ - a / b) * (Real.exp (b * t₀) * Real.exp (-b * t)) := by ring
      _ = ((x t₀)⁻¹ - a / b) * Real.exp (b * t₀ + -b * t) := by rw [← Real.exp_add]
      _ = ((x t₀)⁻¹ - a / b) * Real.exp (-b * (t - t₀)) := by ring_nf
  have hrhs : ((x t)⁻¹ * Real.exp (b * t) - (a / b) * Real.exp (b * t)) * Real.exp (-b * t) =
      (x t)⁻¹ - a / b := by
    calc
      ((x t)⁻¹ * Real.exp (b * t) - (a / b) * Real.exp (b * t)) * Real.exp (-b * t)
          = ((x t)⁻¹ - a / b) * (Real.exp (b * t) * Real.exp (-b * t)) := by ring
      _ = ((x t)⁻¹ - a / b) * Real.exp (b * t + -b * t) := by rw [← Real.exp_add]
      _ = (x t)⁻¹ - a / b := by simp
  rw [hlhs, hrhs] at hmul
  linarith

private lemma tendsto_exp_neg_mul_sub_atTop {b t₀ : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ Real.exp (-b * (t - t₀))) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have h1 : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
  exact h1.const_mul_atTop_of_neg (neg_lt_zero.mpr hb)

/-- **Eventual logistic lower bound.**
If `a > 0`, `b > 0`, and `x : ℝ → ℝ` is continuous and positive on `[t₀, ∞)` with
`x'(t) ≥ x(t)(b - a x(t))` for all `t ≥ t₀`, then for every `ε > 0`, `b / a - ε ≤ x(t)` for all
sufficiently large `t`. -/
theorem eventually_sub_le_of_deriv_ge_logistic {a b t₀ : ℝ} {x x' : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx_cont : ContinuousOn x (Ici t₀))
    (hx_pos : ∀ t ≥ t₀, 0 < x t) (hx' : ∀ t ≥ t₀, HasDerivAt x (x' t) t)
    (hineq : ∀ t ≥ t₀, x t * (b - a * x t) ≤ x' t) :
    ∀ ε > 0, ∀ᶠ t in atTop, b / a - ε ≤ x t := by
  intro ε hε
  have hba_pos : 0 < b / a := div_pos hb ha
  rcases le_or_gt (b / a) ε with hε_big | hε_small
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    linarith [hx_pos t ht]
  · have hba_eps : 0 < b / a - ε := sub_pos.mpr hε_small
    set δ : ℝ := (b / a - ε)⁻¹ - a / b
    have hδ : 0 < δ := by
      dsimp only [δ]
      rw [sub_pos]
      calc
        a / b = (b / a)⁻¹ := (inv_div b a).symm
        _ < (b / a - ε)⁻¹ := inv_strictAnti₀ hba_eps (by linarith [hba_pos])
    have htend : Tendsto (fun t : ℝ ↦ a / b + ((x t₀)⁻¹ - a / b) * Real.exp (-b * (t - t₀)))
        atTop (𝓝 (a / b)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_exp_neg_mul_sub_atTop (t₀ := t₀) hb).const_mul ((x t₀)⁻¹ - a / b))
    have hev : ∀ᶠ t in atTop,
        a / b + ((x t₀)⁻¹ - a / b) * Real.exp (-b * (t - t₀)) < a / b + δ :=
      htend.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))
    filter_upwards [eventually_ge_atTop t₀, hev] with t ht hlt
    have hinv_le : (x t)⁻¹ ≤ (b / a - ε)⁻¹ := by
      calc
        (x t)⁻¹ ≤ a / b + ((x t₀)⁻¹ - a / b) * Real.exp (-b * (t - t₀)) :=
          inv_le_exp_bound_of_deriv_ge hb hx_cont hx_pos hx' hineq ht
        _ ≤ a / b + δ := hlt.le
        _ = (b / a - ε)⁻¹ := by dsimp only [δ]; ring
    exact (inv_le_inv₀ (hx_pos t ht) hba_eps).mp hinv_le

/-- **Logistic `liminf` lower bound** (Chen, Li, and Huang, 2007, Lemma 1).
If `a > 0`, `b > 0`, and `x : ℝ → ℝ` is continuous and positive on `[t₀, ∞)` with
`x'(t) ≥ x(t)(b - a x(t))` for all `t ≥ t₀` (and `x` does not diverge to `+∞`), then
`b / a ≤ liminf_{t → +∞} x(t)`. -/
theorem liminf_ge_div_of_deriv_ge_logistic {a b t₀ : ℝ} {x x' : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx_cont : ContinuousOn x (Ici t₀))
    (hx_pos : ∀ t ≥ t₀, 0 < x t) (hx' : ∀ t ≥ t₀, HasDerivAt x (x' t) t)
    (hineq : ∀ t ≥ t₀, x t * (b - a * x t) ≤ x' t)
    (hx_cobdd : IsCoboundedUnder (· ≥ ·) atTop x := by isBoundedDefault) :
    b / a ≤ liminf x atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [← sub_le_iff_le_add]
  exact Filter.le_liminf_of_le hx_cobdd
    (eventually_sub_le_of_deriv_ge_logistic ha hb hx_cont hx_pos hx' hineq ε hε)

/-- **Eventual logistic upper bound.**
If `a > 0`, `b > 0`, and `x : ℝ → ℝ` is continuous and positive on `[t₀, ∞)` with
`x'(t) ≤ x(t)(b - a x(t))` for all `t ≥ t₀`, then for every `ε > 0`, `x(t) ≤ b / a + ε` for all
sufficiently large `t`. -/
theorem eventually_le_add_of_deriv_le_logistic {a b t₀ : ℝ} {x x' : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx_cont : ContinuousOn x (Ici t₀))
    (hx_pos : ∀ t ≥ t₀, 0 < x t) (hx' : ∀ t ≥ t₀, HasDerivAt x (x' t) t)
    (hineq : ∀ t ≥ t₀, x' t ≤ x t * (b - a * x t)) :
    ∀ ε > 0, ∀ᶠ t in atTop, x t ≤ b / a + ε := by
  intro ε hε
  have hba_pos : 0 < b / a := div_pos hb ha
  have hba_eps : 0 < b / a + ε := add_pos hba_pos hε
  set δ : ℝ := a / b - (b / a + ε)⁻¹
  have hδ : 0 < δ := by
    dsimp only [δ]
    have h1 : a / b = (b / a)⁻¹ := by rw [inv_div]
    rw [h1, sub_pos]
    exact inv_strictAnti₀ hba_pos (lt_add_of_pos_right _ hε)
  have htend : Tendsto (fun t : ℝ ↦ a / b + ((x t₀)⁻¹ - a / b) * Real.exp (-b * (t - t₀)))
      atTop (𝓝 (a / b)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_exp_neg_mul_sub_atTop (t₀ := t₀) hb).const_mul ((x t₀)⁻¹ - a / b))
  have hev : ∀ᶠ t in atTop,
      a / b - δ < a / b + ((x t₀)⁻¹ - a / b) * Real.exp (-b * (t - t₀)) :=
    htend.eventually (lt_mem_nhds (sub_lt_self _ hδ))
  filter_upwards [eventually_ge_atTop t₀, hev] with t ht hgt
  have hinv_ge : (b / a + ε)⁻¹ ≤ (x t)⁻¹ := by
    calc
      (b / a + ε)⁻¹ = a / b - δ := by dsimp only [δ]; ring
      _ ≤ a / b + ((x t₀)⁻¹ - a / b) * Real.exp (-b * (t - t₀)) := hgt.le
      _ ≤ (x t)⁻¹ := exp_bound_le_inv_of_deriv_le hb hx_cont hx_pos hx' hineq ht
  exact (inv_le_inv₀ hba_eps (hx_pos t ht)).mp hinv_ge

/-- **Logistic `limsup` upper bound** (Chen, Li, and Huang, 2007, Lemma 1).
If `a > 0`, `b > 0`, and `x : ℝ → ℝ` is continuous and positive on `[t₀, ∞)` with
`x'(t) ≤ x(t)(b - a x(t))` for all `t ≥ t₀`, then `limsup_{t → +∞} x(t) ≤ b / a`. -/
theorem limsup_le_div_of_deriv_le_logistic {a b t₀ : ℝ} {x x' : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx_cont : ContinuousOn x (Ici t₀))
    (hx_pos : ∀ t ≥ t₀, 0 < x t) (hx' : ∀ t ≥ t₀, HasDerivAt x (x' t) t)
    (hineq : ∀ t ≥ t₀, x' t ≤ x t * (b - a * x t)) :
    limsup x atTop ≤ b / a := by
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop x :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop
      ((eventually_ge_atTop t₀).mono fun t ht ↦ (hx_pos t ht).le)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact Filter.limsup_le_of_le hcobdd
    (eventually_le_add_of_deriv_le_logistic ha hb hx_cont hx_pos hx' hineq ε hε)

/-- **Global-on-`ℝ` logistic lower bound.**
If `a > 0`, `b > 0`, and `x : ℝ → ℝ` satisfies `x'(t) ≥ x(t)(b - a x(t))` for all `t ∈ ℝ` and is
uniformly bounded below by `m > 0`, then `b / a ≤ x(t)` for every `t ∈ ℝ`. -/
theorem ge_div_of_deriv_ge_logistic_univ {a b : ℝ} {x x' : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx' : ∀ t : ℝ, HasDerivAt x (x' t) t)
    (hineq : ∀ t : ℝ, x t * (b - a * x t) ≤ x' t)
    (hm : ∃ m > 0, ∀ t : ℝ, m ≤ x t) :
    ∀ t : ℝ, b / a ≤ x t := by
  obtain ⟨m, hm_pos, hm_le⟩ := hm
  have hx_pos : ∀ t : ℝ, 0 < x t := fun t ↦ hm_pos.trans_le (hm_le t)
  have hx_cont : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx' t).continuousAt
  intro t
  have hinv_le : (x t)⁻¹ ≤ a / b := by
    have hlim : Tendsto (fun t₀ : ℝ ↦ a / b + m⁻¹ * Real.exp (-b * (t - t₀)))
        atBot (𝓝 (a / b)) := by
      have ht1 : Tendsto (fun t₀ : ℝ ↦ t - t₀) atBot atTop := by
        simpa [sub_eq_add_neg] using
          tendsto_atTop_add_const_left atBot t tendsto_neg_atBot_atTop
      have ht2 : Tendsto (fun t₀ : ℝ ↦ Real.exp (-b * (t - t₀))) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (ht1.const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
      simpa using tendsto_const_nhds.add (ht2.const_mul m⁻¹)
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [eventually_le_atBot t] with t₀ ht₀
    have h1 := inv_le_exp_bound_of_deriv_ge hb hx_cont.continuousOn
      (fun s _ ↦ hx_pos s) (fun s _ ↦ hx' s) (fun s _ ↦ hineq s) ht₀
    have h2 : (x t₀)⁻¹ - a / b ≤ m⁻¹ := by
      have := (inv_le_inv₀ (hx_pos t₀) hm_pos).mpr (hm_le t₀)
      linarith [div_pos ha hb]
    calc
      (x t)⁻¹ ≤ a / b + ((x t₀)⁻¹ - a / b) * Real.exp (-b * (t - t₀)) := h1
      _ ≤ a / b + m⁻¹ * Real.exp (-b * (t - t₀)) := by gcongr
  exact (inv_le_inv₀ (hx_pos t) (div_pos hb ha)).mp (by rwa [inv_div])

/-- **Global-on-`ℝ` logistic upper bound.**
If `a > 0`, `b > 0`, and `x : ℝ → ℝ` is positive on `ℝ`, satisfies `x'(t) ≤ x(t)(b - a x(t))`
for all `t ∈ ℝ`, and has bounded range, then `x(t) ≤ b / a` for every `t ∈ ℝ`. -/
theorem le_div_of_deriv_le_logistic_univ {a b : ℝ} {x x' : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx_pos : ∀ t : ℝ, 0 < x t)
    (hx' : ∀ t : ℝ, HasDerivAt x (x' t) t)
    (hineq : ∀ t : ℝ, x' t ≤ x t * (b - a * x t))
    (hx_bdd : Bornology.IsBounded (Set.range x)) :
    ∀ t : ℝ, x t ≤ b / a := by
  obtain ⟨R, hR⟩ := hx_bdd.subset_closedBall 0
  have hM_pos : 0 < R + 1 := by
    have h0 : dist (x 0) 0 ≤ R := hR (mem_range_self 0)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hx_pos 0)] at h0
    linarith [hx_pos 0]
  set M : ℝ := R + 1
  have hx_le_M : ∀ t : ℝ, x t ≤ M := fun t ↦ by
    have ht : dist (x t) 0 ≤ R := hR (mem_range_self t)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hx_pos t)] at ht
    linarith
  have hx_cont : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx' t).continuousAt
  intro t
  have hinv_ge : a / b ≤ (x t)⁻¹ := by
    have hlim : Tendsto (fun t₀ : ℝ ↦ a / b + (M⁻¹ - a / b) * Real.exp (-b * (t - t₀)))
        atBot (𝓝 (a / b)) := by
      have ht1 : Tendsto (fun t₀ : ℝ ↦ t - t₀) atBot atTop := by
        simpa [sub_eq_add_neg] using
          tendsto_atTop_add_const_left atBot t tendsto_neg_atBot_atTop
      have ht2 : Tendsto (fun t₀ : ℝ ↦ Real.exp (-b * (t - t₀))) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (ht1.const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
      simpa using tendsto_const_nhds.add (ht2.const_mul (M⁻¹ - a / b))
    refine le_of_tendsto_of_tendsto hlim tendsto_const_nhds ?_
    filter_upwards [eventually_le_atBot t] with t₀ ht₀
    have h1 := exp_bound_le_inv_of_deriv_le hb hx_cont.continuousOn
      (fun s _ ↦ hx_pos s) (fun s _ ↦ hx' s) (fun s _ ↦ hineq s) ht₀
    have h2 : M⁻¹ - a / b ≤ (x t₀)⁻¹ - a / b := by
      have := (inv_le_inv₀ hM_pos (hx_pos t₀)).mpr (hx_le_M t₀)
      linarith
    calc
      a / b + (M⁻¹ - a / b) * Real.exp (-b * (t - t₀))
          ≤ a / b + ((x t₀)⁻¹ - a / b) * Real.exp (-b * (t - t₀)) := by gcongr
      _ ≤ (x t)⁻¹ := h1
  exact (inv_le_inv₀ (div_pos hb ha) (hx_pos t)).mp (by rwa [inv_div])

end LogisticComparison

section ExponentialDichotomy

/-- **Exponential dichotomy** (Coppel, *Dichotomies in Stability Theory*, 2006) for a
nonautonomous linear differential system `x'(t) = A(t) x(t)` on `ℝ`: `A` is continuous, `Y` is a
nonsingular fundamental matrix solving `Y'(t) = A(t) Y(t)`, `P` is an idempotent projection matrix
(`P * P = P`), and there exist `K > 0`, `h₁ > 0`, `h₂ > 0` such that
`‖Y(t) P Y(s)⁻¹‖ ≤ K exp(-h₁(t - s))` for `s ≤ t` and
`‖Y(t) (I - P) Y(s)⁻¹‖ ≤ K exp(-h₂(s - t))` for `t ≤ s`. -/
structure HasExponentialDichotomy {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Y : ℝ → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (K h₁ h₂ : ℝ) : Prop where
  /-- Continuity of the coefficient matrix `A`. -/
  continuous_A : Continuous A
  /-- Fundamental matrix equation `Y'(t) = A(t) Y(t)`. -/
  hasDerivAt_Y : ∀ t : ℝ, HasDerivAt Y (A t * Y t) t
  /-- Invertibility of `Y(t)` for every `t ∈ ℝ`. -/
  isUnit_det_Y : ∀ t : ℝ, IsUnit (Y t).det
  /-- Idempotence `P * P = P` of the dichotomy projection. -/
  proj_idempotent : P * P = P
  /-- Positivity of the dichotomy prefactor `K`. -/
  K_pos : 0 < K
  /-- Positivity of the forward exponential decay rate `h₁`. -/
  h₁_pos : 0 < h₁
  /-- Positivity of the backward exponential decay rate `h₂`. -/
  h₂_pos : 0 < h₂
  /-- Forward exponential decay bound `‖Y(t) P Y(s)⁻¹‖ ≤ K exp(-h₁(t - s))` for `s ≤ t`. -/
  bound_le : ∀ s t : ℝ, s ≤ t → ‖Y t * P * (Y s)⁻¹‖ ≤ K * Real.exp (-h₁ * (t - s))
  /-- Backward exponential decay bound `‖Y(t) (I - P) Y(s)⁻¹‖ ≤ K exp(-h₂(s - t))` for `t ≤ s`. -/
  bound_ge : ∀ s t : ℝ, t ≤ s → ‖Y t * (1 - P) * (Y s)⁻¹‖ ≤ K * Real.exp (-h₂ * (s - t))

/-- Two-sided Green's function solution
`X(t) = ∫_{-∞}^t Y(t) P Y(s)⁻¹ f(s) ds - ∫_t^{+∞} Y(t) (I - P) Y(s)⁻¹ f(s) ds`
for a linear nonautonomous system with fundamental matrix `Y` and dichotomy projection `P`. -/
@[expose] noncomputable def dichotomyGreenSol {n : ℕ} (Y : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → (Fin n → ℝ)) (t : ℝ) : Fin n → ℝ :=
  (∫ s in Iic t, (Y t * P * (Y s)⁻¹).mulVec (f s)) -
    ∫ s in Ioi t, (Y t * (1 - P) * (Y s)⁻¹).mulVec (f s)

/-- Unapplied definitional equation for `ODE.dichotomyGreenSol`. -/
theorem dichotomyGreenSol_def {n : ℕ} (Y : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → (Fin n → ℝ)) :
    dichotomyGreenSol Y P f = fun t ↦
      (∫ s in Iic t, (Y t * P * (Y s)⁻¹).mulVec (f s)) -
        ∫ s in Ioi t, (Y t * (1 - P) * (Y s)⁻¹).mulVec (f s) :=
  rfl

/-- Pointwise evaluation of `ODE.dichotomyGreenSol`. -/
@[simp]
theorem dichotomyGreenSol_apply {n : ℕ} (Y : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → (Fin n → ℝ)) (t : ℝ) :
    dichotomyGreenSol Y P f t =
      (∫ s in Iic t, (Y t * P * (Y s)⁻¹).mulVec (f s)) -
        ∫ s in Ioi t, (Y t * (1 - P) * (Y s)⁻¹).mulVec (f s) :=
  rfl

/-- `ODE.dichotomyGreenSol` vanishes for zero forcing. -/
theorem dichotomyGreenSol_zero {n : ℕ} (Y : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    dichotomyGreenSol Y P 0 t = 0 := by
  simp [dichotomyGreenSol]

private def mulVecCLM {n : ℕ} :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (Matrix.mulVecLin M).toContinuousLinearMap
      map_add' := fun M N ↦ by
        ext v
        simp
      map_smul' := fun c M ↦ by
        ext v
        simp }

private lemma mulVecCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    mulVecCLM M v = M.mulVec v :=
  rfl

/-- **Uniform norm bound for the dichotomy Green solution.**
If `A, Y, P` satisfy an exponential dichotomy with constants `K, h₁, h₂ > 0` and `‖f(s)‖ ≤ M`
for all `s ∈ ℝ`, then `‖dichotomyGreenSol Y P f t‖ ≤ K * (h₁⁻¹ + h₂⁻¹) * M` for all `t ∈ ℝ`. -/
theorem norm_dichotomyGreenSol_le {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Y : ℝ → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {K h₁ h₂ M : ℝ} (hED : HasExponentialDichotomy A Y P K h₁ h₂)
    {f : ℝ → (Fin n → ℝ)} (hfM : ∀ s : ℝ, ‖f s‖ ≤ M) (t : ℝ) :
    ‖dichotomyGreenSol Y P f t‖ ≤ K * (h₁⁻¹ + h₂⁻¹) * M := by
  have hM : 0 ≤ M := (norm_nonneg (f 0)).trans (hfM 0)
  rw [dichotomyGreenSol_apply]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖∫ s in Iic t, (Y t * P * (Y s)⁻¹).mulVec (f s)‖ ≤ K * h₁⁻¹ * M := by
    have hint : IntegrableOn (fun s : ℝ ↦ K * M * Real.exp (-h₁ * t) * Real.exp (h₁ * s))
        (Iic t) :=
      (integrableOn_exp_mul_Iic hED.h₁_pos t).const_mul _
    calc
      ‖∫ s in Iic t, (Y t * P * (Y s)⁻¹).mulVec (f s)‖
          ≤ ∫ s in Iic t, K * M * Real.exp (-h₁ * t) * Real.exp (h₁ * s) := by
            refine norm_integral_le_of_norm_le hint ?_
            filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
            calc
              ‖(Y t * P * (Y s)⁻¹).mulVec (f s)‖
                  ≤ ‖Y t * P * (Y s)⁻¹‖ * ‖f s‖ := Matrix.linfty_opNorm_mulVec _ _
              _ ≤ (K * Real.exp (-h₁ * (t - s))) * M := by
                  have hK := hED.K_pos
                  gcongr
                  · exact hED.bound_le s t hs
                  · exact hfM s
              _ = K * M * Real.exp (-h₁ * t) * Real.exp (h₁ * s) := by
                  have hexp : Real.exp (-h₁ * (t - s)) =
                      Real.exp (-h₁ * t) * Real.exp (h₁ * s) := by
                    rw [← Real.exp_add]
                    ring_nf
                  linear_combination (K * M : ℝ) * hexp
      _ = K * h₁⁻¹ * M := by
          rw [integral_const_mul, integral_exp_mul_Iic hED.h₁_pos t]
          have hexp : Real.exp (-h₁ * t) * Real.exp (h₁ * t) = 1 := by
            rw [← Real.exp_add]
            simp
          calc
            K * M * Real.exp (-h₁ * t) * (Real.exp (h₁ * t) / h₁)
                = K * h₁⁻¹ * M * (Real.exp (-h₁ * t) * Real.exp (h₁ * t)) := by ring
            _ = K * h₁⁻¹ * M := by rw [hexp, mul_one]
  have h2 : ‖∫ s in Ioi t, (Y t * (1 - P) * (Y s)⁻¹).mulVec (f s)‖ ≤ K * h₂⁻¹ * M := by
    have hint : IntegrableOn (fun s : ℝ ↦ K * M * Real.exp (h₂ * t) * Real.exp (-h₂ * s))
        (Ioi t) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hED.h₂_pos) t).const_mul _
    calc
      ‖∫ s in Ioi t, (Y t * (1 - P) * (Y s)⁻¹).mulVec (f s)‖
          ≤ ∫ s in Ioi t, K * M * Real.exp (h₂ * t) * Real.exp (-h₂ * s) := by
            refine norm_integral_le_of_norm_le hint ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            calc
              ‖(Y t * (1 - P) * (Y s)⁻¹).mulVec (f s)‖
                  ≤ ‖Y t * (1 - P) * (Y s)⁻¹‖ * ‖f s‖ := Matrix.linfty_opNorm_mulVec _ _
              _ ≤ (K * Real.exp (-h₂ * (s - t))) * M := by
                  have hK := hED.K_pos
                  gcongr
                  · exact hED.bound_ge s t (le_of_lt hs)
                  · exact hfM s
              _ = K * M * Real.exp (h₂ * t) * Real.exp (-h₂ * s) := by
                  have hexp : Real.exp (-h₂ * (s - t)) =
                      Real.exp (h₂ * t) * Real.exp (-h₂ * s) := by
                    rw [← Real.exp_add]
                    ring_nf
                  linear_combination (K * M : ℝ) * hexp
      _ = K * h₂⁻¹ * M := by
          rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hED.h₂_pos) t]
          have hexp : Real.exp (h₂ * t) * Real.exp (-h₂ * t) = 1 := by
            rw [← Real.exp_add]
            simp
          calc
            K * M * Real.exp (h₂ * t) * (-Real.exp (-h₂ * t) / -h₂)
                = K * h₂⁻¹ * M * (Real.exp (h₂ * t) * Real.exp (-h₂ * t)) := by
                    rw [neg_div_neg_eq]
                    ring
            _ = K * h₂⁻¹ * M := by rw [hexp, mul_one]
  calc
    _ ≤ K * h₁⁻¹ * M + K * h₂⁻¹ * M := add_le_add h1 h2
    _ = K * (h₁⁻¹ + h₂⁻¹) * M := by ring

/-- **Boundedness of the dichotomy Green solution.**
If `A, Y, P` satisfy an exponential dichotomy and `f : ℝ → (Fin n → ℝ)` has bounded range,
then `dichotomyGreenSol Y P f` also has bounded range. -/
theorem isBounded_range_dichotomyGreenSol {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Y : ℝ → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {K h₁ h₂ : ℝ} (hED : HasExponentialDichotomy A Y P K h₁ h₂)
    {f : ℝ → (Fin n → ℝ)} (hf_bdd : Bornology.IsBounded (Set.range f)) :
    Bornology.IsBounded (Set.range (dichotomyGreenSol Y P f)) := by
  obtain ⟨R, hR⟩ := hf_bdd.subset_closedBall 0
  have hfM : ∀ s : ℝ, ‖f s‖ ≤ R := fun s ↦ by
    simpa [dist_zero_right] using hR (mem_range_self s)
  refine Metric.isBounded_closedBall (x := (0 : Fin n → ℝ))
    (r := K * (h₁⁻¹ + h₂⁻¹) * R) |>.subset ?_
  rintro _ ⟨t, rfl⟩
  simpa [dist_zero_right] using norm_dichotomyGreenSol_le hED hfM t

/-- **Differential equation for the dichotomy Green solution.**
If `A, Y, P` satisfy an exponential dichotomy and `f : ℝ → (Fin n → ℝ)` is continuous with
bounded range, then `X(t) = dichotomyGreenSol Y P f t` is differentiable at every `t ∈ ℝ` and
solves `X'(t) = A(t) X(t) + f(t)`. -/
theorem hasDerivAt_dichotomyGreenSol {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Y : ℝ → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {K h₁ h₂ : ℝ} (hED : HasExponentialDichotomy A Y P K h₁ h₂)
    {f : ℝ → (Fin n → ℝ)} (hf_cont : Continuous f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) (t : ℝ) :
    HasDerivAt (dichotomyGreenSol Y P f) ((A t).mulVec (dichotomyGreenSol Y P f t) + f t) t := by
  obtain ⟨R, hR⟩ := hf_bdd.subset_closedBall 0
  have hfM : ∀ s : ℝ, ‖f s‖ ≤ R := fun s ↦ by
    simpa [dist_zero_right] using hR (mem_range_self s)
  have hR_nonneg : 0 ≤ R := (norm_nonneg (f 0)).trans (hfM 0)
  have hK := hED.K_pos
  have hY_cont : Continuous Y :=
    continuous_iff_continuousAt.2 fun s ↦ (hED.hasDerivAt_Y s).continuousAt
  have hY_inv_cont : Continuous fun s ↦ (Y s)⁻¹ := by
    have heq : (fun s ↦ (Y s)⁻¹) = fun s ↦ ((Y s).det)⁻¹ • (Y s).adjugate := by
      ext s
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    exact (hY_cont.matrix_det.inv₀ fun s ↦ (hED.isUnit_det_Y s).ne_zero).smul
      hY_cont.matrix_adjugate
  set hg : ℝ → (Fin n → ℝ) := fun s ↦ (Y s)⁻¹.mulVec (f s)
  set hp : ℝ → (Fin n → ℝ) := fun s ↦ P.mulVec (hg s)
  set hq : ℝ → (Fin n → ℝ) := fun s ↦ (1 - P).mulVec (hg s)
  have hg_cont : Continuous hg :=
    (mulVecCLM.continuous.comp hY_inv_cont).clm_apply hf_cont
  have hp_cont : Continuous hp := (mulVecCLM P).continuous.comp hg_cont
  have hq_cont : Continuous hq := (mulVecCLM (1 - P)).continuous.comp hg_cont
  have hp_int (u : ℝ) : IntegrableOn hp (Iic u) := by
    have hp_eq (s : ℝ) : hp s = (Y 0)⁻¹.mulVec ((Y 0 * P * (Y s)⁻¹).mulVec (f s)) := by
      dsimp only [hp, hg]
      rw [Matrix.mulVec_mulVec, ← Matrix.one_mul (P * (Y s)⁻¹),
        ← Matrix.nonsing_inv_mul _ (hED.isUnit_det_Y 0), Matrix.mul_assoc,
        ← Matrix.mul_assoc (Y 0), ← Matrix.mulVec_mulVec]
    have h0_raw : IntegrableOn (fun s ↦ (Y 0 * P * (Y s)⁻¹).mulVec (f s)) (Iic 0) := by
      have hc : Continuous fun s ↦ (Y 0 * P * (Y s)⁻¹).mulVec (f s) :=
        (mulVecCLM.continuous.comp
          (continuous_const.mul hY_inv_cont)).clm_apply hf_cont
      refine ((integrableOn_exp_mul_Iic hED.h₁_pos 0).const_mul (K * R)).mono'
        hc.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs0
      calc
        ‖(Y 0 * P * (Y s)⁻¹).mulVec (f s)‖
            ≤ ‖Y 0 * P * (Y s)⁻¹‖ * ‖f s‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ (K * Real.exp (-h₁ * (0 - s))) * R := by
            gcongr
            · exact hED.bound_le s 0 hs0
            · exact hfM s
        _ = K * R * Real.exp (h₁ * s) := by ring_nf
    have h0 : IntegrableOn hp (Iic 0) := by
      have hfun : hp = fun s ↦ mulVecCLM (Y 0)⁻¹ ((Y 0 * P * (Y s)⁻¹).mulVec (f s)) :=
        funext hp_eq
      rw [hfun]
      exact (mulVecCLM (Y 0)⁻¹).integrable_comp h0_raw
    exact (h0.union hp_cont.integrableOn_uIcc).mono_set fun s hs ↦
      (le_or_gt s 0).elim Or.inl fun h ↦ Or.inr (Set.Icc_subset_uIcc ⟨h.le, hs⟩)
  have hq_int (u : ℝ) : IntegrableOn hq (Ioi u) := by
    have hq_eq (s : ℝ) : hq s = (Y 0)⁻¹.mulVec ((Y 0 * (1 - P) * (Y s)⁻¹).mulVec (f s)) := by
      dsimp only [hq, hg]
      rw [Matrix.mulVec_mulVec, ← Matrix.one_mul ((1 - P) * (Y s)⁻¹),
        ← Matrix.nonsing_inv_mul _ (hED.isUnit_det_Y 0), Matrix.mul_assoc,
        ← Matrix.mul_assoc (Y 0), ← Matrix.mulVec_mulVec]
    have h0_raw : IntegrableOn (fun s ↦ (Y 0 * (1 - P) * (Y s)⁻¹).mulVec (f s)) (Ioi 0) := by
      have hc : Continuous fun s ↦ (Y 0 * (1 - P) * (Y s)⁻¹).mulVec (f s) :=
        (mulVecCLM.continuous.comp
          (continuous_const.mul hY_inv_cont)).clm_apply hf_cont
      refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hED.h₂_pos) 0).const_mul (K * R)).mono'
        hc.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs0
      calc
        ‖(Y 0 * (1 - P) * (Y s)⁻¹).mulVec (f s)‖
            ≤ ‖Y 0 * (1 - P) * (Y s)⁻¹‖ * ‖f s‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ (K * Real.exp (-h₂ * (s - 0))) * R := by
            gcongr
            · exact hED.bound_ge s 0 (le_of_lt hs0)
            · exact hfM s
        _ = K * R * Real.exp (-h₂ * s) := by ring_nf
    have h0 : IntegrableOn hq (Ioi 0) := by
      have hfun : hq = fun s ↦ mulVecCLM (Y 0)⁻¹ ((Y 0 * (1 - P) * (Y s)⁻¹).mulVec (f s)) :=
        funext hq_eq
      rw [hfun]
      exact (mulVecCLM (Y 0)⁻¹).integrable_comp h0_raw
    exact (h0.union hq_cont.integrableOn_uIcc).mono_set fun s hs ↦
      (lt_or_ge 0 s).elim Or.inl fun h ↦ Or.inr (Set.Icc_subset_uIcc' ⟨le_of_lt hs, h⟩)
  set c₀ : Fin n → ℝ := (∫ s in Iic 0, hp s) - ∫ s in Ioi 0, hq s
  have hsol_eq (u : ℝ) :
      dichotomyGreenSol Y P f u = mulVecCLM (Y u) (c₀ + ∫ s in (0 : ℝ)..u, hg s) := by
    have h1 : (∫ s in Iic u, (Y u * P * (Y s)⁻¹).mulVec (f s)) =
        mulVecCLM (Y u) (∫ s in Iic u, hp s) := by
      have hpull : (fun s ↦ (Y u * P * (Y s)⁻¹).mulVec (f s)) =
          fun s ↦ mulVecCLM (Y u) (hp s) := by
        ext s
        rw [mulVecCLM_apply]
        dsimp only [hp, hg]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hpull, (mulVecCLM (Y u)).integral_comp_comm (hp_int u)]
    have h2 : (∫ s in Ioi u, (Y u * (1 - P) * (Y s)⁻¹).mulVec (f s)) =
        mulVecCLM (Y u) (∫ s in Ioi u, hq s) := by
      have hpull : (fun s ↦ (Y u * (1 - P) * (Y s)⁻¹).mulVec (f s)) =
          fun s ↦ mulVecCLM (Y u) (hq s) := by
        ext s
        rw [mulVecCLM_apply]
        dsimp only [hq, hg]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hpull, (mulVecCLM (Y u)).integral_comp_comm (hq_int u)]
    have hsplit_p : (∫ s in Iic u, hp s) = (∫ s in Iic 0, hp s) + ∫ s in (0 : ℝ)..u, hp s := by
      rw [← intervalIntegral.integral_Iic_sub_Iic (hp_int 0) (hp_int u), add_sub_cancel]
    have hsplit_q : (∫ s in Ioi u, hq s) = (∫ s in Ioi 0, hq s) - ∫ s in (0 : ℝ)..u, hq s := by
      rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hq_int 0) (hq_int u), sub_sub_cancel]
    have hpq_int : (∫ s in (0 : ℝ)..u, hp s) + ∫ s in (0 : ℝ)..u, hq s =
        ∫ s in (0 : ℝ)..u, hg s := by
      rw [← intervalIntegral.integral_add (hp_cont.intervalIntegrable 0 u)
        (hq_cont.intervalIntegrable 0 u)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [hp, hq]
      rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
    rw [dichotomyGreenSol_apply, h1, h2, ← map_sub, hsplit_p, hsplit_q]
    congr 1
    dsimp only [c₀]
    linear_combination hpq_int
  have hY_deriv : HasDerivAt (fun u ↦ mulVecCLM (Y u)) (mulVecCLM (A t * Y t)) t :=
    mulVecCLM.hasFDerivAt.comp_hasDerivAt t (hED.hasDerivAt_Y t)
  have hg_deriv : HasDerivAt (fun u ↦ c₀ + ∫ s in (0 : ℝ)..u, hg s) (hg t) t :=
    ((hasDerivAt_const t c₀).add
      (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt)).congr_deriv
      (zero_add _)
  refine ((hY_deriv.clm_apply hg_deriv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hsol_eq)).congr_deriv ?_
  have hterm1 : mulVecCLM (A t * Y t) (c₀ + ∫ s in (0 : ℝ)..t, hg s) =
      (A t).mulVec (dichotomyGreenSol Y P f t) := by
    rw [hsol_eq t, mulVecCLM_apply, mulVecCLM_apply, Matrix.mulVec_mulVec]
  have hterm2 : mulVecCLM (Y t) (hg t) = f t := by
    rw [mulVecCLM_apply]
    dsimp only [hg]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hED.isUnit_det_Y t), Matrix.one_mulVec]
  rw [hterm1, hterm2]

/-- **Two-dimensional diagonal hyperbolic example.**
The diagonal system `x'(t) = diag(-1, 1) x(t)` with fundamental matrix
`Y(t) = diag(exp(-t), exp(t))` and stable projection `P = diag(1, 0)` has an exponential
dichotomy with `K = 1`, `h₁ = 1`, and `h₂ = 1`. -/
theorem hasExponentialDichotomy_diagonal_two :
    HasExponentialDichotomy
      (fun _ : ℝ ↦ Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (-1 : ℝ) else 1) else 0)
      (fun t : ℝ ↦ Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then Real.exp (-t) else Real.exp t) else 0)
      (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0)
      1 1 1 := by
  set A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦
    Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (-1 : ℝ) else 1) else 0
  set Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then Real.exp (-t) else Real.exp t) else 0
  set P : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0
  have hY_det (t : ℝ) : (Y t).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [Y, ← Real.exp_add]
  have hY_inv (t : ℝ) : (Y t)⁻¹ = Y (-t) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, Matrix.mul_apply, ← Real.exp_add]
  refine
    { continuous_A := continuous_const
      hasDerivAt_Y := fun t ↦ by
        change HasDerivAt (fun s i j ↦ Y s i j) (fun i j ↦ (A t * Y t) i j) t
        rw [hasDerivAt_pi]
        intro i
        rw [hasDerivAt_pi]
        intro j
        fin_cases i <;> fin_cases j
        · simpa [A, Y, Matrix.mul_apply] using (hasDerivAt_id t).neg.exp
        · simpa [A, Y, Matrix.mul_apply] using hasDerivAt_const t (0 : ℝ)
        · simpa [A, Y, Matrix.mul_apply] using hasDerivAt_const t (0 : ℝ)
        · simpa [A, Y, Matrix.mul_apply] using (hasDerivAt_id t).exp
      isUnit_det_Y := fun t ↦ by
        rw [hY_det t]
        exact isUnit_one
      proj_idempotent := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply]
      K_pos := zero_lt_one
      h₁_pos := zero_lt_one
      h₂_pos := zero_lt_one
      bound_le := fun s t _ ↦ by
        have hmat : Y t * P * (Y s)⁻¹ =
            Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then Real.exp (-(t - s)) else 0 := by
          rw [hY_inv s]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Y, P, Matrix.mul_apply, ← Real.exp_add, sub_eq_add_neg, add_comm]
        rw [hmat, Matrix.linfty_opNorm_def]
        simp only [Fin.sum_univ_two, Matrix.of_apply, one_mul, neg_one_mul]
        rw [← Real.coe_toNNReal (Real.exp (-(t - s))) (Real.exp_pos _).le, NNReal.coe_le_coe]
        refine Finset.sup_le fun i _ ↦ ?_
        fin_cases i <;> simp [← NNReal.coe_le_coe, abs_of_pos, Real.exp_pos]
      bound_ge := fun s t _ ↦ by
        have hmat : Y t * (1 - P) * (Y s)⁻¹ =
            Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then Real.exp (-(s - t)) else 0 := by
          rw [hY_inv s]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Y, P, Matrix.mul_apply, ← Real.exp_add, sub_eq_add_neg, add_comm]
        rw [hmat, Matrix.linfty_opNorm_def]
        simp only [Fin.sum_univ_two, Matrix.of_apply, one_mul, neg_one_mul]
        rw [← Real.coe_toNNReal (Real.exp (-(s - t))) (Real.exp_pos _).le, NNReal.coe_le_coe]
        refine Finset.sup_le fun i _ ↦ ?_
        fin_cases i <;> simp [← NNReal.coe_le_coe, abs_of_pos, Real.exp_pos] }

end ExponentialDichotomy

section ScalarBackwardsGreen

/-- Scalar backward Green integral
`u(t) = ∫_t^{+∞} exp(-∫_t^s a(r) dr) f(s) ds` for the scalar nonautonomous linear equation
`u'(t) = a(t) u(t) - f(t)`. -/
@[expose] noncomputable def scalarBackwardsGreenSol (a f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, Real.exp (-∫ r in t..s, a r) * f s

/-- Unapplied definitional equation for `ODE.scalarBackwardsGreenSol`. -/
theorem scalarBackwardsGreenSol_def (a f : ℝ → ℝ) :
    scalarBackwardsGreenSol a f = fun t ↦ ∫ s in Ioi t, Real.exp (-∫ r in t..s, a r) * f s :=
  rfl

/-- Pointwise evaluation of `ODE.scalarBackwardsGreenSol`. -/
@[simp]
theorem scalarBackwardsGreenSol_apply (a f : ℝ → ℝ) (t : ℝ) :
    scalarBackwardsGreenSol a f t = ∫ s in Ioi t, Real.exp (-∫ r in t..s, a r) * f s :=
  rfl

/-- `ODE.scalarBackwardsGreenSol` vanishes for zero forcing. -/
theorem scalarBackwardsGreenSol_zero (a : ℝ → ℝ) (t : ℝ) :
    scalarBackwardsGreenSol a 0 t = 0 := by
  simp [scalarBackwardsGreenSol]

/-- **Differential equation for the scalar backward Green integral.**
If `a, f : ℝ → ℝ` are continuous, `0 < a_min ≤ a(r)` for all `r ∈ ℝ`, and `f` has bounded range,
then `u(t) = scalarBackwardsGreenSol a f t` is differentiable at every `t ∈ ℝ` and solves
`u'(t) = a(t) u(t) - f(t)`. -/
theorem hasDerivAt_scalarBackwardsGreenSol {a f : ℝ → ℝ} {a_min : ℝ}
    (ha_cont : Continuous a) (ha_min_pos : 0 < a_min) (ha_min : ∀ r : ℝ, a_min ≤ a r)
    (hf_cont : Continuous f) (hf_bdd : Bornology.IsBounded (Set.range f)) (t : ℝ) :
    HasDerivAt (scalarBackwardsGreenSol a f) (a t * scalarBackwardsGreenSol a f t - f t) t := by
  obtain ⟨R, hR⟩ := hf_bdd.subset_closedBall 0
  have hfM : ∀ s : ℝ, ‖f s‖ ≤ R := fun s ↦ by
    simpa [dist_zero_right] using hR (mem_range_self s)
  have hR_nonneg : 0 ≤ R := (norm_nonneg (f 0)).trans (hfM 0)
  set A_int : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, a r
  have hA_deriv (u : ℝ) : HasDerivAt A_int (a u) u :=
    intervalIntegral.integral_hasDerivAt_right (ha_cont.intervalIntegrable 0 u)
      (ha_cont.stronglyMeasurableAtFilter volume (𝓝 u)) ha_cont.continuousAt
  have hA_cont : Continuous A_int :=
    continuous_iff_continuousAt.2 fun u ↦ (hA_deriv u).continuousAt
  have hA_sub (u s : ℝ) : (∫ r in u..s, a r) = A_int s - A_int u := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (ha_cont.intervalIntegrable (μ := volume) 0 u)
      (ha_cont.intervalIntegrable (μ := volume) u s)
    dsimp only [A_int]
    linarith
  have hA_lower {s : ℝ} (hs : 0 ≤ s) : a_min * s ≤ A_int s := by
    have hconst : (∫ _ in (0 : ℝ)..s, a_min) = a_min * s := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm, sub_zero]
    calc
      a_min * s = ∫ _ in (0 : ℝ)..s, a_min := hconst.symm
      _ ≤ ∫ r in (0 : ℝ)..s, a r :=
            intervalIntegral.integral_mono_on hs (continuous_const.intervalIntegrable 0 s)
              (ha_cont.intervalIntegrable 0 s) fun r _ ↦ ha_min r
  set g : ℝ → ℝ := fun s ↦ Real.exp (-A_int s) * f s
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp hA_cont.neg).mul hf_cont
  have hg_int (u : ℝ) : IntegrableOn g (Ioi u) := by
    have h0 : IntegrableOn g (Ioi 0) := by
      refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha_min_pos) 0).const_mul R).mono'
        hg_cont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs0
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (-A_int s) * |f s| ≤ Real.exp (-(a_min * s)) * R := by
              gcongr
              · exact hA_lower (le_of_lt hs0)
              · simpa [Real.norm_eq_abs] using hfM s
        _ = R * Real.exp (-a_min * s) := by ring_nf
    exact (h0.union hg_cont.integrableOn_uIcc).mono_set fun s hs ↦
      (lt_or_ge 0 s).elim Or.inl fun h ↦ Or.inr (Set.Icc_subset_uIcc' ⟨le_of_lt hs, h⟩)
  have hsol_eq (u : ℝ) :
      scalarBackwardsGreenSol a f u =
        Real.exp (A_int u) * ((∫ s in Ioi 0, g s) - ∫ s in (0 : ℝ)..u, g s) := by
    have hpull : (fun s ↦ Real.exp (-∫ r in u..s, a r) * f s) =
        fun s ↦ Real.exp (A_int u) * g s := by
      ext s
      rw [hA_sub u s]
      dsimp only [g]
      have hexp : Real.exp (-(A_int s - A_int u)) =
          Real.exp (A_int u) * Real.exp (-A_int s) := by
        rw [← Real.exp_add]
        ring_nf
      linear_combination f s * hexp
    have hsplit : (∫ s in Ioi u, g s) = (∫ s in Ioi 0, g s) - ∫ s in (0 : ℝ)..u, g s := by
      rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hg_int 0) (hg_int u), sub_sub_cancel]
    rw [scalarBackwardsGreenSol_apply, hpull, integral_const_mul, hsplit]
  have hexp_deriv : HasDerivAt (fun u ↦ Real.exp (A_int u)) (a t * Real.exp (A_int t)) t := by
    simpa [mul_comm] using (hA_deriv t).exp
  have hint_deriv :
      HasDerivAt (fun u ↦ (∫ s in Ioi 0, g s) - ∫ s in (0 : ℝ)..u, g s) (-g t) t :=
    ((hasDerivAt_const t (∫ s in Ioi 0, g s)).sub
      (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt)).congr_deriv
      (zero_sub _)
  refine ((hexp_deriv.mul hint_deriv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hsol_eq)).congr_deriv ?_
  have hexp_cancel : Real.exp (A_int t) * Real.exp (-A_int t) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    a t * Real.exp (A_int t) * ((∫ s in Ioi 0, g s) - ∫ s in (0 : ℝ)..t, g s) +
        Real.exp (A_int t) * -g t
        = a t * (Real.exp (A_int t) * ((∫ s in Ioi 0, g s) - ∫ s in (0 : ℝ)..t, g s)) -
            (Real.exp (A_int t) * Real.exp (-A_int t)) * f t := by
          dsimp only [g]
          ring
    _ = a t * scalarBackwardsGreenSol a f t - f t := by
          rw [← hsol_eq t, hexp_cancel, one_mul]

/-- **Two-sided comparison bounds for the scalar backward Green integral.**
If `a, f : ℝ → ℝ` are continuous with `0 < a_min ≤ a(r) ≤ a_max` and `0 ≤ f_min ≤ f(s) ≤ f_max`
for all `r, s ∈ ℝ`, then `f_min / a_max ≤ scalarBackwardsGreenSol a f t ≤ f_max / a_min` for
every `t ∈ ℝ`. -/
theorem scalarBackwardsGreenSol_bounds_of_nonneg {a f : ℝ → ℝ} {a_min a_max f_min f_max : ℝ}
    (ha_cont : Continuous a) (ha_min_pos : 0 < a_min)
    (ha_bound : ∀ r : ℝ, a_min ≤ a r ∧ a r ≤ a_max)
    (hf_cont : Continuous f) (hf_min_nonneg : 0 ≤ f_min)
    (hf_bound : ∀ s : ℝ, f_min ≤ f s ∧ f s ≤ f_max) (t : ℝ) :
    f_min / a_max ≤ scalarBackwardsGreenSol a f t ∧
      scalarBackwardsGreenSol a f t ≤ f_max / a_min := by
  have ha_max_pos : 0 < a_max := ha_min_pos.trans_le ((ha_bound 0).1.trans (ha_bound 0).2)
  have hf_max_nonneg : 0 ≤ f_max := hf_min_nonneg.trans ((hf_bound 0).1.trans (hf_bound 0).2)
  have hint_lower : IntegrableOn (fun s : ℝ ↦ f_min * Real.exp (-a_max * (s - t))) (Ioi t) := by
    have hfun : (fun s : ℝ ↦ f_min * Real.exp (-a_max * (s - t))) =
        fun s : ℝ ↦ (f_min * Real.exp (a_max * t)) * Real.exp (-a_max * s) := by
      ext s
      have hexp : Real.exp (-a_max * (s - t)) = Real.exp (a_max * t) * Real.exp (-a_max * s) := by
        rw [← Real.exp_add]
        ring_nf
      linear_combination f_min * hexp
    rw [hfun]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha_max_pos) t).const_mul _
  have hint_upper : IntegrableOn (fun s : ℝ ↦ f_max * Real.exp (-a_min * (s - t))) (Ioi t) := by
    have hfun : (fun s : ℝ ↦ f_max * Real.exp (-a_min * (s - t))) =
        fun s : ℝ ↦ (f_max * Real.exp (a_min * t)) * Real.exp (-a_min * s) := by
      ext s
      have hexp : Real.exp (-a_min * (s - t)) = Real.exp (a_min * t) * Real.exp (-a_min * s) := by
        rw [← Real.exp_add]
        ring_nf
      linear_combination f_max * hexp
    rw [hfun]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha_min_pos) t).const_mul _
  have hmid_cont : Continuous fun s : ℝ ↦ Real.exp (-∫ r in t..s, a r) * f s := by
    have hA_cont : Continuous fun s : ℝ ↦ ∫ r in t..s, a r :=
      continuous_iff_continuousAt.2 fun s ↦
        (intervalIntegral.integral_hasDerivAt_right (ha_cont.intervalIntegrable t s)
          (ha_cont.stronglyMeasurableAtFilter volume (𝓝 s)) ha_cont.continuousAt).continuousAt
    exact (Real.continuous_exp.comp hA_cont.neg).mul hf_cont
  have hpointwise {s : ℝ} (hs : s ∈ Ioi t) :
      f_min * Real.exp (-a_max * (s - t)) ≤ Real.exp (-∫ r in t..s, a r) * f s ∧
        Real.exp (-∫ r in t..s, a r) * f s ≤ f_max * Real.exp (-a_min * (s - t)) := by
    have hts : t ≤ s := le_of_lt hs
    have h_int_lo : a_min * (s - t) ≤ ∫ r in t..s, a r := by
      calc
        a_min * (s - t) = ∫ _ in t..s, a_min := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ r in t..s, a r :=
              intervalIntegral.integral_mono_on hts (continuous_const.intervalIntegrable t s)
                (ha_cont.intervalIntegrable t s) fun r _ ↦ (ha_bound r).1
    have h_int_hi : (∫ r in t..s, a r) ≤ a_max * (s - t) := by
      calc
        (∫ r in t..s, a r) ≤ ∫ _ in t..s, a_max :=
              intervalIntegral.integral_mono_on hts (ha_cont.intervalIntegrable t s)
                (continuous_const.intervalIntegrable t s) fun r _ ↦ (ha_bound r).2
        _ = a_max * (s - t) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have h_exp_lo : Real.exp (-a_max * (s - t)) ≤ Real.exp (-∫ r in t..s, a r) :=
      Real.exp_le_exp.mpr (by linarith)
    have h_exp_hi : Real.exp (-∫ r in t..s, a r) ≤ Real.exp (-a_min * (s - t)) :=
      Real.exp_le_exp.mpr (by linarith)
    refine ⟨?_, ?_⟩
    · calc
        f_min * Real.exp (-a_max * (s - t)) ≤ f_min * Real.exp (-∫ r in t..s, a r) :=
              mul_le_mul_of_nonneg_left h_exp_lo hf_min_nonneg
        _ ≤ f s * Real.exp (-∫ r in t..s, a r) :=
              mul_le_mul_of_nonneg_right (hf_bound s).1 (Real.exp_pos _).le
        _ = Real.exp (-∫ r in t..s, a r) * f s := mul_comm _ _
    · calc
        Real.exp (-∫ r in t..s, a r) * f s ≤ Real.exp (-∫ r in t..s, a r) * f_max :=
              mul_le_mul_of_nonneg_left (hf_bound s).2 (Real.exp_pos _).le
        _ ≤ Real.exp (-a_min * (s - t)) * f_max :=
              mul_le_mul_of_nonneg_right h_exp_hi hf_max_nonneg
        _ = f_max * Real.exp (-a_min * (s - t)) := mul_comm _ _
  have hint_mid : IntegrableOn (fun s : ℝ ↦ Real.exp (-∫ r in t..s, a r) * f s) (Ioi t) := by
    refine hint_upper.mono' hmid_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h0 : 0 ≤ Real.exp (-∫ r in t..s, a r) * f s :=
      mul_nonneg (Real.exp_pos _).le (hf_min_nonneg.trans (hf_bound s).1)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact (hpointwise hs).2
  have heval_exp {c : ℝ} (hc : 0 < c) :
      (∫ s in Ioi t, Real.exp (-c * (s - t))) = c⁻¹ := by
    have hfun : (fun s : ℝ ↦ Real.exp (-c * (s - t))) =
        fun s : ℝ ↦ Real.exp (c * t) * Real.exp (-c * s) := by
      ext s
      rw [← Real.exp_add]
      ring_nf
    rw [hfun, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hc) t, neg_div_neg_eq]
    have hexp : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      Real.exp (c * t) * (Real.exp (-c * t) / c)
          = c⁻¹ * (Real.exp (c * t) * Real.exp (-c * t)) := by ring
      _ = c⁻¹ := by rw [hexp, mul_one]
  rw [scalarBackwardsGreenSol_apply]
  refine ⟨?_, ?_⟩
  · calc
      f_min / a_max = ∫ s in Ioi t, f_min * Real.exp (-a_max * (s - t)) := by
            rw [integral_const_mul, heval_exp ha_max_pos, div_eq_mul_inv]
      _ ≤ ∫ s in Ioi t, Real.exp (-∫ r in t..s, a r) * f s :=
            setIntegral_mono_on hint_lower hint_mid measurableSet_Ioi fun s hs ↦
              (hpointwise hs).1
  · calc
      (∫ s in Ioi t, Real.exp (-∫ r in t..s, a r) * f s)
          ≤ ∫ s in Ioi t, f_max * Real.exp (-a_min * (s - t)) :=
            setIntegral_mono_on hint_mid hint_upper measurableSet_Ioi fun s hs ↦
              (hpointwise hs).2
      _ = f_max / a_min := by
            rw [integral_const_mul, heval_exp ha_min_pos, div_eq_mul_inv]

/-- **Lower comparison bound for the scalar backward Green integral.**
If `a, f : ℝ → ℝ` are continuous with `0 < a_min ≤ a(r) ≤ a_max` and `0 ≤ f_min ≤ f(s) ≤ f_max`
for all `r, s ∈ ℝ`, then `f_min / a_max ≤ scalarBackwardsGreenSol a f t` for every `t ∈ ℝ`. -/
theorem div_le_scalarBackwardsGreenSol {a f : ℝ → ℝ} {a_min a_max f_min f_max : ℝ}
    (ha_cont : Continuous a) (ha_min_pos : 0 < a_min)
    (ha_bound : ∀ r : ℝ, a_min ≤ a r ∧ a r ≤ a_max)
    (hf_cont : Continuous f) (hf_min_nonneg : 0 ≤ f_min)
    (hf_bound : ∀ s : ℝ, f_min ≤ f s ∧ f s ≤ f_max) (t : ℝ) :
    f_min / a_max ≤ scalarBackwardsGreenSol a f t :=
  (scalarBackwardsGreenSol_bounds_of_nonneg ha_cont ha_min_pos ha_bound hf_cont
    hf_min_nonneg hf_bound t).1

end ScalarBackwardsGreen

end ODE

end
