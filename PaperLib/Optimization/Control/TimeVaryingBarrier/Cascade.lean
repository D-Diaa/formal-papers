module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Second-Order Cascade Time-Varying Barrier Comparison and Terminal Margin

Scalar integrating-factor comparison on compact intervals and second-order high-order control
barrier function (HOCBF) cascade invariance for time-varying and constricting barrier functions:

1. **First-order compact-interval integrating-factor comparison**:
   `PaperLib.ODE.exp_neg_mul_le_of_deriv_add_mul_nonneg` and
   `PaperLib.ODE.nonneg_of_deriv_add_mul_nonneg` derive pointwise exponential lower bounds
   `ψ a * Real.exp (-α * (t - a)) ≤ ψ t` and nonnegativity on `Set.Icc a b` from continuity on
   `Set.Icc a b` and the interior differential inequality `0 ≤ ψ' t + α * ψ t` on `Set.Ioo a b`,
   without endpoint differentiability or sign restrictions on `α` or `ψ a`. Convenience wrappers
   `PaperLib.ODE.exp_neg_mul_le_of_hasDerivWithinAt_add_mul_nonneg` and
   `PaperLib.ODE.nonneg_of_hasDerivWithinAt_add_mul_nonneg` deduce continuity and interior
   differentiability from within-interval derivatives on `Set.Icc a b`.
2. **Second-order cascade barrier invariance and prescribed-time terminal margin**:
   for the auxiliary first-order cascade function
   `PaperLib.ODE.cascadePsi1 α₁ ψ₀ ψ₀' t = ψ₀' t + α₁ * ψ₀ t` and second-order residual
   `PaperLib.ODE.cascadeResidual2 α₁ α₂ ψ₀ ψ₀' ψ₀'' t`
   (`ψ₀'' t + (α₁ + α₂) * ψ₀' t + (α₁ * α₂) * ψ₀ t`),
   we establish algebraic and differential factorization identities together with exponential lower
   bounds (`PaperLib.ODE.cascadePsi1_exp_bound`, `PaperLib.ODE.second_order_cascade_exp_bound`,
   `PaperLib.ODE.second_order_cascade_exp_bound_of_hasDerivWithinAt`), joint nonnegativity
   invariance (`PaperLib.ODE.second_order_cascade_nonneg`,
   `PaperLib.ODE.second_order_cascade_nonneg_of_hasDerivWithinAt`), and prescribed-time terminal
   margin guarantees (`PaperLib.ODE.second_order_cascade_terminal_margin`,
   `PaperLib.ODE.second_order_cascade_terminal_pos`,
   `PaperLib.ODE.second_order_cascade_terminal_margin_of_hasDerivWithinAt`) for constricting
   barriers `ψ₀ t = h (x t) + r t` satisfying `r T ≤ -δ`.
3. **Hypothesis-sharpness counterexamples**:
   `PaperLib.ODE.exists_second_order_cascade_neg_psi1_counterexample` (`ψ₀(t) = (1 - 4t)e^{-t}`)
   and `PaperLib.ODE.exists_second_order_cascade_neg_psi0_counterexample` (`ψ₀(t) = -e^{-t}`) show
   that neither initial nonnegativity hypothesis `0 ≤ cascadePsi1 α₁ ψ₀ ψ₀' a` nor `0 ≤ ψ₀ a` can
   be omitted.

## Main declarations

* `PaperLib.ODE.exp_neg_mul_le_of_deriv_add_mul_nonneg`,
  `PaperLib.ODE.nonneg_of_deriv_add_mul_nonneg`,
  `PaperLib.ODE.exp_neg_mul_le_of_hasDerivWithinAt_add_mul_nonneg`,
  `PaperLib.ODE.nonneg_of_hasDerivWithinAt_add_mul_nonneg`
* `PaperLib.ODE.cascadePsi1`, `PaperLib.ODE.cascadePsi1_def`, `PaperLib.ODE.cascadePsi1_apply`,
  `PaperLib.ODE.continuousOn_cascadePsi1`, `PaperLib.ODE.hasDerivAt_cascadePsi1`,
  `PaperLib.ODE.hasDerivWithinAt_cascadePsi1`
* `PaperLib.ODE.cascadeResidual2`, `PaperLib.ODE.cascadeResidual2_def`,
  `PaperLib.ODE.cascadeResidual2_apply`, `PaperLib.ODE.cascadeResidual2_comm`,
  `PaperLib.ODE.cascadeResidual2_eq_cascadePsi1`,
  `PaperLib.ODE.cascadeResidual2_eq_of_eq_cascadePsi1`,
  `PaperLib.ODE.cascadeResidual2_nonneg_iff_cascadePsi1`,
  `PaperLib.ODE.cascadeResidual2_eq_deriv_cascadePsi1`
* `PaperLib.ODE.cascadePsi1_exp_bound`, `PaperLib.ODE.second_order_cascade_exp_bound`,
  `PaperLib.ODE.second_order_cascade_nonneg`,
  `PaperLib.ODE.second_order_cascade_exp_bound_of_hasDerivWithinAt`,
  `PaperLib.ODE.second_order_cascade_nonneg_of_hasDerivWithinAt`
* `PaperLib.ODE.second_order_cascade_terminal_margin`,
  `PaperLib.ODE.second_order_cascade_terminal_pos`,
  `PaperLib.ODE.second_order_cascade_terminal_margin_of_hasDerivWithinAt`
* `PaperLib.ODE.exists_second_order_cascade_neg_psi1_counterexample`,
  `PaperLib.ODE.exists_second_order_cascade_neg_psi0_counterexample`
-/

public section

open Set

namespace PaperLib.ODE

/-! ### 1. First-Order Interval Integrating-Factor Comparison -/

section FirstOrderComparison

/-- Pointwise integrating-factor lower bound on a compact interval `[a, b]`: if `ψ` is continuous
on `Icc a b` and satisfies `HasDerivAt ψ (ψ' t) t` with `0 ≤ ψ' t + α * ψ t` at every interior
point `t ∈ Ioo a b`, then `ψ a * Real.exp (-α * (t - a)) ≤ ψ t` for all `t ∈ Icc a b`. No sign
condition is imposed on `α` or `ψ a`, and differentiability is not required at the endpoints. -/
theorem exp_neg_mul_le_of_deriv_add_mul_nonneg
    {a b α : ℝ} (hab : a ≤ b) {ψ ψ' : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc a b))
    (hψ' : ∀ t ∈ Ioo a b, HasDerivAt ψ (ψ' t) t)
    (hineq : ∀ t ∈ Ioo a b, 0 ≤ ψ' t + α * ψ t) :
    ∀ t ∈ Icc a b, ψ a * Real.exp (-α * (t - a)) ≤ ψ t := by
  have hg_cont : ContinuousOn (fun s ↦ ψ s * Real.exp (α * (s - a))) (Icc a b) :=
    hψ.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hg_deriv (s : ℝ) (hs : s ∈ Ioo a b) :
      HasDerivAt (fun u ↦ ψ u * Real.exp (α * (u - a)))
        ((ψ' s + α * ψ s) * Real.exp (α * (s - a))) s :=
    ((hψ' s hs).mul (((hasDerivAt_id' s).sub_const a).const_mul α).exp).congr_deriv (by ring)
  have hmono : MonotoneOn (fun s ↦ ψ s * Real.exp (α * (s - a))) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_cont
    · intro s hs
      exact (hg_deriv s (by simpa only [interior_Icc] using hs)).hasDerivWithinAt
    · intro s hs
      exact mul_nonneg (hineq s (by simpa only [interior_Icc] using hs)) (Real.exp_pos _).le
  intro t ht
  have hle := hmono (left_mem_Icc.mpr hab) ht ht.1
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-α * (t - a))).le
  have hleft : ψ a * Real.exp (α * (a - a)) * Real.exp (-α * (t - a)) =
      ψ a * Real.exp (-α * (t - a)) := by
    rw [sub_self, mul_zero, Real.exp_zero, mul_one]
  have hright : ψ t * Real.exp (α * (t - a)) * Real.exp (-α * (t - a)) = ψ t := by
    rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
  rwa [hleft, hright] at hmul

/-- Nonnegativity propagation on `[a, b]` from an interior linear differential inequality: if `ψ`
is continuous on `Icc a b`, `0 ≤ ψ a`, and `0 ≤ ψ' t + α * ψ t` on `Ioo a b`, then `0 ≤ ψ t` for
all `t ∈ Icc a b`. -/
theorem nonneg_of_deriv_add_mul_nonneg
    {a b α : ℝ} (hab : a ≤ b) {ψ ψ' : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc a b))
    (hψ' : ∀ t ∈ Ioo a b, HasDerivAt ψ (ψ' t) t)
    (hineq : ∀ t ∈ Ioo a b, 0 ≤ ψ' t + α * ψ t)
    (hψa : 0 ≤ ψ a) :
    ∀ t ∈ Icc a b, 0 ≤ ψ t := fun t ht ↦
  (mul_nonneg hψa (Real.exp_pos _).le).trans
    (exp_neg_mul_le_of_deriv_add_mul_nonneg hab hψ hψ' hineq t ht)

/-- Within-interval derivative specialization of
`PaperLib.ODE.exp_neg_mul_le_of_deriv_add_mul_nonneg`: assuming
`HasDerivWithinAt ψ (ψ' t) (Icc a b) t` across `Icc a b` supplies both continuity on `Icc a b` and
interior differentiability on `Ioo a b`. -/
theorem exp_neg_mul_le_of_hasDerivWithinAt_add_mul_nonneg
    {a b α : ℝ} (hab : a ≤ b) {ψ ψ' : ℝ → ℝ}
    (hψ' : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t)
    (hineq : ∀ t ∈ Ioo a b, 0 ≤ ψ' t + α * ψ t) :
    ∀ t ∈ Icc a b, ψ a * Real.exp (-α * (t - a)) ≤ ψ t :=
  exp_neg_mul_le_of_deriv_add_mul_nonneg hab
    (fun t ht ↦ (hψ' t ht).continuousWithinAt)
    (fun t ht ↦ (hψ' t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    hineq

/-- Within-interval derivative specialization of `PaperLib.ODE.nonneg_of_deriv_add_mul_nonneg` on
`Icc a b`. -/
theorem nonneg_of_hasDerivWithinAt_add_mul_nonneg
    {a b α : ℝ} (hab : a ≤ b) {ψ ψ' : ℝ → ℝ}
    (hψ' : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t)
    (hineq : ∀ t ∈ Ioo a b, 0 ≤ ψ' t + α * ψ t)
    (hψa : 0 ≤ ψ a) :
    ∀ t ∈ Icc a b, 0 ≤ ψ t := fun t ht ↦
  (mul_nonneg hψa (Real.exp_pos _).le).trans
    (exp_neg_mul_le_of_hasDerivWithinAt_add_mul_nonneg hab hψ' hineq t ht)

end FirstOrderComparison

/-! ### 2. Second-Order Cascade Auxiliary Barrier, Residual, and Invariance -/

section SecondOrderCascade

/-- First-order cascade auxiliary barrier `ψ₁(t) = ψ₀'(t) + α₁ * ψ₀(t)` associated with a primary
barrier trajectory `ψ₀`, its derivative `ψ₀'`, and linear gain `α₁ : ℝ`. -/
@[expose] def cascadePsi1 (α₁ : ℝ) (ψ₀ ψ₀' : ℝ → ℝ) (t : ℝ) : ℝ :=
  ψ₀' t + α₁ * ψ₀ t

/-- Function-level unfolding of `PaperLib.ODE.cascadePsi1`. -/
theorem cascadePsi1_def (α₁ : ℝ) (ψ₀ ψ₀' : ℝ → ℝ) :
    cascadePsi1 α₁ ψ₀ ψ₀' = fun t ↦ ψ₀' t + α₁ * ψ₀ t := rfl

/-- Pointwise evaluation of `PaperLib.ODE.cascadePsi1`. -/
@[simp, grind =]
theorem cascadePsi1_apply (α₁ : ℝ) (ψ₀ ψ₀' : ℝ → ℝ) (t : ℝ) :
    cascadePsi1 α₁ ψ₀ ψ₀' t = ψ₀' t + α₁ * ψ₀ t := rfl

/-- Continuity of `PaperLib.ODE.cascadePsi1 α₁ ψ₀ ψ₀'` on a set `s` from continuity of `ψ₀` and
`ψ₀'`. -/
theorem continuousOn_cascadePsi1 {α₁ : ℝ} {ψ₀ ψ₀' : ℝ → ℝ} {s : Set ℝ}
    (hψ₀ : ContinuousOn ψ₀ s) (hψ₀' : ContinuousOn ψ₀' s) :
    ContinuousOn (cascadePsi1 α₁ ψ₀ ψ₀') s :=
  hψ₀'.add (continuousOn_const.mul hψ₀)

/-- Pointwise derivative of `PaperLib.ODE.cascadePsi1 α₁ ψ₀ ψ₀'` at `t` from derivatives of `ψ₀`
and `ψ₀'`. -/
theorem hasDerivAt_cascadePsi1 {α₁ t : ℝ} {ψ₀ ψ₀' ψ₀'' : ℝ → ℝ}
    (hψ₀ : HasDerivAt ψ₀ (ψ₀' t) t) (hψ₀' : HasDerivAt ψ₀' (ψ₀'' t) t) :
    HasDerivAt (cascadePsi1 α₁ ψ₀ ψ₀') (ψ₀'' t + α₁ * ψ₀' t) t :=
  hψ₀'.add (hψ₀.const_mul α₁)

/-- Within-set derivative of `PaperLib.ODE.cascadePsi1 α₁ ψ₀ ψ₀'` at `t` from within-set
derivatives of `ψ₀` and `ψ₀'`. -/
theorem hasDerivWithinAt_cascadePsi1 {α₁ t : ℝ} {ψ₀ ψ₀' ψ₀'' : ℝ → ℝ} {s : Set ℝ}
    (hψ₀ : HasDerivWithinAt ψ₀ (ψ₀' t) s t) (hψ₀' : HasDerivWithinAt ψ₀' (ψ₀'' t) s t) :
    HasDerivWithinAt (cascadePsi1 α₁ ψ₀ ψ₀') (ψ₀'' t + α₁ * ψ₀' t) s t :=
  hψ₀'.add (hψ₀.const_mul α₁)

/-- Second-order cascade barrier residual
`ψ₀''(t) + (α₁ + α₂) * ψ₀'(t) + (α₁ * α₂) * ψ₀(t)` for cascade gains `α₁, α₂ : ℝ`. -/
@[expose] def cascadeResidual2 (α₁ α₂ : ℝ) (ψ₀ ψ₀' ψ₀'' : ℝ → ℝ) (t : ℝ) : ℝ :=
  ψ₀'' t + (α₁ + α₂) * ψ₀' t + α₁ * α₂ * ψ₀ t

/-- Function-level unfolding of `PaperLib.ODE.cascadeResidual2`. -/
theorem cascadeResidual2_def (α₁ α₂ : ℝ) (ψ₀ ψ₀' ψ₀'' : ℝ → ℝ) :
    cascadeResidual2 α₁ α₂ ψ₀ ψ₀' ψ₀'' =
      fun t ↦ ψ₀'' t + (α₁ + α₂) * ψ₀' t + α₁ * α₂ * ψ₀ t := rfl

/-- Pointwise evaluation of `PaperLib.ODE.cascadeResidual2`. -/
@[simp, grind =]
theorem cascadeResidual2_apply (α₁ α₂ : ℝ) (ψ₀ ψ₀' ψ₀'' : ℝ → ℝ) (t : ℝ) :
    cascadeResidual2 α₁ α₂ ψ₀ ψ₀' ψ₀'' t =
      ψ₀'' t + (α₁ + α₂) * ψ₀' t + α₁ * α₂ * ψ₀ t := rfl

/-- Symmetry of `PaperLib.ODE.cascadeResidual2` under swapping the cascade gains `α₁` and `α₂`. -/
theorem cascadeResidual2_comm (α₁ α₂ : ℝ) (ψ₀ ψ₀' ψ₀'' : ℝ → ℝ) (t : ℝ) :
    cascadeResidual2 α₁ α₂ ψ₀ ψ₀' ψ₀'' t = cascadeResidual2 α₂ α₁ ψ₀ ψ₀' ψ₀'' t := by
  simp only [cascadeResidual2_apply, add_comm α₁ α₂, mul_comm α₁ α₂]

/-- Cascade factorization identifying `PaperLib.ODE.cascadeResidual2 α₁ α₂ ψ₀ ψ₀' ψ₀'' t` with
`(ψ₀'' t + α₁ * ψ₀' t) + α₂ * cascadePsi1 α₁ ψ₀ ψ₀' t`. -/
theorem cascadeResidual2_eq_cascadePsi1 (α₁ α₂ : ℝ) (ψ₀ ψ₀' ψ₀'' : ℝ → ℝ) (t : ℝ) :
    cascadeResidual2 α₁ α₂ ψ₀ ψ₀' ψ₀'' t =
      (ψ₀'' t + α₁ * ψ₀' t) + α₂ * cascadePsi1 α₁ ψ₀ ψ₀' t := by
  simp only [cascadeResidual2_apply, cascadePsi1_apply]
  ring

/-- Cascade factorization in terms of any function `ψ₁` agreeing at `t` with
`PaperLib.ODE.cascadePsi1 α₁ ψ₀ ψ₀' t`. -/
theorem cascadeResidual2_eq_of_eq_cascadePsi1 {α₁ α₂ : ℝ} {ψ₀ ψ₀' ψ₀'' ψ₁ : ℝ → ℝ} {t : ℝ}
    (hψ₁ : ψ₁ t = cascadePsi1 α₁ ψ₀ ψ₀' t) :
    cascadeResidual2 α₁ α₂ ψ₀ ψ₀' ψ₀'' t = ψ₀'' t + α₁ * ψ₀' t + α₂ * ψ₁ t := by
  rw [hψ₁, cascadeResidual2_eq_cascadePsi1]

/-- Equivalence of nonnegativity of `PaperLib.ODE.cascadeResidual2` with the first-order barrier
condition `0 ≤ (ψ₀'' t + α₁ * ψ₀' t) + α₂ * cascadePsi1 α₁ ψ₀ ψ₀' t`. -/
theorem cascadeResidual2_nonneg_iff_cascadePsi1 {α₁ α₂ : ℝ} {ψ₀ ψ₀' ψ₀'' : ℝ → ℝ} {t : ℝ} :
    0 ≤ cascadeResidual2 α₁ α₂ ψ₀ ψ₀' ψ₀'' t ↔
      0 ≤ (ψ₀'' t + α₁ * ψ₀' t) + α₂ * cascadePsi1 α₁ ψ₀ ψ₀' t := by
  rw [cascadeResidual2_eq_cascadePsi1]

/-- Differential form of the second-order cascade residual: when `ψ₀` has derivative `ψ₀' t`,
`ψ₀'` has derivative `ψ₀'' t`, and `cascadePsi1 α₁ ψ₀ ψ₀'` has derivative `ψ₁' t` at `t`, the
residual equals `ψ₁' t + α₂ * cascadePsi1 α₁ ψ₀ ψ₀' t`. -/
theorem cascadeResidual2_eq_deriv_cascadePsi1 {α₁ α₂ t : ℝ} {ψ₀ ψ₀' ψ₀'' ψ₁' : ℝ → ℝ}
    (hψ₀ : HasDerivAt ψ₀ (ψ₀' t) t) (hψ₀' : HasDerivAt ψ₀' (ψ₀'' t) t)
    (hψ₁' : HasDerivAt (cascadePsi1 α₁ ψ₀ ψ₀') (ψ₁' t) t) :
    cascadeResidual2 α₁ α₂ ψ₀ ψ₀' ψ₀'' t = ψ₁' t + α₂ * cascadePsi1 α₁ ψ₀ ψ₀' t := by
  rw [cascadeResidual2_eq_cascadePsi1, (hasDerivAt_cascadePsi1 hψ₀ hψ₀').unique hψ₁']

/-- Exponential lower bound on the auxiliary barrier `PaperLib.ODE.cascadePsi1 α₁ ψ₀ ψ₀'` across
`[a, b]` from nonnegativity of the second-order cascade residual on `Ioo a b`, without any sign
restriction on `ψ₀ a`, `cascadePsi1 α₁ ψ₀ ψ₀' a`, `α₁`, or `α₂`. -/
theorem cascadePsi1_exp_bound
    {a b α₁ α₂ : ℝ} (hab : a ≤ b) {ψ₀ ψ₀' ψ₀'' : ℝ → ℝ}
    (hcont1 : ContinuousOn (cascadePsi1 α₁ ψ₀ ψ₀') (Icc a b))
    (hd0 : ∀ t ∈ Ioo a b, HasDerivAt ψ₀ (ψ₀' t) t)
    (hd1 : ∀ t ∈ Ioo a b, HasDerivAt ψ₀' (ψ₀'' t) t)
    (hres : ∀ t ∈ Ioo a b, 0 ≤ cascadeResidual2 α₁ α₂ ψ₀ ψ₀' ψ₀'' t) :
    ∀ t ∈ Icc a b,
      cascadePsi1 α₁ ψ₀ ψ₀' a * Real.exp (-α₂ * (t - a)) ≤ cascadePsi1 α₁ ψ₀ ψ₀' t :=
  exp_neg_mul_le_of_deriv_add_mul_nonneg hab hcont1
    (fun t ht ↦ hasDerivAt_cascadePsi1 (hd0 t ht) (hd1 t ht))
    (fun t ht ↦ cascadeResidual2_nonneg_iff_cascadePsi1.mp (hres t ht))

/-- Second-order cascade exponential lower bound: if `ψ₀` and `cascadePsi1 α₁ ψ₀ ψ₀'` are
continuous on `Icc a b`, `ψ₀` and `ψ₀'` have interior derivatives `ψ₀'` and `ψ₀''` on `Ioo a b`
with `0 ≤ cascadeResidual2 α₁ α₂ ψ₀ ψ₀' ψ₀'' t`, and `0 ≤ cascadePsi1 α₁ ψ₀ ψ₀' a`, then on all of
`Icc a b` the auxiliary barrier remains nonnegative and `ψ₀ a * Real.exp (-α₁ * (t - a)) ≤ ψ₀ t`. -/
theorem second_order_cascade_exp_bound
    {a b α₁ α₂ : ℝ} (hab : a ≤ b) {ψ₀ ψ₀' ψ₀'' : ℝ → ℝ}
    (hcont0 : ContinuousOn ψ₀ (Icc a b))
    (hcont1 : ContinuousOn (cascadePsi1 α₁ ψ₀ ψ₀') (Icc a b))
    (hd0 : ∀ t ∈ Ioo a b, HasDerivAt ψ₀ (ψ₀' t) t)
    (hd1 : ∀ t ∈ Ioo a b, HasDerivAt ψ₀' (ψ₀'' t) t)
    (hres : ∀ t ∈ Ioo a b, 0 ≤ cascadeResidual2 α₁ α₂ ψ₀ ψ₀' ψ₀'' t)
    (hinit1 : 0 ≤ cascadePsi1 α₁ ψ₀ ψ₀' a) :
    ∀ t ∈ Icc a b,
      0 ≤ cascadePsi1 α₁ ψ₀ ψ₀' t ∧ ψ₀ a * Real.exp (-α₁ * (t - a)) ≤ ψ₀ t := by
  have hψ₁_nonneg : ∀ t ∈ Icc a b, 0 ≤ cascadePsi1 α₁ ψ₀ ψ₀' t := fun t ht ↦
    (mul_nonneg hinit1 (Real.exp_pos _).le).trans
      (cascadePsi1_exp_bound hab hcont1 hd0 hd1 hres t ht)
  have hψ₀_bound : ∀ t ∈ Icc a b, ψ₀ a * Real.exp (-α₁ * (t - a)) ≤ ψ₀ t :=
    exp_neg_mul_le_of_deriv_add_mul_nonneg hab hcont0 hd0
      (fun t ht ↦ hψ₁_nonneg t (Ioo_subset_Icc_self ht))
  exact fun t ht ↦ ⟨hψ₁_nonneg t ht, hψ₀_bound t ht⟩

/-- Second-order cascade forward invariance: if `ψ₀` and `cascadePsi1 α₁ ψ₀ ψ₀'` are continuous on
`Icc a b`, `ψ₀` and `ψ₀'` have interior derivatives `ψ₀'` and `ψ₀''` on `Ioo a b` with
`0 ≤ cascadeResidual2 α₁ α₂ ψ₀ ψ₀' ψ₀'' t`, and both `0 ≤ ψ₀ a` and `0 ≤ cascadePsi1 α₁ ψ₀ ψ₀' a`,
then `0 ≤ ψ₀ t` and `0 ≤ cascadePsi1 α₁ ψ₀ ψ₀' t` for all `t ∈ Icc a b`. -/
theorem second_order_cascade_nonneg
    {a b α₁ α₂ : ℝ} (hab : a ≤ b) {ψ₀ ψ₀' ψ₀'' : ℝ → ℝ}
    (hcont0 : ContinuousOn ψ₀ (Icc a b))
    (hcont1 : ContinuousOn (cascadePsi1 α₁ ψ₀ ψ₀') (Icc a b))
    (hd0 : ∀ t ∈ Ioo a b, HasDerivAt ψ₀ (ψ₀' t) t)
    (hd1 : ∀ t ∈ Ioo a b, HasDerivAt ψ₀' (ψ₀'' t) t)
    (hres : ∀ t ∈ Ioo a b, 0 ≤ cascadeResidual2 α₁ α₂ ψ₀ ψ₀' ψ₀'' t)
    (hinit0 : 0 ≤ ψ₀ a)
    (hinit1 : 0 ≤ cascadePsi1 α₁ ψ₀ ψ₀' a) :
    ∀ t ∈ Icc a b, 0 ≤ ψ₀ t ∧ 0 ≤ cascadePsi1 α₁ ψ₀ ψ₀' t := by
  intro t ht
  obtain ⟨h₁, h₀⟩ := second_order_cascade_exp_bound hab hcont0 hcont1 hd0 hd1 hres hinit1 t ht
  exact ⟨(mul_nonneg hinit0 (Real.exp_pos _).le).trans h₀, h₁⟩

/-- Within-interval derivative specialization of `PaperLib.ODE.second_order_cascade_exp_bound` on
`Icc a b`. -/
theorem second_order_cascade_exp_bound_of_hasDerivWithinAt
    {a b α₁ α₂ : ℝ} (hab : a ≤ b) {ψ₀ ψ₀' ψ₀'' : ℝ → ℝ}
    (hd0 : ∀ t ∈ Icc a b, HasDerivWithinAt ψ₀ (ψ₀' t) (Icc a b) t)
    (hd1 : ∀ t ∈ Icc a b, HasDerivWithinAt ψ₀' (ψ₀'' t) (Icc a b) t)
    (hres : ∀ t ∈ Ioo a b, 0 ≤ cascadeResidual2 α₁ α₂ ψ₀ ψ₀' ψ₀'' t)
    (hinit1 : 0 ≤ cascadePsi1 α₁ ψ₀ ψ₀' a) :
    ∀ t ∈ Icc a b,
      0 ≤ cascadePsi1 α₁ ψ₀ ψ₀' t ∧ ψ₀ a * Real.exp (-α₁ * (t - a)) ≤ ψ₀ t := by
  have hcont0 : ContinuousOn ψ₀ (Icc a b) := fun t ht ↦ (hd0 t ht).continuousWithinAt
  have hcont0' : ContinuousOn ψ₀' (Icc a b) := fun t ht ↦ (hd1 t ht).continuousWithinAt
  exact second_order_cascade_exp_bound hab hcont0 (continuousOn_cascadePsi1 hcont0 hcont0')
    (fun t ht ↦ (hd0 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht ↦ (hd1 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    hres hinit1

/-- Within-interval derivative specialization of `PaperLib.ODE.second_order_cascade_nonneg` on
`Icc a b`. -/
theorem second_order_cascade_nonneg_of_hasDerivWithinAt
    {a b α₁ α₂ : ℝ} (hab : a ≤ b) {ψ₀ ψ₀' ψ₀'' : ℝ → ℝ}
    (hd0 : ∀ t ∈ Icc a b, HasDerivWithinAt ψ₀ (ψ₀' t) (Icc a b) t)
    (hd1 : ∀ t ∈ Icc a b, HasDerivWithinAt ψ₀' (ψ₀'' t) (Icc a b) t)
    (hres : ∀ t ∈ Ioo a b, 0 ≤ cascadeResidual2 α₁ α₂ ψ₀ ψ₀' ψ₀'' t)
    (hinit0 : 0 ≤ ψ₀ a)
    (hinit1 : 0 ≤ cascadePsi1 α₁ ψ₀ ψ₀' a) :
    ∀ t ∈ Icc a b, 0 ≤ ψ₀ t ∧ 0 ≤ cascadePsi1 α₁ ψ₀ ψ₀' t := by
  intro t ht
  obtain ⟨h₁, h₀⟩ :=
    second_order_cascade_exp_bound_of_hasDerivWithinAt hab hd0 hd1 hres hinit1 t ht
  exact ⟨(mul_nonneg hinit0 (Real.exp_pos _).le).trans h₀, h₁⟩

/-- Prescribed-time terminal barrier margin under a second-order constricting cascade: for a
barrier `h : E → ℝ`, state trajectory `x : ℝ → E`, and schedule `r : ℝ → ℝ`, if
`ψ₀(t) = h (x t) + r t` satisfies the hypotheses of `PaperLib.ODE.second_order_cascade_nonneg` on
`[0, T]` (`0 ≤ T`) and `r T ≤ -δ`, then `δ ≤ h (x T)`. -/
theorem second_order_cascade_terminal_margin
    {E : Type*} {h : E → ℝ} {x : ℝ → E} {r ψ₀' ψ₀'' : ℝ → ℝ} {T α₁ α₂ δ : ℝ}
    (hT : 0 ≤ T)
    (hcont0 : ContinuousOn (fun t ↦ h (x t) + r t) (Icc 0 T))
    (hcont1 : ContinuousOn (cascadePsi1 α₁ (fun t ↦ h (x t) + r t) ψ₀') (Icc 0 T))
    (hd0 : ∀ t ∈ Ioo 0 T, HasDerivAt (fun t ↦ h (x t) + r t) (ψ₀' t) t)
    (hd1 : ∀ t ∈ Ioo 0 T, HasDerivAt ψ₀' (ψ₀'' t) t)
    (hres : ∀ t ∈ Ioo 0 T, 0 ≤ cascadeResidual2 α₁ α₂ (fun t ↦ h (x t) + r t) ψ₀' ψ₀'' t)
    (hinit0 : 0 ≤ h (x 0) + r 0)
    (hinit1 : 0 ≤ cascadePsi1 α₁ (fun t ↦ h (x t) + r t) ψ₀' 0)
    (hrT : r T ≤ -δ) :
    δ ≤ h (x T) := by
  have hT_nonneg :=
    (second_order_cascade_nonneg hT hcont0 hcont1 hd0 hd1 hres hinit0 hinit1 T
      (right_mem_Icc.mpr hT)).1
  linarith

/-- Under the hypotheses of `PaperLib.ODE.second_order_cascade_terminal_margin`, a strictly
positive terminal schedule margin `0 < δ` with `r T ≤ -δ` forces strict interior entry
`0 < h (x T)` at the deadline `T`. -/
theorem second_order_cascade_terminal_pos
    {E : Type*} {h : E → ℝ} {x : ℝ → E} {r ψ₀' ψ₀'' : ℝ → ℝ} {T α₁ α₂ δ : ℝ}
    (hT : 0 ≤ T)
    (hcont0 : ContinuousOn (fun t ↦ h (x t) + r t) (Icc 0 T))
    (hcont1 : ContinuousOn (cascadePsi1 α₁ (fun t ↦ h (x t) + r t) ψ₀') (Icc 0 T))
    (hd0 : ∀ t ∈ Ioo 0 T, HasDerivAt (fun t ↦ h (x t) + r t) (ψ₀' t) t)
    (hd1 : ∀ t ∈ Ioo 0 T, HasDerivAt ψ₀' (ψ₀'' t) t)
    (hres : ∀ t ∈ Ioo 0 T, 0 ≤ cascadeResidual2 α₁ α₂ (fun t ↦ h (x t) + r t) ψ₀' ψ₀'' t)
    (hinit0 : 0 ≤ h (x 0) + r 0)
    (hinit1 : 0 ≤ cascadePsi1 α₁ (fun t ↦ h (x t) + r t) ψ₀' 0)
    (hrT : r T ≤ -δ) (hδ : 0 < δ) :
    0 < h (x T) :=
  hδ.trans_le
    (second_order_cascade_terminal_margin hT hcont0 hcont1 hd0 hd1 hres hinit0 hinit1 hrT)

/-- Within-interval derivative specialization of
`PaperLib.ODE.second_order_cascade_terminal_margin` on `[0, T]`. -/
theorem second_order_cascade_terminal_margin_of_hasDerivWithinAt
    {E : Type*} {h : E → ℝ} {x : ℝ → E} {r ψ₀' ψ₀'' : ℝ → ℝ} {T α₁ α₂ δ : ℝ}
    (hT : 0 ≤ T)
    (hd0 : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t ↦ h (x t) + r t) (ψ₀' t) (Icc 0 T) t)
    (hd1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ₀' (ψ₀'' t) (Icc 0 T) t)
    (hres : ∀ t ∈ Ioo 0 T, 0 ≤ cascadeResidual2 α₁ α₂ (fun t ↦ h (x t) + r t) ψ₀' ψ₀'' t)
    (hinit0 : 0 ≤ h (x 0) + r 0)
    (hinit1 : 0 ≤ cascadePsi1 α₁ (fun t ↦ h (x t) + r t) ψ₀' 0)
    (hrT : r T ≤ -δ) :
    δ ≤ h (x T) := by
  have hT_nonneg :=
    (second_order_cascade_nonneg_of_hasDerivWithinAt hT hd0 hd1 hres hinit0 hinit1 T
      (right_mem_Icc.mpr hT)).1
  linarith

end SecondOrderCascade

/-! ### 3. Hypothesis-Sharpness Counterexamples -/

section Counterexamples

private lemma hasDerivAt_affine_mul_exp_neg (c d t : ℝ) :
    HasDerivAt (fun s ↦ (c + d * s) * Real.exp (-s)) ((d - c - d * t) * Real.exp (-t)) t := by
  have hlin : HasDerivAt (fun s ↦ c + d * s) d t := by
    simpa only [mul_one, zero_add] using ((hasDerivAt_id' t).const_mul d).const_add c
  have hexp : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa only [Pi.neg_apply, mul_neg_one] using (hasDerivAt_id' t).neg.exp
  exact (hlin.mul hexp).congr_deriv (by ring)

/-- Sharpness of `0 ≤ cascadePsi1 α₁ ψ₀ ψ₀' a` in `PaperLib.ODE.second_order_cascade_nonneg`:
there exist smooth functions `ψ₀, ψ₀', ψ₀'' : ℝ → ℝ` on `[0, 1]` (explicitly
`ψ₀(t) = (1 - 4t)e^{-t}`) with `0 < ψ₀ 0` and
`∀ t ∈ Ioo 0 1, 0 ≤ cascadeResidual2 1 1 ψ₀ ψ₀' ψ₀'' t`, yet `cascadePsi1 1 ψ₀ ψ₀' 0 < 0` and `ψ₀`
becomes strictly negative on `Icc 0 1`. -/
theorem exists_second_order_cascade_neg_psi1_counterexample :
    ∃ ψ₀ ψ₀' ψ₀'' : ℝ → ℝ,
      ContinuousOn ψ₀ (Icc 0 1) ∧
      ContinuousOn (cascadePsi1 1 ψ₀ ψ₀') (Icc 0 1) ∧
      (∀ t ∈ Ioo 0 1, HasDerivAt ψ₀ (ψ₀' t) t) ∧
      (∀ t ∈ Ioo 0 1, HasDerivAt ψ₀' (ψ₀'' t) t) ∧
      (∀ t ∈ Ioo 0 1, 0 ≤ cascadeResidual2 1 1 ψ₀ ψ₀' ψ₀'' t) ∧
      0 < ψ₀ 0 ∧
      cascadePsi1 1 ψ₀ ψ₀' 0 < 0 ∧
      ∃ t ∈ Icc (0 : ℝ) 1, ψ₀ t < 0 := by
  let ψ₀ : ℝ → ℝ := fun t ↦ (1 + (-4) * t) * Real.exp (-t)
  let ψ₀' : ℝ → ℝ := fun t ↦ (-5 + 4 * t) * Real.exp (-t)
  let ψ₀'' : ℝ → ℝ := fun t ↦ (9 + (-4) * t) * Real.exp (-t)
  have hd0 (t : ℝ) : HasDerivAt ψ₀ (ψ₀' t) t :=
    (hasDerivAt_affine_mul_exp_neg 1 (-4) t).congr_deriv (by dsimp [ψ₀']; ring)
  have hd1 (t : ℝ) : HasDerivAt ψ₀' (ψ₀'' t) t :=
    (hasDerivAt_affine_mul_exp_neg (-5) 4 t).congr_deriv (by dsimp [ψ₀'']; ring)
  refine ⟨ψ₀, ψ₀', ψ₀'',
    fun t _ ↦ (hd0 t).continuousAt.continuousWithinAt,
    continuousOn_cascadePsi1 (fun t _ ↦ (hd0 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd1 t).continuousAt.continuousWithinAt),
    fun t _ ↦ hd0 t, fun t _ ↦ hd1 t, ?_, ?_, ?_, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  · intro t _
    have heq : cascadeResidual2 1 1 ψ₀ ψ₀' ψ₀'' t = 0 := by
      simp only [cascadeResidual2_apply, ψ₀, ψ₀', ψ₀'']
      ring
    exact heq.ge
  · simp [ψ₀]
  · simp [ψ₀, ψ₀']
  · have hexp : 0 < Real.exp (-1 : ℝ) := Real.exp_pos (-1)
    have hval : ψ₀ 1 = -3 * Real.exp (-1) := by dsimp [ψ₀]; ring
    linarith

/-- Sharpness of `0 ≤ ψ₀ a` in `PaperLib.ODE.second_order_cascade_nonneg`: there exist smooth
functions `ψ₀, ψ₀', ψ₀'' : ℝ → ℝ` on `[0, 1]` (explicitly `ψ₀(t) = -e^{-t}`) with
`0 ≤ cascadePsi1 1 ψ₀ ψ₀' 0` and `∀ t ∈ Ioo 0 1, 0 ≤ cascadeResidual2 1 1 ψ₀ ψ₀' ψ₀'' t`, yet
`ψ₀ 0 < 0` and `ψ₀ t < 0` throughout `Icc 0 1`. -/
theorem exists_second_order_cascade_neg_psi0_counterexample :
    ∃ ψ₀ ψ₀' ψ₀'' : ℝ → ℝ,
      ContinuousOn ψ₀ (Icc 0 1) ∧
      ContinuousOn (cascadePsi1 1 ψ₀ ψ₀') (Icc 0 1) ∧
      (∀ t ∈ Ioo 0 1, HasDerivAt ψ₀ (ψ₀' t) t) ∧
      (∀ t ∈ Ioo 0 1, HasDerivAt ψ₀' (ψ₀'' t) t) ∧
      (∀ t ∈ Ioo 0 1, 0 ≤ cascadeResidual2 1 1 ψ₀ ψ₀' ψ₀'' t) ∧
      0 ≤ cascadePsi1 1 ψ₀ ψ₀' 0 ∧
      ψ₀ 0 < 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ψ₀ t < 0 := by
  let ψ₀ : ℝ → ℝ := fun t ↦ (-1 + 0 * t) * Real.exp (-t)
  let ψ₀' : ℝ → ℝ := fun t ↦ (1 + 0 * t) * Real.exp (-t)
  let ψ₀'' : ℝ → ℝ := fun t ↦ (-1 + 0 * t) * Real.exp (-t)
  have hd0 (t : ℝ) : HasDerivAt ψ₀ (ψ₀' t) t :=
    (hasDerivAt_affine_mul_exp_neg (-1) 0 t).congr_deriv (by dsimp [ψ₀']; ring)
  have hd1 (t : ℝ) : HasDerivAt ψ₀' (ψ₀'' t) t :=
    (hasDerivAt_affine_mul_exp_neg 1 0 t).congr_deriv (by dsimp [ψ₀'']; ring)
  refine ⟨ψ₀, ψ₀', ψ₀'',
    fun t _ ↦ (hd0 t).continuousAt.continuousWithinAt,
    continuousOn_cascadePsi1 (fun t _ ↦ (hd0 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd1 t).continuousAt.continuousWithinAt),
    fun t _ ↦ hd0 t, fun t _ ↦ hd1 t, ?_, ?_, ?_, ?_⟩
  · intro t _
    have heq : cascadeResidual2 1 1 ψ₀ ψ₀' ψ₀'' t = 0 := by
      simp only [cascadeResidual2_apply, ψ₀, ψ₀', ψ₀'']
      ring
    exact heq.ge
  · simp [ψ₀, ψ₀']
  · simp [ψ₀]
  · intro t _
    simpa [ψ₀] using Real.exp_pos (-t)

end Counterexamples

end PaperLib.ODE
