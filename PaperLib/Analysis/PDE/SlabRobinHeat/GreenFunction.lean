module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# One-Dimensional Two-Sided Robin Sturm--Liouville Green's Function on a Finite Slab

This module develops the closed-form 1D Green's function $G(z, z'; \beta)$ of the shifted
Sturm--Liouville operator $-\frac{\mathrm{d}^2}{\mathrm{d}z^2} + \beta^2$ on the slab $[0, w]$
subject to two-sided Robin (Newton cooling) boundary conditions
$$u'(0) = H_1 u(0), \qquad u'(w) = -H_2 u(w).$$
Using the symmetric factored form without division by $\beta - H_1$ or $\beta - H_2$,
$$G(z, z'; \beta) =
  \frac{\bigl((\beta + H_1) e^{\beta z_<} + (\beta - H_1) e^{-\beta z_<}\bigr)
        \bigl((\beta + H_2) e^{\beta (w - z_>)} + (\beta - H_2) e^{-\beta (w - z_>)}\bigr)}
       {2\beta \bigl((\beta + H_1)(\beta + H_2) e^{\beta w}
        - (\beta - H_1)(\beta - H_2) e^{-\beta w}\bigr)},$$
where $z_< = \min(z, z')$ and $z_> = \max(z, z')$, the formula avoids removable coordinate
singularities at $\beta = \pm H_1, \pm H_2$ and cleanly supports both complex spectral parameters
and real Laplace/Helmholtz parameters.

## Main declarations

* `PDE.robinCharacteristicDenom`: symmetric characteristic denominator
  $\Delta(\beta) = 2\beta\bigl((\beta+H_1)(\beta+H_2)e^{\beta w}
  - (\beta-H_1)(\beta-H_2)e^{-\beta w}\bigr)$.
* `PDE.robinIntervalGreen`, `PDE.robinIntervalGreenReal`,
  `PDE.robinIntervalGreen_ofReal`: complex and real two-sided Robin Green's functions.
* `PDE.robinIntervalGreen_symm`, `PDE.robinIntervalGreen_neg_param`: spatial
  symmetry $G(z, z'; \beta) = G(z', z; \beta)$ and branch-cut parity
  $G(z, z'; -\beta) = G(z, z'; \beta)$.
* `PDE.hasDerivAt_robinIntervalGreen_right`,
  `PDE.hasDerivAt_robinIntervalGreen_left`,
  `PDE.deriv_deriv_robinIntervalGreen`: piecewise smoothness and second-order ODE
  $\partial_z^2 G = \beta^2 G$ away from $z = z'$.
* `PDE.continuous_robinIntervalGreen`,
  `PDE.tendsto_deriv_robinIntervalGreen_jump`,
  `PDE.tendsto_deriv_robinIntervalGreen_symmetric_jump`: continuity across $z = z'$ and
  exact unit jump $\partial_z G(z'^+, z') - \partial_z G(z'^-, z') = -1$.
* `PDE.deriv_robinIntervalGreen_zero`,
  `PDE.deriv_robinIntervalGreen_width`: exact Robin boundary conditions at $z = 0$ and
  $z = w$.
* `PDE.tendsto_robinIntervalGreen_nhds_zero`,
  `PDE.tendsto_robinIntervalGreenReal_thinSlab_limit`,
  `PDE.tendsto_robinIntervalGreenReal_thickSlab`: removable singularity at $\beta = 0$,
  thin-slab ($w \to 0^+$) limit, and thick-slab ($w \to \infty$) free-space limit.
* `PDE.robinIntervalGreenReal_pos`, `PDE.robinIntervalGreenReal_scaled_pos`:
  strict positivity of the real Robin Green's function on $[0, w] \times [0, w]$.
-/

@[expose] public section

namespace PDE

open Filter Set TopologicalSpace
open scoped Topology

/-! ### 1. Definitions and Algebraic Identities -/

/-- Symmetric characteristic denominator
$\Delta(\beta) = 2\beta \bigl((\beta + H_1)(\beta + H_2) e^{\beta w}
- (\beta - H_1)(\beta - H_2) e^{-\beta w}\bigr)$
of the two-sided Robin Sturm--Liouville problem on $[0, w]$. -/
noncomputable def robinCharacteristicDenom (w H₁ H₂ : ℝ) (β : ℂ) : ℂ :=
  2 * β *
    ((β + H₁) * (β + H₂) * Complex.exp (β * w) -
      (β - H₁) * (β - H₂) * Complex.exp (-β * w))

theorem robinCharacteristicDenom_def (w H₁ H₂ : ℝ) (β : ℂ) :
    robinCharacteristicDenom w H₁ H₂ β =
      2 * β *
        ((β + H₁) * (β + H₂) * Complex.exp (β * w) -
          (β - H₁) * (β - H₂) * Complex.exp (-β * w)) := rfl

/-- Complex-parameter 1D two-sided Robin Green's function on $[0, w]$ for
$-\frac{\mathrm{d}^2}{\mathrm{d}z^2} + \beta^2$ with boundary conditions
$u'(0) = H_1 u(0)$ and $u'(w) = -H_2 u(w)$. -/
noncomputable def robinIntervalGreen (w H₁ H₂ : ℝ) (β : ℂ) (z z' : ℝ) : ℂ :=
  let zMax : ℂ := ((max z z' : ℝ) : ℂ)
  let zMin : ℂ := ((min z z' : ℝ) : ℂ)
  let num : ℂ :=
    ((β + H₁) * Complex.exp (β * zMin) + (β - H₁) * Complex.exp (-β * zMin)) *
      ((β + H₂) * Complex.exp (β * (w - zMax)) + (β - H₂) * Complex.exp (-β * (w - zMax)))
  num / robinCharacteristicDenom w H₁ H₂ β

theorem robinIntervalGreen_def (w H₁ H₂ : ℝ) (β : ℂ) (z z' : ℝ) :
    robinIntervalGreen w H₁ H₂ β z z' =
      (((β + H₁) * Complex.exp (β * (min z z' : ℝ)) +
          (β - H₁) * Complex.exp (-β * (min z z' : ℝ))) *
        ((β + H₂) * Complex.exp (β * ((w : ℂ) - (max z z' : ℝ))) +
          (β - H₂) * Complex.exp (-β * ((w : ℂ) - (max z z' : ℝ))))) /
      (2 * β *
        ((β + H₁) * (β + H₂) * Complex.exp (β * w) -
          (β - H₁) * (β - H₂) * Complex.exp (-β * w))) := rfl

/-- Real-parameter 1D two-sided Robin Green's function on $[0, w]$. -/
noncomputable def robinIntervalGreenReal (w H₁ H₂ β z z' : ℝ) : ℝ :=
  let zMax : ℝ := max z z'
  let zMin : ℝ := min z z'
  let num : ℝ :=
    ((β + H₁) * Real.exp (β * zMin) + (β - H₁) * Real.exp (-β * zMin)) *
      ((β + H₂) * Real.exp (β * (w - zMax)) + (β - H₂) * Real.exp (-β * (w - zMax)))
  let den : ℝ :=
    2 * β *
      ((β + H₁) * (β + H₂) * Real.exp (β * w) -
        (β - H₁) * (β - H₂) * Real.exp (-β * w))
  num / den

theorem robinIntervalGreenReal_def (w H₁ H₂ β z z' : ℝ) :
    robinIntervalGreenReal w H₁ H₂ β z z' =
      (((β + H₁) * Real.exp (β * min z z') +
          (β - H₁) * Real.exp (-β * min z z')) *
        ((β + H₂) * Real.exp (β * (w - max z z')) +
          (β - H₂) * Real.exp (-β * (w - max z z')))) /
      (2 * β *
        ((β + H₁) * (β + H₂) * Real.exp (β * w) -
          (β - H₁) * (β - H₂) * Real.exp (-β * w))) := rfl

@[simp, grind =]
theorem robinIntervalGreen_ofReal (w H₁ H₂ β z z' : ℝ) :
    robinIntervalGreen w H₁ H₂ (β : ℂ) z z' =
      (robinIntervalGreenReal w H₁ H₂ β z z' : ℂ) := by
  rw [robinIntervalGreen_def, robinIntervalGreenReal_def]
  push_cast [Complex.ofReal_exp]
  rfl

@[simp, grind =]
theorem robinIntervalGreen_of_le (w H₁ H₂ : ℝ) (β : ℂ) {z z' : ℝ} (h : z' ≤ z) :
    robinIntervalGreen w H₁ H₂ β z z' =
      (((β + H₁) * Complex.exp (β * z') + (β - H₁) * Complex.exp (-β * z')) *
        ((β + H₂) * Complex.exp (β * ((w : ℂ) - (z : ℂ))) +
          (β - H₂) * Complex.exp (-β * ((w : ℂ) - (z : ℂ))))) /
      robinCharacteristicDenom w H₁ H₂ β := by
  rw [robinIntervalGreen_def, robinCharacteristicDenom_def, max_eq_left h, min_eq_right h]

@[simp, grind =]
theorem robinIntervalGreen_of_ge (w H₁ H₂ : ℝ) (β : ℂ) {z z' : ℝ} (h : z ≤ z') :
    robinIntervalGreen w H₁ H₂ β z z' =
      (((β + H₁) * Complex.exp (β * z) + (β - H₁) * Complex.exp (-β * z)) *
        ((β + H₂) * Complex.exp (β * ((w : ℂ) - (z' : ℂ))) +
          (β - H₂) * Complex.exp (-β * ((w : ℂ) - (z' : ℂ))))) /
      robinCharacteristicDenom w H₁ H₂ β := by
  rw [robinIntervalGreen_def, robinCharacteristicDenom_def, max_eq_right h, min_eq_left h]

@[simp, grind =]
theorem robinIntervalGreenReal_of_le (w H₁ H₂ β : ℝ) {z z' : ℝ} (h : z' ≤ z) :
    robinIntervalGreenReal w H₁ H₂ β z z' =
      (((β + H₁) * Real.exp (β * z') + (β - H₁) * Real.exp (-β * z')) *
        ((β + H₂) * Real.exp (β * (w - z)) + (β - H₂) * Real.exp (-β * (w - z)))) /
      (2 * β *
        ((β + H₁) * (β + H₂) * Real.exp (β * w) -
          (β - H₁) * (β - H₂) * Real.exp (-β * w))) := by
  rw [robinIntervalGreenReal_def, max_eq_left h, min_eq_right h]

@[simp, grind =]
theorem robinIntervalGreenReal_of_ge (w H₁ H₂ β : ℝ) {z z' : ℝ} (h : z ≤ z') :
    robinIntervalGreenReal w H₁ H₂ β z z' =
      (((β + H₁) * Real.exp (β * z) + (β - H₁) * Real.exp (-β * z)) *
        ((β + H₂) * Real.exp (β * (w - z')) + (β - H₂) * Real.exp (-β * (w - z')))) /
      (2 * β *
        ((β + H₁) * (β + H₂) * Real.exp (β * w) -
          (β - H₁) * (β - H₂) * Real.exp (-β * w))) := by
  rw [robinIntervalGreenReal_def, max_eq_right h, min_eq_left h]

/-- Spatial symmetry $G(z, z'; \beta) = G(z', z; \beta)$ of the complex Robin Green's
function. -/
theorem robinIntervalGreen_symm (w H₁ H₂ : ℝ) (β : ℂ) (z z' : ℝ) :
    robinIntervalGreen w H₁ H₂ β z z' = robinIntervalGreen w H₁ H₂ β z' z := by
  rw [robinIntervalGreen_def, robinIntervalGreen_def, max_comm, min_comm]

/-- Spatial symmetry $G_{\mathbb{R}}(z, z'; \beta) = G_{\mathbb{R}}(z', z; \beta)$ of the real
Robin Green's function. -/
theorem robinIntervalGreenReal_symm (w H₁ H₂ β z z' : ℝ) :
    robinIntervalGreenReal w H₁ H₂ β z z' = robinIntervalGreenReal w H₁ H₂ β z' z := by
  rw [robinIntervalGreenReal_def, robinIntervalGreenReal_def, max_comm, min_comm]

/-- Evenness of the characteristic denominator under $\beta \mapsto -\beta$. -/
theorem robinCharacteristicDenom_neg_param (w H₁ H₂ : ℝ) (β : ℂ) :
    robinCharacteristicDenom w H₁ H₂ (-β) = robinCharacteristicDenom w H₁ H₂ β := by
  simp only [robinCharacteristicDenom_def, neg_mul, neg_neg]
  ring

/-- Evenness $G(z, z'; -\beta) = G(z, z'; \beta)$ under $\beta \mapsto -\beta$, establishing
branch-cut parity across $\pm i \sqrt{r}$. -/
theorem robinIntervalGreen_neg_param (w H₁ H₂ : ℝ) (β : ℂ) (z z' : ℝ) :
    robinIntervalGreen w H₁ H₂ (-β) z z' = robinIntervalGreen w H₁ H₂ β z z' := by
  rw [robinIntervalGreen_def, robinIntervalGreen_def]
  have hden :
      2 * -β *
          ((-β + H₁) * (-β + H₂) * Complex.exp (-β * w) -
            (-β - H₁) * (-β - H₂) * Complex.exp (- -β * w)) =
        2 * β *
          ((β + H₁) * (β + H₂) * Complex.exp (β * w) -
            (β - H₁) * (β - H₂) * Complex.exp (-β * w)) := by
    simp only [neg_mul, neg_neg]
    ring
  have hnum :
      ((-β + H₁) * Complex.exp (-β * (min z z' : ℝ)) +
          (-β - H₁) * Complex.exp (- -β * (min z z' : ℝ))) *
        ((-β + H₂) * Complex.exp (-β * ((w : ℂ) - (max z z' : ℝ))) +
          (-β - H₂) * Complex.exp (- -β * ((w : ℂ) - (max z z' : ℝ)))) =
      ((β + H₁) * Complex.exp (β * (min z z' : ℝ)) +
          (β - H₁) * Complex.exp (-β * (min z z' : ℝ))) *
        ((β + H₂) * Complex.exp (β * ((w : ℂ) - (max z z' : ℝ))) +
          (β - H₂) * Complex.exp (-β * ((w : ℂ) - (max z z' : ℝ)))) := by
    simp only [neg_mul, neg_neg]
    ring
  rw [hnum, hden]

/-- Evenness $G_{\mathbb{R}}(z, z'; -\beta) = G_{\mathbb{R}}(z, z'; \beta)$ of the real Robin
Green's function. -/
theorem robinIntervalGreenReal_neg_param (w H₁ H₂ β z z' : ℝ) :
    robinIntervalGreenReal w H₁ H₂ (-β) z z' = robinIntervalGreenReal w H₁ H₂ β z z' := by
  apply Complex.ofReal_injective
  rw [← robinIntervalGreen_ofReal, ← robinIntervalGreen_ofReal, Complex.ofReal_neg,
    robinIntervalGreen_neg_param]

/-! ### 2. Differential Equation, Jump Condition, and Robin Boundary Conditions -/

private lemma hasDerivAt_cexp_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)))
      (c * Complex.exp (c * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
  simpa [mul_comm] using h1.cexp

private lemma hasDerivAt_cexp_sub (c : ℂ) (w x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (c * ((w : ℂ) - (u : ℂ))))
      (-c * Complex.exp (c * ((w : ℂ) - (x : ℂ)))) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ c * ((w : ℂ) - (u : ℂ))) (-c) x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_sub (w : ℂ)).const_mul c
  simpa [mul_comm] using h1.cexp

private noncomputable def robinLeftMode (H₁ : ℝ) (β : ℂ) (z : ℝ) : ℂ :=
  (β + H₁) * Complex.exp (β * z) + (β - H₁) * Complex.exp (-β * z)

private noncomputable def robinLeftModeDeriv (H₁ : ℝ) (β : ℂ) (z : ℝ) : ℂ :=
  β * (β + H₁) * Complex.exp (β * z) - β * (β - H₁) * Complex.exp (-β * z)

private noncomputable def robinRightMode (w H₂ : ℝ) (β : ℂ) (z : ℝ) : ℂ :=
  (β + H₂) * Complex.exp (β * (w - z)) + (β - H₂) * Complex.exp (-β * (w - z))

private noncomputable def robinRightModeDeriv (w H₂ : ℝ) (β : ℂ) (z : ℝ) : ℂ :=
  -β * (β + H₂) * Complex.exp (β * (w - z)) + β * (β - H₂) * Complex.exp (-β * (w - z))

private lemma hasDerivAt_robinLeftMode (H₁ : ℝ) (β : ℂ) (z : ℝ) :
    HasDerivAt (robinLeftMode H₁ β) (robinLeftModeDeriv H₁ β z) z := by
  have h1 := (hasDerivAt_cexp_mul β z).const_mul (β + (H₁ : ℂ))
  have h2 := (hasDerivAt_cexp_mul (-β) z).const_mul (β - (H₁ : ℂ))
  have hEq :
      (β + (H₁ : ℂ)) * (β * Complex.exp (β * (z : ℂ))) +
          (β - (H₁ : ℂ)) * (-β * Complex.exp (-β * (z : ℂ))) =
        robinLeftModeDeriv H₁ β z := by
    dsimp only [robinLeftModeDeriv]
    ring
  exact hEq ▸ h1.add h2

private lemma hasDerivAt_robinLeftModeDeriv (H₁ : ℝ) (β : ℂ) (z : ℝ) :
    HasDerivAt (robinLeftModeDeriv H₁ β) (β ^ 2 * robinLeftMode H₁ β z) z := by
  have h1 := (hasDerivAt_cexp_mul β z).const_mul (β * (β + (H₁ : ℂ)))
  have h2 := (hasDerivAt_cexp_mul (-β) z).const_mul (β * (β - (H₁ : ℂ)))
  have hEq :
      β * (β + (H₁ : ℂ)) * (β * Complex.exp (β * (z : ℂ))) -
          β * (β - (H₁ : ℂ)) * (-β * Complex.exp (-β * (z : ℂ))) =
        β ^ 2 * robinLeftMode H₁ β z := by
    dsimp only [robinLeftMode]
    ring
  exact hEq ▸ h1.sub h2

private lemma hasDerivAt_robinRightMode (w H₂ : ℝ) (β : ℂ) (z : ℝ) :
    HasDerivAt (robinRightMode w H₂ β) (robinRightModeDeriv w H₂ β z) z := by
  have h1 := (hasDerivAt_cexp_sub β w z).const_mul (β + (H₂ : ℂ))
  have h2 := (hasDerivAt_cexp_sub (-β) w z).const_mul (β - (H₂ : ℂ))
  have hEq :
      (β + (H₂ : ℂ)) * (-β * Complex.exp (β * ((w : ℂ) - (z : ℂ)))) +
          (β - (H₂ : ℂ)) * (- -β * Complex.exp (-β * ((w : ℂ) - (z : ℂ)))) =
        robinRightModeDeriv w H₂ β z := by
    dsimp only [robinRightModeDeriv]
    ring
  exact hEq ▸ h1.add h2

private lemma hasDerivAt_robinRightModeDeriv (w H₂ : ℝ) (β : ℂ) (z : ℝ) :
    HasDerivAt (robinRightModeDeriv w H₂ β) (β ^ 2 * robinRightMode w H₂ β z) z := by
  have h1 := (hasDerivAt_cexp_sub β w z).const_mul (-β * (β + (H₂ : ℂ)))
  have h2 := (hasDerivAt_cexp_sub (-β) w z).const_mul (β * (β - (H₂ : ℂ)))
  have hEq :
      -β * (β + (H₂ : ℂ)) * (-β * Complex.exp (β * ((w : ℂ) - (z : ℂ)))) +
          β * (β - (H₂ : ℂ)) * (- -β * Complex.exp (-β * ((w : ℂ) - (z : ℂ)))) =
        β ^ 2 * robinRightMode w H₂ β z := by
    dsimp only [robinRightMode]
    ring
  exact hEq ▸ h1.add h2

private lemma robinWronskian_eq (w H₁ H₂ : ℝ) (β : ℂ) (z : ℝ) :
    robinLeftModeDeriv H₁ β z * robinRightMode w H₂ β z -
      robinLeftMode H₁ β z * robinRightModeDeriv w H₂ β z =
        robinCharacteristicDenom w H₁ H₂ β := by
  simp only [robinLeftMode, robinLeftModeDeriv, robinRightMode, robinRightModeDeriv,
    robinCharacteristicDenom_def]
  have hpos :
      Complex.exp (β * (z : ℂ)) * Complex.exp (β * ((w : ℂ) - (z : ℂ))) =
        Complex.exp (β * (w : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hneg :
      Complex.exp (-β * (z : ℂ)) * Complex.exp (-β * ((w : ℂ) - (z : ℂ))) =
        Complex.exp (-β * (w : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hcross1 :
      Complex.exp (β * (z : ℂ)) * Complex.exp (-β * ((w : ℂ) - (z : ℂ))) =
        Complex.exp (2 * β * (z : ℂ) - β * (w : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hcross2 :
      Complex.exp (-β * (z : ℂ)) * Complex.exp (β * ((w : ℂ) - (z : ℂ))) =
        Complex.exp (β * (w : ℂ) - 2 * β * (z : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    (β * (β + H₁) * Complex.exp (β * z) - β * (β - H₁) * Complex.exp (-β * z)) *
        ((β + H₂) * Complex.exp (β * (w - z)) + (β - H₂) * Complex.exp (-β * (w - z))) -
      ((β + H₁) * Complex.exp (β * z) + (β - H₁) * Complex.exp (-β * z)) *
        (-β * (β + H₂) * Complex.exp (β * (w - z)) + β * (β - H₂) * Complex.exp (-β * (w - z)))
        = 2 * β * ((β + H₁) * (β + H₂) *
            (Complex.exp (β * z) * Complex.exp (β * (w - z))) -
            (β - H₁) * (β - H₂) *
              (Complex.exp (-β * z) * Complex.exp (-β * (w - z)))) := by ring
    _ = 2 * β * ((β + H₁) * (β + H₂) * Complex.exp (β * w) -
          (β - H₁) * (β - H₂) * Complex.exp (-β * w)) := by rw [hpos, hneg]

/-- Right-hand differentiability of `z ↦ robinIntervalGreen w H₁ H₂ β z z'` for `z' < z`. -/
theorem hasDerivAt_robinIntervalGreen_right (w H₁ H₂ : ℝ) (β : ℂ) {z z' : ℝ}
    (hzz' : z' < z) :
    HasDerivAt (fun u ↦ robinIntervalGreen w H₁ H₂ β u z')
      ((((β + H₁) * Complex.exp (β * z') + (β - H₁) * Complex.exp (-β * z')) *
        (-β * (β + H₂) * Complex.exp (β * (w - z)) +
          β * (β - H₂) * Complex.exp (-β * (w - z)))) /
        robinCharacteristicDenom w H₁ H₂ β) z := by
  have hBase :
      HasDerivAt
        (fun u ↦ (robinLeftMode H₁ β z' * robinRightMode w H₂ β u) /
          robinCharacteristicDenom w H₁ H₂ β)
        ((robinLeftMode H₁ β z' * robinRightModeDeriv w H₂ β z) /
          robinCharacteristicDenom w H₁ H₂ β) z :=
    ((hasDerivAt_robinRightMode w H₂ β z).const_mul (robinLeftMode H₁ β z')).div_const _
  refine hBase.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hzz'] with u hu
  rw [robinIntervalGreen_of_le w H₁ H₂ β (le_of_lt hu)]
  rfl

/-- Left-hand differentiability of `z ↦ robinIntervalGreen w H₁ H₂ β z z'` for `z < z'`. -/
theorem hasDerivAt_robinIntervalGreen_left (w H₁ H₂ : ℝ) (β : ℂ) {z z' : ℝ}
    (hzz' : z < z') :
    HasDerivAt (fun u ↦ robinIntervalGreen w H₁ H₂ β u z')
      (((β * (β + H₁) * Complex.exp (β * z) - β * (β - H₁) * Complex.exp (-β * z)) *
        ((β + H₂) * Complex.exp (β * (w - z')) + (β - H₂) * Complex.exp (-β * (w - z')))) /
        robinCharacteristicDenom w H₁ H₂ β) z := by
  have hBase :
      HasDerivAt
        (fun u ↦ (robinLeftMode H₁ β u * robinRightMode w H₂ β z') /
          robinCharacteristicDenom w H₁ H₂ β)
        ((robinLeftModeDeriv H₁ β z * robinRightMode w H₂ β z') /
          robinCharacteristicDenom w H₁ H₂ β) z :=
    ((hasDerivAt_robinLeftMode H₁ β z).mul_const (robinRightMode w H₂ β z')).div_const _
  refine hBase.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hzz'] with u hu
  rw [robinIntervalGreen_of_ge w H₁ H₂ β (le_of_lt hu)]
  rfl

/-- Second-order Sturm--Liouville differential equation
$\partial_z^2 G(z, z'; \beta) = \beta^2 G(z, z'; \beta)$ away from the diagonal $z = z'$. -/
theorem deriv_deriv_robinIntervalGreen (w H₁ H₂ : ℝ) (β : ℂ) {z z' : ℝ} (hzz' : z ≠ z') :
    deriv (deriv (fun u ↦ robinIntervalGreen w H₁ H₂ β u z')) z =
      β ^ 2 * robinIntervalGreen w H₁ H₂ β z z' := by
  rcases lt_or_gt_of_ne hzz' with hlt | hgt
  · have hD :
        HasDerivAt
          (fun u ↦ (robinLeftModeDeriv H₁ β u * robinRightMode w H₂ β z') /
            robinCharacteristicDenom w H₁ H₂ β)
          (((β ^ 2 * robinLeftMode H₁ β z) * robinRightMode w H₂ β z') /
            robinCharacteristicDenom w H₁ H₂ β) z :=
      ((hasDerivAt_robinLeftModeDeriv H₁ β z).mul_const
        (robinRightMode w H₂ β z')).div_const _
    have hEq :
        deriv (fun u ↦ robinIntervalGreen w H₁ H₂ β u z') =ᶠ[𝓝 z]
          fun u ↦ (robinLeftModeDeriv H₁ β u * robinRightMode w H₂ β z') /
            robinCharacteristicDenom w H₁ H₂ β := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      exact (hasDerivAt_robinIntervalGreen_left w H₁ H₂ β hu).deriv
    rw [(hD.congr_of_eventuallyEq hEq).deriv, robinIntervalGreen_of_ge w H₁ H₂ β hlt.le]
    simp only [robinLeftMode, robinRightMode]
    ring
  · have hD :
        HasDerivAt
          (fun u ↦ (robinLeftMode H₁ β z' * robinRightModeDeriv w H₂ β u) /
            robinCharacteristicDenom w H₁ H₂ β)
          ((robinLeftMode H₁ β z' * (β ^ 2 * robinRightMode w H₂ β z)) /
            robinCharacteristicDenom w H₁ H₂ β) z :=
      ((hasDerivAt_robinRightModeDeriv w H₂ β z).const_mul
        (robinLeftMode H₁ β z')).div_const _
    have hEq :
        deriv (fun u ↦ robinIntervalGreen w H₁ H₂ β u z') =ᶠ[𝓝 z]
          fun u ↦ (robinLeftMode H₁ β z' * robinRightModeDeriv w H₂ β u) /
            robinCharacteristicDenom w H₁ H₂ β := by
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      exact (hasDerivAt_robinIntervalGreen_right w H₁ H₂ β hu).deriv
    rw [(hD.congr_of_eventuallyEq hEq).deriv, robinIntervalGreen_of_le w H₁ H₂ β hgt.le]
    simp only [robinLeftMode, robinRightMode]
    ring

/-- Continuity of $z \mapsto G(z, z'; \beta)$ across $z = z'$ and on all of $\mathbb{R}$. -/
theorem continuous_robinIntervalGreen (w H₁ H₂ : ℝ) (β : ℂ) (z' : ℝ) :
    Continuous (fun z ↦ robinIntervalGreen w H₁ H₂ β z z') := by
  simp only [robinIntervalGreen_def]
  fun_prop

/-- Continuity of $z \mapsto G_{\mathbb{R}}(z, z'; \beta)$ on $\mathbb{R}$. -/
theorem continuous_robinIntervalGreenReal (w H₁ H₂ β z' : ℝ) :
    Continuous (fun z ↦ robinIntervalGreenReal w H₁ H₂ β z z') := by
  simp only [robinIntervalGreenReal_def]
  fun_prop

/-- Right-hand limit of $\partial_z G(z, z'; \beta)$ as $z \to (z')^+$. -/
theorem tendsto_deriv_robinIntervalGreen_right (w H₁ H₂ : ℝ) (β : ℂ) (z' : ℝ) :
    Tendsto (fun z ↦ deriv (fun u ↦ robinIntervalGreen w H₁ H₂ β u z') z) (𝓝[>] z')
      (𝓝 ((((β + H₁) * Complex.exp (β * z') + (β - H₁) * Complex.exp (-β * z')) *
        (-β * (β + H₂) * Complex.exp (β * (w - z')) +
          β * (β - H₂) * Complex.exp (-β * (w - z')))) /
        robinCharacteristicDenom w H₁ H₂ β)) := by
  have hCont :
      Continuous (fun z ↦ (robinLeftMode H₁ β z' * robinRightModeDeriv w H₂ β z) /
        robinCharacteristicDenom w H₁ H₂ β) := by
    simp only [robinRightModeDeriv]
    fun_prop
  have hLim :
      Tendsto (fun z ↦ (robinLeftMode H₁ β z' * robinRightModeDeriv w H₂ β z) /
        robinCharacteristicDenom w H₁ H₂ β) (𝓝[>] z')
        (𝓝 ((robinLeftMode H₁ β z' * robinRightModeDeriv w H₂ β z') /
          robinCharacteristicDenom w H₁ H₂ β)) :=
    hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact ((hasDerivAt_robinIntervalGreen_right w H₁ H₂ β hz).deriv).symm

/-- Left-hand limit of $\partial_z G(z, z'; \beta)$ as $z \to (z')^-$. -/
theorem tendsto_deriv_robinIntervalGreen_left (w H₁ H₂ : ℝ) (β : ℂ) (z' : ℝ) :
    Tendsto (fun z ↦ deriv (fun u ↦ robinIntervalGreen w H₁ H₂ β u z') z) (𝓝[<] z')
      (𝓝 (((β * (β + H₁) * Complex.exp (β * z') - β * (β - H₁) * Complex.exp (-β * z')) *
        ((β + H₂) * Complex.exp (β * (w - z')) + (β - H₂) * Complex.exp (-β * (w - z')))) /
        robinCharacteristicDenom w H₁ H₂ β)) := by
  have hCont :
      Continuous (fun z ↦ (robinLeftModeDeriv H₁ β z * robinRightMode w H₂ β z') /
        robinCharacteristicDenom w H₁ H₂ β) := by
    simp only [robinLeftModeDeriv]
    fun_prop
  have hLim :
      Tendsto (fun z ↦ (robinLeftModeDeriv H₁ β z * robinRightMode w H₂ β z') /
        robinCharacteristicDenom w H₁ H₂ β) (𝓝[<] z')
        (𝓝 ((robinLeftModeDeriv H₁ β z' * robinRightMode w H₂ β z') /
          robinCharacteristicDenom w H₁ H₂ β)) :=
    hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact ((hasDerivAt_robinIntervalGreen_left w H₁ H₂ β hz).deriv).symm

/-- Exact unit jump $\partial_z G((z')^+, z'; \beta) - \partial_z G((z')^-, z'; \beta) = -1$
across $z = z'$ whenever the characteristic denominator is nonzero. -/
theorem tendsto_deriv_robinIntervalGreen_jump (w H₁ H₂ : ℝ) (β : ℂ) (z' : ℝ)
    (hden : robinCharacteristicDenom w H₁ H₂ β ≠ 0) :
    ∃ Lplus Lminus : ℂ,
      Tendsto (fun z ↦ deriv (fun u ↦ robinIntervalGreen w H₁ H₂ β u z') z)
        (𝓝[>] z') (𝓝 Lplus) ∧
      Tendsto (fun z ↦ deriv (fun u ↦ robinIntervalGreen w H₁ H₂ β u z') z)
        (𝓝[<] z') (𝓝 Lminus) ∧
      Lplus - Lminus = -1 := by
  refine ⟨_, _, tendsto_deriv_robinIntervalGreen_right w H₁ H₂ β z',
    tendsto_deriv_robinIntervalGreen_left w H₁ H₂ β z', ?_⟩
  change (robinLeftMode H₁ β z' * robinRightModeDeriv w H₂ β z') /
      robinCharacteristicDenom w H₁ H₂ β -
    (robinLeftModeDeriv H₁ β z' * robinRightMode w H₂ β z') /
      robinCharacteristicDenom w H₁ H₂ β = -1
  rw [← sub_div]
  have hW :
      robinLeftMode H₁ β z' * robinRightModeDeriv w H₂ β z' -
        robinLeftModeDeriv H₁ β z' * robinRightMode w H₂ β z' =
          -robinCharacteristicDenom w H₁ H₂ β := by
    rw [← robinWronskian_eq w H₁ H₂ β z']
    ring
  rw [hW, neg_div, div_self hden]

/-- Symmetric one-sided difference form of the unit derivative jump across $z = z'$:
$\lim_{\varepsilon \to 0^+} \bigl(\partial_z G(z' + \varepsilon, z'; \beta)
- \partial_z G(z' - \varepsilon, z'; \beta)\bigr) = -1$. -/
theorem tendsto_deriv_robinIntervalGreen_symmetric_jump (w H₁ H₂ : ℝ) (β : ℂ) (z' : ℝ)
    (hden : robinCharacteristicDenom w H₁ H₂ β ≠ 0) :
    Tendsto
      (fun ε : ℝ ↦
        deriv (fun u ↦ robinIntervalGreen w H₁ H₂ β u z') (z' + ε) -
          deriv (fun u ↦ robinIntervalGreen w H₁ H₂ β u z') (z' - ε))
      (𝓝[>] 0) (𝓝 (-1)) := by
  obtain ⟨Lplus, Lminus, hR, hL, hJump⟩ :=
    tendsto_deriv_robinIntervalGreen_jump w H₁ H₂ β z' hden
  have hPlus : Tendsto (fun ε : ℝ ↦ z' + ε) (𝓝[>] 0) (𝓝[>] z') :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds).trans_eq
        (congrArg 𝓝 (add_zero z')))
      (eventually_nhdsWithin_of_forall fun ε hε ↦ lt_add_of_pos_right z' hε)
  have hMinus : Tendsto (fun ε : ℝ ↦ z' - ε) (𝓝[>] 0) (𝓝[<] z') :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds).trans_eq
        (congrArg 𝓝 (sub_zero z')))
      (eventually_nhdsWithin_of_forall fun ε hε ↦ sub_lt_self z' hε)
  simpa [hJump] using (hR.comp hPlus).sub (hL.comp hMinus)

/-- Left Robin boundary condition $\partial_z G(0, z'; \beta) = H_1 G(0, z'; \beta)$ for
$0 < z'$. -/
theorem deriv_robinIntervalGreen_zero (w H₁ H₂ : ℝ) (β : ℂ) {z' : ℝ} (hz' : 0 < z') :
    deriv (fun z ↦ robinIntervalGreen w H₁ H₂ β z z') 0 =
      (H₁ : ℂ) * robinIntervalGreen w H₁ H₂ β 0 z' := by
  rw [(hasDerivAt_robinIntervalGreen_left w H₁ H₂ β hz').deriv,
    robinIntervalGreen_of_ge w H₁ H₂ β hz'.le]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  ring

/-- Right Robin boundary condition $\partial_z G(w, z'; \beta) = -H_2 G(w, z'; \beta)$ for
$z' < w$. -/
theorem deriv_robinIntervalGreen_width (w H₁ H₂ : ℝ) (β : ℂ) {z' : ℝ} (hz' : z' < w) :
    deriv (fun z ↦ robinIntervalGreen w H₁ H₂ β z z') w =
      -(H₂ : ℂ) * robinIntervalGreen w H₁ H₂ β w z' := by
  rw [(hasDerivAt_robinIntervalGreen_right w H₁ H₂ β hz').deriv,
    robinIntervalGreen_of_le w H₁ H₂ β hz'.le]
  simp only [sub_self, mul_zero, Complex.exp_zero, mul_one]
  ring

/-- Complete Sturm--Liouville BVP package on $(0, w)$ for `z' ∈ Set.Ioo 0 w` and nonvanishing
characteristic denominator: ODE away from $z'$, continuity across $z'$, unit derivative jump,
and both Robin boundary conditions. -/
theorem robinIntervalGreen_bvp_of_mem_Ioo (w H₁ H₂ : ℝ) (β : ℂ) {z' : ℝ}
    (hz' : z' ∈ Set.Ioo 0 w) (hden : robinCharacteristicDenom w H₁ H₂ β ≠ 0) :
    (∀ z ≠ z',
      deriv (deriv (fun u ↦ robinIntervalGreen w H₁ H₂ β u z')) z =
        β ^ 2 * robinIntervalGreen w H₁ H₂ β z z') ∧
    Continuous (fun z ↦ robinIntervalGreen w H₁ H₂ β z z') ∧
    Tendsto
      (fun ε : ℝ ↦
        deriv (fun u ↦ robinIntervalGreen w H₁ H₂ β u z') (z' + ε) -
          deriv (fun u ↦ robinIntervalGreen w H₁ H₂ β u z') (z' - ε))
      (𝓝[>] 0) (𝓝 (-1)) ∧
    deriv (fun z ↦ robinIntervalGreen w H₁ H₂ β z z') 0 =
      (H₁ : ℂ) * robinIntervalGreen w H₁ H₂ β 0 z' ∧
    deriv (fun z ↦ robinIntervalGreen w H₁ H₂ β z z') w =
      -(H₂ : ℂ) * robinIntervalGreen w H₁ H₂ β w z' :=
  ⟨fun _ hzz' ↦ deriv_deriv_robinIntervalGreen w H₁ H₂ β hzz',
    continuous_robinIntervalGreen w H₁ H₂ β z',
    tendsto_deriv_robinIntervalGreen_symmetric_jump w H₁ H₂ β z' hden,
    deriv_robinIntervalGreen_zero w H₁ H₂ β hz'.1,
    deriv_robinIntervalGreen_width w H₁ H₂ β hz'.2⟩

/-! ### 3. Removable Singularity at `β = 0` and Thin/Thick Slab Limits -/

private lemma tendsto_cexp_sub_one_div (c : ℂ) :
    Tendsto (fun β : ℂ ↦ (Complex.exp (β * c) - 1) / β) (𝓝[≠] 0) (𝓝 c) := by
  have h1 : HasDerivAt (fun β : ℂ ↦ β * c) c 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).mul_const c
  have h0 : HasDerivAt (fun β : ℂ ↦ Complex.exp (β * c)) c 0 := by
    simpa using h1.cexp
  simpa [div_eq_inv_mul] using h0.tendsto_slope_zero

/-- Removable singularity limit at $\beta = 0$: when $H_1 + H_2 + w H_1 H_2 \ne 0$,
$$\lim_{\beta \to 0} G(z, z'; \beta) =
  \frac{(1 + H_2 (w - z_>))(1 + H_1 z_<)}{H_1 + H_2 + w H_1 H_2}.$$ -/
theorem tendsto_robinIntervalGreen_nhds_zero (w H₁ H₂ z z' : ℝ)
    (h : H₁ + H₂ + w * H₁ * H₂ ≠ 0) :
    Tendsto (fun β : ℂ ↦ robinIntervalGreen w H₁ H₂ β z z') (𝓝[≠] 0)
      (𝓝 (((1 + (H₂ : ℂ) * (w - max z z' : ℝ)) *
        (1 + (H₁ : ℂ) * (min z z' : ℝ))) /
        ((H₁ : ℂ) + H₂ + w * H₁ * H₂))) := by
  set zMax : ℂ := ((max z z' : ℝ) : ℂ)
  set zMin : ℂ := ((min z z' : ℝ) : ℂ)
  set wC : ℂ := (w : ℂ)
  let qL : ℂ → ℂ := fun β ↦
    (Complex.exp (β * zMin) + Complex.exp (-β * zMin)) +
      (H₁ : ℂ) * ((Complex.exp (β * zMin) - 1) / β) -
      (H₁ : ℂ) * ((Complex.exp (-β * zMin) - 1) / β)
  let qR : ℂ → ℂ := fun β ↦
    (Complex.exp (β * (wC - zMax)) + Complex.exp (-β * (wC - zMax))) +
      (H₂ : ℂ) * ((Complex.exp (β * (wC - zMax)) - 1) / β) -
      (H₂ : ℂ) * ((Complex.exp (-β * (wC - zMax)) - 1) / β)
  let qD : ℂ → ℂ := fun β ↦
    2 * (β ^ 2 + (H₁ : ℂ) * H₂) *
        ((Complex.exp (β * wC) - 1) / β - (Complex.exp (-β * wC) - 1) / β) +
      2 * ((H₁ : ℂ) + H₂) * (Complex.exp (β * wC) + Complex.exp (-β * wC))
  have hqL : Tendsto qL (𝓝[≠] 0) (𝓝 (2 * (1 + (H₁ : ℂ) * zMin))) := by
    have hExp : Tendsto (fun β : ℂ ↦ Complex.exp (β * zMin) + Complex.exp (-β * zMin))
        (𝓝[≠] 0) (𝓝 2) := by
      have hc : Continuous (fun β : ℂ ↦ Complex.exp (β * zMin) + Complex.exp (-β * zMin)) := by
        fun_prop
      simpa [one_add_one_eq_two] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hS1 := (tendsto_cexp_sub_one_div zMin).const_mul (H₁ : ℂ)
    have hS2 : Tendsto (fun β : ℂ ↦ (H₁ : ℂ) * ((Complex.exp (-β * zMin) - 1) / β))
        (𝓝[≠] 0) (𝓝 ((H₁ : ℂ) * (-zMin))) := by
      simpa [neg_mul, mul_neg] using (tendsto_cexp_sub_one_div (-zMin)).const_mul (H₁ : ℂ)
    have hlim : (2 : ℂ) + (H₁ : ℂ) * zMin - (H₁ : ℂ) * (-zMin) = 2 * (1 + (H₁ : ℂ) * zMin) := by
      ring
    exact hlim ▸ (hExp.add hS1).sub hS2
  have hqR : Tendsto qR (𝓝[≠] 0) (𝓝 (2 * (1 + (H₂ : ℂ) * (wC - zMax)))) := by
    have hExp :
        Tendsto (fun β : ℂ ↦ Complex.exp (β * (wC - zMax)) + Complex.exp (-β * (wC - zMax)))
          (𝓝[≠] 0) (𝓝 2) := by
      have hc : Continuous
          (fun β : ℂ ↦ Complex.exp (β * (wC - zMax)) + Complex.exp (-β * (wC - zMax))) := by
        fun_prop
      simpa [one_add_one_eq_two] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hS1 := (tendsto_cexp_sub_one_div (wC - zMax)).const_mul (H₂ : ℂ)
    have hS2 :
        Tendsto (fun β : ℂ ↦ (H₂ : ℂ) * ((Complex.exp (-β * (wC - zMax)) - 1) / β))
          (𝓝[≠] 0) (𝓝 ((H₂ : ℂ) * (-(wC - zMax)))) := by
      refine ((tendsto_cexp_sub_one_div (-(wC - zMax))).const_mul (H₂ : ℂ)).congr (fun β ↦ ?_)
      rw [neg_mul_comm]
    have hlim :
        (2 : ℂ) + (H₂ : ℂ) * (wC - zMax) - (H₂ : ℂ) * (-(wC - zMax)) =
          2 * (1 + (H₂ : ℂ) * (wC - zMax)) := by
      ring
    exact hlim ▸ (hExp.add hS1).sub hS2
  have hqD : Tendsto qD (𝓝[≠] 0) (𝓝 (4 * ((H₁ : ℂ) + H₂ + wC * H₁ * H₂))) := by
    have hPoly : Tendsto (fun β : ℂ ↦ 2 * (β ^ 2 + (H₁ : ℂ) * H₂))
        (𝓝[≠] 0) (𝓝 (2 * ((H₁ : ℂ) * H₂))) := by
      have hc : Continuous (fun β : ℂ ↦ 2 * (β ^ 2 + (H₁ : ℂ) * H₂)) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hS1 := tendsto_cexp_sub_one_div wC
    have hS2 : Tendsto (fun β : ℂ ↦ (Complex.exp (-β * wC) - 1) / β) (𝓝[≠] 0) (𝓝 (-wC)) := by
      simpa [neg_mul, mul_neg] using tendsto_cexp_sub_one_div (-wC)
    have hExp : Tendsto (fun β : ℂ ↦ Complex.exp (β * wC) + Complex.exp (-β * wC))
        (𝓝[≠] 0) (𝓝 2) := by
      have hc : Continuous (fun β : ℂ ↦ Complex.exp (β * wC) + Complex.exp (-β * wC)) := by
        fun_prop
      simpa [one_add_one_eq_two] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hlim :
        2 * ((H₁ : ℂ) * H₂) * (wC - -wC) + 2 * ((H₁ : ℂ) + H₂) * 2 =
          4 * ((H₁ : ℂ) + H₂ + wC * H₁ * H₂) := by
      ring
    exact hlim ▸ (hPoly.mul (hS1.sub hS2)).add (hExp.const_mul (2 * ((H₁ : ℂ) + H₂)))
  have hDenNe : (4 : ℂ) * ((H₁ : ℂ) + H₂ + wC * H₁ * H₂) ≠ 0 := by
    have hC : ((H₁ + H₂ + w * H₁ * H₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    have hEq : (H₁ : ℂ) + H₂ + wC * H₁ * H₂ = ((H₁ + H₂ + w * H₁ * H₂ : ℝ) : ℂ) := by
      push_cast [wC]
      rfl
    rw [hEq]
    exact mul_ne_zero (by norm_num) hC
  have hQuot :
      Tendsto (fun β : ℂ ↦ (qL β * qR β) / qD β) (𝓝[≠] 0)
        (𝓝 (((1 + (H₂ : ℂ) * (w - max z z' : ℝ)) *
          (1 + (H₁ : ℂ) * (min z z' : ℝ))) /
          ((H₁ : ℂ) + H₂ + w * H₁ * H₂))) := by
    have hlim :
        (2 * (1 + (H₁ : ℂ) * zMin) * (2 * (1 + (H₂ : ℂ) * (wC - zMax)))) /
          (4 * ((H₁ : ℂ) + H₂ + wC * H₁ * H₂)) =
        ((1 + (H₂ : ℂ) * (w - max z z' : ℝ)) *
          (1 + (H₁ : ℂ) * (min z z' : ℝ))) /
          ((H₁ : ℂ) + H₂ + w * H₁ * H₂) := by
      simp only [wC, zMax, zMin]
      push_cast
      rw [show (2 : ℂ) * (1 + (H₁ : ℂ) * (min z z' : ℝ)) *
            (2 * (1 + (H₂ : ℂ) * ((w : ℂ) - (max z z' : ℝ)))) =
          4 * ((1 + (H₂ : ℂ) * ((w : ℂ) - (max z z' : ℝ))) *
            (1 + (H₁ : ℂ) * (min z z' : ℝ))) by ring]
      exact mul_div_mul_left _ _ (by norm_num)
    exact hlim ▸ (hqL.mul hqR).div hqD hDenNe
  refine hQuot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  have hβ0 : β ≠ 0 := hβ
  rw [robinIntervalGreen_def]
  change (qL β * qR β) / qD β = _
  simp only [qL, qR, qD, zMax, zMin, wC]
  field_simp [hβ0]
  ring

/-- Thin-slab ($w \to 0^+$) asymptotic limit of `robinIntervalGreenReal` at scaled points
$z = a w$, $z' = b w$:
$$\lim_{w \to 0^+} G_{\mathbb{R}}(a w, b w; \beta) = \frac{1}{H_1 + H_2}.$$ -/
theorem tendsto_robinIntervalGreenReal_thinSlab_limit
    {H₁ H₂ β a b : ℝ} (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (hβ : β ≠ 0) :
    Tendsto (fun w ↦ robinIntervalGreenReal w H₁ H₂ β (a * w) (b * w))
      (𝓝[>] 0) (𝓝 (1 / (H₁ + H₂))) := by
  let num0 : ℝ → ℝ := fun w ↦
    ((β + H₁) * Real.exp (β * (min a b * w)) +
        (β - H₁) * Real.exp (-β * (min a b * w))) *
      ((β + H₂) * Real.exp (β * ((1 - max a b) * w)) +
        (β - H₂) * Real.exp (-β * ((1 - max a b) * w)))
  let den0 : ℝ → ℝ := fun w ↦
    2 * β *
      ((β + H₁) * (β + H₂) * Real.exp (β * w) -
        (β - H₁) * (β - H₂) * Real.exp (-β * w))
  have hNum : Tendsto num0 (𝓝[>] 0) (𝓝 (4 * β ^ 2)) := by
    have hc : Continuous num0 := by
      simp only [num0]
      fun_prop
    have hlim : num0 0 = 4 * β ^ 2 := by
      simp only [num0, mul_zero, Real.exp_zero, mul_one]
      ring
    exact hlim ▸ (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hDen : Tendsto den0 (𝓝[>] 0) (𝓝 (4 * β ^ 2 * (H₁ + H₂))) := by
    have hc : Continuous den0 := by
      simp only [den0]
      fun_prop
    have hlim : den0 0 = 4 * β ^ 2 * (H₁ + H₂) := by
      simp only [den0, mul_zero, Real.exp_zero, mul_one]
      ring
    exact hlim ▸ (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hDenNe : 4 * β ^ 2 * (H₁ + H₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ)) (add_pos hH₁ hH₂).ne'
  have hDiv : Tendsto (fun w ↦ num0 w / den0 w) (𝓝[>] 0) (𝓝 (1 / (H₁ + H₂))) := by
    have hlim : (4 * β ^ 2) / (4 * β ^ 2 * (H₁ + H₂)) = 1 / (H₁ + H₂) := by
      field_simp [hβ]
    exact hlim ▸ hNum.div hDen hDenNe
  refine hDiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : 0 ≤ w := le_of_lt hw
  rw [robinIntervalGreenReal_def, ← max_mul_of_nonneg a b hw0, ← min_mul_of_nonneg a b hw0]
  simp only [num0, den0, show w - max a b * w = (1 - max a b) * w by ring]

/-- Thick-slab ($w \to \infty$) asymptotic convergence of `robinIntervalGreenReal` around the
slab midpoint $z = w/2 + \zeta$, $z' = w/2 + \zeta'$ to the 1D free-space Yukawa/Helmholtz
kernel $\frac{1}{2\beta} e^{-\beta |\zeta - \zeta'|}$. -/
theorem tendsto_robinIntervalGreenReal_thickSlab
    {H₁ H₂ β : ℝ} (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (hβ : 0 < β) (ζ ζ' : ℝ) :
    Tendsto
      (fun w ↦ robinIntervalGreenReal w H₁ H₂ β (w / 2 + ζ) (w / 2 + ζ'))
      atTop (𝓝 (Real.exp (-β * |ζ - ζ'|) / (2 * β))) := by
  let numInf : ℝ → ℝ := fun w ↦
    ((β + H₁) * Real.exp (β * min ζ ζ') +
        (β - H₁) * Real.exp (-β * min ζ ζ') * Real.exp (-β * w)) *
      ((β + H₂) * Real.exp (-β * max ζ ζ') +
        (β - H₂) * Real.exp (β * max ζ ζ') * Real.exp (-β * w))
  let denInf : ℝ → ℝ := fun w ↦
    2 * β * ((β + H₁) * (β + H₂) - (β - H₁) * (β - H₂) * Real.exp (-2 * β * w))
  have hExp1 : Tendsto (fun w : ℝ ↦ Real.exp (-β * w)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ))
  have hExp2 : Tendsto (fun w : ℝ ↦ Real.exp (-2 * β * w)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have hNum :
      Tendsto numInf atTop
        (𝓝 ((β + H₁) * (β + H₂) * Real.exp (-β * |ζ - ζ'|))) := by
    have hF1 :
        Tendsto (fun w : ℝ ↦ (β + H₁) * Real.exp (β * min ζ ζ') +
            (β - H₁) * Real.exp (-β * min ζ ζ') * Real.exp (-β * w))
          atTop (𝓝 ((β + H₁) * Real.exp (β * min ζ ζ'))) := by
      simpa using tendsto_const_nhds.add
        (hExp1.const_mul ((β - H₁) * Real.exp (-β * min ζ ζ')))
    have hF2 :
        Tendsto (fun w : ℝ ↦ (β + H₂) * Real.exp (-β * max ζ ζ') +
            (β - H₂) * Real.exp (β * max ζ ζ') * Real.exp (-β * w))
          atTop (𝓝 ((β + H₂) * Real.exp (-β * max ζ ζ'))) := by
      simpa using tendsto_const_nhds.add
        (hExp1.const_mul ((β - H₂) * Real.exp (β * max ζ ζ')))
    have habs : max ζ ζ' - min ζ ζ' = |ζ - ζ'| := by
      rw [max_sub_min_eq_abs, abs_sub_comm]
    have hexp :
        Real.exp (β * min ζ ζ') * Real.exp (-β * max ζ ζ') =
          Real.exp (-β * (max ζ ζ' - min ζ ζ')) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hlim :
        (β + H₁) * Real.exp (β * min ζ ζ') * ((β + H₂) * Real.exp (-β * max ζ ζ')) =
          (β + H₁) * (β + H₂) * Real.exp (-β * |ζ - ζ'|) := by
      calc
        (β + H₁) * Real.exp (β * min ζ ζ') * ((β + H₂) * Real.exp (-β * max ζ ζ'))
            = (β + H₁) * (β + H₂) *
                (Real.exp (β * min ζ ζ') * Real.exp (-β * max ζ ζ')) := by
              ring
        _ = (β + H₁) * (β + H₂) * Real.exp (-β * |ζ - ζ'|) := by rw [hexp, habs]
    exact hlim ▸ hF1.mul hF2
  have hDen : Tendsto denInf atTop (𝓝 (2 * β * (β + H₁) * (β + H₂))) := by
    have hSub :
        Tendsto (fun w : ℝ ↦ (β + H₁) * (β + H₂) -
            (β - H₁) * (β - H₂) * Real.exp (-2 * β * w))
          atTop (𝓝 ((β + H₁) * (β + H₂))) := by
      simpa using tendsto_const_nhds.sub (hExp2.const_mul ((β - H₁) * (β - H₂)))
    have hlim : 2 * β * ((β + H₁) * (β + H₂)) = 2 * β * (β + H₁) * (β + H₂) := by ring
    exact hlim ▸ hSub.const_mul (2 * β)
  have hB1 : β + H₁ ≠ 0 := (add_pos hβ hH₁).ne'
  have hB2 : β + H₂ ≠ 0 := (add_pos hβ hH₂).ne'
  have hDenNe : 2 * β * (β + H₁) * (β + H₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hβ.ne') hB1) hB2
  have hDiv :
      Tendsto (fun w ↦ numInf w / denInf w) atTop
        (𝓝 (Real.exp (-β * |ζ - ζ'|) / (2 * β))) := by
    have hlim :
        ((β + H₁) * (β + H₂) * Real.exp (-β * |ζ - ζ'|)) /
          (2 * β * (β + H₁) * (β + H₂)) =
        Real.exp (-β * |ζ - ζ'|) / (2 * β) := by
      field_simp [hB1, hB2, hβ.ne']
    exact hlim ▸ hNum.div hDen hDenNe
  refine hDiv.congr' (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [robinIntervalGreenReal_def, max_add_add_left, min_add_add_left]
  simp only [numInf, denInf]
  set eHalf : ℝ := Real.exp (β * (w / 2))
  have heW : eHalf * eHalf ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)
  have hW : Real.exp (β * w) = eHalf * eHalf := by
    rw [show β * w = β * (w / 2) + β * (w / 2) by ring, Real.exp_add]
  have hNW : Real.exp (-β * w) = Real.exp (-2 * β * w) * (eHalf * eHalf) := by
    rw [show -β * w = -2 * β * w + (β * (w / 2) + β * (w / 2)) by ring,
      Real.exp_add, Real.exp_add]
  have hMin : Real.exp (β * (w / 2 + min ζ ζ')) = Real.exp (β * min ζ ζ') * eHalf := by
    rw [show β * (w / 2 + min ζ ζ') = β * min ζ ζ' + β * (w / 2) by ring, Real.exp_add]
  have hNMin :
      Real.exp (-β * (w / 2 + min ζ ζ')) =
        Real.exp (-β * min ζ ζ') * Real.exp (-β * w) * eHalf := by
    rw [show -β * (w / 2 + min ζ ζ') = (-β * min ζ ζ' + -β * w) + β * (w / 2) by ring,
      Real.exp_add, Real.exp_add]
  have hMax :
      Real.exp (β * (w - (w / 2 + max ζ ζ'))) = Real.exp (-β * max ζ ζ') * eHalf := by
    rw [show β * (w - (w / 2 + max ζ ζ')) = -β * max ζ ζ' + β * (w / 2) by ring, Real.exp_add]
  have hNMax :
      Real.exp (-β * (w - (w / 2 + max ζ ζ'))) =
        Real.exp (β * max ζ ζ') * Real.exp (-β * w) * eHalf := by
    rw [show -β * (w - (w / 2 + max ζ ζ')) = (β * max ζ ζ' + -β * w) + β * (w / 2) by ring,
      Real.exp_add, Real.exp_add]
  rw [← mul_div_mul_right _ _ heW]
  congr 1
  · rw [hMin, hNMin, hMax, hNMax]
    ring
  · rw [hW, hNW]
    ring

/-! ### 4. Positivity and Concrete Non-Vacuity Witnesses -/

/-- Strict positivity of the characteristic denominator for positive width $w > 0$,
nonnegative Robin coefficients $H_1, H_2 \ge 0$, and positive real parameter $\beta > 0$. -/
theorem robinCharacteristicDenom_ofReal_pos
    {w H₁ H₂ β : ℝ} (hw : 0 < w) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hβ : 0 < β) :
    0 < 2 * β *
      ((β + H₁) * (β + H₂) * Real.exp (β * w) -
        (β - H₁) * (β - H₂) * Real.exp (-β * w)) := by
  have h1 : |β - H₁| ≤ β + H₁ := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have h2 : |β - H₂| ≤ β + H₂ := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hProd : (β - H₁) * (β - H₂) ≤ (β + H₁) * (β + H₂) := by
    calc
      (β - H₁) * (β - H₂) ≤ |(β - H₁) * (β - H₂)| := le_abs_self _
      _ = |β - H₁| * |β - H₂| := abs_mul _ _
      _ ≤ (β + H₁) * (β + H₂) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
  have hPosProd : 0 < (β + H₁) * (β + H₂) := mul_pos (by linarith) (by linarith)
  have hExpLt : Real.exp (-β * w) < Real.exp (β * w) :=
    Real.exp_lt_exp.2 (by nlinarith)
  have hDiff :
      (β - H₁) * (β - H₂) * Real.exp (-β * w) <
        (β + H₁) * (β + H₂) * Real.exp (β * w) :=
    calc
      (β - H₁) * (β - H₂) * Real.exp (-β * w)
          ≤ (β + H₁) * (β + H₂) * Real.exp (-β * w) :=
            mul_le_mul_of_nonneg_right hProd (Real.exp_pos _).le
      _ < (β + H₁) * (β + H₂) * Real.exp (β * w) :=
            mul_lt_mul_of_pos_left hExpLt hPosProd
  exact mul_pos (by linarith) (sub_pos.2 hDiff)

/-- Nonvanishing of the complex characteristic denominator at positive real $\beta > 0$ when
$w > 0$ and $H_1, H_2 \ge 0$. -/
theorem robinCharacteristicDenom_ofReal_ne_zero
    {w H₁ H₂ β : ℝ} (hw : 0 < w) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hβ : 0 < β) :
    robinCharacteristicDenom w H₁ H₂ (β : ℂ) ≠ 0 := by
  have hpos := robinCharacteristicDenom_ofReal_pos hw hH₁ hH₂ hβ
  have hEq :
      robinCharacteristicDenom w H₁ H₂ (β : ℂ) =
        ((2 * β *
          ((β + H₁) * (β + H₂) * Real.exp (β * w) -
            (β - H₁) * (β - H₂) * Real.exp (-β * w)) : ℝ) : ℂ) := by
    rw [robinCharacteristicDenom_def]
    push_cast [Complex.ofReal_exp]
    rfl
  rw [hEq]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

private lemma robinMode_pos_of_nonneg {H β x : ℝ} (hH : 0 ≤ H) (hβ : 0 < β) (hx : 0 ≤ x) :
    0 < (β + H) * Real.exp (β * x) + (β - H) * Real.exp (-β * x) := by
  have hexp : Real.exp (-β * x) ≤ Real.exp (β * x) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h1 : (β + H) * Real.exp (-β * x) ≤ (β + H) * Real.exp (β * x) :=
    mul_le_mul_of_nonneg_left hexp (by linarith)
  have h2 : 0 < 2 * β * Real.exp (-β * x) := mul_pos (by linarith) (Real.exp_pos _)
  linarith

/-- Strict positivity of `robinIntervalGreenReal` across the entire slab $[0, w] \times [0, w]$
for $w > 0$, $H_1, H_2 \ge 0$, and $\beta > 0$. -/
theorem robinIntervalGreenReal_pos
    {w H₁ H₂ β z z' : ℝ} (hw : 0 < w) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hβ : 0 < β)
    (hz : z ∈ Set.Icc 0 w) (hz' : z' ∈ Set.Icc 0 w) :
    0 < robinIntervalGreenReal w H₁ H₂ β z z' := by
  rw [robinIntervalGreenReal_def]
  have hMin : 0 ≤ min z z' := le_min hz.1 hz'.1
  have hMax : 0 ≤ w - max z z' := sub_nonneg.2 (max_le hz.2 hz'.2)
  have hNum :
      0 <
        ((β + H₁) * Real.exp (β * min z z') + (β - H₁) * Real.exp (-β * min z z')) *
          ((β + H₂) * Real.exp (β * (w - max z z')) +
            (β - H₂) * Real.exp (-β * (w - max z z'))) :=
    mul_pos (robinMode_pos_of_nonneg hH₁ hβ hMin) (robinMode_pos_of_nonneg hH₂ hβ hMax)
  exact div_pos hNum (robinCharacteristicDenom_ofReal_pos hw hH₁ hH₂ hβ)

/-- Strict positivity of `robinIntervalGreenReal` at scaled slab coordinates $z = a w$,
$z' = b w$ for $a, b \in [0, 1]$, $w > 0$, $H_1, H_2 \ge 0$, and $\beta > 0$. -/
theorem robinIntervalGreenReal_scaled_pos
    {w H₁ H₂ β a b : ℝ} (hw : 0 < w) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hβ : 0 < β)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    0 < robinIntervalGreenReal w H₁ H₂ β (a * w) (b * w) := by
  have haw : a * w ∈ Set.Icc 0 w :=
    ⟨mul_nonneg ha.1 hw.le, by simpa using mul_le_mul_of_nonneg_right ha.2 hw.le⟩
  have hbw : b * w ∈ Set.Icc 0 w :=
    ⟨mul_nonneg hb.1 hw.le, by simpa using mul_le_mul_of_nonneg_right hb.2 hw.le⟩
  exact robinIntervalGreenReal_pos hw hH₁ hH₂ hβ haw hbw

end PDE
