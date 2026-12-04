module

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Gradient Methods for Skew-Gradient Dynamical Systems

Reusable discrete-gradient infrastructure on Euclidean spaces $\mathbb{R}^n$ (`Fin n → ℝ`),
including the discrete-gradient consistency and mean-value axioms, energy preservation for
skew-gradient integrators, and full verification of the three canonical discrete gradient
constructions (mean-value / averaged vector field, Gonzalez midpoint, and Itoh–Abe coordinate
increment) together with linear-gradient preservation and nonlinear Hamiltonian witnesses.

## Main declarations

- **Core predicates & energy preservation**: `NumericalAnalysis.IsDiscreteGradient`,
  `NumericalAnalysis.isDiscreteGradient_def`, `NumericalAnalysis.isDiscreteGradient_iff`,
  `NumericalAnalysis.IsLinearGradientPreserving`, `NumericalAnalysis.IsDiscreteSkewGradientStep`,
  `NumericalAnalysis.isDiscreteSkewGradientStep_iff_div`,
  `NumericalAnalysis.discreteSkewGradientStep_preserves_hamiltonian`.
- **Averaged vector field (mean-value) discrete gradient**:
  `NumericalAnalysis.avgDiscreteGradient`, `NumericalAnalysis.avgDiscreteGradient_def`,
  `NumericalAnalysis.avgDiscreteGradient_apply`, `NumericalAnalysis.avgDiscreteGradient_diag`,
  `NumericalAnalysis.dotProduct_avgDiscreteGradient_sub`,
  `NumericalAnalysis.continuous_avgDiscreteGradient`,
  `NumericalAnalysis.isDiscreteGradient_avgDiscreteGradient`,
  `NumericalAnalysis.isLinearGradientPreserving_avgDiscreteGradient`.
- **Gonzalez midpoint discrete gradient**: `NumericalAnalysis.midpointDiscreteGradient`,
  `NumericalAnalysis.midpointDiscreteGradient_def`,
  `NumericalAnalysis.midpointDiscreteGradient_self`,
  `NumericalAnalysis.midpointDiscreteGradient_of_ne`,
  `NumericalAnalysis.dotProduct_midpointDiscreteGradient_sub`,
  `NumericalAnalysis.continuous_midpointDiscreteGradient`,
  `NumericalAnalysis.isDiscreteGradient_midpointDiscreteGradient`,
  `NumericalAnalysis.isLinearGradientPreserving_midpointDiscreteGradient`.
- **Itoh–Abe coordinate increment discrete gradient**: `NumericalAnalysis.coordHybrid`,
  `NumericalAnalysis.coordDiscreteGradient`, `NumericalAnalysis.coordDiscreteGradient_def`,
  `NumericalAnalysis.coordDiscreteGradient_apply`, `NumericalAnalysis.coordDiscreteGradient_self`,
  `NumericalAnalysis.dotProduct_coordDiscreteGradient_sub`,
  `NumericalAnalysis.continuous_coordDiscreteGradient`,
  `NumericalAnalysis.isDiscreteGradient_coordDiscreteGradient`,
  `NumericalAnalysis.isLinearGradientPreserving_coordDiscreteGradient`.
- **Witnesses**: `NumericalAnalysis.coupledQuarticHamiltonian`,
  `NumericalAnalysis.isDiscreteGradient_coupledQuartic_avg`,
  `NumericalAnalysis.isDiscreteGradient_coupledQuartic_midpoint`,
  `NumericalAnalysis.isDiscreteGradient_coupledQuartic_coord`,
  `NumericalAnalysis.exists_not_isDiscreteGradient`,
  `NumericalAnalysis.exists_nonSkew_not_energyPreserving`.
-/

@[expose] public section

open PaperLib

namespace NumericalAnalysis

open scoped Matrix Topology

/-! ### Core Discrete Gradient Predicates and Skew-Gradient Integrators -/

section Core

variable {n : ℕ}

/-- A continuous map $\bar{\nabla} H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}^n$ is a
discrete gradient of $H : \mathbb{R}^n \to \mathbb{R}$ if it satisfies the discrete mean-value
identity $\bar{\nabla} H(x, x') \cdot (x' - x) = H(x') - H(x)$ for all $x, x'$ and consistency
$\bar{\nabla} H(x, x) = \nabla H(x)$ along the diagonal. -/
def IsDiscreteGradient (H : (Fin n → ℝ) → ℝ)
    (dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  Continuous (Function.uncurry dg) ∧
    (∀ x x' : Fin n → ℝ, dotProduct (dg x x') (x' - x) = H x' - H x) ∧
    (∀ x : Fin n → ℝ, dg x x = Dynamics.grad H x)

theorem isDiscreteGradient_def (H : (Fin n → ℝ) → ℝ)
    (dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) :
    IsDiscreteGradient H dg =
      (Continuous (Function.uncurry dg) ∧
        (∀ x x' : Fin n → ℝ, dotProduct (dg x x') (x' - x) = H x' - H x) ∧
        (∀ x : Fin n → ℝ, dg x x = Dynamics.grad H x)) := rfl

@[simp, grind =]
theorem isDiscreteGradient_iff {H : (Fin n → ℝ) → ℝ}
    {dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ} :
    IsDiscreteGradient H dg ↔
      Continuous (Function.uncurry dg) ∧
        (∀ x x' : Fin n → ℝ, dotProduct (dg x x') (x' - x) = H x' - H x) ∧
        (∀ x : Fin n → ℝ, dg x x = Dynamics.grad H x) := Iff.rfl

/-- Continuity of the uncurried map `(x, x') ↦ dg x x'` for a discrete gradient. -/
theorem IsDiscreteGradient.continuous {H : (Fin n → ℝ) → ℝ}
    {dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    (hdg : IsDiscreteGradient H dg) : Continuous (Function.uncurry dg) := hdg.1

/-- Discrete mean-value (direction-exactness) property `dg x x' ⬝ᵥ (x' - x) = H x' - H x`. -/
theorem IsDiscreteGradient.meanValue {H : (Fin n → ℝ) → ℝ}
    {dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    (hdg : IsDiscreteGradient H dg) (x x' : Fin n → ℝ) :
    dotProduct (dg x x') (x' - x) = H x' - H x := hdg.2.1 x x'

/-- Diagonal consistency property `dg x x = Dynamics.grad H x`. -/
theorem IsDiscreteGradient.consistent {H : (Fin n → ℝ) → ℝ}
    {dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    (hdg : IsDiscreteGradient H dg) (x : Fin n → ℝ) :
    dg x x = Dynamics.grad H x := hdg.2.2 x

/-- Predicate stating that a discrete-gradient operator `dg` reproduces the constant gradient `c`
on every affine function $x \mapsto c \cdot x + d$. -/
def IsLinearGradientPreserving
    (dg : ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ (c : Fin n → ℝ) (d : ℝ) (x x' : Fin n → ℝ), dg (fun y ↦ dotProduct c y + d) x x' = c

theorem isLinearGradientPreserving_def
    (dg : ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) :
    IsLinearGradientPreserving dg =
      ∀ (c : Fin n → ℝ) (d : ℝ) (x x' : Fin n → ℝ),
        dg (fun y ↦ dotProduct c y + d) x x' = c := rfl

/-- One step of a discrete-gradient skew-gradient integrator:
$x' - x = h \, \tilde{J}(x, x', h) \, \bar{\nabla} H(x, x')$. -/
def IsDiscreteSkewGradientStep
    (Jtilde : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (h : ℝ) (x x' : Fin n → ℝ) : Prop :=
  x' - x = h • (Jtilde x x' h).mulVec (dgH x x')

theorem isDiscreteSkewGradientStep_def
    (Jtilde : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (h : ℝ) (x x' : Fin n → ℝ) :
    IsDiscreteSkewGradientStep Jtilde dgH h x x' =
      (x' - x = h • (Jtilde x x' h).mulVec (dgH x x')) := rfl

/-- For nonzero step size `h ≠ 0`, `IsDiscreteSkewGradientStep` is equivalent to the divided
difference equation $h^{-1} (x' - x) = \tilde{J}(x, x', h) \, \bar{\nabla} H(x, x')$. -/
theorem isDiscreteSkewGradientStep_iff_div
    {Jtilde : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {h : ℝ} (hh : h ≠ 0) (x x' : Fin n → ℝ) :
    IsDiscreteSkewGradientStep Jtilde dgH h x x' ↔
      h⁻¹ • (x' - x) = (Jtilde x x' h).mulVec (dgH x x') := by
  rw [isDiscreteSkewGradientStep_def]
  constructor
  · intro hstep
    rw [hstep, smul_smul, inv_mul_cancel₀ hh, one_smul]
  · intro hdiv
    rw [← hdiv, smul_smul, mul_inv_cancel₀ hh, one_smul]

/-- Exact energy preservation for discrete-gradient integrators of skew-gradient systems:
if $\bar{\nabla} H$ is a discrete gradient of $H$ and $\tilde{J}(x, x', h)$ is skew-symmetric,
every step $x' - x = h \, \tilde{J}(x, x', h) \, \bar{\nabla} H(x, x')$ satisfies $H(x') = H(x)$. -/
theorem discreteSkewGradientStep_preserves_hamiltonian
    {H : (Fin n → ℝ) → ℝ}
    {dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {Jtilde : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {h : ℝ} {x x' : Fin n → ℝ}
    (hdg : IsDiscreteGradient H dgH)
    (hJ : (Jtilde x x' h).transpose = -(Jtilde x x' h))
    (hstep : IsDiscreteSkewGradientStep Jtilde dgH h x x') :
    H x' = H x := by
  have hsub : H x' - H x = 0 := by
    rw [← hdg.meanValue x x', hstep, dotProduct_smul, smul_eq_mul,
      Dynamics.dotProduct_mulVec_self_of_transpose_eq_neg hJ, mul_zero]
  exact sub_eq_zero.mp hsub

end Core

/-! ### Shared Calculus Helpers for Canonical Discrete Gradients -/

section Helpers

private lemma continuous_partialDeriv_of_contDiff {n : ℕ} {H : (Fin n → ℝ) → ℝ}
    (hH : ContDiff ℝ 1 H) (i : Fin n) :
    Continuous (Dynamics.partialDeriv i H) := by
  simpa only [Dynamics.partialDeriv_def] using
    (hH.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_grad_of_contDiff {n : ℕ} {H : (Fin n → ℝ) → ℝ}
    (hH : ContDiff ℝ 1 H) :
    Continuous (Dynamics.grad H) :=
  continuous_pi fun i ↦ continuous_partialDeriv_of_contDiff hH i

private lemma grad_affine {n : ℕ} (c : Fin n → ℝ) (d : ℝ) (y : Fin n → ℝ) :
    Dynamics.grad (fun z ↦ dotProduct c z + d) y = c := by
  have hlin : (fun z : Fin n → ℝ ↦ dotProduct c z + d) =
      fun z ↦ (∑ i : Fin n, c i * z i) + d := rfl
  ext i
  rw [Dynamics.grad_apply, hlin,
    Dynamics.partialDeriv_add i (Differentiable.differentiableAt (by fun_prop))
      (differentiableAt_const d),
    Dynamics.partialDeriv_const, add_zero,
    Dynamics.partialDeriv_finset_sum Finset.univ i
      (fun k _ ↦ Differentiable.differentiableAt (by fun_prop))]
  rw [Finset.sum_eq_single i]
  · rw [Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_coord_self, mul_one]
  · intro k _ hki
    rw [Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_coord_of_ne hki.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma hasDerivAt_segment {n : ℕ} {H : (Fin n → ℝ) → ℝ}
    (hH : ContDiff ℝ 1 H) (x x' : Fin n → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ H ((1 - t) • x + t • x'))
      (dotProduct (Dynamics.grad H ((1 - s) • x + s • x')) (x' - x)) s := by
  have hdiffH : DifferentiableAt ℝ H ((1 - s) • x + s • x') :=
    (hH.differentiable one_ne_zero).differentiableAt
  have hcurve : HasDerivAt (fun t : ℝ ↦ (1 - t) • x + t • x') (x' - x) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) • x) ((-1 : ℝ) • x) s := by
      simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const x
    have h2 : HasDerivAt (fun t : ℝ ↦ t • x') ((1 : ℝ) • x') s := by
      simpa using (hasDerivAt_id s).smul_const x'
    convert h1.add h2 using 1
    rw [neg_one_smul, one_smul, neg_add_eq_sub]
  have hcomp := hdiffH.hasFDerivAt.comp_hasDerivAt s hcurve
  rwa [Dynamics.fderiv_apply_eq_dotProduct_grad] at hcomp

end Helpers

/-! ### Mean-Value / Averaged Vector Field Discrete Gradient -/

section Averaged

variable {n : ℕ}

/-- Mean-value (averaged vector field) discrete gradient:
$\bar{\nabla}_1 H(x, x')_i = \int_0^1 \partial_i H((1 - s) x + s x') \, ds$. -/
noncomputable def avgDiscreteGradient (H : (Fin n → ℝ) → ℝ)
    (x x' : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ∫ s in (0 : ℝ)..1, Dynamics.partialDeriv i H ((1 - s) • x + s • x')

theorem avgDiscreteGradient_def (H : (Fin n → ℝ) → ℝ) :
    avgDiscreteGradient H =
      fun x x' i ↦ ∫ s in (0 : ℝ)..1, Dynamics.partialDeriv i H ((1 - s) • x + s • x') := rfl

@[simp, grind =]
theorem avgDiscreteGradient_apply (H : (Fin n → ℝ) → ℝ) (x x' : Fin n → ℝ) (i : Fin n) :
    avgDiscreteGradient H x x' i =
      ∫ s in (0 : ℝ)..1, Dynamics.partialDeriv i H ((1 - s) • x + s • x') := rfl

/-- Along the diagonal $x' = x$, the averaged discrete gradient equals $\nabla H(x)$. -/
theorem avgDiscreteGradient_diag (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    avgDiscreteGradient H x x = Dynamics.grad H x := by
  ext i
  have hpt : ∀ s : ℝ, (1 - s) • x + s • x = x := fun s ↦ by
    rw [← add_smul, sub_add_cancel, one_smul]
  simp only [avgDiscreteGradient_apply, hpt, intervalIntegral.integral_const, sub_zero,
    one_smul, Dynamics.grad_apply]

/-- Discrete mean-value property $\bar{\nabla}_1 H(x, x') \cdot (x' - x) = H(x') - H(x)$ for
any $C^1$ function $H : \mathbb{R}^n \to \mathbb{R}$. -/
theorem dotProduct_avgDiscreteGradient_sub {H : (Fin n → ℝ) → ℝ}
    (hH : ContDiff ℝ 1 H) (x x' : Fin n → ℝ) :
    dotProduct (avgDiscreteGradient H x x') (x' - x) = H x' - H x := by
  let g : ℝ → ℝ := fun s ↦ H ((1 - s) • x + s • x')
  let g' : ℝ → ℝ := fun s ↦ dotProduct (Dynamics.grad H ((1 - s) • x + s • x')) (x' - x)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' s) s :=
    fun s _ ↦ hasDerivAt_segment hH x x' s
  have hint_comp : ∀ i : Fin n,
      IntervalIntegrable
        (fun s ↦ Dynamics.partialDeriv i H ((1 - s) • x + s • x') * (x' - x) i)
        MeasureTheory.volume 0 1 := by
    intro i
    refine Continuous.intervalIntegrable ?_ 0 1
    exact ((continuous_partialDeriv_of_contDiff hH i).comp (by fun_prop)).mul continuous_const
  have hint_g' : IntervalIntegrable g' MeasureTheory.volume 0 1 := by
    have hfun : g' = fun s ↦
        ∑ i : Fin n, Dynamics.partialDeriv i H ((1 - s) • x + s • x') * (x' - x) i := by
      ext s; rfl
    rw [hfun]
    exact (IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_comp i).congr
      (fun s _ ↦ Finset.sum_apply s Finset.univ _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g'
  have hg1 : g 1 = H x' := by simp [g]
  have hg0 : g 0 = H x := by simp [g]
  rw [hg1, hg0] at hftc
  rw [← hftc, dotProduct]
  have hsum : (∫ s in (0 : ℝ)..1, g' s) =
      ∑ i : Fin n,
        ∫ s in (0 : ℝ)..1,
          Dynamics.partialDeriv i H ((1 - s) • x + s • x') * (x' - x) i := by
    have hfun : g' = fun s ↦
        ∑ i : Fin n, Dynamics.partialDeriv i H ((1 - s) • x + s • x') * (x' - x) i := by
      ext s; rfl
    rw [hfun]
    exact intervalIntegral.integral_finsetSum fun i _ ↦ hint_comp i
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [avgDiscreteGradient_apply, intervalIntegral.integral_mul_const]

/-- Continuity of the uncurried averaged discrete gradient for $H \in C^1(\mathbb{R}^n)$. -/
theorem continuous_avgDiscreteGradient {H : (Fin n → ℝ) → ℝ} (hH : ContDiff ℝ 1 H) :
    Continuous (Function.uncurry (avgDiscreteGradient H)) := by
  refine continuous_pi fun i ↦ ?_
  have hcont : Continuous
      (Function.uncurry fun (p : (Fin n → ℝ) × (Fin n → ℝ)) (s : ℝ) ↦
        Dynamics.partialDeriv i H ((1 - s) • p.1 + s • p.2)) :=
    (continuous_partialDeriv_of_contDiff hH i).comp (by fun_prop)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 1

/-- The averaged vector field construction `avgDiscreteGradient H` is a discrete gradient of
any $C^1$ function $H : \mathbb{R}^n \to \mathbb{R}$. -/
theorem isDiscreteGradient_avgDiscreteGradient {H : (Fin n → ℝ) → ℝ} (hH : ContDiff ℝ 1 H) :
    IsDiscreteGradient H (avgDiscreteGradient H) :=
  ⟨continuous_avgDiscreteGradient hH,
    dotProduct_avgDiscreteGradient_sub hH,
    avgDiscreteGradient_diag H⟩

/-- The averaged discrete gradient reproduces the constant gradient `c` on affine functions. -/
theorem isLinearGradientPreserving_avgDiscreteGradient :
    IsLinearGradientPreserving (avgDiscreteGradient (n := n)) := by
  intro c d x x'
  ext i
  have hpt : ∀ s : ℝ,
      Dynamics.partialDeriv i (fun y ↦ dotProduct c y + d) ((1 - s) • x + s • x') = c i :=
    fun s ↦ by rw [← Dynamics.grad_apply, grad_affine]
  simp only [avgDiscreteGradient_apply, hpt, intervalIntegral.integral_const, sub_zero, one_smul]

end Averaged

/-! ### Midpoint (Gonzalez) Discrete Gradient -/

section Midpoint

variable {n : ℕ}

/-- Midpoint (Gonzalez) discrete gradient:
$\bar{\nabla}_2 H(x, x') = \nabla H\bigl(\tfrac{1}{2}(x' + x)\bigr) +
\frac{H(x') - H(x) - \nabla H\bigl(\tfrac{1}{2}(x' + x)\bigr) \cdot (x' - x)}{\|x' - x\|^2}
(x' - x)$ for $x' \neq x$, and $\nabla H(x)$ for $x' = x$. -/
noncomputable def midpointDiscreteGradient (H : (Fin n → ℝ) → ℝ)
    (x x' : Fin n → ℝ) : Fin n → ℝ :=
  if x' = x then Dynamics.grad H x
  else
    let m : Fin n → ℝ := (1 / 2 : ℝ) • (x' + x)
    let v : Fin n → ℝ := x' - x
    Dynamics.grad H m +
      ((H x' - H x - dotProduct (Dynamics.grad H m) v) / dotProduct v v) • v

theorem midpointDiscreteGradient_def (H : (Fin n → ℝ) → ℝ) (x x' : Fin n → ℝ) :
    midpointDiscreteGradient H x x' =
      if x' = x then Dynamics.grad H x
      else
        let m : Fin n → ℝ := (1 / 2 : ℝ) • (x' + x)
        let v : Fin n → ℝ := x' - x
        Dynamics.grad H m +
          ((H x' - H x - dotProduct (Dynamics.grad H m) v) / dotProduct v v) • v := rfl

@[simp]
theorem midpointDiscreteGradient_self (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    midpointDiscreteGradient H x x = Dynamics.grad H x := by
  simp [midpointDiscreteGradient_def]

theorem midpointDiscreteGradient_of_ne (H : (Fin n → ℝ) → ℝ) {x x' : Fin n → ℝ}
    (hne : x' ≠ x) :
    midpointDiscreteGradient H x x' =
      Dynamics.grad H ((1 / 2 : ℝ) • (x' + x)) +
        ((H x' - H x - dotProduct (Dynamics.grad H ((1 / 2 : ℝ) • (x' + x))) (x' - x)) /
          dotProduct (x' - x) (x' - x)) • (x' - x) := by
  simp [midpointDiscreteGradient_def, hne]

private lemma dotProduct_self_ne_zero_of_ne {v : Fin n → ℝ} (hv : v ≠ 0) :
    dotProduct v v ≠ 0 := by
  intro hdot
  apply hv
  ext i
  have hsum : (∑ j : Fin n, v j * v j) = 0 := hdot
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ v j * v j :=
    fun j _ ↦ mul_self_nonneg (v j)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

/-- Discrete mean-value property $\bar{\nabla}_2 H(x, x') \cdot (x' - x) = H(x') - H(x)$,
holding unconditionally for every function $H : \mathbb{R}^n \to \mathbb{R}$. -/
theorem dotProduct_midpointDiscreteGradient_sub (H : (Fin n → ℝ) → ℝ) (x x' : Fin n → ℝ) :
    dotProduct (midpointDiscreteGradient H x x') (x' - x) = H x' - H x := by
  by_cases hne : x' = x
  · subst hne; simp
  · rw [midpointDiscreteGradient_of_ne H hne]
    set m : Fin n → ℝ := (1 / 2 : ℝ) • (x' + x)
    set v : Fin n → ℝ := x' - x
    have hv0 : v ≠ 0 := sub_ne_zero.mpr hne
    have hvv : dotProduct v v ≠ 0 := dotProduct_self_ne_zero_of_ne hv0
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hvv]
    ring

private lemma abs_proj_coord_le {w v : Fin n → ℝ} (hv : v ≠ 0) (j : Fin n) :
    |((dotProduct w v / dotProduct v v) • v) j| ≤ Real.sqrt (dotProduct w w) := by
  have hvv_pos : 0 < dotProduct v v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
      (dotProduct_self_ne_zero_of_ne hv).symm
  have hww_nonneg : 0 ≤ dotProduct w w :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
  have hcs : (dotProduct w v) ^ 2 ≤ dotProduct w w * dotProduct v v := by
    simpa only [dotProduct, sq] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) w v)
  have habs_wv : |dotProduct w v| ≤ Real.sqrt (dotProduct w w) * Real.sqrt (dotProduct v v) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hww_nonneg]
    exact Real.sqrt_le_sqrt hcs
  have hvj_sq : (v j) ^ 2 ≤ dotProduct v v := by
    simpa only [dotProduct, sq] using
      (Finset.single_le_sum (f := fun i : Fin n ↦ (v i) ^ 2)
        (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ j))
  have habs_vj : |v j| ≤ Real.sqrt (dotProduct v v) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hvj_sq
  have hsqrt_vv_pos : 0 < Real.sqrt (dotProduct v v) := Real.sqrt_pos.mpr hvv_pos
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_div, abs_of_pos hvv_pos]
  calc
    |dotProduct w v| / dotProduct v v * |v j|
      ≤ (Real.sqrt (dotProduct w w) * Real.sqrt (dotProduct v v)) / dotProduct v v *
          Real.sqrt (dotProduct v v) := by
        gcongr
    _ = Real.sqrt (dotProduct w w) *
          ((Real.sqrt (dotProduct v v) * Real.sqrt (dotProduct v v)) / dotProduct v v) := by
        ring
    _ = Real.sqrt (dotProduct w w) := by
        rw [Real.mul_self_sqrt hvv_pos.le, div_self hvv_pos.ne', mul_one]

/-- Continuity of the uncurried Gonzalez midpoint discrete gradient for
$H \in C^1(\mathbb{R}^n)$. -/
theorem continuous_midpointDiscreteGradient {H : (Fin n → ℝ) → ℝ} (hH : ContDiff ℝ 1 H) :
    Continuous (Function.uncurry (midpointDiscreteGradient H)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, x₀'⟩
  by_cases hne : x₀' ≠ x₀
  · have hopen : IsOpen {p : (Fin n → ℝ) × (Fin n → ℝ) | p.2 ≠ p.1} :=
      isOpen_ne_fun continuous_snd continuous_fst
    have hev : Function.uncurry (midpointDiscreteGradient H) =ᶠ[𝓝 (x₀, x₀')]
        fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
          Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1)) +
            ((H p.2 - H p.1 -
              dotProduct (Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1))) (p.2 - p.1)) /
              dotProduct (p.2 - p.1) (p.2 - p.1)) • (p.2 - p.1) := by
      filter_upwards [hopen.mem_nhds hne] with p hp
      exact midpointDiscreteGradient_of_ne H hp
    refine ContinuousAt.congr ?_ hev.symm
    have hcontH : Continuous H := (hH.continuous : Continuous H)
    have hcontG : Continuous (Dynamics.grad H) := continuous_grad_of_contDiff hH
    have hvv_ne : dotProduct (x₀' - x₀) (x₀' - x₀) ≠ 0 :=
      dotProduct_self_ne_zero_of_ne (sub_ne_zero.mpr hne)
    fun_prop (disch := exact hvv_ne)
  · push Not at hne
    subst x₀'
    rw [continuousAt_pi]
    intro j
    change ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        midpointDiscreteGradient H p.1 p.2 j) (x₀, x₀)
    have hcontG : Continuous (Dynamics.grad H) := continuous_grad_of_contDiff hH
    have hcontAvg : Continuous (Function.uncurry (avgDiscreteGradient H)) :=
      continuous_avgDiscreteGradient hH
    let corr : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦
      if p.2 = p.1 then 0
      else
        let m : Fin n → ℝ := (1 / 2 : ℝ) • (p.2 + p.1)
        let v : Fin n → ℝ := p.2 - p.1
        (((avgDiscreteGradient H p.1 p.2 - Dynamics.grad H m) ⬝ᵥ v / (v ⬝ᵥ v)) • v) j
    have hfun : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        midpointDiscreteGradient H p.1 p.2 j) =
        fun p ↦ Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1)) j + corr p := by
      ext p
      by_cases hp : p.2 = p.1
      · have hm : (1 / 2 : ℝ) • (p.1 + p.1) = p.1 := by
          ext i; simp; ring
        simp only [midpointDiscreteGradient_def, hp, ↓reduceIte, corr, add_zero]
        rw [hm]
      · rw [midpointDiscreteGradient_of_ne H hp, Pi.add_apply]
        simp only [corr, hp, ↓reduceIte]
        have hmv : H p.2 - H p.1 = dotProduct (avgDiscreteGradient H p.1 p.2) (p.2 - p.1) :=
          (dotProduct_avgDiscreteGradient_sub hH p.1 p.2).symm
        rw [hmv, ← sub_dotProduct]
    rw [hfun]
    have hm_cont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1)) j) :=
      (continuous_apply j).comp (hcontG.comp (by fun_prop))
    have hcorr_tendsto : Filter.Tendsto corr (𝓝 (x₀, x₀)) (𝓝 0) := by
      let errNorm : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦
        let w := avgDiscreteGradient H p.1 p.2 - Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1))
        Real.sqrt (dotProduct w w)
      have herr_tendsto : Filter.Tendsto errNorm (𝓝 (x₀, x₀)) (𝓝 0) := by
        have hcont_err : Continuous errNorm := by
          have hw : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
              avgDiscreteGradient H p.1 p.2 - Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1))) :=
            hcontAvg.sub (hcontG.comp (by fun_prop))
          exact Real.continuous_sqrt.comp (hw.dotProduct hw)
        have hm0 : (1 / 2 : ℝ) • (x₀ + x₀) = x₀ := by
          ext i; simp; ring
        have herr0 : errNorm (x₀, x₀) = 0 := by
          dsimp only [errNorm]
          rw [hm0, avgDiscreteGradient_diag, sub_self, zero_dotProduct, Real.sqrt_zero]
        have htend : Filter.Tendsto errNorm (𝓝 (x₀, x₀)) (𝓝 (errNorm (x₀, x₀))) :=
          hcont_err.continuousAt.tendsto
        rwa [herr0] at htend
      refine squeeze_zero_norm ?_ herr_tendsto
      intro p
      by_cases hp : p.2 = p.1
      · simp only [corr, hp, ↓reduceIte, norm_zero]
        exact Real.sqrt_nonneg _
      · simp only [corr, hp, ↓reduceIte, Real.norm_eq_abs]
        exact abs_proj_coord_le (sub_ne_zero.mpr hp) j
    have hm0 : (1 / 2 : ℝ) • (x₀ + x₀) = x₀ := by
      ext i; simp; ring
    have hcorr0 : corr (x₀, x₀) = 0 := by simp [corr]
    have hsum := hm_cont.continuousAt.tendsto.add hcorr_tendsto
    dsimp only at hsum
    rw [hm0, add_zero] at hsum
    rw [ContinuousAt]
    dsimp only
    rwa [hm0, hcorr0, add_zero]

/-- The Gonzalez midpoint construction `midpointDiscreteGradient H` is a discrete gradient of
any $C^1$ function $H : \mathbb{R}^n \to \mathbb{R}$. -/
theorem isDiscreteGradient_midpointDiscreteGradient {H : (Fin n → ℝ) → ℝ}
    (hH : ContDiff ℝ 1 H) :
    IsDiscreteGradient H (midpointDiscreteGradient H) :=
  ⟨continuous_midpointDiscreteGradient hH,
    dotProduct_midpointDiscreteGradient_sub H,
    midpointDiscreteGradient_self H⟩

/-- The Gonzalez midpoint discrete gradient reproduces `c` on affine functions. -/
theorem isLinearGradientPreserving_midpointDiscreteGradient :
    IsLinearGradientPreserving (midpointDiscreteGradient (n := n)) := by
  intro c d x x'
  by_cases hne : x' = x
  · subst hne; rw [midpointDiscreteGradient_self, grad_affine]
  · rw [midpointDiscreteGradient_of_ne _ hne, grad_affine]
    have hnum : (dotProduct c x' + d) - (dotProduct c x + d) - dotProduct c (x' - x) = 0 := by
      rw [dotProduct_sub]; ring
    rw [hnum, zero_div, zero_smul, add_zero]

end Midpoint

/-! ### Coordinate Increment (Itoh–Abe) Discrete Gradient -/

section CoordinateIncrement

variable {n : ℕ}

/-- Hybrid coordinate interpolation point between `x` and `x'` at stage `k : ℕ`:
takes coordinates `x' j` for `j < k` and `x j` for `j ≥ k`. -/
def coordHybrid (x x' : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  fun j : Fin n ↦ if (j : ℕ) < k then x' j else x j

theorem coordHybrid_def (x x' : Fin n → ℝ) (k : ℕ) :
    coordHybrid x x' k = fun j : Fin n ↦ if (j : ℕ) < k then x' j else x j := rfl

@[simp, grind =]
theorem coordHybrid_apply (x x' : Fin n → ℝ) (k : ℕ) (j : Fin n) :
    coordHybrid x x' k j = if (j : ℕ) < k then x' j else x j := rfl

@[simp]
theorem coordHybrid_zero (x x' : Fin n → ℝ) : coordHybrid x x' 0 = x := by
  ext j; simp

@[simp]
theorem coordHybrid_self (x : Fin n → ℝ) (k : ℕ) : coordHybrid x x k = x := by
  ext j; simp

theorem coordHybrid_of_le (x x' : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    coordHybrid x x' k = x' := by
  ext j
  have hj : (j : ℕ) < k := lt_of_lt_of_le j.isLt hk
  simp [hj]

theorem coordHybrid_succ_eq_add_single (x x' : Fin n → ℝ) (i : Fin n) :
    coordHybrid x x' (i.1 + 1) = coordHybrid x x' i.1 + (x' i - x i) • Pi.single i 1 := by
  ext j
  rw [coordHybrid_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordHybrid_apply]
  rcases lt_trichotomy (j : ℕ) i.1 with hlt | heq | hgt
  · have hlt' : (j : ℕ) < i.1 + 1 := Nat.lt_succ_of_lt hlt
    have hne : j ≠ i := Fin.ne_of_val_ne (ne_of_lt hlt)
    simp [hlt, hlt', Pi.single_eq_of_ne hne]
  · have hij : j = i := Fin.ext heq
    subst hij
    simp
  · have hnot1 : ¬((j : ℕ) < i.1 + 1) := by omega
    have hnot2 : ¬((j : ℕ) < i.1) := by omega
    have hne : j ≠ i := Fin.ne_of_val_ne (ne_of_gt hgt)
    simp [hnot1, hnot2, Pi.single_eq_of_ne hne]

/-- Coordinate increment (Itoh–Abe) discrete gradient:
$\bar{\nabla}_3 H(x, x')_i = \frac{H(x'_1, \dots, x'_i, x_{i+1}, \dots, x_n) -
H(x'_1, \dots, x'_{i-1}, x_i, \dots, x_n)}{x'_i - x_i}$ when $x'_i \neq x_i$, and
$\partial_i H(x'_1, \dots, x'_{i-1}, x_i, \dots, x_n)$ when $x'_i = x_i$. -/
noncomputable def coordDiscreteGradient (H : (Fin n → ℝ) → ℝ)
    (x x' : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦
    if x' i = x i then Dynamics.partialDeriv i H (coordHybrid x x' i.1)
    else (H (coordHybrid x x' (i.1 + 1)) - H (coordHybrid x x' i.1)) / (x' i - x i)

theorem coordDiscreteGradient_def (H : (Fin n → ℝ) → ℝ) (x x' : Fin n → ℝ) :
    coordDiscreteGradient H x x' =
      fun i ↦
        if x' i = x i then Dynamics.partialDeriv i H (coordHybrid x x' i.1)
        else (H (coordHybrid x x' (i.1 + 1)) - H (coordHybrid x x' i.1)) / (x' i - x i) := rfl

@[simp, grind =]
theorem coordDiscreteGradient_apply (H : (Fin n → ℝ) → ℝ) (x x' : Fin n → ℝ) (i : Fin n) :
    coordDiscreteGradient H x x' i =
      if x' i = x i then Dynamics.partialDeriv i H (coordHybrid x x' i.1)
      else (H (coordHybrid x x' (i.1 + 1)) - H (coordHybrid x x' i.1)) / (x' i - x i) := rfl

/-- Along the diagonal $x' = x$, the coordinate increment discrete gradient equals $\nabla H(x)$. -/
theorem coordDiscreteGradient_self (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordDiscreteGradient H x x = Dynamics.grad H x := by
  ext i; simp [Dynamics.grad_apply]

/-- Discrete mean-value property $\bar{\nabla}_3 H(x, x') \cdot (x' - x) = H(x') - H(x)$,
holding unconditionally for every function $H : \mathbb{R}^n \to \mathbb{R}$. -/
theorem dotProduct_coordDiscreteGradient_sub (H : (Fin n → ℝ) → ℝ) (x x' : Fin n → ℝ) :
    dotProduct (coordDiscreteGradient H x x') (x' - x) = H x' - H x := by
  have hterm : ∀ i : Fin n,
      coordDiscreteGradient H x x' i * (x' i - x i) =
        H (coordHybrid x x' (i.1 + 1)) - H (coordHybrid x x' i.1) := by
    intro i
    by_cases hxi : x' i = x i
    · have hhyb : coordHybrid x x' (i.1 + 1) = coordHybrid x x' i.1 := by
        rw [coordHybrid_succ_eq_add_single, hxi, sub_self, zero_smul, add_zero]
      simp [coordDiscreteGradient_apply, hxi, hhyb]
    · have hne : x' i - x i ≠ 0 := sub_ne_zero.mpr hxi
      simp [coordDiscreteGradient_apply, hxi, div_mul_cancel₀ _ hne]
  have hsum_k : ∀ k : ℕ, k ≤ n →
      (∑ j : Fin n, if (j : ℕ) < k then
        (H (coordHybrid x x' (j.1 + 1)) - H (coordHybrid x x' j.1)) else 0) =
      H (coordHybrid x x' k) - H (coordHybrid x x' 0) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk_lt : k < n := hk
      have ih' := ih (Nat.le_of_lt hk_lt)
      let ik : Fin n := ⟨k, hk_lt⟩
      have hsplit : (∑ j : Fin n, if (j : ℕ) < k + 1 then
          (H (coordHybrid x x' (j.1 + 1)) - H (coordHybrid x x' j.1)) else 0) =
          (∑ j : Fin n, if (j : ℕ) < k then
            (H (coordHybrid x x' (j.1 + 1)) - H (coordHybrid x x' j.1)) else 0) +
          (H (coordHybrid x x' (k + 1)) - H (coordHybrid x x' k)) := by
        have hsingle : (H (coordHybrid x x' (k + 1)) - H (coordHybrid x x' k)) =
            ∑ j : Fin n, if j = ik then
              (H (coordHybrid x x' (j.1 + 1)) - H (coordHybrid x x' j.1)) else 0 := by
          simp [ik]
        rw [hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases lt_trichotomy (j : ℕ) k with hlt | heq | hgt
        · have h1 : (j : ℕ) < k + 1 := Nat.lt_succ_of_lt hlt
          have hne : j ≠ ik := Fin.ne_of_val_ne (ne_of_lt hlt)
          simp [hlt, h1, hne]
        · have hij : j = ik := Fin.ext heq
          subst hij
          simp [ik]
        · have h1 : ¬((j : ℕ) < k + 1) := by omega
          have h2 : ¬((j : ℕ) < k) := by omega
          have hne : j ≠ ik := Fin.ne_of_val_ne (ne_of_gt hgt)
          simp [h1, h2, hne]
      rw [hsplit, ih']
      ring
  rw [dotProduct]
  have hcongr : (∑ i : Fin n, coordDiscreteGradient H x x' i * (x' - x) i) =
      ∑ j : Fin n, if (j : ℕ) < n then
        (H (coordHybrid x x' (j.1 + 1)) - H (coordHybrid x x' j.1)) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [i.isLt, ↓reduceIte, Pi.sub_apply]
    exact hterm i
  rw [hcongr, hsum_k n le_rfl, coordHybrid_zero, coordHybrid_of_le x x' le_rfl]

private lemma coordDiscreteGradient_eq_intervalIntegral {H : (Fin n → ℝ) → ℝ}
    (hH : ContDiff ℝ 1 H) (x x' : Fin n → ℝ) (i : Fin n) :
    coordDiscreteGradient H x x' i =
      ∫ s in (0 : ℝ)..1,
        Dynamics.partialDeriv i H (coordHybrid x x' i.1 + (s * (x' i - x i)) • Pi.single i 1) := by
  let w : Fin n → ℝ := coordHybrid x x' i.1
  let δ : ℝ := x' i - x i
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ Dynamics.partialDeriv i H (w + (s * δ) • Pi.single i (1 : ℝ)) * δ)
      MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact ((continuous_partialDeriv_of_contDiff hH i).comp (by fun_prop)).mul continuous_const
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ H (w + (t * δ) • Pi.single i (1 : ℝ)))
        (Dynamics.partialDeriv i H (w + (s * δ) • Pi.single i (1 : ℝ)) * δ) s := by
    intro s _
    have hdiffH : DifferentiableAt ℝ H (w + (s * δ) • Pi.single i (1 : ℝ)) :=
      (hH.differentiable one_ne_zero).differentiableAt
    have hline : HasDerivAt (fun t : ℝ ↦ w + (t * δ) • Pi.single i (1 : ℝ))
        (δ • Pi.single i (1 : ℝ)) s := by
      have hmul : HasDerivAt (fun t : ℝ ↦ t * δ) δ s := by
        simpa using (hasDerivAt_id s).mul_const δ
      simpa using (hmul.smul_const (Pi.single i (1 : ℝ))).const_add w
    have hcomp := hdiffH.hasFDerivAt.comp_hasDerivAt s hline
    rw [map_smul, smul_eq_mul, ← Dynamics.partialDeriv_apply, mul_comm] at hcomp
    exact hcomp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_mul_const] at hftc
  have h1 : w + ((1 : ℝ) * δ) • Pi.single i (1 : ℝ) = coordHybrid x x' (i.1 + 1) := by
    rw [one_mul, ← coordHybrid_succ_eq_add_single]
  have h0 : w + ((0 : ℝ) * δ) • Pi.single i (1 : ℝ) = coordHybrid x x' i.1 := by
    simp [w]
  rw [h1, h0] at hftc
  by_cases hxi : x' i = x i
  · simp only [coordDiscreteGradient_apply, hxi, ↓reduceIte, sub_self, mul_zero, zero_smul,
      add_zero, intervalIntegral.integral_const, sub_zero, one_smul]
  · have hδ : δ ≠ 0 := sub_ne_zero.mpr hxi
    rw [coordDiscreteGradient_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hxi),
      ← hftc, mul_div_cancel_right₀ _ hδ]

/-- Continuity of the uncurried Itoh–Abe coordinate increment discrete gradient for
$H \in C^1(\mathbb{R}^n)$. -/
theorem continuous_coordDiscreteGradient {H : (Fin n → ℝ) → ℝ} (hH : ContDiff ℝ 1 H) :
    Continuous (Function.uncurry (coordDiscreteGradient H)) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ coordDiscreteGradient H p.1 p.2 i)
  have heq : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ coordDiscreteGradient H p.1 p.2 i) =
      fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ∫ s in (0 : ℝ)..1,
          Dynamics.partialDeriv i H
            (coordHybrid p.1 p.2 i.1 + (s * (p.2 i - p.1 i)) • Pi.single i 1) := by
    ext p; exact coordDiscreteGradient_eq_intervalIntegral hH p.1 p.2 i
  rw [heq]
  have hhyb : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ coordHybrid p.1 p.2 i.1) := by
    refine continuous_pi fun j ↦ ?_
    by_cases hj : (j : ℕ) < i.1
    · have hfn : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ coordHybrid p.1 p.2 i.1 j) =
          fun p ↦ p.2 j := funext fun p ↦ by simp [coordHybrid_apply, hj]
      rw [hfn]
      exact (continuous_apply j).comp continuous_snd
    · have hfn : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ coordHybrid p.1 p.2 i.1 j) =
          fun p ↦ p.1 j := funext fun p ↦ by simp [coordHybrid_apply, hj]
      rw [hfn]
      exact (continuous_apply j).comp continuous_fst
  have hcont : Continuous
      (Function.uncurry fun (p : (Fin n → ℝ) × (Fin n → ℝ)) (s : ℝ) ↦
        Dynamics.partialDeriv i H
          (coordHybrid p.1 p.2 i.1 + (s * (p.2 i - p.1 i)) • Pi.single i 1)) := by
    refine (continuous_partialDeriv_of_contDiff hH i).comp ?_
    exact (hhyb.comp continuous_fst).add
      ((continuous_snd.mul ((((continuous_apply i).comp continuous_snd).comp continuous_fst).sub
        (((continuous_apply i).comp continuous_fst).comp continuous_fst))).smul continuous_const)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 1

/-- The Itoh–Abe coordinate increment construction `coordDiscreteGradient H` is a discrete
gradient of any $C^1$ function $H : \mathbb{R}^n \to \mathbb{R}$. -/
theorem isDiscreteGradient_coordDiscreteGradient {H : (Fin n → ℝ) → ℝ}
    (hH : ContDiff ℝ 1 H) :
    IsDiscreteGradient H (coordDiscreteGradient H) :=
  ⟨continuous_coordDiscreteGradient hH,
    dotProduct_coordDiscreteGradient_sub H,
    coordDiscreteGradient_self H⟩

/-- The Itoh–Abe coordinate increment discrete gradient reproduces `c` on affine functions. -/
theorem isLinearGradientPreserving_coordDiscreteGradient :
    IsLinearGradientPreserving (coordDiscreteGradient (n := n)) := by
  intro c d x x'
  ext i
  by_cases hxi : x' i = x i
  · rw [coordDiscreteGradient_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hxi h),
      ← Dynamics.grad_apply, grad_affine]
  · rw [coordDiscreteGradient_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hxi)]
    have hdiff : (dotProduct c (coordHybrid x x' (i.1 + 1)) + d) -
        (dotProduct c (coordHybrid x x' i.1) + d) = c i * (x' i - x i) := by
      rw [coordHybrid_succ_eq_add_single, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hdot : dotProduct c (Pi.single i (1 : ℝ)) = c i := by
        simp [dotProduct, Pi.single_apply]
      rw [hdot]
      ring
    rw [hdiff, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hxi)]

end CoordinateIncrement

/-! ### Non-Degenerate Intended-Domain Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Non-quadratic coupled quartic Hamiltonian $H(x_1, x_2) = x_1^4 + x_1 x_2^2 + x_2^2$ on
$\mathbb{R}^2$ (`Fin 2 → ℝ`). -/
def coupledQuarticHamiltonian (x : Fin 2 → ℝ) : ℝ :=
  x 0 ^ 4 + x 0 * x 1 ^ 2 + x 1 ^ 2

theorem coupledQuarticHamiltonian_def (x : Fin 2 → ℝ) :
    coupledQuarticHamiltonian x = x 0 ^ 4 + x 0 * x 1 ^ 2 + x 1 ^ 2 := rfl

/-- Smoothness (`ContDiff ℝ 1`) of `coupledQuarticHamiltonian`. -/
theorem contDiff_coupledQuarticHamiltonian : ContDiff ℝ 1 coupledQuarticHamiltonian := by
  have h0 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 0) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).of_le le_top
  have h1 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 1) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).of_le le_top
  exact (ContDiff.add (ContDiff.pow h0 4) (ContDiff.mul h0 (ContDiff.pow h1 2))).add
    (ContDiff.pow h1 2)

/-- All three canonical discrete gradient constructions (`avgDiscreteGradient`,
`midpointDiscreteGradient`, and `coordDiscreteGradient`) are valid discrete gradients of
`coupledQuarticHamiltonian` on $\mathbb{R}^2$. -/
theorem isDiscreteGradient_coupledQuartic_avg :
    IsDiscreteGradient coupledQuarticHamiltonian
      (avgDiscreteGradient coupledQuarticHamiltonian) :=
  isDiscreteGradient_avgDiscreteGradient contDiff_coupledQuarticHamiltonian

theorem isDiscreteGradient_coupledQuartic_midpoint :
    IsDiscreteGradient coupledQuarticHamiltonian
      (midpointDiscreteGradient coupledQuarticHamiltonian) :=
  isDiscreteGradient_midpointDiscreteGradient contDiff_coupledQuarticHamiltonian

theorem isDiscreteGradient_coupledQuartic_coord :
    IsDiscreteGradient coupledQuarticHamiltonian
      (coordDiscreteGradient coupledQuarticHamiltonian) :=
  isDiscreteGradient_coordDiscreteGradient contDiff_coupledQuarticHamiltonian

/-- Negative witness for `IsDiscreteGradient`: the zero map fails the discrete mean-value
identity on `coupledQuarticHamiltonian`. -/
theorem exists_not_isDiscreteGradient :
    ∃ (H : (Fin 2 → ℝ) → ℝ) (dg : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ),
      ContDiff ℝ 1 H ∧ ¬ IsDiscreteGradient H dg := by
  refine ⟨coupledQuarticHamiltonian, fun _ _ _ ↦ 0, contDiff_coupledQuarticHamiltonian, ?_⟩
  intro hdg
  have hmv := hdg.meanValue ![0, 0] ![1, 0]
  simp [coupledQuarticHamiltonian, dotProduct] at hmv

/-- Sharpness witness for `discreteSkewGradientStep_preserves_hamiltonian`: when the structure
matrix `J` is not skew-symmetric (here `J = 1`), a discrete-gradient step fails to preserve
the quadratic Hamiltonian $H(x_1, x_2) = x_1^2 + x_2^2$. -/
theorem exists_nonSkew_not_energyPreserving :
    ∃ (H : (Fin 2 → ℝ) → ℝ) (dgH : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ)
      (J : Matrix (Fin 2) (Fin 2) ℝ) (h : ℝ) (x x' : Fin 2 → ℝ),
      IsDiscreteGradient H dgH ∧
      J.transpose ≠ -J ∧
      IsDiscreteSkewGradientStep (fun _ _ _ ↦ J) dgH h x x' ∧
      H x' ≠ H x := by
  let H : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
  have h0_cd : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 0) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).of_le le_top
  have h1_cd : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 1) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).of_le le_top
  have hH : ContDiff ℝ 1 H := ContDiff.add (ContDiff.pow h0_cd 2) (ContDiff.pow h1_cd 2)
  have hd0 : Differentiable ℝ (fun z : Fin 2 → ℝ ↦ z 0) := h0_cd.differentiable one_ne_zero
  have hd1 : Differentiable ℝ (fun z : Fin 2 → ℝ ↦ z 1) := h1_cd.differentiable one_ne_zero
  have hd0_sq : Differentiable ℝ (fun z : Fin 2 → ℝ ↦ z 0 ^ 2) :=
    (ContDiff.pow h0_cd 2).differentiable one_ne_zero
  have hd1_sq : Differentiable ℝ (fun z : Fin 2 → ℝ ↦ z 1 ^ 2) :=
    (ContDiff.pow h1_cd 2).differentiable one_ne_zero
  let dgH := avgDiscreteGradient H
  have hdg : IsDiscreteGradient H dgH := isDiscreteGradient_avgDiscreteGradient hH
  let J : Matrix (Fin 2) (Fin 2) ℝ := 1
  let x : Fin 2 → ℝ := ![1, 0]
  let x' : Fin 2 → ℝ := ![3, 0]
  have hgrad_x : ∀ y : Fin 2 → ℝ, Dynamics.grad H y = fun i ↦ 2 * y i := by
    intro y; ext i
    fin_cases i
    · rw [Dynamics.grad_apply]
      change Dynamics.partialDeriv 0 (fun z : Fin 2 → ℝ ↦ z 0 ^ 2 + z 1 ^ 2) y = 2 * y 0
      rw [Dynamics.partialDeriv_add 0 (hd0_sq y) (hd1_sq y)]
      have hp0 : Dynamics.partialDeriv 0 (fun z : Fin 2 → ℝ ↦ z 0 ^ 2) y = 2 * y 0 := by
        have hsq : (fun z : Fin 2 → ℝ ↦ z 0 ^ 2) = fun z ↦ z 0 * z 0 := funext fun z ↦ sq (z 0)
        rw [hsq, Dynamics.partialDeriv_mul 0 (hd0 y) (hd0 y), Dynamics.partialDeriv_coord_self]
        ring
      have hp1 : Dynamics.partialDeriv 0 (fun z : Fin 2 → ℝ ↦ z 1 ^ 2) y = 0 := by
        have hsq : (fun z : Fin 2 → ℝ ↦ z 1 ^ 2) = fun z ↦ z 1 * z 1 := funext fun z ↦ sq (z 1)
        rw [hsq, Dynamics.partialDeriv_mul 0 (hd1 y) (hd1 y),
          Dynamics.partialDeriv_coord_of_ne (by decide)]
        ring
      rw [hp0, hp1, add_zero]
    · rw [Dynamics.grad_apply]
      change Dynamics.partialDeriv 1 (fun z : Fin 2 → ℝ ↦ z 0 ^ 2 + z 1 ^ 2) y = 2 * y 1
      rw [Dynamics.partialDeriv_add 1 (hd0_sq y) (hd1_sq y)]
      have hp0 : Dynamics.partialDeriv 1 (fun z : Fin 2 → ℝ ↦ z 0 ^ 2) y = 0 := by
        have hsq : (fun z : Fin 2 → ℝ ↦ z 0 ^ 2) = fun z ↦ z 0 * z 0 := funext fun z ↦ sq (z 0)
        rw [hsq, Dynamics.partialDeriv_mul 1 (hd0 y) (hd0 y),
          Dynamics.partialDeriv_coord_of_ne (by decide)]
        ring
      have hp1 : Dynamics.partialDeriv 1 (fun z : Fin 2 → ℝ ↦ z 1 ^ 2) y = 2 * y 1 := by
        have hsq : (fun z : Fin 2 → ℝ ↦ z 1 ^ 2) = fun z ↦ z 1 * z 1 := funext fun z ↦ sq (z 1)
        rw [hsq, Dynamics.partialDeriv_mul 1 (hd1 y) (hd1 y), Dynamics.partialDeriv_coord_self]
        ring
      rw [hp0, hp1, zero_add]
  have hdg_val : dgH x x' = ![4, 0] := by
    ext i
    dsimp only [dgH]
    rw [avgDiscreteGradient_apply]
    have hpt : ∀ s : ℝ, Dynamics.partialDeriv i H ((1 - s) • x + s • x') =
        2 * ((1 - s) * x i + s * x' i) := by
      intro s
      rw [← Dynamics.grad_apply, hgrad_x]
      simp
    simp_rw [hpt]
    fin_cases i
    · have hfn : (fun s : ℝ ↦ 2 * ((1 - s) * x 0 + s * x' 0)) = fun s ↦ 2 + 4 * s := by
        ext s; simp [x, x']; ring
      have hid : (∫ s in (0 : ℝ)..1, s) = 1 / 2 := by
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ (id t * id t) / 2) s s :=
          fun s _ ↦
            (((hasDerivAt_id s).mul (hasDerivAt_id s)).div_const 2).congr_deriv (by simp)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]
        norm_num
      change (∫ s in (0 : ℝ)..1, 2 * ((1 - s) * x 0 + s * x' 0)) = 4
      rw [hfn, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hid]
      norm_num
    · have hfn : (fun s : ℝ ↦ 2 * ((1 - s) * x 1 + s * x' 1)) = fun _ ↦ 0 := by
        ext s; simp [x, x']
      change (∫ s in (0 : ℝ)..1, 2 * ((1 - s) * x 1 + s * x' 1)) = 0
      rw [hfn, intervalIntegral.integral_const]
      norm_num
  have hJ : J.transpose ≠ -J := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [J] at h00
  have hstep : IsDiscreteSkewGradientStep (fun _ _ _ ↦ J) dgH (1 / 2) x x' := by
    rw [isDiscreteSkewGradientStep_def, hdg_val]
    ext i; fin_cases i <;> norm_num [J, x, x']
  have hneH : H x' ≠ H x := by
    norm_num [H, x, x']
  exact ⟨H, dgH, J, 1 / 2, x, x', hdg, hJ, hstep, hneH⟩

end Witnesses

end NumericalAnalysis
