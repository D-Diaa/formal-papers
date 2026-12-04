/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Holder.Inverse
public import PaperLib.Analysis.Holder.PeriodicC2
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Periodic Second-Order Linear Elliptic Operators, Maximum Principles, and Uniqueness

This module develops the foundational theory of one-dimensional $T$-periodic second-order linear
elliptic operators
`L_{a,b,c} u(x) = a(x) u''(x) + b(x) u'(x) + c(x) u(x)` (`PeriodicElliptic.periodicEllipticOp`) and
their $T$-periodic positive principal eigenpairs (`PeriodicElliptic.IsPeriodicEllipticEigenpair`):

1. **Operator API and transformations**: pointwise linearity, constant-potential shifts, exponential
   tilting `exp (λ x) * L (exp (-λ x) ψ)`, spatial rescaling, and spatial reflection.
2. **Weak and strong periodic minimum principles**: global-minimum calculus, negativity/positivity
   comparison (`PeriodicElliptic.nonneg_of_periodicEllipticOp_le_zero`), and the 1D Hopf barrier
   strong minimum principle (`PeriodicElliptic.strict_pos_of_periodicEllipticOp_le_zero`).
3. **Sub- and supersolution eigenvalue bounds, uniqueness, reflection symmetry, and `C^{2,α}`
   regularity bootstrap**: `PeriodicElliptic.le_of_subsol_periodicElliptic`,
   `PeriodicElliptic.ge_of_supersol_periodicElliptic`,
   `PeriodicElliptic.eq_of_isPeriodicEllipticEigenpair`,
   `PeriodicElliptic.exists_pos_smul_eq_of_isPeriodicEllipticEigenpair`,
   `PeriodicElliptic.even_of_isPeriodicEllipticEigenpair`, and
   `PeriodicElliptic.periodicC2HolderSpace_of_isPeriodicEllipticEigenpair`.
4. **Concrete positive and sharpness witnesses**.

## Main declarations

* `PeriodicElliptic.periodicEllipticOp`, `PeriodicElliptic.periodicEllipticOp_def`,
  `PeriodicElliptic.periodicEllipticOp_apply`, `PeriodicElliptic.periodicEllipticOp_tilt`.
* `PeriodicElliptic.IsPeriodicEllipticEigenpair`,
  `PeriodicElliptic.isPeriodicEllipticEigenpair_def`,
  `PeriodicElliptic.isPeriodicEllipticEigenpair_iff`,
  `PeriodicElliptic.IsPeriodicEllipticEigenpair.add_potential`,
  `PeriodicElliptic.IsPeriodicEllipticEigenpair.rescale`,
  `PeriodicElliptic.IsPeriodicEllipticEigenpair.reflect`.
* `PeriodicElliptic.nonneg_of_periodicEllipticOp_le_zero`,
  `PeriodicElliptic.eq_zero_of_periodicEllipticOp_eq_zero`,
  `PeriodicElliptic.strict_pos_of_periodicEllipticOp_le_zero`.
* `PeriodicElliptic.le_of_subsol_periodicElliptic`,
  `PeriodicElliptic.ge_of_supersol_periodicElliptic`,
  `PeriodicElliptic.eq_of_isPeriodicEllipticEigenpair`,
  `PeriodicElliptic.exists_pos_smul_eq_of_isPeriodicEllipticEigenpair`,
  `PeriodicElliptic.even_of_isPeriodicEllipticEigenpair`,
  `PeriodicElliptic.periodicC2HolderSpace_of_isPeriodicEllipticEigenpair`.
-/

public section

noncomputable section

namespace PeriodicElliptic

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff NNReal

/-! ### 1. Pointwise Operator Definition and Algebraic API -/

section Operator

/-- One-dimensional second-order elliptic differential operator
`L_{a,b,c} u(x) = a(x) u''(x) + b(x) u'(x) + c(x) u(x)`. -/
def periodicEllipticOp (a b c u : ℝ → ℝ) (x : ℝ) : ℝ :=
  a x * deriv (deriv u) x + b x * deriv u x + c x * u x

/-- Definitional unfolding of `PeriodicElliptic.periodicEllipticOp`. -/
lemma periodicEllipticOp_def (a b c u : ℝ → ℝ) :
    periodicEllipticOp a b c u =
      fun x ↦ a x * deriv (deriv u) x + b x * deriv u x + c x * u x := by
  ext x; rw [periodicEllipticOp]

/-- Pointwise evaluation of `PeriodicElliptic.periodicEllipticOp`. -/
@[simp, grind =]
lemma periodicEllipticOp_apply (a b c u : ℝ → ℝ) (x : ℝ) :
    periodicEllipticOp a b c u x =
      a x * deriv (deriv u) x + b x * deriv u x + c x * u x := by
  rw [periodicEllipticOp]

/-- `periodicEllipticOp` vanishes on the zero function. -/
@[simp]
lemma periodicEllipticOp_zero_right (a b c : ℝ → ℝ) :
    periodicEllipticOp a b c 0 = 0 := by
  ext x; simp [periodicEllipticOp_apply]

/-- Action of `periodicEllipticOp` on a constant function `x ↦ r`. -/
lemma periodicEllipticOp_const (a b c : ℝ → ℝ) (r x : ℝ) :
    periodicEllipticOp a b c (fun _ ↦ r) x = c x * r := by
  have h1 : deriv (fun _ : ℝ ↦ r) = 0 := funext fun _ ↦ deriv_const _ r
  simp [periodicEllipticOp_apply, h1]

/-- Additivity of `periodicEllipticOp` at a `C^2` point. -/
theorem periodicEllipticOp_add (a b c : ℝ → ℝ) {u v : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    periodicEllipticOp a b c (u + v) x =
      periodicEllipticOp a b c u x + periodicEllipticOp a b c v x := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt two_ne_zero
  have hv1 : DifferentiableAt ℝ v x := hv.differentiableAt two_ne_zero
  have hu_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero
  have hv_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y :=
    (hv.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero
  have hdu : DifferentiableAt ℝ (deriv u) x :=
    (hu.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdv : DifferentiableAt ℝ (deriv v) x :=
    (hv.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd_ev : deriv (u + v) =ᶠ[𝓝 x] fun y ↦ deriv u y + deriv v y := by
    filter_upwards [hu_ev, hv_ev] with y hy1 hy2; exact deriv_fun_add hy1 hy2
  have hdd := (EventuallyEq.hasDerivAt_iff hd_ev).mpr (hdu.hasDerivAt.add hdv.hasDerivAt)
  simp only [periodicEllipticOp_apply, Pi.add_apply, deriv_add hu1 hv1, hdd.deriv]
  ring

/-- Negation linearity of `periodicEllipticOp`. -/
lemma periodicEllipticOp_neg (a b c u : ℝ → ℝ) (x : ℝ) :
    periodicEllipticOp a b c (-u) x = -periodicEllipticOp a b c u x := by
  have h1 : deriv (-u) = -deriv u := funext fun _ ↦ deriv.neg
  have h2 : deriv (-deriv u) = -deriv (deriv u) := funext fun _ ↦ deriv.neg
  simp [periodicEllipticOp_apply, h1, h2]
  ring

/-- Subtraction linearity of `periodicEllipticOp` at a `C^2` point. -/
theorem periodicEllipticOp_sub (a b c : ℝ → ℝ) {u v : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    periodicEllipticOp a b c (u - v) x =
      periodicEllipticOp a b c u x - periodicEllipticOp a b c v x := by
  have hv_neg : ContDiffAt ℝ 2 (-v) x := hv.neg
  rw [sub_eq_add_neg, periodicEllipticOp_add a b c hu hv_neg,
    periodicEllipticOp_neg, sub_eq_add_neg]

/-- Constant scalar multiplication linearity of `periodicEllipticOp`. -/
lemma periodicEllipticOp_const_mul (a b c : ℝ → ℝ) (r : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    periodicEllipticOp a b c (fun y ↦ r * u y) x = r * periodicEllipticOp a b c u x := by
  have h1 : deriv (fun y ↦ r * u y) = fun y ↦ r * deriv u y :=
    funext fun y ↦ deriv_const_mul_field r
  have h2 : deriv (fun y ↦ r * deriv u y) x = r * deriv (deriv u) x :=
    deriv_const_mul_field r
  simp only [periodicEllipticOp_apply, h1, h2]
  ring

/-- Exponential conjugation formula: for `C²` `ψ`,
`e^{λ x} L_{a,b,c}(y ↦ e^{-λ y} ψ y)(x) = L_{a, b - 2 λ a, λ² a - λ b + c} ψ(x)`. -/
theorem periodicEllipticOp_tilt (a b c : ℝ → ℝ) (lam : ℝ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (x : ℝ) :
    Real.exp (lam * x) * periodicEllipticOp a b c (fun y ↦ Real.exp (-lam * y) * ψ y) x =
      periodicEllipticOp a (fun y ↦ b y - 2 * lam * a y)
        (fun y ↦ lam ^ 2 * a y - lam * b y + c y) ψ x := by
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable two_ne_zero
  have hψ2 : Differentiable ℝ (deriv ψ) :=
    ((contDiff_succ_iff_deriv.mp
      (by exact_mod_cast hψ : ContDiff ℝ ((1 : ℕ) + 1) ψ)).2.2).differentiable one_ne_zero
  have hexp : ∀ μ : ℝ, ∀ y : ℝ,
      HasDerivAt (fun z ↦ Real.exp (μ * z)) (μ * Real.exp (μ * y)) y := fun μ y ↦ by
    simpa [mul_comm] using ((hasDerivAt_id y).const_mul μ).exp
  have hd1 : ∀ y, deriv (fun z ↦ Real.exp (-lam * z) * ψ z) y =
      Real.exp (-lam * y) * (deriv ψ y - lam * ψ y) := fun y ↦ by
    have h : HasDerivAt (fun z ↦ Real.exp (-lam * z) * ψ z)
        (Real.exp (-lam * y) * (deriv ψ y - lam * ψ y)) y :=
      ((hexp (-lam) y).mul (hψ1 y).hasDerivAt).congr_deriv (by ring)
    exact h.deriv
  have hd2 : deriv (deriv (fun z ↦ Real.exp (-lam * z) * ψ z)) x =
      Real.exp (-lam * x) * (deriv (deriv ψ) x - 2 * lam * deriv ψ x + lam ^ 2 * ψ x) := by
    rw [show deriv (fun z ↦ Real.exp (-lam * z) * ψ z) =
      fun y ↦ Real.exp (-lam * y) * (deriv ψ y - lam * ψ y) from funext hd1]
    have h : HasDerivAt (fun y ↦ Real.exp (-lam * y) * (deriv ψ y - lam * ψ y))
        (Real.exp (-lam * x) * (deriv (deriv ψ) x - 2 * lam * deriv ψ x + lam ^ 2 * ψ x)) x :=
      ((hexp (-lam) x).mul
        ((hψ2 x).hasDerivAt.sub ((hψ1 x).hasDerivAt.const_mul lam))).congr_deriv
          (by simp only [Pi.sub_apply]; ring)
    exact h.deriv
  rw [periodicEllipticOp_apply, hd1 x, hd2, periodicEllipticOp_apply]
  have hmul : Real.exp (lam * x) * Real.exp (-lam * x) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (lam * x) *
        (a x * (Real.exp (-lam * x) * (deriv (deriv ψ) x - 2 * lam * deriv ψ x + lam ^ 2 * ψ x)) +
         b x * (Real.exp (-lam * x) * (deriv ψ x - lam * ψ x)) +
         c x * (Real.exp (-lam * x) * ψ x))
      = (Real.exp (lam * x) * Real.exp (-lam * x)) *
          (a x * (deriv (deriv ψ) x - 2 * lam * deriv ψ x + lam ^ 2 * ψ x) +
           b x * (deriv ψ x - lam * ψ x) + c x * ψ x) := by ring
    _ = a x * deriv (deriv ψ) x + (b x - 2 * lam * a x) * deriv ψ x +
          (lam ^ 2 * a x - lam * b x + c x) * ψ x := by rw [hmul, one_mul]; ring

end Operator

/-! ### 2. Periodic Principal Eigenpair Predicate -/

section Eigenpair

/-- Predicate asserting that `(k, φ)` is a `T`-periodic principal eigenpair of `L_{a,b,c}`:
`T > 0`, `φ ∈ C^2(ℝ)`, `φ` is `T`-periodic, `φ > 0` everywhere, and `L_{a,b,c} φ = k φ`. -/
def IsPeriodicEllipticEigenpair (T : ℝ) (a b c : ℝ → ℝ) (k : ℝ) (φ : ℝ → ℝ) : Prop :=
  0 < T ∧ ContDiff ℝ 2 φ ∧ Function.Periodic φ T ∧ (∀ x, 0 < φ x) ∧
    ∀ x, periodicEllipticOp a b c φ x = k * φ x

/-- Definitional unfolding of `PeriodicElliptic.IsPeriodicEllipticEigenpair`. -/
lemma isPeriodicEllipticEigenpair_def (T : ℝ) (a b c : ℝ → ℝ) (k : ℝ) (φ : ℝ → ℝ) :
    IsPeriodicEllipticEigenpair T a b c k φ =
      (0 < T ∧ ContDiff ℝ 2 φ ∧ Function.Periodic φ T ∧ (∀ x, 0 < φ x) ∧
        ∀ x, periodicEllipticOp a b c φ x = k * φ x) := by
  rw [IsPeriodicEllipticEigenpair]

/-- Equivalence characterization of `PeriodicElliptic.IsPeriodicEllipticEigenpair`. -/
@[simp, grind =]
lemma isPeriodicEllipticEigenpair_iff (T : ℝ) (a b c : ℝ → ℝ) (k : ℝ) (φ : ℝ → ℝ) :
    IsPeriodicEllipticEigenpair T a b c k φ ↔
      0 < T ∧ ContDiff ℝ 2 φ ∧ Function.Periodic φ T ∧ (∀ x, 0 < φ x) ∧
        ∀ x, periodicEllipticOp a b c φ x = k * φ x := by
  rw [isPeriodicEllipticEigenpair_def]

variable {T : ℝ} {a b c : ℝ → ℝ} {k : ℝ} {φ : ℝ → ℝ}

/-- Period positivity from `IsPeriodicEllipticEigenpair`. -/
lemma IsPeriodicEllipticEigenpair.period_pos (h : IsPeriodicEllipticEigenpair T a b c k φ) :
    0 < T := h.1

/-- `C^2` regularity from `IsPeriodicEllipticEigenpair`. -/
lemma IsPeriodicEllipticEigenpair.contDiff (h : IsPeriodicEllipticEigenpair T a b c k φ) :
    ContDiff ℝ 2 φ := h.2.1

/-- Continuity from `IsPeriodicEllipticEigenpair`. -/
lemma IsPeriodicEllipticEigenpair.continuous (h : IsPeriodicEllipticEigenpair T a b c k φ) :
    Continuous φ := h.contDiff.continuous

/-- Periodicity from `IsPeriodicEllipticEigenpair`. -/
lemma IsPeriodicEllipticEigenpair.periodic (h : IsPeriodicEllipticEigenpair T a b c k φ) :
    Function.Periodic φ T := h.2.2.1

/-- Strict positivity from `IsPeriodicEllipticEigenpair`. -/
lemma IsPeriodicEllipticEigenpair.pos (h : IsPeriodicEllipticEigenpair T a b c k φ) (x : ℝ) :
    0 < φ x := h.2.2.2.1 x

/-- Eigenvalue equation from `IsPeriodicEllipticEigenpair`. -/
lemma IsPeriodicEllipticEigenpair.eigen_eq (h : IsPeriodicEllipticEigenpair T a b c k φ) (x : ℝ) :
    periodicEllipticOp a b c φ x = k * φ x := h.2.2.2.2 x

/-- Scaling a principal eigenfunction by a positive constant preserves
`IsPeriodicEllipticEigenpair`. -/
theorem IsPeriodicEllipticEigenpair.const_mul (h : IsPeriodicEllipticEigenpair T a b c k φ)
    {C : ℝ} (hC : 0 < C) :
    IsPeriodicEllipticEigenpair T a b c k (fun x ↦ C * φ x) :=
  ⟨h.period_pos, contDiff_const.mul h.contDiff, fun x ↦ by simp [h.periodic x],
    fun x ↦ mul_pos hC (h.pos x), fun x ↦ by
      rw [periodicEllipticOp_const_mul, h.eigen_eq x]; ring⟩

/-- Shifting the zeroth-order coefficient `c` by a constant `κ` shifts the eigenvalue by `κ`. -/
theorem IsPeriodicEllipticEigenpair.add_potential (h : IsPeriodicEllipticEigenpair T a b c k φ)
    (κ : ℝ) :
    IsPeriodicEllipticEigenpair T a b (fun x ↦ c x + κ) (k + κ) φ :=
  ⟨h.period_pos, h.contDiff, h.periodic, fun x ↦ h.pos x, fun x ↦ by
    have he := h.eigen_eq x
    simp only [periodicEllipticOp_apply] at he ⊢
    linarith⟩

/-- Rescaling the spatial variable `x ↦ L * x` (`L > 0`) maps a `T`-periodic eigenpair to a
`(T / L)`-periodic eigenpair with rescaled coefficients and the same eigenvalue. -/
theorem IsPeriodicEllipticEigenpair.rescale (h : IsPeriodicEllipticEigenpair T a b c k φ)
    {L : ℝ} (hL : 0 < L) :
    IsPeriodicEllipticEigenpair (T / L) (fun x ↦ a (L * x) / L ^ 2)
      (fun x ↦ b (L * x) / L) (fun x ↦ c (L * x)) k (fun x ↦ φ (L * x)) := by
  have hφ1 : Differentiable ℝ φ := h.contDiff.differentiable two_ne_zero
  have hφ2 : Differentiable ℝ (deriv φ) :=
    ((contDiff_succ_iff_deriv.mp
      (by exact_mod_cast h.contDiff : ContDiff ℝ ((1 : ℕ) + 1) φ)).2.2).differentiable one_ne_zero
  have hd1 : ∀ x, deriv (fun y ↦ φ (L * y)) x = L * deriv φ (L * x) := fun x ↦ by
    have hs : HasDerivAt (fun y ↦ φ (L * y)) (L * deriv φ (L * x)) x := by
      convert (hφ1 (L * x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul L) using 1
      · rfl
      · ring
    exact hs.deriv
  have hd2 : ∀ x, deriv (deriv (fun y ↦ φ (L * y))) x = L ^ 2 * deriv (deriv φ) (L * x) :=
    fun x ↦ by
      rw [show deriv (fun y ↦ φ (L * y)) = fun y ↦ L * deriv φ (L * y) from funext hd1]
      have hs : HasDerivAt (fun y ↦ L * deriv φ (L * y)) (L ^ 2 * deriv (deriv φ) (L * x)) x := by
        convert ((hφ2 (L * x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul L)).const_mul L
          using 1
        · rfl
        · ring
      exact hs.deriv
  refine ⟨div_pos h.period_pos hL, h.contDiff.comp (contDiff_const.mul contDiff_id), fun x ↦ ?_,
    fun x ↦ h.pos (L * x), fun x ↦ ?_⟩
  · dsimp only
    rw [mul_add, mul_div_cancel₀ _ hL.ne', h.periodic (L * x)]
  · rw [periodicEllipticOp_apply, hd1 x, hd2 x]
    have he := h.eigen_eq (L * x)
    rw [periodicEllipticOp_apply] at he
    calc (a (L * x) / L ^ 2) * (L ^ 2 * deriv (deriv φ) (L * x)) +
          (b (L * x) / L) * (L * deriv φ (L * x)) + c (L * x) * φ (L * x)
        = a (L * x) * deriv (deriv φ) (L * x) + b (L * x) * deriv φ (L * x) +
            c (L * x) * φ (L * x) := by field_simp [hL.ne']
      _ = k * φ (L * x) := he

/-- Spatial reflection `x ↦ φ (-x)` preserves `IsPeriodicEllipticEigenpair` while reflecting
`a`, `c`, and negating/reflecting `b`. -/
theorem IsPeriodicEllipticEigenpair.reflect (h : IsPeriodicEllipticEigenpair T a b c k φ) :
    IsPeriodicEllipticEigenpair T (fun x ↦ a (-x)) (fun x ↦ -b (-x)) (fun x ↦ c (-x)) k
      (fun x ↦ φ (-x)) := by
  have hφ1 : Differentiable ℝ φ := h.contDiff.differentiable two_ne_zero
  have hφ2 : Differentiable ℝ (deriv φ) :=
    ((contDiff_succ_iff_deriv.mp
      (by exact_mod_cast h.contDiff : ContDiff ℝ ((1 : ℕ) + 1) φ)).2.2).differentiable one_ne_zero
  have hd1 : ∀ x, deriv (fun y ↦ φ (-y)) x = -deriv φ (-x) := fun x ↦ by
    have hs : HasDerivAt (fun y ↦ φ (-y)) (-deriv φ (-x)) x := by
      convert (hφ1 (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg using 1
      · rfl
      · ring
    exact hs.deriv
  have hd2 : ∀ x, deriv (deriv (fun y ↦ φ (-y))) x = deriv (deriv φ) (-x) := fun x ↦ by
    rw [show deriv (fun y ↦ φ (-y)) = fun y ↦ -deriv φ (-y) from funext hd1]
    have hs : HasDerivAt (fun y ↦ -deriv φ (-y)) (deriv (deriv φ) (-x)) x := by
      convert ((hφ2 (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg).neg using 1
      · rfl
      · ring
    exact hs.deriv
  refine ⟨h.period_pos, h.contDiff.comp contDiff_neg, fun x ↦ ?_, fun x ↦ h.pos (-x), fun x ↦ ?_⟩
  · dsimp only
    rw [neg_add, ← sub_eq_add_neg, h.periodic.sub_eq (-x)]
  · rw [periodicEllipticOp_apply, hd1 x, hd2 x]
    have he := h.eigen_eq (-x)
    rw [periodicEllipticOp_apply] at he
    linarith

end Eigenpair

/-! ### 3. Periodic Weak and Strong Minimum Principles -/

section MaximumPrinciples

private lemma deriv_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x₀) :
    deriv (deriv f) x₀ ≤ 0 := by
  have hf1 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hf2 : DifferentiableAt ℝ (deriv f) x₀ :=
    ((contDiff_succ_iff_deriv.mp
      (by exact_mod_cast hf : ContDiff ℝ ((1 : ℕ) + 1) f)).2.2).differentiable one_ne_zero x₀
  have hd0 : deriv f x₀ = 0 := hmax.deriv_eq_zero
  by_contra! hpos
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (deriv f (x₀ + t) - deriv f x₀) :=
    hf2.hasDerivAt.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos)
  obtain ⟨δ₁, hδ₁, hslope⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev1)
  obtain ⟨δ₂, hδ₂, hloc⟩ := Metric.eventually_nhds_iff.mp hmax
  let r : ℝ := min δ₁ δ₂ / 2
  have hr_pos : 0 < r := by positivity
  have hr₂ : r < δ₂ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right δ₁ δ₂)
  have hfx : f (x₀ + r) ≤ f x₀ := hloc (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]; exact hr₂)
  obtain ⟨c, ⟨hc1, hc2⟩, hcmvt⟩ := exists_deriv_eq_slope f (by linarith : x₀ < x₀ + r)
    hf1.continuous.continuousOn hf1.differentiableOn
  have hdc_nonpos : deriv f c ≤ 0 := by
    rw [hcmvt, add_sub_cancel_left]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfx) hr_pos.le
  let t : ℝ := c - x₀
  have ht_pos : 0 < t := sub_pos.mpr hc1
  have ht_lt : dist t 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (sub_lt_iff_lt_add'.mpr hc2).trans_le (by
      have hr₁ : r ≤ δ₁ / 2 := div_le_div_of_nonneg_right (min_le_left δ₁ δ₂) zero_le_two
      linarith)
  have hgt := hslope ht_lt ht_pos
  rw [add_sub_cancel x₀ c, hd0, sub_zero, smul_eq_mul] at hgt
  linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht_pos.le) hdc_nonpos]

private lemma deriv_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiff ℝ 2 f) (hmin : IsLocalMin f x₀) :
    0 ≤ deriv (deriv f) x₀ := by
  have h := deriv_deriv_nonpos_of_isLocalMax hf.neg hmin.neg
  have hd : deriv (fun x ↦ -f x) = fun x ↦ -deriv f x := funext fun _ ↦ deriv.neg
  have hdd : deriv (fun x ↦ -deriv f x) x₀ = -deriv (deriv f) x₀ := deriv.neg
  rw [hd, hdd] at h
  linarith

private lemma isLocalMin_of_periodic_isMinOn {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu_per : Function.Periodic u T) {x₀ : ℝ} (hx₀ : IsMinOn u (Icc 0 T) x₀) :
    IsMinOn u univ x₀ := by
  intro y _
  let k : ℤ := ⌊y / T⌋
  let z : ℝ := y - (k : ℝ) * T
  have hz_mem : z ∈ Icc 0 T := by
    have h1 : (k : ℝ) ≤ y / T := Int.floor_le (y / T)
    have h2 : y / T < (k : ℝ) + 1 := Int.lt_floor_add_one (y / T)
    constructor
    · linarith [(le_div_iff₀ hT).mp h1]
    · linarith [(div_lt_iff₀ hT).mp h2]
  have hy_eq : u y = u z := by
    have hs := hu_per.int_mul k z
    rwa [show z + (k : ℝ) * T = y by ring] at hs
  change u x₀ ≤ u y
  rw [hy_eq]
  exact hx₀ hz_mem

private lemma exists_globalMin_of_periodic {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_per : Function.Periodic u T) :
    ∃ x₀ : ℝ, ∀ y : ℝ, u x₀ ≤ u y := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hu_cont.continuousOn
  exact ⟨x₀, fun y ↦ isLocalMin_of_periodic_isMinOn hT hu_per hx₀ (mem_univ y)⟩

private lemma exists_globalMax_of_periodic {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_per : Function.Periodic u T) :
    ∃ x₀ : ℝ, ∀ y : ℝ, u y ≤ u x₀ := by
  have hu_neg_per : Function.Periodic (-u) T := fun x ↦ by simp [hu_per x]
  obtain ⟨x₀, hx₀⟩ := exists_globalMin_of_periodic hT hu_cont.neg hu_neg_per
  exact ⟨x₀, fun y ↦ by have := hx₀ y; simp only [Pi.neg_apply] at this; linarith⟩

/-- **Periodic weak minimum principle**: if `u ∈ C²(ℝ)` is `T`-periodic (`T > 0`), `a > 0`, `c < 0`,
and `L_{a,b,c} u ≤ 0` everywhere, then `u ≥ 0` everywhere. -/
theorem nonneg_of_periodicEllipticOp_le_zero {T : ℝ} (hT : 0 < T) {a b c u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hu_per : Function.Periodic u T)
    (ha : ∀ x, 0 < a x) (hc : ∀ x, c x < 0)
    (hLu : ∀ x, periodicEllipticOp a b c u x ≤ 0) (x : ℝ) : 0 ≤ u x := by
  obtain ⟨x₀, hx₀⟩ := exists_globalMin_of_periodic hT hu.continuous hu_per
  have hmin : IsLocalMin u x₀ := Filter.Eventually.of_forall hx₀
  have hd0 : deriv u x₀ = 0 := hmin.deriv_eq_zero
  have hdd : 0 ≤ deriv (deriv u) x₀ := deriv_deriv_nonneg_of_isLocalMin hu hmin
  have hle : c x₀ * u x₀ ≤ 0 := by
    have h1 := hLu x₀
    rw [periodicEllipticOp_apply, hd0, mul_zero, add_zero] at h1
    nlinarith [mul_nonneg (ha x₀).le hdd]
  have hx₀_nonneg : 0 ≤ u x₀ := by
    by_contra! hneg
    have hpos : 0 < c x₀ * u x₀ := mul_pos_of_neg_of_neg (hc x₀) hneg
    linarith
  exact hx₀_nonneg.trans (hx₀ x)

/-- **Periodic uniqueness for `c < 0`**: if `u ∈ C²(ℝ)` is `T`-periodic (`T > 0`), `a > 0`, `c < 0`,
and `L_{a,b,c} u = 0` everywhere, then `u = 0`. -/
theorem eq_zero_of_periodicEllipticOp_eq_zero {T : ℝ} (hT : 0 < T) {a b c u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hu_per : Function.Periodic u T)
    (ha : ∀ x, 0 < a x) (hc : ∀ x, c x < 0)
    (hLu : ∀ x, periodicEllipticOp a b c u x = 0) : u = 0 := by
  ext x
  have h1 := nonneg_of_periodicEllipticOp_le_zero hT hu hu_per ha hc (fun y ↦ (hLu y).le) x
  have hu_neg_cd : ContDiff ℝ 2 (-u) := hu.neg
  have hu_neg_per : Function.Periodic (-u) T := fun y ↦ by simp [hu_per y]
  have h2 := nonneg_of_periodicEllipticOp_le_zero hT hu_neg_cd hu_neg_per ha hc
    (fun y ↦ by rw [periodicEllipticOp_neg, hLu y, neg_zero]) x
  simp only [Pi.neg_apply] at h2
  change u x = 0
  linarith

/-- **One-dimensional Hopf strong minimum principle on periodic functions**: if `a, b, c` are
continuous (`a > 0`, `c < 0`), `u ∈ C²(ℝ)` is `T`-periodic (`T > 0`) with `L_{a,b,c} u ≤ 0`, and
`0 < u x₀` at some point `x₀`, then `0 < u x` everywhere. -/
theorem strict_pos_of_periodicEllipticOp_le_zero {T : ℝ} (hT : 0 < T) {a b c u : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (hu : ContDiff ℝ 2 u) (hu_per : Function.Periodic u T)
    (ha : ∀ x, 0 < a x) (hc : ∀ x, c x < 0)
    (hLu : ∀ x, periodicEllipticOp a b c u x ≤ 0)
    (hpos_ex : ∃ x₀, 0 < u x₀) (x : ℝ) : 0 < u x := by
  have hunn : ∀ y, 0 ≤ u y := fun y ↦ nonneg_of_periodicEllipticOp_le_zero hT hu hu_per ha hc hLu y
  rcases lt_or_eq_of_le (hunn x) with hlt | hzero
  · exact hlt
  · exfalso
    obtain ⟨x₀, hx₀⟩ := hpos_ex
    let n : ℤ := ⌊(x - x₀) / T⌋ + 1
    let x₀' : ℝ := x₀ + (n : ℝ) * T
    have hx_lt : x < x₀' := by
      have hfl : (x - x₀) / T < (n : ℝ) := by exact_mod_cast Int.lt_floor_add_one ((x - x₀) / T)
      linarith [(div_lt_iff₀ hT).mp hfl]
    have hx₀'_pos : 0 < u x₀' := by
      have hp := hu_per.int_mul n x₀
      change 0 < u (x₀ + (n : ℝ) * T)
      rw [hp]
      exact hx₀
    have hcomp : IsCompact (Icc x x₀') := isCompact_Icc
    have hne : (Icc x x₀').Nonempty := nonempty_Icc.mpr hx_lt.le
    obtain ⟨xa, hxa, ha_min⟩ := hcomp.exists_isMinOn hne ha_cont.continuousOn
    obtain ⟨xb, hxb, hb_max⟩ := hcomp.exists_isMaxOn hne hb_cont.continuousOn.abs
    obtain ⟨xc, hxc, hc_max⟩ := hcomp.exists_isMaxOn hne hc_cont.continuousOn.abs
    let a₀ : ℝ := a xa
    have ha₀ : 0 < a₀ := ha xa
    let Mb : ℝ := |b xb|
    let Mc : ℝ := |c xc|
    obtain ⟨γ, hγ_pos, hγ_quad⟩ : ∃ γ : ℝ, 0 < γ ∧ 0 < a₀ * γ ^ 2 - Mb * γ - Mc := by
      let γ : ℝ := (Mb + Mc + 1) / a₀ + 1
      have hγp : 0 < γ := by positivity
      have hMb : 0 ≤ Mb := abs_nonneg _
      have hMc : 0 ≤ Mc := abs_nonneg _
      have haγ : Mb + Mc + 1 ≤ a₀ * γ := by
        have h1 : (Mb + Mc + 1) / a₀ ≤ γ := le_add_of_nonneg_right zero_le_one
        exact ((div_le_iff₀ ha₀).mp h1).trans_eq (mul_comm γ a₀)
      have hγ1 : 1 ≤ γ := le_add_of_nonneg_left (by positivity)
      refine ⟨γ, hγp, ?_⟩
      nlinarith
    let B : ℝ → ℝ := fun y ↦ Real.exp (γ * (y - x)) - 1
    have hB_cd : ContDiff ℝ 2 B :=
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).exp).sub contDiff_const
    have hB_x : B x = 0 := by simp [B]
    have hB_x₀' : 0 < B x₀' := by
      simp only [B, sub_pos, Real.one_lt_exp_iff]
      exact mul_pos hγ_pos (sub_pos.mpr hx_lt)
    have hLB_pos : ∀ y ∈ Icc x x₀', 0 < periodicEllipticOp a b c B y := fun y hy ↦ by
      have hd1 : deriv B = fun z ↦ γ * Real.exp (γ * (z - x)) := funext fun z ↦ by
        have hs : HasDerivAt B (γ * Real.exp (γ * (z - x))) z := by
          refine ((((hasDerivAt_id z).sub_const x).const_mul γ).exp.sub_const (1 : ℝ)).congr_deriv
            ?_
          simp only [id_eq, mul_one]
          rw [show γ * (z - x) = -(γ * x) + γ * z by ring]
          ring
        exact hs.deriv
      have hd2 : deriv (deriv B) y = γ ^ 2 * Real.exp (γ * (y - x)) := by
        rw [hd1]
        have hs : HasDerivAt (fun z ↦ γ * Real.exp (γ * (z - x)))
            (γ ^ 2 * Real.exp (γ * (y - x))) y := by
          refine (((((hasDerivAt_id y).sub_const x).const_mul γ).exp).const_mul γ).congr_deriv ?_
          simp only [id_eq, mul_one]
          rw [show γ * (y - x) = -(γ * x) + γ * y by ring]
          ring
        exact hs.deriv
      rw [periodicEllipticOp_apply, hd2, hd1]
      have hexp_ge : 1 ≤ Real.exp (γ * (y - x)) :=
        Real.one_le_exp (mul_nonneg hγ_pos.le (sub_nonneg.mpr hy.1))
      have hay : a₀ ≤ a y := ha_min hy
      have hby : |b y| ≤ Mb := hb_max hy
      have hcy : |c y| ≤ Mc := hc_max hy
      have h1 : a₀ * γ ^ 2 - Mb * γ - Mc ≤ a y * γ ^ 2 + b y * γ + c y := by
        have hb_le := neg_abs_le (b y)
        have hc_le := neg_abs_le (c y)
        nlinarith [sq_nonneg γ]
      have hquad_y : 0 < a y * γ ^ 2 + b y * γ + c y := hγ_quad.trans_le h1
      have hcy_neg : 0 < -c y := neg_pos.mpr (hc y)
      calc a y * (γ ^ 2 * Real.exp (γ * (y - x))) + b y * (γ * Real.exp (γ * (y - x))) +
            c y * (Real.exp (γ * (y - x)) - 1)
          = (a y * γ ^ 2 + b y * γ + c y) * Real.exp (γ * (y - x)) + (-c y) := by ring
        _ > 0 := by nlinarith
    let δ : ℝ := u x₀' / (2 * B x₀')
    have hδ_pos : 0 < δ := div_pos hx₀'_pos (mul_pos zero_lt_two hB_x₀')
    let w : ℝ → ℝ := fun y ↦ u y - δ * B y
    have hw_cont : Continuous w := hu.continuous.sub (continuous_const.mul hB_cd.continuous)
    obtain ⟨ym, hym, hym_min⟩ := hcomp.exists_isMinOn hne hw_cont.continuousOn
    have hw_x : w x = 0 := by simp [w, ← hzero, hB_x]
    have hw_x₀' : 0 < w x₀' := by
      have heq : δ * B x₀' = u x₀' / 2 := by
        dsimp only [δ]
        field_simp [hB_x₀'.ne']
      dsimp only [w]
      linarith
    have hw_nonneg : ∀ y ∈ Icc x x₀', 0 ≤ w y := fun y hy ↦ by
      have hym_le : w ym ≤ w y := hym_min hy
      suffices h0 : 0 ≤ w ym from h0.trans hym_le
      by_contra! hym_neg
      have hym_ne_x : ym ≠ x := fun heq ↦ by rw [heq, hw_x] at hym_neg; exact lt_irrefl 0 hym_neg
      have hym_ne_x₀' : ym ≠ x₀' := fun heq ↦ by rw [heq] at hym_neg; linarith
      have hym_oo : ym ∈ Ioo x x₀' :=
        ⟨lt_of_le_of_ne hym.1 hym_ne_x.symm, lt_of_le_of_ne hym.2 hym_ne_x₀'⟩
      have hw_loc : IsLocalMin w ym := by
        refine Filter.eventually_of_mem (Icc_mem_nhds hym_oo.1 hym_oo.2) fun z hz ↦ hym_min hz
      have hw_cd : ContDiff ℝ 2 w := hu.sub (contDiff_const.mul hB_cd)
      have hdw : deriv w ym = 0 := hw_loc.deriv_eq_zero
      have hddw : 0 ≤ deriv (deriv w) ym := deriv_deriv_nonneg_of_isLocalMin hw_cd hw_loc
      have hLw_pos : 0 < periodicEllipticOp a b c w ym := by
        rw [periodicEllipticOp_apply, hdw, mul_zero, add_zero]
        have hcy : 0 < c ym * w ym := mul_pos_of_neg_of_neg (hc ym) hym_neg
        nlinarith [mul_nonneg (ha ym).le hddw]
      have hLw_neg : periodicEllipticOp a b c w ym < 0 := by
        have hsub : w = u - fun z ↦ δ * B z := rfl
        rw [hsub, periodicEllipticOp_sub a b c hu.contDiffAt (contDiff_const.mul hB_cd).contDiffAt,
          periodicEllipticOp_const_mul]
        nlinarith [hLu ym, hLB_pos ym hym]
      exact lt_irrefl 0 (hLw_pos.trans hLw_neg)
    have hderiv_u_x : deriv u x = 0 := by
      have hloc_x : IsLocalMin u x := Filter.Eventually.of_forall fun y ↦ by
        rw [← hzero]; exact hunn y
      exact hloc_x.deriv_eq_zero
    have hu_lower : ∀ y ∈ Ioo x x₀', δ * B y ≤ u y := fun y hy ↦ by
      have h1 := hw_nonneg y (Ioo_subset_Icc_self hy)
      dsimp only [w] at h1
      linarith
    have hslope_bound : ∀ y ∈ Ioo x x₀',
        δ * (B y / (y - x)) ≤ (u y - u x) / (y - x) := fun y hy ↦ by
      have hpos_yx : 0 < y - x := sub_pos.mpr hy.1
      rw [← hzero, sub_zero]
      calc δ * (B y / (y - x)) = (δ * B y) / (y - x) := (mul_div_assoc _ _ _).symm
        _ ≤ u y / (y - x) := div_le_div_of_nonneg_right (hu_lower y hy) hpos_yx.le
    have hu_deriv : HasDerivAt u (deriv u x) x := (hu.differentiable two_ne_zero x).hasDerivAt
    have hB_deriv : HasDerivAt B γ x := by
      convert (((hasDerivAt_id x).sub_const x).const_mul γ).exp.sub_const (1 : ℝ) using 1
      · rfl
      · simp
    have hB_slope : Tendsto (fun y ↦ δ * (B y / (y - x))) (𝓝[>] x) (𝓝 (δ * γ)) := by
      have hb' : Tendsto (fun y ↦ (B y - B x) / (y - x)) (𝓝[>] x) (𝓝 γ) := by
        have := hasDerivAt_iff_tendsto_slope.mp hB_deriv
        refine (this.mono_left (nhdsWithin_mono x (s := Ioi x) fun _ hy ↦ hy.ne')).congr
          fun y ↦ ?_
        simp [slope_def_field]
      simpa only [hB_x, sub_zero] using tendsto_const_nhds.mul hb'
    have hu_slope : Tendsto (fun y ↦ (u y - u x) / (y - x)) (𝓝[>] x) (𝓝 (deriv u x)) := by
      have := hasDerivAt_iff_tendsto_slope.mp hu_deriv
      refine (this.mono_left (nhdsWithin_mono x (s := Ioi x) fun _ hy ↦ hy.ne')).congr
        fun y ↦ ?_
      simp [slope_def_field]
    have hmem_oo : Ioo x x₀' ∈ 𝓝[>] x := Ioo_mem_nhdsGT hx_lt
    have hle_lim : δ * γ ≤ deriv u x :=
      le_of_tendsto_of_tendsto hB_slope hu_slope (Filter.eventually_of_mem hmem_oo hslope_bound)
    rw [hderiv_u_x] at hle_lim
    linarith [mul_pos hδ_pos hγ_pos]

end MaximumPrinciples

/-! ### 4. Sub/Supersolution Bounds, Uniqueness, Symmetry, and `C^{2,α}` Bootstrap -/

section UniquenessAndRegularity

private lemma quotient_deriv_eq {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (hψ_pos : ∀ x, 0 < ψ x) (x : ℝ) :
    let w : ℝ → ℝ := fun y ↦ φ y / ψ y
    deriv φ x = deriv w x * ψ x + w x * deriv ψ x ∧
    deriv (deriv φ) x = deriv (deriv w) x * ψ x + 2 * deriv w x * deriv ψ x +
      w x * deriv (deriv ψ) x := by
  intro w
  have hw_cd : ContDiff ℝ 2 w := hφ.div hψ fun y ↦ (hψ_pos y).ne'
  have hw1 : Differentiable ℝ w := hw_cd.differentiable two_ne_zero
  have hw2 : Differentiable ℝ (deriv w) :=
    ((contDiff_succ_iff_deriv.mp
      (by exact_mod_cast hw_cd : ContDiff ℝ ((1 : ℕ) + 1) w)).2.2).differentiable one_ne_zero
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable two_ne_zero
  have hψ2 : Differentiable ℝ (deriv ψ) :=
    ((contDiff_succ_iff_deriv.mp
      (by exact_mod_cast hψ : ContDiff ℝ ((1 : ℕ) + 1) ψ)).2.2).differentiable one_ne_zero
  have hprod_eq : φ = fun y ↦ w y * ψ y := funext fun y ↦ (div_mul_cancel₀ _ (hψ_pos y).ne').symm
  have hd1 : ∀ y, deriv φ y = deriv w y * ψ y + w y * deriv ψ y := fun y ↦ by
    rw [hprod_eq, deriv_fun_mul (hw1 y) (hψ1 y)]
  refine ⟨hd1 x, ?_⟩
  rw [show deriv φ = fun y ↦ deriv w y * ψ y + w y * deriv ψ y from funext hd1]
  have hA := (hw2 x).hasDerivAt.mul (hψ1 x).hasDerivAt
  have hB := (hw1 x).hasDerivAt.mul (hψ2 x).hasDerivAt
  have hAB : HasDerivAt (fun y ↦ deriv w y * ψ y + w y * deriv ψ y)
      ((deriv (deriv w) x * ψ x + deriv w x * deriv ψ x) +
        (deriv w x * deriv ψ x + w x * deriv (deriv ψ) x)) x :=
    (hA.add hB)
  rw [hAB.deriv]
  ring

/-- **Subsolution eigenvalue upper bound**: if `(k, φ)` is a `T`-periodic principal eigenpair of
`L_{a,b,c}` (`a > 0`) and `ψ ∈ C²(ℝ)` is `T`-periodic, strictly positive, and satisfies
`L_{a,b,c} ψ ≤ μ ψ`, then `k ≤ μ`. -/
theorem le_of_subsol_periodicElliptic {T : ℝ} {a b c : ℝ → ℝ} {k μ : ℝ} {φ ψ : ℝ → ℝ}
    (ha : ∀ x, 0 < a x) (hφ : IsPeriodicEllipticEigenpair T a b c k φ)
    (hψ_cd : ContDiff ℝ 2 ψ) (hψ_per : Function.Periodic ψ T) (hψ_pos : ∀ x, 0 < ψ x)
    (hsub : ∀ x, periodicEllipticOp a b c ψ x ≤ μ * ψ x) : k ≤ μ := by
  let w : ℝ → ℝ := fun y ↦ φ y / ψ y
  have hw_cd : ContDiff ℝ 2 w := hφ.contDiff.div hψ_cd fun y ↦ (hψ_pos y).ne'
  have hw_per : Function.Periodic w T := fun y ↦ by simp [w, hφ.periodic y, hψ_per y]
  obtain ⟨x₀, hx₀⟩ := exists_globalMax_of_periodic hφ.period_pos hw_cd.continuous hw_per
  have hmax : IsLocalMax w x₀ := Filter.Eventually.of_forall hx₀
  have hdw : deriv w x₀ = 0 := hmax.deriv_eq_zero
  have hddw : deriv (deriv w) x₀ ≤ 0 := deriv_deriv_nonpos_of_isLocalMax hw_cd hmax
  obtain ⟨hd1, hd2⟩ := quotient_deriv_eq hφ.contDiff hψ_cd hψ_pos x₀
  have hφ_eq := hφ.eigen_eq x₀
  have hψ_le := hsub x₀
  rw [periodicEllipticOp_apply] at hφ_eq hψ_le
  rw [hd1, hd2, hdw] at hφ_eq
  have hmul : φ x₀ = w x₀ * ψ x₀ := (div_mul_cancel₀ _ (hψ_pos x₀).ne').symm
  have hφ_eq' : k * (w x₀ * ψ x₀) =
      w x₀ * (a x₀ * deriv (deriv ψ) x₀ + b x₀ * deriv ψ x₀ + c x₀ * ψ x₀) +
        a x₀ * ψ x₀ * deriv (deriv w) x₀ := by
    calc k * (w x₀ * ψ x₀) = k * φ x₀ := by rw [← hmul]
      _ = a x₀ * (deriv (deriv w) x₀ * ψ x₀ + 2 * 0 * deriv ψ x₀ + w x₀ * deriv (deriv ψ) x₀) +
            b x₀ * (0 * ψ x₀ + w x₀ * deriv ψ x₀) + c x₀ * φ x₀ := hφ_eq.symm
      _ = w x₀ * (a x₀ * deriv (deriv ψ) x₀ + b x₀ * deriv ψ x₀ + c x₀ * ψ x₀) +
            a x₀ * ψ x₀ * deriv (deriv w) x₀ := by rw [hmul]; ring
  have hw_pos : 0 < w x₀ := div_pos (hφ.pos x₀) (hψ_pos x₀)
  have hnonpos : a x₀ * ψ x₀ * deriv (deriv w) x₀ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos (ha x₀) (hψ_pos x₀)).le hddw
  have hbound : k * (w x₀ * ψ x₀) ≤ μ * (w x₀ * ψ x₀) := by nlinarith
  exact le_of_mul_le_mul_right hbound (mul_pos hw_pos (hψ_pos x₀))

/-- **Supersolution eigenvalue lower bound**: if `(k, φ)` is a `T`-periodic principal eigenpair of
`L_{a,b,c}` (`a > 0`) and `ψ ∈ C²(ℝ)` is `T`-periodic, strictly positive, and satisfies
`μ ψ ≤ L_{a,b,c} ψ`, then `μ ≤ k`. -/
theorem ge_of_supersol_periodicElliptic {T : ℝ} {a b c : ℝ → ℝ} {k μ : ℝ} {φ ψ : ℝ → ℝ}
    (ha : ∀ x, 0 < a x) (hφ : IsPeriodicEllipticEigenpair T a b c k φ)
    (hψ_cd : ContDiff ℝ 2 ψ) (hψ_per : Function.Periodic ψ T) (hψ_pos : ∀ x, 0 < ψ x)
    (hsup : ∀ x, μ * ψ x ≤ periodicEllipticOp a b c ψ x) : μ ≤ k := by
  let w : ℝ → ℝ := fun y ↦ φ y / ψ y
  have hw_cd : ContDiff ℝ 2 w := hφ.contDiff.div hψ_cd fun y ↦ (hψ_pos y).ne'
  have hw_per : Function.Periodic w T := fun y ↦ by simp [w, hφ.periodic y, hψ_per y]
  obtain ⟨x₀, hx₀⟩ := exists_globalMin_of_periodic hφ.period_pos hw_cd.continuous hw_per
  have hmin : IsLocalMin w x₀ := Filter.Eventually.of_forall hx₀
  have hdw : deriv w x₀ = 0 := hmin.deriv_eq_zero
  have hddw : 0 ≤ deriv (deriv w) x₀ := deriv_deriv_nonneg_of_isLocalMin hw_cd hmin
  obtain ⟨hd1, hd2⟩ := quotient_deriv_eq hφ.contDiff hψ_cd hψ_pos x₀
  have hφ_eq := hφ.eigen_eq x₀
  have hψ_ge := hsup x₀
  rw [periodicEllipticOp_apply] at hφ_eq hψ_ge
  rw [hd1, hd2, hdw] at hφ_eq
  have hmul : φ x₀ = w x₀ * ψ x₀ := (div_mul_cancel₀ _ (hψ_pos x₀).ne').symm
  have hφ_eq' : k * (w x₀ * ψ x₀) =
      w x₀ * (a x₀ * deriv (deriv ψ) x₀ + b x₀ * deriv ψ x₀ + c x₀ * ψ x₀) +
        a x₀ * ψ x₀ * deriv (deriv w) x₀ := by
    calc k * (w x₀ * ψ x₀) = k * φ x₀ := by rw [← hmul]
      _ = a x₀ * (deriv (deriv w) x₀ * ψ x₀ + 2 * 0 * deriv ψ x₀ + w x₀ * deriv (deriv ψ) x₀) +
            b x₀ * (0 * ψ x₀ + w x₀ * deriv ψ x₀) + c x₀ * φ x₀ := hφ_eq.symm
      _ = w x₀ * (a x₀ * deriv (deriv ψ) x₀ + b x₀ * deriv ψ x₀ + c x₀ * ψ x₀) +
            a x₀ * ψ x₀ * deriv (deriv w) x₀ := by rw [hmul]; ring
  have hw_pos : 0 < w x₀ := div_pos (hφ.pos x₀) (hψ_pos x₀)
  have hnonneg : 0 ≤ a x₀ * ψ x₀ * deriv (deriv w) x₀ :=
    mul_nonneg (mul_pos (ha x₀) (hψ_pos x₀)).le hddw
  have hbound : μ * (w x₀ * ψ x₀) ≤ k * (w x₀ * ψ x₀) := by nlinarith
  exact le_of_mul_le_mul_right hbound (mul_pos hw_pos (hψ_pos x₀))

/-- **Uniqueness of the periodic principal eigenvalue**: any two `T`-periodic positive eigenpairs
of `L_{a,b,c}` (`a > 0`) share the same eigenvalue. -/
theorem eq_of_isPeriodicEllipticEigenpair {T : ℝ} {a b c : ℝ → ℝ} {k₁ k₂ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (ha : ∀ x, 0 < a x) (h₁ : IsPeriodicEllipticEigenpair T a b c k₁ φ₁)
    (h₂ : IsPeriodicEllipticEigenpair T a b c k₂ φ₂) : k₁ = k₂ :=
  le_antisymm
    (le_of_subsol_periodicElliptic ha h₁ h₂.contDiff h₂.periodic h₂.pos fun x ↦ (h₂.eigen_eq x).le)
    (le_of_subsol_periodicElliptic ha h₂ h₁.contDiff h₁.periodic h₁.pos fun x ↦ (h₁.eigen_eq x).le)

/-- **Simplicity / uniqueness of the positive eigenfunction up to scaling**: if `a, b, c` are
continuous and `T`-periodic (`a > 0`), any two `T`-periodic principal eigenpairs `(k₁, φ₁)` and
`(k₂, φ₂)` satisfy `k₁ = k₂` and `∃ C > 0, ∀ x, φ₂ x = C * φ₁ x`. -/
theorem exists_pos_smul_eq_of_isPeriodicEllipticEigenpair {T : ℝ} {a b c : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha : ∀ x, 0 < a x) (hc_per : Function.Periodic c T)
    {k₁ k₂ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IsPeriodicEllipticEigenpair T a b c k₁ φ₁)
    (h₂ : IsPeriodicEllipticEigenpair T a b c k₂ φ₂) :
    k₁ = k₂ ∧ ∃ C : ℝ, 0 < C ∧ ∀ x, φ₂ x = C * φ₁ x := by
  have hk : k₁ = k₂ := eq_of_isPeriodicEllipticEigenpair ha h₁ h₂
  subst hk
  let w : ℝ → ℝ := fun y ↦ φ₂ y / φ₁ y
  have hw_cont : Continuous w := h₂.continuous.div h₁.continuous fun y ↦ (h₁.pos y).ne'
  have hw_per : Function.Periodic w T := fun y ↦ by simp [w, h₂.periodic y, h₁.periodic y]
  obtain ⟨x₁, hx₁⟩ := exists_globalMin_of_periodic h₁.period_pos hw_cont hw_per
  let m : ℝ := w x₁
  have hm_pos : 0 < m := div_pos (h₂.pos x₁) (h₁.pos x₁)
  let u : ℝ → ℝ := fun y ↦ φ₂ y - m * φ₁ y
  have hu_cd : ContDiff ℝ 2 u := h₂.contDiff.sub (contDiff_const.mul h₁.contDiff)
  have hu_per : Function.Periodic u T := fun y ↦ by simp [u, h₂.periodic y, h₁.periodic y]
  have hu_nonneg : ∀ y, 0 ≤ u y := fun y ↦ by
    have hle : m * φ₁ y ≤ φ₂ y := (le_div_iff₀ (h₁.pos y)).mp (hx₁ y)
    dsimp only [u]; linarith
  have hu_x₁ : u x₁ = 0 := by
    dsimp only [u, m, w]
    rw [div_mul_cancel₀ _ (h₁.pos x₁).ne', sub_self]
  obtain ⟨xc, _, hc_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h₁.period_pos.le)
    hc_cont.continuousOn
  have hc_bdd : ∀ y, c y ≤ c xc := fun y ↦ by
    let k : ℤ := ⌊y / T⌋
    let z : ℝ := y - (k : ℝ) * T
    have hz_mem : z ∈ Icc 0 T := by
      have h1 : (k : ℝ) ≤ y / T := Int.floor_le (y / T)
      have h2 : y / T < (k : ℝ) + 1 := Int.lt_floor_add_one (y / T)
      exact ⟨by linarith [(le_div_iff₀ h₁.period_pos).mp h1],
        by linarith [(div_lt_iff₀ h₁.period_pos).mp h2]⟩
    have hy_eq : c y = c z := by
      have hs := hc_per.int_mul k z
      rwa [show z + (k : ℝ) * T = y by ring] at hs
    rw [hy_eq]; exact hc_max hz_mem
  let M : ℝ := max (c xc) k₁ + 1
  have hcM : ∀ y, c y - M < 0 := fun y ↦ by
    have h1 := hc_bdd y
    have h2 : c xc ≤ max (c xc) k₁ := le_max_left _ _
    dsimp only [M]; linarith
  have hLu_eq : ∀ y, periodicEllipticOp a b (fun z ↦ c z - M) u y = (k₁ - M) * u y := fun y ↦ by
    have hsub : u = φ₂ - fun z ↦ m * φ₁ z := rfl
    have hL₀ : periodicEllipticOp a b c u y = k₁ * u y := by
      rw [hsub, periodicEllipticOp_sub a b c h₂.contDiff.contDiffAt
        (contDiff_const.mul h₁.contDiff).contDiffAt, periodicEllipticOp_const_mul,
        h₂.eigen_eq y, h₁.eigen_eq y]
      simp only [Pi.sub_apply]; ring
    simp only [periodicEllipticOp_apply] at hL₀ ⊢
    linarith
  have hLu_le : ∀ y, periodicEllipticOp a b (fun z ↦ c z - M) u y ≤ 0 := fun y ↦ by
    rw [hLu_eq y]
    have hkM : k₁ - M ≤ 0 := by
      have h2 : k₁ ≤ max (c xc) k₁ := le_max_right _ _
      dsimp only [M]; linarith
    exact mul_nonpos_of_nonpos_of_nonneg hkM (hu_nonneg y)
  have hu_zero : ∀ y, u y = 0 := fun y ↦ by
    by_contra hne
    have hy_pos : 0 < u y := lt_of_le_of_ne (hu_nonneg y) (Ne.symm hne)
    have hstrict := strict_pos_of_periodicEllipticOp_le_zero h₁.period_pos ha_cont hb_cont
      (hc_cont.sub continuous_const) hu_cd hu_per ha hcM hLu_le ⟨y, hy_pos⟩ x₁
    linarith [hu_x₁]
  exact ⟨rfl, m, hm_pos, fun y ↦ sub_eq_zero.mp (hu_zero y)⟩

/-- **Even reflection symmetry of the principal eigenfunction**: if `a, b, c` are continuous and
`T`-periodic (`a > 0`), `a` and `c` are even, and `b` is odd (`b (-x) = -b x`), then any
`T`-periodic principal eigenfunction `φ` is even and satisfies `φ' 0 = 0` and `φ' (T / 2) = 0`. -/
theorem even_of_isPeriodicEllipticEigenpair {T : ℝ} {a b c : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha : ∀ x, 0 < a x) (hc_per : Function.Periodic c T)
    (ha_even : ∀ x, a (-x) = a x) (hb_odd : ∀ x, b (-x) = -b x) (hc_even : ∀ x, c (-x) = c x)
    {k : ℝ} {φ : ℝ → ℝ} (hφ : IsPeriodicEllipticEigenpair T a b c k φ) :
    (∀ x, φ (-x) = φ x) ∧ deriv φ 0 = 0 ∧ deriv φ (T / 2) = 0 := by
  have href : IsPeriodicEllipticEigenpair T a b c k (fun x ↦ φ (-x)) := by
    have h0 := hφ.reflect
    have ha' : (fun x ↦ a (-x)) = a := funext ha_even
    have hb' : (fun x ↦ -b (-x)) = b := funext fun x ↦ by rw [hb_odd x, neg_neg]
    have hc' : (fun x ↦ c (-x)) = c := funext hc_even
    rwa [ha', hb', hc'] at h0
  obtain ⟨_, C, _, hC⟩ :=
    exists_pos_smul_eq_of_isPeriodicEllipticEigenpair ha_cont hb_cont hc_cont ha hc_per hφ href
  have hC1 : C = 1 := by
    have h0 := hC 0
    simp only [neg_zero] at h0
    exact mul_left_cancel₀ (hφ.pos 0).ne' (by linarith)
  have heven : ∀ x, φ (-x) = φ x := fun x ↦ by simpa [hC1] using hC x
  have hφ1 : Differentiable ℝ φ := hφ.contDiff.differentiable two_ne_zero
  have hd_neg : ∀ x, deriv φ (-x) = -deriv φ x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ φ (-y)) (-deriv φ (-x)) x := by
      convert (hφ1 (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg using 1
      · rfl
      · ring
    have h2 : (fun y ↦ φ (-y)) = φ := funext heven
    rw [h2] at h1
    linarith [h1.unique (hφ1 x).hasDerivAt]
  have hd0 : deriv φ 0 = 0 := by
    have h0 := hd_neg 0
    rw [neg_zero] at h0
    linarith
  have hdHalf : deriv φ (T / 2) = 0 := by
    have hper_d := hφ.periodic.deriv
    have h1 := hd_neg (T / 2)
    have h2 := hper_d (-T / 2)
    rw [show -T / 2 + T = T / 2 by ring] at h2
    rw [show -(T / 2) = -T / 2 by ring] at h1
    linarith
  exact ⟨heven, hd0, hdHalf⟩

/-- **Periodic `C^{2,α}` Hölder regularity bootstrap**: if `0 < α ≤ 1` (or `α ≤ 1`) and
`a, b, c ∈ PeriodicHolderSpace T α ℝ` with `a > 0` everywhere, then any `T`-periodic `C^2`
principal eigenfunction `φ` of `L_{a,b,c}` upgrades canonically to `PeriodicC2HolderSpace T α ℝ`. -/
theorem periodicC2HolderSpace_of_isPeriodicEllipticEigenpair {T : ℝ} {α : ℝ≥0} (hα : α ≤ 1)
    {a b c : TauCeti.PeriodicHolderSpace T α ℝ} (ha_pos : ∀ x, 0 < a x)
    {k : ℝ} {φ : ℝ → ℝ} (hφ : IsPeriodicEllipticEigenpair T a b c k φ) :
    ∃ Φ : TauCeti.PeriodicC2HolderSpace T α ℝ, (∀ x, Φ x = φ x) := by
  have hper_d := hφ.periodic.deriv
  have hφ1 : Differentiable ℝ φ := hφ.contDiff.differentiable two_ne_zero
  have hφ2 : Differentiable ℝ (deriv φ) :=
    ((contDiff_succ_iff_deriv.mp (by exact_mod_cast hφ.contDiff :
      ContDiff ℝ ((1 : ℕ) + 1) φ)).2.2).differentiable one_ne_zero
  have hC1_diff : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (by exact_mod_cast hφ.contDiff :
      ContDiff ℝ ((1 : ℕ) + 1) φ)).2.2
  have mkHolderOfC1 : ∀ (g : ℝ → ℝ), ContDiff ℝ 1 g → Function.Periodic g T →
      ∃ G : TauCeti.PeriodicHolderSpace T α ℝ, ∀ x, G x = g x := fun g hg hper ↦ by
    obtain ⟨xg, _, hg_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hφ.period_pos.le)
      hg.continuous.abs.continuousOn
    obtain ⟨xdg, _, hdg_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hφ.period_pos.le)
      (contDiff_one_iff_deriv.mp hg).2.abs.continuousOn
    let Mg : ℝ := |g xg|
    let Mdg : ℝ := |deriv g xdg|
    have hbdd : ∀ x, ‖g x‖ ≤ Mg := fun x ↦ by
      let m : ℤ := ⌊x / T⌋
      let z : ℝ := x - (m : ℝ) * T
      have hz_mem : z ∈ Icc 0 T := by
        have h1 : (m : ℝ) ≤ x / T := Int.floor_le (x / T)
        have h2 : x / T < (m : ℝ) + 1 := Int.lt_floor_add_one (x / T)
        exact ⟨by linarith [(le_div_iff₀ hφ.period_pos).mp h1],
          by linarith [(div_lt_iff₀ hφ.period_pos).mp h2]⟩
      have hx_eq : g x = g z := by
        have hs := hper.int_mul m z
        rwa [show z + (m : ℝ) * T = x by ring] at hs
      rw [Real.norm_eq_abs, hx_eq]; exact hg_max hz_mem
    have hdbdd : ∀ x, ‖deriv g x‖ ≤ Mdg := fun x ↦ by
      let m : ℤ := ⌊x / T⌋
      let z : ℝ := x - (m : ℝ) * T
      have hz_mem : z ∈ Icc 0 T := by
        have h1 : (m : ℝ) ≤ x / T := Int.floor_le (x / T)
        have h2 : x / T < (m : ℝ) + 1 := Int.lt_floor_add_one (x / T)
        exact ⟨by linarith [(le_div_iff₀ hφ.period_pos).mp h1],
          by linarith [(div_lt_iff₀ hφ.period_pos).mp h2]⟩
      have hx_eq : deriv g x = deriv g z := by
        have hs := hper.deriv.int_mul m z
        rwa [show z + (m : ℝ) * T = x by ring] at hs
      rw [Real.norm_eq_abs, hx_eq]; exact hdg_max hz_mem
    have hlip : LipschitzWith ⟨Mdg, abs_nonneg _⟩ g :=
      lipschitzWith_of_nnNorm_deriv_le (hg.differentiable one_ne_zero) hdbdd
    have hhold := TauCeti.holderWith_of_lipschitzWith hα (abs_nonneg (g xg)) hbdd hlip
    let bcf : ℝ →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup g hg.continuous Mg hbdd
    have hmem : MemHolder α (bcf : ℝ → ℝ) := by
      have hcoe : (bcf : ℝ → ℝ) = g := rfl
      rw [hcoe]
      exact hhold.memHolder
    have hbcf_per : Function.Periodic (bcf : ℝ → ℝ) T := hper
    exact ⟨TauCeti.PeriodicHolderSpace.ofBoundedContinuousFunction bcf hmem hbcf_per,
      fun x ↦ TauCeti.PeriodicHolderSpace.ofBoundedContinuousFunction_apply bcf hmem hbcf_per x⟩
  obtain ⟨Φ₀, hΦ₀⟩ := mkHolderOfC1 φ (hφ.contDiff.of_le (by norm_num)) hφ.periodic
  obtain ⟨Φ₁, hΦ₁⟩ := mkHolderOfC1 (deriv φ) hC1_diff hper_d
  let ΦC1 : TauCeti.PeriodicC1HolderSpace T α ℝ :=
    ⟨Φ₀, Φ₁, fun t ↦ by
      convert (hφ1 t).hasDerivAt using 1
      · exact funext hΦ₀
      · rw [hΦ₁ t]⟩
  obtain ⟨xa, _, ha_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hφ.period_pos.le)
    a.continuous.continuousOn
  have ha_pos_min : 0 < a xa := ha_pos xa
  have ha_ge : ∀ x, a xa ≤ ‖a x‖ := fun x ↦ by
    let m : ℤ := ⌊x / T⌋
    let z : ℝ := x - (m : ℝ) * T
    have hz_mem : z ∈ Icc 0 T := by
      have h1 : (m : ℝ) ≤ x / T := Int.floor_le (x / T)
      have h2 : x / T < (m : ℝ) + 1 := Int.lt_floor_add_one (x / T)
      exact ⟨by linarith [(le_div_iff₀ hφ.period_pos).mp h1],
        by linarith [(div_lt_iff₀ hφ.period_pos).mp h2]⟩
    have hx_eq : a x = a z := by
      have hs := a.periodic.int_mul m z
      rwa [show z + (m : ℝ) * T = x by ring] at hs
    rw [hx_eq, Real.norm_eq_abs, abs_of_pos (ha_pos z)]
    exact ha_min hz_mem
  have ha_unit_H : IsUnit a.toHolderSpace :=
    (TauCeti.HolderSpace.isUnit_real_iff_exists_pos_le_abs (f := a.toHolderSpace)).mpr
      ⟨a xa, ha_pos_min, fun x ↦ by simpa [Real.norm_eq_abs] using ha_ge x⟩
  let uA : (TauCeti.HolderSpace α ℝ ℝ)ˣ := ha_unit_H.unit
  let aInvH : TauCeti.HolderSpace α ℝ ℝ := (↑uA⁻¹ : TauCeti.HolderSpace α ℝ ℝ)
  have haInv_eq : ∀ x, aInvH x = (a x)⁻¹ := fun x ↦ by
    have hval := TauCeti.HolderSpace.val_inv_real_apply uA x
    have hu : (uA : TauCeti.HolderSpace α ℝ ℝ) x = a x := by simp [uA]
    change (↑uA⁻¹ : TauCeti.HolderSpace α ℝ ℝ) x = (a x)⁻¹
    rw [hval, hu]
  have haInv_per : Function.Periodic aInvH T := fun x ↦ by
    rw [haInv_eq (x + T), haInv_eq x, a.periodic x]
  let aInv : TauCeti.PeriodicHolderSpace T α ℝ :=
    TauCeti.PeriodicHolderSpace.ofHolderSpace aInvH haInv_per
  have haInv_apply : ∀ x, aInv x = (a x)⁻¹ := fun x ↦ by
    rw [TauCeti.PeriodicHolderSpace.ofHolderSpace_apply, haInv_eq x]
  let Φ₂ : TauCeti.PeriodicHolderSpace T α ℝ := aInv * (k • Φ₀ - b * Φ₁ - c * Φ₀)
  have hΦ₂ : ∀ x, Φ₂ x = deriv (deriv φ) x := fun x ↦ by
    have he := hφ.eigen_eq x
    rw [periodicEllipticOp_apply] at he
    have hval : Φ₂ x = aInv x * (k * Φ₀ x - b x * Φ₁ x - c x * Φ₀ x) := by
      simp [Φ₂, smul_eq_mul]
    rw [hval, haInv_apply x, hΦ₀ x, hΦ₁ x]
    have hmul : a x * deriv (deriv φ) x = k * φ x - b x * deriv φ x - c x * φ x := by linarith
    rw [← hmul, inv_mul_cancel_left₀ (ha_pos x).ne']
  let Φ₁C1 : TauCeti.PeriodicC1HolderSpace T α ℝ :=
    ⟨Φ₁, Φ₂, fun t ↦ by
      convert (hφ2 t).hasDerivAt using 1
      · exact funext hΦ₁
      · rw [hΦ₂ t]⟩
  exact ⟨⟨ΦC1, Φ₁C1, rfl⟩, hΦ₀⟩

end UniquenessAndRegularity

/-! ### 5. Positive and Negative Witnesses -/

section Witnesses

/-- Constant-coefficient positive witness: for any `c₀ : ℝ` and `T > 0`, `(c₀, fun _ ↦ 1)` is a
`T`-periodic principal eigenpair of `u ↦ u'' + b(x) u' + c₀ u`. -/
theorem isPeriodicEllipticEigenpair_const {T : ℝ} (hT : 0 < T) (a b : ℝ → ℝ) (c₀ : ℝ) :
    IsPeriodicEllipticEigenpair T a b (fun _ ↦ c₀) c₀ (fun _ ↦ 1) :=
  ⟨hT, contDiff_const, fun _ ↦ rfl, fun _ ↦ zero_lt_one, fun x ↦ by simp⟩

/-- Negative witness: `u x = cos (2 * π * x)` satisfies `u'' + (2π)² u = 0` (`1`-periodic), yet is
not a positive principal eigenpair because `u (1 / 2) = -1 < 0`. -/
theorem not_isPeriodicEllipticEigenpair_cos :
    ¬ IsPeriodicEllipticEigenpair 1 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (-(2 * Real.pi) ^ 2)
      (fun x ↦ Real.cos (2 * Real.pi * x)) := by
  intro h
  have hpos := h.pos (1 / 2)
  have hval : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
  linarith

end Witnesses

end PeriodicElliptic

