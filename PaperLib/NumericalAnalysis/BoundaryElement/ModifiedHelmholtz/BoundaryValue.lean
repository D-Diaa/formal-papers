/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.BoundaryElement.ModifiedHelmholtz.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Classical Boundary Value Problems for One-Dimensional Modified Helmholtz Operators

This module characterizes the homogeneous solution space and proves existence, closed-form Green's
representation, and uniqueness for Dirichlet, Neumann, and periodic boundary value problems of
`u - (1 / α ^ 2) * u'' = f` on `Set.Icc a b` (`0 < α`, `a < b`), together with closed-form
constant/oscillatory witnesses and parameter/interval sharpness counterexamples.

## Main definitions

- `PaperLib.BoundaryElement.IsModifiedHelmholtzSolOn`: classical solution predicate on
  `Set.Icc a b` for `u(x) - (1 / α ^ 2) * u''(x) = f(x)` using relative derivatives `derivWithin`.
- `PaperLib.BoundaryElement.modifiedHelmholtzDirichletA`,
  `PaperLib.BoundaryElement.modifiedHelmholtzDirichletB`,
  `PaperLib.BoundaryElement.modifiedHelmholtzDirichletSol`: boundary-layer amplitudes and
  closed-form Dirichlet BVP solver on `[a, b]`.
- `PaperLib.BoundaryElement.modifiedHelmholtzNeumannA`,
  `PaperLib.BoundaryElement.modifiedHelmholtzNeumannB`,
  `PaperLib.BoundaryElement.modifiedHelmholtzNeumannSol`: boundary-layer amplitudes and
  closed-form Neumann BVP solver on `[a, b]`.
- `PaperLib.BoundaryElement.modifiedHelmholtzPeriodicA`,
  `PaperLib.BoundaryElement.modifiedHelmholtzPeriodicB`,
  `PaperLib.BoundaryElement.modifiedHelmholtzPeriodicSol`: boundary-layer amplitudes and
  closed-form periodic BVP solver on `[a, b]`.

## Main results

- `PaperLib.BoundaryElement.IsModifiedHelmholtzSolOn.eq_exp_basis_of_zero`,
  `PaperLib.BoundaryElement.exp_basis_unique_on_Icc`,
  `PaperLib.BoundaryElement.existsUnique_homogeneous_exp_basis`,
  `PaperLib.BoundaryElement.existsUnique_modifiedHelmholtzGenSol`: characterization and uniqueness
  of homogeneous exponential basis representations and general classical solutions.
- `PaperLib.BoundaryElement.isModifiedHelmholtzSolOn_modifiedHelmholtzDirichletSol`,
  `PaperLib.BoundaryElement.modifiedHelmholtzDirichletSol_left`,
  `PaperLib.BoundaryElement.modifiedHelmholtzDirichletSol_right`,
  `PaperLib.BoundaryElement.modifiedHelmholtzDirichletSol_unique`: existence, boundary data, and
  uniqueness for the Dirichlet BVP.
- `PaperLib.BoundaryElement.isModifiedHelmholtzSolOn_modifiedHelmholtzNeumannSol`,
  `PaperLib.BoundaryElement.derivWithin_modifiedHelmholtzNeumannSol_left`,
  `PaperLib.BoundaryElement.derivWithin_modifiedHelmholtzNeumannSol_right`,
  `PaperLib.BoundaryElement.modifiedHelmholtzNeumannSol_unique`: existence, boundary derivative
  data, and uniqueness for the Neumann BVP.
- `PaperLib.BoundaryElement.isModifiedHelmholtzSolOn_modifiedHelmholtzPeriodicSol`,
  `PaperLib.BoundaryElement.modifiedHelmholtzPeriodicSol_endpoints`,
  `PaperLib.BoundaryElement.derivWithin_modifiedHelmholtzPeriodicSol_endpoints`,
  `PaperLib.BoundaryElement.modifiedHelmholtzPeriodicSol_unique`: existence, periodic matching,
  and uniqueness for the periodic BVP.
- `PaperLib.BoundaryElement.modifiedHelmholtzPeriodicSol_const`,
  `PaperLib.BoundaryElement.modifiedHelmholtzNeumannSol_const_zero`,
  `PaperLib.BoundaryElement.modifiedHelmholtzDirichletSol_const_zero`,
  `PaperLib.BoundaryElement.modifiedHelmholtzDirichletSol_const_zero_pos`,
  `PaperLib.BoundaryElement.isModifiedHelmholtzSolOn_cos_two_pi`,
  `PaperLib.BoundaryElement.modifiedHelmholtzDirichletSol_cos_two_pi`,
  `PaperLib.BoundaryElement.modifiedHelmholtzNeumannSol_cos_two_pi`,
  `PaperLib.BoundaryElement.modifiedHelmholtzPeriodicSol_cos_two_pi`,
  `PaperLib.BoundaryElement.modifiedHelmholtz_sharpness_alpha_zero`,
  `PaperLib.BoundaryElement.modifiedHelmholtz_cleared_alpha_zero_degeneracy`,
  `PaperLib.BoundaryElement.modifiedHelmholtz_sharpness_interval_singleton`,
  `PaperLib.BoundaryElement.modifiedHelmholtz_sharpness_alpha_neg`: explicit constant and
  oscillatory witnesses together with parameter and interval sharpness counterexamples.

## Implementation notes

All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). The definitions of `IsModifiedHelmholtzSolOn` and the closed-form
BVP solvers use Lean's totalized real division (`x / 0 = 0`), so the degenerate cases `α = 0` and
`a = b` are well-typed and explicitly characterized by the sharpness counterexamples rather than
carrying proof obligations in the definitions.

## References

* A. S. Fokas, *A spectral collocation method for the Laplace and modified Helmholtz equations in
  a convex polygon*, IMA J. Numer. Anal. (2009), DOI `10.1093/imanum/drn079`.
* M. C. A. Kropinski and B. Quaife, *Fast integral equation methods for the modified Helmholtz
  equation*, J. Comput. Phys. (2010), DOI `10.1016/j.jcp.2010.09.030`.

## Tags

boundary element method, modified Helmholtz equation, screened Poisson equation, boundary value
problem, Dirichlet problem, Neumann problem, periodic boundary conditions
-/

public section

namespace PaperLib.BoundaryElement

section ClassicalSolutionsAndBVPs

/-- Classical solution predicate on `Set.Icc a b` for `u(x) - (1 / α ^ 2) * u''(x) = f(x)`,
formulated using relative derivatives within `Set.Icc a b`. -/
@[expose] def IsModifiedHelmholtzSolOn (α a b : ℝ) (f u : ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ u (Set.Icc a b) ∧
    DifferentiableOn ℝ (derivWithin u (Set.Icc a b)) (Set.Icc a b) ∧
    ∀ x ∈ Set.Icc a b,
      u x - (1 / α ^ 2) * derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b) x = f x

lemma isModifiedHelmholtzSolOn_def (α a b : ℝ) (f u : ℝ → ℝ) :
    IsModifiedHelmholtzSolOn α a b f u =
      (DifferentiableOn ℝ u (Set.Icc a b) ∧
        DifferentiableOn ℝ (derivWithin u (Set.Icc a b)) (Set.Icc a b) ∧
        ∀ x ∈ Set.Icc a b,
          u x - (1 / α ^ 2) * derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b) x = f x) :=
  rfl

@[grind =]
lemma isModifiedHelmholtzSolOn_iff (α a b : ℝ) (f u : ℝ → ℝ) :
    IsModifiedHelmholtzSolOn α a b f u ↔
      DifferentiableOn ℝ u (Set.Icc a b) ∧
        DifferentiableOn ℝ (derivWithin u (Set.Icc a b)) (Set.Icc a b) ∧
        ∀ x ∈ Set.Icc a b,
          u x - (1 / α ^ 2) * derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b) x = f x :=
  Iff.rfl

/-- Congruence of `IsModifiedHelmholtzSolOn` under `Set.EqOn` on `Set.Icc a b`. -/
theorem IsModifiedHelmholtzSolOn.congr {α a b : ℝ} {f₁ f₂ u₁ u₂ : ℝ → ℝ}
    (h : IsModifiedHelmholtzSolOn α a b f₁ u₁)
    (hf : Set.EqOn f₁ f₂ (Set.Icc a b)) (hu : Set.EqOn u₁ u₂ (Set.Icc a b)) :
    IsModifiedHelmholtzSolOn α a b f₂ u₂ := by
  rcases h with ⟨hdu, hddu, hpde⟩
  have hdu' : Set.EqOn (derivWithin u₁ (Set.Icc a b)) (derivWithin u₂ (Set.Icc a b))
      (Set.Icc a b) := fun x hx ↦ derivWithin_congr hu (hu hx)
  refine ⟨hdu.congr hu.symm, hddu.congr hdu'.symm, fun x hx ↦ ?_⟩
  rw [← hu hx, ← hf hx, ← derivWithin_congr hdu' (hdu' hx)]
  exact hpde x hx

/-- Difference of two classical solutions on `Set.Icc a b` (`a < b`) solves for `f₁ - f₂`. -/
theorem IsModifiedHelmholtzSolOn.sub {α a b : ℝ} {f₁ f₂ u₁ u₂ : ℝ → ℝ}
    (hab : a < b) (h₁ : IsModifiedHelmholtzSolOn α a b f₁ u₁)
    (h₂ : IsModifiedHelmholtzSolOn α a b f₂ u₂) :
    IsModifiedHelmholtzSolOn α a b (f₁ - f₂) (u₁ - u₂) := by
  rcases h₁ with ⟨hdu₁, hddu₁, hpde₁⟩
  rcases h₂ with ⟨hdu₂, hddu₂, hpde₂⟩
  have hsub1 : Set.EqOn (derivWithin (u₁ - u₂) (Set.Icc a b))
      (derivWithin u₁ (Set.Icc a b) - derivWithin u₂ (Set.Icc a b)) (Set.Icc a b) :=
    fun x hx ↦ ((hdu₁ x hx).hasDerivWithinAt.sub (hdu₂ x hx).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hab x hx)
  refine ⟨hdu₁.sub hdu₂, (hddu₁.sub hddu₂).congr hsub1, fun x hx ↦ ?_⟩
  rw [derivWithin_congr hsub1 (hsub1 hx),
    ((hddu₁ x hx).hasDerivWithinAt.sub (hddu₂ x hx).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hab x hx)]
  simp only [Pi.sub_apply]
  linarith [hpde₁ x hx, hpde₂ x hx]

/-- `modifiedHelmholtzConv α a b f` is a classical solution on `Set.Icc a b` when `0 < α`, `a < b`,
and `f` is continuous on `Set.Icc a b`. -/
theorem isModifiedHelmholtzSolOn_modifiedHelmholtzConv {α a b : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) :
    IsModifiedHelmholtzSolOn α a b f (modifiedHelmholtzConv α a b f) :=
  ⟨differentiableOn_modifiedHelmholtzConv hf,
    differentiableOn_derivWithin_modifiedHelmholtzConv hab hf,
    fun _ hx ↦ modifiedHelmholtzConv_sub_inv_sq_derivWithin_eq hα hab hf hx⟩

/-- `modifiedHelmholtzGenSol α a b f A B` is a classical solution on `Set.Icc a b` when `0 < α`,
`a < b`, and `f` is continuous on `Set.Icc a b`. -/
theorem isModifiedHelmholtzSolOn_modifiedHelmholtzGenSol {α a b : ℝ} {f : ℝ → ℝ} (A B : ℝ)
    (hα : 0 < α) (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) :
    IsModifiedHelmholtzSolOn α a b f (modifiedHelmholtzGenSol α a b f A B) :=
  ⟨differentiableOn_modifiedHelmholtzGenSol A B hf,
    differentiableOn_derivWithin_modifiedHelmholtzGenSol A B hab hf,
    fun _ hx ↦ modifiedHelmholtzGenSol_sub_inv_sq_derivWithin_eq A B hα hab hf hx⟩

private lemma eq_on_Icc_of_hasDerivWithinAt_zero {a b : ℝ} {g : ℝ → ℝ}
    (hg : ∀ x ∈ Set.Icc a b, HasDerivWithinAt g 0 (Set.Icc a b) x)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    g y = g x := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) (f' := fun _ ↦ 0) hg (fun _ _ ↦ by simp) hx hy
  simpa [sub_eq_zero] using h

/-- Explicit boundary-layer basis formula for any classical homogeneous solution `w` of
`w - (1 / α ^ 2) * w'' = 0` on `Set.Icc a b` (`0 < α`, `a < b`). -/
theorem IsModifiedHelmholtzSolOn.eq_exp_basis_of_zero {α a b : ℝ} {w : ℝ → ℝ}
    (hα : 0 < α) (hab : a < b) (hw : IsModifiedHelmholtzSolOn α a b 0 w) :
    ∀ x ∈ Set.Icc a b,
      w x =
        ((α * w a - derivWithin w (Set.Icc a b) a) / (2 * α)) * Real.exp (-α * (x - a)) +
          ((α * w b + derivWithin w (Set.Icc a b) b) / (2 * α)) * Real.exp (-α * (b - x)) := by
  rcases hw with ⟨hdw, hddw, hpde⟩
  let dw := derivWithin w (Set.Icc a b)
  have hdd : ∀ x ∈ Set.Icc a b, derivWithin dw (Set.Icc a b) x = α ^ 2 * w x := fun x hx ↦ by
    have h0 := hpde x hx
    simp only [Pi.zero_apply] at h0
    have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'
    have h1 : (1 / α ^ 2) * derivWithin dw (Set.Icc a b) x = w x := by linarith
    calc derivWithin dw (Set.Icc a b) x
      _ = α ^ 2 * ((1 / α ^ 2) * derivWithin dw (Set.Icc a b) x) := by field_simp [hα2]
      _ = α ^ 2 * w x := by rw [h1]
  have hp_zero : ∀ z ∈ Set.Icc a b,
      HasDerivWithinAt (fun u ↦ Real.exp (-α * u) * (α * w u + dw u)) 0 (Set.Icc a b) z :=
    fun z hz ↦ by
      have hexp : HasDerivWithinAt (fun u ↦ Real.exp (-α * u))
          (-α * Real.exp (-α * z)) (Set.Icc a b) z := by
        simpa [mul_comm] using (((hasDerivAt_id z).const_mul (-α)).exp).hasDerivWithinAt
      have hsum : HasDerivWithinAt (fun u ↦ α * w u + dw u)
          (α * dw z + α ^ 2 * w z) (Set.Icc a b) z := by
        rw [← hdd z hz]
        exact ((hdw z hz).hasDerivWithinAt.const_mul α).add (hddw z hz).hasDerivWithinAt
      exact (hexp.fun_mul hsum).congr_deriv (by ring)
  have hq_zero : ∀ z ∈ Set.Icc a b,
      HasDerivWithinAt (fun u ↦ Real.exp (α * u) * (α * w u - dw u)) 0 (Set.Icc a b) z :=
    fun z hz ↦ by
      have hexp : HasDerivWithinAt (fun u ↦ Real.exp (α * u))
          (α * Real.exp (α * z)) (Set.Icc a b) z := by
        simpa [mul_comm] using (((hasDerivAt_id z).const_mul α).exp).hasDerivWithinAt
      have hdiff : HasDerivWithinAt (fun u ↦ α * w u - dw u)
          (α * dw z - α ^ 2 * w z) (Set.Icc a b) z := by
        rw [← hdd z hz]
        exact ((hdw z hz).hasDerivWithinAt.const_mul α).sub (hddw z hz).hasDerivWithinAt
      exact (hexp.fun_mul hdiff).congr_deriv (by ring)
  intro x hx
  have hp_eq := eq_on_Icc_of_hasDerivWithinAt_zero hp_zero (Set.right_mem_Icc.mpr hab.le) hx
  have hq_eq := eq_on_Icc_of_hasDerivWithinAt_zero hq_zero (Set.left_mem_Icc.mpr hab.le) hx
  have hp_val : α * w x + dw x = (α * w b + dw b) * Real.exp (-α * (b - x)) := by
    calc α * w x + dw x
      _ = Real.exp (α * x) * (Real.exp (-α * x) * (α * w x + dw x)) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
      _ = (α * w b + dw b) * (Real.exp (α * x) * Real.exp (-α * b)) := by rw [hp_eq]; ring
      _ = (α * w b + dw b) * Real.exp (-α * (b - x)) := by rw [← Real.exp_add]; ring_nf
  have hq_val : α * w x - dw x = (α * w a - dw a) * Real.exp (-α * (x - a)) := by
    calc α * w x - dw x
      _ = Real.exp (-α * x) * (Real.exp (α * x) * (α * w x - dw x)) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
      _ = (α * w a - dw a) * (Real.exp (-α * x) * Real.exp (α * a)) := by rw [hq_eq]; ring
      _ = (α * w a - dw a) * Real.exp (-α * (x - a)) := by rw [← Real.exp_add]; ring_nf
  have hsum_eq : 2 * α * w x =
      (α * w a - dw a) * Real.exp (-α * (x - a)) +
        (α * w b + dw b) * Real.exp (-α * (b - x)) := by linarith [hp_val, hq_val]
  have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα.ne'
  calc w x = (2 * α * w x) / (2 * α) := by field_simp [h2α]
    _ = ((α * w a - dw a) / (2 * α)) * Real.exp (-α * (x - a)) +
          ((α * w b + dw b) / (2 * α)) * Real.exp (-α * (b - x)) := by rw [hsum_eq]; ring

private lemma exp_decay_lt_one {α a b : ℝ} (hα : 0 < α) (hab : a < b) :
    Real.exp (-α * (b - a)) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith

private lemma one_sub_exp_pos {α a b : ℝ} (hα : 0 < α) (hab : a < b) :
    0 < 1 - Real.exp (-α * (b - a)) := sub_pos.mpr (exp_decay_lt_one hα hab)

private lemma one_sub_exp_sq_pos {α a b : ℝ} (hα : 0 < α) (hab : a < b) :
    0 < 1 - Real.exp (-α * (b - a)) ^ 2 := by
  have hpos : 0 < Real.exp (-α * (b - a)) := Real.exp_pos _
  have hlt : Real.exp (-α * (b - a)) < 1 := exp_decay_lt_one hα hab
  nlinarith

/-- Linear independence of `{exp(-α(x - a)), exp(-α(b - x))}` on `Set.Icc a b` (`0 < α`,
`a < b`). -/
theorem exp_basis_unique_on_Icc {α a b A₁ B₁ A₂ B₂ : ℝ}
    (hα : 0 < α) (hab : a < b)
    (heq : ∀ x ∈ Set.Icc a b,
      A₁ * Real.exp (-α * (x - a)) + B₁ * Real.exp (-α * (b - x)) =
        A₂ * Real.exp (-α * (x - a)) + B₂ * Real.exp (-α * (b - x))) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  have ha := heq a (Set.left_mem_Icc.mpr hab.le)
  have hb := heq b (Set.right_mem_Icc.mpr hab.le)
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at ha hb
  set μ := Real.exp (-α * (b - a))
  have hμ : 0 < 1 - μ ^ 2 := one_sub_exp_sq_pos hα hab
  have hA : (1 - μ ^ 2) * (A₁ - A₂) = 0 := by linear_combination ha - μ * hb
  have hB : (1 - μ ^ 2) * (B₁ - B₂) = 0 := by linear_combination hb - μ * ha
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hA).resolve_left hμ.ne'),
    sub_eq_zero.mp ((mul_eq_zero.mp hB).resolve_left hμ.ne')⟩

/-- Every homogeneous classical solution on `Set.Icc a b` (`0 < α`, `a < b`) is uniquely a linear
combination of `exp (-α * (x - a))` and `exp (-α * (b - x))`. -/
theorem existsUnique_homogeneous_exp_basis {α a b : ℝ} {w : ℝ → ℝ}
    (hα : 0 < α) (hab : a < b) (hw : IsModifiedHelmholtzSolOn α a b 0 w) :
    ∃! p : ℝ × ℝ, ∀ x ∈ Set.Icc a b,
      w x = p.1 * Real.exp (-α * (x - a)) + p.2 * Real.exp (-α * (b - x)) := by
  refine ⟨⟨(α * w a - derivWithin w (Set.Icc a b) a) / (2 * α),
      (α * w b + derivWithin w (Set.Icc a b) b) / (2 * α)⟩,
    hw.eq_exp_basis_of_zero hα hab, fun p hp ↦ ?_⟩
  have huniq := exp_basis_unique_on_Icc hα hab fun x hx ↦
    (hp x hx).symm.trans (hw.eq_exp_basis_of_zero hα hab x hx)
  exact Prod.ext huniq.1 huniq.2

/-- Every classical solution `u` on `Set.Icc a b` (`0 < α`, `a < b`, `f` continuous) equals
`modifiedHelmholtzGenSol α a b f A B` on `Set.Icc a b` for a unique `(A, B)`. -/
theorem existsUnique_modifiedHelmholtzGenSol {α a b : ℝ} {f u : ℝ → ℝ}
    (hα : 0 < α) (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hu : IsModifiedHelmholtzSolOn α a b f u) :
    ∃! p : ℝ × ℝ, ∀ x ∈ Set.Icc a b,
      u x = modifiedHelmholtzGenSol α a b f p.1 p.2 x := by
  have hw : IsModifiedHelmholtzSolOn α a b 0 (u - modifiedHelmholtzConv α a b f) := by
    simpa [sub_self] using hu.sub hab (isModifiedHelmholtzSolOn_modifiedHelmholtzConv hα hab hf)
  obtain ⟨p, hp, hp_uniq⟩ := existsUnique_homogeneous_exp_basis hα hab hw
  refine ⟨p, fun x hx ↦ ?_, fun q hq ↦ hp_uniq q fun x hx ↦ ?_⟩
  · have h := hp x hx; simp only [Pi.sub_apply] at h; rw [modifiedHelmholtzGenSol_def]; linarith
  · simp only [Pi.sub_apply]; rw [hq x hx, modifiedHelmholtzGenSol_def]; ring

/-- Left boundary-layer amplitude for the Dirichlet BVP on `[a, b]`. -/
@[expose] noncomputable def modifiedHelmholtzDirichletA (α a b : ℝ) (f : ℝ → ℝ) (ga gb : ℝ) : ℝ :=
  ((ga - modifiedHelmholtzConv α a b f a) -
      Real.exp (-α * (b - a)) * (gb - modifiedHelmholtzConv α a b f b)) /
    (1 - Real.exp (-α * (b - a)) ^ 2)

lemma modifiedHelmholtzDirichletA_def (α a b : ℝ) (f : ℝ → ℝ) (ga gb : ℝ) :
    modifiedHelmholtzDirichletA α a b f ga gb =
      ((ga - modifiedHelmholtzConv α a b f a) -
        Real.exp (-α * (b - a)) * (gb - modifiedHelmholtzConv α a b f b)) /
        (1 - Real.exp (-α * (b - a)) ^ 2) := rfl

/-- Right boundary-layer amplitude for the Dirichlet BVP on `[a, b]`. -/
@[expose] noncomputable def modifiedHelmholtzDirichletB (α a b : ℝ) (f : ℝ → ℝ) (ga gb : ℝ) : ℝ :=
  ((gb - modifiedHelmholtzConv α a b f b) -
      Real.exp (-α * (b - a)) * (ga - modifiedHelmholtzConv α a b f a)) /
    (1 - Real.exp (-α * (b - a)) ^ 2)

lemma modifiedHelmholtzDirichletB_def (α a b : ℝ) (f : ℝ → ℝ) (ga gb : ℝ) :
    modifiedHelmholtzDirichletB α a b f ga gb =
      ((gb - modifiedHelmholtzConv α a b f b) -
        Real.exp (-α * (b - a)) * (ga - modifiedHelmholtzConv α a b f a)) /
        (1 - Real.exp (-α * (b - a)) ^ 2) := rfl

/-- Closed-form Dirichlet BVP solver on `[a, b]` with boundary data `u(a) = ga`, `u(b) = gb`. -/
@[expose] noncomputable def modifiedHelmholtzDirichletSol
    (α a b : ℝ) (f : ℝ → ℝ) (ga gb x : ℝ) : ℝ :=
  modifiedHelmholtzGenSol α a b f
    (modifiedHelmholtzDirichletA α a b f ga gb)
    (modifiedHelmholtzDirichletB α a b f ga gb) x

lemma modifiedHelmholtzDirichletSol_def (α a b : ℝ) (f : ℝ → ℝ) (ga gb x : ℝ) :
    modifiedHelmholtzDirichletSol α a b f ga gb x =
      modifiedHelmholtzGenSol α a b f
        (modifiedHelmholtzDirichletA α a b f ga gb)
        (modifiedHelmholtzDirichletB α a b f ga gb) x := rfl

/-- `modifiedHelmholtzDirichletSol` is a classical solution on `Set.Icc a b`. -/
theorem isModifiedHelmholtzSolOn_modifiedHelmholtzDirichletSol {α a b : ℝ} {f : ℝ → ℝ}
    (ga gb : ℝ) (hα : 0 < α) (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) :
    IsModifiedHelmholtzSolOn α a b f (modifiedHelmholtzDirichletSol α a b f ga gb) :=
  isModifiedHelmholtzSolOn_modifiedHelmholtzGenSol _ _ hα hab hf

/-- `modifiedHelmholtzDirichletSol` satisfies `u(a) = ga`. -/
theorem modifiedHelmholtzDirichletSol_left {α a b : ℝ} (f : ℝ → ℝ) (ga gb : ℝ)
    (hα : 0 < α) (hab : a < b) :
    modifiedHelmholtzDirichletSol α a b f ga gb a = ga := by
  rw [modifiedHelmholtzDirichletSol_def, modifiedHelmholtzGenSol_left,
    modifiedHelmholtzDirichletA_def, modifiedHelmholtzDirichletB_def]
  have hpos := one_sub_exp_sq_pos hα hab
  set μ := Real.exp (-α * (b - a))
  have hμ : 1 - μ ^ 2 ≠ 0 := hpos.ne'
  field_simp [hμ]; ring

/-- `modifiedHelmholtzDirichletSol` satisfies `u(b) = gb`. -/
theorem modifiedHelmholtzDirichletSol_right {α a b : ℝ} (f : ℝ → ℝ) (ga gb : ℝ)
    (hα : 0 < α) (hab : a < b) :
    modifiedHelmholtzDirichletSol α a b f ga gb b = gb := by
  rw [modifiedHelmholtzDirichletSol_def, modifiedHelmholtzGenSol_right,
    modifiedHelmholtzDirichletA_def, modifiedHelmholtzDirichletB_def]
  have hpos := one_sub_exp_sq_pos hα hab
  set μ := Real.exp (-α * (b - a))
  have hμ : 1 - μ ^ 2 ≠ 0 := hpos.ne'
  field_simp [hμ]; ring

/-- Uniqueness for the Dirichlet BVP on `Set.Icc a b`. -/
theorem modifiedHelmholtzDirichletSol_unique {α a b ga gb : ℝ} {f u : ℝ → ℝ}
    (hα : 0 < α) (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hu : IsModifiedHelmholtzSolOn α a b f u) (hua : u a = ga) (hub : u b = gb) :
    ∀ x ∈ Set.Icc a b, u x = modifiedHelmholtzDirichletSol α a b f ga gb x := by
  obtain ⟨⟨A, B⟩, hAB, _⟩ := existsUnique_modifiedHelmholtzGenSol hα hab hf hu
  have eq_a : modifiedHelmholtzGenSol α a b f A B a = ga := by
    rw [← hAB a (Set.left_mem_Icc.mpr hab.le), hua]
  have eq_b : modifiedHelmholtzGenSol α a b f A B b = gb := by
    rw [← hAB b (Set.right_mem_Icc.mpr hab.le), hub]
  rw [modifiedHelmholtzGenSol_left] at eq_a
  rw [modifiedHelmholtzGenSol_right] at eq_b
  have hpos := one_sub_exp_sq_pos hα hab
  set μ := Real.exp (-α * (b - a))
  have hμ : 1 - μ ^ 2 ≠ 0 := hpos.ne'
  have hA : A = modifiedHelmholtzDirichletA α a b f ga gb := by
    rw [modifiedHelmholtzDirichletA_def, eq_div_iff hμ]; linear_combination eq_a - μ * eq_b
  have hB : B = modifiedHelmholtzDirichletB α a b f ga gb := by
    rw [modifiedHelmholtzDirichletB_def, eq_div_iff hμ]; linear_combination eq_b - μ * eq_a
  intro x hx; rw [hAB x hx, hA, hB, ← modifiedHelmholtzDirichletSol_def]

/-- Left boundary-layer amplitude for the Neumann BVP on `[a, b]`. -/
@[expose] noncomputable def modifiedHelmholtzNeumannA (α a b : ℝ) (f : ℝ → ℝ) (ha hb : ℝ) : ℝ :=
  (-((ha / α - modifiedHelmholtzConv α a b f a) -
      Real.exp (-α * (b - a)) * (hb / α + modifiedHelmholtzConv α a b f b))) /
    (1 - Real.exp (-α * (b - a)) ^ 2)

lemma modifiedHelmholtzNeumannA_def (α a b : ℝ) (f : ℝ → ℝ) (ha hb : ℝ) :
    modifiedHelmholtzNeumannA α a b f ha hb =
      (-((ha / α - modifiedHelmholtzConv α a b f a) -
          Real.exp (-α * (b - a)) * (hb / α + modifiedHelmholtzConv α a b f b))) /
          (1 - Real.exp (-α * (b - a)) ^ 2) := rfl

/-- Right boundary-layer amplitude for the Neumann BVP on `[a, b]`. -/
@[expose] noncomputable def modifiedHelmholtzNeumannB (α a b : ℝ) (f : ℝ → ℝ) (ha hb : ℝ) : ℝ :=
  ((hb / α + modifiedHelmholtzConv α a b f b) -
      Real.exp (-α * (b - a)) * (ha / α - modifiedHelmholtzConv α a b f a)) /
    (1 - Real.exp (-α * (b - a)) ^ 2)

lemma modifiedHelmholtzNeumannB_def (α a b : ℝ) (f : ℝ → ℝ) (ha hb : ℝ) :
    modifiedHelmholtzNeumannB α a b f ha hb =
      ((hb / α + modifiedHelmholtzConv α a b f b) -
        Real.exp (-α * (b - a)) * (ha / α - modifiedHelmholtzConv α a b f a)) /
        (1 - Real.exp (-α * (b - a)) ^ 2) := rfl

/-- Closed-form Neumann BVP solver on `[a, b]` with `u'(a) = ha`, `u'(b) = hb`. -/
@[expose] noncomputable def modifiedHelmholtzNeumannSol (α a b : ℝ) (f : ℝ → ℝ) (ha hb x : ℝ) : ℝ :=
  modifiedHelmholtzGenSol α a b f
    (modifiedHelmholtzNeumannA α a b f ha hb)
    (modifiedHelmholtzNeumannB α a b f ha hb) x

lemma modifiedHelmholtzNeumannSol_def (α a b : ℝ) (f : ℝ → ℝ) (ha hb x : ℝ) :
    modifiedHelmholtzNeumannSol α a b f ha hb x =
      modifiedHelmholtzGenSol α a b f
        (modifiedHelmholtzNeumannA α a b f ha hb)
        (modifiedHelmholtzNeumannB α a b f ha hb) x := rfl

/-- `modifiedHelmholtzNeumannSol` is a classical solution on `Set.Icc a b`. -/
theorem isModifiedHelmholtzSolOn_modifiedHelmholtzNeumannSol {α a b : ℝ} {f : ℝ → ℝ}
    (ha hb : ℝ) (hα : 0 < α) (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) :
    IsModifiedHelmholtzSolOn α a b f (modifiedHelmholtzNeumannSol α a b f ha hb) :=
  isModifiedHelmholtzSolOn_modifiedHelmholtzGenSol _ _ hα hab hf

/-- `modifiedHelmholtzNeumannSol` satisfies `u'(a) = ha` relative to `Set.Icc a b`. -/
theorem derivWithin_modifiedHelmholtzNeumannSol_left {α a b : ℝ} {f : ℝ → ℝ} (ha hb : ℝ)
    (hα : 0 < α) (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) :
    derivWithin (modifiedHelmholtzNeumannSol α a b f ha hb) (Set.Icc a b) a = ha := by
  change derivWithin (modifiedHelmholtzGenSol α a b f
    (modifiedHelmholtzNeumannA α a b f ha hb) (modifiedHelmholtzNeumannB α a b f ha hb))
    (Set.Icc a b) a = ha
  rw [derivWithin_modifiedHelmholtzGenSol_left _ _ hab hf,
    modifiedHelmholtzNeumannA_def, modifiedHelmholtzNeumannB_def]
  have hpos := one_sub_exp_sq_pos hα hab
  set μ := Real.exp (-α * (b - a))
  have hμ : 1 - μ ^ 2 ≠ 0 := hpos.ne'
  have hα0 : α ≠ 0 := hα.ne'
  field_simp [hμ, hα0]; ring

/-- `modifiedHelmholtzNeumannSol` satisfies `u'(b) = hb` relative to `Set.Icc a b`. -/
theorem derivWithin_modifiedHelmholtzNeumannSol_right {α a b : ℝ} {f : ℝ → ℝ} (ha hb : ℝ)
    (hα : 0 < α) (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) :
    derivWithin (modifiedHelmholtzNeumannSol α a b f ha hb) (Set.Icc a b) b = hb := by
  change derivWithin (modifiedHelmholtzGenSol α a b f
    (modifiedHelmholtzNeumannA α a b f ha hb) (modifiedHelmholtzNeumannB α a b f ha hb))
    (Set.Icc a b) b = hb
  rw [derivWithin_modifiedHelmholtzGenSol_right _ _ hab hf,
    modifiedHelmholtzNeumannA_def, modifiedHelmholtzNeumannB_def]
  have hpos := one_sub_exp_sq_pos hα hab
  set μ := Real.exp (-α * (b - a))
  have hμ : 1 - μ ^ 2 ≠ 0 := hpos.ne'
  have hα0 : α ≠ 0 := hα.ne'
  field_simp [hμ, hα0]; ring

/-- Uniqueness for the Neumann BVP on `Set.Icc a b`. -/
theorem modifiedHelmholtzNeumannSol_unique {α a b ha hb : ℝ} {f u : ℝ → ℝ}
    (hα : 0 < α) (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hu : IsModifiedHelmholtzSolOn α a b f u)
    (hua : derivWithin u (Set.Icc a b) a = ha)
    (hub : derivWithin u (Set.Icc a b) b = hb) :
    ∀ x ∈ Set.Icc a b, u x = modifiedHelmholtzNeumannSol α a b f ha hb x := by
  obtain ⟨⟨A, B⟩, hAB, _⟩ := existsUnique_modifiedHelmholtzGenSol hα hab hf hu
  have heq : Set.EqOn u (modifiedHelmholtzGenSol α a b f A B) (Set.Icc a b) := hAB
  have eq_a : derivWithin (modifiedHelmholtzGenSol α a b f A B) (Set.Icc a b) a = ha := by
    rw [← derivWithin_congr heq (heq (Set.left_mem_Icc.mpr hab.le)), hua]
  have eq_b : derivWithin (modifiedHelmholtzGenSol α a b f A B) (Set.Icc a b) b = hb := by
    rw [← derivWithin_congr heq (heq (Set.right_mem_Icc.mpr hab.le)), hub]
  rw [derivWithin_modifiedHelmholtzGenSol_left A B hab hf] at eq_a
  rw [derivWithin_modifiedHelmholtzGenSol_right A B hab hf] at eq_b
  have hpos := one_sub_exp_sq_pos hα hab
  set μ := Real.exp (-α * (b - a))
  have hμ : 1 - μ ^ 2 ≠ 0 := hpos.ne'
  have eq_a' : modifiedHelmholtzConv α a b f a - A + μ * B = ha / α := by
    rw [eq_div_iff hα.ne']; linear_combination eq_a
  have eq_b' : -modifiedHelmholtzConv α a b f b - μ * A + B = hb / α := by
    rw [eq_div_iff hα.ne']; linear_combination eq_b
  have hA : A = modifiedHelmholtzNeumannA α a b f ha hb := by
    rw [modifiedHelmholtzNeumannA_def, eq_div_iff hμ]; linear_combination μ * eq_b' - eq_a'
  have hB : B = modifiedHelmholtzNeumannB α a b f ha hb := by
    rw [modifiedHelmholtzNeumannB_def, eq_div_iff hμ]; linear_combination eq_b' - μ * eq_a'
  intro x hx; rw [hAB x hx, hA, hB, ← modifiedHelmholtzNeumannSol_def]

/-- Left boundary-layer amplitude for the periodic BVP on `[a, b]`. -/
@[expose] noncomputable def modifiedHelmholtzPeriodicA (α a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  modifiedHelmholtzConv α a b f b / (1 - Real.exp (-α * (b - a)))

lemma modifiedHelmholtzPeriodicA_def (α a b : ℝ) (f : ℝ → ℝ) :
    modifiedHelmholtzPeriodicA α a b f =
      modifiedHelmholtzConv α a b f b / (1 - Real.exp (-α * (b - a))) := rfl

/-- Right boundary-layer amplitude for the periodic BVP on `[a, b]`. -/
@[expose] noncomputable def modifiedHelmholtzPeriodicB (α a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  modifiedHelmholtzConv α a b f a / (1 - Real.exp (-α * (b - a)))

lemma modifiedHelmholtzPeriodicB_def (α a b : ℝ) (f : ℝ → ℝ) :
    modifiedHelmholtzPeriodicB α a b f =
      modifiedHelmholtzConv α a b f a / (1 - Real.exp (-α * (b - a))) := rfl

/-- Closed-form periodic BVP solver on `[a, b]` satisfying `u(a) = u(b)` and `u'(a) = u'(b)`. -/
@[expose] noncomputable def modifiedHelmholtzPeriodicSol (α a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  modifiedHelmholtzGenSol α a b f
    (modifiedHelmholtzPeriodicA α a b f)
    (modifiedHelmholtzPeriodicB α a b f) x

lemma modifiedHelmholtzPeriodicSol_def (α a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    modifiedHelmholtzPeriodicSol α a b f x =
      modifiedHelmholtzGenSol α a b f
        (modifiedHelmholtzPeriodicA α a b f)
        (modifiedHelmholtzPeriodicB α a b f) x := rfl

/-- `modifiedHelmholtzPeriodicSol` is a classical solution on `Set.Icc a b`. -/
theorem isModifiedHelmholtzSolOn_modifiedHelmholtzPeriodicSol {α a b : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) :
    IsModifiedHelmholtzSolOn α a b f (modifiedHelmholtzPeriodicSol α a b f) :=
  isModifiedHelmholtzSolOn_modifiedHelmholtzGenSol _ _ hα hab hf

/-- `modifiedHelmholtzPeriodicSol` satisfies `u(a) = u(b)`. -/
theorem modifiedHelmholtzPeriodicSol_endpoints {α a b : ℝ} (f : ℝ → ℝ)
    (hα : 0 < α) (hab : a < b) :
    modifiedHelmholtzPeriodicSol α a b f a = modifiedHelmholtzPeriodicSol α a b f b := by
  rw [modifiedHelmholtzPeriodicSol_def, modifiedHelmholtzPeriodicSol_def,
    modifiedHelmholtzGenSol_left, modifiedHelmholtzGenSol_right,
    modifiedHelmholtzPeriodicA_def, modifiedHelmholtzPeriodicB_def]
  have hpos := one_sub_exp_pos hα hab
  set μ := Real.exp (-α * (b - a))
  have hμ : 1 - μ ≠ 0 := hpos.ne'
  field_simp [hμ]; ring

/-- `modifiedHelmholtzPeriodicSol` satisfies `u'(a) = u'(b)` relative to `Set.Icc a b`. -/
theorem derivWithin_modifiedHelmholtzPeriodicSol_endpoints {α a b : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) :
    derivWithin (modifiedHelmholtzPeriodicSol α a b f) (Set.Icc a b) a =
      derivWithin (modifiedHelmholtzPeriodicSol α a b f) (Set.Icc a b) b := by
  change derivWithin (modifiedHelmholtzGenSol α a b f
    (modifiedHelmholtzPeriodicA α a b f) (modifiedHelmholtzPeriodicB α a b f))
    (Set.Icc a b) a =
    derivWithin (modifiedHelmholtzGenSol α a b f
      (modifiedHelmholtzPeriodicA α a b f) (modifiedHelmholtzPeriodicB α a b f))
      (Set.Icc a b) b
  rw [derivWithin_modifiedHelmholtzGenSol_left _ _ hab hf,
    derivWithin_modifiedHelmholtzGenSol_right _ _ hab hf,
    modifiedHelmholtzPeriodicA_def, modifiedHelmholtzPeriodicB_def]
  have hpos := one_sub_exp_pos hα hab
  set μ := Real.exp (-α * (b - a))
  have hμ : 1 - μ ≠ 0 := hpos.ne'
  field_simp [hμ]; ring

/-- Uniqueness for the periodic BVP on `Set.Icc a b`. -/
theorem modifiedHelmholtzPeriodicSol_unique {α a b : ℝ} {f u : ℝ → ℝ}
    (hα : 0 < α) (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hu : IsModifiedHelmholtzSolOn α a b f u)
    (hu_val : u a = u b)
    (hu_der : derivWithin u (Set.Icc a b) a = derivWithin u (Set.Icc a b) b) :
    ∀ x ∈ Set.Icc a b, u x = modifiedHelmholtzPeriodicSol α a b f x := by
  obtain ⟨⟨A, B⟩, hAB, _⟩ := existsUnique_modifiedHelmholtzGenSol hα hab hf hu
  have heq : Set.EqOn u (modifiedHelmholtzGenSol α a b f A B) (Set.Icc a b) := hAB
  have eq_val : modifiedHelmholtzGenSol α a b f A B a =
      modifiedHelmholtzGenSol α a b f A B b := by
    rw [← heq (Set.left_mem_Icc.mpr hab.le), ← heq (Set.right_mem_Icc.mpr hab.le), hu_val]
  have eq_der : derivWithin (modifiedHelmholtzGenSol α a b f A B) (Set.Icc a b) a =
      derivWithin (modifiedHelmholtzGenSol α a b f A B) (Set.Icc a b) b := by
    rw [← derivWithin_congr heq (heq (Set.left_mem_Icc.mpr hab.le)),
      ← derivWithin_congr heq (heq (Set.right_mem_Icc.mpr hab.le)), hu_der]
  rw [modifiedHelmholtzGenSol_left, modifiedHelmholtzGenSol_right] at eq_val
  rw [derivWithin_modifiedHelmholtzGenSol_left A B hab hf,
    derivWithin_modifiedHelmholtzGenSol_right A B hab hf] at eq_der
  have hpos := one_sub_exp_pos hα hab
  set μ := Real.exp (-α * (b - a))
  have hμ : 1 - μ ≠ 0 := hpos.ne'
  have eq_der' := mul_left_cancel₀ hα.ne' eq_der
  have hA : A = modifiedHelmholtzPeriodicA α a b f := by
    rw [modifiedHelmholtzPeriodicA_def, eq_div_iff hμ]
    have h2 : 2 * ((1 - μ) * A - modifiedHelmholtzConv α a b f b) = 0 := by
      linear_combination eq_val - eq_der'
    linarith [h2]
  have hB : B = modifiedHelmholtzPeriodicB α a b f := by
    rw [modifiedHelmholtzPeriodicB_def, eq_div_iff hμ]
    have h2 : 2 * ((1 - μ) * B - modifiedHelmholtzConv α a b f a) = 0 := by
      linear_combination -eq_val - eq_der'
    linarith [h2]
  intro x hx; rw [hAB x hx, hA, hB, ← modifiedHelmholtzPeriodicSol_def]

end ClassicalSolutionsAndBVPs

section WitnessesAndSharpness

private lemma isModifiedHelmholtzSolOn_const {α a b : ℝ} (c : ℝ) :
    IsModifiedHelmholtzSolOn α a b (fun _ ↦ c) (fun _ ↦ c) := by
  simp [IsModifiedHelmholtzSolOn, differentiableOn_const]

/-- For constant source `c`, `modifiedHelmholtzPeriodicSol` evaluates identically to `c`. -/
theorem modifiedHelmholtzPeriodicSol_const {α a b : ℝ} (c : ℝ)
    (hα : 0 < α) (hab : a < b) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    modifiedHelmholtzPeriodicSol α a b (fun _ ↦ c) x = c :=
  (modifiedHelmholtzPeriodicSol_unique hα hab continuousOn_const
    (isModifiedHelmholtzSolOn_const c) rfl (by simp) x hx).symm

/-- For constant source `c`, the homogeneous-Neumann solver evaluates identically to `c`. -/
theorem modifiedHelmholtzNeumannSol_const_zero {α a b : ℝ} (c : ℝ)
    (hα : 0 < α) (hab : a < b) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    modifiedHelmholtzNeumannSol α a b (fun _ ↦ c) 0 0 x = c :=
  (modifiedHelmholtzNeumannSol_unique hα hab continuousOn_const
    (isModifiedHelmholtzSolOn_const c) (by simp) (by simp) x hx).symm

/-- Closed-form profile of the homogeneous-Dirichlet solution for a constant source `c`. -/
theorem modifiedHelmholtzDirichletSol_const_zero {α a b : ℝ} (c : ℝ)
    (hα : 0 < α) (hab : a < b) (x : ℝ) :
    modifiedHelmholtzDirichletSol α a b (fun _ ↦ c) 0 0 x =
      c * (1 - (Real.exp (-α * (x - a)) + Real.exp (-α * (b - x))) /
        (1 + Real.exp (-α * (b - a)))) := by
  rw [modifiedHelmholtzDirichletSol_def, modifiedHelmholtzGenSol_def,
    modifiedHelmholtzDirichletA_def, modifiedHelmholtzDirichletB_def,
    modifiedHelmholtzConv_const, modifiedHelmholtzConv_const, modifiedHelmholtzConv_const]
  simp only [sub_self, mul_zero, Real.exp_zero]
  have hpos := one_sub_exp_sq_pos hα hab
  have hμ_pos : 0 < Real.exp (-α * (b - a)) := Real.exp_pos _
  set μ := Real.exp (-α * (b - a))
  set ex := Real.exp (-α * (x - a))
  set eb := Real.exp (-α * (b - x))
  have h1 : 1 - μ ^ 2 ≠ 0 := hpos.ne'
  have h2 : 1 + μ ≠ 0 := by linarith
  field_simp [h1, h2]; ring

/-- For `0 < c`, the homogeneous-Dirichlet constant-source solution is strictly positive on
`Set.Ioo a b`. -/
theorem modifiedHelmholtzDirichletSol_const_zero_pos {α a b c x : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hx : x ∈ Set.Ioo a b) :
    0 < modifiedHelmholtzDirichletSol α a b (fun _ ↦ c) 0 0 x := by
  have hab : a < b := hx.1.trans hx.2
  rw [modifiedHelmholtzDirichletSol_const_zero c hα hab x]
  have he1 : Real.exp (-α * (x - a)) < 1 := exp_decay_lt_one hα hx.1
  have he2 : Real.exp (-α * (b - x)) < 1 := exp_decay_lt_one hα hx.2
  have hprod : Real.exp (-α * (x - a)) * Real.exp (-α * (b - x)) =
      Real.exp (-α * (b - a)) := by rw [← Real.exp_add]; ring_nf
  have hden : 0 < 1 + Real.exp (-α * (b - a)) := by positivity
  have hnum : Real.exp (-α * (x - a)) + Real.exp (-α * (b - x)) <
      1 + Real.exp (-α * (b - a)) := by
    have hpos := mul_pos (sub_pos.mpr he1) (sub_pos.mpr he2)
    nlinarith
  exact mul_pos hc (sub_pos.mpr ((div_lt_one hden).mpr hnum))

private lemma hasDerivAt_cos_two_pi (x : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (2 * Real.pi * t))
      (-2 * Real.pi * Real.sin (2 * Real.pi * x)) x := by
  have hlin : HasDerivAt (fun t ↦ 2 * Real.pi * t) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  convert hlin.cos using 1; ring

private lemma hasDerivAt_dcos_two_pi (x : ℝ) :
    HasDerivAt (fun t ↦ -2 * Real.pi * Real.sin (2 * Real.pi * t))
      (-(4 * Real.pi ^ 2) * Real.cos (2 * Real.pi * x)) x := by
  have hlin : HasDerivAt (fun t ↦ 2 * Real.pi * t) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  convert hlin.sin.const_mul (-2 * Real.pi) using 1; ring

private lemma continuousOn_cos_two_pi_source :
    ContinuousOn (fun t ↦ (1 + 4 * Real.pi ^ 2) * Real.cos (2 * Real.pi * t)) (Set.Icc 0 1) :=
  (continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn

private lemma derivWithin_cos_two_pi_endpoints :
    derivWithin (fun t ↦ Real.cos (2 * Real.pi * t)) (Set.Icc 0 1) 0 = 0 ∧
      derivWithin (fun t ↦ Real.cos (2 * Real.pi * t)) (Set.Icc 0 1) 1 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [(hasDerivAt_cos_two_pi 0).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (Set.left_mem_Icc.mpr zero_le_one))]; simp
  · rw [(hasDerivAt_cos_two_pi 1).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 1 (Set.right_mem_Icc.mpr zero_le_one))]; simp [Real.sin_two_pi]

/-- Oscillatory witness: `cos (2 * π * x)` solves `u - u'' = (1 + 4π²) cos(2πx)` on `[0, 1]`. -/
theorem isModifiedHelmholtzSolOn_cos_two_pi :
    IsModifiedHelmholtzSolOn 1 0 1
      (fun x ↦ (1 + 4 * Real.pi ^ 2) * Real.cos (2 * Real.pi * x))
      (fun x ↦ Real.cos (2 * Real.pi * x)) := by
  have hd1_eq : Set.EqOn (derivWithin (fun t ↦ Real.cos (2 * Real.pi * t)) (Set.Icc 0 1))
      (fun t ↦ -2 * Real.pi * Real.sin (2 * Real.pi * t)) (Set.Icc 0 1) :=
    fun x hx ↦ (hasDerivAt_cos_two_pi x).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)
  have hd2 : DifferentiableOn ℝ (fun t ↦ -2 * Real.pi * Real.sin (2 * Real.pi * t))
      (Set.Icc 0 1) :=
    fun x _ ↦ (hasDerivAt_dcos_two_pi x).differentiableAt.differentiableWithinAt
  refine ⟨fun x _ ↦ (hasDerivAt_cos_two_pi x).differentiableAt.differentiableWithinAt,
    hd2.congr hd1_eq, fun x hx ↦ ?_⟩
  rw [derivWithin_congr hd1_eq (hd1_eq hx),
    (hasDerivAt_dcos_two_pi x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
  ring

/-- `modifiedHelmholtzDirichletSol` for `(1 + 4π²) cos(2πx)` with data `1, 1` equals `cos(2πx)`. -/
theorem modifiedHelmholtzDirichletSol_cos_two_pi {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    modifiedHelmholtzDirichletSol 1 0 1
      (fun t ↦ (1 + 4 * Real.pi ^ 2) * Real.cos (2 * Real.pi * t)) 1 1 x =
      Real.cos (2 * Real.pi * x) :=
  (modifiedHelmholtzDirichletSol_unique zero_lt_one zero_lt_one continuousOn_cos_two_pi_source
    isModifiedHelmholtzSolOn_cos_two_pi (by simp) (by simp [Real.cos_two_pi]) x hx).symm

/-- `modifiedHelmholtzNeumannSol` for `(1 + 4π²) cos(2πx)` with data `0, 0` equals `cos(2πx)`. -/
theorem modifiedHelmholtzNeumannSol_cos_two_pi {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    modifiedHelmholtzNeumannSol 1 0 1
      (fun t ↦ (1 + 4 * Real.pi ^ 2) * Real.cos (2 * Real.pi * t)) 0 0 x =
      Real.cos (2 * Real.pi * x) :=
  (modifiedHelmholtzNeumannSol_unique zero_lt_one zero_lt_one continuousOn_cos_two_pi_source
    isModifiedHelmholtzSolOn_cos_two_pi derivWithin_cos_two_pi_endpoints.1
    derivWithin_cos_two_pi_endpoints.2 x hx).symm

/-- `modifiedHelmholtzPeriodicSol` for `(1 + 4π²) cos(2πx)` on `[0, 1]` equals `cos(2πx)`. -/
theorem modifiedHelmholtzPeriodicSol_cos_two_pi {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    modifiedHelmholtzPeriodicSol 1 0 1
      (fun t ↦ (1 + 4 * Real.pi ^ 2) * Real.cos (2 * Real.pi * t)) x =
      Real.cos (2 * Real.pi * x) :=
  (modifiedHelmholtzPeriodicSol_unique zero_lt_one zero_lt_one continuousOn_cos_two_pi_source
    isModifiedHelmholtzSolOn_cos_two_pi (by simp [Real.cos_two_pi])
    (derivWithin_cos_two_pi_endpoints.1.trans derivWithin_cos_two_pi_endpoints.2.symm) x hx).symm

/-- Sharpness at `α = 0`: `modifiedHelmholtzConv` fails to solve `IsModifiedHelmholtzSolOn` for
constant source `1` on `[0, 1]`, and `modifiedHelmholtzPeriodicSol` evaluates to `0 ≠ 1`. -/
theorem modifiedHelmholtz_sharpness_alpha_zero :
    ¬ IsModifiedHelmholtzSolOn 0 0 1 (fun _ ↦ 1) (modifiedHelmholtzConv 0 0 1 (fun _ ↦ 1)) ∧
      modifiedHelmholtzPeriodicSol 0 0 1 (fun _ ↦ 1) 0 ≠ 1 := by
  refine ⟨fun ⟨_, _, hpde⟩ ↦ ?_, ?_⟩
  · have h0 := hpde 0 (Set.left_mem_Icc.mpr zero_le_one); simp at h0
  · simp [modifiedHelmholtzPeriodicSol, modifiedHelmholtzGenSol_def,
      modifiedHelmholtzPeriodicA, modifiedHelmholtzPeriodicB]

/-- Degeneracy at `α = 0` for the cleared equation `-u'' = 0` on `Set.Icc a b` (`a < b`): every
constant function `u = fun _ ↦ c` is twice relatively differentiable on `Set.Icc a b`, solves
`-u'' = 0` on `Set.Icc a b`, satisfies both homogeneous Neumann and periodic boundary conditions,
and at `α = 0` the boundary-layer exponentials `{exp(-α(x - a)), exp(-α(b - x))}` collapse to
linearly dependent constants on `Set.Icc a b`. -/
theorem modifiedHelmholtz_cleared_alpha_zero_degeneracy {a b : ℝ} (hab : a < b) (c : ℝ) :
    let u : ℝ → ℝ := fun _ ↦ c
    DifferentiableOn ℝ u (Set.Icc a b) ∧
      DifferentiableOn ℝ (derivWithin u (Set.Icc a b)) (Set.Icc a b) ∧
      (∀ x ∈ Set.Icc a b, -derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b) x = 0) ∧
      (derivWithin u (Set.Icc a b) a = 0 ∧ derivWithin u (Set.Icc a b) b = 0) ∧
      (u a = u b ∧ derivWithin u (Set.Icc a b) a = derivWithin u (Set.Icc a b) b) ∧
      (∀ x ∈ Set.Icc a b,
        (1 : ℝ) * Real.exp (-0 * (x - a)) + (-1 : ℝ) * Real.exp (-0 * (b - x)) =
          (0 : ℝ) * Real.exp (-0 * (x - a)) + (0 : ℝ) * Real.exp (-0 * (b - x))) := by
  intro u
  have hdu : Set.EqOn (derivWithin u (Set.Icc a b)) (fun _ ↦ 0) (Set.Icc a b) :=
    fun x hx ↦ (hasDerivWithinAt_const x (Set.Icc a b) c).derivWithin (uniqueDiffOn_Icc hab x hx)
  have hda : derivWithin u (Set.Icc a b) a = 0 := hdu (Set.left_mem_Icc.mpr hab.le)
  have hdb : derivWithin u (Set.Icc a b) b = 0 := hdu (Set.right_mem_Icc.mpr hab.le)
  refine ⟨differentiableOn_const c, (differentiableOn_const 0).congr hdu, fun x hx ↦ ?_,
    ⟨hda, hdb⟩, ⟨rfl, hda.trans hdb.symm⟩, fun _ _ ↦ by simp⟩
  rw [derivWithin_congr hdu (hdu hx),
    (hasDerivWithinAt_const x (Set.Icc a b) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hab x hx),
    neg_zero]

/-- Sharpness at `a = b`: on `Set.Icc 0 0`, the Dirichlet solver fails `u(0) = 1`, homogeneous
amplitudes are non-unique, and no function satisfies `u'(0) = 1`. -/
theorem modifiedHelmholtz_sharpness_interval_singleton :
    modifiedHelmholtzDirichletSol 1 0 0 0 1 1 0 ≠ 1 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 0,
        (1 : ℝ) * Real.exp (-1 * (x - 0)) + (-1 : ℝ) * Real.exp (-1 * (0 - x)) =
          (0 : ℝ) * Real.exp (-1 * (x - 0)) + (0 : ℝ) * Real.exp (-1 * (0 - x))) ∧
      (∀ u : ℝ → ℝ, derivWithin u (Set.Icc 0 0) 0 ≠ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [modifiedHelmholtzDirichletSol, modifiedHelmholtzGenSol_def,
      modifiedHelmholtzDirichletA, modifiedHelmholtzDirichletB]
  · intro x hx
    rw [Set.Icc_self, Set.mem_singleton_iff] at hx
    subst hx; simp
  · intro u
    have heq : Set.EqOn u (fun _ ↦ u 0) {0} := fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]
    rw [Set.Icc_self, derivWithin_congr heq rfl]
    simp

/-- Sharpness at `α < 0`: at `α = -2` on `[0, 1]`, the constant-`1` forward sweep is negative at
`x = 1` and the symmetric convolution violates `L^∞` contraction at `x = 0`. -/
theorem modifiedHelmholtz_sharpness_alpha_neg :
    modifiedHelmholtzRight (-2) 0 (fun _ ↦ 1) 1 < 0 ∧
      1 < |modifiedHelmholtzConv (-2) 0 1 (fun _ ↦ 1) 0| := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h]; nlinarith
  refine ⟨?_, ?_⟩
  · rw [modifiedHelmholtzRight_const]; norm_num
  · rw [modifiedHelmholtzConv_const]
    simp only [sub_zero, mul_zero, Real.exp_zero, one_mul, neg_neg, mul_one]
    rw [abs_of_neg (by linarith)]; linarith

end WitnessesAndSharpness

end PaperLib.BoundaryElement
