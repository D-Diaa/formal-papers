/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.Dunkl.RootSystem
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dunkl Differential-Difference Operators, Gradients, and Laplacians

Directional Dunkl differential-difference operators `PaperLib.Dunkl.dunklDeriv` (with continuous
extension across root hyperplanes), Dunkl Laplacians `PaperLib.Dunkl.dunklLaplacian`, Dunkl
gradients `PaperLib.Dunkl.dunklGrad`, Weyl-group invariance predicates
`PaperLib.Dunkl.IsWeylInvariant`, chain rules, Weyl equivariance, basis-independence of
`dunklLaplacian`, and the Dunkl Laplacian formula for `C²` Weyl-invariant functions, proved under
standard Lean axioms.

## Main declarations

* Directional Dunkl operator, linearity, Weyl invariance, and `C²` differentiability:
  `PaperLib.Dunkl.dunklDeriv`, `PaperLib.Dunkl.dunklDeriv_def`,
  `PaperLib.Dunkl.dunklDeriv_eq_of_mem_regularSet`, `PaperLib.Dunkl.dunklDeriv_zero_param`,
  `PaperLib.Dunkl.dunklDeriv_zero`, `PaperLib.Dunkl.dunklDeriv_const`,
  `PaperLib.Dunkl.dunklDeriv_add`, `PaperLib.Dunkl.dunklDeriv_smul`,
  `PaperLib.Dunkl.dunklDeriv_sub`, `PaperLib.Dunkl.dunklDeriv_dir_zero`,
  `PaperLib.Dunkl.dunklDeriv_dir_add`, `PaperLib.Dunkl.dunklDeriv_dir_smul`,
  `PaperLib.Dunkl.dunklDeriv_continuousLinearMap`, `PaperLib.Dunkl.IsWeylInvariant`,
  `PaperLib.Dunkl.isWeylInvariant_def`, `PaperLib.Dunkl.isWeylInvariant_iff`,
  `PaperLib.Dunkl.IsWeylInvariant.map_reflection`, `PaperLib.Dunkl.IsWeylInvariant.comp`,
  `PaperLib.Dunkl.dunklDeriv_eq_lineDeriv_of_isWeylInvariant`,
  `PaperLib.Dunkl.dunklDeriv_comp_of_isWeylInvariant`,
  `PaperLib.Dunkl.dunklDeriv_comp_weylGroup`, `PaperLib.Dunkl.differentiable_dunklDeriv`.
* Dunkl Laplacian: `PaperLib.Dunkl.dunklLaplacian`, `PaperLib.Dunkl.dunklLaplacian_def`,
  `PaperLib.Dunkl.dunklLaplacian_zero_param`,
  `PaperLib.Dunkl.dunklLaplacian_eq_sum_orthonormalBasis`,
  `PaperLib.Dunkl.dunklLaplacian_comp_weylGroup`,
  `PaperLib.Dunkl.IsWeylInvariant.dunklLaplacian`,
  `PaperLib.Dunkl.dunklLaplacian_eq_of_isWeylInvariant`,
  `PaperLib.Dunkl.dunklLaplacian_eq_of_isWeylInvariant_of_mem_regularSet`,
  `PaperLib.Dunkl.dunklLaplacian_norm_sq`.
* Dunkl gradient: `PaperLib.Dunkl.dunklGrad`, `PaperLib.Dunkl.dunklGrad_def`,
  `PaperLib.Dunkl.dunklGrad_eq_of_mem_regularSet`, `PaperLib.Dunkl.inner_dunklGrad`,
  `PaperLib.Dunkl.dunklGrad_zero_param`, `PaperLib.Dunkl.dunklGrad_const`,
  `PaperLib.Dunkl.dunklGrad_zero`, `PaperLib.Dunkl.dunklGrad_add`,
  `PaperLib.Dunkl.dunklGrad_smul`, `PaperLib.Dunkl.dunklGrad_sub`,
  `PaperLib.Dunkl.dunklGrad_eq_gradient_of_isWeylInvariant`,
  `PaperLib.Dunkl.dunklGrad_comp_of_isWeylInvariant`, `PaperLib.Dunkl.dunklGrad_comp_weylGroup`.
* Rank-1 `A₁` evaluation: `PaperLib.Dunkl.dunklDeriv_typeA1_one_apply`,
  `PaperLib.Dunkl.dunklDeriv_typeA1_one_apply_of_ne_zero`,
  `PaperLib.Dunkl.dunklDeriv_typeA1_one_apply_zero`.

## References

* C. F. Dunkl, *Differential-difference operators associated to reflection groups*,
  Trans. Amer. Math. Soc. 311 (1989), no. 1, 167–183.
* M. F. E. de Jeu, *The Dunkl transform*, Invent. Math. 113 (1993), no. 1, 147–162.
* C. F. Dunkl and Y. Xu, *Orthogonal Polynomials of Several Variables*, 2nd ed.,
  Cambridge University Press, 2014.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Interval Laplacian

namespace PaperLib.Dunkl

section DirectionalOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma lineDeriv_smul_dir {c : ℝ} (hc : c ≠ 0) (f : E → ℝ) (x v : E) :
    lineDeriv ℝ f x (c • v) = c * lineDeriv ℝ f x v := by
  let g : ℝ → ℝ := fun s ↦ f (x + s • v)
  have hcurve : (fun t : ℝ ↦ f (x + t • (c • v))) = fun t : ℝ ↦ g (c * t) := by
    ext t; simp [g, smul_smul, mul_comm]
  change deriv (fun t : ℝ ↦ f (x + t • (c • v))) 0 = c * deriv g 0
  rw [hcurve]
  by_cases hd : DifferentiableAt ℝ g 0
  · have hder : HasDerivAt (fun t : ℝ ↦ g (c * t)) (c * deriv g 0) 0 := by
      have hmul : HasDerivAt (fun t : ℝ ↦ c * t) c 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
      have h1 : HasDerivAt g (deriv g 0) (c * 0) := by
        simpa only [mul_zero] using hd.hasDerivAt
      simpa only [Function.comp_def, mul_comm (deriv g 0) c] using h1.comp (0 : ℝ) hmul
    exact hder.deriv
  · have hnot : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ g (c * t)) 0 := by
      intro hc_diff
      have heq : g = (fun t : ℝ ↦ g (c * t)) ∘ (fun s : ℝ ↦ c⁻¹ * s) := by
        ext s; simp [hc]
      have hinv : DifferentiableAt ℝ (fun s : ℝ ↦ c⁻¹ * s) 0 :=
        differentiableAt_id.const_mul c⁻¹
      have hc' : DifferentiableAt ℝ (fun t : ℝ ↦ g (c * t)) (c⁻¹ * 0) := by
        simpa only [mul_zero] using hc_diff
      exact hd (heq ▸ hc'.comp 0 hinv)
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnot, mul_zero]

private lemma lineDeriv_neg_dir (f : E → ℝ) (x v : E) :
    lineDeriv ℝ f x (-v) = -lineDeriv ℝ f x v := by
  simpa using lineDeriv_smul_dir (c := -1) (by norm_num) f x v

private lemma lineDeriv_comp_linearIsometryEquiv (g : E ≃ₗᵢ[ℝ] E) (f : E → ℝ) (x v : E) :
    lineDeriv ℝ (fun y ↦ f (g y)) x v = lineDeriv ℝ f (g x) (g v) := by
  simp only [lineDeriv, map_add, map_smul]

private lemma deriv_zero_of_even {g : ℝ → ℝ} (hg : ∀ t : ℝ, g (-t) = g t) : deriv g 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ g 0
  · have h1 : HasDerivAt g (deriv g 0) (-0) := by
      simpa only [neg_zero] using hd.hasDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ g (-t)) (deriv g 0 * (-1)) 0 :=
      h1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have heq : (fun t : ℝ ↦ g (-t)) = g := funext hg
    rw [heq] at hcomp
    have hval := hcomp.deriv
    linarith
  · exact deriv_zero_of_not_differentiableAt hd

/-- The directional **Dunkl operator** `T_ξ f(x)` associated with a finite root system `R`,
multiplicity function `k : E → ℝ`, direction `ξ : E`, and scalar function `f : E → ℝ`, extended
continuously across each root hyperplane `⟪α, x⟫_ℝ = 0` by `(2 / ‖α‖^2) * lineDeriv ℝ f x α`. -/
@[expose] def dunklDeriv (R : RootSystem E) (k : E → ℝ) (ξ : E) (f : E → ℝ) (x : E) : ℝ :=
  lineDeriv ℝ f x ξ +
    ∑ α ∈ R.posRoots, k α * ⟪α, ξ⟫_ℝ *
      if ⟪α, x⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * lineDeriv ℝ f x α
      else (f x - f (reflection α x)) / ⟪α, x⟫_ℝ

/-- Definitional unfolding of `PaperLib.Dunkl.dunklDeriv`. -/
theorem dunklDeriv_def (R : RootSystem E) (k : E → ℝ) (ξ : E) (f : E → ℝ) (x : E) :
    dunklDeriv R k ξ f x =
      lineDeriv ℝ f x ξ +
        ∑ α ∈ R.posRoots, k α * ⟪α, ξ⟫_ℝ *
          if ⟪α, x⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * lineDeriv ℝ f x α
          else (f x - f (reflection α x)) / ⟪α, x⟫_ℝ := rfl

/-- On the regular locus `regularSet R`, `dunklDeriv` reduces to the reflection difference
quotients without hyperplane branching. -/
theorem dunklDeriv_eq_of_mem_regularSet {R : RootSystem E} (k : E → ℝ) (ξ : E) (f : E → ℝ)
    {x : E} (hx : x ∈ regularSet R) :
    dunklDeriv R k ξ f x =
      lineDeriv ℝ f x ξ +
        ∑ α ∈ R.posRoots, k α * ⟪α, ξ⟫_ℝ * ((f x - f (reflection α x)) / ⟪α, x⟫_ℝ) := by
  rw [dunklDeriv_def]
  congr 1
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [ite_eq_right ((mem_regularSet_iff R x).mp hx α hα)]

/-- At zero multiplicity `k = 0`, the Dunkl operator reduces to the directional derivative. -/
@[simp, grind =] theorem dunklDeriv_zero_param (R : RootSystem E) (ξ : E) (f : E → ℝ) (x : E) :
    dunklDeriv R 0 ξ f x = lineDeriv ℝ f x ξ := by
  simp [dunklDeriv_def]

/-- The directional Dunkl operator vanishes on the zero function. -/
@[simp, grind =] theorem dunklDeriv_zero (R : RootSystem E) (k : E → ℝ) (ξ : E) (x : E) :
    dunklDeriv R k ξ 0 x = 0 := by
  have h0 : ∀ v : E, lineDeriv ℝ (0 : E → ℝ) x v = 0 := fun v ↦ by
    rw [lineDeriv]; exact deriv_const 0 (0 : ℝ)
  simp [dunklDeriv_def, h0]

/-- The directional Dunkl operator vanishes on constant functions. -/
theorem dunklDeriv_const (R : RootSystem E) (k : E → ℝ) (ξ : E) (c : ℝ) (x : E) :
    dunklDeriv R k ξ (fun _ ↦ c) x = 0 := by
  have h0 : ∀ v : E, lineDeriv ℝ (fun _ : E ↦ c) x v = 0 := fun v ↦ by
    rw [lineDeriv]; exact deriv_const 0 c
  simp [dunklDeriv_def, h0]

/-- Additivity of `dunklDeriv` in the function argument at differentiable points. -/
theorem dunklDeriv_add (R : RootSystem E) (k : E → ℝ) (ξ : E) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dunklDeriv R k ξ (f + g) x = dunklDeriv R k ξ f x + dunklDeriv R k ξ g x := by
  simp only [dunklDeriv_def, Pi.add_apply]
  have hld : ∀ v : E, lineDeriv ℝ (f + g) x v = lineDeriv ℝ f x v + lineDeriv ℝ g x v := fun v ↦ by
    rw [(hf.add hg).lineDeriv_eq_fderiv, hf.lineDeriv_eq_fderiv, hg.lineDeriv_eq_fderiv,
      fderiv_add hf hg, add_apply]
  rw [hld ξ]
  have hsum : ∑ α ∈ R.posRoots,
      k α * ⟪α, ξ⟫_ℝ *
        (if ⟪α, x⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * lineDeriv ℝ (f + g) x α
        else (f x + g x - (f (reflection α x) + g (reflection α x))) / ⟪α, x⟫_ℝ) =
      ∑ α ∈ R.posRoots,
        k α * ⟪α, ξ⟫_ℝ *
          (if ⟪α, x⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * lineDeriv ℝ f x α
          else (f x - f (reflection α x)) / ⟪α, x⟫_ℝ) +
      ∑ α ∈ R.posRoots,
        k α * ⟪α, ξ⟫_ℝ *
          (if ⟪α, x⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * lineDeriv ℝ g x α
          else (g x - g (reflection α x)) / ⟪α, x⟫_ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases h0 : ⟪α, x⟫_ℝ = 0
    · simp only [h0, ↓reduceIte, hld α]; ring
    · simp only [h0, ↓reduceIte]; ring
  rw [hsum]
  ring

/-- Scalar homogeneity of `dunklDeriv` in the function argument at differentiable points. -/
theorem dunklDeriv_smul (R : RootSystem E) (k : E → ℝ) (ξ : E) (c : ℝ) {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    dunklDeriv R k ξ (c • f) x = c * dunklDeriv R k ξ f x := by
  have hld : ∀ v : E, lineDeriv ℝ (c • f) x v = c * lineDeriv ℝ f x v := fun v ↦ by
    rw [(hf.const_smul c).lineDeriv_eq_fderiv, hf.lineDeriv_eq_fderiv,
      fderiv_const_smul hf c, smul_apply, smul_eq_mul]
  rw [dunklDeriv_def, dunklDeriv_def, hld ξ, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases h0 : ⟪α, x⟫_ℝ = 0
  · simp only [h0, ↓reduceIte, hld α]; ring
  · simp only [h0, ↓reduceIte]; ring

/-- Subtraction rule for `dunklDeriv` in the function argument at differentiable points. -/
theorem dunklDeriv_sub (R : RootSystem E) (k : E → ℝ) (ξ : E) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dunklDeriv R k ξ (f - g) x = dunklDeriv R k ξ f x - dunklDeriv R k ξ g x := by
  have heq : f - g = f + (-1 : ℝ) • g := by ext y; simp [sub_eq_add_neg]
  rw [heq, dunklDeriv_add R k ξ hf (hg.const_smul (-1)), dunklDeriv_smul R k ξ (-1) hg]
  ring

/-- Vanishing of `dunklDeriv` in the zero direction. -/
@[simp, grind =] theorem dunklDeriv_dir_zero (R : RootSystem E) (k : E → ℝ) (f : E → ℝ) (x : E) :
    dunklDeriv R k 0 f x = 0 := by
  have h0 : lineDeriv ℝ f x 0 = 0 := by
    rw [lineDeriv]; simp only [smul_zero, add_zero]; exact deriv_const 0 (f x)
  simp [dunklDeriv_def, h0]

/-- Linearity of `dunklDeriv` in the direction `ξ` at differentiable points. -/
theorem dunklDeriv_dir_add (R : RootSystem E) (k : E → ℝ) (ξ η : E) {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    dunklDeriv R k (ξ + η) f x = dunklDeriv R k ξ f x + dunklDeriv R k η f x := by
  have hld : lineDeriv ℝ f x (ξ + η) = lineDeriv ℝ f x ξ + lineDeriv ℝ f x η := by
    rw [hf.lineDeriv_eq_fderiv, hf.lineDeriv_eq_fderiv, hf.lineDeriv_eq_fderiv, map_add]
  have hsum : ∑ α ∈ R.posRoots,
      k α * ⟪α, ξ + η⟫_ℝ *
        (if ⟪α, x⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * lineDeriv ℝ f x α
        else (f x - f (reflection α x)) / ⟪α, x⟫_ℝ) =
      ∑ α ∈ R.posRoots,
        k α * ⟪α, ξ⟫_ℝ *
          (if ⟪α, x⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * lineDeriv ℝ f x α
          else (f x - f (reflection α x)) / ⟪α, x⟫_ℝ) +
      ∑ α ∈ R.posRoots,
        k α * ⟪α, η⟫_ℝ *
          (if ⟪α, x⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * lineDeriv ℝ f x α
          else (f x - f (reflection α x)) / ⟪α, x⟫_ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [inner_add_right]
    ring
  rw [dunklDeriv_def, dunklDeriv_def, dunklDeriv_def, hld, hsum]
  ring

/-- Scalar homogeneity of `dunklDeriv` in the direction `ξ` at differentiable points. -/
theorem dunklDeriv_dir_smul (R : RootSystem E) (k : E → ℝ) (c : ℝ) (ξ : E) {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    dunklDeriv R k (c • ξ) f x = c * dunklDeriv R k ξ f x := by
  have hld : lineDeriv ℝ f x (c • ξ) = c * lineDeriv ℝ f x ξ := by
    rw [hf.lineDeriv_eq_fderiv, hf.lineDeriv_eq_fderiv, map_smul, smul_eq_mul]
  rw [dunklDeriv_def, dunklDeriv_def, hld, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [inner_smul_right]
  ring

/-- Evaluating `dunklDeriv` on a continuous linear functional `L : E →L[ℝ] ℝ` yields a constant
function on `E`, showing continuity across every root hyperplane. -/
theorem dunklDeriv_continuousLinearMap (R : RootSystem E) (k : E → ℝ) (ξ : E)
    (L : E →L[ℝ] ℝ) (x : E) :
    dunklDeriv R k ξ L x =
      L ξ + ∑ α ∈ R.posRoots, k α * ⟪α, ξ⟫_ℝ * ((2 / ‖α‖ ^ 2) * L α) := by
  rw [dunklDeriv_def, L.differentiableAt.lineDeriv_eq_fderiv, L.fderiv]
  congr 1
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hne : α ≠ 0 := R.ne_zero (R.mem_roots_of_mem_posRoots hα)
  by_cases h0 : ⟪α, x⟫_ℝ = 0
  · simp only [h0, ↓reduceIte, L.differentiableAt.lineDeriv_eq_fderiv, L.fderiv]
  · simp only [h0, ↓reduceIte]
    rw [reflection_apply, map_sub, map_smul, smul_eq_mul]
    have hx' : ⟪x, α⟫_ℝ ≠ 0 := by rwa [real_inner_comm]
    have hdiff : L x - (L x - 2 * ⟪x, α⟫_ℝ / ‖α‖ ^ 2 * L α) =
        2 * ⟪x, α⟫_ℝ / ‖α‖ ^ 2 * L α := by ring
    rw [hdiff, real_inner_comm α x]
    have hnorm : ‖α‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    field_simp [hx', hnorm]

/-- A function `f : E → ℝ` is **Weyl-group invariant** (`W(R)`-invariant) for `R` if
`f (g x) = f x` for all `g ∈ R.weylGroup` and `x ∈ E`. -/
@[expose] def IsWeylInvariant (R : RootSystem E) (f : E → ℝ) : Prop :=
  ∀ g ∈ R.weylGroup, ∀ x : E, f (g x) = f x

/-- Definitional unfolding of `PaperLib.Dunkl.IsWeylInvariant`. -/
theorem isWeylInvariant_def (R : RootSystem E) (f : E → ℝ) :
    IsWeylInvariant R f = ∀ g ∈ R.weylGroup, ∀ x : E, f (g x) = f x := rfl

/-- Characterization of `PaperLib.Dunkl.IsWeylInvariant`. -/
@[grind =] theorem isWeylInvariant_iff (R : RootSystem E) (f : E → ℝ) :
    IsWeylInvariant R f ↔ ∀ g ∈ R.weylGroup, ∀ x : E, f (g x) = f x := Iff.rfl

/-- A Weyl-invariant function is invariant under every root reflection `reflection α`. -/
theorem IsWeylInvariant.map_reflection {R : RootSystem E} {f : E → ℝ} (hf : IsWeylInvariant R f)
    {α : E} (hα : α ∈ R.roots) (x : E) : f (reflection α x) = f x :=
  hf (reflection α) (R.reflection_mem_weylGroup hα) x

/-- Post-composition preserves Weyl-group invariance. -/
theorem IsWeylInvariant.comp {R : RootSystem E} {f : E → ℝ} (hf : IsWeylInvariant R f)
    (Ψ : ℝ → ℝ) : IsWeylInvariant R (Ψ ∘ f) :=
  fun g hg x ↦ congr_arg Ψ (hf g hg x)

/-- For a Weyl-invariant function `u`, every reflection difference quotient vanishes everywhere
(including on root hyperplanes) and `dunklDeriv R k ξ u x` coincides with `lineDeriv ℝ u x ξ`. -/
theorem dunklDeriv_eq_lineDeriv_of_isWeylInvariant {R : RootSystem E} {u : E → ℝ}
    (hu : IsWeylInvariant R u) (k : E → ℝ) (ξ x : E) :
    dunklDeriv R k ξ u x = lineDeriv ℝ u x ξ := by
  rw [dunklDeriv_def]
  have hzero : ∑ α ∈ R.posRoots,
      k α * ⟪α, ξ⟫_ℝ *
        (if ⟪α, x⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * lineDeriv ℝ u x α
        else (u x - u (reflection α x)) / ⟪α, x⟫_ℝ) = 0 := by
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hα_roots : α ∈ R.roots := R.mem_roots_of_mem_posRoots hα
    by_cases h0 : ⟪α, x⟫_ℝ = 0
    · simp only [h0, ↓reduceIte]
      have heven : ∀ t : ℝ, u (x + (-t) • α) = u (x + t • α) := fun t ↦ by
        have hrefl : reflection α (x + t • α) = x + (-t) • α := by
          rw [map_add, map_smul, reflection_eq_self_of_inner_eq_zero h0, reflection_self,
            smul_neg, neg_smul]
        rw [← hrefl]
        exact hu.map_reflection hα_roots (x + t • α)
      have hld0 : lineDeriv ℝ u x α = 0 := deriv_zero_of_even heven
      rw [hld0, mul_zero, mul_zero]
    · simp only [h0, ↓reduceIte, hu.map_reflection hα_roots x, sub_self, zero_div, mul_zero]
  rw [hzero, add_zero]

/-- **Dunkl chain rule for Weyl-invariant functions**: if `Ψ : ℝ → ℝ` is differentiable at `u x`
and `u : E → ℝ` is differentiable at `x` and Weyl-invariant, then
`dunklDeriv R k ξ (Ψ ∘ u) x = deriv Ψ (u x) * dunklDeriv R k ξ u x`. -/
theorem dunklDeriv_comp_of_isWeylInvariant {R : RootSystem E} {Ψ : ℝ → ℝ} {u : E → ℝ} {x : E}
    (hΨ : DifferentiableAt ℝ Ψ (u x)) (hu_diff : DifferentiableAt ℝ u x)
    (hu_inv : IsWeylInvariant R u) (k : E → ℝ) (ξ : E) :
    dunklDeriv R k ξ (Ψ ∘ u) x = deriv Ψ (u x) * dunklDeriv R k ξ u x := by
  rw [dunklDeriv_eq_lineDeriv_of_isWeylInvariant (hu_inv.comp Ψ),
    dunklDeriv_eq_lineDeriv_of_isWeylInvariant hu_inv,
    (hΨ.comp x hu_diff).lineDeriv_eq_fderiv, hu_diff.lineDeriv_eq_fderiv,
    fderiv_comp x hΨ hu_diff, ContinuousLinearMap.comp_apply,
    hΨ.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, mul_comm]

/-- **Weyl equivariance of `dunklDeriv`**: for any Weyl-invariant multiplicity function
`hk : R.IsMultiplicity k` and `g ∈ R.weylGroup`,
`dunklDeriv R k ξ (fun y ↦ f (g y)) x = dunklDeriv R k (g ξ) f (g x)`. -/
theorem dunklDeriv_comp_weylGroup {R : RootSystem E} {k : E → ℝ} (hk : R.IsMultiplicity k)
    {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ R.weylGroup) (ξ : E) (f : E → ℝ) (x : E) :
    dunklDeriv R k ξ (fun y ↦ f (g y)) x = dunklDeriv R k (g ξ) f (g x) := by
  classical
  rw [dunklDeriv_def, dunklDeriv_def, lineDeriv_comp_linearIsometryEquiv]
  congr 1
  refine Finset.sum_bij
    (fun α _ ↦ if g α ∈ R.posRoots then g α else -(g α))
    (fun α hα ↦ ?_) (fun α₁ h₁ α₂ h₂ h_eq ↦ ?_) (fun β hβ ↦ ?_) (fun α hα ↦ ?_)
  · have hga : g α ∈ R.roots := R.weylGroup_mem_roots hg (R.mem_roots_of_mem_posRoots hα)
    split_ifs with hp
    · exact hp
    · exact ((R.mem_roots_iff_mem_posRoots_or_neg).mp hga).resolve_left hp
  · have h1r : α₁ ∈ R.roots := R.mem_roots_of_mem_posRoots h₁
    have h2r : α₂ ∈ R.roots := R.mem_roots_of_mem_posRoots h₂
    split_ifs at h_eq with hp₁ hp₂
    · exact g.injective h_eq
    · have : α₁ = -α₂ := g.injective (by simpa [map_neg] using h_eq)
      subst this
      exact absurd h₁ (R.neg_not_mem_posRoots h₂)
    · have : -α₁ = α₂ := g.injective (by simpa [map_neg] using h_eq)
      subst this
      exact absurd h₂ (R.neg_not_mem_posRoots h₁)
    · exact g.injective (neg_injective h_eq)
  · have hbr : g.symm β ∈ R.roots :=
      R.weylGroup_mem_roots (inv_mem hg) (R.mem_roots_of_mem_posRoots hβ)
    rcases (R.mem_roots_iff_mem_posRoots_or_neg).mp hbr with hbp | hbn
    · refine ⟨g.symm β, hbp, ?_⟩
      simp only [LinearIsometryEquiv.apply_symm_apply, hβ, ↓reduceIte]
    · refine ⟨-(g.symm β), hbn, ?_⟩
      simp only [map_neg, LinearIsometryEquiv.apply_symm_apply]
      rw [ite_eq_right (R.neg_not_mem_posRoots hβ), neg_neg]
  · have hα_roots : α ∈ R.roots := R.mem_roots_of_mem_posRoots hα
    have hga_roots : g α ∈ R.roots := R.weylGroup_mem_roots hg hα_roots
    by_cases hp : g α ∈ R.posRoots
    · rw [ite_eq_left hp]
      have hk_eq : k (g α) = k α := hk.map_weylGroup hg hα_roots
      have hinner_ξ : ⟪g α, g ξ⟫_ℝ = ⟪α, ξ⟫_ℝ := g.inner_map_map α ξ
      have hinner_x : ⟪g α, g x⟫_ℝ = ⟪α, x⟫_ℝ := g.inner_map_map α x
      have hnorm : ‖g α‖ = ‖α‖ := g.norm_map α
      have hrefl : reflection (g α) (g x) = g (reflection α x) := reflection_conj g α x
      rw [hk_eq, hinner_ξ, hinner_x, hnorm, hrefl]
      by_cases hx0 : ⟪α, x⟫_ℝ = 0
      · rw [ite_eq_left hx0, ite_eq_left hx0, lineDeriv_comp_linearIsometryEquiv]
      · rw [ite_eq_right hx0, ite_eq_right hx0]
    · rw [ite_eq_right hp]
      have hk_eq : k (-(g α)) = k α := by
        rw [hk.map_neg hga_roots, hk.map_weylGroup hg hα_roots]
      have hinner_ξ : ⟪-(g α), g ξ⟫_ℝ = -⟪α, ξ⟫_ℝ := by
        rw [inner_neg_left, g.inner_map_map]
      have hinner_x : ⟪-(g α), g x⟫_ℝ = -⟪α, x⟫_ℝ := by
        rw [inner_neg_left, g.inner_map_map]
      have hnorm : ‖-(g α)‖ = ‖α‖ := by rw [norm_neg, g.norm_map]
      have hrefl : reflection (-(g α)) (g x) = g (reflection α x) := by
        rw [reflection_neg, reflection_conj]
      rw [hk_eq, hinner_ξ, hinner_x, hnorm, hrefl]
      by_cases hx0 : ⟪α, x⟫_ℝ = 0
      · have hx0' : -⟪α, x⟫_ℝ = 0 := by simp [hx0]
        rw [ite_eq_left hx0, ite_eq_left hx0', lineDeriv_neg_dir,
          lineDeriv_comp_linearIsometryEquiv]
        ring
      · have hx0' : -⟪α, x⟫_ℝ ≠ 0 := neg_ne_zero.mpr hx0
        rw [ite_eq_right hx0, ite_eq_right hx0']
        ring

private lemma diffQuot_eq_integral {α : E} (hα : α ≠ 0) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (y : E) :
    (if ⟪α, y⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * lineDeriv ℝ f y α
    else (f y - f (reflection α y)) / ⟪α, y⟫_ℝ) =
      (1 / ‖α‖ ^ 2) *
        ∫ s in (-1 : ℝ)..1,
          fderiv ℝ f (y + (s - 1) • ((⟪α, y⟫_ℝ / ‖α‖ ^ 2) • α)) α := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hnorm_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
  have hnorm_ne : ‖α‖ ^ 2 ≠ 0 := hnorm_pos.ne'
  by_cases h0 : ⟪α, y⟫_ℝ = 0
  · simp only [h0, ↓reduceIte, zero_div, zero_smul, smul_zero, add_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul]
    rw [(hf1 y).lineDeriv_eq_fderiv]
    ring
  · simp only [h0, ↓reduceIte]
    let v : E := (⟪α, y⟫_ℝ / ‖α‖ ^ 2) • α
    let p : ℝ → E := fun s ↦ y + (s - 1) • v
    have hp_deriv : ∀ s : ℝ, HasDerivAt p v s := fun s ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 s :=
        (hasDerivAt_id s).sub_const 1
      have h2 : HasDerivAt (fun t : ℝ ↦ (t - 1) • v) ((1 : ℝ) • v) s := h1.smul_const v
      simpa only [one_smul, add_comm] using h2.const_add y
    have hcomp_deriv : ∀ s ∈ [[(-1 : ℝ), 1]],
        HasDerivAt (fun t : ℝ ↦ f (p t)) ((⟪α, y⟫_ℝ / ‖α‖ ^ 2) * fderiv ℝ f (p s) α) s := by
      intro s _
      have hfd := ((hf1 (p s)).hasFDerivAt.comp_hasDerivAt s (hp_deriv s))
      change HasDerivAt (f ∘ p) _ s
      convert hfd using 1
      dsimp only [v]
      rw [map_smul, smul_eq_mul]
    have hcont_fd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by decide)
    have hp_cont : Continuous p := continuous_const.add ((continuous_id.sub continuous_const).smul
      continuous_const)
    have hcont_integrand : Continuous (fun s : ℝ ↦ fderiv ℝ f (p s) α) :=
      (hcont_fd.comp hp_cont).clm_apply continuous_const
    have hint : IntervalIntegrable (fun s : ℝ ↦ (⟪α, y⟫_ℝ / ‖α‖ ^ 2) * fderiv ℝ f (p s) α)
        MeasureTheory.volume (-1) 1 :=
      (continuous_const.mul hcont_integrand).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hint
    rw [intervalIntegral.integral_const_mul] at hftc
    have hp1 : p 1 = y := by simp [p]
    have hpm1 : p (-1) = reflection α y := by
      simp only [p, v, reflection_apply, sub_eq_add_neg, smul_smul]
      rw [real_inner_comm y α]
      congr 1
      rw [← neg_smul]
      congr 1
      ring
    rw [hp1, hpm1] at hftc
    have hmul : (⟪α, y⟫_ℝ / ‖α‖ ^ 2) *
        ∫ s in (-1 : ℝ)..1, fderiv ℝ f (y + (s - 1) • ((⟪α, y⟫_ℝ / ‖α‖ ^ 2) • α)) α =
        f y - f (reflection α y) := hftc
    have hdiv := congr_arg (· / ⟪α, y⟫_ℝ) hmul
    rw [← hdiv]
    field_simp [h0, hnorm_ne]

/-- If `f` is `C²` (`ContDiff ℝ 2 f`), then `dunklDeriv R k ξ f` is everywhere differentiable on
`E` (including on root hyperplanes). -/
theorem differentiable_dunklDeriv (R : RootSystem E) (k : E → ℝ) (ξ : E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) : Differentiable ℝ (dunklDeriv R k ξ f) := by
  intro x
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv (n := 1)).mp hf |>.2.2
  have hld_diff : DifferentiableAt ℝ (fun y ↦ lineDeriv ℝ f y ξ) x := by
    have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
    have heq : (fun y ↦ lineDeriv ℝ f y ξ) = fun y ↦ fderiv ℝ f y ξ := by
      ext y; exact (hf1 y).lineDeriv_eq_fderiv
    rw [heq]
    exact (hfd_c1.differentiable (by decide) x).clm_apply (differentiableAt_const ξ)
  have hsum_diff : DifferentiableAt ℝ
      (fun y ↦ ∑ α ∈ R.posRoots, k α * ⟪α, ξ⟫_ℝ *
        if ⟪α, y⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * lineDeriv ℝ f y α
        else (f y - f (reflection α y)) / ⟪α, y⟫_ℝ) x := by
    refine DifferentiableAt.fun_sum fun α hα ↦ ?_
    refine DifferentiableAt.const_mul ?_ _
    have hα_ne : α ≠ 0 := R.ne_zero (R.mem_roots_of_mem_posRoots hα)
    have heq : (fun y ↦ if ⟪α, y⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * lineDeriv ℝ f y α
        else (f y - f (reflection α y)) / ⟪α, y⟫_ℝ) =
        fun y ↦ (1 / ‖α‖ ^ 2) *
          ∫ s in (-1 : ℝ)..1,
            fderiv ℝ f (y + (s - 1) • ((⟪α, y⟫_ℝ / ‖α‖ ^ 2) • α)) α := by
      ext y; exact diffQuot_eq_integral hα_ne hf y
    rw [heq]
    refine DifferentiableAt.const_mul ?_ _
    let p : E × ℝ → E := fun q ↦ q.1 + (q.2 - 1) • ((⟪α, q.1⟫_ℝ / ‖α‖ ^ 2) • α)
    have hp_smooth : ContDiff ℝ 1 p := by
      have hp1 : ContDiff ℝ 1 (fun q : E × ℝ ↦ q.1) := contDiff_fst
      have hp2 : ContDiff ℝ 1 (fun q : E × ℝ ↦ q.2 - 1) := contDiff_snd.sub contDiff_const
      have hinner : ContDiff ℝ 1 (fun q : E × ℝ ↦ ⟪α, q.1⟫_ℝ / ‖α‖ ^ 2) :=
        ((innerSL ℝ α).contDiff.comp contDiff_fst).div_const _
      exact hp1.add (hp2.smul (hinner.smul contDiff_const))
    let F : E × ℝ → ℝ := fun q ↦ fderiv ℝ f (p q) α
    have hF_c1 : ContDiff ℝ 1 F :=
      ((ContinuousLinearMap.apply ℝ ℝ α).contDiff).comp (hfd_c1.comp hp_smooth)
    have hint := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
      (μ := MeasureTheory.volume) (f := fun y s ↦ F (y, s)) (x₀ := x)
      (u := (univ : Set E)) univ_mem (a := (-1 : ℝ)) (b := 1) hF_c1.contDiffOn
    exact hint.differentiableAt
  have hdiff_add : DifferentiableAt ℝ
      ((fun y ↦ lineDeriv ℝ f y ξ) + fun y ↦
        ∑ α ∈ R.posRoots, k α * ⟪α, ξ⟫_ℝ *
          if ⟪α, y⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * lineDeriv ℝ f y α
          else (f y - f (reflection α y)) / ⟪α, y⟫_ℝ) x :=
    hld_diff.add hsum_diff
  change DifferentiableAt ℝ _ x at hdiff_add
  exact hdiff_add

end DirectionalOperator

section Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma laplacian_eq_sum_fderiv_std {f : E → ℝ} {x : E}
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Δ f x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ f y (stdOrthonormalBasis ℝ E i)) x
      (stdOrthonormalBasis ℝ E i) := by
  change (tensorIteratedFDerivTwo ℝ f x) (InnerProductSpace.canonicalCovariantTensor E) = _
  rw [InnerProductSpace.canonicalCovariantTensor, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tensorIteratedFDerivTwo, TensorProduct.lift.tmul, bilinearIteratedFDerivTwo,
    ContinuousLinearMap.toLinearMap₁₂_apply]
  have heq : fderiv ℝ (fun y ↦ fderiv ℝ f y (stdOrthonormalBasis ℝ E i)) x =
      (fderiv ℝ (fderiv ℝ f) x).flip (stdOrthonormalBasis ℝ E i) := by
    have h := fderiv_clm_apply (c := fderiv ℝ f) (u := fun _ : E ↦ stdOrthonormalBasis ℝ E i)
      hf2 (differentiableAt_const _)
    have hconst : fderiv ℝ (fun _ : E ↦ stdOrthonormalBasis ℝ E i) x = 0 := fderiv_const_apply _
    rw [hconst, ContinuousLinearMap.comp_zero, zero_add] at h
    exact h
  rw [heq, ContinuousLinearMap.flip_apply]
  rfl

omit [FiniteDimensional ℝ E] in
private lemma trace_bilinear_orthonormalBasis {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ E) (b₂ : OrthonormalBasis ι₂ ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    ∑ i, B (b₁ i) (b₁ i) = ∑ j, B (b₂ j) (b₂ j) := by
  calc ∑ i, B (b₁ i) (b₁ i)
      = ∑ i, B (b₁ i) (∑ j, ⟪b₂ j, b₁ i⟫_ℝ • b₂ j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [b₂.sum_repr' (b₁ i)]
    _ = ∑ i, ∑ j, ⟪b₁ i, b₂ j⟫_ℝ * B (b₁ i) (b₂ j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [map_sum, map_smul, smul_eq_mul, real_inner_comm]
    _ = ∑ j, ∑ i, ⟪b₁ i, b₂ j⟫_ℝ * B (b₁ i) (b₂ j) := Finset.sum_comm
    _ = ∑ j, B (∑ i, ⟪b₁ i, b₂ j⟫_ℝ • b₁ i) (b₂ j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    _ = ∑ j, B (b₂ j) (b₂ j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [b₁.sum_repr' (b₂ j)]

/-- The **Dunkl Laplacian** `Δ_k f(x) = ∑_i T_{e_i}^2 f(x)` summed over the standard orthonormal
basis of `E`. -/
@[expose] def dunklLaplacian (R : RootSystem E) (k : E → ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i, dunklDeriv R k (stdOrthonormalBasis ℝ E i) (dunklDeriv R k (stdOrthonormalBasis ℝ E i) f) x

/-- Definitional unfolding of `PaperLib.Dunkl.dunklLaplacian`. -/
theorem dunklLaplacian_def (R : RootSystem E) (k : E → ℝ) (f : E → ℝ) (x : E) :
    dunklLaplacian R k f x =
      ∑ i, dunklDeriv R k (stdOrthonormalBasis ℝ E i)
        (dunklDeriv R k (stdOrthonormalBasis ℝ E i) f) x := rfl

/-- At zero multiplicity `k = 0` and for `C²` functions `f`, the Dunkl Laplacian reduces to the
classical Euclidean Laplacian `Δ f x`. -/
theorem dunklLaplacian_zero_param (R : RootSystem E) {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    dunklLaplacian R 0 f x = Δ f x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2.differentiable (by decide)).differentiableAt
  rw [dunklLaplacian_def, laplacian_eq_sum_fderiv_std hf2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : dunklDeriv R 0 (stdOrthonormalBasis ℝ E i) f =
      fun y ↦ fderiv ℝ f y (stdOrthonormalBasis ℝ E i) := by
    ext y
    rw [dunklDeriv_zero_param, (hf1 y).lineDeriv_eq_fderiv]
  rw [dunklDeriv_zero_param, hfun]
  have hdiff_i : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (stdOrthonormalBasis ℝ E i)) x :=
    hf2.clm_apply (differentiableAt_const _)
  exact hdiff_i.lineDeriv_eq_fderiv

/-- **Orthonormal-basis independence of the Dunkl Laplacian**: for any `C²` function `f` and any
finite orthonormal basis `v` of `E`, `dunklLaplacian R k f x = ∑ i, T_{v_i}^2 f(x)`. -/
theorem dunklLaplacian_eq_sum_orthonormalBasis (R : RootSystem E) (k : E → ℝ)
    {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    dunklLaplacian R k f x =
      ∑ i, dunklDeriv R k (v i) (dunklDeriv R k (v i) f) x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hdiff : ∀ η : E, DifferentiableAt ℝ (dunklDeriv R k η f) x :=
    fun η ↦ differentiable_dunklDeriv R k η hf x
  have hfn_add : ∀ η₁ η₂ : E,
      dunklDeriv R k (η₁ + η₂) f = dunklDeriv R k η₁ f + dunklDeriv R k η₂ f :=
    fun η₁ η₂ ↦ funext fun y ↦ dunklDeriv_dir_add R k η₁ η₂ (hf1 y)
  have hfn_smul : ∀ (c : ℝ) (η : E),
      dunklDeriv R k (c • η) f = c • dunklDeriv R k η f :=
    fun c η ↦ funext fun y ↦ dunklDeriv_dir_smul R k c η (hf1 y)
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun ξ ↦
        { toFun := fun η ↦ dunklDeriv R k ξ (dunklDeriv R k η f) x
          map_add' := fun η₁ η₂ ↦ by
            rw [hfn_add, dunklDeriv_add R k ξ (hdiff η₁) (hdiff η₂)]
          map_smul' := fun c η ↦ by
            rw [hfn_smul, dunklDeriv_smul R k ξ c (hdiff η), RingHom.id_apply, smul_eq_mul] }
      map_add' := fun ξ₁ ξ₂ ↦ by
        ext η
        exact dunklDeriv_dir_add R k ξ₁ ξ₂ (hdiff η)
      map_smul' := fun c ξ ↦ by
        ext η
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
        exact dunklDeriv_dir_smul R k c ξ (hdiff η) }
  exact trace_bilinear_orthonormalBasis (stdOrthonormalBasis ℝ E) v B

/-- **Weyl equivariance of `dunklLaplacian`**: for a Weyl-invariant multiplicity function
`hk : R.IsMultiplicity k`, `g ∈ R.weylGroup`, and `C²` function `f`,
`dunklLaplacian R k (fun y ↦ f (g y)) x = dunklLaplacian R k f (g x)`. -/
theorem dunklLaplacian_comp_weylGroup {R : RootSystem E} {k : E → ℝ} (hk : R.IsMultiplicity k)
    {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ R.weylGroup) {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    dunklLaplacian R k (fun y ↦ f (g y)) x = dunklLaplacian R k f (g x) := by
  let v := (stdOrthonormalBasis ℝ E).map g
  rw [dunklLaplacian_eq_sum_orthonormalBasis R k v hf (g x), dunklLaplacian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv : v i = g (stdOrthonormalBasis ℝ E i) := by simp [v]
  rw [hv]
  have hinner : dunklDeriv R k (stdOrthonormalBasis ℝ E i) (fun y ↦ f (g y)) =
      fun y ↦ dunklDeriv R k (g (stdOrthonormalBasis ℝ E i)) f (g y) := by
    ext y
    exact dunklDeriv_comp_weylGroup hk hg (stdOrthonormalBasis ℝ E i) f y
  rw [hinner]
  exact dunklDeriv_comp_weylGroup hk hg (stdOrthonormalBasis ℝ E i)
    (dunklDeriv R k (g (stdOrthonormalBasis ℝ E i)) f) x

/-- For a Weyl-invariant multiplicity function `hk : R.IsMultiplicity k` and `C²` Weyl-invariant
function `u`, `dunklLaplacian R k u` is itself Weyl-invariant. -/
theorem IsWeylInvariant.dunklLaplacian {R : RootSystem E} {k : E → ℝ} (hk : R.IsMultiplicity k)
    {u : E → ℝ} (hu_diff : ContDiff ℝ 2 u) (hu : IsWeylInvariant R u) :
    IsWeylInvariant R (Dunkl.dunklLaplacian R k u) := by
  intro g hg x
  have hu_comp : (fun y ↦ u (g y)) = u := funext (hu g hg)
  calc Dunkl.dunklLaplacian R k u (g x)
      = Dunkl.dunklLaplacian R k (fun y ↦ u (g y)) x :=
          (dunklLaplacian_comp_weylGroup hk hg hu_diff x).symm
    _ = Dunkl.dunklLaplacian R k u x := by rw [hu_comp]

/-- **Dunkl Laplacian of a `C²` Weyl-invariant function** (global formula on all of `E`, including
root hyperplanes): for a Weyl-invariant `C²` function `u`,
`Δ_k u(x) = Δ u(x) + 2 ∑_{α ∈ R₊} k(α) D²u(x)(α, α)/‖α‖²` (on `⟪α, x⟫ = 0`) or
`⟪∇ u(x), α⟫ / ⟪α, x⟫` (on `⟪α, x⟫ ≠ 0`). -/
theorem dunklLaplacian_eq_of_isWeylInvariant (R : RootSystem E) (k : E → ℝ)
    {u : E → ℝ} (hu_diff : ContDiff ℝ 2 u) (hu : IsWeylInvariant R u) (x : E) :
    dunklLaplacian R k u x =
      Δ u x +
        2 * ∑ α ∈ R.posRoots, k α *
          if ⟪α, x⟫_ℝ = 0 then fderiv ℝ (fderiv ℝ u) x α α / ‖α‖ ^ 2
          else ⟪gradient u x, α⟫_ℝ / ⟪α, x⟫_ℝ := by
  have hu1 : Differentiable ℝ u := hu_diff.differentiable (by decide)
  have hu2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (((contDiff_succ_iff_fderiv (n := 1)).mp hu_diff).2.2.differentiable
      (by decide)).differentiableAt
  let b := stdOrthonormalBasis ℝ E
  have hfun : ∀ i, dunklDeriv R k (b i) u = fun y ↦ fderiv ℝ u y (b i) := fun i ↦ by
    ext y
    rw [dunklDeriv_eq_lineDeriv_of_isWeylInvariant hu k (b i) y, (hu1 y).lineDeriv_eq_fderiv]
  have hld_i : ∀ i v, lineDeriv ℝ (fun y ↦ fderiv ℝ u y (b i)) x v =
      fderiv ℝ (fderiv ℝ u) x v (b i) := fun i v ↦ by
    have hdiff_i : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (b i)) x :=
      hu2.clm_apply (differentiableAt_const _)
    rw [hdiff_i.lineDeriv_eq_fderiv]
    have h := fderiv_clm_apply (c := fderiv ℝ u) (u := fun _ : E ↦ b i)
      hu2 (differentiableAt_const _)
    have hconst : fderiv ℝ (fun _ : E ↦ b i) x = 0 := fderiv_const_apply _
    rw [hconst, ContinuousLinearMap.comp_zero, zero_add] at h
    rw [h, ContinuousLinearMap.flip_apply]
  rw [dunklLaplacian_def]
  have hexpand : ∑ i, dunklDeriv R k (b i) (dunklDeriv R k (b i) u) x =
      ∑ i, fderiv ℝ (fderiv ℝ u) x (b i) (b i) +
        ∑ α ∈ R.posRoots, k α * ∑ i, ⟪α, b i⟫_ℝ *
          if ⟪α, x⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * fderiv ℝ (fderiv ℝ u) x α (b i)
          else (fderiv ℝ u x (b i) - fderiv ℝ u (reflection α x) (b i)) / ⟪α, x⟫_ℝ := by
    have hterm : ∀ i, dunklDeriv R k (b i) (dunklDeriv R k (b i) u) x =
        fderiv ℝ (fderiv ℝ u) x (b i) (b i) +
          ∑ α ∈ R.posRoots, k α * ⟪α, b i⟫_ℝ *
            if ⟪α, x⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * fderiv ℝ (fderiv ℝ u) x α (b i)
            else (fderiv ℝ u x (b i) - fderiv ℝ u (reflection α x) (b i)) / ⟪α, x⟫_ℝ := by
      intro i
      rw [hfun i, dunklDeriv_def, hld_i i (b i)]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [hld_i i α]
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hexpand]
  have hlap : ∑ i, fderiv ℝ (fderiv ℝ u) x (b i) (b i) = Δ u x := by
    rw [laplacian_eq_sum_fderiv_std hu2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiff_i : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (b i)) x :=
      hu2.clm_apply (differentiableAt_const _)
    rw [← hdiff_i.lineDeriv_eq_fderiv]
    exact (hld_i i (b i)).symm
  rw [hlap, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα_roots : α ∈ R.roots := R.mem_roots_of_mem_posRoots hα
  have hα_ne : α ≠ 0 := R.ne_zero hα_roots
  by_cases h0 : ⟪α, x⟫_ℝ = 0
  · simp only [h0, ↓reduceIte]
    have hsum_i : ∑ i, ⟪α, b i⟫_ℝ * ((2 / ‖α‖ ^ 2) * fderiv ℝ (fderiv ℝ u) x α (b i)) =
        (2 / ‖α‖ ^ 2) * fderiv ℝ (fderiv ℝ u) x α (∑ i, ⟪α, b i⟫_ℝ • b i) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      ring
    have hrepr : ∑ i, ⟪α, b i⟫_ℝ • b i = α := by
      simpa only [real_inner_comm] using b.sum_repr' α
    rw [hsum_i, hrepr]
    ring
  · simp only [h0, ↓reduceIte]
    have hinv_eq : u ∘ (reflection α : E → E) = u := funext (hu.map_reflection hα_roots)
    let Rα : E →L[ℝ] E := (reflection α).toLinearIsometry.toContinuousLinearMap
    have hRα_eq : (Rα : E → E) = reflection α := rfl
    have hrefl_diff : DifferentiableAt ℝ (reflection α : E → E) x := Rα.differentiableAt
    have hcomp_fderiv : fderiv ℝ u (reflection α x) ∘L Rα = fderiv ℝ u x := by
      have h1 := fderiv_comp x (hu1 (reflection α x)) hrefl_diff
      have hfd_Rα : fderiv ℝ (reflection α : E → E) x = Rα := Rα.fderiv
      rw [hfd_Rα] at h1
      change fderiv ℝ (u ∘ (reflection α : E → E)) x = _ at h1
      rw [hinv_eq] at h1
      exact h1.symm
    have hgrad_α : ⟪gradient u x, α⟫_ℝ = fderiv ℝ u x α := by
      have hd := congr_arg (fun L : E →L[ℝ] ℝ ↦ L α)
        (toDual_gradient (𝕜 := ℝ) (f := u) (x := x))
      simpa only [InnerProductSpace.toDual_apply_apply] using hd
    have hdiff_i : ∀ i, fderiv ℝ u x (b i) - fderiv ℝ u (reflection α x) (b i) =
        (2 * ⟪α, b i⟫_ℝ / ‖α‖ ^ 2) * ⟪gradient u x, α⟫_ℝ := fun i ↦ by
      have h1 := congr_arg (fun L : E →L[ℝ] ℝ ↦ L (reflection α (b i))) hcomp_fderiv
      simp only [ContinuousLinearMap.comp_apply, hRα_eq, reflection_reflection] at h1
      rw [h1, reflection_apply, map_sub, map_smul, smul_eq_mul, real_inner_comm (b i) α, hgrad_α]
      ring
    have hsum_i : ∑ i, ⟪α, b i⟫_ℝ *
        ((fderiv ℝ u x (b i) - fderiv ℝ u (reflection α x) (b i)) / ⟪α, x⟫_ℝ) =
        (2 * ⟪gradient u x, α⟫_ℝ / (‖α‖ ^ 2 * ⟪α, x⟫_ℝ)) * ∑ i, ⟪α, b i⟫_ℝ * ⟪b i, α⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdiff_i i, real_inner_comm (b i) α]
      ring
    have hnorm_sq : ∑ i, ⟪α, b i⟫_ℝ * ⟪b i, α⟫_ℝ = ‖α‖ ^ 2 := by
      rw [b.sum_inner_mul_inner α α, real_inner_self_eq_norm_sq]
    have hnorm_ne : ‖α‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hα_ne)
    rw [hsum_i, hnorm_sq]
    field_simp [hnorm_ne, h0]

/-- **Dunkl Laplacian of a `C²` Weyl-invariant function on the regular locus**:
away from root hyperplanes (`x ∈ regularSet R`),
`Δ_k u(x) = Δ u(x) + 2 ∑_{α ∈ R₊} k(α) ⟪∇ u(x), α⟫ / ⟪α, x⟫`. -/
theorem dunklLaplacian_eq_of_isWeylInvariant_of_mem_regularSet (R : RootSystem E) (k : E → ℝ)
    {u : E → ℝ} (hu_diff : ContDiff ℝ 2 u) (hu : IsWeylInvariant R u)
    {x : E} (hx : x ∈ regularSet R) :
    dunklLaplacian R k u x =
      Δ u x + 2 * ∑ α ∈ R.posRoots, k α * (⟪gradient u x, α⟫_ℝ / ⟪α, x⟫_ℝ) := by
  rw [dunklLaplacian_eq_of_isWeylInvariant R k hu_diff hu x]
  congr 2
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [ite_eq_right ((mem_regularSet_iff R x).mp hx α hα)]

/-- **Dunkl Laplacian of the squared Euclidean norm**: for every `x : E`,
`Δ_k (‖·‖^2) x = 2 * (dim_ℝ E + 2 * R.dunklGamma k)`. -/
theorem dunklLaplacian_norm_sq (R : RootSystem E) (k : E → ℝ) (x : E) :
    dunklLaplacian R k (fun y : E ↦ ‖y‖ ^ 2) x =
      2 * ((Module.finrank ℝ E : ℝ) + 2 * R.dunklGamma k) := by
  let u : E → ℝ := fun y ↦ ‖y‖ ^ 2
  have hu_inv : IsWeylInvariant R u := fun g _ y ↦ by simp [u, g.norm_map]
  have hu_smooth : ContDiff ℝ 2 u := contDiff_norm_sq ℝ (E := E) (n := 2)
  have hu_hasFDeriv : ∀ y : E, HasFDerivAt u ((2 : ℝ) • innerSL ℝ y) y := fun y ↦ by
    have hd : HasFDerivAt (fun z : E ↦ ⟪z, z⟫_ℝ)
        (fderivInnerCLM ℝ (y, y) ∘SL
          (ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) y :=
      (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
    have hu_eq : (fun z : E ↦ ⟪z, z⟫_ℝ) = u := funext real_inner_self_eq_norm_sq
    rw [hu_eq] at hd
    convert hd using 1
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      real_inner_comm y v]
    ring
  have hu_fderiv : ∀ y : E, fderiv ℝ u y = (2 : ℝ) • innerSL ℝ y :=
    fun y ↦ (hu_hasFDeriv y).fderiv
  have hu_fderiv2 : fderiv ℝ (fderiv ℝ u) x = (2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := by
    have heq : fderiv ℝ u = (2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := by
      ext y v; exact congr_arg (fun L : E →L[ℝ] ℝ ↦ L v) (hu_fderiv y)
    rw [heq, fderiv_const_smul (ContinuousLinearMap.differentiableAt _) (2 : ℝ),
      ContinuousLinearMap.fderiv]
  have hu2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (((contDiff_succ_iff_fderiv (n := 1)).mp hu_smooth).2.2.differentiable
      (by decide)).differentiableAt
  have hlap : Δ u x = 2 * (Module.finrank ℝ E : ℝ) := by
    rw [laplacian_eq_sum_fderiv_std hu2]
    have hterm : ∀ i, fderiv ℝ (fun y ↦ fderiv ℝ u y (stdOrthonormalBasis ℝ E i)) x
        (stdOrthonormalBasis ℝ E i) = 2 := fun i ↦ by
      have heq : (fun y ↦ fderiv ℝ u y (stdOrthonormalBasis ℝ E i)) =
          fun y ↦ 2 * ⟪y, stdOrthonormalBasis ℝ E i⟫_ℝ := by
        ext y
        rw [hu_fderiv y, smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm]
      have hd : HasFDerivAt (fun y : E ↦ 2 * ⟪y, stdOrthonormalBasis ℝ E i⟫_ℝ)
          ((2 : ℝ) • (innerSL ℝ (stdOrthonormalBasis ℝ E i))) x := by
        have hlin : (fun y : E ↦ 2 * ⟪y, stdOrthonormalBasis ℝ E i⟫_ℝ) =
            ⇑((2 : ℝ) • (innerSL ℝ (stdOrthonormalBasis ℝ E i))) := by
          ext y
          simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm]
        rw [hlin]
        exact ContinuousLinearMap.hasFDerivAt _
      rw [heq, hd.fderiv, smul_apply, smul_eq_mul, innerSL_apply_apply,
        (stdOrthonormalBasis ℝ E).inner_eq_one, mul_one]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hgrad : gradient u x = (2 : ℝ) • x := by
    apply ext_inner_right ℝ
    intro v
    have hd := congr_arg (fun L : E →L[ℝ] ℝ ↦ L v)
      (toDual_gradient (𝕜 := ℝ) (f := u) (x := x))
    simp only [InnerProductSpace.toDual_apply_apply] at hd
    rw [hd, hu_fderiv x, smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
  rw [dunklLaplacian_eq_of_isWeylInvariant R k hu_smooth hu_inv x, hlap,
    R.dunklGamma_def]
  have hsum : ∑ α ∈ R.posRoots, k α *
      (if ⟪α, x⟫_ℝ = 0 then fderiv ℝ (fderiv ℝ u) x α α / ‖α‖ ^ 2
      else ⟪gradient u x, α⟫_ℝ / ⟪α, x⟫_ℝ) = 2 * ∑ α ∈ R.posRoots, k α := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hα_ne : α ≠ 0 := R.ne_zero (R.mem_roots_of_mem_posRoots hα)
    have hnorm_ne : ‖α‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hα_ne)
    by_cases h0 : ⟪α, x⟫_ℝ = 0
    · rw [ite_eq_left h0, hu_fderiv2, smul_apply, smul_apply, smul_eq_mul,
        innerSL_apply_apply, real_inner_self_eq_norm_sq]
      field_simp [hnorm_ne]
    · have h0' : ⟪x, α⟫_ℝ ≠ 0 := by rwa [real_inner_comm]
      rw [ite_eq_right h0, hgrad, real_inner_smul_left, real_inner_comm x α]
      field_simp [h0']
  rw [hsum]
  ring

end Laplacian

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The **Dunkl gradient** `∇_k f(x)`, extended continuously across each root hyperplane
`⟪α, x⟫_ℝ = 0` by `(2 / ‖α‖^2) * lineDeriv ℝ f x α`. -/
@[expose] def dunklGrad (R : RootSystem E) (k : E → ℝ) (f : E → ℝ) (x : E) : E :=
  gradient f x +
    ∑ α ∈ R.posRoots,
      (k α *
        if ⟪α, x⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * lineDeriv ℝ f x α
        else (f x - f (reflection α x)) / ⟪α, x⟫_ℝ) • α

/-- Definitional unfolding of `PaperLib.Dunkl.dunklGrad`. -/
theorem dunklGrad_def (R : RootSystem E) (k : E → ℝ) (f : E → ℝ) (x : E) :
    dunklGrad R k f x =
      gradient f x +
        ∑ α ∈ R.posRoots,
          (k α *
            if ⟪α, x⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * lineDeriv ℝ f x α
            else (f x - f (reflection α x)) / ⟪α, x⟫_ℝ) • α := rfl

/-- On the regular locus `regularSet R`, `dunklGrad` reduces to the reflection difference
quotients without hyperplane branching. -/
theorem dunklGrad_eq_of_mem_regularSet {R : RootSystem E} (k : E → ℝ) (f : E → ℝ)
    {x : E} (hx : x ∈ regularSet R) :
    dunklGrad R k f x =
      gradient f x +
        ∑ α ∈ R.posRoots, (k α * ((f x - f (reflection α x)) / ⟪α, x⟫_ℝ)) • α := by
  rw [dunklGrad_def]
  congr 1
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [ite_eq_right ((mem_regularSet_iff R x).mp hx α hα)]

/-- At a differentiable point `x`, pairing `dunklGrad R k f x` with `ξ` yields
`dunklDeriv R k ξ f x`. -/
theorem inner_dunklGrad (R : RootSystem E) (k : E → ℝ) {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (ξ : E) :
    ⟪dunklGrad R k f x, ξ⟫_ℝ = dunklDeriv R k ξ f x := by
  rw [dunklGrad_def, dunklDeriv_def, inner_add_left, sum_inner, hf.lineDeriv_eq_fderiv]
  congr 1
  · have hd := congr_arg (fun L : E →L[ℝ] ℝ ↦ L ξ) (toDual_gradient (𝕜 := ℝ) (f := f) (x := x))
    simp only [InnerProductSpace.toDual_apply_apply] at hd
    exact hd
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [real_inner_smul_left]
    ring

/-- At zero multiplicity `k = 0`, the Dunkl gradient reduces to the classical gradient. -/
@[simp, grind =] theorem dunklGrad_zero_param (R : RootSystem E) (f : E → ℝ) (x : E) :
    dunklGrad R 0 f x = gradient f x := by
  simp [dunklGrad_def]

/-- The Dunkl gradient vanishes on constant functions. -/
theorem dunklGrad_const (R : RootSystem E) (k : E → ℝ) (c : ℝ) (x : E) :
    dunklGrad R k (fun _ ↦ c) x = 0 := by
  have h0 : gradient (fun _ : E ↦ c) x = 0 := by rw [gradient]; simp
  have hld : ∀ α : E, lineDeriv ℝ (fun _ : E ↦ c) x α = 0 := fun α ↦ by
    rw [lineDeriv]; exact deriv_const 0 c
  simp [dunklGrad_def, h0, hld]

/-- The Dunkl gradient vanishes on the zero function. -/
@[simp, grind =] theorem dunklGrad_zero (R : RootSystem E) (k : E → ℝ) (x : E) :
    dunklGrad R k 0 x = 0 :=
  dunklGrad_const R k 0 x

/-- Additivity of `dunklGrad` at differentiable points. -/
theorem dunklGrad_add (R : RootSystem E) (k : E → ℝ) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dunklGrad R k (f + g) x = dunklGrad R k f x + dunklGrad R k g x := by
  apply ext_inner_right ℝ
  intro ξ
  rw [inner_dunklGrad R k (hf.add hg) ξ, dunklDeriv_add R k ξ hf hg, inner_add_left,
    inner_dunklGrad R k hf ξ, inner_dunklGrad R k hg ξ]

/-- Scalar homogeneity of `dunklGrad` at differentiable points. -/
theorem dunklGrad_smul (R : RootSystem E) (k : E → ℝ) (c : ℝ) {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    dunklGrad R k (c • f) x = c • dunklGrad R k f x := by
  apply ext_inner_right ℝ
  intro ξ
  rw [inner_dunklGrad R k (hf.const_smul c) ξ, dunklDeriv_smul R k ξ c hf,
    real_inner_smul_left, inner_dunklGrad R k hf ξ]

/-- Subtraction rule for `dunklGrad` at differentiable points. -/
theorem dunklGrad_sub (R : RootSystem E) (k : E → ℝ) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dunklGrad R k (f - g) x = dunklGrad R k f x - dunklGrad R k g x := by
  have heq : f - g = f + (-1 : ℝ) • g := by ext y; simp [sub_eq_add_neg]
  rw [heq, dunklGrad_add R k hf (hg.const_smul (-1)), dunklGrad_smul R k (-1) hg]
  module

/-- For a Weyl-invariant function `u`, `dunklGrad R k u x` coincides with `gradient u x`
everywhere (including on root hyperplanes). -/
theorem dunklGrad_eq_gradient_of_isWeylInvariant {R : RootSystem E} {u : E → ℝ}
    (hu : IsWeylInvariant R u) (k : E → ℝ) (x : E) :
    dunklGrad R k u x = gradient u x := by
  rw [dunklGrad_def]
  have hzero : ∑ α ∈ R.posRoots,
      (k α *
        if ⟪α, x⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * lineDeriv ℝ u x α
        else (u x - u (reflection α x)) / ⟪α, x⟫_ℝ) • α = 0 := by
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hα_roots : α ∈ R.roots := R.mem_roots_of_mem_posRoots hα
    by_cases h0 : ⟪α, x⟫_ℝ = 0
    · simp only [h0, ↓reduceIte]
      have heven : ∀ t : ℝ, u (x + (-t) • α) = u (x + t • α) := fun t ↦ by
        have hrefl : reflection α (x + t • α) = x + (-t) • α := by
          rw [map_add, map_smul, reflection_eq_self_of_inner_eq_zero h0, reflection_self,
            smul_neg, neg_smul]
        rw [← hrefl]
        exact hu.map_reflection hα_roots (x + t • α)
      have hld : lineDeriv ℝ u x α = 0 := deriv_zero_of_even heven
      rw [hld, mul_zero, mul_zero, zero_smul]
    · rw [ite_eq_right h0, hu.map_reflection hα_roots x, sub_self,
        zero_div, mul_zero, zero_smul]
  rw [hzero, add_zero]

/-- **Dunkl gradient chain rule for Weyl-invariant functions**: if `Ψ : ℝ → ℝ` is differentiable
at `u x` and `u : E → ℝ` is differentiable at `x` and Weyl-invariant, then
`dunklGrad R k (Ψ ∘ u) x = deriv Ψ (u x) • dunklGrad R k u x`. -/
theorem dunklGrad_comp_of_isWeylInvariant {R : RootSystem E} {Ψ : ℝ → ℝ} {u : E → ℝ} {x : E}
    (hΨ : DifferentiableAt ℝ Ψ (u x)) (hu_diff : DifferentiableAt ℝ u x)
    (hu_inv : IsWeylInvariant R u) (k : E → ℝ) :
    dunklGrad R k (Ψ ∘ u) x = deriv Ψ (u x) • dunklGrad R k u x := by
  apply ext_inner_right ℝ
  intro ξ
  rw [inner_dunklGrad R k (hΨ.comp x hu_diff) ξ,
    dunklDeriv_comp_of_isWeylInvariant hΨ hu_diff hu_inv k ξ,
    real_inner_smul_left, inner_dunklGrad R k hu_diff ξ]

/-- **Weyl equivariance of `dunklGrad`**: for a Weyl-invariant multiplicity function
`hk : R.IsMultiplicity k`, `g ∈ R.weylGroup`, and `f` differentiable at `g x`,
`dunklGrad R k (fun y ↦ f (g y)) x = g.symm (dunklGrad R k f (g x))`. -/
theorem dunklGrad_comp_weylGroup {R : RootSystem E} {k : E → ℝ} (hk : R.IsMultiplicity k)
    {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ R.weylGroup) {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (g x)) :
    dunklGrad R k (fun y ↦ f (g y)) x = g.symm (dunklGrad R k f (g x)) := by
  apply ext_inner_right ℝ
  intro ξ
  have hcomp_diff : DifferentiableAt ℝ (fun y ↦ f (g y)) x :=
    hf.comp x g.toLinearIsometry.toContinuousLinearMap.differentiableAt
  rw [inner_dunklGrad R k hcomp_diff ξ, dunklDeriv_comp_weylGroup hk hg ξ f x,
    ← inner_dunklGrad R k hf (g ξ)]
  conv_rhs => rw [← g.apply_symm_apply ξ]
  rw [← g.symm.inner_map_map]
  simp

end Gradient

section RankOneWitnesses

private lemma lineDeriv_typeA1_one (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    lineDeriv ℝ f x (EuclideanSpace.single 0 1) =
      deriv (fun t : ℝ ↦ f (EuclideanSpace.single 0 t)) (x 0) := by
  let g : ℝ → ℝ := fun s ↦ f (EuclideanSpace.single (0 : Fin 1) s)
  have hcurve :
      (fun t : ℝ ↦ f (x + t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) =
        (g ∘ fun t : ℝ ↦ x 0 + t) := by
    ext t
    dsimp [g]
    congr 1
    ext i
    fin_cases i
    simp
  rw [lineDeriv, hcurve]
  by_cases hd : DifferentiableAt ℝ g (x 0)
  · have hadd : DifferentiableAt ℝ (fun t : ℝ ↦ x 0 + t) 0 :=
      (differentiableAt_const (x 0)).add differentiableAt_id
    have hderiv_add : deriv (fun t : ℝ ↦ x 0 + t) 0 = 1 := by simp
    rw [deriv_comp (0 : ℝ) (by simpa using hd) hadd, hderiv_add, mul_one, add_zero]
  · have hnot : ¬ DifferentiableAt ℝ (g ∘ fun t : ℝ ↦ x 0 + t) 0 := by
      intro hcomp
      have hsub : DifferentiableAt ℝ (fun s : ℝ ↦ s - x 0) (x 0) :=
        differentiableAt_id.sub (differentiableAt_const (x 0))
      have heq : g = (g ∘ fun t : ℝ ↦ x 0 + t) ∘ (fun s : ℝ ↦ s - x 0) := by
        ext s; simp [Function.comp_def]
      rw [heq] at hd
      have hcomp' : DifferentiableAt ℝ (g ∘ fun t : ℝ ↦ x 0 + t) (x 0 - x 0) := by
        simpa using hcomp
      have hcomp2 : DifferentiableAt ℝ
          ((g ∘ fun t : ℝ ↦ x 0 + t) ∘ fun s : ℝ ↦ s - x 0) (x 0) :=
        DifferentiableAt.comp (x := x 0) (g := g ∘ fun t : ℝ ↦ x 0 + t)
          (f := fun s : ℝ ↦ s - x 0) hcomp' hsub
      exact hd hcomp2
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnot]

/-- Explicit 1-dimensional formula for `dunklDeriv` on `RootSystem.typeA1 1` with constant
multiplicity `c` in the standard coordinate direction `e₀`, including the continuous extension
`(1 + 2c) ∂₀ f(0)` at `x 0 = 0`. -/
theorem dunklDeriv_typeA1_one_apply (c : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    dunklDeriv (RootSystem.typeA1 1) (fun _ ↦ c) (EuclideanSpace.single 0 1) f x =
      if x 0 = 0 then (1 + 2 * c) * deriv (fun t : ℝ ↦ f (EuclideanSpace.single 0 t)) 0
      else deriv (fun t : ℝ ↦ f (EuclideanSpace.single 0 t)) (x 0) +
        c * ((f x - f (-x)) / x 0) := by
  let α : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (Real.sqrt 2)
  have hnorm : ‖α‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq]; simp [α]
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hrefl : reflection α x = -x := by
    rw [reflection_norm_sq_two hnorm, EuclideanSpace.inner_single_right]
    ext i
    fin_cases i
    simp only [α, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
      conj_trivial, smul_eq_mul, PiLp.neg_apply]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    change x.ofLp 0 - Real.sqrt 2 * x.ofLp 0 * Real.sqrt 2 = -x.ofLp 0
    calc
      x.ofLp 0 - Real.sqrt 2 * x.ofLp 0 * Real.sqrt 2
          = x.ofLp 0 - Real.sqrt 2 ^ 2 * x.ofLp 0 := by ring
      _ = x.ofLp 0 - 2 * x.ofLp 0 := by rw [hsq]
      _ = -x.ofLp 0 := by ring
  rw [dunklDeriv_def, RootSystem.typeA1_posRoots, Finset.sum_singleton]
  change lineDeriv ℝ f x (EuclideanSpace.single 0 1) +
      c * ⟪α, EuclideanSpace.single 0 1⟫_ℝ *
        (if ⟪α, x⟫_ℝ = 0 then (2 / ‖α‖ ^ 2) * lineDeriv ℝ f x α
        else (f x - f (reflection α x)) / ⟪α, x⟫_ℝ) = _
  rw [lineDeriv_typeA1_one f x, hrefl, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left]
  simp only [conj_trivial, PiLp.single_apply, ite_true]
  by_cases hx0 : x 0 = 0
  · have hld_α : lineDeriv ℝ f x α = Real.sqrt 2 * lineDeriv ℝ f x (EuclideanSpace.single 0 1) := by
      have hα_smul : α = Real.sqrt 2 • EuclideanSpace.single (0 : Fin 1) 1 := by
        ext i; fin_cases i; simp [α]
      rw [hα_smul, lineDeriv_smul_dir hs]
    simp only [hx0, mul_zero, mul_one, ↓reduceIte, hnorm, hld_α, lineDeriv_typeA1_one f x]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc deriv (fun t : ℝ ↦ f (EuclideanSpace.single 0 t)) 0 +
          c * Real.sqrt 2 * (2 / 2 * (Real.sqrt 2 *
            deriv (fun t : ℝ ↦ f (EuclideanSpace.single 0 t)) 0))
        = (1 + c * (Real.sqrt 2 * Real.sqrt 2)) *
            deriv (fun t : ℝ ↦ f (EuclideanSpace.single 0 t)) 0 := by ring
      _ = (1 + 2 * c) * deriv (fun t : ℝ ↦ f (EuclideanSpace.single 0 t)) 0 := by
            rw [hsq]; ring
  · have hx0' : Real.sqrt 2 * x.ofLp 0 ≠ 0 := mul_ne_zero hs hx0
    simp only [hx0, hx0', ↓reduceIte]
    field_simp [hs, hx0]

/-- Off the origin `x 0 ≠ 0`, `dunklDeriv_typeA1_one_apply` reduces to
`∂₀ f(x) + c * (f x - f (-x)) / x 0`. -/
theorem dunklDeriv_typeA1_one_apply_of_ne_zero (c : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ≠ 0) :
    dunklDeriv (RootSystem.typeA1 1) (fun _ ↦ c) (EuclideanSpace.single 0 1) f x =
      deriv (fun t : ℝ ↦ f (EuclideanSpace.single 0 t)) (x 0) +
        c * ((f x - f (-x)) / x 0) := by
  rw [dunklDeriv_typeA1_one_apply, ite_eq_right hx]

/-- At the origin `x 0 = 0`, `dunklDeriv_typeA1_one_apply` evaluates to `(1 + 2c) ∂₀ f(0)`. -/
theorem dunklDeriv_typeA1_one_apply_zero (c : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 = 0) :
    dunklDeriv (RootSystem.typeA1 1) (fun _ ↦ c) (EuclideanSpace.single 0 1) f x =
      (1 + 2 * c) * deriv (fun t : ℝ ↦ f (EuclideanSpace.single 0 t)) 0 := by
  rw [dunklDeriv_typeA1_one_apply, ite_eq_left hx]

-- Continuity and non-degeneracy checks on rank-1 `A₁`
example (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    dunklDeriv (RootSystem.typeA1 1) (fun _ ↦ c) (EuclideanSpace.single 0 1)
      (fun y ↦ y 0) x = 1 + 2 * c := by
  rw [dunklDeriv_typeA1_one_apply]
  have hd : ∀ t : ℝ, deriv (fun s : ℝ ↦ (EuclideanSpace.single (0 : Fin 1) s) 0) t = 1 :=
    fun t ↦ by simp
  by_cases hx0 : x 0 = 0
  · simp [hx0]
  · simp only [hx0, ↓reduceIte, hd, PiLp.neg_apply]
    field_simp [hx0]
    ring

example (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    dunklLaplacian (RootSystem.typeA1 1) (fun _ ↦ c) (fun y ↦ ‖y‖ ^ 2) x =
      2 * (1 + 2 * c) := by
  rw [dunklLaplacian_norm_sq, RootSystem.dunklGamma_def, RootSystem.typeA1_posRoots,
    Finset.sum_singleton]
  simp

end RankOneWitnesses

end PaperLib.Dunkl

end
