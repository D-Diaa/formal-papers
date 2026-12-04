/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Gradient Chain Rule for Affine-Linear Maps on Real Hilbert Spaces

This module establishes gradient chain-rule identities for compositions of scalar-valued functions
with affine-linear maps `w ↦ z + s • L w` on real Hilbert spaces, expressed in terms of the
Hilbert-space adjoint `L.adjoint`.

## Main results

* `PaperLib.Analysis.Calculus.gradient_comp_add_smul_adjoint`:
  `∇ (fun w ↦ f (z + s • L w)) y = s • L.adjoint (∇ f (z + s • L y))`.
* `PaperLib.Analysis.Calculus.gradient_comp_add_smul_symmCLM`:
  self-adjoint case `L.adjoint = L`, giving `s • L (∇ f (z + s • L y))`.
* `PaperLib.Analysis.Calculus.gradient_comp_smul`:
  scalar dilation `∇ (fun w ↦ f (s • w)) y = s • ∇ f (s • y)`.
* `PaperLib.Analysis.Calculus.gradient_comp_add_left`:
  left translation `∇ (fun y ↦ f (x₀ + y)) w = ∇ f (x₀ + w)`.

All results are proved under standard Lean axioms.

## References

* M. Spivak, *Calculus on Manifolds*, CRC Press, 2018 (reprint of 1965 edition),
  DOI `10.1201/9780429501906`.
-/

public section

noncomputable section

open scoped Gradient InnerProductSpace

namespace PaperLib.Analysis.Calculus

/-- Gradient chain rule for composition with an affine-linear map `w ↦ z + s • L w` on real
Hilbert spaces, pulling back along the Hilbert-space adjoint `L.adjoint`. -/
theorem gradient_comp_add_smul_adjoint
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : F → ℝ} {L : E →L[ℝ] F} {z : F} {y : E} {s : ℝ}
    (hf : DifferentiableAt ℝ f (z + s • L y)) :
    ∇ (fun w ↦ f (z + s • L w)) y = s • L.adjoint (∇ f (z + s • L y)) := by
  have hg : HasFDerivAt (fun w ↦ z + s • L w) (s • L) y :=
    (L.hasFDerivAt.const_smul s).const_add z
  have hcomp : HasFDerivAt (fun w ↦ f (z + s • L w))
      ((InnerProductSpace.toDual ℝ F (∇ f (z + s • L y))).comp (s • L)) y :=
    (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).comp y hg
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_left]

/-- Gradient chain rule for composition with `w ↦ z + s • L w` when `L` is self-adjoint
(`L.adjoint = L`). -/
theorem gradient_comp_add_smul_symmCLM
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L : E →L[ℝ] E} {z y : E} {s : ℝ}
    (hf : DifferentiableAt ℝ f (z + s • L y)) (hL : L.adjoint = L) :
    ∇ (fun w ↦ f (z + s • L w)) y = s • L (∇ f (z + s • L y)) := by
  rw [gradient_comp_add_smul_adjoint hf, hL]

/-- Gradient chain rule for scalar dilation `w ↦ f (s • w)` on a real Hilbert space. -/
theorem gradient_comp_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {y : E} {s : ℝ} (hf : DifferentiableAt ℝ f (s • y)) :
    ∇ (fun w ↦ f (s • w)) y = s • ∇ f (s • y) := by
  have hf' : DifferentiableAt ℝ f (0 + s • (ContinuousLinearMap.id ℝ E) y) := by
    simpa only [ContinuousLinearMap.id_apply, zero_add] using hf
  simpa only [ContinuousLinearMap.id_apply, zero_add] using
    gradient_comp_add_smul_symmCLM hf' ContinuousLinearMap.adjoint_id

/-- Gradient invariance under left translation `y ↦ f (x₀ + y)` on a real Hilbert space. -/
theorem gradient_comp_add_left
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x₀ w : E} (hf : DifferentiableAt ℝ f (x₀ + w)) :
    ∇ (fun y ↦ f (x₀ + y)) w = ∇ f (x₀ + w) := by
  have hf' : DifferentiableAt ℝ f (x₀ + (1 : ℝ) • (ContinuousLinearMap.id ℝ E) w) := by
    simpa only [ContinuousLinearMap.id_apply, one_smul] using hf
  simpa only [ContinuousLinearMap.id_apply, one_smul] using
    gradient_comp_add_smul_symmCLM hf' ContinuousLinearMap.adjoint_id

-- Non-vacuity witness on ℝ: for f x = x * x, L = 3 • id, z = 1, s = 2, y = 4,
-- we have ∇ (fun w ↦ f (z + s • L w)) y = s • L.adjoint (∇ f (z + s • L y)).
example :
    let f : ℝ → ℝ := fun x ↦ x * x
    let L : ℝ →L[ℝ] ℝ := (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    ∇ (fun w ↦ f (1 + (2 : ℝ) • L w)) (4 : ℝ) =
      (2 : ℝ) • L.adjoint (∇ f (1 + (2 : ℝ) • L (4 : ℝ))) := by
  intro f L
  exact gradient_comp_add_smul_adjoint (differentiableAt_id.mul differentiableAt_id)

end PaperLib.Analysis.Calculus
