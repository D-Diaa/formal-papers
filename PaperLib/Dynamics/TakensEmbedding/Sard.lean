/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Regular Values and Dimension-Drop Sard Lemmas

This module proves two unconditional finite-dimensional Sard-type lemmas under standard Lean axioms
for Fréchet differentiable maps between finite-dimensional real normed vector spaces, accompanying.

## Main declarations

* `Dynamics.exists_regular_value_norm_lt`: equal-dimension Sard regular-value selection on an open
  subset of any finite-dimensional real normed vector space `E`, yielding arbitrarily small regular
  values `y` whose preimages all have bijective Fréchet derivative.
* `Dynamics.exists_notMem_image_of_finrank_lt`: dimension-drop Sard lemma showing that for any
  Fréchet differentiable map `f : E → F` on an open set `U ⊆ E` with
  `Module.finrank ℝ E < Module.finrank ℝ F`, the image `f '' U` avoids arbitrarily small vectors in
  `F`.
-/

public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace Dynamics

/-- **Equal-dimension Sard regular-value selection.** Let `E` be a finite-dimensional real normed
vector space, `U ⊆ E` any subset, and `f : E → E` Fréchet differentiable at every point of `U`.
Then for every `δ > 0`, there exists `y : E` with `‖y‖ < δ` such that `fderiv ℝ f x` is bijective
at every `x ∈ U` with `f x = y`. -/
theorem exists_regular_value_norm_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {f : E → E} (hf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : E, ‖y‖ < δ ∧ ∀ x ∈ U, f x = y → Function.Bijective (fderiv ℝ f x) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  let S : Set E := {x ∈ U | LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) = 0}
  have hfS : ∀ x ∈ S, HasFDerivWithinAt f (fderiv ℝ f x) S x := fun x hx ↦
    (hf x hx.1).hasFDerivAt.hasFDerivWithinAt
  have hS_meas : μ (f '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fderiv ℝ f) hfS fun _ hx ↦ hx.2
  have hball_pos : (0 : ℝ≥0∞) < μ (ball (0 : E) δ) :=
    isOpen_ball.measure_pos μ ⟨0, mem_ball_self hδ⟩
  have hdiff_ne : (ball (0 : E) δ \ f '' S).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
    exact hball_pos.ne' (le_antisymm ((measure_mono hne).trans_eq hS_meas) zero_le)
  obtain ⟨y, hy_ball, hyS⟩ := hdiff_ne
  refine ⟨y, mem_ball_zero_iff.mp hy_ball, fun x hxU hxy ↦ ?_⟩
  have hdet : LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) ≠ 0 :=
    fun h0 ↦ hyS ⟨x, ⟨hxU, h0⟩, hxy⟩
  exact (LinearMap.equivOfDetNeZero (fderiv ℝ f x : E →ₗ[ℝ] E) hdet).bijective

/-- **Dimension-drop Sard lemma (Mini-Sard).** Let `E` and `F` be finite-dimensional real normed
vector spaces with `Module.finrank ℝ E < Module.finrank ℝ F`, let `U ⊆ E` be any subset, and let
`f : E → F` be Fréchet differentiable at every point of `U`. Then for every `δ > 0`, there exists
`y : F` with `‖y‖ < δ` such that `y ∉ f '' U`. -/
theorem exists_notMem_image_of_finrank_lt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E < Module.finrank ℝ F)
    {U : Set E} {f : E → F} (hf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : F, ‖y‖ < δ ∧ y ∉ f '' U := by
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  let μ : Measure F := Measure.addHaar
  let dE := Module.finrank ℝ E
  let dF := Module.finrank ℝ F
  let eE : E ≃L[ℝ] (Fin dE → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let eF : F ≃L[ℝ] (Fin dF → ℝ) := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  let proj : (Fin dF → ℝ) →L[ℝ] (Fin dE → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin dE ↦
      ContinuousLinearMap.proj (R := ℝ) ⟨i.1, lt_trans i.2 hdim⟩
  let π : F →L[ℝ] E := (eE.symm.toContinuousLinearMap.comp proj).comp eF.toContinuousLinearMap
  let W : Set F := π ⁻¹' U
  let g : F → F := f ∘ π
  have hW_img : g '' W = f '' U := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨π z, hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      let v : Fin dF → ℝ := fun j ↦ if hj : j.1 < dE then eE x ⟨j.1, hj⟩ else 0
      refine ⟨eF.symm v, ?_, ?_⟩
      · have hπ : π (eF.symm v) = x := by
          simp only [π, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            eF.apply_symm_apply]
          have hproj : proj v = eE x := by
            ext i
            simp [proj, v, i.2]
          rw [hproj, eE.symm_apply_apply]
        change π (eF.symm v) ∈ U
        rwa [hπ]
      · have hπ : π (eF.symm v) = x := by
          simp only [π, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            eF.apply_symm_apply]
          have hproj : proj v = eE x := by
            ext i
            simp [proj, v, i.2]
          rw [hproj, eE.symm_apply_apply]
        change f (π (eF.symm v)) = f x
        rw [hπ]
  have hg_fderiv : ∀ z ∈ W, HasFDerivWithinAt g ((fderiv ℝ f (π z)).comp π) W z := fun z hz ↦
    ((hf (π z) hz).hasFDerivAt.comp z π.hasFDerivAt).hasFDerivWithinAt
  have hdet_zero : ∀ z ∈ W,
      LinearMap.det (((fderiv ℝ f (π z)).comp π : F →L[ℝ] F) : F →ₗ[ℝ] F) = 0 := by
    intro z _
    let w₀ : F := eF.symm (Pi.single ⟨dE, hdim⟩ (1 : ℝ))
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      have h1 : (Pi.single ⟨dE, hdim⟩ (1 : ℝ) : Fin dF → ℝ) = 0 := by
        simpa [w₀] using congrArg eF h0
      have h2 := congrFun h1 ⟨dE, hdim⟩
      simp at h2
    have hπ_w₀ : π w₀ = 0 := by
      simp only [π, w₀, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        eF.apply_symm_apply]
      have hproj : proj (Pi.single ⟨dE, hdim⟩ (1 : ℝ)) = 0 := by
        ext i
        simp only [proj, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
          Pi.zero_apply]
        exact Pi.single_eq_of_ne (by
          intro h
          have hv : i.1 = dE := congrArg Fin.val h
          omega) _
      rw [hproj, map_zero]
    by_contra hdet
    have hbi : Function.Bijective (((fderiv ℝ f (π z)).comp π : F →L[ℝ] F) : F →ₗ[ℝ] F) :=
      (LinearMap.equivOfDetNeZero _ hdet).bijective
    have hzero : ((fderiv ℝ f (π z)).comp π) w₀ = 0 := by
      simp [hπ_w₀]
    exact hw₀_ne (hbi.1 (by simpa using hzero))
  have hW_meas : μ (g '' W) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (f' := fun z ↦ (fderiv ℝ f (π z)).comp π) hg_fderiv hdet_zero
  rw [hW_img] at hW_meas
  have hball_pos : (0 : ℝ≥0∞) < μ (ball (0 : F) δ) :=
    isOpen_ball.measure_pos μ ⟨0, mem_ball_self hδ⟩
  have hdiff_ne : (ball (0 : F) δ \ f '' U).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
    exact hball_pos.ne' (le_antisymm ((measure_mono hne).trans_eq hW_meas) zero_le)
  obtain ⟨y, hy_ball, hy_not⟩ := hdiff_ne
  exact ⟨y, mem_ball_zero_iff.mp hy_ball, hy_not⟩

end Dynamics
