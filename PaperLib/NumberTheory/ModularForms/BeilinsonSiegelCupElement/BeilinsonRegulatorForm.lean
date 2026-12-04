/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.SmoothedSiegelUnit
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap
public import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
public import TauCeti.NumberTheory.ModularForms.WithCenter
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum

import TauCeti.Analysis.Complex.Fuchsian.Arithmetic
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField

/-!
# Beilinson Regulator Differential Form on Modular Curves

This file constructs the archimedean Beilinson regulator `(1, 0)`-differential form attached to
a pair of modular units `u₁, u₂` on a finite-index modular curve `X_H`, proves its algebraic and
analytic properties (skew-symmetry, multiplicativity, inversion, weight-2 slash invariance under
`H · {±I}`, pullback compatibility, continuity on `ℍ`), and establishes the cusp asymptotic
bounds needed for Petersson integrability.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.ModularForms.unitFn`: pullback of a modular unit on `X_H` to `ℂ → ℂ`
  via `UpperHalfPlane.ofComplex`.
* `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorForm`: archimedean Beilinson regulator
  `(1, 0)`-differential form `log ‖u₁‖ (u₂'/u₂) - log ‖u₂‖ (u₁'/u₁)` on `ℍ`.

## Main results

* `PaperLib.NumberTheory.ModularForms.smoothedSiegelUnit_holo_ne_zero`,
  `PaperLib.NumberTheory.ModularForms.unit_holo_inv`: holomorphy and nonvanishing on `ℍ`.
* `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorForm_symm`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorForm_one_left`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorForm_one_right`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorForm_mul_left`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorForm_mul_right`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorForm_inv_left`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorForm_inv_right`: skew-symmetry and
  bimultiplicativity of the regulator form.
* `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorForm_continuous`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorForm_slash`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorForm_comap`: continuity on `ℍ`, weight-2
  slash invariance under `H.withCenter`, and pullback compatibility.
* `PaperLib.NumberTheory.ModularForms.unitFn_cusp_asymptotics`: cusp growth bounds `O(Im τ + 1)`
  and `O(1)` for `log ‖u‖` and `u'/u`.

## References

* [A. A. Beilinson, *Higher regulators and values of L-functions*][beilinson1985] (1985),
  J. Soviet Math. 30, 2036--2070.
* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1.
* [A. J. Scholl, *An introduction to Kato's Euler systems*][scholl1998] (1998), LMS Lecture
  Note Ser. 254, Cambridge Univ. Press, 379--460.
-/

public section

open scoped ComplexConjugate MatrixGroups ModularForm UpperHalfPlane OnePoint Topology Manifold
open Complex Filter Asymptotics
open TauCeti.RiemannSurface
open Subgroup.CompactifiedQuotient

namespace PaperLib.NumberTheory.ModularForms

/-- Pullback of a modular unit `u` on `X_H` to a function `ℂ → ℂ` via `UpperHalfPlane.ofComplex`. -/
noncomputable def unitFn {H : Subgroup SL(2, ℤ)}
    (u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) (z : ℂ) : ℂ :=
  (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient).finitePart
    (ofQuotient (Quotient.mk _ (UpperHalfPlane.ofComplex z)))

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.unitFn`. -/
theorem unitFn_def {H : Subgroup SL(2, ℤ)}
    (u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) (z : ℂ) :
    unitFn u z =
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient).finitePart
        (ofQuotient (Quotient.mk _ (UpperHalfPlane.ofComplex z))) := by
  rfl

/-- Evaluation of `unitFn u` at `τ : ℍ` agrees with the finite part of `u` on `X_H`. -/
theorem unitFn_apply_coe {H : Subgroup SL(2, ℤ)}
    (u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) (τ : ℍ) :
    unitFn u (τ : ℂ) =
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient).finitePart
        (ofQuotient (Quotient.mk _ τ)) := by
  rw [unitFn, UpperHalfPlane.ofComplex_apply_of_im_pos τ.im_pos]

/-- Every smoothed Siegel unit is holomorphic and nonvanishing on `ℍ`. -/
theorem smoothedSiegelUnit_holo_ne_zero {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] {c : ℤ}
    {r : Fin 2 → ℝ} (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ))
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c r ↑(γ • τ) = smoothedSiegelFunction c r τ) (τ : ℍ) :
    ((smoothedSiegelUnit hr hcr hinv :
        MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ)) ∧
      ((smoothedSiegelUnit hr hcr hinv :
        MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞) := by
  rw [coe_smoothedSiegelUnit]
  exact ⟨by simpa using smoothedSiegelFunction_ne_zero hr hcr τ.im_pos, OnePoint.coe_ne_infty _⟩

/-- A unit on `X_H` that has no zeros or poles on `ℍ` also has inverse with no zeros or poles
on `ℍ`. -/
theorem unit_holo_inv {H : Subgroup SL(2, ℤ)}
    {u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu : ∀ τ : ℍ,
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
    ∀ τ : ℍ,
      ((u⁻¹ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
          MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      ((u⁻¹ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
          MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := by
  intro τ
  rw [Units.val_inv_eq_inv_val, MeromorphicFunction.inv_apply (hu τ).2 (hu τ).1]
  refine ⟨?_, OnePoint.coe_ne_infty _⟩
  simp only [ne_eq, OnePoint.coe_eq_coe, inv_eq_zero]
  intro h0
  exact (hu τ).1 (by rw [← MeromorphicFunction.coe_finitePart (hu τ).2, h0])

private theorem unitFn_ne_zero {H : Subgroup SL(2, ℤ)}
    {u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu : ∀ τ : ℍ,
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (τ : ℍ) :
    unitFn u (τ : ℂ) ≠ 0 := by
  rw [unitFn_apply_coe]
  intro h0
  have hpt : (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) = ((0 : ℂ) : OnePoint ℂ) := by
    have hdef := MeromorphicFunction.coe_finitePart (hu τ).2
    rw [h0] at hdef
    exact hdef.symm
  exact (hu τ).1 hpt

private theorem differentiableOn_unitFn {H : Subgroup SL(2, ℤ)}
    {u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu : ∀ τ : ℍ,
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
    DifferentiableOn ℂ (unitFn u) UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  let τ : ℍ := ⟨z, hz⟩
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun w : ℍ ↦ (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient).finitePart
        (ofQuotient (Quotient.mk _ w))) τ :=
    (MeromorphicFunction.mdifferentiableAt_finitePart (hu τ).2).comp τ
      ((mdifferentiable_ofQuotient _).comp τ (Subgroup.mdifferentiable_quotientMk _ _))
  have hcomp := UpperHalfPlane.mdifferentiableAt_iff.mp hmd
  exact hcomp.differentiableWithinAt

private theorem continuousOn_deriv_unitFn {H : Subgroup SL(2, ℤ)}
    {u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu : ∀ τ : ℍ,
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
    ContinuousOn (deriv (unitFn u)) UpperHalfPlane.upperHalfPlaneSet :=
  ((differentiableOn_unitFn hu).deriv UpperHalfPlane.isOpen_upperHalfPlaneSet).continuousOn

private theorem unitFn_smul_eventuallyEq {H : Subgroup SL(2, ℤ)}
    (u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ H.withCenter) (τ : ℍ) :
    (fun w : ℂ ↦ unitFn u ((γ • UpperHalfPlane.ofComplex w : ℍ) : ℂ)) =ᶠ[𝓝 (τ : ℂ)]
      unitFn u := by
  have hmem : sl2zToPSL2R γ ∈ H.map sl2zToPSL2R := by
    obtain ⟨γ', hγ', rfl | rfl⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hγ
    · exact Subgroup.mem_map_of_mem _ hγ'
    · rw [sl2zToPSL2R_neg]
      exact Subgroup.mem_map_of_mem _ hγ'
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w _
  have hmk : Quotient.mk (MulAction.orbitRel (H.map sl2zToPSL2R) ℍ)
      (γ • UpperHalfPlane.ofComplex w) =
      Quotient.mk (MulAction.orbitRel (H.map sl2zToPSL2R) ℍ) (UpperHalfPlane.ofComplex w) := by
    refine Quotient.sound ?_
    refine ⟨⟨sl2zToPSL2R γ, hmem⟩, ?_⟩
    exact UpperHalfPlane.sl2zToPSL2R_smul γ (UpperHalfPlane.ofComplex w)
  rw [unitFn, UpperHalfPlane.ofComplex_apply_of_im_pos (γ • UpperHalfPlane.ofComplex w).im_pos]
  have hcoe : (⟨((γ • UpperHalfPlane.ofComplex w : ℍ) : ℂ),
      (γ • UpperHalfPlane.ofComplex w).im_pos⟩ : ℍ) = γ • UpperHalfPlane.ofComplex w := by
    ext; rfl
  rw [hcoe, hmk, unitFn]

/-- The Beilinson regulator differential `(1, 0)`-form attached to two modular units `u₁, u₂` on
`X_H`, defined on `ℍ` as `log ‖u₁(τ)‖ · (u₂'/u₂)(τ) - log ‖u₂(τ)‖ · (u₁'/u₁)(τ)`. -/
noncomputable def beilinsonRegulatorForm {H : Subgroup SL(2, ℤ)}
    (u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) : ℍ → ℂ :=
  let U₁ : ℂ → ℂ := fun z ↦
    (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient).finitePart
      (ofQuotient (Quotient.mk _ (UpperHalfPlane.ofComplex z)))
  let U₂ : ℂ → ℂ := fun z ↦
    (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient).finitePart
      (ofQuotient (Quotient.mk _ (UpperHalfPlane.ofComplex z)))
  fun τ ↦
    (Real.log ‖U₁ (τ : ℂ)‖ : ℂ) * (deriv U₂ (τ : ℂ) / U₂ (τ : ℂ)) -
      (Real.log ‖U₂ (τ : ℂ)‖ : ℂ) * (deriv U₁ (τ : ℂ) / U₁ (τ : ℂ))

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorForm`. -/
theorem beilinsonRegulatorForm_def {H : Subgroup SL(2, ℤ)}
    (u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) (τ : ℍ) :
    beilinsonRegulatorForm u₁ u₂ τ =
      (Real.log ‖unitFn u₁ (τ : ℂ)‖ : ℂ) * (deriv (unitFn u₂) (τ : ℂ) / unitFn u₂ (τ : ℂ)) -
        (Real.log ‖unitFn u₂ (τ : ℂ)‖ : ℂ) * (deriv (unitFn u₁) (τ : ℂ) / unitFn u₁ (τ : ℂ)) := by
  rw [beilinsonRegulatorForm]
  rfl

/-- Skew-symmetry of `beilinsonRegulatorForm` in its two unit arguments. -/
theorem beilinsonRegulatorForm_symm {H : Subgroup SL(2, ℤ)}
    (u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
    beilinsonRegulatorForm u₁ u₂ = -beilinsonRegulatorForm u₂ u₁ := by
  ext τ
  rw [Pi.neg_apply, beilinsonRegulatorForm_def, beilinsonRegulatorForm_def]
  ring

@[simp]
theorem beilinsonRegulatorForm_one_left {H : Subgroup SL(2, ℤ)}
    (u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
    beilinsonRegulatorForm 1 u₂ = 0 := by
  ext τ
  have hU1 : unitFn (H := H) 1 = fun _ ↦ 1 := by
    ext z
    simp [unitFn, MeromorphicFunction.finitePart_one]
  rw [Pi.zero_apply, beilinsonRegulatorForm_def, hU1]
  simp

@[simp]
theorem beilinsonRegulatorForm_one_right {H : Subgroup SL(2, ℤ)}
    (u₁ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
    beilinsonRegulatorForm u₁ 1 = 0 := by
  rw [beilinsonRegulatorForm_symm, beilinsonRegulatorForm_one_left, neg_zero]

/-- Continuity of `beilinsonRegulatorForm u₁ u₂` on `ℍ` when `u₁, u₂` have no zeros or poles
on `ℍ`. -/
theorem beilinsonRegulatorForm_continuous {H : Subgroup SL(2, ℤ)}
    {u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu₁ : ∀ τ : ℍ,
      (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hu₂ : ∀ τ : ℍ,
      (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
    Continuous (beilinsonRegulatorForm u₁ u₂) := by
  have hcoe : Continuous (fun τ : ℍ ↦ (τ : ℂ)) := UpperHalfPlane.continuous_coe
  have hcU₁ : Continuous (fun τ : ℍ ↦ unitFn u₁ (τ : ℂ)) :=
    (differentiableOn_unitFn hu₁).continuousOn.comp_continuous hcoe fun τ ↦ τ.im_pos
  have hcU₂ : Continuous (fun τ : ℍ ↦ unitFn u₂ (τ : ℂ)) :=
    (differentiableOn_unitFn hu₂).continuousOn.comp_continuous hcoe fun τ ↦ τ.im_pos
  have hcdU₁ : Continuous (fun τ : ℍ ↦ deriv (unitFn u₁) (τ : ℂ)) :=
    (continuousOn_deriv_unitFn hu₁).comp_continuous hcoe fun τ ↦ τ.im_pos
  have hcdU₂ : Continuous (fun τ : ℍ ↦ deriv (unitFn u₂) (τ : ℂ)) :=
    (continuousOn_deriv_unitFn hu₂).comp_continuous hcoe fun τ ↦ τ.im_pos
  have hlog₁ : Continuous (fun τ : ℍ ↦ (Real.log ‖unitFn u₁ (τ : ℂ)‖ : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((hcU₁.norm).log fun τ ↦ norm_ne_zero_iff.mpr (unitFn_ne_zero hu₁ τ))
  have hlog₂ : Continuous (fun τ : ℍ ↦ (Real.log ‖unitFn u₂ (τ : ℂ)‖ : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((hcU₂.norm).log fun τ ↦ norm_ne_zero_iff.mpr (unitFn_ne_zero hu₂ τ))
  have hfn : beilinsonRegulatorForm u₁ u₂ = fun τ : ℍ ↦
      (Real.log ‖unitFn u₁ (τ : ℂ)‖ : ℂ) * (deriv (unitFn u₂) (τ : ℂ) / unitFn u₂ (τ : ℂ)) -
        (Real.log ‖unitFn u₂ (τ : ℂ)‖ : ℂ) * (deriv (unitFn u₁) (τ : ℂ) / unitFn u₁ (τ : ℂ)) :=
    funext (beilinsonRegulatorForm_def u₁ u₂)
  rw [hfn]
  exact (hlog₁.mul (hcdU₂.div hcU₂ (unitFn_ne_zero hu₂))).sub
    (hlog₂.mul (hcdU₁.div hcU₁ (unitFn_ne_zero hu₁)))

private theorem unitFn_mul_eventuallyEq {H : Subgroup SL(2, ℤ)}
    {u v : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu : ∀ τ : ℍ,
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hv : ∀ τ : ℍ,
      (v : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (v : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (τ : ℍ) :
    unitFn (u * v) =ᶠ[𝓝 (τ : ℂ)] fun w ↦ unitFn u w * unitFn v w := by
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
  let z : ℍ := ⟨w, hw⟩
  have hof : UpperHalfPlane.ofComplex w = z := UpperHalfPlane.ofComplex_apply_of_im_pos hw
  have hmul := MeromorphicFunction.mul_apply (hu z).2 (hv z).2
  rw [unitFn, unitFn, unitFn, hof, Units.val_mul]
  exact MeromorphicFunction.finitePart_of_eq_coe hmul

/-- Left multiplicativity of `beilinsonRegulatorForm` on units holomorphic and nonzero on `ℍ`. -/
theorem beilinsonRegulatorForm_mul_left {H : Subgroup SL(2, ℤ)}
    {u₁ u₂ v : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu₁ : ∀ τ : ℍ,
      (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hu₂ : ∀ τ : ℍ,
      (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hv : ∀ τ : ℍ,
      (v : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (v : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
    beilinsonRegulatorForm (u₁ * u₂) v =
      beilinsonRegulatorForm u₁ v + beilinsonRegulatorForm u₂ v := by
  ext τ
  rw [Pi.add_apply, beilinsonRegulatorForm_def, beilinsonRegulatorForm_def,
    beilinsonRegulatorForm_def]
  have heq := unitFn_mul_eventuallyEq hu₁ hu₂ τ
  have hval : unitFn (u₁ * u₂) (τ : ℂ) = unitFn u₁ (τ : ℂ) * unitFn u₂ (τ : ℂ) := heq.eq_of_nhds
  have hd1 : DifferentiableAt ℂ (unitFn u₁) (τ : ℂ) :=
    (differentiableOn_unitFn hu₁).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  have hd2 : DifferentiableAt ℂ (unitFn u₂) (τ : ℂ) :=
    (differentiableOn_unitFn hu₂).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  have hderiv : deriv (unitFn (u₁ * u₂)) (τ : ℂ) =
      deriv (unitFn u₁) (τ : ℂ) * unitFn u₂ (τ : ℂ) +
        unitFn u₁ (τ : ℂ) * deriv (unitFn u₂) (τ : ℂ) := by
    rw [heq.deriv_eq, deriv_fun_mul hd1 hd2]
  have hlog : Real.log ‖unitFn (u₁ * u₂) (τ : ℂ)‖ =
      Real.log ‖unitFn u₁ (τ : ℂ)‖ + Real.log ‖unitFn u₂ (τ : ℂ)‖ := by
    rw [hval, Complex.norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (unitFn_ne_zero hu₁ τ))
      (norm_ne_zero_iff.mpr (unitFn_ne_zero hu₂ τ))]
  have h1 := unitFn_ne_zero hu₁ τ
  have h2 := unitFn_ne_zero hu₂ τ
  have h3 := unitFn_ne_zero hv τ
  rw [hlog, hval, hderiv]
  push_cast
  field_simp
  ring

/-- Right multiplicativity of `beilinsonRegulatorForm`. -/
theorem beilinsonRegulatorForm_mul_right {H : Subgroup SL(2, ℤ)}
    {u v₁ v₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu : ∀ τ : ℍ,
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hv₁ : ∀ τ : ℍ,
      (v₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (v₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hv₂ : ∀ τ : ℍ,
      (v₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (v₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
    beilinsonRegulatorForm u (v₁ * v₂) =
      beilinsonRegulatorForm u v₁ + beilinsonRegulatorForm u v₂ := by
  rw [beilinsonRegulatorForm_symm, beilinsonRegulatorForm_mul_left hv₁ hv₂ hu,
    neg_add, ← beilinsonRegulatorForm_symm u v₁, ← beilinsonRegulatorForm_symm u v₂]

/-- Left inversion law for `beilinsonRegulatorForm`. -/
theorem beilinsonRegulatorForm_inv_left {H : Subgroup SL(2, ℤ)}
    {u v : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu : ∀ τ : ℍ,
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hv : ∀ τ : ℍ,
      (v : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (v : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
    beilinsonRegulatorForm u⁻¹ v = -beilinsonRegulatorForm u v := by
  have hsum : beilinsonRegulatorForm u v + beilinsonRegulatorForm u⁻¹ v = 0 := by
    rw [← beilinsonRegulatorForm_mul_left hu (unit_holo_inv hu) hv, mul_inv_cancel,
      beilinsonRegulatorForm_one_left]
  exact eq_neg_of_add_eq_zero_right hsum

/-- Right inversion law for `beilinsonRegulatorForm`. -/
theorem beilinsonRegulatorForm_inv_right {H : Subgroup SL(2, ℤ)}
    {u v : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu : ∀ τ : ℍ,
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hv : ∀ τ : ℍ,
      (v : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (v : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
    beilinsonRegulatorForm u v⁻¹ = -beilinsonRegulatorForm u v := by
  rw [beilinsonRegulatorForm_symm, beilinsonRegulatorForm_inv_left hv hu, neg_neg,
    beilinsonRegulatorForm_symm]

/-- Weight-2 slash invariance of `beilinsonRegulatorForm` under `H.withCenter`. -/
theorem beilinsonRegulatorForm_slash {H : Subgroup SL(2, ℤ)}
    (u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ H.withCenter) :
    beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] γ = beilinsonRegulatorForm u₁ u₂ := by
  ext τ
  rw [ModularForm.SL_slash_apply, beilinsonRegulatorForm_def, beilinsonRegulatorForm_def]
  have hU1_smul : unitFn u₁ ((γ • τ : ℍ) : ℂ) = unitFn u₁ (τ : ℂ) := by
    have heq := unitFn_smul_eventuallyEq u₁ hγ τ
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos τ.im_pos] using heq.eq_of_nhds
  have hU2_smul : unitFn u₂ ((γ • τ : ℍ) : ℂ) = unitFn u₂ (τ : ℂ) := by
    have heq := unitFn_smul_eventuallyEq u₂ hγ τ
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos τ.im_pos] using heq.eq_of_nhds
  have hd1 := Matrix.ProjectiveSpecialLinearGroup.deriv_smul_mul_smulDeriv_of_eventuallyEq
    (W := unitFn u₁) (γ : PSL(2, ℝ)) (unitFn_smul_eventuallyEq u₁ hγ τ)
  have hd2 := Matrix.ProjectiveSpecialLinearGroup.deriv_smul_mul_smulDeriv_of_eventuallyEq
    (W := unitFn u₂) (γ : PSL(2, ℝ)) (unitFn_smul_eventuallyEq u₂ hγ τ)
  have hsd : Matrix.ProjectiveSpecialLinearGroup.smulDeriv (γ : PSL(2, ℝ)) τ =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) (τ : ℂ) ^ 2)⁻¹ :=
    Matrix.SpecialLinearGroup.smulDeriv_coe (γ : SL(2, ℝ)) τ
  have hsq : UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ ^ (-2 : ℤ) =
      Matrix.ProjectiveSpecialLinearGroup.smulDeriv (γ : PSL(2, ℝ)) τ := by
    rw [hsd, zpow_neg]
    norm_cast
  have hd1' : deriv (unitFn u₁) ((γ • τ : ℍ) : ℂ) *
      (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ ^ (-2 : ℤ)) =
      deriv (unitFn u₁) (τ : ℂ) := by
    rw [hsq]
    exact hd1
  have hd2' : deriv (unitFn u₂) ((γ • τ : ℍ) : ℂ) *
      (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ ^ (-2 : ℤ)) =
      deriv (unitFn u₂) (τ : ℂ) := by
    rw [hsq]
    exact hd2
  rw [hU1_smul, hU2_smul]
  calc
    ((Real.log ‖unitFn u₁ (τ : ℂ)‖ : ℂ) *
        (deriv (unitFn u₂) ((γ • τ : ℍ) : ℂ) / unitFn u₂ (τ : ℂ)) -
      (Real.log ‖unitFn u₂ (τ : ℂ)‖ : ℂ) *
        (deriv (unitFn u₁) ((γ • τ : ℍ) : ℂ) / unitFn u₁ (τ : ℂ))) *
        UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ ^ (-2 : ℤ)
      = (Real.log ‖unitFn u₁ (τ : ℂ)‖ : ℂ) *
          ((deriv (unitFn u₂) ((γ • τ : ℍ) : ℂ) *
            UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ ^ (-2 : ℤ)) / unitFn u₂ (τ : ℂ)) -
        (Real.log ‖unitFn u₂ (τ : ℂ)‖ : ℂ) *
          ((deriv (unitFn u₁) ((γ • τ : ℍ) : ℂ) *
            UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ ^ (-2 : ℤ)) / unitFn u₁ (τ : ℂ)) := by ring
    _ = _ := by rw [hd1', hd2']

/-- Compatibility of `beilinsonRegulatorForm` with finite-index pullback
`Subgroup.compactifiedQuotientComap`. -/
theorem beilinsonRegulatorForm_comap {Δ H : Subgroup SL(2, ℤ)}
    (h : Δ.map sl2zToPSL2R ≤ H.map sl2zToPSL2R)
    (u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
    beilinsonRegulatorForm
        (Units.map (Subgroup.compactifiedQuotientComap h).toMonoidHom u₁)
        (Units.map (Subgroup.compactifiedQuotientComap h).toMonoidHom u₂) =
      beilinsonRegulatorForm u₁ u₂ := by
  have hc (u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
      unitFn (Units.map (Subgroup.compactifiedQuotientComap h).toMonoidHom u) = unitFn u := by
    ext z
    rw [unitFn, unitFn]
    change (Subgroup.compactifiedQuotientComap h
        (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)).finitePart
        (ofQuotient (Quotient.mk _ (UpperHalfPlane.ofComplex z))) =
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient).finitePart
        (ofQuotient (Quotient.mk _ (UpperHalfPlane.ofComplex z)))
    rw [Subgroup.finitePart_compactifiedQuotientComap, Function.comp_apply,
      Subgroup.compactifiedQuotientMap_ofQuotient]
    rfl
  ext τ
  rw [beilinsonRegulatorForm_def, beilinsonRegulatorForm_def, hc u₁, hc u₂]

/-- Cusp asymptotics of a modular unit `u` on `X_H` without zeros or poles on `ℍ`: at every cusp
datum `D`, `log ‖u(D.scaling⁻¹ • τ)‖ = O(Im τ + 1)` and its logarithmic derivative
`(u'/u)(D.scaling⁻¹ • τ) · smulDeriv D.scaling⁻¹ τ = O(1)` as `Im τ → ∞`. -/
theorem unitFn_cusp_asymptotics {H : Subgroup SL(2, ℤ)}
    (D : (H.map sl2zToPSL2R).CuspDatum)
    {u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu : ∀ τ : ℍ,
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
    (fun τ : ℍ ↦ Real.log ‖unitFn u ((D.scaling⁻¹ • τ : ℍ) : ℂ)‖) =O[UpperHalfPlane.atImInfty]
        (fun τ : ℍ ↦ τ.im + 1) ∧
      (fun τ : ℍ ↦ (deriv (unitFn u) ((D.scaling⁻¹ • τ : ℍ) : ℂ) /
          unitFn u ((D.scaling⁻¹ • τ : ℍ) : ℂ)) *
          Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling⁻¹ τ) =O[UpperHalfPlane.atImInfty]
        (fun _ : ℍ ↦ (1 : ℝ)) := by
  let g : ℍ → ℂ := fun z ↦ unitFn u (z : ℂ)
  have hg_inv : ∀ (γ : MulAction.stabilizer (H.map sl2zToPSL2R) D.cusp) (z : ℍ),
      g (γ • z) = g z := by
    intro γ z
    simp only [g, unitFn_apply_coe]
    congr 2
    exact Quotient.sound ⟨γ.1, rfl⟩
  have hmero : _root_.MeromorphicAt (TauCeti.Subgroup.CuspDatum.cuspExtension D g) 0 := by
    have h1 := Subgroup.CompactifiedQuotient.meromorphicAt_cuspFunction_finitePart D
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
    have hfn : (fun z : ℍ ↦
        (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient).finitePart
          (ofQuotient (Quotient.mk _ (D.scaling⁻¹ • z)))) =
        fun z : ℍ ↦ g (D.scaling⁻¹ • z) :=
      funext fun z ↦ (unitFn_apply_coe u (D.scaling⁻¹ • z)).symm
    rw [TauCeti.Subgroup.CuspDatum.cuspExtension_def, ← hfn]
    exact h1
  have hne_top :
      _root_.meromorphicOrderAt (TauCeti.Subgroup.CuspDatum.cuspExtension D g) 0 ≠ ⊤ := by
    have hu0 : (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) ≠ 0 :=
      Units.ne_zero _
    have hl0 : laurentQExpansion D
        (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) ≠ 0 :=
      fun h ↦ hu0 (laurentQExpansion_injective D (by rw [h, map_zero]))
    have hot : (laurentQExpansion D
        (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)).orderTop ≠ ⊤ :=
      HahnSeries.orderTop_ne_top.mpr hl0
    rw [Subgroup.CompactifiedQuotient.orderTop_laurentQExpansion,
      TauCeti.RiemannSurface.MeromorphicFunction.order_apply] at hot
    have hmc : TauCeti.RiemannSurface.meromorphicOrderAt
        (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient).finitePart
          (ofCusp D.cuspOrbit) =
        _root_.meromorphicOrderAt (TauCeti.Subgroup.CuspDatum.cuspExtension D g) 0 :=
      Subgroup.CompactifiedQuotient.meromorphicOrderAt_ofCusp D
        (f := g) fun z ↦ by simp [g, unitFn_apply_coe]
    rwa [← hmc]
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne_top
  let Hfn := TauCeti.Subgroup.CuspDatum.twistedExtension D (-k) g
  have hTmero : _root_.MeromorphicAt Hfn 0 :=
    TauCeti.Subgroup.CuspDatum.meromorphicAt_twistedExtension_zero_of_meromorphicAt_cuspExtension
      D (-k) g hmero
  have hTord : _root_.meromorphicOrderAt Hfn 0 = 0 := by
    have hrel := open TauCeti.Subgroup in
      CuspDatum.meromorphicOrderAt_cuspExtension_eq_neg_add_meromorphicOrderAt_twistedExtension
        D (-k) g hTmero
    rw [← hk, neg_neg] at hrel
    have hrel' : ((k : ℤ) : WithTop ℤ) + 0 =
        ((k : ℤ) : WithTop ℤ) + _root_.meromorphicOrderAt Hfn 0 := by simpa using hrel
    exact (WithTop.add_left_cancel (WithTop.coe_ne_top) hrel').symm
  obtain ⟨c, hc0, hctend⟩ := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hTmero).mpr hTord
  obtain ⟨h, hh_an, hh_eq⟩ := hTmero.meromorphicOrderAt_nonneg_iff.mp (by rw [hTord])
  have hh0 : h 0 = c := tendsto_nhds_unique
    (hh_an.continuousAt.continuousWithinAt.tendsto) (hctend.congr' hh_eq)
  have hh0_ne : h 0 ≠ 0 := hh0.symm ▸ hc0
  have hcusp_eq : TauCeti.Subgroup.CuspDatum.cuspExtension D g =ᶠ[𝓝[≠] 0]
      fun q ↦ q ^ k * h q := by
    filter_upwards [TauCeti.Subgroup.CuspDatum.cuspExtension_eventuallyEq_zpow_mul_twistedExtension
      D (-k) g, hh_eq] with q hq1 hq2
    rw [hq1, neg_neg]
    change q ^ k * Hfn q = q ^ k * h q
    rw [hq2]
  have hq_tend : Tendsto
      (fun τ : ℍ ↦ ((TauCeti.Subgroup.CuspDatum.qCoordinate D (D.scaling⁻¹ • τ) :
        Complex.UnitDisc) : ℂ))
      UpperHalfPlane.atImInfty (𝓝[≠] 0) :=
    TauCeti.Subgroup.CuspDatum.tendsto_qCoordinate (D := D) (f := fun τ : ℍ ↦ D.scaling⁻¹ • τ)
      ((Filter.tendsto_id : Tendsto id UpperHalfPlane.atImInfty UpperHalfPlane.atImInfty).congr
        fun τ ↦ (smul_inv_smul D.scaling τ).symm)
  have hq_eq (τ : ℍ) :
      ((TauCeti.Subgroup.CuspDatum.qCoordinate D (D.scaling⁻¹ • τ) : Complex.UnitDisc) : ℂ) =
        Function.Periodic.qParam D.width τ := by
    rw [TauCeti.Subgroup.CuspDatum.coe_qCoordinate,
      TauCeti.Subgroup.CuspDatum.coordinate_inv_smul]
  have hU_eq (τ : ℍ) :
      unitFn u ((D.scaling⁻¹ • τ : ℍ) : ℂ) =
        TauCeti.Subgroup.CuspDatum.cuspExtension D g (Function.Periodic.qParam D.width τ) := by
    rw [← TauCeti.Subgroup.CuspDatum.coordinate_inv_smul D τ,
      TauCeti.Subgroup.CuspDatum.cuspExtension_coordinate D g hg_inv]
  have hlog_bd :
      (fun τ : ℍ ↦ Real.log ‖unitFn u ((D.scaling⁻¹ • τ : ℍ) : ℂ)‖) =O[UpperHalfPlane.atImInfty]
        (fun τ : ℍ ↦ τ.im + 1) := by
    have hlog_h : Tendsto (fun q : ℂ ↦ Real.log ‖h q‖) (𝓝[≠] 0) (𝓝 (Real.log ‖h 0‖)) :=
      ((hh_an.continuousAt.norm.log (norm_ne_zero_iff.mpr hh0_ne)).continuousWithinAt).tendsto
    have hlog_h_ev : (fun τ : ℍ ↦ Real.log ‖h (Function.Periodic.qParam D.width τ)‖) =O[
        UpperHalfPlane.atImInfty] (fun _ : ℍ ↦ (1 : ℝ)) := by
      have ht := hlog_h.comp (hq_tend.congr fun τ ↦ hq_eq τ)
      exact (ht.isBigO_one ℝ).congr' (Eventually.of_forall fun _ ↦ rfl)
        (Eventually.of_forall fun _ ↦ rfl)
    have him_pos : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty, (1 : ℝ) ≤ τ.im := by
      rw [Filter.eventually_iff, UpperHalfPlane.atImInfty_mem]
      exact ⟨1, fun _ hz ↦ hz⟩
    have h1_bigO : (fun _ : ℍ ↦ (1 : ℝ)) =O[UpperHalfPlane.atImInfty] (fun τ : ℍ ↦ τ.im + 1) :=
      IsBigO.of_bound 1 (by
        filter_upwards [him_pos] with τ hτ
        rw [norm_one, Real.norm_of_nonneg (by linarith [τ.im_pos])]
        linarith)
    have him_bigO : (fun τ : ℍ ↦ τ.im) =O[UpperHalfPlane.atImInfty] (fun τ : ℍ ↦ τ.im + 1) :=
      IsBigO.of_bound 1 (by
        filter_upwards [him_pos] with τ _
        rw [Real.norm_of_nonneg τ.im_pos.le, Real.norm_of_nonneg (by positivity)]
        linarith)
    have hev_eq : (fun τ : ℍ ↦ Real.log ‖unitFn u ((D.scaling⁻¹ • τ : ℍ) : ℂ)‖) =ᶠ[
        UpperHalfPlane.atImInfty]
        fun τ : ℍ ↦
          (-2 * Real.pi * (k : ℝ) / D.width) * τ.im +
            Real.log ‖h (Function.Periodic.qParam D.width τ)‖ := by
      have hq_mem : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty,
          Function.Periodic.qParam D.width τ ∈ {q : ℂ |
            TauCeti.Subgroup.CuspDatum.cuspExtension D g q = q ^ k * h q ∧ h q ≠ 0} := by
        refine (hq_tend.congr fun τ ↦ hq_eq τ).eventually ?_
        exact hcusp_eq.and
          ((hh_an.continuousAt.eventually_ne hh0_ne).filter_mono nhdsWithin_le_nhds)
      filter_upwards [hq_mem] with τ ⟨hq1, hq2⟩
      rw [hU_eq τ, hq1, Complex.norm_mul, norm_zpow]
      have hq_norm : ‖Function.Periodic.qParam D.width τ‖ =
          Real.exp (-2 * Real.pi * τ.im / D.width) := by
        rw [Function.Periodic.qParam,
          show (2 * ↑Real.pi * Complex.I * (τ : ℂ) / ↑D.width : ℂ) =
            ((-2 * Real.pi * τ.im / D.width : ℝ) : ℂ) +
              ((2 * Real.pi * τ.re / D.width : ℝ) : ℂ) * Complex.I by
            apply Complex.ext <;> simp [div_eq_mul_inv]]
        rw [Complex.exp_add, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hq_pos : ‖Function.Periodic.qParam D.width τ‖ ≠ 0 := by rw [hq_norm]; positivity
      rw [Real.log_mul (zpow_ne_zero _ hq_pos) (norm_ne_zero_iff.mpr hq2), Real.log_zpow,
        hq_norm, Real.log_exp]
      ring
    refine (((him_bigO.const_mul_left (-2 * Real.pi * (k : ℝ) / D.width)).add
      (hlog_h_ev.trans h1_bigO)).congr' hev_eq.symm (Eventually.of_forall fun _ ↦ rfl))
  have hderiv_bd :
      (fun τ : ℍ ↦ (deriv (unitFn u) ((D.scaling⁻¹ • τ : ℍ) : ℂ) /
          unitFn u ((D.scaling⁻¹ • τ : ℍ) : ℂ)) *
          Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling⁻¹ τ) =O[UpperHalfPlane.atImInfty]
        (fun _ : ℍ ↦ (1 : ℝ)) := by
    let φ := TauCeti.Subgroup.CuspDatum.cuspExtension D g
    have hg_diff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := fun w ↦
      ((MeromorphicFunction.mdifferentiableAt_finitePart (hu w).2).comp w
        ((mdifferentiable_ofQuotient _).comp w
          (Subgroup.mdifferentiable_quotientMk _ _))).congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ unitFn_apply_coe u v)
    have hchain (τ : ℍ) :
        (deriv (unitFn u) ((D.scaling⁻¹ • τ : ℍ) : ℂ) /
          unitFn u ((D.scaling⁻¹ • τ : ℍ) : ℂ)) *
          Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling⁻¹ τ =
          (2 * Real.pi * Complex.I / D.width) *
            (Function.Periodic.qParam D.width τ *
              deriv φ (Function.Periodic.qParam D.width τ) /
              φ (Function.Periodic.qParam D.width τ)) := by
      let z : ℍ := D.scaling⁻¹ • τ
      have hcoord_deriv : HasDerivAt
          (fun w : ℂ ↦ TauCeti.Subgroup.CuspDatum.coordinate D (UpperHalfPlane.ofComplex w))
          (TauCeti.Subgroup.CuspDatum.coordinate D z * (2 * Real.pi * Complex.I / D.width) *
            Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling z) (z : ℂ) :=
        TauCeti.Subgroup.CuspDatum.hasDerivAt_coordinate D z
      have hφ_diff : DifferentiableAt ℂ φ (TauCeti.Subgroup.CuspDatum.coordinate D z) :=
        TauCeti.Subgroup.CuspDatum.differentiableAt_cuspExtension_of_ne_zero D g hg_inv hg_diff
          (TauCeti.Subgroup.CuspDatum.coordinate_ne_zero D z)
          (TauCeti.Subgroup.CuspDatum.norm_coordinate_lt_one D z)
      have hφ_diff' : DifferentiableAt ℂ φ
          (TauCeti.Subgroup.CuspDatum.coordinate D (UpperHalfPlane.ofComplex (z : ℂ))) := by
        rwa [UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos]
      have hcomp_eq : unitFn u =ᶠ[𝓝 (z : ℂ)]
          fun w ↦ φ (TauCeti.Subgroup.CuspDatum.coordinate D (UpperHalfPlane.ofComplex w)) := by
        filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
        have hof := UpperHalfPlane.ofComplex_apply_of_im_pos hw
        have hc := TauCeti.Subgroup.CuspDatum.cuspExtension_coordinate D g hg_inv ⟨w, hw⟩
        have hw_g : unitFn u w = g ⟨w, hw⟩ := by
          rw [unitFn, hof]
          exact (unitFn_apply_coe u ⟨w, hw⟩).symm
        calc
          unitFn u w = g ⟨w, hw⟩ := hw_g
          _ = φ (TauCeti.Subgroup.CuspDatum.coordinate D ⟨w, hw⟩) := hc.symm
          _ = φ (TauCeti.Subgroup.CuspDatum.coordinate D (UpperHalfPlane.ofComplex w)) := by
            rw [hof]
      have hdU : deriv (unitFn u) (z : ℂ) =
          deriv φ (TauCeti.Subgroup.CuspDatum.coordinate D z) *
            (TauCeti.Subgroup.CuspDatum.coordinate D z * (2 * Real.pi * Complex.I / D.width) *
              Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling z) := by
        have hfn_comp :
            (fun w : ℂ ↦ φ (TauCeti.Subgroup.CuspDatum.coordinate D
              (UpperHalfPlane.ofComplex w))) =
              φ ∘ fun w : ℂ ↦ TauCeti.Subgroup.CuspDatum.coordinate D
                (UpperHalfPlane.ofComplex w) :=
          rfl
        have hd : deriv (fun w : ℂ ↦ φ (TauCeti.Subgroup.CuspDatum.coordinate D
            (UpperHalfPlane.ofComplex w))) (z : ℂ) =
            deriv φ (TauCeti.Subgroup.CuspDatum.coordinate D z) *
              (TauCeti.Subgroup.CuspDatum.coordinate D z * (2 * Real.pi * Complex.I / D.width) *
                Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling z) := by
          have hc := (hφ_diff'.hasDerivAt.comp (z : ℂ) hcoord_deriv).deriv
          rw [hfn_comp, hc]
          congr 2
          exact congrArg (TauCeti.Subgroup.CuspDatum.coordinate D)
            (UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos)
        rw [hcomp_eq.deriv_eq, hd]
      have hsd_inv : Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling z *
          Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling⁻¹ τ = 1 := by
        have hinv := Matrix.ProjectiveSpecialLinearGroup.smulDeriv_inv D.scaling⁻¹ τ
        rw [inv_inv] at hinv
        rw [show z = D.scaling⁻¹ • τ from rfl, hinv]
        exact inv_mul_cancel₀ (Matrix.ProjectiveSpecialLinearGroup.smulDeriv_ne_zero D.scaling⁻¹ τ)
      have hcz : TauCeti.Subgroup.CuspDatum.coordinate D z =
          Function.Periodic.qParam D.width τ :=
        TauCeti.Subgroup.CuspDatum.coordinate_inv_smul D τ
      rw [hdU, hU_eq τ, hcz]
      calc
        deriv φ (Function.Periodic.qParam D.width τ) *
            (Function.Periodic.qParam D.width τ * (2 * Real.pi * Complex.I / D.width) *
              Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling z) /
            φ (Function.Periodic.qParam D.width τ) *
            Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling⁻¹ τ
          = (2 * Real.pi * Complex.I / D.width) *
              (Function.Periodic.qParam D.width τ *
                deriv φ (Function.Periodic.qParam D.width τ) /
                φ (Function.Periodic.qParam D.width τ)) *
              (Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling z *
                Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling⁻¹ τ) := by ring
        _ = _ := by rw [hsd_inv, mul_one]
    have hlogderiv_tend :
        Tendsto (fun q : ℂ ↦ q * deriv φ q / φ q) (𝓝[≠] 0) (𝓝 (k : ℂ)) := by
      have hev_der : (fun q : ℂ ↦ q * deriv φ q / φ q) =ᶠ[𝓝[≠] 0]
          fun q ↦ (k : ℂ) + q * deriv h q / h q := by
        have hcomb : ∀ᶠ q : ℂ in 𝓝[≠] 0,
            q ∈ {t : ℂ | φ t = t ^ k * h t} ∩ {t : ℂ | h t ≠ 0 ∧ AnalyticAt ℂ h t} := by
          refine hcusp_eq.and ?_
          exact ((hh_an.continuousAt.eventually_ne hh0_ne).and
            hh_an.eventually_analyticAt).filter_mono nhdsWithin_le_nhds
        obtain ⟨r, hr0, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp hcomb
        refine Metric.mem_nhdsWithin_iff.mpr ⟨r, hr0, fun q ⟨hqb, hq0⟩ ↦ ?_⟩
        obtain ⟨hq_eq, hqh, hqa⟩ := hr_sub ⟨hqb, hq0⟩
        change φ q = q ^ k * h q at hq_eq
        change q * deriv φ q / φ q = (k : ℂ) + q * deriv h q / h q
        have hnhds : φ =ᶠ[𝓝 q] fun t : ℂ ↦ t ^ k * h t := by
          filter_upwards [(Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hqb, hq0⟩]
            with t ⟨htb, ht0⟩
          exact (hr_sub ⟨htb, ht0⟩).1
        have hd_pow : HasDerivAt (fun t : ℂ ↦ t ^ k) ((k : ℂ) * q ^ (k - 1)) q :=
          hasDerivAt_zpow k q (Or.inl hq0)
        have hd_mul : HasDerivAt (fun t : ℂ ↦ t ^ k * h t)
            (((k : ℂ) * q ^ (k - 1)) * h q + q ^ k * deriv h q) q :=
          hd_pow.mul hqa.differentiableAt.hasDerivAt
        rw [hq_eq, hnhds.deriv_eq, hd_mul.deriv]
        have hqp : q * q ^ (k - 1) = q ^ k := by
          calc
            q * q ^ (k - 1) = q ^ (1 : ℤ) * q ^ (k - 1) := by rw [zpow_one]
            _ = q ^ (1 + (k - 1)) := (zpow_add₀ hq0 1 (k - 1)).symm
            _ = q ^ k := by congr 1; ring
        have hqpow0 : q ^ k ≠ 0 := zpow_ne_zero k hq0
        field_simp [hq0, hqh, hqpow0]
        linear_combination (k : ℂ) * h q * hqp
      have ht_rhs :
          Tendsto (fun q : ℂ ↦ (k : ℂ) + q * deriv h q / h q) (𝓝[≠] 0) (𝓝 (k : ℂ)) := by
        have hcont : ContinuousAt (fun q : ℂ ↦ (k : ℂ) + q * deriv h q / h q) 0 :=
          continuousAt_const.add ((continuousAt_id.mul hh_an.deriv.continuousAt).div
            hh_an.continuousAt hh0_ne)
        simpa using hcont.continuousWithinAt.tendsto
      exact ht_rhs.congr' hev_der.symm
    have hcomp_tend : Tendsto (fun τ : ℍ ↦ (deriv (unitFn u) ((D.scaling⁻¹ • τ : ℍ) : ℂ) /
          unitFn u ((D.scaling⁻¹ • τ : ℍ) : ℂ)) *
          Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling⁻¹ τ)
        UpperHalfPlane.atImInfty (𝓝 ((2 * Real.pi * Complex.I / D.width) * (k : ℂ))) := by
      have hmul_tend :=
        (tendsto_const_nhds (x := (2 * Real.pi * Complex.I / D.width))).mul
          (hlogderiv_tend.comp (hq_tend.congr fun τ ↦ hq_eq τ))
      exact hmul_tend.congr fun τ ↦ (hchain τ).symm
    exact hcomp_tend.isBigO_one ℝ
  exact ⟨hlog_bd, hderiv_bd⟩

end PaperLib.NumberTheory.ModularForms
