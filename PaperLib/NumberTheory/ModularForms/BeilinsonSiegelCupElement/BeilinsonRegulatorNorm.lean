/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.CongruenceFieldNorm
public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.BeilinsonRegulatorPairing

import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Holomorphic
import TauCeti.GroupTheory.QuotientGroup.ThirdIso
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.NumberTheory.ModularForms.Petersson.Adjoint

/-!
# Norm Compatibility of the Beilinson Regulator Pairing

This module proves that the archimedean Beilinson regulator pairing
`PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing` vanishes on unit-norm constants
(in particular on torsion signs `(-1)^E`), admits an integral representation over any fundamental
domain of `H.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))`, and satisfies left and right
norm compatibility against `PaperLib.NumberTheory.ModularForms.subgroupFunctionFieldNorm`:
pairing `{N_{Δ/H}(v), u}` against `f` equals pairing `{v, comap u}` against
`CuspForm.restrict f`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.NumberTheory.ModularForms.unitFn_differentiableAt`,
  `PaperLib.NumberTheory.ModularForms.unitFn_algebraMap`,
  `PaperLib.NumberTheory.ModularForms.unitFn_comap_apply`,
  `PaperLib.NumberTheory.ModularForms.unitFn_smul_of_mem`: analytic evaluation, constant
  evaluation, pullback invariance, and `H`-invariance for
  `PaperLib.NumberTheory.ModularForms.unitFn`.
* `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_const_left`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_const_right`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_neg_one_pow_left`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_neg_one_pow_right`: vanishing on
  unit-norm constants and `(-1)^E`.
* `PaperLib.NumberTheory.ModularForms.petersson_beilinsonRegulatorForm_psl_smul_of_mem`,
  `PaperLib.NumberTheory.ModularForms.integrableOn_petersson_beilinsonRegulatorForm_smul_fdo`,
  `beilinsonRegulatorPairing_eq_peterssonInner_of_isFundamentalDomain` (in
  `PaperLib.NumberTheory.ModularForms`): `H`-invariance, integrability on `δ • fdo`, and integral
  representation over any fundamental domain for `H` in `PSL(2, ℤ)`.
* `PaperLib.NumberTheory.ModularForms.isFundamentalDomain_iUnion_smul_of_transversal`: lifting a
  fundamental domain across right-coset representatives of `Δ·{±I} \ H·{±I}`.
* `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_milnorNorm_left`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_milnorNorm_right`: left and right
  norm compatibility against `PaperLib.NumberTheory.ModularForms.subgroupFunctionFieldNorm`.

## References

* [A. A. Beilinson, *Higher regulators and values of L-functions*][beilinson1985] (1985),
  J. Soviet Math. 30, 2036--2070.
* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1.
* [A. J. Scholl, *An introduction to Kato's Euler systems*][scholl1998] (1998), LMS Lecture
  Note Ser. 254, Cambridge Univ. Press, 379--460.
-/

public noncomputable section

open Complex Filter MeasureTheory ModularGroup UpperHalfPlane TauCeti
open TauCeti.RiemannSurface _root_.Subgroup.CompactifiedQuotient
open Matrix Matrix.SpecialLinearGroup

open scoped ComplexConjugate Manifold MatrixGroups ModularForm OnePoint Pointwise Real Topology

namespace PaperLib.NumberTheory.ModularForms

/-! ### Basic analytic helpers for `unitFn` -/

section AnalyticHelpers

/-- Holomorphicity of `unitFn u` on `ℂ` near any point `τ : ℍ` where `u` is finite on `ℍ`. -/
theorem unitFn_differentiableAt {H : Subgroup SL(2, ℤ)}
    {u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu : ∀ τ : ℍ, (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ∞) (τ : ℍ) :
    DifferentiableAt ℂ (unitFn u) (τ : ℂ) := by
  have hmd : MDiff fun w : ℍ ↦
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient).finitePart
        (ofQuotient (Quotient.mk _ w)) := by
    intro w
    have hm1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient).finitePart
        (ofQuotient (Quotient.mk _ w)) :=
      MeromorphicFunction.mdifferentiableAt_finitePart (hu w)
    have hm2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun x : ℍ ↦
          (ofQuotient (Quotient.mk _ x) : (H.map sl2zToPSL2R).CompactifiedQuotient)) w :=
      (Subgroup.CompactifiedQuotient.mdifferentiable_ofQuotient (Quotient.mk _ w)).comp w
        (Subgroup.mdifferentiable_quotientMk _ w)
    exact hm1.comp w hm2
  have hon : DifferentiableOn ℂ (unitFn u) {z : ℂ | 0 < z.im} := by
    have hEq : (fun w : ℍ ↦
          (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient).finitePart
            (ofQuotient (Quotient.mk _ w))) ∘
        UpperHalfPlane.ofComplex = unitFn u := by
      funext z
      exact (unitFn_def u z).symm
    simpa only [hEq] using UpperHalfPlane.mdifferentiable_iff.mp hmd
  exact hon.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

/-- Constant unit evaluation of `unitFn` on `algebraMap ℂ (MeromorphicFunction X_H)`. -/
theorem unitFn_algebraMap (H : Subgroup SL(2, ℤ)) (z : ℂˣ) (w : ℂ) :
    unitFn (Units.map (algebraMap ℂ
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom z) w =
      (z : ℂ) := by
  simp [unitFn_def, MeromorphicFunction.finitePart_algebraMap]

/-- Pullback invariance of `unitFn` along `compactifiedQuotientComap`. -/
theorem unitFn_comap_apply {Δ H : Subgroup SL(2, ℤ)}
    (h : Δ.map sl2zToPSL2R ≤ H.map sl2zToPSL2R)
    (u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) (w : ℂ) :
    unitFn (Units.map (Subgroup.compactifiedQuotientComap h).toRingHom.toMonoidHom u) w =
      unitFn u w := by
  simp [unitFn_def, Subgroup.finitePart_compactifiedQuotientComap,
    Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk]

/-- `H`-invariance of `unitFn u` on `ℍ`. -/
theorem unitFn_smul_of_mem {H : Subgroup SL(2, ℤ)}
    (u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ H) (τ : ℍ) :
    unitFn u ((γ • τ : ℍ) : ℂ) = unitFn u (τ : ℂ) := by
  rw [unitFn_apply_coe, unitFn_apply_coe]
  have hmem : sl2zToPSL2R γ ∈ H.map sl2zToPSL2R := ⟨γ, hγ, rfl⟩
  have hq : (Quotient.mk (MulAction.orbitRel (H.map sl2zToPSL2R) ℍ) (γ • τ)) =
      Quotient.mk _ τ := Quotient.sound <| MulAction.orbitRel_apply.mpr <| by
    refine ⟨⟨sl2zToPSL2R γ, hmem⟩, ?_⟩
    exact UpperHalfPlane.sl2zToPSL2R_smul γ τ
  rw [hq]

private lemma deriv_finset_prod_div {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ) (z : ℂ)
    (hd : ∀ i ∈ s, DifferentiableAt ℂ (g i) z) (hne : ∀ i ∈ s, g i z ≠ 0) :
    deriv (fun w ↦ ∏ i ∈ s, g i w) z / (∏ i ∈ s, g i z) =
      ∑ i ∈ s, deriv (g i) z / g i z := by
  classical
  have hdiff_prod : ∀ t : Finset ι, (∀ i ∈ t, DifferentiableAt ℂ (g i) z) →
      DifferentiableAt ℂ (fun w ↦ ∏ i ∈ t, g i w) z := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have hda : DifferentiableAt ℂ (g a) z := ht a (Finset.mem_insert_self a t)
      have hdt : DifferentiableAt ℂ (fun w ↦ ∏ i ∈ t, g i w) z :=
        ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      have hprod_t : (fun w ↦ ∏ i ∈ insert a t, g i w) = fun w ↦ g a w * ∏ i ∈ t, g i w := by
        funext w
        exact Finset.prod_insert ha
      rw [hprod_t]
      exact hda.fun_mul hdt
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hda : DifferentiableAt ℂ (g a) z := hd a (Finset.mem_insert_self a s)
    have hds : DifferentiableAt ℂ (fun w ↦ ∏ i ∈ s, g i w) z :=
      hdiff_prod s fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
    have hprod : (fun w ↦ ∏ i ∈ insert a s, g i w) = fun w ↦ g a w * ∏ i ∈ s, g i w := by
      funext w
      exact Finset.prod_insert ha
    have hna : g a z ≠ 0 := hne a (Finset.mem_insert_self a s)
    have hns : (∏ i ∈ s, g i z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)
    rw [hprod, deriv_fun_mul hda hds, Finset.prod_insert ha, Finset.sum_insert ha,
      ← ih (fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hne i (Finset.mem_insert_of_mem hi))]
    field_simp [hna, hns]

end AnalyticHelpers

/-! ### Vanishing on unit-norm constants and fundamental-domain integrals -/

section ConstAndDomain

/-- Pairing a unit-norm constant on the left with any meromorphic unit against a weight-2
cusp form vanishes identically. -/
theorem beilinsonRegulatorPairing_const_left {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1)
    (u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (f : CuspForm (H.map (mapGL ℝ)) 2) :
    beilinsonRegulatorPairing (Units.map (algebraMap ℂ
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom z) u₂ f = 0 := by
  have hform : beilinsonRegulatorForm (Units.map (algebraMap ℂ
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom z) u₂ = 0 := by
    funext τ
    rw [beilinsonRegulatorForm_def, unitFn_algebraMap, hz, Real.log_one, Complex.ofReal_zero,
      zero_mul, zero_sub]
    have hderiv : deriv (unitFn (Units.map (algebraMap ℂ
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom z)) (τ : ℂ) =
        0 := by
      have hconst : (unitFn (Units.map (algebraMap ℂ
          (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom z)) =
          fun _ ↦ (z : ℂ) := funext (unitFn_algebraMap H z)
      rw [hconst, deriv_const']
    rw [hderiv, zero_div, mul_zero, neg_zero]
    rfl
  rw [beilinsonRegulatorPairing_def, hform]
  simp

/-- Pairing any meromorphic unit with a unit-norm constant on the right vanishes identically. -/
theorem beilinsonRegulatorPairing_const_right {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (u₁ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1)
    (f : CuspForm (H.map (mapGL ℝ)) 2) :
    beilinsonRegulatorPairing u₁ (Units.map (algebraMap ℂ
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom z) f = 0 := by
  rw [beilinsonRegulatorPairing_symm, beilinsonRegulatorPairing_const_left z hz u₁ f, neg_zero]

/-- Pairing a sign constant `(-1)^E` on the left vanishes identically. -/
theorem beilinsonRegulatorPairing_neg_one_pow_left {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (E : ℤ) (u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (f : CuspForm (H.map (mapGL ℝ)) 2) :
    beilinsonRegulatorPairing (Units.map (algebraMap ℂ
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom
      ((-1 : ℂˣ) ^ E)) u₂ f = 0 :=
  beilinsonRegulatorPairing_const_left ((-1 : ℂˣ) ^ E) (by simp) u₂ f

/-- Pairing a sign constant `(-1)^E` on the right vanishes identically. -/
theorem beilinsonRegulatorPairing_neg_one_pow_right {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (u₁ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) (E : ℤ)
    (f : CuspForm (H.map (mapGL ℝ)) 2) :
    beilinsonRegulatorPairing u₁ (Units.map (algebraMap ℂ
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom
      ((-1 : ℂˣ) ^ E)) f = 0 :=
  beilinsonRegulatorPairing_const_right u₁ ((-1 : ℂˣ) ^ E) (by simp) f

/-- `H`-invariance of the Petersson integrand for `beilinsonRegulatorForm` and `f : S₂(H)`. -/
theorem petersson_beilinsonRegulatorForm_psl_smul_of_mem {H : Subgroup SL(2, ℤ)}
    (u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (f : CuspForm (H.map (mapGL ℝ)) 2)
    (g : H.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) (τ : ℍ) :
    UpperHalfPlane.petersson 2 (beilinsonRegulatorForm u₁ u₂) ⇑f ((g : PSL(2, ℤ)) • τ) =
      UpperHalfPlane.petersson 2 (beilinsonRegulatorForm u₁ u₂) ⇑f τ := by
  obtain ⟨γ, hγ, hγ_eq⟩ := g.2
  rw [← hγ_eq, QuotientGroup.mk'_apply, pslMk_smul]
  have h1 : beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] γ = beilinsonRegulatorForm u₁ u₂ :=
    beilinsonRegulatorForm_slash u₁ u₂ (H.le_withCenter hγ)
  have h2 : (⇑f ∣[(2 : ℤ)] γ) = ⇑f :=
    SlashInvariantFormClass.SL_slash_eq f _ hγ
  rw [← petersson_slash_SL 2 (beilinsonRegulatorForm u₁ u₂) ⇑f γ τ, h1, h2]

/-- Integrability of the Petersson integrand for `beilinsonRegulatorForm` on `δ • fdo`. -/
theorem integrableOn_petersson_beilinsonRegulatorForm_smul_fdo {H : Subgroup SL(2, ℤ)}
    [H.FiniteIndex]
    {u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu₁ : ∀ τ : ℍ, (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hu₂ : ∀ τ : ℍ, (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (f : CuspForm (H.map (mapGL ℝ)) 2) (δ : SL(2, ℤ)) :
    IntegrableOn (UpperHalfPlane.petersson 2 (beilinsonRegulatorForm u₁ u₂) ⇑f)
      (δ • ModularGroup.fdo) volume := by
  have hint := integrableOn_petersson_beilinsonRegulatorForm hu₁ hu₂ f δ
  have hcomp : ((UpperHalfPlane.petersson 2 (beilinsonRegulatorForm u₁ u₂) ⇑f) ∘ (δ • ·)) =
      fun τ ↦ UpperHalfPlane.petersson 2 (beilinsonRegulatorForm u₁ u₂ ∣[(2 : ℤ)] δ)
        (⇑f ∣[(2 : ℤ)] δ) τ := by
    funext τ
    exact (petersson_slash_SL 2 _ _ δ τ).symm
  have hfd : IntegrableOn (UpperHalfPlane.petersson 2 (beilinsonRegulatorForm u₁ u₂) ⇑f)
      (δ • ModularGroup.fd) volume := by
    rw [← Set.image_smul, (measurePreserving_smul δ volume).integrableOn_image
      (measurableEmbedding_const_smul δ)]
    rwa [hcomp]
  exact hfd.mono_set (Set.smul_set_mono fdo_subset_fd)

/-- The Beilinson regulator pairing equals the Petersson integral over any fundamental domain
for the image of `H` in `PSL(2, ℤ)`. -/
theorem beilinsonRegulatorPairing_eq_peterssonInner_of_isFundamentalDomain
    {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu₁ : ∀ τ : ℍ, (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₁ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hu₂ : ∀ τ : ℍ, (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u₂ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (f : CuspForm (H.map (mapGL ℝ)) 2) {S : Set ℍ}
    (hS : MeasureTheory.IsFundamentalDomain
      (H.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) S volume) :
    beilinsonRegulatorPairing u₁ u₂ f =
      UpperHalfPlane.peterssonInner 2 S (beilinsonRegulatorForm u₁ u₂) ⇑f := by
  let S₀ : Set ℍ := ⋃ q : SL(2, ℤ) ⧸ H.withCenter, (q.out)⁻¹ • fdo
  have hS₀ : MeasureTheory.IsFundamentalDomain
      (H.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) S₀ volume :=
    isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter H
  have heq₀ : beilinsonRegulatorPairing u₁ u₂ f =
      UpperHalfPlane.peterssonInner 2 S₀ (beilinsonRegulatorForm u₁ u₂) ⇑f := by
    rw [UpperHalfPlane.peterssonInner_def, integral_iUnion_fintype
        (fun q ↦ (isOpen_smul_fdo _).measurableSet)
        (ModularGroup.pairwise_disjoint_smul_fdo_out_withCenter H)
        (fun q ↦ integrableOn_petersson_beilinsonRegulatorForm_smul_fdo hu₁ hu₂ f (q.out)⁻¹),
      beilinsonRegulatorPairing_def]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [UpperHalfPlane.peterssonInner_slash_slash_SL]
    have hae : ((((q.out)⁻¹ : SL(2, ℤ)) • fd : Set ℍ)) =ᵐ[volume]
        (((q.out)⁻¹ : SL(2, ℤ)) • fdo) := by
      rw [ModularGroup.sl_smul_set, ModularGroup.sl_smul_set]
      exact (MeasureTheory.smul_set_ae_eq _).mpr fd_ae_eq_fdo
    rw [UpperHalfPlane.peterssonInner_congr_set hae, UpperHalfPlane.peterssonInner_def]
  rw [heq₀, UpperHalfPlane.peterssonInner_def, UpperHalfPlane.peterssonInner_def]
  exact hS₀.setIntegral_eq hS fun g τ ↦ petersson_beilinsonRegulatorForm_psl_smul_of_mem u₁ u₂ f g τ

end ConstAndDomain

/-! ### Compatibility with the function-field norm -/

section NormCompat

private lemma exists_withCenter_coset_transversal {Δ H : Subgroup SL(2, ℤ)} [Δ.FiniteIndex]
    (hΔH : Δ ≤ H) :
    ∃ (ι : Type) (_ : Fintype ι) (γ : ι → SL(2, ℤ)) (hγ : ∀ i, γ i ∈ H),
      Function.Bijective (fun i ↦ (QuotientGroup.mk ⟨(γ i)⁻¹,
        H.le_withCenter (H.inv_mem (hγ i))⟩ :
        H.withCenter ⧸ Δ.withCenter.subgroupOf H.withCenter)) := by
  classical
  let ι := H.withCenter ⧸ Δ.withCenter.subgroupOf H.withCenter
  have hfin : Finite ι := by
    have : H.withCenter.FiniteIndex :=
      Subgroup.finiteIndex_of_le (hΔH.trans H.le_withCenter)
    have : Δ.withCenter.FiniteIndex := Subgroup.finiteIndex_of_le Δ.le_withCenter
    exact Subgroup.finite_quotient_of_finiteIndex
  let _instFin : Fintype ι := Fintype.ofFinite ι
  let γ : ι → SL(2, ℤ) := fun q ↦
    (Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp q.out.2).choose⁻¹
  have hγ : ∀ q, γ q ∈ H := fun q ↦
    H.inv_mem (Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp q.out.2).choose_spec.1
  have hmk : ∀ q, (QuotientGroup.mk ⟨(γ q)⁻¹, H.le_withCenter (H.inv_mem (hγ q))⟩ : ι) = q := by
    intro q
    let hspec := (Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp q.out.2).choose_spec
    have hrel : (⟨(γ q)⁻¹, H.le_withCenter (H.inv_mem (hγ q))⟩ : H.withCenter)⁻¹ * q.out ∈
        Δ.withCenter.subgroupOf H.withCenter := by
      rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
      change (((γ q)⁻¹)⁻¹ * (q.out : SL(2, ℤ))) ∈ Δ.withCenter
      rw [inv_inv]
      rcases hspec.2 with hEq | hEq
      · rw [show γ q = _ from rfl, hEq, inv_mul_cancel]
        exact Δ.withCenter.one_mem
      · rw [show γ q = _ from rfl, hEq, mul_neg, inv_mul_cancel]
        exact Δ.center_le_withCenter (Subgroup.mem_center_iff.mpr fun g ↦ by simp)
    have heq : (QuotientGroup.mk ⟨(γ q)⁻¹, H.le_withCenter (H.inv_mem (hγ q))⟩ : ι) =
        QuotientGroup.mk q.out := QuotientGroup.eq.mpr hrel
    rw [heq, QuotientGroup.out_eq']
  refine ⟨ι, _instFin, γ, hγ, ?_⟩
  rw [show (fun i ↦
      (QuotientGroup.mk ⟨(γ i)⁻¹, H.le_withCenter (H.inv_mem (hγ i))⟩ : ι)) = id from
    funext hmk]
  exact Function.bijective_id

private lemma norm_unit_holo_ne_zero {Δ H : Subgroup SL(2, ℤ)} [Δ.FiniteIndex] [H.FiniteIndex]
    (K : ℕ) [NeZero K] (hK : _root_.CongruenceSubgroup.Gamma K ≤ Δ) (hΔH : Δ ≤ H)
    {ι : Type*} [Fintype ι] (γ : ι → SL(2, ℤ)) (hγ : ∀ i, γ i ∈ H)
    (hbij : Function.Bijective (fun i ↦ (QuotientGroup.mk ⟨(γ i)⁻¹,
      H.le_withCenter (H.inv_mem (hγ i))⟩ :
      H.withCenter ⧸ Δ.withCenter.subgroupOf H.withCenter)))
    {v : (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hv : ∀ τ : ℍ, (v : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (v : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    {nv : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hnv_eq : (nv : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) =
      subgroupFunctionFieldNorm hΔH (v : MeromorphicFunction _)) :
    (∀ τ : ℍ, (nv : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (nv : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞) ∧
    (∀ τ : ℍ, unitFn nv (τ : ℂ) = ∏ i, unitFn v ((γ i • τ : ℍ) : ℂ)) := by
  have hval : ∀ τ : ℍ,
      (nv : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) =
      ((∏ i, unitFn v ((γ i • τ : ℍ) : ℂ) : ℂ) : OnePoint ℂ) := by
    intro τ
    have hcom := comap_subgroupFunctionFieldNorm_apply_ofQuotient K hK hΔH γ hγ hbij
      (v : MeromorphicFunction _) τ (fun i ↦ unitFn v ((γ i • τ : ℍ) : ℂ)) fun i ↦ by
      rw [unitFn_apply_coe, MeromorphicFunction.coe_finitePart (hv (γ i • τ)).2]
    rw [Subgroup.compactifiedQuotientComap_apply, Subgroup.compactifiedQuotientMap_ofQuotient,
      TauCeti.Setoid.map_of_le_mk, ← hnv_eq] at hcom
    exact hcom
  refine ⟨fun τ ↦ ?_, fun τ ↦ ?_⟩
  · rw [hval τ]
    have hprod_ne : (∏ i, unitFn v ((γ i • τ : ℍ) : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
        rw [unitFn_apply_coe]
        intro hz
        have hcoe := MeromorphicFunction.coe_finitePart (hv (γ i • τ)).2
        rw [hz] at hcoe
        exact (hv (γ i • τ)).1 hcoe.symm
    exact ⟨by simpa using hprod_ne, OnePoint.coe_ne_infty _⟩
  · rw [unitFn_apply_coe, MeromorphicFunction.finitePart_of_eq_coe (hval τ)]

private lemma beilinsonRegulatorForm_norm_eq_sum {Δ H : Subgroup SL(2, ℤ)}
    [Δ.FiniteIndex] [H.FiniteIndex] (K : ℕ) [NeZero K]
    (hK : _root_.CongruenceSubgroup.Gamma K ≤ Δ) (hΔH : Δ ≤ H)
    {ι : Type*} [Fintype ι] (γ : ι → SL(2, ℤ)) (hγ : ∀ i, γ i ∈ H)
    (hbij : Function.Bijective (fun i ↦ (QuotientGroup.mk ⟨(γ i)⁻¹,
      H.le_withCenter (H.inv_mem (hγ i))⟩ :
      H.withCenter ⧸ Δ.withCenter.subgroupOf H.withCenter)))
    {v : (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hv : ∀ τ : ℍ, (v : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (v : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    {nv : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hnv_eq : (nv : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) =
      subgroupFunctionFieldNorm hΔH (v : MeromorphicFunction _)) :
    let hmap : Δ.map sl2zToPSL2R ≤ H.map sl2zToPSL2R := Subgroup.map_mono hΔH
    let uΔ := Units.map (Subgroup.compactifiedQuotientComap hmap).toRingHom.toMonoidHom u
    beilinsonRegulatorForm nv u = ∑ i : ι, (beilinsonRegulatorForm v uΔ) ∣[(2 : ℤ)] γ i := by
  intro hmap uΔ
  obtain ⟨_hnv, hnv_prod⟩ := norm_unit_holo_ne_zero K hK hΔH γ hγ hbij hv hnv_eq
  funext τ
  simp only [Finset.sum_apply]
  let g : ι → ℂ → ℂ := fun i w ↦ unitFn v ((γ i • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
  have hprod_ev : unitFn nv =ᶠ[𝓝 (τ : ℂ)] fun w ↦ ∏ i, g i w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    have hw' : ((UpperHalfPlane.ofComplex w : ℍ) : ℂ) = w := by
      simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    conv_lhs => rw [← hw']
    rw [hnv_prod (UpperHalfPlane.ofComplex w)]
  have hg_diff : ∀ i : ι, DifferentiableAt ℂ (g i) (τ : ℂ) := fun i ↦ by
    have hs := (Matrix.ProjectiveSpecialLinearGroup.hasStrictDerivAt_coe_smul
      (γ i : PSL(2, ℝ)) τ).hasDerivAt
    change HasDerivAt (fun w : ℂ ↦ ((γ i • UpperHalfPlane.ofComplex w : ℍ) : ℂ)) _ (τ : ℂ) at hs
    have hcomp := (unitFn_differentiableAt (fun z ↦ (hv z).2) (γ i • τ)).hasDerivAt.comp_of_eq
      (τ : ℂ) hs (by rw [UpperHalfPlane.ofComplex_apply])
    exact hcomp.differentiableAt
  have hg_ne : ∀ i : ι, g i (τ : ℂ) ≠ 0 := fun i ↦ by
    simp only [g, UpperHalfPlane.ofComplex_apply, unitFn_apply_coe]
    intro hz
    have hcoe := MeromorphicFunction.coe_finitePart (hv (γ i • τ)).2
    rw [hz] at hcoe
    exact (hv (γ i • τ)).1 hcoe.symm
  have hderiv_nv : deriv (unitFn nv) (τ : ℂ) / unitFn nv (τ : ℂ) =
      ∑ i, deriv (g i) (τ : ℂ) / g i (τ : ℂ) := by
    rw [hprod_ev.deriv_eq, hnv_prod τ]
    simpa [g, UpperHalfPlane.ofComplex_apply] using
      deriv_finset_prod_div Finset.univ g (τ : ℂ) (fun i _ ↦ hg_diff i) (fun i _ ↦ hg_ne i)
  have hg_deriv : ∀ i : ι, deriv (g i) (τ : ℂ) / g i (τ : ℂ) =
      (deriv (unitFn v) ((γ i • τ : ℍ) : ℂ) / unitFn v ((γ i • τ : ℍ) : ℂ)) *
        (denom (mapGL ℝ (γ i)) (τ : ℂ) ^ 2)⁻¹ := fun i ↦ by
    have hs := (Matrix.ProjectiveSpecialLinearGroup.hasStrictDerivAt_coe_smul
      (γ i : PSL(2, ℝ)) τ).hasDerivAt
    change HasDerivAt (fun w : ℂ ↦ ((γ i • UpperHalfPlane.ofComplex w : ℍ) : ℂ)) _ (τ : ℂ) at hs
    have hvd := (unitFn_differentiableAt (fun z ↦ (hv z).2) (γ i • τ)).hasDerivAt
    have hcomp := hvd.comp_of_eq (τ : ℂ) hs (by rw [UpperHalfPlane.ofComplex_apply])
    rw [show deriv (g i) (τ : ℂ) = deriv (unitFn v) ((γ i • τ : ℍ) : ℂ) *
        Matrix.ProjectiveSpecialLinearGroup.smulDeriv (γ i : PSL(2, ℝ)) τ from hcomp.deriv]
    have hden : UpperHalfPlane.denom
        (mapGL ℝ (SpecialLinearGroup.map (Int.castRingHom ℝ) (γ i))) (τ : ℂ) =
        UpperHalfPlane.denom (mapGL ℝ (γ i)) (τ : ℂ) := by
      congr 1
    simp only [g, UpperHalfPlane.ofComplex_apply, Matrix.SpecialLinearGroup.smulDeriv_coe]
    rw [hden]
    ring
  have hlog_nv : Real.log ‖unitFn nv (τ : ℂ)‖ =
      ∑ i, Real.log ‖unitFn v ((γ i • τ : ℍ) : ℂ)‖ := by
    rw [hnv_prod τ, norm_prod, Real.log_prod (fun i _ ↦ norm_ne_zero_iff.mpr (by
      simpa [g, UpperHalfPlane.ofComplex_apply] using hg_ne i))]
  have hu_inv : ∀ i : ι,
      (fun w : ℂ ↦ unitFn u (((γ i : PSL(2, ℝ)) • UpperHalfPlane.ofComplex w : ℍ) : ℂ)) =ᶠ[
        𝓝 (τ : ℂ)] unitFn u := fun i ↦ by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    have hw' : ((UpperHalfPlane.ofComplex w : ℍ) : ℂ) = w := by
      simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    change unitFn u ((γ i • UpperHalfPlane.ofComplex w : ℍ) : ℂ) = unitFn u w
    rw [unitFn_smul_of_mem u (hγ i), hw']
  have hu_deriv : ∀ i : ι, deriv (unitFn u) ((γ i • τ : ℍ) : ℂ) *
      (denom (mapGL ℝ (γ i)) (τ : ℂ) ^ 2)⁻¹ = deriv (unitFn u) (τ : ℂ) := fun i ↦ by
    have hsm := Matrix.ProjectiveSpecialLinearGroup.deriv_smul_mul_smulDeriv_of_eventuallyEq
      (γ i : PSL(2, ℝ)) (hu_inv i)
    have hden : UpperHalfPlane.denom
        (mapGL ℝ (SpecialLinearGroup.map (Int.castRingHom ℝ) (γ i))) (τ : ℂ) =
        UpperHalfPlane.denom (mapGL ℝ (γ i)) (τ : ℂ) := by
      congr 1
    change deriv (unitFn u) ((γ i • τ : ℍ) : ℂ) * _ = _ at hsm
    rwa [Matrix.SpecialLinearGroup.smulDeriv_coe, hden] at hsm
  have hslash : ∀ i : ι, ((beilinsonRegulatorForm v uΔ) ∣[(2 : ℤ)] γ i) τ =
      beilinsonRegulatorForm v uΔ (γ i • τ) * (denom (mapGL ℝ (γ i)) (τ : ℂ) ^ 2)⁻¹ := fun i ↦ by
    have hden : UpperHalfPlane.denom
        (Matrix.SpecialLinearGroup.toGL (SpecialLinearGroup.map (Int.castRingHom ℝ) (γ i)))
        (τ : ℂ) = UpperHalfPlane.denom (mapGL ℝ (γ i)) (τ : ℂ) := by
      congr 1
    rw [_root_.ModularForm.SL_slash_apply, _root_.zpow_neg, zpow_two, hden, sq]
  rw [beilinsonRegulatorForm_def, hlog_nv, hderiv_nv]
  simp_rw [Complex.ofReal_sum, hg_deriv, hslash, beilinsonRegulatorForm_def]
  have huΔ_fn : unitFn uΔ = unitFn u := funext (unitFn_comap_apply hmap u)
  rw [huΔ_fn]
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [unitFn_smul_of_mem u (hγ i)]
  have h1 : (Real.log ‖unitFn v ((γ i • τ : ℍ) : ℂ)‖ : ℂ) *
        (deriv (unitFn u) (τ : ℂ) / unitFn u (τ : ℂ)) =
      (Real.log ‖unitFn v ((γ i • τ : ℍ) : ℂ)‖ : ℂ) *
        (deriv (unitFn u) ((γ i • τ : ℍ) : ℂ) / unitFn u (τ : ℂ)) *
        (denom (mapGL ℝ (γ i)) (τ : ℂ) ^ 2)⁻¹ := by
    rw [← hu_deriv i]
    ring
  rw [h1]
  ring

/-- Lifting a fundamental domain across right-coset representatives `γ : ι → H` of
`Δ·{±I} \ H·{±I}`. -/
theorem isFundamentalDomain_iUnion_smul_of_transversal {Δ H : Subgroup SL(2, ℤ)}
    (hΔH : Δ ≤ H)
    {ι : Type*} [Finite ι] (γ : ι → SL(2, ℤ)) (hγ : ∀ i, γ i ∈ H)
    (hbij : Function.Bijective (fun i ↦ (QuotientGroup.mk ⟨(γ i)⁻¹,
      H.le_withCenter (H.inv_mem (hγ i))⟩ :
      H.withCenter ⧸ Δ.withCenter.subgroupOf H.withCenter))) :
    let S_H : Set ℍ := ⋃ q : SL(2, ℤ) ⧸ H.withCenter, (q.out)⁻¹ • fdo
    MeasureTheory.IsFundamentalDomain
      (Δ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))
      (⋃ i : ι, γ i • S_H) volume ∧
    Pairwise (fun i j ↦ Disjoint (γ i • S_H) (γ j • S_H)) ∧
    (∀ i : ι, MeasurableSet (γ i • S_H)) := by
  intro S_H
  have hwc : Δ.withCenter ≤ H.withCenter :=
    Subgroup.withCenter_le_iff.mpr ⟨hΔH.trans H.le_withCenter, H.center_le_withCenter⟩
  let Φ : (SL(2, ℤ) ⧸ H.withCenter) × ι → SL(2, ℤ) ⧸ Δ.withCenter :=
    fun x ↦ QuotientGroup.mk (x.1.out * (γ x.2)⁻¹)
  have hΦ : Function.Bijective Φ :=
    (Subgroup.quotientEquivProdOfLE' hwc Quotient.out Quotient.out_eq').symm.bijective.comp
      (Function.bijective_id.prodMap hbij)
  let r : (SL(2, ℤ) ⧸ H.withCenter) × ι → PSL(2, ℤ) :=
    fun x ↦ ((γ x.2 * (x.1.out)⁻¹ : SL(2, ℤ)) : PSL(2, ℤ))
  have hr_bij : Function.Bijective (fun x ↦ (QuotientGroup.mk ((r x)⁻¹) :
      PSL(2, ℤ) ⧸ Δ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))) := by
    let e := (Subgroup.quotientEquivOfEq (Subgroup.withCenter_def Δ)).trans
      (QuotientGroup.quotientQuotientEquivQuotientSup Δ (Subgroup.center SL(2, ℤ))).symm
    have hfun : (fun x : (SL(2, ℤ) ⧸ H.withCenter) × ι ↦
        (QuotientGroup.mk ((r x)⁻¹) :
          PSL(2, ℤ) ⧸ Δ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))) =
        e ∘ Φ := by
      funext x
      have hinv : (r x)⁻¹ = ((x.1.out * (γ x.2)⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) := by
        dsimp only [r]
        rw [← QuotientGroup.mk_inv, _root_.mul_inv_rev, inv_inv]
      rw [hinv, Function.comp_apply]
      dsimp only [e, Φ]
      rw [Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
        QuotientGroup.quotientQuotientEquivQuotientSup_symm_mk]
    rw [hfun]
    exact e.bijective.comp hΦ
  have hset : (⋃ i : ι, γ i • S_H) =
      ⋃ x : (SL(2, ℤ) ⧸ H.withCenter) × ι, r x • (fdo : Set ℍ) := by
    ext τ
    simp only [S_H, Set.smul_set_iUnion, Set.mem_iUnion, Prod.exists, r,
      Matrix.SpecialLinearGroup.pslMk_smul_set, ← mul_smul]
    exact ⟨fun ⟨i, q, h⟩ ↦ ⟨q, i, h⟩, fun ⟨q, i, h⟩ ↦ ⟨i, q, h⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hset]
    exact isFundamentalDomain_fdo.iUnion_smul_of_transversal
      (fun x ↦ isFundamentalDomain_fdo.nullMeasurableSet_smul _) hr_bij
  · intro i₁ i₂ hne
    rw [Set.disjoint_iff]
    rintro τ ⟨h₁, h₂⟩
    simp only [S_H, Set.smul_set_iUnion, Set.mem_iUnion, ← mul_smul] at h₁ h₂
    obtain ⟨q₁, hq₁⟩ := h₁
    obtain ⟨q₂, hq₂⟩ := h₂
    have hne_pair : ((q₁, i₁) : (SL(2, ℤ) ⧸ H.withCenter) × ι) ≠ (q₂, i₂) :=
      fun h ↦ hne (congrArg Prod.snd h)
    have hne_coset := hΦ.injective.ne hne_pair
    have hne_one : (γ i₁ * (q₁.out)⁻¹)⁻¹ * (γ i₂ * (q₂.out)⁻¹) ≠ 1 := by
      intro h1
      apply hne_coset
      have hinv : q₁.out * (γ i₁)⁻¹ = q₂.out * (γ i₂)⁻¹ := by
        have := congrArg Inv.inv h1
        rw [inv_one, _root_.mul_inv_rev, _root_.mul_inv_rev, _root_.mul_inv_rev,
          inv_inv, inv_inv] at this
        have hq : q₁.out * (γ i₁)⁻¹ = q₂.out * (γ i₂)⁻¹ := by
          have h1' : (γ i₁ * (q₁.out)⁻¹) = (γ i₂ * (q₂.out)⁻¹) :=
            inv_injective (eq_inv_of_mul_eq_one_left h1)
          have h1'' := congrArg Inv.inv h1'
          simpa [_root_.mul_inv_rev, inv_inv] using h1''
        exact hq
      simp only [Φ, hinv]
    have hne_neg : (γ i₁ * (q₁.out)⁻¹)⁻¹ * (γ i₂ * (q₂.out)⁻¹) ≠ -1 := by
      intro hneg
      apply hne_coset
      have hβ : γ i₂ * (q₂.out)⁻¹ = -(γ i₁ * (q₁.out)⁻¹) := by
        have hm := congrArg ((γ i₁ * (q₁.out)⁻¹) * ·) hneg
        simpa [mul_assoc, mul_neg, mul_one] using hm
      have hinv : q₂.out * (γ i₂)⁻¹ = -(q₁.out * (γ i₁)⁻¹) := by
        have := congrArg Inv.inv hβ
        simpa [_root_.mul_inv_rev, inv_neg, inv_inv] using this
      refine QuotientGroup.eq.mpr ?_
      rw [hinv, mul_neg, inv_mul_cancel]
      exact Δ.center_le_withCenter (Subgroup.mem_center_iff.mpr fun g ↦ by simp)
    exact (ModularGroup.disjoint_smul_fdo hne_one hne_neg).le_bot ⟨hq₁, hq₂⟩
  · intro i
    rw [Set.smul_set_iUnion]
    refine MeasurableSet.iUnion fun q ↦ ?_
    rw [← mul_smul]
    exact (ModularGroup.isOpen_smul_fdo _).measurableSet

/-- **Norm compatibility of the Beilinson regulator pairing (left argument)**:
pairing `{N_{Δ/H}(v), u}` with a weight-2 cusp form `f` on `H` equals pairing `{v, comap u}`
with `CuspForm.restrict f` on `Δ`. -/
theorem beilinsonRegulatorPairing_milnorNorm_left
    {Δ H : Subgroup SL(2, ℤ)} [Δ.FiniteIndex] [H.FiniteIndex]
    (K : ℕ) [NeZero K] (hK : _root_.CongruenceSubgroup.Gamma K ≤ Δ) (hΔH : Δ ≤ H)
    {v : (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hv : ∀ τ : ℍ, (v : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (v : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    {u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu : ∀ τ : ℍ, (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    {nv : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hnv_eq : (nv : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) =
      subgroupFunctionFieldNorm hΔH (v : MeromorphicFunction _))
    (f : CuspForm (H.map (mapGL ℝ)) 2) :
    beilinsonRegulatorPairing nv u f =
      beilinsonRegulatorPairing v
        (Units.map (Subgroup.compactifiedQuotientComap
          (Subgroup.map_mono hΔH)).toRingHom.toMonoidHom u)
        (CuspForm.restrict (Subgroup.map_mono hΔH) f) := by
  obtain ⟨ι, _instFin, γ, hγ, hbij⟩ := exists_withCenter_coset_transversal hΔH
  obtain ⟨hnv, -⟩ := norm_unit_holo_ne_zero K hK hΔH γ hγ hbij hv hnv_eq
  let hmap : Δ.map sl2zToPSL2R ≤ H.map sl2zToPSL2R := Subgroup.map_mono hΔH
  let hle : Δ.map (mapGL ℝ) ≤ H.map (mapGL ℝ) := Subgroup.map_mono hΔH
  let uΔ := Units.map (Subgroup.compactifiedQuotientComap hmap).toRingHom.toMonoidHom u
  have huΔ : ∀ τ : ℍ, (uΔ : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (uΔ : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := fun τ ↦ by
    simpa [uΔ, Subgroup.compactifiedQuotientComap_apply,
      Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk] using hu τ
  let S_H : Set ℍ := ⋃ q : SL(2, ℤ) ⧸ H.withCenter, (q.out)⁻¹ • fdo
  have hS_H : MeasureTheory.IsFundamentalDomain
      (H.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) S_H volume :=
    isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter H
  obtain ⟨hS_Δ, hdisj, hmeas⟩ := isFundamentalDomain_iUnion_smul_of_transversal hΔH γ hγ hbij
  have hform := beilinsonRegulatorForm_norm_eq_sum K hK hΔH γ hγ hbij hv u hnv_eq
  have hint_γ : ∀ i : ι, IntegrableOn
      (UpperHalfPlane.petersson 2 (beilinsonRegulatorForm v uΔ) ⇑(CuspForm.restrict hle f))
      (γ i • S_H) volume := fun i ↦ by
    rw [Set.smul_set_iUnion,
      show (⋃ q : SL(2, ℤ) ⧸ H.withCenter, γ i • ((q.out)⁻¹ • fdo)) =
        ⋃ q ∈ (Finset.univ : Finset (SL(2, ℤ) ⧸ H.withCenter)), (γ i * (q.out)⁻¹) • fdo by
        ext τ; simp [← mul_smul]]
    refine integrableOn_finset_iUnion.mpr fun q _ ↦ ?_
    exact integrableOn_petersson_beilinsonRegulatorForm_smul_fdo hv huΔ (CuspForm.restrict hle f) _
  have hint_slash : ∀ i : ι, IntegrableOn
      (fun τ ↦ UpperHalfPlane.petersson 2 (beilinsonRegulatorForm v uΔ ∣[(2 : ℤ)] γ i) ⇑f τ)
      S_H volume := fun i ↦ by
    have hinv : ⇑f = ⇑f ∣[(2 : ℤ)] γ i := (SlashInvariantFormClass.SL_slash_eq f _ (hγ i)).symm
    have hcomp : (fun τ ↦ UpperHalfPlane.petersson 2
        (beilinsonRegulatorForm v uΔ ∣[(2 : ℤ)] γ i) ⇑f τ) =
        (UpperHalfPlane.petersson 2 (beilinsonRegulatorForm v uΔ)
          ⇑(CuspForm.restrict hle f)) ∘ (γ i • ·) := by
      funext τ
      rw [Function.comp_apply, CuspForm.coe_restrict]
      conv_lhs => rw [hinv]
      exact UpperHalfPlane.petersson_slash_SL 2 _ _ (γ i) τ
    rw [hcomp]
    have hi := hint_γ i
    rw [← Set.image_smul, (measurePreserving_smul (γ i) volume).integrableOn_image
      (measurableEmbedding_const_smul (γ i))] at hi
    exact hi
  rw [beilinsonRegulatorPairing_eq_peterssonInner_of_isFundamentalDomain hnv hu f hS_H,
    beilinsonRegulatorPairing_eq_peterssonInner_of_isFundamentalDomain hv huΔ
      (CuspForm.restrict hle f) hS_Δ,
    hform, UpperHalfPlane.peterssonInner_sum_left 2 S_H Finset.univ _ _ fun i _ ↦ hint_slash i,
    UpperHalfPlane.peterssonInner_def, integral_iUnion_fintype hmeas hdisj hint_γ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinv : ⇑f = ⇑f ∣[(2 : ℤ)] γ i := (SlashInvariantFormClass.SL_slash_eq f _ (hγ i)).symm
  conv_lhs => rw [hinv]
  rw [UpperHalfPlane.peterssonInner_slash_slash_SL, UpperHalfPlane.peterssonInner_def,
    CuspForm.coe_restrict]

/-- **Norm compatibility of the Beilinson regulator pairing (right argument)**:
pairing `{u, N_{Δ/H}(v)}` with a weight-2 cusp form `f` on `H` equals pairing `{comap u, v}`
with `CuspForm.restrict f` on `Δ`. -/
theorem beilinsonRegulatorPairing_milnorNorm_right
    {Δ H : Subgroup SL(2, ℤ)} [Δ.FiniteIndex] [H.FiniteIndex]
    (K : ℕ) [NeZero K] (hK : _root_.CongruenceSubgroup.Gamma K ≤ Δ) (hΔH : Δ ≤ H)
    {u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu : ∀ τ : ℍ, (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (u : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    {v : (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hv : ∀ τ : ℍ, (v : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      (v : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    {nv : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hnv_eq : (nv : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) =
      subgroupFunctionFieldNorm hΔH (v : MeromorphicFunction _))
    (f : CuspForm (H.map (mapGL ℝ)) 2) :
    beilinsonRegulatorPairing u nv f =
      beilinsonRegulatorPairing
        (Units.map (Subgroup.compactifiedQuotientComap
          (Subgroup.map_mono hΔH)).toRingHom.toMonoidHom u)
        v (CuspForm.restrict (Subgroup.map_mono hΔH) f) := by
  rw [beilinsonRegulatorPairing_symm,
    beilinsonRegulatorPairing_milnorNorm_left K hK hΔH hv hu hnv_eq f,
    beilinsonRegulatorPairing_symm, neg_neg]

end NormCompat

end PaperLib.NumberTheory.ModularForms

end
