/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.SmoothedSiegelFunction
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Basic

import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.CongruenceFieldDescent
import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.IntermediateFieldNorm
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.Basic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap
import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Cofinite
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Degree
import TauCeti.NumberTheory.ModularForms.WithCenter

/-!
# Congruence Function-Field Norms and Coset Product Formula

This module defines the congruence function-field norm
`PaperLib.NumberTheory.ModularForms.subgroupFunctionFieldNorm` for finite-index subgroups
`Δ ≤ H ≤ SL(2, ℤ)` and proves the right-coset product formula and unit characterization on `ℍ`
for towers `Γ(K) ≤ Δ ≤ H ≤ SL(2, ℤ)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.ModularForms.subgroupFunctionFieldNorm`: norm map `ℂ(X_Δ) →* ℂ(X_H)`.

## Main results

* `PaperLib.NumberTheory.ModularForms.subgroupFunctionFieldNorm_comap`: norm of a pullback from
  `X_H` raises to the power `[H·{±I} : Δ·{±I}]`.
* `PaperLib.NumberTheory.ModularForms.comap_subgroupFunctionFieldNorm_eq_prod`,
  `PaperLib.NumberTheory.ModularForms.comap_subgroupFunctionFieldNorm_apply_ofQuotient`,
  `PaperLib.NumberTheory.ModularForms.subgroupFunctionFieldNorm_eq_of_forall_ofQuotient`:
  right-coset product formula and unit characterization on `ℍ`.

## References

* [G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*][shimura1971]
  (1971), Princeton Univ. Press, Ch. 6.
* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1.
-/

public section

noncomputable section

open Complex Filter Function Matrix MulAction OnePoint Set Topology
open UpperHalfPlane hiding I
open TauCeti TauCeti.RiemannSurface _root_.Subgroup.CompactifiedQuotient
open _root_.CongruenceSubgroup hiding Gamma
open PaperLib.CongruenceSubgroup PaperLib.Subgroup
open scoped MatrixGroups ModularForm Real Manifold Pointwise

namespace PaperLib.NumberTheory.ModularForms

private lemma comap_comp_eq {K : ℕ} {Δ H : Subgroup SL(2, ℤ)}
    (hK : _root_.CongruenceSubgroup.Gamma K ≤ Δ) (hΔH : Δ ≤ H) :
    (_root_.Subgroup.compactifiedQuotientComap
        (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hK)).comp
        (_root_.Subgroup.compactifiedQuotientComap
          (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)) =
      _root_.Subgroup.compactifiedQuotientComap
        (_root_.Subgroup.map_mono (f := sl2zToPSL2R) (hK.trans hΔH)) :=
  AlgHom.ext fun x ↦ (_root_.Subgroup.compactifiedQuotientComap_trans
    (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hK)
    (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH) x).symm

private lemma finiteDimensional_of_bounded_natDegree_minpoly {K L : Type*}
    [Field K] [CharZero K] [Field L] [Algebra K L] (d : ℕ)
    (hint : ∀ x : L, IsIntegral K x) (hdeg : ∀ x : L, (minpoly K x).natDegree ≤ d) :
    FiniteDimensional K L := by
  have hbound : ∀ F : IntermediateField K L, FiniteDimensional K F →
      Module.finrank K F ≤ d := by
    intro F _
    obtain ⟨α, hα⟩ := Field.exists_primitive_element K F
    have hα_intF : IsIntegral K α :=
      (isIntegral_algHom_iff F.val Subtype.val_injective).mp (hint α)
    have hmin : minpoly K α = minpoly K (α : L) :=
      (minpoly.algHom_eq F.val Subtype.val_injective α).symm
    calc Module.finrank K F
        = Module.finrank K (⊤ : IntermediateField K F) :=
          (LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv).symm
      _ = Module.finrank K (IntermediateField.adjoin K ({α} : Set F)) := by rw [hα]
      _ = (minpoly K α).natDegree := IntermediateField.adjoin.finrank hα_intF
      _ = (minpoly K (α : L)).natDegree := by rw [hmin]
      _ ≤ d := hdeg α
  let S : Set ℕ := { n : ℕ | ∃ F : IntermediateField K L,
    FiniteDimensional K F ∧ Module.finrank K F = n }
  have hS_ne : S.Nonempty := ⟨Module.finrank K (⊥ : IntermediateField K L), ⊥, inferInstance, rfl⟩
  have hS_bdd : BddAbove S := ⟨d, by rintro n ⟨F, hF, rfl⟩; exact hbound F hF⟩
  obtain ⟨F, hF, hm⟩ := Nat.sSup_mem hS_ne hS_bdd
  have htop : F = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let F' : IntermediateField K L := F ⊔ IntermediateField.adjoin K {x}
    have _instFinF : FiniteDimensional K F := hF
    have _instFinx : FiniteDimensional K (IntermediateField.adjoin K {x}) :=
      IntermediateField.adjoin.finiteDimensional (hint x)
    have hfinF' : FiniteDimensional K F' := inferInstance
    have hfinrank_le : Module.finrank K F' ≤ Module.finrank K F := by
      rw [hm]
      exact le_csSup hS_bdd ⟨F', hfinF', rfl⟩
    have heq : F = F' := IntermediateField.eq_of_le_of_finrank_le le_sup_left hfinrank_le
    rw [heq]
    exact (le_sup_right : IntermediateField.adjoin K {x} ≤ F')
      (IntermediateField.mem_adjoin_simple_self K x)
  have _instFinF : FiniteDimensional K F := hF
  exact LinearEquiv.finiteDimensional
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv

private lemma finiteDimensional_meromorphicFunction_of_finiteIndex
    {Δ H : Subgroup SL(2, ℤ)} [Δ.FiniteIndex] [H.FiniteIndex] (hΔH : Δ ≤ H) :
    let _instAlg : Algebra
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) :=
      (_root_.Subgroup.compactifiedQuotientComap
        (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toRingHom.toAlgebra
    FiniteDimensional
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) := by
  intro _instAlg
  have hΔcof := _root_.Subgroup.isCofinite_map_sl2zToPSL2R Δ
  have hHcof := _root_.Subgroup.isCofinite_map_sl2zToPSL2R H
  have instDiscΔ : DiscreteTopology (Δ.map sl2zToPSL2R) := hΔcof.discreteTopology
  have instDiscH : DiscreteTopology (H.map sl2zToPSL2R) := hHcof.discreteTopology
  have instCompΔ : CompactSpace (Δ.map sl2zToPSL2R).CompactifiedQuotient :=
    hΔcof.compactSpace_compactifiedQuotient
  have instCompH : CompactSpace (H.map sl2zToPSL2R).CompactifiedQuotient :=
    hHcof.compactSpace_compactifiedQuotient
  have hΔ1 : Δ.map sl2zToPSL2R ≤ psl2zToPSL2R.range :=
    _root_.Subgroup.map_sl2zToPSL2R_le_range_psl2zToPSL2R Δ
  have hH1 : H.map sl2zToPSL2R ≤ psl2zToPSL2R.range :=
    _root_.Subgroup.map_sl2zToPSL2R_le_range_psl2zToPSL2R H
  have instRelΔ : (Δ.map sl2zToPSL2R).IsFiniteRelIndex psl2zToPSL2R.range :=
    _root_.Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr
      ((_root_.Subgroup.isCofinite_iff_isCofinite_and_finiteIndex hΔ1).mp hΔcof).2
  have instRelH : (H.map sl2zToPSL2R).IsFiniteRelIndex psl2zToPSL2R.range :=
    _root_.Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr
      ((_root_.Subgroup.isCofinite_iff_isCofinite_and_finiteIndex hH1).mp hHcof).2
  let βΔ := TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap hΔ1
  let βH := TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap hH1
  let β : TauCeti.RiemannSurface.FiniteHolomorphicMap
      (Δ.map sl2zToPSL2R).CompactifiedQuotient (OnePoint ℂ) :=
    TauCeti.ModularGroup.jFiniteHolomorphicMap.comp βΔ
  let βH' : TauCeti.RiemannSurface.FiniteHolomorphicMap
      (H.map sl2zToPSL2R).CompactifiedQuotient (OnePoint ℂ) :=
    TauCeti.ModularGroup.jFiniteHolomorphicMap.comp βH
  let ιΔ : RatFunc ℂ →+* MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient :=
    ((MeromorphicFunction.comapₐ β β.holomorphic β.nonconstant).comp
      MeromorphicFunction.ratFuncEquiv.toAlgHom).toRingHom
  let ιH : RatFunc ℂ →+* MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient :=
    ((MeromorphicFunction.comapₐ βH' βH'.holomorphic βH'.nonconstant).comp
      MeromorphicFunction.ratFuncEquiv.toAlgHom).toRingHom
  let _instAlgRatΔ : Algebra (RatFunc ℂ)
      (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) := ιΔ.toAlgebra
  let _instAlgRatH : Algebra (RatFunc ℂ)
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) := ιH.toAlgebra
  have hcomp : ιΔ =
      (_root_.Subgroup.compactifiedQuotientComap
        (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toRingHom.comp ιH := by
    refine RingHom.ext fun r ↦ ?_
    refine _root_.Subgroup.CompactifiedQuotient.meromorphicFunction_ext
      (Γ := Δ.map sl2zToPSL2R) fun τ ↦ ?_
    change MeromorphicFunction.comapₐ β β.holomorphic β.nonconstant
        (MeromorphicFunction.ratFuncEquiv r) (ofQuotient (Quotient.mk _ τ)) =
      _root_.Subgroup.compactifiedQuotientComap
        (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)
        (MeromorphicFunction.comapₐ βH' βH'.holomorphic βH'.nonconstant
          (MeromorphicFunction.ratFuncEquiv r)) (ofQuotient (Quotient.mk _ τ))
    rw [MeromorphicFunction.comapₐ_apply, MeromorphicFunction.comap_apply,
      _root_.Subgroup.compactifiedQuotientComap_apply,
      _root_.Subgroup.compactifiedQuotientMap_ofQuotient,
      MeromorphicFunction.comapₐ_apply, MeromorphicFunction.comap_apply]
    simp [β, βH', βΔ, βH, TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap,
      _root_.Subgroup.compactifiedQuotientMap_ofQuotient]
  have _instTower : IsScalarTower (RatFunc ℂ)
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ RingHom.ext_iff.mp hcomp r
  have _instFinRatΔ : FiniteDimensional (RatFunc ℂ)
      (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) :=
    finiteDimensional_of_bounded_natDegree_minpoly (TauCeti.RiemannSurface.degree β)
      (fun f ↦ MeromorphicFunction.isIntegral_ratFunc β f rfl)
      (fun f ↦ MeromorphicFunction.natDegree_minpoly_ratFunc_le β f rfl)
  exact Module.Finite.of_restrictScalars_finite (RatFunc ℂ)
    (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
    (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)

/-- Field norm `ℂ(X_Δ) →* ℂ(X_H)` for finite-index subgroups `Δ ≤ H ≤ SL(2, ℤ)`. -/
noncomputable def subgroupFunctionFieldNorm {Δ H : Subgroup SL(2, ℤ)}
    [Δ.FiniteIndex] [H.FiniteIndex] (hΔH : Δ ≤ H) :
    MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient →*
      MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient :=
  let _instAlg : Algebra
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) :=
    (_root_.Subgroup.compactifiedQuotientComap
      (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toRingHom.toAlgebra
  have _instFin : FiniteDimensional
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) :=
    finiteDimensional_meromorphicFunction_of_finiteIndex hΔH
  Matrix.detMonoidHom.comp
    (Algebra.leftMulMatrix
      (@Module.finBasis
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)
        _ _ _ _ _ _instFin)).toMonoidHom

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.subgroupFunctionFieldNorm`. -/
theorem subgroupFunctionFieldNorm_def {Δ H : Subgroup SL(2, ℤ)}
    [Δ.FiniteIndex] [H.FiniteIndex] (hΔH : Δ ≤ H)
    (x : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) :
    subgroupFunctionFieldNorm hΔH x =
      @Algebra.norm
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)
        _ _
        ((_root_.Subgroup.compactifiedQuotientComap
          (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toRingHom.toAlgebra) x := by
  let _instAlg := (_root_.Subgroup.compactifiedQuotientComap
    (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toRingHom.toAlgebra
  have _instFin := finiteDimensional_meromorphicFunction_of_finiteIndex hΔH
  rw [subgroupFunctionFieldNorm]
  exact (Algebra.norm_eq_matrix_det (@Module.finBasis
    (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
    (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)
    _ _ _ _ _ _instFin) x).symm

/-- **Norm of a pullback**: `subgroupFunctionFieldNorm hΔH` raises elements pulled back from
`X_H` to the power `[H·{±I} : Δ·{±I}]`. -/
theorem subgroupFunctionFieldNorm_comap {Δ H : Subgroup SL(2, ℤ)}
    [Δ.FiniteIndex] [H.FiniteIndex] (K : ℕ) [NeZero K]
    (hK : _root_.CongruenceSubgroup.Gamma K ≤ Δ) (hΔH : Δ ≤ H)
    (y : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) :
    subgroupFunctionFieldNorm hΔH
        (_root_.Subgroup.compactifiedQuotientComap
          (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH) y) =
      y ^ Δ.withCenter.relIndex H.withCenter := by
  let _instAlg := (_root_.Subgroup.compactifiedQuotientComap
    (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toRingHom.toAlgebra
  have _instFin := finiteDimensional_meromorphicFunction_of_le hK hΔH
  rw [subgroupFunctionFieldNorm_def]
  change Algebra.norm (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      (algebraMap _ _ y) = _
  rw [Algebra.norm_algebraMap, finrank_meromorphicFunction_of_le hK hΔH]

private lemma unopInvActionHom_mem_actionSubgroup_iff {K : ℕ} [NeZero K]
    {Δ : Subgroup SL(2, ℤ)} (hK : _root_.CongruenceSubgroup.Gamma K ≤ Δ) (h : SL(2, ℤ)) :
    unopInvActionHom K h ∈ actionSubgroup K Δ ↔
      h ∈ Δ.withCenter := by
  rw [mem_actionSubgroup_iff]
  constructor
  · rintro ⟨δ, hδ, hσ⟩
    have hker : h * δ ∈ (unopInvActionHom K).ker := by
      rw [MonoidHom.mem_ker, map_mul, ← hσ, unopInvActionHom_apply, mul_inv_cancel]
    rw [ker_unopInvActionHom] at hker
    have hmemΔ : h * δ ∈ Δ.withCenter :=
      _root_.Subgroup.withCenter_le_iff.mpr ⟨hK.trans Δ.le_withCenter, Δ.center_le_withCenter⟩ hker
    have hret := Δ.withCenter.mul_mem hmemΔ (Δ.withCenter.inv_mem (Δ.le_withCenter hδ))
    rwa [mul_inv_cancel_right] at hret
  · intro hh
    obtain ⟨δ, hδ, h_eq⟩ := _root_.Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hh
    have hact : TauCeti.modularFunctionAction K h = TauCeti.modularFunctionAction K δ := by
      rcases h_eq with h_eq | h_eq
      · rw [h_eq]
      · rw [h_eq, TauCeti.modularFunctionAction_neg]
    refine ⟨δ⁻¹, Δ.inv_mem hδ, ?_⟩
    rw [unopInvActionHom_apply, hact, map_inv, MulOpposite.unop_inv]

private noncomputable def cosetEquivActionSubgroupQuotient (Δ H : Subgroup SL(2, ℤ))
    (K : ℕ) [NeZero K] (hK : _root_.CongruenceSubgroup.Gamma K ≤ Δ) :
    (H.withCenter ⧸ Δ.withCenter.subgroupOf H.withCenter) ≃
      (actionSubgroup K H ⧸
        (actionSubgroup K Δ).subgroupOf (actionSubgroup K H)) :=
  let W := actionSubgroup K H
  let W' := actionSubgroup K Δ
  let Ψ : H.withCenter →* W :=
    { toFun := fun h ↦ ⟨unopInvActionHom K h, by
        change _ ∈ actionSubgroup K H
        rw [← range_restrict_unopInvActionHom K H]
        exact ⟨h, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ _ _) }
  have hΨ_surj : Function.Surjective Ψ := fun ⟨σ, hσ⟩ ↦ by
    change σ ∈ actionSubgroup K H at hσ
    rw [← range_restrict_unopInvActionHom K H] at hσ
    obtain ⟨h, hh⟩ := hσ
    exact ⟨h, Subtype.ext hh⟩
  have hrel (a b : H.withCenter) :
      (QuotientGroup.leftRel (W'.subgroupOf W)) (Ψ a) (Ψ b) ↔
        (QuotientGroup.leftRel (Δ.withCenter.subgroupOf H.withCenter)) a b := by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, _root_.Subgroup.mem_subgroupOf,
      _root_.Subgroup.mem_subgroupOf, ← map_inv, ← map_mul]
    change unopInvActionHom K ((a⁻¹ * b : H.withCenter) : SL(2, ℤ)) ∈ actionSubgroup K Δ ↔ _
    exact unopInvActionHom_mem_actionSubgroup_iff hK _
  Equiv.ofBijective
    (Quotient.lift (fun h : H.withCenter ↦ (QuotientGroup.mk (Ψ h) : W ⧸ W'.subgroupOf W))
      fun a b hab ↦ Quotient.sound ((hrel a b).mpr hab))
    ⟨Quotient.ind₂ fun a b hab ↦ Quotient.sound ((hrel a b).mp (Quotient.exact hab)),
      Quotient.ind fun σ ↦ by
        obtain ⟨h, rfl⟩ := hΨ_surj σ
        exact ⟨QuotientGroup.mk h, rfl⟩⟩

private lemma cosetEquivActionSubgroupQuotient_mk (Δ H : Subgroup SL(2, ℤ))
    (K : ℕ) [NeZero K] (hK : _root_.CongruenceSubgroup.Gamma K ≤ Δ) (h : H.withCenter) :
    cosetEquivActionSubgroupQuotient Δ H K hK (QuotientGroup.mk h) =
      QuotientGroup.mk ⟨unopInvActionHom K h, by
        rw [← range_restrict_unopInvActionHom K H]
        exact ⟨h, rfl⟩⟩ :=
  rfl

/-- **Coset product formula for `subgroupFunctionFieldNorm` inside `ℂ(X(K))`**: for any right-coset
transversal `γ : ι → SL(2, ℤ)` of `Δ·{±I} \ H·{±I}`, the pullback of `subgroupFunctionFieldNorm x`
to `ℂ(X(K))` equals `∏ i, unop (modularFunctionAction K (γ i)) (comap x)`. -/
theorem comap_subgroupFunctionFieldNorm_eq_prod {Δ H : Subgroup SL(2, ℤ)}
    [Δ.FiniteIndex] [H.FiniteIndex] (K : ℕ) [NeZero K]
    (hK : _root_.CongruenceSubgroup.Gamma K ≤ Δ) (hΔH : Δ ≤ H)
    {ι : Type*} [Fintype ι] (γ : ι → SL(2, ℤ)) (hγ : ∀ i, γ i ∈ H)
    (hbij : Function.Bijective fun i : ι ↦
      (QuotientGroup.mk ⟨(γ i)⁻¹, H.withCenter.inv_mem (H.le_withCenter (hγ i))⟩ :
        H.withCenter ⧸ Δ.withCenter.subgroupOf H.withCenter))
    (x : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient) :
    _root_.Subgroup.compactifiedQuotientComap
          (_root_.Subgroup.map_mono (f := sl2zToPSL2R) (hK.trans hΔH))
          (subgroupFunctionFieldNorm hΔH x) =
      ∏ i : ι, MulOpposite.unop (TauCeti.modularFunctionAction K (γ i))
        (_root_.Subgroup.compactifiedQuotientComap
          (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hK) x) := by
  rw [subgroupFunctionFieldNorm_def]
  have _instFinActH := finite_actionSubgroup K H
  have _instFinActΔ := finite_actionSubgroup K Δ
  let e : ι ≃ (actionSubgroup K H ⧸
      (actionSubgroup K Δ).subgroupOf (actionSubgroup K H)) :=
    (Equiv.ofBijective _ hbij).trans (cosetEquivActionSubgroupQuotient Δ H K hK)
  let γW : ι → actionSubgroup K H := fun i ↦
    ⟨unopInvActionHom K (γ i)⁻¹, by
      rw [← range_restrict_unopInvActionHom K H]
      exact ⟨⟨(γ i)⁻¹, H.withCenter.inv_mem (H.le_withCenter (hγ i))⟩, rfl⟩⟩
  have key := algebra_norm_of_intermediateField_eq_prod
    (_root_.Subgroup.compactifiedQuotientComap
      (_root_.Subgroup.map_mono (f := sl2zToPSL2R) (hK.trans hΔH)))
    (_root_.Subgroup.compactifiedQuotientComap (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hK))
    (_root_.Subgroup.compactifiedQuotientComap (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH))
    (comap_comp_eq hK hΔH)
    (actionSubgroup K H) (actionSubgroup K Δ)
    (fixedField_actionSubgroup_eq_fieldRange (K := K) (hK.trans hΔH))
    (fixedField_actionSubgroup_eq_fieldRange (K := K) hK)
    e γW (fun i ↦ by
      simp only [e, Equiv.trans_apply]
      have hcos : Equiv.ofBijective _ hbij i = QuotientGroup.mk
          ⟨(γ i)⁻¹, H.withCenter.inv_mem (H.le_withCenter (hγ i))⟩ := rfl
      rw [hcos, cosetEquivActionSubgroupQuotient_mk]) x
  refine key.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  change unopInvActionHom K (γ i)⁻¹ _ = _
  rw [unopInvActionHom_apply, map_inv, MulOpposite.unop_inv, inv_inv]

/-- Pointwise evaluation on `ℍ` of the pullback of `subgroupFunctionFieldNorm x` along a
right-coset transversal `γ : ι → SL(2, ℤ)` of `Δ·{±I} \ H·{±I}`. -/
theorem comap_subgroupFunctionFieldNorm_apply_ofQuotient {Δ H : Subgroup SL(2, ℤ)}
    [Δ.FiniteIndex] [H.FiniteIndex] (K : ℕ) [NeZero K]
    (hK : _root_.CongruenceSubgroup.Gamma K ≤ Δ) (hΔH : Δ ≤ H)
    {ι : Type*} [Fintype ι] (γ : ι → SL(2, ℤ)) (hγ : ∀ i, γ i ∈ H)
    (hbij : Function.Bijective fun i : ι ↦
      (QuotientGroup.mk ⟨(γ i)⁻¹, H.withCenter.inv_mem (H.le_withCenter (hγ i))⟩ :
        H.withCenter ⧸ Δ.withCenter.subgroupOf H.withCenter))
    (x : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)
    (τ : ℍ) (val : ι → ℂ)
    (hval : ∀ i : ι, x (ofQuotient (Quotient.mk _ (γ i • τ))) = (val i : OnePoint ℂ)) :
    _root_.Subgroup.compactifiedQuotientComap
        (_root_.Subgroup.map_mono (f := sl2zToPSL2R) (hK.trans hΔH))
        (subgroupFunctionFieldNorm hΔH x) (ofQuotient (Quotient.mk _ τ)) =
      ((∏ i : ι, val i : ℂ) : OnePoint ℂ) := by
  rw [comap_subgroupFunctionFieldNorm_eq_prod K hK hΔH γ hγ hbij x]
  refine MeromorphicFunction.prod_apply_of_eq_coe fun i _ ↦ ?_
  rw [TauCeti.modularFunctionAction_apply_ofQuotient,
    _root_.Subgroup.compactifiedQuotientComap_apply,
    _root_.Subgroup.compactifiedQuotientMap_ofQuotient]
  exact hval i

/-- **Unit norm characterization on `ℍ`**: a unit `v` of `ℂ(X_H)` equals
`subgroupFunctionFieldNorm hΔH u` whenever for every `τ : ℍ` and every right-coset
representative `γ i` of `Δ·{±I} \ H·{±I}`, `u (γ i • τ) ≠ ∞` and
`v (τ) = ∏ i, finitePart u (γ i • τ)`. -/
theorem subgroupFunctionFieldNorm_eq_of_forall_ofQuotient {Δ H : Subgroup SL(2, ℤ)}
    [Δ.FiniteIndex] [H.FiniteIndex] (K : ℕ) [NeZero K]
    (hK : _root_.CongruenceSubgroup.Gamma K ≤ Δ) (hΔH : Δ ≤ H)
    {ι : Type*} [Fintype ι] (γ : ι → SL(2, ℤ)) (hγ : ∀ i, γ i ∈ H)
    (hbij : Function.Bijective fun i : ι ↦
      (QuotientGroup.mk ⟨(γ i)⁻¹, H.withCenter.inv_mem (H.le_withCenter (hγ i))⟩ :
        H.withCenter ⧸ Δ.withCenter.subgroupOf H.withCenter))
    (u : (MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (v : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (hfin : ∀ τ : ℍ, ∀ i : ι,
      (u : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ (γ i • τ))) ≠ ∞)
    (hprod : ∀ τ : ℍ,
      (v : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ)) =
        ((∏ i : ι, (u : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient).finitePart
          (ofQuotient (Quotient.mk _ (γ i • τ))) : ℂ) : OnePoint ℂ)) :
    Units.mk0 (subgroupFunctionFieldNorm hΔH (u : MeromorphicFunction _))
        (by
          let _instAlg := (_root_.Subgroup.compactifiedQuotientComap
            (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toRingHom.toAlgebra
          have _instFin := finiteDimensional_meromorphicFunction_of_le hK hΔH
          rw [subgroupFunctionFieldNorm_def]
          exact Algebra.norm_ne_zero_iff.mpr u.ne_zero) = v := by
  apply Units.ext
  refine _root_.Subgroup.compactifiedQuotientComap_injective
    (h := _root_.Subgroup.map_mono (f := sl2zToPSL2R) (hK.trans hΔH)) ?_
  refine _root_.Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
  let u' : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient := u
  rw [Units.val_mk0, comap_subgroupFunctionFieldNorm_apply_ofQuotient K hK hΔH γ hγ hbij u' τ _
    (fun i ↦ (MeromorphicFunction.coe_finitePart (hfin τ i)).symm)]
  rw [_root_.Subgroup.compactifiedQuotientComap_apply,
    _root_.Subgroup.compactifiedQuotientMap_ofQuotient]
  exact (hprod τ).symm

end PaperLib.NumberTheory.ModularForms

end
