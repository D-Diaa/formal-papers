/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.K3DerivedBridge

import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.ValuativeCriterion
import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
import TauCeti.FieldTheory.FunctionField.Place.Zeros

/-!
# Smooth Curve Affine Complement Finiteness and Very General Complex Points

Given a smooth integral separated complex curve `B`, an affine open `U`, a countable subring
`A₀ ⊆ Γ(B, U)`, and an uncountable set `W` of complex points of `B`, this module proves that
`B \ U` is finite and constructs a very general point `b₁ ∈ W ∩ U(ℂ)` whose evaluation map
`Γ(B, U) →+* ℂ` is injective on `A₀`.

## Main declarations

* `AlgebraicGeometry.exists_very_general_point`: existence of a complex point in an uncountable
  subset mapping into a given affine open with injective evaluation on a countable subring.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry

section VeryGeneralPoint

private theorem complexPoint_closedPoint_injective {B : Scheme.{0}}
    [Scheme.Over B (Spec (.of ℂ))] :
    Function.Injective (fun b : ComplexPoint B ↦
      b.1 (IsLocalRing.closedPoint ℂ : Spec (.of ℂ))) := by
  let p₀ : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  intro b₁ b₂ hpt
  change b₁.1 p₀ = b₂.1 p₀ at hpt
  apply Subtype.ext
  let x := b₁.1 p₀
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top x)
  have hrange₁ : Set.range b₁.1 ⊆ U.ι.opensRange := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y p₀, U.opensRange_ι]
    exact hxU
  have hrange₂ : Set.range b₂.1 ⊆ U.ι.opensRange := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y p₀, U.opensRange_ι, ← hpt]
    exact hxU
  let u₁ : Spec (.of ℂ) ⟶ (U : Scheme.{0}) := IsOpenImmersion.lift U.ι b₁.1 hrange₁
  let u₂ : Spec (.of ℂ) ⟶ (U : Scheme.{0}) := IsOpenImmersion.lift U.ι b₂.1 hrange₂
  have hu₁ : u₁ ≫ U.ι = b₁.1 := IsOpenImmersion.lift_fac U.ι b₁.1 hrange₁
  have hu₂ : u₂ ≫ U.ι = b₂.1 := IsOpenImmersion.lift_fac U.ι b₂.1 hrange₂
  let φ₁ : CommRingCat.of Γ(B, U) ⟶ CommRingCat.of ℂ :=
    (Scheme.Spec.preimage (u₁ ≫ hU.isoSpec.hom)).unop
  let φ₂ : CommRingCat.of Γ(B, U) ⟶ CommRingCat.of ℂ :=
    (Scheme.Spec.preimage (u₂ ≫ hU.isoSpec.hom)).unop
  let ιA : CommRingCat.of ℂ ⟶ CommRingCat.of Γ(B, U) :=
    (Scheme.Spec.preimage (hU.isoSpec.inv ≫ U.ι ≫ (B ↘ Spec (.of ℂ)))).unop
  have hSpec₁ : Spec.map φ₁ = u₁ ≫ hU.isoSpec.hom := Scheme.Spec.map_preimage _
  have hSpec₂ : Spec.map φ₂ = u₂ ≫ hU.isoSpec.hom := Scheme.Spec.map_preimage _
  have hSpecι : Spec.map ιA = hU.isoSpec.inv ≫ U.ι ≫ (B ↘ Spec (.of ℂ)) :=
    Scheme.Spec.map_preimage _
  have hsec₁ : ιA ≫ φ₁ = 𝟙 (CommRingCat.of ℂ) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hSpec₁, hSpecι, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, hu₁]
    exact b₁.2
  have hsec₂ : ιA ≫ φ₂ = 𝟙 (CommRingCat.of ℂ) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hSpec₂, hSpecι, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, hu₂]
    exact b₂.2
  have hu_pt : u₁ p₀ = u₂ p₀ := by
    apply U.ι.isOpenEmbedding.injective
    change (u₁ ≫ U.ι) p₀ = (u₂ ≫ U.ι) p₀
    rw [hu₁, hu₂]
    exact hpt
  have hker : RingHom.ker φ₁.hom = RingHom.ker φ₂.hom := by
    have hsp : (Spec.map φ₁) p₀ = (Spec.map φ₂) p₀ := by
      rw [hSpec₁, hSpec₂, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hu_pt]
    have hcomap := congrArg PrimeSpectrum.asIdeal hsp
    change Ideal.comap φ₁.hom (IsLocalRing.maximalIdeal ℂ) =
      Ideal.comap φ₂.hom (IsLocalRing.maximalIdeal ℂ) at hcomap
    rw [IsLocalRing.maximalIdeal_eq_bot] at hcomap
    ext a
    have h1 : a ∈ RingHom.ker φ₁.hom ↔ a ∈ Ideal.comap φ₁.hom (⊥ : Ideal ℂ) :=
      Iff.rfl
    have h2 : a ∈ RingHom.ker φ₂.hom ↔ a ∈ Ideal.comap φ₂.hom (⊥ : Ideal ℂ) :=
      Iff.rfl
    rw [h1, h2, hcomap]
  have hφeq : φ₁ = φ₂ := by
    ext a
    have hsub : a - ιA.hom (φ₁.hom a) ∈ RingHom.ker φ₁.hom := by
      rw [RingHom.mem_ker, map_sub]
      have h1 : φ₁.hom (ιA.hom (φ₁.hom a)) = φ₁.hom a :=
        congrArg (fun f : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ ↦ f.hom (φ₁.hom a)) hsec₁
      rw [h1, sub_self]
    rw [hker, RingHom.mem_ker, map_sub] at hsub
    have h2 : φ₂.hom (ιA.hom (φ₁.hom a)) = φ₁.hom a :=
      congrArg (fun f : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ ↦ f.hom (φ₁.hom a)) hsec₂
    rw [h2, sub_eq_zero] at hsub
    exact hsub.symm
  have hueq : u₁ = u₂ := by
    rw [← cancel_mono hU.isoSpec.hom, ← hSpec₁, ← hSpec₂, hφeq]
  rw [← hu₁, ← hu₂, hueq]

private theorem finite_compl_of_smooth_curve {B : Scheme.{0}} [Scheme.Over B (Spec (.of ℂ))]
    [IsIntegral B] [IsSeparated (B ↘ Spec (.of ℂ))]
    [LocallyOfFiniteType (B ↘ Spec (.of ℂ))] [Smooth (B ↘ Spec (.of ℂ))]
    (hdim : topologicalKrullDim B = 1) {U : B.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    ((U : Set B)ᶜ).Finite := by
  classical
  have _ : B.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from (B ↘ Spec (.of ℂ))]
    infer_instance
  have hFF : TauCeti.IsFunctionField ℂ B.functionField :=
    (TauCeti.AlgebraicGeometry.isFunctionField_functionField_iff ℂ).mpr hdim
  have hgen_mem : genericPoint B ∈ U :=
    ((genericPoint_spec B).specializes (Set.mem_univ _)).mem_open U.isOpen (Classical.arbitrary U).2
  -- Every point `x ≠ genericPoint B` has a DVR stalk defining a place of `B.functionField / ℂ`.
  have hDVR (x : B) (hx : x ≠ genericPoint B) : IsDiscreteValuationRing (B.presheaf.stalk x) := by
    have hcoh : Order.coheight x = 1 :=
      (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hdim.le).mpr hx
    exact TauCeti.AlgebraicGeometry.isDiscreteValuationRing_stalk_of_smooth ℂ ⟨x, hcoh⟩
  let valSub (x : B) (hx : x ≠ genericPoint B) : ValuationSubring B.functionField :=
    let _ : IsDiscreteValuationRing (B.presheaf.stalk x) := hDVR x hx
    ⟨(algebraMap (B.presheaf.stalk x) B.functionField).range,
      ValuationRing.isInteger_or_isInteger (B.presheaf.stalk x)⟩
  have hval_k (x : B) (hx : x ≠ genericPoint B) (c : ℂ) :
      algebraMap ℂ B.functionField c ∈ valSub x hx := by
    let sp : B.presheaf.stalk x ⟶ B.functionField :=
      B.presheaf.stalkSpecializes ((genericPoint_spec B).specializes trivial)
    have hfac : Spec.map sp ≫ B.fromSpecStalk x = B.fromSpecStalk (genericPoint B) :=
      B.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec B).specializes trivial)
    let σx : CommRingCat.of ℂ ⟶ B.presheaf.stalk x :=
      (Scheme.Spec.preimage (B.fromSpecStalk x ≫ (B ↘ Spec (.of ℂ)))).unop
    have hSpecσ : Spec.map σx = B.fromSpecStalk x ≫ (B ↘ Spec (.of ℂ)) :=
      Scheme.Spec.map_preimage _
    have hcomp : Spec.map (σx ≫ sp) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ B.functionField)) := by
      rw [Spec.map_comp, hSpecσ, ← Category.assoc, hfac]
      exact Scheme.fromSpecStalk_genericPoint_comp_over ℂ B
    have hring := Spec.map_injective hcomp
    refine ⟨σx.hom c, ?_⟩
    exact congrArg (fun f : CommRingCat.of ℂ ⟶ B.functionField ↦ f.hom c) hring
  have hval_ne_top (x : B) (hx : x ≠ genericPoint B) : valSub x hx ≠ ⊤ := by
    let _ : IsDiscreteValuationRing (B.presheaf.stalk x) := hDVR x hx
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (B.presheaf.stalk x)
    intro htop
    have hinv : (algebraMap (B.presheaf.stalk x) B.functionField ϖ)⁻¹ ∈ valSub x hx := by
      rw [htop]; trivial
    obtain ⟨r, hr⟩ := hinv
    have hmul : algebraMap (B.presheaf.stalk x) B.functionField (r * ϖ) = 1 := by
      rw [map_mul, hr, inv_mul_cancel₀]
      exact map_ne_zero_of_mem_nonZeroDivisors _
        (IsFractionRing.injective (B.presheaf.stalk x) B.functionField)
        (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)
    have h1 : r * ϖ = 1 :=
      IsFractionRing.injective (B.presheaf.stalk x) B.functionField (hmul.trans (map_one _).symm)
    exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨r, mul_comm r ϖ ▸ h1⟩)
  let placeOf (x : B) (hx : x ≠ genericPoint B) : TauCeti.Place ℂ B.functionField :=
    TauCeti.Place.ofValuationSubring hFF (hval_k x hx) (hval_ne_top x hx)
  -- `x ↦ placeOf x` is injective by separatedness of `B`.
  have hplace_inj : ∀ x₁ (hx₁ : x₁ ≠ genericPoint B) x₂ (hx₂ : x₂ ≠ genericPoint B),
      placeOf x₁ hx₁ = placeOf x₂ hx₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ heq
    let _ : IsDiscreteValuationRing (B.presheaf.stalk x₁) := hDVR x₁ hx₁
    let _ : IsDiscreteValuationRing (B.presheaf.stalk x₂) := hDVR x₂ hx₂
    have hv : valSub x₁ hx₁ = valSub x₂ hx₂ := by
      rw [← TauCeti.Place.integers_ofValuationSubring hFF
          (hval_k x₁ hx₁) (hval_ne_top x₁ hx₁),
        ← TauCeti.Place.integers_ofValuationSubring hFF
          (hval_k x₂ hx₂) (hval_ne_top x₂ hx₂)]
      change (placeOf x₁ hx₁).integers = (placeOf x₂ hx₂).integers
      rw [heq]
    have hrange_eq : (algebraMap (B.presheaf.stalk x₁) B.functionField).range =
        (algebraMap (B.presheaf.stalk x₂) B.functionField).range :=
      congrArg ValuationSubring.toSubring hv
    have hsub : ∀ r : B.presheaf.stalk x₁,
        algebraMap (B.presheaf.stalk x₁) B.functionField r ∈
          (Algebra.ofId (B.presheaf.stalk x₂) B.functionField).range := fun r ↦ by
      change algebraMap (B.presheaf.stalk x₁) B.functionField r ∈
        (algebraMap (B.presheaf.stalk x₂) B.functionField).range
      rw [← hrange_eq]; exact ⟨r, rfl⟩
    let e₂ := AlgEquiv.ofInjective (Algebra.ofId (B.presheaf.stalk x₂) B.functionField)
      (IsFractionRing.injective (B.presheaf.stalk x₂) B.functionField)
    let φ : B.presheaf.stalk x₁ →+* B.presheaf.stalk x₂ :=
      e₂.symm.toRingHom.comp
        ((algebraMap (B.presheaf.stalk x₁) B.functionField).codRestrict _ hsub)
    have hφ_comp :
        (algebraMap (B.presheaf.stalk x₂) B.functionField).comp φ =
          algebraMap (B.presheaf.stalk x₁) B.functionField := by
      ext r
      change (e₂ (e₂.symm
        ⟨algebraMap (B.presheaf.stalk x₁) B.functionField r, hsub r⟩)).1 = _
      simp
    have hfac₁ :
        Spec.map (CommRingCat.ofHom (algebraMap (B.presheaf.stalk x₂) B.functionField)) ≫
          Spec.map (CommRingCat.ofHom φ) ≫ B.fromSpecStalk x₁ =
        B.fromSpecStalk (genericPoint B) := by
      rw [← Spec.map_comp_assoc]
      change Spec.map (CommRingCat.ofHom
          ((algebraMap (B.presheaf.stalk x₂) B.functionField).comp φ)) ≫
        B.fromSpecStalk x₁ = _
      rw [hφ_comp]
      exact B.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec B).specializes trivial)
    have hfac₂ :
        Spec.map (CommRingCat.ofHom (algebraMap (B.presheaf.stalk x₂) B.functionField)) ≫
          B.fromSpecStalk x₂ = B.fromSpecStalk (genericPoint B) :=
      B.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec B).specializes trivial)
    let S' : ValuativeCommSq (Limits.terminal.from B) :=
      ⟨B.presheaf.stalk x₂, B.functionField, B.fromSpecStalk (genericPoint B),
        Limits.terminal.from _, ⟨Limits.terminal.hom_ext _ _⟩⟩
    have _ := IsSeparated.valuativeCriterion (Limits.terminal.from B) S'
    have hmor : Spec.map (CommRingCat.ofHom φ) ≫ B.fromSpecStalk x₁ = B.fromSpecStalk x₂ :=
      congrArg CommSq.LiftStruct.l (Subsingleton.elim (α := S'.commSq.LiftStruct)
        ⟨Spec.map (CommRingCat.ofHom φ) ≫ B.fromSpecStalk x₁, hfac₁,
          Limits.terminal.hom_ext _ _⟩
        ⟨B.fromSpecStalk x₂, hfac₂, Limits.terminal.hom_ext _ _⟩)
    have hloc : IsLocalHom φ := by
      constructor
      intro a ha
      by_contra hnu
      have hne : a ≠ 0 := by intro h0; subst h0; simp at ha
      obtain ⟨b, hb⟩ := ha.exists_right_inv
      have haK : algebraMap (B.presheaf.stalk x₁) B.functionField a ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _
          (IsFractionRing.injective (B.presheaf.stalk x₁) B.functionField)
          (mem_nonZeroDivisors_of_ne_zero hne)
      have hinv_mem : (algebraMap (B.presheaf.stalk x₁) B.functionField a)⁻¹ ∈
          valSub x₁ hx₁ := by
        rw [hv]
        refine ⟨b, ?_⟩
        apply mul_right_cancel₀ haK
        rw [inv_mul_cancel₀ haK]
        have hcomp_a : algebraMap (B.presheaf.stalk x₁) B.functionField a =
            algebraMap (B.presheaf.stalk x₂) B.functionField (φ a) := by
          rw [← hφ_comp]; rfl
        rw [hcomp_a, ← map_mul, mul_comm, hb, map_one]
      obtain ⟨c, hc⟩ := hinv_mem
      have hca : c * a = 1 := IsFractionRing.injective (B.presheaf.stalk x₁) B.functionField (by
        rw [map_mul, hc, inv_mul_cancel₀ haK, map_one])
      exact hnu (isUnit_iff_exists_inv.mpr ⟨c, mul_comm c a ▸ hca⟩)
    let p₂ : Spec (B.presheaf.stalk x₂) := IsLocalRing.closedPoint (B.presheaf.stalk x₂)
    have hpt := congrArg (fun f : Spec (B.presheaf.stalk x₂) ⟶ B ↦ f p₂) hmor
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint] at hpt
    have hcl : (Spec.map (CommRingCat.ofHom φ)) p₂ =
        (IsLocalRing.closedPoint (B.presheaf.stalk x₁) : Spec (B.presheaf.stalk x₁)) := by
      apply PrimeSpectrum.ext
      change Ideal.comap φ (IsLocalRing.maximalIdeal _) = IsLocalRing.maximalIdeal _
      ext r
      simp only [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact ⟨fun h hu ↦ h (hu.map φ), fun h hu ↦ h (isUnit_of_map_unit φ r hu)⟩
    rw [hcl, Scheme.fromSpecStalk_closedPoint] at hpt
    exact hpt
  -- Pick finite `ℂ`-algebra generators of `Γ(B, U)`.
  let ιA : CommRingCat.of ℂ ⟶ CommRingCat.of Γ(B, U) :=
    (Scheme.Spec.preimage (hU.isoSpec.inv ≫ U.ι ≫ (B ↘ Spec (.of ℂ)))).unop
  have hSpecι : Spec.map ιA = hU.isoSpec.inv ≫ U.ι ≫ (B ↘ Spec (.of ℂ)) :=
    Scheme.Spec.map_preimage _
  let _ : Algebra ℂ Γ(B, U) := ιA.hom.toAlgebra
  have hftA : Algebra.FiniteType ℂ Γ(B, U) := by
    have hLFT : LocallyOfFiniteType (Spec.map ιA) := by rw [hSpecι]; infer_instance
    exact RingHom.finiteType_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hLFT)
  have _ : IsFractionRing Γ(B, U) B.functionField :=
    functionField_isFractionRing_of_isAffineOpen B U hU
  have hgenU :
      Spec.map (B.presheaf.germ U (genericPoint B) hgen_mem) ≫ hU.isoSpec.inv ≫ U.ι =
        B.fromSpecStalk (genericPoint B) :=
    hU.fromSpecStalk_eq_fromSpecStalk hgen_mem
  have htower : IsScalarTower ℂ Γ(B, U) B.functionField := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    have hcomp : Spec.map (ιA ≫ B.presheaf.germ U (genericPoint B) hgen_mem) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ B.functionField)) := by
      rw [Spec.map_comp, hSpecι, ← Category.assoc, ← Category.assoc,
        Category.assoc (Spec.map _), hgenU]
      exact Scheme.fromSpecStalk_genericPoint_comp_over ℂ B
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hcomp).symm
  obtain ⟨s, hs⟩ := hftA.out
  -- Any `x ∉ U` must have a pole at some generator `a ∈ s`.
  let badPlaces : Set (TauCeti.Place ℂ B.functionField) :=
    ⋃ a ∈ s, {P : TauCeti.Place ℂ B.functionField |
      P.ord (algebraMap Γ(B, U) B.functionField a) < 0}
  have hbad_fin : badPlaces.Finite :=
    s.finite_toSet.biUnion fun a _ ↦ TauCeti.Place.finite_setOf_ord_neg hFF _
  have hmem_bad : ∀ x (hx : x ∈ (U : Set B)ᶜ),
      have hxη : x ≠ genericPoint B := fun h ↦ hx (h ▸ hgen_mem)
      placeOf x hxη ∈ badPlaces := by
    intro x hx hxη
    by_contra hnot
    simp only [badPlaces, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    have hsub_gen : ∀ a ∈ s, algebraMap Γ(B, U) B.functionField a ∈ valSub x hxη := by
      intro a ha
      rw [← TauCeti.Place.integers_ofValuationSubring hFF (hval_k x hxη) (hval_ne_top x hxη)]
      exact (TauCeti.Place.mem_integers_iff_ord_nonneg _).mpr (hnot a ha)
    have hall : ∀ g : Γ(B, U), algebraMap Γ(B, U) B.functionField g ∈ valSub x hxη := by
      intro g
      have hg_top : g ∈ Algebra.adjoin ℂ (s : Set Γ(B, U)) := by rw [hs]; trivial
      refine Algebra.adjoin_induction (fun a ha ↦ hsub_gen a ha)
        (fun c ↦ by
          rw [← IsScalarTower.algebraMap_apply ℂ Γ(B, U) B.functionField]
          exact hval_k x hxη c)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
        (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb)
        hg_top
    let _ : IsDiscreteValuationRing (B.presheaf.stalk x) := hDVR x hxη
    let eR := AlgEquiv.ofInjective (Algebra.ofId (B.presheaf.stalk x) B.functionField)
      (IsFractionRing.injective (B.presheaf.stalk x) B.functionField)
    let ψ : Γ(B, U) →+* B.presheaf.stalk x :=
      eR.symm.toRingHom.comp
        ((algebraMap Γ(B, U) B.functionField).codRestrict _ hall)
    have hψ_comp :
        (algebraMap (B.presheaf.stalk x) B.functionField).comp ψ =
          algebraMap Γ(B, U) B.functionField := by
      ext g
      change (eR (eR.symm ⟨algebraMap Γ(B, U) B.functionField g, hall g⟩)).1 = _
      simp
    have hfac₁ :
        Spec.map (CommRingCat.ofHom (algebraMap (B.presheaf.stalk x) B.functionField)) ≫
          Spec.map (CommRingCat.ofHom ψ) ≫ hU.isoSpec.inv ≫ U.ι =
        B.fromSpecStalk (genericPoint B) := by
      rw [← Spec.map_comp_assoc]
      change Spec.map (CommRingCat.ofHom
          ((algebraMap (B.presheaf.stalk x) B.functionField).comp ψ)) ≫
        hU.isoSpec.inv ≫ U.ι = _
      rw [hψ_comp]
      exact hgenU
    have hfac₂ :
        Spec.map (CommRingCat.ofHom (algebraMap (B.presheaf.stalk x) B.functionField)) ≫
          B.fromSpecStalk x = B.fromSpecStalk (genericPoint B) :=
      B.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec B).specializes trivial)
    let S' : ValuativeCommSq (Limits.terminal.from B) :=
      ⟨B.presheaf.stalk x, B.functionField, B.fromSpecStalk (genericPoint B),
        Limits.terminal.from _, ⟨Limits.terminal.hom_ext _ _⟩⟩
    have _ := IsSeparated.valuativeCriterion (Limits.terminal.from B) S'
    have hmor : Spec.map (CommRingCat.ofHom ψ) ≫ hU.isoSpec.inv ≫ U.ι = B.fromSpecStalk x :=
      congrArg CommSq.LiftStruct.l (Subsingleton.elim (α := S'.commSq.LiftStruct)
        ⟨Spec.map (CommRingCat.ofHom ψ) ≫ hU.isoSpec.inv ≫ U.ι, hfac₁,
          Limits.terminal.hom_ext _ _⟩
        ⟨B.fromSpecStalk x, hfac₂, Limits.terminal.hom_ext _ _⟩)
    let px : Spec (B.presheaf.stalk x) := IsLocalRing.closedPoint (B.presheaf.stalk x)
    have hpt := congrArg (fun f : Spec (B.presheaf.stalk x) ⟶ B ↦ f px) hmor
    rw [Scheme.fromSpecStalk_closedPoint, ← Category.assoc] at hpt
    have hpt' : U.ι ((Spec.map (CommRingCat.ofHom ψ) ≫ hU.isoSpec.inv) px) = x := by
      simpa only [Scheme.Hom.comp_apply] using hpt
    exact hx (hpt' ▸ ((Spec.map (CommRingCat.ofHom ψ) ≫ hU.isoSpec.inv) px).2)
  let fMap : ↥((U : Set B)ᶜ) → TauCeti.Place ℂ B.functionField :=
    fun x ↦ placeOf x.1 (fun h ↦ x.2 (h ▸ hgen_mem))
  have hf_inj : Function.Injective fMap := by
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h
    exact Subtype.ext (hplace_inj x₁ (fun h0 ↦ hx₁ (h0 ▸ hgen_mem))
      x₂ (fun h0 ↦ hx₂ (h0 ▸ hgen_mem)) h)
  have hf_sub : Set.range fMap ⊆ badPlaces := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact hmem_bad x hx
  have _ : Finite (Set.range fMap) := (hbad_fin.subset hf_sub).to_subtype
  have _ : Finite ↥((U : Set B)ᶜ) := Finite.of_injective_finite_range hf_inj
  exact Set.toFinite _

/-- Given a smooth, integral, separated, locally of finite type `1`-dimensional complex scheme `B`
(`hdim`), a nonempty affine open `U` (`hU`), a countable subring `A₀ ⊆ Γ(B, U)`, and an uncountable
set `W` of complex points of `B` (`hnc`), there exist a point `b₁ ∈ W` sending the closed point of
`Spec ℂ` into `U` and a ring homomorphism `ev : Γ(B, U) →+* ℂ` factoring `b₁.1` through
`hU.isoSpec.inv ≫ U.ι` whose restriction `ev.comp A₀.subtype` to `A₀` is injective. -/
theorem exists_very_general_point {B : Scheme.{0}} [Scheme.Over B (Spec (.of ℂ))]
    [IsIntegral B] [IsSeparated (B ↘ Spec (.of ℂ))]
    [LocallyOfFiniteType (B ↘ Spec (.of ℂ))] [Smooth (B ↘ Spec (.of ℂ))]
    (hdim : topologicalKrullDim B = 1) {U : B.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (A₀ : Subring Γ(B, U)) [Countable A₀]
    {W : Set (ComplexPoint B)} (hnc : ¬ W.Countable) :
    ∃ (b₁ : ComplexPoint B)
      (_ : b₁.1 (IsLocalRing.closedPoint ℂ : Spec (.of ℂ)) ∈ U)
      (ev : Γ(B, U) →+* ℂ),
      b₁ ∈ W ∧
      Spec.map (CommRingCat.ofHom ev) ≫ hU.isoSpec.inv ≫ U.ι = b₁.1 ∧
      Function.Injective (ev.comp A₀.subtype) := by
  classical
  let p₀ : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  have hNoeth : IsNoetherianRing Γ(B, U) := by
    let ιA : CommRingCat.of ℂ ⟶ CommRingCat.of Γ(B, U) :=
      (Scheme.Spec.preimage (hU.isoSpec.inv ≫ U.ι ≫ (B ↘ Spec (.of ℂ)))).unop
    have hSpecι : Spec.map ιA = hU.isoSpec.inv ≫ U.ι ≫ (B ↘ Spec (.of ℂ)) :=
      Scheme.Spec.map_preimage _
    let _ : Algebra ℂ Γ(B, U) := ιA.hom.toAlgebra
    have hLFT : LocallyOfFiniteType (Spec.map ιA) := by rw [hSpecι]; infer_instance
    have _ : Algebra.FiniteType ℂ Γ(B, U) :=
      RingHom.finiteType_algebraMap.mp
        ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hLFT)
    exact Algebra.FiniteType.isNoetherianRing ℂ Γ(B, U)
  have hdimA : ringKrullDim Γ(B, U) = 1 := by
    have hUdim : topologicalKrullDim (U : Scheme.{0}) = topologicalKrullDim B :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
        (B ↘ Spec (.of ℂ)) U.isOpen.isOpenEmbedding_subtypeVal
    have hspec_dim : topologicalKrullDim (PrimeSpectrum Γ(B, U)) =
        topologicalKrullDim (U : Scheme.{0}) :=
      (hU.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq).symm
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, hspec_dim, hUdim, hdim]
  have hev_of (b : ComplexPoint B) (hb : b.1 p₀ ∈ U) :
      ∃ ev : Γ(B, U) →+* ℂ,
        Spec.map (CommRingCat.ofHom ev) ≫ hU.isoSpec.inv ≫ U.ι = b.1 := by
    have hrange : Set.range b.1 ⊆ U.ι.opensRange := by
      rintro _ ⟨y, rfl⟩
      rw [Subsingleton.elim y p₀, U.opensRange_ι]
      exact hb
    let bU := IsOpenImmersion.lift U.ι b.1 hrange
    let φ := (Scheme.Spec.preimage (bU ≫ hU.isoSpec.hom)).unop
    have hSpec : Spec.map φ = bU ≫ hU.isoSpec.hom := Scheme.Spec.map_preimage _
    refine ⟨φ.hom, ?_⟩
    change Spec.map φ ≫ hU.isoSpec.inv ≫ U.ι = b.1
    rw [hSpec, Category.assoc, Iso.hom_inv_id_assoc]
    exact IsOpenImmersion.lift_fac U.ι b.1 hrange
  let B_out : Set (ComplexPoint B) := {b | b.1 p₀ ∉ U}
  have hBout_cnt : B_out.Countable := by
    have hfin : ((U : Set B)ᶜ).Finite := finite_compl_of_smooth_curve hdim hU
    exact (hfin.preimage complexPoint_closedPoint_injective.injOn).countable
  let B_zero (a : Γ(B, U)) : Set (ComplexPoint B) :=
    {b | ∃ (hb : b.1 p₀ ∈ U) (ev : Γ(B, U) →+* ℂ),
      Spec.map (CommRingCat.ofHom ev) ≫ hU.isoSpec.inv ≫ U.ι = b.1 ∧ ev a = 0}
  have hBzero_cnt (a : Γ(B, U)) (ha : a ≠ 0) : (B_zero a).Countable := by
    have hmin_fin : (Ideal.span ({a} : Set Γ(B, U))).minimalPrimes.Finite :=
      Ideal.finite_minimalPrimes_of_isNoetherianRing Γ(B, U) (Ideal.span {a})
    let toPrime : B_zero a → Ideal Γ(B, U) := fun b ↦
      (hU.isoSpec.hom ⟨b.1.1 p₀, b.2.choose⟩).asIdeal
    have htoPrime_inj : Function.Injective toPrime := by
      rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ h
      apply Subtype.ext
      apply complexPoint_closedPoint_injective
      have hspec : hU.isoSpec.hom ⟨b₁.1 p₀, hb₁.choose⟩ =
          hU.isoSpec.hom ⟨b₂.1 p₀, hb₂.choose⟩ :=
        PrimeSpectrum.ext h
      have hsub := hU.isoSpec.hom.homeomorph.injective hspec
      exact congrArg Subtype.val hsub
    have htoPrime_mem : ∀ b : B_zero a,
        toPrime b ∈ (Ideal.span ({a} : Set Γ(B, U))).minimalPrimes := by
      rintro ⟨b, hbU, ev, hev, hva⟩
      let u : (U : Scheme.{0}) := ⟨b.1 p₀, hbU⟩
      have hsp_eq : hU.isoSpec.hom u = Spec.map (CommRingCat.ofHom ev) p₀ := by
        apply hU.isoSpec.inv.homeomorph.injective
        have h1 : hU.isoSpec.inv (hU.isoSpec.hom u) = u := by
          change (hU.isoSpec.hom ≫ hU.isoSpec.inv) u = u
          rw [Iso.hom_inv_id]; rfl
        change hU.isoSpec.inv (hU.isoSpec.hom u) =
          hU.isoSpec.inv (Spec.map (CommRingCat.ofHom ev) p₀)
        rw [h1]
        apply U.ι.isOpenEmbedding.injective
        change b.1 p₀ = (Spec.map (CommRingCat.ofHom ev) ≫ hU.isoSpec.inv ≫ U.ι) p₀
        rw [hev]
      have hideal : toPrime ⟨b, hbU, ev, hev, hva⟩ = RingHom.ker ev := by
        dsimp only [toPrime]
        change (hU.isoSpec.hom u).asIdeal = RingHom.ker ev
        rw [hsp_eq]
        change Ideal.comap ev (IsLocalRing.maximalIdeal ℂ) = RingHom.ker ev
        rw [IsLocalRing.maximalIdeal_eq_bot]
        rfl
      let p := toPrime ⟨b, hbU, ev, hev, hva⟩
      have hp_prime : p.IsPrime := (hU.isoSpec.hom u).isPrime
      have ha_mem : a ∈ p := by
        change a ∈ toPrime ⟨b, hbU, ev, hev, hva⟩
        rw [hideal, RingHom.mem_ker]
        exact hva
      have hspan_le : Ideal.span {a} ≤ p := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem)
      refine ⟨⟨hp_prime, hspan_le⟩, fun q ⟨hq_prime, hq_le⟩ hqp ↦ ?_⟩
      by_contra hne
      have hlt : q < p := lt_of_le_of_ne hqp fun h ↦ hne h.symm.le
      have hq_ne_bot : (⊥ : Ideal Γ(B, U)) < q := by
        refine bot_lt_iff_ne_bot.mpr fun hbot ↦ ha ?_
        have : a ∈ q := hq_le (Ideal.subset_span rfl)
        rwa [hbot, Ideal.mem_bot] at this
      let s0 : PrimeSpectrum Γ(B, U) := ⟨⊥, Ideal.isPrime_bot⟩
      let s1 : PrimeSpectrum Γ(B, U) := ⟨q, hq_prime⟩
      let s2 : PrimeSpectrum Γ(B, U) := ⟨p, hp_prime⟩
      have hlt01 : s0 < s1 := hq_ne_bot
      have hlt12 : s1 < s2 := hlt
      let hseries : LTSeries (PrimeSpectrum Γ(B, U)) :=
        ⟨2, ![s0, s1, s2], fun i ↦ by
          fin_cases i
          · exact hlt01
          · exact hlt12⟩
      have h2le : (2 : WithBot ℕ∞) ≤ ringKrullDim Γ(B, U) := by
        rw [ringKrullDim, Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr
          (le_iSup (fun t : LTSeries (PrimeSpectrum Γ(B, U)) ↦ (t.length : ℕ∞)) hseries)
      rw [hdimA] at h2le
      exact absurd h2le (by decide)
    have _ : Finite (Set.range toPrime) :=
      (hmin_fin.subset (by rintro _ ⟨b, rfl⟩; exact htoPrime_mem b)).to_subtype
    have _ : Finite (B_zero a) := Finite.of_injective_finite_range htoPrime_inj
    exact (Set.toFinite (B_zero a)).countable
  let Bad : Set (ComplexPoint B) :=
    B_out ∪ ⋃ (a : A₀) (_ : (a : Γ(B, U)) ≠ 0), B_zero (a : Γ(B, U))
  have hBad_cnt : Bad.Countable :=
    hBout_cnt.union (Set.countable_iUnion fun a ↦ Set.countable_iUnion fun ha ↦ hBzero_cnt a ha)
  have hne : (W \ Bad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hnc (hBad_cnt.mono hemp)
  obtain ⟨b₁, hb₁W, hb₁Bad⟩ := hne
  have hb₁U : b₁.1 p₀ ∈ U := by
    by_contra hnot
    exact hb₁Bad (Or.inl hnot)
  obtain ⟨ev, hev⟩ := hev_of b₁ hb₁U
  refine ⟨b₁, hb₁U, ev, hb₁W, hev, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  have haA : (a : Γ(B, U)) ≠ 0 := fun h ↦ ha0 (Subtype.ext h)
  exact hb₁Bad (Or.inr (Set.mem_iUnion.mpr
    ⟨a, Set.mem_iUnion.mpr ⟨haA, ⟨hb₁U, ev, hev, ha⟩⟩⟩))

end VeryGeneralPoint

end AlgebraicGeometry
