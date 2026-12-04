/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.AInfinity.Unital
public import TauCeti.CategoryTheory.AInfinity.Functor.QuasiEquivalence

import TauCeti.CategoryTheory.AInfinity.StrictFunctor.SingleObj

/-!
# Cohomological Functor Unitality, Homotopy-Category Functoriality, and Two-Out-Of-Three

This module establishes composition and cancellation laws for cohomologically unital `A∞` functors,
strict covariant functoriality of `H⁰(-)` and Hom cohomology maps on composite `A∞` functors, and
two-out-of-three properties for quasi-fully faithful `A∞` functors and quasi-equivalences, together
with a sharpness witness separating strict `A∞` functors from cohomologically unital ones. All
results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.AInfinityFunctor.mapHomotopyCategoryCompIso`: canonical natural
  isomorphism witnessing functoriality of `H⁰(-)` on composite unital `A∞` functors.

## Main results

* `PaperLib.CategoryTheory.AInfinityFunctor.IsUnital.comp`,
  `PaperLib.CategoryTheory.AInfinityFunctor.IsUnital.of_comp_of_surjective`,
  `PaperLib.CategoryTheory.AInfinityFunctor.IsUnital.of_comp_of_isQuasiFullyFaithful`,
  `PaperLib.CategoryTheory.AInfinityFunctor.exists_strictFunctor_not_isUnital_nontrivial`:
  composition and cancellation laws for cohomological unitality of `A∞` functors, plus a
  non-unital strict functor witness between strictly unital `A∞` categories over any nontrivial
  commutative ring.
* `PaperLib.CategoryTheory.AInfinityFunctor.homClassMap_id`,
  `PaperLib.CategoryTheory.AInfinityFunctor.homClassMap_id_apply`,
  `PaperLib.CategoryTheory.AInfinityFunctor.homClassMap_comp`,
  `PaperLib.CategoryTheory.AInfinityFunctor.homClassMap_comp_apply`,
  `PaperLib.CategoryTheory.AInfinityFunctor.homCohomologyMap_id`,
  `PaperLib.CategoryTheory.AInfinityFunctor.homCohomologyMap_id_apply`,
  `PaperLib.CategoryTheory.AInfinityFunctor.homCohomologyMap_comp`,
  `PaperLib.CategoryTheory.AInfinityFunctor.homCohomologyMap_comp_apply`,
  `PaperLib.CategoryTheory.AInfinityFunctor.mapHomotopyCategory_comp`,
  `PaperLib.CategoryTheory.AInfinityFunctor.mapHomotopyCategoryCompIso_hom_app`,
  `PaperLib.CategoryTheory.AInfinityFunctor.mapHomotopyCategoryCompIso_inv_app`:
  strict covariant functoriality of Hom cohomology maps and the homotopy-category functor `H⁰(-)`.
* `PaperLib.CategoryTheory.AInfinityFunctor.IsQuasiFullyFaithful.of_comp_left`,
  `PaperLib.CategoryTheory.AInfinityFunctor.IsQuasiFullyFaithful.of_comp_right_of_surjective`,
  `PaperLib.CategoryTheory.AInfinityFunctor.IsQuasiEquivalence.of_comp_left`,
  `PaperLib.CategoryTheory.AInfinityFunctor.IsQuasiEquivalence.of_comp_right`:
  two-out-of-three properties for quasi-fully faithful `A∞` functors and quasi-equivalences.

## References

* B. Keller, *Introduction to A-infinity algebras and modules*, Homology, Homotopy and
  Applications **3** (2001), no. 1, Section 7.
* V. Lyubashenko, *Category of A-infinity-categories*, Homology, Homotopy and Applications
  **5** (2003), no. 1.
* P. Seidel, *Fukaya categories and Picard-Lefschetz theory*, Zurich Lectures in Advanced
  Mathematics, European Mathematical Society, 2008, Chapter I.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Chapters 1, 11, doi:10.1007/3-540-27950-4.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Chapter 1,
  ISBN 048680903X.
* [E. Riehl and D. Verity, *Elements of $\infty$-Category Theory*][RiehlVerity2022] (2022),
  Cambridge Studies in Advanced Mathematics, Cambridge University Press,
  doi:10.1017/9781108936880.

## Tags

A-infinity category, A-infinity functor, cohomological unitality, homotopy category,
quasi-equivalence, two-out-of-three
-/

public section

open TauCeti CategoryTheory GradedLinearQuiver

namespace PaperLib.CategoryTheory.AInfinityFunctor

universe u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ w

/-! ### Part 1: Composition, Cancellation, and Sharpness for Cohomological Functor Unitality -/

section FunctorUnitality

variable {R : Type w} [CommRing R]
  {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [GradedLinearQuiver.{u₁, v₁, w} R C]
  [GradedLinearQuiver.{u₂, v₂, w} R D] [GradedLinearQuiver.{u₃, v₃, w} R E]
  {ℬ : AInfinityCategory R C} {𝒞 : AInfinityCategory R D} {𝒟 : AInfinityCategory R E}

/-- Cohomologically unital `A∞` functors through a cohomologically unital intermediate `A∞`
category are closed under composition. -/
theorem IsUnital.comp {𝒢 : AInfinityFunctor 𝒞 𝒟} {ℱ : AInfinityFunctor ℬ 𝒞}
    (h𝒞 : 𝒞.CohomologicallyUnital) (h𝒢 : 𝒢.IsUnital) (hℱ : ℱ.IsUnital) :
    (𝒢.comp ℱ).IsUnital := by
  rw [TauCeti.AInfinityFunctor.isUnital_def]
  intro eB eD heB heD X
  obtain ⟨eC, heC⟩ := 𝒞.cohomologicallyUnital_iff.mp h𝒞
  have hF_unit := 𝒢.map_mem_range_homDifferential ((ℱ.isUnital_def.mp hℱ) heB heC X)
  have hG_unit := (𝒢.isUnital_def.mp h𝒢) heC heD (ℱ.obj X)
  have hsum := add_mem hF_unit hG_unit
  rw [map_sub, sub_add_sub_cancel, ← TauCeti.AInfinityFunctor.comp_map_apply] at hsum
  exact hsum

/-- If `𝒢 ∘ ℱ` and `ℱ` are cohomologically unital, `ℬ` is cohomologically unital, and `ℱ.obj` is
surjective, then `𝒢` is cohomologically unital. -/
theorem IsUnital.of_comp_of_surjective {𝒢 : AInfinityFunctor 𝒞 𝒟} {ℱ : AInfinityFunctor ℬ 𝒞}
    (hℬ : ℬ.CohomologicallyUnital) (h𝒢ℱ : (𝒢.comp ℱ).IsUnital) (hℱ : ℱ.IsUnital)
    (hsurj : Function.Surjective ℱ.obj) : 𝒢.IsUnital := by
  rw [TauCeti.AInfinityFunctor.isUnital_def]
  intro eC eD heC heD Y
  obtain ⟨X, rfl⟩ := hsurj Y
  obtain ⟨eB, heB⟩ := ℬ.cohomologicallyUnital_iff.mp hℬ
  have hGF_unit : 𝒢.map (ℱ.obj X) (ℱ.obj X) (ℱ.map X X (eB X)) - eD (𝒢.obj (ℱ.obj X)) ∈
      LinearMap.range (𝒟.homDifferential (𝒢.obj (ℱ.obj X)) (𝒢.obj (ℱ.obj X))) := by
    have hGF_raw := ((𝒢.comp ℱ).isUnital_def.mp h𝒢ℱ) heB heD X
    rw [TauCeti.AInfinityFunctor.comp_map_apply] at hGF_raw
    exact hGF_raw
  have hF_unit := 𝒢.map_mem_range_homDifferential ((ℱ.isUnital_def.mp hℱ) heB heC X)
  have hdiff := sub_mem hGF_unit hF_unit
  rwa [map_sub, sub_sub_sub_cancel_left] at hdiff

/-- If `𝒢 ∘ ℱ` is cohomologically unital into a cohomologically unital target `𝒟` and `𝒢` is
quasi-fully faithful, then `ℱ` is cohomologically unital. -/
theorem IsUnital.of_comp_of_isQuasiFullyFaithful {𝒢 : AInfinityFunctor 𝒞 𝒟}
    {ℱ : AInfinityFunctor ℬ 𝒞} (h𝒟 : 𝒟.CohomologicallyUnital) (h𝒢ℱ : (𝒢.comp ℱ).IsUnital)
    (h𝒢 : 𝒢.IsQuasiFullyFaithful) : ℱ.IsUnital := by
  rw [TauCeti.AInfinityFunctor.isUnital_def]
  intro eB eC heB heC X
  obtain ⟨eD, heD⟩ := 𝒟.cohomologicallyUnital_iff.mp h𝒟
  have hGF_unit : 𝒢.map (ℱ.obj X) (ℱ.obj X) (ℱ.map X X (eB X)) - eD (𝒢.obj (ℱ.obj X)) ∈
      LinearMap.range (𝒟.homDifferential (𝒢.obj (ℱ.obj X)) (𝒢.obj (ℱ.obj X))) := by
    have hGF_raw := ((𝒢.comp ℱ).isUnital_def.mp h𝒢ℱ) heB heD X
    rw [TauCeti.AInfinityFunctor.comp_map_apply] at hGF_raw
    exact hGF_raw
  have hG_unit := (𝒢.isUnital_def.mp h𝒢.isUnital) heC heD (ℱ.obj X)
  have hdiff := sub_mem hGF_unit hG_unit
  rw [sub_sub_sub_cancel_right, ← map_sub] at hdiff
  refine h𝒢.mem_range_of_map_mem_range ?_ hdiff
  rw [map_sub, ℱ.homDifferential_map_eq_zero (ℬ.mem_homCyclesZero.mp (heB.cycle X)).2,
    (𝒞.mem_homCyclesZero.mp (heC.cycle (ℱ.obj X))).2, sub_zero]

end FunctorUnitality

section NonUnitalStrictFunctorWitness

/-- Over any nontrivial commutative ring `R`, there exists a strict `A∞` functor between strictly
unital `A∞` categories over `R` that is not cohomologically unital (and hence not strictly
unital). -/
theorem exists_strictFunctor_not_isUnital_nontrivial
    (R : Type w) [CommRing R] [Nontrivial R] :
    ∃ (C : Type) (_ : GradedLinearQuiver.{0, w, w} R C) (𝒞 : AInfinityCategory R C)
      (e : ∀ X : C, homModule (R := R) X X) (he : 𝒞.StrictUnit e)
      (F : AInfinityStrictFunctor 𝒞 𝒞),
        ¬ F.toAInfinityFunctor.IsUnital ∧ ¬ F.toAInfinityFunctor.IsStrictlyUnital he he := by
  let hDG : IsDGAlgebra (trivialGrading R R) (0 : R →ₗ[R] R) := isDGAlgebra_trivialGrading R
  let 𝒜 : AInfinityAlgebra R R := hDG.toIsNonUnitalDGAlgebra.toAInfinityAlgebra
  let 𝒞 := AInfinitySingleObj.aInfinityCategory 𝒜
  let he : 𝒞.StrictUnit (fun _ ↦ (1 : R)) := AInfinitySingleObj.strictUnit 𝒜 hDG.strictUnit_one
  let zHom : AInfinityStrictHom 𝒜 𝒜 :=
    { toLinearMap := 0
      map_mem' := fun _ ↦ zero_mem _
      map_m' := fun n ↦ MultilinearMap.ext fun x ↦ by rcases n with _ | _ | _ | n <;> simp [𝒜] }
  let F : AInfinityStrictFunctor 𝒞 𝒞 := zHom.toStrictFunctor
  refine ⟨AInfinitySingleObj 𝒜, inferInstance, 𝒞, fun _ ↦ (1 : R), he, F, ?_, ?_⟩
  · intro hunital
    obtain ⟨y, hy⟩ := (F.toAInfinityFunctor.isUnital_def.mp hunital)
      he.cohomologicalUnits he.cohomologicalUnits (AInfinitySingleObj.star 𝒜)
    rw [F.toAInfinityFunctor_map, AInfinitySingleObj.homDifferential_aInfinityCategory] at hy
    have hd0 : 𝒜.m 1 ![y] = 0 := by simp [𝒜]
    have h01 : -(1 : R) = 0 := by
      simpa only [F, zHom, AInfinityStrictHom.toStrictFunctor_map, LinearMap.zero_apply, zero_sub,
        hd0] using hy.symm
    exact one_ne_zero (neg_eq_zero.mp h01)
  · intro hsu
    have h := (F.isStrictlyUnital_toAInfinityFunctor_iff he he).mp hsu (AInfinitySingleObj.star 𝒜)
    exact zero_ne_one (by simpa only [F, zHom, AInfinityStrictHom.toStrictFunctor_map,
      LinearMap.zero_apply] using h)

end NonUnitalStrictFunctorWitness

/-! ### Part 2: Homotopy Category Functoriality and Two-Out-Of-Three for Quasi-Equivalences -/

section HomotopyFunctoriality

variable {R : Type w} [CommRing R]
  {B : Type u₀} {C : Type u₁} {D : Type u₂}
  [GradedLinearQuiver.{u₀, v₀, w} R B] [GradedLinearQuiver.{u₁, v₁, w} R C]
  [GradedLinearQuiver.{u₂, v₂, w} R D]
  {𝒜 : AInfinityCategory R B} {ℬ : AInfinityCategory R C} {𝒞 : AInfinityCategory R D}

/-- The identity `A∞` functor induces the identity linear map on degree-zero Hom classes. -/
theorem homClassMap_id (ℬ : AInfinityCategory R C) (X Y : C) :
    (TauCeti.AInfinityFunctor.id ℬ).homClassMap X Y = LinearMap.id := by
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨f, hf, rfl⟩ := ℬ.exists_homClass_eq a
  rw [TauCeti.AInfinityFunctor.homClassMap_homClass]
  change ℬ.homClass ((TauCeti.AInfinityFunctor.id ℬ).map X Y f) _ = ℬ.homClass f hf
  congr 1
  exact TauCeti.AInfinityFunctor.id_map_apply ℬ f

/-- Pointwise evaluation of `homClassMap` for the identity `A∞` functor. -/
@[scoped simp]
theorem homClassMap_id_apply (ℬ : AInfinityCategory R C) {X Y : C}
    (a : ℬ.homCohomologyZero X Y) :
    (TauCeti.AInfinityFunctor.id ℬ).homClassMap X Y a = a :=
  LinearMap.congr_fun (homClassMap_id ℬ X Y) a

/-- Composition of `A∞` functors induces composition of linear maps on degree-zero Hom classes. -/
@[scoped simp]
theorem homClassMap_comp (𝒢 : AInfinityFunctor ℬ 𝒞) (ℱ : AInfinityFunctor 𝒜 ℬ) (X Y : B) :
    (𝒢.comp ℱ).homClassMap X Y = 𝒢.homClassMap (ℱ.obj X) (ℱ.obj Y) ∘ₗ ℱ.homClassMap X Y := by
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨f, hf, rfl⟩ := 𝒜.exists_homClass_eq a
  change (𝒢.comp ℱ).homClassMap X Y (𝒜.homClass f hf) =
    𝒢.homClassMap (ℱ.obj X) (ℱ.obj Y) (ℱ.homClassMap X Y (𝒜.homClass f hf))
  rw [TauCeti.AInfinityFunctor.homClassMap_homClass,
    TauCeti.AInfinityFunctor.homClassMap_homClass,
    TauCeti.AInfinityFunctor.homClassMap_homClass]
  congr 1
  exact 𝒢.comp_map_apply ℱ f

/-- Pointwise evaluation of `homClassMap` for a composite `A∞` functor. -/
theorem homClassMap_comp_apply (𝒢 : AInfinityFunctor ℬ 𝒞) (ℱ : AInfinityFunctor 𝒜 ℬ)
    {X Y : B} (a : 𝒜.homCohomologyZero X Y) :
    (𝒢.comp ℱ).homClassMap X Y a = 𝒢.homClassMap (ℱ.obj X) (ℱ.obj Y) (ℱ.homClassMap X Y a) :=
  LinearMap.congr_fun (homClassMap_comp 𝒢 ℱ X Y) a

/-- The identity `A∞` functor induces the identity linear map on full Hom cohomology modules. -/
theorem homCohomologyMap_id (ℬ : AInfinityCategory R C) (X Y : C) :
    (TauCeti.AInfinityFunctor.id ℬ).homCohomologyMap X Y = LinearMap.id := by
  refine LinearMap.ext fun c ↦ ?_
  induction c using Submodule.Quotient.induction_on with | H z =>
  rw [TauCeti.AInfinityFunctor.homCohomologyMap_mk]
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (TauCeti.AInfinityFunctor.id_map_apply ℬ z.1))

/-- Pointwise evaluation of `homCohomologyMap` for the identity `A∞` functor. -/
@[scoped simp]
theorem homCohomologyMap_id_apply (ℬ : AInfinityCategory R C) {X Y : C}
    (c : (ℬ.homDifferential X Y).homology (ℬ.homDifferential_comp_homDifferential X Y)) :
    (TauCeti.AInfinityFunctor.id ℬ).homCohomologyMap X Y c = c :=
  LinearMap.congr_fun (homCohomologyMap_id ℬ X Y) c

/-- Composition of `A∞` functors induces composition of linear maps on full Hom cohomology
modules. -/
@[scoped simp]
theorem homCohomologyMap_comp (𝒢 : AInfinityFunctor ℬ 𝒞) (ℱ : AInfinityFunctor 𝒜 ℬ) (X Y : B) :
    (𝒢.comp ℱ).homCohomologyMap X Y =
      𝒢.homCohomologyMap (ℱ.obj X) (ℱ.obj Y) ∘ₗ ℱ.homCohomologyMap X Y := by
  refine LinearMap.ext fun c ↦ ?_
  induction c using Submodule.Quotient.induction_on with | H z =>
  change (𝒢.comp ℱ).homCohomologyMap X Y (Submodule.Quotient.mk z) =
    𝒢.homCohomologyMap (ℱ.obj X) (ℱ.obj Y) (ℱ.homCohomologyMap X Y (Submodule.Quotient.mk z))
  rw [TauCeti.AInfinityFunctor.homCohomologyMap_mk,
    TauCeti.AInfinityFunctor.homCohomologyMap_mk,
    TauCeti.AInfinityFunctor.homCohomologyMap_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (𝒢.comp_map_apply ℱ z.1))

/-- Pointwise evaluation of `homCohomologyMap` for a composite `A∞` functor. -/
theorem homCohomologyMap_comp_apply (𝒢 : AInfinityFunctor ℬ 𝒞) (ℱ : AInfinityFunctor 𝒜 ℬ)
    {X Y : B}
    (c : (𝒜.homDifferential X Y).homology (𝒜.homDifferential_comp_homDifferential X Y)) :
    (𝒢.comp ℱ).homCohomologyMap X Y c =
      𝒢.homCohomologyMap (ℱ.obj X) (ℱ.obj Y) (ℱ.homCohomologyMap X Y c) :=
  LinearMap.congr_fun (homCohomologyMap_comp 𝒢 ℱ X Y) c

/-- Induced `R`-linear functors on degree-zero homotopy categories `H⁰(-)` compose strictly. -/
theorem mapHomotopyCategory_comp {𝒢 : AInfinityFunctor ℬ 𝒞} {ℱ : AInfinityFunctor 𝒜 ℬ}
    (h𝒜 : 𝒜.CohomologicallyUnital) (hℬ : ℬ.CohomologicallyUnital) (h𝒞 : 𝒞.CohomologicallyUnital)
    (h𝒢 : 𝒢.IsUnital) (hℱ : ℱ.IsUnital) :
    (𝒢.comp ℱ).mapHomotopyCategory h𝒜 h𝒞 (IsUnital.comp hℬ h𝒢 hℱ) =
      ℱ.mapHomotopyCategory h𝒜 hℬ hℱ ⋙ 𝒢.mapHomotopyCategory hℬ h𝒞 h𝒢 :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ a ↦ heq_of_eq (homClassMap_comp_apply 𝒢 ℱ a)

/-- Canonical natural isomorphism witnessing functoriality of `H⁰(-)` on composite unital `A∞`
functors. -/
noncomputable def mapHomotopyCategoryCompIso {𝒢 : AInfinityFunctor ℬ 𝒞}
    {ℱ : AInfinityFunctor 𝒜 ℬ}
    (h𝒜 : 𝒜.CohomologicallyUnital) (hℬ : ℬ.CohomologicallyUnital) (h𝒞 : 𝒞.CohomologicallyUnital)
    (h𝒢 : 𝒢.IsUnital) (hℱ : ℱ.IsUnital) :
    (𝒢.comp ℱ).mapHomotopyCategory h𝒜 h𝒞 (IsUnital.comp hℬ h𝒢 hℱ) ≅
      ℱ.mapHomotopyCategory h𝒜 hℬ hℱ ⋙ 𝒢.mapHomotopyCategory hℬ h𝒞 h𝒢 :=
  eqToIso (mapHomotopyCategory_comp h𝒜 hℬ h𝒞 h𝒢 hℱ)

/-- The forward component of `mapHomotopyCategoryCompIso` at any object is the identity. -/
@[simp]
theorem mapHomotopyCategoryCompIso_hom_app {𝒢 : AInfinityFunctor ℬ 𝒞}
    {ℱ : AInfinityFunctor 𝒜 ℬ}
    (h𝒜 : 𝒜.CohomologicallyUnital) (hℬ : ℬ.CohomologicallyUnital) (h𝒞 : 𝒞.CohomologicallyUnital)
    (h𝒢 : 𝒢.IsUnital) (hℱ : ℱ.IsUnital) (X : AInfinityHomotopyCategory 𝒜 h𝒜) :
    (mapHomotopyCategoryCompIso h𝒜 hℬ h𝒞 h𝒢 hℱ).hom.app X = 𝟙 _ := by
  rw [mapHomotopyCategoryCompIso, eqToIso.hom, eqToHom_app]
  exact eqToHom_refl _ _

/-- The inverse component of `mapHomotopyCategoryCompIso` at any object is the identity. -/
@[simp]
theorem mapHomotopyCategoryCompIso_inv_app {𝒢 : AInfinityFunctor ℬ 𝒞}
    {ℱ : AInfinityFunctor 𝒜 ℬ}
    (h𝒜 : 𝒜.CohomologicallyUnital) (hℬ : ℬ.CohomologicallyUnital) (h𝒞 : 𝒞.CohomologicallyUnital)
    (h𝒢 : 𝒢.IsUnital) (hℱ : ℱ.IsUnital) (X : AInfinityHomotopyCategory 𝒜 h𝒜) :
    (mapHomotopyCategoryCompIso h𝒜 hℬ h𝒞 h𝒢 hℱ).inv.app X = 𝟙 _ := by
  rw [mapHomotopyCategoryCompIso, eqToIso.inv, eqToHom_app]
  exact eqToHom_refl _ _

/-- Two-out-of-three (left cancellation) for quasi-fully faithful `A∞` functors: if `𝒢 ∘ ℱ` and
`𝒢` are quasi-fully faithful, then `ℱ` is quasi-fully faithful. -/
theorem IsQuasiFullyFaithful.of_comp_left {𝒢 : AInfinityFunctor ℬ 𝒞} {ℱ : AInfinityFunctor 𝒜 ℬ}
    (h𝒢ℱ : (𝒢.comp ℱ).IsQuasiFullyFaithful) (h𝒢 : 𝒢.IsQuasiFullyFaithful) :
    ℱ.IsQuasiFullyFaithful := by
  rw [TauCeti.AInfinityFunctor.isQuasiFullyFaithful_def] at h𝒢ℱ h𝒢 ⊢
  intro X Y
  exact (Function.Bijective.of_comp_iff' (h𝒢 (ℱ.obj X) (ℱ.obj Y)) _).mp
    (by rw [← LinearMap.coe_comp, ← homCohomologyMap_comp]; exact h𝒢ℱ X Y)

/-- Two-out-of-three (right cancellation along surjective object maps) for quasi-fully faithful
`A∞` functors: if `𝒢 ∘ ℱ` and `ℱ` are quasi-fully faithful and `ℱ.obj` is surjective, then `𝒢` is
quasi-fully faithful. -/
theorem IsQuasiFullyFaithful.of_comp_right_of_surjective
    {𝒢 : AInfinityFunctor ℬ 𝒞} {ℱ : AInfinityFunctor 𝒜 ℬ}
    (h𝒢ℱ : (𝒢.comp ℱ).IsQuasiFullyFaithful) (hℱ : ℱ.IsQuasiFullyFaithful)
    (hsurj : Function.Surjective ℱ.obj) : 𝒢.IsQuasiFullyFaithful := by
  rw [TauCeti.AInfinityFunctor.isQuasiFullyFaithful_def] at h𝒢ℱ hℱ ⊢
  intro U V
  obtain ⟨X, rfl⟩ := hsurj U
  obtain ⟨Y, rfl⟩ := hsurj V
  exact (Function.Bijective.of_comp_iff _ (hℱ X Y)).mp
    (by rw [← LinearMap.coe_comp, ← homCohomologyMap_comp]; exact h𝒢ℱ X Y)

/-- Two-out-of-three (left cancellation) for quasi-equivalences: if `𝒢 ∘ ℱ` and `𝒢` are
quasi-equivalences into `𝒞`, then `ℱ` is a quasi-equivalence into `ℬ` (equipped with cohomological
unitality descended along `𝒢`). -/
theorem IsQuasiEquivalence.of_comp_left {𝒢 : AInfinityFunctor ℬ 𝒞} {ℱ : AInfinityFunctor 𝒜 ℬ}
    {h𝒞 : 𝒞.CohomologicallyUnital}
    (h𝒢ℱ : (𝒢.comp ℱ).IsQuasiEquivalence h𝒞) (h𝒢 : 𝒢.IsQuasiEquivalence h𝒞) :
    ℱ.IsQuasiEquivalence h𝒢.cohomologicallyUnital := by
  have hℬ : ℬ.CohomologicallyUnital := h𝒢.cohomologicallyUnital
  have hℱ_qff := IsQuasiFullyFaithful.of_comp_left
    h𝒢ℱ.isQuasiFullyFaithful h𝒢.isQuasiFullyFaithful
  refine TauCeti.AInfinityFunctor.isQuasiEquivalence_iff.mpr ⟨hℱ_qff, fun Y ↦ ?_⟩
  obtain ⟨X, ⟨eC⟩⟩ := h𝒢ℱ.exists_iso (𝒢.obj Y)
  let G0 := 𝒢.mapHomotopyCategory hℬ h𝒞 h𝒢.isQuasiFullyFaithful.isUnital
  have : G0.Full := h𝒢.isQuasiFullyFaithful.full_mapHomotopyCategory hℬ h𝒞
  have : G0.Faithful := h𝒢.isQuasiFullyFaithful.faithful_mapHomotopyCategory hℬ h𝒞
  exact ⟨X, ⟨G0.preimageIso eC⟩⟩

private theorem comp_assoc_sub_mem_range_of_cycles
    {W X Y Z : C} {h : homModule (R := R) Y Z} {g : homModule (R := R) X Y}
    {f : homModule (R := R) W X}
    (hh : ℬ.homDifferential Y Z h = 0) (hg : ℬ.homDifferential X Y g = 0)
    (hf : ℬ.homDifferential W X f = 0) :
    ℬ.comp W X Z (ℬ.comp X Y Z h g) f - ℬ.comp W Y Z h (ℬ.comp W X Y g f) ∈
      LinearMap.range (ℬ.homDifferential W Z) := by
  have hassoc := ℬ.toAInfinityAlgebra.cohomologyMul_assoc
    (ℬ.toAInfinityAlgebra.cohomologyClass (ℬ.homInclusion_mem_cycles hh))
    (ℬ.toAInfinityAlgebra.cohomologyClass (ℬ.homInclusion_mem_cycles hg))
    (ℬ.toAInfinityAlgebra.cohomologyClass (ℬ.homInclusion_mem_cycles hf))
  simp only [AInfinityAlgebra.cohomologyMul_cohomologyClass,
    AInfinityAlgebra.cohomologyClass_eq_iff] at hassoc
  simpa only [← ℬ.homInclusion_mem_boundaries_iff, map_sub, ℬ.homInclusion_comp] using hassoc

private noncomputable def homCohomologyConj {X Y U V : C}
    (u' : homModule (R := R) Y V) (v : homModule (R := R) U X)
    (hu' : ℬ.homDifferential Y V u' = 0) (hv : ℬ.homDifferential U X v = 0) :
    (ℬ.homDifferential X Y).homology (ℬ.homDifferential_comp_homDifferential X Y) →ₗ[R]
      (ℬ.homDifferential U V).homology (ℬ.homDifferential_comp_homDifferential U V) :=
  let φ : homModule (R := R) X Y →ₗ[R] homModule (R := R) U V :=
    ℬ.comp U Y V u' ∘ₗ (ℬ.comp U X Y).flip v
  Submodule.mapQ (ℬ.homDifferential X Y).boundariesInKer (ℬ.homDifferential U V).boundariesInKer
    (φ.restrict fun g hg ↦ by
      rw [LinearMap.mem_ker] at hg ⊢
      exact ℬ.homDifferential_comp_eq_zero hu' (ℬ.homDifferential_comp_eq_zero hg hv))
    (by
      rintro ⟨g, _⟩ hgb
      rw [LinearMap.mem_boundariesInKer] at hgb
      rw [Submodule.mem_comap, LinearMap.mem_boundariesInKer]
      exact ℬ.comp_mem_range_homDifferential_of_right hu'
        (ℬ.comp_mem_range_homDifferential_of_left hgb hv))

private theorem homCohomologyConj_mk {X Y U V : C}
    (u' : homModule (R := R) Y V) (v : homModule (R := R) U X)
    (hu' : ℬ.homDifferential Y V u' = 0) (hv : ℬ.homDifferential U X v = 0)
    (g : LinearMap.ker (ℬ.homDifferential X Y)) :
    homCohomologyConj (ℬ := ℬ) u' v hu' hv (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk ⟨ℬ.comp U Y V u' (ℬ.comp U X Y g.1 v),
        ℬ.homDifferential_comp_eq_zero hu' (ℬ.homDifferential_comp_eq_zero g.2 hv)⟩ :=
  rfl

private theorem homCohomologyConj_cancel
    {eB : ∀ W : C, homModule (R := R) W W} (heB : ℬ.CohomologicalUnits eB)
    {M₁ M₂ N₁ N₂ : C}
    (r₁ : homModule (R := R) M₂ N₂) (s₁ : homModule (R := R) N₁ M₁)
    (r₂ : homModule (R := R) N₂ M₂) (s₂ : homModule (R := R) M₁ N₁)
    (hr₁ : ℬ.homDifferential M₂ N₂ r₁ = 0) (hs₁ : ℬ.homDifferential N₁ M₁ s₁ = 0)
    (hr₂ : ℬ.homDifferential N₂ M₂ r₂ = 0) (hs₂ : ℬ.homDifferential M₁ N₁ s₂ = 0)
    (hr : ℬ.comp M₂ N₂ M₂ r₂ r₁ - eB M₂ ∈ LinearMap.range (ℬ.homDifferential M₂ M₂))
    (hs : ℬ.comp M₁ N₁ M₁ s₁ s₂ - eB M₁ ∈ LinearMap.range (ℬ.homDifferential M₁ M₁))
    (c : (ℬ.homDifferential M₁ M₂).homology (ℬ.homDifferential_comp_homDifferential M₁ M₂)) :
    homCohomologyConj (ℬ := ℬ) r₂ s₂ hr₂ hs₂
      (homCohomologyConj (ℬ := ℬ) r₁ s₁ hr₁ hs₁ c) = c := by
  induction c using Submodule.Quotient.induction_on with | H g =>
  rw [homCohomologyConj_mk, homCohomologyConj_mk, Submodule.Quotient.eq,
    LinearMap.mem_boundariesInKer]
  have hgs₁ := ℬ.homDifferential_comp_eq_zero g.2 hs₁
  have hs₁s₂ := ℬ.homDifferential_comp_eq_zero hs₁ hs₂
  have hgs₁s₂ := ℬ.homDifferential_comp_eq_zero g.2 hs₁s₂
  -- Step 1: reassociate nested binary compositions modulo coboundaries.
  have hassoc₁ := ℬ.comp_mem_range_homDifferential_of_right hr₂
    (comp_assoc_sub_mem_range_of_cycles (ℬ := ℬ) hr₁ hgs₁ hs₂)
  rw [map_sub] at hassoc₁
  have hassoc₂_inner := ℬ.comp_mem_range_homDifferential_of_right hr₁
    (comp_assoc_sub_mem_range_of_cycles (ℬ := ℬ) g.2 hs₁ hs₂)
  rw [map_sub] at hassoc₂_inner
  have hassoc₂ := ℬ.comp_mem_range_homDifferential_of_right hr₂ hassoc₂_inner
  rw [map_sub] at hassoc₂
  have hassoc₃ := neg_mem (comp_assoc_sub_mem_range_of_cycles (ℬ := ℬ) hr₂ hr₁ hgs₁s₂)
  rw [neg_sub] at hassoc₃
  -- Step 2: cancel the inverse pairs `r₂ ∘ r₁ ~ eB` and `s₁ ∘ s₂ ~ eB`.
  have hleftUnit_r := ℬ.comp_mem_range_homDifferential_of_left hr hgs₁s₂
  rw [LinearMap.map_sub₂] at hleftUnit_r
  have hleftUnit_B := heB.left_unit M₁ M₂ _ hgs₁s₂
  have hrightUnit_s := ℬ.comp_mem_range_homDifferential_of_right g.2 hs
  rw [map_sub] at hrightUnit_s
  have hrightUnit_B := heB.right_unit M₁ M₂ g.1 g.2
  have hsum := add_mem
    (add_mem (add_mem (add_mem (add_mem (add_mem hassoc₁ hassoc₂) hassoc₃) hleftUnit_r)
      hleftUnit_B) hrightUnit_s) hrightUnit_B
  change ℬ.comp M₁ N₂ M₂ r₂ (ℬ.comp M₁ N₁ N₂ (ℬ.comp N₁ M₂ N₂ r₁ (ℬ.comp N₁ M₁ M₂ g.1 s₁)) s₂) -
    g.1 ∈ LinearMap.range (ℬ.homDifferential M₁ M₂)
  convert hsum using 1
  abel

private theorem homCohomologyConj_bijective
    {eB : ∀ W : C, homModule (R := R) W W} (heB : ℬ.CohomologicalUnits eB)
    {A₁ A₂ B₁ B₂ : C}
    (p₁ : homModule (R := R) A₂ B₂) (q₁ : homModule (R := R) B₁ A₁)
    (p₂ : homModule (R := R) B₂ A₂) (q₂ : homModule (R := R) A₁ B₁)
    (hp₁ : ℬ.homDifferential A₂ B₂ p₁ = 0) (hq₁ : ℬ.homDifferential B₁ A₁ q₁ = 0)
    (hp₂ : ℬ.homDifferential B₂ A₂ p₂ = 0) (hq₂ : ℬ.homDifferential A₁ B₁ q₂ = 0)
    (hp₂p₁ : ℬ.comp A₂ B₂ A₂ p₂ p₁ - eB A₂ ∈ LinearMap.range (ℬ.homDifferential A₂ A₂))
    (hp₁p₂ : ℬ.comp B₂ A₂ B₂ p₁ p₂ - eB B₂ ∈ LinearMap.range (ℬ.homDifferential B₂ B₂))
    (hq₁q₂ : ℬ.comp A₁ B₁ A₁ q₁ q₂ - eB A₁ ∈ LinearMap.range (ℬ.homDifferential A₁ A₁))
    (hq₂q₁ : ℬ.comp B₁ A₁ B₁ q₂ q₁ - eB B₁ ∈ LinearMap.range (ℬ.homDifferential B₁ B₁)) :
    Function.Bijective (homCohomologyConj (ℬ := ℬ) p₁ q₁ hp₁ hq₁) :=
  Function.bijective_iff_has_inverse.mpr ⟨homCohomologyConj (ℬ := ℬ) p₂ q₂ hp₂ hq₂,
    homCohomologyConj_cancel heB p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ hp₂p₁ hq₁q₂,
    homCohomologyConj_cancel heB p₂ q₂ p₁ q₁ hp₂ hq₂ hp₁ hq₁ hp₁p₂ hq₂q₁⟩

private theorem exists_homotopyIso_reps
    {ℱ : AInfinityFunctor 𝒜 ℬ} (hℬ : ℬ.CohomologicallyUnital)
    (hℱ : ℱ.IsQuasiEquivalence hℬ) {eB : ∀ W : C, homModule (R := R) W W}
    (heB : ℬ.CohomologicalUnits eB) (W : C) :
    ∃ (X : B) (u : homModule (R := R) (ℱ.obj X) W) (v : homModule (R := R) W (ℱ.obj X)),
      ℬ.homDifferential (ℱ.obj X) W u = 0 ∧ ℬ.homDifferential W (ℱ.obj X) v = 0 ∧
      ℬ.comp (ℱ.obj X) W (ℱ.obj X) v u - eB (ℱ.obj X) ∈
        LinearMap.range (ℬ.homDifferential (ℱ.obj X) (ℱ.obj X)) ∧
      ℬ.comp W (ℱ.obj X) W u v - eB W ∈ LinearMap.range (ℬ.homDifferential W W) := by
  obtain ⟨X, ⟨iW⟩⟩ := hℱ.exists_iso W
  obtain ⟨u, hu, hu_eq⟩ := ℬ.exists_homClass_eq iW.hom
  obtain ⟨v, hv, hv_eq⟩ := ℬ.exists_homClass_eq iW.inv
  have hcomp_id : ∀ {P Q : C} {a : homModule (R := R) P Q} {b : homModule (R := R) Q P}
      (ha : a ∈ ℬ.homCyclesZero P Q) (hb : b ∈ ℬ.homCyclesZero Q P),
      ℬ.homClass a ha ≫ ℬ.homClass b hb = 𝟙 (AInfinityHomotopyCategory.of (h𝒞 := hℬ) P) →
        ℬ.comp P Q P b a - eB P ∈ LinearMap.range (ℬ.homDifferential P P) := fun ha hb hid ↦ by
    rwa [AInfinityHomotopyCategory.comp_def, AInfinityCategory.homCohomologyComp_homClass,
      AInfinityHomotopyCategory.id_eq_homClass heB,
      AInfinityCategory.homClass_eq_iff_sub_mem_range] at hid
  refine ⟨X, u, v, (ℬ.mem_homCyclesZero.mp hu).2, (ℬ.mem_homCyclesZero.mp hv).2,
    hcomp_id hu hv (hu_eq.symm ▸ hv_eq.symm ▸ iW.hom_inv_id),
    hcomp_id hv hu (hv_eq.symm ▸ hu_eq.symm ▸ iW.inv_hom_id)⟩

private theorem map_comp_sub_unit_mem_range
    {𝒢 : AInfinityFunctor ℬ 𝒞} (h𝒢_unit : 𝒢.IsUnital)
    {eB : ∀ W : C, homModule (R := R) W W} (heB : ℬ.CohomologicalUnits eB)
    {eC : ∀ Z : D, homModule (R := R) Z Z} (heC : 𝒞.CohomologicalUnits eC)
    {P Q : C} {a : homModule (R := R) P Q} {b : homModule (R := R) Q P}
    (ha : ℬ.homDifferential P Q a = 0) (hb : ℬ.homDifferential Q P b = 0)
    (hab : ℬ.comp P Q P b a - eB P ∈ LinearMap.range (ℬ.homDifferential P P)) :
    𝒞.comp (𝒢.obj P) (𝒢.obj Q) (𝒢.obj P) (𝒢.map Q P b) (𝒢.map P Q a) - eC (𝒢.obj P) ∈
      LinearMap.range (𝒞.homDifferential (𝒢.obj P) (𝒢.obj P)) := by
  have hcomp_err := neg_mem (𝒢.map_comp_sub_comp_mem_range hb ha)
  rw [neg_sub] at hcomp_err
  have hmap_rel := 𝒢.map_mem_range_homDifferential hab
  rw [map_sub] at hmap_rel
  have hsum := add_mem (add_mem hcomp_err hmap_rel) ((𝒢.isUnital_def.mp h𝒢_unit) heB heC P)
  convert hsum using 1
  abel

private theorem homCohomologyMap_comp_homCohomologyConj
    {𝒢 : AInfinityFunctor ℬ 𝒞} {X X' U V : C}
    (u' : homModule (R := R) X' V) (v : homModule (R := R) U X)
    (hu' : ℬ.homDifferential X' V u' = 0) (hv : ℬ.homDifferential U X v = 0) :
    (𝒢.homCohomologyMap U V ∘ homCohomologyConj (ℬ := ℬ) u' v hu' hv) =
      (homCohomologyConj (ℬ := 𝒞) (𝒢.map X' V u') (𝒢.map U X v)
        (𝒢.homDifferential_map_eq_zero hu') (𝒢.homDifferential_map_eq_zero hv) ∘
        𝒢.homCohomologyMap X X') := by
  refine funext fun c ↦ ?_
  induction c using Submodule.Quotient.induction_on with | H g =>
  rw [Function.comp_apply, Function.comp_apply, homCohomologyConj_mk,
    TauCeti.AInfinityFunctor.homCohomologyMap_mk,
    TauCeti.AInfinityFunctor.homCohomologyMap_mk, homCohomologyConj_mk,
    Submodule.Quotient.eq, LinearMap.mem_boundariesInKer]
  have hcomp_outer := 𝒢.map_comp_sub_comp_mem_range hu' (ℬ.homDifferential_comp_eq_zero g.2 hv)
  have hcomp_inner := 𝒞.comp_mem_range_homDifferential_of_right (𝒢.homDifferential_map_eq_zero hu')
    (𝒢.map_comp_sub_comp_mem_range g.2 hv)
  rw [map_sub] at hcomp_inner
  have hsum := add_mem hcomp_outer hcomp_inner
  change 𝒢.map U V (ℬ.comp U X' V u' (ℬ.comp U X X' g.1 v)) -
    𝒞.comp (𝒢.obj U) (𝒢.obj X') (𝒢.obj V) (𝒢.map X' V u')
      (𝒞.comp (𝒢.obj U) (𝒢.obj X) (𝒢.obj X') (𝒢.map X X' g.1) (𝒢.map U X v)) ∈
    LinearMap.range (𝒞.homDifferential (𝒢.obj U) (𝒢.obj V))
  convert hsum using 1
  abel

/-- Two-out-of-three (right cancellation) for quasi-equivalences: if `ℬ` and `𝒞` are
cohomologically unital, `𝒢` is cohomologically unital, and both `ℱ` and `𝒢 ∘ ℱ` are
quasi-equivalences, then `𝒢` is a quasi-equivalence. -/
theorem IsQuasiEquivalence.of_comp_right {𝒢 : AInfinityFunctor ℬ 𝒞} {ℱ : AInfinityFunctor 𝒜 ℬ}
    (hℬ : ℬ.CohomologicallyUnital) {h𝒞 : 𝒞.CohomologicallyUnital}
    (h𝒢_unit : 𝒢.IsUnital) (hℱ : ℱ.IsQuasiEquivalence hℬ)
    (h𝒢ℱ : (𝒢.comp ℱ).IsQuasiEquivalence h𝒞) :
    𝒢.IsQuasiEquivalence h𝒞 := by
  refine TauCeti.AInfinityFunctor.isQuasiEquivalence_iff.mpr ⟨?_, fun Z ↦ ?_⟩
  · -- Step 1: pick homotopy-isomorphism representatives `(u, v)` and `(u', v')` for `U, V`.
    rw [TauCeti.AInfinityFunctor.isQuasiFullyFaithful_def]
    intro U V
    obtain ⟨eB, heB⟩ := ℬ.cohomologicallyUnital_iff.mp hℬ
    obtain ⟨eC, heC⟩ := 𝒞.cohomologicallyUnital_iff.mp h𝒞
    obtain ⟨X, u, v, hu_d, hv_d, hvu_B, huv_B⟩ := exists_homotopyIso_reps hℬ hℱ heB U
    obtain ⟨X', u', v', hu'_d, hv'_d, hv'u'_B, hu'v'_B⟩ := exists_homotopyIso_reps hℬ hℱ heB V
    -- Step 2: conjugation by `(u', v)` and its `𝒢`-image are bijective on Hom cohomology.
    have hbij_B := homCohomologyConj_bijective heB u' v v' u hu'_d hv_d hv'_d hu_d
      hv'u'_B hu'v'_B hvu_B huv_B
    have hbij_C := homCohomologyConj_bijective heC
      (𝒢.map (ℱ.obj X') V u') (𝒢.map U (ℱ.obj X) v)
      (𝒢.map V (ℱ.obj X') v') (𝒢.map (ℱ.obj X) U u)
      (𝒢.homDifferential_map_eq_zero hu'_d) (𝒢.homDifferential_map_eq_zero hv_d)
      (𝒢.homDifferential_map_eq_zero hv'_d) (𝒢.homDifferential_map_eq_zero hu_d)
      (map_comp_sub_unit_mem_range h𝒢_unit heB heC hu'_d hv'_d hv'u'_B)
      (map_comp_sub_unit_mem_range h𝒢_unit heB heC hv'_d hu'_d hu'v'_B)
      (map_comp_sub_unit_mem_range h𝒢_unit heB heC hu_d hv_d hvu_B)
      (map_comp_sub_unit_mem_range h𝒢_unit heB heC hv_d hu_d huv_B)
    -- Step 3: deduce bijectivity on `𝒢.homCohomologyMap U V` via intertwining with `(ℱ X, ℱ X')`.
    have hbij_FX : Function.Bijective (𝒢.homCohomologyMap (ℱ.obj X) (ℱ.obj X')) :=
      (Function.Bijective.of_comp_iff _
        ((TauCeti.AInfinityFunctor.isQuasiFullyFaithful_def _).mp
          hℱ.isQuasiFullyFaithful X X')).mp
        (by
          rw [← LinearMap.coe_comp, ← homCohomologyMap_comp]
          exact (TauCeti.AInfinityFunctor.isQuasiFullyFaithful_def _).mp
            h𝒢ℱ.isQuasiFullyFaithful X X')
    refine (Function.Bijective.of_comp_iff _ hbij_B).mp ?_
    rw [homCohomologyMap_comp_homCohomologyConj]
    exact hbij_C.comp hbij_FX
  · obtain ⟨X, ⟨e⟩⟩ := h𝒢ℱ.exists_iso Z
    exact ⟨ℱ.obj X, ⟨e⟩⟩

end HomotopyFunctoriality

end PaperLib.CategoryTheory.AInfinityFunctor
