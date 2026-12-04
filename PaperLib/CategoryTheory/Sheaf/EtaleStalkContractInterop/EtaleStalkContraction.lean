/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Descent.Contraction
public import PaperLib.AlgebraicGeometry.Sites.SmallFunctoriality
public import TauCeti.AlgebraicGeometry.Sites.Etale.ModuleSheaf

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical
import TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed

/-!
# Étale Module-Sheaf Stalks, Structure-Sheaf Units, and Contraction Descent

This module (in `namespace PaperLib.CategoryTheory.Sheaf`) bridges geometric stalks of étale
sheaves of `Λ`-modules (`TauCeti.AlgebraicGeometry.Scheme.etaleStalk`,
`TauCeti.AlgebraicGeometry.Scheme.etaleStalkCompForgetIso`) with scheme contraction morphisms
(`AlgebraicGeometry.Scheme.Hom.IsContraction`) and small étale direct and inverse image functors
(`AlgebraicGeometry.Scheme.Hom.smallEtalePushforward`,
`AlgebraicGeometry.Scheme.Hom.smallEtalePullback`). All results are proved unconditionally under
standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.Sheaf.smallEtaleStructureModuleSheafOver`: the small étale structure
  sheaf `𝒪_{S_ét}` viewed as a sheaf of `Λ`-modules via `α : CommRingCat.of Λ ⟶ Γ(S, ⊤)`.
- `PaperLib.CategoryTheory.Sheaf.smallEtaleStructureModuleSheafOverObjAddEquiv`: sectionwise
  additive identification of `smallEtaleStructureModuleSheafOver α` with `Γ(U.left, ⊤)`.
- `PaperLib.CategoryTheory.Sheaf.smallEtaleStructureModuleUnit`: the canonical `Λ`-module
  structure-sheaf unit `𝒪_{Y_ét} ⟶ f_{*,ét} 𝒪_{X_ét}` induced by `f : X ⟶ Y`.
- `PaperLib.CategoryTheory.Sheaf.isLimitKernelForkSmallEtalePushforwardModuleCat`: kernel-fork
  limit preservation for `f.smallEtalePushforward (ModuleCat.{u} Λ)`.
- `PaperLib.CategoryTheory.Sheaf.algClosedSpecEtaleStalkIsoGamma`,
  `PaperLib.CategoryTheory.Sheaf.algClosedSpecEtaleStalkConstantSheafIso`,
  `PaperLib.CategoryTheory.Sheaf.algClosedSpecEtaleStalkStructureModuleIso`: canonical stalk
  identifications over `Spec (.of Ω)` for an algebraically closed field `Ω`.

## Main results

- **Conservative étale stalk criteria**:
  `PaperLib.CategoryTheory.Sheaf.etaleStalk_isIso_iff_forall`,
  `PaperLib.CategoryTheory.Sheaf.etaleStalk_isIso_iff_cover`,
  `PaperLib.CategoryTheory.Sheaf.etaleStalk_mono_iff_forall`,
  `PaperLib.CategoryTheory.Sheaf.etaleStalk_epi_iff_forall`,
  `PaperLib.CategoryTheory.Sheaf.etaleStalk_isIso_iff_bijective_forget`,
  `PaperLib.CategoryTheory.Sheaf.isIso_iff_forall_bijective_forget_etaleStalk`.
- **Contraction structure-sheaf unit criteria**:
  `PaperLib.CategoryTheory.Sheaf.isIso_smallEtaleStructureModuleUnit_iff`,
  `PaperLib.CategoryTheory.Sheaf.isContraction_baseChange_etale`,
  `PaperLib.CategoryTheory.Sheaf.isIso_smallEtaleStructureModuleUnit_of_isContraction`,
  `PaperLib.CategoryTheory.Sheaf.contraction_pushforward_etaleStalk_unit`,
  `PaperLib.CategoryTheory.Sheaf.bijective_forget_contraction_pushforward_etaleStalk_unit`,
  `PaperLib.CategoryTheory.Sheaf.isContraction_iff_forall_isIso_etaleStalk_structureModuleUnit`,
  `PaperLib.CategoryTheory.Sheaf.tfae_isContraction_structureModuleUnit`.
- **Exactness preservation across pullbacks and pushforwards**:
  `PaperLib.CategoryTheory.Sheaf.preservesFiniteLimits_smallEtalePullback_moduleCat`,
  `PaperLib.CategoryTheory.Sheaf.preservesFiniteColimits_smallEtalePullback_moduleCat`,
  `PaperLib.CategoryTheory.Sheaf.additive_smallEtalePullback_moduleCat`,
  `PaperLib.CategoryTheory.Sheaf.shortExact_map_smallEtalePullback_moduleCat`,
  `PaperLib.CategoryTheory.Sheaf.shortExact_map_smallEtalePullback_iff_forall_etaleStalk`,
  `PaperLib.CategoryTheory.Sheaf.shortExact_iff_forall_etaleStalk_comp_of_surjective`,
  `PaperLib.CategoryTheory.Sheaf.etaleStalk_shortExact_pullback_iff`,
  `PaperLib.CategoryTheory.Sheaf.tfae_shortExact_contraction_pullback_etaleStalk`,
  `PaperLib.CategoryTheory.Sheaf.preservesFiniteLimits_smallEtalePushforward_moduleCat`,
  `PaperLib.CategoryTheory.Sheaf.additive_smallEtalePushforward_moduleCat`,
  `PaperLib.CategoryTheory.Sheaf.mono_map_smallEtalePushforward_moduleCat`,
  `PaperLib.CategoryTheory.Sheaf.exact_map_smallEtalePushforward_moduleCat`,
  `PaperLib.CategoryTheory.Sheaf.shortExact_map_smallEtalePushforward_iff_forall_etaleStalk`,
  `PaperLib.CategoryTheory.Sheaf.shortExact_map_smallEtalePushforward_of_splitting`,
  `PaperLib.CategoryTheory.Sheaf.shortExact_iff_shortExact_pushforward_pullback_of_isIso_unit`,
  `PaperLib.CategoryTheory.Sheaf.shortExact_map_smallEtalePushforward_pullback_of_isIso_unit`.
- **Non-contraction counterexamples**:
  `PaperLib.CategoryTheory.Sheaf.not_isIso_smallEtaleStructureModuleUnit_affineLine_rat`,
  `PaperLib.CategoryTheory.Sheaf.not_isIso_smallEtaleStructureModuleUnit_coprodFold_rat`.

## References

* [M. Artin, A. Grothendieck, and J.-L. Verdier, *Séminaire de géométrie algébrique du Bois-Marie
  1963–1964: Théorie des topos et cohomologie étale des schémas (SGA 4), Tome 1*][sga-4-tome-1]
  (1972), Lecture Notes in Mathematics 269, Exposés II–IV, doi:10.1007/bfb0081551, Zbl 0234.00007.
* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52, xvi+496,
  Ch. II, §§2–4, ISBN 0-387-90244-9, MR463157.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Chapters 8, 13, and 17–18, doi:10.1007/3-540-27950-4.
-/

public section

universe u

open CategoryTheory Limits ZeroObject MonoidalCategory Opposite AlgebraicGeometry Scheme
open AlgebraicGeometry.Scheme.Hom TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme

namespace PaperLib.CategoryTheory.Sheaf

/-! ### 1. Conservative Étale Stalk Criteria and Forgetful-Functor Transport -/

section ConservativeStalks

variable {S : Scheme.{u}} {Λ : Type u} [Ring Λ]

/-- A morphism of étale sheaves of `Λ`-modules on `S` is an isomorphism if and only if it induces
isomorphisms on stalks at all geometric points of `S`. -/
theorem etaleStalk_isIso_iff_forall
    {F G : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)} (φ : F ⟶ G) :
    IsIso φ ↔
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
        IsIso ((etaleStalk Λ s).map φ) :=
  ⟨fun _ _ _ _ s ↦ Functor.map_isIso (etaleStalk Λ s) φ, isIso_of_forall_isIso_etaleStalk φ⟩

/-- A morphism of étale sheaves of `Λ`-modules on `S` is an isomorphism if and only if it induces
isomorphisms on stalks at a family of geometric points whose images cover `S`. -/
theorem etaleStalk_isIso_iff_cover {ι : Type*} {Ω : ι → Type u}
    [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)] (s : ∀ i, Spec (.of (Ω i)) ⟶ S)
    (hs : ⋃ i, Set.range (s i) = .univ)
    {F G : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)} (φ : F ⟶ G) :
    IsIso φ ↔ ∀ i, IsIso ((etaleStalk Λ (s i)).map φ) :=
  (jointlyReflectIsomorphisms_etaleStalk (Λ := Λ) s hs).isIso_iff φ

/-- A morphism of étale sheaves of `Λ`-modules on `S` is a monomorphism if and only if it induces
monomorphisms on stalks at all geometric points of `S`. -/
theorem etaleStalk_mono_iff_forall
    {F G : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)} (φ : F ⟶ G) :
    Mono φ ↔
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
        Mono ((etaleStalk Λ s).map φ) := by
  let T : ShortComplex (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    ShortComplex.mk (0 : (0 : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) ⟶ F) φ
      Limits.zero_comp
  have hL : Mono φ ↔ T.Exact := (ShortComplex.exact_iff_mono (S := T) rfl).symm
  have hR : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
      Mono ((etaleStalk Λ s).map φ) ↔ (T.map (etaleStalk Λ s)).Exact := fun Ω _ _ s ↦ by
    have h0 : (T.map (etaleStalk Λ s)).f = 0 := by
      change (etaleStalk Λ s).map
        (0 : (0 : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) ⟶ F) = 0
      exact Functor.map_zero _ _ _
    exact (ShortComplex.exact_iff_mono (S := T.map (etaleStalk Λ s)) h0).symm
  rw [hL, T.exact_iff_forall_exact_map_etaleStalk]
  exact forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun s ↦ (hR Ω s).symm

/-- A morphism of étale sheaves of `Λ`-modules on `S` is an epimorphism if and only if it induces
epimorphisms on stalks at all geometric points of `S`. -/
theorem etaleStalk_epi_iff_forall
    {F G : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)} (φ : F ⟶ G) :
    Epi φ ↔
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
        Epi ((etaleStalk Λ s).map φ) := by
  let T : ShortComplex (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    ShortComplex.mk φ (0 : G ⟶ (0 : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)))
      Limits.comp_zero
  have hL : Epi φ ↔ T.Exact := (ShortComplex.exact_iff_epi (S := T) rfl).symm
  have hR : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
      Epi ((etaleStalk Λ s).map φ) ↔ (T.map (etaleStalk Λ s)).Exact := fun Ω _ _ s ↦ by
    have h0 : (T.map (etaleStalk Λ s)).g = 0 := by
      change (etaleStalk Λ s).map
        (0 : G ⟶ (0 : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))) = 0
      exact Functor.map_zero _ _ _
    exact (ShortComplex.exact_iff_epi (S := T.map (etaleStalk Λ s)) h0).symm
  rw [hL, T.exact_iff_forall_exact_map_etaleStalk]
  exact forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun s ↦ (hR Ω s).symm

/-- A stalk map `(etaleStalk Λ s).map φ` is an isomorphism of `Λ`-modules if and only if the
corresponding stalk map on underlying sheaves of sets is bijective. -/
theorem etaleStalk_isIso_iff_bijective_forget
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    {F G : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)} (φ : F ⟶ G) :
    IsIso ((etaleStalk Λ s).map φ) ↔
      Function.Bijective
        (((pointSmallEtale s).sheafFiber (A := Type u)).map
          ((sheafCompose S.smallEtaleTopology
            (CategoryTheory.forget (ModuleCat.{u} Λ))).map φ)) := by
  let e := etaleStalkCompForgetIso (S := S) Λ s
  have hnat : (CategoryTheory.forget (ModuleCat.{u} Λ)).map ((etaleStalk Λ s).map φ) ≫
      e.hom.app G =
      e.hom.app F ≫
        ((pointSmallEtale s).sheafFiber (A := Type u)).map
          ((sheafCompose S.smallEtaleTopology
            (CategoryTheory.forget (ModuleCat.{u} Λ))).map φ) :=
    e.hom.naturality φ
  rw [← isIso_iff_bijective]
  constructor
  · intro h
    have hf : IsIso ((CategoryTheory.forget (ModuleCat.{u} Λ)).map ((etaleStalk Λ s).map φ)) :=
      Functor.map_isIso _ _
    have hcomp : IsIso ((CategoryTheory.forget (ModuleCat.{u} Λ)).map ((etaleStalk Λ s).map φ) ≫
        e.hom.app G) := inferInstance
    rw [hnat] at hcomp
    exact IsIso.of_isIso_comp_left (e.hom.app F) _
  · intro h
    have hcomp : IsIso (e.hom.app F ≫
        ((pointSmallEtale s).sheafFiber (A := Type u)).map
          ((sheafCompose S.smallEtaleTopology
            (CategoryTheory.forget (ModuleCat.{u} Λ))).map φ)) :=
      inferInstance
    rw [← hnat] at hcomp
    have hf : IsIso ((CategoryTheory.forget (ModuleCat.{u} Λ)).map ((etaleStalk Λ s).map φ)) :=
      IsIso.of_isIso_comp_right _ (e.hom.app G)
    exact isIso_of_reflects_iso ((etaleStalk Λ s).map φ) (CategoryTheory.forget (ModuleCat.{u} Λ))

/-- Global conservativity via underlying set stalks: a morphism of étale sheaves of `Λ`-modules is
an isomorphism if and only if it is bijective on underlying set stalks at all geometric points. -/
theorem isIso_iff_forall_bijective_forget_etaleStalk
    {F G : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)} (φ : F ⟶ G) :
    IsIso φ ↔
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
        Function.Bijective
          (((pointSmallEtale s).sheafFiber (A := Type u)).map
            ((sheafCompose S.smallEtaleTopology
              (CategoryTheory.forget (ModuleCat.{u} Λ))).map φ)) := by
  rw [etaleStalk_isIso_iff_forall]
  exact forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun s ↦ etaleStalk_isIso_iff_bijective_forget s φ

end ConservativeStalks

/-! ### 2. Étale Structure-Sheaf Module Bundle and Contraction Unit Criteria -/

section StructureModuleSheaf

variable {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]

/-- Ring homomorphism `Λ →+* Γ(U.left, ⊤)` obtained from `α : CommRingCat.of Λ ⟶ Γ(S, ⊤)`
and `U.hom : U.left ⟶ S`. -/
private noncomputable def etaleSectionRingHom (α : CommRingCat.of Λ ⟶ Γ(S, ⊤)) (U : S.Etale) :
    Λ →+* Γ(((Scheme.Etale.forget S).obj U).left, ⊤) :=
  (α ≫ ((Scheme.Etale.forget S).obj U).hom.appTop).hom

/-- The `Λ`-module object on `Γ(U.left, ⊤)` induced by `α : Λ ⟶ Γ(S, ⊤)` and `U.hom.appTop`. -/
private noncomputable def etaleSectionModuleObj (α : CommRingCat.of Λ ⟶ Γ(S, ⊤)) (U : S.Etale) :
    ModuleCat.{u} Λ :=
  @ModuleCat.of Λ _ Γ(((Scheme.Etale.forget S).obj U).left, ⊤) _
    (Module.compHom Γ(((Scheme.Etale.forget S).obj U).left, ⊤) (etaleSectionRingHom α U))

/-- The `Λ`-linear restriction map induced by a morphism `φ : U ⟶ V` in `S.Etale`. -/
private noncomputable def etaleSectionModuleMap (α : CommRingCat.of Λ ⟶ Γ(S, ⊤))
    {U V : S.Etale} (φ : U ⟶ V) :
    etaleSectionModuleObj α V ⟶ etaleSectionModuleObj α U :=
  let m : ((Scheme.Etale.forget S).obj U).left ⟶ ((Scheme.Etale.forget S).obj V).left :=
    ((Scheme.Etale.forget S).map φ).left
  @ModuleCat.ofHom Λ _ (etaleSectionModuleObj α V) (etaleSectionModuleObj α U) _ _ _ _
    { toFun := fun x ↦ m.appTop x
      map_add' := fun x y ↦ map_add m.appTop.hom x y
      map_smul' := fun r x ↦ by
        let x' : Γ(((Scheme.Etale.forget S).obj V).left, ⊤) := x
        change m.appTop (etaleSectionRingHom α V r * x') =
          etaleSectionRingHom α U r * m.appTop x'
        rw [map_mul]
        congr 1
        have hw : m ≫ ((Scheme.Etale.forget S).obj V).hom =
            ((Scheme.Etale.forget S).obj U).hom :=
          CategoryTheory.Over.w ((Scheme.Etale.forget S).map φ)
        have hcomp : ((Scheme.Etale.forget S).obj V).hom.appTop ≫ m.appTop =
            ((Scheme.Etale.forget S).obj U).hom.appTop := by
          rw [← Scheme.Hom.comp_appTop, hw]
        have hα : (α ≫ ((Scheme.Etale.forget S).obj V).hom.appTop) ≫ m.appTop =
            α ≫ ((Scheme.Etale.forget S).obj U).hom.appTop := by
          rw [Category.assoc, hcomp]
        exact congrArg (fun g : CommRingCat.of Λ ⟶
            Γ(((Scheme.Etale.forget S).obj U).left, ⊤) ↦ g r) hα }

/-- The presheaf of `Λ`-modules `U ↦ Γ(U, 𝒪_U)` over `S.Etale` induced by `α : Λ ⟶ Γ(S, ⊤)`. -/
private noncomputable def smallEtaleStructureModulePresheafOver (α : CommRingCat.of Λ ⟶ Γ(S, ⊤)) :
    S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ where
  obj U := etaleSectionModuleObj α U.unop
  map φ := etaleSectionModuleMap α φ.unop
  map_id U := by
    ext x
    change (Scheme.Hom.appTop (𝟙 ((Scheme.Etale.forget S).obj U.unop).left)) x = x
    rw [Scheme.Hom.id_appTop]
    rfl
  map_comp φ ψ := by
    ext x
    change (Scheme.Hom.appTop
        (((Scheme.Etale.forget S).map ψ.unop).left ≫ ((Scheme.Etale.forget S).map φ.unop).left)) x =
      (Scheme.Hom.appTop ((Scheme.Etale.forget S).map ψ.unop).left)
        ((Scheme.Hom.appTop ((Scheme.Etale.forget S).map φ.unop).left) x)
    rw [Scheme.Hom.comp_appTop]
    rfl

private lemma isContinuous_forget_smallEtale_fpqcOver (S : Scheme.{u}) :
    (Scheme.Etale.forget S).IsContinuous S.smallEtaleTopology (fpqcTopology.over S) where
  op_comp_isSheaf_of_types G := by
    have hle : (etaleTopology.over S) ≤ (fpqcTopology.over S) := fun Y _ hR ↦
      (etaleTopology_le_proetaleTopology.trans proetaleTopology_le_fpqcTopology) Y.left hR
    intro U R hR
    exact (Scheme.Etale.forget S).op_comp_isSheaf_of_types S.smallEtaleTopology
      (etaleTopology.over S) ⟨G.obj, G.property.of_le hle⟩ R hR

private lemma isSheaf_smallEtaleStructureModulePresheafOver (α : CommRingCat.of Λ ⟶ Γ(S, ⊤)) :
    Presheaf.IsSheaf S.smallEtaleTopology (smallEtaleStructureModulePresheafOver α) := by
  have := isContinuous_forget_smallEtale_fpqcOver S
  let Ga_et : Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
    ((Scheme.Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology (fpqcTopology.over S)).obj S.Ga
  have hcomp : smallEtaleStructureModulePresheafOver α ⋙
      forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u} = Ga_et.obj := rfl
  exact Presheaf.isSheaf_of_isSheaf_comp S.smallEtaleTopology
    (smallEtaleStructureModulePresheafOver α) (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
    (hcomp.symm ▸ Ga_et.property)

/-- The small étale structure sheaf `𝒪_{S_ét}` viewed as a sheaf of `Λ`-modules via a base ring
morphism `α : CommRingCat.of Λ ⟶ Γ(S, ⊤)`. -/
noncomputable def smallEtaleStructureModuleSheafOver (α : CommRingCat.of Λ ⟶ Γ(S, ⊤)) :
    Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ) :=
  ⟨smallEtaleStructureModulePresheafOver α, isSheaf_smallEtaleStructureModulePresheafOver α⟩

/-- Additive equivalence identifying sections of `smallEtaleStructureModuleSheafOver α` over
`U : S.Etale` with the global section ring `Γ(U.left, ⊤)`. -/
noncomputable def smallEtaleStructureModuleSheafOverObjAddEquiv
    (α : CommRingCat.of Λ ⟶ Γ(S, ⊤)) (U : S.Etale) :
    ((smallEtaleStructureModuleSheafOver α).obj.obj (op U) : Type u) ≃+
      Γ(U.left, ⊤) :=
  AddEquiv.refl ((smallEtaleStructureModuleSheafOver α).obj.obj (op U))

/-- Restriction maps of `smallEtaleStructureModuleSheafOver α` act as `φ.left.appTop` under
`smallEtaleStructureModuleSheafOverObjAddEquiv`. -/
@[simp] lemma smallEtaleStructureModuleSheafOver_map_apply
    (α : CommRingCat.of Λ ⟶ Γ(S, ⊤)) {U V : S.Etale} (φ : U ⟶ V)
    (x : (smallEtaleStructureModuleSheafOver α).obj.obj (op V)) :
    smallEtaleStructureModuleSheafOverObjAddEquiv α U
        (((smallEtaleStructureModuleSheafOver α).obj.map φ.op) x) =
      φ.left.appTop (smallEtaleStructureModuleSheafOverObjAddEquiv α V x) := by rfl

/-- Scalar multiplication on sections of `smallEtaleStructureModuleSheafOver α` over `U` is given
by multiplication by `(α ≫ Scheme.Hom.appTop (X := U.left) U.hom) r`. -/
@[simp] lemma smallEtaleStructureModuleSheafOver_smul
    (α : CommRingCat.of Λ ⟶ Γ(S, ⊤)) (U : S.Etale) (r : Λ)
    (x : (smallEtaleStructureModuleSheafOver α).obj.obj (op U)) :
    smallEtaleStructureModuleSheafOverObjAddEquiv α U (r • x) =
      (α ≫ Scheme.Hom.appTop (X := U.left) U.hom) r *
        smallEtaleStructureModuleSheafOverObjAddEquiv α U x := by rfl

section MorphismUnit

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

private noncomputable def baseChangeFst (U : Y.Etale) :
    ((Scheme.Etale.forget X).obj (f.smallEtaleBaseChange.obj U)).left ⟶
      ((Scheme.Etale.forget Y).obj U).left :=
  (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫
    pullback.fst ((Scheme.Etale.forget Y).obj U).hom f

private lemma baseChangeFst_comp_hom (U : Y.Etale) :
    baseChangeFst f U ≫ ((Scheme.Etale.forget Y).obj U).hom =
      ((Scheme.Etale.forget X).obj (f.smallEtaleBaseChange.obj U)).hom ≫ f := by
  have hsnd : (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫
      pullback.snd ((Scheme.Etale.forget Y).obj U).hom f =
      ((Scheme.Etale.forget X).obj (f.smallEtaleBaseChange.obj U)).hom :=
    CategoryTheory.Over.w (f.smallEtaleBaseChangeCompForgetIso.hom.app U)
  dsimp only [baseChangeFst]
  rw [Category.assoc, pullback.condition, ← Category.assoc, hsnd]

private lemma baseChangeFst_naturality {U V : Y.Etale} (φ : V ⟶ U) :
    ((Scheme.Etale.forget X).map (f.smallEtaleBaseChange.map φ)).left ≫ baseChangeFst f U =
      baseChangeFst f V ≫ ((Scheme.Etale.forget Y).map φ).left := by
  let eU := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)
  let eV := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app V)
  have hnat : ((Scheme.Etale.forget X).map (f.smallEtaleBaseChange.map φ)).left ≫ eU.hom =
      eV.hom ≫ ((CategoryTheory.Over.pullback f).map ((Scheme.Etale.forget Y).map φ)).left :=
    congrArg CommaMorphism.left (f.smallEtaleBaseChangeCompForgetIso.hom.naturality φ)
  have hcomm : ((CategoryTheory.Over.pullback f).map ((Scheme.Etale.forget Y).map φ)).left ≫
      pullback.fst ((Scheme.Etale.forget Y).obj U).hom f =
      pullback.fst ((Scheme.Etale.forget Y).obj V).hom f ≫
        ((Scheme.Etale.forget Y).map φ).left := by
    dsimp [CategoryTheory.Over.pullback]; exact pullback.lift_fst _ _ _
  dsimp only [baseChangeFst]
  rw [← Category.assoc, hnat, Category.assoc, hcomm, ← Category.assoc]

private lemma isPullback_baseChangeFst (U : Y.Etale) :
    IsPullback ((Scheme.Etale.forget X).obj (f.smallEtaleBaseChange.obj U)).hom
      (baseChangeFst f U) f ((Scheme.Etale.forget Y).obj U).hom := by
  let eU := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)
  have hsnd : eU.hom ≫ pullback.snd ((Scheme.Etale.forget Y).obj U).hom f =
      ((Scheme.Etale.forget X).obj (f.smallEtaleBaseChange.obj U)).hom :=
    CategoryTheory.Over.w (f.smallEtaleBaseChangeCompForgetIso.hom.app U)
  exact IsPullback.of_iso (IsPullback.of_hasPullback ((Scheme.Etale.forget Y).obj U).hom f).flip
    eU.symm (Iso.refl X) (Iso.refl ((Scheme.Etale.forget Y).obj U).left) (Iso.refl Y)
    (by
      dsimp only [Iso.symm_hom, Iso.refl_hom]
      rw [Category.comp_id, Iso.eq_inv_comp]
      exact hsnd)
    (by
      dsimp only [Iso.symm_hom, Iso.refl_hom]
      rw [Category.comp_id, Iso.eq_inv_comp]
      rfl)
    (by simp) (by simp)

private lemma isIso_appTop_of_isPullback_baseChangeFst {Z : Scheme.{u}} {U : Y.Etale}
    {p : Z ⟶ X} {q : Z ⟶ ((Scheme.Etale.forget Y).obj U).left}
    (hpb : IsPullback p q f ((Scheme.Etale.forget Y).obj U).hom)
    (h : IsIso (baseChangeFst f U).appTop) : IsIso q.appTop := by
  let e : Z ≅ ((Scheme.Etale.forget X).obj (f.smallEtaleBaseChange.obj U)).left :=
    IsPullback.isoIsPullback _ _ hpb (isPullback_baseChangeFst f U)
  have he : e.hom ≫ (baseChangeFst f U :
      ((Scheme.Etale.forget X).obj (f.smallEtaleBaseChange.obj U)).left ⟶
        ((Scheme.Etale.forget Y).obj U).left) = q :=
    IsPullback.isoIsPullback_hom_snd _ _ hpb (isPullback_baseChangeFst f U)
  have h2 : IsIso ((baseChangeFst f U).appTop ≫ e.hom.appTop) :=
    @IsIso.comp_isIso' _ _ _ _ _ _ _ h inferInstance
  have h3 : IsIso (e.hom ≫ baseChangeFst f U).appTop :=
    (Scheme.Hom.comp_appTop e.hom (baseChangeFst f U)).symm ▸ h2
  exact he ▸ h3

/-- Canonical `Λ`-module structure-sheaf unit morphism
`𝒪_{Y_ét} ⟶ f_{*,ét} 𝒪_{X_ét}` induced by `f : X ⟶ Y` and `α : CommRingCat.of Λ ⟶ Γ(Y, ⊤)`. -/
noncomputable def smallEtaleStructureModuleUnit (α : CommRingCat.of Λ ⟶ Γ(Y, ⊤)) :
    smallEtaleStructureModuleSheafOver α ⟶
      (f.smallEtalePushforward (ModuleCat.{u} Λ)).obj
        (smallEtaleStructureModuleSheafOver (α ≫ f.appTop)) where
  hom :=
    { app U :=
        @ModuleCat.ofHom Λ _
          (etaleSectionModuleObj α U.unop)
          (etaleSectionModuleObj (α ≫ f.appTop) (f.smallEtaleBaseChange.obj U.unop)) _ _ _ _
          { toFun := fun x ↦ (baseChangeFst f U.unop).appTop x
            map_add' := fun x y ↦ map_add (baseChangeFst f U.unop).appTop.hom x y
            map_smul' := fun r x ↦ by
              let x' : Γ(((Scheme.Etale.forget Y).obj U.unop).left, ⊤) := x
              change (baseChangeFst f U.unop).appTop (etaleSectionRingHom α U.unop r * x') =
                etaleSectionRingHom (α ≫ f.appTop) (f.smallEtaleBaseChange.obj U.unop) r *
                  (baseChangeFst f U.unop).appTop x'
              rw [map_mul]
              congr 1
              have hcomp : ((Scheme.Etale.forget Y).obj U.unop).hom.appTop ≫
                  (baseChangeFst f U.unop).appTop =
                  f.appTop ≫ ((Scheme.Etale.forget X).obj
                    (f.smallEtaleBaseChange.obj U.unop)).hom.appTop := by
                rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop,
                  baseChangeFst_comp_hom f U.unop]
              have hα : (α ≫ ((Scheme.Etale.forget Y).obj U.unop).hom.appTop) ≫
                  (baseChangeFst f U.unop).appTop =
                  (α ≫ f.appTop) ≫ ((Scheme.Etale.forget X).obj
                    (f.smallEtaleBaseChange.obj U.unop)).hom.appTop := by
                rw [Category.assoc, Category.assoc, hcomp]
              exact congrArg (fun g : CommRingCat.of Λ ⟶
                  Γ(((Scheme.Etale.forget X).obj (f.smallEtaleBaseChange.obj U.unop)).left, ⊤) ↦
                  g r) hα }
      naturality {U V} φ := by
        ext x
        have hcomp : ((Scheme.Etale.forget Y).map φ.unop).left.appTop ≫
            (baseChangeFst f V.unop).appTop =
            (baseChangeFst f U.unop).appTop ≫
              ((Scheme.Etale.forget X).map (f.smallEtaleBaseChange.map φ.unop)).left.appTop := by
          rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop,
            baseChangeFst_naturality f φ.unop]
        exact congrArg (fun g : Γ(((Scheme.Etale.forget Y).obj U.unop).left, ⊤) ⟶
            Γ(((Scheme.Etale.forget X).obj (f.smallEtaleBaseChange.obj V.unop)).left, ⊤) ↦
            g x) hcomp }

/-- Action of `smallEtaleStructureModuleUnit f α` on a section over an étale `Y`-scheme `U`. -/
lemma smallEtaleStructureModuleUnit_app_apply
    (α : CommRingCat.of Λ ⟶ Γ(Y, ⊤)) (U : Y.Etale)
    (x : (smallEtaleStructureModuleSheafOver α).obj.obj (op U)) :
    smallEtaleStructureModuleSheafOverObjAddEquiv (α ≫ f.appTop) (f.smallEtaleBaseChange.obj U)
        ((smallEtaleStructureModuleUnit f α).hom.app (op U) x) =
      ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫
        pullback.fst ((Scheme.Etale.forget Y).obj U).hom f).appTop
          (smallEtaleStructureModuleSheafOverObjAddEquiv α U x) := by rfl

/-- Compatibility of `smallEtaleStructureModuleUnit f α` with `forget₂ (ModuleCat.{u} Λ)
AddCommGrpCat.{u}` on sections over an étale `Y`-scheme `U`. -/
lemma smallEtaleStructureModuleUnit_forget₂_apply
    (α : CommRingCat.of Λ ⟶ Γ(Y, ⊤)) (U : Y.Etale)
    (x : (smallEtaleStructureModuleSheafOver α).obj.obj (op U)) :
    smallEtaleStructureModuleSheafOverObjAddEquiv (α ≫ f.appTop) (f.smallEtaleBaseChange.obj U)
        (((forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
          ((smallEtaleStructureModuleUnit f α).hom.app (op U))) x) =
      ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫
        pullback.fst ((Scheme.Etale.forget Y).obj U).hom f).appTop
          (smallEtaleStructureModuleSheafOverObjAddEquiv α U x) := by rfl

/-- Sectionwise characterization of when `smallEtaleStructureModuleUnit f α` is an isomorphism. -/
theorem isIso_smallEtaleStructureModuleUnit_iff (α : CommRingCat.of Λ ⟶ Γ(Y, ⊤)) :
    IsIso (smallEtaleStructureModuleUnit f α) ↔
      ∀ U : Y.Etale, IsIso ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫
        pullback.fst ((Scheme.Etale.forget Y).obj U).hom f).appTop := by
  constructor
  · intro h U
    have happ : IsIso ((smallEtaleStructureModuleUnit f α).hom.app (op U)) :=
      NatIso.isIso_app_of_isIso
        ((sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)).map
          (smallEtaleStructureModuleUnit f α)) (op U)
    rw [ConcreteCategory.isIso_iff_bijective] at happ ⊢
    exact happ
  · intro h
    have : ∀ U : Y.Etaleᵒᵖ, IsIso ((smallEtaleStructureModuleUnit f α).hom.app U) := fun U ↦ by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact (ConcreteCategory.isIso_iff_bijective ((baseChangeFst f U.unop).appTop)).mp (h U.unop)
    have hnat : IsIso ((sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)).map
        (smallEtaleStructureModuleUnit f α)) :=
      NatIso.isIso_of_isIso_app (smallEtaleStructureModuleUnit f α).hom
    exact isIso_of_reflects_iso (smallEtaleStructureModuleUnit f α)
      (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))

/-- For a universally closed quasi-separated contraction `c : X ⟶ Y`, the base change of `c` along
every étale morphism `U : Y.Etale` is a contraction. -/
theorem isContraction_baseChange_etale (c : X ⟶ Y) [UniversallyClosed c] [QuasiSeparated c]
    [IsContraction c] (U : Y.Etale) :
    IsContraction ((Comma.leftIso (c.smallEtaleBaseChangeCompForgetIso.app U)).hom ≫
      pullback.fst ((Scheme.Etale.forget Y).obj U).hom c) := by
  have hEt : Etale ((Scheme.Etale.forget Y).obj U).hom := U.prop
  have : Flat ((Scheme.Etale.forget Y).obj U).hom :=
    (Etale.iff_flat_and_formallyUnramified.mp hEt).1
  exact IsContraction.of_isPullback (isPullback_baseChangeFst c U)

/-- For a universally closed quasi-separated contraction `c : X ⟶ Y`, the `Λ`-module
structure-sheaf unit `smallEtaleStructureModuleUnit c α` is an isomorphism. -/
theorem isIso_smallEtaleStructureModuleUnit_of_isContraction (c : X ⟶ Y)
    [UniversallyClosed c] [QuasiSeparated c] [IsContraction c]
    (α : CommRingCat.of Λ ⟶ Γ(Y, ⊤)) :
    IsIso (smallEtaleStructureModuleUnit c α) := by
  rw [isIso_smallEtaleStructureModuleUnit_iff]
  intro U
  have : IsContraction (baseChangeFst c U) := isContraction_baseChange_etale c U
  exact Scheme.Hom.instIsIsoAppTopOfIsContraction (baseChangeFst c U)

/-- **Contraction pushforward étale stalk unit theorem.** For any universally closed
quasi-separated contraction `c : X ⟶ Y`, base ring homomorphism `α : CommRingCat.of Λ ⟶ Γ(Y, ⊤)`,
and geometric point `s : Spec Ω ⟶ Y`, the induced map on étale stalks of the structure-sheaf unit
`smallEtaleStructureModuleUnit c α` is an isomorphism of `Λ`-modules. -/
theorem contraction_pushforward_etaleStalk_unit (c : X ⟶ Y)
    [UniversallyClosed c] [QuasiSeparated c] [IsContraction c]
    (α : CommRingCat.of Λ ⟶ Γ(Y, ⊤))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y) :
    IsIso ((etaleStalk Λ s).map (smallEtaleStructureModuleUnit c α)) := by
  have : IsIso (smallEtaleStructureModuleUnit c α) :=
    isIso_smallEtaleStructureModuleUnit_of_isContraction c α
  exact Functor.map_isIso (etaleStalk Λ s) (smallEtaleStructureModuleUnit c α)

/-- Corollary via `etaleStalkCompForgetIso`: for a universally closed quasi-separated contraction
`c`, the stalk map of `smallEtaleStructureModuleUnit c α` is bijective on underlying set stalks. -/
theorem bijective_forget_contraction_pushforward_etaleStalk_unit (c : X ⟶ Y)
    [UniversallyClosed c] [QuasiSeparated c] [IsContraction c]
    (α : CommRingCat.of Λ ⟶ Γ(Y, ⊤))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y) :
    Function.Bijective
      (((pointSmallEtale s).sheafFiber (A := Type u)).map
        ((sheafCompose Y.smallEtaleTopology (CategoryTheory.forget (ModuleCat.{u} Λ))).map
          (smallEtaleStructureModuleUnit c α))) :=
  (etaleStalk_isIso_iff_bijective_forget s (smallEtaleStructureModuleUnit c α)).mp
    (contraction_pushforward_etaleStalk_unit c α s)

private lemma isIso_app_of_isIso_baseChangeFst_open (c : X ⟶ Y) (U : Y.Opens)
    (h : IsIso (baseChangeFst c (Scheme.Etale.mk U.ι)).appTop) : IsIso (c.app U) := by
  have hiso_res : IsIso ((c ∣_ U).app ⊤) :=
    isIso_appTop_of_isPullback_baseChangeFst c (U := Scheme.Etale.mk U.ι)
      (isPullback_morphismRestrict c U).flip h
  have hres := AlgebraicGeometry.morphismRestrict_app c U ⊤
  have hiso_img : IsIso (c.app (U.ι ''ᵁ ⊤)) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ (c.app (U.ι ''ᵁ ⊤))
      (X.presheaf.map (eqToHom (image_morphismRestrict_preimage c U ⊤)).op) inferInstance
      (hres ▸ hiso_res)
  have himg : U.ι ''ᵁ ⊤ = U := by
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩; exact y.2
    · intro hx; exact ⟨⟨x, hx⟩, trivial, rfl⟩
  exact himg ▸ hiso_img

/-- **Conservative stalk characterization of contractions.** For a universally closed
quasi-separated surjective morphism `c : X ⟶ Y` and any `α : CommRingCat.of Λ ⟶ Γ(Y, ⊤)`,
`c` is a contraction if and only if its étale structure-sheaf unit is an isomorphism on stalks at
all geometric points of `Y`. -/
theorem isContraction_iff_forall_isIso_etaleStalk_structureModuleUnit (c : X ⟶ Y)
    [UniversallyClosed c] [QuasiSeparated c] [Surjective c]
    (α : CommRingCat.of Λ ⟶ Γ(Y, ⊤)) :
    IsContraction c ↔
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y),
        IsIso ((etaleStalk Λ s).map (smallEtaleStructureModuleUnit c α)) := by
  refine ⟨fun _ _ _ _ s ↦ contraction_pushforward_etaleStalk_unit c α s, fun hstalk ↦ ?_⟩
  have hunit : IsIso (smallEtaleStructureModuleUnit c α) :=
    (etaleStalk_isIso_iff_forall (smallEtaleStructureModuleUnit c α)).mpr hstalk
  have happ_et := (isIso_smallEtaleStructureModuleUnit_iff c α).mp hunit
  have happ : ∀ U : Y.Opens, IsIso (c.app U) := fun U ↦
    isIso_app_of_isIso_baseChangeFst_open c U (happ_et (Scheme.Etale.mk U.ι))
  exact IsContraction.of_universallyClosed c

/-- Equivalent 4-way TFAE characterization of universally closed quasi-separated surjective
contractions via the Zariski module adjunction unit, the étale structure-sheaf module unit, and
geometric étale stalks. -/
theorem tfae_isContraction_structureModuleUnit (c : X ⟶ Y)
    [UniversallyClosed c] [QuasiSeparated c] [Surjective c]
    (α : CommRingCat.of Λ ⟶ Γ(Y, ⊤)) :
    List.TFAE
      [ IsContraction c,
        IsIso ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (𝟙_ Y.Modules)),
        IsIso (smallEtaleStructureModuleUnit c α),
        ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y),
          IsIso ((etaleStalk Λ s).map (smallEtaleStructureModuleUnit c α)) ] := by
  tfae_have 1 ↔ 2 := by
    rw [isContraction_iff_isQuotientMap_and_isIso_unit]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨c.isClosedMap.isQuotientMap c.continuous c.surjective, h⟩⟩
  tfae_have 1 ↔ 4 := isContraction_iff_forall_isIso_etaleStalk_structureModuleUnit c α
  tfae_have 3 ↔ 4 := etaleStalk_isIso_iff_forall (smallEtaleStructureModuleUnit c α)
  tfae_finish

end MorphismUnit

end StructureModuleSheaf

/-! ### 3. Exactness Preservation Across Contraction Pullbacks and Pushforwards -/

section Exactness

variable {X Y : Scheme.{u}} {Λ : Type u} [Ring Λ]

/-- Direct image `f.smallEtalePushforward (ModuleCat.{u} Λ)` preserves all finite limits. -/
theorem preservesFiniteLimits_smallEtalePushforward_moduleCat (f : X ⟶ Y) :
    PreservesFiniteLimits (f.smallEtalePushforward (ModuleCat.{u} Λ)) :=
  have := (f.smallEtaleAdjunction (ModuleCat.{u} Λ)).rightAdjoint_preservesLimits.{0, 0}
  inferInstance

/-- Direct image `f.smallEtalePushforward (ModuleCat.{u} Λ)` is additive. -/
theorem additive_smallEtalePushforward_moduleCat (f : X ⟶ Y) :
    (f.smallEtalePushforward (ModuleCat.{u} Λ)).Additive where
  map_add := by intros; ext U x; rfl

/-- Inverse image `f.smallEtalePullback (ModuleCat.{u} Λ)` preserves all finite limits. -/
theorem preservesFiniteLimits_smallEtalePullback_moduleCat (f : X ⟶ Y) :
    PreservesFiniteLimits (f.smallEtalePullback (ModuleCat.{u} Λ)) := by
  have : (f.smallEtalePushforward (ModuleCat.{u} Λ)).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward (ModuleCat.{u} Λ)
  exact f.instPreservesFiniteLimitsSmallEtalePullback (ModuleCat.{u} Λ)

/-- Inverse image `f.smallEtalePullback (ModuleCat.{u} Λ)` preserves all finite colimits. -/
theorem preservesFiniteColimits_smallEtalePullback_moduleCat (f : X ⟶ Y) :
    PreservesFiniteColimits (f.smallEtalePullback (ModuleCat.{u} Λ)) :=
  have := (f.smallEtaleAdjunction (ModuleCat.{u} Λ)).leftAdjoint_preservesColimits.{0, 0}
  inferInstance

/-- Inverse image `f.smallEtalePullback (ModuleCat.{u} Λ)` is additive. -/
theorem additive_smallEtalePullback_moduleCat (f : X ⟶ Y) :
    (f.smallEtalePullback (ModuleCat.{u} Λ)).Additive :=
  have := additive_smallEtalePushforward_moduleCat (Λ := Λ) f
  (f.smallEtaleAdjunction (ModuleCat.{u} Λ)).left_adjoint_additive

/-- Inverse image `f.smallEtalePullback (ModuleCat.{u} Λ)` preserves short exact sequences. -/
theorem shortExact_map_smallEtalePullback_moduleCat (f : X ⟶ Y)
    {T : ShortComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))} (hT : T.ShortExact) :
    (T.map (f.smallEtalePullback (ModuleCat.{u} Λ))).ShortExact := by
  have := preservesFiniteLimits_smallEtalePullback_moduleCat (Λ := Λ) f
  have := preservesFiniteColimits_smallEtalePullback_moduleCat (Λ := Λ) f
  have := additive_smallEtalePullback_moduleCat (Λ := Λ) f
  exact hT.map_of_exact (f.smallEtalePullback (ModuleCat.{u} Λ))

/-- For any morphism `f : X ⟶ Y`, a pulled-back short complex `T.map (f.smallEtalePullback _)` is
short exact if and only if `T` is short exact at all stalks `x ≫ f` for geometric points `x` of
`X`. -/
theorem shortExact_map_smallEtalePullback_iff_forall_etaleStalk (f : X ⟶ Y)
    (T : ShortComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))) :
    (T.map (f.smallEtalePullback (ModuleCat.{u} Λ))).ShortExact ↔
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X),
        (T.map (etaleStalk Λ (x ≫ f))).ShortExact := by
  have := additive_smallEtalePullback_moduleCat (Λ := Λ) f
  rw [ShortComplex.shortExact_iff_forall_shortExact_map_etaleStalk]
  refine forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun x ↦ ?_
  have e : (T.map (f.smallEtalePullback (ModuleCat.{u} Λ))).map (etaleStalk Λ x) ≅
      T.map (etaleStalk Λ (x ≫ f)) :=
    T.mapNatIso (f.smallEtalePullbackStalkIso x (ModuleCat.{u} Λ))
  exact ShortComplex.shortExact_iff_of_iso e

/-- For any surjective morphism `f : X ⟶ Y`, a short complex `T` of étale `Λ`-module sheaves on `Y`
is short exact if and only if `T` is short exact at all stalks `x ≫ f` for geometric points `x` of
`X`. -/
theorem shortExact_iff_forall_etaleStalk_comp_of_surjective (f : X ⟶ Y) [Surjective f]
    (T : ShortComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))) :
    T.ShortExact ↔
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X),
        (T.map (etaleStalk Λ (x ≫ f))).ShortExact := by
  refine ⟨fun hT _ _ _ x ↦ shortExact_map_etaleStalk (x ≫ f) hT, fun h ↦ ?_⟩
  let s : ∀ x : X, Spec (.of (GeometricPoint.ofPoint x).Ω) ⟶ Y :=
    fun x ↦ (GeometricPoint.ofPoint x).hom ≫ f
  have hcov : ⋃ x : X, Set.range (s x) = .univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := f.surjective y
    obtain ⟨p⟩ : Nonempty (Spec (.of (GeometricPoint.ofPoint x).Ω)) :=
      inferInstanceAs (Nonempty (PrimeSpectrum _))
    refine ⟨x, p, ?_⟩
    change f ((GeometricPoint.ofPoint x).hom p) = f x
    rw [GeometricPoint.ofPoint_hom_apply]
  exact (T.shortExact_iff_shortExact_map_etaleStalk s hcov).mpr fun x ↦ h _ _

/-- **Étale stalk pullback short-exactness theorem for contractions.** Along any contraction
`c : X ⟶ Y`, a short complex `T` of étale sheaves of `Λ`-modules on `Y` is short exact if and only
if its pullback `T.map (c.smallEtalePullback (ModuleCat.{u} Λ))` is short exact. -/
theorem etaleStalk_shortExact_pullback_iff (c : X ⟶ Y) [IsContraction c]
    (T : ShortComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))) :
    T.ShortExact ↔ (T.map (c.smallEtalePullback (ModuleCat.{u} Λ))).ShortExact := by
  rw [shortExact_map_smallEtalePullback_iff_forall_etaleStalk c T,
    shortExact_iff_forall_etaleStalk_comp_of_surjective c T]

/-- Equivalent 3-way TFAE characterization of short exactness on `Y` along a contraction `c : X ⟶ Y`
via `c.smallEtalePullback` and pulled-back geometric stalks `etaleStalk Λ (x ≫ c)`. -/
theorem tfae_shortExact_contraction_pullback_etaleStalk (c : X ⟶ Y) [IsContraction c]
    (T : ShortComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))) :
    List.TFAE
      [ T.ShortExact,
        (T.map (c.smallEtalePullback (ModuleCat.{u} Λ))).ShortExact,
        ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X),
          (T.map (etaleStalk Λ (x ≫ c))).ShortExact ] := by
  tfae_have 1 ↔ 2 := etaleStalk_shortExact_pullback_iff c T
  tfae_have 2 ↔ 3 := shortExact_map_smallEtalePullback_iff_forall_etaleStalk c T
  tfae_finish

/-- Direct image `f.smallEtalePushforward (ModuleCat.{u} Λ)` preserves monomorphisms. -/
theorem mono_map_smallEtalePushforward_moduleCat (f : X ⟶ Y)
    {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)} (φ : F ⟶ G) [Mono φ] :
    Mono ((f.smallEtalePushforward (ModuleCat.{u} Λ)).map φ) := by
  have := preservesFiniteLimits_smallEtalePushforward_moduleCat (Λ := Λ) f
  exact inferInstance

/-- Direct image `f.smallEtalePushforward (ModuleCat.{u} Λ)` preserves kernel forks of short exact
sequences (categorical left exactness). -/
noncomputable def isLimitKernelForkSmallEtalePushforwardModuleCat (f : X ⟶ Y)
    {T : ShortComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))} (hT : T.ShortExact) :
    IsLimit (KernelFork.ofι ((f.smallEtalePushforward (ModuleCat.{u} Λ)).map T.f)
      (by
        have := additive_smallEtalePushforward_moduleCat (Λ := Λ) f
        exact (T.map (f.smallEtalePushforward (ModuleCat.{u} Λ))).zero :
          (f.smallEtalePushforward (ModuleCat.{u} Λ)).map T.f ≫
            (f.smallEtalePushforward (ModuleCat.{u} Λ)).map T.g = 0)) := by
  have := preservesFiniteLimits_smallEtalePushforward_moduleCat (Λ := Λ) f
  have := additive_smallEtalePushforward_moduleCat (Λ := Λ) f
  exact isLimitMapConeForkEquiv _ _ (isLimitOfPreserves
    (f.smallEtalePushforward (ModuleCat.{u} Λ)) hT.fIsKernel)

/-- Direct image `f.smallEtalePushforward (ModuleCat.{u} Λ)` sends every short exact sequence to an
exact short complex with monomorphic left map. -/
theorem exact_map_smallEtalePushforward_moduleCat (f : X ⟶ Y)
    {T : ShortComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))} (hT : T.ShortExact) :
    (T.map (f.smallEtalePushforward (ModuleCat.{u} Λ))).Exact ∧
      Mono ((T.map (f.smallEtalePushforward (ModuleCat.{u} Λ))).f) := by
  have := preservesFiniteLimits_smallEtalePushforward_moduleCat (Λ := Λ) f
  have := additive_smallEtalePushforward_moduleCat (Λ := Λ) f
  have hmono : Mono T.f := hT.mono_f
  refine ⟨ShortComplex.exact_of_f_is_kernel _
    (isLimitKernelForkSmallEtalePushforwardModuleCat f hT), ?_⟩
  exact mono_map_smallEtalePushforward_moduleCat f T.f

/-- Stalk-wise criterion for short exactness of a pushed-forward short complex along `f`. -/
theorem shortExact_map_smallEtalePushforward_iff_forall_etaleStalk (f : X ⟶ Y)
    (T : ShortComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) :
    (T.map (f.smallEtalePushforward (ModuleCat.{u} Λ))).ShortExact ↔
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y),
        ((T.map (f.smallEtalePushforward (ModuleCat.{u} Λ))).map (etaleStalk Λ s)).ShortExact :=
  (T.map (f.smallEtalePushforward (ModuleCat.{u} Λ)))
    |>.shortExact_iff_forall_shortExact_map_etaleStalk

/-- Direct image `f.smallEtalePushforward (ModuleCat.{u} Λ)` preserves split short exact
sequences. -/
theorem shortExact_map_smallEtalePushforward_of_splitting (f : X ⟶ Y)
    {T : ShortComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))} (s : T.Splitting) :
    (T.map (f.smallEtalePushforward (ModuleCat.{u} Λ))).ShortExact := by
  have := additive_smallEtalePushforward_moduleCat (Λ := Λ) f
  exact (s.map (f.smallEtalePushforward (ModuleCat.{u} Λ))).shortExact

/-- If the adjunction unit `η : 1 ⟶ f_{*,ét} f^*_ét` is an isomorphism on all three terms of a
short complex `T` on `Y`, then `T` is short exact if and only if `f_{*,ét}(f^*_ét T)` is short
exact. -/
theorem shortExact_iff_shortExact_pushforward_pullback_of_isIso_unit (f : X ⟶ Y)
    (T : ShortComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)))
    (h₁ : IsIso ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app T.X₁))
    (h₂ : IsIso ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app T.X₂))
    (h₃ : IsIso ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app T.X₃)) :
    T.ShortExact ↔
      ((T.map (f.smallEtalePullback (ModuleCat.{u} Λ))).map
        (f.smallEtalePushforward (ModuleCat.{u} Λ))).ShortExact := by
  have := additive_smallEtalePullback_moduleCat (Λ := Λ) f
  have := additive_smallEtalePushforward_moduleCat (Λ := Λ) f
  let η := (f.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit
  have e : T ≅ (T.map (f.smallEtalePullback (ModuleCat.{u} Λ))).map
      (f.smallEtalePushforward (ModuleCat.{u} Λ)) :=
    ShortComplex.isoMk (asIso (η.app T.X₁)) (asIso (η.app T.X₂)) (asIso (η.app T.X₃))
      (η.naturality T.f).symm (η.naturality T.g).symm
  exact ShortComplex.shortExact_iff_of_iso e

/-- For any morphism `f : X ⟶ Y` and short exact sequence `T` on `Y` whose terms are
unit-isomorphic for `f.smallEtaleAdjunction (ModuleCat.{u} Λ)`, the pushed-forward pullback
`f_{*,ét}(f^*_ét T)` remains short exact. -/
theorem shortExact_map_smallEtalePushforward_pullback_of_isIso_unit (f : X ⟶ Y)
    {T : ShortComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))} (hT : T.ShortExact)
    (h₁ : IsIso ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app T.X₁))
    (h₂ : IsIso ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app T.X₂))
    (h₃ : IsIso ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app T.X₃)) :
    ((T.map (f.smallEtalePullback (ModuleCat.{u} Λ))).map
      (f.smallEtalePushforward (ModuleCat.{u} Λ))).ShortExact :=
  (shortExact_iff_shortExact_pushforward_pullback_of_isIso_unit f T h₁ h₂ h₃).mp hT

end Exactness

/-! ### 4. Algebraically Closed Stalks, Concrete Examples, and Non-Contraction Counterexamples -/

section Examples

/-- Over any algebraically closed field `Ω`, the stalk functor at `𝟙 (Spec (.of Ω))` is naturally
isomorphic to the global sections functor `Sheaf.Γ`. -/
noncomputable def algClosedSpecEtaleStalkIsoGamma (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (Λ : Type u) [Ring Λ] :
    etaleStalk Λ (𝟙 (Spec (.of Ω))) ≅
      Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} Λ) :=
  pointSmallEtaleIdSheafFiberIso (A := ModuleCat.{u} Λ) Ω

/-- Over any algebraically closed field `Ω`, the stalk at `𝟙 (Spec (.of Ω))` of the constant sheaf
on a `Λ`-module `M` is canonically isomorphic to `M`. -/
noncomputable def algClosedSpecEtaleStalkConstantSheafIso (Ω : Type u) [Field Ω]
    [IsAlgClosed Ω] (Λ : Type u) [Ring Λ] (M : ModuleCat.{u} Λ) :
    (etaleStalk Λ (𝟙 (Spec (.of Ω)))).obj
      ((constantSheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} Λ)).obj M) ≅ M := by
  let adj := constantSheafAdj (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} Λ)
    (Scheme.Etale.mkIdTerminal (Spec (.of Ω)))
  have : (constantSheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} Λ)).IsEquivalence :=
    isEquivalence_constantSheaf Ω
  have : IsIso (adj.unit.app M) := inferInstance
  exact (pointSmallEtaleSheafFiberIso (𝟙 (Spec (.of Ω)))).app _ ≪≫
    (asIso (adj.unit.app M)).symm

/-- Over any algebraically closed field `Ω`, the stalk at `𝟙 (Spec (.of Ω))` of the étale
structure-sheaf `Ω`-module `smallEtaleStructureModuleSheafOver (Scheme.ΓSpecIso (.of Ω)).inv` is
isomorphic to `ModuleCat.of Ω Ω`. -/
noncomputable def algClosedSpecEtaleStalkStructureModuleIso (Ω : Type u) [Field Ω]
    [IsAlgClosed Ω] :
    (etaleStalk Ω (𝟙 (Spec (.of Ω)))).obj
      (smallEtaleStructureModuleSheafOver (Scheme.ΓSpecIso (.of Ω)).inv) ≅
      ModuleCat.of Ω Ω := by
  -- Step 1: evaluate the stalk at `𝟙 (Spec (.of Ω))` as sections over `U₀`.
  let α : CommRingCat.of Ω ⟶ Γ(Spec (.of Ω), ⊤) := (Scheme.ΓSpecIso (.of Ω)).inv
  let F := smallEtaleStructureModuleSheafOver α
  let U₀ : (Spec (.of Ω)).Etale := Scheme.Etale.mk (𝟙 (Spec (.of Ω)))
  let h1 : (etaleStalk Ω (𝟙 (Spec (.of Ω)))).obj F ≅ F.obj.obj (op U₀) :=
    (pointSmallEtaleSheafFiberIso (𝟙 (Spec (.of Ω)))).app F
  -- Step 2: lift `Scheme.ΓSpecIso (.of Ω)` to mutually inverse `Ω`-linear maps.
  let φ : F.obj.obj (op U₀) ⟶ ModuleCat.of Ω Ω :=
    @ModuleCat.ofHom Ω _ (F.obj.obj (op U₀)) (ModuleCat.of Ω Ω) _ _ _ _
      { toFun := fun x ↦
          (Scheme.ΓSpecIso (.of Ω)).hom
            (smallEtaleStructureModuleSheafOverObjAddEquiv α U₀ x)
        map_add' := fun x y ↦ by
          rw [map_add]
          exact map_add (Scheme.ΓSpecIso (.of Ω)).hom.hom _ _
        map_smul' := fun r x ↦ by
          rw [smallEtaleStructureModuleSheafOver_smul]
          let y : Γ(Spec (.of Ω), ⊤) := smallEtaleStructureModuleSheafOverObjAddEquiv α U₀ x
          change (Scheme.ΓSpecIso (.of Ω)).hom
              ((α ≫ Scheme.Hom.appTop (𝟙 (Spec (.of Ω)))) r * y) =
            r * (Scheme.ΓSpecIso (.of Ω)).hom y
          rw [map_mul]
          congr 1
          have hcomp : α ≫ Scheme.Hom.appTop (𝟙 (Spec (.of Ω))) ≫ (Scheme.ΓSpecIso (.of Ω)).hom =
              𝟙 (CommRingCat.of Ω) := by
            simp [α]
          exact congrArg (fun g : CommRingCat.of Ω ⟶ CommRingCat.of Ω ↦ g r) hcomp }
  let ψ : ModuleCat.of Ω Ω ⟶ F.obj.obj (op U₀) :=
    @ModuleCat.ofHom Ω _ (ModuleCat.of Ω Ω) (F.obj.obj (op U₀)) _ _ _ _
      { toFun := fun r ↦ (smallEtaleStructureModuleSheafOverObjAddEquiv α U₀).symm (α r)
        map_add' := fun r s ↦ by
          apply (smallEtaleStructureModuleSheafOverObjAddEquiv α U₀).injective
          change α (r + s) = α r + α s
          exact map_add α.hom r s
        map_smul' := fun r s ↦ by
          apply (smallEtaleStructureModuleSheafOverObjAddEquiv α U₀).injective
          change α (r * s) = (α ≫ Scheme.Hom.appTop (𝟙 (Spec (.of Ω)))) r * α s
          rw [Scheme.Hom.id_appTop, Category.comp_id]
          exact map_mul α.hom r s }
  -- Step 3: assemble the `ModuleCat Ω` isomorphism `h1 ≪≫ e`.
  let e : F.obj.obj (op U₀) ≅ ModuleCat.of Ω Ω :=
    { hom := φ
      inv := ψ
      hom_inv_id := by
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun x ↦ ?_
        apply (smallEtaleStructureModuleSheafOverObjAddEquiv α U₀).injective
        change α ((Scheme.ΓSpecIso (.of Ω)).hom
            (smallEtaleStructureModuleSheafOverObjAddEquiv α U₀ x)) =
          smallEtaleStructureModuleSheafOverObjAddEquiv α U₀ x
        exact congr($((Scheme.ΓSpecIso (.of Ω)).hom_inv_id) _)
      inv_hom_id := by
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun r ↦ ?_
        change (Scheme.ΓSpecIso (.of Ω)).hom (α r) = r
        exact congr($((Scheme.ΓSpecIso (.of Ω)).inv_hom_id) r) }
  exact h1 ≪≫ e

-- Sanity check over `Ω := AlgebraicClosure ℚ`: nontriviality, structure-sheaf stalk
-- identification, and preservation of a nontrivial constant split short exact sequence.
example :
    let Ω := AlgebraicClosure ℚ
    let M : ModuleCat Ω := ModuleCat.of Ω Ω
    let T : ShortComplex (ModuleCat Ω) :=
      ShortComplex.mk (biprod.inl : M ⟶ M ⊞ M) biprod.snd biprod.inl_snd
    Nontrivial Ω ∧
      Nonempty ((etaleStalk Ω (𝟙 (Spec (.of Ω)))).obj
        (smallEtaleStructureModuleSheafOver (Scheme.ΓSpecIso (.of Ω)).inv) ≅ M) ∧
      ((T.map (constantSheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat Ω))).map
        (etaleStalk Ω (𝟙 (Spec (.of Ω))))).ShortExact := by
  let Ω := AlgebraicClosure ℚ
  let M : ModuleCat Ω := ModuleCat.of Ω Ω
  let T : ShortComplex (ModuleCat Ω) :=
    ShortComplex.mk (biprod.inl : M ⟶ M ⊞ M) biprod.snd biprod.inl_snd
  have hsplit : T.Splitting := ShortComplex.Splitting.ofHasBinaryBiproduct M M
  have hTconst :
      (T.map (constantSheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat Ω))).ShortExact :=
    (hsplit.map (constantSheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat Ω))).shortExact
  exact ⟨inferInstance, ⟨algClosedSpecEtaleStalkStructureModuleIso Ω⟩,
    shortExact_map_etaleStalk (𝟙 (Spec (.of Ω))) hTconst⟩

-- Sanity check for the positive contraction `projectiveLine ℚ ↘ Spec (.of ℚ)`:
-- universally closed, quasi-separated, non-isomorphism contraction whose structure-sheaf unit is
-- an isomorphism globally and at every geometric point.
example :
    let c := projectiveLine ℚ ↘ Spec (.of ℚ)
    let α : CommRingCat.of ℚ ⟶ Γ(Spec (.of ℚ), ⊤) := (Scheme.ΓSpecIso (.of ℚ)).inv
    UniversallyClosed c ∧ QuasiSeparated c ∧ IsContraction c ∧ ¬ IsIso c ∧
      IsIso (smallEtaleStructureModuleUnit c α) ∧
      ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of ℚ)),
        IsIso ((etaleStalk ℚ s).map (smallEtaleStructureModuleUnit c α)) := by
  let c := projectiveLine ℚ ↘ Spec (.of ℚ)
  let α : CommRingCat.of ℚ ⟶ Γ(Spec (.of ℚ), ⊤) := (Scheme.ΓSpecIso (.of ℚ)).inv
  exact ⟨inferInstance, inferInstance, inferInstance, not_isIso_projectiveLine_over ℚ,
    isIso_smallEtaleStructureModuleUnit_of_isContraction c α,
    fun _ _ _ s ↦ contraction_pushforward_etaleStalk_unit c α s⟩

private noncomputable def ratAlgClosedGeomPoint :
    Spec (.of (AlgebraicClosure ℚ)) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (AlgebraicClosure ℚ)))

private lemma range_ratAlgClosedGeomPoint :
    Set.range ratAlgClosedGeomPoint = Set.univ := by
  ext p
  simp only [Set.mem_range, Set.mem_univ, iff_true]
  obtain ⟨q⟩ : Nonempty (Spec (.of (AlgebraicClosure ℚ))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (AlgebraicClosure ℚ)))
  exact ⟨q, Subsingleton.elim _ _⟩

private lemma not_isIso_structureModuleUnit_of_not_isIso_appTop
    {X : Scheme} (f : X ⟶ Spec (.of ℚ)) (hnot : ¬ IsIso f.appTop) :
    let α : CommRingCat.of ℚ ⟶ Γ(Spec (.of ℚ), ⊤) := (Scheme.ΓSpecIso (.of ℚ)).inv
    ¬ IsIso (smallEtaleStructureModuleUnit f α) ∧
      ¬ IsIso ((etaleStalk ℚ ratAlgClosedGeomPoint).map (smallEtaleStructureModuleUnit f α)) := by
  let α : CommRingCat.of ℚ ⟶ Γ(Spec (.of ℚ), ⊤) := (Scheme.ΓSpecIso (.of ℚ)).inv
  have h1 : ¬ IsIso (smallEtaleStructureModuleUnit f α) := fun hiso ↦
    hnot <| isIso_appTop_of_isPullback_baseChangeFst f
      (U := Scheme.Etale.mk (𝟙 (Spec (.of ℚ)))) IsPullback.of_id_fst
      ((isIso_smallEtaleStructureModuleUnit_iff f α).mp hiso _)
  refine ⟨h1, fun hstalk ↦ h1 ?_⟩
  have hcov : ⋃ (_ : PUnit.{1}), Set.range ratAlgClosedGeomPoint = .univ := by
    rw [Set.iUnion_const]
    exact range_ratAlgClosedGeomPoint
  exact (etaleStalk_isIso_iff_cover (Λ := ℚ)
    (fun _ : PUnit.{1} ↦ ratAlgClosedGeomPoint) hcov
    (smallEtaleStructureModuleUnit f α)).mpr (fun _ ↦ hstalk)

/-- **Negative sharpness counterexample (affine line).** For the non-contraction
`f : 𝔸¹_ℚ = Spec ℚ[X] ⟶ Spec ℚ`, the étale structure-sheaf `ℚ`-module unit fails to be an
isomorphism both globally and on the stalk at `Spec (AlgebraicClosure ℚ) ⟶ Spec ℚ`. -/
theorem not_isIso_smallEtaleStructureModuleUnit_affineLine_rat :
    let f := Spec.map (CommRingCat.ofHom (Polynomial.C : ℚ →+* Polynomial ℚ))
    let α : CommRingCat.of ℚ ⟶ Γ(Spec (.of ℚ), ⊤) := (Scheme.ΓSpecIso (.of ℚ)).inv
    ¬ IsIso (smallEtaleStructureModuleUnit f α) ∧
      ¬ IsIso ((etaleStalk ℚ
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ (AlgebraicClosure ℚ))))).map
          (smallEtaleStructureModuleUnit f α)) := by
  let f := Spec.map (CommRingCat.ofHom (Polynomial.C : ℚ →+* Polynomial ℚ))
  refine not_isIso_structureModuleUnit_of_not_isIso_appTop f fun hf ↦ ?_
  have hcomp : IsIso ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ f.appTop) :=
    @IsIso.comp_isIso' _ _ _ _ _ _ _ inferInstance hf
  rw [← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.C : ℚ →+* Polynomial ℚ))]
    at hcomp
  have hC : IsIso (CommRingCat.ofHom (Polynomial.C : ℚ →+* Polynomial ℚ)) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ (Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv
      inferInstance hcomp
  obtain ⟨q, hq⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp hC).2 Polynomial.X
  change Polynomial.C q = Polynomial.X at hq
  have hdeg := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_C, Polynomial.natDegree_X] at hdeg
  exact zero_ne_one hdeg

/-- **Negative sharpness counterexample (coproduct fold).** For the non-contraction fold
`g : Spec ℚ ⨿ Spec ℚ ⟶ Spec ℚ`, the étale structure-sheaf `ℚ`-module unit fails to be an
isomorphism both globally and on the stalk at `Spec (AlgebraicClosure ℚ) ⟶ Spec ℚ`. -/
theorem not_isIso_smallEtaleStructureModuleUnit_coprodFold_rat :
    let g := Limits.coprod.desc (𝟙 (Spec (.of ℚ))) (𝟙 (Spec (.of ℚ)))
    let α : CommRingCat.of ℚ ⟶ Γ(Spec (.of ℚ), ⊤) := (Scheme.ΓSpecIso (.of ℚ)).inv
    ¬ IsIso (smallEtaleStructureModuleUnit g α) ∧
      ¬ IsIso ((etaleStalk ℚ
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ (AlgebraicClosure ℚ))))).map
          (smallEtaleStructureModuleUnit g α)) := by
  let g := Limits.coprod.desc (𝟙 (Spec (.of ℚ))) (𝟙 (Spec (.of ℚ)))
  refine not_isIso_structureModuleUnit_of_not_isIso_appTop g fun hg ↦ ?_
  have hconnS : ConnectedSpace (Spec (.of ℚ)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum ℚ))
  have hconn : ConnectedSpace ↥(Spec (.of ℚ) ⨿ Spec (.of ℚ)) :=
    (Scheme.Hom.connectedSpace_iff_of_isIso_appTop g).mpr hconnS
  have hcompl := AlgebraicGeometry.isCompl_range_inl_inr (Spec (.of ℚ)) (Spec (.of ℚ))
  obtain ⟨p⟩ : Nonempty (Spec (.of ℚ)) := inferInstanceAs (Nonempty (PrimeSpectrum ℚ))
  let i₁ : Spec (.of ℚ) ⟶ Spec (.of ℚ) ⨿ Spec (.of ℚ) := Limits.coprod.inl
  let i₂ : Spec (.of ℚ) ⟶ Spec (.of ℚ) ⨿ Spec (.of ℚ) := Limits.coprod.inr
  obtain ⟨z, hz⟩ := nonempty_inter i₁.isOpenEmbedding.isOpen_range
    i₂.isOpenEmbedding.isOpen_range hcompl.sup_eq_top ⟨i₁ p, p, rfl⟩ ⟨i₂ p, p, rfl⟩
  exact Set.disjoint_left.mp hcompl.disjoint hz.1 hz.2

end Examples

end PaperLib.CategoryTheory.Sheaf
