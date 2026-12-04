/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import TauCeti.CategoryTheory.GradedObject
public import TauCeti.CategoryTheory.GradedObject.Total

/-!
# Left Kan Extensions, Reindexing Coherence, and Shift-Invariant Totalization

Viewing an `I`-graded object in `C` as a discrete diagram `I → C`, contravariant pullback
`CategoryTheory.GradedObject.comap C p` along an index map `p : I → J` admits a left Kan
extension given by the fiberwise coproduct pushforward `CategoryTheory.GradedObject.map C p`.

This module establishes the left Kan extension adjunction `map C p ⊣ comap C p` together with
preadditive and `R`-linear enrichment, proves unconditional collapse along bijections
`e : I ≃ J`, pseudofunctoriality (`id` and composition), and compatibility of `map` with
`single`, proves full faithfulness along injective reindexing maps together with positive and sharp
`[Nontrivial]` failure witnesses on `ModuleCat R`, and establishes Fubini compatibility and
coherent `ℤ`-shift invariance for categorical totalization `CategoryTheory.GradedObject.total`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.GradedObject.mapHomEquiv`,
  `PaperLib.CategoryTheory.GradedObject.mapComapAdjunction`,
  `PaperLib.CategoryTheory.GradedObject.mapAdditive`,
  `PaperLib.CategoryTheory.GradedObject.mapLinear`: objectwise left Kan extension Hom
  equivalence, the global adjunction `map C p ⊣ comap C p`, and additive/`R`-linear functor
  instances.
* `PaperLib.CategoryTheory.GradedObject.cofanMapObjEquiv`,
  `PaperLib.CategoryTheory.GradedObject.cofanMapObjEquivIsColimit`,
  `PaperLib.CategoryTheory.GradedObject.hasMap_equiv`,
  `PaperLib.CategoryTheory.GradedObject.mapObjEquivIso`,
  `PaperLib.CategoryTheory.GradedObject.mapEquivIsoComapSymm`,
  `PaperLib.CategoryTheory.GradedObject.mapObjIdIso`,
  `PaperLib.CategoryTheory.GradedObject.mapIdIso`,
  `PaperLib.CategoryTheory.GradedObject.mapObjCompIso`,
  `PaperLib.CategoryTheory.GradedObject.mapCompIso`: bijection collapse without global coproduct
  assumptions, identity and composition coherences.
* `PaperLib.CategoryTheory.GradedObject.cofanSingleMapObjInj`,
  `PaperLib.CategoryTheory.GradedObject.cofanSingleMapObjDesc`,
  `PaperLib.CategoryTheory.GradedObject.cofanSingleMapObj`,
  `PaperLib.CategoryTheory.GradedObject.cofanSingleMapObjIsColimit`,
  `PaperLib.CategoryTheory.GradedObject.hasMap_singleObj`,
  `PaperLib.CategoryTheory.GradedObject.singleMapObjIso`,
  `PaperLib.CategoryTheory.GradedObject.singleCompMapIso`: single-degree pushforward without
  global coproduct assumptions.
* `PaperLib.CategoryTheory.GradedObject.fullyFaithfulMapOfInjective`: full faithfulness of
  `map C p` along an injective reindexing map `p`.
* `PaperLib.CategoryTheory.GradedObject.mapObjTotalIso`,
  `PaperLib.CategoryTheory.GradedObject.mapCompTotalIso`,
  `PaperLib.CategoryTheory.GradedObject.comapEquivObjTotalIso`,
  `PaperLib.CategoryTheory.GradedObject.comapEquivTotalIso`,
  `PaperLib.CategoryTheory.GradedObject.shiftTranslateEquiv`,
  `PaperLib.CategoryTheory.GradedObject.shiftCompTotalIso`: Fubini totalization isomorphisms
  and `ℤ`-shift invariance of `total`.

## Main results

* `PaperLib.CategoryTheory.GradedObject.hasColimitsOfShape_fiber_comp`: closure of fiberwise
  discrete colimits under composition of index maps.
* `PaperLib.CategoryTheory.GradedObject.hasColimitsOfShape_fiber_of_injective`,
  `PaperLib.CategoryTheory.GradedObject.isIso_mapComapAdjunction_unit_of_injective`,
  `PaperLib.CategoryTheory.GradedObject.full_map_of_injective`,
  `PaperLib.CategoryTheory.GradedObject.faithful_map_of_injective`: invertibility of the
  adjunction unit and full faithfulness along injective reindexing maps.
* `PaperLib.CategoryTheory.GradedObject.full_map_fin_one_to_fin_two`,
  `PaperLib.CategoryTheory.GradedObject.not_full_map_fin_two_to_fin_one`: positive and sharp
  `[Nontrivial]` failure witnesses on `ModuleCat R`.
* `PaperLib.CategoryTheory.GradedObject.shiftCompTotalIso_zero`,
  `PaperLib.CategoryTheory.GradedObject.shiftCompTotalIso_add`: zero-shift and shift-addition
  coherence for `shiftCompTotalIso`.

## References

* S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in
  Mathematics 5, Springer-Verlag, New York, 1998, ISBN 978-0-387-98403-2,
  doi:10.1007/978-1-4757-4721-8, MR1712872, Zbl 0906.18001.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Springer Berlin Heidelberg, 2006,
  doi:10.1007/3-540-27950-4.
-/

public section

open CategoryTheory Category Limits CategoryTheory.GradedObject

namespace PaperLib.CategoryTheory.GradedObject

universe v u

/-! ### 1. Left Kan extension adjunction and linearity -/

section LeftKanAdjunction

variable {I J : Type*} {C : Type*} [Category* C]

/-- Objectwise left Kan extension bijection `(X.mapObj p ⟶ Y) ≃ (X ⟶ (comap C p).obj Y)` for any
`X : GradedObject I C` admitting fiberwise coproducts along `p : I → J`. -/
@[expose] noncomputable def mapHomEquiv {X : GradedObject I C} {Y : GradedObject J C} (p : I → J)
    [HasMap X p] : (X.mapObj p ⟶ Y) ≃ (X ⟶ (comap C p).obj Y) where
  toFun g i := X.ιMapObj p i (p i) rfl ≫ g (p i)
  invFun f j := X.descMapObj p fun i hi ↦ f i ≫ eqToHom (congrArg Y hi)
  left_inv g := hom_ext _ _ fun j ↦ X.mapObj_ext p _ _ fun i hi ↦ by
    subst hi
    simp
  right_inv f := by
    ext i
    simp

lemma mapHomEquiv_def {X : GradedObject I C} {Y : GradedObject J C} (p : I → J)
    [HasMap X p] (g : X.mapObj p ⟶ Y) :
    mapHomEquiv p g = fun i ↦ X.ιMapObj p i (p i) rfl ≫ g (p i) := rfl

@[simp, grind =]
lemma mapHomEquiv_apply {X : GradedObject I C} {Y : GradedObject J C} (p : I → J)
    [HasMap X p] (g : X.mapObj p ⟶ Y) (i : I) :
    mapHomEquiv p g i = X.ιMapObj p i (p i) rfl ≫ g (p i) := rfl

lemma mapHomEquiv_symm_def {X : GradedObject I C} {Y : GradedObject J C} (p : I → J)
    [HasMap X p] (f : X ⟶ (comap C p).obj Y) (j : J) :
    (mapHomEquiv p).symm f j = X.descMapObj p fun i hi ↦ f i ≫ eqToHom (congrArg Y hi) := rfl

@[reassoc (attr := simp), grind =]
lemma ιMapObj_mapHomEquiv_symm {X : GradedObject I C} {Y : GradedObject J C} (p : I → J)
    [HasMap X p] (f : X ⟶ (comap C p).obj Y) (i : I) (j : J) (hi : p i = j) :
    X.ιMapObj p i j hi ≫ (mapHomEquiv p).symm f j = f i ≫ eqToHom (congrArg Y hi) := by
  simp [mapHomEquiv]

section GlobalAdjunction

variable (C)

/-- Left Kan extension adjunction `map C p ⊣ comap C p` along `p : I → J`. -/
@[expose] noncomputable def mapComapAdjunction (p : I → J)
    [∀ j : J, HasColimitsOfShape (Discrete (p ⁻¹' {j})) C] :
    map C p ⊣ comap C p :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦ mapHomEquiv (X := X) (Y := Y) p
      homEquiv_naturality_left_symm := fun {X' X Y} f g ↦
        hom_ext _ _ fun j ↦ X'.mapObj_ext p _ _ fun i hi ↦ by
          change X'.ιMapObj p i j hi ≫ (mapHomEquiv p).symm (f ≫ g) j =
            X'.ιMapObj p i j hi ≫ mapMap f p j ≫ (mapHomEquiv p).symm g j
          simp
      homEquiv_naturality_right := fun {X Y Y'} f g ↦
        hom_ext _ _ fun i ↦ (Category.assoc _ (f (p i)) (g (p i))).symm }

@[simp]
lemma mapComapAdjunction_homEquiv (p : I → J)
    [∀ j : J, HasColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (X : GradedObject I C) (Y : GradedObject J C) :
    (mapComapAdjunction C p).homEquiv X Y = mapHomEquiv p :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) X) Y

@[simp]
lemma mapComapAdjunction_unit_app_apply (p : I → J)
    [∀ j : J, HasColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (X : GradedObject I C) (i : I) :
    (mapComapAdjunction C p).unit.app X i = X.ιMapObj p i (p i) rfl :=
  Category.comp_id (X.ιMapObj p i (p i) rfl)

/-- Composing a fiberwise coproduct inclusion with the counit of `mapComapAdjunction C p` yields
the `eqToHom` identification along `hi : p i = j`. -/
@[reassoc]
lemma ιMapObj_mapComapAdjunction_counit_app (p : I → J)
    [∀ j : J, HasColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (Y : GradedObject J C) (i : I) (j : J) (hi : p i = j) :
    ((comap C p).obj Y).ιMapObj p i j hi ≫ (mapComapAdjunction C p).counit.app Y j =
      eqToHom (congrArg Y hi) := by
  change ((comap C p).obj Y).ιMapObj p i j hi ≫
      (mapHomEquiv p).symm (𝟙 ((comap C p).obj Y)) j = _
  simp

@[simp, reassoc]
lemma ιMapObj_mapComapAdjunction_counit_app' (p : I → J)
    [∀ j : J, HasColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (Y : GradedObject J C) (i : I) (j : J) (hi : p i = j) :
    ιMapObj (fun k ↦ Y (p k)) p i j hi ≫ (mapComapAdjunction C p).counit.app Y j =
      eqToHom (congrArg Y hi) :=
  ιMapObj_mapComapAdjunction_counit_app C p Y i j hi

end GlobalAdjunction

end LeftKanAdjunction

section ZeroMorphisms

variable {I J : Type*} {C : Type*} [Category* C] [HasZeroMorphisms C]

@[scoped simp]
lemma mapMap_zero (X Y : GradedObject I C) (p : I → J) [HasMap X p] [HasMap Y p] :
    mapMap (0 : X ⟶ Y) p = 0 := by ext j i hi; simp

end ZeroMorphisms

section Preadditive

variable {I J : Type*} {C : Type*} [Category* C] [Preadditive C]

@[scoped simp]
lemma mapMap_add {X Y : GradedObject I C} (f g : X ⟶ Y) (p : I → J) [HasMap X p] [HasMap Y p] :
    mapMap (f + g) p = mapMap f p + mapMap g p := by ext j i hi; simp

@[scoped simp]
lemma mapMap_neg {X Y : GradedObject I C} (f : X ⟶ Y) (p : I → J) [HasMap X p] [HasMap Y p] :
    mapMap (-f) p = -mapMap f p := by ext j i hi; simp

@[scoped simp]
lemma mapMap_sub {X Y : GradedObject I C} (f g : X ⟶ Y) (p : I → J) [HasMap X p] [HasMap Y p] :
    mapMap (f - g) p = mapMap f p - mapMap g p := by ext j i hi; simp

section AdditiveInstances

variable (C)

/-- Coproduct pushforward `map C p` is an additive functor on a preadditive category. -/
scoped instance mapAdditive (p : I → J) [∀ j : J, HasColimitsOfShape (Discrete (p ⁻¹' {j})) C] :
    (map C p).Additive where map_add {_ _ f g} := mapMap_add f g p

end AdditiveInstances

end Preadditive

section Linear

variable {R : Type*} [Semiring R] {I J : Type*} {C : Type*} [Category* C]
  [Preadditive C] [Linear R C]

@[scoped simp]
lemma mapMap_smul {X Y : GradedObject I C} (r : R) (f : X ⟶ Y) (p : I → J)
    [HasMap X p] [HasMap Y p] :
    mapMap (r • f) p = r • mapMap f p := by ext j i hi; simp

section LinearInstances

variable (R C)

/-- Coproduct pushforward `map C p` is an `R`-linear functor on an `R`-linear category. -/
scoped instance mapLinear (p : I → J) [∀ j : J, HasColimitsOfShape (Discrete (p ⁻¹' {j})) C] :
    (map C p).Linear R where map_smul {_ _} f r := mapMap_smul r f p

end LinearInstances

end Linear

/-! ### 2. Pseudofunctoriality, bijection collapse, and `single` pushforward -/

section Coherence

section Equiv

variable {I J : Type*} {C : Type*} [Category* C]

private lemma hasColimitsOfShape_discrete_of_unique (α : Type*) (hα : Unique α) :
    HasColimitsOfShape (Discrete α) C where
  has_colimit F := by
    have hT : IsTerminal (⟨hα.default⟩ : Discrete α) :=
      IsTerminal.ofUniqueHom (fun x ↦ Discrete.eqToHom (hα.uniq x.as))
        (fun _ _ ↦ Subsingleton.elim _ _)
    exact HasColimit.mk ⟨_, colimitOfDiagramTerminal hT F⟩

@[instance_reducible]
private def uniqueFiberEquiv (e : I ≃ J) (j : J) : Unique (⇑e ⁻¹' {j}) where
  default := ⟨e.symm j, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (e.apply_symm_apply j))⟩
  uniq x := Subtype.ext ((e.symm_apply_apply x.1).symm.trans
    (congrArg e.symm (Set.mem_singleton_iff.mp x.2)))

@[instance_reducible]
private def uniqueFiberId (i : I) : Unique ((id : I → I) ⁻¹' {i}) where
  default := ⟨i, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl)⟩
  uniq x := Subtype.ext (Set.mem_singleton_iff.mp x.2)

/-- Explicit fiberwise cofan on `X (e.symm j)` for a bijection `e : I ≃ J`. -/
@[expose] def cofanMapObjEquiv (X : GradedObject I C) (e : I ≃ J) (j : J) :
    X.CofanMapObjFun e j :=
  CofanMapObjFun.mk X e j (X (e.symm j)) fun i hi ↦
    eqToHom (congrArg X ((e.symm_apply_apply i).symm.trans (congrArg e.symm hi)))

/-- The singleton fiberwise cofan `cofanMapObjEquiv X e j` is a colimit cofan in any category. -/
@[expose] def cofanMapObjEquivIsColimit (X : GradedObject I C) (e : I ≃ J) (j : J) :
    IsColimit (cofanMapObjEquiv X e j) :=
  Cofan.IsColimit.mk (cofanMapObjEquiv X e j)
    (fun s ↦ s.inj ⟨e.symm j,
      Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (e.apply_symm_apply j))⟩)
    (fun s x ↦ by
      rcases x with ⟨i, hi_mem⟩
      have h : i = e.symm j :=
        (e.symm_apply_apply i).symm.trans (congrArg e.symm (Set.mem_singleton_iff.mp hi_mem))
      subst h
      simp [cofanMapObjEquiv])
    (fun s m hm ↦ by
      have hm₀ := hm ⟨e.symm j,
        Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (e.apply_symm_apply j))⟩
      simp only [cofanMapObjEquiv, CofanMapObjFun.mk, cofan_mk_inj, eqToHom_refl] at hm₀
      exact (Category.id_comp m).symm.trans hm₀)

/-- Every fiber of a bijection `e : I ≃ J` admits discrete colimits in any category `C`. -/
scoped instance hasColimitsOfShape_fiber_equiv (e : I ≃ J) (j : J) :
    HasColimitsOfShape (Discrete (⇑e ⁻¹' {j})) C :=
  hasColimitsOfShape_discrete_of_unique (⇑e ⁻¹' {j}) (uniqueFiberEquiv e j)

/-- Every graded object admits fiberwise coproduct pushforwards along a bijection `e : I ≃ J`. -/
scoped instance hasMap_equiv (X : GradedObject I C) (e : I ≃ J) : HasMap X e :=
  CofanMapObjFun.hasMap X e (cofanMapObjEquiv X e) (cofanMapObjEquivIsColimit X e)

/-- Every fiber of `id : I → I` admits discrete colimits in any category `C`. -/
scoped instance hasColimitsOfShape_fiber_id (i : I) :
    HasColimitsOfShape (Discrete ((id : I → I) ⁻¹' {i})) C :=
  hasColimitsOfShape_discrete_of_unique ((id : I → I) ⁻¹' {i}) (uniqueFiberId i)

/-- Every graded object admits fiberwise coproduct pushforwards along `id : I → I`. -/
scoped instance hasMap_id (X : GradedObject I C) : HasMap X (id : I → I) := inferInstance

/-- Canonical isomorphism `X.mapObj e ≅ (comap C e.symm).obj X` along a bijection `e : I ≃ J`. -/
@[expose] noncomputable def mapObjEquivIso (X : GradedObject I C) (e : I ≃ J) [HasMap X e] :
    X.mapObj e ≅ (comap C e.symm).obj X where
  hom j := X.descMapObj e fun i hi ↦
    eqToHom (congrArg X ((e.symm_apply_apply i).symm.trans (congrArg e.symm hi)))
  inv j := X.ιMapObj e (e.symm j) j (e.apply_symm_apply j)
  hom_inv_id := hom_ext _ _ fun j ↦ X.mapObj_ext e _ _ fun i hi ↦ by
    have h : i = e.symm j := (e.symm_apply_apply i).symm.trans (congrArg e.symm hi)
    subst h
    simp
  inv_hom_id := hom_ext _ _ fun j ↦ by simp

@[reassoc (attr := simp)]
lemma ιMapObj_mapObjEquivIso_hom (X : GradedObject I C) (e : I ≃ J) [HasMap X e]
    (i : I) (j : J) (hi : e i = j) :
    X.ιMapObj e i j hi ≫ (mapObjEquivIso X e).hom j =
      eqToHom (congrArg X ((e.symm_apply_apply i).symm.trans (congrArg e.symm hi))) := by
  simp [mapObjEquivIso]

@[simp]
lemma mapObjEquivIso_inv_apply (X : GradedObject I C) (e : I ≃ J) [HasMap X e] (j : J) :
    (mapObjEquivIso X e).inv j = X.ιMapObj e (e.symm j) j (e.apply_symm_apply j) := rfl

/-- Canonical isomorphism `X.mapObj id ≅ X` in any category `C`. -/
@[expose] noncomputable def mapObjIdIso (X : GradedObject I C) [HasMap X (id : I → I)] :
    X.mapObj (id : I → I) ≅ X where
  hom j := X.descMapObj (id : I → I) fun i hi ↦ eqToHom (congrArg X hi)
  inv j := X.ιMapObj (id : I → I) j j rfl
  hom_inv_id := hom_ext _ _ fun j ↦ X.mapObj_ext (id : I → I) _ _ fun i hi ↦ by
    change i = j at hi
    subst hi
    simp
  inv_hom_id := hom_ext _ _ fun j ↦ by simp

@[reassoc (attr := simp)]
lemma ιMapObj_mapObjIdIso_hom (X : GradedObject I C) [HasMap X (id : I → I)]
    (i j : I) (hi : (id : I → I) i = j) :
    X.ιMapObj (id : I → I) i j hi ≫ (mapObjIdIso X).hom j = eqToHom (congrArg X hi) := by
  simp [mapObjIdIso]

@[simp]
lemma mapObjIdIso_inv_apply (X : GradedObject I C) [HasMap X (id : I → I)] (j : I) :
    (mapObjIdIso X).inv j = X.ιMapObj (id : I → I) j j rfl := rfl

section EquivFunctors

variable (C)

/-- Along a bijection `e : I ≃ J`, the coproduct pushforward `map C e` collapses to
`comap C e.symm` in any category `C`. -/
@[expose, simps! hom_app inv_app] noncomputable def mapEquivIsoComapSymm (e : I ≃ J) :
    map C (e : I → J) ≅ comap C e.symm :=
  NatIso.ofComponents (fun X ↦ mapObjEquivIso X e) fun {X Y} f ↦
    hom_ext _ _ fun j ↦ X.mapObj_ext e _ _ fun i hi ↦ by
      have h : i = e.symm j := (e.symm_apply_apply i).symm.trans (congrArg e.symm hi)
      subst h
      change X.ιMapObj e (e.symm j) j hi ≫ mapMap f e j ≫ (mapObjEquivIso Y e).hom j =
        X.ιMapObj e (e.symm j) j hi ≫ (mapObjEquivIso X e).hom j ≫ f (e.symm j)
      simp

/-- Along `id : I → I`, `map C id` is canonically naturally isomorphic to
`𝟭 (GradedObject I C)`. -/
@[expose, simps! hom_app inv_app] noncomputable def mapIdIso (I : Type*) :
    map C (id : I → I) ≅ 𝟭 (GradedObject I C) :=
  NatIso.ofComponents (fun X ↦ mapObjIdIso X) fun {X Y} f ↦
    hom_ext _ _ fun j ↦ X.mapObj_ext (id : I → I) _ _ fun i hi ↦ by
      change i = j at hi
      subst hi
      change X.ιMapObj (id : I → I) i i rfl ≫
          mapMap f (id : I → I) i ≫ (mapObjIdIso Y).hom i =
        X.ιMapObj (id : I → I) i i rfl ≫ (mapObjIdIso X).hom i ≫ f i
      simp

end EquivFunctors

end Equiv

section Comp

variable {I J K : Type*} {C : Type*} [Category* C]

private def fiberCompEquiv (p : I → J) (q : J → K) (k : K) :
    (q ∘ p) ⁻¹' {k} ≃ Σ j : q ⁻¹' {k}, p ⁻¹' {j.1} where
  toFun x := ⟨⟨p x.1, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr
    (Set.mem_singleton_iff.mp x.2))⟩,
    ⟨x.1, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl)⟩⟩
  invFun y := ⟨y.2.1, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (by
    dsimp [Function.comp]
    rw [Set.mem_singleton_iff.mp y.2.2, Set.mem_singleton_iff.mp y.1.2]))⟩
  left_inv _ := Subtype.ext rfl
  right_inv := fun ⟨⟨j, _⟩, ⟨i, hi⟩⟩ ↦ by
    have h : p i = j := Set.mem_singleton_iff.mp hi
    subst h
    rfl

/-- If `C` admits discrete colimits over all fibers of `p : I → J` and of `q : J → K`, then `C`
admits discrete colimits over all fibers of `q ∘ p`. -/
lemma hasColimitsOfShape_fiber_comp (p : I → J) (q : J → K)
    [∀ j : J, HasColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    [∀ k : K, HasColimitsOfShape (Discrete (q ⁻¹' {k})) C] (k : K) :
    HasColimitsOfShape (Discrete ((q ∘ p) ⁻¹' {k})) C where
  has_colimit F := by
    let e := fiberCompEquiv p q k
    let g : (j : q ⁻¹' {k}) → p ⁻¹' {j.1} → C := fun j i ↦ F.obj ⟨e.symm ⟨j, i⟩⟩
    have hSigma :
        HasColimit (Discrete.functor (fun y : Σ j : q ⁻¹' {k}, p ⁻¹' {j.1} ↦ g y.1 y.2)) :=
      ⟨⟨_, Cofan.isColimitTrans (colimit.cocone (Discrete.functor fun j : q ⁻¹' {k} ↦ ∐ g j))
        (colimit.isColimit _) (fun j i ↦ Sigma.ι (g j) i) (fun j ↦ coproductIsCoproduct (g j))⟩⟩
    have α : Discrete.functor (F.obj ∘ Discrete.mk) ≅
        (Discrete.equivalence e).functor ⋙
          Discrete.functor (fun y : Σ j : q ⁻¹' {k}, p ⁻¹' {j.1} ↦ g y.1 y.2) :=
      Discrete.natIso fun ⟨x⟩ ↦ eqToIso (by dsimp [g]; rw [e.symm_apply_apply])
    have : HasColimit (Discrete.functor (F.obj ∘ Discrete.mk)) :=
      hasColimit_of_iso α
    exact hasColimit_of_iso Discrete.natIsoFunctor

/-- Objectwise composition isomorphism `(X.mapObj p).mapObj q ≅ X.mapObj (q ∘ p)`. -/
@[expose] noncomputable def mapObjCompIso (X : GradedObject I C) (p : I → J) (q : J → K)
    [HasMap X p] [HasMap (X.mapObj p) q] [HasMap X (q ∘ p)] :
    (X.mapObj p).mapObj q ≅ X.mapObj (q ∘ p) where
  hom k := (X.mapObj p).descMapObj q fun j hj ↦
    X.descMapObj p fun i hi ↦ X.ιMapObj (q ∘ p) i k (by dsimp; rw [hi, hj])
  inv k := X.descMapObj (q ∘ p) fun i hi ↦
    X.ιMapObj p i (p i) rfl ≫ (X.mapObj p).ιMapObj q (p i) k hi
  hom_inv_id := hom_ext _ _ fun k ↦
    (X.mapObj p).mapObj_ext q _ _ fun j hj ↦
      X.mapObj_ext p _ _ fun i hi ↦ by
        subst hi
        subst hj
        simp
  inv_hom_id := hom_ext _ _ fun k ↦
    X.mapObj_ext (q ∘ p) _ _ fun i hi ↦ by
      subst hi
      simp

@[reassoc (attr := simp)]
lemma ιMapObj_ιMapObj_mapObjCompIso_hom (X : GradedObject I C) (p : I → J) (q : J → K)
    [HasMap X p] [HasMap (X.mapObj p) q] [HasMap X (q ∘ p)]
    (i : I) (j : J) (k : K) (hij : p i = j) (hjk : q j = k) :
    X.ιMapObj p i j hij ≫ (X.mapObj p).ιMapObj q j k hjk ≫ (mapObjCompIso X p q).hom k =
      X.ιMapObj (q ∘ p) i k (by dsimp; rw [hij, hjk]) := by
  subst hij
  subst hjk
  simp [mapObjCompIso]

@[reassoc (attr := simp)]
lemma ιMapObj_mapObjCompIso_inv (X : GradedObject I C) (p : I → J) (q : J → K)
    [HasMap X p] [HasMap (X.mapObj p) q] [HasMap X (q ∘ p)]
    (i : I) (k : K) (hik : (q ∘ p) i = k) :
    X.ιMapObj (q ∘ p) i k hik ≫ (mapObjCompIso X p q).inv k =
      X.ιMapObj p i (p i) rfl ≫ (X.mapObj p).ιMapObj q (p i) k hik := by
  simp [mapObjCompIso]

section CompFunctors

variable (C)

/-- Pseudofunctorial composition isomorphism `map C p ⋙ map C q ≅ map C (q ∘ p)`. -/
@[expose, simps! hom_app inv_app] noncomputable def mapCompIso (p : I → J) (q : J → K)
    [∀ j : J, HasColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    [∀ k : K, HasColimitsOfShape (Discrete (q ⁻¹' {k})) C]
    [∀ k : K, HasColimitsOfShape (Discrete ((q ∘ p) ⁻¹' {k})) C] :
    map C p ⋙ map C q ≅ map C (q ∘ p) :=
  NatIso.ofComponents (fun X ↦ mapObjCompIso X p q) fun {X Y} f ↦
    hom_ext _ _ fun k ↦ (X.mapObj p).mapObj_ext q _ _ fun j hj ↦
      X.mapObj_ext p _ _ fun i hi ↦ by
        subst hi
        subst hj
        change X.ιMapObj p i (p i) rfl ≫ (X.mapObj p).ιMapObj q (p i) (q (p i)) rfl ≫
            mapMap (mapMap f p) q (q (p i)) ≫ (mapObjCompIso Y p q).hom (q (p i)) =
          X.ιMapObj p i (p i) rfl ≫ (X.mapObj p).ιMapObj q (p i) (q (p i)) rfl ≫
            (mapObjCompIso X p q).hom (q (p i)) ≫ mapMap f (q ∘ p) (q (p i))
        simp

end CompFunctors

end Comp

section Single

variable {I J : Type*} {C : Type*} [Category* C] [HasInitial C] [DecidableEq I]

section WithDecidableEqJ

variable [DecidableEq J]

/-- Fiberwise injection `((single i).obj A) i' ⟶ ((single (p i)).obj A) j` for `p i' = j`. -/
@[expose] noncomputable def cofanSingleMapObjInj (p : I → J) (i : I) (A : C) (j : J)
    (i' : I) (hi' : p i' = j) : ((single i).obj A) i' ⟶ ((single (p i)).obj A) j :=
  if h : i' = i then
    (singleObjApplyIsoOfEq i A i' h).hom ≫
      (singleObjApplyIsoOfEq (p i) A j (hi'.symm.trans (congrArg p h))).inv
  else
    (isInitialSingleObjApply i A i' h).to (((single (p i)).obj A) j)

/-- Descent map `((single (p i)).obj A) j ⟶ s.pt` out of a fiberwise cofan `s`. -/
@[expose] noncomputable def cofanSingleMapObjDesc (p : I → J) (i : I) (A : C) (j : J)
    (s : ((single i).obj A).CofanMapObjFun p j) :
    ((single (p i)).obj A) j ⟶ s.pt :=
  if hj : j = p i then
    (singleObjApplyIsoOfEq (p i) A j hj).hom ≫
      (singleObjApplyIso i A).inv ≫
        s.inj ⟨i, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hj.symm)⟩
  else
    (isInitialSingleObjApply (p i) A j hj).to s.pt

/-- Explicit fiberwise cofan for `((single i).obj A).mapObjFun p j` with cocone point
`((single (p i)).obj A) j`, constructed without global coproduct assumptions on `C`. -/
@[expose] noncomputable def cofanSingleMapObj (p : I → J) (i : I) (A : C) (j : J) :
    ((single i).obj A).CofanMapObjFun p j :=
  CofanMapObjFun.mk ((single i).obj A) p j (((single (p i)).obj A) j)
    (cofanSingleMapObjInj p i A j)

@[simp]
lemma cofanSingleMapObj_pt (p : I → J) (i : I) (A : C) (j : J) :
    (cofanSingleMapObj p i A j).pt = ((single (p i)).obj A) j := rfl

@[simp]
lemma cofanSingleMapObj_inj (p : I → J) (i : I) (A : C) (j : J) (x : p ⁻¹' {j}) :
    (cofanSingleMapObj p i A j).inj x =
      cofanSingleMapObjInj p i A j x.1 (Set.mem_singleton_iff.mp x.2) := rfl

/-- `cofanSingleMapObj p i A j` is a colimit cofan in any category with an initial object. -/
@[expose] noncomputable def cofanSingleMapObjIsColimit (p : I → J) (i : I) (A : C) (j : J) :
    IsColimit (cofanSingleMapObj p i A j) :=
  Cofan.IsColimit.mk (cofanSingleMapObj p i A j)
    (cofanSingleMapObjDesc p i A j)
    (fun s x ↦ by
      rcases x with ⟨i', hi'_mem⟩
      have hi' : p i' = j := Set.mem_singleton_iff.mp hi'_mem
      by_cases h : i' = i
      · subst h
        have hj : j = p i' := hi'.symm
        have hinj : cofanSingleMapObjInj p i' A j i' hi' =
            (singleObjApplyIso i' A).hom ≫ (singleObjApplyIsoOfEq (p i') A j hj).inv :=
          dite_eq_left rfl
        have hdesc : cofanSingleMapObjDesc p i' A j s =
            (singleObjApplyIsoOfEq (p i') A j hj).hom ≫ (singleObjApplyIso i' A).inv ≫
              s.inj ⟨i', hi'_mem⟩ :=
          dite_eq_left hj
        change cofanSingleMapObjInj p i' A j i' hi' ≫ cofanSingleMapObjDesc p i' A j s = _
        rw [hinj, hdesc]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
      · exact (isInitialSingleObjApply i A i' h).hom_ext _ _)
    (fun s m hm ↦ by
      by_cases hj : j = p i
      · subst hj
        change ((single (p i)).obj A) (p i) ⟶ s.pt at m
        have hm_i : cofanSingleMapObjInj p i A (p i) i rfl ≫ m =
            s.inj ⟨i, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl)⟩ :=
          hm ⟨i, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl)⟩
        have hinj : cofanSingleMapObjInj p i A (p i) i rfl =
            (singleObjApplyIso i A).hom ≫ (singleObjApplyIso (p i) A).inv :=
          dite_eq_left rfl
        have hdesc : cofanSingleMapObjDesc p i A (p i) s =
            (singleObjApplyIso (p i) A).hom ≫ (singleObjApplyIso i A).inv ≫
              s.inj ⟨i, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl)⟩ :=
          dite_eq_left rfl
        rw [hinj] at hm_i
        change m = cofanSingleMapObjDesc p i A (p i) s
        rw [hdesc, ← hm_i]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
      · exact (isInitialSingleObjApply (p i) A j hj).hom_ext _ _)

end WithDecidableEqJ

/-- Any single-degree object `(single i).obj A` admits fiberwise coproduct pushforwards along an
arbitrary map `p : I → J` without global coproduct assumptions on `C`. -/
scoped instance hasMap_singleObj (p : I → J) (i : I) (A : C) : HasMap ((single i).obj A) p := by
  classical
  exact CofanMapObjFun.hasMap _ p (cofanSingleMapObj p i A) (cofanSingleMapObjIsColimit p i A)

variable [DecidableEq J]

/-- Canonical isomorphism `((single i).obj A).mapObj p ≅ (single (p i)).obj A`. -/
@[expose] noncomputable def singleMapObjIso (p : I → J) (i : I) (A : C)
    [HasMap ((single i).obj A) p] :
    ((single i).obj A).mapObj p ≅ (single (p i)).obj A :=
  isoMk _ _ fun j ↦ ((cofanSingleMapObj p i A j).iso (cofanSingleMapObjIsColimit p i A j)).symm

@[reassoc (attr := simp)]
lemma ιMapObj_singleMapObjIso_hom (p : I → J) (i : I) (A : C) [HasMap ((single i).obj A) p] :
    ((single i).obj A).ιMapObj p i (p i) rfl ≫ (singleMapObjIso p i A).hom (p i) =
      (singleObjApplyIso i A).hom ≫ (singleObjApplyIso (p i) A).inv := by
  have h := CofanMapObjFun.ιMapObj_iso_inv (cofanSingleMapObjIsColimit p i A (p i)) i rfl
  exact h.trans (dite_eq_left rfl)

@[simp]
lemma singleMapObjIso_inv_apply (p : I → J) (i : I) (A : C) [HasMap ((single i).obj A) p] :
    (singleMapObjIso p i A).inv (p i) =
      (singleObjApplyIso (p i) A).hom ≫ (singleObjApplyIso i A).inv ≫
        ((single i).obj A).ιMapObj p i (p i) rfl := by
  rw [← cancel_mono ((singleMapObjIso p i A).hom (p i)), Iso.inv_hom_id_eval,
    Category.assoc, Category.assoc, ιMapObj_singleMapObjIso_hom,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id]

section SingleFunctor

variable (C)

/-- Pushforward of `single i` along `p : I → J` is canonically isomorphic to `single (p i)`. -/
@[expose, simps! hom_app inv_app] noncomputable def singleCompMapIso (p : I → J)
    [∀ j : J, HasColimitsOfShape (Discrete (p ⁻¹' {j})) C] (i : I) :
    single i ⋙ map C p ≅ single (p i) :=
  NatIso.ofComponents (fun A ↦ singleMapObjIso p i A) fun {A B} f ↦
    hom_ext _ _ fun j ↦ ((single i).obj A).mapObj_ext p _ _ fun i' hi' ↦ by
      by_cases h : i' = i
      · subst h
        subst hi'
        change ((single i').obj A).ιMapObj p i' (p i') rfl ≫
            mapMap ((single i').map f) p (p i') ≫ (singleMapObjIso p i' B).hom (p i') =
          ((single i').obj A).ιMapObj p i' (p i') rfl ≫
            (singleMapObjIso p i' A).hom (p i') ≫ (single (p i')).map f (p i')
        simp
      · exact (isInitialSingleObjApply i A i' h).hom_ext _ _

end SingleFunctor

end Single

end Coherence

/-! ### 3. Full faithfulness along injective reindexing and necessity witnesses -/

section Injective

section General

variable {I J : Type*} {C : Type*} [Category* C]

/-- In a category with an initial object, every fiber of an injective map `p : I → J` admits
discrete colimits (since each fiber is either empty or a singleton). -/
lemma hasColimitsOfShape_fiber_of_injective [HasInitial C] {p : I → J}
    (hp : Function.Injective p) (j : J) :
    HasColimitsOfShape (Discrete (p ⁻¹' {j})) C := by
  by_cases hj : ∃ i : I, p i = j
  · obtain ⟨i, hi⟩ := hj
    have hU : Unique (p ⁻¹' {j}) :=
      { default := ⟨i, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hi)⟩
        uniq := fun x ↦ Subtype.ext (hp ((Set.mem_singleton_iff.mp x.2).trans hi.symm)) }
    exact hasColimitsOfShape_discrete_of_unique (p ⁻¹' {j}) hU
  · have : IsEmpty (p ⁻¹' {j}) := ⟨fun x ↦ hj ⟨x.1, Set.mem_singleton_iff.mp x.2⟩⟩
    exact hasColimitsOfShape_of_equivalence
      (equivalenceOfIsEmpty (Discrete.{0} PEmpty) (Discrete (p ⁻¹' {j})))

/-- When `p : I → J` is injective, the fiberwise coproduct inclusion
`X.ιMapObj p i (p i) rfl : X i ⟶ X.mapObj p (p i)` is an isomorphism. -/
lemma isIso_ιMapObj_of_injective (X : GradedObject I C) {p : I → J} [HasMap X p]
    (hp : Function.Injective p) (i : I) :
    IsIso (X.ιMapObj p i (p i) rfl) :=
  ⟨⟨X.descMapObj p fun i' hi' ↦ eqToHom (congrArg X (hp hi')),
    by simp,
    by
      refine X.mapObj_ext p _ _ fun i' hi' ↦ ?_
      obtain rfl := hp hi'
      simp⟩⟩

section InjectiveFunctors

variable (C)

/-- Along an injective map `p : I → J`, each component of the unit of `mapComapAdjunction C p` is
an isomorphism. -/
lemma isIso_mapComapAdjunction_unit_app_of_injective {p : I → J}
    [∀ j : J, HasColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (hp : Function.Injective p) (X : GradedObject I C) :
    IsIso ((mapComapAdjunction C p).unit.app X) := by
  have : ∀ i : I, IsIso ((mapComapAdjunction C p).unit.app X i) := fun i ↦ by
    rw [mapComapAdjunction_unit_app_apply]
    exact isIso_ιMapObj_of_injective X hp i
  exact isIso_of_isIso_apply ((mapComapAdjunction C p).unit.app X)

/-- Along an injective map `p : I → J`, the unit of `mapComapAdjunction C p` is a natural
isomorphism. -/
lemma isIso_mapComapAdjunction_unit_of_injective {p : I → J}
    [∀ j : J, HasColimitsOfShape (Discrete (p ⁻¹' {j})) C] (hp : Function.Injective p) :
    IsIso (mapComapAdjunction C p).unit := by
  have := isIso_mapComapAdjunction_unit_app_of_injective C hp
  exact NatIso.isIso_of_isIso_app _

/-- Along an injective map `p : I → J`, the coproduct pushforward `map C p` is fully faithful. -/
@[expose] noncomputable def fullyFaithfulMapOfInjective {p : I → J}
    [∀ j : J, HasColimitsOfShape (Discrete (p ⁻¹' {j})) C] (hp : Function.Injective p) :
    (map C p).FullyFaithful := by
  have := isIso_mapComapAdjunction_unit_of_injective C hp
  exact (mapComapAdjunction C p).fullyFaithfulLOfIsIsoUnit

/-- Along an injective map `p : I → J`, `map C p` is full. -/
lemma full_map_of_injective {p : I → J} [∀ j : J, HasColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (hp : Function.Injective p) : (map C p).Full :=
  (fullyFaithfulMapOfInjective C hp).full

/-- Along an injective map `p : I → J`, `map C p` is faithful. -/
lemma faithful_map_of_injective {p : I → J} [∀ j : J, HasColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (hp : Function.Injective p) : (map C p).Faithful :=
  (fullyFaithfulMapOfInjective C hp).faithful

end InjectiveFunctors

end General

section ModuleWitness

variable (R : Type u) [Ring R]

/-- Positive witness: along `Fin.castSucc : Fin 1 → Fin 2`, `map (ModuleCat R)` is full. -/
theorem full_map_fin_one_to_fin_two :
    (map (ModuleCat.{u} R) (Fin.castSucc : Fin 1 → Fin 2)).Full :=
  full_map_of_injective (ModuleCat.{u} R) (Fin.castSucc_injective 1)

/-- Necessity of injectivity: over any nontrivial ring `R`, the coproduct pushforward along the
non-injective folding map `fun _ : Fin 2 ↦ (0 : Fin 1)` on `ModuleCat R` is not full (the swap
endomorphism of `(R, R)` does not preserve summands). -/
theorem not_full_map_fin_two_to_fin_one [Nontrivial R] :
    ¬ (map (ModuleCat.{u} R) (fun _ : Fin 2 ↦ (0 : Fin 1))).Full := by
  intro hFull
  let p : Fin 2 → Fin 1 := fun _ ↦ 0
  let M : ModuleCat.{u} R := ModuleCat.of R R
  let X : GradedObject (Fin 2) (ModuleCat.{u} R) := fun _ ↦ M
  let swapMor : X.mapObj p ⟶ X.mapObj p :=
    fun j ↦ X.descMapObj p fun i _ ↦
      X.ιMapObj p (if i = 0 then 1 else 0) j (Subsingleton.elim _ j)
  let proj₁ : X.mapObj p 0 ⟶ M :=
    X.descMapObj p fun i _ ↦ if i = 0 then 0 else 𝟙 M
  obtain ⟨f, hf⟩ := hFull.map_surjective swapMor
  have h0 : mapMap f p 0 = swapMor 0 := congrArg (fun g ↦ g 0) hf
  have hL : X.ιMapObj p 0 0 rfl ≫ mapMap f p 0 ≫ proj₁ = 0 := by
    rw [ι_mapMap_assoc]
    have hι0 : X.ιMapObj p 0 0 rfl ≫ proj₁ = 0 := by simp [proj₁]
    rw [hι0, comp_zero]
  have hR : X.ιMapObj p 0 0 rfl ≫ mapMap f p 0 ≫ proj₁ = 𝟙 M := by
    rw [h0]
    have hswap : X.ιMapObj p 0 0 rfl ≫ swapMor 0 = X.ιMapObj p 1 0 rfl := by
      dsimp [swapMor]
      simp
    rw [← Category.assoc, hswap]
    simp [proj₁]
  have hid : (𝟙 M : M ⟶ M) = 0 := hR.symm.trans hL
  have hone : (1 : R) = 0 := by
    simpa using congrArg (fun g : M ⟶ M ↦ g.hom (1 : R)) hid
  exact one_ne_zero hone

end ModuleWitness

end Injective

/-! ### 4. Fubini totalization compatibility and general shift invariance -/

section Total

variable {I J : Type} (C : Type u) [Category.{v} C] [HasCoproducts.{0} C]

section Helpers

variable {C}

private lemma eqToHom_ιTotal_apply {Y : GradedObject J C} {j j' : J} (hj : j' = j)
    (hY : Y j = Y j') : eqToHom hY ≫ ιTotal Y j' = ιTotal Y j := by subst hj; simp

private lemma eqToHom_ιTotal_comap_apply (e : I ≃ J) {Y : GradedObject J C} {i k : I}
    (hk : k = i) (hY : Y (e i) = Y (e k)) :
    eqToHom hY ≫ ιTotal ((comap C e).obj Y) k = ιTotal ((comap C e).obj Y) i := by
  subst hk; simp

end Helpers

/-- Objectwise Fubini isomorphism `(total J C).obj (X.mapObj p) ≅ (total I C).obj X`. -/
@[expose] noncomputable def mapObjTotalIso (p : I → J) (X : GradedObject I C) :
    (total J C).obj (X.mapObj p) ≅ (total I C).obj X where
  hom := descTotal (X := X.mapObj p) fun j ↦ X.descMapObj p fun i _ ↦ ιTotal X i
  inv := descTotal (X := X) fun i ↦
    X.ιMapObj p i (p i) rfl ≫ ιTotal (X.mapObj p) (p i)
  hom_inv_id := total_hom_ext fun j ↦ X.mapObj_ext p _ _ fun i hi ↦ by
    subst hi
    rw [Category.comp_id, ← Category.assoc (ιTotal (X.mapObj p) (p i)), ιTotal_descTotal,
      ι_descMapObj_assoc, ιTotal_descTotal]
  inv_hom_id := total_hom_ext fun i ↦ by
    rw [Category.comp_id, ← Category.assoc (ιTotal X i), ιTotal_descTotal, Category.assoc,
      ιTotal_descTotal, ι_descMapObj]

/-- Fubini totalization isomorphism `map C p ⋙ total J C ≅ total I C` along `p : I → J`. -/
@[expose] noncomputable def mapCompTotalIso (p : I → J) :
    map C p ⋙ total J C ≅ total I C :=
  NatIso.ofComponents (mapObjTotalIso C p) fun {X Y} f ↦
    total_hom_ext fun _ ↦ X.mapObj_ext p _ _ fun i hi ↦ by
      subst hi
      change X.ιMapObj p i (p i) rfl ≫ ιTotal (X.mapObj p) (p i) ≫
          (total J C).map (mapMap f p) ≫ (mapObjTotalIso C p Y).hom =
        X.ιMapObj p i (p i) rfl ≫ ιTotal (X.mapObj p) (p i) ≫
          (mapObjTotalIso C p X).hom ≫ (total I C).map f
      simp [mapObjTotalIso]

lemma mapCompTotalIso_hom_app_def (p : I → J) (X : GradedObject I C) :
    (mapCompTotalIso C p).hom.app X = (mapObjTotalIso C p X).hom := rfl

lemma mapCompTotalIso_inv_app_def (p : I → J) (X : GradedObject I C) :
    (mapCompTotalIso C p).inv.app X = (mapObjTotalIso C p X).inv := rfl

@[reassoc (attr := simp)]
lemma ιMapObj_ιTotal_mapCompTotalIso_hom (p : I → J) (X : GradedObject I C) (i : I) :
    X.ιMapObj p i (p i) rfl ≫ ιTotal (X.mapObj p) (p i) ≫ (mapCompTotalIso C p).hom.app X =
      ιTotal X i := by
  change X.ιMapObj p i (p i) rfl ≫ ιTotal (X.mapObj p) (p i) ≫
      descTotal (X := X.mapObj p) (fun _ ↦ X.descMapObj p fun i' _ ↦ ιTotal X i') = _
  rw [ιTotal_descTotal, ι_descMapObj]

@[reassoc (attr := simp)]
lemma ιTotal_mapCompTotalIso_inv (p : I → J) (X : GradedObject I C) (i : I) :
    ιTotal X i ≫ (mapCompTotalIso C p).inv.app X =
      X.ιMapObj p i (p i) rfl ≫ ιTotal (X.mapObj p) (p i) :=
  ιTotal_descTotal (fun i' ↦ X.ιMapObj p i' (p i') rfl ≫ ιTotal (X.mapObj p) (p i')) i

/-- Objectwise bijection invariance isomorphism for `total`. -/
@[expose] noncomputable def comapEquivObjTotalIso (e : I ≃ J) (Y : GradedObject J C) :
    (total I C).obj ((comap C e).obj Y) ≅ (total J C).obj Y where
  hom := descTotal (X := (comap C e).obj Y) fun i ↦ ιTotal Y (e i)
  inv := descTotal (X := Y) fun j ↦
    eqToHom (congrArg Y (e.apply_symm_apply j).symm) ≫
      ιTotal ((comap C e).obj Y) (e.symm j)
  hom_inv_id := total_hom_ext fun i ↦ by
    rw [Category.comp_id, ← Category.assoc (ιTotal ((comap C e).obj Y) i),
      ιTotal_descTotal, ιTotal_descTotal]
    exact eqToHom_ιTotal_comap_apply e (e.symm_apply_apply i)
      (congrArg Y (e.apply_symm_apply (e i)).symm)
  inv_hom_id := total_hom_ext fun j ↦ by
    rw [Category.comp_id, ← Category.assoc (ιTotal Y j),
      ιTotal_descTotal, Category.assoc, ιTotal_descTotal]
    exact eqToHom_ιTotal_apply (e.apply_symm_apply j)
      (congrArg Y (e.apply_symm_apply j).symm)

/-- Bijection invariance of totalization: `comap C e ⋙ total I C ≅ total J C` for `e : I ≃ J`. -/
@[expose] noncomputable def comapEquivTotalIso (e : I ≃ J) :
    comap C e ⋙ total I C ≅ total J C :=
  NatIso.ofComponents (comapEquivObjTotalIso C e) fun {Y Y'} f ↦
    total_hom_ext fun i ↦ by
      change ιTotal ((comap C e).obj Y) i ≫
          (total I C).map ((comap C e).map f) ≫ (comapEquivObjTotalIso C e Y').hom =
        ιTotal ((comap C e).obj Y) i ≫ (comapEquivObjTotalIso C e Y).hom ≫ (total J C).map f
      simp [comapEquivObjTotalIso]

lemma comapEquivTotalIso_hom_app_def (e : I ≃ J) (Y : GradedObject J C) :
    (comapEquivTotalIso C e).hom.app Y = (comapEquivObjTotalIso C e Y).hom := rfl

lemma comapEquivTotalIso_inv_app_def (e : I ≃ J) (Y : GradedObject J C) :
    (comapEquivTotalIso C e).inv.app Y = (comapEquivObjTotalIso C e Y).inv := rfl

@[reassoc (attr := simp)]
lemma ιTotal_comapEquivTotalIso_hom (e : I ≃ J) (Y : GradedObject J C) (i : I) :
    ιTotal ((comap C e).obj Y) i ≫ (comapEquivTotalIso C e).hom.app Y = ιTotal Y (e i) :=
  ιTotal_descTotal (X := (comap C e).obj Y) (fun i' ↦ ιTotal Y (e i')) i

@[reassoc (attr := simp)]
lemma ιTotal_comapEquivTotalIso_inv (e : I ≃ J) (Y : GradedObject J C) (j : J) :
    ιTotal Y j ≫ (comapEquivTotalIso C e).inv.app Y =
      eqToHom (congrArg Y (e.apply_symm_apply j).symm) ≫
        ιTotal ((comap C e).obj Y) (e.symm j) :=
  ιTotal_descTotal (X := Y)
    (fun j' ↦ eqToHom (congrArg Y (e.apply_symm_apply j').symm) ≫
      ιTotal ((comap C e).obj Y) (e.symm j')) j

section Shift

variable {β : Type*} [AddCommGroup β]

omit C in
/-- Translation by `n • s` on an additive commutative group `β` as a bijection `β ≃ β`,
definitionally matching `shiftFunctor (GradedObjectWithShift s C) n`. -/
@[expose, simps]
def shiftTranslateEquiv (s : β) (n : ℤ) : β ≃ β where
  toFun b := b + n • s
  invFun b := b - n • s
  left_inv b := add_sub_cancel_right b (n • s)
  right_inv b := sub_add_cancel b (n • s)

omit [HasCoproducts.{0} C] in
/-- Component formula for the zero-shift isomorphism on `GradedObjectWithShift s C`. -/
lemma shiftFunctorZero_hom_app_apply (s : β) (X : GradedObjectWithShift s C) (t : β) :
    (shiftFunctorZero (GradedObjectWithShift s C) ℤ).hom.app X t =
      eqToHom (congrArg X (by simp)) := by
  change ((comapEq C _ ≪≫ Pi.comapId β fun _ ↦ C).hom.app X) t = _
  simp

omit [HasCoproducts.{0} C] in
/-- Component formula for the shift-addition isomorphism on `GradedObjectWithShift s C`. -/
lemma shiftFunctorAdd_hom_app_apply (s : β) (m n : ℤ) (X : GradedObjectWithShift s C) (t : β) :
    (shiftFunctorAdd (GradedObjectWithShift s C) m n).hom.app X t =
      eqToHom (congrArg X (show t + (m + n) • s = t + n • s + m • s by
        rw [add_comm m n, add_zsmul, add_assoc])) := by
  have hfn : (fun b : β ↦ b + (m + n) • s) = (fun b : β ↦ (b + n • s) + m • s) := by
    ext b
    rw [add_comm m n, add_zsmul, add_assoc]
  change ((comapEq C hfn ≪≫
    (Pi.comapComp (fun _ : β ↦ C) (fun b : β ↦ b + n • s)
      (fun b : β ↦ b + m • s)).symm).hom.app X) t = _
  simp

end Shift

section ShiftTotal

variable {β : Type} [AddCommGroup β]

/-- General shift invariance of totalization on `GradedObjectWithShift s C`:
`shiftFunctor (GradedObjectWithShift s C) n ⋙ total β C ≅ total β C`. -/
@[expose] noncomputable def shiftCompTotalIso (s : β) (n : ℤ) :
    shiftFunctor (GradedObjectWithShift s C) n ⋙ total β C ≅ total β C :=
  comapEquivTotalIso C (shiftTranslateEquiv s n)

lemma shiftCompTotalIso_def (s : β) (n : ℤ) :
    shiftCompTotalIso C s n = comapEquivTotalIso C (shiftTranslateEquiv s n) := rfl

@[reassoc (attr := simp)]
lemma ιTotal_shiftCompTotalIso_hom (s : β) (n : ℤ)
    (X : GradedObjectWithShift s C) (t : β) :
    ιTotal ((shiftFunctor (GradedObjectWithShift s C) n).obj X) t ≫
        (shiftCompTotalIso C s n).hom.app X =
      ιTotal X (t + n • s) :=
  ιTotal_comapEquivTotalIso_hom C (shiftTranslateEquiv s n) X t

@[reassoc (attr := simp)]
lemma ιTotal_shiftCompTotalIso_inv (s : β) (n : ℤ)
    (X : GradedObjectWithShift s C) (t : β) :
    ιTotal X t ≫ (shiftCompTotalIso C s n).inv.app X =
      eqToHom (congrArg X (sub_add_cancel t (n • s)).symm) ≫
        ιTotal ((shiftFunctor (GradedObjectWithShift s C) n).obj X) (t - n • s) :=
  ιTotal_comapEquivTotalIso_inv C (shiftTranslateEquiv s n) X t

/-- Zero-shift coherence for `shiftCompTotalIso`: at `n = 0`, `(shiftCompTotalIso C s 0).hom.app X`
agrees with `(total β C).map ((shiftFunctorZero (GradedObjectWithShift s C) ℤ).hom.app X)`. -/
theorem shiftCompTotalIso_zero (s : β) (X : GradedObjectWithShift s C) :
    (shiftCompTotalIso C s 0).hom.app X =
      (total β C).map ((shiftFunctorZero (GradedObjectWithShift s C) ℤ).hom.app X) := by
  refine total_hom_ext fun t ↦ ?_
  rw [ιTotal_shiftCompTotalIso_hom, ιTotal_total_map, shiftFunctorZero_hom_app_apply]
  exact (eqToHom_ιTotal_apply (by simp) (congrArg X (by simp))).symm

/-- Shift-addition coherence for `shiftCompTotalIso`: shifting by `m + n` and totalizing agrees
with applying `shiftFunctorAdd` followed by totalizing the shifts by `n` and by `m`. -/
theorem shiftCompTotalIso_add (s : β) (m n : ℤ) (X : GradedObjectWithShift s C) :
    (shiftCompTotalIso C s (m + n)).hom.app X =
      (total β C).map ((shiftFunctorAdd (GradedObjectWithShift s C) m n).hom.app X) ≫
        (shiftCompTotalIso C s n).hom.app
          ((shiftFunctor (GradedObjectWithShift s C) m).obj X) ≫
          (shiftCompTotalIso C s m).hom.app X := by
  refine total_hom_ext fun t ↦ ?_
  rw [ιTotal_shiftCompTotalIso_hom, ιTotal_total_map_assoc]
  have hι :
      ιTotal ((shiftFunctor (GradedObjectWithShift s C) m ⋙
          shiftFunctor (GradedObjectWithShift s C) n).obj X) t ≫
        (shiftCompTotalIso C s n).hom.app
          ((shiftFunctor (GradedObjectWithShift s C) m).obj X) ≫
        (shiftCompTotalIso C s m).hom.app X =
      ιTotal X (t + n • s + m • s) :=
    (ιTotal_shiftCompTotalIso_hom_assoc C s n
      ((shiftFunctor (GradedObjectWithShift s C) m).obj X) t _).trans
      (ιTotal_shiftCompTotalIso_hom C s m X (t + n • s))
  rw [hι, shiftFunctorAdd_hom_app_apply]
  have h_add : t + (m + n) • s = t + n • s + m • s := by
    rw [add_comm m n, add_zsmul, add_assoc]
  exact (eqToHom_ιTotal_apply h_add.symm (congrArg X h_add)).symm

end ShiftTotal

end Total

end PaperLib.CategoryTheory.GradedObject
