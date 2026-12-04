/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import PaperLib.CategoryTheory.Functor.GradedObject.Single

/-!
# Covariant Product Pushforward and Right Kan Extensions of Graded Objects

Viewing an `I`-graded object in `C` as a discrete diagram `I → C`, contravariant pullback
`CategoryTheory.GradedObject.comap C p` along an index map `p : I → J` admits a right Kan extension
given by the fiberwise categorical product pushforward
`PaperLib.CategoryTheory.GradedObject.piMap C p`.

This module develops the fiberwise product pushforward API dual to
`CategoryTheory.GradedObject.map`, establishes the right Kan extension adjunction
`comap C p ⊣ piMap C p` together with preadditive and `R`-linear enrichment, proves unconditional
collapse along bijections `e : I ≃ J`, pseudofunctoriality (`id` and composition), and
compatibility of `piMap` with `cosingle`, and proves full faithfulness along injective reindexing
maps together with positive and sharp `[Nontrivial]` failure witnesses on `ModuleCat R`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.GradedObject.HasPiMap`,
  `PaperLib.CategoryTheory.GradedObject.piMapObj`,
  `PaperLib.CategoryTheory.GradedObject.πPiMapObj`,
  `PaperLib.CategoryTheory.GradedObject.FanMapObjFun`,
  `PaperLib.CategoryTheory.GradedObject.fanPiMapObj`,
  `PaperLib.CategoryTheory.GradedObject.isLimitFanPiMapObj`,
  `PaperLib.CategoryTheory.GradedObject.liftPiMapObj`,
  `PaperLib.CategoryTheory.GradedObject.piMapMap`,
  `PaperLib.CategoryTheory.GradedObject.piMapIso`,
  `PaperLib.CategoryTheory.GradedObject.piMap`,
  `PaperLib.CategoryTheory.GradedObject.πPiMapObjOrZero`: fiberwise product pushforward of graded
  objects along `p : I → J` and its universal limit fan API.
* `PaperLib.CategoryTheory.GradedObject.homPiMapEquiv`,
  `PaperLib.CategoryTheory.GradedObject.comapPiMapAdjunction`,
  `PaperLib.CategoryTheory.GradedObject.piMapAdditive`,
  `PaperLib.CategoryTheory.GradedObject.piMapLinear`: objectwise right Kan extension Hom
  equivalence, the global adjunction `comap C p ⊣ piMap C p`, and additive/`R`-linear functor
  instances.
* `PaperLib.CategoryTheory.GradedObject.fanPiMapObjEquiv`,
  `PaperLib.CategoryTheory.GradedObject.fanPiMapObjEquivIsLimit`,
  `PaperLib.CategoryTheory.GradedObject.hasPiMap_equiv`,
  `PaperLib.CategoryTheory.GradedObject.piMapObjEquivIso`,
  `PaperLib.CategoryTheory.GradedObject.piMapEquivIsoComapSymm`,
  `PaperLib.CategoryTheory.GradedObject.piMapObjIdIso`,
  `PaperLib.CategoryTheory.GradedObject.piMapIdIso`,
  `PaperLib.CategoryTheory.GradedObject.piMapObjCompIso`,
  `PaperLib.CategoryTheory.GradedObject.piMapCompIso`: bijection collapse without global product
  assumptions, identity and composition coherences.
* `PaperLib.CategoryTheory.GradedObject.fanCosinglePiMapObjProj`,
  `PaperLib.CategoryTheory.GradedObject.fanCosinglePiMapObjLift`,
  `PaperLib.CategoryTheory.GradedObject.fanCosinglePiMapObj`,
  `PaperLib.CategoryTheory.GradedObject.fanCosinglePiMapObjIsLimit`,
  `PaperLib.CategoryTheory.GradedObject.hasPiMap_cosingleObj`,
  `PaperLib.CategoryTheory.GradedObject.cosinglePiMapObjIso`,
  `PaperLib.CategoryTheory.GradedObject.cosingleCompPiMapIso`: cosingle-degree pushforward without
  global product assumptions.
* `PaperLib.CategoryTheory.GradedObject.fullyFaithfulPiMapOfInjective`: full faithfulness of
  `piMap C p` along an injective reindexing map `p`.

## Main results

* `PaperLib.CategoryTheory.GradedObject.hasPiMap_of_iso`,
  `PaperLib.CategoryTheory.GradedObject.hasPiMap_comp`,
  `PaperLib.CategoryTheory.GradedObject.hasLimitsOfShape_fiber_comp`: isomorphism invariance and
  composition closure of fiberwise discrete limits.
* `PaperLib.CategoryTheory.GradedObject.hasLimitsOfShape_fiber_of_injective`,
  `PaperLib.CategoryTheory.GradedObject.isIso_πPiMapObj_of_injective`,
  `PaperLib.CategoryTheory.GradedObject.isIso_comapPiMapAdjunction_counit_of_injective`,
  `PaperLib.CategoryTheory.GradedObject.full_piMap_of_injective`,
  `PaperLib.CategoryTheory.GradedObject.faithful_piMap_of_injective`: invertibility of the
  adjunction counit and full faithfulness along injective reindexing maps.
* `PaperLib.CategoryTheory.GradedObject.full_piMap_fin_one_to_fin_two`,
  `PaperLib.CategoryTheory.GradedObject.not_full_piMap_fin_two_to_fin_one`: positive and sharp
  `[Nontrivial]` failure witnesses on `ModuleCat R`.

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

universe u

/-! ### 1. Covariant product pushforward (`piMap`) -/

section PiMap

variable {I J K : Type*} {C : Type*} [Category* C]

/-- Given `X : GradedObject I C` and `p : I → J`, `HasPiMap X p` asserts that for every `j : J`,
the fiberwise categorical product of `X i` over `p i = j` exists in `C`. -/
abbrev HasPiMap (X : GradedObject I C) (p : I → J) : Prop :=
  ∀ j : J, HasProduct (X.mapObjFun p j)

/-- Existence of fiberwise product pushforwards is invariant under isomorphism of graded objects. -/
lemma hasPiMap_of_iso {X Y : GradedObject I C} (e : X ≅ Y) (p : I → J) [HasPiMap X p] :
    HasPiMap Y p := fun j ↦ by
  have α : Discrete.functor (X.mapObjFun p j) ≅ Discrete.functor (Y.mapObjFun p j) :=
    Discrete.natIso fun ⟨i, _⟩ ↦ (eval i).mapIso e
  exact hasLimit_of_iso α

/-- Given `X : GradedObject I C` and `p : I → J` with `[HasPiMap X p]`, `piMapObj X p` is the
`J`-graded object whose component in degree `j` is the product of `X i` over `p i = j`. -/
@[expose] noncomputable def piMapObj (X : GradedObject I C) (p : I → J) [HasPiMap X p] :
    GradedObject J C :=
  fun j ↦ ∏ᶜ (X.mapObjFun p j)

lemma piMapObj_def (X : GradedObject I C) (p : I → J) [HasPiMap X p] (j : J) :
    piMapObj X p j = ∏ᶜ (X.mapObjFun p j) := rfl

/-- The canonical projection `piMapObj X p j ⟶ X i` when `p i = j`. -/
@[expose] noncomputable def πPiMapObj (X : GradedObject I C) (p : I → J) [HasPiMap X p]
    (i : I) (j : J) (hij : p i = j) : piMapObj X p j ⟶ X i :=
  Pi.π (X.mapObjFun p j) ⟨i, hij⟩

lemma πPiMapObj_def (X : GradedObject I C) (p : I → J) [HasPiMap X p]
    (i : I) (j : J) (hij : p i = j) :
    πPiMapObj X p i j hij = Pi.π (X.mapObjFun p j) ⟨i, hij⟩ := rfl

/-- Given `X : GradedObject I C`, `p : I → J`, and `j : J`, `FanMapObjFun X p j` is the type of
cones `Fan (X.mapObjFun p j)` over the fiber `p ⁻¹' {j}`. -/
abbrev FanMapObjFun (X : GradedObject I C) (p : I → J) (j : J) : Type _ :=
  Fan (X.mapObjFun p j)

/-- Constructor for `FanMapObjFun X p j` from a cone point and fiberwise projections. -/
@[expose, simp]
def FanMapObjFun.mk (X : GradedObject I C) (p : I → J) (j : J) (pt : C)
    (π' : ∀ (i : I) (_ : p i = j), pt ⟶ X i) : FanMapObjFun X p j :=
  Fan.mk pt fun ⟨i, hi⟩ ↦ π' i hi

/-- The tautological product fan on `piMapObj X p j`. -/
@[expose, simp]
noncomputable def fanPiMapObj (X : GradedObject I C) (p : I → J) [HasPiMap X p] (j : J) :
    FanMapObjFun X p j :=
  FanMapObjFun.mk X p j (piMapObj X p j) fun i hi ↦ πPiMapObj X p i j hi

/-- For `X : GradedObject I C` and `p : I → J`, `fanPiMapObj X p j` is a limit fan. -/
@[expose] noncomputable def isLimitFanPiMapObj (X : GradedObject I C) (p : I → J) [HasPiMap X p]
    (j : J) : IsLimit (fanPiMapObj X p j) :=
  limit.isLimit _

/-- Morphisms into `piMapObj X p j` agree if and only if all their fiberwise projections agree. -/
@[ext]
lemma piMapObj_ext (X : GradedObject I C) (p : I → J) [HasPiMap X p] {A : C} {j : J}
    (f g : A ⟶ piMapObj X p j)
    (hfg : ∀ (i : I) (hij : p i = j), f ≫ πPiMapObj X p i j hij = g ≫ πPiMapObj X p i j hij) :
    f = g :=
  Fan.IsLimit.hom_ext (isLimitFanPiMapObj X p j) f g fun ⟨i, hij⟩ ↦ hfg i hij

/-- Universal morphism `A ⟶ piMapObj X p j` assembled from a family of morphisms `A ⟶ X i`
indexed by `i : I` with `p i = j`. -/
@[expose] noncomputable def liftPiMapObj (X : GradedObject I C) (p : I → J) [HasPiMap X p]
    {A : C} {j : J} (φ : ∀ (i : I) (_ : p i = j), A ⟶ X i) :
    A ⟶ piMapObj X p j :=
  Fan.IsLimit.lift (isLimitFanPiMapObj X p j) fun ⟨i, hi⟩ ↦ φ i hi

@[reassoc (attr := simp)]
lemma liftPiMapObj_π (X : GradedObject I C) (p : I → J) [HasPiMap X p]
    {A : C} {j : J} (φ : ∀ (i : I) (_ : p i = j), A ⟶ X i) (i : I) (hi : p i = j) :
    liftPiMapObj X p φ ≫ πPiMapObj X p i j hi = φ i hi :=
  Fan.IsLimit.fac (isLimitFanPiMapObj X p j) (fun ⟨i', hi'⟩ ↦ φ i' hi') ⟨i, hi⟩

namespace FanMapObjFun

/-- A family of limit fans over the fibers of `p` witnesses `HasPiMap X p`. -/
lemma hasPiMap {X : GradedObject I C} {p : I → J}
    (c : ∀ j, FanMapObjFun X p j) (hc : ∀ j, IsLimit (c j)) :
    HasPiMap X p :=
  fun j ↦ ⟨_, hc j⟩

/-- If `c : FanMapObjFun X p j` is a limit fan, its cone point is canonically isomorphic to
`piMapObj X p j`. -/
@[expose] noncomputable def iso {X : GradedObject I C} {p : I → J} [HasPiMap X p] {j : J}
    {c : FanMapObjFun X p j} (hc : IsLimit c) : c.pt ≅ piMapObj X p j :=
  IsLimit.conePointUniqueUpToIso hc (isLimitFanPiMapObj X p j)

@[reassoc (attr := simp)]
lemma iso_hom_πPiMapObj {X : GradedObject I C} {p : I → J} [HasPiMap X p] {j : J}
    {c : FanMapObjFun X p j} (hc : IsLimit c) (i : I) (hi : p i = j) :
    (c.iso hc).hom ≫ πPiMapObj X p i j hi = c.proj ⟨i, hi⟩ :=
  IsLimit.conePointUniqueUpToIso_hom_comp hc (isLimitFanPiMapObj X p j) ⟨⟨i, hi⟩⟩

@[reassoc (attr := simp)]
lemma iso_inv_proj {X : GradedObject I C} {p : I → J} [HasPiMap X p] {j : J}
    {c : FanMapObjFun X p j} (hc : IsLimit c) (i : I) (hi : p i = j) :
    (c.iso hc).inv ≫ c.proj ⟨i, hi⟩ = πPiMapObj X p i j hi :=
  IsLimit.conePointUniqueUpToIso_inv_comp hc (isLimitFanPiMapObj X p j) ⟨⟨i, hi⟩⟩

end FanMapObjFun

/-- The morphism `piMapObj X p ⟶ piMapObj Y p` of `J`-graded objects induced by `φ : X ⟶ Y`
along `p : I → J`. -/
@[expose] noncomputable def piMapMap {X Y : GradedObject I C} (φ : X ⟶ Y) (p : I → J)
    [HasPiMap X p] [HasPiMap Y p] : piMapObj X p ⟶ piMapObj Y p :=
  fun j ↦ liftPiMapObj Y p fun i hi ↦ πPiMapObj X p i j hi ≫ φ i

lemma piMapMap_def {X Y : GradedObject I C} (φ : X ⟶ Y) (p : I → J)
    [HasPiMap X p] [HasPiMap Y p] (j : J) :
    piMapMap φ p j = liftPiMapObj Y p fun i hi ↦ πPiMapObj X p i j hi ≫ φ i := rfl

@[reassoc (attr := simp)]
lemma piMapMap_π {X Y : GradedObject I C} (φ : X ⟶ Y) (p : I → J)
    [HasPiMap X p] [HasPiMap Y p] (i : I) (j : J) (hij : p i = j) :
    piMapMap φ p j ≫ πPiMapObj Y p i j hij = πPiMapObj X p i j hij ≫ φ i := by
  simp only [piMapMap, liftPiMapObj_π]

/-- Congruence for `piMapMap` with respect to equality of graded morphisms. -/
lemma congr_piMapMap {X Y : GradedObject I C} {φ₁ φ₂ : X ⟶ Y} (h : φ₁ = φ₂) (p : I → J)
    [HasPiMap X p] [HasPiMap Y p] : piMapMap φ₁ p = piMapMap φ₂ p :=
  congrArg (fun φ ↦ piMapMap φ p) h

@[simp]
lemma piMapMap_id (X : GradedObject I C) (p : I → J) [HasPiMap X p] :
    piMapMap (𝟙 X) p = 𝟙 (piMapObj X p) := by ext j i hij; simp

@[simp, reassoc]
lemma piMapMap_comp {X Y Z : GradedObject I C} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (p : I → J)
    [HasPiMap X p] [HasPiMap Y p] [HasPiMap Z p] :
    piMapMap (φ ≫ ψ) p = piMapMap φ p ≫ piMapMap ψ p := by ext j i hij; simp

/-- The isomorphism `piMapObj X p ≅ piMapObj Y p` induced by an isomorphism `e : X ≅ Y`
along `p : I → J`. -/
@[expose, simps]
noncomputable def piMapIso {X Y : GradedObject I C} (e : X ≅ Y) (p : I → J)
    [HasPiMap X p] [HasPiMap Y p] : piMapObj X p ≅ piMapObj Y p where
  hom := piMapMap e.hom p
  inv := piMapMap e.inv p
  hom_inv_id := by rw [← piMapMap_comp, e.hom_inv_id, piMapMap_id]
  inv_hom_id := by rw [← piMapMap_comp, e.inv_hom_id, piMapMap_id]

section Functor

variable (C)

/-- Covariant product pushforward functor `GradedObject I C ⥤ GradedObject J C` along `p : I → J`,
sending `X` in degree `j` to the fiberwise product of `X i` over `p i = j`. -/
@[expose, simps]
noncomputable def piMap (p : I → J)
    [∀ j : J, HasLimitsOfShape (Discrete (p ⁻¹' {j})) C] :
    GradedObject I C ⥤ GradedObject J C where
  obj X := piMapObj X p
  map φ := piMapMap φ p
  map_id X := piMapMap_id X p
  map_comp f g := piMapMap_comp f g p

end Functor

/-- Given `p : I → J`, `q : J → K`, and `r : I → K` with `∀ i, q (p i) = r i`, a family of
fiberwise fans `c j hj : FanMapObjFun X p j` over `q j = k` together with a fan `c'` over their
cone points assembles into a fan `FanMapObjFun X r k`. -/
@[expose] def fanPiMapObjComp (X : GradedObject I C) (p : I → J) (q : J → K) (r : I → K)
    (hpqr : ∀ i, q (p i) = r i) (k : K)
    (c : ∀ j : J, q j = k → FanMapObjFun X p j)
    (c' : Fan fun j : q ⁻¹' {k} ↦ (c j.1 (Set.mem_singleton_iff.mp j.2)).pt) :
    FanMapObjFun X r k :=
  FanMapObjFun.mk X r k c'.pt fun i hi ↦
    c'.proj ⟨p i, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr ((hpqr i).trans hi))⟩ ≫
      (c (p i) ((hpqr i).trans hi)).proj
        ⟨i, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl)⟩

/-- If each fiberwise fan `c j hj` and the outer fan `c'` are limit fans, then the assembled
composite fan `fanPiMapObjComp` is a limit fan. -/
@[expose] def isLimitFanPiMapObjComp (X : GradedObject I C) (p : I → J) (q : J → K) (r : I → K)
    (hpqr : ∀ i, q (p i) = r i) (k : K)
    (c : ∀ j : J, q j = k → FanMapObjFun X p j)
    (hc : ∀ j hj, IsLimit (c j hj))
    (c' : Fan fun j : q ⁻¹' {k} ↦ (c j.1 (Set.mem_singleton_iff.mp j.2)).pt)
    (hc' : IsLimit c') :
    IsLimit (fanPiMapObjComp X p q r hpqr k c c') :=
  Fan.IsLimit.mk _
    (fun s ↦ Fan.IsLimit.lift hc' fun j ↦
      Fan.IsLimit.lift (hc j.1 (Set.mem_singleton_iff.mp j.2)) fun i ↦
        s.proj ⟨i.1, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr
          ((hpqr i.1).symm.trans ((congrArg q (Set.mem_singleton_iff.mp i.2)).trans
            (Set.mem_singleton_iff.mp j.2))))⟩)
    (fun s x ↦ by
      rcases x with ⟨i, hi_mem⟩
      change _ ≫ c'.proj _ ≫ _ = s.proj ⟨i, hi_mem⟩
      rw [← Category.assoc, Fan.IsLimit.fac, Fan.IsLimit.fac])
    (fun s m hm ↦ by
      refine Fan.IsLimit.hom_ext hc' _ _ fun j ↦ ?_
      refine Fan.IsLimit.hom_ext (hc j.1 (Set.mem_singleton_iff.mp j.2)) _ _ fun i ↦ ?_
      rcases j with ⟨j_val, hj_mem⟩
      rcases i with ⟨i_val, hi_mem⟩
      have hi : p i_val = j_val := Set.mem_singleton_iff.mp hi_mem
      have hj : q j_val = k := Set.mem_singleton_iff.mp hj_mem
      subst hi
      rw [Fan.IsLimit.fac, Fan.IsLimit.fac]
      have hm_i : m ≫ c'.proj _ ≫ _ = _ := hm ⟨i_val, Set.mem_preimage.mpr
        (Set.mem_singleton_iff.mpr ((hpqr i_val).symm.trans hj))⟩
      exact (Category.assoc m _ _).trans hm_i)

/-- If `X` admits fiberwise products along `p` and `piMapObj X p` admits fiberwise products along
`q`, then `X` admits fiberwise products along `r` whenever `q ∘ p = r`. -/
lemma hasPiMap_comp (X : GradedObject I C) (p : I → J) (q : J → K) (r : I → K)
    (hpqr : ∀ i, q (p i) = r i) [HasPiMap X p] [HasPiMap (piMapObj X p) q] :
    HasPiMap X r :=
  fun k ↦ ⟨_, isLimitFanPiMapObjComp X p q r hpqr k
    (fun j _ ↦ fanPiMapObj X p j) (fun j _ ↦ isLimitFanPiMapObj X p j)
    (fanPiMapObj (piMapObj X p) q k) (isLimitFanPiMapObj (piMapObj X p) q k)⟩

section OrZero

variable [HasZeroMorphisms C] [DecidableEq J]

/-- The canonical projection `piMapObj X p j ⟶ X i` when `p i = j`, and `0` otherwise. -/
@[expose] noncomputable def πPiMapObjOrZero (X : GradedObject I C) (p : I → J) [HasPiMap X p]
    (i : I) (j : J) : piMapObj X p j ⟶ X i :=
  if h : p i = j then πPiMapObj X p i j h else 0

lemma πPiMapObjOrZero_def (X : GradedObject I C) (p : I → J) [HasPiMap X p]
    (i : I) (j : J) :
    πPiMapObjOrZero X p i j = if h : p i = j then πPiMapObj X p i j h else 0 := rfl

/-- When `p i = j`, `πPiMapObjOrZero X p i j` agrees with the fiberwise product projection
`πPiMapObj X p i j h`. -/
lemma πPiMapObjOrZero_eq (X : GradedObject I C) (p : I → J) [HasPiMap X p]
    (i : I) (j : J) (h : p i = j) :
    πPiMapObjOrZero X p i j = πPiMapObj X p i j h := dite_eq_left h

/-- When `p i ≠ j`, `πPiMapObjOrZero X p i j` vanishes. -/
lemma πPiMapObjOrZero_eq_zero (X : GradedObject I C) (p : I → J) [HasPiMap X p]
    (i : I) (j : J) (h : p i ≠ j) :
    πPiMapObjOrZero X p i j = 0 := dite_eq_right h

@[reassoc (attr := simp)]
lemma piMapMap_πPiMapObjOrZero {X Y : GradedObject I C} (φ : X ⟶ Y) (p : I → J)
    [HasPiMap X p] [HasPiMap Y p] (i : I) (j : J) :
    piMapMap φ p j ≫ πPiMapObjOrZero Y p i j = πPiMapObjOrZero X p i j ≫ φ i := by
  by_cases h : p i = j
  · simp only [πPiMapObjOrZero_eq _ _ _ _ h, piMapMap_π]
  · simp only [πPiMapObjOrZero_eq_zero _ _ _ _ h, comp_zero, zero_comp]

end OrZero

end PiMap

/-! ### 2. Right Kan extension adjunction and linearity -/

section RightKanAdjunction

variable {I J : Type*} {C : Type*} [Category* C]

/-- Objectwise right Kan extension bijection `((comap C p).obj X ⟶ Y) ≃ (X ⟶ piMapObj Y p)` for
any `Y : GradedObject I C` admitting fiberwise products along `p : I → J`. -/
@[expose] noncomputable def homPiMapEquiv {X : GradedObject J C} {Y : GradedObject I C} (p : I → J)
    [HasPiMap Y p] : ((comap C p).obj X ⟶ Y) ≃ (X ⟶ piMapObj Y p) where
  toFun f j := liftPiMapObj Y p fun i hi ↦ eqToHom (congrArg X hi.symm) ≫ f i
  invFun h i := h (p i) ≫ πPiMapObj Y p i (p i) rfl
  left_inv f := by
    ext i
    simp
  right_inv h := hom_ext _ _ fun j ↦ piMapObj_ext Y p _ _ fun i hi ↦ by
    subst hi
    simp

lemma homPiMapEquiv_def {X : GradedObject J C} {Y : GradedObject I C} (p : I → J)
    [HasPiMap Y p] (f : (comap C p).obj X ⟶ Y) (j : J) :
    homPiMapEquiv p f j = liftPiMapObj Y p fun i hi ↦ eqToHom (congrArg X hi.symm) ≫ f i := rfl

@[reassoc (attr := simp), grind =]
lemma homPiMapEquiv_πPiMapObj {X : GradedObject J C} {Y : GradedObject I C} (p : I → J)
    [HasPiMap Y p] (f : (comap C p).obj X ⟶ Y) (i : I) (j : J) (hi : p i = j) :
    homPiMapEquiv p f j ≫ πPiMapObj Y p i j hi = eqToHom (congrArg X hi.symm) ≫ f i := by
  simp [homPiMapEquiv]

lemma homPiMapEquiv_symm_def {X : GradedObject J C} {Y : GradedObject I C} (p : I → J)
    [HasPiMap Y p] (h : X ⟶ piMapObj Y p) :
    (homPiMapEquiv p).symm h = fun i ↦ h (p i) ≫ πPiMapObj Y p i (p i) rfl := rfl

@[simp, grind =]
lemma homPiMapEquiv_symm_apply {X : GradedObject J C} {Y : GradedObject I C} (p : I → J)
    [HasPiMap Y p] (h : X ⟶ piMapObj Y p) (i : I) :
    (homPiMapEquiv p).symm h i = h (p i) ≫ πPiMapObj Y p i (p i) rfl :=
  rfl

section GlobalAdjunction

variable (C)

/-- Right Kan extension adjunction `comap C p ⊣ piMap C p` along `p : I → J`. -/
@[expose] noncomputable def comapPiMapAdjunction (p : I → J)
    [∀ j : J, HasLimitsOfShape (Discrete (p ⁻¹' {j})) C] :
    comap C p ⊣ piMap C p :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦ homPiMapEquiv (X := X) (Y := Y) p
      homEquiv_naturality_left_symm := fun {X' X Y} f g ↦
        hom_ext _ _ fun i ↦ Category.assoc (f (p i)) (g (p i)) _
      homEquiv_naturality_right := fun {X Y Y'} f g ↦
        hom_ext _ _ fun j ↦ piMapObj_ext Y' p _ _ fun i hi ↦ by
          change homPiMapEquiv p (f ≫ g) j ≫ πPiMapObj Y' p i j hi =
            (homPiMapEquiv p f j ≫ piMapMap g p j) ≫ πPiMapObj Y' p i j hi
          simp }

@[simp]
lemma comapPiMapAdjunction_homEquiv (p : I → J)
    [∀ j : J, HasLimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (X : GradedObject J C) (Y : GradedObject I C) :
    (comapPiMapAdjunction C p).homEquiv X Y = homPiMapEquiv p :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) X) Y

/-- Composing the unit of `comapPiMapAdjunction C p` with a fiberwise product projection yields
the `eqToHom` identification along `hi : p i = j`. -/
@[reassoc]
lemma comapPiMapAdjunction_unit_app_πPiMapObj (p : I → J)
    [∀ j : J, HasLimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (X : GradedObject J C) (i : I) (j : J) (hi : p i = j) :
    (comapPiMapAdjunction C p).unit.app X j ≫ πPiMapObj ((comap C p).obj X) p i j hi =
      eqToHom (congrArg X hi.symm) := by
  change homPiMapEquiv p (𝟙 ((comap C p).obj X)) j ≫
      πPiMapObj ((comap C p).obj X) p i j hi = _
  simp

@[simp, reassoc]
lemma comapPiMapAdjunction_unit_app_πPiMapObj' (p : I → J)
    [∀ j : J, HasLimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (X : GradedObject J C) (i : I) (j : J) (hi : p i = j) :
    (comapPiMapAdjunction C p).unit.app X j ≫
        πPiMapObj (fun k ↦ X (p k)) p i j hi =
      eqToHom (congrArg X hi.symm) :=
  comapPiMapAdjunction_unit_app_πPiMapObj C p X i j hi

@[simp]
lemma comapPiMapAdjunction_counit_app_apply (p : I → J)
    [∀ j : J, HasLimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (Y : GradedObject I C) (i : I) :
    (comapPiMapAdjunction C p).counit.app Y i = πPiMapObj Y p i (p i) rfl :=
  Category.id_comp (πPiMapObj Y p i (p i) rfl)

end GlobalAdjunction

end RightKanAdjunction

section ZeroMorphisms

variable {I J : Type*} {C : Type*} [Category* C] [HasZeroMorphisms C]

@[scoped simp]
lemma piMapMap_zero (X Y : GradedObject I C) (p : I → J) [HasPiMap X p] [HasPiMap Y p] :
    piMapMap (0 : X ⟶ Y) p = 0 := by ext j i hi; simp

end ZeroMorphisms

section Preadditive

variable {I J : Type*} {C : Type*} [Category* C] [Preadditive C]

@[scoped simp]
lemma piMapMap_add {X Y : GradedObject I C} (f g : X ⟶ Y) (p : I → J)
    [HasPiMap X p] [HasPiMap Y p] :
    piMapMap (f + g) p = piMapMap f p + piMapMap g p := by ext j i hi; simp

@[scoped simp]
lemma piMapMap_neg {X Y : GradedObject I C} (f : X ⟶ Y) (p : I → J)
    [HasPiMap X p] [HasPiMap Y p] :
    piMapMap (-f) p = -piMapMap f p := by ext j i hi; simp

@[scoped simp]
lemma piMapMap_sub {X Y : GradedObject I C} (f g : X ⟶ Y) (p : I → J)
    [HasPiMap X p] [HasPiMap Y p] :
    piMapMap (f - g) p = piMapMap f p - piMapMap g p := by ext j i hi; simp

section AdditiveInstances

variable (C)

/-- Product pushforward `piMap C p` is an additive functor on a preadditive category. -/
scoped instance piMapAdditive (p : I → J)
    [∀ j : J, HasLimitsOfShape (Discrete (p ⁻¹' {j})) C] :
    (piMap C p).Additive where
  map_add {_ _ f g} := piMapMap_add f g p

end AdditiveInstances

end Preadditive

section Linear

variable {R : Type*} [Semiring R] {I J : Type*} {C : Type*} [Category* C]
  [Preadditive C] [Linear R C]

@[scoped simp]
lemma piMapMap_smul {X Y : GradedObject I C} (r : R) (f : X ⟶ Y) (p : I → J)
    [HasPiMap X p] [HasPiMap Y p] :
    piMapMap (r • f) p = r • piMapMap f p := by ext j i hi; simp

section LinearInstances

variable (R C)

/-- Product pushforward `piMap C p` is an `R`-linear functor on an `R`-linear category. -/
scoped instance piMapLinear (p : I → J)
    [∀ j : J, HasLimitsOfShape (Discrete (p ⁻¹' {j})) C] :
    (piMap C p).Linear R where
  map_smul {_ _} f r := piMapMap_smul r f p

end LinearInstances

end Linear

/-! ### 3. Pseudofunctoriality, bijection collapse, and `cosingle` pushforward -/

section Coherence

section Equiv

variable {I J : Type*} {C : Type*} [Category* C]

private lemma hasLimitsOfShape_discrete_of_unique (α : Type*) (hα : Unique α) :
    HasLimitsOfShape (Discrete α) C where
  has_limit F := by
    have hI : IsInitial (⟨hα.default⟩ : Discrete α) :=
      IsInitial.ofUniqueHom (fun x ↦ Discrete.eqToHom (hα.uniq x.as).symm)
        (fun _ _ ↦ Subsingleton.elim _ _)
    exact HasLimit.mk ⟨_, limitOfDiagramInitial hI F⟩

@[instance_reducible]
private def uniqueFiberEquiv (e : I ≃ J) (j : J) : Unique (⇑e ⁻¹' {j}) where
  default := ⟨e.symm j, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (e.apply_symm_apply j))⟩
  uniq x := Subtype.ext ((e.symm_apply_apply x.1).symm.trans
    (congrArg e.symm (Set.mem_singleton_iff.mp x.2)))

/-- Explicit fiberwise fan on `X (e.symm j)` for a bijection `e : I ≃ J`. -/
@[expose] def fanPiMapObjEquiv (X : GradedObject I C) (e : I ≃ J) (j : J) :
    FanMapObjFun X e j :=
  FanMapObjFun.mk X e j (X (e.symm j)) fun i hi ↦
    eqToHom (congrArg X ((congrArg e.symm hi.symm).trans (e.symm_apply_apply i)))

/-- The singleton fiberwise fan `fanPiMapObjEquiv X e j` is a limit fan in any category. -/
@[expose] def fanPiMapObjEquivIsLimit (X : GradedObject I C) (e : I ≃ J) (j : J) :
    IsLimit (fanPiMapObjEquiv X e j) :=
  Fan.IsLimit.mk (fanPiMapObjEquiv X e j)
    (fun s ↦ s.proj ⟨e.symm j,
      Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (e.apply_symm_apply j))⟩)
    (fun s x ↦ by
      rcases x with ⟨i, hi_mem⟩
      have h : i = e.symm j :=
        (e.symm_apply_apply i).symm.trans (congrArg e.symm (Set.mem_singleton_iff.mp hi_mem))
      subst h
      simp [fanPiMapObjEquiv])
    (fun s m hm ↦ by
      have hm₀ := hm ⟨e.symm j,
        Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (e.apply_symm_apply j))⟩
      simp only [fanPiMapObjEquiv, FanMapObjFun.mk, fan_mk_proj, eqToHom_refl] at hm₀
      exact (Category.comp_id m).symm.trans hm₀)

/-- Every fiber of a bijection `e : I ≃ J` admits discrete limits in any category `C`. -/
scoped instance hasLimitsOfShape_fiber_equiv (e : I ≃ J) (j : J) :
    HasLimitsOfShape (Discrete (⇑e ⁻¹' {j})) C :=
  hasLimitsOfShape_discrete_of_unique (⇑e ⁻¹' {j}) (uniqueFiberEquiv e j)

/-- Every graded object admits fiberwise product pushforwards along a bijection `e : I ≃ J`. -/
scoped instance hasPiMap_equiv (X : GradedObject I C) (e : I ≃ J) : HasPiMap X e :=
  FanMapObjFun.hasPiMap (fanPiMapObjEquiv X e) (fanPiMapObjEquivIsLimit X e)

/-- Every fiber of `id : I → I` admits discrete limits in any category `C`. -/
scoped instance hasLimitsOfShape_fiber_id (i : I) :
    HasLimitsOfShape (Discrete ((id : I → I) ⁻¹' {i})) C :=
  hasLimitsOfShape_discrete_of_unique ((id : I → I) ⁻¹' {i}) (uniqueFiberEquiv (Equiv.refl I) i)

/-- Every graded object admits fiberwise product pushforwards along `id : I → I`. -/
lemma hasPiMap_id (X : GradedObject I C) : HasPiMap X (id : I → I) :=
  inferInstance

/-- Canonical isomorphism `piMapObj X e ≅ (comap C e.symm).obj X` along a bijection `e : I ≃ J`. -/
@[expose] noncomputable def piMapObjEquivIso (X : GradedObject I C) (e : I ≃ J) [HasPiMap X e] :
    piMapObj X e ≅ (comap C e.symm).obj X where
  hom j := πPiMapObj X e (e.symm j) j (e.apply_symm_apply j)
  inv j := liftPiMapObj X e fun i hi ↦
    eqToHom (congrArg X ((congrArg e.symm hi.symm).trans (e.symm_apply_apply i)))
  hom_inv_id := hom_ext _ _ fun j ↦ piMapObj_ext X e _ _ fun i hi ↦ by
    have h : i = e.symm j := (e.symm_apply_apply i).symm.trans (congrArg e.symm hi)
    subst h
    simp
  inv_hom_id := hom_ext _ _ fun j ↦ by simp

@[simp]
lemma piMapObjEquivIso_hom_apply (X : GradedObject I C) (e : I ≃ J) [HasPiMap X e] (j : J) :
    (piMapObjEquivIso X e).hom j = πPiMapObj X e (e.symm j) j (e.apply_symm_apply j) :=
  rfl

@[reassoc (attr := simp)]
lemma piMapObjEquivIso_inv_πPiMapObj (X : GradedObject I C) (e : I ≃ J) [HasPiMap X e]
    (i : I) (j : J) (hi : e i = j) :
    (piMapObjEquivIso X e).inv j ≫ πPiMapObj X e i j hi =
      eqToHom (congrArg X ((congrArg e.symm hi.symm).trans (e.symm_apply_apply i))) := by
  simp [piMapObjEquivIso]

/-- Canonical isomorphism `piMapObj X id ≅ X` in any category `C`. -/
@[expose] noncomputable def piMapObjIdIso (X : GradedObject I C) [HasPiMap X (id : I → I)] :
    piMapObj X (id : I → I) ≅ X where
  hom j := πPiMapObj X (id : I → I) j j rfl
  inv j := liftPiMapObj X (id : I → I) fun i hi ↦ eqToHom (congrArg X hi.symm)
  hom_inv_id := hom_ext _ _ fun j ↦ piMapObj_ext X (id : I → I) _ _ fun i hi ↦ by
    change i = j at hi
    subst hi
    simp
  inv_hom_id := hom_ext _ _ fun j ↦ by simp

@[simp]
lemma piMapObjIdIso_hom_apply (X : GradedObject I C) [HasPiMap X (id : I → I)] (j : I) :
    (piMapObjIdIso X).hom j = πPiMapObj X (id : I → I) j j rfl :=
  rfl

@[reassoc (attr := simp)]
lemma piMapObjIdIso_inv_πPiMapObj (X : GradedObject I C) [HasPiMap X (id : I → I)]
    (i j : I) (hi : (id : I → I) i = j) :
    (piMapObjIdIso X).inv j ≫ πPiMapObj X (id : I → I) i j hi =
      eqToHom (congrArg X hi.symm) := by
  simp [piMapObjIdIso]

section EquivFunctors

variable (C)

/-- Along a bijection `e : I ≃ J`, the product pushforward `piMap C e` collapses to
`comap C e.symm` in any category `C`. -/
@[expose, simps! hom_app inv_app] noncomputable def piMapEquivIsoComapSymm (e : I ≃ J) :
    piMap C (e : I → J) ≅ comap C e.symm :=
  NatIso.ofComponents (fun X ↦ piMapObjEquivIso X e) fun {_ _} f ↦
    hom_ext _ _ fun j ↦ piMapMap_π f e (e.symm j) j (e.apply_symm_apply j)

/-- Along `id : I → I`, `piMap C id` is canonically naturally isomorphic to
`𝟭 (GradedObject I C)`. -/
@[expose, simps! hom_app inv_app] noncomputable def piMapIdIso (I : Type*) :
    piMap C (id : I → I) ≅ 𝟭 (GradedObject I C) :=
  NatIso.ofComponents (fun X ↦ piMapObjIdIso X) fun {_ _} f ↦
    hom_ext _ _ fun j ↦ piMapMap_π f (id : I → I) j j rfl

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

private noncomputable def isLimitFanSigma {α : Type*} {β : α → Type*} {Y : (a : α) → β a → C}
    [∀ a, HasProduct (Y a)] [HasProduct fun a ↦ ∏ᶜ Y a] :
    IsLimit (Fan.mk (f := fun x : Σ a, β a ↦ Y x.1 x.2) (∏ᶜ fun a ↦ ∏ᶜ Y a)
      (fun x ↦ Pi.π (fun a ↦ ∏ᶜ Y a) x.1 ≫ Pi.π (Y x.1) x.2)) :=
  Fan.IsLimit.mk _
    (fun s ↦ Pi.lift fun a ↦ Pi.lift fun b ↦ s.proj ⟨a, b⟩)
    (fun s ⟨a, b⟩ ↦ by simp only [fan_mk_proj, ← Category.assoc, Pi.lift_comp_π])
    (fun s m hm ↦ Pi.hom_ext _ _ fun a ↦ Pi.hom_ext _ _ fun b ↦ by
      simp only [Pi.lift_comp_π]
      have h_ab : m ≫ Pi.π (fun a ↦ ∏ᶜ Y a) a ≫ Pi.π (Y a) b = s.proj ⟨a, b⟩ := hm ⟨a, b⟩
      exact (Category.assoc m _ _).trans h_ab)

/-- If `C` admits discrete limits over all fibers of `p : I → J` and of `q : J → K`, then `C`
admits discrete limits over all fibers of `q ∘ p`. -/
lemma hasLimitsOfShape_fiber_comp (p : I → J) (q : J → K)
    [∀ j : J, HasLimitsOfShape (Discrete (p ⁻¹' {j})) C]
    [∀ k : K, HasLimitsOfShape (Discrete (q ⁻¹' {k})) C] (k : K) :
    HasLimitsOfShape (Discrete ((q ∘ p) ⁻¹' {k})) C where
  has_limit F := by
    let e := fiberCompEquiv p q k
    let g : (j : q ⁻¹' {k}) → p ⁻¹' {j.1} → C := fun j i ↦ F.obj ⟨e.symm ⟨j, i⟩⟩
    have hSigma :
        HasLimit (Discrete.functor (fun y : Σ j : q ⁻¹' {k}, p ⁻¹' {j.1} ↦ g y.1 y.2)) :=
      ⟨⟨_, isLimitFanSigma (Y := g)⟩⟩
    have α : Discrete.functor (F.obj ∘ Discrete.mk) ≅
        (Discrete.equivalence e).functor ⋙
          Discrete.functor (fun y : Σ j : q ⁻¹' {k}, p ⁻¹' {j.1} ↦ g y.1 y.2) :=
      Discrete.natIso fun ⟨x⟩ ↦ eqToIso (by dsimp [g]; rw [e.symm_apply_apply])
    have : HasLimit (Discrete.functor (F.obj ∘ Discrete.mk)) :=
      hasLimit_of_iso α.symm
    exact hasLimit_of_iso Discrete.natIsoFunctor.symm

/-- Objectwise composition isomorphism `piMapObj (piMapObj X p) q ≅ piMapObj X (q ∘ p)`. -/
@[expose] noncomputable def piMapObjCompIso (X : GradedObject I C) (p : I → J) (q : J → K)
    [HasPiMap X p] [HasPiMap (piMapObj X p) q] [HasPiMap X (q ∘ p)] :
    piMapObj (piMapObj X p) q ≅ piMapObj X (q ∘ p) where
  hom k := liftPiMapObj X (q ∘ p) fun i hi ↦
    πPiMapObj (piMapObj X p) q (p i) k hi ≫ πPiMapObj X p i (p i) rfl
  inv k := liftPiMapObj (piMapObj X p) q fun j hj ↦
    liftPiMapObj X p fun i hi ↦ πPiMapObj X (q ∘ p) i k (by dsimp; rw [hi, hj])
  hom_inv_id := hom_ext _ _ fun k ↦
    piMapObj_ext (piMapObj X p) q _ _ fun j hj ↦
      piMapObj_ext X p _ _ fun i hi ↦ by
        subst hi
        subst hj
        simp
  inv_hom_id := hom_ext _ _ fun k ↦
    piMapObj_ext X (q ∘ p) _ _ fun i hi ↦ by
      subst hi
      simp

@[reassoc (attr := simp)]
lemma piMapObjCompIso_hom_πPiMapObj (X : GradedObject I C) (p : I → J) (q : J → K)
    [HasPiMap X p] [HasPiMap (piMapObj X p) q] [HasPiMap X (q ∘ p)]
    (i : I) (k : K) (hik : (q ∘ p) i = k) :
    (piMapObjCompIso X p q).hom k ≫ πPiMapObj X (q ∘ p) i k hik =
      πPiMapObj (piMapObj X p) q (p i) k hik ≫ πPiMapObj X p i (p i) rfl := by
  simp [piMapObjCompIso]

@[reassoc (attr := simp)]
lemma piMapObjCompIso_inv_πPiMapObj_πPiMapObj (X : GradedObject I C) (p : I → J) (q : J → K)
    [HasPiMap X p] [HasPiMap (piMapObj X p) q] [HasPiMap X (q ∘ p)]
    (i : I) (j : J) (k : K) (hij : p i = j) (hjk : q j = k) :
    (piMapObjCompIso X p q).inv k ≫ πPiMapObj (piMapObj X p) q j k hjk ≫
        πPiMapObj X p i j hij =
      πPiMapObj X (q ∘ p) i k (by dsimp; rw [hij, hjk]) := by
  subst hij
  subst hjk
  simp [piMapObjCompIso]

section CompFunctors

variable (C)

/-- Pseudofunctorial composition isomorphism `piMap C p ⋙ piMap C q ≅ piMap C (q ∘ p)`. -/
@[expose, simps! hom_app inv_app] noncomputable def piMapCompIso (p : I → J) (q : J → K)
    [∀ j : J, HasLimitsOfShape (Discrete (p ⁻¹' {j})) C]
    [∀ k : K, HasLimitsOfShape (Discrete (q ⁻¹' {k})) C]
    [∀ k : K, HasLimitsOfShape (Discrete ((q ∘ p) ⁻¹' {k})) C] :
    piMap C p ⋙ piMap C q ≅ piMap C (q ∘ p) :=
  NatIso.ofComponents (fun X ↦ piMapObjCompIso X p q) fun {X Y} f ↦
    hom_ext _ _ fun k ↦ piMapObj_ext Y (q ∘ p) _ _ fun i hi ↦ by
      subst hi
      change (piMapMap (piMapMap f p) q (q (p i)) ≫ (piMapObjCompIso Y p q).hom (q (p i))) ≫
          πPiMapObj Y (q ∘ p) i (q (p i)) rfl =
        ((piMapObjCompIso X p q).hom (q (p i)) ≫ piMapMap f (q ∘ p) (q (p i))) ≫
          πPiMapObj Y (q ∘ p) i (q (p i)) rfl
      simp

end CompFunctors

end Comp

section Cosingle

variable {I J : Type*} {C : Type*} [Category* C] [HasTerminal C] [DecidableEq I]

section WithDecidableEqJ

variable [DecidableEq J]

/-- Fiberwise projection `((cosingle (p i)).obj A) j ⟶ ((cosingle i).obj A) i'` for `p i' = j`. -/
@[expose] noncomputable def fanCosinglePiMapObjProj (p : I → J) (i : I) (A : C) (j : J)
    (i' : I) (hi' : p i' = j) : ((cosingle (p i)).obj A) j ⟶ ((cosingle i).obj A) i' :=
  if h : i' = i then
    (cosingleObjApplyIsoOfEq (p i) A j (hi'.symm.trans (congrArg p h))).hom ≫
      (cosingleObjApplyIsoOfEq i A i' h).inv
  else
    (isTerminalCosingleObjApply i A i' h).from (((cosingle (p i)).obj A) j)

/-- Lift map `s.pt ⟶ ((cosingle (p i)).obj A) j` into a fiberwise fan `s`. -/
@[expose] noncomputable def fanCosinglePiMapObjLift (p : I → J) (i : I) (A : C) (j : J)
    (s : FanMapObjFun ((cosingle i).obj A) p j) :
    s.pt ⟶ ((cosingle (p i)).obj A) j :=
  if hj : j = p i then
    s.proj ⟨i, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hj.symm)⟩ ≫
      (cosingleObjApplyIso i A).hom ≫
        (cosingleObjApplyIsoOfEq (p i) A j hj).inv
  else
    (isTerminalCosingleObjApply (p i) A j hj).from s.pt

/-- Explicit fiberwise fan for `((cosingle i).obj A).mapObjFun p j` with cone point
`((cosingle (p i)).obj A) j`, constructed without global product assumptions on `C`. -/
@[expose, simp]
noncomputable def fanCosinglePiMapObj (p : I → J) (i : I) (A : C) (j : J) :
    FanMapObjFun ((cosingle i).obj A) p j :=
  FanMapObjFun.mk ((cosingle i).obj A) p j (((cosingle (p i)).obj A) j)
    (fanCosinglePiMapObjProj p i A j)

/-- `fanCosinglePiMapObj p i A j` is a limit fan in any category with a terminal object. -/
@[expose] noncomputable def fanCosinglePiMapObjIsLimit (p : I → J) (i : I) (A : C) (j : J) :
    IsLimit (fanCosinglePiMapObj p i A j) :=
  Fan.IsLimit.mk (fanCosinglePiMapObj p i A j)
    (fanCosinglePiMapObjLift p i A j)
    (fun s x ↦ by
      rcases x with ⟨i', hi'_mem⟩
      have hi' : p i' = j := Set.mem_singleton_iff.mp hi'_mem
      by_cases h : i' = i
      · subst h
        have hj : j = p i' := hi'.symm
        have hproj : fanCosinglePiMapObjProj p i' A j i' hi' =
            (cosingleObjApplyIsoOfEq (p i') A j hj).hom ≫ (cosingleObjApplyIso i' A).inv :=
          dite_eq_left rfl
        have hlift : fanCosinglePiMapObjLift p i' A j s =
            s.proj ⟨i', hi'_mem⟩ ≫ (cosingleObjApplyIso i' A).hom ≫
              (cosingleObjApplyIsoOfEq (p i') A j hj).inv :=
          dite_eq_left hj
        change fanCosinglePiMapObjLift p i' A j s ≫ fanCosinglePiMapObjProj p i' A j i' hi' = _
        rw [hlift, hproj]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
      · exact (isTerminalCosingleObjApply i A i' h).hom_ext _ _)
    (fun s m hm ↦ by
      by_cases hj : j = p i
      · subst hj
        change s.pt ⟶ ((cosingle (p i)).obj A) (p i) at m
        have hm_i : m ≫ fanCosinglePiMapObjProj p i A (p i) i rfl =
            s.proj ⟨i, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl)⟩ :=
          hm ⟨i, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl)⟩
        have hproj : fanCosinglePiMapObjProj p i A (p i) i rfl =
            (cosingleObjApplyIso (p i) A).hom ≫ (cosingleObjApplyIso i A).inv :=
          dite_eq_left rfl
        have hlift : fanCosinglePiMapObjLift p i A (p i) s =
            s.proj ⟨i, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl)⟩ ≫
              (cosingleObjApplyIso i A).hom ≫ (cosingleObjApplyIso (p i) A).inv :=
          dite_eq_left rfl
        rw [hproj] at hm_i
        change m = fanCosinglePiMapObjLift p i A (p i) s
        rw [hlift, ← hm_i]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
      · exact (isTerminalCosingleObjApply (p i) A j hj).hom_ext _ _)

end WithDecidableEqJ

/-- Any cosingle-degree object `(cosingle i).obj A` admits fiberwise product pushforwards along an
arbitrary map `p : I → J` without global product assumptions on `C`. -/
scoped instance hasPiMap_cosingleObj (p : I → J) (i : I) (A : C) :
    HasPiMap ((cosingle i).obj A) p := by
  classical
  exact FanMapObjFun.hasPiMap (fanCosinglePiMapObj p i A) (fanCosinglePiMapObjIsLimit p i A)

variable [DecidableEq J]

/-- Canonical isomorphism `piMapObj ((cosingle i).obj A) p ≅ (cosingle (p i)).obj A`. -/
@[expose] noncomputable def cosinglePiMapObjIso (p : I → J) (i : I) (A : C)
    [HasPiMap ((cosingle i).obj A) p] :
    piMapObj ((cosingle i).obj A) p ≅ (cosingle (p i)).obj A :=
  isoMk _ _ fun j ↦ ((fanCosinglePiMapObj p i A j).iso (fanCosinglePiMapObjIsLimit p i A j)).symm

@[reassoc (attr := simp)]
lemma cosinglePiMapObjIso_inv_πPiMapObj (p : I → J) (i : I) (A : C)
    [HasPiMap ((cosingle i).obj A) p] :
    (cosinglePiMapObjIso p i A).inv (p i) ≫ πPiMapObj ((cosingle i).obj A) p i (p i) rfl =
      (cosingleObjApplyIso (p i) A).hom ≫ (cosingleObjApplyIso i A).inv := by
  have h := FanMapObjFun.iso_hom_πPiMapObj (fanCosinglePiMapObjIsLimit p i A (p i)) i rfl
  exact h.trans (dite_eq_left rfl)

@[simp]
lemma cosinglePiMapObjIso_hom_apply (p : I → J) (i : I) (A : C)
    [HasPiMap ((cosingle i).obj A) p] :
    (cosinglePiMapObjIso p i A).hom (p i) =
      πPiMapObj ((cosingle i).obj A) p i (p i) rfl ≫
        (cosingleObjApplyIso i A).hom ≫ (cosingleObjApplyIso (p i) A).inv := by
  rw [← cancel_epi ((cosinglePiMapObjIso p i A).inv (p i)), Iso.inv_hom_id_eval,
    cosinglePiMapObjIso_inv_πPiMapObj_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

section CosingleFunctor

variable (C)

/-- Product pushforward of `cosingle i` along `p : I → J` is canonically isomorphic to
`cosingle (p i)`. -/
@[expose, simps! hom_app inv_app] noncomputable def cosingleCompPiMapIso (p : I → J)
    [∀ j : J, HasLimitsOfShape (Discrete (p ⁻¹' {j})) C] (i : I) :
    cosingle i ⋙ piMap C p ≅ cosingle (p i) :=
  NatIso.ofComponents (fun A ↦ cosinglePiMapObjIso p i A) fun {A B} f ↦
    hom_ext _ _ fun j ↦ by
      by_cases hj : j = p i
      · subst hj
        change piMapMap ((cosingle i).map f) p (p i) ≫ (cosinglePiMapObjIso p i B).hom (p i) =
          (cosinglePiMapObjIso p i A).hom (p i) ≫ (cosingle (p i)).map f (p i)
        simp
      · exact (isTerminalCosingleObjApply (p i) B j hj).hom_ext _ _

end CosingleFunctor

end Cosingle

end Coherence

/-! ### 4. Full faithfulness along injective reindexing and necessity witnesses -/

section Injective

section General

variable {I J : Type*} {C : Type*} [Category* C]

/-- In a category with a terminal object, every fiber of an injective map `p : I → J` admits
discrete limits (since each fiber is either empty or a singleton). -/
lemma hasLimitsOfShape_fiber_of_injective [HasTerminal C] {p : I → J}
    (hp : Function.Injective p) (j : J) :
    HasLimitsOfShape (Discrete (p ⁻¹' {j})) C := by
  by_cases hj : ∃ i : I, p i = j
  · obtain ⟨i, hi⟩ := hj
    have hU : Unique (p ⁻¹' {j}) :=
      { default := ⟨i, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hi)⟩
        uniq := fun x ↦ Subtype.ext (hp ((Set.mem_singleton_iff.mp x.2).trans hi.symm)) }
    exact hasLimitsOfShape_discrete_of_unique (p ⁻¹' {j}) hU
  · have : IsEmpty (p ⁻¹' {j}) := ⟨fun x ↦ hj ⟨x.1, Set.mem_singleton_iff.mp x.2⟩⟩
    exact hasLimitsOfShape_of_equivalence
      (equivalenceOfIsEmpty (Discrete.{0} PEmpty) (Discrete (p ⁻¹' {j})))

/-- When `p : I → J` is injective, the fiberwise product projection
`πPiMapObj X p i (p i) rfl : piMapObj X p (p i) ⟶ X i` is an isomorphism. -/
lemma isIso_πPiMapObj_of_injective (X : GradedObject I C) {p : I → J} [HasPiMap X p]
    (hp : Function.Injective p) (i : I) :
    IsIso (πPiMapObj X p i (p i) rfl) :=
  ⟨⟨liftPiMapObj X p fun i' hi' ↦ eqToHom (congrArg X (hp hi').symm),
    by
      refine piMapObj_ext X p _ _ fun i' hi' ↦ ?_
      obtain rfl := hp hi'
      simp,
    by simp⟩⟩

section InjectiveFunctors

variable (C)

/-- Along an injective map `p : I → J`, each component of the counit of `comapPiMapAdjunction C p`
is an isomorphism. -/
lemma isIso_comapPiMapAdjunction_counit_app_of_injective {p : I → J}
    [∀ j : J, HasLimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (hp : Function.Injective p) (Y : GradedObject I C) :
    IsIso ((comapPiMapAdjunction C p).counit.app Y) := by
  have : ∀ i : I, IsIso ((comapPiMapAdjunction C p).counit.app Y i) := fun i ↦ by
    rw [comapPiMapAdjunction_counit_app_apply]
    exact isIso_πPiMapObj_of_injective Y hp i
  exact isIso_of_isIso_apply ((comapPiMapAdjunction C p).counit.app Y)

/-- Along an injective map `p : I → J`, the counit of `comapPiMapAdjunction C p` is a natural
isomorphism. -/
lemma isIso_comapPiMapAdjunction_counit_of_injective {p : I → J}
    [∀ j : J, HasLimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (hp : Function.Injective p) :
    IsIso (comapPiMapAdjunction C p).counit := by
  have := isIso_comapPiMapAdjunction_counit_app_of_injective C hp
  exact NatIso.isIso_of_isIso_app _

/-- Along an injective map `p : I → J`, the product pushforward `piMap C p` is fully faithful. -/
@[expose] noncomputable def fullyFaithfulPiMapOfInjective {p : I → J}
    [∀ j : J, HasLimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (hp : Function.Injective p) :
    (piMap C p).FullyFaithful := by
  have := isIso_comapPiMapAdjunction_counit_of_injective C hp
  exact (comapPiMapAdjunction C p).fullyFaithfulROfIsIsoCounit

/-- Along an injective map `p : I → J`, `piMap C p` is full. -/
lemma full_piMap_of_injective {p : I → J}
    [∀ j : J, HasLimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (hp : Function.Injective p) :
    (piMap C p).Full :=
  (fullyFaithfulPiMapOfInjective C hp).full

/-- Along an injective map `p : I → J`, `piMap C p` is faithful. -/
lemma faithful_piMap_of_injective {p : I → J}
    [∀ j : J, HasLimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (hp : Function.Injective p) :
    (piMap C p).Faithful :=
  (fullyFaithfulPiMapOfInjective C hp).faithful

end InjectiveFunctors

end General

section ModuleWitness

variable (R : Type u) [Ring R]

/-- Positive witness: along the injective inclusion `Fin.castSucc : Fin 1 → Fin 2`, product
pushforward on `ModuleCat R` is full. -/
theorem full_piMap_fin_one_to_fin_two :
    (piMap (ModuleCat.{u} R) (Fin.castSucc : Fin 1 → Fin 2)).Full :=
  full_piMap_of_injective (ModuleCat.{u} R) (Fin.castSucc_injective 1)

/-- Necessity witness: over any nontrivial ring `R`, the product pushforward along the
non-injective folding map `fun _ : Fin 2 ↦ (0 : Fin 1)` on `ModuleCat R` is not full. -/
theorem not_full_piMap_fin_two_to_fin_one [Nontrivial R] :
    ¬ (piMap (ModuleCat.{u} R) (fun _ : Fin 2 ↦ (0 : Fin 1))).Full := by
  intro hFull
  let p : Fin 2 → Fin 1 := fun _ ↦ 0
  let M : ModuleCat.{u} R := ModuleCat.of R R
  let X : GradedObject (Fin 2) (ModuleCat.{u} R) := fun _ ↦ M
  let swapPiMor : piMapObj X p ⟶ piMapObj X p :=
    fun j ↦ liftPiMapObj X p fun i _ ↦
      πPiMapObj X p (if i = 0 then 1 else 0) j (Subsingleton.elim _ j)
  let incl₁ : M ⟶ piMapObj X p 0 :=
    liftPiMapObj X p fun i _ ↦ if i = 0 then 0 else 𝟙 M
  obtain ⟨f, hf⟩ := hFull.map_surjective swapPiMor
  have h0 : piMapMap f p 0 = swapPiMor 0 := congrArg (fun g ↦ g 0) hf
  have hL : incl₁ ≫ piMapMap f p 0 ≫ πPiMapObj X p 0 0 rfl = 0 := by
    rw [piMapMap_π]
    have hπ0 : incl₁ ≫ πPiMapObj X p 0 0 rfl = 0 := by simp [incl₁]
    rw [← Category.assoc, hπ0, zero_comp]
  have hR : incl₁ ≫ piMapMap f p 0 ≫ πPiMapObj X p 0 0 rfl = 𝟙 M := by
    rw [h0]
    have hswap : swapPiMor 0 ≫ πPiMapObj X p 0 0 rfl = πPiMapObj X p 1 0 rfl := by
      simp [swapPiMor]
    rw [hswap]
    simp [incl₁]
  have hid : (𝟙 M : M ⟶ M) = 0 := hR.symm.trans hL
  have hone : (1 : R) = 0 := by
    simpa using congrArg (fun g : M ⟶ M ↦ g.hom (1 : R)) hid
  exact one_ne_zero hone

end ModuleWitness

end Injective

end PaperLib.CategoryTheory.GradedObject
