/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic

import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory

/-!
# Full subcategories and the simplicial nerve

Given an object property `P : ObjectProperty C` on an enriched ordinary category `C` over a
monoidal category `V`, Mathlib equips the full subcategory `P.FullSubcategory` with an inherited
`EnrichedOrdinaryCategory V` structure whose hom-objects, enriched identities, and enriched
compositions coincide definitionally with those of `C`. This module develops the enriched
inclusion functor `PaperLib.CategoryTheory.ObjectProperty.enrichedIota`, the universal enriched lift
`PaperLib.CategoryTheory.ObjectProperty.enrichedLift` and equivalence
`PaperLib.CategoryTheory.ObjectProperty.enrichedLiftEquiv`, and their specialization to the
simplicial (homotopy coherent) nerve `SimplicialNerve` when `C` is a simplicial category
(`V = SSet`).

All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Specifically, `PaperLib.CategoryTheory.ObjectProperty.simplicialNerveFullSubcategoryIso`
establishes a canonical isomorphism between `SimplicialNerve P.FullSubcategory` and the full
enhanced subcomplex `(SimplicialNerve C).fullEnhancedSubcategory` spanned by vertices whose
underlying objects satisfy `P`, intertwining `simplicialNerveMap (enrichedIota SSet P)` with the
subcomplex inclusion and commuting with `SimplicialNerve.fromNerve` and
`P.nerveFullSubcategoryIso`. Consequently, `simplicialNerveMap (enrichedIota SSet P)` induces
isomorphisms on all right mapping spaces
(`isIso_rightMappingSpace_map_simplicialNerveMap_enrichedIota`)
and is therefore fully faithful
(`isFullyFaithful_simplicialNerveMap_enrichedIota`), while
`P.FullSubcategory` inherits local Kan fibrancy and quasicategory structure on its simplicial
nerve whenever `C` is locally Kan.

## Main definitions

* `PaperLib.CategoryTheory.ObjectProperty.enrichedIota`: the `V`-enriched full subcategory inclusion
  functor `EnrichedFunctor V P.FullSubcategory C`.
* `PaperLib.CategoryTheory.ObjectProperty.enrichedLift`: universal lift of a `V`-enriched functor
  `F : EnrichedFunctor V E C` with `∀ x, P (F.obj x)` to `EnrichedFunctor V E P.FullSubcategory`.
* `PaperLib.CategoryTheory.ObjectProperty.enrichedLiftEquiv`: the bundled equivalence
  `EnrichedFunctor V E P.FullSubcategory ≃ {F : EnrichedFunctor V E C // ∀ x, P (F.obj x)}`.
* `PaperLib.CategoryTheory.ObjectProperty.simplicialNerveFullSubcategoryIso`: canonical isomorphism
  `SimplicialNerve P.FullSubcategory ≅ (SimplicialNerve C).fullEnhancedSubcategory ...`.
* `PaperLib.CategoryTheory.ObjectProperty.fullEnhancedSubcategoryFromNerve`: restriction of
  `SimplicialNerve.fromNerve C` to the full enhanced subcategories on `P`.

## Main results

* `PaperLib.CategoryTheory.ObjectProperty.mem_fullEnhancedSubcategory_simplicialNerve_iff`:
  vertexwise characterization of simplices in `(SimplicialNerve C).fullEnhancedSubcategory`.
* `PaperLib.CategoryTheory.ObjectProperty.fromNerve_comp_simplicialNerveFullSubcategoryIso_hom`:
  compatibility of `simplicialNerveFullSubcategoryIso` with `SimplicialNerve.fromNerve` and
  `P.nerveFullSubcategoryIso`.
* `isIso_rightMappingSpace_map_simplicialNerveMap_enrichedIota`,
  `isFullyFaithful_simplicialNerveMap_enrichedIota`:
  isomorphism on all right mapping spaces and `SSet.IsFullyFaithful` instance for
  `simplicialNerveMap (enrichedIota SSet P)`.
* `PaperLib.CategoryTheory.ObjectProperty.kanComplex_sHom_fullSubcategory`,
  `PaperLib.CategoryTheory.ObjectProperty.quasicategory_simplicialNerve_fullSubcategory`: local Kan
  and quasicategory inheritance for `P.FullSubcategory` when `C` is locally Kan.

## References

* J.-M. Cordier, *Sur la notion de diagramme homotopiquement cohérent*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **23** (1982), no. 1, 93–112.
* [E. Riehl and D. Verity, *Elements of ∞-Category Theory*][RiehlVerity2022] (2022),
  Cambridge Studies in Advanced Mathematics, Cambridge University Press,
  doi:10.1017/9781108936880.

## Tags

simplicial set, simplicial category, simplicial nerve, full subcategory, quasicategory,
fully faithful
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite Simplicial

universe v' v u' u u₁ u₂

namespace PaperLib.CategoryTheory.ObjectProperty

open _root_.CategoryTheory

/-! ### Enriched full subcategory inclusion and universal lift -/

section Enriched

variable (V : Type u') [Category.{v'} V] [MonoidalCategory V]
  {C : Type u} [Category.{v} C] [EnrichedOrdinaryCategory V C]

/-- The `V`-enriched inclusion functor `P.FullSubcategory ⥤ C` of the full subcategory on an
object property `P` in a `V`-enriched ordinary category `C`, sending each object `X` to `X.obj`
and acting as the identity on every enriched hom-object `X.obj ⟶[V] Y.obj`. -/
@[expose]
def enrichedIota (P : ObjectProperty C) : EnrichedFunctor V P.FullSubcategory C where
  obj X := X.obj
  map X Y := 𝟙 (X.obj ⟶[V] Y.obj)
  map_id X := Category.comp_id (eId V X.obj)
  map_comp X Y Z :=
    (Category.comp_id (eComp V X.obj Y.obj Z.obj)).trans
      ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_tensorHom_id _ _).symm))

/-- Explicit structural unfolding of `PaperLib.CategoryTheory.ObjectProperty.enrichedIota`. -/
lemma enrichedIota_def (P : ObjectProperty C) :
    enrichedIota V P =
      { obj := fun X ↦ X.obj
        map := fun X Y ↦ 𝟙 (X.obj ⟶[V] Y.obj)
        map_id := fun X ↦ Category.comp_id (eId V X.obj)
        map_comp := fun X Y Z ↦
          (Category.comp_id (eComp V X.obj Y.obj Z.obj)).trans
            ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_tensorHom_id _ _).symm)) } :=
  (rfl)

/-- On objects, the enriched inclusion `enrichedIota V P` sends `X : P.FullSubcategory` to its
underlying object `X.obj` in `C`. -/
@[simp, grind =]
lemma enrichedIota_obj (P : ObjectProperty C) (X : P.FullSubcategory) :
    (enrichedIota V P).obj X = X.obj :=
  (rfl)

/-- On enriched hom-objects, `enrichedIota V P` acts as the identity morphism on
`X.obj ⟶[V] Y.obj`. -/
@[simp, grind =]
lemma enrichedIota_map (P : ObjectProperty C) (X Y : P.FullSubcategory) :
    (enrichedIota V P).map X Y = 𝟙 (X.obj ⟶[V] Y.obj) :=
  (rfl)

/-- Universal lift of a `V`-enriched functor `F : EnrichedFunctor V E C` whose object images
all satisfy `P` to a `V`-enriched functor `EnrichedFunctor V E P.FullSubcategory`. -/
@[expose]
def enrichedLift (P : ObjectProperty C) {E : Type u₁} [EnrichedCategory V E]
    (F : EnrichedFunctor V E C) (hF : ∀ x, P (F.obj x)) :
    EnrichedFunctor V E P.FullSubcategory where
  obj x := ⟨F.obj x, hF x⟩
  map x y := F.map x y
  map_id x := F.map_id x
  map_comp x y z := F.map_comp x y z

/-- Explicit structural unfolding of `PaperLib.CategoryTheory.ObjectProperty.enrichedLift`. -/
lemma enrichedLift_def (P : ObjectProperty C) {E : Type u₁} [EnrichedCategory V E]
    (F : EnrichedFunctor V E C) (hF : ∀ x, P (F.obj x)) :
    enrichedLift V P F hF =
      { obj := fun x ↦ ⟨F.obj x, hF x⟩
        map := fun x y ↦ F.map x y
        map_id := fun x ↦ F.map_id x
        map_comp := fun x y z ↦ F.map_comp x y z } :=
  (rfl)

/-- On objects, `enrichedLift V P F hF` sends `x : E` to `⟨F.obj x, hF x⟩`. -/
@[simp, grind =]
lemma enrichedLift_obj (P : ObjectProperty C) {E : Type u₁} [EnrichedCategory V E]
    (F : EnrichedFunctor V E C) (hF : ∀ x, P (F.obj x)) (x : E) :
    (enrichedLift V P F hF).obj x = ⟨F.obj x, hF x⟩ :=
  (rfl)

/-- On enriched hom-objects, `enrichedLift V P F hF` agrees with `F.map x y`. -/
@[simp, grind =]
lemma enrichedLift_map (P : ObjectProperty C) {E : Type u₁} [EnrichedCategory V E]
    (F : EnrichedFunctor V E C) (hF : ∀ x, P (F.obj x)) (x y : E) :
    (enrichedLift V P F hF).map x y = F.map x y :=
  (rfl)

/-- Postcomposing `enrichedLift V P F hF` with the enriched inclusion `enrichedIota V P`
recovers `F` on the nose. -/
@[simp]
lemma enrichedLift_comp_enrichedIota (P : ObjectProperty C) {E : Type u₁} [EnrichedCategory V E]
    (F : EnrichedFunctor V E C) (hF : ∀ x, P (F.obj x)) :
    (enrichedLift V P F hF).comp V (enrichedIota V P) = F :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun x y ↦ by
    change (F.map x y ≫ 𝟙 (F.obj x ⟶[V] F.obj y)) ≫ 𝟙 (F.obj x ⟶[V] F.obj y) = F.map x y
    simp only [Category.comp_id]

/-- Lifting `G.comp V (enrichedIota V P)` back into `P.FullSubcategory` recovers `G` on the nose. -/
@[simp]
lemma enrichedLift_enrichedIota (P : ObjectProperty C) {E : Type u₁} [EnrichedCategory V E]
    (G : EnrichedFunctor V E P.FullSubcategory) :
    enrichedLift V P (G.comp V (enrichedIota V P)) (fun x ↦ (G.obj x).property) = G :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun x y ↦ by
    change (G.map x y ≫ 𝟙 ((G.obj x).obj ⟶[V] (G.obj y).obj)) ≫
        𝟙 (G.obj x ⟶[V] G.obj y) = G.map x y
    exact (Category.comp_id _).trans (Category.comp_id _)

/-- Precomposing an enriched lift `enrichedLift V P F hF` with an enriched functor `K` equals the
enriched lift of `K.comp V F`. -/
@[simp]
lemma comp_enrichedLift (P : ObjectProperty C) {E₁ : Type u₁} [EnrichedCategory V E₁]
    {E₂ : Type u₂} [EnrichedCategory V E₂] (K : EnrichedFunctor V E₁ E₂)
    (F : EnrichedFunctor V E₂ C) (hF : ∀ x, P (F.obj x)) :
    K.comp V (enrichedLift V P F hF) =
      enrichedLift V P (K.comp V F) (fun x ↦ hF (K.obj x)) :=
  (rfl)

/-- Two `V`-enriched functors into `P.FullSubcategory` are equal if and only if their
postcompositions with `enrichedIota V P` are equal. -/
lemma comp_enrichedIota_injective (P : ObjectProperty C) {E : Type u₁} [EnrichedCategory V E] :
    Function.Injective
      (fun G : EnrichedFunctor V E P.FullSubcategory ↦ G.comp V (enrichedIota V P)) :=
  fun G₁ G₂ h ↦ by
    have h' :
        enrichedLift V P (G₁.comp V (enrichedIota V P)) (fun x ↦ (G₁.obj x).property) =
          enrichedLift V P (G₂.comp V (enrichedIota V P)) (fun x ↦ (G₂.obj x).property) := by
      congr 1
    rwa [enrichedLift_enrichedIota V P G₁, enrichedLift_enrichedIota V P G₂] at h'

/-- Universal equivalence identifying `V`-enriched functors `E ⥤ P.FullSubcategory` with
`V`-enriched functors `F : E ⥤ C` such that `P (F.obj x)` holds for every `x : E`. -/
def enrichedLiftEquiv (P : ObjectProperty C) (E : Type u₁) [EnrichedCategory V E] :
    EnrichedFunctor V E P.FullSubcategory ≃ {F : EnrichedFunctor V E C // ∀ x, P (F.obj x)} where
  toFun G := ⟨G.comp V (enrichedIota V P), fun x ↦ (G.obj x).property⟩
  invFun F := enrichedLift V P F.1 F.2
  left_inv G := enrichedLift_enrichedIota V P G
  right_inv F := Subtype.ext (enrichedLift_comp_enrichedIota V P F.1 F.2)

/-- Explicit structural unfolding of `PaperLib.CategoryTheory.ObjectProperty.enrichedLiftEquiv`. -/
lemma enrichedLiftEquiv_def (P : ObjectProperty C) (E : Type u₁) [EnrichedCategory V E] :
    enrichedLiftEquiv V P E =
      { toFun := fun G ↦ ⟨G.comp V (enrichedIota V P), fun x ↦ (G.obj x).property⟩
        invFun := fun F ↦ enrichedLift V P F.1 F.2
        left_inv := fun G ↦ enrichedLift_enrichedIota V P G
        right_inv := fun F ↦ Subtype.ext (enrichedLift_comp_enrichedIota V P F.1 F.2) } :=
  (rfl)

/-- The underlying enriched functor of `enrichedLiftEquiv V P E G` is the postcomposition
`G.comp V (enrichedIota V P)`. -/
@[simp, grind =]
lemma enrichedLiftEquiv_apply_coe (P : ObjectProperty C) {E : Type u₁} [EnrichedCategory V E]
    (G : EnrichedFunctor V E P.FullSubcategory) :
    (enrichedLiftEquiv V P E G).1 = G.comp V (enrichedIota V P) :=
  (rfl)

/-- The inverse of `enrichedLiftEquiv V P E` evaluates as `enrichedLift V P F.1 F.2`. -/
@[simp, grind =]
lemma enrichedLiftEquiv_symm_apply (P : ObjectProperty C) {E : Type u₁} [EnrichedCategory V E]
    (F : {F : EnrichedFunctor V E C // ∀ x, P (F.obj x)}) :
    (enrichedLiftEquiv V P E).symm F = enrichedLift V P F.1 F.2 :=
  (rfl)

end Enriched

/-! ### Simplicial nerve of a full simplicial subcategory -/

section SimplicialNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (P : ObjectProperty C)

/-- Postcomposing `SimplicialThickening.ofFunctor G` with `enrichedIota SSet P` coincides with
`SimplicialThickening.ofFunctor (G ⋙ P.ι)`. -/
lemma ofFunctor_comp_enrichedIota {J : Type v} [LinearOrder J] (G : J ⥤ P.FullSubcategory) :
    (SimplicialThickening.ofFunctor G).comp SSet (enrichedIota SSet P) =
      SimplicialThickening.ofFunctor (G ⋙ P.ι) := by
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun i j ↦ ?_
  by_cases h : i.as ≤ j.as
  · change ((SimplicialThickening.ofFunctor G).map i j ≫ 𝟙 _) ≫ 𝟙 _ =
      (SimplicialThickening.ofFunctor (G ⋙ P.ι)).map i j
    rw [Category.comp_id, Category.comp_id]
    exact (SimplicialThickening.ofFunctor_map_eq _ h).trans
      (SimplicialThickening.ofFunctor_map_eq _ h).symm
  · ext k p
    exact absurd (SimplicialThickening.Path.le (p.obj 0)) h

private lemma simplicialNerve_map_const_obj_zero {n : ℕ} (x : (SimplicialNerve C) _⦋n⦌)
    (i : Fin (n + 1)) :
    ((SimplicialNerve C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x).obj ⟨⟨0⟩⟩ =
      x.obj ⟨⟨i⟩⟩ :=
  (rfl)

/-- Vertexwise characterization of membership of an `n`-simplex of `SimplicialNerve C` in the
full enhanced subcategory spanned by vertices whose `0`-th object satisfies `P`. -/
lemma mem_fullEnhancedSubcategory_simplicialNerve_obj_zero_iff {n : ℕ}
    (x : (SimplicialNerve C) _⦋n⦌) :
    x ∈ ((SimplicialNerve C).fullEnhancedSubcategory (fun v ↦ P (v.obj ⟨⟨0⟩⟩))).obj (op ⦋n⦌) ↔
      ∀ i : Fin (n + 1), P (x.obj ⟨⟨i⟩⟩) := by
  simp only [SSet.mem_fullEnhancedSubcategory_obj_iff_forall_fin,
    simplicialNerve_map_const_obj_zero]

/-- An `n`-simplex of `SimplicialNerve C` lies in the full enhanced subcategory determined by `P`
via `SimplicialNerve.vertexEquiv` if and only if every vertex object `x.obj ⟨⟨i⟩⟩`
(`i : Fin (n + 1)`) satisfies `P`. -/
lemma mem_fullEnhancedSubcategory_simplicialNerve_iff {n : ℕ}
    (x : (SimplicialNerve C) _⦋n⦌) :
    x ∈ ((SimplicialNerve C).fullEnhancedSubcategory
      (fun v ↦ P (SimplicialNerve.vertexEquiv C v))).obj (op ⦋n⦌) ↔
      ∀ i : Fin (n + 1), P (x.obj ⟨⟨i⟩⟩) := by
  simp only [SimplicialNerve.vertexEquiv_apply,
    mem_fullEnhancedSubcategory_simplicialNerve_obj_zero_iff]

/-- Degree-polymorphic characterization of membership in the full enhanced subcategory of
`SimplicialNerve C` determined by `P`. -/
lemma mem_fullEnhancedSubcategory_simplicialNerve_obj_iff {n : SimplexCategoryᵒᵖ}
    (x : (SimplicialNerve C).obj n) :
    x ∈ ((SimplicialNerve C).fullEnhancedSubcategory
      (fun v ↦ P (SimplicialNerve.vertexEquiv C v))).obj n ↔
      ∀ i : Fin (n.unop.len + 1), P (x.obj ⟨⟨i⟩⟩) := by
  obtain ⟨m⟩ := n
  obtain ⟨k, rfl⟩ : ∃ k, m = ⦋k⦌ := ⟨m.len, rfl⟩
  exact mem_fullEnhancedSubcategory_simplicialNerve_iff P x

/-- On vertices, `simplicialNerveMap (enrichedIota SSet P)` intertwines
`SimplicialNerve.vertexEquiv` with the underlying object projection `FullSubcategory.obj`. -/
lemma vertexEquiv_simplicialNerveMap_enrichedIota
    (x : (SimplicialNerve P.FullSubcategory) _⦋0⦌) :
    SimplicialNerve.vertexEquiv C ((simplicialNerveMap (enrichedIota SSet P)).app (op ⦋0⦌) x) =
      (SimplicialNerve.vertexEquiv P.FullSubcategory x).obj := by
  rw [SimplicialNerve.vertexEquiv_apply, SimplicialNerve.vertexEquiv_apply, simplicialNerveMap_app]
  rfl

private lemma fromNerve_app_zero_obj_zero (x : (nerve C) _⦋0⦌) :
    ((SimplicialNerve.fromNerve C).app (op ⦋0⦌) x).obj ⟨⟨0⟩⟩ = nerveEquiv x := by
  rw [SimplicialNerve.fromNerve_app_apply]
  rfl

private lemma vertexEquiv_fromNerve_app_zero (x : (nerve C) _⦋0⦌) :
    SimplicialNerve.vertexEquiv C ((SimplicialNerve.fromNerve C).app (op ⦋0⦌) x) =
      nerveEquiv x := by
  rw [SimplicialNerve.vertexEquiv_apply, fromNerve_app_zero_obj_zero]

/-- Range bound showing that `simplicialNerveMap (enrichedIota SSet P)` lands inside the full
enhanced subcategory of `SimplicialNerve C` on `P`. -/
lemma range_simplicialNerveMap_enrichedIota_le :
    SSet.Subcomplex.range (simplicialNerveMap (enrichedIota SSet P)) ≤
      (SimplicialNerve C).fullEnhancedSubcategory
        (fun v ↦ P (SimplicialNerve.vertexEquiv C v)) := by
  rw [SSet.range_le_fullEnhancedSubcategory_iff]
  intro y
  rw [vertexEquiv_simplicialNerveMap_enrichedIota, SimplicialNerve.vertexEquiv_apply]
  exact (y.obj ⟨⟨0⟩⟩).property

private def simplicialNerveFullSubcategoryInv :
    ((SimplicialNerve C).fullEnhancedSubcategory
      (fun v ↦ P (SimplicialNerve.vertexEquiv C v)) : SSet) ⟶
      SimplicialNerve P.FullSubcategory where
  app n := ↾fun x ↦ enrichedLift SSet P x.1 fun i ↦
    (mem_fullEnhancedSubcategory_simplicialNerve_obj_iff P x.1).1 x.2 i.as.down
  naturality _ _ _ := by
    ext x
    rfl

/-- The simplicial nerve of the full subcategory `P.FullSubcategory` is canonically isomorphic to
the full enhanced subcomplex of `SimplicialNerve C` spanned by vertices whose underlying object
satisfies `P`. -/
def simplicialNerveFullSubcategoryIso :
    SimplicialNerve P.FullSubcategory ≅
      ((SimplicialNerve C).fullEnhancedSubcategory
        (fun v ↦ P (SimplicialNerve.vertexEquiv C v)) : SSet) where
  hom := SSet.Subcomplex.lift (simplicialNerveMap (enrichedIota SSet P))
    (range_simplicialNerveMap_enrichedIota_le P)
  inv := simplicialNerveFullSubcategoryInv P
  hom_inv_id := by
    ext n x
    let y := (SSet.Subcomplex.lift (simplicialNerveMap (enrichedIota SSet P))
      (range_simplicialNerveMap_enrichedIota_le P)).app n x
    change enrichedLift SSet P y.1
      (fun i ↦ (mem_fullEnhancedSubcategory_simplicialNerve_obj_iff P y.1).1 y.2 i.as.down) = x
    have hy : y.1 = x.comp SSet (enrichedIota SSet P) :=
      (SSet.Subcomplex.lift_app_coe _ _ x).trans (simplicialNerveMap_app (enrichedIota SSet P) n x)
    refine comp_enrichedIota_injective SSet P ?_
    exact (enrichedLift_comp_enrichedIota SSet P y.1 _).trans hy
  inv_hom_id := by
    ext n x
    apply Subtype.ext
    let z := (simplicialNerveFullSubcategoryInv P).app n x
    have hz :
        ((SSet.Subcomplex.lift (simplicialNerveMap (enrichedIota SSet P))
          (range_simplicialNerveMap_enrichedIota_le P)).app n z).1 =
          z.comp SSet (enrichedIota SSet P) :=
      (SSet.Subcomplex.lift_app_coe _ _ z).trans (simplicialNerveMap_app (enrichedIota SSet P) n z)
    exact hz.trans (enrichedLift_comp_enrichedIota SSet P x.1 _)

/-- Under `simplicialNerveFullSubcategoryIso`, the subcomplex inclusion of the full enhanced
subcategory corresponds to `simplicialNerveMap (enrichedIota SSet P)`. -/
@[reassoc (attr := simp)]
lemma simplicialNerveFullSubcategoryIso_hom_iota :
    (simplicialNerveFullSubcategoryIso P).hom ≫ SSet.Subcomplex.ι _ =
      simplicialNerveMap (enrichedIota SSet P) :=
  SSet.Subcomplex.lift_ι (simplicialNerveMap (enrichedIota SSet P))
    (range_simplicialNerveMap_enrichedIota_le P)

/-- Under the inverse of `simplicialNerveFullSubcategoryIso`, postcomposing with
`simplicialNerveMap (enrichedIota SSet P)` recovers the subcomplex inclusion. -/
@[reassoc (attr := simp)]
lemma simplicialNerveFullSubcategoryIso_inv_simplicialNerveMap :
    (simplicialNerveFullSubcategoryIso P).inv ≫ simplicialNerveMap (enrichedIota SSet P) =
      SSet.Subcomplex.ι _ := by
  rw [Iso.inv_comp_eq]
  exact (simplicialNerveFullSubcategoryIso_hom_iota P).symm

/-- On `n`-simplices, the forward map of `simplicialNerveFullSubcategoryIso` postcomposes with
`enrichedIota SSet P`. -/
@[simp, grind =]
lemma simplicialNerveFullSubcategoryIso_hom_app_coe (n : SimplexCategoryᵒᵖ)
    (x : (SimplicialNerve P.FullSubcategory).obj n) :
    dsimp% ((simplicialNerveFullSubcategoryIso P).hom.app n x).1 =
      x.comp SSet (enrichedIota SSet P) :=
  (SSet.Subcomplex.lift_app_coe (simplicialNerveMap (enrichedIota SSet P))
    (range_simplicialNerveMap_enrichedIota_le P) x).trans
    (simplicialNerveMap_app (enrichedIota SSet P) n x)

/-- On `n`-simplices, the inverse map of `simplicialNerveFullSubcategoryIso` lifts the simplicial
functor into `P.FullSubcategory`. -/
@[simp, grind =]
lemma simplicialNerveFullSubcategoryIso_inv_app (n : SimplexCategoryᵒᵖ)
    (x : ((SimplicialNerve C).fullEnhancedSubcategory
      (fun v ↦ P (SimplicialNerve.vertexEquiv C v))).obj n) :
    dsimp% (simplicialNerveFullSubcategoryIso P).inv.app n x =
      enrichedLift SSet P x.1 (fun i ↦
        (mem_fullEnhancedSubcategory_simplicialNerve_obj_iff P x.1).1 x.2 i.as.down) :=
  (rfl)

/-- The comparison map `SimplicialNerve.fromNerve` commutes with full subcategory inclusions. -/
@[reassoc]
lemma fromNerve_comp_simplicialNerveMap_enrichedIota :
    SimplicialNerve.fromNerve P.FullSubcategory ≫ simplicialNerveMap (enrichedIota SSet P) =
      nerveMap P.ι ≫ SimplicialNerve.fromNerve C := by
  ext n G
  let U := Monotone.functor (f := (ULift.down : ULift.{v} (Fin (n.unop.len + 1)) → _))
    fun _ _ h ↦ h
  exact ((simplicialNerveMap_app (enrichedIota SSet P) n _).trans
    ((congrArg (fun H ↦ H.comp SSet (enrichedIota SSet P))
      (SimplicialNerve.fromNerve_app_apply P.FullSubcategory n G)).trans
      (ofFunctor_comp_enrichedIota P (U ⋙ G)))).trans
    (SimplicialNerve.fromNerve_app_apply C n ((nerveMap P.ι).app n G)).symm

/-- Range bound showing that `SimplicialNerve.fromNerve C` carries the full enhanced subcategory of
`nerve C` on `P` into the full enhanced subcategory of `SimplicialNerve C` on `P`. -/
lemma range_iota_comp_fromNerve_le :
    SSet.Subcomplex.range
        (((nerve C).fullEnhancedSubcategory (fun x ↦ P (nerveEquiv x))).ι ≫
          SimplicialNerve.fromNerve C) ≤
      (SimplicialNerve C).fullEnhancedSubcategory
        (fun v ↦ P (SimplicialNerve.vertexEquiv C v)) := by
  rw [SSet.range_le_fullEnhancedSubcategory_iff]
  intro y
  change P (SimplicialNerve.vertexEquiv C ((SimplicialNerve.fromNerve C).app (op ⦋0⦌) y.1))
  rw [vertexEquiv_fromNerve_app_zero]
  exact (SSet.mem_fullEnhancedSubcategory_obj_zero_iff
    (fun x ↦ P (nerveEquiv x)) y.1).1 y.2

/-- The comparison map `SimplicialNerve.fromNerve C` restricted to the full enhanced subcategories
on `P`. -/
def fullEnhancedSubcategoryFromNerve :
    ((nerve C).fullEnhancedSubcategory (fun x ↦ P (nerveEquiv x)) : SSet) ⟶
      ((SimplicialNerve C).fullEnhancedSubcategory
        (fun v ↦ P (SimplicialNerve.vertexEquiv C v)) : SSet) :=
  SSet.Subcomplex.lift
    (((nerve C).fullEnhancedSubcategory (fun x ↦ P (nerveEquiv x))).ι ≫
      SimplicialNerve.fromNerve C)
    (range_iota_comp_fromNerve_le P)

/-- Explicit structural unfolding of
`PaperLib.CategoryTheory.ObjectProperty.fullEnhancedSubcategoryFromNerve`. -/
lemma fullEnhancedSubcategoryFromNerve_def :
    fullEnhancedSubcategoryFromNerve P =
      SSet.Subcomplex.lift
        (((nerve C).fullEnhancedSubcategory (fun x ↦ P (nerveEquiv x))).ι ≫
          SimplicialNerve.fromNerve C)
        (range_iota_comp_fromNerve_le P) :=
  (rfl)

/-- Postcomposing `fullEnhancedSubcategoryFromNerve P` with the subcomplex inclusion of
`(SimplicialNerve C).fullEnhancedSubcategory` recovers `SimplicialNerve.fromNerve C` restricted to
the full enhanced subcategory of `nerve C`. -/
@[reassoc (attr := simp)]
lemma fullEnhancedSubcategoryFromNerve_iota :
    fullEnhancedSubcategoryFromNerve P ≫ SSet.Subcomplex.ι _ =
      SSet.Subcomplex.ι _ ≫ SimplicialNerve.fromNerve C :=
  SSet.Subcomplex.lift_ι _ _

/-- On `n`-simplices, the underlying simplex of `(fullEnhancedSubcategoryFromNerve P).app n x` is
`(SimplicialNerve.fromNerve C).app n x.1`. -/
@[simp, grind =]
lemma fullEnhancedSubcategoryFromNerve_app_coe (n : SimplexCategoryᵒᵖ)
    (x : ((nerve C).fullEnhancedSubcategory (fun v ↦ P (nerveEquiv v))).obj n) :
    dsimp% ((fullEnhancedSubcategoryFromNerve P).app n x).1 =
      (SimplicialNerve.fromNerve C).app n x.1 :=
  SSet.Subcomplex.lift_app_coe
    (((nerve C).fullEnhancedSubcategory (fun v ↦ P (nerveEquiv v))).ι ≫
      SimplicialNerve.fromNerve C)
    (range_iota_comp_fromNerve_le P) x

/-- The full-subcategory nerve isomorphisms `simplicialNerveFullSubcategoryIso P` and
`P.nerveFullSubcategoryIso` commute with `SimplicialNerve.fromNerve`. -/
@[reassoc]
lemma fromNerve_comp_simplicialNerveFullSubcategoryIso_hom :
    SimplicialNerve.fromNerve P.FullSubcategory ≫ (simplicialNerveFullSubcategoryIso P).hom =
      P.nerveFullSubcategoryIso.hom ≫ fullEnhancedSubcategoryFromNerve P := by
  rw [← cancel_mono (SSet.Subcomplex.ι _), Category.assoc, Category.assoc,
    simplicialNerveFullSubcategoryIso_hom_iota, fullEnhancedSubcategoryFromNerve_iota,
    ObjectProperty.nerveFullSubcategoryIso_hom_ι_assoc,
    fromNerve_comp_simplicialNerveMap_enrichedIota]

/-- Inverse form of `fromNerve_comp_simplicialNerveFullSubcategoryIso_hom`. -/
@[reassoc]
lemma nerveFullSubcategoryIso_inv_comp_fromNerve :
    P.nerveFullSubcategoryIso.inv ≫ SimplicialNerve.fromNerve P.FullSubcategory =
      fullEnhancedSubcategoryFromNerve P ≫ (simplicialNerveFullSubcategoryIso P).inv := by
  rw [← cancel_epi P.nerveFullSubcategoryIso.hom, Iso.hom_inv_id_assoc,
    ← cancel_mono (simplicialNerveFullSubcategoryIso P).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, fromNerve_comp_simplicialNerveFullSubcategoryIso_hom]

/-! ### Mapping-space isomorphism, full faithfulness, and local Kan inheritance -/

/-- For any vertices `x` and `y` of `SimplicialNerve P.FullSubcategory`, the simplicial nerve of
the enriched inclusion `enrichedIota SSet P` induces an isomorphism on right mapping spaces. -/
theorem isIso_rightMappingSpace_map_simplicialNerveMap_enrichedIota
    (x y : (SimplicialNerve P.FullSubcategory) _⦋0⦌) :
    IsIso (SSet.rightMappingSpace.map x y (simplicialNerveMap (enrichedIota SSet P))) := by
  rw [← simplicialNerveFullSubcategoryIso_hom_iota P, SSet.rightMappingSpace.map_comp]
  let Q : (SimplicialNerve C) _⦋0⦌ → Prop := fun v ↦ P (SimplicialNerve.vertexEquiv C v)
  have : IsIso (SSet.rightMappingSpace.map
      ((simplicialNerveFullSubcategoryIso P).hom.app _ x)
      ((simplicialNerveFullSubcategoryIso P).hom.app _ y)
      ((SimplicialNerve C).fullEnhancedSubcategory Q).ι) :=
    SSet.rightMappingSpace.isIso_map_ι _ _ fun m s ↦
      (SSet.mem_fullEnhancedSubcategory_obj_iff_forall_fin (X := SimplicialNerve C) Q
        (s.1 : (SimplicialNerve C) _⦋m + 1⦌)).2 fun i ↦ by
          cases i using Fin.lastCases with
          | last =>
            rw [SSet.rightMappingSpace.map_const_last s]
            exact (SSet.mem_fullEnhancedSubcategory_obj_zero_iff Q _).1
              ((simplicialNerveFullSubcategoryIso P).hom.app _ y).2
          | cast j =>
            rw [SSet.rightMappingSpace.map_const_castSucc s j]
            exact (SSet.mem_fullEnhancedSubcategory_obj_zero_iff Q _).1
              ((simplicialNerveFullSubcategoryIso P).hom.app _ x).2
  infer_instance

/-- The simplicial nerve of an enriched full subcategory inclusion `enrichedIota SSet P` is fully
faithful on right mapping spaces (`SSet.IsFullyFaithful`). -/
instance isFullyFaithful_simplicialNerveMap_enrichedIota :
    SSet.IsFullyFaithful (simplicialNerveMap (enrichedIota SSet P)) :=
  SSet.IsFullyFaithful.of_isIso_map _
    (isIso_rightMappingSpace_map_simplicialNerveMap_enrichedIota P)

/-- Every full subcategory of a locally Kan simplicial category is locally Kan: its mapping
simplicial sets inherit the `SSet.KanComplex` structure of the ambient category. -/
scoped instance kanComplex_sHom_fullSubcategory [∀ a b : C, SSet.KanComplex (a ⟶[SSet] b)]
    (x y : P.FullSubcategory) : SSet.KanComplex (x ⟶[SSet] y) :=
  inferInstanceAs (SSet.KanComplex (x.obj ⟶[SSet] y.obj))

/-- When `C` is a locally Kan simplicial category, the simplicial nerve of any full subcategory
`P.FullSubcategory` is a quasicategory. -/
theorem quasicategory_simplicialNerve_fullSubcategory
    [∀ a b : C, SSet.KanComplex (a ⟶[SSet] b)] :
    SSet.Quasicategory (SimplicialNerve P.FullSubcategory) :=
  inferInstance

end SimplicialNerve

/-! ### Non-vacuity witnesses on `SimplicialThickening (Fin 3)` -/

section Witnesses

/-- Object predicate on `SimplicialThickening (Fin 3)` selecting the outer vertices `0` and `2`
and omitting the interior vertex `1`. -/
def finThreeOuterProp : ObjectProperty (SimplicialThickening (Fin 3)) :=
  fun x ↦ x.as ≠ 1

/-- Characterization of `finThreeOuterProp`: an object `x` of `SimplicialThickening (Fin 3)`
satisfies `finThreeOuterProp` if and only if `x.as ≠ 1`. -/
@[simp, grind =]
lemma finThreeOuterProp_iff (x : SimplicialThickening (Fin 3)) :
    finThreeOuterProp x ↔ x.as ≠ 1 :=
  Iff.rfl

/-- The full subcategory of `SimplicialThickening (Fin 3)` spanned by `{0, 2}` has at least two
distinct objects. -/
instance instNontrivialFinThreeOuterFullSubcategory :
    Nontrivial finThreeOuterProp.FullSubcategory :=
  ⟨⟨⟨0⟩, by simp⟩, ⟨⟨2⟩, by simp⟩, fun h ↦ by
    have h' : (0 : Fin 3) = 2 := congrArg (fun X ↦ X.obj.as) h
    omega⟩

/-- The `0`-simplices of `SimplicialNerve finThreeOuterProp.FullSubcategory` form a nontrivial
type. -/
instance instNontrivialSimplicialNerveFinThreeOuterZero :
    Nontrivial ((SimplicialNerve finThreeOuterProp.FullSubcategory) _⦋0⦌) :=
  (SimplicialNerve.vertexEquiv finThreeOuterProp.FullSubcategory).nontrivial

/-- Non-vacuity witness: there exists a `1`-simplex in
`SimplicialNerve (SimplicialThickening (Fin 3))` connecting distinct vertices `0` and `2` that
lies in the full enhanced subcategory on `finThreeOuterProp`, and
`simplicialNerveMap (enrichedIota SSet finThreeOuterProp)` is fully faithful. -/
theorem exists_edge_mem_fullEnhancedSubcategory_finThreeOuterProp :
    ∃ x : (SimplicialNerve (SimplicialThickening (Fin 3))) _⦋1⦌,
      x ∈ ((SimplicialNerve (SimplicialThickening (Fin 3))).fullEnhancedSubcategory
        (fun v ↦ finThreeOuterProp (SimplicialNerve.vertexEquiv _ v))).obj (op ⦋1⦌) ∧
        SSet.IsFullyFaithful (simplicialNerveMap (enrichedIota SSet finThreeOuterProp)) := by
  let f : (⟨0⟩ : SimplicialThickening (Fin 3)) ⟶ ⟨2⟩ :=
    SimplicialThickening.Path.Icc (by decide : (0 : Fin 3) ≤ 2)
  refine ⟨(SimplicialNerve.edgeMk f).edge, ?_, inferInstance⟩
  rw [mem_fullEnhancedSubcategory_simplicialNerve_iff]
  intro i
  have hi := congrArg (fun F ↦ F.obj ⟨⟨i⟩⟩)
    ((SimplicialNerve.edgeMk_edge f).trans
      (SimplicialNerve.fromNerve_app_apply (SimplicialThickening (Fin 3)) (op ⦋1⦌)
        (ComposableArrows.mk₁ f)))
  rw [hi, SimplicialThickening.ofFunctor_obj]
  fin_cases i
  · change finThreeOuterProp ((ComposableArrows.mk₁ f).obj 0)
    simp
  · change finThreeOuterProp ((ComposableArrows.mk₁ f).obj 1)
    simp

/-- Non-tautology witness: the identity `2`-simplex of
`SimplicialNerve (SimplicialThickening (Fin 3))` visits vertex `1` and therefore does not belong
to the full enhanced subcategory on `finThreeOuterProp`. -/
theorem exists_simplex_notMem_fullEnhancedSubcategory_finThreeOuterProp :
    ∃ x : (SimplicialNerve (SimplicialThickening (Fin 3))) _⦋2⦌,
      x ∉ ((SimplicialNerve (SimplicialThickening (Fin 3))).fullEnhancedSubcategory
        (fun v ↦ finThreeOuterProp (SimplicialNerve.vertexEquiv _ v))).obj (op ⦋2⦌) := by
  let u : ULift.{0} (Fin 3) →o Fin 3 :=
    { toFun := ULift.down
      monotone' := fun _ _ h ↦ h }
  let σ : (SimplicialNerve (SimplicialThickening (Fin 3))) _⦋2⦌ :=
    SimplicialThickening.functor u
  refine ⟨σ, ?_⟩
  rw [mem_fullEnhancedSubcategory_simplicialNerve_iff]
  push Not
  refine ⟨1, ?_⟩
  rw [finThreeOuterProp_iff, not_ne_iff]
  rfl

end Witnesses

end PaperLib.CategoryTheory.ObjectProperty
