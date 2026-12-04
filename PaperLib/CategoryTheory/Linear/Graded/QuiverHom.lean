module

public import TauCeti.CategoryTheory.Graded.FullSubquiver
public import TauCeti.CategoryTheory.Graded.Opposite

/-!
# Morphisms of Graded Linear Quivers and Total-Module Intertwiners

This module develops morphisms between graded linear quivers over an associative ring `R`, their
degreewise and graded-object component maps, their induced degree-zero homogeneous intertwiners on
total morphism modules `TauCeti.GradedLinearQuiver.TotalHom R C`, universal factorizations through
induced quivers, full subquiver embeddings, and opposite graded linear quiver functoriality.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.GradedLinearQuiver.Hom`: morphisms between graded linear quivers over
  an associative ring `R`, together with degreewise homogeneous piece maps `Hom.grHomMap`,
  `ℤ`-graded `ModuleCat R` morphisms `Hom.gradedHomMap`, identity `Hom.id`, and composition
  `Hom.comp`.
* `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.totalHomMap`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.totalHomLinearEquiv`: the induced degree-zero
  `R`-linear intertwiner on total morphism modules and its upgrade to a graded `R`-linear
  equivalence under object and morphism bijectivity.
* `PaperLib.CategoryTheory.GradedLinearQuiver.InducedQuiver.hom`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.FullSubquiver.hom`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.toInduced`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.op`: canonical projections from induced quivers
  and full subquivers, universal lifts through induced quivers, and opposite graded quiver
  morphisms.

## Main results

* `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.ext`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.ext_of_obj_eq`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.isHomogeneous_map`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.koszulTwist_map`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.gradedHomMap_id`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.gradedHomMap_comp`: extensionality, degree-zero
  homogeneity, Koszul-twist compatibility, and graded-object functoriality.
* `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.totalHomMap_id`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.totalHomMap_comp`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.isHomogeneous_totalHomMap`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.koszulTwist_totalHomMap`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.homProjection_totalHomMap_of_injective`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.totalHomMap_injective_iff_of_injective`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.totalHomMap_mem_totalGrading_piece_iff`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.totalHomMap_surjective_iff_of_bijective`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.totalGrading_map_totalHomLinearEquiv`:
  total-module functoriality, Koszul-twist compatibility, projection formulas, and sharp
  injectivity, degree-detection, surjectivity, and graded linear equivalence criteria.
* `PaperLib.CategoryTheory.GradedLinearQuiver.FullSubquiver.hom_totalHomMap_injective` and
  `FullSubquiver.hom_totalHomMap_mem_totalGrading_piece_iff` (in
  `PaperLib.CategoryTheory.GradedLinearQuiver`) establish total-module injectivity and degree
  detection for full subquiver embeddings, while
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.hom_comp_toInduced`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.eq_toInduced`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.eq_toInduced_of_injective`,
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.opTotalHomEquiv_totalHomMap`, and
  `PaperLib.CategoryTheory.GradedLinearQuiver.Hom.opTotalHomEquiv_comp_totalHomMap` establish
  universal factorization through induced quivers and opposite total-module intertwining.

## References

* G. M. Kelly, *Basic Concepts of Enriched Category Theory*, London Mathematical Society Lecture
  Note Series 64, Cambridge University Press, 1982.
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology, Homotopy and Applications
  3 (2001), no. 1, 1–35, doi:10.4310/hha.2001.v3.n1.a1.
-/

public section

open CategoryTheory Opposite
open TauCeti (GradedLinearQuiver InternalGrading)
open TauCeti.GradedLinearQuiver
open scoped DirectSum

namespace PaperLib.CategoryTheory.GradedLinearQuiver

universe u₁ u₂ v₁ v₂ v w

/-! ### Morphisms of graded linear quivers and degreewise component maps -/

/-- A morphism between graded linear quivers `C` and `D` over a ring `R`: an object map `obj`
together with `R`-linear maps `map X Y` on morphism modules preserving every homogeneous piece of
the internal `ℤ`-gradings. -/
structure Hom (R : Type w) [Ring R] (C : Type u₁) (D : Type u₂)
    [GradedLinearQuiver.{u₁, v₁, w} R C] [GradedLinearQuiver.{u₂, v₂, w} R D] where
  /-- The underlying map on objects. -/
  obj : C → D
  /-- The `R`-linear action on morphisms from `X` to `Y`. -/
  map (X Y : C) : homModule (R := R) X Y →ₗ[R] homModule (R := R) (obj X) (obj Y)
  /-- Each morphism map preserves every homogeneous degree piece. -/
  map_mem {X Y : C} {n : ℤ} {f : homModule (R := R) X Y} :
    f ∈ (grading (R := R) X Y).piece n →
      map X Y f ∈ (grading (R := R) (obj X) (obj Y)).piece n

namespace Hom

section Basic

universe u₃ u₄ v₃ v₄

variable {R : Type w} [Ring R]
  {C : Type u₁} {D : Type u₂} {E : Type u₃} {K : Type u₄}
  [GradedLinearQuiver.{u₁, v₁, w} R C] [GradedLinearQuiver.{u₂, v₂, w} R D]
  [GradedLinearQuiver.{u₃, v₃, w} R E] [GradedLinearQuiver.{u₄, v₄, w} R K]

/-- Two morphisms of graded linear quivers are equal when they agree on objects and their actions
on morphisms are heterogeneously equal on every pair of objects. -/
@[ext]
theorem ext {F G : Hom R C D} (h_obj : ∀ X, F.obj X = G.obj X)
    (h_map : ∀ (X Y : C) (f : homModule (R := R) X Y), F.map X Y f ≍ G.map X Y f) :
    F = G := by
  obtain ⟨F_obj, F_map, _⟩ := F
  obtain ⟨G_obj, G_map, _⟩ := G
  obtain rfl : F_obj = G_obj := funext h_obj
  congr
  ext X Y f
  exact eq_of_heq (h_map X Y f)

/-- Two morphisms of graded linear quivers with equal object maps coincide when their morphism
maps agree after inclusion into the target total morphism module `TotalHom R D`. -/
theorem ext_of_obj_eq {F G : Hom R C D} (h_obj : F.obj = G.obj)
    (h_map : ∀ (X Y : C) (f : homModule (R := R) X Y),
      homInclusion (F.obj X) (F.obj Y) (F.map X Y f) =
        homInclusion (G.obj X) (G.obj Y) (G.map X Y f)) :
    F = G := by
  revert h_map h_obj
  cases F
  cases G
  rintro rfl h_map
  exact ext (fun _ ↦ rfl) fun X Y f ↦
    heq_of_eq (homInclusion_injective _ _ (h_map X Y f))

/-- Each morphism map of a graded quiver morphism is homogeneous of degree zero with respect to
the source and target internal `ℤ`-gradings. -/
theorem isHomogeneous_map (F : Hom R C D) (X Y : C) :
    TauCeti.LinearMap.IsHomogeneous (F.map X Y) (grading (R := R) X Y).piece
      (grading (R := R) (F.obj X) (F.obj Y)).piece 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p f hf
  rw [add_zero]
  exact F.map_mem hf

/-- The `R`-linear map induced by `F : Hom R C D` on homogeneous morphisms of degree `n`. -/
@[expose]
def grHomMap (F : Hom R C D) (X Y : C) (n : ℤ) :
    grHom R X Y n →ₗ[R] grHom R (F.obj X) (F.obj Y) n :=
  ((F.map X Y).comp ((grading (R := R) X Y).piece n).subtype).codRestrict
    ((grading (R := R) (F.obj X) (F.obj Y)).piece n) fun f ↦ F.map_mem f.property

/-- Applying `grHomMap` preserves the underlying morphism in `homModule`. -/
@[simp, grind =]
theorem coe_grHomMap_apply (F : Hom R C D) (X Y : C) (n : ℤ) (f : grHom R X Y n) :
    (F.grHomMap X Y n f : homModule (R := R) (F.obj X) (F.obj Y)) = F.map X Y f := rfl

/-- Degreewise action `grHomMap` commutes with degree reindexing `grHomReindex`. -/
@[simp]
theorem grHomMap_grHomReindex (F : Hom R C D) (X Y : C) {n k : ℤ} (h : n = k)
    (f : grHom R X Y n) :
    F.grHomMap X Y k (grHomReindex R h f) = grHomReindex R h (F.grHomMap X Y n f) := by
  apply Subtype.ext
  simp

variable (R C) in
/-- The identity morphism of a graded linear quiver `C`. -/
@[expose]
def id : Hom R C C where
  obj X := X
  map _ _ := LinearMap.id
  map_mem hf := hf

/-- Object action of the identity graded quiver morphism `Hom.id`. -/
@[simp, grind =] theorem id_obj (X : C) : (Hom.id R C).obj X = X := rfl

/-- Morphism action of the identity graded quiver morphism `Hom.id`. -/
@[simp, grind =]
theorem id_map (X Y : C) (f : homModule (R := R) X Y) :
    (@DFunLike.coe (homModule (R := R) X Y →ₗ[R] homModule (R := R) X Y) _ _ _
      ((Hom.id R C).map X Y) f) = f := rfl

/-- Functional composition `G.comp F` of graded linear quiver morphisms `F : Hom R C D` and
`G : Hom R D E`. -/
@[expose]
def comp (G : Hom R D E) (F : Hom R C D) : Hom R C E where
  obj X := G.obj (F.obj X)
  map X Y := (G.map (F.obj X) (F.obj Y)).comp (F.map X Y)
  map_mem hf := G.map_mem (F.map_mem hf)

/-- Object action of the composite morphism `G.comp F`. -/
@[simp, grind =]
theorem comp_obj (G : Hom R D E) (F : Hom R C D) (X : C) :
    (G.comp F).obj X = G.obj (F.obj X) := rfl

/-- Morphism action of the composite morphism `G.comp F`. -/
@[simp, grind =]
theorem comp_map (G : Hom R D E) (F : Hom R C D) (X Y : C) (f : homModule (R := R) X Y) :
    (@DFunLike.coe (homModule (R := R) X Y →ₗ[R]
      homModule (R := R) (G.obj (F.obj X)) (G.obj (F.obj Y))) _ _ _
      ((G.comp F).map X Y) f) = G.map (F.obj X) (F.obj Y) (F.map X Y f) := rfl

/-- Left identity law for composition of graded quiver morphisms. -/
@[simp, grind =] theorem id_comp (F : Hom R C D) : (Hom.id R D).comp F = F := rfl

/-- Right identity law for composition of graded quiver morphisms. -/
@[simp, grind =] theorem comp_id (F : Hom R C D) : F.comp (Hom.id R C) = F := rfl

/-- Associativity of composition of graded quiver morphisms. -/
@[simp, grind =]
theorem comp_assoc (H : Hom R E K) (G : Hom R D E) (F : Hom R C D) :
    (H.comp G).comp F = H.comp (G.comp F) := rfl

/-- The identity graded quiver morphism acts as the identity on each homogeneous piece `grHom`. -/
@[simp, grind =]
theorem grHomMap_id (X Y : C) (n : ℤ) : (Hom.id R C).grHomMap X Y n = LinearMap.id := by
  ext f
  rfl

/-- Functoriality of `grHomMap` with respect to composition of graded quiver morphisms. -/
@[simp, grind =]
theorem grHomMap_comp (G : Hom R D E) (F : Hom R C D) (X Y : C) (n : ℤ) :
    (G.comp F).grHomMap X Y n =
      (G.grHomMap (F.obj X) (F.obj Y) n).comp (F.grHomMap X Y n) := by
  ext f
  rfl

/-- Each morphism map of a graded quiver morphism commutes pointwise with Koszul twists of every
integer parameter `q`. -/
theorem koszulTwist_map (F : Hom R C D) (q : ℤ) (X Y : C) (f : homModule (R := R) X Y) :
    (grading (R := R) (F.obj X) (F.obj Y)).koszulTwist q (F.map X Y f) =
      F.map X Y ((grading (R := R) X Y).koszulTwist q f) := by
  simpa using (F.isHomogeneous_map X Y).koszulTwist_apply q f

end Basic

section GradedObject

universe u₃

variable {R : Type w} [Ring R]
  {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [GradedLinearQuiver.{u₁, v, w} R C] [GradedLinearQuiver.{u₂, v, w} R D]
  [GradedLinearQuiver.{u₃, v, w} R E]

/-- The morphism of `ℤ`-graded objects in `ModuleCat R` induced by `F : Hom R C D` on `(X, Y)`. -/
@[expose]
def gradedHomMap (F : Hom R C D) (X Y : C) :
    gradedHom R X Y ⟶ gradedHom R (F.obj X) (F.obj Y) :=
  fun n ↦ ModuleCat.ofHom (F.grHomMap X Y n)

/-- Degree-`n` component of `F.gradedHomMap X Y`. -/
@[simp, grind =]
theorem gradedHomMap_apply (F : Hom R C D) (X Y : C) (n : ℤ) :
    F.gradedHomMap X Y n = ModuleCat.ofHom (F.grHomMap X Y n) := rfl

/-- The identity graded quiver morphism induces the identity morphism on `gradedHom R X Y`. -/
@[simp]
theorem gradedHomMap_id (X Y : C) :
    (Hom.id R C).gradedHomMap X Y = 𝟙 (gradedHom R X Y) := by
  ext n f
  rfl

/-- Functoriality of `gradedHomMap` with respect to composition of graded quiver morphisms. -/
@[simp]
theorem gradedHomMap_comp (G : Hom R D E) (F : Hom R C D) (X Y : C) :
    (G.comp F).gradedHomMap X Y =
      F.gradedHomMap X Y ≫ G.gradedHomMap (F.obj X) (F.obj Y) := by
  ext n f
  rfl

end GradedObject

/-! ### Total-module functoriality and sharp injectivity, surjectivity, and degree detection -/

section TotalHom

universe u₃ v₃

variable {R : Type w} [Ring R]
  {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [GradedLinearQuiver.{u₁, v₁, w} R C] [GradedLinearQuiver.{u₂, v₂, w} R D]
  [GradedLinearQuiver.{u₃, v₃, w} R E]

/-- The `R`-linear map on total morphism modules `TotalHom R C →ₗ[R] TotalHom R D` induced by a
graded quiver morphism `F : Hom R C D`, sending `homInclusion X Y f` to
`homInclusion (F.obj X) (F.obj Y) (F.map X Y f)`. -/
@[expose]
noncomputable def totalHomMap (F : Hom R C D) : TotalHom R C →ₗ[R] TotalHom R D :=
  let _ := Classical.decEq (C × C)
  DirectSum.toModule R (C × C) (TotalHom R D)
    fun p ↦ (homInclusion (R := R) (F.obj p.1) (F.obj p.2)).comp (F.map p.1 p.2)

/-- Explicit `DirectSum.toModule` formula for `Hom.totalHomMap` under any decidable equality on
object pairs. -/
theorem totalHomMap_def [DecidableEq (C × C)] (F : Hom R C D) :
    F.totalHomMap =
      DirectSum.toModule R (C × C) (TotalHom R D)
        fun p ↦ (homInclusion (R := R) (F.obj p.1) (F.obj p.2)).comp (F.map p.1 p.2) := by
  rw [totalHomMap]
  congr
  exact Subsingleton.elim _ _

/-- On an included morphism `X ⟶ Y`, `F.totalHomMap` applies `F.map X Y` and includes the image
at `(F.obj X, F.obj Y)`. -/
@[simp, grind =]
theorem totalHomMap_homInclusion (F : Hom R C D) (X Y : C) (f : homModule (R := R) X Y) :
    F.totalHomMap (homInclusion X Y f) = homInclusion (F.obj X) (F.obj Y) (F.map X Y f) := by
  classical
  rw [totalHomMap_def, homInclusion_eq_lof, DirectSum.toModule_lof, LinearMap.comp_apply]

/-- Uniqueness of `F.totalHomMap`: any `R`-linear map agreeing with `F` on all summand inclusions
coincides with `F.totalHomMap`. -/
theorem eq_totalHomMap (F : Hom R C D) {g : TotalHom R C →ₗ[R] TotalHom R D}
    (hg : ∀ (X Y : C) (f : homModule (R := R) X Y),
      g (homInclusion X Y f) = homInclusion (F.obj X) (F.obj Y) (F.map X Y f)) :
    g = F.totalHomMap :=
  totalHom_linearMap_ext fun X Y f ↦ (hg X Y f).trans (F.totalHomMap_homInclusion X Y f).symm

/-- Two graded quiver morphisms with equal object maps are equal when their induced total-module
maps coincide. -/
theorem ext_of_totalHomMap_eq {F G : Hom R C D} (h_obj : F.obj = G.obj)
    (h_tot : F.totalHomMap = G.totalHomMap) :
    F = G :=
  ext_of_obj_eq h_obj fun X Y f ↦ by
    rw [← F.totalHomMap_homInclusion, h_tot, G.totalHomMap_homInclusion]

/-- The identity graded quiver morphism induces the identity map on `TotalHom R C`. -/
@[simp]
theorem totalHomMap_id : (Hom.id R C).totalHomMap = LinearMap.id :=
  totalHom_linearMap_ext fun X Y f ↦ (Hom.id R C).totalHomMap_homInclusion X Y f

/-- Functoriality of `totalHomMap` with respect to composition of graded quiver morphisms. -/
@[simp]
theorem totalHomMap_comp (G : Hom R D E) (F : Hom R C D) :
    (G.comp F).totalHomMap = G.totalHomMap.comp F.totalHomMap :=
  totalHom_linearMap_ext fun X Y f ↦ by
    rw [LinearMap.comp_apply, (G.comp F).totalHomMap_homInclusion,
      F.totalHomMap_homInclusion, G.totalHomMap_homInclusion]
    rfl

/-- The total-module map of a graded quiver morphism preserves every homogeneous piece of the
total grading. -/
theorem totalHomMap_mem_totalGrading_piece (F : Hom R C D) {n : ℤ} {x : TotalHom R C}
    (hx : x ∈ (totalGrading R C).piece n) :
    F.totalHomMap x ∈ (totalGrading R D).piece n := by
  refine totalGrading_piece_induction (P := fun x ↦ F.totalHomMap x ∈ _) ?_ ?_ ?_ hx
  · simp
  · intro x y hx hy
    simpa using add_mem hx hy
  · intro X Y f hf
    rw [totalHomMap_homInclusion, homInclusion_mem_totalGrading_piece_iff]
    exact F.map_mem hf

/-- The total-module map of a graded quiver morphism is homogeneous of degree zero. -/
theorem isHomogeneous_totalHomMap (F : Hom R C D) :
    TauCeti.LinearMap.IsHomogeneous F.totalHomMap (totalGrading R C).piece
      (totalGrading R D).piece 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p x hx
  rw [add_zero]
  exact F.totalHomMap_mem_totalGrading_piece hx

/-- The total-module map of a graded quiver morphism commutes with total Koszul twists. -/
theorem koszulTwist_totalHomMap (F : Hom R C D) (q : ℤ) (x : TotalHom R C) :
    (totalGrading R D).koszulTwist q (F.totalHomMap x) =
      F.totalHomMap ((totalGrading R C).koszulTwist q x) := by
  simpa using F.isHomogeneous_totalHomMap.koszulTwist_apply q x

/-- On any pair `(U, V)` outside `Set.range F.obj × Set.range F.obj`, the `(U, V)`-component of
`F.totalHomMap x` vanishes. -/
theorem homProjection_totalHomMap_of_not (F : Hom R C D) {U V : D}
    (h : ¬ (U ∈ Set.range F.obj ∧ V ∈ Set.range F.obj)) (x : TotalHom R C) :
    homProjection U V (F.totalHomMap x) = 0 := by
  suffices e : homProjection (R := R) U V ∘ₗ F.totalHomMap = 0 from LinearMap.congr_fun e x
  refine totalHom_linearMap_ext fun X Y f ↦ ?_
  simp only [LinearMap.comp_apply, totalHomMap_homInclusion, LinearMap.zero_apply]
  refine homProjection_homInclusion_of_ne (fun hEq ↦ h ?_) (F.map X Y f)
  obtain ⟨hU, hV⟩ := Prod.mk.inj hEq
  exact ⟨⟨X, hU⟩, ⟨Y, hV⟩⟩

/-- When `F.obj` is injective, projecting `F.totalHomMap x` onto `(F.obj X, F.obj Y)` applies
`F.map X Y` to the `(X, Y)`-projection of `x`. -/
@[simp]
theorem homProjection_totalHomMap_of_injective {F : Hom R C D} (hF : Function.Injective F.obj)
    (X Y : C) (x : TotalHom R C) :
    homProjection (F.obj X) (F.obj Y) (F.totalHomMap x) = F.map X Y (homProjection X Y x) := by
  suffices e : homProjection (R := R) (F.obj X) (F.obj Y) ∘ₗ F.totalHomMap =
      (F.map X Y).comp (homProjection X Y) from LinearMap.congr_fun e x
  refine totalHom_linearMap_ext fun A B f ↦ ?_
  simp only [LinearMap.comp_apply, totalHomMap_homInclusion]
  by_cases hAB : (A, B) = (X, Y)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hAB
    rw [homProjection_homInclusion, homProjection_homInclusion]
  · have hF_ne : (F.obj A, F.obj B) ≠ (F.obj X, F.obj Y) := fun hEq ↦
      hAB (Prod.ext (hF (congrArg Prod.fst hEq)) (hF (congrArg Prod.snd hEq)))
    rw [homProjection_homInclusion_of_ne hF_ne, homProjection_homInclusion_of_ne hAB, map_zero]

/-- Injectivity of `F.totalHomMap` implies injectivity of every individual Hom-module map
`F.map X Y`. -/
theorem map_injective_of_totalHomMap_injective {F : Hom R C D}
    (h_inj : Function.Injective F.totalHomMap) (X Y : C) :
    Function.Injective (F.map X Y) := by
  intro f g hfg
  apply homInclusion_injective X Y
  apply h_inj
  rw [totalHomMap_homInclusion, totalHomMap_homInclusion, hfg]

/-- Sharp injectivity criterion: along an injective object map `F.obj`, the induced total-module
map `F.totalHomMap` is injective if and only if `F.map X Y` is injective for every `X, Y : C`. -/
theorem totalHomMap_injective_iff_of_injective {F : Hom R C D}
    (hF : Function.Injective F.obj) :
    Function.Injective F.totalHomMap ↔ ∀ X Y : C, Function.Injective (F.map X Y) := by
  refine ⟨fun h X Y ↦ map_injective_of_totalHomMap_injective h X Y, fun hmap x y hxy ↦ ?_⟩
  refine totalHom_ext fun X Y ↦ hmap X Y ?_
  rw [← homProjection_totalHomMap_of_injective hF, hxy,
    homProjection_totalHomMap_of_injective hF]

/-- Degree detection: when `F.obj` and every `F.map X Y` are injective, `F.totalHomMap x` lies in
total degree `n` if and only if `x` lies in total degree `n`. -/
theorem totalHomMap_mem_totalGrading_piece_iff {F : Hom R C D}
    (hF : Function.Injective F.obj) (hmap : ∀ X Y : C, Function.Injective (F.map X Y))
    (n : ℤ) (x : TotalHom R C) :
    F.totalHomMap x ∈ (totalGrading R D).piece n ↔ x ∈ (totalGrading R C).piece n := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ F.totalHomMap_mem_totalGrading_piece hx⟩
  have hinj : Function.Injective F.totalHomMap :=
    (F.totalHomMap_injective_iff_of_injective hF).2 hmap
  have heq : x = (DirectSum.decompose (totalGrading R C).piece x n : TotalHom R C) := by
    apply hinj
    rw [F.isHomogeneous_totalHomMap.map_decompose n x, add_zero,
      DirectSum.decompose_of_mem_same _ hx]
  rw [heq]
  exact (DirectSum.decompose (totalGrading R C).piece x n).2

/-- When `F.obj` is surjective and every `F.map X Y` is surjective, `F.totalHomMap` is
surjective. -/
theorem totalHomMap_surjective {F : Hom R C D} (hF : Function.Surjective F.obj)
    (hmap : ∀ X Y : C, Function.Surjective (F.map X Y)) :
    Function.Surjective F.totalHomMap := by
  intro y
  induction y using totalHom_induction with
  | zero => exact ⟨0, map_zero _⟩
  | add u v hu hv =>
    obtain ⟨u', rfl⟩ := hu
    obtain ⟨v', rfl⟩ := hv
    exact ⟨u' + v', map_add _ _ _⟩
  | homInclusion U V g =>
    obtain ⟨X, rfl⟩ := hF U
    obtain ⟨Y, rfl⟩ := hF V
    obtain ⟨f, rfl⟩ := hmap X Y g
    exact ⟨homInclusion X Y f, F.totalHomMap_homInclusion X Y f⟩

/-- Along an injective object map `F.obj`, surjectivity of `F.totalHomMap` forces every
individual Hom-module map `F.map X Y` to be surjective. -/
theorem map_surjective_of_totalHomMap_surjective_of_injective {F : Hom R C D}
    (hF : Function.Injective F.obj) (hsurj : Function.Surjective F.totalHomMap) (X Y : C) :
    Function.Surjective (F.map X Y) := by
  intro g
  obtain ⟨x, hx⟩ := hsurj (homInclusion (F.obj X) (F.obj Y) g)
  refine ⟨homProjection X Y x, ?_⟩
  rw [← homProjection_totalHomMap_of_injective hF, hx, homProjection_homInclusion]

/-- Sharp surjectivity criterion: when `F.obj` is bijective, `F.totalHomMap` is surjective if and
only if every `F.map X Y` is surjective. -/
theorem totalHomMap_surjective_iff_of_bijective {F : Hom R C D}
    (hF : Function.Bijective F.obj) :
    Function.Surjective F.totalHomMap ↔ ∀ X Y : C, Function.Surjective (F.map X Y) :=
  ⟨fun h X Y ↦ map_surjective_of_totalHomMap_surjective_of_injective hF.injective h X Y,
    totalHomMap_surjective hF.surjective⟩

/-- When `F.obj` and every `F.map X Y` are bijective, `F.totalHomMap` upgrades to an `R`-linear
equivalence `TotalHom R C ≃ₗ[R] TotalHom R D`. -/
@[expose]
noncomputable def totalHomLinearEquiv (F : Hom R C D) (hF : Function.Bijective F.obj)
    (hmap : ∀ X Y : C, Function.Bijective (F.map X Y)) :
    TotalHom R C ≃ₗ[R] TotalHom R D :=
  LinearEquiv.ofBijective F.totalHomMap
    ⟨(F.totalHomMap_injective_iff_of_injective hF.injective).2 fun X Y ↦ (hmap X Y).injective,
      F.totalHomMap_surjective hF.surjective fun X Y ↦ (hmap X Y).surjective⟩

/-- Forward evaluation of `F.totalHomLinearEquiv` coincides with `F.totalHomMap`. -/
@[simp]
theorem totalHomLinearEquiv_apply (F : Hom R C D) (hF : Function.Bijective F.obj)
    (hmap : ∀ X Y : C, Function.Bijective (F.map X Y)) (x : TotalHom R C) :
    F.totalHomLinearEquiv hF hmap x = F.totalHomMap x := rfl

/-- Inverse evaluation of `F.totalHomLinearEquiv` on an embedded morphism
`homInclusion (F.obj X) (F.obj Y) g`. -/
@[simp]
theorem totalHomLinearEquiv_symm_homInclusion (F : Hom R C D) (hF : Function.Bijective F.obj)
    (hmap : ∀ X Y : C, Function.Bijective (F.map X Y)) (X Y : C)
    (g : homModule (R := R) (F.obj X) (F.obj Y)) :
    (F.totalHomLinearEquiv hF hmap).symm (homInclusion (F.obj X) (F.obj Y) g) =
      homInclusion X Y ((LinearEquiv.ofBijective (F.map X Y) (hmap X Y)).symm g) := by
  apply (F.totalHomLinearEquiv hF hmap).injective
  simp

/-- Transporting `totalGrading R C` across `F.totalHomLinearEquiv` yields `totalGrading R D`. -/
theorem totalGrading_map_totalHomLinearEquiv (F : Hom R C D) (hF : Function.Bijective F.obj)
    (hmap : ∀ X Y : C, Function.Bijective (F.map X Y)) :
    (totalGrading R C).map (F.totalHomLinearEquiv hF hmap) = totalGrading R D := by
  refine InternalGrading.ext fun n ↦ Submodule.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := (F.totalHomLinearEquiv hF hmap).surjective y
  rw [InternalGrading.apply_mem_map_piece_iff, totalHomLinearEquiv_apply]
  exact (F.totalHomMap_mem_totalGrading_piece_iff hF.injective
    (fun X Y ↦ (hmap X Y).injective) n x).symm

end TotalHom

end Hom

/-! ### Universal factorization through induced quivers and opposite functoriality -/

namespace InducedQuiver

variable {R : Type w} [Ring R] {C : Type u₁} {D : Type u₂}
  [GradedLinearQuiver.{u₁, v₁, w} R C]

variable (R) in
/-- The canonical projection morphism from the induced quiver `InducedQuiver C φ` to `C`. -/
@[expose]
def hom (φ : D → C) : Hom R (TauCeti.GradedLinearQuiver.InducedQuiver C φ) C where
  obj X := φ X.obj
  map _ _ := LinearMap.id
  map_mem hf := hf

/-- Object action of `InducedQuiver.hom R φ`. -/
@[simp, grind =]
theorem hom_obj (φ : D → C) (X : TauCeti.GradedLinearQuiver.InducedQuiver C φ) :
    (hom R φ).obj X = φ X.obj := rfl

/-- Morphism action of `InducedQuiver.hom R φ`. -/
@[simp, grind =]
theorem hom_map (φ : D → C) (X Y : TauCeti.GradedLinearQuiver.InducedQuiver C φ)
    (f : homModule (R := R) X Y) :
    (@DFunLike.coe (homModule (R := R) X Y →ₗ[R] homModule (R := R) (φ X.obj) (φ Y.obj)) _ _ _
      ((hom R φ).map X Y) f) = f := rfl

/-- The total-module map of `InducedQuiver.hom R φ` agrees with `InducedQuiver.totalHomMap R φ`. -/
@[simp]
theorem hom_totalHomMap (φ : D → C) :
    (hom R φ).totalHomMap = TauCeti.GradedLinearQuiver.InducedQuiver.totalHomMap R φ :=
  totalHom_linearMap_ext fun X Y f ↦
    ((hom R φ).totalHomMap_homInclusion X Y f).trans
      (TauCeti.GradedLinearQuiver.InducedQuiver.totalHomMap_homInclusion X Y f).symm

end InducedQuiver

namespace FullSubquiver

variable {R : Type w} [Ring R] {C : Type u₁} [GradedLinearQuiver.{u₁, v₁, w} R C]

variable (R) in
/-- The canonical embedding morphism from `FullSubquiver P` into `C`. -/
@[expose]
def hom (P : C → Prop) : Hom R (TauCeti.GradedLinearQuiver.FullSubquiver P) C :=
  InducedQuiver.hom R (Subtype.val : Subtype P → C)

/-- Structural unfolding of `FullSubquiver.hom`. -/
theorem hom_def (P : C → Prop) :
    hom R P = InducedQuiver.hom R (Subtype.val : Subtype P → C) :=
  rfl

/-- Object action of `FullSubquiver.hom R P`. -/
@[simp, grind =]
theorem hom_obj (P : C → Prop) (X : TauCeti.GradedLinearQuiver.FullSubquiver P) :
    (hom R P).obj X = X.obj.1 :=
  rfl

/-- Morphism action of `FullSubquiver.hom R P`. -/
@[simp, grind =]
theorem hom_map (P : C → Prop) (X Y : TauCeti.GradedLinearQuiver.FullSubquiver P)
    (f : homModule (R := R) X Y) :
    (@DFunLike.coe (homModule (R := R) X Y →ₗ[R] homModule (R := R) X.obj.1 Y.obj.1) _ _ _
      ((hom R P).map X Y) f) = f :=
  rfl

/-- The total-module map of `FullSubquiver.hom R P` agrees with `InducedQuiver.totalHomMap`. -/
@[simp]
theorem hom_totalHomMap (P : C → Prop) :
    (hom R P).totalHomMap =
      TauCeti.GradedLinearQuiver.InducedQuiver.totalHomMap R (Subtype.val : Subtype P → C) :=
  InducedQuiver.hom_totalHomMap (Subtype.val : Subtype P → C)

/-- The total-module map of `FullSubquiver.hom` is injective. -/
theorem hom_totalHomMap_injective (P : C → Prop) :
    Function.Injective (hom R P).totalHomMap := by
  rw [hom, InducedQuiver.hom_totalHomMap]
  exact TauCeti.GradedLinearQuiver.InducedQuiver.totalHomMap_injective Subtype.val_injective

/-- The total-module map of `FullSubquiver.hom` detects total degrees. -/
theorem hom_totalHomMap_mem_totalGrading_piece_iff (P : C → Prop) (n : ℤ)
    (x : TotalHom R (TauCeti.GradedLinearQuiver.FullSubquiver P)) :
    (hom R P).totalHomMap x ∈ (totalGrading R C).piece n ↔
      x ∈ (totalGrading R (TauCeti.GradedLinearQuiver.FullSubquiver P)).piece n := by
  rw [hom, InducedQuiver.hom_totalHomMap]
  exact TauCeti.GradedLinearQuiver.InducedQuiver.totalHomMap_mem_totalGrading_piece_iff
    Subtype.val_injective n x

end FullSubquiver

namespace Hom

section InducedAndOpposite

universe u₃ v₃

variable {R : Type w} [Ring R]
  {B : Type u₁} {C : Type u₂} {D : Type u₃}
  [GradedLinearQuiver.{u₁, v₁, w} R B] [GradedLinearQuiver.{u₂, v₂, w} R C]
  [GradedLinearQuiver.{u₃, v₃, w} R D]

/-- The canonical lift of a morphism `F : Hom R B C` to the quiver `InducedQuiver C F.obj`
induced along its object map, acting as `X ↦ ⟨X⟩` on objects. -/
@[expose]
def toInduced (F : Hom R B C) :
    Hom R B (TauCeti.GradedLinearQuiver.InducedQuiver C F.obj) where
  obj X := ⟨X⟩
  map X Y := F.map X Y
  map_mem hf := F.map_mem hf

/-- Object action of `F.toInduced`. -/
@[simp, grind =] theorem toInduced_obj (F : Hom R B C) (X : B) : F.toInduced.obj X = ⟨X⟩ := rfl

/-- Morphism action of `F.toInduced`. -/
@[simp, grind =]
theorem toInduced_map (F : Hom R B C) (X Y : B) (f : homModule (R := R) X Y) :
    (@DFunLike.coe (homModule (R := R) X Y →ₗ[R]
      homModule (R := R) (⟨X⟩ : TauCeti.GradedLinearQuiver.InducedQuiver C F.obj) ⟨Y⟩) _ _ _
      (F.toInduced.map X Y) f) = F.map X Y f := rfl

/-- Universal factorization: composing `InducedQuiver.hom R F.obj` with `F.toInduced` recovers
`F`. -/
@[simp]
theorem hom_comp_toInduced (F : Hom R B C) :
    (InducedQuiver.hom R F.obj).comp F.toInduced = F := rfl

/-- Factoring `F.totalHomMap` through `InducedQuiver.totalHomMap R F.obj`. -/
theorem totalHomMap_toInduced (F : Hom R B C) :
    TauCeti.GradedLinearQuiver.InducedQuiver.totalHomMap R F.obj ∘ₗ F.toInduced.totalHomMap =
      F.totalHomMap := by
  rw [← InducedQuiver.hom_totalHomMap, ← totalHomMap_comp, hom_comp_toInduced]

/-- Uniqueness of universal factorization through `InducedQuiver C F.obj`: `F.toInduced` is the
unique graded quiver morphism `G : Hom R B (InducedQuiver C F.obj)` acting on objects by
`X ↦ ⟨X⟩` such that `(InducedQuiver.hom R F.obj).comp G = F`. -/
theorem eq_toInduced {F : Hom R B C}
    {G : Hom R B (TauCeti.GradedLinearQuiver.InducedQuiver C F.obj)}
    (h_obj : ∀ X, (G.obj X).obj = X)
    (h_comp : (InducedQuiver.hom R F.obj).comp G = F) :
    G = F.toInduced := by
  have hG : G.obj = TauCeti.GradedLinearQuiver.InducedQuiver.mk :=
    funext fun X ↦ TauCeti.GradedLinearQuiver.InducedQuiver.ext (h_obj X)
  obtain ⟨G_obj, G_map, G_mem⟩ := G
  subst hG
  refine ext (fun _ ↦ rfl) fun X Y f ↦ heq_of_eq ?_
  have hf :=
    congrArg (fun H : Hom R B C ↦ homInclusion (H.obj X) (H.obj Y) (H.map X Y f)) h_comp
  exact homInclusion_injective (F.obj X) (F.obj Y) hf

/-- When `F.obj` is injective, `F.toInduced` is the unique morphism `G` satisfying
`(InducedQuiver.hom R F.obj).comp G = F` with no auxiliary assumption on `G.obj`. -/
theorem eq_toInduced_of_injective {F : Hom R B C} (hF : Function.Injective F.obj)
    {G : Hom R B (TauCeti.GradedLinearQuiver.InducedQuiver C F.obj)}
    (h_comp : (InducedQuiver.hom R F.obj).comp G = F) :
    G = F.toInduced :=
  eq_toInduced (fun X ↦ hF (congrArg (fun H ↦ H.obj X) h_comp)) h_comp

/-- The opposite graded quiver morphism `F.op : Hom R Bᵒᵖ Cᵒᵖ` induced by `F : Hom R B C`. -/
@[expose]
def op (F : Hom R B C) : Hom R Bᵒᵖ Cᵒᵖ where
  obj X := Opposite.op (F.obj (unop X))
  map X Y := F.map (unop Y) (unop X)
  map_mem hf := F.map_mem hf

/-- Object action of the opposite graded quiver morphism `F.op`. -/
@[simp, grind =]
theorem op_obj (F : Hom R B C) (X : Bᵒᵖ) : F.op.obj X = Opposite.op (F.obj (unop X)) := rfl

/-- Morphism action of the opposite graded quiver morphism `F.op`. -/
@[simp, grind =]
theorem op_map (F : Hom R B C) (X Y : Bᵒᵖ) (f : homModule (R := R) X Y) :
    (@DFunLike.coe (homModule (R := R) X Y →ₗ[R]
      homModule (R := R) (Opposite.op (F.obj (unop X))) (Opposite.op (F.obj (unop Y)))) _ _ _
      (F.op.map X Y) f) = F.map (unop Y) (unop X) f := rfl

/-- The opposite of the identity graded quiver morphism is the identity on `Bᵒᵖ`. -/
@[simp] theorem op_id : (Hom.id R B).op = Hom.id R Bᵒᵖ := rfl

/-- Taking opposite graded quiver morphisms is functorial with respect to composition. -/
@[simp] theorem op_comp (G : Hom R C D) (F : Hom R B C) : (G.comp F).op = G.op.comp F.op := rfl

/-- Pointwise intertwining of `F.totalHomMap` and `F.op.totalHomMap` across `opTotalHomEquiv`. -/
theorem opTotalHomEquiv_totalHomMap (F : Hom R B C) (x : TotalHom R B) :
    opTotalHomEquiv R C (F.totalHomMap x) = F.op.totalHomMap (opTotalHomEquiv R B x) := by
  suffices e : (opTotalHomEquiv R C).toLinearMap ∘ₗ F.totalHomMap =
      F.op.totalHomMap ∘ₗ (opTotalHomEquiv R B).toLinearMap from LinearMap.congr_fun e x
  refine totalHom_linearMap_ext fun X Y f ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    F.totalHomMap_homInclusion, opTotalHomEquiv_homInclusion, opTotalHomEquiv_homInclusion,
    F.op.totalHomMap_homInclusion]
  rfl

/-- Operator-level intertwining of `F.totalHomMap` and `F.op.totalHomMap` across
`opTotalHomEquiv`. -/
theorem opTotalHomEquiv_comp_totalHomMap (F : Hom R B C) :
    (opTotalHomEquiv R C).toLinearMap ∘ₗ F.totalHomMap =
      F.op.totalHomMap ∘ₗ (opTotalHomEquiv R B).toLinearMap :=
  LinearMap.ext F.opTotalHomEquiv_totalHomMap

end InducedAndOpposite

end Hom

end PaperLib.CategoryTheory.GradedLinearQuiver
