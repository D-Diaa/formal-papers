module

public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful

import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.SimplicialSet.PiZero
import TauCeti.AlgebraicTopology.SimplicialSet.RealizationPiZero

/-!
# Essential Surjectivity, Replete Subcategories, and Essential Image Factorizations

This module develops the theory of essentially surjective morphisms of simplicial sets, replete
full enhanced subcategories, and essential image factorizations of functors between quasicategories
($\infty$-categories).

A morphism of simplicial sets `f : X ⟶ Y` is *essentially surjective*
(`SSet.IsEssentiallySurjective`) when every vertex `y : Y _⦋0⦌` receives an equivalence
`e : Y.Edge (f.app _ x) y` (`e.IsEquivalence`) from the image of some vertex `x : X _⦋0⦌`. A vertex
predicate `P : X _⦋0⦌ → Prop` is *replete* (`SSet.IsReplete`) when it is closed under equivalences
of `X`; its associated full enhanced subcategory `X.fullEnhancedSubcategory P` has a categorical
fibration inclusion into `X` if and only if `P` is replete
(`SSet.categoricalFibration_fullEnhancedSubcategory_ι_iff`).

For any morphism `f : X ⟶ Y`, its *essential image* `SSet.essentialImage f` is the full enhanced
subcategory of `Y` spanned by `SSet.essentialImagePred f`, the vertices receiving an equivalence
from `f.app _ x` for some `x : X _⦋0⦌`. The map `f` factors canonically and uniquely through the
monomorphism `(essentialImage f).ι` via `SSet.toEssentialImage f`. When `Y` is a quasicategory,
`essentialImagePred f` is replete by composition of equivalences, so `(essentialImage f).ι` is both
fully faithful and a categorical fibration, `essentialImage f` is a quasicategory, and
`toEssentialImage f` is essentially surjective.

## Main declarations

* `SSet.IsEssentiallySurjective`, `SSet.isEssentiallySurjective_iff`: essential surjectivity of a
  morphism of simplicial sets, together with chosen witness accessors
  `SSet.IsEssentiallySurjective.chosenOrigin`, `SSet.IsEssentiallySurjective.chosenEdge`, and
  `SSet.IsEssentiallySurjective.isEquivalence_chosenEdge`.
* `SSet.IsReplete`, `SSet.isReplete_def`, `SSet.isReplete_iff`,
  `SSet.IsReplete.iff_of_isEquivalence`: replete vertex predicates and equivalence invariance.
* `SSet.essentialImagePred`, `SSet.essentialImage`, `SSet.mem_essentialImage_obj_zero_iff`:
  the essential image vertex predicate and full enhanced subcategory of `f : X ⟶ Y`.
* `SSet.IsEssentiallySurjective.of_isIso`, `SSet.IsEssentiallySurjective.comp`,
  `SSet.IsEssentiallySurjective.of_comp`, `SSet.QCat.isEssentiallySurjective_iff_of_iso`,
  `SSet.QCat.IsCategoricalEquivalence.isEssentiallySurjective`: categorical closure, right
  cancellation, `2`-isomorphism invariance in `QCat`, and essential surjectivity of categorical
  equivalences.
* `SSet.isEssentiallySurjective_iff_essSurj_mapHomotopyCategory`: a morphism into a quasicategory
  is essentially surjective if and only if its induced functor on homotopy categories is
  essentially surjective.
* `CategoryTheory.nerve.isEssentiallySurjective_nerveMap_iff`,
  `CategoryTheory.nerve.isFullyFaithful_nerveMap_iff`,
  `CategoryTheory.nerve.isEquivalence_iff_isFullyFaithful_and_isEssentiallySurjective_nerveMap`:
  exact nerve characterizations of essential surjectivity, full faithfulness, and categorical
  equivalence for functors between ordinary categories.
* `SSet.Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff`,
  `SSet.categoricalFibration_fullEnhancedSubcategory_ι_iff`: full enhanced subcategory inclusions
  reflect and preserve equivalences, and are categorical fibrations if and only if the defining
  vertex predicate is replete; complemented by complete-lattice and preimage closure of
  `SSet.IsReplete`.
* `SSet.toEssentialImage`, `SSet.toEssentialImage_ι`, `SSet.eq_toEssentialImage_of_comp_ι`,
  `SSet.essentialImage_eq_top_iff`, `SSet.isReplete_essentialImagePred`: the essential image
  factorization into an essentially surjective map followed by a fully faithful categorical
  fibration, together with `[Nontrivial]` separation witnesses on `SSet.coherentIso` and
  `CategoryTheory.nerve (CategoryTheory.Discrete Bool)`.
-/

public section

open CategoryTheory Opposite Simplicial HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

universe u v

namespace SSet

/-! ### Essential surjectivity, replete predicates, and essential image -/

section Definitions

variable {X Y : SSet.{u}}

/-- A morphism of simplicial sets `f : X ⟶ Y` is *essentially surjective* when every vertex `y` of
`Y` receives an equivalence `e : Y.Edge (f.app _ x) y` from the image of some vertex `x` of `X`. -/
@[mk_iff]
class IsEssentiallySurjective (f : X ⟶ Y) : Prop where
  /-- Every vertex of `Y` is equivalent to `f.app _ x` for some vertex `x` of `X`. -/
  exists_isEquivalence (y : Y _⦋0⦌) :
    ∃ (x : X _⦋0⦌) (e : Y.Edge (f.app _ x) y), e.IsEquivalence

namespace IsEssentiallySurjective

variable (f : X ⟶ Y) [IsEssentiallySurjective f]

/-- A chosen source vertex `x : X _⦋0⦌` whose image under an essentially surjective map `f` is
equivalent to `y`. -/
noncomputable def chosenOrigin (y : Y _⦋0⦌) : X _⦋0⦌ :=
  (exists_isEquivalence (f := f) y).choose

/-- A chosen edge `f (chosenOrigin f y) ⟶ y` witnessing essential surjectivity of `f` at `y`. -/
noncomputable def chosenEdge (y : Y _⦋0⦌) : Y.Edge (f.app _ (chosenOrigin f y)) y :=
  (exists_isEquivalence (f := f) y).choose_spec.choose

/-- The chosen edge `chosenEdge f y` from `f (chosenOrigin f y)` to `y` is an equivalence in `Y`. -/
lemma isEquivalence_chosenEdge (y : Y _⦋0⦌) : (chosenEdge f y).IsEquivalence :=
  (exists_isEquivalence (f := f) y).choose_spec.choose_spec

end IsEssentiallySurjective

/-- A predicate `P` on the vertices of a simplicial set `X` is *replete* when it is closed forward
along equivalences: if `e : X.Edge x y` is an equivalence and `P x` holds, then `P y` holds. -/
def IsReplete (X : SSet.{u}) (P : X _⦋0⦌ → Prop) : Prop :=
  ∀ ⦃x y : X _⦋0⦌⦄ (e : X.Edge x y), e.IsEquivalence → P x → P y

/-- Propositional unfolding of `SSet.IsReplete`. -/
lemma isReplete_def (X : SSet.{u}) (P : X _⦋0⦌ → Prop) :
    X.IsReplete P = ∀ ⦃x y : X _⦋0⦌⦄ (e : X.Edge x y), e.IsEquivalence → P x → P y := by
  rfl

/-- A vertex predicate `P` on `X` is replete if and only if it is preserved along every equivalence
edge of `X`. -/
@[simp, grind =]
lemma isReplete_iff (X : SSet.{u}) (P : X _⦋0⦌ → Prop) :
    X.IsReplete P ↔ ∀ ⦃x y : X _⦋0⦌⦄ (e : X.Edge x y), e.IsEquivalence → P x → P y :=
  Iff.rfl

/-- A replete vertex predicate `P` is invariant across equivalences: if `e : X.Edge x y` is an
equivalence, then `P x ↔ P y`. -/
lemma IsReplete.iff_of_isEquivalence {P : X _⦋0⦌ → Prop} (hP : X.IsReplete P) {x y : X _⦋0⦌}
    (e : X.Edge x y) (he : e.IsEquivalence) : P x ↔ P y :=
  ⟨hP e he, hP he.invStruct.inv he.invStruct.invStructInv.isEquivalence⟩

/-- The *essential image predicate* of a morphism `f : X ⟶ Y` on the vertices of `Y`: a vertex `y`
satisfies `essentialImagePred f y` when there exists a vertex `x` of `X` and an equivalence
`e : Y.Edge (f.app _ x) y`. -/
def essentialImagePred (f : X ⟶ Y) : Y _⦋0⦌ → Prop :=
  fun y ↦ ∃ (x : X _⦋0⦌) (e : Y.Edge (f.app _ x) y), e.IsEquivalence

/-- Propositional unfolding of `SSet.essentialImagePred`. -/
lemma essentialImagePred_def (f : X ⟶ Y) :
    essentialImagePred f = fun y ↦ ∃ (x : X _⦋0⦌) (e : Y.Edge (f.app _ x) y), e.IsEquivalence := by
  rfl

/-- A vertex `y` satisfies `essentialImagePred f` if and only if it receives an equivalence from
`f.app _ x` for some vertex `x` of `X`. -/
@[simp, grind =]
lemma essentialImagePred_iff (f : X ⟶ Y) (y : Y _⦋0⦌) :
    essentialImagePred f y ↔ ∃ (x : X _⦋0⦌) (e : Y.Edge (f.app _ x) y), e.IsEquivalence :=
  Iff.rfl

/-- The *essential image* of a morphism of simplicial sets `f : X ⟶ Y`, defined as the full
enhanced subcategory of `Y` spanned by `essentialImagePred f`. -/
def essentialImage (f : X ⟶ Y) : Y.Subcomplex :=
  Y.fullEnhancedSubcategory (essentialImagePred f)

/-- Propositional unfolding of `SSet.essentialImage` as a full enhanced subcategory of `Y`. -/
lemma essentialImage_def (f : X ⟶ Y) :
    essentialImage f = Y.fullEnhancedSubcategory (essentialImagePred f) := by
  rfl

/-- A vertex `y` of `Y` belongs to `(essentialImage f).obj (op ⦋0⦌)` if and only if there exists a
vertex `x` of `X` and an equivalence `e : Y.Edge (f.app _ x) y`. -/
@[simp, grind =]
lemma mem_essentialImage_obj_zero_iff (f : X ⟶ Y) (y : Y _⦋0⦌) :
    y ∈ (essentialImage f).obj (op ⦋0⦌) ↔
      ∃ (x : X _⦋0⦌) (e : Y.Edge (f.app _ x) y), e.IsEquivalence := by
  rw [essentialImage_def, mem_fullEnhancedSubcategory_obj_zero_iff, essentialImagePred_iff]

end Definitions

/-! ### Closure properties and homotopy-category characterization -/

section ClosureAndHomotopyCategory

variable {X Y Z : SSet.{u}}

namespace IsEssentiallySurjective

/-- Every isomorphism of simplicial sets is essentially surjective. -/
instance of_isIso (f : X ⟶ Y) [IsIso f] : IsEssentiallySurjective f where
  exists_isEquivalence y :=
    ⟨(inv f).app _ y, (Edge.id y).ofEq (by simp) rfl,
      (Edge.isEquivalence_ofEq_iff _ _).2 (Edge.isEquivalence_id y)⟩

/-- Essential surjectivity is closed under composition when the target `Z` is a quasicategory,
since equivalences in `Z` compose via `2`-simplices. -/
instance comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsEssentiallySurjective f] [Quasicategory Z]
    [IsEssentiallySurjective g] : IsEssentiallySurjective (f ≫ g) where
  exists_isEquivalence z := by
    obtain ⟨y, e₂, he₂⟩ := exists_isEquivalence (f := g) z
    obtain ⟨x, e₁, he₁⟩ := exists_isEquivalence (f := f) y
    have he₁' : ((e₁.map g).ofEq rfl rfl).IsEquivalence :=
      (Edge.isEquivalence_ofEq_iff _ _).2 (he₁.map g)
    obtain ⟨e₃, he₃⟩ := Truncated.HomotopyCategory₂.homMk_surjective
      (X := (truncation 2).obj Z) (x₀ := (f ≫ g).app _ x) (x₁ := z)
      (Truncated.HomotopyCategory₂.homMk ((e₁.map g).ofEq rfl rfl).toTruncated ≫
        Truncated.HomotopyCategory₂.homMk e₂.toTruncated)
    exact ⟨x, Edge.ofTruncated e₃, (Edge.CompStruct.ofTruncated
      (Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac he₃.symm)).isEquivalence₀₂ he₁' he₂⟩

/-- Right cancellation for essential surjectivity: if a composite `f ≫ g` is essentially
surjective, then `g` is essentially surjective (without any quasicategory assumption). -/
lemma of_comp {f : X ⟶ Y} {g : Y ⟶ Z} [IsEssentiallySurjective (f ≫ g)] :
    IsEssentiallySurjective g where
  exists_isEquivalence z := by
    obtain ⟨x, e, he⟩ := exists_isEquivalence (f := f ≫ g) z
    exact ⟨f.app _ x, e.ofEq rfl rfl, (Edge.isEquivalence_ofEq_iff _ _).2 he⟩

end IsEssentiallySurjective

private lemma exists_isEquivalence_of_homotopyCategory_iso [Quasicategory Y] {y₀ y₁ : Y _⦋0⦌}
    (φ : HomotopyCategory.mk y₀ ≅ HomotopyCategory.mk y₁) :
    ∃ e : Y.Edge y₀ y₁, e.IsEquivalence := by
  let Y₂ := (truncation 2).obj Y
  have h₀ : (Truncated.HomotopyCategory.toHomotopyCategory₂ Y₂).obj (HomotopyCategory.mk y₀) =
      Truncated.HomotopyCategory₂.mk y₀ :=
    Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk Y₂ y₀
  have h₁ : (Truncated.HomotopyCategory.toHomotopyCategory₂ Y₂).obj (HomotopyCategory.mk y₁) =
      Truncated.HomotopyCategory₂.mk y₁ :=
    Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk Y₂ y₁
  let ψ : Truncated.HomotopyCategory₂.mk y₀ ≅ Truncated.HomotopyCategory₂.mk y₁ :=
    eqToIso h₀.symm ≪≫ (Truncated.HomotopyCategory.toHomotopyCategory₂ Y₂).mapIso φ ≪≫ eqToIso h₁
  obtain ⟨e, he⟩ := Truncated.HomotopyCategory₂.homMk_surjective ψ.hom
  refine ⟨Edge.ofTruncated e, (Edge.isEquivalence_iff_isIso _).2 ?_⟩
  change IsIso (Truncated.HomotopyCategory₂.homMk e)
  exact he ▸ ψ.isIso_hom

/-- A morphism `f : X ⟶ Y` into a quasicategory `Y` is essentially surjective if and only if the
induced functor `mapHomotopyCategory f : X.HomotopyCategory ⥤ Y.HomotopyCategory` on homotopy
categories is essentially surjective. -/
theorem isEssentiallySurjective_iff_essSurj_mapHomotopyCategory [Quasicategory Y] (f : X ⟶ Y) :
    IsEssentiallySurjective f ↔ (mapHomotopyCategory f).EssSurj := by
  rw [isEssentiallySurjective_iff]
  refine ⟨fun h ↦ ⟨fun y ↦ ?_⟩, fun h y ↦ ?_⟩
  · induction y using HomotopyCategory.rec with | mk y => ?_
    obtain ⟨x, e, he⟩ := h y
    have hIso : IsIso (HomotopyCategory.homMk e) :=
      (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).1 he
    exact ⟨.mk x, ⟨@asIso _ _ _ _ (HomotopyCategory.homMk e) hIso⟩⟩
  · obtain ⟨x, ⟨iso⟩⟩ := h.mem_essImage (.mk y)
    induction x using HomotopyCategory.rec with | mk x => ?_
    exact let ⟨e, he⟩ := exists_isEquivalence_of_homotopyCategory_iso iso; ⟨x, e, he⟩

end ClosureAndHomotopyCategory

namespace QCat

variable {X Y : QCat.{u}}

/-- Essential surjectivity of `1`-morphisms in the bicategory `QCat` of quasicategories is
invariant under `2`-isomorphisms `f ≅ g`. -/
theorem isEssentiallySurjective_iff_of_iso {f g : X ⟶ Y} (α : f ≅ g) :
    IsEssentiallySurjective f.hom ↔ IsEssentiallySurjective g.hom := by
  have : Quasicategory Y.obj := Y.property
  rw [isEssentiallySurjective_iff_essSurj_mapHomotopyCategory,
    isEssentiallySurjective_iff_essSurj_mapHomotopyCategory]
  let β : mapHomotopyCategory f.hom ≅ mapHomotopyCategory g.hom :=
    eqToIso (homotopyCategoryFunctor_obj f).symm ≪≫
      (homotopyCategoryFunctor X Y).mapIso α ≪≫ eqToIso (homotopyCategoryFunctor_obj g)
  exact ⟨fun _ ↦ Functor.essSurj_of_iso β, fun _ ↦ Functor.essSurj_of_iso β.symm⟩

/-- Every categorical equivalence of quasicategories is essentially surjective. -/
theorem IsCategoricalEquivalence.isEssentiallySurjective {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence f) : IsEssentiallySurjective f.hom := by
  have : Quasicategory Y.obj := Y.property
  have : (mapHomotopyCategory f.hom).IsEquivalence := hf.isEquivalence_mapHomotopyCategory
  exact (isEssentiallySurjective_iff_essSurj_mapHomotopyCategory f.hom).2 inferInstance

end QCat

end SSet

/-! ### Nerve characterizations -/

namespace CategoryTheory.nerve

open SSet

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- For a functor `F : C ⥤ D` between ordinary categories, its nerve `nerveMap F` is essentially
surjective if and only if `F` is essentially surjective. -/
theorem isEssentiallySurjective_nerveMap_iff (F : C ⥤ D) :
    SSet.IsEssentiallySurjective (nerveMap F) ↔ F.EssSurj := by
  rw [SSet.isEssentiallySurjective_iff]
  refine ⟨fun h ↦ ⟨fun b ↦ ?_⟩, fun h y ↦ ?_⟩
  · obtain ⟨x, e, he⟩ := h (nerveEquiv.symm b)
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨g, hg⟩ := edgeMk_surjective (e.ofEq (nerveMap_app_mk₀ F a) rfl)
    have : IsIso g :=
      (isEquivalence_edgeMk_iff g).1 (hg ▸ (Edge.isEquivalence_ofEq_iff _ _).2 he)
    exact ⟨a, ⟨asIso g⟩⟩
  · obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨a, ⟨iso⟩⟩ := h.mem_essImage b
    exact ⟨nerveEquiv.symm a, (edgeMk iso.hom).ofEq (nerveMap_app_mk₀ F a).symm rfl,
      (Edge.isEquivalence_ofEq_iff _ _).2 ((isEquivalence_edgeMk_iff _).2 inferInstance)⟩

/-- For a functor `F : C ⥤ D` between ordinary categories, its nerve `nerveMap F` is fully faithful
as a map of simplicial sets if and only if `F` is both full and faithful. -/
theorem isFullyFaithful_nerveMap_iff (F : C ⥤ D) :
    SSet.IsFullyFaithful (nerveMap F) ↔ F.Full ∧ F.Faithful := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  have hbij : ∀ a b : C, Function.Bijective (fun f : a ⟶ b ↦ F.map f) := fun a b ↦ by
    let x : (nerve C) _⦋0⦌ := nerveEquiv.symm a
    let y : (nerve C) _⦋0⦌ := nerveEquiv.symm b
    have h1 := bijective_mapπ₀_of_weakEquivalence (rightMappingSpace.map x y (nerveMap F))
    have hc := rightMappingSpace.constEdgeIso_hom_comp_map (x := x) (y := y) (nerveMap F)
    have hiso1 : Function.Bijective (mapπ₀ (rightMappingSpace.constEdgeIso x y).hom) :=
      bijective_mapπ₀_of_weakEquivalence _
    have hiso2 : Function.Bijective (mapπ₀
        (rightMappingSpace.constEdgeIso ((nerveMap F).app _ x) ((nerveMap F).app _ y)).hom) :=
      bijective_mapπ₀_of_weakEquivalence _
    have hlhs : Function.Bijective (mapπ₀ ((rightMappingSpace.constEdgeIso x y).hom ≫
        rightMappingSpace.map x y (nerveMap F))) := by
      have hEq : mapπ₀ ((rightMappingSpace.constEdgeIso x y).hom ≫
          rightMappingSpace.map x y (nerveMap F)) =
          mapπ₀ (rightMappingSpace.map x y (nerveMap F)) ∘
            mapπ₀ (rightMappingSpace.constEdgeIso x y).hom :=
        funext fun z ↦ mapπ₀_comp_apply _ _ z
      exact hEq ▸ h1.comp hiso1
    rw [hc] at hlhs
    have hmap : Function.Bijective (mapπ₀ ((Functor.const SimplexCategoryᵒᵖ).map
        (↾fun e : (nerve C).Edge x y ↦ e.map (nerveMap F)))) := by
      have hrhs : mapπ₀ ((Functor.const SimplexCategoryᵒᵖ).map
            (↾fun e : (nerve C).Edge x y ↦ e.map (nerveMap F)) ≫
          (rightMappingSpace.constEdgeIso ((nerveMap F).app _ x) ((nerveMap F).app _ y)).hom) =
          mapπ₀
            (rightMappingSpace.constEdgeIso ((nerveMap F).app _ x) ((nerveMap F).app _ y)).hom ∘
          mapπ₀ ((Functor.const SimplexCategoryᵒᵖ).map
            (↾fun e : (nerve C).Edge x y ↦ e.map (nerveMap F))) :=
        funext fun z ↦ mapπ₀_comp_apply _ _ z
      exact (hiso2.of_comp_iff' _).1 (hrhs ▸ hlhs)
    have hedge : Function.Bijective (fun e : (nerve C).Edge x y ↦ e.map (nerveMap F)) := by
      have hcomm : (constπ₀Equiv _).toFun ∘
          mapπ₀ ((Functor.const SimplexCategoryᵒᵖ).map
            (↾fun e : (nerve C).Edge x y ↦ e.map (nerveMap F))) ∘
          (constπ₀Equiv _).symm =
          fun e : (nerve C).Edge x y ↦ e.map (nerveMap F) :=
        funext fun e ↦ by simp [mapπ₀_mk]
      exact hcomm ▸ (constπ₀Equiv _).bijective.comp (hmap.comp (constπ₀Equiv _).symm.bijective)
    have hE : Function.Bijective (edgeMk : (a ⟶ b) → (nerve C).Edge x y) :=
      ⟨Function.LeftInverse.injective (g := homEquiv) fun _ ↦ homEquiv_edgeMk _, edgeMk_surjective⟩
    exact (funext fun f : a ⟶ b ↦ homEquiv_edgeMk_map_nerveMap f F) ▸
      homEquiv.bijective.comp (hedge.comp hE)
  exact ⟨{ map_surjective := fun {a b} g ↦ (hbij a b).2 g },
    { map_injective := fun {a b} _ _ h ↦ (hbij a b).1 h }⟩

/-- A functor `F : C ⥤ D` between ordinary categories is an equivalence of categories if and only
if its nerve `nerveMap F` is both fully faithful and essentially surjective as a morphism of
simplicial sets. -/
theorem isEquivalence_iff_isFullyFaithful_and_isEssentiallySurjective_nerveMap (F : C ⥤ D) :
    F.IsEquivalence ↔
      SSet.IsFullyFaithful (nerveMap F) ∧ SSet.IsEssentiallySurjective (nerveMap F) := by
  rw [isFullyFaithful_nerveMap_iff, isEssentiallySurjective_nerveMap_iff]
  exact ⟨fun _ ↦ ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩,
    fun ⟨⟨hFull, hFaithful⟩, hEss⟩ ↦ { full := hFull, faithful := hFaithful, essSurj := hEss }⟩

end CategoryTheory.nerve

/-! ### Replete subcategories and the categorical fibration criterion -/

namespace SSet

section RepleteSubcategories

variable {W X : SSet.{u}}

private lemma edge_mem_fullEnhancedSubcategory {P : X _⦋0⦌ → Prop} {x₀ x₁ : X _⦋0⦌}
    (e : X.Edge x₀ x₁) (h₀ : P x₀) (h₁ : P x₁) :
    e.edge ∈ (X.fullEnhancedSubcategory P).obj (op ⦋1⦌) := by
  rw [mem_fullEnhancedSubcategory_obj_iff_forall_fin]
  intro i
  fin_cases i <;> dsimp
  · have hd := e.src_eq
    rw [SimplicialObject.δ, show SimplexCategory.δ (n := 0) 1 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by
      ext j; fin_cases j; rfl] at hd
    rwa [hd]
  · have hd := e.tgt_eq
    rw [SimplicialObject.δ, show SimplexCategory.δ (n := 0) 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by
      ext j; fin_cases j; rfl] at hd
    rwa [hd]

private lemma compStruct_mem_fullEnhancedSubcategory {P : X _⦋0⦌ → Prop} {x₀ x₁ x₂ : X _⦋0⦌}
    {e₀₁ : X.Edge x₀ x₁} {e₁₂ : X.Edge x₁ x₂} {e₀₂ : X.Edge x₀ x₂}
    (c : Edge.CompStruct e₀₁ e₁₂ e₀₂) (h₀ : P x₀) (h₁ : P x₁) (h₂ : P x₂) :
    c.simplex ∈ (X.fullEnhancedSubcategory P).obj (op ⦋2⦌) := by
  rw [mem_fullEnhancedSubcategory_obj_iff_forall_fin]
  intro i
  fin_cases i <;> dsimp
  · have hd := congrArg (X.δ 1) c.d₂
    rw [e₀₁.src_eq, SimplicialObject.δ, SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp,
      show SimplexCategory.δ (n := 0) 1 ≫ SimplexCategory.δ (n := 1) 2 =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 by ext j; fin_cases j; rfl] at hd
    rwa [hd]
  · have hd := congrArg (X.δ 0) c.d₂
    rw [e₀₁.tgt_eq, SimplicialObject.δ, SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp,
      show SimplexCategory.δ (n := 0) 0 ≫ SimplexCategory.δ (n := 1) 2 =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 by ext j; fin_cases j; rfl] at hd
    rwa [hd]
  · have hd := congrArg (X.δ 0) c.d₀
    rw [e₁₂.tgt_eq, SimplicialObject.δ, SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp,
      show SimplexCategory.δ (n := 0) 0 ≫ SimplexCategory.δ (n := 1) 0 =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 by ext j; fin_cases j; rfl] at hd
    rwa [hd]

/-- The inclusion of any full enhanced subcategory `X.fullEnhancedSubcategory P` both preserves and
reflects equivalence edges: an edge `e` of `X.fullEnhancedSubcategory P` is an equivalence if and
only if its image in `X` is an equivalence. -/
@[simp]
theorem Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff (P : X _⦋0⦌ → Prop)
    {x y : (X.fullEnhancedSubcategory P : SSet.{u}) _⦋0⦌}
    (e : (X.fullEnhancedSubcategory P : SSet.{u}).Edge x y) :
    (e.map (X.fullEnhancedSubcategory P).ι).IsEquivalence ↔ e.IsEquivalence := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map _⟩
  let I := h.invStruct
  have hx : P x.1 := (mem_fullEnhancedSubcategory_obj_zero_iff P x.1).1 x.2
  have hy : P y.1 := (mem_fullEnhancedSubcategory_obj_zero_iff P y.1).1 y.2
  exact Edge.InvStruct.isEquivalence
    { inv := I.inv.toSubcomplex _ (edge_mem_fullEnhancedSubcategory I.inv hy hx)
      homInvId := (I.homInvId.toSubcomplex _
        (compStruct_mem_fullEnhancedSubcategory I.homInvId hx hy hx)).ofEq
        (Subtype.ext rfl) (Subtype.ext rfl) (Subtype.ext rfl)
      invHomId := (I.invHomId.toSubcomplex _
        (compStruct_mem_fullEnhancedSubcategory I.invHomId hy hx hy)).ofEq
        (Subtype.ext rfl) (Subtype.ext rfl) (Subtype.ext rfl) }

/-- **Exact Categorical Fibration Criterion for Full Enhanced Subcategories**: the inclusion
`(X.fullEnhancedSubcategory P).ι` of a full enhanced subcategory of an arbitrary simplicial set `X`
is a categorical fibration if and only if the vertex predicate `P` is replete. -/
theorem categoricalFibration_fullEnhancedSubcategory_ι_iff (P : X _⦋0⦌ → Prop) :
    CategoricalFibration (X.fullEnhancedSubcategory P).ι ↔ X.IsReplete P := by
  rw [categoricalFibration_iff, isReplete_iff]
  refine ⟨fun ⟨_, hlift⟩ x y e he hx ↦ ?_, fun hP ↦ ⟨inferInstance, fun x₀ y₁ e he ↦ ?_⟩⟩
  · obtain ⟨x₁, e', _, hpe'⟩ :=
      hlift ⟨x, (mem_fullEnhancedSubcategory_obj_zero_iff P x).2 hx⟩ e he
    have hy : y = x₁.1 := e.tgt_eq.symm.trans ((congrArg (X.δ 0) hpe').symm.trans
      ((δ_naturality_apply (X.fullEnhancedSubcategory P).ι 0 e'.edge).symm.trans
        (congrArg Subtype.val e'.tgt_eq)))
    exact hy ▸ (mem_fullEnhancedSubcategory_obj_zero_iff P x₁.1).1 x₁.2
  · have hx₀ : P x₀.1 := (mem_fullEnhancedSubcategory_obj_zero_iff P x₀.1).1 x₀.2
    have hy₁ : P y₁ := hP e he hx₀
    let e' : (X.fullEnhancedSubcategory P : SSet.{u}).Edge x₀
        ⟨y₁, (mem_fullEnhancedSubcategory_obj_zero_iff P y₁).2 hy₁⟩ :=
      (e.toSubcomplex _ (edge_mem_fullEnhancedSubcategory e hx₀ hy₁)).ofEq
        (Subtype.ext rfl) (Subtype.ext rfl)
    exact ⟨_, e', (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff P e').1
      ((Edge.isEquivalence_iff_of_edge_eq (e := e) rfl).1 he), rfl⟩

/-- The top predicate `⊤` on the vertices of `X` is replete. -/
lemma isReplete_top (X : SSet.{u}) : X.IsReplete ⊤ :=
  fun _ _ _ _ _ ↦ trivial

/-- The bottom predicate `⊥` on the vertices of `X` is replete. -/
lemma isReplete_bot (X : SSet.{u}) : X.IsReplete ⊥ :=
  fun _ _ _ _ h ↦ h.elim

/-- Replete vertex predicates are closed under binary infima. -/
lemma IsReplete.inf {P Q : X _⦋0⦌ → Prop} (hP : X.IsReplete P) (hQ : X.IsReplete Q) :
    X.IsReplete (P ⊓ Q) :=
  fun _ _ e he ⟨hxP, hxQ⟩ ↦ ⟨hP e he hxP, hQ e he hxQ⟩

/-- Replete vertex predicates are closed under binary suprema. -/
lemma IsReplete.sup {P Q : X _⦋0⦌ → Prop} (hP : X.IsReplete P) (hQ : X.IsReplete Q) :
    X.IsReplete (P ⊔ Q) :=
  fun _ _ e he h ↦ h.elim (fun hxP ↦ Or.inl (hP e he hxP)) (fun hxQ ↦ Or.inr (hQ e he hxQ))

/-- Replete vertex predicates are closed under arbitrary set infima `sInf`. -/
lemma IsReplete.sInf {S : Set (X _⦋0⦌ → Prop)} (hS : ∀ P ∈ S, X.IsReplete P) :
    X.IsReplete (sInf S) :=
  fun _ _ e he hx ↦ by
    rw [sInf_apply, iInf_Prop_eq] at hx ⊢
    exact fun ⟨P, hPS⟩ ↦ hS P hPS e he (hx ⟨P, hPS⟩)

/-- Replete vertex predicates are closed under arbitrary set suprema `sSup`. -/
lemma IsReplete.sSup {S : Set (X _⦋0⦌ → Prop)} (hS : ∀ P ∈ S, X.IsReplete P) :
    X.IsReplete (sSup S) :=
  fun _ _ e he hx ↦ by
    rw [sSup_apply, iSup_Prop_eq] at hx ⊢
    exact let ⟨⟨P, hPS⟩, hxP⟩ := hx; ⟨⟨P, hPS⟩, hS P hPS e he hxP⟩

/-- Replete vertex predicates are closed under indexed infima `⨅`. -/
lemma IsReplete.iInf {ι : Sort*} {P : ι → X _⦋0⦌ → Prop} (hP : ∀ i, X.IsReplete (P i)) :
    X.IsReplete (⨅ i, P i) :=
  fun _ _ e he hx ↦ by
    rw [iInf_apply, iInf_Prop_eq] at hx ⊢
    exact fun i ↦ hP i e he (hx i)

/-- Replete vertex predicates are closed under indexed suprema `⨆`. -/
lemma IsReplete.iSup {ι : Sort*} {P : ι → X _⦋0⦌ → Prop} (hP : ∀ i, X.IsReplete (P i)) :
    X.IsReplete (⨆ i, P i) :=
  fun _ _ e he hx ↦ by
    rw [iSup_apply, iSup_Prop_eq] at hx ⊢
    exact let ⟨i, hxi⟩ := hx; ⟨i, hP i e he hxi⟩

/-- Pulling back a replete vertex predicate `P` on `X` along any morphism `f : W ⟶ X` of simplicial
sets yields a replete vertex predicate on `W`. -/
lemma IsReplete.preimage {P : X _⦋0⦌ → Prop} (hP : X.IsReplete P) (f : W ⟶ X) :
    W.IsReplete (fun w ↦ P (f.app _ w)) :=
  fun _ _ e he hw ↦ hP (e.map f) (he.map f) hw

end RepleteSubcategories

/-! ### Essential image factorization -/

section EssentialImageFactorization

variable {X Y : SSet.{u}}

/-- The simplicial range `Subcomplex.range f` of any morphism `f : X ⟶ Y` is contained in its
essential image `essentialImage f`. -/
lemma range_le_essentialImage (f : X ⟶ Y) : Subcomplex.range f ≤ essentialImage f := by
  rw [essentialImage_def, range_le_fullEnhancedSubcategory_iff]
  exact fun x ↦ ⟨x, Edge.id (f.app _ x), Edge.isEquivalence_id _⟩

/-- The canonical morphism `X ⟶ essentialImage f` factoring `f : X ⟶ Y` through its essential
image. -/
def toEssentialImage (f : X ⟶ Y) : X ⟶ essentialImage f :=
  Subcomplex.lift f (range_le_essentialImage f)

/-- Propositional unfolding of `SSet.toEssentialImage` via `Subcomplex.lift`. -/
lemma toEssentialImage_def (f : X ⟶ Y) :
    toEssentialImage f = Subcomplex.lift f (range_le_essentialImage f) := by
  rfl

/-- Composing `toEssentialImage f` with the inclusion `(essentialImage f).ι` recovers `f`. -/
@[reassoc (attr := simp)]
lemma toEssentialImage_ι (f : X ⟶ Y) : toEssentialImage f ≫ (essentialImage f).ι = f := by
  rw [toEssentialImage_def, Subcomplex.lift_ι]

/-- Evaluating `toEssentialImage f` on a simplex `s` and coercing to `Y` gives `f.app _ s`. -/
@[simp, grind =]
lemma toEssentialImage_app_coe (f : X ⟶ Y) {n : SimplexCategoryᵒᵖ} (s : X.obj n) :
    dsimp% ((toEssentialImage f).app n s).1 = f.app n s := by
  rw [toEssentialImage_def, Subcomplex.lift_app_coe]

/-- Uniqueness of the factorization through `(essentialImage f).ι`: any morphism
`g : X ⟶ essentialImage f` satisfying `g ≫ (essentialImage f).ι = f` equals `toEssentialImage f`. -/
lemma eq_toEssentialImage_of_comp_ι {f : X ⟶ Y} {g : X ⟶ essentialImage f}
    (hg : g ≫ (essentialImage f).ι = f) : g = toEssentialImage f := by
  rw [← cancel_mono (essentialImage f).ι, hg, toEssentialImage_ι]

/-- The essential image of `f : X ⟶ Y` is the entire target `⊤` if and only if `f` is essentially
surjective. -/
theorem essentialImage_eq_top_iff (f : X ⟶ Y) :
    essentialImage f = ⊤ ↔ IsEssentiallySurjective f := by
  rw [← top_le_iff, essentialImage_def, le_fullEnhancedSubcategory_iff,
    isEssentiallySurjective_iff]
  simp

/-- The inclusion `(essentialImage f).ι` of the essential image is fully faithful. -/
instance instIsFullyFaithfulEssentialImage (f : X ⟶ Y) : IsFullyFaithful (essentialImage f).ι := by
  rw [essentialImage_def]
  infer_instance

/-- The corestriction `toEssentialImage f : X ⟶ essentialImage f` onto the essential image is
essentially surjective. -/
instance instIsEssentiallySurjectiveToEssentialImage (f : X ⟶ Y) :
    IsEssentiallySurjective (toEssentialImage f) where
  exists_isEquivalence y := by
    obtain ⟨x, e, he⟩ := (mem_essentialImage_obj_zero_iff f y.1).1 y.2
    have hx : essentialImagePred f (f.app _ x) :=
      (essentialImagePred_iff f _).2 ⟨x, Edge.id _, Edge.isEquivalence_id _⟩
    have hy : essentialImagePred f y.1 := (essentialImagePred_iff f _).2 ⟨x, e, he⟩
    let e' : (essentialImage f : SSet.{u}).Edge ((toEssentialImage f).app _ x) y :=
      (e.toSubcomplex (essentialImage f) (edge_mem_fullEnhancedSubcategory e hx hy)).ofEq
        (Subtype.ext rfl) (Subtype.ext rfl)
    exact ⟨x, e', (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff
      (essentialImagePred f) e').1 ((Edge.isEquivalence_iff_of_edge_eq (e := e) rfl).1 he)⟩

section QuasicategoryTarget

variable [Quasicategory Y] (f : X ⟶ Y)

/-- When `Y` is a quasicategory, the essential image predicate `essentialImagePred f` is replete. -/
theorem isReplete_essentialImagePred : Y.IsReplete (essentialImagePred f) := by
  intro y₀ y₁ e he ⟨x, e₀, he₀⟩
  obtain ⟨e₁, he₁⟩ := Truncated.HomotopyCategory₂.homMk_surjective
    (X := (truncation 2).obj Y) (x₀ := f.app _ x) (x₁ := y₁)
    (Truncated.HomotopyCategory₂.homMk e₀.toTruncated ≫
      Truncated.HomotopyCategory₂.homMk e.toTruncated)
  exact ⟨x, Edge.ofTruncated e₁, (Edge.CompStruct.ofTruncated
    (Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac he₁.symm)).isEquivalence₀₂ he₀ he⟩

/-- When `Y` is a quasicategory, the inclusion `(essentialImage f).ι` of the essential image is a
categorical fibration. -/
instance instCategoricalFibrationEssentialImage : CategoricalFibration (essentialImage f).ι := by
  rw [essentialImage_def, categoricalFibration_fullEnhancedSubcategory_ι_iff]
  exact isReplete_essentialImagePred f

/-- When `Y` is a quasicategory, its essential image `essentialImage f` is a quasicategory. -/
instance instQuasicategoryEssentialImage : Quasicategory (essentialImage f : SSet.{u}) := by
  rw [essentialImage_def]
  infer_instance

end QuasicategoryTarget

end EssentialImageFactorization

/-! ### Non-vacuity and separating witnesses -/

section Witnesses

/-- Inclusion of the point `nerve (Codiscrete (ULift Unit))` at the initial vertex of
`coherentIso.{u}` (`nerve WalkingIso`). -/
def pointToCoherentIso : nerve (Codiscrete (ULift.{u} Unit)) ⟶ coherentIso.{u} :=
  nerveMap (Codiscrete.functorOfFun fun _ : ULift.{u} Unit ↦ ULift.up false)

/-- Propositional unfolding of `SSet.pointToCoherentIso`. -/
lemma pointToCoherentIso_def :
    pointToCoherentIso.{u} =
      nerveMap (Codiscrete.functorOfFun fun _ : ULift.{u} Unit ↦ ULift.up false) := by
  rfl

/-- The point inclusion into `coherentIso` is fully faithful. -/
instance instIsFullyFaithfulPointToCoherentIso : IsFullyFaithful pointToCoherentIso.{u} := by
  rw [pointToCoherentIso_def, CategoryTheory.nerve.isFullyFaithful_nerveMap_iff]
  exact ⟨{ map_surjective := fun _ ↦ ⟨⟨⟩, rfl⟩ },
    { map_injective := fun _ ↦ Subsingleton.elim _ _ }⟩

/-- The point inclusion into `coherentIso` is essentially surjective because both objects of
`WalkingIso` are isomorphic to the chosen object `zero`. -/
instance instIsEssentiallySurjectivePointToCoherentIso :
    IsEssentiallySurjective pointToCoherentIso.{u} := by
  rw [pointToCoherentIso_def, CategoryTheory.nerve.isEssentiallySurjective_nerveMap_iff]
  exact ⟨fun b ↦ ⟨.mk (.up ()), ⟨Codiscrete.iso _ b⟩⟩⟩

/-- The essential image of the point inclusion into `coherentIso` is the whole target `⊤`. -/
@[simp]
theorem essentialImage_pointToCoherentIso : essentialImage pointToCoherentIso.{u} = ⊤ :=
  (essentialImage_eq_top_iff _).2 inferInstance

/-- In contrast to its essential image, the set-theoretic simplicial range `Subcomplex.range` of
`pointToCoherentIso` is strictly smaller than `⊤`, since `coherentIso.x₁` is omitted. -/
theorem range_pointToCoherentIso_ne_top : Subcomplex.range pointToCoherentIso.{u} ≠ ⊤ := by
  intro h
  have hx₁ : coherentIso.x₁.{u} ∈ (Subcomplex.range pointToCoherentIso.{u}).obj (op ⦋0⦌) := by
    rw [h]
    trivial
  obtain ⟨z, hz⟩ := hx₁
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective z
  rw [pointToCoherentIso_def] at hz
  have hz' := hz.symm.trans (nerveMap_app_mk₀ _ a)
  have h1 : WalkingIso.equivBool (nerveEquiv coherentIso.x₁.{u}) = true := rfl
  have h2 : WalkingIso.equivBool (nerveEquiv (ComposableArrows.mk₀
      ((Codiscrete.functorOfFun fun _ : ULift.{u} Unit ↦ ULift.up.{u} false).obj a))) = false :=
    rfl
  exact Bool.false_ne_true (h2.symm.trans ((congrArg (fun s ↦ WalkingIso.equivBool (nerveEquiv s))
    hz').symm.trans h1))

/-- The nerve of the discrete two-object category `Discrete Bool` has a nontrivial set of
vertices. -/
scoped instance nontrivial_nerve_discrete_bool_obj_zero :
    Nontrivial ((nerve (Discrete Bool)) _⦋0⦌) :=
  ⟨⟨ComposableArrows.mk₀ (.mk false), ComposableArrows.mk₀ (.mk true), fun h ↦ by
    have h0 := congrArg (fun s ↦ (nerveEquiv s).as) h
    simp [nerveEquiv] at h0⟩⟩

/-- Inclusion of the point `nerve (Discrete PUnit)` at `false` into `nerve (Discrete Bool)`. -/
def pointToNerveDiscreteBool : nerve (Discrete PUnit.{1}) ⟶ nerve (Discrete Bool) :=
  nerveMap (Discrete.functor fun _ : PUnit.{1} ↦ Discrete.mk false)

/-- Propositional unfolding of `SSet.pointToNerveDiscreteBool`. -/
lemma pointToNerveDiscreteBool_def :
    pointToNerveDiscreteBool =
      nerveMap (Discrete.functor fun _ : PUnit.{1} ↦ Discrete.mk false) := by
  rfl

/-- The point inclusion into `nerve (Discrete Bool)` is fully faithful. -/
instance instIsFullyFaithfulPointToNerveDiscreteBool :
    IsFullyFaithful pointToNerveDiscreteBool := by
  rw [pointToNerveDiscreteBool_def, CategoryTheory.nerve.isFullyFaithful_nerveMap_iff]
  refine ⟨{ map_surjective := fun {a b} _ ↦ ?_ },
    { map_injective := fun _ ↦ Subsingleton.elim _ _ }⟩
  obtain rfl : a = b := Subsingleton.elim a b
  exact ⟨𝟙 a, Subsingleton.elim _ _⟩

/-- The point inclusion into `nerve (Discrete Bool)` is not essentially surjective, since `true`
admits no morphism from `false` in `Discrete Bool`. -/
theorem not_isEssentiallySurjective_pointToNerveDiscreteBool :
    ¬ IsEssentiallySurjective pointToNerveDiscreteBool := by
  rw [pointToNerveDiscreteBool_def, CategoryTheory.nerve.isEssentiallySurjective_nerveMap_iff]
  intro h
  obtain ⟨a, ⟨iso⟩⟩ := h.mem_essImage (.mk true)
  have hEq : ((Discrete.functor fun _ : PUnit.{1} ↦ Discrete.mk false).obj a).as = true :=
    Discrete.eq_of_hom iso.hom
  simp at hEq

end Witnesses

end SSet
