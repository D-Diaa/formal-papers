module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Core

import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import all TauCeti.AlgebraicTopology.SimplicialSet.Nerve.FunctorCategory

/-!
# Homotopy Adjunctions in the Strict Bicategory of Quasicategories

This module develops strict `2`-functoriality of the nerve and homotopy-category constructions
between `Cat` and `SSet.QCat`, induced homotopy-category adjunctions, nerve adjunction lifting and
reflection, and uniqueness of adjoints up to `2`-isomorphism and vertexwise equivalence:

1. `CategoryTheory.NatTrans.nerveMap` and `SSet.QCat.mapHomotopyCategoryNatTrans` act functorially
   and compatibly with whiskering, assembling into `SSet.QCat.nerveStrictPseudofunctor` and
   `SSet.QCat.hoStrictPseudofunctor`.
2. Internal adjunctions in `SSet.QCat` induce functor adjunctions on homotopy categories
   (`SSet.QCat.mapHomotopyCategoryAdjunction`), ordinary adjunctions lift to `SSet.QCat`
   (`CategoryTheory.Adjunction.toQCat`), and invertible counit or unit yields full faithfulness on
   homotopy categories.
3. Homotopy adjunctions on nerves match ordinary adjunctions (`CategoryTheory.Adjunction.ofQCat`,
   `SSet.QCat.nonempty_adjunction_homMk_nerveMap_iff`), adjoints in `SSet.QCat` are unique up to
   canonical `2`-isomorphism and vertexwise equivalence, and `[Nontrivial]` witnesses separate
   homotopy adjunctions from categorical equivalences and arbitrary morphism pairs.

## Main declarations

* `CategoryTheory.NatTrans.nerveMap`, `CategoryTheory.Iso.nerveMap_hom`,
  `CategoryTheory.Iso.nerveMap_inv`, `SSet.QCat.mapHomotopyCategoryNatTrans`.
* `SSet.QCat.nerveStrictPseudofunctor`, `SSet.QCat.hoStrictPseudofunctor`.
* `SSet.QCat.mapHomotopyCategoryAdjunction`, `CategoryTheory.Adjunction.toQCat`,
  `SSet.QCat.fullyFaithfulMapHomotopyCategoryRight`,
  `SSet.QCat.fullyFaithfulMapHomotopyCategoryLeft`.
* `CategoryTheory.Adjunction.ofQCat`, `SSet.QCat.nonempty_adjunction_homMk_nerveMap_iff`,
  `SSet.QCat.rightAdjointUniqueIso`, `SSet.QCat.exists_isEquivalence_of_rightAdjoint`,
  `SSet.QCat.leftAdjointUniqueIso`, `SSet.QCat.exists_isEquivalence_of_leftAdjoint`.
-/

public section

universe v u

open CategoryTheory Bicategory MonoidalCategory Opposite Simplicial SSet

section Helpers
private lemma nerveFunctorCategoryToIhom_app_app {C D : Type u} [Category.{v} C] [Category.{v} D]
    {m n : SimplexCategoryᵒᵖ} (Φ : (nerve (C ⥤ D)).obj m) (φ : m ⟶ n) (c : (nerve C).obj n) :
    (((TauCeti.nerveFunctorCategoryToIhom C D).app m Φ).app n φ) c =
      c.prod' ((nerve (C ⥤ D)).map φ Φ) ⋙ evaluationUncurried C D := (rfl)

private def compLeftFunctor {A B C : Type u} [Category.{u} A] [Category.{u} B] [Category.{u} C]
    (F : A ⥤ B) : (B ⥤ C) ⥤ (A ⥤ C) := { obj G := F ⋙ G, map α := Functor.whiskerLeft F α }

private def compRightFunctor {A B C : Type u} [Category.{u} A] [Category.{u} B] [Category.{u} C]
    (G : B ⥤ C) : (A ⥤ B) ⥤ (A ⥤ C) := { obj F := F ⋙ G, map α := Functor.whiskerRight α G }

private lemma eq_id_comp_id {C : Type*} [Category* C] {x y : C} (f : x ⟶ y) :
    f = 𝟙 x ≫ f ≫ 𝟙 y := by simp

private lemma eqToHom_conj_id {C : Type*} [Category* C] {x y : C} (h : x = y) :
    eqToHom h.symm ≫ 𝟙 x ≫ eqToHom h = 𝟙 y := by subst h; simp

private lemma eqToHom_conj_comp {C : Type*} [Category* C] {x y z x' y' z' : C}
    (hx : x = x') (hy : y = y') (hz : z = z') (f : x ⟶ y) (g : y ⟶ z) :
    eqToHom hx.symm ≫ (f ≫ g) ≫ eqToHom hz =
      (eqToHom hx.symm ≫ f ≫ eqToHom hy) ≫ (eqToHom hy.symm ≫ g ≫ eqToHom hz) := by
  subst hx hy hz; simp

private lemma eqToHom_inner_conj {C : Type*} [Category* C] {a b b' c c' d : C}
    (p₁ : a = b) (p₂ : b = b') (m : b' ⟶ c') (q₂ : c' = c) (q₁ : c = d) :
    eqToHom p₁ ≫ (eqToHom p₂ ≫ m ≫ eqToHom q₂) ≫ eqToHom q₁ =
      eqToHom (p₁.trans p₂) ≫ m ≫ eqToHom (q₂.trans q₁) := by subst p₁ p₂ q₂ q₁; simp

private lemma functor_map_eqToHom_conj {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {a b c d : C} (p : a = b) (m : b ⟶ c) (q : c = d) :
    F.map (eqToHom p ≫ m ≫ eqToHom q) =
      eqToHom (congrArg F.obj p) ≫ F.map m ≫ eqToHom (congrArg F.obj q) := by subst p q; simp

private lemma natTrans_eqToHom_app_conj {C D : Type*} [Category* C] [Category* D]
    {F₁ F₂ G₁ G₂ : C ⥤ D} (p : F₁ = F₂) (q : G₂ = G₁) (c : C)
    {b₁ b₂ : D} (p' : F₂.obj c = b₁) (m : b₁ ⟶ b₂) (q' : b₂ = G₂.obj c) :
    (eqToHom p).app c ≫ (eqToHom p' ≫ m ≫ eqToHom q') ≫ (eqToHom q).app c =
      eqToHom ((congrArg (fun K ↦ K.obj c) p).trans p') ≫ m ≫
        eqToHom (q'.trans (congrArg (fun K ↦ K.obj c) q)) := by subst p q p' q'; simp

private lemma whiskerLeft_eqToHom_conj {B C D : Type*} [Category* B] [Category* C] [Category* D]
    (F : B ⥤ C) {G₁ G₂ H₁ H₂ : C ⥤ D} (p : G₁ = G₂) (α : G₂ ⟶ H₂) (q : H₂ = H₁) :
    Functor.whiskerLeft F (eqToHom p ≫ α ≫ eqToHom q) =
      eqToHom (congrArg (fun K ↦ F ⋙ K) p) ≫ Functor.whiskerLeft F α ≫
        eqToHom (congrArg (fun K ↦ F ⋙ K) q) := by subst p q; simp

private lemma whiskerRight_eqToHom_conj {B C D : Type*} [Category* B] [Category* C] [Category* D]
    {F₁ F₂ G₁ G₂ : B ⥤ C} (p : F₁ = F₂) (α : F₂ ⟶ G₂) (q : G₂ = G₁) (H : C ⥤ D) :
    Functor.whiskerRight (eqToHom p ≫ α ≫ eqToHom q) H =
      eqToHom (congrArg (fun K ↦ K ⋙ H) p) ≫ Functor.whiskerRight α H ≫
        eqToHom (congrArg (fun K ↦ K ⋙ H) q) := by subst p q; simp

private lemma cat_eqToHom_ofNatTrans_toNatTrans {A B : Cat.{u, u}} {F₁ F₂ G₁ G₂ : A ⟶ B}
    (p : F₁ = F₂) (η : F₂.toFunctor ⟶ G₂.toFunctor) (q : G₂ = G₁) :
    (eqToHom p ≫ Cat.Hom₂.ofNatTrans η ≫ eqToHom q).toNatTrans =
      eqToHom (congrArg Cat.Hom.toFunctor p) ≫ η ≫ eqToHom (congrArg Cat.Hom.toFunctor q) := by
  subst p q; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma cat_eqToHom_whiskerLeft_toNatTrans {A B C : Cat.{u, u}} {H₁ H₂ : A ⟶ C}
    (F : A ⟶ B) {G₁ G₂ : B ⟶ C} (η : G₁.toFunctor ⟶ G₂.toFunctor)
    (p : H₁ = F ≫ G₁) (q : F ≫ G₂ = H₂) :
    (eqToHom p ≫ (F ◁ Cat.Hom₂.ofNatTrans η) ≫ eqToHom q).toNatTrans =
      eqToHom (congrArg Cat.Hom.toFunctor p) ≫ Functor.whiskerLeft F.toFunctor η ≫
        eqToHom (congrArg Cat.Hom.toFunctor q) := by
  subst p q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Cat.whiskerLeft_toNatTrans]

private lemma cat_eqToHom_whiskerRight_toNatTrans {A B C : Cat.{u, u}} {H₁ H₂ : A ⟶ C}
    {F₁ F₂ : A ⟶ B} (η : F₁.toFunctor ⟶ F₂.toFunctor) (G : B ⟶ C)
    (p : H₁ = F₁ ≫ G) (q : F₂ ≫ G = H₂) :
    (eqToHom p ≫ (Cat.Hom₂.ofNatTrans η ▷ G) ≫ eqToHom q).toNatTrans =
      eqToHom (congrArg Cat.Hom.toFunctor p) ≫ Functor.whiskerRight η G.toFunctor ≫
        eqToHom (congrArg Cat.Hom.toFunctor q) := by
  subst p q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Cat.whiskerRight_toNatTrans]

private lemma homMk_conj_eqToHom_eq_of_edge_eq {W : SSet.{u}} {w₀ w₁ : W.HomotopyCategory}
    {x₀ x₁ y₀ y₁ : W _⦋0⦌} (e₁ : W.Edge x₀ x₁) (e₂ : W.Edge y₀ y₁)
    (p₀ : w₀ = HomotopyCategory.mk x₀) (p₁ : HomotopyCategory.mk x₁ = w₁)
    (q₀ : w₀ = HomotopyCategory.mk y₀) (q₁ : HomotopyCategory.mk y₁ = w₁) (h : e₁.edge = e₂.edge) :
    eqToHom p₀ ≫ HomotopyCategory.homMk e₁ ≫ eqToHom p₁ =
      eqToHom q₀ ≫ HomotopyCategory.homMk e₂ ≫ eqToHom q₁ := by
  have hx₀ : x₀ = y₀ := e₁.src_eq.symm.trans ((congrArg (W.δ 1) h).trans e₂.src_eq)
  have hx₁ : x₁ = y₁ := e₁.tgt_eq.symm.trans ((congrArg (W.δ 0) h).trans e₂.tgt_eq)
  subst hx₀ hx₁; obtain rfl : e₁ = e₂ := Edge.ext h; rfl

private noncomputable def sHomHoComp (A B C : SSet.{u}) :=
  (Functor.LaxMonoidal.μ hoFunctor (SimplicialCategory.sHom A B)
      (SimplicialCategory.sHom B C)).toFunctor ⋙
    (hoFunctor.map (SimplicialCategory.sHomComp A B C)).toFunctor

private noncomputable def sHomEdgeLeft {A B C : SSet.{u}} (u : (SimplicialCategory.sHom A B) _⦋0⦌)
    {v₀ v₁ : (SimplicialCategory.sHom B C) _⦋0⦌} (e : (SimplicialCategory.sHom B C).Edge v₀ v₁) :
    (SimplicialCategory.sHom A C).Edge ((SimplicialCategory.sHomComp A B C).app (op ⦋0⦌) (u, v₀))
      ((SimplicialCategory.sHomComp A B C).app (op ⦋0⦌) (u, v₁)) :=
  (Edge.mk (X := SimplicialCategory.sHom A B ⊗ SimplicialCategory.sHom B C) (x₀ := (u, v₀))
    (x₁ := (u, v₁)) ((SimplicialCategory.sHom A B).σ 0 u, e.edge)
    (Prod.ext (Edge.id u).src_eq e.src_eq) (Prod.ext (Edge.id u).tgt_eq e.tgt_eq)).map
      (SimplicialCategory.sHomComp A B C)

private noncomputable def sHomEdgeRight {A B C : SSet.{u}}
    {u₀ u₁ : (SimplicialCategory.sHom A B) _⦋0⦌} (e : (SimplicialCategory.sHom A B).Edge u₀ u₁)
    (v : (SimplicialCategory.sHom B C) _⦋0⦌) :
    (SimplicialCategory.sHom A C).Edge ((SimplicialCategory.sHomComp A B C).app (op ⦋0⦌) (u₀, v))
      ((SimplicialCategory.sHomComp A B C).app (op ⦋0⦌) (u₁, v)) :=
  (Edge.mk (X := SimplicialCategory.sHom A B ⊗ SimplicialCategory.sHom B C) (x₀ := (u₀, v))
    (x₁ := (u₁, v)) (e.edge, (SimplicialCategory.sHom B C).σ 0 v)
    (Prod.ext e.src_eq (Edge.id v).src_eq) (Prod.ext e.tgt_eq (Edge.id v).tgt_eq)).map
      (SimplicialCategory.sHomComp A B C)

private lemma sHomComp_hoFunctor_map_id_conj {A B C : SSet.{u}}
    (u : (SimplicialCategory.sHom A B) _⦋0⦌)
    {w₀ w₁ : (SimplicialCategory.sHom B C).HomotopyCategory}
    {v₀ v₁ : (SimplicialCategory.sHom B C) _⦋0⦌} (p₀ : w₀ = HomotopyCategory.mk v₀)
    (e : (SimplicialCategory.sHom B C).Edge v₀ v₁) (p₁ : HomotopyCategory.mk v₁ = w₁) :
    (sHomHoComp A B C).map (Prod.mkHom (𝟙 (HomotopyCategory.mk u))
        (eqToHom p₀ ≫ HomotopyCategory.homMk e ≫ eqToHom p₁)) =
      eqToHom (congrArg (fun w ↦ (sHomHoComp A B C).obj (HomotopyCategory.mk u, w)) p₀) ≫
        HomotopyCategory.homMk (sHomEdgeLeft u e) ≫
        eqToHom (congrArg (fun w ↦ (sHomHoComp A B C).obj (HomotopyCategory.mk u, w)) p₁) := by
  subst p₀ p₁; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

private lemma sHomComp_hoFunctor_map_conj_id {A B C : SSet.{u}}
    {w₀ w₁ : (SimplicialCategory.sHom A B).HomotopyCategory}
    {u₀ u₁ : (SimplicialCategory.sHom A B) _⦋0⦌} (p₀ : w₀ = HomotopyCategory.mk u₀)
    (e : (SimplicialCategory.sHom A B).Edge u₀ u₁) (p₁ : HomotopyCategory.mk u₁ = w₁)
    (v : (SimplicialCategory.sHom B C) _⦋0⦌) :
    (sHomHoComp A B C).map (Prod.mkHom (eqToHom p₀ ≫ HomotopyCategory.homMk e ≫ eqToHom p₁)
        (𝟙 (HomotopyCategory.mk v))) =
      eqToHom (congrArg (fun w ↦ (sHomHoComp A B C).obj (w, HomotopyCategory.mk v)) p₀) ≫
        HomotopyCategory.homMk (sHomEdgeRight e v) ≫
        eqToHom (congrArg (fun w ↦ (sHomHoComp A B C).obj (w, HomotopyCategory.mk v)) p₁) := by
  subst p₀ p₁; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

private lemma qcat_eqToHom_whiskerLeft_base {X Y Z : QCat.{u}} {h₁ h₂ : X ⟶ Z}
    (f : X ⟶ Y) {g g' : Y ⟶ Z} (η : g ⟶ g') (p₁ : h₁ = f ≫ g) (p₂ : f ≫ g' = h₂) :
    (eqToHom p₁ ≫ (f ◁ η) ≫ eqToHom p₂).base =
      eqToHom ((congrArg CatEnrichedOrdinary.homEquiv p₁).trans
          (CatEnrichedOrdinary.homEquiv_comp f g)) ≫
        (eComp Cat X Y Z).toFunctor.map (Prod.mkHom (𝟙 (CatEnrichedOrdinary.homEquiv f)) η.base) ≫
        eqToHom ((CatEnrichedOrdinary.homEquiv_comp f g').symm.trans
          (congrArg CatEnrichedOrdinary.homEquiv p₂)) := by
  subst p₁ p₂; change 𝟙 _ ≫ (eqToHom _ ≫ _ ≫ eqToHom _) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]; rfl

private lemma qcat_eqToHom_whiskerRight_base {X Y Z : QCat.{u}} {h₁ h₂ : X ⟶ Z}
    {f f' : X ⟶ Y} (η : f ⟶ f') (g : Y ⟶ Z) (p₁ : h₁ = f ≫ g) (p₂ : f' ≫ g = h₂) :
    (eqToHom p₁ ≫ (η ▷ g) ≫ eqToHom p₂).base =
      eqToHom ((congrArg CatEnrichedOrdinary.homEquiv p₁).trans
          (CatEnrichedOrdinary.homEquiv_comp f g)) ≫
        (eComp Cat X Y Z).toFunctor.map (Prod.mkHom η.base (𝟙 (CatEnrichedOrdinary.homEquiv g))) ≫
        eqToHom ((CatEnrichedOrdinary.homEquiv_comp f' g).symm.trans
          (congrArg CatEnrichedOrdinary.homEquiv p₂)) := by
  subst p₁ p₂; change 𝟙 _ ≫ (eqToHom _ ≫ _ ≫ eqToHom _) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]; rfl
end Helpers

/-! ### Induced nerve `2`-morphisms -/

section NerveTwoMorphism
variable {B C D : Type u} [Category.{u} B] [Category.{u} C] [Category.{u} D]
namespace CategoryTheory.NatTrans
/-- A natural transformation `α : F ⟶ G` between functors `F G : C ⥤ D` induces a `2`-morphism in
`SSet.QCat` between `nerveMap F` and `nerveMap G`, given by the image of `nerve.edgeMk α` along
`TauCeti.nerveFunctorCategoryToIhom C D` transported across vertex identifications. -/
noncomputable def nerveMap {F G : C ⥤ D} (α : F ⟶ G) :
    (ObjectProperty.homMk (CategoryTheory.nerveMap F) :
      (⟨nerve C, inferInstance⟩ : QCat.{u}) ⟶ ⟨nerve D, inferInstance⟩) ⟶
      ObjectProperty.homMk (CategoryTheory.nerveMap G) :=
  .mk <| eqToHom (congrArg HomotopyCategory.mk
      (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm F)).symm ≫
    HomotopyCategory.homMk ((nerve.edgeMk α).map (TauCeti.nerveFunctorCategoryToIhom C D)) ≫
    eqToHom (congrArg HomotopyCategory.mk
      (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm G))

lemma nerveMap_def {F G : C ⥤ D} (α : F ⟶ G) :
    NatTrans.nerveMap α = .mk (eqToHom (congrArg HomotopyCategory.mk
        (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm F)).symm ≫
      HomotopyCategory.homMk ((nerve.edgeMk α).map (TauCeti.nerveFunctorCategoryToIhom C D)) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm G))) := (rfl)

@[simp, grind =] lemma nerveMap_base {F G : C ⥤ D} (α : F ⟶ G) :
    (NatTrans.nerveMap α).base = eqToHom (congrArg HomotopyCategory.mk
        (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm F)).symm ≫
      HomotopyCategory.homMk ((nerve.edgeMk α).map (TauCeti.nerveFunctorCategoryToIhom C D)) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm G)) := (rfl)

@[simp, grind =] lemma nerveMap_id (F : C ⥤ D) : NatTrans.nerveMap (𝟙 F) = 𝟙 _ := by
  apply CatEnrichedOrdinary.Hom.ext
  let xF : (nerve (C ⥤ D)) _⦋0⦌ := nerveEquiv.symm F
  have hid :=
    (congrArg (fun e ↦ HomotopyCategory.homMk (e.map (TauCeti.nerveFunctorCategoryToIhom C D)))
      (nerve.edgeMk_id F)).trans ((congrArg HomotopyCategory.homMk
        (Edge.map_id xF (TauCeti.nerveFunctorCategoryToIhom C D))).trans
        (HomotopyCategory.homMk_id _))
  let hF := congrArg HomotopyCategory.mk (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm F)
  exact (congrArg (fun m ↦ eqToHom hF.symm ≫ m ≫ eqToHom hF) hid).trans (eqToHom_conj_id hF)

@[simp, grind =] lemma nerveMap_vcomp {F G H : C ⥤ D} (α : F ⟶ G) (β : G ⟶ H) :
    NatTrans.nerveMap (α ≫ β) = NatTrans.nerveMap α ≫ NatTrans.nerveMap β := by
  apply CatEnrichedOrdinary.Hom.ext
  obtain ⟨h⟩ := (nerve.nonempty_compStruct_iff α β (α ≫ β)).2 rfl
  have hcomp := (HomotopyCategory.homMk_comp_homMk
    (h.map (TauCeti.nerveFunctorCategoryToIhom C D))).symm
  let hF := congrArg HomotopyCategory.mk (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm F)
  let hG := congrArg HomotopyCategory.mk (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm G)
  let hH := congrArg HomotopyCategory.mk (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm H)
  exact (congrArg (fun m ↦ eqToHom hF.symm ≫ m ≫ eqToHom hH) hcomp).trans
    (eqToHom_conj_comp hF hG hH _ _)

@[simp, grind =] lemma nerveMap_eqToHom {F G : C ⥤ D} (h : F = G) : NatTrans.nerveMap (eqToHom h) =
      eqToHom (ObjectProperty.hom_ext _ (congrArg CategoryTheory.nerveMap h)) := by subst h; simp

/-- The forward `2`-morphism of `CategoryTheory.Iso.nerveMap α` is `NatTrans.nerveMap α.hom`. -/
lemma _root_.CategoryTheory.Iso.nerveMap_hom {F G : C ⥤ D} (α : F ≅ G) :
    α.nerveMap.hom = NatTrans.nerveMap α.hom :=
  CatEnrichedOrdinary.Hom.ext _ _ (Iso.nerveMap_hom_base α)

/-- The inverse `2`-morphism of `CategoryTheory.Iso.nerveMap α` is `NatTrans.nerveMap α.inv`. -/
lemma _root_.CategoryTheory.Iso.nerveMap_inv {F G : C ⥤ D} (α : F ≅ G) :
    α.nerveMap.inv = NatTrans.nerveMap α.inv :=
  CatEnrichedOrdinary.Hom.ext _ _ (Iso.nerveMap_inv_base α)

/-- An invertible natural transformation induces an invertible `2`-morphism in `SSet.QCat`. -/
instance instIsIsoNerveMap {F G : C ⥤ D} (α : F ⟶ G) [IsIso α] : IsIso (NatTrans.nerveMap α) := by
  have h : (asIso α).nerveMap.hom = NatTrans.nerveMap α := CategoryTheory.Iso.nerveMap_hom (asIso α)
  exact h ▸ inferInstance

/-- Left whiskering of `α : G ⟶ G'` by `F : B ⥤ C` maps to left whiskering in `SSet.QCat`. -/
lemma nerveMap_whiskerLeft (F : B ⥤ C) {G G' : C ⥤ D} (α : G ⟶ G') :
    NatTrans.nerveMap (Functor.whiskerLeft F α) =
      eqToHom (ObjectProperty.hom_ext _ (nerveFunctor.map_comp F.toCatHom G.toCatHom)) ≫
        (ObjectProperty.homMk (CategoryTheory.nerveMap F) ◁ NatTrans.nerveMap α) ≫
        eqToHom (ObjectProperty.hom_ext _ (nerveFunctor.map_comp F.toCatHom G'.toCatHom)).symm := by
  apply CatEnrichedOrdinary.Hom.ext
  let uF := (SimplicialCategory.sHom (nerve B) (nerve C)).unitHomEquiv
    (Functor.natTransEquiv.symm (CategoryTheory.nerveMap F))
  let eα := (nerve.edgeMk α).map (TauCeti.nerveFunctorCategoryToIhom C D)
  have hrhs := qcat_eqToHom_whiskerLeft_base (ObjectProperty.homMk (CategoryTheory.nerveMap F) :
      (⟨nerve B, inferInstance⟩ : QCat.{u}) ⟶ ⟨nerve C, inferInstance⟩) (NatTrans.nerveMap α)
    (ObjectProperty.hom_ext _ (nerveFunctor.map_comp F.toCatHom G.toCatHom))
    (ObjectProperty.hom_ext _ (nerveFunctor.map_comp F.toCatHom G'.toCatHom)).symm
  have hmap := sHomComp_hoFunctor_map_id_conj (A := nerve B) (B := nerve C) (C := nerve D) uF
    (congrArg HomotopyCategory.mk (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm G)).symm
    eα (congrArg HomotopyCategory.mk (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm G'))
  refine Eq.trans ?_ (hrhs.trans ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _) hmap).trans
    (eqToHom_inner_conj _ _ _ _ _))).symm
  refine homMk_conj_eqToHom_eq_of_edge_eq _ _ _ _ _ _ ?_
  have hmk₁ : (nerve.edgeMk (Functor.whiskerLeft F α)).edge =
      (nerve.edgeMk α).edge ⋙ compLeftFunctor (C := D) F :=
    ComposableArrows.ext₁ rfl rfl (eq_id_comp_id _)
  refine Functor.functorHom_ext fun n φ ↦ ConcreteCategory.hom_ext _ _ fun (b : (nerve B).obj n) ↦
    ((congrArg (fun Φ ↦ (((TauCeti.nerveFunctorCategoryToIhom B D).app (op ⦋1⦌) Φ).app n φ) b)
      hmk₁).trans (nerveFunctorCategoryToIhom_app_app _ φ b)).trans
      (Eq.trans ?_ (nerveFunctorCategoryToIhom_app_app (nerve.edgeMk α).edge φ (b ⋙ F)).symm)
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ eq_id_comp_id _)

/-- Right whiskering of `α : F ⟶ F'` by `G : C ⥤ D` maps to right whiskering in `SSet.QCat`. -/
lemma nerveMap_whiskerRight {F F' : B ⥤ C} (α : F ⟶ F') (G : C ⥤ D) :
    NatTrans.nerveMap (Functor.whiskerRight α G) =
      eqToHom (ObjectProperty.hom_ext _ (nerveFunctor.map_comp F.toCatHom G.toCatHom)) ≫
        (NatTrans.nerveMap α ▷ ObjectProperty.homMk (CategoryTheory.nerveMap G)) ≫
        eqToHom (ObjectProperty.hom_ext _ (nerveFunctor.map_comp F'.toCatHom G.toCatHom)).symm := by
  apply CatEnrichedOrdinary.Hom.ext
  let vG := (SimplicialCategory.sHom (nerve C) (nerve D)).unitHomEquiv
    (Functor.natTransEquiv.symm (CategoryTheory.nerveMap G))
  let eα := (nerve.edgeMk α).map (TauCeti.nerveFunctorCategoryToIhom B C)
  have hrhs := qcat_eqToHom_whiskerRight_base (NatTrans.nerveMap α)
    (ObjectProperty.homMk (CategoryTheory.nerveMap G) :
      (⟨nerve C, inferInstance⟩ : QCat.{u}) ⟶ ⟨nerve D, inferInstance⟩)
    (ObjectProperty.hom_ext _ (nerveFunctor.map_comp F.toCatHom G.toCatHom))
    (ObjectProperty.hom_ext _ (nerveFunctor.map_comp F'.toCatHom G.toCatHom)).symm
  have hmap := sHomComp_hoFunctor_map_conj_id (A := nerve B) (B := nerve C) (C := nerve D)
    (congrArg HomotopyCategory.mk (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm F)).symm
    eα (congrArg HomotopyCategory.mk (TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm F')) vG
  refine Eq.trans ?_ (hrhs.trans ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _) hmap).trans
    (eqToHom_inner_conj _ _ _ _ _))).symm
  refine homMk_conj_eqToHom_eq_of_edge_eq _ _ _ _ _ _ ?_
  have hmk₁ : (nerve.edgeMk (Functor.whiskerRight α G)).edge =
      (nerve.edgeMk α).edge ⋙ compRightFunctor (A := B) G :=
    ComposableArrows.ext₁ rfl rfl (eq_id_comp_id _)
  refine Functor.functorHom_ext fun n φ ↦ ConcreteCategory.hom_ext _ _ fun (b : (nerve B).obj n) ↦
    ((congrArg (fun Φ ↦ (((TauCeti.nerveFunctorCategoryToIhom B D).app (op ⦋1⦌) Φ).app n φ) b)
      hmk₁).trans (nerveFunctorCategoryToIhom_app_app _ φ b)).trans
      (Eq.trans ?_ (congrArg (fun K ↦ K ⋙ G)
        (nerveFunctorCategoryToIhom_app_app (nerve.edgeMk α).edge φ b)).symm)
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ _ ↦ (G.map_comp _ _).symm.trans (eq_id_comp_id _))
end CategoryTheory.NatTrans
end NerveTwoMorphism

/-! ### Strict `2`-functors between `Cat` and `SSet.QCat` -/

namespace SSet.QCat
/-- The nerve strict `2`-functor `Cat ⟶ QCat`, sending `C` to `nerve C`, `F` to `nerveMap F`, and
`α` to `NatTrans.nerveMap α`. -/
@[expose] noncomputable def nerveStrictPseudofunctor : StrictPseudofunctor Cat.{u, u} QCat.{u} :=
  StrictPseudofunctor.mk''
    { obj C := ⟨nerve C, inferInstance⟩
      map F := ObjectProperty.homMk (CategoryTheory.nerveMap F.toFunctor)
      map₂ α := NatTrans.nerveMap α.toNatTrans
      map₂_id F := NatTrans.nerveMap_id F.toFunctor
      map₂_comp α β := NatTrans.nerveMap_vcomp α.toNatTrans β.toNatTrans
      map_id C := ObjectProperty.hom_ext _ (nerveFunctor.map_id C)
      map_comp F G := ObjectProperty.hom_ext _ (nerveFunctor.map_comp F G)
      map₂_whisker_left F _ _ η := NatTrans.nerveMap_whiskerLeft F.toFunctor η.toNatTrans
      map₂_whisker_right η H := NatTrans.nerveMap_whiskerRight η.toNatTrans H.toFunctor }

@[simp, grind =] lemma nerveStrictPseudofunctor_obj (C : Cat.{u, u}) :
    nerveStrictPseudofunctor.obj C = ⟨nerve C, inferInstance⟩ := (rfl)

@[simp, grind =] lemma nerveStrictPseudofunctor_map {C D : Cat.{u, u}} (F : C ⟶ D) :
    nerveStrictPseudofunctor.map F = ObjectProperty.homMk (CategoryTheory.nerveMap F.toFunctor) :=
  (rfl)

@[simp, grind =] lemma nerveStrictPseudofunctor_map₂ {C D : Cat.{u, u}} {F G : C ⟶ D} (α : F ⟶ G) :
    nerveStrictPseudofunctor.map₂ α = NatTrans.nerveMap α.toNatTrans := (rfl)

private lemma sHomComp_ihomHoFunctor_obj {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (ihomHoFunctor A C).obj (HomotopyCategory.mk ((SimplicialCategory.sHomComp A B C).app (op ⦋0⦌)
      ((SimplicialCategory.sHom A B).unitHomEquiv (Functor.natTransEquiv.symm f),
       (SimplicialCategory.sHom B C).unitHomEquiv (Functor.natTransEquiv.symm g)))) =
      mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  (congrArg (fun z ↦ (ihomHoFunctor A C).obj (HomotopyCategory.mk z))
    (Functor.functorHom_ext (F := A) (G := C) fun _ _ ↦ rfl)).trans
    ((ihomHoFunctor_obj_mk (Functor.natTransEquiv.symm (f ≫ g))).trans
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)))

private lemma ihomHoFunctor_whiskerLeft_sset {A B C : SSet.{u}} (f : A ⟶ B) :
    Prod.sectR (HomotopyCategory.mk
        ((SimplicialCategory.sHom A B).unitHomEquiv (Functor.natTransEquiv.symm f)))
      (SimplicialCategory.sHom B C).HomotopyCategory ⋙ sHomHoComp A B C ⋙ ihomHoFunctor A C =
    ihomHoFunctor B C ⋙ compLeftFunctor (mapHomotopyCategory f) := by
  let uF := (SimplicialCategory.sHom A B).unitHomEquiv (Functor.natTransEquiv.symm f)
  have hobj (v : (SimplicialCategory.sHom B C) _⦋0⦌) : (ihomHoFunctor A C).obj
      (HomotopyCategory.mk ((SimplicialCategory.sHomComp A B C).app (op ⦋0⦌) (uF, v))) =
      mapHomotopyCategory f ⋙ (ihomHoFunctor B C).obj (HomotopyCategory.mk v) := by
    let v' : ((ihom B).obj C) _⦋0⦌ := v
    let ψ : B ⟶ C := Functor.natTransEquiv (((ihom B).obj C).unitHomEquiv.symm v')
    have hv := ((congrArg ((ihom B).obj C).unitHomEquiv
      (Equiv.symm_apply_apply Functor.natTransEquiv _)).trans
      (Equiv.apply_symm_apply ((ihom B).obj C).unitHomEquiv v')).symm
    exact (congrArg (fun z ↦ (ihomHoFunctor A C).obj
      (HomotopyCategory.mk ((SimplicialCategory.sHomComp A B C).app (op ⦋0⦌) (uF, z)))) hv).trans
      ((sHomComp_ihomHoFunctor_obj f ψ).trans (congrArg (fun G ↦ mapHomotopyCategory f ⋙ G)
        ((ihomHoFunctor_obj_mk (Functor.natTransEquiv.symm ψ)).symm.trans
          (congrArg (fun z ↦ (ihomHoFunctor B C).obj (HomotopyCategory.mk z)) hv.symm))))
  refine Truncated.HomotopyCategory.functor_ext hobj (fun v₁ v₂ e ↦ ?_)
  ext a; obtain ⟨x, rfl⟩ := a.mk_surjective
  let e' : (SimplicialCategory.sHom B C).Edge v₁ v₂ := Edge.ofTruncated e
  let e'' : ((ihom B).obj C).Edge v₁ v₂ := Edge.ofTruncated e
  let eComp : ((ihom A).obj C).Edge _ _ := sHomEdgeLeft uF e'
  refine (ihomHoFunctor_map_homMk_app eComp x).trans
    (Eq.trans ?_ ((congrArg (fun m ↦ (eqToHom (hobj v₁)).app (HomotopyCategory.mk x) ≫ m ≫
        (eqToHom (hobj v₂).symm).app (HomotopyCategory.mk x))
      (ihomHoFunctor_map_homMk_app e'' (f.app (op ⦋0⦌) x))).trans
      (natTrans_eqToHom_app_conj (hobj v₁) (hobj v₂).symm (HomotopyCategory.mk x) _ _ _)).symm)
  refine homMk_conj_eqToHom_eq_of_edge_eq _ _ _ _ _ _ ?_
  dsimp [FunctorToTypes.adj, FunctorToTypes.functorHomEquiv, eComp, sHomEdgeLeft, e'', e', uF]
  exact congrArg (fun s ↦ (e.edge.app (op ⦋1⦌) (𝟙 (op ⦋1⦌))) s)
    (f.naturality_apply (SimplexCategory.σ 0).op x)

private lemma ihomHoFunctor_whiskerRight_sset {A B C : SSet.{u}} (g : B ⟶ C) :
    Prod.sectL (SimplicialCategory.sHom A B).HomotopyCategory (HomotopyCategory.mk
          ((SimplicialCategory.sHom B C).unitHomEquiv (Functor.natTransEquiv.symm g))) ⋙
      sHomHoComp A B C ⋙ ihomHoFunctor A C =
    ihomHoFunctor A B ⋙ compRightFunctor (mapHomotopyCategory g) := by
  let vG := (SimplicialCategory.sHom B C).unitHomEquiv (Functor.natTransEquiv.symm g)
  have hobj (u : (SimplicialCategory.sHom A B) _⦋0⦌) : (ihomHoFunctor A C).obj
      (HomotopyCategory.mk ((SimplicialCategory.sHomComp A B C).app (op ⦋0⦌) (u, vG))) =
      (ihomHoFunctor A B).obj (HomotopyCategory.mk u) ⋙ mapHomotopyCategory g := by
    let u' : ((ihom A).obj B) _⦋0⦌ := u
    let φ : A ⟶ B := Functor.natTransEquiv (((ihom A).obj B).unitHomEquiv.symm u')
    have hu := ((congrArg ((ihom A).obj B).unitHomEquiv
      (Equiv.symm_apply_apply Functor.natTransEquiv _)).trans
      (Equiv.apply_symm_apply ((ihom A).obj B).unitHomEquiv u')).symm
    exact (congrArg (fun z ↦ (ihomHoFunctor A C).obj
      (HomotopyCategory.mk ((SimplicialCategory.sHomComp A B C).app (op ⦋0⦌) (z, vG)))) hu).trans
      ((sHomComp_ihomHoFunctor_obj φ g).trans (congrArg (fun F ↦ F ⋙ mapHomotopyCategory g)
        ((ihomHoFunctor_obj_mk (Functor.natTransEquiv.symm φ)).symm.trans
          (congrArg (fun z ↦ (ihomHoFunctor A B).obj (HomotopyCategory.mk z)) hu.symm))))
  refine Truncated.HomotopyCategory.functor_ext hobj (fun u₁ u₂ e ↦ ?_)
  ext a; obtain ⟨x, rfl⟩ := a.mk_surjective
  let e' : (SimplicialCategory.sHom A B).Edge u₁ u₂ := Edge.ofTruncated e
  let e'' : ((ihom A).obj B).Edge u₁ u₂ := Edge.ofTruncated e
  let eComp : ((ihom A).obj C).Edge _ _ := sHomEdgeRight e' vG
  have hmapR := (congrArg (mapHomotopyCategory g).map (ihomHoFunctor_map_homMk_app e'' x)).trans
    (functor_map_eqToHom_conj (mapHomotopyCategory g) _ _ _)
  refine (ihomHoFunctor_map_homMk_app eComp x).trans
    (Eq.trans ?_ ((congrArg (fun m ↦ (eqToHom (hobj u₁)).app (HomotopyCategory.mk x) ≫ m ≫
      (eqToHom (hobj u₂).symm).app (HomotopyCategory.mk x)) hmapR).trans
      (natTrans_eqToHom_app_conj (hobj u₁) (hobj u₂).symm (HomotopyCategory.mk x) _ _ _)).symm)
  exact homMk_conj_eqToHom_eq_of_edge_eq _ _ _ _ _ _ rfl

/-- A `2`-morphism `β : f ⟶ g` in `SSet.QCat` induces a natural transformation
`mapHomotopyCategory f.hom ⟶ mapHomotopyCategory g.hom` via `homotopyCategoryFunctor`. -/
noncomputable def mapHomotopyCategoryNatTrans {X Y : QCat.{u}} {f g : X ⟶ Y} (β : f ⟶ g) :
    mapHomotopyCategory f.hom ⟶ mapHomotopyCategory g.hom :=
  eqToHom (homotopyCategoryFunctor_obj f).symm ≫ (homotopyCategoryFunctor X Y).map β ≫
    eqToHom (homotopyCategoryFunctor_obj g)

private lemma ihomHoFunctor_map_base {X Y : QCat.{u}} {f g : X ⟶ Y} (η : f ⟶ g) :
    (ihomHoFunctor X.obj Y.obj).map η.base =
      eqToHom (homotopyCategoryFunctor_obj_eq_ihomHoFunctor_obj f).symm ≫
        (homotopyCategoryFunctor X Y).map η ≫
        eqToHom (homotopyCategoryFunctor_obj_eq_ihomHoFunctor_obj g) := by
  rw [homotopyCategoryFunctor_map]; simp

lemma mapHomotopyCategoryNatTrans_def {X Y : QCat.{u}} {f g : X ⟶ Y} (β : f ⟶ g) :
    mapHomotopyCategoryNatTrans β =
      eqToHom (homotopyCategoryFunctor_obj f).symm ≫ (homotopyCategoryFunctor X Y).map β ≫
        eqToHom (homotopyCategoryFunctor_obj g) := (rfl)

@[simp, grind =] lemma mapHomotopyCategoryNatTrans_id {X Y : QCat.{u}} (f : X ⟶ Y) :
    mapHomotopyCategoryNatTrans (𝟙 f) = 𝟙 (mapHomotopyCategory f.hom) :=
  (congrArg (fun m ↦ eqToHom (homotopyCategoryFunctor_obj f).symm ≫ m ≫
      eqToHom (homotopyCategoryFunctor_obj f)) ((homotopyCategoryFunctor X Y).map_id f)).trans
    (eqToHom_conj_id (homotopyCategoryFunctor_obj f))

@[simp, grind =]
lemma mapHomotopyCategoryNatTrans_comp {X Y : QCat.{u}} {f g h : X ⟶ Y} (α : f ⟶ g) (β : g ⟶ h) :
    mapHomotopyCategoryNatTrans (α ≫ β) =
      mapHomotopyCategoryNatTrans α ≫ mapHomotopyCategoryNatTrans β :=
  (congrArg (fun m ↦ eqToHom (homotopyCategoryFunctor_obj f).symm ≫ m ≫
      eqToHom (homotopyCategoryFunctor_obj h)) ((homotopyCategoryFunctor X Y).map_comp α β)).trans
    (eqToHom_conj_comp (homotopyCategoryFunctor_obj f) (homotopyCategoryFunctor_obj g)
      (homotopyCategoryFunctor_obj h) _ _)

/-- Left whiskering in `SSet.QCat` maps to left whiskering of natural transformations. -/
lemma mapHomotopyCategoryNatTrans_whiskerLeft {X Y Z : QCat.{u}}
    (f : X ⟶ Y) {g g' : Y ⟶ Z} (η : g ⟶ g') :
    mapHomotopyCategoryNatTrans (f ◁ η) =
      eqToHom (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f.hom g.hom)) ≫
        Functor.whiskerLeft (mapHomotopyCategory f.hom) (mapHomotopyCategoryNatTrans η) ≫
        eqToHom (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f.hom g'.hom)).symm := by
  have h : (ihomHoFunctor X.obj Z.obj).map ((eComp Cat X Y Z).toFunctor.map
      (Prod.mkHom (𝟙 (CatEnrichedOrdinary.homEquiv f)) η.base)) =
      eqToHom _ ≫ Functor.whiskerLeft (mapHomotopyCategory f.hom)
        ((ihomHoFunctor Y.obj Z.obj).map η.base) ≫ eqToHom _ :=
    Functor.congr_hom (ihomHoFunctor_whiskerLeft_sset (C := Z.obj) f.hom) η.base
  have hL := (homotopyCategoryFunctor_map (f ◁ η)).trans
    ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _)
      (functor_map_eqToHom_conj (ihomHoFunctor X.obj Z.obj) (CatEnrichedOrdinary.homEquiv_comp f g)
        ((eComp Cat X Y Z).toFunctor.map (Prod.mkHom (𝟙 (CatEnrichedOrdinary.homEquiv f)) η.base))
        (CatEnrichedOrdinary.homEquiv_comp f g').symm)).trans (eqToHom_inner_conj _ _ _ _ _))
  have hstep := h.trans ((congrArg
    (fun m ↦ eqToHom _ ≫ Functor.whiskerLeft (mapHomotopyCategory f.hom) m ≫ eqToHom _)
      (ihomHoFunctor_map_base η)).trans
    ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _)
      (whiskerLeft_eqToHom_conj (mapHomotopyCategory f.hom) _ _ _)).trans
      (eqToHom_inner_conj _ _ _ _ _)))
  refine ((congrArg (fun m ↦ eqToHom (homotopyCategoryFunctor_obj (f ≫ g)).symm ≫ m ≫
      eqToHom (homotopyCategoryFunctor_obj (f ≫ g')))
    (hL.trans ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _) hstep).trans
      (eqToHom_inner_conj _ _ _ _ _)))).trans (eqToHom_inner_conj _ _ _ _ _)).trans ?_
  exact ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _)
    (whiskerLeft_eqToHom_conj (mapHomotopyCategory f.hom) _ _ _)).trans
    (eqToHom_inner_conj _ _ _ _ _)).symm

/-- Right whiskering in `SSet.QCat` maps to right whiskering of natural transformations. -/
lemma mapHomotopyCategoryNatTrans_whiskerRight {X Y Z : QCat.{u}}
    {f f' : X ⟶ Y} (η : f ⟶ f') (g : Y ⟶ Z) :
    mapHomotopyCategoryNatTrans (η ▷ g) =
      eqToHom (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f.hom g.hom)) ≫
        Functor.whiskerRight (mapHomotopyCategoryNatTrans η) (mapHomotopyCategory g.hom) ≫
        eqToHom (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f'.hom g.hom)).symm := by
  have h : (ihomHoFunctor X.obj Z.obj).map ((eComp Cat X Y Z).toFunctor.map
      (Prod.mkHom η.base (𝟙 (CatEnrichedOrdinary.homEquiv g)))) =
      eqToHom _ ≫ Functor.whiskerRight ((ihomHoFunctor X.obj Y.obj).map η.base)
        (mapHomotopyCategory g.hom) ≫ eqToHom _ :=
    Functor.congr_hom (ihomHoFunctor_whiskerRight_sset (A := X.obj) g.hom) η.base
  have hR := (homotopyCategoryFunctor_map (η ▷ g)).trans
    ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _)
      (functor_map_eqToHom_conj (ihomHoFunctor X.obj Z.obj) (CatEnrichedOrdinary.homEquiv_comp f g)
        ((eComp Cat X Y Z).toFunctor.map (Prod.mkHom η.base (𝟙 (CatEnrichedOrdinary.homEquiv g))))
        (CatEnrichedOrdinary.homEquiv_comp f' g).symm)).trans (eqToHom_inner_conj _ _ _ _ _))
  have hstep := h.trans ((congrArg
    (fun m ↦ eqToHom _ ≫ Functor.whiskerRight m (mapHomotopyCategory g.hom) ≫ eqToHom _)
      (ihomHoFunctor_map_base η)).trans
    ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _)
      (whiskerRight_eqToHom_conj _ _ _ (mapHomotopyCategory g.hom))).trans
      (eqToHom_inner_conj _ _ _ _ _)))
  refine ((congrArg (fun m ↦ eqToHom (homotopyCategoryFunctor_obj (f ≫ g)).symm ≫ m ≫
      eqToHom (homotopyCategoryFunctor_obj (f' ≫ g)))
    (hR.trans ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _) hstep).trans
      (eqToHom_inner_conj _ _ _ _ _)))).trans (eqToHom_inner_conj _ _ _ _ _)).trans ?_
  exact ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _)
    (whiskerRight_eqToHom_conj _ _ _ (mapHomotopyCategory g.hom))).trans
    (eqToHom_inner_conj _ _ _ _ _)).symm

/-- Left whiskering in `SSet.QCat` maps under `Cat.Hom₂.ofNatTrans ∘ mapHomotopyCategoryNatTrans`
to left whiskering in `Cat`, up to the functoriality `eqToHom` of `hoFunctor`. -/
lemma ofNatTrans_mapHomotopyCategoryNatTrans_whiskerLeft {X Y Z : QCat.{u}}
    (f : X ⟶ Y) {g g' : Y ⟶ Z} (η : g ⟶ g') :
    Cat.Hom₂.ofNatTrans (mapHomotopyCategoryNatTrans (f ◁ η)) =
      eqToHom (hoFunctor.map_comp f.hom g.hom) ≫
        (hoFunctor.map f.hom ◁ Cat.Hom₂.ofNatTrans (mapHomotopyCategoryNatTrans η)) ≫
        eqToHom (hoFunctor.map_comp f.hom g'.hom).symm := by
  have hp : (hoFunctor.map (f ≫ g).hom : hoFunctor.obj X.obj ⟶ hoFunctor.obj Z.obj) =
      (hoFunctor.map f.hom : hoFunctor.obj X.obj ⟶ hoFunctor.obj Y.obj) ≫ hoFunctor.map g.hom :=
    hoFunctor.map_comp f.hom g.hom
  have hq : ((hoFunctor.map f.hom : hoFunctor.obj X.obj ⟶ hoFunctor.obj Y.obj) ≫
      hoFunctor.map g'.hom) = hoFunctor.map (f ≫ g').hom := (hoFunctor.map_comp f.hom g'.hom).symm
  exact Cat.Hom₂.ext ((mapHomotopyCategoryNatTrans_whiskerLeft f η).trans
    (cat_eqToHom_whiskerLeft_toNatTrans (A := hoFunctor.obj X.obj) (B := hoFunctor.obj Y.obj)
      (C := hoFunctor.obj Z.obj) (H₁ := hoFunctor.map (f ≫ g).hom)
      (H₂ := hoFunctor.map (f ≫ g').hom) (G₁ := hoFunctor.map g.hom) (G₂ := hoFunctor.map g'.hom)
      (hoFunctor.map f.hom) (mapHomotopyCategoryNatTrans η) hp hq).symm)

/-- Right whiskering in `SSet.QCat` maps under `Cat.Hom₂.ofNatTrans ∘ mapHomotopyCategoryNatTrans`
to right whiskering in `Cat`, up to the functoriality `eqToHom` of `hoFunctor`. -/
lemma ofNatTrans_mapHomotopyCategoryNatTrans_whiskerRight {X Y Z : QCat.{u}}
    {f f' : X ⟶ Y} (η : f ⟶ f') (g : Y ⟶ Z) :
    Cat.Hom₂.ofNatTrans (mapHomotopyCategoryNatTrans (η ▷ g)) =
      eqToHom (hoFunctor.map_comp f.hom g.hom) ≫
        (Cat.Hom₂.ofNatTrans (mapHomotopyCategoryNatTrans η) ▷ hoFunctor.map g.hom) ≫
        eqToHom (hoFunctor.map_comp f'.hom g.hom).symm := by
  have hp : (hoFunctor.map (f ≫ g).hom : hoFunctor.obj X.obj ⟶ hoFunctor.obj Z.obj) =
      (hoFunctor.map f.hom : hoFunctor.obj X.obj ⟶ hoFunctor.obj Y.obj) ≫ hoFunctor.map g.hom :=
    hoFunctor.map_comp f.hom g.hom
  have hq : ((hoFunctor.map f'.hom : hoFunctor.obj X.obj ⟶ hoFunctor.obj Y.obj) ≫
      hoFunctor.map g.hom) = hoFunctor.map (f' ≫ g).hom := (hoFunctor.map_comp f'.hom g.hom).symm
  exact Cat.Hom₂.ext ((mapHomotopyCategoryNatTrans_whiskerRight η g).trans
    (cat_eqToHom_whiskerRight_toNatTrans (A := hoFunctor.obj X.obj) (B := hoFunctor.obj Y.obj)
      (C := hoFunctor.obj Z.obj) (H₁ := hoFunctor.map (f ≫ g).hom)
      (H₂ := hoFunctor.map (f' ≫ g).hom) (F₁ := hoFunctor.map f.hom) (F₂ := hoFunctor.map f'.hom)
      (mapHomotopyCategoryNatTrans η) (hoFunctor.map g.hom) hp hq).symm)

/-- The homotopy-category strict `2`-functor `QCat ⟶ Cat`, sending `X` to `hoFunctor.obj X.obj`,
`f` to `hoFunctor.map f.hom`, and `β` to `Cat.Hom₂.ofNatTrans (mapHomotopyCategoryNatTrans β)`. -/
@[expose] noncomputable def hoStrictPseudofunctor : StrictPseudofunctor QCat.{u} Cat.{u, u} :=
  StrictPseudofunctor.mk''
    { obj X := hoFunctor.obj X.obj, map f := hoFunctor.map f.hom
      map₂ β := Cat.Hom₂.ofNatTrans (mapHomotopyCategoryNatTrans β)
      map₂_id f := Cat.Hom₂.ext (mapHomotopyCategoryNatTrans_id f)
      map₂_comp α β := Cat.Hom₂.ext (mapHomotopyCategoryNatTrans_comp α β)
      map_id X := hoFunctor.map_id X.obj
      map_comp f g := hoFunctor.map_comp f.hom g.hom
      map₂_whisker_left f _ _ η := ofNatTrans_mapHomotopyCategoryNatTrans_whiskerLeft f η
      map₂_whisker_right η g := ofNatTrans_mapHomotopyCategoryNatTrans_whiskerRight η g }

@[simp, grind =] lemma hoStrictPseudofunctor_obj (X : QCat.{u}) :
    hoStrictPseudofunctor.obj X = hoFunctor.obj X.obj := (rfl)

@[simp, grind =] lemma hoStrictPseudofunctor_map {X Y : QCat.{u}} (f : X ⟶ Y) :
    hoStrictPseudofunctor.map f = hoFunctor.map f.hom := (rfl)

@[simp, grind =] lemma hoStrictPseudofunctor_map₂ {X Y : QCat.{u}} {f g : X ⟶ Y} (β : f ⟶ g) :
    hoStrictPseudofunctor.map₂ β = Cat.Hom₂.ofNatTrans (mapHomotopyCategoryNatTrans β) := (rfl)

/-! ### Homotopy adjunctions and nerve adjunction lifting -/

section HomotopyAdjunction
variable {X Y : QCat.{u}} {f : X ⟶ Y} {g : Y ⟶ X}
/-- Every homotopy adjunction `f ⊣ g` in `SSet.QCat` induces an ordinary adjunction
`mapHomotopyCategory f.hom ⊣ mapHomotopyCategory g.hom` between homotopy categories. -/
noncomputable def mapHomotopyCategoryAdjunction (adj : f ⊣ g) :
    mapHomotopyCategory f.hom ⊣ mapHomotopyCategory g.hom :=
  CategoryTheory.Adjunction.ofCat (hoStrictPseudofunctor.mapAdjunction adj)

lemma mapHomotopyCategoryAdjunction_def (adj : f ⊣ g) : mapHomotopyCategoryAdjunction adj =
      CategoryTheory.Adjunction.ofCat (hoStrictPseudofunctor.mapAdjunction adj) := (rfl)

@[simp, grind =] lemma mapHomotopyCategoryAdjunction_unit (adj : f ⊣ g) :
    (mapHomotopyCategoryAdjunction adj).unit = eqToHom ((homotopyCategoryFunctor_obj (𝟙 X)).trans
          (congrArg Cat.Hom.toFunctor (hoFunctor.map_id X.obj))).symm ≫
        (homotopyCategoryFunctor X X).map adj.unit ≫
        eqToHom ((homotopyCategoryFunctor_obj (f ≫ g)).trans
          (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f.hom g.hom))) :=
  (congrArg Cat.Hom₂.toNatTrans (hoStrictPseudofunctor.mapAdjunction_unit' adj)).trans
    ((cat_eqToHom_ofNatTrans_toNatTrans (hoFunctor.map_id X.obj).symm
        (mapHomotopyCategoryNatTrans adj.unit) (hoFunctor.map_comp f.hom g.hom)).trans
      (eqToHom_inner_conj _ _ _ _ _))

@[simp, grind =] lemma mapHomotopyCategoryAdjunction_counit (adj : f ⊣ g) :
    (mapHomotopyCategoryAdjunction adj).counit =
      eqToHom ((homotopyCategoryFunctor_obj (g ≫ f)).trans
          (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp g.hom f.hom))).symm ≫
        (homotopyCategoryFunctor Y Y).map adj.counit ≫
        eqToHom ((homotopyCategoryFunctor_obj (𝟙 Y)).trans
          (congrArg Cat.Hom.toFunctor (hoFunctor.map_id Y.obj))) :=
  (congrArg Cat.Hom₂.toNatTrans (hoStrictPseudofunctor.mapAdjunction_counit' adj)).trans
    ((cat_eqToHom_ofNatTrans_toNatTrans (hoFunctor.map_comp g.hom f.hom).symm
        (mapHomotopyCategoryNatTrans adj.counit) (hoFunctor.map_id Y.obj)).trans
      (eqToHom_inner_conj _ _ _ _ _))

private instance isIso_mapHomotopyCategoryAdjunction_counit (adj : f ⊣ g) [IsIso adj.counit] :
    IsIso (mapHomotopyCategoryAdjunction adj).counit :=
  let iso : mapHomotopyCategory g.hom ⋙ mapHomotopyCategory f.hom ≅ 𝟭 Y.obj.HomotopyCategory :=
    eqToIso ((homotopyCategoryFunctor_obj (g ≫ f)).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp g.hom f.hom))).symm ≪≫
      (homotopyCategoryFunctor Y Y).mapIso (@asIso _ _ _ _ adj.counit ‹_›) ≪≫
      eqToIso ((homotopyCategoryFunctor_obj (𝟙 Y)).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_id Y.obj)))
  (mapHomotopyCategoryAdjunction_counit adj).symm ▸ iso.isIso_hom

private instance isIso_mapHomotopyCategoryAdjunction_unit (adj : f ⊣ g) [IsIso adj.unit] :
    IsIso (mapHomotopyCategoryAdjunction adj).unit :=
  let iso : 𝟭 X.obj.HomotopyCategory ≅ mapHomotopyCategory f.hom ⋙ mapHomotopyCategory g.hom :=
    eqToIso ((homotopyCategoryFunctor_obj (𝟙 X)).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_id X.obj))).symm ≪≫
      (homotopyCategoryFunctor X X).mapIso (@asIso _ _ _ _ adj.unit ‹_›) ≪≫
      eqToIso ((homotopyCategoryFunctor_obj (f ≫ g)).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f.hom g.hom)))
  (mapHomotopyCategoryAdjunction_unit adj).symm ▸ iso.isIso_hom

/-- If `adj : f ⊣ g` in `SSet.QCat` has invertible counit, `mapHomotopyCategory g.hom` is fully
faithful. -/
noncomputable def fullyFaithfulMapHomotopyCategoryRight (adj : f ⊣ g) [IsIso adj.counit] :
    (mapHomotopyCategory g.hom).FullyFaithful :=
  (mapHomotopyCategoryAdjunction adj).fullyFaithfulROfIsIsoCounit

/-- If `adj : f ⊣ g` in `SSet.QCat` has invertible counit, `mapHomotopyCategory g.hom` is full. -/
theorem full_mapHomotopyCategory_right_of_isIso_counit (adj : f ⊣ g) [IsIso adj.counit] :
    (mapHomotopyCategory g.hom).Full := (fullyFaithfulMapHomotopyCategoryRight adj).full

/-- If `adj : f ⊣ g` in `SSet.QCat` has invertible counit, `mapHomotopyCategory g.hom` is
faithful. -/
theorem faithful_mapHomotopyCategory_right_of_isIso_counit (adj : f ⊣ g) [IsIso adj.counit] :
    (mapHomotopyCategory g.hom).Faithful := (fullyFaithfulMapHomotopyCategoryRight adj).faithful

/-- If `adj : f ⊣ g` in `SSet.QCat` has invertible unit, `mapHomotopyCategory f.hom` is fully
faithful. -/
noncomputable def fullyFaithfulMapHomotopyCategoryLeft (adj : f ⊣ g) [IsIso adj.unit] :
    (mapHomotopyCategory f.hom).FullyFaithful :=
  (mapHomotopyCategoryAdjunction adj).fullyFaithfulLOfIsIsoUnit

/-- If `adj : f ⊣ g` in `SSet.QCat` has invertible unit, `mapHomotopyCategory f.hom` is full. -/
theorem full_mapHomotopyCategory_left_of_isIso_unit (adj : f ⊣ g) [IsIso adj.unit] :
    (mapHomotopyCategory f.hom).Full := (fullyFaithfulMapHomotopyCategoryLeft adj).full

/-- If `adj : f ⊣ g` in `SSet.QCat` has invertible unit, `mapHomotopyCategory f.hom` is faithful. -/
theorem faithful_mapHomotopyCategory_left_of_isIso_unit (adj : f ⊣ g) [IsIso adj.unit] :
    (mapHomotopyCategory f.hom).Faithful := (fullyFaithfulMapHomotopyCategoryLeft adj).faithful
end HomotopyAdjunction
end SSet.QCat
namespace CategoryTheory.Adjunction
section NerveLifting
variable {C D : Type u} [Category.{u} C] [Category.{u} D] {F : C ⥤ D} {G : D ⥤ C}
/-- Every categorical adjunction `F ⊣ G` lifts via `SSet.QCat.nerveStrictPseudofunctor` to a
homotopy adjunction `nerveMap F ⊣ nerveMap G` in `SSet.QCat`. -/
noncomputable def toQCat (adj : F ⊣ G) : (ObjectProperty.homMk (CategoryTheory.nerveMap F) :
      (⟨nerve C, inferInstance⟩ : QCat.{u}) ⟶ ⟨nerve D, inferInstance⟩) ⊣
      ObjectProperty.homMk (CategoryTheory.nerveMap G) :=
  SSet.QCat.nerveStrictPseudofunctor.mapAdjunction adj.toCat

lemma toQCat_def (adj : F ⊣ G) :
    adj.toQCat = SSet.QCat.nerveStrictPseudofunctor.mapAdjunction adj.toCat := (rfl)

@[simp, grind =] lemma toQCat_unit (adj : F ⊣ G) : adj.toQCat.unit =
      eqToHom (ObjectProperty.hom_ext _ (nerveFunctor.map_id (Cat.of C))).symm ≫
        NatTrans.nerveMap adj.unit ≫
        eqToHom (ObjectProperty.hom_ext _ (nerveFunctor.map_comp F.toCatHom G.toCatHom)) :=
  SSet.QCat.nerveStrictPseudofunctor.mapAdjunction_unit' adj.toCat

@[simp, grind =] lemma toQCat_counit (adj : F ⊣ G) : adj.toQCat.counit =
      eqToHom (ObjectProperty.hom_ext _ (nerveFunctor.map_comp G.toCatHom F.toCatHom)).symm ≫
        NatTrans.nerveMap adj.counit ≫
        eqToHom (ObjectProperty.hom_ext _ (nerveFunctor.map_id (Cat.of D))) :=
  SSet.QCat.nerveStrictPseudofunctor.mapAdjunction_counit' adj.toCat

/-- Any homotopy adjunction `nerveMap F ⊣ nerveMap G` in `SSet.QCat` induces an ordinary
adjunction `F ⊣ G`, transported across `nerveFunctorCompHoFunctorIso`. -/
noncomputable def ofQCat (adj : (ObjectProperty.homMk (CategoryTheory.nerveMap F) :
      (⟨nerve C, inferInstance⟩ : QCat.{u}) ⟶ ⟨nerve D, inferInstance⟩) ⊣
      ObjectProperty.homMk (CategoryTheory.nerveMap G)) : F ⊣ G :=
  let cC := Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of C))
  let cD := Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of D))
  have hcF : mapHomotopyCategory (CategoryTheory.nerveMap F) ⋙ cD.functor = cC.functor ⋙ F :=
    congrArg Cat.Hom.toFunctor (nerveFunctorCompHoFunctorIso.hom.naturality F.toCatHom)
  have hcG : mapHomotopyCategory (CategoryTheory.nerveMap G) ⋙ cC.functor = cD.functor ⋙ G :=
    congrArg Cat.Hom.toFunctor (nerveFunctorCompHoFunctorIso.hom.naturality G.toCatHom)
  let adjComp :=
    (cC.symm.toAdjunction.comp (SSet.QCat.mapHomotopyCategoryAdjunction adj)).comp cD.toAdjunction
  let isoL : (cC.inverse ⋙ mapHomotopyCategory (CategoryTheory.nerveMap F)) ⋙ cD.functor ≅ F :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft cC.inverse (eqToIso hcF) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight cC.counitIso F ≪≫ F.leftUnitor
  let isoR : cD.inverse ⋙ mapHomotopyCategory (CategoryTheory.nerveMap G) ⋙ cC.functor ≅ G :=
    Functor.isoWhiskerLeft cD.inverse (eqToIso hcG) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight cD.counitIso G ≪≫ G.leftUnitor
  (adjComp.ofNatIsoLeft isoL).ofNatIsoRight isoR
end NerveLifting
end CategoryTheory.Adjunction

/-! ### Nerve adjunction equivalence and uniqueness of adjoints in `SSet.QCat` -/

namespace SSet.QCat
/-- For functors `F : C ⥤ D` and `G : D ⥤ C`, there exists a homotopy adjunction `nerveMap F ⊣
nerveMap G` in `SSet.QCat` if and only if there exists an adjunction `F ⊣ G`. -/
@[simp, grind =]
theorem nonempty_adjunction_homMk_nerveMap_iff {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (G : D ⥤ C) :
    Nonempty ((ObjectProperty.homMk (CategoryTheory.nerveMap F) :
      (⟨nerve C, inferInstance⟩ : QCat.{u}) ⟶ ⟨nerve D, inferInstance⟩) ⊣
      ObjectProperty.homMk (CategoryTheory.nerveMap G)) ↔ Nonempty (F ⊣ G) :=
  ⟨fun ⟨adj⟩ ↦ ⟨CategoryTheory.Adjunction.ofQCat adj⟩, fun ⟨adj⟩ ↦ ⟨adj.toQCat⟩⟩

/-- For `F : C ⥤ D`, `nerveMap F` is a left adjoint in `SSet.QCat` iff `F` is a left adjoint. -/
@[simp, grind =]
theorem isLeftAdjoint_homMk_nerveMap_iff {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) : Bicategory.IsLeftAdjoint (ObjectProperty.homMk (CategoryTheory.nerveMap F) :
      (⟨nerve C, inferInstance⟩ : QCat.{u}) ⟶ ⟨nerve D, inferInstance⟩) ↔ F.IsLeftAdjoint := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨⟨_, (CategoryTheory.Adjunction.ofIsLeftAdjoint F).toQCat⟩⟩⟩
  let g := Bicategory.rightAdjoint (ObjectProperty.homMk (CategoryTheory.nerveMap F) :
    (⟨nerve C, inferInstance⟩ : QCat.{u}) ⟶ ⟨nerve D, inferInstance⟩)
  let G : D ⥤ C := (nerveFunctor.preimage (X := Cat.of D) (Y := Cat.of C) g.hom).toFunctor
  have hg : ObjectProperty.homMk (CategoryTheory.nerveMap G) = g :=
    ObjectProperty.hom_ext _ (nerveFunctor.map_preimage (X := Cat.of D) (Y := Cat.of C) g.hom)
  have hadj : (ObjectProperty.homMk (CategoryTheory.nerveMap F) :
      (⟨nerve C, inferInstance⟩ : QCat.{u}) ⟶ ⟨nerve D, inferInstance⟩) ⊣
      ObjectProperty.homMk (CategoryTheory.nerveMap G) :=
    hg.symm ▸ Bicategory.Adjunction.ofIsLeftAdjoint _
  exact (CategoryTheory.Adjunction.ofQCat hadj).isLeftAdjoint

/-- For `G : D ⥤ C`, `nerveMap G` is a right adjoint in `SSet.QCat` iff `G` is a right adjoint. -/
@[simp, grind =]
theorem isRightAdjoint_homMk_nerveMap_iff {C D : Type u} [Category.{u} C] [Category.{u} D]
    (G : D ⥤ C) : Bicategory.IsRightAdjoint (ObjectProperty.homMk (CategoryTheory.nerveMap G) :
      (⟨nerve D, inferInstance⟩ : QCat.{u}) ⟶ ⟨nerve C, inferInstance⟩) ↔ G.IsRightAdjoint := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨⟨_, (CategoryTheory.Adjunction.ofIsRightAdjoint G).toQCat⟩⟩⟩
  let f := Bicategory.leftAdjoint (ObjectProperty.homMk (CategoryTheory.nerveMap G) :
    (⟨nerve D, inferInstance⟩ : QCat.{u}) ⟶ ⟨nerve C, inferInstance⟩)
  let F : C ⥤ D := (nerveFunctor.preimage (X := Cat.of C) (Y := Cat.of D) f.hom).toFunctor
  have hf : ObjectProperty.homMk (CategoryTheory.nerveMap F) = f :=
    ObjectProperty.hom_ext _ (nerveFunctor.map_preimage (X := Cat.of C) (Y := Cat.of D) f.hom)
  have hadj : (ObjectProperty.homMk (CategoryTheory.nerveMap F) :
      (⟨nerve C, inferInstance⟩ : QCat.{u}) ⟶ ⟨nerve D, inferInstance⟩) ⊣
      ObjectProperty.homMk (CategoryTheory.nerveMap G) :=
    hf.symm ▸ Bicategory.Adjunction.ofIsRightAdjoint _
  exact (CategoryTheory.Adjunction.ofQCat hadj).isRightAdjoint
section AdjointUniqueness
variable {X Y : QCat.{u}}
/-- Any `2`-isomorphism `γ : h₁ ≅ h₂` between `h₁ h₂ : X ⟶ Y` in `SSet.QCat` yields, at every
vertex `x : X.obj _⦋0⦌`, an equivalence edge `h₁.hom.app _ x ⟶ h₂.hom.app _ x` in `Y.obj`. -/
theorem exists_isEquivalence_of_iso {h₁ h₂ : X ⟶ Y} (γ : h₁ ≅ h₂) (x : X.obj _⦋0⦌) :
    ∃ e : SSet.Edge (h₁.hom.app (op ⦋0⦌) x) (h₂.hom.app (op ⦋0⦌) x), e.IsEquivalence := by
  have : Quasicategory Y.obj := Y.property
  let β : mapHomotopyCategory h₁.hom ≅ mapHomotopyCategory h₂.hom :=
    eqToIso (homotopyCategoryFunctor_obj h₁).symm ≪≫ (homotopyCategoryFunctor X Y).mapIso γ ≪≫
      eqToIso (homotopyCategoryFunctor_obj h₂)
  let φ : HomotopyCategory.mk (h₁.hom.app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk (h₂.hom.app (op ⦋0⦌) x) := β.app (HomotopyCategory.mk x)
  let Y₂ := (truncation 2).obj Y.obj
  have hy₀ : (Truncated.HomotopyCategory.toHomotopyCategory₂ Y₂).obj
      (HomotopyCategory.mk (h₁.hom.app (op ⦋0⦌) x)) =
      Truncated.HomotopyCategory₂.mk (h₁.hom.app (op ⦋0⦌) x) :=
    Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk Y₂ _
  have hy₁ : (Truncated.HomotopyCategory.toHomotopyCategory₂ Y₂).obj
      (HomotopyCategory.mk (h₂.hom.app (op ⦋0⦌) x)) =
      Truncated.HomotopyCategory₂.mk (h₂.hom.app (op ⦋0⦌) x) :=
    Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk Y₂ _
  let ψ : Truncated.HomotopyCategory₂.mk (h₁.hom.app (op ⦋0⦌) x) ≅
      Truncated.HomotopyCategory₂.mk (h₂.hom.app (op ⦋0⦌) x) :=
    eqToIso hy₀.symm ≪≫ (Truncated.HomotopyCategory.toHomotopyCategory₂ Y₂).mapIso φ ≪≫ eqToIso hy₁
  obtain ⟨e, he⟩ := Truncated.HomotopyCategory₂.homMk_surjective ψ.hom
  have hIso : IsIso (Truncated.HomotopyCategory₂.homMk e) := he ▸ ψ.isIso_hom
  exact ⟨Edge.ofTruncated e, (Edge.isEquivalence_iff_isIso _).2 hIso⟩

/-- Any two right adjoints `g₁ g₂ : Y ⟶ X` of `f : X ⟶ Y` in `SSet.QCat` are canonically
`2`-isomorphic via `Bicategory.conjugateIsoEquiv`. -/
noncomputable def rightAdjointUniqueIso {f : X ⟶ Y} {g₁ g₂ : Y ⟶ X}
    (adj₁ : f ⊣ g₁) (adj₂ : f ⊣ g₂) : g₁ ≅ g₂ :=
  Bicategory.conjugateIsoEquiv adj₁ adj₂ (Iso.refl f)

lemma rightAdjointUniqueIso_def {f : X ⟶ Y} {g₁ g₂ : Y ⟶ X} (adj₁ : f ⊣ g₁) (adj₂ : f ⊣ g₂) :
    rightAdjointUniqueIso adj₁ adj₂ = Bicategory.conjugateIsoEquiv adj₁ adj₂ (Iso.refl f) := (rfl)

@[simp, grind =]
lemma rightAdjointUniqueIso_hom {f : X ⟶ Y} {g₁ g₂ : Y ⟶ X} (adj₁ : f ⊣ g₁) (adj₂ : f ⊣ g₂) :
    (rightAdjointUniqueIso adj₁ adj₂).hom = Bicategory.conjugateEquiv adj₁ adj₂ (𝟙 f) := (rfl)

@[simp, grind =]
lemma rightAdjointUniqueIso_inv {f : X ⟶ Y} {g₁ g₂ : Y ⟶ X} (adj₁ : f ⊣ g₁) (adj₂ : f ⊣ g₂) :
    (rightAdjointUniqueIso adj₁ adj₂).inv = Bicategory.conjugateEquiv adj₂ adj₁ (𝟙 f) := (rfl)

/-- Self-uniqueness isomorphism of a right adjoint is the identity `2`-isomorphism. -/
lemma rightAdjointUniqueIso_self {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) :
    rightAdjointUniqueIso adj adj = Iso.refl g := Iso.ext (Bicategory.conjugateEquiv_id adj)

/-- If `f : X ⟶ Y` admits two right adjoints `g₁ g₂ : Y ⟶ X` in `SSet.QCat`, then for every vertex
`y : Y.obj _⦋0⦌` there exists an equivalence `g₁.hom.app _ y ⟶ g₂.hom.app _ y` in `X.obj`. -/
theorem exists_isEquivalence_of_rightAdjoint {f : X ⟶ Y} {g₁ g₂ : Y ⟶ X}
    (adj₁ : f ⊣ g₁) (adj₂ : f ⊣ g₂) (y : Y.obj _⦋0⦌) :
    ∃ e : SSet.Edge (g₁.hom.app (op ⦋0⦌) y) (g₂.hom.app (op ⦋0⦌) y), e.IsEquivalence :=
  exists_isEquivalence_of_iso (rightAdjointUniqueIso adj₁ adj₂) y

/-- Any two left adjoints `f₁ f₂ : X ⟶ Y` of `g : Y ⟶ X` in `SSet.QCat` are canonically
`2`-isomorphic via `Bicategory.conjugateIsoEquiv`. -/
noncomputable def leftAdjointUniqueIso {f₁ f₂ : X ⟶ Y} {g : Y ⟶ X}
    (adj₁ : f₁ ⊣ g) (adj₂ : f₂ ⊣ g) : f₁ ≅ f₂ :=
  (Bicategory.conjugateIsoEquiv adj₂ adj₁).symm (Iso.refl g)

lemma leftAdjointUniqueIso_def {f₁ f₂ : X ⟶ Y} {g : Y ⟶ X} (adj₁ : f₁ ⊣ g) (adj₂ : f₂ ⊣ g) :
    leftAdjointUniqueIso adj₁ adj₂ = (Bicategory.conjugateIsoEquiv adj₂ adj₁).symm (Iso.refl g) :=
  (rfl)

@[simp, grind =]
lemma leftAdjointUniqueIso_hom {f₁ f₂ : X ⟶ Y} {g : Y ⟶ X} (adj₁ : f₁ ⊣ g) (adj₂ : f₂ ⊣ g) :
    (leftAdjointUniqueIso adj₁ adj₂).hom = (Bicategory.conjugateEquiv adj₂ adj₁).symm (𝟙 g) := (rfl)

@[simp, grind =]
lemma leftAdjointUniqueIso_inv {f₁ f₂ : X ⟶ Y} {g : Y ⟶ X} (adj₁ : f₁ ⊣ g) (adj₂ : f₂ ⊣ g) :
    (leftAdjointUniqueIso adj₁ adj₂).inv = (Bicategory.conjugateEquiv adj₁ adj₂).symm (𝟙 g) := (rfl)

/-- Self-uniqueness isomorphism of a left adjoint is the identity `2`-isomorphism. -/
lemma leftAdjointUniqueIso_self {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) :
    leftAdjointUniqueIso adj adj = Iso.refl f := Iso.ext (Bicategory.conjugateEquiv_symm_id adj)

/-- If `g : Y ⟶ X` admits two left adjoints `f₁ f₂ : X ⟶ Y` in `SSet.QCat`, then for every vertex
`x : X.obj _⦋0⦌` there exists an equivalence `f₁.hom.app _ x ⟶ f₂.hom.app _ x` in `Y.obj`. -/
theorem exists_isEquivalence_of_leftAdjoint {f₁ f₂ : X ⟶ Y} {g : Y ⟶ X}
    (adj₁ : f₁ ⊣ g) (adj₂ : f₂ ⊣ g) (x : X.obj _⦋0⦌) :
    ∃ e : SSet.Edge (f₁.hom.app (op ⦋0⦌) x) (f₂.hom.app (op ⦋0⦌) x), e.IsEquivalence :=
  exists_isEquivalence_of_iso (leftAdjointUniqueIso adj₁ adj₂) x
end AdjointUniqueness

/-! ### Nontrivial non-vacuity and separation witnesses -/

section Witnesses
private abbrev nerveFinTwoQCat : QCat.{u} := ⟨nerve (ULift.{u} (Fin 2)), inferInstance⟩

private abbrev nerveBoolQCat : QCat.{u} := ⟨nerve (Discrete (ULift.{u} Bool)), inferInstance⟩

private noncomputable def nerveConstFinTwo (i : Fin 2) :
    nerveFinTwoQCat.{u} ⟶ nerveFinTwoQCat.{u} := ObjectProperty.homMk
  (CategoryTheory.nerveMap ((Functor.const (ULift.{u} (Fin 2))).obj (ULift.up i)))

private noncomputable def nerveConstBool (b : Bool) : nerveBoolQCat.{u} ⟶ nerveBoolQCat.{u} :=
  ObjectProperty.homMk (CategoryTheory.nerveMap
    ((Functor.const (Discrete (ULift.{u} Bool))).obj (Discrete.mk (ULift.up b))))

/-- The nerve of the two-element chain `ULift.{u} (Fin 2)` has nontrivial `0`-simplices. -/
instance nontrivial_nerve_ulift_fin_two_obj_zero : Nontrivial ((nerve (ULift.{u} (Fin 2))) _⦋0⦌) :=
  ⟨nerveEquiv.symm (ULift.up 0), nerveEquiv.symm (ULift.up 1), fun h ↦ by
    have h' := congrArg (ULift.down ∘ nerveEquiv) h; simp at h'⟩

/-- The nerve of `Discrete (ULift.{u} Bool)` has nontrivial `0`-simplices. -/
instance nontrivial_nerve_discrete_ulift_bool_obj_zero :
    Nontrivial ((nerve (Discrete (ULift.{u} Bool))) _⦋0⦌) :=
  ⟨nerveEquiv.symm (Discrete.mk (ULift.up false)), nerveEquiv.symm (Discrete.mk (ULift.up true)),
    fun h ↦ by have h' := congrArg (ULift.down ∘ Discrete.as ∘ nerveEquiv) h; simp at h'⟩

/-- On `ULift.{u} (Fin 2)`, the constant functor at `0` is left adjoint to that at `1`. -/
def uliftFinTwoConstAdj : (Functor.const (ULift.{u} (Fin 2))).obj (ULift.up 0) ⊣
    (Functor.const (ULift.{u} (Fin 2))).obj (ULift.up 1) :=
  CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv x y :=
        { toFun := Function.const _ (homOfLE (ULift.up_le.2 (Nat.le_of_lt_succ x.down.isLt)))
          invFun := Function.const _ (homOfLE (ULift.up_le.2 (Fin.zero_le y.down)))
          left_inv f := Subsingleton.elim _ f, right_inv g := Subsingleton.elim _ g } }

/-- The lifted homotopy adjunction in `SSet.QCat` on `nerve (ULift.{u} (Fin 2))` between the
constant map at `0` and the constant map at `1`. -/
noncomputable def nerveUliftFinTwoConstAdj :
    (ObjectProperty.homMk
      (CategoryTheory.nerveMap ((Functor.const (ULift.{u} (Fin 2))).obj (ULift.up 0))) :
      (⟨nerve (ULift.{u} (Fin 2)), inferInstance⟩ : QCat.{u}) ⟶
        ⟨nerve (ULift.{u} (Fin 2)), inferInstance⟩) ⊣
    ObjectProperty.homMk
      (CategoryTheory.nerveMap ((Functor.const (ULift.{u} (Fin 2))).obj (ULift.up 1))) :=
  uliftFinTwoConstAdj.toQCat

/-- The nerve of the constant functor at `0` on `ULift.{u} (Fin 2)` is not a categorical
equivalence in `SSet.QCat`. -/
theorem not_isCategoricalEquivalence_nerve_constZero :
    ¬ IsCategoricalEquivalence (ObjectProperty.homMk
      (CategoryTheory.nerveMap ((Functor.const (ULift.{u} (Fin 2))).obj (ULift.up (0 : Fin 2)))) :
      (⟨nerve (ULift.{u} (Fin 2)), inferInstance⟩ : QCat.{u}) ⟶
        ⟨nerve (ULift.{u} (Fin 2)), inferInstance⟩) := by
  rw [isCategoricalEquivalence_homMk_nerveMap_iff]; intro hEq
  obtain ⟨_, ⟨iso⟩⟩ := hEq.essSurj.mem_essImage (ULift.up (1 : Fin 2))
  have hle : (1 : Fin 2) ≤ 0 := ULift.up_le.1 (leOfHom iso.inv); omega

/-- The nerve of the constant functor at `1` on `ULift.{u} (Fin 2)` is not a categorical
equivalence in `SSet.QCat`. -/
theorem not_isCategoricalEquivalence_nerve_constOne :
    ¬ IsCategoricalEquivalence (ObjectProperty.homMk
      (CategoryTheory.nerveMap ((Functor.const (ULift.{u} (Fin 2))).obj (ULift.up (1 : Fin 2)))) :
      (⟨nerve (ULift.{u} (Fin 2)), inferInstance⟩ : QCat.{u}) ⟶
        ⟨nerve (ULift.{u} (Fin 2)), inferInstance⟩) := by
  rw [isCategoricalEquivalence_homMk_nerveMap_iff]; intro hEq
  obtain ⟨_, ⟨iso⟩⟩ := hEq.essSurj.mem_essImage (ULift.up (0 : Fin 2))
  have hle : (1 : Fin 2) ≤ 0 := ULift.up_le.1 (leOfHom iso.hom); omega

/-- On `nerve (ULift.{u} (Fin 2))`, there is no homotopy adjunction from the constant functor at
`0` to the identity functor. -/
theorem isEmpty_adjunction_nerve_constZero_id : IsEmpty (Bicategory.Adjunction
    (ObjectProperty.homMk
      (CategoryTheory.nerveMap ((Functor.const (ULift.{u} (Fin 2))).obj (ULift.up (0 : Fin 2)))) :
      (⟨nerve (ULift.{u} (Fin 2)), inferInstance⟩ : QCat.{u}) ⟶
        ⟨nerve (ULift.{u} (Fin 2)), inferInstance⟩)
    (𝟙 (⟨nerve (ULift.{u} (Fin 2)), inferInstance⟩ : QCat.{u}))) := by
  refine ⟨fun adj ↦ ?_⟩
  have hid : (ObjectProperty.homMk (CategoryTheory.nerveMap (𝟭 (ULift.{u} (Fin 2)))) :
      nerveFinTwoQCat.{u} ⟶ nerveFinTwoQCat.{u}) = 𝟙 _ :=
    ObjectProperty.hom_ext _ (nerveFunctor.map_id (Cat.of (ULift.{u} (Fin 2))))
  let adj₀ : (Functor.const (ULift.{u} (Fin 2))).obj (ULift.up 0) ⊣ 𝟭 (ULift.{u} (Fin 2)) :=
    CategoryTheory.Adjunction.ofQCat (hid.symm ▸ adj)
  have hle : (1 : Fin 2) ≤ 0 :=
    ULift.up_le.1 (leOfHom ((adj₀.homEquiv (ULift.up 1) (ULift.up 0)) (𝟙 (ULift.up 0))))
  omega

/-- On `nerve (Discrete (ULift.{u} Bool))`, the constant maps at `false` and `true` admit no
homotopy adjunction in `SSet.QCat`. -/
theorem isEmpty_adjunction_nerve_discrete_constFalse_constTrue : IsEmpty
    ((ObjectProperty.homMk (CategoryTheory.nerveMap
        ((Functor.const (Discrete (ULift.{u} Bool))).obj (Discrete.mk (ULift.up false)))) :
      (⟨nerve (Discrete (ULift.{u} Bool)), inferInstance⟩ : QCat.{u}) ⟶
        ⟨nerve (Discrete (ULift.{u} Bool)), inferInstance⟩) ⊣
      ObjectProperty.homMk (CategoryTheory.nerveMap
        ((Functor.const (Discrete (ULift.{u} Bool))).obj (Discrete.mk (ULift.up true))))) := by
  refine ⟨fun adj ↦ ?_⟩
  let adj₀ := CategoryTheory.Adjunction.ofQCat adj
  have hhom := (adj₀.homEquiv (Discrete.mk (ULift.up false)) (Discrete.mk (ULift.up false)))
    (𝟙 (Discrete.mk (ULift.up false)))
  exact Bool.false_ne_true (congrArg ULift.down (Discrete.eq_of_hom hhom))

/-- There exist nontrivial quasicategories admitting genuine homotopy adjunctions in `SSet.QCat`
whose left and right adjoints are not categorical equivalences. -/
theorem exists_nontrivial_adjunction_not_isCategoricalEquivalence :
    ∃ (X Y : QCat.{u}) (f : X ⟶ Y) (g : Y ⟶ X), Nontrivial (X.obj _⦋0⦌) ∧ Nontrivial (Y.obj _⦋0⦌) ∧
      Nonempty (f ⊣ g) ∧ ¬ IsCategoricalEquivalence f ∧ ¬ IsCategoricalEquivalence g :=
  ⟨nerveFinTwoQCat, nerveFinTwoQCat, nerveConstFinTwo 0, nerveConstFinTwo 1,
    inferInstance, inferInstance, ⟨nerveUliftFinTwoConstAdj⟩,
    not_isCategoricalEquivalence_nerve_constZero, not_isCategoricalEquivalence_nerve_constOne⟩

/-- There exist morphisms between nontrivial quasicategories admitting no homotopy adjunction in
`SSet.QCat`. -/
theorem exists_nontrivial_isEmpty_adjunction : ∃ (X Y : QCat.{u}) (f : X ⟶ Y) (g : Y ⟶ X),
    Nontrivial (X.obj _⦋0⦌) ∧ Nontrivial (Y.obj _⦋0⦌) ∧ IsEmpty (f ⊣ g) :=
  ⟨nerveBoolQCat, nerveBoolQCat, nerveConstBool false, nerveConstBool true,
    inferInstance, inferInstance, isEmpty_adjunction_nerve_discrete_constFalse_constTrue⟩
end Witnesses
end SSet.QCat
