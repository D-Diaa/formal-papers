module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Pushout and Pullback Decompositions of Covered Index Categories

This module establishes cocartesian pushout decompositions in `CategoryTheory.Cat` for an index
category covered by two downward-closed full subcategories, together with the induced pushout
decomposition of colimits and pullback decomposition of opposite limits.

## Main declarations

- `CategoryTheory.ObjectProperty.isPushout_cat_of_cover`: cocartesian decomposition in
  `CategoryTheory.Cat` for two downward-closed full subcategories covering an index category.
- `CategoryTheory.ObjectProperty.colimitPreInfLeft`,
  `CategoryTheory.ObjectProperty.colimitPreInfRight`,
  `CategoryTheory.ObjectProperty.isPushout_colimit_of_cover`: comparison morphisms and pushout
  decomposition of colimits over a covered index category.
- `CategoryTheory.ObjectProperty.limitPreInfLeft`,
  `CategoryTheory.ObjectProperty.limitPreInfRight`,
  `CategoryTheory.ObjectProperty.isPullback_limit_of_cover`: comparison morphisms and pullback
  decomposition of opposite limits over a covered index category.
-/

@[expose] public section

section CatPushout

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.ObjectProperty

variable {T : Type u} [Category.{v} T] (P₁ P₂ : ObjectProperty T)

private noncomputable def glueObjCat (hcover : ∀ x : T, P₁ x ∨ P₂ x)
    {W : Type u} [Category.{v} W]
    (H₁ : P₁.FullSubcategory ⥤ W) (H₂ : P₂.FullSubcategory ⥤ W) (x : T) : W := by
  classical
  exact if hx : P₁ x then H₁.obj ⟨x, hx⟩ else H₂.obj ⟨x, (hcover x).resolve_left hx⟩

private lemma glueObjCat_pos (hcover : ∀ x : T, P₁ x ∨ P₂ x) {W : Type u} [Category.{v} W]
    (H₁ : P₁.FullSubcategory ⥤ W) (H₂ : P₂.FullSubcategory ⥤ W) {x : T} (hx : P₁ x) :
    glueObjCat P₁ P₂ hcover H₁ H₂ x = H₁.obj ⟨x, hx⟩ := by
  classical simp [glueObjCat, hx]

private lemma glueObjCat_neg (hcover : ∀ x : T, P₁ x ∨ P₂ x) {W : Type u} [Category.{v} W]
    (H₁ : P₁.FullSubcategory ⥤ W) (H₂ : P₂.FullSubcategory ⥤ W) {x : T} (hx : ¬ P₁ x) :
    glueObjCat P₁ P₂ hcover H₁ H₂ x = H₂.obj ⟨x, (hcover x).resolve_left hx⟩ := by
  classical simp [glueObjCat, hx]

private lemma glueObjCat_right (hcover : ∀ x : T, P₁ x ∨ P₂ x) {W : Type u} [Category.{v} W]
    (H₁ : P₁.FullSubcategory ⥤ W) (H₂ : P₂.FullSubcategory ⥤ W)
    (hw : ιOfLE (inf_le_left : P₁ ⊓ P₂ ≤ P₁) ⋙ H₁ =
      ιOfLE (inf_le_right : P₁ ⊓ P₂ ≤ P₂) ⋙ H₂)
    {x : T} (hx₂ : P₂ x) :
    glueObjCat P₁ P₂ hcover H₁ H₂ x = H₂.obj ⟨x, hx₂⟩ := by
  by_cases hx₁ : P₁ x
  · exact (glueObjCat_pos P₁ P₂ hcover H₁ H₂ hx₁).trans (Functor.congr_obj hw ⟨x, ⟨hx₁, hx₂⟩⟩)
  · exact glueObjCat_neg P₁ P₂ hcover H₁ H₂ hx₁

private noncomputable def glueFunctorCat (hcover : ∀ x : T, P₁ x ∨ P₂ x)
    (h12 : ∀ ⦃x y : T⦄, (x ⟶ y) → P₁ y → P₁ x)
    (h21 : ∀ ⦃x y : T⦄, (x ⟶ y) → P₂ y → P₂ x)
    {W : Type u} [Category.{v} W]
    (H₁ : P₁.FullSubcategory ⥤ W) (H₂ : P₂.FullSubcategory ⥤ W)
    (hw : ιOfLE (inf_le_left : P₁ ⊓ P₂ ≤ P₁) ⋙ H₁ =
      ιOfLE (inf_le_right : P₁ ⊓ P₂ ≤ P₂) ⋙ H₂) : T ⥤ W where
  obj := glueObjCat P₁ P₂ hcover H₁ H₂
  map {x y} f := by
    classical
    exact if hy : P₁ y then
      eqToHom (glueObjCat_pos P₁ P₂ hcover H₁ H₂ (h12 f hy)) ≫
        H₁.map (homMk (X := ⟨x, h12 f hy⟩) (Y := ⟨y, hy⟩) f) ≫
        eqToHom (glueObjCat_pos P₁ P₂ hcover H₁ H₂ hy).symm
    else
      eqToHom (glueObjCat_right P₁ P₂ hcover H₁ H₂ hw (h21 f ((hcover y).resolve_left hy))) ≫
        H₂.map (homMk (X := ⟨x, h21 f ((hcover y).resolve_left hy)⟩)
          (Y := ⟨y, (hcover y).resolve_left hy⟩) f) ≫
        eqToHom (glueObjCat_neg P₁ P₂ hcover H₁ H₂ hy).symm
  map_id x := by
    classical
    by_cases hx : P₁ x
    · simp only [hx, dite_true]
      have hid : (homMk (X := ⟨x, h12 (𝟙 x) hx⟩) (Y := ⟨x, hx⟩) (𝟙 x)) =
          𝟙 (⟨x, hx⟩ : P₁.FullSubcategory) := rfl
      rw [hid, H₁.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · simp only [hx, dite_false]
      have hid : (homMk (X := ⟨x, h21 (𝟙 x) ((hcover x).resolve_left hx)⟩)
          (Y := ⟨x, (hcover x).resolve_left hx⟩) (𝟙 x)) =
          𝟙 (⟨x, (hcover x).resolve_left hx⟩ : P₂.FullSubcategory) := rfl
      rw [hid, H₂.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  map_comp {x y z} f g := by
    classical
    by_cases hz : P₁ z
    · have hy : P₁ y := h12 g hz
      simp only [hz, hy, dite_true]
      rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        ← Category.assoc (H₁.map _), ← H₁.map_comp]
      rfl
    · have hz₂ : P₂ z := (hcover z).resolve_left hz
      have hy₂ : P₂ y := h21 g hz₂
      have hx₂ : P₂ x := h21 f hy₂
      by_cases hy : P₁ y
      · have hx₁ : P₁ x := h12 f hy
        simp only [hz, hy, dite_false, dite_true]
        let f₀ : (⟨x, ⟨hx₁, hx₂⟩⟩ : (P₁ ⊓ P₂).FullSubcategory) ⟶ ⟨y, ⟨hy, hy₂⟩⟩ := homMk f
        have hmap : H₁.map (homMk (X := ⟨x, hx₁⟩) (Y := ⟨y, hy⟩) f) =
            eqToHom (Functor.congr_obj hw ⟨x, ⟨hx₁, hx₂⟩⟩) ≫
              H₂.map (homMk (X := ⟨x, hx₂⟩) (Y := ⟨y, hy₂⟩) f) ≫
              eqToHom (Functor.congr_obj hw ⟨y, ⟨hy, hy₂⟩⟩).symm :=
          Functor.congr_hom hw f₀
        rw [hmap]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc (H₂.map _), ← H₂.map_comp]
        rfl
      · simp only [hz, hy, dite_false]
        rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          ← Category.assoc (H₂.map _), ← H₂.map_comp]
        rfl

private lemma ι_comp_glueFunctorCat_left (hcover : ∀ x : T, P₁ x ∨ P₂ x)
    (h12 : ∀ ⦃x y : T⦄, (x ⟶ y) → P₁ y → P₁ x)
    (h21 : ∀ ⦃x y : T⦄, (x ⟶ y) → P₂ y → P₂ x)
    {W : Type u} [Category.{v} W]
    (H₁ : P₁.FullSubcategory ⥤ W) (H₂ : P₂.FullSubcategory ⥤ W)
    (hw : ιOfLE (inf_le_left : P₁ ⊓ P₂ ≤ P₁) ⋙ H₁ =
      ιOfLE (inf_le_right : P₁ ⊓ P₂ ≤ P₂) ⋙ H₂) :
    P₁.ι ⋙ glueFunctorCat P₁ P₂ hcover h12 h21 H₁ H₂ hw = H₁ := by
  classical
  refine Functor.ext (fun x ↦ glueObjCat_pos P₁ P₂ hcover H₁ H₂ x.2) (fun {x y} f ↦ ?_)
  dsimp [glueFunctorCat]; simp only [y.2, dite_true]; rfl

private lemma ι_comp_glueFunctorCat_right (hcover : ∀ x : T, P₁ x ∨ P₂ x)
    (h12 : ∀ ⦃x y : T⦄, (x ⟶ y) → P₁ y → P₁ x)
    (h21 : ∀ ⦃x y : T⦄, (x ⟶ y) → P₂ y → P₂ x)
    {W : Type u} [Category.{v} W]
    (H₁ : P₁.FullSubcategory ⥤ W) (H₂ : P₂.FullSubcategory ⥤ W)
    (hw : ιOfLE (inf_le_left : P₁ ⊓ P₂ ≤ P₁) ⋙ H₁ =
      ιOfLE (inf_le_right : P₁ ⊓ P₂ ≤ P₂) ⋙ H₂) :
    P₂.ι ⋙ glueFunctorCat P₁ P₂ hcover h12 h21 H₁ H₂ hw = H₂ := by
  classical
  refine Functor.ext (fun x ↦ glueObjCat_right P₁ P₂ hcover H₁ H₂ hw x.2) (fun {x y} f ↦ ?_)
  change (glueFunctorCat P₁ P₂ hcover h12 h21 H₁ H₂ hw).map f.hom =
    eqToHom (glueObjCat_right P₁ P₂ hcover H₁ H₂ hw x.2) ≫ H₂.map f ≫
      eqToHom (glueObjCat_right P₁ P₂ hcover H₁ H₂ hw y.2).symm
  dsimp [glueFunctorCat]
  by_cases hy : P₁ y.1
  · have hx₁ : P₁ x.1 := h12 f.hom hy
    simp only [hy, dite_true]
    let f₀ : (⟨x.1, ⟨hx₁, x.2⟩⟩ : (P₁ ⊓ P₂).FullSubcategory) ⟶ ⟨y.1, ⟨hy, y.2⟩⟩ := homMk f.hom
    have hmap : H₁.map (homMk (X := ⟨x.1, hx₁⟩) (Y := ⟨y.1, hy⟩) f.hom) =
        eqToHom (Functor.congr_obj hw ⟨x.1, ⟨hx₁, x.2⟩⟩) ≫ H₂.map f ≫
          eqToHom (Functor.congr_obj hw ⟨y.1, ⟨hy, y.2⟩⟩).symm :=
      Functor.congr_hom hw f₀
    rw [hmap]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  · simp only [hy, dite_false]; rfl

/-- Cocartesian decomposition in `CategoryTheory.Cat` of a category $T$ covered by two full
subcategories $P_1, P_2$ that are each downward-closed under morphisms in $T$: $(P_1 \sqcap
P_2).\mathrm{FullSubcategory}$ pushes out along $P_1$ and $P_2$ to $T$. -/
theorem isPushout_cat_of_cover
    (hcover : ∀ x : T, P₁ x ∨ P₂ x)
    (h12 : ∀ ⦃x y : T⦄, (x ⟶ y) → P₁ y → P₁ x)
    (h21 : ∀ ⦃x y : T⦄, (x ⟶ y) → P₂ y → P₂ x) :
    IsPushout
      (ιOfLE (inf_le_left : P₁ ⊓ P₂ ≤ P₁)).toCatHom
      (ιOfLE (inf_le_right : P₁ ⊓ P₂ ≤ P₂)).toCatHom
      P₁.ι.toCatHom P₂.ι.toCatHom := by
  refine IsPushout.of_isColimit' ⟨rfl⟩ ?_
  refine PushoutCocone.IsColimit.mk _
    (fun s ↦ (glueFunctorCat P₁ P₂ hcover h12 h21 s.inl.toFunctor s.inr.toFunctor
      (congrArg Cat.Hom.toFunctor s.condition)).toCatHom)
    (fun s ↦ Cat.ext (ι_comp_glueFunctorCat_left P₁ P₂ hcover h12 h21
      s.inl.toFunctor s.inr.toFunctor (congrArg Cat.Hom.toFunctor s.condition)))
    (fun s ↦ Cat.ext (ι_comp_glueFunctorCat_right P₁ P₂ hcover h12 h21
      s.inl.toFunctor s.inr.toFunctor (congrArg Cat.Hom.toFunctor s.condition)))
    (fun s m hm₁ hm₂ ↦ Cat.ext ?_)
  have hm₁' : P₁.ι ⋙ m.toFunctor = s.inl.toFunctor := congrArg Cat.Hom.toFunctor hm₁
  have hm₂' : P₂.ι ⋙ m.toFunctor = s.inr.toFunctor := congrArg Cat.Hom.toFunctor hm₂
  let G := glueFunctorCat P₁ P₂ hcover h12 h21 s.inl.toFunctor s.inr.toFunctor
    (congrArg Cat.Hom.toFunctor s.condition)
  have hG₁ : P₁.ι ⋙ G = s.inl.toFunctor :=
    ι_comp_glueFunctorCat_left P₁ P₂ hcover h12 h21 s.inl.toFunctor s.inr.toFunctor _
  have hG₂ : P₂.ι ⋙ G = s.inr.toFunctor :=
    ι_comp_glueFunctorCat_right P₁ P₂ hcover h12 h21 s.inl.toFunctor s.inr.toFunctor _
  refine Functor.ext (fun x ↦ ?_) (fun {x y} f ↦ ?_)
  · rcases hcover x with hx₁ | hx₂
    · exact Functor.congr_obj (hm₁'.trans hG₁.symm) ⟨x, hx₁⟩
    · exact Functor.congr_obj (hm₂'.trans hG₂.symm) ⟨x, hx₂⟩
  · rcases hcover y with hy₁ | hy₂
    · exact Functor.congr_hom (hm₁'.trans hG₁.symm) (homMk (X := ⟨x, h12 f hy₁⟩) (Y := ⟨y, hy₁⟩) f)
    · exact Functor.congr_hom (hm₂'.trans hG₂.symm) (homMk (X := ⟨x, h21 f hy₂⟩) (Y := ⟨y, hy₂⟩) f)

end CategoryTheory.ObjectProperty

end CatPushout

section CoverColimitAndLimit

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.ObjectProperty

variable {T : Type u₁} [Category.{v₁} T] {E : Type u₂} [Category.{v₂} E]
  (P₁ P₂ : ObjectProperty T)

/-- Comparison morphism $\mathrm{colim}_{(P_1 \sqcap P_2)} h \to \mathrm{colim}_{P_1} h$ between
full-subcategory colimits induced by $P_1 \sqcap P_2 \le P_1$. -/
noncomputable def colimitPreInfLeft (h : T ⥤ E)
    [HasColimit ((P₁ ⊓ P₂).ι ⋙ h)] [HasColimit (P₁.ι ⋙ h)] :
    colimit ((P₁ ⊓ P₂).ι ⋙ h) ⟶ colimit (P₁.ι ⋙ h) :=
  colimit.desc ((P₁ ⊓ P₂).ι ⋙ h) ⟨colimit (P₁.ι ⋙ h),
    ⟨fun x ↦ colimit.ι (P₁.ι ⋙ h) ⟨x.1, x.2.1⟩, fun {x y} f ↦ by
      dsimp; rw [Category.comp_id]
      exact colimit.w (P₁.ι ⋙ h) (homMk (X := ⟨x.1, x.2.1⟩) (Y := ⟨y.1, y.2.1⟩) f.hom)⟩⟩

/-- Untagged definitional unfolding of `CategoryTheory.ObjectProperty.colimitPreInfLeft`. -/
lemma colimitPreInfLeft_def (h : T ⥤ E)
    [HasColimit ((P₁ ⊓ P₂).ι ⋙ h)] [HasColimit (P₁.ι ⋙ h)] :
    colimitPreInfLeft P₁ P₂ h = colimit.desc ((P₁ ⊓ P₂).ι ⋙ h) ⟨colimit (P₁.ι ⋙ h),
      ⟨fun x ↦ colimit.ι (P₁.ι ⋙ h) ⟨x.1, x.2.1⟩, fun {x y} f ↦ by
        dsimp; rw [Category.comp_id]
        exact colimit.w (P₁.ι ⋙ h) (homMk (X := ⟨x.1, x.2.1⟩) (Y := ⟨y.1, y.2.1⟩) f.hom)⟩⟩ := rfl

/-- Comparison morphism $\mathrm{colim}_{(P_1 \sqcap P_2)} h \to \mathrm{colim}_{P_2} h$ between
full-subcategory colimits induced by $P_1 \sqcap P_2 \le P_2$. -/
noncomputable def colimitPreInfRight (h : T ⥤ E)
    [HasColimit ((P₁ ⊓ P₂).ι ⋙ h)] [HasColimit (P₂.ι ⋙ h)] :
    colimit ((P₁ ⊓ P₂).ι ⋙ h) ⟶ colimit (P₂.ι ⋙ h) :=
  colimit.desc ((P₁ ⊓ P₂).ι ⋙ h) ⟨colimit (P₂.ι ⋙ h),
    ⟨fun x ↦ colimit.ι (P₂.ι ⋙ h) ⟨x.1, x.2.2⟩, fun {x y} f ↦ by
      dsimp; rw [Category.comp_id]
      exact colimit.w (P₂.ι ⋙ h) (homMk (X := ⟨x.1, x.2.2⟩) (Y := ⟨y.1, y.2.2⟩) f.hom)⟩⟩

/-- Untagged definitional unfolding of `CategoryTheory.ObjectProperty.colimitPreInfRight`. -/
lemma colimitPreInfRight_def (h : T ⥤ E)
    [HasColimit ((P₁ ⊓ P₂).ι ⋙ h)] [HasColimit (P₂.ι ⋙ h)] :
    colimitPreInfRight P₁ P₂ h = colimit.desc ((P₁ ⊓ P₂).ι ⋙ h) ⟨colimit (P₂.ι ⋙ h),
      ⟨fun x ↦ colimit.ι (P₂.ι ⋙ h) ⟨x.1, x.2.2⟩, fun {x y} f ↦ by
        dsimp; rw [Category.comp_id]
        exact colimit.w (P₂.ι ⋙ h) (homMk (X := ⟨x.1, x.2.2⟩) (Y := ⟨y.1, y.2.2⟩) f.hom)⟩⟩ := rfl

/-- Action of `CategoryTheory.ObjectProperty.colimitPreInfLeft` on cocone injections over
`P₁ ⊓ P₂`. -/
@[reassoc (attr := simp), grind =]
lemma ι_colimitPreInfLeft (h : T ⥤ E)
    [HasColimit ((P₁ ⊓ P₂).ι ⋙ h)] [HasColimit (P₁.ι ⋙ h)]
    (x : (P₁ ⊓ P₂).FullSubcategory) :
    colimit.ι ((P₁ ⊓ P₂).ι ⋙ h) x ≫ colimitPreInfLeft P₁ P₂ h =
      colimit.ι (P₁.ι ⋙ h) ⟨x.1, x.2.1⟩ :=
  colimit.ι_desc _ _

/-- Action of `CategoryTheory.ObjectProperty.colimitPreInfRight` on cocone injections over
`P₁ ⊓ P₂`. -/
@[reassoc (attr := simp), grind =]
lemma ι_colimitPreInfRight (h : T ⥤ E)
    [HasColimit ((P₁ ⊓ P₂).ι ⋙ h)] [HasColimit (P₂.ι ⋙ h)]
    (x : (P₁ ⊓ P₂).FullSubcategory) :
    colimit.ι ((P₁ ⊓ P₂).ι ⋙ h) x ≫ colimitPreInfRight P₁ P₂ h =
      colimit.ι (P₂.ι ⋙ h) ⟨x.1, x.2.2⟩ :=
  colimit.ι_desc _ _

private noncomputable def coverDescApp (hcover : ∀ x : T, P₁ x ∨ P₂ x) (h : T ⥤ E)
    [HasColimit ((P₁ ⊓ P₂).ι ⋙ h)] [HasColimit (P₁.ι ⋙ h)] [HasColimit (P₂.ι ⋙ h)]
    (s : PushoutCocone (colimitPreInfLeft P₁ P₂ h) (colimitPreInfRight P₁ P₂ h))
    (x : T) : h.obj x ⟶ s.pt := by
  classical
  exact if hx : P₁ x then colimit.ι (P₁.ι ⋙ h) ⟨x, hx⟩ ≫ s.inl
    else colimit.ι (P₂.ι ⋙ h) ⟨x, (hcover x).resolve_left hx⟩ ≫ s.inr

private lemma coverDescApp_pos (hcover : ∀ x : T, P₁ x ∨ P₂ x) (h : T ⥤ E)
    [HasColimit ((P₁ ⊓ P₂).ι ⋙ h)] [HasColimit (P₁.ι ⋙ h)] [HasColimit (P₂.ι ⋙ h)]
    (s : PushoutCocone (colimitPreInfLeft P₁ P₂ h) (colimitPreInfRight P₁ P₂ h))
    {x : T} (hx : P₁ x) :
    coverDescApp P₁ P₂ hcover h s x = colimit.ι (P₁.ι ⋙ h) ⟨x, hx⟩ ≫ s.inl := by
  classical simp [coverDescApp, hx]

private lemma coverDescApp_right (hcover : ∀ x : T, P₁ x ∨ P₂ x) (h : T ⥤ E)
    [HasColimit ((P₁ ⊓ P₂).ι ⋙ h)] [HasColimit (P₁.ι ⋙ h)] [HasColimit (P₂.ι ⋙ h)]
    (s : PushoutCocone (colimitPreInfLeft P₁ P₂ h) (colimitPreInfRight P₁ P₂ h))
    {x : T} (hx₂ : P₂ x) :
    coverDescApp P₁ P₂ hcover h s x = colimit.ι (P₂.ι ⋙ h) ⟨x, hx₂⟩ ≫ s.inr := by
  classical
  dsimp only [coverDescApp]
  by_cases hx₁ : P₁ x
  · simp only [hx₁, dite_true]
    simpa using colimit.ι ((P₁ ⊓ P₂).ι ⋙ h) ⟨x, ⟨hx₁, hx₂⟩⟩ ≫= s.condition
  · simp [hx₁]

@[simps]
private noncomputable def coverDescCocone (hcover : ∀ x : T, P₁ x ∨ P₂ x)
    (h12 : ∀ ⦃x y : T⦄, (x ⟶ y) → P₁ y → P₁ x)
    (h21 : ∀ ⦃x y : T⦄, (x ⟶ y) → P₂ y → P₂ x) (h : T ⥤ E)
    [HasColimit ((P₁ ⊓ P₂).ι ⋙ h)] [HasColimit (P₁.ι ⋙ h)] [HasColimit (P₂.ι ⋙ h)]
    (s : PushoutCocone (colimitPreInfLeft P₁ P₂ h) (colimitPreInfRight P₁ P₂ h)) :
    Cocone h where
  pt := s.pt
  ι :=
    { app := coverDescApp P₁ P₂ hcover h s
      naturality := fun {x y} f ↦ by
        dsimp; rw [Category.comp_id]
        rcases hcover y with hy₁ | hy₂
        · have hx₁ : P₁ x := h12 f hy₁
          rw [coverDescApp_pos P₁ P₂ hcover h s hx₁, coverDescApp_pos P₁ P₂ hcover h s hy₁]
          exact colimit.w_assoc (P₁.ι ⋙ h) (homMk (X := ⟨x, hx₁⟩) (Y := ⟨y, hy₁⟩) f) s.inl
        · have hx₂ : P₂ x := h21 f hy₂
          rw [coverDescApp_right P₁ P₂ hcover h s hx₂, coverDescApp_right P₁ P₂ hcover h s hy₂]
          exact colimit.w_assoc (P₂.ι ⋙ h) (homMk (X := ⟨x, hx₂⟩) (Y := ⟨y, hy₂⟩) f) s.inr }

/-- Pushout decomposition of colimits over a category $T$ covered by two downward-closed full
subcategories $P_1, P_2$: for any diagram $h : T \to E$ whose restrictions to $P_1 \sqcap P_2$,
$P_1$, $P_2$, and $T$ admit colimits, the square of colimit comparison morphisms is a pushout
square in $E$. -/
theorem isPushout_colimit_of_cover
    (hcover : ∀ x : T, P₁ x ∨ P₂ x)
    (h12 : ∀ ⦃x y : T⦄, (x ⟶ y) → P₁ y → P₁ x)
    (h21 : ∀ ⦃x y : T⦄, (x ⟶ y) → P₂ y → P₂ x) (h : T ⥤ E)
    [HasColimit ((P₁ ⊓ P₂).ι ⋙ h)] [HasColimit (P₁.ι ⋙ h)]
    [HasColimit (P₂.ι ⋙ h)] [HasColimit h] :
    IsPushout
      (colimitPreInfLeft P₁ P₂ h) (colimitPreInfRight P₁ P₂ h)
      (colimit.pre h P₁.ι) (colimit.pre h P₂.ι) := by
  have hw : colimitPreInfLeft P₁ P₂ h ≫ colimit.pre h P₁.ι =
      colimitPreInfRight P₁ P₂ h ≫ colimit.pre h P₂.ι := by
    apply colimit.hom_ext; intro x; simp
  refine IsPushout.of_isColimit' ⟨hw⟩ ?_
  refine PushoutCocone.IsColimit.mk _
    (fun s ↦ colimit.desc h (coverDescCocone P₁ P₂ hcover h12 h21 h s))
    (fun s ↦ colimit.hom_ext fun x ↦ ?_)
    (fun s ↦ colimit.hom_ext fun x ↦ ?_)
    (fun s m hm₁ hm₂ ↦ colimit.hom_ext fun x ↦ ?_)
  · change colimit.ι (P₁.ι ⋙ h) x ≫ colimit.pre h P₁.ι ≫
        colimit.desc h (coverDescCocone P₁ P₂ hcover h12 h21 h s) =
      colimit.ι (P₁.ι ⋙ h) x ≫ s.inl
    rw [colimit.ι_pre_assoc, colimit.ι_desc]
    exact coverDescApp_pos P₁ P₂ hcover h s x.2
  · change colimit.ι (P₂.ι ⋙ h) x ≫ colimit.pre h P₂.ι ≫
        colimit.desc h (coverDescCocone P₁ P₂ hcover h12 h21 h s) =
      colimit.ι (P₂.ι ⋙ h) x ≫ s.inr
    rw [colimit.ι_pre_assoc, colimit.ι_desc]
    exact coverDescApp_right P₁ P₂ hcover h s x.2
  · change colimit.ι h x ≫ m =
      colimit.ι h x ≫ colimit.desc h (coverDescCocone P₁ P₂ hcover h12 h21 h s)
    rw [colimit.ι_desc]; dsimp [coverDescCocone]
    rcases hcover x with hx₁ | hx₂
    · rw [coverDescApp_pos P₁ P₂ hcover h s hx₁, ← hm₁, colimit.ι_pre_assoc]; rfl
    · rw [coverDescApp_right P₁ P₂ hcover h s hx₂, ← hm₂, colimit.ι_pre_assoc]; rfl

/-- Comparison morphism $\lim_{P_1^{\mathrm{op}}} h \to \lim_{(P_1 \sqcap P_2)^{\mathrm{op}}} h$
between opposite full-subcategory limits induced by $P_1 \sqcap P_2 \le P_1$. -/
noncomputable def limitPreInfLeft (h : Tᵒᵖ ⥤ E)
    [HasLimit ((P₁ ⊓ P₂).ι.op ⋙ h)] [HasLimit (P₁.ι.op ⋙ h)] :
    limit (P₁.ι.op ⋙ h) ⟶ limit ((P₁ ⊓ P₂).ι.op ⋙ h) :=
  limit.lift ((P₁ ⊓ P₂).ι.op ⋙ h) ⟨limit (P₁.ι.op ⋙ h),
    ⟨fun x ↦ limit.π (P₁.ι.op ⋙ h) (Opposite.op ⟨(Opposite.unop x).1, (Opposite.unop x).2.1⟩),
      fun {x y} f ↦ by
        rcases x with ⟨x⟩; rcases y with ⟨y⟩; dsimp; rw [Category.id_comp]
        exact (limit.w (P₁.ι.op ⋙ h)
          (homMk (X := ⟨y.1, y.2.1⟩) (Y := ⟨x.1, x.2.1⟩) f.unop.hom).op).symm⟩⟩

/-- Untagged definitional unfolding of `CategoryTheory.ObjectProperty.limitPreInfLeft`. -/
lemma limitPreInfLeft_def (h : Tᵒᵖ ⥤ E)
    [HasLimit ((P₁ ⊓ P₂).ι.op ⋙ h)] [HasLimit (P₁.ι.op ⋙ h)] :
    limitPreInfLeft P₁ P₂ h = limit.lift ((P₁ ⊓ P₂).ι.op ⋙ h) ⟨limit (P₁.ι.op ⋙ h),
      ⟨fun x ↦ limit.π (P₁.ι.op ⋙ h) (Opposite.op ⟨(Opposite.unop x).1, (Opposite.unop x).2.1⟩),
        fun {x y} f ↦ by
          rcases x with ⟨x⟩; rcases y with ⟨y⟩; dsimp; rw [Category.id_comp]
          exact (limit.w (P₁.ι.op ⋙ h)
            (homMk (X := ⟨y.1, y.2.1⟩) (Y := ⟨x.1, x.2.1⟩) f.unop.hom).op).symm⟩⟩ := rfl

/-- Comparison morphism $\lim_{P_2^{\mathrm{op}}} h \to \lim_{(P_1 \sqcap P_2)^{\mathrm{op}}} h$
between opposite full-subcategory limits induced by $P_1 \sqcap P_2 \le P_2$. -/
noncomputable def limitPreInfRight (h : Tᵒᵖ ⥤ E)
    [HasLimit ((P₁ ⊓ P₂).ι.op ⋙ h)] [HasLimit (P₂.ι.op ⋙ h)] :
    limit (P₂.ι.op ⋙ h) ⟶ limit ((P₁ ⊓ P₂).ι.op ⋙ h) :=
  limit.lift ((P₁ ⊓ P₂).ι.op ⋙ h) ⟨limit (P₂.ι.op ⋙ h),
    ⟨fun x ↦ limit.π (P₂.ι.op ⋙ h) (Opposite.op ⟨(Opposite.unop x).1, (Opposite.unop x).2.2⟩),
      fun {x y} f ↦ by
        rcases x with ⟨x⟩; rcases y with ⟨y⟩; dsimp; rw [Category.id_comp]
        exact (limit.w (P₂.ι.op ⋙ h)
          (homMk (X := ⟨y.1, y.2.2⟩) (Y := ⟨x.1, x.2.2⟩) f.unop.hom).op).symm⟩⟩

/-- Untagged definitional unfolding of `CategoryTheory.ObjectProperty.limitPreInfRight`. -/
lemma limitPreInfRight_def (h : Tᵒᵖ ⥤ E)
    [HasLimit ((P₁ ⊓ P₂).ι.op ⋙ h)] [HasLimit (P₂.ι.op ⋙ h)] :
    limitPreInfRight P₁ P₂ h = limit.lift ((P₁ ⊓ P₂).ι.op ⋙ h) ⟨limit (P₂.ι.op ⋙ h),
      ⟨fun x ↦ limit.π (P₂.ι.op ⋙ h) (Opposite.op ⟨(Opposite.unop x).1, (Opposite.unop x).2.2⟩),
        fun {x y} f ↦ by
          rcases x with ⟨x⟩; rcases y with ⟨y⟩; dsimp; rw [Category.id_comp]
          exact (limit.w (P₂.ι.op ⋙ h)
            (homMk (X := ⟨y.1, y.2.2⟩) (Y := ⟨x.1, x.2.2⟩) f.unop.hom).op).symm⟩⟩ := rfl

/-- Action of `CategoryTheory.ObjectProperty.limitPreInfLeft` on cone projections over
`(P₁ ⊓ P₂)ᵒᵖ`. -/
@[reassoc (attr := simp), grind =]
lemma limitPreInfLeft_π (h : Tᵒᵖ ⥤ E)
    [HasLimit ((P₁ ⊓ P₂).ι.op ⋙ h)] [HasLimit (P₁.ι.op ⋙ h)]
    (x : (P₁ ⊓ P₂).FullSubcategory) :
    limitPreInfLeft P₁ P₂ h ≫ limit.π ((P₁ ⊓ P₂).ι.op ⋙ h) (Opposite.op x) =
      limit.π (P₁.ι.op ⋙ h) (Opposite.op ⟨x.1, x.2.1⟩) :=
  limit.lift_π _ _

/-- Action of `CategoryTheory.ObjectProperty.limitPreInfRight` on cone projections over
`(P₁ ⊓ P₂)ᵒᵖ`. -/
@[reassoc (attr := simp), grind =]
lemma limitPreInfRight_π (h : Tᵒᵖ ⥤ E)
    [HasLimit ((P₁ ⊓ P₂).ι.op ⋙ h)] [HasLimit (P₂.ι.op ⋙ h)]
    (x : (P₁ ⊓ P₂).FullSubcategory) :
    limitPreInfRight P₁ P₂ h ≫ limit.π ((P₁ ⊓ P₂).ι.op ⋙ h) (Opposite.op x) =
      limit.π (P₂.ι.op ⋙ h) (Opposite.op ⟨x.1, x.2.2⟩) :=
  limit.lift_π _ _

private noncomputable def coverLiftApp (hcover : ∀ x : T, P₁ x ∨ P₂ x) (h : Tᵒᵖ ⥤ E)
    [HasLimit ((P₁ ⊓ P₂).ι.op ⋙ h)] [HasLimit (P₁.ι.op ⋙ h)] [HasLimit (P₂.ι.op ⋙ h)]
    (s : PullbackCone (limitPreInfLeft P₁ P₂ h) (limitPreInfRight P₁ P₂ h))
    (x : Tᵒᵖ) : s.pt ⟶ h.obj x := by
  classical
  exact if hx : P₁ (Opposite.unop x) then
    s.fst ≫ limit.π (P₁.ι.op ⋙ h) (Opposite.op ⟨Opposite.unop x, hx⟩)
  else
    s.snd ≫ limit.π (P₂.ι.op ⋙ h)
      (Opposite.op ⟨Opposite.unop x, (hcover (Opposite.unop x)).resolve_left hx⟩)

private lemma coverLiftApp_pos (hcover : ∀ x : T, P₁ x ∨ P₂ x) (h : Tᵒᵖ ⥤ E)
    [HasLimit ((P₁ ⊓ P₂).ι.op ⋙ h)] [HasLimit (P₁.ι.op ⋙ h)] [HasLimit (P₂.ι.op ⋙ h)]
    (s : PullbackCone (limitPreInfLeft P₁ P₂ h) (limitPreInfRight P₁ P₂ h))
    {x : T} (hx : P₁ x) :
    coverLiftApp P₁ P₂ hcover h s (Opposite.op x) =
      s.fst ≫ limit.π (P₁.ι.op ⋙ h) (Opposite.op ⟨x, hx⟩) := by
  classical simp [coverLiftApp, hx]

private lemma coverLiftApp_right (hcover : ∀ x : T, P₁ x ∨ P₂ x) (h : Tᵒᵖ ⥤ E)
    [HasLimit ((P₁ ⊓ P₂).ι.op ⋙ h)] [HasLimit (P₁.ι.op ⋙ h)] [HasLimit (P₂.ι.op ⋙ h)]
    (s : PullbackCone (limitPreInfLeft P₁ P₂ h) (limitPreInfRight P₁ P₂ h))
    {x : T} (hx₂ : P₂ x) :
    coverLiftApp P₁ P₂ hcover h s (Opposite.op x) =
      s.snd ≫ limit.π (P₂.ι.op ⋙ h) (Opposite.op ⟨x, hx₂⟩) := by
  classical
  dsimp only [coverLiftApp]
  by_cases hx₁ : P₁ x
  · simp only [hx₁, dite_true]
    simpa using s.condition =≫ limit.π ((P₁ ⊓ P₂).ι.op ⋙ h) (Opposite.op ⟨x, ⟨hx₁, hx₂⟩⟩)
  · simp [hx₁]

@[simps]
private noncomputable def coverLiftCone (hcover : ∀ x : T, P₁ x ∨ P₂ x)
    (h12 : ∀ ⦃x y : T⦄, (x ⟶ y) → P₁ y → P₁ x)
    (h21 : ∀ ⦃x y : T⦄, (x ⟶ y) → P₂ y → P₂ x) (h : Tᵒᵖ ⥤ E)
    [HasLimit ((P₁ ⊓ P₂).ι.op ⋙ h)] [HasLimit (P₁.ι.op ⋙ h)] [HasLimit (P₂.ι.op ⋙ h)]
    (s : PullbackCone (limitPreInfLeft P₁ P₂ h) (limitPreInfRight P₁ P₂ h)) :
    Cone h where
  pt := s.pt
  π :=
    { app := coverLiftApp P₁ P₂ hcover h s
      naturality := fun {x y} f ↦ by
        rcases x with ⟨x⟩; rcases y with ⟨y⟩; dsimp; rw [Category.id_comp]
        rcases hcover x with hx₁ | hx₂
        · have hy₁ : P₁ y := h12 f.unop hx₁
          rw [coverLiftApp_pos P₁ P₂ hcover h s hx₁, coverLiftApp_pos P₁ P₂ hcover h s hy₁,
            Category.assoc]
          congr 1
          exact (limit.w (P₁.ι.op ⋙ h) (homMk (X := ⟨y, hy₁⟩) (Y := ⟨x, hx₁⟩) f.unop).op).symm
        · have hy₂ : P₂ y := h21 f.unop hx₂
          rw [coverLiftApp_right P₁ P₂ hcover h s hx₂, coverLiftApp_right P₁ P₂ hcover h s hy₂,
            Category.assoc]
          congr 1
          exact (limit.w (P₂.ι.op ⋙ h) (homMk (X := ⟨y, hy₂⟩) (Y := ⟨x, hx₂⟩) f.unop).op).symm }

/-- Pullback decomposition of limits over $T^{\mathrm{op}}$ when $T$ is covered by two
downward-closed full subcategories $P_1, P_2$: for any diagram $h : T^{\mathrm{op}} \to E$ whose
restrictions admit limits, the square of limit comparison morphisms is a pullback square in $E$. -/
theorem isPullback_limit_of_cover
    (hcover : ∀ x : T, P₁ x ∨ P₂ x)
    (h12 : ∀ ⦃x y : T⦄, (x ⟶ y) → P₁ y → P₁ x)
    (h21 : ∀ ⦃x y : T⦄, (x ⟶ y) → P₂ y → P₂ x) (h : Tᵒᵖ ⥤ E)
    [HasLimit ((P₁ ⊓ P₂).ι.op ⋙ h)] [HasLimit (P₁.ι.op ⋙ h)]
    [HasLimit (P₂.ι.op ⋙ h)] [HasLimit h] :
    IsPullback
      (limit.pre h P₁.ι.op) (limit.pre h P₂.ι.op)
      (limitPreInfLeft P₁ P₂ h) (limitPreInfRight P₁ P₂ h) := by
  have hw : limit.pre h P₁.ι.op ≫ limitPreInfLeft P₁ P₂ h =
      limit.pre h P₂.ι.op ≫ limitPreInfRight P₁ P₂ h := by
    apply limit.hom_ext; intro x; rcases x with ⟨x⟩; simp
  refine IsPullback.of_isLimit' ⟨hw⟩ ?_
  refine PullbackCone.IsLimit.mk _
    (fun s ↦ limit.lift h (coverLiftCone P₁ P₂ hcover h12 h21 h s))
    (fun s ↦ limit.hom_ext fun x ↦ ?_)
    (fun s ↦ limit.hom_ext fun x ↦ ?_)
    (fun s m hm₁ hm₂ ↦ limit.hom_ext fun x ↦ ?_)
  · rcases x with ⟨x⟩
    change (limit.lift h (coverLiftCone P₁ P₂ hcover h12 h21 h s) ≫ limit.pre h P₁.ι.op) ≫
        limit.π (P₁.ι.op ⋙ h) (Opposite.op x) =
      s.fst ≫ limit.π (P₁.ι.op ⋙ h) (Opposite.op x)
    rw [Category.assoc, limit.pre_π, limit.lift_π]
    exact coverLiftApp_pos P₁ P₂ hcover h s x.2
  · rcases x with ⟨x⟩
    change (limit.lift h (coverLiftCone P₁ P₂ hcover h12 h21 h s) ≫ limit.pre h P₂.ι.op) ≫
        limit.π (P₂.ι.op ⋙ h) (Opposite.op x) =
      s.snd ≫ limit.π (P₂.ι.op ⋙ h) (Opposite.op x)
    rw [Category.assoc, limit.pre_π, limit.lift_π]
    exact coverLiftApp_right P₁ P₂ hcover h s x.2
  · rcases x with ⟨x⟩
    change m ≫ limit.π h (Opposite.op x) =
      limit.lift h (coverLiftCone P₁ P₂ hcover h12 h21 h s) ≫ limit.π h (Opposite.op x)
    rw [limit.lift_π]; dsimp [coverLiftCone]
    rcases hcover x with hx₁ | hx₂
    · rw [coverLiftApp_pos P₁ P₂ hcover h s hx₁, ← hm₁, Category.assoc, limit.pre_π]; rfl
    · rw [coverLiftApp_right P₁ P₂ hcover h s hx₂, ← hm₂, Category.assoc, limit.pre_π]; rfl

end CategoryTheory.ObjectProperty

end CoverColimitAndLimit
