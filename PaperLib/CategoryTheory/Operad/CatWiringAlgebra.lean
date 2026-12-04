module

public import PaperLib.CategoryTheory.Operad.CatWiringOperad

/-!
# Equivalence Between Category Wiring Algebras and Small Categories

This module establishes the categorical equivalence
`CategoryTheory.catWiringAlgEquivSmallCatOn : CatWiringAlg.{u, v} O ≌ SmallCatOn.{u, v} O`
between planar algebras of `CatWiringOperad O` in `OfMonoidal (Type v)` and small category
structures with object type `O`, together with the nontrivial two-object witness
`CategoryTheory.twoPointCatWiringAlg` on `Bool`.

## Main declarations

- `CategoryTheory.algToSmallCatOn`: converts a `CatWiringAlg.{u, v} O` into a `SmallCatOn.{u, v} O`.
- `CategoryTheory.smallCatOnToAlg`: converts a `SmallCatOn.{u, v} O` into a `CatWiringAlg.{u, v} O`.
- `CategoryTheory.algToSmallCatOn_roundtrip`: strict roundtrip identity
  `smallCatOnToAlg (algToSmallCatOn A) = A`.
- `CategoryTheory.catWiringAlgEquivSmallCatOn`: equivalence of categories
  `CatWiringAlg.{u, v} O ≌ SmallCatOn.{u, v} O`.
- `CategoryTheory.twoPointHom`, `CategoryTheory.twoPointSmallCatOn`,
  `CategoryTheory.twoPointCatWiringAlg`, `CategoryTheory.twoPointCatWiringAlg_nontrivial`:
  non-degenerate two-object witness on `Bool`.

## Axioms

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero new axioms.
-/

@[expose] public section

namespace CategoryTheory

universe u v

open MonoidalCategory PlanarMulticategory

section CatWiringAlgebras

private lemma chainHom_eq {O : Type u} {xs : List (CatWiringOperad O)} {p : CatWiringOperad O}
    (a b : PlanarMulticategory.Hom xs p) : a = b := by
  rcases a with ⟨⟨ha⟩⟩
  rcases b with ⟨⟨hb⟩⟩
  rfl

private lemma cwEqToHomCompHeq {C : Type*} [Category C] {X Y Z : C} (h : X = Y) (f : Y ⟶ Z) :
    eqToHom h ≫ f ≍ f := by
  subst h; simp

private lemma cwCompHeqOfHeq {C : Type*} [Category C] {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (hf : f₁ ≍ f₂)
    (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) (hg : g₁ ≍ g₂) :
    (f₁ ≫ g₁) ≍ (f₂ ≫ g₂) := by
  subst hX hY hZ
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

private lemma act_congrProfile_heq {O : Type u} (A : CatWiringAlg.{u, v} O)
    {xs₁ xs₂ : List (CatWiringOperad O)} {p : CatWiringOperad O}
    (h : xs₁ = xs₂) (u₁ : PlanarMulticategory.Hom xs₁ p) (u₂ : PlanarMulticategory.Hom xs₂ p)
    (hu : PlanarMulticategory.congrProfile h u₁ = u₂) :
    A.act u₁ ≍ A.act u₂ := by
  have harg :
      ∀ {l₁ l₂ : List (CatWiringOperad O)} (hl : l₁ = l₂)
        (a₁ : PlanarMulticategory.Hom l₁ p) (a₂ : PlanarMulticategory.Hom l₂ p),
        a₁ ≍ a₂ → A.act a₁ ≍ A.act a₂ := by
    rintro l₁ _ rfl a₁ a₂ ha
    obtain rfl := eq_of_heq ha
    rfl
  have h1 := (PlanarMulticategory.congrProfile_heq_self (C := CatWiringOperad O) h u₁).symm
  rw [hu] at h1
  exact harg h u₁ u₂ h1

private lemma familyTensorHom_singleton_heq
    {xs : List (OfMonoidal (Type v))} {Y : OfMonoidal (Type v)}
    (g : OfMonoidal.MonoidalHom (Type v) xs Y) :
    OfMonoidal.familyTensorHom (C := Type v) (.singleton g) ≍ g := by
  rw [OfMonoidal.familyTensorHom_singleton]
  exact cwEqToHomCompHeq _ g

private lemma familyTensorHom_cons_singleton_heq
    {xs₁ xs₂ : List (OfMonoidal (Type v))} {Y₁ Y₂ : OfMonoidal (Type v)}
    (f₁ : OfMonoidal.MonoidalHom (Type v) xs₁ Y₁)
    (f₂ : OfMonoidal.MonoidalHom (Type v) xs₂ Y₂) :
    OfMonoidal.familyTensorHom (C := Type v) (.cons f₁ (.singleton f₂)) ≍
      (tensorListAppendIso (OfMonoidal.toList xs₁) (OfMonoidal.toList xs₂)).inv ≫
        (f₁ ⊗ₘ f₂) := by
  rw [OfMonoidal.familyTensorHom_cons_cons, OfMonoidal.familyTensorHom_singleton]
  have haux :
      ∀ (inp : List (OfMonoidal (Type v))) (hin : inp = xs₂)
        (inpAll : List (OfMonoidal (Type v))) (hinAll : inpAll = xs₁ ++ inp)
        (g : tensorList (OfMonoidal.toList inp) ⟶ Y₂.as)
        (_ : g = eqToHom (congrArg tensorList (congrArg OfMonoidal.toList hin)) ≫ f₂),
        eqToHom (congrArg tensorList
          ((congrArg OfMonoidal.toList hinAll).trans (OfMonoidal.toList_append xs₁ inp))) ≫
          (tensorListAppendIso (OfMonoidal.toList xs₁) (OfMonoidal.toList inp)).inv ≫
          (f₁ ⊗ₘ g) ≍
        (tensorListAppendIso (OfMonoidal.toList xs₁) (OfMonoidal.toList xs₂)).inv ≫
          (f₁ ⊗ₘ f₂) := by
    rintro inp rfl inpAll rfl g rfl
    refine (cwEqToHomCompHeq _ _).trans ?_
    simp only [eqToHom_refl, Category.id_comp]
    rfl
  exact haux _ (PlanarMorFamily.inputs_singleton f₂) _
    (PlanarMorFamily.inputs_cons f₁ (.singleton f₂)) _ rfl

private lemma eval_ofMonoidal_comp_heq
    {ys : List (OfMonoidal (Type v))} {Z : OfMonoidal (Type v)}
    (p : PlanarMorFamily (OfMonoidal.MonoidalHom (Type v)) ys)
    {l_in : List (Type v)} (hl : OfMonoidal.toList p.inputs = l_in)
    (g : tensorList (OfMonoidal.toList ys) ⟶ Z.as)
    (f : tensorList l_in ⟶ tensorList (OfMonoidal.toList ys))
    (hf : OfMonoidal.familyTensorHom (C := Type v) p ≍ f) :
    PlanarMulticategory.comp g p ≍ f ≫ g := by
  have haux :
      ∀ {X₁ X₂ : Type v} (hX : X₁ = X₂)
        (a : X₁ ⟶ tensorList (OfMonoidal.toList ys))
        (b : X₂ ⟶ tensorList (OfMonoidal.toList ys)),
        a ≍ b → a ≫ g ≍ b ≫ g := by
    rintro X₁ _ rfl a b hab
    obtain rfl := eq_of_heq hab
    rfl
  exact haux (congrArg tensorList hl) _ _ hf

private lemma comp_cons_singleton_id_left {Y₀ Y₁ : OfMonoidal (Type v)}
    {xs₀ xs₁ : List (OfMonoidal (Type v))}
    (h₀ : OfMonoidal.toList xs₀ = []) (h₁ : OfMonoidal.toList xs₁ = [Y₁.as])
    (g₀ : PlanarMulticategory.Hom (C := OfMonoidal (Type v)) xs₀ Y₀)
    (g₁ : PlanarMulticategory.Hom (C := OfMonoidal (Type v)) xs₁ Y₁) (hg₁ : g₁ ≍ 𝟙 Y₁.as)
    (m : (Y₀.as × Y₁.as) ⟶ Y₁.as)
    (hm_eq : 𝟙 Y₁.as ≍ PlanarMulticategory.comp
      (m : tensorList (OfMonoidal.toList [Y₀, Y₁]) ⟶ Y₁.as) (.cons g₀ (.singleton g₁)))
    (f : Y₁.as) :
    TypeCat.Hom.hom m
      (TypeCat.Hom.hom (eqToHom (congrArg tensorList h₀).symm ≫ g₀ :
        PUnit.{v + 1} ⟶ Y₀.as) PUnit.unit, f) = f := by
  have haux :
      ∀ {l₀ l₁ : List (Type v)} (hl₀ : l₀ = []) (hl₁ : l₁ = [Y₁.as])
        (a₀ : tensorList l₀ ⟶ Y₀.as) (a₁ : tensorList l₁ ⟶ Y₁.as) (_ : a₁ ≍ 𝟙 Y₁.as)
        (_ : 𝟙 Y₁.as ≍ ((tensorListAppendIso l₀ l₁).inv ≫ (a₀ ⊗ₘ a₁)) ≫ m),
        TypeCat.Hom.hom m
          (TypeCat.Hom.hom (eqToHom (congrArg tensorList hl₀).symm ≫ a₀ :
            PUnit.{v + 1} ⟶ Y₀.as) PUnit.unit, f) = f := by
    rintro l₀ l₁ rfl rfl a₀ a₁ ha₁ hid
    obtain rfl := eq_of_heq ha₁
    have heq := types_congr_hom (eq_of_heq hid).symm f
    simp only [List.nil_append, tensorList_singleton, tensorListAppendIso_nil] at heq
    exact heq
  have hin : OfMonoidal.toList (.cons g₀ (.singleton g₁) :
      PlanarMorFamily (PlanarMulticategory.Hom (C := OfMonoidal (Type v))) [Y₀, Y₁]).inputs =
      OfMonoidal.toList xs₀ ++ OfMonoidal.toList xs₁ := by
    rw [PlanarMorFamily.inputs_cons, PlanarMorFamily.inputs_singleton, OfMonoidal.toList_append]
  have hfam := eval_ofMonoidal_comp_heq (.cons g₀ (.singleton g₁)) hin m
    ((tensorListAppendIso (OfMonoidal.toList xs₀) (OfMonoidal.toList xs₁)).inv ≫ (g₀ ⊗ₘ g₁))
    (familyTensorHom_cons_singleton_heq g₀ g₁)
  exact haux h₀ h₁ g₀ g₁ hg₁ (hm_eq.trans hfam)

private lemma comp_cons_singleton_id_right {Y₀ Y₁ : OfMonoidal (Type v)}
    {xs₀ xs₁ : List (OfMonoidal (Type v))}
    (h₀ : OfMonoidal.toList xs₀ = [Y₀.as]) (h₁ : OfMonoidal.toList xs₁ = [])
    (g₀ : PlanarMulticategory.Hom (C := OfMonoidal (Type v)) xs₀ Y₀) (hg₀ : g₀ ≍ 𝟙 Y₀.as)
    (g₁ : PlanarMulticategory.Hom (C := OfMonoidal (Type v)) xs₁ Y₁)
    (m : (Y₀.as × Y₁.as) ⟶ Y₀.as)
    (hm_eq : 𝟙 Y₀.as ≍ PlanarMulticategory.comp
      (m : tensorList (OfMonoidal.toList [Y₀, Y₁]) ⟶ Y₀.as) (.cons g₀ (.singleton g₁)))
    (f : Y₀.as) :
    TypeCat.Hom.hom m
      (f, TypeCat.Hom.hom (eqToHom (congrArg tensorList h₁).symm ≫ g₁ :
        PUnit.{v + 1} ⟶ Y₁.as) PUnit.unit) = f := by
  have haux :
      ∀ {l₀ l₁ : List (Type v)} (hl₀ : l₀ = [Y₀.as]) (hl₁ : l₁ = [])
        (a₀ : tensorList l₀ ⟶ Y₀.as) (_ : a₀ ≍ 𝟙 Y₀.as) (a₁ : tensorList l₁ ⟶ Y₁.as)
        (_ : 𝟙 Y₀.as ≍ ((tensorListAppendIso l₀ l₁).inv ≫ (a₀ ⊗ₘ a₁)) ≫ m),
        TypeCat.Hom.hom m
          (f, TypeCat.Hom.hom (eqToHom (congrArg tensorList hl₁).symm ≫ a₁ :
            PUnit.{v + 1} ⟶ Y₁.as) PUnit.unit) = f := by
    rintro l₀ l₁ rfl rfl a₀ ha₀ a₁ hid
    obtain rfl := eq_of_heq ha₀
    have heq := types_congr_hom (eq_of_heq hid).symm f
    simp only [List.singleton_append, tensorList_singleton, tensorListAppendIso_singleton,
      tensorListConsIso_nil] at heq
    exact heq
  have hin : OfMonoidal.toList (.cons g₀ (.singleton g₁) :
      PlanarMorFamily (PlanarMulticategory.Hom (C := OfMonoidal (Type v))) [Y₀, Y₁]).inputs =
      OfMonoidal.toList xs₀ ++ OfMonoidal.toList xs₁ := by
    rw [PlanarMorFamily.inputs_cons, PlanarMorFamily.inputs_singleton, OfMonoidal.toList_append]
  have hfam := eval_ofMonoidal_comp_heq (.cons g₀ (.singleton g₁)) hin m
    ((tensorListAppendIso (OfMonoidal.toList xs₀) (OfMonoidal.toList xs₁)).inv ≫ (g₀ ⊗ₘ g₁))
    (familyTensorHom_cons_singleton_heq g₀ g₁)
  exact haux h₀ h₁ g₀ hg₀ g₁ (hm_eq.trans hfam)

private lemma comp_cons_singleton_assoc_eq {A B C AC BC D : OfMonoidal (Type v)}
    {xsL₀ xsL₁ xsR₀ xsR₁ : List (OfMonoidal (Type v))}
    (hL₀ : OfMonoidal.toList xsL₀ = [A.as, B.as]) (hL₁ : OfMonoidal.toList xsL₁ = [C.as])
    (hR₀ : OfMonoidal.toList xsR₀ = [A.as]) (hR₁ : OfMonoidal.toList xsR₁ = [B.as, C.as])
    (gL₀ : PlanarMulticategory.Hom (C := OfMonoidal (Type v)) xsL₀ AC)
    (gL₁ : PlanarMulticategory.Hom (C := OfMonoidal (Type v)) xsL₁ C) (hgL₁ : gL₁ ≍ 𝟙 C.as)
    (mL : (AC.as × C.as) ⟶ D.as)
    (gR₀ : PlanarMulticategory.Hom (C := OfMonoidal (Type v)) xsR₀ A) (hgR₀ : gR₀ ≍ 𝟙 A.as)
    (gR₁ : PlanarMulticategory.Hom (C := OfMonoidal (Type v)) xsR₁ BC)
    (mR : (A.as × BC.as) ⟶ D.as)
    (hLR : PlanarMulticategory.comp (mL : tensorList (OfMonoidal.toList [AC, C]) ⟶ D.as)
        (.cons gL₀ (.singleton gL₁)) ≍
      PlanarMulticategory.comp (mR : tensorList (OfMonoidal.toList [A, BC]) ⟶ D.as)
        (.cons gR₀ (.singleton gR₁)))
    (f : A.as) (g : B.as) (h : C.as) :
    TypeCat.Hom.hom mL (TypeCat.Hom.hom (eqToHom (congrArg tensorList hL₀).symm ≫ gL₀ :
        (A.as × B.as) ⟶ AC.as) (f, g), h) =
      TypeCat.Hom.hom mR (f, TypeCat.Hom.hom (eqToHom (congrArg tensorList hR₁).symm ≫ gR₁ :
        (B.as × C.as) ⟶ BC.as) (g, h)) := by
  have haux :
      ∀ {lL₀ lL₁ lR₀ lR₁ : List (Type v)}
        (hlL₀ : lL₀ = [A.as, B.as]) (hlL₁ : lL₁ = [C.as])
        (hlR₀ : lR₀ = [A.as]) (hlR₁ : lR₁ = [B.as, C.as])
        (aL₀ : tensorList lL₀ ⟶ AC.as) (aL₁ : tensorList lL₁ ⟶ C.as) (_ : aL₁ ≍ 𝟙 C.as)
        (aR₀ : tensorList lR₀ ⟶ A.as) (_ : aR₀ ≍ 𝟙 A.as) (aR₁ : tensorList lR₁ ⟶ BC.as)
        (_ : ((tensorListAppendIso lL₀ lL₁).inv ≫ (aL₀ ⊗ₘ aL₁)) ≫ mL ≍
          ((tensorListAppendIso lR₀ lR₁).inv ≫ (aR₀ ⊗ₘ aR₁)) ≫ mR),
        TypeCat.Hom.hom mL (TypeCat.Hom.hom (eqToHom (congrArg tensorList hlL₀).symm ≫ aL₀ :
            (A.as × B.as) ⟶ AC.as) (f, g), h) =
          TypeCat.Hom.hom mR (f, TypeCat.Hom.hom (eqToHom (congrArg tensorList hlR₁).symm ≫ aR₁ :
            (B.as × C.as) ⟶ BC.as) (g, h)) := by
    rintro lL₀ lL₁ lR₀ lR₁ rfl rfl rfl rfl aL₀ aL₁ haL₁ aR₀ haR₀ aR₁ heqC
    obtain rfl := eq_of_heq haL₁
    obtain rfl := eq_of_heq haR₀
    have heq := types_congr_hom (eq_of_heq heqC) (f, (g, h))
    simp only [List.cons_append, tensorListAppendIso_cons_cons,
      tensorListAppendIso_singleton, tensorListConsIso_cons, tensorList_singleton,
      Iso.trans_inv, Iso.refl_inv] at heq
    exact heq
  have hinL : OfMonoidal.toList (.cons gL₀ (.singleton gL₁) :
      PlanarMorFamily (PlanarMulticategory.Hom (C := OfMonoidal (Type v))) [AC, C]).inputs =
      OfMonoidal.toList xsL₀ ++ OfMonoidal.toList xsL₁ := by
    rw [PlanarMorFamily.inputs_cons, PlanarMorFamily.inputs_singleton, OfMonoidal.toList_append]
  have hinR : OfMonoidal.toList (.cons gR₀ (.singleton gR₁) :
      PlanarMorFamily (PlanarMulticategory.Hom (C := OfMonoidal (Type v))) [A, BC]).inputs =
      OfMonoidal.toList xsR₀ ++ OfMonoidal.toList xsR₁ := by
    rw [PlanarMorFamily.inputs_cons, PlanarMorFamily.inputs_singleton, OfMonoidal.toList_append]
  have hfamL := eval_ofMonoidal_comp_heq (.cons gL₀ (.singleton gL₁)) hinL mL
    ((tensorListAppendIso (OfMonoidal.toList xsL₀) (OfMonoidal.toList xsL₁)).inv ≫ (gL₀ ⊗ₘ gL₁))
    (familyTensorHom_cons_singleton_heq gL₀ gL₁)
  have hfamR := eval_ofMonoidal_comp_heq (.cons gR₀ (.singleton gR₁)) hinR mR
    ((tensorListAppendIso (OfMonoidal.toList xsR₀) (OfMonoidal.toList xsR₁)).inv ≫ (gR₀ ⊗ₘ gR₁))
    (familyTensorHom_cons_singleton_heq gR₀ gR₁)
  exact haux hL₀ hL₁ hR₀ hR₁ gL₀ gL₁ hgL₁ gR₀ hgR₀ gR₁ ((hfamL.symm.trans hLR).trans hfamR)

/-- Convert a `CatWiringAlg.{u, v} O` into a `SmallCatOn.{u, v} O`. -/
def algToSmallCatOn {O : Type u} (A : CatWiringAlg.{u, v} O) : SmallCatOn.{u, v} O where
  Hom a b := (A.carrier ⟨a, b⟩).as
  id a := TypeCat.Hom.hom (A.act (CatWiringOperad.idOp a) :
    PUnit.{v + 1} ⟶ (A.carrier ⟨a, a⟩).as) PUnit.unit
  comp {a b c} f g := TypeCat.Hom.hom (A.act (CatWiringOperad.compOp a b c) :
    ((A.carrier ⟨a, b⟩).as × (A.carrier ⟨b, c⟩).as) ⟶ (A.carrier ⟨a, c⟩).as) (f, g)
  id_comp {a b} f := by
    let p : PlanarMorFamily (PlanarMulticategory.Hom (C := CatWiringOperad O))
        [⟨a, a⟩, ⟨a, b⟩] :=
      .cons (CatWiringOperad.idOp a)
        (.singleton (PlanarMulticategory.id (C := CatWiringOperad O) ⟨a, b⟩))
    have hp_in : p.inputs = [⟨a, b⟩] := by simp [p]
    have hcomp_eq :
        PlanarMulticategory.congrProfile hp_in
            (PlanarMulticategory.comp (CatWiringOperad.compOp a a b) p) =
          PlanarMulticategory.id (C := CatWiringOperad O) ⟨a, b⟩ :=
      chainHom_eq _ _
    have hm_eq :
        𝟙 (A.carrier ⟨a, b⟩).as ≍
          PlanarMulticategory.comp (A.act (CatWiringOperad.compOp a a b))
            (p.map A.carrier A.act) :=
      ((act_congrProfile_heq A hp_in _ _ hcomp_eq).trans (A.act_id ⟨a, b⟩).heq).symm.trans
        (A.act_comp (CatWiringOperad.compOp a a b) p)
    exact comp_cons_singleton_id_left (by rw [List.map_nil, OfMonoidal.toList_nil])
      (by rw [List.map_singleton, OfMonoidal.toList_singleton])
      (A.act (CatWiringOperad.idOp a))
      (A.act (PlanarMulticategory.id (C := CatWiringOperad O) ⟨a, b⟩))
      (A.act_id ⟨a, b⟩).heq (A.act (CatWiringOperad.compOp a a b)) hm_eq f
  comp_id {a b} f := by
    let p : PlanarMorFamily (PlanarMulticategory.Hom (C := CatWiringOperad O))
        [⟨a, b⟩, ⟨b, b⟩] :=
      .cons (PlanarMulticategory.id (C := CatWiringOperad O) ⟨a, b⟩)
        (.singleton (CatWiringOperad.idOp b))
    have hp_in : p.inputs = [⟨a, b⟩] := by simp [p]
    have hcomp_eq :
        PlanarMulticategory.congrProfile hp_in
            (PlanarMulticategory.comp (CatWiringOperad.compOp a b b) p) =
          PlanarMulticategory.id (C := CatWiringOperad O) ⟨a, b⟩ :=
      chainHom_eq _ _
    have hm_eq :
        𝟙 (A.carrier ⟨a, b⟩).as ≍
          PlanarMulticategory.comp (A.act (CatWiringOperad.compOp a b b))
            (p.map A.carrier A.act) :=
      ((act_congrProfile_heq A hp_in _ _ hcomp_eq).trans (A.act_id ⟨a, b⟩).heq).symm.trans
        (A.act_comp (CatWiringOperad.compOp a b b) p)
    exact comp_cons_singleton_id_right (by rw [List.map_singleton, OfMonoidal.toList_singleton])
      (by rw [List.map_nil, OfMonoidal.toList_nil])
      (A.act (PlanarMulticategory.id (C := CatWiringOperad O) ⟨a, b⟩))
      (A.act_id ⟨a, b⟩).heq (A.act (CatWiringOperad.idOp b))
      (A.act (CatWiringOperad.compOp a b b)) hm_eq f
  assoc {a b c d} f g h := by
    let pL : PlanarMorFamily (PlanarMulticategory.Hom (C := CatWiringOperad O))
        [⟨a, c⟩, ⟨c, d⟩] :=
      .cons (CatWiringOperad.compOp a b c)
        (.singleton (PlanarMulticategory.id (C := CatWiringOperad O) ⟨c, d⟩))
    let pR : PlanarMorFamily (PlanarMulticategory.Hom (C := CatWiringOperad O))
        [⟨a, b⟩, ⟨b, d⟩] :=
      .cons (PlanarMulticategory.id (C := CatWiringOperad O) ⟨a, b⟩)
        (.singleton (CatWiringOperad.compOp b c d))
    have hpL_in : pL.inputs = [⟨a, b⟩, ⟨b, c⟩, ⟨c, d⟩] := by simp [pL]
    have hpR_in : pR.inputs = [⟨a, b⟩, ⟨b, c⟩, ⟨c, d⟩] := by simp [pR]
    have hcomp_eq :
        PlanarMulticategory.congrProfile hpL_in
            (PlanarMulticategory.comp (CatWiringOperad.compOp a c d) pL) =
          PlanarMulticategory.congrProfile hpR_in
            (PlanarMulticategory.comp (CatWiringOperad.compOp a b d) pR) :=
      chainHom_eq _ _
    have hL_act :
        A.act (PlanarMulticategory.comp (CatWiringOperad.compOp a c d) pL) ≍
          A.act (PlanarMulticategory.comp (CatWiringOperad.compOp a b d) pR) := by
      have h1 := PlanarMulticategory.congrProfile_heq_self (C := CatWiringOperad O) hpL_in
        (PlanarMulticategory.comp (CatWiringOperad.compOp a c d) pL)
      have h2 := PlanarMulticategory.congrProfile_heq_self (C := CatWiringOperad O) hpR_in
        (PlanarMulticategory.comp (CatWiringOperad.compOp a b d) pR)
      have harg :
          ∀ {l₁ l₂ : List (CatWiringOperad O)} (hl : l₁ = l₂)
            (u₁ : PlanarMulticategory.Hom l₁ ⟨a, d⟩)
            (u₂ : PlanarMulticategory.Hom l₂ ⟨a, d⟩),
            u₁ ≍ u₂ → A.act u₁ ≍ A.act u₂ := by
        rintro l₁ _ rfl u₁ u₂ hu
        obtain rfl := eq_of_heq hu
        rfl
      exact harg (hpL_in.trans hpR_in.symm) _ _ ((h1.symm.trans hcomp_eq.heq).trans h2)
    have hLR := (A.act_comp (CatWiringOperad.compOp a c d) pL).symm.trans
      (hL_act.trans (A.act_comp (CatWiringOperad.compOp a b d) pR))
    exact comp_cons_singleton_assoc_eq
      (by simp [OfMonoidal.toList_cons])
      (by rw [List.map_singleton, OfMonoidal.toList_singleton])
      (by rw [List.map_singleton, OfMonoidal.toList_singleton])
      (by simp [OfMonoidal.toList_cons])
      (A.act (CatWiringOperad.compOp a b c))
      (A.act (PlanarMulticategory.id (C := CatWiringOperad O) ⟨c, d⟩)) (A.act_id ⟨c, d⟩).heq
      (A.act (CatWiringOperad.compOp a c d))
      (A.act (PlanarMulticategory.id (C := CatWiringOperad O) ⟨a, b⟩)) (A.act_id ⟨a, b⟩).heq
      (A.act (CatWiringOperad.compOp b c d))
      (A.act (CatWiringOperad.compOp a b d)) hLR f g h

@[simp] lemma algToSmallCatOn_Hom {O : Type u}
    (A : CatWiringAlg.{u, v} O) (a b : O) :
    (algToSmallCatOn A).Hom a b = (A.carrier ⟨a, b⟩).as := rfl

@[simp] lemma algToSmallCatOn_id {O : Type u}
    (A : CatWiringAlg.{u, v} O) (a : O) :
    (algToSmallCatOn A).id a =
      TypeCat.Hom.hom (A.act (CatWiringOperad.idOp a) :
        PUnit.{v + 1} ⟶ (A.carrier ⟨a, a⟩).as) PUnit.unit := rfl

@[simp] lemma algToSmallCatOn_comp {O : Type u}
    (A : CatWiringAlg.{u, v} O) {a b c : O}
    (f : (A.carrier ⟨a, b⟩).as) (g : (A.carrier ⟨b, c⟩).as) :
    (algToSmallCatOn A).comp f g =
      TypeCat.Hom.hom (A.act (CatWiringOperad.compOp a b c) :
        ((A.carrier ⟨a, b⟩).as × (A.carrier ⟨b, c⟩).as) ⟶ (A.carrier ⟨a, c⟩).as) (f, g) := rfl

/-- Convert a `SmallCatOn.{u, v} O` into a `CatWiringAlg.{u, v} O`. -/
def smallCatOnToAlg {O : Type u} (C : SmallCatOn.{u, v} O) : CatWiringAlg.{u, v} O where
  carrier p := ⟨C.Hom p.src p.tgt⟩
  act {xs p} θ :=
    eqToHom (congrArg tensorList
      (toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt) xs)) ≫
      TypeCat.ofHom (SmallCatOn.evalChain C xs p.src p.tgt θ.down.down)
  act_id p := rfl
  act_comp {ys Z} θ p := by
    have hfam := SmallCatOn.evalChain_family C p Z.src Z.tgt θ.down.down
    exact (cwEqToHomCompHeq _ _).trans hfam

@[simp] lemma smallCatOnToAlg_carrier {O : Type u}
    (C : SmallCatOn.{u, v} O) (p : CatWiringOperad O) :
    (smallCatOnToAlg C).carrier p = ⟨C.Hom p.src p.tgt⟩ := rfl

@[simp] lemma smallCatOnToAlg_act {O : Type u}
    (C : SmallCatOn.{u, v} O) {xs : List (CatWiringOperad O)} {p : CatWiringOperad O}
    (θ : PlanarMulticategory.Hom xs p) :
    (smallCatOnToAlg C).act θ =
      eqToHom (congrArg tensorList
        (toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt) xs)) ≫
        TypeCat.ofHom (SmallCatOn.evalChain C xs p.src p.tgt θ.down.down) := rfl

/-- Strict roundtrip identity showing that converting a `CatWiringAlg O` to a `SmallCatOn O` and
back recovers the original algebra definitionally on carriers and on every operation. -/
lemma algToSmallCatOn_roundtrip {O : Type u} (A : CatWiringAlg.{u, v} O) :
    smallCatOnToAlg (algToSmallCatOn A) = A := by
  have hact :
      ∀ (xs : List (CatWiringOperad O)) (p : CatWiringOperad O)
        (θ : PlanarMulticategory.Hom xs p),
        (eqToHom (congrArg tensorList
          (toList_map_mk
            (fun r : CatWiringOperad O ↦ (algToSmallCatOn A).Hom r.src r.tgt) xs)) ≫
          TypeCat.ofHom (SmallCatOn.evalChain (algToSmallCatOn A) xs p.src p.tgt θ.down.down)) ≍
          A.act θ := by
    intro xs
    induction xs with
    | nil =>
      intro p θ
      rcases p with ⟨a, b⟩
      have hab : a = b := θ.down.down
      subst hab
      have hθ : θ = CatWiringOperad.idOp a := chainHom_eq _ _
      rw [hθ]
      have hL :
          TypeCat.ofHom (SmallCatOn.evalChain (algToSmallCatOn A) [] a a
            (CatWiringOperad.idOp a).down.down) =
          A.act (CatWiringOperad.idOp a) := by
        ext u
        cases u
        exact SmallCatOn.evalChain_nil_self (algToSmallCatOn A) a
          (CatWiringOperad.idOp a).down.down PUnit.unit
      exact (cwEqToHomCompHeq _ _).trans hL.heq
    | cons q rest ih =>
      cases rest with
      | nil =>
        intro p θ
        rcases p with ⟨a, b⟩
        rcases q with ⟨c, d⟩
        have hap : a = c := θ.down.down.1
        have htb : d = b := θ.down.down.2
        subst hap htb
        have hθ : θ = PlanarMulticategory.id (C := CatWiringOperad O) ⟨a, d⟩ := chainHom_eq _ _
        rw [hθ, A.act_id]
        have hL :
            TypeCat.ofHom (SmallCatOn.evalChain (algToSmallCatOn A) [⟨a, d⟩] a d
              (PlanarMulticategory.id (C := CatWiringOperad O) ⟨a, d⟩).down.down) =
            PlanarMulticategory.id (A.carrier ⟨a, d⟩) := by
          ext f
          exact SmallCatOn.evalChain_singleton_any (algToSmallCatOn A) ⟨a, d⟩ _ f
        exact (cwEqToHomCompHeq _ _).trans hL.heq
      | cons r rest' =>
        intro p θ
        rcases p with ⟨a, b⟩
        rcases q with ⟨c, d⟩
        have hap : a = c := θ.down.down.1
        subst hap
        have hrest : CatWiringOperad.ChainMatch (r :: rest') d b := θ.down.down.2
        let θrest : PlanarMulticategory.Hom (r :: rest') ⟨d, b⟩ := ⟨⟨hrest⟩⟩
        let fam : PlanarMorFamily (PlanarMulticategory.Hom (C := CatWiringOperad O))
            [⟨a, d⟩, ⟨d, b⟩] :=
          .cons (PlanarMulticategory.id (C := CatWiringOperad O) ⟨a, d⟩) (.singleton θrest)
        have hfam_in : fam.inputs = ⟨a, d⟩ :: r :: rest' := by simp [fam]
        have hcomp_eq :
            PlanarMulticategory.congrProfile hfam_in
                (PlanarMulticategory.comp (CatWiringOperad.compOp a d b) fam) =
              θ :=
          chainHom_eq _ _
        have hact_comp := A.act_comp (CatWiringOperad.compOp a d b) fam
        have hcomp_act :
            A.act (PlanarMulticategory.comp (CatWiringOperad.compOp a d b) fam) ≍ A.act θ :=
          act_congrProfile_heq A hfam_in _ _ hcomp_eq
        have hih := ih ⟨d, b⟩ θrest
        have hr_list :
            OfMonoidal.toList ((r :: rest').map A.carrier) =
              (A.carrier r).as :: OfMonoidal.toList (rest'.map A.carrier) := by
          rw [List.map_cons, OfMonoidal.toList_cons]
        have hfam_act :
            PlanarMulticategory.comp (A.act (CatWiringOperad.compOp a d b))
              (fam.map A.carrier A.act) ≍
            TypeCat.ofHom fun (z : (A.carrier ⟨a, d⟩).as ×
              tensorList (OfMonoidal.toList ((r :: rest').map A.carrier))) ↦
              TypeCat.Hom.hom (A.act (CatWiringOperad.compOp a d b) :
                ((A.carrier ⟨a, d⟩).as × (A.carrier ⟨d, b⟩).as) ⟶ (A.carrier ⟨a, b⟩).as)
                (z.1, TypeCat.Hom.hom (A.act θrest :
                  tensorList (OfMonoidal.toList ((r :: rest').map A.carrier)) ⟶
                    (A.carrier ⟨d, b⟩).as) z.2) := by
          have hin_fam :
              OfMonoidal.toList (fam.map A.carrier A.act).inputs =
                (A.carrier ⟨a, d⟩).as :: (A.carrier r).as ::
                  OfMonoidal.toList (rest'.map A.carrier) := by
            rw [PlanarMorFamily.inputs_map, hfam_in, List.map_cons, OfMonoidal.toList_cons,
              hr_list]
          have hfam_r := eval_ofMonoidal_comp_heq (fam.map A.carrier A.act) hin_fam
            (A.act (CatWiringOperad.compOp a d b))
            ((tensorListAppendIso (OfMonoidal.toList [A.carrier ⟨a, d⟩])
              (OfMonoidal.toList ((r :: rest').map A.carrier))).inv ≫
              (A.act (PlanarMulticategory.id (C := CatWiringOperad O) ⟨a, d⟩) ⊗ₘ A.act θrest))
            (familyTensorHom_cons_singleton_heq
              (A.act (PlanarMulticategory.id (C := CatWiringOperad O) ⟨a, d⟩)) (A.act θrest))
          have hact_id := A.act_id ⟨a, d⟩
          have haux2 :
              ∀ {l₁ l₂ : List (Type v)} (hl : l₁ = l₂)
                (hl₁ : l₁ = (A.carrier r).as :: OfMonoidal.toList (rest'.map A.carrier))
                (actR : tensorList l₁ ⟶ (A.carrier ⟨d, b⟩).as)
                (g : tensorList l₂ ⟶ (A.carrier ⟨d, b⟩).as) (_ : actR ≍ g),
                ((tensorListAppendIso [(A.carrier ⟨a, d⟩).as] l₁).inv ≫
                  (A.act (PlanarMulticategory.id (C := CatWiringOperad O) ⟨a, d⟩) ⊗ₘ actR)) ≫
                  A.act (CatWiringOperad.compOp a d b) ≍
                TypeCat.ofHom fun (z : (A.carrier ⟨a, d⟩).as × tensorList l₂) ↦
                  TypeCat.Hom.hom (A.act (CatWiringOperad.compOp a d b) :
                    ((A.carrier ⟨a, d⟩).as × (A.carrier ⟨d, b⟩).as) ⟶ (A.carrier ⟨a, b⟩).as)
                    (z.1, TypeCat.Hom.hom g z.2) := by
            rintro l₁ l₂ rfl rfl actR g hactR
            obtain rfl := eq_of_heq hactR
            refine heq_of_eq ?_
            ext ⟨f, fs⟩
            rw [hact_id]
            simp only [tensorListAppendIso_singleton, tensorListConsIso_cons, Iso.refl_inv]
            rfl
          exact hfam_r.trans (haux2 hr_list.symm rfl _ (A.act θrest) .rfl)
        have hcomb := hcomp_act.symm.trans (hact_comp.trans hfam_act)
        have hLHS_heq :
            (eqToHom (congrArg tensorList
              (toList_map_mk
                (fun s : CatWiringOperad O ↦ (algToSmallCatOn A).Hom s.src s.tgt)
                (⟨a, d⟩ :: r :: rest'))) ≫
              TypeCat.ofHom (SmallCatOn.evalChain (algToSmallCatOn A) (⟨a, d⟩ :: r :: rest') a b
                θ.down.down)) ≍
            TypeCat.ofHom fun (z : (A.carrier ⟨a, d⟩).as ×
              tensorList (OfMonoidal.toList ((r :: rest').map A.carrier))) ↦
              TypeCat.Hom.hom (A.act (CatWiringOperad.compOp a d b) :
                ((A.carrier ⟨a, d⟩).as × (A.carrier ⟨d, b⟩).as) ⟶ (A.carrier ⟨a, b⟩).as)
                (z.1, TypeCat.Hom.hom (A.act θrest :
                  tensorList (OfMonoidal.toList ((r :: rest').map A.carrier)) ⟶
                    (A.carrier ⟨d, b⟩).as) z.2) := by
          have hih' :
              TypeCat.ofHom (SmallCatOn.evalChain (algToSmallCatOn A) (r :: rest') d b hrest) ≍
                (A.act θrest :
                  tensorList (OfMonoidal.toList ((r :: rest').map A.carrier)) ⟶
                    (A.carrier ⟨d, b⟩).as) :=
            (cwEqToHomCompHeq _ _).symm.trans hih
          have heval_cons :
              TypeCat.ofHom (SmallCatOn.evalChain (algToSmallCatOn A) (⟨a, d⟩ :: r :: rest') a b
                θ.down.down) =
              TypeCat.ofHom fun (z : (A.carrier ⟨a, d⟩).as ×
                tensorList ((A.carrier r).as ::
                  (rest'.map fun s ↦ (algToSmallCatOn A).Hom s.src s.tgt))) ↦
                TypeCat.Hom.hom (A.act (CatWiringOperad.compOp a d b) :
                  ((A.carrier ⟨a, d⟩).as × (A.carrier ⟨d, b⟩).as) ⟶ (A.carrier ⟨a, b⟩).as)
                  (z.1, SmallCatOn.evalChain (algToSmallCatOn A) (r :: rest') d b hrest z.2) := by
            ext ⟨z₁, z₂⟩
            exact SmallCatOn.evalChain_cons_cons_any (algToSmallCatOn A) ⟨a, d⟩ r rest' b
              θ.down.down z₁ z₂
          have haux3 :
              ∀ {l₁ l₂ : List (Type v)} (hl : l₁ = l₂)
                (g₁ : tensorList l₁ ⟶ (A.carrier ⟨d, b⟩).as)
                (g₂ : tensorList l₂ ⟶ (A.carrier ⟨d, b⟩).as)
                (_ : g₁ ≍ g₂),
                TypeCat.ofHom (fun (z : (A.carrier ⟨a, d⟩).as × tensorList l₁) ↦
                  TypeCat.Hom.hom (A.act (CatWiringOperad.compOp a d b) :
                    ((A.carrier ⟨a, d⟩).as × (A.carrier ⟨d, b⟩).as) ⟶
                      (A.carrier ⟨a, b⟩).as)
                    (z.1, TypeCat.Hom.hom g₁ z.2)) ≍
                TypeCat.ofHom (fun (z : (A.carrier ⟨a, d⟩).as × tensorList l₂) ↦
                  TypeCat.Hom.hom (A.act (CatWiringOperad.compOp a d b) :
                    ((A.carrier ⟨a, d⟩).as × (A.carrier ⟨d, b⟩).as) ⟶
                      (A.carrier ⟨a, b⟩).as)
                    (z.1, TypeCat.Hom.hom g₂ z.2)) := by
            rintro l₁ _ rfl g₁ g₂ hg
            obtain rfl := eq_of_heq hg
            rfl
          have hl_eq :
              (r :: rest').map (fun s ↦ (algToSmallCatOn A).Hom s.src s.tgt) =
                OfMonoidal.toList ((r :: rest').map A.carrier) :=
            (toList_map_mk
              (fun s : CatWiringOperad O ↦ (algToSmallCatOn A).Hom s.src s.tgt)
              (r :: rest')).symm
          exact (cwEqToHomCompHeq _ _).trans
            (heval_cons.heq.trans (haux3 hl_eq _ _ hih'))
        exact hLHS_heq.trans hcomb.symm
  rcases A with ⟨carrier, act, act_id, act_comp⟩
  have hcar :
      (fun p : CatWiringOperad O ↦
        (⟨(carrier ⟨p.src, p.tgt⟩).as⟩ : OfMonoidal (Type v))) = carrier := by
    funext ⟨a, b⟩
    rfl
  dsimp only [smallCatOnToAlg, algToSmallCatOn]
  have haux :
      ∀ (car' : CatWiringOperad O → OfMonoidal (Type v)) (hcar' : car' = carrier)
        (act' : {xs : List (CatWiringOperad O)} → {Y : CatWiringOperad O} →
          PlanarMulticategory.Hom xs Y →
          PlanarMulticategory.Hom (xs.map car') (car' Y))
        (hact' : ∀ (xs : List (CatWiringOperad O)) (Y : CatWiringOperad O)
          (θ : PlanarMulticategory.Hom xs Y), act' θ ≍ act θ)
        (hid' : ∀ p, act' (PlanarMulticategory.id p) = PlanarMulticategory.id (car' p))
        (hcomp' : ∀ {ys : List (CatWiringOperad O)} {Z : CatWiringOperad O}
          (θ : PlanarMulticategory.Hom ys Z)
          (p : PlanarMorFamily (PlanarMulticategory.Hom (C := CatWiringOperad O)) ys),
          act' (PlanarMulticategory.comp θ p) ≍
            PlanarMulticategory.comp (act' θ) (p.map car' act')),
        (⟨car', act', hid', hcomp'⟩ : CatWiringAlg.{u, v} O) =
          ⟨carrier, act, act_id, act_comp⟩ := by
    rintro car' rfl act' hact' hid' hcomp'
    have h1 :
        (fun xs Y θ ↦ @act' xs Y θ) =
          (fun xs Y θ ↦ @act xs Y θ) := by
      funext xs Y θ
      exact eq_of_heq (hact' xs Y θ)
    have h2 : @act' = @act :=
      congrArg
        (fun (k : (xs : List (CatWiringOperad O)) → (Y : CatWiringOperad O) →
          PlanarMulticategory.Hom xs Y → PlanarMulticategory.Hom (xs.map car') (car' Y))
          {xs} {Y} θ ↦ k xs Y θ) h1
    subst h2
    rfl
  exact haux _ hcar _ hact _ _

private def evalUnaryMap {O : Type u} {C D : SmallCatOn.{u, v} O}
    (F : SmallCatOn.Functor C D) :
    (xs : List (CatWiringOperad O)) →
      tensorList (xs.map fun q ↦ C.Hom q.src q.tgt) →
      tensorList (xs.map fun q ↦ D.Hom q.src q.tgt)
  | [], u => u
  | [_], f => F.map f
  | _ :: q₂ :: rest', (f, fs) => (F.map f, evalUnaryMap F (q₂ :: rest') fs)

private lemma evalChain_evalUnaryMap {O : Type u} {C D : SmallCatOn.{u, v} O}
    (F : SmallCatOn.Functor C D) :
    (xs : List (CatWiringOperad O)) → (a b : O) →
      (h : CatWiringOperad.ChainMatch xs a b) →
      (z : tensorList (xs.map fun q ↦ C.Hom q.src q.tgt)) →
      F.map (SmallCatOn.evalChain C xs a b h z) =
        SmallCatOn.evalChain D xs a b h (evalUnaryMap F xs z)
  | [], a, b, h, u => by
    obtain rfl : a = b := h
    exact F.map_id a
  | [q], a, b, h, f => by
    have hap : a = q.src := h.1
    have htb : q.tgt = b := h.2
    subst hap htb
    rfl
  | q :: r :: rest', a, b, h, (f, fs) => by
    have hap : a = q.src := h.1
    subst hap
    dsimp only [evalUnaryMap]
    rw [SmallCatOn.evalChain_cons_cons_any C q r rest' b h f fs,
      SmallCatOn.evalChain_cons_cons_any D q r rest' b h (F.map f)
        (evalUnaryMap F (r :: rest') fs)]
    exact (F.map_comp f _).trans
      (congrArg (D.comp (F.map f))
        (evalChain_evalUnaryMap F (r :: rest') q.tgt b h.2 fs))

private lemma familyTensorHom_ofUnary_heq {O : Type u} {C D : SmallCatOn.{u, v} O}
    (F : SmallCatOn.Functor C D) :
    (xs : List (CatWiringOperad O)) →
      OfMonoidal.familyTensorHom (C := Type v)
        (PlanarMorFamily.ofUnary
          (fun q : CatWiringOperad O ↦ (⟨C.Hom q.src q.tgt⟩ : OfMonoidal (Type v)))
          (fun q : CatWiringOperad O ↦ (⟨D.Hom q.src q.tgt⟩ : OfMonoidal (Type v)))
          (fun q ↦ TypeCat.ofHom fun x : C.Hom q.src q.tgt ↦ F.map x) xs) ≍
        TypeCat.ofHom (evalUnaryMap F xs)
  | [] => by
    refine heq_of_eq ?_; ext u; cases u; rfl
  | [q] => by
    let fSing : OfMonoidal.MonoidalHom (Type v) [⟨C.Hom q.src q.tgt⟩] ⟨D.Hom q.src q.tgt⟩ :=
      TypeCat.ofHom fun y : C.Hom q.src q.tgt ↦ F.map y
    change OfMonoidal.familyTensorHom (C := Type v) (.singleton fSing) ≍
      TypeCat.ofHom (evalUnaryMap F [q])
    exact (familyTensorHom_singleton_heq fSing).trans (by ext x; rfl : fSing = _).heq
  | q :: r :: rest' => by
    let objC : CatWiringOperad O → OfMonoidal (Type v) := fun s ↦ ⟨C.Hom s.src s.tgt⟩
    let objD : CatWiringOperad O → OfMonoidal (Type v) := fun s ↦ ⟨D.Hom s.src s.tgt⟩
    let fHom : (s : CatWiringOperad O) → OfMonoidal.MonoidalHom (Type v) [objC s] (objD s) :=
      fun s ↦ TypeCat.ofHom fun x : C.Hom s.src s.tgt ↦ F.map x
    have ih := familyTensorHom_ofUnary_heq F (r :: rest')
    have hcons := OfMonoidal.familyTensorHom_cons_eq (C := Type v) (fHom q)
      (PlanarMorFamily.ofUnary objC objD fHom (r :: rest'))
    have hin : OfMonoidal.toList (PlanarMorFamily.ofUnary objC objD fHom (r :: rest')).inputs =
        (r :: rest').map fun s ↦ C.Hom s.src s.tgt := by
      rw [PlanarMorFamily.inputs_ofUnary, toList_map_mk]
    have hsub2 := toList_map_mk (fun s : CatWiringOperad O ↦ D.Hom s.src s.tgt) (r :: rest')
    have haux :
        ∀ {l₁ l₂ : List (Type v)}
          (hl₁ : l₁ = (r :: rest').map fun s ↦ C.Hom s.src s.tgt)
          (hl₂ : l₂ = (r :: rest').map fun s ↦ D.Hom s.src s.tgt)
          (g : tensorList l₁ ⟶ tensorList l₂)
          (_ : g ≍ TypeCat.ofHom (evalUnaryMap F (r :: rest'))),
          (tensorListAppendIso [C.Hom q.src q.tgt] l₁).inv ≫ (fHom q ⊗ₘ g) ≫
            (tensorListConsIso (D.Hom q.src q.tgt) l₂).hom ≍
            TypeCat.ofHom (evalUnaryMap F (q :: r :: rest')) := by
      rintro l₁ l₂ rfl rfl g hg
      obtain rfl := eq_of_heq hg
      refine heq_of_eq ?_
      ext ⟨z₁, z₂⟩
      simp only [tensorListAppendIso_singleton]
      rfl
    exact hcons.trans (haux hin hsub2 _ ih)

/-- Equivalence of categories `CatWiringAlg.{u, v} O ≌ SmallCatOn.{u, v} O` between planar
algebras of the category wiring operad `CatWiringOperad O` in `(Type v, PUnit, ×)` and small
categories with fixed object type `O`. -/
noncomputable def catWiringAlgEquivSmallCatOn (O : Type u) :
    CatWiringAlg.{u, v} O ≌ SmallCatOn.{u, v} O where
  functor :=
    { obj := algToSmallCatOn
      map := fun {A B} f ↦
        { map := fun {a b} x ↦
            TypeCat.Hom.hom ((f : PlanarAlg.Hom A B).hom ⟨a, b⟩ :
              (A.carrier ⟨a, b⟩).as ⟶ (B.carrier ⟨a, b⟩).as) x
          map_id := fun a ↦ by
            let actA : 𝟙_ (Type v) ⟶ (A.carrier ⟨a, a⟩).as :=
              A.act (CatWiringOperad.idOp a)
            let actB : 𝟙_ (Type v) ⟶ (B.carrier ⟨a, a⟩).as :=
              B.act (CatWiringOperad.idOp a)
            let faa : (A.carrier ⟨a, a⟩).as ⟶ (B.carrier ⟨a, a⟩).as :=
              (f : PlanarAlg.Hom A B).hom ⟨a, a⟩
            have hL :
                PlanarMulticategory.comp ((f : PlanarAlg.Hom A B).hom ⟨a, a⟩)
                    (PlanarMorFamily.singleton (A.act (CatWiringOperad.idOp a))) ≍
                  actA ≫ faa :=
              eval_ofMonoidal_comp_heq (.singleton (A.act (CatWiringOperad.idOp a)))
                (l_in := []) (by simp) ((f : PlanarAlg.Hom A B).hom ⟨a, a⟩)
                actA (familyTensorHom_singleton_heq _)
            have hR : PlanarMulticategory.comp (B.act (CatWiringOperad.idOp a))
                (PlanarMorFamily.ofUnary A.carrier B.carrier (f : PlanarAlg.Hom A B).hom []) ≍
                actB := by
              have haux :
                  ∀ {l : List (Type v)} (_ : l = []) (u : tensorList l ⟶ 𝟙_ (Type v))
                    (_ : u ≍ 𝟙 (𝟙_ (Type v))) (g : 𝟙_ (Type v) ⟶ (B.carrier ⟨a, a⟩).as),
                    u ≫ g ≍ g := by
                rintro l rfl u hu g
                obtain rfl := eq_of_heq hu
                simp
              exact haux (by rw [PlanarMorFamily.inputs_nil, OfMonoidal.toList_nil]) _
                (OfMonoidal.familyTensorHom_nil (C := Type v)).heq actB
            have hcomm : actA ≫ faa = actB :=
              eq_of_heq (hL.symm.trans
                (((f : PlanarAlg.Hom A B).comm (CatWiringOperad.idOp a)).trans hR))
            have heq := types_congr_hom hcomm PUnit.unit
            simp only [types_comp_apply] at heq
            exact heq
          map_comp := fun {a b c} x y ↦ by
            let f₁ : (A.carrier ⟨a, b⟩).as ⟶ (B.carrier ⟨a, b⟩).as :=
              (f : PlanarAlg.Hom A B).hom ⟨a, b⟩
            let f₂ : (A.carrier ⟨b, c⟩).as ⟶ (B.carrier ⟨b, c⟩).as :=
              (f : PlanarAlg.Hom A B).hom ⟨b, c⟩
            let f₁₂ : (A.carrier ⟨a, c⟩).as ⟶ (B.carrier ⟨a, c⟩).as :=
              (f : PlanarAlg.Hom A B).hom ⟨a, c⟩
            let compA :
                ((A.carrier ⟨a, b⟩).as × (A.carrier ⟨b, c⟩).as) ⟶ (A.carrier ⟨a, c⟩).as :=
              A.act (CatWiringOperad.compOp a b c)
            let compB :
                ((B.carrier ⟨a, b⟩).as × (B.carrier ⟨b, c⟩).as) ⟶ (B.carrier ⟨a, c⟩).as :=
              B.act (CatWiringOperad.compOp a b c)
            have hL :
                PlanarMulticategory.comp ((f : PlanarAlg.Hom A B).hom ⟨a, c⟩)
                    (PlanarMorFamily.singleton (A.act (CatWiringOperad.compOp a b c))) ≍
                  compA ≫ f₁₂ :=
              eval_ofMonoidal_comp_heq (.singleton (A.act (CatWiringOperad.compOp a b c)))
                (l_in := [(A.carrier ⟨a, b⟩).as, (A.carrier ⟨b, c⟩).as])
                (by simp [OfMonoidal.toList_cons])
                ((f : PlanarAlg.Hom A B).hom ⟨a, c⟩)
                compA
                (familyTensorHom_singleton_heq _)
            have h_pair :
                OfMonoidal.familyTensorHom (C := Type v)
                  (.cons ((f : PlanarAlg.Hom A B).hom ⟨a, b⟩)
                    (.singleton ((f : PlanarAlg.Hom A B).hom ⟨b, c⟩))) ≍ f₁ ⊗ₘ f₂ := by
              refine (familyTensorHom_cons_singleton_heq
                ((f : PlanarAlg.Hom A B).hom ⟨a, b⟩)
                ((f : PlanarAlg.Hom A B).hom ⟨b, c⟩)).trans ?_
              have haux :
                  ∀ {l₀ l₁ : List (Type v)} (hl₀ : l₀ = [(A.carrier ⟨a, b⟩).as])
                    (hl₁ : l₁ = [(A.carrier ⟨b, c⟩).as])
                    (u : tensorList l₀ ⟶ (B.carrier ⟨a, b⟩).as)
                    (v : tensorList l₁ ⟶ (B.carrier ⟨b, c⟩).as),
                    (tensorListAppendIso l₀ l₁).inv ≫ (u ⊗ₘ v) ≍ u ⊗ₘ v := by
                rintro l₀ l₁ rfl rfl u v
                simp only [tensorListAppendIso_singleton, tensorListConsIso_cons, Iso.refl_inv]
                rfl
              exact haux (OfMonoidal.toList_singleton _) (OfMonoidal.toList_singleton _) _ _
            have hR :
                PlanarMulticategory.comp (B.act (CatWiringOperad.compOp a b c))
                    (PlanarMorFamily.ofUnary A.carrier B.carrier
                      (f : PlanarAlg.Hom A B).hom [⟨a, b⟩, ⟨b, c⟩]) ≍
                  (f₁ ⊗ₘ f₂) ≫ compB :=
              eval_ofMonoidal_comp_heq
                (PlanarMorFamily.ofUnary A.carrier B.carrier
                  (f : PlanarAlg.Hom A B).hom [⟨a, b⟩, ⟨b, c⟩])
                (l_in := [(A.carrier ⟨a, b⟩).as, (A.carrier ⟨b, c⟩).as])
                (by simp [OfMonoidal.toList_cons])
                (B.act (CatWiringOperad.compOp a b c))
                (f₁ ⊗ₘ f₂)
                h_pair
            have hcomm : compA ≫ f₁₂ = (f₁ ⊗ₘ f₂) ≫ compB :=
              eq_of_heq (hL.symm.trans
                (((f : PlanarAlg.Hom A B).comm (CatWiringOperad.compOp a b c)).trans hR))
            have heq := types_congr_hom hcomm (x, y)
            simp only [types_comp_apply] at heq
            exact heq }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := smallCatOnToAlg
      map := fun {C D} F ↦
        { hom := fun q ↦
            TypeCat.ofHom fun x : C.Hom q.src q.tgt ↦ (F : SmallCatOn.Functor C D).map x
          comm := fun {xs p} θ ↦ by
            have hL := OfMonoidal.familyTensorHom_singleton (C := Type v)
              ((smallCatOnToAlg C).act θ)
            have hL' :
                PlanarMulticategory.comp
                  (TypeCat.ofHom fun x : C.Hom p.src p.tgt ↦ (F : SmallCatOn.Functor C D).map x)
                  (PlanarMorFamily.singleton ((smallCatOnToAlg C).act θ)) ≍
                TypeCat.ofHom (SmallCatOn.evalChain C xs p.src p.tgt θ.down.down) ≫
                  TypeCat.ofHom fun x : C.Hom p.src p.tgt ↦ (F : SmallCatOn.Functor C D).map x :=
              cwCompHeqOfHeq
                ((congrArg tensorList
                  (congrArg OfMonoidal.toList
                    (PlanarMorFamily.inputs_singleton ((smallCatOnToAlg C).act θ)))).trans
                  (congrArg tensorList
                    (toList_map_mk (fun q : CatWiringOperad O ↦ C.Hom q.src q.tgt) xs)))
                rfl rfl
                _ _ ((hL.heq.trans (cwEqToHomCompHeq _ _)).trans (cwEqToHomCompHeq _ _))
                _ _ .rfl
            have hR_fam := familyTensorHom_ofUnary_heq (F : SmallCatOn.Functor C D) xs
            have hR' :
                TypeCat.ofHom (evalUnaryMap (F : SmallCatOn.Functor C D) xs) ≫
                  TypeCat.ofHom (SmallCatOn.evalChain D xs p.src p.tgt θ.down.down) ≍
                PlanarMulticategory.comp ((smallCatOnToAlg D).act θ)
                  (PlanarMorFamily.ofUnary (smallCatOnToAlg C).carrier (smallCatOnToAlg D).carrier
                    (fun q ↦ TypeCat.ofHom fun x : C.Hom q.src q.tgt ↦
                      (F : SmallCatOn.Functor C D).map x) xs) :=
              (cwCompHeqOfHeq
                ((congrArg tensorList
                  (congrArg OfMonoidal.toList
                    (PlanarMorFamily.inputs_ofUnary (smallCatOnToAlg C).carrier
                      (smallCatOnToAlg D).carrier _ xs))).trans
                  (congrArg tensorList
                    (toList_map_mk (fun q : CatWiringOperad O ↦ C.Hom q.src q.tgt) xs)))
                (congrArg tensorList
                  (toList_map_mk (fun q : CatWiringOperad O ↦ D.Hom q.src q.tgt) xs))
                rfl
                _ _ hR_fam
                _ _ (cwEqToHomCompHeq _ _)).symm
            have hmid :
                TypeCat.ofHom (SmallCatOn.evalChain C xs p.src p.tgt θ.down.down) ≫
                  TypeCat.ofHom (fun x : C.Hom p.src p.tgt ↦ (F : SmallCatOn.Functor C D).map x) =
                TypeCat.ofHom (evalUnaryMap (F : SmallCatOn.Functor C D) xs) ≫
                  TypeCat.ofHom (SmallCatOn.evalChain D xs p.src p.tgt θ.down.down) := by
              ext z
              exact evalChain_evalUnaryMap (F : SmallCatOn.Functor C D) xs p.src p.tgt θ.down.down z
            exact hL'.trans (hmid.heq.trans hR') }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso :=
    NatIso.ofComponents
      (fun A ↦ eqToIso (algToSmallCatOn_roundtrip A).symm)
      (fun {A B} f ↦ by
        have haux :
            ∀ (A' : CatWiringAlg.{u, v} O) (hA : A' = A)
              (B' : CatWiringAlg.{u, v} O) (hB : B' = B)
              (g : A' ⟶ B') (_ : ∀ (p : CatWiringOperad O)
                (y' : (A'.carrier p).as) (y : (A.carrier p).as),
                y' ≍ y →
                TypeCat.Hom.hom ((g : PlanarAlg.Hom A' B').hom p :
                  (A'.carrier p).as ⟶ (B'.carrier p).as) y' ≍
                TypeCat.Hom.hom ((f : PlanarAlg.Hom A B).hom p :
                  (A.carrier p).as ⟶ (B.carrier p).as) y),
              f ≫ (eqToIso hB.symm).hom = (eqToIso hA.symm).hom ≫ g := by
          rintro A' rfl B' rfl g hg
          simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]
          refine PlanarAlg.Hom.ext (funext fun p ↦ ?_)
          have hp :
              TypeCat.ofHom (fun y : (A'.carrier p).as ↦
                TypeCat.Hom.hom ((f : PlanarAlg.Hom A' B').hom p :
                  (A'.carrier p).as ⟶ (B'.carrier p).as) y) =
              TypeCat.ofHom (fun y : (A'.carrier p).as ↦
                TypeCat.Hom.hom ((g : PlanarAlg.Hom A' B').hom p :
                  (A'.carrier p).as ⟶ (B'.carrier p).as) y) := by
            congr 1
            funext y
            exact (eq_of_heq (hg p y y .rfl)).symm
          exact hp
        exact haux (smallCatOnToAlg (algToSmallCatOn A)) (algToSmallCatOn_roundtrip A)
          (smallCatOnToAlg (algToSmallCatOn B)) (algToSmallCatOn_roundtrip B) _
          (fun p y' y hy ↦ by
            rcases p with ⟨a, b⟩
            obtain rfl := eq_of_heq hy
            rfl))
  counitIso := Iso.refl _
  functor_unitIso_comp A := by
    refine SmallCatOn.Functor.ext ?_
    funext a b x
    have haux :
        ∀ (A' : CatWiringAlg.{u, v} O) (hA : A' = A) (x' : (A.carrier ⟨a, b⟩).as),
          TypeCat.Hom.hom (((eqToIso hA.symm).hom : PlanarAlg.Hom A A').hom ⟨a, b⟩ :
            (A.carrier ⟨a, b⟩).as ⟶ (A'.carrier ⟨a, b⟩).as) x' ≍ x' := by
      rintro A' rfl x'
      rfl
    exact eq_of_heq (haux (smallCatOnToAlg (algToSmallCatOn A)) (algToSmallCatOn_roundtrip A) x)

@[simp] lemma catWiringAlgEquivSmallCatOn_functor_obj_Hom {O : Type u}
    (A : CatWiringAlg.{u, v} O) (a b : O) :
    ((catWiringAlgEquivSmallCatOn O).functor.obj A).Hom a b = (A.carrier ⟨a, b⟩).as := rfl

@[simp] lemma catWiringAlgEquivSmallCatOn_functor_obj_id {O : Type u}
    (A : CatWiringAlg.{u, v} O) (a : O) :
    ((catWiringAlgEquivSmallCatOn O).functor.obj A).id a =
      TypeCat.Hom.hom (A.act (CatWiringOperad.idOp a) :
        PUnit.{v + 1} ⟶ (A.carrier ⟨a, a⟩).as) PUnit.unit := rfl

@[simp] lemma catWiringAlgEquivSmallCatOn_functor_obj_comp {O : Type u}
    (A : CatWiringAlg.{u, v} O) {a b c : O}
    (f : (A.carrier ⟨a, b⟩).as) (g : (A.carrier ⟨b, c⟩).as) :
    ((catWiringAlgEquivSmallCatOn O).functor.obj A).comp f g =
      TypeCat.Hom.hom (A.act (CatWiringOperad.compOp a b c) :
        ((A.carrier ⟨a, b⟩).as × (A.carrier ⟨b, c⟩).as) ⟶ (A.carrier ⟨a, c⟩).as) (f, g) := rfl

@[simp] lemma catWiringAlgEquivSmallCatOn_inverse_obj_carrier {O : Type u}
    (C : SmallCatOn.{u, v} O) (p : CatWiringOperad O) :
    ((catWiringAlgEquivSmallCatOn O).inverse.obj C).carrier p = ⟨C.Hom p.src p.tgt⟩ := rfl

@[simp] lemma catWiringAlgEquivSmallCatOn_inverse_obj_act {O : Type u}
    (C : SmallCatOn.{u, v} O) {xs : List (CatWiringOperad O)} {p : CatWiringOperad O}
    (θ : PlanarMulticategory.Hom xs p) :
    ((catWiringAlgEquivSmallCatOn O).inverse.obj C).act θ =
      eqToHom (congrArg tensorList
        (toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt) xs)) ≫
        TypeCat.ofHom (SmallCatOn.evalChain C xs p.src p.tgt θ.down.down) := rfl

@[simp] lemma catWiringAlgEquivSmallCatOn_functor_map_map {O : Type u}
    {A B : CatWiringAlg.{u, v} O} (f : A ⟶ B) {a b : O} (x : (A.carrier ⟨a, b⟩).as) :
    (((catWiringAlgEquivSmallCatOn O).functor.map f :
      algToSmallCatOn A ⟶ algToSmallCatOn B) :
      SmallCatOn.Functor (algToSmallCatOn A) (algToSmallCatOn B)).map x =
      TypeCat.Hom.hom ((f : PlanarAlg.Hom A B).hom ⟨a, b⟩ :
        (A.carrier ⟨a, b⟩).as ⟶ (B.carrier ⟨a, b⟩).as) x :=
  rfl

@[simp] lemma catWiringAlgEquivSmallCatOn_inverse_map_hom {O : Type u}
    {C D : SmallCatOn.{u, v} O} (F : C ⟶ D) (p : CatWiringOperad O) :
    (((catWiringAlgEquivSmallCatOn O).inverse.map F :
      smallCatOnToAlg C ⟶ smallCatOnToAlg D) :
      PlanarAlg.Hom (smallCatOnToAlg C) (smallCatOnToAlg D)).hom p =
      TypeCat.ofHom fun x : C.Hom p.src p.tgt ↦ (F : SmallCatOn.Functor C D).map x :=
  rfl

@[simp] lemma catWiringAlgEquivSmallCatOn_unitIso_hom_app {O : Type u}
    (A : CatWiringAlg.{u, v} O) :
    (catWiringAlgEquivSmallCatOn O).unitIso.hom.app A =
      (eqToIso (algToSmallCatOn_roundtrip A).symm).hom :=
  rfl

@[simp] lemma catWiringAlgEquivSmallCatOn_unitIso_inv_app {O : Type u}
    (A : CatWiringAlg.{u, v} O) :
    (catWiringAlgEquivSmallCatOn O).unitIso.inv.app A =
      (eqToIso (algToSmallCatOn_roundtrip A).symm).inv :=
  rfl

@[simp] lemma catWiringAlgEquivSmallCatOn_counitIso_hom_app {O : Type u}
    (C : SmallCatOn.{u, v} O) :
    (catWiringAlgEquivSmallCatOn O).counitIso.hom.app C = 𝟙 C :=
  rfl

@[simp] lemma catWiringAlgEquivSmallCatOn_counitIso_inv_app {O : Type u}
    (C : SmallCatOn.{u, v} O) :
    (catWiringAlgEquivSmallCatOn O).counitIso.inv.app C = 𝟙 C :=
  rfl

end CatWiringAlgebras

section Witness

/-- Hom-types of a concrete nontrivial 2-object category on `Bool` with two parallel morphisms
from `false` to `true`. -/
@[reducible] def twoPointHom : Bool → Bool → Type v
  | false, false => PUnit.{v + 1}
  | false, true => ULift.{v} Bool
  | true, false => PEmpty.{v + 1}
  | true, true => PUnit.{v + 1}

lemma twoPointHom_def (a b : Bool) :
    twoPointHom.{v} a b = match a, b with
      | false, false => PUnit.{v + 1}
      | false, true => ULift.{v} Bool
      | true, false => PEmpty.{v + 1}
      | true, true => PUnit.{v + 1} := by
  cases a <;> cases b <;> rfl

/-- Concrete nontrivial small category structure on `Bool` with two distinct morphisms
`false ⇉ true`. -/
def twoPointSmallCatOn : SmallCatOn.{0, v} Bool where
  Hom := twoPointHom.{v}
  id a := match a with
    | false => PUnit.unit
    | true => PUnit.unit
  comp {a b c} f g := match a, b, c with
    | false, false, false => PUnit.unit
    | false, false, true => g
    | false, true, false => PEmpty.elim g
    | false, true, true => f
    | true, false, _ => PEmpty.elim f
    | true, true, false => PEmpty.elim g
    | true, true, true => PUnit.unit
  id_comp {a b} f := by
    cases a <;> cases b
    · rfl
    · rfl
    · exact PEmpty.elim f
    · rfl
  comp_id {a b} f := by
    cases a <;> cases b
    · rfl
    · rfl
    · exact PEmpty.elim f
    · rfl
  assoc {a b c d} f g h := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | rfl | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h

@[simp] lemma twoPointSmallCatOn_Hom (a b : Bool) :
    twoPointSmallCatOn.{v}.Hom a b = twoPointHom.{v} a b := rfl

/-- Concrete nontrivial algebra of `CatWiringOperad Bool` corresponding to `twoPointSmallCatOn`. -/
noncomputable def twoPointCatWiringAlg : CatWiringAlg.{0, v} Bool :=
  (catWiringAlgEquivSmallCatOn Bool).inverse.obj twoPointSmallCatOn.{v}

@[simp] lemma twoPointCatWiringAlg_def :
    twoPointCatWiringAlg.{v} =
      (catWiringAlgEquivSmallCatOn Bool).inverse.obj twoPointSmallCatOn.{v} := rfl

/-- Non-degeneracy witness: `twoPointCatWiringAlg` has two distinct operations in arity
`(false, true)` and `catWiringAlgEquivSmallCatOn Bool` recovers `twoPointSmallCatOn`. -/
theorem twoPointCatWiringAlg_nontrivial :
    (⟨false⟩ : (twoPointCatWiringAlg.{v}.carrier ⟨false, true⟩).as) ≠ ⟨true⟩ ∧
      (catWiringAlgEquivSmallCatOn Bool).functor.obj twoPointCatWiringAlg.{v} =
        twoPointSmallCatOn.{v} := by
  refine ⟨?_, rfl⟩
  intro h
  have h' : false = true := congrArg ULift.down h
  cases h'

end Witness

end CategoryTheory
