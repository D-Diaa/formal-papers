module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.MorphismProperty.Limits

import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Categories with Cofibrations, Waldhausen Categories, Cofibers, Exact Functors, and Products

Under standard Lean axioms, foundational definitions for Waldhausen algebraic $K$-theory:

- `CategoryTheory.CategoryWithCofibrations`: pointed categories equipped with a multiplicative
  class of cofibrations containing all isomorphisms and morphisms out of zero objects, admitting
  pushouts along cofibrations, and stable under cobase change.
- `CategoryTheory.WaldhausenCategory`: categories with cofibrations equipped with a multiplicative
  class of weak equivalences containing all isomorphisms and satisfying the gluing lemma.
- Cofiber sequences (`IsCofiberSequence`), chosen cofibers (`cofiberObj`, `cofiberProj`), exact
  functors (`IsExactFunctor`) with cofiber preservation (`IsExactFunctor.mapCofiberIso`), and
  componentwise binary product Waldhausen categories (`instWaldhausenCategoryProd`).

## Main declarations

- `CategoryTheory.CategoryWithCofibrations`, `CategoryTheory.WaldhausenCategory`,
  `CategoryTheory.CategoryWithCofibrations.cofibration_of_isIso`,
  `CategoryTheory.CategoryWithCofibrations.cofibration_id`,
  `CategoryTheory.CategoryWithCofibrations.cofibration_comp`,
  `CategoryTheory.CategoryWithCofibrations.cofibration_of_isPushout`.
- `CategoryTheory.WaldhausenCategory.IsCofiberSequence`,
  `CategoryTheory.WaldhausenCategory.isCofiberSequence_iff`,
  `CategoryTheory.WaldhausenCategory.IsCofiberSequence.epi`,
  `CategoryTheory.WaldhausenCategory.cofiberObj`, `CategoryTheory.WaldhausenCategory.cofiberProj`,
  `CategoryTheory.WaldhausenCategory.isPushout_cofiberProj`,
  `CategoryTheory.WaldhausenCategory.isCofiberSequence_cofiberProj`.
- `CategoryTheory.WaldhausenCategory.IsExactFunctor`,
  `CategoryTheory.WaldhausenCategory.instIsExactFunctorId`,
  `CategoryTheory.WaldhausenCategory.instIsExactFunctorComp`,
  `CategoryTheory.WaldhausenCategory.IsExactFunctor.map_isCofiberSequence`,
  `CategoryTheory.WaldhausenCategory.IsExactFunctor.mapCofiberIso`,
  `CategoryTheory.WaldhausenCategory.IsExactFunctor.cofiberProj_mapCofiberIso_hom`.
- `CategoryTheory.isZero_prod_iff`, `CategoryTheory.isPushout_prod_iff`,
  `CategoryTheory.instCategoryWithCofibrationsProd`,
  `CategoryTheory.instWaldhausenCategoryProd`,
  `CategoryTheory.instIsExactFunctorProdFst`, `CategoryTheory.instIsExactFunctorProdSnd`.
-/

public section

namespace CategoryTheory
open Category Limits ZeroObject

universe v v' v'' u u' u''

/-! ### Categories with cofibrations and Waldhausen categories -/

/-- A Waldhausen category with cofibrations: a pointed category with a multiplicative class of
cofibrations containing all isomorphisms and morphisms out of zero objects, admitting pushouts
along cofibrations, and stable under cobase change. -/
class CategoryWithCofibrations (C : Type u) [Category.{v} C] extends HasZeroObject C where
  /-- The class of cofibrations $\mathrm{co}(\mathcal{C})$. -/
  cofibrations : MorphismProperty C
  /-- Cofibrations contain identities and are closed under composition. -/
  isMultiplicative_cofibrations : cofibrations.IsMultiplicative := by infer_instance
  /-- Every isomorphism is a cofibration (Cof 1). -/
  isomorphisms_le_cofibrations : MorphismProperty.isomorphisms C ≤ cofibrations
  /-- Every morphism out of a zero object is a cofibration (Cof 2). -/
  cofibration_of_isZero {Z X : C} (hZ : IsZero Z) (f : Z ⟶ X) : cofibrations f
  /-- Pushouts along cofibrations exist (Cof 3a). -/
  hasPushout_of_cofibration {A B X : C} (i : A ⟶ B) (g : A ⟶ X) (hi : cofibrations i) :
    HasPushout i g
  /-- Cofibrations are stable under cobase change (Cof 3b). -/
  isStableUnderCobaseChange_cofibrations :
    cofibrations.IsStableUnderCobaseChange := by infer_instance

attribute [instance] CategoryWithCofibrations.isMultiplicative_cofibrations
  CategoryWithCofibrations.isStableUnderCobaseChange_cofibrations

/-- A Waldhausen category: a category with cofibrations equipped with a multiplicative class of
weak equivalences containing all isomorphisms and satisfying the gluing lemma. -/
class WaldhausenCategory (C : Type u) [Category.{v} C] extends CategoryWithCofibrations C where
  /-- The class of weak equivalences $w\mathcal{C}$. -/
  weakEquivalences : MorphismProperty C
  /-- Weak equivalences contain identities and are closed under composition. -/
  isMultiplicative_weakEquivalences : weakEquivalences.IsMultiplicative := by infer_instance
  /-- Every isomorphism is a weak equivalence (Weq 1). -/
  isomorphisms_le_weakEquivalences : MorphismProperty.isomorphisms C ≤ weakEquivalences
  /-- Gluing lemma (Weq 2): in a commutative cube whose front and back faces are pushouts along
  cofibrations, if the three span maps are weak equivalences then the pushout map is one. -/
  gluing {A B X P A' B' X' P' : C}
    {i : A ⟶ B} {g : A ⟶ X} {inl : B ⟶ P} {inr : X ⟶ P}
    {i' : A' ⟶ B'} {g' : A' ⟶ X'} {inl' : B' ⟶ P'} {inr' : X' ⟶ P'}
    (sq : IsPushout i g inl inr) (sq' : IsPushout i' g' inl' inr')
    (hi : cofibrations i) (hi' : cofibrations i')
    (a : A ⟶ A') (b : B ⟶ B') (c : X ⟶ X') (y : P ⟶ P')
    (h₁ : i ≫ b = a ≫ i') (h₂ : g ≫ c = a ≫ g')
    (h₃ : inl ≫ y = b ≫ inl') (h₄ : inr ≫ y = c ≫ inr')
    (ha : weakEquivalences a) (hb : weakEquivalences b) (hc : weakEquivalences c) :
    weakEquivalences y

attribute [instance] WaldhausenCategory.isMultiplicative_weakEquivalences

namespace CategoryWithCofibrations
variable {C : Type u} [Category.{v} C] [CategoryWithCofibrations C]

/-- Every isomorphism in a category with cofibrations is a cofibration. -/
lemma cofibration_of_isIso {A B : C} (f : A ⟶ B) [IsIso f] : cofibrations f :=
  isomorphisms_le_cofibrations f (MorphismProperty.isomorphisms.infer_property f)

/-- Every identity morphism in a category with cofibrations is a cofibration. -/
lemma cofibration_id (A : C) : cofibrations (𝟙 A) := (cofibrations (C := C)).id_mem A

/-- The composition of two cofibrations is a cofibration. -/
lemma cofibration_comp {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
    (hf : cofibrations f) (hg : cofibrations g) : cofibrations (f ≫ g) :=
  (cofibrations (C := C)).comp_mem f g hf hg

/-- The cobase change of a cofibration along any morphism is a cofibration. -/
lemma cofibration_of_isPushout {A B X P : C} {i : A ⟶ B} {g : A ⟶ X}
    {inl : B ⟶ P} {inr : X ⟶ P} (sq : IsPushout i g inl inr) (hi : cofibrations i) :
    cofibrations inr := MorphismProperty.IsStableUnderCobaseChange.of_isPushout sq.flip hi
end CategoryWithCofibrations

namespace WaldhausenCategory
open CategoryWithCofibrations

section Cofibers
variable {C : Type u} [Category.{v} C] [CategoryWithCofibrations C]
/-- A cofiber sequence $A \xrightarrow{i} B \xrightarrow{p} Q$: $i$ is a cofibration and $Q$ is
the pushout of $i$ along $A \to 0$. -/
@[expose] def IsCofiberSequence {A B Q : C} (i : A ⟶ B) (p : B ⟶ Q) : Prop :=
  cofibrations i ∧ IsPushout i ((isZero_zero C).from_ A) p ((isZero_zero C).to_ Q)

/-- Characterization of a cofiber sequence as a cofibration together with its zero-object
pushout square. -/
@[grind =] lemma isCofiberSequence_iff {A B Q : C} (i : A ⟶ B) (p : B ⟶ Q) :
    IsCofiberSequence i p ↔
      cofibrations i ∧ IsPushout i ((isZero_zero C).from_ A) p ((isZero_zero C).to_ Q) := Iff.rfl

/-- The quotient projection in a cofiber sequence is an epimorphism. -/
lemma IsCofiberSequence.epi {A B Q : C} {i : A ⟶ B} {p : B ⟶ Q} (h : IsCofiberSequence i p) :
    Epi p := ⟨fun _ _ huv ↦ h.2.hom_ext huv ((isZero_zero C).eq_of_src _ _)⟩

/-- Chosen cofiber $B / A \coloneqq B \cup_A 0$ of a cofibration $i : A \rightarrowtail B$. -/
noncomputable def cofiberObj {A B : C} (i : A ⟶ B) (hi : cofibrations i) : C :=
  have := hasPushout_of_cofibration i ((isZero_zero C).from_ A) hi
  pushout i ((isZero_zero C).from_ A)

/-- Canonical quotient projection $B \twoheadrightarrow B / A$ onto the cofiber of $i$. -/
noncomputable def cofiberProj {A B : C} (i : A ⟶ B) (hi : cofibrations i) : B ⟶ cofiberObj i hi :=
  have := hasPushout_of_cofibration i ((isZero_zero C).from_ A) hi
  pushout.inl i ((isZero_zero C).from_ A)

/-- Defining pushout square for the cofiber $B / A = B \cup_A 0$. -/
theorem isPushout_cofiberProj {A B : C} (i : A ⟶ B) (hi : cofibrations i) :
    IsPushout i ((isZero_zero C).from_ A) (cofiberProj i hi)
      ((isZero_zero C).to_ (cofiberObj i hi)) := by
  have := hasPushout_of_cofibration i ((isZero_zero C).from_ A) hi
  dsimp only [cofiberObj, cofiberProj]
  rw [show (isZero_zero C).to_ _ = pushout.inr i ((isZero_zero C).from_ A) from
    (isZero_zero C).eq_of_src _ _]
  exact IsPushout.of_hasPushout i ((isZero_zero C).from_ A)

/-- Every cofibration and its cofiber projection form a cofiber sequence. -/
theorem isCofiberSequence_cofiberProj {A B : C} (i : A ⟶ B) (hi : cofibrations i) :
    IsCofiberSequence i (cofiberProj i hi) := ⟨hi, isPushout_cofiberProj i hi⟩
end Cofibers

section ExactFunctors
variable {C : Type u} [Category.{v} C] [WaldhausenCategory C]
variable {D : Type u'} [Category.{v'} D] [WaldhausenCategory D]
variable {E : Type u''} [Category.{v''} E] [WaldhausenCategory E]

/-- Every isomorphism in a Waldhausen category is a weak equivalence. -/
lemma weakEquivalence_of_isIso {A B : C} (f : A ⟶ B) [IsIso f] : weakEquivalences f :=
  isomorphisms_le_weakEquivalences f (MorphismProperty.isomorphisms.infer_property f)

/-- An exact functor between Waldhausen categories preserves zero objects, cofibrations, weak
equivalences, and pushouts along cofibrations. -/
class IsExactFunctor (F : C ⥤ D) : Prop where
  /-- Exact functors preserve zero objects. -/
  map_isZero {Z : C} (hZ : IsZero Z) : IsZero (F.obj Z)
  /-- Exact functors preserve cofibrations. -/
  map_cofibration {A B : C} (i : A ⟶ B) (hi : cofibrations i) : cofibrations (F.map i)
  /-- Exact functors preserve weak equivalences. -/
  map_weakEquivalence {A B : C} (w : A ⟶ B) (hw : weakEquivalences w) : weakEquivalences (F.map w)
  /-- Exact functors preserve pushouts along cofibrations. -/
  map_isPushout {A B X P : C} {i : A ⟶ B} {g : A ⟶ X} {inl : B ⟶ P} {inr : X ⟶ P}
    (hi : cofibrations i) (sq : IsPushout i g inl inr) :
    IsPushout (F.map i) (F.map g) (F.map inl) (F.map inr)

/-- The identity functor on a Waldhausen category is exact. -/
instance instIsExactFunctorId : IsExactFunctor (𝟭 C) where
  map_isZero hZ := hZ; map_cofibration _ hi := hi
  map_weakEquivalence _ hw := hw; map_isPushout _ sq := sq

/-- The composite of two exact functors between Waldhausen categories is exact. -/
instance instIsExactFunctorComp (F : C ⥤ D) (G : D ⥤ E) [IsExactFunctor F] [IsExactFunctor G] :
    IsExactFunctor (F ⋙ G) where
  map_isZero hZ := IsExactFunctor.map_isZero (F := G) (IsExactFunctor.map_isZero (F := F) hZ)
  map_cofibration i hi :=
    IsExactFunctor.map_cofibration (F := G) _ (IsExactFunctor.map_cofibration (F := F) i hi)
  map_weakEquivalence w hw :=
    IsExactFunctor.map_weakEquivalence (F := G) _ (IsExactFunctor.map_weakEquivalence (F := F) w hw)
  map_isPushout hi sq := IsExactFunctor.map_isPushout (F := G)
    (IsExactFunctor.map_cofibration (F := F) _ hi) (IsExactFunctor.map_isPushout (F := F) hi sq)

/-- Exact functors between Waldhausen categories preserve cofiber sequences. -/
lemma IsExactFunctor.map_isCofiberSequence (F : C ⥤ D) [IsExactFunctor F]
    {A B Q : C} {i : A ⟶ B} {p : B ⟶ Q} (h : IsCofiberSequence i p) :
    IsCofiberSequence (F.map i) (F.map p) :=
  ⟨IsExactFunctor.map_cofibration (F := F) i h.1,
    (IsExactFunctor.map_isPushout (F := F) h.1 h.2).of_iso (Iso.refl _) (Iso.refl _)
      ((IsExactFunctor.map_isZero (F := F) (isZero_zero C)).iso (isZero_zero D)) (Iso.refl _)
      (by simp) ((isZero_zero D).eq_of_tgt _ _) (by simp)
      ((IsExactFunctor.map_isZero (F := F) (isZero_zero C)).eq_of_src _ _)⟩

/-- Every exact functor preserves cofibers up to canonical isomorphism
$F(B / A) \cong F(B) / F(A)$. -/
noncomputable def IsExactFunctor.mapCofiberIso (F : C ⥤ D) [IsExactFunctor F]
    {A B : C} (i : A ⟶ B) (hi : cofibrations i) :
    F.obj (cofiberObj i hi) ≅ cofiberObj (F.map i) (IsExactFunctor.map_cofibration (F := F) i hi) :=
  (IsExactFunctor.map_isCofiberSequence F (isCofiberSequence_cofiberProj i hi)).2.isoIsPushout
    _ _ (isPushout_cofiberProj (F.map i) (IsExactFunctor.map_cofibration (F := F) i hi))

/-- Compatibility of the canonical cofiber comparison isomorphism with cofiber projections. -/
@[reassoc (attr := simp)]
lemma IsExactFunctor.cofiberProj_mapCofiberIso_hom (F : C ⥤ D) [IsExactFunctor F]
    {A B : C} (i : A ⟶ B) (hi : cofibrations i) :
    F.map (cofiberProj i hi) ≫ (IsExactFunctor.mapCofiberIso F i hi).hom =
      cofiberProj (F.map i) (IsExactFunctor.map_cofibration (F := F) i hi) :=
  IsPushout.inl_isoIsPushout_hom _ _ _ _
end ExactFunctors
end WaldhausenCategory

/-! ### Product Waldhausen category -/

section ProductWaldhausen
open CategoryWithCofibrations WaldhausenCategory
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- An object in $\mathcal{C} \times \mathcal{D}$ is zero if and only if both components are
zero. -/
lemma isZero_prod_iff (Z : C × D) : IsZero Z ↔ IsZero Z.1 ∧ IsZero Z.2 :=
  ⟨fun hZ ↦ ⟨⟨fun X ↦ ⟨⟨⟨(hZ.to_ (X, Z.2)).1⟩, fun a ↦ congrArg _root_.Prod.fst
      (hZ.eq_of_src ((a, 𝟙 Z.2) : Z ⟶ (X, Z.2)) _)⟩⟩, fun X ↦ ⟨⟨⟨(hZ.from_ (X, Z.2)).1⟩,
      fun a ↦ congrArg _root_.Prod.fst (hZ.eq_of_tgt ((a, 𝟙 Z.2) : (X, Z.2) ⟶ Z) _)⟩⟩⟩,
    ⟨fun Y ↦ ⟨⟨⟨(hZ.to_ (Z.1, Y)).2⟩, fun b ↦ congrArg _root_.Prod.snd
      (hZ.eq_of_src ((𝟙 Z.1, b) : Z ⟶ (Z.1, Y)) _)⟩⟩, fun Y ↦ ⟨⟨⟨(hZ.from_ (Z.1, Y)).2⟩,
      fun b ↦ congrArg _root_.Prod.snd (hZ.eq_of_tgt ((𝟙 Z.1, b) : (Z.1, Y) ⟶ Z) _)⟩⟩⟩⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨fun X ↦ ⟨⟨⟨(h₁.to_ X.1, h₂.to_ X.2)⟩,
      fun f ↦ Prod.hom_ext (h₁.eq_of_src f.1 _) (h₂.eq_of_src f.2 _)⟩⟩,
    fun X ↦ ⟨⟨⟨(h₁.from_ X.1, h₂.from_ X.2)⟩,
      fun f ↦ Prod.hom_ext (h₁.eq_of_tgt f.1 _) (h₂.eq_of_tgt f.2 _)⟩⟩⟩⟩

private lemma isPushout_fst_of_prod {X Y Z W : C × D} {f : X ⟶ Y} {g : X ⟶ Z}
    {inl : Y ⟶ W} {inr : Z ⟶ W} (sq : IsPushout f g inl inr) :
    IsPushout f.1 g.1 inl.1 inr.1 := by
  have hw₂ : f.2 ≫ inl.2 = g.2 ≫ inr.2 := congrArg _root_.Prod.snd sq.w
  let inl' (s : PushoutCocone f.1 g.1) : Y ⟶ (s.pt, W.2) := (s.inl, inl.2)
  let inr' (s : PushoutCocone f.1 g.1) : Z ⟶ (s.pt, W.2) := (s.inr, inr.2)
  let hc (s : PushoutCocone f.1 g.1) : f ≫ inl' s = g ≫ inr' s := Prod.hom_ext s.condition hw₂
  exact { w := congrArg _root_.Prod.fst sq.w, isColimit' := ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ (sq.desc (inl' s) (inr' s) (hc s)).1)
    (fun s ↦ congrArg _root_.Prod.fst (sq.inl_desc (inl' s) (inr' s) (hc s)))
    (fun s ↦ congrArg _root_.Prod.fst (sq.inr_desc (inl' s) (inr' s) (hc s)))
    (fun s m h₁ h₂ ↦
      let hl := sq.inl_desc (inl' s) (inr' s) (hc s)
      let hr := sq.inr_desc (inl' s) (inr' s) (hc s)
      congrArg _root_.Prod.fst (sq.hom_ext (k := ((m, 𝟙 W.2) : W ⟶ (s.pt, W.2)))
        (l := sq.desc (inl' s) (inr' s) (hc s))
        (Prod.hom_ext (h₁.trans (congrArg _root_.Prod.fst hl).symm)
          ((comp_id inl.2).trans (congrArg _root_.Prod.snd hl).symm))
        (Prod.hom_ext (h₂.trans (congrArg _root_.Prod.fst hr).symm)
          ((comp_id inr.2).trans (congrArg _root_.Prod.snd hr).symm))))⟩ }

/-- A square in $\mathcal{C} \times \mathcal{D}$ is a pushout if and only if both component
squares are pushouts. -/
lemma isPushout_prod_iff {X Y Z W : C × D} {f : X ⟶ Y} {g : X ⟶ Z} {inl : Y ⟶ W} {inr : Z ⟶ W} :
    IsPushout f g inl inr ↔ IsPushout f.1 g.1 inl.1 inr.1 ∧ IsPushout f.2 g.2 inl.2 inr.2 :=
  ⟨fun sq ↦ ⟨isPushout_fst_of_prod sq, isPushout_fst_of_prod (sq.map (Prod.braiding C D).functor)⟩,
   fun ⟨sq₁, sq₂⟩ ↦ { w := Prod.hom_ext sq₁.w sq₂.w, isColimit' := ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ (sq₁.desc s.inl.1 s.inr.1 (congrArg _root_.Prod.fst s.condition),
      sq₂.desc s.inl.2 s.inr.2 (congrArg _root_.Prod.snd s.condition)))
    (fun _ ↦ Prod.hom_ext (sq₁.inl_desc _ _ _) (sq₂.inl_desc _ _ _))
    (fun _ ↦ Prod.hom_ext (sq₁.inr_desc _ _ _) (sq₂.inr_desc _ _ _))
    (fun _ _ h₁ h₂ ↦ Prod.hom_ext
      (sq₁.hom_ext (by simpa using congrArg _root_.Prod.fst h₁)
        (by simpa using congrArg _root_.Prod.fst h₂))
      (sq₂.hom_ext (by simpa using congrArg _root_.Prod.snd h₁)
        (by simpa using congrArg _root_.Prod.snd h₂)))⟩ }⟩

/-- Componentwise category-with-cofibrations structure on $\mathcal{C} \times \mathcal{D}$. -/
noncomputable instance instCategoryWithCofibrationsProd [CategoryWithCofibrations C]
    [CategoryWithCofibrations D] : CategoryWithCofibrations (C × D) where
  zero := ⟨(0, 0), (isZero_prod_iff (0, 0)).2 ⟨isZero_zero C, isZero_zero D⟩⟩
  cofibrations _ _ f := cofibrations f.1 ∧ cofibrations f.2
  isMultiplicative_cofibrations :=
    { id_mem := fun X ↦ ⟨cofibration_id X.1, cofibration_id X.2⟩
      comp_mem := fun _ _ hf hg ↦ ⟨cofibration_comp hf.1 hg.1, cofibration_comp hf.2 hg.2⟩ }
  isomorphisms_le_cofibrations _ _ f (_ : IsIso f) :=
    have : IsIso f.1 := inferInstanceAs (IsIso ((CategoryTheory.Prod.fst C D).map f))
    have : IsIso f.2 := inferInstanceAs (IsIso ((CategoryTheory.Prod.snd C D).map f))
    ⟨cofibration_of_isIso f.1, cofibration_of_isIso f.2⟩
  cofibration_of_isZero hZ f := ⟨cofibration_of_isZero ((isZero_prod_iff _).1 hZ).1 f.1,
    cofibration_of_isZero ((isZero_prod_iff _).1 hZ).2 f.2⟩
  hasPushout_of_cofibration f g hf := by
    have h1 := hasPushout_of_cofibration f.1 g.1 hf.1
    have h2 := hasPushout_of_cofibration f.2 g.2 hf.2
    exact (isPushout_prod_iff (W := (pushout f.1 g.1, pushout f.2 g.2))
      (inl := (pushout.inl f.1 g.1, pushout.inl f.2 g.2))
      (inr := (pushout.inr f.1 g.1, pushout.inr f.2 g.2)) |>.2
      ⟨IsPushout.of_hasPushout f.1 g.1, IsPushout.of_hasPushout f.2 g.2⟩).hasPushout
  isStableUnderCobaseChange_cofibrations := ⟨fun sq hf ↦
    ⟨cofibration_of_isPushout (isPushout_prod_iff.1 sq.flip).1 hf.1,
      cofibration_of_isPushout (isPushout_prod_iff.1 sq.flip).2 hf.2⟩⟩

/-- A morphism in $\mathcal{C} \times \mathcal{D}$ is a cofibration if and only if both
components are cofibrations. -/
@[simp] lemma cofibration_prod_iff [CategoryWithCofibrations C] [CategoryWithCofibrations D]
    {X Y : C × D} (f : X ⟶ Y) : cofibrations f ↔ cofibrations f.1 ∧ cofibrations f.2 := by rfl

/-- Componentwise Waldhausen category structure on $\mathcal{C} \times \mathcal{D}$. -/
noncomputable instance instWaldhausenCategoryProd [WaldhausenCategory C] [WaldhausenCategory D] :
    WaldhausenCategory (C × D) where
  weakEquivalences _ _ f := weakEquivalences f.1 ∧ weakEquivalences f.2
  isMultiplicative_weakEquivalences :=
    { id_mem := fun X ↦
        ⟨(weakEquivalences (C := C)).id_mem X.1, (weakEquivalences (C := D)).id_mem X.2⟩
      comp_mem := fun f g hf hg ↦ ⟨(weakEquivalences (C := C)).comp_mem f.1 g.1 hf.1 hg.1,
        (weakEquivalences (C := D)).comp_mem f.2 g.2 hf.2 hg.2⟩ }
  isomorphisms_le_weakEquivalences _ _ f (_ : IsIso f) :=
    have : IsIso f.1 := inferInstanceAs (IsIso ((CategoryTheory.Prod.fst C D).map f))
    have : IsIso f.2 := inferInstanceAs (IsIso ((CategoryTheory.Prod.snd C D).map f))
    ⟨weakEquivalence_of_isIso f.1, weakEquivalence_of_isIso f.2⟩
  gluing sq sq' hi hi' a b c y h₁ h₂ h₃ h₄ ha hb hc := by
    rw [cofibration_prod_iff] at hi hi'
    exact ⟨gluing (isPushout_prod_iff.1 sq).1 (isPushout_prod_iff.1 sq').1 hi.1 hi'.1
        a.1 b.1 c.1 y.1 (congrArg _root_.Prod.fst h₁) (congrArg _root_.Prod.fst h₂)
        (congrArg _root_.Prod.fst h₃) (congrArg _root_.Prod.fst h₄) ha.1 hb.1 hc.1,
      gluing (isPushout_prod_iff.1 sq).2 (isPushout_prod_iff.1 sq').2 hi.2 hi'.2
        a.2 b.2 c.2 y.2 (congrArg _root_.Prod.snd h₁) (congrArg _root_.Prod.snd h₂)
        (congrArg _root_.Prod.snd h₃) (congrArg _root_.Prod.snd h₄) ha.2 hb.2 hc.2⟩

/-- A morphism in $\mathcal{C} \times \mathcal{D}$ is a weak equivalence if and only if both
components are weak equivalences. -/
@[simp] lemma weakEquivalence_prod_iff [WaldhausenCategory C] [WaldhausenCategory D]
    {X Y : C × D} (f : X ⟶ Y) :
    weakEquivalences f ↔ weakEquivalences f.1 ∧ weakEquivalences f.2 := by rfl

/-- The first projection $\mathcal{C} \times \mathcal{D} \to \mathcal{C}$ is exact. -/
instance instIsExactFunctorProdFst [WaldhausenCategory C] [WaldhausenCategory D] :
    IsExactFunctor (CategoryTheory.Prod.fst C D) where
  map_isZero hZ := ((isZero_prod_iff _).1 hZ).1
  map_cofibration _ hf := ((cofibration_prod_iff _).1 hf).1
  map_weakEquivalence _ hf := ((weakEquivalence_prod_iff _).1 hf).1
  map_isPushout _ sq := (isPushout_prod_iff.1 sq).1

/-- The second projection $\mathcal{C} \times \mathcal{D} \to \mathcal{D}$ is exact. -/
instance instIsExactFunctorProdSnd [WaldhausenCategory C] [WaldhausenCategory D] :
    IsExactFunctor (CategoryTheory.Prod.snd C D) where
  map_isZero hZ := ((isZero_prod_iff _).1 hZ).2
  map_cofibration _ hf := ((cofibration_prod_iff _).1 hf).2
  map_weakEquivalence _ hf := ((weakEquivalence_prod_iff _).1 hf).2
  map_isPushout _ sq := (isPushout_prod_iff.1 sq).2
end ProductWaldhausen

end CategoryTheory
