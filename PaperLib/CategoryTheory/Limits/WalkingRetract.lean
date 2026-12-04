module

public import PaperLib.CategoryTheory.FiberedCategory.CartesianArrow
public import PaperLib.CategoryTheory.FiberedCategory.DiscreteFibration

/-!
# The Walking Retract Category and Pullback Stability of Sections

This module constructs the walking retract category `CategoryTheory.WalkingRetract` ($\mathbb{R}$),
establishes its equivalence with retract diagrams `CategoryTheory.RetractDiagram` in any category,
proves its pushout presentation $\mathbb{R} \simeq \mathbf{3} \sqcup_{\mathbf{2}} \mathbf{1}$ in
`Cat`, develops object and arrow evaluation functors together with the wide subcategory
`CategoryTheory.WalkingRetract.Cart` of equifibered morphisms, and proves pullback cancellation for
section squares, pullback stability of sections, and the discrete fibration theorem for the
cartesian retraction-arrow functor `WalkingRetract.retractionArrowCart`.

## Main declarations

- `CategoryTheory.WalkingRetract`, `CategoryTheory.WalkingRetract.Hom`,
  `CategoryTheory.WalkingRetract.instSmallCategory`,
  `CategoryTheory.WalkingRetract.universalRetract`: the walking retract category with objects `r`,
  `c`, generating section `d2 : r ⟶ c`, retraction `d0 : c ⟶ r`, idempotent `e = d0 ≫ d2 : c ⟶ c`,
  finite hom-set cardinalities (`1, 1, 1, 2`), and universal retract exhibit.
- `CategoryTheory.RetractDiagram`, `CategoryTheory.RetractDiagram.Hom`,
  `CategoryTheory.WalkingRetract.ofRetract`, `CategoryTheory.WalkingRetract.toRetract`,
  `CategoryTheory.WalkingRetract.ofRetractArrow`,
  `CategoryTheory.WalkingRetract.functorEquivRetractDiagram`: retract diagrams, morphisms, and the
  equivalence `(WalkingRetract ⥤ C) ≌ RetractDiagram C`.
- `CategoryTheory.WalkingRetract.d1Functor`, `CategoryTheory.WalkingRetract.toOneFunctor`,
  `CategoryTheory.WalkingRetract.qFunctor`, `CategoryTheory.WalkingRetract.jFunctor`,
  `CategoryTheory.WalkingRetract.pushoutFunctorEquiv`,
  `CategoryTheory.WalkingRetract.isPushout_cat`,
  `CategoryTheory.WalkingRetract.fullyFaithfulWhiskeringLeftQ`: strict pushout presentation
  $\mathbb{R} \simeq \mathbf{3} \sqcup_{\mathbf{2}} \mathbf{1}$ in `Cat` and full faithfulness of
  precomposition along `qFunctor`.
- `CategoryTheory.WalkingRetract.evalR`, `CategoryTheory.WalkingRetract.evalC`,
  `CategoryTheory.WalkingRetract.retractionArrow`, `CategoryTheory.WalkingRetract.sectionArrow`,
  `CategoryTheory.WalkingRetract.equifiberedMorphismProperty`,
  `CategoryTheory.WalkingRetract.Cart`: evaluation functors and the wide subcategory of equifibered
  morphisms of retract diagrams.
- `CategoryTheory.isPullback_section_of_isPullback_retraction`,
  `CategoryTheory.IsPullback.pullbackSection`,
  `CategoryTheory.IsPullback.isPullback_pullbackSection`,
  `CategoryTheory.WalkingRetract.equifibered_iff_isPullback_retraction`,
  `CategoryTheory.WalkingRetract.retractionArrowCart`,
  `CategoryTheory.WalkingRetract.isDiscreteFibration_retractionArrowCart`: automatic pullback of
  section squares, pullback stability of sections, retraction-square characterization of equifibered
  morphisms, and the discrete fibration property of `retractionArrowCart`.
- `CategoryTheory.WalkingRetract.not_isIso_e`,
  `CategoryTheory.WalkingRetract.exists_nontrivial_equifiberedMorphismProperty`,
  `CategoryTheory.WalkingRetract.exists_nontrivial_not_equifiberedMorphismProperty`: nontrivial
  positive and negative witnesses.
-/

@[expose] public section

namespace CategoryTheory

section WalkingRetractCategory

/-- Objects of the walking retract category: the retract object `r` and the center object `c`. -/
inductive WalkingRetract : Type
  /-- The retract object `r`. -/
  | r
  /-- The center object `c`. -/
  | c
  deriving DecidableEq

namespace WalkingRetract

/-- `WalkingRetract` is nontrivial, witnessed by `r ≠ c`. -/
instance instNontrivial : Nontrivial WalkingRetract :=
  ⟨.r, .c, by decide⟩

/-- `WalkingRetract` is finite with two elements `r` and `c`. -/
instance instFintype : Fintype WalkingRetract where
  elems := {.r, .c}
  complete := fun x ↦ by cases x <;> simp

/-- `WalkingRetract` has cardinality `2`. -/
@[simp, grind =]
lemma card : Fintype.card WalkingRetract = 2 := rfl

/-- Morphisms in the walking retract category: identities, the generating section `d2 : r ⟶ c`,
the generating retraction `d0 : c ⟶ r`, and the idempotent `e : c ⟶ c` (`d0 ≫ d2`). -/
inductive Hom : WalkingRetract → WalkingRetract → Type
  /-- Identity morphism on `X`. -/
  | id (X : WalkingRetract) : Hom X X
  /-- Generating section `d² : r ⟶ c`. -/
  | d2 : Hom .r .c
  /-- Generating retraction `d⁰ : c ⟶ r`. -/
  | d0 : Hom .c .r
  /-- Generating idempotent `e = d⁰ ≫ d² : c ⟶ c`. -/
  | e : Hom .c .c

/-- Decidable equality on hom-types of `WalkingRetract`. -/
instance Hom.instDecidableEq : ∀ {X Y : WalkingRetract}, DecidableEq (Hom X Y)
  | .r, .r, .id .r, .id .r => isTrue rfl
  | .r, .c, .d2, .d2 => isTrue rfl
  | .c, .r, .d0, .d0 => isTrue rfl
  | .c, .c, .id .c, .id .c => isTrue rfl
  | .c, .c, .id .c, .e => isFalse (by intro h; cases h)
  | .c, .c, .e, .id .c => isFalse (by intro h; cases h)
  | .c, .c, .e, .e => isTrue rfl

/-- Diagrammatic composition of morphisms in `WalkingRetract`, determined by `d2 ≫ d0 = 𝟙 r` and
`d0 ≫ d2 = e`. -/
def Hom.comp : ∀ {X Y Z : WalkingRetract}, Hom X Y → Hom Y Z → Hom X Z
  | _, _, _, .id _, g => g
  | _, _, _, f, .id _ => f
  | .r, .c, .r, .d2, .d0 => .id .r
  | .r, .c, .c, .d2, .e => .d2
  | .c, .r, .c, .d0, .d2 => .e
  | .c, .c, .r, .e, .d0 => .d0
  | .c, .c, .c, .e, .e => .e

/-- Small category structure on `WalkingRetract`. -/
instance instSmallCategory : SmallCategory WalkingRetract where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := by
    intro X Y f
    cases f <;> rfl
  comp_id := by
    intro X Y f
    cases f <;> rfl
  assoc := by
    intro W X Y Z f g h
    cases f <;> cases g <;> cases h <;> rfl

/-- In `WalkingRetract`, `d2` is a section of `d0`: `d2 ≫ d0 = 𝟙 r`. -/
@[simp, grind =]
lemma d2_comp_d0 :
    (Hom.d2 ≫ Hom.d0 : WalkingRetract.r ⟶ WalkingRetract.r) = 𝟙 WalkingRetract.r := rfl

/-- In `WalkingRetract`, `d0 ≫ d2 = e`. -/
@[simp, grind =]
lemma d0_comp_d2 : (Hom.d0 ≫ Hom.d2 : WalkingRetract.c ⟶ WalkingRetract.c) = Hom.e := rfl

/-- The endomorphism `e : c ⟶ c` is idempotent. -/
@[simp, grind =]
lemma e_comp_e : (Hom.e ≫ Hom.e : WalkingRetract.c ⟶ WalkingRetract.c) = Hom.e := rfl

/-- Composing `d2` with `e` yields `d2`. -/
@[simp, grind =]
lemma d2_comp_e : (Hom.d2 ≫ Hom.e : WalkingRetract.r ⟶ WalkingRetract.c) = Hom.d2 := rfl

/-- Composing `e` with `d0` yields `d0`. -/
@[simp, grind =]
lemma e_comp_d0 : (Hom.e ≫ Hom.d0 : WalkingRetract.c ⟶ WalkingRetract.r) = Hom.d0 := rfl

/-- The idempotent `e : c ⟶ c` is distinct from `𝟙 c`. -/
lemma e_ne_id : (Hom.e : WalkingRetract.c ⟶ WalkingRetract.c) ≠ 𝟙 WalkingRetract.c := by
  intro h
  cases h

/-- The idempotent `e : c ⟶ c` is not an isomorphism in `WalkingRetract`. -/
theorem not_isIso_e : ¬ @IsIso WalkingRetract _ .c .c Hom.e := by
  intro h
  have hinv := @IsIso.hom_inv_id WalkingRetract _ .c .c Hom.e h
  have hcomp : ((Hom.e : WalkingRetract.c ⟶ WalkingRetract.c) ≫
      @inv WalkingRetract _ .c .c Hom.e h) =
      (Hom.e ≫ Hom.e : WalkingRetract.c ⟶ WalkingRetract.c) ≫
        @inv WalkingRetract _ .c .c Hom.e h := by rw [e_comp_e]
  rw [hinv, Category.assoc, hinv, Category.comp_id] at hcomp
  exact e_ne_id hcomp.symm

/-- Every endomorphism of `r` in `WalkingRetract` equals `𝟙 r`. -/
lemma hom_r_r_eq (f : WalkingRetract.r ⟶ WalkingRetract.r) : f = 𝟙 WalkingRetract.r := by
  cases f; rfl

/-- Every morphism `r ⟶ c` in `WalkingRetract` equals `Hom.d2`. -/
lemma hom_r_c_eq (f : WalkingRetract.r ⟶ WalkingRetract.c) : f = Hom.d2 := by
  cases f; rfl

/-- Every morphism `c ⟶ r` in `WalkingRetract` equals `Hom.d0`. -/
lemma hom_c_r_eq (f : WalkingRetract.c ⟶ WalkingRetract.r) : f = Hom.d0 := by
  cases f; rfl

/-- Every endomorphism of `c` in `WalkingRetract` is either `𝟙 c` or `Hom.e`. -/
lemma hom_c_c_eq (f : WalkingRetract.c ⟶ WalkingRetract.c) :
    f = 𝟙 WalkingRetract.c ∨ f = Hom.e := by
  cases f
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Decidable equality on `X ⟶ Y` in `WalkingRetract`. -/
instance instDecidableEqHom (X Y : WalkingRetract) : DecidableEq (X ⟶ Y) :=
  Hom.instDecidableEq

/-- Finiteness of each hom-set `X ⟶ Y` in `WalkingRetract`. -/
instance Hom.instFintype : ∀ (X Y : WalkingRetract), Fintype (X ⟶ Y)
  | .r, .r => ⟨{𝟙 WalkingRetract.r}, fun f ↦ by simp [hom_r_r_eq f]⟩
  | .r, .c => ⟨{Hom.d2}, fun f ↦ by simp [hom_r_c_eq f]⟩
  | .c, .r => ⟨{Hom.d0}, fun f ↦ by simp [hom_c_r_eq f]⟩
  | .c, .c => ⟨{𝟙 WalkingRetract.c, Hom.e}, fun f ↦ by
      rcases hom_c_c_eq f with rfl | rfl <;> simp⟩

/-- The hom-set `r ⟶ r` has cardinality `1`. -/
@[simp, grind =]
lemma card_hom_r_r : Fintype.card (WalkingRetract.r ⟶ WalkingRetract.r) = 1 := rfl

/-- The hom-set `r ⟶ c` has cardinality `1`. -/
@[simp, grind =]
lemma card_hom_r_c : Fintype.card (WalkingRetract.r ⟶ WalkingRetract.c) = 1 := rfl

/-- The hom-set `c ⟶ r` has cardinality `1`. -/
@[simp, grind =]
lemma card_hom_c_r : Fintype.card (WalkingRetract.c ⟶ WalkingRetract.r) = 1 := rfl

/-- The hom-set `c ⟶ c` has cardinality `2`. -/
@[simp, grind =]
lemma card_hom_c_c : Fintype.card (WalkingRetract.c ⟶ WalkingRetract.c) = 2 := by
  change ({𝟙 WalkingRetract.c, Hom.e} : Finset (WalkingRetract.c ⟶ WalkingRetract.c)).card = 2
  rw [Finset.card_pair e_ne_id.symm]

/-- The universal retract exhibiting `WalkingRetract.r` as a retract of `WalkingRetract.c` via
`(Hom.d2, Hom.d0)`. -/
@[simps]
def universalRetract : Retract WalkingRetract.r WalkingRetract.c where
  i := Hom.d2
  r := Hom.d0
  retract := d2_comp_d0

/-- Definitional expansion of `WalkingRetract.universalRetract`. -/
lemma universalRetract_def :
    universalRetract = { i := Hom.d2, r := Hom.d0, retract := d2_comp_d0 } := rfl

end WalkingRetract

end WalkingRetractCategory

section RetractDiagrams

variable {C : Type*} [Category* C]

/-- A retract diagram in a category `C`, bundling objects `r`, `c` and a `Retract r c`. -/
structure RetractDiagram (C : Type*) [Category* C] where
  /-- The retract object. -/
  r : C
  /-- The center object. -/
  c : C
  /-- The retract structure exhibiting `r` as a retract of `c`. -/
  retract : Retract r c

namespace RetractDiagram

/-- Morphisms of retract diagrams in `C`: pairs `(u, v)` commuting with both the section and the
retraction. -/
@[ext]
structure Hom (X Y : RetractDiagram C) where
  /-- Component on the retract objects. -/
  u : X.r ⟶ Y.r
  /-- Component on the center objects. -/
  v : X.c ⟶ Y.c
  /-- Compatibility with sections: `X.retract.i ≫ v = u ≫ Y.retract.i`. -/
  i_comm : X.retract.i ≫ v = u ≫ Y.retract.i := by cat_disch
  /-- Compatibility with retractions: `X.retract.r ≫ u = v ≫ Y.retract.r`. -/
  r_comm : X.retract.r ≫ u = v ≫ Y.retract.r := by cat_disch

attribute [reassoc (attr := simp)] Hom.i_comm Hom.r_comm

/-- Category structure on `RetractDiagram C` with componentwise identities and composition. -/
@[simps! id_u id_v comp_u comp_v]
instance instCategory : Category (RetractDiagram C) where
  Hom := Hom
  id X := ⟨𝟙 X.r, 𝟙 X.c, by simp, by simp⟩
  comp f g := ⟨f.u ≫ g.u, f.v ≫ g.v, by simp, by simp⟩

/-- Extensionality for morphisms in `RetractDiagram C` via their `u` and `v` components. -/
@[ext]
lemma hom_ext {X Y : RetractDiagram C} {f g : X ⟶ Y} (hu : f.u = g.u) (hv : f.v = g.v) :
    f = g := Hom.ext hu hv

end RetractDiagram

namespace WalkingRetract

/-- Extract the `Retract (F.obj .r) (F.obj .c)` determined by a functor `F : WalkingRetract ⥤ C`. -/
@[simps!]
def toRetract (F : WalkingRetract ⥤ C) : Retract (F.obj .r) (F.obj .c) :=
  universalRetract.map F

/-- Definitional expansion of `WalkingRetract.toRetract`. -/
lemma toRetract_def (F : WalkingRetract ⥤ C) : toRetract F = universalRetract.map F := rfl

/-- Construct a functor `WalkingRetract ⥤ C` from a `Retract X Y` in `C`. -/
def ofRetract {X Y : C} (h : Retract X Y) : WalkingRetract ⥤ C where
  obj
    | .r => X
    | .c => Y
  map
    | .id .r => 𝟙 X
    | .id .c => 𝟙 Y
    | .d2 => h.i
    | .d0 => h.r
    | .e => h.r ≫ h.i
  map_id Z := by cases Z <;> rfl
  map_comp {W A B} f g := by
    cases f with
    | id =>
      cases W <;> cases g
      · exact (Category.id_comp _).symm
      · exact (Category.id_comp _).symm
      · exact (Category.id_comp _).symm
      · exact (Category.id_comp _).symm
      · exact (Category.id_comp _).symm
    | d2 =>
      cases g
      · exact (Category.comp_id _).symm
      · exact h.retract.symm
      · simp
    | d0 =>
      cases g
      · exact (Category.comp_id _).symm
      · rfl
    | e =>
      cases g
      · exact (Category.comp_id _).symm
      · simp
      · simp

/-- Value of `ofRetract h` on `WalkingRetract.r`. -/
@[simp, grind =]
lemma ofRetract_obj_r {X Y : C} (h : Retract X Y) : (ofRetract h).obj .r = X := rfl

/-- Value of `ofRetract h` on `WalkingRetract.c`. -/
@[simp, grind =]
lemma ofRetract_obj_c {X Y : C} (h : Retract X Y) : (ofRetract h).obj .c = Y := rfl

/-- Value of `ofRetract h` on `Hom.d2`. -/
@[simp, grind =]
lemma ofRetract_map_d2 {X Y : C} (h : Retract X Y) : (ofRetract h).map Hom.d2 = h.i := rfl

/-- Value of `ofRetract h` on `Hom.d0`. -/
@[simp, grind =]
lemma ofRetract_map_d0 {X Y : C} (h : Retract X Y) : (ofRetract h).map Hom.d0 = h.r := rfl

/-- Value of `ofRetract h` on `Hom.e`. -/
@[simp, grind =]
lemma ofRetract_map_e {X Y : C} (h : Retract X Y) :
    (ofRetract h).map Hom.e = h.r ≫ h.i := rfl

/-- Construct a diagram `WalkingRetract ⥤ Arrow C` from a retract of arrows `RetractArrow f g`. -/
def ofRetractArrow {X Y Z W : C} {f : X ⟶ Y} {g : Z ⟶ W} (h : RetractArrow f g) :
    WalkingRetract ⥤ Arrow C :=
  ofRetract h

/-- Definitional expansion of `WalkingRetract.ofRetractArrow`. -/
lemma ofRetractArrow_def {X Y Z W : C} {f : X ⟶ Y} {g : Z ⟶ W} (h : RetractArrow f g) :
    ofRetractArrow h = ofRetract h := rfl

/-- Value of `ofRetractArrow h` on `WalkingRetract.r`. -/
@[simp, grind =]
lemma ofRetractArrow_obj_r {X Y Z W : C} {f : X ⟶ Y} {g : Z ⟶ W} (h : RetractArrow f g) :
    (ofRetractArrow h).obj .r = Arrow.mk f := rfl

/-- Value of `ofRetractArrow h` on `WalkingRetract.c`. -/
@[simp, grind =]
lemma ofRetractArrow_obj_c {X Y Z W : C} {f : X ⟶ Y} {g : Z ⟶ W} (h : RetractArrow f g) :
    (ofRetractArrow h).obj .c = Arrow.mk g := rfl

/-- Value of `ofRetractArrow h` on `Hom.d2`. -/
@[simp, grind =]
lemma ofRetractArrow_map_d2 {X Y Z W : C} {f : X ⟶ Y} {g : Z ⟶ W} (h : RetractArrow f g) :
    (ofRetractArrow h).map Hom.d2 = h.i := rfl

/-- Value of `ofRetractArrow h` on `Hom.d0`. -/
@[simp, grind =]
lemma ofRetractArrow_map_d0 {X Y Z W : C} {f : X ⟶ Y} {g : Z ⟶ W} (h : RetractArrow f g) :
    (ofRetractArrow h).map Hom.d0 = h.r := rfl

/-- Value of `ofRetractArrow h` on `Hom.e`. -/
@[simp, grind =]
lemma ofRetractArrow_map_e {X Y Z W : C} {f : X ⟶ Y} {g : Z ⟶ W} (h : RetractArrow f g) :
    (ofRetractArrow h).map Hom.e = h.r ≫ h.i := rfl

/-- Construct a natural transformation `F ⟶ G` between functors `WalkingRetract ⥤ C` from
components at `r` and `c` commuting with `d2` and `d0`. -/
def natTransMk {F G : WalkingRetract ⥤ C} (u : F.obj .r ⟶ G.obj .r) (v : F.obj .c ⟶ G.obj .c)
    (hd2 : F.map Hom.d2 ≫ v = u ≫ G.map Hom.d2) (hd0 : F.map Hom.d0 ≫ u = v ≫ G.map Hom.d0) :
    F ⟶ G where
  app
    | .r => u
    | .c => v
  naturality {X Y} f := by
    cases f with
    | id =>
      change F.map (𝟙 X) ≫ _ = _ ≫ G.map (𝟙 X)
      simp
    | d2 => exact hd2
    | d0 => exact hd0
    | e =>
      rw [← d0_comp_d2, F.map_comp, G.map_comp, Category.assoc, hd2, ← Category.assoc, hd0,
        Category.assoc]

/-- Component of `natTransMk` at `WalkingRetract.r`. -/
@[simp, grind =]
lemma natTransMk_app_r {F G : WalkingRetract ⥤ C} (u : F.obj .r ⟶ G.obj .r)
    (v : F.obj .c ⟶ G.obj .c) (hd2 : F.map Hom.d2 ≫ v = u ≫ G.map Hom.d2)
    (hd0 : F.map Hom.d0 ≫ u = v ≫ G.map Hom.d0) :
    (natTransMk u v hd2 hd0).app .r = u := rfl

/-- Component of `natTransMk` at `WalkingRetract.c`. -/
@[simp, grind =]
lemma natTransMk_app_c {F G : WalkingRetract ⥤ C} (u : F.obj .r ⟶ G.obj .r)
    (v : F.obj .c ⟶ G.obj .c) (hd2 : F.map Hom.d2 ≫ v = u ≫ G.map Hom.d2)
    (hd0 : F.map Hom.d0 ≫ u = v ≫ G.map Hom.d0) :
    (natTransMk u v hd2 hd0).app .c = v := rfl

/-- Extensionality for natural transformations between functors out of `WalkingRetract`. -/
@[ext]
lemma natTrans_ext {F G : WalkingRetract ⥤ C} {η₁ η₂ : F ⟶ G}
    (hr : η₁.app .r = η₂.app .r) (hc : η₁.app .c = η₂.app .c) : η₁ = η₂ := by
  ext x
  cases x
  · exact hr
  · exact hc

variable (C) in
/-- Evaluation functor `(WalkingRetract ⥤ C) ⥤ RetractDiagram C`. -/
@[simps]
def toRetractDiagramFunctor : (WalkingRetract ⥤ C) ⥤ RetractDiagram C where
  obj F := ⟨F.obj .r, F.obj .c, toRetract F⟩
  map η := ⟨η.app .r, η.app .c, η.naturality Hom.d2, η.naturality Hom.d0⟩
  map_id _ := RetractDiagram.hom_ext rfl rfl
  map_comp _ _ := RetractDiagram.hom_ext rfl rfl

variable (C) in
/-- Definitional expansion of `WalkingRetract.toRetractDiagramFunctor`. -/
lemma toRetractDiagramFunctor_def :
    toRetractDiagramFunctor C =
      { obj := fun F ↦ ⟨F.obj .r, F.obj .c, toRetract F⟩
        map := fun η ↦ ⟨η.app .r, η.app .c, η.naturality Hom.d2, η.naturality Hom.d0⟩
        map_id := fun _ ↦ RetractDiagram.hom_ext rfl rfl
        map_comp := fun _ _ ↦ RetractDiagram.hom_ext rfl rfl } := rfl

variable (C) in
/-- Functor `RetractDiagram C ⥤ (WalkingRetract ⥤ C)` sending a retract diagram to the induced
functor out of `WalkingRetract`. -/
@[simps]
def ofRetractDiagramFunctor : RetractDiagram C ⥤ (WalkingRetract ⥤ C) where
  obj D := ofRetract D.retract
  map f := natTransMk f.u f.v f.i_comm f.r_comm
  map_id _ := natTrans_ext rfl rfl
  map_comp _ _ := natTrans_ext rfl rfl

variable (C) in
/-- Definitional expansion of `WalkingRetract.ofRetractDiagramFunctor`. -/
lemma ofRetractDiagramFunctor_def :
    ofRetractDiagramFunctor C =
      { obj := fun D ↦ ofRetract D.retract
        map := fun f ↦ natTransMk f.u f.v f.i_comm f.r_comm
        map_id := fun _ ↦ natTrans_ext rfl rfl
        map_comp := fun _ _ ↦ natTrans_ext rfl rfl } := rfl

/-- Component isomorphism `F ≅ (toRetractDiagramFunctor C ⋙ ofRetractDiagramFunctor C).obj F` of
the unit of `functorEquivRetractDiagram`. -/
@[simps]
def retractDiagramUnitIsoComponent (F : WalkingRetract ⥤ C) :
    F ≅ (toRetractDiagramFunctor C ⋙ ofRetractDiagramFunctor C).obj F where
  hom := natTransMk (𝟙 (F.obj .r)) (𝟙 (F.obj .c))
    (by change F.map Hom.d2 ≫ 𝟙 _ = 𝟙 _ ≫ F.map Hom.d2; simp)
    (by change F.map Hom.d0 ≫ 𝟙 _ = 𝟙 _ ≫ F.map Hom.d0; simp)
  inv := natTransMk (𝟙 (F.obj .r)) (𝟙 (F.obj .c))
    (by change F.map Hom.d2 ≫ 𝟙 _ = 𝟙 _ ≫ F.map Hom.d2; simp)
    (by change F.map Hom.d0 ≫ 𝟙 _ = 𝟙 _ ≫ F.map Hom.d0; simp)
  hom_inv_id := natTrans_ext (Category.id_comp _) (Category.id_comp _)
  inv_hom_id := natTrans_ext (Category.id_comp _) (Category.id_comp _)

variable (C) in
/-- Equivalence of categories `(WalkingRetract ⥤ C) ≌ RetractDiagram C` identifying functors out
of `WalkingRetract` with retract diagrams in `C`. -/
@[simps]
def functorEquivRetractDiagram : (WalkingRetract ⥤ C) ≌ RetractDiagram C where
  functor := toRetractDiagramFunctor C
  inverse := ofRetractDiagramFunctor C
  unitIso := NatIso.ofComponents retractDiagramUnitIsoComponent
    (fun η ↦ natTrans_ext
      (by change η.app .r ≫ 𝟙 _ = 𝟙 _ ≫ η.app .r; simp)
      (by change η.app .c ≫ 𝟙 _ = 𝟙 _ ≫ η.app .c; simp))
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun f ↦ RetractDiagram.hom_ext
      (by change f.u ≫ 𝟙 _ = 𝟙 _ ≫ f.u; simp)
      (by change f.v ≫ 𝟙 _ = 𝟙 _ ≫ f.v; simp))
  functor_unitIso_comp _ := RetractDiagram.hom_ext (Category.id_comp _) (Category.id_comp _)

variable (C) in
/-- Definitional expansion of `WalkingRetract.functorEquivRetractDiagram`. -/
lemma functorEquivRetractDiagram_def :
    functorEquivRetractDiagram C =
      { functor := toRetractDiagramFunctor C
        inverse := ofRetractDiagramFunctor C
        unitIso := NatIso.ofComponents retractDiagramUnitIsoComponent
          (fun η ↦ natTrans_ext
            (by change η.app .r ≫ 𝟙 _ = 𝟙 _ ≫ η.app .r; simp)
            (by change η.app .c ≫ 𝟙 _ = 𝟙 _ ≫ η.app .c; simp))
        counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
          (fun f ↦ RetractDiagram.hom_ext
            (by change f.u ≫ 𝟙 _ = 𝟙 _ ≫ f.u; simp)
            (by change f.v ≫ 𝟙 _ = 𝟙 _ ≫ f.v; simp))
        functor_unitIso_comp := fun _ ↦
          RetractDiagram.hom_ext (Category.id_comp _) (Category.id_comp _) } := rfl

end WalkingRetract

end RetractDiagrams

section PushoutPresentation

namespace WalkingRetract

/-- Inner face functor `d¹ : Fin 2 ⥤ Fin 3` sending `0 ↦ 0` and `1 ↦ 2`. -/
def d1Functor : Fin 2 ⥤ Fin 3 where
  obj
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 2
  map {i j} h := homOfLE (by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact le_rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact Nat.zero_le 2
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (Nat.not_succ_le_zero 0 (leOfHom h))
    | ⟨1, _⟩, ⟨1, _⟩ => exact le_rfl)

/-- Value of `d1Functor` on `0 : Fin 2`. -/
@[simp, grind =]
lemma d1Functor_obj_zero : d1Functor.obj 0 = 0 := rfl

/-- Value of `d1Functor` on `1 : Fin 2`. -/
@[simp, grind =]
lemma d1Functor_obj_one : d1Functor.obj 1 = 2 := rfl

/-- Unique functor `! : Fin 2 ⥤ Fin 1` to the terminal ordinal category. -/
def toOneFunctor : Fin 2 ⥤ Fin 1 where
  obj _ := 0
  map _ := 𝟙 0

/-- Value of `toOneFunctor` on any object of `Fin 2`. -/
@[simp, grind =]
lemma toOneFunctor_obj (i : Fin 2) : toOneFunctor.obj i = 0 := rfl

/-- Value of `toOneFunctor` on any morphism in `Fin 2`. -/
@[simp, grind =]
lemma toOneFunctor_map {i j : Fin 2} (f : i ⟶ j) : toOneFunctor.map f = 𝟙 0 := rfl

/-- Object assignment of `qFunctor : Fin 3 ⥤ WalkingRetract`. -/
def qObj : Fin 3 → WalkingRetract
  | ⟨0, _⟩ => .r
  | ⟨1, _⟩ => .c
  | ⟨2, _⟩ => .r

/-- Morphism assignment of `qFunctor : Fin 3 ⥤ WalkingRetract`. -/
def qMap : ∀ {i j : Fin 3}, (i ⟶ j) → (qObj i ⟶ qObj j)
  | ⟨0, _⟩, ⟨0, _⟩, _ => 𝟙 WalkingRetract.r
  | ⟨0, _⟩, ⟨1, _⟩, _ => Hom.d2
  | ⟨0, _⟩, ⟨2, _⟩, _ => 𝟙 WalkingRetract.r
  | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 0 (leOfHom h))
  | ⟨1, _⟩, ⟨1, _⟩, _ => 𝟙 WalkingRetract.c
  | ⟨1, _⟩, ⟨2, _⟩, _ => Hom.d0
  | ⟨2, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero 1 (leOfHom h))
  | ⟨2, _⟩, ⟨1, _⟩, h => False.elim (Nat.not_succ_le_self 1 (leOfHom h))
  | ⟨2, _⟩, ⟨2, _⟩, _ => 𝟙 WalkingRetract.r

/-- Quotient functor `q : Fin 3 ⥤ WalkingRetract` sending `0, 2 ↦ r`, `1 ↦ c`, `(0 → 1) ↦ d2`,
`(1 → 2) ↦ d0`, and `(0 → 2) ↦ 𝟙 r`. -/
def qFunctor : Fin 3 ⥤ WalkingRetract where
  obj := qObj
  map := qMap
  map_id i := by
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  map_comp {i j k} f g := by
    match i, j, k with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩, _ =>
      exact False.elim (Nat.not_succ_le_zero 0 (leOfHom (by assumption)))
    | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩, _ =>
      exact False.elim (Nat.not_succ_le_zero 1 (leOfHom (by assumption)))
    | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨1, _⟩, _ =>
      exact False.elim (Nat.not_succ_le_self 1 (leOfHom (by assumption)))

/-- Value of `qFunctor` on `0 : Fin 3`. -/
@[simp, grind =]
lemma qFunctor_obj_zero : qFunctor.obj 0 = .r := rfl

/-- Value of `qFunctor` on `1 : Fin 3`. -/
@[simp, grind =]
lemma qFunctor_obj_one : qFunctor.obj 1 = .c := rfl

/-- Value of `qFunctor` on `2 : Fin 3`. -/
@[simp, grind =]
lemma qFunctor_obj_two : qFunctor.obj 2 = .r := rfl

/-- Value of `qFunctor` on the arrow `0 ⟶ 1` in `Fin 3`. -/
@[simp, grind =]
lemma qFunctor_map_zero_one :
    qFunctor.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) = Hom.d2 := rfl

/-- Value of `qFunctor` on the arrow `1 ⟶ 2` in `Fin 3`. -/
@[simp, grind =]
lemma qFunctor_map_one_two :
    qFunctor.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = Hom.d0 := rfl

/-- Value of `qFunctor` on the arrow `0 ⟶ 2` in `Fin 3`. -/
@[simp, grind =]
lemma qFunctor_map_zero_two :
    qFunctor.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) = 𝟙 WalkingRetract.r := rfl

/-- Inclusion functor `j : Fin 1 ⥤ WalkingRetract` picking out the retract object `r`. -/
def jFunctor : Fin 1 ⥤ WalkingRetract where
  obj _ := .r
  map _ := 𝟙 WalkingRetract.r

/-- Value of `jFunctor` on any object of `Fin 1`. -/
@[simp, grind =]
lemma jFunctor_obj (i : Fin 1) : jFunctor.obj i = .r := rfl

/-- Value of `jFunctor` on any morphism in `Fin 1`. -/
@[simp, grind =]
lemma jFunctor_map {i j : Fin 1} (f : i ⟶ j) : jFunctor.map f = 𝟙 WalkingRetract.r := rfl

/-- Strict commutativity `d1Functor ⋙ qFunctor = toOneFunctor ⋙ jFunctor` of the pushout square
presenting `WalkingRetract`. -/
theorem d1Functor_comp_qFunctor : d1Functor ⋙ qFunctor = toOneFunctor ⋙ jFunctor := by
  refine Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
  · match i with
    | ⟨0, _⟩ | ⟨1, _⟩ => rfl
  · match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact (Category.id_comp _).symm.trans (Category.comp_id _).symm
    | ⟨0, _⟩, ⟨1, _⟩ => exact (Category.id_comp _).symm.trans (Category.comp_id _).symm
    | ⟨1, _⟩, ⟨1, _⟩ => exact (Category.id_comp _).symm.trans (Category.comp_id _).symm
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (Nat.not_succ_le_zero 0 (leOfHom f))

section PushoutUniversalProperty

variable {D : Type*} [Category* D]

/-- Object equality at `0` induced by `d1Functor ⋙ F = toOneFunctor ⋙ G`. -/
lemma d1_congr_obj_zero (F : Fin 3 ⥤ D) (G : Fin 1 ⥤ D)
    (h : d1Functor ⋙ F = toOneFunctor ⋙ G) : F.obj 0 = G.obj 0 :=
  Functor.congr_obj h 0

/-- Object equality at `2` induced by `d1Functor ⋙ F = toOneFunctor ⋙ G`. -/
lemma d1_congr_obj_two (F : Fin 3 ⥤ D) (G : Fin 1 ⥤ D)
    (h : d1Functor ⋙ F = toOneFunctor ⋙ G) : F.obj 2 = G.obj 0 :=
  Functor.congr_obj h 1

private lemma d1_comp_congr_hom (F : Fin 3 ⥤ D) (G : Fin 1 ⥤ D)
    (h : d1Functor ⋙ F = toOneFunctor ⋙ G) :
    F.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
      eqToHom (d1_congr_obj_zero F G h) ≫ 𝟙 (G.obj 0) ≫
        eqToHom (d1_congr_obj_two F G h).symm := by
  have h01 := Functor.congr_hom h (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hm : d1Functor.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
      homOfLE (by decide : (0 : Fin 3) ≤ 2) := Subsingleton.elim _ _
  have hid : G.map (toOneFunctor.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) = 𝟙 (G.obj 0) :=
    G.map_id 0
  have hL : F.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
      (d1Functor ⋙ F).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) :=
    congrArg F.map hm.symm
  have hR : eqToHom (d1_congr_obj_zero F G h) ≫
        (toOneFunctor ⋙ G).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
          eqToHom (d1_congr_obj_two F G h).symm =
      eqToHom (d1_congr_obj_zero F G h) ≫ 𝟙 (G.obj 0) ≫
        eqToHom (d1_congr_obj_two F G h).symm :=
    congrArg (fun f ↦ eqToHom (d1_congr_obj_zero F G h) ≫ f ≫
      eqToHom (d1_congr_obj_two F G h).symm) hid
  exact hL.trans (h01.trans hR)

/-- Retract `Retract (G.obj 0) (F.obj 1)` extracted from a pushout pair `(F, G)` satisfying
`d1Functor ⋙ F = toOneFunctor ⋙ G`. -/
def retractOfPushoutPair (F : Fin 3 ⥤ D) (G : Fin 1 ⥤ D)
    (h : d1Functor ⋙ F = toOneFunctor ⋙ G) : Retract (G.obj 0) (F.obj 1) where
  i := eqToHom (d1_congr_obj_zero F G h).symm ≫ F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))
  r := F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom (d1_congr_obj_two F G h)
  retract := by
    have hm : homOfLE (by decide : (0 : Fin 3) ≤ 1) ≫ homOfLE (by decide : (1 : Fin 3) ≤ 2) =
        homOfLE (by decide : (0 : Fin 3) ≤ 2) := Subsingleton.elim _ _
    have hcomp : F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
        F.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) := by
      rw [← F.map_comp, hm]
    rw [Category.assoc, ← Category.assoc (F.map _), hcomp, d1_comp_congr_hom F G h]
    simp

/-- Definitional expansion of `WalkingRetract.retractOfPushoutPair`. -/
lemma retractOfPushoutPair_def (F : Fin 3 ⥤ D) (G : Fin 1 ⥤ D)
    (h : d1Functor ⋙ F = toOneFunctor ⋙ G) :
    retractOfPushoutPair F G h =
      { i := eqToHom (d1_congr_obj_zero F G h).symm ≫
          F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))
        r := F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom (d1_congr_obj_two F G h)
        retract := (retractOfPushoutPair F G h).retract } := rfl

/-- Section morphism `i` of `retractOfPushoutPair`. -/
@[simp, grind =]
lemma retractOfPushoutPair_i (F : Fin 3 ⥤ D) (G : Fin 1 ⥤ D)
    (h : d1Functor ⋙ F = toOneFunctor ⋙ G) :
    (retractOfPushoutPair F G h).i =
      eqToHom (d1_congr_obj_zero F G h).symm ≫ F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) :=
  rfl

/-- Retraction morphism `r` of `retractOfPushoutPair`. -/
@[simp, grind =]
lemma retractOfPushoutPair_r (F : Fin 3 ⥤ D) (G : Fin 1 ⥤ D)
    (h : d1Functor ⋙ F = toOneFunctor ⋙ G) :
    (retractOfPushoutPair F G h).r =
      F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom (d1_congr_obj_two F G h) :=
  rfl

private lemma comp_ofRetract_obj (F : Fin 3 ⥤ D) (G : Fin 1 ⥤ D)
    (h : d1Functor ⋙ F = toOneFunctor ⋙ G) (i : Fin 3) :
    (qFunctor ⋙ ofRetract (retractOfPushoutPair F G h)).obj i = F.obj i := by
  match i with
  | ⟨0, _⟩ => exact (d1_congr_obj_zero F G h).symm
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => exact (d1_congr_obj_two F G h).symm

/-- Composing `qFunctor` with `ofRetract (retractOfPushoutPair F G h)` recovers `F`. -/
lemma qFunctor_comp_ofRetract_retractOfPushoutPair (F : Fin 3 ⥤ D) (G : Fin 1 ⥤ D)
    (h : d1Functor ⋙ F = toOneFunctor ⋙ G) :
    qFunctor ⋙ ofRetract (retractOfPushoutPair F G h) = F := by
  have hobj : ∀ i : Fin 3, (qFunctor ⋙ ofRetract (retractOfPushoutPair F G h)).obj i = F.obj i :=
    comp_ofRetract_obj F G h
  refine Functor.hext hobj (fun i j f ↦ ?_)
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    obtain rfl : f = 𝟙 0 := Subsingleton.elim _ _
    have h1 : (qFunctor ⋙ ofRetract (retractOfPushoutPair F G h)).map (𝟙 0) = 𝟙 (G.obj 0) :=
      Functor.map_id _ 0
    have h2 : F.map (𝟙 0) = 𝟙 (F.obj 0) := F.map_id 0
    have h0 := d1_congr_obj_zero F G h
    refine (conj_eqToHom_iff_heq _ _ (hobj 0) (hobj 0)).mp ?_
    rw [h1, h2]
    change 𝟙 (G.obj 0) = eqToHom h0.symm ≫ 𝟙 (F.obj 0) ≫ eqToHom h0
    simp
  | ⟨1, _⟩, ⟨1, _⟩ =>
    obtain rfl : f = 𝟙 1 := Subsingleton.elim _ _
    have h1 : (qFunctor ⋙ ofRetract (retractOfPushoutPair F G h)).map (𝟙 1) = 𝟙 (F.obj 1) :=
      Functor.map_id _ 1
    have h2 : F.map (𝟙 1) = 𝟙 (F.obj 1) := F.map_id 1
    exact (h1.trans h2.symm) ▸ HEq.rfl
  | ⟨2, _⟩, ⟨2, _⟩ =>
    obtain rfl : f = 𝟙 2 := Subsingleton.elim _ _
    have h1 : (qFunctor ⋙ ofRetract (retractOfPushoutPair F G h)).map (𝟙 2) = 𝟙 (G.obj 0) :=
      Functor.map_id _ 2
    have h2 : F.map (𝟙 2) = 𝟙 (F.obj 2) := F.map_id 2
    have h2eq := d1_congr_obj_two F G h
    refine (conj_eqToHom_iff_heq _ _ (hobj 2) (hobj 2)).mp ?_
    rw [h1, h2]
    change 𝟙 (G.obj 0) = eqToHom h2eq.symm ≫ 𝟙 (F.obj 2) ≫ eqToHom h2eq
    simp
  | ⟨0, _⟩, ⟨1, _⟩ =>
    obtain rfl : f = homOfLE (by decide : (0 : Fin 3) ≤ 1) := Subsingleton.elim _ _
    have h0 := d1_congr_obj_zero F G h
    refine (conj_eqToHom_iff_heq _ _ (hobj 0) (hobj 1)).mp ?_
    change eqToHom h0.symm ≫ F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) =
      eqToHom h0.symm ≫ F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        eqToHom (rfl : F.obj 1 = F.obj 1)
    simp
  | ⟨1, _⟩, ⟨2, _⟩ =>
    obtain rfl : f = homOfLE (by decide : (1 : Fin 3) ≤ 2) := Subsingleton.elim _ _
    have h2 := d1_congr_obj_two F G h
    refine (conj_eqToHom_iff_heq _ _ (hobj 1) (hobj 2)).mp ?_
    change F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom h2 =
      eqToHom (rfl : F.obj 1 = F.obj 1) ≫
        F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom h2
    simp
  | ⟨0, _⟩, ⟨2, _⟩ =>
    obtain rfl : f = homOfLE (by decide : (0 : Fin 3) ≤ 2) := Subsingleton.elim _ _
    have h0 := d1_congr_obj_zero F G h
    have h2 := d1_congr_obj_two F G h
    refine (conj_eqToHom_iff_heq _ _ (hobj 0) (hobj 2)).mp ?_
    change 𝟙 (G.obj 0) =
      eqToHom h0.symm ≫ F.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom h2
    rw [d1_comp_congr_hom F G h]
    simp
  | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (Nat.not_succ_le_zero 0 (leOfHom f))
  | ⟨2, _⟩, ⟨0, _⟩ => exact False.elim (Nat.not_succ_le_zero 1 (leOfHom f))
  | ⟨2, _⟩, ⟨1, _⟩ => exact False.elim (Nat.not_succ_le_self 1 (leOfHom f))

/-- Composing `jFunctor` with `ofRetract (retractOfPushoutPair F G h)` recovers `G`. -/
lemma jFunctor_comp_ofRetract_retractOfPushoutPair (F : Fin 3 ⥤ D) (G : Fin 1 ⥤ D)
    (h : d1Functor ⋙ F = toOneFunctor ⋙ G) :
    jFunctor ⋙ ofRetract (retractOfPushoutPair F G h) = G := by
  refine Functor.hext (fun i ↦ ?_) (fun i j f ↦ ?_)
  · obtain rfl : i = 0 := Subsingleton.elim _ _; rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain rfl : f = 𝟙 0 := Subsingleton.elim _ _
    have h1 : (jFunctor ⋙ ofRetract (retractOfPushoutPair F G h)).map (𝟙 0) = 𝟙 (G.obj 0) :=
      Functor.map_id _ 0
    have h2 : G.map (𝟙 0) = 𝟙 (G.obj 0) := G.map_id 0
    exact (h1.trans h2.symm) ▸ HEq.rfl

/-- Functorial commutativity `d1Functor ⋙ (qFunctor ⋙ H) = toOneFunctor ⋙ (jFunctor ⋙ H)`. -/
lemma q_j_comm (H : WalkingRetract ⥤ D) :
    d1Functor ⋙ (qFunctor ⋙ H) = toOneFunctor ⋙ (jFunctor ⋙ H) := by
  rw [← Functor.assoc, d1Functor_comp_qFunctor, Functor.assoc]

variable (D) in
/-- Pushout bijection for `WalkingRetract`: functors `WalkingRetract ⥤ D` correspond bijectively
to pairs `(F : Fin 3 ⥤ D, G : Fin 1 ⥤ D)` satisfying `d1Functor ⋙ F = toOneFunctor ⋙ G`. -/
def pushoutFunctorEquiv :
    (WalkingRetract ⥤ D) ≃
      { FG : (Fin 3 ⥤ D) × (Fin 1 ⥤ D) // d1Functor ⋙ FG.1 = toOneFunctor ⋙ FG.2 } where
  toFun H := ⟨(qFunctor ⋙ H, jFunctor ⋙ H), q_j_comm H⟩
  invFun FG := ofRetract (retractOfPushoutPair FG.1.1 FG.1.2 FG.2)
  left_inv H := by
    have hobj : ∀ x : WalkingRetract,
        (ofRetract (retractOfPushoutPair (qFunctor ⋙ H) (jFunctor ⋙ H) (q_j_comm H))).obj x =
          H.obj x := fun x ↦ by cases x <;> rfl
    refine Functor.hext hobj (fun x y f ↦ ?_)
    cases f with
    | id =>
      cases x
      · have h1 : (ofRetract (retractOfPushoutPair (qFunctor ⋙ H) (jFunctor ⋙ H)
            (q_j_comm H))).map (𝟙 WalkingRetract.r) = 𝟙 (H.obj .r) := rfl
        have h2 : H.map (𝟙 WalkingRetract.r) = 𝟙 (H.obj .r) := H.map_id .r
        exact (h1.trans h2.symm) ▸ HEq.rfl
      · have h1 : (ofRetract (retractOfPushoutPair (qFunctor ⋙ H) (jFunctor ⋙ H)
            (q_j_comm H))).map (𝟙 WalkingRetract.c) = 𝟙 (H.obj .c) := rfl
        have h2 : H.map (𝟙 WalkingRetract.c) = 𝟙 (H.obj .c) := H.map_id .c
        exact (h1.trans h2.symm) ▸ HEq.rfl
    | d2 =>
      refine (conj_eqToHom_iff_heq _ _ (hobj .r) (hobj .c)).mp ?_
      change eqToHom (d1_congr_obj_zero (qFunctor ⋙ H) (jFunctor ⋙ H) (q_j_comm H)).symm ≫
          H.map (qFunctor.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))) =
        eqToHom (rfl : H.obj .r = H.obj .r) ≫ H.map Hom.d2 ≫ eqToHom (rfl : H.obj .c = H.obj .c)
      have hm : H.map (qFunctor.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))) = H.map Hom.d2 :=
        congrArg H.map qFunctor_map_zero_one
      have h0 : eqToHom (d1_congr_obj_zero (qFunctor ⋙ H) (jFunctor ⋙ H) (q_j_comm H)).symm =
          𝟙 ((qFunctor ⋙ H).obj 0) :=
        @eqToHom_refl D _ ((qFunctor ⋙ H).obj 0) _
      rw [hm, h0]
      simp
    | d0 =>
      refine (conj_eqToHom_iff_heq _ _ (hobj .c) (hobj .r)).mp ?_
      change H.map (qFunctor.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) ≫
          eqToHom (d1_congr_obj_two (qFunctor ⋙ H) (jFunctor ⋙ H) (q_j_comm H)) =
        eqToHom (rfl : H.obj .c = H.obj .c) ≫ H.map Hom.d0 ≫ eqToHom (rfl : H.obj .r = H.obj .r)
      have hm : H.map (qFunctor.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) = H.map Hom.d0 :=
        congrArg H.map qFunctor_map_one_two
      rw [hm]
      simp
    | e =>
      refine (conj_eqToHom_iff_heq _ _ (hobj .c) (hobj .c)).mp ?_
      change (H.map (qFunctor.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) ≫
            eqToHom (d1_congr_obj_two (qFunctor ⋙ H) (jFunctor ⋙ H) (q_j_comm H))) ≫
          (eqToHom (d1_congr_obj_zero (qFunctor ⋙ H) (jFunctor ⋙ H) (q_j_comm H)).symm ≫
            H.map (qFunctor.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)))) =
        eqToHom (rfl : H.obj .c = H.obj .c) ≫ H.map Hom.e ≫ eqToHom (rfl : H.obj .c = H.obj .c)
      have hm1 : H.map (qFunctor.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) = H.map Hom.d0 :=
        congrArg H.map qFunctor_map_one_two
      have hm2 : H.map (qFunctor.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))) = H.map Hom.d2 :=
        congrArg H.map qFunctor_map_zero_one
      rw [hm1, hm2]
      simp [← H.map_comp]
  right_inv FG := Subtype.ext (Prod.ext
    (qFunctor_comp_ofRetract_retractOfPushoutPair FG.1.1 FG.1.2 FG.2)
    (jFunctor_comp_ofRetract_retractOfPushoutPair FG.1.1 FG.1.2 FG.2))

variable (D) in
/-- Evaluation of `WalkingRetract.pushoutFunctorEquiv` on forward maps. -/
@[simp, grind =]
lemma pushoutFunctorEquiv_apply (H : WalkingRetract ⥤ D) :
    pushoutFunctorEquiv D H = ⟨(qFunctor ⋙ H, jFunctor ⋙ H), q_j_comm H⟩ := rfl

/-- Composing `pushoutFunctorEquiv.symm` on the left with `qFunctor` recovers the first functor. -/
@[simp, grind =]
lemma qFunctor_comp_pushoutFunctorEquiv_symm
    (FG : { FG : (Fin 3 ⥤ D) × (Fin 1 ⥤ D) // d1Functor ⋙ FG.1 = toOneFunctor ⋙ FG.2 }) :
    qFunctor ⋙ (pushoutFunctorEquiv D).symm FG = FG.1.1 :=
  qFunctor_comp_ofRetract_retractOfPushoutPair FG.1.1 FG.1.2 FG.2

/-- Composing `pushoutFunctorEquiv.symm` on the left with `jFunctor` recovers the second functor. -/
@[simp, grind =]
lemma jFunctor_comp_pushoutFunctorEquiv_symm
    (FG : { FG : (Fin 3 ⥤ D) × (Fin 1 ⥤ D) // d1Functor ⋙ FG.1 = toOneFunctor ⋙ FG.2 }) :
    jFunctor ⋙ (pushoutFunctorEquiv D).symm FG = FG.1.2 :=
  jFunctor_comp_ofRetract_retractOfPushoutPair FG.1.1 FG.1.2 FG.2

/-- The square of `d1Functor`, `toOneFunctor`, `qFunctor`, and `jFunctor` is a pushout square in
`Cat.{0, 0}`, exhibiting `WalkingRetract` as `Fin 3 ⊔_{Fin 2} Fin 1`. -/
theorem isPushout_cat :
    IsPushout d1Functor.toCatHom toOneFunctor.toCatHom qFunctor.toCatHom jFunctor.toCatHom := by
  have hw : d1Functor.toCatHom ≫ qFunctor.toCatHom = toOneFunctor.toCatHom ≫ jFunctor.toCatHom :=
    Cat.ext d1Functor_comp_qFunctor
  refine IsPushout.of_isColimit (Limits.PushoutCocone.IsColimit.mk hw
    (fun s ↦ ((pushoutFunctorEquiv s.pt).symm ⟨(s.inl.toFunctor, s.inr.toFunctor),
      congrArg Cat.Hom.toFunctor s.condition⟩).toCatHom)
    (fun s ↦ Cat.ext (qFunctor_comp_pushoutFunctorEquiv_symm
      ⟨(s.inl.toFunctor, s.inr.toFunctor), congrArg Cat.Hom.toFunctor s.condition⟩))
    (fun s ↦ Cat.ext (jFunctor_comp_pushoutFunctorEquiv_symm
      ⟨(s.inl.toFunctor, s.inr.toFunctor), congrArg Cat.Hom.toFunctor s.condition⟩))
    (fun s m hm₁ hm₂ ↦ ?_))
  apply Cat.ext
  apply (pushoutFunctorEquiv s.pt).injective
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simpa using congrArg Cat.Hom.toFunctor hm₁
  · simpa using congrArg Cat.Hom.toFunctor hm₂

private lemma app_zero_eq_app_two {H₁ H₂ : WalkingRetract ⥤ D}
    (α : ((Functor.whiskeringLeft (Fin 3) WalkingRetract D).obj qFunctor).obj H₁ ⟶
      ((Functor.whiskeringLeft (Fin 3) WalkingRetract D).obj qFunctor).obj H₂) :
    (α.app 0 : H₁.obj .r ⟶ H₂.obj .r) = (α.app 2 : H₁.obj .r ⟶ H₂.obj .r) := by
  have h := α.naturality (homOfLE (by decide : (0 : Fin 3) ≤ 2))
  have h1 : (((Functor.whiskeringLeft (Fin 3) WalkingRetract D).obj qFunctor).obj H₁).map
      (homOfLE (by decide : (0 : Fin 3) ≤ 2)) = 𝟙 (H₁.obj .r) := by
    have hq : qFunctor.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) = 𝟙 WalkingRetract.r := rfl
    exact (congrArg H₁.map hq).trans (H₁.map_id .r)
  have h2 : (((Functor.whiskeringLeft (Fin 3) WalkingRetract D).obj qFunctor).obj H₂).map
      (homOfLE (by decide : (0 : Fin 3) ≤ 2)) = 𝟙 (H₂.obj .r) := by
    have hq : qFunctor.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) = 𝟙 WalkingRetract.r := rfl
    exact (congrArg H₂.map hq).trans (H₂.map_id .r)
  have hLHS : 𝟙 (H₁.obj .r) ≫ (α.app 2 : H₁.obj .r ⟶ H₂.obj .r) =
      (α.app 0 : H₁.obj .r ⟶ H₂.obj .r) ≫ 𝟙 (H₂.obj .r) :=
    (congrArg (· ≫ (α.app 2 : H₁.obj .r ⟶ H₂.obj .r)) h1.symm).trans
      (h.trans (congrArg ((α.app 0 : H₁.obj .r ⟶ H₂.obj .r) ≫ ·) h2))
  exact (Category.comp_id _).symm.trans (hLHS.symm.trans (Category.id_comp _))

variable (D) in
/-- Precomposition along `qFunctor : Fin 3 ⥤ WalkingRetract` is a fully faithful functor
`(WalkingRetract ⥤ D) ⥤ (Fin 3 ⥤ D)`. -/
def fullyFaithfulWhiskeringLeftQ :
    ((Functor.whiskeringLeft (Fin 3) WalkingRetract D).obj qFunctor).FullyFaithful where
  preimage {H₁ H₂} α :=
    natTransMk (α.app 0 : H₁.obj .r ⟶ H₂.obj .r) (α.app 1 : H₁.obj .c ⟶ H₂.obj .c)
      (α.naturality (homOfLE (by decide : (0 : Fin 3) ≤ 1)))
      (by
        have h := α.naturality (homOfLE (by decide : (1 : Fin 3) ≤ 2))
        have h1 : (((Functor.whiskeringLeft (Fin 3) WalkingRetract D).obj qFunctor).obj H₁).map
            (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = H₁.map Hom.d0 := rfl
        have h2 : (((Functor.whiskeringLeft (Fin 3) WalkingRetract D).obj qFunctor).obj H₂).map
            (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = H₂.map Hom.d0 := rfl
        have hstep : H₁.map Hom.d0 ≫ (α.app 2 : H₁.obj .r ⟶ H₂.obj .r) =
            (α.app 1 : H₁.obj .c ⟶ H₂.obj .c) ≫ H₂.map Hom.d0 :=
          (congrArg (· ≫ (α.app 2 : H₁.obj .r ⟶ H₂.obj .r)) h1.symm).trans
            (h.trans (congrArg ((α.app 1 : H₁.obj .c ⟶ H₂.obj .c) ≫ ·) h2))
        rw [app_zero_eq_app_two α]
        exact hstep)
  map_preimage {H₁ H₂} α := by
    refine NatTrans.ext (funext fun i ↦ ?_)
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => exact app_zero_eq_app_two α
  preimage_map {H₁ H₂} η := natTrans_ext rfl rfl

variable (D) in
/-- Fullness instance for precomposition along `qFunctor : Fin 3 ⥤ WalkingRetract`. -/
instance instFullWhiskeringLeftQ :
    ((Functor.whiskeringLeft (Fin 3) WalkingRetract D).obj qFunctor).Full :=
  (fullyFaithfulWhiskeringLeftQ D).full

variable (D) in
/-- Faithfulness instance for precomposition along `qFunctor : Fin 3 ⥤ WalkingRetract`. -/
instance instFaithfulWhiskeringLeftQ :
    ((Functor.whiskeringLeft (Fin 3) WalkingRetract D).obj qFunctor).Faithful :=
  (fullyFaithfulWhiskeringLeftQ D).faithful

end PushoutUniversalProperty

end WalkingRetract

end PushoutPresentation

section PullbackStabilityOfSections

variable {C : Type*} [Category* C]

/-- Automatic pullback of section squares: given two retracts `(s₁, p₁)` and `(s₂, p₂)` and a
morphism of retract diagrams `(u, v)`, if the retraction square `(v, u) : p₁ ⟶ p₂` is a pullback
square then the section square `(u, v) : s₁ ⟶ s₂` is automatically a pullback square. -/
theorem isPullback_section_of_isPullback_retraction
    {X₁ Y₁ X₂ Y₂ : C} {s₁ : X₁ ⟶ Y₁} {p₁ : Y₁ ⟶ X₁} {s₂ : X₂ ⟶ Y₂} {p₂ : Y₂ ⟶ X₂}
    (hs₁ : s₁ ≫ p₁ = 𝟙 X₁) (hs₂ : s₂ ≫ p₂ = 𝟙 X₂) {u : X₁ ⟶ X₂} {v : Y₁ ⟶ Y₂}
    (hs : s₁ ≫ v = u ≫ s₂) (hp : IsPullback v p₁ p₂ u) :
    IsPullback u s₁ s₂ v := by
  have houter : IsPullback u (s₁ ≫ p₁) (s₂ ≫ p₂) u := by
    rw [hs₁, hs₂]
    exact IsPullback.of_vert_isIso ⟨by simp⟩
  exact houter.of_bot hs.symm hp

namespace IsPullback

/-- Pullback of a section `s : Z ⟶ X` of `p : X ⟶ Z` along a pullback square
`IsPullback π₁ p' p π₂`, producing a section `Y ⟶ P` of `p'`. -/
noncomputable def pullbackSection {P X Y Z : C} {π₁ : P ⟶ X} {p' : P ⟶ Y} {p : X ⟶ Z}
    {π₂ : Y ⟶ Z} (hpb : IsPullback π₁ p' p π₂) (s : Z ⟶ X) (hs : s ≫ p = 𝟙 Z) : Y ⟶ P :=
  hpb.lift (π₂ ≫ s) (𝟙 Y) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])

/-- Definitional expansion of `IsPullback.pullbackSection`. -/
lemma pullbackSection_def {P X Y Z : C} {π₁ : P ⟶ X} {p' : P ⟶ Y} {p : X ⟶ Z} {π₂ : Y ⟶ Z}
    (hpb : IsPullback π₁ p' p π₂) (s : Z ⟶ X) (hs : s ≫ p = 𝟙 Z) :
    hpb.pullbackSection s hs =
      hpb.lift (π₂ ≫ s) (𝟙 Y) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]) :=
  rfl

/-- `hpb.pullbackSection s hs` is a section of `p'`. -/
@[reassoc (attr := simp, grind =)]
lemma pullbackSection_comp {P X Y Z : C} {π₁ : P ⟶ X} {p' : P ⟶ Y} {p : X ⟶ Z} {π₂ : Y ⟶ Z}
    (hpb : IsPullback π₁ p' p π₂) (s : Z ⟶ X) (hs : s ≫ p = 𝟙 Z) :
    hpb.pullbackSection s hs ≫ p' = 𝟙 Y :=
  hpb.lift_snd _ _ _

/-- Compatibility of `hpb.pullbackSection s hs` with the top projection `π₁`. -/
@[reassoc (attr := simp, grind =)]
lemma pullbackSection_fst {P X Y Z : C} {π₁ : P ⟶ X} {p' : P ⟶ Y} {p : X ⟶ Z} {π₂ : Y ⟶ Z}
    (hpb : IsPullback π₁ p' p π₂) (s : Z ⟶ X) (hs : s ≫ p = 𝟙 Z) :
    hpb.pullbackSection s hs ≫ π₁ = π₂ ≫ s :=
  hpb.lift_fst _ _ _

/-- Uniqueness of the pulled-back section: any morphism `s' : Y ⟶ P` satisfying `s' ≫ p' = 𝟙 Y`
and `s' ≫ π₁ = π₂ ≫ s` equals `hpb.pullbackSection s hs`. -/
theorem pullbackSection_unique {P X Y Z : C} {π₁ : P ⟶ X} {p' : P ⟶ Y} {p : X ⟶ Z} {π₂ : Y ⟶ Z}
    (hpb : IsPullback π₁ p' p π₂) (s : Z ⟶ X) (hs : s ≫ p = 𝟙 Z) {s' : Y ⟶ P}
    (hcomp : s' ≫ p' = 𝟙 Y) (hfst : s' ≫ π₁ = π₂ ≫ s) :
    s' = hpb.pullbackSection s hs :=
  hpb.hom_ext (by simpa using hfst) (by simpa using hcomp)

/-- The square formed by a section `s` and its pullback `hpb.pullbackSection s hs` is a pullback
square. -/
theorem isPullback_pullbackSection {P X Y Z : C} {π₁ : P ⟶ X} {p' : P ⟶ Y} {p : X ⟶ Z}
    {π₂ : Y ⟶ Z} (hpb : IsPullback π₁ p' p π₂) (s : Z ⟶ X) (hs : s ≫ p = 𝟙 Z) :
    IsPullback π₂ (hpb.pullbackSection s hs) s π₁ :=
  isPullback_section_of_isPullback_retraction (hpb.pullbackSection_comp s hs) hs
    (hpb.pullbackSection_fst s hs) hpb

end IsPullback

namespace WalkingRetract

variable (C) in
/-- Object evaluation functor `ev_r : (WalkingRetract ⥤ C) ⥤ C` at the retract object `r`. -/
@[simps!]
def evalR : (WalkingRetract ⥤ C) ⥤ C :=
  (evaluation WalkingRetract C).obj .r

variable (C) in
/-- Definitional expansion of `WalkingRetract.evalR`. -/
lemma evalR_def : evalR C = (evaluation WalkingRetract C).obj .r := rfl

variable (C) in
/-- Object evaluation functor `ev_c : (WalkingRetract ⥤ C) ⥤ C` at the center object `c`. -/
@[simps!]
def evalC : (WalkingRetract ⥤ C) ⥤ C :=
  (evaluation WalkingRetract C).obj .c

variable (C) in
/-- Definitional expansion of `WalkingRetract.evalC`. -/
lemma evalC_def : evalC C = (evaluation WalkingRetract C).obj .c := rfl

variable (C) in
/-- Retraction-arrow evaluation functor `d⁰* : (WalkingRetract ⥤ C) ⥤ Arrow C` sending `F` to
`F.map Hom.d0 : F.obj .c ⟶ F.obj .r`. -/
@[simps]
def retractionArrow : (WalkingRetract ⥤ C) ⥤ Arrow C where
  obj F := Arrow.mk (F.map Hom.d0)
  map η := Arrow.homMk (η.app .c) (η.app .r) (η.naturality Hom.d0).symm
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

variable (C) in
/-- Definitional expansion of `WalkingRetract.retractionArrow`. -/
lemma retractionArrow_def :
    retractionArrow C =
      { obj := fun F ↦ Arrow.mk (F.map Hom.d0)
        map := fun η ↦ Arrow.homMk (η.app .c) (η.app .r) (η.naturality Hom.d0).symm
        map_id := fun _ ↦ by ext <;> rfl
        map_comp := fun _ _ ↦ by ext <;> rfl } := rfl

variable (C) in
/-- Section-arrow evaluation functor `d²* : (WalkingRetract ⥤ C) ⥤ Arrow C` sending `F` to
`F.map Hom.d2 : F.obj .r ⟶ F.obj .c`. -/
@[simps]
def sectionArrow : (WalkingRetract ⥤ C) ⥤ Arrow C where
  obj F := Arrow.mk (F.map Hom.d2)
  map η := Arrow.homMk (η.app .r) (η.app .c) (η.naturality Hom.d2).symm
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

variable (C) in
/-- Definitional expansion of `WalkingRetract.sectionArrow`. -/
lemma sectionArrow_def :
    sectionArrow C =
      { obj := fun F ↦ Arrow.mk (F.map Hom.d2)
        map := fun η ↦ Arrow.homMk (η.app .r) (η.app .c) (η.naturality Hom.d2).symm
        map_id := fun _ ↦ by ext <;> rfl
        map_comp := fun _ _ ↦ by ext <;> rfl } := rfl

/-- A natural transformation `η : F ⟶ G` in `WalkingRetract ⥤ C` is equifibered if and only if
its naturality square at the retraction `Hom.d0` is a pullback square in `C`. -/
theorem equifibered_iff_isPullback_retraction {F G : WalkingRetract ⥤ C} (η : F ⟶ G) :
    NatTrans.Equifibered η ↔
      IsPullback (η.app .c) (F.map Hom.d0) (G.map Hom.d0) (η.app .r) where
  mp h := (h Hom.d0).flip
  mpr h := by
    have hd2 : IsPullback (η.app .r) (F.map Hom.d2) (G.map Hom.d2) (η.app .c) :=
      isPullback_section_of_isPullback_retraction
        (by rw [← F.map_comp, d2_comp_d0, F.map_id])
        (by rw [← G.map_comp, d2_comp_d0, G.map_id])
        (η.naturality Hom.d2) h
    intro X Y f
    cases f with
    | id =>
      change IsPullback (F.map (𝟙 X)) (η.app X) (η.app X) (G.map (𝟙 X))
      rw [F.map_id, G.map_id]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    | d0 => exact h.flip
    | d2 => exact hd2.flip
    | e =>
      rw [← d0_comp_d2, F.map_comp, G.map_comp]
      exact h.flip.paste_horiz hd2.flip

/-- If `η : F ⟶ G` in `WalkingRetract ⥤ C` is equifibered, then its section naturality square at
`Hom.d2` is a pullback square. -/
theorem isPullback_section_of_equifibered {F G : WalkingRetract ⥤ C} {η : F ⟶ G}
    (hη : NatTrans.Equifibered η) :
    IsPullback (η.app .r) (F.map Hom.d2) (G.map Hom.d2) (η.app .c) :=
  (hη Hom.d2).flip

variable (C) in
/-- Morphism property on `WalkingRetract ⥤ C` selecting equifibered (cartesian) natural
transformations (`NatTrans.Equifibered`). -/
def equifiberedMorphismProperty : MorphismProperty (WalkingRetract ⥤ C) :=
  fun _ _ η ↦ NatTrans.Equifibered η

variable (C) in
/-- Definitional expansion of `WalkingRetract.equifiberedMorphismProperty`. -/
lemma equifiberedMorphismProperty_def :
    equifiberedMorphismProperty C = fun _ _ η ↦ NatTrans.Equifibered η := rfl

/-- Characterization of `WalkingRetract.equifiberedMorphismProperty C η` as
`NatTrans.Equifibered η`. -/
@[simp, grind =]
lemma equifiberedMorphismProperty_iff {F G : WalkingRetract ⥤ C} (η : F ⟶ G) :
    equifiberedMorphismProperty C η ↔ NatTrans.Equifibered η := Iff.rfl

variable (C) in
/-- Equifibered morphisms in `WalkingRetract ⥤ C` contain identities and compose. -/
instance instIsMultiplicativeEquifiberedMorphismProperty :
    (equifiberedMorphismProperty C).IsMultiplicative where
  id_mem F := NatTrans.Equifibered.of_isIso (𝟙 F)
  comp_mem _ _ hφ hψ := hφ.comp hψ

variable (C) in
/-- The wide subcategory `(C^ℝ)_cart` of `WalkingRetract ⥤ C` whose morphisms are equifibered
(cartesian) natural transformations. -/
abbrev Cart := WideSubcategory (equifiberedMorphismProperty C)

namespace Cart

/-- Extensionality for morphisms in `WalkingRetract.Cart C` via their underlying natural
transformations. -/
@[ext]
lemma hom_ext {F G : Cart C} {φ ψ : F ⟶ G} (h : φ.hom = ψ.hom) : φ = ψ :=
  WideSubcategory.hom_ext _ h

/-- Constructor for morphisms of `WalkingRetract.Cart C` from an equifibered natural
transformation. -/
@[simps]
def homMk {F G : Cart C} (η : F.obj ⟶ G.obj) (hη : NatTrans.Equifibered η) : F ⟶ G :=
  ⟨η, hη⟩

/-- Definitional expansion of `WalkingRetract.Cart.homMk`. -/
lemma homMk_def {F G : Cart C} (η : F.obj ⟶ G.obj) (hη : NatTrans.Equifibered η) :
    homMk η hη = (⟨η, hη⟩ : F ⟶ G) := rfl

/-- Underlying natural transformation of `eqToHom` in `WalkingRetract.Cart C`. -/
lemma eqToHom_hom {F G : Cart C} (h : F = G) :
    (eqToHom h).hom = eqToHom (congrArg WideSubcategory.obj h) := by subst h; rfl

variable (C) in
/-- Faithful inclusion functor `WalkingRetract.Cart C ⥤ (WalkingRetract ⥤ C)`. -/
abbrev inclusion : Cart C ⥤ (WalkingRetract ⥤ C) :=
  wideSubcategoryInclusion (equifiberedMorphismProperty C)

end Cart

variable (C) in
/-- Restricted evaluation functor `WalkingRetract.Cart C ⥤ C` at the retract object `r`. -/
@[simps!]
def evalRCart : Cart C ⥤ C := Cart.inclusion C ⋙ evalR C

variable (C) in
/-- Definitional expansion of `WalkingRetract.evalRCart`. -/
lemma evalRCart_def : evalRCart C = Cart.inclusion C ⋙ evalR C := rfl

variable (C) in
/-- Restricted evaluation functor `WalkingRetract.Cart C ⥤ C` at the center object `c`. -/
@[simps!]
def evalCCart : Cart C ⥤ C := Cart.inclusion C ⋙ evalC C

variable (C) in
/-- Definitional expansion of `WalkingRetract.evalCCart`. -/
lemma evalCCart_def : evalCCart C = Cart.inclusion C ⋙ evalC C := rfl

variable (C) in
/-- Restricted retraction-arrow functor `d⁰* : WalkingRetract.Cart C ⥤ ArrowCart C`. -/
@[simps!]
def retractionArrowCart : Cart C ⥤ ArrowCart C where
  obj F := ⟨Arrow.mk (F.obj.map Hom.d0)⟩
  map η := ArrowCart.homMk ((retractionArrow C).map η.hom)
    ((equifibered_iff_isPullback_retraction η.hom).mp η.property)
  map_id _ := ArrowCart.hom_ext (by ext <;> rfl)
  map_comp _ _ := ArrowCart.hom_ext (by ext <;> rfl)

variable (C) in
/-- Definitional expansion of `WalkingRetract.retractionArrowCart`. -/
lemma retractionArrowCart_def :
    retractionArrowCart C =
      { obj := fun F ↦ ⟨Arrow.mk (F.obj.map Hom.d0)⟩
        map := fun η ↦ ArrowCart.homMk ((retractionArrow C).map η.hom)
          ((equifibered_iff_isPullback_retraction η.hom).mp η.property)
        map_id := fun _ ↦ ArrowCart.hom_ext (by ext <;> rfl)
        map_comp := fun _ _ ↦ ArrowCart.hom_ext (by ext <;> rfl) } := rfl

variable (C) in
/-- Strict commutativity of `retractionArrowCart` with the wide-subcategory inclusions. -/
lemma retractionArrowCart_comp_inclusion :
    retractionArrowCart C ⋙ ArrowCart.inclusion C = Cart.inclusion C ⋙ retractionArrow C := rfl

variable (C) in
/-- Restricted section-arrow functor `d²* : WalkingRetract.Cart C ⥤ ArrowCart C`. -/
@[simps!]
def sectionArrowCart : Cart C ⥤ ArrowCart C where
  obj F := ⟨Arrow.mk (F.obj.map Hom.d2)⟩
  map η := ArrowCart.homMk ((sectionArrow C).map η.hom)
    (isPullback_section_of_equifibered η.property)
  map_id _ := ArrowCart.hom_ext (by ext <;> rfl)
  map_comp _ _ := ArrowCart.hom_ext (by ext <;> rfl)

variable (C) in
/-- Definitional expansion of `WalkingRetract.sectionArrowCart`. -/
lemma sectionArrowCart_def :
    sectionArrowCart C =
      { obj := fun F ↦ ⟨Arrow.mk (F.obj.map Hom.d2)⟩
        map := fun η ↦ ArrowCart.homMk ((sectionArrow C).map η.hom)
          (isPullback_section_of_equifibered η.property)
        map_id := fun _ ↦ ArrowCart.hom_ext (by ext <;> rfl)
        map_comp := fun _ _ ↦ ArrowCart.hom_ext (by ext <;> rfl) } := rfl

variable (C) in
/-- Strict commutativity of `sectionArrowCart` with the wide-subcategory inclusions. -/
lemma sectionArrowCart_comp_inclusion :
    sectionArrowCart C ⋙ ArrowCart.inclusion C = Cart.inclusion C ⋙ sectionArrow C := rfl

private lemma eqToHom_arrow_left {a b : Arrow C} (h : a = b) :
    (eqToHom h).left = eqToHom (congrArg Comma.left h) := by subst h; rfl

private lemma eqToHom_arrow_right {a b : Arrow C} (h : a = b) :
    (eqToHom h).right = eqToHom (congrArg Comma.right h) := by subst h; rfl

variable (C) in
/-- The cartesian retraction-arrow functor `retractionArrowCart C : WalkingRetract.Cart C ⥤
ArrowCart C` is a discrete fibration: every pullback square into the retraction arrow of a retract
diagram `G` admits a unique equifibered lift in `WalkingRetract.Cart C`. -/
theorem isDiscreteFibration_retractionArrowCart :
    (retractionArrowCart C).IsDiscreteFibration := by
  refine Functor.IsDiscreteFibration.of_exists_unique ?_ ?_
  · intro G p' φ
    have hG : G.obj.map Hom.d2 ≫ G.obj.map Hom.d0 = 𝟙 (G.obj.obj .r) := by
      rw [← G.obj.map_comp, d2_comp_d0, G.obj.map_id]
    let s' : p'.obj.right ⟶ p'.obj.left := φ.property.pullbackSection (G.obj.map Hom.d2) hG
    let F₀ : WalkingRetract ⥤ C := ofRetract ⟨s', p'.obj.hom, φ.property.pullbackSection_comp _ _⟩
    let η₀ : F₀ ⟶ G.obj := natTransMk φ.hom.right φ.hom.left
      (by
        change s' ≫ φ.hom.left = φ.hom.right ≫ G.obj.map Hom.d2
        exact φ.property.pullbackSection_fst (G.obj.map Hom.d2) hG)
      (by
        change p'.obj.hom ≫ φ.hom.right = φ.hom.left ≫ G.obj.map Hom.d0
        exact (Arrow.w φ.hom).symm)
    have hη₀ : NatTrans.Equifibered η₀ :=
      (equifibered_iff_isPullback_retraction η₀).mpr φ.property
    let F : Cart C := ⟨F₀⟩
    let η : F ⟶ G := Cart.homMk η₀ hη₀
    have hlift : (retractionArrowCart C).IsHomLift φ η := by
      have hφ : (retractionArrowCart C).map η = φ := ArrowCart.hom_ext (by ext <;> rfl)
      rw [← hφ]
      exact IsHomLift.map (retractionArrowCart C) η
    exact ⟨F, η, hlift⟩
  · intro G F₁ F₂ p' φ η₁ η₂ h₁ h₂
    have hd₁ : (retractionArrowCart C).obj F₁ = p' :=
      IsHomLift.domain_eq (retractionArrowCart C) φ η₁
    have hd₂ : (retractionArrowCart C).obj F₂ = p' :=
      IsHomLift.domain_eq (retractionArrowCart C) φ η₂
    have hdeq : (retractionArrowCart C).obj F₁ = (retractionArrowCart C).obj F₂ :=
      hd₁.trans hd₂.symm
    have hA : Arrow.mk (F₁.obj.map Hom.d0) = Arrow.mk (F₂.obj.map Hom.d0) :=
      congrArg WideSubcategory.obj hdeq
    have hc : F₁.obj.obj .c = F₂.obj.obj .c := congrArg Comma.left hA
    have hr : F₁.obj.obj .r = F₂.obj.obj .r := congrArg Comma.right hA
    have hmap_eq : (retractionArrowCart C).map η₁ =
        eqToHom hdeq ≫ (retractionArrowCart C).map η₂ := by
      have hf₁ := IsHomLift.fac' (retractionArrowCart C) φ η₁
      have hf₂ := IsHomLift.fac' (retractionArrowCart C) φ η₂
      simp only [eqToHom_refl, Category.comp_id] at hf₁ hf₂
      rw [hf₁, hf₂, ← Category.assoc, eqToHom_trans]
    have hη_c : η₁.hom.app .c = eqToHom hc ≫ η₂.hom.app .c := by
      have h := congrArg (fun f : (retractionArrowCart C).obj F₁ ⟶ (retractionArrowCart C).obj G ↦
        f.hom.left) hmap_eq
      change η₁.hom.app .c = (eqToHom hdeq).hom.left ≫ η₂.hom.app .c at h
      rw [ArrowCart.eqToHom_hom, eqToHom_arrow_left] at h
      exact h
    have hη_r : η₁.hom.app .r = eqToHom hr ≫ η₂.hom.app .r := by
      have h := congrArg (fun f : (retractionArrowCart C).obj F₁ ⟶ (retractionArrowCart C).obj G ↦
        f.hom.right) hmap_eq
      change η₁.hom.app .r = (eqToHom hdeq).hom.right ≫ η₂.hom.app .r at h
      rw [ArrowCart.eqToHom_hom, eqToHom_arrow_right] at h
      exact h
    have hd0 : F₁.obj.map Hom.d0 = eqToHom hc ≫ F₂.obj.map Hom.d0 ≫ eqToHom hr.symm := by
      have hw := (Arrow.w (eqToHom hA)).symm
      rw [eqToHom_arrow_left, eqToHom_arrow_right] at hw
      simpa [Category.assoc] using congrArg (· ≫ eqToHom hr.symm) hw
    have hpb₂ : IsPullback (η₂.hom.app .c) (F₂.obj.map Hom.d0) (G.obj.map Hom.d0) (η₂.hom.app .r) :=
      (equifibered_iff_isPullback_retraction η₂.hom).mp η₂.property
    have hd2_eq : eqToHom hr.symm ≫ F₁.obj.map Hom.d2 ≫ eqToHom hc = F₂.obj.map Hom.d2 := by
      refine hpb₂.hom_ext ?_ ?_
      · calc (eqToHom hr.symm ≫ F₁.obj.map Hom.d2 ≫ eqToHom hc) ≫ η₂.hom.app .c
            = eqToHom hr.symm ≫ F₁.obj.map Hom.d2 ≫ η₁.hom.app .c := by
              simp [Category.assoc, hη_c]
          _ = eqToHom hr.symm ≫ η₁.hom.app .r ≫ G.obj.map Hom.d2 := by
              rw [η₁.hom.naturality Hom.d2]
          _ = η₂.hom.app .r ≫ G.obj.map Hom.d2 := by
              simp [hη_r, Category.assoc]
          _ = F₂.obj.map Hom.d2 ≫ η₂.hom.app .c := (η₂.hom.naturality Hom.d2).symm
      · calc (eqToHom hr.symm ≫ F₁.obj.map Hom.d2 ≫ eqToHom hc) ≫ F₂.obj.map Hom.d0
            = eqToHom hr.symm ≫ F₁.obj.map Hom.d2 ≫ (eqToHom hc ≫ F₂.obj.map Hom.d0) := by
              simp [Category.assoc]
          _ = eqToHom hr.symm ≫ (F₁.obj.map Hom.d2 ≫ F₁.obj.map Hom.d0) ≫ eqToHom hr := by
              have hd0' : eqToHom hc ≫ F₂.obj.map Hom.d0 = F₁.obj.map Hom.d0 ≫ eqToHom hr := by
                rw [hd0]; simp [Category.assoc]
              rw [hd0', Category.assoc]
          _ = 𝟙 (F₂.obj.obj .r) := by
              rw [← F₁.obj.map_comp, d2_comp_d0, F₁.obj.map_id]; simp
          _ = F₂.obj.map Hom.d2 ≫ F₂.obj.map Hom.d0 := by
              rw [← F₂.obj.map_comp, d2_comp_d0, F₂.obj.map_id]
    have hd2 : F₁.obj.map Hom.d2 = eqToHom hr ≫ F₂.obj.map Hom.d2 ≫ eqToHom hc.symm := by
      rw [← hd2_eq]; simp [Category.assoc]
    have hF_obj : F₁.obj = F₂.obj := by
      refine Functor.ext (fun x ↦ by cases x with | r => exact hr | c => exact hc)
        (fun x y f ↦ ?_)
      cases f with
      | id =>
        cases x
        · change F₁.obj.map (𝟙 WalkingRetract.r) =
            eqToHom hr ≫ F₂.obj.map (𝟙 WalkingRetract.r) ≫ eqToHom hr.symm
          simp
        · change F₁.obj.map (𝟙 WalkingRetract.c) =
            eqToHom hc ≫ F₂.obj.map (𝟙 WalkingRetract.c) ≫ eqToHom hc.symm
          simp
      | d0 => exact hd0
      | d2 => exact hd2
      | e =>
        rw [← d0_comp_d2, F₁.obj.map_comp, F₂.obj.map_comp, hd0, hd2]
        simp [Category.assoc]
    have hF : F₁ = F₂ := by
      cases F₁; cases F₂; congr
    refine ⟨hF, ?_⟩
    subst hF
    refine Cart.hom_ext (natTrans_ext ?_ ?_)
    · simpa using hη_r
    · simpa using hη_c

variable (C) in
/-- Discrete fibration instance for `WalkingRetract.retractionArrowCart C`. -/
instance instIsDiscreteFibrationRetractionArrowCart :
    (retractionArrowCart C).IsDiscreteFibration :=
  isDiscreteFibration_retractionArrowCart C

end WalkingRetract

end PullbackStabilityOfSections

section WalkingRetractWitnesses

namespace WalkingRetract

private lemma nontrivial_functor_walkingRetract :
    Nontrivial (WalkingRetract ⥤ WalkingRetract) :=
  ⟨𝟭 WalkingRetract, (Functor.const WalkingRetract).obj .r, fun h ↦
    (by decide : WalkingRetract.c ≠ .r) (Functor.congr_obj h .c)⟩

/-- Positive witness for `WalkingRetract.equifiberedMorphismProperty` on a nontrivial category
(`WalkingRetract` itself) with a nontrivial retract-diagram category. -/
theorem exists_nontrivial_equifiberedMorphismProperty :
    ∃ (C : Type) (_ : SmallCategory C) (_ : Nontrivial C) (_ : Nontrivial (WalkingRetract ⥤ C))
      (F G : WalkingRetract ⥤ C) (η : F ⟶ G), equifiberedMorphismProperty C η :=
  ⟨WalkingRetract, inferInstance, inferInstance, nontrivial_functor_walkingRetract,
    𝟭 WalkingRetract, 𝟭 WalkingRetract, 𝟙 (𝟭 WalkingRetract),
    NatTrans.Equifibered.of_isIso (𝟙 (𝟭 WalkingRetract))⟩

/-- Negative non-tautology witness for `WalkingRetract.equifiberedMorphismProperty` on a nontrivial
category (`WalkingRetract` itself) with a nontrivial retract-diagram category: collapsing the
universal retract onto the constant diagram at `r` fails to be equifibered. -/
theorem exists_nontrivial_not_equifiberedMorphismProperty :
    ∃ (C : Type) (_ : SmallCategory C) (_ : Nontrivial C) (_ : Nontrivial (WalkingRetract ⥤ C))
      (F G : WalkingRetract ⥤ C) (η : F ⟶ G), ¬ equifiberedMorphismProperty C η := by
  let F : WalkingRetract ⥤ WalkingRetract := 𝟭 WalkingRetract
  let G : WalkingRetract ⥤ WalkingRetract := (Functor.const WalkingRetract).obj .r
  let η : F ⟶ G := natTransMk (𝟙 WalkingRetract.r) Hom.d0 (by simp [F, G]) (by simp [F, G])
  refine ⟨WalkingRetract, inferInstance, inferInstance, nontrivial_functor_walkingRetract,
    F, G, η, fun hη ↦ ?_⟩
  rw [equifiberedMorphismProperty_iff, equifibered_iff_isPullback_retraction] at hη
  have heq : (Hom.e : WalkingRetract.c ⟶ WalkingRetract.c) = 𝟙 WalkingRetract.c :=
    hη.hom_ext (by change Hom.e ≫ Hom.d0 = 𝟙 WalkingRetract.c ≫ Hom.d0; simp)
      (by change Hom.e ≫ Hom.d0 = 𝟙 WalkingRetract.c ≫ Hom.d0; simp)
  exact e_ne_id heq

end WalkingRetract

end WalkingRetractWitnesses

end CategoryTheory
