module

public import PaperLib.AlgebraicTopology.SimplicialCategory.Homotopy.LocallyKan
public import TauCeti.AlgebraicTopology.SimplicialCategory.HomotopyCategory

/-!
# The Homotopy Category Quotient Functor and Simplicial Homotopy Equivalences

This module constructs the canonical quotient functor
`CategoryTheory.SimplicialCategory.toHomotopyCategory : C ⥤ TauCeti.SimplicialHomotopyCategory C`,
proves that it is bijective on objects and full, establishes its universal property
(`TauCeti.SimplicialHomotopyCategory.lift` and `liftEquiv`), characterizes equality of morphisms
in the homotopy category for locally Kan simplicial categories and `TopCat.{u}`, and develops
simplicial homotopy equivalences (`IsHomotopyEquiv` and `HomotopyEquiv`) together with their
characterization as morphisms invertible in `TauCeti.SimplicialHomotopyCategory C`.

## Main declarations

* `CategoryTheory.SimplicialCategory.toHomotopyCategory`,
  `CategoryTheory.SimplicialCategory.bijective_toHomotopyCategory_obj`,
  `CategoryTheory.SimplicialCategory.full_toHomotopyCategory`,
  `CategoryTheory.SimplicialCategory.essSurj_toHomotopyCategory`,
  `CategoryTheory.SimplicialCategory.toHomotopyCategory_map_eq_iff`,
  `CategoryTheory.SimplicialCategory.toHomotopyCategory_map_eq_iff_nonempty_homotopy`,
  `TopCat.toHomotopyCategory_map_eq_iff_homotopic`,
  `CategoryTheory.SimplicialCategory.toFunctor_comp_toHomotopyCategory`: canonical quotient functor
  to `TauCeti.SimplicialHomotopyCategory` and its basic properties.
* `TauCeti.SimplicialHomotopyCategory.lift`,
  `TauCeti.SimplicialHomotopyCategory.toHomotopyCategory_comp_lift`,
  `TauCeti.SimplicialHomotopyCategory.lift_unique`,
  `TauCeti.SimplicialHomotopyCategory.liftEquiv`: universal property of the homotopy category.
* `CategoryTheory.SimplicialCategory.IsHomotopyEquiv`,
  `CategoryTheory.SimplicialCategory.HomotopyEquiv`,
  `CategoryTheory.SimplicialCategory.isHomotopyEquiv_iff_exists_homotopyEquiv`,
  `CategoryTheory.SimplicialCategory.IsHomotopyEquiv.isIso_toHomotopyCategory_map`,
  `CategoryTheory.SimplicialCategory.isIso_toHomotopyCategory_map_iff_isHomotopyEquiv`:
  simplicial homotopy equivalences, closure properties, detection in the homotopy category, and
  nontrivial `SSet.{0}` witnesses.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial

namespace CategoryTheory.SimplicialCategory

/-! ### Canonical quotient functor `toHomotopyCategory` -/

section HomotopyCategory

universe v v' u u'

/-- Canonical quotient functor from a simplicial category `C` to its homotopy category
`TauCeti.SimplicialHomotopyCategory C`, acting as the identity on objects and sending `f : X ⟶ Y`
to the connected component `homMk (homEquiv' X Y f)` of `sHom X Y`. -/
noncomputable def toHomotopyCategory (C : Type u) [Category.{v} C] [SimplicialCategory C] :
    C ⥤ TauCeti.SimplicialHomotopyCategory C where
  obj X := .of X
  map {X Y} f := TauCeti.SimplicialHomotopyCategory.homMk (homEquiv' X Y f)
  map_id X := by rw [homEquiv'_id, TauCeti.SimplicialHomotopyCategory.homMk_eId]
  map_comp f g := by rw [homEquiv'_comp, TauCeti.SimplicialHomotopyCategory.homMk_comp_homMk]

section QuotientProperties

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Object action of `toHomotopyCategory C`. -/
@[simp] lemma toHomotopyCategory_obj (X : C) : (toHomotopyCategory C).obj X = .of X := rfl

/-- Morphism action of `toHomotopyCategory C` via `homEquiv'` and `homMk`. -/
@[simp] lemma toHomotopyCategory_map {X Y : C} (f : X ⟶ Y) :
    (toHomotopyCategory C).map f = TauCeti.SimplicialHomotopyCategory.homMk (homEquiv' X Y f) := rfl

variable (C) in
/-- The canonical quotient functor `toHomotopyCategory C` is bijective on objects. -/
theorem bijective_toHomotopyCategory_obj : Function.Bijective (toHomotopyCategory C).obj :=
  ⟨fun _ _ h ↦ congrArg TauCeti.SimplicialHomotopyCategory.as h, fun Y ↦ ⟨Y.as, rfl⟩⟩

variable (C) in
/-- The canonical quotient functor `toHomotopyCategory C` is full because every connected component
of `sHom X Y` is represented by a `0`-simplex, hence by a morphism `X ⟶ Y` via `homEquiv'`. -/
instance full_toHomotopyCategory : (toHomotopyCategory C).Full where
  map_surjective {X Y} φ := by
    obtain ⟨v, rfl⟩ := TauCeti.SimplicialHomotopyCategory.homMk_surjective φ
    exact ⟨(homEquiv' X Y).symm v, by simp⟩

variable (C) in
/-- The canonical quotient functor `toHomotopyCategory C` is essentially surjective. -/
instance essSurj_toHomotopyCategory : (toHomotopyCategory C).EssSurj where
  mem_essImage Y := ⟨Y.as, ⟨Iso.refl Y⟩⟩

/-- Elementary simplicial homotopies become equalities in `TauCeti.SimplicialHomotopyCategory C`. -/
lemma Homotopy.toHomotopyCategory_map_eq {X Y : C} {f g : X ⟶ Y} (H : Homotopy f g) :
    (toHomotopyCategory C).map f = (toHomotopyCategory C).map g :=
  TauCeti.SimplicialHomotopyCategory.homMk_eq_homMk H

/-- Two morphisms `f, g : X ⟶ Y` become equal in `TauCeti.SimplicialHomotopyCategory C` if and only
if their `0`-simplices in `sHom X Y` are joined by a zigzag of edges. -/
lemma toHomotopyCategory_map_eq_iff {X Y : C} (f g : X ⟶ Y) :
    (toHomotopyCategory C).map f = (toHomotopyCategory C).map g ↔
      Relation.EqvGen SSet.π₀Rel (homEquiv' X Y f) (homEquiv' X Y g) :=
  TauCeti.SimplicialHomotopyCategory.homMk_eq_homMk_iff (homEquiv' X Y f) (homEquiv' X Y g)

/-- Simp-normal-form characterization of morphism equality in `SimplicialHomotopyCategory C` for
locally Kan simplicial categories. -/
@[simp]
lemma homMk_homEquiv'_eq_iff_nonempty_homotopy [IsLocallyKan C] {X Y : C} (f g : X ⟶ Y) :
    TauCeti.SimplicialHomotopyCategory.homMk (homEquiv' X Y f) =
      TauCeti.SimplicialHomotopyCategory.homMk (homEquiv' X Y g) ↔ Nonempty (Homotopy f g) := by
  rw [← TauCeti.SimplicialHomotopyCategory.homEquiv.apply_eq_iff_eq,
    TauCeti.SimplicialHomotopyCategory.homEquiv_homMk,
    TauCeti.SimplicialHomotopyCategory.homEquiv_homMk,
    SSet.π₀.mk_eq_mk_iff_nonempty_edge]

/-- In a locally Kan simplicial category, two morphisms become equal in
`TauCeti.SimplicialHomotopyCategory C` if and only if there is an elementary simplicial homotopy
between them. -/
lemma toHomotopyCategory_map_eq_iff_nonempty_homotopy [IsLocallyKan C] {X Y : C} (f g : X ⟶ Y) :
    (toHomotopyCategory C).map f = (toHomotopyCategory C).map g ↔ Nonempty (Homotopy f g) :=
  homMk_homEquiv'_eq_iff_nonempty_homotopy f g

/-- For a discretely enriched category, `toHomotopyCategory` is faithful as well. -/
instance faithful_toHomotopyCategory_discreteEnriched (D : Type u) [Category.{v} D] :
    (toHomotopyCategory (DiscreteEnriched D)).Faithful where
  map_injective {X Y} f g h := by
    rwa [toHomotopyCategory_map_eq_iff_nonempty_homotopy,
      DiscreteEnriched.nonempty_homotopy_iff] at h

/-- Compatibility of `toHomotopyCategory` with simplicially enriched functors: the underlying
ordinary functor followed by `toHomotopyCategory` equals `toHomotopyCategory` followed by
`F.mapHomotopyCategory`. -/
theorem toFunctor_comp_toHomotopyCategory {D : Type u'} [Category.{v} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{v} C D) :
    F.toFunctor ⋙ toHomotopyCategory D = toHomotopyCategory C ⋙ F.mapHomotopyCategory :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦
    (congrArg TauCeti.SimplicialHomotopyCategory.homMk
      (EnrichedFunctor.homEquiv'_toFunctor_map F f)).trans <|
      (F.mapHomotopyCategory_map_homMk (homEquiv' _ _ f)).symm.trans <|
        (Category.comp_id _).symm.trans (Category.id_comp _).symm

end QuotientProperties

end HomotopyCategory

end CategoryTheory.SimplicialCategory

namespace TopCat

universe u

open CategoryTheory SimplicialCategory
open scoped TopCat.Simplicial

/-- In `TopCat.{u}` equipped with `TopCat.Simplicial`, two continuous maps become equal in
`TauCeti.SimplicialHomotopyCategory TopCat.{u}` if and only if they are homotopic. -/
theorem toHomotopyCategory_map_eq_iff_homotopic {X Y : TopCat.{u}} (f g : X ⟶ Y) :
    (toHomotopyCategory TopCat.{u}).map f = (toHomotopyCategory TopCat.{u}).map g ↔
      ContinuousMap.Homotopic f.hom g.hom :=
  (toHomotopyCategory_map_eq_iff_nonempty_homotopy f g).trans
    (nonempty_simplicialHomotopy_iff f g)

end TopCat

namespace TauCeti.SimplicialHomotopyCategory

universe v v' u u'

open CategoryTheory SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {E : Type u'} [Category.{v'} E]

/-- Universal property of `TauCeti.SimplicialHomotopyCategory C`: any ordinary functor `G : C ⥤ E`
sending elementary simplicial homotopies to equalities descends to a functor
`TauCeti.SimplicialHomotopyCategory C ⥤ E`. -/
noncomputable def lift (G : C ⥤ E)
    (hG : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, Homotopy f g → G.map f = G.map g) :
    TauCeti.SimplicialHomotopyCategory C ⥤ E where
  obj X := G.obj X.as
  map {X Y} φ := SSet.π₀.lift (fun v ↦ G.map ((homEquiv' X.as Y.as).symm v))
    (fun v₀ v₁ e ↦ hG (e.ofEq ((homEquiv' X.as Y.as).apply_symm_apply v₀).symm
      ((homEquiv' X.as Y.as).apply_symm_apply v₁).symm))
    (homEquiv φ)
  map_id X := by rw [← homMk_eId, ← homEquiv'_id, homEquiv_homMk, SSet.π₀.lift_mk,
    Equiv.symm_apply_apply, G.map_id]
  map_comp {X Y Z} φ ψ := by
    obtain ⟨v₁, rfl⟩ := homMk_surjective φ; obtain ⟨v₂, rfl⟩ := homMk_surjective ψ
    obtain ⟨f₁, rfl⟩ := (homEquiv' X.as Y.as).surjective v₁
    obtain ⟨f₂, rfl⟩ := (homEquiv' Y.as Z.as).surjective v₂
    rw [homMk_comp_homMk, ← homEquiv'_comp, homEquiv_homMk, homEquiv_homMk, homEquiv_homMk,
      SSet.π₀.lift_mk, SSet.π₀.lift_mk, SSet.π₀.lift_mk,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, G.map_comp]

/-- Object action of `lift G hG`. -/
@[simp] lemma lift_obj (G : C ⥤ E)
    (hG : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, Homotopy f g → G.map f = G.map g)
    (X : TauCeti.SimplicialHomotopyCategory C) : (lift G hG).obj X = G.obj X.as := rfl

/-- Action of `lift G hG` on morphisms represented by `homMk v`. -/
@[simp] lemma lift_map_homMk (G : C ⥤ E)
    (hG : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, Homotopy f g → G.map f = G.map g)
    {X Y : C} (v : sHom X Y _⦋0⦌) :
    (lift G hG).map (homMk v) = G.map ((homEquiv' X Y).symm v) := by
  dsimp [lift]; rw [homEquiv_homMk, SSet.π₀.lift_mk]

/-- Evaluating `lift G hG` on `(toHomotopyCategory C).map f` recovers `G.map f`. -/
lemma lift_map_toHomotopyCategory_map (G : C ⥤ E)
    (hG : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, Homotopy f g → G.map f = G.map g)
    {X Y : C} (f : X ⟶ Y) : (lift G hG).map ((toHomotopyCategory C).map f) = G.map f := by simp

/-- Precomposing `lift G hG` with `toHomotopyCategory C` strictly recovers `G`. -/
@[simp]
theorem toHomotopyCategory_comp_lift (G : C ⥤ E)
    (hG : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, Homotopy f g → G.map f = G.map g) :
    toHomotopyCategory C ⋙ lift G hG = G :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦
    (lift_map_toHomotopyCategory_map G hG f).trans <|
      (Category.comp_id (G.map f)).symm.trans (Category.id_comp _).symm

/-- Precomposition with `toHomotopyCategory C` is injective on functors out of
`TauCeti.SimplicialHomotopyCategory C`. -/
lemma toHomotopyCategory_comp_injective
    {K₁ K₂ : TauCeti.SimplicialHomotopyCategory C ⥤ E}
    (h : toHomotopyCategory C ⋙ K₁ = toHomotopyCategory C ⋙ K₂) : K₁ = K₂ := by
  refine CategoryTheory.Functor.ext (fun X ↦ CategoryTheory.Functor.congr_obj h X.as)
    fun X Y φ ↦ ?_
  obtain ⟨f, rfl⟩ := (toHomotopyCategory C).map_surjective (X := X.as) (Y := Y.as) φ
  exact CategoryTheory.Functor.congr_hom h f

/-- Uniqueness of the descended functor `lift G hG`: any functor `K` satisfying
`toHomotopyCategory C ⋙ K = G` equals `lift G hG`. -/
theorem lift_unique (G : C ⥤ E)
    (hG : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, Homotopy f g → G.map f = G.map g)
    {K : TauCeti.SimplicialHomotopyCategory C ⥤ E}
    (hK : toHomotopyCategory C ⋙ K = G) : K = lift G hG :=
  toHomotopyCategory_comp_injective (hK.trans (toHomotopyCategory_comp_lift G hG).symm)

/-- Explicit bijection between functors `TauCeti.SimplicialHomotopyCategory C ⥤ E` and ordinary
functors `G : C ⥤ E` invariant under elementary simplicial homotopies. -/
noncomputable def liftEquiv :
    (TauCeti.SimplicialHomotopyCategory C ⥤ E) ≃
      { G : C ⥤ E // ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, Homotopy f g → G.map f = G.map g } where
  toFun K := ⟨toHomotopyCategory C ⋙ K,
    fun _ _ _ _ H ↦ congrArg K.map H.toHomotopyCategory_map_eq⟩
  invFun G := lift G.1 G.2
  left_inv K := (lift_unique (toHomotopyCategory C ⋙ K) _ rfl).symm
  right_inv G := Subtype.ext (toHomotopyCategory_comp_lift G.1 G.2)

/-- Underlying functor formula for the forward direction of `liftEquiv`. -/
@[simp] lemma liftEquiv_apply_coe (K : TauCeti.SimplicialHomotopyCategory C ⥤ E) :
    (liftEquiv K).1 = toHomotopyCategory C ⋙ K := rfl

/-- Formula for the inverse direction of `liftEquiv`. -/
@[simp] lemma liftEquiv_symm_apply
    (G : { G : C ⥤ E // ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, Homotopy f g → G.map f = G.map g }) :
    liftEquiv.symm G = lift G.1 G.2 := rfl

end TauCeti.SimplicialHomotopyCategory

/-! ### Simplicial homotopy equivalences -/

namespace CategoryTheory.SimplicialCategory

section HomotopyEquiv

universe v u u'

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A morphism `f : X ⟶ Y` in a simplicial category `C` is a *simplicial homotopy equivalence* when
there exists `g : Y ⟶ X` together with elementary simplicial homotopies from `f ≫ g` to `𝟙 X` and
from `g ≫ f` to `𝟙 Y`. -/
def IsHomotopyEquiv {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, Nonempty (Homotopy (f ≫ g) (𝟙 X)) ∧ Nonempty (Homotopy (g ≫ f) (𝟙 Y))

/-- Definitional unfolding of `IsHomotopyEquiv f`. -/
@[simp, grind =] lemma isHomotopyEquiv_iff {X Y : C} (f : X ⟶ Y) :
    IsHomotopyEquiv f ↔
      ∃ g : Y ⟶ X, Nonempty (Homotopy (f ≫ g) (𝟙 X)) ∧ Nonempty (Homotopy (g ≫ f) (𝟙 Y)) :=
  Iff.rfl

/-- A bundled simplicial homotopy equivalence between objects `X` and `Y` in a simplicial
category `C`. -/
@[ext]
structure HomotopyEquiv (X Y : C) : Type v where
  /-- The forward morphism. -/
  toHom : X ⟶ Y
  /-- The backward morphism (simplicial homotopy inverse). -/
  invHom : Y ⟶ X
  /-- An elementary simplicial homotopy from `toHom ≫ invHom` to `𝟙 X`. -/
  leftEdge : Homotopy (toHom ≫ invHom) (𝟙 X)
  /-- An elementary simplicial homotopy from `invHom ≫ toHom` to `𝟙 Y`. -/
  rightEdge : Homotopy (invHom ≫ toHom) (𝟙 Y)

namespace HomotopyEquiv

/-- The inverse of a bundled simplicial homotopy equivalence. -/
def symm {X Y : C} (e : HomotopyEquiv X Y) : HomotopyEquiv Y X where
  toHom := e.invHom
  invHom := e.toHom
  leftEdge := e.rightEdge
  rightEdge := e.leftEdge

/-- The forward morphism of `e.symm` is `e.invHom`. -/
@[simp, grind =] lemma symm_toHom {X Y : C} (e : HomotopyEquiv X Y) :
    e.symm.toHom = e.invHom := rfl

/-- The backward morphism of `e.symm` is `e.toHom`. -/
@[simp, grind =] lemma symm_invHom {X Y : C} (e : HomotopyEquiv X Y) :
    e.symm.invHom = e.toHom := rfl

/-- The left homotopy of `e.symm` is `e.rightEdge`. -/
@[simp, grind =] lemma symm_leftEdge {X Y : C} (e : HomotopyEquiv X Y) :
    e.symm.leftEdge = e.rightEdge := rfl

/-- The right homotopy of `e.symm` is `e.leftEdge`. -/
@[simp, grind =] lemma symm_rightEdge {X Y : C} (e : HomotopyEquiv X Y) :
    e.symm.rightEdge = e.leftEdge := rfl

/-- Taking the inverse of a bundled simplicial homotopy equivalence twice recovers the original
equivalence. -/
@[simp, grind =] lemma symm_symm {X Y : C} (e : HomotopyEquiv X Y) : e.symm.symm = e := rfl

/-- The identity simplicial homotopy equivalence on an object `X`. -/
def refl (X : C) : HomotopyEquiv X X where
  toHom := 𝟙 X
  invHom := 𝟙 X
  leftEdge := Homotopy.ofEq (Category.id_comp _)
  rightEdge := Homotopy.ofEq (Category.id_comp _)

/-- The forward morphism of `refl X` is `𝟙 X`. -/
@[simp, grind =] lemma refl_toHom (X : C) : (refl X).toHom = 𝟙 X := rfl

/-- The backward morphism of `refl X` is `𝟙 X`. -/
@[simp, grind =] lemma refl_invHom (X : C) : (refl X).invHom = 𝟙 X := rfl

/-- Self-homotopy equivalences are inhabited by the identity equivalence `refl X`. -/
instance (X : C) : Inhabited (HomotopyEquiv X X) := ⟨refl X⟩

/-- Every categorical isomorphism `X ≅ Y` induces a bundled simplicial homotopy equivalence. -/
def ofIso {X Y : C} (e : X ≅ Y) : HomotopyEquiv X Y where
  toHom := e.hom
  invHom := e.inv
  leftEdge := Homotopy.ofEq e.hom_inv_id
  rightEdge := Homotopy.ofEq e.inv_hom_id

/-- The forward morphism of `ofIso e` is `e.hom`. -/
@[simp, grind =] lemma ofIso_toHom {X Y : C} (e : X ≅ Y) : (ofIso e).toHom = e.hom := rfl

/-- The backward morphism of `ofIso e` is `e.inv`. -/
@[simp, grind =] lemma ofIso_invHom {X Y : C} (e : X ≅ Y) : (ofIso e).invHom = e.inv := rfl

/-- The forward morphism of a bundled simplicial homotopy equivalence satisfies
`IsHomotopyEquiv`. -/
lemma isHomotopyEquiv {X Y : C} (e : HomotopyEquiv X Y) : IsHomotopyEquiv e.toHom :=
  ⟨e.invHom, ⟨e.leftEdge⟩, ⟨e.rightEdge⟩⟩

end HomotopyEquiv

/-- A morphism `f : X ⟶ Y` satisfies `IsHomotopyEquiv f` if and only if it is the forward morphism
of a bundled `HomotopyEquiv X Y`. -/
lemma isHomotopyEquiv_iff_exists_homotopyEquiv {X Y : C} (f : X ⟶ Y) :
    IsHomotopyEquiv f ↔ ∃ e : HomotopyEquiv X Y, e.toHom = f :=
  ⟨fun ⟨g, ⟨hL⟩, ⟨hR⟩⟩ ↦ ⟨⟨f, g, hL, hR⟩, rfl⟩, fun ⟨e, he⟩ ↦ he ▸ e.isHomotopyEquiv⟩

namespace IsHomotopyEquiv

/-- Every categorical isomorphism in a simplicial category is a simplicial homotopy equivalence. -/
lemma of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : IsHomotopyEquiv f :=
  ⟨inv f, ⟨Homotopy.ofEq (IsIso.hom_inv_id f)⟩, ⟨Homotopy.ofEq (IsIso.inv_hom_id f)⟩⟩

/-- Every simplicial homotopy equivalence admits a homotopy inverse which is itself a simplicial
homotopy equivalence. -/
lemma symm {X Y : C} {f : X ⟶ Y} (hf : IsHomotopyEquiv f) :
    ∃ g : Y ⟶ X, IsHomotopyEquiv g ∧
      Nonempty (Homotopy (f ≫ g) (𝟙 X)) ∧ Nonempty (Homotopy (g ≫ f) (𝟙 Y)) :=
  let ⟨g, hfg, hgf⟩ := hf; ⟨g, ⟨f, hgf, hfg⟩, hfg, hgf⟩

/-- Chosen homotopy inverse of a simplicial homotopy equivalence. -/
noncomputable def inv {X Y : C} {f : X ⟶ Y} (hf : IsHomotopyEquiv f) : Y ⟶ X := hf.choose

/-- Existence of an elementary simplicial homotopy from `f ≫ hf.inv` to `𝟙 X`. -/
lemma hom_inv_homotopy {X Y : C} {f : X ⟶ Y} (hf : IsHomotopyEquiv f) :
    Nonempty (Homotopy (f ≫ hf.inv) (𝟙 X)) := hf.choose_spec.1

/-- Existence of an elementary simplicial homotopy from `hf.inv ≫ f` to `𝟙 Y`. -/
lemma inv_hom_homotopy {X Y : C} {f : X ⟶ Y} (hf : IsHomotopyEquiv f) :
    Nonempty (Homotopy (hf.inv ≫ f) (𝟙 Y)) := hf.choose_spec.2

/-- The chosen homotopy inverse `hf.inv` of a simplicial homotopy equivalence is itself a
simplicial homotopy equivalence. -/
lemma isHomotopyEquiv_inv {X Y : C} {f : X ⟶ Y} (hf : IsHomotopyEquiv f) :
    IsHomotopyEquiv hf.inv := ⟨f, hf.inv_hom_homotopy, hf.hom_inv_homotopy⟩

private lemma comp_homotopy_id [IsLocallyKan C] {A B D : C}
    (u : A ⟶ B) (v : B ⟶ D) (w : D ⟶ B) (z : B ⟶ A)
    (Hvw : Homotopy (v ≫ w) (𝟙 B)) (Huz : Homotopy (u ≫ z) (𝟙 A)) :
    Nonempty (Homotopy ((u ≫ v) ≫ w ≫ z) (𝟙 A)) :=
  ⟨((Homotopy.ofEq (by simp [Category.assoc])).trans
    ((Hvw.whiskerRight z).whiskerLeft u)).trans ((Homotopy.ofEq (by simp)).trans Huz)⟩

/-- Simplicial homotopy equivalences are closed under composition in any locally Kan simplicial
category. -/
lemma comp [IsLocallyKan C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsHomotopyEquiv f) (hg : IsHomotopyEquiv g) : IsHomotopyEquiv (f ≫ g) := by
  obtain ⟨f', ⟨Hff'⟩, ⟨Hf'f⟩⟩ := hf; obtain ⟨g', ⟨Hgg'⟩, ⟨Hg'g⟩⟩ := hg
  exact ⟨g' ≫ f', comp_homotopy_id f g g' f' Hgg' Hff', comp_homotopy_id g' f' f g Hf'f Hg'g⟩

/-- Simplicially enriched functors preserve simplicial homotopy equivalences. -/
lemma map {D : Type u'} [Category.{v} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{v} C D) {X Y : C} {f : X ⟶ Y} (hf : IsHomotopyEquiv f) :
    IsHomotopyEquiv (F.toFunctor.map f) := by
  obtain ⟨g, ⟨Hfg⟩, ⟨Hgf⟩⟩ := hf
  exact ⟨F.toFunctor.map g,
    ⟨SSet.Edge.mk (Hfg.map F).edge (by rw [← F.toFunctor.map_comp]; exact (Hfg.map F).δ_one)
      (by rw [← F.toFunctor.map_id]; exact (Hfg.map F).δ_zero)⟩,
    ⟨SSet.Edge.mk (Hgf.map F).edge (by rw [← F.toFunctor.map_comp]; exact (Hgf.map F).δ_one)
      (by rw [← F.toFunctor.map_id]; exact (Hgf.map F).δ_zero)⟩⟩

/-- In any simplicial category, every simplicial homotopy equivalence becomes an isomorphism in
`TauCeti.SimplicialHomotopyCategory C`. -/
lemma isIso_toHomotopyCategory_map {X Y : C} {f : X ⟶ Y} (hf : IsHomotopyEquiv f) :
    IsIso ((toHomotopyCategory C).map f) := by
  obtain ⟨g, ⟨Hfg⟩, ⟨Hgf⟩⟩ := hf
  exact ⟨(toHomotopyCategory C).map g,
    by rw [← Functor.map_comp, Hfg.toHomotopyCategory_map_eq, Functor.map_id],
    by rw [← Functor.map_comp, Hgf.toHomotopyCategory_map_eq, Functor.map_id]⟩

end IsHomotopyEquiv

/-- Simp-normal-form characterization of isomorphisms in `TauCeti.SimplicialHomotopyCategory C` for
locally Kan simplicial categories. -/
@[simp]
lemma isIso_homMk_homEquiv'_iff_isHomotopyEquiv [IsLocallyKan C] {X Y : C} (f : X ⟶ Y) :
    IsIso (TauCeti.SimplicialHomotopyCategory.homMk (homEquiv' X Y f)) ↔ IsHomotopyEquiv f := by
  refine ⟨fun hIso ↦ ?_, fun hf ↦ hf.isIso_toHomotopyCategory_map⟩
  obtain ⟨φ, h₁, h₂⟩ := hIso
  obtain ⟨v, rfl⟩ := TauCeti.SimplicialHomotopyCategory.homMk_surjective φ
  obtain ⟨g, rfl⟩ := (homEquiv' Y X).surjective v
  rw [← TauCeti.SimplicialHomotopyCategory.homMk_eId, ← homEquiv'_id,
    TauCeti.SimplicialHomotopyCategory.homMk_comp_homMk, ← homEquiv'_comp,
    homMk_homEquiv'_eq_iff_nonempty_homotopy] at h₁ h₂
  exact ⟨g, h₁, h₂⟩

/-- In a locally Kan simplicial category, a morphism `f : X ⟶ Y` becomes an isomorphism in
`TauCeti.SimplicialHomotopyCategory C` if and only if `f` is a simplicial homotopy equivalence. -/
lemma isIso_toHomotopyCategory_map_iff_isHomotopyEquiv [IsLocallyKan C] {X Y : C} (f : X ⟶ Y) :
    IsIso ((toHomotopyCategory C).map f) ↔ IsHomotopyEquiv f :=
  isIso_homMk_homEquiv'_iff_isHomotopyEquiv f

section Witnesses

/-- Nontrivial positive witness for `IsHomotopyEquiv`: the terminal projection `Δ[1] ⟶ Δ[0]` in
`SSet.{0}` is a simplicial homotopy equivalence that is not an isomorphism. -/
theorem exists_isHomotopyEquiv_and_not_isIso_sset :
    ∃ f : (Δ[1] : SSet.{0}) ⟶ Δ[0], IsHomotopyEquiv f ∧ ¬ IsIso f := by
  let p : (Δ[1] : SSet.{0}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from Δ[1]
  let i : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  refine ⟨p, ⟨i, ?_, ?_⟩, ?_⟩
  · have hpi : p ≫ i = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by ext ⟨n⟩ x; rfl
    exact ⟨(ssetHomotopyEquiv (p ≫ i) (𝟙 Δ[1])).symm (hpi ▸ SSet.stdSimplex.contraction 1)⟩
  · exact ⟨Homotopy.ofEq SSet.stdSimplex.ext₀⟩
  · intro hIso
    have hinj : Function.Injective (p.app (op ⦋0⦌)) :=
      ((isIso_iff_bijective (p.app (op ⦋0⦌))).1 inferInstance).1
    have h01 : SSet.stdSimplex.obj₀Equiv.{0}.symm 0 = SSet.stdSimplex.obj₀Equiv.{0}.symm 1 :=
      hinj (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (_ : Fin 1) _))
    exact absurd (SSet.stdSimplex.obj₀Equiv.{0}.symm.injective h01) (by decide)

/-- Nontrivial negative witness for `IsHomotopyEquiv`: the constant endomorphism of the two-point
discrete simplicial set `(Functor.const SimplexCategoryᵒᵖ).obj Bool` in `SSet.{0}` is not a
simplicial homotopy equivalence. -/
theorem exists_not_isHomotopyEquiv_sset :
    ∃ f : (Functor.const SimplexCategoryᵒᵖ).obj Bool ⟶
        (Functor.const SimplexCategoryᵒᵖ).obj Bool, ¬ IsHomotopyEquiv f := by
  let K : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Bool
  let c : K ⟶ K := (Functor.const SimplexCategoryᵒᵖ).map (↾fun _ : Bool ↦ false)
  refine ⟨c, fun ⟨g, ⟨Hcg⟩, _⟩ ↦ ?_⟩
  have hπ₀ := (ssetHomotopyEquiv (c ≫ g) (𝟙 K) Hcg).mapπ₀_eq
  have hft : SSet.mapπ₀ (c ≫ g) (SSet.π₀.mk false) = SSet.mapπ₀ (c ≫ g) (SSet.π₀.mk true) := by
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]; rfl
  rw [hπ₀, SSet.mapπ₀_id_apply, SSet.mapπ₀_id_apply] at hft
  exact Bool.false_ne_true (by simpa using congrArg (SSet.constπ₀Equiv Bool) hft)

end Witnesses

end HomotopyEquiv

end CategoryTheory.SimplicialCategory
