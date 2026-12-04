module

public import TauCeti.CategoryTheory.Functor.RingEquivEnd
public import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# Additive Group Equivalences of Morphism Spaces in Preadditive Categories

This module constructs canonical abelian group equivalences on morphism spaces in arbitrary
preadditive categories induced by object isomorphisms, fully faithful additive functors, binary
biproducts, `2 × 2` block biproducts, and indexed biproducts, together with functoriality and
endomorphism-ring coherence lemmas.

## Main declarations

* `CategoryTheory.Iso.homAddEquiv`, `CategoryTheory.Functor.map_homAddEquiv`,
  `CategoryTheory.Functor.mapAddHom_comp_homAddEquiv`: abelian group congruence of morphism spaces
  along object isomorphisms and its compatibility with arbitrary and additive functors.
* `CategoryTheory.Functor.FullyFaithful.mapAddEquiv`: abelian group isomorphism
  `(X ⟶ Y) ≃+ (F.obj X ⟶ F.obj Y)` for a fully faithful additive functor `F`, compatible with
  `CategoryTheory.Functor.FullyFaithful.ringEquivEnd`.
* `CategoryTheory.Limits.homBiprodAddEquiv`, `CategoryTheory.Limits.homToBiprodAddEquiv`,
  `CategoryTheory.Limits.biprodHomBiprodAddEquiv`: abelian group decompositions for morphisms out
  of, into, and between binary biproducts, compatible with
  `CategoryTheory.Limits.Biprod.ofComponents`.
* `CategoryTheory.Limits.homBiproductAddEquiv`, `CategoryTheory.Limits.homToBiproductAddEquiv`:
  abelian group decompositions for morphisms out of and into indexed biproducts `⨁ X`, expanding to
  finite sums when the index type is `Fintype`.
-/

@[expose] public section

universe u v w v' u'

namespace CategoryTheory

namespace Iso

section HomAddEquiv

variable {C : Type u} [Category.{v} C] [Preadditive C] {X X' Y Y' : C} (α : X ≅ X') (β : Y ≅ Y')

/-- Object isomorphisms `α : X ≅ X'` and `β : Y ≅ Y'` in a preadditive category induce a canonical
abelian group isomorphism `(X ⟶ Y) ≃+ (X' ⟶ Y')` sending `f ↦ α.inv ≫ f ≫ β.hom`, upgrading
`Iso.homCongr`. -/
def homAddEquiv : (X ⟶ Y) ≃+ (X' ⟶ Y') where
  __ := α.homCongr β
  map_add' _ _ := by simp [homCongr_apply]

/-- Definitional unfolding of `Iso.homAddEquiv`. -/
theorem homAddEquiv_def :
    α.homAddEquiv β = { α.homCongr β with map_add' := fun _ _ ↦ by simp [homCongr_apply] } := rfl

/-- The underlying equivalence of `α.homAddEquiv β` is `α.homCongr β`. -/
@[simp, grind =]
theorem homAddEquiv_toEquiv : (α.homAddEquiv β : (X ⟶ Y) ≃ (X' ⟶ Y')) = α.homCongr β := rfl

/-- Evaluation of `α.homAddEquiv β` sends `f` to `α.inv ≫ f ≫ β.hom`. -/
@[simp, grind =] theorem homAddEquiv_apply (f : X ⟶ Y) : α.homAddEquiv β f = α.inv ≫ f ≫ β.hom :=
  rfl

/-- Symmetrizing `Iso.homAddEquiv` reverses both object isomorphisms. -/
@[simp, grind =]
theorem homAddEquiv_symm : (α.homAddEquiv β).symm = α.symm.homAddEquiv β.symm := rfl

/-- Evaluation of `(α.homAddEquiv β).symm` sends `g` to `α.hom ≫ g ≫ β.inv`. -/
theorem homAddEquiv_symm_apply (g : X' ⟶ Y') : (α.homAddEquiv β).symm g = α.hom ≫ g ≫ β.inv := rfl

/-- `Iso.homAddEquiv` at identity isomorphisms is the identity `AddEquiv`. -/
@[simp, grind =]
theorem homAddEquiv_refl (X Y : C) :
    (Iso.refl X).homAddEquiv (Iso.refl Y) = AddEquiv.refl (X ⟶ Y) := by ext f; simp

/-- `Iso.homAddEquiv` carries composite object isomorphisms to composite additive equivalences. -/
@[simp, grind =]
theorem homAddEquiv_trans {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    (α₁ : X₁ ≅ X₂) (α₂ : X₂ ≅ X₃) (β₁ : Y₁ ≅ Y₂) (β₂ : Y₂ ≅ Y₃) :
    (α₁ ≪≫ α₂).homAddEquiv (β₁ ≪≫ β₂) = (α₁.homAddEquiv β₁).trans (α₂.homAddEquiv β₂) := by
  ext f; simp

/-- `Iso.homAddEquiv` is compatible with categorical composition when middle isomorphisms agree. -/
theorem homAddEquiv_comp {Z Z' : C} (γ : Z ≅ Z') (f : X ⟶ Y) (g : Y ⟶ Z) :
    α.homAddEquiv γ (f ≫ g) = α.homAddEquiv β f ≫ β.homAddEquiv γ g := by simp

/-- At matching source and target isomorphisms, `Iso.homAddEquiv` maps `𝟙 X` to `𝟙 X'`. -/
theorem homAddEquiv_id : α.homAddEquiv α (𝟙 X) = 𝟙 X' := by simp

/-- The additive equivalence underlying `Iso.endRingEquiv α` is `α.homAddEquiv α` conjugated by
`End.addEquiv`. -/
theorem endRingEquiv_toAddEquiv :
    α.endRingEquiv.toAddEquiv = End.addEquiv.trans ((α.homAddEquiv α).trans End.addEquiv.symm) := by
  ext f; simp

end HomAddEquiv

end Iso

namespace Functor

section MapHomAddEquiv

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]

/-- Every functor `F : C ⥤ D` between preadditive categories commutes with the action of
`Iso.homAddEquiv` on morphisms (without requiring `F` to be additive). -/
theorem map_homAddEquiv (F : C ⥤ D) {X X' Y Y' : C} (α : X ≅ X') (β : Y ≅ Y') (f : X ⟶ Y) :
    F.map (α.homAddEquiv β f) = (F.mapIso α).homAddEquiv (F.mapIso β) (F.map f) := by simp

/-- For an additive functor `F : C ⥤ D`, `F.mapAddHom` intertwines `Iso.homAddEquiv` on `C` and `D`
as abelian group homomorphisms. -/
theorem mapAddHom_comp_homAddEquiv (F : C ⥤ D) [F.Additive] {X X' Y Y' : C}
    (α : X ≅ X') (β : Y ≅ Y') :
    F.mapAddHom.comp (α.homAddEquiv β).toAddMonoidHom =
      ((F.mapIso α).homAddEquiv (F.mapIso β)).toAddMonoidHom.comp F.mapAddHom := by ext f; simp

end MapHomAddEquiv

namespace FullyFaithful

section HomAddEquiv

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] {F : C ⥤ D} [F.Additive]
  (hF : F.FullyFaithful) (X Y : C)

/-- Every fully faithful additive functor `F : C ⥤ D` induces an abelian group isomorphism
`(X ⟶ Y) ≃+ (F.obj X ⟶ F.obj Y)` with inverse `hF.preimage`, upgrading `hF.homEquiv`. -/
def mapAddEquiv : (X ⟶ Y) ≃+ (F.obj X ⟶ F.obj Y) where
  __ := hF.homEquiv
  map_add' _ _ := F.map_add

/-- Definitional unfolding of `FullyFaithful.mapAddEquiv`. -/
theorem mapAddEquiv_def :
    hF.mapAddEquiv X Y = { hF.homEquiv with map_add' := fun _ _ ↦ F.map_add } := rfl

/-- The underlying equivalence of `hF.mapAddEquiv X Y` is `hF.homEquiv`. -/
@[simp, grind =]
theorem mapAddEquiv_toEquiv : (hF.mapAddEquiv X Y : (X ⟶ Y) ≃ (F.obj X ⟶ F.obj Y)) = hF.homEquiv :=
  rfl

/-- Evaluation of `hF.mapAddEquiv X Y` applies `F.map`. -/
@[simp, grind =] theorem mapAddEquiv_apply (f : X ⟶ Y) : hF.mapAddEquiv X Y f = F.map f := rfl

/-- Evaluation of `(hF.mapAddEquiv X Y).symm` applies `hF.preimage`. -/
@[simp, grind =]
theorem mapAddEquiv_symm_apply (g : F.obj X ⟶ F.obj Y) :
    (hF.mapAddEquiv X Y).symm g = hF.preimage g := rfl

/-- At `X = Y`, the additive equivalence underlying `hF.ringEquivEnd X` agrees with
`hF.mapAddEquiv X X` conjugated by `End.addEquiv`. -/
theorem ringEquivEnd_toAddEquiv :
    (hF.ringEquivEnd X).toAddEquiv =
      End.addEquiv.trans ((hF.mapAddEquiv X X).trans End.addEquiv.symm) := by ext f; simp

/-- On underlying morphisms, `hF.ringEquivEnd X` coincides with `hF.mapAddEquiv X X`. -/
theorem ringEquivEnd_apply_asHom_eq_mapAddEquiv (f : End X) :
    (hF.ringEquivEnd X f).asHom = hF.mapAddEquiv X X f.asHom := by simp

end HomAddEquiv

end FullyFaithful

end Functor

namespace Limits

section BinaryBiprodHom

variable {C : Type u} [Category.{v} C] [Preadditive C]

section HomFromBiprod

variable {X₁ X₂ Y : C} [HasBinaryBiproduct X₁ X₂]

variable (X₁ X₂ Y) in
/-- Morphisms out of a binary biproduct `X₁ ⊞ X₂` in a preadditive category are canonically
isomorphic as an abelian group to `(X₁ ⟶ Y) × (X₂ ⟶ Y)` via `biprod.inl`, `biprod.inr`, and
`biprod.desc`. -/
noncomputable def homBiprodAddEquiv : (X₁ ⊞ X₂ ⟶ Y) ≃+ (X₁ ⟶ Y) × (X₂ ⟶ Y) where
  toFun f := (biprod.inl ≫ f, biprod.inr ≫ f)
  invFun p := biprod.desc p.1 p.2
  left_inv f := biprod.hom_ext' _ _ (by simp) (by simp)
  right_inv p := by ext <;> simp
  map_add' f g := by ext <;> simp

variable (X₁ X₂ Y) in
/-- Definitional unfolding of `Limits.homBiprodAddEquiv`. -/
theorem homBiprodAddEquiv_def :
    homBiprodAddEquiv X₁ X₂ Y =
      { toFun := fun f ↦ (biprod.inl ≫ f, biprod.inr ≫ f), invFun := fun p ↦ biprod.desc p.1 p.2,
        left_inv := fun f ↦ biprod.hom_ext' _ _ (by simp) (by simp),
        right_inv := fun p ↦ by ext <;> simp, map_add' := fun f g ↦ by ext <;> simp } := rfl

/-- Evaluation of `homBiprodAddEquiv X₁ X₂ Y` sends `f` to `(biprod.inl ≫ f, biprod.inr ≫ f)`. -/
theorem homBiprodAddEquiv_apply (f : X₁ ⊞ X₂ ⟶ Y) :
    homBiprodAddEquiv X₁ X₂ Y f = (biprod.inl ≫ f, biprod.inr ≫ f) := rfl

/-- First coordinate of `homBiprodAddEquiv X₁ X₂ Y f` is `biprod.inl ≫ f`. -/
@[simp, grind =]
theorem homBiprodAddEquiv_apply_fst (f : X₁ ⊞ X₂ ⟶ Y) :
    (homBiprodAddEquiv X₁ X₂ Y f).1 = biprod.inl ≫ f := rfl

/-- Second coordinate of `homBiprodAddEquiv X₁ X₂ Y f` is `biprod.inr ≫ f`. -/
@[simp, grind =]
theorem homBiprodAddEquiv_apply_snd (f : X₁ ⊞ X₂ ⟶ Y) :
    (homBiprodAddEquiv X₁ X₂ Y f).2 = biprod.inr ≫ f := rfl

/-- Inverse evaluation of `homBiprodAddEquiv X₁ X₂ Y` applies `biprod.desc`. -/
@[simp, grind =]
theorem homBiprodAddEquiv_symm_apply (p : (X₁ ⟶ Y) × (X₂ ⟶ Y)) :
    (homBiprodAddEquiv X₁ X₂ Y).symm p = biprod.desc p.1 p.2 := rfl

end HomFromBiprod

section HomToBiprod

variable {Y X₁ X₂ : C} [HasBinaryBiproduct X₁ X₂]

variable (Y X₁ X₂) in
/-- Morphisms into a binary biproduct `X₁ ⊞ X₂` in a preadditive category are canonically
isomorphic as an abelian group to `(Y ⟶ X₁) × (Y ⟶ X₂)` via `biprod.fst`, `biprod.snd`, and
`biprod.lift`. -/
noncomputable def homToBiprodAddEquiv : (Y ⟶ X₁ ⊞ X₂) ≃+ (Y ⟶ X₁) × (Y ⟶ X₂) where
  toFun f := (f ≫ biprod.fst, f ≫ biprod.snd)
  invFun p := biprod.lift p.1 p.2
  left_inv f := biprod.hom_ext _ _ (by simp) (by simp)
  right_inv p := by ext <;> simp
  map_add' f g := by ext <;> simp

variable (Y X₁ X₂) in
/-- Definitional unfolding of `Limits.homToBiprodAddEquiv`. -/
theorem homToBiprodAddEquiv_def :
    homToBiprodAddEquiv Y X₁ X₂ =
      { toFun := fun f ↦ (f ≫ biprod.fst, f ≫ biprod.snd), invFun := fun p ↦ biprod.lift p.1 p.2,
        left_inv := fun f ↦ biprod.hom_ext _ _ (by simp) (by simp),
        right_inv := fun p ↦ by ext <;> simp, map_add' := fun f g ↦ by ext <;> simp } := rfl

/-- Evaluation of `homToBiprodAddEquiv Y X₁ X₂` sends `f` to `(f ≫ biprod.fst, f ≫ biprod.snd)`. -/
theorem homToBiprodAddEquiv_apply (f : Y ⟶ X₁ ⊞ X₂) :
    homToBiprodAddEquiv Y X₁ X₂ f = (f ≫ biprod.fst, f ≫ biprod.snd) := rfl

/-- First coordinate of `homToBiprodAddEquiv Y X₁ X₂ f` is `f ≫ biprod.fst`. -/
@[simp, grind =]
theorem homToBiprodAddEquiv_apply_fst (f : Y ⟶ X₁ ⊞ X₂) :
    (homToBiprodAddEquiv Y X₁ X₂ f).1 = f ≫ biprod.fst := rfl

/-- Second coordinate of `homToBiprodAddEquiv Y X₁ X₂ f` is `f ≫ biprod.snd`. -/
@[simp, grind =]
theorem homToBiprodAddEquiv_apply_snd (f : Y ⟶ X₁ ⊞ X₂) :
    (homToBiprodAddEquiv Y X₁ X₂ f).2 = f ≫ biprod.snd := rfl

/-- Inverse evaluation of `homToBiprodAddEquiv Y X₁ X₂` applies `biprod.lift`. -/
@[simp, grind =]
theorem homToBiprodAddEquiv_symm_apply (p : (Y ⟶ X₁) × (Y ⟶ X₂)) :
    (homToBiprodAddEquiv Y X₁ X₂).symm p = biprod.lift p.1 p.2 := rfl

end HomToBiprod

section BlockBiprod

variable {X₁ X₂ Y₁ Y₂ : C} [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct Y₁ Y₂]

variable (X₁ X₂ Y₁ Y₂) in
/-- Morphisms `X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂` between binary biproducts in a preadditive category decompose as
an abelian group into `((X₁ ⟶ Y₁) × (X₁ ⟶ Y₂)) × ((X₂ ⟶ Y₁) × (X₂ ⟶ Y₂))`. -/
noncomputable def biprodHomBiprodAddEquiv :
    (X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂) ≃+ ((X₁ ⟶ Y₁) × (X₁ ⟶ Y₂)) × ((X₂ ⟶ Y₁) × (X₂ ⟶ Y₂)) :=
  (homBiprodAddEquiv X₁ X₂ (Y₁ ⊞ Y₂)).trans
    ((homToBiprodAddEquiv X₁ Y₁ Y₂).prodCongr (homToBiprodAddEquiv X₂ Y₁ Y₂))

variable (X₁ X₂ Y₁ Y₂) in
/-- Definitional unfolding of `Limits.biprodHomBiprodAddEquiv`. -/
theorem biprodHomBiprodAddEquiv_def :
    biprodHomBiprodAddEquiv X₁ X₂ Y₁ Y₂ =
      (homBiprodAddEquiv X₁ X₂ (Y₁ ⊞ Y₂)).trans
        ((homToBiprodAddEquiv X₁ Y₁ Y₂).prodCongr (homToBiprodAddEquiv X₂ Y₁ Y₂)) := rfl

/-- The `(1, 1)` block entry of `biprodHomBiprodAddEquiv X₁ X₂ Y₁ Y₂ f`. -/
@[simp, grind =]
theorem biprodHomBiprodAddEquiv_apply_fst_fst (f : X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂) :
    (biprodHomBiprodAddEquiv X₁ X₂ Y₁ Y₂ f).1.1 = biprod.inl ≫ f ≫ biprod.fst :=
  Category.assoc _ _ _

/-- The `(1, 2)` block entry of `biprodHomBiprodAddEquiv X₁ X₂ Y₁ Y₂ f`. -/
@[simp, grind =]
theorem biprodHomBiprodAddEquiv_apply_fst_snd (f : X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂) :
    (biprodHomBiprodAddEquiv X₁ X₂ Y₁ Y₂ f).1.2 = biprod.inl ≫ f ≫ biprod.snd :=
  Category.assoc _ _ _

/-- The `(2, 1)` block entry of `biprodHomBiprodAddEquiv X₁ X₂ Y₁ Y₂ f`. -/
@[simp, grind =]
theorem biprodHomBiprodAddEquiv_apply_snd_fst (f : X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂) :
    (biprodHomBiprodAddEquiv X₁ X₂ Y₁ Y₂ f).2.1 = biprod.inr ≫ f ≫ biprod.fst :=
  Category.assoc _ _ _

/-- The `(2, 2)` block entry of `biprodHomBiprodAddEquiv X₁ X₂ Y₁ Y₂ f`. -/
@[simp, grind =]
theorem biprodHomBiprodAddEquiv_apply_snd_snd (f : X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂) :
    (biprodHomBiprodAddEquiv X₁ X₂ Y₁ Y₂ f).2.2 = biprod.inr ≫ f ≫ biprod.snd :=
  Category.assoc _ _ _

/-- Inverse evaluation of `biprodHomBiprodAddEquiv` assembles a `2 × 2` block via `biprod.desc`
and `biprod.lift`. -/
@[simp, grind =]
theorem biprodHomBiprodAddEquiv_symm_apply
    (g : ((X₁ ⟶ Y₁) × (X₁ ⟶ Y₂)) × ((X₂ ⟶ Y₁) × (X₂ ⟶ Y₂))) :
    (biprodHomBiprodAddEquiv X₁ X₂ Y₁ Y₂).symm g =
      biprod.desc (biprod.lift g.1.1 g.1.2) (biprod.lift g.2.1 g.2.2) := rfl

end BlockBiprod

/-- When `C` admits all binary biproducts, `(Limits.biprodHomBiprodAddEquiv ...).symm` agrees with
Mathlib's matrix constructor `Biprod.ofComponents`. -/
theorem biprodHomBiprodAddEquiv_symm_eq_ofComponents [HasBinaryBiproducts C] (X₁ X₂ Y₁ Y₂ : C)
    (g : ((X₁ ⟶ Y₁) × (X₁ ⟶ Y₂)) × ((X₂ ⟶ Y₁) × (X₂ ⟶ Y₂))) :
    (biprodHomBiprodAddEquiv X₁ X₂ Y₁ Y₂).symm g =
      Biprod.ofComponents g.1.1 g.1.2 g.2.1 g.2.2 := by ext <;> simp

/-- `Limits.biprodHomBiprodAddEquiv` extracts the four block entries of `Biprod.ofComponents`. -/
theorem biprodHomBiprodAddEquiv_ofComponents [HasBinaryBiproducts C] {X₁ X₂ Y₁ Y₂ : C}
    (f₁₁ : X₁ ⟶ Y₁) (f₁₂ : X₁ ⟶ Y₂) (f₂₁ : X₂ ⟶ Y₁) (f₂₂ : X₂ ⟶ Y₂) :
    biprodHomBiprodAddEquiv X₁ X₂ Y₁ Y₂ (Biprod.ofComponents f₁₁ f₁₂ f₂₁ f₂₂) =
      ((f₁₁, f₁₂), (f₂₁, f₂₂)) := by
  rw [← biprodHomBiprodAddEquiv_symm_eq_ofComponents X₁ X₂ Y₁ Y₂ ((f₁₁, f₁₂), (f₂₁, f₂₂)),
    AddEquiv.apply_symm_apply]

section HomFromBiproduct

variable {J : Type w} (X : J → C) (Y : C) [HasBiproduct X]

/-- Morphisms out of an indexed biproduct `⨁ X` in a preadditive category are canonically
isomorphic as an abelian group to `∀ j, X j ⟶ Y` via `biproduct.ι` and `biproduct.desc`. -/
noncomputable def homBiproductAddEquiv : (⨁ X ⟶ Y) ≃+ (∀ j, X j ⟶ Y) where
  toFun f j := biproduct.ι X j ≫ f
  invFun f := biproduct.desc f
  left_inv f := biproduct.hom_ext' _ _ fun j ↦ by simp
  right_inv f := funext fun j ↦ by simp
  map_add' f g := by ext j; simp

/-- Definitional unfolding of `Limits.homBiproductAddEquiv`. -/
theorem homBiproductAddEquiv_def :
    homBiproductAddEquiv X Y =
      { toFun := fun f j ↦ biproduct.ι X j ≫ f, invFun := fun f ↦ biproduct.desc f,
        left_inv := fun f ↦ biproduct.hom_ext' _ _ fun j ↦ by simp,
        right_inv := fun f ↦ funext fun j ↦ by simp, map_add' := fun f g ↦ by ext j; simp } := rfl

/-- Component `j` of `homBiproductAddEquiv X Y f` is `biproduct.ι X j ≫ f`. -/
@[simp, grind =]
theorem homBiproductAddEquiv_apply (f : ⨁ X ⟶ Y) (j : J) :
    homBiproductAddEquiv X Y f j = biproduct.ι X j ≫ f := rfl

/-- Inverse evaluation of `homBiproductAddEquiv X Y` applies `biproduct.desc`. -/
@[simp, grind =]
theorem homBiproductAddEquiv_symm_apply (f : ∀ j, X j ⟶ Y) :
    (homBiproductAddEquiv X Y).symm f = biproduct.desc f := rfl

/-- For a finite index type `J`, `(Limits.homBiproductAddEquiv X Y).symm` expands as the finite sum
`∑ j : J, biproduct.π X j ≫ f j`. -/
theorem homBiproductAddEquiv_symm_apply_eq_sum [Fintype J] (f : ∀ j, X j ⟶ Y) :
    (homBiproductAddEquiv X Y).symm f = ∑ j : J, biproduct.π X j ≫ f j := by
  rw [homBiproductAddEquiv_symm_apply, biproduct.desc_eq]

end HomFromBiproduct

section HomToBiproduct

variable {J : Type w} (Y : C) (X : J → C) [HasBiproduct X]

/-- Morphisms into an indexed biproduct `⨁ X` in a preadditive category are canonically isomorphic
as an abelian group to `∀ j, Y ⟶ X j` via `biproduct.π` and `biproduct.lift`. -/
noncomputable def homToBiproductAddEquiv : (Y ⟶ ⨁ X) ≃+ (∀ j, Y ⟶ X j) where
  toFun f j := f ≫ biproduct.π X j
  invFun f := biproduct.lift f
  left_inv f := biproduct.hom_ext _ _ fun j ↦ by simp
  right_inv f := funext fun j ↦ by simp
  map_add' f g := by ext j; simp

/-- Definitional unfolding of `Limits.homToBiproductAddEquiv`. -/
theorem homToBiproductAddEquiv_def :
    homToBiproductAddEquiv Y X =
      { toFun := fun f j ↦ f ≫ biproduct.π X j, invFun := fun f ↦ biproduct.lift f,
        left_inv := fun f ↦ biproduct.hom_ext _ _ fun j ↦ by simp,
        right_inv := fun f ↦ funext fun j ↦ by simp, map_add' := fun f g ↦ by ext j; simp } := rfl

/-- Component `j` of `homToBiproductAddEquiv Y X f` is `f ≫ biproduct.π X j`. -/
@[simp, grind =]
theorem homToBiproductAddEquiv_apply (f : Y ⟶ ⨁ X) (j : J) :
    homToBiproductAddEquiv Y X f j = f ≫ biproduct.π X j := rfl

/-- Inverse evaluation of `homToBiproductAddEquiv Y X` applies `biproduct.lift`. -/
@[simp, grind =]
theorem homToBiproductAddEquiv_symm_apply (f : ∀ j, Y ⟶ X j) :
    (homToBiproductAddEquiv Y X).symm f = biproduct.lift f := rfl

/-- For a finite index type `J`, `(Limits.homToBiproductAddEquiv Y X).symm` expands as the finite
sum `∑ j : J, f j ≫ biproduct.ι X j`. -/
theorem homToBiproductAddEquiv_symm_apply_eq_sum [Fintype J] (f : ∀ j, Y ⟶ X j) :
    (homToBiproductAddEquiv Y X).symm f = ∑ j : J, f j ≫ biproduct.ι X j := by
  rw [homToBiproductAddEquiv_symm_apply, biproduct.lift_eq]

end HomToBiproduct

end BinaryBiprodHom

end Limits

end CategoryTheory
