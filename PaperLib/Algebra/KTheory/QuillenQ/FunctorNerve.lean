module

public import PaperLib.Algebra.KTheory.QuillenQ.Core
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.CategoryTheory.Exact.Equivalence
public import TauCeti.CategoryTheory.Exact.Product

/-!
# Functoriality of the `Q`-Construction, Simplicial Nerves, and Product Equivalences

Following Quillen (1973, §1–2), Srinivas (1996, Ch. 2), and Weibel (2013, Ch. IV, §6), this module
develops covariant functoriality, natural transformations, simplicial nerve maps, fundamental group
homomorphisms, and finite-product equivalences for Quillen's `Q`-category `QuillenQ E`:

* **Roof-exact and conflation-exact functoriality**: `IsRoofExact` captures functors preserving
  inflations, deflations, and pullbacks along deflations (satisfied by every conflation-exact
  additive functor via `isRoofExact_of_isConflationExact` as well as non-additive direct-sum shifts
  `biprodConstRight F A` via `isRoofExact_biprodConstRight`). This yields `mapRoof`, `mapRoofIso`,
  `mapRoofCompIso`, and `quillenQMap` with identity and composition laws (`quillenQMap_id`,
  `quillenQMap_comp`), natural-isomorphism invariance (`quillenQMapNatIso`), and exact categorical
  equivalences (`quillenQEquivalence`, `quillenQEquivalenceOfTransport`).
* **Cartesian natural transformations**: `IsCartesianInflationNatTrans` and
  `IsCartesianDeflationNatTrans` lift natural transformations on `C` to `QuillenQ E`
  (`quillenQInflationNatTrans`, `quillenQDeflationNatTrans`, and their roof-exact generalizations),
  instantiated unconditionally on natural isomorphisms (`isCartesianInflationNatTrans_of_iso`,
  `isCartesianDeflationNatTrans_of_iso`) and direct-summand inclusions and projections
  (`isCartesianInflationNatTrans_biprodInl`, `isCartesianDeflationNatTrans_biprodFst`), with
  concrete `[Nontrivial]` realizations on `ModuleCat ℤ`.
* **Simplicial nerve and fundamental group functoriality**: `quillenQNerveMap` (`BQ(F)`) with
  `quillenQNerveMap_id` and `quillenQNerveMap_comp`, explicit equivalences characterizing
  `0`-, `1`-, and `2`-simplices (`quillenQNerveZeroEquiv`, `quillenQNerveOneEquiv`,
  `quillenQNerveTwoEquiv`) and face/degeneracy maps, and fundamental group functoriality
  `quillenQPi1Map : QuillenQ.Pi1 E →* QuillenQ.Pi1 E'` conjugating along `F.mapZeroObject` with
  `quillenQPi1Map_id` and `quillenQPi1Map_comp`.
* **Product equivalence**: `quillenQProdEquivalence : QuillenQ (E₁.prod E₂) ≌ QuillenQ E₁ ×
  QuillenQ E₂` for componentwise exact structures on product categories.

## Main declarations

* `Algebra.KTheory.FunctorNerve.IsRoofExact`, `Algebra.KTheory.FunctorNerve.biprodConstRight`,
  `Algebra.KTheory.FunctorNerve.mapRoof`, `Algebra.KTheory.FunctorNerve.mapRoofCompIso`,
  `Algebra.KTheory.FunctorNerve.quillenQMap`: roof-exact and conflation-exact functoriality on
  `QuillenQ`.
* `Algebra.KTheory.FunctorNerve.inflationHom_iso_hom_eq_deflationHom_iso_inv`,
  `Algebra.KTheory.FunctorNerve.quillenQMapNatIso`,
  `Algebra.KTheory.FunctorNerve.quillenQEquivalence`,
  `Algebra.KTheory.FunctorNerve.quillenQEquivalenceOfTransport`: isomorphism duality `(φ)_! =
  (φ⁻¹)^!`, natural-isomorphism invariance, and induced equivalences on `QuillenQ`.
* `Algebra.KTheory.FunctorNerve.IsCartesianInflationNatTrans`,
  `Algebra.KTheory.FunctorNerve.IsCartesianDeflationNatTrans`,
  `Algebra.KTheory.FunctorNerve.quillenQInflationNatTrans`,
  `Algebra.KTheory.FunctorNerve.quillenQDeflationNatTrans`,
  `Algebra.KTheory.FunctorNerve.quillenQBiprodInlNatTrans`,
  `Algebra.KTheory.FunctorNerve.quillenQBiprodFstNatTrans`: Quillen's cartesian natural
  transformation criteria and biproduct shift transformations.
* `Algebra.KTheory.FunctorNerve.quillenQNerveMap`,
  `Algebra.KTheory.FunctorNerve.quillenQNerveZeroEquiv`,
  `Algebra.KTheory.FunctorNerve.quillenQNerveOneEquiv`,
  `Algebra.KTheory.FunctorNerve.quillenQNerveTwoEquiv`,
  `Algebra.KTheory.FunctorNerve.quillenQPi1Map`: simplicial nerve maps, low-dimensional simplex
  identifications, and induced fundamental group homomorphisms.
* `Algebra.KTheory.FunctorNerve.prodRoof`, `Algebra.KTheory.FunctorNerve.quillenQProdFunctor`,
  `Algebra.KTheory.FunctorNerve.quillenQProdInverse`,
  `Algebra.KTheory.FunctorNerve.quillenQProdEquivalence`: product equivalence for `QuillenQ`.
-/

public section

noncomputable section

namespace PaperLib.Algebra.KTheory.FunctorNerve

open CategoryTheory CategoryTheory.Limits ZeroObject Algebra.KTheory
open scoped Simplicial

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### Roof-exact functors and covariant functoriality on `QuillenQ` -/

section Functoriality

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
variable {K : Type u₃} [Category.{v₃} K] [Preadditive K] [HasZeroObject K] [HasBinaryBiproducts K]

/-- A functor `F : C ⥤ D` (not necessarily additive) is **roof-exact** from `E` to `E'` if it
preserves inflations, deflations, and pullback squares along deflations (Quillen 1973, §1). -/
structure IsRoofExact (E : TauCeti.ExactStructure C) (E' : TauCeti.ExactStructure D)
    (F : C ⥤ D) : Prop where
  /-- Image of an `E`-inflation under `F` is an `E'`-inflation. -/
  map_isInflation : ∀ {X Y : C} {i : X ⟶ Y}, E.IsInflation i → E'.IsInflation (F.map i)
  /-- Image of an `E`-deflation under `F` is an `E'`-deflation. -/
  map_isDeflation : ∀ {Y Z : C} {p : Y ⟶ Z}, E.IsDeflation p → E'.IsDeflation (F.map p)
  /-- Image under `F` of any pullback square along an `E`-deflation is a pullback square. -/
  map_isPullback : ∀ {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z},
    E.IsDeflation h → IsPullback f g h i →
      IsPullback (F.map f) (F.map g) (F.map h) (F.map i)

/-- The identity functor on `(C, E)` is roof-exact. -/
theorem IsRoofExact.id (E : TauCeti.ExactStructure C) : IsRoofExact E E (𝟭 C) where
  map_isInflation hi := hi
  map_isDeflation hp := hp
  map_isPullback _ sq := sq

/-- Roof-exact functors are closed under composition. -/
theorem IsRoofExact.comp {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {E'' : TauCeti.ExactStructure K} {F : C ⥤ D} {G : D ⥤ K}
    (hF : IsRoofExact E E' F) (hG : IsRoofExact E' E'' G) :
    IsRoofExact E E'' (F ⋙ G) where
  map_isInflation hi := hG.map_isInflation (hF.map_isInflation hi)
  map_isDeflation hp := hG.map_isDeflation (hF.map_isDeflation hp)
  map_isPullback hh sq :=
    hG.map_isPullback (hF.map_isDeflation hh) (hF.map_isPullback hh sq)

/-- Every conflation-exact additive functor `F : C ⥤ D` is roof-exact. -/
theorem isRoofExact_of_isConflationExact {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} [F.Additive]
    (hF : E.IsConflationExact E' F) : IsRoofExact E E' F where
  map_isInflation hi := hF.map_isInflation hi
  map_isDeflation hp := hF.map_isDeflation hp
  map_isPullback hh sq := hF.map_isPullback hh sq

/-- Image of a Quillen roof `R : QuillenRoof E X Y` under a roof-exact functor `F`. -/
@[expose, simps]
def mapRoofOfRoofExact {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} (hF : IsRoofExact E E' F) {X Y : C} (R : QuillenRoof E X Y) :
    QuillenRoof E' (F.obj X) (F.obj Y) where
  mid := F.obj R.mid
  defl := F.map R.defl
  infl := F.map R.infl
  isDeflation_defl := hF.map_isDeflation R.isDeflation_defl
  isInflation_infl := hF.map_isInflation R.isInflation_infl

/-- Image of a Quillen roof `R : QuillenRoof E X Y` under a conflation-exact additive functor
`F`. -/
@[expose, simps!]
def mapRoof {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) {X Y : C}
    (R : QuillenRoof E X Y) : QuillenRoof E' (F.obj X) (F.obj Y) :=
  mapRoofOfRoofExact (isRoofExact_of_isConflationExact hF) R

/-- A roof-exact functor preserves isomorphisms of Quillen roofs. -/
@[expose, simps]
def mapRoofIsoOfRoofExact {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} (hF : IsRoofExact E E' F) {X Y : C} {R₁ R₂ : QuillenRoof E X Y}
    (e : QuillenRoof.Iso R₁ R₂) :
    QuillenRoof.Iso (mapRoofOfRoofExact hF R₁) (mapRoofOfRoofExact hF R₂) where
  iso := F.mapIso e.iso
  defl_comm := by
    dsimp [mapRoofOfRoofExact]
    rw [← F.map_comp, e.defl_comm]
  infl_comm := by
    dsimp [mapRoofOfRoofExact]
    rw [← F.map_comp, e.infl_comm]

/-- A conflation-exact additive functor preserves isomorphisms of Quillen roofs. -/
@[expose, simps!]
def mapRoofIso {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) {X Y : C}
    {R₁ R₂ : QuillenRoof E X Y} (e : QuillenRoof.Iso R₁ R₂) :
    QuillenRoof.Iso (mapRoof hF R₁) (mapRoof hF R₂) :=
  mapRoofIsoOfRoofExact (isRoofExact_of_isConflationExact hF) e

/-- Canonical roof isomorphism identifying the image of the identity roof under a roof-exact
functor `F` with `QuillenRoof.id E' (F.obj X)`. -/
def mapRoofIdIsoOfRoofExact {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} (hF : IsRoofExact E E' F) (X : C) :
    QuillenRoof.Iso (mapRoofOfRoofExact hF (QuillenRoof.id E X))
      (QuillenRoof.id E' (F.obj X)) where
  iso := CategoryTheory.Iso.refl (F.obj X)
  defl_comm := by
    change 𝟙 (F.obj X) ≫ 𝟙 (F.obj X) = F.map (𝟙 X)
    rw [Category.id_comp, F.map_id]
  infl_comm := by
    change 𝟙 (F.obj X) ≫ 𝟙 (F.obj X) = F.map (𝟙 X)
    rw [Category.id_comp, F.map_id]

/-- Canonical roof isomorphism witnessing preservation of pullback composition under a roof-exact
functor `F`. -/
def mapRoofCompIsoOfRoofExact {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} (hF : IsRoofExact E E' F) {X Y Z : C}
    (R₁ : QuillenRoof E X Y) (R₂ : QuillenRoof E Y Z) :
    QuillenRoof.Iso (mapRoofOfRoofExact hF (QuillenRoof.comp R₁ R₂))
      (QuillenRoof.comp (mapRoofOfRoofExact hF R₁) (mapRoofOfRoofExact hF R₂)) := by
  let _ : HasPullback R₂.defl R₁.infl :=
    E.hasPullbacks_deflations.hasPullback R₁.infl R₂.isDeflation_defl
  have sq : IsPullback (pullback.fst R₂.defl R₁.infl) (pullback.snd R₂.defl R₁.infl)
      R₂.defl R₁.infl :=
    IsPullback.of_hasPullback R₂.defl R₁.infl
  have sqF : IsPullback (F.map (pullback.fst R₂.defl R₁.infl))
      (F.map (pullback.snd R₂.defl R₁.infl))
      (mapRoofOfRoofExact hF R₂).defl (mapRoofOfRoofExact hF R₁).infl :=
    hF.map_isPullback R₂.isDeflation_defl sq
  let e₁ := mapRoofIsoOfRoofExact hF (QuillenRoof.compIsoOfPullback R₁ R₂ sq)
  let e₂ : QuillenRoof.Iso (mapRoofOfRoofExact hF (QuillenRoof.compOfPullback R₁ R₂ sq))
      (QuillenRoof.compOfPullback (mapRoofOfRoofExact hF R₁) (mapRoofOfRoofExact hF R₂) sqF) :=
    { iso := CategoryTheory.Iso.refl (F.obj (pullback R₂.defl R₁.infl))
      defl_comm := by
        change 𝟙 (F.obj (pullback R₂.defl R₁.infl)) ≫
            (F.map (pullback.snd R₂.defl R₁.infl) ≫ F.map R₁.defl) =
          F.map (pullback.snd R₂.defl R₁.infl ≫ R₁.defl)
        rw [Category.id_comp, F.map_comp]
      infl_comm := by
        change 𝟙 (F.obj (pullback R₂.defl R₁.infl)) ≫
            (F.map (pullback.fst R₂.defl R₁.infl) ≫ F.map R₂.infl) =
          F.map (pullback.fst R₂.defl R₁.infl ≫ R₂.infl)
        rw [Category.id_comp, F.map_comp] }
  let e₃ := (QuillenRoof.compIsoOfPullback
    (mapRoofOfRoofExact hF R₁) (mapRoofOfRoofExact hF R₂) sqF).symm
  exact (e₁.trans e₂).trans e₃

/-- Canonical roof isomorphism witnessing preservation of pullback composition under a
conflation-exact additive functor `F`. -/
def mapRoofCompIso {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) {X Y Z : C}
    (R₁ : QuillenRoof E X Y) (R₂ : QuillenRoof E Y Z) :
    QuillenRoof.Iso (mapRoof hF (QuillenRoof.comp R₁ R₂))
      (QuillenRoof.comp (mapRoof hF R₁) (mapRoof hF R₂)) :=
  mapRoofCompIsoOfRoofExact (isRoofExact_of_isConflationExact hF) R₁ R₂

/-- Functor `QuillenQ E ⥤ QuillenQ E'` induced by a roof-exact functor `F : C ⥤ D`. -/
@[expose]
def quillenQMapOfRoofExact {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} (hF : IsRoofExact E E' F) : QuillenQ E ⥤ QuillenQ E' where
  obj X := QuillenQ.mkObj E' (F.obj X.obj)
  map {X Y} f :=
    Quotient.liftOn f (fun R ↦ QuillenQ.homMk (mapRoofOfRoofExact hF R))
      (fun R₁ R₂ ⟨e⟩ ↦ (QuillenQ.homMk_eq_homMk_iff _ _).mpr ⟨mapRoofIsoOfRoofExact hF e⟩)
  map_id X := by
    change Quotient.liftOn (QuillenQ.homMk (QuillenRoof.id E X.obj)) _ _ =
      QuillenQ.homMk (QuillenRoof.id E' (F.obj X.obj))
    exact (QuillenQ.homMk_eq_homMk_iff _ _).mpr ⟨mapRoofIdIsoOfRoofExact hF X.obj⟩
  map_comp {X Y Z} f g := by
    refine Quotient.inductionOn₂ f g fun R₁ R₂ ↦ ?_
    change Quotient.liftOn (QuillenQ.homMk R₁ ≫ QuillenQ.homMk R₂) _ _ =
      QuillenQ.homMk (mapRoofOfRoofExact hF R₁) ≫ QuillenQ.homMk (mapRoofOfRoofExact hF R₂)
    rw [QuillenQ.homMk_comp_homMk, QuillenQ.homMk_comp_homMk]
    change QuillenQ.homMk (mapRoofOfRoofExact hF (QuillenRoof.comp R₁ R₂)) =
      QuillenQ.homMk (QuillenRoof.comp (mapRoofOfRoofExact hF R₁) (mapRoofOfRoofExact hF R₂))
    rw [QuillenQ.homMk_eq_homMk_iff]
    exact ⟨mapRoofCompIsoOfRoofExact hF R₁ R₂⟩

/-- **Covariant Quillen `Q`-functor** `quillenQMap hF : QuillenQ E ⥤ QuillenQ E'` induced by a
conflation-exact additive functor `F : C ⥤ D`. -/
@[expose]
def quillenQMap {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) :
    QuillenQ E ⥤ QuillenQ E' :=
  quillenQMapOfRoofExact (isRoofExact_of_isConflationExact hF)

@[simp]
theorem quillenQMapOfRoofExact_obj {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} (hF : IsRoofExact E E' F) (X : C) :
    (quillenQMapOfRoofExact hF).obj (QuillenQ.mkObj E X) = QuillenQ.mkObj E' (F.obj X) := by
  rfl

@[simp]
theorem quillenQMapOfRoofExact_homMk {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} (hF : IsRoofExact E E' F) {X Y : C} (R : QuillenRoof E X Y) :
    (quillenQMapOfRoofExact hF).map (QuillenQ.homMk R) =
      QuillenQ.homMk (mapRoofOfRoofExact hF R) := by
  rfl

@[simp]
theorem quillenQMapOfRoofExact_inflationHom {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} (hF : IsRoofExact E E' F)
    {X Y : C} (i : X ⟶ Y) (hi : E.IsInflation i) :
    (quillenQMapOfRoofExact hF).map (QuillenQ.inflationHom i hi) =
      QuillenQ.inflationHom (F.map i) (hF.map_isInflation hi) :=
  (QuillenQ.homMk_eq_homMk_iff
    (mapRoofOfRoofExact hF (QuillenRoof.ofInflation i hi))
    (QuillenRoof.ofInflation (F.map i) (hF.map_isInflation hi))).mpr
    ⟨{ iso := CategoryTheory.Iso.refl (F.obj X)
       defl_comm := by
         change 𝟙 (F.obj X) ≫ 𝟙 (F.obj X) = F.map (𝟙 X)
         rw [Category.id_comp, F.map_id]
       infl_comm := by
         change 𝟙 (F.obj X) ≫ F.map i = F.map i
         rw [Category.id_comp] }⟩

@[simp]
theorem quillenQMapOfRoofExact_deflationHom {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} (hF : IsRoofExact E E' F)
    {X Y : C} (p : Y ⟶ X) (hp : E.IsDeflation p) :
    (quillenQMapOfRoofExact hF).map (QuillenQ.deflationHom p hp) =
      QuillenQ.deflationHom (F.map p) (hF.map_isDeflation hp) :=
  (QuillenQ.homMk_eq_homMk_iff
    (mapRoofOfRoofExact hF (QuillenRoof.ofDeflation p hp))
    (QuillenRoof.ofDeflation (F.map p) (hF.map_isDeflation hp))).mpr
    ⟨{ iso := CategoryTheory.Iso.refl (F.obj Y)
       defl_comm := by
         change 𝟙 (F.obj Y) ≫ F.map p = F.map p
         rw [Category.id_comp]
       infl_comm := by
         change 𝟙 (F.obj Y) ≫ 𝟙 (F.obj Y) = F.map (𝟙 Y)
         rw [Category.id_comp, F.map_id] }⟩

/-- Object action of `quillenQMap hF` on `QuillenQ.mkObj E X`. -/
@[simp]
theorem quillenQMap_obj {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) (X : C) :
    (quillenQMap hF).obj (QuillenQ.mkObj E X) = QuillenQ.mkObj E' (F.obj X) := by
  rfl

/-- Morphism action of `quillenQMap hF` on a roof representative `QuillenQ.homMk R`. -/
@[simp]
theorem quillenQMap_homMk {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) {X Y : C}
    (R : QuillenRoof E X Y) :
    (quillenQMap hF).map (QuillenQ.homMk R) = QuillenQ.homMk (mapRoof hF R) := by
  rfl

/-- `quillenQMap hF` commutes with covariant inflation embeddings `i_!`. -/
@[simp]
theorem quillenQMap_inflationHom {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {X Y : C} (i : X ⟶ Y) (hi : E.IsInflation i) :
    (quillenQMap hF).map (QuillenQ.inflationHom i hi) =
      QuillenQ.inflationHom (F.map i) (hF.map_isInflation hi) :=
  quillenQMapOfRoofExact_inflationHom (isRoofExact_of_isConflationExact hF) i hi

/-- `quillenQMap hF` commutes with contravariant deflation embeddings `p^!`. -/
@[simp]
theorem quillenQMap_deflationHom {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {X Y : C} (p : Y ⟶ X) (hp : E.IsDeflation p) :
    (quillenQMap hF).map (QuillenQ.deflationHom p hp) =
      QuillenQ.deflationHom (F.map p) (hF.map_isDeflation hp) :=
  quillenQMapOfRoofExact_deflationHom (isRoofExact_of_isConflationExact hF) p hp

@[simp]
theorem quillenQMapOfRoofExact_id (E : TauCeti.ExactStructure C) :
    quillenQMapOfRoofExact (IsRoofExact.id E) = 𝟭 (QuillenQ E) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
  refine Quotient.inductionOn f fun R ↦ ?_
  change QuillenQ.homMk (mapRoofOfRoofExact (IsRoofExact.id E) R) =
    𝟙 (QuillenQ.mkObj E X.obj) ≫ QuillenQ.homMk R ≫ 𝟙 (QuillenQ.mkObj E Y.obj)
  rw [Category.id_comp, Category.comp_id, QuillenQ.homMk_eq_homMk_iff]
  exact ⟨QuillenRoof.Iso.refl R⟩

theorem quillenQMapOfRoofExact_comp {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {E'' : TauCeti.ExactStructure K} {F : C ⥤ D} {G : D ⥤ K}
    (hF : IsRoofExact E E' F) (hG : IsRoofExact E' E'' G) :
    quillenQMapOfRoofExact (hF.comp hG) =
      quillenQMapOfRoofExact hF ⋙ quillenQMapOfRoofExact hG := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
  refine Quotient.inductionOn f fun R ↦ ?_
  change QuillenQ.homMk (mapRoofOfRoofExact (hF.comp hG) R) =
    𝟙 (QuillenQ.mkObj E'' (G.obj (F.obj X.obj))) ≫
      QuillenQ.homMk (mapRoofOfRoofExact hG (mapRoofOfRoofExact hF R)) ≫
        𝟙 (QuillenQ.mkObj E'' (G.obj (F.obj Y.obj)))
  rw [Category.id_comp, Category.comp_id, QuillenQ.homMk_eq_homMk_iff]
  exact ⟨QuillenRoof.Iso.refl _⟩

/-- The identity conflation-exact functor induces the identity functor on `QuillenQ E`. -/
@[simp]
theorem quillenQMap_id (E : TauCeti.ExactStructure C) :
    quillenQMap (TauCeti.ExactStructure.IsConflationExact.id (E := E)) = 𝟭 (QuillenQ E) :=
  quillenQMapOfRoofExact_id E

/-- Composition of conflation-exact additive functors maps to composition on `QuillenQ`. -/
theorem quillenQMap_comp {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {E'' : TauCeti.ExactStructure K} {F : C ⥤ D} {G : D ⥤ K} [F.Additive] [G.Additive]
    (hF : E.IsConflationExact E' F) (hG : E'.IsConflationExact E'' G) :
    quillenQMap (hF.comp hG) = quillenQMap hF ⋙ quillenQMap hG :=
  quillenQMapOfRoofExact_comp
    (isRoofExact_of_isConflationExact hF) (isRoofExact_of_isConflationExact hG)

/-! ### Isomorphisms in `QuillenQ`, natural-isomorphism invariance, and exact equivalences -/

/-- For any isomorphism `e : X ≅ Y` in `(C, E)`, its covariant inflation morphism `(e.hom)_!`
equals the contravariant deflation morphism `(e.inv)^!` in `QuillenQ E`. -/
theorem inflationHom_iso_hom_eq_deflationHom_iso_inv {E : TauCeti.ExactStructure C}
    {X Y : C} (e : X ≅ Y) :
    QuillenQ.inflationHom e.hom (E.inflations.of_isIso e.hom) =
      QuillenQ.deflationHom e.inv (E.deflations.of_isIso e.inv) := by
  change QuillenQ.homMk (QuillenRoof.ofInflation e.hom (E.inflations.of_isIso e.hom)) =
    QuillenQ.homMk (QuillenRoof.ofDeflation e.inv (E.deflations.of_isIso e.inv))
  rw [QuillenQ.homMk_eq_homMk_iff]
  exact ⟨{ iso := e, defl_comm := e.hom_inv_id, infl_comm := Category.comp_id e.hom }⟩

/-- Canonical isomorphism `mkObj E X ≅ mkObj E Y` in `QuillenQ E` induced by an isomorphism
`e : X ≅ Y` in `C`. -/
@[expose, simps]
def isoOfIso (E : TauCeti.ExactStructure C) {X Y : C} (e : X ≅ Y) :
    QuillenQ.mkObj E X ≅ QuillenQ.mkObj E Y where
  hom := QuillenQ.inflationHom e.hom (E.inflations.of_isIso e.hom)
  inv := QuillenQ.inflationHom e.inv (E.inflations.of_isIso e.inv)
  hom_inv_id := by
    rw [← QuillenQ.inflationHom_comp]
    have hid : e.hom ≫ e.inv = 𝟙 X := e.hom_inv_id
    simp only [hid, QuillenQ.inflationHom_id]
  inv_hom_id := by
    rw [← QuillenQ.inflationHom_comp]
    have hid : e.inv ≫ e.hom = 𝟙 Y := e.inv_hom_id
    simp only [hid, QuillenQ.inflationHom_id]

/-- Naturality of `(e.hom.app X)_!` along any morphism in `QuillenQ E` for roof-exact functors
`F` and `G` related by a natural isomorphism `e : F ≅ G`. -/
theorem quillenQMapOfRoofExact_naturality_iso {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F G : C ⥤ D}
    (hF : IsRoofExact E E' F) (hG : IsRoofExact E E' G) (e : F ≅ G)
    {X Y : QuillenQ E} (f : X ⟶ Y) :
    (quillenQMapOfRoofExact hF).map f ≫
        QuillenQ.inflationHom (e.hom.app Y.obj) (E'.inflations.of_isIso (e.hom.app Y.obj)) =
      QuillenQ.inflationHom (e.hom.app X.obj) (E'.inflations.of_isIso (e.hom.app X.obj)) ≫
        (quillenQMapOfRoofExact hG).map f := by
  refine Quotient.inductionOn f fun R ↦ ?_
  change QuillenQ.homMk (mapRoofOfRoofExact hF R) ≫
      QuillenQ.inflationHom (e.hom.app Y.obj) (E'.inflations.of_isIso (e.hom.app Y.obj)) =
    QuillenQ.inflationHom (e.hom.app X.obj) (E'.inflations.of_isIso (e.hom.app X.obj)) ≫
      QuillenQ.homMk (mapRoofOfRoofExact hG R)
  rw [QuillenQ.homMk_eq_deflationHom_comp_inflationHom (mapRoofOfRoofExact hF R),
    QuillenQ.homMk_eq_deflationHom_comp_inflationHom (mapRoofOfRoofExact hG R)]
  dsimp [mapRoofOfRoofExact]
  have h_infl :
      QuillenQ.inflationHom (F.map R.infl) (hF.map_isInflation R.isInflation_infl) ≫
          QuillenQ.inflationHom (e.hom.app Y.obj) (E'.inflations.of_isIso (e.hom.app Y.obj)) =
        QuillenQ.inflationHom (e.hom.app R.mid) (E'.inflations.of_isIso (e.hom.app R.mid)) ≫
          QuillenQ.inflationHom (G.map R.infl) (hG.map_isInflation R.isInflation_infl) := by
    rw [← QuillenQ.inflationHom_comp, ← QuillenQ.inflationHom_comp]
    congr 1
    exact e.hom.naturality R.infl
  have h_defl :
      QuillenQ.deflationHom (F.map R.defl) (hF.map_isDeflation R.isDeflation_defl) ≫
          QuillenQ.inflationHom (e.hom.app R.mid) (E'.inflations.of_isIso (e.hom.app R.mid)) =
        QuillenQ.inflationHom (e.hom.app X.obj) (E'.inflations.of_isIso (e.hom.app X.obj)) ≫
          QuillenQ.deflationHom (G.map R.defl) (hG.map_isDeflation R.isDeflation_defl) := by
    have h₁ :
        QuillenQ.inflationHom (e.hom.app R.mid) (E'.inflations.of_isIso (e.hom.app R.mid)) =
          QuillenQ.deflationHom (e.inv.app R.mid) (E'.deflations.of_isIso (e.inv.app R.mid)) :=
      inflationHom_iso_hom_eq_deflationHom_iso_inv (e.app R.mid)
    have h₂ :
        QuillenQ.inflationHom (e.hom.app X.obj) (E'.inflations.of_isIso (e.hom.app X.obj)) =
          QuillenQ.deflationHom (e.inv.app X.obj) (E'.deflations.of_isIso (e.inv.app X.obj)) :=
      inflationHom_iso_hom_eq_deflationHom_iso_inv (e.app X.obj)
    rw [h₁, h₂, ← QuillenQ.deflationHom_comp, ← QuillenQ.deflationHom_comp]
    congr 1
    exact (e.inv.naturality R.defl).symm
  rw [Category.assoc, h_infl, ← Category.assoc, h_defl, Category.assoc]

/-- A natural isomorphism `e : F ≅ G` between conflation-exact additive functors induces a natural
isomorphism `quillenQMap hF ≅ quillenQMap hG` with components `(e.hom.app X)_!`. -/
@[expose, simps!]
def quillenQMapNatIso {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F G : C ⥤ D} [F.Additive] [G.Additive]
    (hF : E.IsConflationExact E' F) (hG : E.IsConflationExact E' G) (e : F ≅ G) :
    quillenQMap hF ≅ quillenQMap hG :=
  NatIso.ofComponents
    (fun X ↦ isoOfIso E' (e.app X.obj))
    (fun f ↦ quillenQMapOfRoofExact_naturality_iso
      (isRoofExact_of_isConflationExact hF) (isRoofExact_of_isConflationExact hG) e f)

/-- **Exact equivalence invariance of `QuillenQ`**: any additive categorical equivalence `e : C ≌ D`
whose forward and inverse functors are conflation-exact induces a categorical equivalence
`QuillenQ E ≌ QuillenQ E'`. -/
@[expose, simps]
def quillenQEquivalence {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    (e : C ≌ D) [e.functor.Additive]
    (hF : E.IsConflationExact E' e.functor) (hG : E'.IsConflationExact E e.inverse) :
    QuillenQ E ≌ QuillenQ E' where
  functor := quillenQMap hF
  inverse := quillenQMap hG
  unitIso :=
    NatIso.ofComponents
      (fun X ↦ isoOfIso E (e.unitIso.app X.obj))
      (fun f ↦ by
        refine Quotient.inductionOn f fun R ↦ ?_
        exact quillenQMapOfRoofExact_naturality_iso
          (IsRoofExact.id E)
          ((isRoofExact_of_isConflationExact hF).comp (isRoofExact_of_isConflationExact hG))
          e.unitIso (Quotient.mk _ R))
  counitIso :=
    NatIso.ofComponents
      (fun Y ↦ isoOfIso E' (e.counitIso.app Y.obj))
      (fun f ↦ by
        refine Quotient.inductionOn f fun R ↦ ?_
        exact quillenQMapOfRoofExact_naturality_iso
          ((isRoofExact_of_isConflationExact hG).comp (isRoofExact_of_isConflationExact hF))
          (IsRoofExact.id E')
          e.counitIso (Quotient.mk _ R))
  functor_unitIso_comp X := by
    let uX : X.obj ⟶ e.inverse.obj (e.functor.obj X.obj) := e.unitIso.hom.app X.obj
    let cFX : e.functor.obj (e.inverse.obj (e.functor.obj X.obj)) ⟶ e.functor.obj X.obj :=
      e.counitIso.hom.app (e.functor.obj X.obj)
    have _ : IsIso uX := inferInstanceAs (IsIso (e.unitIso.hom.app X.obj))
    have _ : IsIso cFX := inferInstanceAs (IsIso (e.counitIso.hom.app (e.functor.obj X.obj)))
    have hmap :
        QuillenQ.homMk
            (mapRoof hF (QuillenRoof.ofInflation uX (E.inflations.of_isIso uX))) =
          QuillenQ.inflationHom (e.functor.map uX)
            (hF.map_isInflation (E.inflations.of_isIso uX)) :=
      quillenQMap_inflationHom hF uX (E.inflations.of_isIso uX)
    change QuillenQ.homMk
          (mapRoof hF (QuillenRoof.ofInflation uX (E.inflations.of_isIso uX))) ≫
        QuillenQ.inflationHom cFX (E'.inflations.of_isIso cFX) =
      𝟙 (QuillenQ.mkObj E' (e.functor.obj X.obj))
    rw [hmap, ← QuillenQ.inflationHom_comp]
    have htri : e.functor.map uX ≫ cFX = 𝟙 (e.functor.obj X.obj) :=
      e.functor_unitIso_comp X.obj
    simp only [htri, QuillenQ.inflationHom_id]

/-- Transporting an exact structure `E` along an additive equivalence `e : C ≌ D` induces an
equivalence `QuillenQ E ≌ QuillenQ (E.transport e)`. -/
def quillenQEquivalenceOfTransport (E : TauCeti.ExactStructure C) (e : C ≌ D)
    [e.functor.Additive] :
    QuillenQ E ≌ QuillenQ (E.transport e) :=
  quillenQEquivalence e (E.isConflationExact_functor_transport e)
    (E.isConflationExact_inverse_transport e)

end Functoriality

/-! ### Cartesian natural transformations and biproduct shifts (Quillen 1973, §1) -/

section CartesianNatTrans

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]

/-- A natural transformation `α : F ⟶ G` is a **cartesian inflation natural transformation**
relative to `(E, E')` (Quillen 1973, §1) if every component `α.app X` is an `E'`-inflation and for
every `E`-deflation `p : M ⟶ X` the naturality square is a pullback in `D`. -/
structure IsCartesianInflationNatTrans (E : TauCeti.ExactStructure C)
    (E' : TauCeti.ExactStructure D) {F G : C ⥤ D} (α : F ⟶ G) : Prop where
  /-- Every component `α.app X` is an `E'`-inflation. -/
  isInflation_app : ∀ X : C, E'.IsInflation (α.app X)
  /-- Along every `E`-deflation `p : M ⟶ X`, the naturality square of `α` is cartesian. -/
  isPullback_of_isDeflation : ∀ {M X : C} {p : M ⟶ X}, E.IsDeflation p →
    IsPullback (α.app M) (F.map p) (G.map p) (α.app X)

/-- Dually, a natural transformation `β : G ⟶ F` is a **cartesian deflation natural transformation**
relative to `(E, E')` if every component `β.app X` is an `E'`-deflation and for every
`E`-inflation `i : X ⟶ Y` the naturality square is a pullback in `D`. -/
structure IsCartesianDeflationNatTrans (E : TauCeti.ExactStructure C)
    (E' : TauCeti.ExactStructure D) {F G : C ⥤ D} (β : G ⟶ F) : Prop where
  /-- Every component `β.app X` is an `E'`-deflation. -/
  isDeflation_app : ∀ X : C, E'.IsDeflation (β.app X)
  /-- Along every `E`-inflation `i : X ⟶ Y`, the naturality square of `β` is cartesian. -/
  isPullback_of_isInflation : ∀ {X Y : C} {i : X ⟶ Y}, E.IsInflation i →
    IsPullback (G.map i) (β.app X) (β.app Y) (F.map i)

/-- Every cartesian inflation natural transformation `α : F ⟶ G` between roof-exact functors
induces a natural transformation `quillenQMapOfRoofExact hF ⟶ quillenQMapOfRoofExact hG` with
components `(α.app X.obj)_!`. -/
@[expose, simps]
def quillenQInflationNatTransOfRoofExact {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F G : C ⥤ D}
    (hF : IsRoofExact E E' F) (hG : IsRoofExact E E' G) {α : F ⟶ G}
    (hα : IsCartesianInflationNatTrans E E' α) :
    quillenQMapOfRoofExact hF ⟶ quillenQMapOfRoofExact hG where
  app X := QuillenQ.inflationHom (α.app X.obj) (hα.isInflation_app X.obj)
  naturality {X Y} f := by
    refine Quotient.inductionOn f fun R ↦ ?_
    change QuillenQ.homMk (mapRoofOfRoofExact hF R) ≫
        QuillenQ.inflationHom (α.app Y.obj) (hα.isInflation_app Y.obj) =
      QuillenQ.inflationHom (α.app X.obj) (hα.isInflation_app X.obj) ≫
        QuillenQ.homMk (mapRoofOfRoofExact hG R)
    rw [QuillenQ.homMk_eq_deflationHom_comp_inflationHom (mapRoofOfRoofExact hF R),
      QuillenQ.homMk_eq_deflationHom_comp_inflationHom (mapRoofOfRoofExact hG R)]
    dsimp [mapRoofOfRoofExact]
    have h_infl :
        QuillenQ.inflationHom (F.map R.infl) (hF.map_isInflation R.isInflation_infl) ≫
            QuillenQ.inflationHom (α.app Y.obj) (hα.isInflation_app Y.obj) =
          QuillenQ.inflationHom (α.app R.mid) (hα.isInflation_app R.mid) ≫
            QuillenQ.inflationHom (G.map R.infl) (hG.map_isInflation R.isInflation_infl) := by
      rw [← QuillenQ.inflationHom_comp, ← QuillenQ.inflationHom_comp]
      congr 1
      exact α.naturality R.infl
    have h_defl :
        QuillenQ.deflationHom (F.map R.defl) (hF.map_isDeflation R.isDeflation_defl) ≫
            QuillenQ.inflationHom (α.app R.mid) (hα.isInflation_app R.mid) =
          QuillenQ.inflationHom (α.app X.obj) (hα.isInflation_app X.obj) ≫
            QuillenQ.deflationHom (G.map R.defl) (hG.map_isDeflation R.isDeflation_defl) := by
      let R_mid : QuillenRoof E' (F.obj X.obj) (G.obj R.mid) :=
        { mid := F.obj R.mid
          defl := F.map R.defl
          infl := α.app R.mid
          isDeflation_defl := hF.map_isDeflation R.isDeflation_defl
          isInflation_infl := hα.isInflation_app R.mid }
      have hL : QuillenQ.homMk R_mid =
          QuillenQ.deflationHom (F.map R.defl) (hF.map_isDeflation R.isDeflation_defl) ≫
            QuillenQ.inflationHom (α.app R.mid) (hα.isInflation_app R.mid) :=
        QuillenQ.homMk_eq_deflationHom_comp_inflationHom R_mid
      rw [← hL]
      change QuillenQ.homMk R_mid =
        QuillenQ.homMk (QuillenRoof.ofInflation (α.app X.obj) (hα.isInflation_app X.obj)) ≫
          QuillenQ.homMk
            (QuillenRoof.ofDeflation (G.map R.defl) (hG.map_isDeflation R.isDeflation_defl))
      rw [QuillenQ.homMk_comp_homMk_of_isPullback _ _
          (hα.isPullback_of_isDeflation R.isDeflation_defl),
        QuillenQ.homMk_eq_homMk_iff]
      refine ⟨{ iso := CategoryTheory.Iso.refl (F.obj R.mid), defl_comm := ?_, infl_comm := ?_ }⟩
      · change 𝟙 (F.obj R.mid) ≫ F.map R.defl ≫ 𝟙 (F.obj X.obj) = F.map R.defl
        rw [Category.comp_id, Category.id_comp]
      · change 𝟙 (F.obj R.mid) ≫ α.app R.mid ≫ 𝟙 (G.obj R.mid) = α.app R.mid
        rw [Category.comp_id, Category.id_comp]
    rw [Category.assoc, h_infl, ← Category.assoc, h_defl, Category.assoc]

/-- Every cartesian inflation natural transformation `α : F ⟶ G` between conflation-exact additive
functors induces a genuine natural transformation `quillenQMap hF ⟶ quillenQMap hG`. -/
@[expose, simps!]
def quillenQInflationNatTrans {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F G : C ⥤ D} [F.Additive] [G.Additive]
    (hF : E.IsConflationExact E' F) (hG : E.IsConflationExact E' G) {α : F ⟶ G}
    (hα : IsCartesianInflationNatTrans E E' α) :
    quillenQMap hF ⟶ quillenQMap hG :=
  quillenQInflationNatTransOfRoofExact
    (isRoofExact_of_isConflationExact hF) (isRoofExact_of_isConflationExact hG) hα

/-- Dually, every cartesian deflation natural transformation `β : G ⟶ F` between roof-exact
functors induces a natural transformation `quillenQMapOfRoofExact hF ⟶ quillenQMapOfRoofExact hG`
with components `(β.app X.obj)^!`. -/
@[expose, simps]
def quillenQDeflationNatTransOfRoofExact {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F G : C ⥤ D}
    (hF : IsRoofExact E E' F) (hG : IsRoofExact E E' G) {β : G ⟶ F}
    (hβ : IsCartesianDeflationNatTrans E E' β) :
    quillenQMapOfRoofExact hF ⟶ quillenQMapOfRoofExact hG where
  app X := QuillenQ.deflationHom (β.app X.obj) (hβ.isDeflation_app X.obj)
  naturality {X Y} f := by
    refine Quotient.inductionOn f fun R ↦ ?_
    change QuillenQ.homMk (mapRoofOfRoofExact hF R) ≫
        QuillenQ.deflationHom (β.app Y.obj) (hβ.isDeflation_app Y.obj) =
      QuillenQ.deflationHom (β.app X.obj) (hβ.isDeflation_app X.obj) ≫
        QuillenQ.homMk (mapRoofOfRoofExact hG R)
    rw [QuillenQ.homMk_eq_deflationHom_comp_inflationHom (mapRoofOfRoofExact hF R),
      QuillenQ.homMk_eq_deflationHom_comp_inflationHom (mapRoofOfRoofExact hG R)]
    dsimp [mapRoofOfRoofExact]
    have h_defl :
        QuillenQ.deflationHom (F.map R.defl) (hF.map_isDeflation R.isDeflation_defl) ≫
            QuillenQ.deflationHom (β.app R.mid) (hβ.isDeflation_app R.mid) =
          QuillenQ.deflationHom (β.app X.obj) (hβ.isDeflation_app X.obj) ≫
            QuillenQ.deflationHom (G.map R.defl) (hG.map_isDeflation R.isDeflation_defl) := by
      rw [← QuillenQ.deflationHom_comp, ← QuillenQ.deflationHom_comp]
      congr 1
      exact (β.naturality R.defl).symm
    have h_infl :
        QuillenQ.inflationHom (F.map R.infl) (hF.map_isInflation R.isInflation_infl) ≫
            QuillenQ.deflationHom (β.app Y.obj) (hβ.isDeflation_app Y.obj) =
          QuillenQ.deflationHom (β.app R.mid) (hβ.isDeflation_app R.mid) ≫
            QuillenQ.inflationHom (G.map R.infl) (hG.map_isInflation R.isInflation_infl) := by
      let R_mid : QuillenRoof E' (F.obj R.mid) (G.obj Y.obj) :=
        { mid := G.obj R.mid
          defl := β.app R.mid
          infl := G.map R.infl
          isDeflation_defl := hβ.isDeflation_app R.mid
          isInflation_infl := hG.map_isInflation R.isInflation_infl }
      have hR : QuillenQ.homMk R_mid =
          QuillenQ.deflationHom (β.app R.mid) (hβ.isDeflation_app R.mid) ≫
            QuillenQ.inflationHom (G.map R.infl) (hG.map_isInflation R.isInflation_infl) :=
        QuillenQ.homMk_eq_deflationHom_comp_inflationHom R_mid
      rw [← hR]
      change QuillenQ.homMk
          (QuillenRoof.ofInflation (F.map R.infl) (hF.map_isInflation R.isInflation_infl)) ≫
          QuillenQ.homMk (QuillenRoof.ofDeflation (β.app Y.obj) (hβ.isDeflation_app Y.obj)) =
        QuillenQ.homMk R_mid
      rw [QuillenQ.homMk_comp_homMk_of_isPullback _ _
          (hβ.isPullback_of_isInflation R.isInflation_infl),
        QuillenQ.homMk_eq_homMk_iff]
      refine ⟨{ iso := CategoryTheory.Iso.refl (G.obj R.mid), defl_comm := ?_, infl_comm := ?_ }⟩
      · change 𝟙 (G.obj R.mid) ≫ β.app R.mid = β.app R.mid ≫ 𝟙 (F.obj R.mid)
        rw [Category.id_comp, Category.comp_id]
      · change 𝟙 (G.obj R.mid) ≫ G.map R.infl = G.map R.infl ≫ 𝟙 (G.obj Y.obj)
        rw [Category.id_comp, Category.comp_id]
    rw [Category.assoc, h_infl, ← Category.assoc, h_defl, Category.assoc]

/-- Every cartesian deflation natural transformation `β : G ⟶ F` between conflation-exact additive
functors induces a genuine natural transformation `quillenQMap hF ⟶ quillenQMap hG`. -/
@[expose, simps!]
def quillenQDeflationNatTrans {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F G : C ⥤ D} [F.Additive] [G.Additive]
    (hF : E.IsConflationExact E' F) (hG : E.IsConflationExact E' G) {β : G ⟶ F}
    (hβ : IsCartesianDeflationNatTrans E E' β) :
    quillenQMap hF ⟶ quillenQMap hG :=
  quillenQDeflationNatTransOfRoofExact
    (isRoofExact_of_isConflationExact hF) (isRoofExact_of_isConflationExact hG) hβ

/-- Every natural isomorphism `e : F ≅ G` yields a cartesian inflation natural transformation
`e.hom : F ⟶ G`. -/
theorem isCartesianInflationNatTrans_of_iso (E : TauCeti.ExactStructure C)
    (E' : TauCeti.ExactStructure D) {F G : C ⥤ D} (e : F ≅ G) :
    IsCartesianInflationNatTrans E E' e.hom where
  isInflation_app X := E'.inflations.of_isIso (e.hom.app X)
  isPullback_of_isDeflation {M X p} _ := by
    have hcomm : e.hom.app M ≫ G.map p = F.map p ≫ e.hom.app X := (e.hom.naturality p).symm
    exact IsPullback.of_horiz_isIso ⟨hcomm⟩

/-- Every natural isomorphism `e : F ≅ G` yields a cartesian deflation natural transformation
`e.inv : G ⟶ F`. -/
theorem isCartesianDeflationNatTrans_of_iso (E : TauCeti.ExactStructure C)
    (E' : TauCeti.ExactStructure D) {F G : C ⥤ D} (e : F ≅ G) :
    IsCartesianDeflationNatTrans E E' e.inv where
  isDeflation_app X := E'.deflations.of_isIso (e.inv.app X)
  isPullback_of_isInflation {X Y i} _ := by
    have hcomm : G.map i ≫ e.inv.app Y = e.inv.app X ≫ F.map i := e.inv.naturality i
    exact IsPullback.of_vert_isIso ⟨hcomm⟩

/-- Right biproduct shift functor `F ⊞ A : C ⥤ D`, sending `X ↦ F.obj X ⊞ A` and
`f ↦ biprod.map (F.map f) (𝟙 A)` (Quillen 1973, §1, Corollary 1). -/
@[expose, simps]
def biprodConstRight (F : C ⥤ D) (A : D) : C ⥤ D where
  obj X := F.obj X ⊞ A
  map f := biprod.map (F.map f) (𝟙 A)
  map_id X := by
    apply biprod.hom_ext
    · simp
    · simp
  map_comp f g := by
    apply biprod.hom_ext
    · simp
    · simp

/-- Canonical direct-summand inclusion natural transformation `F ⟶ biprodConstRight F A` with
components `biprod.inl`. -/
@[expose, simps]
def biprodInlNatTrans (F : C ⥤ D) (A : D) : F ⟶ biprodConstRight F A where
  app X := biprod.inl
  naturality _ _ _ := by simp [biprodConstRight]

/-- Canonical direct-summand projection natural transformation `biprodConstRight F A ⟶ F` with
components `biprod.fst`. -/
@[expose, simps]
def biprodFstNatTrans (F : C ⥤ D) (A : D) : biprodConstRight F A ⟶ F where
  app X := biprod.fst
  naturality _ _ _ := by simp [biprodConstRight]

omit [HasZeroObject D] in
private lemma isPullback_biprod_inl_map {U V : D} (f : U ⟶ V) (A : D) :
    IsPullback (biprod.inl : U ⟶ U ⊞ A) f (biprod.map f (𝟙 A)) (biprod.inl : V ⟶ V ⊞ A) := by
  have hcomm : (biprod.inl : U ⟶ U ⊞ A) ≫ biprod.map f (𝟙 A) = f ≫ biprod.inl := by
    simp
  refine IsPullback.of_isLimit' ⟨hcomm⟩
    (PullbackCone.IsLimit.mk hcomm (fun s ↦ s.fst ≫ biprod.fst) ?_ ?_ ?_)
  · intro s
    have hsnd : s.fst ≫ biprod.snd = 0 := by
      have h := s.condition =≫ (biprod.snd : V ⊞ A ⟶ A)
      simpa using h
    apply biprod.hom_ext
    · simp
    · simp [hsnd]
  · intro s
    have h := s.condition =≫ (biprod.fst : V ⊞ A ⟶ V)
    simpa using h
  · intro s m hm₁ _
    have h := hm₁ =≫ (biprod.fst : U ⊞ A ⟶ U)
    simpa using h

omit [HasZeroObject D] in
private lemma isPullback_biprod_map_id_right {W X Y Z : D}
    {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z} (A : D) (sq : IsPullback f g h i) :
    IsPullback (biprod.map f (𝟙 A)) (biprod.map g (𝟙 A))
      (biprod.map h (𝟙 A)) (biprod.map i (𝟙 A)) := by
  have hcomm : biprod.map f (𝟙 A) ≫ biprod.map h (𝟙 A) =
      biprod.map g (𝟙 A) ≫ biprod.map i (𝟙 A) := by
    apply biprod.hom_ext
    · simp [sq.w]
    · simp
  refine IsPullback.of_isLimit' ⟨hcomm⟩
    (PullbackCone.IsLimit.mk hcomm
      (fun s ↦ biprod.lift
        (sq.lift (s.fst ≫ biprod.fst) (s.snd ≫ biprod.fst) (by
          have hw := s.condition =≫ (biprod.fst : Z ⊞ A ⟶ Z)
          simpa using hw))
        (s.fst ≫ biprod.snd)) ?_ ?_ ?_)
  · intro s
    apply biprod.hom_ext
    · simp
    · simp
  · intro s
    have hsnd : s.fst ≫ biprod.snd = s.snd ≫ biprod.snd := by
      have hw := s.condition =≫ (biprod.snd : Z ⊞ A ⟶ A)
      simpa using hw
    apply biprod.hom_ext
    · simp
    · simp [hsnd]
  · intro s m hm₁ hm₂
    apply biprod.hom_ext
    · refine sq.hom_ext ?_ ?_
      · have hw := hm₁ =≫ (biprod.fst : X ⊞ A ⟶ X)
        simpa using hw
      · have hw := hm₂ =≫ (biprod.fst : Y ⊞ A ⟶ Y)
        simpa using hw
    · have hw := hm₁ =≫ (biprod.snd : X ⊞ A ⟶ A)
      simpa using hw

/-- For any roof-exact functor `F : C ⥤ D` and any object `A : D`, the right biproduct shift
`biprodConstRight F A` is roof-exact. -/
theorem isRoofExact_biprodConstRight {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F : C ⥤ D} (hF : IsRoofExact E E' F) (A : D) :
    IsRoofExact E E' (biprodConstRight F A) where
  map_isInflation {_ _ i} hi :=
    E'.isStableUnderCobaseChange_inflations.of_isPushout
      (TauCeti.isPushout_biprod_inl_map (F.map i) A) (hF.map_isInflation hi)
  map_isDeflation {_ _ p} hp :=
    E'.isStableUnderBaseChange_deflations.of_isPullback
      (TauCeti.isPullback_biprod_map_fst (F.map p) A) (hF.map_isDeflation hp)
  map_isPullback hh sq :=
    isPullback_biprod_map_id_right A (hF.map_isPullback hh sq)

/-- For any functor `F : C ⥤ D` and object `A : D`, the direct-summand inclusion
`biprodInlNatTrans F A : F ⟶ biprodConstRight F A` is unconditionally a cartesian inflation
natural transformation. -/
theorem isCartesianInflationNatTrans_biprodInl (E : TauCeti.ExactStructure C)
    (E' : TauCeti.ExactStructure D) (F : C ⥤ D) (A : D) :
    IsCartesianInflationNatTrans E E' (biprodInlNatTrans F A) where
  isInflation_app X :=
    E'.toConflationClass.isInflation_f (E'.conflation_biprodShortComplex (F.obj X) A)
  isPullback_of_isDeflation _ := isPullback_biprod_inl_map _ A

/-- Dually, for any functor `F : C ⥤ D` and object `A : D`, the direct-summand projection
`biprodFstNatTrans F A : biprodConstRight F A ⟶ F` is unconditionally a cartesian deflation
natural transformation. -/
theorem isCartesianDeflationNatTrans_biprodFst (E : TauCeti.ExactStructure C)
    (E' : TauCeti.ExactStructure D) (F : C ⥤ D) (A : D) :
    IsCartesianDeflationNatTrans E E' (biprodFstNatTrans F A) where
  isDeflation_app X := by
    have hs : (ShortComplex.mk (biprod.inr : A ⟶ F.obj X ⊞ A)
        (biprod.fst : F.obj X ⊞ A ⟶ F.obj X) (by simp)).Splitting :=
      { r := biprod.snd
        s := biprod.inl
        id := by
          rw [add_comm]
          exact biprod.total }
    exact E'.toConflationClass.isDeflation_g (E'.conflation_of_splitting hs)
  isPullback_of_isInflation _ := (TauCeti.isPullback_biprod_map_fst _ A).flip

/-- Induced natural transformation `quillenQMap hF ⟶ quillenQMapOfRoofExact ...` from the
biproduct inclusion `F ⟶ biprodConstRight F A` (Quillen 1973, §1, Corollary 1). -/
@[expose, simps!]
def quillenQBiprodInlNatTrans {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) (A : D) :
    quillenQMap hF ⟶
      quillenQMapOfRoofExact
        (isRoofExact_biprodConstRight (isRoofExact_of_isConflationExact hF) A) :=
  quillenQInflationNatTransOfRoofExact (isRoofExact_of_isConflationExact hF)
    (isRoofExact_biprodConstRight (isRoofExact_of_isConflationExact hF) A)
    (isCartesianInflationNatTrans_biprodInl E E' F A)

/-- Induced natural transformation `quillenQMap hF ⟶ quillenQMapOfRoofExact ...` from the
biproduct projection `biprodConstRight F A ⟶ F` (Quillen 1973, §1, Corollary 1). -/
@[expose, simps!]
def quillenQBiprodFstNatTrans {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) (A : D) :
    quillenQMap hF ⟶
      quillenQMapOfRoofExact
        (isRoofExact_biprodConstRight (isRoofExact_of_isConflationExact hF) A) :=
  quillenQDeflationNatTransOfRoofExact (isRoofExact_of_isConflationExact hF)
    (isRoofExact_biprodConstRight (isRoofExact_of_isConflationExact hF) A)
    (isCartesianDeflationNatTrans_biprodFst E E' F A)

/-! ### Concrete `[Nontrivial]` realizations on `ModuleCat ℤ` -/

private lemma not_isZero_moduleCat_int : ¬ IsZero (ModuleCat.of ℤ ℤ) := by
  intro hz
  have hid : 𝟙 (ModuleCat.of ℤ ℤ) = 0 := hz.eq_of_src _ _
  have h1 : (ModuleCat.Hom.hom (𝟙 (ModuleCat.of ℤ ℤ))) (1 : ℤ) =
      (ModuleCat.Hom.hom (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ)) (1 : ℤ) :=
    congrArg (fun φ ↦ ModuleCat.Hom.hom φ (1 : ℤ)) hid
  exact one_ne_zero h1

/-- Concrete nontriviality of `QuillenQ` on the abelian category `ModuleCat.{0} ℤ`. -/
instance instNontrivialQuillenQModuleCatInt :
    Nontrivial (QuillenQ (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ))) := by
  refine ⟨QuillenQ.mkObj _ (0 : ModuleCat.{0} ℤ), QuillenQ.mkObj _ (ModuleCat.of ℤ ℤ), ?_⟩
  intro h
  have hobj : (0 : ModuleCat.{0} ℤ) = ModuleCat.of ℤ ℤ := congrArg QuillenQ.obj h
  have hz : IsZero (ModuleCat.of ℤ ℤ) := by
    rw [← hobj]
    exact isZero_zero (ModuleCat.{0} ℤ)
  exact not_isZero_moduleCat_int hz

/-- Concrete nontriviality of `Hom(0, ℤ)` in `QuillenQ (abelian (ModuleCat.{0} ℤ))`: the zero
inflation roof `0 ↞ 0 ↣ ℤ` and zero deflation roof `0 ↞ ℤ ↣ ℤ` represent distinct morphisms. -/
theorem nontrivial_quillenQHom_moduleCatInt :
    Nontrivial
      (QuillenQ.mkObj (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)) (0 : ModuleCat.{0} ℤ) ⟶
        QuillenQ.mkObj (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)) (ModuleCat.of ℤ ℤ)) := by
  let Eℤ := TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)
  refine ⟨QuillenQ.zeroInflationHom Eℤ (ModuleCat.of ℤ ℤ),
    QuillenQ.zeroDeflationHom Eℤ (ModuleCat.of ℤ ℤ), ?_⟩
  intro h
  change QuillenQ.homMk
      (QuillenRoof.ofInflation (0 : (0 : ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ ℤ) _) =
    QuillenQ.homMk
      (QuillenRoof.ofDeflation (0 : ModuleCat.of ℤ ℤ ⟶ (0 : ModuleCat.{0} ℤ)) _) at h
  obtain ⟨e⟩ := (QuillenQ.homMk_eq_homMk_iff _ _).mp h
  exact not_isZero_moduleCat_int ((isZero_zero (ModuleCat.{0} ℤ)).of_iso e.iso.symm)

/-- Concrete unconditional roof-exactness of `X ↦ X ⊞ ℤ` on `ModuleCat.{0} ℤ`. -/
theorem isRoofExact_biprodConstRight_moduleCatInt :
    IsRoofExact (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ))
      (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ))
      (biprodConstRight (𝟭 (ModuleCat.{0} ℤ)) (ModuleCat.of ℤ ℤ)) :=
  isRoofExact_biprodConstRight
    (IsRoofExact.id (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ))) (ModuleCat.of ℤ ℤ)

/-- Concrete non-isomorphism cartesian inflation natural transformation `X ⟶ X ⊞ ℤ` on
`ModuleCat.{0} ℤ`. -/
theorem isCartesianInflationNatTrans_biprodInl_moduleCatInt :
    IsCartesianInflationNatTrans (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ))
      (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ))
      (biprodInlNatTrans (𝟭 (ModuleCat.{0} ℤ)) (ModuleCat.of ℤ ℤ)) :=
  isCartesianInflationNatTrans_biprodInl _ _ _ _

/-- Concrete non-isomorphism cartesian deflation natural transformation `X ⊞ ℤ ⟶ X` on
`ModuleCat.{0} ℤ`. -/
theorem isCartesianDeflationNatTrans_biprodFst_moduleCatInt :
    IsCartesianDeflationNatTrans (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ))
      (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ))
      (biprodFstNatTrans (𝟭 (ModuleCat.{0} ℤ)) (ModuleCat.of ℤ ℤ)) :=
  isCartesianDeflationNatTrans_biprodFst _ _ _ _

end CartesianNatTrans

/-! ### Simplicial nerve functoriality, low-dimensional simplices, and `π₁(BQ)` functoriality -/

section SimplicialNerve

variable {C D K : Type u}
variable [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
variable [Category.{v} K] [Preadditive K] [HasZeroObject K] [HasBinaryBiproducts K]

/-- Induced simplicial map `BQ(F) : QuillenQ.nerve E ⟶ QuillenQ.nerve E'` for a conflation-exact
additive functor `F : C ⥤ D`. -/
@[expose]
def quillenQNerveMap {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) :
    QuillenQ.nerve E ⟶ QuillenQ.nerve E' :=
  CategoryTheory.nerveMap (quillenQMap hF)

/-- The identity conflation-exact functor induces the identity simplicial map on
`QuillenQ.nerve E`. -/
@[simp]
theorem quillenQNerveMap_id (E : TauCeti.ExactStructure C) :
    quillenQNerveMap (TauCeti.ExactStructure.IsConflationExact.id (E := E)) =
      𝟙 (QuillenQ.nerve E) := by
  change CategoryTheory.nerveMap (quillenQMap TauCeti.ExactStructure.IsConflationExact.id) =
    𝟙 (CategoryTheory.nerve (QuillenQ E))
  rw [quillenQMap_id]
  exact CategoryTheory.nerveFunctor.map_id (Cat.of (QuillenQ E))

/-- Composition of conflation-exact additive functors maps to composition of simplicial maps on
`QuillenQ.nerve`. -/
theorem quillenQNerveMap_comp {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {E'' : TauCeti.ExactStructure K} {F : C ⥤ D} {G : D ⥤ K} [F.Additive] [G.Additive]
    (hF : E.IsConflationExact E' F) (hG : E'.IsConflationExact E'' G) :
    quillenQNerveMap (hF.comp hG) = quillenQNerveMap hF ≫ quillenQNerveMap hG := by
  change CategoryTheory.nerveMap (quillenQMap (hF.comp hG)) =
    CategoryTheory.nerveMap (quillenQMap hF) ≫ CategoryTheory.nerveMap (quillenQMap hG)
  rw [quillenQMap_comp hF hG]
  exact CategoryTheory.nerveFunctor.map_comp (quillenQMap hF).toCatHom (quillenQMap hG).toCatHom

/-- Action of `quillenQNerveMap hF` on `0`-simplices `mk₀ (mkObj E X)`. -/
@[simp]
theorem quillenQNerveMap_mk₀ {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) (X : C) :
    (quillenQNerveMap hF).app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ (QuillenQ.mkObj E X)) =
      ComposableArrows.mk₀ (QuillenQ.mkObj E' (F.obj X)) :=
  CategoryTheory.nerveMap_app_mk₀ (quillenQMap hF) (QuillenQ.mkObj E X)

/-- Action of `quillenQNerveMap hF` on `1`-simplices `mk₁ (homMk R)`. -/
@[simp]
theorem quillenQNerveMap_mk₁ {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) {X Y : C}
    (R : QuillenRoof E X Y) :
    (quillenQNerveMap hF).app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ (QuillenQ.homMk R)) =
      ComposableArrows.mk₁ (QuillenQ.homMk (mapRoof hF R)) :=
  CategoryTheory.nerveMap_app_mk₁ (quillenQMap hF) (QuillenQ.homMk R)

/-- Equivalence between `0`-simplices of `QuillenQ.nerve E` and objects of `C`. -/
@[expose, simps]
def quillenQNerveZeroEquiv (E : TauCeti.ExactStructure C) :
    (QuillenQ.nerve E).obj (Opposite.op ⦋0⦌) ≃ C where
  toFun x := (CategoryTheory.nerveEquiv x).obj
  invFun X := ComposableArrows.mk₀ (QuillenQ.mkObj E X)
  left_inv _ := ComposableArrows.ext₀ rfl
  right_inv _ := by rfl

/-- Equivalence between `1`-simplices of `QuillenQ.nerve E` and dependent triples `(X, Y, f)` of
objects in `C` together with a roof morphism class `f : mkObj E X ⟶ mkObj E Y` in `QuillenQ E`. -/
@[expose, simps]
def quillenQNerveOneEquiv (E : TauCeti.ExactStructure C) :
    (QuillenQ.nerve E).obj (Opposite.op ⦋1⦌) ≃
      (X : C) × (Y : C) × (QuillenQ.mkObj E X ⟶ QuillenQ.mkObj E Y) where
  toFun x := ⟨x.left.obj, x.right.obj, x.hom⟩
  invFun t := ComposableArrows.mk₁ t.2.2
  left_inv x := ComposableArrows.mk₁_hom x
  right_inv _ := by rfl

/-- Equivalence between `2`-simplices of `QuillenQ.nerve E` and composable pairs of morphisms
`(f₀₁ : mkObj E X₀ ⟶ mkObj E X₁, f₁₂ : mkObj E X₁ ⟶ mkObj E X₂)` in `QuillenQ E`. -/
@[expose, simps!]
def quillenQNerveTwoEquiv (E : TauCeti.ExactStructure C) :
    (QuillenQ.nerve E).obj (Opposite.op ⦋2⦌) ≃
      (X₀ : C) × (X₁ : C) × (X₂ : C) ×
        (QuillenQ.mkObj E X₀ ⟶ QuillenQ.mkObj E X₁) ×
        (QuillenQ.mkObj E X₁ ⟶ QuillenQ.mkObj E X₂) where
  toFun x :=
    let y : ComposableArrows (QuillenQ E) 2 := x
    ⟨(y.obj' 0).obj, (y.obj' 1).obj, (y.obj' 2).obj, y.map' 0 1, y.map' 1 2⟩
  invFun t := ComposableArrows.mk₂ t.2.2.2.1 t.2.2.2.2
  left_inv x := by
    let y : ComposableArrows (QuillenQ E) 2 := x
    exact ComposableArrows.ext₂ (f := ComposableArrows.mk₂ (y.map' 0 1) (y.map' 1 2)) (g := y)
      rfl rfl rfl (by simp) (by simp)
  right_inv t := by
    rcases t with ⟨X₀, X₁, X₂, f₀₁, f₁₂⟩
    rfl

/-- Degeneracy `σ 0` on a `0`-simplex of `QuillenQ.nerve E` produces the `1`-simplex of the
identity roof class. -/
theorem quillenQNerve_σ₀_mk₀ (E : TauCeti.ExactStructure C) (X : C) :
    (QuillenQ.nerve E).σ (0 : Fin 1) (ComposableArrows.mk₀ (QuillenQ.mkObj E X)) =
      ComposableArrows.mk₁ (𝟙 (QuillenQ.mkObj E X)) :=
  CategoryTheory.nerve.σ₀_mk₀_eq (QuillenQ.mkObj E X)

/-- Face `δ 2` of a `2`-simplex `mk₂ f g` in `QuillenQ.nerve E` is the first edge `mk₁ f`. -/
theorem quillenQNerve_δ₂_mk₂ {E : TauCeti.ExactStructure C} {X₀ X₁ X₂ : QuillenQ E}
    (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    (QuillenQ.nerve E).δ 2 (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ f :=
  CategoryTheory.nerve.δ₂_mk₂_eq f g

/-- Face `δ 0` of a `2`-simplex `mk₂ f g` in `QuillenQ.nerve E` is the second edge `mk₁ g`. -/
theorem quillenQNerve_δ₀_mk₂ {E : TauCeti.ExactStructure C} {X₀ X₁ X₂ : QuillenQ E}
    (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    (QuillenQ.nerve E).δ 0 (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ g :=
  CategoryTheory.nerve.δ₀_mk₂_eq f g

/-- Face `δ 1` of a `2`-simplex `mk₂ f g` in `QuillenQ.nerve E` is the pullback composite edge
`mk₁ (f ≫ g)`. -/
theorem quillenQNerve_δ₁_mk₂ {E : TauCeti.ExactStructure C} {X₀ X₁ X₂ : QuillenQ E}
    (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    (QuillenQ.nerve E).δ 1 (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ (f ≫ g) :=
  CategoryTheory.nerve.δ₁_mk₂_eq f g

end SimplicialNerve

section FundamentalGroup

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
variable {K : Type u₃} [Category.{v₃} K] [Preadditive K] [HasZeroObject K] [HasBinaryBiproducts K]

/-- Canonical path in `FreeGroupoid (QuillenQ E')` from `F.obj 0` to `0` induced by the canonical
zero isomorphism `F.mapZeroObject : F.obj 0 ≅ 0` via covariant inflation embedding. -/
@[expose]
def quillenQBasepointHom {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (_hF : E.IsConflationExact E' F) :
    (FreeGroupoid.map (quillenQMap _hF)).obj (QuillenQ.basepoint E) ⟶ QuillenQ.basepoint E' :=
  FreeGroupoid.homMk
    (QuillenQ.inflationHom F.mapZeroObject.hom (E'.inflations.of_isIso F.mapZeroObject.hom))

/-- **Fundamental group functoriality** `π₁(BQ(F)) : QuillenQ.Pi1 E →* QuillenQ.Pi1 E'`, defined
by applying `FreeGroupoid.map (quillenQMap hF)` on the vertex group at `0` and conjugating along
`quillenQBasepointHom hF` via `CategoryTheory.Groupoid.vertexGroupIsomOfMap`. -/
@[expose]
def quillenQPi1Map {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) :
    QuillenQ.Pi1 E →* QuillenQ.Pi1 E' :=
  (CategoryTheory.Groupoid.vertexGroupIsomOfMap (quillenQBasepointHom hF)).toMonoidHom.comp
    ((FreeGroupoid.map (quillenQMap hF)).mapVertexGroup (QuillenQ.basepoint E))

@[simp]
theorem quillenQPi1Map_apply {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) (γ : QuillenQ.Pi1 E) :
    quillenQPi1Map hF γ =
      Groupoid.inv (quillenQBasepointHom hF) ≫
        (FreeGroupoid.map (quillenQMap hF)).map γ ≫ quillenQBasepointHom hF := by
  rfl

private lemma functor_map_loop_eq_of_eq {A : Type*} [Category A] {B : Type*} [Category B]
    {M₁ M₂ : A ⥤ B} (hM : M₁ = M₂) {x : A} {y : B}
    (hy₁ : M₁.obj x = y) (hy₂ : M₂.obj x = y) (γ : x ⟶ x) :
    eqToHom hy₁.symm ≫ M₁.map γ ≫ eqToHom hy₁ =
      eqToHom hy₂.symm ≫ M₂.map γ ≫ eqToHom hy₂ := by
  cases hM
  cases hy₁
  have h : hy₂ = rfl := Subsingleton.elim _ _
  rw [h]

@[simp]
theorem quillenQBasepointHom_id (E : TauCeti.ExactStructure C) :
    quillenQBasepointHom (TauCeti.ExactStructure.IsConflationExact.id (E := E)) =
      𝟙 (QuillenQ.basepoint E) := by
  let zId : (0 : C) ⟶ (0 : C) := (𝟭 C).mapZeroObject.hom
  have hz : zId = 𝟙 (0 : C) := (isZero_zero C).eq_of_src _ _
  have _ : IsIso zId := inferInstanceAs (IsIso (𝟭 C).mapZeroObject.hom)
  change FreeGroupoid.homMk (QuillenQ.inflationHom zId (E.inflations.of_isIso zId)) =
    𝟙 (FreeGroupoid.mk (QuillenQ.mkObj E (0 : C)))
  simp only [hz, QuillenQ.inflationHom_id]
  exact (FreeGroupoid.of (QuillenQ E)).map_id (QuillenQ.mkObj E (0 : C))

/-- The identity conflation-exact functor induces the identity homomorphism on `QuillenQ.Pi1 E`. -/
@[simp]
theorem quillenQPi1Map_id (E : TauCeti.ExactStructure C) :
    quillenQPi1Map (TauCeti.ExactStructure.IsConflationExact.id (E := E)) =
      MonoidHom.id (QuillenQ.Pi1 E) := by
  ext γ
  let b₀ : FreeGroupoid (QuillenQ E) := FreeGroupoid.mk (QuillenQ.mkObj E (0 : C))
  let h₀ : b₀ ⟶ b₀ :=
    quillenQBasepointHom (TauCeti.ExactStructure.IsConflationExact.id (E := E))
  let γ₀ : b₀ ⟶ b₀ := γ
  let γ' : b₀ ⟶ b₀ :=
    (FreeGroupoid.map
      (quillenQMap (TauCeti.ExactStructure.IsConflationExact.id (E := E)))).map γ₀
  change Groupoid.inv h₀ ≫ γ' ≫ h₀ = γ₀
  have hh₀ : h₀ = 𝟙 b₀ := quillenQBasepointHom_id E
  rw [hh₀, Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp, Category.comp_id]
  have hmap :
      FreeGroupoid.map (quillenQMap (TauCeti.ExactStructure.IsConflationExact.id (E := E))) =
        𝟭 (FreeGroupoid (QuillenQ E)) := by
    rw [quillenQMap_id, FreeGroupoid.map_id]
  have hraw := functor_map_loop_eq_of_eq hmap (y := b₀) rfl rfl γ₀
  change 𝟙 b₀ ≫ γ' ≫ 𝟙 b₀ = 𝟙 b₀ ≫ γ₀ ≫ 𝟙 b₀ at hraw
  simpa only [Category.id_comp, Category.comp_id] using hraw

/-- Composition of conflation-exact additive functors maps to composition on `QuillenQ.Pi1`. -/
theorem quillenQPi1Map_comp {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {E'' : TauCeti.ExactStructure K} {F : C ⥤ D} {G : D ⥤ K} [F.Additive] [G.Additive]
    (hF : E.IsConflationExact E' F) (hG : E'.IsConflationExact E'' G) :
    quillenQPi1Map (hF.comp hG) = (quillenQPi1Map hG).comp (quillenQPi1Map hF) := by
  let bE : FreeGroupoid (QuillenQ E) := FreeGroupoid.mk (QuillenQ.mkObj E (0 : C))
  let bDF : FreeGroupoid (QuillenQ E') := FreeGroupoid.mk (QuillenQ.mkObj E' (F.obj (0 : C)))
  let bD : FreeGroupoid (QuillenQ E') := FreeGroupoid.mk (QuillenQ.mkObj E' (0 : D))
  let bKFG : FreeGroupoid (QuillenQ E'') :=
    FreeGroupoid.mk (QuillenQ.mkObj E'' (G.obj (F.obj (0 : C))))
  let bKG : FreeGroupoid (QuillenQ E'') := FreeGroupoid.mk (QuillenQ.mkObj E'' (G.obj (0 : D)))
  let bK : FreeGroupoid (QuillenQ E'') := FreeGroupoid.mk (QuillenQ.mkObj E'' (0 : K))
  let uF : bDF ⟶ bD := quillenQBasepointHom hF
  let MG : FreeGroupoid (QuillenQ E') ⥤ FreeGroupoid (QuillenQ E'') :=
    FreeGroupoid.map (quillenQMap hG)
  let uF_G : bKFG ⟶ bKG := MG.map uF
  let uG : bKG ⟶ bK := quillenQBasepointHom hG
  let uFG : bKFG ⟶ bK := quillenQBasepointHom (hF.comp hG)
  have hz_comp : uF_G ≫ uG = uFG := by
    have hmap :
        QuillenQ.homMk
            (mapRoof hG
              (QuillenRoof.ofInflation F.mapZeroObject.hom
                (E'.inflations.of_isIso F.mapZeroObject.hom))) =
          QuillenQ.inflationHom (G.map F.mapZeroObject.hom)
            (hG.map_isInflation (E'.inflations.of_isIso F.mapZeroObject.hom)) :=
      quillenQMap_inflationHom hG F.mapZeroObject.hom
        (E'.inflations.of_isIso F.mapZeroObject.hom)
    let zFG : G.obj (F.obj (0 : C)) ⟶ (0 : K) := (F ⋙ G).mapZeroObject.hom
    have _ : IsIso zFG := inferInstanceAs (IsIso (F ⋙ G).mapZeroObject.hom)
    change FreeGroupoid.homMk
          (QuillenQ.homMk
            (mapRoof hG
              (QuillenRoof.ofInflation F.mapZeroObject.hom
                (E'.inflations.of_isIso F.mapZeroObject.hom)))) ≫
        FreeGroupoid.homMk
          (QuillenQ.inflationHom G.mapZeroObject.hom
            (E''.inflations.of_isIso G.mapZeroObject.hom)) =
      FreeGroupoid.homMk (QuillenQ.inflationHom zFG (E''.inflations.of_isIso zFG))
    rw [hmap, ← (FreeGroupoid.of (QuillenQ E'')).map_comp, ← QuillenQ.inflationHom_comp]
    have hzero : G.map F.mapZeroObject.hom ≫ G.mapZeroObject.hom = zFG :=
      (isZero_zero K).eq_of_tgt _ _
    simp only [hzero]
  have hM :
      FreeGroupoid.map (quillenQMap (hF.comp hG)) =
        FreeGroupoid.map (quillenQMap hF) ⋙ MG := by
    rw [quillenQMap_comp hF hG, FreeGroupoid.map_comp]
  ext γ
  let γ₀ : bE ⟶ bE := γ
  let γF : bDF ⟶ bDF := (FreeGroupoid.map (quillenQMap hF)).map γ₀
  let γG_F : bKFG ⟶ bKFG := MG.map γF
  let γFG : bKFG ⟶ bKFG := (FreeGroupoid.map (quillenQMap (hF.comp hG))).map γ₀
  have hraw := functor_map_loop_eq_of_eq hM (y := bKFG) rfl rfl γ₀
  change 𝟙 bKFG ≫ γFG ≫ 𝟙 bKFG = 𝟙 bKFG ≫ γG_F ≫ 𝟙 bKFG at hraw
  have hγ : γFG = γG_F := by
    simpa only [Category.id_comp, Category.comp_id] using hraw
  let rhs_mid : bKG ⟶ bKG := MG.map (Groupoid.inv uF ≫ γF ≫ uF)
  have hMG :
      MG.map (Groupoid.inv uF ≫ γF ≫ uF) =
        Groupoid.inv (MG.map uF) ≫ MG.map γF ≫ MG.map uF := by
    rw [MG.map_comp, MG.map_comp, Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, MG.map_inv]
  have hrhs_mid : rhs_mid = Groupoid.inv uF_G ≫ γG_F ≫ uF_G := hMG
  change Groupoid.inv uFG ≫ γFG ≫ uFG = Groupoid.inv uG ≫ rhs_mid ≫ uG
  rw [hrhs_mid, ← hz_comp, hγ, Groupoid.inv_eq_inv (uF_G ≫ uG), IsIso.inv_comp,
    ← Groupoid.inv_eq_inv uG, ← Groupoid.inv_eq_inv uF_G]
  simp only [Category.assoc]

end FundamentalGroup

/-! ### Product equivalence `QuillenQ (E₁.prod E₂) ≌ QuillenQ E₁ × QuillenQ E₂` -/

section ProductEquivalence

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁] [HasZeroObject C₁]
  [HasBinaryBiproducts C₁]
variable {C₂ : Type u₂} [Category.{v₂} C₂] [Preadditive C₂] [HasZeroObject C₂]
  [HasBinaryBiproducts C₂]

/-- Componentwise pairing of a roof `R₁` in `E₁` and a roof `R₂` in `E₂` into a roof in the
product exact structure `E₁.prod E₂`. -/
@[expose, simps]
def prodRoof {E₁ : TauCeti.ExactStructure C₁} {E₂ : TauCeti.ExactStructure C₂}
    {X₁ Y₁ : C₁} {X₂ Y₂ : C₂} (R₁ : QuillenRoof E₁ X₁ Y₁) (R₂ : QuillenRoof E₂ X₂ Y₂) :
    QuillenRoof (E₁.prod E₂) (X₁, X₂) (Y₁, Y₂) where
  mid := (R₁.mid, R₂.mid)
  defl := (R₁.defl, R₂.defl)
  infl := (R₁.infl, R₂.infl)
  isDeflation_defl :=
    (TauCeti.ExactStructure.prod_isDeflation_iff E₁ E₂ _).mpr
      ⟨R₁.isDeflation_defl, R₂.isDeflation_defl⟩
  isInflation_infl :=
    (TauCeti.ExactStructure.prod_isInflation_iff E₁ E₂ _).mpr
      ⟨R₁.isInflation_infl, R₂.isInflation_infl⟩

/-- Componentwise pairing of roof isomorphisms in `E₁` and `E₂`. -/
@[expose, simps]
def prodRoofIso {E₁ : TauCeti.ExactStructure C₁} {E₂ : TauCeti.ExactStructure C₂}
    {X₁ Y₁ : C₁} {X₂ Y₂ : C₂} {R₁ R₁' : QuillenRoof E₁ X₁ Y₁} {R₂ R₂' : QuillenRoof E₂ X₂ Y₂}
    (e₁ : QuillenRoof.Iso R₁ R₁') (e₂ : QuillenRoof.Iso R₂ R₂') :
    QuillenRoof.Iso (prodRoof R₁ R₂) (prodRoof R₁' R₂') where
  iso :=
    { hom := (e₁.iso.hom, e₂.iso.hom)
      inv := (e₁.iso.inv, e₂.iso.inv)
      hom_inv_id := Prod.hom_ext e₁.iso.hom_inv_id e₂.iso.hom_inv_id
      inv_hom_id := Prod.hom_ext e₁.iso.inv_hom_id e₂.iso.inv_hom_id }
  defl_comm := Prod.hom_ext e₁.defl_comm e₂.defl_comm
  infl_comm := Prod.hom_ext e₁.infl_comm e₂.infl_comm

/-- Canonical roof isomorphism identifying the pullback composite of product roofs with the
product of their pullback composites. -/
def prodRoofCompIso {E₁ : TauCeti.ExactStructure C₁} {E₂ : TauCeti.ExactStructure C₂}
    {X₁ Y₁ Z₁ : C₁} {X₂ Y₂ Z₂ : C₂}
    (R₁ : QuillenRoof E₁ X₁ Y₁) (S₁ : QuillenRoof E₁ Y₁ Z₁)
    (R₂ : QuillenRoof E₂ X₂ Y₂) (S₂ : QuillenRoof E₂ Y₂ Z₂) :
    QuillenRoof.Iso (QuillenRoof.comp (prodRoof R₁ R₂) (prodRoof S₁ S₂))
      (prodRoof (QuillenRoof.comp R₁ S₁) (QuillenRoof.comp R₂ S₂)) := by
  let _ : HasPullback S₁.defl R₁.infl :=
    E₁.hasPullbacks_deflations.hasPullback R₁.infl S₁.isDeflation_defl
  let _ : HasPullback S₂.defl R₂.infl :=
    E₂.hasPullbacks_deflations.hasPullback R₂.infl S₂.isDeflation_defl
  have sq₁ : IsPullback (pullback.fst S₁.defl R₁.infl) (pullback.snd S₁.defl R₁.infl)
      S₁.defl R₁.infl :=
    IsPullback.of_hasPullback S₁.defl R₁.infl
  have sq₂ : IsPullback (pullback.fst S₂.defl R₂.infl) (pullback.snd S₂.defl R₂.infl)
      S₂.defl R₂.infl :=
    IsPullback.of_hasPullback S₂.defl R₂.infl
  let P : C₁ × C₂ := (pullback S₁.defl R₁.infl, pullback S₂.defl R₂.infl)
  let fst : P ⟶ (S₁.mid, S₂.mid) :=
    (pullback.fst S₁.defl R₁.infl, pullback.fst S₂.defl R₂.infl)
  let snd : P ⟶ (R₁.mid, R₂.mid) :=
    (pullback.snd S₁.defl R₁.infl, pullback.snd S₂.defl R₂.infl)
  have sq : IsPullback fst snd (prodRoof S₁ S₂).defl (prodRoof R₁ R₂).infl :=
    IsPullback.prod sq₁ sq₂
  let e₁ := QuillenRoof.compIsoOfPullback (prodRoof R₁ R₂) (prodRoof S₁ S₂) sq
  let e₂ : QuillenRoof.Iso (QuillenRoof.compOfPullback (prodRoof R₁ R₂) (prodRoof S₁ S₂) sq)
      (prodRoof (QuillenRoof.compOfPullback R₁ S₁ sq₁)
        (QuillenRoof.compOfPullback R₂ S₂ sq₂)) :=
    QuillenRoof.Iso.refl _
  let e₃ := prodRoofIso (QuillenRoof.compIsoOfPullback R₁ S₁ sq₁).symm
    (QuillenRoof.compIsoOfPullback R₂ S₂ sq₂).symm
  exact (e₁.trans e₂).trans e₃

/-- Forward projection functor `QuillenQ (E₁.prod E₂) ⥤ QuillenQ E₁ × QuillenQ E₂`. -/
@[expose]
def quillenQProdFunctor (E₁ : TauCeti.ExactStructure C₁) (E₂ : TauCeti.ExactStructure C₂) :
    QuillenQ (E₁.prod E₂) ⥤ QuillenQ E₁ × QuillenQ E₂ :=
  (quillenQMap (TauCeti.ExactStructure.isConflationExact_fst_prod E₁ E₂)).prod'
    (quillenQMap (TauCeti.ExactStructure.isConflationExact_snd_prod E₁ E₂))

/-- Inverse pairing functor `QuillenQ E₁ × QuillenQ E₂ ⥤ QuillenQ (E₁.prod E₂)` induced by
`prodRoof`. -/
@[expose]
def quillenQProdInverse (E₁ : TauCeti.ExactStructure C₁) (E₂ : TauCeti.ExactStructure C₂) :
    QuillenQ E₁ × QuillenQ E₂ ⥤ QuillenQ (E₁.prod E₂) where
  obj X := QuillenQ.mkObj (E₁.prod E₂) (X.1.obj, X.2.obj)
  map {X Y} f :=
    Quotient.liftOn₂ f.1 f.2 (fun R₁ R₂ ↦ QuillenQ.homMk (prodRoof R₁ R₂))
      (fun R₁ R₂ R₁' R₂' ⟨e₁⟩ ⟨e₂⟩ ↦
        (QuillenQ.homMk_eq_homMk_iff _ _).mpr ⟨prodRoofIso e₁ e₂⟩)
  map_id X := by
    change Quotient.liftOn₂ (QuillenQ.homMk (QuillenRoof.id E₁ X.1.obj))
        (QuillenQ.homMk (QuillenRoof.id E₂ X.2.obj)) _ _ =
      QuillenQ.homMk (QuillenRoof.id (E₁.prod E₂) (X.1.obj, X.2.obj))
    exact (QuillenQ.homMk_eq_homMk_iff _ _).mpr ⟨QuillenRoof.Iso.refl _⟩
  map_comp {X Y Z} f g := by
    rcases f with ⟨f₁, f₂⟩
    rcases g with ⟨g₁, g₂⟩
    refine Quotient.inductionOn₂ f₁ g₁ fun R₁ S₁ ↦ ?_
    refine Quotient.inductionOn₂ f₂ g₂ fun R₂ S₂ ↦ ?_
    change Quotient.liftOn₂ (QuillenQ.homMk R₁ ≫ QuillenQ.homMk S₁)
        (QuillenQ.homMk R₂ ≫ QuillenQ.homMk S₂) _ _ =
      QuillenQ.homMk (prodRoof R₁ R₂) ≫ QuillenQ.homMk (prodRoof S₁ S₂)
    rw [QuillenQ.homMk_comp_homMk, QuillenQ.homMk_comp_homMk, QuillenQ.homMk_comp_homMk]
    change QuillenQ.homMk (prodRoof (QuillenRoof.comp R₁ S₁) (QuillenRoof.comp R₂ S₂)) =
      QuillenQ.homMk (QuillenRoof.comp (prodRoof R₁ R₂) (prodRoof S₁ S₂))
    rw [QuillenQ.homMk_eq_homMk_iff]
    exact ⟨(prodRoofCompIso R₁ S₁ R₂ S₂).symm⟩

@[simp]
theorem quillenQProdInverse_homMk {E₁ : TauCeti.ExactStructure C₁}
    {E₂ : TauCeti.ExactStructure C₂} {X₁ Y₁ : C₁} {X₂ Y₂ : C₂}
    (R₁ : QuillenRoof E₁ X₁ Y₁) (R₂ : QuillenRoof E₂ X₂ Y₂) :
    (quillenQProdInverse E₁ E₂).map
        ((QuillenQ.homMk R₁, QuillenQ.homMk R₂) :
          (QuillenQ.mkObj E₁ X₁, QuillenQ.mkObj E₂ X₂) ⟶
            (QuillenQ.mkObj E₁ Y₁, QuillenQ.mkObj E₂ Y₂)) =
      QuillenQ.homMk (prodRoof R₁ R₂) := by
  rfl

/-- `quillenQProdFunctor` followed by `quillenQProdInverse` equals the identity functor on
`QuillenQ (E₁.prod E₂)`. -/
@[simp]
theorem quillenQProdFunctor_comp_inverse (E₁ : TauCeti.ExactStructure C₁)
    (E₂ : TauCeti.ExactStructure C₂) :
    quillenQProdFunctor E₁ E₂ ⋙ quillenQProdInverse E₁ E₂ = 𝟭 (QuillenQ (E₁.prod E₂)) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
  rcases X with ⟨⟨X₁, X₂⟩⟩
  rcases Y with ⟨⟨Y₁, Y₂⟩⟩
  refine Quotient.inductionOn f fun R ↦ ?_
  let p₁ := TauCeti.ExactStructure.isConflationExact_fst_prod E₁ E₂
  let p₂ := TauCeti.ExactStructure.isConflationExact_snd_prod E₁ E₂
  change QuillenQ.homMk (prodRoof (mapRoof p₁ R) (mapRoof p₂ R)) =
    𝟙 (QuillenQ.mkObj (E₁.prod E₂) (X₁, X₂)) ≫
      QuillenQ.homMk R ≫
        𝟙 (QuillenQ.mkObj (E₁.prod E₂) (Y₁, Y₂))
  rw [Category.id_comp, Category.comp_id, QuillenQ.homMk_eq_homMk_iff]
  exact ⟨QuillenRoof.Iso.refl R⟩

/-- `quillenQProdInverse` followed by `quillenQProdFunctor` equals the identity functor on
`QuillenQ E₁ × QuillenQ E₂`. -/
@[simp]
theorem quillenQProdInverse_comp_functor (E₁ : TauCeti.ExactStructure C₁)
    (E₂ : TauCeti.ExactStructure C₂) :
    quillenQProdInverse E₁ E₂ ⋙ quillenQProdFunctor E₁ E₂ = 𝟭 (QuillenQ E₁ × QuillenQ E₂) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
  rcases X with ⟨⟨X₁⟩, ⟨X₂⟩⟩
  rcases Y with ⟨⟨Y₁⟩, ⟨Y₂⟩⟩
  rcases f with ⟨f₁, f₂⟩
  refine Quotient.inductionOn₂ f₁ f₂ fun R₁ R₂ ↦ ?_
  let p₁ := TauCeti.ExactStructure.isConflationExact_fst_prod E₁ E₂
  let p₂ := TauCeti.ExactStructure.isConflationExact_snd_prod E₁ E₂
  change
    ((QuillenQ.homMk (mapRoof p₁ (prodRoof R₁ R₂)),
      QuillenQ.homMk (mapRoof p₂ (prodRoof R₁ R₂))) :
        (QuillenQ.mkObj E₁ X₁, QuillenQ.mkObj E₂ X₂) ⟶
          (QuillenQ.mkObj E₁ Y₁, QuillenQ.mkObj E₂ Y₂)) =
      𝟙 (QuillenQ.mkObj E₁ X₁, QuillenQ.mkObj E₂ X₂) ≫
        (QuillenQ.homMk R₁, QuillenQ.homMk R₂) ≫
          𝟙 (QuillenQ.mkObj E₁ Y₁, QuillenQ.mkObj E₂ Y₂)
  rw [Category.id_comp, Category.comp_id]
  exact Prod.ext
    ((QuillenQ.homMk_eq_homMk_iff _ _).mpr ⟨QuillenRoof.Iso.refl R₁⟩)
    ((QuillenQ.homMk_eq_homMk_iff _ _).mpr ⟨QuillenRoof.Iso.refl R₂⟩)

/-- **Product equivalence for the Quillen `Q`-construction**: for exact structures `E₁` on `C₁` and
`E₂` on `C₂`, `QuillenQ (E₁.prod E₂)` is canonically equivalent to `QuillenQ E₁ × QuillenQ E₂`. -/
@[expose, simps]
def quillenQProdEquivalence (E₁ : TauCeti.ExactStructure C₁) (E₂ : TauCeti.ExactStructure C₂) :
    QuillenQ (E₁.prod E₂) ≌ QuillenQ E₁ × QuillenQ E₂ where
  functor := quillenQProdFunctor E₁ E₂
  inverse := quillenQProdInverse E₁ E₂
  unitIso :=
    NatIso.ofComponents
      (fun X ↦ CategoryTheory.Iso.refl X)
      (fun {X Y} f ↦ by
        rcases X with ⟨⟨X₁, X₂⟩⟩
        rcases Y with ⟨⟨Y₁, Y₂⟩⟩
        refine Quotient.inductionOn f fun R ↦ ?_
        let p₁ := TauCeti.ExactStructure.isConflationExact_fst_prod E₁ E₂
        let p₂ := TauCeti.ExactStructure.isConflationExact_snd_prod E₁ E₂
        change QuillenQ.homMk R ≫ 𝟙 (QuillenQ.mkObj (E₁.prod E₂) (Y₁, Y₂)) =
          𝟙 (QuillenQ.mkObj (E₁.prod E₂) (X₁, X₂)) ≫
            QuillenQ.homMk (prodRoof (mapRoof p₁ R) (mapRoof p₂ R))
        rw [Category.comp_id, Category.id_comp, QuillenQ.homMk_eq_homMk_iff]
        exact ⟨QuillenRoof.Iso.refl R⟩)
  counitIso :=
    NatIso.ofComponents
      (fun Y ↦ CategoryTheory.Iso.refl Y)
      (fun {X Y} f ↦ by
        rcases X with ⟨⟨X₁⟩, ⟨X₂⟩⟩
        rcases Y with ⟨⟨Y₁⟩, ⟨Y₂⟩⟩
        rcases f with ⟨f₁, f₂⟩
        refine Quotient.inductionOn₂ f₁ f₂ fun R₁ R₂ ↦ ?_
        let p₁ := TauCeti.ExactStructure.isConflationExact_fst_prod E₁ E₂
        let p₂ := TauCeti.ExactStructure.isConflationExact_snd_prod E₁ E₂
        change
          ((QuillenQ.homMk (mapRoof p₁ (prodRoof R₁ R₂)),
            QuillenQ.homMk (mapRoof p₂ (prodRoof R₁ R₂))) :
              (QuillenQ.mkObj E₁ X₁, QuillenQ.mkObj E₂ X₂) ⟶
                (QuillenQ.mkObj E₁ Y₁, QuillenQ.mkObj E₂ Y₂)) ≫
            𝟙 (QuillenQ.mkObj E₁ Y₁, QuillenQ.mkObj E₂ Y₂) =
          𝟙 (QuillenQ.mkObj E₁ X₁, QuillenQ.mkObj E₂ X₂) ≫
            (QuillenQ.homMk R₁, QuillenQ.homMk R₂)
        rw [Category.comp_id, Category.id_comp]
        exact Prod.ext
          ((QuillenQ.homMk_eq_homMk_iff _ _).mpr ⟨QuillenRoof.Iso.refl R₁⟩)
          ((QuillenQ.homMk_eq_homMk_iff _ _).mpr ⟨QuillenRoof.Iso.refl R₂⟩))
  functor_unitIso_comp X := by
    change (quillenQProdFunctor E₁ E₂).map (𝟙 X) ≫
        𝟙 ((quillenQProdFunctor E₁ E₂).obj X) =
      𝟙 ((quillenQProdFunctor E₁ E₂).obj X)
    rw [(quillenQProdFunctor E₁ E₂).map_id X, Category.comp_id]

end ProductEquivalence

end PaperLib.Algebra.KTheory.FunctorNerve
