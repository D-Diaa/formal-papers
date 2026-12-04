module

public import PaperLib.MeasureTheory.Constructions.QuasiBorel.FunctionSpace
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.MeasureTheory.Category.MeasCat
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.MeasurableSpace.Card

/-!
# The Category `QuasiBorelCat`, Cartesian Closedness, Adjunction with `MeasCat`, and Witnesses

This module constructs the complete, cocomplete, symmetric Cartesian closed category
`PaperLib.MeasureTheory.QuasiBorelCat` of quasi-Borel spaces and quasi-Borel morphisms, connects it
to `MeasCat` via the canonical adjunction `sigmaFunctor ⊣ borelQbsFunctor`, proves full faithfulness
of the Borel embedding on standard Borel spaces, and establishes strict lattice and Borel separation
witnesses on `ℝ`:

1. **Category `QuasiBorelCat.{u}`**: `Category`, `ConcreteCategory`, `isoOfQbsEquiv`,
   `qbsEquivOfIso`, and well-pointedness (`Faithful (coyoneda.obj (Opposite.op (𝟙_ _)))`).
2. **Completeness & cocompleteness**: `HasLimits`, `HasColimits`, `PreservesLimits`, and
   `PreservesColimits` for `forget QuasiBorelCat` by lifting limits/colimits from `Type u` via
   `iInf` of `induced` and `iSup` of `coinduced` structures.
3. **Symmetric Cartesian closedness**: `CartesianMonoidalCategory`, `BraidedCategory`,
   `SymmetricCategory`, `MonoidalClosed` via `QbsHom X -`, and `curryIso`.
4. **Adjunction with `MeasCat` and standard Borel full faithfulness**: `qbsSigma`,
   `sigmaFunctor : QuasiBorelCat.{u} ⥤ MeasCat.{u}`,
   `borelQbsFunctor : MeasCat.{u} ⥤ QuasiBorelCat.{u}`, `sigmaBorelQbsAdjunction`,
   `measurable_iff_isQbsHom_of_standardBorel`, and `sigma_borelQbs_eq_of_standardBorel`.
5. **Strict separation witnesses**: `exists_not_measurableSet_real`,
   `qbsBot_lt_borelQbs_real`, and `borelQbs_real_lt_top`, proved via separating maps on `ℝ`
   distinguishing `borelQbs ℝ` from `⊥` and `⊤`.

## Main definitions

* `PaperLib.MeasureTheory.QuasiBorelCat`, `PaperLib.MeasureTheory.QuasiBorelCat.Hom`,
  `PaperLib.MeasureTheory.QuasiBorelCat.instCategory`,
  `PaperLib.MeasureTheory.QuasiBorelCat.instConcreteCategory`,
  `PaperLib.MeasureTheory.QuasiBorelCat.isoOfQbsEquiv`,
  `PaperLib.MeasureTheory.QuasiBorelCat.qbsEquivOfIso`.
* `PaperLib.MeasureTheory.QuasiBorelCat.coneQbs`,
  `PaperLib.MeasureTheory.QuasiBorelCat.coconeQbs`,
  `PaperLib.MeasureTheory.QuasiBorelCat.instHasLimits`,
  `PaperLib.MeasureTheory.QuasiBorelCat.instHasColimits`,
  `PaperLib.MeasureTheory.QuasiBorelCat.instCartesianMonoidalCategory`,
  `PaperLib.MeasureTheory.QuasiBorelCat.instSymmetricCategory`,
  `PaperLib.MeasureTheory.QuasiBorelCat.ihomFunctor`,
  `PaperLib.MeasureTheory.QuasiBorelCat.instMonoidalClosed`,
  `PaperLib.MeasureTheory.QuasiBorelCat.curryIso`.
* `PaperLib.MeasureTheory.qbsSigma`, `PaperLib.MeasureTheory.sigmaFunctor`,
  `PaperLib.MeasureTheory.borelQbsFunctor`, `PaperLib.MeasureTheory.sigmaBorelQbsAdjunction`.

## Main results

* `PaperLib.MeasureTheory.QuasiBorelCat.instPreservesLimits`,
  `PaperLib.MeasureTheory.QuasiBorelCat.instPreservesColimits`,
  `PaperLib.MeasureTheory.QuasiBorelCat.instFaithfulCoyonedaTensorUnit`: limit/colimit preservation
  and well-pointedness of `QuasiBorelCat`.
* `PaperLib.MeasureTheory.measurableSet_qbsSigma_iff`,
  `PaperLib.MeasureTheory.measurable_qbsSigma_of_isQbsHom`,
  `PaperLib.MeasureTheory.isQbsHom_borelQbs_iff_measurable_qbsSigma`: measurable sets and
  adjunction bijection for `qbsSigma`.
* `PaperLib.MeasureTheory.measurable_iff_isQbsHom_of_standardBorel`,
  `PaperLib.MeasureTheory.sigma_borelQbs_eq_of_standardBorel`: full faithfulness on standard Borel
  spaces and recovery of the Borel σ-algebra.
* `PaperLib.MeasureTheory.exists_not_measurableSet_real`,
  `PaperLib.MeasureTheory.qbsBot_lt_borelQbs_real`,
  `PaperLib.MeasureTheory.borelQbs_real_lt_top`: strict separation witnesses on `ℝ`.

## References

* Chris Heunen, Ohad Kammar, Sam Staton, and Hongseok Yang, *A Convenient Category for Higher-Order
  Probability Theory*, LICS 2017, `doi:10.1109/lics.2017.8005137`.
* Olav Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`.
* Alexander S. Kechris, *Classical Descriptive Set Theory*, GTM 156, Springer, 1995,
  `doi:10.1007/978-1-4612-4190-4`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Function Set
open MeasureTheory

namespace PaperLib.MeasureTheory

universe u v w

/-! ### 1. Category `QuasiBorelCat` of Quasi-Borel Spaces -/

/-- The category of quasi-Borel spaces and quasi-Borel morphisms. -/
structure QuasiBorelCat : Type (u + 1) where
  /-- Construct an object of `QuasiBorelCat` from a type and a `QuasiBorelSpace` instance. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The quasi-Borel structure on `carrier`. -/
  [str : QuasiBorelSpace carrier]

attribute [instance] QuasiBorelCat.str

namespace QuasiBorelCat

/-- Coercion from an object of `QuasiBorelCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort QuasiBorelCat.{u} (Type u) := ⟨QuasiBorelCat.carrier⟩

attribute [coe] QuasiBorelCat.carrier

/-- Default inhabited object `ULift (Fin 2)` in `QuasiBorelCat.{u}`. -/
instance instInhabited : Inhabited QuasiBorelCat.{u} :=
  ⟨@of (ULift.{u} (Fin 2)) ⊥⟩

/-- The carrier of `QuasiBorelCat.of X` is `X`. -/
@[simp]
theorem coe_of (X : Type u) [QuasiBorelSpace X] : (of X : Type u) = X := rfl

/-- Applying `QuasiBorelCat.of` to the carrier of `X : QuasiBorelCat` recovers `X`. -/
@[simp]
theorem of_carrier (X : QuasiBorelCat.{u}) : of X = X := rfl

/-- Wrapper for morphisms in `QuasiBorelCat.{u}` around bundled `QbsHom X Y`. -/
@[ext]
structure Hom (X Y : QuasiBorelCat.{u}) where
  /-- Internal constructor wrapping a `QbsHom`. -/
  _mkInternal ::
  /-- Underlying bundled quasi-Borel morphism. -/
  hom' : QbsHom X Y

/-- Category instance on `QuasiBorelCat.{u}`. -/
instance instCategory : Category QuasiBorelCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨QbsHom.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category instance on `QuasiBorelCat.{u}` over `QbsHom`. -/
instance instConcreteCategory : ConcreteCategory.{u} QuasiBorelCat (fun X Y ↦ QbsHom X Y) where
  hom := Hom.hom'
  ofHom f := ⟨f⟩

/-- Convert a morphism in `QuasiBorelCat` into a bundled `QbsHom`. -/
abbrev Hom.hom {X Y : QuasiBorelCat.{u}} (f : Hom X Y) :=
  ConcreteCategory.hom (C := QuasiBorelCat) f

/-- Lift a bundled `QbsHom` to a morphism in `QuasiBorelCat`. -/
abbrev ofHom {X Y : Type u} [QuasiBorelSpace X] [QuasiBorelSpace Y] (f : QbsHom X Y) :
    of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := QuasiBorelCat) f

/-- Underlying `QbsHom` of `𝟙 X`. -/
@[simp]
theorem hom_id {X : QuasiBorelCat.{u}} : (𝟙 X : X ⟶ X).hom = QbsHom.id X := rfl

/-- Underlying `QbsHom` of `f ≫ g`. -/
@[simp]
theorem hom_comp {X Y Z : QuasiBorelCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Morphism extensionality via underlying `QbsHom`. -/
theorem hom_ext {X Y : QuasiBorelCat.{u}} {f g : X ⟶ Y} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

/-- Pointwise morphism extensionality in `QuasiBorelCat`. -/
@[ext]
theorem ext {X Y : QuasiBorelCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

/-- `ofHom (QbsHom.id X)` is `𝟙 (of X)`. -/
@[simp]
theorem ofHom_id {X : Type u} [QuasiBorelSpace X] : ofHom (QbsHom.id X) = 𝟙 (of X) := rfl

/-- `ofHom (g.comp f)` is `ofHom f ≫ ofHom g`. -/
@[simp]
theorem ofHom_comp {X Y Z : Type u} [QuasiBorelSpace X] [QuasiBorelSpace Y] [QuasiBorelSpace Z]
    (f : QbsHom X Y) (g : QbsHom Y Z) : ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

/-- Pointwise evaluation of `ofHom f`. -/
theorem ofHom_apply {X Y : Type u} [QuasiBorelSpace X] [QuasiBorelSpace Y]
    (f : QbsHom X Y) (x : X) : (ofHom f) x = f x := rfl

/-- Convert a quasi-Borel equivalence `X ≃ᵩ Y` to a categorical isomorphism `X ≅ Y`. -/
@[expose]
def isoOfQbsEquiv {X Y : QuasiBorelCat.{u}} (e : X ≃ᵩ Y) : X ≅ Y where
  hom := ofHom e.toQbsHom
  inv := ofHom e.symm.toQbsHom
  hom_inv_id := ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := ext fun y ↦ e.apply_symm_apply y

/-- Convert a categorical isomorphism `X ≅ Y` in `QuasiBorelCat` to `X ≃ᵩ Y`. -/
@[expose]
def qbsEquivOfIso {X Y : QuasiBorelCat.{u}} (e : X ≅ Y) : X ≃ᵩ Y where
  val :=
    { toFun := e.hom
      invFun := e.inv
      left_inv x := ConcreteCategory.congr_hom e.hom_inv_id x
      right_inv y := ConcreteCategory.congr_hom e.inv_hom_id y }
  property := ⟨e.hom.hom.isQbsHom, e.inv.hom.isQbsHom⟩

/-- Forward evaluation of `(isoOfQbsEquiv e).hom`. -/
@[simp]
theorem isoOfQbsEquiv_hom_apply {X Y : QuasiBorelCat.{u}} (e : X ≃ᵩ Y) (x : X) :
    (isoOfQbsEquiv e).hom x = e x := rfl

/-- Inverse evaluation of `(isoOfQbsEquiv e).inv`. -/
@[simp]
theorem isoOfQbsEquiv_inv_apply {X Y : QuasiBorelCat.{u}} (e : X ≃ᵩ Y) (y : Y) :
    (isoOfQbsEquiv e).inv y = e.symm y := rfl

/-- Forward evaluation of `qbsEquivOfIso e`. -/
@[simp]
theorem qbsEquivOfIso_apply {X Y : QuasiBorelCat.{u}} (e : X ≅ Y) (x : X) :
    qbsEquivOfIso e x = e.hom x := rfl

/-- Inverse evaluation of `qbsEquivOfIso e`. -/
@[simp]
theorem qbsEquivOfIso_symm_apply {X Y : QuasiBorelCat.{u}} (e : X ≅ Y) (y : Y) :
    (qbsEquivOfIso e).symm y = e.inv y := rfl

/-! ### 2. Completeness and Cocompleteness of `QuasiBorelCat` -/

section Limits

variable {J : Type v} [Category.{w} J] {F : J ⥤ QuasiBorelCat.{u}}

/-- Induced quasi-Borel structure on the vertex of a cone `c` for `F ⋙ forget QuasiBorelCat`. -/
@[expose, instance_reducible]
def coneQbs (c : Cone (F ⋙ forget QuasiBorelCat)) : QuasiBorelSpace c.pt :=
  ⨅ j, @QuasiBorelSpace.induced (F.obj j) c.pt (F.obj j).str (c.π.app j)

/-- Lift a cone `c` for `F ⋙ forget QuasiBorelCat` to a cone for `F`. -/
@[expose]
def coneOfConeForget (c : Cone (F ⋙ forget QuasiBorelCat)) : Cone F where
  pt := @of c.pt (coneQbs c)
  π :=
    { app j := @ofHom c.pt (F.obj j) (coneQbs c) (F.obj j).str
        (@QbsHom.mk c.pt (F.obj j) (coneQbs c) (F.obj j).str (c.π.app j) fun α hα ↦
          (@QuasiBorelSpace.isRandom_induced_iff (F.obj j) c.pt (F.obj j).str
            (c.π.app j) α).mp ((isRandom_iInf_iff.mp hα) j))
      naturality _ _ φ := ext fun x ↦ ConcreteCategory.congr_hom (c.π.naturality φ) x }

/-- A limit cone for `F ⋙ forget QuasiBorelCat` lifts to a limit cone for `F`. -/
@[expose]
def isLimitConeOfForget (c : Cone (F ⋙ forget QuasiBorelCat)) (hc : IsLimit c) :
    IsLimit (coneOfConeForget c) where
  lift s := @ofHom s.pt c.pt s.pt.str (coneQbs c)
    (@QbsHom.mk s.pt c.pt s.pt.str (coneQbs c) (hc.lift ((forget QuasiBorelCat).mapCone s))
      fun α hα ↦ by
        change @IsRandom c.pt (⨅ j, _) _
        rw [isRandom_iInf_iff]; intro j
        rw [@QuasiBorelSpace.isRandom_induced_iff (F.obj j) c.pt (F.obj j).str (c.π.app j)]
        have hfac : (c.π.app j : c.pt → F.obj j) ∘ hc.lift ((forget QuasiBorelCat).mapCone s) =
            s.π.app j := funext fun x ↦
          ConcreteCategory.congr_hom (hc.fac ((forget QuasiBorelCat).mapCone s) j) x
        rw [← Function.comp_assoc, hfac]
        exact (s.π.app j).hom.isQbsHom hα)
  fac s j := ext fun x ↦ ConcreteCategory.congr_hom (hc.fac ((forget QuasiBorelCat).mapCone s) j) x
  uniq s m hm := ext fun x ↦ ConcreteCategory.congr_hom
    (hc.uniq ((forget QuasiBorelCat).mapCone s) ((forget QuasiBorelCat).map m) fun j ↦
      congrArg (forget QuasiBorelCat).map (hm j)) x

/-- `QuasiBorelCat.{u}` has all limits of any `u`-small shape `J`. -/
instance instHasLimitsOfShape (J : Type v) [Category.{w} J] [Small.{u} J] :
    HasLimitsOfShape J QuasiBorelCat.{u} where
  has_limit F := ⟨⟨_, isLimitConeOfForget _ (limit.isLimit (F ⋙ forget QuasiBorelCat))⟩⟩

/-- `QuasiBorelCat.{u}` has all limits of size `(w, v)` whenever `UnivLE.{v, u}`. -/
instance instHasLimitsOfSize [UnivLE.{v, u}] : HasLimitsOfSize.{w, v} QuasiBorelCat.{u} where

/-- `QuasiBorelCat.{u}` is complete. -/
instance instHasLimits : HasLimits QuasiBorelCat.{u} := instHasLimitsOfSize.{u, u, u}

/-- The forgetful functor `forget QuasiBorelCat` preserves all small limits. -/
instance instPreservesLimitsOfSize [UnivLE.{v, u}] :
    PreservesLimitsOfSize.{w, v} (forget QuasiBorelCat : QuasiBorelCat.{u} ⥤ Type u) where
  preservesLimitsOfShape :=
    { preservesLimit := fun {F} ↦
        preservesLimit_of_preserves_limit_cone
          (isLimitConeOfForget _ (limit.isLimit (F ⋙ forget QuasiBorelCat)))
          ((limit.isLimit (F ⋙ forget QuasiBorelCat)).ofIsoLimit
            (Cone.ext (Iso.refl _) fun _ ↦ rfl)) }

/-- The forgetful functor `forget QuasiBorelCat` preserves all limits. -/
instance instPreservesLimits :
    PreservesLimits (forget QuasiBorelCat : QuasiBorelCat.{u} ⥤ Type u) :=
  instPreservesLimitsOfSize.{u, u, u}

end Limits

section Colimits

variable {J : Type v} [Category.{w} J] {F : J ⥤ QuasiBorelCat.{u}}

/-- Coinduced quasi-Borel structure on the vertex of a cocone `c` for `F ⋙ forget QuasiBorelCat`.
-/
@[expose, instance_reducible]
def coconeQbs (c : Cocone (F ⋙ forget QuasiBorelCat)) : QuasiBorelSpace c.pt :=
  ⨆ j, @QuasiBorelSpace.coinduced (F.obj j) c.pt (F.obj j).str (c.ι.app j)

/-- Lift a cocone `c` for `F ⋙ forget QuasiBorelCat` to a cocone for `F`. -/
@[expose]
def coconeOfCoconeForget (c : Cocone (F ⋙ forget QuasiBorelCat)) : Cocone F where
  pt := @of c.pt (coconeQbs c)
  ι :=
    { app j := @ofHom (F.obj j) c.pt (F.obj j).str (coconeQbs c)
        (@QbsHom.mk (F.obj j) c.pt (F.obj j).str (coconeQbs c) (c.ι.app j) fun α hα ↦
          QuasiBorelSpace.le_iff.mp
            (le_iSup (fun k ↦ @QuasiBorelSpace.coinduced (F.obj k) c.pt (F.obj k).str
              (c.ι.app k)) j) _
            (@QuasiBorelSpace.isRandom_comp_coinduced (F.obj j) c.pt (F.obj j).str (c.ι.app j)
              α hα))
      naturality _ _ φ := ext fun x ↦ ConcreteCategory.congr_hom (c.ι.naturality φ) x }

/-- A colimit cocone for `F ⋙ forget QuasiBorelCat` lifts to a colimit cocone for `F`. -/
@[expose]
def isColimitCoconeOfForget (c : Cocone (F ⋙ forget QuasiBorelCat)) (hc : IsColimit c) :
    IsColimit (coconeOfCoconeForget c) where
  desc s := @ofHom c.pt s.pt (coconeQbs c) s.pt.str
    (@QbsHom.mk c.pt s.pt (coconeQbs c) s.pt.str (hc.desc ((forget QuasiBorelCat).mapCocone s))
      (by
        change coconeQbs c ≤ @QuasiBorelSpace.induced s.pt c.pt s.pt.str _
        refine iSup_le fun j ↦
          (@QuasiBorelSpace.coinduced_le_iff (F.obj j) c.pt (F.obj j).str (c.ι.app j) _).mpr
            fun α hα ↦ ?_
        rw [@QuasiBorelSpace.isRandom_induced_iff s.pt c.pt s.pt.str]
        have hfac : hc.desc ((forget QuasiBorelCat).mapCocone s) ∘ (c.ι.app j : F.obj j → c.pt) =
            s.ι.app j := funext fun x ↦
          ConcreteCategory.congr_hom (hc.fac ((forget QuasiBorelCat).mapCocone s) j) x
        rw [← Function.comp_assoc, hfac]
        exact (s.ι.app j).hom.isQbsHom hα))
  fac s j := ext fun x ↦
    ConcreteCategory.congr_hom (hc.fac ((forget QuasiBorelCat).mapCocone s) j) x
  uniq s m hm := ext fun x ↦ ConcreteCategory.congr_hom
    (hc.uniq ((forget QuasiBorelCat).mapCocone s) ((forget QuasiBorelCat).map m) fun j ↦
      congrArg (forget QuasiBorelCat).map (hm j)) x

/-- `QuasiBorelCat.{u}` has all colimits of any `u`-small shape `J`. -/
instance instHasColimitsOfShape (J : Type v) [Category.{w} J] [Small.{u} J] :
    HasColimitsOfShape J QuasiBorelCat.{u} where
  has_colimit F := ⟨⟨_, isColimitCoconeOfForget _ (colimit.isColimit (F ⋙ forget QuasiBorelCat))⟩⟩

/-- `QuasiBorelCat.{u}` has all colimits of size `(w, v)` whenever `UnivLE.{v, u}`. -/
instance instHasColimitsOfSize [UnivLE.{v, u}] : HasColimitsOfSize.{w, v} QuasiBorelCat.{u} where

/-- `QuasiBorelCat.{u}` is cocomplete. -/
instance instHasColimits : HasColimits QuasiBorelCat.{u} := instHasColimitsOfSize.{u, u, u}

/-- The forgetful functor `forget QuasiBorelCat` preserves all small colimits. -/
instance instPreservesColimitsOfSize [UnivLE.{v, u}] :
    PreservesColimitsOfSize.{w, v} (forget QuasiBorelCat : QuasiBorelCat.{u} ⥤ Type u) where
  preservesColimitsOfShape :=
    { preservesColimit := fun {F} ↦
        preservesColimit_of_preserves_colimit_cocone
          (isColimitCoconeOfForget _ (colimit.isColimit (F ⋙ forget QuasiBorelCat)))
          ((colimit.isColimit (F ⋙ forget QuasiBorelCat)).ofIsoColimit
            (Cocone.ext (Iso.refl _) fun _ ↦ rfl)) }

/-- The forgetful functor `forget QuasiBorelCat` preserves all colimits. -/
instance instPreservesColimits :
    PreservesColimits (forget QuasiBorelCat : QuasiBorelCat.{u} ⥤ Type u) :=
  instPreservesColimitsOfSize.{u, u, u}

end Colimits

/-! ### 3. Symmetric Cartesian Closed Structure and Well-Pointedness -/

section CartesianClosed

/-- Chosen terminal limit cone in `QuasiBorelCat.{u}` given by `PUnit.{u + 1}` with `⊤`. -/
@[expose]
def terminalLimitCone : LimitCone (Functor.empty.{0} QuasiBorelCat.{u}) where
  cone := asEmptyCone (@of PUnit.{u + 1} ⊤)
  isLimit :=
    { lift s := @ofHom s.pt PUnit.{u + 1} s.pt.str ⊤
        (@QbsHom.mk s.pt PUnit.{u + 1} s.pt.str ⊤ (fun _ ↦ PUnit.unit)
          (@isQbsHom_top s.pt PUnit.{u + 1} s.pt.str _))
      fac _ j := j.as.elim
      uniq _ _ _ := ext fun _ ↦ rfl }

/-- Chosen binary product limit cone in `QuasiBorelCat.{u}` given by `of (X × Y)`. -/
@[expose]
def binaryProductLimitCone (X Y : QuasiBorelCat.{u}) : LimitCone (pair X Y) where
  cone := BinaryFan.mk (P := of (X × Y)) (ofHom QbsHom.fst) (ofHom QbsHom.snd)
  isLimit := BinaryFan.IsLimit.mk _
    (fun f g ↦ ofHom (QbsHom.prodMk f.hom g.hom))
    (fun _ _ ↦ ext fun _ ↦ rfl)
    (fun _ _ ↦ ext fun _ ↦ rfl)
    (fun _ _ _ hf hg ↦ ext fun x ↦ Prod.ext
      (ConcreteCategory.congr_hom hf x) (ConcreteCategory.congr_hom hg x))

/-- Chosen finite products equip `QuasiBorelCat.{u}` with a `CartesianMonoidalCategory` structure.
-/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory QuasiBorelCat.{u} :=
  CartesianMonoidalCategory.ofChosenFiniteProducts terminalLimitCone binaryProductLimitCone

/-- Braided monoidal structure on `QuasiBorelCat.{u}`. -/
instance instBraidedCategory : BraidedCategory QuasiBorelCat.{u} :=
  .ofCartesianMonoidalCategory

/-- Symmetric monoidal structure on `QuasiBorelCat.{u}`. -/
instance instSymmetricCategory : SymmetricCategory QuasiBorelCat.{u} :=
  CartesianMonoidalCategory.toSymmetricCategory

/-- The tensor product `X ⊗ Y` in `QuasiBorelCat.{u}` is `of (X × Y)`. -/
theorem tensorObj_def (X Y : QuasiBorelCat.{u}) : X ⊗ Y = of (X × Y) := rfl

/-- The tensor unit `𝟙_ QuasiBorelCat.{u}` is `of PUnit.{u + 1}`. -/
theorem tensorUnit_def : 𝟙_ QuasiBorelCat.{u} = @of PUnit.{u + 1} ⊤ := rfl

/-- `QuasiBorelCat.{u}` is well-pointed: `coyoneda.obj (Opposite.op (𝟙_ _))` is faithful. -/
instance instFaithfulCoyonedaTensorUnit :
    (coyoneda.obj (Opposite.op (𝟙_ QuasiBorelCat.{u}))).Faithful where
  map_injective {X Y} f g h := ext fun x ↦ by
    let px : 𝟙_ QuasiBorelCat.{u} ⟶ X :=
      @ofHom PUnit.{u + 1} X ⊤ X.str (@QbsHom.const PUnit.{u + 1} X ⊤ X.str x)
    exact ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ px) h) PUnit.unit

/-- Internal hom functor `QbsHom X - : QuasiBorelCat.{u} ⥤ QuasiBorelCat.{u}`. -/
@[expose]
def ihomFunctor (X : QuasiBorelCat.{u}) : QuasiBorelCat.{u} ⥤ QuasiBorelCat.{u} where
  obj Y := of (QbsHom X Y)
  map f := ofHom (QbsHom.postcomp f.hom)
  map_id _ := ext fun _ ↦ QbsHom.ext fun _ ↦ rfl
  map_comp _ _ := ext fun _ ↦ QbsHom.ext fun _ ↦ rfl

/-- Adjunction `tensorLeft X ⊣ ihomFunctor X` in `QuasiBorelCat.{u}`. -/
@[expose]
def tensorLeftAdjunction (X : QuasiBorelCat.{u}) : tensorLeft X ⊣ ihomFunctor X where
  unit :=
    { app _ := ofHom (QbsHom.prodMk QbsHom.snd QbsHom.fst).curry
      naturality _ _ _ := ext fun _ ↦ QbsHom.ext fun _ ↦ rfl }
  counit :=
    { app _ := ofHom (QbsHom.evalProd.comp (QbsHom.prodMk QbsHom.snd QbsHom.fst))
      naturality _ _ _ := ext fun _ ↦ rfl }
  left_triangle_components _ := ext fun ⟨_, _⟩ ↦ rfl
  right_triangle_components _ := ext fun _ ↦ QbsHom.ext fun _ ↦ rfl

/-- `QuasiBorelCat.{u}` is Cartesian closed (`MonoidalClosed`). -/
instance instMonoidalClosed : MonoidalClosed QuasiBorelCat.{u} :=
  MonoidalClosed.mk fun X ↦ Closed.mk (ihomFunctor X) (tensorLeftAdjunction X)

/-- Explicit categorical isomorphism identifying `(X ⊗ Y) ⟶[QuasiBorelCat] Z` with
`X ⟶[QuasiBorelCat] (Y ⟶[QuasiBorelCat] Z)`. -/
@[expose]
def curryIso (X Y Z : QuasiBorelCat.{u}) :
    (ihomFunctor (X ⊗ Y)).obj Z ≅ (ihomFunctor X).obj ((ihomFunctor Y).obj Z) :=
  isoOfQbsEquiv QbsHom.curryQbsEquiv

end CartesianClosed

end QuasiBorelCat

/-! ### 4. Adjunction with `MeasCat` and Full Faithfulness on Standard Borel Spaces -/

section MeasCatAdjunction

/-- The canonical σ-algebra `qbsSigma X` on a quasi-Borel space `X`: a set `s ⊆ X` is measurable
iff `α ⁻¹' s` is Borel measurable in `ℝ` for every random element `α : ℝ → X`. -/
@[expose, instance_reducible]
def qbsSigma (X : Type*) [QuasiBorelSpace X] : MeasurableSpace X where
  MeasurableSet' s := ∀ α : ℝ → X, IsRandom α → MeasurableSet (α ⁻¹' s)
  measurableSet_empty _ _ := MeasurableSet.empty
  measurableSet_compl _ hs α hα := (hs α hα).compl
  measurableSet_iUnion _ hs α hα := by
    rw [Set.preimage_iUnion]
    exact MeasurableSet.iUnion fun i ↦ hs i α hα

/-- Characterization of measurable sets in `qbsSigma X`. -/
theorem measurableSet_qbsSigma_iff {X : Type*} [QuasiBorelSpace X] {s : Set X} :
    MeasurableSet[qbsSigma X] s ↔ ∀ α : ℝ → X, IsRandom α → MeasurableSet (α ⁻¹' s) :=
  Iff.rfl

/-- A quasi-Borel morphism `f : X → Y` is measurable with respect to `qbsSigma X` and `qbsSigma Y`.
-/
theorem measurable_qbsSigma_of_isQbsHom {X Y : Type*} [QuasiBorelSpace X] [QuasiBorelSpace Y]
    {f : X → Y} (hf : IsQbsHom f) : Measurable[qbsSigma X, qbsSigma Y] f :=
  fun _ hs α hα ↦ Set.preimage_comp.symm ▸ hs (f ∘ α) (hf hα)

/-- The canonical adjunction bijection between quasi-Borel morphisms into `borelQbs Y` and
measurable maps out of `qbsSigma X`. -/
theorem isQbsHom_borelQbs_iff_measurable_qbsSigma {X Y : Type*} [QuasiBorelSpace X]
    [mY : MeasurableSpace Y] {f : X → Y} :
    @IsQbsHom X Y ‹_› (borelQbs Y) f ↔ @Measurable X Y (qbsSigma X) mY f :=
  ⟨fun hf _ hs _ hα ↦ Set.preimage_comp.symm ▸ (hf hα) hs,
    fun hf _ hα _ hs ↦ Set.preimage_comp ▸ hf hs _ hα⟩

/-- Functor `sigmaFunctor : QuasiBorelCat.{u} ⥤ MeasCat.{u}` equipping each quasi-Borel space
with its canonical σ-algebra `qbsSigma`. -/
@[expose]
def sigmaFunctor : QuasiBorelCat.{u} ⥤ MeasCat.{u} where
  obj X := @MeasCat.of X (qbsSigma X)
  map f := ⟨f, measurable_qbsSigma_of_isQbsHom f.hom.isQbsHom⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- Functor `borelQbsFunctor : MeasCat.{u} ⥤ QuasiBorelCat.{u}` sending each measurable space to
its Borel quasi-Borel space `borelQbs`. -/
@[expose]
def borelQbsFunctor : MeasCat.{u} ⥤ QuasiBorelCat.{u} where
  obj X := @QuasiBorelCat.of X (borelQbs X)
  map f := @QuasiBorelCat.ofHom _ _ (borelQbs _) (borelQbs _)
    ⟨f.1, isQbsHom_borelQbs_of_measurable f.2⟩
  map_id _ := QuasiBorelCat.ext fun _ ↦ rfl
  map_comp _ _ := QuasiBorelCat.ext fun _ ↦ rfl

/-- **Adjunction `sigmaFunctor ⊣ borelQbsFunctor`** between `QuasiBorelCat.{u}` and `MeasCat.{u}`.
-/
@[expose]
def sigmaBorelQbsAdjunction : sigmaFunctor.{u} ⊣ borelQbsFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := @QuasiBorelCat.ofHom X Y X.str (borelQbs Y)
            ⟨f.1, (@isQbsHom_borelQbs_iff_measurable_qbsSigma X Y X.str Y.str f.1).mpr f.2⟩
          invFun f := ⟨f,
            (@isQbsHom_borelQbs_iff_measurable_qbsSigma X Y X.str Y.str f).mp f.hom.isQbsHom⟩
          left_inv _ := Subtype.ext rfl
          right_inv _ := QuasiBorelCat.ext fun _ ↦ rfl }
      homEquiv_naturality_left_symm _ _ := Subtype.ext rfl
      homEquiv_naturality_right _ _ := QuasiBorelCat.ext fun _ ↦ rfl }

/-- **Standard Borel full faithfulness**: if `X` is a standard Borel space and `Y` is any measurable
space, a function `f : X → Y` is a quasi-Borel morphism `borelQbs X → borelQbs Y` iff it is
measurable. -/
theorem measurable_iff_isQbsHom_of_standardBorel {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] {f : X → Y} :
    Measurable f ↔ @IsQbsHom X Y (borelQbs X) (borelQbs Y) f := by
  refine ⟨isQbsHom_borelQbs_of_measurable, fun hf ↦ ?_⟩
  by_cases hX : Countable X
  · exact measurable_of_countable f
  · let e : X ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable hX
      (Set.countable_univ_iff.not.mp Cardinal.not_countable_real)
    have hcomp : Measurable (f ∘ e.symm) := by
      rw [measurable_iff_isQbsHom_borelQbs_real]
      intro α hα
      exact hf (e.symm.measurable.comp hα)
    have hfac : f = (f ∘ e.symm) ∘ e := funext fun x ↦ by simp
    rw [hfac]
    exact hcomp.comp e.measurable

/-- For any standard Borel space `X`, `qbsSigma (borelQbs X)` recovers the original σ-algebra. -/
theorem sigma_borelQbs_eq_of_standardBorel {X : Type*} [mX : MeasurableSpace X]
    [StandardBorelSpace X] : @qbsSigma X (borelQbs X) = mX := by
  refine le_antisymm ?_ (fun s hs _ hα ↦ hα hs)
  intro s hs
  classical
  let ind : X → Bool := fun x ↦ decide (x ∈ s)
  have hind_qbs : @IsQbsHom X Bool (borelQbs X) (borelQbs Bool) ind :=
    (@isQbsHom_borelQbs_iff_measurable_qbsSigma X Bool (borelQbs X) _ ind).mpr
      fun t _ α hα ↦ by
      have hset : ind ⁻¹' t =
          (if true ∈ t then s else ∅) ∪ (if false ∈ t then sᶜ else ∅) := by
        ext x; by_cases hx : x ∈ s <;> simp [ind, hx]
      rw [hset]
      have hpre_s : MeasurableSet (α ⁻¹' s) := hs α hα
      rw [Set.preimage_union]
      refine MeasurableSet.union ?_ ?_
      · split_ifs
        · exact hpre_s
        · exact MeasurableSet.empty
      · split_ifs
        · exact hpre_s.compl
        · exact MeasurableSet.empty
  have hind_meas : Measurable ind := measurable_iff_isQbsHom_of_standardBorel.mpr hind_qbs
  have hs_eq : s = ind ⁻¹' {true} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, ind, decide_eq_true_eq]
  rw [hs_eq]
  exact hind_meas (measurableSet_singleton true)

end MeasCatAdjunction

/-! ### 5. Separation and Non-Vacuity Witnesses on `ℝ` -/

section Witnesses

open Cardinal

/-- Existence of a non-Borel subset of `ℝ`, proved by comparing `#(borel ℝ) ≤ 𝔠 < 2 ^ 𝔠`. -/
theorem exists_not_measurableSet_real : ∃ s : Set ℝ, ¬ MeasurableSet s := by
  by_contra h
  push Not at h
  have hgen : #({s : Set ℝ | MeasurableSet s}) ≤ continuum := by
    have hborel : Real.measurableSpace =
        MeasurableSpace.generateFrom (⋃ a : ℚ, {Set.Iio (a : ℝ)}) := by
      change (inferInstance : MeasurableSpace ℝ) = _
      rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Iio_rat]
    have hcard_gen : #(⋃ a : ℚ, {Set.Iio (a : ℝ)}) ≤ continuum := by
      rw [Set.iUnion_singleton_eq_range]
      exact mk_range_le.trans (mk_le_aleph0.trans aleph0_le_continuum)
    have hbound := MeasurableSpace.cardinal_measurableSet_le_continuum hcard_gen
    rwa [← hborel] at hbound
  have huniv : ({s : Set ℝ | MeasurableSet s} : Set (Set ℝ)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr h
  rw [huniv, mk_univ, mk_set, mk_real] at hgen
  exact (cantor continuum).not_ge hgen

/-- On `ℝ`, the discrete quasi-Borel structure `⊥` is strictly finer than `borelQbs ℝ`, since
`id : ℝ → ℝ` is Borel measurable yet has uncountable range. -/
theorem qbsBot_lt_borelQbs_real : (⊥ : QuasiBorelSpace ℝ) < borelQbs ℝ := by
  refine lt_of_le_of_ne bot_le fun heq ↦ ?_
  have hid : @IsRandom ℝ ⊥ _root_.id := heq ▸ measurable_id
  obtain ⟨P, x, -, hP⟩ := isRandom_bot_iff.mp hid
  have hsub : (Set.univ : Set ℝ) ⊆ Set.range x := fun r _ ↦ ⟨P r, (hP r).symm⟩
  have hcnt : (Set.univ : Set ℝ).Countable := (Set.countable_range x).mono hsub
  exact not_countable_real hcnt

/-- On `ℝ`, `borelQbs ℝ` is strictly finer than the coarse quasi-Borel structure `⊤`, witnessed by
the indicator of any non-Borel subset of `ℝ`. -/
theorem borelQbs_real_lt_top : borelQbs ℝ < (⊤ : QuasiBorelSpace ℝ) := by
  refine lt_of_le_of_ne le_top fun heq ↦ ?_
  obtain ⟨s, hs⟩ := exists_not_measurableSet_real
  classical
  let α : ℝ → ℝ := fun r ↦ if r ∈ s then 1 else 0
  have hrand : @IsRandom ℝ (borelQbs ℝ) α := heq.symm ▸ isRandom_top α
  have hmeas : Measurable α := isRandom_borelQbs_iff.mp hrand
  have hs_eq : s = α ⁻¹' {1} := by
    ext r; simp only [Set.mem_preimage, Set.mem_singleton_iff, α]
    split_ifs with hr <;> simp [hr]
  exact hs (hs_eq ▸ hmeas (measurableSet_singleton 1))

end Witnesses

end PaperLib.MeasureTheory
