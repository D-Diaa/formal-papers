module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Limits.Basic
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Colimit.DirectLimit
public import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber

/-!
# Jointly Faithful Monoidal Upgrades, Internal Monoid Limits, and Colimits of Picard Groups

This module develops structural permanence of monoidal, braided, symmetric, and internal-monoid
structures under jointly faithful families, limits, and filtered colimits:

1. **Jointly faithful monoidal, braided, and symmetric upgrades**: extending Mathlib's
   single-functor `Monoidal.induced`, `BraidedCategory.ofFaithful`, and
   `SymmetricCategory.ofFaithful`, a jointly faithful family `F : ∀ i, C ⥤ D i` satisfying
   monoidal inducing data upgrades `C` to a `MonoidalCategory` in which each `F i` is strong
   monoidal (`Monoidal.inducedOfJointlyFaithful`), lifts candidate braidings to `BraidedCategory C`
   with each `F i` braided (`BraidedCategory.ofJointlyFaithful`), transfers symmetry
   (`SymmetricCategory.ofJointlyFaithful`), and upgrades lax braided functors into `C`
   (`Functor.LaxBraided.ofJointlyFaithful`).
2. **Limits of braided categories and internal monoid objects**: equipping the limit functor
   `Limits.lim : (J ⥤ C) ⥤ C` with `Limits.instLaxBraidedLim` whenever `C` is braided, inducing
   `MonObj (limit F)` (`Limits.monObjLimit`) and `IsCommMonObj (limit F)`
   (`Limits.isCommMonObjLimit`) from pointwise structures on `F : J ⥤ C` with `IsMonHom` on limit
   projections and lifts, together with nontrivial `Type 0` witnesses.
3. **Grothendieck–Bass filtered colimit preservation for Picard groups**: for any directed system
   of commutative semirings `(R i, f i j h)` over a nonempty directed preorder `ι`, the canonical
   homomorphism `CommRing.Pic.ofDirectLimit` induces a multiplicative isomorphism
   `CommRing.Pic.directLimitMulEquiv : DirectLimit (fun i ↦ CommRing.Pic (R i)) _ ≃*
   CommRing.Pic (DirectLimit R f)`. The proof splits invertible modules as ranges of idempotent
   matrices, commutes base change with idempotent-matrix ranges (`baseChangeRangeToLinEquiv`),
   identifies tensor products of idempotent ranges via Kronecker products (`rangeKroneckerEquiv`),
   and descends finite systems of polynomial equations along the filtered colimit, illustrated by
   both trivial (`ℤ`) and nontrivial (`ℤ[√-5]`) constant-system witnesses.

## Main declarations

* `CategoryTheory.Monoidal.inducedOfJointlyFaithful`,
  `CategoryTheory.Monoidal.fromInducedMonoidalOfJointlyFaithful`,
  `CategoryTheory.BraidedCategory.ofJointlyFaithful`,
  `CategoryTheory.Functor.Braided.ofJointlyFaithful`,
  `CategoryTheory.SymmetricCategory.ofJointlyFaithful`,
  `CategoryTheory.Functor.LaxBraided.ofJointlyFaithful`: jointly faithful monoidal, braided, and
  symmetric upgrades.
* `CategoryTheory.Limits.instLaxBraidedLim`, `CategoryTheory.Limits.monObjLimit`,
  `CategoryTheory.Limits.isCommMonObjLimit`, `CategoryTheory.Limits.instIsMonHomLimitπ`,
  `CategoryTheory.Limits.isMonHom_limit_lift`: lax braided limit functor and internal monoid /
  commutative monoid structures on limits.
* `CommRing.Pic.baseChangeRangeToLinEquiv`, `CommRing.Pic.rangeKroneckerEquiv`,
  `CommRing.Pic.exists_idempotent_matrix_linearEquiv`,
  `CommRing.Pic.range_toLin'_linearEquiv_self_iff`,
  `CommRing.Pic.ofDirectLimit`, `CommRing.Pic.directLimitMulEquiv`: idempotent-matrix base-change
  and Kronecker calculus and Grothendieck–Bass filtered colimit preservation for `CommRing.Pic`.
-/

@[expose] public section

universe w v v₁ v₂ u u₁ u₂

/-! ### 4. Jointly faithful monoidal upgrades and limits of internal monoid objects -/

namespace CategoryTheory

open Category MonoidalCategory Functor.LaxMonoidal

section JointlyFaithfulUpgrades

variable {C : Type u} [Category.{v} C]
variable {ι : Type w} {D : ι → Type u₂} [∀ i, Category.{v₂} (D i)]

/-- Induce the axioms of a `MonoidalCategory` on `C` from a `MonoidalCategoryStruct` along a
jointly faithful family of functors `F : ∀ i, C ⥤ D i` equipped with inducing data. -/
@[instance_reducible]
def Monoidal.inducedOfJointlyFaithful [MonoidalCategoryStruct.{v} C]
    [∀ i, MonoidalCategory.{v₂} (D i)]
    (F : ∀ i, C ⥤ D i) (hF : JointlyFaithful F)
    (fData : ∀ i, Monoidal.InducingFunctorData (F i)) :
    MonoidalCategory.{v} C where
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := hF.map_injective fun i ↦ by
    rw [(fData i).tensorHom_eq, Functor.map_comp, (fData i).whiskerRight_eq,
      (fData i).whiskerLeft_eq]
    simp only [tensorHom_def, Category.assoc, Iso.hom_inv_id_assoc]
  id_tensorHom_id X₁ X₂ := hF.map_injective fun i ↦ by
    rw [(fData i).tensorHom_eq]
    simp
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hF.map_injective fun i ↦ by
    simp only [Functor.map_comp, (fData i).tensorHom_eq, Category.assoc, Iso.hom_inv_id_assoc]
    simp
  whiskerLeft_id X Y := hF.map_injective fun i ↦ by simp [(fData i).whiskerLeft_eq]
  id_whiskerRight X Y := hF.map_injective fun i ↦ by simp [(fData i).whiskerRight_eq]
  triangle X Y := hF.map_injective fun i ↦ by
    simp only [Functor.map_comp, (fData i).associator_eq, (fData i).leftUnitor_eq,
      (fData i).rightUnitor_eq, (fData i).whiskerLeft_eq, (fData i).whiskerRight_eq,
      Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id, id_tensorHom,
      Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_hom_inv_assoc]
    slice_lhs 3 4 =>
      rw [← associator_naturality_middle]
    simp
  pentagon W X Y Z := hF.map_injective fun i ↦ by
    simp only [Functor.map_comp, (fData i).whiskerRight_eq, (fData i).associator_eq,
      Iso.trans_assoc, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
      id_tensorHom, comp_whiskerRight, whisker_assoc, Category.assoc, (fData i).whiskerLeft_eq,
      whiskerLeft_comp, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc,
      Iso.inv_hom_id_assoc, Iso.cancel_iso_inv_left]
    slice_lhs 5 6 =>
      rw [← whiskerLeft_comp, hom_inv_whiskerRight]
    rw [whisker_exchange_assoc]
    simp
  leftUnitor_naturality {X Y : C} f := hF.map_injective fun i ↦ by
    simp [(fData i).leftUnitor_eq, (fData i).whiskerLeft_eq, whisker_exchange_assoc]
  rightUnitor_naturality {X Y : C} f := hF.map_injective fun i ↦ by
    simp [(fData i).rightUnitor_eq, (fData i).whiskerRight_eq, ← whisker_exchange_assoc]
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := hF.map_injective fun i ↦ by
    simp [(fData i).tensorHom_eq, (fData i).associator_eq, tensorHom_def, whisker_exchange_assoc]

/-- Each functor in a jointly faithful inducing family inherits `Functor.CoreMonoidal`. -/
def Monoidal.fromInducedCoreMonoidalOfJointlyFaithful [MonoidalCategoryStruct.{v} C]
    [∀ i, MonoidalCategory.{v₂} (D i)]
    (F : ∀ i, C ⥤ D i) (hF : JointlyFaithful F)
    (fData : ∀ i, Monoidal.InducingFunctorData (F i)) (i : ι) :
    let _ := Monoidal.inducedOfJointlyFaithful F hF fData
    (F i).CoreMonoidal :=
  let _ := Monoidal.inducedOfJointlyFaithful F hF fData
  { εIso := (fData i).εIso
    μIso := (fData i).μIso
    μIso_hom_natural_left := fun _ ↦ by simp [(fData i).whiskerRight_eq]
    μIso_hom_natural_right := fun _ ↦ by simp [(fData i).whiskerLeft_eq]
    associativity := fun _ _ _ ↦ by simp [(fData i).associator_eq]
    left_unitality := fun _ ↦ by simp [(fData i).leftUnitor_eq]
    right_unitality := fun _ ↦ by simp [(fData i).rightUnitor_eq] }

/-- Each functor in a jointly faithful inducing family inherits `Functor.Monoidal`. -/
@[instance_reducible]
noncomputable def Monoidal.fromInducedMonoidalOfJointlyFaithful [MonoidalCategoryStruct.{v} C]
    [∀ i, MonoidalCategory.{v₂} (D i)]
    (F : ∀ i, C ⥤ D i) (hF : JointlyFaithful F)
    (fData : ∀ i, Monoidal.InducingFunctorData (F i)) (i : ι) :
    let _ := Monoidal.inducedOfJointlyFaithful F hF fData
    (F i).Monoidal :=
  let _ := Monoidal.inducedOfJointlyFaithful F hF fData
  (Monoidal.fromInducedCoreMonoidalOfJointlyFaithful F hF fData i).toMonoidal

open BraidedCategory

/-- Verify the braiding axioms on `C` by checking that a candidate braiding `β` is intertwined
with the braidings on `D i` by a jointly faithful family of strong monoidal functors `F i`. -/
@[instance_reducible]
def BraidedCategory.ofJointlyFaithful [MonoidalCategory.{v} C]
    [∀ i, MonoidalCategory.{v₂} (D i)] [∀ i, BraidedCategory.{v₂} (D i)]
    (F : ∀ i, C ⥤ D i) [∀ i, (F i).Monoidal] (hF : JointlyFaithful F)
    (β : ∀ X Y : C, X ⊗ Y ≅ Y ⊗ X)
    (w : ∀ i (X Y : C), μ (F i) X Y ≫ (F i).map (β X Y).hom =
      (β_ ((F i).obj X) ((F i).obj Y)).hom ≫ μ (F i) Y X := by cat_disch) :
    BraidedCategory C where
  braiding := β
  braiding_naturality_left := by
    intro X Y f Z
    apply hF.map_injective
    intro i
    refine (cancel_epi (μ (F i) _ _)).1 ?_
    rw [Functor.map_comp, ← μ_natural_left_assoc, w i, Functor.map_comp,
      reassoc_of% (w i), braiding_naturality_left_assoc, μ_natural_right]
  braiding_naturality_right := by
    intro X Y Z f
    apply hF.map_injective
    intro i
    refine (cancel_epi (μ (F i) _ _)).1 ?_
    rw [Functor.map_comp, ← μ_natural_right_assoc, w i, Functor.map_comp,
      reassoc_of% (w i), braiding_naturality_right_assoc, μ_natural_left]
  hexagon_forward := by
    intro X Y Z
    apply hF.map_injective
    intro i
    refine (cancel_epi (μ (F i) _ _)).1 ?_
    refine (cancel_epi (μ (F i) _ _ ▷ _)).1 ?_
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      ← μ_natural_left_assoc, ← comp_whiskerRight_assoc, w i,
      comp_whiskerRight_assoc, Functor.LaxMonoidal.associativity_assoc,
      Functor.LaxMonoidal.associativity_assoc, ← μ_natural_right,
      ← whiskerLeft_comp_assoc, w i, whiskerLeft_comp_assoc,
      reassoc_of% (w i), braiding_naturality_right_assoc,
      Functor.LaxMonoidal.associativity, hexagon_forward_assoc]
  hexagon_reverse := by
    intro X Y Z
    apply hF.map_injective
    intro i
    refine (cancel_epi (μ (F i) _ _)).1 ?_
    refine (cancel_epi (_ ◁ μ (F i) _ _)).1 ?_
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      ← μ_natural_right_assoc, ← whiskerLeft_comp_assoc, w i,
      whiskerLeft_comp_assoc, Functor.LaxMonoidal.associativity_inv_assoc,
      Functor.LaxMonoidal.associativity_inv_assoc, ← μ_natural_left,
      ← comp_whiskerRight_assoc, w i, comp_whiskerRight_assoc, reassoc_of% (w i),
      braiding_naturality_left_assoc, Functor.LaxMonoidal.associativity_inv,
      hexagon_reverse_assoc]

/-- Each strong monoidal functor `F i` satisfying the intertwining condition of
`BraidedCategory.ofJointlyFaithful` becomes a braided functor. -/
@[instance_reducible]
def Functor.Braided.ofJointlyFaithful [MonoidalCategory.{v} C]
    [∀ i, MonoidalCategory.{v₂} (D i)] [∀ i, BraidedCategory.{v₂} (D i)]
    (F : ∀ i, C ⥤ D i) [∀ i, (F i).Monoidal] (hF : JointlyFaithful F)
    (β : ∀ X Y : C, X ⊗ Y ≅ Y ⊗ X)
    (w : ∀ i (X Y : C), μ (F i) X Y ≫ (F i).map (β X Y).hom =
      (β_ ((F i).obj X) ((F i).obj Y)).hom ≫ μ (F i) Y X) (i : ι) :
    let _ := BraidedCategory.ofJointlyFaithful F hF β w
    (F i).Braided :=
  let _ := BraidedCategory.ofJointlyFaithful F hF β w
  { braided := w i }

/-- A braided monoidal category admitting a jointly faithful family of braided functors into
symmetric monoidal categories is itself symmetric. -/
@[instance_reducible]
def SymmetricCategory.ofJointlyFaithful [MonoidalCategory.{v} C] [BraidedCategory.{v} C]
    [∀ i, MonoidalCategory.{v₂} (D i)] [∀ i, SymmetricCategory.{v₂} (D i)]
    (F : ∀ i, C ⥤ D i) [∀ i, (F i).Braided] (hF : JointlyFaithful F) :
    SymmetricCategory C where
  symmetry X Y := hF.map_injective fun i ↦ by
    refine (cancel_epi (μ (F i) X Y)).1 ?_
    rw [Functor.map_comp, ← Category.assoc, Functor.LaxBraided.braided, Category.assoc,
      Functor.LaxBraided.braided, SymmetricCategory.symmetry_assoc,
      Functor.map_id, Category.comp_id]

/-- A lax monoidal functor `G : B ⥤ C` is lax braided if its composites `G ⋙ F i` with a jointly
faithful family of braided strong monoidal functors `F i : C ⥤ D i` satisfy the lax-braided
commutation law. -/
@[instance_reducible]
def Functor.LaxBraided.ofJointlyFaithful
    {B : Type u₁} [Category.{v₁} B] [MonoidalCategory.{v₁} B] [BraidedCategory.{v₁} B]
    [MonoidalCategory.{v} C] [BraidedCategory.{v} C]
    (G : B ⥤ C) [G.LaxMonoidal]
    [∀ i, MonoidalCategory.{v₂} (D i)] [∀ i, BraidedCategory.{v₂} (D i)]
    (F : ∀ i, C ⥤ D i) [∀ i, (F i).Braided] (hF : JointlyFaithful F)
    (hbraid : ∀ i (X Y : B), μ (G ⋙ F i) X Y ≫ (G ⋙ F i).map (β_ X Y).hom =
      (β_ ((G ⋙ F i).obj X) ((G ⋙ F i).obj Y)).hom ≫ μ (G ⋙ F i) Y X) :
    G.LaxBraided where
  braided X Y := hF.map_injective fun i ↦ by
    refine (cancel_epi (μ (F i) (G.obj X) (G.obj Y))).1 ?_
    have hcomp :
        (μ (F i) (G.obj X) (G.obj Y) ≫ (F i).map (μ G X Y)) ≫
            (F i).map (G.map (β_ X Y).hom) =
          (β_ ((F i).obj (G.obj X)) ((F i).obj (G.obj Y))).hom ≫
            μ (F i) (G.obj Y) (G.obj X) ≫ (F i).map (μ G Y X) := by
      simpa [Functor.LaxMonoidal.comp_μ, Category.assoc] using hbraid i X Y
    rw [Functor.map_comp, ← Category.assoc, hcomp, Functor.map_comp,
      Functor.LaxBraided.braided_assoc]

end JointlyFaithfulUpgrades

namespace Limits

section BraidedAndMonObjLimits

variable {J : Type w} [SmallCategory J] {C : Type u} [Category.{v} C]

/-- Evaluation functors at the objects of `J` are jointly faithful on `J ⥤ C`. -/
theorem jointlyFaithful_evaluation :
    JointlyFaithful (fun j : J ↦ (evaluation J C).obj j) where
  map_injective h := NatTrans.ext (funext h)

variable [HasLimitsOfShape J C] [MonoidalCategory.{v} C]

/-- When `C` is braided, the limit functor `lim : (J ⥤ C) ⥤ C` is lax braided. -/
noncomputable instance instLaxBraidedLim [BraidedCategory.{v} C] :
    (lim (J := J) (C := C)).LaxBraided where
  braided F G := limit.hom_ext fun j ↦ by
    rw [Category.assoc]
    erw [limMap_π]
    rw [lim_μ_π_assoc]
    change (limit.π F j ⊗ₘ limit.π G j) ≫ (β_ (F.obj j) (G.obj j)).hom =
      ((β_ (limit F) (limit G)).hom ≫ μ lim G F) ≫ limit.π (G ⊗ F) j
    rw [BraidedCategory.braiding_naturality, Category.assoc, lim_μ_π]
    rfl

/-- Evaluation at `j : J` preserves monoid object structures on `F : J ⥤ C`. -/
@[instance_reducible]
def monObjEval (F : J ⥤ C) [MonObj F] (j : J) : MonObj (F.obj j) where
  one := (MonObj.one (X := F)).app j
  mul := (MonObj.mul (X := F)).app j
  one_mul := NatTrans.congr_app (MonObj.one_mul (X := F)) j
  mul_one := NatTrans.congr_app (MonObj.mul_one (X := F)) j
  mul_assoc := NatTrans.congr_app (MonObj.mul_assoc (X := F)) j

/-- The limit of a diagram `F : J ⥤ C` equipped with a monoid object structure in `J ⥤ C` carries
a canonical monoid object structure `MonObj (limit F)`. -/
@[instance_reducible]
noncomputable def monObjLimit (F : J ⥤ C) [MonObj F] : MonObj (limit F) :=
  Functor.monObjObj (F := lim (J := J) (C := C)) (X := F)

/-- Unit morphism of `monObjLimit F`. -/
@[simp]
theorem monObjLimit_one (F : J ⥤ C) [MonObj F] :
    @MonObj.one _ _ _ (limit F) (monObjLimit F) =
      ε (lim (J := J) (C := C)) ≫ lim.map (MonObj.one (X := F)) := rfl

/-- Multiplication morphism of `monObjLimit F`. -/
@[simp]
theorem monObjLimit_mul (F : J ⥤ C) [MonObj F] :
    @MonObj.mul _ _ _ (limit F) (monObjLimit F) =
      μ (lim (J := J) (C := C)) F F ≫ lim.map (MonObj.mul (X := F)) := rfl

/-- Each limit projection `limit.π F j` preserves the monoid unit of `monObjLimit F`. -/
@[reassoc]
theorem limit_π_one (F : J ⥤ C) [MonObj F] (j : J) :
    @MonObj.one _ _ _ (limit F) (monObjLimit F) ≫ limit.π F j =
      (MonObj.one (X := F)).app j := by
  rw [monObjLimit_one, Category.assoc]
  have hnat : lim.map (MonObj.one (X := F)) ≫ limit.π F j =
      limit.π (𝟙_ (J ⥤ C)) j ≫ (MonObj.one (X := F)).app j :=
    limMap_π (MonObj.one (X := F)) j
  rw [hnat, lim_ε_π_assoc]

/-- Each limit projection `limit.π F j` preserves the monoid multiplication of `monObjLimit F`. -/
@[reassoc]
theorem limit_π_mul (F : J ⥤ C) [MonObj F] (j : J) :
    @MonObj.mul _ _ _ (limit F) (monObjLimit F) ≫ limit.π F j =
      (limit.π F j ⊗ₘ limit.π F j) ≫ (MonObj.mul (X := F)).app j := by
  rw [monObjLimit_mul, Category.assoc]
  have hnat : lim.map (MonObj.mul (X := F)) ≫ limit.π F j =
      limit.π (F ⊗ F) j ≫ (MonObj.mul (X := F)).app j :=
    limMap_π (MonObj.mul (X := F)) j
  rw [hnat, lim_μ_π_assoc]
  rfl

/-- Each limit projection `limit.π F j` is a morphism of monoid objects for `monObjLimit F` and
the component monoid structure `monObjEval F j`. -/
instance instIsMonHomLimitπ (F : J ⥤ C) [MonObj F] (j : J) :
    let _ := monObjLimit F
    let _ := monObjEval F j
    IsMonHom (limit.π F j) :=
  let _ := monObjLimit F
  let _ := monObjEval F j
  { one_hom := limit_π_one F j
    mul_hom := limit_π_mul F j }

/-- A cone `s` over `F : J ⥤ C` whose vertex carries `MonObj s.pt` and whose legs are monoid
homomorphisms induces a monoid homomorphism `limit.lift F s : s.pt ⟶ limit F`. -/
theorem isMonHom_limit_lift (F : J ⥤ C) [MonObj F] (s : Cone F) [MonObj s.pt]
    (hs_one : ∀ j, (MonObj.one (X := s.pt)) ≫ s.π.app j = (MonObj.one (X := F)).app j)
    (hs_mul : ∀ j, (MonObj.mul (X := s.pt)) ≫ s.π.app j =
      (s.π.app j ⊗ₘ s.π.app j) ≫ (MonObj.mul (X := F)).app j) :
    let _ := monObjLimit F
    IsMonHom (limit.lift F s) :=
  let _ := monObjLimit F
  { one_hom := limit.hom_ext fun j ↦ by
      rw [Category.assoc, limit.lift_π, limit_π_one, hs_one j]
    mul_hom := limit.hom_ext fun j ↦ by
      rw [Category.assoc, limit.lift_π, Category.assoc, limit_π_mul]
      erw [tensorHom_comp_tensorHom_assoc]
      rw [limit.lift_π]
      exact hs_mul j }

/-- When `C` is braided and `F : J ⥤ C` is a commutative monoid object in `J ⥤ C`, `limit F` is
a commutative monoid object in `C`. -/
theorem isCommMonObjLimit [BraidedCategory.{v} C] (F : J ⥤ C) [MonObj F]
    [IsCommMonObj F] :
    let _ := monObjLimit F
    IsCommMonObj (limit F) :=
  Functor.isCommMonObj_obj (F := lim (J := J) (C := C)) (M := F)

/-- Non-vacuity witness: equipping the constant functor `Discrete WalkingPair ⥤ Type 0` at
`Multiplicative ℤ` with pointwise multiplication gives a monoid object on `F`. -/
@[instance_reducible]
noncomputable def constMultiplicativeIntMonObj :
    MonObj ((Functor.const (Discrete WalkingPair)).obj (Multiplicative ℤ)) where
  one := { app := fun _ ↦ TypeCat.ofHom fun (_ : PUnit) ↦ (1 : Multiplicative ℤ) }
  mul := { app := fun _ ↦ TypeCat.ofHom fun (p : Multiplicative ℤ × Multiplicative ℤ) ↦ p.1 * p.2 }
  one_mul := by
    ext _
    dsimp
    exact one_mul _
  mul_one := by
    ext _
    dsimp
    exact mul_one _
  mul_assoc := by
    ext _ (x : (Multiplicative ℤ × Multiplicative ℤ) × Multiplicative ℤ)
    change (x.1.1 * x.1.2) * x.2 = x.1.1 * (x.1.2 * x.2)
    exact mul_assoc _ _ _

/-- The constant `Multiplicative ℤ` monoid diagram in `Type 0` is commutative, and its limit
`limit _` is a nontrivial commutative monoid object. -/
theorem nontrivial_limit_constMultiplicativeInt :
    let F := (Functor.const (Discrete WalkingPair)).obj (Multiplicative ℤ)
    let _ := constMultiplicativeIntMonObj
    let _ := monObjLimit F
    IsCommMonObj (limit F) ∧ Nontrivial (limit F) := by
  let F := (Functor.const (Discrete WalkingPair)).obj (Multiplicative ℤ)
  let _ := constMultiplicativeIntMonObj
  let _ : IsCommMonObj F :=
    { mul_comm := by
        ext _ (p : Multiplicative ℤ × Multiplicative ℤ)
        change p.2 * p.1 = p.1 * p.2
        exact mul_comm p.2 p.1 }
  refine ⟨isCommMonObjLimit F, ?_⟩
  let s : Cone F :=
    { pt := Multiplicative ℤ
      π := { app := fun _ ↦ TypeCat.ofHom id } }
  have hinj : Function.Injective (limit.lift F s) := by
    intro a b hab
    have h1 := congrArg (fun x ↦ limit.π F ⟨WalkingPair.left⟩ x) hab
    have h2 : (limit.lift F s ≫ limit.π F ⟨WalkingPair.left⟩) a =
        (limit.lift F s ≫ limit.π F ⟨WalkingPair.left⟩) b := h1
    rw [limit.lift_π] at h2
    exact h2
  exact hinj.nontrivial

end BraidedAndMonObjLimits

end Limits

end CategoryTheory

/-! ### 5. Grothendieck–Bass filtered colimit preservation for Picard groups -/

namespace CommRing.Pic

section IdempotentSplitting

open TensorProduct Matrix

variable {A : Type u₁} {B : Type u₂} [CommSemiring A] [CommSemiring B]

/-- For an idempotent matrix `E : Matrix m m A`, every vector in
`LinearMap.range (Matrix.toLin' E)` is fixed by `E *ᵥ ·`. -/
theorem mulVec_eq_self_of_mem_range_toLin' {m : Type*} [Fintype m] [DecidableEq m]
    {E : Matrix m m A} (hE : E * E = E) {v : m → A}
    (hv : v ∈ LinearMap.range (Matrix.toLin' E)) :
    E *ᵥ v = v := by
  obtain ⟨x, rfl⟩ := hv
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hE]

/-- For any ring homomorphism `ψ : A →+* B`, the scaled image `fun i ↦ b * ψ (v i)` of a vector
in `LinearMap.range (Matrix.toLin' E)` lies in `LinearMap.range (Matrix.toLin' (E.map ψ))`. -/
theorem baseChange_mem_range_toLin' (ψ : A →+* B) {n : ℕ} {E : Matrix (Fin n) (Fin n) A}
    (b : B) {v : Fin n → A} (hv : v ∈ LinearMap.range (Matrix.toLin' E)) :
    (fun i ↦ b * ψ (v i)) ∈ LinearMap.range (Matrix.toLin' (E.map ψ)) := by
  obtain ⟨x, rfl⟩ := hv
  refine ⟨fun j ↦ b * ψ (x j), ?_⟩
  ext i
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul]
  ring

/-- Base-change linear map from `B ⊗[A] LinearMap.range (Matrix.toLin' E)` into
`LinearMap.range (Matrix.toLin' (E.map ψ))`. -/
noncomputable def baseChangeRangeToLinMap (ψ : A →+* B) {n : ℕ}
    (E : Matrix (Fin n) (Fin n) A) :
    let _ : Algebra A B := ψ.toAlgebra
    B ⊗[A] LinearMap.range (Matrix.toLin' E) →ₗ[B]
      LinearMap.range (Matrix.toLin' (E.map ψ)) :=
  let _ : Algebra A B := ψ.toAlgebra
  AlgebraTensorModule.lift
    { toFun := fun b ↦
        { toFun := fun v ↦
            ⟨fun i ↦ b * ψ (v.1 i), baseChange_mem_range_toLin' ψ b v.2⟩
          map_add' := fun v₁ v₂ ↦ Subtype.ext <| funext fun i ↦ by
            simp [mul_add]
          map_smul' := fun a v ↦ Subtype.ext <| funext fun i ↦ by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply]
            change b * (ψ a * ψ (v.1 i)) = a • (b * ψ (v.1 i))
            rw [Algebra.smul_def]
            change b * (ψ a * ψ (v.1 i)) = ψ a * (b * ψ (v.1 i))
            ring }
      map_add' := fun b₁ b₂ ↦ LinearMap.ext fun v ↦ Subtype.ext <| funext fun i ↦ by
        simp [add_mul]
      map_smul' := fun r b ↦ LinearMap.ext fun v ↦ Subtype.ext <| funext fun i ↦ by
        simp [mul_assoc] }

/-- Base change along `ψ : A →+* B` commutes with taking the range of an idempotent matrix `E`:
`B ⊗[A] LinearMap.range (Matrix.toLin' E) ≃ₗ[B] LinearMap.range (Matrix.toLin' (E.map ψ))`. -/
noncomputable def baseChangeRangeToLinEquiv (ψ : A →+* B) {n : ℕ}
    (E : Matrix (Fin n) (Fin n) A) (hE : E * E = E) :
    let _ : Algebra A B := ψ.toAlgebra
    B ⊗[A] LinearMap.range (Matrix.toLin' E) ≃ₗ[B]
      LinearMap.range (Matrix.toLin' (E.map ψ)) := by
  let _ : Algebra A B := ψ.toAlgebra
  let eCol : Fin n → LinearMap.range (Matrix.toLin' E) := fun k ↦
    ⟨Matrix.toLin' E (Pi.single k 1), ⟨Pi.single k 1, rfl⟩⟩
  have hEmap : E.map ψ * E.map ψ = E.map ψ := by
    rw [← ψ.mapMatrix_apply, ← map_mul, hE]
  let toFun := baseChangeRangeToLinMap ψ E
  have htoFun_apply : ∀ (b : B) (v : LinearMap.range (Matrix.toLin' E)),
      (toFun (b ⊗ₜ[A] v)).1 = fun i ↦ b * ψ (v.1 i) := fun _ _ ↦ rfl
  let invFun : LinearMap.range (Matrix.toLin' (E.map ψ)) →ₗ[B]
      B ⊗[A] LinearMap.range (Matrix.toLin' E) :=
    { toFun := fun w ↦ ∑ k : Fin n, w.1 k ⊗ₜ[A] eCol k
      map_add' := fun w₁ w₂ ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, add_tmul, Finset.sum_add_distrib]
      map_smul' := fun b w ↦ by
        simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_tmul']
        rfl }
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · ext w i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, invFun, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum, Submodule.coe_sum, Finset.sum_apply]
    have hterm : ∀ k : Fin n,
        (toFun (w.1 k ⊗ₜ[A] eCol k)).1 i = E.map ψ i k * w.1 k := by
      intro k
      rw [htoFun_apply]
      simp only [eCol, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply,
        Matrix.map_apply]
      exact mul_comm _ _
    simp_rw [hterm]
    change (E.map ψ *ᵥ w.1) i = w.1 i
    rw [mulVec_eq_self_of_mem_range_toLin' hEmap w.2]
  · refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul b v =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, invFun, LinearMap.coe_mk,
        AddHom.coe_mk]
      have hcoord : ∀ k : Fin n,
          (toFun (b ⊗ₜ[A] v)).1 k ⊗ₜ[A] eCol k =
            b ⊗ₜ[A] (v.1 k • eCol k) := by
        intro k
        rw [htoFun_apply]
        change (b * ψ (v.1 k)) ⊗ₜ[A] eCol k = b ⊗ₜ[A] (v.1 k • eCol k)
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
        rfl
      simp_rw [hcoord, ← TensorProduct.tmul_sum]
      have hsum : (∑ k : Fin n, v.1 k • eCol k) = v := by
        apply Subtype.ext
        ext i
        simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
          smul_eq_mul, eCol, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
        have hv : (E *ᵥ v.1) i = v.1 i := congrFun (mulVec_eq_self_of_mem_range_toLin' hE v.2) i
        rw [← hv]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hsum]
    | add x y hx hy => simp [map_add, hx, hy]

@[simp, grind =]
theorem baseChangeRangeToLinEquiv_tmul (ψ : A →+* B) {n : ℕ}
    (E : Matrix (Fin n) (Fin n) A) (hE : E * E = E) (b : B)
    (v : LinearMap.range (Matrix.toLin' E)) :
    (let _ : Algebra A B := ψ.toAlgebra;
      (baseChangeRangeToLinEquiv ψ E hE (b ⊗ₜ[A] v)).1) =
      fun i ↦ b * ψ (v.1 i) :=
  rfl

/-- Helper membership lemma for Kronecker products of vectors in idempotent matrix ranges. -/
theorem kronecker_tmul_mem_range {n m : ℕ} {E : Matrix (Fin n) (Fin n) A}
    {F : Matrix (Fin m) (Fin m) A} {u : Fin n → A} {v : Fin m → A}
    (hu : u ∈ LinearMap.range (Matrix.toLin' E))
    (hv : v ∈ LinearMap.range (Matrix.toLin' F)) :
    (fun p : Fin n × Fin m ↦ u p.1 * v p.2) ∈
      LinearMap.range (Matrix.toLin' (Matrix.kroneckerMap (· * ·) E F)) := by
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨y, rfl⟩ := hv
  refine ⟨fun q : Fin n × Fin m ↦ x q.1 * y q.2, ?_⟩
  ext ⟨i, j⟩
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  exact mul_mul_mul_comm (E i c) (F j d) (x c) (y d)

/-- The tensor product of ranges of two idempotent matrices `E` and `F` is canonically isomorphic
to the range of their Kronecker product `E ⊗ₖ F`. -/
noncomputable def rangeKroneckerEquiv {n m : ℕ} (E : Matrix (Fin n) (Fin n) A)
    (F : Matrix (Fin m) (Fin m) A) (hE : E * E = E) (hF : F * F = F) :
    LinearMap.range (Matrix.toLin' E) ⊗[A] LinearMap.range (Matrix.toLin' F) ≃ₗ[A]
      LinearMap.range (Matrix.toLin' (Matrix.kroneckerMap (· * ·) E F)) := by
  let EF := Matrix.kroneckerMap (· * ·) E F
  have hEF : EF * EF = EF := by rw [← Matrix.mul_kronecker_mul, hE, hF]
  let eCol : Fin n → LinearMap.range (Matrix.toLin' E) := fun c ↦
    ⟨Matrix.toLin' E (Pi.single c 1), ⟨Pi.single c 1, rfl⟩⟩
  let fCol : Fin m → LinearMap.range (Matrix.toLin' F) := fun d ↦
    ⟨Matrix.toLin' F (Pi.single d 1), ⟨Pi.single d 1, rfl⟩⟩
  let bil : LinearMap.range (Matrix.toLin' E) →ₗ[A]
      LinearMap.range (Matrix.toLin' F) →ₗ[A]
        LinearMap.range (Matrix.toLin' EF) :=
    { toFun := fun u ↦
        { toFun := fun v ↦
            ⟨fun p ↦ u.1 p.1 * v.1 p.2, kronecker_tmul_mem_range u.2 v.2⟩
          map_add' := fun v₁ v₂ ↦ Subtype.ext <| funext fun p ↦ by simp [mul_add]
          map_smul' := fun a v ↦ Subtype.ext <| funext fun p ↦ by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            exact mul_left_comm (u.1 p.1) a (v.1 p.2) }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ Subtype.ext <| funext fun p ↦ by
        simp [add_mul]
      map_smul' := fun a u ↦ LinearMap.ext fun v ↦ Subtype.ext <| funext fun p ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, SetLike.val_smul,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact mul_assoc a (u.1 p.1) (v.1 p.2) }
  let toFun : LinearMap.range (Matrix.toLin' E) ⊗[A] LinearMap.range (Matrix.toLin' F) →ₗ[A]
      LinearMap.range (Matrix.toLin' EF) := TensorProduct.lift bil
  let invFun : LinearMap.range (Matrix.toLin' EF) →ₗ[A]
      LinearMap.range (Matrix.toLin' E) ⊗[A] LinearMap.range (Matrix.toLin' F) :=
    { toFun := fun w ↦ ∑ p : Fin n × Fin m, w.1 p • (eCol p.1 ⊗ₜ[A] fCol p.2)
      map_add' := fun w₁ w₂ ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a w ↦ by
        simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
          Finset.smul_sum, smul_smul] }
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · ext w p
    rcases p with ⟨i, j⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, invFun, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum, Submodule.coe_sum, Finset.sum_apply, map_smul,
      SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ q : Fin n × Fin m,
        (toFun (eCol q.1 ⊗ₜ[A] fCol q.2)).1 (i, j) = EF (i, j) q := by
      intro q
      change (eCol q.1).1 i * (fCol q.2).1 j = E i q.1 * F j q.2
      simp only [eCol, fCol, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
    simp_rw [hterm]
    have hmul : (∑ q : Fin n × Fin m, w.1 q * EF (i, j) q) = (EF *ᵥ w.1) (i, j) := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
    rw [hmul, congrFun (mulVec_eq_self_of_mem_range_toLin' hEF w.2) (i, j)]
  · refine TensorProduct.ext' fun u v ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, invFun, LinearMap.coe_mk,
      AddHom.coe_mk]
    have hterm : ∀ p : Fin n × Fin m,
        (toFun (u ⊗ₜ[A] v)).1 p • (eCol p.1 ⊗ₜ[A] fCol p.2) =
          (u.1 p.1 • eCol p.1) ⊗ₜ[A] (v.1 p.2 • fCol p.2) := by
      intro p
      calc
        (toFun (u ⊗ₜ[A] v)).1 p • (eCol p.1 ⊗ₜ[A] fCol p.2)
            = v.1 p.2 • (u.1 p.1 • (eCol p.1 ⊗ₜ[A] fCol p.2)) := by
          change (u.1 p.1 * v.1 p.2) • (eCol p.1 ⊗ₜ[A] fCol p.2) = _
          rw [mul_comm, mul_smul]
        _ = v.1 p.2 • ((u.1 p.1 • eCol p.1) ⊗ₜ[A] fCol p.2) := by
          rw [TensorProduct.smul_tmul']
        _ = (u.1 p.1 • eCol p.1) ⊗ₜ[A] (v.1 p.2 • fCol p.2) := by
          rw [TensorProduct.tmul_smul]
    simp_rw [hterm, Fintype.sum_prod_type, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul]
    have hEsum : (∑ c : Fin n, u.1 c • eCol c) = u := by
      apply Subtype.ext
      ext i
      simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul, eCol, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
      have hu : (E *ᵥ u.1) i = u.1 i := congrFun (mulVec_eq_self_of_mem_range_toLin' hE u.2) i
      rw [← hu]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
    have hFsum : (∑ d : Fin m, v.1 d • fCol d) = v := by
      apply Subtype.ext
      ext j
      simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul, fCol, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
      have hv : (F *ᵥ v.1) j = v.1 j := congrFun (mulVec_eq_self_of_mem_range_toLin' hF v.2) j
      rw [← hv]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
    rw [hEsum, hFsum]

@[simp, grind =]
theorem rangeKroneckerEquiv_tmul {n m : ℕ} (E : Matrix (Fin n) (Fin n) A)
    (F : Matrix (Fin m) (Fin m) A) (hE : E * E = E) (hF : F * F = F)
    (u : LinearMap.range (Matrix.toLin' E)) (v : LinearMap.range (Matrix.toLin' F)) :
    (rangeKroneckerEquiv E F hE hF (u ⊗ₜ[A] v)).1 = fun p ↦ u.1 p.1 * v.1 p.2 := rfl

/-- Every finite projective module over a commutative semiring `A` is isomorphic to the range of
an idempotent matrix `E : Matrix (Fin n) (Fin n) A`. -/
theorem exists_idempotent_matrix_linearEquiv (M : Type*) [AddCommMonoid M] [Module A M]
    [Module.Finite A M] [Module.Projective A M] :
    ∃ (n : ℕ) (E : Matrix (Fin n) (Fin n) A),
      E * E = E ∧ Nonempty (M ≃ₗ[A] LinearMap.range (Matrix.toLin' E)) := by
  classical
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' A M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let p : (Fin n → A) →ₗ[A] (Fin n → A) := s.comp π
  have hp : p.comp p = p := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [p, LinearMap.comp_apply]
    have hps : π (s (π x)) = π x := congrArg (fun f ↦ f (π x)) hs
    rw [hps]
  let E : Matrix (Fin n) (Fin n) A := LinearMap.toMatrix' p
  have hE : E * E = E := by
    rw [← LinearMap.toMatrix'_comp, hp]
  have hp_eq : Matrix.toLin' E = p := Matrix.toLin'_toMatrix' p
  refine ⟨n, E, hE, ⟨?_⟩⟩
  rw [hp_eq]
  refine LinearEquiv.ofLinearMap
    { toFun := fun m ↦ ⟨s m, ⟨s m, ?_⟩⟩
      map_add' := fun m₁ m₂ ↦ Subtype.ext (map_add s m₁ m₂)
      map_smul' := fun a m ↦ Subtype.ext (map_smul s a m) }
    (π.comp (LinearMap.range p).subtype)
    (LinearMap.ext fun y ↦ Subtype.ext <| by
      obtain ⟨x, hx⟩ := y.2
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Submodule.coe_subtype, LinearMap.id_apply, ← hx]
      exact congrArg s (congrArg (fun f ↦ f (π x)) hs))
    (LinearMap.ext fun m ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Submodule.coe_subtype, LinearMap.id_apply]
      exact congrArg (fun f ↦ f m) hs)
  simp only [p, LinearMap.comp_apply]
  exact congrArg s (congrArg (fun f ↦ f m) hs)

/-- The range of an idempotent matrix `E : Matrix m m A` is isomorphic to `A` if and only if
`E` splits as a rank-one outer product `b ⊗ a` with `a · b = 1` and `E *ᵥ b = b`. -/
theorem range_toLin'_linearEquiv_self_iff {m : Type*} [Fintype m] [DecidableEq m]
    (E : Matrix m m A) (hE : E * E = E) :
    Nonempty (LinearMap.range (Matrix.toLin' E) ≃ₗ[A] A) ↔
      ∃ a b : m → A, E *ᵥ b = b ∧ (∑ k : m, a k * b k) = 1 ∧
        ∀ j k : m, b j * a k = E j k := by
  let eCol : m → LinearMap.range (Matrix.toLin' E) := fun k ↦
    ⟨Matrix.toLin' E (Pi.single k 1), ⟨Pi.single k 1, rfl⟩⟩
  constructor
  · rintro ⟨α⟩
    let a : m → A := fun k ↦ α (eCol k)
    let b : m → A := (α.symm 1).1
    refine ⟨a, b, mulVec_eq_self_of_mem_range_toLin' hE (α.symm 1).2, ?_, ?_⟩
    · have hsum : (∑ k : m, b k • eCol k) = α.symm 1 := by
        apply Subtype.ext
        ext i
        simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
          smul_eq_mul, eCol, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
        have hb : (E *ᵥ b) i = b i :=
          congrFun (mulVec_eq_self_of_mem_range_toLin' hE (α.symm 1).2) i
        change (∑ c : m, b c * E i c) = b i
        rw [← hb]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      calc
        ∑ k : m, a k * b k = ∑ k : m, b k * α (eCol k) := by
          refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        _ = α (∑ k : m, b k • eCol k) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ (map_smul α (b k) (eCol k)).symm.trans rfl
        _ = α (α.symm 1) := by rw [hsum]
        _ = 1 := α.apply_symm_apply 1
    · intro j k
      have hjk : a k • α.symm 1 = eCol k := by
        calc
          a k • α.symm 1 = α.symm (a k • (1 : A)) := (map_smul α.symm (a k) 1).symm
          _ = α.symm (α (eCol k)) := by simp [a]
          _ = eCol k := α.symm_apply_apply (eCol k)
      have hj := congrArg (fun v : LinearMap.range (Matrix.toLin' E) ↦ v.1 j) hjk
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, eCol, Matrix.toLin'_apply,
        Matrix.mulVec_single_one, Matrix.col_apply] at hj
      change a k * b j = E j k at hj
      rwa [mul_comm] at hj
  · rintro ⟨a, b, hb, hab, hba⟩
    have hb_mem : b ∈ LinearMap.range (Matrix.toLin' E) := ⟨b, by rw [Matrix.toLin'_apply, hb]⟩
    let toFun : LinearMap.range (Matrix.toLin' E) →ₗ[A] A :=
      { toFun := fun u ↦ ∑ k : m, a k * u.1 k
        map_add' := fun u₁ u₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r u ↦ by
          simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring }
    let invFun : A →ₗ[A] LinearMap.range (Matrix.toLin' E) :=
      { toFun := fun r ↦ r • (⟨b, hb_mem⟩ : LinearMap.range (Matrix.toLin' E))
        map_add' := fun r₁ r₂ ↦ add_smul r₁ r₂ (⟨b, hb_mem⟩ : LinearMap.range (Matrix.toLin' E))
        map_smul' := fun r₁ r₂ ↦ by simp [smul_smul] }
    refine ⟨LinearEquiv.ofLinearMap toFun invFun ?_ ?_⟩
    · refine LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toFun, invFun, LinearMap.coe_mk,
        AddHom.coe_mk, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
      calc
        ∑ k : m, a k * (r * b k) = r * ∑ k : m, a k * b k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = r * 1 := by rw [hab]
        _ = r := mul_one r
    · ext u j
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toFun, invFun, LinearMap.coe_mk,
        AddHom.coe_mk, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      have hterm : ∀ k : m, a k * u.1 k * b j = E j k * u.1 k := by
        intro k
        calc
          a k * u.1 k * b j = (b j * a k) * u.1 k := by ring
          _ = E j k * u.1 k := by rw [hba j k]
      simp_rw [hterm]
      exact congrFun (mulVec_eq_self_of_mem_range_toLin' hE u.2) j

end IdempotentSplitting

section DirectLimitPreservation

open Matrix TensorProduct

variable {ι : Type w} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {R : ι → Type u} [∀ i, CommSemiring (R i)]
  (f : ∀ i j, i ≤ j → R i →+* R j) [DirectedSystem R (f · · ·)]

/-- The Picard groups `CommRing.Pic (R i)` of a directed system of commutative semirings form a
directed system of abelian groups under `CommRing.Pic.mapRingHom (f i j h)`. -/
instance directedSystemPic :
    DirectedSystem (fun i ↦ CommRing.Pic (R i))
      (fun i j h ↦ CommRing.Pic.mapRingHom (f i j h)) where
  map_self i x := by
    have hid : f i i le_rfl = RingHom.id (R i) :=
      RingHom.ext fun a ↦ DirectedSystem.map_self' f a
    rw [hid, CommRing.Pic.mapRingHom_id_apply]
  map_map {k j i} hij hjk x := by
    have hcomp : (f j k hjk).comp (f i j hij) = f i k (hij.trans hjk) :=
      RingHom.ext fun a ↦ DirectedSystem.map_map' f hij hjk a
    rw [CommRing.Pic.mapRingHom_mapRingHom, hcomp]

/-- Canonical group homomorphism from the filtered colimit of Picard groups to the Picard group of
the filtered colimit ring `DirectLimit R f`. -/
noncomputable def ofDirectLimit :
    DirectLimit (fun i ↦ CommRing.Pic (R i)) (fun i j h ↦ CommRing.Pic.mapRingHom (f i j h)) →*
      CommRing.Pic (DirectLimit R f) :=
  TauCeti.DirectLimit.Monoid.lift
    (fun i ↦ CommRing.Pic (R i))
    (fun i j h ↦ CommRing.Pic.mapRingHom (f i j h))
    (fun i ↦ CommRing.Pic.mapRingHom (DirectLimit.Ring.of R f i))
    fun i j h x ↦ by
      have hcomp : (DirectLimit.Ring.of R f j).comp (f i j h) =
          DirectLimit.Ring.of R f i :=
        RingHom.ext fun a ↦ DirectLimit.Ring.of_f h a
      rw [CommRing.Pic.mapRingHom_mapRingHom, hcomp]

/-- Evaluating `ofDirectLimit f` on the component embedding `TauCeti.DirectLimit.Monoid.of`. -/
@[grind =]
theorem ofDirectLimit_of (i : ι) (x : CommRing.Pic (R i)) :
    ofDirectLimit f (TauCeti.DirectLimit.Monoid.of (fun i ↦ CommRing.Pic (R i))
      (fun i j h ↦ CommRing.Pic.mapRingHom (f i j h)) i x) =
      CommRing.Pic.mapRingHom (DirectLimit.Ring.of R f i) x := by
  rw [ofDirectLimit]
  exact TauCeti.DirectLimit.Monoid.lift_of
    (G := fun i ↦ CommRing.Pic (R i))
    (f := fun i j h ↦ CommRing.Pic.mapRingHom (f i j h)) _ _ i x

/-- Evaluating `ofDirectLimit f` on a quotient representative `⟦⟨i, x⟩⟧`. -/
@[simp, grind =]
theorem ofDirectLimit_mk (i : ι) (x : CommRing.Pic (R i)) :
    ofDirectLimit f ⟦⟨i, x⟩⟧ = CommRing.Pic.mapRingHom (DirectLimit.Ring.of R f i) x := by
  rw [ofDirectLimit]
  exact TauCeti.DirectLimit.Monoid.lift_mk
    (G := fun i ↦ CommRing.Pic (R i))
    (f := fun i j h ↦ CommRing.Pic.mapRingHom (f i j h)) _ _ i x

/-- Lift finitely many elements of `DirectLimit R f` indexed by `α` (`[Finite α]`) to a common
stage `i : ι`. -/
private theorem exists_lift_finite {α : Type*} [Finite α] (x : α → DirectLimit R f) :
    ∃ (i : ι) (y : α → R i), ∀ a, DirectLimit.Ring.of R f i (y a) = x a := by
  classical
  have h0 : ∀ a, ∃ j : ι, ∃ r : R j, DirectLimit.Ring.of R f j r = x a := fun a ↦ by
    obtain ⟨j, r, hr⟩ := DirectLimit.exists_eq_mk (fun i j h ↦ f i j h) (x a)
    exact ⟨j, r, hr.symm⟩
  choose j r hr using h0
  obtain ⟨i, hi⟩ := Finite.exists_le j
  refine ⟨i, fun a ↦ f (j a) i (hi a) (r a), fun a ↦ ?_⟩
  rw [DirectLimit.Ring.of_f, hr a]

/-- Lift an element of `DirectLimit R f` to a stage `j ≥ i`, given an already chosen stage `i`. -/
private theorem exists_lift_finite_ge {α : Type*} [Finite α] (i : ι)
    (x : α → DirectLimit R f) :
    ∃ (j : ι) (_ : i ≤ j) (y : α → R j), ∀ a, DirectLimit.Ring.of R f j (y a) = x a := by
  obtain ⟨k, y, hy⟩ := exists_lift_finite f x
  obtain ⟨j, hij, hkj⟩ := exists_ge_ge i k
  refine ⟨j, hij, fun a ↦ f k j hkj (y a), fun a ↦ ?_⟩
  rw [DirectLimit.Ring.of_f, hy a]

/-- Finite family of equalities in `DirectLimit R f` between images from stage `i` holds at a
common later stage `j ≥ i`. -/
private theorem exists_le_eq_of_of_eq_finite {α : Type*} [Finite α] (i : ι)
    (u v : α → R i) (huv : ∀ a, DirectLimit.Ring.of R f i (u a) = DirectLimit.Ring.of R f i (v a)) :
    ∃ (j : ι) (hij : i ≤ j), ∀ a, f i j hij (u a) = f i j hij (v a) := by
  classical
  have h1 : ∀ a, ∃ k, ∃ hik : i ≤ k, f i k hik (u a) = f i k hik (v a) := fun a ↦ by
    have ha := huv a
    change (⟦⟨i, u a⟩⟧ : DirectLimit R f) = ⟦⟨i, v a⟩⟧ at ha
    obtain ⟨k, hk₁, hk₂, hkeq⟩ := Quotient.eq.mp ha
    exact ⟨k, hk₁, by simpa using hkeq⟩
  choose k hik hk using h1
  obtain ⟨l₀, hl₀⟩ := Finite.exists_le k
  obtain ⟨j, hij, hl₀j⟩ := exists_ge_ge i l₀
  refine ⟨j, hij, fun a ↦ ?_⟩
  have hkj : k a ≤ j := (hl₀ a).trans hl₀j
  rw [← DirectedSystem.map_map' f (hik a) hkj, hk a, DirectedSystem.map_map' f]

/-- Descend a triviality equivalence `LinearMap.range (Matrix.toLin' (E.map (of R f i))) ≃ₗ A`
over `DirectLimit R f` down to some later stage `j ≥ i`. -/
private theorem exists_range_linearEquiv_self_of_directLimit {i : ι} {m : Type*} [Fintype m]
    [DecidableEq m] (E : Matrix m m (R i)) (hE : E * E = E)
    (he : Nonempty
      (LinearMap.range (Matrix.toLin' (E.map (DirectLimit.Ring.of R f i))) ≃ₗ[DirectLimit R f]
        DirectLimit R f)) :
    ∃ (j : ι) (hij : i ≤ j),
      Nonempty (LinearMap.range (Matrix.toLin' (E.map (f i j hij))) ≃ₗ[R j] R j) := by
  have hE_colim : E.map (DirectLimit.Ring.of R f i) * E.map (DirectLimit.Ring.of R f i) =
      E.map (DirectLimit.Ring.of R f i) := by
    rw [← (DirectLimit.Ring.of R f i).mapMatrix_apply, ← map_mul, hE]
  obtain ⟨a, b, hb, hab, hba⟩ :=
    (range_toLin'_linearEquiv_self_iff (E.map (DirectLimit.Ring.of R f i)) hE_colim).mp he
  obtain ⟨k, hik, ab', hab'⟩ := exists_lift_finite_ge f i (Sum.elim a b)
  let a' : m → R k := fun t ↦ ab' (Sum.inl t)
  let b' : m → R k := fun t ↦ ab' (Sum.inr t)
  have ha' : ∀ t, DirectLimit.Ring.of R f k (a' t) = a t := fun t ↦ hab' (Sum.inl t)
  have hb' : ∀ t, DirectLimit.Ring.of R f k (b' t) = b t := fun t ↦ hab' (Sum.inr t)
  let Ek : Matrix m m (R k) := E.map (f i k hik)
  have hEk_of : Ek.map (DirectLimit.Ring.of R f k) = E.map (DirectLimit.Ring.of R f i) := by
    ext r c
    simp [Ek]
  let eqTag := Unit ⊕ m ⊕ (m × m)
  let lhs : eqTag → R k
    | .inl () => ∑ t : m, a' t * b' t
    | .inr (.inl r) => (Ek *ᵥ b') r
    | .inr (.inr (r, c)) => b' r * a' c
  let rhs : eqTag → R k
    | .inl () => 1
    | .inr (.inl r) => b' r
    | .inr (.inr (r, c)) => Ek r c
  have heq : ∀ q, DirectLimit.Ring.of R f k (lhs q) = DirectLimit.Ring.of R f k (rhs q) := by
    rintro (⟨⟩ | r | ⟨r, c⟩)
    · simp only [lhs, rhs, map_sum, map_mul, map_one, ha', hb']
      exact hab
    · simp only [lhs, rhs, Matrix.mulVec, dotProduct, map_sum, map_mul, hb']
      have hmul := congrFun hb r
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hmul
      simpa [Ek] using hmul
    · simp only [lhs, rhs, map_mul, ha', hb', Ek, Matrix.map_apply, DirectLimit.Ring.of_f]
      exact hba r c
  obtain ⟨j, hkj, hj⟩ := exists_le_eq_of_of_eq_finite f k lhs rhs heq
  let hij : i ≤ j := hik.trans hkj
  have hEj : E.map (f i j hij) = Ek.map (f k j hkj) := by
    ext r c
    simp [Ek, DirectedSystem.map_map' f]
  have hEj_idem : E.map (f i j hij) * E.map (f i j hij) = E.map (f i j hij) := by
    rw [← (f i j hij).mapMatrix_apply, ← map_mul, hE]
  refine ⟨j, hij, (range_toLin'_linearEquiv_self_iff (E.map (f i j hij)) hEj_idem).mpr ?_⟩
  refine ⟨fun t ↦ f k j hkj (a' t), fun t ↦ f k j hkj (b' t), ?_, ?_, ?_⟩
  · ext r
    have hr := hj (.inr (.inl r))
    simp only [lhs, rhs, Matrix.mulVec, dotProduct, map_sum, map_mul] at hr ⊢
    rw [hEj]
    simpa [Matrix.map_apply] using hr
  · have h1 := hj (.inl ())
    simpa [lhs, rhs, map_sum, map_mul, map_one] using h1
  · intro r c
    have hrc := hj (.inr (.inr (r, c)))
    dsimp only [lhs, rhs] at hrc
    rw [map_mul] at hrc
    rw [hrc, ← Matrix.map_apply (f := f k j hkj), ← hEj, Matrix.map_apply]

/-- `CommRing.Pic.ofDirectLimit` is injective. -/
theorem ofDirectLimit_injective : Function.Injective (ofDirectLimit f) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro z hz
  rw [MonoidHom.mem_ker] at hz
  refine DirectLimit.induction _ (fun i u ↦ ?_) z hz
  intro hu
  rw [ofDirectLimit_mk] at hu
  let _ : Algebra (R i) (DirectLimit R f) := (DirectLimit.Ring.of R f i).toAlgebra
  have himg : CommRing.Pic.mk (DirectLimit R f) (DirectLimit R f ⊗[R i] u) = 1 := by
    simpa [CommRing.Pic.mapRingHom, CommRing.Pic.mapAlgebra_apply] using hu
  obtain ⟨eSM⟩ := CommRing.Pic.mk_eq_one_iff.mp himg
  obtain ⟨n, E, hE, ⟨eM⟩⟩ := exists_idempotent_matrix_linearEquiv (A := R i) u
  let e_range :
      LinearMap.range (Matrix.toLin' (E.map (DirectLimit.Ring.of R f i))) ≃ₗ[DirectLimit R f]
        DirectLimit R f :=
    (baseChangeRangeToLinEquiv (DirectLimit.Ring.of R f i) E hE).symm ≪≫ₗ
      (AlgebraTensorModule.congr (LinearEquiv.refl (DirectLimit R f) (DirectLimit R f))
        eM.symm) ≪≫ₗ eSM
  obtain ⟨j, hij, ⟨ej⟩⟩ := exists_range_linearEquiv_self_of_directLimit f E hE ⟨e_range⟩
  let _ : Algebra (R i) (R j) := (f i j hij).toAlgebra
  have hM_j : Nonempty (R j ⊗[R i] u ≃ₗ[R j] R j) :=
    ⟨AlgebraTensorModule.congr (LinearEquiv.refl (R j) (R j)) eM ≪≫ₗ
      baseChangeRangeToLinEquiv (f i j hij) E hE ≪≫ₗ ej⟩
  have hpic_j : CommRing.Pic.mapRingHom (f i j hij) u = 1 := by
    rw [CommRing.Pic.mapRingHom, CommRing.Pic.mapAlgebra_apply]
    exact CommRing.Pic.mk_eq_one_iff.mpr hM_j
  have hstep : (⟦⟨i, u⟩⟧ : DirectLimit (fun i ↦ CommRing.Pic (R i))
      (fun i j h ↦ CommRing.Pic.mapRingHom (f i j h))) =
      ⟦⟨j, CommRing.Pic.mapRingHom (f i j hij) u⟩⟧ := by
    simp
  rw [hstep, hpic_j, ← DirectLimit.one_def j]

/-- `CommRing.Pic.ofDirectLimit` is surjective. -/
theorem ofDirectLimit_surjective : Function.Surjective (ofDirectLimit f) := by
  intro p
  let M : Type (max w u) := p
  have hp_mk : CommRing.Pic.mk (DirectLimit R f) M = p := CommRing.Pic.mk_eq_self
  let N : Type (max w u) := Module.Dual (DirectLimit R f) M
  have hMN : Nonempty (M ⊗[DirectLimit R f] N ≃ₗ[DirectLimit R f] DirectLimit R f) := by
    have hinv : CommRing.Pic.mk (DirectLimit R f) (M ⊗[DirectLimit R f] N) = 1 := by
      rw [CommRing.Pic.mk_tensor, CommRing.Pic.mk_dual, mul_inv_cancel]
    exact CommRing.Pic.mk_eq_one_iff.mp hinv
  obtain ⟨eMN⟩ := hMN
  obtain ⟨n, E, hE, ⟨eM⟩⟩ := exists_idempotent_matrix_linearEquiv (A := DirectLimit R f) M
  obtain ⟨m, F, hF, ⟨eN⟩⟩ := exists_idempotent_matrix_linearEquiv (A := DirectLimit R f) N
  let EF := Matrix.kroneckerMap (· * ·) E F
  have hEF : EF * EF = EF := by rw [← Matrix.mul_kronecker_mul, hE, hF]
  let eEF : LinearMap.range (Matrix.toLin' EF) ≃ₗ[DirectLimit R f] DirectLimit R f :=
    (rangeKroneckerEquiv E F hE hF).symm ≪≫ₗ TensorProduct.congr eM.symm eN.symm ≪≫ₗ eMN
  let entryTag := (Fin n × Fin n) ⊕ (Fin m × Fin m)
  let entries : entryTag → DirectLimit R f
    | .inl (r, c) => E r c
    | .inr (r, c) => F r c
  obtain ⟨i₀, uv, huv⟩ := exists_lift_finite f entries
  let E₀ : Matrix (Fin n) (Fin n) (R i₀) := Matrix.of fun r c ↦ uv (.inl (r, c))
  let F₀ : Matrix (Fin m) (Fin m) (R i₀) := Matrix.of fun r c ↦ uv (.inr (r, c))
  let idemTag := (Fin n × Fin n) ⊕ (Fin m × Fin m)
  let idemLhs : idemTag → R i₀
    | .inl (r, c) => (E₀ * E₀) r c
    | .inr (r, c) => (F₀ * F₀) r c
  let idemRhs : idemTag → R i₀
    | .inl (r, c) => E₀ r c
    | .inr (r, c) => F₀ r c
  have hidem_eq : ∀ q, DirectLimit.Ring.of R f i₀ (idemLhs q) =
      DirectLimit.Ring.of R f i₀ (idemRhs q) := by
    have hE₀ : E₀.map (DirectLimit.Ring.of R f i₀) = E := by
      ext r c
      exact huv (.inl (r, c))
    have hF₀ : F₀.map (DirectLimit.Ring.of R f i₀) = F := by
      ext r c
      exact huv (.inr (r, c))
    rintro (⟨r, c⟩ | ⟨r, c⟩)
    · have hE0_idem : (E₀ * E₀).map (DirectLimit.Ring.of R f i₀) =
          E₀.map (DirectLimit.Ring.of R f i₀) := by
        rw [← (DirectLimit.Ring.of R f i₀).mapMatrix_apply, map_mul,
          (DirectLimit.Ring.of R f i₀).mapMatrix_apply, hE₀, hE, ← hE₀]
      change DirectLimit.Ring.of R f i₀ ((E₀ * E₀) r c) = DirectLimit.Ring.of R f i₀ (E₀ r c)
      rw [← Matrix.map_apply (f := DirectLimit.Ring.of R f i₀), hE0_idem, Matrix.map_apply]
    · have hF0_idem : (F₀ * F₀).map (DirectLimit.Ring.of R f i₀) =
          F₀.map (DirectLimit.Ring.of R f i₀) := by
        rw [← (DirectLimit.Ring.of R f i₀).mapMatrix_apply, map_mul,
          (DirectLimit.Ring.of R f i₀).mapMatrix_apply, hF₀, hF, ← hF₀]
      change DirectLimit.Ring.of R f i₀ ((F₀ * F₀) r c) = DirectLimit.Ring.of R f i₀ (F₀ r c)
      rw [← Matrix.map_apply (f := DirectLimit.Ring.of R f i₀), hF0_idem, Matrix.map_apply]
  obtain ⟨i, hi₀i, hidem_i⟩ := exists_le_eq_of_of_eq_finite f i₀ idemLhs idemRhs hidem_eq
  let Ei : Matrix (Fin n) (Fin n) (R i) := E₀.map (f i₀ i hi₀i)
  let Fi : Matrix (Fin m) (Fin m) (R i) := F₀.map (f i₀ i hi₀i)
  have hEi : Ei * Ei = Ei := by
    ext r c
    have h := hidem_i (.inl (r, c))
    dsimp only [idemLhs, idemRhs] at h
    dsimp only [Ei]
    rw [← (f i₀ i hi₀i).mapMatrix_apply, ← map_mul, (f i₀ i hi₀i).mapMatrix_apply,
      (f i₀ i hi₀i).mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, h]
  have hFi : Fi * Fi = Fi := by
    ext r c
    have h := hidem_i (.inr (r, c))
    dsimp only [idemLhs, idemRhs] at h
    dsimp only [Fi]
    rw [← (f i₀ i hi₀i).mapMatrix_apply, ← map_mul, (f i₀ i hi₀i).mapMatrix_apply,
      (f i₀ i hi₀i).mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, h]
  have hEi_colim : Ei.map (DirectLimit.Ring.of R f i) = E := by
    ext r c
    rw [Matrix.map_apply]
    dsimp only [Ei]
    rw [Matrix.map_apply, DirectLimit.Ring.of_f]
    exact huv (.inl (r, c))
  have hFi_colim : Fi.map (DirectLimit.Ring.of R f i) = F := by
    ext r c
    rw [Matrix.map_apply]
    dsimp only [Fi]
    rw [Matrix.map_apply, DirectLimit.Ring.of_f]
    exact huv (.inr (r, c))
  let EFi : Matrix (Fin n × Fin m) (Fin n × Fin m) (R i) := Matrix.kroneckerMap (· * ·) Ei Fi
  have hEFi : EFi * EFi = EFi := by rw [← Matrix.mul_kronecker_mul, hEi, hFi]
  have hEFi_colim : EFi.map (DirectLimit.Ring.of R f i) = EF := by
    ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
    simp only [EFi, EF, Matrix.map_apply, Matrix.kroneckerMap_apply, map_mul]
    rw [← Matrix.map_apply (f := DirectLimit.Ring.of R f i), hEi_colim,
      ← Matrix.map_apply (f := DirectLimit.Ring.of R f i), hFi_colim]
  have hEF_lin : Nonempty
      (LinearMap.range (Matrix.toLin' (EFi.map (DirectLimit.Ring.of R f i))) ≃ₗ[DirectLimit R f]
        DirectLimit R f) := by
    rw [hEFi_colim]
    exact ⟨eEF⟩
  obtain ⟨j, hij, ⟨ej⟩⟩ := exists_range_linearEquiv_self_of_directLimit f EFi hEFi hEF_lin
  let Ej : Matrix (Fin n) (Fin n) (R j) := Ei.map (f i j hij)
  let Fj : Matrix (Fin m) (Fin m) (R j) := Fi.map (f i j hij)
  have hEj : Ej * Ej = Ej := by
    dsimp only [Ej]
    rw [← (f i j hij).mapMatrix_apply, ← map_mul, hEi]
  have hFj : Fj * Fj = Fj := by
    dsimp only [Fj]
    rw [← (f i j hij).mapMatrix_apply, ← map_mul, hFi]
  have hEFj_eq : EFi.map (f i j hij) = Matrix.kroneckerMap (· * ·) Ej Fj := by
    ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
    simp [EFi, Ej, Fj]
  have heq_j : Nonempty (LinearMap.range (Matrix.toLin' Ej) ⊗[R j]
      LinearMap.range (Matrix.toLin' Fj) ≃ₗ[R j] R j) := by
    refine ⟨rangeKroneckerEquiv Ej Fj hEj hFj ≪≫ₗ ?_⟩
    rw [← hEFj_eq]
    exact ej
  have _ : Module.Invertible (R j) (LinearMap.range (Matrix.toLin' Ej)) :=
    Module.Invertible.left heq_j.some
  let u : CommRing.Pic (R j) := CommRing.Pic.mk (R j) (LinearMap.range (Matrix.toLin' Ej))
  refine ⟨⟦⟨j, u⟩⟧, ?_⟩
  rw [ofDirectLimit_mk, CommRing.Pic.mapRingHom, CommRing.Pic.mapAlgebra_apply]
  let _ : Algebra (R j) (DirectLimit R f) := (DirectLimit.Ring.of R f j).toAlgebra
  have hEj_colim : Ej.map (DirectLimit.Ring.of R f j) = E := by
    ext r c
    rw [Matrix.map_apply]
    dsimp only [Ej]
    rw [Matrix.map_apply, DirectLimit.Ring.of_f,
      ← Matrix.map_apply (f := DirectLimit.Ring.of R f i), hEi_colim]
  have hbase : Nonempty (DirectLimit R f ⊗[R j] (u : Type u) ≃ₗ[DirectLimit R f] M) := by
    have hu_eq : Nonempty ((u : Type u) ≃ₗ[R j] LinearMap.range (Matrix.toLin' Ej)) :=
      ⟨CommRing.Pic.mk.linearEquiv (R j) _⟩
    refine ⟨AlgebraTensorModule.congr (LinearEquiv.refl (DirectLimit R f) (DirectLimit R f))
      hu_eq.some ≪≫ₗ baseChangeRangeToLinEquiv (DirectLimit.Ring.of R f j) Ej hEj ≪≫ₗ ?_⟩
    rw [hEj_colim]
    exact eM.symm
  rw [← hp_mk, CommRing.Pic.mk_eq_mk_iff]
  exact hbase

/-- **Grothendieck–Bass filtered colimit preservation**: for any directed system of commutative
semirings `(R i, f i j h)` over a nonempty directed preorder `ι`, the canonical homomorphism
`ofDirectLimit f` is a group isomorphism
`DirectLimit (fun i ↦ CommRing.Pic (R i)) _ ≃* CommRing.Pic (DirectLimit R f)`. -/
noncomputable def directLimitMulEquiv :
    DirectLimit (fun i ↦ CommRing.Pic (R i)) (fun i j h ↦ CommRing.Pic.mapRingHom (f i j h)) ≃*
      CommRing.Pic (DirectLimit R f) :=
  MulEquiv.ofBijective (ofDirectLimit f)
    ⟨ofDirectLimit_injective f, ofDirectLimit_surjective f⟩

/-- Applying `directLimitMulEquiv f` coincides with `ofDirectLimit f`. -/
@[simp, grind =]
theorem directLimitMulEquiv_apply
    (x : DirectLimit (fun i ↦ CommRing.Pic (R i)) (fun i j h ↦ CommRing.Pic.mapRingHom (f i j h))) :
    directLimitMulEquiv f x = ofDirectLimit f x := rfl

/-- Evaluating `(directLimitMulEquiv f).symm` on the image of a stage element under
`CommRing.Pic.mapRingHom (DirectLimit.Ring.of R f i)`. -/
@[simp, grind =]
theorem directLimitMulEquiv_symm_mapRingHom (i : ι) (x : CommRing.Pic (R i)) :
    (directLimitMulEquiv f).symm (CommRing.Pic.mapRingHom (DirectLimit.Ring.of R f i) x) =
      ⟦⟨i, x⟩⟧ :=
  (directLimitMulEquiv f).injective (by simp)

end DirectLimitPreservation

section ColimitWitnesses

/-- Directed system instance for a constant system of rings `fun _ : ℕ ↦ A`. -/
theorem constDirectedSystemRing (A : Type u) [CommSemiring A] :
    DirectedSystem (fun _ : ℕ ↦ A) (fun _ _ _ ↦ RingHom.id A) where
  map_self _ _ := rfl
  map_map _ _ _ _ _ _ := rfl

/-- Trivial colimit witness: the constant directed system at `ℤ` over `ℕ` has trivial Picard
group on `DirectLimit (fun _ : ℕ ↦ ℤ) _`. -/
theorem subsingleton_pic_directLimit_int :
    let _ := constDirectedSystemRing ℤ
    Subsingleton (CommRing.Pic (DirectLimit (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ RingHom.id ℤ))) := by
  let _ := constDirectedSystemRing ℤ
  have _ : Subsingleton (DirectLimit (fun _ : ℕ ↦ CommRing.Pic ℤ)
      (fun _ _ _ ↦ CommRing.Pic.mapRingHom (RingHom.id ℤ))) := by
    refine ⟨fun a b ↦ ?_⟩
    induction a using DirectLimit.induction with | _ i x
    induction b using DirectLimit.induction with | _ j y
    have hx : x = 1 := Subsingleton.elim _ _
    have hy : y = 1 := Subsingleton.elim _ _
    rw [hx, hy, ← DirectLimit.one_def i, ← DirectLimit.one_def j]
  exact (directLimitMulEquiv (fun _ _ _ ↦ RingHom.id ℤ)).symm.injective.subsingleton

/-- Non-vacuity witness: the constant directed system at `ℤ[√-5] = QuadraticAlgebra ℤ (-5) 0`
over `ℕ` has nontrivial Picard group on both the colimit of Picard groups and the Picard group of
the colimit ring. -/
theorem nontrivial_pic_directLimit_quadraticAlgebra_neg_five :
    let _ := constDirectedSystemRing (QuadraticAlgebra ℤ (-5) 0)
    Nontrivial (DirectLimit (fun _ : ℕ ↦ CommRing.Pic (QuadraticAlgebra ℤ (-5) 0))
      (fun _ _ _ ↦ CommRing.Pic.mapRingHom (RingHom.id (QuadraticAlgebra ℤ (-5) 0)))) ∧
      Nontrivial (CommRing.Pic (DirectLimit (fun _ : ℕ ↦ QuadraticAlgebra ℤ (-5) 0)
        (fun _ _ _ ↦ RingHom.id (QuadraticAlgebra ℤ (-5) 0)))) := by
  let _ := constDirectedSystemRing (QuadraticAlgebra ℤ (-5) 0)
  have hcard : Nat.card (CommRing.Pic (QuadraticAlgebra ℤ (-5) 0)) = 2 :=
    (Nat.card_congr (ClassGroup.equivPic (QuadraticAlgebra ℤ (-5) 0)).symm.toEquiv).trans
      TauCeti.NumberField.SqrtNegFive.natCard_classGroup_eq_two
  obtain ⟨c, hc, -⟩ :=
    (Nat.card_eq_two_iff' (1 : CommRing.Pic (QuadraticAlgebra ℤ (-5) 0))).mp hcard
  have h0_inj : Function.Injective (TauCeti.DirectLimit.Monoid.of
      (fun _ : ℕ ↦ CommRing.Pic (QuadraticAlgebra ℤ (-5) 0))
      (fun _ _ _ ↦ CommRing.Pic.mapRingHom (RingHom.id (QuadraticAlgebra ℤ (-5) 0))) 0) := by
    intro a b hab
    rw [TauCeti.DirectLimit.Monoid.of_apply, TauCeti.DirectLimit.Monoid.of_apply,
      Quotient.eq] at hab
    obtain ⟨k, _, _, hkeq⟩ := hab
    simpa [CommRing.Pic.mapRingHom_id_apply] using hkeq
  have hnt_lim : Nontrivial (DirectLimit
      (fun _ : ℕ ↦ CommRing.Pic (QuadraticAlgebra ℤ (-5) 0))
      (fun _ _ _ ↦ CommRing.Pic.mapRingHom (RingHom.id (QuadraticAlgebra ℤ (-5) 0)))) :=
    @Function.Injective.nontrivial _ _ ⟨⟨c, 1, hc⟩⟩ _ h0_inj
  refine ⟨hnt_lim, ?_⟩
  exact @Equiv.nontrivial _ _
    (directLimitMulEquiv (fun _ _ _ ↦ RingHom.id (QuadraticAlgebra ℤ (-5) 0))).symm.toEquiv
    hnt_lim

end ColimitWitnesses

end CommRing.Pic
