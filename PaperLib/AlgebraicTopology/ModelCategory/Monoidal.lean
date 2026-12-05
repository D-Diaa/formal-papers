module

public import PaperLib.AlgebraicTopology.ModelCategory.PushoutProduct
public import PaperLib.AlgebraicTopology.ModelCategory.TransferredAlgebra
public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Basic
public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Gluing
public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Separation
public import PaperLib.AlgebraicTopology.ModelCategory.QuillenAdjunction.Basic
public import PaperLib.AlgebraicTopology.ModelCategory.QuillenAdjunction.DerivedAdjunction
public import PaperLib.AlgebraicTopology.ModelCategory.QuillenAdjunction.Equivalence
public import PaperLib.CategoryTheory.RegularCategory.LiftingProperties.Leibniz
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Monoidal Model Categories, Pullback-Hom Duality, the Unit Axiom, and Monoidal Homotopy Categories

This module develops Hovey's monoidal model categories (`IsMonoidalModelCategory`), the monoidal
unit axiom (`HasMonoidalUnitAxiom`), single-resolution and cofibrant-unit criteria, Joyal--Tierney
pullback-hom duality and internal-hom Quillen adjunctions in `MonoidalClosed` model categories, the
localized monoidal category structure `LocalizedHomotopyMonoidal` on the homotopy category via
`CofibrantObject C`, `[Nontrivial]` separation witnesses on `Type u` and `BoolSquareLeftProper`, and
automatic Quillen adjunctions for right-transferred model structures.

## Main declarations

- `HomotopicalAlgebra.hasMonoidalCofibrations_iff_pushoutProduct_le`,
  `HomotopicalAlgebra.hasMonoidalTrivialCofibrations_iff_pushoutProduct_le`,
  `HomotopicalAlgebra.HasMonoidalUnitAxiom`, `HomotopicalAlgebra.IsMonoidalModelCategory`.
- `HomotopicalAlgebra.hasMonoidalUnitAxiom_iff_of_cofibrant_trivialFibration`,
  `HomotopicalAlgebra.hasMonoidalUnitAxiom_iff_pResolutionObj`,
  `HomotopicalAlgebra.hasMonoidalUnitAxiom_of_isCofibrant_unit`,
  `HomotopicalAlgebra.IsMonoidalModelCategory.of_isCofibrant_unit`.
- `HomotopicalAlgebra.hasMonoidalCofibrations_iff_pullbackHom`,
  `HomotopicalAlgebra.hasMonoidalCofibrations_and_trivialCofibrations_iff_pullbackHom`,
  `HomotopicalAlgebra.instIsQuillenIhomAdjunction`, `HomotopicalAlgebra.instIsRightQuillenIhom`,
  `HomotopicalAlgebra.isFibrant_ihom_obj`,
  `HomotopicalAlgebra.weakEquivalence_ihom_map_of_isFibrant`.
- `HomotopicalAlgebra.instIsMonoidalCofibrantObjects`,
  `HomotopicalAlgebra.instIsMonoidalWeakEquivalencesCofibrantObject`,
  `HomotopicalAlgebra.LocalizedHomotopyMonoidal`,
  `HomotopicalAlgebra.toLocalizedHomotopyMonoidal`, `HomotopicalAlgebra.derivedTensorObjIso`.
- `HomotopicalAlgebra.DiscreteHomotopy.instIsMonoidalModelCategory`,
  `HomotopicalAlgebra.LeftIndiscreteHomotopy.instIsMonoidalModelCategory`,
  `HomotopicalAlgebra.LeftIndiscreteHomotopy.not_isCofibrant_unit_type`,
  `HomotopicalAlgebra.BoolSquareLeftProper.not_hasMonoidalTrivialCofibrations`,
  `HomotopicalAlgebra.BoolSquareLeftProper.not_hasMonoidalUnitAxiom`,
  `HomotopicalAlgebra.BoolSquareLeftProper.not_isMonoidalModelCategory`,
  `CategoryTheory.Adjunction.isQuillen_of_transferred`.
-/

@[expose] public section

universe v v₁ v₂ u u₁ u₂

open CategoryTheory Category Limits MonoidalCategory
open PaperLib.HomotopicalAlgebra
open PaperLib.CategoryTheory.MorphismProperty (pushoutProduct pullbackHom
  mem_pushoutProduct_of_mem mem_pullbackHom_of_mem pullbackHom_le_rlp_iff)
open scoped MonoidalCategory PaperLib.HomotopicalAlgebra

namespace HomotopicalAlgebra

private noncomputable def arrowMkIsoOfIso {C : Type u} [Category.{v} C]
    {U V : C} {h : U ⟶ V} {W : Arrow C} (e : Arrow.mk h ≅ W) :
    Arrow.mk h ≅ Arrow.mk W.hom :=
  Arrow.isoMk (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e) e.hom.w

/-! ### Part 1: Pushout-Product Class Bridges, the Unit Axiom, and Monoidal Model Categories -/

section PushoutProductClassBridges

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasPushouts C]

/-- `PaperLib.CategoryTheory.MorphismProperty.pushoutProduct` characterization of
`HasMonoidalCofibrations C` when `cofibrations C` respects isomorphisms. -/
theorem hasMonoidalCofibrations_iff_pushoutProduct_le [CategoryWithCofibrations C]
    [(cofibrations C).RespectsIso] :
    HasMonoidalCofibrations C ↔
      pushoutProduct (cofibrations C) (cofibrations C) ≤ cofibrations C := by
  rw [hasMonoidalCofibrations_iff]
  refine ⟨fun h _ _ u ⟨A, B, X, Y, f, g, hf, hg, ⟨eu⟩⟩ ↦ ?_,
    fun h A B X Y f g hf hg ↦ (cofibration_iff _).mpr
      (h _ (mem_pushoutProduct_of_mem hf.mem hg.mem))⟩
  have : Cofibration f := (cofibration_iff f).mpr hf
  have : Cofibration g := (cofibration_iff g).mpr hg
  exact ((cofibrations C).arrow_mk_iso_iff (arrowMkIsoOfIso eu)).mpr (h f g).mem

/-- `PaperLib.CategoryTheory.MorphismProperty.pushoutProduct` characterization of
`HasMonoidalTrivialCofibrations C` under `[HasMonoidalCofibrations C]` when cofibrations and
weak equivalences respect isomorphisms. -/
theorem hasMonoidalTrivialCofibrations_iff_pushoutProduct_le [CategoryWithCofibrations C]
    [CategoryWithWeakEquivalences C] [HasMonoidalCofibrations C]
    [(cofibrations C).RespectsIso] [(weakEquivalences C).RespectsIso] :
    HasMonoidalTrivialCofibrations C ↔
      pushoutProduct (trivialCofibrations C) (cofibrations C) ≤ trivialCofibrations C ∧
        pushoutProduct (cofibrations C) (trivialCofibrations C) ≤ trivialCofibrations C := by
  have : (trivialCofibrations C).RespectsIso :=
    inferInstanceAs (cofibrations C ⊓ weakEquivalences C).RespectsIso
  rw [hasMonoidalTrivialCofibrations_iff]
  refine ⟨fun ⟨hl, hr⟩ ↦ ⟨?_, ?_⟩, fun ⟨hl, hr⟩ ↦ ⟨?_, ?_⟩⟩
  · rintro _ _ u ⟨A, B, X, Y, f, g, ⟨hf, hwf⟩, hg, ⟨eu⟩⟩
    have : Cofibration f := (cofibration_iff f).mpr hf
    have : Cofibration g := (cofibration_iff g).mpr hg
    have : WeakEquivalence f := (weakEquivalence_iff f).mpr hwf
    exact ((trivialCofibrations C).arrow_mk_iso_iff (arrowMkIsoOfIso eu)).mpr
      ⟨(HasMonoidalCofibrations.cofibration_pushoutProduct f g).mem, (hl f g).mem⟩
  · rintro _ _ u ⟨A, B, X, Y, f, g, hf, ⟨hg, hwg⟩, ⟨eu⟩⟩
    have : Cofibration f := (cofibration_iff f).mpr hf
    have : Cofibration g := (cofibration_iff g).mpr hg
    have : WeakEquivalence g := (weakEquivalence_iff g).mpr hwg
    exact ((trivialCofibrations C).arrow_mk_iso_iff (arrowMkIsoOfIso eu)).mpr
      ⟨(HasMonoidalCofibrations.cofibration_pushoutProduct f g).mem, (hr f g).mem⟩
  · intro A B X Y f g hf hg hwf
    exact (weakEquivalence_iff _).mpr
      (hl _ (mem_pushoutProduct_of_mem ⟨hf.mem, hwf.mem⟩ hg.mem)).2
  · intro A B X Y f g hf hg hwg
    exact (weakEquivalence_iff _).mpr
      (hr _ (mem_pushoutProduct_of_mem hf.mem ⟨hg.mem, hwg.mem⟩)).2

end PushoutProductClassBridges

/-- Hovey's *monoidal unit axiom*: for cofibrant `X, Q : C` and weak equivalence `q : Q ⟶ 𝟙_ C`,
both `q ▷ X : Q ⊗ X ⟶ 𝟙_ C ⊗ X` and `X ◁ q : X ⊗ Q ⟶ X ⊗ 𝟙_ C` are weak equivalences. -/
class HasMonoidalUnitAxiom (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [HasInitial C] [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C] : Prop where
  /-- Right whiskering a cofibrant approximation `q : Q ⟶ 𝟙_ C` by cofibrant `X` preserves `W`. -/
  weakEquivalence_whiskerRight_of_unit :
    ∀ (X Q : C) [IsCofibrant X] [IsCofibrant Q] (q : Q ⟶ 𝟙_ C) [WeakEquivalence q],
      WeakEquivalence (q ▷ X)
  /-- Left whiskering a cofibrant approximation `q : Q ⟶ 𝟙_ C` by cofibrant `X` preserves `W`. -/
  weakEquivalence_whiskerLeft_of_unit :
    ∀ (X Q : C) [IsCofibrant X] [IsCofibrant Q] (q : Q ⟶ 𝟙_ C) [WeakEquivalence q],
      WeakEquivalence (X ◁ q)

section UnitAxiomAPI

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasInitial C]
  [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]

/-- Logical equivalence unfolding `HasMonoidalUnitAxiom C`. -/
@[grind =]
lemma hasMonoidalUnitAxiom_iff :
    HasMonoidalUnitAxiom C ↔
      (∀ (X Q : C) [IsCofibrant X] [IsCofibrant Q] (q : Q ⟶ 𝟙_ C) [WeakEquivalence q],
        WeakEquivalence (q ▷ X)) ∧
        (∀ (X Q : C) [IsCofibrant X] [IsCofibrant Q] (q : Q ⟶ 𝟙_ C) [WeakEquivalence q],
          WeakEquivalence (X ◁ q)) :=
  ⟨fun h ↦ ⟨h.weakEquivalence_whiskerRight_of_unit, h.weakEquivalence_whiskerLeft_of_unit⟩,
    fun h ↦ ⟨h.1, h.2⟩⟩

variable (C) in
/-- Propositional equality unfolding `HasMonoidalUnitAxiom C`. -/
lemma hasMonoidalUnitAxiom_def :
    HasMonoidalUnitAxiom C =
      ((∀ (X Q : C) [IsCofibrant X] [IsCofibrant Q] (q : Q ⟶ 𝟙_ C) [WeakEquivalence q],
        WeakEquivalence (q ▷ X)) ∧
        (∀ (X Q : C) [IsCofibrant X] [IsCofibrant Q] (q : Q ⟶ 𝟙_ C) [WeakEquivalence q],
          WeakEquivalence (X ◁ q))) :=
  propext hasMonoidalUnitAxiom_iff

/-- Right whiskering a cofibrant approximation `q : Q ⟶ 𝟙_ C` by a cofibrant object `X` preserves
weak equivalences under `[HasMonoidalUnitAxiom C]`. -/
theorem weakEquivalence_whiskerRight_of_unit [HasMonoidalUnitAxiom C]
    {Q : C} (q : Q ⟶ 𝟙_ C) (X : C) [IsCofibrant Q] [IsCofibrant X] [WeakEquivalence q] :
    WeakEquivalence (q ▷ X) :=
  HasMonoidalUnitAxiom.weakEquivalence_whiskerRight_of_unit X Q q

/-- Left whiskering a cofibrant approximation `q : Q ⟶ 𝟙_ C` by a cofibrant object `X` preserves
weak equivalences under `[HasMonoidalUnitAxiom C]`. -/
theorem weakEquivalence_whiskerLeft_of_unit [HasMonoidalUnitAxiom C]
    (X : C) {Q : C} (q : Q ⟶ 𝟙_ C) [IsCofibrant X] [IsCofibrant Q] [WeakEquivalence q] :
    WeakEquivalence (X ◁ q) :=
  HasMonoidalUnitAxiom.weakEquivalence_whiskerLeft_of_unit X Q q

end UnitAxiomAPI

/-- A monoidal category with a model structure is a *monoidal model category* if tensoring preserves
initial objects and the pushout-product and monoidal unit axioms hold. -/
class IsMonoidalModelCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [ModelCategory C] : Prop extends
    TensorPreservesInitial C, HasMonoidalCofibrations C,
    HasMonoidalTrivialCofibrations C, HasMonoidalUnitAxiom C

section IsMonoidalModelCategoryAPI

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [ModelCategory C]

/-- Logical equivalence unfolding `IsMonoidalModelCategory C`. -/
@[simp, grind =]
lemma isMonoidalModelCategory_iff :
    IsMonoidalModelCategory C ↔
      TensorPreservesInitial C ∧ HasMonoidalCofibrations C ∧
        HasMonoidalTrivialCofibrations C ∧ HasMonoidalUnitAxiom C :=
  ⟨fun h ↦ ⟨h.toTensorPreservesInitial, h.toHasMonoidalCofibrations,
      h.toHasMonoidalTrivialCofibrations, h.toHasMonoidalUnitAxiom⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ @IsMonoidalModelCategory.mk C _ _ _ h₁ h₂ h₃ h₄⟩

/-- Propositional equality unfolding `IsMonoidalModelCategory C`. -/
lemma isMonoidalModelCategory_def :
    IsMonoidalModelCategory C =
      (TensorPreservesInitial C ∧ HasMonoidalCofibrations C ∧
        HasMonoidalTrivialCofibrations C ∧ HasMonoidalUnitAxiom C) :=
  propext (isMonoidalModelCategory_iff C)

end IsMonoidalModelCategoryAPI

/-! ### Part 2: Unit Axiom Criteria and Closed Monoidal Pullback-Hom Duality -/

section WhiskeringQuillenAndUnitCriteria

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Left tensoring `tensorLeft X : C ⥤ C` (`X ⊗ -`) by a cofibrant object `X` is left Quillen
whenever initial objects are preserved by tensoring and the pushout-product axioms hold. -/
instance instIsLeftQuillenTensorLeft [HasPushouts C] [HasInitial C] [TensorPreservesInitial C]
    [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
    [(cofibrations C).RespectsIso] [(weakEquivalences C).RespectsIso]
    [HasMonoidalCofibrations C] [HasMonoidalTrivialCofibrations C] (X : C) [IsCofibrant X] :
    (tensorLeft X).IsLeftQuillen where
  map_cofibration g _ := cofibration_whiskerLeft X g
  map_weakEquivalence_of_cofibration g _ _ := weakEquivalence_whiskerLeft X g

/-- Right tensoring `tensorRight X : C ⥤ C` (`- ⊗ X`) by a cofibrant object `X` is left Quillen
whenever initial objects are preserved by tensoring and the pushout-product axioms hold. -/
instance instIsLeftQuillenTensorRight [HasPushouts C] [HasInitial C] [TensorPreservesInitial C]
    [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
    [(cofibrations C).RespectsIso] [(weakEquivalences C).RespectsIso]
    [HasMonoidalCofibrations C] [HasMonoidalTrivialCofibrations C] (X : C) [IsCofibrant X] :
    (tensorRight X).IsLeftQuillen where
  map_cofibration f _ := cofibration_whiskerRight f X
  map_weakEquivalence_of_cofibration f _ _ := weakEquivalence_whiskerRight f X

section ModelCategoryWhiskering
variable [ModelCategory C] [TensorPreservesInitial C]
  [HasMonoidalCofibrations C] [HasMonoidalTrivialCofibrations C]

/-- By Ken Brown's lemma, left whiskering by a cofibrant object `X` preserves all weak equivalences
between cofibrant objects. -/
theorem weakEquivalence_whiskerLeft_of_isCofibrant (X : C) [IsCofibrant X]
    {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) [IsCofibrant Y₁] [IsCofibrant Y₂] [WeakEquivalence g] :
    WeakEquivalence (X ◁ g) :=
  Functor.IsLeftQuillen.map_weakEquivalence_of_isCofibrant (tensorLeft X) g

/-- By Ken Brown's lemma, right whiskering by a cofibrant object `Y` preserves all weak equivalences
between cofibrant objects. -/
theorem weakEquivalence_whiskerRight_of_isCofibrant {X₁ X₂ : C} (f : X₁ ⟶ X₂)
    [IsCofibrant X₁] [IsCofibrant X₂] [WeakEquivalence f] (Y : C) [IsCofibrant Y] :
    WeakEquivalence (f ▷ Y) :=
  Functor.IsLeftQuillen.map_weakEquivalence_of_isCofibrant (tensorRight Y) f

/-- Tensoring two weak equivalences between cofibrant objects yields a weak equivalence. -/
theorem weakEquivalence_tensorHom_of_isCofibrant {X₁ X₂ Y₁ Y₂ : C}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂)
    [IsCofibrant X₁] [IsCofibrant X₂] [IsCofibrant Y₁] [IsCofibrant Y₂]
    [WeakEquivalence f] [WeakEquivalence g] :
    WeakEquivalence (f ⊗ₘ g) := by
  have : WeakEquivalence (f ▷ Y₁) := weakEquivalence_whiskerRight_of_isCofibrant f Y₁
  have : WeakEquivalence (X₂ ◁ g) := weakEquivalence_whiskerLeft_of_isCofibrant X₂ g
  rw [tensorHom_def]; infer_instance

/-- **Single-resolution criterion**: for any fixed cofibrant resolution `q₀ : Q₀ ⟶ 𝟙_ C` of `𝟙_ C`,
`HasMonoidalUnitAxiom C` holds iff `q₀ ▷ X` and `X ◁ q₀` are weak equivalences for cofibrant `X`. -/
theorem hasMonoidalUnitAxiom_iff_of_cofibrant_trivialFibration
    {Q₀ : C} (q₀ : Q₀ ⟶ 𝟙_ C) [IsCofibrant Q₀] [Fibration q₀] [WeakEquivalence q₀] :
    HasMonoidalUnitAxiom C ↔
      ∀ (X : C) [IsCofibrant X], WeakEquivalence (q₀ ▷ X) ∧ WeakEquivalence (X ◁ q₀) := by
  refine ⟨fun h X _ ↦ ⟨@weakEquivalence_whiskerRight_of_unit C _ _ _ _ _ h Q₀ q₀ X _ _ _,
      @weakEquivalence_whiskerLeft_of_unit C _ _ _ _ _ h X Q₀ q₀ _ _ _⟩,
    fun h ↦ { weakEquivalence_whiskerRight_of_unit := fun X Q _ _ q _ ↦ ?_
              weakEquivalence_whiskerLeft_of_unit := fun X Q _ _ q _ ↦ ?_ }⟩
  · have sq : CommSq (initial.to Q₀) (initial.to Q) q₀ q := ⟨initial.hom_ext _ _⟩
    have : WeakEquivalence sq.lift := weakEquivalence_of_postcomp_of_fac sq.fac_right
    have : WeakEquivalence (sq.lift ▷ X) := weakEquivalence_whiskerRight_of_isCofibrant sq.lift X
    have : WeakEquivalence (q₀ ▷ X) := (h X).1
    rw [← sq.fac_right, comp_whiskerRight]; infer_instance
  · have sq : CommSq (initial.to Q₀) (initial.to Q) q₀ q := ⟨initial.hom_ext _ _⟩
    have : WeakEquivalence sq.lift := weakEquivalence_of_postcomp_of_fac sq.fac_right
    have : WeakEquivalence (X ◁ sq.lift) := weakEquivalence_whiskerLeft_of_isCofibrant X sq.lift
    have : WeakEquivalence (X ◁ q₀) := (h X).2
    rw [← sq.fac_right, whiskerLeft_comp]; infer_instance

variable (C) in
/-- Specialization of the single-resolution criterion to the canonical cofibrant resolution
`CofibrantObject.HoCat.pResolutionObj (𝟙_ C)`. -/
theorem hasMonoidalUnitAxiom_iff_pResolutionObj :
    HasMonoidalUnitAxiom C ↔
      ∀ (X : C) [IsCofibrant X],
        WeakEquivalence (CofibrantObject.HoCat.pResolutionObj (𝟙_ C) ▷ X) ∧
          WeakEquivalence (X ◁ CofibrantObject.HoCat.pResolutionObj (𝟙_ C)) :=
  hasMonoidalUnitAxiom_iff_of_cofibrant_trivialFibration
    (CofibrantObject.HoCat.pResolutionObj (𝟙_ C))

variable (C) in
/-- **Cofibrant-unit automaticity**: if the monoidal unit `𝟙_ C` is cofibrant, then
`HasMonoidalUnitAxiom C` holds automatically. -/
theorem hasMonoidalUnitAxiom_of_isCofibrant_unit [IsCofibrant (𝟙_ C)] :
    HasMonoidalUnitAxiom C := by
  rw [hasMonoidalUnitAxiom_iff_of_cofibrant_trivialFibration (𝟙 (𝟙_ C))]
  intro X _; rw [id_whiskerRight, whiskerLeft_id]; exact ⟨inferInstance, inferInstance⟩

variable (C) in
/-- Constructor for `IsMonoidalModelCategory C` when the monoidal unit `𝟙_ C` is cofibrant. -/
theorem IsMonoidalModelCategory.of_isCofibrant_unit [IsCofibrant (𝟙_ C)] :
    IsMonoidalModelCategory C :=
  have : HasMonoidalUnitAxiom C := hasMonoidalUnitAxiom_of_isCofibrant_unit C
  { }

end ModelCategoryWhiskering

end WhiskeringQuillenAndUnitCriteria

section ClosedPullbackHomDuality

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [ModelCategory C] [MonoidalClosed C]

/-- Class-level pullback-hom duality: in a `MonoidalClosed` model category,
`HasMonoidalCofibrations C ↔ pullbackHom (cofibrations C) (trivialFibrations C) ≤
trivialFibrations C`. -/
theorem hasMonoidalCofibrations_iff_pullbackHom_le :
    HasMonoidalCofibrations C ↔
      pullbackHom (cofibrations C) (trivialFibrations C) ≤ trivialFibrations C := by
  rw [hasMonoidalCofibrations_iff_pushoutProduct_le]
  calc pushoutProduct (cofibrations C) (cofibrations C) ≤ cofibrations C
      ↔ pushoutProduct (cofibrations C) (cofibrations C) ≤ (trivialFibrations C).llp := by
          rw [trivialFibrations_llp C]
    _ ↔ pullbackHom (cofibrations C) (trivialFibrations C) ≤ (cofibrations C).rlp :=
          pullbackHom_le_rlp_iff.symm
    _ ↔ _ := by rw [cofibrations_rlp C]

/-- Pointwise pullback-hom duality: in a `MonoidalClosed` model category,
`HasMonoidalCofibrations C` holds iff `((Opposite.op (Arrow.mk f)) ⋔ Arrow.mk p)` is a trivial
fibration for `f ∈ Cof`, `p ∈ Fib ∩ W`. -/
theorem hasMonoidalCofibrations_iff_pullbackHom :
    HasMonoidalCofibrations C ↔
      ∀ {A B X Y : C} (f : A ⟶ B) (p : X ⟶ Y) [Cofibration f] [Fibration p] [WeakEquivalence p],
        Fibration ((Opposite.op (Arrow.mk f) ⋔ Arrow.mk p).hom) ∧
          WeakEquivalence ((Opposite.op (Arrow.mk f) ⋔ Arrow.mk p).hom) := by
  rw [hasMonoidalCofibrations_iff_pullbackHom_le]
  refine ⟨fun h A B X Y f p hf hp hwp ↦ ?_,
    fun h _ _ u ⟨A, B, X, Y, f, p, hf, ⟨hp, hwp⟩, ⟨eu⟩⟩ ↦ ?_⟩
  · exact (mem_trivialFibrations_iff _).mp
      (h _ (mem_pullbackHom_of_mem hf.mem ⟨hp.mem, hwp.mem⟩))
  · have : Cofibration f := (cofibration_iff f).mpr hf
    have : Fibration p := (fibration_iff p).mpr hp
    have : WeakEquivalence p := (weakEquivalence_iff p).mpr hwp
    obtain ⟨hf', hw'⟩ := h f p
    exact ((trivialFibrations C).arrow_mk_iso_iff (arrowMkIsoOfIso eu)).mpr ⟨hf'.mem, hw'.mem⟩

/-- Class-level Joyal--Tierney pullback-hom duality for both pushout-product axioms in a monoidal
closed model category `C`. -/
theorem hasMonoidalCofibrations_and_trivialCofibrations_iff_pullbackHom_le :
    HasMonoidalCofibrations C ∧ HasMonoidalTrivialCofibrations C ↔
      pullbackHom (cofibrations C) (fibrations C) ≤ fibrations C ∧
        pullbackHom (cofibrations C) (trivialFibrations C) ≤ trivialFibrations C ∧
        pullbackHom (trivialCofibrations C) (fibrations C) ≤ trivialFibrations C := by
  have h₁ : pushoutProduct (trivialCofibrations C) (cofibrations C) ≤ trivialCofibrations C ↔
      pullbackHom (trivialCofibrations C) (fibrations C) ≤ trivialFibrations C :=
    calc pushoutProduct (trivialCofibrations C) (cofibrations C) ≤ trivialCofibrations C
        ↔ pushoutProduct (trivialCofibrations C) (cofibrations C) ≤ (fibrations C).llp := by
            rw [fibrations_llp C]
      _ ↔ _ := pullbackHom_le_rlp_iff.symm.trans (by rw [cofibrations_rlp C])
  have h₂ : pushoutProduct (cofibrations C) (trivialCofibrations C) ≤ trivialCofibrations C ↔
      pullbackHom (cofibrations C) (fibrations C) ≤ fibrations C :=
    calc pushoutProduct (cofibrations C) (trivialCofibrations C) ≤ trivialCofibrations C
        ↔ pushoutProduct (cofibrations C) (trivialCofibrations C) ≤ (fibrations C).llp := by
            rw [fibrations_llp C]
      _ ↔ _ :=
            pullbackHom_le_rlp_iff.symm.trans (by rw [trivialCofibrations_rlp C])
  refine ⟨fun ⟨hc, htc⟩ ↦ ?_, fun ⟨hf, htf, htc⟩ ↦ ?_⟩
  · obtain ⟨hl, hr⟩ :=
      (@hasMonoidalTrivialCofibrations_iff_pushoutProduct_le C _ _ _ _ _ hc _ _).mp htc
    exact ⟨h₂.mp hr, hasMonoidalCofibrations_iff_pullbackHom_le.mp hc, h₁.mp hl⟩
  · have hc : HasMonoidalCofibrations C := hasMonoidalCofibrations_iff_pullbackHom_le.mpr htf
    exact ⟨hc, (@hasMonoidalTrivialCofibrations_iff_pushoutProduct_le C _ _ _ _ _ hc _ _).mpr
      ⟨h₁.mpr htc, h₂.mpr hf⟩⟩

/-- Pointwise pullback-hom duality for `HasMonoidalCofibrations C ∧
HasMonoidalTrivialCofibrations C` in a `MonoidalClosed` model category. -/
theorem hasMonoidalCofibrations_and_trivialCofibrations_iff_pullbackHom :
    HasMonoidalCofibrations C ∧ HasMonoidalTrivialCofibrations C ↔
      (∀ {A B X Y : C} (f : A ⟶ B) (p : X ⟶ Y) [Cofibration f] [Fibration p],
        Fibration ((Opposite.op (Arrow.mk f) ⋔ Arrow.mk p).hom)) ∧
        (∀ {A B X Y : C} (f : A ⟶ B) (p : X ⟶ Y) [Cofibration f] [Fibration p],
          (WeakEquivalence f ∨ WeakEquivalence p) →
            WeakEquivalence ((Opposite.op (Arrow.mk f) ⋔ Arrow.mk p).hom)) := by
  rw [hasMonoidalCofibrations_and_trivialCofibrations_iff_pullbackHom_le]
  refine ⟨fun ⟨hf, htf, htc⟩ ↦ ⟨fun f p hcf hfp ↦ ?_, fun f p hcf hfp hweq ↦ ?_⟩,
    fun ⟨hf, hw⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (fibration_iff _).mpr (hf _ (mem_pullbackHom_of_mem hcf.mem hfp.mem))
  · rcases hweq with hwf | hwp
    · exact (weakEquivalence_iff _).mpr
        (htc _ (mem_pullbackHom_of_mem ⟨hcf.mem, hwf.mem⟩ hfp.mem)).2
    · exact (weakEquivalence_iff _).mpr
        (htf _ (mem_pullbackHom_of_mem hcf.mem ⟨hfp.mem, hwp.mem⟩)).2
  · rintro _ _ u ⟨A, B, X, Y, f, p, hcf, hfp, ⟨eu⟩⟩
    have : Cofibration f := (cofibration_iff f).mpr hcf
    have : Fibration p := (fibration_iff p).mpr hfp
    exact ((fibrations C).arrow_mk_iso_iff (arrowMkIsoOfIso eu)).mpr (hf f p).mem
  · rintro _ _ u ⟨A, B, X, Y, f, p, hcf, ⟨hfp, hwp⟩, ⟨eu⟩⟩
    have : Cofibration f := (cofibration_iff f).mpr hcf
    have : Fibration p := (fibration_iff p).mpr hfp
    have : WeakEquivalence p := (weakEquivalence_iff p).mpr hwp
    exact ((trivialFibrations C).arrow_mk_iso_iff (arrowMkIsoOfIso eu)).mpr
      ⟨(hf f p).mem, (hw f p (Or.inr inferInstance)).mem⟩
  · rintro _ _ u ⟨A, B, X, Y, f, p, ⟨hcf, hwf⟩, hfp, ⟨eu⟩⟩
    have : Cofibration f := (cofibration_iff f).mpr hcf
    have : WeakEquivalence f := (weakEquivalence_iff f).mpr hwf
    have : Fibration p := (fibration_iff p).mpr hfp
    exact ((trivialFibrations C).arrow_mk_iso_iff (arrowMkIsoOfIso eu)).mpr
      ⟨(hf f p).mem, (hw f p (Or.inl inferInstance)).mem⟩

/-- In a monoidal closed model category satisfying both pushout-product axioms, the pullback-hom of
any cofibration `f` with any fibration `p` is a fibration. -/
instance instFibrationPullbackHom [HasMonoidalCofibrations C] [HasMonoidalTrivialCofibrations C]
    {A B X Y : C} (f : A ⟶ B) (p : X ⟶ Y) [Cofibration f] [Fibration p] :
    Fibration ((Opposite.op (Arrow.mk f) ⋔ Arrow.mk p).hom) :=
  (hasMonoidalCofibrations_and_trivialCofibrations_iff_pullbackHom.mp
    ⟨inferInstance, inferInstance⟩).1 f p

/-- In a monoidal closed model category satisfying both pushout-product axioms, the pullback-hom of
a trivial cofibration `f` with a fibration `p` is a weak equivalence. -/
instance instWeakEquivalencePullbackHomLeft [HasMonoidalCofibrations C]
    [HasMonoidalTrivialCofibrations C]
    {A B X Y : C} (f : A ⟶ B) (p : X ⟶ Y) [Cofibration f] [WeakEquivalence f] [Fibration p] :
    WeakEquivalence ((Opposite.op (Arrow.mk f) ⋔ Arrow.mk p).hom) :=
  (hasMonoidalCofibrations_and_trivialCofibrations_iff_pullbackHom.mp
    ⟨inferInstance, inferInstance⟩).2 f p (Or.inl inferInstance)

/-- In a monoidal closed model category satisfying `HasMonoidalCofibrations C`, the pullback-hom of
a cofibration `f` with a trivial fibration `p` is a weak equivalence. -/
instance instWeakEquivalencePullbackHomRight [HasMonoidalCofibrations C]
    {A B X Y : C} (f : A ⟶ B) (p : X ⟶ Y) [Cofibration f] [Fibration p] [WeakEquivalence p] :
    WeakEquivalence ((Opposite.op (Arrow.mk f) ⋔ Arrow.mk p).hom) :=
  (hasMonoidalCofibrations_iff_pullbackHom.mp inferInstance f p).2

/-- In any `MonoidalClosed` model category satisfying both pushout-product axioms, `tensorLeft A`
preserves `⊥_ C`, so `tensorRight X` (`- ⊗ X`) is left Quillen for every cofibrant `X : C`. -/
instance instIsLeftQuillenTensorRightOfMonoidalClosed
    [HasMonoidalCofibrations C] [HasMonoidalTrivialCofibrations C]
    (X : C) [IsCofibrant X] :
    (tensorRight X).IsLeftQuillen where
  map_cofibration {A B} f _ := by
    have hIA : IsInitial (A ⊗ ⊥_ C) := IsInitial.isInitialObj (tensorLeft A) (⊥_ C) initialIsInitial
    have hIB : IsInitial (B ⊗ ⊥_ C) := IsInitial.isInitialObj (tensorLeft B) (⊥_ C) initialIsInitial
    have hc : Cofibration (Arrow.mk f □ Arrow.mk (initial.to X)).hom := inferInstance
    rw [cofibration_iff] at hc ⊢
    exact ((cofibrations C).arrow_mk_iso_iff
      (isInitialRightIso f initialIsInitial hIA hIB)).mp hc
  map_weakEquivalence_of_cofibration {A B} f _ _ := by
    have hIA : IsInitial (A ⊗ ⊥_ C) := IsInitial.isInitialObj (tensorLeft A) (⊥_ C) initialIsInitial
    have hIB : IsInitial (B ⊗ ⊥_ C) := IsInitial.isInitialObj (tensorLeft B) (⊥_ C) initialIsInitial
    have hw : WeakEquivalence (Arrow.mk f □ Arrow.mk (initial.to X)).hom := inferInstance
    rw [weakEquivalence_iff] at hw ⊢
    exact ((weakEquivalences C).arrow_mk_iso_iff
      (isInitialRightIso f initialIsInitial hIA hIB)).mp hw

section ClosedIhomQuillen

variable [TensorPreservesInitial C] [HasMonoidalCofibrations C] [HasMonoidalTrivialCofibrations C]

/-- For every cofibrant object `X : C`, the internal-hom adjunction
`ihom.adjunction X : tensorLeft X ⊣ ihom X` is a Quillen adjunction. -/
instance instIsQuillenIhomAdjunction (X : C) [IsCofibrant X] :
    (ihom.adjunction X).IsQuillen where

/-- In a monoidal closed model category with initial preservation and both pushout-product axioms,
`tensorLeft X` is left Quillen for every cofibrant `X : C` via `ihom.adjunction X`. -/
theorem isLeftQuillen_tensorLeft_of_monoidalClosed (X : C) [IsCofibrant X] :
    (tensorLeft X).IsLeftQuillen :=
  (ihom.adjunction X).isLeftQuillen

/-- For every cofibrant object `X : C`, the internal-hom functor `ihom X : C ⥤ C` is right
Quillen. -/
instance instIsRightQuillenIhom (X : C) [IsCofibrant X] :
    (ihom X).IsRightQuillen :=
  (ihom.adjunction X).isRightQuillen

/-- If `X : C` is cofibrant and `Y : C` is fibrant, then `(ihom X).obj Y` is fibrant. -/
theorem isFibrant_ihom_obj (X Y : C) [IsCofibrant X] [IsFibrant Y] :
    IsFibrant ((ihom X).obj Y) :=
  (ihom.adjunction X).isFibrant_rightAdjoint_obj

/-- For any cofibrant object `X : C`, `ihom X` preserves weak equivalences between fibrant
objects. -/
theorem weakEquivalence_ihom_map_of_isFibrant (X : C) [IsCofibrant X]
    {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) [IsFibrant Y₁] [IsFibrant Y₂] [WeakEquivalence g] :
    WeakEquivalence ((ihom X).map g) :=
  (ihom.adjunction X).rightAdjoint_map_weakEquivalence g

end ClosedIhomQuillen

end ClosedPullbackHomDuality

/-! ### Part 3: Derived Monoidal Structure on the Homotopy Category -/

/-- Typeclass instance form of `isCofibrant_tensorObj`: the tensor product of two cofibrant objects
is cofibrant. -/
instance instIsCofibrantTensorObj {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [HasPushouts C] [HasInitial C] [TensorPreservesInitial C] [CategoryWithCofibrations C]
    [(cofibrations C).RespectsIso] [HasMonoidalCofibrations C]
    (X Y : C) [IsCofibrant X] [IsCofibrant Y] :
    IsCofibrant (X ⊗ Y) :=
  isCofibrant_tensorObj X Y

section CofibrantSubcategoryAndLocalization

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [ModelCategory C]
  [TensorPreservesInitial C] [HasMonoidalCofibrations C] [HasMonoidalTrivialCofibrations C]
  [IsCofibrant (𝟙_ C)]

/-- When `𝟙_ C` is cofibrant, `cofibrantObjects C` contains the monoidal unit. -/
instance instContainsUnitCofibrantObjects : (cofibrantObjects C).ContainsUnit where
  prop_unit := ‹IsCofibrant (𝟙_ C)›

/-- `cofibrantObjects C` is closed under binary tensor products `⊗`. -/
instance instTensorLECofibrantObjects :
    (cofibrantObjects C).TensorLE (cofibrantObjects C) (cofibrantObjects C) where
  prop_tensor X Y hX hY := @isCofibrant_tensorObj C _ _ _ _ _ _ _ _ X Y hX hY

/-- `cofibrantObjects C` is monoidal, endowing `CofibrantObject C` with an induced
`MonoidalCategory` structure for which `CofibrantObject.ι : CofibrantObject C ⥤ C` is strong
monoidal. -/
instance instIsMonoidalCofibrantObjects : (cofibrantObjects C).IsMonoidal where

/-- Restricted weak equivalences `weakEquivalences (CofibrantObject C)` form a monoidal morphism
property (closed under identities, composition, and left and right whiskering). -/
instance instIsMonoidalWeakEquivalencesCofibrantObject :
    (weakEquivalences (CofibrantObject C)).IsMonoidal where
  whiskerLeft X {_ _} g hg := by
    have : WeakEquivalence g.hom := (weakEquivalence_iff g.hom).mpr hg
    change weakEquivalences C (X.obj ◁ g.hom)
    rw [← weakEquivalence_iff]
    exact weakEquivalence_whiskerLeft_of_isCofibrant X.obj g.hom
  whiskerRight {_ _} f hf Y := by
    have : WeakEquivalence f.hom := (weakEquivalence_iff f.hom).mpr hf
    change weakEquivalences C (f.hom ▷ Y.obj)
    rw [← weakEquivalence_iff]
    exact weakEquivalence_whiskerRight_of_isCofibrant f.hom Y.obj

section WithLocalization

variable {H : Type u₁} [Category.{v₁} H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]

/-- Type synonym for `H` carrying the derived localized monoidal structure induced along
`CofibrantObject.ι ⋙ L` with unit `L.obj (𝟙_ C)`. -/
def LocalizedHomotopyMonoidal : Type u₁ :=
  LocalizedMonoidal (CofibrantObject.ι (C := C) ⋙ L)
    (weakEquivalences (CofibrantObject C)) (Iso.refl (L.obj (𝟙_ C)))

/-- Category structure on `LocalizedHomotopyMonoidal L`. -/
instance instCategoryLocalizedHomotopyMonoidal : Category.{v₁} (LocalizedHomotopyMonoidal L) :=
  inferInstanceAs (Category.{v₁} (LocalizedMonoidal (CofibrantObject.ι (C := C) ⋙ L)
    (weakEquivalences (CofibrantObject C)) (Iso.refl (L.obj (𝟙_ C)))))

/-- Derived localized monoidal category structure on `LocalizedHomotopyMonoidal L`. -/
noncomputable instance instMonoidalCategoryLocalizedHomotopyMonoidal :
    MonoidalCategory (LocalizedHomotopyMonoidal L) :=
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal (CofibrantObject.ι (C := C) ⋙ L)
    (weakEquivalences (CofibrantObject C)) (Iso.refl (L.obj (𝟙_ C)))))

/-- Braided derived monoidal category structure on `LocalizedHomotopyMonoidal L`. -/
noncomputable instance instBraidedCategoryLocalizedHomotopyMonoidal [BraidedCategory C] :
    BraidedCategory (LocalizedHomotopyMonoidal L) :=
  inferInstanceAs (BraidedCategory (LocalizedMonoidal (CofibrantObject.ι (C := C) ⋙ L)
    (weakEquivalences (CofibrantObject C)) (Iso.refl (L.obj (𝟙_ C)))))

/-- Symmetric derived monoidal category structure on `LocalizedHomotopyMonoidal L`. -/
noncomputable instance instSymmetricCategoryLocalizedHomotopyMonoidal [SymmetricCategory C] :
    SymmetricCategory (LocalizedHomotopyMonoidal L) :=
  inferInstanceAs (SymmetricCategory (LocalizedMonoidal (CofibrantObject.ι (C := C) ⋙ L)
    (weakEquivalences (CofibrantObject C)) (Iso.refl (L.obj (𝟙_ C)))))

/-- The canonical localization functor `CofibrantObject C ⥤ LocalizedHomotopyMonoidal L` realizing
the restricted localization `CofibrantObject.ι ⋙ L` as a strong monoidal functor. -/
def toLocalizedHomotopyMonoidal : CofibrantObject C ⥤ LocalizedHomotopyMonoidal L :=
  Localization.Monoidal.toMonoidalCategory (CofibrantObject.ι (C := C) ⋙ L)
    (weakEquivalences (CofibrantObject C)) (Iso.refl (L.obj (𝟙_ C)))

/-- Definitional equality for `toLocalizedHomotopyMonoidal`. -/
lemma toLocalizedHomotopyMonoidal_def :
    toLocalizedHomotopyMonoidal L =
      Localization.Monoidal.toMonoidalCategory (CofibrantObject.ι (C := C) ⋙ L)
        (weakEquivalences (CofibrantObject C)) (Iso.refl (L.obj (𝟙_ C))) := rfl

/-- `toLocalizedHomotopyMonoidal L` is a strong monoidal functor. -/
noncomputable instance instMonoidalToLocalizedHomotopyMonoidal :
    (toLocalizedHomotopyMonoidal L).Monoidal :=
  inferInstanceAs ((Localization.Monoidal.toMonoidalCategory (CofibrantObject.ι (C := C) ⋙ L)
    (weakEquivalences (CofibrantObject C)) (Iso.refl (L.obj (𝟙_ C)))).Monoidal)

/-- `toLocalizedHomotopyMonoidal L` is a localization functor for
`weakEquivalences (CofibrantObject C)`. -/
instance instIsLocalizationToLocalizedHomotopyMonoidal :
    (toLocalizedHomotopyMonoidal L).IsLocalization (weakEquivalences (CofibrantObject C)) :=
  inferInstanceAs ((Localization.Monoidal.toMonoidalCategory (CofibrantObject.ι (C := C) ⋙ L)
    (weakEquivalences (CofibrantObject C)) (Iso.refl (L.obj (𝟙_ C)))).IsLocalization
      (weakEquivalences (CofibrantObject C)))

/-- Natural coherence isomorphism `γ(X) ⊗^L γ(Y) ≅ γ(X ⊗ Y)` in `LocalizedHomotopyMonoidal L` for
cofibrant objects `X, Y : C`. -/
noncomputable def derivedTensorObjIso (X Y : C) [IsCofibrant X] [IsCofibrant Y] :
    (toLocalizedHomotopyMonoidal L).obj (CofibrantObject.mk X) ⊗
        (toLocalizedHomotopyMonoidal L).obj (CofibrantObject.mk Y) ≅
      (toLocalizedHomotopyMonoidal L).obj (CofibrantObject.mk (X ⊗ Y)) :=
  Localization.Monoidal.μ (CofibrantObject.ι (C := C) ⋙ L)
    (weakEquivalences (CofibrantObject C)) (Iso.refl (L.obj (𝟙_ C)))
    (CofibrantObject.mk X) (CofibrantObject.mk Y)

/-- Definitional equality for `derivedTensorObjIso`. -/
lemma derivedTensorObjIso_def (X Y : C) [IsCofibrant X] [IsCofibrant Y] :
    derivedTensorObjIso L X Y =
      Localization.Monoidal.μ (CofibrantObject.ι (C := C) ⋙ L)
        (weakEquivalences (CofibrantObject C)) (Iso.refl (L.obj (𝟙_ C)))
        (CofibrantObject.mk X) (CofibrantObject.mk Y) := rfl

/-- Naturality of `derivedTensorObjIso` in the left cofibrant variable. -/
@[reassoc (attr := simp)]
theorem derivedTensorObjIso_natural_left {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C)
    [IsCofibrant X₁] [IsCofibrant X₂] [IsCofibrant Y] :
    (toLocalizedHomotopyMonoidal L).map (CofibrantObject.homMk f) ▷
        (toLocalizedHomotopyMonoidal L).obj (CofibrantObject.mk Y) ≫
        (derivedTensorObjIso L X₂ Y).hom =
      (derivedTensorObjIso L X₁ Y).hom ≫
        (toLocalizedHomotopyMonoidal L).map (CofibrantObject.homMk (f ▷ Y)) :=
  Localization.Monoidal.μ_natural_left (CofibrantObject.ι (C := C) ⋙ L)
    (weakEquivalences (CofibrantObject C)) (Iso.refl (L.obj (𝟙_ C)))
    (CofibrantObject.homMk f) (CofibrantObject.mk Y)

/-- Naturality of `derivedTensorObjIso` in the right cofibrant variable. -/
@[reassoc (attr := simp)]
theorem derivedTensorObjIso_natural_right (X : C) {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂)
    [IsCofibrant X] [IsCofibrant Y₁] [IsCofibrant Y₂] :
    (toLocalizedHomotopyMonoidal L).obj (CofibrantObject.mk X) ◁
        (toLocalizedHomotopyMonoidal L).map (CofibrantObject.homMk g) ≫
        (derivedTensorObjIso L X Y₂).hom =
      (derivedTensorObjIso L X Y₁).hom ≫
        (toLocalizedHomotopyMonoidal L).map (CofibrantObject.homMk (X ◁ g)) :=
  Localization.Monoidal.μ_natural_right (CofibrantObject.ι (C := C) ⋙ L)
    (weakEquivalences (CofibrantObject C)) (Iso.refl (L.obj (𝟙_ C)))
    (CofibrantObject.mk X) (CofibrantObject.homMk g)

end WithLocalization

end CofibrantSubcategoryAndLocalization

/-! ### Part 4: Extremal Monoidal Model Categories and Boolean Square Separation Witnesses -/

namespace DiscreteHomotopy

variable {C : Type u} [Category.{v} C]

/-- `DiscreteHomotopy C` inherits `MonoidalCategory` from `C`. -/
instance instMonoidalCategory [MonoidalCategory C] : MonoidalCategory (DiscreteHomotopy C) :=
  inferInstanceAs (MonoidalCategory C)

/-- `DiscreteHomotopy C` inherits `BraidedCategory` from `C`. -/
instance instBraidedCategory [MonoidalCategory C] [BraidedCategory C] :
    BraidedCategory (DiscreteHomotopy C) := inferInstanceAs (BraidedCategory C)

/-- `DiscreteHomotopy C` inherits `SymmetricCategory` from `C`. -/
instance instSymmetricCategory [MonoidalCategory C] [SymmetricCategory C] :
    SymmetricCategory (DiscreteHomotopy C) := inferInstanceAs (SymmetricCategory C)

/-- `DiscreteHomotopy C` inherits `CartesianMonoidalCategory` from `C`. -/
instance instCartesianMonoidalCategory [CartesianMonoidalCategory C] :
    CartesianMonoidalCategory (DiscreteHomotopy C) := inferInstanceAs (CartesianMonoidalCategory C)

/-- `DiscreteHomotopy C` inherits `MonoidalClosed` from `C`. -/
instance instMonoidalClosed [MonoidalCategory C] [MonoidalClosed C] :
    MonoidalClosed (DiscreteHomotopy C) := inferInstanceAs (MonoidalClosed C)

/-- `DiscreteHomotopy C` inherits `TensorPreservesInitial` from `C`. -/
instance instTensorPreservesInitial [MonoidalCategory C] [TensorPreservesInitial C] :
    TensorPreservesInitial (DiscreteHomotopy C) := inferInstanceAs (TensorPreservesInitial C)

/-- Every object of `DiscreteHomotopy C` is cofibrant. -/
instance instIsCofibrant [HasInitial C] (X : DiscreteHomotopy C) : IsCofibrant X :=
  (isCofibrant_iff' X).mpr trivial

/-- `DiscreteHomotopy C` satisfies `HasMonoidalCofibrations` as all morphisms are cofibrations. -/
instance instHasMonoidalCofibrations [HasPushouts C] [MonoidalCategory C] :
    HasMonoidalCofibrations (DiscreteHomotopy C) where
  cofibration_pushoutProduct _ _ := inferInstance

/-- `DiscreteHomotopy C` satisfies `HasMonoidalTrivialCofibrations` because pushout-products with
isomorphisms are isomorphisms. -/
instance instHasMonoidalTrivialCofibrations [HasPushouts C] [MonoidalCategory C] :
    HasMonoidalTrivialCofibrations (DiscreteHomotopy C) where
  weakEquivalence_pushoutProduct_left f g _ _ hwf := by
    have : IsIso (homToBase f) := (weakEquivalence_iff' f).mp hwf
    exact (weakEquivalence_iff' _).mpr
      (isIso_pushoutProduct_left (homToBase f) (homToBase g))
  weakEquivalence_pushoutProduct_right f g _ _ hwg := by
    have : IsIso (homToBase g) := (weakEquivalence_iff' g).mp hwg
    exact (weakEquivalence_iff' _).mpr
      (isIso_pushoutProduct_right (homToBase f) (homToBase g))

/-- `DiscreteHomotopy C` satisfies `HasMonoidalUnitAxiom` as whiskering preserves isomorphisms. -/
instance instHasMonoidalUnitAxiom [HasInitial C] [MonoidalCategory C] :
    HasMonoidalUnitAxiom (DiscreteHomotopy C) where
  weakEquivalence_whiskerRight_of_unit X _ _ _ q hq := by
    have : IsIso q := (weakEquivalence_iff' q).mp hq
    exact (weakEquivalence_iff' (q ▷ X)).mpr inferInstance
  weakEquivalence_whiskerLeft_of_unit X _ _ _ q hq := by
    have : IsIso q := (weakEquivalence_iff' q).mp hq
    exact (weakEquivalence_iff' (X ◁ q)).mpr inferInstance

/-- `DiscreteHomotopy C` is a monoidal model category whenever `TensorPreservesInitial C` holds. -/
instance instIsMonoidalModelCategory [HasFiniteLimits C] [HasFiniteColimits C]
    [MonoidalCategory C] [TensorPreservesInitial C] :
    IsMonoidalModelCategory (DiscreteHomotopy C) where

end DiscreteHomotopy

namespace LeftIndiscreteHomotopy

variable {C : Type u} [Category.{v} C]

/-- `LeftIndiscreteHomotopy C` inherits `MonoidalCategory` from `C`. -/
instance instMonoidalCategory [MonoidalCategory C] : MonoidalCategory (LeftIndiscreteHomotopy C) :=
  inferInstanceAs (MonoidalCategory C)

/-- `LeftIndiscreteHomotopy C` inherits `BraidedCategory` from `C`. -/
instance instBraidedCategory [MonoidalCategory C] [BraidedCategory C] :
    BraidedCategory (LeftIndiscreteHomotopy C) := inferInstanceAs (BraidedCategory C)

/-- `LeftIndiscreteHomotopy C` inherits `SymmetricCategory` from `C`. -/
instance instSymmetricCategory [MonoidalCategory C] [SymmetricCategory C] :
    SymmetricCategory (LeftIndiscreteHomotopy C) := inferInstanceAs (SymmetricCategory C)

/-- `LeftIndiscreteHomotopy C` inherits `CartesianMonoidalCategory` from `C`. -/
instance instCartesianMonoidalCategory [CartesianMonoidalCategory C] :
    CartesianMonoidalCategory (LeftIndiscreteHomotopy C) :=
  inferInstanceAs (CartesianMonoidalCategory C)

/-- `LeftIndiscreteHomotopy C` inherits `MonoidalClosed` from `C`. -/
instance instMonoidalClosed [MonoidalCategory C] [MonoidalClosed C] :
    MonoidalClosed (LeftIndiscreteHomotopy C) := inferInstanceAs (MonoidalClosed C)

/-- `LeftIndiscreteHomotopy C` inherits `TensorPreservesInitial` from `C`. -/
instance instTensorPreservesInitial [MonoidalCategory C] [TensorPreservesInitial C] :
    TensorPreservesInitial (LeftIndiscreteHomotopy C) :=
  inferInstanceAs (TensorPreservesInitial C)

/-- `LeftIndiscreteHomotopy C` satisfies `HasMonoidalCofibrations` because pushout-products of
isomorphisms are isomorphisms. -/
instance instHasMonoidalCofibrations [HasPushouts C] [MonoidalCategory C] :
    HasMonoidalCofibrations (LeftIndiscreteHomotopy C) where
  cofibration_pushoutProduct f g hf _ := by
    have : IsIso (homToBase f) := (cofibration_iff' f).mp hf
    exact (cofibration_iff' _).mpr
      (isIso_pushoutProduct_left (homToBase f) (homToBase g))

/-- `LeftIndiscreteHomotopy C` satisfies `HasMonoidalTrivialCofibrations` since `W = ⊤`. -/
instance instHasMonoidalTrivialCofibrations [HasPushouts C] [MonoidalCategory C] :
    HasMonoidalTrivialCofibrations (LeftIndiscreteHomotopy C) where
  weakEquivalence_pushoutProduct_left _ _ := inferInstance
  weakEquivalence_pushoutProduct_right _ _ := inferInstance

/-- `LeftIndiscreteHomotopy C` satisfies `HasMonoidalUnitAxiom` since `W = ⊤`. -/
instance instHasMonoidalUnitAxiom [HasInitial C] [MonoidalCategory C] :
    HasMonoidalUnitAxiom (LeftIndiscreteHomotopy C) where
  weakEquivalence_whiskerRight_of_unit _ _ _ _ _ _ := inferInstance
  weakEquivalence_whiskerLeft_of_unit _ _ _ _ _ _ := inferInstance

/-- `LeftIndiscreteHomotopy C` is a monoidal model category under `TensorPreservesInitial C`. -/
instance instIsMonoidalModelCategory [HasFiniteLimits C] [HasFiniteColimits C]
    [MonoidalCategory C] [TensorPreservesInitial C] :
    IsMonoidalModelCategory (LeftIndiscreteHomotopy C) where

/-- On `Type u`, the terminal monoidal unit `𝟙_ (LeftIndiscreteHomotopy (Type u))` is *not*
cofibrant in the left-indiscrete homotopy structure (since `∅ → {*}` is not a bijection). -/
theorem not_isCofibrant_unit_type :
    ¬ IsCofibrant (𝟙_ (LeftIndiscreteHomotopy (Type u))) := by
  rw [isCofibrant_iff_nonempty_isInitial]; rintro ⟨hInit⟩
  exact PEmpty.elim ((homToBase (hInit.to (of PEmpty.{u + 1}))) (PUnit.unit : 𝟙_ (Type u)))

end LeftIndiscreteHomotopy

/-- On `Type u`, `DiscreteHomotopy (Type u)` is a `[Nontrivial]` Cartesian closed monoidal model
category whose monoidal unit is cofibrant. -/
theorem isMonoidalModelCategory_discrete_type :
    IsMonoidalModelCategory (DiscreteHomotopy (Type u)) ∧
      IsCofibrant (𝟙_ (DiscreteHomotopy (Type u))) :=
  ⟨inferInstance, inferInstance⟩

/-- On `Type u`, `LeftIndiscreteHomotopy (Type u)` is a `[Nontrivial]` Cartesian closed monoidal
model category satisfying `HasMonoidalUnitAxiom` whose monoidal unit is *not* cofibrant. -/
theorem isMonoidalModelCategory_leftIndiscrete_type :
    IsMonoidalModelCategory (LeftIndiscreteHomotopy (Type u)) ∧
      ¬ IsCofibrant (𝟙_ (LeftIndiscreteHomotopy (Type u))) :=
  ⟨inferInstance, LeftIndiscreteHomotopy.not_isCofibrant_unit_type⟩

namespace BoolSquareLeftProper

/-- Cartesian monoidal structure `(BoolSquareLeftProper, ⊓, ⊤)` induced by `SemilatticeInf`. -/
noncomputable instance instCartesianMonoidalCategory :
    CartesianMonoidalCategory BoolSquareLeftProper :=
  SemilatticeInf.cartesianMonoidalCategory BoolSquareLeftProper

/-- Braided monoidal structure on `(BoolSquareLeftProper, ⊓, ⊤)`. -/
noncomputable instance instBraidedCategory : BraidedCategory BoolSquareLeftProper :=
  SemilatticeInf.braidedCategory BoolSquareLeftProper

/-- Symmetric monoidal structure on `(BoolSquareLeftProper, ⊓, ⊤)`. -/
noncomputable instance instSymmetricCategory : SymmetricCategory BoolSquareLeftProper :=
  CartesianMonoidalCategory.toSymmetricCategory

/-- In `(BoolSquareLeftProper, ⊓, ⊤)`, tensoring with `⊥` on either side yields `⊥` and therefore
preserves initial objects. -/
instance instTensorPreservesInitial : TensorPreservesInitial BoolSquareLeftProper where
  isInitial_tensorLeft X I hI := by
    have hbot : X ⊗ I = ⊥ := eq_bot_iff.mpr (inf_le_right.trans (leOfHom (hI.to ⊥)))
    exact ⟨(Preorder.isInitialBot BoolSquareLeftProper).ofIso (eqToIso hbot.symm)⟩
  isInitial_tensorRight X I hI := by
    have hbot : I ⊗ X = ⊥ := eq_bot_iff.mpr (inf_le_left.trans (leOfHom (hI.to ⊥)))
    exact ⟨(Preorder.isInitialBot BoolSquareLeftProper).ofIso (eqToIso hbot.symm)⟩

/-- `(BoolSquareLeftProper, ⊓, ⊤)` satisfies `HasMonoidalCofibrations` because every morphism is a
cofibration. -/
instance instHasMonoidalCofibrations : HasMonoidalCofibrations BoolSquareLeftProper where
  cofibration_pushoutProduct _ _ := inferInstance

/-- Every object of `BoolSquareLeftProper` is cofibrant. -/
instance instIsCofibrant (X : BoolSquareLeftProper) : IsCofibrant X := inferInstance

/-- Explicit arrow isomorphism `((bot ⟶ elA) □ (elB ⟶ top)) ≅ (bot ⟶ elA)` in
`(BoolSquareLeftProper, ⊓, ⊤)`. -/
noncomputable def pushoutProductBotToElAElBToTopIso :
    (Arrow.mk (homOfLE (by rw [← toPair_le_toPair, toPair_bot, toPair_elA]; decide) : bot ⟶ elA) □
      Arrow.mk (homOfLE (by rw [← toPair_le_toPair, toPair_elB, toPair_top]; decide) :
        elB ⟶ top)) ≅
      Arrow.mk (homOfLE (by rw [← toPair_le_toPair, toPair_bot, toPair_elA]; decide) :
        bot ⟶ elA) := by
  let f : bot ⟶ elA := homOfLE (by rw [← toPair_le_toPair, toPair_bot, toPair_elA]; decide)
  let g : elB ⟶ top := homOfLE (by rw [← toPair_le_toPair, toPair_elB, toPair_top]; decide)
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor BoolSquareLeftProper) f g
  have hpt : sq.pt = bot :=
    le_antisymm
      (leOfHom (sq.isPushout.desc
        (homOfLE (by change elA ⊓ elB ≤ bot; rw [← toPair_le_toPair]; decide))
        (homOfLE (by change bot ⊓ top ≤ bot; rw [← toPair_le_toPair]; decide))
        (Subsingleton.elim _ _)))
      (by rw [← toPair_le_toPair, toPair_bot]; exact bot_le)
  have hright : elA ⊗ top = elA := ext (by change toPair (elA ⊓ top) = toPair elA; decide)
  exact Arrow.isoMk (eqToIso hpt) (eqToIso hright) (Subsingleton.elim _ _)

/-- `(BoolSquareLeftProper, ⊓, ⊤)` fails `HasMonoidalTrivialCofibrations`: for `f = (bot ⟶ elA) ∈
Cof` and `g = (elB ⟶ top) ∈ Cof ∩ W`, `(f □ g)` is isomorphic to `bot ⟶ elA ∉ W`. -/
theorem not_hasMonoidalTrivialCofibrations :
    ¬ HasMonoidalTrivialCofibrations BoolSquareLeftProper := by
  intro htc
  let f : bot ⟶ elA := homOfLE (by rw [← toPair_le_toPair, toPair_bot, toPair_elA]; decide)
  let g : elB ⟶ top := homOfLE (by rw [← toPair_le_toPair, toPair_elB, toPair_top]; decide)
  have hwg : WeakEquivalence g := by
    rw [weakEquivalence_iff', toPair_elB, toPair_top]; exact Or.inr ⟨rfl, rfl⟩
  have hw := @HasMonoidalTrivialCofibrations.weakEquivalence_pushoutProduct_right
    BoolSquareLeftProper _ _ _ _ _ htc _ _ _ _ f g inferInstance inferInstance hwg
  have hmem : weakEquivalences BoolSquareLeftProper f :=
    ((weakEquivalences BoolSquareLeftProper).arrow_mk_iso_iff
      pushoutProductBotToElAElBToTopIso).mp hw.mem
  have hw' := (weakEquivalence_iff' f).mp ⟨hmem⟩
  rw [← toPair_inj, toPair_bot, toPair_elA] at hw'
  revert hw'; decide

/-- `(BoolSquareLeftProper, ⊓, ⊤)` also fails `HasMonoidalUnitAxiom`: for `q = (elB ⟶ top) ∈ W`
with cofibrant `elB` and cofibrant `X = elA`, `q ▷ elA` is `bot ⟶ elA ∉ W`. -/
theorem not_hasMonoidalUnitAxiom : ¬ HasMonoidalUnitAxiom BoolSquareLeftProper := by
  intro hu
  let q : elB ⟶ 𝟙_ BoolSquareLeftProper := homOfLE (by change elB ≤ ⊤; exact le_top)
  have hq : WeakEquivalence q := by
    rw [weakEquivalence_iff', toPair_elB,
      show toPair (𝟙_ BoolSquareLeftProper) = (true, true) from rfl]
    exact Or.inr ⟨rfl, rfl⟩
  have hw := @weakEquivalence_whiskerRight_of_unit BoolSquareLeftProper _ _ _ _ _ hu
    elB q elA inferInstance inferInstance hq
  have hsrc : elB ⊗ elA = bot := ext (by change toPair (elB ⊓ elA) = toPair bot; decide)
  have htgt : (𝟙_ BoolSquareLeftProper) ⊗ elA = elA :=
    ext (by change toPair (⊤ ⊓ elA) = toPair elA; decide)
  have hw' := (weakEquivalence_iff' (q ▷ elA)).mp hw
  rw [hsrc, htgt, ← toPair_inj, toPair_bot, toPair_elA] at hw'
  revert hw'; decide

/-- `(BoolSquareLeftProper, ⊓, ⊤)` is *not* a monoidal model category. -/
theorem not_isMonoidalModelCategory : ¬ IsMonoidalModelCategory BoolSquareLeftProper :=
  fun h ↦ not_hasMonoidalTrivialCofibrations h.toHasMonoidalTrivialCofibrations

end BoolSquareLeftProper

/-- `[Nontrivial]` positive and negative separation witnesses for `IsMonoidalModelCategory`,
`HasMonoidalUnitAxiom`, `HasMonoidalTrivialCofibrations`, and unit cofibrancy. -/
theorem monoidal_model_category_separation_witnesses :
    (Nontrivial (DiscreteHomotopy (Type u)) ∧
      IsMonoidalModelCategory (DiscreteHomotopy (Type u)) ∧
      HasMonoidalUnitAxiom (DiscreteHomotopy (Type u)) ∧
      IsCofibrant (𝟙_ (DiscreteHomotopy (Type u)))) ∧
    (Nontrivial (LeftIndiscreteHomotopy (Type u)) ∧
      IsMonoidalModelCategory (LeftIndiscreteHomotopy (Type u)) ∧
      HasMonoidalUnitAxiom (LeftIndiscreteHomotopy (Type u)) ∧
      ¬ IsCofibrant (𝟙_ (LeftIndiscreteHomotopy (Type u)))) ∧
    (Nontrivial BoolSquareLeftProper ∧
      TensorPreservesInitial BoolSquareLeftProper ∧
      HasMonoidalCofibrations BoolSquareLeftProper ∧
      IsCofibrant (𝟙_ BoolSquareLeftProper) ∧
      ¬ HasMonoidalTrivialCofibrations BoolSquareLeftProper ∧
      ¬ HasMonoidalUnitAxiom BoolSquareLeftProper ∧
      ¬ IsMonoidalModelCategory BoolSquareLeftProper) := by
  have : Nontrivial (Type u) := ⟨PEmpty, PUnit, fun h ↦ PEmpty.elim (Equiv.cast h.symm PUnit.unit)⟩
  exact ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance, LeftIndiscreteHomotopy.not_isCofibrant_unit_type⟩,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance,
      BoolSquareLeftProper.not_hasMonoidalTrivialCofibrations,
      BoolSquareLeftProper.not_hasMonoidalUnitAxiom,
      BoolSquareLeftProper.not_isMonoidalModelCategory⟩⟩

end HomotopicalAlgebra

/-! ### Part 5: Right-Transferred Model Structures and Quillen Adjunctions -/

namespace CategoryTheory

open HomotopicalAlgebra

/-- If `fibrations D = transferredFibrations U` and `weakEquivalences D =
transferredWeakEquivalences U`, then `U : D ⥤ C` is a right Quillen functor. -/
theorem Functor.isRightQuillen_of_transferred
    {C : Type u₁} [Category.{v₁} C] [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    {D : Type u₂} [Category.{v₂} D] [CategoryWithFibrations D] [CategoryWithWeakEquivalences D]
    (U : D ⥤ C)
    (hfib : fibrations D = transferredFibrations U)
    (hweq : weakEquivalences D = transferredWeakEquivalences U) :
    U.IsRightQuillen where
  map_fibration g hg := by
    have hg' : fibrations D g := hg.mem
    rwa [hfib, mem_transferredFibrations_iff] at hg'
  map_weakEquivalence_of_fibration g _ hw := by
    have hw' : weakEquivalences D g := hw.mem
    rwa [hweq, mem_transferredWeakEquivalences_iff] at hw'

/-- Any adjunction `adj : F ⊣ U` into a model category `D` with right-transferred fibrations and
weak equivalences along `U` is a Quillen adjunction. -/
theorem Adjunction.isQuillen_of_transferred_right
    {C : Type u₁} [Category.{v₁} C] [ModelCategory C]
    {D : Type u₂} [Category.{v₂} D] [ModelCategory D]
    {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)
    (hfib : fibrations D = transferredFibrations U)
    (hweq : weakEquivalences D = transferredWeakEquivalences U) :
    adj.IsQuillen :=
  adj.isQuillen_iff_isRightQuillen.mpr (Functor.isRightQuillen_of_transferred U hfib hweq)

/-- For `adj : F ⊣ U` between model categories with right-transferred fibrations and weak
equivalences along `U`, both `U.IsRightQuillen` and `adj.IsQuillen` hold. -/
theorem Adjunction.isQuillen_of_transferred
    {C : Type u₁} [Category.{v₁} C] [ModelCategory C]
    {D : Type u₂} [Category.{v₂} D] [ModelCategory D]
    {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)
    (hfib : fibrations D = transferredFibrations U)
    (hweq : weakEquivalences D = transferredWeakEquivalences U) :
    U.IsRightQuillen ∧ adj.IsQuillen :=
  ⟨Functor.isRightQuillen_of_transferred U hfib hweq,
    adj.isQuillen_of_transferred_right hfib hweq⟩

end CategoryTheory
