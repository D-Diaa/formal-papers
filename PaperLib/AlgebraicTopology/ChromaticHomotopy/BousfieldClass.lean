module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.ThickIdeal

/-!
# Bousfield Classes and the Bousfield Lattice

Given a monoidal category `C`, each object `E : C` cuts out its homological tensor-acyclicity class
`CategoryTheory.tensorAcyclic E : ObjectProperty C` (`fun X ↦ IsZero (E ⊗ X)`). Comparing
acyclicity classes by reverse inclusion defines `BousfieldLE E F` and `BousfieldEquiv E F`, whose
quotient `CategoryTheory.BousfieldClass C` embeds order-reversingly via `acyclic` into
`ObjectProperty C`.

We prove thick tensor-ideal, triangulated, shift, and coproduct permanence of `tensorAcyclic E`;
equip `BousfieldClass C` with its bounded partial order (`⊤ = mk (𝟙_ C)`, `⊥ = mk 0`), braided
tensor operation `BousfieldClass.tensor`, dualizable idempotence (`[HasRightDual E]`), biproduct
`SemilatticeSup`, `distribLatticeOfRadical`, Boolean complements from orthogonal unit triangles, and
indexed coproduct joins; and establish the four-element Boolean product algebra on `C₁ × C₂`
together with concrete witnesses in `ModuleCat.{0} ℚ`, `ModuleCat.{0} ℚ × ModuleCat.{0} ℚ`, and
`ModuleCat.{0} ℤ` (`ℚ`, `ZMod 2`, and `ℚ ⧸ ℤ`).

## Main declarations

* `CategoryTheory.tensorAcyclic`, `CategoryTheory.BousfieldLE`, `CategoryTheory.BousfieldEquiv`,
  `CategoryTheory.bousfieldSetoid`, `CategoryTheory.BousfieldClass`.
* `CategoryTheory.BousfieldClass.mk`, `CategoryTheory.BousfieldClass.acyclic`,
  `CategoryTheory.BousfieldClass.tensor`, `CategoryTheory.BousfieldClass.distribLatticeOfRadical`.
* `CategoryTheory.tensorAcyclic_self_tensor_le_of_hasRightDual`,
  `CategoryTheory.BousfieldClass.orthogonal_idempotents_of_unit_distTriang`,
  `CategoryTheory.BousfieldClass.sup_eq_top_of_unit_distTriang`,
  `CategoryTheory.BousfieldClass.four_element_boolean_prod`.
-/

@[expose] public section

open TauCeti

namespace CategoryTheory

open MonoidalCategory Limits ZeroObject Pretriangulated ExactPairing HasRightDual

universe w v v₁ v₂ u u₁ u₂

/-! ### 1. Tensor-Acyclicity Classes -/

section Helpers

private noncomputable def additiveMapBiprod {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (X Y : C) [HasBinaryBiproduct X Y] [HasBinaryBiproduct (F.obj X) (F.obj Y)] :
    F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  inv_hom_id := by ext <;> simp [← F.map_comp]

private lemma isZero_sigma_iff {C : Type u} [Category.{v} C] {I : Type w}
    [HasZeroMorphisms C] [HasCoproductsOfShape I C] (f : I → C) :
    IsZero (∐ f) ↔ ∀ i, IsZero (f i) := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · classical
    rw [IsZero.iff_id_eq_zero] at h ⊢
    have hdesc : Sigma.ι f i ≫ Sigma.desc (Pi.single i (𝟙 (f i))) = 𝟙 (f i) := by simp
    rw [← hdesc, ← Category.comp_id (Sigma.ι f i), Category.assoc, h, zero_comp, comp_zero]
  · rw [IsZero.iff_id_eq_zero]
    exact Sigma.hom_ext _ _ fun i ↦ (h i).eq_of_src _ _

end Helpers

section TensorAcyclicBasic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For an object `E` of a monoidal category `C`, `tensorAcyclic E` is the object property of
`E`-acyclic objects `X : C`, defined by `IsZero (E ⊗ X)`. -/
def tensorAcyclic (E : C) : ObjectProperty C := fun X ↦ IsZero (E ⊗ X)

/-- Definitional unfolding of `tensorAcyclic E`. -/
theorem tensorAcyclic_def (E : C) : tensorAcyclic E = fun X ↦ IsZero (E ⊗ X) := rfl

/-- An object `X` belongs to `tensorAcyclic E` if and only if `E ⊗ X` is a zero object. -/
@[simp, grind =]
lemma tensorAcyclic_iff (E X : C) : tensorAcyclic E X ↔ IsZero (E ⊗ X) := Iff.rfl

/-- Isomorphic objects have identical tensor-acyclicity classes. -/
theorem tensorAcyclic_of_iso {E F : C} (e : E ≅ F) : tensorAcyclic E = tensorAcyclic F := by
  ext X; exact (whiskerRightIso e X).isZero_iff

/-- The acyclicity class of `𝟙_ C` consists precisely of the zero objects of `C`. -/
@[simp, grind =]
theorem tensorAcyclic_unit : tensorAcyclic (𝟙_ C) = IsZero := by
  ext X; exact (λ_ X).isZero_iff

/-- An object `W : C` is `(E ⊗ F)`-acyclic if and only if `F ⊗ W` is `E`-acyclic. -/
theorem tensorAcyclic_tensor_iff (E F W : C) :
    tensorAcyclic (E ⊗ F) W ↔ tensorAcyclic E (F ⊗ W) :=
  (α_ E F W).isZero_iff

/-- For every `E : C`, `tensorAcyclic E` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsTensorAcyclic (E : C) :
    (tensorAcyclic E).IsClosedUnderIsomorphisms where
  of_iso e hX := hX.of_iso (whiskerLeftIso E e.symm)

/-- For every `E : C`, `tensorAcyclic E` is stable under retracts. -/
instance instIsStableUnderRetractsTensorAcyclic (E : C) :
    (tensorAcyclic E).IsStableUnderRetracts :=
  inferInstanceAs ((ObjectProperty.inverseImage IsZero (tensorLeft E)).IsStableUnderRetracts)

/-- Every zero object is `E`-acyclic in a monoidal preadditive category. -/
theorem tensorAcyclic_of_isZero [Preadditive C] [MonoidalPreadditive C] (E : C) {X : C}
    (hX : IsZero X) : tensorAcyclic E X :=
  (tensorLeft E).map_isZero hX

/-- The acyclicity class of a zero object in a monoidal preadditive category is `⊤`. -/
@[simp, grind =]
theorem tensorAcyclic_zero [HasZeroObject C] [Preadditive C] [MonoidalPreadditive C] :
    tensorAcyclic (0 : C) = ⊤ := by
  ext X
  simp only [tensorAcyclic_iff, Pi.top_apply, Prop.top_eq_true, iff_true]
  exact (tensorRight X).map_isZero (isZero_zero C)

/-- In a monoidal preadditive category, `tensorAcyclic E = ⊤` iff `E` is a zero object. -/
@[simp, grind =]
theorem tensorAcyclic_eq_top_iff [Preadditive C] [MonoidalPreadditive C] (E : C) :
    tensorAcyclic E = ⊤ ↔ IsZero E := by
  refine ⟨fun h ↦ ?_, fun hE ↦ ?_⟩
  · have h1 : tensorAcyclic E (𝟙_ C) := by rw [h]; trivial
    exact h1.of_iso (ρ_ E).symm
  · ext X
    simp only [tensorAcyclic_iff, Pi.top_apply, Prop.top_eq_true, iff_true]
    exact (tensorRight X).map_isZero hE

/-- Right tensor-ideal property: tensoring an `E`-acyclic object on the right with any object of a
monoidal preadditive category remains `E`-acyclic. -/
instance instIsRightTensorIdealTensorAcyclic [Preadditive C] [MonoidalPreadditive C] (E : C) :
    (tensorAcyclic E).IsRightTensorIdeal where
  prop_tensor X Y hX _ := ((tensorRight Y).map_isZero hX).of_iso (α_ E X Y).symm

/-- Left tensor-ideal property: in a braided monoidal preadditive category, tensoring any object on
the left with an `E`-acyclic object remains `E`-acyclic. -/
instance instIsLeftTensorIdealTensorAcyclic [Preadditive C] [BraidedCategory C]
    [MonoidalPreadditive C] (E : C) : (tensorAcyclic E).IsLeftTensorIdeal where
  prop_tensor X Y _ hY :=
    (((tensorRight X).map_isZero hY).of_iso (α_ E Y X).symm).of_iso (whiskerLeftIso E (β_ X Y))

/-- Two-sided tensor-ideal property of `tensorAcyclic E` in a braided monoidal preadditive
category. -/
instance instIsTensorIdealTensorAcyclic [Preadditive C] [BraidedCategory C] [MonoidalPreadditive C]
    (E : C) : (tensorAcyclic E).IsTensorIdeal where

/-- Dualizable idempotence on acyclicity classes: if `E` has a right dual in a braided monoidal
preadditive category, every `(E ⊗ E)`-acyclic object is `E`-acyclic. -/
theorem tensorAcyclic_self_tensor_le_of_hasRightDual [Preadditive C] [BraidedCategory C]
    [MonoidalPreadditive C] (E : C) [HasRightDual E] :
    tensorAcyclic (E ⊗ E) ≤ tensorAcyclic E := by
  intro X hX
  let e : ((E ⊗ Eᘁ) ⊗ E) ⊗ X ≅ Eᘁ ⊗ ((E ⊗ E) ⊗ X) :=
    whiskerRightIso (whiskerRightIso (β_ E Eᘁ) E ≪≫ α_ Eᘁ E E) X ≪≫ α_ Eᘁ (E ⊗ E) X
  let r : Retract (E ⊗ X) (Eᘁ ⊗ ((E ⊗ E) ⊗ X)) :=
    { i := ((λ_ E).inv ≫ η_ E Eᘁ ▷ E) ▷ X ≫ e.hom
      r := e.inv ≫ ((α_ E Eᘁ E).hom ≫ E ◁ ε_ E Eᘁ ≫ (ρ_ E).hom) ▷ X
      retract := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← comp_whiskerRight]
        simp only [Category.assoc, evaluation_coevaluation_assoc, Iso.inv_hom_id,
          Iso.inv_hom_id_assoc, id_whiskerRight] }
  exact ObjectProperty.prop_of_retract (P := IsZero) r ((tensorLeft Eᘁ).map_isZero hX)

/-- Binary biproducts take intersections of tensor-acyclicity classes. -/
@[simp, grind =]
theorem tensorAcyclic_biprod [Preadditive C] [HasBinaryBiproducts C] [MonoidalPreadditive C]
    (E F : C) : tensorAcyclic (E ⊞ F) = tensorAcyclic E ⊓ tensorAcyclic F := by
  ext X
  change IsZero ((E ⊞ F) ⊗ X) ↔ IsZero (E ⊗ X) ∧ IsZero (F ⊗ X)
  refine (additiveMapBiprod (tensorRight X) E F).isZero_iff.trans ?_
  refine ⟨fun h ↦ ⟨h.of_mono (biprod.inl : E ⊗ X ⟶ (E ⊗ X) ⊞ (F ⊗ X)),
    h.of_mono (biprod.inr : F ⊗ X ⟶ (E ⊗ X) ⊞ (F ⊗ X))⟩, fun ⟨hE, hF⟩ ↦ ?_⟩
  rw [IsZero.iff_id_eq_zero]
  exact biprod.hom_ext' _ _ (hE.eq_of_src _ _) (hF.eq_of_src _ _)

end TensorAcyclicBasic

section TensorAcyclicShift

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [MonoidalCategory C]

/-- Shifting `E` by any `k : ℤ` leaves `tensorAcyclic E` unchanged whenever right tensoring commutes
with `ℤ`-shifts. -/
@[simp, grind =]
theorem tensorAcyclic_shift [∀ X : C, (tensorRight X).CommShift ℤ] (E : C) (k : ℤ) :
    tensorAcyclic (E⟦k⟧) = tensorAcyclic E := by
  ext X
  simp only [tensorAcyclic_iff]
  refine (((tensorRight X).commShiftIso k).app E).isZero_iff.trans ⟨fun h ↦ ?_,
    (shiftFunctor C k).map_isZero⟩
  exact (((shiftFunctor C (-k)).map_isZero h).of_iso
    ((shiftFunctorAdd' C k (-k) 0 (add_neg_cancel k)).app (E ⊗ X))).of_iso
    ((shiftFunctorZero C ℤ).app (E ⊗ X)).symm

end TensorAcyclicShift

section TensorAcyclicTriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- When `tensorLeft E` commutes with `ℤ`-shifts and maps distinguished triangles to distinguished
triangles, `tensorAcyclic E` is a triangulated subcategory of `C`. -/
instance instIsTriangulatedTensorAcyclic (E : C) [(tensorLeft E).CommShift ℤ]
    [(tensorLeft E).IsTriangulated] : (tensorAcyclic E).IsTriangulated :=
  have : ObjectProperty.IsClosedUnderIsomorphisms (IsZero (C := C)) :=
    ⟨fun e h ↦ h.of_iso e.symm⟩
  inferInstanceAs ((ObjectProperty.inverseImage IsZero (tensorLeft E)).IsTriangulated)

/-- In a braided monoidal preadditive pretriangulated category where `tensorLeft E` commutes with
`ℤ`-shifts and preserves distinguished triangles, `tensorAcyclic E` is a thick tensor-ideal. -/
instance instIsThickTensorIdealTensorAcyclic [BraidedCategory C] [MonoidalPreadditive C] (E : C)
    [(tensorLeft E).CommShift ℤ] [(tensorLeft E).IsTriangulated] :
    (tensorAcyclic E).IsThickTensorIdeal where

end TensorAcyclicTriangulated

section TensorAcyclicCoproducts

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Whenever `C` has a zero object and `tensorLeft E` preserves `Discrete J`-colimits,
`tensorAcyclic E` is closed under `J`-indexed coproducts (`Discrete J`-colimits). -/
instance instIsClosedUnderColimitsOfShapeDiscreteTensorAcyclic (J : Type w) (E : C)
    [HasZeroObject C] [PreservesColimitsOfShape (Discrete J) (tensorLeft E)] :
    (tensorAcyclic E).IsClosedUnderColimitsOfShape (Discrete J) := by
  have : ObjectProperty.IsClosedUnderIsomorphisms (IsZero (C := C)) :=
    ⟨fun e h ↦ h.of_iso e.symm⟩
  have : ObjectProperty.IsClosedUnderColimitsOfShape (IsZero (C := C)) (Discrete J) := by
    refine ObjectProperty.IsClosedUnderColimitsOfShape.mk' ?_
    rintro _ ⟨F, hF⟩
    let _ : HasZeroMorphisms C := HasZeroObject.zeroMorphismsOfZeroObject
    rw [IsZero.iff_id_eq_zero]
    exact colimit.hom_ext fun j ↦ (hF j).eq_of_src _ _
  exact inferInstanceAs
    ((ObjectProperty.inverseImage IsZero (tensorLeft E)).IsClosedUnderColimitsOfShape (Discrete J))

/-- When `C` has `I`-indexed coproducts preserved by right tensoring, the acyclicity class of an
`I`-indexed coproduct is the intersection of the acyclicity classes of its summands. -/
@[simp, grind =]
theorem tensorAcyclic_sigma {I : Type w} [HasZeroMorphisms C] [HasCoproductsOfShape I C]
    [∀ X : C, PreservesColimitsOfShape (Discrete I) (tensorRight X)] (f : I → C) :
    tensorAcyclic (∐ f) = ⨅ i, tensorAcyclic (f i) := by
  ext X
  change IsZero ((∐ f) ⊗ X) ↔ (⨅ i, tensorAcyclic (f i)) X
  rw [iInf_apply, iInf_Prop_eq]
  exact (PreservesCoproduct.iso (tensorRight X) f).isZero_iff.trans
    (isZero_sigma_iff fun i ↦ f i ⊗ X)

end TensorAcyclicCoproducts

/-! ### 2. Bousfield Preorder, Equivalence, and Quotient `BousfieldClass C` -/

section BousfieldPreorder

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The Bousfield preorder `BousfieldLE E F` (`E ≤_B F`) holds when every `F`-acyclic object is
`E`-acyclic (`tensorAcyclic F ≤ tensorAcyclic E`). -/
def BousfieldLE (E F : C) : Prop := tensorAcyclic F ≤ tensorAcyclic E

/-- Definitional unfolding of `BousfieldLE E F`. -/
theorem bousfieldLE_def (E F : C) : BousfieldLE E F = (tensorAcyclic F ≤ tensorAcyclic E) := rfl

/-- Characterization of `BousfieldLE E F` as reverse inclusion of tensor-acyclicity classes. -/
@[simp, grind =]
lemma bousfieldLE_iff (E F : C) : BousfieldLE E F ↔ tensorAcyclic F ≤ tensorAcyclic E := Iff.rfl

/-- Bousfield equivalence `BousfieldEquiv E F` (`E ~_B F`) holds when `E` and `F` have identical
tensor-acyclicity classes (`tensorAcyclic E = tensorAcyclic F`). -/
def BousfieldEquiv (E F : C) : Prop := tensorAcyclic E = tensorAcyclic F

/-- Definitional unfolding of `BousfieldEquiv E F`. -/
theorem bousfieldEquiv_def (E F : C) :
    BousfieldEquiv E F = (tensorAcyclic E = tensorAcyclic F) := rfl

/-- Characterization of `BousfieldEquiv E F` as equality of tensor-acyclicity classes. -/
@[simp, grind =]
lemma bousfieldEquiv_iff (E F : C) : BousfieldEquiv E F ↔ tensorAcyclic E = tensorAcyclic F :=
  Iff.rfl

/-- Bousfield equivalence is the antisymmetrization of `BousfieldLE`. -/
theorem bousfieldEquiv_iff_le_and_le (E F : C) :
    BousfieldEquiv E F ↔ BousfieldLE E F ∧ BousfieldLE F E :=
  ⟨fun h ↦ ⟨h.ge, h.le⟩, fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁⟩

/-- Isomorphic objects are Bousfield equivalent. -/
theorem BousfieldEquiv.of_iso {E F : C} (e : E ≅ F) : BousfieldEquiv E F :=
  tensorAcyclic_of_iso e

end BousfieldPreorder

/-- The setoid of objects of a monoidal category `C` modulo Bousfield equivalence. -/
def bousfieldSetoid (C : Type u) [Category.{v} C] [MonoidalCategory C] : Setoid C where
  r := BousfieldEquiv
  iseqv := { refl := fun _ ↦ rfl, symm := Eq.symm, trans := Eq.trans }

/-- The quotient type of Bousfield equivalence classes `⟨E⟩` in a monoidal category `C`. -/
def BousfieldClass (C : Type u) [Category.{v} C] [MonoidalCategory C] : Type u :=
  _root_.Quotient (bousfieldSetoid C)

namespace BousfieldClass

section BasicOrder

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The Bousfield class `⟨E⟩` of an object `E : C`. -/
def mk (E : C) : BousfieldClass C := _root_.Quotient.mk (bousfieldSetoid C) E

/-- Definitional unfolding of `BousfieldClass.mk`. -/
theorem mk_def (E : C) : mk E = _root_.Quotient.mk (bousfieldSetoid C) E := rfl

/-- Every Bousfield class is represented by some object of `C`. -/
theorem mk_surjective : Function.Surjective (mk (C := C)) := _root_.Quotient.mk_surjective

/-- Induction principle for `BousfieldClass C`. -/
@[elab_as_elim]
protected theorem ind {motive : BousfieldClass C → Prop} (h : ∀ E : C, motive (mk E))
    (a : BousfieldClass C) : motive a := _root_.Quotient.ind h a

@[elab_as_elim]
private theorem ind₂ {motive : BousfieldClass C → BousfieldClass C → Prop}
    (h : ∀ E F : C, motive (mk E) (mk F)) (a b : BousfieldClass C) : motive a b :=
  _root_.Quotient.ind₂ h a b

@[elab_as_elim]
private theorem ind₃ {motive : BousfieldClass C → BousfieldClass C → BousfieldClass C → Prop}
    (h : ∀ E F G : C, motive (mk E) (mk F) (mk G)) (a b c : BousfieldClass C) : motive a b c :=
  BousfieldClass.ind (fun E ↦ ind₂ (h E) b c) a

/-- The canonical acyclicity object-property attached to a Bousfield class. -/
def acyclic : BousfieldClass C → ObjectProperty C :=
  _root_.Quotient.lift tensorAcyclic fun _ _ h ↦ h

/-- Definitional unfolding of `BousfieldClass.acyclic`. -/
theorem acyclic_def (a : BousfieldClass C) :
    a.acyclic = _root_.Quotient.lift tensorAcyclic (fun _ _ h ↦ h) a := rfl

/-- The acyclicity class of `mk E` is `tensorAcyclic E`. -/
@[simp, grind =]
lemma acyclic_mk (E : C) : (mk E).acyclic = tensorAcyclic E := rfl

/-- Two Bousfield classes with the same acyclicity class are equal. -/
theorem acyclic_injective : Function.Injective (acyclic (C := C)) :=
  fun a b ↦ ind₂ (fun _ _ h ↦ _root_.Quotient.sound h) a b

/-- Extensionality of Bousfield classes by their acyclicity object properties. -/
@[ext]
theorem ext {a b : BousfieldClass C} (h : a.acyclic = b.acyclic) : a = b :=
  acyclic_injective h

/-- Isomorphic objects determine the same Bousfield class. -/
theorem mk_of_iso {E F : C} (e : E ≅ F) : mk E = mk F := ext (tensorAcyclic_of_iso e)

/-- The reverse-inclusion partial order on `BousfieldClass C`: `a ≤ b ↔ b.acyclic ≤ a.acyclic`. -/
instance instPartialOrder : PartialOrder (BousfieldClass C) where
  le a b := b.acyclic ≤ a.acyclic
  le_refl _ := le_rfl
  le_trans _ _ _ hab hbc := hbc.trans hab
  le_antisymm _ _ hab hba := ext (le_antisymm hba hab)

/-- Ordering of Bousfield classes is reverse inclusion of acyclicity classes. -/
theorem le_iff_acyclic_le {a b : BousfieldClass C} : a ≤ b ↔ b.acyclic ≤ a.acyclic := Iff.rfl

/-- `mk E ≤ mk F` in `BousfieldClass C` if and only if `BousfieldLE E F`. -/
@[simp, grind =]
lemma mk_le_mk_iff (E F : C) : mk E ≤ mk F ↔ BousfieldLE E F := Iff.rfl

/-- `mk E = mk F` in `BousfieldClass C` if and only if `BousfieldEquiv E F`. -/
@[simp, grind =]
lemma mk_eq_mk_iff (E F : C) : mk E = mk F ↔ BousfieldEquiv E F :=
  ⟨fun h ↦ by simpa using congrArg acyclic h, fun h ↦ _root_.Quotient.sound h⟩

end BasicOrder

section BoundedOrder

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- In a monoidal preadditive category, `⊤ = mk (𝟙_ C)` is the largest Bousfield class. -/
instance instOrderTop : OrderTop (BousfieldClass C) where
  top := mk (𝟙_ C)
  le_top := BousfieldClass.ind fun E _ hX ↦ by
    rw [acyclic_mk, tensorAcyclic_unit] at hX
    exact tensorAcyclic_of_isZero E hX

/-- Explicit identification of the top Bousfield class `⊤` with `mk (𝟙_ C)`. -/
theorem top_def : (⊤ : BousfieldClass C) = mk (𝟙_ C) := rfl

/-- The acyclicity class of the top Bousfield class `⊤` is `IsZero`. -/
@[simp, grind =]
lemma acyclic_top : (⊤ : BousfieldClass C).acyclic = IsZero := tensorAcyclic_unit

/-- In a monoidal preadditive category with a zero object, `⊥ = mk 0` is least. -/
noncomputable instance instOrderBot [HasZeroObject C] : OrderBot (BousfieldClass C) where
  bot := mk 0
  bot_le := BousfieldClass.ind fun _ _ _ ↦ by rw [acyclic_mk, tensorAcyclic_zero]; trivial

/-- Explicit identification of the bottom Bousfield class `⊥` with `mk 0`. -/
theorem bot_def [HasZeroObject C] : (⊥ : BousfieldClass C) = mk 0 := rfl

/-- The acyclicity class of the bottom Bousfield class `⊥` is `⊤`. -/
@[simp, grind =]
lemma acyclic_bot [HasZeroObject C] : (⊥ : BousfieldClass C).acyclic = ⊤ := tensorAcyclic_zero

/-- Bounded order structure on `BousfieldClass C` with `⊥ = mk 0` and `⊤ = mk (𝟙_ C)`. -/
noncomputable instance instBoundedOrder [HasZeroObject C] : BoundedOrder (BousfieldClass C) where
  __ := instOrderTop
  __ := instOrderBot

/-- A Bousfield class `mk E` equals `⊥` if and only if `E` is a zero object. -/
@[simp, grind =]
theorem mk_eq_bot_iff [HasZeroObject C] (E : C) : mk E = ⊥ ↔ IsZero E := by
  rw [← acyclic_injective.eq_iff, acyclic_mk, acyclic_bot, tensorAcyclic_eq_top_iff]

/-- Top and bottom Bousfield classes coincide iff the monoidal unit `𝟙_ C` is zero. -/
@[simp]
theorem top_eq_bot_iff [HasZeroObject C] : (⊤ : BousfieldClass C) = ⊥ ↔ IsZero (𝟙_ C) :=
  mk_eq_bot_iff (𝟙_ C)

end BoundedOrder

section Shift

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [MonoidalCategory C]
  [∀ X : C, (tensorRight X).CommShift ℤ]

/-- Shifting an object by `k : ℤ` preserves its Bousfield class. -/
@[simp, grind =]
theorem mk_shift (E : C) (k : ℤ) : mk (E⟦k⟧) = mk E := ext (tensorAcyclic_shift E k)

end Shift

/-! ### 3. Tensor Operation and Dualizable Idempotence -/

section TensorOperation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Bousfield equivalence is preserved under tensoring in a braided monoidal category. -/
theorem _root_.CategoryTheory.BousfieldEquiv.tensor {E₁ E₂ F₁ F₂ : C} (hE : BousfieldEquiv E₁ E₂)
    (hF : BousfieldEquiv F₁ F₂) : BousfieldEquiv (E₁ ⊗ F₁) (E₂ ⊗ F₂) := by
  rw [bousfieldEquiv_iff] at hE hF ⊢
  have h1 : tensorAcyclic (E₁ ⊗ F₁) = tensorAcyclic (E₂ ⊗ F₁) := by
    ext W; rw [tensorAcyclic_tensor_iff, tensorAcyclic_tensor_iff, hE]
  have h2 : tensorAcyclic (F₁ ⊗ E₂) = tensorAcyclic (F₂ ⊗ E₂) := by
    ext W; rw [tensorAcyclic_tensor_iff, tensorAcyclic_tensor_iff, hF]
  exact h1.trans ((tensorAcyclic_of_iso (β_ E₂ F₁)).trans
    (h2.trans (tensorAcyclic_of_iso (β_ F₂ E₂))))

/-- The tensor operation `⟨E⟩ ⋏ ⟨F⟩ = ⟨E ⊗ F⟩` on `BousfieldClass C`. -/
def tensor : BousfieldClass C → BousfieldClass C → BousfieldClass C :=
  _root_.Quotient.map₂ (· ⊗ ·) fun _ _ hE _ _ hF ↦ BousfieldEquiv.tensor hE hF

/-- Definitional unfolding of `BousfieldClass.tensor`. -/
theorem tensor_def (a b : BousfieldClass C) :
    a.tensor b = _root_.Quotient.map₂ (· ⊗ ·)
      (fun _ _ hE _ _ hF ↦ BousfieldEquiv.tensor hE hF) a b := rfl

/-- Tensor product of representative Bousfield classes: `(mk E).tensor (mk F) = mk (E ⊗ F)`. -/
@[simp, grind =]
lemma tensor_mk (E F : C) : (mk E).tensor (mk F) = mk (E ⊗ F) := rfl

/-- Commutativity of `BousfieldClass.tensor`. -/
theorem tensor_comm (a b : BousfieldClass C) : a.tensor b = b.tensor a :=
  ind₂ (fun E F ↦ mk_of_iso (β_ E F)) a b

/-- Associativity of `BousfieldClass.tensor`. -/
theorem tensor_assoc (a b c : BousfieldClass C) :
    (a.tensor b).tensor c = a.tensor (b.tensor c) :=
  ind₃ (fun E F G ↦ mk_of_iso (α_ E F G)) a b c

/-- Monotonicity of `BousfieldClass.tensor` in both arguments. -/
theorem tensor_mono {a₁ a₂ b₁ b₂ : BousfieldClass C} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁.tensor b₁ ≤ a₂.tensor b₂ := by
  revert ha hb
  refine ind₂ (fun E₁ E₂ ↦ ind₂ (fun F₁ F₂ ha hb ↦ ?_) b₁ b₂) a₁ a₂
  have h1 : mk (E₁ ⊗ F₁) ≤ mk (E₂ ⊗ F₁) := fun W hW ↦ by
    rw [acyclic_mk, tensorAcyclic_tensor_iff] at hW ⊢; exact ha (F₁ ⊗ W) hW
  have h2 : mk (F₁ ⊗ E₂) ≤ mk (F₂ ⊗ E₂) := fun W hW ↦ by
    rw [acyclic_mk, tensorAcyclic_tensor_iff] at hW ⊢; exact hb (E₂ ⊗ W) hW
  exact (h1.trans_eq (mk_of_iso (β_ E₂ F₁))).trans (h2.trans_eq (mk_of_iso (β_ F₂ E₂)))

section PreadditiveTensor

variable [Preadditive C] [MonoidalPreadditive C]

/-- Left unitality of `BousfieldClass.tensor` at `⊤ = mk (𝟙_ C)`. -/
@[simp, grind =]
theorem top_tensor (a : BousfieldClass C) : (⊤ : BousfieldClass C).tensor a = a :=
  BousfieldClass.ind (fun E ↦ mk_of_iso (λ_ E)) a

/-- Right unitality of `BousfieldClass.tensor` at `⊤ = mk (𝟙_ C)`. -/
@[simp, grind =]
theorem tensor_top (a : BousfieldClass C) : a.tensor ⊤ = a :=
  BousfieldClass.ind (fun E ↦ mk_of_iso (ρ_ E)) a

/-- Left zero absorption of `BousfieldClass.tensor` at `⊥ = mk 0`. -/
@[simp, grind =]
theorem bot_tensor [HasZeroObject C] (a : BousfieldClass C) :
    (⊥ : BousfieldClass C).tensor a = ⊥ :=
  BousfieldClass.ind (fun E ↦ by
    rw [bot_def, tensor_mk, ← bot_def, mk_eq_bot_iff]
    exact (tensorRight E).map_isZero (isZero_zero C)) a

/-- Right zero absorption of `BousfieldClass.tensor` at `⊥ = mk 0`. -/
@[simp, grind =]
theorem tensor_bot [HasZeroObject C] (a : BousfieldClass C) : a.tensor ⊥ = ⊥ := by
  rw [tensor_comm, bot_tensor]

/-- `a.tensor b` is a lower bound for `a`. -/
theorem tensor_le_left (a b : BousfieldClass C) : a.tensor b ≤ a :=
  (tensor_mono le_rfl le_top).trans_eq (tensor_top a)

/-- `a.tensor b` is a lower bound for `b`. -/
theorem tensor_le_right (a b : BousfieldClass C) : a.tensor b ≤ b :=
  (tensor_comm a b).trans_le (tensor_le_left b a)

/-- If `tensorAcyclic (E ⊗ E) ≤ tensorAcyclic E`, then `mk E` is idempotent under `tensor`. -/
theorem tensor_self_eq_of_acyclic_le {E : C} (h : tensorAcyclic (E ⊗ E) ≤ tensorAcyclic E) :
    (mk E).tensor (mk E) = mk E :=
  le_antisymm (tensor_le_left (mk E) (mk E)) h

/-- Dualizable idempotence: if `E` has a right dual in a braided monoidal preadditive category, its
Bousfield class satisfies `(mk E).tensor (mk E) = mk E`. -/
theorem tensor_self_of_hasRightDual (E : C) [HasRightDual E] :
    (mk E).tensor (mk E) = mk E :=
  tensor_self_eq_of_acyclic_le (tensorAcyclic_self_tensor_le_of_hasRightDual E)

/-- Dualizable idempotence on object representatives:
`mk (E ⊗ E) = mk E` when `[HasRightDual E]`. -/
@[simp, grind =]
lemma mk_self_tensor_of_hasRightDual (E : C) [HasRightDual E] : mk (E ⊗ E) = mk E :=
  tensor_self_of_hasRightDual E

end PreadditiveTensor

end TensorOperation

/-! ### 4. Biproduct Joins, Radical Distributive Lattice, Boolean Complements, and Coproducts -/

section BiproductJoins

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  [MonoidalCategory C] [MonoidalPreadditive C]

/-- Bousfield equivalence is preserved under binary biproducts. -/
theorem _root_.CategoryTheory.BousfieldEquiv.biprod {E₁ E₂ F₁ F₂ : C} (hE : BousfieldEquiv E₁ E₂)
    (hF : BousfieldEquiv F₁ F₂) : BousfieldEquiv (E₁ ⊞ F₁) (E₂ ⊞ F₂) := by
  rw [bousfieldEquiv_iff] at hE hF ⊢
  rw [tensorAcyclic_biprod, tensorAcyclic_biprod, hE, hF]

/-- Binary join operation `⟨E⟩ ⊔ ⟨F⟩ = ⟨E ⊞ F⟩` on `BousfieldClass C`. -/
noncomputable def biprodSup : BousfieldClass C → BousfieldClass C → BousfieldClass C :=
  _root_.Quotient.map₂ (· ⊞ ·) fun _ _ hE _ _ hF ↦ BousfieldEquiv.biprod hE hF

private lemma biprodSup_mk (E F : C) : biprodSup (mk E) (mk F) = mk (E ⊞ F) := rfl

/-- Join-semilattice structure on `BousfieldClass C` via binary biproducts `⟨E ⊞ F⟩`. -/
noncomputable instance instSemilatticeSup : SemilatticeSup (BousfieldClass C) where
  sup := biprodSup
  le_sup_left := by
    exact ind₂ fun E F _ hX ↦ by
      rw [biprodSup_mk, acyclic_mk, tensorAcyclic_biprod] at hX; exact hX.1
  le_sup_right := by
    exact ind₂ fun E F _ hX ↦ by
      rw [biprodSup_mk, acyclic_mk, tensorAcyclic_biprod] at hX; exact hX.2
  sup_le a b c := by
    exact ind₃ (fun E F _ hEG hFG X hX ↦ by
      rw [biprodSup_mk, acyclic_mk, tensorAcyclic_biprod]
      exact ⟨hEG X hX, hFG X hX⟩) a b c

/-- Binary join of representative Bousfield classes: `mk E ⊔ mk F = mk (E ⊞ F)`. -/
@[simp, grind =]
lemma mk_sup_mk (E F : C) : mk E ⊔ mk F = mk (E ⊞ F) := rfl

/-- The acyclicity class of a binary join `a ⊔ b` is the intersection `a.acyclic ⊓ b.acyclic`. -/
@[simp, grind =]
lemma acyclic_sup (a b : BousfieldClass C) : (a ⊔ b).acyclic = a.acyclic ⊓ b.acyclic :=
  ind₂ (fun E F ↦ tensorAcyclic_biprod E F) a b

/-- Left distributivity of `BousfieldClass.tensor` over binary biproduct joins `⊔`. -/
theorem tensor_sup_left [BraidedCategory C] (a b c : BousfieldClass C) :
    a.tensor (b ⊔ c) = a.tensor b ⊔ a.tensor c :=
  ind₃ (fun E F G ↦ mk_of_iso (additiveMapBiprod (tensorLeft E) F G)) a b c

/-- Right distributivity of `BousfieldClass.tensor` over binary biproduct joins `⊔`. -/
theorem tensor_sup_right [BraidedCategory C] (a b c : BousfieldClass C) :
    (a ⊔ b).tensor c = a.tensor c ⊔ b.tensor c :=
  ind₃ (fun E F G ↦ mk_of_iso (additiveMapBiprod (tensorRight G) E F)) a b c

/-- When every object `Z : C` satisfies `tensorAcyclic (Z ⊗ Z) ≤ tensorAcyclic Z`, `tensor` is the
exact infimum and `BousfieldClass C` forms a distributive lattice. -/
@[implicit_reducible]
noncomputable def distribLatticeOfRadical [BraidedCategory C]
    (hRad : ∀ Z : C, tensorAcyclic (Z ⊗ Z) ≤ tensorAcyclic Z) :
    DistribLattice (BousfieldClass C) where
  __ := instSemilatticeSup
  inf := tensor
  inf_le_left := tensor_le_left
  inf_le_right := tensor_le_right
  le_inf a b c := BousfieldClass.ind (fun Z hab hac ↦
    (tensor_self_eq_of_acyclic_le (hRad Z)).symm.trans_le (tensor_mono hab hac)) a
  le_sup_inf a b c := by
    change (a ⊔ b).tensor (a ⊔ c) ≤ a ⊔ b.tensor c
    rw [tensor_sup_right, tensor_sup_left, tensor_sup_left]
    exact sup_le (sup_le ((tensor_le_left a a).trans le_sup_left)
      ((tensor_le_left a c).trans le_sup_left))
      (sup_le ((tensor_le_right b a).trans le_sup_left) le_sup_right)

/-- Characterization of Boolean-complement pairs `(mk E, mk F)` in `BousfieldClass C`. -/
theorem tensor_eq_bot_and_sup_eq_top_iff [HasZeroObject C] [BraidedCategory C] (E F : C) :
    (mk E).tensor (mk F) = ⊥ ∧ mk E ⊔ mk F = ⊤ ↔
      IsZero (E ⊗ F) ∧ tensorAcyclic E ⊓ tensorAcyclic F = IsZero := by
  rw [tensor_mk, mk_eq_bot_iff, mk_sup_mk, ← acyclic_injective.eq_iff, acyclic_mk, acyclic_top,
    tensorAcyclic_biprod]

end BiproductJoins

section UnitDistTriang

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [MonoidalCategory C] [MonoidalPreadditive C]

/-- For any distinguished triangle `X ⟶ 𝟙_ C ⟶ Y ⟶ X⟦1⟧` with `IsZero (X ⊗ Y)` in a braided
tensor-pretriangulated category, the Bousfield classes `mk X` and `mk Y` satisfy
`(mk X).tensor (mk Y) = ⊥`, `(mk X).tensor (mk X) = mk X`, and `(mk Y).tensor (mk Y) = mk Y`. -/
theorem orthogonal_idempotents_of_unit_distTriang [BraidedCategory C]
    {X Y : C} {f : X ⟶ 𝟙_ C} {g : 𝟙_ C ⟶ Y} {h : Y ⟶ X⟦(1 : ℤ)⟧}
    [(tensorLeft X).CommShift ℤ] [(tensorLeft X).IsTriangulated]
    [(tensorLeft Y).CommShift ℤ] [(tensorLeft Y).IsTriangulated]
    (hT : Triangle.mk f g h ∈ distTriang C) (hXY : IsZero (X ⊗ Y)) :
    (mk X).tensor (mk Y) = ⊥ ∧ (mk X).tensor (mk X) = mk X ∧ (mk Y).tensor (mk Y) = mk Y := by
  refine ⟨(mk_eq_bot_iff (X ⊗ Y)).mpr hXY, ?_, ?_⟩
  · have hTX := (tensorLeft X).map_distinguished _ hT
    have : IsIso (X ◁ f) := (Triangle.isZero₃_iff_isIso₁ _ hTX).mp hXY
    exact mk_of_iso (asIso (X ◁ f) ≪≫ ρ_ X)
  · have hTY := (tensorLeft Y).map_distinguished _ hT
    have : IsIso (Y ◁ g) := (Triangle.isZero₁_iff_isIso₂ _ hTY).mp (hXY.of_iso (β_ Y X))
    exact mk_of_iso ((asIso (Y ◁ g)).symm ≪≫ ρ_ Y)

/-- For any distinguished triangle `X ⟶ 𝟙_ C ⟶ Y ⟶ X⟦1⟧` in a tensor-pretriangulated category
with binary biproducts, `mk X ⊔ mk Y = ⊤`. -/
theorem sup_eq_top_of_unit_distTriang [HasBinaryBiproducts C]
    [∀ W : C, (tensorRight W).CommShift ℤ] [∀ W : C, (tensorRight W).IsTriangulated]
    {X Y : C} {f : X ⟶ 𝟙_ C} {g : 𝟙_ C ⟶ Y} {h : Y ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) :
    mk X ⊔ mk Y = ⊤ := by
  apply ext
  rw [acyclic_sup, acyclic_mk, acyclic_mk, acyclic_top]
  ext W
  change IsZero (X ⊗ W) ∧ IsZero (Y ⊗ W) ↔ IsZero W
  exact ⟨fun ⟨hXW, hYW⟩ ↦
    (Triangle.isZero₂_of_isZero₁₃ _ ((tensorRight W).map_distinguished _ hT) hXW hYW).of_iso
      (λ_ W).symm,
    fun hW ↦ ⟨tensorAcyclic_of_isZero X hW, tensorAcyclic_of_isZero Y hW⟩⟩

end UnitDistTriang

section CoproductJoins

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {I : Type w}
  [HasCoproductsOfShape I C]

/-- Universal least-upper-bound property of `I`-indexed coproducts in `BousfieldClass C`. -/
@[simp, grind =]
theorem mk_sigma_le_iff [HasZeroMorphisms C]
    [∀ X : C, PreservesColimitsOfShape (Discrete I) (tensorRight X)]
    (f : I → C) (b : BousfieldClass C) :
    mk (∐ f) ≤ b ↔ ∀ i, mk (f i) ≤ b :=
  BousfieldClass.ind (fun _ ↦ by
    simp only [mk_le_mk_iff, bousfieldLE_iff, tensorAcyclic_sigma, le_iInf_iff]) b

/-- Specialization of `mk_sigma_le_iff` to object representatives `mk F`. -/
theorem mk_sigma_le_mk_iff [HasZeroMorphisms C]
    [∀ X : C, PreservesColimitsOfShape (Discrete I) (tensorRight X)]
    (f : I → C) (F : C) :
    mk (∐ f) ≤ mk F ↔ ∀ i, mk (f i) ≤ mk F :=
  mk_sigma_le_iff f (mk F)

/-- Frame distributivity of `BousfieldClass.tensor` over `I`-indexed coproduct joins. -/
theorem tensor_mk_sigma [BraidedCategory C] (E : C) (f : I → C)
    [PreservesColimitsOfShape (Discrete I) (tensorLeft E)] :
    (mk E).tensor (mk (∐ f)) = mk (∐ fun i ↦ E ⊗ f i) :=
  mk_of_iso (PreservesCoproduct.iso (tensorLeft E) f)

end CoproductJoins

/-! ### 5. Four-Element Boolean Product Algebra and Concrete Witnesses -/

section ProdCoords

/-- The first-coordinate Bousfield idempotent `⟨(𝟙_ C₁, 0)⟩` in `BousfieldClass (C₁ × C₂)`. -/
noncomputable def prodCoordLeft (C₁ : Type u₁) (C₂ : Type u₂) [Category.{v₁} C₁]
    [MonoidalCategory C₁] [Category.{v₂} C₂] [HasZeroObject C₂] [MonoidalCategory C₂] :
    BousfieldClass (C₁ × C₂) := mk (𝟙_ C₁, (0 : C₂))

/-- Definitional unfolding of `prodCoordLeft`. -/
theorem prodCoordLeft_def (C₁ : Type u₁) (C₂ : Type u₂) [Category.{v₁} C₁] [MonoidalCategory C₁]
    [Category.{v₂} C₂] [HasZeroObject C₂] [MonoidalCategory C₂] :
    prodCoordLeft C₁ C₂ = mk (𝟙_ C₁, (0 : C₂)) := rfl

/-- The second-coordinate Bousfield idempotent `⟨(0, 𝟙_ C₂)⟩` in `BousfieldClass (C₁ × C₂)`. -/
noncomputable def prodCoordRight (C₁ : Type u₁) (C₂ : Type u₂) [Category.{v₁} C₁]
    [HasZeroObject C₁] [MonoidalCategory C₁] [Category.{v₂} C₂] [MonoidalCategory C₂] :
    BousfieldClass (C₁ × C₂) := mk ((0 : C₁), 𝟙_ C₂)

/-- Definitional unfolding of `prodCoordRight`. -/
theorem prodCoordRight_def (C₁ : Type u₁) (C₂ : Type u₂) [Category.{v₁} C₁] [HasZeroObject C₁]
    [MonoidalCategory C₁] [Category.{v₂} C₂] [MonoidalCategory C₂] :
    prodCoordRight C₁ C₂ = mk ((0 : C₁), 𝟙_ C₂) := rfl

private lemma isZero_prod_iff {C₁ : Type u₁} [Category.{v₁} C₁] [HasZeroMorphisms C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] [HasZeroMorphisms C₂] {X : C₁} {Y : C₂} :
    IsZero ((X, Y) : C₁ × C₂) ↔ IsZero X ∧ IsZero Y := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  exact ⟨fun h ↦ ⟨congrArg _root_.Prod.fst h, congrArg _root_.Prod.snd h⟩,
    fun ⟨h₁, h₂⟩ ↦ Prod.hom_ext h₁ h₂⟩

end ProdCoords

section ProductBooleanWitness

variable {C₁ : Type u₁} [Category.{v₁} C₁] [HasZeroObject C₁] [Preadditive C₁]
  [MonoidalCategory C₁] [SymmetricCategory C₁] [MonoidalPreadditive C₁] [HasBinaryBiproducts C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [HasZeroObject C₂] [Preadditive C₂]
  [MonoidalCategory C₂] [SymmetricCategory C₂] [MonoidalPreadditive C₂] [HasBinaryBiproducts C₂]

/-- Four-element Boolean subalgebra of `BousfieldClass (C₁ × C₂)`: whenever `¬ IsZero (𝟙_ C₁)` and
`¬ IsZero (𝟙_ C₂)`, the four classes `⊥`, `e₁ = prodCoordLeft C₁ C₂`, `e₂ = prodCoordRight C₁ C₂`,
and `⊤` are pairwise distinct, `e₁` and `e₂` are incomparable (`¬ (e₁ ≤ e₂)` and `¬ (e₂ ≤ e₁)`), and
they form mutually orthogonal idempotent Boolean complements (`e₁.tensor e₁ = e₁`,
`e₂.tensor e₂ = e₂`, `e₁.tensor e₂ = ⊥`, and `e₁ ⊔ e₂ = ⊤`). -/
theorem four_element_boolean_prod (h₁ : ¬ IsZero (𝟙_ C₁)) (h₂ : ¬ IsZero (𝟙_ C₂)) :
    let e₁ := prodCoordLeft C₁ C₂
    let e₂ := prodCoordRight C₁ C₂
    e₁.tensor e₁ = e₁ ∧ e₂.tensor e₂ = e₂ ∧ e₁.tensor e₂ = ⊥ ∧ e₁ ⊔ e₂ = ⊤ ∧
      ¬ (e₁ ≤ e₂) ∧ ¬ (e₂ ≤ e₁) ∧
      (⊥ : BousfieldClass (C₁ × C₂)) ≠ e₁ ∧ (⊥ : BousfieldClass (C₁ × C₂)) ≠ e₂ ∧
      (⊥ : BousfieldClass (C₁ × C₂)) ≠ ⊤ ∧ e₁ ≠ e₂ ∧ e₁ ≠ ⊤ ∧ e₂ ≠ ⊤ := by
  dsimp only
  have he₁_idem : (prodCoordLeft C₁ C₂).tensor (prodCoordLeft C₁ C₂) = prodCoordLeft C₁ C₂ := by
    rw [prodCoordLeft_def, tensor_mk]
    exact mk_of_iso ((λ_ (𝟙_ C₁)).prod ((tensorLeft (0 : C₂)).mapZeroObject))
  have he₂_idem : (prodCoordRight C₁ C₂).tensor (prodCoordRight C₁ C₂) = prodCoordRight C₁ C₂ := by
    rw [prodCoordRight_def, tensor_mk]
    exact mk_of_iso (((tensorLeft (0 : C₁)).mapZeroObject).prod (λ_ (𝟙_ C₂)))
  have he₁₂_bot : (prodCoordLeft C₁ C₂).tensor (prodCoordRight C₁ C₂) = ⊥ := by
    rw [prodCoordLeft_def, prodCoordRight_def, tensor_mk, mk_eq_bot_iff]
    exact isZero_prod_iff.mpr ⟨(tensorLeft (𝟙_ C₁)).map_isZero (isZero_zero C₁),
      (tensorRight (𝟙_ C₂)).map_isZero (isZero_zero C₂)⟩
  have he₁₂_sup : prodCoordLeft C₁ C₂ ⊔ prodCoordRight C₁ C₂ = ⊤ := by
    rw [prodCoordLeft_def, prodCoordRight_def, mk_sup_mk, top_def]
    exact mk_of_iso (CategoryTheory.prod.biprodComponentsIso (𝟙_ C₁, 𝟙_ C₂))
  have hnot_le₁₂ : ¬ (prodCoordLeft C₁ C₂ ≤ prodCoordRight C₁ C₂) := fun hle ↦
    h₁ ((isZero_prod_iff.mp (hle (𝟙_ C₁, (0 : C₂)) (isZero_prod_iff.mpr
      ⟨(tensorRight (𝟙_ C₁)).map_isZero (isZero_zero C₁),
        (tensorLeft (𝟙_ C₂)).map_isZero (isZero_zero C₂)⟩))).1.of_iso (λ_ (𝟙_ C₁)).symm)
  have hnot_le₂₁ : ¬ (prodCoordRight C₁ C₂ ≤ prodCoordLeft C₁ C₂) := fun hle ↦
    h₂ ((isZero_prod_iff.mp (hle ((0 : C₁), 𝟙_ C₂) (isZero_prod_iff.mpr
      ⟨(tensorLeft (𝟙_ C₁)).map_isZero (isZero_zero C₁),
        (tensorRight (𝟙_ C₂)).map_isZero (isZero_zero C₂)⟩))).2.of_iso (λ_ (𝟙_ C₂)).symm)
  exact ⟨he₁_idem, he₂_idem, he₁₂_bot, he₁₂_sup, hnot_le₁₂, hnot_le₂₁,
    fun h ↦ hnot_le₁₂ (h ▸ bot_le), fun h ↦ hnot_le₂₁ (h ▸ bot_le),
    fun h ↦ hnot_le₁₂ ((le_top.trans h.symm.le).trans bot_le),
    fun h ↦ hnot_le₁₂ h.le, fun h ↦ hnot_le₂₁ (h ▸ le_top), fun h ↦ hnot_le₁₂ (h ▸ le_top)⟩

end ProductBooleanWitness

section ProductNontrivial

variable {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [HasZeroObject C₂] [Preadditive C₂]
  [MonoidalCategory C₂] [MonoidalPreadditive C₂]

/-- `BousfieldClass (C₁ × C₂)` is nontrivial whenever `BousfieldClass C₁` is nontrivial. -/
instance instNontrivialProdLeft [HasZeroMorphisms C₁] [Nontrivial (BousfieldClass C₁)] :
    Nontrivial (BousfieldClass (C₁ × C₂)) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne (BousfieldClass C₁)
  obtain ⟨E, rfl⟩ := mk_surjective a; obtain ⟨F, rfl⟩ := mk_surjective b
  refine ⟨⟨mk (E, (0 : C₂)), mk (F, (0 : C₂)), fun h ↦ hab (ext (funext fun X ↦ propext ?_))⟩⟩
  have hX : IsZero ((E, (0 : C₂)) ⊗ (X, (0 : C₂))) ↔ IsZero ((F, (0 : C₂)) ⊗ (X, (0 : C₂))) := by
    rw [← tensorAcyclic_iff, ← tensorAcyclic_iff, (mk_eq_mk_iff _ _).mp h]
  have h0 : IsZero ((0 : C₂) ⊗ (0 : C₂)) := (tensorLeft (0 : C₂)).map_isZero (isZero_zero C₂)
  exact ⟨fun hEX ↦ (isZero_prod_iff.mp (hX.mp (isZero_prod_iff.mpr ⟨hEX, h0⟩))).1,
    fun hFX ↦ (isZero_prod_iff.mp (hX.mpr (isZero_prod_iff.mpr ⟨hFX, h0⟩))).1⟩

/-- Nontriviality of `BousfieldClass (C₁ × C₂)` whenever `¬ IsZero (𝟙_ C₁)`. -/
theorem nontrivial_prod [HasZeroObject C₁] [Preadditive C₁] [MonoidalPreadditive C₁]
    (h₁ : ¬ IsZero (𝟙_ C₁)) : Nontrivial (BousfieldClass (C₁ × C₂)) :=
  have : Nontrivial (BousfieldClass C₁) := ⟨⟨⊤, ⊥, top_eq_bot_iff.not.mpr h₁⟩⟩
  inferInstance

end ProductNontrivial

section ConcreteModuleWitnesses

private lemma not_isZero_unit_moduleCat (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsZero (𝟙_ (ModuleCat.{u} R)) := by
  intro h
  have h1 : (𝟙 (ModuleCat.of R R) : ModuleCat.of R R ⟶ ModuleCat.of R R) = 0 := h.eq_of_src _ _
  exact one_ne_zero (congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R ↦ f.hom 1) h1)

/-- `BousfieldClass (ModuleCat.{u} R)` is nontrivial over any nontrivial commutative ring `R`. -/
instance instNontrivialModuleCat (R : Type u) [CommRing R] [Nontrivial R] :
    Nontrivial (BousfieldClass (ModuleCat.{u} R)) :=
  ⟨⟨⊤, ⊥, (top_eq_bot_iff (C := ModuleCat.{u} R)).not.mpr (not_isZero_unit_moduleCat R)⟩⟩

/-- Concrete `[Nontrivial]` witness for `BousfieldClass (ModuleCat.{0} ℚ)`. -/
instance instNontrivialModuleCatRat : Nontrivial (BousfieldClass (ModuleCat.{0} ℚ)) :=
  inferInstance

/-- Concrete `[Nontrivial]` witness for `BousfieldClass (ModuleCat.{0} ℤ)`. -/
instance instNontrivialModuleCatInt : Nontrivial (BousfieldClass (ModuleCat.{0} ℤ)) :=
  inferInstance

/-- Concrete four-element Boolean Bousfield subalgebra in `ModuleCat.{0} ℚ × ModuleCat.{0} ℚ`. -/
theorem exists_four_boolean_moduleCat_rat_prod :
    let e₁ := prodCoordLeft (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
    let e₂ := prodCoordRight (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
    e₁.tensor e₁ = e₁ ∧ e₂.tensor e₂ = e₂ ∧ e₁.tensor e₂ = ⊥ ∧ e₁ ⊔ e₂ = ⊤ ∧
      ¬ (e₁ ≤ e₂) ∧ ¬ (e₂ ≤ e₁) ∧
      ⊥ ≠ e₁ ∧ ⊥ ≠ e₂ ∧ (⊥ : BousfieldClass (ModuleCat.{0} ℚ × ModuleCat.{0} ℚ)) ≠ ⊤ ∧
      e₁ ≠ e₂ ∧ e₁ ≠ ⊤ ∧ e₂ ≠ ⊤ :=
  four_element_boolean_prod (not_isZero_unit_moduleCat ℚ) (not_isZero_unit_moduleCat ℚ)

private lemma isZero_rat_tensor_zmodTwo :
    IsZero (ModuleCat.of ℤ ℚ ⊗ ModuleCat.of ℤ (ZMod 2)) := by
  rw [IsZero.iff_id_eq_zero]
  refine ModuleCat.hom_ext (TensorProduct.ext' fun q m ↦ ?_)
  change q ⊗ₜ[ℤ] m = 0
  have hq : q = (2 : ℤ) • (q / 2) := by change q = (2 : ℚ) * (q / 2); ring
  have hm : (2 : ℤ) • m = 0 := by decide +revert
  rw [hq, TensorProduct.smul_tmul, hm, TensorProduct.tmul_zero]

private lemma not_isZero_self_tensor_of_commRing (R : Type) [CommRing R] [Nontrivial R] :
    ¬ IsZero (ModuleCat.of ℤ R ⊗ ModuleCat.of ℤ R) := by
  intro h
  let f : R →ₗ[ℤ] R →ₗ[ℤ] R :=
    { toFun := fun a ↦
        { toFun := fun b ↦ a * b, map_add' := mul_add a,
          map_smul' := fun n b ↦ by
            change a * (n • b) = n • (a * b); simp [zsmul_eq_mul, mul_left_comm] }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ add_mul a₁ a₂ b
      map_smul' := fun n a ↦ LinearMap.ext fun b ↦ by
        change (n • a) * b = n • (a * b); simp [zsmul_eq_mul, mul_assoc] }
  let φ : (ModuleCat.of ℤ R ⊗ ModuleCat.of ℤ R) ⟶ ModuleCat.of ℤ R :=
    ModuleCat.ofHom (TensorProduct.lift f)
  have h1 : (1 : R) * 1 = 0 := congrArg (fun g ↦ g.hom (1 ⊗ₜ 1)) (h.eq_of_src φ 0)
  exact one_ne_zero ((mul_one (1 : R)).symm.trans h1)

/-- In `ModuleCat.{0} ℤ`, the Bousfield classes of `ℚ` and `ZMod 2` are orthogonal
(`(mk ℚ).tensor (mk (ZMod 2)) = ⊥`) and incomparable (`¬ (mk ℚ ≤ mk (ZMod 2))` and
`¬ (mk (ZMod 2) ≤ mk ℚ)`). -/
theorem incomparable_rat_zmodTwo_moduleCat_int :
    (mk (ModuleCat.of ℤ ℚ)).tensor (mk (ModuleCat.of ℤ (ZMod 2))) = ⊥ ∧
      ¬ (mk (ModuleCat.of ℤ ℚ) ≤ mk (ModuleCat.of ℤ (ZMod 2))) ∧
      ¬ (mk (ModuleCat.of ℤ (ZMod 2)) ≤ mk (ModuleCat.of ℤ ℚ)) := by
  refine ⟨(mk_eq_bot_iff _).mpr isZero_rat_tensor_zmodTwo, ?_, ?_⟩
  · rw [mk_le_mk_iff, bousfieldLE_iff]
    exact fun hle ↦ not_isZero_self_tensor_of_commRing ℚ
      (hle _ (isZero_rat_tensor_zmodTwo.of_iso (β_ _ _)))
  · rw [mk_le_mk_iff, bousfieldLE_iff]
    exact fun hle ↦ not_isZero_self_tensor_of_commRing (ZMod 2) (hle _ isZero_rat_tensor_zmodTwo)

/-- In `ModuleCat.{0} ℤ`, the divisible torsion group `ℚ ⧸ ℤ` defines a nonzero Bousfield class
`a ≠ ⊥` satisfying `a.tensor a = ⊥ ≠ a`, witnessing that `BousfieldClass.tensor` need not be
idempotent on non-dualizable objects. -/
theorem exists_non_idempotent_moduleCat_int :
    ∃ a : BousfieldClass (ModuleCat.{0} ℤ), a ≠ ⊥ ∧ a.tensor a = ⊥ ∧ a.tensor a ≠ a := by
  let sub : Submodule ℤ ℚ := Submodule.span ℤ {(1 : ℚ)}
  let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℚ ⧸ sub)
  have hM_ne : ¬ IsZero M := by
    intro h
    have h1 : Submodule.Quotient.mk (p := sub) (1 / 2 : ℚ) = 0 :=
      congrArg (fun f : M ⟶ M ↦ f.hom (Submodule.Quotient.mk (1 / 2))) (h.eq_of_src (𝟙 M) 0)
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h1
    obtain ⟨n, hn⟩ := h1
    have hmul : (2 : ℚ) * (n : ℚ) = 1 := by
      rw [zsmul_eq_mul, mul_one] at hn
      exact (congrArg (2 * ·) hn).trans (by norm_num)
    have h2z : 2 * n = 1 := by exact_mod_cast hmul
    omega
  have hMM_zero : IsZero (M ⊗ M) := by
    rw [IsZero.iff_id_eq_zero]
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y ↦ ?_)
    change x ⊗ₜ[ℤ] y = 0
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective sub x
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective sub y
    have hr : (r.den : ℤ) • Submodule.Quotient.mk (p := sub) r = 0 := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
      exact ⟨r.num, by
        rw [zsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_natCast, mul_comm]
        exact (Rat.mul_den_eq_num r).symm⟩
    have hq : Submodule.Quotient.mk (p := sub) q =
        (r.den : ℤ) • Submodule.Quotient.mk (p := sub) (q / r.den) := by
      rw [← Submodule.Quotient.mk_smul]
      exact congrArg _ (by
        rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)])
    rw [hq, TensorProduct.smul_tmul, hr, TensorProduct.tmul_zero]
  have ha_ne : mk M ≠ ⊥ := (mk_eq_bot_iff M).not.mpr hM_ne
  have ha_sq : (mk M).tensor (mk M) = ⊥ := (mk_eq_bot_iff (M ⊗ M)).mpr hMM_zero
  exact ⟨mk M, ha_ne, ha_sq, ha_sq.trans_ne ha_ne.symm⟩

end ConcreteModuleWitnesses

end BousfieldClass

end CategoryTheory
