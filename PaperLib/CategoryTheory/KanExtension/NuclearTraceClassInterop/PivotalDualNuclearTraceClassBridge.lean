module

public import PaperLib.CategoryTheory.Monoidal.TraceClass
public import TauCeti.Algebra.Category.FGModuleCat.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.LeftDual
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric

import TauCeti.Algebra.Category.FGModuleCat.Pivotal
import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed

/-!
# Pivotal Dualities, Nuclearity, and Trace-Class Interoperability

This module bridges pivotal and spherical categorical trace theory
(`TauCeti.CategoryTheory.Monoidal.Pivotal`) with internal-Hom duality, trace-class morphisms, and
nuclear objects in monoidal closed categories (`PaperLib.CategoryTheory.Monoidal.TraceClass`).
All results are proved under standard Lean axioms without additional axioms or megatheorems.

## Main declarations

### 1. Left/right dual isomorphisms and pivotal traces
* `CategoryTheory.SphericalTracedInterop.leftDualIsoRightDual_leftTrace_formula`,
  `CategoryTheory.SphericalTracedInterop.leftDualIsoRightDual_rightTrace_formula`:
  expressions for `TauCeti.leftTrace` and `TauCeti.rightTrace` in terms of
  `TauCeti.leftDualIsoRightDual`.
* `CategoryTheory.SphericalTracedInterop.leftDualIsoRightDual_trace_eq`:
  left and right pivotal traces swap under the left adjoint mate `ᘁf`.
* `CategoryTheory.SphericalTracedInterop.leftDim_leftDual_eq_rightDim`,
  `CategoryTheory.SphericalTracedInterop.rightDim_leftDual_eq_leftDim`,
  `CategoryTheory.SphericalTracedInterop.sphericalTrace_leftAdjointMate`,
  `CategoryTheory.SphericalTracedInterop.quantumDim_leftDual`:
  dimension and spherical trace identities for left duals.
* `CategoryTheory.SphericalTracedInterop.dualFunctorIso_conjugates_mates`,
  `CategoryTheory.SphericalTracedInterop.dualFunctorIso_trace_eq`:
  conjugation of left and right adjoint mates and trace swap along `TauCeti.dualFunctorIso`.

### 2. Canonical internal-dual comparisons and double-dual compatibility
* `CategoryTheory.SphericalTracedInterop.internalDualIsoLeftDual`,
  `CategoryTheory.SphericalTracedInterop.internalDualIsoLeftDual_naturality`:
  canonical isomorphism `MonoidalClosed.internalDual X ≅ ᘁX` and its naturality with respect to
  `MonoidalClosed.pre` and `ᘁf`.
* `CategoryTheory.SphericalTracedInterop.internalDualIsoRightDual`,
  `CategoryTheory.SphericalTracedInterop.internalDualIsoRightDual_eq_ihomUnitIso_pivotal`,
  `CategoryTheory.SphericalTracedInterop.internalDualIsoRightDual_naturality`,
  `CategoryTheory.SphericalTracedInterop.internalDualIsoRightDual_comp_dualFunctorIso`:
  canonical isomorphism `MonoidalClosed.internalDual X ≅ Xᘁ` in any pivotal monoidal closed
  category, agreeing with `TauCeti.ihomUnitIso` for `TauCeti.pivotalExactPairing`.
* `CategoryTheory.SphericalTracedInterop.toDoubleDual_drinfeldIso_compat`:
  compatibility of `MonoidalClosed.toDoubleDual` with `TauCeti.drinfeldIso` in any braided
  right-rigid monoidal closed category.
* `CategoryTheory.SphericalTracedInterop.toDoubleDual_pivotalIso_compat`,
  `CategoryTheory.SphericalTracedInterop.toDoubleDual_eq_pivotalIso_conj`,
  `CategoryTheory.SphericalTracedInterop.isIso_toDoubleDual_of_rigid`,
  `CategoryTheory.SphericalTracedInterop.toDoubleDual_pivotalIso_naturality`:
  compatibility of `MonoidalClosed.toDoubleDual` with `TauCeti.pivotalIsoApp` in symmetric rigid
  monoidal closed categories.

### 3. Rigidity, nuclearity, trace-class classifiers, and closed trace
* `CategoryTheory.SphericalTracedInterop.exactPairing_isNuclear_and_isTraceClass`,
  `CategoryTheory.SphericalTracedInterop.rigidObj_isNuclear_and_isTraceClass`:
  every dualizable or rigid object is nuclear and basic nuclear, and every morphism out of it is
  trace-class.
* `CategoryTheory.SphericalTracedInterop.pivotalClassifier`,
  `CategoryTheory.SphericalTracedInterop.isTraceClassClassifier_pivotalClassifier`,
  `CategoryTheory.SphericalTracedInterop.isTraceClassClassifier_unique_of_exactPairing`,
  `CategoryTheory.SphericalTracedInterop.isTraceClassClassifier_eq_pivotalClassifier`:
  canonical and unique trace-class classifier in pivotal monoidal closed categories.
* `CategoryTheory.SphericalTracedInterop.closedTraceOfClassifier`,
  `CategoryTheory.SphericalTracedInterop.closedTraceOfClassifier_cyclicity`,
  `CategoryTheory.SphericalTracedInterop.closedTraceOfClassifier_eq_rightTrace`,
  `CategoryTheory.SphericalTracedInterop.closedTraceOfClassifier_eq_leftTrace`,
  `CategoryTheory.SphericalTracedInterop.closedTraceOfClassifier_eq_sphericalTrace`,
  `CategoryTheory.SphericalTracedInterop.closedTraceOfClassifier_id_eq_quantumDim`:
  abstract closed trace of a trace-class classifier, its general cyclicity in symmetric monoidal
  closed categories, and its identification with `TauCeti.rightTrace`, `TauCeti.leftTrace`,
  `TauCeti.trace`, and `TauCeti.quantumDim`.
* `CategoryTheory.SphericalTracedInterop.pivotalClosedTraceOfClassifier`,
  `CategoryTheory.SphericalTracedInterop.pivotalClosedTraceOfClassifier_eq_leftTrace`,
  `CategoryTheory.SphericalTracedInterop.closedTraceOfClassifier_eq_pivotalClosedTraceOfClassifier`:
  non-braided pivotal closed trace recovering `TauCeti.leftTrace` and coinciding with the braided
  closed trace in the symmetric setting.

### 4. Concrete non-vacuity and sharpness witnesses
* `CategoryTheory.SphericalTracedInterop.fgModuleCatRat_nuclear_and_isTraceClass`,
  `CategoryTheory.SphericalTracedInterop.fgModuleCatRat_nuclear_closedTrace_eq_rightTrace`,
  `CategoryTheory.SphericalTracedInterop.fgModuleCatRat_nuclear_closedTrace_eval_one`,
  `CategoryTheory.SphericalTracedInterop.fgModuleCatRat_nuclear_toDoubleDual_pivotalIso_compat`:
  concrete evaluation on the 2-dimensional `ℚ`-vector space `Fin 2 → ℚ` in `FGModuleCat ℚ`,
  yielding trace value `2 ≠ 0`.
* `CategoryTheory.SphericalTracedInterop.bool_not_isTraceClass_contrast`:
  sharpness witness `¬ MonoidalClosed.IsTraceClass (𝟙 Bool)` in `Type 0`.

## Source correspondence

This module corresponds 1-to-1 to the textbook outline
`PivotalDualNuclearTraceClassBridge.tex`.
-/

namespace CategoryTheory.SphericalTracedInterop

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed BraidedCategory TauCeti

universe u v

/-! ### 1. Left/right dual isomorphisms and pivotal traces -/

section PivotalLeftRightTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- Expression for `TauCeti.leftTrace f` in terms of `TauCeti.leftDualIsoRightDual X`, the left
coevaluation `η_ (ᘁX) X`, and the right evaluation `ε_ X Xᘁ`. -/
theorem leftDualIsoRightDual_leftTrace_formula {X : C} (f : X ⟶ X) :
    TauCeti.leftTrace f =
      η_ (ᘁX) X ≫ (TauCeti.leftDualIsoRightDual X).hom ▷ X ≫ Xᘁ ◁ f ≫ ε_ X Xᘁ := by
  rw [TauCeti.leftTrace_eq_pivotalIsoApp,
    ← reassoc_of% (TauCeti.coevaluation_comp_leftDualIsoRightDual_hom_whiskerRight X)]

/-- Expression for `TauCeti.rightTrace f` in terms of `TauCeti.leftDualIsoRightDual X`, the right
coevaluation `η_ X Xᘁ`, and the left evaluation `ε_ (ᘁX) X`. -/
theorem leftDualIsoRightDual_rightTrace_formula {X : C} (f : X ⟶ X) :
    TauCeti.rightTrace f =
      η_ X Xᘁ ≫ f ▷ Xᘁ ≫ X ◁ (TauCeti.leftDualIsoRightDual X).inv ≫ ε_ (ᘁX) X := by
  have hev : (TauCeti.pivotalIsoApp X).hom ▷ Xᘁ ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) =
      X ◁ (TauCeti.leftDualIsoRightDual X).inv ≫ ε_ (ᘁX) X := by
    rw [← TauCeti.whiskerLeft_leftDualIsoRightDual_hom_comp_evaluation X]
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [TauCeti.rightTrace_eq_pivotalIsoApp, hev]

/-- In any pivotal category, taking the left adjoint mate swaps left and right pivotal traces. -/
theorem leftDualIsoRightDual_trace_eq {X : C} (f : X ⟶ X) :
    TauCeti.leftTrace (ᘁf) = TauCeti.rightTrace f ∧
      TauCeti.rightTrace (ᘁf) = TauCeti.leftTrace f := by
  have hconj : (ᘁf) = (TauCeti.leftDualIsoRightDual X).symm.inv ≫ fᘁ ≫
      (TauCeti.leftDualIsoRightDual X).symm.hom := by
    simp only [Iso.symm_inv, Iso.symm_hom]
    rw [← TauCeti.leftAdjointMate_comp_leftDualIsoRightDual_hom_assoc f, Iso.hom_inv_id,
      Category.comp_id]
  constructor
  · rw [hconj, TauCeti.leftTrace_conj, TauCeti.leftTrace_rightAdjointMate]
  · rw [hconj, TauCeti.rightTrace_conj, TauCeti.rightTrace_rightAdjointMate]

/-- The left dimension of the left dual `ᘁX` equals the right dimension of `X`. -/
theorem leftDim_leftDual_eq_rightDim (X : C) :
    TauCeti.leftDim (ᘁX) = TauCeti.rightDim X := by
  rw [TauCeti.leftDim_congr (TauCeti.leftDualIsoRightDual X), TauCeti.leftDim_rightDual]

/-- The right dimension of the left dual `ᘁX` equals the left dimension of `X`. -/
theorem rightDim_leftDual_eq_leftDim (X : C) :
    TauCeti.rightDim (ᘁX) = TauCeti.leftDim X := by
  rw [TauCeti.rightDim_congr (TauCeti.leftDualIsoRightDual X), TauCeti.rightDim_rightDual]

/-- In a spherical category, the spherical trace is invariant under taking left adjoint mates. -/
theorem sphericalTrace_leftAdjointMate [SphericalCategory C] {X : C} (f : X ⟶ X) :
    TauCeti.trace (ᘁf) = TauCeti.trace f := by
  rw [TauCeti.trace_eq_leftTrace, (leftDualIsoRightDual_trace_eq f).1,
    ← TauCeti.trace_eq_rightTrace]

/-- In a spherical category, the quantum dimension of the left dual `ᘁX` equals that of `X`. -/
theorem quantumDim_leftDual [SphericalCategory C] (X : C) :
    TauCeti.quantumDim (ᘁX) = TauCeti.quantumDim X := by
  rw [TauCeti.quantumDim_congr (TauCeti.leftDualIsoRightDual X), TauCeti.quantumDim_rightDual]

/-- Unwrapping `TauCeti.dualFunctorIso C` conjugates right adjoint mates to left adjoint mates. -/
theorem dualFunctorIso_conjugates_mates {X Y : C} (f : X ⟶ Y) :
    ((TauCeti.dualFunctorIso C).inv.app Y).unmop.unop ≫ fᘁ ≫
        ((TauCeti.dualFunctorIso C).hom.app X).unmop.unop =
      ᘁf := by
  rw [TauCeti.dualFunctorIso_inv_app, TauCeti.dualFunctorIso_hom_app]
  change (TauCeti.leftDualIsoRightDual Y).hom ≫ fᘁ ≫ (TauCeti.leftDualIsoRightDual X).inv = ᘁf
  rw [← TauCeti.leftAdjointMate_comp_leftDualIsoRightDual_hom_assoc f, Iso.hom_inv_id,
    Category.comp_id]

/-- Conjugating `fᘁ` along `TauCeti.dualFunctorIso C` swaps left and right pivotal traces. -/
theorem dualFunctorIso_trace_eq {X : C} (f : X ⟶ X) :
    TauCeti.leftTrace
        (((TauCeti.dualFunctorIso C).inv.app X).unmop.unop ≫ fᘁ ≫
          ((TauCeti.dualFunctorIso C).hom.app X).unmop.unop) =
      TauCeti.rightTrace f ∧
    TauCeti.rightTrace
        (((TauCeti.dualFunctorIso C).inv.app X).unmop.unop ≫ fᘁ ≫
          ((TauCeti.dualFunctorIso C).hom.app X).unmop.unop) =
      TauCeti.leftTrace f := by
  rw [dualFunctorIso_conjugates_mates f]
  exact leftDualIsoRightDual_trace_eq f

end PivotalLeftRightTrace

/-! ### 2. Canonical internal-dual comparisons and double-dual compatibility -/

section InternalDualComparisons

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Canonical isomorphism `MonoidalClosed.internalDual X ≅ ᘁX` for any closed object `X` with a
left dual, induced by `TauCeti.ihomUnitIso (ᘁX) X`. -/
noncomputable def internalDualIsoLeftDual (X : C) [HasLeftDual X] [Closed X] :
    MonoidalClosed.internalDual X ≅ (ᘁX) :=
  TauCeti.ihomUnitIso (ᘁX) X

/-- Explicit formula for the forward direction of `internalDualIsoLeftDual X`. -/
theorem internalDualIsoLeftDual_hom (X : C) [HasLeftDual X] [Closed X] :
    (internalDualIsoLeftDual X).hom =
      (λ_ (MonoidalClosed.internalDual X)).inv ≫
        η_ (ᘁX) X ▷ MonoidalClosed.internalDual X ≫
        (α_ (ᘁX) X (MonoidalClosed.internalDual X)).hom ≫
        (ᘁX) ◁ (ihom.ev X).app (𝟙_ C) ≫ (ρ_ (ᘁX)).hom :=
  TauCeti.ihomUnitIso_hom (ᘁX) X

/-- Explicit formula for the inverse direction of `internalDualIsoLeftDual X`. -/
theorem internalDualIsoLeftDual_inv (X : C) [HasLeftDual X] [Closed X] :
    (internalDualIsoLeftDual X).inv = MonoidalClosed.curry (ε_ (ᘁX) X) :=
  TauCeti.ihomUnitIso_inv (ᘁX) X

/-- Composing `X ◁ (internalDualIsoLeftDual X).inv` with internal evaluation recovers
`ε_ (ᘁX) X`. -/
@[reassoc]
theorem whiskerLeft_internalDualIsoLeftDual_inv_comp_ev (X : C) [HasLeftDual X] [Closed X] :
    X ◁ (internalDualIsoLeftDual X).inv ≫ (ihom.ev X).app (𝟙_ C) = ε_ (ᘁX) X :=
  TauCeti.whiskerLeft_ihomUnitIso_inv_comp_ev (ᘁX) X

/-- Naturality of `internalDualIsoLeftDual` intertwining `MonoidalClosed.pre` and `ᘁf`. -/
@[reassoc]
theorem internalDualIsoLeftDual_naturality {X Y : C} [HasLeftDual X] [HasLeftDual Y]
    [Closed X] [Closed Y] (f : X ⟶ Y) :
    (MonoidalClosed.pre f).app (𝟙_ C) ≫ (internalDualIsoLeftDual X).hom =
      (internalDualIsoLeftDual Y).hom ≫ (ᘁf) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  apply MonoidalClosed.uncurry_injective
  simp only [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whiskerLeft_internalDualIsoLeftDual_inv_comp_ev,
    MonoidalClosed.id_tensor_pre_app_comp_ev]
  change X ◁ (internalDualIsoLeftDual Y).inv ≫ f ▷ MonoidalClosed.internalDual Y ≫
      (ihom.ev Y).app (𝟙_ C) = (X ◁ ᘁf) ≫ ε_ (ᘁX) X
  rw [whisker_exchange_assoc, whiskerLeft_internalDualIsoLeftDual_inv_comp_ev]
  simpa using (leftAdjointMate_comp_evaluation f).symm

/-- Canonical isomorphism `MonoidalClosed.internalDual X ≅ Xᘁ` in a pivotal monoidal category for
any closed object `X`, defined as the composite of `internalDualIsoLeftDual X` and
`TauCeti.leftDualIsoRightDual X`. -/
noncomputable def internalDualIsoRightDual (X : C) [RigidCategory C] [PivotalCategory C]
    [Closed X] : MonoidalClosed.internalDual X ≅ Xᘁ :=
  internalDualIsoLeftDual X ≪≫ TauCeti.leftDualIsoRightDual X

/-- Forward morphism of `internalDualIsoRightDual X`. -/
theorem internalDualIsoRightDual_hom (X : C) [RigidCategory C] [PivotalCategory C] [Closed X] :
    (internalDualIsoRightDual X).hom =
      (internalDualIsoLeftDual X).hom ≫ (TauCeti.leftDualIsoRightDual X).hom :=
  (rfl)

/-- Inverse morphism of `internalDualIsoRightDual X`. -/
theorem internalDualIsoRightDual_inv (X : C) [RigidCategory C] [PivotalCategory C] [Closed X] :
    (internalDualIsoRightDual X).inv =
      (TauCeti.leftDualIsoRightDual X).inv ≫ (internalDualIsoLeftDual X).inv :=
  (rfl)

/-- Composing `X ◁ (internalDualIsoRightDual X).inv` with internal evaluation yields the pivotal
evaluation `(pivotalIsoApp X).hom ▷ Xᘁ ≫ ε_ Xᘁ Xᘁᘁ`. -/
@[reassoc]
theorem whiskerLeft_internalDualIsoRightDual_inv_comp_ev (X : C) [RigidCategory C]
    [PivotalCategory C] [Closed X] :
    X ◁ (internalDualIsoRightDual X).inv ≫ (ihom.ev X).app (𝟙_ C) =
      (TauCeti.pivotalIsoApp X).hom ▷ Xᘁ ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
  rw [internalDualIsoRightDual_inv, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_internalDualIsoLeftDual_inv_comp_ev,
    ← TauCeti.whiskerLeft_leftDualIsoRightDual_hom_comp_evaluation X]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- `internalDualIsoRightDual X` coincides with `TauCeti.ihomUnitIso Xᘁ X` for the pivotal exact
pairing `TauCeti.pivotalExactPairing X`. -/
theorem internalDualIsoRightDual_eq_ihomUnitIso_pivotal (X : C) [RigidCategory C]
    [PivotalCategory C] [Closed X] :
    internalDualIsoRightDual X =
      @TauCeti.ihomUnitIso C _ _ Xᘁ X (TauCeti.pivotalExactPairing X) _ := by
  have hinv : (internalDualIsoRightDual X).inv =
      (@TauCeti.ihomUnitIso C _ _ Xᘁ X (TauCeti.pivotalExactPairing X) _).inv := by
    apply MonoidalClosed.uncurry_injective
    simp only [MonoidalClosed.uncurry_eq]
    rw [whiskerLeft_internalDualIsoRightDual_inv_comp_ev,
      @TauCeti.whiskerLeft_ihomUnitIso_inv_comp_ev C _ _ Xᘁ X (TauCeti.pivotalExactPairing X) _,
      TauCeti.pivotalExactPairing_evaluation]
  exact Iso.symm_eq_iff.mp (Iso.ext hinv)

/-- Naturality of `internalDualIsoRightDual` intertwining `MonoidalClosed.pre` and `fᘁ`. -/
@[reassoc]
theorem internalDualIsoRightDual_naturality [RigidCategory C] [PivotalCategory C]
    {X Y : C} [Closed X] [Closed Y] (f : X ⟶ Y) :
    (MonoidalClosed.pre f).app (𝟙_ C) ≫ (internalDualIsoRightDual X).hom =
      (internalDualIsoRightDual Y).hom ≫ fᘁ := by
  rw [internalDualIsoRightDual_hom, internalDualIsoRightDual_hom,
    internalDualIsoLeftDual_naturality_assoc,
    TauCeti.leftAdjointMate_comp_leftDualIsoRightDual_hom, Category.assoc]

/-- Compatibility of `internalDualIsoRightDual` and `internalDualIsoLeftDual` with
`TauCeti.dualFunctorIso C`. -/
@[reassoc]
theorem internalDualIsoRightDual_comp_dualFunctorIso (X : C) [RigidCategory C]
    [PivotalCategory C] [Closed X] :
    (internalDualIsoRightDual X).hom ≫ ((TauCeti.dualFunctorIso C).hom.app X).unmop.unop =
      (internalDualIsoLeftDual X).hom := by
  have h : ((TauCeti.dualFunctorIso C).hom.app X).unmop.unop =
      (TauCeti.leftDualIsoRightDual X).inv := by
    rw [TauCeti.dualFunctorIso_hom_app]
    rfl
  rw [h]
  change ((internalDualIsoLeftDual X).hom ≫ (TauCeti.leftDualIsoRightDual X).hom) ≫
      (TauCeti.leftDualIsoRightDual X).inv = (internalDualIsoLeftDual X).hom
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- In any braided right-rigid monoidal closed category, conjugating `MonoidalClosed.toDoubleDual X`
by the swapped `ihomUnitIso` equivalences yields the Drinfeld isomorphism
`TauCeti.drinfeldIso X`. -/
theorem toDoubleDual_drinfeldIso_compat [BraidedCategory C] [RightRigidCategory C]
    [MonoidalClosed C] (X : C) :
    MonoidalClosed.toDoubleDual X ≫
        (MonoidalClosed.pre
          (@TauCeti.ihomUnitIso C _ _ Xᘁ X (exactPairing_swap X Xᘁ) _).inv).app (𝟙_ C) ≫
        (@TauCeti.ihomUnitIso C _ _ ((Xᘁ : C)ᘁ : C) Xᘁ
          (exactPairing_swap Xᘁ ((Xᘁ : C)ᘁ : C)) _).hom =
      (TauCeti.drinfeldIso X).hom := by
  let e₁ : MonoidalClosed.internalDual X ≅ Xᘁ :=
    @TauCeti.ihomUnitIso C _ _ Xᘁ X (exactPairing_swap X Xᘁ) _
  let e₂ : MonoidalClosed.internalDual Xᘁ ≅ ((Xᘁ : C)ᘁ : C) :=
    @TauCeti.ihomUnitIso C _ _ ((Xᘁ : C)ᘁ : C) Xᘁ (exactPairing_swap Xᘁ ((Xᘁ : C)ᘁ : C)) _
  change MonoidalClosed.toDoubleDual X ≫ (MonoidalClosed.pre e₁.inv).app (𝟙_ C) ≫ e₂.hom =
    (TauCeti.drinfeldIso X).hom
  rw [← Category.assoc, ← Iso.eq_comp_inv]
  apply MonoidalClosed.uncurry_injective
  have hlhs :
      MonoidalClosed.toDoubleDual X ≫ (MonoidalClosed.pre e₁.inv).app (𝟙_ C) =
        MonoidalClosed.curry ((β_ Xᘁ X).hom ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ) := by
    rw [MonoidalClosed.toDoubleDual_def]
    have h := @TauCeti.doubleDualMap_comp_pre_ihomUnitIso_inv_app C _ _ _ X _ _ Xᘁ
      (exactPairing_swap X Xᘁ) _
    rw [TauCeti.exactPairing_swap_evaluation] at h
    exact h
  rw [hlhs, MonoidalClosed.uncurry_curry]
  simp only [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [@TauCeti.whiskerLeft_ihomUnitIso_inv_comp_ev C _ _ ((Xᘁ : C)ᘁ : C) Xᘁ
      (exactPairing_swap Xᘁ ((Xᘁ : C)ᘁ : C)) _,
    TauCeti.exactPairing_swap_evaluation,
    BraidedCategory.braiding_naturality_right_assoc,
    TauCeti.drinfeldIso_hom_comp_evaluation]

/-- In a symmetric rigid monoidal closed category with its canonical pivotal structure,
`internalDualIsoRightDual X` agrees with `TauCeti.ihomUnitIso` for `exactPairing_swap X Xᘁ`. -/
theorem internalDualIsoRightDual_eq_ihomUnitIso_swap [SymmetricCategory C] [RigidCategory C]
    (X : C) [Closed X] :
    internalDualIsoRightDual X =
      @TauCeti.ihomUnitIso C _ _ Xᘁ X (exactPairing_swap X Xᘁ) _ := by
  have hinv : (internalDualIsoRightDual X).inv =
      (@TauCeti.ihomUnitIso C _ _ Xᘁ X (exactPairing_swap X Xᘁ) _).inv := by
    apply MonoidalClosed.uncurry_injective
    simp only [MonoidalClosed.uncurry_eq]
    rw [whiskerLeft_internalDualIsoRightDual_inv_comp_ev,
      ← TauCeti.pivotalExactPairing_evaluation,
      TauCeti.pivotalExactPairing_evaluation_eq_braiding,
      @TauCeti.whiskerLeft_ihomUnitIso_inv_comp_ev C _ _ Xᘁ X (exactPairing_swap X Xᘁ) _,
      TauCeti.exactPairing_swap_evaluation]
  exact Iso.symm_eq_iff.mp (Iso.ext hinv)

/-- In a symmetric rigid monoidal closed category, conjugating `MonoidalClosed.toDoubleDual X` by
`internalDualIsoRightDual` recovers `TauCeti.pivotalIsoApp X`. -/
theorem toDoubleDual_pivotalIso_compat [SymmetricCategory C] [RigidCategory C] [MonoidalClosed C]
    (X : C) :
    MonoidalClosed.toDoubleDual X ≫
        (MonoidalClosed.pre (internalDualIsoRightDual X).inv).app (𝟙_ C) ≫
        (internalDualIsoRightDual Xᘁ).hom =
      (TauCeti.pivotalIsoApp X).hom := by
  rw [internalDualIsoRightDual_eq_ihomUnitIso_swap X,
    internalDualIsoRightDual_eq_ihomUnitIso_swap Xᘁ,
    TauCeti.pivotalIsoApp_eq_drinfeldIso]
  exact toDoubleDual_drinfeldIso_compat X

/-- Expressing `MonoidalClosed.toDoubleDual X` directly as the conjugate of
`TauCeti.pivotalIsoApp X` along `internalDualIsoRightDual`. -/
theorem toDoubleDual_eq_pivotalIso_conj [SymmetricCategory C] [RigidCategory C] [MonoidalClosed C]
    (X : C) :
    MonoidalClosed.toDoubleDual X =
      (TauCeti.pivotalIsoApp X).hom ≫
        (internalDualIsoRightDual Xᘁ).inv ≫
        (MonoidalClosed.pre (internalDualIsoRightDual X).hom).app (𝟙_ C) := by
  have h := toDoubleDual_pivotalIso_compat X
  have hpre_inv :
      (MonoidalClosed.pre (internalDualIsoRightDual X).inv).app (𝟙_ C) ≫
        (MonoidalClosed.pre (internalDualIsoRightDual X).hom).app (𝟙_ C) =
      𝟙 (MonoidalClosed.internalDual (MonoidalClosed.internalDual X)) := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id, MonoidalClosed.pre_id]
    rfl
  calc
    MonoidalClosed.toDoubleDual X
        = MonoidalClosed.toDoubleDual X ≫
            (MonoidalClosed.pre (internalDualIsoRightDual X).inv).app (𝟙_ C) ≫
            (MonoidalClosed.pre (internalDualIsoRightDual X).hom).app (𝟙_ C) := by
          rw [hpre_inv, Category.comp_id]
    _ = MonoidalClosed.toDoubleDual X ≫
          (MonoidalClosed.pre (internalDualIsoRightDual X).inv).app (𝟙_ C) ≫
          (internalDualIsoRightDual Xᘁ).hom ≫ (internalDualIsoRightDual Xᘁ).inv ≫
          (MonoidalClosed.pre (internalDualIsoRightDual X).hom).app (𝟙_ C) := by
          simp only [Iso.hom_inv_id_assoc]
    _ = (MonoidalClosed.toDoubleDual X ≫
          (MonoidalClosed.pre (internalDualIsoRightDual X).inv).app (𝟙_ C) ≫
          (internalDualIsoRightDual Xᘁ).hom) ≫
          (internalDualIsoRightDual Xᘁ).inv ≫
          (MonoidalClosed.pre (internalDualIsoRightDual X).hom).app (𝟙_ C) := by
          simp only [Category.assoc]
    _ = (TauCeti.pivotalIsoApp X).hom ≫
          (internalDualIsoRightDual Xᘁ).inv ≫
          (MonoidalClosed.pre (internalDualIsoRightDual X).hom).app (𝟙_ C) := by
          rw [h]

/-- Every object in a braided rigid monoidal closed category is reflexive:
`MonoidalClosed.toDoubleDual X` is an isomorphism. -/
theorem isIso_toDoubleDual_of_rigid [BraidedCategory C] [RigidCategory C] [MonoidalClosed C]
    (X : C) : IsIso (MonoidalClosed.toDoubleDual X) := by
  rw [MonoidalClosed.toDoubleDual_def]
  exact TauCeti.isIso_doubleDualMap (Y := X)

/-- Naturality compatibility between `MonoidalClosed.toDoubleDual`, `MonoidalClosed.pre`, and
`TauCeti.pivotalIsoApp` in a symmetric rigid monoidal closed category. -/
theorem toDoubleDual_pivotalIso_naturality [SymmetricCategory C] [RigidCategory C]
    [MonoidalClosed C] {X Y : C} (f : X ⟶ Y) :
    (MonoidalClosed.pre ((MonoidalClosed.pre f).app (𝟙_ C))).app (𝟙_ C) ≫
        (MonoidalClosed.pre (internalDualIsoRightDual Y).inv).app (𝟙_ C) ≫
        (internalDualIsoRightDual Yᘁ).hom =
      (MonoidalClosed.pre (internalDualIsoRightDual X).inv).app (𝟙_ C) ≫
        (internalDualIsoRightDual Xᘁ).hom ≫ fᘁᘁ := by
  have hpre :
      (MonoidalClosed.pre ((MonoidalClosed.pre f).app (𝟙_ C))).app (𝟙_ C) ≫
        (MonoidalClosed.pre (internalDualIsoRightDual Y).inv).app (𝟙_ C) =
      (MonoidalClosed.pre (internalDualIsoRightDual X).inv).app (𝟙_ C) ≫
        (MonoidalClosed.pre (fᘁ)).app (𝟙_ C) := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map]
    congr 2
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact internalDualIsoRightDual_naturality f
  rw [← Category.assoc, hpre, Category.assoc, internalDualIsoRightDual_naturality (fᘁ)]

end InternalDualComparisons

/-! ### 3. Rigidity, nuclearity, trace-class classifiers, and closed trace -/

section NuclearTraceClassBridge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Any object `X` participating in an `ExactPairing D X` in a monoidal closed category is nuclear
(for every compactness predicate `P_compact`) and basic nuclear, and every morphism out of `X` is
trace-class. -/
theorem exactPairing_isNuclear_and_isTraceClass [MonoidalClosed C] (D X : C) [ExactPairing D X]
    (P_compact : C → Prop) :
    MonoidalClosed.IsNuclear P_compact X ∧ MonoidalClosed.IsBasicNuclear X ∧
      (∀ {Y : C} (f : X ⟶ Y), MonoidalClosed.IsTraceClass f) := by
  have hid : MonoidalClosed.IsTraceClass (𝟙 X) :=
    MonoidalClosed.IsTraceClass.id_of_exactPairing D X
  exact ⟨MonoidalClosed.IsNuclear.of_isTraceClass_id hid,
    MonoidalClosed.IsBasicNuclear.of_isTraceClass_id hid,
    fun f ↦ MonoidalClosed.IsTraceClass.of_exactPairing D f⟩

/-- Every object `X` in a rigid monoidal closed category is nuclear and basic nuclear, and every
morphism out of `X` is trace-class. -/
theorem rigidObj_isNuclear_and_isTraceClass [RigidCategory C] [MonoidalClosed C]
    (P_compact : C → Prop) (X : C) :
    MonoidalClosed.IsNuclear P_compact X ∧ MonoidalClosed.IsBasicNuclear X ∧
      (∀ {Y : C} (f : X ⟶ Y), MonoidalClosed.IsTraceClass f) :=
  exactPairing_isNuclear_and_isTraceClass (ᘁX) X P_compact

/-- In a pivotal monoidal closed category, the canonical trace-class classifier
`𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ Y` associated to a morphism `f : X ⟶ Y`. -/
noncomputable def pivotalClassifier [RigidCategory C] [PivotalCategory C] [MonoidalClosed C]
    {X Y : C} (f : X ⟶ Y) :
    𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ Y :=
  @ExactPairing.coevaluation C _ _ Xᘁ X (TauCeti.pivotalExactPairing X) ≫
    ((internalDualIsoRightDual X).inv ⊗ₘ f)

/-- Unfolding formula for `pivotalClassifier f`. -/
theorem pivotalClassifier_def [RigidCategory C] [PivotalCategory C] [MonoidalClosed C]
    {X Y : C} (f : X ⟶ Y) :
    pivotalClassifier f =
      @ExactPairing.coevaluation C _ _ Xᘁ X (TauCeti.pivotalExactPairing X) ≫
        ((internalDualIsoRightDual X).inv ⊗ₘ f) :=
  (rfl)

/-- Equivalent left-dual formula for `pivotalClassifier f`. -/
theorem pivotalClassifier_eq_leftDual [RigidCategory C] [PivotalCategory C] [MonoidalClosed C]
    {X Y : C} (f : X ⟶ Y) :
    pivotalClassifier f =
      η_ (ᘁX) X ≫ ((internalDualIsoLeftDual X).inv ⊗ₘ f) := by
  rw [pivotalClassifier_def, TauCeti.pivotalExactPairing_coevaluation,
    ← TauCeti.coevaluation_comp_leftDualIsoRightDual_hom_whiskerRight,
    Category.assoc, tensorHom_def, tensorHom_def,
    ← comp_whiskerRight_assoc, internalDualIsoRightDual_inv, Iso.hom_inv_id_assoc]

/-- In a pivotal monoidal closed category, `pivotalClassifier f` is a trace-class classifier
for `f`. -/
theorem isTraceClassClassifier_pivotalClassifier [RigidCategory C] [PivotalCategory C]
    [MonoidalClosed C] {X Y : C} (f : X ⟶ Y) :
    MonoidalClosed.IsTraceClassClassifier f (pivotalClassifier f) := by
  rw [MonoidalClosed.isTraceClassClassifier_def, pivotalClassifier_eq_leftDual]
  rw [tensorHom_def]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  dsimp only [Functor.id_obj]
  rw [leftUnitor_naturality,
    associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,
    whiskerLeft_internalDualIsoLeftDual_inv_comp_ev]
  have htri : (ρ_ X).inv ≫ X ◁ η_ (ᘁX) X ≫ (α_ X (ᘁX) X).inv ≫
      ε_ (ᘁX) X ▷ X ≫ (λ_ X).hom = 𝟙 X := by
    simp
  rw [reassoc_of% htri]

/-- Uniqueness of trace-class classifiers out of an object participating in an `ExactPairing`. -/
theorem isTraceClassClassifier_unique_of_exactPairing [MonoidalClosed C]
    (D : C) {X Y : C} [ExactPairing D X] {f : X ⟶ Y}
    {η₁ η₂ : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ Y}
    (h₁ : MonoidalClosed.IsTraceClassClassifier f η₁)
    (h₂ : MonoidalClosed.IsTraceClassClassifier f η₂) :
    η₁ = η₂ := by
  have : IsIso (TauCeti.dualTensorIhom X) := TauCeti.isIso_dualTensorIhom_of_exactPairing D
  have : IsIso (MonoidalClosed.dualTensorComparison X Y) := by
    rw [MonoidalClosed.dualTensorComparison_def]
    infer_instance
  rw [MonoidalClosed.isTraceClassClassifier_iff_curry'] at h₁ h₂
  exact (cancel_mono (MonoidalClosed.dualTensorComparison X Y)).mp (h₁.symm.trans h₂)

/-- Every trace-class classifier of `f` in a pivotal monoidal closed category equals
`pivotalClassifier f`. -/
theorem isTraceClassClassifier_eq_pivotalClassifier [RigidCategory C] [PivotalCategory C]
    [MonoidalClosed C] {X Y : C} {f : X ⟶ Y}
    {η : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ Y}
    (hη : MonoidalClosed.IsTraceClassClassifier f η) :
    η = pivotalClassifier f :=
  isTraceClassClassifier_unique_of_exactPairing (ᘁX) hη (isTraceClassClassifier_pivotalClassifier f)

/-- Formula for `pivotalClassifier (𝟙 X)`. -/
theorem pivotalClassifier_id [RigidCategory C] [PivotalCategory C] [MonoidalClosed C] (X : C) :
    pivotalClassifier (𝟙 X) =
      @ExactPairing.coevaluation C _ _ Xᘁ X (TauCeti.pivotalExactPairing X) ≫
        (internalDualIsoRightDual X).inv ▷ X := by
  rw [pivotalClassifier_def, tensorHom_id]

/-- Postcomposition compatibility of `pivotalClassifier`. -/
theorem pivotalClassifier_comp_right [RigidCategory C] [PivotalCategory C] [MonoidalClosed C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pivotalClassifier (f ≫ g) =
      pivotalClassifier f ≫ MonoidalClosed.internalDual X ◁ g :=
  (isTraceClassClassifier_eq_pivotalClassifier
    ((isTraceClassClassifier_pivotalClassifier f).comp_right g)).symm

/-- Precomposition compatibility of `pivotalClassifier`. -/
theorem pivotalClassifier_comp_left [RigidCategory C] [PivotalCategory C] [MonoidalClosed C]
    {W X Y : C} (g : W ⟶ X) (f : X ⟶ Y) :
    pivotalClassifier (g ≫ f) =
      pivotalClassifier f ≫ (MonoidalClosed.pre g).app (𝟙_ C) ▷ Y :=
  (isTraceClassClassifier_eq_pivotalClassifier
    ((isTraceClassClassifier_pivotalClassifier f).comp_left g)).symm

/-- Abstract closed trace of a classifier `η : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ X` in a
braided monoidal closed category. -/
noncomputable def closedTraceOfClassifier [BraidedCategory C] [MonoidalClosed C] {X : C}
    (η : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η ≫ (β_ (MonoidalClosed.internalDual X) X).hom ≫ (ihom.ev X).app (𝟙_ C)

/-- Unfolding formula for `closedTraceOfClassifier`. -/
theorem closedTraceOfClassifier_def [BraidedCategory C] [MonoidalClosed C] {X : C}
    (η : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ X) :
    closedTraceOfClassifier η =
      η ≫ (β_ (MonoidalClosed.internalDual X) X).hom ≫ (ihom.ev X).app (𝟙_ C) :=
  (rfl)

/-- The closed trace of the zero classifier is zero. -/
@[simp]
theorem closedTraceOfClassifier_zero [BraidedCategory C] [MonoidalClosed C] [HasZeroMorphisms C]
    (X : C) :
    closedTraceOfClassifier (0 : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ X) = 0 := by
  simp [closedTraceOfClassifier_def]

/-- Additivity of `closedTraceOfClassifier` in a preadditive braided monoidal closed category. -/
theorem closedTraceOfClassifier_add [BraidedCategory C] [MonoidalClosed C] [Preadditive C]
    {X : C} (η₁ η₂ : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ X) :
    closedTraceOfClassifier (η₁ + η₂) =
      closedTraceOfClassifier η₁ + closedTraceOfClassifier η₂ := by
  simp [closedTraceOfClassifier_def, Preadditive.add_comp]

/-- When `dualTensorComparison X X` is a monomorphism, `closedTraceOfClassifier` depends only on
the classified endomorphism `f : X ⟶ X`. -/
theorem closedTraceOfClassifier_eq_of_mono_dualTensorComparison [BraidedCategory C]
    [MonoidalClosed C] {X : C} [Mono (MonoidalClosed.dualTensorComparison X X)]
    {f : X ⟶ X} {η₁ η₂ : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ X}
    (h₁ : MonoidalClosed.IsTraceClassClassifier f η₁)
    (h₂ : MonoidalClosed.IsTraceClassClassifier f η₂) :
    closedTraceOfClassifier η₁ = closedTraceOfClassifier η₂ := by
  rw [MonoidalClosed.isTraceClassClassifier_iff_curry'] at h₁ h₂
  have heq : η₁ = η₂ :=
    (cancel_mono (MonoidalClosed.dualTensorComparison X X)).mp (h₁.symm.trans h₂)
  rw [heq]

private noncomputable def cyclicShift [BraidedCategory C] (A B U V : C) :
    (A ⊗ B) ⊗ (U ⊗ V) ⟶ (B ⊗ U) ⊗ (V ⊗ A) :=
  (α_ A B (U ⊗ V)).hom ≫
    (β_ A (B ⊗ (U ⊗ V))).hom ≫
    (α_ B U V).inv ▷ A ≫
    (α_ (B ⊗ U) V A).hom

private lemma closedTraceOfClassifier_comp_eq_cyclicShift [BraidedCategory C] [MonoidalClosed C]
    {X Y : C} {g : Y ⟶ X}
    (ηf : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ Y)
    {ηg : 𝟙_ C ⟶ MonoidalClosed.internalDual Y ⊗ X}
    (hg : MonoidalClosed.IsTraceClassClassifier g ηg) :
    closedTraceOfClassifier (ηf ≫ MonoidalClosed.internalDual X ◁ g) =
      (λ_ (𝟙_ C)).inv ≫ (ηf ⊗ₘ ηg) ≫
        cyclicShift (MonoidalClosed.internalDual X) Y (MonoidalClosed.internalDual Y) X ≫
        ((ihom.ev Y).app (𝟙_ C) ⊗ₘ (ihom.ev X).app (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom := by
  rw [closedTraceOfClassifier_def, (MonoidalClosed.isTraceClassClassifier_def g ηg).mp hg]
  have hpull :
      cyclicShift (MonoidalClosed.internalDual X) Y (MonoidalClosed.internalDual Y) X ≫
          ((ihom.ev Y).app (𝟙_ C) ⊗ₘ (ihom.ev X).app (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom =
        (α_ (MonoidalClosed.internalDual X) Y (MonoidalClosed.internalDual Y ⊗ X)).hom ≫
          MonoidalClosed.internalDual X ◁ (α_ Y (MonoidalClosed.internalDual Y) X).inv ≫
          MonoidalClosed.internalDual X ◁ ((ihom.ev Y).app (𝟙_ C) ▷ X) ≫
          MonoidalClosed.internalDual X ◁ (λ_ X).hom ≫
          (β_ (MonoidalClosed.internalDual X) X).hom ≫ (ihom.ev X).app (𝟙_ C) := by
    dsimp only [cyclicShift]
    rw [tensorHom_def]
    simp only [Category.assoc]
    rw [← associator_naturality_left_assoc,
      ← comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_right_assoc]
    dsimp only [Functor.id_obj]
    rw [leftUnitor_naturality]
    have hunit : (α_ (𝟙_ C) X (MonoidalClosed.internalDual X)).hom ≫
        (λ_ (X ⊗ MonoidalClosed.internalDual X)).hom =
        (λ_ X).hom ▷ MonoidalClosed.internalDual X := by
      monoidal
    rw [reassoc_of% hunit,
      ← BraidedCategory.braiding_naturality_right_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hpull]
  have hten :
      (λ_ (𝟙_ C)).inv ≫ (ηf ⊗ₘ ηg) ≫
          (α_ (MonoidalClosed.internalDual X) Y (MonoidalClosed.internalDual Y ⊗ X)).hom =
        ηf ≫ MonoidalClosed.internalDual X ◁ (ρ_ Y).inv ≫
          MonoidalClosed.internalDual X ◁ (Y ◁ ηg) := by
    rw [tensorHom_def]
    simp only [Category.assoc]
    have h1 : (λ_ (𝟙_ C)).inv ≫ ηf ▷ 𝟙_ C = ηf ≫ (ρ_ (MonoidalClosed.internalDual X ⊗ Y)).inv := by
      have hu : (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv := by monoidal
      rw [hu, rightUnitor_inv_naturality]
    rw [reassoc_of% h1, associator_naturality_right]
    have h2 : (ρ_ (MonoidalClosed.internalDual X ⊗ Y)).inv ≫
        (α_ (MonoidalClosed.internalDual X) Y (𝟙_ C)).hom =
        MonoidalClosed.internalDual X ◁ (ρ_ Y).inv := by
      monoidal
    rw [reassoc_of% h2]
  rw [reassoc_of% hten]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

private lemma symmetric_braiding_three_aux [SymmetricCategory C] (A U V : C) :
    (β_ A (U ⊗ V)).hom ≫ (α_ U V A).hom ≫ (β_ U (V ⊗ A)).hom =
      (α_ A U V).inv ≫ (β_ (A ⊗ U) V).hom ≫ (α_ V A U).inv := by
  have hhex1 : (α_ U V A).hom ≫ (β_ U (V ⊗ A)).hom =
      (β_ U V).hom ▷ A ≫ (α_ V U A).hom ≫ V ◁ (β_ U A).hom ≫ (α_ V A U).inv := by
    rw [← Iso.eq_comp_inv]
    simp [Category.assoc]
  have hhex2 : (β_ A (V ⊗ U)).hom ≫ (α_ V U A).hom =
      (α_ A V U).inv ≫ (β_ A V).hom ▷ U ≫ (α_ V A U).hom ≫ V ◁ (β_ A U).hom := by
    rw [Iso.eq_inv_comp]
    simp [Category.assoc]
  have hhex3 : (α_ A U V).inv ≫ (β_ (A ⊗ U) V).hom ≫ (α_ V A U).inv =
      A ◁ (β_ U V).hom ≫ (α_ A V U).inv ≫ (β_ A V).hom ▷ U := by
    simp [Category.assoc]
  rw [hhex1, ← BraidedCategory.braiding_naturality_right_assoc, reassoc_of% hhex2,
    ← MonoidalCategory.whiskerLeft_comp_assoc, SymmetricCategory.symmetry,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id, hhex3]

private lemma braiding_comp_cyclicShift [SymmetricCategory C] (A B U V : C) :
    (β_ (A ⊗ B) (U ⊗ V)).hom ≫ cyclicShift U V A B ≫ (β_ (V ⊗ A) (B ⊗ U)).hom =
      cyclicShift A B U V := by
  rw [← Category.assoc, ← Iso.eq_comp_inv]
  have hsym : (β_ (V ⊗ A) (B ⊗ U)).inv = (β_ (B ⊗ U) (V ⊗ A)).hom :=
    (SymmetricCategory.braiding_swap_eq_inv_braiding (V ⊗ A) (B ⊗ U)).symm
  rw [hsym]
  dsimp only [cyclicShift]
  have hlhs_mid :
      (β_ (A ⊗ B) (U ⊗ V)).hom ≫ (α_ U V (A ⊗ B)).hom ≫ (β_ U (V ⊗ (A ⊗ B))).hom =
        (α_ (A ⊗ B) U V).inv ≫ (β_ ((A ⊗ B) ⊗ U) V).hom ≫ (α_ V (A ⊗ B) U).inv :=
    symmetric_braiding_three_aux (A ⊗ B) U V
  have hrhs_mid :
      (β_ A ((B ⊗ U) ⊗ V)).hom ≫ (α_ (B ⊗ U) V A).hom ≫ (β_ (B ⊗ U) (V ⊗ A)).hom =
        (α_ A (B ⊗ U) V).inv ≫ (β_ (A ⊗ (B ⊗ U)) V).hom ≫ (α_ V A (B ⊗ U)).inv :=
    symmetric_braiding_three_aux A (B ⊗ U) V
  simp only [Category.assoc]
  rw [reassoc_of% hlhs_mid]
  rw [← BraidedCategory.braiding_naturality_right_assoc A (α_ B U V).inv, hrhs_mid]
  have hbraid_assoc :
      (α_ A B (U ⊗ V)).hom ≫ A ◁ (α_ B U V).inv ≫ (α_ A (B ⊗ U) V).inv ≫
          (β_ (A ⊗ (B ⊗ U)) V).hom =
        (α_ (A ⊗ B) U V).inv ≫ (β_ ((A ⊗ B) ⊗ U) V).hom ≫ V ◁ (α_ A B U).hom := by
    have hpent :
        (α_ A B (U ⊗ V)).hom ≫ A ◁ (α_ B U V).inv ≫ (α_ A (B ⊗ U) V).inv =
          (α_ (A ⊗ B) U V).inv ≫ (α_ A B U).hom ▷ V := by
      monoidal
    rw [reassoc_of% hpent, BraidedCategory.braiding_naturality_left]
  rw [reassoc_of% hbraid_assoc]
  congr 2
  monoidal

/-- Cyclicity of `closedTraceOfClassifier` for trace-class morphisms `f : X ⟶ Y` and `g : Y ⟶ X`
in any symmetric monoidal closed category. -/
theorem closedTraceOfClassifier_cyclicity [SymmetricCategory C] [MonoidalClosed C]
    {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X}
    {ηf : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ Y}
    {ηg : 𝟙_ C ⟶ MonoidalClosed.internalDual Y ⊗ X}
    (hf : MonoidalClosed.IsTraceClassClassifier f ηf)
    (hg : MonoidalClosed.IsTraceClassClassifier g ηg) :
    closedTraceOfClassifier (ηf ≫ MonoidalClosed.internalDual X ◁ g) =
      closedTraceOfClassifier (ηg ≫ MonoidalClosed.internalDual Y ◁ f) := by
  rw [closedTraceOfClassifier_comp_eq_cyclicShift ηf hg,
    closedTraceOfClassifier_comp_eq_cyclicShift ηg hf]
  have hβunit : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [← cancel_mono (λ_ (𝟙_ C)).hom, CategoryTheory.braiding_leftUnitor, Category.id_comp]
    monoidal
  have hswap : (λ_ (𝟙_ C)).inv ≫ (ηg ⊗ₘ ηf) =
      (λ_ (𝟙_ C)).inv ≫ (ηf ⊗ₘ ηg) ≫
        (β_ (MonoidalClosed.internalDual X ⊗ Y) (MonoidalClosed.internalDual Y ⊗ X)).hom := by
    rw [BraidedCategory.braiding_naturality, ← Category.assoc, hβunit, Category.comp_id]
  rw [reassoc_of% hswap]
  have hev_swap :
      ((ihom.ev X).app (𝟙_ C) ⊗ₘ (ihom.ev Y).app (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom =
        (β_ (X ⊗ MonoidalClosed.internalDual X) (Y ⊗ MonoidalClosed.internalDual Y)).hom ≫
          ((ihom.ev Y).app (𝟙_ C) ⊗ₘ (ihom.ev X).app (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom := by
    rw [← BraidedCategory.braiding_naturality_assoc]
    dsimp only [Functor.id_obj]
    rw [hβunit, Category.id_comp]
  rw [hev_swap,
    ← braiding_comp_cyclicShift (MonoidalClosed.internalDual X) Y
      (MonoidalClosed.internalDual Y) X]
  simp only [Category.assoc]

/-- In a symmetric rigid monoidal closed category, the closed trace of any trace-class classifier
of `f : X ⟶ X` coincides with `TauCeti.rightTrace f`. -/
theorem closedTraceOfClassifier_eq_rightTrace [SymmetricCategory C] [RigidCategory C]
    [MonoidalClosed C] {X : C} {f : X ⟶ X}
    {η : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ X}
    (hη : MonoidalClosed.IsTraceClassClassifier f η) :
    closedTraceOfClassifier η = TauCeti.rightTrace f := by
  rw [isTraceClassClassifier_eq_pivotalClassifier hη, closedTraceOfClassifier_def,
    pivotalClassifier_def, TauCeti.pivotalExactPairing_coevaluation_eq_braiding,
    Category.assoc, Category.assoc,
    BraidedCategory.braiding_naturality_assoc,
    SymmetricCategory.symmetry_assoc,
    tensorHom_def, Category.assoc,
    whiskerLeft_internalDualIsoRightDual_inv_comp_ev,
    ← TauCeti.pivotalExactPairing_evaluation,
    TauCeti.pivotalExactPairing_evaluation_eq_braiding,
    TauCeti.rightTrace_eq_braiding]

/-- In a symmetric rigid monoidal closed category, the closed trace of any trace-class classifier
of `f : X ⟶ X` coincides with `TauCeti.leftTrace f`. -/
theorem closedTraceOfClassifier_eq_leftTrace [SymmetricCategory C] [RigidCategory C]
    [MonoidalClosed C] {X : C} {f : X ⟶ X}
    {η : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ X}
    (hη : MonoidalClosed.IsTraceClassClassifier f η) :
    closedTraceOfClassifier η = TauCeti.leftTrace f := by
  rw [closedTraceOfClassifier_eq_rightTrace hη, TauCeti.leftTrace_eq_rightTrace_of_symmetric]

/-- In a symmetric rigid monoidal closed category, the closed trace of any trace-class classifier
of `f : X ⟶ X` coincides with the spherical trace `TauCeti.trace f`. -/
theorem closedTraceOfClassifier_eq_sphericalTrace [SymmetricCategory C] [RigidCategory C]
    [MonoidalClosed C] {X : C} {f : X ⟶ X}
    {η : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ X}
    (hη : MonoidalClosed.IsTraceClassClassifier f η) :
    closedTraceOfClassifier η = TauCeti.trace f := by
  rw [closedTraceOfClassifier_eq_rightTrace hη, TauCeti.trace_eq_rightTrace]

/-- In a symmetric rigid monoidal closed category, the closed trace of any trace-class classifier
of `𝟙 X` coincides with the quantum dimension `TauCeti.quantumDim X`. -/
theorem closedTraceOfClassifier_id_eq_quantumDim [SymmetricCategory C] [RigidCategory C]
    [MonoidalClosed C] {X : C}
    {η : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ X}
    (hη : MonoidalClosed.IsTraceClassClassifier (𝟙 X) η) :
    closedTraceOfClassifier η = TauCeti.quantumDim X := by
  rw [closedTraceOfClassifier_eq_sphericalTrace hη, TauCeti.trace_id]

/-- Non-braided pivotal closed trace of a classifier `η : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ X`,
obtained by transporting `internalDual X` to `Xᘁ` and evaluating via `ε_ X Xᘁ`. -/
noncomputable def pivotalClosedTraceOfClassifier [RigidCategory C] [PivotalCategory C]
    [MonoidalClosed C] {X : C} (η : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η ≫ (internalDualIsoRightDual X).hom ▷ X ≫ ε_ X Xᘁ

/-- Unfolding formula for `pivotalClosedTraceOfClassifier`. -/
theorem pivotalClosedTraceOfClassifier_def [RigidCategory C] [PivotalCategory C] [MonoidalClosed C]
    {X : C} (η : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ X) :
    pivotalClosedTraceOfClassifier η =
      η ≫ (internalDualIsoRightDual X).hom ▷ X ≫ ε_ X Xᘁ :=
  (rfl)

/-- In any (possibly non-braided) pivotal monoidal closed category, `pivotalClosedTraceOfClassifier`
of any trace-class classifier of `f : X ⟶ X` equals `TauCeti.leftTrace f`. -/
theorem pivotalClosedTraceOfClassifier_eq_leftTrace [RigidCategory C] [PivotalCategory C]
    [MonoidalClosed C] {X : C} {f : X ⟶ X}
    {η : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ X}
    (hη : MonoidalClosed.IsTraceClassClassifier f η) :
    pivotalClosedTraceOfClassifier η = TauCeti.leftTrace f := by
  rw [isTraceClassClassifier_eq_pivotalClassifier hη, pivotalClosedTraceOfClassifier_def,
    pivotalClassifier_def, tensorHom_def, Category.assoc, Category.assoc,
    ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp, TauCeti.leftTrace_def]

/-- In a symmetric rigid monoidal closed category, the braided closed trace agrees with the
pivotal closed trace on every morphism `η : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ X`. -/
theorem closedTraceOfClassifier_eq_pivotalClosedTraceOfClassifier [SymmetricCategory C]
    [RigidCategory C] [MonoidalClosed C] {X : C}
    (η : 𝟙_ C ⟶ MonoidalClosed.internalDual X ⊗ X) :
    closedTraceOfClassifier η = pivotalClosedTraceOfClassifier η := by
  rw [closedTraceOfClassifier_def, pivotalClosedTraceOfClassifier_def]
  congr 1
  rw [← cancel_epi ((internalDualIsoRightDual X).inv ▷ X)]
  rw [BraidedCategory.braiding_naturality_left_assoc,
    whiskerLeft_internalDualIsoRightDual_inv_comp_ev,
    ← TauCeti.pivotalExactPairing_evaluation,
    TauCeti.pivotalExactPairing_evaluation_eq_braiding,
    SymmetricCategory.symmetry_assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp]

end NuclearTraceClassBridge

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete witness in `FGModuleCat ℚ`: `V₂ = Fin 2 → ℚ` is nuclear and basic nuclear, and
`𝟙 V₂` is trace-class. -/
theorem fgModuleCatRat_nuclear_and_isTraceClass (P_compact : FGModuleCat.{0} ℚ → Prop) :
    let V₂ : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)
    MonoidalClosed.IsNuclear P_compact V₂ ∧ MonoidalClosed.IsBasicNuclear V₂ ∧
      MonoidalClosed.IsTraceClass (𝟙 V₂) := by
  intro V₂
  rcases rigidObj_isNuclear_and_isTraceClass P_compact V₂ with ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3 (𝟙 V₂)⟩

/-- Concrete witness in `FGModuleCat ℚ`: the closed trace of `pivotalClassifier (𝟙 V₂)` equals
`TauCeti.rightTrace (𝟙 V₂)` on `V₂ = Fin 2 → ℚ`. -/
theorem fgModuleCatRat_nuclear_closedTrace_eq_rightTrace :
    let V₂ : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)
    closedTraceOfClassifier (pivotalClassifier (𝟙 V₂)) = TauCeti.rightTrace (𝟙 V₂) := by
  intro V₂
  exact closedTraceOfClassifier_eq_rightTrace (isTraceClassClassifier_pivotalClassifier (𝟙 V₂))

/-- Concrete numerical non-vacuity witness in `FGModuleCat ℚ`: evaluating the closed trace of
`pivotalClassifier (𝟙 V₂)` on `1 : ℚ` yields `2 ≠ 0`. -/
theorem fgModuleCatRat_nuclear_closedTrace_eval_one :
    let V₂ : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)
    (closedTraceOfClassifier (pivotalClassifier (𝟙 V₂))).hom.hom (1 : ℚ) = (2 : ℚ) ∧
      (closedTraceOfClassifier (pivotalClassifier (𝟙 V₂))).hom.hom (1 : ℚ) ≠ (0 : ℚ) := by
  intro V₂
  have htr : closedTraceOfClassifier (pivotalClassifier (𝟙 V₂)) = TauCeti.quantumDim V₂ :=
    closedTraceOfClassifier_id_eq_quantumDim (isTraceClassClassifier_pivotalClassifier (𝟙 V₂))
  have hval : (closedTraceOfClassifier (pivotalClassifier (𝟙 V₂))).hom.hom (1 : ℚ) = (2 : ℚ) := by
    rw [htr, FGModuleCat.quantumDim_hom_hom_one]
    change (Module.finrank ℚ (Fin 2 → ℚ) : ℚ) = (2 : ℚ)
    simp
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Concrete double-dual compatibility witness on `V₂ = Fin 2 → ℚ` in `FGModuleCat ℚ`. -/
theorem fgModuleCatRat_nuclear_toDoubleDual_pivotalIso_compat :
    let V₂ : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)
    MonoidalClosed.toDoubleDual V₂ ≫
        (MonoidalClosed.pre (internalDualIsoRightDual V₂).inv).app (𝟙_ (FGModuleCat.{0} ℚ)) ≫
        (internalDualIsoRightDual V₂ᘁ).hom =
      (TauCeti.pivotalIsoApp V₂).hom := by
  intro V₂
  exact toDoubleDual_pivotalIso_compat V₂

/-- Contrast witness in `Type 0`: `𝟙 Bool` is not trace-class, witnessing that dualizability and
nuclearity are nontrivial conditions in general monoidal closed categories. -/
theorem bool_not_isTraceClass_contrast : ¬ MonoidalClosed.IsTraceClass (𝟙 Bool) :=
  MonoidalClosed.not_isTraceClass_id_bool

end Witnesses

end

end CategoryTheory.SphericalTracedInterop
