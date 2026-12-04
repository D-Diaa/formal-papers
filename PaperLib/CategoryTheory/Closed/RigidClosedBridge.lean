module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Autoequivalence
public import PaperLib.CategoryTheory.Monoidal.Hopf.DualHopf

import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Rigid
import TauCeti.CategoryTheory.Monoidal.Braided.Basic
import TauCeti.CategoryTheory.Monoidal.Scalar
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Braided
import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import TauCeti.CategoryTheory.Monoidal.Rigid.Drinfeld
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
import TauCeti.CategoryTheory.Monoidal.Closed.Functor

/-!
# Rigid Duality, Closed Internal Hom, and Right-Tensor Adjunction Bridges

Unifies rigid duality, closed internal homs, right-tensor adjunctions, dual Hopf structures,
dual equivalences, and strong monoidal functor comparisons:

1. Exact pairings, closed internal homs (`exactPairingClosedInternalHomIso`), and
   `exactPairingTensorRightAdjunction`.
2. Preservation of adjunctions, evaluations, and unit hom isomorphisms under strong monoidal
   functors.
3. Unit duals, `dualOne`, and `dualHopfObj` compatibility with `rightDualEquivalence`
   (`rightDualEquivalenceDualOneIso`) and monoidal functors.
4. Coherence of `rightDualEquivalence`, `leftDualEquivalence`, `doubleRightDualEquivalence`,
   and `(leftDualEquivalence C).trans (rightDualEquivalence C).symm`.
5. Double dual commutation for strong monoidal functors (`mapHasDualDoubleDualCommIso`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed BraidedCategory ExactPairing HasLeftDual
  HasRightDual MonoidalOpposite Opposite Functor.LaxMonoidal Functor.OplaxMonoidal TauCeti

namespace PaperLib.CategoryTheory.Closed.Rigid

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### 1. Exact Pairings, Closed Internal Homs, and Right-Tensor Adjunctions -/

section ClosedRigidBridge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Canonical isomorphism `(X ⟶[C] Y) ≅ D ⊗ Y` for an exact pairing `(D, X)` with `Closed X`. -/
noncomputable def exactPairingClosedInternalHomIso (D X Y : C) [ExactPairing D X] [Closed X] :
    (X ⟶[C] Y) ≅ D ⊗ Y :=
  (TauCeti.ihomIsoTensorLeft D X).app Y

/-- Definitional expansion of `exactPairingClosedInternalHomIso`. -/
theorem exactPairingClosedInternalHomIso_def (D X Y : C) [ExactPairing D X] [Closed X] :
    exactPairingClosedInternalHomIso D X Y = (TauCeti.ihomIsoTensorLeft D X).app Y := (rfl)

/-- Forward morphism of `exactPairingClosedInternalHomIso`. -/
@[simp]
theorem exactPairingClosedInternalHomIso_hom (D X Y : C) [ExactPairing D X] [Closed X] :
    (exactPairingClosedInternalHomIso D X Y).hom =
      (λ_ _).inv ≫ η_ D X ▷ _ ≫ (α_ D X _).hom ≫ D ◁ (ihom.ev X).app Y :=
  TauCeti.ihomIsoTensorLeft_hom_app Y

/-- Inverse morphism of `exactPairingClosedInternalHomIso`. -/
@[simp]
theorem exactPairingClosedInternalHomIso_inv (D X Y : C) [ExactPairing D X] [Closed X] :
    (exactPairingClosedInternalHomIso D X Y).inv =
      curry ((α_ X D Y).inv ≫ ε_ D X ▷ Y ≫ (λ_ Y).hom) :=
  TauCeti.ihomIsoTensorLeft_inv_app Y

/-- Evaluating `(exactPairingClosedInternalHomIso D X Y).inv` recovers pairing evaluation. -/
@[reassoc]
theorem whiskerLeft_exactPairingClosedInternalHomIso_inv_comp_ev (D X Y : C)
    [ExactPairing D X] [Closed X] :
    X ◁ (exactPairingClosedInternalHomIso D X Y).inv ≫ (ihom.ev X).app Y =
      (α_ X D Y).inv ≫ ε_ D X ▷ Y ≫ (λ_ Y).hom :=
  TauCeti.whiskerLeft_ihomIsoTensorLeft_inv_app_comp_ev Y

/-- Whiskering `(exactPairingClosedInternalHomIso D X Y).hom` on the left by `X` before pairing
evaluation recovers internal-hom evaluation. -/
@[reassoc]
theorem whiskerLeft_exactPairingClosedInternalHomIso_hom_comp_evaluation (D X Y : C)
    [ExactPairing D X] [Closed X] :
    X ◁ (exactPairingClosedInternalHomIso D X Y).hom ≫
        (α_ X D Y).inv ≫ ε_ D X ▷ Y ≫ (λ_ Y).hom = (ihom.ev X).app Y :=
  TauCeti.whiskerLeft_ihomIsoTensorLeft_hom_app_comp_evaluation Y

/-- At the tensor unit, `exactPairingClosedInternalHomIso` followed by `ρ_ D` is
`TauCeti.ihomUnitIso D X`. -/
@[simp]
theorem exactPairingClosedInternalHomIso_unit (D X : C) [ExactPairing D X] [Closed X] :
    exactPairingClosedInternalHomIso D X (𝟙_ C) ≪≫ ρ_ D = TauCeti.ihomUnitIso D X := by
  ext; rw [Iso.trans_hom, exactPairingClosedInternalHomIso_hom, TauCeti.ihomUnitIso_hom]; simp

/-- Braided adjunction `tensorLeft X ⊣ tensorRight X'` induced by an exact pairing `(X, X')`. -/
noncomputable def braidedClosedInternalHomAdjunction [BraidedCategory C] (X X' : C)
    [ExactPairing X X'] : tensorLeft X ⊣ tensorRight X' :=
  (exactPairingTensorRightAdjunction X X').ofNatIsoLeft
    (BraidedCategory.tensorLeftIsoTensorRight X).symm

/-- Definitional expansion of `braidedClosedInternalHomAdjunction`. -/
theorem braidedClosedInternalHomAdjunction_def [BraidedCategory C] (X X' : C)
    [ExactPairing X X'] :
    braidedClosedInternalHomAdjunction X X' =
      (exactPairingTensorRightAdjunction X X').ofNatIsoLeft
        (BraidedCategory.tensorLeftIsoTensorRight X).symm := (rfl)

/-- Unit component of `braidedClosedInternalHomAdjunction`. -/
@[simp]
theorem braidedClosedInternalHomAdjunction_unit_app [BraidedCategory C] (X X' Y : C)
    [ExactPairing X X'] :
    (braidedClosedInternalHomAdjunction X X').unit.app Y =
      (ρ_ Y).inv ≫ (Y ◁ η_ X X') ≫ (α_ Y X X').inv ≫ (β_ X Y).inv ▷ X' := by
  simp [braidedClosedInternalHomAdjunction, Adjunction.ofNatIsoLeft]

/-- Counit component of `braidedClosedInternalHomAdjunction`. -/
@[simp]
theorem braidedClosedInternalHomAdjunction_counit_app [BraidedCategory C] (X X' Y : C)
    [ExactPairing X X'] :
    (braidedClosedInternalHomAdjunction X X').counit.app Y =
      (β_ X (Y ⊗ X')).hom ≫ (α_ Y X' X).hom ≫ (Y ◁ ε_ X X') ≫ (ρ_ Y).hom := by
  simp [braidedClosedInternalHomAdjunction, Adjunction.ofNatIsoLeft]

/-- `homEquiv` of `braidedClosedInternalHomAdjunction`. -/
theorem braidedClosedInternalHomAdjunction_homEquiv [BraidedCategory C] {X X' Y Z : C}
    [ExactPairing X X'] (f : X ⊗ Y ⟶ Z) :
    (braidedClosedInternalHomAdjunction X X').homEquiv Y Z f =
      (exactPairingTensorRightAdjunction X X').homEquiv Y Z ((β_ X Y).inv ≫ f) := by
  rw [braidedClosedInternalHomAdjunction_def, Adjunction.homEquiv_ofNatIsoLeft_apply]; rfl

/-- In a braided category, `(X, X')` and `Closed X` identify `(X ⟶[C] Y) ≅ Y ⊗ X'`. -/
noncomputable def braidedExactPairingClosedInternalHomIso [BraidedCategory C] (X X' Y : C)
    [ExactPairing X X'] [Closed X] : (X ⟶[C] Y) ≅ Y ⊗ X' :=
  @exactPairingClosedInternalHomIso C _ _ X' X Y (BraidedCategory.exactPairing_swap X X') _ ≪≫
    β_ X' Y

/-- `braidedExactPairingClosedInternalHomIso` agrees with `Adjunction.rightAdjointUniq`. -/
theorem braidedExactPairingClosedInternalHomIso_eq_rightAdjointUniq [BraidedCategory C]
    (X X' Y : C) [ExactPairing X X'] [Closed X] :
    braidedExactPairingClosedInternalHomIso X X' Y =
      ((ihom.adjunction X).rightAdjointUniq (braidedClosedInternalHomAdjunction X X')).app Y := by
  let _ := BraidedCategory.exactPairing_swap X X'
  let R :=
    ((ihom.adjunction X).rightAdjointUniq (braidedClosedInternalHomAdjunction X X')).app Y
  have hinv : (braidedExactPairingClosedInternalHomIso X X' Y).inv = R.inv := by
    apply uncurry_injective
    have hb : (((β_ X X').hom ≫ ε_ X X') ▷ Y) ≫ (λ_ Y).hom =
        (β_ (X ⊗ X') Y).hom ≫ Y ◁ ((β_ X X').hom ≫ ε_ X X') ≫ (ρ_ Y).hom := by
      rw [← _root_.CategoryTheory.braiding_rightUnitor Y, ← Category.assoc, ← Category.assoc,
        ← tensorHom_id, Category.assoc, BraidedCategory.braiding_naturality_assoc, id_tensorHom,
        Category.assoc]
    have hev : (X ◁ ((β_ X' Y).inv ≫ (ihomIsoTensorLeft X' X).inv.app Y)) ≫ (ihom.ev X).app Y =
        (β_ X (Y ⊗ X')).hom ≫ (α_ Y X' X).hom ≫ Y ◁ ε_ X X' ≫ (ρ_ Y).hom := by
      rw [MonoidalCategory.whiskerLeft_comp_assoc,
        TauCeti.whiskerLeft_ihomIsoTensorLeft_inv_app_comp_ev, TauCeti.exactPairing_swap_evaluation,
        hb, BraidedCategory.braiding_tensor_left_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp,
        BraidedCategory.braiding_tensor_right_hom, MonoidalCategory.whiskerLeft_comp]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hr := Adjunction.rightAdjointUniq_hom_app_counit
      (braidedClosedInternalHomAdjunction X X') (ihom.adjunction X) Y
    rw [← Adjunction.rightAdjointUniq_inv_app] at hr
    simp only [uncurry_eq, braidedExactPairingClosedInternalHomIso, Iso.trans_inv,
      exactPairingClosedInternalHomIso_def, braidedClosedInternalHomAdjunction_counit_app,
      ihom.ihom_adjunction_counit] at hev hr ⊢
    exact hev.trans hr.symm
  have hR : R.inv ≫ R.hom = 𝟙 (Y ⊗ X') := R.inv_hom_id
  exact Iso.ext (by
    rw [← Category.comp_id (braidedExactPairingClosedInternalHomIso X X' Y).hom, ← hR,
      ← Category.assoc, ← hinv, Iso.hom_inv_id, Category.id_comp])

/-- Forward morphism of `braidedExactPairingClosedInternalHomIso`. -/
@[simp]
theorem braidedExactPairingClosedInternalHomIso_hom [BraidedCategory C] (X X' Y : C)
    [ExactPairing X X'] [Closed X] :
    (braidedExactPairingClosedInternalHomIso X X' Y).hom =
      (@exactPairingClosedInternalHomIso C _ _ X' X Y
        (BraidedCategory.exactPairing_swap X X') _).hom ≫ (β_ X' Y).hom := (rfl)

/-- Inverse morphism of `braidedExactPairingClosedInternalHomIso`. -/
@[simp]
theorem braidedExactPairingClosedInternalHomIso_inv [BraidedCategory C] (X X' Y : C)
    [ExactPairing X X'] [Closed X] :
    (braidedExactPairingClosedInternalHomIso X X' Y).inv =
      (β_ X' Y).inv ≫ (@exactPairingClosedInternalHomIso C _ _ X' X Y
        (BraidedCategory.exactPairing_swap X X') _).inv := (rfl)

/-- Evaluating `(braidedExactPairingClosedInternalHomIso X X' Y).inv` recovers the braided
counit of `exactPairingTensorRightAdjunction`. -/
@[reassoc]
theorem whiskerLeft_braidedExactPairingClosedInternalHomIso_inv_comp_ev [BraidedCategory C]
    (X X' Y : C) [ExactPairing X X'] [Closed X] :
    X ◁ (braidedExactPairingClosedInternalHomIso X X' Y).inv ≫ (ihom.ev X).app Y =
      (β_ X (Y ⊗ X')).hom ≫ (α_ Y X' X).hom ≫ Y ◁ ε_ X X' ≫ (ρ_ Y).hom := by
  have h := congrArg (fun e : (X ⟶[C] Y) ≅ Y ⊗ X' ↦ X ◁ e.inv ≫ (ihom.ev X).app Y)
    (braidedExactPairingClosedInternalHomIso_eq_rightAdjointUniq X X' Y)
  have hr := Adjunction.rightAdjointUniq_hom_app_counit
    (braidedClosedInternalHomAdjunction X X') (ihom.adjunction X) Y
  rw [← Adjunction.rightAdjointUniq_inv_app] at hr
  simpa only [braidedClosedInternalHomAdjunction_counit_app, ihom.ihom_adjunction_counit,
    Functor.comp_obj, curriedTensor_obj_obj] using h.trans hr

/-- In a braided monoidal category, `(X ⟶[C] Y) ≅ Y ⊗ Xᘁ` when `HasRightDual X` and `Closed X`.
-/
noncomputable def braidedHasRightDualClosedInternalHomIso [BraidedCategory C] (X Y : C)
    [HasRightDual X] [Closed X] : (X ⟶[C] Y) ≅ Y ⊗ Xᘁ :=
  braidedExactPairingClosedInternalHomIso X Xᘁ Y

/-- Definitional expansion of `braidedHasRightDualClosedInternalHomIso`. -/
theorem braidedHasRightDualClosedInternalHomIso_def [BraidedCategory C] (X Y : C)
    [HasRightDual X] [Closed X] :
    braidedHasRightDualClosedInternalHomIso X Y =
      braidedExactPairingClosedInternalHomIso X Xᘁ Y := (rfl)

/-- Forward morphism of `braidedHasRightDualClosedInternalHomIso`. -/
@[simp]
theorem braidedHasRightDualClosedInternalHomIso_hom [BraidedCategory C] (X Y : C)
    [HasRightDual X] [Closed X] :
    (braidedHasRightDualClosedInternalHomIso X Y).hom =
      (braidedExactPairingClosedInternalHomIso X Xᘁ Y).hom := (rfl)

/-- Inverse morphism of `braidedHasRightDualClosedInternalHomIso`. -/
@[simp]
theorem braidedHasRightDualClosedInternalHomIso_inv [BraidedCategory C] (X Y : C)
    [HasRightDual X] [Closed X] :
    (braidedHasRightDualClosedInternalHomIso X Y).inv =
      (braidedExactPairingClosedInternalHomIso X Xᘁ Y).inv := (rfl)

/-- Unit-compatibility identity satisfied by `exactPairingTensorRightAdjunction P P'`. -/
theorem exactPairingTensorRightAdjunction_unit_compat (P P' : C) [ExactPairing P P'] (X : C) :
    (exactPairingTensorRightAdjunction P P').unit.app X =
      (ρ_ X).inv ≫
        (X ◁ ((exactPairingTensorRightAdjunction P P').unit.app (𝟙_ C) ≫ ((λ_ P).hom ▷ P'))) ≫
        (α_ X P P').inv := by
  simp only [exactPairingTensorRightAdjunction_unit_app, Category.assoc]
  have hunit :
      (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ η_ P P') ≫ (α_ (𝟙_ C) P P').inv ≫ ((λ_ P).hom ▷ P') = η_ P P' := by
    rw [← unitors_inv_equal]; monoidal
  rw [hunit]

/-- Counit-compatibility identity satisfied by `exactPairingTensorRightAdjunction P P'`. -/
theorem exactPairingTensorRightAdjunction_counit_compat (P P' : C) [ExactPairing P P'] (X : C) :
    (exactPairingTensorRightAdjunction P P').counit.app X =
      (α_ X P' P).hom ≫
        (X ◁ (((λ_ P').inv ▷ P) ≫ (exactPairingTensorRightAdjunction P P').counit.app (𝟙_ C))) ≫
        (ρ_ X).hom := by
  simp only [exactPairingTensorRightAdjunction_counit_app]
  have hcounit :
      ((λ_ P').inv ▷ P) ≫ (α_ (𝟙_ C) P' P).hom ≫ (𝟙_ C ◁ ε_ P P') ≫ (ρ_ (𝟙_ C)).hom = ε_ P P' := by
    rw [← unitors_equal]; monoidal
  rw [hcounit]

/-- Characterization of exact pairings as left-`C`-compatible right-tensor adjunctions. -/
theorem exactPairing_iff_tensorRightAdjunction (P P' : C) :
    Nonempty (ExactPairing P P') ↔
      ∃ adj : tensorRight P ⊣ tensorRight P',
        (∀ X : C, adj.unit.app X =
          (ρ_ X).inv ≫ (X ◁ (adj.unit.app (𝟙_ C) ≫ ((λ_ P).hom ▷ P'))) ≫ (α_ X P P').inv) ∧
        (∀ X : C, adj.counit.app X =
          (α_ X P' P).hom ≫ (X ◁ (((λ_ P').inv ▷ P) ≫ adj.counit.app (𝟙_ C))) ≫ (ρ_ X).hom) :=
  ⟨fun ⟨_⟩ ↦ ⟨exactPairingTensorRightAdjunction P P',
      exactPairingTensorRightAdjunction_unit_compat P P',
      exactPairingTensorRightAdjunction_counit_compat P P'⟩,
   fun ⟨adj, hunit, hcounit⟩ ↦ ⟨exactPairingOfTensorRightAdjunction adj hunit hcounit⟩⟩

private theorem exactPairing_eq {X Y : C} (p q : ExactPairing X Y)
    (hη : @ExactPairing.coevaluation C _ _ X Y p = @ExactPairing.coevaluation C _ _ X Y q)
    (hε : @ExactPairing.evaluation C _ _ X Y p = @ExactPairing.evaluation C _ _ X Y q) :
    p = q := by
  cases p; cases q
  simp only [ExactPairing.coevaluation, ExactPairing.evaluation] at hη hε; subst hη hε; rfl

/-- Round-trip: `exactPairingOfTensorRightAdjunction` applied to
`exactPairingTensorRightAdjunction` recovers the original `ExactPairing`. -/
theorem exactPairingOfTensorRightAdjunction_exactPairingTensorRightAdjunction
    (P P' : C) (p : ExactPairing P P') :
    @exactPairingOfTensorRightAdjunction C _ _ P P'
      (@exactPairingTensorRightAdjunction C _ _ P P' p)
      (@exactPairingTensorRightAdjunction_unit_compat C _ _ P P' p)
      (@exactPairingTensorRightAdjunction_counit_compat C _ _ P P' p) = p := by
  let _ := p
  refine exactPairing_eq _ _ ?_ ?_
  · change (exactPairingTensorRightAdjunction P P').unit.app (𝟙_ C) ≫ ((λ_ P).hom ▷ P') = η_ P P'
    rw [exactPairingTensorRightAdjunction_unit_app, Category.assoc, ← unitors_inv_equal]; monoidal
  · change ((λ_ P').inv ▷ P) ≫ (exactPairingTensorRightAdjunction P P').counit.app (𝟙_ C) = ε_ P P'
    rw [exactPairingTensorRightAdjunction_counit_app, ← unitors_equal]; monoidal

/-- Reverse round-trip recovering unit, counit, and `homEquiv` from
`exactPairingOfTensorRightAdjunction`. -/
theorem exactPairingTensorRightAdjunction_exactPairingOfTensorRightAdjunction
    {P P' : C} (adj : tensorRight P ⊣ tensorRight P')
    (hunit : ∀ X : C, adj.unit.app X =
      (ρ_ X).inv ≫ (X ◁ (adj.unit.app (𝟙_ C) ≫ ((λ_ P).hom ▷ P'))) ≫ (α_ X P P').inv)
    (hcounit : ∀ X : C, adj.counit.app X =
      (α_ X P' P).hom ≫ (X ◁ (((λ_ P').inv ▷ P) ≫ adj.counit.app (𝟙_ C))) ≫ (ρ_ X).hom) :
    let p := exactPairingOfTensorRightAdjunction adj hunit hcounit
    (@exactPairingTensorRightAdjunction C _ _ P P' p).unit = adj.unit ∧
      (@exactPairingTensorRightAdjunction C _ _ P P' p).counit = adj.counit ∧
      (∀ (X Y : C) (f : X ⊗ P ⟶ Y),
        (@exactPairingTensorRightAdjunction C _ _ P P' p).homEquiv X Y f = adj.homEquiv X Y f) := by
  let p := exactPairingOfTensorRightAdjunction adj hunit hcounit
  have hu : (@exactPairingTensorRightAdjunction C _ _ P P' p).unit = adj.unit := by
    ext X; rw [@exactPairingTensorRightAdjunction_unit_app C _ _ P P' X p]; exact (hunit X).symm
  have hc : (@exactPairingTensorRightAdjunction C _ _ P P' p).counit = adj.counit := by
    ext X; rw [@exactPairingTensorRightAdjunction_counit_app C _ _ P P' X p]; exact (hcounit X).symm
  refine ⟨hu, hc, fun X Y f ↦ ?_⟩; rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, hu]

/-- Invertibility of `TauCeti.dualTensorIhom Y` is equivalent to invertibility at `Y`. -/
theorem dualTensorIhom_isIso_iff_app_isIso (Y : C) [Closed Y] :
    IsIso (TauCeti.dualTensorIhom Y) ↔ IsIso ((TauCeti.dualTensorIhom Y).app Y) :=
  ⟨fun _ ↦ (NatTrans.isIso_iff_isIso_app _).mp inferInstance Y, fun _ ↦ by
    obtain ⟨hL⟩ := (TauCeti.nonempty_hasLeftDual_iff_isIso_dualTensorIhom_app (Y := Y)).mpr
      inferInstance
    exact TauCeti.isIso_dualTensorIhom⟩

/-- A closed object `Y` admits a left dual iff `TauCeti.dualTensorIhom Y` is a natural iso. -/
theorem closed_hasLeftDual_iff_dualTensorIhom_isIso (Y : C) [Closed Y] :
    Nonempty (HasLeftDual Y) ↔ IsIso (TauCeti.dualTensorIhom Y) :=
  (TauCeti.nonempty_hasLeftDual_iff_isIso_dualTensorIhom_app (Y := Y)).trans
    (dualTensorIhom_isIso_iff_app_isIso Y).symm

/-- Factorization of `TauCeti.dualTensorIhom Y` via `ihomUnitIso` and
`exactPairingClosedInternalHomIso`. -/
theorem exactPairing_dualTensorIhom_factorization (D Y Z : C) [ExactPairing D Y] [Closed Y] :
    (TauCeti.dualTensorIhom Y).app Z =
      (TauCeti.ihomUnitIso D Y).hom ▷ Z ≫ (exactPairingClosedInternalHomIso D Y Z).inv :=
  TauCeti.dualTensorIhom_app_eq_ihomUnitIso_hom_whiskerRight_comp D Z

end ClosedRigidBridge

/-! ### 2. Preservation of Adjunctions and Closed Evaluations by Strong Monoidal Functors -/

section StrongMonoidalBridge

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.Monoidal]

/-- Preservation of the unit of `exactPairingTensorRightAdjunction` under strong monoidal `F`. -/
@[reassoc]
theorem mapExactPairing_tensorAdjunction_unit (P P' X : C) [ExactPairing P P'] :
    F.map ((exactPairingTensorRightAdjunction P P').unit.app X) ≫
        δ F (X ⊗ P) P' ≫ δ F X P ▷ F.obj P' =
      (@exactPairingTensorRightAdjunction D _ _ (F.obj P) (F.obj P')
        (F.mapExactPairing P P')).unit.app (F.obj X) := by
  simp only [exactPairingTensorRightAdjunction_unit_app, Functor.mapExactPairing_coevaluation,
    Functor.map_comp, Category.assoc]
  symm
  rw [← Functor.OplaxMonoidal.associativity_inv, ← Functor.OplaxMonoidal.δ_natural_right_assoc,
    ← Functor.LaxMonoidal.right_unitality_inv F X, Category.assoc, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc]

/-- Preservation of the counit of `exactPairingTensorRightAdjunction` under strong monoidal `F`. -/
@[reassoc]
theorem mapExactPairing_tensorAdjunction_counit (P P' X : C) [ExactPairing P P'] :
    μ F X P' ▷ F.obj P ≫ μ F (X ⊗ P') P ≫
        F.map ((exactPairingTensorRightAdjunction P P').counit.app X) =
      (@exactPairingTensorRightAdjunction D _ _ (F.obj P) (F.obj P')
        (F.mapExactPairing P P')).counit.app (F.obj X) := by
  simp only [exactPairingTensorRightAdjunction_counit_app, Functor.mapExactPairing_evaluation,
    Functor.map_comp]
  symm
  rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    Functor.LaxMonoidal.right_unitality F X, ← Category.assoc (F.obj X ◁ η F),
    ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.η_ε, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Functor.LaxMonoidal.μ_natural_right_assoc,
    ← Functor.LaxMonoidal.associativity_assoc]

/-- Preservation of `homEquiv` of `exactPairingTensorRightAdjunction` under strong monoidal `F`. -/
theorem mapExactPairing_tensorAdjunction_homEquiv (P P' X Y : C) [ExactPairing P P']
    (f : X ⊗ P ⟶ Y) :
    F.map ((exactPairingTensorRightAdjunction P P').homEquiv X Y f) ≫ δ F Y P' =
      (@exactPairingTensorRightAdjunction D _ _ (F.obj P) (F.obj P')
        (F.mapExactPairing P P')).homEquiv (F.obj X) (F.obj Y) (μ F X P ≫ F.map f) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  change F.map ((exactPairingTensorRightAdjunction P P').unit.app X) ≫
      F.map (f ▷ P') ≫ δ F Y P' = _ ≫ (μ F X P ≫ F.map f) ▷ F.obj P'
  symm
  rw [← mapExactPairing_tensorAdjunction_unit_assoc F P P' X,
    ← MonoidalCategory.comp_whiskerRight, Functor.Monoidal.δ_μ_assoc,
    ← Functor.OplaxMonoidal.δ_natural_left]

/-- Preservation of `homEquiv.symm` of `exactPairingTensorRightAdjunction`. -/
theorem mapExactPairing_tensorAdjunction_homEquiv_symm (P P' X Y : C) [ExactPairing P P']
    (g : X ⟶ Y ⊗ P') :
    μ F X P ≫ F.map (((exactPairingTensorRightAdjunction P P').homEquiv X Y).symm g) =
      ((@exactPairingTensorRightAdjunction D _ _ (F.obj P) (F.obj P')
        (F.mapExactPairing P P')).homEquiv (F.obj X) (F.obj Y)).symm (F.map g ≫ δ F Y P') := by
  apply ((@exactPairingTensorRightAdjunction D _ _ (F.obj P) (F.obj P')
    (F.mapExactPairing P P')).homEquiv (F.obj X) (F.obj Y)).injective
  rw [Equiv.apply_symm_apply, ← mapExactPairing_tensorAdjunction_homEquiv, Equiv.apply_symm_apply]

/-- Combined naturality of `exactPairingTensorRightAdjunction` (unit, counit, and `homEquiv`)
under strong monoidal `F : C ⥤ D` via `F.mapExactPairing`. -/
theorem mapExactPairing_tensorAdjunction_natural (P P' : C) [ExactPairing P P'] :
    (∀ X : C, F.map ((exactPairingTensorRightAdjunction P P').unit.app X) ≫
        δ F (X ⊗ P) P' ≫ δ F X P ▷ F.obj P' =
      (@exactPairingTensorRightAdjunction D _ _ (F.obj P) (F.obj P')
        (F.mapExactPairing P P')).unit.app (F.obj X)) ∧
    (∀ X : C, μ F X P' ▷ F.obj P ≫ μ F (X ⊗ P') P ≫
        F.map ((exactPairingTensorRightAdjunction P P').counit.app X) =
      (@exactPairingTensorRightAdjunction D _ _ (F.obj P) (F.obj P')
        (F.mapExactPairing P P')).counit.app (F.obj X)) ∧
    (∀ (X Y : C) (f : X ⊗ P ⟶ Y),
      F.map ((exactPairingTensorRightAdjunction P P').homEquiv X Y f) ≫ δ F Y P' =
        (@exactPairingTensorRightAdjunction D _ _ (F.obj P) (F.obj P')
          (F.mapExactPairing P P')).homEquiv (F.obj X) (F.obj Y) (μ F X P ≫ F.map f)) :=
  ⟨fun X ↦ mapExactPairing_tensorAdjunction_unit F P P' X,
   fun X ↦ mapExactPairing_tensorAdjunction_counit F P P' X,
   fun X Y f ↦ mapExactPairing_tensorAdjunction_homEquiv F P P' X Y f⟩

/-- Factorization of `(F.ihomComparison X).app Y` through `exactPairingClosedInternalHomIso`. -/
theorem mapExactPairing_ihomComparison_app (L X Y : C) [ExactPairing L X] [Closed X]
    [Closed (F.obj X)] :
    (F.ihomComparison X).app Y =
      F.map (exactPairingClosedInternalHomIso L X Y).hom ≫ δ F L Y ≫
        (@exactPairingClosedInternalHomIso D _ _ (F.obj L) (F.obj X) (F.obj Y)
          (F.mapExactPairing L X) _).inv := by
  let _ := F.mapExactPairing L X
  apply uncurry_injective
  rw [Functor.uncurry_ihomComparison]
  conv_lhs => rw [← whiskerLeft_exactPairingClosedInternalHomIso_hom_comp_evaluation L X Y]
  simp only [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_exactPairingClosedInternalHomIso_inv_comp_ev,
    Functor.mapExactPairing_evaluation, Functor.map_comp]
  rw [← Functor.LaxMonoidal.μ_natural_right_assoc]
  refine congrArg (F.obj X ◁ F.map (exactPairingClosedInternalHomIso L X Y).hom ≫ ·) ?_
  symm
  rw [MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight,
    ← Category.id_comp (F.obj X ◁ δ F L Y), ← Functor.Monoidal.μ_δ F X (L ⊗ Y),
    Category.assoc, Category.assoc, Functor.OplaxMonoidal.associativity_inv_assoc, Category.assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, Functor.Monoidal.δ_μ,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.assoc,
    Functor.OplaxMonoidal.δ_natural_left_assoc, Functor.OplaxMonoidal.left_unitality_hom]

/-- Internal-hom evaluation along `F.ihomComparison X` via `F.mapExactPairing`. -/
@[reassoc]
theorem mapExactPairing_closedEvaluation_preservation_left (L X Y : C) [ExactPairing L X]
    [Closed X] [Closed (F.obj X)] :
    F.obj X ◁ (F.map (exactPairingClosedInternalHomIso L X Y).inv ≫
          (F.ihomComparison X).app Y) ≫ (ihom.ev (F.obj X)).app (F.obj Y) =
      F.obj X ◁ δ F L Y ≫ (α_ (F.obj X) (F.obj L) (F.obj Y)).inv ≫
        (@ExactPairing.evaluation D _ _ (F.obj L) (F.obj X) (F.mapExactPairing L X)) ▷
          F.obj Y ≫ (λ_ (F.obj Y)).hom := by
  let _ := F.mapExactPairing L X
  rw [mapExactPairing_ihomComparison_app F L X Y, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    _root_.CategoryTheory.Functor.map_id, _root_.CategoryTheory.Category.id_comp,
    MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_exactPairingClosedInternalHomIso_inv_comp_ev]

/-- Internal-hom evaluation along `F.ihomComparison X` via `μ F`. -/
@[reassoc]
theorem mapExactPairing_closedEvaluation_preservation_right (L X Y : C) [ExactPairing L X]
    [Closed X] [Closed (F.obj X)] :
    F.obj X ◁ (F.map (exactPairingClosedInternalHomIso L X Y).inv ≫
          (F.ihomComparison X).app Y) ≫ (ihom.ev (F.obj X)).app (F.obj Y) =
      μ F X (L ⊗ Y) ≫ F.map ((α_ X L Y).inv ≫ ε_ L X ▷ Y ≫ (λ_ Y).hom) := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc, Functor.ihomComparison_ev,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp,
    whiskerLeft_exactPairingClosedInternalHomIso_inv_comp_ev]

/-- Preservation of closed internal-hom evaluation along `F.ihomComparison X`. -/
theorem mapExactPairing_closedEvaluation_preservation (L X Y : C) [ExactPairing L X]
    [Closed X] [Closed (F.obj X)] :
    F.obj X ◁ (F.map (exactPairingClosedInternalHomIso L X Y).inv ≫
          (F.ihomComparison X).app Y) ≫ (ihom.ev (F.obj X)).app (F.obj Y) =
        F.obj X ◁ δ F L Y ≫ (α_ (F.obj X) (F.obj L) (F.obj Y)).inv ≫
          (@ExactPairing.evaluation D _ _ (F.obj L) (F.obj X) (F.mapExactPairing L X)) ▷
            F.obj Y ≫ (λ_ (F.obj Y)).hom ∧
      F.obj X ◁ (F.map (exactPairingClosedInternalHomIso L X Y).inv ≫
          (F.ihomComparison X).app Y) ≫ (ihom.ev (F.obj X)).app (F.obj Y) =
        μ F X (L ⊗ Y) ≫ F.map ((α_ X L Y).inv ≫ ε_ L X ▷ Y ≫ (λ_ Y).hom) :=
  ⟨mapExactPairing_closedEvaluation_preservation_left F L X Y,
    mapExactPairing_closedEvaluation_preservation_right F L X Y⟩

/-- Preservation of closed internal-hom coevaluation along `F.ihomComparison X`. -/
theorem mapExactPairing_closedCoevaluation_preservation (L X Y : C) [ExactPairing L X]
    [Closed X] [Closed (F.obj X)] :
    F.map ((ihom.coev X).app Y) ≫ (F.ihomComparison X).app (X ⊗ Y) ≫
        (@exactPairingClosedInternalHomIso D _ _ (F.obj L) (F.obj X) (F.obj (X ⊗ Y))
          (F.mapExactPairing L X) _).hom =
      (λ_ (F.obj Y)).inv ≫
        (@ExactPairing.coevaluation D _ _ (F.obj L) (F.obj X) (F.mapExactPairing L X)) ▷
          F.obj Y ≫
        (α_ (F.obj L) (F.obj X) (F.obj Y)).hom ≫ F.obj L ◁ μ F X Y := by
  let _ := F.mapExactPairing L X
  have hcoevD :
      (ihom.coev (F.obj X)).app (F.obj Y) ≫
          (@exactPairingClosedInternalHomIso D _ _ (F.obj L) (F.obj X) (F.obj X ⊗ F.obj Y)
            (F.mapExactPairing L X) _).hom =
        (λ_ (F.obj Y)).inv ≫
          (@ExactPairing.coevaluation D _ _ (F.obj L) (F.obj X) (F.mapExactPairing L X)) ▷
            F.obj Y ≫ (α_ (F.obj L) (F.obj X) (F.obj Y)).hom := by
    have hnat : (ihom.coev (F.obj X)).app (F.obj Y) ≫
          (λ_ ((ihom (F.obj X)).obj (F.obj X ⊗ F.obj Y))).inv =
        (λ_ (F.obj Y)).inv ≫ 𝟙_ D ◁ (ihom.coev (F.obj X)).app (F.obj Y) :=
      MonoidalCategory.leftUnitor_inv_naturality _
    have hex :
        𝟙_ D ◁ (ihom.coev (F.obj X)).app (F.obj Y) ≫
            η_ (F.obj L) (F.obj X) ▷ (ihom (F.obj X)).obj (F.obj X ⊗ F.obj Y) =
          η_ (F.obj L) (F.obj X) ▷ F.obj Y ≫
            (F.obj L ⊗ F.obj X) ◁ (ihom.coev (F.obj X)).app (F.obj Y) :=
      MonoidalCategory.whisker_exchange (η_ (F.obj L) (F.obj X))
        ((ihom.coev (F.obj X)).app (F.obj Y))
    have ha :
        (F.obj L ⊗ F.obj X) ◁ (ihom.coev (F.obj X)).app (F.obj Y) ≫
            (α_ (F.obj L) (F.obj X) ((ihom (F.obj X)).obj (F.obj X ⊗ F.obj Y))).hom =
          (α_ (F.obj L) (F.obj X) (F.obj Y)).hom ≫
            F.obj L ◁ F.obj X ◁ (ihom.coev (F.obj X)).app (F.obj Y) :=
      MonoidalCategory.associator_naturality_right (F.obj L) (F.obj X)
        ((ihom.coev (F.obj X)).app (F.obj Y))
    rw [exactPairingClosedInternalHomIso_hom, reassoc_of% hnat, reassoc_of% hex, reassoc_of% ha,
      ← MonoidalCategory.whiskerLeft_comp, ihom.ev_coev, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  have hnat' : (ihom (F.obj X)).map (μ F X Y) ≫
        (@exactPairingClosedInternalHomIso D _ _ (F.obj L) (F.obj X) (F.obj (X ⊗ Y))
          (F.mapExactPairing L X) _).hom =
      (@exactPairingClosedInternalHomIso D _ _ (F.obj L) (F.obj X) (F.obj X ⊗ F.obj Y)
          (F.mapExactPairing L X) _).hom ≫ F.obj L ◁ μ F X Y := by
    rw [exactPairingClosedInternalHomIso_def, exactPairingClosedInternalHomIso_def,
      Iso.app_hom, Iso.app_hom]
    exact (TauCeti.ihomIsoTensorLeft (F.obj L) (F.obj X)).hom.naturality (μ F X Y)
  rw [reassoc_of% (Functor.coev_ihomComparison F X Y), hnat', ← Category.assoc]
  simpa only [Category.assoc] using congrArg (· ≫ F.obj L ◁ μ F X Y) hcoevD

/-- Compatibility of `exactPairingOfTensorRightAdjunction` with `F.mapExactPairing`. -/
theorem mapExactPairing_ofTensorRightAdjunction_compat {P P' : C}
    (adjC : tensorRight P ⊣ tensorRight P')
    (hunitC : ∀ X : C, adjC.unit.app X =
      (ρ_ X).inv ≫ (X ◁ (adjC.unit.app (𝟙_ C) ≫ ((λ_ P).hom ▷ P'))) ≫ (α_ X P P').inv)
    (hcounitC : ∀ X : C, adjC.counit.app X =
      (α_ X P' P).hom ≫ (X ◁ (((λ_ P').inv ▷ P) ≫ adjC.counit.app (𝟙_ C))) ≫ (ρ_ X).hom)
    (adjD : tensorRight (F.obj P) ⊣ tensorRight (F.obj P'))
    (hunitD : ∀ X : D, adjD.unit.app X =
      (ρ_ X).inv ≫ (X ◁ (adjD.unit.app (𝟙_ D) ≫ ((λ_ (F.obj P)).hom ▷ F.obj P'))) ≫
        (α_ X (F.obj P) (F.obj P')).inv)
    (hcounitD : ∀ X : D, adjD.counit.app X =
      (α_ X (F.obj P') (F.obj P)).hom ≫
        (X ◁ (((λ_ (F.obj P')).inv ▷ F.obj P) ≫ adjD.counit.app (𝟙_ D))) ≫ (ρ_ X).hom)
    (hunitF : adjD.unit.app (𝟙_ D) ≫ ((λ_ (F.obj P)).hom ▷ F.obj P') =
      ε F ≫ F.map (adjC.unit.app (𝟙_ C) ≫ ((λ_ P).hom ▷ P')) ≫ δ F P P')
    (hcounitF : ((λ_ (F.obj P')).inv ▷ F.obj P) ≫ adjD.counit.app (𝟙_ D) =
      μ F P' P ≫ F.map (((λ_ P').inv ▷ P) ≫ adjC.counit.app (𝟙_ C)) ≫ η F) :
    exactPairingOfTensorRightAdjunction adjD hunitD hcounitD =
      @Functor.mapExactPairing C _ _ D _ _ F _ P P'
        (exactPairingOfTensorRightAdjunction adjC hunitC hcounitC) := by
  refine exactPairing_eq _ _ ?_ ?_
  · exact hunitF.trans (@Functor.mapExactPairing_coevaluation C _ _ D _ _ F _ P P'
      (exactPairingOfTensorRightAdjunction adjC hunitC hcounitC)).symm
  · exact hcounitF.trans (@Functor.mapExactPairing_evaluation C _ _ D _ _ F _ P P'
      (exactPairingOfTensorRightAdjunction adjC hunitC hcounitC)).symm

/-- Inverse form of `mapLeftDualIso_ihomUnitIso_comm`. -/
@[reassoc]
theorem mapLeftDualIso_ihomUnitIso_inv_comm (Y : C) [HasLeftDual Y] [HasLeftDual (F.obj Y)]
    [Closed Y] [Closed (F.obj Y)] :
    (F.mapLeftDualIso Y).hom ≫ (TauCeti.ihomUnitIso (ᘁ(F.obj Y)) (F.obj Y)).inv =
      F.map (TauCeti.ihomUnitIso (ᘁY) Y).inv ≫ (F.ihomComparison Y).app (𝟙_ C) ≫
        (ihom (F.obj Y)).map (η F) := by
  apply uncurry_injective
  simp only [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    TauCeti.whiskerLeft_ihomUnitIso_inv_comp_ev, Functor.whiskerLeft_mapLeftDualIso_hom_evaluation]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc (F.obj Y) ((F.ihomComparison Y).app (𝟙_ C)),
    Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp_assoc,
    TauCeti.whiskerLeft_ihomUnitIso_inv_comp_ev]

/-- Commutativity of `F.mapLeftDualIso`, `TauCeti.ihomUnitIso`, and `F.ihomComparison`. -/
@[reassoc]
theorem mapLeftDualIso_ihomUnitIso_comm (Y : C) [HasLeftDual Y] [HasLeftDual (F.obj Y)]
    [Closed Y] [Closed (F.obj Y)] :
    F.map (TauCeti.ihomUnitIso (ᘁY) Y).hom ≫ (F.mapLeftDualIso Y).hom =
      (F.ihomComparison Y).app (𝟙_ C) ≫ (ihom (F.obj Y)).map (η F) ≫
        (TauCeti.ihomUnitIso (ᘁ(F.obj Y)) (F.obj Y)).hom := by
  rw [← Category.comp_id (F.mapLeftDualIso Y).hom,
    ← Iso.inv_hom_id (TauCeti.ihomUnitIso (ᘁ(F.obj Y)) (F.obj Y)),
    ← Category.assoc, Category.assoc _ (F.mapLeftDualIso Y).hom,
    mapLeftDualIso_ihomUnitIso_inv_comm_assoc, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id,
    Category.id_comp]

end StrongMonoidalBridge

/-! ### 3. `rightDualEquivalence`, `dualOne`, and `dualHopfObj` Compatibility -/

section DualOneEquivalence

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- `dualOne (𝟙_ C) _` for `ComonObj.instTensorUnit C` equals `(TauCeti.rightDualUnitIso C).inv`.
-/
theorem rightDualUnitIso_inv_eq_dualOne [RightRigidCategory C] :
    @dualOne C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)).rightDual
        (ComonObj.instTensorUnit C) (RightRigidCategory.rightDual (𝟙_ C)).exact =
      (TauCeti.rightDualUnitIso C).inv := by
  refine @ExactPairing.rightHom_ext C _ _ (𝟙_ C)
    (RightRigidCategory.rightDual (𝟙_ C)).rightDual (𝟙_ C)
    (RightRigidCategory.rightDual (𝟙_ C)).exact _ _ ?_
  have hL :
      (@dualOne C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)).rightDual
          (ComonObj.instTensorUnit C) (RightRigidCategory.rightDual (𝟙_ C)).exact) ▷ 𝟙_ C ≫
        @ExactPairing.evaluation C _ _ (𝟙_ C) _ (RightRigidCategory.rightDual (𝟙_ C)).exact =
      (λ_ (𝟙_ C)).hom := by
    let _ := ComonObj.instTensorUnit C
    simpa [ComonObj.instTensorUnit_counit] using
      @dualOne_comp_evaluation C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)).rightDual
        (ComonObj.instTensorUnit C) (RightRigidCategory.rightDual (𝟙_ C)).exact
  have hR :
      (TauCeti.rightDualUnitIso C).inv ▷ 𝟙_ C ≫
          @ExactPairing.evaluation C _ _ (𝟙_ C) _ (RightRigidCategory.rightDual (𝟙_ C)).exact =
        (ρ_ (𝟙_ C)).hom := by
    rw [TauCeti.rightDualUnitIso_inv, ExactPairing.rightDualIso_inv_whiskerRight_evaluation]
    exact TauCeti.ExactPairing.unit_evaluation
  rw [hL, hR, unitors_equal]

/-- Canonical isomorphism `𝟙_ C ≅ ((rightDualEquivalence C).functor.obj (𝟙_ C)).unmop.unop`. -/
noncomputable def rightDualEquivalenceDualOneIso [RigidCategory C] :
    𝟙_ C ≅ ((rightDualEquivalence C).functor.obj (𝟙_ C)).unmop.unop where
  hom := @dualOne C _ _ (𝟙_ C) ((rightDualEquivalence C).functor.obj (𝟙_ C)).unmop.unop
    (ComonObj.instTensorUnit C) (RightRigidCategory.rightDual (𝟙_ C)).exact
  inv := (TauCeti.rightDualUnitIso C).hom
  hom_inv_id := (congrArg (· ≫ (TauCeti.rightDualUnitIso C).hom)
    (rightDualUnitIso_inv_eq_dualOne C)).trans (TauCeti.rightDualUnitIso C).inv_hom_id
  inv_hom_id := (congrArg ((TauCeti.rightDualUnitIso C).hom ≫ ·)
    (rightDualUnitIso_inv_eq_dualOne C)).trans (TauCeti.rightDualUnitIso C).hom_inv_id

/-- Forward morphism of `rightDualEquivalenceDualOneIso C`. -/
@[simp]
theorem rightDualEquivalenceDualOneIso_hom [RigidCategory C] :
    (rightDualEquivalenceDualOneIso C).hom =
      @dualOne C _ _ (𝟙_ C) ((rightDualEquivalence C).functor.obj (𝟙_ C)).unmop.unop
        (ComonObj.instTensorUnit C) (RightRigidCategory.rightDual (𝟙_ C)).exact := (rfl)

/-- Inverse morphism of `rightDualEquivalenceDualOneIso C`. -/
@[simp]
theorem rightDualEquivalenceDualOneIso_inv [RigidCategory C] :
    (rightDualEquivalenceDualOneIso C).inv = (TauCeti.rightDualUnitIso C).hom := (rfl)

/-- Inverse of `rightDualEquivalenceDualOneIso C` equals
`(ε (rightDualEquivalence C).functor).unmop.unop`. -/
theorem rightDualEquivalenceDualOneIso_inv_eq_ε [RigidCategory C] :
    (rightDualEquivalenceDualOneIso C).inv =
      (Functor.LaxMonoidal.ε (rightDualEquivalence C).functor).unmop.unop :=
  (TauCeti.rightDualUnitIso_hom C).trans
    (congrArg (fun k ↦ k.unmop.unop) (TauCeti.rightDualFunctor_ε C)).symm

/-- Forward morphism of `rightDualEquivalenceDualOneIso C` equals
`(η (rightDualEquivalence C).functor).unmop.unop`. -/
theorem rightDualEquivalenceDualOneIso_hom_eq_η [RigidCategory C] :
    (rightDualEquivalenceDualOneIso C).hom =
      (Functor.OplaxMonoidal.η (rightDualEquivalence C).functor).unmop.unop :=
  (rightDualUnitIso_inv_eq_dualOne C).trans ((TauCeti.rightDualUnitIso_inv C).trans
    (congrArg (fun k ↦ k.unmop.unop) (TauCeti.rightDualFunctor_η C)).symm)

/-- `rightDualEquivalenceDualOneIso C` agrees with `(TauCeti.rightDualUnitIso C).symm`. -/
theorem rightDualEquivalenceDualOneIso_eq_symm [RigidCategory C] :
    rightDualEquivalenceDualOneIso C = (TauCeti.rightDualUnitIso C).symm := by
  ext; exact rightDualUnitIso_inv_eq_dualOne C

/-- Pairing `(rightDualEquivalenceDualOneIso C).hom` with `𝟙_ C` yields `(λ_ (𝟙_ C)).hom`. -/
@[reassoc]
theorem rightDualEquivalenceDualOneIso_comp_evaluation [RigidCategory C] :
    (rightDualEquivalenceDualOneIso C).hom ▷ 𝟙_ C ≫
        @ExactPairing.evaluation C _ _ (𝟙_ C) _ (RightRigidCategory.rightDual (𝟙_ C)).exact =
      (λ_ (𝟙_ C)).hom := by
  rw [rightDualEquivalenceDualOneIso_hom]
  let _ := ComonObj.instTensorUnit C
  simpa [ComonObj.instTensorUnit_counit] using
    @dualOne_comp_evaluation C _ _ (𝟙_ C)
      ((rightDualEquivalence C).functor.obj (𝟙_ C)).unmop.unop
      (ComonObj.instTensorUnit C) (RightRigidCategory.rightDual (𝟙_ C)).exact

open scoped ComonObj MonObj HopfObj

/-- For any comonoid `H`, `dualOne H Hᘁ` factors via `(rightDualEquivalenceDualOneIso C).hom`.
-/
theorem rightDualEquivalence_dualOne [RigidCategory C] (H : C) [ComonObj H] :
    @dualOne C _ _ H ((rightDualEquivalence C).functor.obj H).unmop.unop _
        (RightRigidCategory.rightDual H).exact =
      (rightDualEquivalenceDualOneIso C).hom ≫
        ((rightDualEquivalence C).functor.map ε[H]).unmop.unop := by
  refine @ExactPairing.rightHom_ext C _ _ H ((rightDualEquivalence C).functor.obj H).unmop.unop
    (𝟙_ C) (RightRigidCategory.rightDual H).exact _ _ ?_
  have hL := @dualOne_comp_evaluation C _ _ H
    ((rightDualEquivalence C).functor.obj H).unmop.unop _ (RightRigidCategory.rightDual H).exact
  rw [hL, MonoidalCategory.comp_whiskerRight, Category.assoc]
  have h1 : (((rightDualEquivalence C).functor.map ε[H]).unmop.unop) ▷ H ≫
        @ExactPairing.evaluation C _ _ H _ (RightRigidCategory.rightDual H).exact =
      ((rightDualEquivalence C).functor.obj (𝟙_ C)).unmop.unop ◁ ε[H] ≫
        @ExactPairing.evaluation C _ _ (𝟙_ C) _ (RightRigidCategory.rightDual (𝟙_ C)).exact :=
    @rightAdjointMate_comp_evaluation C _ _ H (𝟙_ C) (RightRigidCategory.rightDual H)
      (RightRigidCategory.rightDual (𝟙_ C)) ε[H]
  rw [h1, ← whisker_exchange_assoc, rightDualEquivalenceDualOneIso_comp_evaluation]; monoidal

/-- For any monoid `H`, `dualCounit H Hᘁ` factors via `(rightDualEquivalenceDualOneIso C).inv`.
-/
theorem rightDualEquivalence_dualCounit [RigidCategory C] (H : C) [MonObj H] :
    @dualCounit C _ _ H ((rightDualEquivalence C).functor.obj H).unmop.unop _
        (RightRigidCategory.rightDual H).exact =
      ((rightDualEquivalence C).functor.map η[H]).unmop.unop ≫
        (rightDualEquivalenceDualOneIso C).inv := by
  let H' := ((rightDualEquivalence C).functor.obj H).unmop.unop
  let I' := ((rightDualEquivalence C).functor.obj (𝟙_ C)).unmop.unop
  let g := ((rightDualEquivalence C).functor.map η[H]).unmop.unop
  have hg : g ▷ 𝟙_ C ≫ @ExactPairing.evaluation C _ _ (𝟙_ C) I'
        (RightRigidCategory.rightDual (𝟙_ C)).exact =
      H' ◁ η[H] ≫ @ExactPairing.evaluation C _ _ H _ (RightRigidCategory.rightDual H).exact :=
    @rightAdjointMate_comp_evaluation C _ _ (𝟙_ C) H (RightRigidCategory.rightDual (𝟙_ C))
      (RightRigidCategory.rightDual H) η[H]
  have hunit : (rightDualEquivalenceDualOneIso C).inv ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom =
      @ExactPairing.evaluation C _ _ (𝟙_ C) I' (RightRigidCategory.rightDual (𝟙_ C)).exact := by
    rw [rightDualEquivalenceDualOneIso_inv, TauCeti.rightDualUnitIso_hom,
      ← TauCeti.ExactPairing.unit_evaluation]
    exact ExactPairing.rightDualIso_hom_whiskerRight_evaluation
      (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  have hnat : (ρ_ H').hom ≫ g ≫ (rightDualEquivalenceDualOneIso C).inv =
      H' ◁ η[H] ≫ @ExactPairing.evaluation C _ _ H _ (RightRigidCategory.rightDual H).exact := by
    rw [← rightUnitor_naturality, MonoidalCategory.comp_whiskerRight, Category.assoc, hunit, hg]
  rw [@dualCounit_def C _ _ H H' _ (RightRigidCategory.rightDual H).exact, ← hnat,
    Iso.inv_hom_id_assoc]

/-- Compatibility of `dualHopfObj H Hᘁ` with `rightDualEquivalence C`. -/
theorem rightDualEquivalence_dualHopfObj_compat [SymmetricCategory C] [RigidCategory C]
    (H : C) [HopfObj H] :
    (@dualHopfObj C _ _ _ H ((rightDualEquivalence C).functor.obj H).unmop.unop _
        (RightRigidCategory.rightDual H).exact).one =
        (rightDualEquivalenceDualOneIso C).hom ≫
          ((rightDualEquivalence C).functor.map ε[H]).unmop.unop ∧
      (@dualHopfObj C _ _ _ H ((rightDualEquivalence C).functor.obj H).unmop.unop _
        (RightRigidCategory.rightDual H).exact).counit =
        ((rightDualEquivalence C).functor.map η[H]).unmop.unop ≫
          (rightDualEquivalenceDualOneIso C).inv ∧
      (@dualHopfObj C _ _ _ H ((rightDualEquivalence C).functor.obj H).unmop.unop _
        (RightRigidCategory.rightDual H).exact).antipode =
        ((rightDualEquivalence C).functor.map 𝒮[H]).unmop.unop := by
  refine ⟨(@dualHopfObj_one C _ _ _ H _ _ (RightRigidCategory.rightDual H).exact).trans
      (rightDualEquivalence_dualOne C H),
    (@dualHopfObj_counit C _ _ _ H _ _ (RightRigidCategory.rightDual H).exact).trans
      (rightDualEquivalence_dualCounit C H),
    (@dualHopfObj_antipode C _ _ _ H _ _ (RightRigidCategory.rightDual H).exact).trans ?_⟩
  refine @ExactPairing.rightHom_ext C _ _ H _ _ (RightRigidCategory.rightDual H).exact _ _ ?_
  have hL := @dualAntipode_comp_evaluation C _ _ _ H
    ((rightDualEquivalence C).functor.obj H).unmop.unop _ (RightRigidCategory.rightDual H).exact
  have hR := @rightAdjointMate_comp_evaluation C _ _ H H
    (RightRigidCategory.rightDual H) (RightRigidCategory.rightDual H) 𝒮[H]
  exact hL.trans hR.symm

section MonoidalFunctorDualHopf

variable {C} {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.Monoidal]

/-- Strong monoidal preservation of `dualOne H H'`. -/
theorem mapExactPairing_dualOne (H H' : C) [ComonObj H] [ExactPairing H H'] :
    @dualOne D _ _ (F.obj H) (F.obj H') (Functor.obj.instComonObj H F) (F.mapExactPairing H H') =
      Functor.LaxMonoidal.ε F ≫ F.map (dualOne H H') := by
  let _ := Functor.obj.instComonObj H F; let _ := F.mapExactPairing H H'
  refine ExactPairing.rightHom_ext (X := F.obj H) ?_
  rw [dualOne_comp_evaluation, MonoidalCategory.comp_whiskerRight, Category.assoc,
    Functor.mapExactPairing_evaluation, Functor.LaxMonoidal.μ_natural_left_assoc,
    ← F.map_comp_assoc, dualOne_comp_evaluation, F.map_comp, Category.assoc,
    ← Functor.LaxMonoidal.left_unitality_assoc, Functor.obj.ε_def]

/-- Evaluation identity for `dualOne` under `F.mapExactPairing`. -/
@[reassoc]
theorem mapExactPairing_dualOne_comp_evaluation (H H' : C) [ComonObj H] [ExactPairing H H'] :
    (@dualOne D _ _ (F.obj H) (F.obj H') (Functor.obj.instComonObj H F)
        (F.mapExactPairing H H')) ▷ F.obj H ≫
        @ExactPairing.evaluation D _ _ (F.obj H) (F.obj H') (F.mapExactPairing H H') =
      (λ_ (F.obj H)).hom ≫ F.map ε[H] ≫ Functor.OplaxMonoidal.η F := by
  let _ := Functor.obj.instComonObj H F; let _ := F.mapExactPairing H H'
  exact dualOne_comp_evaluation (F.obj H) (F.obj H')

/-- Compatibility of `dualOne` with `F.mapRightDualIso`. -/
theorem mapRightDualIso_dualOne (H : C) [ComonObj H] [HasRightDual H] [HasRightDual (F.obj H)] :
    Functor.LaxMonoidal.ε F ≫ F.map (dualOne H Hᘁ) ≫ (F.mapRightDualIso H).hom =
      @dualOne D _ _ (F.obj H) (F.obj H)ᘁ (Functor.obj.instComonObj H F) HasRightDual.exact := by
  let _ := Functor.obj.instComonObj H F
  refine ExactPairing.rightHom_ext (X := F.obj H) ?_
  rw [dualOne_comp_evaluation, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.comp_whiskerRight, Category.assoc, Category.assoc,
    Functor.mapRightDualIso_hom_whiskerRight_evaluation, Functor.LaxMonoidal.μ_natural_left_assoc,
    ← F.map_comp_assoc, dualOne_comp_evaluation, F.map_comp, Category.assoc,
    ← Functor.LaxMonoidal.left_unitality_assoc, Functor.obj.ε_def]

/-- Strong monoidal preservation of `dualCounit`. -/
theorem mapExactPairing_dualCounit (H H' : C) [MonObj H] [ExactPairing H H'] :
    @dualCounit D _ _ (F.obj H) (F.obj H') (Functor.monObjObj H) (F.mapExactPairing H H') =
      F.map (dualCounit H H') ≫ Functor.OplaxMonoidal.η F := by
  let _ := Functor.monObjObj (F := F) H; let _ := F.mapExactPairing H H'
  rw [dualCounit_def, Functor.mapExactPairing_evaluation]
  change (ρ_ (F.obj H')).inv ≫ F.obj H' ◁ (Functor.LaxMonoidal.ε F ≫ F.map η[H]) ≫
      Functor.LaxMonoidal.μ F H' H ≫ F.map (ε_ H H') ≫ Functor.OplaxMonoidal.η F =
    F.map (dualCounit H H') ≫ Functor.OplaxMonoidal.η F
  rw [MonoidalCategory.whiskerLeft_comp_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    ← Functor.Monoidal.map_rightUnitor_inv_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc,
    dualCounit_def, Category.assoc]

/-- Braided strong monoidal preservation of `dualAntipode`. -/
theorem mapExactPairing_dualAntipode [BraidedCategory C] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] (H H' : C) [HopfObj H] [ExactPairing H H'] [HopfObj (F.obj H)]
    (hS : 𝒮[F.obj H] = F.map 𝒮[H]) :
    @dualAntipode D _ _ _ (F.obj H) (F.obj H') _ (F.mapExactPairing H H') =
      F.map (dualAntipode H H') := by
  let _ := F.mapExactPairing H H'
  refine ExactPairing.rightHom_ext (X := F.obj H) ?_
  rw [dualAntipode_comp_evaluation, Functor.mapExactPairing_evaluation, hS,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp_assoc,
    ← @dualAntipode_comp_evaluation C _ _ _ H H' _ _, F.map_comp, Category.assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc]

/-- Compatibility of `dualHopfObj` antipode with `F.mapRightDualIso`. -/
theorem mapRightDualIso_dualHopfObj_antipode [SymmetricCategory C] [SymmetricCategory D]
    (F : C ⥤ D) [F.Braided] (H : C) [HopfObj H] [HasRightDual H] [HasRightDual (F.obj H)]
    [HopfObj (F.obj H)] (hS : 𝒮[F.obj H] = F.map 𝒮[H]) :
    F.map (dualHopfObj H Hᘁ).antipode ≫ (F.mapRightDualIso H).hom =
      (F.mapRightDualIso H).hom ≫ (dualHopfObj (F.obj H) (F.obj H)ᘁ).antipode := by
  rw [dualHopfObj_antipode, dualHopfObj_antipode]
  refine ExactPairing.rightHom_ext (X := F.obj H) ?_
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc,
    Functor.mapRightDualIso_hom_whiskerRight_evaluation,
    Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp_assoc,
    dualAntipode_comp_evaluation, F.map_comp, Category.assoc]
  symm
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, dualAntipode_comp_evaluation,
    ← whisker_exchange_assoc, Functor.mapRightDualIso_hom_whiskerRight_evaluation, hS,
    Functor.LaxMonoidal.μ_natural_right_assoc]

end MonoidalFunctorDualHopf

end DualOneEquivalence

/-! ### 4. Coherence of Left, Right, and Double Dual Equivalences -/

section EquivalenceCoherence

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- Left triangle identity for `rightDualEquivalence C`, unwrapped in `C`. -/
@[reassoc]
theorem rightDualEquivalence_leftTriangle_unwrapped (X : C) :
    (rightDualLeftDualIso C).inv.app Xᘁ ≫ ((leftDualRightDualIso C).inv.app X)ᘁ = 𝟙 Xᘁ := by
  have h := (rightDualEquivalence C).functor_unitIso_comp X
  have hu : (rightDualEquivalence C).unitIso.hom.app X = (leftDualRightDualIso C).inv.app X := by
    rw [TauCeti.rightDualEquivalence_unitIso]; rfl
  have hc : (rightDualEquivalence C).counitIso.hom.app ((rightDualEquivalence C).functor.obj X) =
      ((rightDualLeftDualIso C).inv.app Xᘁ).op.mop := by
    rw [TauCeti.rightDualEquivalence_counitIso_hom_app]; rfl
  rw [hu, hc] at h
  exact (congrArg Quiver.Hom.unop (_root_.CategoryTheory.unmop_comp
    (f := (rightDualEquivalence C).functor.map ((leftDualRightDualIso C).inv.app X))
    (g := ((rightDualLeftDualIso C).inv.app Xᘁ).op.mop))).symm.trans
    (congrArg (fun k : (rightDualEquivalence C).functor.obj X ⟶
      (rightDualEquivalence C).functor.obj X ↦ k.unmop.unop) h)

/-- Left triangle identity for `leftDualEquivalence C`, unwrapped in `C`. -/
@[reassoc]
theorem leftDualEquivalence_leftTriangle_unwrapped (X : C) :
    (leftDualRightDualIso C).inv.app (ᘁX) ≫ (ᘁ((rightDualLeftDualIso C).inv.app X)) =
      𝟙 (ᘁX) := by
  have h := (leftDualEquivalence C).functor_unitIso_comp X
  have hu : (leftDualEquivalence C).unitIso.hom.app X = (rightDualLeftDualIso C).inv.app X := by
    rw [TauCeti.leftDualEquivalence_unitIso]; rfl
  have hc : (leftDualEquivalence C).counitIso.hom.app ((leftDualEquivalence C).functor.obj X) =
      ((leftDualRightDualIso C).inv.app (ᘁX)).op.mop := by
    rw [TauCeti.leftDualEquivalence_counitIso_hom_app]; rfl
  rw [hu, hc] at h
  exact (congrArg Quiver.Hom.unop (_root_.CategoryTheory.unmop_comp
    (f := (leftDualEquivalence C).functor.map ((rightDualLeftDualIso C).inv.app X))
    (g := ((leftDualRightDualIso C).inv.app (ᘁX)).op.mop))).symm.trans
    (congrArg (fun k : (leftDualEquivalence C).functor.obj X ⟶
      (leftDualEquivalence C).functor.obj X ↦ k.unmop.unop) h)

/-- Left triangle identity for `doubleRightDualEquivalence C`. -/
@[reassoc]
theorem doubleRightDualEquivalence_left_triangle (X : C) :
    ((doubleRightDualCompDoubleLeftDual C).inv.app X)ᘁᘁ ≫
        (doubleLeftDualCompDoubleRightDual C).hom.app Xᘁᘁ = 𝟙 Xᘁᘁ := by
  have h := (doubleRightDualEquivalence C).functor_unit_comp X
  have hu : (doubleRightDualEquivalence C).unit.app X =
      (doubleRightDualCompDoubleLeftDual C).inv.app X := by
    rw [Equivalence.unit, TauCeti.doubleRightDualEquivalence_unitIso]; rfl
  have hc : (doubleRightDualEquivalence C).counit.app
        ((doubleRightDualEquivalence C).functor.obj X) =
      (doubleLeftDualCompDoubleRightDual C).hom.app Xᘁᘁ := by
    rw [Equivalence.counit, TauCeti.doubleRightDualEquivalence_counitIso]; rfl
  rw [hu, hc] at h; exact h

/-- Right triangle identity for `doubleRightDualEquivalence C`. -/
@[reassoc]
theorem doubleRightDualEquivalence_right_triangle (X : C) :
    (doubleRightDualCompDoubleLeftDual C).inv.app (ᘁ(ᘁX)) ≫
        (ᘁ(ᘁ((doubleLeftDualCompDoubleRightDual C).hom.app X))) = 𝟙 (ᘁ(ᘁX)) := by
  have h := (doubleRightDualEquivalence C).unit_inverse_comp X
  have hu : (doubleRightDualEquivalence C).unit.app
        ((doubleRightDualEquivalence C).inverse.obj X) =
      (doubleRightDualCompDoubleLeftDual C).inv.app (ᘁ(ᘁX)) := by
    rw [Equivalence.unit, TauCeti.doubleRightDualEquivalence_unitIso]; rfl
  have hc : (doubleRightDualEquivalence C).counit.app X =
      (doubleLeftDualCompDoubleRightDual C).hom.app X := by
    rw [Equivalence.counit, TauCeti.doubleRightDualEquivalence_counitIso]
  rw [hu, hc] at h; exact h

/-- Functor of `(leftDualEquivalence C).trans (rightDualEquivalence C).symm`. -/
theorem leftDualEquivalence_trans_rightDualEquivalence_symm_functor :
    ((leftDualEquivalence C).trans (rightDualEquivalence C).symm).functor =
      doubleLeftDualFunctor C := (rfl)

/-- Inverse of `(leftDualEquivalence C).trans (rightDualEquivalence C).symm`. -/
theorem leftDualEquivalence_trans_rightDualEquivalence_symm_inverse :
    ((leftDualEquivalence C).trans (rightDualEquivalence C).symm).inverse =
      doubleRightDualFunctor C := (rfl)

/-- Unit isomorphism of `(leftDualEquivalence C).trans (rightDualEquivalence C).symm`. -/
theorem leftDualEquivalence_trans_rightDualEquivalence_symm_unitIso :
    ((leftDualEquivalence C).trans (rightDualEquivalence C).symm).unitIso =
      (doubleLeftDualCompDoubleRightDual C).symm := by
  ext X
  simp only [Equivalence.trans_functor, Equivalence.trans_inverse, Functor.comp_obj,
    Functor.id_obj, Equivalence.trans_unitIso, Functor.isoWhiskerRight_trans, Iso.trans_assoc,
    Iso.trans_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, _root_.CategoryTheory.Functor.map_id, Functor.whiskerLeft_app,
    Functor.rightUnitor_inv_app, _root_.CategoryTheory.Category.id_comp,
    _root_.CategoryTheory.Category.comp_id, doubleLeftDualCompDoubleRightDual_inv_app]
  rw [leftDualEquivalence_unitIso, Iso.symm_hom, Equivalence.symm_unitIso, Iso.symm_hom,
    rightDualEquivalence_counitIso_inv_app]; rfl

/-- Counit isomorphism of `(leftDualEquivalence C).trans (rightDualEquivalence C).symm`. -/
theorem leftDualEquivalence_trans_rightDualEquivalence_symm_counitIso :
    ((leftDualEquivalence C).trans (rightDualEquivalence C).symm).counitIso =
      doubleRightDualCompDoubleLeftDual C := by
  ext X
  simp only [Equivalence.trans_inverse, Equivalence.trans_functor, Functor.comp_obj,
    Functor.id_obj, Equivalence.trans_counitIso, Functor.isoWhiskerRight_trans, Iso.trans_assoc,
    Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, _root_.CategoryTheory.Functor.map_id, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app, _root_.CategoryTheory.Category.id_comp,
    doubleRightDualCompDoubleLeftDual_hom_app]
  rw [Equivalence.symm_counitIso, Iso.symm_hom, leftDualEquivalence_counitIso_hom_app,
    rightDualEquivalence_unitIso, Iso.symm_inv]; rfl

/-- `(leftDualEquivalence C).trans (rightDualEquivalence C).symm` is a monoidal equivalence. -/
theorem leftDualEquivalence_trans_rightDualEquivalence_symm_isMonoidal :
    ((leftDualEquivalence C).trans (rightDualEquivalence C).symm).IsMonoidal := inferInstance

/-- Monoidal unit coherence for `doubleRightDualCompDoubleLeftDual C`. -/
@[reassoc] theorem doubleRightDualCompDoubleLeftDual_unit :
    Functor.LaxMonoidal.ε (doubleRightDualFunctor C ⋙ doubleLeftDualFunctor C) ≫
        (doubleRightDualCompDoubleLeftDual C).hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
  simpa using NatTrans.IsMonoidal.unit (τ := (doubleRightDualCompDoubleLeftDual C).hom)

/-- Monoidal tensor coherence for `doubleRightDualCompDoubleLeftDual C`. -/
@[reassoc] theorem doubleRightDualCompDoubleLeftDual_tensor (X Y : C) :
    Functor.LaxMonoidal.μ (doubleRightDualFunctor C ⋙ doubleLeftDualFunctor C) X Y ≫
        (doubleRightDualCompDoubleLeftDual C).hom.app (X ⊗ Y) =
      (doubleRightDualCompDoubleLeftDual C).hom.app X ⊗ₘ
        (doubleRightDualCompDoubleLeftDual C).hom.app Y := by
  simpa using NatTrans.IsMonoidal.tensor (τ := (doubleRightDualCompDoubleLeftDual C).hom) X Y

/-- Monoidal unit coherence for `doubleLeftDualCompDoubleRightDual C`. -/
@[reassoc] theorem doubleLeftDualCompDoubleRightDual_unit :
    Functor.LaxMonoidal.ε (doubleLeftDualFunctor C ⋙ doubleRightDualFunctor C) ≫
        (doubleLeftDualCompDoubleRightDual C).hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
  simpa using NatTrans.IsMonoidal.unit (τ := (doubleLeftDualCompDoubleRightDual C).hom)

/-- Monoidal tensor coherence for `doubleLeftDualCompDoubleRightDual C`. -/
@[reassoc] theorem doubleLeftDualCompDoubleRightDual_tensor (X Y : C) :
    Functor.LaxMonoidal.μ (doubleLeftDualFunctor C ⋙ doubleRightDualFunctor C) X Y ≫
        (doubleLeftDualCompDoubleRightDual C).hom.app (X ⊗ Y) =
      (doubleLeftDualCompDoubleRightDual C).hom.app X ⊗ₘ
        (doubleLeftDualCompDoubleRightDual C).hom.app Y := by
  simpa using NatTrans.IsMonoidal.tensor (τ := (doubleLeftDualCompDoubleRightDual C).hom) X Y

/-- Full coherence package for left, right, and double dual equivalences. -/
theorem leftRightDual_inverseEquivalence_coherence :
    (∀ X : C, (rightDualLeftDualIso C).inv.app Xᘁ ≫ ((leftDualRightDualIso C).inv.app X)ᘁ =
        𝟙 Xᘁ) ∧
    (∀ X : C, (leftDualRightDualIso C).inv.app (ᘁX) ≫ (ᘁ((rightDualLeftDualIso C).inv.app X)) =
        𝟙 (ᘁX)) ∧
    (∀ X : C, ((doubleRightDualCompDoubleLeftDual C).inv.app X)ᘁᘁ ≫
        (doubleLeftDualCompDoubleRightDual C).hom.app Xᘁᘁ = 𝟙 Xᘁᘁ) ∧
    (∀ X : C, (doubleRightDualCompDoubleLeftDual C).inv.app (ᘁ(ᘁX)) ≫
        (ᘁ(ᘁ((doubleLeftDualCompDoubleRightDual C).hom.app X))) = 𝟙 (ᘁ(ᘁX))) ∧
    (((leftDualEquivalence C).trans (rightDualEquivalence C).symm).unitIso =
        (doubleLeftDualCompDoubleRightDual C).symm ∧
      ((leftDualEquivalence C).trans (rightDualEquivalence C).symm).counitIso =
        doubleRightDualCompDoubleLeftDual C) :=
  ⟨rightDualEquivalence_leftTriangle_unwrapped C, leftDualEquivalence_leftTriangle_unwrapped C,
   doubleRightDualEquivalence_left_triangle C, doubleRightDualEquivalence_right_triangle C,
   leftDualEquivalence_trans_rightDualEquivalence_symm_unitIso C,
   leftDualEquivalence_trans_rightDualEquivalence_symm_counitIso C⟩

end EquivalenceCoherence

/-! ### 5. Double Dual Commutation Under Strong Monoidal Functors -/

section DoubleDualCommutation

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.Monoidal]

private theorem eq_of_eqToHom_conj {E : Type*} [Category E] {A B : E} {hA : A = A}
    {hB : B = B} {f g : A ⟶ B} (hfg : f = g) :
    f ≫ (eqToIso hB).hom = (eqToIso hA).hom ≫ g := by
  rw [eqToIso.hom, eqToIso.hom, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact hfg

private theorem eq_of_eqToIso_inv_conj {E : Type*} [Category E] {A B : E} {hA : A = A}
    {hB : B = B} {f g : B ⟶ A} (hfg : f = g) :
    (eqToIso hB).inv ≫ f = g ≫ (eqToIso hA).hom := by
  rw [eqToIso.inv, eqToIso.hom, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact hfg

/-- Canonical isomorphism `(F.mapHasRightDual X).rightDual ≅ (F.obj X)ᘁ`. -/
noncomputable def mapHasRightDualComparisonIso (X : C) [HasRightDual X]
    [HasRightDual (F.obj X)] : (F.mapHasRightDual X).rightDual ≅ (F.obj X)ᘁ :=
  eqToIso (F.mapHasRightDual_rightDual X) ≪≫ F.mapRightDualIso X

/-- Forward morphism of `mapHasRightDualComparisonIso`. -/
@[simp] theorem mapHasRightDualComparisonIso_hom (X : C) [HasRightDual X]
    [HasRightDual (F.obj X)] :
    (mapHasRightDualComparisonIso F X).hom =
      (eqToIso (F.mapHasRightDual_rightDual X)).hom ≫ (F.mapRightDualIso X).hom := (rfl)

/-- Canonical isomorphism `(F.mapHasLeftDual Y).leftDual ≅ ᘁ(F.obj Y)`. -/
noncomputable def mapHasLeftDualComparisonIso (Y : C) [HasLeftDual Y]
    [HasLeftDual (F.obj Y)] : (F.mapHasLeftDual Y).leftDual ≅ ᘁ(F.obj Y) :=
  eqToIso (F.mapHasLeftDual_leftDual Y) ≪≫ F.mapLeftDualIso Y

/-- Forward morphism of `mapHasLeftDualComparisonIso`. -/
@[simp] theorem mapHasLeftDualComparisonIso_hom (Y : C) [HasLeftDual Y]
    [HasLeftDual (F.obj Y)] :
    (mapHasLeftDualComparisonIso F Y).hom =
      (eqToIso (F.mapHasLeftDual_leftDual Y)).hom ≫ (F.mapLeftDualIso Y).hom := (rfl)

/-- Naturality of `F.mapLeftDualIso` with respect to left adjoint mates. -/
@[reassoc] theorem mapLeftDualIso_hom_naturality {X Y : C} [HasLeftDual X] [HasLeftDual Y]
    [HasLeftDual (F.obj X)] [HasLeftDual (F.obj Y)] (f : X ⟶ Y) :
    F.map (ᘁf) ≫ (F.mapLeftDualIso X).hom = (F.mapLeftDualIso Y).hom ≫ (ᘁ(F.map f)) := by
  refine ExactPairing.leftDualHom_ext (Y := F.obj X) ?_
  have h : F.map (X ◁ (ᘁf)) ≫ F.map (ε_ (ᘁX) X) = F.map (f ▷ ᘁY) ≫ F.map (ε_ (ᘁY) Y) := by
    rw [← F.map_comp, leftAdjointMate_comp_evaluation, F.map_comp]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.whiskerLeft_mapLeftDualIso_hom_evaluation, leftAdjointMate_comp_evaluation,
    whisker_exchange_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc, reassoc_of% h]

/-- Naturality of `(F.mapLeftDualIso _).inv`. -/
@[reassoc] theorem mapLeftDualIso_inv_naturality {X Y : C} [HasLeftDual X] [HasLeftDual Y]
    [HasLeftDual (F.obj X)] [HasLeftDual (F.obj Y)] (f : X ⟶ Y) :
    (ᘁ(F.map f)) ≫ (F.mapLeftDualIso X).inv = (F.mapLeftDualIso Y).inv ≫ F.map (ᘁf) := by
  rw [Iso.comp_inv_eq, Category.assoc, mapLeftDualIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- `mapLeftDualIso` for the identity functor is `Iso.refl`. -/
@[simp] theorem mapLeftDualIso_id (Y : C) [hY : HasLeftDual Y] :
    (𝟭 C).mapLeftDualIso Y (_hFY := hY) = Iso.refl _ := by
  ext
  refine @ExactPairing.leftDualHom_ext C _ _ (ᘁY) Y (ᘁY) hY.exact _ _ ?_
  exact (Functor.whiskerLeft_mapLeftDualIso_hom_evaluation (F := 𝟭 C) Y (_hFY := hY)).trans
    (by simp)

/-- `mapLeftDualIso` for a composite functor `F ⋙ G`. -/
@[simp] theorem mapLeftDualIso_comp {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
    (G : D ⥤ E) [G.Monoidal] (Y : C) [HasLeftDual Y] [HasLeftDual (F.obj Y)]
    [hGFY : HasLeftDual (G.obj (F.obj Y))] :
    (F ⋙ G).mapLeftDualIso Y (_hFY := hGFY) =
      G.mapIso (F.mapLeftDualIso Y) ≪≫ G.mapLeftDualIso (F.obj Y) := by
  ext
  refine @ExactPairing.leftDualHom_ext E _ _ (ᘁ(G.obj (F.obj Y))) (G.obj (F.obj Y))
    (G.obj (F.obj (ᘁY))) hGFY.exact _ _ ?_
  refine (Functor.whiskerLeft_mapLeftDualIso_hom_evaluation (F := F ⋙ G) Y (_hFY := hGFY)).trans
    ?_
  dsimp only [Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom]
  rw [MonoidalCategory.whiskerLeft_comp_assoc, Functor.whiskerLeft_mapLeftDualIso_hom_evaluation,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← G.map_comp_assoc,
    Functor.whiskerLeft_mapLeftDualIso_hom_evaluation]
  simp

section DoubleRightDualComm

variable [RightRigidCategory C] [RightRigidCategory D]

/-- Canonical commutation isomorphism
`((F.mapHasRightDual Xᘁ).rightDual) ≅ (doubleRightDualFunctor D).obj (F.obj X)`. -/
noncomputable def mapHasDualDoubleDualCommIso (X : C) :
    (F.mapHasRightDual Xᘁ).rightDual ≅ (doubleRightDualFunctor D).obj (F.obj X) :=
  eqToIso (F.mapHasRightDual_rightDual Xᘁ) ≪≫ F.mapDoubleRightDualIso X ≪≫
    eqToIso (TauCeti.doubleRightDualFunctor_obj (F.obj X)).symm

/-- Definitional factorization of `mapHasDualDoubleDualCommIso`. -/
theorem mapHasDualDoubleDualCommIso_def (X : C) :
    mapHasDualDoubleDualCommIso F X =
      eqToIso (F.mapHasRightDual_rightDual Xᘁ) ≪≫ F.mapDoubleRightDualIso X ≪≫
        eqToIso (TauCeti.doubleRightDualFunctor_obj (F.obj X)).symm := (rfl)

/-- Forward morphism of `mapHasDualDoubleDualCommIso` via `F.mapDoubleRightDualNatIso`. -/
@[simp] theorem mapHasDualDoubleDualCommIso_hom (X : C) :
    (mapHasDualDoubleDualCommIso F X).hom =
      (eqToIso (F.mapHasRightDual_rightDual Xᘁ)).hom ≫
        (eqToIso (congrArg F.obj (TauCeti.doubleRightDualFunctor_obj X).symm)).hom ≫
        F.mapDoubleRightDualNatIso.hom.app X := by
  rw [mapHasDualDoubleDualCommIso_def, Iso.trans_hom, Iso.trans_hom]
  exact congrArg ((eqToIso (F.mapHasRightDual_rightDual Xᘁ)).hom ≫ ·)
    (eq_of_eqToHom_conj (Functor.mapDoubleRightDualNatIso_hom_app (F := F) X).symm)

/-- Inverse morphism of `mapHasDualDoubleDualCommIso` via `F.mapDoubleRightDualNatIso`. -/
@[simp] theorem mapHasDualDoubleDualCommIso_inv (X : C) :
    (mapHasDualDoubleDualCommIso F X).inv =
      F.mapDoubleRightDualNatIso.inv.app X ≫
        (eqToIso (congrArg F.obj (TauCeti.doubleRightDualFunctor_obj X))).hom ≫
        (eqToIso (F.mapHasRightDual_rightDual Xᘁ)).inv := by
  have happ : (eqToIso (TauCeti.doubleRightDualFunctor_obj (F.obj X)).symm).inv ≫
        (F.mapDoubleRightDualIso X).inv =
      F.mapDoubleRightDualNatIso.inv.app X ≫
        (eqToIso (congrArg F.obj (TauCeti.doubleRightDualFunctor_obj X))).hom :=
    eq_of_eqToIso_inv_conj (Functor.mapDoubleRightDualNatIso_inv_app (F := F) X).symm
  rw [mapHasDualDoubleDualCommIso_def, Iso.trans_inv, Iso.trans_inv, happ, Category.assoc]

/-- Conjugating `mapHasDualDoubleDualCommIso` by `eqToIso` recovers `F.mapDoubleRightDualIso`.
-/
theorem eqToIso_symm_trans_mapHasDualDoubleDualCommIso (X : C) :
    (eqToIso (F.mapHasRightDual_rightDual Xᘁ)).symm ≪≫ mapHasDualDoubleDualCommIso F X ≪≫
        eqToIso (TauCeti.doubleRightDualFunctor_obj (F.obj X)) =
      F.mapDoubleRightDualIso X := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
    mapHasDualDoubleDualCommIso_def, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.assoc, eqToHom_trans, Category.comp_id]

/-- Naturality of `mapHasDualDoubleDualCommIso` via `F.mapDoubleRightDualIso_hom_naturality`.
-/
@[reassoc] theorem mapHasDualDoubleDualCommIso_naturality {X Y : C} (f : X ⟶ Y) :
    F.map (fᘁᘁ) ≫ (eqToIso (F.mapHasRightDual_rightDual Yᘁ)).inv ≫
        (mapHasDualDoubleDualCommIso F Y).hom ≫
        (eqToIso (TauCeti.doubleRightDualFunctor_obj (F.obj Y))).hom =
      (eqToIso (F.mapHasRightDual_rightDual Xᘁ)).inv ≫
        (mapHasDualDoubleDualCommIso F X).hom ≫
        (eqToIso (TauCeti.doubleRightDualFunctor_obj (F.obj X))).hom ≫
        ((F.map f)ᘁ : (F.obj Y)ᘁ ⟶ (F.obj X)ᘁ)ᘁ := by
  simp only [mapHasDualDoubleDualCommIso_def, Iso.trans_hom, eqToIso.hom, eqToIso.inv,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans,
    Category.comp_id]
  exact F.mapDoubleRightDualIso_hom_naturality f

/-- For the identity functor, `mapHasDualDoubleDualCommIso` reduces to `eqToIso`. -/
@[simp] theorem mapHasDualDoubleDualCommIso_id (X : C) :
    mapHasDualDoubleDualCommIso (𝟭 C) X =
      eqToIso ((𝟭 C).mapHasRightDual_rightDual Xᘁ) ≪≫
        eqToIso (TauCeti.doubleRightDualFunctor_obj X).symm := by
  rw [mapHasDualDoubleDualCommIso_def, Functor.mapDoubleRightDualIso_id, Iso.refl_trans]

/-- Composition law for `mapHasDualDoubleDualCommIso` along `F ⋙ G`. -/
theorem mapHasDualDoubleDualCommIso_comp {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
    [RightRigidCategory E] (G : D ⥤ E) [G.Monoidal] (X : C) :
    (eqToIso ((F ⋙ G).mapHasRightDual_rightDual Xᘁ)).symm ≪≫
        mapHasDualDoubleDualCommIso (F ⋙ G) X ≪≫
        eqToIso (TauCeti.doubleRightDualFunctor_obj (G.obj (F.obj X))) =
      G.mapIso ((eqToIso (F.mapHasRightDual_rightDual Xᘁ)).symm ≪≫
          mapHasDualDoubleDualCommIso F X ≪≫
          eqToIso (TauCeti.doubleRightDualFunctor_obj (F.obj X))) ≪≫
        ((eqToIso (G.mapHasRightDual_rightDual (F.obj X)ᘁ)).symm ≪≫
          mapHasDualDoubleDualCommIso G (F.obj X) ≪≫
          eqToIso (TauCeti.doubleRightDualFunctor_obj (G.obj (F.obj X)))) := by
  rw [eqToIso_symm_trans_mapHasDualDoubleDualCommIso,
    eqToIso_symm_trans_mapHasDualDoubleDualCommIso,
    eqToIso_symm_trans_mapHasDualDoubleDualCommIso]
  exact Functor.mapDoubleRightDualIso_comp G X

end DoubleRightDualComm

section DoubleLeftDualComm

variable [LeftRigidCategory C] [LeftRigidCategory D]

/-- Double-left-dual comparison `F.obj (ᘁ(ᘁX)) ≅ ᘁ(ᘁ(F.obj X))`. -/
noncomputable def mapDoubleLeftDualIso (X : C) : F.obj (ᘁ(ᘁX)) ≅ ᘁ(ᘁ(F.obj X)) where
  hom := (F.mapLeftDualIso (ᘁX)).hom ≫ (ᘁ((F.mapLeftDualIso X).inv))
  inv := (ᘁ((F.mapLeftDualIso X).hom)) ≫ (F.mapLeftDualIso (ᘁX)).inv
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc (ᘁ((F.mapLeftDualIso X).inv)),
      ← comp_leftAdjointMate, Iso.hom_inv_id, leftAdjointMate_id, Category.id_comp, Iso.hom_inv_id]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (F.mapLeftDualIso (ᘁX)).inv, Iso.inv_hom_id,
      Category.id_comp, ← comp_leftAdjointMate, Iso.inv_hom_id, leftAdjointMate_id]

/-- Forward morphism of `mapDoubleLeftDualIso F X`. -/
@[simp] theorem mapDoubleLeftDualIso_hom (X : C) :
    (mapDoubleLeftDualIso F X).hom =
      (F.mapLeftDualIso (ᘁX)).hom ≫ (ᘁ((F.mapLeftDualIso X).inv)) := (rfl)

/-- Inverse morphism of `mapDoubleLeftDualIso F X`. -/
@[simp] theorem mapDoubleLeftDualIso_inv (X : C) :
    (mapDoubleLeftDualIso F X).inv =
      (ᘁ((F.mapLeftDualIso X).hom)) ≫ (F.mapLeftDualIso (ᘁX)).inv := (rfl)

/-- Naturality of `mapDoubleLeftDualIso` with respect to double left adjoint mates. -/
@[reassoc] theorem mapDoubleLeftDualIso_hom_naturality {X Y : C} (f : X ⟶ Y) :
    F.map (ᘁ(ᘁf)) ≫ (mapDoubleLeftDualIso F Y).hom =
      (mapDoubleLeftDualIso F X).hom ≫ (ᘁ(ᘁ(F.map f))) := by
  rw [mapDoubleLeftDualIso_hom, mapDoubleLeftDualIso_hom, mapLeftDualIso_hom_naturality_assoc,
    Category.assoc, ← comp_leftAdjointMate, ← comp_leftAdjointMate, mapLeftDualIso_inv_naturality]

/-- Naturality of `(mapDoubleLeftDualIso F _).inv`. -/
@[reassoc] theorem mapDoubleLeftDualIso_inv_naturality {X Y : C} (f : X ⟶ Y) :
    (ᘁ(ᘁ(F.map f))) ≫ (mapDoubleLeftDualIso F Y).inv =
      (mapDoubleLeftDualIso F X).inv ≫ F.map (ᘁ(ᘁf)) := by
  rw [Iso.comp_inv_eq, Category.assoc, mapDoubleLeftDualIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- `mapDoubleLeftDualIso` for the identity functor is `Iso.refl`. -/
@[simp] theorem mapDoubleLeftDualIso_id (X : C) :
    mapDoubleLeftDualIso (𝟭 C) X = Iso.refl _ := by
  ext; simp [mapDoubleLeftDualIso_hom]

/-- `mapDoubleLeftDualIso` for a composite functor `F ⋙ G`. -/
@[simp] theorem mapDoubleLeftDualIso_comp {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
    [LeftRigidCategory E] (G : D ⥤ E) [G.Monoidal] (X : C) :
    mapDoubleLeftDualIso (F ⋙ G) X =
      G.mapIso (mapDoubleLeftDualIso F X) ≪≫ mapDoubleLeftDualIso G (F.obj X) := by
  ext
  simp only [mapDoubleLeftDualIso_hom, mapLeftDualIso_comp, Iso.trans_hom, Iso.trans_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, comp_leftAdjointMate, Functor.map_comp,
    Category.assoc]
  rw [mapLeftDualIso_hom_naturality_assoc]

/-- Natural isomorphism `doubleLeftDualFunctor C ⋙ F ≅ F ⋙ doubleLeftDualFunctor D`. -/
noncomputable def mapDoubleLeftDualNatIso :
    doubleLeftDualFunctor C ⋙ F ≅ F ⋙ doubleLeftDualFunctor D :=
  NatIso.ofComponents (mapDoubleLeftDualIso F) fun f ↦ mapDoubleLeftDualIso_hom_naturality F f

/-- Forward component of `mapDoubleLeftDualNatIso F`. -/
@[simp] theorem mapDoubleLeftDualNatIso_hom_app (X : C) :
    (mapDoubleLeftDualNatIso F).hom.app X = (mapDoubleLeftDualIso F X).hom := (rfl)

/-- Inverse component of `mapDoubleLeftDualNatIso F`. -/
@[simp] theorem mapDoubleLeftDualNatIso_inv_app (X : C) :
    (mapDoubleLeftDualNatIso F).inv.app X = (mapDoubleLeftDualIso F X).inv := (rfl)

/-- Commutation isomorphism
`(F.mapHasLeftDual (ᘁX)).leftDual ≅ (doubleLeftDualFunctor D).obj (F.obj X)`. -/
noncomputable def mapHasLeftDualDoubleLeftDualCommIso (X : C) :
    (F.mapHasLeftDual (ᘁX)).leftDual ≅ (doubleLeftDualFunctor D).obj (F.obj X) :=
  eqToIso (F.mapHasLeftDual_leftDual (ᘁX)) ≪≫ mapDoubleLeftDualIso F X ≪≫
    eqToIso (TauCeti.doubleLeftDualFunctor_obj (F.obj X)).symm

/-- Definitional factorization of `mapHasLeftDualDoubleLeftDualCommIso`. -/
theorem mapHasLeftDualDoubleLeftDualCommIso_def (X : C) :
    mapHasLeftDualDoubleLeftDualCommIso F X =
      eqToIso (F.mapHasLeftDual_leftDual (ᘁX)) ≪≫ mapDoubleLeftDualIso F X ≪≫
        eqToIso (TauCeti.doubleLeftDualFunctor_obj (F.obj X)).symm := (rfl)

end DoubleLeftDualComm

end DoubleDualCommutation

/-! ### 6. Concrete Non-Vacuity Witnesses via `FGModuleCat ℚ` -/

section NonVacuity

private noncomputable def shiftEndFin2 :
    FGModuleCat.of ℚ (Fin 2 → ℚ) ⟶ FGModuleCat.of ℚ (Fin 2 → ℚ) :=
  FGModuleCat.ofHom
    { toFun := fun v i ↦ if i = 0 then v 1 else 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private noncomputable def projEndFin2 :
    FGModuleCat.of ℚ (Fin 2 → ℚ) ⟶ FGModuleCat.of ℚ (Fin 2 → ℚ) :=
  FGModuleCat.ofHom
    { toFun := fun v i ↦ if i = 0 then v 0 else 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private theorem shiftEndFin2_ne_projEndFin2 : shiftEndFin2 ≠ projEndFin2 := by
  intro h
  have h0 := congrArg (fun f : FGModuleCat.of ℚ (Fin 2 → ℚ) ⟶ FGModuleCat.of ℚ (Fin 2 → ℚ) ↦
    f.hom.hom (fun i ↦ if i = 1 then 1 else 0) 0) h
  norm_num [shiftEndFin2, projEndFin2] at h0

private theorem shiftEndFin2_noncomm :
    shiftEndFin2 ≫ projEndFin2 ≠ projEndFin2 ≫ shiftEndFin2 := by
  intro h
  have h0 := congrArg (fun f : FGModuleCat.of ℚ (Fin 2 → ℚ) ⟶ FGModuleCat.of ℚ (Fin 2 → ℚ) ↦
    f.hom.hom (fun i ↦ if i = 1 then 1 else 0) 0) h
  norm_num [shiftEndFin2, projEndFin2] at h0

/-- Non-vacuity witness for closed internal-hom rigid dual isomorphisms via `FGModuleCat ℚ`. -/
private theorem nonvacuous_closed_rigid_exactPairing_interop :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : BraidedCategory C)
      (_ : MonoidalClosed C) (_ : RigidCategory C) (V : C),
      (∃ p q : V ⟶ V, p ≫ q ≠ q ≫ p) ∧ Nonempty ((V ⟶[C] V) ≅ (ᘁV) ⊗ V) ∧
      Nonempty ((V ⟶[C] V) ≅ V ⊗ Vᘁ) ∧
      (∃ α β : (V ⟶[C] V) ⟶ (V ⟶[C] V), α ≫ β ≠ β ≫ α) := by
  let C := FGModuleCat.{0} ℚ
  let V := FGModuleCat.of ℚ (Fin 2 → ℚ)
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, V,
    ⟨shiftEndFin2, projEndFin2, shiftEndFin2_noncomm⟩,
    ⟨exactPairingClosedInternalHomIso (ᘁV) V V⟩,
    ⟨braidedExactPairingClosedInternalHomIso V Vᘁ V⟩, ?_⟩
  let e := braidedHasRightDualClosedInternalHomIso V V
  let α : (V ⟶[C] V) ⟶ (V ⟶[C] V) := e.hom ≫ (shiftEndFin2 ▷ Vᘁ) ≫ e.inv
  let β : (V ⟶[C] V) ⟶ (V ⟶[C] V) := e.hom ≫ (projEndFin2 ▷ Vᘁ) ≫ e.inv
  refine ⟨α, β, fun h ↦ ?_⟩
  have hc := congrArg (fun k ↦ e.inv ≫ k ≫ e.hom) h
  have simpMul : ∀ f g : V ⟶ V,
      e.inv ≫ ((e.hom ≫ f ▷ Vᘁ ≫ e.inv) ≫ (e.hom ≫ g ▷ Vᘁ ≫ e.inv)) ≫ e.hom =
        (f ≫ g) ▷ Vᘁ := fun f g ↦ by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
      MonoidalCategory.comp_whiskerRight]
  have h1 : (shiftEndFin2 ≫ projEndFin2) ▷ Vᘁ = (projEndFin2 ≫ shiftEndFin2) ▷ Vᘁ :=
    (simpMul shiftEndFin2 projEndFin2).symm.trans (hc.trans (simpMul projEndFin2 shiftEndFin2))
  have hl : ∀ u : V ⟶ V,
      (λ_ V).inv ≫ (η_ V Vᘁ ≫ u ▷ Vᘁ) ▷ V ≫ (α_ V Vᘁ V).hom ≫ V ◁ ε_ V Vᘁ ≫
        (ρ_ V).hom = u := fun u ↦ by
    rw [MonoidalCategory.comp_whiskerRight_assoc, MonoidalCategory.associator_naturality_left_assoc,
      ← MonoidalCategory.whisker_exchange_assoc, ExactPairing.evaluation_coevaluation_assoc,
      ← Category.assoc (λ_ V).inv, Iso.inv_hom_id, Category.id_comp, rightUnitor_naturality,
      Iso.inv_hom_id_assoc]
  have h' := congrArg (fun k : V ⊗ Vᘁ ⟶ V ⊗ Vᘁ ↦
    (λ_ V).inv ≫ (η_ V Vᘁ ≫ k) ▷ V ≫ (α_ V Vᘁ V).hom ≫ V ◁ ε_ V Vᘁ ≫ (ρ_ V).hom) h1
  exact shiftEndFin2_noncomm ((hl _).symm.trans (h'.trans (hl _)))

/-- Non-vacuity witness for `doubleRightDualEquivalence` and `rightDualEquivalenceDualOneIso`.
-/
private theorem nonvacuous_doubleRightDualEquivalence_and_dualOne :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : BraidedCategory C)
      (_ : RigidCategory C) (V : C),
      (∃ p q : V ⟶ V, p ≫ q ≠ q ≫ p ∧
        ((doubleRightDualEquivalence C).functor.map p) ≫
            ((doubleRightDualEquivalence C).functor.map q) ≠
          ((doubleRightDualEquivalence C).functor.map q) ≫
            ((doubleRightDualEquivalence C).functor.map p)) ∧
      IsIso (rightDualEquivalenceDualOneIso C).hom ∧
      (∃ a : 𝟙_ C ⟶ 𝟙_ C, a ≫ a = 𝟙 (𝟙_ C) ∧ a ≠ 𝟙 (𝟙_ C) ∧
        (rightDualEquivalenceDualOneIso C).hom ≠
          a ≫ (rightDualEquivalenceDualOneIso C).hom) ∧
      ((rightDualEquivalenceDualOneIso C).hom ▷ 𝟙_ C ≫
        @ExactPairing.evaluation C _ _ (𝟙_ C) _ (RightRigidCategory.rightDual (𝟙_ C)).exact =
          (λ_ (𝟙_ C)).hom) := by
  let C := FGModuleCat.{0} ℚ
  let V := FGModuleCat.of ℚ (Fin 2 → ℚ)
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, V, ?_, inferInstance,
    ?_, rightDualEquivalenceDualOneIso_comp_evaluation C⟩
  · refine ⟨shiftEndFin2, projEndFin2, shiftEndFin2_noncomm, fun h ↦ ?_⟩
    have hinj := ((doubleRightDualEquivalence C).functor).map_injective (X := V) (Y := V)
    rw [← Functor.map_comp, ← Functor.map_comp] at h
    exact shiftEndFin2_noncomm (hinj h)
  · let a : 𝟙_ C ⟶ 𝟙_ C := -𝟙 (𝟙_ C)
    let id1 : 𝟙_ C ⟶ 𝟙_ C := 𝟙 (𝟙_ C)
    have hne : a ≠ id1 := fun h ↦ by
      have h0 := congrArg (fun f : 𝟙_ C ⟶ 𝟙_ C ↦ f.hom.hom (1 : ℚ))
        ((neg_add_cancel id1).symm.trans (congrArg (· + id1) h))
      rw [FGModuleCat.hom_hom_add, FGModuleCat.hom_hom_id] at h0
      change (0 : ℚ) = (1 : ℚ) + 1 at h0; norm_num at h0
    refine ⟨a, by simp [a], hne, fun h ↦ hne ?_⟩
    have h1 := congrArg (fun f : 𝟙_ C ⟶ ((rightDualEquivalence C).functor.obj (𝟙_ C)).unmop.unop ↦
      f ≫ (rightDualEquivalenceDualOneIso C).inv) h
    simp only [Iso.hom_inv_id, Category.assoc] at h1
    exact h1.symm

/-- Non-vacuity witness for `exactPairingTensorRightAdjunction` round-trip, double dual, and
pivotal structures on `FGModuleCat ℚ`. -/
private theorem nonvacuous_exactPairingTensorRightAdjunction_roundtrip_and_doubleDual :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : SymmetricCategory C)
      (_ : MonoidalClosed C) (_ : RigidCategory C) (V : C),
      (exactPairingOfTensorRightAdjunction (exactPairingTensorRightAdjunction V Vᘁ)
        (exactPairingTensorRightAdjunction_unit_compat V Vᘁ)
        (exactPairingTensorRightAdjunction_counit_compat V Vᘁ) = HasRightDual.exact) ∧
      (∃ f g : 𝟙_ C ⊗ V ⟶ V, f ≠ g ∧
        (exactPairingTensorRightAdjunction V Vᘁ).homEquiv (𝟙_ C) V f ≠
          (exactPairingTensorRightAdjunction V Vᘁ).homEquiv (𝟙_ C) V g ∧
        ((exactPairingTensorRightAdjunction V Vᘁ).homEquiv (𝟙_ C) V).symm
          ((exactPairingTensorRightAdjunction V Vᘁ).homEquiv (𝟙_ C) V f) = f) ∧
      Nonempty ((doubleRightDualFunctor C).obj V ≅
        ((𝟭 C).mapHasRightDual Vᘁ).rightDual) := by
  let C := FGModuleCat.{0} ℚ
  let V := FGModuleCat.of ℚ (Fin 2 → ℚ)
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, V,
    exactPairingOfTensorRightAdjunction_exactPairingTensorRightAdjunction V Vᘁ
      HasRightDual.exact, ?_, ⟨(mapHasDualDoubleDualCommIso (𝟭 C) V).symm⟩⟩
  refine ⟨(λ_ V).hom ≫ shiftEndFin2, (λ_ V).hom ≫ projEndFin2,
    fun h ↦ shiftEndFin2_ne_projEndFin2 ((cancel_epi (λ_ V).hom).mp h), fun h ↦ ?_,
    Equiv.symm_apply_apply ((exactPairingTensorRightAdjunction V Vᘁ).homEquiv (𝟙_ C) V) _⟩
  have h' := congrArg (fun k ↦
    ((exactPairingTensorRightAdjunction V Vᘁ).homEquiv (𝟙_ C) V).symm k) h
  simp only [Equiv.symm_apply_apply] at h'
  exact shiftEndFin2_ne_projEndFin2 ((cancel_epi (λ_ V).hom).mp h')

end NonVacuity

end PaperLib.CategoryTheory.Closed.Rigid
