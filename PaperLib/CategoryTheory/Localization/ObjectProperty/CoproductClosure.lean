module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import PaperLib.CategoryTheory.Localization.ObjectProperty.WeakTorsionPair
public import PaperLib.CategoryTheory.Localization.ObjectProperty.Approximation
public import PaperLib.CategoryTheory.Exact.WeakIdempotent
public import PaperLib.RepresentationTheory.Tilting.TorsionPair.Generated

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Data.ZMod.Basic

/-!
# Retract-Closed Coproduct Closure of Object Properties

This module develops the theory of the retract-closed `Type w`-coproduct closure
`coproductClosure.{w} D` of an object property `D : ObjectProperty C` (often written
$\mathrm{Add}_w(\mathcal{D})$ or $\mathrm{Add}(\mathcal{D})$): objects isomorphic to a retract
(and, in weakly idempotent complete additive categories, a direct summand) of a `Type w`-indexed
coproduct of objects in `D`.

## Main declarations

- `PaperLib.CategoryTheory.ObjectProperty.coproductClosure`, `coproductClosure_def`,
  `coproductClosure_iff`, `le_coproductClosure`, `coproductClosure_mono`,
  `coproduct_mem_coproductClosure`, `instIsStableUnderRetractsCoproductClosure`,
  `instContainsZeroCoproductClosure`, `coproductClosure_singleton_iff`,
  `coproductClosure_singleton_iff_hasCoproduct`: definition and basic closure properties.
- `PaperLib.CategoryTheory.ObjectProperty.isClosedUnderColimitsOfShape_discrete_coproductClosure`,
  `coproductClosure_le_iff`, `coproductClosure_idem`, `coproductClosure_eq_self`,
  `coproductClosure_eq_retractClosure_colimitsClosure`: closure under `Type w`-coproducts and
  universal property comparing with `colimitsClosure` and `retractClosure`.
- `PaperLib.CategoryTheory.ObjectProperty.coproductClosure_iff_exists_biprod_iso`,
  `coproductClosure_singleton_iff_exists_biprod_iso`: direct summand complement
  characterization in weakly idempotent complete preadditive categories.
- `PaperLib.CategoryTheory.ObjectProperty.rightOrthogonal_coproductClosure`,
  `addClosure_le_coproductClosure`, `coproductClosure_le_of_ulift`: invariance of right
  Hom-orthogonals, inclusion of finite additive closure `addClosure`, and universe lifting.
- `PaperLib.CategoryTheory.ObjectProperty.isRightApproximation_evalSigmaDesc`,
  `isContravariantlyFinite_coproductClosure_singleton`: universal right-approximation property
  of the coproduct evaluation morphism `evalSigmaDesc Q M` and contravariant finiteness of
  `coproductClosure.{v} (singleton Q)`.
- `PaperLib.CategoryTheory.ObjectProperty.exists_nontrivial_coproductClosure`: strict separation
  witness `D < addClosure D < coproductClosure.{0} D < ⊤` in `ModuleCat.{0} ℤ`.
-/

public section

namespace PaperLib.CategoryTheory.ObjectProperty

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.ObjectProperty
open scoped ZeroObject

universe w w' v u

section CoproductClosure

variable {C : Type u} [Category.{v} C]

/-- The retract-closed `Type w`-coproduct closure `coproductClosure.{w} D` of an object property
`D : ObjectProperty C`, consisting of all retracts of `Type w`-indexed coproducts of objects
satisfying `D`. -/
@[expose]
def coproductClosure.{w₁, v₁, u₁} {C : Type u₁} [Category.{v₁} C]
    (D : ObjectProperty C) : ObjectProperty C :=
  fun X ↦ ∃ (I : Type w₁) (f : I → C) (_ : HasCoproduct f),
    (∀ i, D (f i)) ∧ Nonempty (Retract X (∐ f))

/-- Definitional equality unfolding `coproductClosure.{w} D`. -/
lemma coproductClosure_def (D : ObjectProperty C) :
    coproductClosure.{w} D = fun X ↦
      ∃ (I : Type w) (f : I → C) (_ : HasCoproduct f),
        (∀ i, D (f i)) ∧ Nonempty (Retract X (∐ f)) :=
  funext fun _ ↦ propext (Iff.rfl)

/-- Membership characterization for `coproductClosure.{w} D`. -/
@[grind =]
lemma coproductClosure_iff (D : ObjectProperty C) (X : C) :
    coproductClosure.{w} D X ↔
      ∃ (I : Type w) (f : I → C) (_ : HasCoproduct f),
        (∀ i, D (f i)) ∧ Nonempty (Retract X (∐ f)) := Iff.rfl

/-- Every object property `D` is contained in `coproductClosure.{w} D`. -/
theorem le_coproductClosure (D : ObjectProperty C) : D ≤ coproductClosure.{w} D := by
  intro X hX
  refine ⟨PUnit.{w + 1}, fun _ ↦ X, inferInstance, fun _ ↦ hX, ?_⟩
  exact ⟨(coproductUniqueIso (fun _ : PUnit.{w + 1} ↦ X)).symm.retract⟩

/-- `coproductClosure.{w}` is monotone with respect to inclusion of object properties. -/
theorem coproductClosure_mono {D₁ D₂ : ObjectProperty C} (h : D₁ ≤ D₂) :
    coproductClosure.{w} D₁ ≤ coproductClosure.{w} D₂ :=
  fun _ ⟨I, f, _, hf, r⟩ ↦ ⟨I, f, inferInstance, fun i ↦ h _ (hf i), r⟩

/-- Every `Type w`-indexed coproduct of objects satisfying `D` lies in `coproductClosure.{w} D`. -/
theorem coproduct_mem_coproductClosure {D : ObjectProperty C} {I : Type w} (f : I → C)
    [HasCoproduct f] (hf : ∀ i, D (f i)) : coproductClosure.{w} D (∐ f) :=
  ⟨I, f, inferInstance, hf, ⟨Retract.refl _⟩⟩

/-- `coproductClosure.{w} D` is stable under retracts (and hence under isomorphisms). -/
instance instIsStableUnderRetractsCoproductClosure (D : ObjectProperty C) :
    (coproductClosure.{w} D).IsStableUnderRetracts where
  of_retract r := fun ⟨I, f, _, hf, ⟨r'⟩⟩ ↦ ⟨I, f, inferInstance, hf, ⟨r.trans r'⟩⟩

/-- When `C` has a zero object, `coproductClosure.{w} D` contains a zero object (the empty
`PEmpty.{w + 1}`-indexed coproduct). -/
instance instContainsZeroCoproductClosure (D : ObjectProperty C) [HasZeroObject C] :
    (coproductClosure.{w} D).ContainsZero where
  exists_zero := by
    let f : PEmpty.{w + 1} → C := PEmpty.elim
    let c : Cofan f := Cofan.mk (0 : C) fun e ↦ e.elim
    have hc : IsColimit c := Cofan.IsColimit.mk c (fun s ↦ (isZero_zero C).isInitial.to s.pt)
      (fun _ e ↦ e.elim) (fun _ _ _ ↦ (isZero_zero C).eq_of_src _ _)
    have : HasCoproduct f := ⟨⟨⟨c, hc⟩⟩⟩
    have hz : IsZero (∐ f) :=
      (isZero_zero C).of_iso ((colimit.isColimit (Discrete.functor f)).coconePointUniqueUpToIso hc)
    exact ⟨∐ f, hz, PEmpty.{w + 1}, f, inferInstance, fun e ↦ e.elim, ⟨Retract.refl _⟩⟩

/-- Membership characterization of `coproductClosure.{w} (singleton Q)` without global
coproducts. -/
theorem coproductClosure_singleton_iff_hasCoproduct (Q X : C) :
    coproductClosure.{w} (singleton Q) X ↔
      ∃ (I : Type w) (_ : HasCoproduct fun _ : I ↦ Q), Nonempty (Retract X (∐ fun _ : I ↦ Q)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨I, f, hcop, hf, ⟨r⟩⟩
    have hfeq : f = fun _ : I ↦ Q := funext fun i ↦ ((singleton_iff Q (f i)).mp (hf i)).symm
    subst hfeq
    exact ⟨I, hcop, ⟨r⟩⟩
  · rintro ⟨I, hcop, ⟨r⟩⟩
    exact ⟨I, fun _ ↦ Q, hcop, fun _ ↦ (singleton_iff Q Q).mpr rfl, ⟨r⟩⟩

/-- Membership characterization of `coproductClosure.{w} (singleton Q)` when `C` has
`Type w`-coproducts. -/
theorem coproductClosure_singleton_iff (Q X : C) [HasCoproducts.{w} C] :
    coproductClosure.{w} (singleton Q) X ↔
      ∃ (I : Type w), Nonempty (Retract X (∐ fun _ : I ↦ Q)) := by
  rw [coproductClosure_singleton_iff_hasCoproduct]
  exact ⟨fun ⟨I, _, h⟩ ↦ ⟨I, h⟩, fun ⟨I, h⟩ ↦ ⟨I, inferInstance, h⟩⟩

end CoproductClosure

section UniversalProperty

variable {C : Type u} [Category.{v} C]

/-- `coproductClosure.{w} D` is closed under `Type w`-indexed coproducts. -/
instance instIsClosedUnderColimitsOfShapeDiscreteCoproductClosure
    (D : ObjectProperty C) [HasCoproducts.{w} C] (J : Type w) :
    (coproductClosure.{w} D).IsClosedUnderColimitsOfShape (Discrete J) := by
  refine IsClosedUnderColimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  have hmem : ∀ j : J,
      ∃ (I : Type w) (f : I → C) (_ : HasCoproduct f),
        (∀ i, D (f i)) ∧ Nonempty (Retract (F.obj ⟨j⟩) (∐ f)) :=
    fun j ↦ (coproductClosure_iff D (F.obj ⟨j⟩)).mp (hF ⟨j⟩)
  choose I f hcop hf hr using hmem
  let g : (Σ j : J, I j) → C := fun p ↦ f p.1 p.2
  have hcol : colimit F ≅ ∐ (fun j : J ↦ F.obj ⟨j⟩) :=
    HasColimit.isoOfNatIso (Discrete.natIsoFunctor (F := F))
  have hret : Retract (∐ fun j : J ↦ F.obj ⟨j⟩) (∐ fun j : J ↦ ∐ f j) :=
    { i := Limits.Sigma.map fun j ↦ (hr j).some.i
      r := Limits.Sigma.map fun j ↦ (hr j).some.r
      retract := Limits.Sigma.hom_ext _ _ fun j ↦ by
        rw [← Category.assoc, Limits.Sigma.ι_map, Category.assoc, Limits.Sigma.ι_map,
          ← Category.assoc, (hr j).some.retract, Category.id_comp, Category.comp_id] }
  have hsigma : (∐ fun j : J ↦ ∐ f j) ≅ ∐ g := Limits.sigmaSigmaIso I f
  exact ⟨Σ j : J, I j, g, inferInstance, fun p ↦ hf p.1 p.2,
    ⟨hcol.retract.trans (hret.trans hsigma.retract)⟩⟩

/-- Named theorem alias for closure of `coproductClosure.{w} D` under `Type w`-indexed
coproducts. -/
theorem isClosedUnderColimitsOfShape_discrete_coproductClosure
    (D : ObjectProperty C) [HasCoproducts.{w} C] (J : Type w) :
    (coproductClosure.{w} D).IsClosedUnderColimitsOfShape (Discrete J) :=
  inferInstance

/-- Universal property: `coproductClosure.{w} D` is the smallest retract-stable object property
closed under `Type w`-coproducts that contains `D`. -/
theorem coproductClosure_le_iff {D Q : ObjectProperty C} [Q.IsStableUnderRetracts]
    [∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)] :
    coproductClosure.{w} D ≤ Q ↔ D ≤ Q :=
  ⟨(le_coproductClosure D).trans, fun h _ ⟨_, f, _, hf, ⟨r⟩⟩ ↦
    Q.prop_of_retract r (Q.prop_of_isColimit (colimit.isColimit (Discrete.functor f))
      fun j ↦ h _ (hf j.as))⟩

/-- `coproductClosure.{w}` is idempotent. -/
@[simp]
theorem coproductClosure_idem (D : ObjectProperty C) [HasCoproducts.{w} C] :
    coproductClosure.{w} (coproductClosure.{w} D) = coproductClosure.{w} D :=
  le_antisymm (coproductClosure_le_iff.mpr le_rfl) (le_coproductClosure _)

/-- A retract-stable object property closed under `Type w`-coproducts equals its own
`coproductClosure.{w}`. -/
theorem coproductClosure_eq_self (D : ObjectProperty C) [D.IsStableUnderRetracts]
    [∀ J : Type w, D.IsClosedUnderColimitsOfShape (Discrete J)] :
    coproductClosure.{w} D = D :=
  le_antisymm (coproductClosure_le_iff.mpr le_rfl) (le_coproductClosure _)

/-- Identification of `coproductClosure.{w} D` with the retract closure of the closure under
`Discrete J` (`J : Type w`) colimits. -/
theorem coproductClosure_eq_retractClosure_colimitsClosure (D : ObjectProperty C)
    [HasCoproducts.{w} C] :
    coproductClosure.{w} D = (D.colimitsClosure (fun J : Type w ↦ Discrete J)).retractClosure := by
  refine le_antisymm ?_
    ((retractClosure_le_iff _ _).mpr (colimitsClosure_le (le_coproductClosure D)))
  rintro X ⟨I, f, _, hf, ⟨r⟩⟩
  refine ⟨∐ f, ?_, ⟨r⟩⟩
  exact (D.colimitsClosure (fun J : Type w ↦ Discrete J)).prop_colimit
    (Discrete.functor f) fun ⟨i⟩ ↦ D.le_colimitsClosure _ _ (hf i)

end UniversalProperty

section DirectSummand

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  [IsWeaklyIdempotentComplete C]

/-- In a weakly idempotent complete preadditive category with binary biproducts,
`coproductClosure.{w} D K` holds if and only if `K` admits a direct summand complement `J` with
`K ⊞ J ≅ ∐ f` for some `Type w`-indexed family `f` in `D`. -/
theorem coproductClosure_iff_exists_biprod_iso (D : ObjectProperty C) (K : C) :
    coproductClosure.{w} D K ↔
      ∃ (I : Type w) (f : I → C) (_ : HasCoproduct f),
        (∀ i, D (f i)) ∧ ∃ J : C, Nonempty (K ⊞ J ≅ ∐ f) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨I, f, hcop, hf, ⟨r⟩⟩
    have : IsSplitMono r.i := ⟨⟨r.r, r.retract⟩⟩
    obtain ⟨J, q, hq, ⟨sp⟩⟩ := IsWeaklyIdempotentComplete.exists_splitting_of_isSplitMono r.i
    exact ⟨I, f, hcop, hf, J, ⟨sp.isoBinaryBiproduct.symm⟩⟩
  · rintro ⟨I, f, hcop, hf, J, ⟨e⟩⟩
    exact ⟨I, f, hcop, hf, ⟨(BinaryBiproduct.bicone K J).retract_left.trans e.retract⟩⟩

/-- Direct summand complement characterization for `coproductClosure.{w} (singleton Q)` in a
weakly idempotent complete preadditive category with binary biproducts. -/
theorem coproductClosure_singleton_iff_exists_biprod_iso (Q K : C) :
    coproductClosure.{w} (singleton Q) K ↔
      ∃ (I : Type w) (_ : HasCoproduct fun _ : I ↦ Q) (J : C),
        Nonempty (K ⊞ J ≅ ∐ fun _ : I ↦ Q) := by
  rw [coproductClosure_iff_exists_biprod_iso]
  refine ⟨?_, ?_⟩
  · rintro ⟨I, f, hcop, hf, J, ⟨e⟩⟩
    have hfeq : f = fun _ : I ↦ Q := funext fun i ↦ ((singleton_iff Q (f i)).mp (hf i)).symm
    subst hfeq
    exact ⟨I, hcop, J, ⟨e⟩⟩
  · rintro ⟨I, hcop, J, ⟨e⟩⟩
    exact ⟨I, fun _ ↦ Q, hcop, fun _ ↦ (singleton_iff Q Q).mpr rfl, J, ⟨e⟩⟩

end DirectSummand

section OrthogonalAndAddBridge

variable {C : Type u} [Category.{v} C]

/-- Replacing `D` by `coproductClosure.{w} D` does not change `D.rightOrthogonal`. -/
@[simp]
theorem rightOrthogonal_coproductClosure (D : ObjectProperty C) [HasZeroMorphisms C] :
    (coproductClosure.{w} D).rightOrthogonal = D.rightOrthogonal := by
  refine le_antisymm (antitone_rightOrthogonal (le_coproductClosure D)) ?_
  intro Y hY X g ⟨I, f, _, hf, ⟨r⟩⟩
  have hrg : r.r ≫ g = 0 := Limits.Sigma.hom_ext _ _ fun i ↦ by
    rw [comp_zero]; exact hY (Limits.Sigma.ι f i ≫ r.r ≫ g) (hf i)
  rw [← Category.id_comp g, ← r.retract, Category.assoc, hrg, comp_zero]

/-- Finite additive closure `addClosure D` is contained in `coproductClosure.{w} D` for every
universe `w`. -/
theorem addClosure_le_coproductClosure (D : ObjectProperty C) [HasZeroMorphisms C]
    [HasFiniteBiproducts C] :
    addClosure D ≤ coproductClosure.{w} D := by
  rintro X ⟨n, f, hf, ⟨r⟩⟩
  let g : ULift.{w} (Fin n) → C := fun i ↦ f i.down
  have hiso : ⨁ f ≅ ∐ g :=
    biproduct.isoCoproduct f ≪≫
      (Limits.Sigma.reindex (Equiv.ulift : ULift.{w} (Fin n) ≃ Fin n) f).symm
  exact ⟨ULift.{w} (Fin n), g, inferInstance, fun i ↦ hf i.down, ⟨r.trans hiso.retract⟩⟩

/-- Increasing the coproduct index universe along `ULift.{w'}` enlarges `coproductClosure`. -/
theorem coproductClosure_le_of_ulift (D : ObjectProperty C) :
    coproductClosure.{w} D ≤ coproductClosure.{max w w'} D := by
  rintro X ⟨I, f, _, hf, ⟨r⟩⟩
  let g : ULift.{w', w} I → C := f ∘ Equiv.ulift
  have hcop : HasCoproduct g :=
    hasCoproduct_of_equiv_of_iso f g Equiv.ulift fun _ ↦ Iso.refl _
  exact ⟨ULift.{w', w} I, g, hcop, fun i ↦ hf i.down,
    ⟨r.trans (Limits.Sigma.reindex (Equiv.ulift : ULift.{w', w} I ≃ I) f).symm.retract⟩⟩

end OrthogonalAndAddBridge

section RightApproximation

variable {C : Type u} [Category.{v} C]

/-- The evaluation morphism `evalSigmaDesc Q M : (∐ fun _ : (Q ⟶ M) ↦ Q) ⟶ M` is a right
`coproductClosure.{v} (singleton Q)`-approximation of `M`. -/
theorem isRightApproximation_evalSigmaDesc (Q M : C) [HasCoproduct fun _ : (Q ⟶ M) ↦ Q] :
    IsRightApproximation (coproductClosure.{v} (singleton Q)) (evalSigmaDesc Q M) := by
  refine ⟨coproduct_mem_coproductClosure (fun _ : (Q ⟶ M) ↦ Q)
    fun _ ↦ (singleton_iff Q Q).mpr rfl, ?_⟩
  rintro A' ⟨I, f, _, hf, ⟨r⟩⟩ g
  let e (i : I) : f i ≅ Q := eqToIso ((singleton_iff Q (f i)).mp (hf i)).symm
  let descMor : (∐ f) ⟶ ∐ fun _ : (Q ⟶ M) ↦ Q :=
    Limits.Sigma.desc fun i ↦
      (e i).hom ≫ Limits.Sigma.ι (fun _ : (Q ⟶ M) ↦ Q)
        ((e i).inv ≫ Limits.Sigma.ι f i ≫ r.r ≫ g)
  refine ⟨r.i ≫ descMor, ?_⟩
  have hcomp : descMor ≫ evalSigmaDesc Q M = r.r ≫ g := by
    apply Limits.Sigma.hom_ext
    intro i
    rw [← Category.assoc, Limits.Sigma.ι_comp_desc, Category.assoc, ι_evalSigmaDesc,
      Iso.hom_inv_id_assoc]
  rw [Category.assoc, hcomp, ← Category.assoc, r.retract, Category.id_comp]

/-- `coproductClosure.{v} (singleton Q)` is contravariantly finite whenever `C` has
`Type v`-indexed coproducts. -/
instance instIsContravariantlyFiniteCoproductClosureSingleton (Q : C) [HasCoproducts.{v} C] :
    IsContravariantlyFinite (coproductClosure.{v} (singleton Q)) where
  exists_rightApproximation M :=
    ⟨∐ fun _ : (Q ⟶ M) ↦ Q, evalSigmaDesc Q M, isRightApproximation_evalSigmaDesc Q M⟩

/-- Named theorem alias showing `coproductClosure.{v} (singleton Q)` is contravariantly
finite when `C` has `Type v`-indexed coproducts. -/
theorem isContravariantlyFinite_coproductClosure_singleton (Q : C) [HasCoproducts.{v} C] :
    IsContravariantlyFinite (coproductClosure.{v} (singleton Q)) :=
  inferInstance

end RightApproximation

section Witness

private abbrev zMod : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

private noncomputable abbrev freeNatMod : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℕ →₀ ℤ)

private abbrev zMod2Mod : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)

private lemma nontrivial_moduleCat_int : Nontrivial (ModuleCat.{0} ℤ) :=
  ⟨⟨zMod2Mod, zMod, fun h ↦ by
    have : Finite ℤ := Eq.mp (congrArg (fun M : ModuleCat.{0} ℤ ↦ Finite M) h)
      (inferInstance : Finite (ZMod 2))
    exact not_finite ℤ⟩⟩

private lemma freeNatMod_mem_coproductClosure :
    coproductClosure.{0} (singleton zMod) freeNatMod := by
  rw [coproductClosure_singleton_iff]
  let e : freeNatMod ≅ ∐ fun _ : ℕ ↦ zMod :=
    IsColimit.coconePointUniqueUpToIso (ModuleCat.finsuppCoconeIsColimit ℤ ℤ ℕ)
      (colimit.isColimit _)
  exact ⟨ℕ, ⟨e.retract⟩⟩

private lemma not_zMod2Mod_mem_coproductClosure :
    ¬ coproductClosure.{0} (singleton zMod) zMod2Mod := by
  rw [coproductClosure_singleton_iff]
  rintro ⟨I, ⟨r⟩⟩
  let e : (∐ fun _ : I ↦ zMod) ≅ ModuleCat.of ℤ (I →₀ ℤ) :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
      (ModuleCat.finsuppCoconeIsColimit ℤ ℤ I)
  let y : I →₀ ℤ := e.hom.hom (r.i.hom (1 : ZMod 2))
  have h2y : (2 : ℕ) • y = 0 := by
    have h2 : (2 : ℕ) • (1 : ZMod 2) = 0 := by decide
    have h1 := congrArg (fun z : ZMod 2 ↦ e.hom.hom (r.i.hom z)) h2
    simpa only [map_nsmul, map_zero] using h1
  have hy0 : y = 0 := Finsupp.ext fun i ↦ by
    have hi := congrFun (congrArg (fun g : I →₀ ℤ ↦ (g : I → ℤ)) h2y) i
    simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, Finsupp.coe_zero,
      Pi.zero_apply, Nat.cast_ofNat, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hi
    exact hi
  have hx0 : r.i.hom (1 : ZMod 2) = 0 := by
    have h := congrArg e.inv.hom hy0
    have hcomp := congrArg (fun φ : (∐ fun _ : I ↦ zMod) ⟶ ∐ fun _ : I ↦ zMod ↦
      φ.hom (r.i.hom (1 : ZMod 2))) e.hom_inv_id
    simpa only [y, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply, map_zero] using hcomp.symm.trans h
  have h10 : (1 : ZMod 2) = 0 := by
    have h := congrArg r.r.hom hx0
    have hret := congrArg (fun φ : zMod2Mod ⟶ zMod2Mod ↦ φ.hom (1 : ZMod 2)) r.retract
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply, map_zero] using hret.symm.trans h
  exact (by decide : (1 : ZMod 2) ≠ 0) h10

private lemma not_freeNatMod_mem_addClosure :
    ¬ addClosure (singleton zMod) freeNatMod := by
  rintro ⟨n, f, hf, ⟨r⟩⟩
  have hfeq : f = fun _ : Fin n ↦ zMod :=
    funext fun i ↦ ((singleton_iff zMod (f i)).mp (hf i)).symm
  subst hfeq
  let e : (⨁ fun _ : Fin n ↦ zMod) ≅ ModuleCat.of ℤ (Fin n → ℤ) :=
    ModuleCat.biproductIsoPi fun _ : Fin n ↦ zMod
  let φ : ModuleCat.of ℤ (Fin n → ℤ) ⟶ freeNatMod := e.inv ≫ r.r
  let ψ : freeNatMod ⟶ ModuleCat.of ℤ (Fin n → ℤ) := r.i ≫ e.hom
  have hψφ : ψ ≫ φ = 𝟙 freeNatMod := by
    dsimp [ψ, φ]
    rw [Category.assoc, Iso.hom_inv_id_assoc, r.retract]
  let S : Finset ℕ := Finset.univ.biUnion fun i : Fin n ↦ (φ.hom (Pi.single i 1)).support
  let m : ℕ := S.sup id + 1
  have hmS : m ∉ S := fun hm ↦ by
    have hle : m ≤ S.sup id := Finset.le_sup (f := id) hm
    omega
  have hm_single : ∀ i : Fin n, (φ.hom (Pi.single i 1)) m = 0 := fun i ↦ by
    by_contra hne
    exact hmS (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr hne⟩)
  let v : ℕ →₀ ℤ := Finsupp.single m 1
  let w : Fin n → ℤ := ψ.hom v
  have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : ℤ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hv_eq : v = ∑ i : Fin n, w i • φ.hom (Pi.single i 1) := by
    have h1 : φ.hom w = v := by
      have h := congrArg (fun g : freeNatMod ⟶ freeNatMod ↦ g.hom v) hψφ
      dsimp only [w]
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
        LinearMap.id_apply] using h
    rw [← h1]
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact LinearMap.map_smul φ.hom (w i) (Pi.single i (1 : ℤ))
  have heval := congrArg (fun g : ℕ →₀ ℤ ↦ g m) hv_eq
  have hzero : ∀ s : Finset (Fin n), (∑ i ∈ s, w i • φ.hom (Pi.single i 1)) m = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.smul_apply, hm_single a, smul_zero,
        zero_add, ih]
  rw [hzero Finset.univ] at heval
  simp [v] at heval

private lemma not_zero_mem_singleton_zMod : ¬ singleton zMod (0 : ModuleCat.{0} ℤ) := by
  rw [singleton_iff]
  intro h
  have hz : IsZero zMod := (isZero_zero (ModuleCat.{0} ℤ)).of_iso (eqToIso h)
  have h10 : (1 : ℤ) = 0 :=
    congrArg (fun f : zMod ⟶ zMod ↦ f.hom (1 : ℤ)) (hz.eq_of_src (𝟙 zMod) 0)
  exact one_ne_zero h10

/-- Strict four-tier separation witness in `ModuleCat.{0} ℤ`: for `D = singleton ℤ`,
`D < addClosure D < coproductClosure.{0} D < ⊤`, with
`ℕ →₀ ℤ ∈ coproductClosure.{0} D \ addClosure D` and `ZMod 2 ∉ coproductClosure.{0} D`. -/
theorem exists_nontrivial_coproductClosure :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Abelian C) (_ : HasFiniteBiproducts C)
      (_ : HasCoproducts.{0} C) (_ : Nontrivial C) (D : ObjectProperty C) (X Y : C),
      D < addClosure D ∧ addClosure D < coproductClosure.{0} D ∧ coproductClosure.{0} D < ⊤ ∧
      coproductClosure.{0} D X ∧ ¬ addClosure D X ∧ ¬ coproductClosure.{0} D Y := by
  let D : ObjectProperty (ModuleCat.{0} ℤ) := singleton zMod
  have h0_add : addClosure D (0 : ModuleCat.{0} ℤ) := (addClosure D).prop_zero
  have hD_lt_add : D < addClosure D :=
    lt_of_le_of_ne (le_addClosure D) fun h ↦ by
      have h0 : D (0 : ModuleCat.{0} ℤ) := h.symm ▸ h0_add
      exact not_zero_mem_singleton_zMod h0
  have hadd_lt_cop : addClosure D < coproductClosure.{0} D :=
    lt_of_le_of_ne (addClosure_le_coproductClosure D) fun h ↦
      not_freeNatMod_mem_addClosure (h ▸ freeNatMod_mem_coproductClosure)
  have hcop_lt_top : coproductClosure.{0} D < ⊤ :=
    lt_of_le_of_ne le_top fun h ↦ not_zMod2Mod_mem_coproductClosure (h.symm ▸ trivial)
  exact ⟨ModuleCat.{0} ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    nontrivial_moduleCat_int, D, freeNatMod, zMod2Mod, hD_lt_add, hadd_lt_cop, hcop_lt_top,
    freeNatMod_mem_coproductClosure, not_freeNatMod_mem_addClosure,
    not_zMod2Mod_mem_coproductClosure⟩

end Witness

end PaperLib.CategoryTheory.ObjectProperty
