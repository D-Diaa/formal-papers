module

public import PaperLib.CategoryTheory.Monoidal.ConnectedAlgebra
public import PaperLib.CategoryTheory.Monoidal.InternalEnd
public import PaperLib.CategoryTheory.Monoidal.ModuleCategory
public import PaperLib.CategoryTheory.Monoidal.SeparableAlgebra
public import PaperLib.RepresentationTheory.FDRep.Semisimple
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Semisimple
import TauCeti.CategoryTheory.Monoidal.Action.Colimits
import TauCeti.CategoryTheory.Monoidal.Mod.Colimits
import TauCeti.CategoryTheory.Monoidal.Mod.Comap
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Semisimple.Basic
import TauCeti.CategoryTheory.Semisimple.Biproduct
import TauCeti.CategoryTheory.Simple.Endomorphism

/-!
# Indecomposable Module Categories and Ostrik's Reconstruction Theorem

This module develops indecomposability criteria for semisimple module categories over fusion
categories and proves **Ostrik's Reconstruction Theorem** unconditionally in arbitrary
characteristic on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Indecomposable right module categories (`IsIndecomposableRightModuleCategory`)**:
   equivalence with simple-object connectedness (`isIndecomposableRightModuleCategory_iff_simples`),
   equivalence invariance (`IsIndecomposableRightModuleCategory.iff_of_equivalence`), and the
   orthogonal module decomposition characterization
   (`isIndecomposableRightModuleCategory_iff_not_hasOrthogonalRightModuleDecomp`).
2. **Unconditional Ostrik reconstruction**:
   explicit left-dual inverse `ostrikFreeComparisonAppInv` to `ostrikFreeComparisonApp`, the free
   comparison natural isomorphism `ostrikFreeComparisonNatIso`, split-epimorphism and faithfulness
   properties of the counit and internal Hom, finite-colimit preservation for finite semisimple
   abelian module categories, fullness (`ostrikComparison_full`), faithfulness
   (`ostrikComparison_faithful`), essential surjectivity (`ostrikComparison_essSurj`), and the
   bundled equivalence `ostrikEquiv : M ≌ Mod C (internalEndMon adj).X`.
3. **Connectedness, conditional separability, and witnesses**:
   `isConnectedMonObj_internalEndMon_iff`, `isConnectedMonObj_internalEndMon_iff_simple`,
   `isSeparableMonObj_internalEndMon_of_isSplitEpi`,
   `isSeparableMonObj_internalEndMon_of_isFiniteSemisimple_bimod`, canonical indecomposability
   instances (`instIsIndecomposableRightModuleCategoryFGModuleCat`,
   `instIsIndecomposableRightModuleCategoryFDRep`), and non-degenerate witnesses on both the
   self-action of `FGModuleCat.{0} ℚ` and the multi-simple category
   `FDRep.{0, 0} ℚ (Multiplicative (ZMod 2))`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `CategoryTheory.MonoidalCategory.MonoidalRightAction.IsIndecomposableRightModuleCategory`
* `CategoryTheory.MonoidalCategory.MonoidalRightAction.HasOrthogonalRightModuleDecomp`
* `CategoryTheory.MonoidalCategory.MonoidalRightAction.ostrikFreeComparisonNatIso`
* `CategoryTheory.MonoidalCategory.MonoidalRightAction.isEquivalence_ostrikComparison`
* `CategoryTheory.MonoidalCategory.MonoidalRightAction.ostrikEquiv`
* `CategoryTheory.MonoidalCategory.MonoidalRightAction.isConnectedMonObj_internalEndMon_iff`
* `CategoryTheory.MonoidalCategory.MonoidalRightAction.`
  `isSeparableMonObj_internalEndMon_of_isFiniteSemisimple_bimod`
* `CategoryTheory.MonoidalCategory.MonoidalRightAction.ostrikEquivFgModuleCatRat`
* `CategoryTheory.MonoidalCategory.MonoidalRightAction.ostrikEquivFdRepRatZModTwo`
-/

public section
noncomputable section

universe w w' v v₁ v₂ u u₁ u₂

namespace CategoryTheory.MonoidalCategory.MonoidalRightAction

open CategoryTheory MonoidalCategory Limits
open PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction
open PaperLib.CategoryTheory (IsConnectedMonObj isConnectedMonObj_iff_finrank_eq_one)
open scoped MonObj ModObj MonoidalRightAction ZeroObject
open scoped PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction PaperLib.CategoryTheory.Mod

/-! ### 1. Indecomposable Semisimple Module Categories and Ostrik Reconstruction -/

section Indecomposability

/-- A preadditive right `C`-module category `M` is *indecomposable* if it contains a nonzero
object and for every pair of nonzero objects `x, y : M` there exist `X : C` and a nonzero
morphism `x ⊙ᵣ X ⟶ y`. -/
class IsIndecomposableRightModuleCategory (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [MonoidalRightAction C M] : Prop where
  /-- There exists at least one nonzero object in `M`. -/
  exists_not_isZero : ∃ m : M, ¬ IsZero m
  /-- Every pair of nonzero objects is connected by a nonzero morphism `x ⊙ᵣ X ⟶ y`. -/
  exists_hom_ne_zero :
    ∀ x y : M, ¬ IsZero x → ¬ IsZero y → ∃ (X : C) (f : x ⊙ᵣ X ⟶ y), f ≠ 0

/-- Characterization of `IsIndecomposableRightModuleCategory C M`. -/
@[simp, grind =]
theorem isIndecomposableRightModuleCategory_iff (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M]
    [MonoidalRightAction C M] :
    IsIndecomposableRightModuleCategory C M ↔
      (∃ m : M, ¬ IsZero m) ∧
        ∀ x y : M, ¬ IsZero x → ¬ IsZero y → ∃ (X : C) (f : x ⊙ᵣ X ⟶ y), f ≠ 0 :=
  ⟨fun h ↦ ⟨h.exists_not_isZero, h.exists_hom_ne_zero⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Propositional equality characterizing `IsIndecomposableRightModuleCategory C M`. -/
theorem isIndecomposableRightModuleCategory_def (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M]
    [MonoidalRightAction C M] :
    IsIndecomposableRightModuleCategory C M =
      ((∃ m : M, ¬ IsZero m) ∧
        ∀ x y : M, ¬ IsZero x → ¬ IsZero y → ∃ (X : C) (f : x ⊙ᵣ X ⟶ y), f ≠ 0) :=
  propext (isIndecomposableRightModuleCategory_iff C M)

/-- An indecomposable right `C`-module category is inhabited by a nonzero object. -/
theorem IsIndecomposableRightModuleCategory.not_isZero_of_exists (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M]
    [MonoidalRightAction C M] [h : IsIndecomposableRightModuleCategory C M] :
    ∃ m : M, ¬ IsZero m :=
  h.exists_not_isZero

/-- Indecomposability of right `C`-module categories is invariant under additive right-linear
equivalences `e : M ≌ M'`. -/
theorem IsIndecomposableRightModuleCategory.iff_of_equivalence {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
    [MonoidalRightAction C M] {M' : Type*} [Category* M'] [Preadditive M']
    [MonoidalRightAction C M'] (e : M ≌ M') [e.functor.Additive] [e.functor.RightLinear C] :
    IsIndecomposableRightModuleCategory C M ↔ IsIndecomposableRightModuleCategory C M' := by
  have nzL {a : M} (ha : ¬ IsZero a) : ¬ IsZero (e.functor.obj a) := fun hZ ↦
    ha <| IsZero.of_iso (e.inverse.map_isZero hZ) (e.unitIso.app a)
  have nzR {b : M'} (hb : ¬ IsZero b) : ¬ IsZero (e.inverse.obj b) := fun hZ ↦
    hb <| IsZero.of_iso (e.functor.map_isZero hZ) (e.counitIso.app b).symm
  refine ⟨fun h ↦ ⟨?_, fun x' y' hx' hy' ↦ ?_⟩, fun h ↦ ⟨?_, fun x y hx hy ↦ ?_⟩⟩
  · obtain ⟨m, hm⟩ := h.exists_not_isZero; exact ⟨e.functor.obj m, nzL hm⟩
  · obtain ⟨X, f, hf⟩ := h.exists_hom_ne_zero _ _ (nzR hx') (nzR hy')
    refine ⟨X, ((e.counitIso.inv.app x') ⊵ᵣ X) ≫ Functor.LaxRightLinear.μᵣ e.functor _ X ≫
      e.functor.map f ≫ e.counitIso.hom.app y', fun hg ↦ hf <| e.functor.map_injective ?_⟩
    have h1 : Functor.LaxRightLinear.μᵣ e.functor (e.inverse.obj x') X ≫ e.functor.map f = 0 := by
      have hc := congrArg
        (fun k ↦ ((e.counitIso.hom.app x') ⊵ᵣ X) ≫ k ≫ e.counitIso.inv.app y') hg
      rw [zero_comp, comp_zero, ← Category.assoc, ← comp_actionHomLeft_assoc,
        Iso.hom_inv_id_app, id_actionHomLeft, Category.id_comp, Category.assoc, Category.assoc,
        Iso.hom_inv_id_app] at hc
      simpa using hc
    have h2 := congrArg (Functor.OplaxRightLinear.δᵣ e.functor (e.inverse.obj x') X ≫ ·) h1
    rw [← Category.assoc, Functor.RightLinear.δᵣ_comp_μᵣ, Category.id_comp, comp_zero] at h2
    exact h2.trans (e.functor.map_zero _ _).symm
  · obtain ⟨m', hm'⟩ := h.exists_not_isZero; exact ⟨e.inverse.obj m', nzR hm'⟩
  · obtain ⟨X, g, hg⟩ := h.exists_hom_ne_zero _ _ (nzL hx) (nzL hy)
    let φ := Functor.OplaxRightLinear.δᵣ e.functor x X ≫ g
    refine ⟨X, e.functor.preimage φ, fun hf ↦ hg ?_⟩
    have hinv := congrArg (Functor.LaxRightLinear.μᵣ e.functor x X ≫ ·)
      (show φ = 0 by rw [← e.functor.map_preimage φ, hf, e.functor.map_zero])
    rwa [← Category.assoc, Functor.RightLinear.μᵣ_comp_δᵣ, Category.id_comp, comp_zero] at hinv

/-- In a finite semisimple abelian right `C`-module category `M`, indecomposability is equivalent
to nonzeroness together with connectedness on all pairs of simple objects. -/
theorem isIndecomposableRightModuleCategory_iff_simples (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Abelian M]
    [TauCeti.IsFiniteSemisimpleCategory M] [MonoidalRightAction C M] :
    IsIndecomposableRightModuleCategory C M ↔
      (∃ m : M, ¬ IsZero m) ∧
        ∀ (S T : M), Simple S → Simple T →
          ∃ X : C, Nonempty (S ⊙ᵣ X ⟶ T) ∧ ∃ f : S ⊙ᵣ X ⟶ T, f ≠ 0 := by
  refine ⟨fun h ↦ ⟨h.exists_not_isZero, fun S T hS hT ↦ ?_⟩, fun ⟨hm, hsimp⟩ ↦ ⟨hm, ?_⟩⟩
  · obtain ⟨X, f, hf⟩ := h.exists_hom_ne_zero S T hS.not_isZero hT.not_isZero
    exact ⟨X, ⟨f⟩, f, hf⟩
  · intro x y hx hy
    obtain ⟨S, hS, ι, hι⟩ := TauCeti.exists_simple_hom_ne_zero hx
    obtain ⟨T, hT, j, hj⟩ := TauCeti.exists_simple_hom_ne_zero hy
    let _ := hS; let _ := hT
    let _ := TauCeti.isSplitMono_of_nonzero_from_simple hι
    let _ := TauCeti.isSplitMono_of_nonzero_from_simple hj
    obtain ⟨X, _, f, hf⟩ := hsimp S T hS hT
    refine ⟨X, (retraction ι ⊵ᵣ X) ≫ f ≫ j, fun h0 ↦ hf ?_⟩
    have hc := congrArg (fun k ↦ (ι ⊵ᵣ X) ≫ k ≫ retraction j) h0
    simp only [Category.assoc, comp_zero, zero_comp] at hc
    rwa [← Category.assoc, ← comp_actionHomLeft, IsSplitMono.id ι, id_actionHomLeft,
      Category.id_comp, IsSplitMono.id j, Category.comp_id] at hc

/-- A right `C`-module category `M` admits an *orthogonal module decomposition* if there exist
two `C`-stable additive isomorphism-closed object properties `P` and `Q` of `M`, each inhabited
by a nonzero object, mutually hom-orthogonal, such that every object of `M` splits as `x ⊞ y` with
`P x` and `Q y`. -/
def HasOrthogonalRightModuleDecomp (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (M : Type u₂) [Category.{v₂} M] [Abelian M] [MonoidalRightAction C M] : Prop :=
  ∃ P Q : ObjectProperty M,
    P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧ P 0 ∧ Q 0 ∧
    (∀ x y : M, P x → P y → P (x ⊞ y)) ∧ (∀ x y : M, Q x → Q y → Q (x ⊞ y)) ∧
    (∀ (x : M) (X : C), P x → P (x ⊙ᵣ X)) ∧ (∀ (y : M) (X : C), Q y → Q (y ⊙ᵣ X)) ∧
    (∃ x : M, P x ∧ ¬ IsZero x) ∧ (∃ y : M, Q y ∧ ¬ IsZero y) ∧
    (∀ x y : M, P x → Q y → (∀ f : x ⟶ y, f = 0) ∧ (∀ g : y ⟶ x, g = 0)) ∧
    (∀ m : M, ∃ x y : M, P x ∧ Q y ∧ Nonempty (m ≅ x ⊞ y))

private lemma rightAction_coevaluation_evaluation_id {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction C M]
    (y : M) {Y X : C} [ExactPairing Y X] :
    (ρᵣ (y ⊙ᵣ X)).inv ≫ (y ⊙ᵣ X) ⊴ᵣ η_ Y X ≫ (αᵣ (y ⊙ᵣ X) Y X).hom ≫
        ((αᵣ y X Y).inv ⊵ᵣ X) ≫ ((y ⊴ᵣ ε_ Y X) ⊵ᵣ X) ≫ ((ρᵣ y).hom ⊵ᵣ X) = 𝟙 (y ⊙ᵣ X) := by
  have h2 : (αᵣ y X (Y ⊗ X)).hom ≫ (αᵣ (y ⊙ᵣ X) Y X).hom ≫ ((αᵣ y X Y).inv ⊵ᵣ X) =
      y ⊴ᵣ (α_ X Y X).inv ≫ (αᵣ y (X ⊗ Y) X).hom := by
    rw [← cancel_epi (y ⊴ᵣ (α_ X Y X).hom), actionHom_associator_assoc, ← comp_actionHomLeft,
      Iso.hom_inv_id, id_actionHomLeft, Category.comp_id, ← Category.assoc (y ⊴ᵣ _),
      ← actionHomRight_comp, Iso.hom_inv_id, actionHomRight_id, Category.id_comp]
  have h3 : (αᵣ y (X ⊗ Y) X).hom ≫ ((y ⊴ᵣ ε_ Y X) ⊵ᵣ X) =
      y ⊴ᵣ (ε_ Y X ▷ X) ≫ (αᵣ y (𝟙_ C) X).hom := by
    simp only [actionHomRight_whiskerRight, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h0 : (ρᵣ (y ⊙ᵣ X)).inv ≫ (αᵣ y X (𝟙_ C)).inv = y ⊴ᵣ (ρ_ X).inv := by
    rw [← cancel_mono ((αᵣ y X (𝟙_ C)).hom ≫ (ρᵣ (y ⊙ᵣ X)).hom), Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, ← actionHom_rightUnitor, ← actionHomRight_comp,
      Iso.inv_hom_id, actionHomRight_id]
  simp only [← Category.assoc] at h0 ⊢
  rw [action_actionHomRight y X (η_ Y X)]; simp only [Category.assoc]
  rw [reassoc_of% h0, reassoc_of% h2, reassoc_of% h3, ← actionHom_leftUnitor X y,
    ← actionHomRight_comp, ← actionHomRight_comp, ← actionHomRight_comp, ← actionHomRight_comp,
    ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    actionHomRight_id]

private lemma hom_eq_zero_of_leftDual_mate_eq_zero {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction C M]
    [Preadditive M] {x y : M} {Y X : C} [ExactPairing Y X] [(actionRight M X).Additive]
    (f : x ⟶ y ⊙ᵣ X) (h : ((f ⊵ᵣ Y) ≫ (αᵣ y X Y).inv ≫ (y ⊴ᵣ ε_ Y X) ≫ (ρᵣ y).hom) = 0) :
    f = 0 := by
  have hnat : (αᵣ x Y X).hom ≫ ((f ⊵ᵣ Y) ⊵ᵣ X) = (f ⊵ᵣ (Y ⊗ X)) ≫ (αᵣ (y ⊙ᵣ X) Y X).hom := by
    simp [actionHomLeft_tensor]
  have hL : (ρᵣ x).inv ≫ x ⊴ᵣ η_ Y X ≫ (αᵣ x Y X).hom ≫
      (((f ⊵ᵣ Y) ≫ (αᵣ y X Y).inv ≫ (y ⊴ᵣ ε_ Y X) ≫ (ρᵣ y).hom) ⊵ᵣ X) = f := by
    simp only [comp_actionHomLeft]
    rw [reassoc_of% hnat, action_exchange_assoc, reassoc_of% (actionUnitIso_inv_naturality f),
      rightAction_coevaluation_evaluation_id y, Category.comp_id]
  rw [← hL, show (((f ⊵ᵣ Y) ≫ (αᵣ y X Y).inv ≫ (y ⊴ᵣ ε_ Y X) ≫ (ρᵣ y).hom) ⊵ᵣ X) = 0 by
    rw [h]; exact (actionRight M X).map_zero _ _, comp_zero, comp_zero, comp_zero]

private lemma biproduct_closed {M : Type u₂} [Category.{v₂} M] [Abelian M]
    (R : ObjectProperty M) (hRiso : R.IsClosedUnderIsomorphisms) (hR0 : R 0)
    (hRb : ∀ x y, R x → R y → R (x ⊞ y))
    {ι : Type} [Finite ι] (f : ι → M) [HasBiproduct f] (hR : ∀ i, R (f i)) : R (⨁ f) := by
  classical
  let _ := Fintype.ofFinite ι; let _ := HasFiniteBiproducts.of_hasFiniteProducts (C := M)
  have aux : ∀ (n : ℕ) (α : Type) [Fintype α], Fintype.card α = n →
      ∀ (g : α → M) [HasBiproduct g], (∀ i, R (g i)) → R (⨁ g) := fun n ↦ by
    induction n with
    | zero =>
      intro α _ hcard g _ _
      have := Fintype.card_eq_zero_iff.mp hcard
      exact hRiso.of_iso ((TauCeti.isZero_biproduct_of_isEmpty g).iso (isZero_zero M)).symm hR0
    | succ n ih =>
      intro α _ hcard g _ hg
      have := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos n) hcard.symm)
      let j := Classical.arbitrary α
      exact hRiso.of_iso (TauCeti.biproductSubtypeNeIso g j).symm (hRb _ _ (hg j)
        (ih {i : α // i ≠ j} (by simp [Fintype.card_subtype_compl, hcard]) _ fun i ↦ hg i.1))
  exact aux (Fintype.card ι) ι rfl f hR

/-- Over a left-rigid monoidal category `C` acting additively on the right on a finite semisimple
abelian category `M`, `M` is indecomposable if and only if `M` is nonzero and admits no
orthogonal module decomposition. -/
theorem isIndecomposableRightModuleCategory_iff_not_hasOrthogonalRightModuleDecomp
    (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
    (M : Type u₂) [Category.{v₂} M] [Abelian M] [TauCeti.IsFiniteSemisimpleCategory M]
    [MonoidalRightAction C M] [∀ X : C, (actionRight M X).Additive] :
    IsIndecomposableRightModuleCategory C M ↔
      (∃ m : M, ¬ IsZero m) ∧ ¬ HasOrthogonalRightModuleDecomp C M := by
  refine ⟨fun h ↦ ⟨h.exists_not_isZero, ?_⟩, fun ⟨hm, hno⟩ ↦ ?_⟩
  · rintro ⟨P, Q, _, _, _, _, _, _, hPs, _, ⟨x, hx, hxn⟩, ⟨y, hy, hyn⟩, hOrt, _⟩
    obtain ⟨X, f, hf⟩ := h.exists_hom_ne_zero x y hxn hyn
    exact hf ((hOrt (x ⊙ᵣ X) y (hPs x X hx) hy).1 f)
  · by_contra hnot; apply hno
    rw [isIndecomposableRightModuleCategory_iff] at hnot; push Not at hnot
    obtain ⟨x₀, y₀, hx₀, hy₀, hzero⟩ := hnot hm
    let Q : ObjectProperty M := fun y ↦ ∀ (X : C) (f : x₀ ⊙ᵣ X ⟶ y), f = 0
    let P : ObjectProperty M := fun x ↦ ∀ (Y : C) (y : M), Q y → ∀ (f : x ⊙ᵣ Y ⟶ y), f = 0
    have hPiso : P.IsClosedUnderIsomorphisms := ⟨fun e hx Y y hy f ↦ by
      simpa [← comp_actionHomLeft_assoc] using
        congrArg ((e.inv ⊵ᵣ Y) ≫ ·) (hx Y y hy ((e.hom ⊵ᵣ Y) ≫ f))⟩
    have hQiso : Q.IsClosedUnderIsomorphisms := ⟨fun e hy X f ↦ by
      simpa using congrArg (· ≫ e.hom) (hy X (f ≫ e.inv))⟩
    have hP0 : P 0 := fun Y _ _ f ↦ ((actionRight M Y).map_isZero (isZero_zero M)).eq_of_src f 0
    have hQ0 : Q 0 := fun _ f ↦ (isZero_zero M).eq_of_tgt f 0
    have hPb : ∀ x₁ x₂, P x₁ → P x₂ → P (x₁ ⊞ x₂) := fun x₁ x₂ hx₁ hx₂ Y y hy f ↦ by
      have hid : 𝟙 ((x₁ ⊞ x₂) ⊙ᵣ Y) =
          (biprod.fst ⊵ᵣ Y) ≫ (biprod.inl ⊵ᵣ Y) + (biprod.snd ⊵ᵣ Y) ≫ (biprod.inr ⊵ᵣ Y) :=
        ((actionRight M Y).map_id (x₁ ⊞ x₂)).symm.trans <| by
          rw [← biprod.total, (actionRight M Y).map_add, (actionRight M Y).map_comp,
            (actionRight M Y).map_comp]; rfl
      rw [← Category.id_comp f, hid, Preadditive.add_comp, Category.assoc, Category.assoc,
        hx₁ Y y hy ((biprod.inl ⊵ᵣ Y) ≫ f), hx₂ Y y hy ((biprod.inr ⊵ᵣ Y) ≫ f), comp_zero,
        comp_zero, zero_add]
    have hQb : ∀ y₁ y₂, Q y₁ → Q y₂ → Q (y₁ ⊞ y₂) := fun y₁ y₂ hy₁ hy₂ X f ↦
      biprod.hom_ext f 0 (by rw [hy₁ X (f ≫ biprod.fst), zero_comp])
        (by rw [hy₂ X (f ≫ biprod.snd), zero_comp])
    refine ⟨P, Q, hPiso, hQiso, hP0, hQ0, hPb, hQb,
      (fun x Z hx Y y hy f ↦ by
        simpa using congrArg ((αᵣ x Z Y).inv ≫ ·) (hx (Z ⊗ Y) y hy ((αᵣ x Z Y).hom ≫ f))),
      (fun y Z hy X f ↦ hom_eq_zero_of_leftDual_mate_eq_zero f (by
        simpa using congrArg ((αᵣ x₀ X (ᘁZ)).inv ≫ ·) (hy (X ⊗ (ᘁZ))
          ((αᵣ x₀ X (ᘁZ)).hom ≫ (f ⊵ᵣ (ᘁZ)) ≫ (αᵣ y Z (ᘁZ)).inv ≫ (y ⊴ᵣ ε_ (ᘁZ) Z) ≫
            (ρᵣ y).hom)))),
      ⟨x₀, fun _ _ hy f ↦ hy _ f, hx₀⟩, ⟨y₀, hzero, hy₀⟩, fun x y hx hy ↦ ?_, fun m ↦ ?_⟩
    · refine ⟨fun f ↦ by simpa using congrArg ((ρᵣ x).inv ≫ ·) (hx (𝟙_ C) y hy ((ρᵣ x).hom ≫ f)),
        fun g ↦ ?_⟩
      by_contra hg
      obtain ⟨S, hS, ι, hιg⟩ : ∃ (S : M) (_ : Simple S) (ι : S ⟶ y), ι ≫ g ≠ 0 := by
        by_contra! h
        exact hg ((𝟭 M).hom_ext_of_simple fun S _ s ↦ by simpa using h S inferInstance s)
      let _ := hS; let _ := TauCeti.isSplitMono_of_nonzero_from_simple hιg
      have h1 : retraction (ι ≫ g) ≫ ι = 0 := by
        simpa using congrArg ((ρᵣ x).inv ≫ ·)
          (hx (𝟙_ C) y hy ((ρᵣ x).hom ≫ retraction (ι ≫ g) ≫ ι))
      have h2 := congrArg ((ι ≫ g) ≫ ·) h1
      rw [← Category.assoc, IsSplitMono.id (ι ≫ g), Category.id_comp, comp_zero] at h2
      exact hιg (by rw [h2, zero_comp])
    · obtain ⟨ι, _, f, hf, _, ⟨e⟩⟩ := TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples m
      have hPQ : ∀ i : ι, P (f i) ∨ Q (f i) := fun i ↦ by
        let _ := hf i; by_cases hQi : Q (f i)
        · exact Or.inr hQi
        · left; dsimp only [Q] at hQi; push Not at hQi
          obtain ⟨X, k, hk⟩ := hQi; let _ := TauCeti.isSplitEpi_of_nonzero_to_simple hk
          intro Y y hy h
          have h1 : (k ⊵ᵣ Y) ≫ h = 0 := by
            simpa using congrArg ((αᵣ x₀ X Y).inv ≫ ·) (hy (X ⊗ Y) ((αᵣ x₀ X Y).hom ≫ (k ⊵ᵣ Y) ≫ h))
          simpa [← comp_actionHomLeft_assoc, IsSplitEpi.id k] using
            congrArg ((section_ k ⊵ᵣ Y) ≫ ·) h1
      classical
      let _ := HasFiniteBiproducts.of_hasFiniteProducts (C := M)
      let fP : {i : ι // P (f i)} → M := fun i ↦ f i.1
      let fQ : {i : ι // ¬ P (f i)} → M := fun i ↦ f i.1
      refine ⟨⨁ fP, ⨁ fQ, biproduct_closed P hPiso hP0 hPb fP fun i ↦ i.2,
        biproduct_closed Q hQiso hQ0 hQb fQ fun i ↦ (hPQ i.1).resolve_left i.2,
        ⟨e ≪≫ (biproduct.whiskerEquiv (Equiv.sumCompl (fun i ↦ P (f i)))
          (fun _ ↦ Iso.refl _)).symm ≪≫
          (biproduct.mapIso fun | Sum.inl _ => Iso.refl _ | Sum.inr _ => Iso.refl _) ≪≫
          TauCeti.biproductSumIso fP fQ⟩⟩

end Indecomposability

section OstrikComparisonEquivalence

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction C M] {m : M} {ihom : M ⥤ C}

private lemma actionHomRight_ostrikFreeComparisonApp_counit
    (adj : actionLeft C m ⊣ ihom) (X : C) :
    (m ⊴ᵣ (ostrikFreeComparisonApp adj X).hom) ≫ adj.counit.app (m ⊙ᵣ X) =
      (αᵣ m (ihom.obj m) X).hom ≫ (adj.counit.app m ⊵ᵣ X) := by
  let cmp : ihom.obj m ⊗ X ⟶ ihom.obj (m ⊙ᵣ X) := (ostrikFreeComparisonApp adj X).hom
  let ηX : X ⟶ ihom.obj (m ⊙ᵣ X) := adj.unit.app X
  let εm : m ⊙ᵣ ihom.obj m ⟶ m := adj.counit.app m
  let εmX : m ⊙ᵣ ihom.obj (m ⊙ᵣ X) ⟶ m ⊙ᵣ X := adj.counit.app (m ⊙ᵣ X)
  have h1 : cmp = ihom.obj m ◁ ηX ≫ internalHomAct adj (m ⊙ᵣ X) :=
    ostrikFreeComparisonApp_hom adj X
  have htri : (m ⊴ᵣ ηX) ≫ εmX = 𝟙 (m ⊙ᵣ X) := adj.left_triangle_components X
  change (m ⊴ᵣ cmp) ≫ εmX = (αᵣ m (ihom.obj m) X).hom ≫ (εm ⊵ᵣ X)
  rw [h1, actionHomRight_comp_assoc, actionHomRight_internalHomAct_counit adj (m ⊙ᵣ X),
    whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  change (αᵣ m (ihom.obj m) X).hom ≫ ((m ⊙ᵣ ihom.obj m) ⊴ᵣ ηX) ≫ (εm ⊵ᵣ ihom.obj (m ⊙ᵣ X)) ≫ εmX =
    (αᵣ m (ihom.obj m) X).hom ≫ (εm ⊵ᵣ X)
  rw [action_exchange_assoc εm ηX, htri, Category.comp_id]

private def ostrikComparisonPhi (adj : actionLeft C m ⊣ ihom) (Y X : C) [ExactPairing Y X] :
    ihom.obj (m ⊙ᵣ X) ⊗ Y ⟶ ihom.obj m :=
  adj.homEquiv (ihom.obj (m ⊙ᵣ X) ⊗ Y) m <| (αᵣ m (ihom.obj (m ⊙ᵣ X)) Y).hom ≫
    ((adj.counit.app (m ⊙ᵣ X) : m ⊙ᵣ ihom.obj (m ⊙ᵣ X) ⟶ m ⊙ᵣ X) ⊵ᵣ Y) ≫
    (αᵣ m X Y).inv ≫ (m ⊴ᵣ ε_ Y X) ≫ (ρᵣ m).hom

/-- Explicit inverse in `C` to `(ostrikFreeComparisonApp adj X).hom` when `X` admits a left
dual `Y` (`ExactPairing Y X`). -/
def ostrikFreeComparisonAppInv (adj : actionLeft C m ⊣ ihom) (Y X : C) [ExactPairing Y X] :
    ihom.obj (m ⊙ᵣ X) ⟶ ihom.obj m ⊗ X :=
  (ρ_ (ihom.obj (m ⊙ᵣ X))).inv ≫ (ihom.obj (m ⊙ᵣ X) ◁ η_ Y X) ≫
    (α_ (ihom.obj (m ⊙ᵣ X)) Y X).inv ≫ (ostrikComparisonPhi adj Y X ▷ X)

/-- Definitional unfolding of `ostrikFreeComparisonAppInv`. -/
theorem ostrikFreeComparisonAppInv_def (adj : actionLeft C m ⊣ ihom) (Y X : C)
    [ExactPairing Y X] :
    ostrikFreeComparisonAppInv adj Y X =
      (ρ_ (ihom.obj (m ⊙ᵣ X))).inv ≫ (ihom.obj (m ⊙ᵣ X) ◁ η_ Y X) ≫
        (α_ (ihom.obj (m ⊙ᵣ X)) Y X).inv ≫
          (adj.homEquiv (ihom.obj (m ⊙ᵣ X) ⊗ Y) m
            ((αᵣ m (ihom.obj (m ⊙ᵣ X)) Y).hom ≫
              ((adj.counit.app (m ⊙ᵣ X) : m ⊙ᵣ ihom.obj (m ⊙ᵣ X) ⟶ m ⊙ᵣ X) ⊵ᵣ Y) ≫
              (αᵣ m X Y).inv ≫ (m ⊴ᵣ ε_ Y X) ≫ (ρᵣ m).hom) ▷ X) := (rfl)

/-- Left inverse law: `ostrikFreeComparisonAppInv` is a left inverse to
`(ostrikFreeComparisonApp adj X).hom` in `C`. -/
theorem ostrikFreeComparisonApp_comp_inv (adj : actionLeft C m ⊣ ihom) (Y X : C)
    [ExactPairing Y X] :
    (ostrikFreeComparisonApp adj X).hom ≫ ostrikFreeComparisonAppInv adj Y X =
      𝟙 (ihom.obj m ⊗ X) := by
  let cmp : ihom.obj m ⊗ X ⟶ ihom.obj (m ⊙ᵣ X) := (ostrikFreeComparisonApp adj X).hom
  let εm : m ⊙ᵣ ihom.obj m ⟶ m := adj.counit.app m
  let εmX : m ⊙ᵣ ihom.obj (m ⊙ᵣ X) ⟶ m ⊙ᵣ X := adj.counit.app (m ⊙ᵣ X)
  let φ := ostrikComparisonPhi adj Y X
  have hφ : (cmp ▷ Y) ≫ φ =
      (α_ (ihom.obj m) X Y).hom ≫ (ihom.obj m ◁ ε_ Y X) ≫ (ρ_ (ihom.obj m)).hom := by
    apply (adj.homEquiv ((ihom.obj m ⊗ X) ⊗ Y) m).symm.injective
    have hL : (adj.homEquiv ((ihom.obj m ⊗ X) ⊗ Y) m).symm ((cmp ▷ Y) ≫ φ) =
        (m ⊴ᵣ (cmp ▷ Y)) ≫ (m ⊴ᵣ φ) ≫ εm := by
      change (m ⊴ᵣ ((cmp ▷ Y) ≫ φ)) ≫ εm = _; rw [actionHomRight_comp_assoc]
    have hR : (adj.homEquiv ((ihom.obj m ⊗ X) ⊗ Y) m).symm
        ((α_ (ihom.obj m) X Y).hom ≫ (ihom.obj m ◁ ε_ Y X) ≫ (ρ_ (ihom.obj m)).hom) =
        (m ⊴ᵣ ((α_ (ihom.obj m) X Y).hom ≫ (ihom.obj m ◁ ε_ Y X) ≫ (ρ_ (ihom.obj m)).hom)) ≫ εm :=
      rfl
    have hp : (m ⊴ᵣ φ) ≫ εm = (αᵣ m (ihom.obj (m ⊙ᵣ X)) Y).hom ≫ (εmX ⊵ᵣ Y) ≫
        (αᵣ m X Y).inv ≫ (m ⊴ᵣ ε_ Y X) ≫ (ρᵣ m).hom := (adj.homEquiv _ m).left_inv _
    have hcmp : (m ⊴ᵣ cmp) ≫ εmX = (αᵣ m (ihom.obj m) X).hom ≫ (εm ⊵ᵣ X) :=
      actionHomRight_ostrikFreeComparisonApp_counit adj X
    have hstep : ((m ⊴ᵣ cmp) ⊵ᵣ Y) ≫ (εmX ⊵ᵣ Y) = ((αᵣ m (ihom.obj m) X).hom ≫ (εm ⊵ᵣ X)) ⊵ᵣ Y := by
      rw [← comp_actionHomLeft, hcmp]
    have hex : ((εm ⊵ᵣ X) ⊵ᵣ Y) ≫ (αᵣ m X Y).inv =
        (αᵣ (m ⊙ᵣ ihom.obj m) X Y).inv ≫ (εm ⊵ᵣ (X ⊗ Y)) := by
      rw [Iso.eq_inv_comp, actionHomLeft_tensor]
    have ha : (αᵣ m (ihom.obj m ⊗ X) Y).hom ≫ ((αᵣ m (ihom.obj m) X).hom ⊵ᵣ Y) ≫
        (αᵣ (m ⊙ᵣ ihom.obj m) X Y).inv =
        m ⊴ᵣ (α_ (ihom.obj m) X Y).hom ≫ (αᵣ m (ihom.obj m) (X ⊗ Y)).hom := by
      rw [← Category.assoc, ← actionHom_associator, Category.assoc, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    rw [hL, hR, hp, actionHomRight_whiskerRight_assoc, Iso.inv_hom_id_assoc,
      reassoc_of% hstep, comp_actionHomLeft_assoc, reassoc_of% hex, reassoc_of% ha,
      actionHomRight_comp_assoc, actionHomRight_comp_assoc]; congr 1
    rw [whiskerRight_actionHomLeft, actionHom_rightUnitor_assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, actionUnitIso_hom_naturality, action_exchange_assoc]
  have hcomp : cmp ≫ ostrikFreeComparisonAppInv adj Y X =
      (ρ_ (ihom.obj m ⊗ X)).inv ≫ ((ihom.obj m ⊗ X) ◁ η_ Y X) ≫
        (α_ (ihom.obj m ⊗ X) Y X).inv ≫ ((cmp ▷ Y ≫ φ) ▷ X) := by
    change cmp ≫ (ρ_ (ihom.obj (m ⊙ᵣ X))).inv ≫ (ihom.obj (m ⊙ᵣ X) ◁ η_ Y X) ≫
        (α_ (ihom.obj (m ⊙ᵣ X)) Y X).inv ≫ (φ ▷ X) = _
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, comp_whiskerRight]
  change cmp ≫ ostrikFreeComparisonAppInv adj Y X = 𝟙 (ihom.obj m ⊗ X)
  rw [hcomp, hφ]
  calc _ = ihom.obj m ◁ ((ρ_ X).inv ≫ X ◁ η_ Y X ≫ (α_ X Y X).inv ≫ ε_ Y X ▷ X ≫ (λ_ X).hom) := by
        monoidal
    _ = 𝟙 (ihom.obj m ⊗ X) := by
        rw [ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
          whiskerLeft_id]

/-- Right inverse law: `ostrikFreeComparisonAppInv` is a right inverse to
`(ostrikFreeComparisonApp adj X).hom` in `C`. -/
theorem inv_comp_ostrikFreeComparisonApp (adj : actionLeft C m ⊣ ihom) (Y X : C)
    [ExactPairing Y X] :
    ostrikFreeComparisonAppInv adj Y X ≫ (ostrikFreeComparisonApp adj X).hom =
      𝟙 (ihom.obj (m ⊙ᵣ X)) := by
  let cmp : ihom.obj m ⊗ X ⟶ ihom.obj (m ⊙ᵣ X) := (ostrikFreeComparisonApp adj X).hom
  let εm : m ⊙ᵣ ihom.obj m ⟶ m := adj.counit.app m
  let εmX : m ⊙ᵣ ihom.obj (m ⊙ᵣ X) ⟶ m ⊙ᵣ X := adj.counit.app (m ⊙ᵣ X)
  let φ := ostrikComparisonPhi adj Y X
  apply (adj.homEquiv (ihom.obj (m ⊙ᵣ X)) (m ⊙ᵣ X)).symm.injective
  change (adj.homEquiv (ihom.obj (m ⊙ᵣ X)) (m ⊙ᵣ X)).symm
      (ostrikFreeComparisonAppInv adj Y X ≫ cmp) =
    (adj.homEquiv (ihom.obj (m ⊙ᵣ X)) (m ⊙ᵣ X)).symm (𝟙 (ihom.obj (m ⊙ᵣ X)))
  have hL : (adj.homEquiv (ihom.obj (m ⊙ᵣ X)) (m ⊙ᵣ X)).symm
      (ostrikFreeComparisonAppInv adj Y X ≫ cmp) =
      (m ⊴ᵣ ostrikFreeComparisonAppInv adj Y X) ≫ (m ⊴ᵣ cmp) ≫ εmX := by
    change (m ⊴ᵣ (ostrikFreeComparisonAppInv adj Y X ≫ cmp)) ≫ εmX = _
    rw [actionHomRight_comp_assoc]
  have hR : (adj.homEquiv (ihom.obj (m ⊙ᵣ X)) (m ⊙ᵣ X)).symm (𝟙 (ihom.obj (m ⊙ᵣ X))) = εmX := by
    change (m ⊴ᵣ 𝟙 (ihom.obj (m ⊙ᵣ X))) ≫ εmX = εmX; rw [actionHomRight_id, Category.id_comp]
  have hp : (m ⊴ᵣ φ) ≫ εm = (αᵣ m (ihom.obj (m ⊙ᵣ X)) Y).hom ≫
      (εmX ⊵ᵣ Y) ≫ (αᵣ m X Y).inv ≫ (m ⊴ᵣ ε_ Y X) ≫ (ρᵣ m).hom := (adj.homEquiv _ m).left_inv _
  have hcmp : (m ⊴ᵣ cmp) ≫ εmX = (αᵣ m (ihom.obj m) X).hom ≫ (εm ⊵ᵣ X) :=
    actionHomRight_ostrikFreeComparisonApp_counit adj X
  have h1 : (m ⊴ᵣ (φ ▷ X)) ≫ (m ⊴ᵣ cmp) ≫ εmX =
      (αᵣ m (ihom.obj (m ⊙ᵣ X) ⊗ Y) X).hom ≫ (((αᵣ m (ihom.obj (m ⊙ᵣ X)) Y).hom ≫
        (εmX ⊵ᵣ Y) ≫ (αᵣ m X Y).inv ≫ (m ⊴ᵣ ε_ Y X) ≫ (ρᵣ m).hom) ⊵ᵣ X) := by
    rw [hcmp, actionHomRight_whiskerRight_assoc, Iso.inv_hom_id_assoc, ← comp_actionHomLeft, hp]
  have hinv_eq : ostrikFreeComparisonAppInv adj Y X = (ρ_ (ihom.obj (m ⊙ᵣ X))).inv ≫
      (ihom.obj (m ⊙ᵣ X) ◁ η_ Y X) ≫ (α_ (ihom.obj (m ⊙ᵣ X)) Y X).inv ≫ (φ ▷ X) := rfl
  rw [hL, hR, hinv_eq, actionHomRight_comp_assoc, actionHomRight_comp_assoc,
    actionHomRight_comp_assoc, h1]; simp only [comp_actionHomLeft]
  have hα : m ⊴ᵣ (α_ (ihom.obj (m ⊙ᵣ X)) Y X).inv ≫
      m ⊴ᵣ (α_ (ihom.obj (m ⊙ᵣ X)) Y X).hom = 𝟙 _ := by
    rw [← actionHomRight_comp, Iso.inv_hom_id, actionHomRight_id]
  have ha2 : (αᵣ m (ihom.obj (m ⊙ᵣ X) ⊗ Y) X).hom ≫
      ((αᵣ m (ihom.obj (m ⊙ᵣ X)) Y).hom ⊵ᵣ X) ≫ ((εmX ⊵ᵣ Y) ⊵ᵣ X) =
      m ⊴ᵣ (α_ (ihom.obj (m ⊙ᵣ X)) Y X).hom ≫ (αᵣ m (ihom.obj (m ⊙ᵣ X)) (Y ⊗ X)).hom ≫
      (αᵣ (m ⊙ᵣ ihom.obj (m ⊙ᵣ X)) Y X).hom ≫ ((εmX ⊵ᵣ Y) ⊵ᵣ X) := by
    rw [← actionHom_associator_assoc]
  have hnat2 : (αᵣ (m ⊙ᵣ ihom.obj (m ⊙ᵣ X)) Y X).hom ≫ ((εmX ⊵ᵣ Y) ⊵ᵣ X) =
      (εmX ⊵ᵣ (Y ⊗ X)) ≫ (αᵣ (m ⊙ᵣ X) Y X).hom := by simp [actionHomLeft_tensor]
  have hexc : m ⊴ᵣ (ihom.obj (m ⊙ᵣ X) ◁ η_ Y X) ≫
      (αᵣ m (ihom.obj (m ⊙ᵣ X)) (Y ⊗ X)).hom ≫ (εmX ⊵ᵣ (Y ⊗ X)) =
      (αᵣ m (ihom.obj (m ⊙ᵣ X)) (𝟙_ C)).hom ≫ (εmX ⊵ᵣ (𝟙_ C)) ≫ ((m ⊙ᵣ X) ⊴ᵣ η_ Y X) := by
    rw [whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      action_exchange]
  have hunit : m ⊴ᵣ (ρ_ (ihom.obj (m ⊙ᵣ X))).inv ≫
      (αᵣ m (ihom.obj (m ⊙ᵣ X)) (𝟙_ C)).hom ≫ (εmX ⊵ᵣ (𝟙_ C)) = εmX ≫ (ρᵣ (m ⊙ᵣ X)).inv := by
    rw [← actionUnitIso_inv_naturality, ← Category.assoc]; congr 1
    rw [← cancel_mono (ρᵣ (m ⊙ᵣ ihom.obj (m ⊙ᵣ X))).hom, Category.assoc, ← actionHom_rightUnitor,
      ← actionHomRight_comp, Iso.inv_hom_id, actionHomRight_id, Iso.inv_hom_id]
  rw [reassoc_of% ha2, reassoc_of% hα, reassoc_of% hnat2, reassoc_of% hexc, reassoc_of% hunit,
    rightAction_coevaluation_evaluation_id m, Category.comp_id]

/-- Whenever `X : C` admits a left dual `Y` (`ExactPairing Y X`), `ostrikFreeComparisonApp adj X`
is an isomorphism in `Mod C (internalEndMon adj).X`. -/
theorem isIso_ostrikFreeComparisonApp_of_exactPairing (adj : actionLeft C m ⊣ ihom) (Y X : C)
    [ExactPairing Y X] : IsIso (ostrikFreeComparisonApp adj X) :=
  have : IsIso (ostrikFreeComparisonApp adj X).hom :=
    ⟨⟨ostrikFreeComparisonAppInv adj Y X, ostrikFreeComparisonApp_comp_inv adj Y X,
      inv_comp_ostrikFreeComparisonApp adj Y X⟩⟩
  PaperLib.CategoryTheory.Mod.isIso_of_isIso_hom (ostrikFreeComparisonApp adj X)

/-- When `C` is left-rigid, `ostrikFreeComparisonApp adj X` is an isomorphism in
`Mod C (internalEndMon adj).X` for every `X : C`. -/
theorem isIso_ostrikFreeComparisonApp [LeftRigidCategory C] (adj : actionLeft C m ⊣ ihom)
    (X : C) : IsIso (ostrikFreeComparisonApp adj X) :=
  isIso_ostrikFreeComparisonApp_of_exactPairing adj (ᘁX) X

/-- In a left-rigid monoidal category `C`, `ostrikFreeComparison adj` upgrades to a natural
isomorphism `TauCeti.freeMod (internalEndMon adj).X ≅ actionLeft C m ⋙ ostrikComparison adj`. -/
def ostrikFreeComparisonNatIso [LeftRigidCategory C] (adj : actionLeft C m ⊣ ihom) :
    TauCeti.freeMod (internalEndMon adj).X ≅ actionLeft C m ⋙ ostrikComparison adj :=
  have : IsIso (ostrikFreeComparison adj) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun X ↦ isIso_ostrikFreeComparisonApp adj X
  asIso (ostrikFreeComparison adj)

/-- The forward morphism of `ostrikFreeComparisonNatIso adj` is `ostrikFreeComparison adj`. -/
@[simp, grind =]
theorem ostrikFreeComparisonNatIso_hom [LeftRigidCategory C] (adj : actionLeft C m ⊣ ihom) :
    (ostrikFreeComparisonNatIso adj).hom = ostrikFreeComparison adj := (rfl)

/-- Given an adjunction `adj : actionLeft C m ⊣ ihom` between preadditive categories with binary
biproducts in `M`, the right adjoint `ihom` is additive. -/
theorem ihom_additive [Preadditive C] [Preadditive M] [HasBinaryBiproducts M]
    (adj : actionLeft C m ⊣ ihom) : ihom.Additive :=
  let _ := adj.isRightAdjoint; let _ := preservesBinaryBiproducts_of_preservesBinaryProducts ihom
  Functor.additive_of_preservesBinaryBiproducts ihom

/-- Given an adjunction `adj : actionLeft C m ⊣ ihom` between `k`-linear categories with binary
biproducts in `M` where `actionLeft C m` is `k`-linear, `ihom` is `k`-linear. -/
theorem ihom_linear (k : Type*) [Semiring k] [Preadditive C] [Preadditive M]
    [Linear k C] [Linear k M] [HasBinaryBiproducts M]
    (adj : actionLeft C m ⊣ ihom) [(actionLeft C m).Linear k] : ihom.Linear k := by
  let _ := ihom_additive adj
  refine ⟨fun {x y} f r ↦ (adj.homEquiv (ihom.obj x) y).symm.injective ?_⟩
  have hn1 := adj.counit.naturality (r • f); have hn2 := adj.counit.naturality f
  dsimp only [Functor.comp_map, Functor.id_map] at hn1 hn2
  change (actionLeft C m).map (ihom.map (r • f)) ≫ adj.counit.app y =
    (actionLeft C m).map (r • ihom.map f) ≫ adj.counit.app y
  rw [hn1, Linear.comp_smul, ← hn2, (actionLeft C m).map_smul, Linear.smul_comp]

private lemma isSplitEpi_of_epi_of_isFiniteSemisimple {A : Type u₂} [Category.{v₂} A] [Abelian A]
    [TauCeti.IsFiniteSemisimpleCategory A] {X Y : A} (p : X ⟶ Y) [Epi p] : IsSplitEpi p := by
  let _ := TauCeti.IsFiniteSemisimpleCategory.splitMonoCategory (C := A)
  let _ := isSplitMono_of_mono (kernel.ι p)
  exact ⟨⟨⟨Abelian.epiDesc p (𝟙 X - retraction (kernel.ι p) ≫ kernel.ι p) (by simp),
    (cancel_epi p).mp (by
      rw [← Category.assoc, Abelian.comp_epiDesc, Preadditive.sub_comp, Category.id_comp,
        Category.assoc, kernel.condition, comp_zero, sub_zero, Category.comp_id])⟩⟩⟩

/-- In a finite semisimple abelian indecomposable right `C`-module category `M`, for any nonzero
`m : M` and `adj : actionLeft C m ⊣ ihom`, every `adj.counit.app x` is a split epimorphism. -/
theorem counit_isSplitEpi_of_isIndecomposable [Abelian M]
    [TauCeti.IsFiniteSemisimpleCategory M] [IsIndecomposableRightModuleCategory C M]
    (hm : ¬ IsZero m) (adj : actionLeft C m ⊣ ihom) (x : M) :
    IsSplitEpi (adj.counit.app x) := by
  have : Epi (adj.counit.app x) := Preadditive.epi_of_isZero_cokernel (adj.counit.app x) <| by
    by_contra hnz
    obtain ⟨S, hS, q, hq⟩ := TauCeti.exists_simple_hom_ne_zero hnz; let _ := hS
    obtain ⟨q', hq'⟩ :=
      (TauCeti.exists_nonzero_from_simple_iff_exists_nonzero_to_simple (S := S)).mp ⟨q, hq⟩
    let p : x ⟶ S := cokernel.π (adj.counit.app x) ≫ q'
    have hp : p ≠ 0 := fun hp0 ↦ hq' ((cancel_epi (cokernel.π _)).mp (hp0.trans comp_zero.symm))
    let _ := TauCeti.isSplitEpi_of_nonzero_to_simple hp
    obtain ⟨X, g, hg⟩ :=
      IsIndecomposableRightModuleCategory.exists_hom_ne_zero (C := C) m S hm hS.not_isZero
    let εx : m ⊙ᵣ ihom.obj x ⟶ x := adj.counit.app x
    have h0 : εx ≫ p = 0 := by
      change adj.counit.app x ≫ cokernel.π (adj.counit.app x) ≫ q' = 0
      rw [cokernel.condition_assoc, zero_comp]
    have h1 : g ≫ section_ p ≫ p = 0 := by
      have hgs : (m ⊴ᵣ adj.homEquiv X x (g ≫ section_ p)) ≫ εx = g ≫ section_ p :=
        (adj.homEquiv X x).left_inv (g ≫ section_ p)
      rw [← Category.assoc, ← hgs, Category.assoc, h0, comp_zero]
    rw [IsSplitEpi.id p, Category.comp_id] at h1; exact hg h1
  exact isSplitEpi_of_epi_of_isFiniteSemisimple (adj.counit.app x)

/-- Under the indecomposability hypotheses, `ihom : M ⥤ C` is faithful. -/
theorem ihom_faithful_of_isIndecomposable [Abelian M]
    [TauCeti.IsFiniteSemisimpleCategory M] [IsIndecomposableRightModuleCategory C M]
    (hm : ¬ IsZero m) (adj : actionLeft C m ⊣ ihom) : ihom.Faithful where
  map_injective {x y f g} hfg := by
    have := counit_isSplitEpi_of_isIndecomposable hm adj x
    rw [← cancel_epi (adj.counit.app x)]
    have hf := (adj.counit.naturality f).symm; have hg := (adj.counit.naturality g).symm
    dsimp only [Functor.comp_map, Functor.id_map] at hf hg; rw [hf, hg, hfg]

/-- Under the indecomposability hypotheses, `ihom : M ⥤ C` reflects isomorphisms. -/
theorem ihom_reflectsIsomorphisms_of_isIndecomposable [Abelian M]
    [TauCeti.IsFiniteSemisimpleCategory M] [IsIndecomposableRightModuleCategory C M]
    (hm : ¬ IsZero m) (adj : actionLeft C m ⊣ ihom) : ihom.ReflectsIsomorphisms := by
  let _ := ihom_faithful_of_isIndecomposable hm adj
  exact ⟨fun f _ ↦
    have := ihom.mono_of_mono_map (inferInstance : Mono (ihom.map f))
    have := ihom.epi_of_epi_map (inferInstance : Epi (ihom.map f))
    isIso_of_mono_of_epi f⟩

/-- As a right adjoint, `ihom : M ⥤ C` preserves finite limits. -/
theorem ihom_preservesFiniteLimits (adj : actionLeft C m ⊣ ihom) : PreservesFiniteLimits ihom :=
  let _ := adj.isRightAdjoint; PreservesLimits.preservesFiniteLimits ihom

private def additive_isColimit_cofork_of_isFiniteSemisimple {D : Type u₁} [Category.{v₁} D]
    [Preadditive D] [Abelian M] [TauCeti.IsFiniteSemisimpleCategory M]
    (F : M ⥤ D) [F.Additive] {X Y : M} (f g : X ⟶ Y) :
    IsColimit (F.mapCocone (Cofork.ofπ (cokernel.π (f - g))
      (sub_eq_zero.mp (by rw [← Preadditive.sub_comp, cokernel.condition])))) := by
  let p := cokernel.π (f - g)
  let _ := TauCeti.IsFiniteSemisimpleCategory.splitMonoCategory (C := M)
  let e := factorThruImage (f - g); let i := image.ι (f - g)
  let _ := isSplitEpi_of_epi_of_isFiniteSemisimple e; let _ := isSplitMono_of_mono i
  have hip : i ≫ p = 0 :=
    (cancel_epi e).mp (by rw [← Category.assoc, image.fac, cokernel.condition, comp_zero])
  let s : cokernel (f - g) ⟶ Y := cokernel.desc (f - g) (𝟙 Y - retraction i ≫ i) (by
    have hfac : (f - g) ≫ (retraction i ≫ i) = f - g := by
      conv_lhs => arg 1; rw [← image.fac (f - g)]
      rw [Category.assoc, reassoc_of% (IsSplitMono.id i), image.fac (f - g)]
    rw [Preadditive.comp_sub, Category.comp_id, hfac, sub_self])
  have hps : p ≫ s = 𝟙 Y - retraction i ≫ i := cokernel.π_desc _ _ _
  have hsp : s ≫ p = 𝟙 (cokernel (f - g)) := (cancel_epi p).mp (by
    rw [← Category.assoc, hps, Preadditive.sub_comp, Category.id_comp, Category.assoc, hip,
      comp_zero, sub_zero, Category.comp_id])
  refine IsColimit.mk (fun c ↦ F.map s ≫ c.ι.app WalkingParallelPair.one) (fun c j ↦ ?_)
    fun c k hk ↦ ?_
  · have hc1 := c.w WalkingParallelPairHom.left; have hc2 := c.w WalkingParallelPairHom.right
    simp only [Functor.comp_map, parallelPair_map_left, parallelPair_map_right] at hc1 hc2
    have hfgc : F.map (f - g) ≫ c.ι.app WalkingParallelPair.one = 0 := by
      rw [F.map_sub, Preadditive.sub_comp, hc1, hc2, sub_self]
    have hic : F.map i ≫ c.ι.app WalkingParallelPair.one = 0 := by
      rw [← Category.id_comp (F.map i), ← F.map_id, ← IsSplitEpi.id e, F.map_comp,
        Category.assoc, Category.assoc, ← F.map_comp_assoc e i, image.fac, hfgc, comp_zero]
    have h1 : F.map p ≫ F.map s ≫ c.ι.app WalkingParallelPair.one =
        c.ι.app WalkingParallelPair.one := by
      rw [← Category.assoc, ← F.map_comp, hps, F.map_sub, F.map_id, F.map_comp,
        Preadditive.sub_comp, Category.id_comp, Category.assoc, hic, comp_zero, sub_zero]
    cases j with
    | zero =>
      change F.map (f ≫ p) ≫ F.map s ≫ c.ι.app WalkingParallelPair.one =
        c.ι.app WalkingParallelPair.zero; rw [F.map_comp, Category.assoc, h1, hc1]
    | one => exact h1
  · have hk1 : F.map p ≫ k = c.ι.app WalkingParallelPair.one := hk WalkingParallelPair.one
    rw [← Category.id_comp k]; change 𝟙 (F.obj (cokernel (f - g))) ≫ k = _
    rw [← F.map_id, ← hsp, F.map_comp, Category.assoc, hk1]

/-- When `M` is finite semisimple abelian and `C` is abelian, any right adjoint `ihom : M ⥤ C`
to `actionLeft C m` preserves finite colimits. -/
theorem ihom_preservesFiniteColimits_of_isFiniteSemisimple [Abelian C] [Abelian M]
    [TauCeti.IsFiniteSemisimpleCategory M] (adj : actionLeft C m ⊣ ihom) :
    PreservesFiniteColimits ihom := by
  let _ := ihom_additive adj
  have : PreservesColimitsOfShape WalkingParallelPair ihom := ⟨fun {K} ↦ by
    let f := K.map WalkingParallelPairHom.left; let g := K.map WalkingParallelPairHom.right
    let t := Cofork.ofπ (cokernel.π (f - g))
      (sub_eq_zero.mp (by rw [← Preadditive.sub_comp, cokernel.condition]))
    have ht : IsColimit t := IsColimit.ofIsoColimit
      (additive_isColimit_cofork_of_isFiniteSemisimple (𝟭 M) f g)
      (Cocone.ext (Iso.refl _) fun j ↦ by cases j <;> simp [t])
    have _ := preservesColimit_of_preserves_colimit_cocone ht
      (additive_isColimit_cofork_of_isFiniteSemisimple ihom f g)
    exact preservesColimit_of_iso_diagram ihom (diagramIsoParallelPair K).symm⟩
  exact preservesFiniteColimits_of_preservesCoequalizers_and_finiteCoproducts ihom

private lemma ostrikFreeComparisonApp_comp_ihom_counit (adj : actionLeft C m ⊣ ihom) (x : M) :
    (ostrikFreeComparisonApp adj (ihom.obj x)).hom ≫ ihom.map (adj.counit.app x) =
      internalHomAct adj x := by
  let A := internalEndMon adj
  let εx : m ⊙ᵣ ihom.obj x ⟶ x := adj.counit.app x
  let ηix : ihom.obj x ⟶ ihom.obj (m ⊙ᵣ ihom.obj x) := adj.unit.app (ihom.obj x)
  let m2 := TauCeti.freeModDesc A.X ((ostrikComparison adj).obj x)
    (𝟙 ((ostrikComparison adj).obj x).X)
  have hL : TauCeti.freeModι A.X ((ostrikComparison adj).obj x).X ≫
      (ostrikFreeComparisonApp adj (ihom.obj x) ≫ (ostrikComparison adj).map εx).hom =
      𝟙 ((ostrikComparison adj).obj x).X :=
    (congrArg (TauCeti.freeModι A.X (ihom.obj x) ≫ ·) (Mod.comp_hom' _ _)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ((ostrikComparison adj).map εx).hom)
            (freeModι_ostrikFreeComparisonApp adj (ihom.obj x))).trans
          ((congrArg (ηix ≫ ·) (ostrikComparison_map_hom adj εx)).trans
            (adj.right_triangle_components x))))
  have hmod : ostrikFreeComparisonApp adj (ihom.obj x) ≫ (ostrikComparison adj).map εx = m2 :=
    TauCeti.freeMod_hom_ext A.X <| hL.trans
      (TauCeti.freeModι_desc A.X ((ostrikComparison adj).obj x) (𝟙 _)).symm
  have hm2 : m2.hom = internalHomAct adj x := by
    have h := TauCeti.freeModDesc_hom A.X ((ostrikComparison adj).obj x) (𝟙 _)
    rwa [whiskerLeft_id, Category.id_comp] at h
  exact (congrArg _ (ostrikComparison_map_hom adj εx).symm).trans
    ((Mod.comp_hom' _ _).symm.trans ((congrArg Mod.Hom.hom hmod).trans hm2))

/-- **Ostrik's comparison functor is full** over any left-rigid preadditive monoidal category
`C` acting on a finite semisimple abelian indecomposable right module category `M` with
`[(actionLeft C m).Additive]` and `¬ IsZero m` (unconditional in arbitrary characteristic). -/
theorem ostrikComparison_full [Preadditive C] [LeftRigidCategory C] [Abelian M]
    [TauCeti.IsFiniteSemisimpleCategory M] [(actionLeft C m).Additive]
    [IsIndecomposableRightModuleCategory C M] (hm : ¬ IsZero m)
    (adj : actionLeft C m ⊣ ihom) : (ostrikComparison adj).Full where
  map_surjective {x y} g := by
    obtain ⟨⟨s₀, hs₀⟩⟩ := counit_isSplitEpi_of_isIndecomposable hm adj x
    let εx : m ⊙ᵣ ihom.obj x ⟶ x := adj.counit.app x
    let εy : m ⊙ᵣ ihom.obj y ⟶ y := adj.counit.app y
    let s : x ⟶ m ⊙ᵣ ihom.obj x := s₀; have hs : s ≫ εx = 𝟙 x := hs₀
    let ghom : ihom.obj x ⟶ ihom.obj y := g.hom
    let f : x ⟶ y := s ≫ (m ⊴ᵣ ghom) ≫ εy
    refine ⟨f, Mod.hom_ext _ _ ?_⟩
    rw [ostrikComparison_map_hom]; apply (adj.homEquiv (ihom.obj x) y).symm.injective
    have hnatf : (m ⊴ᵣ ihom.map f) ≫ εy = εx ≫ f := adj.counit.naturality f
    change (m ⊴ᵣ ihom.map f) ≫ εy = (m ⊴ᵣ ghom) ≫ εy; rw [hnatf]
    let q : m ⊙ᵣ ihom.obj x ⟶ m ⊙ᵣ ihom.obj x := 𝟙 _ - εx ≫ s
    have hqp : q ≫ εx = 0 := by
      dsimp only [q]; rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs,
        Category.comp_id, sub_self]
    let cmp : ihom.obj m ⊗ ihom.obj x ⟶ ihom.obj (m ⊙ᵣ ihom.obj x) :=
      (ostrikFreeComparisonApp adj (ihom.obj x)).hom
    let cmpInv : ihom.obj (m ⊙ᵣ ihom.obj x) ⟶ ihom.obj m ⊗ ihom.obj x :=
      ostrikFreeComparisonAppInv adj (ᘁ(ihom.obj x)) (ihom.obj x)
    have hinv : cmpInv ≫ cmp = 𝟙 _ := inv_comp_ostrikFreeComparisonApp adj _ _
    let qhat := adj.homEquiv (ihom.obj x) (m ⊙ᵣ ihom.obj x) q
    let u := qhat ≫ cmpInv
    have huc : u ≫ cmp = qhat := by dsimp [u]; rw [Category.assoc, hinv, Category.comp_id]
    have hu_act : u ≫ internalHomAct adj x = 0 := by
      have hcmp_act : cmp ≫ ihom.map εx = internalHomAct adj x :=
        ostrikFreeComparisonApp_comp_ihom_counit adj x
      have h2 : qhat ≫ ihom.map εx = adj.homEquiv (ihom.obj x) x 0 :=
        (adj.homEquiv_naturality_right (q : (actionLeft C m).obj _ ⟶ _) εx).symm.trans
          (congrArg (adj.homEquiv (ihom.obj x) x) hqp)
      rw [← hcmp_act, ← Category.assoc, huc, h2]
      apply (adj.homEquiv (ihom.obj x) x).symm.injective
      rw [(adj.homEquiv (ihom.obj x) x).symm_apply_apply]; symm
      change (actionLeft C m).map (0 : ihom.obj x ⟶ ihom.obj x) ≫ εx = 0
      rw [(actionLeft C m).map_zero, zero_comp]
    let εmx : m ⊙ᵣ ihom.obj (m ⊙ᵣ ihom.obj x) ⟶ m ⊙ᵣ ihom.obj x :=
      adj.counit.app (m ⊙ᵣ ihom.obj x)
    have hq_eq : q = (m ⊴ᵣ u) ≫ (m ⊴ᵣ cmp) ≫ εmx := by
      rw [← actionHomRight_comp_assoc, huc]; exact ((adj.homEquiv _ _).left_inv q).symm
    have hq_kill : q ≫ (m ⊴ᵣ ghom) ≫ εy = 0 := by
      have hwr : (αᵣ m (ihom.obj m) (ihom.obj x)).hom ≫ ((m ⊙ᵣ ihom.obj m) ⊴ᵣ ghom) =
          (m ⊴ᵣ (ihom.obj m ◁ ghom)) ≫ (αᵣ m (ihom.obj m) (ihom.obj y)).hom := by
        rw [whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
      let εm : m ⊙ᵣ ihom.obj m ⟶ m := adj.counit.app m
      have hcmp : (m ⊴ᵣ cmp) ≫ εmx = (αᵣ m (ihom.obj m) (ihom.obj x)).hom ≫ (εm ⊵ᵣ ihom.obj x) :=
        actionHomRight_ostrikFreeComparisonApp_counit adj (ihom.obj x)
      have hint : (m ⊴ᵣ internalHomAct adj y) ≫ εy =
          (αᵣ m (ihom.obj m) (ihom.obj y)).hom ≫ (εm ⊵ᵣ ihom.obj y) ≫ εy :=
        actionHomRight_internalHomAct_counit adj y
      have hmid : (εm ⊵ᵣ ihom.obj x) ≫ (m ⊴ᵣ ghom) ≫ εy =
          ((m ⊙ᵣ ihom.obj m) ⊴ᵣ ghom) ≫ (εm ⊵ᵣ ihom.obj y) ≫ εy := by
        rw [← Category.assoc, ← action_exchange εm ghom, Category.assoc]
      have hg : ihom.obj m ◁ ghom ≫ internalHomAct adj y = internalHomAct adj x ≫ ghom :=
        g.isModHom.smul_hom.symm
      rw [hq_eq, Category.assoc, Category.assoc, reassoc_of% hcmp, hmid, reassoc_of% hwr, ← hint,
        ← Category.assoc (m ⊴ᵣ u), ← actionHomRight_comp, ← Category.assoc (m ⊴ᵣ _),
        ← actionHomRight_comp, Category.assoc u, hg, ← Category.assoc u, hu_act, zero_comp]
      change (actionLeft C m).map (0 : ihom.obj x ⟶ ihom.obj y) ≫ εy = 0
      rw [(actionLeft C m).map_zero, zero_comp]
    have hp_sub : εx ≫ f = (m ⊴ᵣ ghom) ≫ εy - q ≫ (m ⊴ᵣ ghom) ≫ εy := by
      dsimp only [q, f]; simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc,
        sub_sub_cancel]
    rw [hp_sub, hq_kill, sub_zero]

/-- Under the indecomposability hypotheses, Ostrik's comparison functor
`ostrikComparison adj : M ⥤ Mod C (internalEndMon adj).X` is faithful. -/
theorem ostrikComparison_faithful [Abelian M] [TauCeti.IsFiniteSemisimpleCategory M]
    [IsIndecomposableRightModuleCategory C M] (hm : ¬ IsZero m)
    (adj : actionLeft C m ⊣ ihom) : (ostrikComparison adj).Faithful :=
  let _ := ihom_faithful_of_isIndecomposable hm adj
  ⟨fun h ↦ ihom.map_injective (congrArg Mod.Hom.hom h)⟩

/-- Under the indecomposability hypotheses of part (b), Ostrik's comparison functor
`ostrikComparison adj : M ⥤ Mod C (internalEndMon adj).X` reflects isomorphisms. -/
theorem ostrikComparison_reflectsIsomorphisms_of_isIndecomposable [Abelian M]
    [TauCeti.IsFiniteSemisimpleCategory M] [IsIndecomposableRightModuleCategory C M]
    (hm : ¬ IsZero m) (adj : actionLeft C m ⊣ ihom) :
    (ostrikComparison adj).ReflectsIsomorphisms := by
  let _ := ihom_reflectsIsomorphisms_of_isIndecomposable hm adj
  refine ⟨fun {x y} f hf ↦ ?_⟩
  have h1 : IsIso ((ostrikComparison adj ⋙ Mod.forget (internalEndMon adj).X).map f) :=
    (Mod.forget (internalEndMon adj).X).map_isIso ((ostrikComparison adj).map f)
  have h2 : IsIso (ihom.map f) :=
    ((NatIso.isIso_map_iff (ostrikComparisonCompForgetIso adj) f)).mp h1
  exact isIso_of_reflects_iso f ihom

private lemma mod_bar_isColimit [LeftRigidCategory C] (A : Mon C) (N : Mod C A.X) :
    let F₀ : (TauCeti.freeMod A.X).obj (A.X ⊗ N.X) ⟶ (TauCeti.freeMod A.X).obj N.X :=
      (TauCeti.freeMod A.X).map γ[A.X, N.X]
    let F₁ : (TauCeti.freeMod A.X).obj (A.X ⊗ N.X) ⟶ (TauCeti.freeMod A.X).obj N.X :=
      TauCeti.freeModDesc A.X ((TauCeti.freeMod A.X).obj N.X) (𝟙 (A.X ⊗ N.X))
    let π : (TauCeti.freeMod A.X).obj N.X ⟶ N := TauCeti.freeModDesc A.X N (𝟙 N.X)
    ∃ (h : F₀ ≫ π = F₁ ≫ π), Nonempty (IsColimit (Cofork.ofπ π h)) := by
  intro F₀ F₁ π
  have h : F₀ ≫ π = F₁ ≫ π := TauCeti.freeMod_hom_ext A.X <| by
    simp [F₀, F₁, π, TauCeti.freeMod_map_desc, TauCeti.freeModDesc_comp]
  refine ⟨h, ⟨Mod.isColimitOfForget (parallelPair F₀ F₁) (Cofork.ofπ π h) ?_⟩⟩
  refine IsColimit.mk (fun s ↦ TauCeti.freeModι A.X N.X ≫ s.ι.app WalkingParallelPair.one)
    (fun s j ↦ ?_) (fun s k hk ↦ ?_)
  · let s0 : A.X ⊗ (A.X ⊗ N.X) ⟶ s.pt := s.ι.app WalkingParallelPair.zero
    let s1 : A.X ⊗ N.X ⟶ s.pt := s.ι.app WalkingParallelPair.one
    have hw0 : (A.X ◁ γ[A.X, N.X]) ≫ s1 = s0 := s.w WalkingParallelPairHom.left
    have hw1 : F₁.hom ≫ s1 = s0 := s.w WalkingParallelPairHom.right
    have hπhom : π.hom = γ[A.X, N.X] := by
      have h0 := TauCeti.freeModDesc_hom A.X N (𝟙 N.X)
      rwa [whiskerLeft_id, Category.id_comp] at h0
    have hπ : π.hom ≫ TauCeti.freeModι A.X N.X ≫ s1 = s1 := by
      have hι0 : γ[A.X, N.X] ≫ TauCeti.freeModι A.X N.X =
          TauCeti.freeModι A.X (A.X ⊗ N.X) ≫ F₀.hom := TauCeti.freeModι_naturality A.X γ[A.X, N.X]
      have hF1 : TauCeti.freeModι A.X (A.X ⊗ N.X) ≫ F₁.hom = 𝟙 (A.X ⊗ N.X) :=
        TauCeti.freeModι_desc A.X ((TauCeti.freeMod A.X).obj N.X) (𝟙 _)
      have hF0 : F₀.hom ≫ s1 = s0 := hw0
      rw [hπhom, ← Category.assoc, hι0, Category.assoc, hF0, ← hw1, ← Category.assoc, hF1,
        Category.id_comp]
    cases j with
    | zero =>
      change (F₀.hom ≫ π.hom) ≫ TauCeti.freeModι A.X N.X ≫ s1 = s0
      rw [Category.assoc, hπ]; exact hw0
    | one => exact hπ
  · let k' : N.X ⟶ s.pt := k
    have hι : TauCeti.freeModι A.X N.X ≫ (π.hom : A.X ⊗ N.X ⟶ N.X) = 𝟙 N.X :=
      TauCeti.freeModι_desc A.X N (𝟙 N.X)
    calc k' = (TauCeti.freeModι A.X N.X ≫ (π.hom : A.X ⊗ N.X ⟶ N.X)) ≫ k' := by
          rw [hι, Category.id_comp]
      _ = TauCeti.freeModι A.X N.X ≫ (π.hom : A.X ⊗ N.X ⟶ N.X) ≫ k' := Category.assoc _ _ _
      _ = TauCeti.freeModι A.X N.X ≫ s.ι.app WalkingParallelPair.one :=
          congrArg (TauCeti.freeModι A.X N.X ≫ ·) (hk WalkingParallelPair.one)

/-- **Ostrik's comparison functor is essentially surjective** in arbitrary characteristic (without
any separability assumption on `internalEndMon adj`), whenever `C` is left-rigid abelian and `M`
is finite semisimple abelian indecomposable with `¬ IsZero m`. -/
theorem ostrikComparison_essSurj [Abelian C] [LeftRigidCategory C] [Abelian M]
    [TauCeti.IsFiniteSemisimpleCategory M] [(actionLeft C m).Additive]
    [IsIndecomposableRightModuleCategory C M] (hm : ¬ IsZero m)
    (adj : actionLeft C m ⊣ ihom) : (ostrikComparison adj).EssSurj where
  mem_essImage N := by
    let A := internalEndMon adj; let K := ostrikComparison adj
    let _ := ostrikComparison_full hm adj; let _ := ostrikComparison_faithful hm adj
    let _ := ihom_preservesFiniteColimits_of_isFiniteSemisimple adj
    let _ : PreservesColimitsOfShape WalkingParallelPair (K ⋙ Mod.forget A.X) :=
      preservesColimitsOfShape_of_natIso (ostrikComparisonCompForgetIso adj).symm
    let _ : ReflectsColimitsOfShape WalkingParallelPair (Mod.forget (D := C) A.X) :=
      reflectsColimitsOfShapeOfCreatesColimitsOfShape (Mod.forget (D := C) A.X)
    let F₀ := (TauCeti.freeMod A.X).map γ[A.X, N.X]
    let F₁ := TauCeti.freeModDesc A.X ((TauCeti.freeMod A.X).obj N.X) (𝟙 (A.X ⊗ N.X))
    obtain ⟨_, ⟨hcMod⟩⟩ := mod_bar_isColimit A N
    let e := ostrikFreeComparisonNatIso adj
    let q₀ := K.preimage (e.inv.app (A.X ⊗ N.X) ≫ F₀ ≫ e.hom.app N.X)
    let q₁ := K.preimage (e.inv.app (A.X ⊗ N.X) ≫ F₁ ≫ e.hom.app N.X)
    let _ : PreservesColimit (parallelPair q₀ q₁) K :=
      preservesColimit_of_reflects_of_preserves K (Mod.forget (D := C) A.X)
    let dIso : parallelPair q₀ q₁ ⋙ K ≅ parallelPair F₀ F₁ :=
      parallelPair.ext (e.symm.app (A.X ⊗ N.X)) (e.symm.app N.X)
        (by change K.map q₀ ≫ e.inv.app N.X = _; rw [K.map_preimage, Category.assoc, Category.assoc,
              e.hom_inv_id_app, Category.comp_id]; rfl)
        (by change K.map q₁ ≫ e.inv.app N.X = _; rw [K.map_preimage, Category.assoc, Category.assoc,
              e.hom_inv_id_app, Category.comp_id]; rfl)
    have hcK := (IsColimit.precomposeInvEquiv dIso _).2
      (isColimitOfPreserves K (colimit.isColimit (parallelPair q₀ q₁)))
    exact ⟨colimit (parallelPair q₀ q₁), ⟨hcK.coconePointUniqueUpToIso hcMod⟩⟩

/-- **Ostrik's Reconstruction Theorem** (unconditional in arbitrary characteristic): when `C` is a
left-rigid abelian monoidal category acting additively on the right on a finite semisimple abelian
indecomposable category `M` with `hm : ¬ IsZero m` and `adj : actionLeft C m ⊣ ihom`, Ostrik's
comparison functor `ostrikComparison adj : M ⥤ Mod C (internalEndMon adj).X` is an equivalence
of categories. -/
theorem isEquivalence_ostrikComparison [Abelian C] [LeftRigidCategory C] [Abelian M]
    [TauCeti.IsFiniteSemisimpleCategory M] [(actionLeft C m).Additive]
    [IsIndecomposableRightModuleCategory C M] (hm : ¬ IsZero m)
    (adj : actionLeft C m ⊣ ihom) : (ostrikComparison adj).IsEquivalence :=
  Functor.IsEquivalence.mk (ostrikComparison_faithful hm adj) (ostrikComparison_full hm adj)
    (ostrikComparison_essSurj hm adj)

/-- Bundled equivalence `M ≌ Mod C (internalEndMon adj).X` from Ostrik's reconstruction theorem. -/
def ostrikEquiv [Abelian C] [LeftRigidCategory C] [Abelian M]
    [TauCeti.IsFiniteSemisimpleCategory M] [(actionLeft C m).Additive]
    [IsIndecomposableRightModuleCategory C M] (hm : ¬ IsZero m)
    (adj : actionLeft C m ⊣ ihom) : M ≌ Mod C (internalEndMon adj).X :=
  let _ := isEquivalence_ostrikComparison hm adj
  (ostrikComparison adj).asEquivalence

/-- The forward functor of `ostrikEquiv` is `ostrikComparison adj`. -/
@[simp, grind =]
theorem ostrikEquiv_functor [Abelian C] [LeftRigidCategory C] [Abelian M]
    [TauCeti.IsFiniteSemisimpleCategory M] [(actionLeft C m).Additive]
    [IsIndecomposableRightModuleCategory C M] (hm : ¬ IsZero m)
    (adj : actionLeft C m ⊣ ihom) :
    (ostrikEquiv hm adj).functor = ostrikComparison adj := (rfl)

private def internalEndLinearEquiv (k : Type*) [Field k]
    [Preadditive C] [Linear k C]
    [Preadditive M] [Linear k M] [(actionLeft C m).Additive] [(actionLeft C m).Linear k]
    (adj : actionLeft C m ⊣ ihom) : (𝟙_ C ⟶ ihom.obj m) ≃ₗ[k] (m ⟶ m) :=
  let εm : m ⊙ᵣ ihom.obj m ⟶ m := adj.counit.app m
  have hsym (u : 𝟙_ C ⟶ ihom.obj m) : (adj.homEquiv (𝟙_ C) m).symm u = (m ⊴ᵣ u) ≫ εm := rfl
  { toFun := fun f ↦ (ρᵣ m).inv ≫ (adj.homEquiv (𝟙_ C) m).symm f
    invFun := fun g ↦ adj.homEquiv (𝟙_ C) m ((ρᵣ m).hom ≫ g)
    left_inv := fun f ↦ by
      dsimp only
      let v : m ⊙ᵣ 𝟙_ C ⟶ m := (adj.homEquiv (𝟙_ C) m).symm f
      have h1 : (ρᵣ m).hom ≫ ((ρᵣ m).inv ≫ v) = v := by
        rw [← Category.assoc (ρᵣ m).hom (ρᵣ m).inv v, (ρᵣ m).hom_inv_id, Category.id_comp]
      exact (congrArg (adj.homEquiv (𝟙_ C) m) h1).trans
        ((adj.homEquiv (𝟙_ C) m).apply_symm_apply f)
    right_inv := fun g ↦ by
      dsimp only
      have h1 : (adj.homEquiv (𝟙_ C) m).symm (adj.homEquiv (𝟙_ C) m ((ρᵣ m).hom ≫ g)) =
          ((ρᵣ m).hom ≫ g : m ⊙ᵣ 𝟙_ C ⟶ m) := (adj.homEquiv (𝟙_ C) m).symm_apply_apply _
      rw [h1, ← Category.assoc, (ρᵣ m).inv_hom_id, Category.id_comp]
    map_add' := fun f₁ f₂ ↦ by
      have ha : m ⊴ᵣ (f₁ + f₂) = m ⊴ᵣ f₁ + m ⊴ᵣ f₂ := (actionLeft C m).map_add
      rw [hsym (f₁ + f₂), ha, Preadditive.add_comp, Preadditive.comp_add, ← hsym f₁, ← hsym f₂]
    map_smul' := fun r f ↦ by
      have hs : m ⊴ᵣ (r • f) = r • (m ⊴ᵣ f) := (actionLeft C m).map_smul r f
      rw [hsym (r • f), hs, Linear.smul_comp, Linear.comp_smul, ← hsym f]; rfl }

/-- Over a field `k`, `(internalEndMon adj).X` is connected (`IsConnectedMonObj k`) if and only
if `Module.finrank k (m ⟶ m) = 1`. -/
theorem isConnectedMonObj_internalEndMon_iff (k : Type*) [Field k]
    [Preadditive C] [MonoidalPreadditive C] [Linear k C]
    [Preadditive M] [Linear k M] [(actionLeft C m).Additive] [(actionLeft C m).Linear k]
    (adj : actionLeft C m ⊣ ihom) [FiniteDimensional k (𝟙_ C ⟶ (internalEndMon adj).X)] :
    IsConnectedMonObj k (internalEndMon adj).X ↔ Module.finrank k (m ⟶ m) = 1 := by
  rw [isConnectedMonObj_iff_finrank_eq_one, internalEndMon_X,
    (internalEndLinearEquiv k adj).finrank_eq]

/-- Over an algebraically closed field `k`, when `M` is finite semisimple abelian,
`(internalEndMon adj).X` is connected if and only if `m` is simple in `M`. -/
theorem isConnectedMonObj_internalEndMon_iff_simple (k : Type*) [Field k] [IsAlgClosed k]
    [Preadditive C] [MonoidalPreadditive C] [Linear k C]
    [Abelian M] [TauCeti.IsFiniteSemisimpleCategory M] [Linear k M]
    [(actionLeft C m).Additive] [(actionLeft C m).Linear k]
    (adj : actionLeft C m ⊣ ihom) [FiniteDimensional k (𝟙_ C ⟶ (internalEndMon adj).X)] :
    IsConnectedMonObj k (internalEndMon adj).X ↔ Simple m := by
  have : FiniteDimensional k (𝟙_ C ⟶ ihom.obj m) := internalEndMon_X adj ▸ inferInstance
  have : FiniteDimensional k (m ⟶ m) := (internalEndLinearEquiv k adj).finiteDimensional
  rw [isConnectedMonObj_internalEndMon_iff k adj]
  exact ⟨fun h ↦ simple_of_finrank_end_eq_one k m h, fun _ ↦ finrank_endomorphism_simple_eq_one k m⟩

/-- Conditional separability: `internalEndMon adj` is separable whenever `Bimod.mulHom` splits. -/
theorem isSeparableMonObj_internalEndMon_of_isSplitEpi (adj : actionLeft C m ⊣ ihom)
    [IsSplitEpi (PaperLib.CategoryTheory.Bimod.mulHom (internalEndMon adj))] :
    PaperLib.CategoryTheory.IsSeparableMonObj (internalEndMon adj).X :=
  (PaperLib.CategoryTheory.isSeparableMonObj_iff_isSplitEpi_mulHom
    (internalEndMon adj)).mpr inferInstance

/-- Conditional separability from bimodule semisimplicity: if the bimodule category
`Bimod (internalEndMon adj) (internalEndMon adj)` is abelian and finite semisimple, then
`(internalEndMon adj).X` is a separable algebra object. -/
theorem isSeparableMonObj_internalEndMon_of_isFiniteSemisimple_bimod
    (adj : actionLeft C m ⊣ ihom)
    [Abelian (Bimod (internalEndMon adj) (internalEndMon adj))]
    [TauCeti.IsFiniteSemisimpleCategory (Bimod (internalEndMon adj) (internalEndMon adj))] :
    PaperLib.CategoryTheory.IsSeparableMonObj (internalEndMon adj).X := by
  let A := internalEndMon adj
  have hepiC : Epi μ[A.X] := ⟨fun g h hgh ↦ by
    have hs : ((λ_ A.X).inv ≫ η[A.X] ▷ A.X) ≫ μ[A.X] = 𝟙 A.X := by simp
    rw [← Category.id_comp g, ← Category.id_comp h, ← hs]; simp only [Category.assoc, hgh]⟩
  have hepi : Epi (PaperLib.CategoryTheory.Bimod.mulHom A) := ⟨fun {Z} g h hgh ↦
    Bimod.Hom.ext <| hepiC.left_cancellation g.hom h.hom (congrArg Bimod.Hom.hom hgh)⟩
  have _ : IsSplitEpi (PaperLib.CategoryTheory.Bimod.mulHom A) :=
    isSplitEpi_of_epi_of_isFiniteSemisimple (PaperLib.CategoryTheory.Bimod.mulHom A)
  exact isSeparableMonObj_internalEndMon_of_isSplitEpi adj

end OstrikComparisonEquivalence

section SelfActionInstances

/-- For the regular right self-action of a monoidal preadditive category `C` on itself, each left
action functor `actionLeft C X` is additive. -/
scoped instance instAdditiveActionLeftSelf {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] (X : C) :
    (actionLeft C X).Additive :=
  inferInstanceAs ((tensorLeft X).Additive)

/-- For the regular right self-action of a monoidal `R`-linear category `C` on itself, each left
action functor `actionLeft C X` is `R`-linear. -/
scoped instance instLinearActionLeftSelf {R : Type*} [Semiring R]
    {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [Linear R C]
    [MonoidalPreadditive C] [MonoidalLinear R C] (X : C) :
    (actionLeft C X).Linear R :=
  inferInstanceAs ((tensorLeft X).Linear R)

end SelfActionInstances

section OstrikFGModuleWitness

open CategoryTheory MonoidalCategory

/-- For any field `k`, the canonical self-action of `FGModuleCat.{u} k` is an indecomposable right
module category. -/
instance instIsIndecomposableRightModuleCategoryFGModuleCat (k : Type u) [Field k] :
    IsIndecomposableRightModuleCategory (FGModuleCat.{u} k) (FGModuleCat.{u} k) where
  exists_not_isZero := ⟨FGModuleCat.of k k, fun hZ ↦
    one_ne_zero (congrArg (fun f : FGModuleCat.of k k ⟶ FGModuleCat.of k k ↦ f.hom.hom (1 : k))
      (hZ.eq_of_src (𝟙 _) 0))⟩
  exists_hom_ne_zero x y hx hy := by
    have hpos : 0 < Module.finrank k x := Nat.pos_of_ne_zero fun h0 ↦ hx <|
      (Limits.IsZero.iff_id_eq_zero x).mpr (FGModuleCat.hom_ext <| LinearMap.ext fun v ↦
        @Subsingleton.elim x (Module.finrank_zero_iff.mp h0) v 0)
    obtain ⟨w, hw⟩ : ∃ w : y, w ≠ 0 := by
      by_contra! hw
      exact hy ((Limits.IsZero.iff_id_eq_zero y).mpr (FGModuleCat.hom_ext <| LinearMap.ext hw))
    let bx := Module.finBasis k x; let φ : x →ₗ[k] k := bx.coord ⟨0, hpos⟩
    let L : (x ⊗ y : FGModuleCat.{u} k) →ₗ[k] y := TensorProduct.lift
      { toFun := fun a ↦ φ a • LinearMap.id
        map_add' := fun _ _ ↦ by ext; simp [add_smul]
        map_smul' := fun _ _ ↦ by ext; simp [mul_smul] }
    refine ⟨y, FGModuleCat.ofHom L, fun hf0 ↦ hw ?_⟩
    have hval := LinearMap.congr_fun
      (congrArg (fun m : x ⊗ y ⟶ y ↦ (m.hom.hom : _ →ₗ[k] y)) hf0) (bx ⟨0, hpos⟩ ⊗ₜ[k] w)
    have h1 : L (bx ⟨0, hpos⟩ ⊗ₜ[k] w) = w := by dsimp [L]; rw [TensorProduct.lift.tmul]; simp [φ]
    exact h1.symm.trans hval

/-- For any field `k` and group `G`, the canonical self-action of `FDRep.{u, v} k G` is an
indecomposable right module category. -/
instance instIsIndecomposableRightModuleCategoryFDRep (k : Type u) [Field k] (G : Type v)
    [Group G] : IsIndecomposableRightModuleCategory (FDRep.{u, v} k G) (FDRep.{u, v} k G) where
  exists_not_isZero := ⟨𝟙_ (FDRep.{u, v} k G), fun hZ ↦
    one_ne_zero (congrArg (fun f : 𝟙_ (FDRep.{u, v} k G) ⟶ 𝟙_ (FDRep.{u, v} k G) ↦
      f.hom.hom.hom (1 : k)) (hZ.eq_of_src (𝟙 _) 0))⟩
  exists_hom_ne_zero x y hx hy := by
    let dx : FDRep.{u, v} k G := ᘁx
    let X : FDRep.{u, v} k G := dx ⊗ y
    let f : x ⊙ᵣ X ⟶ y := (α_ x dx y).inv ≫ (ε_ dx x ▷ y) ≫ (λ_ y).hom
    refine ⟨X, f, fun hf0 ↦ ?_⟩
    have hεy : (ε_ dx x ▷ y) ≫ (λ_ y).hom = 0 := by
      have h := congrArg (fun k ↦ (α_ x dx y).hom ≫ k) hf0
      simp only [f, Iso.hom_inv_id_assoc, comp_zero] at h
      exact h
    have hx_id : (ρ_ x).inv ≫ (x ◁ η_ dx x) ≫ (α_ x dx x).inv ≫ (ε_ dx x ▷ x) ≫
        (λ_ x).hom = 𝟙 x := by
      rw [ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    have hx_nonzero : (ε_ dx x : x ⊗ dx ⟶ 𝟙_ (FDRep.{u, v} k G)) ≠ 0 := by
      intro h0
      have := hx_id
      rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero, comp_zero,
        comp_zero] at this
      exact hx ((Limits.IsZero.iff_id_eq_zero x).mpr this.symm)
    obtain ⟨w, hw⟩ : ∃ w : y, w ≠ 0 := by
      by_contra! hw
      exact hy ((Limits.IsZero.iff_id_eq_zero y).mpr (by
        ext1; apply FGModuleCat.hom_ext; ext z; exact hw z))
    obtain ⟨u, hu⟩ : ∃ u : (x ⊗ dx : FDRep.{u, v} k G), (ε_ dx x).hom.hom.hom u ≠ 0 := by
      by_contra! hu; apply hx_nonzero
      ext1; apply FGModuleCat.hom_ext; ext z; exact hu z
    have hval := LinearMap.congr_fun
      (congrArg (fun m : (x ⊗ dx) ⊗ y ⟶ y ↦ (m.hom.hom.hom : _ →ₗ[k] _)) hεy) (u ⊗ₜ[k] w)
    have h1 : (((ε_ dx x ▷ y) ≫ (λ_ y).hom).hom.hom.hom : _ →ₗ[k] _) (u ⊗ₜ[k] w) =
        ((ε_ dx x).hom.hom.hom u : k) • w := by
      change (λ_ y.V.obj).hom.hom (((ε_ dx x).hom.hom.hom.rTensor y.V.obj) (u ⊗ₜ[k] w)) = _
      rw [LinearMap.rTensor_tmul]
      exact (TensorProduct.lid k y).symm.injective (by simp)
    rw [h1] at hval
    have h0 : ((0 : (x ⊗ dx) ⊗ y ⟶ y).hom.hom.hom) (u ⊗ₜ[k] w) = 0 := rfl
    rw [h0] at hval
    rcases smul_eq_zero.mp hval with h1' | h2'
    · exact hu h1'
    · exact hw h2'

/-- The canonical self-action of `FGModuleCat.{0} ℚ` is an indecomposable right module category. -/
theorem isIndecomposableRightModuleCategory_fgModuleCat_rat :
    IsIndecomposableRightModuleCategory (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) :=
  inferInstance

/-- Non-degenerate Ostrik reconstruction witness on the self-action of `FGModuleCat.{0} ℚ` at
`m = FGModuleCat.of ℚ ℚ`. -/
def ostrikEquivFgModuleCatRat :
    let m : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
    let adj : actionLeft (FGModuleCat.{0} ℚ) m ⊣ tensorLeft (ᘁm) := tensorLeftAdjunction (ᘁm) m
    FGModuleCat.{0} ℚ ≌ Mod (FGModuleCat.{0} ℚ) (internalEndMon adj).X :=
  let m : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
  let adj : actionLeft (FGModuleCat.{0} ℚ) m ⊣ tensorLeft (ᘁm) := tensorLeftAdjunction (ᘁm) m
  have hm : ¬ IsZero m := fun hZ ↦
    one_ne_zero (congrArg (fun f : m ⟶ m ↦ f.hom.hom (1 : ℚ)) (hZ.eq_of_src (𝟙 _) 0))
  ostrikEquiv hm adj

/-- The internal endomorphism monoid of `m = FGModuleCat.of ℚ ℚ` is connected
(`IsConnectedMonObj`). -/
theorem isConnectedMonObj_internalEndMon_fgModuleCat_rat :
    let m : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
    let adj : actionLeft (FGModuleCat.{0} ℚ) m ⊣ tensorLeft (ᘁm) := tensorLeftAdjunction (ᘁm) m
    IsConnectedMonObj ℚ (internalEndMon adj).X := by
  intro m adj
  rw [isConnectedMonObj_internalEndMon_iff ℚ adj]
  have e : (m ⟶ m) ≃ₗ[ℚ] ℚ :=
    { toFun := fun f ↦ f.hom.hom (1 : ℚ)
      invFun := fun q ↦ FGModuleCat.ofHom (q • LinearMap.id)
      left_inv := fun f ↦ FGModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
        change (f.hom.hom 1 • LinearMap.id) q = f.hom.hom q
        rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_comm, ← smul_eq_mul,
          ← LinearMap.map_smul]; simp
      right_inv := fun q ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

private def fdRepZModTwoSignRep : Representation ℚ (Multiplicative (ZMod 2)) ℚ where
  toFun g := (if g.toAdd = 0 then (1 : ℚ) else -1) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
  map_one' := by ext; simp
  map_mul' g h := by
    apply LinearMap.ext; intro x
    have hmul : ∀ a b : ZMod 2,
        (if a + b = 0 then (1 : ℚ) else -1) =
          (if a = 0 then (1 : ℚ) else -1) * (if b = 0 then (1 : ℚ) else -1) := by
      intro a b; fin_cases a <;> fin_cases b <;> simp (config := {decide := true})
    change ((if (g * h).toAdd = 0 then (1 : ℚ) else -1) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) x =
      ((if g.toAdd = 0 then (1 : ℚ) else -1) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
        (((if h.toAdd = 0 then (1 : ℚ) else -1) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) x)
    rw [toAdd_mul, hmul g.toAdd h.toAdd]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_assoc]

/-- The 1-dimensional sign representation of `Multiplicative (ZMod 2)` over `ℚ`. -/
def fdRepZModTwoSign : FDRep.{0, 0} ℚ (Multiplicative (ZMod 2)) :=
  FDRep.of fdRepZModTwoSignRep

/-- The sign representation `fdRepZModTwoSign` is simple in
`FDRep.{0, 0} ℚ (Multiplicative (ZMod 2))`. -/
theorem simple_fdRepZModTwoSign : Simple fdRepZModTwoSign := by
  refine simple_of_finrank_end_eq_one ℚ fdRepZModTwoSign ?_
  have e : (fdRepZModTwoSign ⟶ fdRepZModTwoSign) ≃ₗ[ℚ] ℚ :=
    { toFun := fun φ ↦ φ.hom.hom.hom (1 : ℚ)
      invFun := fun q ↦
        { hom := FGModuleCat.ofHom (q • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
          comm := fun g ↦ by
            apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
            let x' : ℚ := x
            change (q • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) ((fdRepZModTwoSignRep g) x') =
              (fdRepZModTwoSignRep g) ((q • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) x')
            dsimp [fdRepZModTwoSignRep]; exact mul_left_comm _ _ _ }
      left_inv := fun φ ↦ by
        ext1; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
        let x' : ℚ := x
        have hx : x' = x' • (1 : ℚ) := (mul_one x').symm
        let f : ℚ →ₗ[ℚ] ℚ := φ.hom.hom.hom
        change (f (1 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) x' = f x'
        rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_comm]
        conv_rhs => rw [hx, LinearMap.map_smul, smul_eq_mul]
      right_inv := fun q ↦ by
        change (q • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) (1 : ℚ) = q; simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

/-- The trivial and sign representations in `FDRep.{0, 0} ℚ (Multiplicative (ZMod 2))` are
non-isomorphic simple objects, witnessing that `FDRep.{0, 0} ℚ (Multiplicative (ZMod 2))` has
multiple simple isomorphism classes. -/
theorem not_nonempty_iso_tensorUnit_fdRepZModTwoSign :
    IsEmpty (𝟙_ (FDRep.{0, 0} ℚ (Multiplicative (ZMod 2))) ≅ fdRepZModTwoSign) := by
  refine ⟨fun e ↦ ?_⟩
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have h1 : (𝟙_ (FDRep.{0, 0} ℚ (Multiplicative (ZMod 2)))).ρ g = LinearMap.id :=
    FDRep.tensorUnit_ρ g
  have hcomm := FDRep.hom_hom_hom_comm e.hom g
  have hneq := LinearMap.congr_fun hcomm (1 : ℚ)
  let c : ℚ := e.hom.hom.hom.hom (1 : ℚ)
  have he : c ≠ 0 := by
    intro h0
    have hinv := LinearMap.congr_fun
      (congrArg (fun k : 𝟙_ (FDRep.{0, 0} ℚ (Multiplicative (ZMod 2))) ⟶
          𝟙_ (FDRep.{0, 0} ℚ (Multiplicative (ZMod 2))) ↦ k.hom.hom.hom) e.hom_inv_id)
      (1 : ℚ)
    have hinv' : (e.inv.hom.hom.hom : ↥fdRepZModTwoSign →ₗ[ℚ] ℚ)
        ((e.hom.hom.hom.hom : ℚ →ₗ[ℚ] ↥fdRepZModTwoSign) (1 : ℚ)) = (1 : ℚ) := hinv
    have hzero' : (e.hom.hom.hom.hom : ℚ →ₗ[ℚ] ↥fdRepZModTwoSign) (1 : ℚ) = 0 := h0
    rw [hzero', map_zero] at hinv'
    exact (one_ne_zero : (1 : ℚ) ≠ 0) hinv'.symm
  have hlhs : (e.hom.hom.hom.hom ∘ₗ
      (𝟙_ (FDRep.{0, 0} ℚ (Multiplicative (ZMod 2)))).ρ g) (1 : ℚ) = c := by
    rw [LinearMap.comp_apply, h1, LinearMap.id_apply]
  have hrhs : (fdRepZModTwoSign.ρ g ∘ₗ e.hom.hom.hom.hom) (1 : ℚ) = -c := by
    change fdRepZModTwoSignRep g c = -c
    simp [fdRepZModTwoSignRep, g]
  have hc : c = -c := (hlhs.symm.trans hneq).trans hrhs
  have hzero : (2 : ℚ) * c = 0 := by
    rw [two_mul]; nth_rw 2 [hc]; exact add_neg_cancel c
  exact he ((mul_eq_zero.mp hzero).resolve_left two_ne_zero)

/-- Non-degenerate Ostrik reconstruction witness on the multi-simple fusion category
`FDRep.{0, 0} ℚ (Multiplicative (ZMod 2))` acting on itself at `m = 𝟙_ _`. -/
def ostrikEquivFdRepRatZModTwo :
    let m : FDRep.{0, 0} ℚ (Multiplicative (ZMod 2)) :=
      𝟙_ (FDRep.{0, 0} ℚ (Multiplicative (ZMod 2)))
    let adj : actionLeft (FDRep.{0, 0} ℚ (Multiplicative (ZMod 2))) m ⊣ tensorLeft (ᘁm) :=
      tensorLeftAdjunction (ᘁm) m
    FDRep.{0, 0} ℚ (Multiplicative (ZMod 2)) ≌
      Mod (FDRep.{0, 0} ℚ (Multiplicative (ZMod 2))) (internalEndMon adj).X :=
  let m : FDRep.{0, 0} ℚ (Multiplicative (ZMod 2)) :=
    𝟙_ (FDRep.{0, 0} ℚ (Multiplicative (ZMod 2)))
  let adj : actionLeft (FDRep.{0, 0} ℚ (Multiplicative (ZMod 2))) m ⊣ tensorLeft (ᘁm) :=
    tensorLeftAdjunction (ᘁm) m
  have hm : ¬ IsZero m := fun hZ ↦
    one_ne_zero (congrArg (fun f : m ⟶ m ↦ f.hom.hom.hom (1 : ℚ)) (hZ.eq_of_src (𝟙 _) 0))
  ostrikEquiv hm adj

/-- The internal endomorphism monoid of `m = 𝟙_ (FDRep.{0, 0} ℚ (Multiplicative (ZMod 2)))` is
connected (`IsConnectedMonObj`). -/
theorem isConnectedMonObj_internalEndMon_fdRep_rat_zmodTwo :
    let m : FDRep.{0, 0} ℚ (Multiplicative (ZMod 2)) :=
      𝟙_ (FDRep.{0, 0} ℚ (Multiplicative (ZMod 2)))
    let adj : actionLeft (FDRep.{0, 0} ℚ (Multiplicative (ZMod 2))) m ⊣ tensorLeft (ᘁm) :=
      tensorLeftAdjunction (ᘁm) m
    IsConnectedMonObj ℚ (internalEndMon adj).X := by
  intro m adj
  rw [isConnectedMonObj_internalEndMon_iff ℚ adj]
  have e : (m ⟶ m) ≃ₗ[ℚ] ℚ :=
    { toFun := fun f ↦ f.hom.hom.hom (1 : ℚ)
      invFun := fun q ↦ q • 𝟙 m
      left_inv := fun f ↦ by
        ext1; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
        let x' : ℚ := x
        have hx : x' = x' • (1 : ℚ) := (mul_one x').symm
        let g : ℚ →ₗ[ℚ] ℚ := f.hom.hom.hom
        let q : ℚ := g (1 : ℚ)
        change (q • 𝟙 m).hom.hom.hom x' = g x'
        have hl : (q • 𝟙 m).hom.hom.hom x' = q * x' := by
          change q • (𝟙 m.V : m.V ⟶ m.V).hom.hom x' = q * x'
          simp [smul_eq_mul]
        have hr : g x' = x' * q := by
          conv_lhs => rw [hx, LinearMap.map_smul, smul_eq_mul]
        exact hl.trans (mul_comm q x' |>.trans hr.symm)
      right_inv := fun q ↦ by
        change q • (𝟙 m.V : m.V ⟶ m.V).hom.hom (1 : ℚ) = q
        simp [smul_eq_mul]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

end OstrikFGModuleWitness

end CategoryTheory.MonoidalCategory.MonoidalRightAction
