module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Set.Operations

import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Quot
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Prod
import Mathlib.Data.Set.Subset
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Basic

/-!
# Very-Well-Behaved Lenses, Constant-Complement Isomorphisms, and Rectangular Relations

This module develops the discrete type-theoretic theory of asymmetric state-view lenses
(`LensOptic`), their Foster--Greenwald--Moore--Pierce--Schmitt laws, their categorical and
monoidal algebra, the constant-complement representation theorem, and the factorization of
discrete-product rectangular relations and Cartesian rectangles.

## Main Definitions

* `PaperLib.Data.Prod.ProdLensComplement.LensOptic`: an asymmetric lens optic between a source
  type `S` and a view type `V`, consisting of `view : S → V` and `put : S → V → S`.
* `PaperLib.Data.Prod.ProdLensComplement.IsWellBehavedLens`: the `GetPut` and `PutGet` lens laws.
* `PaperLib.Data.Prod.ProdLensComplement.IsVeryWellBehavedLens`: the `GetPut`, `PutGet`, and
  `PutPut` laws.
* `PaperLib.Data.Prod.ProdLensComplement.LensOptic.id`, `comp`, `prod`, `fst`, `snd`, `ofEquiv`,
  `modify`: canonical lens combinators and view-update lifting.
* `PaperLib.Data.Prod.ProdLensComplement.LensOptic.complementRel`, `complementSetoid`,
  `complementQuotientEquiv`, `fiberEquiv`, `constantComplementEquiv`: canonical fiber
  transport, basepoint-free complement quotient decomposition, and basepoint-indexed product
  equivalence for a very-well-behaved lens.
* `PaperLib.Data.Prod.ProdLensComplement.IsRectangularRelation`, `IsCartesianRectangle`,
  `LensOptic.IsBoxSubset`: rectangular binary relations, Cartesian product subsets of `α × β`,
  and lens-saturated box subsets of `S`.

## Main Theorems

* `PaperLib.Data.Prod.ProdLensComplement.lawfulLens_iff_constantComplementProd`: a lens
  `L : LensOptic S V` is very-well-behaved if and only if there exist a complement type `C` and
  an equivalence `e : S ≃ V × C` identifying `L.view` with the first projection and `L.put` with
  updating the first coordinate while holding the complement fixed.
* `PaperLib.Data.Prod.ProdLensComplement.lawfulLens_complement_equiv`: when `V` is nonempty,
  any two constant-complement decompositions of the same lens have canonically equivalent
  complements.
* `PaperLib.Data.Prod.ProdLensComplement.isRectangularRelation_iff_exists_prod` and
  `PaperLib.Data.Prod.ProdLensComplement.rectangularRelation_factors_unique`: a binary relation
  is rectangular if and only if it factors as a Cartesian product `A × B`, uniquely when
  nonempty.
* `PaperLib.Data.Prod.ProdLensComplement.isCartesianRectangle_iff` and
  `PaperLib.Data.Prod.ProdLensComplement.isCartesianRectangle_iff_eq_fst_prod_snd`: a subset of
  `α × β` is a Cartesian rectangle if and only if it equals `(Prod.fst '' S) ×ˢ (Prod.snd '' S)`.
* `PaperLib.Data.Prod.ProdLensComplement.LensOptic.isBoxSubset_iff_exists_preimage_prod`: under
  a constant-complement decomposition, a subset of `S` is closed under `put`-mixing if and only
  if it is the preimage of a Cartesian rectangle.
* Concrete non-vacuity and sharpness witnesses, including strict separation between
  `IsWellBehavedLens` and `IsVeryWellBehavedLens`
  (`exists_wellBehaved_not_veryWellBehaved_lens`).

All results are proved under standard Lean axioms.
-/

namespace PaperLib.Data.Prod.ProdLensComplement

public section

universe u v w u' v' w₁ w₂

/-! ### Section 1: Lens Optics and the Lens Laws -/

/-- An asymmetric lens optic between a source type `S` and a view type `V`, consisting of a
getter `view` and a state updater `put`. -/
@[ext]
structure LensOptic (S : Type u) (V : Type v) where
  /-- Extracts the view from a source state. -/
  view : S → V
  /-- Updates the source state with a replacement view. -/
  put : S → V → S

/-- A lens is well-behaved if it satisfies the `GetPut` and `PutGet` laws. -/
def IsWellBehavedLens {S : Type u} {V : Type v} (L : LensOptic S V) : Prop :=
  (∀ s : S, L.put s (L.view s) = s) ∧
  (∀ (s : S) (v : V), L.view (L.put s v) = v)

/-- Definitional unfolding of `IsWellBehavedLens`. -/
theorem isWellBehavedLens_def {S : Type u} {V : Type v} (L : LensOptic S V) :
    IsWellBehavedLens L =
      ((∀ s : S, L.put s (L.view s) = s) ∧
       (∀ (s : S) (v : V), L.view (L.put s v) = v)) := by
  rfl

/-- Characterization of `IsWellBehavedLens` in terms of `GetPut` and `PutGet`. -/
theorem isWellBehavedLens_iff {S : Type u} {V : Type v} (L : LensOptic S V) :
    IsWellBehavedLens L ↔
      (∀ s : S, L.put s (L.view s) = s) ∧
      (∀ (s : S) (v : V), L.view (L.put s v) = v) :=
  Iff.rfl

/-- Extracts the `GetPut` law from a well-behaved lens. -/
theorem IsWellBehavedLens.getPut {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsWellBehavedLens L) (s : S) : L.put s (L.view s) = s :=
  hL.1 s

/-- Extracts the `PutGet` law from a well-behaved lens. -/
theorem IsWellBehavedLens.putGet {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsWellBehavedLens L) (s : S) (v : V) : L.view (L.put s v) = v :=
  hL.2 s v

/-- In a well-behaved lens, fixing the source state `s` makes `L.put s` injective. -/
theorem IsWellBehavedLens.put_injective_right {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsWellBehavedLens L) (s : S) : Function.Injective (L.put s) := by
  intro v₁ v₂ h
  have hview := congrArg L.view h
  simpa [hL.putGet s v₁, hL.putGet s v₂] using hview

/-- In a well-behaved lens with nonempty source type, `L.view` is surjective. -/
theorem IsWellBehavedLens.surjective_view {S : Type u} {V : Type v} {L : LensOptic S V}
    [Nonempty S] (hL : IsWellBehavedLens L) : Function.Surjective L.view := by
  intro v
  obtain ⟨s⟩ := ‹Nonempty S›
  exact ⟨L.put s v, hL.putGet s v⟩

/-- A lens is very-well-behaved if it satisfies the `GetPut`, `PutGet`, and `PutPut` laws. -/
def IsVeryWellBehavedLens {S : Type u} {V : Type v} (L : LensOptic S V) : Prop :=
  (∀ s : S, L.put s (L.view s) = s) ∧
  (∀ (s : S) (v : V), L.view (L.put s v) = v) ∧
  (∀ (s : S) (v₁ v₂ : V), L.put (L.put s v₁) v₂ = L.put s v₂)

/-- Definitional unfolding of `IsVeryWellBehavedLens`. -/
theorem isVeryWellBehavedLens_def {S : Type u} {V : Type v} (L : LensOptic S V) :
    IsVeryWellBehavedLens L =
      ((∀ s : S, L.put s (L.view s) = s) ∧
       (∀ (s : S) (v : V), L.view (L.put s v) = v) ∧
       (∀ (s : S) (v₁ v₂ : V), L.put (L.put s v₁) v₂ = L.put s v₂)) := by
  rfl

/-- Characterization of `IsVeryWellBehavedLens` via its three equational laws. -/
theorem isVeryWellBehavedLens_iff {S : Type u} {V : Type v} (L : LensOptic S V) :
    IsVeryWellBehavedLens L ↔
      (∀ s : S, L.put s (L.view s) = s) ∧
      (∀ (s : S) (v : V), L.view (L.put s v) = v) ∧
      (∀ (s : S) (v₁ v₂ : V), L.put (L.put s v₁) v₂ = L.put s v₂) :=
  Iff.rfl

/-- A lens is very-well-behaved iff it is well-behaved and satisfies `PutPut`. -/
theorem isVeryWellBehavedLens_iff_wellBehaved_and_putPut {S : Type u} {V : Type v}
    (L : LensOptic S V) :
    IsVeryWellBehavedLens L ↔
      IsWellBehavedLens L ∧ ∀ (s : S) (v₁ v₂ : V), L.put (L.put s v₁) v₂ = L.put s v₂ := by
  constructor
  · rintro ⟨hgp, hpg, hpp⟩
    exact ⟨⟨hgp, hpg⟩, hpp⟩
  · rintro ⟨⟨hgp, hpg⟩, hpp⟩
    exact ⟨hgp, hpg, hpp⟩

/-- Extracts the `GetPut` law from a very-well-behaved lens. -/
theorem IsVeryWellBehavedLens.getPut {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (s : S) : L.put s (L.view s) = s :=
  hL.1 s

/-- Extracts the `PutGet` law from a very-well-behaved lens. -/
theorem IsVeryWellBehavedLens.putGet {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (s : S) (v : V) : L.view (L.put s v) = v :=
  hL.2.1 s v

/-- Extracts the `PutPut` law from a very-well-behaved lens. -/
theorem IsVeryWellBehavedLens.putPut {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (s : S) (v₁ v₂ : V) :
    L.put (L.put s v₁) v₂ = L.put s v₂ :=
  hL.2.2 s v₁ v₂

/-- Every very-well-behaved lens is well-behaved. -/
theorem IsVeryWellBehavedLens.toWellBehaved {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) : IsWellBehavedLens L :=
  ⟨hL.1, hL.2.1⟩

/-- In a very-well-behaved lens, `L.put s v = s` holds iff `L.view s = v`. -/
theorem IsVeryWellBehavedLens.put_eq_self_iff {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (s : S) (v : V) :
    L.put s v = s ↔ L.view s = v := by
  constructor
  · intro h
    rw [← h, hL.putGet]
  · intro h
    rw [← h, hL.getPut]

/-- Restoring the original view after an intermediate `put` recovers the original state. -/
theorem IsVeryWellBehavedLens.put_put_view {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (s : S) (v : V) :
    L.put (L.put s v) (L.view s) = s := by
  rw [hL.putPut, hL.getPut]

/-! ### Section 2: Algebra of Lenses -/

namespace LensOptic

/-- The identity lens on a type `S`. -/
def id (S : Type u) : LensOptic S S where
  view s := s
  put _ v := v

/-- Evaluation of `view` for the identity lens. -/
@[simp]
theorem id_view {S : Type u} (s : S) : (LensOptic.id S).view s = s := by
  rfl

/-- Evaluation of `put` for the identity lens. -/
@[simp]
theorem id_put {S : Type u} (s v : S) : (LensOptic.id S).put s v = v := by
  rfl

/-- Sequential composition `L₂ ∘ L₁` of lenses `L₁ : LensOptic S V` and `L₂ : LensOptic V W`. -/
def comp {S : Type u} {V : Type v} {W : Type w}
    (L₂ : LensOptic V W) (L₁ : LensOptic S V) : LensOptic S W where
  view s := L₂.view (L₁.view s)
  put s w := L₁.put s (L₂.put (L₁.view s) w)

/-- Evaluation of `view` for composed lenses. -/
@[simp]
theorem comp_view {S : Type u} {V : Type v} {W : Type w}
    (L₂ : LensOptic V W) (L₁ : LensOptic S V) (s : S) :
    (L₂.comp L₁).view s = L₂.view (L₁.view s) := by
  rfl

/-- Evaluation of `put` for composed lenses. -/
@[simp]
theorem comp_put {S : Type u} {V : Type v} {W : Type w}
    (L₂ : LensOptic V W) (L₁ : LensOptic S V) (s : S) (w : W) :
    (L₂.comp L₁).put s w = L₁.put s (L₂.put (L₁.view s) w) := by
  rfl

/-- Parallel Cartesian product `L₁ × L₂` of two lenses. -/
def prod {S₁ : Type u} {V₁ : Type v} {S₂ : Type u'} {V₂ : Type v'}
    (L₁ : LensOptic S₁ V₁) (L₂ : LensOptic S₂ V₂) : LensOptic (S₁ × S₂) (V₁ × V₂) where
  view p := (L₁.view p.1, L₂.view p.2)
  put p v := (L₁.put p.1 v.1, L₂.put p.2 v.2)

/-- Evaluation of `view` for the parallel product of two lenses. -/
@[simp]
theorem prod_view {S₁ : Type u} {V₁ : Type v} {S₂ : Type u'} {V₂ : Type v'}
    (L₁ : LensOptic S₁ V₁) (L₂ : LensOptic S₂ V₂) (p : S₁ × S₂) :
    (L₁.prod L₂).view p = (L₁.view p.1, L₂.view p.2) := by
  rfl

/-- Evaluation of `put` for the parallel product of two lenses. -/
@[simp]
theorem prod_put {S₁ : Type u} {V₁ : Type v} {S₂ : Type u'} {V₂ : Type v'}
    (L₁ : LensOptic S₁ V₁) (L₂ : LensOptic S₂ V₂) (p : S₁ × S₂) (v : V₁ × V₂) :
    (L₁.prod L₂).put p v = (L₁.put p.1 v.1, L₂.put p.2 v.2) := by
  rfl

/-- First-projection lens on a Cartesian product `S₁ × S₂`. -/
def fst (S₁ : Type u) (S₂ : Type v) : LensOptic (S₁ × S₂) S₁ where
  view p := p.1
  put p v := (v, p.2)

/-- Evaluation of `view` for the first-projection lens. -/
@[simp]
theorem fst_view {S₁ : Type u} {S₂ : Type v} (p : S₁ × S₂) :
    (LensOptic.fst S₁ S₂).view p = p.1 := by
  rfl

/-- Evaluation of `put` for the first-projection lens. -/
@[simp]
theorem fst_put {S₁ : Type u} {S₂ : Type v} (p : S₁ × S₂) (v : S₁) :
    (LensOptic.fst S₁ S₂).put p v = (v, p.2) := by
  rfl

/-- Second-projection lens on a Cartesian product `S₁ × S₂`. -/
def snd (S₁ : Type u) (S₂ : Type v) : LensOptic (S₁ × S₂) S₂ where
  view p := p.2
  put p v := (p.1, v)

/-- Evaluation of `view` for the second-projection lens. -/
@[simp]
theorem snd_view {S₁ : Type u} {S₂ : Type v} (p : S₁ × S₂) :
    (LensOptic.snd S₁ S₂).view p = p.2 := by
  rfl

/-- Evaluation of `put` for the second-projection lens. -/
@[simp]
theorem snd_put {S₁ : Type u} {S₂ : Type v} (p : S₁ × S₂) (v : S₂) :
    (LensOptic.snd S₁ S₂).put p v = (p.1, v) := by
  rfl

/-- The canonical lens induced by a bijection `e : S ≃ V`. -/
def ofEquiv {S : Type u} {V : Type v} (e : S ≃ V) : LensOptic S V where
  view s := e s
  put _ v := e.symm v

/-- Evaluation of `view` for `LensOptic.ofEquiv`. -/
@[simp]
theorem ofEquiv_view {S : Type u} {V : Type v} (e : S ≃ V) (s : S) :
    (LensOptic.ofEquiv e).view s = e s := by
  rfl

/-- Evaluation of `put` for `LensOptic.ofEquiv`. -/
@[simp]
theorem ofEquiv_put {S : Type u} {V : Type v} (e : S ≃ V) (s : S) (v : V) :
    (LensOptic.ofEquiv e).put s v = e.symm v := by
  rfl

/-- `ofEquiv` sends the identity equivalence to `LensOptic.id`. -/
@[simp]
theorem ofEquiv_refl (S : Type u) :
    LensOptic.ofEquiv (Equiv.refl S) = LensOptic.id S := by
  ext s <;> rfl

/-- `ofEquiv` respects equivalence composition. -/
theorem ofEquiv_trans {S : Type u} {V : Type v} {W : Type w}
    (e₁ : S ≃ V) (e₂ : V ≃ W) :
    LensOptic.ofEquiv (e₁.trans e₂) = (LensOptic.ofEquiv e₂).comp (LensOptic.ofEquiv e₁) := by
  ext s <;> rfl

/-- Lifts a view endomap `f : V → V` to a source endomap via `L`. -/
def modify {S : Type u} {V : Type v} (L : LensOptic S V) (f : V → V) (s : S) : S :=
  L.put s (f (L.view s))

/-- Definitional unfolding of `LensOptic.modify`. -/
theorem modify_def {S : Type u} {V : Type v} (L : LensOptic S V) (f : V → V) :
    L.modify f = fun s ↦ L.put s (f (L.view s)) := by
  rfl

/-- Pointwise evaluation of `LensOptic.modify`. -/
@[simp]
theorem modify_apply {S : Type u} {V : Type v} (L : LensOptic S V) (f : V → V) (s : S) :
    L.modify f s = L.put s (f (L.view s)) := by
  rfl

/-- `modify` on a composed lens is nested modification. -/
theorem modify_comp_lens {S : Type u} {V : Type v} {W : Type w}
    (L₂ : LensOptic V W) (L₁ : LensOptic S V) (f : W → W) (s : S) :
    (L₂.comp L₁).modify f s = L₁.modify (L₂.modify f) s := by
  rfl

/-- Associativity of lens composition. -/
@[simp]
theorem comp_assoc {S : Type u} {V : Type v} {W : Type w} {Z : Type u'}
    (L₃ : LensOptic W Z) (L₂ : LensOptic V W) (L₁ : LensOptic S V) :
    (L₃.comp L₂).comp L₁ = L₃.comp (L₂.comp L₁) := by
  ext s <;> rfl

/-- Left identity law for lens composition. -/
@[simp]
theorem id_comp {S : Type u} {V : Type v} (L : LensOptic S V) :
    (LensOptic.id V).comp L = L := by
  ext s <;> rfl

/-- Right identity law for lens composition. -/
@[simp]
theorem comp_id {S : Type u} {V : Type v} (L : LensOptic S V) :
    L.comp (LensOptic.id S) = L := by
  ext s <;> rfl

/-- Parallel product of identity lenses is the identity lens on the product. -/
@[simp]
theorem prod_id (S₁ : Type u) (S₂ : Type v) :
    (LensOptic.id S₁).prod (LensOptic.id S₂) = LensOptic.id (S₁ × S₂) := by
  ext ⟨a, b⟩ <;> rfl

/-- Interchange law between parallel product and sequential composition of lenses. -/
theorem prod_comp {S₁ : Type u} {V₁ : Type v} {W₁ : Type w}
    {S₂ : Type u'} {V₂ : Type v'} {W₂ : Type w₁}
    (L₂ : LensOptic V₁ W₁) (L₁ : LensOptic S₁ V₁)
    (M₂ : LensOptic V₂ W₂) (M₁ : LensOptic S₂ V₂) :
    (L₂.comp L₁).prod (M₂.comp M₁) = (L₂.prod M₂).comp (L₁.prod M₁) := by
  ext ⟨a, b⟩ <;> rfl

end LensOptic

/-! #### Closure of `IsWellBehavedLens` and `IsVeryWellBehavedLens` -/

/-- The identity lens is well-behaved. -/
theorem isWellBehavedLens_id (S : Type u) : IsWellBehavedLens (LensOptic.id S) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The identity lens is very-well-behaved. -/
theorem isVeryWellBehavedLens_id (S : Type u) : IsVeryWellBehavedLens (LensOptic.id S) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Sequential composition preserves well-behaved lenses. -/
theorem IsWellBehavedLens.comp {S : Type u} {V : Type v} {W : Type w}
    {L₂ : LensOptic V W} {L₁ : LensOptic S V}
    (h₂ : IsWellBehavedLens L₂) (h₁ : IsWellBehavedLens L₁) :
    IsWellBehavedLens (L₂.comp L₁) := by
  refine ⟨fun s ↦ ?_, fun s w ↦ ?_⟩
  · simp [h₂.getPut, h₁.getPut]
  · simp [h₁.putGet, h₂.putGet]

/-- Sequential composition preserves very-well-behaved lenses. -/
theorem IsVeryWellBehavedLens.comp {S : Type u} {V : Type v} {W : Type w}
    {L₂ : LensOptic V W} {L₁ : LensOptic S V}
    (h₂ : IsVeryWellBehavedLens L₂) (h₁ : IsVeryWellBehavedLens L₁) :
    IsVeryWellBehavedLens (L₂.comp L₁) := by
  refine ⟨fun s ↦ ?_, fun s w ↦ ?_, fun s w₁ w₂ ↦ ?_⟩
  · simp [h₂.getPut, h₁.getPut]
  · simp [h₁.putGet, h₂.putGet]
  · simp [h₁.putGet, h₂.putPut, h₁.putPut]

/-- Parallel product preserves well-behaved lenses. -/
theorem IsWellBehavedLens.prod {S₁ : Type u} {V₁ : Type v} {S₂ : Type u'} {V₂ : Type v'}
    {L₁ : LensOptic S₁ V₁} {L₂ : LensOptic S₂ V₂}
    (h₁ : IsWellBehavedLens L₁) (h₂ : IsWellBehavedLens L₂) :
    IsWellBehavedLens (L₁.prod L₂) :=
  ⟨fun p ↦ Prod.ext (h₁.getPut p.1) (h₂.getPut p.2),
   fun p v ↦ Prod.ext (h₁.putGet p.1 v.1) (h₂.putGet p.2 v.2)⟩

/-- Parallel product preserves very-well-behaved lenses. -/
theorem IsVeryWellBehavedLens.prod {S₁ : Type u} {V₁ : Type v} {S₂ : Type u'} {V₂ : Type v'}
    {L₁ : LensOptic S₁ V₁} {L₂ : LensOptic S₂ V₂}
    (h₁ : IsVeryWellBehavedLens L₁) (h₂ : IsVeryWellBehavedLens L₂) :
    IsVeryWellBehavedLens (L₁.prod L₂) :=
  ⟨fun p ↦ Prod.ext (h₁.getPut p.1) (h₂.getPut p.2),
   fun p v ↦ Prod.ext (h₁.putGet p.1 v.1) (h₂.putGet p.2 v.2),
   fun p v₁ v₂ ↦ Prod.ext (h₁.putPut p.1 v₁.1 v₂.1) (h₂.putPut p.2 v₁.2 v₂.2)⟩

/-- The first-projection lens is well-behaved. -/
theorem isWellBehavedLens_fst (S₁ : Type u) (S₂ : Type v) :
    IsWellBehavedLens (LensOptic.fst S₁ S₂) :=
  ⟨fun ⟨_, _⟩ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The first-projection lens is very-well-behaved. -/
theorem isVeryWellBehavedLens_fst (S₁ : Type u) (S₂ : Type v) :
    IsVeryWellBehavedLens (LensOptic.fst S₁ S₂) :=
  ⟨fun ⟨_, _⟩ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The second-projection lens is well-behaved. -/
theorem isWellBehavedLens_snd (S₁ : Type u) (S₂ : Type v) :
    IsWellBehavedLens (LensOptic.snd S₁ S₂) :=
  ⟨fun ⟨_, _⟩ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The second-projection lens is very-well-behaved. -/
theorem isVeryWellBehavedLens_snd (S₁ : Type u) (S₂ : Type v) :
    IsVeryWellBehavedLens (LensOptic.snd S₁ S₂) :=
  ⟨fun ⟨_, _⟩ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Every equivalence induces a well-behaved lens. -/
theorem isWellBehavedLens_ofEquiv {S : Type u} {V : Type v} (e : S ≃ V) :
    IsWellBehavedLens (LensOptic.ofEquiv e) :=
  ⟨fun s ↦ e.symm_apply_apply s, fun _ v ↦ e.apply_symm_apply v⟩

/-- Every equivalence induces a very-well-behaved lens. -/
theorem isVeryWellBehavedLens_ofEquiv {S : Type u} {V : Type v} (e : S ≃ V) :
    IsVeryWellBehavedLens (LensOptic.ofEquiv e) :=
  ⟨fun s ↦ e.symm_apply_apply s, fun _ v ↦ e.apply_symm_apply v, fun _ _ _ ↦ rfl⟩

/-- In a well-behaved lens, modifying by the identity leaves states unchanged. -/
theorem IsWellBehavedLens.modify_id {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsWellBehavedLens L) (s : S) : L.modify (fun v ↦ v) s = s :=
  hL.getPut s

/-- In a well-behaved lens, viewing after `modify f` applies `f` to the view. -/
theorem IsWellBehavedLens.view_modify {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsWellBehavedLens L) (f : V → V) (s : S) :
    L.view (L.modify f s) = f (L.view s) :=
  hL.putGet s (f (L.view s))

/-- In a very-well-behaved lens, `modify` is functorial in the view endomap. -/
theorem IsVeryWellBehavedLens.modify_comp {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (g f : V → V) (s : S) :
    L.modify g (L.modify f s) = L.modify (g ∘ f) s := by
  simp only [LensOptic.modify_apply, Function.comp_apply, hL.putGet, hL.putPut]

/-- Modifying after a `put` applies `f` directly to the inserted view. -/
theorem IsVeryWellBehavedLens.modify_put {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (f : V → V) (s : S) (v : V) :
    L.modify f (L.put s v) = L.put s (f v) := by
  simp only [LensOptic.modify_apply, hL.putGet, hL.putPut]

/-- Putting after a `modify` overwrites the modified view. -/
theorem IsVeryWellBehavedLens.put_modify {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (f : V → V) (s : S) (v : V) :
    L.put (L.modify f s) v = L.put s v := by
  simp only [LensOptic.modify_apply, hL.putPut]

/-! ### Section 3: Constant-Complement Representation Theorem and Fiber Equivalences -/

namespace LensOptic

/-- Two states are complement-equivalent with respect to `L` if one is obtained from the other
by a single `put` operation. -/
def complementRel {S : Type u} {V : Type v} (L : LensOptic S V) (s₁ s₂ : S) : Prop :=
  ∃ v : V, L.put s₁ v = s₂

/-- Definitional unfolding of `LensOptic.complementRel`. -/
theorem complementRel_def {S : Type u} {V : Type v} (L : LensOptic S V) (s₁ s₂ : S) :
    L.complementRel s₁ s₂ = (∃ v : V, L.put s₁ v = s₂) := by
  rfl

/-- Logical characterization of `LensOptic.complementRel`. -/
theorem complementRel_iff {S : Type u} {V : Type v} (L : LensOptic S V) (s₁ s₂ : S) :
    L.complementRel s₁ s₂ ↔ ∃ v : V, L.put s₁ v = s₂ :=
  Iff.rfl

/-- For a very-well-behaved lens, `s₁` and `s₂` have the same complement iff
`L.put s₁ (L.view s₂) = s₂`. -/
theorem complementRel_iff_put_view {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (s₁ s₂ : S) :
    L.complementRel s₁ s₂ ↔ L.put s₁ (L.view s₂) = s₂ := by
  constructor
  · rintro ⟨v, rfl⟩
    rw [hL.putGet]
  · intro h
    exact ⟨L.view s₂, h⟩

/-- For a very-well-behaved lens, `s₁` and `s₂` are complement-equivalent iff they induce the
same `put` map on all views `v : V`. -/
theorem complementRel_iff_forall_put_eq {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (s₁ s₂ : S) :
    L.complementRel s₁ s₂ ↔ ∀ v : V, L.put s₁ v = L.put s₂ v := by
  constructor
  · rintro ⟨v₀, rfl⟩ v
    rw [hL.putPut]
  · intro h
    refine ⟨L.view s₂, ?_⟩
    rw [h (L.view s₂), hL.getPut]

/-- `complementRel` is an equivalence relation on `S` for every very-well-behaved lens. -/
theorem complementRel_equivalence {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) : Equivalence L.complementRel where
  refl s := ⟨L.view s, hL.getPut s⟩
  symm := by
    rintro s₁ s₂ ⟨v, rfl⟩
    exact ⟨L.view s₁, hL.put_put_view s₁ v⟩
  trans := by
    rintro s₁ s₂ s₃ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
    exact ⟨v₂, (hL.putPut s₁ v₁ v₂).symm⟩

/-- The canonical `Setoid` on `S` whose quotient is the complement space of `L`. -/
def complementSetoid {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) : Setoid S where
  r := L.complementRel
  iseqv := complementRel_equivalence hL

/-- Two states are related in `complementSetoid` iff `L.complementRel s₁ s₂`. -/
theorem complementSetoid_rel_iff {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (s₁ s₂ : S) :
    (L.complementSetoid hL).r s₁ s₂ ↔ L.complementRel s₁ s₂ :=
  Iff.rfl

/-- Canonical equivalence between any two view fibers of a very-well-behaved lens, given by
transporting along `put`. -/
def fiberEquiv {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (v₁ v₂ : V) :
    {s : S // L.view s = v₁} ≃ {s : S // L.view s = v₂} where
  toFun x := ⟨L.put x.1 v₂, hL.putGet x.1 v₂⟩
  invFun y := ⟨L.put y.1 v₁, hL.putGet y.1 v₁⟩
  left_inv := by
    rintro ⟨s, hs⟩
    apply Subtype.ext
    dsimp only
    rw [hL.putPut, ← hs, hL.getPut]
  right_inv := by
    rintro ⟨s, hs⟩
    apply Subtype.ext
    dsimp only
    rw [hL.putPut, ← hs, hL.getPut]

/-- Evaluation of `fiberEquiv`. -/
@[simp]
theorem fiberEquiv_apply {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (v₁ v₂ : V) (x : {s : S // L.view s = v₁}) :
    (L.fiberEquiv hL v₁ v₂ x).1 = L.put x.1 v₂ := by
  rfl

/-- Evaluation of `(fiberEquiv).symm`. -/
@[simp]
theorem fiberEquiv_symm_apply {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (v₁ v₂ : V) (y : {s : S // L.view s = v₂}) :
    ((L.fiberEquiv hL v₁ v₂).symm y).1 = L.put y.1 v₁ := by
  rfl

/-- Fiber transport from a view to itself is the identity equivalence. -/
theorem fiberEquiv_refl {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (v : V) :
    L.fiberEquiv hL v v = Equiv.refl {s : S // L.view s = v} := by
  ext x
  simp [← x.2, hL.getPut]

/-- Symmetry of fiber transport. -/
theorem fiberEquiv_symm {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (v₁ v₂ : V) :
    (L.fiberEquiv hL v₁ v₂).symm = L.fiberEquiv hL v₂ v₁ := by
  rfl

/-- Cocycle (transitivity) law for fiber transport. -/
theorem fiberEquiv_trans {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (v₁ v₂ v₃ : V) :
    (L.fiberEquiv hL v₁ v₂).trans (L.fiberEquiv hL v₂ v₃) = L.fiberEquiv hL v₁ v₃ := by
  ext x
  simp [hL.putPut]

/-- Constructive constant-complement product equivalence indexed by a basepoint `v₀ : V`,
identifying `S` with `V × {s : S // L.view s = v₀}`. -/
def constantComplementEquiv {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (v₀ : V) :
    S ≃ V × {s : S // L.view s = v₀} where
  toFun s := (L.view s, ⟨L.put s v₀, hL.putGet s v₀⟩)
  invFun p := L.put p.2.1 p.1
  left_inv s := by
    dsimp only
    rw [hL.putPut, hL.getPut]
  right_inv := by
    rintro ⟨v, ⟨c, hc⟩⟩
    apply Prod.ext
    · exact hL.putGet c v
    · apply Subtype.ext
      dsimp only
      rw [hL.putPut, ← hc, hL.getPut]

/-- Forward evaluation of `constantComplementEquiv`. -/
@[simp]
theorem constantComplementEquiv_apply {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (v₀ : V) (s : S) :
    L.constantComplementEquiv hL v₀ s = (L.view s, ⟨L.put s v₀, hL.putGet s v₀⟩) := by
  rfl

/-- Inverse evaluation of `constantComplementEquiv`. -/
@[simp]
theorem constantComplementEquiv_symm_apply {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (v₀ : V) (p : V × {s : S // L.view s = v₀}) :
    (L.constantComplementEquiv hL v₀).symm p = L.put p.2.1 p.1 := by
  rfl

/-- `constantComplementEquiv` sends `L.view` to the first projection. -/
theorem constantComplementEquiv_fst {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (v₀ : V) (s : S) :
    (L.constantComplementEquiv hL v₀ s).1 = L.view s := by
  rfl

/-- `constantComplementEquiv` sends `L.put` to updating the first coordinate while preserving
the fiber complement. -/
theorem constantComplementEquiv_put {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (v₀ : V) (s : S) (v : V) :
    L.constantComplementEquiv hL v₀ (L.put s v) =
      (v, (L.constantComplementEquiv hL v₀ s).2) := by
  apply Prod.ext
  · exact hL.putGet s v
  · apply Subtype.ext
    exact hL.putPut s v v₀

/-- Basepoint-free canonical decomposition of `S` as `V × Quotient (L.complementSetoid hL)`. -/
def complementQuotientEquiv {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) :
    S ≃ V × Quotient (L.complementSetoid hL) where
  toFun s := (L.view s, Quotient.mk (L.complementSetoid hL) s)
  invFun p :=
    Quotient.liftOn p.2 (fun s ↦ L.put s p.1) (fun _ _ h ↦
      (complementRel_iff_forall_put_eq hL _ _).mp h p.1)
  left_inv s := hL.getPut s
  right_inv := by
    rintro ⟨v, q⟩
    dsimp only
    induction q using Quotient.ind with
    | _ s =>
      apply Prod.ext
      · exact hL.putGet s v
      · apply Quotient.sound
        exact (complementRel_equivalence hL).symm ⟨v, rfl⟩

/-- Forward evaluation of `complementQuotientEquiv`. -/
@[simp]
theorem complementQuotientEquiv_apply {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (s : S) :
    L.complementQuotientEquiv hL s = (L.view s, Quotient.mk (L.complementSetoid hL) s) := by
  rfl

/-- Inverse evaluation of `complementQuotientEquiv` on a quotient representative. -/
@[simp]
theorem complementQuotientEquiv_symm_mk {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (v : V) (s : S) :
    (L.complementQuotientEquiv hL).symm (v, Quotient.mk (L.complementSetoid hL) s) =
      L.put s v := by
  rfl

/-- `complementQuotientEquiv` identifies `L.view` with the first projection. -/
theorem complementQuotientEquiv_fst {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (s : S) :
    (L.complementQuotientEquiv hL s).1 = L.view s := by
  rfl

/-- `complementQuotientEquiv` identifies `L.put` with updating the first coordinate while
holding the complement class constant. -/
theorem complementQuotientEquiv_put {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (s : S) (v : V) :
    L.complementQuotientEquiv hL (L.put s v) =
      (v, (L.complementQuotientEquiv hL s).2) := by
  apply Prod.ext
  · exact hL.putGet s v
  · apply Quotient.sound
    exact (complementRel_equivalence hL).symm ⟨v, rfl⟩

/-- Every view fiber `{s : S // L.view s = v₀}` is canonically equivalent to the basepoint-free
complement quotient `Quotient (L.complementSetoid hL)`. -/
def fiberEquivComplementQuotient {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (v₀ : V) :
    {s : S // L.view s = v₀} ≃ Quotient (L.complementSetoid hL) where
  toFun x := Quotient.mk (L.complementSetoid hL) x.1
  invFun q :=
    Quotient.liftOn q (fun s ↦ (⟨L.put s v₀, hL.putGet s v₀⟩ : {s : S // L.view s = v₀}))
      (fun _ _ h ↦ by
        apply Subtype.ext
        exact (complementRel_iff_forall_put_eq hL _ _).mp h v₀)
  left_inv := by
    rintro ⟨s, hs⟩
    apply Subtype.ext
    change L.put s v₀ = s
    rw [← hs, hL.getPut]
  right_inv q := by
    dsimp only
    induction q using Quotient.ind with
    | _ s =>
      apply Quotient.sound
      exact (complementRel_equivalence hL).symm ⟨v₀, rfl⟩

/-- Evaluation of `fiberEquivComplementQuotient`. -/
@[simp]
theorem fiberEquivComplementQuotient_apply {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (v₀ : V) (x : {s : S // L.view s = v₀}) :
    L.fiberEquivComplementQuotient hL v₀ x = Quotient.mk (L.complementSetoid hL) x.1 := by
  rfl

/-- Evaluation of `(fiberEquivComplementQuotient).symm` on a quotient representative. -/
@[simp]
theorem fiberEquivComplementQuotient_symm_mk {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (v₀ : V) (s : S) :
    ((L.fiberEquivComplementQuotient hL v₀).symm
      (Quotient.mk (L.complementSetoid hL) s)).1 = L.put s v₀ := by
  rfl

/-- Constructive equivalence between the complements of two constant-complement decompositions
of the same lens, constructed using a basepoint `v₀ : V`. -/
def complementEquivOfBasepoint {S : Type u} {V : Type v} {C₁ : Type w₁} {C₂ : Type w₂}
    (L : LensOptic S V) (v₀ : V) (e₁ : S ≃ V × C₁) (e₂ : S ≃ V × C₂)
    (h₁ : (∀ s : S, (e₁ s).1 = L.view s) ∧ (∀ (s : S) (v : V), e₁ (L.put s v) = (v, (e₁ s).2)))
    (h₂ : (∀ s : S, (e₂ s).1 = L.view s) ∧ (∀ (s : S) (v : V), e₂ (L.put s v) = (v, (e₂ s).2))) :
    C₁ ≃ C₂ where
  toFun c₁ := (e₂ (e₁.symm (v₀, c₁))).2
  invFun c₂ := (e₁ (e₂.symm (v₀, c₂))).2
  left_inv c₁ := by
    dsimp only
    have hs : e₂ (e₁.symm (v₀, c₁)) = (v₀, (e₂ (e₁.symm (v₀, c₁))).2) := by
      apply Prod.ext
      · rw [h₂.1, ← h₁.1, e₁.apply_symm_apply]
      · rfl
    have heq : e₂.symm (v₀, (e₂ (e₁.symm (v₀, c₁))).2) = e₁.symm (v₀, c₁) := by
      rw [← hs, e₂.symm_apply_apply]
    rw [heq, e₁.apply_symm_apply]
  right_inv c₂ := by
    dsimp only
    have hs : e₁ (e₂.symm (v₀, c₂)) = (v₀, (e₁ (e₂.symm (v₀, c₂))).2) := by
      apply Prod.ext
      · rw [h₁.1, ← h₂.1, e₂.apply_symm_apply]
      · rfl
    have heq : e₁.symm (v₀, (e₁ (e₂.symm (v₀, c₂))).2) = e₂.symm (v₀, c₂) := by
      rw [← hs, e₁.symm_apply_apply]
    rw [heq, e₂.apply_symm_apply]

/-- The complement isomorphism `complementEquivOfBasepoint` is independent of the chosen
basepoint `v₀ : V`. -/
theorem complementEquivOfBasepoint_indep {S : Type u} {V : Type v}
    {C₁ : Type w₁} {C₂ : Type w₂}
    (L : LensOptic S V) (v₁ v₂ : V) (e₁ : S ≃ V × C₁) (e₂ : S ≃ V × C₂)
    (h₁ : (∀ s : S, (e₁ s).1 = L.view s) ∧ (∀ (s : S) (v : V), e₁ (L.put s v) = (v, (e₁ s).2)))
    (h₂ : (∀ s : S, (e₂ s).1 = L.view s) ∧ (∀ (s : S) (v : V), e₂ (L.put s v) = (v, (e₂ s).2))) :
    L.complementEquivOfBasepoint v₁ e₁ e₂ h₁ h₂ =
      L.complementEquivOfBasepoint v₂ e₁ e₂ h₁ h₂ := by
  ext c₁
  set s₁ := e₁.symm (v₁, c₁)
  have hput : L.put s₁ v₂ = e₁.symm (v₂, c₁) := by
    apply e₁.injective
    rw [h₁.2, e₁.apply_symm_apply, e₁.apply_symm_apply]
  change (e₂ s₁).2 = (e₂ (e₁.symm (v₂, c₁))).2
  rw [← hput, h₂.2]

/-- `complementEquivOfBasepoint` intertwines the two product decompositions `e₁` and `e₂`
on every state `s : S`. -/
theorem complementEquivOfBasepoint_comm {S : Type u} {V : Type v}
    {C₁ : Type w₁} {C₂ : Type w₂}
    (L : LensOptic S V) (v₀ : V) (e₁ : S ≃ V × C₁) (e₂ : S ≃ V × C₂)
    (h₁ : (∀ s : S, (e₁ s).1 = L.view s) ∧ (∀ (s : S) (v : V), e₁ (L.put s v) = (v, (e₁ s).2)))
    (h₂ : (∀ s : S, (e₂ s).1 = L.view s) ∧ (∀ (s : S) (v : V), e₂ (L.put s v) = (v, (e₂ s).2)))
    (s : S) :
    e₂ s = ((e₁ s).1, L.complementEquivOfBasepoint v₀ e₁ e₂ h₁ h₂ (e₁ s).2) := by
  apply Prod.ext
  · rw [h₂.1, h₁.1]
  · rw [complementEquivOfBasepoint_indep L v₀ (e₁ s).1 e₁ e₂ h₁ h₂]
    change (e₂ s).2 = (e₂ (e₁.symm ((e₁ s).1, (e₁ s).2))).2
    rw [Prod.mk.eta, e₁.symm_apply_apply]

end LensOptic

/-- **Constant-Complement Representation Theorem**: a lens `L : LensOptic S V` is
very-well-behaved if and only if there exist a complement type `C` and an equivalence
`e : S ≃ V × C` identifying `L.view` with the first projection and `L.put` with updating the
first coordinate while keeping the complement coordinate fixed. -/
theorem lawfulLens_iff_constantComplementProd {S : Type u} {V : Type v}
    (L : LensOptic S V) :
    IsVeryWellBehavedLens L ↔
      ∃ (C : Type u) (e : S ≃ V × C),
        (∀ s : S, (e s).1 = L.view s) ∧
        (∀ (s : S) (v : V), e (L.put s v) = (v, (e s).2)) := by
  constructor
  · intro hL
    exact ⟨Quotient (L.complementSetoid hL), L.complementQuotientEquiv hL,
      L.complementQuotientEquiv_fst hL, L.complementQuotientEquiv_put hL⟩
  · rintro ⟨C, e, hview, hput⟩
    refine ⟨fun s ↦ ?_, fun s v ↦ ?_, fun s v₁ v₂ ↦ ?_⟩
    · apply e.injective
      rw [hput, ← hview]
    · rw [← hview, hput]
    · apply e.injective
      rw [hput, hput, hput]

/-- Algebraic formulation of the Constant-Complement Representation Theorem: a lens is
very-well-behaved iff it factors as `LensOptic.fst V C` composed with an equivalence lens. -/
theorem lawfulLens_iff_exists_comp_fst {S : Type u} {V : Type v} (L : LensOptic S V) :
    IsVeryWellBehavedLens L ↔
      ∃ (C : Type u) (e : S ≃ V × C),
        L = (LensOptic.fst V C).comp (LensOptic.ofEquiv e) := by
  rw [lawfulLens_iff_constantComplementProd]
  constructor
  · rintro ⟨C, e, hview, hput⟩
    refine ⟨C, e, ?_⟩
    ext s v
    · exact (hview s).symm
    · apply e.injective
      rw [hput]
      simp [e.apply_symm_apply]
  · rintro ⟨C, e, rfl⟩
    refine ⟨C, e, fun _ ↦ rfl, fun s v ↦ ?_⟩
    simp [e.apply_symm_apply]

/-- Uniqueness of the complement type: when `V` is nonempty, any two constant-complement
decompositions of `L : LensOptic S V` have equivalent complements intertwining the product
isomorphisms. -/
theorem lawfulLens_complement_equiv {S : Type u} {V : Type v}
    {C₁ : Type w₁} {C₂ : Type w₂} [Nonempty V]
    (L : LensOptic S V) (e₁ : S ≃ V × C₁) (e₂ : S ≃ V × C₂)
    (h₁ : (∀ s : S, (e₁ s).1 = L.view s) ∧ (∀ (s : S) (v : V), e₁ (L.put s v) = (v, (e₁ s).2)))
    (h₂ : (∀ s : S, (e₂ s).1 = L.view s) ∧ (∀ (s : S) (v : V), e₂ (L.put s v) = (v, (e₂ s).2))) :
    ∃ φ : C₁ ≃ C₂, ∀ s : S, e₂ s = ((e₁ s).1, φ (e₁ s).2) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact ⟨L.complementEquivOfBasepoint v₀ e₁ e₂ h₁ h₂,
    L.complementEquivOfBasepoint_comm v₀ e₁ e₂ h₁ h₂⟩

/-! ### Section 4: Discrete-Product Rectangular Relation Factorization -/

/-- A binary relation `R : α → β → Prop` is rectangular (closed under taking opposite corners)
if `R a₁ b₁` and `R a₂ b₂` together imply `R a₁ b₂`. -/
def IsRectangularRelation {α : Type u} {β : Type v} (R : α → β → Prop) : Prop :=
  ∀ a₁ a₂ b₁ b₂, R a₁ b₁ → R a₂ b₂ → R a₁ b₂

/-- Definitional unfolding of `IsRectangularRelation`. -/
theorem isRectangularRelation_def {α : Type u} {β : Type v} (R : α → β → Prop) :
    IsRectangularRelation R = (∀ a₁ a₂ b₁ b₂, R a₁ b₁ → R a₂ b₂ → R a₁ b₂) := by
  rfl

/-- Logical characterization of `IsRectangularRelation`. -/
theorem isRectangularRelation_iff {α : Type u} {β : Type v} (R : α → β → Prop) :
    IsRectangularRelation R ↔ ∀ a₁ a₂ b₁ b₂, R a₁ b₁ → R a₂ b₂ → R a₁ b₂ :=
  Iff.rfl

/-- **Rectangular Relation Factorization Theorem**: a relation `R : α → β → Prop` is
rectangular if and only if there exist sets `A : Set α` and `B : Set β` such that
`R a b ↔ a ∈ A ∧ b ∈ B` for all `a, b`. -/
theorem isRectangularRelation_iff_exists_prod {α : Type u} {β : Type v}
    (R : α → β → Prop) :
    IsRectangularRelation R ↔
      ∃ (A : Set α) (B : Set β), ∀ a b, R a b ↔ a ∈ A ∧ b ∈ B := by
  constructor
  · intro hR
    refine ⟨{a | ∃ b, R a b}, {b | ∃ a, R a b}, fun a b ↦ ?_⟩
    constructor
    · intro hab
      exact ⟨⟨b, hab⟩, ⟨a, hab⟩⟩
    · rintro ⟨⟨b₁, hab₁⟩, ⟨a₂, ha₂b⟩⟩
      exact hR a a₂ b₁ b hab₁ ha₂b
  · rintro ⟨A, B, hAB⟩ a₁ a₂ b₁ b₂ h₁ h₂
    exact (hAB a₁ b₂).mpr ⟨((hAB a₁ b₁).mp h₁).1, ((hAB a₂ b₂).mp h₂).2⟩

/-- Uniqueness of the rectangular factorization `(A, B)` when `R` is nonempty. -/
theorem rectangularRelation_factors_unique {α : Type u} {β : Type v}
    {R : α → β → Prop} {A₁ A₂ : Set α} {B₁ B₂ : Set β}
    (hne : ∃ a b, R a b)
    (h₁ : ∀ a b, R a b ↔ a ∈ A₁ ∧ b ∈ B₁)
    (h₂ : ∀ a b, R a b ↔ a ∈ A₂ ∧ b ∈ B₂) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  obtain ⟨a₀, b₀, h₀⟩ := hne
  have hb₁ : b₀ ∈ B₁ := ((h₁ a₀ b₀).mp h₀).2
  have hb₂ : b₀ ∈ B₂ := ((h₂ a₀ b₀).mp h₀).2
  have ha₁ : a₀ ∈ A₁ := ((h₁ a₀ b₀).mp h₀).1
  have ha₂ : a₀ ∈ A₂ := ((h₂ a₀ b₀).mp h₀).1
  constructor
  · ext a
    exact ⟨fun ha ↦ ((h₂ a b₀).mp ((h₁ a b₀).mpr ⟨ha, hb₁⟩)).1,
      fun ha ↦ ((h₁ a b₀).mp ((h₂ a b₀).mpr ⟨ha, hb₂⟩)).1⟩
  · ext b
    exact ⟨fun hb ↦ ((h₂ a₀ b).mp ((h₁ a₀ b).mpr ⟨ha₁, hb⟩)).2,
      fun hb ↦ ((h₁ a₀ b).mp ((h₂ a₀ b).mpr ⟨ha₂, hb⟩)).2⟩

/-- Rectangular relations are closed under binary intersection. -/
theorem IsRectangularRelation.inter {α : Type u} {β : Type v}
    {R₁ R₂ : α → β → Prop}
    (h₁ : IsRectangularRelation R₁) (h₂ : IsRectangularRelation R₂) :
    IsRectangularRelation (fun a b ↦ R₁ a b ∧ R₂ a b) :=
  fun a₁ a₂ b₁ b₂ h₁₁ h₂₂ ↦ ⟨h₁ a₁ a₂ b₁ b₂ h₁₁.1 h₂₂.1, h₂ a₁ a₂ b₁ b₂ h₁₁.2 h₂₂.2⟩

/-- Rectangular relations are closed under arbitrary indexed intersections. -/
theorem IsRectangularRelation.iInter {α : Type u} {β : Type v} {ι : Sort w}
    {R : ι → α → β → Prop} (h : ∀ i, IsRectangularRelation (R i)) :
    IsRectangularRelation (fun a b ↦ ∀ i, R i a b) :=
  fun a₁ a₂ b₁ b₂ h₁ h₂ i ↦ h i a₁ a₂ b₁ b₂ (h₁ i) (h₂ i)

/-- Rectangular relations are closed under pullback along a product map `(f, g)`. -/
theorem IsRectangularRelation.comap {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
    {R : α → β → Prop} (hR : IsRectangularRelation R) (f : α' → α) (g : β' → β) :
    IsRectangularRelation (fun a b ↦ R (f a) (g b)) :=
  fun a₁ a₂ b₁ b₂ h₁ h₂ ↦ hR (f a₁) (f a₂) (g b₁) (g b₂) h₁ h₂

/-- Rectangular relations are closed under flipping arguments. -/
theorem IsRectangularRelation.flip {α : Type u} {β : Type v}
    {R : α → β → Prop} (hR : IsRectangularRelation R) :
    IsRectangularRelation (fun b a ↦ R a b) :=
  fun b₁ b₂ a₁ a₂ h₁ h₂ ↦ hR a₂ a₁ b₂ b₁ h₂ h₁

/-- A relation is rectangular iff its flipped relation is rectangular. -/
theorem isRectangularRelation_flip_iff {α : Type u} {β : Type v} (R : α → β → Prop) :
    IsRectangularRelation (fun b a ↦ R a b) ↔ IsRectangularRelation R :=
  ⟨fun h ↦ h.flip, fun h ↦ h.flip⟩

/-- A subset `S : Set (α × β)` is a Cartesian rectangle if its membership relation is
rectangular. -/
def IsCartesianRectangle {α : Type u} {β : Type v} (S : Set (α × β)) : Prop :=
  IsRectangularRelation (fun a b ↦ (a, b) ∈ S)

/-- Definitional unfolding of `IsCartesianRectangle`. -/
theorem isCartesianRectangle_def {α : Type u} {β : Type v} (S : Set (α × β)) :
    IsCartesianRectangle S = IsRectangularRelation (fun a b ↦ (a, b) ∈ S) := by
  rfl

/-- Elementwise characterization of `IsCartesianRectangle`. -/
theorem isCartesianRectangle_iff_rel {α : Type u} {β : Type v} (S : Set (α × β)) :
    IsCartesianRectangle S ↔
      ∀ a₁ a₂ b₁ b₂, (a₁, b₁) ∈ S → (a₂, b₂) ∈ S → (a₁, b₂) ∈ S :=
  Iff.rfl

/-- A subset `S : Set (α × β)` satisfies `IsCartesianRectangle S` if and only if it equals
a Cartesian product `A ×ˢ B`. -/
theorem isCartesianRectangle_iff {α : Type u} {β : Type v} (S : Set (α × β)) :
    IsCartesianRectangle S ↔ ∃ (A : Set α) (B : Set β), S = A ×ˢ B := by
  rw [isCartesianRectangle_def, isRectangularRelation_iff_exists_prod]
  constructor
  · rintro ⟨A, B, hAB⟩
    refine ⟨A, B, Set.ext fun ⟨a, b⟩ ↦ ?_⟩
    simpa [Set.mem_prod] using hAB a b
  · rintro ⟨A, B, rfl⟩
    exact ⟨A, B, fun _ _ ↦ Set.mem_prod⟩

/-- Projection characterization: `S : Set (α × β)` is a Cartesian rectangle if and only if
`S = (Prod.fst '' S) ×ˢ (Prod.snd '' S)`. -/
theorem isCartesianRectangle_iff_eq_fst_prod_snd {α : Type u} {β : Type v}
    (S : Set (α × β)) :
    IsCartesianRectangle S ↔ S = (Prod.fst '' S) ×ˢ (Prod.snd '' S) := by
  constructor
  · intro hS
    apply Set.Subset.antisymm
    · intro ⟨a, b⟩ hab
      exact ⟨⟨(a, b), hab, rfl⟩, ⟨(a, b), hab, rfl⟩⟩
    · rintro ⟨a, b⟩ ⟨⟨⟨a₁, b₁⟩, h₁, rfl⟩, ⟨⟨a₂, b₂⟩, h₂, rfl⟩⟩
      exact hS a₁ a₂ b₁ b₂ h₁ h₂
  · intro hEq
    exact (isCartesianRectangle_iff S).mpr ⟨Prod.fst '' S, Prod.snd '' S, hEq⟩

/-- Every product `A ×ˢ B` is a Cartesian rectangle. -/
theorem isCartesianRectangle_prod {α : Type u} {β : Type v} (A : Set α) (B : Set β) :
    IsCartesianRectangle (A ×ˢ B) :=
  (isCartesianRectangle_iff (A ×ˢ B)).mpr ⟨A, B, rfl⟩

/-- Uniqueness of factors of a nonempty Cartesian rectangle `S = A ×ˢ B`, identifying them
with the coordinate projections `Prod.fst '' S` and `Prod.snd '' S`. -/
theorem cartesianRectangle_factors_eq_projections {α : Type u} {β : Type v}
    {S : Set (α × β)} {A : Set α} {B : Set β}
    (hne : S.Nonempty) (hS : S = A ×ˢ B) :
    A = Prod.fst '' S ∧ B = Prod.snd '' S := by
  have hrect : IsCartesianRectangle S := (isCartesianRectangle_iff S).mpr ⟨A, B, hS⟩
  have hproj : S = (Prod.fst '' S) ×ˢ (Prod.snd '' S) :=
    (isCartesianRectangle_iff_eq_fst_prod_snd S).mp hrect
  obtain ⟨⟨a₀, b₀⟩, h₀⟩ := hne
  refine rectangularRelation_factors_unique (R := fun a b ↦ (a, b) ∈ S) ⟨a₀, b₀, h₀⟩ ?_ ?_
  · intro a b
    rw [hS]
    exact Set.mem_prod
  · intro a b
    conv_lhs => rw [hproj]
    exact Set.mem_prod

/-- Cartesian rectangles are closed under intersection. -/
theorem IsCartesianRectangle.inter {α : Type u} {β : Type v} {S₁ S₂ : Set (α × β)}
    (h₁ : IsCartesianRectangle S₁) (h₂ : IsCartesianRectangle S₂) :
    IsCartesianRectangle (S₁ ∩ S₂) := by
  rw [isCartesianRectangle_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨A₁, B₁, rfl⟩
  rcases h₂ with ⟨A₂, B₂, rfl⟩
  exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, Set.prod_inter_prod⟩

/-- Cartesian rectangles are closed under preimage along `Prod.map f g`. -/
theorem IsCartesianRectangle.preimage_prodMap {α : Type u} {β : Type v}
    {α' : Type u'} {β' : Type v'} {S : Set (α × β)}
    (hS : IsCartesianRectangle S) (f : α' → α) (g : β' → β) :
    IsCartesianRectangle (Prod.map f g ⁻¹' S) := by
  rw [isCartesianRectangle_def] at hS ⊢
  exact hS.comap f g

/-! #### Bridge Between Very-Well-Behaved Lenses and Cartesian Rectangles -/

namespace LensOptic

/-- A subset `U : Set S` is a box subset with respect to a lens `L : LensOptic S V` if it is
closed under combining the complement of one element with the view of another via `L.put`. -/
def IsBoxSubset {S : Type u} {V : Type v} (L : LensOptic S V) (U : Set S) : Prop :=
  ∀ s₁ ∈ U, ∀ s₂ ∈ U, L.put s₁ (L.view s₂) ∈ U

/-- Definitional unfolding of `LensOptic.IsBoxSubset`. -/
theorem isBoxSubset_def {S : Type u} {V : Type v} (L : LensOptic S V) (U : Set S) :
    L.IsBoxSubset U = (∀ s₁ ∈ U, ∀ s₂ ∈ U, L.put s₁ (L.view s₂) ∈ U) := by
  rfl

/-- Under a constant-complement decomposition `e : S ≃ V × C`, `U` is a box subset iff its
image `e '' U` is a Cartesian rectangle in `V × C`. -/
theorem isBoxSubset_iff_image_isCartesianRectangle {S : Type u} {V : Type v} {C : Type w}
    (L : LensOptic S V) (e : S ≃ V × C)
    (hview : ∀ s : S, (e s).1 = L.view s)
    (hput : ∀ (s : S) (v : V), e (L.put s v) = (v, (e s).2))
    (U : Set S) :
    L.IsBoxSubset U ↔ IsCartesianRectangle (e '' U) := by
  constructor
  · intro hU v₁ v₂ c₁ c₂ h₁ h₂
    rcases h₁ with ⟨s₁, hs₁, he₁⟩
    rcases h₂ with ⟨s₂, hs₂, he₂⟩
    refine ⟨L.put s₂ (L.view s₁), hU s₂ hs₂ s₁ hs₁, ?_⟩
    rw [hput, ← hview, he₁, he₂]
  · intro hrect s₁ hs₁ s₂ hs₂
    have hmem : ((e s₂).1, (e s₁).2) ∈ e '' U :=
      hrect (e s₂).1 (e s₁).1 (e s₂).2 (e s₁).2
        ⟨s₂, hs₂, Prod.mk.eta⟩ ⟨s₁, hs₁, Prod.mk.eta⟩
    rcases hmem with ⟨s₃, hs₃, he₃⟩
    have hEq : L.put s₁ (L.view s₂) = s₃ := by
      apply e.injective
      rw [hput, ← hview, he₃]
    rwa [hEq]

/-- Under a constant-complement decomposition `e : S ≃ V × C`, `U` is a box subset iff it is
the preimage `e ⁻¹' (A ×ˢ B)` of a Cartesian rectangle. -/
theorem isBoxSubset_iff_exists_preimage_prod {S : Type u} {V : Type v} {C : Type w}
    (L : LensOptic S V) (e : S ≃ V × C)
    (hview : ∀ s : S, (e s).1 = L.view s)
    (hput : ∀ (s : S) (v : V), e (L.put s v) = (v, (e s).2))
    (U : Set S) :
    L.IsBoxSubset U ↔ ∃ (A : Set V) (B : Set C), U = e ⁻¹' (A ×ˢ B) := by
  rw [L.isBoxSubset_iff_image_isCartesianRectangle e hview hput U, isCartesianRectangle_iff]
  constructor
  · rintro ⟨A, B, hEq⟩
    refine ⟨A, B, Set.ext fun s ↦ ?_⟩
    constructor
    · intro hs
      have : e s ∈ e '' U := ⟨s, hs, rfl⟩
      rwa [hEq] at this
    · intro hs
      have : e s ∈ e '' U := by rwa [hEq]
      rcases this with ⟨s', hs', he⟩
      rwa [← e.injective he]
  · rintro ⟨A, B, rfl⟩
    refine ⟨A, B, Set.ext fun p ↦ ?_⟩
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · intro hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simpa [Set.mem_preimage, e.apply_symm_apply] using hp

/-- Intrinsic quotient characterization: for a very-well-behaved lens `L`, a subset `U : Set S`
is a box subset iff membership in `U` factors into independent conditions on the view and the
complement quotient class. -/
theorem isBoxSubset_iff_exists_quotient_prod {S : Type u} {V : Type v} {L : LensOptic S V}
    (hL : IsVeryWellBehavedLens L) (U : Set S) :
    L.IsBoxSubset U ↔
      ∃ (A : Set V) (B : Set (Quotient (L.complementSetoid hL))),
        U = {s : S | L.view s ∈ A ∧ Quotient.mk (L.complementSetoid hL) s ∈ B} := by
  rw [L.isBoxSubset_iff_exists_preimage_prod (L.complementQuotientEquiv hL)
    (L.complementQuotientEquiv_fst hL) (L.complementQuotientEquiv_put hL) U]
  rfl

end LensOptic

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

/-- A non-trivial affine shear lens on `ℤ × ℤ` viewing the sum `x + y` and updating `x` while
preserving `y`. -/
def shearLens : LensOptic (ℤ × ℤ) ℤ where
  view p := p.1 + p.2
  put p v := (v - p.2, p.2)

/-- `shearLens` is very-well-behaved. -/
theorem isVeryWellBehavedLens_shearLens : IsVeryWellBehavedLens shearLens := by
  refine ⟨fun ⟨x, y⟩ ↦ ?_, fun ⟨_, y⟩ v ↦ ?_, fun _ _ _ ↦ rfl⟩
  · exact Prod.ext (Int.add_sub_cancel x y) rfl
  · exact Int.sub_add_cancel v y

/-- `shearLens` is genuinely distinct from the trivial first-projection lens. -/
theorem shearLens_ne_fst : shearLens ≠ LensOptic.fst ℤ ℤ := by
  intro h
  have hv := congrArg (fun L : LensOptic (ℤ × ℤ) ℤ ↦ L.view (0, 1)) h
  exact absurd hv (by decide)

/-- A non-trivial finite Boolean XOR lens on `Bool × Bool` viewing `xor a b`. -/
def xorLens : LensOptic (Bool × Bool) Bool where
  view p := Bool.xor p.1 p.2
  put p v := (Bool.xor v p.2, p.2)

/-- `xorLens` is very-well-behaved. -/
theorem isVeryWellBehavedLens_xorLens : IsVeryWellBehavedLens xorLens := by
  refine ⟨fun ⟨a, b⟩ ↦ ?_, fun ⟨a, b⟩ v ↦ ?_, fun ⟨a, b⟩ v₁ v₂ ↦ ?_⟩
  · apply Prod.ext
    · dsimp only [xorLens]
      rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rfl
  · dsimp only [xorLens]
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rfl

/-- `xorLens` is genuinely distinct from `LensOptic.fst Bool Bool`. -/
theorem xorLens_ne_fst : xorLens ≠ LensOptic.fst Bool Bool := by
  intro h
  have hv := congrArg (fun L : LensOptic (Bool × Bool) Bool ↦ L.view (false, true)) h
  exact absurd hv (by decide)

/-- A change-counting lens on `Bool × ℕ` that increments the counter whenever the view changes.
It satisfies `GetPut` and `PutGet` but violates `PutPut`. -/
def counterLens : LensOptic (Bool × ℕ) Bool where
  view p := p.1
  put p v := if p.1 = v then p else (v, p.2 + 1)

/-- `counterLens` satisfies `IsWellBehavedLens`. -/
theorem isWellBehavedLens_counterLens : IsWellBehavedLens counterLens := by
  refine ⟨fun ⟨b, n⟩ ↦ ?_, fun ⟨b, n⟩ v ↦ ?_⟩
  · simp [counterLens]
  · simp only [counterLens]
    split_ifs with h
    · exact h
    · rfl

/-- `counterLens` violates `PutPut` and hence is not very-well-behaved. -/
theorem not_isVeryWellBehavedLens_counterLens : ¬ IsVeryWellBehavedLens counterLens := by
  intro h
  have hpp := h.putPut (false, 0) true false
  simp only [counterLens] at hpp
  exact absurd hpp (by decide)

/-- Strict separation between well-behaved and very-well-behaved lenses: there exists a
well-behaved lens that fails `PutPut`. -/
theorem exists_wellBehaved_not_veryWellBehaved_lens :
    ∃ (S V : Type) (L : LensOptic S V),
      IsWellBehavedLens L ∧ ¬ IsVeryWellBehavedLens L :=
  ⟨Bool × ℕ, Bool, counterLens, isWellBehavedLens_counterLens,
    not_isVeryWellBehavedLens_counterLens⟩

/-- Sharpness of `[Nonempty V]` in `lawfulLens_complement_equiv`: when `V` is empty, the
same lens admits constant-complement decompositions with non-equivalent complements `Unit`
and `Bool`. -/
theorem exists_non_equiv_complements_of_isEmpty :
    ∃ (e₁ : PEmpty ≃ PEmpty × Unit) (e₂ : PEmpty ≃ PEmpty × Bool),
      ((∀ s, (e₁ s).1 = (LensOptic.id PEmpty).view s) ∧
        (∀ s v, e₁ ((LensOptic.id PEmpty).put s v) = (v, (e₁ s).2))) ∧
      ((∀ s, (e₂ s).1 = (LensOptic.id PEmpty).view s) ∧
        (∀ s v, e₂ ((LensOptic.id PEmpty).put s v) = (v, (e₂ s).2))) ∧
      IsEmpty (Unit ≃ Bool) := by
  refine ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _,
    ⟨fun s ↦ s.elim, fun s _ ↦ s.elim⟩,
    ⟨fun s ↦ s.elim, fun s _ ↦ s.elim⟩, ?_⟩
  refine ⟨fun φ ↦ ?_⟩
  have hne : φ.symm false ≠ φ.symm true := fun h ↦ by
    have := congrArg φ h
    simp only [Equiv.apply_symm_apply] at this
    exact Bool.false_ne_true this
  exact hne (Subsingleton.elim _ _)

/-- A non-trivial rectangular relation on `Fin 3 × Bool`. -/
def finBoolRectRel (n : Fin 3) (b : Bool) : Prop :=
  n.val < 2 ∧ b = true

/-- `finBoolRectRel` is a nonempty rectangular relation. -/
theorem isRectangularRelation_finBoolRectRel :
    IsRectangularRelation finBoolRectRel ∧ ∃ n b, finBoolRectRel n b := by
  refine ⟨fun _ _ _ _ h₁ h₂ ↦ ⟨h₁.1, h₂.2⟩, (0 : Fin 3), true, ?_⟩
  exact ⟨by rw [Fin.val_zero]; decide, rfl⟩

/-- Equality on `Bool` is not a rectangular relation. -/
theorem not_isRectangularRelation_eq_bool :
    ¬ IsRectangularRelation (Eq : Bool → Bool → Prop) := by
  intro h
  have hft : false = true := h false true false true rfl rfl
  exact Bool.false_ne_true hft

/-- Existence of a binary relation that is not rectangular. -/
theorem exists_not_isRectangularRelation :
    ∃ (α β : Type) (R : α → β → Prop), ¬ IsRectangularRelation R :=
  ⟨Bool, Bool, Eq, not_isRectangularRelation_eq_bool⟩

/-- Sharpness of nonemptiness in `rectangularRelation_factors_unique`: the empty relation on
`Bool × Bool` admits distinct factorizations `(∅, ∅)` and `(∅, Set.univ)`. -/
theorem exists_distinct_factors_empty_relation :
    ∃ (A₁ A₂ B₁ B₂ : Set Bool),
      (∀ a b : Bool, False ↔ a ∈ A₁ ∧ b ∈ B₁) ∧
      (∀ a b : Bool, False ↔ a ∈ A₂ ∧ b ∈ B₂) ∧
      (A₁, B₁) ≠ (A₂, B₂) := by
  refine ⟨∅, ∅, ∅, Set.univ, ?_, ?_, ?_⟩
  · intro a b
    simp [Set.mem_empty_iff_false]
  · intro a b
    simp [Set.mem_empty_iff_false]
  · intro h
    have hB : (∅ : Set Bool) = Set.univ := congrArg Prod.snd h
    have hmem : true ∈ (∅ : Set Bool) := by
      rw [hB]
      exact Set.mem_univ true
    exact hmem

/-- Sharpness witness for `LensOptic.IsBoxSubset`: the diagonal of `Bool × Bool` is not a box
subset for `LensOptic.fst Bool Bool`. -/
theorem not_isBoxSubset_diag_fst :
    ¬ (LensOptic.fst Bool Bool).IsBoxSubset {p : Bool × Bool | p.1 = p.2} := by
  intro h
  have hput := h (true, true) rfl (false, false) rfl
  simp [LensOptic.fst_view, LensOptic.fst_put] at hput

end

end PaperLib.Data.Prod.ProdLensComplement
