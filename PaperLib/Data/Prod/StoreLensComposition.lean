module

public import PaperLib.Data.Prod.StoreComonadLens
public import PaperLib.Data.Prod.TambaraLovaszCancel
public import PaperLib.Data.Prod.ProdLensComplement
public import Mathlib.Logic.Equiv.Defs

import PaperLib.CategoryTheory.Monad.ComonadicComparison
import PaperLib.CategoryTheory.Functor.PolynomialFunctor.Basic
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Subtype
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic

/-!
# Product-Splitting Lenses, Yoneda Equivalences, Constant Complements, and Store Coalgebras

This module builds on the canonical `LensOptic`, `IsWellBehavedLens`, and `IsVeryWellBehavedLens`
theory from `PaperLib.Data.Prod.ProdLensComplement` and the Store comonad coalgebra equivalence
from `PaperLib.Data.Prod.StoreComonadLens` to establish:

1. **Product splittings, congruence transport, and monoidal coherence on `LensOptic`.**
   Defines `ofProdEquiv (e : S ≃ A × C) : LensOptic S A` and `equivCongr` transporting
   `LensOptic` along state and view equivalences, proves `IsVeryWellBehavedLens` closure, and
   establishes projection and symmetric-monoidal coherence laws (`prod_fst_comp`, `prod_snd_comp`,
   `prod_assoc_comp`, `prod_comm_comp`, `equivCongr_prodAssoc`, `equivCongr_prodComm`).
2. **Upstream bridges, van Laarhoven Yoneda representation, and polynomial morphisms.**
   Constructs canonical equivalences from `LensOptic S A` to
   `PaperLib.CategoryTheory.CartesianLens`, `ConcreteLens`, `VanLaarhovenLens`,
   `(S → (store A).evalObj S)`, and polynomial functor morphisms `store S ⟶ store A`,
   characterizing `IsVeryWellBehavedLens` via `CartesianLens.IsVeryWellBehaved`,
   `TambaraLovaszCancel.LawfulLens`, and `LawfulVanLaarhovenStore`.
3. **Bancilhon–Spyratos constant-complement theorem on `LensOptic`.**
   Constructs `lawfulLensEquivConstantComplementSplit` into `ConstantComplementSplit S A a₀`,
   proves `isVeryWellBehavedLens_iff_exists_constantComplement` for `[Nonempty A]`, and handles
   the empty-view boundary `[IsEmpty A]` (`isEmpty_of_lensOptic_isEmpty`,
   `isVeryWellBehavedLens_of_isEmpty`).
4. **Eilenberg–Moore coalgebras of the Store comonad.**
   Establishes `lawfulLensEquivStoreComonadCoalgebra`, `sigmaLawfulLensEquivLawfulLensOver`,
   `sigmaLawfulLensEquivStoreComonadCoalgebra`, `storeComonadCoalgebraEquivTensorProductAdjunction`,
   and `sigmaLawfulLensEquivAdjunctionCoalgebra`, connecting `LensOptic` directly to
   `LawfulLensOver` (whose morphisms are already identified with Store coalgebra morphisms by
   `storeComonadCoalgebraEquivLawfulLensOver`).
5. **Concrete examples and axiom independence.**
   Exhibits concrete very-well-behaved product and sequential `LensOptic` examples
   (`positiveProdLens`, `positiveSeqLens`), three counterexamples on `Bool` separating the lens
   laws (`lensFailGetPut`, `lensFailPutGet`, `lensFailPutPut`), and a counterexample
   `exists_not_veryWellBehaved_isConstantComplement` showing that a constant complement without
   `putGet` does not imply very-well-behavedness.

All results are proved under standard Lean axioms.

## Main declarations

`ofProdEquiv`, `equivCongr`, `prod_fst_comp`, `prod_snd_comp`, `prod_assoc_comp`,
`prod_comm_comp`, `lensOpticEquivCartesianLens`, `lawfulLensOpticEquivCartesianSubtype`,
`lensOpticEquivConcreteLens`, `isVeryWellBehavedLens_iff_concreteLawfulLens`,
`lensOpticEquivVanLaarhovenStoreLens`, `LawfulVanLaarhovenStore`,
`isVeryWellBehavedLens_iff_vanLaarhovenStoreLaws`, `lensOpticEquivStoreEvalCoalgMap`,
`lensOpticEquivStorePolyHom`, `ConstantComplementSplit`,
`lawfulLensEquivConstantComplementSplit`, `IsConstantComplement`,
`isVeryWellBehavedLens_iff_exists_constantComplement`,
`lawfulLensEquivStoreComonadCoalgebra`, `sigmaLawfulLensEquivLawfulLensOver`,
`sigmaLawfulLensEquivStoreComonadCoalgebra`,
`storeComonadCoalgebraEquivTensorProductAdjunction`, and
`sigmaLawfulLensEquivAdjunctionCoalgebra`.
-/

public section

namespace PaperLib.Data.Prod.StoreLensComposition

open PaperLib.Data.Prod.ProdLensComplement

universe u v w w₁ w₂ u₁ u₂ v₁ v₂

/-! ### Section 1: Product Splittings, Congruence Transport, and Monoidal Coherence -/

/-- Lens optic induced by a cartesian product decomposition `e : S ≃ A × C`. -/
def ofProdEquiv {S : Type u} {A : Type v} {C : Type w} (e : S ≃ A × C) : LensOptic S A where
  view s := (e s).1
  put s a := e.symm (a, (e s).2)

/-- Definitional unfolding of `ofProdEquiv`. -/
theorem ofProdEquiv_def {S : Type u} {A : Type v} {C : Type w} (e : S ≃ A × C) :
    ofProdEquiv e = ⟨fun s ↦ (e s).1, fun s a ↦ e.symm (a, (e s).2)⟩ := by rfl

@[simp, grind =] theorem ofProdEquiv_view {S : Type u} {A : Type v} {C : Type w}
    (e : S ≃ A × C) (s : S) : (ofProdEquiv e).view s = (e s).1 := by rfl

@[simp, grind =] theorem ofProdEquiv_put {S : Type u} {A : Type v} {C : Type w}
    (e : S ≃ A × C) (s : S) (a : A) :
    (ofProdEquiv e).put s a = e.symm (a, (e s).2) := by rfl

/-- Every product-splitting lens optic `ofProdEquiv e` is very-well-behaved. -/
theorem isVeryWellBehavedLens_ofProdEquiv {S : Type u} {A : Type v} {C : Type w}
    (e : S ≃ A × C) : IsVeryWellBehavedLens (ofProdEquiv e) := by
  have heq : ofProdEquiv e = (LensOptic.fst A C).comp (LensOptic.ofEquiv e) := by
    ext s <;> simp
  rw [heq]
  exact (isVeryWellBehavedLens_fst A C).comp (isVeryWellBehavedLens_ofEquiv e)

/-- Equivalence transporting lens optics along equivalences of state and view types. -/
def equivCongr {S₁ : Type u₁} {S₂ : Type u₂} {A₁ : Type v₁} {A₂ : Type v₂}
    (eS : S₁ ≃ S₂) (eA : A₁ ≃ A₂) : LensOptic S₁ A₁ ≃ LensOptic S₂ A₂ where
  toFun l :=
    { view := fun s₂ ↦ eA (l.view (eS.symm s₂))
      put := fun s₂ a₂ ↦ eS (l.put (eS.symm s₂) (eA.symm a₂)) }
  invFun l :=
    { view := fun s₁ ↦ eA.symm (l.view (eS s₁))
      put := fun s₁ a₁ ↦ eS.symm (l.put (eS s₁) (eA a₁)) }
  left_inv l := by ext s₁ <;> simp [eS.symm_apply_apply, eA.symm_apply_apply]
  right_inv l := by ext s₂ <;> simp [eS.apply_symm_apply, eA.apply_symm_apply]

/-- Definitional unfolding of `equivCongr`. -/
theorem equivCongr_def {S₁ : Type u₁} {S₂ : Type u₂} {A₁ : Type v₁} {A₂ : Type v₂}
    (eS : S₁ ≃ S₂) (eA : A₁ ≃ A₂) (l : LensOptic S₁ A₁) :
    equivCongr eS eA l =
      ⟨fun s₂ ↦ eA (l.view (eS.symm s₂)),
        fun s₂ a₂ ↦ eS (l.put (eS.symm s₂) (eA.symm a₂))⟩ := by rfl

@[simp, grind =] theorem equivCongr_apply_view {S₁ : Type u₁} {S₂ : Type u₂} {A₁ : Type v₁}
    {A₂ : Type v₂} (eS : S₁ ≃ S₂) (eA : A₁ ≃ A₂) (l : LensOptic S₁ A₁) (s₂ : S₂) :
    (equivCongr eS eA l).view s₂ = eA (l.view (eS.symm s₂)) := by rfl

@[simp, grind =] theorem equivCongr_apply_put {S₁ : Type u₁} {S₂ : Type u₂} {A₁ : Type v₁}
    {A₂ : Type v₂} (eS : S₁ ≃ S₂) (eA : A₁ ≃ A₂) (l : LensOptic S₁ A₁)
    (s₂ : S₂) (a₂ : A₂) :
    (equivCongr eS eA l).put s₂ a₂ = eS (l.put (eS.symm s₂) (eA.symm a₂)) := by rfl

@[simp, grind =] theorem equivCongr_symm_apply_view {S₁ : Type u₁} {S₂ : Type u₂} {A₁ : Type v₁}
    {A₂ : Type v₂} (eS : S₁ ≃ S₂) (eA : A₁ ≃ A₂) (l : LensOptic S₂ A₂) (s₁ : S₁) :
    ((equivCongr eS eA).symm l).view s₁ = eA.symm (l.view (eS s₁)) := by rfl

@[simp, grind =] theorem equivCongr_symm_apply_put {S₁ : Type u₁} {S₂ : Type u₂} {A₁ : Type v₁}
    {A₂ : Type v₂} (eS : S₁ ≃ S₂) (eA : A₁ ≃ A₂) (l : LensOptic S₂ A₂)
    (s₁ : S₁) (a₁ : A₁) :
    ((equivCongr eS eA).symm l).put s₁ a₁ = eS.symm (l.put (eS s₁) (eA a₁)) := by rfl

@[simp] theorem equivCongr_refl {S : Type u} {A : Type v} (l : LensOptic S A) :
    equivCongr (Equiv.refl S) (Equiv.refl A) l = l := by
  ext s <;> rfl

theorem equivCongr_trans {S₁ : Type u₁} {S₂ : Type u₂} {S₃ : Type w₁}
    {A₁ : Type v₁} {A₂ : Type v₂} {A₃ : Type w₂}
    (eS₁ : S₁ ≃ S₂) (eS₂ : S₂ ≃ S₃) (eA₁ : A₁ ≃ A₂) (eA₂ : A₂ ≃ A₃) (l : LensOptic S₁ A₁) :
    equivCongr (eS₁.trans eS₂) (eA₁.trans eA₂) l =
      equivCongr eS₂ eA₂ (equivCongr eS₁ eA₁ l) := by
  ext s₃ <;> rfl

/-- First-projection naturality of product lenses under well-behavedness of the second factor. -/
theorem prod_fst_comp {S₁ : Type u₁} {A₁ : Type v₁} {S₂ : Type u₂} {A₂ : Type v₂}
    (l₁ : LensOptic S₁ A₁) {l₂ : LensOptic S₂ A₂} (h₂ : IsWellBehavedLens l₂) :
    (LensOptic.fst A₁ A₂).comp (l₁.prod l₂) = l₁.comp (LensOptic.fst S₁ S₂) := by
  ext ⟨s₁, s₂⟩
  · simp
  · simp
  · simp [h₂.getPut s₂]

/-- Second-projection naturality of product lenses under well-behavedness of the first factor. -/
theorem prod_snd_comp {S₁ : Type u₁} {A₁ : Type v₁} {S₂ : Type u₂} {A₂ : Type v₂}
    {l₁ : LensOptic S₁ A₁} (h₁ : IsWellBehavedLens l₁) (l₂ : LensOptic S₂ A₂) :
    (LensOptic.snd A₁ A₂).comp (l₁.prod l₂) = l₂.comp (LensOptic.snd S₁ S₂) := by
  ext ⟨s₁, s₂⟩
  · simp
  · simp [h₁.getPut s₁]
  · simp

/-- Associator coherence for parallel products of lens optics. -/
theorem prod_assoc_comp {S₁ : Type u₁} {S₂ : Type u₂} {S₃ : Type w₁}
    {A₁ : Type v₁} {A₂ : Type v₂} {A₃ : Type w₂}
    (l₁ : LensOptic S₁ A₁) (l₂ : LensOptic S₂ A₂) (l₃ : LensOptic S₃ A₃) :
    (LensOptic.ofEquiv (Equiv.prodAssoc A₁ A₂ A₃)).comp ((l₁.prod l₂).prod l₃) =
      (l₁.prod (l₂.prod l₃)).comp (LensOptic.ofEquiv (Equiv.prodAssoc S₁ S₂ S₃)) := by
  ext ⟨⟨s₁, s₂⟩, s₃⟩ <;> simp

/-- Symmetry braiding coherence for parallel products of lens optics. -/
theorem prod_comm_comp {S₁ : Type u₁} {S₂ : Type u₂} {A₁ : Type v₁} {A₂ : Type v₂}
    (l₁ : LensOptic S₁ A₁) (l₂ : LensOptic S₂ A₂) :
    (LensOptic.ofEquiv (Equiv.prodComm A₁ A₂)).comp (l₁.prod l₂) =
      (l₂.prod l₁).comp (LensOptic.ofEquiv (Equiv.prodComm S₁ S₂)) := by
  ext ⟨s₁, s₂⟩ <;> simp

/-- Congruence transport along `Equiv.prodAssoc` commutes with ternary products. -/
theorem equivCongr_prodAssoc {S₁ : Type u₁} {S₂ : Type u₂} {S₃ : Type w₁}
    {A₁ : Type v₁} {A₂ : Type v₂} {A₃ : Type w₂}
    (l₁ : LensOptic S₁ A₁) (l₂ : LensOptic S₂ A₂) (l₃ : LensOptic S₃ A₃) :
    equivCongr (Equiv.prodAssoc S₁ S₂ S₃) (Equiv.prodAssoc A₁ A₂ A₃)
        ((l₁.prod l₂).prod l₃) = l₁.prod (l₂.prod l₃) := by
  ext ⟨s₁, s₂, s₃⟩ <;> simp

/-- Congruence transport along `Equiv.prodComm` swaps product lens factors. -/
theorem equivCongr_prodComm {S₁ : Type u₁} {S₂ : Type u₂} {A₁ : Type v₁} {A₂ : Type v₂}
    (l₁ : LensOptic S₁ A₁) (l₂ : LensOptic S₂ A₂) :
    equivCongr (Equiv.prodComm S₁ S₂) (Equiv.prodComm A₁ A₂) (l₁.prod l₂) = l₂.prod l₁ := by
  ext ⟨s₂, s₁⟩ <;> simp

/-- Congruence transport preserves `IsVeryWellBehavedLens`. -/
theorem isVeryWellBehavedLens_equivCongr {S₁ : Type u₁} {S₂ : Type u₂}
    {A₁ : Type v₁} {A₂ : Type v₂} (eS : S₁ ≃ S₂) (eA : A₁ ≃ A₂)
    {l : LensOptic S₁ A₁} (hl : IsVeryWellBehavedLens l) :
    IsVeryWellBehavedLens (equivCongr eS eA l) := by
  rw [isVeryWellBehavedLens_iff]
  refine ⟨fun s₂ ↦ ?_, fun s₂ a₂ ↦ ?_, fun s₂ a₂ a₂' ↦ ?_⟩
  · simp [hl.getPut]
  · simp [hl.putGet]
  · simp [hl.putPut]

/-- Equivalence transport preserves and reflects `IsVeryWellBehavedLens`. -/
theorem isVeryWellBehavedLens_equivCongr_iff {S₁ : Type u₁} {S₂ : Type u₂}
    {A₁ : Type v₁} {A₂ : Type v₂} (eS : S₁ ≃ S₂) (eA : A₁ ≃ A₂) (l : LensOptic S₁ A₁) :
    IsVeryWellBehavedLens (equivCongr eS eA l) ↔ IsVeryWellBehavedLens l := by
  refine ⟨fun h ↦ ?_, fun h ↦ isVeryWellBehavedLens_equivCongr eS eA h⟩
  have hback := isVeryWellBehavedLens_equivCongr eS.symm eA.symm h
  have heq : equivCongr eS.symm eA.symm (equivCongr eS eA l) = l := by
    ext s₁ <;> simp
  rwa [heq] at hback

/-! ### Section 1b: Upstream Lens Bridges, Van Laarhoven Yoneda, and Polynomial Morphisms -/

section UpstreamBridges

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
open PaperLib.CategoryTheory (CartesianLens)

/-- Canonical same-universe equivalence between `LensOptic S A` and
`PaperLib.CategoryTheory.CartesianLens (Type u) A S`. -/
@[expose] def lensOpticEquivCartesianLens (S A : Type u) :
    LensOptic S A ≃ CartesianLens (Type u) A S where
  toFun l := CartesianLens.mkType l.view (fun p ↦ l.put p.1 p.2)
  invFun c := ⟨c.get, fun s a ↦ c.put (s, a)⟩
  left_inv _ := rfl
  right_inv _ := by ext <;> rfl

/-- Definitional unfolding of `lensOpticEquivCartesianLens`. -/
theorem lensOpticEquivCartesianLens_def (S A : Type u) (l : LensOptic S A) :
    lensOpticEquivCartesianLens S A l =
      CartesianLens.mkType l.view (fun p ↦ l.put p.1 p.2) := rfl

@[simp, grind =] theorem lensOpticEquivCartesianLens_apply_get (S A : Type u)
    (l : LensOptic S A) (s : S) :
    (lensOpticEquivCartesianLens S A l).get s = l.view s := rfl

@[simp, grind =] theorem lensOpticEquivCartesianLens_apply_put (S A : Type u)
    (l : LensOptic S A) (p : S ⊗ A) :
    dsimp% (lensOpticEquivCartesianLens S A l).put p = l.put p.1 p.2 := rfl

@[simp, grind =] theorem lensOpticEquivCartesianLens_symm_apply_view (S A : Type u)
    (c : CartesianLens (Type u) A S) (s : S) :
    ((lensOpticEquivCartesianLens S A).symm c).view s = c.get s := rfl

@[simp, grind =] theorem lensOpticEquivCartesianLens_symm_apply_put (S A : Type u)
    (c : CartesianLens (Type u) A S) (s : S) (a : A) :
    ((lensOpticEquivCartesianLens S A).symm c).put s a = c.put (s, a) := rfl

theorem lensOpticEquivCartesianLens_id (S : Type u) :
    lensOpticEquivCartesianLens S S (LensOptic.id S) = CartesianLens.id S := by
  ext s
  · exact LensOptic.id_view s
  · exact LensOptic.id_put s.1 s.2

theorem lensOpticEquivCartesianLens_comp {S A B : Type u}
    (l₂ : LensOptic A B) (l₁ : LensOptic S A) :
    lensOpticEquivCartesianLens S B (l₂.comp l₁) =
      (lensOpticEquivCartesianLens A B l₂).comp (lensOpticEquivCartesianLens S A l₁) := by
  ext s
  · exact LensOptic.comp_view l₂ l₁ s
  · exact LensOptic.comp_put l₂ l₁ s.1 s.2

/-- Characterization of `IsVeryWellBehavedLens` via
`PaperLib.CategoryTheory.CartesianLens.IsVeryWellBehaved`. -/
theorem isVeryWellBehavedLens_iff_cartesianIsVeryWellBehaved {S A : Type u}
    (l : LensOptic S A) :
    IsVeryWellBehavedLens l ↔ (lensOpticEquivCartesianLens S A l).IsVeryWellBehaved := by
  rw [isVeryWellBehavedLens_iff, CartesianLens.isVeryWellBehaved_type_iff]
  exact ⟨fun ⟨hgp, hpg, hpp⟩ ↦ ⟨hpg, hgp, hpp⟩, fun ⟨hpg, hgp, hpp⟩ ↦ ⟨hgp, hpg, hpp⟩⟩

/-- Canonical equivalence between `{ l : LensOptic S A // IsVeryWellBehavedLens l }` and
very-well-behaved cartesian lenses `{ l : CartesianLens (Type u) A S // l.IsVeryWellBehaved }`. -/
@[expose] def lawfulLensOpticEquivCartesianSubtype (S A : Type u) :
    { l : LensOptic S A // IsVeryWellBehavedLens l } ≃
      { l : CartesianLens (Type u) A S // l.IsVeryWellBehaved } where
  toFun x := ⟨lensOpticEquivCartesianLens S A x.1,
    (isVeryWellBehavedLens_iff_cartesianIsVeryWellBehaved x.1).mp x.2⟩
  invFun y := ⟨(lensOpticEquivCartesianLens S A).symm y.1,
    (isVeryWellBehavedLens_iff_cartesianIsVeryWellBehaved _).mpr
      (by rw [(lensOpticEquivCartesianLens S A).apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext ((lensOpticEquivCartesianLens S A).left_inv x.1)
  right_inv y := Subtype.ext ((lensOpticEquivCartesianLens S A).right_inv y.1)

@[simp, grind =] theorem lawfulLensOpticEquivCartesianSubtype_apply_val {S A : Type u}
    (x : { l : LensOptic S A // IsVeryWellBehavedLens l }) :
    (lawfulLensOpticEquivCartesianSubtype S A x).1 = lensOpticEquivCartesianLens S A x.1 := rfl

@[simp, grind =] theorem lawfulLensOpticEquivCartesianSubtype_symm_apply_val {S A : Type u}
    (y : { l : CartesianLens (Type u) A S // l.IsVeryWellBehaved }) :
    ((lawfulLensOpticEquivCartesianSubtype S A).symm y).1 =
      (lensOpticEquivCartesianLens S A).symm y.1 := rfl

end UpstreamBridges

/-- Canonical same-universe equivalence between `LensOptic S A` and
`PaperLib.Data.Prod.TambaraLovaszCancel.ConcreteLens S S A A`. -/
@[expose] def lensOpticEquivConcreteLens (S A : Type u) :
    LensOptic S A ≃ PaperLib.Data.Prod.TambaraLovaszCancel.ConcreteLens S S A A where
  toFun l := ⟨l.view, l.put⟩
  invFun l := ⟨l.get, l.put⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `lensOpticEquivConcreteLens`. -/
theorem lensOpticEquivConcreteLens_def (S A : Type u) (l : LensOptic S A) :
    lensOpticEquivConcreteLens S A l = ⟨l.view, l.put⟩ := rfl

@[simp, grind =] theorem lensOpticEquivConcreteLens_apply_get (S A : Type u)
    (l : LensOptic S A) (s : S) :
    (lensOpticEquivConcreteLens S A l).get s = l.view s := rfl

@[simp, grind =] theorem lensOpticEquivConcreteLens_apply_put (S A : Type u)
    (l : LensOptic S A) (s : S) (a : A) :
    (lensOpticEquivConcreteLens S A l).put s a = l.put s a := rfl

@[simp, grind =] theorem lensOpticEquivConcreteLens_symm_apply_view (S A : Type u)
    (l : PaperLib.Data.Prod.TambaraLovaszCancel.ConcreteLens S S A A) (s : S) :
    ((lensOpticEquivConcreteLens S A).symm l).view s = l.get s := rfl

@[simp, grind =] theorem lensOpticEquivConcreteLens_symm_apply_put (S A : Type u)
    (l : PaperLib.Data.Prod.TambaraLovaszCancel.ConcreteLens S S A A) (s : S) (a : A) :
    ((lensOpticEquivConcreteLens S A).symm l).put s a = l.put s a := rfl

theorem lensOpticEquivConcreteLens_id (S : Type u) :
    lensOpticEquivConcreteLens S S (LensOptic.id S) =
      PaperLib.Data.Prod.TambaraLovaszCancel.ConcreteLens.idLens S S := by
  apply PaperLib.Data.Prod.TambaraLovaszCancel.ConcreteLens.ext
  · funext s
    simp [PaperLib.Data.Prod.TambaraLovaszCancel.ConcreteLens.idLens_get]
  · funext s a
    simp [PaperLib.Data.Prod.TambaraLovaszCancel.ConcreteLens.idLens_put]

theorem lensOpticEquivConcreteLens_comp {S A B : Type u}
    (l₂ : LensOptic A B) (l₁ : LensOptic S A) :
    lensOpticEquivConcreteLens S B (l₂.comp l₁) =
      (lensOpticEquivConcreteLens S A l₁).comp (lensOpticEquivConcreteLens A B l₂) := by
  apply PaperLib.Data.Prod.TambaraLovaszCancel.ConcreteLens.ext
  · funext s
    simp [PaperLib.Data.Prod.TambaraLovaszCancel.ConcreteLens.comp_get]
  · funext s b
    simp [PaperLib.Data.Prod.TambaraLovaszCancel.ConcreteLens.comp_put]

/-- Characterization of `IsVeryWellBehavedLens` via
`PaperLib.Data.Prod.TambaraLovaszCancel.LawfulLens`. -/
theorem isVeryWellBehavedLens_iff_concreteLawfulLens {S A : Type u} (l : LensOptic S A) :
    IsVeryWellBehavedLens l ↔
      PaperLib.Data.Prod.TambaraLovaszCancel.LawfulLens
        (lensOpticEquivConcreteLens S A l) := by
  rw [isVeryWellBehavedLens_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun h ↦ ⟨h.get_put, h.put_get, h.put_put⟩⟩

/-- Yoneda equivalence identifying `LensOptic S A` with
`PaperLib.Data.Prod.TambaraLovaszCancel.VanLaarhovenLens S S A A`, composed from
`lensOpticEquivConcreteLens` and
`PaperLib.Data.Prod.TambaraLovaszCancel.concreteLensEquivVanLaarhoven`. -/
def lensOpticEquivVanLaarhovenStoreLens (S A : Type u) :
    LensOptic S A ≃ PaperLib.Data.Prod.TambaraLovaszCancel.VanLaarhovenLens S S A A :=
  (lensOpticEquivConcreteLens S A).trans
    PaperLib.Data.Prod.TambaraLovaszCancel.concreteLensEquivVanLaarhoven

@[simp, grind =] theorem lensOpticEquivVanLaarhovenStoreLens_apply_run {S A : Type u}
    (l : LensOptic S A) (F : Type u → Type u) [Functor F] [LawfulFunctor F]
    (k : A → F A) (s : S) :
    (lensOpticEquivVanLaarhovenStoreLens S A l).run F k s = (l.put s) <$> k (l.view s) := by
  rw [lensOpticEquivVanLaarhovenStoreLens, Equiv.trans_apply,
    PaperLib.Data.Prod.TambaraLovaszCancel.concreteLensEquivVanLaarhoven_apply,
    PaperLib.Data.Prod.TambaraLovaszCancel.ConcreteLens.toVanLaarhoven_run]
  rfl

@[simp, grind =] theorem lensOpticEquivVanLaarhovenStoreLens_symm_apply_view {S A : Type u}
    (v : PaperLib.Data.Prod.TambaraLovaszCancel.VanLaarhovenLens S S A A) (s : S) :
    ((lensOpticEquivVanLaarhovenStoreLens S A).symm v).view s =
      (v.run (PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor A A)
        (fun a ↦ ⟨a, _root_.id⟩) s).pos := by
  have hv := congrArg
    (fun w : PaperLib.Data.Prod.TambaraLovaszCancel.VanLaarhovenLens S S A A ↦
      (w.run (PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor A A)
        (fun a ↦ ⟨a, _root_.id⟩) s).pos)
    (PaperLib.Data.Prod.TambaraLovaszCancel.concreteLensEquivVanLaarhoven.apply_symm_apply v)
  rw [PaperLib.Data.Prod.TambaraLovaszCancel.concreteLensEquivVanLaarhoven_apply,
    PaperLib.Data.Prod.TambaraLovaszCancel.ConcreteLens.toVanLaarhoven_run,
    PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor.map_pos] at hv
  exact hv

@[simp, grind =] theorem lensOpticEquivVanLaarhovenStoreLens_symm_apply_put {S A : Type u}
    (v : PaperLib.Data.Prod.TambaraLovaszCancel.VanLaarhovenLens S S A A) (s : S) (a : A) :
    ((lensOpticEquivVanLaarhovenStoreLens S A).symm v).put s a =
      (v.run (PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor A A)
        (fun x ↦ ⟨x, _root_.id⟩) s).peek a := by
  have hv := congrArg
    (fun w : PaperLib.Data.Prod.TambaraLovaszCancel.VanLaarhovenLens S S A A ↦
      (w.run (PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor A A)
        (fun x ↦ ⟨x, _root_.id⟩) s).peek a)
    (PaperLib.Data.Prod.TambaraLovaszCancel.concreteLensEquivVanLaarhoven.apply_symm_apply v)
  rw [PaperLib.Data.Prod.TambaraLovaszCancel.concreteLensEquivVanLaarhoven_apply,
    PaperLib.Data.Prod.TambaraLovaszCancel.ConcreteLens.toVanLaarhoven_run,
    PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor.map_peek] at hv
  exact hv

theorem vanLaarhovenStoreLens_id (S : Type u) (F : Type u → Type u)
    [Functor F] [LawfulFunctor F] (k : S → F S) (s : S) :
    (lensOpticEquivVanLaarhovenStoreLens S S (LensOptic.id S)).run F k s = k s := by
  rw [lensOpticEquivVanLaarhovenStoreLens_apply_run, LensOptic.id_view]
  have hput : (LensOptic.id S).put s = _root_.id := funext (LensOptic.id_put s)
  rw [hput]
  exact id_map (k s)

theorem vanLaarhovenStoreLens_comp {S A B : Type u}
    (l₂ : LensOptic A B) (l₁ : LensOptic S A)
    (F : Type u → Type u) [Functor F] [LawfulFunctor F] (k : B → F B) (s : S) :
    (lensOpticEquivVanLaarhovenStoreLens S B (l₂.comp l₁)).run F k s =
      (lensOpticEquivVanLaarhovenStoreLens S A l₁).run F
        ((lensOpticEquivVanLaarhovenStoreLens A B l₂).run F k) s := by
  rw [lensOpticEquivVanLaarhovenStoreLens_apply_run, lensOpticEquivVanLaarhovenStoreLens_apply_run,
    lensOpticEquivVanLaarhovenStoreLens_apply_run, LensOptic.comp_view]
  have hput : (l₂.comp l₁).put s = l₁.put s ∘ l₂.put (l₁.view s) :=
    funext (LensOptic.comp_put l₂ l₁ s)
  rw [hput]
  exact comp_map (l₂.put (l₁.view s)) (l₁.put s) (k (l₂.view (l₁.view s)))

/-- Characterization of `IsVeryWellBehavedLens` in the van Laarhoven representation via `Id` and
`PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor A A`. -/
def LawfulVanLaarhovenStore {S A : Type u}
    (v : PaperLib.Data.Prod.TambaraLovaszCancel.VanLaarhovenLens S S A A) : Prop :=
  (∀ s : S, v.run Id _root_.id s = s) ∧
    (∀ (s : S) (a : A),
      let st := v.run (PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor A A)
        (fun x ↦ ⟨x, _root_.id⟩) s
      v.run (PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor A A)
        (fun x ↦ ⟨x, _root_.id⟩) (st.peek a) = ⟨a, st.peek⟩)

/-- Logical unfolding of `LawfulVanLaarhovenStore`. -/
theorem lawfulVanLaarhovenStore_iff {S A : Type u}
    (v : PaperLib.Data.Prod.TambaraLovaszCancel.VanLaarhovenLens S S A A) :
    LawfulVanLaarhovenStore v ↔
      (∀ s : S, v.run Id _root_.id s = s) ∧
        (∀ (s : S) (a : A),
          let st := v.run (PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor A A)
            (fun x ↦ ⟨x, _root_.id⟩) s
          v.run (PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor A A)
            (fun x ↦ ⟨x, _root_.id⟩) (st.peek a) = ⟨a, st.peek⟩) :=
  Iff.rfl

theorem isVeryWellBehavedLens_iff_vanLaarhovenStoreLaws {S A : Type u} (l : LensOptic S A) :
    IsVeryWellBehavedLens l ↔
      LawfulVanLaarhovenStore (lensOpticEquivVanLaarhovenStoreLens S A l) := by
  constructor
  · intro hl
    refine ⟨fun s ↦ ?_, fun s a ↦ ?_⟩
    · rw [lensOpticEquivVanLaarhovenStoreLens_apply_run]
      exact hl.getPut s
    · dsimp only
      rw [lensOpticEquivVanLaarhovenStoreLens_apply_run,
        lensOpticEquivVanLaarhovenStoreLens_apply_run]
      apply PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor.ext
      · simp only [PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor.map_pos,
          PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor.map_peek]
        exact hl.putGet s a
      · funext a'
        simp only [PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor.map_peek]
        exact hl.putPut s a a'
  · rintro ⟨hId, hStore⟩
    rw [isVeryWellBehavedLens_iff]
    refine ⟨fun s ↦ ?_, fun s a ↦ ?_, fun s a a' ↦ ?_⟩
    · have hs := hId s
      rw [lensOpticEquivVanLaarhovenStoreLens_apply_run] at hs
      exact hs
    · have hs := hStore s a
      dsimp only at hs
      rw [lensOpticEquivVanLaarhovenStoreLens_apply_run,
        lensOpticEquivVanLaarhovenStoreLens_apply_run] at hs
      have hpos := congrArg PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor.pos hs
      simp only [PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor.map_pos,
        PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor.map_peek] at hpos
      exact hpos
    · have hs := hStore s a
      dsimp only at hs
      rw [lensOpticEquivVanLaarhovenStoreLens_apply_run,
        lensOpticEquivVanLaarhovenStoreLens_apply_run] at hs
      have hpeek :=
        congrFun (congrArg PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor.peek hs) a'
      simp only [PaperLib.Data.Prod.TambaraLovaszCancel.StoreFunctor.map_peek] at hpeek
      exact hpeek

section PolynomialStoreCategory

open _root_.CategoryTheory
open PaperLib.CategoryTheory
open PaperLib.CategoryTheory.PolynomialFunctor (store)

/-- Equivalence identifying `LensOptic S A` with coalgebra maps into `store A`. -/
def lensOpticEquivStoreEvalCoalgMap (S A : Type u) :
    LensOptic S A ≃ (S → (store A).evalObj S) where
  toFun l s := ⟨l.view s, l.put s⟩
  invFun f := ⟨fun s ↦ (f s).1, fun s a ↦ (f s).2 a⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem lensOpticEquivStoreEvalCoalgMap_apply (S A : Type u)
    (l : LensOptic S A) (s : S) :
    lensOpticEquivStoreEvalCoalgMap S A l s = ⟨l.view s, l.put s⟩ := by rfl

@[simp, grind =] theorem lensOpticEquivStoreEvalCoalgMap_symm_apply_view (S A : Type u)
    (f : S → (store A).evalObj S) (s : S) :
    ((lensOpticEquivStoreEvalCoalgMap S A).symm f).view s = (f s).1 := by rfl

@[simp, grind =] theorem lensOpticEquivStoreEvalCoalgMap_symm_apply_put (S A : Type u)
    (f : S → (store A).evalObj S) (s : S) (a : A) :
    ((lensOpticEquivStoreEvalCoalgMap S A).symm f).put s a = (f s).2 a := by rfl

/-- Equivalence identifying `LensOptic S A` with polynomial morphisms `store S ⟶ store A`. -/
def lensOpticEquivStorePolyHom (S A : Type u) : LensOptic S A ≃ (store S ⟶ store A) where
  toFun l := ⟨l.view, l.put⟩
  invFun φ := ⟨φ.onPos, φ.onDir⟩
  left_inv _ := rfl
  right_inv _ := PolynomialFunctor.hom_ext rfl HEq.rfl

@[simp, grind =] theorem lensOpticEquivStorePolyHom_apply_onPos (S A : Type u)
    (l : LensOptic S A) (s : S) : (lensOpticEquivStorePolyHom S A l).onPos s = l.view s := by rfl

@[simp, grind =] theorem lensOpticEquivStorePolyHom_apply_onDir (S A : Type u)
    (l : LensOptic S A) (s : S) (a : A) :
    (lensOpticEquivStorePolyHom S A l).onDir s a = l.put s a := by rfl

@[simp, grind =] theorem lensOpticEquivStorePolyHom_symm_apply_view (S A : Type u)
    (φ : store S ⟶ store A) (s : S) :
    ((lensOpticEquivStorePolyHom S A).symm φ).view s = φ.onPos s := by rfl

@[simp, grind =] theorem lensOpticEquivStorePolyHom_symm_apply_put (S A : Type u)
    (φ : store S ⟶ store A) (s : S) (a : A) :
    ((lensOpticEquivStorePolyHom S A).symm φ).put s a = φ.onDir s a := by rfl

theorem lensOpticEquivStorePolyHom_id (S : Type u) :
    lensOpticEquivStorePolyHom S S (LensOptic.id S) = 𝟙 (store S) :=
  PolynomialFunctor.hom_ext (funext fun _ ↦ LensOptic.id_view _)
    (heq_of_eq (funext fun s ↦ funext fun s' ↦ LensOptic.id_put s s'))

theorem lensOpticEquivStorePolyHom_comp {S A B : Type u}
    (l₂ : LensOptic A B) (l₁ : LensOptic S A) :
    lensOpticEquivStorePolyHom S B (l₂.comp l₁) =
      lensOpticEquivStorePolyHom S A l₁ ≫ lensOpticEquivStorePolyHom A B l₂ :=
  PolynomialFunctor.hom_ext (funext fun _ ↦ LensOptic.comp_view l₂ l₁ _)
    (heq_of_eq (funext fun s ↦ funext fun b ↦ LensOptic.comp_put l₂ l₁ s b))

end PolynomialStoreCategory

/-! ### Section 2: Bancilhon–Spyratos Constant-Complement Theorem -/

/-- A constant-complement decomposition of a state space `S` relative to a base view `a₀ : A`:
a subset `{ s : S // s ∈ inComplement }` together with an equivalence
`S ≃ A × { s : S // s ∈ inComplement }` fixing complement elements at view `a₀`. -/
@[ext]
structure ConstantComplementSplit (S : Type u) (A : Type v) (a₀ : A) : Type (max u v) where
  /-- Set of states lying in the constant complement at `a₀`. -/
  inComplement : Set S
  /-- Product decomposition of `S` into view `A` and constant complement. -/
  equiv : S ≃ A × { s : S // s ∈ inComplement }
  /-- Every state in the complement lies in the `a₀`-fiber. -/
  equiv_coe_complement : ∀ c : { s : S // s ∈ inComplement }, equiv c.1 = (a₀, c)

/-- Pointwise extensionality for `ConstantComplementSplit`. -/
theorem ConstantComplementSplit.ext_val {S : Type u} {A : Type v} {a₀ : A}
    {c₁ c₂ : ConstantComplementSplit S A a₀}
    (hcomp : ∀ s : S, s ∈ c₁.inComplement ↔ s ∈ c₂.inComplement)
    (hview : ∀ s : S, (c₁.equiv s).1 = (c₂.equiv s).1)
    (hsnd : ∀ s : S, ((c₁.equiv s).2 : S) = ((c₂.equiv s).2 : S)) : c₁ = c₂ := by
  have hp : c₁.inComplement = c₂.inComplement := Set.ext hcomp
  cases c₁; cases c₂; simp only at hp; subst hp
  congr 1; ext s
  · exact hview s
  · exact hsnd s

/-- Backwards-compatible alias for `ConstantComplementSplit.ext_val`. -/
theorem ConstantComplementSplit.ext_iff_val {S : Type u} {A : Type v} {a₀ : A}
    {c₁ c₂ : ConstantComplementSplit S A a₀}
    (hcomp : ∀ s : S, s ∈ c₁.inComplement ↔ s ∈ c₂.inComplement)
    (hview : ∀ s : S, (c₁.equiv s).1 = (c₂.equiv s).1)
    (hsnd : ∀ s : S, ((c₁.equiv s).2 : S) = ((c₂.equiv s).2 : S)) : c₁ = c₂ :=
  ConstantComplementSplit.ext_val hcomp hview hsnd

private def lensOpticToComplementSplit {S : Type u} {A : Type v} (a₀ : A)
    (x : { l : LensOptic S A // IsVeryWellBehavedLens l }) :
    ConstantComplementSplit S A a₀ where
  inComplement := { s : S | x.1.view s = a₀ }
  equiv :=
    { toFun := fun s ↦ (x.1.view s, ⟨x.1.put s a₀, x.2.putGet s a₀⟩)
      invFun := fun p ↦ x.1.put p.2.1 p.1
      left_inv := fun s ↦ by simp [x.2.putPut, x.2.getPut]
      right_inv := fun ⟨a, ⟨c, hc⟩⟩ ↦ by
        refine Prod.ext (x.2.putGet c a) (Subtype.ext ?_)
        simp only [x.2.putPut]
        calc
          x.1.put c a₀ = x.1.put c (x.1.view c) := by rw [hc]
          _ = c := x.2.getPut c }
  equiv_coe_complement := fun ⟨c, hc⟩ ↦ by
    refine Prod.ext hc (Subtype.ext ?_)
    calc
      x.1.put c a₀ = x.1.put c (x.1.view c) := by rw [hc]
      _ = c := x.2.getPut c

private def complementSplitToLensOptic {S : Type u} {A : Type v} (a₀ : A)
    (split : ConstantComplementSplit S A a₀) :
    { l : LensOptic S A // IsVeryWellBehavedLens l } :=
  ⟨ofProdEquiv split.equiv, isVeryWellBehavedLens_ofProdEquiv split.equiv⟩

private theorem complementSplit_inComplement_iff {S : Type u} {A : Type v} {a₀ : A}
    (split : ConstantComplementSplit S A a₀) (s : S) :
    (split.equiv s).1 = a₀ ↔ s ∈ split.inComplement := by
  constructor
  · intro h
    let c := (split.equiv s).2
    have h1 : split.equiv s = (a₀, c) := Prod.ext h rfl
    have hs : s = c.1 := split.equiv.injective (h1.trans (split.equiv_coe_complement c).symm)
    rw [hs]; exact c.2
  · intro hs
    exact congrArg Prod.fst (split.equiv_coe_complement ⟨s, hs⟩)

/-- Canonical bijection (Bancilhon–Spyratos decomposition) between very-well-behaved
`LensOptic S A` lenses and `ConstantComplementSplit S A a₀` for any chosen base view `a₀ : A`. -/
def lawfulLensEquivConstantComplementSplit (S : Type u) (A : Type v) (a₀ : A) :
    { l : LensOptic S A // IsVeryWellBehavedLens l } ≃ ConstantComplementSplit S A a₀ where
  toFun := lensOpticToComplementSplit a₀
  invFun := complementSplitToLensOptic a₀
  left_inv x := by
    apply Subtype.ext; ext s
    · rfl
    · simp [complementSplitToLensOptic, lensOpticToComplementSplit, x.2.putPut]
  right_inv split := by
    apply ConstantComplementSplit.ext_val
    · intro s; exact complementSplit_inComplement_iff split s
    · intro s; rfl
    · intro s
      change split.equiv.symm (a₀, (split.equiv s).2) = ((split.equiv s).2 : S)
      exact split.equiv.symm_apply_eq.mpr (split.equiv_coe_complement (split.equiv s).2).symm

@[simp, grind =] theorem lawfulLensEquivConstantComplementSplit_apply_inComplement
    {S : Type u} {A : Type v} (a₀ : A)
    (x : { l : LensOptic S A // IsVeryWellBehavedLens l }) (s : S) :
    s ∈ (lawfulLensEquivConstantComplementSplit S A a₀ x).inComplement ↔
      x.1.view s = a₀ := by
  rfl

@[simp, grind =] theorem lawfulLensEquivConstantComplementSplit_apply_equiv_fst
    {S : Type u} {A : Type v} (a₀ : A)
    (x : { l : LensOptic S A // IsVeryWellBehavedLens l }) (s : S) :
    ((lawfulLensEquivConstantComplementSplit S A a₀ x).equiv s).1 = x.1.view s := by rfl

@[simp, grind =] theorem lawfulLensEquivConstantComplementSplit_apply_equiv_snd_val
    {S : Type u} {A : Type v} (a₀ : A)
    (x : { l : LensOptic S A // IsVeryWellBehavedLens l }) (s : S) :
    (((lawfulLensEquivConstantComplementSplit S A a₀ x).equiv s).2 : S) =
      x.1.put s a₀ := by rfl

@[simp, grind =] theorem lawfulLensEquivConstantComplementSplit_apply_equiv_symm
    {S : Type u} {A : Type v} (a₀ : A)
    (x : { l : LensOptic S A // IsVeryWellBehavedLens l })
    (p : A × { s : S // s ∈ (lawfulLensEquivConstantComplementSplit S A a₀ x).inComplement }) :
    (lawfulLensEquivConstantComplementSplit S A a₀ x).equiv.symm p =
      x.1.put p.2.1 p.1 := by rfl

@[simp, grind =] theorem lawfulLensEquivConstantComplementSplit_symm_apply_view
    {S : Type u} {A : Type v} (a₀ : A) (split : ConstantComplementSplit S A a₀) (s : S) :
    ((lawfulLensEquivConstantComplementSplit S A a₀).symm split).1.view s =
      (split.equiv s).1 := by rfl

@[simp, grind =] theorem lawfulLensEquivConstantComplementSplit_symm_apply_put
    {S : Type u} {A : Type v} (a₀ : A) (split : ConstantComplementSplit S A a₀)
    (s : S) (a : A) :
    ((lawfulLensEquivConstantComplementSplit S A a₀).symm split).1.put s a =
      split.equiv.symm (a, (split.equiv s).2) := by rfl

/-- A map `c : S → C` is a constant complement for `l : LensOptic S A` if `put` leaves `c`
invariant and `(l.view, c) : S → A × C` is a bijection. -/
def IsConstantComplement {S : Type u} {A : Type v} {C : Type w}
    (l : LensOptic S A) (c : S → C) : Prop :=
  (∀ (s : S) (a : A), c (l.put s a) = c s) ∧ Function.Bijective (fun s ↦ (l.view s, c s))

/-- Definitional unfolding of `IsConstantComplement`. -/
theorem isConstantComplement_def {S : Type u} {A : Type v} {C : Type w}
    (l : LensOptic S A) (c : S → C) :
    IsConstantComplement l c ↔
      (∀ (s : S) (a : A), c (l.put s a) = c s) ∧
        Function.Bijective (fun s ↦ (l.view s, c s)) := Iff.rfl

/-- Every very-well-behaved lens optic with a nonempty view type admits a constant complement
in `Type u`. -/
theorem exists_constantComplement {S : Type u} {A : Type v} [Nonempty A]
    {l : LensOptic S A} (hl : IsVeryWellBehavedLens l) :
    ∃ (C : Type u) (c : S → C), IsConstantComplement l c := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let split := lawfulLensEquivConstantComplementSplit S A a₀ ⟨l, hl⟩
  refine ⟨{ s : S // s ∈ split.inComplement }, fun s ↦ (split.equiv s).2, ?_, ?_⟩
  · intro s a
    apply Subtype.ext
    change l.put (l.put s a) a₀ = l.put s a₀
    exact hl.putPut s a a₀
  · exact split.equiv.bijective

/-- A constant complement together with the `putGet` law entails all three
`IsVeryWellBehavedLens` axioms. -/
theorem isVeryWellBehavedLens_of_isConstantComplement_of_putGet
    {S : Type u} {A : Type v} {C : Type w} {l : LensOptic S A} {c : S → C}
    (hpg : ∀ (s : S) (a : A), l.view (l.put s a) = a) (hc : IsConstantComplement l c) :
    IsVeryWellBehavedLens l := by
  rw [isVeryWellBehavedLens_iff]
  refine ⟨fun s ↦ ?_, hpg, fun s a a' ↦ ?_⟩
  · exact hc.2.1 (Prod.ext (hpg s (l.view s)) (hc.1 s (l.view s)))
  · exact hc.2.1 (Prod.ext ((hpg (l.put s a) a').trans (hpg s a').symm)
      ((hc.1 (l.put s a) a').trans ((hc.1 s a).trans (hc.1 s a').symm)))

/-- Bancilhon–Spyratos constant-complement theorem for inhabited views: `l` is
very-well-behaved if and only if it satisfies `putGet` and admits a constant complement
`(C, c)`. -/
theorem isVeryWellBehavedLens_iff_exists_constantComplement {S : Type u} {A : Type v}
    [Nonempty A] (l : LensOptic S A) :
    IsVeryWellBehavedLens l ↔
      (∀ (s : S) (a : A), l.view (l.put s a) = a) ∧
        ∃ (C : Type u) (c : S → C), IsConstantComplement l c :=
  ⟨fun hl ↦ ⟨hl.putGet, exists_constantComplement hl⟩,
    fun ⟨hpg, _, _, hc⟩ ↦ isVeryWellBehavedLens_of_isConstantComplement_of_putGet hpg hc⟩

/-- Characterization of `IsVeryWellBehavedLens` via existence of a constant complement
assuming `putGet`. -/
theorem isVeryWellBehavedLens_iff_exists_constantComplement_of_putGet {S : Type u} {A : Type v}
    [Nonempty A] {l : LensOptic S A} (hpg : ∀ (s : S) (a : A), l.view (l.put s a) = a) :
    IsVeryWellBehavedLens l ↔ ∃ (C : Type u) (c : S → C), IsConstantComplement l c := by
  rw [isVeryWellBehavedLens_iff_exists_constantComplement]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hpg, h⟩⟩

/-- If `l : LensOptic S A` has an empty view type `A`, then `S` is necessarily empty. -/
theorem isEmpty_of_lensOptic_isEmpty {S : Type u} {A : Type v} [IsEmpty A]
    (l : LensOptic S A) : IsEmpty S :=
  ⟨fun s ↦ isEmptyElim (l.view s)⟩

/-- Empty-view boundary case: every lens optic into an empty view type `A` is vacuously
very-well-behaved. -/
theorem isVeryWellBehavedLens_of_isEmpty {S : Type u} {A : Type v} [IsEmpty A]
    (l : LensOptic S A) : IsVeryWellBehavedLens l := by
  rw [isVeryWellBehavedLens_iff]
  exact ⟨fun s ↦ isEmptyElim (l.view s), fun _ a ↦ isEmptyElim a, fun _ a _ ↦ isEmptyElim a⟩

/-! ### Section 3: Eilenberg–Moore Coalgebras of the Store Comonad -/

section StoreComonadSection

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
open PaperLib.CategoryTheory (CartesianLens)
open PaperLib.CategoryTheory.PolynomialFunctor (storeComonad storeComonadIsoAdjunction)
open _root_.CategoryTheory.Types (tensorProductAdjunction)

private theorem coalgebra_mk_eq {C : Type u₁} [Category.{v₁} C] {T : Comonad C} {S : C}
    {a₁ a₂ : S ⟶ T.obj S} (h : a₁ = a₂)
    (hc₁ : a₁ ≫ T.ε.app S = 𝟙 S) (hc₂ : a₂ ≫ T.ε.app S = 𝟙 S)
    (ha₁ : a₁ ≫ T.δ.app S = a₁ ≫ T.map a₁) (ha₂ : a₂ ≫ T.δ.app S = a₂ ≫ T.map a₂) :
    (⟨S, a₁, hc₁, ha₁⟩ : T.Coalgebra) = ⟨S, a₂, hc₂, ha₂⟩ := by
  subst h
  rfl

private theorem lawfulLensOver_mk_eq {A S : Type u} {l₁ l₂ : CartesianLens (Type u) A S}
    (h : l₁ = l₂) (hl₁ : l₁.IsVeryWellBehaved) (hl₂ : l₂.IsVeryWellBehaved) :
    ({ state := S, lens := l₁, lawful := hl₁ } :
        PaperLib.Data.Prod.StoreComonadLens.LawfulLensOver A) =
      { state := S, lens := l₂, lawful := hl₂ } := by
  subst h
  rfl

/-- Exact bijection between very-well-behaved lens optics
`{ l : LensOptic S A // IsVeryWellBehavedLens l }` and Eilenberg–Moore coalgebra structures
`PaperLib.Data.Prod.StoreComonadLens.StoreCoalgStruct A S` of `storeComonad A`. -/
def lawfulLensEquivStoreComonadCoalgebra (S A : Type u) :
    { l : LensOptic S A // IsVeryWellBehavedLens l } ≃
      PaperLib.Data.Prod.StoreComonadLens.StoreCoalgStruct A S :=
  (lawfulLensOpticEquivCartesianSubtype S A).trans
    (PaperLib.Data.Prod.StoreComonadLens.storeComonadCoalgebraEquivLawfulLens A S).symm

/-- Total-space bijection between `(Σ S : Type u, { l : LensOptic S A // IsVeryWellBehavedLens l })`
and objects of `PaperLib.Data.Prod.StoreComonadLens.LawfulLensOver A`. -/
@[expose] def sigmaLawfulLensEquivLawfulLensOver (A : Type u) :
    (Σ S : Type u, { l : LensOptic S A // IsVeryWellBehavedLens l }) ≃
      PaperLib.Data.Prod.StoreComonadLens.LawfulLensOver A where
  toFun x :=
    let y := lawfulLensOpticEquivCartesianSubtype x.1 A x.2
    { state := x.1, lens := y.1, lawful := y.2 }
  invFun L :=
    ⟨L.state, (lawfulLensOpticEquivCartesianSubtype L.state A).symm ⟨L.lens, L.lawful⟩⟩
  left_inv x := by
    rcases x with ⟨S, x⟩
    exact Sigma.ext rfl (heq_of_eq ((lawfulLensOpticEquivCartesianSubtype S A).left_inv x))
  right_inv L := by
    rcases L with ⟨S, l⟩
    exact lawfulLensOver_mk_eq
      (congrArg Subtype.val
        ((lawfulLensOpticEquivCartesianSubtype S A).right_inv ⟨l, inferInstance⟩))
      _ inferInstance

@[simp, grind =] theorem sigmaLawfulLensEquivLawfulLensOver_apply_state (A : Type u)
    (x : Σ S : Type u, { l : LensOptic S A // IsVeryWellBehavedLens l }) :
    (sigmaLawfulLensEquivLawfulLensOver A x).state = x.1 := by rfl

@[simp, grind =] theorem sigmaLawfulLensEquivLawfulLensOver_apply_lens_get (A : Type u)
    (x : Σ S : Type u, { l : LensOptic S A // IsVeryWellBehavedLens l }) (s : x.1) :
    (sigmaLawfulLensEquivLawfulLensOver A x).lens.get s = x.2.1.view s := by rfl

@[simp, grind =] theorem sigmaLawfulLensEquivLawfulLensOver_apply_lens_put (A : Type u)
    (x : Σ S : Type u, { l : LensOptic S A // IsVeryWellBehavedLens l }) (p : x.1 ⊗ A) :
    dsimp% (sigmaLawfulLensEquivLawfulLensOver A x).lens.put p = x.2.1.put p.1 p.2 := by rfl

@[simp, grind =] theorem sigmaLawfulLensEquivLawfulLensOver_symm_apply_fst (A : Type u)
    (L : PaperLib.Data.Prod.StoreComonadLens.LawfulLensOver A) :
    ((sigmaLawfulLensEquivLawfulLensOver A).symm L).1 = L.state := by rfl

@[simp, grind =] theorem sigmaLawfulLensEquivLawfulLensOver_symm_apply_snd_val_view (A : Type u)
    (L : PaperLib.Data.Prod.StoreComonadLens.LawfulLensOver A) (s : L.state) :
    ((sigmaLawfulLensEquivLawfulLensOver A).symm L).2.1.view s = L.lens.get s := by rfl

@[simp, grind =] theorem sigmaLawfulLensEquivLawfulLensOver_symm_apply_snd_val_put (A : Type u)
    (L : PaperLib.Data.Prod.StoreComonadLens.LawfulLensOver A) (s : L.state) (a : A) :
    ((sigmaLawfulLensEquivLawfulLensOver A).symm L).2.1.put s a = L.lens.put (s, a) := by rfl

/-- Total-space bijection between `(Σ S : Type u, { l : LensOptic S A // IsVeryWellBehavedLens l })`
and Eilenberg–Moore coalgebras `(storeComonad A).Coalgebra`, constructed via
`sigmaLawfulLensEquivLawfulLensOver` and
`PaperLib.Data.Prod.StoreComonadLens.storeComonadCoalgebraEquivLawfulLensOver`. -/
@[expose] def sigmaLawfulLensEquivStoreComonadCoalgebra (A : Type u) :
    (Σ S : Type u, { l : LensOptic S A // IsVeryWellBehavedLens l }) ≃
      (storeComonad A).Coalgebra where
  toFun x :=
    (PaperLib.Data.Prod.StoreComonadLens.storeComonadCoalgebraEquivLawfulLensOver A).inverse.obj
      (sigmaLawfulLensEquivLawfulLensOver A x)
  invFun c :=
    (sigmaLawfulLensEquivLawfulLensOver A).symm
      ((PaperLib.Data.Prod.StoreComonadLens.storeComonadCoalgebraEquivLawfulLensOver A).functor.obj
        c)
  left_inv x := by
    rcases x with ⟨S, x⟩
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    ext s <;> rfl
  right_inv c := by
    cases c
    refine coalgebra_mk_eq (by ext s; rfl) _ _ _ _

@[simp, grind =] theorem sigmaLawfulLensEquivStoreComonadCoalgebra_apply_A (A : Type u)
    (x : Σ S : Type u, { l : LensOptic S A // IsVeryWellBehavedLens l }) :
    (sigmaLawfulLensEquivStoreComonadCoalgebra A x).A = x.1 := by rfl

@[grind =] theorem sigmaLawfulLensEquivStoreComonadCoalgebra_apply_a (A : Type u)
    (x : Σ S : Type u, { l : LensOptic S A // IsVeryWellBehavedLens l }) (s : x.1) :
    (sigmaLawfulLensEquivStoreComonadCoalgebra A x).a s =
      ⟨x.2.1.view s, x.2.1.put s⟩ := by
  rfl

@[simp, grind =] theorem sigmaLawfulLensEquivStoreComonadCoalgebra_symm_apply_fst (A : Type u)
    (c : (storeComonad A).Coalgebra) :
    ((sigmaLawfulLensEquivStoreComonadCoalgebra A).symm c).1 = c.A := by rfl

@[simp, grind =] theorem sigmaLawfulLensEquivStoreComonadCoalgebra_symm_apply_snd_val_view
    (A : Type u) (c : (storeComonad A).Coalgebra) (s : c.A) :
    ((sigmaLawfulLensEquivStoreComonadCoalgebra A).symm c).2.1.view s = (c.a s).1 := by rfl

@[simp, grind =] theorem sigmaLawfulLensEquivStoreComonadCoalgebra_symm_apply_snd_val_put
    (A : Type u) (c : (storeComonad A).Coalgebra) (s : c.A) (a : A) :
    ((sigmaLawfulLensEquivStoreComonadCoalgebra A).symm c).2.1.put s a =
      (c.a s).2 a := by rfl

/-- Categorical equivalence of Eilenberg–Moore coalgebras induced by
`storeComonadIsoAdjunction A`. -/
noncomputable def storeComonadCoalgebraEquivTensorProductAdjunction (A : Type u) :
    (storeComonad A).Coalgebra ≌ (tensorProductAdjunction A).toComonad.Coalgebra :=
  Comonad.coalgebraEquivOfIsoComonads (storeComonadIsoAdjunction A)

/-- Transport a very-well-behaved lens optic to an Eilenberg–Moore coalgebra of the
product–exponential comonad `(tensorProductAdjunction A).toComonad` along
`storeComonadIsoAdjunction A`. -/
@[expose] noncomputable def lawfulLensToAdjunctionCoalgebra {S A : Type u}
    (x : { l : LensOptic S A // IsVeryWellBehavedLens l }) :
    (tensorProductAdjunction A).toComonad.Coalgebra where
  A := S
  a := PaperLib.Data.Prod.StoreComonadLens.lensToStoreAdjMap (lensOpticEquivCartesianLens S A x.1)
  counit := by
    have hback :
        PaperLib.Data.Prod.StoreComonadLens.storeAdjMapToLens
            (PaperLib.Data.Prod.StoreComonadLens.lensToStoreAdjMap
              (lensOpticEquivCartesianLens S A x.1)) =
          lensOpticEquivCartesianLens S A x.1 := by
      ext <;> rfl
    rw [PaperLib.Data.Prod.StoreComonadLens.storeAdjMap_counit_iff_isGetPut, hback]
    exact ((isVeryWellBehavedLens_iff_cartesianIsVeryWellBehaved x.1).mp x.2).toIsGetPut
  coassoc := by
    have hback :
        PaperLib.Data.Prod.StoreComonadLens.storeAdjMapToLens
            (PaperLib.Data.Prod.StoreComonadLens.lensToStoreAdjMap
              (lensOpticEquivCartesianLens S A x.1)) =
          lensOpticEquivCartesianLens S A x.1 := by
      ext <;> rfl
    have hvwb := (isVeryWellBehavedLens_iff_cartesianIsVeryWellBehaved x.1).mp x.2
    rw [PaperLib.Data.Prod.StoreComonadLens.storeAdjMap_coassoc_iff_isPutGet_and_isPutPut, hback]
    exact ⟨hvwb.toIsPutGet, hvwb.toIsPutPut⟩

@[simp, grind =] theorem lawfulLensToAdjunctionCoalgebra_A {S A : Type u}
    (x : { l : LensOptic S A // IsVeryWellBehavedLens l }) :
    (lawfulLensToAdjunctionCoalgebra x).A = S := by rfl

@[simp, grind =] theorem lawfulLensToAdjunctionCoalgebra_a {S A : Type u}
    (x : { l : LensOptic S A // IsVeryWellBehavedLens l }) (s : S) :
    dsimp% (lawfulLensToAdjunctionCoalgebra x).a s = (x.1.view s, ↾(x.1.put s)) := by rfl

theorem lawfulLensToAdjunctionCoalgebra_eq_coalgebraEquiv {S A : Type u}
    (x : { l : LensOptic S A // IsVeryWellBehavedLens l }) :
    lawfulLensToAdjunctionCoalgebra x =
      (storeComonadCoalgebraEquivTensorProductAdjunction A).functor.obj
        (sigmaLawfulLensEquivStoreComonadCoalgebra A ⟨S, x⟩) :=
  coalgebra_mk_eq (by ext s; rfl) _ _ _ _

/-- Inverse map recovering a very-well-behaved lens optic from an Eilenberg–Moore coalgebra of
`(tensorProductAdjunction A).toComonad` along `storeComonadIsoAdjunction A`. -/
noncomputable def adjunctionCoalgebraToLawfulLens {A : Type u}
    (c : (tensorProductAdjunction A).toComonad.Coalgebra) :
    { l : LensOptic c.A A // IsVeryWellBehavedLens l } :=
  (lawfulLensOpticEquivCartesianSubtype c.A A).symm
    ⟨PaperLib.Data.Prod.StoreComonadLens.storeAdjMapToLens c.a, by
      rw [CartesianLens.isVeryWellBehaved_iff]
      have hgp :=
        (PaperLib.Data.Prod.StoreComonadLens.storeAdjMap_counit_iff_isGetPut c.a).mp c.counit
      have hpp :=
        (PaperLib.Data.Prod.StoreComonadLens.storeAdjMap_coassoc_iff_isPutGet_and_isPutPut c.a).mp
          c.coassoc
      exact ⟨hpp.1, hgp, hpp.2⟩⟩

@[simp, grind =] theorem adjunctionCoalgebraToLawfulLens_view {A : Type u}
    (c : (tensorProductAdjunction A).toComonad.Coalgebra) (s : c.A) :
    (adjunctionCoalgebraToLawfulLens c).1.view s = (c.a s).1 := by rfl

@[simp, grind =] theorem adjunctionCoalgebraToLawfulLens_put {A : Type u}
    (c : (tensorProductAdjunction A).toComonad.Coalgebra) (s : c.A) (a : A) :
    (adjunctionCoalgebraToLawfulLens c).1.put s a = (c.a s).2.hom a := by rfl

/-- Object-level equivalence between
`(Σ S : Type u, { l : LensOptic S A // IsVeryWellBehavedLens l })`
and `(tensorProductAdjunction A).toComonad.Coalgebra` via `storeComonadIsoAdjunction A`. -/
@[expose] noncomputable def sigmaLawfulLensEquivAdjunctionCoalgebra (A : Type u) :
    (Σ S : Type u, { l : LensOptic S A // IsVeryWellBehavedLens l }) ≃
      (tensorProductAdjunction A).toComonad.Coalgebra where
  toFun x := lawfulLensToAdjunctionCoalgebra x.2
  invFun c := ⟨c.A, adjunctionCoalgebraToLawfulLens c⟩
  left_inv x := by
    rcases x with ⟨S, x⟩
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    ext s <;> rfl
  right_inv c := by
    cases c
    refine coalgebra_mk_eq (by ext s; rfl) _ _ _ _

@[simp, grind =] theorem sigmaLawfulLensEquivAdjunctionCoalgebra_apply_A (A : Type u)
    (x : Σ S : Type u, { l : LensOptic S A // IsVeryWellBehavedLens l }) :
    (sigmaLawfulLensEquivAdjunctionCoalgebra A x).A = x.1 := by rfl

@[simp, grind =] theorem sigmaLawfulLensEquivAdjunctionCoalgebra_apply_a (A : Type u)
    (x : Σ S : Type u, { l : LensOptic S A // IsVeryWellBehavedLens l }) (s : x.1) :
    dsimp% (sigmaLawfulLensEquivAdjunctionCoalgebra A x).a s =
      (x.2.1.view s, ↾(x.2.1.put s)) := by
  rfl

@[simp, grind =] theorem sigmaLawfulLensEquivAdjunctionCoalgebra_symm_apply_fst (A : Type u)
    (c : (tensorProductAdjunction A).toComonad.Coalgebra) :
    ((sigmaLawfulLensEquivAdjunctionCoalgebra A).symm c).1 = c.A := by rfl

@[simp, grind =] theorem sigmaLawfulLensEquivAdjunctionCoalgebra_symm_apply_snd_val_view
    (A : Type u) (c : (tensorProductAdjunction A).toComonad.Coalgebra) (s : c.A) :
    ((sigmaLawfulLensEquivAdjunctionCoalgebra A).symm c).2.1.view s = (c.a s).1 := by rfl

@[simp, grind =] theorem sigmaLawfulLensEquivAdjunctionCoalgebra_symm_apply_snd_val_put
    (A : Type u) (c : (tensorProductAdjunction A).toComonad.Coalgebra) (s : c.A) (a : A) :
    ((sigmaLawfulLensEquivAdjunctionCoalgebra A).symm c).2.1.put s a =
      (c.a s).2.hom a := by rfl

end StoreComonadSection

/-! ### Section 4: Concrete Examples and Axiom Independence -/

/-- Concrete product lens optic `(LensOptic.fst ℕ Bool).prod (LensOptic.snd String (Fin 3))`. -/
def positiveProdLens : LensOptic ((ℕ × Bool) × (String × Fin 3)) (ℕ × Fin 3) :=
  (LensOptic.fst ℕ Bool).prod (LensOptic.snd String (Fin 3))

theorem positiveProdLens_lawful : IsVeryWellBehavedLens positiveProdLens :=
  (isVeryWellBehavedLens_fst ℕ Bool).prod (isVeryWellBehavedLens_snd String (Fin 3))

/-- Concrete sequentially composed lens optic projecting the `ℕ` component of
`positiveProdLens`. -/
def positiveSeqLens : LensOptic ((ℕ × Bool) × (String × Fin 3)) ℕ :=
  (LensOptic.fst ℕ (Fin 3)).comp positiveProdLens

theorem positiveSeqLens_lawful : IsVeryWellBehavedLens positiveSeqLens :=
  (isVeryWellBehavedLens_fst ℕ (Fin 3)).comp positiveProdLens_lawful

/-- Concrete check exercising `LensOptic.fst`, `LensOptic.snd`, sequential and parallel
composition, interchange, projection naturality, `CartesianLens`, `ConcreteLens`,
`ConstantComplementSplit`, `StoreCoalgStruct`, `LawfulLensOver`, and `VanLaarhovenLens`
round-trips. -/
private theorem positiveLensSuite_witness :
    IsVeryWellBehavedLens positiveProdLens ∧ IsVeryWellBehavedLens positiveSeqLens ∧
      positiveProdLens.view ((7, true), ("ok", 2)) = (7, (2 : Fin 3)) ∧
      positiveProdLens.put ((7, true), ("ok", 2)) (42, 1) = ((42, true), ("ok", 1)) ∧
      positiveSeqLens.put ((7, true), ("ok", 2)) 99 = ((99, true), ("ok", 2)) ∧
      ((LensOptic.id ℕ).prod (LensOptic.id (Fin 3))).comp
          ((LensOptic.fst ℕ Bool).prod (LensOptic.snd String (Fin 3))) =
        ((LensOptic.id ℕ).comp (LensOptic.fst ℕ Bool)).prod
          ((LensOptic.id (Fin 3)).comp (LensOptic.snd String (Fin 3))) ∧
      (LensOptic.fst ℕ (Fin 3)).comp positiveProdLens =
        (LensOptic.fst ℕ Bool).comp (LensOptic.fst (ℕ × Bool) (String × Fin 3)) ∧
      (lensOpticEquivCartesianLens _ _).symm
        (lensOpticEquivCartesianLens _ _ positiveProdLens) = positiveProdLens ∧
      (lawfulLensOpticEquivCartesianSubtype _ _).symm
        (lawfulLensOpticEquivCartesianSubtype _ _ ⟨positiveProdLens, positiveProdLens_lawful⟩) =
        ⟨positiveProdLens, positiveProdLens_lawful⟩ ∧
      (lensOpticEquivConcreteLens _ _).symm
        (lensOpticEquivConcreteLens _ _ positiveProdLens) = positiveProdLens ∧
      (lawfulLensEquivConstantComplementSplit _ _ (0, (0 : Fin 3))).symm
        (lawfulLensEquivConstantComplementSplit _ _ (0, (0 : Fin 3))
          ⟨positiveProdLens, positiveProdLens_lawful⟩) =
        ⟨positiveProdLens, positiveProdLens_lawful⟩ ∧
      (lawfulLensEquivStoreComonadCoalgebra _ _).symm
        (lawfulLensEquivStoreComonadCoalgebra _ _ ⟨positiveProdLens, positiveProdLens_lawful⟩) =
        ⟨positiveProdLens, positiveProdLens_lawful⟩ ∧
      (sigmaLawfulLensEquivLawfulLensOver _).symm
        (sigmaLawfulLensEquivLawfulLensOver _ ⟨_, ⟨positiveProdLens, positiveProdLens_lawful⟩⟩) =
        ⟨_, ⟨positiveProdLens, positiveProdLens_lawful⟩⟩ ∧
      (lensOpticEquivVanLaarhovenStoreLens _ _).symm
        (lensOpticEquivVanLaarhovenStoreLens _ _ positiveSeqLens) = positiveSeqLens :=
  ⟨positiveProdLens_lawful, positiveSeqLens_lawful,
    by simp [positiveProdLens], by simp [positiveProdLens],
    by simp [positiveSeqLens, positiveProdLens],
    (LensOptic.prod_comp _ _ _ _).symm,
    prod_fst_comp (LensOptic.fst ℕ Bool) (isWellBehavedLens_snd String (Fin 3)),
    (lensOpticEquivCartesianLens _ _).left_inv _,
    (lawfulLensOpticEquivCartesianSubtype _ _).left_inv _,
    (lensOpticEquivConcreteLens _ _).left_inv _,
    (lawfulLensEquivConstantComplementSplit _ _ (0, (0 : Fin 3))).left_inv _,
    (lawfulLensEquivStoreComonadCoalgebra _ _).left_inv _,
    (sigmaLawfulLensEquivLawfulLensOver _).left_inv _,
    (lensOpticEquivVanLaarhovenStoreLens _ _).left_inv _⟩

/-- Negative witness (i): fails `getPut` while satisfying `putGet` and `putPut`. -/
def lensFailGetPut : LensOptic (Bool × Bool) Bool where
  view p := p.1
  put _ a := (a, false)

theorem lensFailGetPut_putGet (p : Bool × Bool) (a : Bool) :
    lensFailGetPut.view (lensFailGetPut.put p a) = a := by rfl

theorem lensFailGetPut_putPut (p : Bool × Bool) (a a' : Bool) :
    lensFailGetPut.put (lensFailGetPut.put p a) a' = lensFailGetPut.put p a' := by rfl

theorem not_isVeryWellBehavedLens_lensFailGetPut :
    ¬ IsVeryWellBehavedLens lensFailGetPut := fun h ↦
  Bool.false_ne_true (congrArg Prod.snd (h.getPut (false, true)))

/-- Negative witness (ii): fails `putGet` while satisfying `getPut` and `putPut`. -/
def lensFailPutGet : LensOptic Bool Bool where
  view b := b
  put b _ := b

theorem lensFailPutGet_getPut (b : Bool) :
    lensFailPutGet.put b (lensFailPutGet.view b) = b := by rfl

theorem lensFailPutGet_putPut (b a a' : Bool) :
    lensFailPutGet.put (lensFailPutGet.put b a) a' = lensFailPutGet.put b a' := by rfl

theorem not_isVeryWellBehavedLens_lensFailPutGet :
    ¬ IsVeryWellBehavedLens lensFailPutGet := fun h ↦
  Bool.false_ne_true (h.putGet false true)

/-- Negative witness (iii): fails `putPut` while satisfying `getPut` and `putGet`. -/
def lensFailPutPut : LensOptic (Bool × Bool) Bool where
  view p := p.1
  put p a := if a == p.1 then p else (a, true)

theorem lensFailPutPut_getPut (p : Bool × Bool) :
    lensFailPutPut.put p (lensFailPutPut.view p) = p := by
  simp [lensFailPutPut]

theorem lensFailPutPut_putGet (p : Bool × Bool) (a : Bool) :
    lensFailPutPut.view (lensFailPutPut.put p a) = a := by
  rcases p with ⟨b₁, b₂⟩; cases a <;> cases b₁ <;> simp [lensFailPutPut]

theorem not_isVeryWellBehavedLens_lensFailPutPut :
    ¬ IsVeryWellBehavedLens lensFailPutPut := fun h ↦
  Bool.false_ne_true (congrArg Prod.snd (h.putPut (false, false) true false)).symm

/-- Sharpness witness for Bancilhon–Spyratos: without `putGet`, a lens optic on `Bool` can
admit a constant complement `c : Bool → PUnit` yet fail `IsVeryWellBehavedLens`. -/
theorem exists_not_veryWellBehaved_isConstantComplement :
    ∃ (l : LensOptic Bool Bool) (c : Bool → PUnit),
      IsConstantComplement l c ∧ ¬ IsVeryWellBehavedLens l := by
  refine ⟨⟨_root_.id, fun _ a ↦ !a⟩, fun _ ↦ PUnit.unit, ⟨fun _ _ ↦ rfl, ?_⟩, ?_⟩
  · refine ⟨fun b₁ b₂ h ↦ congrArg Prod.fst h, fun ⟨a, ⟨⟩⟩ ↦ ⟨a, rfl⟩⟩
  · intro hl; exact Bool.false_ne_true (hl.putGet false false).symm

end PaperLib.Data.Prod.StoreLensComposition
