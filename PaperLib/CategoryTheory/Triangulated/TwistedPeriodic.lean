module

public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import PaperLib.CategoryTheory.Equivalence.Center
public import TauCeti.CategoryTheory.Shift.Periodicity
public import TauCeti.CategoryTheory.Shift.Prod
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Shift

import PaperLib.CategoryTheory.Triangulated.HomotopySingleHom

/-!
# Two-Periodic and Twisted Two-Periodic Structures

For a category `C` with `[HasShift C ℤ]`, a `2`-periodic structure is a natural isomorphism
`𝟭 C ≅ shiftFunctor C (2 : ℤ)`, and for an endofunctor `Λ : C ⥤ C`, a `Λ`-twisted `2`-periodic
structure is a natural isomorphism `𝟭 C ≅ Λ ⋙ shiftFunctor C (2 : ℤ)`. We establish iterated
even-shift periodicity (`isoEvenShift`), untwisting bijections (`equivTwoPeriodicId`,
`untwistEquiv`), the simply transitive `(CatCenter C)ˣ`-torsor action (`diff`), equivariant
transport along shift-commuting equivalences (`transport`, `PreservesTwoPeriodic`), and concrete
positive and negative witnesses on matrix factorizations `HMF(S, w)` and
`HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)`. All results are proved under standard Lean
axioms.

## Main definitions

* `PaperLib.CategoryTheory.CatCenter.unitsToNatIso`,
  `PaperLib.CategoryTheory.CatCenter.natIsoToUnits`: central units as `𝟭 C ≅ 𝟭 C`.
* `PaperLib.CategoryTheory.TwoPeriodicStructure`,
  `PaperLib.CategoryTheory.TwoPeriodicStructure.toIso`,
  `PaperLib.CategoryTheory.TwoPeriodicStructure.isoEvenShift`,
  `PaperLib.CategoryTheory.TwoPeriodicStructure.prod`: `2`-periodic structures, iterated
  even-shift isomorphisms `𝟭 C ≅ shiftFunctor C (2 * n)`, and componentwise products.
* `PaperLib.CategoryTheory.TwistedTwoPeriodicStructure`,
  `PaperLib.CategoryTheory.TwistedTwoPeriodicStructure.toIso`,
  `PaperLib.CategoryTheory.TwistedTwoPeriodicStructure.equivTwoPeriodicId`,
  `PaperLib.CategoryTheory.TwistedTwoPeriodicStructure.untwistEquiv`: `Λ`-twisted `2`-periodic
  structures and untwisting bijections.
* `PaperLib.CategoryTheory.TwistedTwoPeriodicStructure.instMulActionCatCenterUnits`,
  `PaperLib.CategoryTheory.TwistedTwoPeriodicStructure.diff`,
  `PaperLib.CategoryTheory.TwoPeriodicStructure.instMulActionCatCenterUnits`,
  `PaperLib.CategoryTheory.TwoPeriodicStructure.diff`: simply transitive `(CatCenter C)ˣ`-torsor
  actions and difference ratios.
* `PaperLib.CategoryTheory.TwoPeriodicStructure.transport`,
  `PaperLib.CategoryTheory.PreservesTwoPeriodic`: transport along shift-commuting equivalences and
  the stabilizer predicate.
* `PaperLib.MatrixFactorization.HomotopyCategory.idIsoParityShiftCompParityShift`,
  `PaperLib.MatrixFactorization.HomotopyCategory.canonicalTwoPeriodicStructure`: canonical
  `2`-periodic structure on `HMF(S, w)`.

## Main results

* `PaperLib.CategoryTheory.TwistedTwoPeriodicStructure.existsUnique_smul_eq`,
  `PaperLib.CategoryTheory.TwistedTwoPeriodicStructure.untwistEquiv_smul`,
  `PaperLib.CategoryTheory.TwoPeriodicStructure.existsUnique_smul_eq`: free and transitive
  `(CatCenter C)ˣ`-torsor actions and equivariance of untwisting.
* `PaperLib.CategoryTheory.TwoPeriodicStructure.transport_smul`,
  `PaperLib.CategoryTheory.TwoPeriodicStructure.transport_refl`,
  `PaperLib.CategoryTheory.TwoPeriodicStructure.transport_trans`,
  `PaperLib.CategoryTheory.preservesTwoPeriodic_iff`,
  `PaperLib.CategoryTheory.preservesTwoPeriodic_smul_iff`: functoriality and equivariance of
  transport and stabilizer characterization.
* `PaperLib.MatrixFactorization.HomotopyCategory.neg_one_smul_canonicalTwoPeriodicStructure_ne`,
  `PaperLib.MatrixFactorization.HomotopyCategory.preservesTwoPeriodic_refl_rat`,
  `PaperLib.MatrixFactorization.HomotopyCategory.not_preservesTwoPeriodic_braiding_rat`,
  `PaperLib.CategoryTheory.isEmpty_twoPeriodicStructure_homotopyCategory_moduleCat`,
  `PaperLib.CategoryTheory.isEmpty_twoPeriodicStructure_homotopyCategory_moduleCat_rat`: positive,
  nontrivial-action, and negative witnesses on `HMF(S, w)` and
  `HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)`.

## Implementation notes

* `\label{sec:ct-tri-tp-main}`: overview of `2`-periodic and twisted `2`-periodic structures.
* `\label{def:ct-tri-tp-periodic}`: `PaperLib.CategoryTheory.TwoPeriodicStructure`,
  `PaperLib.CategoryTheory.TwoPeriodicStructure.toIso`,
  `PaperLib.CategoryTheory.TwoPeriodicStructure.isoEvenShift`,
  `PaperLib.CategoryTheory.TwistedTwoPeriodicStructure`,
  `PaperLib.CategoryTheory.TwistedTwoPeriodicStructure.toIso`.
* `\label{prop:ct-tri-tp-untwist}`:
  `PaperLib.CategoryTheory.TwistedTwoPeriodicStructure.equivTwoPeriodicId`,
  `PaperLib.CategoryTheory.TwistedTwoPeriodicStructure.untwistEquiv`,
  `PaperLib.CategoryTheory.TwistedTwoPeriodicStructure.untwistEquiv_refl`.
* `\label{thm:ct-tri-tp-torsor}`: `PaperLib.CategoryTheory.CatCenter.unitsToNatIso`,
  `PaperLib.CategoryTheory.CatCenter.natIsoToUnits`,
  `PaperLib.CategoryTheory.TwistedTwoPeriodicStructure.instMulActionCatCenterUnits`,
  `PaperLib.CategoryTheory.TwistedTwoPeriodicStructure.diff`,
  `PaperLib.CategoryTheory.TwistedTwoPeriodicStructure.existsUnique_smul_eq`,
  `PaperLib.CategoryTheory.TwistedTwoPeriodicStructure.untwistEquiv_smul`,
  `PaperLib.CategoryTheory.TwoPeriodicStructure.instMulActionCatCenterUnits`,
  `PaperLib.CategoryTheory.TwoPeriodicStructure.diff`,
  `PaperLib.CategoryTheory.TwoPeriodicStructure.existsUnique_smul_eq`.
* `\label{thm:ct-tri-tp-transport}`: `PaperLib.CategoryTheory.TwoPeriodicStructure.transport`,
  `PaperLib.CategoryTheory.TwoPeriodicStructure.transport_refl`,
  `PaperLib.CategoryTheory.TwoPeriodicStructure.transport_trans`,
  `PaperLib.CategoryTheory.TwoPeriodicStructure.transport_smul`,
  `PaperLib.CategoryTheory.PreservesTwoPeriodic`,
  `PaperLib.CategoryTheory.preservesTwoPeriodic_iff`,
  `PaperLib.CategoryTheory.preservesTwoPeriodic_smul_iff`.
* `\label{thm:ct-tri-tp-witnesses}`:
  `PaperLib.MatrixFactorization.HomotopyCategory.canonicalTwoPeriodicStructure`,
  `PaperLib.MatrixFactorization.HomotopyCategory.neg_one_smul_canonicalTwoPeriodicStructure_ne`,
  `PaperLib.MatrixFactorization.HomotopyCategory.not_preservesTwoPeriodic_braiding_rat`,
  `PaperLib.CategoryTheory.isEmpty_twoPeriodicStructure_homotopyCategory_moduleCat`,
  `PaperLib.CategoryTheory.isEmpty_twoPeriodicStructure_homotopyCategory_moduleCat_rat`.

## References

* David Eisenbud, *Homological Algebra on a Complete Intersection, with an Application to Group
  Representations*, Trans. Amer. Math. Soc. **260** (1980), no. 1, 35–64,
  doi:10.1090/s0002-9947-1980-0570778-7.
* David Eisenbud, *Commutative Algebra: with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics **150**, Springer-Verlag, New York, 1995, ISBN 978-0-387-94268-1,
  doi:10.1007/978-1-4612-5350-1.
* Masaki Kashiwara and Pierre Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften **332**, Springer, Berlin, 2006, doi:10.1007/3-540-27950-4.
* Dmitri Orlov, *Derived Categories of Coherent Sheaves and Triangulated Categories of
  Singularities*, in *Algebra, Arithmetic, and Geometry: In Honor of Yu. I. Manin*, Vol. II,
  Progress in Mathematics **270**, Birkhäuser, Boston, 2009, 503–531,
  doi:10.1007/978-0-8176-4747-6_16.
* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, 1994, ISBN 0-521-43500-5,
  doi:10.1017/cbo9781139644136, MR1269324.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### Section 1: Central Units as Natural Automorphisms of `𝟭 C` -/

namespace CatCenter

variable {C : Type u} [Category.{v} C]

/-- The natural automorphism `𝟭 C ≅ 𝟭 C` associated to a unit
`u : (_root_.CategoryTheory.CatCenter C)ˣ`. -/
def unitsToNatIso (u : (_root_.CategoryTheory.CatCenter C)ˣ) : 𝟭 C ≅ 𝟭 C :=
  (Aut.unitsEndEquivAut (X := 𝟭 C) u).asIso

theorem unitsToNatIso_def (u : (_root_.CategoryTheory.CatCenter C)ˣ) :
    unitsToNatIso u = (Aut.unitsEndEquivAut (X := 𝟭 C) u).asIso := by rfl

@[simp, grind =] theorem unitsToNatIso_hom_app (u : (_root_.CategoryTheory.CatCenter C)ˣ)
    (X : C) :
    (unitsToNatIso u).hom.app X = u.val.app X := by rfl

@[simp, grind =] theorem unitsToNatIso_inv_app (u : (_root_.CategoryTheory.CatCenter C)ˣ)
    (X : C) :
    (unitsToNatIso u).inv.app X = (u⁻¹).val.app X := by rfl

@[simp, grind =] theorem unitsToNatIso_one :
    unitsToNatIso (1 : (_root_.CategoryTheory.CatCenter C)ˣ) = Iso.refl (𝟭 C) := by ext X; rfl

@[simp, grind =] theorem unitsToNatIso_mul (u v : (_root_.CategoryTheory.CatCenter C)ˣ) :
    unitsToNatIso (u * v) = unitsToNatIso u ≪≫ unitsToNatIso v := by
  ext X; exact _root_.CategoryTheory.CatCenter.mul_app u.val v.val X

@[simp, grind =] theorem unitsToNatIso_inv (u : (_root_.CategoryTheory.CatCenter C)ˣ) :
    unitsToNatIso u⁻¹ = (unitsToNatIso u).symm := by ext X; rfl

/-- The unit of `_root_.CategoryTheory.CatCenter C` associated to a natural automorphism
`α : 𝟭 C ≅ 𝟭 C`. -/
def natIsoToUnits (α : 𝟭 C ≅ 𝟭 C) : (_root_.CategoryTheory.CatCenter C)ˣ :=
  (Aut.unitsEndEquivAut (X := 𝟭 C)).symm (Aut.of α)

theorem natIsoToUnits_def (α : 𝟭 C ≅ 𝟭 C) :
    natIsoToUnits α = (Aut.unitsEndEquivAut (X := 𝟭 C)).symm (Aut.of α) := by rfl

@[simp, grind =] theorem natIsoToUnits_val_app (α : 𝟭 C ≅ 𝟭 C) (X : C) :
    (natIsoToUnits α).val.app X = α.hom.app X := by rfl

@[simp, grind =] theorem natIsoToUnits_inv_val_app (α : 𝟭 C ≅ 𝟭 C) (X : C) :
    ((natIsoToUnits α)⁻¹).val.app X = α.inv.app X := by rfl

@[simp, grind =] theorem unitsToNatIso_natIsoToUnits (α : 𝟭 C ≅ 𝟭 C) :
    unitsToNatIso (natIsoToUnits α) = α := by ext X; rfl

@[simp, grind =] theorem natIsoToUnits_unitsToNatIso (u : (_root_.CategoryTheory.CatCenter C)ˣ) :
    natIsoToUnits (unitsToNatIso u) = u := by ext X; rfl

end CatCenter

/-! ### Section 2: `2`-Periodic Structures and Iterated Even-Shift Isomorphisms -/

/-- A `2`-periodic structure on a category `C` equipped with a `ℤ`-shift is a natural isomorphism
`𝟭 C ≅ shiftFunctor C (2 : ℤ)` identifying the identity functor with the double shift. No
compatibility with the single shift `shiftFunctor C (1 : ℤ)` is assumed. -/
@[ext]
structure TwoPeriodicStructure (C : Type u) [Category.{v} C] [HasShift C ℤ] where
  /-- The underlying natural isomorphism `𝟭 C ≅ shiftFunctor C (2 : ℤ)`. -/
  iso : 𝟭 C ≅ shiftFunctor C (2 : ℤ)

namespace TwoPeriodicStructure

/-- Two `2`-periodic structures on `D` are equal if their forward components agree on `F.obj X`
for every `X : C` along an essentially surjective functor `F : C ⥤ D`. -/
theorem ext_of_essSurj {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [HasShift D ℤ] (F : C ⥤ D) [F.EssSurj] {t₁ t₂ : TwoPeriodicStructure D}
    (h : ∀ X : C, t₁.iso.hom.app (F.obj X) = t₂.iso.hom.app (F.obj X)) : t₁ = t₂ := by
  ext Y
  let φ : F.obj (F.objPreimage Y) ≅ Y := F.objObjPreimageIso Y
  have h1 : φ.hom ≫ t₁.iso.hom.app Y =
      t₁.iso.hom.app (F.obj (F.objPreimage Y)) ≫ φ.hom⟦(2 : ℤ)⟧' := t₁.iso.hom.naturality φ.hom
  have h2 : φ.hom ≫ t₂.iso.hom.app Y =
      t₂.iso.hom.app (F.obj (F.objPreimage Y)) ≫ φ.hom⟦(2 : ℤ)⟧' := t₂.iso.hom.naturality φ.hom
  calc
    t₁.iso.hom.app Y = φ.inv ≫ (φ.hom ≫ t₁.iso.hom.app Y) := by simp
    _ = φ.inv ≫ t₁.iso.hom.app (F.obj (F.objPreimage Y)) ≫ φ.hom⟦(2 : ℤ)⟧' := by rw [h1]
    _ = φ.inv ≫ t₂.iso.hom.app (F.obj (F.objPreimage Y)) ≫ φ.hom⟦(2 : ℤ)⟧' := by rw [h]
    _ = φ.inv ≫ (φ.hom ≫ t₂.iso.hom.app Y) := by rw [← h2]
    _ = t₂.iso.hom.app Y := by simp

section Basic

variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

/-- The objectwise `2`-periodicity isomorphism `X ≅ X⟦(2 : ℤ)⟧` at `X : C`. -/
def toIso (t : TwoPeriodicStructure C) (X : C) : X ≅ X⟦(2 : ℤ)⟧ := t.iso.app X

theorem toIso_def (t : TwoPeriodicStructure C) (X : C) : t.toIso X = t.iso.app X := by rfl

@[simp, grind =] theorem toIso_hom (t : TwoPeriodicStructure C) (X : C) :
    (t.toIso X).hom = t.iso.hom.app X := by rfl

@[simp, grind =] theorem toIso_inv (t : TwoPeriodicStructure C) (X : C) :
    (t.toIso X).inv = t.iso.inv.app X := by rfl

private def periodicityIso (t : TwoPeriodicStructure C) : shiftFunctor C (2 : ℤ) ⋙ 𝟭 C ≅ 𝟭 C :=
  (shiftFunctor C (2 : ℤ)).rightUnitor ≪≫ t.iso.symm

/-- For any `n : ℤ`, the iterated even-shift isomorphism `𝟭 C ≅ shiftFunctor C (2 * n)` generated
by `t : TwoPeriodicStructure C` via `CategoryTheory.Iso.periodicityZPow`. -/
def isoEvenShift (t : TwoPeriodicStructure C) (n : ℤ) : 𝟭 C ≅ shiftFunctor C (2 * n) :=
  ((shiftFunctor C (2 * n)).rightUnitor.symm ≪≫ (t.periodicityIso).periodicityZPow n).symm

theorem isoEvenShift_def (t : TwoPeriodicStructure C) (n : ℤ) :
    t.isoEvenShift n =
      ((shiftFunctor C (2 * n)).rightUnitor.symm ≪≫
        ((shiftFunctor C (2 : ℤ)).rightUnitor ≪≫ t.iso.symm).periodicityZPow n).symm := by rfl

@[simp, grind =] theorem isoEvenShift_zero (t : TwoPeriodicStructure C) :
    t.isoEvenShift 0 = (shiftFunctorZero' C (2 * 0) (mul_zero 2)).symm := by
  ext X; simp [isoEvenShift, Iso.periodicityZPow_zero]

/-- At `n = 1`, `t.isoEvenShift 1` agrees with `t.iso` up to `2 * 1 = 2`. -/
theorem isoEvenShift_one_hom_app (t : TwoPeriodicStructure C) (X : C) :
    (t.isoEvenShift 1).hom.app X = t.iso.hom.app X ≫ eqToHom (by rw [mul_one]) := by
  have hinv : (t.isoEvenShift 1).inv.app X = eqToHom (by rw [mul_one]) ≫ t.iso.inv.app X := by
    simp [isoEvenShift, periodicityIso]
  rw [← cancel_mono ((t.isoEvenShift 1).inv.app X), Iso.hom_inv_id_app, hinv]; simp

/-- Cocycle additivity identity for `TwoPeriodicStructure.isoEvenShift`. -/
theorem isoEvenShift_add_hom_app (t : TwoPeriodicStructure C) (m n k : ℤ) (h : m + n = k) (X : C) :
    (t.isoEvenShift k).hom.app X =
      (t.isoEvenShift m).hom.app X ≫ (t.isoEvenShift n).hom.app (X⟦2 * m⟧) ≫
        (shiftFunctorAdd' C (2 * m) (2 * n) (2 * k) (by rw [← h]; ring)).inv.app X := by
  have hinv : (t.isoEvenShift k).inv.app X =
      (shiftFunctorAdd' C (2 * m) (2 * n) (2 * k) (by rw [← h]; ring)).hom.app X ≫
        (t.isoEvenShift n).inv.app (X⟦2 * m⟧) ≫ (t.isoEvenShift m).inv.app X := by
    simpa [isoEvenShift] using (t.periodicityIso).periodicityZPow_add_hom_app m n k h X
  rw [← cancel_mono ((t.isoEvenShift k).inv.app X), Iso.hom_inv_id_app, hinv]; simp

end Basic

end TwoPeriodicStructure

/-! ### Section 3: `Λ`-Twisted `2`-Periodic Structures and Untwisting -/

/-- A `Λ`-twisted `2`-periodic structure on a category `C` equipped with a `ℤ`-shift and an
endofunctor `Λ : C ⥤ C` is a natural isomorphism `𝟭 C ≅ Λ ⋙ shiftFunctor C (2 : ℤ)`. No
compatibility with the single shift `shiftFunctor C (1 : ℤ)` is assumed. -/
@[ext]
structure TwistedTwoPeriodicStructure (C : Type u) [Category.{v} C] [HasShift C ℤ]
    (Λ : C ⥤ C) where
  /-- The underlying natural isomorphism `𝟭 C ≅ Λ ⋙ shiftFunctor C (2 : ℤ)`. -/
  iso : 𝟭 C ≅ Λ ⋙ shiftFunctor C (2 : ℤ)

namespace TwistedTwoPeriodicStructure

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] {Λ : C ⥤ C}

/-- The objectwise twisted `2`-periodicity isomorphism `X ≅ (Λ.obj X)⟦(2 : ℤ)⟧` at `X : C`. -/
def toIso (t : TwistedTwoPeriodicStructure C Λ) (X : C) : X ≅ (Λ.obj X)⟦(2 : ℤ)⟧ := t.iso.app X

theorem toIso_def (t : TwistedTwoPeriodicStructure C Λ) (X : C) : t.toIso X = t.iso.app X := by rfl

@[simp, grind =] theorem toIso_hom (t : TwistedTwoPeriodicStructure C Λ) (X : C) :
    (t.toIso X).hom = t.iso.hom.app X := by rfl

@[simp, grind =] theorem toIso_inv (t : TwistedTwoPeriodicStructure C Λ) (X : C) :
    (t.toIso X).inv = t.iso.inv.app X := by rfl

/-- Canonical equivalence identifying `𝟭 C`-twisted `2`-periodic structures with untwisted
`2`-periodic structures on `C`. -/
def equivTwoPeriodicId : TwistedTwoPeriodicStructure C (𝟭 C) ≃ TwoPeriodicStructure C where
  toFun t := ⟨t.iso ≪≫ (shiftFunctor C (2 : ℤ)).leftUnitor⟩
  invFun t := ⟨t.iso ≪≫ (shiftFunctor C (2 : ℤ)).leftUnitor.symm⟩
  left_inv t := by ext X; simp
  right_inv t := by ext X; simp

@[simp, grind =] theorem equivTwoPeriodicId_apply (t : TwistedTwoPeriodicStructure C (𝟭 C)) :
    equivTwoPeriodicId t = ⟨t.iso ≪≫ (shiftFunctor C (2 : ℤ)).leftUnitor⟩ := by rfl

@[simp, grind =] theorem equivTwoPeriodicId_symm_apply (t : TwoPeriodicStructure C) :
    equivTwoPeriodicId.symm t = ⟨t.iso ≪≫ (shiftFunctor C (2 : ℤ)).leftUnitor.symm⟩ := by rfl

/-- Given a trivialization `e : 𝟭 C ≅ Λ`, untwisting gives an explicit bijection
`TwistedTwoPeriodicStructure C Λ ≃ TwoPeriodicStructure C`. -/
def untwistEquiv (e : 𝟭 C ≅ Λ) : TwistedTwoPeriodicStructure C Λ ≃ TwoPeriodicStructure C where
  toFun t :=
    ⟨t.iso ≪≫ Functor.isoWhiskerRight e.symm (shiftFunctor C (2 : ℤ)) ≪≫
      (shiftFunctor C (2 : ℤ)).leftUnitor⟩
  invFun t :=
    ⟨t.iso ≪≫ (shiftFunctor C (2 : ℤ)).leftUnitor.symm ≪≫
      Functor.isoWhiskerRight e (shiftFunctor C (2 : ℤ))⟩
  left_inv t := by ext X; simp [← Functor.map_comp]
  right_inv t := by ext X; simp [← Functor.map_comp]

@[simp, grind =] theorem untwistEquiv_apply (e : 𝟭 C ≅ Λ) (t : TwistedTwoPeriodicStructure C Λ) :
    untwistEquiv e t =
      ⟨t.iso ≪≫ Functor.isoWhiskerRight e.symm (shiftFunctor C (2 : ℤ)) ≪≫
        (shiftFunctor C (2 : ℤ)).leftUnitor⟩ := by rfl

@[simp, grind =] theorem untwistEquiv_symm_apply (e : 𝟭 C ≅ Λ) (t : TwoPeriodicStructure C) :
    (untwistEquiv e).symm t =
      ⟨t.iso ≪≫ (shiftFunctor C (2 : ℤ)).leftUnitor.symm ≪≫
        Functor.isoWhiskerRight e (shiftFunctor C (2 : ℤ))⟩ := by rfl

/-- Untwisting along `Iso.refl (𝟭 C)` recovers `equivTwoPeriodicId`. -/
@[simp, grind =] theorem untwistEquiv_refl :
    untwistEquiv (Iso.refl (𝟭 C)) = equivTwoPeriodicId := by ext t X; simp

/-! ### Section 4: Simply Transitive `(CatCenter C)ˣ`-Torsor Actions -/

/-- Left scalar action of `(_root_.CategoryTheory.CatCenter C)ˣ` on
`TwistedTwoPeriodicStructure C Λ` by precomposing with
`CatCenter.unitsToNatIso u : 𝟭 C ≅ 𝟭 C`. -/
instance instSMulCatCenterUnits :
    SMul (_root_.CategoryTheory.CatCenter C)ˣ (TwistedTwoPeriodicStructure C Λ) where
  smul u t := ⟨CatCenter.unitsToNatIso u ≪≫ t.iso⟩

theorem smul_def (u : (_root_.CategoryTheory.CatCenter C)ˣ)
    (t : TwistedTwoPeriodicStructure C Λ) :
    u • t = ⟨CatCenter.unitsToNatIso u ≪≫ t.iso⟩ := by rfl

@[simp, grind =] theorem smul_iso (u : (_root_.CategoryTheory.CatCenter C)ˣ)
    (t : TwistedTwoPeriodicStructure C Λ) :
    (u • t).iso = CatCenter.unitsToNatIso u ≪≫ t.iso := by rfl

/-- The `(_root_.CategoryTheory.CatCenter C)ˣ`-action on `TwistedTwoPeriodicStructure C Λ` is a
`MulAction`. -/
instance instMulActionCatCenterUnits :
    MulAction (_root_.CategoryTheory.CatCenter C)ˣ (TwistedTwoPeriodicStructure C Λ) where
  one_smul t := by ext X; simp
  mul_smul u v t := by ext X; simp

/-- The unique central unit `diff t₁ t₂ : (_root_.CategoryTheory.CatCenter C)ˣ` transporting
`t₂` to `t₁`. -/
def diff (t₁ t₂ : TwistedTwoPeriodicStructure C Λ) : (_root_.CategoryTheory.CatCenter C)ˣ :=
  CatCenter.natIsoToUnits (t₁.iso ≪≫ t₂.iso.symm)

theorem diff_def (t₁ t₂ : TwistedTwoPeriodicStructure C Λ) :
    diff t₁ t₂ = CatCenter.natIsoToUnits (t₁.iso ≪≫ t₂.iso.symm) := by rfl

@[simp, grind =] theorem diff_val_app (t₁ t₂ : TwistedTwoPeriodicStructure C Λ) (X : C) :
    (diff t₁ t₂).val.app X = t₁.iso.hom.app X ≫ t₂.iso.inv.app X := by rfl

@[simp, grind =] theorem diff_smul (t₁ t₂ : TwistedTwoPeriodicStructure C Λ) :
    diff t₁ t₂ • t₂ = t₁ := by ext X; simp

@[simp, grind =] theorem diff_smul_left (u : (_root_.CategoryTheory.CatCenter C)ˣ)
    (t : TwistedTwoPeriodicStructure C Λ) :
    diff (u • t) t = u := by ext X; simp

@[simp, grind =] theorem diff_self (t : TwistedTwoPeriodicStructure C Λ) : diff t t = 1 := by
  ext X; simp

theorem diff_symm (t₁ t₂ : TwistedTwoPeriodicStructure C Λ) :
    diff t₂ t₁ = (diff t₁ t₂)⁻¹ := by ext X; simp [diff]

theorem diff_mul_diff (t₁ t₂ t₃ : TwistedTwoPeriodicStructure C Λ) :
    diff t₁ t₂ * diff t₂ t₃ = diff t₁ t₃ := by
  ext X; simp [_root_.CategoryTheory.CatCenter.mul_app]

theorem smul_eq_iff (u : (_root_.CategoryTheory.CatCenter C)ˣ)
    (t₁ t₂ : TwistedTwoPeriodicStructure C Λ) :
    u • t₂ = t₁ ↔ u = diff t₁ t₂ :=
  ⟨fun h ↦ by rw [← h, diff_smul_left], fun h ↦ by rw [h, diff_smul]⟩

/-- The `(_root_.CategoryTheory.CatCenter C)ˣ`-action on `TwistedTwoPeriodicStructure C Λ` is
free. -/
theorem smul_right_injective (t : TwistedTwoPeriodicStructure C Λ) :
    Function.Injective
      (· • t : (_root_.CategoryTheory.CatCenter C)ˣ → TwistedTwoPeriodicStructure C Λ) := by
  intro u v huv; dsimp only at huv
  have h1 := diff_smul_left u t; rw [huv, diff_smul_left] at h1; exact h1.symm

/-- `TwistedTwoPeriodicStructure C Λ` is a free and transitive
`(_root_.CategoryTheory.CatCenter C)ˣ`-torsor. -/
theorem existsUnique_smul_eq (t₁ t₂ : TwistedTwoPeriodicStructure C Λ) :
    ∃! u : (_root_.CategoryTheory.CatCenter C)ˣ, u • t₂ = t₁ :=
  ⟨diff t₁ t₂, diff_smul t₁ t₂, fun u hu ↦ (smul_eq_iff u t₁ t₂).1 hu⟩

end TwistedTwoPeriodicStructure

namespace TwoPeriodicStructure

variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

/-- Left scalar action of `(_root_.CategoryTheory.CatCenter C)ˣ` on `TwoPeriodicStructure C` by
precomposing with `CatCenter.unitsToNatIso u : 𝟭 C ≅ 𝟭 C`. -/
instance instSMulCatCenterUnits :
    SMul (_root_.CategoryTheory.CatCenter C)ˣ (TwoPeriodicStructure C) where
  smul u t := ⟨CatCenter.unitsToNatIso u ≪≫ t.iso⟩

theorem smul_def (u : (_root_.CategoryTheory.CatCenter C)ˣ) (t : TwoPeriodicStructure C) :
    u • t = ⟨CatCenter.unitsToNatIso u ≪≫ t.iso⟩ := by rfl

@[simp, grind =] theorem smul_iso (u : (_root_.CategoryTheory.CatCenter C)ˣ)
    (t : TwoPeriodicStructure C) :
    (u • t).iso = CatCenter.unitsToNatIso u ≪≫ t.iso := by rfl

/-- The `(_root_.CategoryTheory.CatCenter C)ˣ`-action on `TwoPeriodicStructure C` is a
`MulAction`. -/
instance instMulActionCatCenterUnits :
    MulAction (_root_.CategoryTheory.CatCenter C)ˣ (TwoPeriodicStructure C) where
  one_smul t := by ext X; simp
  mul_smul u v t := by ext X; simp

/-- The unique central unit `diff t₁ t₂ : (_root_.CategoryTheory.CatCenter C)ˣ` transporting
`t₂` to `t₁`. -/
def diff (t₁ t₂ : TwoPeriodicStructure C) : (_root_.CategoryTheory.CatCenter C)ˣ :=
  CatCenter.natIsoToUnits (t₁.iso ≪≫ t₂.iso.symm)

theorem diff_def (t₁ t₂ : TwoPeriodicStructure C) :
    diff t₁ t₂ = CatCenter.natIsoToUnits (t₁.iso ≪≫ t₂.iso.symm) := by rfl

@[simp, grind =] theorem diff_val_app (t₁ t₂ : TwoPeriodicStructure C) (X : C) :
    (diff t₁ t₂).val.app X = t₁.iso.hom.app X ≫ t₂.iso.inv.app X := by rfl

@[simp, grind =] theorem diff_smul (t₁ t₂ : TwoPeriodicStructure C) :
    diff t₁ t₂ • t₂ = t₁ := by ext X; simp

@[simp, grind =] theorem diff_smul_left (u : (_root_.CategoryTheory.CatCenter C)ˣ)
    (t : TwoPeriodicStructure C) :
    diff (u • t) t = u := by ext X; simp

@[simp, grind =] theorem diff_self (t : TwoPeriodicStructure C) : diff t t = 1 := by ext X; simp

theorem diff_symm (t₁ t₂ : TwoPeriodicStructure C) :
    diff t₂ t₁ = (diff t₁ t₂)⁻¹ := by ext X; simp [diff]

theorem diff_mul_diff (t₁ t₂ t₃ : TwoPeriodicStructure C) :
    diff t₁ t₂ * diff t₂ t₃ = diff t₁ t₃ := by
  ext X; simp [_root_.CategoryTheory.CatCenter.mul_app]

theorem smul_eq_iff (u : (_root_.CategoryTheory.CatCenter C)ˣ) (t₁ t₂ : TwoPeriodicStructure C) :
    u • t₂ = t₁ ↔ u = diff t₁ t₂ :=
  ⟨fun h ↦ by rw [← h, diff_smul_left], fun h ↦ by rw [h, diff_smul]⟩

/-- The `(_root_.CategoryTheory.CatCenter C)ˣ`-action on `TwoPeriodicStructure C` is free. -/
theorem smul_right_injective (t : TwoPeriodicStructure C) :
    Function.Injective
      (· • t : (_root_.CategoryTheory.CatCenter C)ˣ → TwoPeriodicStructure C) := by
  intro u v huv; dsimp only at huv
  have h1 := diff_smul_left u t; rw [huv, diff_smul_left] at h1; exact h1.symm

/-- `TwoPeriodicStructure C` is a free and transitive
`(_root_.CategoryTheory.CatCenter C)ˣ`-torsor. -/
theorem existsUnique_smul_eq (t₁ t₂ : TwoPeriodicStructure C) :
    ∃! u : (_root_.CategoryTheory.CatCenter C)ˣ, u • t₂ = t₁ :=
  ⟨diff t₁ t₂, diff_smul t₁ t₂, fun u hu ↦ (smul_eq_iff u t₁ t₂).1 hu⟩

end TwoPeriodicStructure

namespace TwistedTwoPeriodicStructure

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] {Λ : C ⥤ C}

/-- Untwisting along `e : 𝟭 C ≅ Λ` is `(_root_.CategoryTheory.CatCenter C)ˣ`-equivariant. -/
@[grind =] theorem untwistEquiv_smul (e : 𝟭 C ≅ Λ) (u : (_root_.CategoryTheory.CatCenter C)ˣ)
    (t : TwistedTwoPeriodicStructure C Λ) :
    untwistEquiv e (u • t) = u • untwistEquiv e t := by ext X; simp

/-- Untwisting along `e : 𝟭 C ≅ Λ` preserves the
`(_root_.CategoryTheory.CatCenter C)ˣ`-torsor difference ratio. -/
@[grind =] theorem untwistEquiv_diff (e : 𝟭 C ≅ Λ) (t₁ t₂ : TwistedTwoPeriodicStructure C Λ) :
    TwoPeriodicStructure.diff (untwistEquiv e t₁) (untwistEquiv e t₂) = diff t₁ t₂ := by
  ext X; simp [← Functor.map_comp_assoc]

end TwistedTwoPeriodicStructure

/-! ### Section 5: Transport Along Shift-Commuting Equivalences and Stabilizers -/

namespace TwoPeriodicStructure

section Transport

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ]
  {D : Type u₂} [Category.{v₂} D] [HasShift D ℤ]
  {E : Type u₃} [Category.{v₃} E] [HasShift E ℤ]

private def transportFun (e : C ≌ D) [e.functor.CommShift ℤ] (t : TwoPeriodicStructure C) :
    TwoPeriodicStructure D where
  iso :=
    e.counitIso.symm ≪≫
      Functor.isoWhiskerLeft e.inverse e.functor.leftUnitor.symm ≪≫
      Functor.isoWhiskerLeft e.inverse (Functor.isoWhiskerRight t.iso e.functor) ≪≫
      Functor.isoWhiskerLeft e.inverse (e.functor.commShiftIso (2 : ℤ)) ≪≫
      (Functor.associator e.inverse e.functor (shiftFunctor D (2 : ℤ))).symm ≪≫
      Functor.isoWhiskerRight e.counitIso (shiftFunctor D (2 : ℤ)) ≪≫
      (shiftFunctor D (2 : ℤ)).leftUnitor

private def transportInv (e : C ≌ D) [e.functor.CommShift ℤ] (s : TwoPeriodicStructure D) :
    TwoPeriodicStructure C where
  iso :=
    e.unitIso ≪≫
      Functor.isoWhiskerLeft e.functor e.inverse.leftUnitor.symm ≪≫
      Functor.isoWhiskerLeft e.functor (Functor.isoWhiskerRight s.iso e.inverse) ≪≫
      (Functor.associator e.functor (shiftFunctor D (2 : ℤ)) e.inverse).symm ≪≫
      Functor.isoWhiskerRight (e.functor.commShiftIso (2 : ℤ)).symm e.inverse ≪≫
      Functor.associator (shiftFunctor C (2 : ℤ)) e.functor e.inverse ≪≫
      Functor.isoWhiskerLeft (shiftFunctor C (2 : ℤ)) e.unitIso.symm ≪≫
      (shiftFunctor C (2 : ℤ)).rightUnitor

private lemma transportFun_hom_app_functor (e : C ≌ D) [e.functor.CommShift ℤ]
    (t : TwoPeriodicStructure C) (X : C) :
    (transportFun e t).iso.hom.app (e.functor.obj X) =
      e.functor.map (t.iso.hom.app X) ≫ (e.functor.commShiftIso (2 : ℤ)).hom.app X := by
  have hfun : (transportFun e t).iso.hom.app (e.functor.obj X) =
      e.counitIso.inv.app (e.functor.obj X) ≫
        e.functor.map (t.iso.hom.app (e.inverse.obj (e.functor.obj X))) ≫
        (e.functor.commShiftIso (2 : ℤ)).hom.app (e.inverse.obj (e.functor.obj X)) ≫
        (e.counitIso.hom.app (e.functor.obj X))⟦(2 : ℤ)⟧' := by simp [transportFun]
  have ht : e.unitIso.hom.app X ≫ t.iso.hom.app (e.inverse.obj (e.functor.obj X)) =
      t.iso.hom.app X ≫ (e.unitIso.hom.app X)⟦(2 : ℤ)⟧' :=
    t.iso.hom.naturality (e.unitIso.hom.app X)
  have hcs := e.functor.commShiftIso_hom_naturality (e.unitIso.hom.app X) (2 : ℤ)
  rw [hfun, e.counitInv_app_functor, e.counit_app_functor, ← e.functor.map_comp_assoc, ht,
    e.functor.map_comp_assoc, reassoc_of% hcs, ← Functor.map_comp, ← e.functor.map_comp,
    e.unitIso_hom_inv_id_app, e.functor.map_id, _root_.CategoryTheory.Functor.map_id,
    Category.comp_id]

private lemma transportInv_hom_app (e : C ≌ D) [e.functor.CommShift ℤ]
    (s : TwoPeriodicStructure D) (X : C) :
    (transportInv e s).iso.hom.app X =
      e.unitIso.hom.app X ≫ e.inverse.map (s.iso.hom.app (e.functor.obj X)) ≫
        e.inverse.map ((e.functor.commShiftIso (2 : ℤ)).inv.app X) ≫
          e.unitIso.inv.app (X⟦(2 : ℤ)⟧) := by simp [transportInv]

/-- Transport of `2`-periodic structures along a shift-commuting equivalence `e : C ≌ D`. On
`e.functor.obj X`, `(transport e t).iso.hom` acts as
`e.functor.map (t.iso.hom.app X) ≫ (e.functor.commShiftIso 2).hom.app X`. -/
def transport (e : C ≌ D) [e.functor.CommShift ℤ] :
    TwoPeriodicStructure C ≃ TwoPeriodicStructure D where
  toFun := transportFun e
  invFun := transportInv e
  left_inv t := by
    ext X
    have hu : e.unitIso.hom.app X ≫ e.inverse.map (e.functor.map (t.iso.hom.app X)) =
        t.iso.hom.app X ≫ e.unitIso.hom.app (X⟦(2 : ℤ)⟧) := e.unit_naturality (t.iso.hom.app X)
    rw [transportInv_hom_app, transportFun_hom_app_functor, ← e.inverse.map_comp_assoc,
      Category.assoc, Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]
    rw [Category.comp_id, reassoc_of% hu, e.unitIso_hom_inv_id_app, Category.comp_id]
  right_inv s := by
    refine ext_of_essSurj e.functor fun X ↦ ?_
    rw [transportFun_hom_app_functor, transportInv_hom_app, e.functor.map_comp, e.functor.map_comp,
      e.functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
      ← e.counitInv_app_functor, ← e.counit_app_functor]
    have h1 : e.functor.map (e.inverse.map ((e.functor.commShiftIso (2 : ℤ)).inv.app X)) ≫
        e.counitIso.hom.app (e.functor.obj (X⟦(2 : ℤ)⟧)) =
        e.counitIso.hom.app ((e.functor.obj X)⟦(2 : ℤ)⟧) ≫
          (e.functor.commShiftIso (2 : ℤ)).inv.app X :=
      e.counitIso.hom.naturality ((e.functor.commShiftIso (2 : ℤ)).inv.app X)
    have h2 : e.functor.map (e.inverse.map (s.iso.hom.app (e.functor.obj X))) ≫
        e.counitIso.hom.app ((e.functor.obj X)⟦(2 : ℤ)⟧) =
        e.counitIso.hom.app (e.functor.obj X) ≫ s.iso.hom.app (e.functor.obj X) :=
      e.counitIso.hom.naturality (s.iso.hom.app (e.functor.obj X))
    rw [reassoc_of% h1, Iso.inv_hom_id_app]
    dsimp only [Functor.comp_obj]
    rw [Category.comp_id, h2]; simp

theorem transport_apply_hom_app (e : C ≌ D) [e.functor.CommShift ℤ]
    (t : TwoPeriodicStructure C) (Y : D) :
    (transport e t).iso.hom.app Y =
      e.counitIso.inv.app Y ≫ e.functor.map (t.iso.hom.app (e.inverse.obj Y)) ≫
        (e.functor.commShiftIso (2 : ℤ)).hom.app (e.inverse.obj Y) ≫
          (e.counitIso.hom.app Y)⟦(2 : ℤ)⟧' := by simp [transport, transportFun]

/-- On `e.functor.obj X`, `(TwoPeriodicStructure.transport e t).iso.hom` simplifies to
`e.functor.map (t.iso.hom.app X) ≫ (e.functor.commShiftIso 2).hom.app X`. -/
@[simp, grind =] theorem transport_apply_hom_app_functor (e : C ≌ D) [e.functor.CommShift ℤ]
    (t : TwoPeriodicStructure C) (X : C) :
    (transport e t).iso.hom.app (e.functor.obj X) =
      e.functor.map (t.iso.hom.app X) ≫ (e.functor.commShiftIso (2 : ℤ)).hom.app X :=
  transportFun_hom_app_functor e t X

/-- Transport along `_root_.CategoryTheory.Equivalence.refl` is the identity equivalence on
`TwoPeriodicStructure C`. -/
@[simp, grind =] theorem transport_refl :
    transport (_root_.CategoryTheory.Equivalence.refl (C := C)) =
      Equiv.refl (TwoPeriodicStructure C) := by
  ext t X
  simpa using transport_apply_hom_app_functor (_root_.CategoryTheory.Equivalence.refl (C := C)) t X

/-- Transport along a composite equivalence `e.trans f` composes `transport e` and `transport f`. -/
theorem transport_trans (e : C ≌ D) (f : D ≌ E)
    [Functor.CommShift e.functor ℤ] [Functor.CommShift f.functor ℤ] :
    transport (e.trans f) = (transport e).trans (transport f) := by
  ext t : 1
  refine ext_of_essSurj (e.trans f).functor fun X ↦ ?_
  rw [transport_apply_hom_app_functor]
  change (e.trans f).functor.map (t.iso.hom.app X) ≫
      ((e.functor ⋙ f.functor).commShiftIso (2 : ℤ)).hom.app X =
    (transport f (transport e t)).iso.hom.app (f.functor.obj (e.functor.obj X))
  rw [transport_apply_hom_app_functor, transport_apply_hom_app_functor,
    Functor.commShiftIso_comp_hom_app]
  simp [Category.assoc]

@[simp, grind =] theorem transport_trans_apply (e : C ≌ D) (f : D ≌ E)
    [Functor.CommShift e.functor ℤ] [Functor.CommShift f.functor ℤ] (t : TwoPeriodicStructure C) :
    transport (e.trans f) t = transport f (transport e t) := by
  rw [transport_trans, Equiv.trans_apply]

/-- Transport of `2`-periodic structures is equivariant with respect to
`Units.mapEquiv e.catCenterMulEquiv`. -/
@[simp, grind =] theorem transport_smul (e : C ≌ D) [e.functor.CommShift ℤ]
    (u : (_root_.CategoryTheory.CatCenter C)ˣ) (t : TwoPeriodicStructure C) :
    transport e (u • t) = Units.mapEquiv e.catCenterMulEquiv u • transport e t := by
  refine ext_of_essSurj e.functor fun X ↦ ?_
  rw [transport_apply_hom_app_functor]; simp [Category.assoc]

/-- Transport of `2`-periodic structures intertwines difference ratios via
`Units.mapEquiv e.catCenterMulEquiv`. -/
@[simp, grind =] theorem transport_diff (e : C ≌ D) [e.functor.CommShift ℤ]
    (t₁ t₂ : TwoPeriodicStructure C) :
    diff (transport e t₁) (transport e t₂) = Units.mapEquiv e.catCenterMulEquiv (diff t₁ t₂) := by
  symm; rw [← smul_eq_iff, ← transport_smul, diff_smul]

end Transport

section ProdCommShift

open TauCeti

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (A : Type*) [AddMonoid A] [HasShift C A] [HasShift D A]

/-- The coordinate-swap functor `_root_.CategoryTheory.Prod.swap C D` commutes strictly with the
componentwise shift. -/
noncomputable scoped instance instCommShiftProdSwap :
    (_root_.CategoryTheory.Prod.swap C D).CommShift A where
  commShiftIso _ := Iso.refl _
  commShiftIso_zero := by ext ⟨X, Y⟩ <;> simp [Functor.CommShift.isoZero_hom_app]
  commShiftIso_add a b := by ext ⟨X, Y⟩ <;> simp [Functor.CommShift.isoAdd_hom_app]

section
open scoped TwoPeriodicStructure

@[simp, grind =] theorem commShiftIso_prodSwap (a : A) :
    (_root_.CategoryTheory.Prod.swap C D).commShiftIso a = Iso.refl _ := by rfl

end

/-- The forward functor of `_root_.CategoryTheory.Prod.braiding C D` commutes with the
componentwise shift. -/
noncomputable scoped instance instCommShiftProdBraiding :
    (_root_.CategoryTheory.Prod.braiding C D).functor.CommShift A :=
  let _ := instCommShiftProdSwap A (C := C) (D := D)
  inferInstanceAs ((_root_.CategoryTheory.Prod.swap C D).CommShift A)

end ProdCommShift

section Prod

open TauCeti
open scoped TwoPeriodicStructure

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ]
  {D : Type u₂} [Category.{v₂} D] [HasShift D ℤ]

/-- Componentwise product of `2`-periodic structures on `C × D`. -/
noncomputable def prod (t₁ : TwoPeriodicStructure C) (t₂ : TwoPeriodicStructure D) :
    TwoPeriodicStructure (C × D) where
  iso := NatIso.ofComponents (fun X ↦ (t₁.toIso X.1).prod (t₂.toIso X.2)) fun f ↦
    Prod.hom_ext (t₁.iso.hom.naturality f.1) (t₂.iso.hom.naturality f.2)

theorem prod_def (t₁ : TwoPeriodicStructure C) (t₂ : TwoPeriodicStructure D) :
    t₁.prod t₂ =
      ⟨NatIso.ofComponents (fun X ↦ (t₁.toIso X.1).prod (t₂.toIso X.2)) fun f ↦
        Prod.hom_ext (by simpa using t₁.iso.hom.naturality f.1)
          (by simpa using t₂.iso.hom.naturality f.2)⟩ := by rfl

@[simp, grind =] theorem prod_iso_hom_app (t₁ : TwoPeriodicStructure C)
    (t₂ : TwoPeriodicStructure D) (X : C × D) :
    (t₁.prod t₂).iso.hom.app X = (t₁.iso.hom.app X.1, t₂.iso.hom.app X.2) := by rfl

/-- Transporting `t₁.prod t₂` along `_root_.CategoryTheory.Prod.braiding C D` interchanges the
two factors. -/
@[simp, grind =] theorem transport_braiding_prod (t₁ : TwoPeriodicStructure C)
    (t₂ : TwoPeriodicStructure D) :
    transport (_root_.CategoryTheory.Prod.braiding C D) (t₁.prod t₂) = t₂.prod t₁ := by
  refine ext_of_essSurj (_root_.CategoryTheory.Prod.braiding C D).functor fun ⟨X, Y⟩ ↦ ?_
  rw [transport_apply_hom_app_functor]
  refine Prod.hom_ext ?_ ?_ <;> simp [_root_.CategoryTheory.Prod.braiding]

end Prod

end TwoPeriodicStructure

section Stabilizer

variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

/-- A shift-commuting self-equivalence `e : C ≌ C` preserves a `2`-periodic structure `t` when
transporting `t` along `e` recovers `t`. -/
def PreservesTwoPeriodic (e : C ≌ C) [e.functor.CommShift ℤ]
    (t : TwoPeriodicStructure C) : Prop :=
  TwoPeriodicStructure.transport e t = t

theorem preservesTwoPeriodic_def (e : C ≌ C) [e.functor.CommShift ℤ]
    (t : TwoPeriodicStructure C) :
    PreservesTwoPeriodic e t ↔ TwoPeriodicStructure.transport e t = t := Iff.rfl

/-- A shift-commuting self-equivalence `e : C ≌ C` preserves `t : TwoPeriodicStructure C` iff
`e.functor` intertwines `t.iso.hom` with `(e.functor.commShiftIso 2).hom` on every `X : C`. -/
theorem preservesTwoPeriodic_iff (e : C ≌ C) [e.functor.CommShift ℤ]
    (t : TwoPeriodicStructure C) :
    PreservesTwoPeriodic e t ↔
      ∀ X : C, e.functor.map (t.iso.hom.app X) ≫ (e.functor.commShiftIso (2 : ℤ)).hom.app X =
        t.iso.hom.app (e.functor.obj X) := by
  constructor
  · intro h X
    simpa only [TwoPeriodicStructure.transport_apply_hom_app_functor] using
      congrArg (fun s : TwoPeriodicStructure C ↦ s.iso.hom.app (e.functor.obj X)) h
  · intro h
    refine TwoPeriodicStructure.ext_of_essSurj e.functor fun X ↦ ?_
    rw [TwoPeriodicStructure.transport_apply_hom_app_functor]; exact h X

/-- The identity equivalence preserves every `2`-periodic structure. -/
theorem preservesTwoPeriodic_refl (t : TwoPeriodicStructure C) :
    PreservesTwoPeriodic (_root_.CategoryTheory.Equivalence.refl (C := C)) t := by
  rw [preservesTwoPeriodic_def, TwoPeriodicStructure.transport_refl, Equiv.refl_apply]

/-- Preservation of a `2`-periodic structure is closed under composition. -/
theorem preservesTwoPeriodic_trans (e f : C ≌ C)
    [Functor.CommShift e.functor ℤ] [Functor.CommShift f.functor ℤ]
    {t : TwoPeriodicStructure C} (he : PreservesTwoPeriodic e t)
    (hf : PreservesTwoPeriodic f t) :
    PreservesTwoPeriodic (e.trans f) t := by
  rw [preservesTwoPeriodic_def, TwoPeriodicStructure.transport_trans_apply,
    (preservesTwoPeriodic_def e t).1 he, (preservesTwoPeriodic_def f t).1 hf]

/-- If `e` preserves `t`, then `e` preserves `u • t` if and only if `u` is fixed by
`Units.mapEquiv e.catCenterMulEquiv`. -/
theorem preservesTwoPeriodic_smul_iff (e : C ≌ C) [e.functor.CommShift ℤ]
    (u : (_root_.CategoryTheory.CatCenter C)ˣ) {t : TwoPeriodicStructure C}
    (he : PreservesTwoPeriodic e t) :
    PreservesTwoPeriodic e (u • t) ↔ Units.mapEquiv e.catCenterMulEquiv u = u := by
  rw [preservesTwoPeriodic_def, TwoPeriodicStructure.transport_smul,
    (preservesTwoPeriodic_def e t).1 he]
  exact ⟨fun h ↦ TwoPeriodicStructure.smul_right_injective t h, fun h ↦ by rw [h]⟩

end Stabilizer

/-! ### Section 6: Negative Witness on `HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)` -/

section HomotopyCategoryNegativeWitness

/-- Over any nontrivial commutative ring `R`, the homotopy category of cochain complexes of
`R`-modules carries no `2`-periodic structure, since `R[0]⟦2⟧ ≇ R[0]` by shift orthogonality. -/
theorem isEmpty_twoPeriodicStructure_homotopyCategory_moduleCat
    (R : Type u) [CommRing R] [Nontrivial R] :
    IsEmpty (TwoPeriodicStructure (HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ))) := by
  refine ⟨fun t ↦ ?_⟩
  have h : (2 : ℤ) = 0 :=
    (nonempty_iso_shift_self_homotopySingleFunctor_iff (R := R) (2 : ℤ)).mp
      ⟨(t.toIso ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R R))).symm⟩
  omega

/-- Over `ℚ`, `HomotopyCategory (ModuleCat ℚ) (ComplexShape.up ℤ)` admits no `2`-periodic
structure. -/
theorem isEmpty_twoPeriodicStructure_homotopyCategory_moduleCat_rat :
    IsEmpty (TwoPeriodicStructure (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))) :=
  isEmpty_twoPeriodicStructure_homotopyCategory_moduleCat ℚ

end HomotopyCategoryNegativeWitness

end PaperLib.CategoryTheory

/-! ### Section 7: Positive & Nontrivial Action Witnesses on Matrix Factorizations -/

namespace PaperLib.MatrixFactorization.HomotopyCategory

open _root_.CategoryTheory
open PaperLib.CategoryTheory
open TauCeti
open TauCeti.MatrixFactorization
  (nullHomotopic parityShift parityShiftCompParityShiftIso rankOne
    quotientFunctor_map_eq_quotientFunctor_map_iff)
open TauCeti.MatrixFactorization.HomotopyCategory

universe u

section PositiveWitness

variable (S : Type u) [CommRing S] (w : S)

private theorem quotientFunctor_comp_parityShift_sq :
    (nullHomotopic (S := S) (w := w)).quotientFunctor ⋙
      ((parityShiftEquivalence (S := S) (w := w)).functor ⋙
        (parityShiftEquivalence (S := S) (w := w)).functor) =
    (parityShift (S := S) (w := w) ⋙ parityShift (S := S) (w := w)) ⋙
      (nullHomotopic (S := S) (w := w)).quotientFunctor := by
  rw [← Functor.assoc, quotientFunctor_comp_parityShiftEquivalence_functor, Functor.assoc,
    quotientFunctor_comp_parityShiftEquivalence_functor]; rfl

/-- The double parity-shift trivialization on `HMF(S, w)` descended from
`TauCeti.MatrixFactorization.parityShiftCompParityShiftIso.symm`. -/
noncomputable def idIsoParityShiftCompParityShift :
    𝟭 (TauCeti.MatrixFactorization.HomotopyCategory (S := S) (w := w)) ≅
      (parityShiftEquivalence (S := S) (w := w)).functor ⋙
        (parityShiftEquivalence (S := S) (w := w)).functor where
  hom := _root_.CategoryTheory.Quotient.natTransLift (nullHomotopic (S := S) (w := w)).rel
    (Functor.whiskerRight (parityShiftCompParityShiftIso (S := S) (w := w)).inv
        (nullHomotopic (S := S) (w := w)).quotientFunctor ≫
      eqToHom (quotientFunctor_comp_parityShift_sq S w).symm)
  inv := _root_.CategoryTheory.Quotient.natTransLift (nullHomotopic (S := S) (w := w)).rel
    (eqToHom (quotientFunctor_comp_parityShift_sq S w) ≫
      Functor.whiskerRight (parityShiftCompParityShiftIso (S := S) (w := w)).hom
        (nullHomotopic (S := S) (w := w)).quotientFunctor)
  hom_inv_id := by
    rw [_root_.CategoryTheory.Quotient.comp_natTransLift]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← Functor.whiskerRight_comp, Iso.inv_hom_id, Functor.whiskerRight_id']
    exact _root_.CategoryTheory.Quotient.natTransLift_id
      (nullHomotopic (S := S) (w := w)).rel _
  inv_hom_id := by
    rw [_root_.CategoryTheory.Quotient.comp_natTransLift]
    simp only [Category.assoc, ← Functor.whiskerRight_comp_assoc, Iso.hom_inv_id,
      Functor.whiskerRight_id', Category.id_comp, eqToHom_trans, eqToHom_refl]
    exact _root_.CategoryTheory.Quotient.natTransLift_id
      (nullHomotopic (S := S) (w := w)).rel _

theorem idIsoParityShiftCompParityShift_def :
    idIsoParityShiftCompParityShift S w =
      { hom := _root_.CategoryTheory.Quotient.natTransLift (nullHomotopic (S := S) (w := w)).rel
          (Functor.whiskerRight (parityShiftCompParityShiftIso (S := S) (w := w)).inv
              (nullHomotopic (S := S) (w := w)).quotientFunctor ≫
            eqToHom (by
              symm
              rw [← Functor.assoc, quotientFunctor_comp_parityShiftEquivalence_functor,
                Functor.assoc, quotientFunctor_comp_parityShiftEquivalence_functor]
              rfl))
        inv := _root_.CategoryTheory.Quotient.natTransLift (nullHomotopic (S := S) (w := w)).rel
          (eqToHom (by
              rw [← Functor.assoc, quotientFunctor_comp_parityShiftEquivalence_functor,
                Functor.assoc, quotientFunctor_comp_parityShiftEquivalence_functor]
              rfl) ≫
            Functor.whiskerRight (parityShiftCompParityShiftIso (S := S) (w := w)).hom
              (nullHomotopic (S := S) (w := w)).quotientFunctor)
        hom_inv_id := by
          rw [_root_.CategoryTheory.Quotient.comp_natTransLift]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            ← Functor.whiskerRight_comp, Iso.inv_hom_id, Functor.whiskerRight_id']
          exact _root_.CategoryTheory.Quotient.natTransLift_id
            (nullHomotopic (S := S) (w := w)).rel _
        inv_hom_id := by
          rw [_root_.CategoryTheory.Quotient.comp_natTransLift]
          simp only [Category.assoc, ← Functor.whiskerRight_comp_assoc, Iso.hom_inv_id,
            Functor.whiskerRight_id', Category.id_comp, eqToHom_trans, eqToHom_refl]
          exact _root_.CategoryTheory.Quotient.natTransLift_id
            (nullHomotopic (S := S) (w := w)).rel _ } := by rfl

/-- Componentwise evaluation of `idIsoParityShiftCompParityShift S w` via
`parityShiftCompParityShiftIso`. -/
theorem idIsoParityShiftCompParityShift_hom_app_quotientFunctor_obj
    (X : MatrixFactorization S w) :
    (idIsoParityShiftCompParityShift S w).hom.app
        ((nullHomotopic (S := S) (w := w)).quotientFunctor.obj X) =
      (nullHomotopic (S := S) (w := w)).quotientFunctor.map
        ((parityShiftCompParityShiftIso (S := S) (w := w)).inv.app X) ≫
        eqToHom (by
          simp only [Functor.comp_obj,
            parityShiftEquivalence_functor_obj_quotientFunctor_obj]) := by
  simp [idIsoParityShiftCompParityShift, eqToHom_app]

/-- Canonical `2`-periodic structure on `HMF(S, w)` built from `parityShiftCompParityShiftIso` and
`shiftFunctorOneIso`. -/
noncomputable def canonicalTwoPeriodicStructure :
    TwoPeriodicStructure (TauCeti.MatrixFactorization.HomotopyCategory (S := S) (w := w)) where
  iso :=
    idIsoParityShiftCompParityShift S w ≪≫
      Functor.isoWhiskerLeft (parityShiftEquivalence (S := S) (w := w)).functor
        (shiftFunctorOneIso S w).symm ≪≫
      Functor.isoWhiskerRight (shiftFunctorOneIso S w).symm
        (shiftFunctor (TauCeti.MatrixFactorization.HomotopyCategory (S := S) (w := w)) (1 : ℤ)) ≪≫
      (shiftFunctorAdd'
        (TauCeti.MatrixFactorization.HomotopyCategory (S := S) (w := w)) (1 : ℤ) (1 : ℤ) (2 : ℤ)
        (by decide)).symm

theorem canonicalTwoPeriodicStructure_def :
    canonicalTwoPeriodicStructure S w =
      ⟨idIsoParityShiftCompParityShift S w ≪≫
        Functor.isoWhiskerLeft (parityShiftEquivalence (S := S) (w := w)).functor
          (shiftFunctorOneIso S w).symm ≪≫
        Functor.isoWhiskerRight (shiftFunctorOneIso S w).symm
          (shiftFunctor
            (TauCeti.MatrixFactorization.HomotopyCategory (S := S) (w := w)) (1 : ℤ)) ≪≫
        (shiftFunctorAdd'
          (TauCeti.MatrixFactorization.HomotopyCategory (S := S) (w := w)) (1 : ℤ) (1 : ℤ) (2 : ℤ)
          (by decide)).symm⟩ := by rfl

theorem canonicalTwoPeriodicStructure_iso_def :
    (canonicalTwoPeriodicStructure S w).iso =
      idIsoParityShiftCompParityShift S w ≪≫
        Functor.isoWhiskerLeft (parityShiftEquivalence (S := S) (w := w)).functor
          (shiftFunctorOneIso S w).symm ≪≫
        Functor.isoWhiskerRight (shiftFunctorOneIso S w).symm
          (shiftFunctor
            (TauCeti.MatrixFactorization.HomotopyCategory (S := S) (w := w)) (1 : ℤ)) ≪≫
        (shiftFunctorAdd'
          (TauCeti.MatrixFactorization.HomotopyCategory (S := S) (w := w)) (1 : ℤ) (1 : ℤ) (2 : ℤ)
          (by decide)).symm := by rfl

end PositiveWitness

section NontrivialActionWitness

private lemma neg_one_ne_one_catCenter_units_rat :
    (-1 : (_root_.CategoryTheory.CatCenter
      (TauCeti.MatrixFactorization.HomotopyCategory (S := ℚ) (w := (0 : ℚ))))ˣ) ≠ 1 := by
  intro h
  let X : MatrixFactorization ℚ (0 : ℚ) := rankOne (0 : ℚ) 0 (mul_zero 0)
  have hq : (nullHomotopic (S := ℚ) (w := (0 : ℚ))).quotientFunctor.map (-𝟙 X) =
      (nullHomotopic (S := ℚ) (w := (0 : ℚ))).quotientFunctor.map (𝟙 X) := by
    simpa [_root_.CategoryTheory.CatCenter.app_neg] using congrArg
      (fun u : (_root_.CategoryTheory.CatCenter
          (TauCeti.MatrixFactorization.HomotopyCategory (S := ℚ) (w := (0 : ℚ))))ˣ ↦
        u.val.app ((nullHomotopic (S := ℚ) (w := (0 : ℚ))).quotientFunctor.obj X)) h
  obtain ⟨h₀, h₁, hnull⟩ := (quotientFunctor_map_eq_quotientFunctor_map_iff (-𝟙 X) (𝟙 X)).1 hq
  have hf0 : (CurvedDuplex.nullHomotopicMap h₀ h₁).f₀ = ((-𝟙 X - 𝟙 X).hom).f₀ :=
    congrArg CurvedDuplex.Hom.f₀ hnull
  have hzero : (CurvedDuplex.nullHomotopicMap h₀ h₁).f₀ = 0 := by
    rw [CurvedDuplex.nullHomotopicMap_f₀,
      show X.obj.d₀ = 0 from zero_smul ℚ (𝟙 (FGModuleCat.of ℚ ℚ)),
      show X.obj.d₁ = 0 from zero_smul ℚ (𝟙 (FGModuleCat.of ℚ ℚ))]
    exact show Preadditive.rightComp _ h₁ 0 + Preadditive.leftComp _ h₀ 0 = 0 by simp
  have hval := congrArg (fun f : X.obj.X₀ ⟶ X.obj.X₀ ↦ f.hom (1 : ℚ)) (hf0.symm.trans hzero)
  change (-1 : ℚ) - 1 = 0 at hval; norm_num at hval

/-- On `HMF(ℚ, 0)`, scaling `canonicalTwoPeriodicStructure ℚ 0` by `-1` yields a distinct
`2`-periodic structure. -/
theorem neg_one_smul_canonicalTwoPeriodicStructure_ne :
    (-1 : (_root_.CategoryTheory.CatCenter
        (TauCeti.MatrixFactorization.HomotopyCategory (S := ℚ) (w := (0 : ℚ))))ˣ) •
        canonicalTwoPeriodicStructure ℚ (0 : ℚ) ≠
      canonicalTwoPeriodicStructure ℚ (0 : ℚ) := fun h ↦
  neg_one_ne_one_catCenter_units_rat
    (TwoPeriodicStructure.smul_right_injective (canonicalTwoPeriodicStructure ℚ (0 : ℚ))
      (by simpa using h))

/-- Positive witness for `PreservesTwoPeriodic`: `_root_.CategoryTheory.Equivalence.refl` preserves
`canonicalTwoPeriodicStructure ℚ 0`. -/
theorem preservesTwoPeriodic_refl_rat :
    PreservesTwoPeriodic
      (_root_.CategoryTheory.Equivalence.refl
        (C := TauCeti.MatrixFactorization.HomotopyCategory (S := ℚ) (w := (0 : ℚ))))
      (canonicalTwoPeriodicStructure ℚ (0 : ℚ)) :=
  preservesTwoPeriodic_refl (canonicalTwoPeriodicStructure ℚ (0 : ℚ))

open scoped PaperLib.CategoryTheory.TwoPeriodicStructure in
/-- Negative witness for `PreservesTwoPeriodic`: on `HMF(ℚ, 0) × HMF(ℚ, 0)`, `Prod.braiding`
does not preserve `(t, (-1) • t)`. -/
theorem not_preservesTwoPeriodic_braiding_rat :
    ¬ PreservesTwoPeriodic
        (Prod.braiding (TauCeti.MatrixFactorization.HomotopyCategory (S := ℚ) (w := (0 : ℚ)))
          (TauCeti.MatrixFactorization.HomotopyCategory (S := ℚ) (w := (0 : ℚ))))
        ((canonicalTwoPeriodicStructure ℚ (0 : ℚ)).prod
          ((-1 : (_root_.CategoryTheory.CatCenter
              (TauCeti.MatrixFactorization.HomotopyCategory (S := ℚ) (w := (0 : ℚ))))ˣ) •
            canonicalTwoPeriodicStructure ℚ (0 : ℚ))) := by
  intro h
  rw [preservesTwoPeriodic_def, TwoPeriodicStructure.transport_braiding_prod] at h
  refine neg_one_smul_canonicalTwoPeriodicStructure_ne ?_
  ext X
  exact congrArg
    (fun s : TwoPeriodicStructure
        (TauCeti.MatrixFactorization.HomotopyCategory (S := ℚ) (w := (0 : ℚ)) ×
          TauCeti.MatrixFactorization.HomotopyCategory (S := ℚ) (w := (0 : ℚ))) ↦
      (s.iso.hom.app (X, X)).1) h

end NontrivialActionWitness

end PaperLib.MatrixFactorization.HomotopyCategory
