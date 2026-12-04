module

public import PaperLib.CategoryTheory.Extriangulated.ExtensionClosed
public import PaperLib.CategoryTheory.Exact.ConflationK0Interop.ExactExtriangulatedBridge
public import PaperLib.CategoryTheory.Exact.ConflationK0Interop.GrothendieckEulerMap
public import TauCeti.CategoryTheory.GrothendieckGroup.FiniteDimensionalVectorSpace
public import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis

import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Ring.Parity
import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.CategoryTheory.Exact.Abelian
import TauCeti.CategoryTheory.Exact.Functor
import TauCeti.CategoryTheory.Exact.Split
import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
import TauCeti.CategoryTheory.GrothendieckGroup.Split
import TauCeti.CategoryTheory.ObjectProperty

/-!
# Extension-Closed Subcategories, Conflation Filtrations, and `K₀` Dimension Bridges

This module bridges extension-closed full subcategories between Quillen exact structures
(`TauCeti.ExactStructure.IsExtensionClosed`, `TauCeti.ExactStructure.fullSubcategory`) and
extriangulated structures (`CategoryTheory.ExtriangulatedStructure.IsExtensionClosed`,
`restrictToExtensionClosedOfBiproducts`), develops the induced `ExactK0` inclusion homomorphism
`extensionClosed_exactK0Hom` and conflation-filtration invariance (including Jordan--Hölder
multiplicities), and provides concrete finite-dimensional vector-space `K₀` isomorphism and
even-dimension witnesses.

## Main declarations

- `CategoryTheory.ConflationK0Interop.isExtensionClosed_exact_iff_extriangulated`:
  equivalence between Quillen and extriangulated extension closure for `ofExactStructure E`.
- `CategoryTheory.ConflationK0Interop.ofExactStructure_fullSubcategory_isConflation_iff_restrict`:
  identification of conflations of `ofExactStructure (E.fullSubcategory P hP)` with restricted
  extriangulated conflations.
- `CategoryTheory.ConflationK0Interop.extensionClosed_exactK0Hom`: induced homomorphism
  `TauCeti.ExactK0 (E.fullSubcategory P hP) →+ TauCeti.ExactK0 E` together with inclusion
  monotonicity, naturality, surjectivity, and Euler-lift compatibility.
- `CategoryTheory.ConflationK0Interop.ConflationFiltration`: finite conflation filtrations with
  extension-closed inheritance, `ExactK0` graded-piece decomposition, Jordan--Hölder filtration
  invariance, and multiplicity additivity via `TauCeti.jordanHolderCoordinate`.
- `CategoryTheory.ConflationK0Interop.fgModuleCatAbelianExactK0EquivInt`,
  `CategoryTheory.ConflationK0Interop.evenDimProperty`: explicit dimension isomorphisms and
  strictly intermediate extension-closed subcategory witnesses over fields.
-/

public section

namespace CategoryTheory.ConflationK0Interop

open CategoryTheory CategoryTheory.Limits ZeroObject

universe w w' w'' v v' v'' u u' u''

/-! ### Section 1: Extension-Closure Bridge Between Quillen Exact and Extriangulated Structures -/

section ExtensionClosureBridge

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- An object property `P : ObjectProperty C` is extension-closed in the Quillen exact structure
`E` if and only if it is extension-closed in `ExtriangulatedStructure.ofExactStructure E`. -/
theorem isExtensionClosed_exact_iff_extriangulated
    (E : TauCeti.ExactStructure C) (P : ObjectProperty C) :
    E.IsExtensionClosed P ↔ (ExtriangulatedStructure.ofExactStructure E).IsExtensionClosed P := by
  refine ⟨fun hP ↦ ExtriangulatedStructure.IsExtensionClosed.of_isConflation ?_, fun hP ↦ ⟨?_⟩⟩
  · intro A B C₀ x y hxy hA hC₀
    obtain ⟨h, hc⟩ := (extriangulatedIsConflation_mk_iff E x y).mp hxy
    exact hP.prop_X₂ hc hA hC₀
  · intro S hS h₁ h₃
    have hconf : (ExtriangulatedStructure.ofExactStructure E).IsConflation S.f S.g :=
      (extriangulatedIsConflation_iff_conflation E S).mpr hS
    exact (ExtriangulatedStructure.ofExactStructure E).prop_mid_of_isConflation P hconf h₁ h₃

/-- Transfer from Quillen extension closure to extriangulated extension closure. -/
theorem extriangulatedIsExtensionClosed_of_exact
    {E : TauCeti.ExactStructure C} {P : ObjectProperty C} (hP : E.IsExtensionClosed P) :
    (ExtriangulatedStructure.ofExactStructure E).IsExtensionClosed P :=
  (isExtensionClosed_exact_iff_extriangulated E P).mp hP

/-- Transfer from extriangulated extension closure to Quillen extension closure. -/
theorem exactIsExtensionClosed_of_extriangulated
    {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    (hP : (ExtriangulatedStructure.ofExactStructure E).IsExtensionClosed P) :
    E.IsExtensionClosed P :=
  (isExtensionClosed_exact_iff_extriangulated E P).mpr hP

/-- Conflations of `ofExactStructure (E.fullSubcategory P hP)` coincide identically with conflations
of `(ofExactStructure E).restrictToExtensionClosedOfBiproducts P`, with ambient `E`-conflations,
and with ambient `(ofExactStructure E)`-conflations. -/
theorem ofExactStructure_fullSubcategory_isConflation_iff_restrict
    (E : TauCeti.ExactStructure C) (P : ObjectProperty C)
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    (S : ShortComplex P.FullSubcategory) :
    have : (ExtriangulatedStructure.ofExactStructure E).IsExtensionClosed P :=
      extriangulatedIsExtensionClosed_of_exact hP
    (ExtriangulatedStructure.ofExactStructure (E.fullSubcategory P hP)).IsConflation S.f S.g ↔
      ((ExtriangulatedStructure.ofExactStructure E).restrictToExtensionClosedOfBiproducts
        P).IsConflation S.f S.g := by
  dsimp only
  let _ : (ExtriangulatedStructure.ofExactStructure E).IsExtensionClosed P :=
    extriangulatedIsExtensionClosed_of_exact hP
  rw [extriangulatedIsConflation_iff_conflation,
    TauCeti.ExactStructure.fullSubcategory_conflation_iff,
    ExtriangulatedStructure.restrictToExtensionClosedOfBiproducts_isConflation_iff,
    ← extriangulatedIsConflation_iff_conflation]
  rfl

/-- Explicit-morphism characterization of restricted conflations in `P.FullSubcategory`. -/
theorem ofExactStructure_fullSubcategory_isConflation_mk_iff
    (E : TauCeti.ExactStructure C) (P : ObjectProperty C)
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    {A B D : P.FullSubcategory} (f : A ⟶ B) (g : B ⟶ D) :
    (ExtriangulatedStructure.ofExactStructure (E.fullSubcategory P hP)).IsConflation f g ↔
      (ExtriangulatedStructure.ofExactStructure E).IsConflation f.hom g.hom := by
  rw [extriangulatedIsConflation_mk_iff,
    ExtriangulatedStructure.ofExactStructure_isConflation_iff]
  constructor
  · rintro ⟨h, hc⟩
    exact ⟨congrArg InducedCategory.Hom.hom h,
      (TauCeti.ExactStructure.fullSubcategory_conflation_iff hP _).mp hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨P.hom_ext h, (TauCeti.ExactStructure.fullSubcategory_conflation_iff hP _).mpr hc⟩

/-- Compatibility between `ofExactStructure (E.fullSubcategory P hP)` and
`(ofExactStructure E).restrictToExtensionClosed P` on conflations. -/
theorem ofExactStructure_fullSubcategory_isConflation_iff_restrictToExtensionClosed
    (E : TauCeti.ExactStructure C) (P : ObjectProperty C)
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    {A B D : P.FullSubcategory} (f : A ⟶ B) (g : B ⟶ D) :
    have : (ExtriangulatedStructure.ofExactStructure E).IsExtensionClosed P :=
      extriangulatedIsExtensionClosed_of_exact hP
    (ExtriangulatedStructure.ofExactStructure (E.fullSubcategory P hP)).IsConflation f g ↔
      @ExtriangulatedStructure.IsConflation P.FullSubcategory _ _ _
        ((ExtriangulatedStructure.ofExactStructure E).hasBinaryBiproducts_fullSubcategory P)
        ((ExtriangulatedStructure.ofExactStructure E).restrictToExtensionClosed P) A B D f g := by
  dsimp only
  let _ : (ExtriangulatedStructure.ofExactStructure E).IsExtensionClosed P :=
    extriangulatedIsExtensionClosed_of_exact hP
  rw [ofExactStructure_fullSubcategory_isConflation_mk_iff E P hP,
    ExtriangulatedStructure.restrictToExtensionClosed_isConflation_iff]

/-- Inflations of `ofExactStructure (E.fullSubcategory P hP)` coincide identically with inflations
of `(ofExactStructure E).restrictToExtensionClosedOfBiproducts P`. -/
theorem ofExactStructure_fullSubcategory_isInflation_iff_restrict
    (E : TauCeti.ExactStructure C) (P : ObjectProperty C)
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    {A B : P.FullSubcategory} (f : A ⟶ B) :
    have : (ExtriangulatedStructure.ofExactStructure E).IsExtensionClosed P :=
      extriangulatedIsExtensionClosed_of_exact hP
    (ExtriangulatedStructure.ofExactStructure (E.fullSubcategory P hP)).IsInflation f ↔
      ((ExtriangulatedStructure.ofExactStructure E).restrictToExtensionClosedOfBiproducts
        P).IsInflation f := by
  dsimp only
  let _ : (ExtriangulatedStructure.ofExactStructure E).IsExtensionClosed P :=
    extriangulatedIsExtensionClosed_of_exact hP
  simp only [ExtriangulatedStructure.isInflation_iff]
  refine exists_congr fun D ↦ exists_congr fun g ↦ ?_
  rw [ofExactStructure_fullSubcategory_isConflation_mk_iff E P hP,
    ExtriangulatedStructure.restrictToExtensionClosedOfBiproducts_isConflation_iff]

/-- Compatibility between `ofExactStructure (E.fullSubcategory P hP)` and
`(ofExactStructure E).restrictToExtensionClosed P` on inflations. -/
theorem ofExactStructure_fullSubcategory_isInflation_iff_restrictToExtensionClosed
    (E : TauCeti.ExactStructure C) (P : ObjectProperty C)
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    {A B : P.FullSubcategory} (f : A ⟶ B) :
    have : (ExtriangulatedStructure.ofExactStructure E).IsExtensionClosed P :=
      extriangulatedIsExtensionClosed_of_exact hP
    (ExtriangulatedStructure.ofExactStructure (E.fullSubcategory P hP)).IsInflation f ↔
      @ExtriangulatedStructure.IsInflation P.FullSubcategory _ _ _
        ((ExtriangulatedStructure.ofExactStructure E).hasBinaryBiproducts_fullSubcategory P)
        ((ExtriangulatedStructure.ofExactStructure E).restrictToExtensionClosed P) A B f := by
  dsimp only
  let _ : (ExtriangulatedStructure.ofExactStructure E).IsExtensionClosed P :=
    extriangulatedIsExtensionClosed_of_exact hP
  rw [ExtriangulatedStructure.restrictToExtensionClosed_isInflation_iff,
    ExtriangulatedStructure.ofExactStructure_isInflation_iff]
  change (E.fullSubcategory P hP).toConflationClass.IsInflation f ↔ _
  rw [TauCeti.ConflationClass.isInflation_iff]
  constructor
  · rintro ⟨D, p, hcomp, hp⟩
    refine ⟨D.obj, D.property, p.hom, ?_⟩
    exact (extriangulatedIsConflation_mk_iff E f.hom p.hom).mpr
      ⟨congrArg InducedCategory.Hom.hom hcomp,
        (TauCeti.ExactStructure.fullSubcategory_conflation_iff hP _).mp hp⟩
  · rintro ⟨D, hD, p, hp⟩
    obtain ⟨hcomp, hc⟩ := (extriangulatedIsConflation_mk_iff E f.hom p).mp hp
    exact ⟨⟨D, hD⟩, ObjectProperty.homMk p, P.hom_ext hcomp,
      (TauCeti.ExactStructure.fullSubcategory_conflation_iff hP _).mpr hc⟩

/-- Deflations of `ofExactStructure (E.fullSubcategory P hP)` coincide identically with deflations
of `(ofExactStructure E).restrictToExtensionClosedOfBiproducts P`. -/
theorem ofExactStructure_fullSubcategory_isDeflation_iff_restrict
    (E : TauCeti.ExactStructure C) (P : ObjectProperty C)
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    {B D : P.FullSubcategory} (g : B ⟶ D) :
    have : (ExtriangulatedStructure.ofExactStructure E).IsExtensionClosed P :=
      extriangulatedIsExtensionClosed_of_exact hP
    (ExtriangulatedStructure.ofExactStructure (E.fullSubcategory P hP)).IsDeflation g ↔
      ((ExtriangulatedStructure.ofExactStructure E).restrictToExtensionClosedOfBiproducts
        P).IsDeflation g := by
  dsimp only
  let _ : (ExtriangulatedStructure.ofExactStructure E).IsExtensionClosed P :=
    extriangulatedIsExtensionClosed_of_exact hP
  simp only [ExtriangulatedStructure.isDeflation_iff]
  refine exists_congr fun A ↦ exists_congr fun f ↦ ?_
  rw [ofExactStructure_fullSubcategory_isConflation_mk_iff E P hP,
    ExtriangulatedStructure.restrictToExtensionClosedOfBiproducts_isConflation_iff]

/-- Compatibility between `ofExactStructure (E.fullSubcategory P hP)` and
`(ofExactStructure E).restrictToExtensionClosed P` on deflations. -/
theorem ofExactStructure_fullSubcategory_isDeflation_iff_restrictToExtensionClosed
    (E : TauCeti.ExactStructure C) (P : ObjectProperty C)
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    {B D : P.FullSubcategory} (g : B ⟶ D) :
    have : (ExtriangulatedStructure.ofExactStructure E).IsExtensionClosed P :=
      extriangulatedIsExtensionClosed_of_exact hP
    (ExtriangulatedStructure.ofExactStructure (E.fullSubcategory P hP)).IsDeflation g ↔
      @ExtriangulatedStructure.IsDeflation P.FullSubcategory _ _ _
        ((ExtriangulatedStructure.ofExactStructure E).hasBinaryBiproducts_fullSubcategory P)
        ((ExtriangulatedStructure.ofExactStructure E).restrictToExtensionClosed P) B D g := by
  dsimp only
  let _ : (ExtriangulatedStructure.ofExactStructure E).IsExtensionClosed P :=
    extriangulatedIsExtensionClosed_of_exact hP
  rw [ExtriangulatedStructure.restrictToExtensionClosed_isDeflation_iff,
    ExtriangulatedStructure.ofExactStructure_isDeflation_iff]
  change (E.fullSubcategory P hP).toConflationClass.IsDeflation g ↔ _
  rw [TauCeti.ConflationClass.isDeflation_iff]
  constructor
  · rintro ⟨A, i, hcomp, hi⟩
    refine ⟨A.obj, A.property, i.hom, ?_⟩
    exact (extriangulatedIsConflation_mk_iff E i.hom g.hom).mpr
      ⟨congrArg InducedCategory.Hom.hom hcomp,
        (TauCeti.ExactStructure.fullSubcategory_conflation_iff hP _).mp hi⟩
  · rintro ⟨A, hA, i, hi⟩
    obtain ⟨hcomp, hc⟩ := (extriangulatedIsConflation_mk_iff E i g.hom).mp hi
    exact ⟨⟨A, hA⟩, ObjectProperty.homMk i, P.hom_ext hcomp,
      (TauCeti.ExactStructure.fullSubcategory_conflation_iff hP _).mpr hc⟩

/-- The top property `⊤` is extension-closed in every Quillen exact structure. -/
theorem isExtensionClosed_top (E : TauCeti.ExactStructure C) :
    E.IsExtensionClosed (⊤ : ObjectProperty C) :=
  exactIsExtensionClosed_of_extriangulated inferInstance

/-- The zero-object property `IsZero` is extension-closed in every Quillen exact structure. -/
theorem isExtensionClosed_isZero (E : TauCeti.ExactStructure C) :
    E.IsExtensionClosed (IsZero (C := C)) :=
  exactIsExtensionClosed_of_extriangulated inferInstance

/-- Binary intersections of Quillen extension-closed properties are extension-closed. -/
theorem isExtensionClosed_inf {E : TauCeti.ExactStructure C} {P Q : ObjectProperty C}
    (hP : E.IsExtensionClosed P) (hQ : E.IsExtensionClosed Q) :
    E.IsExtensionClosed (P ⊓ Q) := by
  let _ := extriangulatedIsExtensionClosed_of_exact hP
  let _ := extriangulatedIsExtensionClosed_of_exact hQ
  exact exactIsExtensionClosed_of_extriangulated inferInstance

/-- Inverse image of an extension-closed property along a conflation-exact functor is
extension-closed. -/
theorem isExtensionClosed_inverseImage_of_conflationExact
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {Q : ObjectProperty D} (hQ : E'.IsExtensionClosed Q) :
    E.IsExtensionClosed (Q.inverseImage F) where
  prop_X₂ {S} hS h₁ h₃ :=
    (Q.prop_inverseImage_iff F S.X₂).mpr
      (hQ.prop_X₂ (hF.map_conflation hS)
        ((Q.prop_inverseImage_iff F S.X₁).mp h₁)
        ((Q.prop_inverseImage_iff F S.X₃).mp h₃))

end ExtensionClosureBridge

/-! ### Section 2: Induced `ExactK0` Inclusion Homomorphism -/

section ExtensionClosedK0Hom

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Canonical exact `K₀` homomorphism induced by the inclusion of an extension-closed full
subcategory `P.FullSubcategory` into the ambient exact category `(C, E)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def extensionClosed_exactK0Hom
    {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    [EssentiallySmall.{w} C] [EssentiallySmall.{w'} P.FullSubcategory]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P) :
    TauCeti.ExactK0 (E.fullSubcategory P hP) →+ TauCeti.ExactK0 E :=
  exactK0MapOfConflationExact P.ι (E.isConflationExact_ι hP)

/-- Evaluation of `extensionClosed_exactK0Hom` on an object class. -/
@[simp]
theorem extensionClosed_exactK0Hom_of
    {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    [EssentiallySmall.{w} C] [EssentiallySmall.{w'} P.FullSubcategory]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    (X : P.FullSubcategory) :
    extensionClosed_exactK0Hom hP (TauCeti.ExactK0.of X) =
      (TauCeti.ExactK0.of X.obj : TauCeti.ExactK0 E) :=
  exactK0MapOfConflationExact_of P.ι (E.isConflationExact_ι hP) X

/-- Uniqueness of `extensionClosed_exactK0Hom` among additive maps sending `[X]` to `[X.obj]`. -/
theorem extensionClosed_exactK0Hom_unique
    {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    [EssentiallySmall.{w} C] [EssentiallySmall.{w'} P.FullSubcategory]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    (f : TauCeti.ExactK0 (E.fullSubcategory P hP) →+ TauCeti.ExactK0 E)
    (hf : ∀ X : P.FullSubcategory,
      f (TauCeti.ExactK0.of X) = (TauCeti.ExactK0.of X.obj : TauCeti.ExactK0 E)) :
    f = extensionClosed_exactK0Hom hP :=
  exactK0MapOfConflationExact_unique P.ι (E.isConflationExact_ι hP) f hf

/-- Naturality square relating `extensionClosed_exactK0Hom`, `splitK0ToExactK0Hom`, and
`TauCeti.SplitK0.map P.ι`. -/
theorem extensionClosed_exactK0Hom_comp_splitK0ToExactK0Hom
    {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    [EssentiallySmall.{w} C] [EssentiallySmall.{w'} P.FullSubcategory]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P) :
    (extensionClosed_exactK0Hom hP).comp (splitK0ToExactK0Hom (E.fullSubcategory P hP)) =
      (splitK0ToExactK0Hom E).comp (TauCeti.SplitK0.map P.ι) :=
  exactK0MapOfConflationExact_comp_splitK0ToExactK0Hom P.ι (E.isConflationExact_ι hP)

/-- Exact `K₀` homomorphism induced by an inclusion `P ≤ Q` of extension-closed subcategories. -/
@[expose] noncomputable def extensionClosedExactK0HomOfLE
    {E : TauCeti.ExactStructure C} {P Q : ObjectProperty C}
    [EssentiallySmall.{w} P.FullSubcategory] [EssentiallySmall.{w'} Q.FullSubcategory]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    [Q.ContainsZero] [Q.IsClosedUnderBinaryProducts] (hQ : E.IsExtensionClosed Q)
    (h : P ≤ Q) :
    TauCeti.ExactK0 (E.fullSubcategory P hP) →+ TauCeti.ExactK0 (E.fullSubcategory Q hQ) :=
  exactK0MapOfConflationExact (ObjectProperty.ιOfLE h) (E.isConflationExact_ιOfLE hP hQ h)

/-- Evaluation of `extensionClosedExactK0HomOfLE` on an object class. -/
@[simp]
theorem extensionClosedExactK0HomOfLE_of
    {E : TauCeti.ExactStructure C} {P Q : ObjectProperty C}
    [EssentiallySmall.{w} P.FullSubcategory] [EssentiallySmall.{w'} Q.FullSubcategory]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    [Q.ContainsZero] [Q.IsClosedUnderBinaryProducts] (hQ : E.IsExtensionClosed Q)
    (h : P ≤ Q) (X : P.FullSubcategory) :
    extensionClosedExactK0HomOfLE hP hQ h (TauCeti.ExactK0.of X) =
      (TauCeti.ExactK0.of ((ObjectProperty.ιOfLE h).obj X) :
        TauCeti.ExactK0 (E.fullSubcategory Q hQ)) :=
  exactK0MapOfConflationExact_of (ObjectProperty.ιOfLE h) (E.isConflationExact_ιOfLE hP hQ h) X

/-- Reflexivity of `extensionClosedExactK0HomOfLE`. -/
@[simp]
theorem extensionClosedExactK0HomOfLE_refl
    {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    [EssentiallySmall.{w} P.FullSubcategory]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P) :
    extensionClosedExactK0HomOfLE hP hP (le_refl P) =
      AddMonoidHom.id (TauCeti.ExactK0 (E.fullSubcategory P hP)) :=
  TauCeti.ExactK0.hom_ext fun X ↦ by
    rw [extensionClosedExactK0HomOfLE_of, AddMonoidHom.id_apply]
    rfl

/-- Composition of `extensionClosedExactK0HomOfLE` along `P ≤ Q ≤ R`. -/
theorem extensionClosed_exactK0Hom_comp_ofLE
    {E : TauCeti.ExactStructure C} {P Q R : ObjectProperty C}
    [EssentiallySmall.{w} P.FullSubcategory]
    [EssentiallySmall.{w'} Q.FullSubcategory]
    [EssentiallySmall.{w''} R.FullSubcategory]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    [Q.ContainsZero] [Q.IsClosedUnderBinaryProducts] (hQ : E.IsExtensionClosed Q)
    [R.ContainsZero] [R.IsClosedUnderBinaryProducts] (hR : E.IsExtensionClosed R)
    (hPQ : P ≤ Q) (hQR : Q ≤ R) :
    (extensionClosedExactK0HomOfLE hQ hR hQR).comp
        (extensionClosedExactK0HomOfLE hP hQ hPQ) =
      extensionClosedExactK0HomOfLE hP hR (hPQ.trans hQR) :=
  TauCeti.ExactK0.hom_ext fun X ↦ by
    rw [AddMonoidHom.comp_apply, extensionClosedExactK0HomOfLE_of,
      extensionClosedExactK0HomOfLE_of, extensionClosedExactK0HomOfLE_of]
    rfl

/-- Compatibility of `extensionClosedExactK0HomOfLE` with the ambient inclusion map. -/
theorem extensionClosed_exactK0Hom_comp_ofLE_ambient
    {E : TauCeti.ExactStructure C} {P Q : ObjectProperty C}
    [EssentiallySmall.{w} C]
    [EssentiallySmall.{w'} P.FullSubcategory]
    [EssentiallySmall.{w''} Q.FullSubcategory]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    [Q.ContainsZero] [Q.IsClosedUnderBinaryProducts] (hQ : E.IsExtensionClosed Q)
    (h : P ≤ Q) :
    (extensionClosed_exactK0Hom hQ).comp (extensionClosedExactK0HomOfLE hP hQ h) =
      extensionClosed_exactK0Hom hP :=
  TauCeti.ExactK0.hom_ext fun X ↦ by
    rw [AddMonoidHom.comp_apply, extensionClosedExactK0HomOfLE_of,
      extensionClosed_exactK0Hom_of, extensionClosed_exactK0Hom_of]
    rfl

/-- Naturality square for `extensionClosed_exactK0Hom` with respect to a conflation-exact functor
`F : C ⥤ D` satisfying `P ≤ Q.inverseImage F`. -/
theorem extensionClosed_exactK0Hom_naturality_conflationExact
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {P : ObjectProperty C} {Q : ObjectProperty D}
    [EssentiallySmall.{w} C] [EssentiallySmall.{w'} D]
    [EssentiallySmall.{w} P.FullSubcategory] [EssentiallySmall.{w'} Q.FullSubcategory]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    [Q.ContainsZero] [Q.IsClosedUnderBinaryProducts] (hQ : E'.IsExtensionClosed Q)
    (F : C ⥤ D) [F.Additive] (hF : E.IsConflationExact E' F) (hPQ : P ≤ Q.inverseImage F) :
    (exactK0MapOfConflationExact F hF).comp (extensionClosed_exactK0Hom hP) =
      (extensionClosed_exactK0Hom hQ).comp
        (let _ : (Q.lift (P.ι ⋙ F) fun X ↦ hPQ _ X.property).Additive :=
          ⟨fun {_ _ f g} ↦ Q.hom_ext (F.map_add (f := f.hom) (g := g.hom))⟩
        exactK0MapOfConflationExact (Q.lift (P.ι ⋙ F) fun X ↦ hPQ _ X.property)
          (E.isConflationExact_lift hP hQ F hF fun X ↦ hPQ _ X.property)) := by
  let _ : (Q.lift (P.ι ⋙ F) fun X ↦ hPQ _ X.property).Additive :=
    ⟨fun {_ _ f g} ↦ Q.hom_ext (F.map_add (f := f.hom) (g := g.hom))⟩
  exact TauCeti.ExactK0.hom_ext fun X ↦ by
    simp only [AddMonoidHom.comp_apply, extensionClosed_exactK0Hom_of,
      exactK0MapOfConflationExact_of]
    rfl

/-- When `P.ι` is essentially surjective, `extensionClosed_exactK0Hom hP` is surjective. -/
theorem extensionClosed_exactK0Hom_surjective_of_essSurj
    {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    [EssentiallySmall.{w} C] [EssentiallySmall.{w'} P.FullSubcategory]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    [P.ι.EssSurj] :
    Function.Surjective (extensionClosed_exactK0Hom hP) :=
  exactK0MapOfConflationExact_surjective P.ι (E.isConflationExact_ι hP)

/-- Equivalence of exact `K₀` for the top extension-closed subcategory `⊤`. -/
noncomputable def extensionClosedExactK0EquivTop
    (E : TauCeti.ExactStructure C) [EssentiallySmall.{w} C]
    [EssentiallySmall.{w'} (⊤ : ObjectProperty C).FullSubcategory] :
    TauCeti.ExactK0 (E.fullSubcategory (⊤ : ObjectProperty C) (isExtensionClosed_top E)) ≃+
      TauCeti.ExactK0 E :=
  let _ : (ObjectProperty.topEquivalence (C := C)).functor.Additive := ⟨fun {X Y f g} ↦ rfl⟩
  let _ : (ObjectProperty.topEquivalence (C := C)).inverse.Additive := ⟨fun {X Y f g} ↦ rfl⟩
  exactK0EquivOfConflationExact (ObjectProperty.topEquivalence (C := C))
    (E.isConflationExact_ι (isExtensionClosed_top E))
    { map_conflation := fun {S} hS ↦ by
        rw [TauCeti.ExactStructure.fullSubcategory_conflation_iff]
        exact hS }

/-- Forward action of `extensionClosedExactK0EquivTop` coincides with
`extensionClosed_exactK0Hom`. -/
@[simp]
theorem extensionClosedExactK0EquivTop_apply
    (E : TauCeti.ExactStructure C) [EssentiallySmall.{w} C]
    [EssentiallySmall.{w'} (⊤ : ObjectProperty C).FullSubcategory]
    (x : TauCeti.ExactK0 (E.fullSubcategory (⊤ : ObjectProperty C) (isExtensionClosed_top E))) :
    extensionClosedExactK0EquivTop E x =
      extensionClosed_exactK0Hom (isExtensionClosed_top E) x := by
  induction x using TauCeti.ExactK0.induction_on with
  | zero => simp
  | of X =>
      rw [extensionClosedExactK0EquivTop]
      erw [exactK0EquivOfConflationExact_of]
      rw [extensionClosed_exactK0Hom_of]
      rfl
  | add a b ha hb => simp only [map_add, ha, hb]
  | neg a ha => simp only [map_neg, ha]

/-- Pullback of any conflation-additive invariant `χ` along `extensionClosed_exactK0Hom`. -/
theorem eulerCharLift_comp_extensionClosed_exactK0Hom
    {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    [EssentiallySmall.{w} C] [EssentiallySmall.{w'} P.FullSubcategory]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    {G : Type*} [AddCommGroup G] (χ : C → G)
    (hχ : ∀ S : ShortComplex C, E.Conflation S → χ S.X₂ = χ S.X₁ + χ S.X₃) :
    (eulerCharLift E χ hχ).comp (extensionClosed_exactK0Hom hP) =
      eulerCharLift (E.fullSubcategory P hP) (fun X ↦ χ X.obj)
        (fun S hS ↦ hχ (S.map P.ι)
          ((TauCeti.ExactStructure.fullSubcategory_conflation_iff hP S).mp hS)) :=
  eulerCharLift_comp_exactK0MapOfConflationExact P.ι (E.isConflationExact_ι hP) χ hχ

end ExtensionClosedK0Hom

/-! ### Section 3: Conflation Filtrations and Jordan--Hölder Filtration Class Invariance -/

section ConflationFiltrationSection

/-- A finite filtration of `X : C` in an exact structure `E` of length `n` consists of steps
`step 0 ↪ step 1 ↪ ⋯ ↪ step n ≅ X` whose successive subquotients `step (i + 1) ↠ graded i`
form `E`-conflations, starting at a zero object `step 0`. -/
structure ConflationFiltration {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] (E : TauCeti.ExactStructure C) (X : C) (n : ℕ) where
  /-- Filtration objects `F_0, ..., F_n`. -/
  step : Fin (n + 1) → C
  /-- Successive graded quotients `G_0, ..., G_{n-1}`. -/
  graded : Fin n → C
  /-- Monomorphisms `F_i ⟶ F_{i+1}`. -/
  incl : ∀ i : Fin n, step i.castSucc ⟶ step i.succ
  /-- Epimorphisms `F_{i+1} ⟶ G_i`. -/
  proj : ∀ i : Fin n, step i.succ ⟶ graded i
  /-- Chain condition `incl i ≫ proj i = 0`. -/
  zero_comp : ∀ i : Fin n, incl i ≫ proj i = 0
  /-- Each step `F_i ↪ F_{i+1} ↠ G_i` is an `E`-conflation. -/
  conflation : ∀ i : Fin n, E.Conflation (ShortComplex.mk (incl i) (proj i) (zero_comp i))
  /-- The bottom object `F_0` is zero. -/
  isZero_bot : IsZero (step 0)
  /-- The top object `F_n` is isomorphic to `X`. -/
  topIso : step (Fin.last n) ≅ X

namespace ConflationFiltration

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Length-0 filtration on any zero object `X`. -/
@[expose] def ofIsZero (E : TauCeti.ExactStructure C) {X : C} (hX : IsZero X) :
    ConflationFiltration E X 0 where
  step _ := X
  graded := finZeroElim
  incl i := Fin.elim0 i
  proj i := Fin.elim0 i
  zero_comp i := Fin.elim0 i
  conflation i := Fin.elim0 i
  isZero_bot := hX
  topIso := Iso.refl X

/-- Length-1 filtration on an arbitrary object `X` with single graded piece `X`. -/
@[expose] noncomputable def ofObj (E : TauCeti.ExactStructure C) (X : C) :
    ConflationFiltration E X 1 where
  step i := if i = 0 then 0 else X
  graded _ := X
  incl _ := 0
  proj i := eqToHom (by
    fin_cases i
    simp)
  zero_comp _ := CategoryTheory.Limits.zero_comp
  conflation i := by
    fin_cases i
    exact E.conflation_of_iso (ShortComplex.isoMk
      (eqToIso (by simp))
      (eqToIso (by simp))
      (Iso.refl X) (by simp) (by simp)) (E.conflation_zero_id X)
  isZero_bot := isZero_zero C
  topIso := eqToIso (by simp)

@[simp]
theorem ofObj_graded (E : TauCeti.ExactStructure C) (X : C) (i : Fin 1) :
    (ofObj E X).graded i = X :=
  rfl

/-- Transport a filtration along an isomorphism `X ≅ Y`. -/
@[expose] def ofIso {E : TauCeti.ExactStructure C} {X Y : C} {n : ℕ}
    (F : ConflationFiltration E X n) (e : X ≅ Y) : ConflationFiltration E Y n where
  step := F.step
  graded := F.graded
  incl := F.incl
  proj := F.proj
  zero_comp := F.zero_comp
  conflation := F.conflation
  isZero_bot := F.isZero_bot
  topIso := F.topIso.trans e

@[simp]
theorem ofIso_graded {E : TauCeti.ExactStructure C} {X Y : C} {n : ℕ}
    (F : ConflationFiltration E X n) (e : X ≅ Y) (i : Fin n) :
    (F.ofIso e).graded i = F.graded i :=
  rfl

omit [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] in
private lemma snoc_castSucc {n : ℕ} (f : Fin n → C) (x : C) (i : Fin n) :
    Fin.snoc (α := fun _ ↦ C) f x i.castSucc = f i :=
  Fin.snoc_castSucc (α := fun _ ↦ C) x f i

omit [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] in
private lemma snoc_last {n : ℕ} (f : Fin n → C) (x : C) :
    Fin.snoc (α := fun _ ↦ C) f x (Fin.last n) = x :=
  Fin.snoc_last (α := fun _ ↦ C) x f

omit [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] in
private lemma snoc_succ_castSucc {n : ℕ} (step : Fin (n + 1) → C) (B : C) (i : Fin n) :
    Fin.snoc (α := fun _ ↦ C) step B i.succ.castSucc = step i.succ := by
  change Fin.snoc (α := fun _ ↦ C) step B i.castSucc.succ = step i.succ
  rw [show i.castSucc.succ = i.succ.castSucc from rfl, snoc_castSucc]

private def snocIncl {E : TauCeti.ExactStructure C} {A B : C} {n : ℕ}
    (F : ConflationFiltration E A n) (f : A ⟶ B) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ C) F.step B i.castSucc ⟶
      Fin.snoc (α := fun _ ↦ C) F.step B i.succ :=
  Fin.lastCases
    (eqToHom (snoc_castSucc F.step B (Fin.last n)) ≫ F.topIso.hom ≫ f ≫
      eqToHom (snoc_last F.step B).symm)
    (fun j ↦ eqToHom (snoc_castSucc F.step B j.castSucc) ≫ F.incl j ≫
      eqToHom (snoc_succ_castSucc F.step B j).symm)
    i

private def snocProj {E : TauCeti.ExactStructure C} {A B G : C} {n : ℕ}
    (F : ConflationFiltration E A n) (g : B ⟶ G) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ C) F.step B i.succ ⟶
      Fin.snoc (α := fun _ ↦ C) F.graded G i :=
  Fin.lastCases
    (eqToHom (snoc_last F.step B) ≫ g ≫ eqToHom (snoc_last F.graded G).symm)
    (fun j ↦ eqToHom (snoc_succ_castSucc F.step B j) ≫ F.proj j ≫
      eqToHom (snoc_castSucc F.graded G j).symm)
    i

private lemma snoc_zero_comp {E : TauCeti.ExactStructure C} {A B G : C} {n : ℕ}
    (F : ConflationFiltration E A n) {f : A ⟶ B} {g : B ⟶ G} (hfg : f ≫ g = 0)
    (i : Fin (n + 1)) : snocIncl F f i ≫ snocProj F g i = 0 := by
  induction i using Fin.lastCases with
  | last =>
      dsimp only [snocIncl, snocProj]
      rw [Fin.lastCases_last, Fin.lastCases_last]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        reassoc_of% hfg, Limits.zero_comp, Limits.comp_zero]
  | cast j =>
      dsimp only [snocIncl, snocProj]
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        reassoc_of% (F.zero_comp j), Limits.zero_comp, Limits.comp_zero]

private lemma snoc_conflation {E : TauCeti.ExactStructure C} {A B G : C} {n : ℕ}
    (F : ConflationFiltration E A n) {f : A ⟶ B} {g : B ⟶ G} (hfg : f ≫ g = 0)
    (hc : E.Conflation (ShortComplex.mk f g hfg)) (i : Fin (n + 1)) :
    E.Conflation (ShortComplex.mk (snocIncl F f i) (snocProj F g i) (snoc_zero_comp F hfg i)) := by
  induction i using Fin.lastCases with
  | last =>
      refine E.conflation_of_iso (ShortComplex.isoMk
        (F.topIso.symm ≪≫ eqToIso (snoc_castSucc F.step B (Fin.last n)).symm)
        (eqToIso (snoc_last F.step B).symm)
        (eqToIso (snoc_last F.graded G).symm) ?_ ?_) hc
      · dsimp only [snocIncl]
        rw [Fin.lastCases_last]
        simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp, Iso.inv_hom_id_assoc]
      · dsimp only [snocProj]
        rw [Fin.lastCases_last]
        simp
  | cast j =>
      refine E.conflation_of_iso (ShortComplex.isoMk
        (eqToIso (snoc_castSucc F.step B j.castSucc).symm)
        (eqToIso (snoc_succ_castSucc F.step B j).symm)
        (eqToIso (snoc_castSucc F.graded G j).symm) ?_ ?_) (F.conflation j)
      · dsimp only [snocIncl]
        rw [Fin.lastCases_castSucc]
        simp
      · dsimp only [snocProj]
        rw [Fin.lastCases_castSucc]
        simp

/-- Extend a length-`n` filtration of `A` by a conflation `A ↪ B ↠ G` to obtain a
length-`(n + 1)` filtration of `B`. -/
def snoc {E : TauCeti.ExactStructure C} {A B G : C} {n : ℕ}
    (F : ConflationFiltration E A n) {f : A ⟶ B} {g : B ⟶ G} {hfg : f ≫ g = 0}
    (hc : E.Conflation (ShortComplex.mk f g hfg)) : ConflationFiltration E B (n + 1) where
  step := Fin.snoc (α := fun _ ↦ C) F.step B
  graded := Fin.snoc (α := fun _ ↦ C) F.graded G
  incl := snocIncl F f
  proj := snocProj F g
  zero_comp := snoc_zero_comp F hfg
  conflation := snoc_conflation F hfg hc
  isZero_bot := by
    have hbot : Fin.snoc (α := fun _ ↦ C) F.step B 0 = F.step 0 := snoc_castSucc F.step B 0
    rw [hbot]
    exact F.isZero_bot
  topIso := eqToIso (snoc_last F.step B)

@[simp]
theorem snoc_graded_castSucc {E : TauCeti.ExactStructure C} {A B G : C} {n : ℕ}
    (F : ConflationFiltration E A n) {f : A ⟶ B} {g : B ⟶ G} {hfg : f ≫ g = 0}
    (hc : E.Conflation (ShortComplex.mk f g hfg)) (j : Fin n) :
    (F.snoc hc).graded j.castSucc = F.graded j :=
  snoc_castSucc F.graded G j

@[simp]
theorem snoc_graded_last {E : TauCeti.ExactStructure C} {A B G : C} {n : ℕ}
    (F : ConflationFiltration E A n) {f : A ⟶ B} {g : B ⟶ G} {hfg : f ≫ g = 0}
    (hc : E.Conflation (ShortComplex.mk f g hfg)) :
    (F.snoc hc).graded (Fin.last n) = G :=
  snoc_last F.graded G

/-- Image of a conflation filtration under a conflation-exact functor `H : C ⥤ D`. -/
@[expose] def map {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasZeroObject D] [HasBinaryBiproducts D]
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {X : C} {n : ℕ} (H : C ⥤ D) [H.Additive] (hH : E.IsConflationExact E' H)
    (F : ConflationFiltration E X n) : ConflationFiltration E' (H.obj X) n where
  step i := H.obj (F.step i)
  graded i := H.obj (F.graded i)
  incl i := H.map (F.incl i)
  proj i := H.map (F.proj i)
  zero_comp i := by rw [← H.map_comp, F.zero_comp i, H.map_zero]
  conflation i := hH.map_conflation (F.conflation i)
  isZero_bot := H.map_isZero F.isZero_bot
  topIso := H.mapIso F.topIso

@[simp]
theorem map_graded {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasZeroObject D] [HasBinaryBiproducts D]
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {X : C} {n : ℕ} (H : C ⥤ D) [H.Additive] (hH : E.IsConflationExact E' H)
    (F : ConflationFiltration E X n) (i : Fin n) :
    (F.map H hH).graded i = H.obj (F.graded i) :=
  rfl

/-- An extension-closed property holding for a zero object and all graded pieces of a conflation
filtration of `X` holds for `X` itself. -/
theorem prop_of_isExtensionClosed {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    [P.ContainsZero] (hP : E.IsExtensionClosed P) {X : C} {n : ℕ}
    (F : ConflationFiltration E X n) (hgraded : ∀ i : Fin n, P (F.graded i)) : P X := by
  let _ : P.IsClosedUnderIsomorphisms := hP.isClosedUnderIsomorphisms
  have hstep : ∀ k : Fin (n + 1), P (F.step k) := by
    intro k
    induction k using Fin.induction with
    | zero => exact P.prop_of_isZero F.isZero_bot
    | succ j ih => exact hP.prop_X₂ (F.conflation j) ih (hgraded j)
  exact P.prop_of_iso F.topIso (hstep (Fin.last n))

/-- Every step of a conflation filtration lies in `P` when `P` is extension-closed, contains zero,
and contains all graded pieces. -/
theorem prop_step_of_isExtensionClosed {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    [P.ContainsZero] (hP : E.IsExtensionClosed P) {X : C} {n : ℕ}
    (F : ConflationFiltration E X n) (hgraded : ∀ i : Fin n, P (F.graded i))
    (k : Fin (n + 1)) : P (F.step k) := by
  let _ : P.IsClosedUnderIsomorphisms := hP.isClosedUnderIsomorphisms
  induction k using Fin.induction with
  | zero => exact P.prop_of_isZero F.isZero_bot
  | succ j ih => exact hP.prop_X₂ (F.conflation j) ih (hgraded j)

/-- Lift a conflation filtration of `X` into an extension-closed full subcategory
`P.FullSubcategory` whenever all graded pieces satisfy `P`. -/
@[expose] def liftFullSubcategory {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    {X : C} {n : ℕ} (F : ConflationFiltration E X n) (hgraded : ∀ i : Fin n, P (F.graded i)) :
    ConflationFiltration (E.fullSubcategory P hP)
      ⟨X, F.prop_of_isExtensionClosed hP hgraded⟩ n where
  step k := ⟨F.step k, F.prop_step_of_isExtensionClosed hP hgraded k⟩
  graded i := ⟨F.graded i, hgraded i⟩
  incl i := ObjectProperty.homMk (F.incl i)
  proj i := ObjectProperty.homMk (F.proj i)
  zero_comp i := P.hom_ext (F.zero_comp i)
  conflation i := (TauCeti.ExactStructure.fullSubcategory_conflation_iff (E := E) (P := P) hP
    _).mpr (F.conflation i)
  isZero_bot := IsZero.of_full_of_faithful_of_isZero P.ι _ F.isZero_bot
  topIso := P.isoMk F.topIso

@[simp]
theorem liftFullSubcategory_graded {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    {X : C} {n : ℕ} (F : ConflationFiltration E X n) (hgraded : ∀ i : Fin n, P (F.graded i))
    (i : Fin n) :
    ((F.liftFullSubcategory hP hgraded).graded i).obj = F.graded i :=
  rfl

/-- Any conflation-additive invariant evaluates on `X` as the sum over the graded pieces of any
conflation filtration of `X`. -/
theorem additiveInvariant_eq_sum {E : TauCeti.ExactStructure C} {G : Type*} [AddCommGroup G]
    (a : TauCeti.ExactK0.AdditiveInvariant E G) {X : C} {n : ℕ}
    (F : ConflationFiltration E X n) :
    a.obj X = ∑ i : Fin n, a.obj (F.graded i) := by
  have hstep : ∀ k : ℕ, (hk : k ≤ n) →
      a.obj (F.step ⟨k, Nat.lt_succ_of_le hk⟩) =
        ∑ i : Fin k, a.obj (F.graded ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) := by
    intro k hk
    induction k with
    | zero =>
        rw [Fin.sum_univ_zero]
        exact a.obj_eq_zero_of_isZero F.isZero_bot
    | succ m ih =>
        have hm : m ≤ n := Nat.le_of_succ_le hk
        have hcon := a.map_conflation (F.conflation ⟨m, hk⟩)
        change a.obj (F.step (⟨m, hk⟩ : Fin n).succ) =
            a.obj (F.step (⟨m, hk⟩ : Fin n).castSucc) + a.obj (F.graded ⟨m, hk⟩) at hcon
        rw [Fin.sum_univ_castSucc]
        have hsum :
            (∑ i : Fin m, a.obj (F.graded ⟨i.castSucc.1, Nat.lt_of_lt_of_le i.castSucc.2 hk⟩)) =
              ∑ i : Fin m, a.obj (F.graded ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) := by
          rfl
        rw [hsum, ← ih hm]
        exact hcon
  rw [← a.map_iso F.topIso]
  exact hstep n (le_refl n)

/-- **Filtration decomposition in exact `K₀`**: the class `[X]` equals the sum of the classes of
the graded quotients of any conflation filtration of `X`. -/
theorem exactK0_of_eq_sum {E : TauCeti.ExactStructure C} [EssentiallySmall.{w} C]
    {X : C} {n : ℕ} (F : ConflationFiltration E X n) :
    (TauCeti.ExactK0.of X : TauCeti.ExactK0 E) =
      ∑ i : Fin n, (TauCeti.ExactK0.of (F.graded i) : TauCeti.ExactK0 E) :=
  F.additiveInvariant_eq_sum
    { obj := fun Y ↦ (TauCeti.ExactK0.of Y : TauCeti.ExactK0 E)
      map_conflation := fun {_} hS ↦ TauCeti.ExactK0.of_conflation hS }

/-- Compatibility of `extensionClosed_exactK0Hom` with the lifted filtration decomposition. -/
theorem extensionClosed_exactK0Hom_liftFullSubcategory
    {E : TauCeti.ExactStructure C} {P : ObjectProperty C}
    [EssentiallySmall.{w} C] [EssentiallySmall.{w'} P.FullSubcategory]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    {X : C} {n : ℕ} (F : ConflationFiltration E X n) (hgraded : ∀ i : Fin n, P (F.graded i)) :
    extensionClosed_exactK0Hom hP
        (TauCeti.ExactK0.of (⟨X, F.prop_of_isExtensionClosed hP hgraded⟩ : P.FullSubcategory)) =
      ∑ i : Fin n, (TauCeti.ExactK0.of (F.graded i) : TauCeti.ExactK0 E) := by
  rw [(F.liftFullSubcategory hP hgraded).exactK0_of_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [extensionClosed_exactK0Hom_of, liftFullSubcategory_graded]

end ConflationFiltration

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- **Jordan--Hölder filtration class invariance**: any two conflation filtrations of isomorphic
objects have equal sums of graded-piece classes in `TauCeti.ExactK0 E`. -/
theorem jordanHolder_filtration_exactK0_eq {E : TauCeti.ExactStructure C} [EssentiallySmall.{w} C]
    {X Y : C} {n m : ℕ} (e : X ≅ Y)
    (F₁ : ConflationFiltration E X n) (F₂ : ConflationFiltration E Y m) :
    ∑ i : Fin n, (TauCeti.ExactK0.of (F₁.graded i) : TauCeti.ExactK0 E) =
      ∑ j : Fin m, (TauCeti.ExactK0.of (F₂.graded j) : TauCeti.ExactK0 E) := by
  rw [← F₁.exactK0_of_eq_sum, ← F₂.exactK0_of_eq_sum, TauCeti.ExactK0.of_congr e]

/-- **Jordan--Hölder graded sum invariance on a fixed object**: any two conflation filtrations of
the same object `X` have equal graded-piece sums in `TauCeti.ExactK0 E` and under any
conflation-additive invariant. -/
theorem jordanHolder_filtration_graded_sum_eq {E : TauCeti.ExactStructure C}
    {G : Type*} [AddCommGroup G] (a : TauCeti.ExactK0.AdditiveInvariant E G)
    {X : C} {n m : ℕ} (F₁ : ConflationFiltration E X n) (F₂ : ConflationFiltration E X m) :
    ∑ i : Fin n, a.obj (F₁.graded i) = ∑ j : Fin m, a.obj (F₂.graded j) := by
  rw [← F₁.additiveInvariant_eq_sum a, ← F₂.additiveInvariant_eq_sum a]

/-- **Permutation-isomorphic filtration invariance**: if two objects admit conflation filtrations
whose graded pieces are isomorphic up to a bijection `e : Fin n ≃ Fin m`, then they represent
the same class in `TauCeti.ExactK0 E`. -/
theorem exactK0_of_eq_of_filtration_equiv {E : TauCeti.ExactStructure C} [EssentiallySmall.{w} C]
    {X Y : C} {n m : ℕ} (F₁ : ConflationFiltration E X n) (F₂ : ConflationFiltration E Y m)
    (e : Fin n ≃ Fin m) (hiso : ∀ i : Fin n, Nonempty (F₁.graded i ≅ F₂.graded (e i))) :
    (TauCeti.ExactK0.of X : TauCeti.ExactK0 E) = TauCeti.ExactK0.of Y := by
  rw [F₁.exactK0_of_eq_sum, F₂.exactK0_of_eq_sum]
  exact Fintype.sum_equiv e _ _ fun i ↦
    TauCeti.ExactK0.of_congr (Classical.choice (hiso i))

/-- **Bridge to Jordan--Hölder multiplicities**: for any finite-length module `M` over an Artinian
ring `R` and any conflation filtration of `M` in `finiteModulesExactStructure R`, the
Jordan--Hölder multiplicity of any simple (or arbitrary) `R`-module `S` in `M` is the sum of its
multiplicities in the graded pieces `F.graded i`. -/
theorem jordanHolderMultiplicity_eq_sum_of_conflationFiltration
    {R : Type u} [Ring R] [IsArtinianRing R]
    {M : FGModuleCat.{u} R} {n : ℕ}
    (F : ConflationFiltration (TauCeti.finiteModulesExactStructure R) M n)
    (S : Type w) [AddCommGroup S] [Module R S] :
    (TauCeti.jordanHolderMultiplicity R M S : ℤ) =
      ∑ i : Fin n, (TauCeti.jordanHolderMultiplicity R (F.graded i) S : ℤ) := by
  rw [← TauCeti.jordanHolderCoordinate_of (R := R) (S := S) M, F.exactK0_of_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.jordanHolderCoordinate_of]

/-- Variant of `jordanHolderMultiplicity_eq_sum_of_conflationFiltration` for
`ExactStructure.abelian` over a Noetherian Artinian ring `R`. -/
theorem jordanHolderMultiplicity_eq_sum_of_abelianConflationFiltration
    {R : Type u} [Ring R] [IsNoetherianRing R] [IsArtinianRing R]
    {M : FGModuleCat.{u} R} {n : ℕ}
    (F : ConflationFiltration (TauCeti.ExactStructure.abelian (FGModuleCat.{u} R)) M n)
    (S : Type w) [AddCommGroup S] [Module R S] :
    (TauCeti.jordanHolderMultiplicity R M S : ℤ) =
      ∑ i : Fin n, (TauCeti.jordanHolderMultiplicity R (F.graded i) S : ℤ) := by
  have heq : TauCeti.ExactStructure.abelian (FGModuleCat.{u} R) =
      TauCeti.finiteModulesExactStructure R :=
    (TauCeti.finiteModulesExactStructure_eq_abelian R).symm
  let F' : ConflationFiltration (TauCeti.finiteModulesExactStructure R) M n :=
    { step := F.step
      graded := F.graded
      incl := F.incl
      proj := F.proj
      zero_comp := F.zero_comp
      conflation := fun i ↦ heq ▸ F.conflation i
      isZero_bot := F.isZero_bot
      topIso := F.topIso }
  simpa only [F'] using jordanHolderMultiplicity_eq_sum_of_conflationFiltration F' S

end ConflationFiltrationSection

/-! ### Section 4: Finite-Module and Vector-Space Dimension `K₀` Isomorphism Witnesses -/

section VectorSpaceK0Witnesses

/-- Every short exact sequence of finite-dimensional vector spaces splits, giving the splitting
needed for exact `K₀` equivalences. -/
private theorem nonempty_splitting_fgModuleCat_abelian
    (k : Type u) [DivisionRing k] {S : ShortComplex (FGModuleCat.{v} k)}
    (hS : (TauCeti.ExactStructure.abelian (FGModuleCat.{v} k)).Conflation S) :
    Nonempty S.Splitting :=
  FGModuleCat.nonempty_splitting_of_shortExact k
    ((TauCeti.ExactStructure.abelian_conflation S).mp hS)

/-- Canonical dimension isomorphism
`ExactK0 (ExactStructure.abelian (FGModuleCat.{v} k)) ≃+ ℤ` over any field `k` with
`[Small.{v} k]`. -/
noncomputable def fgModuleCatAbelianExactK0EquivInt
    (k : Type u) [Field k] [Small.{v} k] :
    TauCeti.ExactK0 (TauCeti.ExactStructure.abelian (FGModuleCat.{v} k)) ≃+ ℤ :=
  (TauCeti.AbelianK0.toExactK0 (FGModuleCat.{v} k)).symm.trans (TauCeti.AbelianK0.finrankEquiv k)

/-- Evaluation of `fgModuleCatAbelianExactK0EquivInt` on a vector-space class. -/
@[simp]
theorem fgModuleCatAbelianExactK0EquivInt_of
    (k : Type u) [Field k] [Small.{v} k] (V : FGModuleCat.{v} k) :
    fgModuleCatAbelianExactK0EquivInt k (TauCeti.ExactK0.of V) = (Module.finrank k V : ℤ) := by
  rw [fgModuleCatAbelianExactK0EquivInt, AddEquiv.trans_apply,
    TauCeti.AbelianK0.toExactK0_symm_of, TauCeti.AbelianK0.finrankEquiv_of]

/-- Canonical dimension isomorphism `ExactK0 (ExactStructure.split (FGModuleCat.{v} k)) ≃+ ℤ`. -/
noncomputable def fgModuleCatSplitExactK0EquivInt
    (k : Type u) [Field k] [Small.{v} k] :
    TauCeti.ExactK0 (TauCeti.ExactStructure.split (FGModuleCat.{v} k)) ≃+ ℤ :=
  (splitExact_splitK0EquivExactK0 (FGModuleCat.{v} k)).symm.trans (TauCeti.SplitK0.finrankEquiv k)

/-- Evaluation of `fgModuleCatSplitExactK0EquivInt` on a vector-space class. -/
@[simp]
theorem fgModuleCatSplitExactK0EquivInt_of
    (k : Type u) [Field k] [Small.{v} k] (V : FGModuleCat.{v} k) :
    fgModuleCatSplitExactK0EquivInt k (TauCeti.ExactK0.of V) = (Module.finrank k V : ℤ) := by
  rw [fgModuleCatSplitExactK0EquivInt, AddEquiv.trans_apply,
    splitExact_splitK0EquivExactK0_symm_of, TauCeti.SplitK0.finrankEquiv_of]

/-- Commutativity of the comparison diagram: `fgModuleCatAbelianExactK0EquivInt` composed with
`splitK0ToExactK0Hom` equals `TauCeti.SplitK0.finrankEquiv k`. -/
theorem fgModuleCatAbelianExactK0EquivInt_comp_splitK0ToExactK0Hom
    (k : Type u) [Field k] [Small.{v} k] :
    (fgModuleCatAbelianExactK0EquivInt k).toAddMonoidHom.comp
        (splitK0ToExactK0Hom (TauCeti.ExactStructure.abelian (FGModuleCat.{v} k))) =
      (TauCeti.SplitK0.finrankEquiv k).toAddMonoidHom :=
  TauCeti.SplitK0.hom_ext fun V ↦ by
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.coe_toAddMonoidHom,
      splitK0ToExactK0Hom_of, fgModuleCatAbelianExactK0EquivInt_of,
      TauCeti.SplitK0.finrankEquiv_of]

/-- Canonical equivalence between the split `ExactK0` and the abelian `ExactK0` of
finite-dimensional `k`-vector spaces: every short exact sequence splits. -/
noncomputable def fgModuleCatSplitToAbelianExactK0Equiv
    (k : Type u) [Field k] :
    TauCeti.ExactK0 (TauCeti.ExactStructure.split (FGModuleCat.{v} k)) ≃+
      TauCeti.ExactK0 (TauCeti.ExactStructure.abelian (FGModuleCat.{v} k)) :=
  (TauCeti.ExactK0.fromSplitEquiv (fun {_} hS ↦
      (TauCeti.ExactStructure.split_conflation _).mp hS)).symm.trans
    (TauCeti.ExactK0.fromSplitEquiv (fun {_} hS ↦ nonempty_splitting_fgModuleCat_abelian k hS))

/-- Evaluation of `fgModuleCatSplitToAbelianExactK0Equiv` on an object class. -/
@[simp]
theorem fgModuleCatSplitToAbelianExactK0Equiv_of
    (k : Type u) [Field k] (V : FGModuleCat.{v} k) :
    fgModuleCatSplitToAbelianExactK0Equiv k (TauCeti.ExactK0.of V) = TauCeti.ExactK0.of V := by
  rw [fgModuleCatSplitToAbelianExactK0Equiv, AddEquiv.trans_apply,
    TauCeti.ExactK0.fromSplitEquiv_symm_of (C := FGModuleCat.{v} k)
      (E := TauCeti.ExactStructure.split (FGModuleCat.{v} k))
      (fun {_} hS ↦ (TauCeti.ExactStructure.split_conflation _).mp hS) V,
    TauCeti.ExactK0.fromSplitEquiv_apply (C := FGModuleCat.{v} k)
      (E := TauCeti.ExactStructure.abelian (FGModuleCat.{v} k))
      (fun {_} hS ↦ nonempty_splitting_fgModuleCat_abelian k hS) (TauCeti.SplitK0.of V),
    TauCeti.ExactK0.fromSplit_of]

/-- Inverse evaluation of `fgModuleCatSplitToAbelianExactK0Equiv` on an object class. -/
@[simp]
theorem fgModuleCatSplitToAbelianExactK0Equiv_symm_of
    (k : Type u) [Field k] (V : FGModuleCat.{v} k) :
    (fgModuleCatSplitToAbelianExactK0Equiv k).symm (TauCeti.ExactK0.of V) =
      TauCeti.ExactK0.of V := by
  apply (fgModuleCatSplitToAbelianExactK0Equiv k).injective
  simp

/-- The full subcategory property of even-dimensional finite-dimensional `k`-vector spaces. -/
@[expose] def evenDimProperty (k : Type u) [Field k] :
    ObjectProperty (FGModuleCat.{v} k) :=
  fun V ↦ Even (Module.finrank k V)

/-- Definitional characterization of `evenDimProperty`. -/
@[simp]
theorem evenDimProperty_iff (k : Type u) [Field k] (V : FGModuleCat.{v} k) :
    evenDimProperty.{v} k V ↔ Even (Module.finrank k V) :=
  Iff.rfl

/-- `evenDimProperty k` contains a zero object. -/
theorem evenDimProperty_containsZero (k : Type u) [Field k] :
    (evenDimProperty.{v} k).ContainsZero := by
  refine ⟨0, isZero_zero _, ?_⟩
  have hsub : Subsingleton ((0 : FGModuleCat.{v} k) : Type v) :=
    ModuleCat.subsingleton_of_isZero
      ((forget₂ (FGModuleCat.{v} k) (ModuleCat.{v} k)).map_isZero (isZero_zero _))
  rw [evenDimProperty_iff, Module.finrank_zero_of_subsingleton]
  exact Even.zero

/-- `evenDimProperty k` is closed under extensions in `ExactStructure.abelian (FGModuleCat k)`. -/
theorem evenDimProperty_isExtensionClosed (k : Type u) [Field k] :
    (TauCeti.ExactStructure.abelian (FGModuleCat.{v} k)).IsExtensionClosed
      (evenDimProperty.{v} k) where
  prop_X₂ {S} hS h₁ h₃ := by
    obtain ⟨sp⟩ := nonempty_splitting_fgModuleCat_abelian k hS
    have hfin : Module.finrank k S.X₂ = Module.finrank k S.X₁ + Module.finrank k S.X₃ := by
      rw [(FGModuleCat.isoToLinearEquiv sp.isoBinaryBiproduct).finrank_eq,
        FGModuleCat.finrank_biprod]
    rw [evenDimProperty_iff, hfin]
    exact h₁.add h₃

/-- `evenDimProperty k` is closed under isomorphisms. -/
theorem evenDimProperty_isClosedUnderIsomorphisms (k : Type u) [Field k] :
    (evenDimProperty.{v} k).IsClosedUnderIsomorphisms :=
  let _ : (evenDimProperty.{v} k).ContainsZero := evenDimProperty_containsZero k
  (evenDimProperty_isExtensionClosed k).isClosedUnderIsomorphisms

/-- `evenDimProperty k` is closed under binary products. -/
theorem evenDimProperty_isClosedUnderBinaryProducts (k : Type u) [Field k] :
    (evenDimProperty.{v} k).IsClosedUnderBinaryProducts :=
  let _ : (evenDimProperty.{v} k).IsClosedUnderIsomorphisms :=
    evenDimProperty_isClosedUnderIsomorphisms k
  (evenDimProperty_isExtensionClosed k).isClosedUnderBinaryProducts

/-- `evenDimProperty k` is essentially small in universe `u`. -/
theorem evenDimProperty_essentiallySmall (k : Type u) [Field k] :
    EssentiallySmall.{u} (evenDimProperty.{v} k).FullSubcategory := by
  let _ : ObjectProperty.EssentiallySmall.{u} (evenDimProperty.{v} k) :=
    ObjectProperty.essentiallySmall_of_ambient (evenDimProperty.{v} k)
  infer_instance

/-- Every element in the image of `extensionClosed_exactK0Hom` for `evenDimProperty k` has even
`finrank` integer coordinate under `fgModuleCatAbelianExactK0EquivInt`. -/
theorem even_finrank_of_mem_range_extensionClosed_evenDimProperty
    (k : Type u) [Field k] [Small.{v} k]
    {x : TauCeti.ExactK0 (TauCeti.ExactStructure.abelian (FGModuleCat.{v} k))}
    (hx : x ∈ (let _ : (evenDimProperty.{v} k).ContainsZero := evenDimProperty_containsZero k
      let _ : (evenDimProperty.{v} k).IsClosedUnderBinaryProducts :=
        evenDimProperty_isClosedUnderBinaryProducts k
      let _ : EssentiallySmall.{u} (evenDimProperty.{v} k).FullSubcategory :=
        evenDimProperty_essentiallySmall k
      extensionClosed_exactK0Hom (evenDimProperty_isExtensionClosed.{v} k)).range) :
    Even (fgModuleCatAbelianExactK0EquivInt k x) := by
  let _ : (evenDimProperty.{v} k).ContainsZero := evenDimProperty_containsZero k
  let _ : (evenDimProperty.{v} k).IsClosedUnderBinaryProducts :=
    evenDimProperty_isClosedUnderBinaryProducts k
  let _ : EssentiallySmall.{u} (evenDimProperty.{v} k).FullSubcategory :=
    evenDimProperty_essentiallySmall k
  obtain ⟨y, rfl⟩ := hx
  induction y using TauCeti.ExactK0.induction_on with
  | zero =>
      simp only [map_zero]
      exact Even.zero
  | of V =>
      rw [extensionClosed_exactK0Hom_of, fgModuleCatAbelianExactK0EquivInt_of]
      obtain ⟨m, hm⟩ := V.property
      refine ⟨(m : ℤ), ?_⟩
      omega
  | add a b ha hb =>
      simp only [map_add] at ha hb ⊢
      exact ha.add hb
  | neg a ha =>
      simp only [map_neg] at ha ⊢
      exact ha.neg

/-- **Concrete witness**: `evenDimProperty k` is a strictly intermediate extension-closed
subcategory of `FGModuleCat.{v} k` containing a nontrivial 2-dimensional space `k × k` and
excluding the 1-dimensional space `k`, and its induced `extensionClosed_exactK0Hom` is nontrivial
(mapping `[k × k]` to `2`) yet strictly non-surjective (missing `[k]`). -/
theorem exists_evenDimProperty_exactK0Hom_witness (k : Type u) [Field k] :
    have : (evenDimProperty.{u} k).ContainsZero := evenDimProperty_containsZero k
    have : (evenDimProperty.{u} k).IsClosedUnderBinaryProducts :=
      evenDimProperty_isClosedUnderBinaryProducts k
    have : EssentiallySmall.{u} (evenDimProperty.{u} k).FullSubcategory :=
      evenDimProperty_essentiallySmall k
    let V₂ : (evenDimProperty.{u} k).FullSubcategory :=
      ⟨FGModuleCat.of k (k × k), by
        rw [evenDimProperty_iff]
        change Even (Module.finrank k (k × k))
        rw [Module.finrank_prod, Module.finrank_self]
        exact Even.add_self 1⟩
    let V₁ : FGModuleCat.{u} k := FGModuleCat.of k k
    Nontrivial V₂.obj ∧ ¬ evenDimProperty.{u} k V₁ ∧
      fgModuleCatAbelianExactK0EquivInt k
        (extensionClosed_exactK0Hom (evenDimProperty_isExtensionClosed.{u} k)
          (TauCeti.ExactK0.of V₂)) = 2 ∧
      (TauCeti.ExactK0.of V₁ :
          TauCeti.ExactK0 (TauCeti.ExactStructure.abelian (FGModuleCat.{u} k))) ∉
        (extensionClosed_exactK0Hom (evenDimProperty_isExtensionClosed.{u} k)).range := by
  dsimp only
  let _ : (evenDimProperty.{u} k).ContainsZero := evenDimProperty_containsZero k
  let _ : (evenDimProperty.{u} k).IsClosedUnderBinaryProducts :=
    evenDimProperty_isClosedUnderBinaryProducts k
  let _ : EssentiallySmall.{u} (evenDimProperty.{u} k).FullSubcategory :=
    evenDimProperty_essentiallySmall k
  let V₂ : (evenDimProperty.{u} k).FullSubcategory :=
    ⟨FGModuleCat.of k (k × k), by
      rw [evenDimProperty_iff]
      change Even (Module.finrank k (k × k))
      rw [Module.finrank_prod, Module.finrank_self]
      exact Even.add_self 1⟩
  let V₁ : FGModuleCat.{u} k := FGModuleCat.of k k
  refine ⟨⟨⟨(1, 0), (0, 0), by simp⟩⟩, ?_, ?_, ?_⟩
  · rw [evenDimProperty_iff]
    change ¬ Even (Module.finrank k k)
    rw [Module.finrank_self]
    exact Nat.not_even_one
  · rw [extensionClosed_exactK0Hom_of, fgModuleCatAbelianExactK0EquivInt_of]
    change (Module.finrank k (k × k) : ℤ) = 2
    rw [Module.finrank_prod, Module.finrank_self]
    norm_num
  · intro hmem
    have hev := even_finrank_of_mem_range_extensionClosed_evenDimProperty k hmem
    rw [fgModuleCatAbelianExactK0EquivInt_of] at hev
    change Even (Module.finrank k k : ℤ) at hev
    rw [Module.finrank_self] at hev
    exact (by decide : ¬ Even (1 : ℤ)) hev

/-- **Concrete length-2 filtration witness in `FGModuleCat.{0} ℚ`**: the space `ℚ × ℚ` admits a
length-2 conflation filtration whose graded pieces are both `ℚ`, verifying
`ExactK0.of (ℚ × ℚ) = ExactK0.of ℚ + ExactK0.of ℚ` and `finrank = 2`. -/
theorem exists_ratProd_conflationFiltration_witness :
    let Q1 : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
    let Q2 : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (ℚ × ℚ)
    let E := TauCeti.ExactStructure.abelian (FGModuleCat.{0} ℚ)
    ∃ F : ConflationFiltration E Q2 2,
      (∀ i : Fin 2, F.graded i = Q1) ∧
      (TauCeti.ExactK0.of Q2 : TauCeti.ExactK0 E) =
        TauCeti.ExactK0.of Q1 + TauCeti.ExactK0.of Q1 ∧
      fgModuleCatAbelianExactK0EquivInt ℚ (TauCeti.ExactK0.of Q2 : TauCeti.ExactK0 E) = 2 := by
  let Q1 : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
  let Q2 : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (ℚ × ℚ)
  let E := TauCeti.ExactStructure.abelian (FGModuleCat.{0} ℚ)
  let F₁ : ConflationFiltration E Q1 1 := ConflationFiltration.ofObj E Q1
  let f : Q1 ⟶ Q2 := FGModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ)
  let g : Q2 ⟶ Q1 := FGModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ)
  have hfg : f ≫ g = 0 := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    change LinearMap.snd ℚ ℚ ℚ (LinearMap.inl ℚ ℚ ℚ x) = 0
    simp
  let S : ShortComplex (FGModuleCat.{0} ℚ) := ShortComplex.mk f g hfg
  let sp : S.Splitting :=
    { r := FGModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ)
      s := FGModuleCat.ofHom (LinearMap.inr ℚ ℚ ℚ)
      f_r := FGModuleCat.hom_ext (LinearMap.ext fun x ↦ by
        change LinearMap.fst ℚ ℚ ℚ (LinearMap.inl ℚ ℚ ℚ x) = x
        simp)
      s_g := FGModuleCat.hom_ext (LinearMap.ext fun x ↦ by
        change LinearMap.snd ℚ ℚ ℚ (LinearMap.inr ℚ ℚ ℚ x) = x
        simp)
      id := FGModuleCat.hom_ext (LinearMap.ext fun x ↦ by
        change (LinearMap.fst ℚ ℚ ℚ x, (0 : ℚ)) + ((0 : ℚ), LinearMap.snd ℚ ℚ ℚ x) = x
        ext <;> simp) }
  have hc : E.Conflation S := E.conflation_of_splitting sp
  let F₂ : ConflationFiltration E Q2 2 := F₁.snoc hc
  refine ⟨F₂, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change (F₁.snoc hc).graded (0 : Fin 1).castSucc = Q1
      rw [ConflationFiltration.snoc_graded_castSucc, ConflationFiltration.ofObj_graded]
    · change (F₁.snoc hc).graded (Fin.last 1) = Q1
      rw [ConflationFiltration.snoc_graded_last]
  · rw [F₂.exactK0_of_eq_sum, Fin.sum_univ_two]
    change TauCeti.ExactK0.of ((F₁.snoc hc).graded (0 : Fin 1).castSucc) +
        TauCeti.ExactK0.of ((F₁.snoc hc).graded (Fin.last 1)) =
      TauCeti.ExactK0.of Q1 + TauCeti.ExactK0.of Q1
    rw [ConflationFiltration.snoc_graded_castSucc, ConflationFiltration.ofObj_graded,
      ConflationFiltration.snoc_graded_last]
  · rw [fgModuleCatAbelianExactK0EquivInt_of]
    change (Module.finrank ℚ (ℚ × ℚ) : ℤ) = 2
    rw [Module.finrank_prod, Module.finrank_self]
    norm_num

end VectorSpaceK0Witnesses

end CategoryTheory.ConflationK0Interop
