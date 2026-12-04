/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.DG.PretriangulatedInvariance
public import PaperLib.AlgebraicGeometry.Noncommutative.CohomologicalProperness
public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.K3DerivedBridge
public import PaperLib.AlgebraicGeometry.K3Surface.Lattice
public import PaperLib.AlgebraicGeometry.DerivedSheaves.DerivedTensor.SheafTor
public import PaperLib.RingTheory.CyclicCohomology.CyclicHomology
public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Pretriangulated DG-Enhancements, Scheme Hochschild (Co)Homology, HKR & Mukai Pairing

This module develops pretriangulated differential graded enhancements of triangulated and bounded
coherent derived categories, categorical and scheme-level Hochschild cohomology and homology,
polyvector and Hodge HKR spaces with unconditional affine and scheme base cases and
non-smoothness sharpness, and the Calabi--Yau and Căldăraru--Mukai pairings on Hodge and
polyvector spaces.

## Main definitions

* `PaperLib.CategoryTheory.Triangulated.PretriangulatedDGEnhancement`: pretriangulated
  dg-enhancement of a triangulated category `T` over a commutative ring `R`, modeled via the
  Bondal--Kapranov one-sided twisted envelope
  `(TauCeti.DGTwistedObject.oneSided R Carrier).FullSubcategory ≌ T`.
* `PaperLib.CategoryTheory.Triangulated.HasPretriangulatedDGEnhancement` and
  `PaperLib.AlgebraicGeometry.SchemeHasCoherentDGEnhancement`: existence predicates for
  pretriangulated dg-enhancements of triangulated and bounded coherent derived categories.
* `PaperLib.CategoryTheory.Triangulated.CategoricalHochschildCohomology`: shifted endomorphism
  spaces `𝟭 T ⟶ shiftFunctor T n` of an `R`-linear category with `ℤ`-shift, equipped with the
  shifted Yoneda cup product `PaperLib.CategoryTheory.Triangulated.categoricalHochschildCup`.
* `PaperLib.AlgebraicGeometry.relativeSquare`, `PaperLib.AlgebraicGeometry.relativeDiagonal`,
  `PaperLib.AlgebraicGeometry.diagonalStructureSheaf`,
  `PaperLib.AlgebraicGeometry.schemeHochschildCohomology`, and
  `PaperLib.AlgebraicGeometry.schemeHochschildHomology`: diagonal `Ext` Hochschild cohomology
  `HH^n(X / K)` with Yoneda cup product `PaperLib.AlgebraicGeometry.schemeHochschildCup`, and
  derived-tensor hypercohomology Hochschild homology `HH_i(X / K)` on `X ×_{Spec K} X`.
* `PaperLib.AlgebraicGeometry.hkrPolyvectorSpace`, `PaperLib.AlgebraicGeometry.hkrHodgeSpace`,
  `PaperLib.AlgebraicGeometry.calabiYauPolyvectorHodgeEquiv`, and
  `PaperLib.AlgebraicGeometry.hodgeMukaiPairing`: polyvector and Hodge HKR summands, Calabi--Yau
  contraction identification, and the Căldăraru--Mukai signed Hodge pairing.

## Main results

* `PaperLib.CategoryTheory.Triangulated.hasPretriangulatedDGEnhancement_iff_of_equivalence` and
  `PaperLib.AlgebraicGeometry.schemeHasCoherentDGEnhancement_iff_of_areDerivedEquivOver`:
  invariance of pretriangulated dg-enhancements under triangulated and bounded coherent derived
  equivalences.
* `PaperLib.CategoryTheory.Triangulated.categoricalHochschildEquivOfEquivalence`: equivalence
  invariance of categorical Hochschild cohomology.
* `PaperLib.AlgebraicGeometry.hkr_affine_degree_one_and_spec_base`,
  `PaperLib.AlgebraicGeometry.exists_nontrivial_smoothSeparatedScheme`, and
  `PaperLib.AlgebraicGeometry.hkr_smoothness_sharpness_dualNumber`: unconditional `Spec K`,
  affine space `𝔸^d_K`, and affine degree-one base cases together with a `DualNumber K`
  non-smoothness sharpness counterexample under standard Lean axioms.
* `PaperLib.AlgebraicGeometry.calabiYauPolyvectorHodgeEquiv`,
  `PaperLib.AlgebraicGeometry.injective_hodgeMukaiPairing`, and
  `PaperLib.AlgebraicGeometry.surface_caldararuSign_eq_mukaiEulerPairing`: polyvector--Hodge
  Calabi--Yau contraction, nondegeneracy of the Căldăraru--Mukai Hodge pairing, and compatibility
  with `AlgebraicGeometry.mukaiEulerPairing`.

## References

* Bondal--Kapranov (1990/1991), *Enhanced triangulated categories*, Mat. Sb. 181, no. 5, 669--683
  (English transl. Math. USSR-Sb. 70, no. 1, 93--107).
* Lunts--Orlov (2010), *Uniqueness of enhancement for triangulated categories*, J. Amer. Math.
  Soc. 23, no. 3, 853--908.
* Swan (1996), *Hochschild cohomology of quasiprojective schemes*, J. Pure Appl. Algebra 110,
  no. 1, 57--80, Cor. 2.6 (quasiprojective case).
* Weibel (1996), *Cyclic homology for schemes*, Proc. Amer. Math. Soc. 124, no. 6, 1655--1662.
* Weibel (1997), *The Hodge filtration and cyclic homology*, K-Theory 12, no. 2, 145--164.
* Yekutieli (2002), *The continuous Hochschild cochain complex of a scheme*, Canad. J. Math. 54,
  no. 6, 1319--1337, Thm. 0.2.
* Kontsevich (2003), *Deformation quantization of Poisson manifolds*, Lett. Math. Phys. 66, no. 3,
  157--216, §8.4.
* Căldăraru (2005), *The Mukai pairing, II: the Hochschild--Kostant--Rosenberg isomorphism*,
  Adv. Math. 194, no. 1, 34--66, §4 (smooth projective complex case).
* Arinkin--Căldăraru (2012), *When is the self-intersection of a subvariety a fibration?*,
  Adv. Math. 231, no. 2, 815--842.
* Huybrechts (2006), *Fourier--Mukai Transforms in Algebraic Geometry*, Oxford Univ. Press, §6.1.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated AlgebraicGeometry
open scoped MonoidalCategory

/-! ### 1. Pretriangulated DG-Enhancements of Triangulated Categories -/

namespace PaperLib.CategoryTheory.Triangulated

section DGEnhancement

universe u' v w u

/-- A **pretriangulated differential graded enhancement** of a triangulated category `T` over a
commutative ring `R` consists of a differential graded category `Carrier` over `R` together with a
shift-commuting triangulated equivalence between the homotopy category
`(TauCeti.DGTwistedObject.oneSided R Carrier).FullSubcategory` of Bondal--Kapranov's one-sided
twisted envelope `pretr(Carrier)` and `T`. -/
structure PretriangulatedDGEnhancement (R : Type v) [CommRing R]
    (T : Type u) [Category.{w} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor T n).Additive] [Pretriangulated T] where
  /-- Underlying `R`-differential graded category object type. -/
  Carrier : Type u'
  /-- Differential graded category structure over `R` on `Carrier`. -/
  [dgCategory : TauCeti.DGCategory R Carrier]
  /-- Equivalence between `H⁰(pretr(Carrier))` and the target triangulated category `T`. -/
  equiv : (TauCeti.DGTwistedObject.oneSided R Carrier).FullSubcategory ≌ T
  /-- Shift compatibility of `equiv.functor`. -/
  [commShift : equiv.functor.CommShift ℤ]
  /-- Triangulatedness of `equiv.functor`. -/
  [isTriangulated : equiv.functor.IsTriangulated]

attribute [instance] PretriangulatedDGEnhancement.dgCategory
attribute [instance] PretriangulatedDGEnhancement.commShift
attribute [instance] PretriangulatedDGEnhancement.isTriangulated

/-- Canonical tautological pretriangulated dg-enhancement of the Bondal--Kapranov homotopy category
`(TauCeti.DGTwistedObject.oneSided R C).FullSubcategory` by `C` itself. -/
noncomputable def PretriangulatedDGEnhancement.self (R : Type v) [CommRing R]
    (C : Type u') [TauCeti.DGCategory R C] :
    PretriangulatedDGEnhancement.{u', v} R
      (TauCeti.DGTwistedObject.oneSided R C).FullSubcategory where
  Carrier := C
  equiv := CategoryTheory.Equivalence.refl
  commShift := Functor.CommShift.id _

/-- Simp lemma for the carrier of `PretriangulatedDGEnhancement.self`. -/
@[simp, grind =]
theorem PretriangulatedDGEnhancement.self_carrier (R : Type v) [CommRing R]
    (C : Type u') [TauCeti.DGCategory R C] :
    (PretriangulatedDGEnhancement.self R C).Carrier = C := by rfl

/-- Transport a pretriangulated dg-enhancement along a shift-commuting triangulated equivalence
`e : T₁ ≌ T₂`. -/
noncomputable def PretriangulatedDGEnhancement.ofEquivalence {R : Type v} [CommRing R]
    {T₁ : Type u} [Category.{w} T₁] [Preadditive T₁] [HasZeroObject T₁] [HasShift T₁ ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor T₁ n).Additive] [Pretriangulated T₁]
    {T₂ : Type*} [Category* T₂] [Preadditive T₂] [HasZeroObject T₂] [HasShift T₂ ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor T₂ n).Additive] [Pretriangulated T₂]
    (E : PretriangulatedDGEnhancement.{u', v, w, u} R T₁) (e : T₁ ≌ T₂)
    [e.functor.CommShift ℤ] [e.functor.IsTriangulated] :
    PretriangulatedDGEnhancement.{u', v} R T₂ where
  Carrier := E.Carrier
  equiv := E.equiv.trans e
  commShift :=
    show (E.equiv.functor ⋙ e.functor).CommShift ℤ from inferInstance
  isTriangulated :=
    show (E.equiv.functor ⋙ e.functor).IsTriangulated from inferInstance

/-- Carrier of `PretriangulatedDGEnhancement.ofEquivalence` equals the original carrier. -/
@[simp, grind =]
theorem PretriangulatedDGEnhancement.ofEquivalence_carrier {R : Type v} [CommRing R]
    {T₁ : Type u} [Category.{w} T₁] [Preadditive T₁] [HasZeroObject T₁] [HasShift T₁ ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor T₁ n).Additive] [Pretriangulated T₁]
    {T₂ : Type*} [Category* T₂] [Preadditive T₂] [HasZeroObject T₂] [HasShift T₂ ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor T₂ n).Additive] [Pretriangulated T₂]
    (E : PretriangulatedDGEnhancement.{u', v, w, u} R T₁) (e : T₁ ≌ T₂)
    [e.functor.CommShift ℤ] [e.functor.IsTriangulated] :
    (E.ofEquivalence e).Carrier = E.Carrier := by rfl

/-- Transport a pretriangulated dg-enhancement backward along a differential graded
quasi-equivalence `F : C₁ ⟶ C₂` using `F.isEquivalence_mapDGPretriangulated`. -/
noncomputable def PretriangulatedDGEnhancement.ofQuasiEquivalence {R : Type v} [CommRing R]
    {C₁ C₂ : Type u'} [TauCeti.DGCategory R C₁] [TauCeti.DGCategory R C₂]
    {T : Type u} [Category.{w} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor T n).Additive] [Pretriangulated T]
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ C₂)
    (hF : F.IsQuasiEquivalence)
    (e : (TauCeti.DGTwistedObject.oneSided R C₂).FullSubcategory ≌ T)
    [e.functor.CommShift ℤ] [e.functor.IsTriangulated] :
    PretriangulatedDGEnhancement.{u', v, w, u} R T :=
  let _ : F.mapDGPretriangulated.IsEquivalence := hF.isEquivalence_mapDGPretriangulated
  { Carrier := C₁
    equiv := F.mapDGPretriangulated.asEquivalence.trans e
    commShift :=
      show (F.mapDGPretriangulated ⋙ e.functor).CommShift ℤ from inferInstance
    isTriangulated :=
      show (F.mapDGPretriangulated ⋙ e.functor).IsTriangulated from inferInstance }

/-- Carrier of `PretriangulatedDGEnhancement.ofQuasiEquivalence`. -/
@[simp, grind =]
theorem PretriangulatedDGEnhancement.ofQuasiEquivalence_carrier {R : Type v} [CommRing R]
    {C₁ C₂ : Type u'} [TauCeti.DGCategory R C₁] [TauCeti.DGCategory R C₂]
    {T : Type u} [Category.{w} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor T n).Additive] [Pretriangulated T]
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ C₂)
    (hF : F.IsQuasiEquivalence)
    (e : (TauCeti.DGTwistedObject.oneSided R C₂).FullSubcategory ≌ T)
    [e.functor.CommShift ℤ] [e.functor.IsTriangulated] :
    (PretriangulatedDGEnhancement.ofQuasiEquivalence F hF e).Carrier = C₁ := by rfl

/-- Predicate expressing that a triangulated category `T` admits a pretriangulated dg-enhancement
over `R` in object universe `u'`. -/
@[expose] def HasPretriangulatedDGEnhancement (R : Type v) [CommRing R]
    (T : Type u) [Category.{w} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor T n).Additive] [Pretriangulated T] : Prop :=
  Nonempty (PretriangulatedDGEnhancement.{u', v, w, u} R T)

/-- Definitional unfolding of `HasPretriangulatedDGEnhancement`. -/
theorem hasPretriangulatedDGEnhancement_def (R : Type v) [CommRing R]
    (T : Type u) [Category.{w} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor T n).Additive] [Pretriangulated T] :
    HasPretriangulatedDGEnhancement.{u', v, w, u} R T =
      Nonempty (PretriangulatedDGEnhancement.{u', v, w, u} R T) := rfl

/-- Characterization of `HasPretriangulatedDGEnhancement` by nonemptiness. -/
@[grind =]
theorem hasPretriangulatedDGEnhancement_iff (R : Type v) [CommRing R]
    (T : Type u) [Category.{w} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor T n).Additive] [Pretriangulated T] :
    HasPretriangulatedDGEnhancement.{u', v, w, u} R T ↔
      Nonempty (PretriangulatedDGEnhancement.{u', v, w, u} R T) := Iff.rfl

/-- Every Bondal--Kapranov one-sided pretriangulated envelope homotopy category admits a
pretriangulated dg-enhancement. -/
theorem hasPretriangulatedDGEnhancement_oneSided (R : Type v) [CommRing R]
    (C : Type u') [TauCeti.DGCategory R C] :
    HasPretriangulatedDGEnhancement.{u', v} R
      (TauCeti.DGTwistedObject.oneSided R C).FullSubcategory :=
  ⟨PretriangulatedDGEnhancement.self R C⟩

/-- Invariance of `HasPretriangulatedDGEnhancement` under triangulated equivalences. -/
theorem hasPretriangulatedDGEnhancement_iff_of_equivalence {R : Type v} [CommRing R]
    {T₁ : Type u} [Category.{w} T₁] [Preadditive T₁] [HasZeroObject T₁] [HasShift T₁ ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor T₁ n).Additive] [Pretriangulated T₁]
    {T₂ : Type*} [Category* T₂] [Preadditive T₂] [HasZeroObject T₂] [HasShift T₂ ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor T₂ n).Additive] [Pretriangulated T₂]
    (e : T₁ ≌ T₂) [e.functor.CommShift ℤ] [e.functor.IsTriangulated] :
    HasPretriangulatedDGEnhancement.{u', v} R T₁ ↔
      HasPretriangulatedDGEnhancement.{u', v} R T₂ := by
  refine ⟨fun ⟨E⟩ ↦ ⟨E.ofEquivalence e⟩, fun ⟨E⟩ ↦ ?_⟩
  let _ : e.inverse.CommShift ℤ := e.commShiftInverse ℤ
  have _ : e.CommShift ℤ := e.commShift_of_functor ℤ
  have _ : e.IsTriangulated := Equivalence.IsTriangulated.mk' e inferInstance
  exact ⟨E.ofEquivalence e.symm⟩

/-- Concrete nontrivial witness: the Bondal--Kapranov pretriangulated envelope of the single-object
dg-category over a field `K` admits a pretriangulated dg-enhancement and contains a non-zero
object. -/
theorem exists_nontrivial_pretriangulatedDGEnhancement_field (K : Type v) [Field K] :
    let C := TauCeti.DGSingleObj (TauCeti.isDGAlgebra_trivialGrading_zero K K)
    HasPretriangulatedDGEnhancement.{0, v} K
      (TauCeti.DGTwistedObject.oneSided K C).FullSubcategory ∧
      ∃ X : (TauCeti.DGTwistedObject.oneSided K C).FullSubcategory, ¬ IsZero X := by
  intro C
  refine ⟨hasPretriangulatedDGEnhancement_oneSided K C, ?_⟩
  let starObj : C := TauCeti.DGSingleObj.star (TauCeti.isDGAlgebra_trivialGrading_zero K K)
  let embObj : TauCeti.DGTwistedObject K (TauCeti.DGAdditiveClosure (TauCeti.DGShiftClosure C)) :=
    (TauCeti.DGTwistedObject.embedding K).obj
      ((TauCeti.DGAdditiveClosure.embedding K).obj ((TauCeti.DGShiftClosure.ι K).obj starObj))
  have hOne : (TauCeti.DGTwistedObject.oneSided K C) (TauCeti.DGHomotopyCategory.of K embObj) := by
    rw [TauCeti.DGTwistedObject.oneSided_of_iff]
    exact TauCeti.DGTwistedObject.isOneSided_ofObj _
  refine ⟨⟨TauCeti.DGHomotopyCategory.of K embObj, hOne⟩, fun hZ ↦ ?_⟩
  have hZ' : IsZero (TauCeti.DGHomotopyCategory.of K embObj) :=
    (TauCeti.DGTwistedObject.oneSided K C).ι.map_isZero hZ
  have hF₁ := TauCeti.DGShiftClosure.isQuasiFullyFaithful_ι (R := K) (C := C)
  have hF₂ := TauCeti.DGAdditiveClosure.isQuasiFullyFaithful_embedding
    (R := K) (C := TauCeti.DGShiftClosure C)
  have hF₃ : (TauCeti.DGTwistedObject.embedding
      (C := TauCeti.DGAdditiveClosure (TauCeti.DGShiftClosure C)) K).IsQuasiFullyFaithful :=
    EnrichedFunctor.isQuasiFullyFaithful_of_isIso_map fun _ _ ↦ inferInstance
  have hZ1 : IsZero (TauCeti.DGHomotopyCategory.of K starObj) := by
    rw [IsZero.iff_id_eq_zero] at hZ' ⊢
    have h1 : (TauCeti.DGTwistedObject.embedding K).mapDGHomotopyCategory.map
        ((TauCeti.DGAdditiveClosure.embedding K).mapDGHomotopyCategory.map
          ((TauCeti.DGShiftClosure.ι K).mapDGHomotopyCategory.map
            (𝟙 (TauCeti.DGHomotopyCategory.of K starObj)))) = 0 := by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id]
      exact hZ'
    have h2 := hF₃.faithful_mapDGHomotopyCategory.map_injective
      (h1.trans ((TauCeti.DGTwistedObject.embedding K).mapDGHomotopyCategory.map_zero _ _).symm)
    have h3 := hF₂.faithful_mapDGHomotopyCategory.map_injective
      (h2.trans ((TauCeti.DGAdditiveClosure.embedding K).mapDGHomotopyCategory.map_zero _ _).symm)
    exact hF₁.faithful_mapDGHomotopyCategory.map_injective
      (h3.trans ((TauCeti.DGShiftClosure.ι K).mapDGHomotopyCategory.map_zero _ _).symm)
  have hsub : Subsingleton
      (TauCeti.DGHomotopyCategory.of K starObj ⟶ TauCeti.DGHomotopyCategory.of K starObj) :=
    ⟨fun a b ↦ hZ1.eq_of_src a b⟩
  obtain ⟨x, y, hxy⟩ := TauCeti.nontrivial_dgHomComplex_homology_zero_dgSingleObj_field K
  exact hxy (@Subsingleton.elim _ hsub x y)

end DGEnhancement

/-! ### 2. Categorical Shifted Endomorphisms & Categorical Hochschild Cohomology -/

section CategoricalHochschild

universe vR v u

/-- Degree-`n` **categorical Hochschild cohomology** `HH^n_cat(T) := Nat(𝟭 T, shiftFunctor T n)`
of a category `T` equipped with a `ℤ`-shift (carrying a canonical `R`-module structure whenever `T`
is preadditive and `R`-linear). For `n = 0`, this is canonically isomorphic to the categorical
center `End(𝟭 T)`. -/
abbrev CategoricalHochschildCohomology (T : Type u) [Category.{v} T] [HasShift T ℤ]
    (n : ℤ) : Type (max u v) :=
  𝟭 T ⟶ CategoryTheory.shiftFunctor T n

/-- Multiplicative identity in degree-`0` categorical Hochschild cohomology `HH^0_cat(T)`, given
by `(shiftFunctorZero T ℤ).inv : 𝟭 T ⟶ shiftFunctor T 0`. -/
@[expose] noncomputable def categoricalHochschildOne (T : Type u) [Category.{v} T] [HasShift T ℤ] :
    CategoricalHochschildCohomology T 0 :=
  (shiftFunctorZero T ℤ).inv

/-- Definitional unfolding of `categoricalHochschildOne`. -/
theorem categoricalHochschildOne_def (T : Type u) [Category.{v} T] [HasShift T ℤ] :
    categoricalHochschildOne T = (shiftFunctorZero T ℤ).inv := rfl

/-- Componentwise evaluation of `categoricalHochschildOne`. -/
@[simp, grind =]
theorem categoricalHochschildOne_app (T : Type u) [Category.{v} T] [HasShift T ℤ] (X : T) :
    (categoricalHochschildOne T).app X = (shiftFunctorZero T ℤ).inv.app X := rfl

/-- Yoneda shifted cup product `HH^p_cat(T) → HH^q_cat(T) → HH^{p + q}_cat(T)` on categorical
Hochschild cohomology: `(α ⌣ β)_X = α_X ≫ β_{X⟦p⟧} ≫ (shiftFunctorAdd T p q).inv.app X`. -/
@[expose] noncomputable def categoricalHochschildCup {T : Type u} [Category.{v} T] [HasShift T ℤ]
    {p q : ℤ}
    (α : CategoricalHochschildCohomology T p) (β : CategoricalHochschildCohomology T q) :
    CategoricalHochschildCohomology T (p + q) where
  app X := α.app X ≫ β.app (X⟦p⟧) ≫ (shiftFunctorAdd T p q).inv.app X
  naturality {X Y} f := by
    have hα := α.naturality f
    have hβ := β.naturality (f⟦p⟧')
    have hadd := (shiftFunctorAdd T p q).inv.naturality f
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map]
      at hα hβ hadd ⊢
    calc f ≫ α.app Y ≫ β.app (Y⟦p⟧) ≫ (shiftFunctorAdd T p q).inv.app Y
      _ = (f ≫ α.app Y) ≫ β.app (Y⟦p⟧) ≫ (shiftFunctorAdd T p q).inv.app Y := by
          simp only [Category.assoc]
      _ = α.app X ≫ (f⟦p⟧' ≫ β.app (Y⟦p⟧)) ≫ (shiftFunctorAdd T p q).inv.app Y := by
          rw [hα]; simp only [Category.assoc]
      _ = α.app X ≫ β.app (X⟦p⟧) ≫ (f⟦p⟧'⟦q⟧' ≫ (shiftFunctorAdd T p q).inv.app Y) := by
          rw [hβ]; simp only [Category.assoc]
      _ = (α.app X ≫ β.app (X⟦p⟧) ≫ (shiftFunctorAdd T p q).inv.app X) ≫ f⟦p + q⟧' := by
          rw [hadd]; simp only [Category.assoc]

/-- Componentwise evaluation of `categoricalHochschildCup`. -/
@[simp, grind =]
theorem categoricalHochschildCup_app {T : Type u} [Category.{v} T] [HasShift T ℤ] {p q : ℤ}
    (α : CategoricalHochschildCohomology T p) (β : CategoricalHochschildCohomology T q)
    (X : T) :
    (categoricalHochschildCup α β).app X =
      α.app X ≫ β.app (X⟦p⟧) ≫ (shiftFunctorAdd T p q).inv.app X := rfl

/-- Left zero law for `categoricalHochschildCup`. -/
@[simp, grind =]
theorem zero_categoricalHochschildCup {T : Type u} [Category.{v} T] [Preadditive T] [HasShift T ℤ]
    (p q : ℤ) (β : CategoricalHochschildCohomology T q) :
    categoricalHochschildCup (0 : CategoricalHochschildCohomology T p) β = 0 := by
  ext X; simp

/-- Right zero law for `categoricalHochschildCup`. -/
@[simp, grind =]
theorem categoricalHochschildCup_zero {T : Type u} [Category.{v} T] [Preadditive T] [HasShift T ℤ]
    (p q : ℤ) (α : CategoricalHochschildCohomology T p) :
    categoricalHochschildCup α (0 : CategoricalHochschildCohomology T q) = 0 := by
  ext X; simp

/-- Left distributivity of `categoricalHochschildCup`. -/
theorem add_categoricalHochschildCup {T : Type u} [Category.{v} T] [Preadditive T] [HasShift T ℤ]
    {p q : ℤ} (α₁ α₂ : CategoricalHochschildCohomology T p)
    (β : CategoricalHochschildCohomology T q) :
    categoricalHochschildCup (α₁ + α₂) β =
      categoricalHochschildCup α₁ β + categoricalHochschildCup α₂ β := by
  ext X
  dsimp only [categoricalHochschildCup_app, NatTrans.app_add]
  rw [Preadditive.add_comp]

/-- Right distributivity of `categoricalHochschildCup`. -/
theorem categoricalHochschildCup_add {T : Type u} [Category.{v} T] [Preadditive T] [HasShift T ℤ]
    {p q : ℤ} (α : CategoricalHochschildCohomology T p)
    (β₁ β₂ : CategoricalHochschildCohomology T q) :
    categoricalHochschildCup α (β₁ + β₂) =
      categoricalHochschildCup α β₁ + categoricalHochschildCup α β₂ := by
  ext X
  dsimp only [categoricalHochschildCup_app, NatTrans.app_add]
  rw [Preadditive.add_comp, Preadditive.comp_add]

/-- Degree-`0` categorical Hochschild cohomology is `R`-linearly isomorphic to the center
`End(𝟭 T)`. -/
@[expose] noncomputable def categoricalHochschildZeroEquivCenter (R : Type vR) [CommRing R]
    (T : Type u) [Category.{v} T] [Preadditive T] [Linear R T] [HasShift T ℤ] :
    CategoricalHochschildCohomology T 0 ≃ₗ[R] (𝟭 T ⟶ 𝟭 T) where
  toFun α := α ≫ (shiftFunctorZero T ℤ).hom
  invFun γ := γ ≫ (shiftFunctorZero T ℤ).inv
  left_inv α := by ext X; simp
  right_inv γ := by ext X; simp
  map_add' α β := by ext X; simp [Preadditive.add_comp]
  map_smul' r α := by ext X; simp [Linear.smul_comp]

/-- Evaluation of `categoricalHochschildZeroEquivCenter` on `categoricalHochschildOne` yields the
identity natural transformation `𝟙 (𝟭 T)`. -/
@[simp, grind =]
theorem categoricalHochschildZeroEquivCenter_one (R : Type vR) [CommRing R]
    (T : Type u) [Category.{v} T] [Preadditive T] [Linear R T] [HasShift T ℤ] :
    categoricalHochschildZeroEquivCenter R T (categoricalHochschildOne T) = 𝟙 (𝟭 T) := by
  ext X; simp [categoricalHochschildZeroEquivCenter]

/-- Transport of categorical Hochschild cohomology `HH^n_cat` along an `R`-linear shift-commuting
categorical equivalence `e : T₁ ≌ T₂`. -/
@[expose] noncomputable def categoricalHochschildEquivOfEquivalence (R : Type vR) [CommRing R]
    {T₁ : Type u} [Category.{v} T₁] [Preadditive T₁] [Linear R T₁] [HasShift T₁ ℤ]
    {T₂ : Type*} [Category* T₂] [Preadditive T₂] [Linear R T₂] [HasShift T₂ ℤ]
    (e : T₁ ≌ T₂) [e.functor.Additive] [CategoryTheory.Functor.Linear R e.functor]
    [e.functor.CommShift ℤ] (n : ℤ) :
    CategoricalHochschildCohomology T₁ n ≃ₗ[R] CategoricalHochschildCohomology T₂ n :=
  let G := CategoryTheory.shiftFunctor T₂ n
  let step1 : (𝟭 T₁ ⟶ CategoryTheory.shiftFunctor T₁ n) ≃ₗ[R] (e.functor ⟶ e.functor ⋙ G) :=
    { toFun := fun α ↦
        { app := fun X ↦ e.functor.map (α.app X) ≫ (e.functor.commShiftIso n).hom.app X
          naturality := fun {X Y} f ↦ by
            have hα := α.naturality f
            have hc := (e.functor.commShiftIso n).hom.naturality f
            dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map]
              at hα hc ⊢
            calc e.functor.map f ≫ e.functor.map (α.app Y) ≫
                  (e.functor.commShiftIso n).hom.app Y
              _ = e.functor.map (f ≫ α.app Y) ≫ (e.functor.commShiftIso n).hom.app Y := by
                  rw [← Category.assoc, ← e.functor.map_comp]
              _ = e.functor.map (α.app X) ≫
                    (e.functor.map (f⟦n⟧') ≫ (e.functor.commShiftIso n).hom.app Y) := by
                  rw [hα, e.functor.map_comp, Category.assoc]
              _ = (e.functor.map (α.app X) ≫ (e.functor.commShiftIso n).hom.app X) ≫
                    G.map (e.functor.map f) := by
                  rw [hc]; dsimp only [G]; simp only [Category.assoc] }
      invFun := fun φ ↦
        { app := fun X ↦
            e.functor.preimage (φ.app X ≫ (e.functor.commShiftIso n).inv.app X)
          naturality := fun {X Y} f ↦ e.functor.map_injective (by
            dsimp only [Functor.id_obj, Functor.id_map]
            rw [e.functor.map_comp, e.functor.map_comp, e.functor.map_preimage,
              e.functor.map_preimage]
            have hφ := φ.naturality f
            have hc := (e.functor.commShiftIso n).inv.naturality f
            dsimp only [Functor.comp_obj, Functor.comp_map] at hφ hc
            rw [← Category.assoc, hφ, Category.assoc, hc, ← Category.assoc]) }
      left_inv := fun α ↦ by
        ext X; dsimp only [Functor.comp_obj]
        rw [Category.assoc, Iso.hom_inv_id_app]
        dsimp only [Functor.comp_obj]
        rw [Category.comp_id, e.functor.preimage_map]
      right_inv := fun φ ↦ by
        ext X; dsimp only [Functor.comp_obj]
        rw [e.functor.map_preimage, Category.assoc, Iso.inv_hom_id_app]
        dsimp only [Functor.comp_obj]
        rw [Category.comp_id]
      map_add' := fun α₁ α₂ ↦ by
        ext X; simp [Functor.map_add, Preadditive.add_comp]
      map_smul' := fun r α ↦ by
        ext X; simp [Functor.map_smul, Linear.smul_comp] }
  let step2 : (e.functor ⟶ e.functor ⋙ G) ≃ₗ[R] (𝟭 T₂ ⟶ G) :=
    { toFun := fun φ ↦
        { app := fun Y ↦
            e.counitIso.inv.app Y ≫ φ.app (e.inverse.obj Y) ≫ G.map (e.counitIso.hom.app Y)
          naturality := fun {Y₁ Y₂} g ↦ by
            have hφ := φ.naturality (e.inverse.map g)
            have hc₁ := e.counitIso.inv.naturality g
            have hc₂ := e.counitIso.hom.naturality g
            dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map]
              at hφ hc₁ hc₂ ⊢
            calc g ≫ e.counitIso.inv.app Y₂ ≫ φ.app (e.inverse.obj Y₂) ≫
                  G.map (e.counitIso.hom.app Y₂)
              _ = (g ≫ e.counitIso.inv.app Y₂) ≫ φ.app (e.inverse.obj Y₂) ≫
                    G.map (e.counitIso.hom.app Y₂) := by
                  simp only [Category.assoc]
              _ = e.counitIso.inv.app Y₁ ≫
                    (e.functor.map (e.inverse.map g) ≫ φ.app (e.inverse.obj Y₂)) ≫
                    G.map (e.counitIso.hom.app Y₂) := by
                  rw [hc₁]; simp only [Category.assoc]
              _ = e.counitIso.inv.app Y₁ ≫ φ.app (e.inverse.obj Y₁) ≫
                    G.map (e.functor.map (e.inverse.map g) ≫ e.counitIso.hom.app Y₂) := by
                  rw [hφ, Category.assoc, ← G.map_comp]
              _ = (e.counitIso.inv.app Y₁ ≫ φ.app (e.inverse.obj Y₁) ≫
                    G.map (e.counitIso.hom.app Y₁)) ≫ G.map g := by
                  rw [hc₂, G.map_comp]; simp only [Category.assoc] }
      invFun := fun ψ ↦
        { app := fun X ↦ ψ.app (e.functor.obj X)
          naturality := fun {X₁ X₂} f ↦ ψ.naturality (e.functor.map f) }
      left_inv := fun φ ↦ by
        ext X; dsimp only
        have htri : e.counitIso.hom.app (e.functor.obj X) =
            e.functor.map (e.unitIso.inv.app X) :=
          e.counit_app_functor X
        have hnat := φ.naturality (e.unitIso.inv.app X)
        dsimp only [Functor.id_obj, Functor.comp_obj, Functor.comp_map] at hnat
        rw [htri, ← hnat, ← htri, ← Category.assoc, Iso.inv_hom_id_app]
        dsimp only [Functor.id_obj]
        rw [Category.id_comp]
      right_inv := fun ψ ↦ by
        ext Y
        have hψ := ψ.naturality (e.counitIso.hom.app Y)
        dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj] at hψ ⊢
        rw [← hψ, ← Category.assoc, Iso.inv_hom_id_app]
        dsimp only [Functor.id_obj]
        rw [Category.id_comp]
      map_add' := fun φ₁ φ₂ ↦ by ext Y; simp [Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun r φ ↦ by ext Y; simp [Linear.smul_comp, Linear.comp_smul] }
  step1.trans step2

end CategoricalHochschild

end PaperLib.CategoryTheory.Triangulated

/-! ### 3. Scheme Pretriangulated Enhancements & Diagonal Hochschild (Co)Homology -/

namespace PaperLib.AlgebraicGeometry

section SchemeHochschild

universe u

/-- Predicate expressing that the bounded coherent derived category `Dᵇ_fp(X)` of a locally
finite-type `K`-scheme `X` admits a pretriangulated dg-enhancement over `K` in universe `u`. -/
@[expose] def SchemeHasCoherentDGEnhancement (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))] : Prop :=
  let _ := HasDerivedCategory.standard X.Modules
  let _ := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  PaperLib.CategoryTheory.Triangulated.HasPretriangulatedDGEnhancement.{u, u} K
    (Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory

/-- Definitional unfolding of `SchemeHasCoherentDGEnhancement`. -/
theorem schemeHasCoherentDGEnhancement_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    SchemeHasCoherentDGEnhancement K X =
      let _ := HasDerivedCategory.standard X.Modules
      let _ := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
      PaperLib.CategoryTheory.Triangulated.HasPretriangulatedDGEnhancement.{u, u} K
        (Scheme.Modules.derivedFinitePresentationBounded X).FullSubcategory := rfl

/-- Bounded coherent derived equivalence preserves existence of a pretriangulated dg-enhancement. -/
theorem schemeHasCoherentDGEnhancement_iff_of_areDerivedEquivOver {K : Type u} [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (h : AreDerivedEquivOver K X Y) :
    SchemeHasCoherentDGEnhancement K X ↔ SchemeHasCoherentDGEnhancement K Y := by
  let _ := HasDerivedCategory.standard X.Modules
  let _ := HasDerivedCategory.standard Y.Modules
  let _ := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  let _ := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  rcases h with ⟨E, _, _, _⟩
  exact PaperLib.CategoryTheory.Triangulated.hasPretriangulatedDGEnhancement_iff_of_equivalence E

/-- The relative fiber square `X ×_{Spec K} X` of a `K`-scheme `X`. -/
@[expose] noncomputable def relativeSquare (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] : Scheme.{u} :=
  Limits.pullback.diagonalObj (X ↘ Spec (.of K))

/-- Definitional unfolding of `relativeSquare`. -/
theorem relativeSquare_def (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    relativeSquare K X = Limits.pullback.diagonalObj (X ↘ Spec (.of K)) := rfl

/-- Canonical `Spec (.of K)`-scheme structure on `relativeSquare K X` via the first projection
(exposed as an explicit `def` rather than a global `Over` instance to prevent recursive `Over`
metavariable search). -/
@[expose, instance_reducible]
noncomputable def relativeSquareOver (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] : (relativeSquare K X).Over (Spec (.of K)) :=
  ⟨Limits.pullback.fst (X ↘ Spec (.of K)) (X ↘ Spec (.of K)) ≫ (X ↘ Spec (.of K))⟩

/-- The relative diagonal morphism `Δ_{X/K} : X ⟶ X ×_{Spec K} X`. -/
@[expose] noncomputable def relativeDiagonal (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] : X ⟶ relativeSquare K X :=
  Limits.pullback.diagonal (X ↘ Spec (.of K))

/-- Definitional unfolding of `relativeDiagonal`. -/
theorem relativeDiagonal_def (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    relativeDiagonal K X = Limits.pullback.diagonal (X ↘ Spec (.of K)) := rfl

/-- When `X` is separated over `Spec K`, the relative diagonal `Δ_{X/K}` is a closed immersion. -/
instance instIsClosedImmersionRelativeDiagonal (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [AlgebraicGeometry.IsSeparated (X ↘ Spec (.of K))] :
    IsClosedImmersion (relativeDiagonal K X) :=
  inferInstanceAs (IsClosedImmersion (Limits.pullback.diagonal (X ↘ Spec (.of K))))

attribute [irreducible] relativeSquare relativeDiagonal

/-- The diagonal structure sheaf `Δ_* 𝒪_X` as an `𝒪_{X ×_K X}`-module on `relativeSquare K X`. -/
@[expose] noncomputable def diagonalStructureSheaf (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] : (relativeSquare K X).Modules :=
  (Scheme.Modules.pushforward (relativeDiagonal K X)).obj (𝟙_ X.Modules)

/-- Definitional unfolding of `diagonalStructureSheaf`. -/
theorem diagonalStructureSheaf_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    diagonalStructureSheaf K X =
      (Scheme.Modules.pushforward (relativeDiagonal K X)).obj (𝟙_ X.Modules) := rfl

/-- Degree-`n` **scheme Hochschild cohomology** `HH^n(X / K) := Ext^n_{X ×_K X}(Δ_* 𝒪_X, Δ_* 𝒪_X)`
in the sense of Swan (1996) and Căldăraru (2005). -/
@[expose] def schemeHochschildCohomology (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (n : ℕ) : Type (u + 1) :=
  let _ := CategoryTheory.HasExt.standard (relativeSquare K X).Modules
  Ext.{u + 1} (diagonalStructureSheaf K X) (diagonalStructureSheaf K X) n

/-- Definitional unfolding of `schemeHochschildCohomology`. -/
theorem schemeHochschildCohomology_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (n : ℕ) :
    schemeHochschildCohomology K X n =
      let _ := CategoryTheory.HasExt.standard (relativeSquare K X).Modules
      Ext.{u + 1} (diagonalStructureSheaf K X) (diagonalStructureSheaf K X) n := rfl

/-- Canonical `AddCommGroup` instance on `schemeHochschildCohomology K X n`. -/
noncomputable instance instAddCommGroupSchemeHochschildCohomology (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] (n : ℕ) :
    AddCommGroup (schemeHochschildCohomology K X n) :=
  let _ := CategoryTheory.HasExt.standard (relativeSquare K X).Modules
  inferInstanceAs (AddCommGroup
    (Ext.{u + 1} (diagonalStructureSheaf K X) (diagonalStructureSheaf K X) n))

/-- Canonical `K`-module structure on `schemeHochschildCohomology K X n`. -/
noncomputable instance instModuleSchemeHochschildCohomology (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] (n : ℕ) :
    Module K (schemeHochschildCohomology K X n) :=
  let _ := CategoryTheory.HasExt.standard (relativeSquare K X).Modules
  let _ := relativeSquareOver K X
  inferInstanceAs (Module K
    (Ext.{u + 1} (diagonalStructureSheaf K X) (diagonalStructureSheaf K X) n))

/-- Multiplicative unit `1 ∈ HH^0(X / K)` of scheme Hochschild cohomology, given by `Ext.mk₀` of
the identity endomorphism of `Δ_* 𝒪_X`. -/
@[expose] noncomputable def schemeHochschildOne (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] : schemeHochschildCohomology K X 0 :=
  let _ := CategoryTheory.HasExt.standard (relativeSquare K X).Modules
  Ext.mk₀ (𝟙 (diagonalStructureSheaf K X))

/-- Definitional unfolding of `schemeHochschildOne`. -/
theorem schemeHochschildOne_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    schemeHochschildOne K X =
      let _ := CategoryTheory.HasExt.standard (relativeSquare K X).Modules
      Ext.mk₀ (𝟙 (diagonalStructureSheaf K X)) := rfl

/-- Yoneda cup product `HH^p(X / K) →ₗ[K] HH^q(X / K) →ₗ[K] HH^{p + q}(X / K)` on scheme
Hochschild cohomology induced by `Ext.bilinearCompOfLinear`. -/
@[expose] noncomputable def schemeHochschildCup (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (p q : ℕ) :
    schemeHochschildCohomology K X p →ₗ[K]
      schemeHochschildCohomology K X q →ₗ[K]
        schemeHochschildCohomology K X (p + q) :=
  let _ := CategoryTheory.HasExt.standard (relativeSquare K X).Modules
  let _ := relativeSquareOver K X
  Ext.bilinearCompOfLinear K (diagonalStructureSheaf K X) (diagonalStructureSheaf K X)
    (diagonalStructureSheaf K X) p q (p + q) rfl

/-- Evaluation of `schemeHochschildCup` agrees with `Ext.comp`. -/
theorem schemeHochschildCup_apply (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] {p q : ℕ}
    (α : schemeHochschildCohomology K X p) (β : schemeHochschildCohomology K X q) :
    let _ := CategoryTheory.HasExt.standard (relativeSquare K X).Modules
    schemeHochschildCup K X p q α β = Ext.comp α β rfl := rfl

private lemma ext_comp_congr_deg {C : Type*} [Category* C] [Abelian C] [HasExt.{u + 1} C]
    {M : C} {a b c₁ c₂ : ℕ} (u : Ext.{u + 1} M M a) (v : Ext.{u + 1} M M b)
    (h₁ : a + b = c₁) (h₂ : a + b = c₂) (hc : c₁ = c₂) :
    HEq (u.comp v h₁) (u.comp v h₂) := by
  subst hc; rfl

/-- Right identity law `α ⌣ 1 = α` for `schemeHochschildCup`. -/
@[simp, grind =]
theorem schemeHochschildCup_one_right (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] {p : ℕ} (α : schemeHochschildCohomology K X p) :
    schemeHochschildCup K X p 0 α (schemeHochschildOne K X) = α := by
  let _ := CategoryTheory.HasExt.standard (relativeSquare K X).Modules
  rw [schemeHochschildCup_apply, schemeHochschildOne_def]
  exact Ext.comp_mk₀_id α

/-- Left identity law `1 ⌣ α = cast α` for `schemeHochschildCup`. -/
theorem schemeHochschildCup_one_left (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] {q : ℕ} (α : schemeHochschildCohomology K X q) :
    schemeHochschildCup K X 0 q (schemeHochschildOne K X) α =
      Eq.mp (congrArg (schemeHochschildCohomology K X) (zero_add q).symm) α := by
  let _ := CategoryTheory.HasExt.standard (relativeSquare K X).Modules
  rw [schemeHochschildCup_apply, schemeHochschildOne_def]
  have hheq : HEq ((Ext.mk₀ (𝟙 (diagonalStructureSheaf K X))).comp α (rfl : 0 + q = 0 + q)) α :=
    (ext_comp_congr_deg _ α rfl (zero_add q) (zero_add q)).trans (heq_of_eq (Ext.mk₀_id_comp α))
  have hcast : ∀ (m : ℕ) (hm : m = q) (x : schemeHochschildCohomology K X m),
      HEq x α → x = Eq.mp (congrArg (schemeHochschildCohomology K X) hm.symm) α := by
    rintro _ rfl x hx
    exact eq_of_heq hx
  exact hcast (0 + q) (zero_add q) _ hheq

/-- Associativity of `schemeHochschildCup` up to `add_assoc` degree transport. -/
theorem schemeHochschildCup_assoc (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] {p q r : ℕ}
    (α : schemeHochschildCohomology K X p)
    (β : schemeHochschildCohomology K X q)
    (γ : schemeHochschildCohomology K X r) :
    HEq (schemeHochschildCup K X (p + q) r (schemeHochschildCup K X p q α β) γ)
      (schemeHochschildCup K X p (q + r) α (schemeHochschildCup K X q r β γ)) := by
  let _ := CategoryTheory.HasExt.standard (relativeSquare K X).Modules
  rw [schemeHochschildCup_apply, schemeHochschildCup_apply,
    schemeHochschildCup_apply, schemeHochschildCup_apply]
  have hassoc := Ext.comp_assoc α β γ rfl rfl (rfl : p + q + r = (p + q) + r)
  exact (heq_of_eq hassoc).trans
    (ext_comp_congr_deg α (β.comp γ rfl) (add_assoc p q r).symm rfl (add_assoc p q r))

/-- Degree-`0` scheme Hochschild cohomology `HH^0(X / K)` is `K`-linearly isomorphic to the
endomorphism algebra `End_{X ×_K X}(Δ_* 𝒪_X)`. -/
noncomputable def schemeHochschildZeroEquivEnd (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    let _ := relativeSquareOver K X
    schemeHochschildCohomology K X 0 ≃ₗ[K]
      (diagonalStructureSheaf K X ⟶ diagonalStructureSheaf K X) :=
  let _ := CategoryTheory.HasExt.standard (relativeSquare K X).Modules
  let _ := relativeSquareOver K X
  Ext.linearEquiv₀ (R := K)

/-- Diagonal derived tensor complex `(Δ_* 𝒪_X)[0] ⊗^𝕃_{𝒪_{X ×_K X}} (Δ_* 𝒪_X)[0]` in the
derived category of `(relativeSquare K X).Modules`. -/
@[expose] noncomputable def diagonalHochschildComplex (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    let _ := HasDerivedCategory.standard (relativeSquare K X).Modules
    DerivedCategory (relativeSquare K X).Modules :=
  let _ := HasDerivedCategory.standard (relativeSquare K X).Modules
  let D₀ := (DerivedCategory.singleFunctor (relativeSquare K X).Modules 0).obj
    (diagonalStructureSheaf K X)
  ((Scheme.Modules.derivedTensor (relativeSquare K X)).obj D₀).obj D₀

/-- Definitional unfolding of `diagonalHochschildComplex`. -/
theorem diagonalHochschildComplex_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    diagonalHochschildComplex K X =
      let _ := HasDerivedCategory.standard (relativeSquare K X).Modules
      let D₀ := (DerivedCategory.singleFunctor (relativeSquare K X).Modules 0).obj
        (diagonalStructureSheaf K X)
      ((Scheme.Modules.derivedTensor (relativeSquare K X)).obj D₀).obj D₀ := rfl

/-- Degree-`i` **scheme Hochschild homology** `HH_i(X / K)` ($i \in \mathbb{Z}$), defined as the
hypercohomology space `Hom_{D(X ×_K X)}(𝒪_{X ×_K X}[0], diagonalHochschildComplex K X ⟦-i⟧)`. -/
@[expose] def schemeHochschildHomology (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (i : ℤ) : Type (u + 1) :=
  let _ := HasDerivedCategory.standard (relativeSquare K X).Modules
  (DerivedCategory.singleFunctor (relativeSquare K X).Modules 0).obj
    (𝟙_ (relativeSquare K X).Modules) ⟶ (diagonalHochschildComplex K X)⟦-i⟧

/-- Canonical `AddCommGroup` instance on `schemeHochschildHomology K X i`. -/
noncomputable instance instAddCommGroupSchemeHochschildHomology (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] (i : ℤ) :
    AddCommGroup (schemeHochschildHomology K X i) :=
  let _ := HasDerivedCategory.standard (relativeSquare K X).Modules
  inferInstanceAs (AddCommGroup
    ((DerivedCategory.singleFunctor (relativeSquare K X).Modules 0).obj
      (𝟙_ (relativeSquare K X).Modules) ⟶ (diagonalHochschildComplex K X)⟦-i⟧))

/-- Canonical `K`-module structure on `schemeHochschildHomology K X i`. -/
noncomputable instance instModuleSchemeHochschildHomology (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] (i : ℤ) :
    Module K (schemeHochschildHomology K X i) :=
  let _ := HasDerivedCategory.standard (relativeSquare K X).Modules
  let _ := relativeSquareOver K X
  inferInstanceAs (Module K
    ((DerivedCategory.singleFunctor (relativeSquare K X).Modules 0).obj
      (𝟙_ (relativeSquare K X).Modules) ⟶ (diagonalHochschildComplex K X)⟦-i⟧))

end SchemeHochschild

/-! ### 4. HKR Polyvector & Hodge Summands, Global Smooth HKR & Sharpness -/

section SmoothHKR

universe u

/-- Exterior power `⋀^q 𝒯_{X/K}` of the relative tangent bundle on a smooth `K`-scheme `X`. -/
@[expose] noncomputable def exteriorPowerTangentSheaf (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (q : ℕ) :
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X :=
  (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower X q).obj
    (relativeTangentSheaf K X)

/-- Definitional unfolding of `exteriorPowerTangentSheaf`. -/
theorem exteriorPowerTangentSheaf_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (q : ℕ) :
    exteriorPowerTangentSheaf K X q =
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower X q).obj
        (relativeTangentSheaf K X) := rfl

/-- Exterior power `Ω^q_{X/K} = ⋀^q Ω¹_{X/K}` of the sheaf of relative Kähler differentials on a
smooth `K`-scheme `X`. -/
@[expose] noncomputable def exteriorPowerCotangentSheaf (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (q : ℕ) :
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X :=
  (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower X q).obj
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials K X)

/-- Definitional unfolding of `exteriorPowerCotangentSheaf`. -/
theorem exteriorPowerCotangentSheaf_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (q : ℕ) :
    exteriorPowerCotangentSheaf K X q =
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower X q).obj
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials K X) := rfl

/-- Polyvector sheaf cohomology summand `H^p(X, ⋀^q 𝒯_{X/K})`. -/
@[expose] def polyvectorCohomology (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (p q : ℕ) : Type u :=
  TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (exteriorPowerTangentSheaf K X q).obj p

/-- Definitional unfolding of `polyvectorCohomology`. -/
theorem polyvectorCohomology_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (p q : ℕ) :
    polyvectorCohomology K X p q =
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (exteriorPowerTangentSheaf K X q).obj p := rfl

/-- Canonical `AddCommGroup` instance on `polyvectorCohomology K X p q`. -/
noncomputable instance instAddCommGroupPolyvectorCohomology (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (p q : ℕ) :
    AddCommGroup (polyvectorCohomology K X p q) :=
  inferInstanceAs (AddCommGroup
    (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (exteriorPowerTangentSheaf K X q).obj p))

/-- Canonical `K`-module structure on `polyvectorCohomology K X p q`. -/
noncomputable instance instModulePolyvectorCohomology (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (p q : ℕ) :
    Module K (polyvectorCohomology K X p q) :=
  inferInstanceAs (Module K
    (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (exteriorPowerTangentSheaf K X q).obj p))

/-- Hodge cohomology summand `H^p(X, Ω^q_{X/K})`. -/
@[expose] def hodgeCohomology (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (p q : ℕ) : Type u :=
  TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (exteriorPowerCotangentSheaf K X q).obj p

/-- Definitional unfolding of `hodgeCohomology`. -/
theorem hodgeCohomology_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (p q : ℕ) :
    hodgeCohomology K X p q =
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (exteriorPowerCotangentSheaf K X q).obj p := rfl

/-- Canonical `AddCommGroup` instance on `hodgeCohomology K X p q`. -/
noncomputable instance instAddCommGroupHodgeCohomology (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (p q : ℕ) :
    AddCommGroup (hodgeCohomology K X p q) :=
  inferInstanceAs (AddCommGroup
    (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (exteriorPowerCotangentSheaf K X q).obj p))

/-- Canonical `K`-module structure on `hodgeCohomology K X p q`. -/
noncomputable instance instModuleHodgeCohomology (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (p q : ℕ) :
    Module K (hodgeCohomology K X p q) :=
  inferInstanceAs (Module K
    (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (exteriorPowerCotangentSheaf K X q).obj p))

attribute [irreducible] polyvectorCohomology hodgeCohomology

/-- Total degree-`n` HKR polyvector cohomology space `⨁_{p + q = n} H^p(X, ⋀^q 𝒯_{X/K})`. -/
abbrev hkrPolyvectorSpace (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (n : ℕ) : Type u :=
  ∀ pq : Finset.antidiagonal n, polyvectorCohomology K X pq.1.1 pq.1.2

/-- Finite Hodge index set `{(p, q) ∈ {0, …, d}² | q - p = i}` for degree-`i` Hochschild homology
of a smooth scheme of relative dimension `d`. -/
@[expose] def hkrHodgeIndexSet (d : ℕ) (i : ℤ) : Finset (ℕ × ℕ) :=
  ((Finset.range (d + 1)) ×ˢ (Finset.range (d + 1))).filter
    (fun pq ↦ (pq.2 : ℤ) - (pq.1 : ℤ) = i)

/-- Membership criterion for `hkrHodgeIndexSet d i`. -/
@[grind =]
theorem mem_hkrHodgeIndexSet_iff {d : ℕ} {i : ℤ} {pq : ℕ × ℕ} :
    pq ∈ hkrHodgeIndexSet d i ↔
      pq.1 ≤ d ∧ pq.2 ≤ d ∧ (pq.2 : ℤ) - (pq.1 : ℤ) = i := by
  simp only [hkrHodgeIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, and_assoc]

/-- `hkrHodgeIndexSet d i` is empty whenever `d < i` or `i < -d`. -/
theorem hkrHodgeIndexSet_eq_empty_of_lt_abs {d : ℕ} {i : ℤ} (hi : (d : ℤ) < |i|) :
    hkrHodgeIndexSet d i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ⟨p, q⟩ hmem
  rw [mem_hkrHodgeIndexSet_iff] at hmem
  rcases hmem with ⟨hp, hq, heq⟩
  rw [← heq] at hi
  rcases le_or_gt (p : ℤ) (q : ℤ) with hpq | hpq
  · rw [abs_of_nonneg (sub_nonneg.mpr hpq)] at hi; omega
  · rw [abs_of_neg (sub_neg.mpr hpq)] at hi; omega

/-- Total degree-`i` HKR Hodge cohomology space `⨁_{q - p = i, p, q ≤ d} H^p(X, Ω^q_{X/K})`. -/
abbrev hkrHodgeSpace (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (d : ℕ) (i : ℤ) : Type u :=
  ∀ pq : hkrHodgeIndexSet d i, hodgeCohomology K X pq.1.1 pq.1.2

/-- **Unconditional HKR Base Case under Standard Lean Axioms**:
(1) Over any field `K`, algebraic degree-`1` Hochschild homology of `K[T]` is canonically
isomorphic to Kähler differentials `Ω[K[T]⁄K]`;
(2) On `X = Spec K` (`d = 0`), `hkrHodgeIndexSet 0 0 = {(0, 0)}` whereas `hkrHodgeIndexSet 0 i = ∅`
for every `i ≠ 0`, and `schemeHochschildCohomology K (Spec (.of K)) 0` is nontrivial (`1 ≠ 0`). -/
theorem hkr_affine_degree_one_and_spec_base (K : Type u) [Field K] :
    Nonempty (TauCeti.hochschildHomology K (Polynomial K) 1 ≃ₗ[K] Ω[Polynomial K⁄K]) ∧
      hkrHodgeIndexSet 0 0 = {(0, 0)} ∧
      (∀ i : ℤ, i ≠ 0 → hkrHodgeIndexSet 0 i = ∅) ∧
      Nontrivial (schemeHochschildCohomology K (Spec (.of K)) 0) := by
  refine ⟨⟨TauCeti.hochschildHomologyOneEquivKaehler K (Polynomial K)⟩, ?_, ?_, ?_⟩
  · ext ⟨p, q⟩; simp [mem_hkrHodgeIndexSet_iff]; omega
  · intro i hi
    apply hkrHodgeIndexSet_eq_empty_of_lt_abs
    exact abs_pos.mpr hi
  · refine ⟨schemeHochschildOne K (Spec (.of K)), 0, fun h10 ↦ ?_⟩
    have hid0 : 𝟙 (diagonalStructureSheaf K (Spec (.of K))) = 0 := by
      let _ := CategoryTheory.HasExt.standard (relativeSquare K (Spec (.of K))).Modules
      exact (Ext.mk₀_eq_zero_iff (𝟙 (diagonalStructureSheaf K (Spec (.of K))))).mp h10
    let F := diagonalStructureSheaf K (Spec (.of K))
    let U₀ : (Spec (.of K)).Opens := (relativeDiagonal K (Spec (.of K))) ⁻¹ᵁ ⊤
    have happ0 : Scheme.Modules.Hom.app (𝟙 F) ⊤ = Scheme.Modules.Hom.app (0 : F ⟶ F) ⊤ :=
      congrArg (fun φ : F ⟶ F ↦ Scheme.Modules.Hom.app φ ⊤) hid0
    rw [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at happ0
    have h1 : (1 : Γ(Spec (.of K), U₀)) = 0 := by
      let f0 := congrArg AddCommGrpCat.Hom.hom happ0
      have h_one : ((1 : Γ(Spec (.of K), U₀)) : Γ(F, ⊤)) =
          (0 : Γ(F, ⊤) ⟶ Γ(F, ⊤)).hom ((1 : Γ(Spec (.of K), U₀)) : Γ(F, ⊤)) :=
        DFunLike.congr_fun f0 ((1 : Γ(Spec (.of K), U₀)) : Γ(F, ⊤))
      have h_zero : ((0 : Γ(Spec (.of K), U₀)) : Γ(F, ⊤)) =
          (0 : Γ(F, ⊤) ⟶ Γ(F, ⊤)).hom ((0 : Γ(Spec (.of K), U₀)) : Γ(F, ⊤)) :=
        DFunLike.congr_fun f0 ((0 : Γ(Spec (.of K), U₀)) : Γ(F, ⊤))
      exact h_one.trans h_zero.symm
    let resTop : Γ(Spec (.of K), U₀) ⟶ Γ(Spec (.of K), ⊤) :=
      (Spec (.of K)).presheaf.map
        (homOfLE (fun _ _ ↦ trivial : (⊤ : (Spec (.of K)).Opens) ≤ U₀)).op
    exact one_ne_zero (α := K) (by
      have hk := congrArg (fun r ↦ (Scheme.ΓSpecIso (.of K)).hom.hom (resTop.hom r)) h1
      simp at hk)

private theorem hkr_smoothScheme_hypotheses_witness_projectiveLine (K : Type u) [Field K] :
    Nontrivial (TauCeti.AlgebraicGeometry.projectiveLine K) ∧
      QuasiCompact (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) ∧
      AlgebraicGeometry.IsSeparated (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) ∧
      Smooth (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) ∧
      SmoothOfRelativeDimension 1 (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) := by
  have hne : Nontrivial (TauCeti.AlgebraicGeometry.projectiveLine K) := by
    refine ⟨TauCeti.AlgebraicGeometry.projectiveLine.infinity K,
      TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι K 0
        (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) default), fun heq ↦ ?_⟩
    exact TauCeti.AlgebraicGeometry.projectiveLine.infinity_notMem_range_polynomialChartι K
      ⟨_, heq.symm⟩
  exact ⟨hne, inferInstance, inferInstance, inferInstance, inferInstance⟩

private theorem hkr_smoothScheme_hypotheses_witness_projectiveLine_rat :
    CharZero ℚ ∧
      Nontrivial (TauCeti.AlgebraicGeometry.projectiveLine ℚ) ∧
      QuasiCompact (TauCeti.AlgebraicGeometry.projectiveLine ℚ ↘ Spec (.of ℚ)) ∧
      AlgebraicGeometry.IsSeparated (TauCeti.AlgebraicGeometry.projectiveLine ℚ ↘ Spec (.of ℚ)) ∧
      Smooth (TauCeti.AlgebraicGeometry.projectiveLine ℚ ↘ Spec (.of ℚ)) ∧
      SmoothOfRelativeDimension 1 (TauCeti.AlgebraicGeometry.projectiveLine ℚ ↘ Spec (.of ℚ)) :=
  ⟨inferInstance, hkr_smoothScheme_hypotheses_witness_projectiveLine ℚ⟩

/-- For every field `K` and integer `d ≥ 1`, affine space `𝔸(ULift.{u} (Fin d); Spec (.of K))`
is a nontrivial quasi-compact separated smooth `K`-scheme of relative dimension `d`. -/
theorem exists_nontrivial_smoothSeparatedScheme (K : Type u) [Field K] (d : ℕ) (hd : 1 ≤ d) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of K))),
      Nontrivial X ∧
        QuasiCompact (X ↘ Spec (.of K)) ∧
        AlgebraicGeometry.IsSeparated (X ↘ Spec (.of K)) ∧
        Smooth (X ↘ Spec (.of K)) ∧
        SmoothOfRelativeDimension d (X ↘ Spec (.of K)) := by
  refine ⟨𝔸(ULift.{u} (Fin d); Spec (.of K)), inferInstance, ?_, inferInstance, inferInstance,
    SmoothOfRelativeDimension.smooth d (𝔸(ULift.{u} (Fin d); Spec (.of K)) ↘ Spec (.of K)),
    inferInstance⟩
  let A := MvPolynomial (ULift.{u} (Fin d)) K
  let e : 𝔸(ULift.{u} (Fin d); Spec (.of K)) ≅ Spec (.of A) :=
    AffineSpace.SpecIso (ULift.{u} (Fin d)) (.of K)
  let ev : A →+* K := MvPolynomial.eval (fun _ ↦ (0 : K))
  have hev_surj : Function.Surjective ev := fun c ↦ ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩
  let p₀ : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  let p₁ : PrimeSpectrum A :=
    ⟨RingHom.ker ev, (RingHom.ker_isMaximal_of_surjective ev hev_surj).isPrime⟩
  have hp_ne : p₀ ≠ p₁ := by
    intro h
    let i₀ : ULift.{u} (Fin d) := ULift.up ⟨0, hd⟩
    have h1 : MvPolynomial.X i₀ ∈ p₁.asIdeal := by
      change ev (MvPolynomial.X i₀) = 0
      exact MvPolynomial.eval_X i₀
    rw [← congrArg PrimeSpectrum.asIdeal h] at h1
    change MvPolynomial.X i₀ ∈ (⊥ : Ideal A) at h1
    exact MvPolynomial.X_ne_zero (R := K) i₀ (Ideal.mem_bot.mp h1)
  exact ⟨e.inv.homeomorph p₀, e.inv.homeomorph p₁, fun h ↦ hp_ne (e.inv.homeomorph.injective h)⟩

/-- **Unconditional Smoothness-Sharpness Counterexample under Standard Lean Axioms**:
Over every field `K` (including characteristic zero), the `0`-dimensional smooth `K`-algebra `K`
has subsingleton `HH_1(K / K) ≃ Ω[K⁄K]` and `Der_K(K, K)`, whereas the `0`-dimensional non-smooth
finite-dimensional local `K`-algebra `DualNumber K = K[ε]/(ε²)` admits the nonzero Euler
derivation `a + b ε ↦ b ε` and hence has nontrivial `Der_K(DualNumber K, DualNumber K)` and
nontrivial `HH_1(DualNumber K / K) ≃ Ω[DualNumber K⁄K]`, showing that `SmoothOfRelativeDimension 0`
cannot be dropped from HKR. -/
theorem hkr_smoothness_sharpness_dualNumber (K : Type u) [Field K] :
    Subsingleton (TauCeti.hochschildHomology K K 1) ∧
      Nontrivial (Derivation K (DualNumber K) (DualNumber K)) ∧
      Nontrivial (TauCeti.hochschildHomology K (DualNumber K) 1) := by
  have hsub : Subsingleton (TauCeti.hochschildHomology K K 1) := by
    have hD0 : (KaehlerDifferential.D K K : Derivation K K Ω[K⁄K]) = 0 := by
      ext x
      have hx : x = x • (1 : K) := (mul_one x).symm
      conv_lhs => rw [hx]
      rw [Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero, zero_apply]
    have htop : (⊥ : Submodule K Ω[K⁄K]) = ⊤ := by
      rw [← KaehlerDifferential.span_range_derivation K K, hD0]
      simp
    have : Subsingleton Ω[K⁄K] :=
      ⟨fun a b ↦ by
        have ha : a ∈ (⊥ : Submodule K Ω[K⁄K]) := htop.symm ▸ Submodule.mem_top
        have hb : b ∈ (⊥ : Submodule K Ω[K⁄K]) := htop.symm ▸ Submodule.mem_top
        rw [(Submodule.mem_bot (R := K)).mp ha, (Submodule.mem_bot (R := K)).mp hb]⟩
    exact (TauCeti.hochschildHomologyOneEquivKaehler K K).toEquiv.subsingleton
  let eulerDer : Derivation K (DualNumber K) (DualNumber K) :=
    { toFun := fun x ↦ TrivSqZeroExt.inr x.snd
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun c x ↦ by ext <;> simp
      map_one_eq_zero' := by ext <;> simp
      leibniz' := fun x y ↦ by ext <;> simp [mul_comm] }
  have heps_ne : (DualNumber.eps : DualNumber K) ≠ 0 := fun h ↦
    one_ne_zero (α := K) (by simpa using congrArg TrivSqZeroExt.snd h)
  have hder_ne : eulerDer ≠ 0 := fun h ↦
    heps_ne (by
      have := DFunLike.congr_fun h DualNumber.eps
      simpa [eulerDer] using this)
  have : Nontrivial Ω[DualNumber K⁄K] :=
    ⟨KaehlerDifferential.D K (DualNumber K) DualNumber.eps, 0, fun hD ↦ by
      have := congrArg (eulerDer.liftKaehlerDifferential) hD
      rw [Derivation.liftKaehlerDifferential_comp_D, map_zero] at this
      exact heps_ne (by simpa [eulerDer] using this)⟩
  exact ⟨hsub, ⟨eulerDer, 0, hder_ne⟩,
    (TauCeti.hochschildHomologyOneEquivKaehler K (DualNumber K)).toEquiv.nontrivial⟩

end SmoothHKR

/-! ### 5. Calabi--Yau Contraction Equivalence & Căldăraru--Mukai Hodge Pairing -/

section CalabiYauAndMukaiPairing

universe u

/-- Bounded antidiagonal `{pq ∈ antidiagonal n | pq.1 ≤ d ∧ pq.2 ≤ d}` for polyvector degrees on a
`d`-dimensional variety. -/
@[expose] def boundedAntidiagonal (d n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.antidiagonal n).filter (fun pq ↦ pq.1 ≤ d ∧ pq.2 ≤ d)

/-- Membership in `boundedAntidiagonal d n`. -/
@[grind =]
theorem mem_boundedAntidiagonal_iff {d n : ℕ} {pq : ℕ × ℕ} :
    pq ∈ boundedAntidiagonal d n ↔ pq.1 + pq.2 = n ∧ pq.1 ≤ d ∧ pq.2 ≤ d := by
  simp [boundedAntidiagonal, Finset.mem_antidiagonal]

/-- Canonical Calabi--Yau index bijection `(p, q) ↦ (p, d - q)` from `boundedAntidiagonal d n`
onto `hkrHodgeIndexSet d ((d : ℤ) - (n : ℤ))`. -/
@[expose] def calabiYauIndexEquiv (d n : ℕ) :
    boundedAntidiagonal d n ≃ hkrHodgeIndexSet d ((d : ℤ) - (n : ℤ)) where
  toFun pq := ⟨(pq.1.1, d - pq.1.2), by
    rcases mem_boundedAntidiagonal_iff.mp pq.2 with ⟨hsum, hp, hq⟩
    rw [mem_hkrHodgeIndexSet_iff]
    refine ⟨hp, Nat.sub_le d pq.1.2, ?_⟩
    omega⟩
  invFun pq := ⟨(pq.1.1, d - pq.1.2), by
    rcases mem_hkrHodgeIndexSet_iff.mp pq.2 with ⟨hp, hq, hdiff⟩
    rw [mem_boundedAntidiagonal_iff]
    refine ⟨?_, hp, Nat.sub_le d pq.1.2⟩
    omega⟩
  left_inv pq := by
    rcases pq with ⟨⟨p, q⟩, hmem⟩
    rcases mem_boundedAntidiagonal_iff.mp hmem with ⟨_, _, hq⟩
    exact Subtype.ext (Prod.ext rfl (by dsimp; omega))
  right_inv pq := by
    rcases pq with ⟨⟨p, q⟩, hmem⟩
    rcases mem_hkrHodgeIndexSet_iff.mp hmem with ⟨_, hq, _⟩
    exact Subtype.ext (Prod.ext rfl (by dsimp; omega))

private lemma calabiYau_left_inv_aux {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {d n : ℕ}
    (volContract : ∀ p q r : ℕ, p ≤ d → q + r = d →
      polyvectorCohomology K X p q ≃ₗ[K] hodgeCohomology K X p r)
    (f : hkrPolyvectorSpace K X n) {p q q' : ℕ}
    (hp : p ≤ d) (hq : q + (d - q) = d) (hq' : q' + (d - q) = d)
    (hpq : (p, q) ∈ Finset.antidiagonal n) (hpq' : (p, q') ∈ Finset.antidiagonal n)
    (heq : q' = q) :
    (volContract p q (d - q) hp hq).symm
      (volContract p q' (d - q) hp hq' (f ⟨(p, q'), hpq'⟩)) =
      f ⟨(p, q), hpq⟩ := by
  subst heq
  exact (volContract p q' (d - q') hp hq).symm_apply_apply (f ⟨(p, q'), hpq⟩)

private lemma calabiYau_right_inv_aux {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {d : ℕ} {i : ℤ}
    (volContract : ∀ p q r : ℕ, p ≤ d → q + r = d →
      polyvectorCohomology K X p q ≃ₗ[K] hodgeCohomology K X p r)
    (g : hkrHodgeSpace K X d i) {p q r' : ℕ}
    (hp : p ≤ d) (hr : (d - q) + q = d) (hr' : (d - q) + r' = d)
    (hpq : (p, q) ∈ hkrHodgeIndexSet d i) (hpr' : (p, r') ∈ hkrHodgeIndexSet d i)
    (heq : r' = q) :
    volContract p (d - q) q hp hr
      ((volContract p (d - q) r' hp hr').symm (g ⟨(p, r'), hpr'⟩)) =
      g ⟨(p, q), hpq⟩ := by
  subst heq
  exact (volContract p (d - r') r' hp hr).apply_symm_apply (g ⟨(p, r'), hpq⟩)

/-- Calabi--Yau `K`-linear isomorphism between bounded polyvector cohomology in total degree `n`
and `hkrHodgeSpace K X d (d - n)`, induced by volume contraction `⋀^q 𝒯_X ≃ Ω^r_X` (`q + r = d`)
together with vanishing of `polyvectorCohomology` outside `{p ≤ d, q ≤ d}`. -/
@[expose] noncomputable def calabiYauPolyvectorHodgeEquiv (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (d n : ℕ)
    (hvanish : ∀ p q : ℕ, p + q = n → ¬ (p ≤ d ∧ q ≤ d) →
      Subsingleton (polyvectorCohomology K X p q))
    (volContract : ∀ p q r : ℕ, p ≤ d → q + r = d →
      polyvectorCohomology K X p q ≃ₗ[K] hodgeCohomology K X p r) :
    hkrPolyvectorSpace K X n ≃ₗ[K] hkrHodgeSpace K X d ((d : ℤ) - (n : ℤ)) where
  toFun f pq :=
    let hpq := mem_hkrHodgeIndexSet_iff.mp pq.2
    volContract pq.1.1 (d - pq.1.2) pq.1.2 hpq.1
      (have := hpq.2.1; by omega)
      (f ⟨(pq.1.1, d - pq.1.2), Finset.mem_antidiagonal.mpr
        (by have := hpq.2.1; have := hpq.2.2; omega)⟩)
  invFun g pq :=
    if h : pq.1.1 ≤ d ∧ pq.1.2 ≤ d then
      (volContract pq.1.1 pq.1.2 (d - pq.1.2) h.1 (by omega)).symm
        (g ⟨(pq.1.1, d - pq.1.2), mem_hkrHodgeIndexSet_iff.mpr
          ⟨h.1, Nat.sub_le d pq.1.2,
            by have := Finset.mem_antidiagonal.mp pq.2; have := h.2; omega⟩⟩)
    else 0
  left_inv f := by
    funext ⟨⟨p, q⟩, hpq⟩
    dsimp only
    split_ifs with h
    · exact calabiYau_left_inv_aux volContract f h.1 _ _ hpq _ (by have := h.2; omega)
    · have := hvanish p q (Finset.mem_antidiagonal.mp hpq) h
      exact Subsingleton.elim _ _
  right_inv g := by
    funext ⟨⟨p, q⟩, hpq⟩
    rcases mem_hkrHodgeIndexSet_iff.mp hpq with ⟨hp, hq, _⟩
    dsimp only
    split_ifs with h
    · exact calabiYau_right_inv_aux volContract g hp _ _ hpq _ (by omega)
    · exact absurd ⟨hp, Nat.sub_le d q⟩ h
  map_add' f₁ f₂ := by
    funext pq
    exact (volContract pq.1.1 (d - pq.1.2) pq.1.2 _ _).map_add _ _
  map_smul' c f := by
    funext pq
    exact (volContract pq.1.1 (d - pq.1.2) pq.1.2 _ _).map_smul _ _

/-- Serre duality index involution `(p, q) ↦ (d - p, d - q)` on `hkrHodgeIndexSet d i` onto
`hkrHodgeIndexSet d (-i)`. -/
abbrev serreHodgeIndexEquiv (d : ℕ) (i : ℤ) :
    hkrHodgeIndexSet d i ≃ hkrHodgeIndexSet d (-i) where
  toFun pq := ⟨(d - pq.1.1, d - pq.1.2), by
    rcases mem_hkrHodgeIndexSet_iff.mp pq.2 with ⟨hp, hq, hdiff⟩
    rw [mem_hkrHodgeIndexSet_iff]
    refine ⟨Nat.sub_le d pq.1.1, Nat.sub_le d pq.1.2, ?_⟩
    omega⟩
  invFun pq := ⟨(d - pq.1.1, d - pq.1.2), by
    rcases mem_hkrHodgeIndexSet_iff.mp pq.2 with ⟨hp, hq, hdiff⟩
    rw [mem_hkrHodgeIndexSet_iff]
    refine ⟨Nat.sub_le d pq.1.1, Nat.sub_le d pq.1.2, ?_⟩
    omega⟩
  left_inv pq := by
    rcases pq with ⟨⟨p, q⟩, hmem⟩
    rcases mem_hkrHodgeIndexSet_iff.mp hmem with ⟨hp, hq, _⟩
    exact Subtype.ext (Prod.ext (by dsimp; omega) (by dsimp; omega))
  right_inv pq := by
    rcases pq with ⟨⟨p, q⟩, hmem⟩
    rcases mem_hkrHodgeIndexSet_iff.mp hmem with ⟨hp, hq, _⟩
    exact Subtype.ext (Prod.ext (by dsimp; omega) (by dsimp; omega))

/-- **Căldăraru--Mukai Hodge Bilinear Pairing** on
`hkrHodgeSpace K X d i × hkrHodgeSpace K X d (-i)` (Căldăraru 2005, *The Mukai pairing, II: the
Hochschild--Kostant--Rosenberg isomorphism*, Adv. Math. 194, no. 1, 34--66, §4; Huybrechts 2006,
*Fourier--Mukai Transforms in Algebraic Geometry*, Oxford Univ. Press, §6.1): twists the bigraded
Serre duality pairings `serrePair p q : H^p(X, Ω^q) →ₗ[K] Dual K H^{d - p}(X, Ω^{d - q})` by the
sign `(-1)^q`. -/
@[expose] noncomputable def hodgeMukaiPairing (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (d : ℕ) (i : ℤ)
    (serrePair : ∀ p q : ℕ, p ≤ d → q ≤ d →
      hodgeCohomology K X p q →ₗ[K]
        Module.Dual K (hodgeCohomology K X (d - p) (d - q))) :
    hkrHodgeSpace K X d i →ₗ[K] Module.Dual K (hkrHodgeSpace K X d (-i)) where
  toFun u :=
    { toFun := fun v ↦
        ∑ pq : hkrHodgeIndexSet d i,
          ((-1 : K) ^ pq.1.2) *
            serrePair pq.1.1 pq.1.2 (mem_hkrHodgeIndexSet_iff.mp pq.2).1
              (mem_hkrHodgeIndexSet_iff.mp pq.2).2.1
              (u pq) (v (serreHodgeIndexEquiv d i pq))
      map_add' := fun v₁ v₂ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun pq _ ↦ ?_
        dsimp only [Pi.add_apply]
        rw [map_add, mul_add]
      map_smul' := fun c v ↦ by
        dsimp only [RingHom.id_apply]
        rw [smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun pq _ ↦ ?_
        dsimp only [Pi.smul_apply]
        rw [map_smul, smul_eq_mul]
        ring }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    dsimp only [Pi.add_apply]
    rw [map_add, LinearMap.add_apply, mul_add]
  map_smul' c u := LinearMap.ext fun v ↦ by
    simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    dsimp only [Pi.smul_apply]
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

/-- Left nondegeneracy (injectivity) of `hodgeMukaiPairing` whenever each Serre pairing
`serrePair p q` is injective. -/
theorem injective_hodgeMukaiPairing {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {d : ℕ} {i : ℤ}
    {serrePair : ∀ p q : ℕ, p ≤ d → q ≤ d →
      hodgeCohomology K X p q →ₗ[K]
        Module.Dual K (hodgeCohomology K X (d - p) (d - q))}
    (hinj : ∀ p q (hp : p ≤ d) (hq : q ≤ d), Function.Injective (serrePair p q hp hq)) :
    Function.Injective (hodgeMukaiPairing K X d i serrePair) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  funext pq₀
  dsimp only [Pi.zero_apply]
  have hp₀ := (mem_hkrHodgeIndexSet_iff.mp pq₀.2).1
  have hq₀ := (mem_hkrHodgeIndexSet_iff.mp pq₀.2).2.1
  apply hinj pq₀.1.1 pq₀.1.2 hp₀ hq₀
  rw [map_zero]
  ext w
  let qDual := serreHodgeIndexEquiv d i pq₀
  let v : hkrHodgeSpace K X d (-i) := fun r ↦
    if hr : r = qDual then hr ▸ w else 0
  have hval := LinearMap.congr_fun hu v
  simp only [LinearMap.zero_apply, hodgeMukaiPairing, LinearMap.coe_mk, AddHom.coe_mk] at hval
  have hsum : (∑ pq : hkrHodgeIndexSet d i,
      ((-1 : K) ^ pq.1.2) *
        serrePair pq.1.1 pq.1.2 (mem_hkrHodgeIndexSet_iff.mp pq.2).1
          (mem_hkrHodgeIndexSet_iff.mp pq.2).2.1 (u pq) (v (serreHodgeIndexEquiv d i pq))) =
      ((-1 : K) ^ pq₀.1.2) * serrePair pq₀.1.1 pq₀.1.2 hp₀ hq₀ (u pq₀) w := by
    rw [Finset.sum_eq_single pq₀]
    · simp [v, qDual]
    · intro pq _ hne
      have hne' : serreHodgeIndexEquiv d i pq ≠ qDual := fun heq ↦
        hne ((serreHodgeIndexEquiv d i).injective heq)
      have hv0 : v (serreHodgeIndexEquiv d i pq) = 0 := dite_eq_right hne'
      rw [hv0, map_zero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ pq₀) hnot
  rw [hsum] at hval
  have hunit : ((-1 : K) ^ pq₀.1.2) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact (mul_eq_zero.mp hval).resolve_left hunit

/-- Compatibility of the Căldăraru--Mukai sign rule `(-1)^q` on diagonal surface Hodge triples
`(r, l, s) ∈ R × L × R` (`q = 0, 1, 2`) with `AlgebraicGeometry.mukaiEulerPairing` and
`AlgebraicGeometry.mukaiBilinForm`: twisting `(r s', B(l, l'), s r')` by `((-1)^0, (-1)^1, (-1)^2)`
recovers `mukaiEulerPairing B (r, l, s) (r', l', s') = -mukaiBilinForm B (r, l, s) (r', l', s')`. -/
theorem surface_caldararuSign_eq_mukaiEulerPairing {R L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] (B : LinearMap.BilinForm R L) (v w : R × L × R) :
    ((-1 : R) ^ 0) * (v.1 * w.2.2) + ((-1 : R) ^ 1) * B v.2.1 w.2.1 +
        ((-1 : R) ^ 2) * (v.2.2 * w.1) =
      mukaiEulerPairing B v w := by
  rw [mukaiEulerPairing_apply]; ring

end CalabiYauAndMukaiPairing

end PaperLib.AlgebraicGeometry
