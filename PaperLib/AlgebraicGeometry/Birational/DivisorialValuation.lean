module

public import PaperLib.AlgebraicGeometry.Birational.Morphism
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.AlgebraicGeometry.Scheme.Normal

import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint

/-!
# Prime Divisors Over a Scheme, Divisorial Valuations, and Model-Independent Centers

This module develops prime divisors over an integral scheme
(`AlgebraicGeometry.Scheme.PrimeDivisorOver`), their divisorial valuation subrings inside the
function field, their irreducible closed centers and exceptionality predicates, Grothendieck
valuative model-independence of divisorial centers on separated integral schemes, and concrete
non-exceptional, exceptional, and non-divisor separation witnesses over $\mathbb{Q}$.

## Main declarations

* `ValuationRing.valuationSubring`, `ValuationRing.equivValuationSubring`,
  `ValuationRing.valuationSubring_eq_dvr`: canonical valuation subring of a fraction field `K`
  with carrier `Set.range (algebraMap R K)` attached to a valuation domain `R`, canonical local
  ring isomorphism `R ≃+* valuationSubring R K`, and identification with the maximal-ideal adic
  valuation subring when `R` is a discrete valuation ring.
* `AlgebraicGeometry.Scheme.PrimeDivisorOver`,
  `AlgebraicGeometry.Scheme.PrimeDivisorOver.ofCoheightEqOne`,
  `AlgebraicGeometry.Scheme.PrimeDivisorOver.coheight_point_eq_one`,
  `AlgebraicGeometry.Scheme.PrimeDivisorOver.point_ne_genericPoint`: prime divisors `(Y, μ, η_E)`
  over an integral scheme `X` on normal integral modifications `μ : Y ⟶ X` with discrete
  valuation ring stalk, codimension-one constructor on locally Noetherian normal models, and
  codimension-one / non-generic-point properties.
* `AlgebraicGeometry.Scheme.PrimeDivisorOver.center`,
  `AlgebraicGeometry.Scheme.PrimeDivisorOver.IsExceptional`,
  `AlgebraicGeometry.Scheme.PrimeDivisorOver.valuationSubring`,
  `AlgebraicGeometry.Scheme.PrimeDivisorOver.valuationSubringEquivStalk`,
  `AlgebraicGeometry.Scheme.PrimeDivisorOver.Equiv`,
  `AlgebraicGeometry.Scheme.PrimeDivisorOver.instSetoid`: irreducible closed centers on `X`,
  exceptionality, induced discrete valuation subrings of `X.functionField` with explicit stalk
  isomorphism, and valuation-equivalence of prime divisors over `X`.
* `AlgebraicGeometry.Scheme.PrimeDivisorOver.fromSpecValuationSubring`,
  `AlgebraicGeometry.Scheme.PrimeDivisorOver.Equiv.fromSpecValuationSubring_eq`,
  `AlgebraicGeometry.Scheme.PrimeDivisorOver.Equiv.hom_point_eq`,
  `AlgebraicGeometry.Scheme.PrimeDivisorOver.Equiv.center_eq`: canonical valuation-center morphism
  `Spec 𝒪_v ⟶ X` and model-independence of divisorial center points and irreducible closed
  centers on separated integral schemes via `IsSeparated.valuativeCriterion`.
* `AlgebraicGeometry.Scheme.PrimeDivisorOver.affineLineRat`,
  `AlgebraicGeometry.Scheme.PrimeDivisorOver.not_isExceptional_affineLineRat`,
  `AlgebraicGeometry.Scheme.PrimeDivisorOver.center_affineLineRat`,
  `AlgebraicGeometry.Scheme.PrimeDivisorOver.not_equiv_affineLineRat_zero_one`,
  `AlgebraicGeometry.Scheme.PrimeDivisorOver.not_isDiscreteValuationRing_stalk_genericPoint`,
  `AlgebraicGeometry.Scheme.PrimeDivisorOver.exists_isExceptional`: concrete prime divisor
  witnesses on $\mathbb{A}^1_{\mathbb{Q}} = \mathrm{Spec}\,\mathbb{Q}[X]$, generic-point
  non-divisor witness, nontriviality of divisorial equivalence classes, and an exceptional prime
  divisor witness on the normalization of the rational cuspidal cubic.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped Polynomial

private lemma isLocalHom_of_ringEquiv {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    IsLocalHom e where
  map_nonunit _ ha := by simpa only [RingEquiv.symm_apply_apply] using ha.map e.symm

/-! ### 1. Valuation subrings of fraction fields attached to valuation domains -/

namespace ValuationRing

section FractionField

variable (R K : Type*) [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- The canonical valuation subring of a fraction field `K` of a valuation domain `R`, with
underlying subring `(algebraMap R K).range` and carrier `Set.range (algebraMap R K)`. -/
def valuationSubring : ValuationSubring K where
  toSubring := (algebraMap R K).range
  mem_or_inv_mem' := ValuationRing.isInteger_or_isInteger R

/-- Definitional unfolding of `ValuationRing.valuationSubring R K`. -/
theorem valuationSubring_def : valuationSubring R K =
    { toSubring := (algebraMap R K).range
      mem_or_inv_mem' := ValuationRing.isInteger_or_isInteger R } := rfl

/-- The underlying `Subring K` of `ValuationRing.valuationSubring R K` is
`(algebraMap R K).range`. -/
@[simp, grind =] theorem toSubring_valuationSubring :
    (valuationSubring R K).toSubring = (algebraMap R K).range := rfl

/-- The carrier set of `ValuationRing.valuationSubring R K` is `Set.range (algebraMap R K)`. -/
@[simp, grind =] theorem coe_valuationSubring :
    (valuationSubring R K : Set K) = Set.range (algebraMap R K) := rfl

variable {R K} in
/-- An element `x : K` belongs to `ValuationRing.valuationSubring R K` if and only if it lies in
the image of `algebraMap R K`. -/
@[grind =] theorem mem_valuationSubring_iff {x : K} :
    x ∈ valuationSubring R K ↔ ∃ r : R, algebraMap R K r = x := Iff.rfl

/-- Every element of `algebraMap R K` belongs to `ValuationRing.valuationSubring R K`. -/
@[simp] theorem algebraMap_mem_valuationSubring (r : R) :
    algebraMap R K r ∈ valuationSubring R K := ⟨r, rfl⟩

/-- `(ValuationRing.valuation R K).valuationSubring` equals `ValuationRing.valuationSubring R K`. -/
theorem valuation_valuationSubring_eq :
    (valuation R K).valuationSubring = valuationSubring R K := by
  ext x; exact mem_integer_iff R K x

/-- The canonical ring isomorphism `R ≃+* ValuationRing.valuationSubring R K` induced by the
injective localization map `algebraMap R K : R →+* K`. -/
noncomputable def equivValuationSubring : R ≃+* valuationSubring R K :=
  RingEquiv.ofBijective ((algebraMap R K).rangeRestrict)
    ⟨fun _ _ h ↦ IsFractionRing.injective R K (congrArg Subtype.val h),
      fun x ↦ ⟨x.2.choose, Subtype.ext x.2.choose_spec⟩⟩

/-- Definitional unfolding of `ValuationRing.equivValuationSubring R K`. -/
theorem equivValuationSubring_def :
    equivValuationSubring R K =
      RingEquiv.ofBijective ((algebraMap R K).rangeRestrict)
        ⟨fun _ _ h ↦ IsFractionRing.injective R K (congrArg Subtype.val h),
          fun x ↦ ⟨x.2.choose, Subtype.ext x.2.choose_spec⟩⟩ := rfl

/-- Coercing `ValuationRing.equivValuationSubring R K` at `r : R` to `K` recovers
`algebraMap R K r`. -/
@[simp, grind =] theorem coe_equivValuationSubring (r : R) :
    (equivValuationSubring R K r : K) = algebraMap R K r := rfl

/-- Evaluating `ValuationRing.equivValuationSubring R K` at `r : R` yields the subtype element
`⟨algebraMap R K r, _⟩` of `ValuationRing.valuationSubring R K`. -/
@[grind =] theorem equivValuationSubring_apply (r : R) :
    equivValuationSubring R K r =
      Subtype.mk (algebraMap R K r) (algebraMap_mem_valuationSubring R K r) := rfl

/-- Applying `algebraMap R K` to `(ValuationRing.equivValuationSubring R K).symm x` recovers
`(x : K)`. -/
@[simp, grind =] theorem algebraMap_equivValuationSubring_symm_apply (x : valuationSubring R K) :
    algebraMap R K ((equivValuationSubring R K).symm x) = x :=
  congrArg Subtype.val ((equivValuationSubring R K).apply_symm_apply x)

/-- Applying `(ValuationRing.equivValuationSubring R K).symm` to `⟨algebraMap R K r, hr⟩`
recovers `r`. -/
@[simp, grind =] theorem equivValuationSubring_symm_mk (r : R)
    (hr : algebraMap R K r ∈ valuationSubring R K) :
    (equivValuationSubring R K).symm (Subtype.mk (algebraMap R K r) hr) = r :=
  (equivValuationSubring R K).symm_apply_apply r

/-- `ValuationRing.equivValuationSubring R K` is a local ring homomorphism. -/
instance instIsLocalHomEquivValuationSubring : IsLocalHom (equivValuationSubring R K) :=
  isLocalHom_of_ringEquiv _

/-- The underlying `RingHom` of `ValuationRing.equivValuationSubring R K` is local. -/
instance instIsLocalHomEquivValuationSubringToRingHom :
    IsLocalHom (equivValuationSubring R K).toRingHom :=
  inferInstanceAs (IsLocalHom (equivValuationSubring R K : R →+* valuationSubring R K))

/-- `(ValuationRing.equivValuationSubring R K).symm` is a local ring homomorphism. -/
instance instIsLocalHomEquivValuationSubringSymm : IsLocalHom (equivValuationSubring R K).symm :=
  isLocalHom_of_ringEquiv _

/-- The underlying `RingHom` of `(ValuationRing.equivValuationSubring R K).symm` is local. -/
instance instIsLocalHomEquivValuationSubringSymmToRingHom :
    IsLocalHom (equivValuationSubring R K).symm.toRingHom :=
  inferInstanceAs (IsLocalHom ((equivValuationSubring R K).symm : valuationSubring R K →+* R))

end FractionField

section DiscreteValuationRing

variable (A K : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]

/-- When `A` is a discrete valuation ring with fraction field `K`,
`ValuationRing.valuationSubring A K` is itself a discrete valuation ring. -/
instance instIsDiscreteValuationRingValuationSubring :
    IsDiscreteValuationRing (valuationSubring A K) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (equivValuationSubring A K)

/-- When `A` is a discrete valuation ring with fraction field `K`,
`ValuationRing.valuationSubring A K` coincides with the valuation subring of the maximal-ideal adic
valuation `(IsDiscreteValuationRing.maximalIdeal A).valuation K`. -/
theorem valuationSubring_eq_dvr :
    valuationSubring A K =
      ((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring := by
  apply ValuationSubring.toSubring_injective
  rw [← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring, toSubring_valuationSubring]
  ext x; simp

end DiscreteValuationRing

end ValuationRing

/-! ### 2. Prime divisors over an integral scheme, centers, exceptionality, and valuations -/

namespace AlgebraicGeometry.Scheme

/-- A *prime divisor over* an integral scheme `X` is a triple `(model, hom, point)` consisting of a
normal integral scheme `model`, a proper birational modification `hom : model ⟶ X`, and a point
`point : model` whose stalk `𝒪_{model, point}` is a discrete valuation ring. -/
structure PrimeDivisorOver (X : Scheme.{u}) [IsIntegral X] : Type (u + 1) where
  /-- The normal integral birational model carrying the prime divisor. -/
  model : Scheme.{u}
  /-- The proper birational modification `model ⟶ X`. -/
  hom : model ⟶ X
  /-- The divisorial point on `model` whose stalk is a discrete valuation ring. -/
  point : model
  /-- Integrality of the birational model `model`. -/
  [isIntegral_model : IsIntegral model]
  /-- Normality of the birational model `model`. -/
  [isNormal_model : IsNormalScheme model]
  /-- Modification property (proper + birational) of `hom : model ⟶ X`. -/
  [isModification_hom : IsModification hom]
  /-- Discrete valuation ring property of the stalk `𝒪_{model, point}`. -/
  [isDiscreteValuationRing_stalk : IsDiscreteValuationRing (model.presheaf.stalk point)]

namespace PrimeDivisorOver

attribute [instance]
  isIntegral_model isNormal_model isModification_hom isDiscreteValuationRing_stalk

section Basic

variable {X : Scheme.{u}} [IsIntegral X]

/-- Construct a prime divisor over `X` from a codimension-one point `y` (`Order.coheight y = 1`) on
a locally Noetherian normal integral modification `μ : Y ⟶ X`. -/
def ofCoheightEqOne {Y : Scheme.{u}} [IsIntegral Y] [IsNormalScheme Y] [IsLocallyNoetherian Y]
    (μ : Y ⟶ X) [IsModification μ] (y : Y) (hy : Order.coheight y = 1) :
    X.PrimeDivisorOver where
  model := Y
  hom := μ
  point := y
  isDiscreteValuationRing_stalk := IsNormalScheme.isDiscreteValuationRing_stalk y hy

/-- The underlying birational model of `PrimeDivisorOver.ofCoheightEqOne μ y hy` is `Y`. -/
@[simp, grind =] theorem ofCoheightEqOne_model {Y : Scheme.{u}} [IsIntegral Y] [IsNormalScheme Y]
    [IsLocallyNoetherian Y] (μ : Y ⟶ X) [IsModification μ] (y : Y) (hy : Order.coheight y = 1) :
    (ofCoheightEqOne μ y hy).model = Y := rfl

/-- The underlying modification of `PrimeDivisorOver.ofCoheightEqOne μ y hy` is `μ`. -/
@[simp, grind =] theorem ofCoheightEqOne_hom {Y : Scheme.{u}} [IsIntegral Y] [IsNormalScheme Y]
    [IsLocallyNoetherian Y] (μ : Y ⟶ X) [IsModification μ] (y : Y) (hy : Order.coheight y = 1) :
    (ofCoheightEqOne μ y hy).hom = μ := rfl

/-- The underlying divisorial point of `PrimeDivisorOver.ofCoheightEqOne μ y hy` is `y`. -/
@[simp, grind =] theorem ofCoheightEqOne_point {Y : Scheme.{u}} [IsIntegral Y] [IsNormalScheme Y]
    [IsLocallyNoetherian Y] (μ : Y ⟶ X) [IsModification μ] (y : Y) (hy : Order.coheight y = 1) :
    (ofCoheightEqOne μ y hy).point = y := rfl

/-- Every prime divisor `d` over `X` has codimension one (`Order.coheight d.point = 1`) on its
model `d.model`, because its stalk is a discrete valuation ring of Krull dimension `1`. -/
theorem coheight_point_eq_one (d : X.PrimeDivisorOver) : Order.coheight d.point = 1 := by
  have hdim : (Order.coheight d.point : WithBot ℕ∞) = 1 := by
    rw [← ringKrullDim_stalk_eq_coheight,
      IsDiscreteValuationRing.ringKrullDim_eq_one (d.model.presheaf.stalk d.point)]
  exact WithBot.coe_injective hdim

/-- The divisorial point `d.point` of any prime divisor `d` over `X` is distinct from the generic
point of `d.model`. -/
theorem point_ne_genericPoint (d : X.PrimeDivisorOver) :
    d.point ≠ genericPoint d.model := by
  intro hEq
  have h0 : Order.coheight (genericPoint d.model) = 0 :=
    Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
  exact one_ne_zero ((hEq ▸ d.coheight_point_eq_one).symm.trans h0)

/-- The *center* `c_X(d) = closure {d.hom d.point} ⊆ X` of a prime divisor `d` over `X`. -/
def center (d : X.PrimeDivisorOver) : Set X := closure {d.hom d.point}

/-- Definitional unfolding of `PrimeDivisorOver.center d` as `closure {d.hom d.point}`. -/
theorem center_def (d : X.PrimeDivisorOver) : d.center = closure {d.hom d.point} := rfl

/-- The image `d.hom d.point` of the divisorial point lies in the center `d.center`. -/
@[simp] theorem mem_center_self (d : X.PrimeDivisorOver) : d.hom d.point ∈ d.center :=
  subset_closure rfl

/-- A point `x : X` belongs to the center `d.center` if and only if `d.hom d.point` specializes
to `x`. -/
theorem mem_center_iff_specializes {d : X.PrimeDivisorOver} {x : X} :
    x ∈ d.center ↔ d.hom d.point ⤳ x := specializes_iff_mem_closure.symm

/-- The center `d.center` of a prime divisor `d` over `X` is closed in `X`. -/
theorem isClosed_center (d : X.PrimeDivisorOver) : IsClosed d.center := isClosed_closure

/-- The center `d.center` of a prime divisor `d` over `X` is nonempty. -/
theorem nonempty_center (d : X.PrimeDivisorOver) : d.center.Nonempty :=
  ⟨d.hom d.point, d.mem_center_self⟩

/-- The center `d.center` of a prime divisor `d` over `X` is an irreducible subset of `X`. -/
theorem isIrreducible_center (d : X.PrimeDivisorOver) : IsIrreducible d.center :=
  isIrreducible_singleton.closure

/-- `d.hom d.point` is a generic point of the center `d.center` in `X`. -/
theorem isGenericPoint_hom_point_center (d : X.PrimeDivisorOver) :
    IsGenericPoint (d.hom d.point) d.center := isGenericPoint_closure

/-- A prime divisor `d` over `X` is *exceptional* (with respect to its model modification `d.hom`)
if `d.point` lies in the exceptional locus `d.hom.exceptionalLocus`. -/
def IsExceptional (d : X.PrimeDivisorOver) : Prop := d.point ∈ d.hom.exceptionalLocus

/-- Definitional characterization of `d.IsExceptional` as membership of `d.point` in
`d.hom.exceptionalLocus`. -/
theorem isExceptional_def (d : X.PrimeDivisorOver) :
    d.IsExceptional ↔ d.point ∈ d.hom.exceptionalLocus := Iff.rfl

/-- A prime divisor `d` over `X` is exceptional if and only if `d.hom d.point` lies outside the
maximal base isomorphism open `d.hom.maxIsoOpen`. -/
@[simp, grind =] theorem isExceptional_iff (d : X.PrimeDivisorOver) :
    d.IsExceptional ↔ d.hom d.point ∉ d.hom.maxIsoOpen := Iff.rfl

/-- The irreducible divisor closure `closure {d.point}` in `d.model` is contained in
`d.hom.exceptionalLocus` if and only if `d` is exceptional. -/
theorem closure_singleton_subset_exceptionalLocus_iff (d : X.PrimeDivisorOver) :
    closure ({d.point} : Set d.model) ⊆ d.hom.exceptionalLocus ↔ d.IsExceptional :=
  d.hom.isClosed_exceptionalLocus.closure_subset_iff.trans Set.singleton_subset_iff

/-- A prime divisor over `X` whose model modification `d.hom` is an isomorphism is never
exceptional. -/
theorem not_isExceptional_of_isIso (d : X.PrimeDivisorOver) [IsIso d.hom] :
    ¬ d.IsExceptional := by
  rw [isExceptional_def, d.hom.exceptionalLocus_eq_empty_of_isIso]
  exact Set.notMem_empty d.point

/-- The *divisorial valuation subring* `V_d ⊆ K(X)` induced by a prime divisor `d` over `X`: the
preimage along `IsBirational.functionFieldRingEquiv d.hom : K(X) ≃+* K(d.model)` of the canonical
valuation subring `ValuationRing.valuationSubring 𝒪_{d.model, d.point} K(d.model)`. -/
noncomputable def valuationSubring (d : X.PrimeDivisorOver) : ValuationSubring X.functionField :=
  (ValuationRing.valuationSubring (d.model.presheaf.stalk d.point) d.model.functionField).comap
    (IsBirational.functionFieldRingEquiv d.hom).toRingHom

/-- Definitional unfolding of `PrimeDivisorOver.valuationSubring d` as the comap of the stalk
valuation subring along `IsBirational.functionFieldRingEquiv d.hom`. -/
theorem valuationSubring_def (d : X.PrimeDivisorOver) : d.valuationSubring =
    (ValuationRing.valuationSubring (d.model.presheaf.stalk d.point) d.model.functionField).comap
      (IsBirational.functionFieldRingEquiv d.hom).toRingHom := rfl

/-- An element `x : X.functionField` belongs to `d.valuationSubring` if and only if
`d.hom.functionFieldMap x` lies in the image of `d.model.presheaf.stalk d.point` inside
`d.model.functionField`. -/
@[grind =] theorem mem_valuationSubring_iff {d : X.PrimeDivisorOver} {x : X.functionField} :
    x ∈ d.valuationSubring ↔ ∃ s : d.model.presheaf.stalk d.point,
      algebraMap (d.model.presheaf.stalk d.point) d.model.functionField s =
        d.hom.functionFieldMap x := Iff.rfl

/-- An element `x : X.functionField` belongs to `d.valuationSubring` if and only if
`d.hom.functionFieldMap x` belongs to the canonical stalk valuation subring of
`d.model.functionField`. -/
theorem mem_valuationSubring_iff_functionFieldMap_mem {d : X.PrimeDivisorOver}
    {x : X.functionField} :
    x ∈ d.valuationSubring ↔
      d.hom.functionFieldMap x ∈
        ValuationRing.valuationSubring (d.model.presheaf.stalk d.point) d.model.functionField :=
  Iff.rfl

/-- The explicit ring isomorphism `d.valuationSubring ≃+* d.model.presheaf.stalk d.point`
identifying the divisorial valuation subring of `K(X)` with the discrete valuation ring stalk at
`d.point`. -/
noncomputable def valuationSubringEquivStalk (d : X.PrimeDivisorOver) :
    d.valuationSubring ≃+* d.model.presheaf.stalk d.point :=
  let V := ValuationRing.valuationSubring (d.model.presheaf.stalk d.point) d.model.functionField
  let eField := IsBirational.functionFieldRingEquiv d.hom
  let eSub : ↥d.valuationSubring ≃+* ↥V :=
    { toFun := fun v ↦ Subtype.mk (eField v.1) v.2
      invFun := fun w ↦ Subtype.mk (eField.symm w.1) (by
        change eField (eField.symm w.1) ∈ V
        simpa only [RingEquiv.apply_symm_apply] using w.2)
      left_inv := fun v ↦ Subtype.ext (eField.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (eField.apply_symm_apply w.1)
      map_mul' := fun u v ↦ Subtype.ext (eField.map_mul u.1 v.1)
      map_add' := fun u v ↦ Subtype.ext (eField.map_add u.1 v.1) }
  eSub.trans (ValuationRing.equivValuationSubring
    (d.model.presheaf.stalk d.point) d.model.functionField).symm

/-- Mapping `d.valuationSubringEquivStalk v` into `d.model.functionField` agrees with applying
`d.hom.functionFieldMap` to `(v : X.functionField)`. -/
@[simp, grind =] theorem algebraMap_valuationSubringEquivStalk_apply (d : X.PrimeDivisorOver)
    (v : d.valuationSubring) :
    algebraMap (d.model.presheaf.stalk d.point) d.model.functionField
      (d.valuationSubringEquivStalk v) = d.hom.functionFieldMap v.1 :=
  ValuationRing.algebraMap_equivValuationSubring_symm_apply (d.model.presheaf.stalk d.point)
    d.model.functionField (Subtype.mk (IsBirational.functionFieldRingEquiv d.hom v.1) v.2)

/-- Coercing `d.valuationSubringEquivStalk.symm s` to `X.functionField` equals the inverse
function-field isomorphism applied to `algebraMap _ d.model.functionField s`. -/
@[simp, grind =] theorem coe_valuationSubringEquivStalk_symm_apply (d : X.PrimeDivisorOver)
    (s : d.model.presheaf.stalk d.point) :
    (d.valuationSubringEquivStalk.symm s : X.functionField) =
      (IsBirational.functionFieldRingEquiv d.hom).symm
        (algebraMap (d.model.presheaf.stalk d.point) d.model.functionField s) := rfl

/-- Applying `d.hom.functionFieldMap` to `(d.valuationSubringEquivStalk.symm s : X.functionField)`
recovers `algebraMap _ _ s` inside `d.model.functionField`. -/
@[grind =]
theorem functionFieldMap_coe_valuationSubringEquivStalk_symm_apply (d : X.PrimeDivisorOver)
    (s : d.model.presheaf.stalk d.point) :
    d.hom.functionFieldMap (d.valuationSubringEquivStalk.symm s : X.functionField) =
      algebraMap (d.model.presheaf.stalk d.point) d.model.functionField s :=
  IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply d.hom _

/-- `d.valuationSubringEquivStalk` is a local ring homomorphism. -/
instance instIsLocalHomValuationSubringEquivStalk (d : X.PrimeDivisorOver) :
    IsLocalHom d.valuationSubringEquivStalk := isLocalHom_of_ringEquiv _

/-- The underlying `RingHom` of `d.valuationSubringEquivStalk` is local. -/
instance instIsLocalHomValuationSubringEquivStalkToRingHom (d : X.PrimeDivisorOver) :
    IsLocalHom d.valuationSubringEquivStalk.toRingHom := inferInstanceAs (IsLocalHom
  (d.valuationSubringEquivStalk : d.valuationSubring →+* d.model.presheaf.stalk d.point))

/-- `d.valuationSubringEquivStalk.symm` is a local ring homomorphism. -/
instance instIsLocalHomValuationSubringEquivStalkSymm (d : X.PrimeDivisorOver) :
    IsLocalHom d.valuationSubringEquivStalk.symm := isLocalHom_of_ringEquiv _

/-- The underlying `RingHom` of `d.valuationSubringEquivStalk.symm` is local. -/
instance instIsLocalHomValuationSubringEquivStalkSymmToRingHom (d : X.PrimeDivisorOver) :
    IsLocalHom d.valuationSubringEquivStalk.symm.toRingHom := inferInstanceAs (IsLocalHom
  (d.valuationSubringEquivStalk.symm : d.model.presheaf.stalk d.point →+* d.valuationSubring))

/-- For every prime divisor `d` over `X`, its divisorial valuation subring `d.valuationSubring` is
a discrete valuation ring. -/
instance instIsDiscreteValuationRingValuationSubring (d : X.PrimeDivisorOver) :
    IsDiscreteValuationRing d.valuationSubring :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing d.valuationSubringEquivStalk.symm

/-- Two prime divisors `d₁` and `d₂` over `X` are *equivalent* (`d₁.Equiv d₂`) when their
divisorial valuation subrings inside `X.functionField` coincide. -/
def Equiv (d₁ d₂ : X.PrimeDivisorOver) : Prop := d₁.valuationSubring = d₂.valuationSubring

/-- Definitional equality for `PrimeDivisorOver.Equiv`. -/
theorem equiv_def {d₁ d₂ : X.PrimeDivisorOver} :
    d₁.Equiv d₂ = (d₁.valuationSubring = d₂.valuationSubring) := rfl

/-- Two prime divisors `d₁` and `d₂` over `X` are equivalent if and only if their divisorial
valuation subrings in `X.functionField` are equal. -/
@[simp, grind =] theorem equiv_iff {d₁ d₂ : X.PrimeDivisorOver} :
    d₁.Equiv d₂ ↔ d₁.valuationSubring = d₂.valuationSubring := Iff.rfl

/-- Every prime divisor over `X` is equivalent to itself. -/
@[refl] theorem Equiv.refl (d : X.PrimeDivisorOver) : d.Equiv d := Eq.refl d.valuationSubring

/-- Equivalence of prime divisors over `X` is symmetric. -/
@[symm] theorem Equiv.symm {d₁ d₂ : X.PrimeDivisorOver} (h : d₁.Equiv d₂) :
    d₂.Equiv d₁ := Eq.symm h

/-- Equivalence of prime divisors over `X` is transitive. -/
@[trans] theorem Equiv.trans {d₁ d₂ d₃ : X.PrimeDivisorOver} (h₁₂ : d₁.Equiv d₂)
    (h₂₃ : d₂.Equiv d₃) : d₁.Equiv d₃ := Eq.trans h₁₂ h₂₃

/-- The `Setoid` of prime divisors over `X` up to equality of divisorial valuation subrings. -/
instance instSetoid : Setoid X.PrimeDivisorOver where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

end Basic

/-! ### 3. Model-independence of divisorial centers on separated schemes -/

section CenterInvariance

variable {X : Scheme.{u}} [IsIntegral X]

/-- The canonical valuation-center morphism `Spec (.of d.valuationSubring) ⟶ X` associated to a
prime divisor `d` over `X`, obtained by composing `Spec` of `d.valuationSubringEquivStalk.symm`
with the stalk morphism `d.model.fromSpecStalk d.point` and the modification `d.hom`. -/
noncomputable def fromSpecValuationSubring (d : X.PrimeDivisorOver) :
    Spec (.of d.valuationSubring) ⟶ X :=
  _root_.AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom d.valuationSubringEquivStalk.symm.toRingHom) ≫
    d.model.fromSpecStalk d.point ≫ d.hom

/-- Definitional unfolding of `PrimeDivisorOver.fromSpecValuationSubring d`. -/
theorem fromSpecValuationSubring_def (d : X.PrimeDivisorOver) :
    d.fromSpecValuationSubring =
      _root_.AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom d.valuationSubringEquivStalk.symm.toRingHom) ≫
        d.model.fromSpecStalk d.point ≫ d.hom := rfl

/-- Precomposing `d.fromSpecValuationSubring` with `Spec` of `d.valuationSubringEquivStalk`
recovers `d.model.fromSpecStalk d.point ≫ d.hom`. -/
@[reassoc (attr := simp, grind =)]
theorem SpecMap_valuationSubringEquivStalk_fromSpecValuationSubring (d : X.PrimeDivisorOver) :
    _root_.AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (d.valuationSubringEquivStalk :
            d.valuationSubring →+* d.model.presheaf.stalk d.point)) ≫
        d.fromSpecValuationSubring =
      d.model.fromSpecStalk d.point ≫ d.hom := by
  rw [fromSpecValuationSubring_def, ← _root_.AlgebraicGeometry.Spec.map_comp_assoc]
  have hcomp :
      CommRingCat.ofHom d.valuationSubringEquivStalk.symm.toRingHom ≫
          CommRingCat.ofHom
            (d.valuationSubringEquivStalk :
              d.valuationSubring →+* d.model.presheaf.stalk d.point) =
        𝟙 (d.model.presheaf.stalk d.point) := by
    ext s; exact d.valuationSubringEquivStalk.apply_symm_apply s
  rw [hcomp, _root_.AlgebraicGeometry.Spec.map_id (d.model.presheaf.stalk d.point)]
  exact Category.id_comp _

/-- The canonical valuation-center morphism `d.fromSpecValuationSubring` maps the closed point of
`Spec (.of d.valuationSubring)` to `d.hom d.point ∈ X`. -/
@[simp, grind =]
theorem fromSpecValuationSubring_closedPoint (d : X.PrimeDivisorOver) :
    d.fromSpecValuationSubring (IsLocalRing.closedPoint d.valuationSubring) =
      d.hom d.point := by
  have : IsLocalHom (CommRingCat.ofHom d.valuationSubringEquivStalk.symm.toRingHom).hom :=
    d.instIsLocalHomValuationSubringEquivStalkSymmToRingHom
  simp only [fromSpecValuationSubring_def, Scheme.Hom.comp_base, TopCat.coe_comp]
  change d.hom (d.model.fromSpecStalk d.point (_root_.AlgebraicGeometry.Spec.map
    (CommRingCat.ofHom d.valuationSubringEquivStalk.symm.toRingHom)
    (IsLocalRing.closedPoint d.valuationSubring))) = d.hom d.point
  rw [Spec_closedPoint (f := CommRingCat.ofHom d.valuationSubringEquivStalk.symm.toRingHom),
    Scheme.fromSpecStalk_closedPoint]

/-- Restricting `d.fromSpecValuationSubring` along the fraction-field generic point
`Spec K(X) ⟶ Spec (.of d.valuationSubring)` recovers the canonical generic-point morphism
`X.fromSpecStalk (genericPoint X) : Spec K(X) ⟶ X`, independently of `d`. -/
@[reassoc (attr := simp, grind =)]
theorem SpecMap_algebraMap_fromSpecValuationSubring (d : X.PrimeDivisorOver) :
    _root_.AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap d.valuationSubring X.functionField)) ≫
        d.fromSpecValuationSubring =
      X.fromSpecStalk (genericPoint X) := by
  rw [fromSpecValuationSubring_def, ← _root_.AlgebraicGeometry.Spec.map_comp_assoc]
  have hring :
      CommRingCat.ofHom d.valuationSubringEquivStalk.symm.toRingHom ≫
          CommRingCat.ofHom (algebraMap d.valuationSubring X.functionField) =
        d.model.presheaf.stalkSpecializes ((genericPoint_spec d.model).specializes trivial) ≫
          inv d.hom.functionFieldMap := by
    ext s; exact d.coe_valuationSubringEquivStalk_symm_apply s
  rw [hring, _root_.AlgebraicGeometry.Spec.map_comp_assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc,
    ← d.hom.SpecMap_functionFieldMap_fromSpecStalk,
    ← _root_.AlgebraicGeometry.Spec.map_comp_assoc, IsIso.hom_inv_id,
    _root_.AlgebraicGeometry.Spec.map_id X.functionField]
  exact Category.id_comp _

/-- On a separated integral scheme `X`, equivalent prime divisors `d₁` and `d₂` over `X` induce
the same valuation-center morphism `Spec (.of d₁.valuationSubring) ⟶ X` along the canonical
subring identification `d₁.valuationSubring ≃+* d₂.valuationSubring`. -/
theorem Equiv.fromSpecValuationSubring_eq [X.IsSeparated] {d₁ d₂ : X.PrimeDivisorOver}
    (h : d₁.Equiv d₂) :
    d₁.fromSpecValuationSubring =
      _root_.AlgebraicGeometry.Spec.map (CommRingCat.ofHom
        (RingEquiv.subringCongr (congrArg ValuationSubring.toSubring h)).symm.toRingHom) ≫
        d₂.fromSpecValuationSubring := by
  let e : d₁.valuationSubring ≃+* d₂.valuationSubring :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring h)
  let ψ₂ : Spec (.of d₁.valuationSubring) ⟶ X :=
    _root_.AlgebraicGeometry.Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
      d₂.fromSpecValuationSubring
  have hψ₂_top :
      _root_.AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom (algebraMap d₁.valuationSubring X.functionField)) ≫ ψ₂ =
        X.fromSpecStalk (genericPoint X) := by
    dsimp only [ψ₂]
    rw [← _root_.AlgebraicGeometry.Spec.map_comp_assoc]
    have hcomp :
        CommRingCat.ofHom e.symm.toRingHom ≫
            CommRingCat.ofHom (algebraMap d₁.valuationSubring X.functionField) =
          CommRingCat.ofHom (algebraMap d₂.valuationSubring X.functionField) := by ext v; rfl
    rw [hcomp, d₂.SpecMap_algebraMap_fromSpecValuationSubring]
  let S : ValuativeCommSq (terminal.from X) :=
    { R := d₁.valuationSubring, K := X.functionField, i₁ := X.fromSpecStalk (genericPoint X)
      i₂ := terminal.from (Spec (.of d₁.valuationSubring))
      commSq := ⟨terminal.hom_ext _ _⟩ }
  have := IsSeparated.valuativeCriterion (terminal.from X) S
  exact congrArg CommSq.LiftStruct.l (Subsingleton.elim (α := S.commSq.LiftStruct)
    ⟨d₁.fromSpecValuationSubring, d₁.SpecMap_algebraMap_fromSpecValuationSubring,
      terminal.hom_ext _ _⟩ ⟨ψ₂, hψ₂_top, terminal.hom_ext _ _⟩)

/-- **Model-independence of divisorial center points**: on a separated integral scheme `X`, two
equivalent prime divisors `d₁` and `d₂` over `X` map their divisorial points to the exact same
point of `X`. -/
theorem Equiv.hom_point_eq [X.IsSeparated] {d₁ d₂ : X.PrimeDivisorOver} (h : d₁.Equiv d₂) :
    d₁.hom d₁.point = d₂.hom d₂.point := by
  set e : d₁.valuationSubring ≃+* d₂.valuationSubring :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring h)
  have hloc : IsLocalHom (CommRingCat.ofHom e.symm.toRingHom).hom := by
    have : IsLocalHom e.symm := isLocalHom_of_ringEquiv e.symm
    exact inferInstanceAs (IsLocalHom (e.symm : d₂.valuationSubring →+* d₁.valuationSubring))
  have hval := congrArg (fun f : Spec (.of d₁.valuationSubring) ⟶ X ↦
    f (IsLocalRing.closedPoint d₁.valuationSubring)) h.fromSpecValuationSubring_eq
  rw [fromSpecValuationSubring_closedPoint] at hval
  refine hval.trans ?_
  change d₂.fromSpecValuationSubring
    (_root_.AlgebraicGeometry.Spec.map (CommRingCat.ofHom e.symm.toRingHom)
      (IsLocalRing.closedPoint d₁.valuationSubring)) = d₂.hom d₂.point
  rw [Spec_closedPoint (f := CommRingCat.ofHom e.symm.toRingHom),
    fromSpecValuationSubring_closedPoint]

/-- **Model-independence of divisorial centers**: on a separated integral scheme `X`, two
equivalent prime divisors `d₁` and `d₂` over `X` have the exact same irreducible closed center
`d₁.center = d₂.center` on `X`. -/
theorem Equiv.center_eq [X.IsSeparated] {d₁ d₂ : X.PrimeDivisorOver} (h : d₁.Equiv d₂) :
    d₁.center = d₂.center := by
  rw [center_def, center_def, h.hom_point_eq]

end CenterInvariance

/-! ### 4. Prime divisor witnesses on the affine line and the cuspidal cubic over `ℚ` -/

section Witnesses

/-- The closed point `(X - a) ∈ Spec ℚ[X]` of the affine line over `ℚ` at `a : ℚ`. -/
noncomputable def affineLineRatPrime (a : ℚ) : Spec (.of ℚ[X]) :=
  ⟨Ideal.span {Polynomial.X - Polynomial.C a},
    (PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C a)).isPrime⟩

/-- Definitional unfolding of `PrimeDivisorOver.affineLineRatPrime a`. -/
theorem affineLineRatPrime_def (a : ℚ) : affineLineRatPrime a =
    ⟨Ideal.span {Polynomial.X - Polynomial.C a},
      (PrincipalIdealRing.isMaximal_of_irreducible
        (Polynomial.irreducible_X_sub_C a)).isPrime⟩ := rfl

/-- The prime ideal corresponding to `PrimeDivisorOver.affineLineRatPrime a` is the principal
ideal generated by `X - C a`. -/
@[simp, grind =] theorem affineLineRatPrime_asIdeal (a : ℚ) :
    (affineLineRatPrime a).asIdeal = Ideal.span {Polynomial.X - Polynomial.C a} := rfl

/-- Each rational point `(X - a) ∈ Spec ℚ[X]` has codimension one (`Order.coheight = 1`). -/
theorem coheight_affineLineRatPrime (a : ℚ) :
    Order.coheight (affineLineRatPrime a) = 1 := by
  rw [← AlgebraicGeometry.idealHeight_eq_coheight (.of ℚ[X]), affineLineRatPrime_asIdeal]
  exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_sub_C_ne_zero a))
    (Polynomial.irreducible_X_sub_C a).not_isUnit

/-- The prime divisor `(Spec ℚ[X], 𝟙, (X - a))` over `Spec ℚ[X]` attached to `a : ℚ`. -/
noncomputable def affineLineRat (a : ℚ) : (Spec (.of ℚ[X])).PrimeDivisorOver :=
  ofCoheightEqOne (𝟙 (Spec (.of ℚ[X]))) (affineLineRatPrime a) (coheight_affineLineRatPrime a)

/-- Definitional unfolding of `PrimeDivisorOver.affineLineRat a`. -/
theorem affineLineRat_def (a : ℚ) :
    affineLineRat a = ofCoheightEqOne (𝟙 (Spec (.of ℚ[X]))) (affineLineRatPrime a)
      (coheight_affineLineRatPrime a) := rfl

/-- The birational model of `PrimeDivisorOver.affineLineRat a` is `Spec (.of ℚ[X])`. -/
@[simp, grind =] theorem affineLineRat_model (a : ℚ) :
    (affineLineRat a).model = Spec (.of ℚ[X]) := rfl

/-- The modification morphism of `PrimeDivisorOver.affineLineRat a` is the identity on
`Spec (.of ℚ[X])`. -/
@[simp, grind =] theorem affineLineRat_hom (a : ℚ) :
    (affineLineRat a).hom = 𝟙 (Spec (.of ℚ[X])) := rfl

/-- The divisorial point of `PrimeDivisorOver.affineLineRat a` is `affineLineRatPrime a`. -/
@[simp, grind =] theorem affineLineRat_point (a : ℚ) :
    (affineLineRat a).point = affineLineRatPrime a := rfl

/-- `PrimeDivisorOver.affineLineRat a` is not exceptional over `Spec ℚ[X]`. -/
theorem not_isExceptional_affineLineRat (a : ℚ) : ¬ (affineLineRat a).IsExceptional := by
  dsimp only [affineLineRat, ofCoheightEqOne, IsExceptional]
  rw [Scheme.Hom.exceptionalLocus_eq_empty_of_isIso]
  exact Set.notMem_empty _

/-- The center of `PrimeDivisorOver.affineLineRat a` is `{affineLineRatPrime a}`. -/
@[simp, grind =]
theorem center_affineLineRat (a : ℚ) : (affineLineRat a).center = {affineLineRatPrime a} := by
  change closure {affineLineRatPrime a} = {affineLineRatPrime a}
  exact ((PrimeSpectrum.isClosed_singleton_iff_isMaximal (affineLineRatPrime a)).mpr
    (PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C a))).closure_eq

/-- The center of `PrimeDivisorOver.affineLineRat a` is a proper subset of `Spec ℚ[X]`. -/
theorem center_affineLineRat_ne_univ (a : ℚ) : (affineLineRat a).center ≠ Set.univ := by
  intro hall
  let p₀ : Spec (.of ℚ[X]) := (⊥ : PrimeSpectrum ℚ[X])
  have hbot : p₀ ∈ (affineLineRat a).center := hall ▸ Set.mem_univ p₀
  rw [center_affineLineRat, Set.mem_singleton_iff] at hbot
  have hId : (⊥ : Ideal ℚ[X]) = Ideal.span {Polynomial.X - Polynomial.C a} :=
    congrArg PrimeSpectrum.asIdeal hbot
  exact Polynomial.X_sub_C_ne_zero a
    (Ideal.mem_bot.mp (hId.symm ▸ Ideal.mem_span_singleton_self _))

/-- Two affine-line prime divisors `affineLineRat a` and `affineLineRat b` over `Spec ℚ[X]` are
equivalent if and only if `a = b`. -/
theorem affineLineRat_equiv_iff {a b : ℚ} :
    (affineLineRat a).Equiv (affineLineRat b) ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Equiv.refl _⟩
  have hpt : affineLineRatPrime a = affineLineRatPrime b := h.hom_point_eq
  have hmem : Polynomial.X - Polynomial.C a ∈ (affineLineRatPrime b).asIdeal := by
    rw [← hpt, affineLineRatPrime_asIdeal]; exact Ideal.mem_span_singleton_self _
  rw [affineLineRatPrime_asIdeal, Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, hq⟩
  have hev := congrArg (Polynomial.eval b) hq
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul,
    sub_self, zero_mul, sub_eq_zero] at hev
  exact hev.symm

/-- `PrimeDivisorOver.affineLineRat 0` and `PrimeDivisorOver.affineLineRat 1` are inequivalent
prime divisors over `Spec ℚ[X]`. -/
theorem not_equiv_affineLineRat_zero_one : ¬ (affineLineRat 0).Equiv (affineLineRat 1) :=
  mt affineLineRat_equiv_iff.mp zero_ne_one

/-- The quotient of prime divisors over `Spec ℚ[X]` by divisorial valuation equivalence is
nontrivial. -/
scoped instance instNontrivialQuotientAffineLineRat :
    Nontrivial (Quotient (instSetoid (X := Spec (.of ℚ[X])))) :=
  ⟨⟨Quotient.mk instSetoid (affineLineRat 0), Quotient.mk instSetoid (affineLineRat 1),
    fun h ↦ not_equiv_affineLineRat_zero_one (Quotient.exact h)⟩⟩

/-- On any integral scheme `X`, the stalk at the generic point is the function field and therefore
is not a discrete valuation ring. -/
theorem not_isDiscreteValuationRing_stalk_genericPoint (X : Scheme.{u}) [IsIntegral X] :
    ¬ IsDiscreteValuationRing (X.presheaf.stalk (genericPoint X)) :=
  fun _ ↦ IsDiscreteValuationRing.not_isField (X.presheaf.stalk (genericPoint X))
    (Field.toIsField X.functionField)

/-- The stalk at `(0) ∈ Spec ℚ[X]` is a field and hence not a discrete valuation ring. -/
theorem not_isDiscreteValuationRing_stalk_genericPoint_affineLineRat :
    ¬ IsDiscreteValuationRing
      ((Spec (.of ℚ[X])).presheaf.stalk (genericPoint (Spec (.of ℚ[X])))) :=
  not_isDiscreteValuationRing_stalk_genericPoint (Spec (.of ℚ[X]))

/-- There exist a `Nontrivial` separated integral scheme `X` and a prime divisor `d` over `X` that
is not exceptional (`¬ d.IsExceptional`). -/
theorem exists_not_isExceptional :
    ∃ (X : Scheme.{0}) (_ : IsIntegral X) (_ : X.IsSeparated) (_ : Nontrivial X)
      (d : X.PrimeDivisorOver), ¬ d.IsExceptional := by
  let p₀ : Spec (.of ℚ[X]) := (⊥ : PrimeSpectrum ℚ[X])
  have hNontriv : Nontrivial (Spec (.of ℚ[X])) := ⟨⟨p₀, affineLineRatPrime 0, fun h ↦ by
    have hId : (⊥ : Ideal ℚ[X]) = Ideal.span {Polynomial.X - Polynomial.C 0} :=
      congrArg PrimeSpectrum.asIdeal h
    exact Polynomial.X_sub_C_ne_zero (0 : ℚ)
      (Ideal.mem_bot.mp (hId.symm ▸ Ideal.mem_span_singleton_self _))⟩⟩
  exact ⟨Spec (.of ℚ[X]), inferInstance, inferInstance, hNontriv, affineLineRat 0,
    not_isExceptional_affineLineRat 0⟩

/-! #### Exceptional prime divisor witness on the normalization of the rational cuspidal cubic -/

private noncomputable def cuspSubringRat : Subring ℚ[X] where
  carrier := { f : ℚ[X] | f.coeff 1 = 0 }
  mul_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    have hant : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
    rw [Polynomial.coeff_mul, hant]; simp [hf, hg]
  one_mem' := by simp [Polynomial.coeff_one]
  add_mem' hf hg := by
    simpa only [Set.mem_ofPred_eq, Polynomial.coeff_add, add_zero] using congrArg₂ (· + ·) hf hg
  zero_mem' := Polynomial.coeff_zero 1
  neg_mem' hf := by simpa only [Set.mem_ofPred_eq, Polynomial.coeff_neg, neg_eq_zero] using hf

private lemma x_sq_mem_cuspSubringRat : (Polynomial.X ^ 2 : ℚ[X]) ∈ cuspSubringRat := by
  change (Polynomial.X ^ 2 : ℚ[X]).coeff 1 = 0; simp [Polynomial.coeff_X_pow]

private lemma mul_x_sq_mem_cuspSubringRat (f : ℚ[X]) :
    Polynomial.X ^ 2 * f ∈ cuspSubringRat := by
  change (Polynomial.X ^ 2 * f).coeff 1 = 0; rw [Polynomial.coeff_X_pow_mul']; simp

private noncomputable def cuspNormHom : Spec (.of ℚ[X]) ⟶ Spec (.of cuspSubringRat) :=
  _root_.AlgebraicGeometry.Spec.map (CommRingCat.ofHom cuspSubringRat.subtype)

private lemma isProper_cuspNormHom : IsProper cuspNormHom := by
  have hfin : Module.Finite cuspSubringRat ℚ[X] := by
    refine ⟨⟨{1, Polynomial.X}, eq_top_iff.mpr fun f _ ↦ ?_⟩⟩
    let c : cuspSubringRat := ⟨Polynomial.C (f.coeff 1), by
      change (Polynomial.C (f.coeff 1)).coeff 1 = 0; simp⟩
    let r₀ : cuspSubringRat := ⟨f - Polynomial.C (f.coeff 1) * Polynomial.X, by
      change (f - Polynomial.C (f.coeff 1) * Polynomial.X).coeff 1 = 0; simp⟩
    have hdecomp : f = r₀ • (1 : ℚ[X]) + c • Polynomial.X := by
      change f = (f - Polynomial.C (f.coeff 1) * Polynomial.X) * 1 +
        Polynomial.C (f.coeff 1) * Polynomial.X; ring
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ r₀ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ c (Submodule.subset_span (by simp)))
  have : IsFinite cuspNormHom := by rw [cuspNormHom, IsFinite.SpecMap_iff]; exact hfin
  infer_instance

private lemma isIso_cuspNormHom_restrict_basicOpen :
    let s : cuspSubringRat := ⟨Polynomial.X ^ 2, x_sq_mem_cuspSubringRat⟩
    IsIso (cuspNormHom ∣_ (PrimeSpectrum.basicOpen s : (Spec (.of cuspSubringRat)).Opens)) := by
  intro s
  have hs_eq : cuspSubringRat.subtype s = (Polynomial.X ^ 2 : ℚ[X]) := rfl
  have hs_ne : cuspSubringRat.subtype s ≠ 0 := pow_ne_zero 2 (Polynomial.X_ne_zero (R := ℚ))
  have hbij : Function.Bijective (Localization.awayMap cuspSubringRat.subtype s) := by
    refine ⟨fun z₁ z₂ hz ↦ ?_, fun z ↦ ?_⟩
    · rw [← sub_eq_zero, ← map_sub] at hz
      obtain ⟨⟨r, _, k, rfl⟩, hrk⟩ := IsLocalization.surj (Submonoid.powers s) (z₁ - z₂)
      have hmap := congrArg (Localization.awayMap cuspSubringRat.subtype s) hrk
      rw [map_mul, hz, zero_mul, Localization.awayMap, IsLocalization.Away.map,
        IsLocalization.map_eq] at hmap
      have hinj := IsLocalization.injective (Localization.Away (cuspSubringRat.subtype s))
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hs_ne))
      have hr0 : r = 0 := Subtype.ext ((map_eq_zero_iff _ hinj).mp hmap.symm)
      have hunit : IsUnit (algebraMap cuspSubringRat (Localization.Away s) (s ^ k)) :=
        map_pow (algebraMap cuspSubringRat (Localization.Away s)) s k ▸
          (IsLocalization.Away.algebraMap_isUnit s).pow k
      exact sub_eq_zero.mp (hunit.mul_left_eq_zero.mp (by rw [hrk, hr0, map_zero]))
    · obtain ⟨⟨f, _, k, rfl⟩, hfk⟩ :=
        IsLocalization.surj (Submonoid.powers (cuspSubringRat.subtype s)) z
      let r : cuspSubringRat := ⟨Polynomial.X ^ 2 * f, mul_x_sq_mem_cuspSubringRat f⟩
      let sk1 : Submonoid.powers s := Subtype.mk (s ^ (k + 1)) ⟨k + 1, rfl⟩
      refine ⟨IsLocalization.mk' (Localization.Away s) r sk1, ?_⟩
      rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk']
      refine IsLocalization.mk'_eq_iff_eq_mul.mpr ?_
      calc
        algebraMap ℚ[X] (Localization.Away (cuspSubringRat.subtype s)) (r : ℚ[X])
            = (z * algebraMap ℚ[X] _ ((cuspSubringRat.subtype s) ^ k)) *
                algebraMap ℚ[X] _ (cuspSubringRat.subtype s) := by
              rw [hfk, ← map_mul, hs_eq]; exact congrArg (algebraMap ℚ[X] _) (mul_comm _ _)
        _ = z * algebraMap ℚ[X] _ (cuspSubringRat.subtype sk1.1) := by
              change _ = z * algebraMap ℚ[X] _ (cuspSubringRat.subtype (s ^ (k + 1)))
              rw [mul_assoc, ← map_mul, ← pow_succ, ← map_pow]
  have : IsIso (CommRingCat.ofHom (Localization.awayMap cuspSubringRat.subtype s)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  exact (MorphismProperty.isomorphisms.iff _).mp <|
    ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (SpecMapRestrictBasicOpenIso (CommRingCat.ofHom cuspSubringRat.subtype) s)).mpr
      ((MorphismProperty.isomorphisms.iff _).mpr inferInstance)

/-- Over `ℚ`, there exist a `Nontrivial` separated integral scheme `X` and a prime divisor `d`
over `X` that is exceptional (`d.IsExceptional`), realized at the origin above the rational
cuspidal cubic `Spec ℚ[X², X³]`. -/
theorem exists_isExceptional :
    ∃ (X : Scheme.{0}) (_ : IsIntegral X) (_ : X.IsSeparated) (_ : Nontrivial X)
      (d : X.PrimeDivisorOver), d.IsExceptional := by
  let s : cuspSubringRat := ⟨Polynomial.X ^ 2, x_sq_mem_cuspSubringRat⟩
  have hs_ne : s ≠ 0 := fun h ↦
    pow_ne_zero 2 (Polynomial.X_ne_zero (R := ℚ)) (congrArg Subtype.val h)
  let U : (Spec (.of cuspSubringRat)).Opens := PrimeSpectrum.basicOpen s
  have := isProper_cuspNormHom
  have hU_dense : Dense (U : Set (Spec (.of cuspSubringRat))) :=
    U.isOpen.dense ⟨(⊥ : PrimeSpectrum cuspSubringRat), fun h ↦ hs_ne (Ideal.mem_bot.mp h)⟩
  have hpre_dense : Dense (cuspNormHom ⁻¹ᵁ U : Set (Spec (.of ℚ[X]))) :=
    (cuspNormHom ⁻¹ᵁ U).isOpen.dense ⟨(⊥ : PrimeSpectrum ℚ[X]), fun h ↦
      pow_ne_zero 2 (Polynomial.X_ne_zero (R := ℚ)) (Ideal.mem_bot.mp h)⟩
  have : IsBirational cuspNormHom :=
    ⟨⟨U, hU_dense, hpre_dense, isIso_cuspNormHom_restrict_basicOpen⟩⟩
  have : IsModification cuspNormHom := IsBirational.isModification cuspNormHom
  let d : (Spec (.of cuspSubringRat)).PrimeDivisorOver :=
    ofCoheightEqOne cuspNormHom (affineLineRatPrime 0) (coheight_affineLineRatPrime 0)
  let q₀ : Spec (.of cuspSubringRat) := cuspNormHom (affineLineRatPrime 0)
  have hq₀_max : q₀.asIdeal.IsMaximal := by
    let ev0 : cuspSubringRat →+* ℚ := (Polynomial.evalRingHom 0).comp cuspSubringRat.subtype
    have hev0_surj : Function.Surjective ev0 := fun c ↦
      ⟨⟨Polynomial.C c, by change (Polynomial.C c).coeff 1 = 0; simp⟩, by simp [ev0]⟩
    have hker : RingHom.ker ev0 = q₀.asIdeal := by
      ext r
      change Polynomial.eval 0 (r : ℚ[X]) = 0 ↔
        (r : ℚ[X]) ∈ Ideal.span {Polynomial.X - Polynomial.C 0}
      rw [map_zero, sub_zero, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
        Polynomial.eval_eq_sum_range]
      constructor <;> intro h <;>
        simpa [Finset.sum_range_succ', zero_pow (Nat.succ_ne_zero _)] using h
    exact hker ▸ RingHom.ker_isMaximal_of_surjective ev0 hev0_surj
  have hNontriv : Nontrivial (Spec (.of cuspSubringRat)) := by
    let q_bot : Spec (.of cuspSubringRat) := (⊥ : PrimeSpectrum cuspSubringRat)
    refine ⟨⟨q_bot, q₀, fun h ↦ hs_ne ?_⟩⟩
    have hId : (⊥ : Ideal cuspSubringRat) = q₀.asIdeal := congrArg PrimeSpectrum.asIdeal h
    have hs_mem : s ∈ q₀.asIdeal := by
      change (Polynomial.X ^ 2 : ℚ[X]) ∈ Ideal.span {Polynomial.X - Polynomial.C 0}
      rw [map_zero, sub_zero, Ideal.mem_span_singleton]
      exact ⟨Polynomial.X, by ring⟩
    exact Ideal.mem_bot.mp (hId.symm ▸ hs_mem)
  refine ⟨Spec (.of cuspSubringRat), inferInstance, inferInstance, hNontriv, d, ?_⟩
  rw [isExceptional_iff]
  change q₀ ∉ cuspNormHom.maxIsoOpen
  intro hq₀_mem
  have hDs_le : U ≤ cuspNormHom.maxIsoOpen :=
    cuspNormHom.le_maxIsoOpen_iff.mpr isIso_cuspNormHom_restrict_basicOpen
  have hmax_top : cuspNormHom.maxIsoOpen = ⊤ := by
    rw [eq_top_iff]
    intro q _
    by_cases hqs : s ∈ q.asIdeal
    · have hle : q₀.asIdeal ≤ q.asIdeal := by
        intro r hr
        have hr' : (r : ℚ[X]) ∈ Ideal.span {Polynomial.X - Polynomial.C 0} := hr
        rw [map_zero, sub_zero, Ideal.mem_span_singleton] at hr'
        rcases hr' with ⟨g, hg⟩
        have h1 : (r : ℚ[X]).coeff 1 = 0 := r.2
        rw [hg, Polynomial.coeff_X_mul] at h1
        rcases Polynomial.X_dvd_iff.mpr h1 with ⟨t, rfl⟩
        have hr_sq :
            r ^ 2 = s * ⟨Polynomial.X ^ 2 * t ^ 2, mul_x_sq_mem_cuspSubringRat (t ^ 2)⟩ :=
          Subtype.ext <| by
            change (r : ℚ[X]) ^ 2 = Polynomial.X ^ 2 * (Polynomial.X ^ 2 * t ^ 2)
            rw [hg]
            ring
        exact q.isPrime.mem_of_pow_mem 2 (hr_sq ▸ q.asIdeal.mul_mem_right _ hqs)
      exact PrimeSpectrum.ext (hq₀_max.eq_of_le q.isPrime.ne_top hle).symm ▸ hq₀_mem
    · exact hDs_le hqs
  have hiso_cusp : IsIso cuspNormHom := cuspNormHom.maxIsoOpen_eq_top_iff.mp hmax_top
  obtain ⟨r, hr⟩ := (isIso_SpecMap_iff.mp hiso_cusp).2 Polynomial.X
  have h1 : (Polynomial.X : ℚ[X]).coeff 1 = 0 := hr ▸ r.2
  simp at h1

end Witnesses

end PrimeDivisorOver

end AlgebraicGeometry.Scheme

end
