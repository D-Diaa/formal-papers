module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NodalReduction
public import TauCeti.AlgebraicGeometry.DualNumber

import PaperLib.AlgebraicGeometry.Curves.ArithmeticCurve.ValuationFiber
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.ProjectiveLine
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Fiber

/-!
# Fiberwise Smoothness, Smooth Proper Curve Families, and Good Reduction

This module establishes residue-field and two-fiber criteria for smooth morphisms of relative
dimension $n$, develops smooth proper curve families
(`PaperLib.AlgebraicGeometry.SmoothProperCurveFamily`), valuation-ring curve reduction
(`PaperLib.AlgebraicGeometry.IsProperValuationCurve`,
`PaperLib.AlgebraicGeometry.HasGoodCurveReduction`), and intrinsic good reduction
`PaperLib.AlgebraicGeometry.HasGoodReduction` over discrete valuation rings, including tower and
finite-extension base change (`PaperLib.AlgebraicGeometry.Model.baseChangeOfTower`,
`PaperLib.AlgebraicGeometry.HasGoodReduction.of_tower`,
`PaperLib.AlgebraicGeometry.HasGoodReduction.baseChange`), genus-zero unconditional and quadratic
potential good reduction, and examples on $\mathbb{P}^1_R$, $\mathbb{A}^1_R = \mathrm{Spec}(R[X])$,
$F[\![X]\!]$, and $\mathrm{Spec}(K[\varepsilon])$.

## Main declarations

* `PaperLib.AlgebraicGeometry.SmoothOfRelativeDimension.of_fiberToSpecResidueField`,
  `PaperLib.AlgebraicGeometry.smoothOfRelativeDimension_iff_flat_and_fiberToSpecResidueField`,
  `PaperLib.AlgebraicGeometry.smoothOfRelativeDimension_iff_genericFiber_and_specialFiber`,
  `PaperLib.AlgebraicGeometry.Model.smoothOfRelativeDimension_toBase_iff`: fiberwise and two-fiber
  criteria.
* `PaperLib.AlgebraicGeometry.SmoothProperCurveFamily`,
  `PaperLib.AlgebraicGeometry.IsProperValuationCurve`,
  `PaperLib.AlgebraicGeometry.HasGoodCurveReduction`,
  `PaperLib.AlgebraicGeometry.smoothProperCurveFamily_iff_flat_and_hasGoodCurveReduction`: smooth
  proper curve families and good curve reduction over local integral domains.
* `PaperLib.AlgebraicGeometry.Model.baseChangeOfTower`,
  `PaperLib.AlgebraicGeometry.Model.baseChangeOfTowerGenericFiberIso`,
  `PaperLib.AlgebraicGeometry.Model.isProper_baseChangeOfTower`,
  `PaperLib.AlgebraicGeometry.HasGoodReduction`,
  `PaperLib.AlgebraicGeometry.HasGoodReduction.hasNodalReduction`,
  `PaperLib.AlgebraicGeometry.HasGoodReduction.of_tower`,
  `PaperLib.AlgebraicGeometry.HasGoodReduction.baseChange`,
  `PaperLib.AlgebraicGeometry.hasGoodReduction_iff_exists_specialFiber`: model base change, good
  reduction, special-fiber detection, and extension persistence.
* `PaperLib.AlgebraicGeometry.specPolynomialIsoAffineLine`,
  `PaperLib.AlgebraicGeometry.HasGoodReduction.projectiveLine`,
  `PaperLib.AlgebraicGeometry.HasGoodReduction.of_genus_eq_zero_of_divisor_degree_eq_one`,
  `PaperLib.AlgebraicGeometry.HasGoodReduction.exists_finrank_le_two_of_genus_eq_zero`,
  `PaperLib.AlgebraicGeometry.not_hasGoodReduction_of_not_smoothOfRelativeDimension`,
  `PaperLib.AlgebraicGeometry.not_hasGoodReduction_dualNumber`: genus-zero good reduction and curve
  examples.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open IsLocalRing (ResidueField)
open Module (finrank)
open scoped Polynomial PowerSeries PaperLib.AlgebraicGeometry.projectiveLine

universe u

namespace PaperLib.AlgebraicGeometry

/-! ### Fiberwise and two-fiber criteria for smooth relative dimension -/

/-- A flat morphism of schemes locally of finite presentation whose residue-field fibers `f.fiber y
⟶ Spec κ(y)` are smooth of relative dimension `n` is smooth of relative dimension `n`. -/
theorem SmoothOfRelativeDimension.of_fiberToSpecResidueField {n : ℕ} {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Flat f] [LocallyOfFinitePresentation f]
    (h : ∀ y, SmoothOfRelativeDimension n (f.fiberToSpecResidueField y)) :
    SmoothOfRelativeDimension n f := by
  have hsm : Smooth f := Smooth.of_smooth_fiberToSpecResidueField f fun y ↦ (h y).smooth
  have : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension n f :=
    .of_fiberToSpecResidueField f fun y ↦ by have := h y; infer_instance
  exact (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
    f).mpr ⟨hsm, inferInstance⟩

/-- A morphism of schemes is smooth if and only if it is flat and locally of finite presentation and
every residue-field fiber `f.fiber y ⟶ Spec κ(y)` is smooth. -/
theorem smooth_iff_flat_and_fiberToSpecResidueField {X Y : Scheme.{u}} (f : X ⟶ Y) : Smooth f ↔
    Flat f ∧ LocallyOfFinitePresentation f ∧ ∀ y, Smooth (f.fiberToSpecResidueField y) :=
  ⟨fun hf ↦ ⟨inferInstance, inferInstance,
      fun _ ↦ MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) hf⟩,
    fun ⟨_, _, h⟩ ↦ Smooth.of_smooth_fiberToSpecResidueField f h⟩

/-- A morphism of schemes is smooth of relative dimension `n` if and only if it is flat and locally
of finite presentation and every residue-field fiber `f.fiber y ⟶ Spec κ(y)` is smooth of relative
dimension `n`. -/
theorem smoothOfRelativeDimension_iff_flat_and_fiberToSpecResidueField {n : ℕ} {X Y : Scheme.{u}}
    (f : X ⟶ Y) : SmoothOfRelativeDimension n f ↔ Flat f ∧ LocallyOfFinitePresentation f ∧
      ∀ y, SmoothOfRelativeDimension n (f.fiberToSpecResidueField y) :=
  ⟨fun hf ↦ have := hf.smooth; ⟨inferInstance, inferInstance,
      fun _ ↦ MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) hf⟩,
    fun ⟨_, _, h⟩ ↦ SmoothOfRelativeDimension.of_fiberToSpecResidueField f h⟩

section DimensionLEOne
variable {R : CommRingCat.{u}} [IsLocalRing R] [IsDomain R] [Ring.DimensionLEOne R] (K : Type u)
  [CommRing K] [Algebra R K] [IsFractionRing R K] {X : Scheme.{u}} (toBase : X ⟶ Spec R)

/-- Over a local integral domain `R` of Krull dimension at most one with fraction ring `K`, a
morphism `X ⟶ Spec R` is smooth if and only if it is flat and locally of finite presentation and
both its generic fiber over `K` and its special fiber over the residue field of `R` are smooth. -/
theorem smooth_iff_genericFiber_and_specialFiber : Smooth toBase ↔ Flat toBase ∧
    LocallyOfFinitePresentation toBase ∧ Smooth (genericFiber R K toBase).hom ∧
      Smooth (specialFiber R toBase).hom := by
  have : MorphismProperty.RespectsIso @Smooth.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [smooth_iff_flat_and_fiberToSpecResidueField,
    forall_fiberToSpecResidueField_iff K toBase @Smooth]

/-- Over a local integral domain `R` of Krull dimension at most one with fraction ring `K`, a
morphism `X ⟶ Spec R` is smooth of relative dimension `n` if and only if it is flat and locally of
finite presentation and both its generic fiber over `K` and its special fiber over the residue field
of `R` are smooth of relative dimension `n`. -/
theorem smoothOfRelativeDimension_iff_genericFiber_and_specialFiber {n : ℕ} :
    SmoothOfRelativeDimension n toBase ↔ Flat toBase ∧ LocallyOfFinitePresentation toBase ∧
      SmoothOfRelativeDimension n (genericFiber R K toBase).hom ∧
      SmoothOfRelativeDimension n (specialFiber R toBase).hom := by
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{u} n) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [smoothOfRelativeDimension_iff_flat_and_fiberToSpecResidueField,
    forall_fiberToSpecResidueField_iff K toBase (@SmoothOfRelativeDimension n)]
end DimensionLEOne

namespace Model
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}

/-- The structure morphism of a flat finitely presented model over a discrete valuation ring is
smooth if and only if the prescribed generic scheme over `K` and the special fiber over the residue
field are smooth. -/
theorem smooth_toBase_iff (M : TauCeti.Model R K C toK) : Smooth M.toBase ↔
    Smooth toK ∧ Smooth (specialFiber R M.toBase).hom := by
  have : MorphismProperty.RespectsIso @Smooth.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [smooth_iff_genericFiber_and_specialFiber (R := .of R) K,
    MorphismProperty.over_iso_iff @Smooth M.genericFiberIso]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨M.flat, M.locallyOfFinitePresentation, h⟩⟩

/-- The structure morphism of a flat finitely presented model over a discrete valuation ring is
smooth of relative dimension `n` if and only if the prescribed generic scheme over `K` and the
special fiber over the residue field are smooth of relative dimension `n`. -/
theorem smoothOfRelativeDimension_toBase_iff {n : ℕ} (M : TauCeti.Model R K C toK) :
    SmoothOfRelativeDimension n M.toBase ↔ SmoothOfRelativeDimension n toK ∧
      SmoothOfRelativeDimension n (specialFiber R M.toBase).hom := by
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{u} n) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [smoothOfRelativeDimension_iff_genericFiber_and_specialFiber
    (R := .of R) K, MorphismProperty.over_iso_iff (@SmoothOfRelativeDimension n) M.genericFiberIso]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨M.flat, M.locallyOfFinitePresentation, h⟩⟩
end Model

/-! ### Smooth proper curve families -/

/-- A morphism of schemes `f : X ⟶ S` is a smooth proper curve family if it is proper, smooth of
relative dimension one, and has geometrically connected fibers. -/
class SmoothProperCurveFamily {X S : Scheme.{u}} (f : X ⟶ S) : Prop where
  /-- The morphism `f` is proper. -/
  toIsProper : IsProper f := by infer_instance
  /-- The morphism `f` has geometrically connected fibers. -/
  toGeometricallyConnected : GeometricallyConnected f := by infer_instance
  /-- The morphism `f` is smooth of relative dimension one. -/
  toSmoothOfRelativeDimension : SmoothOfRelativeDimension 1 f := by infer_instance

attribute [scoped instance]
  SmoothProperCurveFamily.toIsProper
  SmoothProperCurveFamily.toGeometricallyConnected
  SmoothProperCurveFamily.toSmoothOfRelativeDimension

/-- A morphism of schemes `f : X ⟶ S` is a smooth proper curve family if and only if it is proper,
has geometrically connected fibers, and is smooth of relative dimension one. -/
@[grind =] theorem smoothProperCurveFamily_iff {X S : Scheme.{u}} (f : X ⟶ S) :
    SmoothProperCurveFamily f ↔
      IsProper f ∧ GeometricallyConnected f ∧ SmoothOfRelativeDimension 1 f :=
  ⟨fun h ↦ ⟨h.toIsProper, h.toGeometricallyConnected, h.toSmoothOfRelativeDimension⟩,
    fun ⟨hp, hc, hs⟩ ↦
      { toIsProper := hp, toGeometricallyConnected := hc, toSmoothOfRelativeDimension := hs }⟩

namespace SmoothProperCurveFamily
variable {X Y Z S : Scheme.{u}}

/-- Every smooth proper curve family is a smooth morphism. -/
scoped instance smooth (f : X ⟶ S) [SmoothProperCurveFamily f] :
    Smooth f :=
  _root_.AlgebraicGeometry.SmoothOfRelativeDimension.smooth 1 f

/-- Every smooth proper curve family is flat. -/
scoped instance flat (f : X ⟶ S) [SmoothProperCurveFamily f] :
    Flat f := inferInstance

/-- Every smooth proper curve family is locally of finite presentation. -/
scoped instance locallyOfFinitePresentation (f : X ⟶ S)
    [SmoothProperCurveFamily f] : LocallyOfFinitePresentation f := inferInstance

/-- Every smooth proper curve family is a prestable family of curves. -/
scoped instance prestableFamily (f : X ⟶ S)
    [SmoothProperCurveFamily f] : PrestableFamily f := .of_smooth f

/-- Every smooth proper curve family is a family of curves. -/
scoped instance familyOfCurves (f : X ⟶ S)
    [SmoothProperCurveFamily f] : FamilyOfCurves f := inferInstance

/-- Every smooth proper curve family is geometrically integral. -/
scoped instance geometricallyIntegral (f : X ⟶ S)
    [SmoothProperCurveFamily f] : GeometricallyIntegral f := inferInstance

/-- Smooth proper curve families are stable under arbitrary base change. -/
instance isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange @SmoothProperCurveFamily.{u} where
  of_isPullback h hf := have := hf; {
    toIsProper := MorphismProperty.of_isPullback (P := @IsProper) h inferInstance
    toGeometricallyConnected :=
      MorphismProperty.of_isPullback (P := @GeometricallyConnected) h inferInstance
    toSmoothOfRelativeDimension :=
      MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) h inferInstance }

/-- Smooth proper curve families are invariant under arrow isomorphisms. -/
instance respectsIso : MorphismProperty.RespectsIso @SmoothProperCurveFamily.{u} :=
  MorphismProperty.IsStableUnderBaseChange.respectsIso

/-- Being a smooth proper curve family is Zariski-local on the target. -/
instance isZariskiLocalAtTarget : IsZariskiLocalAtTarget @SmoothProperCurveFamily.{u} := by
  have : IsZariskiLocalAtTarget @GeometricallyConnected.{u} := by
    rw [GeometricallyConnected.eq_geometrically]; infer_instance
  have := HasRingHomProperty.instIsZariskiLocalAtTarget (@SmoothOfRelativeDimension 1)
  refine .mk' (fun f U hf ↦
    MorphismProperty.of_isPullback (P := @SmoothProperCurveFamily)
      (isPullback_morphismRestrict f U).flip hf) fun _ _ U hU hf ↦
    { toIsProper := IsZariskiLocalAtTarget.of_iSup_eq_top U hU fun i ↦ (hf i).toIsProper
      toGeometricallyConnected :=
        IsZariskiLocalAtTarget.of_iSup_eq_top U hU fun i ↦ (hf i).toGeometricallyConnected
      toSmoothOfRelativeDimension :=
        IsZariskiLocalAtTarget.of_iSup_eq_top U hU fun i ↦ (hf i).toSmoothOfRelativeDimension }

/-- Pulling back a smooth proper curve family along any pullback square yields a smooth proper curve
family. -/
theorem of_isPullback {P : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) [SmoothProperCurveFamily f] : SmoothProperCurveFamily snd :=
  MorphismProperty.of_isPullback (P := @SmoothProperCurveFamily) h inferInstance

/-- Second projection of a pullback of a smooth proper curve family. -/
instance pullback_snd (f : X ⟶ Z) (g : Y ⟶ Z) [SmoothProperCurveFamily f] :
    SmoothProperCurveFamily (pullback.snd f g) := of_isPullback (.of_hasPullback f g)

/-- First projection of a pullback of a smooth proper curve family. -/
instance pullback_fst (f : X ⟶ Z) (g : Y ⟶ Z) [SmoothProperCurveFamily g] :
    SmoothProperCurveFamily (pullback.fst f g) := of_isPullback (IsPullback.of_hasPullback f g).flip

/-- Restriction of a smooth proper curve family to an open subscheme of the base. -/
instance morphismRestrict (f : X ⟶ S) (U : S.Opens) [SmoothProperCurveFamily f] :
    SmoothProperCurveFamily (f ∣_ U) := of_isPullback (isPullback_morphismRestrict f U).flip

/-- Residue-field fiber of a smooth proper curve family. -/
instance fiberToSpecResidueField (f : X ⟶ S) (s : S) [SmoothProperCurveFamily f] :
    SmoothProperCurveFamily (f.fiberToSpecResidueField s) :=
  inferInstanceAs (SmoothProperCurveFamily (pullback.snd _ _))

section FieldBase
variable {k : Type u} [Field k]

/-- The total space of a smooth proper curve family over a field `k` is an integral scheme. -/
theorem isIntegral (f : X ⟶ Spec (.of k)) [SmoothProperCurveFamily f] : IsIntegral X :=
  GeometricallyIntegral.isIntegral_of_subsingleton f

/-- Over a field `k`, the total space of a smooth proper curve family is an integral proper curve of
Krull dimension one over `k`. -/
theorem isCurveOver [X.Over (Spec (.of k))] [SmoothProperCurveFamily (X ↘ Spec (.of k))] :
    X.IsCurveOver k := by
  have := isIntegral (X ↘ Spec (.of k)); exact Scheme.IsCurveOver.of_smooth k X

/-- The total space of a smooth proper curve family over a field `k` has Krull dimension one. -/
theorem topologicalKrullDim_eq_one (f : X ⟶ Spec (.of k)) [SmoothProperCurveFamily f] :
    topologicalKrullDim X = 1 := by
  let _ : X.Over (Spec (.of k)) := ⟨f⟩
  have : SmoothProperCurveFamily (X ↘ Spec (.of k)) := ‹SmoothProperCurveFamily f›
  exact (isCurveOver (k := k) (X := X)).topologicalKrullDim_eq_one

/-- Irreducible components of a smooth proper curve family over a field `k` equal `{Set.univ}`. -/
theorem irreducibleComponents_eq_singleton_univ (f : X ⟶ Spec (.of k)) [SmoothProperCurveFamily f] :
    irreducibleComponents X = {Set.univ} := by
  have := isIntegral f; exact irreducibleComponents_eq_singleton

/-- Unique irreducible component (`Set.univ`) of a smooth proper curve family over a field `k`. -/
@[instance_reducible] def uniqueIrreducibleComponents (f : X ⟶ Spec (.of k))
    [SmoothProperCurveFamily f] :
    Unique (irreducibleComponents X) where
  default := ⟨Set.univ, by simp [irreducibleComponents_eq_singleton_univ f]⟩
  uniq c := Subtype.ext (by simpa [irreducibleComponents_eq_singleton_univ f] using c.2)

/-- Every irreducible component of a smooth proper curve family over `k` equals `Set.univ`. -/
theorem coe_irreducibleComponent_eq_univ (f : X ⟶ Spec (.of k)) [SmoothProperCurveFamily f]
    (c : irreducibleComponents X) : (c : Set X) = Set.univ :=
  congrArg Subtype.val ((uniqueIrreducibleComponents f).uniq c)
end FieldBase
end SmoothProperCurveFamily

open scoped SmoothProperCurveFamily

section DimensionLEOneCurveFamily
variable {R : CommRingCat.{u}} [IsLocalRing R] [IsDomain R] [Ring.DimensionLEOne R] (K : Type u)
  [CommRing K] [Algebra R K] [IsFractionRing R K] {X : Scheme.{u}} (toBase : X ⟶ Spec R)

/-- Over a local integral domain `R` of Krull dimension at most one with fraction ring `K`, a
morphism `X ⟶ Spec R` is a smooth proper curve family if and only if it is proper, flat, and locally
of finite presentation and both its generic fiber over `K` and its special fiber over the residue
field of `R` are smooth proper curve families. -/
theorem smoothProperCurveFamily_iff_genericFiber_and_specialFiber :
    SmoothProperCurveFamily toBase ↔ IsProper toBase ∧ Flat toBase ∧
      LocallyOfFinitePresentation toBase ∧ SmoothProperCurveFamily (genericFiber R K toBase).hom ∧
        SmoothProperCurveFamily (specialFiber R toBase).hom := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance, inferInstance,
      .of_isPullback (isPullback_genericFiber R K toBase),
      .of_isPullback (isPullback_specialFiber R toBase)⟩, ?_⟩
  rintro ⟨hp, hf, hl, hg, hs⟩
  have : MorphismProperty.RespectsIso @GeometricallyConnected.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  refine { toIsProper := hp, toGeometricallyConnected := ?_, toSmoothOfRelativeDimension := (
    (smoothOfRelativeDimension_iff_genericFiber_and_specialFiber K toBase).mpr
      ⟨hf, hl, hg.toSmoothOfRelativeDimension, hs.toSmoothOfRelativeDimension⟩) }
  rw [GeometricallyConnected.iff_geometricallyConnected_fiber,
    forall_fiberToSpecResidueField_iff K toBase @GeometricallyConnected]
  exact ⟨hg.toGeometricallyConnected, hs.toGeometricallyConnected⟩
end DimensionLEOneCurveFamily

namespace Model
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}

/-- A flat finitely presented model over a discrete valuation ring is a smooth proper curve family
if and only if it is proper and both the prescribed generic curve and the special fiber are smooth
proper curve families. -/
theorem smoothProperCurveFamily_toBase_iff (M : TauCeti.Model R K C toK) :
    SmoothProperCurveFamily M.toBase ↔ M.IsProper ∧
      SmoothProperCurveFamily toK ∧
        SmoothProperCurveFamily (specialFiber R M.toBase).hom := by
  rw [smoothProperCurveFamily_iff_genericFiber_and_specialFiber (R := .of R) K,
    MorphismProperty.over_iso_iff @SmoothProperCurveFamily M.genericFiberIso]
  exact ⟨fun h ↦ ⟨h.1, h.2.2.2⟩, fun h ↦ ⟨h.1, M.flat, M.locallyOfFinitePresentation, h.2⟩⟩
end Model

/-! ### Proper valuation curves and good curve reduction over local domains -/

/-- Over an integral domain `R` with fraction field `K`, a morphism `f : X ⟶ Spec R` is a proper
valuation curve over `(R, K)` if `f` is proper and its generic fiber `X_K ⟶ Spec K` is a smooth
proper curve family. -/
class IsProperValuationCurve (R K : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) : Prop where
  /-- The morphism `f` is proper. -/
  toIsProper : IsProper f := by infer_instance
  /-- The generic fiber over `K` is a smooth proper curve family. -/
  smoothProperCurveFamily_genericFiber : SmoothProperCurveFamily (genericFiber R K f).hom

attribute [scoped instance] IsProperValuationCurve.toIsProper
attribute [instance] IsProperValuationCurve.smoothProperCurveFamily_genericFiber

/-- Over an integral domain `R` with fraction field `K`, a morphism `f : X ⟶ Spec R` is a proper
valuation curve if and only if it is proper and its generic fiber over `K` is a smooth proper curve
family. -/
@[grind =] theorem isProperValuationCurve_iff (R K : Type u) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) :
    IsProperValuationCurve R K f ↔ IsProper f ∧ SmoothProperCurveFamily (genericFiber R K f).hom :=
  ⟨fun h ↦ ⟨h.toIsProper, h.smoothProperCurveFamily_genericFiber⟩,
    fun ⟨hp, hg⟩ ↦ { toIsProper := hp, smoothProperCurveFamily_genericFiber := hg }⟩

/-- Over a local integral domain `R` with fraction field `K` and residue field `k`, a morphism `f :
X ⟶ Spec R` has good curve reduction over `(R, K)` if it is a proper valuation curve over `(R, K)`
whose special fiber `X_k ⟶ Spec k` is also a smooth proper curve family. -/
class HasGoodCurveReduction (R K : Type u) [CommRing R] [IsDomain R] [IsLocalRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) : Prop
    extends IsProperValuationCurve R K f where
  /-- The special fiber over the residue field of `R` is a smooth proper curve family. -/
  smoothProperCurveFamily_specialFiber : SmoothProperCurveFamily (specialFiber R f).hom

attribute [instance] HasGoodCurveReduction.smoothProperCurveFamily_specialFiber

/-- Over a local integral domain `R` with fraction field `K`, a morphism `f : X ⟶ Spec R` has good
curve reduction if and only if it is a proper valuation curve whose special fiber over the residue
field of `R` is a smooth proper curve family. -/
@[grind =] theorem hasGoodCurveReduction_iff (R K : Type u) [CommRing R] [IsDomain R]
    [IsLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) :
    HasGoodCurveReduction R K f ↔
      IsProperValuationCurve R K f ∧ SmoothProperCurveFamily (specialFiber R f).hom :=
  ⟨fun h ↦ ⟨h.toIsProperValuationCurve, h.smoothProperCurveFamily_specialFiber⟩,
    fun ⟨hv, hs⟩ ↦ { toIsProperValuationCurve := hv, smoothProperCurveFamily_specialFiber := hs }⟩

/-- Unpacked characterization of good curve reduction in terms of properness and smooth proper curve
generic and special fibers. -/
theorem hasGoodCurveReduction_iff_isProper_and_fibers (R K : Type u) [CommRing R] [IsDomain R]
    [IsLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) :
    HasGoodCurveReduction R K f ↔ IsProper f ∧ SmoothProperCurveFamily (genericFiber R K f).hom ∧
      SmoothProperCurveFamily (specialFiber R f).hom := by
  rw [hasGoodCurveReduction_iff, isProperValuationCurve_iff, and_assoc]

/-- Being a proper valuation curve over `(R, K)` is invariant under source `R`-scheme
isomorphisms. -/
theorem isProperValuationCurve_iso_iff {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of R)}
    {f₂ : X₂ ⟶ Spec (.of R)} (e : X₁ ≅ X₂) (he : e.hom ≫ f₂ = f₁) :
    IsProperValuationCurve R K f₁ ↔ IsProperValuationCurve R K f₂ := by
  have hp : IsProper f₁ ↔ IsProper f₂ := by
    rw [← he, MorphismProperty.cancel_left_of_respectsIso (P := @IsProper)]
  have hg : SmoothProperCurveFamily (genericFiber R K f₁).hom ↔
      SmoothProperCurveFamily (genericFiber R K f₂).hom :=
    MorphismProperty.over_iso_iff @SmoothProperCurveFamily
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapIso (Over.isoMk e he))
  rw [isProperValuationCurve_iff, isProperValuationCurve_iff, hp, hg]

/-- Having good curve reduction over `(R, K)` is invariant under source `R`-scheme isomorphisms. -/
theorem hasGoodCurveReduction_iso_iff {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of R)}
    {f₂ : X₂ ⟶ Spec (.of R)} (e : X₁ ≅ X₂) (he : e.hom ≫ f₂ = f₁) :
    HasGoodCurveReduction R K f₁ ↔ HasGoodCurveReduction R K f₂ := by
  have hs : SmoothProperCurveFamily (specialFiber R f₁).hom ↔
      SmoothProperCurveFamily (specialFiber R f₂).hom :=
    MorphismProperty.over_iso_iff @SmoothProperCurveFamily
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))))).mapIso
        (Over.isoMk e he))
  rw [hasGoodCurveReduction_iff, hasGoodCurveReduction_iff,
    isProperValuationCurve_iso_iff e he, hs]

namespace SmoothProperCurveFamily

/-- Every smooth proper curve family over an integral domain `R` is a proper valuation curve over
`(R, K)`. -/
instance isProperValuationCurve (R K : Type u) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [SmoothProperCurveFamily f] :
    IsProperValuationCurve R K f where
  smoothProperCurveFamily_genericFiber := .of_isPullback (isPullback_genericFiber R K f)

/-- Every smooth proper curve family over a local integral domain `R` has good curve reduction over
`(R, K)`. -/
instance hasGoodCurveReduction (R K : Type u) [CommRing R] [IsDomain R]
    [IsLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [SmoothProperCurveFamily f] :
    HasGoodCurveReduction R K f where
  smoothProperCurveFamily_specialFiber := .of_isPullback (isPullback_specialFiber R f)

end SmoothProperCurveFamily

/-- Over a local integral domain `R` of Krull dimension at most one with fraction field `K`, a
morphism `f : X ⟶ Spec R` is a smooth proper curve family if and only if `f` is flat and locally of
finite presentation and has good curve reduction over `(R, K)`. -/
theorem smoothProperCurveFamily_iff_flat_and_hasGoodCurveReduction (R K : Type u) [CommRing R]
    [IsDomain R] [IsLocalRing R] [Ring.DimensionLEOne R] [Field K] [Algebra R K]
    [IsFractionRing R K] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) :
    SmoothProperCurveFamily f ↔
      Flat f ∧ LocallyOfFinitePresentation f ∧ HasGoodCurveReduction R K f := by
  rw [smoothProperCurveFamily_iff_genericFiber_and_specialFiber (R := .of R) K f,
    hasGoodCurveReduction_iff_isProper_and_fibers]
  exact ⟨fun ⟨hp, hf, hl, hg, hs⟩ ↦ ⟨hf, hl, hp, hg, hs⟩,
    fun ⟨hf, hl, hp, hg, hs⟩ ↦ ⟨hp, hf, hl, hg, hs⟩⟩

/-! ### Intrinsic good reduction of curves over discrete valuation rings -/

namespace Model

section TowerGenericFiberIsoAux
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}
  (R' K' : Type u) [CommRing R'] [CommRing K'] [Algebra R R'] [Algebra K K'] [Algebra R' K']
  [Algebra R K'] [IsScalarTower R R' K'] [IsScalarTower R K K']

/-- Canonical tower isomorphism identifying the generic fiber over `K'` of the `R'`-pullback of
`M.toBase` with `genericFiber K K' toK`. -/
def baseChangeOfTowerGenericFiberIsoAux (M : TauCeti.Model R K C toK) :
    genericFiber R' K' (genericFiber R R' M.toBase).hom ≅ genericFiber K K' toK :=
  (((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R' K')))).mapIso (Over.isoMk
      (Iso.refl _) : genericFiber R R' M.toBase ≅ Over.mk (genericFiber R R' M.toBase).hom)).symm ≪≫
    ((genericFiberTowerNatIso R R' K').app (Over.mk M.toBase)).symm ≪≫
    (genericFiberTowerNatIso R K K').app (Over.mk M.toBase) ≪≫
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).mapIso M.genericFiberIso)

/-- Definitional unfolding of `baseChangeOfTowerGenericFiberIsoAux` as the composite of tower
natural isomorphisms and the base-changed generic fiber isomorphism of `M`. -/
theorem baseChangeOfTowerGenericFiberIsoAux_def (M : TauCeti.Model R K C toK) :
    baseChangeOfTowerGenericFiberIsoAux R' K' M =
      (((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R' K')))).mapIso (Over.isoMk
        (Iso.refl _) : genericFiber R R' M.toBase ≅
          Over.mk (genericFiber R R' M.toBase).hom)).symm ≪≫
      ((genericFiberTowerNatIso R R' K').app (Over.mk M.toBase)).symm ≪≫
      (genericFiberTowerNatIso R K K').app (Over.mk M.toBase) ≪≫
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).mapIso M.genericFiberIso) :=
  (rfl)
end TowerGenericFiberIsoAux

section TowerBaseChange
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}
  (R' K' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Field K']
  [Algebra R R'] [Algebra K K'] [Algebra R' K'] [IsFractionRing R' K'] [Algebra R K']
  [IsScalarTower R R' K'] [IsScalarTower R K K']

/-- Pullback of a model `M : TauCeti.Model R K C toK` along any discrete valuation ring tower
`(R, K) → (R', K')`. -/
def baseChangeOfTower (M : TauCeti.Model R K C toK) :
    TauCeti.Model R' K' (genericFiber K K' toK).left (genericFiber K K' toK).hom where
  total := (genericFiber R R' M.toBase).left
  toBase := (genericFiber R R' M.toBase).hom
  flat := by let _ := M.flat; rw [genericFiber_hom]; infer_instance
  locallyOfFinitePresentation := by
    let _ := M.locallyOfFinitePresentation; rw [genericFiber_hom]; infer_instance
  quasiCompact := by let _ := M.quasiCompact; rw [genericFiber_hom]; infer_instance
  quasiSeparated := by let _ := M.quasiSeparated; rw [genericFiber_hom]; infer_instance
  genericFiberIso := baseChangeOfTowerGenericFiberIsoAux R' K' M

/-- The total space of `baseChangeOfTower R' K' M` is the `R'`-base change
`(genericFiber R R' M.toBase).left`. -/
@[simp, grind =] theorem baseChangeOfTower_total (M : TauCeti.Model R K C toK) :
    (baseChangeOfTower R' K' M).total = (genericFiber R R' M.toBase).left := (rfl)

/-- The structure morphism of `baseChangeOfTower R' K' M` agrees with
`(genericFiber R R' M.toBase).hom` up to `eqToHom`. -/
@[simp, grind =] theorem baseChangeOfTower_toBase (M : TauCeti.Model R K C toK) :
    (baseChangeOfTower R' K' M).toBase =
      eqToHom (baseChangeOfTower_total R' K' M) ≫ (genericFiber R R' M.toBase).hom := (rfl)

/-- Canonical identification of the generic fiber of `baseChangeOfTower R' K' M` with the scalar
extension `genericFiber K K' toK`. -/
def baseChangeOfTowerGenericFiberIso (M : TauCeti.Model R K C toK) :
    genericFiber R' K' (baseChangeOfTower R' K' M).toBase ≅ genericFiber K K' toK :=
  show genericFiber R' K' (genericFiber R R' M.toBase).hom ≅ genericFiber K K' toK from
    baseChangeOfTowerGenericFiberIsoAux R' K' M

/-- Unfolding of `baseChangeOfTowerGenericFiberIso` in terms of
`baseChangeOfTowerGenericFiberIsoAux` and the `eqToIso` transport on the total space. -/
theorem baseChangeOfTowerGenericFiberIso_def (M : TauCeti.Model R K C toK) :
    baseChangeOfTowerGenericFiberIso R' K' M = ((Over.pullback (Spec.map (CommRingCat.ofHom
      (algebraMap R' K')))).mapIso (Over.isoMk (f := Over.mk (baseChangeOfTower R' K' M).toBase)
        (g := Over.mk (genericFiber R R' M.toBase).hom)
          (eqToIso (baseChangeOfTower_total R' K' M))
          (baseChangeOfTower_toBase R' K' M).symm)).trans
        (baseChangeOfTowerGenericFiberIsoAux R' K' M) := by
  let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R' K')))
  let A := baseChangeOfTowerGenericFiberIsoAux R' K' M
  have h1 : (Over.isoMk (eqToIso (baseChangeOfTower_total R' K' M))
      (baseChangeOfTower_toBase R' K' M).symm : Over.mk (genericFiber R R' M.toBase).hom ≅ _) =
        Iso.refl _ := Iso.ext (Over.OverMorphism.ext rfl)
  exact ((congrArg (fun e ↦ (F.mapIso e).trans A) h1).trans
    ((congrArg (·.trans A) (F.mapIso_refl _)).trans (Iso.refl_trans _))).symm

/-- The generic-fiber isomorphism of `baseChangeOfTower R' K' M` is
`baseChangeOfTowerGenericFiberIso R' K' M`. -/
@[simp, grind =] theorem baseChangeOfTower_genericFiberIso (M : TauCeti.Model R K C toK) :
    (baseChangeOfTower R' K' M).genericFiberIso =
      baseChangeOfTowerGenericFiberIso R' K' M := (rfl)

/-- Proper models remain proper after base change along any DVR tower `(R, K) → (R', K')`. -/
theorem isProper_baseChangeOfTower (M : TauCeti.Model R K C toK) (hM : M.IsProper) :
    (baseChangeOfTower R' K' M).IsProper := by
  let _ : _root_.AlgebraicGeometry.IsProper M.toBase := hM
  change _root_.AlgebraicGeometry.IsProper (genericFiber R R' M.toBase).hom
  rw [genericFiber_hom]; infer_instance
end TowerBaseChange
end Model

/-- Over a discrete valuation ring `R` with fraction field `K`, a `K`-scheme `C ⟶ Spec K` has good
reduction over `R` if it admits a proper flat finitely presented model over `R` whose structure
morphism is smooth of relative dimension one. -/
def HasGoodReduction (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (C : Scheme.{u}) (toK : C ⟶ Spec (.of K)) : Prop :=
  ∃ M : TauCeti.Model R K C toK, M.IsProper ∧ SmoothOfRelativeDimension 1 M.toBase

/-- Definitional unfolding of `HasGoodReduction` as the existence of a proper model over `R` that is
smooth of relative dimension one. -/
theorem hasGoodReduction_def (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (C : Scheme.{u}) (toK : C ⟶ Spec (.of K)) :
    HasGoodReduction R K C toK =
      ∃ M : TauCeti.Model R K C toK, M.IsProper ∧ SmoothOfRelativeDimension 1 M.toBase := (rfl)

/-- Over a discrete valuation ring `R` with fraction field `K`, a `K`-scheme `C ⟶ Spec K` has good
reduction if and only if it admits a proper model over `R` that is smooth of relative dimension
one. -/
@[grind =] theorem hasGoodReduction_iff (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] (C : Scheme.{u})
    (toK : C ⟶ Spec (.of K)) : HasGoodReduction R K C toK ↔
      ∃ M : TauCeti.Model R K C toK, M.IsProper ∧ SmoothOfRelativeDimension 1 M.toBase := Iff.rfl

namespace HasGoodReduction
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {C D : Scheme.{u}} {toK : C ⟶ Spec (.of K)}
  {toK' : D ⟶ Spec (.of K)}

/-- A proper model smooth of relative dimension one witnesses good reduction. -/
theorem of_model (M : TauCeti.Model R K C toK) (hproper : M.IsProper)
    (hsmooth : SmoothOfRelativeDimension 1 M.toBase) : HasGoodReduction R K C toK :=
  ⟨M, hproper, hsmooth⟩

/-- A model whose structure morphism is a smooth proper curve family witnesses good reduction. -/
theorem of_smoothProperCurveFamily_model (M : TauCeti.Model R K C toK)
    [SmoothProperCurveFamily M.toBase] : HasGoodReduction R K C toK :=
  of_model M inferInstance inferInstance

/-- A model whose structure morphism has good curve reduction over `(R, K)` witnesses good reduction
of `C`. -/
theorem of_hasGoodCurveReduction_model (M : TauCeti.Model R K C toK)
    [HasGoodCurveReduction R K M.toBase] : HasGoodReduction R K C toK := by
  have : SmoothProperCurveFamily M.toBase :=
    (smoothProperCurveFamily_iff_flat_and_hasGoodCurveReduction R K
      M.toBase).mpr ⟨M.flat, M.locallyOfFinitePresentation, inferInstance⟩
  exact of_smoothProperCurveFamily_model M

/-- Good reduction implies nodal reduction. -/
theorem hasNodalReduction (h : HasGoodReduction R K C toK) : HasNodalReduction R K C toK :=
  let ⟨M, hproper, _⟩ := h; HasNodalReduction.of_smooth_model M hproper

/-- Every `K`-scheme with good reduction over `R` is proper over `Spec K`. -/
theorem isProper (h : HasGoodReduction R K C toK) : _root_.AlgebraicGeometry.IsProper toK := by
  obtain ⟨M, hproper, -⟩ := h; have : _root_.AlgebraicGeometry.IsProper M.toBase := hproper
  exact (MorphismProperty.over_iso_iff @_root_.AlgebraicGeometry.IsProper M.genericFiberIso).mp
    (by rw [genericFiber_hom]; infer_instance)

/-- Every `K`-scheme with good reduction over `R` is smooth of relative dimension one over `Spec
K`. -/
theorem smoothOfRelativeDimension (h : HasGoodReduction R K C toK) :
    SmoothOfRelativeDimension 1 toK :=
  let ⟨M, _, hM⟩ := h; ((Model.smoothOfRelativeDimension_toBase_iff M).mp hM).1

/-- Good reduction is preserved under isomorphisms over `Spec K`. -/
theorem of_iso (h : HasGoodReduction R K C toK) (e : Over.mk toK ≅ Over.mk toK') :
    HasGoodReduction R K D toK' :=
  let ⟨M, hp, hs⟩ := h; ⟨{ M with genericFiberIso := M.genericFiberIso.trans e }, hp, hs⟩

/-- Isomorphic `K`-schemes have good reduction over `R` simultaneously. -/
theorem iff_of_iso (e : Over.mk toK ≅ Over.mk toK') :
    HasGoodReduction R K C toK ↔ HasGoodReduction R K D toK' := ⟨(·.of_iso e), (·.of_iso e.symm)⟩

/-- Good reduction persists under base change along any discrete valuation ring tower `(R, K) → (R',
K')`. -/
theorem of_tower (h : HasGoodReduction R K C toK) (R' K' : Type u) [CommRing R'] [IsDomain R']
    [IsDiscreteValuationRing R'] [Field K'] [Algebra R R'] [Algebra K K'] [Algebra R' K']
    [IsFractionRing R' K'] [Algebra R K'] [IsScalarTower R R' K'] [IsScalarTower R K K'] :
    HasGoodReduction R' K' (genericFiber K K' toK).left (genericFiber K K' toK).hom := by
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{u} 1) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  obtain ⟨M, hproper, hsmooth⟩ := h
  refine ⟨Model.baseChangeOfTower R' K' M, Model.isProper_baseChangeOfTower R' K' M hproper, ?_⟩
  rw [Model.baseChangeOfTower_toBase,
    MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension 1),
    genericFiber_hom]
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
    (.of_hasPullback M.toBase (Spec.map (CommRingCat.ofHom (algebraMap R R')))) hsmooth

/-- Good reduction persists along any finite DVR extension `E : FiniteDVRExtension R K`. -/
theorem baseChange (h : HasGoodReduction R K C toK) (E : FiniteDVRExtension R K) :
    HasGoodReduction E.localRing E.extensionField
      (genericFiber K E.extensionField toK).left (genericFiber K E.extensionField toK).hom :=
  h.of_tower E.localRing E.extensionField

/-- A `K`-scheme smooth of relative dimension one has good reduction over `R` as soon as it admits a
proper model over `R` whose special fiber is smooth of relative dimension one. -/
theorem of_specialFiber (M : TauCeti.Model R K C toK) (hproper : M.IsProper)
    (hC : SmoothOfRelativeDimension 1 toK)
    (hs : SmoothOfRelativeDimension 1 (specialFiber R M.toBase).hom) : HasGoodReduction R K C toK :=
  of_model M hproper ((Model.smoothOfRelativeDimension_toBase_iff M).mpr ⟨hC, hs⟩)
end HasGoodReduction

/-- A `K`-scheme has good reduction over a discrete valuation ring `R` if and only if it is smooth
of relative dimension one over `K` and admits a proper model over `R` whose special fiber over the
residue field of `R` is smooth of relative dimension one. -/
theorem hasGoodReduction_iff_exists_specialFiber (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] (C : Scheme.{u})
    (toK : C ⟶ Spec (.of K)) : HasGoodReduction R K C toK ↔ SmoothOfRelativeDimension 1 toK ∧
      ∃ M : TauCeti.Model R K C toK, M.IsProper ∧
        SmoothOfRelativeDimension 1 (specialFiber R M.toBase).hom := by
  refine ⟨fun h ↦ ⟨h.smoothOfRelativeDimension,
    let ⟨M, hp, hM⟩ := h; ⟨M, hp, ((Model.smoothOfRelativeDimension_toBase_iff M).mp hM).2⟩⟩,
    fun ⟨hC, M, hproper, hs⟩ ↦ .of_specialFiber M hproper hC hs⟩

/-! ### Projective and affine line examples over commutative rings and local domains -/

namespace projectiveLine

/-- Over any commutative ring `R`, the structure morphism `ℙ¹_R ⟶ Spec R` has geometrically
connected fibers. -/
scoped instance geometricallyConnected (R : Type u) [CommRing R] :
    GeometricallyConnected (TauCeti.AlgebraicGeometry.projectiveLine R ↘ Spec (.of R)) where
  geometrically_connectedSpace {K} _ y _ _ _ h := by
    obtain ⟨φ, rfl⟩ := Spec.map_surjective y
    algebraize [φ.hom]
    have hφ : φ = CommRingCat.ofHom (algebraMap R K) := by ext; simp [RingHom.algebraMap_toAlgebra]
    rw [hφ] at h
    let e := h.isoIsPullback _ _
      (TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection R K)
    exact e.hom.homeomorph.connectedSpace_iff.mpr inferInstance

/-- Over any commutative ring `R`, `ℙ¹_R ⟶ Spec R` is a smooth proper curve family. -/
instance smoothProperCurveFamily (R : Type u) [CommRing R] :
    SmoothProperCurveFamily (TauCeti.AlgebraicGeometry.projectiveLine R ↘ Spec (.of R)) where

/-- Over any local integral domain `R` with fraction field `K`, the relative projective line `ℙ¹_R ⟶
Spec R` has nontrivial total space, is a smooth proper curve family, and has good curve reduction
over `(R, K)`. -/
theorem nontrivial_and_hasGoodCurveReduction (R K : Type u) [CommRing R] [IsDomain R]
    [IsLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K] :
    Nontrivial (TauCeti.AlgebraicGeometry.projectiveLine R) ∧
      SmoothProperCurveFamily (TauCeti.AlgebraicGeometry.projectiveLine R ↘ Spec (.of R)) ∧
      HasGoodCurveReduction R K (TauCeti.AlgebraicGeometry.projectiveLine R ↘ Spec (.of R)) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Concrete specialization of `nontrivial_and_hasGoodCurveReduction` to `F⟦X⟧` over a field `F`. -/
theorem hasGoodCurveReduction_powerSeries (F : Type u) [Field F] :
    let f := TauCeti.AlgebraicGeometry.projectiveLine F⟦X⟧ ↘ Spec (.of F⟦X⟧)
    Nontrivial (TauCeti.AlgebraicGeometry.projectiveLine F⟦X⟧) ∧ SmoothProperCurveFamily f ∧
      HasGoodCurveReduction F⟦X⟧ (FractionRing F⟦X⟧) f :=
  nontrivial_and_hasGoodCurveReduction F⟦X⟧ (FractionRing F⟦X⟧)
end projectiveLine

namespace AffineSpace

/-- The structure morphism of affine `n`-space `𝔸(n; S) ⟶ S` has geometrically connected fibers over
any base scheme `S`. -/
scoped instance geometricallyConnected (n : Type u) (S : Scheme.{u}) :
    GeometricallyConnected (𝔸(n; S) ↘ S) where
  geometrically_connectedSpace {_} _ y Z fst snd h := by
    have : IrreducibleSpace Z :=
      GeometricallyIrreducible.geometrically_irreducibleSpace y fst snd h
    infer_instance

end AffineSpace

/-- Over any nonempty base scheme `S` and nonempty index type `n`, the affine space projection `𝔸(n;
S) ⟶ S` is not proper. -/
theorem AffineSpace.not_isProper (n : Type u) (S : Scheme.{u}) [Nonempty n] [Nonempty S] :
    ¬ IsProper (𝔸(n; S) ↘ S) := by
  intro hp
  have : IsFinite (𝔸(n; S) ↘ S) := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hp, inferInstance⟩
  exact _root_.AlgebraicGeometry.AffineSpace.not_isIntegralHom (n := n) S inferInstance

/-- Canonical isomorphism identifying `Spec R[X]` with the relative affine line `𝔸(ULift.{u} (Fin
1); Spec R)` over any commutative ring `R`. -/
def specPolynomialIsoAffineLine (R : Type u) [CommRing R] :
    Spec (.of R[X]) ≅ 𝔸(ULift.{u} (Fin 1); Spec (.of R)) :=
  Scheme.Spec.mapIso
    (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).toRingEquiv.toCommRingCatIso.op ≪≫
      (_root_.AlgebraicGeometry.AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of R)).symm

/-- Definitional unfolding of `specPolynomialIsoAffineLine` via `MvPolynomial.uniqueAlgEquiv` and
`AffineSpace.SpecIso`. -/
theorem specPolynomialIsoAffineLine_def (R : Type u) [CommRing R] :
    specPolynomialIsoAffineLine R = Scheme.Spec.mapIso
      (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).toRingEquiv.toCommRingCatIso.op ≪≫
        (_root_.AlgebraicGeometry.AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of R)).symm := (rfl)

/-- Composing `(specPolynomialIsoAffineLine R).hom` with `(AffineSpace.SpecIso _ (.of R)).hom`
yields the `Spec` map of `MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))`. -/
@[reassoc (attr := simp), grind =] theorem specPolynomialIsoAffineLine_hom_specIso_hom (R : Type u)
    [CommRing R] : (specPolynomialIsoAffineLine R).hom ≫
      (_root_.AlgebraicGeometry.AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of R)).hom =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).toRingHom) := by
  rw [specPolynomialIsoAffineLine_def, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]; rfl

/-- Composing `(AffineSpace.SpecIso _ (.of R)).inv` with `(specPolynomialIsoAffineLine R).inv`
yields the `Spec` map of `(MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).symm`. -/
@[reassoc (attr := simp), grind =] theorem specIso_inv_specPolynomialIsoAffineLine_inv (R : Type u)
    [CommRing R] :
    (_root_.AlgebraicGeometry.AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of R)).inv ≫
      (specPolynomialIsoAffineLine R).inv = Spec.map (CommRingCat.ofHom
        (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).symm.toRingHom) := by
  rw [specPolynomialIsoAffineLine_def, Iso.trans_inv, Iso.symm_inv, Iso.inv_hom_id_assoc]; rfl

/-- On global sections, `(specPolynomialIsoAffineLine R).hom` pulls the affine line coordinate back
to the indeterminate `Polynomial.X`. -/
@[simp, grind =] theorem specPolynomialIsoAffineLine_hom_appTop_coord (R : Type u) [CommRing R]
    (i : ULift.{u} (Fin 1)) :
    (specPolynomialIsoAffineLine R).hom.appTop
      (_root_.AlgebraicGeometry.AffineSpace.coord (Spec (.of R)) i) =
      (Scheme.ΓSpecIso (.of R[X])).inv Polynomial.X := by
  have heq : (specPolynomialIsoAffineLine R).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).toRingHom) ≫
        (_root_.AlgebraicGeometry.AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of R)).inv := rfl
  rw [heq, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    _root_.AlgebraicGeometry.AffineSpace.SpecIso_inv_appTop_coord,
    ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  exact congrArg (Scheme.ΓSpecIso (.of R[X])).inv (by simp)

/-- `specPolynomialIsoAffineLine` commutes with the structure morphisms to `Spec R`. -/
@[reassoc (attr := simp)] theorem specPolynomialIsoAffineLine_hom_over (R : Type u) [CommRing R] :
    (specPolynomialIsoAffineLine R).hom ≫ (𝔸(ULift.{u} (Fin 1); Spec (.of R)) ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R R[X])) := by
  simp only [specPolynomialIsoAffineLine_def, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.op_hom, Scheme.Spec_map, Category.assoc,
    _root_.AlgebraicGeometry.AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
  exact congrArg Spec.map <| CommRingCat.hom_ext <| RingHom.ext fun r ↦
    (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).commutes r

/-- Inverse `specPolynomialIsoAffineLine` commutes with the structure morphisms to `Spec R`. -/
@[reassoc] theorem specPolynomialIsoAffineLine_inv_over (R : Type u) [CommRing R] :
    (specPolynomialIsoAffineLine R).inv ≫ Spec.map (CommRingCat.ofHom (algebraMap R R[X])) =
      𝔸(ULift.{u} (Fin 1); Spec (.of R)) ↘ Spec (.of R) := by
  rw [Iso.inv_comp_eq, specPolynomialIsoAffineLine_hom_over]

/-- Composing `(specPolynomialIsoAffineLine R).inv` with `Spec.map (CommRingCat.ofHom Polynomial.C)`
recovers the structure morphism of the relative affine line over `Spec R`. -/
@[reassoc (attr := simp)] theorem specPolynomialIsoAffineLine_inv_specMap_C (R : Type u)
    [CommRing R] :
    (specPolynomialIsoAffineLine R).inv ≫ Spec.map (CommRingCat.ofHom Polynomial.C) =
      𝔸(ULift.{u} (Fin 1); Spec (.of R)) ↘ Spec (.of R) := by
  rw [← Polynomial.algebraMap_eq, specPolynomialIsoAffineLine_inv_over]

/-- Over any nontrivial commutative ring `R`, the polynomial spectrum `Spec R[X]` has at least two
distinct prime ideals (obtained by evaluating `X` at `0` and `1` in the quotient modulo a maximal
ideal of `R`). -/
scoped instance instNontrivialSpecPolynomial (R : Type u) [CommRing R]
    [Nontrivial R] : Nontrivial (Spec (.of R[X])) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  let ev0 : R[X] →+* R ⧸ m := (Ideal.Quotient.mk m).comp (Polynomial.evalRingHom 0)
  let ev1 : R[X] →+* R ⧸ m := (Ideal.Quotient.mk m).comp (Polynomial.evalRingHom 1)
  let p0 : Spec (.of R[X]) := PrimeSpectrum.comap ev0 (⊥ : PrimeSpectrum (R ⧸ m))
  let p1 : Spec (.of R[X]) := PrimeSpectrum.comap ev1 (⊥ : PrimeSpectrum (R ⧸ m))
  refine ⟨⟨p0, p1, fun h ↦ ?_⟩⟩
  have hp0 : Polynomial.X ∈ p0.asIdeal := by change ev0 Polynomial.X ∈ (⊥ : Ideal _); simp [ev0]
  have hp1 : Polynomial.X ∉ p1.asIdeal := by change ev1 Polynomial.X ∉ (⊥ : Ideal _); simp [ev1]
  exact hp1 (h ▸ hp0)

namespace AffineSpace

/-- Over any nontrivial commutative ring `R`, `𝔸(ULift.{u} (Fin 1); Spec R)` is nontrivial. -/
scoped instance instNontrivialFinOne (R : Type u) [CommRing R]
    [Nontrivial R] : Nontrivial 𝔸(ULift.{u} (Fin 1); Spec (.of R)) :=
  (specPolynomialIsoAffineLine R).hom.homeomorph.injective.nontrivial

end AffineSpace

open scoped AffineSpace

/-- Over any commutative ring `R`, the polynomial structure morphism `Spec R[X] ⟶ Spec R` is smooth
of relative dimension one. -/
scoped instance instSmoothOfRelativeDimensionOneSpecMapPolynomial
    (R : Type u) [CommRing R] :
    SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap R R[X]))) := by
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{u} 1) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [← specPolynomialIsoAffineLine_hom_over R,
    MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension 1)]; infer_instance

/-- Over any commutative ring `R`, the polynomial structure morphism `Spec R[X] ⟶ Spec R` has
geometrically connected fibers. -/
scoped instance instGeometricallyConnectedSpecPolynomial (R : Type u)
    [CommRing R] :
    GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap R R[X]))) := by
  have : MorphismProperty.RespectsIso @GeometricallyConnected.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [← specPolynomialIsoAffineLine_hom_over R,
    MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyConnected)]; infer_instance

/-- Over any nontrivial commutative ring `R`, the polynomial structure morphism `Spec R[X] ⟶ Spec R`
is not proper. -/
theorem not_isProper_specPolynomial (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsProper (Spec.map (CommRingCat.ofHom (algebraMap R R[X]))) := by
  rw [← specPolynomialIsoAffineLine_hom_over R,
    MorphismProperty.cancel_left_of_respectsIso (P := @IsProper)]
  exact AffineSpace.not_isProper (ULift.{u} (Fin 1)) (Spec (.of R))

section AffineLineNegativeExamples
variable (R K : Type u) [CommRing R] [IsDomain R] [IsLocalRing R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Over any local integral domain `R` with fraction field `K`, the relative affine line
`𝔸(ULift.{u} (Fin 1); Spec R) ⟶ Spec R` has nontrivial total space and is smooth of relative
dimension one with geometrically connected fibers, yet is neither proper, nor a proper valuation
curve, nor of good curve reduction, nor a smooth proper curve family. -/
theorem affineLine_not_hasGoodCurveReduction :
    let f := 𝔸(ULift.{u} (Fin 1); Spec (.of R)) ↘ Spec (.of R)
    Nontrivial 𝔸(ULift.{u} (Fin 1); Spec (.of R)) ∧ SmoothOfRelativeDimension 1 f ∧
      GeometricallyConnected f ∧ ¬ IsProper f ∧ ¬ IsProperValuationCurve R K f ∧
      ¬ HasGoodCurveReduction R K f ∧ ¬ SmoothProperCurveFamily f := by
  intro f; have hnp : ¬ IsProper f := AffineSpace.not_isProper (ULift.{u} (Fin 1)) (Spec (.of R))
  exact ⟨inferInstance, inferInstance, inferInstance, hnp, (hnp ·.toIsProper), (hnp ·.toIsProper),
    (hnp ·.toIsProper)⟩

/-- Over any local integral domain `R` with fraction field `K`, the polynomial affine line `Spec
R[X] ⟶ Spec R` has nontrivial total space and is smooth of relative dimension one with geometrically
connected fibers, yet is neither proper, nor a proper valuation curve, nor of good curve reduction,
nor a smooth proper curve family. -/
theorem specPolynomial_not_hasGoodCurveReduction :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R R[X]))
    Nontrivial (Spec (.of R[X])) ∧ SmoothOfRelativeDimension 1 f ∧
      GeometricallyConnected f ∧ ¬ IsProper f ∧ ¬ IsProperValuationCurve R K f ∧
      ¬ HasGoodCurveReduction R K f ∧ ¬ SmoothProperCurveFamily f := by
  intro f; have hnp : ¬ IsProper f := not_isProper_specPolynomial R
  exact ⟨inferInstance, inferInstance, inferInstance, hnp, (hnp ·.toIsProper), (hnp ·.toIsProper),
    (hnp ·.toIsProper)⟩

/-- Specialization of `affineLine_not_hasGoodCurveReduction` to `F⟦X⟧` over a field `F`. -/
theorem affineLine_not_hasGoodCurveReduction_powerSeries (F : Type u) [Field F] :
    let K := FractionRing F⟦X⟧; let f := 𝔸(ULift.{u} (Fin 1); Spec (.of F⟦X⟧)) ↘ Spec (.of F⟦X⟧)
    Nontrivial 𝔸(ULift.{u} (Fin 1); Spec (.of F⟦X⟧)) ∧ SmoothOfRelativeDimension 1 f ∧
      GeometricallyConnected f ∧ ¬ IsProper f ∧ ¬ IsProperValuationCurve F⟦X⟧ K f ∧
      ¬ HasGoodCurveReduction F⟦X⟧ K f ∧ ¬ SmoothProperCurveFamily f :=
  affineLine_not_hasGoodCurveReduction F⟦X⟧ (FractionRing F⟦X⟧)
end AffineLineNegativeExamples

/-! ### Genus-zero good reduction, potential good reduction, and DVR examples -/

section DualNumberHelpers
variable (K : Type u) [Field K]

private lemma not_smooth_specDualNumber :
    ¬ Smooth (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))) := by
  intro hs
  have hsm : (algebraMap K (DualNumber K)).Smooth := by
    simpa [HasRingHomProperty.Spec_iff (P := @Smooth)] using hs
  have : Algebra.Smooth K (DualNumber K) := RingHom.smooth_algebraMap.mp hsm
  have hred : IsReduced (DualNumber K) := isReduced_of_smooth K (DualNumber K)
  have heps : (DualNumber.eps : DualNumber K) = 0 :=
    IsReduced.eq_zero _ ⟨2, by rw [sq, DualNumber.eps_mul_eps]⟩
  exact one_ne_zero (α := K) (by simpa using congrArg TrivSqZeroExt.snd heps)

private lemma not_smoothOfRelativeDimension_specDualNumber (n : ℕ) :
    ¬ SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))) :=
  fun h ↦ not_smooth_specDualNumber K h.smooth
end DualNumberHelpers

section GenusZeroAndExamples
variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]

namespace HasGoodReduction

/-- Over any DVR `R` with fraction field `K`, `ℙ¹_K ⟶ Spec K` has good reduction over `R`. -/
theorem projectiveLine : HasGoodReduction R K (TauCeti.AlgebraicGeometry.projectiveLine K)
    (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) :=
  of_model (TauCeti.Model.projectiveLine R K) (TauCeti.Model.isProper_projectiveLine R K)
    inferInstance

variable {R K}

/-- Let `C` be a regular proper curve over the fraction field `K` of a discrete valuation ring `R`
such that `K` is integrally closed in `K(C)`, `dim_K H¹(C, 𝒪_C) = 0`, and `C` carries a Weil divisor
of degree `1` over `K`. Then `C` has good reduction over `R`. -/
theorem of_genus_eq_zero_of_divisor_degree_eq_one (C : Scheme.{u}) [C.Over (Spec (.of K))]
    [C.IsCurveOver K] [∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint C,
      IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    (hk : IsIntegrallyClosedIn K C.functionField)
    (hg : finrank K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1) = 0)
    {D : TauCeti.AlgebraicGeometry.SchemeWeilDivisor C}
    (hD : TauCeti.AlgebraicGeometry.SchemeWeilDivisor.relativeDegree (C ↘ Spec (.of K)) D = 1) :
    HasGoodReduction R K C (C ↘ Spec (.of K)) := by
  obtain ⟨e, _⟩ := C.exists_iso_projectiveLine_of_genus_eq_zero_of_divisor_degree_eq_one hk hg hD
  exact (projectiveLine R K).of_iso
    (Over.isoMk (f := Over.mk (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)))
      (g := Over.mk (C ↘ Spec (.of K))) e.symm (by simp))

/-- Every smooth proper geometrically integral curve `C` over the fraction field `K` of a discrete
valuation ring `R` satisfying `dim_K H¹(C, 𝒪_C) = 0` achieves good reduction after a finite
separable discrete valuation ring extension `E : FiniteDVRExtension R K` of degree
`[E.extensionField : K] ≤ 2`. -/
theorem exists_finrank_le_two_of_genus_eq_zero (C : Scheme.{u}) [C.Over (Spec (.of K))]
    [_root_.AlgebraicGeometry.IsProper (C ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))] [GeometricallyIntegral (C ↘ Spec (.of K))]
    (hg : finrank K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1) = 0) :
    ∃ E : FiniteDVRExtension R K, finrank K E.extensionField ≤ 2 ∧
      HasGoodReduction E.localRing E.extensionField
        (genericFiber K E.extensionField (C ↘ Spec (.of K))).left
        (genericFiber K E.extensionField (C ↘ Spec (.of K))).hom := by
  obtain ⟨x, _, hx, _⟩ := C.exists_finrank_residueField_le_two_and_isSeparable_of_genus_eq_zero hg
  obtain ⟨E, ⟨e⟩⟩ := FiniteDVRExtension.exists_algEquiv_extensionField R K (C.residueField x)
  let _ : (genericFiber K E.extensionField (C ↘ Spec (.of K))).left.Over
      (Spec (.of E.extensionField)) := ⟨(genericFiber K E.extensionField (C ↘ Spec (.of K))).hom⟩
  obtain ⟨f, hf⟩ := C.exists_iso_projectiveLine_of_isPullback_of_genus_eq_zero
    (isPullback_genericFiber K E.extensionField (C ↘ Spec (.of K))) hg x e.symm.toAlgHom
  refine ⟨E, e.toLinearEquiv.finrank_eq ▸ hx,
    (projectiveLine E.localRing E.extensionField).of_iso
      (Over.isoMk (f := Over.mk (TauCeti.AlgebraicGeometry.projectiveLine E.extensionField ↘
        Spec (.of E.extensionField))) f.symm ?_)⟩
  rw [Iso.symm_hom, Iso.inv_comp_eq]; exact hf.comp_over.symm
end HasGoodReduction

variable {R K} in
/-- Any `K`-scheme `C ⟶ Spec K` that is not smooth of relative dimension one fails to have good
reduction over `R`. -/
theorem not_hasGoodReduction_of_not_smoothOfRelativeDimension {C : Scheme.{u}}
    {toK : C ⟶ Spec (.of K)} (h : ¬ SmoothOfRelativeDimension 1 toK) :
    ¬ HasGoodReduction R K C toK := (h ·.smoothOfRelativeDimension)

variable {R K} in
/-- Any `K`-scheme `C ⟶ Spec K` not proper over `Spec K` fails to have good reduction over `R`. -/
theorem not_hasGoodReduction_of_not_isProper {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}
    (h : ¬ _root_.AlgebraicGeometry.IsProper toK) : ¬ HasGoodReduction R K C toK :=
  (h ·.isProper)

/-- Over any discrete valuation ring `R` with fraction field `K`, the thickened point `Spec K[ε] ⟶
Spec K` admits a section (`dualNumberSplitEpi K`) and is proper over `Spec K`, yet fails to have
good reduction over `R` because it is not smooth of relative dimension one. -/
theorem not_hasGoodReduction_dualNumber :
    let toK := Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))
    (TauCeti.AlgebraicGeometry.dualNumberSplitEpi K).section_ ≫ toK = 𝟙 (Spec (.of K)) ∧
      _root_.AlgebraicGeometry.IsProper toK ∧ ¬ SmoothOfRelativeDimension 1 toK ∧
      ¬ HasGoodReduction R K (Spec (.of (DualNumber K))) toK := by
  intro toK
  have hfinMod : Module.Finite K (DualNumber K) := ⟨Submodule.fg_def.mpr ⟨{1, DualNumber.eps},
    by simp, top_unique fun x _ ↦ by
      have hx : x = x.fst • (1 : DualNumber K) + x.snd • DualNumber.eps := by ext <;> simp
      exact hx ▸ add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))⟩⟩
  have hfin : IsFinite toK := by
    rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom]; exact RingHom.finite_algebraMap.mpr hfinMod
  have hns := not_smoothOfRelativeDimension_specDualNumber K 1
  exact ⟨(TauCeti.AlgebraicGeometry.dualNumberSplitEpi K).id,
    (IsFinite.iff_isProper_and_isAffineHom.mp hfin).1, hns,
    not_hasGoodReduction_of_not_smoothOfRelativeDimension hns⟩

/-- Over any discrete valuation ring `R` with fraction field `K`, the affine line `Spec K[X] ⟶ Spec
K` has nontrivial total space and is smooth of relative dimension one with geometrically connected
fibers, yet fails to have good reduction over `R` because it is not proper over `Spec K`. -/
theorem not_hasGoodReduction_specPolynomial :
    let toK := Spec.map (CommRingCat.ofHom (algebraMap K K[X]))
    Nontrivial (Spec (.of K[X])) ∧ SmoothOfRelativeDimension 1 toK ∧
      GeometricallyConnected toK ∧ ¬ HasGoodReduction R K (Spec (.of K[X])) toK :=
  ⟨inferInstance, inferInstance, inferInstance,
    not_hasGoodReduction_of_not_isProper (not_isProper_specPolynomial K)⟩
end GenusZeroAndExamples

end PaperLib.AlgebraicGeometry
